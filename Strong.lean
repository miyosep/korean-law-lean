import Verdict

/- 2026-12-13. 소추 측에 유리하게 제출된 사실과 일부 혼합 판단까지 가정한다.
   기존 모델에서 이미 차감된 7개 입력은 계속 유지한다. 이 파일은 증거 판단이 아니다. -/
namespace Strong
open Grounds Review Verdict
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

-- 각 경로의 중대성·이익 형량은 별도. 아래 32개 이외의 본안 조건은 참으로 고정한다.
def law : List String := [
  "각급 법원에 방침 전달 의무",
  "전달 누락에 정당한 이유 없음",
  "별도 대국민 공표 의무",
  "해제 시점·재판 중립으로도 미공표 정당화 불가",
  "내규 위반과 헌법·법률상 의무 위반의 연결",
  "신속심리 예외 불성립",
  "이 상고심 쟁점에 별도 의견 기회를 줄 의무",
  "허용되는 행정 준비 범위 일탈",
  "최초 제청의 구체적 기한 근거",
  "협의 난항으로도 지연 정당화 불가",
  "제104조상 재제청 등 후속 조치 의무의 독립 근거",
  "정당한 이유 없는 최종 거부",
  "통상인이 구체적 관계에서 불공평을 합리적으로 의심할 사정",
  "구속기간·심리 필요로 정당화 불가",
  "해당 특별법 기한의 효과",
  "공정 심리에 필요한 기간을 넘는 부당 지연과 권리 침해",
  "합리적 구별 이유 없음",
  "구체적 비교 대상자·불이익과 평등권 침해의 연결",
  "별도의 출석 면제·정당한 이유 없음",
  "국회법상 기관장 출석 의무 및 적법 요구",
  "계속 출석 의무 존속",
  "적법한 감사 범위의 선서 요구",
  "해당 선서에 거부권 및 기타 정당한 이유 없음",
  "재판 관여가 아닌 사법행정에 대한 적법한 질문",
  "다른 정당한 증언 거부 사유 없음",
  "제63조상 구체적 맥락에서 공직 신뢰를 실추시킬 우려",
  "격려금 지급 근거 부재",
  "본인 인지 후 시정 의무와 기회",
  "본인의 예산집행 책임 귀속",
  "해당 자료의 정확한 제출 의무",
  "청탁금지법상 다른 예외도 없음",
  "허위 발언과 선서 거부 사이의 가중 관련성"]
def extra := "연락이 추천위 추천을 실질적으로 무력화"
def base : Rules := models.bind id
def pending (ls : List String) (r : Route) := r.needs.filter fun x => decide (x ∈ ls)
def accepted (ls : List String) (x : String) : Prop := x ∉ ls

-- 남은 법적 평가와 파면 단계는 다른 경로에도 동일한 문자열이면 동일하게 적용한다.
-- 경로와 추가 전제를 전역으로 공유하는 평가. 이 표현에서는 평가 층을 별도 인자로 둔다.
structure Eval where
  merits : World
  grave : World
  outweigh : World

def wins (v : Eval) (r : Route) :=
  supports r v.merits ∧ v.grave r.id ∧ v.outweigh r.id
def grant (v : Eval) := ∃ r ∈ base, wins v r

-- 기존 Verdict의 평가는 정확히 이 세 층으로 분해된다.
def fromWorld (w : World) : Eval :=
  ⟨w, fun i => w ("중대성 " ++ i), fun i => w ("파면이익우월 " ++ i)⟩

theorem agrees (w : World) : removal w ↔ grant (fromWorld w) := by
  exact solo_iff base w

def steel (ls : List String) (legal grave balance : World) : Eval :=
  ⟨fun x => accepted ls x ∨ legal x, grave, balance⟩

theorem fixed (ls : List String) (legal grave balance : World) (x : String)
    (hx : x ∉ ls) : (steel ls legal grave balance).merits x := Or.inl hx

-- 모든 참·거짓 배치에 대해 남은 평가의 정확한 필요충분조건.
theorem path_iff (r : Route) (ls : List String) (legal grave balance : World) :
    wins (steel ls legal grave balance) r ↔
    (∀ x ∈ pending ls r, legal x) ∧ grave r.id ∧ balance r.id := by
  constructor
  · rintro ⟨h, g, b⟩
    refine ⟨?_, g, b⟩
    intro x hx
    obtain ⟨mem, hl⟩ := List.mem_filter.mp hx
    exact (h x mem).resolve_left (fun hn => hn (of_decide_eq_true hl))
  · rintro ⟨h, g, b⟩
    refine ⟨?_, g, b⟩
    intro x hx
    by_cases hl : x ∈ ls
    · exact Or.inr (h x (List.mem_filter.mpr ⟨hx, decide_eq_true hl⟩))
    · exact Or.inl hl

def yes : World := fun _ => True
def no : World := fun _ => False
def only (s : String) : World := fun t => t = s
def witness (r : Route) := steel law (fun x => x ∈ pending law r) (only r.id) (only r.id)

-- 한 번에 25개 위법과 중대성을 모두 허용해도 파면 이익이 모두 부정되면 기각한다.
theorem simultaneous : (∀ r ∈ base, supports r (steel law yes yes no).merits) ∧
    ¬ grant (steel law yes yes no) := by
  exact ⟨fun _ _ _ _ => Or.inr trivial, fun ⟨_, _, _, _, h⟩ => h⟩

-- 각 경로의 인용 반례. 다른 경로에만 필요한 법적 판단을 허용할 필요가 없다.
theorem grant_each (r : Route) (hr : r ∈ base) :
    grant (witness r) ∧ (∀ s, wins (witness r) s → s.id = r.id) := by
  refine ⟨⟨r, hr, ?_⟩, fun _ h => h.2.1⟩
  exact (path_iff r law _ _ _).mpr ⟨fun _ h => h, rfl, rfl⟩

-- 해당 법리만 하나 부정하면 긍정적 중대성·형량을 그대로 두어도 해당 경로는 실패한다.
theorem legal_veto (r : Route) (x : String) (hx : x ∈ pending law r) :
    ¬ wins (steel law (fun y => y ≠ x) yes yes) r := by
  intro h
  exact ((path_iff r law _ _ _).mp h).1 x hx rfl

-- 3C를 제외하고 위법 단계에서 독립적인 평가가 남는다.
def forced (ls : List String) := (base.filter fun r => (pending ls r).isEmpty).map Route.id
theorem shape : base.length = 25 ∧ forced law = ["3C"] ∧ forced (extra :: law) = [] := by decide

theorem forced_iff (ls : List String) (i : String) :
    i ∈ forced ls ↔ ∃ r ∈ base, r.id = i ∧ supports r (accepted ls) := by
  simp only [forced, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨r, ⟨hr, he⟩, hi⟩
    refine ⟨r, hr, hi, ?_⟩
    intro x hx hl
    have hm : x ∈ pending ls r := List.mem_filter.mpr ⟨hx, decide_eq_true hl⟩
    cases h : pending ls r with
    | nil => rw [h] at hm; cases hm
    | cons y ys => rw [h] at he; cases he
  · rintro ⟨r, hr, hi, ok⟩
    refine ⟨r, ⟨hr, ?_⟩, hi⟩
    cases he : pending ls r with
    | nil => rfl
    | cons x xs =>
      have h : x ∈ pending ls r := by rw [he]; simp
      obtain ⟨hx, hl⟩ := List.mem_filter.mp h
      exact False.elim (ok x hx (of_decide_eq_true hl))

-- 국회 주장에 유리한 3C까지 인정할 때, 전 경로가 탈락하려면 3C의 파면 평가가 필수 쟁점.
theorem hinge (g b : World) : grant (steel law no g b) ↔ g "3C" ∧ b "3C" := by
  constructor
  · rintro ⟨r, hr, h, hg, hb⟩
    have hm := (forced_iff law r.id).mpr ⟨r, hr, rfl, fun x hx =>
      (h x hx).resolve_right (fun hn => hn)⟩
    rw [shape.2.1] at hm
    have eq : r.id = "3C" := by simpa using hm
    rw [← eq]
    exact ⟨hg,hb⟩
  · rintro ⟨hg,hb⟩
    obtain ⟨r,hr,eq,h⟩ := (forced_iff law "3C").mp (by rw [shape.2.1]; simp)
    rw [← eq] at hg hb
    exact ⟨r,hr,fun x hx => Or.inl (h x hx),hg,hb⟩

theorem split_test : ¬ grant (steel (extra :: law) no yes yes) := by
  rintro ⟨r,hr,h,_,_⟩
  have hm := (forced_iff (extra :: law) r.id).mpr ⟨r,hr,rfl,fun x hx =>
    (h x hx).resolve_right (fun hn => hn)⟩
  rw [shape.2.2] at hm
  cases hm

-- 파면 이익 전부를 부정하지 않고도 25개 경로를 동시에 차단하는 사례.
-- 이 목록의 19가지 판단만 부정하고 나머지 모든 전제는 국회에 유리하게 둔다.
def blocks : List String := [
  "각급 법원에 방침 전달 의무",
  "별도 대국민 공표 의무",
  "내규 위반과 헌법·법률상 의무 위반의 연결",
  "이 상고심 쟁점에 별도 의견 기회를 줄 의무",
  "허용되는 행정 준비 범위 일탈",
  "최초 제청의 구체적 기한 근거",
  "제104조상 재제청 등 후속 조치 의무의 독립 근거",
  "통상인이 구체적 관계에서 불공평을 합리적으로 의심할 사정",
  "해당 특별법 기한의 효과",
  "구체적 비교 대상자·불이익과 평등권 침해의 연결",
  "별도의 출석 면제·정당한 이유 없음",
  "해당 선서에 거부권 및 기타 정당한 이유 없음",
  "다른 정당한 증언 거부 사유 없음",
  "제63조상 구체적 맥락에서 공직 신뢰를 실추시킬 우려",
  "격려금 지급 근거 부재",
  "본인의 예산집행 책임 귀속",
  "해당 자료의 정확한 제출 의무",
  "청탁금지법상 다른 예외도 없음",
  "중대성 3C"]

def allowExcept (bs : List String) : World := fun x => x ∉ bs
def blocked (bs : List String) :=
  routes.all fun r => r.needs.any fun x => decide (x ∈ bs)

theorem blocks_iff (bs : List String) :
    blocked bs = true ↔ ¬ removal (allowExcept bs) := by
  constructor
  · rintro hb ⟨r,hr,h⟩
    obtain ⟨x,hx,hmem⟩ := List.any_eq_true.mp (List.all_eq_true.mp hb r hr)
    exact h x hx (of_decide_eq_true hmem)
  · intro h
    refine List.all_eq_true.mpr fun r hr => List.any_eq_true.mpr ?_
    apply Classical.byContradiction
    intro hn
    apply h
    exact ⟨r,hr,fun x hx hm => hn ⟨x,hx,decide_eq_true hm⟩⟩

theorem consistent_cut : blocked blocks = true ∧
    (blocks.all fun x => decide (x ∈ law ∨ x = "중대성 3C")) = true ∧
    (blocks.all fun x => !(blocked (blocks.filter (· != x)))) = true := by decide

theorem joint_reject : ¬ removal (allowExcept blocks) :=
  (blocks_iff _).mp consistent_cut.1

theorem restore (x : String) (hx : x ∈ blocks) :
    removal (allowExcept (blocks.filter (· != x))) := by
  apply Classical.byContradiction
  intro h
  have ok := List.all_eq_true.mp consistent_cut.2.2 x hx
  rw [(blocks_iff _).mpr h] at ok
  cases ok

-- 기존 Verdict에 직접 넣을 수 있는 25개의 반례. 위법성·중대성은 전부 고정,
-- 파면 이익 비교만 한 경로씩 통과시킨다. 실제로 이런 평가가 타당하다는 주장은 아니다.
def balanceKeys := routes.map fun r => "파면이익우월 " ++ r.id
theorem switch_audit : blocked balanceKeys = true ∧
    (balanceKeys.all fun x => !(blocked (balanceKeys.filter (· != x)))) = true := by decide

theorem single_switch (r : Route) (hr : r ∈ routes) :
    ¬ removal (allowExcept balanceKeys) ∧
    removal (allowExcept (balanceKeys.filter (· != "파면이익우월 " ++ r.id))) := by
  refine ⟨(blocks_iff _).mp switch_audit.1, ?_⟩
  apply Classical.byContradiction
  intro h
  have key : "파면이익우월 " ++ r.id ∈ balanceKeys := List.mem_map.mpr ⟨r,hr,rfl⟩
  have ok := List.all_eq_true.mp switch_audit.2 _ key
  rw [(blocks_iff _).mpr h] at ok
  cases ok

def line (r : Route) :=
  let legal := pending law r
  let fixedItems := r.needs.filter fun x => decide (x ∉ law)
  let render := fun xs : List String => if xs.isEmpty then "—" else String.intercalate " · " xs
  let vetoes := (["중대성 " ++ r.id, "파면이익우월 " ++ r.id] ++ r.needs).filter
    (fun x => decide (x ∈ blocks))
  r.id ++ " | " ++ render fixedItems ++ " | " ++ render legal ++ " | " ++ render vetoes
#eval IO.println (String.intercalate "\n" (base.map line))
end Strong
