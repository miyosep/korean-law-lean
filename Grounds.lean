import Lean

/-!
의안 2223781. 각 문자열은 독립적으로 채택하거나 유보할 수 있는 전제다.
한 경로 안은 AND, 경로 사이는 OR. 미채택은 그 사실의 부정이 아니다.
입력은 조건부 논증이며 법원 판단, 증거평가 또는 법령 자동 번역이 아니다.
-/
namespace Grounds
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Route where
  id : String
  needs : List String

abbrev Rules := List Route
abbrev World := String → Prop
def supports (r : Route) (w : World) := ∀ x ∈ r.needs, w x
def follows (rs : Rules) (w : World) := ∃ r ∈ rs, supports r w
def assumed (r : Route) : World := fun y => y ∈ r.needs
def omit (r : Route) (x : String) : World := fun y => y ∈ r.needs ∧ y ≠ x

-- 각 경로에서 전제 하나를 뺀 뒤 모든 대안에도 빠진 전제가 있는지 검사한다.
def audit (rs : Rules) : Bool :=
  rs.all fun r => r.needs.all fun x =>
    rs.all fun s => s.needs.any fun y => decide (y = x ∨ y ∉ r.needs)

theorem minimal {rs : Rules} (cert : audit rs = true) (r : Route) (hr : r ∈ rs) :
    follows rs (assumed r) ∧ ∀ x ∈ r.needs, ¬ follows rs (omit r x) := by
  refine ⟨⟨r, hr, fun _ hy => hy⟩, ?_⟩
  intro x hx h
  obtain ⟨s, hs, full⟩ := h
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cert r hr) x hx) s hs
  obtain ⟨y, hy, hmiss⟩ := List.any_eq_true.mp t
  exact (of_decide_eq_true hmiss).elim (full y hy).2 (fun hn => hn (full y hy).1)

-- 열거 밖의 더 작은 충분 집합이 없다는 보장. 모든 성공 사례는 한 경로를 포함한다.
theorem coverage (rs : Rules) (w : World) :
    follows rs w ↔ ∃ r ∈ rs, ∀ x, assumed r x → w x := by rfl

-- 반론의 특정 부분을 받아들여 배제되는 전제들. 단순 부인은 배제 사유가 아니다.
def survives (denied : List String) (r : Route) :=
  r.needs.all fun x => decide (x ∉ denied)
def remaining (rs : Rules) (denied : List String) :=
  (rs.filter (survives denied)).map Route.id

theorem feasible (rs : Rules) (denied : List String) (id : String) :
    id ∈ remaining rs denied ↔
      ∃ r ∈ rs, r.id = id ∧ ∃ w : World, supports r w ∧ ∀ x ∈ denied, ¬ w x := by
  constructor
  · intro h
    obtain ⟨r, hr, eq⟩ := List.mem_map.mp h
    obtain ⟨mem, ok⟩ := List.mem_filter.mp hr
    refine ⟨r, mem, eq, assumed r, fun _ hx => hx, ?_⟩
    intro x hx hw
    exact (of_decide_eq_true (List.all_eq_true.mp ok x hw)) hx
  · rintro ⟨r, hr, eq, w, hw, hn⟩
    refine List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, eq⟩
    exact List.all_eq_true.mpr fun x hx => decide_eq_true (fun hd => hn x hd (hw x hx))

-- 소추의 적법성·재직·본안 판단 가능성은 별도 가정. 단독 파면 논증에는
-- 해당 경로의 위반이 개별적으로 중대하고 파면 이익이 우월하다는 평가가 더 필요하다.
def solo (rs : Rules) : Rules := rs.map fun r =>
  ⟨r.id, ("중대성 " ++ r.id) :: ("파면이익우월 " ++ r.id) :: r.needs⟩

theorem solo_iff (rs : Rules) (w : World) :
    follows (solo rs) w ↔ ∃ r ∈ rs, supports r w ∧ w ("중대성 " ++ r.id) ∧
      w ("파면이익우월 " ++ r.id) := by
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    simp [supports, List.mem_cons] at h
    exact ⟨r, hr, h.2.2, h.1, h.2.1⟩
  · rintro ⟨r, hr, h, g, p⟩
    refine ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩
    simp [supports, List.mem_cons, g, p]
    exact h

-- 1. pp. 28–63. 내부 지시가 적절했다는 사실과 대외 공표 의무를 구별한다.
def martial : Rules := [
  ⟨"1A", ["영장·재판 기능에 구체적 위험", "위험 인식 및 적시 대응 가능",
    "각급 법원에 방침 전달 의무", "내부 지시 포함 실효적 전달 부재", "전달 누락에 정당한 이유 없음"]⟩,
  ⟨"1B", ["영장·재판 기능에 구체적 위험", "위험 인식 및 적시 대응 가능",
    "별도 대국민 공표 의무", "해제 전 공식 공표 부재", "해제 시점·재판 중립으로도 미공표 정당화 불가"]⟩]

-- 2. pp. 63–105. 신속성은 그 자체로 충분조건이 아니다.
def election : Rules := [
  ⟨"2A", ["본인이 준비기간 단축 결정", "열흘 원칙 적용 및 상위법상 절차 보장 의무",
    "신속심리 예외 불성립", "단축에 따른 대법관 숙의 기회 실질 침해"]⟩,
  ⟨"2B", ["본인이 준비기간 단축 결정", "쟁점에 대한 의견 제출 보장 의무",
    "단축에 따른 방어권 실질 침해", "대체 진술 기회로도 해소 안 됨"]⟩,
  ⟨"2C", ["주심 배당 전 본인의 검토 지시", "허용되는 행정 준비 범위 일탈",
    "타 법관의 독립적 판단에 대한 구체적 개입"]⟩]

-- 3. pp. 106–138. 숫자 209 자체를 법정 시한으로 취급하지 않는다.
def appointment : Rules := [
  ⟨"3A", ["추천 후 209일 경과", "합리적 기간 내 제청 의무와 그 기간 도과",
    "본인에게 귀속되는 회피 가능한 지연", "협의 난항으로도 지연 정당화 불가"]⟩,
  ⟨"3B", ["최초 제청 후 절차 불진행 의사가 명확", "최초 제청 후에도 후속 구성 의무 존속",
    "적법한 후속 조치 가능", "정당한 이유 없는 최종 거부"]⟩,
  ⟨"3C", ["후보자에 대한 추천 무효화 동의 요청", "본인의 지시 또는 인식하고도 방치",
    "단순 의사 확인을 넘어 추천위 존중 의무 위반"]⟩]

-- 4. pp. 139–185. objective와 subjective는 별도 법 해석이다.
def trial (objective : Bool) : Rules := [
  ⟨"4A", ["회피 없이 심리에 관여", "본인 형사책임과 판단 법리의 구체적 중첩",
    "객관적으로 불공평한 재판 우려"] ++
    (if objective then [] else ["본인의 제18조 사유 인식"])⟩,
  ⟨"4B", ["본인의 회부·기일 지정으로 기한 도과", "기한 준수 가능한 대안 존재",
    "구속기간·심리 필요로 정당화 불가", "단순 기한 도과를 넘는 신속재판권 침해"]⟩,
  ⟨"4C", ["비교 사건의 절차 조건이 본질적으로 동일", "본인의 상반된 기한 운용",
    "합리적 구별 이유 없음", "차별적 운용으로 평등권 침해"]⟩]

-- 5. pp. 186–214. 동일한 소환·질문 단위로 심사한다.
def assembly : Rules := [
  ⟨"5A", ["적법한 출석 요구 도달", "불출석 또는 무단 이석", "별도의 출석 면제·정당한 이유 없음"]⟩,
  ⟨"5B", ["적법한 감사 범위의 선서 요구", "본인 선서 거부", "해당 선서에 거부권 및 기타 정당한 이유 없음"]⟩,
  ⟨"5C", ["재판 관여가 아닌 사법행정에 대한 적법한 질문", "해당 질문 답변 거부",
    "해당 질문에 형사상 불이익 등 거부 사유 없음"]⟩,
  ⟨"5D", ["격려금 관여에 관한 진술의 객관적 허위", "허위 인식", "선서와 별개의 진실 보고 의무",
    "국회 검증의 실질 방해"]⟩]

-- 6. pp. 214–233. 지급 관행과 적법한 지출 근거를 구별한다.
def funds : Rules := [
  ⟨"6A", ["격려금 실제 집행", "지출 근거 부재 및 세출 목적 외 사용", "본인 승인·결정"]⟩,
  ⟨"6B", ["격려금 실제 집행", "지출 근거 부재 및 세출 목적 외 사용",
    "본인 인지 후 시정 의무와 기회", "시정 가능 시점 이후 방치"]⟩,
  ⟨"6C", ["업무추진비의 구체적 목적 외 집행", "본인의 예산집행 책임 귀속"]⟩,
  ⟨"6D", ["국회 제출 집행내역 불일치", "본인의 고의적 왜곡 지시 또는 용인",
    "정확한 자료 제출 의무와 재정통제 침해"]⟩,
  ⟨"6E", ["본인 귀속 언론인 식사 제공", "적용 대상·실제 인원별 가액 초과", "청탁금지법상 다른 예외도 없음"]⟩]

def allSix := [martial, election, appointment, trial false, assembly, funds]
theorem all_minimal : allSix.all (fun rs => audit rs && audit (solo rs)) = true := by decide

-- 분석을 위하여 일부 소추사실까지 가정한다. 다툼 없는 사실로 인증하지 않는다.
def givenFacts := ["해제 전 공식 공표 부재", "본인이 준비기간 단축 결정",
  "추천 후 209일 경과", "회피 없이 심리에 관여", "본인 선서 거부",
  "격려금 실제 집행", "국회 제출 집행내역 불일치"]
def residual (given : List String) (rs : Rules) : Rules :=
  rs.map fun r => ⟨r.id, r.needs.filter (fun x => decide (x ∉ given))⟩

-- 임의의 추가 전제 w에 대해 기초 가정을 차감해도 원래 논증과 정확히 동치.
theorem subtract_exact (rs : Rules) (given : List String) (w : World) :
    follows (residual given rs) w ↔ follows rs (fun x => x ∈ given ∨ w x) := by
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    refine ⟨r, hr, ?_⟩
    intro x hx
    by_cases hg : x ∈ given
    · exact Or.inl hg
    · exact Or.inr (h x (List.mem_filter.mpr ⟨hx, decide_eq_true hg⟩))
  · rintro ⟨r, hr, h⟩
    refine ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩
    intro x hx
    obtain ⟨mem, fresh⟩ := List.mem_filter.mp hx
    exact (h x mem).resolve_left (of_decide_eq_true fresh)

def nonempty (rs : Rules) := rs.all fun r => !r.needs.isEmpty
theorem insufficient {rs : Rules} (ok : nonempty rs = true) :
    ¬ follows rs (fun _ => False) := by
  rintro ⟨r, hr, h⟩
  have t := List.all_eq_true.mp ok r hr
  cases he : r.needs with
  | nil => rw [he] at t; cases t
  | cons x xs => exact h x (by simp [he])

theorem baseline_audit : allSix.all (fun rs =>
    nonempty (residual givenFacts rs) && audit (residual givenFacts rs) &&
    audit (residual givenFacts (solo rs))) = true := by decide

theorem baseline_not_enough (rs : Rules) (h : rs ∈ allSix) :
    ¬ follows rs (fun x => x ∈ givenFacts) := by
  have ok := List.all_eq_true.mp baseline_audit rs h
  simp only [Bool.and_eq_true] at ok
  have ne := ok.1.1
  have neg := insufficient ne
  rw [subtract_exact] at neg
  simpa using neg

-- 조 대법원장 담화의 일부를 강하게 받아들이는 가상 시나리오.
-- 입력은 반론이 참일 때 배제되는 명제다. 반론이 맞다고 판정하지 않는다.
theorem response1 : remaining martial ["내부 지시 포함 실효적 전달 부재"] = ["1B"] := by decide
theorem response2 : remaining election ["신속심리 예외 불성립"] = ["2B","2C"] := by decide
theorem response3 : remaining appointment ["협의 난항으로도 지연 정당화 불가",
    "최초 제청 후에도 후속 구성 의무 존속"] = ["3C"] := by decide
theorem response4 : remaining (trial false) ["본인의 제18조 사유 인식"] = ["4B","4C"] ∧
    remaining (trial true) ["본인의 제18조 사유 인식"] = ["4A","4B","4C"] := by decide
theorem response5 : remaining assembly ["해당 선서에 거부권 및 기타 정당한 이유 없음",
    "해당 질문에 형사상 불이익 등 거부 사유 없음"] = ["5A","5D"] := by decide
theorem response6 : remaining funds ["시정 가능 시점 이후 방치", "업무추진비의 구체적 목적 외 집행",
    "본인의 고의적 왜곡 지시 또는 용인"] = ["6A","6E"] := by decide

-- 소추안 244쪽의 좁은 결합 주장. 선서 거부와 허위 진술을 모두 전제로
-- 격려금 승인 또는 방치와 같은 대상인지, 책임 회피에 쓰였는지 별도로 요구한다.
def need (rs : Rules) (id : String) :=
  (rs.filter (fun r => r.id == id)).bind Route.needs
def linked : Rules := ["6A","6B"].map fun id =>
  ⟨"5B+5D+" ++ id, need assembly "5B" ++ need assembly "5D" ++ need funds id ++
   ["같은 격려금 집행에 대한 검증", "거부·진술이 책임 회피의 수단으로 기능"]⟩
theorem linkage_audit : audit (residual givenFacts (solo linked)) = true ∧
    remaining linked ["거부·진술이 책임 회피의 수단으로 기능"] = [] ∧
    remaining linked ["해당 선서에 거부권 및 기타 정당한 이유 없음"] = [] ∧
    remaining linked ["시정 가능 시점 이후 방치"] = ["5B+5D+6A"] := by decide

-- 개별 중대성을 모두 유보해도 결합 평가만으로 성공하는 모형이 있다.
def jointWorld : World := fun x => x ∈ need (solo linked) "5B+5D+6A"
theorem joint_example : follows (solo linked) jointWorld ∧
    ¬ follows (solo assembly) jointWorld ∧ ¬ follows (solo funds) jointWorld := by
  have test (rs : Rules) : follows rs jointWorld ↔
      (rs.any fun r => r.needs.all (fun x => decide (x ∈ need (solo linked) "5B+5D+6A"))) = true := by
    simp [follows, supports, jointWorld, List.any_eq_true, List.all_eq_true]
  rw [test, test, test]
  decide

-- 한 전제를 배제하는 것만으로 모든 경로가 사라지는 경우를 찾는다.
def pivots (rs : Rules) : List String :=
  match rs with
  | [] => []
  | r :: tail => r.needs.filter fun x =>
      tail.all fun s => decide (x ∈ s.needs)

theorem pivot_iff (r : Route) (tail : Rules) (x : String) :
    x ∈ pivots (r :: tail) ↔ ∀ s ∈ (r :: tail), x ∈ s.needs := by
  simp [pivots, List.mem_filter, List.all_eq_true, List.mem_cons]

theorem defeats_iff (rs : Rules) (x : String) :
    (∀ s ∈ rs, x ∈ s.needs) ↔ ∀ w : World, ¬ w x → ¬ follows rs w := by
  constructor
  · rintro h w no ⟨r, hr, hw⟩
    exact no (hw x (h r hr))
  · intro h s hs
    by_cases hx : x ∈ s.needs
    · exact hx
    · exact False.elim (h (assumed s) hx ⟨s, hs, fun _ hy => hy⟩)

theorem pivot_report : (allSix.map (fun rs => pivots (residual givenFacts rs))) =
    [["영장·재판 기능에 구체적 위험", "위험 인식 및 적시 대응 가능"], [], [], [], [], []] := by decide

-- 결합 주장 두 개에도 파면 평가 전에 각각 독립적인 추가 증명이 필요하다.
theorem combined_check : audit (residual givenFacts linked) = true ∧
    nonempty (residual givenFacts linked) = true ∧
    (allSix ++ [linked]).all (fun rs => !rs.isEmpty) = true := by decide

-- 각 반례는 다른 모든 경로까지 검사한다. 출력은 기초 가정 외에 필요한 전제들.
def report (rs : Rules) : String :=
  String.intercalate "\n" ((residual givenFacts (solo rs)).map fun r =>
    r.id ++ " | " ++ String.intercalate " ∧ " r.needs)
#eval IO.println (String.intercalate "\n" ((allSix ++ [linked]).map report))

end Grounds
