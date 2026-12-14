import Necessity

namespace PartialCase
open Grounds Strong Necessity
set_option maxHeartbeats 9000000
set_option maxRecDepth 16384

def facts (r : Route) := r.needs.filter fun x => decide (x ∉ law)
def others := base.filter fun r => r.id != "5B"
def hit (bs : List String) := ∀ r ∈ others, ∃ x ∈ facts r, x ∈ bs
def exampleCut : List String := [
  "영장주의 침해가 당시 법원 기능에 준 구체적 위험",
  "사건 당시 열흘 원칙의 적용",
  "단축에 따른 방어권 실질 침해",
  "타 법관의 독립적 판단에 대한 구체적 개입",
  "협의 경과를 반영해도 해당 기간 도과",
  "최초 제청 후 절차 불진행 의사가 명확",
  "연락이 추천위 추천을 실질적으로 무력화",
  "본인 형사책임과 판단 법리의 구체적 중첩",
  "본인의 회부·기일 지정으로 기한 도과",
  "비교 사건의 절차 조건이 본질적으로 동일",
  "개최된 회의의 일반증인 불출석",
  "해당 회의 불출석",
  "무단 이석",
  "해당 질문 답변 거부",
  "격려금 관여에 관한 진술의 객관적 허위",
  "해당 세목의 목적과 실제 지급 용도의 불일치",
  "업무추진비의 구체적 목적 외 집행",
  "본인의 고의적 왜곡 지시 또는 용인",
  "본인 귀속 언론인 식사 제공"]

theorem sufficient : exampleCut.length = 19 ∧ hit exampleCut := by
  have h : (others.all fun r => (facts r).any fun x => decide (x ∈ exampleCut)) = true := by decide
  exact ⟨rfl, by simpa [hit,List.all_eq_true,List.any_eq_true] using h⟩

-- 서로 겹치지 않는 19개 행이 하한의 증명서다.
def pack := (others.filter fun r => decide (r.id ∈ ["1A","2A","2B","2C","3A","3B","3C","4A","4B","4C","5A-증인","5A-기관","5A-이석","5C","5D","6A","6C","6D","6E-가액"])).map facts
def apart : List (List String) → Bool
  | [] => true
  | a :: t => (a.all fun x => decide (x ∉ t.bind id)) && apart t

theorem certificate : pack.length = 19 ∧ apart pack = true := by decide

theorem sublen (p : String → Bool) (l : List String) : (l.filter p).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases e : p x <;> simp [List.filter,e] <;> omega

theorem appendIn (a b : List String) (y : String) (h : y ∈ a ∨ y ∈ b) : y ∈ a ++ b := by
  induction a with
  | nil => simpa using h
  | cons v vs ih =>
    simp only [List.cons_append,List.mem_cons] at *
    exact (or_assoc.mp h).imp_right ih

theorem joined (t : List (List String)) (u : List String) (hu : u ∈ t)
    (y : String) (hy : y ∈ u) : y ∈ t.bind id := by
  induction t with
  | nil => simp at hu
  | cons v vs ih =>
    rw [List.bind]
    rcases List.mem_cons.mp hu with e|h
    · subst v
      exact appendIn _ _ _ (Or.inl hy)
    · exact appendIn _ _ _ (Or.inr (ih h))

theorem shorter (a b : List String) (x : String) (ha : x ∈ a) (hb : x ∈ b) :
    (b.filter fun y => decide (y ∉ a)).length < b.length := by
  induction b with
  | nil => simp at hb
  | cons y ys ih =>
    by_cases hy : y ∈ a
    · simp [List.filter,hy]
      exact Nat.lt_succ_of_le (sublen _ _)
    · have h := ih ((List.mem_cons.mp hb).resolve_left (fun e => hy (e ▸ ha)))
      simpa [List.filter,hy] using Nat.succ_lt_succ h

theorem bound (rows : List (List String)) (bs : List String) (hd : apart rows = true)
    (hh : ∀ a ∈ rows, ∃ x ∈ a, x ∈ bs) : rows.length ≤ bs.length := by
  induction rows generalizing bs with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    simp only [apart,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hd
    obtain ⟨x,hx,hb⟩ := hh a (by simp)
    have small := shorter a bs x hx hb
    apply Nat.succ_le_of_lt
    refine Nat.lt_of_le_of_lt (ih _ hd.2 ?_) small
    intro u hu
    obtain ⟨y,hy,hby⟩ := hh u (by simp [hu])
    refine ⟨y,hy,List.mem_filter.mpr ⟨hby,decide_eq_true ?_⟩⟩
    intro h
    exact hd.1 y h (joined t u hu y hy)

theorem minimum (bs : List String) (h : hit bs) : 19 ≤ bs.length := by
  rw [← certificate.1]
  apply bound _ _ certificate.2
  intro a ha
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  exact h r (List.mem_filter.mp hr).1

-- 고정된 7개를 유지하면 5B에는 두 법적 평가만 남는다.
def gate (m : World) := m "적법한 감사 범위의 선서 요구" ∧
  m "해당 선서에 거부권 및 기타 정당한 이유 없음"
theorem oath (m : World) : breachAt m "5B" ↔ gate m := by
  have d : (base.filter fun r => decide (r.id = "5B")).map Route.needs =
      [["적법한 감사 범위의 선서 요구","해당 선서에 거부권 및 기타 정당한 이유 없음"]] := by decide
  have e : breachAt m "5B" ↔ ∃ l ∈ (base.filter fun r => decide (r.id = "5B")).map Route.needs,
      ∀ x ∈ l, m x := by
    constructor
    · rintro ⟨r,hr,hi,hs⟩
      exact ⟨_,List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true hi⟩,rfl⟩,hs⟩
    · rintro ⟨l,hl,hs⟩
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
      exact ⟨r,(List.mem_filter.mp hr).1,of_decide_eq_true (List.mem_filter.mp hr).2,hs⟩
  rw [e,d]
  simp [gate]

def excluded (bs : List String) (m : World) := ∀ x ∈ bs, ¬ m x
theorem remaining (bs : List String) (h : hit bs) (c : Case) (he : excluded bs c.m) :
    remove c ↔ gate c.m ∧ c.harm "5B" ∧ remedy c := by
  have onlyOath (i : String) (hi : breachAt c.m i) : i = "5B" := by
    obtain ⟨r,hr,rfl,hs⟩ := hi
    by_cases eq : r.id = "5B"
    · exact eq
    obtain ⟨x,hx,hb⟩ := h r (List.mem_filter.mpr ⟨hr,by simp [eq]⟩)
    exact False.elim (he x hb (hs x (List.mem_filter.mp hx).1))
  rw [criterion]
  constructor
  · rintro ⟨(⟨i,hi,hg⟩|hc),hp⟩
    · have e := onlyOath i hi
      subst i
      exact ⟨(oath _).mp hi,hg,hp⟩
    · exact False.elim ((by decide : ("3B" : String) ≠ "5B") (onlyOath _ hc.1.1))
  · rintro ⟨hg,hh,hp⟩
    exact ⟨Or.inl ⟨"5B",(oath _).mpr hg,hh⟩,hp⟩

-- 같은 19개 항목을 유보하면, 미결 항목을 끝내 인정하지 않는 경우와
-- 뒤에 일부를 인정하는 경우가 모두 허용된다.
def openCase (m : World) : Case := ⟨m,yes,True,True,False,True⟩
theorem zero_facts : (∀ r ∈ base, ∀ x ∈ facts r, ¬ (fun y => y ∈ law) x) ∧
    independence (fun y => y ∈ law) ∧ remove (openCase (fun y => y ∈ law)) := by
  refine ⟨fun _ _ _ hx => of_decide_eq_true (List.mem_filter.mp hx).2,
    fun _ => by decide, (criterion _).mpr ⟨Or.inl ⟨"5B",(oath _).mpr ?_,trivial⟩,fun f => f,trivial⟩⟩
  unfold gate openCase
  decide

theorem forced (bs : List String) (h : hit bs) :
    inevitable (fun c => excluded bs c.m ∧ ¬ c.harm "5B") :=
  fun c hc hr => hc.2 ((remaining bs h c hc.1).mp hr).2.1
-- 두 경우 모두 선서 거부 자체의 중대성은 부정하고 2C만 중대하다고 가정한다.
def partialWorld (p : Prop) : World := fun x => x ∉ exampleCut ∨ (x = interfere ∧ p)
def trial (p : Prop) : Case := ⟨partialWorld p,only "2C",True,True,False,True⟩
theorem trial_ok (p : Prop) : independence (partialWorld p) ∧ gate (partialWorld p) := by
  exact ⟨fun _ => Or.inl (by decide), Or.inl (by decide), Or.inl (by decide)⟩

theorem disputed : ¬ remove (trial False) ∧ remove (trial True) := by
  constructor
  · apply forced _ sufficient.2
    exact ⟨fun _ hx h => h.elim (fun n => n hx) (fun a => a.2),by unfold trial only; decide⟩
  · refine (criterion _).mpr ⟨Or.inl ⟨"2C",?_,rfl⟩,fun f => f,trivial⟩
    have data : (base.any fun r => decide (r.id = "2C") &&
        r.needs.all fun x => decide (x ∉ exampleCut ∨ (x = interfere ∧ True))) = true := by decide
    simpa [breachAt,trial,supports,partialWorld,List.any_eq_true,List.all_eq_true] using data
end PartialCase
