import Lean

namespace Impeachment

-- 헌법 제65조 제2항 중 대통령 이외의 공직자. 두 시점의 재적은 다를 수 있다.
def counts (membersAtProposal membersAtVote sponsors yes : Nat) : Prop :=
  sponsors ≤ membersAtProposal ∧ yes ≤ membersAtVote ∧
  membersAtProposal ≤ 3 * sponsors ∧ membersAtVote < 2 * yes

theorem reported_counts (a b : Nat) (ha : 180 ≤ a ∧ a ≤ 300)
    (hb : 180 ≤ b ∧ b ≤ 300) : counts a b 180 169 := by
  unfold counts
  omega

-- 국회법 제130조 제2항. 법사위 회부 의결이 없는 경우, 분 단위 경과시간.
theorem reported_window (elapsed : Nat) (h : 26*60 ≤ elapsed ∧ elapsed ≤ 28*60) :
    24*60 < elapsed ∧ elapsed < 72*60 := by omega

-- 형사소송법 제18조·제24조의 한 가지 좁은 읽기. 모두 가설적 입력이다.
-- recognized는 해당 법관이 제18조 사유가 있다고 판단했음을 뜻한다.
-- stayed는 회피하지 않고 계속 관여했다는 가정이다.
def breach (recognized stayed : Prop) : Prop := recognized ∧ stayed

-- 동일한 두 관찰값으로는 이 모델의 위반 여부를 항상 맞힐 수 없다.
theorem no_classifier :
    ¬ ∃ f : Prop → Prop → Prop, ∀ investigated stayed recognized : Prop,
      f investigated stayed ↔ breach recognized stayed := by
  rintro ⟨f, h⟩
  have yes : f True True := (h True True True).mpr ⟨trivial, trivial⟩
  exact ((h True True False).mp yes).1

-- 수사 여부만으로 회피 사유 인식을 대체하는 가상의 규칙과 대조한다.
theorem disagreement (investigated recognized stayed : Prop) :
    (¬ (breach investigated stayed ↔ breach recognized stayed)) ↔
      stayed ∧ ¬ (investigated ↔ recognized) := by
  by_cases h : stayed <;> simp [breach, h]

-- 임기 내 본안 선고의 시간적 보장. 날짜는 접수일 이후 경과 일수.
-- 퇴임 당일은 제외한다. 정지·불산입·휴일 연장 없는 단순 달력 모델.
def guaranteesBefore (limit retirement : Nat) : Prop :=
  ∀ day : Nat, day ≤ limit → day < retirement

theorem deadline_iff (limit retirement : Nat) :
    guaranteesBefore limit retirement ↔ limit < retirement := by
  constructor
  · intro h
    exact h limit (Nat.le_refl _)
  · intro h day hd
    omega

theorem after_retirement (day : Nat) :
    (177 < day ∧ day ≤ 180) ↔ day = 178 ∨ day = 179 ∨ day = 180 := by omega

end Impeachment
