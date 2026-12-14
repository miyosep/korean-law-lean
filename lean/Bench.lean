/- 비교 판례 전용. 외부 모듈, 사건별 예외, 가중치 없음.
   순서: 위법, 직접 침해, 의식적 지속, 실질 손상, 구체적 위험.
   파면 이익 우위는 모든 행에 유리하게 고정해 비교한다. -/
namespace Bench
structure Features where
  violation : Bool
  direct : Bool
  persistent : Bool
  loss : Bool
  threat : Bool
  deriving Repr, DecidableEq

structure Example where
  key : String
  input : Features
  removed : Bool

def data : List Example := [
  ⟨"2004헌나1", ⟨true,false,false,false,false⟩, false⟩,
  ⟨"2016헌나1", ⟨true,false,true,true,true⟩, true⟩,
  ⟨"2023헌나1", ⟨false,false,false,false,false⟩, false⟩,
  ⟨"2024헌나2", ⟨true,false,false,false,false⟩, false⟩,
  ⟨"2024헌나6", ⟨true,false,false,false,false⟩, false⟩,
  ⟨"2024헌나8", ⟨true,true,false,false,true⟩, true⟩,
  ⟨"2024헌나7", ⟨true,true,false,false,true⟩, true⟩]

def sub (a b : Bool) := !a || b
def below (x y : Features) :=
  sub x.violation y.violation && sub x.direct y.direct &&
  sub x.persistent y.persistent && sub x.loss y.loss && sub x.threat y.threat

def low (d : List Example) (x : Features) :=
  d.any fun e => e.removed && below e.input x
def high (d : List Example) (x : Features) :=
  x.violation && !(d.any fun e => !e.removed && below x e.input)

inductive Result where
  | reject | remove | undecided | conflict
  deriving Repr, DecidableEq
def classify (d : List Example) (x : Features) :=
  match low d x, high d x with
  | false,false => Result.reject
  | true,true => Result.remove
  | false,true => Result.undecided
  | true,false => Result.conflict

def fits (d : List Example) (f : Features → Bool) :=
  d.all fun e => f e.input == e.removed
def admissible (f : Features → Bool) :=
  fits data f = true ∧ (∀ x, f x = true → x.violation = true) ∧
  (∀ x y, below x y = true → f x = true → f y = true)

theorem trans (x y z : Features) (h : below x y = true) (k : below y z = true) :
    below x z = true := by
  have step (a b c : Bool) (u : sub a b = true) (v : sub b c = true) : sub a c = true := by
    cases a <;> cases b <;> cases c <;> simp_all [sub]
  simp only [below,Bool.and_eq_true] at *
  exact ⟨⟨⟨⟨step _ _ _ h.1.1.1.1 k.1.1.1.1,step _ _ _ h.1.1.1.2 k.1.1.1.2⟩,
    step _ _ _ h.1.1.2 k.1.1.2⟩,step _ _ _ h.1.2 k.1.2⟩,step _ _ _ h.2 k.2⟩

theorem transfer (x y : Features) (h : below x y = true) (hx : x.violation = true) :
    y.violation = true := by
  simp only [below,Bool.and_eq_true] at h
  simpa [sub,hx] using h.1.1.1.1

theorem endpoints : admissible (low data) ∧ admissible (high data) := by
  constructor
  · refine ⟨by decide, ?_, ?_⟩
    · intro x h
      obtain ⟨e,he,ok⟩ := List.any_eq_true.mp h
      have v : (data.all fun i => sub i.removed i.input.violation) = true := by decide
      obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp ok
      exact transfer _ _ b (by simpa [sub,a] using List.all_eq_true.mp v e he)
    · intro x y h hx
      obtain ⟨e,he,ok⟩ := List.any_eq_true.mp hx
      simp only [Bool.and_eq_true] at ok
      exact List.any_eq_true.mpr ⟨e,he,by simp [ok.1, trans _ _ _ ok.2 h]⟩
  · refine ⟨by decide, fun _ h => (Bool.and_eq_true _ _ |>.mp h).1, ?_⟩
    intro x y h hx
    simp only [high,Bool.and_eq_true,Bool.not_eq_true'] at hx ⊢
    refine ⟨transfer _ _ h hx.1, ?_⟩
    apply Bool.eq_false_iff.mpr
    intro hy
    obtain ⟨e,he,ok⟩ := List.any_eq_true.mp hy
    simp only [Bool.and_eq_true] at ok
    have bad : (data.any fun e => !e.removed && below x e.input) = true :=
      List.any_eq_true.mpr ⟨e,he, by simp [ok.1,trans _ _ _ h ok.2]⟩
    simp_all

theorem bounds (f : Features → Bool) (hf : admissible f) (x : Features) :
    (low data x = true → f x = true) ∧ (f x = true → high data x = true) := by
  constructor
  · intro h
    obtain ⟨e,he,ok⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at ok
    exact hf.2.2 _ _ ok.2 ((eq_of_beq (List.all_eq_true.mp hf.1 e he)).trans ok.1)
  · intro h
    unfold high
    rw [hf.2.1 x h]
    simp only [Bool.true_and,Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro hy
    obtain ⟨e,he,ok⟩ := List.any_eq_true.mp hy
    simp only [Bool.and_eq_true] at ok
    have eq := eq_of_beq (List.all_eq_true.mp hf.1 e he)
    rw [hf.2.2 _ _ ok.2 h] at eq
    simp [← eq] at ok

-- 확인된 가중 요소와 아직 배제하지 못한 요소 사이의 모든 경우를 검사한다.
def interval (lo hi : Features) : Result :=
  if !below lo hi then .conflict else
  if low data lo then .remove else
  if high data hi then .undecided else .reject

theorem certainReject (lo hi : Features) (h : interval lo hi = .reject)
    (f : Features → Bool) (hf : admissible f) (x : Features) (hx : below x hi = true) :
    f x = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have k := (bounds f hf hi).2 (hf.2.2 _ _ hx yes)
  unfold interval at h
  simp [k] at h
  cases a : below lo hi <;> cases b : low data lo <;> simp [a,b] at h

def holdout (e : Example) := classify (data.filter (fun t => t.key != e.key)) e.input
theorem leaveOneOut :
    data.map holdout = [.reject,.undecided,.reject,.reject,.reject,.remove,.remove] := by decide
#eval data.map fun e => (e.key, holdout e)
end Bench
