import Bench
import Evidence

namespace ApplyBench
open Bench

def ids := Evidence.screen 2 Strong.law
theorem routes : ids = ["5A-기관","5B"] := Evidence.test2
def present : Bool := !ids.isEmpty
theorem assumed : present = true := by unfold present; rw [routes]; rfl

-- 두 국회 관련 경로의 추가 가중 요소는 미확정이다.
def floorCase : Features := ⟨present,false,false,false,false⟩
def ceilingCase : Features := ⟨present,true,true,true,true⟩
def sustained : Features := ⟨present,false,true,false,false⟩

theorem record : classify data floorCase = .reject := by
  unfold floorCase
  rw [assumed]
  decide
theorem result : interval floorCase ceilingCase = .undecided := by
  unfold floorCase ceilingCase
  rw [assumed]
  decide

-- 상한을 대폭 좁혀도 지속 여부 한 항목만 열면 결론이 갈린다.
theorem oneIssue :
    below floorCase sustained = true ∧ below sustained ceilingCase = true ∧
    interval floorCase sustained = .undecided ∧
    low data sustained = false ∧ high data sustained = true := by
  unfold floorCase ceilingCase sustained
  rw [assumed]
  decide

theorem witnesses :
    ∃ f g : Features → Bool, admissible f ∧ admissible g ∧
      f sustained = false ∧ g sustained = true :=
  ⟨low data, high data, endpoints.1, endpoints.2, oneIssue.2.2.2⟩

#eval ids
#eval classify data floorCase
#eval interval floorCase ceilingCase
end ApplyBench
