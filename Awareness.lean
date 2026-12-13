import ApplyBench

/- 소추안 205쪽에 맞춘 별도 검사. Bench와 기존 입력에는 손대지 않는다.
   법적 쟁점은 여전히 모두 소추 측에 유리하게 가정한다. -/
namespace Awareness
open Bench

def independent := ApplyBench.ids.filter (fun s => s != "5A-기관")
theorem onlyOath : independent = ["5B"] := by
  unfold independent
  rw [ApplyBench.routes]
  rfl

def oath (direct persistence loss threat : Bool) : Features :=
  ⟨!independent.isEmpty, direct, persistence, loss, threat⟩

theorem unchanged (a p l t : Bool) :
    oath a p l t = ⟨ApplyBench.present,a,p,l,t⟩ := by
  unfold oath
  rw [onlyOath, ApplyBench.assumed]
  rfl

-- 선서 거부 외의 추가 위법을 넣지 않아도, 고정 규칙은 가중 요소가 전부
-- 사라질 때만 일치해서 기각한다. 이 결과는 판례 일반에 관한 명제가 아니다.
theorem rejectExactly (a p l t : Bool) :
    classify data (oath a p l t) = .reject ↔
      a = false ∧ p = false ∧ l = false ∧ t = false := by
  unfold oath
  rw [onlyOath]
  cases a <;> cases p <;> cases l <;> cases t <;> decide

-- 의식적 지속을 부정하거나 인정해도 다른 가중 요소를 유보하면 두 경우 모두 미결.
theorem stillOpen (p : Bool) :
    interval (oath false p false false) (oath true p true true) = .undecided := by
  unfold oath
  rw [onlyOath]
  cases p <;> decide

theorem actualInterval :
    interval (oath false false false false) (oath true true true true) = .undecided := by
  unfold oath
  rw [onlyOath]
  decide

theorem persistenceAlone :
    classify data (oath false true false false) = .undecided ∧
    classify data (oath false false false false) = .reject := by
  unfold oath
  rw [onlyOath]
  decide

#eval independent
#eval [false,true].map fun p => interval (oath false p false false) (oath true p true true)
end Awareness
