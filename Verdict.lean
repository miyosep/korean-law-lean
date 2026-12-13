import Review

/- 본안 심사 가능성을 가정한다. 종전의 일곱 조건은 이미 차감되었다.
   추가 전제의 미입증과 그 전제의 부정을 구분한다. -/
namespace Verdict
open Grounds Review
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

def routes : Rules := models.bind solo
def removal (w : World) : Prop := follows routes w
def established (xs : List String) : World := fun x => x ∈ xs
def check (xs : List String) :=
  routes.any fun r => r.needs.all fun x => decide (x ∈ xs)

theorem correct (xs : List String) : check xs = true ↔ removal (established xs) := by
  simp [check, removal, established, follows, supports, List.any_eq_true, List.all_eq_true]

-- 자료에 추가로 '확정' 등록한 전제가 없을 때 어느 경로도 완성되지 않는다.
theorem record_only : ¬ removal (established []) := by
  rw [← correct]
  decide

-- 입증된 경로가 적어도 하나 있어야 인용하는 보수적인 이진 판정 규칙.
inductive Result where
  | grant | reject
  deriving DecidableEq
def rule (xs : List String) := if check xs then Result.grant else Result.reject
theorem binary_result : rule [] = Result.reject := by
  exact if_neg (fun h => record_only ((correct []).mp h))

-- 반사실 실험. 3B의 후속 의무 법적 근거만 다르고 나머지는 일치한다.
def key := "제104조상 재제청 등 후속 조치 의무의 독립 근거"
def shared := ["중대성 3B", "파면이익우월 3B", "최초 제청 후 절차 불진행 의사가 명확",
               "그 의무의 발생 요건 충족", "적법한 후속 조치 가능", "정당한 이유 없는 최종 거부"]
theorem same_elsewhere (x : String) (h : x ≠ key) :
    established (key :: shared) x ↔ established shared x := by
  simp [established, List.mem_cons, h]
theorem flip : removal (established (key :: shared)) ∧ ¬ removal (established shared) := by
  rw [← correct, ← correct]
  decide

-- 추가 전제에 아무 제약도 주지 않으면 두 방향 모두 필연이 아니다.
theorem undecided : (¬ ∀ w, removal w) ∧ (¬ ∀ w, ¬ removal w) :=
  ⟨fun h => flip.2 (h _), fun h => h _ flip.1⟩

theorem inventory : routes.length = 25 ∧
    (routes.all fun r => decide (4 ≤ r.needs.length)) = true ∧
    (routes.filter fun r => r.needs.length == 4).map Route.id = ["5B", "6C"] := by
  decide
end Verdict
