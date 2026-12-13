import Necessity
namespace Evidence
open Strong Grounds
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

-- A=1 ... D=4. 등급은 자료 접근 상태에 관한 수동 입력이다.
def evidence : List (String × Nat) := [
  ("영장주의 침해가 당시 법원 기능에 준 구체적 위험", 3),
  ("위험 인식 및 적시 대응 가능", 3),
  ("내부 지시 포함 실효적 전달 부재", 4),
  ("사건 당시 열흘 원칙의 적용", 2),
  ("단축에 따른 대법관 숙의 기회 실질 침해", 3),
  ("단축에 따른 방어권 실질 침해", 3),
  ("대체 진술 기회로도 해소 안 됨", 4),
  ("주심 배당 전 본인의 검토 지시", 3),
  ("타 법관의 독립적 판단에 대한 구체적 개입", 4),
  ("협의 경과를 반영해도 해당 기간 도과", 3),
  ("본인에게 귀속되는 회피 가능한 지연", 3),
  ("최초 제청 후 절차 불진행 의사가 명확", 3),
  ("그 의무의 발생 요건 충족", 3),
  ("적법한 후속 조치 가능", 3),
  ("후보자에 대한 추천 무효화 동의 요청", 2),
  ("본인의 지시 또는 인식하고도 방치", 4),
  ("연락이 추천위 추천을 실질적으로 무력화", 3),
  ("본인 형사책임과 판단 법리의 구체적 중첩", 3),
  ("본인의 제18조 사유 인식", 4),
  ("본인의 회부·기일 지정으로 기한 도과", 3),
  ("기한 준수 가능한 대안 존재", 3),
  ("비교 사건의 절차 조건이 본질적으로 동일", 3),
  ("본인의 상반된 기한 운용", 3),
  ("개최된 회의의 일반증인 불출석", 2),
  ("적법한 요구와 통상 7일 전 송달", 4),
  ("해당 회의 불출석", 2),
  ("무단 이석", 3),
  ("해당 질문 답변 거부", 2),
  ("해당 답변으로 기존 범죄가 드러날 위험 없음", 4),
  ("격려금 관여에 관한 진술의 객관적 허위", 3),
  ("본인에게 귀속되는 발언 경위", 2),
  ("해당 세목의 목적과 실제 지급 용도의 불일치", 2),
  ("본인 승인·결정", 4),
  ("시정 가능 시점 이후 방치", 3),
  ("업무추진비의 구체적 목적 외 집행", 3),
  ("본인의 고의적 왜곡 지시 또는 용인", 4),
  ("실제 재정통제 침해", 3),
  ("귀속 식사가액 5만원 초과", 3),
  ("본인 귀속 언론인 식사 제공", 2),
  ("수령자가 법 적용 대상", 2),
  ("수령자의 직무 관련성", 3),
  ("사교·의례 등 해당 예외 목적 불충족", 4),
  ("허위 인식", 4),
  ("국회 검증의 실질 방해", 3),
  ("같은 격려금 집행에 대한 검증", 2),
  ("거부·진술이 책임 회피의 수단으로 기능", 3),
  ("해제 전 공식 공표 부재", 1),
  ("본인이 준비기간 단축 결정", 3),
  ("추천 후 209일 경과", 2),
  ("회피 없이 심리에 관여", 1),
  ("본인 선서 거부", 1),
  ("격려금 실제 집행", 1),
  ("국회 제출 집행내역 불일치", 1)]

-- 이전 실험에서 차감했던 전제도 원래 경로에 복원한다.
def restoreGiven (i : String) : List String :=
  match i with
  | "1B" => ["해제 전 공식 공표 부재"]
  | "2A" | "2B" => ["본인이 준비기간 단축 결정"]
  | "3A" => ["추천 후 209일 경과"]
  | "4A" => ["회피 없이 심리에 관여"]
  | "5B" => ["본인 선서 거부"]
  | "6A" | "6B" => ["격려금 실제 집행"]
  | "6D" => ["국회 제출 집행내역 불일치"]
  | "5B+5D+6A" | "5B+5D+6B" => ["본인 선서 거부","격려금 실제 집행"]
  | _ => []

def level (x : String) := (evidence.lookup x).getD 99
def screen (n : Nat) (legal : List String) (promote : List String := []) :=
  (base.filter fun r => (restoreGiven r.id ++ r.needs).all fun x =>
    decide (level x ≤ n ∨ x ∈ legal ∨ x ∈ promote)).map Route.id

def aggregate (ids : List String) := Necessity.cluster.all (fun i => ids.contains i)
def tier1 : List String := ["5B"]
def tier2 : List String := ["5A-기관","5B"]
def tier3 : List String := ["1B","2A","3A","3B","4B","4C","5A-기관","5A-이석","5B","5D","6B","6C","6E-가액"]
def tier4 : List String := ["1A","1B","2A","2B","2C","3A","3B","3C","4A","4B","4C","5A-증인","5A-기관","5A-이석","5B","5C","5D","6A","6B","6C","6D","6E-가액","6E-목적","5B+5D+6A","5B+5D+6B"]
-- 실험의 전체 문자열 대응은 verify.py에서도 독립 검산한다.
theorem test1 : screen 1 law = tier1 := by decide
theorem test2 : screen 2 law = tier2 := by decide
theorem test3 : screen 3 law = tier3 := by decide
theorem test4 : screen 4 law = tier4 := by decide
theorem combined : aggregate tier3 = false ∧ aggregate tier4 = true := by decide
theorem noLaw : screen 2 [] = [] := by decide

-- 판례의 요소를 요약한 두 개의 가설. 특정 사건이나 직책을 분기 조건으로 쓰지 않는다.
structure Factors where
  breach : Bool
  attack : Bool -- 핵심 기능을 직접 침해하는 권한 행사
  persistent : Bool -- 시정 없이 의식적으로 이어진 위반
  impairment : Bool -- 견제 기능에 대한 실질 손상
  danger : Bool -- 실손상과 구분한 구체적 중대 위험
  balance : Bool -- 직위별 파면 손실을 압도하는 이익

def judge (riskEnough : Bool) (f : Factors) :=
  f.breach && f.balance && (f.attack ||
    (f.persistent && (f.impairment || (riskEnough && f.danger))))

-- 사건번호와 순서는 Evidence.md 판례표. 의견이 갈리거나 각하된 사건은 제외.
def controls : List (Factors × Bool) := [
  (⟨true,false,false,false,false,true⟩,false),
  (⟨true,false,true,true,true,true⟩,true),
  (⟨false,false,false,false,false,true⟩,false),
  (⟨true,false,false,false,false,true⟩,false),
  (⟨true,false,false,false,false,true⟩,false),
  (⟨true,true,false,false,true,true⟩,true),
  (⟨true,true,false,false,true,true⟩,true)]
def fits (rule : Factors → Bool) := controls.all fun p => rule p.1 == p.2
theorem replay (r : Bool) : fits (judge r) = true := by cases r <;> decide

-- 25개 위법 단계와 별도 종합 경로를 연결한다. 보충 변수는 사실 인정과 별도.
structure Context where
  direct : List String
  continued : List String
  damage : List String
  risk : List String
  linked : Bool
  systemic : Bool
  balance : Bool

def overlaps (ids xs : List String) := xs.any fun i => ids.contains i
def profile (ids : List String) (c : Context) : Factors :=
  let group := aggregate ids && c.linked && c.systemic
  let ongoing := ids.filter fun i => c.continued.contains i
  ⟨!ids.isEmpty, group || overlaps ids c.direct, !ongoing.isEmpty,
    overlaps ongoing c.damage, overlaps ongoing c.risk, c.balance⟩

-- A+B의 두 경로에 관하여 핵심 기능의 직접 침해와 같은 경로의 지속적 손상·위험이
-- 인정되지 않는 한 법적 평가와 형량에 무관하게 두 규칙 모두 파면하지 않는다.
theorem limited (ids : List String) (c : Context) (r : Bool)
    (direct : (profile ids c).attack = false)
    (loss : (profile ids c).impairment = false)
    (risk : (profile ids c).danger = false) :
    judge r (profile ids c) = false := by simp [judge,direct,loss,risk]

def restrained : Context := ⟨[],["5B"],[],[],true,true,true⟩
def dangerOnly : Context := { restrained with risk := ["5B"] }
def pressure : Context := { restrained with direct := ["2C"] }
-- 의식적인 지속도 확인되지 않으면 자료 제출 거부 비교군과 특성값이 동일하다.
def isolated : Context := { restrained with continued := [] }
theorem analog (rule : Factors → Bool) (h : fits rule = true) :
    rule (profile (screen 2 law) isolated) = false := by
  rw [test2]
  have e : profile tier2 isolated = ⟨true,false,false,false,false,true⟩ := by rfl
  rw [e]
  have hm : ((⟨true,false,false,false,false,true⟩ : Factors),false) ∈ controls := by
    exact List.Mem.head _
  exact of_decide_eq_true (by simpa using (List.all_eq_true.mp h _ hm))

theorem divergent (f : Factors) :
    (judge false f ≠ judge true f) ↔
      (f.breach ∧ f.balance ∧ !f.attack ∧ f.persistent ∧ !f.impairment ∧ f.danger) := by
  cases f with
  | mk b a p i d n =>
    cases b <;> cases a <;> cases p <;> cases i <;> cases d <;> cases n <;> decide
theorem baseline (r : Bool) : judge r (profile tier2 restrained) = false := by
  cases r <;> decide
theorem disagreement :
    judge false (profile tier2 dangerOnly) = false ∧
    judge true (profile tier2 dangerOnly) = true := by decide
theorem notForced :
    ¬ (∀ rule : Factors → Bool, fits rule = true → rule (profile tier2 dangerOnly) = false) := by
  intro h
  exact Bool.noConfusion ((h _ (replay true)).symm.trans disagreement.2)

def instruction := "주심 배당 전 본인의 검토 지시"
theorem orderAlone : screen 2 law [instruction] = tier2 := by decide
theorem interference :
    screen 2 law [instruction,Necessity.interfere] = "2C" :: tier2 := by decide
theorem seriousPressure (r : Bool) :
    judge r (profile (screen 2 law [instruction,Necessity.interfere]) pressure) = true := by
  rw [interference]
  cases r <;> decide
theorem collective (r : Bool) :
    judge r (profile tier3 restrained) = false ∧
    judge r (profile tier4 restrained) = true := by cases r <;> decide
end Evidence
