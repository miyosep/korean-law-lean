import Grounds

/- 2026-12-13. C/S/L 번호와 법리의 한계는 Authorities.md 참조.
   재판례의 적용 범위는 사람이 정한 입력이다. 기초 가정 7개는 기존과 같다. -/
namespace Review
open Grounds

-- C1, S1. 포고령의 영장주의 위반을 인정해도 별도 공표 의무가 도출되지 않는다.
def notice (warrantBreach danger aware duty omitted unjustified : Prop) :=
  warrantBreach ∧ danger ∧ aware ∧ duty ∧ omitted ∧ unjustified
theorem no_automatic_notice : ¬ notice True True True False True True := by simp [notice]

-- C7, S3. 신속심리 예외가 내규 위반 경로를 막아도 독립된 방어권 경로는 남는다.
def process (exception deliberationLoss bindingNotice lostOpportunity noAlternative pressure : Prop) :=
  (¬ exception ∧ deliberationLoss) ∨
  (bindingNotice ∧ lostOpportunity ∧ noAlternative) ∨ pressure
theorem even_with_exception (d n l a p : Prop) :
    process True d n l a p ↔ (n ∧ l ∧ a) ∨ p := by simp [process]

-- C4의 적용 대상과 L1 제104조의 의무주체는 다르다.
def electionDuty (eligible clean : Prop) := eligible ∧ clean
def renewed (clear continuing available refused : Prop) :=
  clear ∧ continuing ∧ available ∧ refused
theorem different_offices : electionDuty True True ∧ ¬ renewed True False True True := by
  simp [electionDuty, renewed]

-- S6은 제18조 기피 원인에 관한 판단이다. 개인적 인식은 논쟁적인 추가 전제다.
def objective (overlap reasonable stayed : Prop) := overlap ∧ reasonable ∧ stayed
def subjective (overlap reasonable stayed aware : Prop) :=
  objective overlap reasonable stayed ∧ aware
theorem recusal_gap (o r s a : Prop) :
    (objective o r s ∧ ¬ subjective o r s a) ↔ (objective o r s ∧ ¬ a) := by
  constructor
  · exact fun h => ⟨h.1, fun ha => h.2 ⟨h.1, ha⟩⟩
  · exact fun h => ⟨h.1, fun hs => h.2 hs.2⟩

-- S8, S9. 일반 증인 불출석의 통상 7일 송달 조건만 검사한다.
-- 같은 달 일자, 송달 특례·다른 방식의 적법한 요구는 제외한다.
def timely (service hearing : Nat) := service + 7 ≤ hearing
theorem may_service (d : Nat) (issued : 7 ≤ d) :
    timely d 14 ↔ d = 7 := by unfold timely; omega
theorem september_service (d : Nat) (issued : 22 ≤ d) :
    timely d 30 ↔ d = 22 ∨ d = 23 := by unfold timely; omega
theorem issue_is_not_delivery :
    ∃ a b : Nat, 7 ≤ a ∧ 7 ≤ b ∧ timely a 14 ∧ ¬ timely b 14 :=
  ⟨7, 8, by unfold timely; omega⟩

-- L5. 필수 요소만 추린 선서 관문. 별도 보고의무 경로에 그대로 쓰지 않는다.
def oathGate (sworn falseStatement : Prop) := sworn ∧ falseStatement
theorem unsworn (p : Prop) : ¬ oathGate False p := by simp [oathGate]

-- L7, L8. 소추안 231쪽의 총액을 균등 분담한 단일 식사 가정.
-- 금액은 정수 곱셈으로 비교한다. 1회 100만원·연간 300만원 초과는 별도다.
def over (n : Nat) := 525000 > 50000 * n
theorem meal_boundary (n : Nat) (hn : 0 < n) :
    over n ↔ 1 ≤ n ∧ n ≤ 10 := by unfold over; omega
theorem meal_counts : over 7 ∧ ¬ over 11 := by unfold over; omega
def meal (covered related social otherException : Prop) (n : Nat) :=
  covered ∧ related ∧ ¬ otherException ∧ ¬ (social ∧ ¬ over n)
theorem meal_seven (c r s e : Prop) :
    meal c r s e 7 ↔ c ∧ r ∧ ¬ e := by simp [meal, meal_counts.1]
theorem meal_eleven (c r s e : Prop) :
    meal c r s e 11 ↔ c ∧ r ∧ ¬ e ∧ ¬ s := by simp [meal, meal_counts.2]
theorem price_alone : ¬ meal True False True False 7 ∧ meal True True False False 11 := by
  rw [meal_seven, meal_eleven]; simp

-- C3. 임기 만료 퇴직 법관 각하의견을 적용하는 조건부 절차 모형.
-- C5, C8. 위법 판단에서 중대성 판단을 생략하지 않는다.
def eligible (retired : Prop) (rs : Rules) (w : World) := ¬ retired ∧ follows (solo rs) w
theorem retirement (rs : Rules) (w : World) : ¬ eligible True rs w := by simp [eligible]
theorem gravity (rs : Rules) (w : World) (t : Prop) (h : eligible t rs w) :
    ∃ r ∈ rs, supports r w ∧ w ("중대성 " ++ r.id) ∧ w ("파면이익우월 " ++ r.id) :=
  (solo_iff rs w).mp h.2

-- 선례로 뒷받침되는 일반론은 이 사건의 잔여 요건과 분리한다.
def reviewAtom (x : String) : List String :=
  match x with
  | "영장·재판 기능에 구체적 위험" => ["영장주의 침해가 당시 법원 기능에 준 구체적 위험"]
  | "열흘 원칙 적용 및 상위법상 절차 보장 의무" =>
    ["사건 당시 열흘 원칙의 적용", "내규 위반과 헌법·법률상 의무 위반의 연결"]
  | "쟁점에 대한 의견 제출 보장 의무" => ["이 상고심 쟁점에 별도 의견 기회를 줄 의무"]
  | "합리적 기간 내 제청 의무와 그 기간 도과" =>
    ["최초 제청의 구체적 기한 근거", "협의 경과를 반영해도 해당 기간 도과"]
  | "최초 제청 후에도 후속 구성 의무 존속" =>
    ["제104조상 재제청 등 후속 조치 의무의 독립 근거", "그 의무의 발생 요건 충족"]
  | "단순 의사 확인을 넘어 추천위 존중 의무 위반" => ["연락이 추천위 추천을 실질적으로 무력화"]
  | "객관적으로 불공평한 재판 우려" => ["통상인이 구체적 관계에서 불공평을 합리적으로 의심할 사정"]
  | "단순 기한 도과를 넘는 신속재판권 침해" =>
    ["해당 특별법 기한의 효과", "공정 심리에 필요한 기간을 넘는 부당 지연과 권리 침해"]
  | "차별적 운용으로 평등권 침해" => ["구체적 비교 대상자·불이익과 평등권 침해의 연결"]
  | "해당 질문에 형사상 불이익 등 거부 사유 없음" =>
    ["해당 답변으로 기존 범죄가 드러날 위험 없음", "다른 정당한 증언 거부 사유 없음"]
  -- 210쪽의 가중 논증. 허위 발언이 별도 위법이어야만 가중 가능한 것으로 보지 않는다.
  | "선서와 별개의 진실 보고 의무" => ["허위 발언과 선서 거부 사이의 가중 관련성"]
  | "지출 근거 부재 및 세출 목적 외 사용" =>
    ["격려금 지급 근거 부재", "해당 세목의 목적과 실제 지급 용도의 불일치"]
  | "정확한 자료 제출 의무와 재정통제 침해" =>
    ["해당 자료의 정확한 제출 의무", "실제 재정통제 침해"]
  | _ => [x]

def revise (r : Route) : Rules :=
  match r.id with
  | "5A" => [
    ⟨"5A-증인", ["개최된 회의의 일반증인 불출석", "적법한 요구와 통상 7일 전 송달",
                 "별도의 출석 면제·정당한 이유 없음"]⟩,
    ⟨"5A-기관", ["국회법상 기관장 출석 의무 및 적법 요구", "해당 회의 불출석", "별도의 출석 면제·정당한 이유 없음"]⟩,
    ⟨"5A-이석", ["계속 출석 의무 존속", "무단 이석", "별도의 출석 면제·정당한 이유 없음"]⟩]
  -- 제63조 독립 경로. 고의나 감독 방해를 모든 품위손상 사건의 법정요건으로 넣지 않는다.
  | "5D" => [⟨"5D", ["격려금 관여에 관한 진술의 객관적 허위", "본인에게 귀속되는 발언 경위",
    "제63조상 구체적 맥락에서 공직 신뢰를 실추시킬 우려"]⟩]
  | "6E" =>
    let common := ["본인 귀속 언론인 식사 제공", "수령자가 법 적용 대상", "수령자의 직무 관련성",
                   "청탁금지법상 다른 예외도 없음"]
    [⟨"6E-가액", "귀속 식사가액 5만원 초과" :: common⟩,
     ⟨"6E-목적", "사교·의례 등 해당 예외 목적 불충족" :: common⟩]
  | _ => [⟨r.id, r.needs.bind reviewAtom⟩]

def updated (rs : Rules) := (residual givenFacts rs).bind revise
def models := (allSix ++ [linked]).map updated
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
theorem verified : (models.all fun rs => !rs.isEmpty && nonempty rs && audit rs && audit (solo rs)) = true := by decide

theorem no_automatic_breach (rs : Rules) (h : rs ∈ models) :
    ¬ follows rs (fun _ => False) := by
  have ok := List.all_eq_true.mp verified rs h
  simp only [Bool.and_eq_true] at ok
  exact insufficient ok.1.1.2

theorem removal_minimal (rs : Rules) (h : rs ∈ models)
    (r : Route) (hr : r ∈ solo rs) :
    follows (solo rs) (assumed r) ∧ ∀ x ∈ r.needs, ¬ follows (solo rs) (omit r x) := by
  have ok := List.all_eq_true.mp verified rs h
  simp only [Bool.and_eq_true] at ok
  exact minimal ok.2 r hr

theorem no_aggravation :
    remaining (updated linked) ["허위 발언과 선서 거부 사이의 가중 관련성"] = [] ∧
    remaining (updated assembly) ["해당 선서에 거부권 및 기타 정당한 이유 없음"] =
       ["5A-증인","5A-기관","5A-이석","5C","5D"] := by decide

theorem no_connection :
    remaining (updated funds) ["수령자의 직무 관련성"] = ["6A","6B","6C","6D"] := by decide

theorem no_renewal :
    remaining (updated appointment) ["제104조상 재제청 등 후속 조치 의무의 독립 근거"] =
      ["3A","3C"] := by decide

theorem no_public_duty :
    remaining (updated martial) ["별도 대국민 공표 의무"] = ["1A"] := by decide

theorem election_exception :
    remaining (updated election) ["신속심리 예외 불성립"] = ["2B","2C"] := by decide

theorem no_subjective_awareness :
    remaining (updated (trial false)) ["본인의 제18조 사유 인식"] = ["4B","4C"] ∧
    remaining (updated (trial true)) ["본인의 제18조 사유 인식"] = ["4A","4B","4C"] := by decide

def showGroup (rs : Rules) := String.intercalate "\n" ((solo rs).map fun r =>
    r.id ++ " | " ++ String.intercalate " ∧ " r.needs)

-- 이 검사는 계산 결과를 출력한다. verify.py에서 내용과 누락을 검사한다.
#eval IO.println (String.intercalate "\n" (models.map showGroup))
#eval IO.println (models.all fun rs => !rs.isEmpty && nonempty rs && audit rs && audit (solo rs))
end Review
