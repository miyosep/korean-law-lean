import Strong

/- 기각의 필연성 검증. 규범적 가정은 Necessity.md에 공개한다.
   본안 심사가 가능한 경우에만 사용하며 퇴직 각하를 기각으로 세지 않는다. -/
namespace Necessity
open Grounds Strong
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384

-- 증거가 뒷받침하는지와 구별하여, 기존의 위법 단계가 충족되는지를 표시한다.
def breachAt (m : World) (i : String) :=
  ∃ r ∈ base, r.id = i ∧ supports r m

-- 국회 측에 유리한 46개 가정 중 추천의 실질적 무력화(3C)만 다시 열어 둔다.
-- 종전의 7개 가정은 이미 차감된 상태다.
def presume (m : World) := ∀ x, x ∉ (extra :: law) → m x
def overstep := "허용되는 행정 준비 범위 일탈"
def interfere := "타 법관의 독립적 판단에 대한 구체적 개입"
-- 단순 자료 열람과 달리 실제 독립적 판단에 대한 구체적 개입을 가정할 때만 적용.
def independence (m : World) := m interfere → m overstep

theorem prior_cut_fails : ¬ independence (allowExcept blocks) := by
  intro h
  exact h (by unfold allowExcept; decide) (by decide)

theorem twoC_data :
    ∃ r ∈ base, r.id = "2C" ∧ pending (extra :: law) r = [overstep] := by
  have ok : (base.any fun r => decide (r.id = "2C" ∧
      pending (extra :: law) r = [overstep])) = true := by decide
  simpa [List.any_eq_true] using ok

theorem twoC (m : World) (f : presume m) (i : independence m) : breachAt m "2C" := by
  obtain ⟨r, hr, eq, left⟩ := twoC_data
  refine ⟨r, hr, eq, ?_⟩
  intro x hx
  by_cases h : x ∈ extra :: law
  · have mem : x ∈ pending (extra :: law) r :=
      List.mem_filter.mpr ⟨hx,decide_eq_true h⟩
    rw [left] at mem
    have he : x = overstep := by simpa using mem
    rw [he]
    exact i (f interfere (by decide))
  · exact f x h

-- 논증마다 파면 이익을 자의적으로 켜지 않는다. 효과적인 대안의 존재와
-- 파면 자체로 인한 제도적 손실의 비교를 모든 경로에 동일하게 적용한다.
structure Case where
  m : World
  harm : World  -- 해당 위반의 구체적 중대성 평가
  linked : Prop -- 247~249쪽의 기능적 연결
  systemic : Prop -- 결합에 따른 중대한 헌법 질서 훼손
  adequateAlternative : Prop
  benefitDominates : Prop

def remedy (c : Case) := ¬ c.adequateAlternative ∧ c.benefitDominates
def serious (c : Case) (i : String) := breachAt c.m i ∧ c.harm i
def evalCase (c : Case) : Eval :=
  ⟨c.m, serious c, fun i => serious c i ∧ remedy c⟩
def individual (c : Case) := ∃ i, serious c i

-- 세 영역의 침해를 동시에 가정한 제한적 결합 경로. 유일한 해석으로 두지 않는다.
def patternOf (m : World) :=
  breachAt m "3B" ∧ breachAt m "2A" ∧ breachAt m "4B" ∧
  breachAt m "5B" ∧ breachAt m "6D"
def combined (c : Case) := patternOf c.m ∧ c.linked ∧ c.systemic
def remove (c : Case) := grant (evalCase c) ∨ (combined c ∧ remedy c)

theorem separate (c : Case) : grant (evalCase c) ↔ individual c ∧ remedy c := by
  constructor
  · rintro ⟨r, _, _, hs, _, hp⟩
    exact ⟨⟨r.id,hs⟩,hp⟩
  · rintro ⟨⟨j,h⟩,hp⟩
    obtain ⟨r,hr,eq,hb⟩ := h.1
    subst j
    exact ⟨r,hr,hb,h,h,hp⟩

theorem criterion (c : Case) :
    remove c ↔ (individual c ∨ combined c) ∧ remedy c := by
  unfold remove
  rw [separate]
  constructor
  · rintro (⟨h,p⟩ | ⟨h,p⟩)
    · exact ⟨Or.inl h,p⟩
    · exact ⟨Or.inr h,p⟩
  · rintro ⟨h,p⟩
    exact h.elim (fun a => Or.inl ⟨a,p⟩) (fun b => Or.inr ⟨b,p⟩)

-- 허용되는 사례 집합을 더 좁히더라도 아래 필요충분조건은 유지된다.
def inevitable (admitCase : Case → Prop) := ∀ c, admitCase c → ¬ remove c
theorem exact_test (a : Case → Prop) :
    inevitable a ↔ ∀ c, a c → remedy c → (¬ individual c ∧ ¬ combined c) := by
  constructor
  · intro h c hc hp
    exact ⟨fun hi => h c hc ((criterion c).mpr ⟨Or.inl hi,hp⟩),
           fun hj => h c hc ((criterion c).mpr ⟨Or.inr hj,hp⟩)⟩
  · intro h c hc hr
    obtain ⟨hi,p⟩ := (criterion c).mp hr
    exact hi.elim (h c hc p).1 (h c hc p).2

-- 인사, 회피, 예산 등 다른 법적 쟁점에 어떤 제약을 추가해도,
-- 2C의 중대한 독립 침해와 파면 필요성이 동시에 가능하면 기각은 필연이 아니다.
theorem barrier (a : Case → Prop) (c : Case) (hc : a c)
    (hf : presume c.m) (hi : independence c.m)
    (hh : c.harm "2C") (hp : remedy c) : ¬ inevitable a := by
  intro h
  exact ((exact_test a).mp h c hc hp).1 ⟨"2C",twoC c.m hf hi,hh⟩

-- 사실·위법성만 제약하는 임의의 추가 조건. 그 조건과 두 전제가 양립해야 한다.
theorem merits_only (policy : World → Prop) (m : World)
    (hf : presume m) (hi : independence m) (hm : policy m) :
    ¬ inevitable (fun c => policy c.m ∧ presume c.m ∧ independence c.m) :=
  barrier _ ⟨m,only "2C",False,False,False,True⟩ ⟨hm,hf,hi⟩ hf hi rfl
    ⟨fun h => h,trivial⟩

-- 동일한 사실과 법리 및 동일한 중대성. 3C 배제, 2C만 중대, 종합 주장 제외.
def narrow : World := fun x => x ∉ extra :: law ∨ x = overstep
def scenario (alternative : Prop) : Case :=
  ⟨narrow, only "2C", False, False, alternative, True⟩
theorem narrow_ok : presume narrow ∧ independence narrow ∧ ¬ narrow extra := by
  refine ⟨fun _ h => Or.inl h,fun _ => Or.inr rfl,?_⟩
  unfold narrow
  decide

theorem pair (alt : Prop) : remove (scenario alt) ↔ ¬ alt := by
  constructor
  · exact fun h => ((criterion _).mp h).2.1
  · intro hn
    exact (criterion _).mpr ⟨Or.inl ⟨"2C",twoC narrow narrow_ok.1 narrow_ok.2.1,rfl⟩,hn,trivial⟩

-- 결합 반례에서 전체 법리를 긍정할 필요 없이 다섯 경로에 필요한 것만 채택한다.
def cluster := ["3B","2A","4B","5B","6D"]
def common : World := fun x =>
  narrow x ∨ x ∈ ((base.filter (fun r => decide (r.id ∈ cluster))).bind Route.needs)
def groupCase : Case := ⟨common,no,True,True,False,True⟩

theorem cluster_valid : presume common ∧ independence common ∧ ¬ common extra := by
  refine ⟨fun _ h => Or.inl (Or.inl h),fun _ => Or.inl (Or.inr rfl),?_⟩
  unfold common narrow
  decide
theorem group_data : patternOf common := by
  have test (i : String) : breachAt common i ↔
      (base.any fun r => decide (r.id = i) && r.needs.all (fun x =>
        decide (x ∉ extra :: law ∨ x = overstep ∨ x ∈
          ((base.filter (fun s => decide (s.id ∈ cluster))).bind Route.needs)))) = true := by
    simp [breachAt, common, narrow, supports, List.any_eq_true, List.all_eq_true, or_assoc]
  unfold patternOf
  rw [test, test, test, test, test]
  decide

theorem combined_only : ¬ grant (evalCase groupCase) ∧ remove groupCase := by
  constructor
  · intro h
    obtain ⟨_,_,hn⟩ := ((separate _).mp h).1
    exact hn
  · exact Or.inr ⟨⟨group_data,trivial,trivial⟩,fun h => h,trivial⟩

-- 고정 사실과 제약을 만족하는 기각·인용 양쪽 사례를 직접 제시한다.
def compatible (c : Case) := presume c.m ∧ independence c.m ∧ ¬ c.m extra
theorem both : (∃ c, compatible c ∧ ¬ remove c) ∧ ¬ inevitable compatible := by
  exact ⟨⟨scenario True,narrow_ok,fun h => (pair True).mp h trivial⟩,
    fun h => h (scenario False) narrow_ok ((pair False).mpr (fun f => f))⟩
end Necessity
