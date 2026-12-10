import Mathlib
open MeasureTheory Measure unitInterval
open scoped ENNReal

/- Starting point with some basic probability
   and theorems about random walks. Defines two random walks:
   basic, which have probability p of +1 and (1-p) of -1,
   and "noDrift", which subtracts by the mean (2p-1) each time
   so the mean is zero. -/

namespace ProbabilityTheory

noncomputable def randomStep (p : I) : Measure ℝ :=
  bernoulliMeasure 1 (-1) p

instance (p : I) : IsProbabilityMeasure (randomStep p) := by
  unfold randomStep; infer_instance

lemma randomStep_zero : randomStep 0 = dirac (-1) := by
  simp [randomStep]

lemma randomStep_one : randomStep 1 = dirac 1 := by
  simp [randomStep]

noncomputable def half : I := ⟨1 / 2, by norm_num⟩

lemma expectation_step (p : I) : ∫ x, x ∂(randomStep p) = 2 * (p : ℝ) - 1 := by
  rw [randomStep, integral_bernoulliMeasure (f := fun x ↦ x)]
  simp
  ring

lemma expectation_half : ∫ x, x ∂(randomStep half) = 0 := by
  simp [expectation_step]
  unfold half /- this one makes you do this but not variance_half -/
  ring

lemma variance_half : ∫ x, x^2 ∂(randomStep half) = 1 := by
  rw [randomStep, integral_bernoulliMeasure (f := fun x ↦ x^2)]
  simp

lemma variance_step (p : I) : ∫ x, (x - (2 * (p : ℝ) - 1))^2 ∂(randomStep p) = 4 * (p : ℝ) * (1 - p : ℝ) := by
  rw [randomStep, integral_bernoulliMeasure (f := fun x ↦ (x - (2 * (p : ℝ) - 1))^2)]
  ring

lemma variance_step' (p : I) : variance id (randomStep p) = 4 * (p : ℝ) * (1 - p : ℝ) := by
  rw [variance_eq_integral measurable_id.aemeasurable]
  simp only [id_eq]
  rw [expectation_step, randomStep,
    integral_bernoulliMeasure (f := fun x ↦ (x - (2 * (p : ℝ) - 1))^2)]
  ring

noncomputable def stepProduct (p : I) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ randomStep p)

/- seems redundant but is necessary for all the integrability stuff later-/
def step (i : ℕ) (ω : ℕ → ℝ) : ℝ := ω i

noncomputable def randomWalk (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, step i ω

lemma hasLaw_step (p : I) (i : ℕ) : HasLaw (step i) (randomStep p) (stepProduct p) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ randomStep p) i).hasLaw

lemma iIndepFun_step (p : I) : iIndepFun step (stepProduct p) :=
  iIndepFun_infinitePi (X := fun _ x ↦ x) (by fun_prop)

lemma randomWalk_zero (ω : ℕ → ℝ) : randomWalk 0 ω = 0 := by
  simp [randomWalk]

lemma randomWalk_succ (n : ℕ) (ω : ℕ → ℝ) :
  randomWalk (n + 1) ω = randomWalk n ω + step n ω := by
  simp [randomWalk, Finset.sum_range_succ]

/- Claude generated -/
lemma integrable_step (p : I) (i : ℕ) : Integrable (step i) (stepProduct p) := by
  have h := integrable_bernoulliMeasure (1 : ℝ) (-1) p id
  rw [← randomStep, ← (hasLaw_step p i).map_eq,
    integrable_map_measure aestronglyMeasurable_id (hasLaw_step p i).aemeasurable] at h
  exact h

lemma expectation_randomWalk (p : I) (n : ℕ) :
    ∫ ω, randomWalk n ω ∂(stepProduct p) = 2 * n * (p : ℝ) - n := by
  unfold randomWalk
  rw [integral_finsetSum _ (fun i _ ↦ integrable_step p i)]
  simp [(hasLaw_step p _).integral_eq, expectation_step]
  ring

lemma memLp_step (p : I) (i : ℕ) : MemLp (step i) 2 (stepProduct p) := by
  refine (hasLaw_step p i).memLp ?_
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
  exact integrable_bernoulliMeasure _ _ _ _

lemma variance_balancedWalk (n : ℕ) :
    variance (randomWalk n) (stepProduct half) = (n : ℝ) := by
  have h : randomWalk n = ∑ i ∈ Finset.range n, step i := by
    ext ω; simp [randomWalk]
  rw [h, IndepFun.variance_sum (fun i _ ↦ memLp_step half i)
    (fun i _ j _ hij ↦ (iIndepFun_step half).indepFun hij)]
  simp only [(hasLaw_step half _).variance_eq, variance_step']
  simp [half]
  norm_num

/- Human generated -/
lemma variance_randomWalk (n : ℕ) :
    variance (randomWalk n) (stepProduct p) = 4 * n * (p : ℝ) * (1 - p : ℝ) := by
  have h : randomWalk n = ∑ i ∈ Finset.range n, step i := by
    ext ω; simp [randomWalk]
  rw [h, IndepFun.variance_sum (fun i _ ↦ memLp_step p i)
    (fun i _ j _ hij ↦ (iIndepFun_step p).indepFun hij)]
  simp [(hasLaw_step p _).variance_eq, variance_step']
  ring

/- This is mainly a check of understanding -/
noncomputable def randomStep_noDrift (p : I) : Measure ℝ :=
  bernoulliMeasure (2-2*(p:ℝ)) (-2*(p:ℝ)) p

instance (p : I) : IsProbabilityMeasure (randomStep_noDrift p) := by
  unfold randomStep_noDrift; infer_instance

lemma expectation_step_noDrift (p : I) : ∫ x, x ∂(randomStep_noDrift p) = 0 := by
  rw [randomStep_noDrift, integral_bernoulliMeasure (f := fun x ↦ x)]
  simp
  ring

lemma variance_step_noDrift (p : I) : variance id (randomStep_noDrift p)
    = 4 * (p : ℝ) * (1 - p : ℝ) := by
  rw [variance_eq_integral measurable_id.aemeasurable]
  simp only [id_eq]
  rw [expectation_step_noDrift, randomStep_noDrift]
  simp
  rw [integral_bernoulliMeasure (f := fun x ↦ x^2)]
  ring

noncomputable def stepProduct_noDrift (p : I) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ randomStep_noDrift p)

/- seems redundant but is necessary for all the integrability stuff later-/
def step_noDrift (i : ℕ) (ω : ℕ → ℝ) : ℝ := ω i

noncomputable def randomWalk_noDrift (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, step_noDrift i ω

lemma hasLaw_step_noDrift (p : I) (i : ℕ) : HasLaw (step_noDrift i) (randomStep_noDrift p) (stepProduct_noDrift p) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ randomStep_noDrift p) i).hasLaw

lemma iIndepFun_step_noDrift (p : I) : iIndepFun step_noDrift (stepProduct_noDrift p) :=
  iIndepFun_infinitePi (X := fun _ x ↦ x) (by fun_prop)

lemma integrable_step_noDrift (p : I) (i : ℕ) : Integrable (step_noDrift i) (stepProduct_noDrift p) := by
  have h := integrable_bernoulliMeasure (2-2*(p:ℝ)) (-2*(p:ℝ)) p id
  rw [← randomStep_noDrift, ← (hasLaw_step_noDrift p i).map_eq,
    integrable_map_measure aestronglyMeasurable_id (hasLaw_step_noDrift p i).aemeasurable] at h
  exact h

lemma randomWalk_succ_noDrift (n : ℕ) (ω : ℕ → ℝ) :
  randomWalk_noDrift (n + 1) ω = randomWalk_noDrift n ω + step_noDrift n ω := by
  simp [randomWalk_noDrift, Finset.sum_range_succ]


lemma expectation_randomWalk_noDrift (p : I) (n : ℕ) :
    ∫ ω, randomWalk_noDrift n ω ∂(stepProduct_noDrift p) = 0 := by
  unfold randomWalk_noDrift
  rw [integral_finsetSum _ (fun i _ ↦ integrable_step_noDrift p i)]
  simp [(hasLaw_step_noDrift p _).integral_eq, expectation_step_noDrift]


lemma memLp_step_noDrift (p : I) (i : ℕ) : MemLp (step_noDrift i) 2 (stepProduct_noDrift p) := by
  refine (hasLaw_step_noDrift p i).memLp ?_
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
  exact integrable_bernoulliMeasure _ _ _ _

lemma variance_randomWalk_noDrift (n : ℕ) :
    variance (randomWalk_noDrift n) (stepProduct_noDrift p) = 4 * n * (p : ℝ) * (1 - p : ℝ) := by
  have h : randomWalk_noDrift n = ∑ i ∈ Finset.range n, step_noDrift i := by
    ext ω; simp [randomWalk_noDrift]
  rw [h, IndepFun.variance_sum (fun i _ ↦ memLp_step_noDrift p i)
      (fun i _ j _ hij ↦ (iIndepFun_step_noDrift p).indepFun hij)]
  simp [(hasLaw_step_noDrift p _).variance_eq, variance_step_noDrift]
  ring






end ProbabilityTheory
