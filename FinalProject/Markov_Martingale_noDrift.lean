import Mathlib
import FinalProject.Basic
open MeasureTheory Measure unitInterval
open scoped ENNReal

/- Based on Markov_Martingale.lean but human-edited to work with noDrift random walks  -/

namespace ProbabilityTheory

lemma measurable_randomWalk_noDrift (n : ℕ) : Measurable (randomWalk_noDrift n) := by
  unfold randomWalk_noDrift step_noDrift
  fun_prop

/-- The natural filtration of the random walk: `walkFiltration n = σ(S₀, S₁, …, Sₙ)`. -/
noncomputable def walkFiltration_noDrift : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
  Filtration.natural randomWalk_noDrift (fun n ↦ (measurable_randomWalk_noDrift n).stronglyMeasurable)


instance (p : I) : IsProbabilityMeasure (stepProduct_noDrift p) := by
  unfold stepProduct_noDrift; infer_instance

/-- The past `(S₀, …, Sₙ)` of the walk, bundled as a single random vector. -/
noncomputable def walkPast_noDrift (n : ℕ) (ω : ℕ → ℝ) : Set.Iic n → ℝ := fun j ↦ randomWalk_noDrift j ω

lemma measurable_walkPast_noDrift (n : ℕ) : Measurable (walkPast_noDrift n) :=
  Measurable.of_eval fun j ↦ measurable_randomWalk_noDrift j

lemma walkFiltration_eq_comap_noDrift (n : ℕ) :
    walkFiltration_noDrift n = MeasurableSpace.comap (walkPast_noDrift n) inferInstance :=
  Filtration.natural_eq_comap _ _ n

/-- The past `(S₀, …, Sₙ)` only depends on the first `n` steps, hence is independent of the
next step `Xₙ`. -/
lemma indepFun_walkPast_step_noDrift (p : I) (n : ℕ) :
    IndepFun (walkPast_noDrift n) (step_noDrift n) (stepProduct_noDrift p) := by
  have h := (iIndepFun_step_noDrift p).indepFun_finset (Finset.range n) {n}
    (by simp) (fun i ↦ by unfold step_noDrift; fun_prop)
  have hg : Measurable fun (y : Finset.range n → ℝ) (j : Set.Iic n) ↦
      ∑ i ∈ (Finset.range n).attach, if (i : ℕ) < j then y i else 0 := by fun_prop
  have hh : Measurable fun (y : ({n} : Finset ℕ) → ℝ) ↦ y ⟨n, by simp⟩ := by fun_prop
  refine (h.comp hg hh).congr (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ rfl)
  ext j
  simp only [walkPast_noDrift, Function.comp_apply, randomWalk_noDrift]
  rw [Finset.sum_attach (Finset.range n) (fun i ↦ if i < (j : ℕ) then step_noDrift i ω else 0),
    ← Finset.sum_filter]
  congr 1
  ext i
  have := j.2
  simp only [Set.mem_Iic] at this
  simp only [Finset.mem_range, Finset.mem_filter]
  omega

/-- **Markov property of the random walk.**
Conditionally on the past `σ(S₀, …, Sₙ)`, the next position `Sₙ₊₁` depends only on the
present `Sₙ`, and is distributed as `Sₙ + X` with `X ∼ randomStep p`:
for every bounded measurable `f`,
`𝔼[f(Sₙ₊₁) | S₀, …, Sₙ] = (y ↦ 𝔼[f(y + X)]) (Sₙ)` almost surely. -/
theorem randomWalk_markov_noDrift (p : I) (n : ℕ) {f : ℝ → ℝ} (hf : Measurable f)
    (hbdd : ∃ C, ∀ x, |f x| ≤ C) :
    (stepProduct_noDrift p)[fun ω ↦ f (randomWalk_noDrift (n + 1) ω) | walkFiltration_noDrift n]
      =ᵐ[stepProduct_noDrift p] fun ω ↦ ∫ x, f (randomWalk_noDrift n ω + x) ∂(randomStep_noDrift p) := by
  have hs : Measurable (step_noDrift n) := measurable_pi_apply n
  set X := walkPast_noDrift n with hX_def
  have hX : Measurable X := measurable_walkPast_noDrift n
  have hind : IndepFun X (step_noDrift n) (stepProduct_noDrift p) := indepFun_walkPast_step_noDrift p n
  -- hence the conditional distribution of `step n` given `X` is constant
  have hcd : condDistrib (step_noDrift n) X (stepProduct_noDrift p)
      =ᵐ[(stepProduct_noDrift p).map X] Kernel.const _ (randomStep_noDrift p) := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable
      hs.aemeasurable ?_
    rw [Measure.compProd_const, ← (hasLaw_step_noDrift p n).map_eq]
    exact (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable
      hs.aemeasurable).1 hind
  obtain ⟨C, hC⟩ := hbdd
  let F : (Set.Iic n → ℝ) × ℝ → ℝ := fun z ↦ f (z.1 ⟨n, le_refl n⟩ + z.2)
  have hF : Measurable F := hf.comp (by fun_prop)
  have hF_int : Integrable (fun ω ↦ F (X ω, step n ω)) (stepProduct_noDrift p) := by
    refine Integrable.of_bound (C := C) (hF.comp (hX.prodMk hs)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; exact hC _
  have key := condExp_prod_ae_eq_integral_condDistrib hX hs.aemeasurable
    hF.stronglyMeasurable hF_int
  rw [walkFiltration_eq_comap_noDrift]
  have hcd' := ae_of_ae_map hX.aemeasurable hcd
  filter_upwards [key, hcd'] with ω h1 h2
  convert h1 using 2
  ext ω'
  simp [F, X, walkPast_noDrift, randomWalk_succ_noDrift]
  exact (h2.trans (Kernel.const_apply _ _)).symm
  rfl


/-- Conditioning on any event about the past `(S₀, …, Sₙ)` which forces `Sₙ = x`, the
probability that `Sₙ₊₁ ∈ B` is `P(x + X ∈ B)` with `X ∼ randomStep p`. -/
lemma cond_walkPast_preimage_noDrift (p : I) (n : ℕ) (x : ℝ) {T : Set (Set.Iic n → ℝ)}
    (hT : MeasurableSet T) (hTx : ∀ y ∈ T, y ⟨n, le_refl n⟩ = x)
    (h0 : stepProduct_noDrift p (walkPast_noDrift n ⁻¹' T) ≠ 0) {B : Set ℝ} (hB : MeasurableSet B) :
    (stepProduct_noDrift p)[randomWalk_noDrift (n + 1) ⁻¹' B | walkPast_noDrift n ⁻¹' T]
      = randomStep_noDrift p ((x + ·) ⁻¹' B) := by
  have hB' : MeasurableSet ((x + ·) ⁻¹' B) := measurable_const_add x hB
  have hset : walkPast_noDrift n ⁻¹' T ∩ randomWalk_noDrift (n + 1) ⁻¹' B
      = walkPast_noDrift n ⁻¹' T ∩ step_noDrift n ⁻¹' ((x + ·) ⁻¹' B) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor <;> rintro ⟨hω, h⟩ <;> refine ⟨hω, ?_⟩ <;>
      have := hTx _ hω <;> simp only [walkPast_noDrift] at this <;>
      simpa [randomWalk_succ_noDrift, this] using h
  rw [cond_apply (measurable_walkPast_noDrift n hT), hset,
    (indepFun_walkPast_step_noDrift p n).measure_inter_preimage_eq_mul _ _ hT hB', ← mul_assoc,
    ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul, ← (hasLaw_step_noDrift p n).map_eq,
    Measure.map_apply (by unfold step_noDrift; fun_prop) hB']

/-- **Markov property, elementary form.** Conditioning on the whole path
`S₀ = x₀, …, Sₙ = xₙ` gives the same probability for `Sₙ₊₁ ∈ B` as conditioning on the
present `Sₙ = xₙ` alone, namely `P(xₙ + X ∈ B)` with `X ∼ randomStep p`. -/
theorem randomWalk_markov_cond_noDrift (p : I) (n : ℕ) (x : ℕ → ℝ) {B : Set ℝ} (hB : MeasurableSet B)
    (hx : stepProduct_noDrift p {ω | ∀ k ≤ n, randomWalk_noDrift k ω = x k} ≠ 0) :
    (stepProduct_noDrift p)[randomWalk_noDrift (n + 1) ⁻¹' B | {ω | ∀ k ≤ n, randomWalk_noDrift k ω = x k}]
      = (stepProduct_noDrift p)[randomWalk_noDrift (n + 1) ⁻¹' B | randomWalk_noDrift n ⁻¹' {x n}] ∧
    (stepProduct_noDrift p)[randomWalk_noDrift (n + 1) ⁻¹' B | randomWalk_noDrift n ⁻¹' {x n}]
      = randomStep_noDrift p ((x n + ·) ⁻¹' B) := by
  -- both conditioning events are events about the past `(S₀, …, Sₙ)` forcing `Sₙ = xₙ`
  have hA : {ω | ∀ k ≤ n, randomWalk_noDrift k ω = x k}
      = walkPast_noDrift n ⁻¹' {y | ∀ j : Set.Iic n, y j = x j} := by
    ext ω
    simp [walkPast_noDrift]
  have hT₁ : MeasurableSet {y : Set.Iic n → ℝ | ∀ j, y j = x j} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_eq_fun (measurable_pi_apply j)
      measurable_const
  have hSn : randomWalk_noDrift n ⁻¹' {x n} = walkPast_noDrift n ⁻¹' {y | y ⟨n, le_refl n⟩ = x n} := rfl
  have hT₂ : MeasurableSet {y : Set.Iic n → ℝ | y ⟨n, le_refl n⟩ = x n} :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have h₀ : stepProduct_noDrift p (randomWalk_noDrift n ⁻¹' {x n}) ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 hx) (measure_mono fun ω hω ↦ ?_))
    exact hω n le_rfl
  have h₂ := cond_walkPast_preimage_noDrift p n (x n) hT₂ (fun y hy ↦ hy) (hSn ▸ h₀) hB
  rw [← hSn] at h₂
  refine ⟨?_, h₂⟩
  rw [h₂, hA]
  exact cond_walkPast_preimage_noDrift p n (x n) hT₁ (fun y hy ↦ hy _) (hA ▸ hx) hB

/- This is for general p -/

theorem randomWalk_martingale_noDrift :
    Martingale randomWalk_noDrift walkFiltration_noDrift (stepProduct_noDrift p) := by
  refine martingale_of_condExp_sub_eq_zero_nat ?_ ?_ ?_
  exact Filtration.stronglyAdapted_natural ?_
  unfold randomWalk_noDrift
  intro n
  exact integrable_finsetSum _ (fun k _ ↦ integrable_step_noDrift p k)
  intro n
  have h : randomWalk_noDrift (n + 1) - randomWalk_noDrift n = step_noDrift n := by
    ext ω
    simp [randomWalk_succ_noDrift]
  rw [h]
  refine (condExp_indep_eq (m₁ := MeasurableSpace.comap (step n) inferInstance)
    (m₂ := walkFiltration_noDrift n) (measurable_pi_apply n).comap_le (walkFiltration_noDrift.le n)
    ?_ ?_).trans ?_
  exact (comap_measurable (step n)).stronglyMeasurable
  rw [walkFiltration_eq_comap_noDrift]
  exact (IndepFun_iff_Indep _ _ _).1 (indepFun_walkPast_step_noDrift p n).symm
  refine Filter.EventuallyEq.of_eq (funext fun _ ↦ ?_)
  rw [(hasLaw_step_noDrift p n).integral_eq, expectation_step_noDrift p]
  rfl




end ProbabilityTheory
