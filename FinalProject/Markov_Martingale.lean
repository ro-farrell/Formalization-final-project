import Mathlib
import FinalProject.Basic
open MeasureTheory Measure unitInterval
open scoped ENNReal

/- Almost entirely Claude-generated. Proves Markov and martingale
  properties of basic random walks  -/

namespace ProbabilityTheory

lemma measurable_randomWalk (n : ℕ) : Measurable (randomWalk n) := by
  unfold randomWalk step
  fun_prop

lemma strongly_measurable_randomWalk (n : ℕ) : StronglyMeasurable (randomWalk (n +1)) := by
  unfold randomWalk step
  fun_prop

/-- The natural filtration of the random walk: `walkFiltration n = σ(S₀, S₁, …, Sₙ)`. -/
noncomputable def walkFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
  Filtration.natural randomWalk (fun n ↦ (measurable_randomWalk n).stronglyMeasurable)


instance (p : I) : IsProbabilityMeasure (stepProduct p) := by
  unfold stepProduct; infer_instance

/-- The past `(S₀, …, Sₙ)` of the walk, bundled as a single random vector. -/
noncomputable def walkPast (n : ℕ) (ω : ℕ → ℝ) : Set.Iic n → ℝ := fun j ↦ randomWalk j ω

lemma measurable_walkPast (n : ℕ) : Measurable (walkPast n) :=
  Measurable.of_eval fun j ↦ measurable_randomWalk j

lemma walkFiltration_eq_comap (n : ℕ) :
    walkFiltration n = MeasurableSpace.comap (walkPast n) inferInstance :=
  Filtration.natural_eq_comap _ _ n

/-- The past `(S₀, …, Sₙ)` only depends on the first `n` steps, hence is independent of the
next step `Xₙ`. -/
lemma indepFun_walkPast_step (p : I) (n : ℕ) :
    IndepFun (walkPast n) (step n) (stepProduct p) := by
  have h := (iIndepFun_step p).indepFun_finset (Finset.range n) {n}
    (by simp) (fun i ↦ by unfold step; fun_prop)
  have hg : Measurable fun (y : Finset.range n → ℝ) (j : Set.Iic n) ↦
      ∑ i ∈ (Finset.range n).attach, if (i : ℕ) < j then y i else 0 := by fun_prop
  have hh : Measurable fun (y : ({n} : Finset ℕ) → ℝ) ↦ y ⟨n, by simp⟩ := by fun_prop
  refine (h.comp hg hh).congr (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ rfl)
  ext j
  simp only [walkPast, Function.comp_apply, randomWalk]
  rw [Finset.sum_attach (Finset.range n) (fun i ↦ if i < (j : ℕ) then step i ω else 0),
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
theorem randomWalk_markov (p : I) (n : ℕ) {f : ℝ → ℝ} (hf : Measurable f)
    (hbdd : ∃ C, ∀ x, |f x| ≤ C) :
    (stepProduct p)[fun ω ↦ f (randomWalk (n + 1) ω) | walkFiltration n]
      =ᵐ[stepProduct p] fun ω ↦ ∫ x, f (randomWalk n ω + x) ∂(randomStep p) := by
  have hs : Measurable (step n) := measurable_pi_apply n
  set X := walkPast n with hX_def
  have hX : Measurable X := measurable_walkPast n
  have hind : IndepFun X (step n) (stepProduct p) := indepFun_walkPast_step p n
  -- hence the conditional distribution of `step n` given `X` is constant
  have hcd : condDistrib (step n) X (stepProduct p)
      =ᵐ[(stepProduct p).map X] Kernel.const _ (randomStep p) := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable
      hs.aemeasurable ?_
    rw [Measure.compProd_const, ← (hasLaw_step p n).map_eq]
    exact (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable
      hs.aemeasurable).1 hind
  obtain ⟨C, hC⟩ := hbdd
  let F : (Set.Iic n → ℝ) × ℝ → ℝ := fun z ↦ f (z.1 ⟨n, le_refl n⟩ + z.2)
  have hF : Measurable F := hf.comp (by fun_prop)
  have hF_int : Integrable (fun ω ↦ F (X ω, step n ω)) (stepProduct p) := by
    refine Integrable.of_bound (C := C) (hF.comp (hX.prodMk hs)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; exact hC _
  have key := condExp_prod_ae_eq_integral_condDistrib hX hs.aemeasurable
    hF.stronglyMeasurable hF_int
  rw [walkFiltration_eq_comap]
  have hcd' := ae_of_ae_map hX.aemeasurable hcd
  filter_upwards [key, hcd'] with ω h1 h2
  convert h1 using 2
  · ext ω'
    simp [F, X, walkPast, randomWalk_succ]
  · exact (h2.trans (Kernel.const_apply _ _)).symm
  · rfl

/-- Conditioning on any event about the past `(S₀, …, Sₙ)` which forces `Sₙ = x`, the
probability that `Sₙ₊₁ ∈ B` is `P(x + X ∈ B)` with `X ∼ randomStep p`. -/
lemma cond_walkPast_preimage (p : I) (n : ℕ) (x : ℝ) {T : Set (Set.Iic n → ℝ)}
    (hT : MeasurableSet T) (hTx : ∀ y ∈ T, y ⟨n, le_refl n⟩ = x)
    (h0 : stepProduct p (walkPast n ⁻¹' T) ≠ 0) {B : Set ℝ} (hB : MeasurableSet B) :
    (stepProduct p)[randomWalk (n + 1) ⁻¹' B | walkPast n ⁻¹' T]
      = randomStep p ((x + ·) ⁻¹' B) := by
  have hB' : MeasurableSet ((x + ·) ⁻¹' B) := measurable_const_add x hB
  have hset : walkPast n ⁻¹' T ∩ randomWalk (n + 1) ⁻¹' B
      = walkPast n ⁻¹' T ∩ step n ⁻¹' ((x + ·) ⁻¹' B) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor <;> rintro ⟨hω, h⟩ <;> refine ⟨hω, ?_⟩ <;>
      have := hTx _ hω <;> simp only [walkPast] at this <;>
      simpa [randomWalk_succ, this] using h
  rw [cond_apply (measurable_walkPast n hT), hset,
    (indepFun_walkPast_step p n).measure_inter_preimage_eq_mul _ _ hT hB', ← mul_assoc,
    ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul, ← (hasLaw_step p n).map_eq,
    Measure.map_apply (by unfold step; fun_prop) hB']

/-- **Markov property, elementary form.** Conditioning on the whole path
`S₀ = x₀, …, Sₙ = xₙ` gives the same probability for `Sₙ₊₁ ∈ B` as conditioning on the
present `Sₙ = xₙ` alone, namely `P(xₙ + X ∈ B)` with `X ∼ randomStep p`. -/
theorem randomWalk_markov_cond (p : I) (n : ℕ) (x : ℕ → ℝ) {B : Set ℝ} (hB : MeasurableSet B)
    (hx : stepProduct p {ω | ∀ k ≤ n, randomWalk k ω = x k} ≠ 0) :
    (stepProduct p)[randomWalk (n + 1) ⁻¹' B | {ω | ∀ k ≤ n, randomWalk k ω = x k}]
      = (stepProduct p)[randomWalk (n + 1) ⁻¹' B | randomWalk n ⁻¹' {x n}] ∧
    (stepProduct p)[randomWalk (n + 1) ⁻¹' B | randomWalk n ⁻¹' {x n}]
      = randomStep p ((x n + ·) ⁻¹' B) := by
  -- both conditioning events are events about the past `(S₀, …, Sₙ)` forcing `Sₙ = xₙ`
  have hA : {ω | ∀ k ≤ n, randomWalk k ω = x k}
      = walkPast n ⁻¹' {y | ∀ j : Set.Iic n, y j = x j} := by
    ext ω
    simp [walkPast]
  have hT₁ : MeasurableSet {y : Set.Iic n → ℝ | ∀ j, y j = x j} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_eq_fun (measurable_pi_apply j)
      measurable_const
  have hSn : randomWalk n ⁻¹' {x n} = walkPast n ⁻¹' {y | y ⟨n, le_refl n⟩ = x n} := rfl
  have hT₂ : MeasurableSet {y : Set.Iic n → ℝ | y ⟨n, le_refl n⟩ = x n} :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have h₀ : stepProduct p (randomWalk n ⁻¹' {x n}) ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 hx) (measure_mono fun ω hω ↦ ?_))
    exact hω n le_rfl
  have h₂ := cond_walkPast_preimage p n (x n) hT₂ (fun y hy ↦ hy) (hSn ▸ h₀) hB
  rw [← hSn] at h₂
  refine ⟨?_, h₂⟩
  rw [h₂, hA]
  exact cond_walkPast_preimage p n (x n) hT₁ (fun y hy ↦ hy _) (hA ▸ hx) hB

theorem randomWalk_martingale :
    Martingale randomWalk walkFiltration (stepProduct half) := by
  refine martingale_of_condExp_sub_eq_zero_nat ?_ ?_ ?_
  exact Filtration.stronglyAdapted_natural ?_
  unfold randomWalk
  intro n
  exact integrable_finsetSum _ (fun k _ ↦ integrable_step half k)
  intro n
  have h : randomWalk (n + 1) - randomWalk n = step n := by
    ext ω
    simp [randomWalk_succ]
  rw [h]
  refine (condExp_indep_eq (m₁ := MeasurableSpace.comap (step n) inferInstance)
    (m₂ := walkFiltration n) (measurable_pi_apply n).comap_le (walkFiltration.le n)
    ?_ ?_).trans ?_
  exact (comap_measurable (step n)).stronglyMeasurable
  rw [walkFiltration_eq_comap]
  exact (IndepFun_iff_Indep _ _ _).1 (indepFun_walkPast_step half n).symm
  refine Filter.EventuallyEq.of_eq (funext fun _ ↦ ?_)
  rw [(hasLaw_step half n).integral_eq, expectation_half]
  rfl




end ProbabilityTheory
