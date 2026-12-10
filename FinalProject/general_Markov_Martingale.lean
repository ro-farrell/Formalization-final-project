import Mathlib
/- import FinalProject.Basic -/
open MeasureTheory Measure unitInterval
open scoped ENNReal

namespace ProbabilityTheory

/- X is a generic square integrable variable -/
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {X : Ω → ℝ}

lemma finite_mean_and_variance (hX : MemLp X 2 P):
    Integrable X P ∧ variance X P = P[X ^ 2] - P[X] ^ 2 := by
  exact ⟨hX.integrable one_le_two, variance_eq_sub hX⟩

noncomputable def general_stepProduct (P : Measure Ω) (X : Ω → ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ P.map X)

/- seems redundant but is necessary for all the integrability stuff later-/
def general_step (i : ℕ) (ω : ℕ → ℝ) : ℝ := ω i

lemma general_hasLaw_step (i : ℕ) : HasLaw (general_step i) (P.map X) (general_stepProduct P X) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P.map X) i).hasLaw

lemma general_iIndepFun_step : iIndepFun general_step (general_stepProduct P X) :=
  iIndepFun_infinitePi (X := fun _ x ↦ x) (by fun_prop)

noncomputable def general_randomWalk (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, general_step i ω

lemma general_measurable_randomWalk (n : ℕ) : Measurable (general_randomWalk n) := by
  unfold general_randomWalk general_step
  fun_prop

lemma general_randomWalk_succ (n : ℕ) (ω : ℕ → ℝ) :
  general_randomWalk (n + 1) ω = general_randomWalk n ω + general_step n ω := by
  simp [general_randomWalk, Finset.sum_range_succ]


noncomputable def general_walkFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
  Filtration.natural general_randomWalk (fun n ↦ (general_measurable_randomWalk n).stronglyMeasurable)

instance : IsProbabilityMeasure (general_stepProduct P X) := by
  unfold general_stepProduct; infer_instance

noncomputable def general_walkPast (n : ℕ) (ω : ℕ → ℝ) : Set.Iic n → ℝ := fun j ↦ general_randomWalk j ω

lemma general_measurable_walkPast (n : ℕ) : Measurable (general_walkPast n) :=
  Measurable.of_eval fun j ↦ general_measurable_randomWalk j

lemma general_walkFiltration_eq_comap (n : ℕ) :
    general_walkFiltration n = MeasurableSpace.comap (general_walkPast n) inferInstance :=
  Filtration.natural_eq_comap _ _ n

lemma general_indepFun_walkPast_step (n : ℕ) :
    IndepFun (general_walkPast n) (general_step n) (general_stepProduct P X) := by
  have h := (general_iIndepFun_step (P := P) (X:= X)).indepFun_finset (Finset.range n) {n}
    (by simp) (fun i ↦ by unfold general_step; fun_prop)
  have hg : Measurable fun (y : Finset.range n → ℝ) (j : Set.Iic n) ↦
      ∑ i ∈ (Finset.range n).attach, if (i : ℕ) < j then y i else 0 := by fun_prop
  have hh : Measurable fun (y : ({n} : Finset ℕ) → ℝ) ↦ y ⟨n, by simp⟩ := by fun_prop
  refine (h.comp hg hh).congr (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ rfl)
  ext j
  simp only [general_walkPast, Function.comp_apply, general_randomWalk]
  rw [Finset.sum_attach (Finset.range n) (fun i ↦ if i < (j : ℕ) then general_step i ω else 0),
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
theorem randomWalk_markov (n : ℕ) {f : ℝ → ℝ} (hf : Measurable f)
    (hbdd : ∃ C, ∀ x, |f x| ≤ C) :
    (general_stepProduct P X)[fun ω ↦ f (general_randomWalk (n + 1) ω) | general_walkFiltration n]
      =ᵐ[general_stepProduct P X] fun ω ↦ ∫ x, f (general_randomWalk n ω + x) ∂(P.map X) := by
  have hs : Measurable (general_step n) := measurable_pi_apply n
  set Y := general_walkPast n with hY_def
  have hY : Measurable Y := general_measurable_walkPast n
  have hind : IndepFun Y (general_step n) (general_stepProduct P X) := general_indepFun_walkPast_step n
  -- hence the conditional distribution of `step n` given `X` is constant
  have hcd : condDistrib (general_step n) Y (general_stepProduct P X)
      =ᵐ[(general_stepProduct P X).map Y] Kernel.const _ (P.map X) := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hY.aemeasurable
      hs.aemeasurable ?_
    rw [Measure.compProd_const, ← (general_hasLaw_step n).map_eq]
    exact (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable
      hs.aemeasurable).1 hind
  obtain ⟨C, hC⟩ := hbdd
  let F : (Set.Iic n → ℝ) × ℝ → ℝ := fun z ↦ f (z.1 ⟨n, le_refl n⟩ + z.2)
  have hF : Measurable F := hf.comp (by fun_prop)
  have hF_int : Integrable (fun ω ↦ F (Y ω, general_step n ω)) (general_stepProduct P X) := by
    refine Integrable.of_bound (C := C) (hF.comp (hY.prodMk hs)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; exact hC _
  have key := condExp_prod_ae_eq_integral_condDistrib hY hs.aemeasurable
    hF.stronglyMeasurable hF_int
  rw [general_walkFiltration_eq_comap]
  have hcd' := ae_of_ae_map hY.aemeasurable hcd
  filter_upwards [key, hcd'] with ω h1 h2
  convert h1 using 2
  · ext ω'
    simp [F, Y, general_walkPast, general_randomWalk_succ]
  · exact (h2.trans (Kernel.const_apply _ _)).symm
  · rfl

/-- Conditioning on any event about the past `(S₀, …, Sₙ)` which forces `Sₙ = x`, the
probability that `Sₙ₊₁ ∈ B` is `P(x + X ∈ B)` with `X ∼ randomStep p`. -/
lemma cond_walkPast_preimage (n : ℕ) (x : ℝ) {T : Set (Set.Iic n → ℝ)}
    (hT : MeasurableSet T) (hTx : ∀ y ∈ T, y ⟨n, le_refl n⟩ = x)
    (h0 : general_stepProduct P X (general_walkPast n ⁻¹' T) ≠ 0) {B : Set ℝ} (hB : MeasurableSet B)
     :
    (general_stepProduct P X)[general_randomWalk (n + 1) ⁻¹' B | general_walkPast n ⁻¹' T]
      = P.map X ((x + ·) ⁻¹' B) := by
  have hB' : MeasurableSet ((x + ·) ⁻¹' B) := measurable_const_add x hB
  have hset : general_walkPast n ⁻¹' T ∩ general_randomWalk (n + 1) ⁻¹' B
      = general_walkPast n ⁻¹' T ∩ general_step n ⁻¹' ((x + ·) ⁻¹' B) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor <;> rintro ⟨hω, h⟩ <;> refine ⟨hω, ?_⟩ <;>
      have := hTx _ hω <;> simp only [general_walkPast] at this <;>
      simpa [general_randomWalk_succ, this] using h
  rw [cond_apply (general_measurable_walkPast n hT), hset,
    (general_indepFun_walkPast_step n).measure_inter_preimage_eq_mul _ _ hT hB', ← mul_assoc,
    ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul, ← (general_hasLaw_step n).map_eq,
    Measure.map_apply (by unfold general_step; fun_prop) hB']

/-- **Markov property, elementary form.** Conditioning on the whole path
`S₀ = x₀, …, Sₙ = xₙ` gives the same probability for `Sₙ₊₁ ∈ B` as conditioning on the
present `Sₙ = xₙ` alone, namely `P(xₙ + X ∈ B)` with `X ∼ randomStep p`. -/
theorem randomWalk_markov_cond (n : ℕ) (x : ℕ → ℝ) {B : Set ℝ} (hB : MeasurableSet B)
    (hx : general_stepProduct P X {ω | ∀ k ≤ n, general_randomWalk k ω = x k} ≠ 0) :
    (general_stepProduct P X)[general_randomWalk (n + 1) ⁻¹' B | {ω | ∀ k ≤ n, general_randomWalk k ω = x k}]
      = (general_stepProduct P X)[general_randomWalk (n + 1) ⁻¹' B | general_randomWalk n ⁻¹' {x n}] ∧
    (general_stepProduct P X)[general_randomWalk (n + 1) ⁻¹' B | general_randomWalk n ⁻¹' {x n}]
      = P.map X ((x n + ·) ⁻¹' B) := by
  -- both conditioning events are events about the past `(S₀, …, Sₙ)` forcing `Sₙ = xₙ`
  have hA : {ω | ∀ k ≤ n, general_randomWalk k ω = x k}
      = general_walkPast n ⁻¹' {y | ∀ j : Set.Iic n, y j = x j} := by
    ext ω
    simp [general_walkPast]
  have hT₁ : MeasurableSet {y : Set.Iic n → ℝ | ∀ j, y j = x j} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_eq_fun (measurable_pi_apply j)
      measurable_const
  have hSn : general_randomWalk n ⁻¹' {x n} = general_walkPast n ⁻¹' {y | y ⟨n, le_refl n⟩ = x n} := rfl
  have hT₂ : MeasurableSet {y : Set.Iic n → ℝ | y ⟨n, le_refl n⟩ = x n} :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have h₀ : general_stepProduct P X (general_randomWalk n ⁻¹' {x n}) ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 hx) (measure_mono fun ω hω ↦ ?_))
    exact hω n le_rfl
  have h₂ := cond_walkPast_preimage n (x n) hT₂ (fun y hy ↦ hy) (hSn ▸ h₀) hB
  rw [← hSn] at h₂
  refine ⟨?_, h₂⟩
  rw [h₂, hA]
  exact cond_walkPast_preimage n (x n) hT₁ (fun y hy ↦ hy _) (hA ▸ hx) hB

lemma general_integrable_step (hX : MemLp X 2 P) (i : ℕ) :
    Integrable (general_step i) (general_stepProduct P X) := by
  have h : Integrable X P := (finite_mean_and_variance hX).left
  have h2 : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX.aestronglyMeasurable.aemeasurable).2 h
  exact (general_hasLaw_step i).integrable h2

theorem randomWalk_martingale (mean_zero : P[X] = 0) (l2 : MemLp X 2 P) :
  Martingale general_randomWalk general_walkFiltration (general_stepProduct P X) := by
  have h3 : Integrable X P := (finite_mean_and_variance l2).left
  refine martingale_of_condExp_sub_eq_zero_nat ?_ ?_ ?_
  · exact Filtration.stronglyAdapted_natural ?_
  intro n
  unfold general_randomWalk
  exact integrable_finsetSum _ (fun k _ ↦ general_integrable_step l2 k)
  intro n
  have h : general_randomWalk (n + 1) - general_randomWalk n = general_step n := by
    ext ω
    simp [general_randomWalk_succ]
  rw [h]
  refine (condExp_indep_eq (m₁ := MeasurableSpace.comap (general_step n) inferInstance)
    (m₂ := general_walkFiltration n) (measurable_pi_apply n).comap_le (general_walkFiltration.le n)
    ?_ ?_).trans ?_
  exact (comap_measurable (general_step n)).stronglyMeasurable
  rw [general_walkFiltration_eq_comap]
  exact (IndepFun_iff_Indep _ _ _).1 (general_indepFun_walkPast_step n).symm
  refine Filter.EventuallyEq.of_eq (funext fun _ ↦ ?_)
  rw [(general_hasLaw_step n).integral_eq]
  have mean_zero_alt : ∫ x, x ∂map X P = 0 := by
    rw [integral_map]
    exact mean_zero
    apply MeasureTheory.Integrable.aemeasurable
    exact h3
    exact aestronglyMeasurable_id
  exact mean_zero_alt

end ProbabilityTheory
