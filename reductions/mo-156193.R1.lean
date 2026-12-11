import OMAStatements.S_mo_156193
import Mathlib

/-!
Exchangeability converts a labeled random path probability into the expected number
of vertex orders with pairwise disjoint open edge segments. Bounded consecutive
growth of those expected counts implies the desired conditional extension bound.
-/

namespace OMA.R_mo_156193_R1

open OMA.S_mo_156193 MeasureTheory Set
open scoped BigOperators

noncomputable section

private theorem expectedCount (n : ℕ)
    (hmeas : MeasurableSet {x : Fin (n + 1) → Plane | Noncrossing x}) :
    (∫ x, ∑ σ : Equiv.Perm (Fin (n + 1)),
      {y : Fin (n + 1) → Plane | Noncrossing y}.indicator (fun _ => (1 : ℝ)) (x ∘ σ)
      ∂(Measure.pi fun _ : Fin (n + 1) => uniformSquare)) =
    ((n + 1).factorial : ℝ) * simpleProbability n := by
  let segmentMeasure := (volume : Measure ℝ).restrict (Icc 0 1)
  have : IsProbabilityMeasure segmentMeasure := by
    refine ⟨?_⟩
    simp [segmentMeasure, Measure.restrict_apply, Real.volume_Icc]
  have : IsProbabilityMeasure uniformSquare := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin 2 => segmentMeasure)
    infer_instance
  let μ : Measure (Fin (n + 1) → Plane) := Measure.pi fun _ => uniformSquare
  have : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  let f : (Fin (n + 1) → Plane) → ℝ :=
    {y : Fin (n + 1) → Plane | Noncrossing y}.indicator fun _ => 1
  have hf : Integrable f μ := (integrable_const (1 : ℝ)).indicator hmeas
  have hpres (σ : Equiv.Perm (Fin (n + 1))) :
      MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => Plane) σ.symm) μ μ :=
    measurePreserving_piCongrLeft (fun _ : Fin (n + 1) => uniformSquare) σ.symm
  have hequiv (σ : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → Plane) :
      MeasurableEquiv.piCongrLeft (fun _ => Plane) σ.symm x = x ∘ σ := by
    funext i
    simpa only [Equiv.symm_apply_apply, Function.comp_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Plane) σ.symm x (σ i))
  change (∫ x, ∑ σ : Equiv.Perm (Fin (n + 1)), f (x ∘ σ) ∂μ) = _
  rw [integral_finsetSum Finset.univ]
  · have hbase : (∫ x, f x ∂μ) = simpleProbability n := integral_indicator_one hmeas
    calc
      (∑ σ : Equiv.Perm (Fin (n + 1)), ∫ x, f (x ∘ σ) ∂μ) =
          ∑ _σ : Equiv.Perm (Fin (n + 1)), simpleProbability n := by
        apply Finset.sum_congr rfl
        intro σ _
        simpa only [hequiv, hbase] using (hpres σ).integral_comp' f
      _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]
  · intro σ _
    have h := (hpres σ).integrable_comp hf.aestronglyMeasurable
    simpa only [Function.comp_def, hequiv] using h.mpr hf

/-- The noncrossing event is measurable in the space of labeled vertex tuples. -/
def H1 : Prop :=
  ∀ n : ℕ, MeasurableSet {x : Fin (n + 1) → Plane | Noncrossing x}

/-- The expected number of noncrossing orders grows by a bounded factor when a vertex is added. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (∫ x, ∑ σ : Equiv.Perm (Fin (n + 2)),
      {y : Fin (n + 2) → Plane | Noncrossing (n := n + 1) y}.indicator
        (fun _ => (1 : ℝ)) (x ∘ σ)
      ∂(Measure.pi fun _ : Fin (n + 2) => uniformSquare)) ≤
    C * (∫ x, ∑ σ : Equiv.Perm (Fin (n + 1)),
      {y : Fin (n + 1) → Plane | Noncrossing y}.indicator (fun _ => (1 : ℝ)) (x ∘ σ)
      ∂(Measure.pi fun _ : Fin (n + 1) => uniformSquare))

theorem main : H1 → H2 → type_of% @OMA.S_mo_156193.main := by
  intro hmeas hcount
  obtain ⟨C, hC, hcount⟩ := hcount
  refine ⟨C, hC, ?_⟩
  intro k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hg := hcount n
  rw [expectedCount (n + 1) (hmeas (n + 1)), expectedCount n (hmeas n)] at hg
  have hfactor : (0 : ℝ) < ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (n + 1)
  have hnext : (0 : ℝ) ≤ simpleProbability (n + 1) := ENNReal.toReal_nonneg
  have hprev : (0 : ℝ) ≤ simpleProbability n := ENNReal.toReal_nonneg
  have hstep : ((n + 2 : ℕ) : ℝ) * simpleProbability (n + 1) ≤
      C * simpleProbability n := by
    apply le_of_mul_le_mul_left _ hfactor
    rw [Nat.factorial_succ (n + 1), Nat.cast_mul] at hg
    calc
      ((n + 1).factorial : ℝ) * (((n + 2 : ℕ) : ℝ) * simpleProbability (n + 1)) =
          ((n + 2 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) * simpleProbability (n + 1) := by ring
      _ ≤ C * (((n + 1).factorial : ℝ) * simpleProbability n) := hg
      _ = ((n + 1).factorial : ℝ) * (C * simpleProbability n) := by ring
  have hk' : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  change simpleProbability (n + 1) / simpleProbability n ≤ C / ((n + 1 : ℕ) : ℝ)
  by_cases hzero : simpleProbability n = 0
  · rw [hzero, div_zero]
    exact div_nonneg hC.le hk'.le
  · have hpos := lt_of_le_of_ne hprev (Ne.symm hzero)
    apply (div_le_div_iff₀ hpos hk').2
    calc
      simpleProbability (n + 1) * ((n + 1 : ℕ) : ℝ) ≤
          ((n + 2 : ℕ) : ℝ) * simpleProbability (n + 1) := by
        rw [mul_comm (simpleProbability (n + 1))]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (n + 1)) hnext
      _ ≤ _ := hstep

end

end OMA.R_mo_156193_R1
