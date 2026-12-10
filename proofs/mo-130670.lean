import OMAStatements.S_mo_130670

open OMA.S_mo_130670
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_130670.main := by
  classical
  intro n β A B p E hcard hoff hchanges _
  let term (e : Fin n × Fin n) : EuclideanSpace ℝ (Fin n) :=
    PiLp.single 2 e.1 ((B - A) e.1 e.2 * p e.2)
  have hzero (e : Fin n × Fin n) (he : e ∉ E) : term e = 0 := by
    simp [term, Matrix.sub_apply, hoff e he]
  have hvec : WithLp.toLp 2 ((B - A) *ᵥ p) = ∑ e ∈ E, term e := by
    rw [Finset.sum_subset (Finset.subset_univ E) (fun e _ he => hzero e he)]
    ext i
    change ((B - A) *ᵥ p) i = PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i (∑ e, term e)
    rw [map_sum, Fintype.sum_prod_type]
    simp [PiLp.projₗ, term, Matrix.mulVec, dotProduct, Finset.sum_ite_eq]
  have hterm (e : Fin n × Fin n) (he : e ∈ E) :
      ‖term e‖ ≤ 2 * (weight A p e : ℝ) := by
    have h := hchanges e he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rw [show ‖term e‖ = |(B - A) e.1 e.2 * p e.2| by
      simp [term, PiLp.norm_single, Real.norm_eq_abs]]
    change |(B e.1 e.2 - A e.1 e.2) * p e.2| ≤ 2 * |A e.1 e.2 * p e.2|
    obtain h | h | h := h
    · rw [h, zero_sub, neg_mul, abs_neg]
      linarith [abs_nonneg (A e.1 e.2 * p e.2)]
    · rw [h, show -A e.1 e.2 - A e.1 e.2 = -(2 * A e.1 e.2) by ring,
        neg_mul, abs_neg, mul_assoc, abs_mul (2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    · rw [h, show 2 * A e.1 e.2 - A e.1 e.2 = A e.1 e.2 by ring]
      linarith [abs_nonneg (A e.1 e.2 * p e.2)]
  have htop : (∑ e ∈ E, weight A p e) ≤ largestWeight A p β := by
    unfold largestWeight
    apply Finset.le_sup (b := E)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hcard⟩
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  rw [hvec]
  calc
    ‖∑ e ∈ E, term e‖ ≤ ∑ e ∈ E, ‖term e‖ := norm_sum_le _ _
    _ ≤ ∑ e ∈ E, 2 * (weight A p e : ℝ) := Finset.sum_le_sum hterm
    _ ≤ 2 * (largestWeight A p β : ℝ) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast htop) (by norm_num)
