import OMAReductions.R_Exponentials_four_exponentials_conjecture_R1

/-!
# Bilinear scaling normalization for Four Exponentials Conjecture

Proves `H1` of `Exponentials.four_exponentials_conjecture.R1`.
-/

open Complex

private lemma div_ne_rat_of_linearIndependent (x : Fin 2 → ℂ) (hx : LinearIndependent ℚ x) :
    x 0 ≠ 0 ∧ ∀ q : ℚ, x 1 / x 0 ≠ (q : ℂ) := by
  have hx0 : x 0 ≠ 0 := hx.ne_zero 0
  refine ⟨hx0, fun q hq => ?_⟩
  have h1 : x 1 = (q : ℂ) * x 0 := (div_eq_iff hx0).mp hq
  have hlin := Fintype.linearIndependent_iff.mp hx (fun i => if i = 0 then q else -1) (by
    rw [Fin.sum_univ_two]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, neg_smul, one_smul]
    change (q : ℂ) * x 0 + -(x 1) = 0
    rw [h1]
    ring)
  have h0 := hlin 1
  norm_num at h0

theorem OMA.solution : OMA.R_Exponentials_four_exponentials_conjecture_R1.H1 := by
  intro h x y hx hy
  obtain ⟨hx0, hα⟩ := div_ne_rat_of_linearIndependent x hx
  obtain ⟨hy0, hβ⟩ := div_ne_rat_of_linearIndependent y hy
  have hw : x 0 * y 0 ≠ 0 := mul_ne_zero hx0 hy0
  rcases h (x 0 * y 0) (x 1 / x 0) (y 1 / y 0) hw hα hβ with h00 | h10 | h01 | h11
  · exact ⟨0, 0, h00⟩
  · refine ⟨1, 0, ?_⟩
    have heq : x 1 / x 0 * (x 0 * y 0) = x 1 * y 0 := by field_simp [hx0]
    rwa [heq] at h10
  · refine ⟨0, 1, ?_⟩
    have heq : y 1 / y 0 * (x 0 * y 0) = x 0 * y 1 := by field_simp [hy0]
    rwa [heq] at h01
  · refine ⟨1, 1, ?_⟩
    have heq : x 1 / x 0 * (y 1 / y 0) * (x 0 * y 0) = x 1 * y 1 := by field_simp [hx0, hy0]
    rwa [heq] at h11
