import OMAStatements.S_mo_419060
import Mathlib

open Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_419060.main := by
  constructor
  · intro K _ _ n U hU h1
    let d (t : K) (i : Fin n) : K := 1 + t * (i.val : K)
    let A (t : K) := diagonal (d t)
    have hA : Continuous A := by
      apply continuous_matrix
      intro i j
      by_cases h : i = j <;> simp [A, diagonal_apply, h, d] <;> fun_prop
    have h0 : A 0 = 1 := by simp [A, d, diagonal_one]
    let V : Set K := A ⁻¹' U ∩ {t | (A t).det ≠ 0}
    have hV : IsOpen V := (hU.preimage hA).inter
      (isClosed_eq hA.matrix_det continuous_const).isOpen_compl
    have hz : (0 : K) ∈ V := ⟨by simpa [h0] using h1, by simp [h0]⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV 0 hz
    obtain ⟨t, ht, htδ⟩ := NormedField.exists_norm_lt K hδ
    have ht0 : t ≠ 0 := norm_pos_iff.mp ht
    have htV : t ∈ V := hball (by simpa [Metric.mem_ball, dist_zero_right] using htδ)
    refine ⟨d t, htV.1, htV.2, ?_⟩
    rw [charpoly_diagonal]
    apply Polynomial.separable_prod_X_sub_C_iff.mpr
    intro i j hij
    exact Fin.ext (Nat.cast_injective (R := K)
      ((mul_left_cancel₀ ht0) (add_left_cancel hij)))
  · intro K _ n hn A hA
    rw [charpoly_fromBlocks_zero₁₂, ← pow_two] at hA
    have hnunit : ¬ IsUnit A.charpoly := by
      intro hi
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hi
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hdeg
      omega
    have hc := hA.of_pow hnunit (show (2 : ℕ) ≠ 0 by decide)
    omega
