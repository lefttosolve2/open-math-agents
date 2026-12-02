import OMAStatements.S_mo_39514

/-!
Proof. `D − ωE` is lower triangular with diagonal `A i i`, and `(1 − ω)D + ωF` is upper
triangular with diagonal `(1 − ω) A i i`, so `det L_ω = (∏ A i i)⁻¹ (1 − ω)^n ∏ A i i = (1 − ω)^n`.
Over `ℂ` the determinant is the product of the roots of the characteristic polynomial
(`Matrix.det_eq_prod_roots_charpoly`); for `n ≥ 1` there is at least one root, so if all roots
have modulus `< 1` then `|1 − ω|^n < 1`, hence `|ω − 1| < 1`.
-/

namespace OMA.P_mo_39514

open OMA.S_mo_39514

lemma prod_norm_lt (s : Multiset ℂ) (hs : ∀ μ ∈ s, ‖μ‖ < 1) :
    ‖s.prod‖ ≤ 1 ∧ (s ≠ 0 → ‖s.prod‖ < 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := hs a (Multiset.mem_cons_self a t)
    have ht := ih (fun μ hμ => hs μ (Multiset.mem_cons_of_mem hμ))
    rw [Multiset.prod_cons, norm_mul]
    have h0 : 0 ≤ ‖a‖ := norm_nonneg a
    have h1 : 0 ≤ ‖t.prod‖ := norm_nonneg _
    constructor
    · nlinarith [ht.1]
    · intro _
      nlinarith [ht.1]

end OMA.P_mo_39514

open OMA.S_mo_39514 OMA.P_mo_39514 in
theorem OMA.solution : type_of% @OMA.S_mo_39514.main := by
  intro n A ω hA
  have hlow : (Dm A - ω • Em A).IsLowerTriangular := by
    intro i j hij
    have : i < j := hij
    simp [Dm, Em, Matrix.diagonal, this.ne, not_lt.2 this.le]
  have hup : ((1 - ω) • Dm A + ω • Fm A).IsUpperTriangular := by
    intro i j hij
    have : j < i := hij
    simp [Dm, Fm, Matrix.diagonal, this.ne', not_lt.2 this.le]
  have hd1 : (Dm A - ω • Em A).det = ∏ i, A i i := by
    rw [Matrix.det_of_isLowerTriangular _ hlow]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Dm, Em, Matrix.diagonal]
  have hd2 : ((1 - ω) • Dm A + ω • Fm A).det = (1 - ω) ^ n * ∏ i, A i i := by
    rw [Matrix.det_of_isUpperTriangular hup]
    rw [show (1 - ω) ^ n = ∏ _i : Fin n, (1 - ω) by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Dm, Fm, Matrix.diagonal]
  have hP : (∏ i, A i i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hA i
  have hdet : (Lrel ω A).det = (1 - ω) ^ n := by
    unfold Lrel
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, hd1, hd2, Ring.inverse_eq_inv']
    field_simp
  refine ⟨hdet, fun hn hroots => ?_⟩
  have hprod := Matrix.det_eq_prod_roots_charpoly (Lrel ω A)
  have hne : (Lrel ω A).charpoly.roots ≠ 0 := by
    have hdeg : 0 < (Lrel ω A).charpoly.degree := by
      rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
      exact_mod_cast hn
    obtain ⟨z, hz⟩ := Complex.exists_root hdeg
    intro h0
    have : z ∈ (Lrel ω A).charpoly.roots :=
      (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).2 hz
    rw [h0] at this
    simp at this
  have hlt := (prod_norm_lt _ hroots).2 hne
  rw [← hprod, hdet, norm_pow] at hlt
  rw [norm_sub_rev]
  by_contra hge
  push_neg at hge
  have := one_le_pow₀ (n := n) hge
  linarith
