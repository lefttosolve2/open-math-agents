import OMAStatements.S_mo_139071
import Mathlib

open MvPolynomial Finset Equiv

theorem OMA.solution : type_of% @OMA.S_mo_139071.main := by
  classical
  intro R _ _ h₂ n p hp
  let col (i j k : Fin n) : Fin n := if k = j then i else k
  have hdiff (i j : Fin n) (q : MvPolynomial (Fin n) R) : X j - X i ∣ q - rename (col i j) q := by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => rw [map_add, add_sub_add_comm]; exact dvd_add ha hb
    | mul_X a k ha =>
      rw [map_mul, rename_X]
      exact dvd_mul_sub_mul ha (by by_cases hk : k = j <;> simp [col, hk])
  have hdiv : ∀ s : Finset (Fin n × Fin n), (∀ b ∈ s, b.1 < b.2) → (∏ b ∈ s, (X b.2 - X b.1)) ∣ p := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert b s hb ih =>
      rcases b with ⟨i, j⟩
      intro hs
      have hrest : ∀ c ∈ s, c.1 < c.2 := fun c hc => hs c (mem_insert_of_mem hc)
      have hij : i < j := hs (i, j) (mem_insert_self ..)
      obtain ⟨q, hq⟩ := ih hrest
      have hcz : rename (col i j) p = 0 := by
        have hh := congrArg (rename (col i j) (R := R)) (by simpa [Perm.sign_swap hij.ne] using hp (swap i j))
        rw [rename_rename, show col i j ∘ swap i j = col i j from funext (Equiv.apply_swap_eq_self (by simp [col])),
          map_neg] at hh
        exact (mul_eq_zero.mp (show 2 * rename (col i j) p = 0 by linear_combination hh)).resolve_left
          (by simpa only [map_ofNat] using (C_ne_zero (σ := Fin n)).mpr h₂)
      rw [hq, map_mul, map_prod] at hcz
      have hne : (∏ c ∈ s, rename (col i j) (X c.2 - X c.1 : MvPolynomial (Fin n) R)) ≠ 0 := by
        refine prod_ne_zero_iff.mpr fun c hc => ?_
        rw [map_sub, rename_X, rename_X]
        refine sub_ne_zero.mpr (X_injective.ne ?_)
        have hlt : c.1 < c.2 := hrest c hc; have hcn : c ≠ (i, j) := fun h => hb (h ▸ hc)
        rcases c with ⟨u, v⟩; dsimp only at hlt ⊢; simp only [col]
        split_ifs with hv hu hu
        · omega
        · exact fun h => hcn (Prod.ext h.symm hv)
        · omega
        · exact hlt.ne'
      obtain ⟨t, ht⟩ : X j - X i ∣ q := by simpa [(mul_eq_zero.mp hcz).resolve_left hne] using hdiff i j q
      exact ⟨t, by rw [prod_insert hb, hq, ht]; ring⟩
  let s := (univ : Finset (Fin n × Fin n)).filter fun b => b.1 < b.2
  obtain ⟨q, hq⟩ := hdiv s fun b hb => (mem_filter.mp hb).2
  rw [prod_finset_product' s univ Ioi (fun b => by simp [s]) (f := fun i j => X j - X i)] at hq
  refine ⟨q, ?_, hq⟩
  rw [← Matrix.det_vandermonde] at hq
  set D := (Matrix.vandermonde (X : Fin n → MvPolynomial (Fin n) R)).det
  have hn : D ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr X_injective
  intro σ
  have hD : rename σ D = σ.sign • D := by
    change (rename σ (R := R)).toRingHom _ = _
    rw [RingHom.map_det (rename σ (R := R)).toRingHom,
      show (rename σ (R := R)).toRingHom.mapMatrix (Matrix.vandermonde X) =
        (Matrix.vandermonde (X : Fin n → MvPolynomial (Fin n) R)).submatrix σ id by ext; simp [Matrix.vandermonde_apply],
      Matrix.det_permute]
    simp [D, Units.smul_def]
  have hh := hp σ
  rw [hq, map_mul, hD] at hh
  change (σ.sign • D) * rename σ q = σ.sign • (D * q) at hh
  rw [smul_mul_assoc] at hh
  exact mul_left_cancel₀ hn ((MulAction.injective σ.sign) hh)
