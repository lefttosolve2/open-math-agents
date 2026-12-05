import OMAStatements.S_mo_436975

theorem OMA.solution : type_of% @OMA.S_mo_436975.main := by
  intro n r A hA
  classical
  let S₀ : Finset (Fin n) := Finset.univ.filter (fun i => hA.eigenvalues i = 0)
  let S₁ : Finset (Fin n) := Finset.univ.filter (fun i => ¬ hA.eigenvalues i = 0)
  have hrank : A.rank = S₁.card := by
    rw [hA.rank_eq_card_non_zero_eigs]
    simpa [S₁] using Fintype.card_subtype (fun i : Fin n => hA.eigenvalues i ≠ 0)
  have hcard : S₀.card + S₁.card = n := by
    simpa [S₀, S₁, Finset.card_fin] using
      Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (fun i => hA.eigenvalues i = 0)
  let q : Polynomial ℂ := ∏ i ∈ S₁, (Polynomial.X - Polynomial.C (hA.eigenvalues i : ℂ))
  have hcp : A.charpoly = Polynomial.X ^ S₀.card * q := by
    rw [hA.charpoly_eq,
      ← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n))
        (fun i => hA.eigenvalues i = 0)]
    congr 1
    calc
      ∏ i ∈ S₀, (Polynomial.X - Polynomial.C (hA.eigenvalues i : ℂ))
          = ∏ _i ∈ S₀, (Polynomial.X : Polynomial ℂ) := by
            refine Finset.prod_congr rfl ?_
            intro i hi
            have hi0 : hA.eigenvalues i = 0 := (Finset.mem_filter.mp hi).2
            simp [hi0]
      _ = Polynomial.X ^ S₀.card := Finset.prod_const _
  have hq0 : q.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      zero_sub]
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    have hi' : hA.eigenvalues i ≠ 0 := (Finset.mem_filter.mp hi).2
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hi')
  rw [hrank, hcp]
  constructor
  · intro hr j hj
    have hjm : j < S₀.card := by omega
    rw [Polynomial.coeff_X_pow_mul']
    exact if_neg (not_le.mpr hjm)
  · intro hcoeff
    by_contra hlt
    have hm : S₀.card < n - r := by omega
    have h0 : (Polynomial.X ^ S₀.card * q).coeff S₀.card = 0 := hcoeff S₀.card hm
    rw [Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at h0
    exact hq0 h0
