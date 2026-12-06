import OMAStatements.S_arxiv_2507_15096

open scoped BigOperators
open Polynomial

private lemma sum_prod_ZMod {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p] (t : K) :
    (∑ a : ZMod p, ∏ b ∈ Finset.univ.erase a, (t + ZMod.castHom (dvd_refl p) K b)) = -1 := by
  let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  have hp2 : 2 ≤ p := Fact.out (p := p.Prime) |>.two_le
  have hpoly : (∏ a : ZMod p, (X + C (φ a))) = X ^ p - X := by
    have hmonic1 : Monic (∏ a : ZMod p, (X + C (φ a))) :=
      monic_prod_of_monic _ _ fun a _ => monic_X_add_C (φ a)
    have hdeg1 : (∏ a : ZMod p, (X + C (φ a))).natDegree = p := by
      rw [natDegree_prod_of_monic _ _ fun a _ => monic_X_add_C (φ a)]
      simp [ZMod.card]
    have hmonic2 : Monic (X ^ p - X : K[X]) := by
      refine monic_X_pow_sub ?_
      rw [degree_X]
      exact_mod_cast (by omega : 1 < p)
    have hdeg2 : (X ^ p - X : K[X]).natDegree = p := by
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow p
      · rw [natDegree_X, natDegree_X_pow]
        omega
    have hdvd : (∏ a : ZMod p, (X + C (φ a))) ∣ (X ^ p - X) := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro a _ b _ hab
        have hne : φ a - φ b ≠ 0 := sub_ne_zero.mpr fun h => hab (φ.injective h)
        dsimp only [Function.onFun]
        refine ⟨C (φ a - φ b)⁻¹, -C (φ a - φ b)⁻¹, ?_⟩
        calc C (φ a - φ b)⁻¹ * (X + C (φ a)) + -C (φ a - φ b)⁻¹ * (X + C (φ b))
            = C ((φ a - φ b)⁻¹ * (φ a - φ b)) := by rw [map_mul, map_sub]; ring
          _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
      · intro a _
        rw [← sub_neg_eq_add, ← map_neg, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X]
        have hpow : (-φ a) ^ p = -φ a := by
          have : -φ a = φ (-a) := (map_neg φ a).symm
          rw [this, ← map_pow, ZMod.pow_card]
        rw [hpow, sub_self]
    exact (eq_of_monic_of_dvd_of_natDegree_le hmonic1 hmonic2 hdvd (by rw [hdeg1, hdeg2])).symm
  have hderiv := congr_arg derivative hpoly
  have hderiv_rhs : derivative (X ^ p - X : K[X]) = -1 := by
    rw [derivative_sub, derivative_X_pow, derivative_X, CharP.cast_eq_zero, C_0, zero_mul, zero_sub]
  have hderiv_lhs : derivative (∏ a : ZMod p, (X + C (φ a))) =
      ∑ a : ZMod p, ∏ b ∈ Finset.univ.erase a, (X + C (φ b)) := by
    change derivative (Multiset.map (fun a : ZMod p => X + C (φ a)) Finset.univ.val).prod = _
    rw [derivative_prod]
    simp only [derivative_add, derivative_X, derivative_C, add_zero, mul_one]
    rfl
  rw [hderiv_lhs, hderiv_rhs] at hderiv
  have heval := congr_arg (eval t) hderiv
  simp only [eval_finsetSum, eval_prod, eval_add, eval_X, eval_C, eval_neg, eval_one] at heval
  exact heval

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_15096.main := by
  intro p hp K _ _ x y
  have hp2 : 2 ≤ p := hp.out.two_le
  by_cases hy : y = 0
  · subst hy
    simp only [mul_zero, add_zero, Finset.prod_const, Finset.card_range,
      Finset.sum_const, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    rw [zero_pow (by omega : p - 1 ≠ 0), neg_zero]
  · have hfact : ∀ i ∈ Finset.range p,
        (∏ j ∈ Finset.range (p - 1), (x + (i : K) * y + (j : K) * y)) =
          y ^ (p - 1) * ∏ j ∈ Finset.range (p - 1), (x / y + (i : K) + (j : K)) := by
      intro i _
      have hterm : ∀ j : ℕ, x + (i : K) * y + (j : K) * y = y * (x / y + (i : K) + (j : K)) := by
        intro j
        field_simp [hy]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [Finset.sum_congr rfl hfact, ← Finset.mul_sum]
    have hsum : (∑ i ∈ Finset.range p, ∏ j ∈ Finset.range (p - 1), (x / y + (i : K) + (j : K))) = -1 := by
      rw [← sum_prod_ZMod (p := p) (x / y)]
      refine Finset.sum_bij (fun i _ => ((i : ℕ) : ZMod p) - 1) ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ h
        rw [Finset.mem_range] at hi₁ hi₂
        have h1 : ((i₁ : ℕ) : ZMod p) = ((i₂ : ℕ) : ZMod p) := sub_left_inj.mp h
        exact Nat.mod_eq_of_lt hi₁ ▸ Nat.mod_eq_of_lt hi₂ ▸ (ZMod.natCast_eq_natCast_iff' i₁ i₂ p).mp h1
      · intro a _
        refine ⟨(a + 1).val, Finset.mem_range.mpr (ZMod.val_lt (a + 1)), ?_⟩
        rw [ZMod.natCast_zmod_val, add_sub_cancel_right]
      · intro i _
        refine Finset.prod_bij (fun j _ => ((i + j : ℕ) : ZMod p)) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_range] at hj
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          intro h
          have h1 : ((j : ℕ) : ZMod p) = -1 := by
            push_cast at h
            linear_combination h
          have h2 : ((j + 1 : ℕ) : ZMod p) = 0 := by
            push_cast
            linear_combination h1
          have h3 : p ∣ j + 1 := (ZMod.natCast_eq_zero_iff (j + 1) p).mp h2
          have := Nat.le_of_dvd (Nat.succ_pos j) h3
          omega
        · intro j₁ hj₁ j₂ hj₂ h
          rw [Finset.mem_range] at hj₁ hj₂
          have h1 : ((j₁ : ℕ) : ZMod p) = ((j₂ : ℕ) : ZMod p) := by
            push_cast at h
            linear_combination h
          exact Nat.mod_eq_of_lt (by omega : j₁ < p) ▸ Nat.mod_eq_of_lt (by omega : j₂ < p) ▸
            (ZMod.natCast_eq_natCast_iff' j₁ j₂ p).mp h1
        · intro b hb
          rw [Finset.mem_erase] at hb
          let d := (b - (i : ZMod p)).val
          refine ⟨d, Finset.mem_range.mpr ?_, ?_⟩
          · have hlt := (b - (i : ZMod p)).val_lt
            have hne : (b - (i : ZMod p)) ≠ -1 := by
              intro h
              apply hb.1
              linear_combination h
            have hne_val : d ≠ p - 1 := by
              intro h
              apply hne
              have : (d : ZMod p) = ((p - 1 : ℕ) : ZMod p) := congrArg Nat.cast h
              rw [ZMod.natCast_zmod_val] at this
              rw [this, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
            omega
          · push_cast
            rw [ZMod.natCast_zmod_val]
            ring
        · intro j _
          have hcast : ZMod.castHom (dvd_refl p) K ((i + j : ℕ) : ZMod p) = (i : K) + (j : K) := by
            simp
          rw [hcast, add_assoc]
    rw [hsum, mul_neg_one]
