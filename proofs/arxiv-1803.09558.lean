import OMAStatements.S_arxiv_1803_09558

namespace OMA.P_arxiv_1803_09558

open OMA.S_arxiv_1803_09558

theorem solution : type_of% @OMA.S_arxiv_1803_09558.main := by
  intro k _ p _ hp f hf hsupport
  let _ : Fact p.Prime := ⟨hp⟩
  -- f is not a p-th power in LaurentSeries k!
  have hnot_pow : ∀ g : LaurentSeries k, g ^ p ≠ f := by
    intro g hg
    -- Since f ≠ 0, pick i with f.coeff i ≠ 0; by hsupport, ¬ (p ∣ i)!
    have hex : ∃ i : ℤ, f.coeff i ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (HahnSeries.ext (funext h))
    obtain ⟨i, hi⟩ := hex
    have hndvd : ¬ ((p : ℤ) ∣ i) := fun hd => hi (hsupport i hd)
    -- Show (g ^ p).coeff i = 0 whenever ¬ (p ∣ i) in char p!
    -- Wait: in LaurentSeries k (char p), (g ^ p).coeff i = 0 unless p ∣ i!
    -- Proof: let g = ∑_n c_n T^n; wait, HahnSeries.single or Frobenius on LaurentSeries!
    -- Use HahnSeries.coeff_pow_char or direct Frobenius: define F(g) with (F g).coeff j = if p ∣ j then (g.coeff (j / p))^p else 0
    -- and check F is a ring hom agreeing with g^p? No, even simpler:
    -- LaurentSeries k is a field of char p, and for any g, consider truncating or using power series!
    -- Write g = single m 1 * h where h ∈ PowerSeries k (m = g.order)!
    -- Then g ^ p = single (p * m) 1 * (h ^ p), and in PowerSeries k of char p,
    -- (h ^ p).coeff n = 0 whenever ¬ (p ∣ n)!
    by_cases hg0 : g = 0
    · subst hg0
      rw [zero_pow hp.ne_zero] at hg
      exact hf hg.symm
    · -- Write g = HahnSeries.single g.order 1 * (ofPowerSeries h)
      let m : ℤ := g.order
      let h : PowerSeries k := PowerSeries.mk fun n : ℕ => g.coeff (m + n)
      have hg_eq : g = HahnSeries.single m (1 : k) * HahnSeries.ofPowerSeries ℤ k h := by
        ext j
        rw [HahnSeries.coeff_single_mul, one_mul]
        by_cases hj : m ≤ j
        · have hsub : ∃ n : ℕ, j - m = n := ⟨(j - m).toNat, by omega⟩
          rcases hsub with ⟨n, hn⟩
          rw [hn, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
          congr 1; omega
        · push Not at hj
          have hzero_g : g.coeff j = 0 := HahnSeries.coeff_eq_zero_of_lt_order hj
          have hneg : j - m < 0 := by omega
          have hzero_p : (HahnSeries.ofPowerSeries ℤ k h).coeff (j - m) = 0 := by
            rw [HahnSeries.ofPowerSeries_apply]
            exact HahnSeries.embDomain_of_notMem_range (by
              rintro ⟨n, hn⟩
              have : (n : ℤ) = j - m := hn
              omega)
          rw [hzero_g, hzero_p]
      have hgp : g ^ p = HahnSeries.single (p * m) (1 : k) *
          HahnSeries.ofPowerSeries ℤ k (h ^ p) := by
        rw [hg_eq, mul_pow, HahnSeries.single_pow, one_pow, nsmul_eq_mul, map_pow]
      -- In PowerSeries k of char p, (h ^ p).coeff n = 0 if ¬ (p ∣ n)!
      -- Prove via Polynomial truncation: (h ^ p).coeff n = ((h.trunc (n + 1)) ^ p).coeff n!
      have hpow_coeff : ∀ n : ℕ, ¬ (p ∣ n) → PowerSeries.coeff n (h ^ p) = 0 := by
        intro n hnd
        let q : Polynomial k := h.trunc (n + 1)
        have htrunc_eq : PowerSeries.coeff n (h ^ p) = (q ^ p).coeff n := by
          have hmod : ∀ (r : ℕ) (a b : PowerSeries k),
              (∀ j ≤ n, PowerSeries.coeff j a = PowerSeries.coeff j b) →
              ∀ j ≤ n, PowerSeries.coeff j (a ^ r) = PowerSeries.coeff j (b ^ r) := by
            intro r a b hab
            induction r with
            | zero => intro j _; simp
            | succ r ih =>
              intro j hj
              rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
              refine Finset.sum_congr rfl fun x hx => ?_
              have hx_add := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
              rw [ih x.1 (by omega), hab x.2 (by omega)]
          have hq_eq : ∀ j ≤ n, PowerSeries.coeff j h = PowerSeries.coeff j (q : PowerSeries k) := by
            intro j hj
            rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos (by omega)]
          rw [hmod p h (q : PowerSeries k) hq_eq n le_rfl]
          rw [← Polynomial.coe_pow, Polynomial.coeff_coe]
        rw [htrunc_eq]
        -- Now (q ^ p) = Polynomial.expand k p (q.map (frobenius k p))!
        -- Actually even simpler: induction on q using Polynomial.induction_on'!
        have hpoly : ∀ P : Polynomial k, (P ^ p).coeff n = 0 := by
          intro P
          induction P using Polynomial.induction_on' with
          | add P₁ P₂ h₁ h₂ =>
            rw [add_pow_char, Polynomial.coeff_add, h₁, h₂, add_zero]
          | monomial d c =>
            rw [Polynomial.monomial_pow, Polynomial.coeff_monomial, if_neg]
            intro heq
            exact hnd ⟨d, by linarith⟩
        exact hpoly q
      have hcoeff_i : (g ^ p).coeff i = 0 := by
        rw [hgp, HahnSeries.coeff_single_mul, one_mul]
        by_cases hle : (p : ℤ) * m ≤ i
        · have hsub : ∃ n : ℕ, i - (p : ℤ) * m = n := ⟨(i - (p : ℤ) * m).toNat, by omega⟩
          rcases hsub with ⟨n, hn⟩
          rw [hn, HahnSeries.ofPowerSeries_apply_coeff]
          apply hpow_coeff n
          intro hd
          rcases hd with ⟨r, rfl⟩
          apply hndvd
          refine ⟨m + r, ?_⟩
          have h1 : i = (p : ℤ) * m + (p : ℤ) * (r : ℤ) := by omega
          rw [h1]; ring
        · push Not at hle
          rw [HahnSeries.ofPowerSeries_apply]
          exact HahnSeries.embDomain_of_notMem_range (by
            rintro ⟨n, hn⟩
            have : (n : ℤ) = i - (p : ℤ) * m := hn
            omega)
      rw [hg] at hcoeff_i
      exact hi hcoeff_i
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C f) :=
    X_pow_sub_C_irreducible_of_prime hp hnot_pow
  let _ : Fact (Irreducible (Polynomial.X ^ p - Polynomial.C f)) := ⟨hirr⟩
  exact Field.toIsField _

end OMA.P_arxiv_1803_09558

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_09558.main :=
  OMA.P_arxiv_1803_09558.solution
