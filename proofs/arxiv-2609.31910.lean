import OMAStatements.S_arxiv_2609_31910

namespace OMA.P_arxiv_2609_31910

open OMA.S_arxiv_2609_31910 Polynomial
open scoped BigOperators

theorem solution : type_of% @OMA.S_arxiv_2609_31910.main := by
  intro F Γ _ _ v f hvf
  have hvf_ne : v f ≠ 0 := ne_of_gt (lt_trans zero_lt_one hvf)
  have hpow_lt : ∀ m n : ℕ, m < n → v f ^ m < v f ^ n := by
    intro m n hmn
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hmn
    rw [hk]
    have hpos : (0 : Γ) < v f ^ m := pow_pos (lt_trans zero_lt_one hvf) m
    have hge : (1 : Γ) ≤ v f ^ k := one_le_pow₀ hvf.le
    have hgt : (1 : Γ) < v f * v f ^ k :=
      lt_of_lt_of_le hvf (le_mul_of_one_le_right zero_le hge)
    have hmul : v f ^ (m + k + 1) = v f ^ m * (v f * v f ^ k) := by
      rw [pow_succ, pow_add, mul_assoc, mul_comm (v f ^ k)]
    rw [hmul]
    simpa [mul_one] using mul_lt_mul_of_pos_left hgt hpos
  have hval_poly : ∀ G : F[X], (∀ i, v (G.coeff i) ≤ 1) → v G.leadingCoeff = 1 →
      v (G.eval f) = v f ^ G.natDegree := by
    intro G hG hlead
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
    have hlead_val : v (G.coeff G.natDegree * f ^ G.natDegree) = v f ^ G.natDegree := by
      rw [map_mul, map_pow, ← Polynomial.leadingCoeff, hlead, one_mul]
    have hlow_lt : v (∑ i ∈ Finset.range G.natDegree, G.coeff i * f ^ i) < v f ^ G.natDegree := by
      have hterm : ∀ i ∈ Finset.range G.natDegree, v (G.coeff i * f ^ i) < v f ^ G.natDegree := by
        intro i hi
        have hi_lt : i < G.natDegree := Finset.mem_range.mp hi
        rw [map_mul, map_pow]
        calc v (G.coeff i) * v f ^ i
            ≤ 1 * v f ^ i := mul_le_mul_of_nonneg_right (hG i) zero_le
          _ = v f ^ i := one_mul _
          _ < v f ^ G.natDegree := hpow_lt i G.natDegree hi_lt
      have hind : ∀ s : Finset ℕ, (∀ i ∈ s, v (G.coeff i * f ^ i) < v f ^ G.natDegree) →
          v (∑ i ∈ s, G.coeff i * f ^ i) < v f ^ G.natDegree := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro _
          rw [Finset.sum_empty, map_zero]
          exact pow_pos (lt_trans zero_lt_one hvf) G.natDegree
        | @insert a s ha ih =>
          intro hs
          rw [Finset.sum_insert ha]
          exact lt_of_le_of_lt (v.map_add _ _)
            (max_lt (hs a (Finset.mem_insert_self a s))
              (ih fun i hi => hs i (Finset.mem_insert_of_mem hi)))
      exact hind (Finset.range G.natDegree) hterm
    rw [v.map_add_eq_of_lt_right (by rwa [hlead_val]), hlead_val]
  constructor
  · intro G H hG hH hGl hHl
    rw [map_div₀, hval_poly G hG hGl, hval_poly H hH hHl, zpow_sub₀ hvf_ne,
      zpow_natCast, zpow_natCast]
  · intro k _ G hdeg hmem
    let G' : F[X] := G.map (algebraMap k F)
    have hinj : Function.Injective (algebraMap k F) := Subtype.val_injective
    have hdeg' : G'.natDegree = G.natDegree := Polynomial.natDegree_map_eq_of_injective hinj G
    have hG'_coeff : ∀ i, v (G'.coeff i) ≤ 1 := by
      intro i
      rw [Polynomial.coeff_map]
      by_cases h0 : G.coeff i = 0
      · simp [h0]
      · exact le_of_eq (Valuation.IsTrivialOn.eq_one (v := v) (A := k) (a := G.coeff i) h0)
    have hG_ne : G ≠ 0 := by
      intro h0
      simp [h0] at hdeg
    have hlead_ne : G.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hG_ne
    have hG'_lead : v G'.leadingCoeff = 1 := by
      rw [Polynomial.leadingCoeff_map_of_injective hinj]
      exact Valuation.IsTrivialOn.eq_one (v := v) (A := k) (a := G.leadingCoeff) hlead_ne
    have haeval : G.aeval f = G'.eval f := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have hval_gt : 1 < v (G.aeval f) := by
      rw [haeval, hval_poly G' hG'_coeff hG'_lead, hdeg']
      simpa using hpow_lt 0 G.natDegree hdeg
    by_cases hzero : G.aeval f = 0
    · rw [hzero, map_zero] at hval_gt
      exact not_lt_of_ge zero_le hval_gt
    · have h1 : v (G.aeval f) = 1 :=
        Valuation.IsTrivialOn.eq_one (v := v) (A := k) (a := ⟨G.aeval f, hmem⟩)
          (by intro heq; exact hzero (congrArg Subtype.val heq))
      rw [h1] at hval_gt
      exact lt_irrefl _ hval_gt

end OMA.P_arxiv_2609_31910

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31910.main :=
  OMA.P_arxiv_2609_31910.solution
