import OMAStatements.S_oeis_a073165
import Mathlib.Tactic

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a073165

private lemma ascPoch_eval_succ (k : ℕ) (a : ℚ) :
    (ascPochhammer ℚ (k + 1)).eval a = (ascPochhammer ℚ k).eval a * (a + k) := by
  rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_natCast]

private lemma ascPoch_eval_one (k : ℕ) :
    (ascPochhammer ℚ k).eval 1 = (k.factorial : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPoch_eval_succ, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma rowT_zero (n : ℕ) : rowT n 0 = 1 := by
  simp [rowT]

private lemma hyperCoeff_zero (n : ℕ) : hyperCoeff n 0 = 1 := by
  simp [hyperCoeff]

private lemma rowT_succ (n k : ℕ) :
    rowT n (k + 1) = rowT n k *
      (∏ i ∈ Finset.Icc 1 (k + 1), ((n : ℚ) + i + (k + 1 : ℕ) - 1) / ((i : ℚ) + (k + 1 : ℕ) - 1)) := by
  unfold rowT
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  conv_lhs => rw [hIcc, Finset.prod_insert (by simp)]
  have hinner : ∀ i ∈ Finset.Icc 1 k,
      (∏ j ∈ Finset.Icc i (k + 1), ((n : ℚ) + i + j - 1) / ((i : ℚ) + j - 1)) =
      (∏ j ∈ Finset.Icc i k, ((n : ℚ) + i + j - 1) / ((i : ℚ) + j - 1)) *
        (((n : ℚ) + i + (k + 1 : ℕ) - 1) / ((i : ℚ) + (k + 1 : ℕ) - 1)) := by
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    have h1 : Finset.Icc i (k + 1) = insert (k + 1) (Finset.Icc i k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.prod_insert (by simp), mul_comm]
  rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib]
  have hlast : Finset.Icc (k + 1) (k + 1) = {k + 1} := Finset.Icc_self (k + 1)
  rw [hlast, Finset.prod_singleton]
  conv_rhs => rw [hIcc, Finset.prod_insert (by simp)]
  ring

private lemma telescope_prod (n k : ℕ) :
    (∏ i ∈ Finset.Icc 1 (k + 1), ((n : ℚ) + i + (k + 1 : ℕ) - 1) / ((i : ℚ) + (k + 1 : ℕ) - 1)) =
    (∏ r ∈ Finset.range n, (2 * (k : ℚ) + 2 + r)) / (∏ r ∈ Finset.range n, ((k : ℚ) + 1 + r)) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, div_one]
    apply Finset.prod_eq_one
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    have hden : ((i : ℚ) + (k + 1 : ℕ) - 1) ≠ 0 := by
      have hi1 : (1 : ℚ) ≤ (i : ℚ) := by exact_mod_cast hi'.1
      have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
      push_cast; linarith
    rw [Nat.cast_zero, zero_add, div_self hden]
  | succ n ih =>
    have hstep :
        (∏ i ∈ Finset.Icc 1 (k + 1), (((n + 1 : ℕ) : ℚ) + i + (k + 1 : ℕ) - 1) / ((i : ℚ) + (k + 1 : ℕ) - 1)) =
        (∏ i ∈ Finset.Icc 1 (k + 1), ((n : ℚ) + i + (k + 1 : ℕ) - 1) / ((i : ℚ) + (k + 1 : ℕ) - 1)) *
          ((2 * (k : ℚ) + 2 + n) / ((k : ℚ) + 1 + n)) := by
      have hnum :
          (∏ i ∈ Finset.Icc 1 (k + 1), (((n + 1 : ℕ) : ℚ) + i + (k + 1 : ℕ) - 1)) * ((k : ℚ) + 1 + n) =
          (∏ i ∈ Finset.Icc 1 (k + 1), ((n : ℚ) + i + (k + 1 : ℕ) - 1)) * (2 * (k : ℚ) + 2 + n) := by
        have h1 : (∏ i ∈ Finset.Icc 1 (k + 1), (((n + 1 : ℕ) : ℚ) + i + (k + 1 : ℕ) - 1)) =
            ∏ j ∈ Finset.Icc 2 (k + 2), ((n : ℚ) + j + (k + 1 : ℕ) - 1) := by
          apply Finset.prod_bij (fun i _ => i + 1)
          · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
          · intro i1 _ i2 _ h; omega
          · intro j hj
            simp only [Finset.mem_Icc] at hj
            exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro i _; push_cast; ring
        rw [h1]
        have hL : Finset.Icc 1 (k + 2) = insert 1 (Finset.Icc 2 (k + 2)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hR : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have heq1 : ∏ j ∈ Finset.Icc 1 (k + 2), ((n : ℚ) + j + (k + 1 : ℕ) - 1) =
            ((n : ℚ) + (1 : ℕ) + (k + 1 : ℕ) - 1) * ∏ j ∈ Finset.Icc 2 (k + 2), ((n : ℚ) + j + (k + 1 : ℕ) - 1) := by
          rw [hL, Finset.prod_insert (by simp)]
        have heq2 : ∏ j ∈ Finset.Icc 1 (k + 2), ((n : ℚ) + j + (k + 1 : ℕ) - 1) =
            ((n : ℚ) + (k + 2 : ℕ) + (k + 1 : ℕ) - 1) * ∏ j ∈ Finset.Icc 1 (k + 1), ((n : ℚ) + j + (k + 1 : ℕ) - 1) := by
          rw [hR, Finset.prod_insert (by simp)]
        have hcomb : ((n : ℚ) + (1 : ℕ) + (k + 1 : ℕ) - 1) * ∏ j ∈ Finset.Icc 2 (k + 2), ((n : ℚ) + j + (k + 1 : ℕ) - 1) =
            ((n : ℚ) + (k + 2 : ℕ) + (k + 1 : ℕ) - 1) * ∏ j ∈ Finset.Icc 1 (k + 1), ((n : ℚ) + j + (k + 1 : ℕ) - 1) :=
          heq1.symm.trans heq2
        have hc1 : ((n : ℚ) + (1 : ℕ) + (k + 1 : ℕ) - 1) = (k : ℚ) + 1 + n := by push_cast; ring
        have hc2 : ((n : ℚ) + (k + 2 : ℕ) + (k + 1 : ℕ) - 1) = 2 * (k : ℚ) + 2 + n := by push_cast; ring
        rw [hc1, hc2] at hcomb
        linarith [mul_comm ((k : ℚ) + 1 + n) (∏ j ∈ Finset.Icc 2 (k + 2), ((n : ℚ) + j + (k + 1 : ℕ) - 1)),
                  mul_comm (2 * (k : ℚ) + 2 + n) (∏ j ∈ Finset.Icc 1 (k + 1), ((n : ℚ) + j + (k + 1 : ℕ) - 1))]
      rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
      have hden_ne : (∏ i ∈ Finset.Icc 1 (k + 1), ((i : ℚ) + (k + 1 : ℕ) - 1)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro i hi
        have hi1 : (1 : ℚ) ≤ (i : ℚ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
        push_cast; linarith
      have hkn_ne : ((k : ℚ) + 1 + n) ≠ 0 := by positivity
      field_simp [hden_ne, hkn_ne]
      linarith [hnum]
    rw [hstep, ih, Finset.prod_range_succ, Finset.prod_range_succ, mul_div_mul_comm]

private lemma prod_range_two_mul (f : ℕ → ℚ) (m : ℕ) :
    ∏ r ∈ Finset.range (2 * m), f r =
      (∏ t ∈ Finset.range m, f (2 * t)) * (∏ t ∈ Finset.range m, f (2 * t + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
      Finset.prod_range_succ, Finset.prod_range_succ, ih,
      Finset.prod_range_succ, Finset.prod_range_succ]
    ring

private lemma prod_range_add (f : ℕ → ℚ) (a b : ℕ) :
    ∏ r ∈ Finset.range (a + b), f r =
      (∏ r ∈ Finset.range a, f r) * (∏ r ∈ Finset.range b, f (a + r)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Finset.prod_range_succ, Finset.prod_range_succ, ih]
    ring

private lemma prod_even_part (m k : ℕ) :
    ∏ t ∈ Finset.range m, (2 * (k : ℚ) + 2 + ((2 * t : ℕ) : ℚ)) =
      (2 : ℚ) ^ m * ∏ t ∈ Finset.range m, ((k : ℚ) + 1 + t) := by
  have h2 : (2 : ℚ) ^ m = ∏ _t ∈ Finset.range m, (2 : ℚ) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [h2, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t _
  push_cast; ring

private lemma prod_odd_part (m k : ℕ) :
    ∏ t ∈ Finset.range m, (2 * (k : ℚ) + 2 + ((2 * t + 1 : ℕ) : ℚ)) =
      (2 : ℚ) ^ m * ∏ i ∈ Finset.Icc 1 m, ((2 * (i : ℚ) + 1) / 2 + k) := by
  have hbij : ∏ i ∈ Finset.Icc 1 m, ((2 * (i : ℚ) + 1) / 2 + k) =
      ∏ t ∈ Finset.range m, ((2 * ((t + 1 : ℕ) : ℚ) + 1) / 2 + k) := by
    apply Finset.prod_bij (fun i _ => i - 1)
    · intro i hi; simp only [Finset.mem_Icc] at hi; exact Finset.mem_range.mpr (by omega)
    · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_Icc] at hi1 hi2; omega
    · intro t ht; simp only [Finset.mem_range] at ht
      exact ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; simp only [Finset.mem_Icc] at hi
      rw [Nat.sub_add_cancel hi.1]
  have h2 : (2 : ℚ) ^ m = ∏ _t ∈ Finset.range m, (2 : ℚ) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hbij, h2, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t _
  push_cast; ring

private lemma ratio_eq (n k : ℕ) :
    (∏ r ∈ Finset.range n, (2 * (k : ℚ) + 2 + r)) / (∏ r ∈ Finset.range n, ((k : ℚ) + 1 + r)) =
    ((∏ i ∈ Finset.Icc 1 (n / 2), ((2 * (i : ℚ) + 1) / 2 + k)) /
      (∏ j ∈ Finset.range (n / 2), ((n : ℚ) - j + k))) * (2 : ℚ) ^ n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hdiv : (2 * m) / 2 = m := by omega
    rw [hdiv, prod_range_two_mul (fun r => 2 * (k : ℚ) + 2 + r) m, prod_even_part, prod_odd_part]
    have hden : ∏ r ∈ Finset.range (2 * m), ((k : ℚ) + 1 + r) =
        (∏ t ∈ Finset.range m, ((k : ℚ) + 1 + t)) *
          (∏ j ∈ Finset.range m, (((2 * m : ℕ) : ℚ) - j + k)) := by
      rw [show 2 * m = m + m by omega, prod_range_add]
      congr 1
      apply Finset.prod_bij (fun r _ => m - 1 - r)
      · intro r hr; simp only [Finset.mem_range] at hr ⊢; omega
      · intro r1 hr1 r2 hr2 h; simp only [Finset.mem_range] at hr1 hr2; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨m - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r hr
        simp only [Finset.mem_range] at hr
        have hcast : ((m - 1 - r : ℕ) : ℚ) = (m : ℚ) - 1 - r := by
          have hle : r + 1 ≤ m := by omega
          have : (m - 1 - r) + (r + 1) = m := by omega
          have hq : ((m - 1 - r : ℕ) : ℚ) + ((r + 1 : ℕ) : ℚ) = (m : ℚ) := by exact_mod_cast this
          push_cast at hq; linarith
        rw [hcast]; push_cast; ring
    rw [hden]
    have hp1 : (∏ t ∈ Finset.range m, ((k : ℚ) + 1 + t)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun t _ => by positivity
    have hp2 : (∏ j ∈ Finset.range m, (((2 * m : ℕ) : ℚ) - j + k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => by
        have hj' : j < m := Finset.mem_range.mp hj
        have hlt : (j : ℚ) < ((2 * m : ℕ) : ℚ) := by exact_mod_cast (show j < 2 * m by omega)
        linarith [show (0 : ℚ) ≤ k from Nat.cast_nonneg k]
    rw [show (2 : ℚ) ^ (2 * m) = (2 : ℚ) ^ m * (2 : ℚ) ^ m by rw [← pow_add, two_mul]]
    field_simp [hp1, hp2]
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv, Finset.prod_range_succ, prod_range_two_mul (fun r => 2 * (k : ℚ) + 2 + r) m,
      prod_even_part, prod_odd_part]
    have hden : ∏ r ∈ Finset.range (2 * m + 1), ((k : ℚ) + 1 + r) =
        (∏ t ∈ Finset.range (m + 1), ((k : ℚ) + 1 + t)) *
          (∏ j ∈ Finset.range m, (((2 * m + 1 : ℕ) : ℚ) - j + k)) := by
      rw [show 2 * m + 1 = (m + 1) + m by omega, prod_range_add]
      congr 1
      apply Finset.prod_bij (fun r _ => m - 1 - r)
      · intro r hr; simp only [Finset.mem_range] at hr ⊢; omega
      · intro r1 hr1 r2 hr2 h; simp only [Finset.mem_range] at hr1 hr2; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨m - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r hr
        simp only [Finset.mem_range] at hr
        have hcast : ((m - 1 - r : ℕ) : ℚ) = (m : ℚ) - 1 - r := by
          have : (m - 1 - r) + (r + 1) = m := by omega
          have hq : ((m - 1 - r : ℕ) : ℚ) + ((r + 1 : ℕ) : ℚ) = (m : ℚ) := by exact_mod_cast this
          push_cast at hq; linarith
        rw [hcast]; push_cast; ring
    rw [hden, Finset.prod_range_succ (fun t => (k : ℚ) + 1 + t) m]
    have hp1 : (∏ t ∈ Finset.range m, ((k : ℚ) + 1 + t)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun t _ => by positivity
    have hpm : ((k : ℚ) + 1 + m) ≠ 0 := by positivity
    have hp2 : (∏ j ∈ Finset.range m, (((2 * m + 1 : ℕ) : ℚ) - j + k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => by
        have hj' : j < m := Finset.mem_range.mp hj
        have hlt : (j : ℚ) < ((2 * m + 1 : ℕ) : ℚ) := by exact_mod_cast (show j < 2 * m + 1 by omega)
        linarith [show (0 : ℚ) ≤ k from Nat.cast_nonneg k]
    have hlast : (2 * (k : ℚ) + 2 + ((2 * m : ℕ) : ℚ)) = 2 * ((k : ℚ) + 1 + m) := by push_cast; ring
    rw [hlast, show (2 : ℚ) ^ (2 * m + 1) = 2 * (2 : ℚ) ^ m * (2 : ℚ) ^ m by
      rw [pow_succ, two_mul, pow_add]; ring]
    field_simp [hp1, hpm, hp2]

private lemma hyperCoeff_succ (n k : ℕ) :
    hyperCoeff n (k + 1) = hyperCoeff n k *
      (((∏ i ∈ Finset.Icc 1 (n / 2), ((2 * (i : ℚ) + 1) / 2 + k)) /
        (∏ j ∈ Finset.range (n / 2), ((n : ℚ) - j + k))) * (2 : ℚ) ^ n) := by
  unfold hyperCoeff
  have hsplit_num : ∀ r : ℕ,
      ∏ i ∈ Finset.range (n / 2 + 1), (ascPochhammer ℚ r).eval (upper i) =
      (r.factorial : ℚ) * ∏ i ∈ Finset.Icc 1 (n / 2), (ascPochhammer ℚ r).eval ((2 * (i : ℚ) + 1) / 2) := by
    intro r
    have h0 : Finset.range (n / 2 + 1) = insert 0 (Finset.Icc 1 (n / 2)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h0, Finset.prod_insert (by simp)]
    congr 1
    · simp [upper, ascPoch_eval_one]
    · apply Finset.prod_congr rfl
      intro i hi
      have hi' : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      simp [upper, show i ≠ 0 by omega]
  rw [hsplit_num (k + 1), hsplit_num k]
  have hfac_ne : ((k.factorial : ℚ)) ≠ 0 := by positivity
  have hfac1_ne : (((k + 1).factorial : ℚ)) ≠ 0 := by positivity
  have hnum_step :
      ∏ i ∈ Finset.Icc 1 (n / 2), (ascPochhammer ℚ (k + 1)).eval ((2 * (i : ℚ) + 1) / 2) =
      (∏ i ∈ Finset.Icc 1 (n / 2), (ascPochhammer ℚ k).eval ((2 * (i : ℚ) + 1) / 2)) *
        (∏ i ∈ Finset.Icc 1 (n / 2), ((2 * (i : ℚ) + 1) / 2 + k)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    exact ascPoch_eval_succ k _
  have hden_step :
      ∏ j ∈ Finset.range (n / 2), (ascPochhammer ℚ (k + 1)).eval ((n : ℚ) - j) =
      (∏ j ∈ Finset.range (n / 2), (ascPochhammer ℚ k).eval ((n : ℚ) - j)) *
        (∏ j ∈ Finset.range (n / 2), ((n : ℚ) - j + k)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    exact ascPoch_eval_succ k _
  rw [hnum_step, hden_step, pow_succ]
  field_simp [hfac_ne, hfac1_ne]

end OMA.S_oeis_a073165

theorem OMA.solution : type_of% @OMA.S_oeis_a073165.main := by
  intro n k
  induction k with
  | zero =>
    rw [OMA.S_oeis_a073165.rowT_zero, OMA.S_oeis_a073165.hyperCoeff_zero]
  | succ k ih =>
    rw [OMA.S_oeis_a073165.rowT_succ, OMA.S_oeis_a073165.telescope_prod,
      OMA.S_oeis_a073165.ratio_eq, ih, OMA.S_oeis_a073165.hyperCoeff_succ]
