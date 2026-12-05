import OMAStatements.S_mo_446718
import Mathlib

/-!
Greedy algorithm (Fibonacci-Sylvester) for `a/b < 1/N`, by strong induction on the numerator:
subtracting `1/n` with `n` the least integer such that `1/n ≤ a/b` lowers the numerator and keeps
the remainder below `1/n`, so all denominators are distinct. For a general `r > 0`, first take the
harmonic sum `1 + ... + 1/k` with `k` maximal such that it is at most `r` (the harmonic series
diverges), then expand the remainder `< 1/(k+1)` greedily.
-/

theorem OMA.solution : type_of% @OMA.S_mo_446718.main := by
  intro r hr
  have Q : ∀ a b N : ℕ, 1 ≤ N → a * N < b →
      ∃ S : Finset ℕ, (∀ x ∈ S, N < x) ∧ (a : ℚ) / b = ∑ x ∈ S, 1 / (x : ℚ) := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro b N hN hab
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · exact ⟨∅, by simp, by simp⟩
      have hab' : a < b := by nlinarith
      have hb : 0 < b := by omega
      obtain ⟨q, hq⟩ : ∃ q, q = (b - 1) / a := ⟨_, rfl⟩
      have hdm := Nat.div_add_mod (b - 1) a
      have hml := Nat.mod_lt (b - 1) ha
      rw [← hq] at hdm
      have hc : b ≤ a * (q + 1) := by rw [mul_add_one]; omega
      obtain ⟨c, hc'⟩ := Nat.exists_eq_add_of_le hc
      have hcA : c < a := by rw [mul_add_one] at hc'; omega
      have hNq : N < q + 1 := by
        by_contra hcon
        have h1 : q + 1 ≤ N := by omega
        have := Nat.mul_le_mul_left a h1
        omega
      obtain ⟨S, hS1, hS2⟩ := ih c hcA (b * (q + 1)) (q + 1) (by omega) (by nlinarith)
      refine ⟨insert (q + 1) S, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.1 hx with rfl | h
        · exact hNq
        · have := hS1 x h
          omega
      · rw [Finset.sum_insert (fun h => by have := hS1 _ h; omega), ← hS2]
        have hcast : (b : ℚ) + c = a * ((q : ℚ) + 1) := by exact_mod_cast hc'.symm
        have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have hq1 : (q : ℚ) + 1 ≠ 0 := by positivity
        push_cast
        rw [div_add_div _ _ hq1 (mul_ne_zero hbq hq1),
          div_eq_div_iff hbq (mul_ne_zero hq1 (mul_ne_zero hbq hq1))]
        linear_combination (-(b : ℚ) * ((q : ℚ) + 1)) * hcast
  have hex : ∃ k, r < harmonic k := by
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp r)
    have h1 : (r : ℝ) < Real.log ↑(n + 1) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      push_cast
      linarith
    have h2 := log_add_one_le_harmonic n
    exact ⟨n, by exact_mod_cast h1.trans_le h2⟩
  classical
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_succ_of_ne_zero (by
    intro h0
    have := Nat.find_spec hex
    rw [h0, harmonic_zero] at this
    linarith)
  have h1 : r < harmonic (k + 1) := hk ▸ Nat.find_spec hex
  have h2 : harmonic k ≤ r := not_lt.1 (Nat.find_min hex (by omega))
  rw [harmonic_succ] at h1
  push_cast at h1
  obtain ⟨s, hs⟩ : ∃ s, s = r - harmonic k := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have hk1 : (0 : ℚ) < (k : ℚ) + 1 := by positivity
  have hinv : ((k : ℚ) + 1) * ((k : ℚ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hk1.ne'
  have hs1 : s * ((k : ℚ) + 1) < 1 := by rw [hs]; nlinarith
  have hnum : (0 : ℤ) ≤ s.num := Rat.num_nonneg.2 hs0
  have hnz : ((s.num.toNat : ℕ) : ℤ) = s.num := Int.toNat_of_nonneg hnum
  have hnq : ((s.num.toNat : ℕ) : ℚ) = (s.num : ℚ) := by exact_mod_cast hnz
  have hsab : ((s.num.toNat : ℕ) : ℚ) / (s.den : ℚ) = s := by
    rw [hnq]
    exact Rat.num_div_den s
  have hb : (0 : ℚ) < s.den := by exact_mod_cast s.pos
  have habq : ((s.num.toNat : ℕ) : ℚ) * ((k : ℚ) + 1) < s.den := by
    rw [← hsab, div_mul_eq_mul_div, div_lt_one hb] at hs1
    exact hs1
  have habN : s.num.toNat * (k + 1) < s.den := by exact_mod_cast habq
  obtain ⟨S, hS1, hS2⟩ := Q s.num.toNat s.den (k + 1) (by omega) habN
  have hh : harmonic k = ∑ i ∈ Finset.Icc 1 k, 1 / (i : ℚ) := by
    rw [harmonic_eq_sum_Icc]
    simp only [one_div]
  refine ⟨Finset.Icc 1 k ∪ S, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact (Finset.mem_Icc.1 h).1
    · have := hS1 x h
      omega
  · rw [Finset.sum_union (Finset.disjoint_left.2 fun x hx hx' => by
      have := hS1 x hx'
      have := (Finset.mem_Icc.1 hx).2
      omega), ← hS2, hsab, ← hh, hs]
    ring
