import OMAStatements.S_arxiv_2306_07911

open OMA.S_arxiv_2306_07911
open Nat

private lemma fact_mul_catalan (n : ℕ) :
    (n + 1)! * catalan n = (2 * n - 1)‼ * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcat : (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
      have h1 := catalan_succ' n
      -- Let's use centralBinom identity: catalan n = centralBinom n / (n + 1)
      have hcb1 : (n + 1) * catalan n = centralBinom n := by
        rw [catalan_eq_centralBinom_div]
        exact Nat.mul_div_cancel' (succ_dvd_centralBinom n)
      have hcb2 : (n + 2) * catalan (n + 1) = centralBinom (n + 1) := by
        rw [catalan_eq_centralBinom_div]
        exact Nat.mul_div_cancel' (succ_dvd_centralBinom (n + 1))
      have hrec : (n + 1) * centralBinom (n + 1) = 2 * (2 * n + 1) * centralBinom n := by
        have := succ_mul_centralBinom_succ n
        linarith
      have hmul : (n + 1) * ((n + 2) * catalan (n + 1)) =
          (n + 1) * (2 * (2 * n + 1) * catalan n) := by
        calc
          (n + 1) * ((n + 2) * catalan (n + 1))
              = (n + 1) * centralBinom (n + 1) := by rw [hcb2]
          _ = 2 * (2 * n + 1) * centralBinom n := hrec
          _ = 2 * (2 * n + 1) * ((n + 1) * catalan n) := by rw [hcb1]
          _ = (n + 1) * (2 * (2 * n + 1) * catalan n) := by ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) hmul
    have hstep : (n + 2)! * catalan (n + 1) = (2 * n + 1) * 2 * ((n + 1)! * catalan n) := by
      calc
        (n + 2)! * catalan (n + 1)
            = (n + 1)! * ((n + 2) * catalan (n + 1)) := by
                rw [Nat.factorial_succ]; ring
        _ = (n + 1)! * (2 * (2 * n + 1) * catalan n) := by rw [hcat]
        _ = (2 * n + 1) * 2 * ((n + 1)! * catalan n) := by ring
    rw [hstep, ih]
    cases n with
    | zero => simp
    | succ m =>
      have hdf : (2 * (m + 1) + 1)‼ = (2 * (m + 1) + 1) * (2 * m + 1)‼ := by
        have h0 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
        rw [h0, Nat.doubleFactorial_add_two]
      have hsub1 : 2 * (m + 1 + 1) - 1 = 2 * (m + 1) + 1 := by omega
      have hsub2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [hsub1, hsub2, hdf, pow_succ]
      ring

private lemma prod_mul_denom (k m : ℕ) (hk : 1 ≤ k) :
    (∏ i ∈ Finset.range m, 2 * (4 * k - 1 + 2 * i)) * ((4 * k - 3)‼ * 2 ^ (2 * k - 1)) =
      (4 * k + 2 * m - 3)‼ * 2 ^ (2 * k + m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ]
    calc
      (∏ i ∈ Finset.range m, 2 * (4 * k - 1 + 2 * i)) * (2 * (4 * k - 1 + 2 * m)) *
          ((4 * k - 3)‼ * 2 ^ (2 * k - 1))
          = (2 * (4 * k - 1 + 2 * m)) *
              ((∏ i ∈ Finset.range m, 2 * (4 * k - 1 + 2 * i)) *
                ((4 * k - 3)‼ * 2 ^ (2 * k - 1))) := by ring
      _ = (2 * (4 * k - 1 + 2 * m)) * ((4 * k + 2 * m - 3)‼ * 2 ^ (2 * k + m - 1)) := by rw [ih]
      _ = (4 * k + 2 * (m + 1) - 3)‼ * 2 ^ (2 * k + (m + 1) - 1) := by
          have ha : 4 * k + 2 * (m + 1) - 3 = (4 * k + 2 * m - 3) + 2 := by omega
          have hb : 4 * k - 1 + 2 * m = (4 * k + 2 * m - 3) + 2 := by omega
          have hc : 2 * k + (m + 1) - 1 = (2 * k + m - 1) + 1 := by omega
          rw [ha, hb, hc, Nat.doubleFactorial_add_two, pow_succ]
          ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07911.main := by
  intro k m hkm
  unfold attachmentCount
  split_ifs with hk
  · subst hk
    have hm : 1 ≤ m := by omega
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have h1 := fact_mul_catalan r
    have hsub : 2 * (r + 1) - 3 = 2 * r - 1 := by omega
    simpa [hsub] using h1
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    have hden : (2 * k)! * catalan (2 * k - 1) = (4 * k - 3)‼ * 2 ^ (2 * k - 1) := by
      have h1 := fact_mul_catalan (2 * k - 1)
      have ha : (2 * k - 1) + 1 = 2 * k := by omega
      have hb : 2 * (2 * k - 1) - 1 = 4 * k - 3 := by omega
      simpa [ha, hb] using h1
    rw [hden]
    have hpos : 0 < (4 * k - 3)‼ * 2 ^ (2 * k - 1) := by
      refine Nat.mul_pos ?_ (by positivity)
      exact Nat.doubleFactorial_pos _
    rw [← prod_mul_denom k m hk1, Nat.mul_div_cancel _ hpos]

