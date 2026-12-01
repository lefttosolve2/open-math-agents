import OMAReductions.R_oeis_a047873_R1

open OMA.S_oeis_a047873

namespace A8A047873

lemma two_t (k : ℕ) : 2 * t k = k * (k + 1) := by
  unfold t
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

lemma ceil_mono {A B h k : ℕ} (hh : 0 < h) (hk : 0 < k) (hAB : A * k ≤ B * h) :
    (A + (h - 1)) / h ≤ (B + (k - 1)) / k := by
  obtain ⟨c, hc⟩ : ∃ c, c = (B + (k - 1)) / k := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (B + (k - 1)) % k := ⟨_, rfl⟩
  have hdm : k * c + m = B + (k - 1) := by rw [hc, hm]; exact Nat.div_add_mod _ _
  have hml : m < k := by rw [hm]; exact Nat.mod_lt _ hk
  rw [← hc]
  have hB : B ≤ k * c := by omega
  have hA : A ≤ c * h := by
    have h1 : A * k ≤ c * h * k := by
      calc A * k ≤ B * h := hAB
        _ ≤ (k * c) * h := Nat.mul_le_mul_right _ hB
        _ = c * h * k := by ring
    exact Nat.le_of_mul_le_mul_right h1 hk
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hh, Nat.succ_mul]
  omega

lemma poly (q j r d : ℤ) (hq : 0 ≤ q) (hj : j = 0 ∨ j = 1 ∨ j = 2) (hr1 : 1 ≤ r)
    (hd1 : 1 ≤ d) (hrd : r + d = 3 * q + j) :
    (3 * q + j + r) * ((d + 1) * (3 * q + j + r) + 2) ≤
      (4 * q + j + 1) * ((2 * q + j) * (4 * q + j + 1) + 2) := by
  have hd : d = 3 * q + j - r := by linarith
  subst hd
  have hr : r ≤ 3 * q + j - 1 := by linarith
  rcases hj with rfl | rfl | rfl
  · have hD : ((3 * q + 0) + q + 1) * (((3 * q + 0) - q) * ((3 * q + 0) + q + 1) + 2) -
        ((3 * q + 0) + r) * (((3 * q + 0) - r + 1) * ((3 * q + 0) + r) + 2) =
        (q - r + 1) * (5 * q ^ 2 - 4 * q * r + 2 * q - r ^ 2 + 2) := by ring
    rcases lt_trichotomy r (q + 1) with h | h | h
    · have hQ : 0 ≤ 5 * q ^ 2 - 4 * q * r + 2 * q - r ^ 2 + 2 := by
        nlinarith [mul_nonneg (show 0 ≤ q - r by linarith) hq,
          mul_nonneg (show 0 ≤ q - r by linarith) (show 0 ≤ q + r by linarith)]
      nlinarith [mul_nonneg (show 0 ≤ q - r + 1 by linarith) hQ]
    · subst h; nlinarith
    · have hQ : 5 * q ^ 2 - 4 * q * r + 2 * q - r ^ 2 + 2 ≤ 0 := by
        nlinarith [mul_nonneg (show 0 ≤ r - q - 2 by linarith) hq,
          sq_nonneg (r - q - 2)]
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (show q - r + 1 ≤ 0 by linarith) hQ]
  · have hD : ((3 * q + 1) + q + 1) * (((3 * q + 1) - q) * ((3 * q + 1) + q + 1) + 2) -
        ((3 * q + 1) + r) * (((3 * q + 1) - r + 1) * ((3 * q + 1) + r) + 2) =
        (q - r + 1) * (5 * q ^ 2 - 4 * q * r + 7 * q - r ^ 2 - r + 4) := by ring
    rcases lt_trichotomy r (q + 1) with h | h | h
    · have hQ : 0 ≤ 5 * q ^ 2 - 4 * q * r + 7 * q - r ^ 2 - r + 4 := by
        nlinarith [mul_nonneg (show 0 ≤ q - r by linarith) hq,
          mul_nonneg (show 0 ≤ q - r by linarith) (show 0 ≤ q + r by linarith)]
      nlinarith [mul_nonneg (show 0 ≤ q - r + 1 by linarith) hQ]
    · subst h; nlinarith
    · have hQ : 5 * q ^ 2 - 4 * q * r + 7 * q - r ^ 2 - r + 4 ≤ 0 := by
        nlinarith [mul_nonneg (show 0 ≤ r - q - 2 by linarith) hq,
          sq_nonneg (r - q - 2)]
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (show q - r + 1 ≤ 0 by linarith) hQ]
  · have hD : ((3 * q + 2) + q + 1) * (((3 * q + 2) - q) * ((3 * q + 2) + q + 1) + 2) -
        ((3 * q + 2) + r) * (((3 * q + 2) - r + 1) * ((3 * q + 2) + r) + 2) =
        (q - r + 1) * (5 * q ^ 2 - 4 * q * r + 12 * q - r ^ 2 - 2 * r + 8) := by ring
    rcases lt_trichotomy r (q + 1) with h | h | h
    · have hQ : 0 ≤ 5 * q ^ 2 - 4 * q * r + 12 * q - r ^ 2 - 2 * r + 8 := by
        nlinarith [mul_nonneg (show 0 ≤ q - r by linarith) hq,
          mul_nonneg (show 0 ≤ q - r by linarith) (show 0 ≤ q + r by linarith)]
      nlinarith [mul_nonneg (show 0 ≤ q - r + 1 by linarith) hQ]
    · subst h; nlinarith
    · have hQ : 5 * q ^ 2 - 4 * q * r + 12 * q - r ^ 2 - 2 * r + 8 ≤ 0 := by
        nlinarith [mul_nonneg (show 0 ≤ r - q - 2 by linarith) hq,
          sq_nonneg (r - q - 2)]
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (show q - r + 1 ≤ 0 by linarith) hQ]

/-- The polynomial comparison in ℕ, for `1 ≤ r ≤ n - 1`. -/
lemma polyN (n r : ℕ) (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hr : r ≤ n - 1) :
    (n + r) * ((n - r + 1) * (n + r) + 2) ≤
      (n + n / 3 + 1) * ((n - n / 3) * (n + n / 3 + 1) + 2) := by
  obtain ⟨q, hq⟩ : ∃ q, q = n / 3 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = n % 3 := ⟨_, rfl⟩
  have hnqj : n = 3 * q + j := by omega
  have hj3 : j < 3 := by omega
  obtain ⟨d, hd⟩ : ∃ d, d = n - r := ⟨_, rfl⟩
  have hrd : r + d = 3 * q + j := by omega
  have hd1 : 1 ≤ d := by omega
  have e1 : n - r + 1 = d + 1 := by omega
  have e2 : n - n / 3 = 2 * q + j := by omega
  rw [e1, e2, ← hq, hnqj]
  have key := poly (q : ℤ) (j : ℤ) (r : ℤ) (d : ℤ) (by positivity) (by omega)
    (by exact_mod_cast hr1) (by exact_mod_cast hd1) (by exact_mod_cast hrd)
  zify
  linarith

lemma cross (n r : ℕ) (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hr : r ≤ n - 1) :
    t (t n - t (r - 1)) * (n - n / 3) ≤ t (t n - t (n / 3)) * (n - r + 1) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hP := polyN n (r' + 1) hn hr1 hr
  have t1 := two_t n
  have t2 := two_t r'
  have t3 := two_t (n / 3)
  have hle1 : t r' ≤ t n := by
    have : r' * (r' + 1) ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hle2 : t (n / 3) ≤ t n := by
    have : (n / 3) * (n / 3 + 1) ≤ n * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  obtain ⟨M, hM⟩ : ∃ M, M = t n - t r' := ⟨_, rfl⟩
  obtain ⟨Ms, hMs⟩ : ∃ Ms, Ms = t n - t (n / 3) := ⟨_, rfl⟩
  rw [← hM, ← hMs]
  have eM : 2 * M = (n - (r' + 1) + 1) * (n + (r' + 1)) := by
    have h1 : (n - (r' + 1) + 1) * (n + (r' + 1)) + r' * (r' + 1) = n * (n + 1) := by
      obtain ⟨d, hd⟩ : ∃ d, n = r' + 1 + d := ⟨n - (r' + 1), by omega⟩
      rw [hd, show r' + 1 + d - (r' + 1) + 1 = d + 1 by omega]
      ring
    omega
  have eMs : 2 * Ms = (n - n / 3) * (n + n / 3 + 1) := by
    have h1 : (n - n / 3) * (n + n / 3 + 1) + (n / 3) * (n / 3 + 1) = n * (n + 1) := by
      obtain ⟨a, ha⟩ : ∃ a, a = n / 3 := ⟨_, rfl⟩
      rw [← ha]
      have hal : a ≤ n := by omega
      obtain ⟨d, rfl⟩ : ∃ d, n = a + d := ⟨n - a, by omega⟩
      rw [Nat.add_sub_cancel_left]
      ring
    omega
  have tM := two_t M
  have tMs := two_t Ms
  have e1 : 8 * (t M * (n - n / 3)) =
      (n - (r' + 1) + 1) * (n - n / 3) * ((n + (r' + 1)) * ((n - (r' + 1) + 1) * (n + (r' + 1)) + 2)) := by
    have : 8 * (t M * (n - n / 3)) = (2 * M) * (2 * M + 2) * (n - n / 3) := by
      rw [show 8 * (t M * (n - n / 3)) = 4 * (2 * t M) * (n - n / 3) by ring, tM]
      ring
    rw [this, eM]
    ring
  have e2 : 8 * (t Ms * (n - (r' + 1) + 1)) =
      (n - (r' + 1) + 1) * (n - n / 3) * ((n + n / 3 + 1) * ((n - n / 3) * (n + n / 3 + 1) + 2)) := by
    have : 8 * (t Ms * (n - (r' + 1) + 1)) = (2 * Ms) * (2 * Ms + 2) * (n - (r' + 1) + 1) := by
      rw [show 8 * (t Ms * (n - (r' + 1) + 1)) = 4 * (2 * t Ms) * (n - (r' + 1) + 1) by ring, tMs]
      ring
    rw [this, eMs]
    ring
  have h8 : 8 * (t M * (n - n / 3)) ≤ 8 * (t Ms * (n - (r' + 1) + 1)) := by
    rw [e1, e2]
    exact Nat.mul_le_mul_left _ hP
  exact Nat.le_of_mul_le_mul_left h8 (by norm_num)

theorem main : ∀ n : ℕ, 2 ≤ n →
    lb n = (t (t n - t (n / 3)) + (n - n / 3 - 1)) / (n - n / 3) := by
  intro n hn
  have hstar : n / 3 + 1 ∈ Finset.Icc 1 (n - 1) := by
    rw [Finset.mem_Icc]; omega
  have hval : (t (t n - t (n / 3 + 1 - 1)) + (n - (n / 3 + 1))) / (n - (n / 3 + 1) + 1) =
      (t (t n - t (n / 3)) + (n - n / 3 - 1)) / (n - n / 3) := by
    rw [show n / 3 + 1 - 1 = n / 3 by omega, show n - (n / 3 + 1) = n - n / 3 - 1 by omega,
      show n - n / 3 - 1 + 1 = n - n / 3 by omega]
  unfold lb
  apply le_antisymm
  · apply Finset.sup_le
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hc := ceil_mono (A := t (t n - t (r - 1))) (B := t (t n - t (n / 3)))
      (h := n - r + 1) (k := n - n / 3) (by omega) (by omega) (cross n r hn hr.1 hr.2)
    rw [show n - r + 1 - 1 = n - r by omega] at hc
    exact hc
  · rw [← hval]
    exact Finset.le_sup (f := fun r => (t (t n - t (r - 1)) + (n - r)) / (n - r + 1)) hstar

end A8A047873

theorem OMA.solution : OMA.R_oeis_a047873_R1.H1 := A8A047873.main
