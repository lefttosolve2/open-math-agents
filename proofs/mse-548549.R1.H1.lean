import OMAReductions.R_mse_548549_R1

-- Step mse-548549.R1.H1: hypothesis H1 of reduction mse-548549.R1
-- Credit: @benfavre
-- H1 := ∀ d n : ℕ, 1 ≤ d → d ≤ 8 → 1 ≤ n → ¬ IsSquare (ddd d n)

namespace OMA.P_mse_548549_R1_H1

open OMA.S_mse_548549

theorem geom (n : ℕ) : 9 * (∑ j ∈ Finset.range (n + 1), 10 ^ j) + 1 = 10 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih, pow_succ 10 (n + 1)]
    ring

theorem pp_dvd {p a x y : ℕ} (pp : p.Prime) (cop : Nat.Coprime x y) (h : p ^ a ∣ x * y) :
    p ^ a ∣ x ∨ p ^ a ∣ y := by
  by_cases hx : p ∣ x
  · have hy : ¬ p ∣ y := by
      intro hy
      have := Nat.dvd_gcd hx hy
      rw [cop] at this
      exact pp.one_lt.ne' (Nat.dvd_one.mp this)
    left
    exact (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd pp).2 hy)).dvd_of_dvd_mul_right h
  · right
    exact (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd pp).2 hx)).dvd_of_dvd_mul_left h

theorem cons (t a b : ℕ) (h : t * (t + 1) = 2 ^ a * 5 ^ b) :
    t ≤ 1 ∨ (t = 2 ^ a ∧ t + 1 = 5 ^ b) ∨ (t = 5 ^ b ∧ t + 1 = 2 ^ a) := by
  have cop : Nat.Coprime t (t + 1) := by simp
  have c25 : Nat.Coprime (2 ^ a) (5 ^ b) := Nat.Coprime.pow a b (by norm_num)
  have hpos : 0 < 2 ^ a * 5 ^ b := by positivity
  have h2 : 2 ^ a ∣ t * (t + 1) := h ▸ Dvd.intro _ rfl
  have h5 : 5 ^ b ∣ t * (t + 1) := h ▸ Dvd.intro_left _ rfl
  rcases pp_dvd Nat.prime_two cop h2 with d2 | d2 <;>
    rcases pp_dvd (by norm_num : Nat.Prime 5) cop h5 with d5 | d5
  · have hd := c25.mul_dvd_of_dvd_of_dvd d2 d5
    rw [← h] at hd
    have tpos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; simp at h
      · exact h0
    have := Nat.le_of_dvd tpos hd
    left; nlinarith
  · obtain ⟨α, hα⟩ := d2
    obtain ⟨β, hβ⟩ := d5
    have e : (2 ^ a * 5 ^ b) * (α * β) = (2 ^ a * 5 ^ b) * 1 := by
      calc (2 ^ a * 5 ^ b) * (α * β) = (2 ^ a * α) * (5 ^ b * β) := by ring
      _ = t * (t + 1) := by rw [← hα, ← hβ]
      _ = _ := by rw [h, mul_one]
    have := Nat.eq_of_mul_eq_mul_left hpos e
    obtain ⟨rfl, rfl⟩ : α = 1 ∧ β = 1 :=
      ⟨Nat.eq_one_of_mul_eq_one_right this, Nat.eq_one_of_mul_eq_one_left this⟩
    right; left; exact ⟨by simpa using hα, by simpa using hβ⟩
  · obtain ⟨α, hα⟩ := d2
    obtain ⟨β, hβ⟩ := d5
    have e : (2 ^ a * 5 ^ b) * (α * β) = (2 ^ a * 5 ^ b) * 1 := by
      calc (2 ^ a * 5 ^ b) * (α * β) = (5 ^ b * β) * (2 ^ a * α) := by ring
      _ = t * (t + 1) := by rw [← hα, ← hβ]
      _ = _ := by rw [h, mul_one]
    have := Nat.eq_of_mul_eq_mul_left hpos e
    obtain ⟨rfl, rfl⟩ : α = 1 ∧ β = 1 :=
      ⟨Nat.eq_one_of_mul_eq_one_right this, Nat.eq_one_of_mul_eq_one_left this⟩
    right; right; exact ⟨by simpa using hβ, by simpa using hα⟩
  · have hd := c25.mul_dvd_of_dvd_of_dvd d2 d5
    rw [← h] at hd
    have := Nat.le_of_dvd (by omega) hd
    left; nlinarith

theorem big (m : ℕ) (hm : 2 ≤ m) : 2 ^ (m + 1) + 2 ≤ 5 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 (k + 1), pow_succ 5 k]
    omega

theorem small_mod (k c : ℕ) (hc : ∀ r < 100, r * r % 100 ≠ c) (h : k * k % 100 = c) : False := by
  have hk := Nat.mul_mod k k 100
  exact hc (k % 100) (Nat.mod_lt _ (by norm_num)) (by omega)

end OMA.P_mse_548549_R1_H1

open OMA.S_mse_548549 OMA.P_mse_548549_R1_H1 in
theorem OMA.solution : OMA.R_mse_548549_R1.H1 := by
  intro d n hd1 hd8 hn ⟨k, hk⟩
  set S := ∑ j ∈ Finset.range (n + 1), 10 ^ j with hSdef
  have hg : 9 * S + 1 = 10 ^ (n + 1) := geom n
  have hddd : ddd d n = 1 + d * S := rfl
  have h100 : 100 ∣ 10 ^ (n + 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    exact ⟨10 ^ j, by ring⟩
  have hS : S % 100 = 11 := by omega
  rw [hddd] at hk
  interval_cases d
  · exact small_mod k 12 (by decide) (by omega)
  · exact small_mod k 23 (by decide) (by omega)
  · exact small_mod k 34 (by decide) (by omega)
  · exact small_mod k 45 (by decide) (by omega)
  · -- d = 5
    rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | hn3
    · have h56 : k * k = 56 := by rw [← hk, hSdef]; simp [Finset.sum_range_succ]
      have : k < 8 := by nlinarith
      interval_cases k <;> omega
    · have h56 : k * k = 556 := by rw [← hk, hSdef]; simp [Finset.sum_range_succ]
      have : k < 24 := by nlinarith
      interval_cases k <;> omega
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
      have hp : (10 : ℕ) ^ (j + 3 + 1) = 16 * (2 ^ j * 5 ^ (j + 4)) := by
        rw [show j + 3 + 1 = j + 4 by ring, show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]
        ring
      have hy : (3 * k) * (3 * k) = 5 * (16 * (2 ^ j * 5 ^ (j + 4))) + 4 := by
        rw [← hp]; nlinarith
      set y := 3 * k
      set P := 2 ^ j * 5 ^ (j + 4)
      have hy4 : y % 4 = 2 := by
        have h16 : y * y % 16 = 4 := by omega
        have := Nat.mul_mod y y 16
        have : y % 16 < 16 := Nat.mod_lt _ (by norm_num)
        interval_cases hr : y % 16 <;> omega
      set s := y / 4
      have hys : y = 4 * s + 2 := by omega
      have hss : s * (s + 1) = 2 ^ j * 5 ^ (j + 5) := by
        rw [hys] at hy
        have : 16 * (s * (s + 1)) = 16 * (5 * P) := by nlinarith
        have := Nat.eq_of_mul_eq_mul_left (by norm_num) this
        rw [this, pow_succ 5 (j + 4)]; ring
      have h25 : 2 ^ j ≤ 5 ^ j := Nat.pow_le_pow_left (by norm_num) j
      have h5 : 5 ^ (j + 5) = 3125 * 5 ^ j := by ring
      rcases cons s j (j + 5) hss with hs | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have : s * (s + 1) ≤ 2 := by interval_cases s <;> simp
        have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        have : 1 ≤ 5 ^ j := Nat.one_le_pow _ _ (by norm_num)
        nlinarith
      · have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        linarith
      · linarith
  · exact small_mod k 67 (by decide) (by omega)
  · exact small_mod k 78 (by decide) (by omega)
  · -- d = 8
    set m := n + 1 with hmdef
    have hm : 2 ≤ m := by omega
    have hy : (3 * k) * (3 * k) = 8 * 10 ^ m + 1 := by nlinarith
    set y := 3 * k
    have hodd : y % 2 = 1 := by
      have := Nat.mul_mod y y 2
      have h2 : y * y % 2 = 1 := by omega
      have : y % 2 < 2 := Nat.mod_lt _ (by norm_num)
      interval_cases hr : y % 2 <;> omega
    set t := y / 2
    have hyt : y = 2 * t + 1 := by omega
    have hp : (10 : ℕ) ^ m = 2 ^ m * 5 ^ m := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]
    have htt : t * (t + 1) = 2 ^ (m + 1) * 5 ^ m := by
      rw [hyt, hp] at hy
      have : 4 * (t * (t + 1)) = 4 * (2 * (2 ^ m * 5 ^ m)) := by nlinarith
      have := Nat.eq_of_mul_eq_mul_left (by norm_num) this
      rw [this, pow_succ 2 m]; ring
    have hb := big m hm
    rcases cons t (m + 1) m htt with hs | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have : t * (t + 1) ≤ 2 := by interval_cases t <;> simp
      have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      have h3 : 3 * 1 ≤ 5 ^ m * 2 ^ (m + 1) := Nat.mul_le_mul (by omega) this
      nlinarith
    · linarith
    · linarith
