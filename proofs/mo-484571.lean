import OMAStatements.S_mo_484571
import Mathlib

/-- Periodicity: `n ^ 422 ≡ n ^ 2 (mod 4900)` for `1 ≤ n ≤ 24`. -/
lemma OMA.aux_period : ∀ n ∈ Finset.Icc 1 24, n ^ 2 * n ^ 420 % 4900 = n ^ 2 % 4900 := by
  decide +kernel

/-- The finitely many residues `r` mod `210` that are odd and prime to `3`. -/
lemma OMA.aux_base : ∀ r < 210, r % 2 = 1 → r % 3 ≠ 0 →
    (∑ n ∈ Finset.Icc 1 24, n ^ (2 * r)) % 4900 = 0 := by
  decide +kernel

lemma OMA.aux_pow (n : ℕ) (hn : n ∈ Finset.Icc 1 24) (r : ℕ) (hr : 1 ≤ r) (q : ℕ) :
    n ^ (2 * r + 420 * q) ≡ n ^ (2 * r) [MOD 4900] := by
  induction q with
  | zero => exact Nat.ModEq.refl _
  | succ q ih =>
    have hper : n ^ 2 * n ^ 420 ≡ n ^ 2 [MOD 4900] := OMA.aux_period n hn
    have h1 : n ^ (2 * r + 420 * (q + 1)) = n ^ (2 * r + 420 * q) * n ^ 420 := by
      rw [← pow_add, Nat.mul_succ, Nat.add_assoc]
    have h2 : n ^ (2 * r - 2) * n ^ 2 = n ^ (2 * r) := by
      rw [← pow_add]
      congr 1
      omega
    have h3 : n ^ (2 * r) * n ^ 420 = n ^ (2 * r - 2) * (n ^ 2 * n ^ 420) := by
      rw [← mul_assoc, h2]
    calc n ^ (2 * r + 420 * (q + 1)) = n ^ (2 * r + 420 * q) * n ^ 420 := h1
      _ ≡ n ^ (2 * r) * n ^ 420 [MOD 4900] := Nat.ModEq.mul_right _ ih
      _ = n ^ (2 * r - 2) * (n ^ 2 * n ^ 420) := h3
      _ ≡ n ^ (2 * r - 2) * n ^ 2 [MOD 4900] := Nat.ModEq.mul_left _ hper
      _ = n ^ (2 * r) := h2

lemma OMA.sum_mod_congr (s : Finset ℕ) (f g : ℕ → ℕ) (m : ℕ)
    (h : ∀ n ∈ s, f n % m = g n % m) :
    (∑ n ∈ s, f n) % m = (∑ n ∈ s, g n) % m := by
  rw [Finset.sum_nat_mod s m f, Finset.sum_nat_mod s m g]
  exact congrArg (· % m) (Finset.sum_congr rfl h)

theorem OMA.solution : type_of% @OMA.S_mo_484571.main := by
  refine ⟨by decide +kernel, ?_⟩
  intro p hp h3
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h3' : p % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  have hr2 : (p % 210) % 2 = 1 := by omega
  have hr3 : (p % 210) % 3 ≠ 0 := by omega
  have hr1 : 1 ≤ p % 210 := by omega
  have hbase := OMA.aux_base (p % 210) (Nat.mod_lt _ (by norm_num)) hr2 hr3
  have hpe : 2 * p = 2 * (p % 210) + 420 * (p / 210) := by omega
  have hsum : (∑ n ∈ Finset.Icc 1 24, n ^ (2 * p)) % 4900 =
      (∑ n ∈ Finset.Icc 1 24, n ^ (2 * (p % 210))) % 4900 := by
    apply OMA.sum_mod_congr
    intro n hn
    rw [hpe]
    exact OMA.aux_pow n hn (p % 210) hr1 (p / 210)
  have h70 : (70 : ℕ) ^ 2 = 4900 := by norm_num
  rw [h70]
  exact Nat.dvd_of_mod_eq_zero (hsum.trans hbase)
