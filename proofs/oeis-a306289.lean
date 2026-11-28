import OMAStatements.S_oeis_a306289
import Mathlib

namespace OMA.P306289

open OMA.S_oeis_a306289

lemma A007310_succ (x : ℕ) :
    (x % 2 = 1 ∧ A007310 (x + 1) = 3 * x + 2) ∨ (x % 2 = 0 ∧ A007310 (x + 1) = 3 * x + 1) := by
  unfold A007310
  split_ifs <;> omega

lemma A306277_succ (x : ℕ) :
    (x % 2 = 1 ∧ A306277 (x + 1) = 5 * x + 3) ∨ (x % 2 = 0 ∧ A306277 (x + 1) = 5 * x + 1) := by
  unfold A306277
  split_ifs <;> omega

lemma core_dvd (n m q c r : ℕ)
    (hq : (m % 2 = 1 ∧ q = 3 * m + 2) ∨ (m % 2 = 0 ∧ q = 3 * m + 1))
    (hc : (n % 2 = 1 ∧ c = 3 * n + 2) ∨ (n % 2 = 0 ∧ c = 3 * n + 1))
    (hr : (m % 2 = 1 ∧ r = 5 * m + 3) ∨ (m % 2 = 0 ∧ r = 5 * m + 1))
    (h : n ≡ m [MOD 2 * q] ∨ n ≡ r [MOD 2 * q]) : q ∣ c := by
  rcases h with h | h
  · obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp h
    have ht' : (m : ℤ) - (n : ℤ) = 2 * ((q : ℤ) * t) := by
      rw [ht]; push_cast; ring
    apply Int.natCast_dvd_natCast.mp
    refine Dvd.intro (1 - 6 * t) ?_
    have e : (q : ℤ) * (1 - 6 * t) = (q : ℤ) - 6 * ((q : ℤ) * t) := by ring
    rw [e]
    generalize (q : ℤ) * t = u at ht' ⊢
    omega
  · obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp h
    have ht' : (r : ℤ) - (n : ℤ) = 2 * ((q : ℤ) * t) := by
      rw [ht]; push_cast; ring
    apply Int.natCast_dvd_natCast.mp
    refine Dvd.intro (5 - 6 * t) ?_
    have e : (q : ℤ) * (5 - 6 * t) = 5 * (q : ℤ) - 6 * ((q : ℤ) * t) := by ring
    rw [e]
    generalize (q : ℤ) * t = u at ht' ⊢
    omega

lemma core_cong (n k q c r : ℕ)
    (hq : (k % 2 = 1 ∧ q = 3 * k + 2) ∨ (k % 2 = 0 ∧ q = 3 * k + 1))
    (hc : (n % 2 = 1 ∧ c = 3 * n + 2) ∨ (n % 2 = 0 ∧ c = 3 * n + 1))
    (hr : (k % 2 = 1 ∧ r = 5 * k + 3) ∨ (k % 2 = 0 ∧ r = 5 * k + 1))
    (h : q ∣ c) : n ≡ k [MOD 2 * q] ∨ n ≡ r [MOD 2 * q] := by
  obtain ⟨s, hs⟩ := h
  have h1 : s = 6 * (s / 6) + s % 6 := (Nat.div_add_mod s 6).symm
  have h2 : s % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize s / 6 = t at h1
  generalize s % 6 = e at h1 h2
  subst h1
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = q * t := ⟨_, rfl⟩
  have hs' : c = 6 * u + q * e := by rw [hs, hu]; ring
  interval_cases e
  · exfalso; omega
  · left
    have hn : n = k + 2 * q * t := by rw [mul_assoc, ← hu]; omega
    rw [hn]
    exact Nat.add_mul_mod_self_left k (2 * q) t
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · right
    have hn : n = r + 2 * q * t := by rw [mul_assoc, ← hu]; omega
    rw [hn]
    exact Nat.add_mul_mod_self_left r (2 * q) t

lemma exists_index (p c n : ℕ)
    (hc : (n % 2 = 1 ∧ c = 3 * n + 2) ∨ (n % 2 = 0 ∧ c = 3 * n + 1))
    (hp : p.Prime) (hpc : p ∣ c) :
    ∃ k : ℕ, 1 ≤ k ∧ ((k % 2 = 1 ∧ p = 3 * k + 2) ∨ (k % 2 = 0 ∧ p = 3 * k + 1)) := by
  have hc2 : ¬ 2 ∣ c := by omega
  have hc3 : ¬ 3 ∣ c := by omega
  have h2 : ¬ 2 ∣ p := fun h => hc2 (dvd_trans h hpc)
  have h3 : ¬ 3 ∣ p := fun h => hc3 (dvd_trans h hpc)
  have hp2 : 2 ≤ p := hp.two_le
  have h6 : p = 6 * (p / 6) + p % 6 := (Nat.div_add_mod p 6).symm
  have hr : p % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize p / 6 = q at h6
  generalize p % 6 = r at h6 hr
  interval_cases r
  · exfalso; omega
  · exact ⟨2 * q, by omega, Or.inr ⟨by omega, by omega⟩⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact ⟨2 * q + 1, by omega, Or.inl ⟨by omega, by omega⟩⟩

end OMA.P306289

open OMA.S_oeis_a306289 OMA.P306289 in
theorem OMA.solution : type_of% @OMA.S_oeis_a306289.main := by
  intro n m hn hm h hno
  have hq := A007310_succ m
  have hc := A007310_succ n
  have hr := A306277_succ m
  have hA : A091999 (m + 1) = 2 * A007310 (m + 1) := rfl
  rw [hA] at h
  have hdvd : A007310 (m + 1) ∣ A007310 (n + 1) := core_dvd n m _ _ _ hq hc hr h
  show Nat.minFac (A007310 (n + 1)) = A007310 (m + 1)
  have hc1 : A007310 (n + 1) ≠ 1 := by omega
  have hp : (Nat.minFac (A007310 (n + 1))).Prime := Nat.minFac_prime hc1
  have hpc : Nat.minFac (A007310 (n + 1)) ∣ A007310 (n + 1) := Nat.minFac_dvd _
  obtain ⟨k, hk1, hk⟩ := exists_index _ _ n hc hp hpc
  have hle : Nat.minFac (A007310 (n + 1)) ≤ A007310 (m + 1) :=
    Nat.minFac_le_of_dvd (by omega) hdvd
  have hqk := A007310_succ k
  have hkq : A007310 (k + 1) = Nat.minFac (A007310 (n + 1)) := by omega
  by_contra hne
  have hkm : k < m := by omega
  apply hno k hk1 hkm
  have hrk := A306277_succ k
  have hAk : A091999 (k + 1) = 2 * A007310 (k + 1) := rfl
  rw [hAk]
  exact core_cong n k _ _ _ hqk hc hrk (by rw [hkq]; exact hpc)
