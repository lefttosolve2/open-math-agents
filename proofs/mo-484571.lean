import OMAStatements.S_mo_484571

namespace OMA.Sol484571

theorem keyall : (List.range 25).all (fun n => n ^ 2 * n ^ 420 % 4900 == n ^ 2 % 4900) = true := by
  decide +kernel

theorem key (n : ℕ) (hn : n < 25) : n ^ 2 * n ^ 420 % 4900 = n ^ 2 % 4900 :=
  beq_iff_eq.mp (List.all_eq_true.mp keyall n (List.mem_range.mpr hn))

theorem per (n e : ℕ) (hn : n < 25) (he : 2 ≤ e) : n ^ (e + 420) % 4900 = n ^ e % 4900 := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 := ⟨e - 2, by omega⟩
  have h : n ^ (d + 2 + 420) = n ^ d * (n ^ 2 * n ^ 420) := by
    rw [pow_add, pow_add, mul_assoc]
  rw [h, pow_add, Nat.mul_mod, key n hn, ← Nat.mul_mod]

theorem shift (e q : ℕ) (he : 2 ≤ e) :
    (∑ n ∈ Finset.Icc 1 24, n ^ (e + 420 * q)) % 4900 = (∑ n ∈ Finset.Icc 1 24, n ^ e) % 4900 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hterm : ∀ n ∈ Finset.Icc 1 24, n ^ (e + 420 * (q + 1)) % 4900 = n ^ (e + 420 * q) % 4900 := by
      intro n hn
      have hn' : n < 25 := by have := (Finset.mem_Icc.mp hn).2; omega
      rw [show e + 420 * (q + 1) = (e + 420 * q) + 420 by omega]
      exact per n _ hn' (by omega)
    rw [← ih, Finset.sum_nat_mod, Finset.sum_nat_mod (Finset.Icc 1 24) 4900 (fun n => n ^ (e + 420 * q)),
      Finset.sum_congr rfl hterm]

theorem checkall : (List.range 210).all (fun k => !(Nat.gcd k 210 == 1 || k == 5 || k == 7) ||
    ((∑ n ∈ Finset.Icc 1 24, n ^ (2 * k)) % 4900 == 0)) = true := by
  decide +kernel

theorem check (k : ℕ) (hk : k < 210) (h : Nat.gcd k 210 = 1 ∨ k = 5 ∨ k = 7) :
    (∑ n ∈ Finset.Icc 1 24, n ^ (2 * k)) % 4900 = 0 := by
  have := List.all_eq_true.mp checkall k (List.mem_range.mpr hk)
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at this
  rcases this with h' | h'
  · exfalso
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h'
    rcases h with h | h | h
    · exact h'.1.1 h
    · exact h'.1.2 h
    · exact h'.2 h
  · exact h'

end OMA.Sol484571

open OMA.Sol484571 in
theorem OMA.solution : type_of% @OMA.S_mo_484571.main := by
  refine ⟨by decide +kernel, fun p hp hp3 => ?_⟩
  apply Nat.dvd_of_mod_eq_zero
  rw [show (70 : ℕ) ^ 2 = 4900 from rfl]
  have hk : p % 210 < 210 := Nat.mod_lt _ (by decide)
  have hallowed : Nat.gcd (p % 210) 210 = 1 ∨ p % 210 = 5 ∨ p % 210 = 7 := by
    by_cases h5 : p = 5
    · subst h5; right; left; rfl
    by_cases h7 : p = 7
    · subst h7; right; right; rfl
    left
    have hnd : ¬ p ∣ 210 := by
      intro hd
      have h210 : (210 : ℕ) = 2 * (3 * (5 * 7)) := by decide
      rw [h210] at hd
      rcases (Nat.Prime.dvd_mul hp).mp hd with h | hd
      · have := Nat.le_of_dvd (by decide) h; omega
      rcases (Nat.Prime.dvd_mul hp).mp hd with h | hd
      · have := Nat.le_of_dvd (by decide) h; omega
      rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
      · have := Nat.le_of_dvd (by decide) h
        have := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h; omega
      · have := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h; omega
    have hc : Nat.Coprime p 210 := (Nat.Prime.coprime_iff_not_dvd hp).mpr hnd
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact hc
  have hpos : 1 ≤ p % 210 := by
    rcases hallowed with h | h | h
    · by_contra h0
      have : p % 210 = 0 := by omega
      rw [this] at h; exact absurd h (by decide)
    · omega
    · omega
  have h2p : 2 * p = 2 * (p % 210) + 420 * (p / 210) := by
    have := Nat.mod_add_div p 210; omega
  rw [h2p, shift _ _ (by omega)]
  exact check _ hk hallowed
