import OMAStatements.S_mo_108612
import Mathlib

theorem OMA.pp_bound (p m : ℕ) (hp : p.Prime) :
    (Odd (p ^ (m+1)) → p ^ (m+1) ≤ Nat.totient (p ^ (m+1)) ^ 2) ∧
    p ^ (m+1) ≤ 2 * Nat.totient (p ^ (m+1)) ^ 2 := by
  rw [Nat.totient_prime_pow_succ hp]
  have hm : p ^ m ≤ p ^ (2*m) := Nat.pow_le_pow_right hp.pos (by omega)
  rcases hp.eq_two_or_odd' with h2 | hodd
  · subst h2
    refine ⟨fun h => ?_, ?_⟩
    · exfalso
      obtain ⟨k, hk⟩ := h
      rw [pow_succ] at hk
      omega
    · have e : (2:ℕ) ^ (2*m) = (2^m)^2 := by rw [← pow_mul, mul_comm]
      rw [pow_succ]
      norm_num
      nlinarith
  · have hp3 : 3 ≤ p := by
      rcases hodd with ⟨k, hk⟩
      have := hp.two_le
      omega
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have e : (q+1) ^ (2*m) = ((q+1)^m)^2 := by rw [← pow_mul, mul_comm]
    have key : (q+1) ^ (m+1) ≤ ((q+1)^m * q)^2 := by
      rw [mul_pow, ← e, pow_succ]
      have hq : q + 1 ≤ q^2 := by nlinarith
      exact Nat.mul_le_mul hm hq
    exact ⟨fun _ => key, by omega⟩

theorem OMA.bound : ∀ x : ℕ, (Odd x → x ≤ Nat.totient x ^ 2) ∧ x ≤ 2 * Nat.totient x ^ 2 := by
  intro x
  induction x using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact OMA.pp_bound p m hp
  | zero => simp
  | one => simp
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.totient_mul hab, mul_pow]
    refine ⟨fun h => ?_, ?_⟩
    · rw [Nat.odd_mul] at h
      exact Nat.mul_le_mul (iha.1 h.1) (ihb.1 h.2)
    · rcases Nat.even_or_odd a with hae | hao
      · rcases Nat.even_or_odd b with hbe | hbo
        · exfalso
          have := Nat.dvd_gcd (even_iff_two_dvd.mp hae) (even_iff_two_dvd.mp hbe)
          rw [hab.gcd_eq_one] at this
          omega
        · have := Nat.mul_le_mul iha.2 (ihb.1 hbo)
          calc a * b ≤ 2 * Nat.totient a ^ 2 * Nat.totient b ^ 2 := this
            _ = _ := by ring
      · have := Nat.mul_le_mul (iha.1 hao) ihb.2
        calc a * b ≤ Nat.totient a ^ 2 * (2 * Nat.totient b ^ 2) := this
          _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_108612.main := by
  intro n
  apply (Finset.range (2 * n ^ 2 + 1)).finite_toSet.subset
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  simp only [Finset.coe_range, Set.mem_Iio]
  have := (OMA.bound x).2
  rw [hx] at this
  omega
