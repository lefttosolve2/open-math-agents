import OMAReductions.R_oeis_a175764_R1
import Mathlib

open OMA.S_oeis_a175764

private theorem div_result (m p : ℕ) (hm : 0 < m) (hp : 1 < p) (hd : p ∣ m)
    (hmin : ∀ q : ℕ, 1 < q → q ∣ m → p ≤ q) : m / nextLargest m = p := by
  obtain ⟨k, hk⟩ := hd
  have hk0 : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    simp [hk, this] at hm
  have hkm : k < m := by
    rw [hk]
    nlinarith
  have hkdiv : k ∣ m := ⟨p, by rw [hk, Nat.mul_comm]⟩
  have he : nextLargest m = k := by
    unfold nextLargest
    apply le_antisymm
    · apply Finset.sup_le
      intro d hd
      have ⟨hdv, hlt⟩ := Nat.mem_properDivisors.mp hd
      obtain ⟨q, hq⟩ := hdv
      have hq1 : 1 < q := by
        by_contra! h
        interval_cases q <;> simp_all
      have hpq := hmin q hq1 ⟨d, by rw [hq, Nat.mul_comm]⟩
      change d ≤ k
      by_contra! h
      have hh : p * d ≤ q * d := Nat.mul_le_mul_right _ hpq
      have hh' : p * k < p * d := Nat.mul_lt_mul_of_pos_left h (by omega)
      nlinarith
    · exact Finset.le_sup (f := id) (Nat.mem_properDivisors.mpr ⟨hkdiv, hkm⟩)
  rw [he, hk, Nat.mul_comm p k, Nat.mul_div_cancel_left _ hk0]

theorem OMA.solution : OMA.R_oeis_a175764_R1.H1 := by
  intro n hn hr
  have hmod (a : ℕ) : (n ^ 2 + 4) % a = ((n % a) ^ 2 + 4) % a := by
    simp [pow_two, Nat.add_mod, Nat.mul_mod]
  have hf : Target (f n) := by
    unfold f Target
    by_cases h : n % 2 = 0
    · left
      apply div_result <;> try omega
      exact Nat.dvd_of_mod_eq_zero (by rw [hmod, h]; decide)
    · right; left
      have hodd : n % 2 = 1 := by omega
      have hn5 : n % 5 = 1 ∨ n % 5 = 4 := by omega
      have hn3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      have h2 : ¬ 2 ∣ n ^ 2 + 4 := by rw [Nat.dvd_iff_mod_eq_zero, hmod, hodd]; decide
      have h3 : ¬ 3 ∣ n ^ 2 + 4 := by
        rw [Nat.dvd_iff_mod_eq_zero, hmod]
        rcases hn3 with hh | hh | hh <;> rw [hh] <;> decide
      have h5 : 5 ∣ n ^ 2 + 4 := by
        rw [Nat.dvd_iff_mod_eq_zero, hmod]
        rcases hn5 with hh | hh <;> rw [hh] <;> decide
      apply div_result _ _ (by omega) (by decide) h5
      intro q hq hdq
      by_contra! hh
      interval_cases q
      · exact h2 hdq
      · exact h3 hdq
      · exact h2 (dvd_trans (by decide : 2 ∣ (4 : ℕ)) hdq)
  refine ⟨?_, ?_⟩
  · simpa using hf
  · intro t ht
    change Target (f^[t] n) at ht
    by_contra! hh
    have : t = 0 := by omega
    subst t
    simp [Target] at ht
    omega
