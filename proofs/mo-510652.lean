import OMAStatements.S_mo_510652
import Mathlib

open OMA.S_mo_510652

namespace OMA.P_mo_510652

open Complex

/-- A composite number at least `5` divides `(n - 1)!`. -/
theorem comp_dvd (n : ℕ) (hn : 5 ≤ n) (hp : ¬ n.Prime) : n ∣ (n - 1).factorial := by
  obtain ⟨a, ha⟩ : ∃ a, a = n.minFac := ⟨_, rfl⟩
  have ha1 : a ∣ n := ha ▸ Nat.minFac_dvd n
  have ha2 : a < n := by
    rw [ha]; exact (Nat.not_prime_iff_minFac_lt (by omega)).mp hp
  have ha3 : 2 ≤ a := by
    rw [ha]; exact (Nat.minFac_prime (by omega)).two_le
  obtain ⟨b, rfl⟩ := ha1
  have hab : a ≤ b := by
    have hb0 : b ≠ 0 := by rintro rfl; simp at hn
    have hb1' : b ≠ 1 := by rintro rfl; simp at ha2
    have hb1 : 1 < b := by omega
    rw [ha]
    refine Nat.minFac_le_of_dvd hb1 ?_
    exact dvd_mul_left b a
  rcases lt_or_eq_of_le hab with h | rfl
  · -- a < b: both appear in (b)! which divides (a*b - 1)!
    have h1 : a * b ∣ b.factorial := by
      rw [show b = (b - 1) + 1 by omega, Nat.factorial_succ, show b - 1 + 1 = b by omega]
      rw [mul_comm a b]
      exact Nat.mul_dvd_mul_left b (Nat.dvd_factorial (by omega) (by omega))
    have : 2 * b ≤ a * b := Nat.mul_le_mul_right b ha3
    exact h1.trans (Nat.factorial_dvd_factorial (by omega))
  · -- a = b: a * a divides (2a)!, and 2a ≤ a*a - 1
    have ha3' : 3 ≤ a := by nlinarith
    have h1 : a * (2 * a) ∣ (2 * a).factorial := by
      rw [show 2 * a = (2 * a - 1) + 1 by omega, Nat.factorial_succ, show 2 * a - 1 + 1 = 2 * a by omega]
      rw [mul_comm a (2 * a)]
      exact Nat.mul_dvd_mul_left (2 * a) (Nat.dvd_factorial (by omega) (by omega))
    have h2 : a * a ∣ a * (2 * a) := ⟨2, by ring⟩
    have : 3 * a ≤ a * a := Nat.mul_le_mul_right a ha3'
    exact (h2.trans h1).trans (Nat.factorial_dvd_factorial (by omega))

theorem denom_ne (k : ℕ) (hk : 2 ≤ k) : Complex.exp (-2 * Real.pi * Complex.I / k) - 1 ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨m, hm⟩ := h
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : (-1 : ℂ) = (k : ℂ) * m := by
    have h2 : (-2 * Real.pi * Complex.I : ℂ) = (m * (2 * Real.pi * Complex.I)) * k := by
      rw [← hm]; field_simp
    have h3 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [hpi, Complex.I_ne_zero]
    apply mul_right_cancel₀ h3
    linear_combination h2
  have h3 : (-1 : ℤ) = k * m := by exact_mod_cast h1
  have : (k : ℤ) ∣ 1 := ⟨-m, by linarith⟩
  have := Int.le_of_dvd one_pos this
  omega

theorem term_eq (k : ℕ) (hk : 5 ≤ k) :
    (Complex.exp (2 * Real.pi * Complex.I * ((k - 1).factorial : ℂ) / k) - 1) /
      (Complex.exp (-2 * Real.pi * Complex.I / k) - 1) = if k.Prime then 1 else 0 := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  split_ifs with hp
  · -- Wilson
    haveI := Fact.mk hp
    have hw := ZMod.wilsons_lemma (p := k)
    have hd : k ∣ (k - 1).factorial + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [hw]; ring
    obtain ⟨m, hm⟩ := hd
    have hfac : ((k - 1).factorial : ℂ) = k * m - 1 := by
      have : (((k - 1).factorial + 1 : ℕ) : ℂ) = ((k * m : ℕ) : ℂ) := by rw [hm]
      push_cast at this
      linear_combination this
    have he : Complex.exp (2 * Real.pi * Complex.I * ((k - 1).factorial : ℂ) / k) =
        Complex.exp (-2 * Real.pi * Complex.I / k) := by
      rw [hfac, show 2 * Real.pi * Complex.I * ((k : ℂ) * m - 1) / k =
        (m : ℂ) * (2 * Real.pi * Complex.I) + -2 * Real.pi * Complex.I / k by field_simp <;> ring,
        Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
    rw [he, div_self (denom_ne k (by omega))]
  · obtain ⟨m, hm⟩ := comp_dvd k hk hp
    have he : Complex.exp (2 * Real.pi * Complex.I * ((k - 1).factorial : ℂ) / k) = 1 := by
      rw [hm, show 2 * Real.pi * Complex.I * (((k * m : ℕ)) : ℂ) / k =
        (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp <;> ring,
        Complex.exp_nat_mul_two_pi_mul_I]
    rw [he, sub_self, zero_div]

end OMA.P_mo_510652

open OMA.P_mo_510652 in
theorem OMA.solution : type_of% @OMA.S_mo_510652.main := by
  intro n hn
  rw [Finset.sum_congr rfl fun k hk => term_eq k (Finset.mem_Icc.mp hk).1, Finset.sum_boole]
  have hpc : Nat.primeCounting n = ((Finset.range (n + 1)).filter Nat.Prime).card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hsplit : (Finset.range (n + 1)).filter Nat.Prime =
      (Finset.range 5).filter Nat.Prime ∪ (Finset.Icc 5 n).filter Nat.Prime := by
    rw [← Finset.filter_union]
    congr 1
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint ((Finset.range 5).filter Nat.Prime) ((Finset.Icc 5 n).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hx hx'
    omega
  have h5 : ((Finset.range 5).filter Nat.Prime).card = 2 := by decide
  rw [hpc, hsplit, Finset.card_union_of_disjoint hdisj, h5]
  push_cast
  ring
