import OMAReductions.R_CramerConjecture_cramer_conjecture_R2_H2_R1_H2_R1

/- Use prime divisors of exponents, not prime bases, as labels.
Two distinct powers with the same label cannot occupy this interval. -/

namespace OMA.PowerPacking
open Finset

lemma label {n : ℕ} (hp : IsPrimePow n) (hn : ¬ n.Prime) :
    ∃ r : ℕ, r.Prime ∧ ∃ x : ℕ, 2 ≤ x ∧ x^r = n := by
  obtain ⟨p, e, hpr, he, rfl⟩ := (isPrimePow_nat_iff n).mp hp
  have hne : e ≠ 1 := by rintro rfl; exact hn (by simpa using hpr)
  obtain ⟨r, hr, d, rfl⟩ := Nat.exists_prime_and_dvd hne
  have hd : 1 ≤ d := Nat.pos_of_ne_zero fun h => by simp [h] at he
  refine ⟨r, hr, p^d, ?_, ?_⟩
  · exact hpr.two_le.trans (show p ≤ p^d by
      simpa using Nat.pow_le_pow_right hpr.pos hd)
  · rw [← pow_mul, mul_comm d r]

lemma separated {x y r h : ℕ} (hr : 2 ≤ r) (hx : 2 ≤ x)
    (hl : h^2 < x^r) (hxy : x < y) : x^r + h < y^r := by
  have hs : h < x^(r-1) := by
    by_contra! hbad
    have ht := Nat.pow_le_pow_left hbad 2
    rw [← pow_mul] at ht
    exact hl.not_ge ((Nat.pow_le_pow_right (by omega : 0 < x)
      (by omega : r ≤ (r-1)*2)).trans ht)
  calc
    x^r + h < x^r + x^(r-1) := Nat.add_lt_add_left hs _
    _ = x^(r-1)*(x+1) := by rw [mul_add, mul_one, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    _ ≤ y^(r-1)*y := Nat.mul_le_mul (Nat.pow_le_pow_left hxy.le _) hxy
    _ = y^r := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]

end OMA.PowerPacking

open Finset OMA.PowerPacking

theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_R2_H2_R1_H2_R1.H1 := by
  intro a h ha
  let S := (Ioc a (a+h)).filter fun n => IsPrimePow n ∧ ¬ n.Prime
  have get : ∀ n ∈ S, ∃ r : ℕ, r.Prime ∧ ∃ x : ℕ, 2 ≤ x ∧ x^r = n := by
    intro n hn
    exact label (mem_filter.mp hn).2.1 (mem_filter.mp hn).2.2
  choose! f hf using get
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply card_le_card_of_injOn f
  · intro n hn
    obtain ⟨hr, x, hx, he⟩ := hf n hn
    obtain ⟨hl, hu⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    apply Nat.mem_primesLE.mpr
    refine ⟨(Nat.le_log_iff_pow_le (by decide) (by omega : a+h ≠ 0)).mpr ?_, hr⟩
    exact (Nat.pow_le_pow_left hx _).trans (he.le.trans hu)
  · intro n hn m hm heq
    obtain ⟨hr, x, hx, ex⟩ := hf n hn
    obtain ⟨_, y, hy, ey⟩ := hf m hm
    rw [← heq] at ey
    obtain ⟨hnl, hnu⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    obtain ⟨hml, hmu⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    rcases lt_trichotomy x y with lt | rfl | gt
    · have := separated hr.two_le hx (by omega : h^2 < x^(f n)) lt
      omega
    · omega
    · have := separated hr.two_le hy (by omega : h^2 < y^(f n)) gt
      omega
