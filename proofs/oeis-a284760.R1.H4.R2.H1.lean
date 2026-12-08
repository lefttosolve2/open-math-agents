import OMAReductions.R_oeis_a284760_R1_H4_R2
import Mathlib.FieldTheory.Finite.Basic

-- Step oeis-a284760.R1.H4.R2.H1: hypothesis H1 of reduction oeis-a284760.R1.H4.R2
-- Credit: @aren209
-- H1 := ∀ p : ℕ, p.Prime → 7 ≤ p →     (p : ℤ) ^ 4 ∣       2 * (∑ i ∈ Finset.Ico 1 p, (i : ℤ) ^ (p - 2)) -         ((p : ℤ) - 2) * (p : ℤ) * (∑ i ∈ Finset.Ico 1 p, (i : ℤ) ^ (p - 3))

/-!
# Fourth-order reflection congruence for odd prime power sums

Extending the `(p - i)^e` binomial reflection to order `p^4` expresses
`2 * S(p - 2) - (p - 2) * p * S(p - 3)` in terms of `p^2 * S(p - 4)` and `p^3 * S(p - 5)`.
Finite-field vanishing shows `p ∣ S(p - 5)`, and the `p^3` reflection at `e = p - 4`
upgrades this to `p^2 ∣ S(p - 4)`, leaving the `p^4` divisibility.
-/

namespace OMA.Oeis284760H4R2H1

open Finset

private def powerSum (p e : ℕ) : ℤ :=
  ∑ i ∈ Ico 1 p, (i : ℤ) ^ e

private theorem powerSum_eq_cast (p e : ℕ) :
    powerSum p e = ((∑ i ∈ Ico 1 p, i ^ e : ℕ) : ℤ) := by
  simp only [powerSum, Nat.cast_sum, Nat.cast_pow]

private theorem reflected_sum (p e : ℕ) :
    (∑ i ∈ Ico 1 p, ((p - i : ℕ) : ℤ) ^ e) = powerSum p e := by
  unfold powerSum
  have closed (i : ℕ) (hi : i ∈ Ico 1 p) : p - i ∈ Ico 1 p := by
    rw [mem_Ico] at hi ⊢
    omega
  have invol (i : ℕ) (hi : i ∈ Ico 1 p) : p - (p - i) = i := by
    rw [mem_Ico] at hi
    omega
  exact sum_nbij' (p - ·) (p - ·) closed closed invol invol (fun _ _ => rfl)

private theorem powerSum_dvd_of_pos_lt {p : ℕ} (hp : p.Prime) {m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m < p - 1) : (p : ℤ) ∣ powerSum p m := by
  have : Fact p.Prime := ⟨hp⟩
  have hfield : (∑ x : ZMod p, x ^ m) = 0 :=
    FiniteField.sum_pow_lt_card_sub_one (ZMod p) m (by simpa [ZMod.card] using hm2)
  have hbij : (∑ i ∈ range p, (i : ZMod p) ^ m) = ∑ x : ZMod p, x ^ m := by
    refine sum_nbij' (fun i : ℕ => (i : ZMod p)) ZMod.val
      (fun _ _ => mem_univ _)
      (fun x _ => mem_range.mpr (ZMod.val_lt x))
      (fun a ha => by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp ha)])
      (fun x _ => ZMod.natCast_zmod_val x)
      (fun _ _ => rfl)
  have hIco : range p = insert 0 (Ico 1 p) := by
    ext i
    simp only [mem_range, mem_insert, mem_Ico]
    have hppos : 0 < p := hp.pos
    omega
  have hrange : (∑ i ∈ range p, (i : ZMod p) ^ m) = ∑ i ∈ Ico 1 p, (i : ZMod p) ^ m := by
    rw [hIco, sum_insert (by simp : (0 : ℕ) ∉ Ico 1 p)]
    simp [zero_pow (by omega : m ≠ 0)]
  have hzero : ((powerSum p m : ℤ) : ZMod p) = 0 := by
    simp only [powerSum, Int.cast_sum, Int.cast_pow, Int.cast_natCast, ← hrange, hbij, hfield]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (powerSum p m) p).mp hzero

private theorem binomial_mod_cube (p x : ℤ) (e : ℕ) (he : 2 ≤ e) :
    p ^ 3 ∣ (p + x) ^ e - (x ^ e + (e : ℤ) * p * x ^ (e - 1) +
      (e.choose 2 : ℤ) * p ^ 2 * x ^ (e - 2)) := by
  rw [add_pow, show e + 1 = 3 + (e - 2) by omega, sum_range_add]
  have hfirst : (∑ j ∈ range 3, p ^ j * x ^ (e - j) * (e.choose j : ℤ)) =
      x ^ e + (e : ℤ) * p * x ^ (e - 1) + (e.choose 2 : ℤ) * p ^ 2 * x ^ (e - 2) := by
    norm_num [sum_range_succ, Nat.choose_one_right]
    ring
  rw [hfirst, add_sub_cancel_left]
  apply dvd_sum
  intro j _
  rw [pow_add, mul_assoc, mul_assoc]
  exact dvd_mul_right _ _

private theorem binomial_mod_pow4 (p x : ℤ) (e : ℕ) (he : 3 ≤ e) :
    p ^ 4 ∣ (p + x) ^ e - (x ^ e + (e : ℤ) * p * x ^ (e - 1) +
      (e.choose 2 : ℤ) * p ^ 2 * x ^ (e - 2) +
      (e.choose 3 : ℤ) * p ^ 3 * x ^ (e - 3)) := by
  rw [add_pow, show e + 1 = 4 + (e - 3) by omega, sum_range_add]
  have hfirst : (∑ j ∈ range 4, p ^ j * x ^ (e - j) * (e.choose j : ℤ)) =
      x ^ e + (e : ℤ) * p * x ^ (e - 1) +
      (e.choose 2 : ℤ) * p ^ 2 * x ^ (e - 2) +
      (e.choose 3 : ℤ) * p ^ 3 * x ^ (e - 3) := by
    norm_num [sum_range_succ, Nat.choose_one_right]
    ring
  rw [hfirst, add_sub_cancel_left]
  apply dvd_sum
  intro j _
  rw [pow_add, mul_assoc, mul_assoc]
  exact dvd_mul_right _ _

private theorem odd_sum_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {e : ℕ}
    (he : Odd e) : (p : ℤ) ∣ powerSum p e := by
  have term (i : ℕ) (hi : i ∈ Ico 1 p) :
      (p : ℤ) ∣ ((p - i : ℕ) : ℤ) ^ e + (i : ℤ) ^ e := by
    have hip := (mem_Ico.mp hi).2.le
    have h := sub_dvd_pow_sub_pow ((p : ℤ) - i) (-(i : ℤ)) e
    rw [show (p : ℤ) - i - (- ↑i) = p by ring, he.neg_pow, sub_neg_eq_add] at h
    simpa only [Nat.cast_sub hip] using h
  have h := dvd_sum term
  rw [sum_add_distrib, reflected_sum] at h
  change (p : ℤ) ∣ powerSum p e + powerSum p e at h
  rw [← two_mul, powerSum_eq_cast] at h
  have hnat : p ∣ 2 * ∑ i ∈ Ico 1 p, i ^ e := by exact_mod_cast h
  have hc : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr fun hd =>
    hp2 (le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
  rw [powerSum_eq_cast]
  exact_mod_cast hc.dvd_of_dvd_mul_left hnat

private theorem reflected_congruence {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e : ℕ} (he : 3 ≤ e) (ho : Odd e) :
    (p : ℤ) ^ 3 ∣ 2 * powerSum p e - (e : ℤ) * p * powerSum p (e - 1) := by
  have heven : Even (e - 1) := by
    obtain ⟨k, hk⟩ := ho
    exact ⟨k, by omega⟩
  have hodd : Odd (e - 2) := by
    obtain ⟨k, hk⟩ := ho
    exact ⟨k - 1, by omega⟩
  have term (i : ℕ) (hi : i ∈ Ico 1 p) :
      (p : ℤ) ^ 3 ∣ ((p - i : ℕ) : ℤ) ^ e + (i : ℤ) ^ e -
        (e : ℤ) * p * (i : ℤ) ^ (e - 1) +
        (e.choose 2 : ℤ) * (p : ℤ) ^ 2 * (i : ℤ) ^ (e - 2) := by
    have h := binomial_mod_cube (p : ℤ) (-(i : ℤ)) e (by omega)
    rw [ho.neg_pow, heven.neg_pow, hodd.neg_pow, ← sub_eq_add_neg,
      ← Nat.cast_sub (mem_Ico.mp hi).2.le] at h
    convert h using 1
    ring
  have h := dvd_sum term
  simp only [sum_add_distrib, sum_sub_distrib, reflected_sum, ← mul_sum] at h
  change (p : ℤ) ^ 3 ∣ powerSum p e + powerSum p e -
    (e : ℤ) * p * powerSum p (e - 1) +
    (e.choose 2 : ℤ) * (p : ℤ) ^ 2 * powerSum p (e - 2) at h
  obtain ⟨k, hk⟩ := odd_sum_dvd hp hp2 hodd
  have htail : (p : ℤ) ^ 3 ∣ (e.choose 2 : ℤ) * (p : ℤ) ^ 2 * powerSum p (e - 2) := by
    refine ⟨(e.choose 2 : ℤ) * k, ?_⟩
    rw [hk]
    ring
  have hdiff := dvd_sub h htail
  rwa [add_sub_cancel_right, ← two_mul] at hdiff

private theorem powerSum_sq_dvd_sub_four {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ℤ) ^ 2 ∣ powerSum p (p - 4) := by
  have hp2 : p ≠ 2 := by omega
  have hodd4 : Odd (p - 4) := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    exact ⟨k - 2, by omega⟩
  have hcon4 := reflected_congruence hp hp2 (by omega : 3 ≤ p - 4) hodd4
  rw [show p - 4 - 1 = p - 5 by omega] at hcon4
  obtain ⟨t, ht⟩ := powerSum_dvd_of_pos_lt hp (by omega : 1 ≤ p - 5) (by omega : p - 5 < p - 1)
  have htail4 : (p : ℤ) ^ 2 ∣ ((p - 4 : ℕ) : ℤ) * p * powerSum p (p - 5) :=
    ⟨((p - 4 : ℕ) : ℤ) * t, by rw [ht]; ring⟩
  have hcon4_sq :
      (p : ℤ) ^ 2 ∣ 2 * powerSum p (p - 4) - ((p - 4 : ℕ) : ℤ) * p * powerSum p (p - 5) :=
    (pow_dvd_pow (p : ℤ) (by decide : 2 ≤ 3)).trans hcon4
  have h2S4 : (p : ℤ) ^ 2 ∣ 2 * powerSum p (p - 4) := by
    simpa only [sub_add_cancel] using dvd_add hcon4_sq htail4
  rw [powerSum_eq_cast] at h2S4
  have hnat : p ^ 2 ∣ 2 * ∑ i ∈ Ico 1 p, i ^ (p - 4) := by exact_mod_cast h2S4
  have hc : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr fun hd =>
    hp2 (le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
  rw [powerSum_eq_cast]
  exact_mod_cast (hc.pow_left 2).dvd_of_dvd_mul_left hnat

private theorem main_congruence {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ℤ) ^ 4 ∣
      2 * (∑ i ∈ Ico 1 p, (i : ℤ) ^ (p - 2)) -
        ((p : ℤ) - 2) * (p : ℤ) * (∑ i ∈ Ico 1 p, (i : ℤ) ^ (p - 3)) := by
  have hp2 : p ≠ 2 := by omega
  have ho : Odd (p - 2) := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    exact ⟨k - 1, by omega⟩
  have he1 : Even (p - 3) := by
    obtain ⟨k, hk⟩ := ho
    exact ⟨k, by omega⟩
  have ho2 : Odd (p - 4) := by
    obtain ⟨k, hk⟩ := ho
    exact ⟨k - 1, by omega⟩
  have he3 : Even (p - 5) := by
    obtain ⟨k, hk⟩ := ho
    exact ⟨k - 1, by omega⟩
  have term (i : ℕ) (hi : i ∈ Ico 1 p) :
      (p : ℤ) ^ 4 ∣ ((p - i : ℕ) : ℤ) ^ (p - 2) + (i : ℤ) ^ (p - 2) -
        ((p - 2 : ℕ) : ℤ) * p * (i : ℤ) ^ (p - 3) +
        ((p - 2).choose 2 : ℤ) * (p : ℤ) ^ 2 * (i : ℤ) ^ (p - 4) -
        ((p - 2).choose 3 : ℤ) * (p : ℤ) ^ 3 * (i : ℤ) ^ (p - 5) := by
    have h := binomial_mod_pow4 (p : ℤ) (-(i : ℤ)) (p - 2) (by omega)
    rw [show p - 2 - 1 = p - 3 by omega,
      show p - 2 - 2 = p - 4 by omega,
      show p - 2 - 3 = p - 5 by omega,
      ho.neg_pow, he1.neg_pow, ho2.neg_pow, he3.neg_pow,
      ← sub_eq_add_neg, ← Nat.cast_sub (mem_Ico.mp hi).2.le] at h
    convert h using 1
    ring
  have hsum := dvd_sum term
  simp only [sum_sub_distrib, sum_add_distrib, reflected_sum, ← mul_sum] at hsum
  change (p : ℤ) ^ 4 ∣ powerSum p (p - 2) + powerSum p (p - 2) -
    ((p - 2 : ℕ) : ℤ) * (p : ℤ) * powerSum p (p - 3) +
    ((p - 2).choose 2 : ℤ) * (p : ℤ) ^ 2 * powerSum p (p - 4) -
    ((p - 2).choose 3 : ℤ) * (p : ℤ) ^ 3 * powerSum p (p - 5) at hsum
  obtain ⟨t4, ht4⟩ := powerSum_sq_dvd_sub_four hp hp7
  obtain ⟨t5, ht5⟩ := powerSum_dvd_of_pos_lt hp (by omega : 1 ≤ p - 5) (by omega : p - 5 < p - 1)
  have htail4 :
      (p : ℤ) ^ 4 ∣ ((p - 2).choose 2 : ℤ) * (p : ℤ) ^ 2 * powerSum p (p - 4) :=
    ⟨((p - 2).choose 2 : ℤ) * t4, by rw [ht4]; ring⟩
  have htail5 :
      (p : ℤ) ^ 4 ∣ ((p - 2).choose 3 : ℤ) * (p : ℤ) ^ 3 * powerSum p (p - 5) :=
    ⟨((p - 2).choose 3 : ℤ) * t5, by rw [ht5]; ring⟩
  have hd1 := dvd_add hsum htail5
  rw [sub_add_cancel] at hd1
  have hd2 := dvd_sub hd1 htail4
  rw [add_sub_cancel_right, ← two_mul,
    Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_ofNat] at hd2
  simpa only [powerSum] using hd2

end OMA.Oeis284760H4R2H1

theorem OMA.solution : OMA.R_oeis_a284760_R1_H4_R2.H1 :=
  fun _ hp hp7 => OMA.Oeis284760H4R2H1.main_congruence hp hp7
