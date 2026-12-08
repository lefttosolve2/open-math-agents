import OMAReductions.R_oeis_a362729_R1_H3_R1_H3_R1
import Mathlib

namespace OMA.SisterLevels729

open Finset OMA.SisterSeed OMA.SisterRank1 OMA.SisterKappa OMA.SisterH3d OMA.SisterKappaB
open scoped Nat

theorem wzb_term (n k : ℕ) :
    3 * ((n : ℚ) + 1) ^ 3 * (n.choose k : ℚ) ^ 2 * ((n + 1 + k).choose k : ℚ)
      - 2 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 2 * ((n + 1 + k).choose k : ℚ)
      + ((n + 1).choose k : ℚ) ^ 2 * ((n + 1 + k).choose k : ℚ) *
          ((k : ℚ) * ((n : ℚ) + 1) * (3 * ((n : ℚ) + 1) - k))
      + ((n : ℚ) + 1) ^ 3 * (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ)
      - 2 * ((n : ℚ) + 1) ^ 3 * ((n + 1).choose k : ℚ) ^ 2 * ((n + 1 + k).choose k : ℚ)
      = (if k + 1 = 0 then 0 else 2 * ((n : ℚ) - ((k + 1 - 1 : ℕ) : ℚ)) * ((n : ℚ) + 1 - ((k + 1 - 1 : ℕ) : ℚ)) ^ 2 *
          ((n + 1).choose (k + 1 - 1) : ℚ) ^ 2 * ((n + 1 + (k + 1 - 1)).choose (k + 1 - 1) : ℚ))
        - (if k = 0 then 0 else 2 * ((n : ℚ) - ((k - 1 : ℕ) : ℚ)) * ((n : ℚ) + 1 - ((k - 1 : ℕ) : ℚ)) ^ 2 *
          ((n + 1).choose (k - 1) : ℚ) ^ 2 * ((n + 1 + (k - 1)).choose (k - 1) : ℚ)) := by
  rcases k with _ | j
  · simp; ring
  · simp only [Nat.add_sub_cancel, add_eq_zero, one_ne_zero, and_false, if_false]
    rcases (by omega : j + 1 ≤ n ∨ j = n ∨ j = n + 1 ∨ n + 2 ≤ j) with h | h | h | h
    · obtain ⟨t, ht⟩ : ∃ t, n = j + 1 + t := ⟨n - (j + 1), by omega⟩
      rw [cq n (j + 1) t (by omega), cq (n + 1 + (j + 1)) (j + 1) (n + 1) (by omega),
        cq (n + 1) (j + 1) (t + 1) (by omega), cq (n + (j + 1)) (j + 1) n (by omega),
        cq (n + 1) j (t + 2) (by omega), cq (n + 1 + j) j (n + 1) (by omega)]
      rw [f1 (n + 1) n rfl, f1 (j + 1) j rfl, f1 (t + 1) t rfl, f2 (t + 2) t rfl,
        f2 (n + 1 + (j + 1)) (n + j) (by omega), f1 (n + (j + 1)) (n + j) (by omega),
        f1 (n + 1 + j) (n + j) (by omega)]
      have hq : (n : ℚ) = (j : ℚ) + 1 + (t : ℚ) := by rw [ht]; push_cast; ring
      have h1 : (n ! : ℚ) ≠ 0 := by positivity
      have h2 : (t ! : ℚ) ≠ 0 := by positivity
      have h3 : (j ! : ℚ) ≠ 0 := by positivity
      have h4 : ((n + j) ! : ℚ) ≠ 0 := by positivity
      push_cast
      rw [hq]
      field_simp
      ring
    · subst h
      rw [Nat.choose_eq_zero_of_lt (by omega : j < j + 1)]
      push_cast
      ring
    · subst h
      rw [Nat.choose_eq_zero_of_lt (by omega : n < n + 1 + 1), Nat.choose_eq_zero_of_lt (by omega : n + 1 < n + 1 + 1)]
      push_cast
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n + 1 < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n + 1 < j)]
      simp

theorem wzb_int (n : ℕ) :
    3 * ((n : ℤ) + 1) ^ 3 * ∑ k ∈ range (n + 2), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + 1 + k).choose k : ℕ) : ℤ)
      - 2 * ((n : ℤ) + 1) ^ 2 * ∑ k ∈ range (n + 2), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + 1 + k).choose k : ℕ) : ℤ)
      + ∑ k ∈ range (n + 2), (((n + 1).choose k : ℕ) : ℤ) ^ 2 * (((n + 1 + k).choose k : ℕ) : ℤ) *
          ((k : ℤ) * ((n : ℤ) + 1) * (3 * ((n : ℤ) + 1) - k))
      + ((n : ℤ) + 1) ^ 3 * ∑ k ∈ range (n + 2), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)
      - 2 * ((n : ℤ) + 1) ^ 3 * ∑ k ∈ range (n + 2), (((n + 1).choose k : ℕ) : ℤ) ^ 2 * (((n + 1 + k).choose k : ℕ) : ℤ)
      = 0 := by
  have hs : ∑ k ∈ range (n + 2),
      (3 * ((n : ℚ) + 1) ^ 3 * (n.choose k : ℚ) ^ 2 * ((n + 1 + k).choose k : ℚ)
      - 2 * ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 2 * ((n + 1 + k).choose k : ℚ)
      + ((n + 1).choose k : ℚ) ^ 2 * ((n + 1 + k).choose k : ℚ) *
          ((k : ℚ) * ((n : ℚ) + 1) * (3 * ((n : ℚ) + 1) - k))
      + ((n : ℚ) + 1) ^ 3 * (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ)
      - 2 * ((n : ℚ) + 1) ^ 3 * ((n + 1).choose k : ℚ) ^ 2 * ((n + 1 + k).choose k : ℚ)) = 0 := by
    rw [sum_congr rfl (fun k _ => wzb_term n k)]
    rw [sum_range_sub (fun k : ℕ => if k = 0 then (0 : ℚ) else 2 * ((n : ℚ) - ((k - 1 : ℕ) : ℚ)) * ((n : ℚ) + 1 - ((k - 1 : ℕ) : ℚ)) ^ 2 *
          ((n + 1).choose (k - 1) : ℚ) ^ 2 * ((n + 1 + (k - 1)).choose (k - 1) : ℚ))]
    simp
  have hq : ((3 * ((n : ℤ) + 1) ^ 3 * ∑ k ∈ range (n + 2), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + 1 + k).choose k : ℕ) : ℤ)
      - 2 * ((n : ℤ) + 1) ^ 2 * ∑ k ∈ range (n + 2), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + 1 + k).choose k : ℕ) : ℤ)
      + ∑ k ∈ range (n + 2), (((n + 1).choose k : ℕ) : ℤ) ^ 2 * (((n + 1 + k).choose k : ℕ) : ℤ) *
          ((k : ℤ) * ((n : ℤ) + 1) * (3 * ((n : ℤ) + 1) - k))
      + ((n : ℤ) + 1) ^ 3 * ∑ k ∈ range (n + 2), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)
      - 2 * ((n : ℤ) + 1) ^ 3 * ∑ k ∈ range (n + 2), (((n + 1).choose k : ℕ) : ℤ) ^ 2 * (((n + 1 + k).choose k : ℕ) : ℤ) : ℤ) : ℚ) = 0 := by
    push_cast
    rw [← hs, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  exact_mod_cast hq

theorem wzb (q n : ℕ) :
    -(Classical.choose XAb_ex) q (n + 1) + (2 * ((n + 1 : ℕ) : ZMod q) ^ 2 - 3 * ((n + 1 : ℕ) : ZMod q) ^ 3) * (Classical.choose ee_ex) q (n + 1)
      = ((n + 1 : ℕ) : ZMod q) ^ 3 * ((((Classical.choose bb_ex) n : ℤ) : ZMod q) - 2 * (((Classical.choose bb_ex) (n + 1) : ℤ) : ZMod q)) := by
  have h := congrArg (fun z : ℤ => (z : ZMod q)) (wzb_int n)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_add, Int.cast_natCast,
    Int.cast_one, Int.cast_sum, Int.cast_zero] at h
  have hee : (Classical.choose ee_ex) q (n + 1) = ∑ k ∈ range (n + 2), ((n.choose k : ℕ) : ZMod q) ^ 2 * (((n + 1 + k).choose k : ℕ) : ZMod q) := by
    simp only [ee_def, kap_def]
    rw [Nat.add_sub_cancel]
    conv_rhs => rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : n < n + 1)]
    push_cast
    simp
  have hXA : (Classical.choose XAb_ex) q (n + 1) = ∑ k ∈ range (n + 2), (((n + 1).choose k : ℕ) : ZMod q) ^ 2 *
      (((n + 1 + k).choose k : ℕ) : ZMod q) * ((k : ZMod q) * ((n : ZMod q) + 1) * (3 * ((n : ZMod q) + 1) - k)) := by
    simp only [XAb_def, ub_def]
    apply sum_congr rfl
    intro k _
    push_cast; ring
  have hbb : (((Classical.choose bb_ex) n : ℤ) : ZMod q) = ∑ k ∈ range (n + 2), ((n.choose k : ℕ) : ZMod q) ^ 2 * (((n + k).choose k : ℕ) : ZMod q) := by
    simp only [bb_def]
    conv_rhs => rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : n < n + 1)]
    push_cast; simp
  have hbb1 : (((Classical.choose bb_ex) (n + 1) : ℤ) : ZMod q) = ∑ k ∈ range (n + 2), (((n + 1).choose k : ℕ) : ZMod q) ^ 2 * (((n + 1 + k).choose k : ℕ) : ZMod q) := by
    simp only [bb_def]
    push_cast; rfl
  rw [hee, hXA, hbb, hbb1]
  push_cast
  linear_combination -h

theorem kappa_closed_b (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ν : ZMod (p ^ 4))
    (hν : (Classical.choose hinvsq_ex) (p ^ 4) p = (p : ZMod (p ^ 4)) * ν) (n : ℕ) :
    2 * ((((Classical.choose bb_ex) (p * (n + 1)) : ℤ) : ZMod (p ^ 4)) - (((Classical.choose bb_ex) (n + 1) : ℤ) : ZMod (p ^ 4))) =
      (p : ZMod (p ^ 4)) ^ 3 * (ν * ((n + 1 : ℕ) : ZMod (p ^ 4)) ^ 3 *
        ((((Classical.choose bb_ex) n : ℤ) : ZMod (p ^ 4)) - 2 * (((Classical.choose bb_ex) (n + 1) : ℤ) : ZMod (p ^ 4)))) := by
  rw [phi_eq_b p hp h5 ν hν (n + 1) (by omega)]
  have hw := wzb (p ^ 4) n
  have hg := glaisher p hp h5 ν hν
  simp only [Phib_def]
  linear_combination ((p : ZMod (p ^ 4)) ^ 3 * ν) * hw -
    (((n + 1 : ℕ) : ZMod (p ^ 4)) ^ 3 * (Classical.choose ee_ex) (p ^ 4) (n + 1)) * hg

end OMA.SisterLevels729

namespace OMA.SisterLevels729

open Finset OMA.SisterSeed OMA.SisterRank1 OMA.SisterKappa OMA.SisterH3d OMA.SisterKappaB

theorem kapA (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (ν : ZMod (p ^ 4))
    (hν : (Classical.choose hinvsq_ex) (p ^ 4) p = (p : ZMod (p ^ 4)) * ν) (n : ℕ) (κ : ℤ)
    (hκ : (Classical.choose aa_ex) (p * (n + 1)) - (Classical.choose aa_ex) (n + 1) = (p : ℤ) ^ 3 * κ) :
    2 * (κ : ZMod p) = -(ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero 3)) (ZMod p) ν) *
      ((n + 1 : ℕ) : ZMod p) ^ 3 * (((Classical.choose bb_ex) (n + 1) : ℤ) : ZMod p) := by
  have := Fact.mk hp
  have hk := kappa_closed p hp (by omega) ν hν n
  have hkb := kappa_closed_b p hp (by omega) ν hν n
  have h1 : 1 ≤ p * (n + 1) := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hp.ne_zero (by omega))
  have t1 := congrArg (Int.cast : ℤ → ZMod (p ^ 4)) (two_a (p * (n + 1)) h1)
  have t2 := congrArg (Int.cast : ℤ → ZMod (p ^ 4)) (two_a (n + 1) (by omega))
  have hc := congrArg (Int.cast : ℤ → ZMod (p ^ 4)) hκ
  push_cast at t1 t2 hc
  have hz := pk_zero p 3 hp (4 * (κ : ZMod (p ^ 4)) + 2 * ν * ((n + 1 : ℕ) : ZMod (p ^ 4)) ^ 3 *
      (((Classical.choose bb_ex) (n + 1) : ℤ) : ZMod (p ^ 4)))
    (by linear_combination -4 * hc + 2 * t1 - 2 * t2 + hkb - hk)
  simp only [map_add, map_mul, map_pow, map_ofNat, map_intCast, map_natCast] at hz
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast nz p 2 hp (by norm_num) (by omega)
  have : (2 : ZMod p) * (2 * (κ : ZMod p) + (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero 3)) (ZMod p) ν) *
      ((n + 1 : ℕ) : ZMod p) ^ 3 * (((Classical.choose bb_ex) (n + 1) : ℤ) : ZMod p)) = 0 := by
    linear_combination hz
  have := (mul_eq_zero.mp this).resolve_left h2
  linear_combination this

theorem Ico_filter (p : ℕ) (hp : p.Prime) : (range p).filter (fun l => ¬ p ∣ l) = Ico 1 p := by
  ext l
  simp only [mem_filter, mem_range, mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Nat.pos_of_ne_zero (fun h => h2 (h ▸ dvd_zero p)), h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, Nat.not_dvd_of_pos_of_lt h1 h2⟩

theorem kz (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (b : ℕ → ℤ) (hbb : ∀ n, b n = (Classical.choose bb_ex) n) (κ : ℕ → ℤ)
    (hκ : ∀ t, 1 ≤ t → t < p → (OMA.S_oeis_a362729.c (p * t - 1) : ℤ) - (OMA.S_oeis_a362729.c (t - 1) : ℤ) = (p : ℤ) ^ 3 * κ t) :
    3 * (p : ZMod (p ^ 2)) * ∑ t ∈ Finset.Ico 1 p, 2 * (((OMA.S_oeis_a362729.c (p - t - 1) : ℤ) : ZMod (p ^ 2)) *
        ((p - t : ℕ) : ZMod (p ^ 2))⁻¹) * ((κ t : ZMod (p ^ 2)) * ((t : ℕ) : ZMod (p ^ 2))⁻¹) =
      3 * (∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2) *
        ∑ t ∈ Finset.Ico 1 p, ((OMA.S_oeis_a362729.c (p - t - 1) : ℤ) : ZMod (p ^ 2)) * ((t : ℕ) : ZMod (p ^ 2)) *
          ((b t : ℤ) : ZMod (p ^ 2)) := by
  have := Fact.mk hp
  obtain ⟨ν, hν⟩ := exists_nu p hp (by omega)
  have h42 : p ^ 2 ∣ p ^ 4 := pow_dvd_pow p (by norm_num)
  have hd : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  set ν₂ := ZMod.castHom h42 (ZMod (p ^ 2)) ν with hν₂
  have hνc : ZMod.castHom hd (ZMod p) ν₂ = ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero 3)) (ZMod p) ν :=
    RingHom.congr_fun (ZMod.castHom_comp hd h42) ν
  have hH : ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2 = (p : ZMod (p ^ 2)) * ν₂ := by
    have hm := h2_map p hp 4 2 (by norm_num)
    rw [hν, map_mul, map_natCast] at hm
    rw [hν₂, hm, hinvsq_def, Ico_filter p hp]
  set K := ∑ t ∈ Finset.Ico 1 p, 2 * (((OMA.S_oeis_a362729.c (p - t - 1) : ℤ) : ZMod (p ^ 2)) *
        ((p - t : ℕ) : ZMod (p ^ 2))⁻¹) * ((κ t : ZMod (p ^ 2)) * ((t : ℕ) : ZMod (p ^ 2))⁻¹) with hK
  set Z := ∑ t ∈ Finset.Ico 1 p, ((OMA.S_oeis_a362729.c (p - t - 1) : ℤ) : ZMod (p ^ 2)) *
        ((t : ℕ) : ZMod (p ^ 2)) * ((b t : ℤ) : ZMod (p ^ 2)) with hZ
  have key : (p : ZMod (p ^ 2)) * K = (p : ZMod (p ^ 2)) * (ν₂ * Z) := by
    have hl := lift1 p 2 hp (by norm_num) hd K (ν₂ * Z) (by
      rw [hK, hZ, map_sum, map_mul, map_sum, hνc, mul_sum]
      apply sum_congr rfl
      intro t ht
      have ht' := mem_Ico.mp ht
      obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
      have hk' : (Classical.choose aa_ex) (p * (n + 1)) - (Classical.choose aa_ex) (n + 1) = (p : ℤ) ^ 3 * κ (n + 1) := by
        rw [aa_def, aa_def]; exact hκ (n + 1) ht'.1 ht'.2
      have hκ2 := kapA p hp h7 ν hν n (κ (n + 1)) hk'
      have hnd1 : ¬ p ∣ n + 1 := Nat.not_dvd_of_pos_of_lt (by omega) ht'.2
      have hnd2 : ¬ p ∣ p - (n + 1) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      rw [hbb (n + 1)]
      simp only [map_mul, map_ofNat, map_intCast, map_natCast]
      rw [cinv _ _ _ hd (coprime_of_not_dvd hp hnd2 2), cinv _ _ _ hd (coprime_of_not_dvd hp hnd1 2)]
      rw [Nat.cast_sub (by omega : n + 1 ≤ p), ZMod.natCast_self, zero_sub, inv_neg]
      have hu : ((n + 1 : ℕ) : ZMod p) * ((n + 1 : ℕ) : ZMod p)⁻¹ = 1 :=
        mul_inv_cancel₀ (nz p (n + 1) hp (by omega) ht'.2)
      linear_combination (-(((OMA.S_oeis_a362729.c (p - (n + 1) - 1) : ℤ) : ZMod p)) * ((n + 1 : ℕ) : ZMod p)⁻¹ ^ 2) * hκ2 +
        ((ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero 3)) (ZMod p) ν) * ((OMA.S_oeis_a362729.c (p - (n + 1) - 1) : ℤ) : ZMod p) *
          (((Classical.choose bb_ex) (n + 1) : ℤ) : ZMod p) * ((n + 1 : ℕ) : ZMod p) *
          (((n + 1 : ℕ) : ZMod p) * ((n + 1 : ℕ) : ZMod p)⁻¹ + 1)) * hu)
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at hl
    exact hl
  rw [hH]
  linear_combination 3 * key

theorem unit10 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : IsUnit (10 : ZMod (p ^ 2)) := by
  have hc : Nat.Coprime 10 (p ^ 2) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd hp).mpr
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp (show p ∣ 2 * 5 from h) with h' | h'
    · have := Nat.le_of_dvd (by norm_num) h'; omega
    · have := Nat.le_of_dvd (by norm_num) h'; omega
  have := (ZMod.isUnit_iff_coprime 10 (p ^ 2)).mpr hc
  simpa using this

end OMA.SisterLevels729

namespace OMA.R_oeis_a362729_R1_H3_R1_H3_R1_H2_R1

/-- The 726 core congruence mod p^2 (the sibling step a362726.R1.H3.R1.H3.R1.H1), for C = A208675. -/
def H1 : Prop :=
  ∀ C : ℕ → ℤ, (∀ n, C n = ((∑ j ∈ Finset.range (n + 1), n.choose j * (n - 1).choose j * (n + j - 1).choose j : ℕ) : ℤ)) →
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    (10 : ZMod (p ^ 2)) * ∑ s ∈ Finset.Ico 1 p, ((C (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * C s - C (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * ((C s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹ =
      3 * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2

/-- The kappa-free 729 core, stated as a second-digit identity: with b the Apery numbers A005258,
C = A208675, Q = Sum_(k<p) b(k) b(p-1-k) and H = Sum_(0<k<p) 1/k^2, the combination
Q (10 (S_729 + S_726) - 3 H) + 30 H Sum_(0<t<p) c(p-t-1) t b(t) vanishes mod p^2. -/
def H2 : Prop :=
  ∀ b C : ℕ → ℤ, (∀ n, b n = ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ)) →
  (∀ n, C n = ((∑ j ∈ Finset.range (n + 1), n.choose j * (n - 1).choose j * (n + j - 1).choose j : ℕ) : ℤ)) →
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    ((∑ k ∈ Finset.range p, b k * b (p - 1 - k) : ℤ) : ZMod (p ^ 2)) *
      (10 * (∑ s ∈ Finset.Ico 1 p, ((OMA.S_oeis_a362729.c (p - s - 1) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (OMA.S_oeis_a362729.c (s - 1) : ℤ) - (OMA.S_oeis_a362729.c (p + s - 1) : ℤ) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * ((OMA.S_oeis_a362729.c (s - 1) : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹ +
      ∑ s ∈ Finset.Ico 1 p, ((C (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * C s - C (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p : ZMod (p ^ 2)) * ((C s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((s * (p - s) : ℕ) : ZMod (p ^ 2))⁻¹) -
      3 * ∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2) +
    30 * (∑ k ∈ Finset.Ico 1 p, (((k : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2) *
      ∑ t ∈ Finset.Ico 1 p, ((OMA.S_oeis_a362729.c (p - t - 1) : ℤ) : ZMod (p ^ 2)) * ((t : ℕ) : ZMod (p ^ 2)) *
        ((b t : ℤ) : ZMod (p ^ 2)) = 0

theorem main : H1 → H2 → OMA.R_oeis_a362729_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_oeis_a362729_R1_H3_R1_H3_R1.H2
  intro b hb p hp h7 κ hκ
  have hC := h1 (Classical.choose OMA.SisterRank1.cc_ex) OMA.SisterRank1.cc_def p hp h7
  have hD := h2 b (Classical.choose OMA.SisterRank1.cc_ex) hb OMA.SisterRank1.cc_def p hp h7
  have hbb : ∀ n, b n = (Classical.choose OMA.SisterRank1.bb_ex) n := fun n => by
    rw [hb, OMA.SisterRank1.bb_def]
  have hK := OMA.SisterLevels729.kz p hp h7 b hbb κ hκ
  have h10 := OMA.SisterLevels729.unit10 p hp h7
  apply h10.mul_right_eq_zero.mp
  linear_combination hD - ((∑ k ∈ Finset.range p, b k * b (p - 1 - k) : ℤ) : ZMod (p ^ 2)) * hC + 10 * hK

end OMA.R_oeis_a362729_R1_H3_R1_H3_R1_H2_R1
