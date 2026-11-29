import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.S18c
open Finset

theorem h4 (z : ℂ) : z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem parsC {N : ℕ} [NeZero N] (G : ZMod N → ℂ) :
    ∑ r : ZMod N, ‖∑ x : ZMod N, G x * ZMod.stdAddChar (x * r)‖ ^ 2
      = N * ∑ x : ZMod N, ‖G x‖ ^ 2 := by
  have key : ∑ r : ZMod N, (∑ x : ZMod N, G x * ZMod.stdAddChar (x * r)) *
      (starRingEnd ℂ) (∑ x : ZMod N, G x * ZMod.stdAddChar (x * r))
      = (N : ℂ) * ∑ x : ZMod N, G x * (starRingEnd ℂ) (G x) := by
    simp_rw [map_sum, map_mul, ← AddChar.map_neg_eq_conj, Finset.sum_mul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    have h1 : ∀ y : ZMod N, ∑ r : ZMod N, G x * ZMod.stdAddChar (x * r) *
        ((starRingEnd ℂ) (G y) * ZMod.stdAddChar (-(y * r)))
        = G x * (starRingEnd ℂ) (G y) * (if x - y = 0 then (N : ℂ) else 0) := by
      intro y
      have h2 := AddChar.sum_mulShift (R := ZMod N) (R' := ℂ) (x - y)
        (ZMod.isPrimitive_stdAddChar N)
      rw [ZMod.card] at h2
      have h3 : (if x - y = 0 then (N : ℂ) else 0)
          = ∑ r : ZMod N, ZMod.stdAddChar (N := N) (r * (x - y)) := by
        rw [h2]; split_ifs <;> simp
      rw [h3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have : r * (x - y) = x * r + -(y * r) := by ring
      rw [this, AddChar.map_add_eq_mul]; ring
    simp_rw [h1]
    rw [Finset.sum_eq_single x]
    · rw [sub_self, if_pos rfl]; ring
    · intro y _ hy
      have : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
      simp [this]
    · simp
  simp_rw [h4] at key
  exact_mod_cast key

theorem corrC {N : ℕ} [NeZero N] (g : ZMod N → ℂ) (r : ZMod N) :
    ∑ a : ZMod N, (∑ x : ZMod N, g x * (starRingEnd ℂ) (g (x + a))) * ZMod.stdAddChar (a * r)
      = ((‖∑ x : ZMod N, g x * ZMod.stdAddChar (x * (-r))‖ ^ 2 : ℝ) : ℂ) := by
  rw [← h4]
  simp only [map_sum, map_mul, ← AddChar.map_neg_eq_conj, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun a => ?_
  simp only [Equiv.coe_addLeft]
  have : a * r = x * (-r) + -((x + a) * (-r)) := by ring
  rw [this, AddChar.map_add_eq_mul]; ring

theorem fourthC {N : ℕ} [NeZero N] (g : ZMod N → ℂ) :
    ∑ r : ZMod N, (‖∑ x : ZMod N, g x * ZMod.stdAddChar (x * r)‖ ^ 2) ^ 2
      = N * ∑ a : ZMod N, ‖∑ x : ZMod N, g x * (starRingEnd ℂ) (g (x + a))‖ ^ 2 := by
  have h1 := parsC (fun a : ZMod N => ∑ x : ZMod N, g x * (starRingEnd ℂ) (g (x + a)))
  simp_rw [corrC] at h1
  rw [← h1]
  refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun r => ?_
  simp only [Equiv.neg_apply, neg_neg]
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem u2inv {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ r : ZMod N, ∑ a : ZMod N, ‖∑ x : ZMod N, f x * (starRingEnd ℂ) (f (x + a))‖ ^ 2
      ≤ N * ‖∑ x : ZMod N, f x * ZMod.stdAddChar (x * r)‖ ^ 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨r, -, hr⟩ := Finset.exists_max_image (univ : Finset (ZMod N))
    (fun r => ‖∑ x : ZMod N, f x * ZMod.stdAddChar (x * r)‖) Finset.univ_nonempty
  refine ⟨r, ?_⟩
  have h1 := fourthC f
  have h2 := parsC f
  have hf2 : ∑ x : ZMod N, ‖f x‖ ^ 2 ≤ N := by
    calc ∑ x : ZMod N, ‖f x‖ ^ 2 ≤ ∑ x : ZMod N, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => by
            have := hf x; nlinarith [norm_nonneg (f x)]
      _ = N := by simp
  have h3 : ∑ s : ZMod N, (‖∑ x : ZMod N, f x * ZMod.stdAddChar (x * s)‖ ^ 2) ^ 2
      ≤ ‖∑ x : ZMod N, f x * ZMod.stdAddChar (x * r)‖ ^ 2 *
        ∑ s : ZMod N, ‖∑ x : ZMod N, f x * ZMod.stdAddChar (x * s)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [pow_two]
    have := hr s (Finset.mem_univ s)
    have h0 : 0 ≤ ‖∑ x : ZMod N, f x * ZMod.stdAddChar (x * s)‖ := norm_nonneg _
    gcongr
  rw [h1, h2] at h3
  have h5 : ‖∑ x : ZMod N, f x * ZMod.stdAddChar (x * r)‖ ^ 2 * (N * ∑ x : ZMod N, ‖f x‖ ^ 2)
      ≤ ‖∑ x : ZMod N, f x * ZMod.stdAddChar (x * r)‖ ^ 2 * (N * N) := by gcongr
  have h6 : (N : ℝ) * ∑ a : ZMod N, ‖∑ x : ZMod N, f x * (starRingEnd ℂ) (f (x + a))‖ ^ 2
      ≤ N * (N * ‖∑ x : ZMod N, f x * ZMod.stdAddChar (x * r)‖ ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left h6 hN

end OMA.S18c

open scoped BigOperators in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n f hf
  obtain ⟨r, hr⟩ := OMA.S18c.u2inv (N := (n : ℕ)) f hf
  have hN : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  refine ⟨AddChar.mulShift ZMod.stdAddChar (-r), ?_⟩
  have e1 : ∀ x : ZMod n, star ((AddChar.mulShift (ZMod.stdAddChar (N := (n : ℕ))) (-r)) x)
      = ZMod.stdAddChar (x * r) := by
    intro x
    rw [AddChar.mulShift_apply, Complex.star_def, ← AddChar.map_neg_eq_conj]
    congr 1; ring
  simp_rw [e1, Complex.star_def, Fintype.expect_eq_sum_div_card, ZMod.card, norm_div,
    Complex.norm_natCast, div_pow]
  rw [← Finset.sum_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hr, sq_nonneg ((n : ℕ) : ℝ), norm_nonneg (∑ x : ZMod n, f x * ZMod.stdAddChar (x * r)),
    mul_le_mul_of_nonneg_right hr (sq_nonneg ((n : ℕ) : ℝ))]
