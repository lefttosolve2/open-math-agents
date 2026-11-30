import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1_H2_R1
import Mathlib

/-! Parseval and a maximizing frequency for each first derivative. -/

open Finset
open scoped BigOperators ComplexConjugate

namespace Erdos142HarvestParseval

variable {p : ℕ} [NeZero p]

private noncomputable def χ (x : ZMod p) : ℂ := ZMod.stdAddChar x

private lemma char_add (x y : ZMod p) : χ (x + y) = χ x * χ y :=
  AddChar.map_add_eq_mul _ _ _

private lemma char_conj (x : ZMod p) : conj (χ x) = χ (-x) := by
  change conj (↑(ZMod.toCircle x) : ℂ) = ↑(ZMod.toCircle (-x))
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

private lemma sum_char (x : ZMod p) :
    ∑ t : ZMod p, χ (x * t) = if x = 0 then (p : ℂ) else 0 := by
  split_ifs with hx
  · subst x
    simp [χ, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hx)

private noncomputable def spectrum (g : ZMod p → ℂ) (t : ZMod p) : ℂ :=
  ∑ x, g x * χ (x * t)

private lemma norm_sq_cast (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]

private lemma parseval (g : ZMod p → ℂ) :
    ∑ t, ‖spectrum g t‖ ^ 2 = (p : ℝ) * ∑ x, ‖g x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, norm_sq_cast]
  calc
    (∑ t, spectrum g t * conj (spectrum g t)) =
        ∑ x, ∑ y, (g x * conj (g y)) * ∑ t, χ ((x - y) * t) := by
          simp only [spectrum, map_sum, map_mul, char_conj]
          simp_rw [sum_mul, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun y _ => ?_
          apply sum_congr rfl
          intro t _
          rw [sub_mul, sub_eq_add_neg, char_add]
          ring
    _ = (p : ℂ) * ∑ x, g x * conj (g x) := by
      simp_rw [sum_char, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
      rw [mul_sum]
      exact sum_congr rfl fun x _ => mul_comm _ _

private lemma sum_translate {A : Type*} [AddCommMonoid A] (x : ZMod p)
    (g : ZMod p → A) : (∑ y, g (x + y)) = ∑ y, g y :=
  Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)

private lemma cube_slice (g : ZMod p → ℝ) (h : ZMod p) :
    (∑ k : ZMod p, ∑ x : ZMod p,
        (g x * g (x + h)) * (g (x + k) * g (x + k + h))) =
      (∑ x : ZMod p, g x * g (x + h)) ^ 2 := by
  rw [sum_comm, pow_two, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum]
  congr 1
  exact sum_translate x (fun y => g y * g (y + h))

private lemma derivative_identity (g : ZMod p → ℝ) :
    (∑ h : ZMod p, ∑ k : ZMod p, ∑ x : ZMod p,
        (g x * g (x + h)) * (g (x + k) * g (x + k + h))) =
      ∑ t : ZMod p, ‖spectrum (fun x => (g x : ℂ)) t‖ ^ 4 / (p : ℝ) := by
  simp_rw [cube_slice]
  -- The plus-sign transform of the autocorrelation is the squared modulus.
  let R (h : ZMod p) : ℝ := ∑ x, g x * g (x + h)
  have hR (t : ZMod p) :
      spectrum (fun h => (R h : ℂ)) t =
        (‖spectrum (fun x => (g x : ℂ)) t‖ ^ 2 : ℝ) := by
    rw [norm_sq_cast]
    calc
      spectrum (fun h => (R h : ℂ)) t =
          ∑ x : ZMod p, ∑ h : ZMod p, (g x : ℂ) * (g (x + h) : ℂ) * χ (h * t) := by
        simp only [spectrum, R, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul]
        exact sum_comm
      _ = ∑ x : ZMod p, ∑ y : ZMod p,
            ((g y : ℂ) * χ (y * t)) * ((g x : ℂ) * χ (-(x * t))) := by
        refine sum_congr rfl fun x _ => ?_
        refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun h => ?_
        change (g x : ℂ) * (g (x + h) : ℂ) * χ (h * t) =
          ((g (x + h) : ℂ) * χ ((x + h) * t)) * ((g x : ℂ) * χ (-(x * t)))
        rw [mul_mul_mul_comm, ← char_add]
        ring_nf
      _ = spectrum (fun x => (g x : ℂ)) t * conj (spectrum (fun x => (g x : ℂ)) t) := by
        simp only [spectrum, map_sum, map_mul, char_conj, Complex.conj_ofReal]
        simp_rw [sum_mul, mul_sum]
        exact sum_comm
  have hn (t : ZMod p) :
      ‖spectrum (fun h => (R h : ℂ)) t‖ ^ 2 =
        ‖spectrum (fun x => (g x : ℂ)) t‖ ^ 4 := by
    rw [hR, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    ring
  have hP := parseval (fun h => (R h : ℂ))
  simp_rw [hn, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hP
  change ∑ h, R h ^ 2 = _
  rw [← sum_div, hP, mul_div_cancel_left₀]
  exact_mod_cast (NeZero.ne p)

set_option maxHeartbeats 600000 in
theorem proof : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1_H2_R1.H2 := by
  intro p _ f hf
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  let g (h x : ZMod p) := f x * f (x + h)
  let W (h t : ZMod p) := ‖spectrum (fun x => (g h x : ℂ)) t‖ ^ 2
  have hmax (h : ZMod p) : ∃ t, ∀ t', W h t' ≤ W h t := by
    obtain ⟨t, _, h⟩ := exists_max_image (univ : Finset (ZMod p)) (W h) univ_nonempty
    exact ⟨t, fun t' => h t' (mem_univ _)⟩
  choose ξ hξ using hmax
  refine ⟨ξ, ?_⟩
  have hphase (z : ZMod p) :
      χ z = Complex.exp (2 * Real.pi * Complex.I * (z.val : ℂ) / (p : ℂ)) :=
    ZMod.toCircle_apply z
  simp only [← hphase]
  change (∑ h : ZMod p, ∑ k : ZMod p, ∑ l : ZMod p, ∑ x : ZMod p,
    (g h x * g h (x + k)) * (g h (x + l) * g h (x + l + k))) ≤
    (p : ℝ) * ∑ h : ZMod p, W h (ξ h)
  rw [mul_sum]
  refine sum_le_sum fun h _ => ?_
  rw [derivative_identity, ← sum_div]
  apply (div_le_iff₀ (by exact_mod_cast (Fact.out : Nat.Prime p).pos)).mpr
  calc
    ∑ t, ‖spectrum (fun x => (g h x : ℂ)) t‖ ^ 4 ≤
        ∑ t, W h (ξ h) * W h t := by
      refine sum_le_sum fun t _ => ?_
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_two (W h t)]
      exact mul_le_mul_of_nonneg_right (hξ h t) (sq_nonneg _)
    _ = (W h (ξ h)) * ((p : ℝ) * ∑ x : ZMod p, ‖(g h x : ℂ)‖ ^ 2) := by
      rw [← mul_sum]
      congr 1
      exact parseval _
    _ ≤ ((p : ℝ) * W h (ξ h)) * (p : ℝ) := by
      have hb (x : ZMod p) : ‖(g h x : ℂ)‖ ^ 2 ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, show g h x = f x * f (x + h) by rfl, abs_mul]
        have habs : |f x| * |f (x + h)| ≤ 1 := by
          simpa using mul_le_mul (hf x) (hf (x + h)) (abs_nonneg _)
            (by norm_num : (0 : ℝ) ≤ 1)
        exact (sq_le_one_iff₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))).mpr habs
      have hs : ∑ x : ZMod p, ‖(g h x : ℂ)‖ ^ 2 ≤ (p : ℝ) := by
        simpa [ZMod.card] using (sum_le_sum fun x (_ : x ∈ (univ : Finset (ZMod p))) => hb x)
      rw [← mul_assoc, mul_comm (W h (ξ h)) (p : ℝ)]
      exact mul_le_mul_of_nonneg_left hs (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

end Erdos142HarvestParseval

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1_H2_R1.H2 :=
  Erdos142HarvestParseval.proof
