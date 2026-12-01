import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R1_H2_R1
import Mathlib
open Finset ZMod Complex

namespace OMA.S18
open Finset

theorem pars {p : ℕ} [Fact p.Prime] (G : ZMod p → ℝ) :
    ∑ r : ZMod p, ‖∑ x : ZMod p, (G x : ℂ) * stdAddChar (x * r)‖ ^ 2
      = p * ∑ x : ZMod p, G x ^ 2 := by
  have key : ∑ r : ZMod p, (∑ x : ZMod p, (G x : ℂ) * stdAddChar (x * r)) *
      (starRingEnd ℂ) (∑ x : ZMod p, (G x : ℂ) * stdAddChar (x * r))
      = (p : ℂ) * ∑ x : ZMod p, (G x : ℂ) ^ 2 := by
    simp_rw [map_sum, map_mul, conj_ofReal, ← AddChar.map_neg_eq_conj, sum_mul_sum]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    have h1 : ∀ y : ZMod p, ∑ r : ZMod p, (G x : ℂ) * stdAddChar (x * r) *
        ((G y : ℂ) * stdAddChar (-(y * r)))
        = (G x : ℂ) * (G y : ℂ) * (if x - y = 0 then (p : ℂ) else 0) := by
      intro y
      have h2 := AddChar.sum_mulShift (R := ZMod p) (R' := ℂ) (x - y)
        (isPrimitive_stdAddChar p)
      rw [ZMod.card] at h2
      have h3 : (if x - y = 0 then (p : ℂ) else 0)
          = ∑ r : ZMod p, stdAddChar (N := p) (r * (x - y)) := by
        rw [h2]; split_ifs <;> simp
      rw [h3, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      have : r * (x - y) = x * r + -(y * r) := by ring
      rw [this, AddChar.map_add_eq_mul]; ring
    simp_rw [h1]
    rw [sum_eq_single x]
    · simp; ring
    · intro y _ hy
      have : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
      simp [this]
    · simp
  have h4 : ∀ z : ℂ, z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z; rw [mul_conj, normSq_eq_norm_sq]
  simp_rw [h4] at key
  have := congrArg re key
  rw [← ofReal_sum] at this
  simp only [← ofReal_pow, ← ofReal_sum, ← ofReal_natCast,
    ← ofReal_mul, ofReal_re] at this
  exact this

theorem core {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ r : ZMod p, ∑ a : ZMod p, ∑ x : ZMod p, ∑ b : ZMod p,
        g x * g (x + a) * (g (x + b) * g (x + b + a))
      ≤ p * ‖∑ x : ZMod p, (g x : ℂ) * stdAddChar (x * r)‖ ^ 2 := by
  set F : ZMod p → ℂ := fun r => ∑ x : ZMod p, (g x : ℂ) * stdAddChar (x * r) with hF
  set A : ZMod p → ℝ := fun a => ∑ x : ZMod p, g x * g (x + a) with hA
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  -- Fourier transform of A
  have hAF : ∀ r : ZMod p, ∑ a : ZMod p, (A a : ℂ) * stdAddChar (a * r)
      = ((‖F r‖ ^ 2 : ℝ) : ℂ) := by
    intro r
    rw [← normSq_eq_norm_sq, ← mul_conj, mul_comm, hF]
    simp only [hA, map_sum, map_mul, conj_ofReal, ← AddChar.map_neg_eq_conj,
      ofReal_sum, ofReal_mul, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun a => ?_
    simp only [Equiv.coe_addLeft]
    have : a * r = -(x * r) + (x + a) * r := by ring
    rw [this, AddChar.map_add_eq_mul]; ring
  have h1 := pars A
  simp_rw [hAF] at h1
  have h2 := pars g
  have hU : ∑ a : ZMod p, ∑ x : ZMod p, ∑ b : ZMod p,
        g x * g (x + a) * (g (x + b) * g (x + b + a)) = ∑ a : ZMod p, A a ^ 2 := by
    refine sum_congr rfl fun a _ => ?_
    rw [pow_two, hA, sum_mul_sum]
    refine sum_congr rfl fun x _ => ?_
    symm
    refine Fintype.sum_equiv (Equiv.addLeft x).symm _ _ fun b => ?_
    simp
  obtain ⟨r, -, hr⟩ := exists_max_image (univ : Finset (ZMod p)) (fun r => ‖F r‖)
    univ_nonempty
  refine ⟨r, ?_⟩
  rw [hU]
  have hg2 : ∑ x : ZMod p, g x ^ 2 ≤ p := by
    calc ∑ x : ZMod p, g x ^ 2 ≤ ∑ x : ZMod p, (1 : ℝ) :=
          sum_le_sum fun x _ => by
            have := hg x; rw [abs_le] at this; nlinarith [this.1, this.2]
      _ = p := by simp
  have h3 : ∑ s : ZMod p, ‖((‖F s‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 ≤ ‖F r‖ ^ 2 * ∑ s : ZMod p, ‖F s‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_two]
    have := hr s (mem_univ s)
    have h0 : 0 ≤ ‖F s‖ := norm_nonneg _
    gcongr
  rw [h1] at h3
  have h2' : ∑ s : ZMod p, ‖F s‖ ^ 2 = p * ∑ x : ZMod p, g x ^ 2 := h2
  rw [h2'] at h3
  have h5 : ‖F r‖ ^ 2 * (p * ∑ x : ZMod p, g x ^ 2) ≤ ‖F r‖ ^ 2 * (p * p) := by
    gcongr
  have h6 : (p : ℝ) * ∑ a : ZMod p, A a ^ 2 ≤ p * (p * ‖F r‖ ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left h6 hp

theorem expform {p : ℕ} [Fact p.Prime] (j : ZMod p) :
    exp (2 * Real.pi * Complex.I * ((j.val : ℕ) : ℂ) / (p : ℂ)) = stdAddChar j := by
  rw [stdAddChar_apply, toCircle_apply]

theorem core2 {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ r : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p,
        g x * g (x + a) * (g (x + b) * g (x + b + a))
      ≤ p * ‖∑ x : ZMod p, (g x : ℂ) *
        exp (2 * Real.pi * Complex.I * (((x * r).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  obtain ⟨r, hr⟩ := core g hg
  refine ⟨r, ?_⟩
  simp_rw [expform]
  refine le_trans (le_of_eq ?_) hr
  exact sum_congr rfl fun a _ => sum_comm

theorem m1 {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) hb

end OMA.S18

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R1_H2_R1.H2 := by
  intro p _ f hf g1 g2 g3 g4
  have hg : ∀ h₁ h₂ h₃ : ZMod p, ∀ x, |g3 h₁ h₂ h₃ x| ≤ 1 := by
    intro h₁ h₂ h₃ x
    simp only [g3, g2, g1]
    exact OMA.S18.m1 (OMA.S18.m1 (OMA.S18.m1 (hf _) (hf _)) (OMA.S18.m1 (hf _) (hf _)))
      (OMA.S18.m1 (OMA.S18.m1 (hf _) (hf _)) (OMA.S18.m1 (hf _) (hf _)))
  choose ξ hξ using fun h₁ h₂ h₃ => OMA.S18.core2 (g3 h₁ h₂ h₃) (hg h₁ h₂ h₃)
  refine ⟨ξ, ?_⟩
  rw [mul_sum]
  refine sum_le_sum fun h₁ _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun h₂ _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun h₃ _ => ?_
  refine le_trans (le_of_eq ?_) (hξ h₁ h₂ h₃)
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun x _ => ?_
  simp only [g4]
