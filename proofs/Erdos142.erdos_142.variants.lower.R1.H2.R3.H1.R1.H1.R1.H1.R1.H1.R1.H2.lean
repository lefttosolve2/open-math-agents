import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open Finset

/-!
# Gowers U^3 cube sum to popular derivative-spectrum additive energy on `ZMod p`

Standalone proof of `H2` from reduction
`Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1.R1.H1.R1`.
-/

noncomputable def zv (p : ℕ) (a : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))

lemma zq (p : ℕ) : zv p 0 = 1 := by
  simp [zv]

lemma ze (p : ℕ) (a : ZMod p) :
    zv p a = Complex.exp ((((2 * Real.pi * (a.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I) := by
  dsimp only [zv]
  congr 1
  push_cast
  ring

lemma zr (p : ℕ) (a : ZMod p) : ‖zv p a‖ = 1 := by
  rw [ze]
  exact Complex.norm_exp_ofReal_mul_I _

lemma zt {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    zv p (a + b) = zv p a * zv p b := by
  have hp : Fact p.Prime := inferInstance
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  let q : ℕ := (a.val + b.val) / p
  have hdiv : p * q + (a + b).val = a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.div_add_mod (a.val + b.val) p
  have hdivC : (p : ℂ) * (q : ℂ) + (((a + b).val : ℕ) : ℂ) =
      ((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ) := by
    exact_mod_cast hdiv
  have harg :
      2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
        2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ) =
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) +
        (q : ℕ) * (2 * Real.pi * Complex.I) := by
    have h1 :
        2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
          2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ) =
        2 * Real.pi * Complex.I * (((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ)) / (p : ℂ) := by ring
    rw [h1, ← hdivC]
    field_simp
    ring
  have hq1 : Complex.exp ((q : ℕ) * (2 * Real.pi * Complex.I)) = 1 := by
    rw [Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  dsimp only [zv]
  rw [← Complex.exp_add, harg, Complex.exp_add, hq1, mul_one]

lemma zs {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    starRingEnd ℂ (zv p a) = zv p (-a) := by
  have h1 : zv p a * zv p (-a) = 1 := by
    rw [← zt, add_neg_cancel, zq]
  have h2 : zv p a * starRingEnd ℂ (zv p a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, zr]
    simp
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (h2.trans h1.symm)

lemma zp {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    zv p a ≠ 1 := by
  have hp : Fact p.Prime := inferInstance
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have hdiv : ((a.val : ℕ) : ℂ) / (p : ℂ) = (n : ℂ) := by
    apply mul_left_cancel₀ h2piI
    calc 2 * Real.pi * Complex.I * (((a.val : ℕ) : ℂ) / (p : ℂ))
        = 2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) := by ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
  have hmul : ((a.val : ℕ) : ℂ) = (n : ℂ) * (p : ℂ) := (div_eq_iff hpC).1 hdiv
  have hZ : (a.val : ℤ) = n * (p : ℤ) := by exact_mod_cast hmul
  have hdvd : p ∣ a.val := by
    have hdvdZ : (p : ℤ) ∣ (a.val : ℤ) := ⟨n, by linarith⟩
    exact Int.ofNat_dvd.1 hdvdZ
  have hlt : a.val < p := ZMod.val_lt a
  have h0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  exact ha ((ZMod.val_eq_zero a).1 h0)

lemma zn {p : ℕ} [Fact p.Prime] (ξ : ZMod p) :
    ∑ x : ZMod p, zv p (x * ξ) = if ξ = 0 then (p : ℂ) else 0 := by
  have hp : Fact p.Prime := inferInstance
  have : NeZero p := ⟨hp.out.ne_zero⟩
  by_cases hξ : ξ = 0
  · subst hξ
    simp [zq, ZMod.card]
  · rw [if_neg hξ]
    have hshift : zv p ξ * ∑ x : ZMod p, zv p (x * ξ) = ∑ x : ZMod p, zv p (x * ξ) := by
      rw [mul_sum]
      calc ∑ x : ZMod p, zv p ξ * zv p (x * ξ)
          = ∑ x : ZMod p, zv p ((x + 1) * ξ) := by
            refine sum_congr rfl fun x _ => ?_
            rw [← zt]
            congr 1; ring
        _ = ∑ x : ZMod p, zv p (x * ξ) :=
            Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ fun _ => rfl
    have hzero : (zv p ξ - 1) * ∑ x : ZMod p, zv p (x * ξ) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.1 hzero).resolve_left (sub_ne_zero.2 (zp hξ))

noncomputable def zu (p : ℕ) [Fact p.Prime] (g : ZMod p → ℝ) (ξ : ZMod p) : ℂ :=
  ∑ x : ZMod p, (g x : ℂ) * zv p (x * ξ)

lemma zm {p : ℕ} [Fact p.Prime] {g : ZMod p → ℝ}
    (hg : ∀ x, |g x| ≤ 1) (ξ : ZMod p) :
    ‖zu p g ξ‖ ^ 2 ≤ (p : ℝ) ^ 2 := by
  have hp : Fact p.Prime := inferInstance
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hnorm : ‖zu p g ξ‖ ≤ (p : ℝ) := by
    dsimp only [zu]
    calc ‖∑ x : ZMod p, (g x : ℂ) * zv p (x * ξ)‖
        ≤ ∑ x : ZMod p, ‖(g x : ℂ) * zv p (x * ξ)‖ := norm_sum_le _ _
      _ ≤ ∑ _x : ZMod p, (1 : ℝ) := by
          refine sum_le_sum fun x _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, zr, mul_one]
          exact hg x
      _ = (p : ℝ) := by simp [ZMod.card]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

lemma zb {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖zu p g ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ x : ZMod p, ∑ d : ZMod p, ((g x * g (x + d) : ℝ) : ℂ) * zv p (-(d * ξ)) := by
  have h1 : ((‖zu p g ξ‖ ^ 2 : ℝ) : ℂ) = zu p g ξ * starRingEnd ℂ (zu p g ξ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1]
  dsimp only [zu]
  rw [map_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  calc ∑ y : ZMod p, (g x : ℂ) * zv p (x * ξ) * starRingEnd ℂ ((g y : ℂ) * zv p (y * ξ))
      = ∑ d : ZMod p, (g x : ℂ) * zv p (x * ξ) * starRingEnd ℂ ((g (x + d) : ℂ) * zv p ((x + d) * ξ)) :=
        (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl).symm
    _ = ∑ d : ZMod p, ((g x * g (x + d) : ℝ) : ℂ) * zv p (-(d * ξ)) := by
        refine sum_congr rfl fun d _ => ?_
        rw [map_mul, Complex.conj_ofReal, zs]
        have heq : zv p (x * ξ) * zv p (-((x + d) * ξ)) = zv p (-(d * ξ)) := by
          rw [← zt]
          congr 1; ring
        calc (g x : ℂ) * zv p (x * ξ) * ((g (x + d) : ℂ) * zv p (-((x + d) * ξ)))
            = ((g x : ℂ) * (g (x + d) : ℂ)) * (zv p (x * ξ) * zv p (-((x + d) * ξ))) := by ring
          _ = ((g x * g (x + d) : ℝ) : ℂ) * zv p (-(d * ξ)) := by rw [heq]; push_cast; rfl

lemma zc {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖zu p g ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ x : ZMod p, ∑ d : ZMod p, ((g x * g (x + d) : ℝ) : ℂ) * zv p (d * ξ) := by
  have h1 : ((‖zu p g ξ‖ ^ 2 : ℝ) : ℂ) = zu p g ξ * starRingEnd ℂ (zu p g ξ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1]
  dsimp only [zu]
  rw [map_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  calc ∑ y : ZMod p, (g y : ℂ) * zv p (y * ξ) * starRingEnd ℂ ((g x : ℂ) * zv p (x * ξ))
      = ∑ d : ZMod p, (g (x + d) : ℂ) * zv p ((x + d) * ξ) * starRingEnd ℂ ((g x : ℂ) * zv p (x * ξ)) :=
        (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl).symm
    _ = ∑ d : ZMod p, ((g x * g (x + d) : ℝ) : ℂ) * zv p (d * ξ) := by
        refine sum_congr rfl fun d _ => ?_
        rw [map_mul, Complex.conj_ofReal, zs]
        have heq : zv p ((x + d) * ξ) * zv p (-(x * ξ)) = zv p (d * ξ) := by
          rw [← zt]
          congr 1; ring
        calc (g (x + d) : ℂ) * zv p ((x + d) * ξ) * ((g x : ℂ) * zv p (-(x * ξ)))
            = ((g x : ℂ) * (g (x + d) : ℂ)) * (zv p ((x + d) * ξ) * zv p (-(x * ξ))) := by ring
          _ = ((g x * g (x + d) : ℝ) : ℂ) * zv p (d * ξ) := by rw [heq]; push_cast; rfl

lemma zl {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖zu p g ξ‖ ^ 2 = (p : ℝ) * ∑ x : ZMod p, (g x) ^ 2 := by
  have hC : ((∑ ξ : ZMod p, ‖zu p g ξ‖ ^ 2 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ x : ZMod p, (g x) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
    calc ∑ ξ : ZMod p, ((‖zu p g ξ‖ ^ 2 : ℝ) : ℂ)
        = ∑ ξ : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p,
            ((g x * g (x + d) : ℝ) : ℂ) * zv p (d * ξ) := by
          refine sum_congr rfl fun ξ _ => zc g ξ
      _ = ∑ x : ZMod p, ∑ ξ : ZMod p, ∑ d : ZMod p,
            ((g x * g (x + d) : ℝ) : ℂ) * zv p (d * ξ) := sum_comm
      _ = ∑ x : ZMod p, ∑ d : ZMod p, ∑ ξ : ZMod p,
            ((g x * g (x + d) : ℝ) : ℂ) * zv p (d * ξ) := by
          refine sum_congr rfl fun _ _ => sum_comm
      _ = ∑ x : ZMod p, ∑ d : ZMod p,
            ((g x * g (x + d) : ℝ) : ℂ) * (if d = 0 then (p : ℂ) else 0) := by
          refine sum_congr rfl fun x _ => sum_congr rfl fun d _ => ?_
          rw [← mul_sum]
          congr 1
          have : ∑ ξ : ZMod p, zv p (d * ξ) = ∑ ξ : ZMod p, zv p (ξ * d) :=
            sum_congr rfl fun ξ _ => by rw [mul_comm]
          rw [this, zn]
      _ = ∑ x : ZMod p, ((g x * g x : ℝ) : ℂ) * (p : ℂ) := by
          refine sum_congr rfl fun x _ => ?_
          simp
      _ = (p : ℂ) * ∑ x : ZMod p, (((g x) ^ 2 : ℝ) : ℂ) := by
          rw [mul_sum]
          refine sum_congr rfl fun x _ => ?_
          push_cast; ring
  exact_mod_cast hC

lemma zk {p : ℕ} [Fact p.Prime] {g : ZMod p → ℝ}
    (hg : ∀ x, |g x| ≤ 1) :
    ∑ ξ : ZMod p, ‖zu p g ξ‖ ^ 2 ≤ (p : ℝ) ^ 2 := by
  have hp : Fact p.Prime := inferInstance
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [zl]
  have hsum : ∑ x : ZMod p, (g x) ^ 2 ≤ (p : ℝ) := by
    calc ∑ x : ZMod p, (g x) ^ 2
        ≤ ∑ _x : ZMod p, (1 : ℝ) := sum_le_sum fun x _ => by
          rw [← sq_abs]
          nlinarith only [hg x, abs_nonneg (g x)]
      _ = (p : ℝ) := by simp [ZMod.card]
  calc (p : ℝ) * ∑ x : ZMod p, (g x) ^ 2
      ≤ (p : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    _ = (p : ℝ) ^ 2 := by ring

lemma zf {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖zu p g ξ‖ ^ 4 =
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) := by
  have hC : ((∑ ξ : ZMod p, ‖zu p g ξ‖ ^ 4 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) : ℝ) : ℂ) := by
    have h4 : ∀ ξ : ZMod p, ((‖zu p g ξ‖ ^ 4 : ℝ) : ℂ) =
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ y : ZMod p, ∑ h₂ : ZMod p,
          ((g x * g (x + h₁) * g y * g (y + h₂) : ℝ) : ℂ) * zv p (ξ * (h₁ - h₂)) := by
      intro ξ
      have hsq : ((‖zu p g ξ‖ ^ 4 : ℝ) : ℂ) =
          ((‖zu p g ξ‖ ^ 2 : ℝ) : ℂ) * ((‖zu p g ξ‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      have hprod_eq : ((‖zu p g ξ‖ ^ 4 : ℝ) : ℂ) =
          (∑ x : ZMod p, ∑ h₁ : ZMod p, ((g x * g (x + h₁) : ℝ) : ℂ) * zv p (h₁ * ξ)) *
          (∑ y : ZMod p, ∑ h₂ : ZMod p, ((g y * g (y + h₂) : ℝ) : ℂ) * zv p (-(h₂ * ξ))) := by
        rw [hsq]
        exact congr_arg₂ (· * ·) (zc g ξ) (zb g ξ)
      rw [hprod_eq, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun h₁ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun h₂ _ => ?_
      have heq : zv p (h₁ * ξ) * zv p (-(h₂ * ξ)) = zv p (ξ * (h₁ - h₂)) := by
        rw [← zt]
        congr 1; ring
      calc ((g x * g (x + h₁) : ℝ) : ℂ) * zv p (h₁ * ξ) *
            (((g y * g (y + h₂) : ℝ) : ℂ) * zv p (-(h₂ * ξ)))
          = (((g x * g (x + h₁) : ℝ) : ℂ) * ((g y * g (y + h₂) : ℝ) : ℂ)) *
              (zv p (h₁ * ξ) * zv p (-(h₂ * ξ))) := by ring
        _ = ((g x * g (x + h₁) * g y * g (y + h₂) : ℝ) : ℂ) * zv p (ξ * (h₁ - h₂)) := by
            rw [heq]; push_cast; ring
    have hswap :
        ∑ ξ : ZMod p, ((‖zu p g ξ‖ ^ 4 : ℝ) : ℂ) =
          ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ y : ZMod p, ∑ h₂ : ZMod p,
            ((g x * g (x + h₁) * g y * g (y + h₂) : ℝ) : ℂ) *
              ∑ ξ : ZMod p, zv p (ξ * (h₁ - h₂)) := by
      simp_rw [h4]
      calc ∑ ξ : ZMod p, ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ y : ZMod p, ∑ h₂ : ZMod p,
              ((g x * g (x + h₁) * g y * g (y + h₂) : ℝ) : ℂ) * zv p (ξ * (h₁ - h₂))
          = ∑ x : ZMod p, ∑ ξ : ZMod p, ∑ h₁ : ZMod p, ∑ y : ZMod p, ∑ h₂ : ZMod p,
              ((g x * g (x + h₁) * g y * g (y + h₂) : ℝ) : ℂ) * zv p (ξ * (h₁ - h₂)) :=
            sum_comm
        _ = ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ ξ : ZMod p, ∑ y : ZMod p, ∑ h₂ : ZMod p,
              ((g x * g (x + h₁) * g y * g (y + h₂) : ℝ) : ℂ) * zv p (ξ * (h₁ - h₂)) := by
            refine sum_congr rfl fun _ _ => sum_comm
        _ = ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ y : ZMod p, ∑ ξ : ZMod p, ∑ h₂ : ZMod p,
              ((g x * g (x + h₁) * g y * g (y + h₂) : ℝ) : ℂ) * zv p (ξ * (h₁ - h₂)) := by
            refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
        _ = ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ y : ZMod p, ∑ h₂ : ZMod p, ∑ ξ : ZMod p,
              ((g x * g (x + h₁) * g y * g (y + h₂) : ℝ) : ℂ) * zv p (ξ * (h₁ - h₂)) := by
            refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
              sum_congr rfl fun _ _ => sum_comm
        _ = ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ y : ZMod p, ∑ h₂ : ZMod p,
              ((g x * g (x + h₁) * g y * g (y + h₂) : ℝ) : ℂ) *
                ∑ ξ : ZMod p, zv p (ξ * (h₁ - h₂)) := by
            simp_rw [← mul_sum]
    rw [Complex.ofReal_sum, hswap]
    simp_rw [zn]
    have hinner : ∀ x h₁ y : ZMod p,
        ∑ h₂ : ZMod p, ((g x * g (x + h₁) * g y * g (y + h₂) : ℝ) : ℂ) *
          (if h₁ - h₂ = 0 then (p : ℂ) else 0) =
        (p : ℂ) * ((g x * g (x + h₁) * g y * g (y + h₁) : ℝ) : ℂ) := by
      intro x h₁ y
      rw [sum_eq_single h₁]
      · simp [mul_comm]
      · intro h₂ _ hne
        have : h₁ - h₂ ≠ 0 := sub_ne_zero.2 hne.symm
        simp [this]
      · intro h; exact (h (mem_univ h₁)).elim
    simp_rw [hinner, ← mul_sum]
    push_cast
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun h₁ _ => ?_
    calc ∑ y : ZMod p, ((g x : ℂ) * (g (x + h₁) : ℂ) * (g y : ℂ) * (g (y + h₁) : ℂ))
        = ∑ h₂ : ZMod p, ((g x : ℂ) * (g (x + h₁) : ℂ) * (g (x + h₂) : ℂ) * (g (x + h₂ + h₁) : ℂ)) :=
          (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl).symm
      _ = ∑ h₂ : ZMod p, ((g x : ℂ) * (g (x + h₁) : ℂ) * (g (x + h₂) : ℂ) * (g (x + h₁ + h₂) : ℂ)) := by
          refine sum_congr rfl fun h₂ _ => ?_
          rw [add_right_comm x h₂ h₁]
  exact_mod_cast hC

lemma zi {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) :
    ∑ u : ZMod p × ZMod p, (‖zu p (fun x => f x * f (x + u.1)) u.2‖ ^ 2) ^ 2 =
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  have hpow : ∀ u : ZMod p × ZMod p,
      (‖zu p (fun x => f x * f (x + u.1)) u.2‖ ^ 2) ^ 2 =
        ‖zu p (fun x => f x * f (x + u.1)) u.2‖ ^ 4 := fun _ => by ring
  simp_rw [hpow]
  rw [Fintype.sum_prod_type]
  simp_rw [zf, ← mul_sum]
  congr 1
  calc ∑ h₃ : ZMod p, ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          (f x * f (x + h₃)) * (f (x + h₁) * f (x + h₁ + h₃)) *
          (f (x + h₂) * f (x + h₂ + h₃)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h₃))
      = ∑ x : ZMod p, ∑ h₃ : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          (f x * f (x + h₃)) * (f (x + h₁) * f (x + h₁ + h₃)) *
          (f (x + h₂) * f (x + h₂ + h₃)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h₃)) :=
        sum_comm
    _ = ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₃ : ZMod p, ∑ h₂ : ZMod p,
          (f x * f (x + h₃)) * (f (x + h₁) * f (x + h₁ + h₃)) *
          (f (x + h₂) * f (x + h₂ + h₃)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h₃)) := by
        refine sum_congr rfl fun _ _ => sum_comm
    _ = ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          (f x * f (x + h₃)) * (f (x + h₁) * f (x + h₁ + h₃)) *
          (f (x + h₂) * f (x + h₂ + h₃)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h₃)) := by
        refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
        refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
          sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma zo {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (Γ : Finset (ZMod p × ZMod p)) :
    (∑ u ∈ Γ, ‖zu p (fun x => f x * f (x + u.1)) u.2‖ ^ 2) ^ 2 ≤
      (p : ℝ) ^ 2 * ∑ u₁ ∈ Γ, ∑ u₂ ∈ Γ,
        ‖zu p (fun x => f x * f (x + (u₂ - u₁).1)) (u₂ - u₁).2‖ ^ 2 := by
  have hp : Fact p.Prime := inferInstance
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let W : ZMod p × ZMod p → ℝ := fun u => ‖zu p (fun x => f x * f (x + u.1)) u.2‖ ^ 2
  let B : ZMod p → ZMod p → ℂ := fun x d =>
    ∑ u ∈ Γ, ((f (x + u.1) * f (x + u.1 + d) : ℝ) : ℂ) * zv p (-(d * u.2))
  set S : ℝ := ∑ u ∈ Γ, W u
  have hS_nonneg : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hSC : (S : ℂ) = ∑ x : ZMod p, ∑ d : ZMod p, ((f x * f (x + d) : ℝ) : ℂ) * B x d := by
    calc (S : ℂ)
        = ∑ u ∈ Γ, ((W u : ℝ) : ℂ) := by simp [S]
      _ = ∑ u ∈ Γ, ∑ x : ZMod p, ∑ d : ZMod p,
            ((f x * f (x + u.1) * (f (x + d) * f (x + d + u.1)) : ℝ) : ℂ) * zv p (-(d * u.2)) := by
          refine sum_congr rfl fun u _ => zb _ u.2
      _ = ∑ x : ZMod p, ∑ u ∈ Γ, ∑ d : ZMod p,
            ((f x * f (x + u.1) * (f (x + d) * f (x + d + u.1)) : ℝ) : ℂ) * zv p (-(d * u.2)) :=
          sum_comm
      _ = ∑ x : ZMod p, ∑ d : ZMod p, ∑ u ∈ Γ,
            ((f x * f (x + u.1) * (f (x + d) * f (x + d + u.1)) : ℝ) : ℂ) * zv p (-(d * u.2)) := by
          refine sum_congr rfl fun _ _ => sum_comm
      _ = ∑ x : ZMod p, ∑ d : ZMod p, ((f x * f (x + d) : ℝ) : ℂ) * B x d := by
          refine sum_congr rfl fun x _ => sum_congr rfl fun d _ => ?_
          dsimp only [B]
          rw [mul_sum]
          refine sum_congr rfl fun u _ => ?_
          rw [add_right_comm x d u.1]
          push_cast; ring
  have hS_le : S ≤ ∑ x : ZMod p, ∑ d : ZMod p, ‖B x d‖ := by
    have hnormS : S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS_nonneg]
    rw [hnormS, hSC]
    calc ‖∑ x : ZMod p, ∑ d : ZMod p, ((f x * f (x + d) : ℝ) : ℂ) * B x d‖
        ≤ ∑ x : ZMod p, ‖∑ d : ZMod p, ((f x * f (x + d) : ℝ) : ℂ) * B x d‖ := norm_sum_le _ _
      _ ≤ ∑ x : ZMod p, ∑ d : ZMod p, ‖((f x * f (x + d) : ℝ) : ℂ) * B x d‖ :=
          sum_le_sum fun _ _ => norm_sum_le _ _
      _ ≤ ∑ x : ZMod p, ∑ d : ZMod p, ‖B x d‖ := by
          refine sum_le_sum fun x _ => sum_le_sum fun d _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have h1 : |f x| * |f (x + d)| ≤ 1 := by
            nlinarith only [hf x, hf (x + d), abs_nonneg (f x), abs_nonneg (f (x + d))]
          nlinarith only [h1, norm_nonneg (B x d)]
  have hcs : S ^ 2 ≤ (p : ℝ) ^ 2 * ∑ x : ZMod p, ∑ d : ZMod p, ‖B x d‖ ^ 2 := by
    have hprod := sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod p × ZMod p))
      (fun _ => (1 : ℝ)) (fun q => ‖B q.1 q.2‖)
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_prod,
      ZMod.card, nsmul_eq_mul, mul_one, Fintype.sum_prod_type] at hprod
    have hsq := pow_le_pow_left₀ hS_nonneg hS_le 2
    calc S ^ 2 ≤ (∑ x : ZMod p, ∑ d : ZMod p, ‖B x d‖) ^ 2 := hsq
      _ ≤ ((p * p : ℕ) : ℝ) * ∑ x : ZMod p, ∑ d : ZMod p, ‖B x d‖ ^ 2 := hprod
      _ = (p : ℝ) ^ 2 * ∑ x : ZMod p, ∑ d : ZMod p, ‖B x d‖ ^ 2 := by push_cast; ring
  have hB_eq : ∑ x : ZMod p, ∑ d : ZMod p, ‖B x d‖ ^ 2 = ∑ u₁ ∈ Γ, ∑ u₂ ∈ Γ, W (u₂ - u₁) := by
    have hC : ((∑ x : ZMod p, ∑ d : ZMod p, ‖B x d‖ ^ 2 : ℝ) : ℂ) =
        ((∑ u₁ ∈ Γ, ∑ u₂ ∈ Γ, W (u₂ - u₁) : ℝ) : ℂ) := by
      have hexp : ∀ x d : ZMod p, ((‖B x d‖ ^ 2 : ℝ) : ℂ) =
          ∑ u₁ ∈ Γ, ∑ u₂ ∈ Γ,
            ((f (x + u₁.1) * f (x + u₁.1 + d) * f (x + u₂.1) * f (x + u₂.1 + d) : ℝ) : ℂ) *
              zv p (d * (u₂.2 - u₁.2)) := by
        intro x d
        have hmul : ((‖B x d‖ ^ 2 : ℝ) : ℂ) = B x d * starRingEnd ℂ (B x d) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hmul]
        dsimp only [B]
        rw [map_sum, sum_mul]
        refine sum_congr rfl fun u₁ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun u₂ _ => ?_
        rw [map_mul, Complex.conj_ofReal, zs]
        have heq : zv p (-(d * u₁.2)) * zv p (-(-(d * u₂.2))) = zv p (d * (u₂.2 - u₁.2)) := by
          rw [← zt]
          congr 1; ring
        calc ((f (x + u₁.1) * f (x + u₁.1 + d) : ℝ) : ℂ) * zv p (-(d * u₁.2)) *
              (((f (x + u₂.1) * f (x + u₂.1 + d) : ℝ) : ℂ) * zv p (-(-(d * u₂.2))))
            = (((f (x + u₁.1) * f (x + u₁.1 + d) : ℝ) : ℂ) *
                ((f (x + u₂.1) * f (x + u₂.1 + d) : ℝ) : ℂ)) *
                (zv p (-(d * u₁.2)) * zv p (-(-(d * u₂.2)))) := by ring
          _ = ((f (x + u₁.1) * f (x + u₁.1 + d) * f (x + u₂.1) * f (x + u₂.1 + d) : ℝ) : ℂ) *
                zv p (d * (u₂.2 - u₁.2)) := by rw [heq]; push_cast; ring
      simp_rw [Complex.ofReal_sum, hexp]
      calc ∑ x : ZMod p, ∑ d : ZMod p, ∑ u₁ ∈ Γ, ∑ u₂ ∈ Γ,
              ((f (x + u₁.1) * f (x + u₁.1 + d) * f (x + u₂.1) * f (x + u₂.1 + d) : ℝ) : ℂ) *
                zv p (d * (u₂.2 - u₁.2))
          = ∑ x : ZMod p, ∑ u₁ ∈ Γ, ∑ d : ZMod p, ∑ u₂ ∈ Γ,
              ((f (x + u₁.1) * f (x + u₁.1 + d) * f (x + u₂.1) * f (x + u₂.1 + d) : ℝ) : ℂ) *
                zv p (d * (u₂.2 - u₁.2)) := by
            refine sum_congr rfl fun _ _ => sum_comm
        _ = ∑ u₁ ∈ Γ, ∑ x : ZMod p, ∑ d : ZMod p, ∑ u₂ ∈ Γ,
              ((f (x + u₁.1) * f (x + u₁.1 + d) * f (x + u₂.1) * f (x + u₂.1 + d) : ℝ) : ℂ) *
                zv p (d * (u₂.2 - u₁.2)) := sum_comm
        _ = ∑ u₁ ∈ Γ, ∑ x : ZMod p, ∑ u₂ ∈ Γ, ∑ d : ZMod p,
              ((f (x + u₁.1) * f (x + u₁.1 + d) * f (x + u₂.1) * f (x + u₂.1 + d) : ℝ) : ℂ) *
                zv p (d * (u₂.2 - u₁.2)) := by
            refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
        _ = ∑ u₁ ∈ Γ, ∑ u₂ ∈ Γ, ∑ x : ZMod p, ∑ d : ZMod p,
              ((f (x + u₁.1) * f (x + u₁.1 + d) * f (x + u₂.1) * f (x + u₂.1 + d) : ℝ) : ℂ) *
                zv p (d * (u₂.2 - u₁.2)) := by
            refine sum_congr rfl fun _ _ => sum_comm
        _ = ∑ u₁ ∈ Γ, ∑ u₂ ∈ Γ, ((W (u₂ - u₁) : ℝ) : ℂ) := by
            refine sum_congr rfl fun u₁ _ => sum_congr rfl fun u₂ _ => ?_
            rw [zc]
            calc ∑ x : ZMod p, ∑ d : ZMod p,
                    ((f (x + u₁.1) * f (x + u₁.1 + d) * f (x + u₂.1) * f (x + u₂.1 + d) : ℝ) : ℂ) *
                      zv p (d * (u₂.2 - u₁.2))
                = ∑ y : ZMod p, ∑ d : ZMod p,
                    ((f (y - u₁.1 + u₁.1) * f (y - u₁.1 + u₁.1 + d) *
                      f (y - u₁.1 + u₂.1) * f (y - u₁.1 + u₂.1 + d) : ℝ) : ℂ) *
                      zv p (d * (u₂.2 - u₁.2)) :=
                  (Fintype.sum_equiv (Equiv.subRight u₁.1) _ _ fun _ => rfl).symm
              _ = ∑ y : ZMod p, ∑ d : ZMod p,
                    ((f y * f (y + (u₂ - u₁).1) * (f (y + d) * f (y + d + (u₂ - u₁).1)) : ℝ) : ℂ) *
                      zv p (d * (u₂ - u₁).2) := by
                  refine sum_congr rfl fun y _ => sum_congr rfl fun d _ => ?_
                  have k1 : y - u₁.1 + u₁.1 = y := by ring
                  have k2 : y - u₁.1 + u₂.1 = y + (u₂ - u₁).1 := by simp [Prod.fst_sub]; ring
                  rw [k1, k2, add_right_comm y (u₂ - u₁).1 d]
                  have k4 : (u₂ - u₁).2 = u₂.2 - u₁.2 := rfl
                  rw [k4]
                  congr 1; push_cast; ring
    exact_mod_cast hC
  rw [hB_eq] at hcs
  exact hcs

lemma zj {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Γ : Finset G) :
    ∑ v : G, (((Γ ×ˢ Γ).filter (fun q => q.2 - q.1 = v)).card : ℕ) ^ 2 =
      (((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
  let Esub : Finset ((G × G) × (G × G)) :=
    ((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.2 - q.1.1 = q.2.2 - q.2.1)
  have hfib : Esub.card = ∑ v : G, (Esub.filter (fun q => q.1.2 - q.1.1 = v)).card :=
    card_eq_sum_card_fiberwise (f := fun q => q.1.2 - q.1.1) (s := Esub)
      (t := univ) (fun _ _ => mem_univ _)
  have hfib_eq : ∀ v : G,
      (Esub.filter (fun q => q.1.2 - q.1.1 = v)).card =
        (((Γ ×ˢ Γ).filter (fun q => q.2 - q.1 = v)).card) ^ 2 := by
    intro v
    have hset : Esub.filter (fun q => q.1.2 - q.1.1 = v) =
        ((Γ ×ˢ Γ).filter (fun q => q.2 - q.1 = v)) ×ˢ
          ((Γ ×ˢ Γ).filter (fun q => q.2 - q.1 = v)) := by
      ext ⟨a, b⟩
      simp only [Esub, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hav⟩
        exact ⟨⟨ha, hav⟩, ⟨hb, hab.symm.trans hav⟩⟩
      · rintro ⟨⟨ha, hav⟩, ⟨hb, hbv⟩⟩
        exact ⟨⟨⟨ha, hb⟩, hav.trans hbv.symm⟩, hav⟩
    rw [hset, card_product, sq]
  have hsum_eq : ∑ v : G, (((Γ ×ˢ Γ).filter (fun q => q.2 - q.1 = v)).card : ℕ) ^ 2 = Esub.card := by
    rw [hfib]
    exact sum_congr rfl fun v _ => (hfib_eq v).symm
  rw [hsum_eq]
  refine card_bij (fun q _ => ((q.1.2, q.2.1), (q.1.1, q.2.2))) ?_ ?_ ?_
  · intro q hq
    simp only [Esub, mem_filter, mem_product] at hq ⊢
    rcases hq with ⟨⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩, hsub⟩
    refine ⟨⟨⟨h12, h21⟩, ⟨h11, h22⟩⟩, ?_⟩
    have := congrArg (fun z => z + q.1.1 + q.2.1) hsub
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
  · intro q₁ _ q₂ _ h
    rcases q₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
    rcases q₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rfl
  · intro r hr
    rcases r with ⟨⟨b, c⟩, ⟨a, d⟩⟩
    simp only [mem_filter, mem_product] at hr
    rcases hr with ⟨⟨⟨hb, hc⟩, ⟨ha, hd⟩⟩, hadd⟩
    refine ⟨((a, b), (c, d)), ?_, rfl⟩
    simp only [Esub, mem_filter, mem_product]
    refine ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, ?_⟩
    have := congrArg (fun z => z - a - c) hadd
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this

lemma zg {p : ℕ} [Fact p.Prime]
    (W : ZMod p × ZMod p → ℝ)
    (hW_nonneg : ∀ u, 0 ≤ W u)
    (hW_slice : ∀ h : ZMod p, ∑ ξ : ZMod p, W (h, ξ) ≤ (p : ℝ) ^ 2)
    (Γ : Finset (ZMod p × ZMod p)) {η : ℝ} (hη : 0 < η)
    (hspec : ∀ u ∈ Γ, (η / 2) * (p : ℝ) ^ 2 ≤ W u) (h : ZMod p) :
    ((Γ.filter (fun u => u.1 = h)).card : ℝ) ≤ 2 / η := by
  have hp : Fact p.Prime := inferInstance
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  let Fh : Finset (ZMod p × ZMod p) := Γ.filter (fun u => u.1 = h)
  have hFh_sub : Fh ⊆ (univ : Finset (ZMod p)).image (fun ξ => (h, ξ)) := by
    intro u hu
    have hu1 : u.1 = h := (mem_filter.1 hu).2
    exact mem_image.2 ⟨u.2, mem_univ _, by ext <;> simp [hu1]⟩
  have hsum_img : ∑ u ∈ (univ : Finset (ZMod p)).image (fun ξ => (h, ξ)), W u =
      ∑ ξ : ZMod p, W (h, ξ) := by
    rw [sum_image]
    intro a _ b _ hab
    exact (Prod.mk.inj hab).2
  have hlow : (Fh.card : ℝ) * ((η / 2) * (p : ℝ) ^ 2) ≤ (p : ℝ) ^ 2 := by
    calc (Fh.card : ℝ) * ((η / 2) * (p : ℝ) ^ 2)
        = ∑ _u ∈ Fh, ((η / 2) * (p : ℝ) ^ 2) := by simp
      _ ≤ ∑ u ∈ Fh, W u := sum_le_sum fun u hu => hspec u (mem_filter.1 hu).1
      _ ≤ ∑ u ∈ (univ : Finset (ZMod p)).image (fun ξ => (h, ξ)), W u :=
          sum_le_sum_of_subset_of_nonneg hFh_sub fun _ _ _ => hW_nonneg _
      _ = ∑ ξ : ZMod p, W (h, ξ) := hsum_img
      _ ≤ (p : ℝ) ^ 2 := hW_slice h
  rw [le_div_iff₀ hη]
  have hmul := mul_le_mul_of_nonneg_right hlow (show (0 : ℝ) ≤ 2 / (p : ℝ) ^ 2 by positivity)
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hlhs : (Fh.card : ℝ) * ((η / 2) * (p : ℝ) ^ 2) * (2 / (p : ℝ) ^ 2) = (Fh.card : ℝ) * η := by
    field_simp
  have hrhs : (p : ℝ) ^ 2 * (2 / (p : ℝ) ^ 2) = 2 := by field_simp
  rw [hlhs, hrhs] at hmul
  exact hmul

lemma zd {p : ℕ} [Fact p.Prime]
    (W : ZMod p × ZMod p → ℝ)
    (hW_nonneg : ∀ u, 0 ≤ W u)
    (hW_le : ∀ u, W u ≤ (p : ℝ) ^ 2)
    (hW_sum : ∑ u : ZMod p × ZMod p, W u ≤ (p : ℝ) ^ 3)
    {η : ℝ} (hη : 0 < η)
    (hW2_ge : η * (p : ℝ) ^ 5 ≤ ∑ u : ZMod p × ZMod p, (W u) ^ 2)
    (Γ : Finset (ZMod p × ZMod p))
    (hΓ_compl : ∀ u ∈ Γᶜ, W u ≤ (η / 2) * (p : ℝ) ^ 2) :
    (η / 2) * (p : ℝ) ^ 3 ≤ ∑ u ∈ Γ, W u ∧ (η / 2) * (p : ℝ) ≤ (Γ.card : ℝ) := by
  have hp : Fact p.Prime := inferInstance
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have htail : ∑ u ∈ Γᶜ, (W u) ^ 2 ≤ (η / 2) * (p : ℝ) ^ 5 := by
    calc ∑ u ∈ Γᶜ, (W u) ^ 2
        ≤ ∑ u ∈ Γᶜ, ((η / 2) * (p : ℝ) ^ 2) * W u :=
          sum_le_sum fun u hu => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hΓ_compl u hu) (hW_nonneg u)
      _ = ((η / 2) * (p : ℝ) ^ 2) * ∑ u ∈ Γᶜ, W u := (mul_sum _ _ _).symm
      _ ≤ ((η / 2) * (p : ℝ) ^ 2) * ∑ u : ZMod p × ZMod p, W u := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hW_nonneg _
      _ ≤ ((η / 2) * (p : ℝ) ^ 2) * (p : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hW_sum (by positivity)
      _ = (η / 2) * (p : ℝ) ^ 5 := by ring
  have hΓ_W2 : (η / 2) * (p : ℝ) ^ 5 ≤ ∑ u ∈ Γ, (W u) ^ 2 := by
    have hsplit : ∑ u ∈ Γ, (W u) ^ 2 + ∑ u ∈ Γᶜ, (W u) ^ 2 = ∑ u : ZMod p × ZMod p, (W u) ^ 2 :=
      sum_add_sum_compl Γ (fun u => (W u) ^ 2)
    linarith
  set S : ℝ := ∑ u ∈ Γ, W u
  have hS_lo : (η / 2) * (p : ℝ) ^ 3 ≤ S := by
    have h1 : ∑ u ∈ Γ, (W u) ^ 2 ≤ (p : ℝ) ^ 2 * S := by
      calc ∑ u ∈ Γ, (W u) ^ 2
          ≤ ∑ u ∈ Γ, (p : ℝ) ^ 2 * W u :=
            sum_le_sum fun u _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hW_le u) (hW_nonneg u)
        _ = (p : ℝ) ^ 2 * S := (mul_sum _ _ _).symm
    have h2 : (p : ℝ) ^ 2 * ((η / 2) * (p : ℝ) ^ 3) ≤ (p : ℝ) ^ 2 * S := by
      calc (p : ℝ) ^ 2 * ((η / 2) * (p : ℝ) ^ 3) = (η / 2) * (p : ℝ) ^ 5 := by ring
        _ ≤ ∑ u ∈ Γ, (W u) ^ 2 := hΓ_W2
        _ ≤ (p : ℝ) ^ 2 * S := h1
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hcard_lo : (η / 2) * (p : ℝ) ≤ (Γ.card : ℝ) := by
    have h1 : S ≤ (p : ℝ) ^ 2 * (Γ.card : ℝ) := by
      calc S ≤ ∑ _u ∈ Γ, (p : ℝ) ^ 2 := sum_le_sum fun u _ => hW_le u
        _ = (p : ℝ) ^ 2 * (Γ.card : ℝ) := by simp [mul_comm]
    have h2 : (p : ℝ) ^ 2 * ((η / 2) * (p : ℝ)) ≤ (p : ℝ) ^ 2 * (Γ.card : ℝ) := by
      calc (p : ℝ) ^ 2 * ((η / 2) * (p : ℝ)) = (η / 2) * (p : ℝ) ^ 3 := by ring
        _ ≤ S := hS_lo
        _ ≤ (p : ℝ) ^ 2 * (Γ.card : ℝ) := h1
    exact le_of_mul_le_mul_left h2 (by positivity)
  exact ⟨hS_lo, hcard_lo⟩

lemma zh {p : ℕ} [Fact p.Prime]
    (W : ZMod p × ZMod p → ℝ)
    (Γ : Finset (ZMod p × ZMod p)) {η : ℝ} (hη : 0 < η)
    (hS_lo : (η / 2) * (p : ℝ) ^ 3 ≤ ∑ u ∈ Γ, W u)
    (hcs1_in : (∑ u ∈ Γ, W u) ^ 2 ≤ (p : ℝ) ^ 2 * ∑ u₁ ∈ Γ, ∑ u₂ ∈ Γ, W (u₂ - u₁))
    (hW2_le : ∑ u : ZMod p × ZMod p, (W u) ^ 2 ≤ (p : ℝ) ^ 5) :
    (η ^ 4 / 16) * (p : ℝ) ^ 3 ≤
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
  have hp : Fact p.Prime := inferInstance
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  set S : ℝ := ∑ u ∈ Γ, W u
  let r : ZMod p × ZMod p → ℕ := fun v => ((Γ ×ˢ Γ).filter (fun q => q.2 - q.1 = v)).card
  have hgroup : ∑ u₁ ∈ Γ, ∑ u₂ ∈ Γ, W (u₂ - u₁) = ∑ v : ZMod p × ZMod p, (r v : ℝ) * W v := by
    rw [← sum_product']
    have hfib_sum := sum_fiberwise_of_maps_to
      (s := Γ ×ˢ Γ) (t := (univ : Finset (ZMod p × ZMod p)))
      (g := fun q => q.2 - q.1) (f := fun q => W (q.2 - q.1))
      (fun _ _ => mem_univ _)
    rw [← hfib_sum]
    refine sum_congr rfl fun v _ => ?_
    have hcongr : ∑ q ∈ (Γ ×ˢ Γ).filter (fun q => q.2 - q.1 = v), W (q.2 - q.1) =
        ∑ _q ∈ (Γ ×ˢ Γ).filter (fun q => q.2 - q.1 = v), W v :=
      sum_congr rfl fun q hq => by rw [(mem_filter.1 hq).2]
    rw [hcongr]
    simp [r]
  have hcs1 : S ^ 2 ≤ (p : ℝ) ^ 2 * ∑ v : ZMod p × ZMod p, (r v : ℝ) * W v := by
    rw [← hgroup]
    exact hcs1_in
  have hcs2 : S ^ 4 ≤ (p : ℝ) ^ 9 *
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
    have hsq := pow_le_pow_left₀ (sq_nonneg S) hcs1 2
    have hprod := sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod p × ZMod p))
      (fun v => (r v : ℝ)) W
    have hE_eq : ∑ v : ZMod p × ZMod p, (r v : ℝ) ^ 2 =
        ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
      exact_mod_cast zj Γ
    have hr2_nonneg : 0 ≤ ∑ v : ZMod p × ZMod p, (r v : ℝ) ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    calc S ^ 4 = (S ^ 2) ^ 2 := by ring
      _ ≤ ((p : ℝ) ^ 2 * ∑ v : ZMod p × ZMod p, (r v : ℝ) * W v) ^ 2 := hsq
      _ = (p : ℝ) ^ 4 * (∑ v : ZMod p × ZMod p, (r v : ℝ) * W v) ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 4 * ((∑ v : ZMod p × ZMod p, (r v : ℝ) ^ 2) *
            (∑ v : ZMod p × ZMod p, (W v) ^ 2)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ (p : ℝ) ^ 4 * ((∑ v : ZMod p × ZMod p, (r v : ℝ) ^ 2) * (p : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW2_le hr2_nonneg) (by positivity)
      _ = (p : ℝ) ^ 9 * (∑ v : ZMod p × ZMod p, (r v : ℝ) ^ 2) := by ring
      _ = (p : ℝ) ^ 9 *
            ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
          rw [hE_eq]
  have hlow : ((η / 2) * (p : ℝ) ^ 3) ^ 4 ≤ S ^ 4 :=
    pow_le_pow_left₀ (by positivity) hS_lo 4
  have h9 : (p : ℝ) ^ 9 * ((η ^ 4 / 16) * (p : ℝ) ^ 3) ≤
      (p : ℝ) ^ 9 *
        ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
    calc (p : ℝ) ^ 9 * ((η ^ 4 / 16) * (p : ℝ) ^ 3)
        = ((η / 2) * (p : ℝ) ^ 3) ^ 4 := by ring
      _ ≤ S ^ 4 := hlow
      _ ≤ _ := hcs2
  exact le_of_mul_le_mul_left h9 (by positivity)

theorem za :
    ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (η : ℝ),
      (∀ x, |f x| ≤ 1) → 0 < η →
      η * (p : ℝ) ^ 4 ≤
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) →
      ∃ Γ : Finset (ZMod p × ZMod p),
        (∀ u ∈ Γ, (η / 2) * (p : ℝ) ^ 2 ≤
          ‖∑ x : ZMod p, ((f x * f (x + u.1) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * u.2).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
        (∀ h : ZMod p, ((Γ.filter (fun u => u.1 = h)).card : ℝ) ≤ 2 / η) ∧
        (η / 2) * (p : ℝ) ≤ (Γ.card : ℝ) ∧
        (η ^ 4 / 16) * (p : ℝ) ^ 3 ≤
          ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
            (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
  intro p hp f η hf hη hU3
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  let W : ZMod p × ZMod p → ℝ := fun u => ‖zu p (fun x => f x * f (x + u.1)) u.2‖ ^ 2
  have hW_eq : ∀ u : ZMod p × ZMod p, W u =
      ‖∑ x : ZMod p, ((f x * f (x + u.1) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * u.2).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 :=
    fun _ => rfl
  have hΔ_bdd : ∀ h x : ZMod p, |f x * f (x + h)| ≤ 1 := fun h x => by
    rw [abs_mul]; nlinarith only [hf x, hf (x + h), abs_nonneg (f x), abs_nonneg (f (x + h))]
  have hW_nonneg : ∀ u, 0 ≤ W u := fun _ => sq_nonneg _
  have hW_le : ∀ u, W u ≤ (p : ℝ) ^ 2 := fun u => by
    dsimp only [W]
    exact zm (hΔ_bdd u.1) u.2
  have hW_slice : ∀ h : ZMod p, ∑ ξ : ZMod p, W (h, ξ) ≤ (p : ℝ) ^ 2 := fun h => by
    dsimp only [W]
    exact zk (hΔ_bdd h)
  have hW_sum : ∑ u : ZMod p × ZMod p, W u ≤ (p : ℝ) ^ 3 := by
    rw [Fintype.sum_prod_type]
    calc ∑ h : ZMod p, ∑ ξ : ZMod p, W (h, ξ)
        ≤ ∑ _h : ZMod p, (p : ℝ) ^ 2 := sum_le_sum fun h _ => hW_slice h
      _ = (p : ℝ) ^ 3 := by simp [ZMod.card]; ring
  have hW2_sum_le : ∑ u : ZMod p × ZMod p, (W u) ^ 2 ≤ (p : ℝ) ^ 5 := by
    calc ∑ u : ZMod p × ZMod p, (W u) ^ 2
        ≤ ∑ u : ZMod p × ZMod p, (p : ℝ) ^ 2 * W u :=
          sum_le_sum fun u _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hW_le u) (hW_nonneg u)
      _ = (p : ℝ) ^ 2 * ∑ u : ZMod p × ZMod p, W u := (mul_sum _ _ _).symm
      _ ≤ (p : ℝ) ^ 2 * (p : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hW_sum (sq_nonneg _)
      _ = (p : ℝ) ^ 5 := by ring
  have hW2_sum_ge : η * (p : ℝ) ^ 5 ≤ ∑ u : ZMod p × ZMod p, (W u) ^ 2 := by
    dsimp only [W]
    rw [zi f]
    calc η * (p : ℝ) ^ 5 = (p : ℝ) * (η * (p : ℝ) ^ 4) := by ring
      _ ≤ (p : ℝ) * _ := mul_le_mul_of_nonneg_left hU3 hp_pos.le
  let Γ : Finset (ZMod p × ZMod p) :=
    @filter _ (fun u => (η / 2) * (p : ℝ) ^ 2 ≤ W u) (Classical.decPred _) univ
  have hspec : ∀ u ∈ Γ, (η / 2) * (p : ℝ) ^ 2 ≤ W u := fun u hu => (mem_filter.1 hu).2
  have hcompl : ∀ u ∈ Γᶜ, W u ≤ (η / 2) * (p : ℝ) ^ 2 := by
    intro u hu
    apply le_of_not_ge
    intro hle
    exact (mem_compl.1 hu) (mem_filter.2 ⟨mem_univ _, hle⟩)
  have hfib : ∀ h : ZMod p, ((Γ.filter (fun u => u.1 = h)).card : ℝ) ≤ 2 / η :=
    zg W hW_nonneg hW_slice Γ hη hspec
  obtain ⟨hS_lo, hcard_lo⟩ :=
    zd W hW_nonneg hW_le hW_sum hη hW2_sum_ge Γ hcompl
  have hcs1_W : (∑ u ∈ Γ, W u) ^ 2 ≤ (p : ℝ) ^ 2 * ∑ u₁ ∈ Γ, ∑ u₂ ∈ Γ, W (u₂ - u₁) := by
    dsimp only [W]
    exact zo f hf Γ
  have hE_lo := zh W Γ hη hS_lo hcs1_W hW2_sum_le
  refine ⟨Γ, ?_, hfib, hcard_lo, hE_lo⟩
  intro u hu
  rw [← hW_eq u]
  exact hspec u hu

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  za
