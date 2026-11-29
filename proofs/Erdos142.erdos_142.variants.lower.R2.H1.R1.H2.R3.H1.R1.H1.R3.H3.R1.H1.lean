import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1_H1_R3_H3_R1
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_up_76607_h1_142

open Finset
open scoped BigOperators Classical

private noncomputable def e (p : ℕ) (z : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((z.val : ℕ) : ℂ) / (p : ℂ))

private lemma e_zero (p : ℕ) [Fact p.Prime] : e p 0 = 1 := by
  simp [e]

private lemma e_add {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    e p (a + b) = e p a * e p b := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hval : (a + b).val + p * ((a.val + b.val) / p) = a.val + b.val := by
    rw [ZMod.val_add]; exact Nat.mod_add_div (a.val + b.val) p
  have hcast : ((a.val : ℂ) + (b.val : ℂ)) =
      ((a + b).val : ℂ) + (p : ℂ) * (((a.val + b.val) / p : ℕ) : ℂ) := by
    exact_mod_cast hval.symm
  unfold e
  rw [← Complex.exp_add]
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (p : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (b.val : ℂ) / (p : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((a + b).val : ℂ) / (p : ℂ) +
        ((((a.val + b.val) / p : ℕ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have h1 :
        2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (p : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (b.val : ℂ) / (p : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) + (b.val : ℂ)) / (p : ℂ) := by ring
    have hq : ((((a.val + b.val) / p : ℕ) : ℤ) : ℂ) = (((a.val + b.val) / p : ℕ) : ℂ) :=
      Int.cast_natCast ((a.val + b.val) / p)
    rw [h1, hcast, hq]
    field_simp [hp0]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma norm_e {p : ℕ} [Fact p.Prime] (a : ZMod p) : ‖e p a‖ = 1 := by
  unfold e
  have h : 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (p : ℂ) =
      ((2 * Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h]; exact Complex.norm_exp_ofReal_mul_I _

private lemma ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma e_neg {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    e p (-a) = starRingEnd ℂ (e p a) := by
  have h1 : e p a * e p (-a) = 1 := by rw [← e_add, add_neg_cancel, e_zero]
  have h2 : e p a * starRingEnd ℂ (e p a) = 1 := by
    rw [← ofReal_norm_sq, norm_e, one_pow, Complex.ofReal_one]
  have hne : e p a ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma e_sub {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    e p (a - b) = e p a * starRingEnd ℂ (e p b) := by
  rw [sub_eq_add_neg, e_add, e_neg]

private lemma e_ne_one {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) : e p a ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun hz => ha ((ZMod.val_eq_zero a).mp hz)
  have ha_lt : a.val < p := ZMod.val_lt a
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hmul : (2 * (Real.pi : ℂ) * Complex.I) * ((a.val : ℂ) / (p : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by
    calc (2 * (Real.pi : ℂ) * Complex.I) * ((a.val : ℂ) / (p : ℂ))
        = 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (p : ℂ) := by ring
      _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
      _ = (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by ring
  have hdiv : (a.val : ℂ) / (p : ℂ) = (n : ℂ) := mul_left_cancel₀ h2piI hmul
  have hre : (a.val : ℝ) / (p : ℝ) = (n : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.ofReal_intCast]
    exact hdiv
  have hlt1 : (n : ℝ) < 1 := by rw [← hre, div_lt_one hp_pos]; exact_mod_cast ha_lt
  have hgt0 : (0 : ℝ) < (n : ℝ) := by rw [← hre]; exact div_pos (by exact_mod_cast ha_pos) hp_pos
  have h1 : (0 : ℤ) < n := by exact_mod_cast hgt0
  have h2 : n < (1 : ℤ) := by exact_mod_cast hlt1
  omega

private lemma sum_e {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    ∑ x : ZMod p, e p (x * c) = if c = 0 then (p : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc; simp [e_zero, ZMod.card]
  · rw [if_neg hc]
    have hshift : e p c * ∑ x : ZMod p, e p (x * c) = ∑ x : ZMod p, e p (x * c) := by
      rw [Finset.mul_sum]
      have h1 : ∑ x : ZMod p, e p c * e p (x * c) = ∑ x : ZMod p, e p ((x + 1) * c) := by
        apply Finset.sum_congr rfl; intro x _; rw [← e_add]; congr 1; ring
      rw [h1]; exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun x => e p (x * c))
    have hsub : (e p c - 1) * ∑ x : ZMod p, e p (x * c) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (e_ne_one hc))

theorem solution_aux : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1_H1_R3_H3_R1.H1 := by
  intro p _ ξ
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let F : ZMod p → ZMod p → ℂ := fun r s => ∑ h : ZMod p, e p (r * h + s * ξ h)
  let E_fin := (Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
    (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧ ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)
  -- 1. L4 identity: ∑ r, ∑ s, (‖F r s‖^2)^2 = p^2 * E_fin.card
  have hL4 : ∑ r : ZMod p, ∑ s : ZMod p, (‖F r s‖ ^ 2) ^ 2 = (p : ℝ) ^ 2 * (E_fin.card : ℝ) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [Complex.ofReal_pow (p : ℝ) 2]
    simp_rw [Complex.ofReal_pow (‖F _ _‖ ^ 2) 2]
    have hterm : ∀ r s : ZMod p,
        ((‖F r s‖ ^ 2 : ℝ) : ℂ) ^ 2 =
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p,
          e p (r * (h₁ + h₂ - h₃ - h₄)) * e p (s * (ξ h₁ + ξ h₂ - ξ h₃ - ξ h₄)) := by
      intro r s
      rw [sq, ofReal_norm_sq]; dsimp only [F]; rw [map_sum]
      have h1 : (∑ h₁ : ZMod p, e p (r * h₁ + s * ξ h₁)) *
          (∑ h₃ : ZMod p, starRingEnd ℂ (e p (r * h₃ + s * ξ h₃))) *
          ((∑ h₂ : ZMod p, e p (r * h₂ + s * ξ h₂)) *
            (∑ h₄ : ZMod p, starRingEnd ℂ (e p (r * h₄ + s * ξ h₄)))) =
          ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p,
            e p (r * h₁ + s * ξ h₁) * e p (r * h₂ + s * ξ h₂) *
              starRingEnd ℂ (e p (r * h₃ + s * ξ h₃)) *
              starRingEnd ℂ (e p (r * h₄ + s * ξ h₄)) := by
        have hreord :
            (∑ h₁ : ZMod p, e p (r * h₁ + s * ξ h₁)) *
              (∑ h₃ : ZMod p, starRingEnd ℂ (e p (r * h₃ + s * ξ h₃))) *
              ((∑ h₂ : ZMod p, e p (r * h₂ + s * ξ h₂)) *
                (∑ h₄ : ZMod p, starRingEnd ℂ (e p (r * h₄ + s * ξ h₄)))) =
            (∑ h₁ : ZMod p, e p (r * h₁ + s * ξ h₁)) *
              ((∑ h₂ : ZMod p, e p (r * h₂ + s * ξ h₂)) *
                ((∑ h₃ : ZMod p, starRingEnd ℂ (e p (r * h₃ + s * ξ h₃))) *
                  (∑ h₄ : ZMod p, starRingEnd ℂ (e p (r * h₄ + s * ξ h₄))))) := by ring
        rw [hreord]
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro h₁ _
        rw [Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro h₂ _
        rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro h₃ _
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro h₄ _
        ring
      rw [h1]
      apply Finset.sum_congr rfl; intro h₁ _
      apply Finset.sum_congr rfl; intro h₂ _
      apply Finset.sum_congr rfl; intro h₃ _
      apply Finset.sum_congr rfl; intro h₄ _
      rw [← e_add, ← e_sub, ← e_sub, ← e_add]
      congr 1; ring
    simp_rw [hterm]
    -- Move r, s inside h₁, h₂, h₃, h₄
    have hswap : ∀ g : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ℂ,
        (∑ r : ZMod p, ∑ s : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p,
          g r s h₁ h₂ h₃ h₄) =
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p,
          ∑ r : ZMod p, ∑ s : ZMod p, g r s h₁ h₂ h₃ h₄ := by
      intro g
      rw [Finset.sum_comm]
      trans ∑ s, ∑ h₁, ∑ h₂, ∑ h₃, ∑ h₄, ∑ r, g r s h₁ h₂ h₃ h₄
      · apply Finset.sum_congr rfl; intro s _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro h₁ _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro h₂ _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro h₃ _
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro h₁ _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro h₂ _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro h₃ _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro h₄ _
      rw [Finset.sum_comm]
    rw [hswap]
    have hinner : ∀ h₁ h₂ h₃ h₄ : ZMod p,
        (∑ r : ZMod p, ∑ s : ZMod p,
          e p (r * (h₁ + h₂ - h₃ - h₄)) * e p (s * (ξ h₁ + ξ h₂ - ξ h₃ - ξ h₄))) =
        if h₁ + h₂ = h₃ + h₄ ∧ ξ h₁ + ξ h₂ = ξ h₃ + ξ h₄ then (p : ℂ) ^ 2 else 0 := by
      intro h₁ h₂ h₃ h₄
      rw [← Finset.sum_mul_sum, sum_e, sum_e]
      have hiff1 : h₁ + h₂ - h₃ - h₄ = 0 ↔ h₁ + h₂ = h₃ + h₄ := by
        constructor <;> intro h <;> linear_combination h
      have hiff2 : ξ h₁ + ξ h₂ - ξ h₃ - ξ h₄ = 0 ↔ ξ h₁ + ξ h₂ = ξ h₃ + ξ h₄ := by
        constructor <;> intro h <;> linear_combination h
      simp only [hiff1, hiff2]
      by_cases hA : h₁ + h₂ = h₃ + h₄ <;> by_cases hB : ξ h₁ + ξ h₂ = ξ h₃ + ξ h₄ <;>
        simp [hA, hB, sq]
    simp_rw [hinner]
    have hE : (E_fin.card : ℂ) = ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p,
        if h₁ + h₂ = h₃ + h₄ ∧ ξ h₁ + ξ h₂ = ξ h₃ + ξ h₄ then (1 : ℂ) else 0 := by
      have hnat : E_fin.card = ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p,
          if h₁ + h₂ = h₃ + h₄ ∧ ξ h₁ + ξ h₂ = ξ h₃ + ξ h₄ then 1 else 0 := by
        rw [show E_fin.card = ∑ q : ZMod p × ZMod p × ZMod p × ZMod p,
            if q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧ ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2 then 1 else 0
            by rw [Finset.card_filter]]
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro h₁ _
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro h₂ _
        rw [Fintype.sum_prod_type]
      exact_mod_cast hnat
    rw [hE, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro h₁ _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro h₂ _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro h₃ _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro h₄ _
    split_ifs <;> simp
  -- 2. L2 identity: ∑ r, ∑ s, ‖F r s‖^2 = p^3
  have hL2 : ∑ r : ZMod p, ∑ s : ZMod p, ‖F r s‖ ^ 2 = (p : ℝ) ^ 3 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_natCast]
    rw [Complex.ofReal_pow (p : ℝ) 3]
    have h1 : ∀ r s : ZMod p, ((‖F r s‖ ^ 2 : ℝ) : ℂ) =
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, e p (r * (h₁ - h₂)) * e p (s * (ξ h₁ - ξ h₂)) := by
      intro r s
      rw [ofReal_norm_sq]; dsimp only [F]; rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro h₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro h₂ _
      rw [← e_sub, ← e_add]; congr 1; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    trans ∑ s, ∑ h₁, ∑ h₂, ∑ r, e p (r * (h₁ - h₂)) * e p (s * (ξ h₁ - ξ h₂))
    · apply Finset.sum_congr rfl; intro s _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro h₁ _; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    trans ∑ h₁, ∑ h₂, ∑ r, ∑ s, e p (r * (h₁ - h₂)) * e p (s * (ξ h₁ - ξ h₂))
    · apply Finset.sum_congr rfl; intro h₁ _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro h₂ _; rw [Finset.sum_comm]
    have h2 : ∀ h₁ h₂ : ZMod p,
        (∑ r : ZMod p, ∑ s : ZMod p, e p (r * (h₁ - h₂)) * e p (s * (ξ h₁ - ξ h₂))) =
        if h₁ = h₂ then (p : ℂ) ^ 2 else 0 := by
      intro h₁ h₂
      rw [← Finset.sum_mul_sum, sum_e, sum_e]
      by_cases heq : h₁ = h₂
      · subst heq; simp [sq]
      · have hne : h₁ - h₂ ≠ 0 := sub_ne_zero.mpr heq
        simp [hne, heq]
    simp_rw [h2]
    trans ∑ _h₁ : ZMod p, (p : ℂ) ^ 2
    · apply Finset.sum_congr rfl; intro h₁ _
      rw [Finset.sum_eq_single h₁]
      · simp
      · intro h₂ _ hne; rw [if_neg (Ne.symm hne)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [ZMod.card]; ring
  -- 3. Evaluate s = 0 slice: F r 0 = if r = 0 then p else 0
  have hF0 : ∀ r : ZMod p, F r 0 = if r = 0 then (p : ℂ) else 0 := by
    intro r
    have h1 : F r 0 = ∑ h : ZMod p, e p (h * r) := by
      apply Finset.sum_congr rfl; intro h _; congr 1; ring
    rw [h1, sum_e]
  have hslice0_L4 : ∑ r : ZMod p, (‖F r 0‖ ^ 2) ^ 2 = (p : ℝ) ^ 4 := by
    rw [Finset.sum_eq_single 0]
    · simp [hF0]; ring
    · intro r _ hr; simp [hF0, hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- 4. Split s = 0 vs s ≠ 0 and pick maximizer (r₀, s₀) with s₀ ≠ 0
  let NZ := (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun rs => rs.2 ≠ 0)
  have hNZ_ne : NZ.Nonempty := by
    refine ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact one_ne_zero
  obtain ⟨⟨r₀, s₀⟩, hrs₀, hmax⟩ := Finset.exists_max_image NZ (fun rs => ‖F rs.1 rs.2‖ ^ 2) hNZ_ne
  have hs₀_ne : s₀ ≠ 0 := (Finset.mem_filter.mp hrs₀).2
  have hNZ_L4 : ∑ rs ∈ NZ, (‖F rs.1 rs.2‖ ^ 2) ^ 2 = (p : ℝ) ^ 2 * ((E_fin.card : ℝ) - (p : ℝ) ^ 2) := by
    have hsplit : ∑ r : ZMod p, ∑ s : ZMod p, (‖F r s‖ ^ 2) ^ 2 =
        (∑ r : ZMod p, (‖F r 0‖ ^ 2) ^ 2) + ∑ rs ∈ NZ, (‖F rs.1 rs.2‖ ^ 2) ^ 2 := by
      have h1 : (∑ rs ∈ NZ, (‖F rs.1 rs.2‖ ^ 2) ^ 2) =
          ∑ r : ZMod p, ∑ s ∈ (Finset.univ : Finset (ZMod p)).erase 0, (‖F r s‖ ^ 2) ^ 2 := by
        rw [show NZ = (Finset.univ : Finset (ZMod p)) ×ˢ ((Finset.univ : Finset (ZMod p)).erase 0) by
            ext ⟨r, s⟩; simp [NZ, Finset.mem_product, Finset.mem_erase]]
        rw [Finset.sum_product]
      rw [h1, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r _
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
    linarith
  have hNZ_L2 : ∑ rs ∈ NZ, ‖F rs.1 rs.2‖ ^ 2 ≤ (p : ℝ) ^ 3 := by
    have h1 : ∑ rs ∈ NZ, ‖F rs.1 rs.2‖ ^ 2 ≤ ∑ rs : ZMod p × ZMod p, ‖F rs.1 rs.2‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have h2 : ∑ rs : ZMod p × ZMod p, ‖F rs.1 rs.2‖ ^ 2 = ∑ r : ZMod p, ∑ s : ZMod p, ‖F r s‖ ^ 2 :=
      Fintype.sum_prod_type _
    linarith
  have hineq : (p : ℝ) ^ 2 * ((E_fin.card : ℝ) - (p : ℝ) ^ 2) ≤ ‖F r₀ s₀‖ ^ 2 * (p : ℝ) ^ 3 := by
    rw [← hNZ_L4]
    calc ∑ rs ∈ NZ, (‖F rs.1 rs.2‖ ^ 2) ^ 2
        ≤ ∑ rs ∈ NZ, ‖F r₀ s₀‖ ^ 2 * ‖F rs.1 rs.2‖ ^ 2 := by
          apply Finset.sum_le_sum; intro rs hrs
          calc (‖F rs.1 rs.2‖ ^ 2) ^ 2 = ‖F rs.1 rs.2‖ ^ 2 * ‖F rs.1 rs.2‖ ^ 2 := sq _
            _ ≤ ‖F r₀ s₀‖ ^ 2 * ‖F rs.1 rs.2‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (hmax rs hrs) (sq_nonneg _)
      _ = ‖F r₀ s₀‖ ^ 2 * ∑ rs ∈ NZ, ‖F rs.1 rs.2‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖F r₀ s₀‖ ^ 2 * (p : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hNZ_L2 (sq_nonneg _)
  refine ⟨r₀, s₀, hs₀_ne, ?_⟩
  have hgoal : (p : ℝ) ^ 2 * ((E_fin.card : ℝ) - (p : ℝ) ^ 2) ≤ (p : ℝ) ^ 2 * ((p : ℝ) * ‖F r₀ s₀‖ ^ 2) := by
    linarith
  exact le_of_mul_le_mul_left hgoal (sq_pos_of_pos hp_pos)

end OMA.Proof_up_76607_h1_142

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1_H1_R3_H3_R1.H1 :=
  OMA.Proof_up_76607_h1_142.solution_aux
