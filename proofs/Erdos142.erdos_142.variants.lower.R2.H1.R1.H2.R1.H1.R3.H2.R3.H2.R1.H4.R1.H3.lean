import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R3_H2_R1_H4_R1
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_Erdos142_Up69256H3

open Finset Real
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
        (((a.val + b.val) / p : ℕ) : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have h1 :
        2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (p : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (b.val : ℂ) / (p : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) + (b.val : ℂ)) / (p : ℂ) := by ring
    have hq : ((((a.val + b.val) / p : ℕ) : ℤ) : ℂ) = (((a.val + b.val) / p : ℕ) : ℂ) :=
      Int.cast_natCast ((a.val + b.val) / p)
    rw [h1, hcast, hq]; field_simp [hp0]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma norm_e {p : ℕ} [Fact p.Prime] (a : ZMod p) : ‖e p a‖ = 1 := by
  unfold e
  have h : 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (p : ℂ) =
      ((2 * Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h]; exact Complex.norm_exp_ofReal_mul_I _

private lemma re_e {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    (e p a).re = Real.cos (2 * Real.pi * (a.val : ℝ) / (p : ℝ)) := by
  unfold e
  have h : 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (p : ℂ) =
      ((2 * Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re]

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
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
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
  have hgt0 : (0 : ℝ) < (n : ℝ) := by
    rw [← hre]; exact div_pos (by exact_mod_cast ha_pos) hp_pos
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

private lemma cos_nonneg_of_same_quarter {p : ℕ} [Fact p.Prime] (u v : ZMod p)
    (hq : (4 * u.val) / p = (4 * v.val) / p) :
    0 ≤ Real.cos (2 * Real.pi * (((u - v).val : ℕ) : ℝ) / (p : ℝ)) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hu_lt : u.val < p := ZMod.val_lt u
  have hv_lt : v.val < p := ZMod.val_lt v
  have hmod_u := Nat.div_add_mod (4 * u.val) p
  have hmod_v := Nat.div_add_mod (4 * v.val) p
  have hlt_u := Nat.mod_lt (4 * u.val) hp_pos
  have hlt_v := Nat.mod_lt (4 * v.val) hp_pos
  rw [hq] at hmod_u
  by_cases huv : v.val ≤ u.val
  · have hdiff_lt : 4 * (u.val - v.val) < p := by omega
    have hval_sub : (u - v).val = u.val - v.val := by
      have heq : u - v = ((u.val - v.val : ℕ) : ZMod p) := by
        rw [Nat.cast_sub huv, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval_sub]
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · have : (0 : ℝ) ≤ 2 * Real.pi * ((u.val - v.val : ℕ) : ℝ) / (p : ℝ) := by positivity
      linarith [Real.pi_pos]
    · rw [div_le_iff₀ hp_rpos]
      have h4 : 4 * ((u.val - v.val : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hdiff_lt.le
      nlinarith [Real.pi_pos]
  · have hdiff_lt : 4 * (v.val - u.val) < p := by omega
    have hval_sub : (u - v).val = p - (v.val - u.val) := by
      have hpos : 0 < v.val - u.val := by omega
      have hsum : (p - (v.val - u.val)) + v.val = u.val + p := by omega
      have heq : u - v = ((p - (v.val - u.val) : ℕ) : ZMod p) := by
        apply eq_of_sub_eq_zero
        have hcast : (((p - (v.val - u.val) : ℕ) : ZMod p) + v) = u := by
          calc (((p - (v.val - u.val) : ℕ) : ZMod p) + v)
              = (((p - (v.val - u.val) : ℕ) : ZMod p) + ((v.val : ℕ) : ZMod p)) := by
                  rw [ZMod.natCast_zmod_val]
            _ = (((p - (v.val - u.val) + v.val : ℕ) : ZMod p)) := by rw [Nat.cast_add]
            _ = (((u.val + p : ℕ) : ZMod p)) := by rw [hsum]
            _ = u := by rw [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
        linear_combination -hcast
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval_sub, ← Real.cos_sub_two_pi]
    apply Real.cos_nonneg_of_mem_Icc
    have hsub_eq : 2 * Real.pi * ((p - (v.val - u.val) : ℕ) : ℝ) / (p : ℝ) - 2 * Real.pi =
        -(2 * Real.pi * ((v.val - u.val : ℕ) : ℝ) / (p : ℝ)) := by
      have hle : v.val - u.val ≤ p := by omega
      rw [Nat.cast_sub hle]
      field_simp [hp_rpos.ne']
      ring
    rw [hsub_eq]
    constructor
    · have h4 : 4 * ((v.val - u.val : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hdiff_lt.le
      have hle2 : 2 * Real.pi * ((v.val - u.val : ℕ) : ℝ) / (p : ℝ) ≤ Real.pi / 2 := by
        rw [div_le_iff₀ hp_rpos]; nlinarith [Real.pi_pos]
      linarith
    · have : (0 : ℝ) ≤ 2 * Real.pi * ((v.val - u.val : ℕ) : ℝ) / (p : ℝ) := by positivity
      linarith [Real.pi_pos]

theorem solution_aux :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R3_H2_R1_H4_R1.H3 := by
  intro p _ H hHne
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hH_pos : 0 < H.card := Finset.card_pos.mpr hHne
  have hH_rpos : (0 : ℝ) < (H.card : ℝ) := by exact_mod_cast hH_pos
  let fhat : ZMod p → ℂ := fun γ => ∑ u ∈ H, e p (u * γ)
  have hfhat0 : fhat 0 = (H.card : ℂ) := by simp [fhat, e_zero]
  have hnorm0 : ‖fhat 0‖ = (H.card : ℝ) := by
    rw [hfhat0, Complex.norm_natCast]
  -- Parseval: ∑ γ, ‖fhat γ‖^2 = p * |H|
  have hparseval : ∑ γ : ZMod p, ‖fhat γ‖ ^ 2 = (p : ℝ) * (H.card : ℝ) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
    have h1 : ∀ γ : ZMod p, ((‖fhat γ‖ ^ 2 : ℝ) : ℂ) = ∑ u ∈ H, ∑ v ∈ H, e p (γ * (u - v)) := by
      intro γ
      rw [ofReal_norm_sq]
      dsimp only [fhat]
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v _
      rw [← e_sub]; congr 1; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    trans ∑ u ∈ H, ∑ v ∈ H, ∑ γ : ZMod p, e p (γ * (u - v))
    · apply Finset.sum_congr rfl; intro u _; rw [Finset.sum_comm]
    simp_rw [sum_e]
    trans ∑ u ∈ H, (p : ℂ)
    · apply Finset.sum_congr rfl; intro u hu
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hvu; rw [if_neg (sub_ne_zero.mpr (Ne.symm hvu))]
      · intro hnu; exact absurd hu hnu
    · simp [mul_comm]
  have hparseval_nz : ∑ γ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖fhat γ‖ ^ 2 =
      (p : ℝ) * (H.card : ℝ) - (H.card : ℝ) ^ 2 := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod p)) (fun γ => ‖fhat γ‖ ^ 2) (Finset.mem_univ 0)
    rw [hparseval, hnorm0] at hsplit
    linarith
  -- Choose Λ = {γ ≠ 0 | |H|^3 / p < ‖fhat γ‖^2}
  let thresh : ℝ := (H.card : ℝ) ^ 3 / (p : ℝ)
  let Λ : Finset (ZMod p) := ((Finset.univ : Finset (ZMod p)).erase 0).filter (fun γ => thresh < ‖fhat γ‖ ^ 2)
  refine ⟨Λ, ?_, ?_, ?_⟩
  -- 1. |Λ| ≤ p^2 / |H|^2
  · have hsum_lb : (Λ.card : ℝ) * thresh ≤ ∑ γ ∈ Λ, ‖fhat γ‖ ^ 2 := by
      calc (Λ.card : ℝ) * thresh = ∑ _γ ∈ Λ, thresh := by simp
        _ ≤ ∑ γ ∈ Λ, ‖fhat γ‖ ^ 2 :=
            Finset.sum_le_sum fun γ hγ => (Finset.mem_filter.mp hγ).2.le
    have hsum_ub : ∑ γ ∈ Λ, ‖fhat γ‖ ^ 2 ≤ (p : ℝ) * (H.card : ℝ) := by
      have h1 : ∑ γ ∈ Λ, ‖fhat γ‖ ^ 2 ≤ ∑ γ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖fhat γ‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      have : (0 : ℝ) ≤ (H.card : ℝ) ^ 2 := sq_nonneg _
      linarith
    have hle : (Λ.card : ℝ) * ((H.card : ℝ) ^ 3 / (p : ℝ)) ≤ (p : ℝ) * (H.card : ℝ) :=
      hsum_lb.trans hsum_ub
    rw [le_div_iff₀ (sq_pos_of_pos hH_rpos)]
    have hmul := mul_le_mul_of_nonneg_right hle hp_rpos.le
    have hsimp : (Λ.card : ℝ) * ((H.card : ℝ) ^ 3 / (p : ℝ)) * (p : ℝ) =
        (Λ.card : ℝ) * (H.card : ℝ) ^ 2 * (H.card : ℝ) := by
      field_simp [hp_rpos.ne']
    rw [hsimp] at hmul
    nlinarith
  -- 2. Every x in the Bohr set is in H + H - H - H
  · intro x hx
    -- Compute N(x) * p = ∑ γ, ‖fhat γ‖^4 * cos(2π(x*γ).val / p)
    let Q := ((H ×ˢ H) ×ˢ (H ×ˢ H)).filter (fun q => q.1.1 + q.1.2 - q.2.1 - q.2.2 = x)
    have hinv : (p : ℝ) * (Q.card : ℝ) =
        ∑ γ : ZMod p, (‖fhat γ‖ ^ 2) ^ 2 * Real.cos (2 * Real.pi * ((x * γ).val : ℝ) / (p : ℝ)) := by
      have hC : ((p : ℂ) * (Q.card : ℂ)) =
          ∑ γ : ZMod p, (((‖fhat γ‖ ^ 2 : ℝ) : ℂ) ^ 2) * starRingEnd ℂ (e p (x * γ)) := by
        have hterm : ∀ γ : ZMod p,
            (((‖fhat γ‖ ^ 2 : ℝ) : ℂ) ^ 2) * starRingEnd ℂ (e p (x * γ)) =
            ∑ u₁ ∈ H, ∑ u₂ ∈ H, ∑ u₃ ∈ H, ∑ u₄ ∈ H, e p (γ * (u₁ + u₂ - u₃ - u₄ - x)) := by
          intro γ
          rw [sq, ofReal_norm_sq]
          dsimp only [fhat]
          rw [map_sum]
          have h1 : (∑ u₁ ∈ H, e p (u₁ * γ)) * (∑ u₃ ∈ H, starRingEnd ℂ (e p (u₃ * γ))) *
              ((∑ u₂ ∈ H, e p (u₂ * γ)) * (∑ u₄ ∈ H, starRingEnd ℂ (e p (u₄ * γ)))) *
              starRingEnd ℂ (e p (x * γ)) =
              ∑ u₁ ∈ H, ∑ u₂ ∈ H, ∑ u₃ ∈ H, ∑ u₄ ∈ H,
                e p (u₁ * γ) * e p (u₂ * γ) * starRingEnd ℂ (e p (u₃ * γ)) *
                  starRingEnd ℂ (e p (u₄ * γ)) * starRingEnd ℂ (e p (x * γ)) := by
            have hreord :
                (∑ u₁ ∈ H, e p (u₁ * γ)) * (∑ u₃ ∈ H, starRingEnd ℂ (e p (u₃ * γ))) *
                  ((∑ u₂ ∈ H, e p (u₂ * γ)) * (∑ u₄ ∈ H, starRingEnd ℂ (e p (u₄ * γ)))) *
                  starRingEnd ℂ (e p (x * γ)) =
                (∑ u₁ ∈ H, e p (u₁ * γ)) *
                  ((∑ u₂ ∈ H, e p (u₂ * γ)) *
                    ((∑ u₃ ∈ H, starRingEnd ℂ (e p (u₃ * γ))) *
                      ((∑ u₄ ∈ H, starRingEnd ℂ (e p (u₄ * γ))) * starRingEnd ℂ (e p (x * γ))))) := by ring
            rw [hreord]
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u₁ _
            rw [Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro u₂ _
            rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro u₃ _
            rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro u₄ _
            ring
          rw [h1]
          apply Finset.sum_congr rfl; intro u₁ _
          apply Finset.sum_congr rfl; intro u₂ _
          apply Finset.sum_congr rfl; intro u₃ _
          apply Finset.sum_congr rfl; intro u₄ _
          rw [← e_add, ← e_sub, ← e_sub, ← e_sub]
          congr 1; ring
        symm
        simp_rw [hterm]
        rw [Finset.sum_comm]
        trans ∑ u₁ ∈ H, ∑ u₂ ∈ H, ∑ u₃ ∈ H, ∑ u₄ ∈ H, ∑ γ : ZMod p, e p (γ * (u₁ + u₂ - u₃ - u₄ - x))
        · apply Finset.sum_congr rfl; intro u₁ _
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u₂ _
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u₃ _
          rw [Finset.sum_comm]
        simp_rw [sum_e]
        have hQ : (Q.card : ℂ) = ∑ u₁ ∈ H, ∑ u₂ ∈ H, ∑ u₃ ∈ H, ∑ u₄ ∈ H,
            if u₁ + u₂ - u₃ - u₄ - x = 0 then (1 : ℂ) else 0 := by
          have hnat : Q.card = ∑ u₁ ∈ H, ∑ u₂ ∈ H, ∑ u₃ ∈ H, ∑ u₄ ∈ H,
              if u₁ + u₂ - u₃ - u₄ - x = 0 then 1 else 0 := by
            rw [show Q.card = ∑ q ∈ (H ×ˢ H) ×ˢ (H ×ˢ H),
                if q.1.1 + q.1.2 - q.2.1 - q.2.2 = x then 1 else 0 by rw [Finset.card_filter]]
            rw [Finset.sum_product, Finset.sum_product]
            apply Finset.sum_congr rfl; intro u₁ _
            apply Finset.sum_congr rfl; intro u₂ _
            rw [Finset.sum_product]
            apply Finset.sum_congr rfl; intro u₃ _
            apply Finset.sum_congr rfl; intro u₄ _
            simp [sub_eq_zero]
          exact_mod_cast hnat
        symm
        rw [hQ, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u₁ _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u₂ _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u₃ _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u₄ _
        split_ifs <;> simp
      have hre := congrArg Complex.re hC
      rw [Complex.re_sum,
          show ((p : ℂ) * (Q.card : ℂ)).re = (p : ℝ) * (Q.card : ℝ) by simp] at hre
      rw [hre]
      apply Finset.sum_congr rfl; intro γ _
      have hr : ((((‖fhat γ‖ ^ 2 : ℝ) : ℂ) ^ 2) * starRingEnd ℂ (e p (x * γ))).re =
          (‖fhat γ‖ ^ 2) ^ 2 * (e p (x * γ)).re := by
        rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.conj_re]
      rw [hr, re_e]
    -- Show RHS > 0, so Q.card > 0
    have hpos : (0 : ℝ) < (p : ℝ) * (Q.card : ℝ) := by
      rw [hinv]
      have hsplit0 := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
        (fun γ => (‖fhat γ‖ ^ 2) ^ 2 * Real.cos (2 * Real.pi * ((x * γ).val : ℝ) / (p : ℝ)))
        (Finset.mem_univ 0)
      rw [← hsplit0]
      have h0 : (‖fhat 0‖ ^ 2) ^ 2 * Real.cos (2 * Real.pi * ((x * 0).val : ℝ) / (p : ℝ)) =
          (H.card : ℝ) ^ 4 := by
        simp [hnorm0]; ring
      rw [h0]
      let Small := ((Finset.univ : Finset (ZMod p)).erase 0).filter (fun γ => ¬ thresh < ‖fhat γ‖ ^ 2)
      have hdisj : Disjoint Λ Small := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : Λ ∪ Small = (Finset.univ : Finset (ZMod p)).erase 0 := by
        ext γ; simp only [Λ, Small, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← hunion, Finset.sum_union hdisj]
      have hΛ_nn : 0 ≤ ∑ γ ∈ Λ, (‖fhat γ‖ ^ 2) ^ 2 * Real.cos (2 * Real.pi * ((x * γ).val : ℝ) / (p : ℝ)) :=
        Finset.sum_nonneg fun γ hγ => mul_nonneg (sq_nonneg _) (hx γ hγ)
      have hSmall_lb : -(thresh * ((p : ℝ) * (H.card : ℝ) - (H.card : ℝ) ^ 2)) ≤
          ∑ γ ∈ Small, (‖fhat γ‖ ^ 2) ^ 2 * Real.cos (2 * Real.pi * ((x * γ).val : ℝ) / (p : ℝ)) := by
        have h1 : ∑ γ ∈ Small, (-((‖fhat γ‖ ^ 2) ^ 2)) ≤
            ∑ γ ∈ Small, (‖fhat γ‖ ^ 2) ^ 2 * Real.cos (2 * Real.pi * ((x * γ).val : ℝ) / (p : ℝ)) := by
          apply Finset.sum_le_sum; intro γ _
          have hcos := Real.neg_one_le_cos (2 * Real.pi * ((x * γ).val : ℝ) / (p : ℝ))
          nlinarith [sq_nonneg (‖fhat γ‖ ^ 2)]
        have h2 : ∑ γ ∈ Small, (‖fhat γ‖ ^ 2) ^ 2 ≤ thresh * ((p : ℝ) * (H.card : ℝ) - (H.card : ℝ) ^ 2) := by
          calc ∑ γ ∈ Small, (‖fhat γ‖ ^ 2) ^ 2
              ≤ ∑ γ ∈ Small, thresh * ‖fhat γ‖ ^ 2 := by
                apply Finset.sum_le_sum; intro γ hγ
                have hle : ‖fhat γ‖ ^ 2 ≤ thresh := not_lt.mp (Finset.mem_filter.mp hγ).2
                calc (‖fhat γ‖ ^ 2) ^ 2 = ‖fhat γ‖ ^ 2 * ‖fhat γ‖ ^ 2 := sq _
                  _ ≤ thresh * ‖fhat γ‖ ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
            _ = thresh * ∑ γ ∈ Small, ‖fhat γ‖ ^ 2 := (Finset.mul_sum _ _ _).symm
            _ ≤ thresh * ∑ γ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖fhat γ‖ ^ 2 :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _)
                  (by positivity)
            _ = thresh * ((p : ℝ) * (H.card : ℝ) - (H.card : ℝ) ^ 2) := by rw [hparseval_nz]
        rw [Finset.sum_neg_distrib] at h1
        linarith
      have hstrict : thresh * ((p : ℝ) * (H.card : ℝ) - (H.card : ℝ) ^ 2) < (H.card : ℝ) ^ 4 := by
        have heq : thresh * ((p : ℝ) * (H.card : ℝ) - (H.card : ℝ) ^ 2) =
            (H.card : ℝ) ^ 4 - (H.card : ℝ) ^ 5 / (p : ℝ) := by
          simp only [thresh]; field_simp [hp_rpos.ne']
        rw [heq]
        have : (0 : ℝ) < (H.card : ℝ) ^ 5 / (p : ℝ) := by positivity
        linarith
      linarith
    have hQ_pos : 0 < Q.card := by
      by_contra h0
      have hq0 : Q.card = 0 := by omega
      simp [hq0] at hpos
    obtain ⟨⟨⟨u₁, u₂⟩, ⟨u₃, u₄⟩⟩, hqmem⟩ := Finset.card_pos.mp hQ_pos
    rcases Finset.mem_filter.mp hqmem with ⟨hprod, heq⟩
    rcases Finset.mem_product.mp hprod with ⟨h12, h34⟩
    rcases Finset.mem_product.mp h12 with ⟨hu₁, hu₂⟩
    rcases Finset.mem_product.mp h34 with ⟨hu₃, hu₄⟩
    exact ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, u₄, hu₄, heq⟩
  -- 3. Bohr set cardinality ≥ p / 4^|Λ| by 4-quarter pigeonhole
  · let bucket : ZMod p → (↥Λ → Fin 4) := fun x γ =>
      ⟨(4 * (x * γ.1).val) / p, Nat.div_lt_of_lt_mul (by have := ZMod.val_lt (x * γ.1); omega)⟩
    have hsum_fib : ∑ c : (↥Λ → Fin 4), ((Finset.univ : Finset (ZMod p)).filter (fun x => bucket x = c)).card = p := by
      have h1 : (∑ c : (↥Λ → Fin 4), ((Finset.univ : Finset (ZMod p)).filter (fun x => bucket x = c)).card) =
          (Finset.univ : Finset (ZMod p)).card :=
        Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (ZMod p)) (Finset.univ : Finset (↥Λ → Fin 4)) bucket
          |>.trans (by simp)
      rw [h1, Finset.card_univ, ZMod.card]
    have hcard_cod : Fintype.card (↥Λ → Fin 4) = 4 ^ Λ.card := by
      simp [Fintype.card_fun, Fintype.card_coe]
    have hex_c : ∃ c : (↥Λ → Fin 4),
        (p : ℝ) / (4 : ℝ) ^ Λ.card ≤
          (((Finset.univ : Finset (ZMod p)).filter (fun x => bucket x = c)).card : ℝ) := by
      by_contra hno
      push_neg at hno
      have hlt : (∑ c : (↥Λ → Fin 4), (((Finset.univ : Finset (ZMod p)).filter (fun x => bucket x = c)).card : ℝ)) <
          ∑ _c : (↥Λ → Fin 4), (p : ℝ) / (4 : ℝ) ^ Λ.card :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun c _ => hno c)
      have hL : (∑ c : (↥Λ → Fin 4), (((Finset.univ : Finset (ZMod p)).filter (fun x => bucket x = c)).card : ℝ)) = (p : ℝ) := by
        exact_mod_cast hsum_fib
      have hR : (∑ _c : (↥Λ → Fin 4), (p : ℝ) / (4 : ℝ) ^ Λ.card) = (p : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, hcard_cod, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp [show (4 : ℝ) ^ Λ.card ≠ 0 by positivity]
      linarith
    obtain ⟨c, hc_lb⟩ := hex_c
    let Fib := (Finset.univ : Finset (ZMod p)).filter (fun x => bucket x = c)
    have hFib_ne : Fib.Nonempty := by
      apply Finset.card_pos.mp
      have hpos_r : (0 : ℝ) < (Fib.card : ℝ) := lt_of_lt_of_le (by positivity) hc_lb
      exact_mod_cast hpos_r
    obtain ⟨x₀, hx₀⟩ := hFib_ne
    have hx₀_eq : bucket x₀ = c := (Finset.mem_filter.mp hx₀).2
    let Bohr := (Finset.univ : Finset (ZMod p)).filter
      (fun x => ∀ γ ∈ Λ, 0 ≤ Real.cos (2 * Real.pi * (((x * γ).val : ℕ) : ℝ) / (p : ℝ)))
    have hcard_le : Fib.card ≤ Bohr.card := by
      apply Finset.card_le_card_of_injOn (fun x => x - x₀)
      · intro x hx
        have hx_eq : bucket x = c := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun γ hγ => ?_⟩
        have hq_fin : bucket x ⟨γ, hγ⟩ = bucket x₀ ⟨γ, hγ⟩ := by rw [hx_eq, hx₀_eq]
        have hq : (4 * (x * γ).val) / p = (4 * (x₀ * γ).val) / p := congrArg Fin.val hq_fin
        have hmul : (x - x₀) * γ = x * γ - x₀ * γ := sub_mul x x₀ γ
        rw [hmul]
        exact cos_nonneg_of_same_quarter (x * γ) (x₀ * γ) hq
      · intro x₁ _ x₂ _ hsub
        exact sub_left_inj.mp hsub
    have hcard_le_r : (Fib.card : ℝ) ≤ (Bohr.card : ℝ) := by exact_mod_cast hcard_le
    exact hc_lb.trans hcard_le_r

end OMA.Proof_Erdos142_Up69256H3

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R3_H2_R1_H4_R1.H3 :=
  OMA.Proof_Erdos142_Up69256H3.solution_aux
