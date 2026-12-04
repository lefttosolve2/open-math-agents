import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7_H3_R1

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R7.H3.R1.H2.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R7.H3.R1.H2
-- Credit: @TheBarLab

/-!
# Popular-Difference Rescaling to `(k - 1)`-Consecutive-Free Subsets in `ZMod p` (`R7.H3.R1.H2.R1`)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7_H3_R1.H2` by proving unconditionally:
1. For any `k`-AP-free `E ⊆ ZMod p` (`p` prime, `4 ≤ k`) and any `d ≠ 0`, the rescaled difference fiber
   `F = (E.filter (fun x => x + d ∈ E)).image (fun x => d⁻¹ * x)` is simultaneously `k`-AP-free AND
   contains no `(k - 1)` consecutive residues `a, a + 1, ..., a + (k - 2)` in `ZMod p`;
2. Combining popular-difference averaging (`H1`) with the `(k - 1)`-consecutive-free stretched-exponential
   bound (`H2`) recovers `|E| ≤ (√C₁ + 1) * p * exp(-min(c₁ / 2, 1) * (log p)^ε₀)` for all primes `p ≥ max P₁ 3`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7_H3_R1_H2_R1

open Finset Real
open scoped Classical

/-- Popular-difference averaging in `ZMod p`: every subset `E ⊆ ZMod p` (`p` prime) with `2 ≤ |E|`
admits a nonzero shift `d ≠ 0` such that `|E| * (|E| - 1) ≤ (p - 1) * |{x ∈ E | x + d ∈ E}|`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime →
    ∀ E : Finset (ZMod p), 2 ≤ E.card →
      ∃ d : ZMod p, d ≠ 0 ∧
        E.card * (E.card - 1) ≤
          (p - 1) * (E.filter (fun x => x + d ∈ E)).card

/-- Core: stretched-exponential density bound for `k`-AP-free subsets `F ⊆ ZMod p` (`4 ≤ k`,
`0 < ε₀ ≤ 1`) that additionally contain no `(k - 1)` consecutive residues `a, a + 1, ..., a + (k - 2)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C₁ c₁ ε₀ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∃ P₁ : ℕ,
    ∀ p : ℕ, p.Prime → P₁ ≤ p →
      ∀ F : Finset (ZMod p),
        (∀ a s : ZMod p, s ≠ 0 → ∃ j : Fin k, a + (j.val : ZMod p) * s ∉ F) →
        (∀ a : ZMod p, ∃ j : Fin (k - 1), a + (j.val : ZMod p) ∉ F) →
        (F.card : ℝ) ≤ C₁ * (p : ℝ) * Real.exp (-c₁ * (Real.log (p : ℝ)) ^ ε₀)

lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h2 := Real.log_lt_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at h2

lemma rescaled_fiber_props {p k : ℕ} (hp : p.Prime) (hk : 4 ≤ k)
    {E : Finset (ZMod p)} {d : ZMod p} (hd : d ≠ 0)
    (hEfree : ∀ a s : ZMod p, s ≠ 0 → ∃ j : Fin k, a + (j.val : ZMod p) * s ∉ E) :
    let F := (E.filter (fun x => x + d ∈ E)).image (fun x => d⁻¹ * x)
    F.card = (E.filter (fun x => x + d ∈ E)).card ∧
    (∀ a s : ZMod p, s ≠ 0 → ∃ j : Fin k, a + (j.val : ZMod p) * s ∉ F) ∧
    (∀ a : ZMod p, ∃ j : Fin (k - 1), a + (j.val : ZMod p) ∉ F) := by
  haveI : Fact p.Prime := ⟨hp⟩
  dsimp only
  have hinj : Function.Injective (fun x : ZMod p => d⁻¹ * x) := by
    intro x y h
    have hmul := congrArg (fun z : ZMod p => d * z) h
    simp only [← mul_assoc, mul_inv_cancel₀ hd, one_mul] at hmul
    exact hmul
  refine ⟨Finset.card_image_of_injective _ hinj, ?_, ?_⟩
  · intro a s hs
    obtain ⟨j, hj⟩ := hEfree (d * a) (d * s) (mul_ne_zero hd hs)
    refine ⟨j, fun hmem => hj ?_⟩
    obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hmem
    have hxe : x ∈ E := (Finset.mem_filter.mp hx).1
    have hmul : d * (d⁻¹ * x) = d * (a + (j.val : ZMod p) * s) := congrArg (d * ·) hxeq
    rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul] at hmul
    have hval : d * a + (j.val : ZMod p) * (d * s) = x := by linear_combination -hmul
    rw [hval]
    exact hxe
  · intro a
    obtain ⟨j, hj⟩ := hEfree (d * a) d hd
    by_cases hlt : j.val < k - 1
    · refine ⟨⟨j.val, hlt⟩, fun hmem => hj ?_⟩
      obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hmem
      have hxe : x ∈ E := (Finset.mem_filter.mp hx).1
      have hmul : d * (d⁻¹ * x) = d * (a + (j.val : ZMod p)) := congrArg (d * ·) hxeq
      rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul] at hmul
      have hval : d * a + (j.val : ZMod p) * d = x := by linear_combination -hmul
      rw [hval]
      exact hxe
    · have hj_eq : j.val = k - 1 := by omega
      refine ⟨⟨k - 2, by omega⟩, fun hmem => hj ?_⟩
      obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hmem
      have hxd : x + d ∈ E := (Finset.mem_filter.mp hx).2
      have hmul : d * (d⁻¹ * x) = d * (a + ((k - 2 : ℕ) : ZMod p)) := congrArg (d * ·) hxeq
      rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul] at hmul
      have hcast : ((k - 2 : ℕ) : ZMod p) + 1 = (j.val : ZMod p) := by
        rw [hj_eq, ← Nat.cast_one, ← Nat.cast_add]
        congr 1
        omega
      have hval : d * a + (j.val : ZMod p) * d = x + d := by
        rw [← hcast]
        linear_combination -hmul
      rw [hval]
      exact hxd

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7_H3_R1.H2 := by
  intro hpop hcore k hk
  obtain ⟨C₁, c₁, ε₀, hC₁, hc₁, hε₀, hε₁, P₁, hP₁⟩ := hcore k hk
  let c₀ : ℝ := min (c₁ / 2) 1
  have hc₀ : 0 < c₀ := lt_min (by positivity) (by norm_num)
  have hc₀_le1 : c₀ ≤ 1 := min_le_right _ _
  have hc₀_half : 2 * c₀ ≤ c₁ := by
    have : c₀ ≤ c₁ / 2 := min_le_left _ _
    linarith
  let C₀ : ℝ := Real.sqrt C₁ + 1
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨C₀, c₀, ε₀, hC₀, hc₀, hε₀, max P₁ 3, ?_⟩
  intro p hp hp_ge E hEfree
  have hp3 : 3 ≤ p := (le_max_right P₁ 3).trans hp_ge
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (p : ℝ) := by
    have h3p : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    exact one_lt_log_three.le.trans (Real.log_le_log (by norm_num) h3p)
  have hrpow_le : (Real.log (p : ℝ)) ^ ε₀ ≤ Real.log (p : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hlog_ge1 hε₁
    rwa [Real.rpow_one] at h1
  have hrpow_nn : 0 ≤ (Real.log (p : ℝ)) ^ ε₀ := Real.rpow_nonneg (by linarith) ε₀
  have hone_le_term : (1 : ℝ) ≤ (p : ℝ) * Real.exp (-c₀ * (Real.log (p : ℝ)) ^ ε₀) := by
    have hexp_le : c₀ * (Real.log (p : ℝ)) ^ ε₀ ≤ Real.log (p : ℝ) := by
      calc c₀ * (Real.log (p : ℝ)) ^ ε₀
          ≤ 1 * (Real.log (p : ℝ)) ^ ε₀ := mul_le_mul_of_nonneg_right hc₀_le1 hrpow_nn
        _ = (Real.log (p : ℝ)) ^ ε₀ := one_mul _
        _ ≤ Real.log (p : ℝ) := hrpow_le
    have h1 : Real.exp (-Real.log (p : ℝ)) ≤ Real.exp (-c₀ * (Real.log (p : ℝ)) ^ ε₀) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : (p : ℝ) * Real.exp (-Real.log (p : ℝ)) = 1 := by
      rw [Real.exp_neg, Real.exp_log hp_pos, mul_inv_cancel₀ hp_pos.ne']
    have h3 := mul_le_mul_of_nonneg_left h1 hp_pos.le
    linarith
  by_cases hE2 : 2 ≤ E.card
  · obtain ⟨d, hd, havg⟩ := hpop p hp E hE2
    let F := (E.filter (fun x => x + d ∈ E)).image (fun x => d⁻¹ * x)
    obtain ⟨hFcard, hFfree, hFconsec⟩ := rescaled_fiber_props hp hk hd hEfree
    have hFbound := hP₁ p hp ((le_max_left P₁ 3).trans hp_ge) F hFfree hFconsec
    have havg_r : ((E.card - 1 : ℕ) : ℝ) ^ 2 ≤ (p : ℝ) * (F.card : ℝ) := by
      have hnat : (E.card - 1) ^ 2 ≤ p * F.card := by
        rw [hFcard]
        have h1 : (E.card - 1) ^ 2 ≤ E.card * (E.card - 1) := by
          rw [sq]
          exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        have h2 : (p - 1) * (E.filter (fun x => x + d ∈ E)).card ≤
            p * (E.filter (fun x => x + d ∈ E)).card :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        exact h1.trans (havg.trans h2)
      exact_mod_cast hnat
    have hexp_sq : Real.exp (-c₁ * (Real.log (p : ℝ)) ^ ε₀) ≤
        (Real.exp (-c₀ * (Real.log (p : ℝ)) ^ ε₀)) ^ 2 := by
      rw [sq, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hsq_le : ((E.card - 1 : ℕ) : ℝ) ^ 2 ≤
        (Real.sqrt C₁ * (p : ℝ) * Real.exp (-c₀ * (Real.log (p : ℝ)) ^ ε₀)) ^ 2 := by
      have hrhs : (Real.sqrt C₁ * (p : ℝ) * Real.exp (-c₀ * (Real.log (p : ℝ)) ^ ε₀)) ^ 2 =
          C₁ * (p : ℝ) ^ 2 * (Real.exp (-c₀ * (Real.log (p : ℝ)) ^ ε₀)) ^ 2 := by
        have hsqC : (Real.sqrt C₁) ^ 2 = C₁ := Real.sq_sqrt hC₁.le
        ring_nf
        rw [hsqC]
        ring
      rw [hrhs]
      calc ((E.card - 1 : ℕ) : ℝ) ^ 2
          ≤ (p : ℝ) * (F.card : ℝ) := havg_r
        _ ≤ (p : ℝ) * (C₁ * (p : ℝ) * Real.exp (-c₁ * (Real.log (p : ℝ)) ^ ε₀)) :=
            mul_le_mul_of_nonneg_left hFbound hp_pos.le
        _ = C₁ * (p : ℝ) ^ 2 * Real.exp (-c₁ * (Real.log (p : ℝ)) ^ ε₀) := by ring
        _ ≤ C₁ * (p : ℝ) ^ 2 * (Real.exp (-c₀ * (Real.log (p : ℝ)) ^ ε₀)) ^ 2 :=
            mul_le_mul_of_nonneg_left hexp_sq (by positivity)
    have hsub_le : ((E.card - 1 : ℕ) : ℝ) ≤
        Real.sqrt C₁ * (p : ℝ) * Real.exp (-c₀ * (Real.log (p : ℝ)) ^ ε₀) := by
      have hnn1 : (0 : ℝ) ≤ ((E.card - 1 : ℕ) : ℝ) := by positivity
      have hnn2 : (0 : ℝ) ≤ Real.sqrt C₁ * (p : ℝ) * Real.exp (-c₀ * (Real.log (p : ℝ)) ^ ε₀) := by
        positivity
      nlinarith
    have hE_cast : (E.card : ℝ) = ((E.card - 1 : ℕ) : ℝ) + 1 := by
      have hnat : E.card = (E.card - 1) + 1 := by omega
      exact_mod_cast hnat
    have hC0_eq : C₀ * (p : ℝ) * Real.exp (-c₀ * (Real.log (p : ℝ)) ^ ε₀) =
        Real.sqrt C₁ * (p : ℝ) * Real.exp (-c₀ * (Real.log (p : ℝ)) ^ ε₀) +
        (p : ℝ) * Real.exp (-c₀ * (Real.log (p : ℝ)) ^ ε₀) := by
      dsimp only [C₀]; ring
    linarith
  · have hE1 : (E.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : E.card ≤ 1)
    have hC0_ge1 : (1 : ℝ) ≤ C₀ := by dsimp only [C₀]; linarith [Real.sqrt_nonneg C₁]
    have h2 : (p : ℝ) * Real.exp (-c₀ * (Real.log (p : ℝ)) ^ ε₀) ≤
        C₀ * (p : ℝ) * Real.exp (-c₀ * (Real.log (p : ℝ)) ^ ε₀) := by
      have hpos : 0 ≤ (p : ℝ) * Real.exp (-c₀ * (Real.log (p : ℝ)) ^ ε₀) := by positivity
      nlinarith
    linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R7_H3_R1_H2_R1
