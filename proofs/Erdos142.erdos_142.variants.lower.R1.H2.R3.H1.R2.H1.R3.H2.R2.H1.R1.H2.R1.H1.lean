import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1_H2_R1
import Mathlib

/-!
# The Gowers U³ lower bound for four-term-progression-free sets

The generalized von Neumann argument and product telescoping are adapted from
`Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R3.H1` by @wufangsihan-bit.
-/

open Finset
open scoped BigOperators

namespace OMA.Erdos142U3

variable {p : ℕ} [Fact p.Prime]

/-- The unnormalized cube sum, built by taking successive multiplicative derivatives. -/
private noncomputable def cubeSum : ℕ → (ZMod p → ℝ) → ℝ
  | 0, g => ∑ x : ZMod p, g x
  | n + 1, g => ∑ h : ZMod p, cubeSum n (fun x => g x * g (x + h))

/-- A weighted sum along forms of slope `a i`, with a distinguished form of slope `c`. -/
private noncomputable def lineSum {ι : Type*} (s : Finset ι) (a : ι → ZMod p) (c : ZMod p)
    (g : ZMod p → ℝ) (f : ι → ZMod p → ℝ) : ℝ :=
  ∑ x : ZMod p, ∑ d : ZMod p, g (x + c * d) * ∏ i ∈ s, f i (x + a i * d)

/-- Cauchy–Schwarz removes one bounded factor and differentiates the remaining factors. -/
private lemma lineSum_sq_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ZMod p) (c : ZMod p) (g : ZMod p → ℝ) (f : ι → ZMod p → ℝ)
    (i₀ : ι) (hi₀ : i₀ ∈ s) (hf : ∀ y, |f i₀ y| ≤ 1) :
    lineSum s a c g f ^ 2 ≤ (p : ℝ) * ∑ h : ZMod p,
      lineSum (s.erase i₀) (fun i => a i - a i₀) (c - a i₀)
        (fun y => g y * g (y + (c - a i₀) * h))
        (fun i y => f i y * f i (y + (a i - a i₀) * h)) := by
  let G (x d : ZMod p) : ℝ :=
    g (x + (c - a i₀) * d) * ∏ i ∈ s.erase i₀, f i (x + (a i - a i₀) * d)
  have hshift : lineSum s a c g f = ∑ x : ZMod p, f i₀ x * ∑ d : ZMod p, G x d := by
    calc lineSum s a c g f
        = ∑ d : ZMod p, ∑ x : ZMod p, g (x + c * d) * ∏ i ∈ s, f i (x + a i * d) := by
          unfold lineSum
          exact sum_comm
      _ = ∑ d : ZMod p, ∑ x : ZMod p, f i₀ x * G x d := by
          refine sum_congr rfl fun d _ => ?_
          rw [← Equiv.sum_comp (Equiv.subRight (a i₀ * d))]
          refine sum_congr rfl fun x _ => ?_
          simp only [Equiv.subRight_apply, G]
          rw [← mul_prod_erase s _ hi₀]
          have hc : x - a i₀ * d + c * d = x + (c - a i₀) * d := by ring
          have ha (i : ι) : x - a i₀ * d + a i * d = x + (a i - a i₀) * d := by ring
          simp only [hc, ha, sub_self, zero_mul, add_zero]
          ring
      _ = ∑ x : ZMod p, f i₀ x * ∑ d : ZMod p, G x d := by
          rw [sum_comm]
          simp_rw [mul_sum]
  have hbound : ∑ x : ZMod p, (f i₀ x) ^ 2 ≤ (p : ℝ) := by
    calc ∑ x : ZMod p, (f i₀ x) ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) := by
          refine sum_le_sum fun x _ => ?_
          simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
      _ = (p : ℝ) := by simp [ZMod.card]
  have hderiv : ∑ x : ZMod p, (∑ d : ZMod p, G x d) ^ 2 = ∑ h : ZMod p,
      lineSum (s.erase i₀) (fun i => a i - a i₀) (c - a i₀)
        (fun y => g y * g (y + (c - a i₀) * h))
        (fun i y => f i y * f i (y + (a i - a i₀) * h)) := by
    unfold lineSum
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sq, sum_mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← Equiv.sum_comp (Equiv.addLeft d)]
    refine sum_congr rfl fun h _ => ?_
    simp only [Equiv.coe_addLeft, G, prod_mul_distrib, mul_add, add_assoc]
    ring
  calc lineSum s a c g f ^ 2
      ≤ (∑ x : ZMod p, (f i₀ x) ^ 2) * ∑ x : ZMod p, (∑ d : ZMod p, G x d) ^ 2 := by
        rw [hshift]
        exact sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (p : ℝ) * ∑ x : ZMod p, (∑ d : ZMod p, G x d) ^ 2 :=
        mul_le_mul_of_nonneg_right hbound (sum_nonneg fun x _ => sq_nonneg _)
    _ = _ := by rw [hderiv]

/-- Repeated elimination bounds the progression average by the corresponding cube average. -/
private lemma generalized_von_neumann {ι : Type*} [DecidableEq ι] (n : ℕ) :
    ∀ (s : Finset ι) (a : ι → ZMod p) (c : ZMod p)
      (g : ZMod p → ℝ) (f : ι → ZMod p → ℝ), s.card = n →
      (∀ i ∈ s, ∀ x, |f i x| ≤ 1) → (∀ i ∈ s, a i ≠ c) →
      (lineSum s a c g f / (p : ℝ) ^ 2) ^ (2 ^ n) ≤ cubeSum n g / (p : ℝ) ^ (n + 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  induction n with
  | zero =>
    intro s a c g f hs _ _
    have hline : lineSum s a c g f = (p : ℝ) * ∑ x : ZMod p, g x := by
      rw [card_eq_zero.mp hs, lineSum, sum_comm]
      simp only [prod_empty, mul_one]
      have hshift (d : ZMod p) :
          (∑ x : ZMod p, g (x + c * d)) = ∑ x : ZMod p, g x :=
        Equiv.sum_comp (Equiv.addRight (c * d)) g
      simp only [hshift, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    simp only [hline, cubeSum, pow_zero, pow_one, zero_add]
    apply le_of_eq
    field_simp
  | succ n ih =>
    intro s a c g f hs hf hne
    obtain ⟨i₀, hi₀⟩ := card_pos.mp (show 0 < s.card by omega)
    let L (h : ZMod p) : ℝ :=
      lineSum (s.erase i₀) (fun i => a i - a i₀) (c - a i₀)
        (fun y => g y * g (y + (c - a i₀) * h))
        (fun i y => f i y * f i (y + (a i - a i₀) * h)) / (p : ℝ) ^ 2
    have hmean : (lineSum s a c g f / (p : ℝ) ^ 2) ^ 2 ≤
        ∑ h : ZMod p, (p : ℝ)⁻¹ * L h := by
      rw [div_pow]
      refine (div_le_div_of_nonneg_right (lineSum_sq_le s a c g f i₀ hi₀ (hf i₀ hi₀))
        (by positivity)).trans_eq ?_
      simp only [L, ← mul_sum, ← sum_div]
      field_simp
    have hweights : (∑ _h : ZMod p, (p : ℝ)⁻¹) = 1 := by
      simp [ZMod.card, nsmul_eq_mul, hp.ne']
    have hjensen : (∑ h : ZMod p, (p : ℝ)⁻¹ * L h) ^ (2 ^ n) ≤
        ∑ h : ZMod p, (p : ℝ)⁻¹ * L h ^ (2 ^ n) := by
      cases n with
      | zero => simp
      | succ m =>
        refine Real.pow_arith_mean_le_arith_mean_pow_of_even univ _ _
          (fun _ _ => by positivity) hweights ?_
        exact ⟨2 ^ m, by rw [pow_succ, Nat.mul_two]⟩
    have hnext (h : ZMod p) : L h ^ (2 ^ n) ≤
        cubeSum n (fun x => g x * g (x + (c - a i₀) * h)) / (p : ℝ) ^ (n + 1) := by
      refine ih (s.erase i₀) _ _ _ _ (by rw [card_erase_of_mem hi₀, hs]; omega) ?_ ?_
      · intro i hi x
        have his := mem_of_mem_erase hi
        rw [abs_mul]
        exact mul_le_one₀ (hf i his x) (abs_nonneg _) (hf i his _)
      · intro i hi heq
        exact hne i (mem_of_mem_erase hi) (sub_left_injective heq)
    have hscale : (∑ h : ZMod p, cubeSum n (fun x => g x * g (x + (c - a i₀) * h))) =
        cubeSum (n + 1) g := by
      rw [cubeSum]
      exact Equiv.sum_comp (Equiv.mulLeft₀ _ (sub_ne_zero.mpr (hne i₀ hi₀).symm))
        (fun h => cubeSum n (fun x => g x * g (x + h)))
    calc (lineSum s a c g f / (p : ℝ) ^ 2) ^ (2 ^ (n + 1))
        = ((lineSum s a c g f / (p : ℝ) ^ 2) ^ 2) ^ (2 ^ n) := by
          rw [← pow_mul, pow_succ' (2 : ℕ) n]
      _ ≤ (∑ h : ZMod p, (p : ℝ)⁻¹ * L h) ^ (2 ^ n) :=
          pow_le_pow_left₀ (sq_nonneg _) hmean _
      _ ≤ ∑ h : ZMod p, (p : ℝ)⁻¹ * L h ^ (2 ^ n) := hjensen
      _ ≤ ∑ h : ZMod p, (p : ℝ)⁻¹ *
          (cubeSum n (fun x => g x * g (x + (c - a i₀) * h)) / (p : ℝ) ^ (n + 1)) :=
          sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hnext h) (by positivity)
      _ = cubeSum (n + 1) g / (p : ℝ) ^ (n + 1 + 1) := by
          rw [← hscale, ← mul_sum, ← sum_div, pow_succ (p : ℝ) (n + 1)]
          field_simp

/-- Telescope the difference of two products by changing their factors in order. -/
private lemma prod_sub_prod_range (k : ℕ) (A B : ℕ → ℝ) :
    (∏ i ∈ range k, A i) - (∏ i ∈ range k, B i) =
      ∑ j ∈ range k, (A j - B j) *
        ∏ i ∈ (range k).erase j, (if i < j then A i else B i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, prod_range_succ, sum_range_succ]
    have hprefix (j : ℕ) (hj : j ∈ range k) : (A j - B j) *
        ∏ i ∈ (range (k + 1)).erase j, (if i < j then A i else B i) =
        ((A j - B j) * ∏ i ∈ (range k).erase j, (if i < j then A i else B i)) * B k := by
      have hjk := mem_range.mp hj
      have hs : (range (k + 1)).erase j = insert k ((range k).erase j) := by
        ext i
        simp only [mem_erase, mem_range, mem_insert]
        omega
      rw [hs, prod_insert (by simp), if_neg (by omega)]
      ring
    have hlast : ∏ i ∈ (range (k + 1)).erase k, (if i < k then A i else B i) =
        ∏ i ∈ range k, A i := by
      have hs : (range (k + 1)).erase k = range k := by
        ext i
        simp only [mem_erase, mem_range]
        omega
      rw [hs]
      exact prod_congr rfl fun i hi => if_pos (mem_range.mp hi)
    rw [sum_congr rfl hprefix, ← sum_mul, ← ih, hlast]
    ring

end OMA.Erdos142U3

open OMA.Erdos142U3 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R1_H2_R1.H1 := by
  intro p hp E hfree α f g1 g2 hdense
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hcard : E.card < p := by
    have hne : E ≠ univ := by
      intro he
      apply hfree
      refine ⟨0, 1, one_ne_zero, fun i _ => ?_⟩
      rw [he]
      exact mem_univ _
    simpa only [card_univ, ZMod.card] using card_lt_card (ssubset_univ_iff.mpr hne)
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα1 : α ≤ 1 := (div_le_one hp_pos).mpr (by exact_mod_cast hcard.le)
  have hp_large : 3 < p := by
    by_contra! hsmall
    have hp_le : (p : ℝ) ≤ 3 := by exact_mod_cast hsmall
    have hgap : (E.card : ℝ) + 1 ≤ (p : ℝ) := by
      exact_mod_cast (show E.card + 1 ≤ p from hcard)
    have hα_le : α ≤ 2 / 3 := by
      dsimp only [α]
      rw [div_le_iff₀ hp_pos]
      linarith
    have hsmall_cube : α ^ 3 * (p : ℝ) ≤ (2 / 3 : ℝ) ^ 3 * 3 :=
      mul_le_mul (pow_le_pow_left₀ hα0 hα_le 3) hp_le hp_pos.le (by positivity)
    norm_num at hsmall_cube
    linarith
  let indicator (x : ZMod p) : ℝ := if x ∈ E then 1 else 0
  let T (j : ℕ) : ℝ :=
    lineSum ((range 4).erase j) (fun i : ℕ => (i : ZMod p)) (j : ZMod p) f
      (fun i => if i < j then indicator else fun _ => α)
  -- Only the progressions with difference zero contribute to the indicator count.
  have hcount :
      (∑ x : ZMod p, ∑ d : ZMod p, ∏ i ∈ range 4, indicator (x + (i : ZMod p) * d)) =
        (E.card : ℝ) := by
    calc (∑ x : ZMod p, ∑ d : ZMod p, ∏ i ∈ range 4, indicator (x + (i : ZMod p) * d))
        = ∑ x : ZMod p, indicator x := by
          refine sum_congr rfl fun x _ => ?_
          rw [sum_eq_single (0 : ZMod p)]
          · simp only [mul_zero, add_zero, prod_const, card_range]
            by_cases hx : x ∈ E <;> simp [indicator, hx]
          · intro d _ hd
            obtain ⟨i, hi, hmissing⟩ : ∃ i : ℕ, i < 4 ∧ x + (i : ZMod p) * d ∉ E := by
              by_contra! hall
              exact hfree ⟨x, d, hd, hall⟩
            exact prod_eq_zero (mem_range.mpr hi) (if_neg hmissing)
          · simp
      _ = (E.card : ℝ) := by
        have hfilter : univ.filter (fun x : ZMod p => x ∈ E) = E := by
          ext x
          simp
        simp only [indicator, sum_boole, hfilter]
  have htel : (E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2 = ∑ j ∈ range 4, T j := by
    have hconst : (∑ _x : ZMod p, ∑ _d : ZMod p, ∏ _i ∈ range 4, α) =
        α ^ 4 * (p : ℝ) ^ 2 := by
      simp only [prod_const, card_range, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      ring
    rw [← hcount, ← hconst, ← sum_sub_distrib]
    dsimp only [T, lineSum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_sub_distrib]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [prod_sub_prod_range]
    refine sum_congr rfl fun j _ => ?_
    have hf (y : ZMod p) : f y = indicator y - α := rfl
    rw [hf]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    split_ifs <;> rfl
  have hcard_eq : (E.card : ℝ) = α * (p : ℝ) := by
    dsimp only [α]
    field_simp
  have hhalf : 2 * (E.card : ℝ) ≤ α ^ 4 * (p : ℝ) ^ 2 := by
    rw [hcard_eq]
    calc 2 * (α * (p : ℝ)) ≤ (α ^ 3 * (p : ℝ)) * (α * (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hdense (mul_nonneg hα0 hp_pos.le)
      _ = _ := by ring
  obtain ⟨j, hj, hj_large⟩ : ∃ j ∈ range 4, α ^ 4 * (p : ℝ) ^ 2 / 8 ≤ -T j := by
    apply exists_le_of_sum_le (nonempty_range_iff.mpr (by decide))
    rw [sum_const, card_range, nsmul_eq_mul, sum_neg_distrib, ← htel]
    push_cast
    linarith
  have hgvn : (T j / (p : ℝ) ^ 2) ^ 8 ≤ cubeSum 3 f / (p : ℝ) ^ 4 := by
    refine generalized_von_neumann 3 ((range 4).erase j) (fun i : ℕ => (i : ZMod p))
      (j : ZMod p) f (fun i => if i < j then indicator else fun _ => α) ?_ ?_ ?_
    · rw [card_erase_of_mem hj, card_range]
    · intro i _ x
      by_cases hi : i < j
      · simp only [if_pos hi]
        by_cases hx : x ∈ E <;> simp [indicator, hx]
      · simpa only [if_neg hi, abs_of_nonneg hα0] using hα1
    · intro i hi heq
      obtain ⟨hne, hir⟩ := mem_erase.mp hi
      have hi_lt := (mem_range.mp hir).trans_le (show 4 ≤ p by omega)
      have hj_lt := (mem_range.mp hj).trans_le (show 4 ≤ p by omega)
      exact hne (by simpa only [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] using
        (ZMod.natCast_eq_natCast_iff' i j p).mp heq)
  have hlarge : α ^ 4 / 8 ≤ -(T j / (p : ℝ) ^ 2) := by
    rw [← neg_div, le_div_iff₀ (pow_pos hp_pos 2)]
    calc α ^ 4 / 8 * (p : ℝ) ^ 2 = α ^ 4 * (p : ℝ) ^ 2 / 8 := by ring
      _ ≤ _ := hj_large
  have hnonneg : 0 ≤ α ^ 4 / 8 := div_nonneg (pow_nonneg hα0 4) (by norm_num)
  have hpow := pow_le_pow_left₀ hnonneg hlarge 8
  rw [Even.neg_pow (by decide : Even (8 : ℕ))] at hpow
  have h := hpow.trans hgvn
  rw [le_div_iff₀ (pow_pos hp_pos 4), mul_comm] at h
  exact h
