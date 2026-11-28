import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R4.H1.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R4.H1
-- Credit: @jktcv2kz4f-cyber

/-!
# Gowers U^3 generalized von Neumann and inverse-to-subprogression reduction for 4-AP potential descent
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H1_R2

open Erdos142 Filter Real
open scoped Topology

/-- Gowers `U^3` generalized von Neumann inequality on `ZMod p`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∀ (c₀ c₁ c₂ c₃ : ZMod p),
      c₀ ≠ c₁ → c₀ ≠ c₂ → c₀ ≠ c₃ → c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ →
    ∀ (f₀ f₁ f₂ f₃ : ZMod p → ℝ),
      (∀ x, |f₀ x| ≤ 1) → (∀ x, |f₁ x| ≤ 1) → (∀ x, |f₂ x| ≤ 1) →
      (∑ x : ZMod p, ∑ d : ZMod p,
        f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d)) ^ 8 ≤
      (p : ℝ) ^ 12 * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f₃ x * f₃ (x + h₁) * f₃ (x + h₂) * f₃ (x + h₁ + h₂) *
        f₃ (x + h₃) * f₃ (x + h₁ + h₃) * f₃ (x + h₂ + h₃) * f₃ (x + h₁ + h₂ + h₃)

/-- Amplified Gowers `U^3` inverse-to-subprogression density increment for `k = 4`:
when `S ⊆ [1, N]` embedded in a Bertrand prime `ZMod p` (`2N < p ≤ 4N`) has large
Gowers `U^3` cube sum, `S` admits a subprogression on which `log(2N/|S|)` contracts
by a fixed factor `1 - eta` with log-log length loss at most `K * p ^ beta`. -/
def H2 : Prop :=
  ∃ (β η K T R₀ : ℝ), 0 < β ∧ β < 1 ∧ 0 < η ∧ η < 1 ∧ 0 < K ∧
    ∀ (N p : ℕ) [Fact p.Prime] (S : Finset ℕ),
      2 ≤ N → 2 * N < p → p ≤ 4 * N → S ⊆ Finset.Icc 1 N → 0 < S.card →
      let Smod : Finset (ZMod p) := S.image (Nat.cast : ℕ → ZMod p)
      let α : ℝ := (Smod.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ Smod then (1 : ℝ) else 0) - α
      (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) →
      let lp := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
      T < lp → K * lp ^ β + R₀ ≤ Real.log (Real.log (N : ℝ)) →
      ∃ (a q M : ℕ), 0 < q ∧ 2 ≤ M ∧
        (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
        let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * q ∈ S)
        let u := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
        0 < U.card ∧ u ≤ (1 - η) * lp ∧
          Real.log (Real.log (N : ℝ)) - K * lp ^ β ≤ Real.log (Real.log (M : ℝ))

lemma lift_zmod_ap {k N p : ℕ} (hk : 2 ≤ k) (hp : 2 * N < p) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N)
    (hmod : ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i < k, a + (i : ZMod p) * d ∈ S.image (Nat.cast : ℕ → ZMod p)) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  classical
  obtain ⟨a, d, hd, hAP⟩ := hmod
  have hmem : ∀ i : ℕ, i < k → ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := by
    intro i hi
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (hAP i hi)
    exact ⟨x, hx, he⟩
  choose! x hxS hxmod using hmem
  have hxbd : ∀ i < k, 1 ≤ x i ∧ x i ≤ N := fun i hi => Finset.mem_Icc.mp (hS (hxS i hi))
  have hx01 : x 0 ≠ x 1 := by
    intro heq
    have h0 := hxmod 0 (by omega)
    have h1 := hxmod 1 (by omega)
    rw [heq] at h0
    have : a + (0 : ℕ) * d = a + (1 : ℕ) * d := h0.symm.trans h1
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at this
    exact hd (by linear_combination -this)
  have hmid : ∀ i, i + 2 < k → 2 * x (i + 1) = x i + x (i + 2) := by
    intro i hi
    have h0 := hxmod i (by omega)
    have h1 := hxmod (i + 1) (by omega)
    have h2 := hxmod (i + 2) hi
    have hcong : ((2 * x (i + 1) : ℕ) : ZMod p) = ((x i + x (i + 2) : ℕ) : ZMod p) := by
      push_cast
      rw [h0, h1, h2]
      push_cast
      ring
    have hmod' := (ZMod.natCast_eq_natCast_iff' _ _ p).mp hcong
    have b0 := hxbd i (by omega)
    have b1 := hxbd (i + 1) (by omega)
    have b2 := hxbd (i + 2) hi
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod'
    exact hmod'
  rcases lt_or_gt_of_ne hx01 with hlt | hgt
  · refine ⟨x 0, x 1 - x 0, by omega, fun i hi => ?_⟩
    suffices hform : ∀ j, j < k → x j = x 0 + j * (x 1 - x 0) by
      rw [← hform i hi]; exact hxS i hi
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      match j with
      | 0 => simp
      | 1 => omega
      | m + 2 =>
        have hm0 := ih m (by omega) (by omega)
        have hm1 := ih (m + 1) (by omega) (by omega)
        have hm := hmid m hj
        have : (m + 2) * (x 1 - x 0) = m * (x 1 - x 0) + 2 * (x 1 - x 0) := by ring
        have : (m + 1) * (x 1 - x 0) = m * (x 1 - x 0) + (x 1 - x 0) := by ring
        omega
  · refine ⟨x (k - 1), x 0 - x 1, by omega, fun i hi => ?_⟩
    suffices hform : ∀ j, j < k → x j + j * (x 0 - x 1) = x 0 by
      have h1 := hform (k - 1 - i) (by omega)
      have h2 := hform (k - 1) (by omega)
      have heq : x (k - 1) + i * (x 0 - x 1) = x (k - 1 - i) := by
        have hmul : (k - 1 - i) * (x 0 - x 1) + i * (x 0 - x 1) = (k - 1) * (x 0 - x 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      rw [heq]; exact hxS (k - 1 - i) (by omega)
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      match j with
      | 0 => simp
      | 1 => omega
      | m + 2 =>
        have hm0 := ih m (by omega) (by omega)
        have hm1 := ih (m + 1) (by omega) (by omega)
        have hm := hmid m hj
        have : (m + 2) * (x 0 - x 1) = m * (x 0 - x 1) + 2 * (x 0 - x 1) := by ring
        have : (m + 1) * (x 0 - x 1) = m * (x 0 - x 1) + (x 0 - x 1) := by ring
        omega

lemma embed_card_eq {N p : ℕ} (hp : 2 * N < p) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) :
    (S.image (Nat.cast : ℕ → ZMod p)).card = S.card := by
  refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
  have hxN : x < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hS hx)).2 (by omega)
  have hyN : y < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hS hy)).2 (by omega)
  have hmod := (ZMod.natCast_eq_natCast_iff' x y p).mp hxy
  rw [Nat.mod_eq_of_lt hxN, Nat.mod_eq_of_lt hyN] at hmod
  exact hmod

lemma pow_eight_eq_abs_pow_eight (x : ℝ) : x ^ 8 = |x| ^ 8 := by
  have h : (8 : ℕ) = 2 * 4 := by norm_num
  rw [h, pow_mul, pow_mul, sq_abs]

lemma sum_four_pow_eight_le {a b c d M : ℝ}
    (ha : a ^ 8 ≤ M) (hb : b ^ 8 ≤ M) (hc : c ^ 8 ≤ M) (hd : d ^ 8 ≤ M) :
    (a + b + c + d) ^ 8 ≤ 4 ^ 8 * M := by
  set m : ℝ := max (max |a| |b|) (max |c| |d|) with hm_def
  have habs : |a + b + c + d| ≤ 4 * m := by
    have h1 := abs_add_le (a + b + c) d
    have h2 := abs_add_le (a + b) c
    have h3 := abs_add_le a b
    have ha' : |a| ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
    have hb' : |b| ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
    have hc' : |c| ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    have hd' : |d| ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hm8 : m ^ 8 ≤ M := by
    rcases max_choice (max |a| |b|) (max |c| |d|) with hL | hR
    · rcases max_choice |a| |b| with ha' | hb'
      · rw [hm_def, hL, ha', ← pow_eight_eq_abs_pow_eight]; exact ha
      · rw [hm_def, hL, hb', ← pow_eight_eq_abs_pow_eight]; exact hb
    · rcases max_choice |c| |d| with hc' | hd'
      · rw [hm_def, hR, hc', ← pow_eight_eq_abs_pow_eight]; exact hc
      · rw [hm_def, hR, hd', ← pow_eight_eq_abs_pow_eight]; exact hd
  calc (a + b + c + d) ^ 8
      = |a + b + c + d| ^ 8 := pow_eight_eq_abs_pow_eight _
    _ ≤ (4 * m) ^ 8 := pow_le_pow_left₀ (abs_nonneg _) habs 8
    _ = 4 ^ 8 * m ^ 8 := by ring
    _ ≤ 4 ^ 8 * M := mul_le_mul_of_nonneg_left hm8 (by positivity)

lemma zmod_natCast_ne (p a b : ℕ) (ha : a < p) (hb : b < p) (hne : a ≠ b) :
    (a : ZMod p) ≠ (b : ZMod p) := by
  intro h
  have hmod := (ZMod.natCast_eq_natCast_iff' a b p).mp h
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  exact hne hmod

lemma gowers_u3_lower_bound
    (hvn : ∀ (p : ℕ) [Fact p.Prime],
      ∀ (c₀ c₁ c₂ c₃ : ZMod p),
        c₀ ≠ c₁ → c₀ ≠ c₂ → c₀ ≠ c₃ → c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ →
      ∀ (f₀ f₁ f₂ f₃ : ZMod p → ℝ),
        (∀ x, |f₀ x| ≤ 1) → (∀ x, |f₁ x| ≤ 1) → (∀ x, |f₂ x| ≤ 1) →
        (∑ x : ZMod p, ∑ d : ZMod p,
          f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d)) ^ 8 ≤
        (p : ℝ) ^ 12 * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f₃ x * f₃ (x + h₁) * f₃ (x + h₂) * f₃ (x + h₁ + h₂) *
          f₃ (x + h₃) * f₃ (x + h₁ + h₃) * f₃ (x + h₂ + h₃) * f₃ (x + h₁ + h₂ + h₃))
    {p : ℕ} [Fact p.Prime] (hp4 : 4 < p)
    (S : Finset (ZMod p))
    (hno : ¬ ∃ x d : ZMod p, d ≠ 0 ∧ x ∈ S ∧ x + d ∈ S ∧ x + 2 * d ∈ S ∧ x + 3 * d ∈ S)
    (hα2 : 2 ≤ (p : ℝ) * ((S.card : ℝ) / (p : ℝ)) ^ 3) :
    let α : ℝ := (S.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ S then (1 : ℝ) else 0) - α
    (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  classical
  intro α f
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hS_le_p : (S.card : ℝ) ≤ (p : ℝ) := by
    have hcard : S.card ≤ p := (Finset.card_le_univ S).trans_eq (ZMod.card p)
    exact_mod_cast hcard
  have hα_nonneg : 0 ≤ α := by positivity
  have hα_le_one : α ≤ 1 := (div_le_one hp_pos).mpr hS_le_p
  let g : ZMod p → ℝ := fun x => if x ∈ S then (1 : ℝ) else 0
  have hg_bdd : ∀ x : ZMod p, |g x| ≤ 1 := by
    intro x; by_cases hx : x ∈ S <;> simp [g, hx]
  have hα_bdd : ∀ _ : ZMod p, |α| ≤ 1 := by
    intro _; rw [abs_of_nonneg hα_nonneg]; exact hα_le_one
  have hsum_g :
      ∑ x : ZMod p, ∑ d : ZMod p, g x * g (x + d) * g (x + 2 * d) * g (x + 3 * d) =
        (p : ℝ) * α := by
    have hinner : ∀ x : ZMod p,
        ∑ d : ZMod p, g x * g (x + d) * g (x + 2 * d) * g (x + 3 * d) = g x := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · by_cases hx : x ∈ S <;> simp [g, hx]
      · intro d _ hd
        by_cases h0 : x ∈ S
        · by_cases h1 : x + d ∈ S
          · by_cases h2' : x + 2 * d ∈ S
            · by_cases h3 : x + 3 * d ∈ S
              · exact (hno ⟨x, d, hd, h0, h1, h2', h3⟩).elim
              · simp [g, h3]
            · simp [g, h2']
          · simp [g, h1]
        · simp [g, h0]
      · intro h0; exact (h0 (Finset.mem_univ 0)).elim
    simp_rw [hinner]
    have hsg : ∑ x : ZMod p, g x = (S.card : ℝ) := by simp [g]
    rw [hsg]; dsimp only [α]; field_simp
  have hsum_α : ∑ _x : ZMod p, ∑ _d : ZMod p, (α * α * α * α) = (p : ℝ) ^ 2 * α ^ 4 := by
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
  let T₀ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    g (x + 1 * d) * g (x + 2 * d) * g (x + 3 * d) * f (x + 0 * d)
  let T₁ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    α * g (x + 2 * d) * g (x + 3 * d) * f (x + 1 * d)
  let T₂ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    α * α * g (x + 3 * d) * f (x + 2 * d)
  let T₃ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    α * α * α * f (x + 3 * d)
  have htele : (p : ℝ) * α - (p : ℝ) ^ 2 * α ^ 4 = T₀ + T₁ + T₂ + T₃ := by
    rw [← hsum_g, ← hsum_α]
    simp only [T₀, T₁, T₂, T₃, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
    simp only [f, g, zero_mul, add_zero, one_mul]; ring
  have h01 : (0 : ZMod p) ≠ 1 := by
    simpa using zmod_natCast_ne p 0 1 (by omega) (by omega) (by decide)
  have h02 : (0 : ZMod p) ≠ 2 := by
    simpa using zmod_natCast_ne p 0 2 (by omega) (by omega) (by decide)
  have h03 : (0 : ZMod p) ≠ 3 := by
    simpa using zmod_natCast_ne p 0 3 (by omega) (by omega) (by decide)
  have h12 : (1 : ZMod p) ≠ 2 := by
    simpa using zmod_natCast_ne p 1 2 (by omega) (by omega) (by decide)
  have h13 : (1 : ZMod p) ≠ 3 := by
    simpa using zmod_natCast_ne p 1 3 (by omega) (by omega) (by decide)
  have h23 : (2 : ZMod p) ≠ 3 := by
    simpa using zmod_natCast_ne p 2 3 (by omega) (by omega) (by decide)
  set U : ℝ :=
    ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
      f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
      f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)
  have hT₀ : T₀ ^ 8 ≤ (p : ℝ) ^ 12 * U :=
    hvn p 1 2 3 0 h12 h13 h01.symm h23 h02.symm h03.symm g g g f hg_bdd hg_bdd hg_bdd
  have hT₁ : T₁ ^ 8 ≤ (p : ℝ) ^ 12 * U :=
    hvn p 0 2 3 1 h02 h03 h01 h23 h12.symm h13.symm (fun _ => α) g g f hα_bdd hg_bdd hg_bdd
  have hT₂ : T₂ ^ 8 ≤ (p : ℝ) ^ 12 * U :=
    hvn p 0 1 3 2 h01 h03 h02 h13 h12 h23.symm (fun _ => α) (fun _ => α) g f hα_bdd hα_bdd hg_bdd
  have hT₃ : T₃ ^ 8 ≤ (p : ℝ) ^ 12 * U :=
    hvn p 0 1 2 3 h01 h02 h03 h12 h13 h23 (fun _ => α) (fun _ => α) (fun _ => α) f
      hα_bdd hα_bdd hα_bdd
  have hsum8 : ((p : ℝ) * α - (p : ℝ) ^ 2 * α ^ 4) ^ 8 ≤ 4 ^ 8 * ((p : ℝ) ^ 12 * U) := by
    rw [htele]; exact sum_four_pow_eight_le hT₀ hT₁ hT₂ hT₃
  have hgap : (p : ℝ) ^ 2 * α ^ 4 / 2 ≤ (p : ℝ) ^ 2 * α ^ 4 - (p : ℝ) * α := by
    have hmul : 2 * ((p : ℝ) * α) ≤ (p : ℝ) ^ 2 * α ^ 4 := by
      have := mul_le_mul_of_nonneg_left hα2 (mul_nonneg hp_pos.le hα_nonneg)
      nlinarith
    linarith
  have hpow8 : ((p : ℝ) ^ 2 * α ^ 4 / 2) ^ 8 ≤ ((p : ℝ) * α - (p : ℝ) ^ 2 * α ^ 4) ^ 8 := by
    have hneg : ((p : ℝ) * α - (p : ℝ) ^ 2 * α ^ 4) ^ 8 =
        ((p : ℝ) ^ 2 * α ^ 4 - (p : ℝ) * α) ^ 8 := by ring
    rw [hneg]
    exact pow_le_pow_left₀ (by positivity) hgap 8
  have hcomb : ((p : ℝ) ^ 2 * α ^ 4 / 2) ^ 8 ≤ 4 ^ 8 * ((p : ℝ) ^ 12 * U) :=
    hpow8.trans hsum8
  have hp12 : (0 : ℝ) < (p : ℝ) ^ 12 := by positivity
  have h48 : (0 : ℝ) < (4 : ℝ) ^ 8 := by positivity
  have hfinal : (4 : ℝ) ^ 8 * (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8) ≤
      (4 : ℝ) ^ 8 * (p : ℝ) ^ 12 * U := by
    calc (4 : ℝ) ^ 8 * (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8)
        = ((p : ℝ) ^ 2 * α ^ 4 / 2) ^ 8 := by ring
      _ ≤ 4 ^ 8 * ((p : ℝ) ^ 12 * U) := hcomb
      _ = (4 : ℝ) ^ 8 * (p : ℝ) ^ 12 * U := by ring
  exact le_of_mul_le_mul_left hfinal (mul_pos h48 hp12)

lemma subprog_lt_of_strict_density {N M a q : ℕ} {S : Finset ℕ}
    (hN : 2 ≤ N) (hS : S ⊆ Finset.Icc 1 N) (hM : 2 ≤ M) (hq : 0 < q)
    (hfit : ∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N)
    (hstrict :
      let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * q ∈ S)
      max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ))) <
        max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))) :
    M < N := by
  have ha1 : 1 ≤ a := by
    have h1 := Finset.mem_Icc.mp (hfit 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
    simpa using h1.1
  have hMN_end : a + (M - 1) * q ≤ N :=
    (Finset.mem_Icc.mp (hfit M (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))).2
  have hMleN : M ≤ N := by
    have : M - 1 ≤ (M - 1) * q := Nat.le_mul_of_pos_right (M - 1) hq
    omega
  rcases hMleN.eq_or_lt with rfl | hlt
  · exfalso
    have hq1 : q = 1 := by
      by_contra hqne
      have hq2 : 2 ≤ q := by omega
      have : 2 * (M - 1) ≤ (M - 1) * q := by nlinarith
      omega
    subst hq1
    have haeq : a = 1 := by omega
    subst haeq
    have hUeq : (Finset.Icc 1 M).filter (fun i ↦ 1 + (i - 1) * 1 ∈ S) = S := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi, hmem⟩
        have h1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have heq : 1 + (i - 1) * 1 = i := by omega
        rwa [heq] at hmem
      · intro hi
        have hIcc := hS hi
        have h1 : 1 ≤ i := (Finset.mem_Icc.mp hIcc).1
        refine ⟨hIcc, ?_⟩
        have heq : 1 + (i - 1) * 1 = i := by omega
        rwa [heq]
    dsimp only at hstrict
    rw [hUeq] at hstrict
    exact lt_irrefl _ hstrict
  · exact hlt

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4.H1 := by
  intro hvn hinc
  obtain ⟨β, η, K, T₀, R₀, hβ0, hβ1, hη0, hη1, hK, hstep⟩ := hinc
  let θ : ℝ := (1 - η) ^ β
  have h1η0 : 0 < 1 - η := by linarith
  have h1η1 : 1 - η < 1 := by linarith
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos h1η0 β
  have hθ1 : θ < 1 := Real.rpow_lt_one h1η0.le h1η1 hβ0
  have h1θ0 : 0 < 1 - θ := by linarith
  let C : ℝ := K / (1 - θ)
  have hC0 : 0 < C := div_pos hK h1θ0
  have hKC : K ≤ C := by
    rw [show C = K / (1 - θ) from rfl, le_div_iff₀ h1θ0]; nlinarith
  have htel : C * θ + K = C := by dsimp [C]; field_simp [h1θ0.ne']; ring
  let A : ℝ := 1 / β
  have hA0 : 0 < A := by positivity
  have hβA : β * A = 1 := by dsimp [A]; field_simp [hβ0.ne']
  let nA : ℕ := ⌈A⌉₊
  have htend : Tendsto (fun y : ℝ => y ^ nA * Real.exp (-y)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero nA
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp
    ((tendsto_order.1 htend).2 (C ^ A / 6) (by positivity))
  let Y₀ : ℝ := max (max 2 Y₁) (max (Real.log (6 * Real.log 2) + 1) (Real.log (Real.log 4) + 1))
  let B : ℝ := max R₀ Y₀
  refine ⟨β, C, T₀, B, hβ0, hβ1, hC0, ?_⟩
  intro N S hN hS hcard hfree lp hT hbud
  have hlp2 : (2 : ℝ) ≤ lp := le_max_left _ _
  have hlp0 : 0 < lp := by linarith
  have hlpβ0 : 0 ≤ lp ^ β := Real.rpow_nonneg hlp0.le β
  have hY₀_ge2 : 2 ≤ Y₀ := le_trans (le_max_left 2 Y₁) (le_max_left _ _)
  have hB0 : 0 ≤ B := le_trans (by norm_num : (0 : ℝ) ≤ 2) (hY₀_ge2.trans (le_max_right R₀ Y₀))
  set y : ℝ := Real.log (Real.log (N : ℝ)) with hydef
  have hy_ge_B : B ≤ y := by nlinarith [mul_nonneg hC0.le hlpβ0]
  have hy_ge_Y₀ : Y₀ ≤ y := (le_max_right R₀ Y₀).trans hy_ge_B
  have hy_ge_Y₁ : Y₁ ≤ y := (le_trans (le_max_right 2 Y₁) (le_max_left _ _)).trans hy_ge_Y₀
  have hN_gt2 : 4 < N := by
    have hlog4 : Real.log (Real.log 4) < y := by
      have := le_trans (le_max_right (Real.log (6 * Real.log 2) + 1) (Real.log (Real.log 4) + 1))
        (le_max_right (max 2 Y₁) _)
      linarith
    have hlog4pos : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
    have hlogNpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have h1 : Real.log 4 < Real.log (N : ℝ) := (Real.log_lt_log_iff hlog4pos hlogNpos).mp hlog4
    have h2 : (4 : ℝ) < (N : ℝ) :=
      (Real.log_lt_log_iff (by norm_num) (by exact_mod_cast (by omega : 0 < N))).mp h1
    exact_mod_cast h2
  have hexpy : Real.exp y = Real.log (N : ℝ) := by
    rw [hydef, Real.exp_log (Real.log_pos (by exact_mod_cast (by omega : 1 < N)))]
  have hlp_le_logN : lp ≤ Real.log (N : ℝ) / 6 := by
    have h1 : C * lp ^ β ≤ y := by linarith
    have h2 : lp ^ β ≤ y / C := (le_div_iff₀' hC0).mpr h1
    have h3 : lp ≤ (y / C) ^ A := by
      have := Real.rpow_le_rpow hlpβ0 h2 hA0.le
      rw [← Real.rpow_mul hlp0.le, hβA, Real.rpow_one] at this
      exact this
    have h4 : (y / C) ^ A = y ^ A / C ^ A :=
      Real.div_rpow (by linarith) hC0.le A
    have h5 : y ^ A * Real.exp (-y) ≤ C ^ A / 6 := by
      have hy1 : (1 : ℝ) ≤ y := by linarith
      have hpow_le : y ^ A ≤ y ^ nA := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hy1 (Nat.le_ceil A)
      exact (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos (-y)).le).trans (hY₁ y hy_ge_Y₁).le
    have h6 : y ^ A ≤ (C ^ A / 6) * Real.exp y := by
      have := mul_le_mul_of_nonneg_right h5 (Real.exp_pos y).le
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
      exact this
    have hCA0 : 0 < C ^ A := Real.rpow_pos_of_pos hC0 A
    rw [h4] at h3; rw [hexpy] at h6
    have h7 : y ^ A / C ^ A ≤ Real.log (N : ℝ) / 6 := by
      rw [div_le_iff₀ hCA0]
      linarith
    exact h3.trans h7
  have hlog2_le : Real.log 2 ≤ Real.log (N : ℝ) / 6 := by
    have h62 : 0 < 6 * Real.log 2 := by positivity
    have hlt : Real.log (6 * Real.log 2) < y := by
      have := le_trans (le_max_left (Real.log (6 * Real.log 2) + 1) (Real.log (Real.log 4) + 1))
        (le_max_right (max 2 Y₁) _)
      linarith
    have hexp := Real.exp_lt_exp.mpr hlt
    rw [Real.exp_log h62, hexpy] at hexp
    linarith
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  haveI : Fact p.Prime := ⟨hp⟩
  let Smod : Finset (ZMod p) := S.image (Nat.cast : ℕ → ZMod p)
  have hScard : Smod.card = S.card := embed_card_eq hlo hS
  have hno_mod : ¬ ∃ x d : ZMod p, d ≠ 0 ∧ x ∈ Smod ∧ x + d ∈ Smod ∧ x + 2 * d ∈ Smod ∧ x + 3 * d ∈ Smod := by
    rintro ⟨x, d, hd, h0, h1, h2, h3⟩
    apply hfree
    refine lift_zmod_ap (by decide : 2 ≤ 4) hlo hS ⟨x, d, hd, fun i hi => ?_⟩
    interval_cases i
    · simpa only [Nat.cast_zero, zero_mul, add_zero] using h0
    · simpa only [Nat.cast_one, one_mul] using h1
    · simpa only [Nat.cast_ofNat] using h2
    · simpa only [Nat.cast_ofNat] using h3
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hcard
  have hS_lb : 2 * (N : ℝ) * Real.exp (-lp) ≤ (S.card : ℝ) := by
    have hlogle : Real.log (2 * (N : ℝ) / (S.card : ℝ)) ≤ lp := le_max_right _ _
    have hexp := Real.exp_le_exp.mpr hlogle
    rw [Real.exp_log (by positivity)] at hexp
    have hmul := (div_le_iff₀ hS_pos).mp hexp
    have h1 := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (-lp)).le
    have h2 : Real.exp (-lp) * (Real.exp lp * (S.card : ℝ)) = (S.card : ℝ) := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    linarith
  have hα_lb : (1 / 2 : ℝ) * Real.exp (-lp) ≤ (Smod.card : ℝ) / (p : ℝ) := by
    rw [hScard, le_div_iff₀ hp_pos]
    have hp4 : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (by omega : p ≤ 4 * N)
    calc (1 / 2 : ℝ) * Real.exp (-lp) * (p : ℝ)
        ≤ (1 / 2 : ℝ) * Real.exp (-lp) * (4 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hp4 (by positivity)
      _ = 2 * (N : ℝ) * Real.exp (-lp) := by ring
      _ ≤ (S.card : ℝ) := hS_lb
  have hα2 : 2 ≤ (p : ℝ) * ((Smod.card : ℝ) / (p : ℝ)) ^ 3 := by
    have hcube := pow_le_pow_left₀ (by positivity) hα_lb 3
    have h2Np : 2 * (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast hlo.le
    have h1 : (2 * (N : ℝ)) * ((1 / 2 : ℝ) * Real.exp (-lp)) ^ 3 ≤
        (p : ℝ) * ((Smod.card : ℝ) / (p : ℝ)) ^ 3 :=
      mul_le_mul h2Np hcube (by positivity) hp_pos.le
    refine le_trans ?_ h1
    have hexp_ge : 8 ≤ (N : ℝ) * Real.exp (-3 * lp) := by
      have hlog8 : Real.log 8 ≤ Real.log (N : ℝ) - 3 * lp := by
        have h8 : Real.log 8 = 3 * Real.log 2 := by
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
        linarith
      have he := Real.exp_le_exp.mpr hlog8
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 8), sub_eq_add_neg, Real.exp_add,
        Real.exp_log hN_pos] at he
      simpa only [neg_mul] using he
    have hcube_eq : (2 * (N : ℝ)) * ((1 / 2 : ℝ) * Real.exp (-lp)) ^ 3 =
        (1 / 4 : ℝ) * ((N : ℝ) * Real.exp (-3 * lp)) := by
      rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    rw [hcube_eq]
    linarith
  have hu3 := gowers_u3_lower_bound hvn (by omega : 4 < p) Smod hno_mod hα2
  have hKbud : K * lp ^ β + R₀ ≤ y := by
    have h1 : K * lp ^ β ≤ C * lp ^ β := mul_le_mul_of_nonneg_right hKC hlpβ0
    have h2 : R₀ ≤ B := le_max_left R₀ Y₀
    linarith
  obtain ⟨a, q, M, hq, hM, hfit, hUcard, hu_le, hloss⟩ :=
    hstep N p S hN hlo (by omega) hS hcard hu3 hT hKbud
  let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * q ∈ S)
  set u : ℝ := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ))) with hudef
  have hu_lt : u < lp := by nlinarith
  have hMltN : M < N := subprog_lt_of_strict_density hN hS hM hq hfit hu_lt
  have hu0 : 0 ≤ u := le_trans (by norm_num) (le_max_left 2 _)
  have huβ : u ^ β ≤ θ * lp ^ β := by
    calc u ^ β ≤ ((1 - η) * lp) ^ β := Real.rpow_le_rpow hu0 hu_le hβ0.le
      _ = θ * lp ^ β := Real.mul_rpow h1η0.le hlp0.le
  have hpot : Real.log (Real.log (N : ℝ)) - C * lp ^ β ≤ Real.log (Real.log (M : ℝ)) - C * u ^ β := by
    have h1 : C * u ^ β ≤ C * θ * lp ^ β := by
      have := mul_le_mul_of_nonneg_left huβ hC0.le; linarith
    have h2 : C * θ * lp ^ β + K * lp ^ β = C * lp ^ β := by
      calc C * θ * lp ^ β + K * lp ^ β = (C * θ + K) * lp ^ β := by ring
        _ = C * lp ^ β := by rw [htel]
    linarith
  exact ⟨a, q, M, hq, hM, hMltN, hfit, hUcard, hpot⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H1_R2
