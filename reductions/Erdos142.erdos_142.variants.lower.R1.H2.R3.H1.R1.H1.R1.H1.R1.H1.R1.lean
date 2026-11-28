import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1.R1.H1.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1.R1.H1
-- Credit: @jktcv2kz4f-cyber

/-!
# Gowers U^3 generalized von Neumann reduction for 4-AP-free sets in ZMod p
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1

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

/-- Gowers `U^3` inverse 4-AP extraction on `ZMod p` at stretched-exponential density. -/
def H2 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ε < 1 ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
    ∀ E : Finset (ZMod p),
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) < (E.card : ℝ) →
      (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) →
      ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E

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

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1.H1 := by
  intro hvn hinv
  obtain ⟨C, c, ε, hC, hc, hε0, hε1, hP⟩ := hinv
  have hlog : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun p : ℕ => Real.log (p : ℝ) ^ (1 - ε)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - ε)).comp hlog
  have hev : ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := by
    filter_upwards [hP, eventually_ge_atTop (5 : ℕ),
      hlog.eventually_ge_atTop (max 2 (2 * Real.log (2 / C ^ 3) + 2)),
      hpow.eventually_ge_atTop (6 * c)] with p hpP hp5 hlog_big hpow_big hp_prime
    haveI : Fact p.Prime := ⟨hp_prime⟩
    intro E hfree
    by_contra hgt
    push Not at hgt
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hlog2 : 2 ≤ Real.log (p : ℝ) := (le_max_left _ _).trans hlog_big
    have hlog_pos : 0 < Real.log (p : ℝ) := by linarith
    have hno4 : ¬ ∃ x d : ZMod p, d ≠ 0 ∧ x ∈ E ∧ x + d ∈ E ∧ x + 2 * d ∈ E ∧ x + 3 * d ∈ E := by
      rintro ⟨x, d, hd, h0, h1, h2, h3⟩
      apply hfree; refine ⟨x, d, hd, fun i hi => ?_⟩
      interval_cases i
      · simpa only [Nat.cast_zero, zero_mul, add_zero] using h0
      · simpa only [Nat.cast_one, one_mul] using h1
      · simpa only [Nat.cast_ofNat] using h2
      · simpa only [Nat.cast_ofNat] using h3
    have hsplit : Real.log (p : ℝ) = Real.log (p : ℝ) ^ ε * Real.log (p : ℝ) ^ (1 - ε) := by
      rw [← Real.rpow_add hlog_pos, add_sub_cancel, Real.rpow_one]
    have hce : 3 * c * Real.log (p : ℝ) ^ ε ≤ Real.log (p : ℝ) / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hpow_big (Real.rpow_nonneg hlog_pos.le ε)
      rw [← hsplit] at h1
      have hcomm : Real.log (p : ℝ) ^ ε * (6 * c) = 2 * (3 * c * Real.log (p : ℝ) ^ ε) := by ring
      rw [hcomm] at h1; linarith
    have hlog_tail : Real.log (2 / C ^ 3) ≤ Real.log (p : ℝ) / 2 := by
      have := (le_max_right (2 : ℝ) _).trans hlog_big; linarith
    have hα_lb : C * Real.exp (-c * Real.log (p : ℝ) ^ ε) ≤ (E.card : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      calc C * Real.exp (-c * Real.log (p : ℝ) ^ ε) * (p : ℝ)
          = C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := by ring
        _ ≤ (E.card : ℝ) := hgt.le
    have hα2 : 2 ≤ (p : ℝ) * ((E.card : ℝ) / (p : ℝ)) ^ 3 := by
      have hcube := pow_le_pow_left₀ (by positivity) hα_lb 3
      have hmul := mul_le_mul_of_nonneg_left hcube hp_pos.le
      refine le_trans ?_ hmul
      rw [mul_pow, ← Real.exp_nat_mul]
      have hexp_ge : 2 / C ^ 3 ≤ (p : ℝ) * Real.exp (-3 * c * Real.log (p : ℝ) ^ ε) := by
        have hlog_ineq : Real.log (2 / C ^ 3) ≤ Real.log (p : ℝ) + (-3 * c * Real.log (p : ℝ) ^ ε) := by linarith
        have he := Real.exp_le_exp.mpr hlog_ineq
        rw [Real.exp_log (by positivity), Real.exp_add, Real.exp_log hp_pos] at he
        exact he
      have hrew : ((3 : ℕ) : ℝ) * (-c * Real.log (p : ℝ) ^ ε) = -3 * c * Real.log (p : ℝ) ^ ε := by push_cast; ring
      rw [hrew]
      have h1 := mul_le_mul_of_nonneg_right hexp_ge (pow_pos hC 3).le
      rw [div_mul_cancel₀ _ (pow_pos hC 3).ne'] at h1
      linarith
    have hu3 := gowers_u3_lower_bound hvn (by omega : 4 < p) E hno4 hα2
    exact hfree (hpP E hgt hu3)
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hev
  let P₁ : ℕ := max P₀ 3
  let C' : ℝ := max C (Real.exp (c * Real.log (P₁ : ℝ) ^ ε))
  have hC' : 0 < C' := lt_of_lt_of_le hC (le_max_left _ _)
  refine ⟨C', c, ε, hC', hc, hε0, fun p hp hp3 E hfree => ?_⟩
  by_cases hbig : P₀ ≤ p
  · exact (hP₀ p hbig hp E hfree).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg p)) (Real.exp_pos _).le)
  · have hple : p ≤ P₁ := by omega
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    haveI : Fact p.Prime := ⟨hp⟩
    have hE_le : (E.card : ℝ) ≤ (p : ℝ) := by
      have hc' : E.card ≤ p := (Finset.card_le_univ E).trans_eq (ZMod.card p)
      exact_mod_cast hc'
    have hlog_mono : Real.log (p : ℝ) ≤ Real.log (P₁ : ℝ) :=
      Real.log_le_log hp_pos (by exact_mod_cast hple)
    have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hrpow_mono : Real.log (p : ℝ) ^ ε ≤ Real.log (P₁ : ℝ) ^ ε :=
      Real.rpow_le_rpow hlog0 hlog_mono hε0.le
    have hexp_ge : 1 ≤ C' * Real.exp (-c * Real.log (p : ℝ) ^ ε) := by
      have h1 : Real.exp (c * Real.log (p : ℝ) ^ ε) ≤ C' :=
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrpow_mono hc.le)).trans (le_max_right _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-c * Real.log (p : ℝ) ^ ε)).le
      have h3 : Real.exp (c * Real.log (p : ℝ) ^ ε) * Real.exp (-c * Real.log (p : ℝ) ^ ε) = 1 := by
        rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
      linarith
    calc (E.card : ℝ) ≤ (p : ℝ) := hE_le
      _ = (p : ℝ) * 1 := (mul_one _).symm
      _ ≤ (p : ℝ) * (C' * Real.exp (-c * Real.log (p : ℝ) ^ ε)) :=
          mul_le_mul_of_nonneg_left hexp_ge (Nat.cast_nonneg p)
      _ = C' * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1
