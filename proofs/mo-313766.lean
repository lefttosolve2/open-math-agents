import OMAStatements.S_mo_313766
import Mathlib

open OMA.S_mo_313766
open Filter Topology

lemma hv15_tn (t C : ℝ) (ht : 0 < t) (hC : 0 < C) (h : ∀ n : ℕ, C⁻¹ ≤ t ^ n ∧ t ^ n ≤ C) : t = 1 := by
  rcases lt_trichotomy t 1 with h1 | h1 | h1
  · exfalso
    have h2 : 1 < t⁻¹ := one_lt_inv₀ ht |>.mpr h1
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h2
    have := (h n).1
    rw [inv_pow] at hn
    have h3 : (t ^ n)⁻¹ ≤ C :=
      calc (t ^ n)⁻¹ ≤ (C⁻¹)⁻¹ := inv_anti₀ (by positivity) this
        _ = C := inv_inv C
    linarith
  · exact h1
  · exfalso
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h1
    linarith [(h n).2]

lemma hv15_key (f : Potential) (p : ℝ) (h : Gibbs f p) :
    p = 1 / (1 + Real.exp (f (fun _ => false) - f (fun _ => true))) := by
  obtain ⟨hp0, hp1, C, P, hC, hG⟩ := h
  have hconst : ∀ (b : Bool) (n : ℕ),
      C⁻¹ ≤ (if b then p else 1 - p) ^ n / Real.exp (-(n:ℝ) * P + n * f (fun _ => b)) ∧
      (if b then p else 1 - p) ^ n / Real.exp (-(n:ℝ) * P + n * f (fun _ => b)) ≤ C := by
    intro b n
    have := hG (fun _ => b) n
    simp only [Finset.prod_const, Finset.card_range] at this
    have hs : ∀ i, shiftBy i (fun _ => b) = fun _ => b := fun i => rfl
    simp only [hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    exact this
  have hpos : ∀ b : Bool, 0 < (if b then p else 1 - p) := by
    intro b
    have h1 := (hconst b 1).1
    have hnn : 0 ≤ (if b then p else 1 - p) := by
      cases b <;> simp <;> linarith
    rcases eq_or_lt_of_le hnn with h0 | h0
    · rw [← h0] at h1
      simp at h1
      linarith [inv_pos.mpr hC]
    · exact h0
  have hp : 0 < p := by simpa using hpos true
  have hq : 0 < 1 - p := by simpa using hpos false
  set a := f (fun _ => true)
  set c := f (fun _ => false)
  set t := p / (1 - p) * Real.exp (c - a) with ht
  have htpos : 0 < t := by positivity
  have htn : ∀ n : ℕ, (C ^ 2)⁻¹ ≤ t ^ n ∧ t ^ n ≤ C ^ 2 := by
    intro n
    have hA := hconst true n
    have hB := hconst false n
    simp only [if_true, Bool.false_eq_true, if_false] at hA hB
    have e : t ^ n = (p ^ n / Real.exp (-(n:ℝ) * P + n * a)) /
        ((1 - p) ^ n / Real.exp (-(n:ℝ) * P + n * c)) := by
      rw [ht, mul_pow, div_pow, ← Real.exp_nat_mul]
      have : Real.exp (-(n:ℝ) * P + n * c) = Real.exp (-(n:ℝ) * P + n * a) * Real.exp (n * (c - a)) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      field_simp
    rw [e]
    have hBpos : 0 < (1 - p) ^ n / Real.exp (-(n:ℝ) * P + n * c) := by positivity
    have hApos : 0 < p ^ n / Real.exp (-(n:ℝ) * P + n * a) := by positivity
    constructor
    · rw [le_div_iff₀ hBpos]
      calc (C ^ 2)⁻¹ * ((1 - p) ^ n / Real.exp (-(n:ℝ) * P + n * c))
          ≤ (C ^ 2)⁻¹ * C := mul_le_mul_of_nonneg_left hB.2 (by positivity)
        _ = C⁻¹ := by field_simp
        _ ≤ _ := hA.1
    · rw [div_le_iff₀ hBpos]
      calc p ^ n / Real.exp (-(n:ℝ) * P + n * a) ≤ C := hA.2
        _ = C ^ 2 * C⁻¹ := by field_simp
        _ ≤ C ^ 2 * ((1 - p) ^ n / Real.exp (-(n:ℝ) * P + n * c)) :=
          mul_le_mul_of_nonneg_left hB.1 (by positivity)
  have h1 := hv15_tn t (C ^ 2) htpos (by positivity) htn
  rw [ht] at h1
  have he := Real.exp_pos (c - a)
  field_simp at h1
  field_simp
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_313766.main := by
  intro f g p q hf hg hfg
  have hp : (fun n => entropy (p n)) = fun n =>
      entropy (1 / (1 + Real.exp (f n (fun _ => false) - f n (fun _ => true)))) := by
    funext n; rw [← hv15_key (f n) (p n) (hf n)]
  rw [hp, hv15_key g q hg]
  have hc : Continuous fun φ : Potential =>
      entropy (1 / (1 + Real.exp (φ (fun _ => false) - φ (fun _ => true)))) := by
    have e0 : Continuous fun φ : Potential => φ (fun _ => false) :=
      (continuous_apply _).comp (BoundedContinuousFunction.continuous_coe (α := Shift) (β := ℝ))
    have e1 : Continuous fun φ : Potential => φ (fun _ => true) :=
      (continuous_apply _).comp (BoundedContinuousFunction.continuous_coe (α := Shift) (β := ℝ))
    have hs : Continuous fun φ : Potential =>
        1 / (1 + Real.exp (φ (fun _ => false) - φ (fun _ => true))) := by
      apply Continuous.div continuous_const
      · exact continuous_const.add (Real.continuous_exp.comp (e0.sub e1))
      · intro φ; positivity
    unfold entropy
    exact (Real.continuous_negMulLog.comp hs).add
      (Real.continuous_negMulLog.comp (continuous_const.sub hs))
  exact (hc.tendsto g).comp hfg
