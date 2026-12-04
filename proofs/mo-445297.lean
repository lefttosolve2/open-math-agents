import OMAStatements.S_mo_445297

/-!
# Exact interval for the sampled objective

Source: https://mathoverflow.net/questions/445297 by 0xbadf00d (CC BY-SA).
Credit: @thomasharvey94.
-/
open OMA.S_mo_445297

private theorem extremes (g e t : ℝ) (hg : 0 ≤ g) (ht : 0 ≤ t) (he : t ≤ e) :
    |min g e - g| ≤ |t - g| ∧ |t - g| ≤ |(if e ≤ 2*g then 0 else e) - g| := by
  constructor
  · rcases le_total g e with h | h
    · simp [min_eq_left h]
    · rw [min_eq_right h, abs_of_nonpos (by linarith : e-g ≤ 0),
        abs_of_nonpos (by linarith : t-g ≤ 0)]
      linarith
  · split_ifs with h
    · simpa [abs_le, abs_of_nonneg hg] using (show -g ≤ t-g ∧ t-g ≤ g by constructor <;> linarith)
    · rw [abs_of_nonneg (by linarith : 0 ≤ e-g), abs_le]
      constructor <;> linarith

private theorem sharp : sharpInterval := by
  intro k hk p hp s v e g hg he _hv
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases h : i ∈ s
    · simp [h, lowerChoice]
    · simp [h, lowerChoice, (hg i).1, (he i).1]
  · intro i
    by_cases h : i ∈ s
    · simp [h, upperChoice]
    · simp only [h, if_false, upperChoice]
      split_ifs <;> simp [(he i).1]
  · intro f hf
    have point (i : Fin k) :
        |lowerChoice s v e g i - g i| ^ p ≤ |f i - g i| ^ p ∧
        |f i - g i| ^ p ≤ |upperChoice s v e g i - g i| ^ p := by
      have hi := hf i
      by_cases h : i ∈ s
      · simp only [h, if_true] at hi
        simp [h, lowerChoice, upperChoice, hi]
      · simp only [h, if_false] at hi
        obtain ⟨ha, hb⟩ := extremes _ _ _ (hg i).1 hi.1 hi.2
        simpa [lowerChoice, upperChoice, h] using
          And.intro (Real.rpow_le_rpow (abs_nonneg _) ha (by linarith : 0 ≤ p))
            (Real.rpow_le_rpow (abs_nonneg _) hb (by linarith : 0 ≤ p))
    have ha : loss p g (lowerChoice s v e g) ≤ loss p g f :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => (point i).1) (by positivity)
    have hb : loss p g f ≤ loss p g (upperChoice s v e g) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => (point i).2) (by positivity)
    refine ⟨ha, hb, ?_⟩
    intro I q hq
    obtain ⟨hl, hr⟩ := abs_le.mp hq
    constructor <;> linarith

namespace SparseCacheProof
theorem shifted_eq {k : ℕ} (I : Finset (Fin k)) (g : Fin k → ℝ) (e : ℝ) :
    shifted I g e = ∑ i ∈ I, (g i-e)^2 := by
  unfold shifted
  simp_rw [sub_sq]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem replace_on {k : ℕ} (s : Finset (Fin k)) (base actual : Fin k → ℝ) :
    (∑ i, if i ∈ s then actual i else base i) =
      (∑ i, base i) + ∑ i ∈ s, (actual i - base i) := by
  classical
  conv_lhs =>
    arg 2; intro i
    rw [show (if i ∈ s then actual i else base i) =
      base i + (if i ∈ s then actual i - base i else 0) by split_ifs <;> ring]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  simp

theorem low_sum {k : ℕ} (g : Fin k → ℝ) (e : ℝ) :
    (∑ i, lowerWeight (g i) e) = shifted Finset.univ g e - shifted (below g e) g e := by
  simp only [shifted_eq, below, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold lowerWeight
  split_ifs <;> ring

theorem high_sum {k : ℕ} (g : Fin k → ℝ) (e : ℝ) :
    (∑ i, upperWeight (g i) e) = (∑ i, (g i)^2) + shifted (below g (e/2)) g e -
      ∑ i ∈ below g (e/2), (g i)^2 := by
  simp only [shifted_eq, below, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold upperWeight
  split_ifs <;> ring

theorem cache_identity {k : ℕ} (s : Finset (Fin k)) (v g : Fin k → ℝ) (e : ℝ) :
    ((∑ i, |(if i ∈ s then v i else min (g i) e) - g i| ^ (2:ℝ))/k =
      lowerCached s v g e) ∧
    ((∑ i, |(if i ∈ s then v i else if e ≤ 2*g i then 0 else e) - g i| ^ (2:ℝ))/k =
      upperCached s v g e) := by
  simp only [Real.rpow_two, sq_abs]
  constructor
  · unfold lowerCached
    rw [← low_sum, ← replace_on]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ s
    · simp [h]
    · rcases lt_or_ge (g i) e with hg | hg
      · simp [h, lowerWeight, hg, min_eq_left (le_of_lt hg)]
      · simp [h, lowerWeight, not_lt.mpr hg, min_eq_right hg]
        ring
  · unfold upperCached
    rw [← high_sum, ← replace_on]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ s
    · simp [h]
    · simp only [h, if_false, upperWeight]
      split_ifs <;> linarith


end SparseCacheProof

theorem OMA.solution : type_of% @OMA.S_mo_445297.main :=
  ⟨sharp, fun _ s v g e => SparseCacheProof.cache_identity s v g e⟩
