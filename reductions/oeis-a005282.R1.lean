import OMAStatements.S_oeis_a005282

/-!
Source: https://oeis.org/A005282
Credit: @majdi19

A candidate larger than the current term is blocked exactly when it
completes an equality with three old terms. Measure the initial run of
blocked candidates using only the existing prefix. A clipped mean and a
uniform tail bound then give the conjectured growth by telescoping.
-/

namespace OMA.R_oeis_a005282_R1

open Asymptotics Filter Finset OMA.S_oeis_a005282
open scoped Topology

private theorem step_progress {a : ℕ → ℕ} (ha : IsMianChowla a) {n : ℕ} (hn : 1 ≤ n) :
    a n < a (n + 1) := (ha.2 n hn).1.1

private theorem prefix_le {a : ℕ → ℕ} (ha : IsMianChowla a) {i n : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n) : a i ≤ a n := by
  have hmono : Monotone (fun k : ℕ => a (k + 1)) :=
    (strictMono_nat_of_lt_succ fun k => step_progress ha (show 1 ≤ k + 1 by omega)).monotone
  have h := hmono (show i - 1 ≤ n - 1 by omega)
  simpa only [Nat.sub_add_cancel hi, Nat.sub_add_cancel (hi.trans hin)] using h

private theorem prefix_distinct {a : ℕ → ℕ} (ha : IsMianChowla a) {n : ℕ} (hn : 1 ≤ n) :
    SumsDistinct a n := by
  obtain rfl | hn' := eq_or_lt_of_le hn
  · intro i j k l hi hij hj hk hkl hl _
    omega
  let r := n - 1
  have hr : 1 ≤ r := by omega
  have he : r + 1 = n := by omega
  have h := (ha.2 r hr).1.2
  rw [he, Function.update_eq_self] at h
  exact h

private theorem extension_iff {a : ℕ → ℕ} (ha : IsMianChowla a) {n m : ℕ}
    (hn : 1 ≤ n) (hm : a n < m) :
    SumsDistinct (Function.update a (n + 1) m) (n + 1) ↔
      ¬ ∃ i j k : ℕ, 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ k ∧ k ≤ n ∧ m + a i = a j + a k := by
  let b := Function.update a (n + 1) m
  have hb : b (n + 1) = m := Function.update_self _ _ _
  have hold (i : ℕ) (hi : i ≤ n) : b i = a i := Function.update_of_ne (by omega) _ _
  have cases_index {i : ℕ} (hi : i ≤ n + 1) : i ≤ n ∨ i = n + 1 := by omega
  change SumsDistinct b (n + 1) ↔ _
  constructor
  · intro hd ⟨i, j, k, hi, hi', hj, hjk, hk, h⟩
    have he : b i + b (n + 1) = b j + b k := by
      rw [hold i hi', hb, hold j (hjk.trans hk), hold k hk, add_comm (a i) m]
      exact h
    have := (hd i (n + 1) j k hi (by omega) le_rfl hj hjk (by omega) he).2
    omega
  · intro hfree i j k l hi hij hj hk hkl hl he
    rcases cases_index hj with hj' | rfl <;> rcases cases_index hl with hl' | rfl
    · rw [hold i (hij.trans hj'), hold j hj', hold k (hkl.trans hl'), hold l hl'] at he
      exact prefix_distinct ha hn i j k l hi hij hj' hk hkl hl' he
    · rw [hold i (hij.trans hj'), hold j hj', hb] at he
      rcases cases_index hkl with hk' | rfl
      · rw [hold k hk'] at he
        exact (hfree ⟨k, i, j, hk, hk', hi, hij, hj', by omega⟩).elim
      · rw [hb] at he
        have hia := prefix_le ha hi (hij.trans hj')
        have hja := prefix_le ha (hi.trans hij) hj'
        omega
    · rw [hold k (hkl.trans hl'), hold l hl', hb] at he
      rcases cases_index hij with hi' | rfl
      · rw [hold i hi'] at he
        exact (hfree ⟨i, k, l, hi, hi', hk, hkl, hl', by omega⟩).elim
      · rw [hb] at he
        have hka := prefix_le ha hk (hkl.trans hl')
        have hla := prefix_le ha (hk.trans hkl) hl'
        omega
    · rw [hb, add_left_inj] at he
      rcases cases_index hij with hi' | hi' <;> rcases cases_index hkl with hk' | hk'
      · rw [hold i hi', hold k hk'] at he
        have h := prefix_distinct ha hn i i k k hi le_rfl hi' hk le_rfl hk' (by omega)
        exact ⟨h.1, rfl⟩
      · rw [hold i hi', hk', hb] at he
        have hia := prefix_le ha hi hi'
        omega
      · rw [hi', hb, hold k hk'] at he
        have hka := prefix_le ha hk hk'
        omega
      · exact ⟨hi'.trans hk'.symm, rfl⟩

private theorem first_free {a : ℕ → ℕ} (ha : IsMianChowla a) {n : ℕ} (hn : 1 ≤ n) :
    (sInf {d : ℕ | 0 < d ∧ ¬ ∃ i j k : ℕ,
      1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ k ∧ k ≤ n ∧ (a n + d) + a i = a j + a k}) =
      a (n + 1) - a n := by
  have hnext := ha.2 n hn
  have hlt := hnext.1.1
  have hf := (extension_iff ha hn hlt).1 hnext.1.2
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨by omega, ?_⟩
    rwa [show a n + (a (n + 1) - a n) = a (n + 1) by omega]
  · rintro d ⟨hd, hfree⟩
    have hpos : a n < a n + d := by omega
    have hle := hnext.2 ⟨hpos, (extension_iff ha hn hpos).2 hfree⟩
    omega

private theorem sum_gaps {a : ℕ → ℕ} (ha : IsMianChowla a) {N : ℕ} (hN : 1 ≤ N) :
    (∑ k ∈ range (N - 1), (↑(a (k + 2) - a (k + 1)) : ℝ)) = (a N : ℝ) - 1 := by
  have hcast (k : ℕ) : (↑(a (k + 2) - a (k + 1)) : ℝ) =
      (a (k + 2) : ℝ) - a (k + 1) := Nat.cast_sub (step_progress ha (by omega)).le
  simp_rw [hcast]
  rw [Finset.sum_range_sub (fun k : ℕ => (a (k + 1) : ℝ))]
  simp only [Nat.sub_add_cancel hN, zero_add, ha.1, Nat.cast_one]

/-- At each prefix, find the first larger candidate that avoids all old
triple collisions. The clipped average of these waiting times, on the
scale `N²/(log N)²`, approaches one as the clipping threshold grows. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsMianChowla a →
  let wait := fun n : ℕ => sInf {d : ℕ | 0 < d ∧ ¬ ∃ i j k : ℕ,
    1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ k ∧ k ≤ n ∧ (a n + d) + a i = a j + a k}
  let scale := fun N : ℕ => (N : ℝ)^2 / Real.log N ^ 2
  ∀ ε > (0 : ℝ), ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, ∀ᶠ N : ℕ in atTop,
    |(∑ k ∈ range (N - 1), min (wait (k + 1) : ℝ) (C * scale N)) /
      ((N : ℝ) * scale N) - 1| < ε

/-- Waiting times above a sufficiently high multiple of `N²/(log N)²`
contribute an arbitrarily small fraction of the normalized total. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsMianChowla a →
  let wait := fun n : ℕ => sInf {d : ℕ | 0 < d ∧ ¬ ∃ i j k : ℕ,
    1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ k ∧ k ≤ n ∧ (a n + d) + a i = a j + a k}
  let scale := fun N : ℕ => (N : ℝ)^2 / Real.log N ^ 2
  ∀ ε > (0 : ℝ), ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, ∀ᶠ N : ℕ in atTop,
    (∑ k ∈ range (N - 1), max ((wait (k + 1) : ℝ) - C * scale N) 0) /
      ((N : ℝ) * scale N) < ε

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005282.main := by
  intro h₁ h₂ a ha
  let wait := fun n : ℕ => sInf {d : ℕ | 0 < d ∧ ¬ ∃ i j k : ℕ,
    1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ k ∧ k ≤ n ∧ (a n + d) + a i = a j + a k}
  let scale := fun N : ℕ => (N : ℝ)^2 / Real.log N ^ 2
  let norm := fun N : ℕ => (N : ℝ) * scale N
  have hdist : Tendsto (fun N : ℕ => ((a N : ℝ) - 1) / norm N) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨C₁, _, hC₁⟩ := h₁ a ha (ε / 2) (by positivity)
    obtain ⟨C₂, _, hC₂⟩ := h₂ a ha (ε / 2) (by positivity)
    let C := max C₁ C₂
    filter_upwards [hC₁ C (le_max_left _ _), hC₂ C (le_max_right _ _), eventually_ge_atTop (1 : ℕ)] with N hL hU hN
    let L := ∑ k ∈ range (N - 1), min (wait (k + 1) : ℝ) (C * scale N)
    let U := ∑ k ∈ range (N - 1), max ((wait (k + 1) : ℝ) - C * scale N) 0
    change |L / norm N - 1| < ε / 2 at hL
    change U / norm N < ε / 2 at hU
    have hnonneg : 0 ≤ U / norm N := by
      apply div_nonneg _ (by dsimp [norm, scale]; positivity)
      exact sum_nonneg fun _ _ => le_max_right _ _
    have hsum : L + U = (a N : ℝ) - 1 := by
      dsimp only [L, U]
      rw [← sum_add_distrib, ← sum_gaps ha hN]
      apply sum_congr rfl
      intro k _
      have hw : wait (k + 1) = a (k + 2) - a (k + 1) := first_free ha (by omega)
      rw [← hw]
      rcases le_total (wait (k + 1) : ℝ) (C * scale N) with h | h
      · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
      · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
        ring
    rw [Real.dist_eq, ← hsum, add_div, abs_lt]
    obtain ⟨hL₁, hL₂⟩ := abs_lt.1 hL
    constructor <;> linarith
  have hsmall : Tendsto (fun N : ℕ => 1 / norm N) atTop (𝓝 0) := by
    have hlog := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
    have h := hlog.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ).pow 2)
    simp only [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hN₀ : (N : ℝ) ≠ 0 := by positivity
    have hlog₀ : Real.log (N : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < N by omega))).ne'
    dsimp only [Function.comp_apply, norm, scale, id_eq]
    field_simp
  have h := hdist.add hsmall
  rw [add_zero] at h
  apply isEquivalent_of_tendsto_one
  refine h.congr (fun N => ?_)
  simp only [Pi.div_apply, ← add_div, sub_add_cancel, norm, scale]
  congr 1
  rw [← mul_div_assoc]
  congr 1
  ring

end OMA.R_oeis_a005282_R1
