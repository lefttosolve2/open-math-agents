import OMAStatements.S_mo_448418
import Mathlib

/-!
# Proof of variation/bound integral estimate on `[kδ, c]` (`mo-448418`)

We partition `[kδ, c]` at mesh points `u i = min c (i * δ)` for `i ∈ [k, n]`.
On each cell `[u i, u (i + 1)]`, every point `x` lies in `[0, a]` (giving
`|f x - f 0| ≤ M + |f 0|`) and in `[0, (i + 1) * δ]` (giving
`|f x - f 0| ≤ ∑ j ∈ range (i + 1), variation f (j * δ) δ` by induction on `i`).
-/

open Set
open scoped BigOperators

namespace OMA.P_mo_448418

open OMA.S_mo_448418

private lemma variation_bddAbove {f : ℝ → ℝ} (hf : Continuous f) (x δ : ℝ) :
    BddAbove ((fun y => |f x - f y|) '' Icc x (x + δ)) :=
  (isCompact_Icc.image (continuous_const.sub hf).abs).bddAbove

private lemma variation_nonneg {f : ℝ → ℝ} (hf : Continuous f) (x δ : ℝ) (hδ : 0 ≤ δ) :
    0 ≤ variation f x δ := by
  dsimp [variation]
  refine le_csSup (variation_bddAbove hf x δ) ?_
  exact ⟨x, ⟨le_rfl, le_add_of_nonneg_right hδ⟩, by simp⟩

private lemma abs_sub_zero_le_sum_variation {f : ℝ → ℝ} (hf : Continuous f)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ (i : ℕ) (x : ℝ), x ∈ Icc (0 : ℝ) (((i + 1 : ℕ) : ℝ) * δ) →
      |f x - f 0| ≤ ∑ j ∈ Finset.range (i + 1), variation f ((j : ℝ) * δ) δ := by
  intro i
  induction i with
  | zero =>
    intro x hx
    rw [Finset.range_one, Finset.sum_singleton]
    push_cast at hx ⊢
    rw [one_mul] at hx
    rw [zero_mul]
    dsimp [variation]
    rw [abs_sub_comm]
    refine le_csSup (variation_bddAbove hf 0 δ) ?_
    exact ⟨x, ⟨hx.1, by linarith [hx.2]⟩, rfl⟩
  | succ i ih =>
    intro x hx
    have hle_sum :
        |f x - f 0| ≤
          (∑ j ∈ Finset.range (i + 1), variation f ((j : ℝ) * δ) δ) +
            variation f (((i + 1 : ℕ) : ℝ) * δ) δ := by
      by_cases hxi : x ≤ ((i + 1 : ℕ) : ℝ) * δ
      · have h1 := ih x ⟨hx.1, hxi⟩
        have h2 := variation_nonneg hf (((i + 1 : ℕ) : ℝ) * δ) δ hδ.le
        linarith
      · have hgt : ((i + 1 : ℕ) : ℝ) * δ < x := lt_of_not_ge hxi
        let y₀ : ℝ := ((i + 1 : ℕ) : ℝ) * δ
        have hy₀_mem : y₀ ∈ Icc (0 : ℝ) (((i + 1 : ℕ) : ℝ) * δ) :=
          ⟨mul_nonneg (Nat.cast_nonneg _) hδ.le, le_rfl⟩
        have h1 : |f y₀ - f 0| ≤ ∑ j ∈ Finset.range (i + 1), variation f ((j : ℝ) * δ) δ :=
          ih y₀ hy₀_mem
        have hx_cell : x ∈ Icc y₀ (y₀ + δ) := by
          refine ⟨hgt.le, ?_⟩
          have h2 : (((i + 1 + 1 : ℕ) : ℝ) * δ) = y₀ + δ := by
            dsimp [y₀]
            push_cast
            ring
          linarith [hx.2]
        have h2 : |f x - f y₀| ≤ variation f y₀ δ := by
          dsimp [variation]
          rw [abs_sub_comm]
          exact le_csSup (variation_bddAbove hf y₀ δ) ⟨x, hx_cell, rfl⟩
        have htri : |f x - f 0| ≤ |f x - f y₀| + |f y₀ - f 0| := abs_sub_le _ _ _
        linarith
    rwa [Finset.sum_range_succ]

private lemma sum_adjacent_intervalIntegrals {f : ℝ → ℝ} (hf : Continuous f)
    (u : ℕ → ℝ) :
    ∀ {k n : ℕ}, k ≤ n →
      ∫ x in u k..u n, f x - f 0 =
        ∑ i ∈ Finset.Ico k n, ∫ x in u i..u (i + 1), f x - f 0 := by
  intro k n hkn
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    rw [Finset.sum_Ico_succ_top hkm, ← ih]
    have hcont : Continuous (fun x => f x - f 0) := hf.sub continuous_const
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (u k) (u m))
      (hcont.intervalIntegrable (u m) (u (m + 1)))).symm

private lemma solve_main :
    ∀ (f : ℝ → ℝ), Continuous f →
    ∀ (a c δ : ℝ) (k n : ℕ),
      0 < δ → (k : ℝ) * δ ≤ c → c ≤ a → k ≤ n → c ≤ (n : ℝ) * δ →
      let M := sSup ((fun x => |f x|) '' Icc 0 a)
      let u (i : ℕ) := min c ((i : ℝ) * δ)
      |∫ x in (k : ℝ) * δ..c, f x - f 0| ≤
        ∑ i ∈ Finset.Ico k n, (u (i + 1) - u i) *
          min (M + |f 0|) (∑ j ∈ Finset.range (i + 1), variation f ((j : ℝ) * δ) δ) := by
  intro f hf a c δ k n hδ hkc hca hkn hcn M u
  have huk : u k = (k : ℝ) * δ := min_eq_right hkc
  have hun : u n = c := min_eq_left hcn
  have hu_mono : ∀ i : ℕ, u i ≤ u (i + 1) := by
    intro i
    dsimp [u]
    refine min_le_min le_rfl ?_
    have hi : ((i : ℝ)) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ i
    exact mul_le_mul_of_nonneg_right hi hδ.le
  rw [← huk, ← hun, sum_adjacent_intervalIntegrals hf u hkn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mem_Ico] at hi
  let B := min (M + |f 0|) (∑ j ∈ Finset.range (i + 1), variation f ((j : ℝ) * δ) δ)
  have hbound : ∀ x ∈ Icc (u i) (u (i + 1)), ‖f x - f 0‖ ≤ B := by
    intro x hx
    have h0k : (0 : ℝ) ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
    have hku : (k : ℝ) * δ ≤ u i := by
      rw [← huk]
      dsimp [u]
      refine min_le_min le_rfl ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi.1) hδ.le
    have hx0 : 0 ≤ x := h0k.trans (hku.trans hx.1)
    have hxc : x ≤ c := hx.2.trans (min_le_left _ _)
    have hxa : x ≤ a := hxc.trans hca
    have hxi : x ≤ ((i + 1 : ℕ) : ℝ) * δ := hx.2.trans (min_le_right _ _)
    have hM_bdd : BddAbove ((fun y => |f y|) '' Icc 0 a) :=
      (isCompact_Icc.image hf.abs).bddAbove
    have hfx_M : |f x| ≤ M := le_csSup hM_bdd ⟨x, ⟨hx0, hxa⟩, rfl⟩
    have hB1 : |f x - f 0| ≤ M + |f 0| := by linarith [abs_sub (f x) (f 0)]
    have hB2 : |f x - f 0| ≤ ∑ j ∈ Finset.range (i + 1), variation f ((j : ℝ) * δ) δ :=
      abs_sub_zero_le_sum_variation hf hδ i x ⟨hx0, hxi⟩
    exact le_min hB1 hB2
  have hcell_norm : ‖∫ x in u i..u (i + 1), f x - f 0‖ ≤ B * |u (i + 1) - u i| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
      rw [Set.uIoc_of_le (hu_mono i)] at hx
      exact hbound x ⟨hx.1.le, hx.2⟩
  have hcell : |∫ x in u i..u (i + 1), f x - f 0| ≤ B * |u (i + 1) - u i| := by
    simpa only [Real.norm_eq_abs] using hcell_norm
  rw [abs_of_nonneg (sub_nonneg.mpr (hu_mono i)), mul_comm] at hcell
  exact hcell

end OMA.P_mo_448418

theorem OMA.solution : type_of% @OMA.S_mo_448418.main :=
  OMA.P_mo_448418.solve_main
