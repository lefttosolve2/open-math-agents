import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R2_H1_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

open Real Filter Finset
open scoped BigOperators Topology

namespace DyadicReciprocal

noncomputable def slices (A : Set ℕ) [DecidablePred (· ∈ A)] (j : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => n ∈ A)

lemma slices_spec {A : Set ℕ} [DecidablePred (· ∈ A)] {j b : ℕ} :
    b ∈ slices A j ↔ 2 ^ j ≤ b ∧ b < 2 ^ (j + 1) ∧ b ∈ A := by
  classical
  simp [slices, and_assoc]

theorem slice_series_summable (A : Set ℕ) [DecidablePred (· ∈ A)] (C : ℝ)
    (hcount : ∀ j : ℕ, ((slices A j).card : ℝ) ≤
      C * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2) :
    Summable (fun j : ℕ => ((slices A j).card : ℝ) / (2 : ℝ) ^ j) := by
  classical
  have hbase0 : Summable (fun j : ℕ => ((j : ℝ) ^ 2)⁻¹) := by
    simpa only [Real.rpow_two] using
      (Real.summable_nat_rpow_inv.mpr (by norm_num : 1 < (2 : ℝ)))
  have hs1 : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) := by
    have hh := hbase0.comp_injective
      (show Function.Injective (fun j : ℕ => j + 1) from
        fun a b h => Nat.add_right_cancel h)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, one_div] using hh
  have hC0 : 0 ≤ C := by
    have h0 := hcount 0
    have hc0 : 0 ≤ ((slices A 0).card : ℝ) := Nat.cast_nonneg _
    norm_num at h0
    exact hc0.trans h0
  have hsC : Summable (fun j : ℕ => C / ((j : ℝ) + 1) ^ 2) := by
    refine (hs1.mul_left C).congr fun j => ?_
    rw [mul_div]
    ring
  refine hsC.of_nonneg_of_le (fun j => div_nonneg (Nat.cast_nonneg _) (by positivity)) ?_
  intro j
  have hp : 0 < (2 : ℝ) ^ j := by positivity
  calc
    ((slices A j).card : ℝ) / (2 : ℝ) ^ j ≤
        (C * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2) / (2 : ℝ) ^ j :=
      div_le_div_of_nonneg_right (hcount j) hp.le
    _ = C / ((j : ℝ) + 1) ^ 2 := by
      field_simp [hp.ne']

theorem reciprocalSummable (A : Set ℕ) [DecidablePred (· ∈ A)] (C : ℝ)
    (hcount : ∀ j : ℕ, ((slices A j).card : ℝ) ≤
      C * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2) :
    Summable (A.indicator (fun n : ℕ => (n : ℝ)⁻¹)) := by
  classical
  let PosA : Set ℕ := A \ {0}
  have hEq : A.indicator (fun n : ℕ => (n : ℝ)⁻¹) =
      PosA.indicator (fun n : ℕ => (n : ℝ)⁻¹) := by
    funext n
    by_cases hn : n = 0
    · simp [hn, PosA]
    · by_cases ha : n ∈ A <;> simp [hn, ha, PosA]
  rw [hEq]
  let P := (j : ℕ) × ↥(slices A j)
  let e (p : P) : ℕ := p.2.val
  have lift (x : PosA) : ∃ p : P, e p = x := by
    have hx1 : 1 ≤ x.val := by
      have hxne : x.val ≠ 0 := by
        exact fun h => x.property.2 (by simp [h])
      omega
    let j := Nat.log 2 x.val
    have hlo : 2 ^ j ≤ x.val := Nat.pow_log_le_self 2 (by omega)
    have hhi : x.val < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) x.val
    exact ⟨⟨j, ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩, x.property.1⟩⟩⟩, rfl⟩
  let pick (x : PosA) := (lift x).choose
  have hpick (x : PosA) : e (pick x) = x.val := (lift x).choose_spec
  have hinj : Function.Injective pick := fun x y hxy => Subtype.ext (by
    rw [← hpick x, ← hpick y, hxy])
  have hs := slice_series_summable A C hcount
  have hsum : Summable (fun p : P => ((2 : ℝ) ^ p.1)⁻¹) := by
    refine (summable_sigma_of_nonneg (fun _ => by positivity)).2 ⟨fun _ => Summable.of_finite, ?_⟩
    simpa [tsum_fintype, div_eq_mul_inv] using hs
  have hrec : Summable (fun p : P => (e p : ℝ)⁻¹) := by
    refine hsum.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_)
    have hmem := p.2.property
    rw [slices_spec] at hmem
    have hpowpos : 0 < (2 : ℝ) ^ p.1 := by positivity
    apply inv_anti₀ hpowpos
    exact_mod_cast hmem.1
  exact summable_subtype_iff_indicator.1 ((hrec.comp_injective hinj).congr (fun x => by simp [hpick]))

end DyadicReciprocal

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R2_H1_R1.H2 := by
  classical
  intro A _ C h
  exact DyadicReciprocal.reciprocalSummable A C h
