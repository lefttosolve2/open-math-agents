import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R3_H2_R1

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

open Filter
open scoped BigOperators

theorem m1_window_transfer (A : Set ℕ) [DecidablePred (· ∈ A)]
    (hcount : ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop,
      (j : ℝ) * ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (· ∈ A)).card ≤
        δ * (2 : ℝ) ^ j) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      (∑ x ∈ Finset.Icc X (X ^ 2),
        A.indicator (fun t : ℕ => (t : ℝ)⁻¹) x) ≤ ε := by
  classical
  intro ε hε
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hcount δ hδ)
  filter_upwards [eventually_ge_atTop (2 ^ max J 1)] with X hX
  let K := Nat.log 2 X
  have hK : max J 1 ≤ K := Nat.le_log_of_pow_le (by decide) hX
  have hK1 : 1 ≤ K := (le_max_right J 1).trans hK
  have hJK : J ≤ K := (le_max_left J 1).trans hK
  have hXpos : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hKr : 0 < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  let f : ℕ → ℝ := A.indicator (fun t : ℕ => (t : ℝ)⁻¹)
  have hf : ∀ x, 0 ≤ f x := by
    intro x
    by_cases hx : x ∈ A
    · simp only [f, Set.indicator_of_mem hx]
      positivity
    · simp [f, hx]
  let shell : ℕ → Finset ℕ := fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))
  have hmass (j : ℕ) (hj : K ≤ j) :
      (∑ x ∈ shell j, f x) ≤ δ / K := by
    let T := (shell j).filter (· ∈ A)
    have hTcount : (K : ℝ) * (T.card : ℝ) ≤ δ * (2 : ℝ) ^ j := by
      have hkj : (K : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      exact (mul_le_mul_of_nonneg_right hkj (by positivity)).trans
        (hJ j (hJK.trans hj))
    have hp : 0 < (2 : ℝ) ^ j := by positivity
    have hsum : (∑ x ∈ shell j, f x) = ∑ x ∈ T, (x : ℝ)⁻¹ := by
      simp only [T, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _hx
      by_cases hx : x ∈ A
      · simp [f, hx]
      · simp [f, hx]
    calc
      _ = ∑ x ∈ T, (x : ℝ)⁻¹ := hsum
      _ ≤ ∑ _x ∈ T, ((2 : ℝ) ^ j)⁻¹ := by
        apply Finset.sum_le_sum
        intro x hx
        have hlow := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1
        have hlowr : (2 : ℝ) ^ j ≤ (x : ℝ) := by exact_mod_cast hlow
        simpa only [one_div] using one_div_le_one_div_of_le hp hlowr
      _ = (T.card : ℝ) / (2 : ℝ) ^ j := by simp [div_eq_mul_inv]
      _ ≤ δ / K := by
        apply (div_le_div_iff₀ hp hKr).mpr
        nlinarith only [hTcount]
  have hXlt : X < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide) X
  have hXsq : X ^ 2 < 2 ^ (2 * K + 2) := by
    calc
      X ^ 2 < (2 ^ (K + 1)) ^ 2 := by nlinarith
      _ = 2 ^ (2 * K + 2) := by
        rw [← pow_mul]
        congr 1
        omega
  let I := Finset.Ico K (2 * K + 2)
  have hcover : Finset.Icc X (X ^ 2) ⊆ I.biUnion shell := by
    intro x hx
    have hbounds := Finset.mem_Icc.mp hx
    have hxp : x ≠ 0 := by omega
    have hjlo : K ≤ Nat.log 2 x := Nat.log_mono_right hbounds.1
    have hjhi : Nat.log 2 x < 2 * K + 2 :=
      Nat.log_lt_of_lt_pow hxp (hbounds.2.trans_lt hXsq)
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 x,
      Finset.mem_Ico.mpr ⟨hjlo, hjhi⟩, ?_⟩
    exact Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hxp,
      Nat.lt_pow_succ_log_self (by decide) x⟩
  have hunion : (∑ x ∈ I.biUnion shell, f x) =
      ∑ j ∈ I, ∑ x ∈ shell j, f x := by
    rw [Finset.sum_biUnion]
    intro j _hj l _hl hne
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have hb := Finset.mem_Ico.mp hx
    have hb' := Finset.mem_Ico.mp hx'
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hp : 2 ^ (j + 1) ≤ (2 : ℕ) ^ l :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have hp : 2 ^ (l + 1) ≤ (2 : ℕ) ^ j :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hcard : I.card ≤ 3 * K := by
    simp only [I, Nat.card_Ico]
    omega
  have hcardr : (I.card : ℝ) ≤ 3 * (K : ℝ) := by exact_mod_cast hcard
  calc
    (∑ x ∈ Finset.Icc X (X ^ 2), f x)
        ≤ ∑ x ∈ I.biUnion shell, f x :=
      Finset.sum_le_sum_of_subset_of_nonneg hcover (fun x _hx _hn => hf x)
    _ = ∑ j ∈ I, ∑ x ∈ shell j, f x := hunion
    _ ≤ ∑ _j ∈ I, δ / K :=
      Finset.sum_le_sum (fun j hj => hmass j (Finset.mem_Ico.mp hj).1)
    _ = (I.card : ℝ) * δ / K := by simp; ring
    _ ≤ 3 * δ := by
      apply (div_le_iff₀ hKr).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hcardr hδ.le]
    _ ≤ ε := by dsimp [δ]; linarith
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R3_H2_R1.H2 := by
  exact m1_window_transfer
