import OMAStatements.S_mo_392447
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

open Filter Finset Set
open OMA.S_mo_392447
open scoped Topology

namespace OMA.S_mo_392447

private lemma reciprocal_pos (k : ℕ) : 0 < reciprocal k := by
  unfold reciprocal
  positivity

private lemma reciprocal_anti : Antitone reciprocal := by
  intro a b hab
  unfold reciprocal
  apply (inv_le_inv₀ (by positivity) (by positivity)).2
  have hcast : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  linarith

private noncomputable def paired (n : ℕ) : ℝ :=
  ∑ k ∈ range n, (reciprocal (2 * k) - reciprocal (2 * k + 1))

private lemma paired_bound (n : ℕ) : paired n ≤ 1 - reciprocal (2 * n) := by
  induction n with
  | zero => norm_num [paired, reciprocal]
  | succ n ih =>
    have h := reciprocal_anti (show 2 * n + 1 ≤ 2 * (n + 1) by omega)
    simp only [paired, sum_range_succ] at ih ⊢
    linarith

private lemma paired_limit : ∃ L : ℝ, 0 < L ∧ Tendsto paired atTop (𝓝 L) := by
  have hmono : Monotone paired := by
    apply monotone_nat_of_le_succ
    intro n
    have h := reciprocal_anti (show 2 * n ≤ 2 * n + 1 by omega)
    simp only [paired, sum_range_succ]
    linarith
  have hb : BddAbove (Set.range paired) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    linarith [paired_bound n, reciprocal_pos (2 * n)]
  refine ⟨⨆ n, paired n, lt_of_lt_of_le ?_ (le_ciSup hb 1), tendsto_atTop_ciSup hmono hb⟩
  norm_num [paired, reciprocal]

private noncomputable def orderedValue (m : ℕ) : ℝ :=
  (∑ i ∈ range ((m + 1) / 2), reciprocal (2 * i)) -
    ∑ i ∈ range (m / 2), reciprocal (2 * i + 1)

private lemma prefix_split (m : ℕ) :
    orderedValue m = paired (m / 2) + (if m % 2 = 0 then 0 else reciprocal (2 * (m / 2))) := by
  by_cases hem : m % 2 = 0
  · have h : (m + 1) / 2 = m / 2 := by omega
    simp [orderedValue, paired, h, hem, sum_sub_distrib]
  · have h : (m + 1) / 2 = m / 2 + 1 := by omega
    simp only [orderedValue, paired, h, if_neg hem, sum_range_succ, sum_sub_distrib]
    ring

private lemma prefix_limit {L : ℝ} (hL : Tendsto paired atTop (𝓝 L)) :
    Tendsto orderedValue atTop (𝓝 L) := by
  have hhalf : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop := by
    refine tendsto_atTop.2 fun k ↦ eventually_atTop.2 ⟨2 * k, ?_⟩
    intro n hn
    omega
  have heven : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop := by
    refine tendsto_atTop.2 fun k ↦ eventually_atTop.2 ⟨k, ?_⟩
    intro n hn
    omega
  have hinv : Tendsto reciprocal atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have herr : Tendsto (fun n : ℕ ↦ if n % 2 = 0 then 0 else reciprocal (2 * (n / 2)))
      atTop (𝓝 0) := by
    apply squeeze_zero _ _ ((hinv.comp heven).comp hhalf)
    · intro n
      split
      · exact le_rfl
      · exact (reciprocal_pos _).le
    · intro n
      change (if n % 2 = 0 then 0 else reciprocal (2 * (n / 2))) ≤ reciprocal (2 * (n / 2))
      split
      · exact (reciprocal_pos _).le
      · exact le_rfl
  simpa only [Function.comp_apply, add_zero, ← prefix_split] using (hL.comp hhalf).add herr

private lemma sum_cutoff (f : ℕ → ℝ) {a n : ℕ} (han : a ≤ n) :
    (∑ i ∈ range n, if i < a then f i else 0) = ∑ i ∈ range a, f i := by
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, Finset.mem_range]
  omega

private lemma active_of_neg {x : ℝ} (hx : x < 0) (k : ℕ) :
    -reciprocal k ≤ x ↔ k < ⌊(-x)⁻¹⌋₊ := by
  have hx' : 0 < -x := neg_pos.mpr hx
  have hk : 0 < (k : ℝ) + 1 := by positivity
  calc
    -reciprocal k ≤ x ↔ -x ≤ ((k : ℝ) + 1)⁻¹ := by
      unfold reciprocal
      constructor <;> intro h <;> linarith
    _ ↔ (k : ℝ) + 1 ≤ (-x)⁻¹ := by
      simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr hx') hk)
    _ ↔ k < ⌊(-x)⁻¹⌋₊ := by
      have hfloor := Nat.le_floor_iff (n := k + 1) (inv_nonneg.mpr hx'.le)
      rw [Nat.cast_add, Nat.cast_one] at hfloor
      exact hfloor.symm.trans (by omega)

private lemma partial_neg {x : ℝ} (hx : x < 0) (n : ℕ) (hn : ⌊(-x)⁻¹⌋₊ ≤ n) :
    blockSum n x = orderedValue ⌊(-x)⁻¹⌋₊ := by
  let m := ⌊(-x)⁻¹⌋₊
  have he (k : ℕ) : 2 * k < m ↔ k < (m + 1) / 2 := by omega
  have ho (k : ℕ) : 2 * k + 1 < m ↔ k < m / 2 := by omega
  change m ≤ n at hn
  simp only [blockSum, step, active_of_neg hx]
  change (∑ k ∈ range n, if 2 * k < m then reciprocal (2 * k) else 0) -
    (∑ k ∈ range (2 * n), if 2 * k + 1 < m then reciprocal (2 * k + 1) else 0) = orderedValue m
  rw [orderedValue, ← sum_cutoff (n := n) _ (show (m + 1) / 2 ≤ n by omega),
    ← sum_cutoff (n := 2 * n) _ (show m / 2 ≤ 2 * n by omega)]
  simp only [he, ho]

private lemma block_value (n : ℕ) :
    reciprocal (2 * n) - reciprocal (2 * (2 * n) + 1) - reciprocal (2 * (2 * n + 1) + 1) =
      (reciprocal (2 * n) - reciprocal (2 * n + 1)) / 2 := by
  simp only [reciprocal, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hn : 0 ≤ (n : ℝ) := by positivity
  field_simp; ring

private lemma partial_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    blockSum n x = paired n / 2 := by
  have hs (k : ℕ) : step k x = reciprocal k :=
    if_pos (by linarith [reciprocal_pos k])
  induction n with
  | zero => simp [blockSum, paired]
  | succ n ih =>
    simp only [blockSum, hs] at ih ⊢
    have h : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h, sum_range_succ, sum_range_succ, sum_range_succ]
    rw [paired, sum_range_succ]
    simp only [paired] at ih
    linarith [block_value n]

end OMA.S_mo_392447

theorem OMA.solution : type_of% @OMA.S_mo_392447.main := by
  obtain ⟨L, hpos, hL⟩ := paired_limit
  let f : ℝ → ℝ := fun x ↦ if x < 0 then orderedValue ⌊(-x)⁻¹⌋₊ else L / 2
  refine ⟨f, L, hpos, ?_, ?_, ?_, by simp [f], fun k ↦ neg_lt_zero.mpr (reciprocal_pos k)⟩
  · intro x
    by_cases hx : x < 0
    · rw [show f x = orderedValue ⌊(-x)⁻¹⌋₊ by simp [f, hx]]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ⌊(-x)⁻¹⌋₊] with n hn
      exact (partial_neg hx n hn).symm
    · rw [show f x = L / 2 by simp [f, hx]]
      simpa only [partial_nonneg (le_of_not_gt hx)] using hL.div_const 2
  · have hneg : Tendsto (fun x : ℝ ↦ -x) (𝓝[<] 0) (𝓝[>] 0) := by
      simpa using (tendsto_neg_nhdsLT (a := (0 : ℝ)))
    have hfloor : Tendsto (fun x : ℝ ↦ ⌊(-x)⁻¹⌋₊) (𝓝[<] 0) atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.comp hneg)
    apply ((prefix_limit hL).comp hfloor).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact if_pos (show x < 0 from hx) |>.symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact if_neg (not_lt_of_ge (le_of_lt (show 0 < x from hx))) |>.symm
