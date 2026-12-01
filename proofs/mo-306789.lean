import OMAStatements.S_mo_306789

-- Problem: Hoeffding's inequality for random vectors
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_306789.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.IdentDistrib

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace MO306789

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma centeredSum {d n : ℕ} {a b : ℝ} {X : Ω → Fin d → ℝ}
    {x : Fin n → Ω → Fin d → ℝ} (hi : iIndepFun x P)
    (hlaw : ∀ i, IdentDistrib (x i) X P P)
    (hbox : ∀ᵐ ω ∂P, ∀ j, X ω j ∈ Set.Icc a b) (j : Fin d) :
    HasSubgaussianMGF (fun ω => ∑ i, (x i ω j - ∫ u, X u j ∂P))
      ((n : ℝ≥0) * (‖b - a‖₊ / 2) ^ 2) P := by
  let m := ∫ u, X u j ∂P
  let Y : Fin n → Ω → ℝ := fun i ω => x i ω j - m
  let q : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2
  have hproj : Measurable (fun v : Fin d → ℝ => v j - m) :=
    (show Measurable (fun v : Fin d → ℝ => v j) from measurable_pi_apply j).sub_const m
  have hind : iIndepFun Y P :=
    hi.comp (fun _ (v : Fin d → ℝ) => v j - m) (fun _ => hproj)
  have hY (i : Fin n) : HasSubgaussianMGF (Y i) q P := by
    have hl : IdentDistrib (fun ω => x i ω j) (fun u => X u j) P P :=
      (hlaw i).comp (measurable_pi_apply j)
    have hb : ∀ᵐ ω ∂P, x i ω j ∈ Set.Icc a b := by
      apply hl.symm.ae_mem_snd measurableSet_Icc
      filter_upwards [hbox] with ω hω using hω j
    have hg := hasSubgaussianMGF_of_mem_Icc hl.aemeasurable_fst hb
    rw [hl.integral_eq] at hg
    exact hg
  have hs := HasSubgaussianMGF.sum_of_iIndepFun hind (s := Finset.univ)
    (c := fun _ => q) (fun i _ => hY i)
  simpa [Y, m, q, nsmul_eq_mul] using hs

lemma coordinateTail {d n : ℕ} {a b : ℝ} (hab : a < b) (hn : 0 < n)
    {X : Ω → Fin d → ℝ} {x : Fin n → Ω → Fin d → ℝ} (hi : iIndepFun x P)
    (hlaw : ∀ i, IdentDistrib (x i) X P P)
    (hbox : ∀ᵐ ω ∂P, ∀ j, X ω j ∈ Set.Icc a b) (j : Fin d)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ |(1 / (n : ℝ)) * (∑ i, x i ω j) - ∫ u, X u j ∂P|} ≤
      2 * Real.exp (-(2 * n * δ ^ 2) / (b - a) ^ 2) := by
  let m := ∫ u, X u j ∂P
  let A : Ω → ℝ := fun ω => (1 / (n : ℝ)) * (∑ i, x i ω j) - m
  let Z : Ω → ℝ := fun ω => ∑ i, (x i ω j - m)
  let v : ℝ≥0 := (n : ℝ≥0) * (‖b - a‖₊ / 2) ^ 2
  have hg : HasSubgaussianMGF Z v P := centeredSum hi hlaw hbox j
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hZ (ω : Ω) : Z ω = (n : ℝ) * A ω := by
    dsimp only [Z, A]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn'.ne']
  have hsub : {ω | δ ≤ |A ω|} ⊆ {ω | n * δ ≤ Z ω} ∪ {ω | n * δ ≤ -Z ω} := by
    intro ω hω
    change δ ≤ |A ω| at hω
    by_cases h : 0 ≤ A ω
    · left
      rw [abs_of_nonneg h] at hω
      exact (mul_le_mul_of_nonneg_left hω hn'.le).trans_eq (hZ ω).symm
    · right
      rw [abs_of_neg (lt_of_not_ge h)] at hω
      change (n : ℝ) * δ ≤ -Z ω
      rw [hZ, ← mul_neg]
      exact mul_le_mul_of_nonneg_left hω hn'.le
  have ht : 0 ≤ (n : ℝ) * δ := mul_nonneg hn'.le hδ
  have hv : (v : ℝ) = (n : ℝ) * ((b - a) / 2) ^ 2 := by
    simp [v, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab.le)]
  have he : -((n : ℝ) * δ) ^ 2 / (2 * (v : ℝ)) = -(2 * n * δ ^ 2) / (b - a) ^ 2 := by
    rw [hv]
    field_simp [hn'.ne', (sub_pos.mpr hab).ne']
  change P.real {ω | δ ≤ |A ω|} ≤ _
  calc
    _ ≤ P.real ({ω | n * δ ≤ Z ω} ∪ {ω | n * δ ≤ -Z ω}) := measureReal_mono hsub
    _ ≤ P.real {ω | n * δ ≤ Z ω} + P.real {ω | n * δ ≤ -Z ω} := measureReal_union_le _ _
    _ ≤ _ := add_le_add (hg.measure_ge_le ht) (hg.neg.measure_ge_le ht)
    _ = _ := by rw [he]; ring

end

lemma vectorEvent {Ω : Type*} {d : ℕ} (A : Fin d → Ω → ℝ) {ε : ℝ} (hε : 0 < ε) :
    {ω | ε ≤ ∑ j, |A j ω|} ⊆ ⋃ j, {ω | ε / ((d : ℝ) + 1) ≤ |A j ω|} := by
  intro ω hω
  change ε ≤ ∑ j, |A j ω| at hω
  apply Set.mem_iUnion.mpr
  by_contra! h
  have hd : 0 < (d : ℝ) + 1 := by positivity
  let δ := ε / ((d : ℝ) + 1)
  have ht : 0 < δ := div_pos hε hd
  have hsum : (∑ j, |A j ω|) ≤ ∑ _j : Fin d, δ := by
    apply Finset.sum_le_sum
    intro j _
    exact le_of_lt (lt_of_not_ge (h j))
  have hbound : ε ≤ (d : ℝ) * δ := by
    simpa [nsmul_eq_mul] using hω.trans hsum
  have heq : δ * ((d : ℝ) + 1) = ε := div_mul_cancel₀ _ hd.ne'
  linarith

end MO306789

theorem OMA.solution : type_of% @OMA.S_mo_306789.main := by
  intro d a b
  let B := max b (a + 1)
  have hB : a < B := lt_of_lt_of_le (by linarith : a < a + 1) (le_max_right _ _)
  let D : ℝ := (d : ℝ) + 1
  have hD : 0 < D := by dsimp [D]; positivity
  let c := 2 / (D ^ 2 * (B - a) ^ 2)
  have hc : 0 < c := div_pos (by norm_num) (mul_pos (sq_pos_of_pos hD) (sq_pos_of_pos (sub_pos.mpr hB)))
  refine ⟨2 * d, c, hc, ?_⟩
  intro Ω _ P _ X hX n hn x hi hlaw ε hε
  let A (j : Fin d) (ω : Ω) := (1 / (n : ℝ)) * (∑ i, x i ω j) - ∫ u, X u j ∂P
  let δ := ε / D
  let E (j : Fin d) := {ω | δ ≤ |A j ω|}
  have hb : ∀ᵐ ω ∂P, ∀ j, X ω j ∈ Set.Icc a B := by
    filter_upwards [hX] with ω hω
    exact fun j => ⟨(hω j).1, (hω j).2.trans (le_max_left _ _)⟩
  have hcoord (j : Fin d) : P.real (E j) ≤ 2 * Real.exp (-(2 * n * δ ^ 2) / (B - a) ^ 2) :=
    MO306789.coordinateTail hB hn hi hlaw hb j (div_pos hε hD).le
  have he : -(2 * (n : ℝ) * δ ^ 2) / (B - a) ^ 2 = -(c * n * ε ^ 2) := by
    dsimp only [c, δ]
    field_simp [hD.ne', (sub_pos.mpr hB).ne']
  change P.real {ω | ε ≤ ∑ j, |A j ω|} ≤ _
  calc
    _ ≤ P.real (⋃ j, E j) := measureReal_mono (MO306789.vectorEvent A hε)
    _ ≤ ∑ j, P.real (E j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin d, 2 * Real.exp (-(2 * n * δ ^ 2) / (B - a) ^ 2) :=
      Finset.sum_le_sum (fun j _ => hcoord j)
    _ = _ := by rw [he]; simp [nsmul_eq_mul]; ring
