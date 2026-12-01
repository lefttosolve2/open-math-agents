import OMAStatements.S_mo_185157
import Mathlib

namespace OMA.S_mo_185157

private noncomputable def fairWeights : Fin 2 → Bool → ℝ := fun _ _ => 1/2

private def fairValue : Fin 2 → Bool → ℤ :=
  fun _ b => if b then 1 else 0

private noncomputable def fairModal : Fin 2 → ℝ := fun _ => 1/2

private lemma fair_law :
    ∀ i : Fin 2, (∀ b : Bool, 0 ≤ fairWeights i b) ∧
      (∑ b : Bool, fairWeights i b) = 1 := by
  intro i
  constructor
  · intro b
    norm_num [fairWeights]
  · simp [fairWeights, Fintype.sum_bool]


private lemma fair_modal :
    ∀ i : Fin 2, IsModal (fairWeights i) (fairValue i) (fairModal i) := by
  intro i
  constructor
  · intro z
    by_cases hz0 : z = 0
    · subst z
      norm_num [atomMass, fairWeights, fairValue, fairModal, Fintype.sum_bool]
    · by_cases hz1 : z = 1
      · subst z
        norm_num [atomMass, fairWeights, fairValue, fairModal, Fintype.sum_bool]
      · have hn0 : (0 : ℤ) ≠ z := Ne.symm hz0
        have hn1 : (1 : ℤ) ≠ z := Ne.symm hz1
        simp [atomMass, fairWeights, fairValue, fairModal,
          Fintype.sum_bool, hn0, hn1]
  · refine ⟨0, ?_⟩
    norm_num [atomMass, fairWeights, fairValue, fairModal, Fintype.sum_bool]

private lemma fair_sum_one :
    sumMass fairWeights fairValue 1 = 1/2 := by
  classical
  let pred : (Fin 2 → Bool) → Prop := fun ω =>
    (if ω 0 then (1 : ℤ) else 0) +
      (if ω 1 then 1 else 0) = 1
  have hcount : (∑ ω : Fin 2 → Bool, if pred ω then (1 : ℕ) else 0) = 2 := by
    decide
  have hcountReal : (∑ ω : Fin 2 → Bool,
      if pred ω then (1 : ℝ) else 0) = 2 := by
    exact_mod_cast hcount
  have hpoint (ω : Fin 2 → Bool) :
      (∑ i : Fin 2, fairValue i (ω i)) =
      (if ω 0 then (1 : ℤ) else 0) + (if ω 1 then 1 else 0) := by
    calc
      (∑ i : Fin 2, fairValue i (ω i)) =
          fairValue 0 (ω 0) + fairValue 1 (ω 1) := by
            simp [Fin.sum_univ_succ]
      _ = _ := rfl
  have hweight (ω : Fin 2 → Bool) :
      (∏ i : Fin 2, fairWeights i (ω i)) = (1 / 4 : ℝ) := by
    norm_num [fairWeights, Fin.prod_univ_succ]
  calc
    sumMass fairWeights fairValue 1 =
        ∑ ω : Fin 2 → Bool, if pred ω then (1 / 4 : ℝ) else 0 := by
      unfold sumMass
      apply Finset.sum_congr rfl
      intro ω hω
      rw [hpoint ω, hweight ω]
    _ = (1 / 4 : ℝ) * (∑ ω : Fin 2 → Bool,
        if pred ω then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω hω
      split_ifs <;> ring
    _ = 1 / 2 := by
      rw [hcountReal]
      norm_num

private lemma fair_modal_product :
    (∏ i : Fin 2, fairModal i) = 1/4 := by
  norm_num [fairModal, Fin.sum_univ_succ]

end OMA.S_mo_185157

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185157.main) := by
  intro h
  have hb := h 2 Bool OMA.S_mo_185157.fairWeights
    OMA.S_mo_185157.fairValue OMA.S_mo_185157.fairModal
    OMA.S_mo_185157.fair_law OMA.S_mo_185157.fair_modal 1
  rw [OMA.S_mo_185157.fair_sum_one,
    OMA.S_mo_185157.fair_modal_product] at hb
  norm_num at hb
