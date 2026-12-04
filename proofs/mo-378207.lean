import OMAStatements.S_mo_378207
import Mathlib

namespace OMA.S_mo_378207.Aux

open OMA.S_mo_378207

lemma cost_eq {n m : ℕ} (X : Fin m → Fin n → Bool) (part : Fin m → Bool)
    (c : Bool → Fin n → Bool) :
    cost X part c = ∑ j, (mismatches X part j false (c false j) +
      mismatches X part j true (c true j)) := by
  unfold cost dist mismatches
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hp : part i <;> cases hx : X i j <;> cases hc : c (part i) j <;> simp [hp, hx] <;>
    simp [hp] at hc <;> simp [hc]

lemma min_le_mism {n m : ℕ} (X : Fin m → Fin n → Bool) (part : Fin m → Bool)
    (j : Fin n) (label bit : Bool) :
    min (mismatches X part j label false) (mismatches X part j label true) ≤
      mismatches X part j label bit := by
  cases bit
  · exact min_le_left _ _
  · exact min_le_right _ _

lemma mism_eq {n m : ℕ} (X : Fin m → Fin n → Bool) (part : Fin m → Bool)
    (j : Fin n) (label : Bool) :
    mismatches X part j label (!decide (mismatches X part j label false ≤
        mismatches X part j label true)) =
      min (mismatches X part j label false) (mismatches X part j label true) := by
  by_cases h : mismatches X part j label false ≤ mismatches X part j label true
  · simp [h, min_eq_left h]
  · simp [h, min_eq_right (not_le.mp h).le]

end OMA.S_mo_378207.Aux

theorem OMA.solution : type_of% @OMA.S_mo_378207.main := by
  open OMA.S_mo_378207 OMA.S_mo_378207.Aux in
  have part1 : ∀ (n m : ℕ) (X : Fin m → Fin n → Bool) (part : Fin m → Bool),
      (∃ c, cost X part c = minorityCost X part) ∧
      ∀ c, minorityCost X part ≤ cost X part c := by
    intro n m X part
    constructor
    · refine ⟨fun label j => !decide (mismatches X part j label false ≤
        mismatches X part j label true), ?_⟩
      rw [cost_eq]
      unfold minorityCost
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mism_eq X part j false, mism_eq X part j true]
    · intro c
      rw [cost_eq]
      unfold minorityCost
      refine Finset.sum_le_sum fun j _ => ?_
      exact add_le_add (min_le_mism X part j false _) (min_le_mism X part j true _)
  refine ⟨part1, 6, 5, ![![false, false, true, true, true, false], ![true, false, true, true, false, true], ![true, true, true, true, false, false], ![true, false, true, false, false, false], ![false, true, false, false, true, false]],
    ![![false, false, false, false, false, false], ![false, false, false, true, true, true], ![false, false, true, false, true, true], ![false, false, true, true, false, true], ![true, true, true, false, false, false]],
    by decide, by decide, by decide,
    ![false, false, false, false, true],
    fun b => if b then ![false, true, false, false, true, false] else ![true, false, true, true, false, false],
    by decide, ?_⟩
  have h6 : ∀ p : Fin 5 → Bool, 6 ≤ minorityCost ![![false, false, false, false, false, false], ![false, false, false, true, true, true], ![false, false, true, false, true, true], ![false, false, true, true, false, true], ![true, true, true, false, false, false]] p := by decide
  intro part' c'
  refine lt_of_lt_of_le ?_ ((h6 part').trans ((part1 6 5 _ part').2 c'))
  decide
