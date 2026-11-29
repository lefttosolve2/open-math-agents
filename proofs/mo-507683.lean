import OMAStatements.S_mo_507683
import Mathlib

open OMA.S_mo_507683

private abbrev G := Multiplicative ℤ

private def generators : Finset G := {Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)}

private def evenSubgroup : Subgroup G where
  carrier := {x | Multiplicative.toAdd x % 2 = 0}
  one_mem' := by decide
  mul_mem' {a b} ha hb := by
    change (Multiplicative.toAdd a + Multiplicative.toAdd b) % 2 = 0
    change Multiplicative.toAdd a % 2 = 0 at ha
    change Multiplicative.toAdd b % 2 = 0 at hb
    omega
  inv_mem' {a} ha := by
    change (-Multiplicative.toAdd a) % 2 = 0
    change Multiplicative.toAdd a % 2 = 0 at ha
    omega

private theorem wordBound (w : List G) (hw : ∀ x ∈ w, x ∈ generators) :
    (Multiplicative.toAdd w.prod).natAbs ≤ w.length := by
  induction w with
  | nil => decide
  | cons x w ih =>
    have hx := hw x (List.mem_cons_self ..)
    have hx' : (Multiplicative.toAdd x).natAbs = 1 := by
      simp only [generators, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> decide
    have htail := ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    have h := Int.natAbs_add_le (Multiplicative.toAdd x) (Multiplicative.toAdd w.prod)
    change (Multiplicative.toAdd x + Multiplicative.toAdd w.prod).natAbs ≤ w.length + 1
    omega

private theorem wordWitness (g : G) : (Multiplicative.toAdd g).natAbs ∈ wordSizes generators g := by
  let z := Multiplicative.toAdd g
  let step : G := Multiplicative.ofAdd (if z < 0 then -1 else 1)
  refine ⟨List.replicate z.natAbs step, ?_, ?_, by simp [z]⟩
  · intro x hx
    have he := List.eq_of_mem_replicate hx
    subst x
    by_cases h : z < 0 <;> simp [step, h, generators]
  · rw [List.prod_replicate]
    apply Multiplicative.toAdd.injective
    change z.natAbs • (if z < 0 then (-1 : ℤ) else 1) = z
    rw [nsmul_eq_mul]
    by_cases h : z < 0
    · rw [if_pos h, mul_neg_one]
      exact Int.eq_neg_natAbs_of_nonpos (le_of_lt h) |>.symm
    · rw [if_neg h, mul_one]
      exact Int.natAbs_of_nonneg (le_of_not_gt h)

private theorem length_eq (g : G) : wordLength generators g = (Multiplicative.toAdd g).natAbs := by
  unfold wordLength
  refine le_antisymm (csInf_le' (wordWitness g)) (le_csInf ⟨_, wordWitness g⟩ ?_)
  rintro n ⟨w, hw, rfl, rfl⟩
  exact wordBound w hw

private theorem cosetEq (x : G) :
    leftCoset evenSubgroup x =
      leftCoset evenSubgroup (Multiplicative.ofAdd (Multiplicative.toAdd x % 2)) := by
  ext y
  change (-Multiplicative.toAdd x + Multiplicative.toAdd y) % 2 = 0 ↔
    (-(Multiplicative.toAdd x % 2) + Multiplicative.toAdd y) % 2 = 0
  omega

private theorem moduloRepresentative (x : G) :
    Multiplicative.ofAdd (Multiplicative.toAdd x % 2) ∈ leftCoset evenSubgroup x := by
  change (-Multiplicative.toAdd x + Multiplicative.toAdd x % 2) % 2 = 0
  omega

private theorem displacementBound (g : G) : displacement generators evenSubgroup g ≤
    wordLength generators g + 1 := by
  unfold displacement
  apply csSup_le'
  rintro _ ⟨x, hx, rfl⟩
  have hmin := hx.2 _ (moduloRepresentative x)
  rw [length_eq, length_eq] at hmin
  change (Multiplicative.toAdd x).natAbs ≤ (Multiplicative.toAdd x % 2).natAbs at hmin
  have hmod : (Multiplicative.toAdd x % 2).natAbs ≤ 1 := by omega
  change wordLength generators (x⁻¹ * g) ≤ wordLength generators g + 1
  rw [length_eq, length_eq]
  change (-Multiplicative.toAdd x + Multiplicative.toAdd g).natAbs ≤
    (Multiplicative.toAdd g).natAbs + 1
  calc
    _ ≤ (-Multiplicative.toAdd x).natAbs + (Multiplicative.toAdd g).natAbs :=
      Int.natAbs_add_le _ _
    _ ≤ _ := by rw [Int.natAbs_neg]; omega

theorem OMA.solution : type_of% @OMA.S_mo_507683.main := by
  refine ⟨G, inferInstance, inferInstance, generators, evenSubgroup, ?_, ?_, ?_,
    1, 1, by decide, ?_⟩
  · intro g hg
    simp only [generators, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    rcases hg with rfl | rfl <;> decide
  · exact fun g => ⟨_, wordWitness g⟩
  · intro g
    apply ((Set.finite_singleton (leftCoset evenSubgroup
      (Multiplicative.ofAdd 1))).insert (leftCoset evenSubgroup (Multiplicative.ofAdd 0))).subset
    rintro _ ⟨x, _, rfl⟩
    rw [cosetEq x]
    have h : Multiplicative.toAdd x % 2 = 0 ∨ Multiplicative.toAdd x % 2 = 1 := by omega
    rcases h with h | h <;> simp [h]
  · intro n _
    simp only [one_mul, pow_one]
    unfold growth
    apply csSup_le'
    rintro _ ⟨g, hg, rfl⟩
    change wordLength generators g = n at hg
    exact (displacementBound g).trans (by rw [hg])
