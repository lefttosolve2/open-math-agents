import OMAStatements.S_mo_430232
import Mathlib

namespace OMA.P430232
open OMA.S_mo_430232

lemma ev_append {α G : Type*} [Group G] (letter : α → G) (x y : List α) :
    evalWord letter (x ++ y) = evalWord letter x * evalWord letter y := by
  simp [evalWord, List.map_append, List.prod_append]

def gdfa {α G : Type*} [Group G] (letter : α → G) : DFA α G where
  step g a := g * letter a
  start := 1
  accept := {1}

lemma gdfa_evalFrom {α G : Type*} [Group G] (letter : α → G) (w : List α) :
    ∀ g : G, (gdfa letter).evalFrom g w = g * evalWord letter w := by
  induction w with
  | nil => intro g; simp [DFA.evalFrom_nil, evalWord]
  | cons a w ih =>
    intro g
    rw [DFA.evalFrom_cons, ih]
    simp [gdfa, evalWord, mul_assoc]

theorem X : ∀ {α G : Type*} [Finite α] [Group G] (letter : α → G),
    Function.Surjective (evalWord letter) →
    (Language.IsRegular {w | evalWord letter w = 1} ↔ Finite G) := by
  intro α G _ _ letter hs
  constructor
  · rintro ⟨σ, _, M, hM⟩
    choose W hW using hs
    have mem : ∀ x : List α, x ∈ M.accepts ↔ evalWord letter x = 1 := by
      intro x; rw [hM]; rfl
    refine Finite.of_injective (fun g => M.eval (W g)) ?_
    intro g h hgh
    simp only at hgh
    have h1 : W g ++ W g⁻¹ ∈ M.accepts := by
      rw [mem, ev_append, hW, hW, mul_inv_cancel]
    have h2 : W h ++ W g⁻¹ ∈ M.accepts := by
      have e1 : M.eval (W g ++ W g⁻¹) = M.eval (W h ++ W g⁻¹) := by
        simp only [DFA.eval, DFA.evalFrom_of_append]
        exact congrArg (fun s => M.evalFrom s (W g⁻¹)) hgh
      change M.eval (W h ++ W g⁻¹) ∈ M.accept
      rw [← e1]; exact h1
    rw [mem, ev_append, hW, hW] at h2
    exact (mul_inv_eq_one.mp h2).symm
  · intro hG
    have := Fintype.ofFinite G
    refine Language.isRegular_iff.mpr ⟨G, inferInstance, gdfa letter, ?_⟩
    ext x
    change (gdfa letter).evalFrom 1 x ∈ ({1} : Set G) ↔ _
    rw [gdfa_evalFrom, one_mul]
    rfl
end OMA.P430232

theorem OMA.solution : type_of% @OMA.S_mo_430232.main := @OMA.P430232.X
