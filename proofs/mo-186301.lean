import OMAStatements.S_mo_186301
import Mathlib

open OMA.S_mo_186301
namespace OMA.P_mo_186301

inductive D5
| bot | a | b | c | top
deriving DecidableEq

instance : Fintype D5 :=
  ⟨{.bot, .a, .b, .c, .top}, by
    intro x
    cases x <;> simp⟩

instance : LE D5 := ⟨fun x y => x = .bot ∨ x = y ∨ y = .top⟩
instance : DecidableRel (fun x y : D5 => x ≤ y) := by
  intro x y
  change Decidable (x = D5.bot ∨ x = y ∨ y = D5.top)
  infer_instance

instance : PartialOrder D5 where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : Lattice D5 where
  sup x y := if x = .bot then y else if y = .bot then x else if x = y then x else .top
  inf x y := if x = .top then y else if y = .top then x else if x = y then x else .bot
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

instance : OrderBot D5 where
  bot := .bot
  bot_le := by decide

instance : OrderTop D5 where
  top := .top
  le_top := by decide

instance : BoundedOrder D5 := ⟨⟩


theorem eq_atoms : toSimp D5 D5.b = toSimp D5 D5.c := by
  change Submodule.Quotient.mk (Finsupp.single D5.b (1 : ℝ)) =
    (Submodule.Quotient.mk (Finsupp.single D5.c (1 : ℝ)) :
      (D5 →₀ ℝ) ⧸ rel D5)
  rw [Submodule.Quotient.eq]
  have hab : Finsupp.single D5.a (1 : ℝ) + Finsupp.single D5.b 1 -
      Finsupp.single (⊤ : D5) 1 - Finsupp.single (⊥ : D5) 1 ∈ rel D5 := by
    have ht : D5.a ⊔ D5.b = (⊤ : D5) := by decide
    have hb : D5.a ⊓ D5.b = (⊥ : D5) := by decide
    change _ ∈ Submodule.span ℝ _
    apply Submodule.subset_span
    apply Set.mem_union_right
    refine ⟨(D5.a, D5.b), ?_⟩
    simp [ht, hb]
  have hac : Finsupp.single D5.a (1 : ℝ) + Finsupp.single D5.c 1 -
      Finsupp.single (⊤ : D5) 1 - Finsupp.single (⊥ : D5) 1 ∈ rel D5 := by
    have ht : D5.a ⊔ D5.c = (⊤ : D5) := by decide
    have hb : D5.a ⊓ D5.c = (⊥ : D5) := by decide
    change _ ∈ Submodule.span ℝ _
    apply Submodule.subset_span
    apply Set.mem_union_right
    refine ⟨(D5.a, D5.c), ?_⟩
    simp [ht, hb]
  have h := (rel D5).sub_mem hab hac
  convert h using 1 <;> abel

theorem test_not_injective : ¬ Function.Injective (toSimp D5) := by
  intro h
  have := h eq_atoms
  exact (show D5.b ≠ D5.c by decide) this

end OMA.P_mo_186301

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186301.main) := by
  intro h
  exact OMA.P_mo_186301.test_not_injective (h OMA.P_mo_186301.D5)
