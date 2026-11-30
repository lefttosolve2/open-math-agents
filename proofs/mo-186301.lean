import OMAStatements.S_mo_186301

/-!
The pentagon lattice `N5` (`⊥ < b < c < ⊤`, with `a` incomparable to `b` and `c`)
refutes Conjecture 1: `a ⊔ b = a ⊔ c = ⊤` and `a ⊓ b = a ⊓ c = ⊥`, so
`[b] = [⊤] + [⊥] - [a] = [c]` although `b ≠ c`.
-/

namespace MO186301Proof

open OMA.S_mo_186301

inductive N5 : Type
  | bot | a | b | c | top
  deriving DecidableEq

namespace N5

def le : N5 → N5 → Bool
  | bot, _ => true
  | _, top => true
  | a, a => true
  | b, b => true
  | b, c => true
  | c, c => true
  | _, _ => false

def sup : N5 → N5 → N5
  | bot, y => y
  | x, bot => x
  | top, _ => top
  | _, top => top
  | a, a => a
  | a, _ => top
  | _, a => top
  | b, b => b
  | b, c => c
  | c, b => c
  | c, c => c

def inf : N5 → N5 → N5
  | top, y => y
  | x, top => x
  | bot, _ => bot
  | _, bot => bot
  | a, a => a
  | a, _ => bot
  | _, a => bot
  | b, b => b
  | b, c => b
  | c, b => b
  | c, c => c

instance : Lattice N5 where
  le x y := le x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := sup
  inf := inf
  le_sup_left x y := by cases x <;> cases y <;> rfl
  le_sup_right x y := by cases x <;> cases y <;> rfl
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> rfl
  inf_le_right x y := by cases x <;> cases y <;> rfl
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

instance : BoundedOrder N5 where
  top := top
  le_top x := by cases x <;> rfl
  bot := bot
  bot_le x := by cases x <;> rfl

lemma rel_mem (x y : N5) :
    Finsupp.single x (1 : ℝ) + Finsupp.single y 1 - Finsupp.single (x ⊔ y) 1
      - Finsupp.single (x ⊓ y) 1 ∈ rel N5 :=
  Submodule.subset_span (Or.inr ⟨(x, y), rfl⟩)

end N5

open N5

theorem not_injective : ¬ Function.Injective (toSimp N5) := by
  intro h
  have hbc : toSimp N5 N5.b = toSimp N5 N5.c := by
    unfold toSimp
    rw [Submodule.Quotient.eq]
    have h1 := rel_mem N5.a N5.b
    have h2 := rel_mem N5.a N5.c
    have e1 : (N5.a ⊔ N5.b) = N5.top := rfl
    have e2 : (N5.a ⊓ N5.b) = N5.bot := rfl
    have e3 : (N5.a ⊔ N5.c) = N5.top := rfl
    have e4 : (N5.a ⊓ N5.c) = N5.bot := rfl
    rw [e1, e2] at h1
    rw [e3, e4] at h2
    have := (rel N5).sub_mem h1 h2
    convert this using 1
    abel
  exact absurd (h hbc) (by decide)

end MO186301Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186301.main) := by
  intro h
  exact MO186301Proof.not_injective (h MO186301Proof.N5)
