import OMAStatements.S_mo_372033
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace D8Core
open OMA.S_mo_372033

structure L where
  val : Fin 7
  deriving DecidableEq, Fintype

instance : PartialOrder L where
  le a b := a.val=0 ∨ b.val=6 ∨ a=b
  le_refl a := Or.inr (Or.inr rfl)
  le_trans := by decide +kernel
  le_antisymm := by decide +kernel

instance (a b : L) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.val=0 ∨ b.val=6 ∨ a=b))

def join (a b : L) : L :=
  if a.val=0 then b else if b.val=0 then a else if a=b then a else ⟨6⟩
def meet (a b : L) : L :=
  if a.val=6 then b else if b.val=6 then a else if a=b then a else ⟨0⟩

instance : Lattice L where
  __ := (inferInstance : PartialOrder L)
  sup := join
  inf := meet
  le_sup_left := by decide +kernel
  le_sup_right := by decide +kernel
  sup_le := by decide +kernel
  inf_le_left := by decide +kernel
  inf_le_right := by decide +kernel
  le_inf := by decide +kernel

instance : BoundedOrder L where
  bot := ⟨0⟩
  top := ⟨6⟩
  bot_le a := Or.inl rfl
  le_top a := Or.inr (Or.inl rfl)

def x : L := ⟨1⟩
def n : L → ℕ := fun t => if 2 ≤ t.val.val ∧ t.val.val ≤ 5 then 1 else 0

instance (m : L → ℕ) (v : L) : Fintype (Idx m v) := by
  unfold Idx
  infer_instance
instance (m : L → ℕ) (v : L) : DecidableEq (Idx m v) := by
  unfold Idx
  infer_instance

def topIndex (v : L) : Idx (topMult : L → ℕ) v :=
  ⟨⟨⊤,le_top⟩,⟨0,by simp [topMult]⟩⟩

def diff : Arrow (ZMod 2) (topMult : L → ℕ) n where
  atV v := {
    toFun := fun a _ => a (topIndex v)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  commutes := by
    intro v w h a
    funext j
    rfl

lemma nonbot : x ≠ ⊥ := by decide +kernel
lemma join_irreducible : ∀ a b : L, a ⊔ b=x → a=x ∨ b=x := by decide +kernel
lemma kernel : ∀ (v : L) (a : Idx (topMult : L → ℕ) v → ZMod 2),
    diff.atV v a=0 ↔ x ≤ v ∨ a=0 := by decide +kernel
lemma socle : hitsSocle diff := by unfold hitsSocle; decide +kernel
lemma dims : totalDim (topMult : L → ℕ)=7 ∧ totalDim n=8 := by decide +kernel
lemma consecutive : Consecutive (ZMod 2) x diff := .start diff kernel socle
lemma violation : ¬ totalDim n ≤ totalDim (topMult : L → ℕ) := by rw [dims.1,dims.2]; omega

end D8Core

namespace D8Core
open OMA.S_mo_372033
lemma full : ¬ (∀ (K L : Type) [Field K] [Lattice L] [BoundedOrder L] [Fintype L]
    [DecidableLE L] [DecidableEq L] (x : L), x ≠ ⊥ →
    (∀ a b : L, a ⊔ b = x → a = x ∨ b = x) →
    ∀ {m n : L → ℕ} (f : Arrow K m n), Consecutive K x f → totalDim n ≤ totalDim m) := by
  intro h
  exact violation (h (ZMod 2) L x nonbot join_irreducible diff consecutive)
end D8Core

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372033.main) := by
  exact D8Core.full
