import OMAStatements.S_mo_433010
import Mathlib

/-!
# Proof for mo-433010: Closedness, compactness, and kernel injectivity for ZMod 2 characters

Identifies the image of nonunital ring homomorphisms `A →ₙ+* ZMod 2` inside `A → ZMod 2`
by pointwise equations (`g 0 = 0`, additivity, multiplicativity), proves closedness and
compactness in the product of finite discrete spaces, and verifies kernel injectivity
since `ZMod 2` has only two elements.
-/

/-- Proof of `OMA.S_mo_433010.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_433010.main := by
  intro A _
  dsimp only
  let chars : Set (A → ZMod 2) := Set.range (fun f : A →ₙ+* ZMod 2 => (f : A → ZMod 2))
  have hchars : chars =
      {g : A → ZMod 2 | g 0 = 0} ∩
        (⋂ x : A, ⋂ y : A, {g : A → ZMod 2 | g (x + y) = g x + g y}) ∩
        (⋂ x : A, ⋂ y : A, {g : A → ZMod 2 | g (x * y) = g x * g y}) := by
    ext g
    simp only [chars, Set.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨⟨map_zero f, fun x y => map_add f x y⟩, fun x y => map_mul f x y⟩
    · rintro ⟨⟨h0, hadd⟩, hmul⟩
      exact ⟨{ toFun := g, map_zero' := h0, map_add' := hadd, map_mul' := hmul }, rfl⟩
  have hadd_cont : Continuous (fun p : ZMod 2 × ZMod 2 => p.1 + p.2) :=
    continuous_of_discreteTopology
  have hmul_cont : Continuous (fun p : ZMod 2 × ZMod 2 => p.1 * p.2) :=
    continuous_of_discreteTopology
  have hclosed : IsClosed chars := by
    rw [hchars]
    refine ((isClosed_eq (continuous_apply 0) continuous_const).inter ?_).inter ?_
    · refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
      have hcont : Continuous (fun g : A → ZMod 2 => g x + g y) :=
        hadd_cont.comp (Continuous.prodMk (continuous_apply x) (continuous_apply y))
      exact isClosed_eq (continuous_apply (x + y)) hcont
    · refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
      have hcont : Continuous (fun g : A → ZMod 2 => g x * g y) :=
        hmul_cont.comp (Continuous.prodMk (continuous_apply x) (continuous_apply y))
      exact isClosed_eq (continuous_apply (x * y)) hcont
  have hcompact : IsCompact chars := hclosed.isCompact
  refine ⟨hclosed, hcompact, ?_⟩
  intro f g hfg
  ext a
  have ha : f a = 0 ↔ g a = 0 := by
    have := Set.ext_iff.mp hfg a
    simpa using this
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
    have hlt := ZMod.val_lt x
    have hv : x.val = 0 ∨ x.val = 1 := by omega
    rcases hv with h | h
    · left; exact ZMod.val_injective 2 (h.trans ZMod.val_zero.symm)
    · right; exact ZMod.val_injective 2 (h.trans (ZMod.val_one 2).symm)
  rcases h01 (f a) with hf0 | hf1 <;> rcases h01 (g a) with hg0 | hg1
  · rw [hf0, hg0]
  · exact absurd (ha.mp hf0) (by rw [hg1]; exact one_ne_zero)
  · exact absurd (ha.mpr hg0) (by rw [hf1]; exact one_ne_zero)
  · rw [hf1, hg1]
