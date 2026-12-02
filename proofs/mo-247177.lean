import OMAStatements.S_mo_247177
import Mathlib
open CategoryTheory

namespace OMA.X

def toF (M : Type) [Monoid M] (m : ℕ) : ComposableArrows (SingleObj M) m → (Fin m → M) :=
  fun F i => (F.map (homOfLE (Fin.castSucc_le_succ i)) : M)

noncomputable def ofF (M : Type) [Monoid M] (m : ℕ) (f : Fin m → M) : ComposableArrows (SingleObj M) m :=
  ComposableArrows.mkOfObjOfMapSucc (fun _ => SingleObj.star M) (fun i => (f i : M))

theorem cnt (M : Type) [Monoid M] (m : ℕ) :
    Nat.card (ComposableArrows (SingleObj M) m) = Nat.card (Fin m → M) := by
  apply Nat.card_congr
  refine ⟨toF M m, ofF M m, ?_, ?_⟩
  · intro F
    refine ComposableArrows.ext (fun i => rfl) ?_
    intro i hi
    simp [ofF, toF, ComposableArrows.map']
    exact ComposableArrows.mkOfObjOfMapSucc_map_succ (obj := fun _ : Fin (m+1) => SingleObj.star M) (mapSucc := fun j : Fin m => F.map (homOfLE (Fin.castSucc_le_succ j))) i hi
  · intro f
    funext i
    simp [ofF, toF, ComposableArrows.mkOfObjOfMapSucc_map_succ]


instance (M : Type) [Monoid M] [Fintype M] : FinCategory (SingleObj M) where
  fintypeObj := inferInstanceAs (Fintype PUnit)
  fintypeHom := fun _ _ => inferInstanceAs (Fintype M)

end OMA.X


namespace OMA.X
theorem aux (f : Multiplicative (ZMod 2) → ZMod 2) (hinj : Function.Injective f) (h1 : f 1 = 1)
    (hm : f (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1) =
      f (Multiplicative.ofAdd 1) * f (Multiplicative.ofAdd 1)) : False := by
  have hx : (Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) = 1 := by
    decide
  rw [hx, h1] at hm
  have key : ∀ m : ZMod 2, 1 = m * m → m = 1 := by decide
  have h2 : f (Multiplicative.ofAdd 1) = f 1 := by rw [key _ hm, h1]
  have h3 := hinj h2
  exact absurd h3 (by decide)

theorem nf (F : SingleObj (Multiplicative (ZMod 2)) ⥤ SingleObj (ZMod 2)) [F.Faithful] : False := by
  refine aux (fun g => F.map (X := SingleObj.star _) (Y := SingleObj.star _) g) ?_ ?_ ?_
  · intro x y h
    exact F.map_injective h
  · exact F.map_id (SingleObj.star _)
  · exact F.map_comp (X := SingleObj.star _) (Y := SingleObj.star _) (Z := SingleObj.star _)
      (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 2))
end OMA.X

open OMA.X in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247177.main) := by
  intro h
  have hc : ∀ m, OMA.S_mo_247177.chainCount (SingleObj (Multiplicative (ZMod 2))) m
      = OMA.S_mo_247177.chainCount (SingleObj (ZMod 2)) m := by
    intro m
    unfold OMA.S_mo_247177.chainCount
    rw [cnt, cnt]
    exact Nat.card_congr (Equiv.piCongrRight fun _ => Multiplicative.toAdd)
  have hz : OMA.S_mo_247177.zeta (SingleObj (Multiplicative (ZMod 2)))
      = OMA.S_mo_247177.zeta (SingleObj (ZMod 2)) := by
    simp only [OMA.S_mo_247177.zeta, hc]
  obtain ⟨e⟩ := h _ _ hz
  exact OMA.X.nf e.functor
