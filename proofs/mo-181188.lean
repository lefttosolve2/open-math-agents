import OMAStatements.S_mo_181188
open OMA.S_mo_181188
open CategoryTheory
namespace OMAAux_S_mo_181188
open CategoryTheory
def lineSet : SSet.{0} where
  obj k := {f : Fin (k.unop.len + 1) → ℤ // ∀ i j, |f i - f j| ≤ 1}
  map φ := TypeCat.ofHom (fun f => ⟨fun i => f.1 (φ.unop.toOrderHom i), fun _ _ => f.2 _ _⟩)
  map_id k := rfl
  map_comp f g := rfl
theorem main_aux : ¬ (∀ (X : ℕ → SSet.{0})
    (a b : (degreewiseProduct X).obj (Opposite.op (SimplexCategory.mk 0))),
    (∀ n, ConnectedByEdges (X n) (a n) (b n)) →
    ConnectedByEdges (degreewiseProduct X) a b) := by
  intro h
  let vtx : ℤ → lineSet.obj (Opposite.op (SimplexCategory.mk 0)) := fun m => ⟨fun _ => m, fun _ _ => by simp⟩
  have hedge : ∀ m : ℤ, Edge lineSet (vtx m) (vtx (m+1)) := by
    intro m
    let e : lineSet.obj (Opposite.op (SimplexCategory.mk 1)) :=
      ⟨fun i : Fin 2 => if i = 0 then m else m+1, fun i j => by
        change Fin 2 at i j
        fin_cases i <;> fin_cases j <;> simp⟩
    refine ⟨e, ?_, ?_⟩
    · apply Subtype.ext
      funext i
      have : (SimplexCategory.δ (1 : Fin 2)).toOrderHom i = (0 : Fin 2) := by
        change Fin 1 at i
        fin_cases i
        rfl
      show (if (SimplexCategory.δ (1 : Fin 2)).toOrderHom i = (0 : Fin 2) then m else m+1) = m
      rw [this]
      simp
    · apply Subtype.ext
      funext i
      have : (SimplexCategory.δ (0 : Fin 2)).toOrderHom i = (1 : Fin 2) := by
        change Fin 1 at i
        fin_cases i
        rfl
      show (if (SimplexCategory.δ (0 : Fin 2)).toOrderHom i = (0 : Fin 2) then m else m+1) = m+1
      rw [this]
      simp
  have hconn : ∀ n : ℕ, ConnectedByEdges lineSet (vtx 0) (vtx n) := by
    intro n
    induction n with
    | zero => exact Relation.EqvGen.refl _
    | succ n ih =>
      have := Relation.EqvGen.rel _ _ (hedge n)
      push_cast
      exact Relation.EqvGen.trans _ _ _ ih this
  have := h (fun _ => lineSet) (fun _ => vtx 0) (fun n => vtx n) (fun n => hconn n)
  have bound : ∀ a b : (degreewiseProduct (fun _ => lineSet)).obj (Opposite.op (SimplexCategory.mk 0)),
      Relation.EqvGen (Edge (degreewiseProduct (fun _ => lineSet))) a b →
      ∃ C : ℤ, ∀ n : ℕ, |(a n).1 (0 : Fin 1) - (b n).1 (0 : Fin 1)| ≤ C := by
    intro a b hab
    induction hab with
    | rel x y hxy =>
      refine ⟨1, fun n => ?_⟩
      obtain ⟨e, h1, h2⟩ := hxy
      have a1 := congrArg Subtype.val (congrFun h1 n)
      have a2 := congrArg Subtype.val (congrFun h2 n)
      rw [← a1, ← a2]
      exact (e n).2 _ _
    | refl x => exact ⟨0, fun n => by simp⟩
    | symm x y _ ih =>
      obtain ⟨C, hC⟩ := ih
      exact ⟨C, fun n => by rw [abs_sub_comm]; exact hC n⟩
    | trans x y z _ _ ih1 ih2 =>
      obtain ⟨C, hC⟩ := ih1
      obtain ⟨D, hD⟩ := ih2
      exact ⟨C + D, fun n => (abs_sub_le _ _ _).trans (add_le_add (hC n) (hD n))⟩
  obtain ⟨C, hC⟩ := bound _ _ this
  have h1 := hC (C.toNat + 1)
  change |(0:ℤ) - ((C.toNat + 1 : ℕ) : ℤ)| ≤ C at h1
  rw [zero_sub, abs_neg, Nat.abs_cast] at h1
  omega
end OMAAux_S_mo_181188

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181188.main) := by exact @OMAAux_S_mo_181188.main_aux
