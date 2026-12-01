import OMAStatements.S_mo_511095
import Mathlib

open FirstOrder FirstOrder.Language OMA.S_mo_511095
private def L : Language := ⟨fun _ => Empty, fun n => PLift (n = 2)⟩
private abbrev X := Bool × Bool
private def rr (x z : X) := z.1 = x.1 ∧ z.2 = true
private instance : L.Structure X where
  funMap f := f.elim
  RelMap := fun {n} r v => rr (v ⟨0, by have := r.down; omega⟩) (v ⟨1, by have := r.down; omega⟩)
private def Y : L.Substructure (Nat → X) where
  carrier := {f | ∃ N, ∀ i ≥ N, f i ≠ (true,true)}
  fun_mem f := f.elim
private def c (b : Bool) : Y := ⟨fun _ => (b,false), 0, by simp⟩
private def p : L.Formula Unit := (Relations.boundedFormula (L := L) (PLift.up (rfl : 2 = 2)) ![Term.var (.inl ()), Term.var (.inr 0)]).ex
private theorem spec (b : Bool) : p.Realize (fun _ => c b) ↔ b = false := by
  rw [p, Formula.Realize, BoundedFormula.realize_ex]
  change (∃ z : Y, ∀ i : Nat, rr (b,false) (z.val i)) ↔ _
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨N,hN⟩ := z.property
    cases b with
    | false => rfl
    | true => exact False.elim (hN N le_rfl (Prod.ext (h N).1 (h N).2))
  · rintro rfl
    exact ⟨⟨fun _ => (false,true), 0, by simp⟩, fun _ => ⟨rfl,rfl⟩⟩
private def flipPower (n : Nat) : (Fin n → X) ≃[L] (Fin n → X) where
  toFun f i := (!(f i).1,(f i).2)
  invFun f i := (!(f i).1,(f i).2)
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp
  map_fun' f := f.elim
  map_rel' := by
    intro k r v
    obtain ⟨rfl⟩ := r
    change (∀ i, ((!(v 1 i).1) = (!(v 0 i).1) ∧ (v 1 i).2 = true)) ↔ (∀ i, (v 1 i).1 = (v 0 i).1 ∧ (v 1 i).2 = true)
    exact ⟨fun h i => ⟨Bool.not_inj (h i).1, (h i).2⟩, fun h i => ⟨congrArg Bool.not (h i).1, (h i).2⟩⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511095.main) := by
  intro h
  obtain ⟨q,n,H⟩ := h L X Nat Y (by
    intro F g
    refine ⟨fun i => if i ∈ F then g i else (false,false), ⟨F.sup id + 1, ?_⟩, fun i hi => if_pos hi⟩
    intro i hi
    have hn : i ∉ F := fun hh => by have := Finset.le_sup (f := id) hh; simp at this; omega
    simp [hn]) p
  obtain ⟨_,ha⟩ := H (c false)
  obtain ⟨_,hb⟩ := H (c true)
  have ht := ha.mp ((spec false).mpr rfl)
  have he := (StrongHomClass.realize_formula (flipPower n) q (v := fun (_ : Unit) (_ : Fin n) => (false,false))).mpr ht
  exact Bool.noConfusion ((spec true).mp (hb.mpr he))
