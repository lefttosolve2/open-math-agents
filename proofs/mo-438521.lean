import OMAStatements.S_mo_438521
import Mathlib

open OMA.S_mo_438521 Matrix Algebra.GrothendieckAddGroup

theorem OMA.solution : type_of% @OMA.S_mo_438521.main := by
  refine ⟨fun R _ _ => ⟨fun t => !![1, t; 0, 1], fun s t h => by simpa using congrFun₂ h 0 1, fun s t => by simp [add_comm], fun t => by simp [sq, one_fin_two], fun M => ⟨by rintro ⟨t, ht, rfl⟩; simpa using ht, fun ⟨a, b, c, d⟩ => ⟨M 0 1, d, by ext i j; fin_cases i <;> fin_cases j <;> simp [*]⟩⟩⟩, fun E => ⟨E.dim 0, ⟨E.tr 0, E.cocycle 0⟩, fun n ⟨b, _⟩ => by simpa [V] using (b 0).finrank_eq⟩, ?_⟩
  have L {M G : Type} [AddCommMonoid M] [AddCommGroup G] (f : M →+ G) m : lift f (of m) = f m := DFunLike.congr_fun (lift.symm_apply_apply f) m
  have h i : (lift ((Nat.castAddMonoidHom ℤ).comp (Pi.evalAddMonoidHom (fun _ => ℕ) i))).comp restriction = lift (Nat.castAddMonoidHom ℤ) := lift.symm.injective (by ext; simp only [lift_symm_apply, AddMonoidHom.comp_apply, restriction]; rw [L, L, AddMonoidHom.comp_apply, L]; rfl)
  intro hs
  obtain ⟨a, ha⟩ := hs (of fun i => if i = 0 then 1 else 0)
  have := (DFunLike.congr_fun (h 0) a).trans (DFunLike.congr_fun (h 1) a).symm
  simp only [AddMonoidHom.comp_apply, ha] at this
  rw [L, L] at this
  simp at this
