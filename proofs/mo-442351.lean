import OMAStatements.S_mo_442351
import Mathlib
open CategoryTheory Opposite OMA.S_mo_442351
private instance (n : ℕ) : Finite (I n) := Finite.of_injective (fun t : I n => t.toFun) (fun _ _ h => DFunLike.ext _ _ (congrFun h))
private abbrev D (n : ℕ) := FintypeCat.of (I n)
private def F : SimplexCategoryᵒᵖ ⥤ FintypeCat where
 obj n := D n.unop.len
 map f := FintypeCat.homMk (fun t => OrderHom.comp t f.unop.toOrderHom)
private noncomputable abbrev X : SP := F ⋙ FintypeCat.toProfinite
private def meet (n : ℕ) (x t : I n) : I n := x ⊓ t

theorem OMA.solution : type_of% @OMA.S_mo_442351.main := by
 rintro ⟨P,h,k⟩
 have hc : Contract X := by
  refine ⟨(OrderHom.const _ 0 : I 0), fun n t => ⟨fun x => meet n x t, ?_⟩, ?_, ?_, ?_⟩
  · haveI : Finite (V X n) := inferInstanceAs (Finite (I n))
    exact continuous_of_discreteTopology
  · intro n x; apply DFunLike.ext (F := I n); intro i; exact min_eq_right (Fin.zero_le _)
  · intro n x; apply DFunLike.ext (F := I n); intro i; apply min_eq_left; exact Fin.le_last _
  · intros; rfl
 obtain ⟨s,hs,_⟩ := (k X).1 (h X hc)
 let a : I 0 := OrderHom.const _ 1
 let b : I 0 := OrderHom.const _ 0
 let e : I 1 := s 0 (a,b)
 obtain ⟨h0,h1⟩ := hs 0 a b
 have p : e 0 = 1 := congrArg (fun t : I 0 => t 0) h0
 have q : e 1 = 0 := congrArg (fun t : I 0 => t 0) h1
 have r := e.monotone (show (0 : Fin 2) ≤ 1 by decide)
 rw [p,q] at r
 exact (by decide : ¬ (1 : Fin 2) ≤ 0) r
