import OMAReductions.R_Erdos86_erdos_86_R1_H2_R1
import Mathlib

/-! Enumerate the packing and use disjointness to recover both endpoint labels. -/

open Finset

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R1_H2_R1.H1 := by
  intro V M hne hd
  classical
  let E : Fin M.card ≃ (↑M : Type) := (Fintype.equivFinOfCardEq (by simp)).symm
  let edge (i : Fin M.card) : V × V := (E i).val
  have he (i : Fin M.card) : edge i ∈ M := (E i).property
  have he_inj : Function.Injective edge := fun i j h => E.injective (Subtype.ext h)
  refine ⟨fun i => (edge i).1, fun i => (edge i).2, ?_, he⟩
  rintro ⟨l,i⟩ ⟨r,j⟩ h
  change (if l then (edge i).1 else (edge i).2) = (if r then (edge j).1 else (edge j).2) at h
  have hi : (if l then (edge i).1 else (edge i).2) ∈ ({(edge i).1,(edge i).2} : Set V) := by
    cases l <;> simp
  have hj : (if r then (edge j).1 else (edge j).2) ∈ ({(edge j).1,(edge j).2} : Set V) := by
    cases r <;> simp
  have hij : i = j := by
    by_contra hij
    exact Set.disjoint_left.mp (hd _ (he i) _ (he j) (fun h => hij (he_inj h))) hi (h ▸ hj)
  subst j
  have hn := hne _ (he i)
  have hlr : l = r := by
    cases l <;> cases r <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, eq_self_iff_true] at h ⊢ <;> first | trivial | exact hn h | exact hn h.symm
  subst r
  rfl
