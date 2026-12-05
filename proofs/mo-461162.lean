import OMAStatements.S_mo_461162
import Mathlib

universe u v w

open CategoryTheory Opposite TopologicalSpace TopCat OMA.S_mo_461162

theorem mo461162_glue {X : TopCat.{u}} (F : X.Presheaf (Type v)) (hF : F.IsSheaf) {ι : Type w}
    (V : ι → Opens X) (W : Opens X) (hW : W = iSup V) (hle : ∀ i, V i ≤ W) :
    (∀ s t : F.obj (op W),
      (∀ i, F.map (homOfLE (hle i)).op s = F.map (homOfLE (hle i)).op t) → s = t) ∧
    (∀ sf : ∀ i, F.obj (op (V i)), TopCat.Presheaf.IsCompatible F V sf →
      ∃ s : F.obj (op W), ∀ i, F.map (homOfLE (hle i)).op s = sf i) := by
  subst hW
  refine ⟨fun s t h => ?_, fun sf hsf => ?_⟩
  · have hc : TopCat.Presheaf.IsCompatible F V (fun i => F.map (homOfLE (hle i)).op s) := by
      intro i j
      dsimp only
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.map_comp,
        ← F.map_comp]
      rfl
    obtain ⟨gl, -, huniq⟩ := hF.isSheafUniqueGluing_types _ hc
    exact (huniq s (fun i => rfl)).trans (huniq t (fun i => (h i).symm)).symm
  · obtain ⟨gl, hgl, -⟩ := hF.isSheafUniqueGluing_types sf hsf
    exact ⟨gl, hgl⟩

theorem mo461162_part1 (X : TopCat.{u}) [DiscreteTopology X] (F : X.Presheaf (Type v))
    (hF : F.IsSheaf) (U : Opens X) : Function.Bijective (pointRestrictions F U) := by
  have hW : U = iSup (fun x : U => pointOpen (x : X)) := by
    apply le_antisymm
    · intro y hy
      exact Opens.mem_iSup.mpr ⟨⟨y, hy⟩, Set.mem_singleton y⟩
    · exact iSup_le fun x => Set.singleton_subset_iff.mpr x.2
  have hle : ∀ x : U, pointOpen (x : X) ≤ U := fun x => Set.singleton_subset_iff.mpr x.2
  obtain ⟨hinj, hsurj⟩ := mo461162_glue F hF (fun x : U => pointOpen (x : X)) U hW hle
  refine ⟨fun s t h => hinj s t (fun i => congrFun h i), fun sf => ?_⟩
  have hc : TopCat.Presheaf.IsCompatible F (fun x : U => pointOpen (x : X)) sf := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rfl
    · have hbot : pointOpen (i : X) ⊓ pointOpen (j : X) =
          iSup (fun e : PEmpty.{1} => (e.elim : Opens X)) := by
        rw [iSup_of_empty]
        apply le_bot_iff.mp
        intro y hy
        have hy' : y ∈ ({(i : X)} : Set X) ∩ {(j : X)} := hy
        have h1' : y = (i : X) := hy'.1
        have h2' : y = (j : X) := hy'.2
        exact (hij (Subtype.ext (h1'.symm.trans h2'))).elim
      exact (mo461162_glue F hF _ _ hbot (fun e => e.elim)).1 _ _ (fun e => e.elim)
  obtain ⟨s, hs⟩ := hsurj sf hc
  exact ⟨s, funext hs⟩

theorem mo461162_part2 :
    ¬ (∀ (X : TopCat.{u}) [DiscreteTopology X] (F : X.Presheaf (Type v)),
      F.IsSheaf → ∀ U : Opens X,
      Nonempty (F.obj (op U) ≃ Σ x : U, F.obj (op (pointOpen (x : X))))) := by
  intro h
  have hF : TopCat.Presheaf.IsSheaf (X := TopCat.of PEmpty.{u+1})
      ((Functor.const _).obj PUnit.{v+1}) :=
    Presheaf.isSheaf_of_isTerminal _ CategoryTheory.Limits.Types.isTerminalPUnit
  obtain ⟨e⟩ := h (TopCat.of PEmpty.{u+1}) _ hF ⊥
  exact PEmpty.elim (e PUnit.unit).1.1

theorem OMA.solution : type_of% @OMA.S_mo_461162.main :=
  ⟨mo461162_part1, mo461162_part2⟩
