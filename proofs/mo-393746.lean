import OMAStatements.S_mo_393746
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Topology.Category.TopCat.Limits.Konig

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_393746.main := by
  intro J R _ _ _ M N h _ _ hc hs hk y hy
  have nat : ∀ {j k : J} (f : j ⟶ k) (x : M.obj j), h.app k (M.map f x) = N.map f (h.app j x) := by
    intro j k f x
    exact NatTrans.naturality_apply h f x
  let F : J ⥤ TopCat :=
    { obj := fun j => TopCat.of {x : M.obj j // h.app j x = y j}
      map := fun {j k} f => TopCat.ofHom
        ⟨fun x => ⟨M.map f x.1, by rw [nat, x.2, hy]⟩,
         Continuous.subtype_mk ((hc f).comp continuous_subtype_val) (fun x => by rw [Function.comp_apply, nat, x.2, hy])⟩
      map_id := by
        intro j; ext x; simp
      map_comp := by
        intro j k l f g; ext x; simp }
  have i1 : ∀ j, Nonempty (F.obj j) := fun j => by
    obtain ⟨x, hx⟩ := hs j (y j); exact ⟨⟨x, hx⟩⟩
  have i2 : ∀ j, CompactSpace (F.obj j) := fun j => isCompact_iff_compactSpace.mp (hk j (y j))
  have i3 : ∀ j, T2Space (F.obj j) := fun j => by
    change T2Space {x : M.obj j // h.app j x = y j}
    infer_instance
  have s0 := TopCat.nonempty_limitCone_of_compact_t2_cofiltered_system F
  obtain ⟨s⟩ := s0
  refine ⟨fun j => (s.1 j).1, ?_, fun j => (s.1 j).2⟩
  intro j k f
  have := s.2 f
  exact congrArg Subtype.val this
