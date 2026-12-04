import OMAStatements.S_mo_393746
import Mathlib

-- Proof against a statement another account has sent (pull request 151043); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393746.main)`.

open CategoryTheory

theorem OMA.S_mo_393746.sol.{u} : type_of% @OMA.S_mo_393746.main.{u} := by
  intro J R _ _ _ M N h _ _ hcont hsurj hcpt y hy
  have hnat : ∀ {j k : J} (f : j ⟶ k) (x : M.obj j), h.app k (M.map f x) = N.map f (h.app j x) := by
    intro j k f x
    exact NatTrans.naturality_apply h f x
  let F : J ⥤ TopCat.{u} :=
    { obj := fun j => TopCat.of {x : M.obj j | h.app j x = y j}
      map := fun {j k} f => TopCat.ofHom
        { toFun := fun x => ⟨M.map f x.1, by
            show h.app k (M.map f x.1) = y k
            rw [hnat, x.2, hy]⟩
          continuous_toFun := continuous_induced_rng.2 ((hcont f).comp continuous_subtype_val) }
      map_id := by
        intro j
        ext x
        simp
      map_comp := by
        intro j k l f g
        ext x
        simp }
  haveI : ∀ j, Nonempty (F.obj j) := fun j => by
    obtain ⟨x, hx⟩ := hsurj j (y j)
    exact ⟨⟨x, hx⟩⟩
  haveI : ∀ j, CompactSpace (F.obj j) := fun j =>
    isCompact_iff_compactSpace.mp (hcpt j (y j))
  haveI : ∀ j, T2Space (F.obj j) := fun j => by
    show T2Space {x : M.obj j | h.app j x = y j}
    infer_instance
  obtain ⟨u⟩ := TopCat.nonempty_limitCone_of_compact_t2_cofiltered_system F
  refine ⟨fun j => (u.1 j).1, ?_, fun j => (u.1 j).2⟩
  intro j k f
  have := u.2 f
  exact congrArg Subtype.val this

theorem OMA.solution : type_of% @OMA.S_mo_393746.main := OMA.S_mo_393746.sol
