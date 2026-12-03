import OMAStatements.S_mo_85040
import Mathlib

/-!
Restriction to a finite set is continuous for the product topologies, so it maps the closure of
the power maps into the closure of the restricted power maps. Conversely a basic open set of the
product topology only constrains finitely many coordinates, so a power map whose restriction to
those coordinates is close to that of `f` lies in the given neighbourhood of `f`. The last part is
the fact that a map into a subspace of a product is continuous exactly when its coordinates are.
-/

theorem OMA.solution : type_of% @OMA.S_mo_85040.main := by
  constructor
  · intro G _ _ _ f
    constructor
    · rintro ⟨hfc, hfcl⟩
      refine ⟨hfc, fun S => ?_⟩
      have hρ : Continuous fun (g : G → G) (x : S) => g x :=
        continuous_pi fun x => continuous_apply (x : G)
      exact map_mem_closure hρ hfcl (by
        rintro _ ⟨n, rfl⟩
        exact ⟨n, rfl⟩)
    · rintro ⟨hfc, hS⟩
      refine ⟨hfc, ?_⟩
      rw [mem_closure_iff]
      intro o ho hfo
      obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp ho f hfo
      have hO : IsOpen (Set.pi Set.univ fun x : I => u x.1) :=
        isOpen_set_pi Set.finite_univ fun x _ => (hu x.1 x.2).1
      have hfO : (fun x : I => f x) ∈ Set.pi Set.univ fun x : I => u x.1 :=
        fun x _ => (hu x.1 x.2).2
      obtain ⟨g, hgO, n, rfl⟩ := mem_closure_iff.mp (hS I) _ hO hfO
      exact ⟨fun x => x ^ n, hsub fun a ha => hgO ⟨a, ha⟩ (Set.mem_univ _), n, rfl⟩
  · intro G _ _ _ Y _ k
    exact Topology.IsInducing.subtypeVal.continuous_iff.trans continuous_pi_iff
