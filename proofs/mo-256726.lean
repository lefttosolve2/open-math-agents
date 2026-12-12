import OMAStatements.S_mo_256726
import Mathlib

-- Problem: mo-256726
-- Upstream: https://mathoverflow.net/questions/256726
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_256726

open OMA.S_mo_256726

variable {A M Y Z : Type} [Ring A] [AddCommGroup M] [Module A M]
  [AddCommGroup Y] [Module A Y] [AddCommGroup Z] [Module A Z]

private def probe (y : Y) : A × M →ₗ[A] Y :=
  (LinearMap.toSpanSingleton A Y y).comp (LinearMap.fst A A M)

private theorem probe_apply (y : Y) (x : A × M) :
    probe y x = x.1 • y := rfl

private def postcomp {X : Type} [AddCommGroup X] [Module A X] (g : Y →ₗ[A] Z) :
    (X →ₗ[A] Y) →+ (X →ₗ[A] Z) where
  toFun p := g.comp p
  map_zero' := by ext x; simp
  map_add' p q := by ext x; simp

private theorem postcomp_equivariant {X : Type} [AddCommGroup X] [Module A X]
    (g : Y →ₗ[A] Z) : Equivariant (postcomp (X := X) g) := fun _ _ => rfl

private theorem equivariant_postcomp
    (F : (A × M →ₗ[A] Y) →+ (A × M →ₗ[A] Z)) (hF : Equivariant F) :
    ∃ f : Y →ₗ[A] Z, ∀ p, F p = f.comp p := by
  let value (y : Y) : Z := F (probe y) (1, 0)
  have evaluate (p : A × M →ₗ[A] Y) (x : A × M) : value (p x) = F p x := by
    have comp_probe : p.comp (probe x : Module.End A (A × M)) = probe (p x) := by
      apply LinearMap.ext
      intro t
      simp [probe_apply]
    have eq := LinearMap.congr_fun (hF p (probe x)) (1, 0)
    rw [comp_probe] at eq
    simpa [value, probe_apply] using eq
  let f : Y →ₗ[A] Z :=
    { toFun := value
      map_add' := fun y z => by
        have eq : (probe (y + z) : A × M →ₗ[A] Y) = probe y + probe z := by
          apply LinearMap.ext
          intro x
          simp [probe_apply, smul_add]
        simp [value, eq]
      map_smul' := fun a y => by
        calc
          value (a • y) = F (probe y) (a, 0) := by
            simpa [probe_apply] using evaluate (probe y) (a, 0)
          _ = a • value y := by
            change F (probe y) (a, 0) = a • F (probe y) (1, 0)
            simpa using (F (probe y)).map_smul a ((1 : A), (0 : M)) }
  exact ⟨f, fun p => LinearMap.ext fun x => (evaluate p x).symm⟩

private theorem ordered_iff_covers :
    Ordered A (A × M) Y Z ↔ Covers A Y Z := by
  classical
  constructor
  · rintro ⟨ι, finite, F, hF, injF, trace⟩
    obtain ⟨f, hf⟩ := equivariant_postcomp F hF
    refine ⟨ι, finite, f, ?_, ?_⟩
    · intro u v huv
      have eq : (probe u : A × M →ₗ[A] (ι → Y)) = probe v := by
        apply injF
        rw [hf, hf]
        apply LinearMap.ext
        intro x
        simp [probe_apply, huv]
      simpa [probe_apply] using LinearMap.congr_fun eq ((1 : A), (0 : M))
    · intro g z hz
      obtain ⟨y, rfl⟩ := hz
      have ht : InTrace A (A × M) Y (g.comp (probe y)) :=
        AddSubgroup.subset_closure ⟨postcomp g, postcomp_equivariant g, probe y, rfl⟩
      obtain ⟨p, hp⟩ := (trace _).mp ht
      refine ⟨p (1, 0), ?_⟩
      rw [hf] at hp
      simpa [probe_apply] using LinearMap.congr_fun hp ((1 : A), (0 : M))
  · rintro ⟨ι, finite, f, injf, covers⟩
    let _ : Fintype ι := Fintype.ofFinite ι
    let F : (A × M →ₗ[A] (ι → Y)) →+ (A × M →ₗ[A] Z) := postcomp f
    refine ⟨ι, finite, F, postcomp_equivariant f, ?_, ?_⟩
    · intro p q eq
      exact LinearMap.ext fun x => injf (LinearMap.congr_fun eq x)
    · intro q
      constructor
      · intro hq
        have hle : AddSubgroup.closure
            {r | ∃ G : (A × M →ₗ[A] Y) →+ (A × M →ₗ[A] Z),
              Equivariant G ∧ ∃ p, G p = r} ≤ F.range := by
          apply (AddSubgroup.closure_le _).mpr
          rintro r ⟨G, hG, p, rfl⟩
          obtain ⟨g, hg⟩ := equivariant_postcomp G hG
          let e := LinearEquiv.ofInjective f injf
          let lift := e.symm.toLinearMap.comp
            (g.codRestrict f.range fun y => covers g ⟨y, rfl⟩)
          change ∃ t, F t = G p
          refine ⟨lift.comp p, ?_⟩
          rw [hg]
          apply LinearMap.ext
          intro x
          change f (e.symm ⟨g (p x), _⟩) = g (p x)
          exact congrArg Subtype.val (e.apply_symm_apply _)
        exact hle hq
      · rintro ⟨p, rfl⟩
        let single (i : ι) := LinearMap.single A (fun _ : ι => Y) i
        let proj (i : ι) := LinearMap.proj (R := A) (φ := fun _ : ι => Y) i
        have eq : F p = ∑ i, (f.comp (single i)).comp ((proj i).comp p) := by
          apply LinearMap.ext
          intro x
          simp only [LinearMap.sum_apply, LinearMap.comp_apply]
          change f (p x) = ∑ i, f (Pi.single i (p x i))
          rw [← map_sum, LinearMap.sum_single_apply]
        rw [eq]
        apply AddSubgroup.sum_mem
        intro i _
        exact AddSubgroup.subset_closure
          ⟨postcomp (f.comp (single i)), postcomp_equivariant _, (proj i).comp p, rfl⟩

private theorem covers_ring_iff :
    Covers A A M ↔ ∃ (ι : Type) (_ : Finite ι), Nonempty ((ι → A) ≃ₗ[A] M) := by
  constructor
  · rintro ⟨ι, finite, f, injf, covers⟩
    refine ⟨ι, finite, ⟨LinearEquiv.ofBijective f ⟨injf, ?_⟩⟩⟩
    intro x
    exact covers (LinearMap.toSpanSingleton A M x) ⟨1, by simp⟩
  · rintro ⟨ι, finite, ⟨e⟩⟩
    exact ⟨ι, finite, e.toLinearMap, e.injective, fun _ _ _ => e.surjective _⟩

private theorem covers_simple [IsNoetherian A A] [IsSimpleModule A M] : Covers A M A := by
  let C := isotypicComponent A A M
  obtain ⟨n, ⟨e⟩⟩ := (IsIsotypicOfType.isotypicComponent A A M).linearEquiv_fun
  let f : (Fin n → M) →ₗ[A] A := C.subtype.comp e.symm.toLinearMap
  refine ⟨Fin n, inferInstance, f, C.subtype_injective.comp e.symm.injective, ?_⟩
  intro g z hz
  have hC : g.range ≤ C := by
    by_cases h : g = 0
    · simp [h]
    · exact le_sSup ⟨(LinearEquiv.ofInjective g (LinearMap.injective_of_ne_zero h)).symm⟩
  exact ⟨e ⟨z, hC hz⟩, by simp [f]⟩

end OMA.Aux_mo_256726

theorem OMA.solution : type_of% @OMA.S_mo_256726.main := by
  intro A M _ _ _
  have first := OMA.Aux_mo_256726.ordered_iff_covers (A := A) (M := M) (Y := M) (Z := A)
  have second := OMA.Aux_mo_256726.ordered_iff_covers (A := A) (M := M) (Y := A) (Z := M)
  constructor
  · exact or_congr first (second.trans OMA.Aux_mo_256726.covers_ring_iff)
  · intro noetherian simple
    exact Or.inl (first.mpr OMA.Aux_mo_256726.covers_simple)
