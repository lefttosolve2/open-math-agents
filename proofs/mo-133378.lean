import OMAStatements.S_mo_133378
import Mathlib

open CategoryTheory CategoryTheory.Abelian

theorem OMA.solution : type_of% @OMA.S_mo_133378.main := by
  intro k _
  refine ⟨k, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro M N _ _
  haveI : Module.Free k M := Module.Free.of_basis (Module.Basis.ofVectorSpace k M)
  haveI : Module.Projective k M := Module.Projective.of_free
  haveI : CategoryTheory.Projective M := M.projective_of_categoryTheory_projective
  haveI : Module.Finite k (M →ₗ[k] N) := Module.Finite.linearMap (R := k) (S := k) M N
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k) (M := M →ₗ[k] N)
  let e := s.equivFin
  let r : ℕ := s.card
  let f : Fin r → (M →ₗ[k] N) := fun i => (e.symm i).1
  refine ⟨r, fun _ => 0, fun i => Ext.mk₀ (ModuleCat.ofHom (f i)), ?_⟩
  intro U hgen hcomp n
  ext x
  simp only [AddSubgroup.mem_top, iff_true]
  cases n with
  | zero =>
    have hx : Ext.mk₀ (Ext.homEquiv₀ x) = x := Ext.mk₀_homEquiv₀_apply x
    have hmem : (Ext.homEquiv₀ x).hom ∈ Submodule.span k (Set.range f) := by
      have hrng : Set.range f = (s : Set (M →ₗ[k] N)) := by
        ext φ
        simp only [Set.mem_range, Finset.mem_coe, f]
        constructor
        · rintro ⟨i, rfl⟩
          exact (e.symm i).2
        · intro hφ
          exact ⟨e ⟨φ, hφ⟩, by simp⟩
      rw [hrng, hs]
      trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hmem
    have hsum : Ext.homEquiv₀ x = ∑ i : Fin r, ModuleCat.ofHom (c i • f i) := by
      apply ModuleCat.hom_ext
      rw [← hc]
      simp [ModuleCat.hom_sum]
    rw [← hx, hsum, Ext.mk₀_sum]
    refine U 0 |>.sum_mem fun i _ => ?_
    have hterm : Ext.mk₀ (ModuleCat.ofHom (c i • f i)) =
        (Ext.mk₀ (c i • 𝟙 M)).comp (Ext.mk₀ (ModuleCat.ofHom (f i))) rfl := by
      rw [Ext.mk₀_comp_mk₀]
      refine congrArg Ext.mk₀ (ModuleCat.hom_ext (LinearMap.ext fun v => ?_))
      simp
    rw [hterm]
    exact hcomp 0 0 (Ext.mk₀ (c i • 𝟙 M)) (Ext.mk₀ (ModuleCat.ofHom (f i))) (hgen i)
  | succ m =>
    have hx : x = 0 := x.eq_zero_of_projective
    rw [hx]
    exact (U (m + 1)).zero_mem
