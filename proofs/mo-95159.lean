import OMAStatements.S_mo_95159
import Mathlib

namespace Aux95159

open CategoryTheory CategoryTheory.Limits

/-- The objects: dual numbers first, then the zero ring forever. -/
noncomputable def X : ℕ → CommAlgCat.{0} ℝ
  | 0 => CommAlgCat.of ℝ (DualNumber ℝ)
  | _ + 1 => CommAlgCat.of ℝ PUnit.{1}

/-- The only algebra map into the zero ring. -/
def toP (A : Type) [CommRing A] [Algebra ℝ A] : A →ₐ[ℝ] PUnit.{1} where
  toFun _ := PUnit.unit
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

noncomputable def f (n : ℕ) : X n ⟶ X (n + 1) := CommAlgCat.ofHom (toP (X n))

noncomputable def A : ℕ ⥤ CommAlgCat.{0} ℝ := Functor.ofSequence f

noncomputable def c : Cocone A where
  pt := CommAlgCat.of ℝ PUnit.{1}
  ι :=
    { app := fun i => CommAlgCat.ofHom (toP (X i))
      naturality := by
        intro i j g
        apply CommAlgCat.hom_ext
        apply AlgHom.ext
        intro x
        exact Subsingleton.elim (α := PUnit.{1}) _ _ }

lemma sub_of_cocone (s : Cocone A) : Subsingleton s.pt := by
  let g : PUnit.{1} →ₐ[ℝ] s.pt := (s.ι.app 1).hom
  have h1 : g 1 = 1 := map_one g
  have h0 : g 0 = 0 := map_zero g
  have h : (0 : s.pt) = 1 := by
    rw [← h1, ← h0]
  exact subsingleton_of_zero_eq_one h

noncomputable def isColim : IsColimit c where
  desc s := s.ι.app 1
  fac s j := by
    have := sub_of_cocone s
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    exact Subsingleton.elim _ _
  uniq s m _ := by
    have := sub_of_cocone s
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    exact Subsingleton.elim _ _

lemma regP : IsRegularRing PUnit.{1} := by
  rw [isRegularRing_iff]
  intro p hp
  exact absurd (Subsingleton.elim p ⊤) hp.ne_top

lemma eps_ne : (DualNumber.eps : DualNumber ℝ) ≠ 0 := by
  intro h
  have := congrArg TrivSqZeroExt.snd h
  simp at this

lemma notRegD : ¬ IsRegularRing (DualNumber ℝ) := by
  intro hreg
  have hloc := IsRegularLocalRing.of_isRegularRing_of_isLocalRing (DualNumber ℝ)
  have hk : Ring.KrullDimLE 0 (DualNumber ℝ) := by
    apply Ring.KrullDimLE.mk₀
    intro I hI
    rcases DualNumber.ideal_trichotomy I with rfl | rfl | rfl
    · exfalso
      have h0 : (DualNumber.eps : DualNumber ℝ) * DualNumber.eps ∈ (⊥ : Ideal (DualNumber ℝ)) := by
        simp
      rcases hI.mem_or_mem h0 with h | h <;> exact eps_ne (by simpa using h)
    · exact DualNumber.isMaximal_span_singleton_eps
    · exact absurd rfl hI.ne_top
  have h1 := hloc.spanFinrank_maximalIdeal
  have h2 : ringKrullDim (DualNumber ℝ) ≤ 0 := hk.krullDim_le
  rw [← h1] at h2
  have h3 : (IsLocalRing.maximalIdeal (DualNumber ℝ)).spanFinrank = 0 := by
    have : ((IsLocalRing.maximalIdeal (DualNumber ℝ)).spanFinrank : WithBot ℕ∞) ≤ ((0 : ℕ) : WithBot ℕ∞) := by
      simpa using h2
    exact Nat.le_zero.mp (by exact_mod_cast this)
  rw [Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)] at h3
  rw [DualNumber.maximalIdeal_eq_span_singleton_eps] at h3
  have : (DualNumber.eps : DualNumber ℝ) ∈ (⊥ : Ideal (DualNumber ℝ)) := by
    rw [← h3]; exact Ideal.mem_span_singleton_self _
  exact eps_ne (by simpa using this)

lemma finD : Algebra.FiniteType ℝ (DualNumber ℝ) := by
  have : Module.Finite ℝ (DualNumber ℝ) := inferInstanceAs (Module.Finite ℝ (ℝ × ℝ))
  infer_instance

lemma notDisc : ¬ DiscreteTopology ℝ := by
  intro h
  have := (isOpen_discrete ({0} : Set ℝ)).interior_eq
  rw [interior_singleton] at this
  exact Set.singleton_ne_empty _ this.symm

end Aux95159

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_95159.main := by
  intro h
  have key := h ℝ Aux95159.notDisc Aux95159.A Aux95159.c ?_ Aux95159.isColim
  · have h0 : IsRegularRing (Aux95159.A.obj 0) := key.mp Aux95159.regP 0
    exact Aux95159.notRegD h0
  · intro i
    cases i with
    | zero => exact Aux95159.finD
    | succ n =>
      have : Algebra.FiniteType ℝ PUnit.{1} := inferInstance
      exact this
