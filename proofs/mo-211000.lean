import OMAStatements.S_mo_211000
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.Complex

theorem OMA.solution : type_of% @OMA.S_mo_211000.main := by
  intro G _ _
  constructor
  · intro h χ
    apply MonoidHom.ext
    intro g
    have hg : g ∈ commutator G := h.symm ▸ Subgroup.mem_top g
    exact MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker χ hg)
  · intro h
    have : Finite (Abelianization G) := by
      change Finite (G ⧸ commutator G)
      infer_instance
    have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (Abelianization G)) :=
      ⟨⟨_, Complex.isPrimitiveRoot_exp _ (NeZero.ne _)⟩, rootsOfUnity.isCyclic _ _⟩
    apply top_unique
    intro g _
    rw [← Abelianization.ker_of G, MonoidHom.mem_ker]
    apply (CommGroup.forall_apply_eq_apply_iff (Abelianization G) (M := ℂ)).mp
    intro φ
    have hg := DFunLike.congr_fun (h (φ.comp Abelianization.of)) g
    simpa using hg
