import OMAStatements.S_arxiv_2307_15248
import Mathlib

open OMA.S_arxiv_2307_15248

namespace OMA.P_arxiv_2307_15248

theorem scalar {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (z : G) (hz : z ∈ Subgroup.center G) :
    ∃ c : ℂ, ∀ v, ρ z v = c • v := by
  have hz' : z ∈ Submonoid.center G := by
    rw [Submonoid.mem_center_iff]
    exact Subgroup.mem_center_iff.mp hz
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).2 (Representation.IntertwiningMap.centralMul ρ z hz')
  refine ⟨c, fun v => ?_⟩
  have := congrArg (fun f : Representation.IntertwiningMap ρ ρ => f v) hc
  simp only [Representation.IntertwiningMap.algebraMap_apply] at this
  exact this.symm

theorem uniq {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V] (c c' : ℂ)
    (h : ∀ v : V, c • v = c' • v) : c = c' := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have : (c - c') • v = 0 := by rw [sub_smul, h v, sub_self]
  rcases smul_eq_zero.mp this with h1 | h1
  · exact sub_eq_zero.mp h1
  · exact absurd h1 hv

end OMA.P_arxiv_2307_15248

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_15248.main := by
  intro p _ G _ _ _ V _ _ _ ρ hG hirr hinj
  have := hirr
  have : Nontrivial V := by
    have : IsSimpleModule (MonoidAlgebra ℂ G) ρ.asModule := inferInstance
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  refine ⟨IsPGroup.center_nontrivial hG, ?_⟩
  choose c hc using fun z : Subgroup.center G => OMA.P_arxiv_2307_15248.scalar ρ z.1 z.2
  let f : Subgroup.center G →* ℂ :=
    { toFun := c
      map_one' := by
        apply OMA.P_arxiv_2307_15248.uniq (V := V)
        intro v
        rw [← hc 1, one_smul]
        simp
      map_mul' := by
        intro x y
        apply OMA.P_arxiv_2307_15248.uniq (V := V)
        intro v
        rw [← hc (x * y), mul_smul, ← hc y, ← hc x]
        simp }
  refine isCyclic_of_injective_ringHom f ?_
  intro x y hxy
  have h1 : ρ x.1 = ρ y.1 := by
    ext v
    rw [hc x v, hc y v]
    rw [show c x = c y from hxy]
  exact Subtype.ext (hinj h1)
