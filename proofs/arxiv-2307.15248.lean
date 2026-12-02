import OMAStatements.S_arxiv_2307_15248
import Mathlib

/-!
Proof of arxiv-2307.15248 (the centre of a `p`-group with a faithful irreducible complex
representation is nontrivial and cyclic). A nontrivial `p`-group has nontrivial centre. For `z`
central, `ρ z` is an intertwining endomorphism of the irreducible `ρ`, hence a scalar `c z`
(Schur's lemma over `ℂ`); `z ↦ c z` is a monoid hom into `ℂ`, injective because `ρ` is faithful,
so the finite centre is cyclic.
-/

namespace OMA.P_arxiv_2307_15248

open Representation

theorem scalar_of_central {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (z : G) (hz : z ∈ Subgroup.center G) : ∃ c : ℂ, ∀ v, ρ z v = c • v := by
  let f : IntertwiningMap ρ ρ := ⟨ρ z, fun g => by
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul,
      (Subgroup.mem_center_iff.1 hz g)]⟩
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).2 f
  refine ⟨c, fun v => ?_⟩
  have := congrArg (fun F : IntertwiningMap ρ ρ => F v) hc
  simp only [IntertwiningMap.algebraMap_apply] at this
  exact this.symm

end OMA.P_arxiv_2307_15248

open Representation OMA.P_arxiv_2307_15248 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2307_15248.main := by
  intro p _ G _ _ _ V _ _ _ ρ hp hirr hinj
  refine ⟨hp.center_nontrivial, ?_⟩
  have hV : Nontrivial V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have : (⊥ : Subrepresentation ρ) = ⊤ := by
      ext v; simp [Subsingleton.elim v 0]
    exact bot_ne_top this
  obtain ⟨v0, hv0⟩ := exists_ne (0 : V)
  choose c hc using fun z : Subgroup.center G => scalar_of_central ρ z.1 z.2
  have hcv : ∀ z w : Subgroup.center G, c z = c w ↔ z = w := by
    intro z w
    constructor
    · intro h
      apply Subtype.ext
      apply hinj
      ext v
      rw [hc z v, hc w v, h]
    · rintro rfl; rfl
  have key : ∀ (z : Subgroup.center G) (a : ℂ), (∀ v, ρ z.1 v = a • v) → c z = a := by
    intro z a ha
    have h1 := hc z v0
    rw [ha v0] at h1
    exact (smul_left_injective ℂ hv0 h1).symm
  let φ : Subgroup.center G →* ℂ :=
    { toFun := c
      map_one' := key 1 1 (fun v => by simp)
      map_mul' := fun z w => key (z * w) (c z * c w) (fun v => by
        simp only [Subgroup.coe_mul, map_mul, Module.End.mul_apply, hc z, hc w, smul_smul]
        try rw [mul_comm]) }
  exact isCyclic_of_subgroup_isDomain φ (fun z w h => (hcv z w).1 h)
