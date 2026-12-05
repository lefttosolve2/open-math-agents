import OMAStatements.S_arxiv_2407_19999
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2407.19999`: Stable annihilators of direct sums

We prove `stableAnnihilator R (M × N) = stableAnnihilator R M ∩ stableAnnihilator R N`.
- If multiplication by `r` on `M × N` factors through `Fin n → R`, composing with the
  canonical inclusions `inl`/`inr` and projections `fst`/`snd` factors multiplication by `r`
  on `M` and on `N` through `Fin n → R`.
- Conversely, if multiplication by `r` on `M` factors through `Fin m → R` and on `N` through
  `Fin n → R`, combining the factorizations via `finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)`
  factors multiplication by `r` on `M × N` through `Fin (m + n) → R`.
-/

namespace OMA.S_arxiv_2407_19999.ProofAux

open OMA.S_arxiv_2407_19999 (stableAnnihilator)

private lemma main_proof : ∀ (R M N : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N],
    stableAnnihilator R (M × N) = stableAnnihilator R M ∩ stableAnnihilator R N := by
  intro R M N _ _ _ _ _ _ _ _ _
  ext r
  constructor
  · rintro ⟨n, a, b, hab⟩
    constructor
    · refine ⟨n, a.comp (LinearMap.inl R M N), (LinearMap.fst R M N).comp b, fun x => ?_⟩
      rewrite [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.fst_apply,
        hab (x, 0)]
      rfl
    · refine ⟨n, a.comp (LinearMap.inr R M N), (LinearMap.snd R M N).comp b, fun y => ?_⟩
      rewrite [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.snd_apply,
        hab (0, y)]
      rfl
  · rintro ⟨⟨m, a₁, b₁, h₁⟩, ⟨n, a₂, b₂, h₂⟩⟩
    let a : (M × N) →ₗ[R] (Fin (m + n) → R) :=
      { toFun := fun p i => Sum.elim (a₁ p.1) (a₂ p.2) (finSumFinEquiv.symm i)
        map_add' := fun p q => by
          funext i
          change Sum.elim (a₁ (p.1 + q.1)) (a₂ (p.2 + q.2)) (finSumFinEquiv.symm i) =
            Sum.elim (a₁ p.1) (a₂ p.2) (finSumFinEquiv.symm i) +
              Sum.elim (a₁ q.1) (a₂ q.2) (finSumFinEquiv.symm i)
          cases finSumFinEquiv.symm i with
          | inl j => exact congr_fun (a₁.map_add p.1 q.1) j
          | inr k => exact congr_fun (a₂.map_add p.2 q.2) k
        map_smul' := fun c p => by
          funext i
          change Sum.elim (a₁ (c • p.1)) (a₂ (c • p.2)) (finSumFinEquiv.symm i) =
            c • Sum.elim (a₁ p.1) (a₂ p.2) (finSumFinEquiv.symm i)
          cases finSumFinEquiv.symm i with
          | inl j => exact congr_fun (a₁.map_smul c p.1) j
          | inr k => exact congr_fun (a₂.map_smul c p.2) k }
    let b : (Fin (m + n) → R) →ₗ[R] (M × N) :=
      { toFun := fun f =>
          (b₁ (fun j => f (finSumFinEquiv (Sum.inl j))),
           b₂ (fun k => f (finSumFinEquiv (Sum.inr k))))
        map_add' := fun f g =>
          Prod.ext (b₁.map_add _ _) (b₂.map_add _ _)
        map_smul' := fun c f =>
          Prod.ext (b₁.map_smul c _) (b₂.map_smul c _) }
    refine ⟨m + n, a, b, fun p => ?_⟩
    apply Prod.ext
    · change b₁ (fun j => Sum.elim (a₁ p.1) (a₂ p.2)
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j)))) = r • p.1
      have hleft : (fun j => Sum.elim (a₁ p.1) (a₂ p.2)
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j)))) = a₁ p.1 := by
        funext j
        rw [Equiv.symm_apply_apply, Sum.elim_inl]
      rw [hleft, h₁ p.1]
    · change b₂ (fun k => Sum.elim (a₁ p.1) (a₂ p.2)
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr k)))) = r • p.2
      have hright : (fun k => Sum.elim (a₁ p.1) (a₂ p.2)
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr k)))) = a₂ p.2 := by
        funext k
        rw [Equiv.symm_apply_apply, Sum.elim_inr]
      rw [hright, h₂ p.2]

end OMA.S_arxiv_2407_19999.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_19999.main :=
  OMA.S_arxiv_2407_19999.ProofAux.main_proof
