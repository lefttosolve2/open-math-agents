import OMAStatements.S_arxiv_2111_05698
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2111.05698`: Equality patterns classify the symmetric-group orbits of words

- Forward direction: if `σ : Equiv.Perm (Fin k)` satisfies `σ (u i) = v i` for all `i`, then
  injectivity of `σ` gives `u i = u j ↔ σ (u i) = σ (u j) ↔ v i = v j`.
- Backward direction: assuming `∀ i j, u i = u j ↔ v i = v j`, the images `S = univ.image u`
  and `T = univ.image v` are in bijection via `e₁ : {x // x ∈ S} ≃ {y // y ∈ T}` sending
  `u i` to `v i`. Hence their complements in `Fin k` have equal cardinality, giving a
  bijection `e₂ : {x // ¬ x ∈ S} ≃ {y // ¬ y ∈ T}` via `Fintype.equivOfCardEq`. Gluing
  `e₁` and `e₂` through `Equiv.sumCompl` produces `σ : Equiv.Perm (Fin k)` with
  `σ (u i) = v i` for all `i`.
-/

namespace OMA.S_arxiv_2111_05698.ProofAux

private lemma main_proof : ∀ (k t : ℕ) (u v : Fin t → Fin k),
    (∃ σ : Equiv.Perm (Fin k), ∀ i, σ (u i) = v i) ↔
      ∀ i j, u i = u j ↔ v i = v j := by
  intro k t u v
  constructor
  · rintro ⟨σ, hσ⟩ i j
    rw [← hσ i, ← hσ j]
    exact σ.injective.eq_iff.symm
  · intro h
    let S : Finset (Fin k) := Finset.univ.image u
    let T : Finset (Fin k) := Finset.univ.image v
    have mem_u : ∀ x : {x : Fin k // x ∈ S}, ∃ i : Fin t, u i = x.val := by
      intro x
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 x.property
      exact ⟨i, hi⟩
    have mem_v : ∀ y : {y : Fin k // y ∈ T}, ∃ i : Fin t, v i = y.val := by
      intro y
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 y.property
      exact ⟨i, hi⟩
    let idxU : {x : Fin k // x ∈ S} → Fin t := fun x => Classical.choose (mem_u x)
    let idxV : {y : Fin k // y ∈ T} → Fin t := fun y => Classical.choose (mem_v y)
    let e₁ : {x : Fin k // x ∈ S} ≃ {y : Fin k // y ∈ T} :=
      { toFun := fun x => ⟨v (idxU x), Finset.mem_image_of_mem v (Finset.mem_univ _)⟩
        invFun := fun y => ⟨u (idxV y), Finset.mem_image_of_mem u (Finset.mem_univ _)⟩
        left_inv := fun x => Subtype.ext <| by
          let y : {y : Fin k // y ∈ T} :=
            ⟨v (idxU x), Finset.mem_image_of_mem v (Finset.mem_univ _)⟩
          have hv : v (idxV y) = v (idxU x) := Classical.choose_spec (mem_v y)
          exact ((h (idxV y) (idxU x)).2 hv).trans (Classical.choose_spec (mem_u x))
        right_inv := fun y => Subtype.ext <| by
          let x : {x : Fin k // x ∈ S} :=
            ⟨u (idxV y), Finset.mem_image_of_mem u (Finset.mem_univ _)⟩
          have hu : u (idxU x) = u (idxV y) := Classical.choose_spec (mem_u x)
          exact ((h (idxU x) (idxV y)).1 hu).trans (Classical.choose_spec (mem_v y)) }
    have hcard₁ : Fintype.card {x : Fin k // x ∈ S} = Fintype.card {y : Fin k // y ∈ T} :=
      Fintype.card_congr e₁
    have hcard₂ : Fintype.card {x : Fin k // ¬ x ∈ S} = Fintype.card {y : Fin k // ¬ y ∈ T} := by
      rw [Fintype.card_subtype_compl (fun x : Fin k => x ∈ S),
        Fintype.card_subtype_compl (fun y : Fin k => y ∈ T), hcard₁]
    let e₂ : {x : Fin k // ¬ x ∈ S} ≃ {y : Fin k // ¬ y ∈ T} := Fintype.equivOfCardEq hcard₂
    let σ : Equiv.Perm (Fin k) :=
      (Equiv.sumCompl (fun x : Fin k => x ∈ S)).symm.trans
        ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (fun y : Fin k => y ∈ T)))
    refine ⟨σ, fun i => ?_⟩
    have hi : u i ∈ S := Finset.mem_image_of_mem u (Finset.mem_univ i)
    have hstep1 : σ (u i) = (e₁ ⟨u i, hi⟩).val := by
      change (Equiv.sumCompl (fun y : Fin k => y ∈ T))
          (Equiv.sumCongr e₁ e₂
            ((Equiv.sumCompl (fun x : Fin k => x ∈ S)).symm (u i))) = (e₁ ⟨u i, hi⟩).val
      rewrite [Equiv.sumCompl_symm_apply_of_pos hi]
      rfl
    have hstep2 : (e₁ ⟨u i, hi⟩).val = v (idxU ⟨u i, hi⟩) := rfl
    have hu_eq : u (idxU ⟨u i, hi⟩) = u i := Classical.choose_spec (mem_u ⟨u i, hi⟩)
    rw [hstep1, hstep2]
    exact (h (idxU ⟨u i, hi⟩) i).1 hu_eq

end OMA.S_arxiv_2111_05698.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05698.main :=
  OMA.S_arxiv_2111_05698.ProofAux.main_proof
