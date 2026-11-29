import OMAStatements.S_arxiv_2308_11587

/-! Proof of Theorem 2.1 of Machacek (arXiv:2308.11587) by the probabilistic union bound. -/

namespace OMA.Machacek2308

open Finset OMA.S_arxiv_2308_11587
open scoped Classical

private lemma card_fails_eq {V : Type} [Fintype V] [DecidableEq V] {k ell : ℕ}
    (C : Clause V k ell) :
    (Finset.univ.filter (fun color : V → Bool => Fails C color)).card =
      2 ^ (Fintype.card V - k + ell) := by
  classical
  let img : Finset V := Finset.univ.image C.position
  have himg_card : img.card = k := by
    rw [Finset.card_image_of_injective _ C.position.injective, Finset.card_fin]
  have hk_le : k ≤ Fintype.card V := by
    rw [← himg_card]
    exact Finset.card_le_univ img
  let comp : Finset V := Finset.univ \ img
  have hcomp_card : comp.card = Fintype.card V - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, himg_card]
  -- Bijection between failing colorings and (Fin ell -> Bool) x (comp -> Bool)
  let decode : (Fin ell → Bool) × ({v : V // v ∈ comp} → Bool) → (V → Bool) :=
    fun ⟨f, g⟩ v =>
      if hv : v ∈ img then
        f (C.part (Classical.choose (Finset.mem_image.mp hv)))
      else
        g ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
  have hdecode_pos : ∀ (f : Fin ell → Bool) (g : {v : V // v ∈ comp} → Bool) (i : Fin k),
      decode (f, g) (C.position i) = f (C.part i) := by
    intro f g i
    have hmem : C.position i ∈ img := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    simp only [decode, dif_pos hmem]
    have hch := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
    have heq : Classical.choose (Finset.mem_image.mp hmem) = i := C.position.injective hch
    rw [heq]
  have hdecode_out : ∀ (f : Fin ell → Bool) (g : {v : V // v ∈ comp} → Bool) (v : V)
      (hv : v ∈ comp), decode (f, g) v = g ⟨v, hv⟩ := by
    intro f g v hv
    have hnot : v ∉ img := (Finset.mem_sdiff.mp hv).2
    simp only [decode, dif_neg hnot]
  have hdecode_fails : ∀ x, Fails C (decode x) := by
    rintro ⟨f, g⟩ i j hij
    rw [hdecode_pos, hdecode_pos, hij]
  have hdecode_inj : Function.Injective decode := by
    rintro ⟨f₁, g₁⟩ ⟨f₂, g₂⟩ heq
    apply Prod.ext
    · funext c
      obtain ⟨i, rfl⟩ := C.covers c
      have h1 := congrFun heq (C.position i)
      rwa [hdecode_pos, hdecode_pos] at h1
    · funext ⟨v, hv⟩
      have h1 := congrFun heq v
      rwa [hdecode_out _ _ v hv, hdecode_out _ _ v hv] at h1
  have himage_eq :
      Finset.univ.image decode = Finset.univ.filter (fun color : V → Bool => Fails C color) := by
    ext color
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨x, rfl⟩; exact hdecode_fails x
    · intro hf
      let f : Fin ell → Bool := fun c => color (C.position (Classical.choose (C.covers c)))
      let g : {v : V // v ∈ comp} → Bool := fun v => color v.1
      refine ⟨(f, g), ?_⟩
      funext v
      by_cases hv : v ∈ img
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        rw [hdecode_pos]
        dsimp only [f]
        exact hf (Classical.choose (C.covers (C.part i))) i
          (Classical.choose_spec (C.covers (C.part i)))
      · have hvc : v ∈ comp := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
        rw [hdecode_out _ _ v hvc]
  rw [← himage_eq, Finset.card_image_of_injective _ hdecode_inj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_coe, hcomp_card, ← pow_add, add_comm]

end OMA.Machacek2308

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_11587.main := by
  classical
  intro V _ k ell m sizes _ _ hge2 hsum C hcard hm
  have hell_le_k : ell ≤ k := by
    calc ell = ∑ _j : Fin ell, 1 := by simp
      _ ≤ ∑ j : Fin ell, sizes j := Finset.sum_le_sum fun j _ => by have := hge2 j; omega
      _ = k := hsum
  by_cases hm0 : m = 0
  · refine ⟨fun _ => false, fun i => ?_⟩
    exact absurd i.isLt (by omega)
  · have hpos_m : 0 < m := Nat.pos_of_ne_zero hm0
    let i0 : Fin m := ⟨0, hpos_m⟩
    have hk_le_V : k ≤ Fintype.card V := by
      have h := Fintype.card_le_of_injective (C i0).position (C i0).position.injective
      simpa using h
    let bad : Fin m → Finset (V → Bool) :=
      fun i => Finset.univ.filter (fun color : V → Bool => OMA.S_arxiv_2308_11587.Fails (C i) color)
    have hbad_card : ∀ i, (bad i).card = 2 ^ (Fintype.card V - k + ell) :=
      fun i => OMA.Machacek2308.card_fails_eq (C i)
    have hunion_lt : (Finset.univ.biUnion bad).card < (Finset.univ : Finset (V → Bool)).card := by
      calc (Finset.univ.biUnion bad).card
          ≤ ∑ i : Fin m, (bad i).card := Finset.card_biUnion_le
        _ = m * 2 ^ (Fintype.card V - k + ell) := by
            simp [hbad_card]
        _ < 2 ^ (k - ell) * 2 ^ (Fintype.card V - k + ell) :=
            Nat.mul_lt_mul_of_pos_right hm (pow_pos (by norm_num) _)
        _ = 2 ^ Fintype.card V := by
            rw [← pow_add]
            congr 1
            omega
        _ = (Finset.univ : Finset (V → Bool)).card := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
    have hne : (Finset.univ \ Finset.univ.biUnion bad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset (V → Bool)) ⊆ Finset.univ.biUnion bad :=
        Finset.sdiff_eq_empty_iff_subset.mp hemp
      exact not_le.mpr hunion_lt (Finset.card_le_card hsub)
    obtain ⟨color, hcol⟩ := hne
    refine ⟨color, fun i hfail => ?_⟩
    have hnot : color ∉ Finset.univ.biUnion bad := (Finset.mem_sdiff.mp hcol).2
    apply hnot
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfail⟩⟩
