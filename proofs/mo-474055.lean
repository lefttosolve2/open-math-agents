import OMAStatements.S_mo_474055

/-!
# Proof for MO 474055

Relates realizability of a poset `P` by a closed transitive relation `R` on a
compact Hausdorff space `X` to equipping `P` with a Hausdorff topology with
closed partial order that is a continuous surjection from a closed subset `D ⊆ X`:
- Forward: take `D = {x | R x x}` and the quotient topology on `P` via `f`. Since
  the kernel `{f x = f y}` is closed in `D × D`, `f` is a closed map from the
  normal space `D`, making `P` Hausdorff; compactness of `{(x, y) | R x y}` then
  makes the order closed in `P × P`.
- Backward: pull back the order on `P` along `f : D → P`; compactness of `D × D`
  and closedness of the order on `P` make `{(x, y) | R x y}` compact, hence closed
  in `X × X`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_474055.main := by
  intro X P _ _ _ _
  constructor
  · rintro ⟨R, hR_closed, _, f, hf_surj, hf_ord⟩
    let D : Set X := {x : X | R x x}
    have hD_closed : IsClosed D :=
      hR_closed.preimage (continuous_id.prodMk continuous_id)
    have : CompactSpace D := isCompact_iff_compactSpace.mp hD_closed.isCompact
    let fD : D → P := fun x => f ⟨x.val, x.prop⟩
    have hfD_surj : Function.Surjective fD := fun p =>
      let ⟨⟨x, hx⟩, h⟩ := hf_surj p
      ⟨⟨x, hx⟩, h⟩
    have hfD_ord : ∀ x y : D, R x.val y.val ↔ fD x ≤ fD y := fun x y =>
      hf_ord ⟨x.val, x.prop⟩ ⟨y.val, y.prop⟩
    let t : TopologicalSpace P := TopologicalSpace.coinduced fD inferInstance
    letI := t
    have hfD_cont : Continuous fD := continuous_coinduced_rng
    have hclosed_map : ∀ F : Set D, IsClosed F → IsClosed (fD '' F) := by
      intro F hF
      rw [isClosed_coinduced]
      let K : Set (D × D) :=
        (Set.univ ×ˢ F) ∩ {xy : D × D | R xy.1.val xy.2.val ∧ R xy.2.val xy.1.val}
      have hK_closed : IsClosed K := by
        refine (isClosed_univ.prod hF).inter (IsClosed.inter ?_ ?_)
        · exact hR_closed.preimage (continuous_subtype_val.prodMap continuous_subtype_val)
        · exact hR_closed.preimage
            ((continuous_subtype_val.prodMap continuous_subtype_val).comp continuous_swap)
      have hK_img_closed : IsClosed (Prod.fst '' K) :=
        (hK_closed.isCompact.image continuous_fst).isClosed
      have hpre : fD ⁻¹' (fD '' F) = Prod.fst '' K := by
        ext x
        constructor
        · rintro ⟨y, hyF, hyx⟩
          exact ⟨(x, y), ⟨⟨trivial, hyF⟩, (hfD_ord x y).mpr (hyx ▸ le_rfl),
            (hfD_ord y x).mpr (hyx ▸ le_rfl)⟩, rfl⟩
        · rintro ⟨⟨x', y⟩, ⟨⟨-, hyF⟩, hR1, hR2⟩, hfx⟩
          dsimp at hfx
          subst hfx
          exact ⟨y, hyF, le_antisymm ((hfD_ord y x').mp hR2) ((hfD_ord x' y).mp hR1)⟩
      rw [hpre]
      exact hK_img_closed
    have hfib_closed : ∀ p : P, IsClosed (fD ⁻¹' {p}) := by
      intro p
      obtain ⟨x₀, rfl⟩ := hfD_surj p
      have heq : fD ⁻¹' {fD x₀} = {x : D | R x.val x₀.val ∧ R x₀.val x.val} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, hfD_ord]
        exact le_antisymm_iff
      rw [heq]
      refine IsClosed.inter ?_ ?_
      · exact hR_closed.preimage ((continuous_subtype_val).prodMk continuous_const)
      · exact hR_closed.preimage (continuous_const.prodMk continuous_subtype_val)
    have hT2 : T2Space P := by
      refine ⟨fun {p₁ p₂} hp => ?_⟩
      have hdisj : Disjoint (fD ⁻¹' {p₁}) (fD ⁻¹' {p₂}) :=
        Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ => hp ((Set.mem_singleton_iff.mp h1).symm.trans h2)
      obtain ⟨U₀, V₀, hU₀, hV₀, hF₁, hF₂, hUV₀⟩ :=
        normal_separation (hfib_closed p₁) (hfib_closed p₂) hdisj
      refine ⟨(fD '' U₀ᶜ)ᶜ, (fD '' V₀ᶜ)ᶜ,
        (hclosed_map _ hU₀.isClosed_compl).isOpen_compl,
        (hclosed_map _ hV₀.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
      · rintro ⟨x, hxU, hfx⟩
        exact hxU (hF₁ hfx)
      · rintro ⟨x, hxV, hfx⟩
        exact hxV (hF₂ hfx)
      · rw [Set.disjoint_iff]
        rintro p ⟨hpU, hpV⟩
        obtain ⟨x, rfl⟩ := hfD_surj p
        have hxU : x ∈ U₀ := by_contra fun hx => hpU ⟨x, hx, rfl⟩
        have hxV : x ∈ V₀ := by_contra fun hx => hpV ⟨x, hx, rfl⟩
        exact Set.disjoint_left.mp hUV₀ hxU hxV
    have hle_closed : IsClosed {uv : P × P | uv.1 ≤ uv.2} := by
      let S : Set (D × D) := {xy : D × D | R xy.1.val xy.2.val}
      have hS_closed : IsClosed S :=
        hR_closed.preimage (continuous_subtype_val.prodMap continuous_subtype_val)
      have hord_img : {uv : P × P | uv.1 ≤ uv.2} = (Prod.map fD fD) '' S := by
        ext ⟨u, v⟩
        constructor
        · intro huv
          obtain ⟨x, rfl⟩ := hfD_surj u
          obtain ⟨y, rfl⟩ := hfD_surj v
          exact ⟨(x, y), (hfD_ord x y).mpr huv, rfl⟩
        · rintro ⟨⟨x, y⟩, hxy, hEq⟩
          cases hEq
          exact (hfD_ord x y).mp hxy
      rw [hord_img]
      exact (hS_closed.isCompact.image (hfD_cont.prodMap hfD_cont)).isClosed
    exact ⟨D, t, hD_closed, hT2, hle_closed, fD, hfD_cont, hfD_surj⟩
  · rintro ⟨D, t, hD_closed, hT2, hle_closed, f, hf_cont, hf_surj⟩
    letI := t
    let R : X → X → Prop := fun x y => ∃ (hx : x ∈ D) (hy : y ∈ D), f ⟨x, hx⟩ ≤ f ⟨y, hy⟩
    have : CompactSpace D := isCompact_iff_compactSpace.mp hD_closed.isCompact
    let S : Set (D × D) := (Prod.map f f) ⁻¹' {uv : P × P | uv.1 ≤ uv.2}
    have hS_closed : IsClosed S := hle_closed.preimage (hf_cont.prodMap hf_cont)
    have hR_img : {xy : X × X | R xy.1 xy.2} = (Prod.map Subtype.val Subtype.val) '' S := by
      ext ⟨x, y⟩
      constructor
      · rintro ⟨hx, hy, hle⟩
        exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), hle, rfl⟩
      · rintro ⟨⟨a, b⟩, hle, hEq⟩
        cases hEq
        exact ⟨a.prop, b.prop, hle⟩
    have hR_closed : IsClosed {xy : X × X | R xy.1 xy.2} := by
      rw [hR_img]
      exact (hS_closed.isCompact.image (continuous_subtype_val.prodMap continuous_subtype_val)).isClosed
    have hR_trans : Transitive R := by
      rintro x y z ⟨hx, hy, hxy⟩ ⟨_, hz, hyz⟩
      exact ⟨hx, hz, hxy.trans hyz⟩
    let g : {x : X // R x x} → P := fun x => f ⟨x.val, x.prop.1⟩
    have hg_surj : Function.Surjective g := by
      intro p
      obtain ⟨⟨d, hd⟩, rfl⟩ := hf_surj p
      exact ⟨⟨d, ⟨hd, hd, le_rfl⟩⟩, rfl⟩
    have hg_ord : ∀ x y : {x : X // R x x}, R x.val y.val ↔ g x ≤ g y :=
      fun x y => ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨x.prop.1, y.prop.1, h⟩⟩
    exact ⟨R, hR_closed, hR_trans, g, hg_surj, hg_ord⟩
