import OMAStatements.S_mo_474055

namespace OMA.P_mo_474055

open OMA.S_mo_474055

private lemma forward_dir_compact (X P : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PartialOrder P]
    (R : X → X → Prop) (hR_closed : IsClosed {xy : X × X | R xy.1 xy.2})
    (D : Set X) (hD_closed : IsClosed D)
    [CompactSpace D]
    (f : D → P) (hf_surj : Function.Surjective f)
    (hf_ord : ∀ x y : D, R x.val y.val ↔ f x ≤ f y) :
    ∃ (D' : Set X) (t : TopologicalSpace P),
      letI := t
      IsClosed D' ∧ T2Space P ∧ IsClosed {uv : P × P | uv.1 ≤ uv.2} ∧
        ∃ g : D' → P, Continuous g ∧ Function.Surjective g := by
  let t : TopologicalSpace P := TopologicalSpace.coinduced f inferInstance
  refine ⟨D, t, ?_⟩
  -- prove with explicit topology t on P
  have h_ord_closed_D : IsClosed {xy : D × D | f xy.1 ≤ f xy.2} := by
    have heq : {xy : D × D | f xy.1 ≤ f xy.2} =
        (fun xy : D × D => (xy.1.val, xy.2.val)) ⁻¹' {xy : X × X | R xy.1 xy.2} := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      exact (hf_ord x y).symm
    rw [heq]
    exact hR_closed.preimage
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have h_eq_closed_D : IsClosed {xy : D × D | f xy.1 = f xy.2} := by
    have heq : {xy : D × D | f xy.1 = f xy.2} =
        {xy : D × D | f xy.1 ≤ f xy.2} ∩ {xy : D × D | f xy.2 ≤ f xy.1} := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact le_antisymm_iff
    rw [heq]
    exact h_ord_closed_D.inter (h_ord_closed_D.preimage continuous_swap)
  have hsat_closed : ∀ K : Set D, IsClosed K → IsClosed (f ⁻¹' (f '' K)) := by
    intro K hK
    have hK_comp : IsCompact K := hK.isCompact
    have hprod_closed : IsClosed ((K ×ˢ Set.univ) ∩ {xy : D × D | f xy.1 = f xy.2}) :=
      (hK.prod isClosed_univ).inter h_eq_closed_D
    have hprod_comp : IsCompact ((K ×ˢ Set.univ) ∩ {xy : D × D | f xy.1 = f xy.2}) :=
      hprod_closed.isCompact
    have himg : Prod.snd '' ((K ×ˢ Set.univ) ∩ {xy : D × D | f xy.1 = f xy.2}) = f ⁻¹' (f '' K) := by
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
        Set.mem_ofPred_eq, Set.mem_preimage, Prod.exists]
      constructor
      · rintro ⟨x, y', ⟨hxK, hfx⟩, rfl⟩
        exact ⟨x, hxK, hfx⟩
      · rintro ⟨x, hxK, hfx⟩
        exact ⟨x, y, ⟨hxK, hfx⟩, rfl⟩
    rw [← himg]
    exact (hprod_comp.image continuous_snd).isClosed
  have hopen_coind : ∀ U : Set D, IsOpen U → @IsOpen P t ((f '' Uᶜ)ᶜ) := by
    intro U hU
    change IsOpen (f ⁻¹' (f '' Uᶜ)ᶜ)
    rw [Set.preimage_compl]
    exact (hsat_closed Uᶜ hU.isClosed_compl).isOpen_compl
  have hmem_coind : ∀ (U : Set D) (p : P), p ∈ (f '' Uᶜ)ᶜ ↔ f ⁻¹' {p} ⊆ U := by
    intro U p
    simp only [Set.mem_compl_iff, Set.mem_image, Set.subset_def, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · intro h x hx
      by_contra hnx
      exact h ⟨x, hnx, hx⟩
    · rintro h ⟨x, hnx, rfl⟩
      exact hnx (h x rfl)
  have hfiber_closed : ∀ p : P, IsClosed (f ⁻¹' {p}) := by
    intro p
    obtain ⟨x₀, rfl⟩ := hf_surj p
    have heq : f ⁻¹' {f x₀} = (fun y : D => (x₀, y)) ⁻¹' {xy : D × D | f xy.1 = f xy.2} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, eq_comm]
      rfl
    rw [heq]
    exact h_eq_closed_D.preimage (continuous_const.prodMk continuous_id)
  have hT2 : @T2Space P t := by
    refine @T2Space.mk P t fun p q hpq => ?_
    have hdisj : Disjoint (f ⁻¹' {p}) (f ⁻¹' {q}) := by
      rw [Set.disjoint_left]
      intro x hxp hxq
      exact hpq (hxp.symm.trans hxq)
    have hnorm : NormalSpace D := inferInstance
    obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ :=
      normal_separation (hfiber_closed p) (hfiber_closed q) hdisj
    refine ⟨(f '' Uᶜ)ᶜ, (f '' Vᶜ)ᶜ, hopen_coind U hU, hopen_coind V hV,
      (hmem_coind U p).mpr hpU, (hmem_coind V q).mpr hqV, ?_⟩
    rw [Set.disjoint_left]
    intro r hrU hrV
    obtain ⟨x, rfl⟩ := hf_surj r
    exact hUV.le_bot ⟨(hmem_coind U (f x)).mp hrU rfl, (hmem_coind V (f x)).mp hrV rfl⟩
  have hord_closed_P : @IsClosed (P × P) (@instTopologicalSpaceProd P P t t)
      {uv : P × P | uv.1 ≤ uv.2} := by
    rw [← @isOpen_compl_iff (P × P) {uv : P × P | uv.1 ≤ uv.2} (@instTopologicalSpaceProd P P t t)]
    rw [@isOpen_iff_forall_mem_open (P × P) (@instTopologicalSpaceProd P P t t)]
    rintro ⟨p, q⟩ hpq
    have hnot_le : ¬ p ≤ q := hpq
    have hsub : (f ⁻¹' {p}) ×ˢ (f ⁻¹' {q}) ⊆ ({xy : D × D | f xy.1 ≤ f xy.2})ᶜ := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩ hle
      exact hnot_le (hx ▸ hy ▸ hle)
    obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ :=
      generalized_tube_lemma (hfiber_closed p).isCompact (hfiber_closed q).isCompact
        h_ord_closed_D.isOpen_compl hsub
    refine ⟨(f '' Uᶜ)ᶜ ×ˢ (f '' Vᶜ)ᶜ, ?_,
      @IsOpen.prod _ _ t t _ _ (hopen_coind U hU) (hopen_coind V hV),
      ⟨(hmem_coind U p).mpr hpU, (hmem_coind V q).mpr hqV⟩⟩
    rintro ⟨p', q'⟩ ⟨hp', hq'⟩ hle
    obtain ⟨x, rfl⟩ := hf_surj p'
    obtain ⟨y, rfl⟩ := hf_surj q'
    have hxU : x ∈ U := (hmem_coind U (f x)).mp hp' rfl
    have hyV : y ∈ V := (hmem_coind V (f y)).mp hq' rfl
    exact hUV ⟨hxU, hyV⟩ (show (x, y) ∈ {xy : D × D | f xy.1 ≤ f xy.2} from hle)
  exact ⟨hD_closed, hT2, hord_closed_P, f, continuous_coinduced_rng, hf_surj⟩

private lemma forward_dir (X P : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PartialOrder P]
    (R : X → X → Prop) (hR_closed : IsClosed {xy : X × X | R xy.1 xy.2})
    (f : {x : X // R x x} → P) (hf_surj : Function.Surjective f)
    (hf_ord : ∀ x y, R x.val y.val ↔ f x ≤ f y) :
    ∃ (D : Set X) (t : TopologicalSpace P),
      letI := t
      IsClosed D ∧ T2Space P ∧ IsClosed {uv : P × P | uv.1 ≤ uv.2} ∧
        ∃ g : D → P, Continuous g ∧ Function.Surjective g := by
  have hD_closed : IsClosed {x : X | R x x} :=
    hR_closed.preimage (continuous_id.prodMk continuous_id)
  exact @forward_dir_compact X P _ _ _ _ R hR_closed {x : X | R x x} hD_closed
    (isCompact_iff_compactSpace.mp hD_closed.isCompact) f hf_surj hf_ord

private lemma closed_preimage_ord {D P : Type*} [TopologicalSpace D] [TopologicalSpace P]
    [PartialOrder P] (f : D → P) (hf : Continuous f)
    (hord : IsClosed {uv : P × P | uv.1 ≤ uv.2}) :
    IsClosed ((fun p : D × D => (f p.1, f p.2)) ⁻¹' {uv : P × P | uv.1 ≤ uv.2}) :=
  hord.preimage ((hf.comp continuous_fst).prodMk (hf.comp continuous_snd))

theorem solution : type_of% @OMA.S_mo_474055.main := by
  intro X P _ _ _ _
  constructor
  · rintro ⟨R, hR_closed, _, f, hf_surj, hf_ord⟩
    exact forward_dir X P R hR_closed f hf_surj hf_ord
  · rintro ⟨D, t, hD_closed, hT2, hord_closed, f, hf_cont, hf_surj⟩
    let R : X → X → Prop := fun x y => ∃ (hx : x ∈ D) (hy : y ∈ D), f ⟨x, hx⟩ ≤ f ⟨y, hy⟩
    have hR_refl : ∀ x, R x x ↔ x ∈ D := fun x =>
      ⟨fun ⟨hx, _, _⟩ => hx, fun hx => ⟨hx, hx, le_rfl⟩⟩
    have hR_closed : IsClosed {xy : X × X | R xy.1 xy.2} := by
      have hD_comp : IsCompact D := hD_closed.isCompact
      have hD_comp_space : CompactSpace D := isCompact_iff_compactSpace.mp hD_comp
      let E : Set (D × D) := (fun p : D × D => (f p.1, f p.2)) ⁻¹' {uv : P × P | uv.1 ≤ uv.2}
      have hE_closed : IsClosed E := @closed_preimage_ord D P _ t _ f hf_cont hord_closed
      have hE_comp : IsCompact E := hE_closed.isCompact
      have himg : (fun p : D × D => (p.1.val, p.2.val)) '' E = {xy : X × X | R xy.1 xy.2} := by
        ext ⟨x, y⟩
        simp only [Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq, E, R, Prod.exists,
          Subtype.exists]
        constructor
        · rintro ⟨a, ha, b, hb, hle, hpair⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          exact ⟨ha, hb, hle⟩
        · rintro ⟨hx, hy, hle⟩
          exact ⟨x, hx, y, hy, hle, rfl⟩
      rw [← himg]
      exact (hE_comp.image
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))).isClosed
    refine ⟨R, hR_closed, ?_, fun x => f ⟨x.val, (hR_refl x.val).mp x.2⟩, ?_, ?_⟩
    · rintro x y z ⟨hx, hy, hxy⟩ ⟨_, hz, hyz⟩
      exact ⟨hx, hz, le_trans hxy hyz⟩
    · intro p
      obtain ⟨⟨x, hx⟩, rfl⟩ := hf_surj p
      exact ⟨⟨x, (hR_refl x).mpr hx⟩, rfl⟩
    · intro x y
      constructor
      · rintro ⟨_, _, hle⟩
        exact hle
      · intro hle
        exact ⟨(hR_refl x.val).mp x.2, (hR_refl y.val).mp y.2, hle⟩

end OMA.P_mo_474055

theorem OMA.solution : type_of% @OMA.S_mo_474055.main := OMA.P_mo_474055.solution
