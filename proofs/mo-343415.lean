import OMAStatements.S_mo_343415
open OMA.S_mo_343415
open Set TopologicalSpace

lemma mo343415_open_hits {X : Type*} [TopologicalSpace X] {ι : Type*}
    (f : ι → X → X) (hf : ∀ i, Continuous (f i)) {U : Set X} (hU : IsOpen U) :
    IsOpen {x | (U ∩ range (fun i => f i x)).Nonempty} := by
  have he : {x | (U ∩ range (fun i => f i x)).Nonempty} = ⋃ i, (f i) ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y, hy, i, rfl⟩
      exact mem_iUnion.mpr ⟨i, hy⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨f i x, hi, ⟨i, rfl⟩⟩
  rw [he]
  exact isOpen_iUnion (fun i => hU.preimage (hf i))

lemma mo343415_basis_hits {X : Type*} [TopologicalSpace X] {B : Set (Set X)}
    (hB : IsTopologicalBasis B) (h0 : ∅ ∉ B) (s : X → Set X) :
    {x | Dense (s x)} = ⋂ U : B, {x | (U.val ∩ s x).Nonempty} := by
  ext x
  simp only [mem_ofPred_eq, mem_iInter]
  constructor
  · intro hx U
    exact hB.dense_iff.mp hx U.val U.property (nonempty_iff_ne_empty.mpr
      (fun he => h0 (he ▸ U.property)))
  · intro hx
    exact hB.dense_iff.mpr (fun U hU _ => hx ⟨U, hU⟩)

section

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

lemma mo343415_iter_map (T : X →L[𝕜] X) (n : ℕ) :
    ∃ L : X →L[𝕜] X, ∀ z, L z = (T : X → X)^[n] z := by
  induction n with
  | zero => exact ⟨ContinuousLinearMap.id 𝕜 X, fun z => rfl⟩
  | succ n ih =>
      obtain ⟨L, hL⟩ := ih
      exact ⟨L.comp T, fun z => (hL (T z)).trans (Function.iterate_succ_apply _ _ _).symm⟩

lemma mo343415_span_range (T : X →L[𝕜] X) (x : X) :
    (Submodule.span 𝕜 (orbit T x) : Set X) =
      range (fun L : {L : X →L[𝕜] X // ∀ z, L z ∈ Submodule.span 𝕜 (orbit T z)} =>
        L.val x) := by
  ext y
  constructor
  · intro hy
    refine Submodule.span_induction (p := fun y _ =>
      y ∈ range (fun L : {L : X →L[𝕜] X // ∀ z, L z ∈ Submodule.span 𝕜 (orbit T z)} =>
        L.val x)) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨n, rfl⟩
      obtain ⟨L, hL⟩ := mo343415_iter_map T n
      refine ⟨⟨L, fun z => Submodule.subset_span ?_⟩, hL x⟩
      exact ⟨n, (hL z).symm⟩
    · exact ⟨⟨0, fun z => by simp⟩, by simp⟩
    · rintro a b _ _ ⟨L, rfl⟩ ⟨M, rfl⟩
      exact ⟨⟨L.val + M.val, fun z => (Submodule.span 𝕜 (orbit T z)).add_mem
        (L.property z) (M.property z)⟩, rfl⟩
    · rintro c a _ ⟨L, rfl⟩
      exact ⟨⟨c • L.val, fun z => (Submodule.span 𝕜 (orbit T z)).smul_mem
        c (L.property z)⟩, rfl⟩
  · rintro ⟨L, rfl⟩
    exact L.property x

lemma mo343415_cyclic_hits (T : X →L[𝕜] X) {U : Set X} (hU : IsOpen U) :
    IsOpen {x | (U ∩ (Submodule.span 𝕜 (orbit T x) : Set X)).Nonempty} := by
  simp only [mo343415_span_range T]
  exact mo343415_open_hits _ (fun L => L.val.continuous) hU

lemma mo343415_dense_compl_singleton (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X]
    [Nontrivial X] (x : X) :
    Dense ({x} : Set X)ᶜ := by
  intro y
  by_cases hy : y = x
  · subst y
    obtain ⟨v, hv⟩ := exists_ne (0 : X)
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let r : ℝ := ε / (2 * ‖v‖)
    have hr : 0 < r := div_pos hε (mul_pos (by norm_num) hvn)
    let a : 𝕜 := r
    have ha : a ≠ 0 := RCLike.ofReal_ne_zero.mpr hr.ne'
    have hav : a • v ≠ 0 := smul_ne_zero ha hv
    refine ⟨x + a • v, ?_, ?_⟩
    · change x + a • v ≠ x
      intro he
      exact hav (add_left_cancel (he.trans (add_zero x).symm))
    · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul]
      change ‖(r : 𝕜)‖ * ‖v‖ < ε
      rw [RCLike.norm_ofReal, abs_of_pos hr]
      have he : r * ‖v‖ = ε / 2 := by
        dsimp [r]
        field_simp
      rw [he]
      linarith
  · exact subset_closure (by simpa using hy)

lemma mo343415_hc_step [Nontrivial X] (T : X →L[𝕜] X) {x : X}
    (hx : Dense (orbit T x)) : Dense (orbit T (T x)) := by
  have hd := (mo343415_dense_compl_singleton 𝕜 x).inter_of_isOpen_left hx
    isClosed_singleton.isOpen_compl
  apply hd.mono
  rintro y ⟨hy, n, rfl⟩
  cases n with
  | zero => exact False.elim (hy (by simp))
  | succ n => exact ⟨n, (Function.iterate_succ_apply _ _ _).symm⟩

lemma mo343415_dense_hc [Nontrivial X] (T : X →L[𝕜] X) {x : X}
    (hx : Dense (orbit T x)) : Dense (HC T) := by
  apply hx.mono
  rintro y ⟨n, rfl⟩
  change Dense (orbit T ((T : X → X)^[n] x))
  induction n with
  | zero => exact hx
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact mo343415_hc_step T ih

end

theorem OMA.solution : type_of% @OMA.S_mo_343415.main := by
  classical
  intro 𝕜 X _ _ _ _ _ _ T h
  obtain ⟨x, hx⟩ := h
  have hd : Dense (HC T) := mo343415_dense_hc T hx
  have hsub : HC T ⊆ C T := fun _ hy => hy.mono (Submodule.subset_span)
  obtain ⟨B, hBc, hB0, hB⟩ := exists_countable_basis X
  let : Countable B := hBc.to_subtype
  have hc : C T = ⋂ U : B, {x | (U.val ∩ (Submodule.span 𝕜 (orbit T x) : Set X)).Nonempty} :=
    mo343415_basis_hits hB hB0 _
  have hh : HC T = ⋂ U : B, {x | (U.val ∩ orbit T x).Nonempty} :=
    mo343415_basis_hits hB hB0 _
  refine ⟨hsub, hd.mono hsub, ?_, ?_⟩
  · rw [hc]
    exact IsGδ.iInter (fun U => (mo343415_cyclic_hits T (hB.isOpen U.property)).isGδ)
  · apply IsMeagre.mono (t := C T \ HC T) (s := (HC T)ᶜ) (fun _ hz => hz.2)
    rw [hh, compl_iInter]
    apply isMeagre_iUnion
    intro U
    let V : Set X := {x | (U.val ∩ orbit T x).Nonempty}
    have hV : IsOpen V :=
      mo343415_open_hits _ (fun n : ℕ => T.continuous.iterate n) (hB.isOpen U.property)
    have hdV : Dense V := hd.mono (fun z hz => mem_iInter.mp (hh ▸ hz) U)
    have hn : IsNowhereDense Vᶜ := by
      change interior (closure Vᶜ) = ∅
      rw [hV.isClosed_compl.closure_eq]
      exact hdV.interior_compl
    exact hn.isMeagre
