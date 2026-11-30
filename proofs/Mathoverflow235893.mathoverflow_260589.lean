import FormalConjectures.Mathoverflow.«235893»

/-!
Gro-Tsen's MathOverflow 260589 theorem on connected bijections:
transfinite recursion matches one point in each open interval to the separation
obstruction `(U ∪ V)ᶜ ∪ (U ∩ V)` of every pair of nonempty open sets in `ℝ × ℝ`.
-/

section
open Set Function Cardinal TopologicalSpace Mathoverflow235893
open scoped Cardinal EuclideanGeometry

private abbrev Plane := ℝ × ℝ

private theorem reserved {ι β : Type} (S : ι → Set β) (hi : #ι ≤ 𝔠)
    (hb : #β = 𝔠) (h : ∀ i, 𝔠 ≤ #(S i)) :
    ∃ f : ι → β, Injective f ∧ (∀ i, f i ∈ S i) ∧ #((range f)ᶜ : Set β) = 𝔠 := by
  classical
  let T : ι ⊕ ℝ → Set β := Sum.elim S fun _ => univ
  have hc : #(ι ⊕ ℝ) ≤ 𝔠 := by simpa [mk_sum, mk_real, continuum_add_self] using add_le_add hi (le_refl 𝔠)
  obtain ⟨_, _, ho⟩ := exists_ord_eq_type_lt (ι ⊕ ℝ)
  have step (i : ι ⊕ ℝ) (g : ∀ j, j < i → β) : ∃ x ∈ T i, x ∉ range (fun j : Iio i => g j.1 j.2) := by
    by_contra! hn
    have hT : 𝔠 ≤ #(T i) := by cases i with | inl i => exact h i | inr _ => simp [T, hb]
    exact ((mk_Iio_lt i ho).trans_le (hc.trans hT)).not_ge ((mk_le_mk_of_subset hn).trans mk_range_le)
  let g := wellFounded_lt.fix fun i prev => (step i prev).choose
  have spec (i) : g i ∈ T i ∧ g i ∉ range (fun j : Iio i => g j.1) := by
    have eqn : g i = (step i fun j _ => g j).choose := WellFounded.fix_eq _ _ _
    exact eqn ▸ (step i fun j _ => g j).choose_spec
  have hg : Injective g := fun i j he => by
    rcases lt_trichotomy i j with h | rfl | h
    · exact ((spec j).2 ⟨⟨i, h⟩, he⟩).elim
    · rfl
    · exact ((spec i).2 ⟨⟨j, h⟩, he.symm⟩).elim
  let f i := g (.inl i)
  have hk : Injective (fun r : ℝ => (⟨g (.inr r), fun ⟨i, he⟩ => by cases hg he⟩ : ((range f)ᶜ : Set β))) :=
    fun _ _ he => Sum.inr.inj (hg (congrArg Subtype.val he))
  exact ⟨f, hg.comp Sum.inl_injective, fun i => (spec (.inl i)).1,
    ((mk_set_le _).trans_eq hb).antisymm (mk_real ▸ mk_le_of_injective hk)⟩

private theorem obs_card {U V : Set Plane} (hU : IsOpen U) (hV : IsOpen V)
    (hnU : U.Nonempty) (hnV : V.Nonempty) : 𝔠 ≤ #((U ∪ V)ᶜ ∪ (U ∩ V) : Set Plane) := by
  classical
  by_contra! small
  let S := (U ∪ V)ᶜ ∪ (U ∩ V)
  have out {p : Plane → ℝ} {W : Set Plane} (ho : IsOpen (p '' W)) (hn : (p '' W).Nonempty) :
      ∃ w ∈ W, p w ∉ p '' S := by
    obtain ⟨a, b, hab, hs⟩ := ho.exists_Ioo_subset hn
    by_contra! H
    have hsub : p '' W ⊆ p '' S := image_subset_iff.mpr H
    exact small.not_ge (((mk_Ioo_real hab).symm.le.trans (mk_le_mk_of_subset hs)).trans
      ((mk_le_mk_of_subset hsub).trans mk_image_le))
  obtain ⟨u, hu, hy⟩ := out (p := Prod.snd) (isOpenMap_snd U hU) (hnU.image _)
  obtain ⟨v, hv, hx⟩ := out (p := Prod.fst) (isOpenMap_fst V hV) (hnV.image _)
  let H := range (fun x : ℝ => (x, u.2))
  let L := range (fun y : ℝ => (v.1, y))
  have hHL : IsPreconnected (H ∪ L) :=
    IsPreconnected.union (v.1, u.2) ⟨v.1, rfl⟩ ⟨u.2, rfl⟩
      (isPreconnected_range (continuous_id.prodMk continuous_const))
      (isPreconnected_range (continuous_const.prodMk continuous_id))
  have avoid : ∀ z ∈ H ∪ L, z ∉ S := by rintro z (⟨x, rfl⟩ | ⟨y, rfl⟩) hz; exact hy ⟨_, hz, rfl⟩; exact hx ⟨_, hz, rfl⟩
  obtain ⟨z, hz, hboth⟩ := hHL U V hU hV (fun z hz => by_contra fun hn => avoid z hz (.inl hn))
    ⟨u, .inl ⟨u.1, rfl⟩, hu⟩ ⟨v, .inr ⟨v.2, rfl⟩, hv⟩
  exact avoid z hz (.inr hboth)

-- Credit: @MrSeizy
theorem OMA.solution : type_of% @Mathoverflow235893.mathoverflow_260589 := by
  classical
  let R := {t : (ℝ × ℝ) × Opens Plane × Opens Plane //
    t.1.1 < t.1.2 ∧ (t.2.1 : Set Plane).Nonempty ∧ (t.2.2 : Set Plane).Nonempty}
  have hp : #Plane = 𝔠 := by simp [Plane, mk_prod, mk_real]
  have hop : #(Opens Plane) ≤ 𝔠 := by
    obtain ⟨B, hc, _, hB⟩ := exists_countable_basis Plane
    have hi : Injective (fun u : Opens Plane => ({b : B | b.1 ⊆ u} : Set B)) := fun u v he =>
      SetLike.coe_injective (hB.eq_of_forall_subset_iff u.isOpen v.isOpen fun b hb => Set.ext_iff.mp he ⟨b, hb⟩)
    exact (mk_le_of_injective hi).trans <| (mk_set.trans_le
      (power_le_power_left (by norm_num) (le_aleph0_iff_set_countable.mpr hc))).trans_eq two_power_aleph0
  have hr : #R ≤ 𝔠 := (mk_subtype_le _).trans <| by
    have hoo : #(Opens Plane × Opens Plane) ≤ 𝔠 := by simpa [mk_prod] using mul_le_mul' hop hop
    simpa [mk_prod, mk_real] using mul_le_mul' hp.le hoo
  obtain ⟨a, hai, ham, hac⟩ := reserved (fun i : R => Ioo i.1.1.1 i.1.1.2) hr mk_real fun i => (mk_Ioo_real i.2.1).ge
  obtain ⟨b, hbi, hbm, hbc⟩ := reserved (fun i : R => (i.1.2.1 ∪ i.1.2.2 : Set Plane)ᶜ ∪ (i.1.2.1 ∩ i.1.2.2))
    hr hp fun i => obs_card i.1.2.1.isOpen i.1.2.2.isOpen i.2.2.1 i.2.2.2
  let g : ℝ ≃ Plane := (Equiv.Set.sumCompl (range a)).symm.trans
    ((Equiv.sumCongr ((Equiv.ofInjective a hai).symm.trans (Equiv.ofInjective b hbi))
      (Cardinal.eq.mp (hac.trans hbc.symm)).some).trans (Equiv.Set.sumCompl (range b)))
  have hg : IsConnectedMap g := fun s hs => ⟨hs.nonempty.image _, by
    rcases s.subsingleton_or_nontrivial with hsmall | hmany
    · exact (hsmall.image g).isPreconnected
    obtain ⟨x₀, hx₀, y₀, hy₀, hxy⟩ := hmany.exists_lt
    intro U V hU hV cover hu hv
    let i : R := ⟨((x₀, y₀), ⟨U, hU⟩, ⟨V, hV⟩), hxy, hu.mono inter_subset_right, hv.mono inter_subset_right⟩
    have hga : g (a i) = b i := by
      have hs' : (Equiv.Set.sumCompl (range a)).symm (a i) = .inl (Equiv.ofInjective a hai i) :=
        Equiv.Set.sumCompl_symm_apply_of_mem (mem_range_self i)
      simp only [g, Equiv.trans_apply, hs', Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.symm_apply_apply, Equiv.Set.sumCompl_apply_inl]; rfl
    have hmem : g (a i) ∈ g '' s := mem_image_of_mem g (hs.isPreconnected.ordConnected.out hx₀ hy₀ (Ioo_subset_Icc_self (ham i)))
    rcases hga ▸ hbm i with hout | hboth
    · exact (hout (cover hmem)).elim
    · exact ⟨_, hmem, hboth⟩⟩
  let h : (ℝ^2) ≃ₜ Plane := (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans Homeomorph.finTwoArrow
  let f := g.trans h.symm.toEquiv
  refine ⟨f, isConnectedMap_comp (f := (g : ℝ → Plane)) (g := (h.symm : Plane → ℝ^2)) hg
    (isConnectedMap_homeomorph h.symm), fun hf => ?_⟩
  have hrk : 1 < Module.rank ℝ (ℝ^2) := by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have hc := hf (isConnected_compl_singleton_of_one_lt_rank hrk (f 0))
  rw [Equiv.image_symm_eq_preimage] at hc
  exact (by simp : (0 : ℝ) ∉ f ⁻¹' {f 0}ᶜ) (hc.isPreconnected.ordConnected.out
    (by simp : (-1 : ℝ) ∈ f ⁻¹' {f 0}ᶜ) (by simp : (1 : ℝ) ∈ f ⁻¹' {f 0}ᶜ) ⟨by norm_num, by norm_num⟩)

end
