import FormalConjectures.Mathoverflow.«235893»

/-!
Gro-Tsen's MathOverflow 260589 theorem on connected bijections (Bool-swap involution proof).
-/

open Set Function Cardinal TopologicalSpace
open scoped Cardinal EuclideanGeometry

namespace OMA

private abbrev Plane := ℝ × ℝ

private theorem representatives {ι : Type} (S : ι → Set ℝ) (h : ∀ i, #ι ≤ #(S i)) :
    ∃ f : ι → ℝ, Injective f ∧ ∀ i, f i ∈ S i := by
  classical
  obtain ⟨ord, wf, ho⟩ := exists_ord_eq_type_lt ι
  have step (i : ι) (g : ∀ j : ι, j < i → ℝ) :
      ∃ x ∈ S i, x ∉ range fun j : Iio i => g j.1 j.2 := by
    by_contra! hn
    exact ((mk_Iio_lt i ho).trans_le (h i)).not_ge ((mk_le_mk_of_subset hn).trans mk_range_le)
  let f := wellFounded_lt.fix fun i g => (step i g).choose
  have spec (i : ι) : f i ∈ S i ∧ f i ∉ range fun j : Iio i => f j.1 := by
    have eqn : f i = (step i fun j _ => f j).choose := WellFounded.fix_eq _ _ _
    exact eqn ▸ (step i fun j _ => f j).choose_spec
  refine ⟨f, fun i j he => ?_, fun i => (spec i).1⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact ((spec j).2 ⟨⟨i, hij⟩, he⟩).elim
  · rfl
  · exact ((spec i).2 ⟨⟨j, hij⟩, he.symm⟩).elim

private theorem matching_inv {R : Type} (A B : R → Set ℝ) (hr : #R ≤ 𝔠)
    (hA : ∀ r, 𝔠 ≤ #(A r)) (hB : ∀ r, 𝔠 ≤ #(B r)) :
    ∃ e : ℝ ≃ ℝ, ∀ r, ∃ x ∈ A r, e x ∈ B r := by
  classical
  have hrb : #(R × Bool) ≤ 𝔠 := by
    rw [mk_prod, lift_id, lift_id]
    exact (mul_le_mul' hr (by rw [mk_fintype, Fintype.card_bool]; exact (nat_lt_continuum 2).le)).trans_eq
      continuum_mul_self
  obtain ⟨f, hf, hfm⟩ := representatives (fun p : R × Bool => cond p.2 (A p.1) (B p.1))
    fun p => hrb.trans (by cases p.2 <;> [exact hB p.1; exact hA p.1])
  let τ (x : ℝ) : ℝ := if h : ∃ p, f p = x then f (h.choose.1, !h.choose.2) else x
  have τf (p : R × Bool) : τ (f p) = f (p.1, !p.2) := by
    have hp : ∃ q, f q = f p := ⟨p, rfl⟩
    simp only [τ, dif_pos hp]
    exact congrArg (fun q : R × Bool => f (q.1, !q.2)) (hf hp.choose_spec)
  have hinv (x : ℝ) : τ (τ x) = x := by
    by_cases hx : ∃ p, f p = x
    · rcases hx with ⟨p, rfl⟩; rw [τf, τf, Bool.not_not]
    · have hx' : τ x = x := dif_neg hx; rw [hx', hx']
  exact ⟨⟨τ, τ, hinv, hinv⟩, fun r => ⟨f (r, true), hfm (r, true), by simpa [τf] using hfm (r, false)⟩⟩

private def obstruction (U V : Set Plane) := (U ∪ V)ᶜ ∪ (U ∩ V)

private theorem open_card {s : Set ℝ} (ho : IsOpen s) (hn : s.Nonempty) : 𝔠 ≤ #s := by
  obtain ⟨a, b, hab, hs⟩ := ho.exists_Ioo_subset hn
  exact (mk_Ioo_real hab).symm.le.trans (mk_le_mk_of_subset hs)

private theorem obstruction_card {U V : Set Plane} (hU : IsOpen U) (hV : IsOpen V)
    (hnU : U.Nonempty) (hnV : V.Nonempty) : 𝔠 ≤ #(obstruction U V) := by
  classical
  by_contra! small
  have outside {p : Plane → ℝ} {W : Set Plane} (hw : 𝔠 ≤ #(p '' W)) :
      ∃ w ∈ W, p w ∉ p '' obstruction U V := by
    by_contra! H
    have hsub : p '' W ⊆ p '' obstruction U V := image_subset_iff.mpr H
    exact small.not_ge (hw.trans ((mk_le_mk_of_subset hsub).trans mk_image_le))
  obtain ⟨u, hu, hy⟩ := outside (open_card (isOpenMap_snd U hU) (hnU.image _))
  obtain ⟨v, hv, hx⟩ := outside (open_card (isOpenMap_fst V hV) (hnV.image _))
  let H := range fun x : ℝ => (x, u.2)
  let L := range fun y : ℝ => (v.1, y)
  have hHL : IsPreconnected (H ∪ L) := IsPreconnected.union (v.1, u.2) ⟨v.1, rfl⟩ ⟨u.2, rfl⟩
    (isPreconnected_range (continuous_id.prodMk continuous_const))
    (isPreconnected_range (continuous_const.prodMk continuous_id))
  have avoid : ∀ z ∈ H ∪ L, z ∉ obstruction U V := by
    rintro z (⟨x, rfl⟩ | ⟨y, rfl⟩) hz
    exacts [hy ⟨_, hz, rfl⟩, hx ⟨_, hz, rfl⟩]
  have cover : H ∪ L ⊆ U ∪ V := fun z hz => by_contra fun hn => avoid z hz (Or.inl hn)
  obtain ⟨z, hz, hboth⟩ := hHL U V hU hV cover ⟨u, Or.inl ⟨u.1, rfl⟩, hu⟩ ⟨v, Or.inr ⟨v.2, rfl⟩, hv⟩
  exact avoid z hz (Or.inr hboth)

private theorem opens_card : #(Opens Plane) ≤ 𝔠 := by
  classical
  obtain ⟨B, hc, _, hB⟩ := exists_countable_basis Plane
  have hi : Injective (fun u : Opens Plane => ({b : B | b.val ⊆ u} : Set B)) := fun u v he =>
    SetLike.coe_injective (hB.eq_of_forall_subset_iff u.isOpen v.isOpen fun b hb =>
      Set.ext_iff.mp he ⟨b, hb⟩)
  calc #(Opens Plane) ≤ #(Set B) := mk_le_of_injective hi
    _ = 2 ^ #B := mk_set
    _ ≤ 2 ^ ℵ₀ := power_le_power_left (by norm_num) (le_aleph0_iff_set_countable.mpr hc)
    _ = 𝔠 := two_power_aleph0

end OMA

open OMA Mathoverflow235893

theorem OMA.solution : type_of% @Mathoverflow235893.mathoverflow_260589 := by
  classical
  let R := {t : (ℝ × ℝ) × Opens Plane × Opens Plane //
    t.1.1 < t.1.2 ∧ (t.2.1 : Set Plane).Nonempty ∧ (t.2.2 : Set Plane).Nonempty}
  have hp : #Plane = 𝔠 := by simp [Plane, mk_prod, mk_real]
  have hoo : #(Opens Plane × Opens Plane) ≤ 𝔠 := by
    simpa only [mk_prod, lift_id, continuum_mul_self] using mul_le_mul' opens_card opens_card
  have hr : #R ≤ 𝔠 := (mk_subtype_le _).trans <| by
    simpa only [mk_prod, lift_id, mk_real, continuum_mul_self] using mul_le_mul' hp.le hoo
  let e₀ : ℝ ≃ Plane := (Cardinal.eq.mp (mk_real.trans hp.symm)).some
  have hpre (s : Set Plane) : #(e₀ ⁻¹' s) = #s := by
    simp [e₀.image_preimage, mk_image_eq e₀.injective]
  obtain ⟨τ, hτ⟩ := matching_inv (fun i : R => Ioo i.1.1.1 i.1.1.2)
    (fun i : R => e₀ ⁻¹' obstruction i.1.2.1 i.1.2.2) hr
    (fun i => (mk_Ioo_real i.2.1).ge)
    (fun i => (hpre _).symm ▸ obstruction_card i.1.2.1.isOpen i.1.2.2.isOpen i.2.2.1 i.2.2.2)
  let g : ℝ ≃ Plane := τ.trans e₀
  have hgc : IsConnectedMap g := by
    intro s hs
    refine ⟨hs.nonempty.image _, ?_⟩
    rcases s.subsingleton_or_nontrivial with hsmall | hmany
    · exact (hsmall.image g).isPreconnected
    obtain ⟨a, ha, b, hb, hab⟩ := hmany.exists_lt
    intro U V hU hV cover hu hv
    obtain ⟨x, hx, hfx⟩ := hτ ⟨((a, b), ⟨U, hU⟩, ⟨V, hV⟩), hab,
      hu.mono inter_subset_right, hv.mono inter_subset_right⟩
    have hmem := mem_image_of_mem g (hs.isPreconnected.ordConnected.out ha hb (Ioo_subset_Icc_self hx))
    rcases hfx with hout | hboth
    · exact (hout (cover hmem)).elim
    · exact ⟨_, hmem, hboth⟩
  let h : (ℝ^2) ≃ₜ Plane :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans Homeomorph.finTwoArrow
  let f := g.trans h.symm.toEquiv
  refine ⟨f, isConnectedMap_comp (f := (g : ℝ → Plane)) hgc (isConnectedMap_homeomorph h.symm), fun hf => ?_⟩
  have hrank : 1 < Module.rank ℝ (ℝ^2) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have hc := hf (isConnected_compl_singleton_of_one_lt_rank hrank (f 0))
  rw [Equiv.image_symm_eq_preimage] at hc
  have hz := hc.isPreconnected.ordConnected.out (by simp : (-1 : ℝ) ∈ f ⁻¹' {f 0}ᶜ)
    (by simp : (1 : ℝ) ∈ f ⁻¹' {f 0}ᶜ) (show (0 : ℝ) ∈ Icc (-1) 1 by constructor <;> norm_num)
  simp at hz
