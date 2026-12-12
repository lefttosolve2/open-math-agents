import OMAStatements.S_mo_103384
import Mathlib
-- Credit: @pankajarm
open Finset OMA.S_mo_103384

namespace OMA.P103384

lemma mem_faces {F : Finset (Finset ℕ)} {m : ℕ} {τ : Finset ℕ} :
    τ ∈ facesOfCard F m ↔ ∃ σ ∈ F, τ ⊆ σ ∧ τ.card = m := by
  simp [facesOfCard, Finset.mem_powersetCard]

lemma double (F : Finset (Finset ℕ)) (m : ℕ) :
    ∑ τ ∈ facesOfCard F m, faceDeg F τ = ∑ σ ∈ F, (σ.card).choose m := by
  unfold faceDeg
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ hσ => ?_)
  rw [← Finset.card_filter, ← Finset.card_powersetCard]
  congr 1
  ext τ
  simp only [Finset.mem_filter, mem_faces, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨_, _, _, h⟩, h2⟩; exact ⟨h2, h⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨σ, hσ, h1, h2⟩, h1⟩

lemma double' (n : ℕ) (F : Finset (Finset ℕ)) (hc : ∀ σ ∈ F, σ.card = n + 1) (m : ℕ) :
    ∑ τ ∈ facesOfCard F m, faceDeg F τ = (n + 1).choose m * F.card := by
  rw [double, Finset.sum_congr rfl (fun σ hσ => by rw [hc σ hσ]), Finset.sum_const, smul_eq_mul,
    mul_comm]

lemma faces_top (n : ℕ) (F : Finset (Finset ℕ)) (hc : ∀ σ ∈ F, σ.card = n + 1) :
    facesOfCard F (n + 1) = F := by
  ext τ
  rw [mem_faces]
  constructor
  · rintro ⟨σ, hσ, hsub, hcard⟩
    have : τ = σ := Finset.eq_of_subset_of_card_le hsub (by rw [hc σ hσ, hcard])
    rw [this]; exact hσ
  · intro h; exact ⟨τ, h, subset_refl _, hc τ h⟩

lemma fVec_top (n : ℕ) (F : Finset (Finset ℕ)) (hc : ∀ σ ∈ F, σ.card = n + 1) :
    fVec F n = F.card := by
  unfold fVec; rw [faces_top n F hc]

lemma fVec_sub1 (F : Finset (Finset ℕ)) (n : ℕ) (hn : 1 ≤ n) :
    fVec F (n - 1) = (facesOfCard F n).card := by
  unfold fVec; rw [Nat.sub_add_cancel hn]

lemma fVec_sub2 (F : Finset (Finset ℕ)) (n : ℕ) (hn : 2 ≤ n) :
    fVec F (n - 2) = (facesOfCard F (n - 1)).card := by
  unfold fVec; congr 2; omega

lemma sum_eq (n : ℕ) (F : Finset (Finset ℕ)) (hn : 2 ≤ n) (hc : ∀ σ ∈ F, σ.card = n + 1) :
    ∑ τ ∈ facesOfCard F (n - 1), faceDeg F τ = (n + 1).choose 2 * fVec F n := by
  rw [double' n F hc, fVec_top n F hc, Nat.choose_symm_of_eq_add (by omega : n + 1 = (n - 1) + 2)]

lemma fpos (n : ℕ) (F : Finset (Finset ℕ)) (hn : 2 ≤ n) (hne : F.Nonempty)
    (hc : ∀ σ ∈ F, σ.card = n + 1) : 0 < fVec F (n - 2) := by
  rw [fVec_sub2 F n hn, Finset.card_pos]
  obtain ⟨σ, hσ⟩ := hne
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq (s := σ) (n := n - 1) (by rw [hc σ hσ]; omega)
  exact ⟨t, mem_faces.2 ⟨σ, hσ, ht, htc⟩⟩

lemma avg_eq (n : ℕ) (F : Finset (Finset ℕ)) (hn : 2 ≤ n) (hc : ∀ σ ∈ F, σ.card = n + 1) :
    avgBoneDeg n F = (((n + 1).choose 2 * fVec F n : ℕ) : ℚ) / (fVec F (n - 2) : ℚ) := by
  unfold avgBoneDeg
  rw [← Nat.cast_sum, sum_eq n F hn hc]

lemma part1 (n : ℕ) (F : Finset (Finset ℕ)) (hn : 2 ≤ n) (hF : IsClosedPseudomanifold n F) :
    2 * fVec F (n - 1) = (n + 1) * fVec F n ∧
      (∑ τ ∈ facesOfCard F (n - 1), faceDeg F τ) = (n + 1).choose 2 * fVec F n ∧
      0 < fVec F (n - 2) ∧
      avgBoneDeg n F = ((n * (n + 1) : ℚ) / 2) * ((fVec F n : ℚ) / (fVec F (n - 2) : ℚ)) ∧
      avgBoneDeg n F = (n : ℚ) * ((fVec F (n - 1) : ℚ) / (fVec F (n - 2) : ℚ)) := by
  have hc := hF.2.1
  have ha : 2 * fVec F (n - 1) = (n + 1) * fVec F n := by
    have h1 := double' n F hc n
    rw [Nat.choose_succ_self_right] at h1
    have h2 : ∑ ρ ∈ facesOfCard F n, faceDeg F ρ = ∑ ρ ∈ facesOfCard F n, 2 :=
      Finset.sum_congr rfl (fun ρ hρ => by
        obtain ⟨σ, hσ, hsub, hcard⟩ := mem_faces.1 hρ
        exact hF.2.2 ρ hcard ⟨σ, hσ, hsub⟩)
    rw [Finset.sum_const, smul_eq_mul] at h2
    rw [fVec_sub1 F n (by omega), fVec_top n F hc]
    linarith
  refine ⟨ha, sum_eq n F hn hc, fpos n F hn hF.1 hc, ?_, ?_⟩
  · rw [avg_eq n F hn hc]
    push_cast
    rw [Nat.cast_choose_two]
    push_cast
    ring
  · rw [avg_eq n F hn hc]
    have hq : (2 : ℚ) * (fVec F (n - 1) : ℚ) = ((n : ℚ) + 1) * (fVec F n : ℚ) := by
      exact_mod_cast ha
    have hf1 : (fVec F (n - 1) : ℚ) = ((n : ℚ) + 1) * (fVec F n : ℚ) / 2 := by linarith
    rw [hf1]
    push_cast
    rw [Nat.cast_choose_two]
    push_cast
    ring

lemma bone3 (n : ℕ) (F : Finset (Finset ℕ)) (hn : 2 ≤ n) (hF : IsClosedPseudomanifold n F)
    (τ : Finset ℕ) (hτ : τ ∈ facesOfCard F (n - 1)) : 3 ≤ faceDeg F τ := by
  obtain ⟨σ, hσ, hsub, hcard⟩ := mem_faces.1 hτ
  have hσc := hF.2.1 σ hσ
  have h2 : (σ \ τ).card = 2 := by rw [Finset.card_sdiff_of_subset hsub]; omega
  obtain ⟨a, b, hab, hab'⟩ := Finset.card_eq_two.1 h2
  have ha : a ∈ σ ∧ a ∉ τ := by
    have : a ∈ σ \ τ := by rw [hab']; simp
    simpa using this
  have hb : b ∈ σ ∧ b ∉ τ := by
    have : b ∈ σ \ τ := by rw [hab']; simp
    simpa using this
  have hr1 : (σ.erase b).card = n := by rw [Finset.card_erase_of_mem hb.1]; omega
  have hr2 : (σ.erase a).card = n := by rw [Finset.card_erase_of_mem ha.1]; omega
  have hdeg1 := hF.2.2 _ hr1 ⟨σ, hσ, Finset.erase_subset _ _⟩
  have hdeg2 := hF.2.2 _ hr2 ⟨σ, hσ, Finset.erase_subset _ _⟩
  obtain ⟨σ1, hσ1, hne1⟩ := Finset.exists_mem_ne (by omega :
    1 < (F.filter (fun s => σ.erase b ⊆ s)).card) σ
  obtain ⟨σ2, hσ2, hne2⟩ := Finset.exists_mem_ne (by omega :
    1 < (F.filter (fun s => σ.erase a ⊆ s)).card) σ
  rw [Finset.mem_filter] at hσ1 hσ2
  have h12 : σ1 ≠ σ2 := by
    intro heq
    have hsub1 : σ ⊆ σ1 := by
      intro x hx
      by_cases hxb : x = b
      · subst hxb
        have : x ∈ σ.erase a := Finset.mem_erase.2 ⟨fun h => hab h.symm, hx⟩
        rw [heq]; exact hσ2.2 this
      · exact hσ1.2 (Finset.mem_erase.2 ⟨hxb, hx⟩)
    have := Finset.eq_of_subset_of_card_le hsub1 (by rw [hF.2.1 σ1 hσ1.1, hσc])
    exact hne1 this.symm
  have hτ1 : τ ⊆ σ1 := fun x hx =>
    hσ1.2 (Finset.mem_erase.2 ⟨by rintro rfl; exact hb.2 hx, hsub hx⟩)
  have hτ2 : τ ⊆ σ2 := fun x hx =>
    hσ2.2 (Finset.mem_erase.2 ⟨by rintro rfl; exact ha.2 hx, hsub hx⟩)
  unfold faceDeg
  calc 3 = ({σ, σ1, σ2} : Finset (Finset ℕ)).card :=
        (Finset.card_eq_three.2 ⟨σ, σ1, σ2, hne1.symm, hne2.symm, h12, rfl⟩).symm
    _ ≤ _ := by
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_filter.2 ⟨hσ, hsub⟩
      · exact Finset.mem_filter.2 ⟨hσ1.1, hτ1⟩
      · exact Finset.mem_filter.2 ⟨hσ2.1, hτ2⟩

lemma part2 (n : ℕ) (F : Finset (Finset ℕ)) (hn : 2 ≤ n) (hF : IsClosedPseudomanifold n F) :
    (∀ τ ∈ facesOfCard F (n - 1), 3 ≤ faceDeg F τ) ∧ (3 : ℚ) ≤ avgBoneDeg n F := by
  refine ⟨bone3 n F hn hF, ?_⟩
  have hB := fpos n F hn hF.1 hF.2.1
  unfold avgBoneDeg
  rw [le_div_iff₀ (by exact_mod_cast hB), fVec_sub2 F n hn]
  calc (3 : ℚ) * ((facesOfCard F (n - 1)).card : ℚ) = ∑ τ ∈ facesOfCard F (n - 1), (3 : ℚ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum (fun τ hτ => by exact_mod_cast bone3 n F hn hF τ hτ)

/-! ## boundary of simplex -/

lemma deg_bdry (X : Finset ℕ) (k : ℕ) (τ : Finset ℕ) (hτ : τ ⊆ X) (hk : τ.card ≤ k) :
    ((X.powersetCard k).filter (fun σ => τ ⊆ σ)).card = (X.card - τ.card).choose (k - τ.card) := by
  have heq : (X.powersetCard k).filter (fun σ => τ ⊆ σ) =
      ((X \ τ).powersetCard (k - τ.card)).image (· ∪ τ) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
    constructor
    · rintro ⟨⟨hσX, hσc⟩, hτσ⟩
      refine ⟨σ \ τ, ⟨Finset.sdiff_subset_sdiff hσX le_rfl, ?_⟩, Finset.sdiff_union_of_subset hτσ⟩
      rw [Finset.card_sdiff_of_subset hτσ, hσc]
    · rintro ⟨u, ⟨hu, huc⟩, rfl⟩
      have hdis : Disjoint u τ := Finset.disjoint_of_subset_left hu Finset.sdiff_disjoint
      refine ⟨⟨Finset.union_subset (hu.trans Finset.sdiff_subset) hτ, ?_⟩,
        Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdis, huc]; omega
  rw [heq, Finset.card_image_of_injOn, Finset.card_powersetCard, Finset.card_sdiff_of_subset hτ]
  intro u1 hu1 u2 hu2 h
  simp only [Finset.mem_coe, Finset.mem_powersetCard] at hu1 hu2
  have d1 : Disjoint u1 τ := Finset.disjoint_of_subset_left hu1.1 Finset.sdiff_disjoint
  have d2 : Disjoint u2 τ := Finset.disjoint_of_subset_left hu2.1 Finset.sdiff_disjoint
  have := congrArg (· \ τ) h
  simp only at this
  rwa [Finset.union_sdiff_cancel_right d1, Finset.union_sdiff_cancel_right d2] at this

lemma faces_bdry (X : Finset ℕ) (k m : ℕ) (hm : m ≤ k) (hk : k ≤ X.card) :
    facesOfCard (X.powersetCard k) m = X.powersetCard m := by
  ext τ
  rw [mem_faces, Finset.mem_powersetCard]
  constructor
  · rintro ⟨σ, hσ, hsub, hc⟩
    rw [Finset.mem_powersetCard] at hσ
    exact ⟨hsub.trans hσ.1, hc⟩
  · rintro ⟨hτ, hc⟩
    obtain ⟨σ, h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq hτ (by omega : τ.card ≤ k) hk
    exact ⟨σ, Finset.mem_powersetCard.2 ⟨h2, h3⟩, h1, hc⟩

lemma part3 (n : ℕ) (hn : 2 ≤ n) :
    IsClosedPseudomanifold n (simplexBoundaryFacets n) ∧
      fVec (simplexBoundaryFacets n) n = n + 2 ∧
      fVec (simplexBoundaryFacets n) (n - 1) = (n + 2).choose 2 ∧
      fVec (simplexBoundaryFacets n) (n - 2) = (n + 2).choose 3 ∧
      (∀ τ ∈ facesOfCard (simplexBoundaryFacets n) (n - 1),
        faceDeg (simplexBoundaryFacets n) τ = 3) ∧
      avgBoneDeg n (simplexBoundaryFacets n) = 3 := by
  have hX : (Finset.range (n + 2)).card = n + 2 := Finset.card_range _
  have hfv : ∀ k, k ≤ n → fVec (simplexBoundaryFacets n) k = (n + 2).choose (k + 1) := by
    intro k hk
    unfold fVec simplexBoundaryFacets
    rw [faces_bdry _ _ _ (by omega) (by omega), Finset.card_powersetCard, hX]
  have hdeg : ∀ τ ∈ facesOfCard (simplexBoundaryFacets n) (n - 1),
      faceDeg (simplexBoundaryFacets n) τ = 3 := by
    intro τ hτ
    unfold simplexBoundaryFacets at hτ ⊢
    rw [faces_bdry _ _ _ (by omega) (by omega), Finset.mem_powersetCard] at hτ
    unfold faceDeg
    rw [deg_bdry _ _ _ hτ.1 (by omega), hX, hτ.2,
      show n + 2 - (n - 1) = 3 by omega, show n + 1 - (n - 1) = 2 by omega]
    rfl
  have hclosed : IsClosedPseudomanifold n (simplexBoundaryFacets n) := by
    refine ⟨?_, ?_, ?_⟩
    · unfold simplexBoundaryFacets
      rw [Finset.powersetCard_nonempty, hX]; omega
    · intro σ hσ
      unfold simplexBoundaryFacets at hσ
      exact (Finset.mem_powersetCard.1 hσ).2
    · rintro ρ hρ ⟨σ, hσ, hsub⟩
      unfold simplexBoundaryFacets at hσ ⊢
      rw [Finset.mem_powersetCard] at hσ
      rw [deg_bdry _ _ _ (hsub.trans hσ.1) (by omega), hX, hρ,
        show n + 2 - n = 2 by omega, show n + 1 - n = 1 by omega]
      rfl
  refine ⟨hclosed, ?_, ?_, ?_, hdeg, ?_⟩
  · rw [hfv n le_rfl, Nat.choose_succ_self_right]
  · rw [hfv (n - 1) (by omega), Nat.sub_add_cancel (by omega : 1 ≤ n),
      Nat.choose_symm_of_eq_add (by omega : n + 2 = n + 2)]
  · rw [hfv (n - 2) (by omega), Nat.choose_symm_of_eq_add (by omega : n + 2 = (n - 2 + 1) + 3)]
  · have hB := fpos n _ hn hclosed.1 hclosed.2.1
    unfold avgBoneDeg
    rw [Finset.sum_congr rfl (fun τ hτ => by rw [hdeg τ hτ]), Finset.sum_const, nsmul_eq_mul,
      ← fVec_sub2 _ n hn]
    field_simp
    push_cast; ring

end OMA.P103384

namespace OMA.P103384

/-- new facets of the stellar subdivision -/
def newF (σ : Finset ℕ) (v : ℕ) : Finset (Finset ℕ) := σ.image (fun w => insert v (σ.erase w))

lemma stellar_eq (F : Finset (Finset ℕ)) (σ : Finset ℕ) (v : ℕ) :
    stellarSubdivFacets F σ v = F.erase σ ∪ newF σ v := rfl

lemma mem_newF {σ : Finset ℕ} {v : ℕ} {s : Finset ℕ} :
    s ∈ newF σ v ↔ ∃ w ∈ σ, insert v (σ.erase w) = s := by
  simp [newF]

lemma inj_new (σ : Finset ℕ) (v : ℕ) (hvσ : v ∉ σ) :
    Set.InjOn (fun w => insert v (σ.erase w)) σ := by
  intro w1 h1 w2 h2 h
  simp only at h
  have hv1 : v ∉ σ.erase w1 := fun h => hvσ (Finset.mem_of_mem_erase h)
  have hv2 : v ∉ σ.erase w2 := fun h => hvσ (Finset.mem_of_mem_erase h)
  have h' := congrArg (fun s => s.erase v) h
  simp only [Finset.erase_insert hv1, Finset.erase_insert hv2] at h'
  by_contra hne
  have : w1 ∈ σ.erase w2 := Finset.mem_erase.2 ⟨hne, h1⟩
  rw [← h'] at this
  simp at this

lemma inj_insert (σ : Finset ℕ) (v : ℕ) (hvσ : v ∉ σ) (m : ℕ) :
    Set.InjOn (insert v) (σ.powersetCard m : Set (Finset ℕ)) := by
  intro u1 h1 u2 h2 h
  simp only [Finset.mem_coe, Finset.mem_powersetCard] at h1 h2
  have hv1 : v ∉ u1 := fun h => hvσ (h1.1 h)
  have hv2 : v ∉ u2 := fun h => hvσ (h2.1 h)
  have h' := congrArg (fun s => s.erase v) h
  simpa only [Finset.erase_insert hv1, Finset.erase_insert hv2] using h'

lemma disj_new (F : Finset (Finset ℕ)) (σ : Finset ℕ) (v : ℕ) (hv : ∀ τ ∈ F, v ∉ τ) :
    Disjoint (F.erase σ) (newF σ v) := by
  rw [Finset.disjoint_left]
  intro s hs hs'
  obtain ⟨w, _, rfl⟩ := mem_newF.1 hs'
  exact hv _ (Finset.mem_of_mem_erase hs) (Finset.mem_insert_self _ _)

lemma stellar_card (n : ℕ) (F : Finset (Finset ℕ)) (σ : Finset ℕ) (v : ℕ)
    (hF : IsClosedPseudomanifold n F) (hσ : σ ∈ F) (hv : ∀ τ ∈ F, v ∉ τ) :
    ∀ s ∈ stellarSubdivFacets F σ v, s.card = n + 1 := by
  have hvσ := hv σ hσ
  intro s hs
  rw [stellar_eq] at hs
  rcases Finset.mem_union.1 hs with h | h
  · exact hF.2.1 s (Finset.mem_of_mem_erase h)
  · obtain ⟨w, hw, rfl⟩ := mem_newF.1 h
    rw [Finset.card_insert_of_notMem (fun h => hvσ (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hw, hF.2.1 σ hσ]
    rfl

lemma stellar_closed (n : ℕ) (F : Finset (Finset ℕ)) (σ : Finset ℕ) (v : ℕ) (hn : 2 ≤ n)
    (hF : IsClosedPseudomanifold n F) (hσ : σ ∈ F) (hv : ∀ τ ∈ F, v ∉ τ) :
    IsClosedPseudomanifold n (stellarSubdivFacets F σ v) := by
  have hvσ := hv σ hσ
  have hσc := hF.2.1 σ hσ
  refine ⟨?_, stellar_card n F σ v hF hσ hv, ?_⟩
  · obtain ⟨w, hw⟩ : σ.Nonempty := Finset.card_pos.1 (by omega)
    exact ⟨insert v (σ.erase w), by
      rw [stellar_eq]; exact Finset.mem_union_right _ (mem_newF.2 ⟨w, hw, rfl⟩)⟩
  rintro ρ hρ ⟨s, hs, hsub⟩
  rw [stellar_eq, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (disj_new F σ v hv)),
    Finset.filter_erase]
  have hnewc : ((newF σ v).filter (fun s => ρ ⊆ s)).card =
      (σ.filter (fun w => ρ ⊆ insert v (σ.erase w))).card := by
    unfold newF
    rw [Finset.filter_image, Finset.card_image_of_injOn
      ((inj_new σ v hvσ).mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
  rw [hnewc]
  rw [stellar_eq] at hs
  by_cases hvρ : v ∈ ρ
  · have hold : F.filter (fun s => ρ ⊆ s) = ∅ :=
      Finset.filter_eq_empty_iff.2 (fun x hx h => hv x hx (h hvρ))
    have hρσ : ρ.erase v ⊆ σ := by
      rcases Finset.mem_union.1 hs with h | h
      · exact absurd (hsub hvρ) (hv s (Finset.mem_of_mem_erase h))
      · obtain ⟨w, _, rfl⟩ := mem_newF.1 h
        exact (Finset.subset_insert_iff.1 hsub).trans (Finset.erase_subset _ _)
    have hnew : σ.filter (fun w => ρ ⊆ insert v (σ.erase w)) = σ \ ρ.erase v := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.subset_insert_iff,
        Finset.subset_erase]
      tauto
    rw [hold, hnew, Finset.card_sdiff_of_subset hρσ, Finset.card_erase_of_mem hvρ, hρ, hσc]
    simp
    omega
  · have hnew : σ.filter (fun w => ρ ⊆ insert v (σ.erase w)) =
        σ.filter (fun w => ρ ⊆ σ.erase w) := by
      ext w
      simp only [Finset.mem_filter, Finset.subset_insert_iff, Finset.erase_eq_of_notMem hvρ]
    rw [hnew]
    by_cases hρσ : ρ ⊆ σ
    · have h2 := hF.2.2 ρ hρ ⟨σ, hσ, hρσ⟩
      have hnew2 : σ.filter (fun w => ρ ⊆ σ.erase w) = σ \ ρ := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.subset_erase]
        tauto
      rw [hnew2, Finset.card_sdiff_of_subset hρσ, hρ, hσc,
        Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hσ, hρσ⟩), h2]
      omega
    · have hnew2 : σ.filter (fun w => ρ ⊆ σ.erase w) = ∅ :=
        Finset.filter_eq_empty_iff.2 (fun w _ h => hρσ (h.trans (Finset.erase_subset _ _)))
      have hsF : s ∈ F := by
        rcases Finset.mem_union.1 hs with h | h
        · exact Finset.mem_of_mem_erase h
        · obtain ⟨w, _, rfl⟩ := mem_newF.1 h
          refine absurd ?_ hρσ
          have := Finset.subset_insert_iff.1 hsub
          rw [Finset.erase_eq_of_notMem hvρ] at this
          exact this.trans (Finset.erase_subset _ _)
      have h2 := hF.2.2 ρ hρ ⟨s, hsF, hsub⟩
      rw [hnew2, Finset.erase_eq_of_notMem (fun h => hρσ (Finset.mem_filter.1 h).2), h2]
      rfl

lemma faces_stellar (n : ℕ) (F : Finset (Finset ℕ)) (σ : Finset ℕ) (v : ℕ)
    (hF : IsClosedPseudomanifold n F) (hσ : σ ∈ F) (hv : ∀ τ ∈ F, v ∉ τ)
    (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ n) :
    facesOfCard (stellarSubdivFacets F σ v) m =
      facesOfCard F m ∪ (σ.powersetCard (m - 1)).image (insert v) := by
  have hvσ := hv σ hσ
  have hσc := hF.2.1 σ hσ
  ext τ
  rw [Finset.mem_union, mem_faces, mem_faces, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, hsub, hc⟩
    rw [stellar_eq] at hs
    rcases Finset.mem_union.1 hs with h | h
    · left; exact ⟨s, Finset.mem_of_mem_erase h, hsub, hc⟩
    · obtain ⟨w, hw, rfl⟩ := mem_newF.1 h
      by_cases hvτ : v ∈ τ
      · right
        refine ⟨τ.erase v, Finset.mem_powersetCard.2 ⟨?_, ?_⟩, Finset.insert_erase hvτ⟩
        · exact (Finset.subset_insert_iff.1 hsub).trans (Finset.erase_subset _ _)
        · rw [Finset.card_erase_of_mem hvτ, hc]
      · left
        refine ⟨σ, hσ, ?_, hc⟩
        have := Finset.subset_insert_iff.1 hsub
        rw [Finset.erase_eq_of_notMem hvτ] at this
        exact this.trans (Finset.erase_subset _ _)
  · rintro (⟨s, hs, hsub, hc⟩ | ⟨u, hu, rfl⟩)
    · by_cases hsσ : s = σ
      · subst hsσ
        obtain ⟨w, hw⟩ : (s \ τ).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub]; omega
        rw [Finset.mem_sdiff] at hw
        refine ⟨insert v (s.erase w), ?_, ?_, hc⟩
        · rw [stellar_eq]; exact Finset.mem_union_right _ (mem_newF.2 ⟨w, hw.1, rfl⟩)
        · exact (Finset.subset_erase.2 ⟨hsub, hw.2⟩).trans (Finset.subset_insert _ _)
      · refine ⟨s, ?_, hsub, hc⟩
        rw [stellar_eq]; exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hsσ, hs⟩)
    · rw [Finset.mem_powersetCard] at hu
      obtain ⟨w, hw⟩ : (σ \ u).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hu.1]; omega
      rw [Finset.mem_sdiff] at hw
      refine ⟨insert v (σ.erase w), ?_, Finset.insert_subset_insert v
        (Finset.subset_erase.2 ⟨hu.1, hw.2⟩), ?_⟩
      · rw [stellar_eq]; exact Finset.mem_union_right _ (mem_newF.2 ⟨w, hw.1, rfl⟩)
      · rw [Finset.card_insert_of_notMem (fun h => hvσ (hu.1 h)), hu.2]; omega

lemma fVec_stellar (n : ℕ) (F : Finset (Finset ℕ)) (σ : Finset ℕ) (v : ℕ)
    (hF : IsClosedPseudomanifold n F) (hσ : σ ∈ F) (hv : ∀ τ ∈ F, v ∉ τ)
    (k : ℕ) (hk : k + 1 ≤ n) :
    fVec (stellarSubdivFacets F σ v) k = fVec F k + (n + 1).choose k := by
  have hvσ := hv σ hσ
  have hσc := hF.2.1 σ hσ
  unfold fVec
  rw [faces_stellar n F σ v hF hσ hv (k + 1) (by omega) hk, Finset.card_union_of_disjoint,
    Finset.card_image_of_injOn (inj_insert σ v hvσ _), Finset.card_powersetCard, hσc]
  · rfl
  · rw [Finset.disjoint_left]
    intro τ hτ hτ'
    obtain ⟨s, hs, hsub, _⟩ := mem_faces.1 hτ
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hτ'
    exact hv s hs (hsub (Finset.mem_insert_self _ _))

lemma fVec_stellar_top (n : ℕ) (F : Finset (Finset ℕ)) (σ : Finset ℕ) (v : ℕ)
    (hF : IsClosedPseudomanifold n F) (hσ : σ ∈ F) (hv : ∀ τ ∈ F, v ∉ τ) :
    fVec (stellarSubdivFacets F σ v) n = fVec F n + n := by
  have hvσ := hv σ hσ
  have hσc := hF.2.1 σ hσ
  rw [fVec_top n _ (stellar_card n F σ v hF hσ hv), fVec_top n F hF.2.1, stellar_eq,
    Finset.card_union_of_disjoint (disj_new F σ v hv), Finset.card_erase_of_mem hσ]
  unfold newF
  rw [Finset.card_image_of_injOn (inj_new σ v hvσ), hσc]
  have : 0 < F.card := Finset.card_pos.2 ⟨σ, hσ⟩
  omega

lemma mediant (x y B Q : ℚ) (hB : 0 < B) (hQ : 0 < Q) :
    (x / B < y / Q → x / B < (x + y) / (B + Q) ∧ (x + y) / (B + Q) < y / Q) ∧
    (y / Q < x / B → y / Q < (x + y) / (B + Q) ∧ (x + y) / (B + Q) < x / B) ∧
    (x / B = y / Q → (x + y) / (B + Q) = y / Q) := by
  have hBQ : 0 < B + Q := by linarith
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [div_lt_div_iff₀ hB hQ] at h
    constructor
    · rw [div_lt_div_iff₀ hB hBQ]; nlinarith
    · rw [div_lt_div_iff₀ hBQ hQ]; nlinarith
  · rw [div_lt_div_iff₀ hQ hB] at h
    constructor
    · rw [div_lt_div_iff₀ hQ hBQ]; nlinarith
    · rw [div_lt_div_iff₀ hBQ hB]; nlinarith
  · rw [div_eq_div_iff hB.ne' hQ.ne'] at h
    rw [div_eq_div_iff hBQ.ne' hQ.ne']
    linarith

lemma part4 (n : ℕ) (F : Finset (Finset ℕ)) (σ : Finset ℕ) (v : ℕ)
    (hn : 2 ≤ n) (hF : IsClosedPseudomanifold n F) (hσ : σ ∈ F) (hv : ∀ τ ∈ F, v ∉ τ) :
    IsClosedPseudomanifold n (stellarSubdivFacets F σ v) ∧
      fVec (stellarSubdivFacets F σ v) n = fVec F n + n ∧
      fVec (stellarSubdivFacets F σ v) (n - 1) = fVec F (n - 1) + (n + 1).choose 2 ∧
      fVec (stellarSubdivFacets F σ v) (n - 2) = fVec F (n - 2) + (n + 1).choose 3 ∧
      (avgBoneDeg n F < (3 * n : ℚ) / ((n - 1 : ℕ) : ℚ) →
        avgBoneDeg n F < avgBoneDeg n (stellarSubdivFacets F σ v) ∧
        avgBoneDeg n (stellarSubdivFacets F σ v) < (3 * n : ℚ) / ((n - 1 : ℕ) : ℚ)) ∧
      ((3 * n : ℚ) / ((n - 1 : ℕ) : ℚ) < avgBoneDeg n F →
        (3 * n : ℚ) / ((n - 1 : ℕ) : ℚ) < avgBoneDeg n (stellarSubdivFacets F σ v) ∧
        avgBoneDeg n (stellarSubdivFacets F σ v) < avgBoneDeg n F) ∧
      (avgBoneDeg n F = (3 * n : ℚ) / ((n - 1 : ℕ) : ℚ) →
        avgBoneDeg n (stellarSubdivFacets F σ v) = (3 * n : ℚ) / ((n - 1 : ℕ) : ℚ)) := by
  have hcl := stellar_closed n F σ v hn hF hσ hv
  have htop := fVec_stellar_top n F σ v hF hσ hv
  have h1 : fVec (stellarSubdivFacets F σ v) (n - 1) = fVec F (n - 1) + (n + 1).choose 2 := by
    rw [fVec_stellar n F σ v hF hσ hv (n - 1) (by omega),
      Nat.choose_symm_of_eq_add (by omega : n + 1 = (n - 1) + 2)]
  have h2 : fVec (stellarSubdivFacets F σ v) (n - 2) = fVec F (n - 2) + (n + 1).choose 3 := by
    rw [fVec_stellar n F σ v hF hσ hv (n - 2) (by omega),
      Nat.choose_symm_of_eq_add (by omega : n + 1 = (n - 2) + 3)]
  have e1 := avg_eq n F hn hF.2.1
  have e2 := avg_eq n _ hn hcl.2.1
  rw [htop, h2] at e2
  have hB : (0 : ℚ) < (fVec F (n - 2) : ℚ) := by exact_mod_cast fpos n F hn hF.1 hF.2.1
  have hQn : 0 < (n + 1).choose 3 := Nat.choose_pos (by omega)
  have hQ : (0 : ℚ) < ((n + 1).choose 3 : ℚ) := by exact_mod_cast hQn
  have h3 : (n + 1).choose (2 + 1) * (2 + 1) = (n + 1).choose 2 * (n + 1 - 2) :=
    Nat.choose_succ_right_eq (n + 1) 2
  have h3q : ((n + 1).choose 3 : ℚ) * 3 = ((n + 1).choose 2 : ℚ) * ((n - 1 : ℕ) : ℚ) := by
    rw [show n - 1 = n + 1 - 2 by omega]; exact_mod_cast h3
  have hn1 : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := by
    have : 0 < n - 1 := by omega
    exact_mod_cast this
  have hc : (3 * n : ℚ) / ((n - 1 : ℕ) : ℚ) =
      (((n + 1).choose 2 : ℚ) * n) / ((n + 1).choose 3 : ℚ) := by
    rw [div_eq_div_iff hn1.ne' hQ.ne']
    linear_combination (n : ℚ) * h3q
  have e1' : avgBoneDeg n F = (((n + 1).choose 2 : ℚ) * (fVec F n : ℚ)) /
      (fVec F (n - 2) : ℚ) := by rw [e1]; push_cast; ring
  have e2' : avgBoneDeg n (stellarSubdivFacets F σ v) =
      (((n + 1).choose 2 : ℚ) * (fVec F n : ℚ) + ((n + 1).choose 2 : ℚ) * n) /
      ((fVec F (n - 2) : ℚ) + ((n + 1).choose 3 : ℚ)) := by rw [e2]; push_cast; ring
  have hm := mediant (((n + 1).choose 2 : ℚ) * (fVec F n : ℚ)) (((n + 1).choose 2 : ℚ) * n)
    _ _ hB hQ
  rw [← e1', ← e2', ← hc] at hm
  exact ⟨hcl, htop, h1, h2, hm.1, hm.2.1, hm.2.2⟩

theorem full : type_of% @OMA.S_mo_103384.main := by
  refine ⟨fun n F hn hF => part1 n F hn hF, fun n F hn hF => part2 n F hn hF,
    fun n hn => part3 n hn, fun n F σ v hn hF hσ hv => ?_⟩
  exact part4 n F σ v hn hF hσ hv

end OMA.P103384

theorem OMA.solution : type_of% @OMA.S_mo_103384.main := OMA.P103384.full
