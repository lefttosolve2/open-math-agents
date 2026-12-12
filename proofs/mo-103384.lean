import OMAStatements.S_mo_103384
import Mathlib

/-!
Double counting of incidences between faces of a given size and facets (bipartite double
counting); bones have degree at least three via the two ridges of a facet through the bone.
The boundary of the simplex has facets `range (n + 2)` minus a point. For the stellar
subdivision, faces of size at most `n` are the old faces plus `insert v α` for `α ⊆ σ`, and the
average moves along the mediant of `f_{n-1} / f_{n-2}` and `C(n+1,2) / C(n+1,3)`.
-/
open OMA.S_mo_103384 in
theorem OMA.solution : type_of% @OMA.S_mo_103384.main := by
  have L_mem : ∀ (F : Finset (Finset ℕ)) (m : ℕ) (τ : Finset ℕ),
      τ ∈ facesOfCard F m ↔ ∃ σ ∈ F, τ ⊆ σ ∧ τ.card = m := by
    intro F m τ
    unfold facesOfCard
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard]
  have L_top : ∀ (n : ℕ) (F : Finset (Finset ℕ)), (∀ σ ∈ F, σ.card = n + 1) →
      facesOfCard F (n + 1) = F := by
    intro n F hcard
    ext τ
    rw [L_mem]
    constructor
    · rintro ⟨σ, hσ, hτσ, hc⟩
      have h := Finset.eq_of_subset_of_card_le hτσ (le_of_eq (by rw [hcard σ hσ, hc]))
      rw [h]
      exact hσ
    · intro hτ
      exact ⟨τ, hτ, Finset.Subset.refl τ, hcard τ hτ⟩
  have L_dc : ∀ (n : ℕ) (F : Finset (Finset ℕ)) (m : ℕ), (∀ σ ∈ F, σ.card = n + 1) →
      ∑ τ ∈ facesOfCard F m, faceDeg F τ = (n + 1).choose m * F.card := by
    intro n F m hcard
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := facesOfCard F m) (t := F) (fun τ σ : Finset ℕ => τ ⊆ σ)
    calc ∑ τ ∈ facesOfCard F m, faceDeg F τ
        = ∑ σ ∈ F, ((facesOfCard F m).bipartiteBelow (fun τ σ : Finset ℕ => τ ⊆ σ) σ).card := h
      _ = ∑ σ ∈ F, (n + 1).choose m := by
        refine Finset.sum_congr rfl fun σ hσ => ?_
        have e : (facesOfCard F m).bipartiteBelow (fun τ σ : Finset ℕ => τ ⊆ σ) σ =
            σ.powersetCard m := by
          ext τ
          rw [Finset.mem_bipartiteBelow, L_mem, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨_, _, _, hc⟩, hτσ⟩
            exact ⟨hτσ, hc⟩
          · rintro ⟨hτσ, hc⟩
            exact ⟨⟨σ, hσ, hτσ, hc⟩, hτσ⟩
        rw [e, Finset.card_powersetCard, hcard σ hσ]
      _ = (n + 1).choose m * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have P1 : ∀ (n : ℕ) (F : Finset (Finset ℕ)), 2 ≤ n → IsClosedPseudomanifold n F →
      2 * fVec F (n - 1) = (n + 1) * fVec F n ∧
      (∑ τ ∈ facesOfCard F (n - 1), faceDeg F τ) = (n + 1).choose 2 * fVec F n ∧
      0 < fVec F (n - 2) ∧
      avgBoneDeg n F = ((n * (n + 1) : ℚ) / 2) * ((fVec F n : ℚ) / (fVec F (n - 2) : ℚ)) ∧
      avgBoneDeg n F = (n : ℚ) * ((fVec F (n - 1) : ℚ) / (fVec F (n - 2) : ℚ)) := by
    intro n F hn hF
    obtain ⟨hne, hcard, hridge⟩ := hF
    have hfn : fVec F n = F.card := by
      unfold fVec
      rw [L_top n F hcard]
    have h1 : fVec F (n - 1) = (facesOfCard F n).card := by
      unfold fVec
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have h2 : fVec F (n - 2) = (facesOfCard F (n - 1)).card := by
      unfold fVec
      rw [show n - 2 + 1 = n - 1 by omega]
    have hi : 2 * fVec F (n - 1) = (n + 1) * fVec F n := by
      have hdc := L_dc n F n hcard
      rw [Nat.choose_succ_self_right] at hdc
      have hsum : ∑ τ ∈ facesOfCard F n, faceDeg F τ = ∑ τ ∈ facesOfCard F n, 2 :=
        Finset.sum_congr rfl fun ρ hρ => by
          obtain ⟨ζ, hζ, hρζ, hρc⟩ := (L_mem F n ρ).mp hρ
          exact hridge ρ hρc ⟨ζ, hζ, hρζ⟩
      rw [hsum, Finset.sum_const, smul_eq_mul] at hdc
      rw [h1, hfn]
      linarith
    have hii : (∑ τ ∈ facesOfCard F (n - 1), faceDeg F τ) = (n + 1).choose 2 * fVec F n := by
      rw [L_dc n F (n - 1) hcard, hfn, show n - 1 = n + 1 - 2 by omega,
        Nat.choose_symm (by omega : 2 ≤ n + 1)]
    have hiii : 0 < fVec F (n - 2) := by
      rw [h2]
      obtain ⟨σ, hσ⟩ := hne
      obtain ⟨τ, hτ⟩ := (Finset.powersetCard_nonempty (n := n - 1) (s := σ)).mpr
        (by rw [hcard σ hσ]; omega)
      rw [Finset.mem_powersetCard] at hτ
      exact Finset.card_pos.mpr ⟨τ, (L_mem F (n - 1) τ).mpr ⟨σ, hσ, hτ.1, hτ.2⟩⟩
    have hiv : avgBoneDeg n F =
        ((n * (n + 1) : ℚ) / 2) * ((fVec F n : ℚ) / (fVec F (n - 2) : ℚ)) := by
      unfold avgBoneDeg
      rw [← Nat.cast_sum, hii, Nat.cast_mul, Nat.cast_choose_two, Nat.cast_add, Nat.cast_one]
      ring
    refine ⟨hi, hii, hiii, hiv, ?_⟩
    rw [hiv]
    have hq : (2 : ℚ) * fVec F (n - 1) = ((n : ℚ) + 1) * fVec F n := by exact_mod_cast hi
    have h' : (fVec F (n - 1) : ℚ) = ((n : ℚ) + 1) * fVec F n / 2 := by linarith
    rw [h']
    ring
  have hmed : ∀ (k x y a b : ℚ), 0 < k → 0 < y → 0 < b →
      (k * (x / y) < k * (a / b) →
        k * (x / y) < k * ((x + a) / (y + b)) ∧ k * ((x + a) / (y + b)) < k * (a / b)) ∧
      (k * (a / b) < k * (x / y) →
        k * (a / b) < k * ((x + a) / (y + b)) ∧ k * ((x + a) / (y + b)) < k * (x / y)) ∧
      (k * (x / y) = k * (a / b) → k * ((x + a) / (y + b)) = k * (a / b)) := by
    intro k x y a b hk hy hb
    have hyb : 0 < y + b := by linarith
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h1 := lt_of_mul_lt_mul_left h hk.le
      rw [div_lt_div_iff₀ hy hb] at h1
      constructor
      · refine mul_lt_mul_of_pos_left ?_ hk
        rw [div_lt_div_iff₀ hy hyb]
        linarith
      · refine mul_lt_mul_of_pos_left ?_ hk
        rw [div_lt_div_iff₀ hyb hb]
        linarith
    · have h1 := lt_of_mul_lt_mul_left h hk.le
      rw [div_lt_div_iff₀ hb hy] at h1
      constructor
      · refine mul_lt_mul_of_pos_left ?_ hk
        rw [div_lt_div_iff₀ hb hyb]
        linarith
      · refine mul_lt_mul_of_pos_left ?_ hk
        rw [div_lt_div_iff₀ hyb hy]
        linarith
    · have h1 : x / y = a / b := mul_left_cancel₀ hk.ne' h
      rw [div_eq_div_iff hy.ne' hb.ne'] at h1
      congr 1
      rw [div_eq_div_iff hyb.ne' hb.ne']
      linarith
  have hfc : ∀ (s t : Finset ℕ) (q : ℕ → Prop) [DecidablePred q],
      (∀ w ∈ s, (q w ↔ w ∉ t)) → (s.filter q).card = (s \ t).card := by
    intro s t q _ h
    congr 1
    ext w
    rw [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun hw => ⟨hw.1, (h w hw.1).mp hw.2⟩, fun hw => ⟨hw.1, (h w hw.1).mpr hw.2⟩⟩
  refine ⟨P1, ?_, ?_, ?_⟩
  · intro n F hn hF
    have hdeg : ∀ τ ∈ facesOfCard F (n - 1), 3 ≤ faceDeg F τ := by
      intro τ hτ
      obtain ⟨σ1, hσ1, hτσ, hτc⟩ := (L_mem F (n - 1) τ).mp hτ
      have hc1 := hF.2.1 σ1 hσ1
      have hd : (σ1 \ τ).card = 2 := by
        rw [Finset.card_sdiff_of_subset hτσ, hc1, hτc]
        omega
      obtain ⟨a, b, hab, hsd⟩ := Finset.card_eq_two.mp hd
      have ha : a ∈ σ1 \ τ := by
        rw [hsd]
        exact Finset.mem_insert_self a {b}
      have hb : b ∈ σ1 \ τ := by
        rw [hsd]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      rw [Finset.mem_sdiff] at ha hb
      have hridge' : ∀ c ∈ σ1, ∃ σ' ∈ F, σ' ≠ σ1 ∧ σ1.erase c ⊆ σ' := by
        intro c hc
        have hcard2 := hF.2.2 (σ1.erase c) (by rw [Finset.card_erase_of_mem hc, hc1]; omega)
          ⟨σ1, hσ1, Finset.erase_subset c σ1⟩
        obtain ⟨σ', hσ', hne'⟩ := Finset.exists_mem_ne
          (by omega : 1 < (F.filter (fun σ => σ1.erase c ⊆ σ)).card) σ1
        rw [Finset.mem_filter] at hσ'
        exact ⟨σ', hσ'.1, hne', hσ'.2⟩
      obtain ⟨σ2, hσ2, h21, hsub2⟩ := hridge' b hb.1
      obtain ⟨σ3, hσ3, h31, hsub3⟩ := hridge' a ha.1
      have h23 : σ2 ≠ σ3 := by
        intro h
        apply h21
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          by_cases hxb : x = b
          · rw [h]
            apply hsub3
            rw [Finset.mem_erase]
            refine ⟨?_, hx⟩
            rw [hxb]
            exact fun h' => hab h'.symm
          · exact hsub2 (Finset.mem_erase.mpr ⟨hxb, hx⟩)
        · exact ((hF.2.1 σ2 hσ2).trans hc1.symm).le
      have hsub : ({σ1, σ2, σ3} : Finset (Finset ℕ)) ⊆ F.filter (fun σ => τ ⊆ σ) := by
        intro ζ hζ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hζ
        rw [Finset.mem_filter]
        rcases hζ with h | h | h
        · rw [h]
          exact ⟨hσ1, hτσ⟩
        · rw [h]
          exact ⟨hσ2, fun x hx => hsub2 (Finset.mem_erase.mpr ⟨fun h' => hb.2 (h' ▸ hx), hτσ hx⟩)⟩
        · rw [h]
          exact ⟨hσ3, fun x hx => hsub3 (Finset.mem_erase.mpr ⟨fun h' => ha.2 (h' ▸ hx), hτσ hx⟩)⟩
      have h3 : ({σ1, σ2, σ3} : Finset (Finset ℕ)).card = 3 :=
        Finset.card_eq_three.mpr ⟨σ1, σ2, σ3, h21.symm, h31.symm, h23, rfl⟩
      have := Finset.card_le_card hsub
      rw [h3] at this
      exact this
    refine ⟨hdeg, ?_⟩
    obtain ⟨-, -, hiii, -, -⟩ := P1 n F hn hF
    have hf2 : fVec F (n - 2) = (facesOfCard F (n - 1)).card := by
      unfold fVec
      rw [show n - 2 + 1 = n - 1 by omega]
    have hpos : (0 : ℚ) < (fVec F (n - 2) : ℚ) := by exact_mod_cast hiii
    unfold avgBoneDeg
    rw [le_div_iff₀ hpos, ← Nat.cast_sum, hf2]
    have hs := Finset.card_nsmul_le_sum _ _ _ hdeg
    rw [smul_eq_mul] at hs
    have hs' : 3 * (facesOfCard F (n - 1)).card ≤ ∑ τ ∈ facesOfCard F (n - 1), faceDeg F τ := by
      linarith
    exact_mod_cast hs'
  · intro n hn
    have hS : (Finset.range (n + 2)).card = n + 2 := Finset.card_range _
    have hF0mem : ∀ ζ, ζ ∈ simplexBoundaryFacets n ↔
        ∃ y ∈ Finset.range (n + 2), (Finset.range (n + 2)).erase y = ζ := by
      intro ζ
      unfold simplexBoundaryFacets
      rw [Finset.mem_powersetCard]
      constructor
      · rintro ⟨hζS, hζc⟩
        have h1 : (Finset.range (n + 2) \ ζ).card = 1 := by
          rw [Finset.card_sdiff_of_subset hζS, hS, hζc]
          omega
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
        have hyS : y ∈ Finset.range (n + 2) := by
          have : y ∈ Finset.range (n + 2) \ ζ := by
            rw [hy]
            exact Finset.mem_singleton_self y
          exact (Finset.mem_sdiff.mp this).1
        refine ⟨y, hyS, ?_⟩
        rw [← Finset.sdiff_singleton_eq_erase, ← hy, Finset.sdiff_sdiff_eq_self hζS]
      · rintro ⟨y, hy, rfl⟩
        refine ⟨Finset.erase_subset y _, ?_⟩
        rw [Finset.card_erase_of_mem hy, hS]
        omega
    have hfilter : ∀ τ ⊆ Finset.range (n + 2),
        (simplexBoundaryFacets n).filter (fun σ => τ ⊆ σ) =
          (Finset.range (n + 2) \ τ).image (fun y => (Finset.range (n + 2)).erase y) := by
      intro τ hτS
      ext ζ
      rw [Finset.mem_filter, hF0mem, Finset.mem_image]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hτ⟩
        exact ⟨y, Finset.mem_sdiff.mpr ⟨hy, fun h => (Finset.mem_erase.mp (hτ h)).1 rfl⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        rw [Finset.mem_sdiff] at hy
        exact ⟨⟨y, hy.1, rfl⟩,
          fun x hx => Finset.mem_erase.mpr ⟨fun h => hy.2 (h ▸ hx), hτS hx⟩⟩
    have hdegS : ∀ τ ⊆ Finset.range (n + 2),
        faceDeg (simplexBoundaryFacets n) τ = n + 2 - τ.card := by
      intro τ hτS
      unfold faceDeg
      rw [hfilter τ hτS, Finset.card_image_of_injOn, Finset.card_sdiff_of_subset hτS, hS]
      intro a ha b hb h
      exact Finset.erase_injOn _ (Finset.mem_sdiff.mp (Finset.mem_coe.mp ha)).1
        (Finset.mem_sdiff.mp (Finset.mem_coe.mp hb)).1 h
    have hfacesS : ∀ m, m ≤ n + 1 →
        facesOfCard (simplexBoundaryFacets n) m = (Finset.range (n + 2)).powersetCard m := by
      intro m hm
      ext τ
      rw [L_mem, Finset.mem_powersetCard]
      constructor
      · rintro ⟨ζ, hζ, hτζ, hc⟩
        unfold simplexBoundaryFacets at hζ
        exact ⟨hτζ.trans (Finset.mem_powersetCard.mp hζ).1, hc⟩
      · rintro ⟨hτS, hc⟩
        obtain ⟨ζ, h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq hτS
          (by omega : τ.card ≤ n + 1) (by rw [hS]; omega)
        exact ⟨ζ, Finset.mem_powersetCard.mpr ⟨h2, h3⟩, h1, hc⟩
    have hPM : IsClosedPseudomanifold n (simplexBoundaryFacets n) := by
      refine ⟨⟨(Finset.range (n + 2)).erase 0,
        (hF0mem _).mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩, ?_, ?_⟩
      · intro ζ hζ
        unfold simplexBoundaryFacets at hζ
        exact (Finset.mem_powersetCard.mp hζ).2
      · rintro ρ hρc ⟨ζ, hζ, hρζ⟩
        unfold simplexBoundaryFacets at hζ
        have hρS : ρ ⊆ Finset.range (n + 2) := hρζ.trans (Finset.mem_powersetCard.mp hζ).1
        show faceDeg _ ρ = 2
        rw [hdegS ρ hρS, hρc]
        omega
    have hbone : ∀ τ ∈ facesOfCard (simplexBoundaryFacets n) (n - 1),
        faceDeg (simplexBoundaryFacets n) τ = 3 := by
      intro τ hτ
      rw [hfacesS (n - 1) (by omega), Finset.mem_powersetCard] at hτ
      rw [hdegS τ hτ.1, hτ.2]
      omega
    have hf2 : fVec (simplexBoundaryFacets n) (n - 2) =
        (facesOfCard (simplexBoundaryFacets n) (n - 1)).card := by
      unfold fVec
      rw [show n - 2 + 1 = n - 1 by omega]
    obtain ⟨-, -, hiii, -, -⟩ := P1 n _ hn hPM
    refine ⟨hPM, ?_, ?_, ?_, hbone, ?_⟩
    · unfold fVec
      rw [hfacesS (n + 1) le_rfl, Finset.card_powersetCard, hS]
      exact Nat.choose_succ_self_right (n + 1)
    · unfold fVec
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n), hfacesS n (by omega), Finset.card_powersetCard, hS]
      have h := Nat.choose_symm (n := n + 2) (k := 2) (by omega)
      rwa [show n + 2 - 2 = n by omega] at h
    · rw [hf2, hfacesS (n - 1) (by omega), Finset.card_powersetCard, hS]
      have h := Nat.choose_symm (n := n + 2) (k := 3) (by omega)
      rwa [show n + 2 - 3 = n - 1 by omega] at h
    · have hsum : ∑ τ ∈ facesOfCard (simplexBoundaryFacets n) (n - 1),
          (faceDeg (simplexBoundaryFacets n) τ : ℚ) =
          ∑ τ ∈ facesOfCard (simplexBoundaryFacets n) (n - 1), (3 : ℚ) :=
        Finset.sum_congr rfl fun τ hτ => by rw [hbone τ hτ, Nat.cast_ofNat]
      unfold avgBoneDeg
      rw [hsum, Finset.sum_const, nsmul_eq_mul, ← hf2]
      have hne : (fVec (simplexBoundaryFacets n) (n - 2) : ℚ) ≠ 0 := by
        exact_mod_cast hiii.ne'
      exact mul_div_cancel_left₀ _ hne
  · intro n F σ v hn hF hσ hv
    dsimp only
    obtain ⟨hne, hcard, hridge⟩ := hF
    have hcσ := hcard σ hσ
    have hvσ : v ∉ σ := hv σ hσ
    have hvnot : ∀ w, v ∉ σ.erase w := fun w h => hvσ (Finset.mem_of_mem_erase h)
    have hNinj : Set.InjOn (fun w => insert v (σ.erase w)) ↑σ := by
      intro a ha b hb h
      have h' : insert v (σ.erase a) = insert v (σ.erase b) := h
      have h'' : (insert v (σ.erase a)).erase v = (insert v (σ.erase b)).erase v := by rw [h']
      rw [Finset.erase_insert (hvnot a), Finset.erase_insert (hvnot b)] at h''
      exact Finset.erase_injOn σ ha hb h''
    have hNcard : ∀ w ∈ σ, (insert v (σ.erase w)).card = n + 1 := by
      intro w hw
      rw [Finset.card_insert_of_notMem (hvnot w), Finset.card_erase_of_mem hw, hcσ]
      omega
    have hdisj : Disjoint (F.erase σ) (σ.image fun w => insert v (σ.erase w)) := by
      rw [Finset.disjoint_left]
      intro ζ hζ hζ'
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hζ'
      exact hv _ (Finset.mem_of_mem_erase hζ) (Finset.mem_insert_self v _)
    have hcardF' : ∀ ζ ∈ stellarSubdivFacets F σ v, ζ.card = n + 1 := by
      intro ζ hζ
      unfold stellarSubdivFacets at hζ
      rw [Finset.mem_union] at hζ
      rcases hζ with hζ | hζ
      · exact hcard ζ (Finset.mem_of_mem_erase hζ)
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hζ
        exact hNcard w hw
    have hF' : IsClosedPseudomanifold n (stellarSubdivFacets F σ v) := by
      refine ⟨?_, hcardF', ?_⟩
      · obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by omega : 0 < σ.card)
        exact ⟨insert v (σ.erase w0), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw0)⟩
      · rintro ρ hρc ⟨ζ, hζ, hρζ⟩
        unfold stellarSubdivFacets at hζ ⊢
        rw [Finset.filter_union, Finset.card_union_eq_card_add_card.mpr
          (Finset.disjoint_filter_filter hdisj), Finset.filter_erase, Finset.filter_image,
          Finset.card_image_of_injOn
            (hNinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
        rw [Finset.mem_union] at hζ
        by_cases hvρ : v ∈ ρ
        · have h0 : F.filter (fun σ => ρ ⊆ σ) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun x hx h => hv x hx (h hvρ)
          rw [h0, Finset.erase_empty, Finset.card_empty, zero_add]
          have hρσ : ρ.erase v ⊆ σ := by
            rcases hζ with hζ | hζ
            · exact absurd (hρζ hvρ) (hv ζ (Finset.mem_of_mem_erase hζ))
            · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hζ
              intro x hx
              rw [Finset.mem_erase] at hx
              have hx2 := hρζ hx.2
              rw [Finset.mem_insert] at hx2
              rcases hx2 with hx2 | hx2
              · exact absurd hx2 hx.1
              · exact Finset.mem_of_mem_erase hx2
          rw [hfc σ (ρ.erase v)]
          · rw [Finset.card_sdiff_of_subset hρσ, hcσ, Finset.card_erase_of_mem hvρ, hρc]
            omega
          · intro w hw
            constructor
            · intro h hwρ
              rw [Finset.mem_erase] at hwρ
              have h2 := h hwρ.2
              rw [Finset.mem_insert, Finset.mem_erase] at h2
              rcases h2 with h2 | h2
              · exact hwρ.1 h2
              · exact h2.1 rfl
            · intro hwρ x hx
              rw [Finset.mem_insert, Finset.mem_erase]
              by_cases hxv : x = v
              · exact Or.inl hxv
              · right
                refine ⟨fun hxw => hwρ ?_, hρσ (Finset.mem_erase.mpr ⟨hxv, hx⟩)⟩
                rw [← hxw]
                exact Finset.mem_erase.mpr ⟨hxv, hx⟩
        · by_cases hρσ : ρ ⊆ σ
          · rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hσ, hρσ⟩),
              hridge ρ hρc ⟨σ, hσ, hρσ⟩, hfc σ ρ]
            · rw [Finset.card_sdiff_of_subset hρσ, hcσ, hρc]
              omega
            · intro w _
              rw [Finset.subset_insert_iff_of_notMem hvρ]
              constructor
              · intro h hwρ
                exact (Finset.mem_erase.mp (h hwρ)).1 rfl
              · intro hwρ x hx
                exact Finset.mem_erase.mpr ⟨fun hxw => hwρ (hxw ▸ hx), hρσ hx⟩
          · have hζF : ζ ∈ F := by
              rcases hζ with hζ | hζ
              · exact Finset.mem_of_mem_erase hζ
              · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hζ
                rw [Finset.subset_insert_iff_of_notMem hvρ] at hρζ
                exact absurd (hρζ.trans (Finset.erase_subset w σ)) hρσ
            rw [Finset.erase_eq_of_notMem (fun h => hρσ (Finset.mem_filter.mp h).2),
              hridge ρ hρc ⟨ζ, hζF, hρζ⟩, hfc σ σ]
            · rw [Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr
                (Finset.Subset.refl σ)), add_zero]
            · intro w hw
              rw [Finset.subset_insert_iff_of_notMem hvρ]
              exact ⟨fun h => absurd (h.trans (Finset.erase_subset w σ)) hρσ,
                fun h => absurd hw h⟩
    have hinsInj : ∀ m, Set.InjOn (insert v : Finset ℕ → Finset ℕ) ↑(σ.powersetCard m) := by
      intro m a ha b hb h
      have ha' := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp ha)).1
      have hb' := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hb)).1
      have h'' : (insert v a).erase v = (insert v b).erase v := by rw [h]
      rwa [Finset.erase_insert (fun h => hvσ (ha' h)),
        Finset.erase_insert (fun h => hvσ (hb' h))] at h''
    have hFF : ∀ m, 1 ≤ m → m ≤ n → (facesOfCard (stellarSubdivFacets F σ v) m).card =
        (facesOfCard F m).card + (n + 1).choose (m - 1) := by
      intro m hm1 hmn
      have e : facesOfCard (stellarSubdivFacets F σ v) m =
          facesOfCard F m ∪ (σ.powersetCard (m - 1)).image (insert v : Finset ℕ → Finset ℕ) := by
        ext τ
        rw [Finset.mem_union, L_mem, L_mem, Finset.mem_image]
        constructor
        · rintro ⟨ζ, hζ, hτζ, hτc⟩
          unfold stellarSubdivFacets at hζ
          rw [Finset.mem_union] at hζ
          rcases hζ with hζ | hζ
          · exact Or.inl ⟨ζ, Finset.mem_of_mem_erase hζ, hτζ, hτc⟩
          · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hζ
            by_cases hvτ : v ∈ τ
            · right
              refine ⟨τ.erase v, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
                Finset.insert_erase hvτ⟩
              · intro x hx
                rw [Finset.mem_erase] at hx
                have hx2 := hτζ hx.2
                rw [Finset.mem_insert] at hx2
                rcases hx2 with hx2 | hx2
                · exact absurd hx2 hx.1
                · exact Finset.mem_of_mem_erase hx2
              · rw [Finset.card_erase_of_mem hvτ, hτc]
            · left
              refine ⟨σ, hσ, fun x hx => ?_, hτc⟩
              have hx2 := hτζ hx
              rw [Finset.mem_insert] at hx2
              rcases hx2 with hx2 | hx2
              · exact absurd (hx2 ▸ hx) hvτ
              · exact Finset.mem_of_mem_erase hx2
        · rintro (⟨ζ, hζ, hτζ, hτc⟩ | ⟨α, hα, rfl⟩)
          · by_cases hζσ : ζ = σ
            · obtain ⟨w, hw, hwτ⟩ := Finset.exists_mem_notMem_of_card_lt_card
                (s := τ) (t := σ) (by rw [hτc, hcσ]; omega)
              refine ⟨insert v (σ.erase w), ?_, ?_, hτc⟩
              · unfold stellarSubdivFacets
                exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
              · intro x hx
                rw [Finset.mem_insert, Finset.mem_erase]
                rw [hζσ] at hτζ
                exact Or.inr ⟨fun hxw => hwτ (hxw ▸ hx), hτζ hx⟩
            · refine ⟨ζ, ?_, hτζ, hτc⟩
              unfold stellarSubdivFacets
              exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hζσ, hζ⟩)
          · rw [Finset.mem_powersetCard] at hα
            obtain ⟨w, hw, hwα⟩ := Finset.exists_mem_notMem_of_card_lt_card
              (s := α) (t := σ) (by rw [hα.2, hcσ]; omega)
            refine ⟨insert v (σ.erase w), ?_, ?_, ?_⟩
            · unfold stellarSubdivFacets
              exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)
            · refine Finset.insert_subset_insert v fun x hx => ?_
              exact Finset.mem_erase.mpr ⟨fun hxw => hwα (hxw ▸ hx), hα.1 hx⟩
            · rw [Finset.card_insert_of_notMem (fun h => hvσ (hα.1 h)), hα.2]
              omega
      have hd : Disjoint (facesOfCard F m)
          ((σ.powersetCard (m - 1)).image (insert v : Finset ℕ → Finset ℕ)) := by
        rw [Finset.disjoint_left]
        intro τ hτ hτ'
        obtain ⟨ζ, hζ, hτζ, -⟩ := (L_mem F m τ).mp hτ
        obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp hτ'
        exact hv ζ hζ (hτζ (Finset.mem_insert_self v α))
      rw [e, Finset.card_union_eq_card_add_card.mpr hd, Finset.card_image_of_injOn (hinsInj _),
        Finset.card_powersetCard, hcσ]
    have hfn' : fVec (stellarSubdivFacets F σ v) n = fVec F n + n := by
      unfold fVec
      rw [L_top n _ hcardF', L_top n F hcard]
      unfold stellarSubdivFacets
      rw [Finset.card_union_eq_card_add_card.mpr hdisj, Finset.card_erase_of_mem hσ,
        Finset.card_image_of_injOn hNinj, hcσ]
      have : 0 < F.card := Finset.card_pos.mpr ⟨σ, hσ⟩
      omega
    have hf1' : fVec (stellarSubdivFacets F σ v) (n - 1) = fVec F (n - 1) + (n + 1).choose 2 := by
      unfold fVec
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n), hFF n (by omega) le_rfl,
        show n - 1 = n + 1 - 2 by omega, Nat.choose_symm (by omega : 2 ≤ n + 1)]
    have hf2' : fVec (stellarSubdivFacets F σ v) (n - 2) = fVec F (n - 2) + (n + 1).choose 3 := by
      unfold fVec
      rw [show n - 2 + 1 = n - 1 by omega, hFF (n - 1) (by omega) (by omega),
        show n - 1 - 1 = n + 1 - 3 by omega, Nat.choose_symm (by omega : 3 ≤ n + 1)]
    refine ⟨hF', hfn', hf1', hf2', ?_⟩
    obtain ⟨-, -, hpos, -, hμ⟩ := P1 n F hn ⟨hne, hcard, hridge⟩
    obtain ⟨-, -, -, -, hμ'⟩ := P1 n _ hn hF'
    rw [hf1', hf2', Nat.cast_add, Nat.cast_add] at hμ'
    have hA : (((n + 1).choose 2 : ℕ) : ℚ) = ((n : ℚ) + 1) * n / 2 := by
      rw [Nat.cast_choose_two, Nat.cast_add, Nat.cast_one]
      ring
    have hB3 : (((n + 1).choose 3 : ℕ) : ℚ) * 3 =
        ((n : ℚ) + 1) * ((n : ℚ) * ((n : ℚ) - 1) / 2) := by
      have h : (n + 1) * n.choose 2 = (n + 1).choose 3 * 3 := Nat.add_one_mul_choose_eq n 2
      have hq : ((n : ℚ) + 1) * ((n.choose 2 : ℕ) : ℚ) = (((n + 1).choose 3 : ℕ) : ℚ) * 3 := by
        exact_mod_cast h
      rw [Nat.cast_choose_two] at hq
      linarith
    have hBpos : (0 : ℚ) < (((n + 1).choose 3 : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : 3 ≤ n + 1)
    have hn1 : (((n - 1 : ℕ) : ℚ)) ≠ 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have : (2 : ℚ) ≤ n := by exact_mod_cast hn
      linarith
    have hc : (3 * n : ℚ) / ((n - 1 : ℕ) : ℚ) =
        (n : ℚ) * ((((n + 1).choose 2 : ℕ) : ℚ) / (((n + 1).choose 3 : ℕ) : ℚ)) := by
      rw [← mul_div_assoc, div_eq_div_iff hn1 hBpos.ne']
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      linear_combination (n : ℚ) * hB3 - (n : ℚ) * ((n : ℚ) - 1) * hA
    have hk : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
    have hy : (0 : ℚ) < (fVec F (n - 2) : ℚ) := by exact_mod_cast hpos
    have hM := hmed (n : ℚ) (fVec F (n - 1) : ℚ) (fVec F (n - 2) : ℚ)
      (((n + 1).choose 2 : ℕ) : ℚ) (((n + 1).choose 3 : ℕ) : ℚ) hk hy hBpos
    rw [hμ, hμ', hc]
    exact hM
