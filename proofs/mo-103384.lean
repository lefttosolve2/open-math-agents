import OMAStatements.S_mo_103384
import Mathlib

-- Problem: mo-103384
-- Upstream: https://mathoverflow.net/questions/103384
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_103384
open Finset OMA.S_mo_103384
variable {n m : ℕ} {F : Finset (Finset ℕ)} {s t A : Finset ℕ} {v : ℕ}

lemma face : t ∈ facesOfCard F m ↔ t.card = m ∧ ∃ a ∈ F, t ⊆ a := by
  simp only [facesOfCard, mem_biUnion, mem_powersetCard]
  grind

lemma incidence (h : IsClosedPseudomanifold n F) (m : ℕ) :
    (∑ t ∈ facesOfCard F m, faceDeg F t) = (n+1).choose m * F.card := by
  simp only [faceDeg, card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _a ∈ F, (n+1).choose m := by
      apply sum_congr rfl
      intro a ha
      rw [← card_filter]
      have e : (facesOfCard F m).filter (fun t => t ⊆ a) = a.powersetCard m := by
        ext t
        rw [mem_filter, face, mem_powersetCard]
        exact ⟨fun x => ⟨x.2, x.1.1⟩, fun x => ⟨⟨x.2, a, ha, x.1⟩, x.1⟩⟩
      rw [e, card_powersetCard, h.2.1 a ha]
    _ = _ := by simp [mul_comm]

lemma topCount (h : IsClosedPseudomanifold n F) : fVec F n = F.card := by
  have e : facesOfCard F (n+1) = F := by
    ext t
    rw [face]
    constructor
    · rintro ⟨ht,a,ha,hs⟩
      rwa [eq_of_subset_of_card_le hs (by rw [ht, h.2.1 a ha])]
    · exact fun ht => ⟨h.2.1 t ht,t,ht,Subset.rfl⟩
  rw [fVec,e]

lemma ridge (hn : 2 ≤ n) (h : IsClosedPseudomanifold n F) :
    2 * fVec F (n-1) = (n+1) * fVec F n := by
  have e := incidence h n
  rw [sum_congr (f := faceDeg F) (s₂ := facesOfCard F n) (g := fun _ => 2) rfl
    (fun t ht => h.2.2 t (face.mp ht).1 (face.mp ht).2),
    sum_const, smul_eq_mul, mul_comm, ← Nat.choose_symm (show n ≤ n+1 by omega),
    show n+1-n = 1 by omega, Nat.choose_one_right] at e
  rw [topCount h, fVec, show n-1+1 = n by omega]
  exact e

lemma boneSum (hn : 2 ≤ n) (h : IsClosedPseudomanifold n F) :
    (∑ t ∈ facesOfCard F (n-1), faceDeg F t) = (n+1).choose 2 * fVec F n := by
  rw [incidence h, topCount h, ← Nat.choose_symm (show 2 ≤ n+1 by omega),
    show n+1-2 = n-1 by omega]

lemma bonePos (hn : 2 ≤ n) (h : IsClosedPseudomanifold n F) :
    0 < fVec F (n-2) := by
  obtain ⟨a,ha⟩ := h.1
  obtain ⟨t,_,ht,he⟩ := exists_subsuperset_card_eq (empty_subset a) (by simp) (show n-2+1 ≤ a.card by
    rw [h.2.1 a ha]; omega)
  exact card_pos.mpr ⟨t,face.mpr ⟨he,a,ha,ht⟩⟩

lemma mean (hn : 2 ≤ n) (h : IsClosedPseudomanifold n F) :
    avgBoneDeg n F = ((↑((n+1).choose 2) : ℚ) * fVec F n) / fVec F (n-2) := by
  rw [avgBoneDeg, ← Nat.cast_sum, boneSum hn h, Nat.cast_mul]

lemma twoChoose (n : ℕ) : (↑((n+1).choose 2) : ℚ) = n * (n+1 : ℚ) / 2 := by
  have e := Nat.choose_succ_right_eq (n+1) 1
  rw [Nat.choose_one_right, Nat.add_sub_cancel] at e
  apply (eq_div_iff (by norm_num : (2 : ℚ) ≠ 0)).2
  rw [mul_comm (n : ℚ)]
  exact_mod_cast e


lemma lower (hn : 2 ≤ n) (h : IsClosedPseudomanifold n F)
    (ht : t ∈ facesOfCard F (n-1)) : 3 ≤ faceDeg F t := by
  obtain ⟨hc,s,hs,hts⟩ := face.mp ht
  have cs := h.2.1 s hs
  obtain ⟨x,hx,hxt⟩ := exists_mem_notMem_of_card_lt_card
    (show t.card < s.card by omega)
  have he := erase_subset x s
  have cr := card_erase_add_one hx
  have d := h.2.2 (s.erase x) (by omega) ⟨s,hs,he⟩
  have p := card_erase_add_one (mem_filter.mpr ⟨hs,he⟩ :
    s ∈ F.filter (fun a => s.erase x ⊆ a))
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((F.filter
    (fun a => s.erase x ⊆ a)).erase s).card by omega)
  obtain ⟨hne,hb'⟩ := mem_erase.mp hb
  obtain ⟨hbf,hrb⟩ := mem_filter.mp hb'
  have hxb : x ∉ b := by
    intro hx'
    have hsb := insert_subset_iff.mpr ⟨hx',hrb⟩
    rw [insert_erase hx] at hsb
    exact hne (eq_of_subset_of_card_le hsb (by rw [h.2.1 b hbf,cs])).symm
  let r := insert x t
  have hrs : r ⊆ s := insert_subset_iff.mpr ⟨hx,hts⟩
  have dr := h.2.2 r (by unfold r; rw [card_insert_of_notMem hxt]; omega) ⟨s,hs,hrs⟩
  have lt : F.filter (fun a => r ⊆ a) ⊂ F.filter (fun a => t ⊆ a) := by
    constructor
    · intro a ha
      obtain ⟨hf,hr⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hf,(subset_insert x t).trans hr⟩
    · intro sub
      have htb := (subset_erase.mpr ⟨hts,hxt⟩).trans hrb
      exact hxb ((mem_filter.mp (sub (mem_filter.mpr ⟨hbf,htb⟩))).2 (mem_insert_self x t))
  have := card_lt_card lt
  unfold faceDeg
  omega

def patch (s A : Finset ℕ) := s.image (fun x => A.erase x)

lemma patchDeg (hs : s ⊆ A) (ht : t ⊆ A) :
    faceDeg (patch s A) t = (s \ t).card := by
  unfold faceDeg patch
  rw [filter_image, card_image_of_injOn]
  · congr 1
    ext x
    simp [subset_erase,ht]
  · intro x hx y _ e
    exact (erase_inj A (hs (mem_filter.mp hx).1)).mp e

lemma patchFace (hm : m < s.card) :
    t ∈ facesOfCard (patch s A) m ↔ t.card = m ∧ t ⊆ A := by
  rw [face]
  refine and_congr_right fun hc => ⟨?_,?_⟩
  · rintro ⟨a,ha,hta⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact hta.trans (erase_subset _ _)
  · intro ht
    obtain ⟨x,hx,hxt⟩ := exists_mem_notMem_of_card_lt_card
      (show t.card < s.card by omega)
    exact ⟨_,mem_image_of_mem (fun x => A.erase x) hx,subset_erase.mpr ⟨ht,hxt⟩⟩


lemma boundaryEq (n : ℕ) :
    simplexBoundaryFacets n = patch (range (n+2)) (range (n+2)) := by
  ext t
  rw [simplexBoundaryFacets, mem_powersetCard]
  constructor
  · rintro ⟨ht,hc⟩
    obtain ⟨x,hx,hxt⟩ := exists_mem_notMem_of_card_lt_card
      (show t.card < (range (n+2)).card by rw [hc,card_range]; omega)
    refine mem_image.mpr ⟨x,hx,(eq_of_subset_of_card_le
      (subset_erase.mpr ⟨ht,hxt⟩) ?_).symm⟩
    rw [card_erase_of_mem hx,card_range,hc]
    omega
  · intro ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact ⟨erase_subset _ _, by rw [card_erase_of_mem hx,card_range]; omega⟩

lemma boundaryCount (hm : m < n+2) :
    (facesOfCard (simplexBoundaryFacets n) m).card = (n+2).choose (n+2-m) := by
  have e : facesOfCard (simplexBoundaryFacets n) m = (range (n+2)).powersetCard m := by
    ext t
    rw [boundaryEq, patchFace (by rw [card_range]; omega), mem_powersetCard, and_comm]
  rw [e, card_powersetCard, card_range, Nat.choose_symm hm.le]

lemma boundaryClosed (n : ℕ) : IsClosedPseudomanifold n (simplexBoundaryFacets n) := by
  refine ⟨?_,fun a ha => (mem_powersetCard.mp ha).2,?_⟩
  · rw [boundaryEq]
    exact (nonempty_range_iff.mpr (by omega : n+2 ≠ 0)).image _
  · intro t hc ht
    rw [boundaryEq] at ht
    have hs := ((patchFace (A := range (n+2)) (s := range (n+2))
      (m := n) (by rw [card_range]; omega)).mp (face.mpr ⟨hc,ht⟩)).2
    change faceDeg _ t = 2
    rw [boundaryEq, patchDeg Subset.rfl hs, card_sdiff_of_subset hs,card_range,hc]
    omega

lemma uniform (ht : t ∈ facesOfCard (simplexBoundaryFacets n) (n-1)) (hn : 2 ≤ n) :
    faceDeg (simplexBoundaryFacets n) t = 3 := by
  rw [boundaryEq] at ht ⊢
  obtain ⟨hc,hs⟩ := (patchFace (by rw [card_range]; omega)).mp ht
  rw [patchDeg Subset.rfl hs, card_sdiff_of_subset hs,card_range,hc]
  omega

lemma starEq (F : Finset (Finset ℕ)) (s : Finset ℕ) (v : ℕ) (hv : v ∉ s) :
    stellarSubdivFacets F s v = F.erase s ∪ patch s (insert v s) := by
  unfold stellarSubdivFacets patch
  congr 1
  apply image_congr
  intro x hx
  change insert v (s.erase x) = (insert v s).erase x
  rw [erase_insert_of_ne (show v ≠ x by rintro rfl; contradiction)]

lemma sep (hs : s ∈ F) (fresh : ∀ a ∈ F, v ∉ a) :
    Disjoint (F.erase s) (patch s (insert v s)) := by
  apply disjoint_left.mpr
  intro a ha hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  have hv := fresh _ (mem_of_mem_erase ha)
  have e : v ≠ x := by rintro rfl; exact fresh s hs hx
  exact hv (mem_erase.mpr ⟨e,mem_insert_self _ _⟩)

lemma strip (ht : t ⊆ insert v s) : t.erase v ⊆ s := by
  intro x hx
  obtain ⟨hne,hx⟩ := mem_erase.mp hx
  exact (mem_insert.mp (ht hx)).resolve_left hne

lemma starClosed (h : IsClosedPseudomanifold n F) (hs : s ∈ F)
    (fresh : ∀ a ∈ F, v ∉ a) : IsClosedPseudomanifold n (stellarSubdivFacets F s v) := by
  have hv := fresh s hs
  have cs := h.2.1 s hs
  rw [starEq F s v hv]
  refine ⟨?_,?_,?_⟩
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
    exact ⟨_,mem_union_right _ (mem_image_of_mem (fun x => (insert v s).erase x) hx)⟩
  · intro a ha
    rcases mem_union.mp ha with ha|ha
    · exact h.2.1 a (mem_of_mem_erase ha)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    rw [card_erase_of_mem (mem_insert_of_mem hx),card_insert_of_notMem hv,cs]
    omega
  intro t hc ht
  rw [filter_union,card_union_of_disjoint ((sep hs fresh).mono
    (filter_subset _ _) (filter_subset _ _))]
  have hp : t ⊆ insert v s ∨ ∃ a ∈ F.erase s, t ⊆ a := by
    obtain ⟨a,ha,hta⟩ := ht
    rcases mem_union.mp ha with ha|ha
    · exact Or.inr ⟨a,ha,hta⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact Or.inl (hta.trans (erase_subset _ _))
  change faceDeg (F.erase s) t + faceDeg (patch s (insert v s)) t = 2
  by_cases vt : v ∈ t
  · have no : ∀ a ∈ F.erase s, ¬ t ⊆ a :=
      fun a ha sub => fresh a (mem_of_mem_erase ha) (sub vt)
    have sub := hp.resolve_right (by rintro ⟨a,ha,ht⟩; exact no a ha ht)
    have zero : faceDeg (F.erase s) t = 0 := by
      rw [faceDeg,card_eq_zero,filter_eq_empty_iff]
      exact no
    have e : s \ t = s \ t.erase v := by
      ext x
      simp only [mem_sdiff,mem_erase]
      grind
    rw [zero,patchDeg (subset_insert _ _) sub,e,card_sdiff_of_subset (strip sub)]
    have := card_erase_add_one vt
    omega
  have old : ∃ a ∈ F, t ⊆ a := by
    rcases hp with sub|⟨a,ha,sub⟩
    · exact ⟨s,hs,by simpa [erase_eq_of_notMem vt] using strip sub⟩
    · exact ⟨a,mem_of_mem_erase ha,sub⟩
  have d := h.2.2 t hc old
  rw [faceDeg,filter_erase]
  by_cases sub : t ⊆ s
  · rw [card_erase_of_mem (mem_filter.mpr ⟨hs,sub⟩),d,
      patchDeg (subset_insert v s) (sub.trans (subset_insert v s)),
      card_sdiff_of_subset sub,cs,hc]
    omega
  · rw [erase_eq_of_notMem (by simp [sub]),d,faceDeg,card_eq_zero.mpr]
    rw [filter_eq_empty_iff]
    intro a ha hta
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    apply sub
    simpa [erase_eq_of_notMem vt] using strip (hta.trans (erase_subset _ _))


lemma starTop (h : IsClosedPseudomanifold n F) (hs : s ∈ F)
    (fresh : ∀ a ∈ F, v ∉ a) :
    fVec (stellarSubdivFacets F s v) n = fVec F n + n := by
  rw [topCount (starClosed h hs fresh),topCount h,starEq F s v (fresh s hs),
    card_union_of_disjoint (sep hs fresh),patch,card_image_of_injOn]
  · have := card_erase_add_one hs
    rw [h.2.1 s hs]
    omega
  · intro x hx y _ e
    exact (erase_inj (insert v s) (mem_insert_of_mem hx)).mp e

lemma starCount (h : IsClosedPseudomanifold n F) (hs : s ∈ F)
    (fresh : ∀ a ∈ F, v ∉ a) (hm : m < n) :
    fVec (stellarSubdivFacets F s v) m = fVec F m + (n+1).choose (n+1-m) := by
  have hv := fresh s hs
  have cs := h.2.1 s hs
  let B := (s.powersetCard m).image (fun a => insert v a)
  have e : facesOfCard (stellarSubdivFacets F s v) (m+1) =
      facesOfCard F (m+1) ∪ B := by
    rw [starEq F s v hv]
    ext t
    rw [mem_union]
    have pm := patchFace (t := t) (A := insert v s) (show m+1 < s.card by omega)
    constructor
    · intro ht
      obtain ⟨hc,a,ha,sub⟩ := face.mp ht
      rcases mem_union.mp ha with ha|ha
      · exact Or.inl (face.mpr ⟨hc,a,mem_of_mem_erase ha,sub⟩)
      have st := (pm.mp (face.mpr ⟨hc,a,ha,sub⟩)).2
      by_cases vt : v ∈ t
      · exact Or.inr (mem_image.mpr ⟨t.erase v,mem_powersetCard.mpr
          ⟨strip st,by have := card_erase_add_one vt; omega⟩,insert_erase vt⟩)
      · exact Or.inl (face.mpr ⟨hc,s,hs,by simpa [erase_eq_of_notMem vt] using strip st⟩)
    · have liftP : t.card = m+1 → t ⊆ insert v s →
          t ∈ facesOfCard (F.erase s ∪ patch s (insert v s)) (m+1) := by
        intro hc st
        obtain ⟨_,a,ha,sub⟩ := face.mp (pm.mpr ⟨hc,st⟩)
        exact face.mpr ⟨hc,a,mem_union_right _ ha,sub⟩
      rintro (ht|ht)
      · obtain ⟨hc,a,ha,sub⟩ := face.mp ht
        by_cases eq : a = s
        · subst a
          exact liftP hc (sub.trans (subset_insert _ _))
        · exact face.mpr ⟨hc,a,mem_union_left _ (mem_erase.mpr ⟨eq,ha⟩),sub⟩
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
        obtain ⟨sub,hc⟩ := mem_powersetCard.mp ha
        exact liftP (by rw [card_insert_of_notMem (fun hv' => hv (sub hv')),hc])
          (insert_subset_insert v sub)
  have dis : Disjoint (facesOfCard F (m+1)) B := by
    apply disjoint_left.mpr
    intro t ht hb
    obtain ⟨_,a,ha,sub⟩ := face.mp ht
    obtain ⟨b,_,rfl⟩ := mem_image.mp hb
    exact fresh a ha (sub (mem_insert_self _ _))
  rw [fVec,e,card_union_of_disjoint dis,fVec,Nat.choose_symm (by omega : m ≤ n+1)]
  unfold B
  rw [card_image_of_injOn,card_powersetCard,cs]
  intro a ha b hb he
  have va : v ∉ a := fun e => hv ((mem_powersetCard.mp ha).1 e)
  have vb : v ∉ b := fun e => hv ((mem_powersetCard.mp hb).1 e)
  simpa [va,vb] using congrArg (fun u : Finset ℕ => u.erase v) he


lemma weighted {x y c b d : ℚ} (hb : 0 < b) (hd : 0 < d)
    (e : y * (b+d) = x*b + c*d) :
    (x < c → x < y ∧ y < c) ∧ (c < x → c < y ∧ y < x) ∧ (x = c → y = c) := by
  have hp := add_pos hb hd
  refine ⟨fun h => ⟨?_,?_⟩,fun h => ⟨?_,?_⟩,fun h => ?_⟩
  · apply (mul_lt_mul_iff_left₀ hp).mp
    linarith [mul_lt_mul_of_pos_right h hd]
  · apply (mul_lt_mul_iff_left₀ hp).mp
    linarith [mul_lt_mul_of_pos_right h hb]
  · apply (mul_lt_mul_iff_left₀ hp).mp
    linarith [mul_lt_mul_of_pos_right h hb]
  · apply (mul_lt_mul_iff_left₀ hp).mp
    linarith [mul_lt_mul_of_pos_right h hd]
  · subst x
    exact mul_right_cancel₀ hp.ne' (by linarith : y * (b+d) = c * (b+d))

lemma critical (hn : 2 ≤ n) :
    ((3 * n : ℚ) / ((n-1 : ℕ) : ℚ)) * ((n+1).choose 3 : ℚ) =
      ((n+1).choose 2 : ℚ) * n := by
  have e := Nat.choose_succ_right_eq (n+1) 2
  rw [show n+1-2 = n-1 by omega] at e
  have eq : ((n+1).choose 3 : ℚ) * 3 = ((n+1).choose 2 : ℚ) * (↑(n-1 : ℕ) : ℚ) := by
    exact_mod_cast e
  have hp : (0 : ℚ) < ↑(n-1 : ℕ) := by exact_mod_cast (show 0 < n-1 by omega)
  rw [div_mul_eq_mul_div,div_eq_iff hp.ne']
  linear_combination (n : ℚ) * eq

end OMA.Aux_mo_103384

open OMA.Aux_mo_103384 OMA.S_mo_103384 Finset

theorem OMA.solution : type_of% @OMA.S_mo_103384.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n F hn h
    refine ⟨ridge hn h,boneSum hn h,bonePos hn h,?_,?_⟩
    · rw [mean hn h,twoChoose,mul_div_assoc]
    · have e : 2 * (fVec F (n-1) : ℚ) = (n+1 : ℚ) * fVec F n := by
        exact_mod_cast ridge hn h
      rw [mean hn h,twoChoose,← mul_div_assoc]
      congr 1
      linear_combination -(n : ℚ) / 2 * e
  · intro n F hn h
    refine ⟨fun _ ht => lower hn h ht,?_⟩
    have hp : (0 : ℚ) < fVec F (n-2) := by exact_mod_cast bonePos hn h
    rw [avgBoneDeg,le_div_iff₀ hp]
    calc
      _ = ∑ _t ∈ facesOfCard F (n-1), (3 : ℚ) := by
        rw [fVec,show n-2+1 = n-1 by omega,sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ _ := sum_le_sum fun t ht => by exact_mod_cast lower hn h ht
  · intro n hn
    refine ⟨boundaryClosed n,?_,?_,?_,fun _ ht => uniform ht hn,?_⟩
    · rw [fVec,boundaryCount (by omega),show n+2-(n+1) = 1 by omega,Nat.choose_one_right]
    · rw [fVec,boundaryCount (by omega),show n+2-(n-1+1) = 2 by omega]
    · rw [fVec,boundaryCount (by omega),show n+2-(n-2+1) = 3 by omega]
    · have hp : (0 : ℚ) < fVec (simplexBoundaryFacets n) (n-2) := by
        exact_mod_cast bonePos hn (boundaryClosed n)
      rw [avgBoneDeg,div_eq_iff hp.ne',fVec,show n-2+1 = n-1 by omega]
      calc
        _ = ∑ _t ∈ facesOfCard (simplexBoundaryFacets n) (n-1), (3 : ℚ) :=
          sum_congr rfl fun t ht => by exact_mod_cast uniform ht hn
        _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
  · intro n F s v hn h hs fresh
    dsimp only
    have closed := starClosed h hs fresh
    have top := starTop h hs fresh
    have r := starCount h hs fresh (show n-1 < n by omega)
    have b := starCount h hs fresh (show n-2 < n by omega)
    rw [show n+1-(n-1) = 2 by omega] at r
    rw [show n+1-(n-2) = 3 by omega] at b
    refine ⟨closed,top,r,b,?_⟩
    have hb : (0 : ℚ) < fVec F (n-2) := by exact_mod_cast bonePos hn h
    have hd : (0 : ℚ) < (n+1).choose 3 := by
      exact_mod_cast Nat.choose_pos (show 3 ≤ n+1 by omega)
    apply weighted hb hd
    rw [mean hn closed,mean hn h,top,b,Nat.cast_add,Nat.cast_add,
      div_mul_cancel₀ _ (add_pos hb hd).ne',div_mul_cancel₀ _ hb.ne',critical hn,mul_add]

