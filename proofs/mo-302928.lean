import OMAStatements.S_mo_302928

namespace OMA.X_mo_302928

open OMA.S_mo_302928
open scoped Affine

abbrev Line := AffineSubspace ℝ Plane

def IsLine (l : Line) : Prop := ∃ a b : Plane, a ≠ b ∧ l = line[ℝ, a, b]

lemma line_eq_of_two {l : Line} (hl : IsLine l) {x y : Plane}
    (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) : line[ℝ, x, y] = l := by
  obtain ⟨a, b, _, rfl⟩ := hl
  refine le_antisymm (affineSpan_pair_le_of_mem_of_mem hx hy) (affineSpan_le.mpr ?_)
  have hc : Collinear ℝ (line[ℝ, a, b] : Set Plane) :=
    (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨a, b -ᵥ a, fun p hp => by
      obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
      exact ⟨r, AffineMap.lineMap_apply _ _ _⟩⟩
  exact Set.pair_subset
    (hc.mem_affineSpan_of_mem_of_ne hx hy (left_mem_affineSpan_pair ℝ a b) hxy)
    (hc.mem_affineSpan_of_mem_of_ne hx hy (right_mem_affineSpan_pair ℝ a b) hxy)

lemma between_on_line {l : Line} (hl : IsLine l) {x y z : Plane}
    (hx : x ∈ l) (hy : y ∈ l) (hz : z ∈ l)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    x ∈ openSegment ℝ y z ∨ y ∈ openSegment ℝ x z ∨ z ∈ openSegment ℝ x y := by
  obtain ⟨a, b, hab, rfl⟩ := hl
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  have lift_between (p q u : ℝ) (h : u ∈ openSegment ℝ p q) :
      AffineMap.lineMap a b u ∈ openSegment ℝ (AffineMap.lineMap a b p) (AffineMap.lineMap a b q) := by
    rw [← image_openSegment ℝ (AffineMap.lineMap a b)]
    exact Set.mem_image_of_mem _ h
  rcases lt_or_gt_of_ne (show r ≠ s from fun e => hxy (congrArg _ e)) with hrs | hsr <;>
    rcases lt_or_gt_of_ne (show r ≠ t from fun e => hxz (congrArg _ e)) with hrt | htr <;>
    rcases lt_or_gt_of_ne (show s ≠ t from fun e => hyz (congrArg _ e)) with hst | hts <;>
    first
    | exact Or.inl (lift_between s t r (by rw [openSegment_eq_Ioo' (by aesop)]; exact ⟨by grind, by grind⟩))
    | exact Or.inr (Or.inl (lift_between r t s (by rw [openSegment_eq_Ioo' (by aesop)]; exact ⟨by grind, by grind⟩)))
    | exact Or.inr (Or.inr (lift_between r s t (by rw [openSegment_eq_Ioo' (by aesop)]; exact ⟨by grind, by grind⟩)))

noncomputable def through {V : Type} (pos : V → Plane) (lines : Finset Line) (v : V) : Finset Line :=
  open Classical in lines.filter fun l => pos v ∈ l

lemma mem_through {V : Type} {pos : V → Plane} {lines : Finset Line} {v : V} {l : Line} :
    l ∈ through pos lines v ↔ l ∈ lines ∧ pos v ∈ l := by
  classical
  simp [through]

lemma through_subset {V : Type} (pos : V → Plane) (lines : Finset Line) (v : V) :
    through pos lines v ⊆ lines := fun _ h => (mem_through.mp h).1

lemma at_most_two_neighbors {V : Type} {G : SimpleGraph V} {pos : V → Plane}
    (h : IsPlaneDrawing G pos) {a b c d : V}
    (hb : G.Adj a b) (hc : G.Adj a c) (hd : G.Adj a d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {l : Line} (hl : IsLine l) (ha : pos a ∈ l) (hbl : pos b ∈ l)
    (hcl : pos c ∈ l) (hdl : pos d ∈ l) : False := by
  obtain ⟨x, y, _, rfl⟩ := hl
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ha
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hbl
  obtain ⟨v, hv⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hcl
  obtain ⟨w, hw⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hdl
  have no_between ⦃j k : V⦄ ⦃r t : ℝ⦄ (hk : G.Adj a k)
      (hj : AffineMap.lineMap x y r = pos j) (ht : AffineMap.lineMap x y t = pos k)
      (hr : min s t < r) (hr' : r < max s t) : False := by
    apply h.2.1 a k hk j
    rw [← hs, ← ht, ← hj, ← image_openSegment ℝ (AffineMap.lineMap x y)]
    exact Set.mem_image_of_mem _ (by rw [openSegment_eq_Ioo' (by grind)]; exact ⟨hr, hr'⟩)
  have handles (j k : V) (r t : ℝ) (hj : AffineMap.lineMap x y r = pos j)
      (ht : AffineMap.lineMap x y t = pos k) (ha₁ : G.Adj a j) (ha₂ : G.Adj a k)
      (hjk : j ≠ k) : (s < r ↔ ¬ s < t) := by
    have hst : s ≠ t := fun he => ha₂.ne (h.1 (hs.symm.trans (he ▸ ht)))
    have hsr : s ≠ r := fun he => ha₁.ne (h.1 (hs.symm.trans (he ▸ hj)))
    have hrt : r ≠ t := fun he => hjk (h.1 (hj.symm.trans (he ▸ ht)))
    have h₁ := @no_between j k r t ha₂ hj ht
    have h₂ := @no_between k j t r ha₁ ht hj
    have hOpp : ¬ ((s < r ∧ s < t) ∨ (r < s ∧ t < s)) := by
      rintro (⟨hr, ht⟩ | ⟨hr, ht⟩)
      · rcases lt_or_gt_of_ne hrt with hrt | htr
        · exact h₁ (by simpa [min_eq_left ht.le] using hr)
            (by simpa [max_eq_right ht.le] using hrt)
        · exact h₂ (by simpa [min_eq_left hr.le] using ht)
            (by simpa [max_eq_right hr.le] using htr)
      · rcases lt_or_gt_of_ne hrt with hrt | htr
        · exact h₂ (by simpa [min_eq_right hr.le] using hrt)
            (by simpa [max_eq_left hr.le] using ht)
        · exact h₁ (by simpa [min_eq_right ht.le] using htr)
            (by simpa [max_eq_left ht.le] using hr)
    constructor
    · intro hr ht
      exact hOpp (Or.inl ⟨hr, ht⟩)
    · intro ht
      by_contra! hr
      exact hOpp (Or.inr ⟨lt_of_le_of_ne hr hsr.symm, lt_of_le_of_ne (le_of_not_gt ht) hst.symm⟩)
  have huv := handles b c u v hu hv hb hc hbc
  have huw := handles b d u w hu hw hb hd hbd
  have hvw := handles c d v w hv hw hc hd hcd
  tauto

lemma unique_line {l m : Line} (hl : IsLine l) (hm : IsLine m)
    {x y : Plane} (hx : x ∈ l) (hy : y ∈ l) (hxm : x ∈ m) (hym : y ∈ m)
    (hxy : x ≠ y) : l = m :=
  (line_eq_of_two hl hx hy hxy).symm.trans (line_eq_of_two hm hxm hym hxy)

lemma at_most_one_line_through_two {V : Type} {pos : V → Plane} (hinj : Function.Injective pos)
    {lines : Finset Line} (hl : ∀ l ∈ lines, IsLine l) {v w : V} (hvw : v ≠ w) :
    open Classical in ((through pos lines v) ∩ (through pos lines w)).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro l hl' m hm'
  obtain ⟨⟨h_l, hlv⟩, _, hlw⟩ := (Finset.mem_inter.mp hl').imp mem_through.mp mem_through.mp
  obtain ⟨⟨h_m, hmv⟩, _, hmw⟩ := (Finset.mem_inter.mp hm').imp mem_through.mp mem_through.mp
  exact unique_line (hl l h_l) (hl m h_m) hlv hlw hmv hmw (hinj.ne hvw)

lemma line_fiber_card {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {pos : V → Plane} (hd : IsPlaneDrawing G pos)
    {v : V} {lines : Finset Line} (hl : ∀ l ∈ lines, IsLine l)
    (hc : ∀ w, G.Adj v w → ∃ l ∈ lines, pos v ∈ l ∧ pos w ∈ l) :
    (G.neighborFinset v).card ≤ 2 * (through pos lines v).card := by
  classical
  let covered (w : V) (l : Line) := pos v ∈ l ∧ pos w ∈ l
  let fibers (l : Line) := (G.neighborFinset v).filter fun w => covered w l
  have all : G.neighborFinset v ⊆ (through pos lines v).biUnion fibers := by
    intro w hw
    obtain ⟨l, hl, hv, hw'⟩ := hc w ((G.mem_neighborFinset v _).mp hw)
    exact Finset.mem_biUnion.mpr ⟨l, mem_through.mpr ⟨hl, hv⟩, Finset.mem_filter.mpr ⟨hw, hv, hw'⟩⟩
  have small (l : Line) (hl' : l ∈ through pos lines v) : (fibers l).card ≤ 2 := by
    by_contra! hh
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hh
    obtain ⟨ha, hv, hal⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, _, hbl⟩ := Finset.mem_filter.mp hb
    obtain ⟨hc, _, hcl⟩ := Finset.mem_filter.mp hc
    exact at_most_two_neighbors hd ((G.mem_neighborFinset v _).mp ha) ((G.mem_neighborFinset v _).mp hb)
      ((G.mem_neighborFinset v _).mp hc) hab hac hbc (hl l (mem_through.mp hl').1) hv hal hbl hcl
  calc
    (G.neighborFinset v).card ≤ ((through pos lines v).biUnion fibers).card := Finset.card_le_card all
    _ ≤ ∑ l ∈ through pos lines v, (fibers l).card := Finset.card_biUnion_le
    _ ≤ ∑ _l ∈ through pos lines v, 2 := Finset.sum_le_sum small
    _ = 2 * (through pos lines v).card := by simp [Nat.mul_comm]

lemma line_count_at_extreme {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {pos : V → Plane} (hd : IsPlaneDrawing G pos)
    {v : V} {lines : Finset Line} (hl : ∀ l ∈ lines, IsLine l)
    (hc : ∀ w, G.Adj v w → ∃ l ∈ lines, pos v ∈ l ∧ pos w ∈ l)
    (hv : pos v ∈ (convexHull ℝ (Set.range pos)).extremePoints ℝ) :
    (G.neighborFinset v).card ≤ (through pos lines v).card := by
  classical
  let f (w : V) := line[ℝ, pos v, pos w]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro w hw
    obtain ⟨l, hl', hvl, hwl⟩ := hc w ((G.mem_neighborFinset v _).mp hw)
    change f w ∈ through pos lines v
    rw [show f w = l from line_eq_of_two (hl l hl') hvl hwl (hd.1.ne ((G.mem_neighborFinset v _).mp hw).ne)]
    exact mem_through.mpr ⟨hl', hvl⟩
  · intro x hx y hy hxy
    by_contra hne
    have h_vx := ((G.mem_neighborFinset v _).mp hx).ne
    have h_vy := ((G.mem_neighborFinset v _).mp hy).ne
    have hcol : pos y ∈ f x := hxy.symm ▸ right_mem_affineSpan_pair ℝ (pos v) (pos y)
    obtain h | h | h := between_on_line ⟨pos v, pos x, hd.1.ne h_vx, rfl⟩
      (left_mem_affineSpan_pair ℝ _ _) (right_mem_affineSpan_pair ℝ _ _) hcol
      (hd.1.ne h_vx) (hd.1.ne h_vy) (hd.1.ne hne)
    · exact hd.1.ne h_vx (hv.2 (subset_convexHull ℝ _ (Set.mem_range_self x))
        (subset_convexHull ℝ _ (Set.mem_range_self y)) h).symm
    · exact hd.2.1 v y ((G.mem_neighborFinset v _).mp hy) x h
    · exact hd.2.1 v x ((G.mem_neighborFinset v _).mp hx) y h

lemma pair_budget {V : Type} [Fintype V] {pos : V → Plane} (hinj : Function.Injective pos)
    {lines : Finset Line} (hl : ∀ l ∈ lines, IsLine l) :
    (∑ v : V, Nat.choose (through pos lines v).card 2) ≤ Nat.choose lines.card 2 := by
  classical
  let pairs (v : V) := (through pos lines v).powersetCard 2
  have hdis : (↑(Finset.univ : Finset V) : Set V).PairwiseDisjoint pairs := by
    intro v _ w _ hne
    refine Finset.disjoint_left.mpr ?_
    intro S hv hw
    obtain ⟨hvsub, hS⟩ := Finset.mem_powersetCard.mp hv
    obtain ⟨hwsub, _⟩ := Finset.mem_powersetCard.mp hw
    have hh := Finset.card_le_card (Finset.subset_inter hvsub hwsub)
    have hh' := at_most_one_line_through_two hinj hl hne
    omega
  have hsub : (Finset.univ.biUnion pairs) ⊆ lines.powersetCard 2 := by
    intro s hs
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨hs, hsc⟩ := Finset.mem_powersetCard.mp hv
    exact Finset.mem_powersetCard.mpr ⟨hs.trans (through_subset _ _ _), hsc⟩
  simpa [Finset.card_biUnion hdis, pairs, Finset.card_powersetCard] using Finset.card_le_card hsub

lemma sum_card_le_card_union_add_choose {V X : Type} [DecidableEq V] [DecidableEq X]
    (J : Finset V) (F : V → Finset X)
    (h : ∀ v w, v ≠ w → ((F v) ∩ (F w)).card ≤ 1) :
    (∑ v ∈ J, (F v).card) ≤ (J.biUnion F).card + J.card.choose 2 := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hEq : F a ∩ s.biUnion F = s.biUnion (fun v => F a ∩ F v) := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_biUnion]
      aesop
    have hOver : (F a ∩ s.biUnion F).card ≤ s.card := by
      rw [hEq]
      apply Finset.card_biUnion_le.trans
      simpa using Finset.sum_le_sum (fun v hv => h a v (ne_of_mem_of_not_mem hv ha).symm)
    have hSum := Finset.card_union_add_card_inter (F a) (s.biUnion F)
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Finset.biUnion_insert,
      Nat.choose_succ_succ, Nat.choose_one_right]
    change (F a).card + _ ≤ _ + (s.card + s.card.choose 2)
    omega

lemma through_budget {V : Type} [DecidableEq V] {pos : V → Plane} (hinj : Function.Injective pos)
    {lines : Finset Line} (hl : ∀ l ∈ lines, IsLine l) (J : Finset V) :
    (∑ v ∈ J, (through pos lines v).card) ≤ lines.card + J.card.choose 2 := by
  classical
  apply (sum_card_le_card_union_add_choose J _ (fun _ _ h => at_most_one_line_through_two hinj hl h)).trans
  apply Nat.add_le_add_right
  exact Finset.biUnion_subset.mpr (fun v _ => through_subset pos lines v)
    |> Finset.card_le_card

noncomputable def corners {V : Type} [Fintype V] (pos : V → Plane) : Finset V :=
  open Classical in Finset.univ.filter fun v => pos v ∈ (convexHull ℝ (Set.range pos)).extremePoints ℝ

lemma mem_corners {V : Type} [Fintype V] {pos : V → Plane} {v : V} :
    v ∈ corners pos ↔ pos v ∈ (convexHull ℝ (Set.range pos)).extremePoints ℝ := by
  classical
  simp [corners]

lemma hull_corners {V : Type} [Fintype V] {pos : V → Plane} :
    convexHull ℝ (pos '' (corners pos : Set V)) = convexHull ℝ (Set.range pos) := by
  have h : pos '' (corners pos : Set V) = (convexHull ℝ (Set.range pos)).extremePoints ℝ := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact mem_corners.mp hv
    · intro hx
      obtain ⟨v, rfl⟩ := extremePoints_convexHull_subset hx
      exact ⟨v, mem_corners.mpr hx, rfl⟩
  have h_compact : IsCompact (convexHull ℝ (Set.range pos)) := (Set.finite_range pos).isCompact_convexHull ℝ
  have h_closed : IsClosed (convexHull ℝ (pos '' (corners pos : Set V))) :=
    (((corners pos).finite_toSet.image pos).isCompact_convexHull ℝ).isClosed
  rw [← h_closed.closure_eq, h]
  exact closure_convexHull_extremePoints h_compact (convex_convexHull _ _)

lemma at_least_three_corners {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {pos : V → Plane}
    (hd : IsPlaneDrawing G pos) {a b c d : V} (hb : G.Adj a b) (hc : G.Adj a c) (he : G.Adj a d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : 3 ≤ (corners pos).card := by
  classical
  by_contra! hh
  have hcover : ∃ x y : Plane, x ≠ y ∧ (pos '' (corners pos : Set V)) ⊆ (line[ℝ, x, y] : Set Plane) := by
    have hsmall : ∃ u v, corners pos ⊆ ({u, v} : Finset V) := by
      have hh₀ : (corners pos).card ≤ 2 := by omega
      interval_cases hh' : (corners pos).card
      · exact ⟨a, b, by simp [Finset.card_eq_zero.mp hh']⟩
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hh'
        exact ⟨u, u, by simp [hu]⟩
      · obtain ⟨u, v, _, huv⟩ := Finset.card_eq_two.mp hh'
        exact ⟨u, v, huv.subset⟩
    obtain ⟨u, v, huv⟩ := hsmall
    refine ⟨pos a, pos b, hd.1.ne hb.ne, ?_⟩
    have image_subset : pos '' (corners pos : Set V) ⊆ ({pos u, pos v} : Set Plane) := by
      rintro _ ⟨w, hw, rfl⟩
      obtain rfl | rfl : w = u ∨ w = v := by simpa using huv hw
      · simp
      · simp
    have hcol : Collinear ℝ (Set.range pos) := by
      have hsub : Set.range pos ⊆ (line[ℝ, pos u, pos v] : Set Plane) := by
        refine (subset_convexHull ℝ _).trans ?_
        rw [← hull_corners]
        exact convexHull_min (image_subset.trans (subset_affineSpan ℝ _)) (AffineSubspace.convex _)
      refine (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨pos u, pos v -ᵥ pos u, fun x hx => ?_⟩
      obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hsub hx)
      exact ⟨r, AffineMap.lineMap_apply _ _ _⟩
    rintro _ ⟨w, _, rfl⟩
    exact hcol.mem_affineSpan_of_mem_of_ne (Set.mem_range_self a) (Set.mem_range_self b)
      (Set.mem_range_self w) (hd.1.ne hb.ne)
  obtain ⟨x, y, hxy, hcxy⟩ := hcover
  have hAll (v : V) : pos v ∈ line[ℝ, x, y] := by
    refine (convexHull_min hcxy (AffineSubspace.convex _)) ?_
    rw [hull_corners]
    exact subset_convexHull ℝ _ (Set.mem_range_self v)
  exact at_most_two_neighbors hd hb hc he hbc hbd hcd ⟨x, y, hxy, rfl⟩ (hAll a) (hAll b) (hAll c) (hAll d)

lemma corners_not_collinear {V : Type} [Fintype V] {pos : V → Plane}
    (hinj : Function.Injective pos) {a b c : V} (ha : a ∈ corners pos) (hb : b ∈ corners pos)
    (hc : c ∈ corners pos) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pos c ∉ line[ℝ, pos a, pos b] := by
  intro h
  obtain h | h | h := between_on_line ⟨pos a, pos b, hinj.ne hab, rfl⟩
    (left_mem_affineSpan_pair ℝ _ _) (right_mem_affineSpan_pair ℝ _ _) h
    (hinj.ne hab) (hinj.ne hac) (hinj.ne hbc)
  · exact hinj.ne hab ((mem_corners.mp ha).2
      (subset_convexHull ℝ _ (Set.mem_range_self b)) (subset_convexHull ℝ _ (Set.mem_range_self c)) h).symm
  · exact hinj.ne hab ((mem_corners.mp hb).2
      (subset_convexHull ℝ _ (Set.mem_range_self a)) (subset_convexHull ℝ _ (Set.mem_range_self c)) h)
  · exact hinj.ne hac ((mem_corners.mp hc).2
      (subset_convexHull ℝ _ (Set.mem_range_self a)) (subset_convexHull ℝ _ (Set.mem_range_self b)) h)

abbrev Ico := Bool ⊕ (Bool × Fin 5)
abbrev Dod := Fin 10 ⊕ Fin 10

instance : DecidableRel icosahedralGraph.Adj := by
  unfold icosahedralGraph
  intro a b
  rw [SimpleGraph.fromRel_adj]
  cases a with
  | inl a => cases b with
    | inl b => infer_instance
    | inr b => exact instDecidableAnd
  | inr a => cases b with
    | inl b => exact instDecidableAnd
    | inr b => exact instDecidableAnd

instance : DecidableRel dodecahedralGraph.Adj := by
  unfold dodecahedralGraph
  intro a b
  rw [SimpleGraph.fromRel_adj]
  cases a with
  | inl a => cases b with
    | inl b => exact instDecidableAnd
    | inr b => exact instDecidableAnd
  | inr a => cases b with
    | inl b => exact instDecidableAnd
    | inr b => exact instDecidableAnd

lemma ico_degree : ∀ v : Ico, (icosahedralGraph.neighborFinset v).card = 5 := by
  decide +kernel

lemma dod_degree : ∀ v : Dod, (dodecahedralGraph.neighborFinset v).card = 3 := by
  decide +kernel

lemma three_neighbors {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (v : V) (hv : 3 ≤ (G.neighborFinset v).card) :
    ∃ a b c, G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hv
  exact ⟨a, b, c, (G.mem_neighborFinset _ _).mp ha, (G.mem_neighborFinset _ _).mp hb,
    (G.mem_neighborFinset _ _).mp hc, hab, hac, hbc⟩

lemma ico_three_corners {pos : Ico → Plane} (hd : IsPlaneDrawing icosahedralGraph pos)
    {lines : Finset Line} (hl : ∀ l ∈ lines, IsLine l)
    (hc : ∀ v w, icosahedralGraph.Adj v w → ∃ l ∈ lines, pos v ∈ l ∧ pos w ∈ l)
    (hL : lines.card ≤ 12) : (corners pos).card = 3 := by
  classical
  obtain ⟨b, c, d, hb, hcc, he, hbc, hbd, hcd⟩ :=
    three_neighbors (G := icosahedralGraph) (Sum.inl false) (by rw [ico_degree]; decide)
  have h₃ := at_least_three_corners hd hb hcc he hbc hbd hcd
  by_contra hn
  obtain ⟨J, hJ, hcJ⟩ := Finset.exists_subset_card_eq (show 4 ≤ (corners pos).card by omega)
  have hbudget := through_budget hd.1 hl J
  rw [hcJ] at hbudget
  have hsum : ∑ _ ∈ J, 5 ≤ ∑ v ∈ J, (through pos lines v).card := by
    refine Finset.sum_le_sum fun v hv => ?_
    rw [← ico_degree v]
    exact line_count_at_extreme hd hl (hc v) (mem_corners.mp (hJ hv))
  have hs' : 20 ≤ ∑ v ∈ J, (through pos lines v).card := by
    rw [Finset.sum_const, hcJ] at hsum
    exact hsum
  rw [show Nat.choose 4 2 = 6 by decide] at hbudget
  exact (by decide : ¬ 20 ≤ 18) (hs'.trans (hbudget.trans (Nat.add_le_add_right hL 6)))

lemma dod_at_most_four_corners {pos : Dod → Plane} (hd : IsPlaneDrawing dodecahedralGraph pos)
    {lines : Finset Line} (hl : ∀ l ∈ lines, IsLine l)
    (hc : ∀ v w, dodecahedralGraph.Adj v w → ∃ l ∈ lines, pos v ∈ l ∧ pos w ∈ l)
    (hL : lines.card ≤ 8) : (corners pos).card ≤ 4 := by
  classical
  have pair_min (v : Dod) : 1 + (if v ∈ corners pos then 2 else 0) ≤ (through pos lines v).card.choose 2 := by
    by_cases hv : v ∈ corners pos
    · simp only [hv, if_pos]
      have h := line_count_at_extreme hd hl (hc v) (mem_corners.mp hv)
      rw [dod_degree] at h
      exact Nat.choose_le_choose 2 h
    · simp only [hv]
      have h := line_fiber_card hd hl (hc v)
      rw [dod_degree] at h
      exact Nat.choose_le_choose 2 (show 2 ≤ (through pos lines v).card by omega)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => pair_min v)
  have hbudget := (pair_budget hd.1 hl).trans (Nat.choose_le_choose 2 hL)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hsum
  rw [show Nat.choose 8 2 = 28 by decide] at hbudget
  norm_num at hsum hbudget
  omega

lemma ico_pencils {pos : Ico → Plane} (hd : IsPlaneDrawing icosahedralGraph pos)
    {lines : Finset Line} (hl : ∀ l ∈ lines, IsLine l)
    (hc : ∀ v w, icosahedralGraph.Adj v w → ∃ l ∈ lines, pos v ∈ l ∧ pos w ∈ l)
    (hL : lines.card ≤ 12) {c : Fin 3 → Ico} (hcinj : Function.Injective c)
    (hcorners : ∀ i, c i ∈ corners pos) :
    open Classical in
    let L (i : Fin 3) := through pos lines (c i)
    (∀ i, (L i).card = 5) ∧ (∀ i j, i ≠ j → line[ℝ, pos (c i), pos (c j)] ∈ lines) ∧
      lines = (L 0 ∪ L 1) ∪ L 2 := by
  classical
  dsimp
  let L (i : Fin 3) := through pos lines (c i)
  have hmin (i : Fin 3) : 5 ≤ (L i).card := by
    rw [← ico_degree (c i)]
    exact line_count_at_extreme hd hl (hc (c i)) (mem_corners.mp (hcorners i))
  have hInter {i j : Fin 3} (hij : i ≠ j) : (L i ∩ L j).card ≤ 1 :=
    at_most_one_line_through_two hd.1 hl (hcinj.ne hij)
  have hUnion := Finset.card_union_add_card_inter (L 0) (L 1)
  have hUnion₂ := Finset.card_union_add_card_inter (L 0 ∪ L 1) (L 2)
  have hInterEq : (L 0 ∪ L 1) ∩ L 2 = (L 0 ∩ L 2) ∪ (L 1 ∩ L 2) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  have hInterSize := Finset.card_union_le (L 0 ∩ L 2) (L 1 ∩ L 2)
  rw [← hInterEq] at hInterSize
  have hsub : (L 0 ∪ L 1) ∪ L 2 ⊆ lines :=
    Finset.union_subset (Finset.union_subset (through_subset _ _ _) (through_subset _ _ _))
      (through_subset _ _ _)
  have hCard := (Finset.card_le_card hsub).trans hL
  have h01 := hInter (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := hInter (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := hInter (show (1 : Fin 3) ≠ 2 by decide)
  have hm0 := hmin 0
  have hm1 := hmin 1
  have hm2 := hmin 2
  have hFull : ((L 0 ∪ L 1) ∪ L 2).card = 12 := by omega
  have pairLine {i j : Fin 3} (hij : i ≠ j) (hpos : 0 < (L i ∩ L j).card) :
      line[ℝ, pos (c i), pos (c j)] ∈ lines := by
    obtain ⟨l, h⟩ := Finset.card_pos.mp hpos
    obtain ⟨⟨hl', hi⟩, _, hj⟩ := (Finset.mem_inter.mp h).imp mem_through.mp mem_through.mp
    rw [line_eq_of_two (hl _ hl') hi hj (hd.1.ne (hcinj.ne hij))]
    exact hl'
  change (∀ i, (L i).card = 5) ∧ _ ∧ lines = _
  refine ⟨?_, ?_, (Finset.eq_of_subset_of_card_le hsub (by omega)).symm⟩
  · intro i
    fin_cases i
    · change (L 0).card = 5; omega
    · change (L 1).card = 5; omega
    · change (L 2).card = 5; omega
  · intro i j hij
    have h0 := pairLine (show (0 : Fin 3) ≠ 1 by decide) (by omega)
    have h1 := pairLine (show (0 : Fin 3) ≠ 2 by decide) (by omega)
    have h2 := pairLine (show (1 : Fin 3) ≠ 2 by decide) (by omega)
    fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact h0
    | exact h1
    | exact h2
    | rw [Set.pair_comm]; first | exact h0 | exact h1 | exact h2

lemma ico_corner_frame {pos : Ico → Plane} (hinj : Function.Injective pos)
    (hCorn : (corners pos).card = 3) :
    ∃ (c : Fin 3 → Ico) (b : AffineBasis (Fin 3) ℝ Plane), Function.Injective c ∧
      (∀ i, b i = pos (c i)) ∧ (∀ v, v ∈ corners pos ↔ ∃ i, c i = v) := by
  classical
  obtain ⟨a, d, e, had, hae, hde, hCorners⟩ := Finset.card_eq_three.mp hCorn
  let c : Fin 3 → Ico := ![a, d, e]
  have ca : a ∈ corners pos := by rw [hCorners]; simp
  have cd : d ∈ corners pos := by rw [hCorners]; simp
  have ce : e ∈ corners pos := by rw [hCorners]; simp
  have hpos : AffineIndependent ℝ (pos ∘ c) := by
    have hnot := corners_not_collinear hinj ca cd ce had hae hde
    rw [show pos ∘ c = ![pos a, pos d, pos e] by funext i; fin_cases i <;> rfl]
    rw [affineIndependent_iff_not_collinear_set]
    intro h
    exact hnot (h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) (hinj.ne had))
  refine ⟨c, ⟨pos ∘ c, hpos, ?_⟩, Function.Injective.of_comp hpos.injective, fun i => rfl, ?_⟩
  · rw [hpos.affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp
  · intro v
    simp [c, hCorners, Fin.exists_fin_succ]
    tauto

lemma coord_on_ray {b : AffineBasis (Fin 3) ℝ Plane} {i j k : Fin 3}
    (hji : j ≠ i) (hki : k ≠ i) {x y : Plane} (hy : y ∈ line[ℝ, b i, x]) :
    b.coord j y * b.coord k x = b.coord j x * b.coord k y := by
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
  rw [AffineMap.apply_lineMap, AffineMap.apply_lineMap]
  simp [AffineMap.lineMap_apply_module, hji, hki]
  ring

lemma coord_zero_on_side {b : AffineBasis (Fin 3) ℝ Plane} {i j k : Fin 3}
    (hji : j ≠ i) (hjk : j ≠ k) {x : Plane} (hx : x ∈ line[ℝ, b i, b k]) : b.coord j x = 0 := by
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  rw [AffineMap.apply_lineMap]
  simp [hji, hjk]

lemma mem_side_of_coord_zero {b : AffineBasis (Fin 3) ℝ Plane} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : Plane} (hx : b.coord j x = 0) :
    x ∈ line[ℝ, b i, b k] := by
  have hsum := b.sum_coord_apply_eq_one x
  have allThree : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → Finset.univ = {i, j, k} := by decide
  have heq := allThree i j k hij hik hjk
  rw [heq] at hsum
  simp [hij, hik, hjk, hx] at hsum
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨b.coord k x, b.ext_elem (fun l => ?_)⟩
  rw [AffineMap.apply_lineMap]
  have hcases : l = i ∨ l = j ∨ l = k := by
    have hl : l ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ l
    simpa [heq] using hl
  classical
  rcases hcases with rfl | rfl | rfl
  · simpa [AffineMap.lineMap_apply_module, hik] using (show 1 - b.coord k x = b.coord l x by linarith)
  · simp [hij.symm, hjk, hx]
  · simp [hik.symm, AffineMap.lineMap_apply_module]

lemma three_fin_cases {i j k l : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    l = i ∨ l = j ∨ l = k := by
  decide +revert

lemma complementary_indices (j : Fin 3) : ∃ i k, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  decide +revert

lemma card_image_le_of_fiber {V X Y : Type} [DecidableEq X] [DecidableEq Y] (s : Finset V)
    (f : V → X) (g : V → Y) (h : ∀ v ∈ s, ∀ w ∈ s, f v = f w → g v = g w) :
    (s.image g).card ≤ (s.image f).card := by
  classical
  let p (a : X) : V → Prop := fun v => v ∈ s ∧ f v = a
  let rep (a : X) : Option V := if ha : ∃ v, p a v then some (Classical.choose ha) else none
  let g' (a : X) := (rep a).map g
  have hsub : (s.image g).image some ⊆ (s.image f).image g' := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    have hex : ∃ w, p (f v) w := ⟨v, hv, rfl⟩
    obtain ⟨hw, hwf⟩ := Classical.choose_spec hex
    exact Finset.mem_image.mpr ⟨f v, Finset.mem_image_of_mem _ hv, by
      simp [g', rep, hex, h _ hw _ hv hwf]⟩
  rw [← Finset.card_image_of_injective _ (Option.some_injective _)]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma five_ratios {V : Type} (s : Finset V) (x y z : V → ℝ)
    (hp : ∀ v ∈ s, 0 < x v ∧ 0 < y v) (hz : ∀ v ∈ s, z v = x v / y v)
    (hPair : Set.InjOn (fun v => (x v, y v)) (s : Set V))
    (hs : s.card = 9) (hx : (open Classical in (s.image x).card ≤ 3))
    (hy : (open Classical in (s.image y).card ≤ 3)) :
    open Classical in 5 ≤ (s.image z).card := by
  classical
  let X := s.image x
  let Y := s.image y
  let P := s.image (fun v => (x v, y v))
  have hsub : P ⊆ X ×ˢ Y := by
    intro q hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hv, Finset.mem_image_of_mem _ hv⟩
  have hP : P.card = 9 := (Finset.card_image_of_injOn hPair).trans hs
  have hProd : (X ×ˢ Y).card = 9 := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_product, hP] at hle
    rw [Finset.card_product]
    exact le_antisymm (Nat.mul_le_mul hx hy) hle
  have hX : X.card = 3 := by
    by_contra! h
    have hlt : X.card ≤ 2 := by change X.card ≤ 3 at hx; omega
    have hh : X.card * Y.card ≤ 6 := Nat.mul_le_mul hlt hy
    rw [Finset.card_product] at hProd
    rw [hProd] at hh
    omega
  have hY : Y.card = 3 := by
    by_contra! h
    have hlt : Y.card ≤ 2 := by change Y.card ≤ 3 at hy; omega
    have hh : X.card * Y.card ≤ 6 := Nat.mul_le_mul hx hlt
    rw [Finset.card_product] at hProd
    rw [hProd] at hh
    omega
  have hfull := Finset.eq_of_subset_of_card_le hsub (by rw [hProd, hP])
  have hRatio (a b : ℝ) (ha : a ∈ X) (hb : b ∈ Y) : a / b ∈ s.image z := by
    have hm : (a,b) ∈ P := hfull ▸ Finset.mem_product.mpr ⟨ha, hb⟩
    obtain ⟨v, hv, h⟩ := Finset.mem_image.mp hm
    have hf : x v = a := congrArg Prod.fst h
    have hg : y v = b := congrArg Prod.snd h
    exact Finset.mem_image.mpr ⟨v, hv, by rw [hz v hv, hf, hg]⟩
  let a : Fin 3 ↪o ℝ := X.orderEmbOfFin hX
  let b : Fin 3 ↪o ℝ := Y.orderEmbOfFin hY
  have ha (i : Fin 3) : a i ∈ X := X.orderEmbOfFin_mem hX i
  have hb (i : Fin 3) : b i ∈ Y := Y.orderEmbOfFin_mem hY i
  have hposX {q : ℝ} (hq : q ∈ X) : 0 < q := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    exact (hp v hv).1
  have hposY {q : ℝ} (hq : q ∈ Y) : 0 < q := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    exact (hp v hv).2
  let values : Fin 5 → ℝ := ![a 0 / b 2, a 1 / b 2, a 2 / b 2, a 2 / b 1, a 2 / b 0]
  have hInj : Function.Injective values := by
    apply StrictMono.injective
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact div_lt_div_of_pos_right (a.strictMono (by decide)) (hposY (hb 2))
    · exact div_lt_div_of_pos_right (a.strictMono (by decide)) (hposY (hb 2))
    · exact div_lt_div_of_pos_left (hposX (ha 2)) (hposY (hb 1)) (b.strictMono (by decide))
    · exact div_lt_div_of_pos_left (hposX (ha 2)) (hposY (hb 0)) (b.strictMono (by decide))
  have hcount : (Finset.univ.image values).card = 5 := by simp [Finset.card_image_of_injective, hInj]
  rw [← hcount]
  refine Finset.card_le_card ?_
  intro q hq
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
  fin_cases i <;> exact hRatio _ _ (ha _) (hb _)

lemma ico_interior_rays {pos : Ico → Plane} (hd : IsPlaneDrawing icosahedralGraph pos)
    {lines : Finset Line} (hl : ∀ l ∈ lines, IsLine l)
    (hc : ∀ v w, icosahedralGraph.Adj v w → ∃ l ∈ lines, pos v ∈ l ∧ pos w ∈ l)
    {c : Fin 3 → Ico} (hinj : Function.Injective c) {b : AffineBasis (Fin 3) ℝ Plane}
    (hb : ∀ i, b i = pos (c i)) (hcorners : ∀ v, v ∈ corners pos ↔ ∃ i, c i = v)
    (hAll : open Classical in lines = ((through pos lines (c 0) ∪ through pos lines (c 1)) ∪
      through pos lines (c 2))) {v : Ico} (hv : v ∉ corners pos) :
    (∀ j, 0 < b.coord j (pos v)) ∧ ∀ i, line[ℝ, b i, pos v] ∈ lines := by
  classical
  have hne (i : Fin 3) : c i ≠ v := fun h => hv ((hcorners v).mpr ⟨i, h⟩)
  have hHull : pos v ∈ convexHull ℝ (Set.range b) := by
    have hEq : Set.range b = pos '' (corners pos : Set Ico) := by
      ext q
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨c i, (hcorners _).mpr ⟨i, rfl⟩, (hb i).symm⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨i, rfl⟩ := (hcorners w).mp hw
        exact ⟨i, hb i⟩
    rw [hEq, hull_corners]
    exact subset_convexHull ℝ _ (Set.mem_range_self _)
  have hcount : 3 ≤ (through pos lines v).card := by
    have h := line_fiber_card hd hl (hc v)
    rw [ico_degree] at h
    omega
  have hCorner {l : Line} (h : l ∈ lines) : ∃ i : Fin 3, pos (c i) ∈ l := by
    rw [hAll, Finset.mem_union, Finset.mem_union] at h
    rcases h with (h | h) | h
    · exact ⟨0, (mem_through.mp h).2⟩
    · exact ⟨1, (mem_through.mp h).2⟩
    · exact ⟨2, (mem_through.mp h).2⟩
  have hRays (l : Line) (h : l ∈ through pos lines v) : ∃ i, line[ℝ, b i, pos v] = l := by
    obtain ⟨hi, hv'⟩ := mem_through.mp h
    obtain ⟨i, hc⟩ := hCorner hi
    refine ⟨i, line_eq_of_two (hl _ hi) ?_ hv' (by rw [hb]; exact hd.1.ne (hne i))⟩
    rwa [hb]
  let R (i : Fin 3) := line[ℝ, b i, pos v]
  have hsub : through pos lines v ⊆ Finset.univ.image R := by
    intro l h
    obtain ⟨i, hi⟩ := hRays l h
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
  have hCard : (Finset.univ.image R).card ≤ 3 := Finset.card_image_le.trans_eq (by simp)
  have hEq := Finset.eq_of_subset_of_card_le hsub (hCard.trans hcount)
  have hInj : Function.Injective R := by
    have hh : (Finset.univ.image R).card = (Finset.univ : Finset (Fin 3)).card := by
      apply le_antisymm Finset.card_image_le
      rw [← hEq]
      simpa using hcount
    simpa using (Finset.card_image_iff.mp hh)
  refine ⟨fun j => ?_, fun i => ?_⟩
  · rw [b.convexHull_eq_nonneg_coord] at hHull
    have hNonneg : 0 ≤ b.coord j (pos v) := hHull j
    by_contra! hn
    have hZero : b.coord j (pos v) = 0 := le_antisymm hn hNonneg
    obtain ⟨i, k, hij, hik, hjk⟩ := complementary_indices j
    have hSide := mem_side_of_coord_zero hij hik hjk hZero
    have sideIsLine : IsLine line[ℝ, b i, b k] := ⟨b i, b k, b.ind.injective.ne hik, rfl⟩
    apply hik (hInj ?_)
    change line[ℝ, b i, pos v] = line[ℝ, b k, pos v]
    have hnv (i : Fin 3) : b i ≠ pos v := by rw [hb]; exact hd.1.ne (hne i)
    rw [line_eq_of_two sideIsLine (left_mem_affineSpan_pair ℝ _ _) hSide (hnv i),
        line_eq_of_two sideIsLine (right_mem_affineSpan_pair ℝ _ _) hSide (hnv k)]
  · exact (mem_through.mp (hEq ▸ Finset.mem_image_of_mem R (Finset.mem_univ i))).1

lemma ray_ratio_count {V : Type} {s : Finset V} {pos : V → Plane} {b : AffineBasis (Fin 3) ℝ Plane}
    {lines : Finset Line} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hCard : (open Classical in (lines.filter fun l => b i ∈ l).card = 5))
    (hSideJ : line[ℝ, b i, b j] ∈ lines) (hSideK : line[ℝ, b i, b k] ∈ lines)
    (hp : ∀ v ∈ s, ∀ t, 0 < b.coord t (pos v))
    (hRay : ∀ v ∈ s, line[ℝ, b i, pos v] ∈ lines) :
    open Classical in (s.image fun v => b.coord j (pos v) / b.coord k (pos v)).card ≤ 3 := by
  classical
  let U := lines.filter fun l => b i ∈ l
  let L := line[ℝ, b i, b j]
  let M := line[ℝ, b i, b k]
  let f (v : V) := line[ℝ, b i, pos v]
  let g (v : V) := b.coord j (pos v) / b.coord k (pos v)
  have hL : L ∈ U := Finset.mem_filter.mpr ⟨hSideJ, left_mem_affineSpan_pair ℝ _ _⟩
  have hM : M ∈ U := Finset.mem_filter.mpr ⟨hSideK, left_mem_affineSpan_pair ℝ _ _⟩
  have hne : M ≠ L := by
    intro e
    have hh : b k ∈ L := e ▸ right_mem_affineSpan_pair ℝ (b i) (b k)
    have h := coord_zero_on_side hik.symm hjk.symm hh
    simp at h
  have hsub : s.image f ⊆ (U.erase L).erase M := by
    intro l hl
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hl
    have hvf : pos v ∈ f v := right_mem_affineSpan_pair ℝ _ _
    have noL : f v ≠ L := fun e => (hp v hv k).ne' (coord_zero_on_side hik.symm hjk.symm (show pos v ∈ L by rwa [← e]))
    have noM : f v ≠ M := fun e => (hp v hv j).ne' (coord_zero_on_side hij.symm hjk (show pos v ∈ M by rwa [← e]))
    exact Finset.mem_erase.mpr ⟨noM, Finset.mem_erase.mpr ⟨noL,
      Finset.mem_filter.mpr ⟨hRay v hv, left_mem_affineSpan_pair ℝ _ _⟩⟩⟩
  have hBound := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, hM⟩), Finset.card_erase_of_mem hL] at hBound
  have hBound' : (s.image f).card ≤ 3 := hBound.trans (by change U.card - 1 - 1 ≤ 3; rw [hCard])
  refine (card_image_le_of_fiber s f g ?_).trans hBound'
  intro v hv w hw h
  have hwl : pos w ∈ f v := h.symm ▸ right_mem_affineSpan_pair ℝ (b i) (pos w)
  have hr := coord_on_ray hij.symm hik.symm hwl
  change b.coord j (pos v) / b.coord k (pos v) = b.coord j (pos w) / b.coord k (pos w)
  exact (div_eq_div_iff (hp v hv k).ne' (hp w hw k).ne').mpr hr.symm

lemma ico_lower {pos : Ico → Plane} (hd : IsPlaneDrawing icosahedralGraph pos)
    {lines : Finset Line} (hl : ∀ l ∈ lines, IsLine l)
    (hc : ∀ v w, icosahedralGraph.Adj v w → ∃ l ∈ lines, pos v ∈ l ∧ pos w ∈ l) :
    13 ≤ lines.card := by
  classical
  by_contra! h₁
  have hL : lines.card ≤ 12 := by omega
  have hCorn := ico_three_corners hd hl hc hL
  obtain ⟨c, b, hinj, hb, hcorn⟩ := ico_corner_frame hd.1 hCorn
  obtain ⟨hCards, hSides, hAll⟩ := ico_pencils hd hl hc hL hinj (fun i => (hcorn _).mpr ⟨i, rfl⟩)
  let s : Finset Ico := Finset.univ \ corners pos
  have hs : s.card = 9 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hCorn]
    decide
  have rayData {v : Ico} (hv : v ∈ s) := ico_interior_rays hd hl hc hinj hb hcorn hAll (Finset.mem_sdiff.mp hv).2
  have hCards' (i : Fin 3) : (lines.filter fun l => b i ∈ l).card = 5 := by
    rw [hb]
    exact hCards i
  have hSides' (i j : Fin 3) (hij : i ≠ j) : line[ℝ, b i, b j] ∈ lines := by
    simpa only [hb] using hSides i j hij
  have allRatios {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      (s.image fun v => b.coord j (pos v) / b.coord k (pos v)).card ≤ 3 :=
    ray_ratio_count hij hik hjk (hCards' i) (hSides' i j hij) (hSides' i k hik)
      (fun _ hv => (rayData hv).1) (fun _ hv => (rayData hv).2 i)
  let X (v : Ico) := b.coord 0 (pos v) / b.coord 2 (pos v)
  let Y (v : Ico) := b.coord 1 (pos v) / b.coord 2 (pos v)
  let Z (v : Ico) := b.coord 0 (pos v) / b.coord 1 (pos v)
  have hX : (s.image X).card ≤ 3 := allRatios (i := 1) (by decide) (by decide) (by decide)
  have hY : (s.image Y).card ≤ 3 := allRatios (i := 0) (by decide) (by decide) (by decide)
  have hZ : (s.image Z).card ≤ 3 := allRatios (i := 2) (by decide) (by decide) (by decide)
  have hP (v : Ico) (hv : v ∈ s) : 0 < X v ∧ 0 < Y v :=
    ⟨div_pos ((rayData hv).1 0) ((rayData hv).1 2), div_pos ((rayData hv).1 1) ((rayData hv).1 2)⟩
  have hEq (v : Ico) (hv : v ∈ s) : Z v = X v / Y v := by
    dsimp [Z, X, Y]
    field_simp [((rayData hv).1 1).ne', ((rayData hv).1 2).ne']
  have hInj : Set.InjOn (fun v => (X v, Y v)) (s : Set Ico) := by
    intro v hv w hw h
    have hV := b.sum_coord_apply_eq_one (pos v)
    have hW := b.sum_coord_apply_eq_one (pos w)
    simp only [Fin.sum_univ_three] at hV hW
    have h0 : X v = X w := congrArg Prod.fst h
    have h1 : Y v = Y w := congrArg Prod.snd h
    have hv2 := (rayData hv).1 2
    have hw2 := (rayData hw).1 2
    have h0' := (div_eq_div_iff hv2.ne' hw2.ne').mp h0
    have h1' := (div_eq_div_iff hv2.ne' hw2.ne').mp h1
    have h2 : b.coord 2 (pos v) = b.coord 2 (pos w) := by
      nlinarith [congrArg (· * b.coord 2 (pos w)) hV, congrArg (· * b.coord 2 (pos v)) hW]
    have hProd (j : Fin 3) (hj : b.coord j (pos v) * b.coord 2 (pos w) =
        b.coord j (pos w) * b.coord 2 (pos v)) : b.coord j (pos v) = b.coord j (pos w) := by
      rw [h2] at hj
      exact (mul_left_inj' hw2.ne').mp hj
    apply hd.1 (b.ext_elem ?_)
    intro j
    fin_cases j
    · exact hProd 0 h0'
    · exact hProd 1 h1'
    · exact h2
  have hFive := five_ratios s X Y Z hP hEq hInj hs hX hY
  exact (by decide : ¬ 5 ≤ 3) (hFive.trans hZ)

end OMA.X_mo_302928

namespace OMA.X_mo_302928

open OMA.S_mo_302928
open scoped Affine

noncomputable def orient (a b x : Plane) : ℝ :=
  (b.ofLp 0 - a.ofLp 0) * (x.ofLp 1 - a.ofLp 1) -
    (b.ofLp 1 - a.ofLp 1) * (x.ofLp 0 - a.ofLp 0)

lemma orient_rotate (a b c : Plane) : orient a b c = orient b c a := by
  unfold orient
  ring

lemma orient_swap (a b c : Plane) : orient b a c = - orient a b c := by
  unfold orient
  ring

@[simp] lemma orient_left (a b : Plane) : orient a b a = 0 := by simp [orient]
@[simp] lemma orient_right (a b : Plane) : orient a b b = 0 := by unfold orient; ring

lemma orient_lineMap (a b x y : Plane) (r : ℝ) :
    orient a b (AffineMap.lineMap x y r) = (1 - r) * orient a b x + r * orient a b y := by
  unfold orient
  rw [AffineMap.lineMap_apply_module]
  change (_ - _) * ((1 - r) * x.ofLp 1 + r * y.ofLp 1 - _) -
     (_ - _) * ((1 - r) * x.ofLp 0 + r * y.ofLp 0 - _) = _
  ring

lemma continuous_orient (a b : Plane) : Continuous (orient a b) := by
  unfold orient
  fun_prop

lemma mem_line_iff_orient {a b x : Plane} (h : a ≠ b) :
    x ∈ line[ℝ, a, b] ↔ orient a b x = 0 := by
  constructor
  · intro hx
    obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
    rw [orient_lineMap]
    simp
  · intro hx
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    have hp : b.ofLp 0 ≠ a.ofLp 0 ∨ b.ofLp 1 ≠ a.ofLp 1 := by
      by_contra! hh
      apply h
      apply WithLp.ofLp_injective
      funext i
      fin_cases i
      · exact hh.1.symm
      · exact hh.2.symm
    obtain h0 | h1 := hp
    · refine ⟨(x.ofLp 0 - a.ofLp 0) / (b.ofLp 0 - a.ofLp 0), ?_⟩
      rw [AffineMap.lineMap_apply_module']
      apply WithLp.ofLp_injective
      funext i
      fin_cases i
      · change (x.ofLp 0 - a.ofLp 0) / (b.ofLp 0 - a.ofLp 0) * (b.ofLp 0 - a.ofLp 0) + a.ofLp 0 = x.ofLp 0
        field_simp
        ring
      · change (x.ofLp 0 - a.ofLp 0) / (b.ofLp 0 - a.ofLp 0) * (b.ofLp 1 - a.ofLp 1) + a.ofLp 1 = x.ofLp 1
        unfold orient at hx
        field_simp
        linear_combination -hx
    · refine ⟨(x.ofLp 1 - a.ofLp 1) / (b.ofLp 1 - a.ofLp 1), ?_⟩
      rw [AffineMap.lineMap_apply_module']
      apply WithLp.ofLp_injective
      funext i
      fin_cases i
      · change (x.ofLp 1 - a.ofLp 1) / (b.ofLp 1 - a.ofLp 1) * (b.ofLp 0 - a.ofLp 0) + a.ofLp 0 = x.ofLp 0
        unfold orient at hx
        field_simp
        linear_combination hx
      · change (x.ofLp 1 - a.ofLp 1) / (b.ofLp 1 - a.ofLp 1) * (b.ofLp 1 - a.ofLp 1) + a.ofLp 1 = x.ofLp 1
        field_simp
        ring

noncomputable def tri (a b c : Plane) : Set Plane :=
  {x | 0 ≤ orient a b x ∧ 0 ≤ orient b c x ∧ 0 ≤ orient c a x}

lemma tri_closed (a b c : Plane) : IsClosed (tri a b c) := by
  exact (isClosed_le continuous_const (continuous_orient a b)).inter
    ((isClosed_le continuous_const (continuous_orient b c)).inter
      (isClosed_le continuous_const (continuous_orient c a)))

lemma in_interior_tri {a b c x : Plane} (h₁ : 0 < orient a b x) (h₂ : 0 < orient b c x)
    (h₃ : 0 < orient c a x) : x ∈ interior (tri a b c) := by
  let S := {p : Plane | 0 < orient a b p} ∩ ({p : Plane | 0 < orient b c p} ∩ {p : Plane | 0 < orient c a p})
  have hopen : IsOpen S := (isOpen_lt continuous_const (continuous_orient a b)).inter
    ((isOpen_lt continuous_const (continuous_orient b c)).inter
      (isOpen_lt continuous_const (continuous_orient c a)))
  exact interior_maximal (show S ⊆ tri a b c from fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩) hopen ⟨h₁, h₂, h₃⟩

lemma tri_cyclic (a b c : Plane) : tri a b c = tri b c a := by
  ext x
  change _ ∧ _ ∧ _ ↔ _ ∧ _ ∧ _
  tauto

lemma orient_ne_left {a b c : Plane} (h : 0 < orient a b c) : a ≠ b := by
  rintro rfl
  simpa [orient] using h

lemma edge_of_tri {a b c x : Plane} (h : 0 < orient a b c) (hx : x ∈ tri a b c)
    (h0 : orient a b x = 0) : x ∈ segment ℝ a b := by
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ((mem_line_iff_orient (orient_ne_left h)).mpr h0)
  rw [segment_eq_image_lineMap]
  refine ⟨r, ?_, rfl⟩
  obtain ⟨_, h₁, h₂⟩ := hx
  rw [orient_lineMap, orient_left, mul_zero, add_zero, ← orient_rotate a b c] at h₁
  rw [orient_lineMap, orient_right, mul_zero, zero_add, orient_rotate c a b] at h₂
  exact ⟨nonneg_of_mul_nonneg_left h₂ h, sub_nonneg.mp (nonneg_of_mul_nonneg_left h₁ h)⟩

lemma frontier_tri {a b c : Plane} (h : 0 < orient a b c) :
    frontier (tri a b c) ⊆ segment ℝ a b ∪ (segment ℝ b c ∪ segment ℝ c a) := by
  intro x hx
  rw [frontier, (tri_closed _ _ _).closure_eq] at hx
  obtain ⟨hm, hnot⟩ := hx
  have ⟨h₁, h₂, h₃⟩ := hm
  rcases h₁.eq_or_lt with h₁ | h₁
  · exact Or.inl (edge_of_tri h hm h₁.symm)
  rcases h₂.eq_or_lt with h₂ | h₂
  · exact Or.inr (Or.inl (edge_of_tri (orient_rotate a b c ▸ h) (tri_cyclic a b c ▸ hm) h₂.symm))
  rcases h₃.eq_or_lt with h₃ | h₃
  · have hh := orient_rotate a b c ▸ h
    exact Or.inr (Or.inr (edge_of_tri (orient_rotate b c a ▸ hh)
      (tri_cyclic b c a ▸ (tri_cyclic a b c ▸ hm)) h₃.symm))
  exact False.elim (hnot (in_interior_tri h₁ h₂ h₃))

lemma strict_sides_at_edge {a b c x : Plane} (h : 0 < orient a b c)
    (hx : x ∈ openSegment ℝ a b) : 0 < orient b c x ∧ 0 < orient c a x := by
  rw [openSegment_eq_image_lineMap] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  rw [orient_lineMap, orient_lineMap, orient_left, orient_right, mul_zero, mul_zero, add_zero, zero_add,
    orient_rotate c a b, ← orient_rotate a b c]
  exact ⟨mul_pos (sub_pos.mpr hr.2) h, mul_pos hr.1 h⟩

lemma inner_diagonal {a b c d x : Plane} (h₁ : 0 < orient a b c) (h₂ : 0 < orient a c d)
    (hx : x ∈ openSegment ℝ a c) : x ∈ interior (tri a b c ∪ tri a c d) := by
  let S := {p | 0 < orient a b p} ∩
    ({p | 0 < orient b c p} ∩ ({p | 0 < orient c d p} ∩ {p : Plane | 0 < orient d a p}))
  have hS : IsOpen S := (isOpen_lt continuous_const (continuous_orient a b)).inter
    ((isOpen_lt continuous_const (continuous_orient b c)).inter
      ((isOpen_lt continuous_const (continuous_orient c d)).inter
        (isOpen_lt continuous_const (continuous_orient d a))))
  have hsub : S ⊆ tri a b c ∪ tri a c d := by
    intro p hp
    by_cases h : 0 ≤ orient a c p
    · exact Or.inr ⟨h, hp.2.2.1.le, hp.2.2.2.le⟩
    · exact Or.inl ⟨hp.1.le, hp.2.1.le, by rw [orient_swap]; exact neg_nonneg.mpr (le_of_not_ge h)⟩
  have hl := strict_sides_at_edge h₂ hx
  have hh : 0 < orient c a b := by rwa [orient_rotate c a b]
  have hr := strict_sides_at_edge hh (by rwa [openSegment_symm])
  exact interior_maximal hsub hS ⟨hr.1, hr.2, hl.1, hl.2⟩

lemma segment_cases {a b x : Plane} (hx : x ∈ segment ℝ a b) :
    x = a ∨ x = b ∨ x ∈ openSegment ℝ a b := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  rcases eq_or_lt_of_le hr.1 with rfl | hr₀
  · exact Or.inl (AffineMap.lineMap_apply_zero _ _)
  rcases eq_or_lt_of_le hr.2 with rfl | hr₁
  · exact Or.inr (Or.inl (AffineMap.lineMap_apply_one _ _))
  exact Or.inr (Or.inr (by rw [openSegment_eq_image_lineMap]; exact ⟨r, ⟨hr₀, hr₁⟩, rfl⟩))

lemma frontier_quad {a b c d : Plane} (h₁ : 0 < orient a b c) (h₂ : 0 < orient a c d) :
    frontier (tri a b c ∪ tri a c d) ⊆
      segment ℝ a b ∪ (segment ℝ b c ∪ (segment ℝ c d ∪ segment ℝ d a)) := by
  intro x hx
  have hin : x ∉ interior (tri a b c ∪ tri a c d) := hx.2
  have diag {x : Plane} (hin : x ∉ interior (tri a b c ∪ tri a c d)) (h : x ∈ segment ℝ a c) :
      x ∈ segment ℝ a b ∪ (segment ℝ b c ∪ (segment ℝ c d ∪ segment ℝ d a)) := by
    rcases segment_cases h with rfl | rfl | ho
    · exact Or.inl (left_mem_segment ℝ _ _)
    · exact Or.inr (Or.inl (right_mem_segment ℝ _ _))
    · exact False.elim (hin (inner_diagonal h₁ h₂ ho))
  rcases frontier_union_subset _ _ hx with h | h
  · rcases frontier_tri h₁ h.1 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact diag hin (by rwa [segment_symm])
  · rcases frontier_tri h₂ h.2 with h | h | h
    · exact diag hin h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

lemma orient_add (a b c d : Plane) :
    orient a b d + orient b c d + orient c a d = orient a b c := by
  unfold orient
  ring

lemma tri_in_hull {a b c x : Plane} (h : 0 < orient a b c) (hx : x ∈ tri a b c) :
    x ∈ convexHull ℝ ({a, b, c} : Set Plane) := by
  have hsum := orient_add a b c x
  let A := orient b c x / orient a b c
  let B := orient c a x / orient a b c
  let C := orient a b x / orient a b c
  have hA : 0 ≤ A := div_nonneg hx.2.1 h.le
  have hB : 0 ≤ B := div_nonneg hx.2.2 h.le
  have hC : 0 ≤ C := div_nonneg hx.1 h.le
  have hsum' : A + B + C = 1 := by dsimp [A, B, C]; field_simp; linarith
  have heq : A • a + B • b + C • c = x := by
    apply WithLp.ofLp_injective
    funext i
    change A * a.ofLp i + B * b.ofLp i + C * c.ofLp i = x.ofLp i
    fin_cases i <;> dsimp [A, B, C] <;> field_simp [h.ne'] <;> unfold orient <;> ring
  let f : Fin 3 → Plane := ![a,b,c]
  let w : Fin 3 → ℝ := ![A,B,C]
  rw [← heq, show A • a + B • b + C • c = ∑ i, w i • f i by simp [f, w, Fin.sum_univ_three, add_assoc]]
  apply (convex_convexHull ℝ _).sum_mem
  · intro i _
    fin_cases i <;> assumption
  · simpa [w, Fin.sum_univ_three, add_assoc] using hsum'
  · intro i _
    apply subset_convexHull
    fin_cases i <;> simp [f]

lemma weak_positive_half (a b : Plane) : Convex ℝ {x | 0 ≤ orient a b x} := by
  intro x hx y hy r s hr hs hsum
  change 0 ≤ orient a b (r • x + s • y)
  rw [← show AffineMap.lineMap x y s = r • x + s • y by
    rw [AffineMap.lineMap_apply_module, show 1 - s = r by linarith], orient_lineMap]
  exact add_nonneg (mul_nonneg (by linarith) hx) (mul_nonneg hs hy)

lemma open_segment_to_interior {a b c x y : Plane} (h : 0 < orient a b c)
    (hx : x ∈ openSegment ℝ a b) (hy : 0 < orient a b y) :
    ∃ z ∈ openSegment ℝ x y, z ∈ interior (tri a b c) := by
  have hx0 : orient a b x = 0 := by
    rw [openSegment_eq_image_lineMap] at hx
    obtain ⟨r, _, rfl⟩ := hx
    simp [orient_lineMap]
  have ⟨hxb, hxc⟩ := strict_sides_at_edge h hx
  let f (r : ℝ) := AffineMap.lineMap x y r
  have hf : Continuous f := by dsimp [f]; rw [show (⇑(AffineMap.lineMap x y) : ℝ → Plane) = fun r => r • (y-x) + x by
    funext r; exact AffineMap.lineMap_apply_module' _ _ _]; fun_prop
  have h_open : IsOpen {r : ℝ | 0 < orient b c (f r) ∧ 0 < orient c a (f r)} :=
    (isOpen_lt continuous_const ((continuous_orient b c).comp hf)).inter
      (isOpen_lt continuous_const ((continuous_orient c a).comp hf))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp h_open 0 (by simpa [f] using And.intro hxb hxc)
  obtain ⟨r, hr, hlt⟩ := exists_between (lt_min hε zero_lt_one)
  have hr1 := hlt.trans_le (min_le_right ε 1)
  have hrr := hball (show r ∈ Metric.ball 0 ε by simpa [Real.dist_eq, abs_of_pos hr] using hlt.trans_le (min_le_left ε 1))
  refine ⟨f r, ?_, ?_⟩
  · rw [openSegment_eq_image_lineMap]
    exact ⟨r, ⟨hr, hr1⟩, rfl⟩
  · apply in_interior_tri _ hrr.1 hrr.2
    simpa [f, orient_lineMap, hx0] using mul_pos hr hy

lemma inside_of_frontier_free {D H : Set Plane} (hD : IsClosed D) (hH : IsPreconnected H)
    (hDis : Disjoint H (frontier D)) (hIn : (H ∩ interior D).Nonempty) : H ⊆ interior D := by
  have hsub : H ⊆ interior D ∪ Dᶜ := by
    intro x hx
    by_cases hi : x ∈ interior D
    · exact Or.inl hi
    · refine Or.inr ?_
      intro hd
      have he : x ∈ frontier D := by rw [frontier, hD.closure_eq]; exact ⟨hd, hi⟩
      exact Set.disjoint_left.mp hDis hx he
  rcases hH.subset_or_subset isOpen_interior hD.isOpen_compl
      (Set.disjoint_left.mpr fun x hx hy => hy (interior_subset hx)) hsub with hin | hout
  · exact hin
  · obtain ⟨x, hx, hx'⟩ := hIn
    exact False.elim (hout hx (interior_subset hx'))

lemma segment_disjoint_of_graph {V : Type} {G : SimpleGraph V} {pos : V → Plane}
    (hd : IsPlaneDrawing G pos) {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Disjoint (segment ℝ (pos a) (pos b)) (segment ℝ (pos c) (pos d)) := by
  refine Set.disjoint_left.mpr ?_
  intro z hz hz'
  rcases segment_cases hz with rfl | rfl | hz <;> rcases segment_cases hz' with h | h | h
  · exact hac (hd.1 h)
  · exact had (hd.1 h)
  · exact hd.2.1 _ _ hcd _ h
  · exact hbc (hd.1 h)
  · exact hbd (hd.1 h)
  · exact hd.2.1 _ _ hcd _ h
  · exact hd.2.1 _ _ hab _ (h ▸ hz)
  · exact hd.2.1 _ _ hab _ (h ▸ hz)
  · exact Set.disjoint_left.mp (hd.2.2 _ _ _ _ hab hcd (by simp [Sym2.eq, hac, had])) hz h

lemma halfopen_segment_disjoint_of_graph {V : Type} {G : SimpleGraph V} {pos : V → Plane}
    (hd : IsPlaneDrawing G pos) {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hbc : b ≠ c) (hbd : b ≠ d) :
    Disjoint (AffineMap.lineMap (pos a) (pos b) '' Set.Ioc (0 : ℝ) 1)
      (segment ℝ (pos c) (pos d)) := by
  refine Set.disjoint_left.mpr ?_
  rintro z ⟨r, hr, rfl⟩ hz'
  rcases eq_or_lt_of_le hr.2 with rfl | hr₁
  · rw [AffineMap.lineMap_apply_one] at hz'
    rcases segment_cases hz' with h | h | h
    · exact hbc (hd.1 h)
    · exact hbd (hd.1 h)
    · exact hd.2.1 _ _ hcd _ h
  · have hz : AffineMap.lineMap (pos a) (pos b) r ∈ openSegment ℝ (pos a) (pos b) :=
      by rw [openSegment_eq_image_lineMap]; exact ⟨r, ⟨hr.1, hr₁⟩, rfl⟩
    rcases segment_cases hz' with h | h | h
    · exact hd.2.1 _ _ hab _ (h ▸ hz)
    · exact hd.2.1 _ _ hab _ (h ▸ hz)
    · exact Set.disjoint_left.mp (hd.2.2 _ _ _ _ hab hcd (by simp [Sym2.eq, hbc, hbd])) hz h

end OMA.X_mo_302928
namespace OMA.X_mo_302928

open OMA.S_mo_302928
open scoped Affine

lemma support_from_corners {V : Type} [Fintype V] (pos : V → Plane) (a b : Plane)
    (h : ∀ v ∈ corners pos, 0 ≤ orient a b (pos v)) (v : V) : 0 ≤ orient a b (pos v) := by
  have hsub : pos '' (corners pos : Set V) ⊆ {x | 0 ≤ orient a b x} := by
    rintro _ ⟨u, hu, rfl⟩
    exact h u hu
  apply (convexHull_min hsub (weak_positive_half a b))
  rw [hull_corners]
  exact subset_convexHull ℝ _ (Set.mem_range_self _)

lemma corners_orient_ne {V : Type} [Fintype V] {pos : V → Plane}
    (hinj : Function.Injective pos) {a b c : V} (ha : a ∈ corners pos) (hb : b ∈ corners pos)
    (hc : c ∈ corners pos) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    orient (pos a) (pos b) (pos c) ≠ 0 := by
  intro h
  exact corners_not_collinear hinj ha hb hc hab hac hbc ((mem_line_iff_orient (hinj.ne hab)).mpr h)

lemma four_corners_side {V : Type} [Fintype V] {pos : V → Plane}
    (hinj : Function.Injective pos) {a b c d : V} (ha : a ∈ corners pos)
    (hab : a ≠ b) (h₀ : 0 < orient (pos a) (pos b) (pos c))
    (h₁ : orient (pos a) (pos b) (pos d) < 0) (h₂ : orient (pos c) (pos a) (pos d) < 0) : False := by
  have hs := orient_add (pos a) (pos b) (pos c) (pos d)
  have hTri : 0 < orient (pos b) (pos c) (pos d) := by linarith
  have hm : pos a ∈ tri (pos b) (pos c) (pos d) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← orient_rotate (pos a) (pos b) (pos c)]
      exact h₀.le
    · rw [← orient_rotate (pos a) (pos c) (pos d), orient_swap]
      exact neg_nonneg.mpr h₂.le
    · rw [← orient_rotate (pos a) (pos d) (pos b), orient_rotate (pos a) (pos d) (pos b),
        orient_swap (pos b) (pos d) (pos a), ← orient_rotate (pos a) (pos b) (pos d)]
      exact neg_nonneg.mpr h₁.le
  have hh := tri_in_hull hTri hm
  have hsub : ({pos b, pos c, pos d} : Set Plane) ⊆ convexHull ℝ (Set.range pos) \ {pos a} := by
    intro p hp
    rcases (by simpa using hp : p = pos b ∨ p = pos c ∨ p = pos d) with rfl | rfl | rfl
    · exact ⟨subset_convexHull ℝ _ (Set.mem_range_self _), hinj.ne hab.symm⟩
    · refine ⟨subset_convexHull ℝ _ (Set.mem_range_self _), ?_⟩
      intro he
      change pos c = pos a at he
      simp [he] at h₀
    · refine ⟨subset_convexHull ℝ _ (Set.mem_range_self _), ?_⟩
      intro he
      change pos d = pos a at he
      simp [he] at h₁
  have hex := (convex_convexHull ℝ (Set.range pos)).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp (mem_corners.mp ha)
  exact hex.2 (convexHull_mono hsub hh)

lemma dod_supporting_line {pos : Dod → Plane} (hd : IsPlaneDrawing dodecahedralGraph pos)
    {lines : Finset Line} (hl : ∀ l ∈ lines, IsLine l)
    (hc : ∀ v w, dodecahedralGraph.Adj v w → ∃ l ∈ lines, pos v ∈ l ∧ pos w ∈ l)
    (hL : lines.card ≤ 8) :
    ∃ a b, a ∈ corners pos ∧ b ∈ corners pos ∧ a ≠ b ∧ line[ℝ, pos a, pos b] ∈ lines ∧
      ∀ v, 0 ≤ orient (pos a) (pos b) (pos v) := by
  classical
  by_contra! hn
  have hT (a : Dod) (ha : a ∈ corners pos) : 3 ≤ (through pos lines a).card := by
    rw [← dod_degree a]
    exact line_count_at_extreme hd hl (hc a) (mem_corners.mp ha)
  have hOr {a b : Dod} (ha : a ∈ corners pos) (hb : b ∈ corners pos) (hab : a ≠ b)
      (h : ∀ v ∈ corners pos, 0 ≤ orient (pos a) (pos b) (pos v)) :
      Disjoint (through pos lines a) (through pos lines b) := by
    apply Finset.disjoint_left.mpr
    intro l hla hlb
    obtain ⟨hli, hla⟩ := mem_through.mp hla
    obtain ⟨_, hlb⟩ := mem_through.mp hlb
    have hel := line_eq_of_two (hl _ hli) hla hlb (hd.1.ne hab)
    obtain ⟨v, hv⟩ := hn a b ha hb hab (hel ▸ hli)
    exact (not_lt_of_ge (support_from_corners pos _ _ h _)) hv
  have hThree (a b c : Dod) (ha : a ∈ corners pos) (hb : b ∈ corners pos) (hc' : c ∈ corners pos)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (he : corners pos = {a,b,c})
      (hpos : 0 < orient (pos a) (pos b) (pos c)) : False := by
    have hD₁ := hOr ha hb hab (by intro x hx; simp [he] at hx; rcases hx with rfl | rfl | rfl <;> simp [hpos.le])
    have hD₂ := hOr hb hc' hbc (by
      intro x hx
      simp [he] at hx
      rcases hx with rfl | rfl | rfl
      · exact (orient_rotate _ _ _ ▸ hpos).le
      · simp
      · simp)
    have hD₃ := hOr hc' ha hac.symm (by
      intro x hx
      simp [he] at hx
      rcases hx with rfl | rfl | rfl
      · simp
      · rw [orient_rotate]
        exact hpos.le
      · simp)
    let L := through pos lines
    have hU : ((L a ∪ L b) ∪ L c).card ≤ 8 := (Finset.card_le_card
      (Finset.union_subset (Finset.union_subset (through_subset _ _ _) (through_subset _ _ _))
        (through_subset _ _ _))).trans hL
    have hD : Disjoint (L a ∪ L b) (L c) := Finset.disjoint_union_left.mpr ⟨hD₃.symm, hD₂⟩
    rw [Finset.card_union_of_disjoint hD, Finset.card_union_of_disjoint hD₁] at hU
    change (L a).card + (L b).card + (L c).card ≤ 8 at hU
    have ha' : 3 ≤ (L a).card := hT _ ha
    have hb' : 3 ≤ (L b).card := hT _ hb
    have hc'' : 3 ≤ (L c).card := hT _ hc'
    omega
  have hFour (a b c d : Dod) (ha : a ∈ corners pos) (hb : b ∈ corners pos)
      (hc' : c ∈ corners pos) (hd' : d ∈ corners pos) (hab : a ≠ b) (hac : a ≠ c)
      (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
      (he : corners pos = {a,b,c,d})
      (hpos : 0 < orient (pos a) (pos b) (pos c))
      (hn1 : orient (pos a) (pos b) (pos d) < 0) : False := by
    have hp2 : 0 < orient (pos b) (pos c) (pos d) := by
      rcases lt_or_gt_of_ne (corners_orient_ne hd.1 hb hc' hd' hbc hbd hcd) with hn | hh
      · have ho : 0 < orient (pos b) (pos c) (pos a) := orient_rotate _ _ _ ▸ hpos
        have ho' : orient (pos a) (pos b) (pos d) < 0 := hn1
        exact False.elim (four_corners_side hd.1 hb hbc ho hn ho')
      · exact hh
    have hp3 : 0 < orient (pos c) (pos a) (pos d) := by
      rcases lt_or_gt_of_ne (corners_orient_ne hd.1 hc' ha hd' hac.symm hcd had) with hn | hh
      · exact False.elim (four_corners_side hd.1 ha hab hpos hn1 hn)
      · exact hh
    have hCA := hOr hc' ha hac.symm (by
      intro x hx
      simp [he] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp
      · rw [orient_rotate]; exact hpos.le
      · simp
      · exact hp3.le)
    have hBC := hOr hb hc' hbc (by
      intro x hx
      simp [he] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [← orient_rotate]; exact hpos.le
      · simp
      · simp
      · exact hp2.le)
    have hAD := hOr ha hd' had (by
      intro x hx
      simp [he] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp
      · unfold orient at hn1 ⊢; nlinarith only [hn1]
      · rw [← orient_rotate]; exact hp3.le
      · simp)
    have hDB := hOr hd' hb hbd.symm (by
      intro x hx
      simp [he] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · unfold orient at hn1 ⊢; nlinarith only [hn1]
      · simp
      · rw [orient_rotate]; exact hp2.le
      · simp)
    let L := through pos lines
    have hD : Disjoint (L a ∪ L b) (L c ∪ L d) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hCA.symm, hAD⟩,
        Finset.disjoint_union_right.mpr ⟨hBC, hDB.symm⟩⟩
    have hSub : (L a ∪ L b) ∪ (L c ∪ L d) ⊆ lines :=
      Finset.union_subset (Finset.union_subset (through_subset _ _ _) (through_subset _ _ _))
        (Finset.union_subset (through_subset _ _ _) (through_subset _ _ _))
    have hU := (Finset.card_le_card hSub).trans hL
    rw [Finset.card_union_of_disjoint hD] at hU
    have hU₁ := Finset.card_union_add_card_inter (L a) (L b)
    have hU₂ := Finset.card_union_add_card_inter (L c) (L d)
    have hi₁ : (L a ∩ L b).card ≤ 1 := at_most_one_line_through_two hd.1 hl hab
    have hi₂ : (L c ∩ L d).card ≤ 1 := at_most_one_line_through_two hd.1 hl hcd
    have hTa : 3 ≤ (L a).card := hT _ ha
    have hTb : 3 ≤ (L b).card := hT _ hb
    have hTc : 3 ≤ (L c).card := hT _ hc'
    have hTd : 3 ≤ (L d).card := hT _ hd'
    omega
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ :=
    three_neighbors (G := dodecahedralGraph) (Sum.inl 0) (by rw [dod_degree])
  have hMin := at_least_three_corners hd hx hy hz hxy hxz hyz
  have hMax := dod_at_most_four_corners hd hl hc hL
  rcases (by omega : (corners pos).card = 3 ∨ (corners pos).card = 4) with h3 | h4
  · obtain ⟨a, b, c, hab, hac, hbc, hEq⟩ := Finset.card_eq_three.mp h3
    have ha : a ∈ corners pos := by simp [hEq]
    have hb : b ∈ corners pos := by simp [hEq]
    have hc : c ∈ corners pos := by simp [hEq]
    rcases lt_or_gt_of_ne (corners_orient_ne hd.1 ha hb hc hab hac hbc) with hn | hp
    · exact hThree b a c hb ha hc hab.symm hbc hac (by ext v; simp [hEq]; tauto)
        (by rw [orient_swap]; exact neg_pos.mpr hn)
    · exact hThree a b c ha hb hc hab hac hbc hEq hp
  · obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,hEq⟩ := Finset.card_eq_four.mp h4
    have ha : a ∈ corners pos := by simp [hEq]
    have hb : b ∈ corners pos := by simp [hEq]
    have hc : c ∈ corners pos := by simp [hEq]
    have hd' : d ∈ corners pos := by simp [hEq]
    have hReorder (a b c d : Dod) (ha : a ∈ corners pos) (hb : b ∈ corners pos)
        (hc : c ∈ corners pos) (hd' : d ∈ corners pos) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
        (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (he : corners pos = {a,b,c,d})
        (hpos : 0 < orient (pos a) (pos b) (pos c)) : False := by
      have h1 := corners_orient_ne hd.1 ha hb hd' hab had hbd
      have h2 := corners_orient_ne hd.1 hb hc hd' hbc hbd hcd
      have h3 := corners_orient_ne hd.1 hc ha hd' hac.symm hcd had
      rcases lt_or_gt_of_ne h1 with h1n | h1p
      · exact hFour a b c d ha hb hc hd' hab hac had hbc hbd hcd he hpos h1n
      rcases lt_or_gt_of_ne h2 with h2n | h2p
      · exact hFour b c a d hb hc ha hd' hbc hab.symm hbd hac.symm hcd had
          (by ext v; simp [he]; tauto) (orient_rotate _ _ _ ▸ hpos) h2n
      rcases lt_or_gt_of_ne h3 with h3n | h3p
      · exact hFour c a b d hc ha hb hd' hac.symm hbc.symm hcd hab had hbd
          (by ext v; simp [he]; tauto) (by rw [orient_rotate]; exact hpos) h3n
      have h : pos d ∈ tri (pos a) (pos b) (pos c) := ⟨h1p.le, h2p.le, h3p.le⟩
      have hsub : ({pos a, pos b, pos c} : Set Plane) ⊆ convexHull ℝ (Set.range pos) \ {pos d} := by
        intro p hp
        rcases (by simpa using hp : p = pos a ∨ p = pos b ∨ p = pos c) with rfl | rfl | rfl
        · exact ⟨subset_convexHull ℝ _ (Set.mem_range_self _), hd.1.ne had⟩
        · exact ⟨subset_convexHull ℝ _ (Set.mem_range_self _), hd.1.ne hbd⟩
        · exact ⟨subset_convexHull ℝ _ (Set.mem_range_self _), hd.1.ne hcd⟩
      exact ((convex_convexHull ℝ (Set.range pos)).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp
        (mem_corners.mp hd')).2 (convexHull_mono hsub (tri_in_hull hpos h))
    rcases lt_or_gt_of_ne (corners_orient_ne hd.1 ha hb hc hab hac hbc) with hn | hp
    · exact hReorder b a c d hb ha hc hd' hab.symm hbc hbd hac had hcd
        (by ext v; simp [hEq]; tauto) (by rw [orient_swap]; exact neg_pos.mpr hn)
    · exact hReorder a b c d ha hb hc hd' hab hac had hbc hbd hcd hEq hp

end OMA.X_mo_302928
namespace OMA.X_mo_302928

open OMA.S_mo_302928
open scoped Affine

lemma through_sdiff {V : Type} (pos : V → Plane) (lines removed : Finset Line) (v : V) :
    open Classical in through pos (lines \ removed) v = through pos lines v \ removed := by
  classical
  ext l
  simp only [mem_through, Finset.mem_sdiff]
  tauto

lemma dod_at_least_two {pos : Dod → Plane} (hd : IsPlaneDrawing dodecahedralGraph pos)
    {lines : Finset Line} (hl : ∀ l ∈ lines, IsLine l)
    (hc : ∀ v w, dodecahedralGraph.Adj v w → ∃ l ∈ lines, pos v ∈ l ∧ pos w ∈ l)
    (v : Dod) : 2 ≤ (through pos lines v).card := by
  have h := line_fiber_card hd hl (hc v)
  rw [dod_degree] at h
  omega

lemma corner_count_dod {pos : Dod → Plane} (hd : IsPlaneDrawing dodecahedralGraph pos)
    {lines : Finset Line} (hl : ∀ l ∈ lines, IsLine l)
    (hc : ∀ v w, dodecahedralGraph.Adj v w → ∃ l ∈ lines, pos v ∈ l ∧ pos w ∈ l)
    {v : Dod} (hv : v ∈ corners pos) : 3 ≤ (through pos lines v).card := by
  rw [← dod_degree v]
  exact line_count_at_extreme hd hl (hc v) (mem_corners.mp hv)

lemma dod_at_least_three_corners {pos : Dod → Plane} (hd : IsPlaneDrawing dodecahedralGraph pos) :
    3 ≤ (corners pos).card := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ :=
    three_neighbors (G := dodecahedralGraph) (Sum.inl 0) (by rw [dod_degree])
  exact at_least_three_corners hd ha hb hc hab hac hbc

set_option maxHeartbeats 800000 in
lemma side_has_double_vertex {pos : Dod → Plane} (hd : IsPlaneDrawing dodecahedralGraph pos)
    {lines : Finset Line} (hl : ∀ l ∈ lines, IsLine l)
    (hc : ∀ v w, dodecahedralGraph.Adj v w → ∃ l ∈ lines, pos v ∈ l ∧ pos w ∈ l)
    (hL : lines.card ≤ 8) {a b : Dod} (ha : a ∈ corners pos) (hb : b ∈ corners pos) (hab : a ≠ b)
    (hline : line[ℝ, pos a, pos b] ∈ lines) :
    open Classical in ∃ v, pos v ∈ line[ℝ, pos a, pos b] ∧
        (through pos (lines.erase line[ℝ, pos a, pos b]) v).card ≤ 1 := by
  classical
  let l := line[ℝ, pos a, pos b]
  let R := lines.erase l
  have hR : R.card ≤ 7 := by rw [Finset.card_erase_of_mem hline]; omega
  have hT (v : Dod) : 2 ≤ (through pos lines v).card := dod_at_least_two hd hl hc v
  have hsmall : ∃ v, (through pos R v).card ≤ 1 := by
    by_contra! hn
    have hv : ∃ v ∈ corners pos, v ≠ a ∧ v ≠ b := by
      by_contra! h
      have hle : corners pos ⊆ ({a,b} : Finset Dod) := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact or_iff_not_imp_left.mpr (h u hu)
      exact (by decide : ¬ 3 ≤ 2) ((dod_at_least_three_corners hd).trans
        ((Finset.card_le_card hle).trans Finset.card_le_two))
    obtain ⟨v, hv, hva, hvb⟩ := hv
    have hNot : pos v ∉ l := corners_not_collinear hd.1 ha hb hv hab hva.symm hvb.symm
    have hSame : through pos R v = through pos lines v := by
      ext m
      simp only [mem_through, R, Finset.mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨fun hm => hNot (hm ▸ h.2),h.1⟩,h.2⟩⟩
    have hV : 3 ≤ (through pos R v).card := by rw [hSame]; exact corner_count_dod hd hl hc hv
    have hOne (w : Dod) : 1 + (if w = v then 2 else 0) ≤ (through pos R w).card.choose 2 := by
      by_cases e : w = v
      · simp only [e, if_pos]
        exact Nat.choose_le_choose 2 hV
      · simpa [e] using Nat.choose_le_choose 2 (show 2 ≤ (through pos R w).card by have := hn w; omega)
    have hBudget := (pair_budget hd.1 (lines := R) (fun m hm => hl m (Finset.mem_of_mem_erase hm))).trans
      (Nat.choose_le_choose 2 hR)
    have hLower := Finset.sum_le_sum (s := Finset.univ) (fun w _ => hOne w)
    have h' : Finset.univ.sum (fun w : Dod => (1 : ℕ) + if w = v then 2 else 0) = 22 := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp [Dod]
    rw [h'] at hLower
    rw [show Nat.choose 7 2 = 21 by decide] at hBudget
    exact (by decide : ¬ 22 ≤ 21) (hLower.trans hBudget)
  obtain ⟨v, hv⟩ := hsmall
  refine ⟨v, ?_, hv⟩
  by_contra hn
  have hSame : through pos R v = through pos lines v := by
    ext m
    simp only [mem_through, R, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨fun hm => by subst m; exact hn h.2,h.1⟩,h.2⟩⟩
  rw [hSame] at hv
  exact (by decide : ¬ 2 ≤ 1) ((hT v).trans hv)

lemma side_neighbors {pos : Dod → Plane} (hd : IsPlaneDrawing dodecahedralGraph pos)
    {lines : Finset Line} (hl : ∀ l ∈ lines, IsLine l)
    (hc : ∀ v w, dodecahedralGraph.Adj v w → ∃ l ∈ lines, pos v ∈ l ∧ pos w ∈ l)
    {a b v : Dod} (hab : a ≠ b) (hside : ∀ w, 0 ≤ orient (pos a) (pos b) (pos w))
    (hv : pos v ∈ line[ℝ, pos a, pos b])
    (hsmall : open Classical in (through pos (lines.erase line[ℝ, pos a, pos b]) v).card ≤ 1) :
    ∃ x y w, x ≠ y ∧ x ≠ w ∧ y ≠ w ∧ dodecahedralGraph.Adj v x ∧ dodecahedralGraph.Adj v y ∧
      dodecahedralGraph.Adj v w ∧ pos x ∈ line[ℝ, pos a, pos b] ∧ pos y ∈ line[ℝ, pos a, pos b] ∧
      pos v ∈ openSegment ℝ (pos x) (pos y) ∧ 0 < orient (pos a) (pos b) (pos w) := by
  classical
  let l := line[ℝ, pos a, pos b]
  have isL : IsLine l := ⟨pos a, pos b, hd.1.ne hab, rfl⟩
  have hv0 : orient (pos a) (pos b) (pos v) = 0 := (mem_line_iff_orient (hd.1.ne hab)).mp hv
  have hAbove {w : Dod} (hw : pos w ∉ l) : 0 < orient (pos a) (pos b) (pos w) :=
    lt_of_le_of_ne (hside w) (fun h => hw ((mem_line_iff_orient (hd.1.ne hab)).mpr h.symm))
  have hPair (x y : Dod) (hxy : x ≠ y) (hx : dodecahedralGraph.Adj v x) (hy : dodecahedralGraph.Adj v y) :
      pos x ∈ l ∨ pos y ∈ l := by
    by_contra! hh
    obtain ⟨L, hL, hVL, hXL⟩ := hc _ _ hx
    obtain ⟨M, hM, hVM, hYM⟩ := hc _ _ hy
    have hLne : L ≠ l := fun e => hh.1 (e ▸ hXL)
    have hMne : M ≠ l := fun e => hh.2 (e ▸ hYM)
    have hEq := Finset.card_le_one.mp hsmall L (mem_through.mpr ⟨Finset.mem_erase.mpr ⟨hLne,hL⟩,hVL⟩)
      M (mem_through.mpr ⟨Finset.mem_erase.mpr ⟨hMne,hM⟩,hVM⟩)
    have hYL : pos y ∈ L := hEq.symm ▸ hYM
    obtain h | h | h := between_on_line (hl _ hL) hVL hXL hYL (hd.1.ne hx.ne) (hd.1.ne hy.ne) (hd.1.ne hxy)
    · rw [openSegment_eq_image_lineMap] at h
      obtain ⟨r, hr, he⟩ := h
      rw [← he, orient_lineMap] at hv0
      exact (ne_of_gt (add_pos (mul_pos (sub_pos.mpr hr.2) (hAbove hh.1)) (mul_pos hr.1 (hAbove hh.2)))) hv0
    · exact hd.2.1 _ _ hy _ h
    · exact hd.2.1 _ _ hx _ h
  have hGood {x y w : Dod} (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
      (hx : dodecahedralGraph.Adj v x) (hy : dodecahedralGraph.Adj v y) (hw : dodecahedralGraph.Adj v w)
      (hxl : pos x ∈ l) (hyl : pos y ∈ l) :
      ∃ x y w, x ≠ y ∧ x ≠ w ∧ y ≠ w ∧ dodecahedralGraph.Adj v x ∧ dodecahedralGraph.Adj v y ∧
        dodecahedralGraph.Adj v w ∧ pos x ∈ l ∧ pos y ∈ l ∧
        pos v ∈ openSegment ℝ (pos x) (pos y) ∧ 0 < orient (pos a) (pos b) (pos w) := by
    refine ⟨x, y, w, hxy, hxw, hyw, hx, hy, hw, hxl, hyl, ?_, ?_⟩
    · obtain h | h | h := between_on_line isL hv hxl hyl (hd.1.ne hx.ne) (hd.1.ne hy.ne) (hd.1.ne hxy)
      · exact h
      · exact False.elim (hd.2.1 _ _ hy _ h)
      · exact False.elim (hd.2.1 _ _ hx _ h)
    · exact hAbove (fun hwl => at_most_two_neighbors hd hx hy hw hxy hxw hyw isL hv hxl hyl hwl)
  obtain ⟨x,y,w,hx,hy,hw,hxy,hxw,hyw⟩ := three_neighbors v (by rw [dod_degree])
  obtain hxl | hyl := hPair x y hxy hx hy
  · obtain hyl | hwl := hPair y w hyw hy hw
    · exact hGood hxy hxw hyw hx hy hw hxl hyl
    · exact hGood hxw hxy hyw.symm hx hw hy hxl hwl
  · obtain hxl | hwl := hPair x w hxw hx hw
    · exact hGood hxy hxw hyw hx hy hw hxl hyl
    · exact hGood hyw hxy.symm hxw.symm hy hw hx hyl hwl

lemma count_subset_of_avoided {pos : Dod → Plane} (hd : IsPlaneDrawing dodecahedralGraph pos)
    {lines : Finset Line} (hl : ∀ l ∈ lines, IsLine l)
    (hc : ∀ v w, dodecahedralGraph.Adj v w → ∃ l ∈ lines, pos v ∈ l ∧ pos w ∈ l)
    {F : Finset Line} (hF : F ⊆ lines) {U : Finset Dod} (hAvoid : ∀ v ∈ U, ∀ l ∈ F, pos v ∉ l) :
    U.card ≤ (lines.card - F.card).choose 2 := by
  classical
  let R := lines \ F
  have hr (v : Dod) (hv : v ∈ U) : through pos R v = through pos lines v := by
    ext m
    simp only [mem_through, Finset.mem_sdiff, R]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1, fun hm => hAvoid v hv m hm h.2⟩,h.2⟩⟩
  have hT (v : Dod) (hv : v ∈ U) : 1 ≤ (through pos R v).card.choose 2 := by
    rw [hr v hv]
    exact Nat.choose_le_choose 2 (dod_at_least_two hd hl hc v)
  have hsum₁ : U.card ≤ ∑ v ∈ U, (through pos R v).card.choose 2 := by
    simpa using Finset.sum_le_sum (fun v hv => hT v hv)
  have hsum₂ : (∑ v ∈ U, (through pos R v).card.choose 2) ≤ ∑ v : Dod, (through pos R v).card.choose 2 :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hbudget := pair_budget hd.1 (lines := R) (fun l hl' => hl l (Finset.mem_sdiff.mp hl').1)
  rw [show R.card = lines.card - F.card from Finset.card_sdiff_of_subset hF] at hbudget
  exact hsum₁.trans (hsum₂.trans hbudget)

end OMA.X_mo_302928
namespace OMA.X_mo_302928

open OMA.S_mo_302928

def baseFace (f : Fin 12) (i : Fin 5) : Dod :=
  if h : f.val < 10 then
    let k : Fin 10 := ⟨f.val, h⟩
    (![Sum.inl k, Sum.inl (k+1), Sum.inl (k+2), Sum.inr (k+2), Sum.inr k] : Fin 5 → Dod) i
  else Sum.inr ⟨2*i.val + (f.val-10), by have := i.isLt; omega⟩

def face (f : Fin 12) (r : Fin 5) (reverse : Bool) (i : Fin 5) : Dod :=
  baseFace f (if reverse then r - i else r + i)

def onFace (f : Fin 12) : Finset Dod := Finset.univ.image (baseFace f)

def setOutside (f : Fin 12) : Finset Dod := Finset.univ \ onFace f

def rootOfFace (f : Fin 12) : Dod := if f.val < 10 then Sum.inl ⟨(f.val+4)%10, by omega⟩ else Sum.inl 0

def reachStep (f : Fin 12) (R : Finset Dod) : Finset Dod :=
  R ∪ (setOutside f).filter (fun x => ∃ y : Dod, y ∈ R ∧ dodecahedralGraph.Adj y x)

def reached (f : Fin 12) (n : ℕ) : Finset Dod :=
  match n with
  | 0 => {rootOfFace f}
  | n+1 => reachStep f (reached f n)

lemma face_inj : ∀ (f : Fin 12) (r : Fin 5) (reverse : Bool), Function.Injective (face f r reverse) := by
  decide +kernel

lemma mem_face_iff : ∀ (f : Fin 12) (r : Fin 5) (reverse : Bool) (x : Dod),
    x ∈ onFace f ↔ ∃ j, face f r reverse j = x := by
  decide +kernel

lemma face_edges : ∀ (f : Fin 12) (r : Fin 5) (reverse : Bool) (i : Fin 5),
    dodecahedralGraph.Adj (face f r reverse i) (face f r reverse (i+1)) := by
  decide +kernel

lemma face_only_edges : ∀ (f : Fin 12) (r : Fin 5) (reverse : Bool) (i j : Fin 5),
    dodecahedralGraph.Adj (face f r reverse i) (face f r reverse j) → j = i+1 ∨ i = j+1 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma face_through_two_edges : ∀ a v b : Dod, a ≠ b → dodecahedralGraph.Adj v a → dodecahedralGraph.Adj v b →
    ∃ (f : Fin 12) (r : Fin 5) (rev : Bool), face f r rev 0 = a ∧ face f r rev 1 = v ∧ face f r rev 2 = b := by
  decide +kernel

lemma face_root_outside : ∀ f, rootOfFace f ∈ setOutside f := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma reached_all : ∀ f : Fin 12, ∀ v ∈ setOutside f, v ∈ reached f 8 := by
  decide +kernel

lemma all_outside_equiv {f : Fin 12} {P : Dod → Prop}
    (h : ∀ x y, x ∈ setOutside f → y ∈ setOutside f → dodecahedralGraph.Adj x y → (P x ↔ P y))
    {u v : Dod} (hu : u ∈ setOutside f) (hv : v ∈ setOutside f) : P u ↔ P v := by
  have hreach (n : ℕ) (w : Dod) (hw : w ∈ reached f n) : w ∈ setOutside f ∧ (P (rootOfFace f) ↔ P w) := by
    induction n generalizing w with
    | zero =>
      have : w = rootOfFace f := Finset.mem_singleton.mp hw
      subst w
      exact ⟨face_root_outside f, Iff.rfl⟩
    | succ n ih =>
      change w ∈ reachStep f (reached f n) at hw
      rw [reachStep, Finset.mem_union, Finset.mem_filter] at hw
      obtain hw | ⟨hw, x, hx, hxy⟩ := hw
      · exact ih w hw
      · obtain ⟨hx', heq⟩ := ih x hx
        exact ⟨hw, heq.trans (h _ _ hx' hw hxy)⟩
  exact (hreach 8 u (reached_all f u hu)).2.symm.trans (hreach 8 v (reached_all f v hv)).2

end OMA.X_mo_302928
namespace OMA.X_mo_302928

open OMA.S_mo_302928
open scoped Affine

lemma line_continuous (a b : Plane) : Continuous (AffineMap.lineMap a b : ℝ → Plane) := by
  rw [show (⇑(AffineMap.lineMap a b) : ℝ → Plane) = fun r => r • (b-a) + a by
    funext r; exact AffineMap.lineMap_apply_module' _ _ _]
  fun_prop

lemma interior_strict_support {D : Set Plane} {a b x : Plane} (hab : a ≠ b)
    (hS : ∀ y ∈ D, 0 ≤ orient a b y) (hx : x ∈ interior D) : 0 < orient a b x := by
  by_contra! hn
  have h0 := le_antisymm hn (hS _ (interior_subset hx))
  let z : Plane := WithLp.toLp 2 ![a.ofLp 0 + (b.ofLp 1-a.ofLp 1), a.ofLp 1 - (b.ofLp 0-a.ofLp 0)]
  have hz : orient a b z < 0 := by
    have he : b.ofLp 0 ≠ a.ofLp 0 ∨ b.ofLp 1 ≠ a.ofLp 1 := by
      by_contra! h
      apply hab
      apply WithLp.ofLp_injective
      funext i
      fin_cases i
      · exact h.1.symm
      · exact h.2.symm
    have hneg : orient a b z = -((b.ofLp 0-a.ofLp 0)^2+(b.ofLp 1-a.ofLp 1)^2) := by
      unfold orient
      change (_ - _) * ((a.ofLp 1 - (b.ofLp 0-a.ofLp 0)) - _) -
        (_ - _) * ((a.ofLp 0 + (b.ofLp 1-a.ofLp 1)) - _) = _
      ring
    rw [hneg]
    rcases he with h | h
    · exact neg_lt_zero.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _))
    · exact neg_lt_zero.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))
  have hopen : IsOpen ((AffineMap.lineMap x z : ℝ → Plane) ⁻¹' interior D) :=
    isOpen_interior.preimage (line_continuous _ _)
  have h_zero : (0 : ℝ) ∈ (AffineMap.lineMap x z : ℝ → Plane) ⁻¹' interior D := by simpa using hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h_zero
  obtain ⟨r, hr, hlt⟩ := exists_between hε
  have hIn : AffineMap.lineMap x z r ∈ interior D := hball (by simpa [Real.dist_eq, abs_of_pos hr] using hlt)
  have hOut := hS _ (interior_subset hIn)
  rw [orient_lineMap, h0, mul_zero, zero_add] at hOut
  exact (not_lt_of_ge hOut) (mul_neg_of_pos_of_neg hr hz)

lemma tri_supported {a b c e f : Plane} (h : 0 < orient a b c)
    (ha : 0 ≤ orient e f a) (hb : 0 ≤ orient e f b) (hc : 0 ≤ orient e f c) :
    ∀ x ∈ tri a b c, 0 ≤ orient e f x := by
  intro x hx
  refine convexHull_min ?_ (weak_positive_half e f) (tri_in_hull h hx)
  intro v hv
  rcases (by simpa using hv : v = a ∨ v = b ∨ v = c) with rfl | rfl | rfl <;> assumption

lemma segment_subdivide {a b z : Plane} (hz : z ∈ line[ℝ, a, b]) :
    segment ℝ a b ⊆ segment ℝ a z ∪ segment ℝ z b := by
  intro x hx
  rcases segment_cases hx with rfl | rfl | hx
  · exact Or.inl (left_mem_segment ℝ _ _)
  · exact Or.inr (right_mem_segment ℝ _ _)
  have hCast := openSegment_subset_union a b (mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz) hx
  rcases hCast with hEq | hMem
  · exact Or.inl (hEq ▸ right_mem_segment ℝ a z)
  · exact hMem.imp (fun h => openSegment_subset_segment ℝ _ _ h) (fun h => openSegment_subset_segment ℝ _ _ h)

lemma alternating_segments_cross {a b c d : Plane} (hab : a ≠ b)
    (h₁ : 0 < orient a b c) (h₂ : orient a b d < 0)
    (h₃ : orient c d a < 0) (h₄ : 0 < orient c d b) :
    ¬ Disjoint (openSegment ℝ a b) (openSegment ℝ c d) := by
  intro hdis
  let t := orient a b c / (orient a b c - orient a b d)
  have hden : 0 < orient a b c - orient a b d := by linarith
  have ht : 0 < t ∧ t < 1 := ⟨div_pos h₁ hden, (div_lt_one hden).mpr (by linarith)⟩
  let x := AffineMap.lineMap c d t
  have hcd : x ∈ openSegment ℝ c d := by rw [openSegment_eq_image_lineMap]; exact ⟨t, ht, rfl⟩
  have hEq : orient a b x = 0 := by dsimp [x, t]; rw [orient_lineMap]; field_simp; ring
  have hLine := (mem_line_iff_orient hab).mpr hEq
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hLine
  have hEq' : orient c d x = 0 := by simp [x, orient_lineMap]
  rw [← hr, orient_lineMap] at hEq'
  have h₀ : 0 < r := by
    by_contra! hn
    linarith [mul_neg_of_pos_of_neg (show 0 < 1-r by linarith) h₃, mul_nonpos_of_nonpos_of_nonneg hn h₄.le]
  have h₅ : r < 1 := by
    by_contra! hn
    linarith [mul_nonneg_of_nonpos_of_nonpos (show 1-r ≤ 0 by linarith) h₃.le, mul_pos h₀ h₄]
  exact Set.disjoint_left.mp hdis (by rw [openSegment_eq_image_lineMap]; exact ⟨r, ⟨h₀, h₅⟩, hr⟩) hcd

lemma dod_face_region {pos : Dod → Plane} (hd : IsPlaneDrawing dodecahedralGraph pos)
    {f : Fin 12} {r : Fin 5} {rev : Bool} {D : Set Plane} (hD : IsClosed D)
    (hFront : ∀ x ∈ frontier D, ∃ i : Fin 5,
      x ∈ segment ℝ (pos (face f r rev i)) (pos (face f r rev (i+1))))
    {v w : Dod} (hvw : dodecahedralGraph.Adj v w) (hw : w ∈ setOutside f)
    (hIn : ∃ z ∈ openSegment ℝ (pos v) (pos w), z ∈ interior D) :
    ∀ u ∈ setOutside f, pos u ∈ interior D := by
  have hdiff {a : Dod} (ha : a ∈ setOutside f) (i : Fin 5) : a ≠ face f r rev i := by
    intro e
    exact (Finset.mem_sdiff.mp ha).2 ((mem_face_iff f r rev a).mpr ⟨i,e.symm⟩)
  let H := AffineMap.lineMap (pos v) (pos w) '' Set.Ioc (0 : ℝ) 1
  have hDis : Disjoint H (frontier D) := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨i, hi⟩ := hFront _ hz'
    exact Set.disjoint_left.mp (halfopen_segment_disjoint_of_graph hd hvw (face_edges f r rev i)
      (hdiff hw i) (hdiff hw (i+1))) hz hi
  obtain ⟨z, hz, hzin⟩ := hIn
  have hcz : z ∈ H := by
    rw [openSegment_eq_image_lineMap] at hz
    exact Set.image_mono (show Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioc 0 1 from fun _ hr => ⟨hr.1,hr.2.le⟩) hz
  have hPc : IsPreconnected H := isPreconnected_Ioc.image _ (line_continuous _ _).continuousOn
  have hwIn := inside_of_frontier_free hD hPc hDis ⟨z,hcz,hzin⟩
    (show pos w ∈ H by exact ⟨1, by simp, AffineMap.lineMap_apply_one _ _⟩)
  have hAdj {u q : Dod} (hu : u ∈ setOutside f) (hq : q ∈ setOutside f)
      (hadj : dodecahedralGraph.Adj u q) (huint : pos u ∈ interior D) : pos q ∈ interior D := by
    have hDS : Disjoint (segment ℝ (pos u) (pos q)) (frontier D) := by
      refine Set.disjoint_left.mpr ?_
      intro z hz hz'
      obtain ⟨i, hi⟩ := hFront _ hz'
      exact Set.disjoint_left.mp (segment_disjoint_of_graph hd hadj (face_edges f r rev i)
        (hdiff hu i) (hdiff hu (i+1)) (hdiff hq i) (hdiff hq (i+1))) hz hi
    have hpre : IsPreconnected (segment ℝ (pos u) (pos q)) := Convex.isPreconnected (convex_segment _ _)
    exact inside_of_frontier_free hD hpre hDS ⟨pos u, left_mem_segment ℝ _ _, huint⟩ (right_mem_segment ℝ _ _)
  intro u hu
  exact (all_outside_equiv (P := fun v => pos v ∈ interior D)
    (fun x y hx hy hxy => ⟨hAdj hx hy hxy, hAdj hy hx hxy.symm⟩) hw hu).mp hwIn

lemma outside_card (f : Fin 12) : (setOutside f).card = 15 := by
  have heq : face f 0 false = baseFace f := by funext i; fin_cases i <;> rfl
  have h : Function.Injective (baseFace f) := heq ▸ face_inj f 0 false
  rw [setOutside, Finset.card_sdiff_of_subset (Finset.subset_univ _), onFace,
    Finset.card_image_of_injective _ h]
  decide

end OMA.X_mo_302928
namespace OMA.X_mo_302928

open OMA.S_mo_302928
open scoped Affine

lemma sbtw_of_open {a b x : Plane} (hne : a ≠ b) (h : x ∈ openSegment ℝ a b) : Sbtw ℝ a x b := by
  rw [openSegment_eq_image_lineMap] at h
  exact sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨h,hne⟩

lemma open_of_sbtw {a b x : Plane} (h : Sbtw ℝ a x b) : x ∈ openSegment ℝ a b := by
  rw [openSegment_eq_image_lineMap]
  exact (sbtw_iff_mem_image_Ioo_and_ne.mp h).1

lemma orient_middle (a b c x : Plane) (r : ℝ) :
    orient a (AffineMap.lineMap b c r) x = (1-r) * orient a b x + r * orient a c x := by
  unfold orient
  rw [AffineMap.lineMap_apply_module]
  change (((1-r)*b.ofLp 0+r*c.ofLp 0)-a.ofLp 0)*(x.ofLp 1-a.ofLp 1) -
    (((1-r)*b.ofLp 1+r*c.ofLp 1)-a.ofLp 1)*(x.ofLp 0-a.ofLp 0) = _
  ring

lemma orient_move_left (a b x : Plane) (r : ℝ) :
    orient (AffineMap.lineMap a b r) b x = (1-r) * orient a b x := by
  rw [orient_swap, orient_middle, orient_swap b a x]
  simp [orient]
  ring

lemma orient_move_right (a b x : Plane) (r : ℝ) :
    orient a (AffineMap.lineMap a b r) x = r * orient a b x := by
  rw [orient_middle]
  simp [orient]

lemma line_diff_from_right {a b c d : Plane} (hab : a ≠ b) (h : orient a b d ≠ 0) :
    line[ℝ, a, b] ≠ line[ℝ, c, d] := by
  intro e
  exact h ((mem_line_iff_orient hab).mp (e.symm ▸ right_mem_affineSpan_pair ℝ c d))

lemma line_diff_from_left {a b c d : Plane} (hab : a ≠ b) (h : orient a b c ≠ 0) :
    line[ℝ, a, b] ≠ line[ℝ, c, d] := by
  rw [Set.pair_comm c d]
  exact line_diff_from_right hab h

lemma orient_from_same_line {a b x y : Plane} (h : a ≠ b) (hxy : x ≠ y)
    (hx : x ∈ line[ℝ,a,b]) (hy : y ∈ line[ℝ,a,b]) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ z, orient x y z = c * orient a b z := by
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
  refine ⟨s-r, sub_ne_zero.mpr (fun e => hxy (congrArg (AffineMap.lineMap a b) e.symm)), fun z => ?_⟩
  unfold orient
  simp only [AffineMap.lineMap_apply_module]
  change (((1-s)*a.ofLp 0+s*b.ofLp 0)-((1-r)*a.ofLp 0+r*b.ofLp 0))*
    (z.ofLp 1-((1-r)*a.ofLp 1+r*b.ofLp 1)) -
    (((1-s)*a.ofLp 1+s*b.ofLp 1)-((1-r)*a.ofLp 1+r*b.ofLp 1))*
    (z.ofLp 0-((1-r)*a.ofLp 0+r*b.ofLp 0)) = _
  ring

lemma supporting_walls_contradiction {pos : Dod → Plane} (hd : IsPlaneDrawing dodecahedralGraph pos)
    {lines : Finset Line} (hl : ∀ l ∈ lines, IsLine l)
    (hc : ∀ v w, dodecahedralGraph.Adj v w → ∃ l ∈ lines, pos v ∈ l ∧ pos w ∈ l)
    (hL : lines.card ≤ 8) {f : Fin 12} {D : Set Plane} (hIn : ∀ u ∈ setOutside f, pos u ∈ interior D)
    {F : Finset Line} (hF : F ⊆ lines)
    (hSupport : ∀ l ∈ F, ∃ a b : Plane, a ≠ b ∧ l = line[ℝ, a, b] ∧ ∀ x ∈ D, 0 ≤ orient a b x)
    (hn : F.card = 3 ∨ (F.card = 2 ∧ ∃ v ∈ onFace f, ∀ l ∈ F, pos v ∉ l)) : False := by
  classical
  have hAvoid (u : Dod) (hu : u ∈ setOutside f) (l : Line) (hl : l ∈ F) : pos u ∉ l := by
    obtain ⟨a,b,hab,rfl,hs⟩ := hSupport l hl
    exact fun h => (interior_strict_support hab hs (hIn _ hu)).ne' ((mem_line_iff_orient hab).mp h)
  rcases hn with h3 | ⟨h2,v,hv,hvF⟩
  · have hh := count_subset_of_avoided hd hl hc hF hAvoid
    rw [outside_card, h3] at hh
    have hle := hh.trans (Nat.choose_le_choose 2 (show lines.card - 3 ≤ 5 by omega))
    exact (by decide : ¬ 15 ≤ Nat.choose 5 2) hle
  · have hv' : v ∉ setOutside f := fun h => (Finset.mem_sdiff.mp h).2 hv
    have hAvoid' (u : Dod) (hu : u ∈ insert v (setOutside f)) : ∀ l ∈ F, pos u ∉ l := by
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hvF
      · exact hAvoid u hu
    have hh := count_subset_of_avoided hd hl hc hF hAvoid'
    rw [Finset.card_insert_of_notMem hv', outside_card, h2] at hh
    have hle := hh.trans (Nat.choose_le_choose 2 (show lines.card - 2 ≤ 6 by omega))
    exact (by decide : ¬ 16 ≤ Nat.choose 6 2) hle

set_option maxHeartbeats 1600000 in
lemma dod_pentagon_forces_lines {pos : Dod → Plane} (hd : IsPlaneDrawing dodecahedralGraph pos)
    {lines : Finset Line} (hl : ∀ l ∈ lines, IsLine l)
    (hc : ∀ v w, dodecahedralGraph.Adj v w → ∃ l ∈ lines, pos v ∈ l ∧ pos w ∈ l)
    (hL : lines.card ≤ 8) (f : Fin 12) (r : Fin 5) (rev : Bool) (w : Dod)
    (hw : dodecahedralGraph.Adj (face f r rev 1) w) (hw₀ : w ≠ face f r rev 0) (hw₂ : w ≠ face f r rev 2)
    (hV : pos (face f r rev 1) ∈ openSegment ℝ (pos (face f r rev 0)) (pos (face f r rev 2)))
    (hSide : ∀ u, 0 ≤ orient (pos (face f r rev 0)) (pos (face f r rev 2)) (pos u))
    (hW : 0 < orient (pos (face f r rev 0)) (pos (face f r rev 2)) (pos w)) : False := by
  classical
  let g := face f r rev
  let A := pos (g 0)
  let V := pos (g 1)
  let B := pos (g 2)
  let P := pos (g 3)
  let Q := pos (g 4)
  let W := pos w
  let Bound (x : Plane) := ∃ i : Fin 5, x ∈ segment ℝ (pos (g i)) (pos (g (i+1)))
  have hInj : Function.Injective (pos ∘ g) := hd.1.comp (face_inj f r rev)
  have hab : A ≠ B := hInj.ne (by decide : (0 : Fin 5) ≠ 2)
  have hap : A ≠ P := hInj.ne (by decide : (0 : Fin 5) ≠ 3)
  have hbq : B ≠ Q := hInj.ne (by decide : (2 : Fin 5) ≠ 4)
  have hbp : B ≠ P := hInj.ne (by decide : (2 : Fin 5) ≠ 3)
  have haq : A ≠ Q := hInj.ne (by decide : (0 : Fin 5) ≠ 4)
  have hpq : P ≠ Q := hInj.ne (by decide : (3 : Fin 5) ≠ 4)
  have adj (i : Fin 5) : dodecahedralGraph.Adj (g i) (g (i+1)) := face_edges f r rev i
  have edge_lines (i : Fin 5) : line[ℝ,pos (g i), pos (g (i+1))] ∈ lines := by
    obtain ⟨l, hl', hi, hj⟩ := hc _ _ (adj i)
    rw [line_eq_of_two (hl _ hl') hi hj (hd.1.ne (adj i).ne)]
    exact hl'
  have wb : w ∈ setOutside f := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
    intro hm
    obtain ⟨i, rfl⟩ := (mem_face_iff f r rev w).mp hm
    obtain he | he := face_only_edges f r rev 1 i hw
    · exact hw₂ (congrArg g he)
    · have all : ∀ i : Fin 5, 1 = i+1 → i = 0 := by decide
      have hh := all i he
      exact hw₀ (congrArg g hh)
  have hVline : V ∈ line[ℝ,A,B] := (sbtw_of_open hab hV).wbtw.mem_affineSpan
  have hAB : line[ℝ,A,B] ∈ lines := by
    have hEq := line_eq_of_two ⟨A,B,hab,rfl⟩ (left_mem_affineSpan_pair ℝ A B) hVline
      (hInj.ne (show (0 : Fin 5) ≠ 1 by decide))
    rw [← hEq]
    exact edge_lines 0
  have hBP : line[ℝ,B,P] ∈ lines := edge_lines 2
  have hPQ : line[ℝ,P,Q] ∈ lines := edge_lines 3
  have hQA : line[ℝ,Q,A] ∈ lines := edge_lines 4
  have boundAB {z : Plane} (hz : z ∈ segment ℝ A B) : Bound z := by
    rcases segment_subdivide hVline hz with h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  have region {D : Set Plane} (hD : IsClosed D) (ht : ∀ z ∈ frontier D, Bound z)
      {x y z : Plane} (hs : tri x y z ⊆ D) (hori : 0 < orient x y z)
      (hv : V ∈ openSegment ℝ x y) (hw' : 0 < orient x y W) :
      ∀ u ∈ setOutside f, pos u ∈ interior D := by
    have ⟨p,hp,hp'⟩ := open_segment_to_interior hori hv hw'
    exact dod_face_region hd hD ht hw wb ⟨p,hp,interior_mono hs hp'⟩
  let Wall (D : Set Plane) (a b : Plane) := ∀ t ∈ D, 0 ≤ orient a b t
  have wall_three {D : Set Plane} (hin : ∀ u ∈ setOutside f, pos u ∈ interior D)
      {a b c d x y : Plane} (hab : a ≠ b) (hcd : c ≠ d) (hxy : x ≠ y)
      (ha : line[ℝ,a,b] ∈ lines) (hc' : line[ℝ,c,d] ∈ lines) (hx : line[ℝ,x,y] ∈ lines)
      (hne₁ : line[ℝ,a,b] ≠ line[ℝ,c,d]) (hne₂ : line[ℝ,a,b] ≠ line[ℝ,x,y])
      (hne₃ : line[ℝ,c,d] ≠ line[ℝ,x,y])
      (hw₁ : Wall D a b) (hw₂ : Wall D c d) (hw₃ : Wall D x y) : False := by
    let F : Finset Line := {line[ℝ,a,b],line[ℝ,c,d],line[ℝ,x,y]}
    apply supporting_walls_contradiction hd hl hc hL hin (F := F)
    · simp [F, Finset.insert_subset_iff, ha, hc', hx]
    · intro l hl'
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hl'
      rcases hl' with rfl | rfl | rfl
      · exact ⟨a,b,hab,rfl,hw₁⟩
      · exact ⟨c,d,hcd,rfl,hw₂⟩
      · exact ⟨x,y,hxy,rfl,hw₃⟩
    · exact Or.inl (Finset.card_eq_three.mpr ⟨_,_,_,hne₁,hne₂,hne₃,rfl⟩)
  have wall_two {D : Set Plane} (hin : ∀ u ∈ setOutside f, pos u ∈ interior D)
      {a b c d : Plane} (hab : a ≠ b) (hcd : c ≠ d) (ha : line[ℝ,a,b] ∈ lines) (hc' : line[ℝ,c,d] ∈ lines)
      (hne : line[ℝ,a,b] ≠ line[ℝ,c,d]) (hW₁ : Wall D a b) (hW₂ : Wall D c d)
      (i : Fin 5) (hO₁ : orient a b (pos (g i)) ≠ 0) (hO₂ : orient c d (pos (g i)) ≠ 0) : False := by
    let F : Finset Line := {line[ℝ,a,b],line[ℝ,c,d]}
    apply supporting_walls_contradiction hd hl hc hL hin (F := F)
    · simp [F, Finset.insert_subset_iff, ha, hc']
    · intro l hl'
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hl'
      rcases hl' with rfl | rfl
      · exact ⟨a,b,hab,rfl,hW₁⟩
      · exact ⟨c,d,hcd,rfl,hW₂⟩
    · refine Or.inr ⟨Finset.card_eq_two.mpr ⟨_,_,hne,rfl⟩, g i, (mem_face_iff f r rev _).mpr ⟨i,rfl⟩, ?_⟩
      intro l hm
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact fun hl' => hO₁ ((mem_line_iff_orient hab).mp hl')
      · exact fun hl' => hO₂ ((mem_line_iff_orient hcd).mp hl')
  have hLowerP : 0 ≤ orient A B P := hSide (g 3)
  have hLowerQ : 0 ≤ orient A B Q := hSide (g 4)
  have Pext (hP0 : orient A B P = 0) : B ∈ openSegment ℝ A P := by
    have hp := (mem_line_iff_orient hab).mpr hP0
    rcases between_on_line ⟨A,B,hab,rfl⟩ (left_mem_affineSpan_pair ℝ A B)
      (right_mem_affineSpan_pair ℝ A B) hp hab hap hbp with h | h | h
    · exact False.elim (hd.2.1 _ _ (adj 2) (g 0) h)
    · exact h
    · have h' := segment_subdivide hVline (openSegment_subset_segment ℝ _ _ h)
      rcases h' with h' | h' <;> rcases segment_cases h' with h' | h' | h'
      · exact False.elim (hap h'.symm)
      · exact False.elim (hInj.ne (by decide : (3 : Fin 5) ≠ 1) h')
      · exact False.elim (hd.2.1 _ _ (adj 0) (g 3) h')
      · exact False.elim (hInj.ne (by decide : (3 : Fin 5) ≠ 1) h')
      · exact False.elim (hbp h'.symm)
      · exact False.elim (hd.2.1 _ _ (adj 1) (g 3) h')
  have Qext (hQ0 : orient A B Q = 0) : A ∈ openSegment ℝ Q B := by
    have hq := (mem_line_iff_orient hab).mpr hQ0
    rcases between_on_line ⟨A,B,hab,rfl⟩ (left_mem_affineSpan_pair ℝ A B)
      (right_mem_affineSpan_pair ℝ A B) hq hab haq hbq with h | h | h
    · rwa [openSegment_symm]
    · exact False.elim (hd.2.1 _ _ (adj 4).symm (g 2) h)
    · have h' := segment_subdivide hVline (openSegment_subset_segment ℝ _ _ h)
      rcases h' with h' | h' <;> rcases segment_cases h' with h' | h' | h'
      · exact False.elim (haq h'.symm)
      · exact False.elim (hInj.ne (by decide : (4 : Fin 5) ≠ 1) h')
      · exact False.elim (hd.2.1 _ _ (adj 0) (g 4) h')
      · exact False.elim (hInj.ne (by decide : (4 : Fin 5) ≠ 1) h')
      · exact False.elim (hbq h'.symm)
      · exact False.elim (hd.2.1 _ _ (adj 1) (g 4) h')
  have notBoth (hP0 : orient A B P = 0) (hQ0 : orient A B Q = 0) : False := by
    have h1 := sbtw_of_open hbq.symm (Qext hQ0)
    have h2 := sbtw_of_open hap (Pext hP0)
    exact hd.2.1 _ _ (adj 3).symm (g 0) (open_of_sbtw (h1.trans_expand_left h2))
  rcases hLowerP.eq_or_lt with hP0 | hP
  · have hP0 := hP0.symm
    have hQ : 0 < orient A B Q := lt_of_le_of_ne hLowerQ (fun e => notBoth hP0 e.symm)
    have hExtend := Pext hP0
    obtain ⟨t, ht, he⟩ := (sbtw_iff_mem_image_Ioo_and_ne.mp (sbtw_of_open hap hExtend)).1
    have hScale (z : Plane) : orient A B z = t * orient A P z := by rw [← he, orient_move_right]
    have hPos : 0 < orient A P Q := pos_of_mul_pos_right (hScale Q ▸ hQ) ht.1.le
    have hW' : 0 < orient A P W := pos_of_mul_pos_right (hScale W ▸ hW) ht.1.le
    have front (z : Plane) (hz : z ∈ frontier (tri A P Q)) : Bound z := by
      rcases frontier_tri hPos hz with h | h | h
      · rcases segment_subdivide (sbtw_of_open hap hExtend).wbtw.mem_affineSpan h with h | h
        · exact boundAB h
        · exact ⟨2,h⟩
      · exact ⟨3,h⟩
      · exact ⟨4,h⟩
    have hin := region (tri_closed A P Q) front (Set.Subset.rfl) hPos
      (open_of_sbtw ((sbtw_of_open hap hExtend).trans_left (sbtw_of_open hab hV))) hW'
    have hAP : line[ℝ,A,P] ∈ lines := by
      rw [← line_eq_of_two ⟨A,P,hap,rfl⟩ (left_mem_affineSpan_pair ℝ A P)
        (sbtw_of_open hap hExtend).wbtw.mem_affineSpan hab]
      exact hAB
    exact wall_three hin hap hpq haq.symm hAP hPQ hQA
      (line_diff_from_right hap hPos.ne') (line_diff_from_left hap hPos.ne')
      (line_diff_from_right hpq (orient_rotate A P Q ▸ hPos).ne')
      (fun _ h => h.1) (fun _ h => h.2.1) (fun _ h => h.2.2)
  rcases hLowerQ.eq_or_lt with hQ0 | hQ
  · have hQ0 := hQ0.symm
    have hExtend := Qext hQ0
    obtain ⟨t, ht, he⟩ := (sbtw_iff_mem_image_Ioo_and_ne.mp (sbtw_of_open hbq.symm hExtend)).1
    have hScale (z : Plane) : orient A B z = (1-t) * orient Q B z := by rw [← he, orient_move_left]
    have hPos : 0 < orient Q B P := pos_of_mul_pos_right (hScale P ▸ hP) (sub_nonneg.mpr ht.2.le)
    have hW' : 0 < orient Q B W := pos_of_mul_pos_right (hScale W ▸ hW) (sub_nonneg.mpr ht.2.le)
    have front (z : Plane) (hz : z ∈ frontier (tri Q B P)) : Bound z := by
      rcases frontier_tri hPos hz with h | h | h
      · rcases segment_subdivide (sbtw_of_open hbq.symm hExtend).wbtw.mem_affineSpan h with h | h
        · exact ⟨4,h⟩
        · exact boundAB h
      · exact ⟨2,h⟩
      · exact ⟨3,h⟩
    have hin := region (tri_closed Q B P) front (Set.Subset.rfl) hPos
      (open_of_sbtw ((sbtw_of_open hbq.symm hExtend).trans_right (sbtw_of_open hab hV))) hW'
    have hQB : line[ℝ,Q,B] ∈ lines := by
      rw [← line_eq_of_two ⟨Q,B,hbq.symm,rfl⟩ (sbtw_of_open hbq.symm hExtend).wbtw.mem_affineSpan
        (right_mem_affineSpan_pair ℝ Q B) hab]
      exact hAB
    exact wall_three hin hbq.symm hbp hpq hQB hBP hPQ
      (line_diff_from_right hbq.symm hPos.ne') (line_diff_from_left hbq.symm hPos.ne')
      (line_diff_from_right hbp (orient_rotate Q B P ▸ hPos).ne')
      (fun _ h => h.1) (fun _ h => h.2.1) (fun _ h => h.2.2)
  have hSign : 0 < orient A P Q ∨ 0 < orient B P Q := by
    by_contra! hN
    rcases hN.1.eq_or_lt with hA | hA
    · have hLine := (mem_line_iff_orient hap).mpr hA
      rcases between_on_line ⟨A,P,hap,rfl⟩ (left_mem_affineSpan_pair ℝ A P) (right_mem_affineSpan_pair ℝ A P)
        hLine hap haq hpq with h | h | h
      · rw [openSegment_eq_image_lineMap] at h
        obtain ⟨t,ht,he⟩ := h
        have h0 : orient A B (AffineMap.lineMap P Q t) = 0 := by rw [he]; simp
        rw [orient_lineMap] at h0
        linarith [mul_pos (sub_pos.mpr ht.2) hP, mul_pos ht.1 hQ]
      · exact hd.2.1 _ _ (adj 4).symm (g 3) h
      · rw [openSegment_eq_image_lineMap] at h
        obtain ⟨t,ht,he⟩ := h
        have hh : 0 < orient B P A := orient_rotate A B P ▸ hP
        have hk := hN.2
        rw [← he, orient_lineMap, orient_right, mul_zero, add_zero] at hk
        exact (not_lt_of_ge hk) (mul_pos (sub_pos.mpr ht.2) hh)
    rcases hN.2.eq_or_lt with hB | hB
    · have hLine := (mem_line_iff_orient hbp).mpr hB
      rcases between_on_line ⟨B,P,hbp,rfl⟩ (left_mem_affineSpan_pair ℝ B P) (right_mem_affineSpan_pair ℝ B P)
        hLine hbp hbq hpq with h | h | h
      · rw [openSegment_eq_image_lineMap] at h
        obtain ⟨t,ht,he⟩ := h
        have h0 : orient A B (AffineMap.lineMap P Q t) = 0 := by rw [he]; simp
        rw [orient_lineMap] at h0
        linarith [mul_pos (sub_pos.mpr ht.2) hP, mul_pos ht.1 hQ]
      · rw [openSegment_eq_image_lineMap] at h
        obtain ⟨t,ht,he⟩ := h
        have hk := hA
        rw [← he, orient_middle, orient_right, mul_zero, add_zero] at hk
        exact (not_lt_of_ge hk.le) (mul_pos (sub_pos.mpr ht.2) hQ)
      · exact hd.2.1 _ _ (adj 2) (g 4) h
    have h₁ : 0 < orient B P A := orient_rotate A B P ▸ hP
    have h₃ : orient A Q B < 0 := by unfold orient at hQ ⊢; linarith
    have h₄ : 0 < orient A Q P := by unfold orient at hA ⊢; linarith
    exact alternating_segments_cross hbp h₁ hB h₃ h₄
      (hd.2.2 _ _ _ _ (adj 2) (adj 4).symm (by simp [Sym2.eq, show g 2 ≠ g 0 from (face_inj f r rev).ne (by decide),
        show g 2 ≠ g 4 from (face_inj f r rev).ne (by decide)]))
  rcases hSign with hAPQ | hBPQ
  · let D := tri A B P ∪ tri A P Q
    have front (z : Plane) (hz : z ∈ frontier D) : Bound z := by
      rcases frontier_quad hP hAPQ hz with h | h | h | h
      · exact boundAB h
      · exact ⟨2,h⟩
      · exact ⟨3,h⟩
      · exact ⟨4,h⟩
    have hin := region ((tri_closed A B P).union (tri_closed A P Q)) front Set.subset_union_left hP hV hW
    have hWallAB : Wall D A B := by
      rintro z (h | h)
      · exact h.1
      · exact tri_supported hAPQ (by simp) hP.le hQ.le _ h
    have hWqaP : 0 < orient Q A P := by rwa [orient_rotate]
    have hWqaB : 0 < orient Q A B := by rwa [orient_rotate]
    have hWallQA : Wall D Q A := by
      rintro z (h | h)
      · exact tri_supported hP (by simp) hWqaB.le hWqaP.le _ h
      · exact h.2.2
    by_cases hBPQ : 0 ≤ orient B P Q
    · have hWallBP : Wall D B P := by
        rintro z (h | h)
        · exact h.2.1
        · exact tri_supported hAPQ (orient_rotate A B P ▸ hP.le) (by simp) hBPQ _ h
      exact wall_three hin hab hbp haq.symm hAB hBP hQA
        (line_diff_from_right hab hP.ne') (line_diff_from_left hab hQ.ne')
        ((line_diff_from_right haq.symm hWqaP.ne').symm) hWallAB hWallBP hWallQA
    · exact wall_two hin hab haq.symm hAB hQA (line_diff_from_left hab hQ.ne') hWallAB hWallQA 3 hP.ne' hWqaP.ne'
  · let D := tri B P Q ∪ tri B Q A
    have hBQA : 0 < orient B Q A := orient_rotate A B Q ▸ hQ
    have front (z : Plane) (hz : z ∈ frontier D) : Bound z := by
      rcases frontier_quad hBPQ hBQA hz with h | h | h | h
      · exact ⟨2,h⟩
      · exact ⟨3,h⟩
      · exact ⟨4,h⟩
      · exact boundAB h
    have ht : tri A B Q ⊆ D := by rw [tri_cyclic A B Q]; exact Set.subset_union_right
    have hin := region ((tri_closed B P Q).union (tri_closed B Q A)) front ht hQ hV hW
    have hWallAB : Wall D A B := by
      rintro z (h | h)
      · exact tri_supported hBPQ (by simp) hP.le hQ.le _ h
      · exact h.2.2
    have hWbpA : 0 < orient B P A := orient_rotate A B P ▸ hP
    have hWallBP : Wall D B P := by
      rintro z (h | h)
      · exact h.1
      · exact tri_supported hBQA (by simp) hBPQ.le hWbpA.le _ h
    by_cases hAPQ : 0 ≤ orient Q A P
    · have hWallQA : Wall D Q A := by
        rintro z (h | h)
        · exact tri_supported hBPQ (by rwa [orient_rotate]) hAPQ (by simp) _ h
        · exact h.2.1
      exact wall_three hin hab hbp haq.symm hAB hBP hQA
        (line_diff_from_right hab hP.ne') (line_diff_from_left hab hQ.ne')
        (line_diff_from_left hbp hBPQ.ne') hWallAB hWallBP hWallQA
    · exact wall_two hin hab hbp hAB hBP (line_diff_from_right hab hP.ne') hWallAB hWallBP 4 hQ.ne' hBPQ.ne'

set_option maxHeartbeats 800000 in
lemma dod_lower {pos : Dod → Plane} (hd : IsPlaneDrawing dodecahedralGraph pos)
    {lines : Finset Line} (hl : ∀ l ∈ lines, IsLine l)
    (hc : ∀ v w, dodecahedralGraph.Adj v w → ∃ l ∈ lines, pos v ∈ l ∧ pos w ∈ l) :
    9 ≤ lines.card := by
  classical
  by_contra! h8
  have h8 : lines.card ≤ 8 := by omega
  obtain ⟨a,b,ha,hb,hab,hLine,hSide⟩ := dod_supporting_line hd hl hc h8
  obtain ⟨v,hv,vsmall⟩ := side_has_double_vertex hd hl hc h8 ha hb hab hLine
  obtain ⟨x,y,w,hxy,hxw,hyw,hvx,hvy,hvw,hxl,hyl,hopen,hw⟩ := side_neighbors hd hl hc hab hSide hv vsmall
  have run (x y : Dod) (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w) (hx : dodecahedralGraph.Adj v x)
      (hy : dodecahedralGraph.Adj v y) (hv' : pos v ∈ openSegment ℝ (pos x) (pos y))
      (hS : ∀ u, 0 ≤ orient (pos x) (pos y) (pos u)) (hW : 0 < orient (pos x) (pos y) (pos w)) : False := by
    obtain ⟨f,r,rev,hx',hv'',hy'⟩ := face_through_two_edges x v y hxy hx hy
    apply dod_pentagon_forces_lines hd hl hc h8 f r rev w
    · simpa [hv''] using hvw
    · simpa [hx'] using hxw.symm
    · simpa [hy'] using hyw.symm
    · simpa [hx',hy',hv''] using hv'
    · simpa [hx',hy'] using hS
    · simpa [hx',hy'] using hW
  obtain ⟨t,ht,he⟩ := orient_from_same_line (hd.1.ne hab) (hd.1.ne hxy) hxl hyl
  rcases lt_or_gt_of_ne ht with ht | ht
  · apply run y x hxy.symm hyw hxw hvy hvx (by rwa [openSegment_symm])
    · intro u
      rw [orient_swap, he, ← neg_mul]
      exact mul_nonneg (neg_nonneg.mpr ht.le) (hSide u)
    · rw [orient_swap, he, ← neg_mul]
      exact mul_pos (neg_pos.mpr ht) hw
  · apply run x y hxy hxw hyw hvx hvy hopen
    · intro u
      rw [he]
      exact mul_nonneg ht.le (hSide u)
    · rw [he]
      exact mul_pos ht hw

end OMA.X_mo_302928
namespace OMA.X_mo_302928

open OMA.S_mo_302928
open scoped Affine

def fromRat (a : ℚ × ℚ) : Plane := WithLp.toLp 2 ![(a.1 : ℝ), (a.2 : ℝ)]

def ratOrient (a b x : ℚ × ℚ) : ℚ :=
  (b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1)

lemma orient_fromRat (a b x : ℚ × ℚ) : orient (fromRat a) (fromRat b) (fromRat x) = (ratOrient a b x : ℝ) := by
  change ((b.1 : ℝ) - a.1) * ((x.2 : ℝ) - a.2) - ((b.2 : ℝ) - a.2) * ((x.1 : ℝ) - a.1) = _
  push_cast [ratOrient]
  rfl

lemma fromRat_injective : Function.Injective fromRat := by
  intro a b he
  have h₀ := congrArg (fun p : Plane => p.ofLp 0) he
  have h₁ := congrArg (fun p : Plane => p.ofLp 1) he
  change (a.1 : ℝ) = (b.1 : ℝ) at h₀
  change (a.2 : ℝ) = (b.2 : ℝ) at h₁
  exact Prod.ext (by exact_mod_cast h₀) (by exact_mod_cast h₁)

abbrev StrictSide {K : Type} [Zero K] [LT K] [LE K] (x y : K) : Prop :=
  (0 ≤ x ∧ 0 < y) ∨ (0 < x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y < 0) ∨ (x < 0 ∧ y ≤ 0)

abbrev Misses {K : Type} [LinearOrder K] (a b c : K) : Prop :=
  a ≠ b ∧ (c ≤ min a b ∨ max a b ≤ c)

abbrev Gap {K : Type} [LinearOrder K] (a b c d : K) : Prop :=
  max a b ≤ min c d ∧ (a ≠ b ∨ c ≠ d)

abbrev VertexTest (a b c : ℚ × ℚ) : Prop :=
  ratOrient a b c ≠ 0 ∨ Misses a.1 b.1 c.1 ∨ Misses a.2 b.2 c.2

abbrev CrossingTest (a b c d : ℚ × ℚ) : Prop :=
  StrictSide (ratOrient a b c) (ratOrient a b d) ∨ StrictSide (ratOrient c d a) (ratOrient c d b) ∨
    Gap a.1 b.1 c.1 d.1 ∨ Gap c.1 d.1 a.1 b.1 ∨ Gap a.2 b.2 c.2 d.2 ∨ Gap c.2 d.2 a.2 b.2

lemma open_coord {a b z : Plane} (hz : z ∈ openSegment ℝ a b) (i : Fin 2) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, z.ofLp i = (1 - r) * a.ofLp i + r * b.ofLp i := by
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  refine ⟨r, hr, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  rfl

lemma between_scalar {a b r : ℝ} (h : r ∈ Set.Ioo (0 : ℝ) 1) :
    let c := (1 - r) * a + r * b
    (min a b ≤ c ∧ c ≤ max a b) ∧ (a ≠ b → min a b < c ∧ c < max a b) := by
  dsimp
  obtain h₁ | h₁ | h₁ := lt_trichotomy a b
  · rw [min_eq_left h₁.le, max_eq_right h₁.le]
    have h₀ := mul_pos h.1 (sub_pos.mpr h₁)
    have h₂ := mul_pos (sub_pos.mpr h.2) (sub_pos.mpr h₁)
    exact ⟨⟨by linarith, by linarith⟩, fun _ => ⟨by linarith, by linarith⟩⟩
  · subst b
    simp [show (1 - r) * a + r * a = a by ring]
  · rw [min_eq_right h₁.le, max_eq_left h₁.le]
    have h₀ := mul_pos h.1 (sub_pos.mpr h₁)
    have h₂ := mul_pos (sub_pos.mpr h.2) (sub_pos.mpr h₁)
    exact ⟨⟨by linarith, by linarith⟩, fun _ => ⟨by linarith, by linarith⟩⟩

lemma misses_excludes {a b z : Plane} {i : Fin 2} (hm : Misses (a.ofLp i) (b.ofLp i) (z.ofLp i)) :
    z ∉ openSegment ℝ a b := by
  intro hz
  obtain ⟨r, hr, heq⟩ := open_coord hz i
  obtain ⟨h₁, h₂⟩ := (between_scalar (a := a.ofLp i) (b := b.ofLp i) hr).2 hm.1
  rcases hm.2 with h | h <;> linarith

lemma gap_separates {a b c d : Plane} {i : Fin 2} (hgap : Gap (a.ofLp i) (b.ofLp i) (c.ofLp i) (d.ofLp i)) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ c d) := by
  refine Set.disjoint_left.mpr ?_
  intro z hz hz'
  obtain ⟨r, hr, heqr⟩ := open_coord hz i
  obtain ⟨t, ht, heqt⟩ := open_coord hz' i
  have hr := between_scalar (a := a.ofLp i) (b := b.ofLp i) hr
  have ht := between_scalar (a := c.ofLp i) (b := d.ofLp i) ht
  rcases hgap.2 with h | h
  · have hh := (hr.2 h).2
    linarith [hr.1.2, ht.1.1, hgap.1]
  · have hh := (ht.2 h).1
    linarith [hr.1.2, ht.1.1, hgap.1]

lemma strict_side_separates {a b c d : Plane} (h : StrictSide (orient a b c) (orient a b d)) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ c d) := by
  refine Set.disjoint_left.mpr ?_
  intro z hz hz'
  have h0 : orient a b z = 0 := by
    rw [openSegment_eq_image_lineMap] at hz
    obtain ⟨t, _, rfl⟩ := hz
    simp [orient_lineMap]
  rw [openSegment_eq_image_lineMap] at hz'
  obtain ⟨r, hr, rfl⟩ := hz'
  rw [orient_lineMap] at h0
  have hpos := hr.1
  have hpos' : 0 < 1 - r := sub_pos.mpr hr.2
  rcases h with (⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩)
  · linarith [mul_nonneg hpos'.le hc, mul_pos hpos hd]
  · linarith [mul_pos hpos' hc, mul_nonneg hpos.le hd]
  · linarith [mul_nonpos_of_nonneg_of_nonpos hpos'.le hc, mul_neg_of_pos_of_neg hpos hd]
  · linarith [mul_neg_of_pos_of_neg hpos' hc, mul_nonpos_of_nonneg_of_nonpos hpos.le hd]

lemma vertex_test_sound {a b c : ℚ × ℚ} (h : VertexTest a b c) :
    fromRat c ∉ openSegment ℝ (fromRat a) (fromRat b) := by
  rcases h with h | h | h
  · intro hseg
    rw [openSegment_eq_image_lineMap] at hseg
    obtain ⟨r, _, hr⟩ := hseg
    have hz : orient (fromRat a) (fromRat b) (fromRat c) = 0 := by rw [← hr, orient_lineMap]; simp
    rw [orient_fromRat] at hz
    exact h (by exact_mod_cast hz)
  · apply misses_excludes (i := 0)
    change Misses (a.1 : ℝ) (b.1 : ℝ) (c.1 : ℝ)
    simp only [Misses, le_min_iff, max_le_iff] at h ⊢
    exact_mod_cast h
  · apply misses_excludes (i := 1)
    change Misses (a.2 : ℝ) (b.2 : ℝ) (c.2 : ℝ)
    simp only [Misses, le_min_iff, max_le_iff] at h ⊢
    exact_mod_cast h

lemma crossing_test_sound {a b c d : ℚ × ℚ} (h : CrossingTest a b c d) :
    Disjoint (openSegment ℝ (fromRat a) (fromRat b)) (openSegment ℝ (fromRat c) (fromRat d)) := by
  rcases h with h | h | h | h | h | h
  · apply strict_side_separates
    simp only [orient_fromRat, StrictSide]
    simp only [StrictSide] at h
    exact_mod_cast h
  · symm
    apply strict_side_separates
    simp only [orient_fromRat, StrictSide]
    simp only [StrictSide] at h
    exact_mod_cast h
  · apply gap_separates (i := 0)
    change Gap (a.1 : ℝ) (b.1 : ℝ) (c.1 : ℝ) (d.1 : ℝ)
    simp only [Gap, le_min_iff, max_le_iff] at h ⊢
    exact_mod_cast h
  · symm
    apply gap_separates (i := 0)
    change Gap (c.1 : ℝ) (d.1 : ℝ) (a.1 : ℝ) (b.1 : ℝ)
    simp only [Gap, le_min_iff, max_le_iff] at h ⊢
    exact_mod_cast h
  · apply gap_separates (i := 1)
    change Gap (a.2 : ℝ) (b.2 : ℝ) (c.2 : ℝ) (d.2 : ℝ)
    simp only [Gap, le_min_iff, max_le_iff] at h ⊢
    exact_mod_cast h
  · symm
    apply gap_separates (i := 1)
    change Gap (c.2 : ℝ) (d.2 : ℝ) (a.2 : ℝ) (b.2 : ℝ)
    simp only [Gap, le_min_iff, max_le_iff] at h ⊢
    exact_mod_cast h

lemma cover_via_rational_tests {V : Type} (G : SimpleGraph V) {n : ℕ} (p : V → ℚ × ℚ)
    (rep : Fin n → V × V) (h_inj : Function.Injective p)
    (h_nontriv : ∀ i, (rep i).1 ≠ (rep i).2)
    (h_vertex : ∀ a b, G.Adj a b → ∀ c, VertexTest (p a) (p b) (p c))
    (h_edge : ∀ a b c d, G.Adj a b → G.Adj c d → s(a,b) ≠ s(c,d) →
      Disjoint (openSegment ℝ (fromRat (p a)) (fromRat (p b)))
        (openSegment ℝ (fromRat (p c)) (fromRat (p d))))
    (h_cover : ∀ a b, G.Adj a b → ∃ i, ratOrient (p (rep i).1) (p (rep i).2) (p a) = 0 ∧
      ratOrient (p (rep i).1) (p (rep i).2) (p b) = 0) : HasLineCover G n := by
  classical
  let q := fromRat ∘ p
  let f (i : Fin n) := line[ℝ, q (rep i).1, q (rep i).2]
  refine ⟨q, Finset.univ.image f, ⟨fromRat_injective.comp h_inj, ?_, ?_⟩,
    Finset.card_image_le.trans_eq (by simp), ?_, ?_⟩
  · exact fun a b h c => vertex_test_sound (h_vertex a b h c)
  · exact h_edge
  · intro l hl
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
    exact ⟨q (rep i).1, q (rep i).2, (fromRat_injective.comp h_inj).ne (h_nontriv i), rfl⟩
  · intro a b hab
    obtain ⟨i, ha, hb⟩ := h_cover a b hab
    refine ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_, ?_⟩ <;>
      apply (mem_line_iff_orient ((fromRat_injective.comp h_inj).ne (h_nontriv i))).mpr <;>
      first | simpa [q, orient_fromRat] using ha | simpa [q, orient_fromRat] using hb

def dodecaCoordinates : Fin 20 → ℚ × ℚ := ![
  (1759/10, 3977/10),
  (7205567757/42432280, 4425837179/10608070),
  (21035697601089/115008477110, 24790799210396/57504238555),
  (33242338407/183764410, 2188/5),
  (1791/10, 788572927/1778465),
  (147104461963/829678162, 186347051336/414839081),
  (1743/10, 4589/10),
  (76505349/491870, 227724091/491870),
  (10652079/78266, 182829293/391330),
  (1491/10, 889/2),
  (8609017869365/43626662902, 94677059011209/218133314510),
  (29551/180, 4353/10),
  (2200843293719559/11729161313530, 2557760217031108/5864580656765),
  (71315437156201/422435776870, 92982496970552/211217888435),
  (41153408067/214505372, 118141616123/268131715),
  (3342669143/19314045, 954372383/2146005),
  (467484573/2300930, 520731248/1150465),
  (1808939/11280, 895/2),
  (2169/10, 2336/5),
  (3986505207846969/24579446040766, 54278755609094167/122897230203830)]

def dodecaRepresentatives : Fin 10 → Dod × Dod := ![
  (Sum.inr 7, Sum.inr 9),
  (Sum.inl 8, Sum.inl 9),
  (Sum.inr 0, Sum.inr 8),
  (Sum.inr 6, Sum.inr 8),
  (Sum.inl 5, Sum.inl 6),
  (Sum.inr 0, Sum.inr 2),
  (Sum.inr 5, Sum.inr 7),
  (Sum.inr 3, Sum.inr 5),
  (Sum.inl 7, Sum.inl 8),
  (Sum.inl 8, Sum.inr 8)]
def icosaCoordinates : Fin 12 → ℚ × ℚ := ![
  (886/5, 3069/5),
  (52355437223/268809640, 38541058991/67202410),
  (3581/20, 3002/5),
  (41623166198/219455715, 44528595853/73151905),
  (208512559111/1008417280, 12064397119/19392640),
  (1778618/13065, 2746063/4355),
  (1587/10, 3043/5),
  (98190999/512470, 152547361/256235),
  (1011/5, 3018/5),
  (23244129/98170, 30950311/49085),
  (3576727/19120, 2592331/4780),
  (1809/10, 587)]

def icosaRepresentatives : Fin 15 → Ico × Ico := ![
  (Sum.inr (true, 3), Sum.inr (true, 4)),
  (Sum.inr (false, 1), Sum.inr (true, 1)),
  (Sum.inr (false, 2), Sum.inr (true, 2)),
  (Sum.inr (false, 1), Sum.inr (true, 0)),
  (Sum.inr (false, 2), Sum.inr (true, 1)),
  (Sum.inl true, Sum.inr (true, 2)),
  (Sum.inr (false, 4), Sum.inr (true, 4)),
  (Sum.inr (false, 1), Sum.inr (false, 2)),
  (Sum.inr (false, 0), Sum.inr (true, 0)),
  (Sum.inr (false, 2), Sum.inr (false, 3)),
  (Sum.inr (false, 3), Sum.inr (true, 2)),
  (Sum.inr (false, 3), Sum.inr (true, 3)),
  (Sum.inr (false, 4), Sum.inr (true, 3)),
  (Sum.inr (true, 1), Sum.inr (true, 2)),
  (Sum.inr (true, 2), Sum.inr (true, 3))]
def dodecaCoord (v : Dod) : ℚ × ℚ :=
  match v with
  | .inl i => dodecaCoordinates ⟨i.val, by omega⟩
  | .inr i => dodecaCoordinates ⟨10+i.val, by omega⟩

def icosaCoord (v : Ico) : ℚ × ℚ :=
  match v with
  | .inl false => icosaCoordinates 0
  | .inl true => icosaCoordinates 1
  | .inr (false,i) => icosaCoordinates ⟨2+i.val, by omega⟩
  | .inr (true,i) => icosaCoordinates ⟨7+i.val, by omega⟩

def crossingTable {V : Type} [DecidableEq V] (p : V → ℚ × ℚ) (edges : List (V × V)) : Bool :=
  edges.all fun e => edges.all fun f =>
    if e = f then true else decide (CrossingTest (p e.1) (p e.2) (p f.1) (p f.2))

lemma crossing_table_sound {V : Type} [DecidableEq V] (G : SimpleGraph V) (p : V → ℚ × ℚ)
    (edges : List (V × V)) (h : crossingTable p edges = true)
    (hcomplete : ∀ a b, G.Adj a b → (edges.contains (a,b) || edges.contains (b,a)) = true) :
    ∀ a b c d, G.Adj a b → G.Adj c d → s(a,b) ≠ s(c,d) →
      Disjoint (openSegment ℝ (fromRat (p a)) (fromRat (p b)))
        (openSegment ℝ (fromRat (p c)) (fromRat (p d))) := by
  have hSep (e f : V × V) (he : e ∈ edges) (hf : f ∈ edges) (hn : e ≠ f) :
      Disjoint (openSegment ℝ (fromRat (p e.1)) (fromRat (p e.2)))
        (openSegment ℝ (fromRat (p f.1)) (fromRat (p f.2))) := by
    have h' := List.all_eq_true.mp (List.all_eq_true.mp h e he) f hf
    exact crossing_test_sound (of_decide_eq_true (by simpa [hn] using h'))
  intro a b c d hab hcd hne
  have hne' : (a,b) ≠ (c,d) := fun e => hne (congrArg (fun p : V × V => s(p.1, p.2)) e)
  have hne₂ : (a,b) ≠ (d,c) := fun e => hne ((congrArg (fun p : V × V => s(p.1, p.2)) e).trans Sym2.eq_swap)
  have hne₃ : (b,a) ≠ (c,d) := fun e => hne ((Sym2.eq_swap).trans (congrArg (fun p : V × V => s(p.1, p.2)) e))
  have hne₄ : (b,a) ≠ (d,c) := fun e => hne ((Sym2.eq_swap).trans ((congrArg (fun p : V × V => s(p.1, p.2)) e).trans Sym2.eq_swap))
  have hmem (x y : V) (h : G.Adj x y) : (x,y) ∈ edges ∨ (y,x) ∈ edges := by
    simpa only [Bool.or_eq_true, List.contains_iff_mem] using hcomplete x y h
  rcases hmem a b hab with hab | hab <;> rcases hmem c d hcd with hcd | hcd
  · exact hSep (a,b) (c,d) hab hcd hne'
  · rw [openSegment_symm ℝ (fromRat (p c)) (fromRat (p d))]
    exact hSep (a,b) (d,c) hab hcd hne₂
  · rw [openSegment_symm ℝ (fromRat (p a)) (fromRat (p b))]
    exact hSep (b,a) (c,d) hab hcd hne₃
  · rw [openSegment_symm ℝ (fromRat (p a)) (fromRat (p b)),
      openSegment_symm ℝ (fromRat (p c)) (fromRat (p d))]
    exact hSep (b,a) (d,c) hab hcd hne₄

def dodecaEdges : List (Dod × Dod) := [
  (Sum.inl 0, Sum.inl 1),
  (Sum.inl 0, Sum.inl 9),
  (Sum.inl 0, Sum.inr 0),
  (Sum.inl 1, Sum.inl 2),
  (Sum.inl 1, Sum.inr 1),
  (Sum.inl 2, Sum.inl 3),
  (Sum.inl 2, Sum.inr 2),
  (Sum.inl 3, Sum.inl 4),
  (Sum.inl 3, Sum.inr 3),
  (Sum.inl 4, Sum.inl 5),
  (Sum.inl 4, Sum.inr 4),
  (Sum.inl 5, Sum.inl 6),
  (Sum.inl 5, Sum.inr 5),
  (Sum.inl 6, Sum.inl 7),
  (Sum.inl 6, Sum.inr 6),
  (Sum.inl 7, Sum.inl 8),
  (Sum.inl 7, Sum.inr 7),
  (Sum.inl 8, Sum.inl 9),
  (Sum.inl 8, Sum.inr 8),
  (Sum.inl 9, Sum.inr 9),
  (Sum.inr 0, Sum.inr 2),
  (Sum.inr 0, Sum.inr 8),
  (Sum.inr 1, Sum.inr 3),
  (Sum.inr 1, Sum.inr 9),
  (Sum.inr 2, Sum.inr 4),
  (Sum.inr 3, Sum.inr 5),
  (Sum.inr 4, Sum.inr 6),
  (Sum.inr 5, Sum.inr 7),
  (Sum.inr 6, Sum.inr 8),
  (Sum.inr 7, Sum.inr 9)]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
lemma dod_upper : HasLineCover dodecahedralGraph 10 := by
  apply cover_via_rational_tests _ dodecaCoord dodecaRepresentatives
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact crossing_table_sound _ _ dodecaEdges (by decide +kernel) (by decide +kernel)
  · decide +kernel

def icosaEdges : List (Ico × Ico) := [
  (Sum.inl false, Sum.inr (false, 0)),
  (Sum.inl false, Sum.inr (false, 1)),
  (Sum.inl false, Sum.inr (false, 2)),
  (Sum.inl false, Sum.inr (false, 3)),
  (Sum.inl false, Sum.inr (false, 4)),
  (Sum.inl true, Sum.inr (true, 0)),
  (Sum.inl true, Sum.inr (true, 1)),
  (Sum.inl true, Sum.inr (true, 2)),
  (Sum.inl true, Sum.inr (true, 3)),
  (Sum.inl true, Sum.inr (true, 4)),
  (Sum.inr (false, 0), Sum.inr (false, 1)),
  (Sum.inr (false, 0), Sum.inr (false, 4)),
  (Sum.inr (false, 0), Sum.inr (true, 0)),
  (Sum.inr (false, 0), Sum.inr (true, 4)),
  (Sum.inr (false, 1), Sum.inr (false, 2)),
  (Sum.inr (false, 1), Sum.inr (true, 0)),
  (Sum.inr (false, 1), Sum.inr (true, 1)),
  (Sum.inr (false, 2), Sum.inr (false, 3)),
  (Sum.inr (false, 2), Sum.inr (true, 1)),
  (Sum.inr (false, 2), Sum.inr (true, 2)),
  (Sum.inr (false, 3), Sum.inr (false, 4)),
  (Sum.inr (false, 3), Sum.inr (true, 2)),
  (Sum.inr (false, 3), Sum.inr (true, 3)),
  (Sum.inr (false, 4), Sum.inr (true, 3)),
  (Sum.inr (false, 4), Sum.inr (true, 4)),
  (Sum.inr (true, 0), Sum.inr (true, 1)),
  (Sum.inr (true, 0), Sum.inr (true, 4)),
  (Sum.inr (true, 1), Sum.inr (true, 2)),
  (Sum.inr (true, 2), Sum.inr (true, 3)),
  (Sum.inr (true, 3), Sum.inr (true, 4))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
lemma ico_upper : HasLineCover icosahedralGraph 15 := by
  apply cover_via_rational_tests _ icosaCoord icosaRepresentatives
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact crossing_table_sound _ _ icosaEdges (by decide +kernel) (by decide +kernel)
  · decide +kernel

end OMA.X_mo_302928
namespace OMA.X_mo_302928

open OMA.S_mo_302928

lemma bounded_minimum {V : Type} (G : SimpleGraph V) (lo hi : ℕ)
    (hUpper : HasLineCover G hi) (hLower : ∀ k, HasLineCover G k → lo ≤ k) :
    ∃ k ∈ Set.Icc lo hi, IsLeast {k | HasLineCover G k} k := by
  classical
  have hExists : ∃ k, HasLineCover G k := ⟨hi,hUpper⟩
  have hMin := Nat.find_spec hExists
  refine ⟨Nat.find hExists, ⟨hLower _ hMin, Nat.find_min' hExists hUpper⟩, hMin, ?_⟩
  exact fun k hk => Nat.find_min' hExists hk

end OMA.X_mo_302928

open OMA.S_mo_302928 OMA.X_mo_302928 in
theorem OMA.solution : type_of% @OMA.S_mo_302928.main := by
  constructor
  · refine bounded_minimum icosahedralGraph 13 15 ico_upper ?_
    rintro k ⟨p, ls, h, hls, hline, hcover⟩
    exact (ico_lower h hline hcover).trans hls
  · refine bounded_minimum dodecahedralGraph 9 10 dod_upper ?_
    rintro k ⟨p, ls, h, hls, hline, hcover⟩
    exact (dod_lower h hline hcover).trans hls
