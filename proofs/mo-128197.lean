import OMAStatements.S_mo_128197

open Set Finset OMA.S_mo_128197

namespace OMA.P_mo_128197

private lemma near_nonneg (l u z : ℝ) : 0 ≤ near l u z :=
  le_max_left _ _

private lemma near_le_abs {l u z x : ℝ} (hx : x ∈ Icc l u) :
    near l u z ≤ |x - z| := by
  unfold near
  refine max_le (abs_nonneg _) (max_le ?_ ?_)
  · have h1 : l - z ≤ x - z := sub_le_sub_right hx.1 z
    exact h1.trans (le_abs_self _)
  · have h2 : z - u ≤ -(x - z) := by linarith [hx.2]
    exact h2.trans (neg_le_abs _)

private lemma abs_le_far {l u z x : ℝ} (hx : x ∈ Icc l u) :
    |x - z| ≤ far l u z := by
  unfold far
  rw [abs_le]
  constructor
  · have h1 : -(l - z) ≤ |l - z| := neg_le_abs _
    have h2 : |l - z| ≤ max |l - z| |u - z| := le_max_left _ _
    linarith [hx.1]
  · have h1 : u - z ≤ |u - z| := le_abs_self _
    have h2 : |u - z| ≤ max |l - z| |u - z| := le_max_right _ _
    linarith [hx.2]

private lemma nearSq_le_sqDist (b : Box) (z q : Point) (hq : q ∈ b.area) :
    nearSq b z ≤ sqDist q z := by
  unfold nearSq sqDist
  have h1 : (near b.lo.1 b.hi.1 z.1) ^ 2 ≤ (q.1 - z.1) ^ 2 := by
    have ha := near_le_abs (z := z.1) ⟨hq.1.1, hq.2.1⟩
    have hsq := sq_le_sq' (by linarith [near_nonneg b.lo.1 b.hi.1 z.1, abs_nonneg (q.1 - z.1)]) ha
    simpa [sq_abs] using hsq
  have h2 : (near b.lo.2 b.hi.2 z.2) ^ 2 ≤ (q.2 - z.2) ^ 2 := by
    have ha := near_le_abs (z := z.2) ⟨hq.1.2, hq.2.2⟩
    have hsq := sq_le_sq' (by linarith [near_nonneg b.lo.2 b.hi.2 z.2, abs_nonneg (q.2 - z.2)]) ha
    simpa [sq_abs] using hsq
  linarith

private lemma sqDist_le_farSq (b : Box) (z q : Point) (hq : q ∈ b.area) :
    sqDist q z ≤ farSq b z := by
  unfold sqDist farSq
  have h1 : (q.1 - z.1) ^ 2 ≤ (far b.lo.1 b.hi.1 z.1) ^ 2 := by
    have ha := abs_le_far (z := z.1) ⟨hq.1.1, hq.2.1⟩
    have hsq := sq_le_sq' (by linarith [abs_nonneg (q.1 - z.1)]) ha
    simpa [sq_abs] using hsq
  have h2 : (q.2 - z.2) ^ 2 ≤ (far b.lo.2 b.hi.2 z.2) ^ 2 := by
    have ha := abs_le_far (z := z.2) ⟨hq.1.2, hq.2.2⟩
    have hsq := sq_le_sq' (by linarith [abs_nonneg (q.2 - z.2)]) ha
    simpa [sq_abs] using hsq
  linarith

private lemma sqDist_comm (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

private lemma exists_corner_farSq (b : Box) (z : Point) :
    ∃ q ∈ b.area, sqDist q z = farSq b z := by
  let x : ℝ := if |b.lo.1 - z.1| ≤ |b.hi.1 - z.1| then b.hi.1 else b.lo.1
  let y : ℝ := if |b.lo.2 - z.2| ≤ |b.hi.2 - z.2| then b.hi.2 else b.lo.2
  refine ⟨(x, y), ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · dsimp only [x]; split_ifs; exact b.ordered.1; exact le_rfl
    · dsimp only [y]; split_ifs; exact b.ordered.2; exact le_rfl
    · dsimp only [x]; split_ifs; exact le_rfl; exact b.ordered.1
    · dsimp only [y]; split_ifs; exact le_rfl; exact b.ordered.2
  · unfold sqDist farSq far
    have hx : (x - z.1) ^ 2 = (max |b.lo.1 - z.1| |b.hi.1 - z.1|) ^ 2 := by
      dsimp only [x]
      split_ifs with h
      · rw [max_eq_right h, sq_abs]
      · rw [max_eq_left (le_of_not_ge h), sq_abs]
    have hy : (y - z.2) ^ 2 = (max |b.lo.2 - z.2| |b.hi.2 - z.2|) ^ 2 := by
      dsimp only [y]
      split_ifs with h
      · rw [max_eq_right h, sq_abs]
      · rw [max_eq_left (le_of_not_ge h), sq_abs]
    rw [hx, hy]

private lemma box_area_eq_prod (b : Box) :
    b.area = Icc b.lo.1 b.hi.1 ×ˢ Icc b.lo.2 b.hi.2 := by
  ext ⟨x, y⟩
  simp [Box.area, Prod.le_def]

private lemma box_area_isConvex (b : Box) : Convex ℝ b.area := by
  rw [box_area_eq_prod]
  exact (convex_Icc _ _).prod (convex_Icc _ _)

private lemma box_area_isClosed (b : Box) : IsClosed b.area := by
  rw [box_area_eq_prod]
  exact isClosed_Icc.prod isClosed_Icc

private lemma box_area_joinedIn (b : Box) {S : Set Point} (hsub : b.area ⊆ S)
    {q₁ q₂ : Point} (hq₁ : q₁ ∈ b.area) (hq₂ : q₂ ∈ b.area) :
    JoinedIn S q₁ q₂ := by
  have hpc : IsPathConnected b.area := (box_area_isConvex b).isPathConnected ⟨q₁, hq₁⟩
  exact (hpc.joinedIn q₁ hq₁ q₂ hq₂).mono hsub

private lemma visits_inside_subset_pathComponent {n : ℕ} (B : Fin n → Box) (r : ℝ)
    (locked : Finset Point) (p : Point) (hBroom : ∀ i, (B i).area ⊆ room r) :
    ∀ i, Visits B (fun j => inside r locked (B j)) p i →
      (B i).area ⊆ pathComponentIn (free r locked) p := by
  have hsub_free : ∀ j, inside r locked (B j) → (B j).area ⊆ free r locked := by
    intro j hj q hq
    refine ⟨hBroom j hq, fun z hz => ?_⟩
    exact (hj z hz).trans (nearSq_le_sqDist (B j) z q hq)
  intro i hvis
  induction hvis with
  | start j hok hp =>
    intro q hq
    exact box_area_joinedIn (B j) (hsub_free j hok) hp hq
  | step _ hok hne ih =>
    rename_i i₁ j₁ _
    obtain ⟨w, hwi, hwj⟩ := hne
    intro q hq
    exact (ih hwi).trans (box_area_joinedIn (B j₁) (hsub_free j₁ hok) hwj hq)

private lemma pathComponent_subset_visits_possible {n : ℕ} (B : Fin n → Box) (r : ℝ)
    (locked : Finset Point) (p : Point)
    (hcover : ∀ q ∈ room r, ∃ i, q ∈ (B i).area)
    {q : Point} (hq : q ∈ pathComponentIn (free r locked) p) :
    ∃ i, Visits B (fun j => possible r locked (B j)) p i ∧ q ∈ (B i).area := by
  obtain ⟨γ, hγ⟩ := hq
  let ok : Fin n → Prop := fun j => possible r locked (B j)
  let U_yes : Set Point := ⋃ i ∈ {j : Fin n | Visits B ok p j}, (B i).area
  let U_no : Set Point := ⋃ i ∈ {j : Fin n | ¬ Visits B ok p j ∧ ok j}, (B i).area
  have hUyes_closed : IsClosed U_yes :=
    (Set.toFinite _).isClosed_biUnion fun i _ => box_area_isClosed (B i)
  have hUno_closed : IsClosed U_no :=
    (Set.toFinite _).isClosed_biUnion fun i _ => box_area_isClosed (B i)
  have hdisj : Disjoint U_yes U_no := by
    rw [Set.disjoint_left]
    intro x hxy hxn
    simp only [U_yes, Set.mem_iUnion] at hxy
    simp only [U_no, Set.mem_iUnion] at hxn
    obtain ⟨i, hi_vis, hxi⟩ := hxy
    obtain ⟨j, ⟨hj_nvis, hj_ok⟩, hxj⟩ := hxn
    exact hj_nvis (Visits.step hi_vis hj_ok ⟨x, hxi, hxj⟩)
  have hpoint_ok : ∀ x ∈ free r locked, ∀ i, x ∈ (B i).area → ok i := by
    intro x hx i hxi z hz
    exact (hx.2 z hz).trans (sqDist_le_farSq (B i) z x hxi)
  have hrange_sub : Set.range γ ⊆ U_yes ∪ U_no := by
    rintro _ ⟨t, rfl⟩
    have hgt : γ t ∈ free r locked := hγ t
    obtain ⟨i, hi⟩ := hcover (γ t) hgt.1
    have hoki : ok i := hpoint_ok (γ t) hgt i hi
    by_cases hvis : Visits B ok p i
    · left
      exact Set.mem_biUnion hvis hi
    · right
      exact Set.mem_biUnion ⟨hvis, hoki⟩ hi
  have hp_mem_yes : p ∈ Set.range γ ∩ U_yes := by
    have hp_free : p ∈ free r locked := by
      have := hγ 0
      rwa [γ.source] at this
    obtain ⟨i₀, hi₀⟩ := hcover p hp_free.1
    have hoki₀ : ok i₀ := hpoint_ok p hp_free i₀ hi₀
    exact ⟨⟨0, γ.source⟩, Set.mem_biUnion (Visits.start i₀ hoki₀ hi₀) hi₀⟩
  have hpre : IsPreconnected (Set.range γ) := by
    simpa [Set.image_univ] using
      (isPreconnected_univ : IsPreconnected (Set.univ : Set unitInterval)).image γ
        γ.continuous.continuousOn
  have hsub_yes_or_no := isPreconnected_iff_subset_of_disjoint_closed.mp hpre
    U_yes U_no hUyes_closed hUno_closed hrange_sub (by rw [hdisj.inter_eq, Set.inter_empty])
  have hsub_yes : Set.range γ ⊆ U_yes := by
    rcases hsub_yes_or_no with h | h
    · exact h
    · exfalso
      exact Set.disjoint_left.mp hdisj hp_mem_yes.2 (h hp_mem_yes.1)
  have hq_yes : q ∈ U_yes := hsub_yes ⟨1, γ.target⟩
  simp only [U_yes, Set.mem_iUnion] at hq_yes
  rcases hq_yes with ⟨i, hi, hqi⟩
  exact ⟨i, hi, hqi⟩

private theorem proof_main :
    (∀ {n : ℕ} (B : Fin n → Box) (r : ℝ) (locked : Finset Point) (p : Point),
      p ∈ free r locked → (∀ i, (B i).area ⊆ room r) →
      (∀ q ∈ room r, ∃ i, q ∈ (B i).area) → ∀ l u : ℝ,
      (l ≤ 0 ∨ ∃ i, Visits B (fun j => inside r locked (B j)) p i ∧ l ≤ Real.sqrt (farSq (B i) p)) →
      (∀ i, Visits B (fun j => possible r locked (B j)) p i → Real.sqrt (farSq (B i) p) ≤ u) →
      l ≤ travel r locked p ∧ travel r locked p ≤ u) ∧
    (∀ {N : ℕ} (r : ℝ) (c : Fin N → Point) (lo hi : Fin N → ℝ),
      (∀ i, lo i ≤ travel r (others c i) (c i) ∧ travel r (others c i) (c i) ≤ hi i) →
      (N : ℝ)⁻¹ * ∑ i, lo i ≤ meanTravel r c ∧ meanTravel r c ≤ (N : ℝ)⁻¹ * ∑ i, hi i) := by
  refine ⟨?_, ?_⟩
  · intro n B r locked p hp hBroom hcover l u hl hu
    have hupper : ∀ q ∈ pathComponentIn (free r locked) p, Real.sqrt (sqDist p q) ≤ u := by
      intro q hq
      obtain ⟨i, hvis, hqi⟩ := pathComponent_subset_visits_possible B r locked p hcover hq
      have hsq : sqDist p q ≤ farSq (B i) p := by
        rw [sqDist_comm]
        exact sqDist_le_farSq (B i) p q hqi
      exact (Real.sqrt_le_sqrt hsq).trans (hu i hvis)
    have hbdd : BddAbove ((fun q => Real.sqrt (sqDist p q)) '' pathComponentIn (free r locked) p) :=
      ⟨u, by rintro _ ⟨q, hq, rfl⟩; exact hupper q hq⟩
    have hp_self : p ∈ pathComponentIn (free r locked) p := mem_pathComponentIn_self hp
    refine ⟨?_, ?_⟩
    · rcases hl with hl0 | ⟨i, hvis, hli⟩
      · have h0 : Real.sqrt (sqDist p p) = 0 := by simp [sqDist]
        calc l ≤ 0 := hl0
          _ = Real.sqrt (sqDist p p) := h0.symm
          _ ≤ travel r locked p := le_csSup hbdd ⟨p, hp_self, rfl⟩
      · obtain ⟨q, hqi, hqfar⟩ := exists_corner_farSq (B i) p
        have hq_mem : q ∈ pathComponentIn (free r locked) p :=
          visits_inside_subset_pathComponent B r locked p hBroom i hvis hqi
        have hqfar' : sqDist p q = farSq (B i) p := by
          rw [sqDist_comm]
          exact hqfar
        calc l ≤ Real.sqrt (farSq (B i) p) := hli
          _ = Real.sqrt (sqDist p q) := by rw [hqfar']
          _ ≤ travel r locked p := le_csSup hbdd ⟨q, hq_mem, rfl⟩
    · refine csSup_le ⟨Real.sqrt (sqDist p p), p, hp_self, rfl⟩ ?_
      rintro _ ⟨q, hq, rfl⟩
      exact hupper q hq
  · intro N r c lo hi hbound
    unfold meanTravel
    have hN : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
    refine ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hbound i).1) hN,
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hbound i).2) hN⟩

end OMA.P_mo_128197

theorem OMA.solution : type_of% @OMA.S_mo_128197.main :=
  OMA.P_mo_128197.proof_main
