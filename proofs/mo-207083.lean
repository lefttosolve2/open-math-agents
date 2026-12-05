import OMAStatements.S_mo_207083

open Set

private abbrev Plane := Fin 2 → ℝ

private theorem splitConvexPiece {s : Set Plane} (hs : Convex ℝ s)
    (hi : s.Infinite) :
    ∃ A B : Set Plane, A.Nonempty ∧ B.Nonempty ∧ Convex ℝ A ∧ Convex ℝ B ∧
      Disjoint A B ∧ A ∪ B = s := by
  obtain ⟨x, hx⟩ := hi.nonempty
  have hex : ∃ y ∈ s, y ≠ x := by
    by_contra! h
    exact hi ((finite_singleton x).subset fun y hy => mem_singleton_iff.mpr (h y hy))
  obtain ⟨y, hy, hyx⟩ := hex
  have hk : ∃ k : Fin 2, x k ≠ y k := by
    by_contra! h
    exact hyx (funext h).symm
  obtain ⟨k, hk⟩ := hk
  let f : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun z => z k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hlt : ∃ p ∈ s, ∃ q ∈ s, f p < f q := by
    rcases lt_or_gt_of_ne hk with h | h
    · exact ⟨x, hx, y, hy, h⟩
    · exact ⟨y, hy, x, hx, h⟩
  obtain ⟨p, hp, q, hq, hpq⟩ := hlt
  let A := s ∩ f ⁻¹' Iic (f p)
  let B := s ∩ f ⁻¹' Ioi (f p)
  refine ⟨A, B, ⟨p, hp, (show f p ≤ f p from le_rfl)⟩, ⟨q, hq, hpq⟩, ?_, ?_, ?_, ?_⟩
  · exact hs.inter ((convex_Iic (𝕜 := ℝ) (f p)).linear_preimage f)
  · exact hs.inter ((convex_Ioi (𝕜 := ℝ) (f p)).linear_preimage f)
  · refine disjoint_left.mpr ?_
    intro z ha hb
    have hle : f z ≤ f p := ha.2
    have hgt : f p < f z := hb.2
    exact (not_lt_of_ge hle) hgt
  · ext z
    constructor
    · rintro (ha | hb)
      · exact ha.1
      · exact hb.1
    · intro hz
      rcases le_or_gt (f z) (f p) with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩

private theorem insertDisjointPiece [DecidableEq (Set Plane)]
    {Q : Finset (Set Plane)} {s : Set Plane} (hs : s.Nonempty)
    (hQ : (Q : Set (Set Plane)).PairwiseDisjoint id)
    (hd : ∀ t ∈ Q, Disjoint s t) :
    (insert s Q).card = Q.card + 1 ∧
      ((insert s Q : Finset (Set Plane)) : Set (Set Plane)).PairwiseDisjoint id := by
  have hnew : s ∉ Q := fun h => by
    obtain ⟨x, hx⟩ := hs
    exact disjoint_left.mp (hd s h) hx hx
  refine ⟨Finset.card_insert_of_notMem hnew, ?_⟩
  intro a ha b hb hab
  change Disjoint a b
  change a ∈ insert s Q at ha
  change b ∈ insert s Q at hb
  rcases Finset.mem_insert.mp ha with rfl | haQ
  · rcases Finset.mem_insert.mp hb with rfl | hbQ
    · exact (hab rfl).elim
    · exact hd b hbQ
  · rcases Finset.mem_insert.mp hb with rfl | hbQ
    · exact (hd a haQ).symm
    · exact hQ haQ hbQ hab

private theorem addConvexPiece {n : ℕ} {P : Fin n → Set Plane} {X : Set Plane}
    (hX : X.Infinite) {Q : Finset (Set Plane)}
    (hgood : ∀ s ∈ Q, s.Nonempty ∧ Convex ℝ s ∧ ∃ i, s ⊆ P i)
    (hdisj : (Q : Set (Set Plane)).PairwiseDisjoint id)
    (hcover : ⋃₀ (Q : Set (Set Plane)) = X) :
    ∃ R : Finset (Set Plane), R.card = Q.card + 1 ∧
      (∀ s ∈ R, s.Nonempty ∧ Convex ℝ s ∧ ∃ i, s ⊆ P i) ∧
      (R : Set (Set Plane)).PairwiseDisjoint id ∧
      ⋃₀ (R : Set (Set Plane)) = X := by
  classical
  have hlarge : ∃ s ∈ Q, s.Infinite := by
    by_contra! h
    exact hX (hcover ▸ Q.finite_toSet.sUnion h)
  obtain ⟨s, hs, hinf⟩ := hlarge
  obtain ⟨_, hconv, i, hi⟩ := hgood s hs
  obtain ⟨A, B, hA, hB, hcA, hcB, hAB, hunion⟩ := splitConvexPiece hconv hinf
  have hAs : A ⊆ s := hunion ▸ subset_union_left
  have hBs : B ⊆ s := hunion ▸ subset_union_right
  let T := Q.erase s
  have hT : ∀ t ∈ T, t ≠ s ∧ t ∈ Q := fun _ ht => Finset.mem_erase.mp ht
  have hdT : (T : Set (Set Plane)).PairwiseDisjoint id :=
    fun _ ha _ hb hab => hdisj (hT _ ha).2 (hT _ hb).2 hab
  have hst : ∀ t ∈ T, Disjoint s t :=
    fun t ht => hdisj hs (hT t ht).2 (hT t ht).1.symm
  obtain ⟨hcardB, hdB⟩ := insertDisjointPiece hB hdT
    (fun t ht => (hst t ht).mono_left hBs)
  obtain ⟨hcardA, hdA⟩ := insertDisjointPiece hA hdB (by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hAB
    · exact (hst t ht).mono_left hAs)
  refine ⟨insert A (insert B T), ?_, ?_, hdA, ?_⟩
  · rw [hcardA, hcardB, Finset.card_erase_add_one hs]
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨hA, hcA, i, hAs.trans hi⟩
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨hB, hcB, i, hBs.trans hi⟩
    exact hgood t (hT t ht).2
  · rw [Finset.coe_insert, Finset.coe_insert, sUnion_insert, sUnion_insert,
      ← union_assoc, hunion, ← sUnion_insert, ← Finset.coe_insert,
      Finset.insert_erase hs, hcover]

theorem OMA.solution : type_of% @OMA.S_mo_207083.main := by
  classical
  intro n X Y P hX hconv _ hXY hP hdisj hcover
  let C := fun i => X ∩ P i
  let Q := (Finset.univ.filter fun i => (C i).Nonempty).image C
  have hmem : ∀ s, s ∈ Q ↔ ∃ i, (C i).Nonempty ∧ C i = s := by
    intro s
    simp [Q, Finset.mem_image]
  have hgood : ∀ s ∈ Q, s.Nonempty ∧ Convex ℝ s ∧ ∃ i, s ⊆ P i := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := (hmem s).mp hs
    exact ⟨hi, hconv.inter (hP i).2, i, inter_subset_right⟩
  have hQdisj : (Q : Set (Set Plane)).PairwiseDisjoint id := by
    intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := (hmem a).mp ha
    obtain ⟨j, _, rfl⟩ := (hmem b).mp hb
    have hij : i ≠ j := fun h => hab (congrArg C h)
    exact (hdisj hij).mono inter_subset_right inter_subset_right
  have hQcover : ⋃₀ (Q : Set (Set Plane)) = X := by
    ext x
    rw [mem_sUnion]
    constructor
    · rintro ⟨s, hs, hx⟩
      obtain ⟨i, _, rfl⟩ := (hmem s).mp hs
      exact hx.1
    · intro hx
      have hy : x ∈ ⋃ i, P i := hcover.symm ▸ hXY hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      exact ⟨C i, (hmem (C i)).mpr ⟨i, ⟨x, hx, hi⟩, rfl⟩, hx, hi⟩
  have hcard : Q.card ≤ n := calc
    Q.card ≤ (Finset.univ.filter fun i => (C i).Nonempty).card := Finset.card_image_le
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp
  have refineBy : ∀ k : ℕ, ∃ R : Finset (Set Plane), R.card = Q.card + k ∧
      (∀ s ∈ R, s.Nonempty ∧ Convex ℝ s ∧ ∃ i, s ⊆ P i) ∧
      (R : Set (Set Plane)).PairwiseDisjoint id ∧
      ⋃₀ (R : Set (Set Plane)) = X := by
    intro k
    induction k with
    | zero => exact ⟨Q, rfl, hgood, hQdisj, hQcover⟩
    | succ k ih =>
      obtain ⟨R, hRcard, hRgood, hRdisj, hRcover⟩ := ih
      obtain ⟨S, hScard, hSgood, hSdisj, hScover⟩ :=
        addConvexPiece hX hRgood hRdisj hRcover
      exact ⟨S, hScard.trans (congrArg Nat.succ hRcard), hSgood, hSdisj, hScover⟩
  obtain ⟨R, hRcard, hRgood, hRdisj, hRcover⟩ := refineBy (n - Q.card)
  exact ⟨R, hRcard.trans (Nat.add_sub_of_le hcard), hRgood, hRdisj, hRcover⟩
