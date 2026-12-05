import OMAStatements.S_arxiv_2403_19804

namespace OMA.S_arxiv_2403_19804


private theorem F_head {μ : ℕ} {l : List ℕ}
    (hpos : 1 ≤ l.length) (hhead : l.head? = some μ) : l[0]'(by omega) = μ := by
  cases l with
  | nil => simp at hpos
  | cons a t =>
    have ha : a = μ := by simpa using hhead
    subst a
    simp

private theorem F_step_le {n ν μ η : ℕ} {l : List ℕ} (h : l ∈ F n ν μ η) :
    ∀ i (hi : i + 1 < l.length), l[i + 1] ≤ l[i] := by
  change 1 ≤ l.length ∧ l.length ≤ 2 * n ∧ l.head? = some μ ∧
    (∀ m ∈ l, ν ≤ m ∧ m ≤ μ) ∧
    (∀ i (h : i + 1 < l.length), if Even (i + η) then l[i + 1] < l[i] else l[i + 1] ≤ l[i]) at h
  rcases h with ⟨_, _, _, _, hstep⟩
  intro i hi
  by_cases he : Even (i + η)
  · have hh := hstep i hi
    simp [he] at hh
    omega
  · have hh := hstep i hi
    simp [he] at hh
    exact hh

private theorem F_get_even_bound {n ν μ η : ℕ} {l : List ℕ}
    (hη : η = 1 ∨ η = 2) (h : l ∈ F n ν μ η) :
    ∀ i (hi : 2 * i < l.length), l[2 * i]'hi + i ≤ μ := by
  change 1 ≤ l.length ∧ l.length ≤ 2 * n ∧ l.head? = some μ ∧
    (∀ m ∈ l, ν ≤ m ∧ m ≤ μ) ∧
    (∀ i (h : i + 1 < l.length), if Even (i + η) then l[i + 1] < l[i] else l[i + 1] ≤ l[i]) at h
  rcases h with ⟨hpos, _, hhead, _, hstep⟩
  cases l with
  | nil => simp at hpos
  | cons a t =>
    have ha : a = μ := by simpa using hhead
    subst a
    have hhead0 : (μ :: t)[0]'(by omega) = μ := by simp
    intro i
    induction i with
    | zero =>
      intro _
      simp [hhead0]
    | succ i ih =>
      intro hi
      have hprev : 2 * i < (μ :: t).length := by omega
      have hstep0 := hstep (2 * i) (by omega)
      have hstep1 := hstep (2 * i + 1) (by omega)
      have hdec : (μ :: t)[2 * i + 2]'(by omega) < (μ :: t)[2 * i]'(by omega) := by
        rcases hη with hη | hη
        · subst η
          have hodd : ¬ Even (2 * i + 1) := by rw [even_iff_two_dvd]; omega
          have heven : Even (2 * i + 2) := by rw [even_iff_two_dvd]; omega
          simp [hodd, heven, List.getElem_cons_succ] at hstep0 hstep1 ⊢
          omega
        · subst η
          have heven : Even (2 * i + 2) := by rw [even_iff_two_dvd]; omega
          have hodd : ¬ Even (2 * i + 3) := by rw [even_iff_two_dvd]; omega
          simp [heven, hodd] at hstep0 hstep1
          simp only [show 2 * i + 2 = (2 * i + 1) + 1 by omega,
            List.getElem_cons_succ]
          omega
      have hidx : 2 * (i + 1) = 2 * i + 2 := by omega
      have hdec' : (μ :: t)[2 * (i + 1)]'(by omega) < (μ :: t)[2 * i]'(by omega) := by
        simpa [hidx] using hdec
      have hbound := ih hprev
      omega

private theorem F_length_le {n ν μ η : ℕ} {l : List ℕ}
    (hη : η = 1 ∨ η = 2) (h : l ∈ F n ν μ η) : l.length ≤ 2 * (μ - ν) + 2 := by
  change 1 ≤ l.length ∧ l.length ≤ 2 * n ∧ l.head? = some μ ∧
    (∀ m ∈ l, ν ≤ m ∧ m ≤ μ) ∧
    (∀ i (h : i + 1 < l.length), if Even (i + η) then l[i + 1] < l[i] else l[i + 1] ≤ l[i]) at h
  rcases h with ⟨hpos, _, hhead, hmem, _⟩
  have hνμ : ν ≤ μ := by
    have hμmem : μ ∈ l := by
      have h0 := F_head hpos hhead
      have h0mem : l[0]'(by omega) ∈ l := List.getElem_mem (by omega)
      rw [h0] at h0mem
      exact h0mem
    exact (hmem μ hμmem).1
  let d := μ - ν
  have hd : ν + d = μ := Nat.add_sub_of_le hνμ
  by_contra hbad
  have hi : 2 * (d + 1) < l.length := by omega
  have hb := F_get_even_bound hη ⟨hpos, by omega, hhead, hmem, by assumption⟩ (d + 1) hi
  have hlow : ν ≤ l[2 * (d + 1)]'hi := by
    have hm := (List.forall_mem_iff_getElem.mp hmem) (2 * (d + 1)) hi
    exact hm.1
  omega

private theorem F_length_le_two {n ν μ : ℕ} {l : List ℕ}
    (h : l ∈ F n ν μ 2) : l.length ≤ 2 * (μ - ν) + 1 := by
  change 1 ≤ l.length ∧ l.length ≤ 2 * n ∧ l.head? = some μ ∧
    (∀ m ∈ l, ν ≤ m ∧ m ≤ μ) ∧
    (∀ i (h : i + 1 < l.length), if Even (i + 2) then l[i + 1] < l[i] else l[i + 1] ≤ l[i]) at h
  rcases h with ⟨hpos, _, hhead, hmem, hstep⟩
  have hνμ : ν ≤ μ := by
    have hμmem : μ ∈ l := by
      have h0 := F_head hpos hhead
      have h0mem : l[0]'(by omega) ∈ l := List.getElem_mem (by omega)
      rw [h0] at h0mem
      exact h0mem
    exact (hmem μ hμmem).1
  let d := μ - ν
  have hd : ν + d = μ := Nat.add_sub_of_le hνμ
  by_contra hbad
  have hi : 2 * d + 1 < l.length := by omega
  have hb := F_get_even_bound (η := 2) (by simp) ⟨hpos, by omega, hhead, hmem, hstep⟩ d (by omega)
  have hstrict : l[2 * d + 1] < l[2 * d] := by
    have hs := hstep (2 * d) (by omega)
    have he : Even (2 * d + 2) := by rw [even_iff_two_dvd]; omega
    simpa [he] using hs
  have hlow : ν ≤ l[2 * d + 1]'(by omega) := by
    exact (List.forall_mem_iff_getElem.mp hmem) (2 * d + 1) (by omega) |>.1
  omega

private theorem F_sortedGE {n ν μ η : ℕ} {l : List ℕ} (h : l ∈ F n ν μ η) : l.SortedGE := by
  apply List.sortedGE_iff_isChain.mpr
  rw [List.isChain_iff_getElem]
  intro i hi
  exact F_step_le h i hi

private theorem F_tail_one {n ν μ y : ℕ} {s : List ℕ}
    (h : μ :: y :: s ∈ F n ν μ 1) : y :: s ∈ F n ν y 2 := by
  have hsrt := F_sortedGE h
  simp [F] at h ⊢
  rcases h with ⟨hlen, hdata, hstep⟩
  rcases hdata with ⟨hνμ, ⟨hνy, hyμ⟩, hmems⟩
  refine ⟨by omega, ⟨hνy, ?_⟩, ?_⟩
  · have hle : ∀ i (hi : i < s.length), s[i] ≤ y := by
      intro i hi
      have hidx : i + 2 < (μ :: y :: s).length := by simp; omega
      have hhead : 1 < (μ :: y :: s).length := by simp
      have hh := hsrt.getElem_ge_getElem_of_le (i := i + 2) (j := 1) (hi := hidx) (hj := hhead) (by omega)
      simpa using hh
    exact List.forall_mem_iff_getElem.mpr (by
      intro i hi
      have hmemi := (List.forall_mem_iff_getElem.mp hmems) i hi
      exact ⟨hmemi.1, hle i hi⟩)
  · intro i hi
    have hh := hstep (i + 1) (by omega)
    simpa [Nat.add_assoc, List.getElem_cons_succ] using hh

private theorem F_tail_two {n ν μ y : ℕ} {s : List ℕ}
    (h : μ :: y :: s ∈ F n ν μ 2) : y :: s ∈ F n ν y 1 := by
  have hsrt := F_sortedGE h
  simp [F] at h ⊢
  rcases h with ⟨hlen, hdata, hstep⟩
  rcases hdata with ⟨hνμ, ⟨hνy, hyμ⟩, hmems⟩
  refine ⟨by omega, ⟨hνy, ?_⟩, ?_⟩
  · have hle : ∀ i (hi : i < s.length), s[i] ≤ y := by
      intro i hi
      have hidx : i + 2 < (μ :: y :: s).length := by simp; omega
      have hhead : 1 < (μ :: y :: s).length := by simp
      have hh := hsrt.getElem_ge_getElem_of_le (i := i + 2) (j := 1) (hi := hidx) (hj := hhead) (by omega)
      simpa using hh
    exact List.forall_mem_iff_getElem.mpr (by
      intro i hi
      have hmemi := (List.forall_mem_iff_getElem.mp hmems) i hi
      exact ⟨hmemi.1, hle i hi⟩)
  · intro i hi
    have hh := hstep (i + 1) (by omega)
    have he : Even (i + 3) ↔ Even (i + 1) := by
      change Even ((i + 1) + 2) ↔ Even (i + 1)
      rw [Nat.even_add']
      have hnot : ¬ Odd (2 : ℕ) := by norm_num [Nat.odd_iff]
      simpa [hnot, Nat.not_odd_iff_even]
    simpa [Nat.add_assoc, he, List.getElem_cons_succ] using hh

private theorem F_finite (n ν μ η : ℕ) : (F n ν μ η).Finite := by
  let α := Fin (μ + 1)
  let f : List α → List ℕ := fun l => l.map Fin.val
  have hS : {l : List α | l.length ≤ 2 * n}.Finite := by
    simpa [α] using List.finite_length_le α (2 * n)
  have hI : (f '' {l : List α | l.length ≤ 2 * n}).Finite := hS.image f
  apply hI.subset
  intro l hl
  change l ∈ F n ν μ η at hl
  change 1 ≤ l.length ∧ l.length ≤ 2 * n ∧ l.head? = some μ ∧
    (∀ m ∈ l, ν ≤ m ∧ m ≤ μ) ∧
    (∀ i (h : i + 1 < l.length), if Even (i + η) then l[i + 1] < l[i] else l[i + 1] ≤ l[i]) at hl
  rcases hl with ⟨_, hlen, _, hmem, _⟩
  let lift : {x : ℕ // x ∈ l} → α := fun x => ⟨x.val, Nat.lt_succ_of_le (hmem x.val x.property).2⟩
  refine ⟨(l.attach.map lift), ?_, ?_⟩
  · simpa [lift, α] using hlen
  · simp [f, lift]



private theorem F_prepend_one {n ν μ y : ℕ} {l : List ℕ}
    (hν1 : 1 ≤ ν) (hνy : ν ≤ y) (hyμ : y ≤ μ) (hμn : μ ≤ n)
    (hl : l ∈ F n ν y 2) : μ :: l ∈ F n ν μ 1 := by
  have hmax := F_length_le_two hl
  have hbound : l.length + 1 ≤ 2 * n := by
    have hd : ν + (y - ν) = y := Nat.add_sub_of_le hνy
    omega
  change 1 ≤ l.length ∧ l.length ≤ 2 * n ∧ l.head? = some y ∧
    (∀ m ∈ l, ν ≤ m ∧ m ≤ y) ∧
    (∀ i (h : i + 1 < l.length), if Even (i + 2) then l[i + 1] < l[i] else l[i + 1] ≤ l[i]) at hl
  change 1 ≤ (μ :: l).length ∧ (μ :: l).length ≤ 2 * n ∧ (μ :: l).head? = some μ ∧
    (∀ m ∈ μ :: l, ν ≤ m ∧ m ≤ μ) ∧
    (∀ i (h : i + 1 < (μ :: l).length), if Even (i + 1) then (μ :: l)[i + 1] < (μ :: l)[i] else (μ :: l)[i + 1] ≤ (μ :: l)[i])
  rcases hl with ⟨hpos, _, hhead, hmem, hstep⟩
  have hzero : l[0]'(by omega) = y := by
    cases l with
    | nil => simp at hpos
    | cons a t =>
      have ha : a = y := by simpa using hhead
      subst a
      simp
  refine ⟨by simp, ?_, by simp, ?_, ?_⟩
  · simpa using hbound
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨by omega, le_rfl⟩
    · have hx' := hmem x hx
      exact ⟨hx'.1, hx'.2.trans hyμ⟩
  · intro i hi
    cases i with
    | zero =>
      have he : ¬ Even (0 + 1) := by norm_num
      simp [he, hzero, hyμ]
    | succ i =>
      have hcond : i + 2 ≤ l.length := by simpa [Nat.add_assoc] using hi
      have hstepi := hstep i (by omega)
      simpa [Nat.add_assoc, List.getElem_cons_succ] using hstepi

private theorem F_prepend_two {n ν μ y : ℕ} {l : List ℕ}
    (hν1 : 1 ≤ ν) (hνy : ν ≤ y) (hyμ : y < μ) (hμn : μ ≤ n)
    (hl : l ∈ F n ν y 1) : μ :: l ∈ F n ν μ 2 := by
  have hmax := F_length_le (by simp) hl
  have hbound : l.length + 1 ≤ 2 * n := by
    have hd : ν + (y - ν) = y := Nat.add_sub_of_le hνy
    omega
  change 1 ≤ l.length ∧ l.length ≤ 2 * n ∧ l.head? = some y ∧
    (∀ m ∈ l, ν ≤ m ∧ m ≤ y) ∧
    (∀ i (h : i + 1 < l.length), if Even (i + 1) then l[i + 1] < l[i] else l[i + 1] ≤ l[i]) at hl
  change 1 ≤ (μ :: l).length ∧ (μ :: l).length ≤ 2 * n ∧ (μ :: l).head? = some μ ∧
    (∀ m ∈ μ :: l, ν ≤ m ∧ m ≤ μ) ∧
    (∀ i (h : i + 1 < (μ :: l).length), if Even (i + 2) then (μ :: l)[i + 1] < (μ :: l)[i] else (μ :: l)[i + 1] ≤ (μ :: l)[i])
  rcases hl with ⟨hpos, _, hhead, hmem, hstep⟩
  have hzero : l[0]'(by omega) = y := by
    cases l with
    | nil => simp at hpos
    | cons a t =>
      have ha : a = y := by simpa using hhead
      subst a
      simp
  refine ⟨by simp, ?_, by simp, ?_, ?_⟩
  · simpa using hbound
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨by omega, le_rfl⟩
    · have hx' := hmem x hx
      exact ⟨hx'.1, hx'.2.trans (Nat.le_of_lt hyμ)⟩
  · intro i hi
    cases i with
    | zero =>
      have he : Even (0 + 2) := by norm_num
      simp [he, hzero, hyμ]
    | succ i =>
      have hcond : i + 2 ≤ l.length := by simpa [Nat.add_assoc] using hi
      have hstepi := hstep i (by omega)
      have he : Even (i + 3) ↔ Even (i + 1) := by
        change Even ((i + 1) + 2) ↔ Even (i + 1)
        rw [Nat.even_add']
        have hnot : ¬ Odd (2 : ℕ) := by norm_num [Nat.odd_iff]
        simpa [hnot, Nat.not_odd_iff_even]
      simpa [Nat.add_assoc, he, List.getElem_cons_succ] using hstepi


private theorem F_second_bounds {n ν μ y η : ℕ} {s : List ℕ} (h : μ :: y :: s ∈ F n ν μ η) :
    ν ≤ y ∧ y ≤ μ := by
  simp only [F] at h
  rcases h with ⟨_, _, _, hmem, _⟩
  exact hmem y (by simp)

private theorem F_second_lt_two {n ν μ y : ℕ} {s : List ℕ}
    (h : μ :: y :: s ∈ F n ν μ 2) : y < μ := by
  simp only [F] at h
  rcases h with ⟨_, _, _, _, hstep⟩
  have hh := hstep 0 (by simp)
  simpa using hh

private theorem F_decomp_one {n ν μ : ℕ} (hν1 : 1 ≤ ν) (hνμ : ν ≤ μ) (hμn : μ ≤ n) :
    F n ν μ 1 = { [μ] } ∪
      ⋃ y ∈ ((Finset.Icc ν μ : Finset ℕ) : Set ℕ), List.cons μ '' F n ν y 2 := by
  ext l
  simp only [F, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_image,
    Finset.mem_coe, Finset.mem_Icc]
  constructor
  · intro hl
    have hOrig := hl
    cases l with
    | nil => simp at hl
    | cons a t =>
      rcases hl with ⟨_, _, hhead, _, _⟩
      have ha : a = μ := by simpa using hhead
      subst a
      cases t with
      | nil => left; rfl
      | cons y s =>
        right
        have hb := F_second_bounds hOrig
        exact ⟨y, hb, y :: s, F_tail_one hOrig, rfl⟩
  · rintro (hsingle | ⟨y, ⟨hνy, hyμ⟩, ⟨t, ⟨ht, heq⟩⟩⟩)
    · subst l
      simp [hνμ]
      omega
    · subst l
      exact F_prepend_one hν1 hνy hyμ hμn ht

private theorem F_decomp_two {n ν μ : ℕ} (hν1 : 1 ≤ ν) (hνμ : ν ≤ μ) (hμn : μ ≤ n) :
    F n ν μ 2 = { [μ] } ∪
      ⋃ y ∈ ((Finset.Ico ν μ : Finset ℕ) : Set ℕ), List.cons μ '' F n ν y 1 := by
  ext l
  simp only [F, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_image,
    Finset.mem_coe, Finset.mem_Ico]
  constructor
  · intro hl
    have hOrig := hl
    cases l with
    | nil => simp at hl
    | cons a t =>
      rcases hl with ⟨_, _, hhead, _, _⟩
      have ha : a = μ := by simpa using hhead
      subst a
      cases t with
      | nil => left; rfl
      | cons y s =>
        right
        have hνy : ν ≤ y := (F_second_bounds hOrig).1
        have hyμ : y < μ := F_second_lt_two hOrig
        exact ⟨y, ⟨hνy, hyμ⟩, y :: s, F_tail_two hOrig, rfl⟩
  · rintro (hsingle | ⟨y, ⟨hνy, hyμ⟩, ⟨t, ⟨ht, heq⟩⟩⟩)
    · subst l
      simp [hνμ]
      omega
    · subst l
      exact F_prepend_two hν1 hνy hyμ hμn ht


private theorem F_card_one {n ν μ : ℕ} (hν1 : 1 ≤ ν) (hνμ : ν ≤ μ) (hμn : μ ≤ n) :
    (F n ν μ 1).ncard = 1 + ∑ y ∈ Finset.Icc ν μ, (F n ν y 2).ncard := by
  let T : Set ℕ := (Finset.Icc ν μ : Finset ℕ)
  let branch : ℕ → Set (List ℕ) := fun y => List.cons μ '' F n ν y 2
  have hdecomp : F n ν μ 1 = { [μ] } ∪ ⋃ y ∈ T, branch y := by
    simpa [T, branch] using F_decomp_one hν1 hνμ hμn
  have hT : T.Finite := by simp [T]
  have hT_eq : hT.toFinset = Finset.Icc ν μ := by
    ext y
    simp [T]
  have hbranches : ∀ y ∈ T, (branch y).Finite := by
    intro y hy
    exact (F_finite n ν y 2).image (List.cons μ)
  have hpair : T.PairwiseDisjoint branch := by
    intro y hy z hz hyz
    refine Set.disjoint_left.mpr ?_
    intro l hl₁ hl₂
    rcases hl₁ with ⟨t, ht, h₁⟩
    rcases hl₂ with ⟨u, hu, h₂⟩
    have hcons : List.cons μ t = List.cons μ u := h₁.trans h₂.symm
    have htu : t = u := by injection hcons
    subst u
    have hyhead : t.head? = some y := by
      change 1 ≤ t.length ∧ t.length ≤ 2 * n ∧ t.head? = some y ∧ _ at ht
      exact ht.2.2.1
    have hzhead : t.head? = some z := by
      change 1 ≤ t.length ∧ t.length ≤ 2 * n ∧ t.head? = some z ∧ _ at hu
      exact hu.2.2.1
    have hyz' : y = z := Option.some.inj (hyhead.symm.trans hzhead)
    exact hyz hyz'
  have hbranchesFin : (⋃ y ∈ T, branch y).Finite := hT.biUnion hbranches
  have hbranchCard : (⋃ y ∈ T, branch y).ncard =
      ∑ y ∈ Finset.Icc ν μ, (F n ν y 2).ncard := by
    calc
      (⋃ y ∈ T, branch y).ncard = ∑ᶠ y ∈ T, (branch y).ncard :=
        hT.ncard_biUnion hbranches hpair
      _ = ∑ y ∈ Finset.Icc ν μ, (F n ν y 2).ncard := by
        rw [finsum_mem_eq_finite_toFinset_sum _ hT]
        rw [hT_eq]
        apply Finset.sum_congr rfl
        intro y hy
        dsimp [branch]
        exact Set.ncard_image_of_injective _ (by
          intro a b hab
          injection hab)
  have hsingleton : Set.ncard (Set.singleton ([μ] : List ℕ)) = 1 :=
    Set.ncard_singleton ([μ] : List ℕ)
  have hdisj : Disjoint { [μ] } (⋃ y ∈ T, branch y) := by
    refine Set.disjoint_left.mpr ?_
    intro l hsingle hbranch
    simp only [Set.mem_singleton_iff] at hsingle
    rcases Set.mem_iUnion.mp hbranch with ⟨y, hbranch⟩
    rcases Set.mem_iUnion.mp hbranch with ⟨hy, hbranch⟩
    rcases hbranch with ⟨t, ht, heq⟩
    have hpos : 1 ≤ t.length := by
      change 1 ≤ t.length ∧ t.length ≤ 2 * n ∧ t.head? = some y ∧ _ at ht
      exact ht.1
    have hlen : (List.cons μ t).length = 1 := by rw [heq, hsingle]; simp
    simp only [List.length_cons] at hlen
    omega
  calc
    (F n ν μ 1).ncard = ({ [μ] } ∪ ⋃ y ∈ T, branch y).ncard := by rw [hdecomp]
    _ = Set.ncard (Set.singleton ([μ] : List ℕ)) + (⋃ y ∈ T, branch y).ncard :=
      Set.ncard_union_eq hdisj (by simp) hbranchesFin
    _ = 1 + ∑ y ∈ Finset.Icc ν μ, (F n ν y 2).ncard := by
      rw [hbranchCard, hsingleton]


private theorem F_card_two {n ν μ : ℕ} (hν1 : 1 ≤ ν) (hνμ : ν ≤ μ) (hμn : μ ≤ n) :
    (F n ν μ 2).ncard = 1 + ∑ y ∈ Finset.Ico ν μ, (F n ν y 1).ncard := by
  let T : Set ℕ := (Finset.Ico ν μ : Finset ℕ)
  let branch : ℕ → Set (List ℕ) := fun y => List.cons μ '' F n ν y 1
  have hdecomp : F n ν μ 2 = { [μ] } ∪ ⋃ y ∈ T, branch y := by
    simpa [T, branch] using F_decomp_two hν1 hνμ hμn
  have hT : T.Finite := by simp [T]
  have hT_eq : hT.toFinset = Finset.Ico ν μ := by
    ext y
    simp [T]
  have hbranches : ∀ y ∈ T, (branch y).Finite := by
    intro y hy
    exact (F_finite n ν y 1).image (List.cons μ)
  have hpair : T.PairwiseDisjoint branch := by
    intro y hy z hz hyz
    refine Set.disjoint_left.mpr ?_
    intro l hl₁ hl₂
    rcases hl₁ with ⟨t, ht, h₁⟩
    rcases hl₂ with ⟨u, hu, h₂⟩
    have hcons : List.cons μ t = List.cons μ u := h₁.trans h₂.symm
    have htu : t = u := by injection hcons
    subst u
    have hyhead : t.head? = some y := by
      change 1 ≤ t.length ∧ t.length ≤ 2 * n ∧ t.head? = some y ∧ _ at ht
      exact ht.2.2.1
    have hzhead : t.head? = some z := by
      change 1 ≤ t.length ∧ t.length ≤ 2 * n ∧ t.head? = some z ∧ _ at hu
      exact hu.2.2.1
    have hyz' : y = z := Option.some.inj (hyhead.symm.trans hzhead)
    exact hyz hyz'
  have hbranchesFin : (⋃ y ∈ T, branch y).Finite := hT.biUnion hbranches
  have hbranchCard : (⋃ y ∈ T, branch y).ncard =
      ∑ y ∈ Finset.Ico ν μ, (F n ν y 1).ncard := by
    calc
      (⋃ y ∈ T, branch y).ncard = ∑ᶠ y ∈ T, (branch y).ncard :=
        hT.ncard_biUnion hbranches hpair
      _ = ∑ y ∈ Finset.Ico ν μ, (F n ν y 1).ncard := by
        rw [finsum_mem_eq_finite_toFinset_sum _ hT]
        rw [hT_eq]
        apply Finset.sum_congr rfl
        intro y hy
        dsimp [branch]
        exact Set.ncard_image_of_injective _ (by
          intro a b hab
          injection hab)
  have hsingleton : Set.ncard (Set.singleton ([μ] : List ℕ)) = 1 :=
    Set.ncard_singleton ([μ] : List ℕ)
  have hdisj : Disjoint { [μ] } (⋃ y ∈ T, branch y) := by
    refine Set.disjoint_left.mpr ?_
    intro l hsingle hbranch
    simp only [Set.mem_singleton_iff] at hsingle
    rcases Set.mem_iUnion.mp hbranch with ⟨y, hbranch⟩
    rcases Set.mem_iUnion.mp hbranch with ⟨hy, hbranch⟩
    rcases hbranch with ⟨t, ht, heq⟩
    have hpos : 1 ≤ t.length := by
      change 1 ≤ t.length ∧ t.length ≤ 2 * n ∧ t.head? = some y ∧ _ at ht
      exact ht.1
    have hlen : (List.cons μ t).length = 1 := by rw [heq, hsingle]; simp
    simp only [List.length_cons] at hlen
    omega
  calc
    (F n ν μ 2).ncard = ({ [μ] } ∪ ⋃ y ∈ T, branch y).ncard := by rw [hdecomp]
    _ = Set.ncard (Set.singleton ([μ] : List ℕ)) + (⋃ y ∈ T, branch y).ncard :=
      Set.ncard_union_eq hdisj (by simp) hbranchesFin
    _ = 1 + ∑ y ∈ Finset.Ico ν μ, (F n ν y 1).ncard := by
      rw [hbranchCard, hsingleton]


private theorem F_card_one_succ {n ν μ : ℕ} (hν1 : 1 ≤ ν) (hνμ : ν ≤ μ)
    (hμp1n : μ + 1 ≤ n) :
    (F n ν (μ + 1) 1).ncard = (F n ν μ 1).ncard + (F n ν (μ + 1) 2).ncard := by
  have hμn : μ ≤ n := by omega
  rw [F_card_one hν1 (by omega) hμp1n, F_card_one hν1 hνμ hμn]
  rw [Finset.sum_Icc_succ_top (by omega : ν ≤ μ + 1)]
  rw [F_card_two hν1 (by omega) hμp1n]
  omega

private theorem F_card_two_succ {n ν μ : ℕ} (hν1 : 1 ≤ ν) (hνμ : ν ≤ μ)
    (hμp1n : μ + 1 ≤ n) :
    (F n ν (μ + 1) 2).ncard = (F n ν μ 2).ncard + (F n ν μ 1).ncard := by
  have hμn : μ ≤ n := by omega
  rw [F_card_two hν1 (by omega) hμp1n, F_card_two hν1 hνμ hμn]
  rw [Finset.sum_Ico_succ_top hνμ]
  rw [F_card_one hν1 hνμ hμn]
  omega

theorem F_count_all {n ν μ : ℕ} (hν1 : 1 ≤ ν) (hνμ : ν ≤ μ) (hμn : μ ≤ n) :
    (F n ν μ 1).ncard = Nat.fib (2 * (μ - ν) + 3) ∧
      (F n ν μ 2).ncard = Nat.fib (2 * (μ - ν) + 2) := by
  have hAux : ∀ k, ν ≤ k → k ≤ n →
      (F n ν k 1).ncard = Nat.fib (2 * (k - ν) + 3) ∧
        (F n ν k 2).ncard = Nat.fib (2 * (k - ν) + 2) := by
    intro k hνk
    induction k, hνk using Nat.le_induction with
    | base =>
      intro hk
      have hB : (F n ν ν 2).ncard = 1 := by
        rw [F_card_two hν1 le_rfl hk]
        simp
      have hA : (F n ν ν 1).ncard = 2 := by
        rw [F_card_one hν1 le_rfl hk]
        simp [hB]
      have hf2 : Nat.fib 2 = 1 := by decide
      have hf3 : Nat.fib 3 = 2 := by decide
      constructor
      · simpa [hf3] using hA
      · simpa [hf2] using hB
    | succ k hνk ih =>
      intro hk
      have hkprev : k ≤ n := by omega
      rcases ih hkprev with ⟨hAprev, hBprev⟩
      have hAnew := F_card_one_succ hν1 hνk hk
      have hBnew := F_card_two_succ hν1 hνk hk
      have hidxB : 2 * ((k + 1) - ν) + 2 = 2 * (k - ν) + 4 := by omega
      have hidxA : 2 * ((k + 1) - ν) + 3 = 2 * (k - ν) + 5 := by omega
      have hFibB : Nat.fib (2 * (k - ν) + 4) =
          Nat.fib (2 * (k - ν) + 2) + Nat.fib (2 * (k - ν) + 3) := by
        rw [show 2 * (k - ν) + 4 = (2 * (k - ν) + 2) + 2 by omega, Nat.fib_add_two]
      have hFibA : Nat.fib (2 * (k - ν) + 5) =
          Nat.fib (2 * (k - ν) + 3) + Nat.fib (2 * (k - ν) + 4) := by
        rw [show 2 * (k - ν) + 5 = (2 * (k - ν) + 3) + 2 by omega, Nat.fib_add_two]
      constructor
      · calc
          (F n ν (k + 1) 1).ncard = (F n ν k 1).ncard + (F n ν (k + 1) 2).ncard := hAnew
          _ = Nat.fib (2 * (k - ν) + 3) +
                (Nat.fib (2 * (k - ν) + 2) + Nat.fib (2 * (k - ν) + 3)) := by
            rw [hAprev, hBnew, hBprev, hAprev]
          _ = Nat.fib (2 * (k - ν) + 3) + Nat.fib (2 * (k - ν) + 4) := by rw [← hFibB]
          _ = Nat.fib (2 * ((k + 1) - ν) + 3) := by rw [hidxA, ← hFibA]
      · calc
          (F n ν (k + 1) 2).ncard = (F n ν k 2).ncard + (F n ν k 1).ncard := hBnew
          _ = Nat.fib (2 * (k - ν) + 2) + Nat.fib (2 * (k - ν) + 3) := by
            rw [hBprev, hAprev]
          _ = Nat.fib (2 * (k - ν) + 4) := hFibB.symm
          _ = Nat.fib (2 * ((k + 1) - ν) + 2) := by rw [hidxB]
  exact hAux μ hνμ hμn

end OMA.S_arxiv_2403_19804

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_19804.main := by
  intro n ν μ hν1 hνμ hμn
  exact OMA.S_arxiv_2403_19804.F_count_all hν1 hνμ hμn
