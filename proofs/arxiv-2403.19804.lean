import OMAStatements.S_arxiv_2403_19804

open OMA.S_arxiv_2403_19804

private lemma F_finite (n ν μ η : ℕ) : (F n ν μ η).Finite := by
  have hsub : F n ν μ η ⊆ {l : List ℕ | l.length ≤ 2 * n ∧ ∀ m ∈ l, m ≤ μ} := fun l hl =>
    ⟨hl.2.1, fun m hm => (hl.2.2.2.1 m hm).2⟩
  refine Set.Finite.subset ?_ hsub
  have hunion : {l : List ℕ | l.length ≤ 2 * n ∧ ∀ m ∈ l, m ≤ μ} =
      ⋃ k ∈ Finset.range (2 * n + 1),
        (fun f : Fin k → Fin (μ + 1) => List.ofFn (fun i => (f i).val)) '' Set.univ := by
    ext l
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_image, Set.mem_univ,
      true_and]
    constructor
    · rintro ⟨hlen, hbd⟩
      refine ⟨l.length, by omega, fun i => ⟨l[i.val], Nat.lt_succ_of_le (hbd _ (List.getElem_mem _))⟩, ?_⟩
      exact List.ext_getElem (by simp) (fun i h1 h2 => by simp)
    · rintro ⟨k, hk, f, rfl⟩
      refine ⟨by simp; omega, fun m hm => ?_⟩
      rcases List.mem_ofFn.1 hm with ⟨i, rfl⟩
      exact Nat.lt_succ_iff.1 (f i).isLt
  rw [hunion]
  exact (Finset.range (2 * n + 1)).finite_toSet.biUnion fun _ _ => Set.toFinite _

private lemma F_len_bound {ν μ η : ℕ} {l : List ℕ}
    (h1 : 1 ≤ l.length) (hh : l.head? = some μ)
    (hbd : ∀ m ∈ l, ν ≤ m ∧ m ≤ μ)
    (hstep : ∀ i (h : i + 1 < l.length), if Even (i + η) then l[i + 1] < l[i] else l[i + 1] ≤ l[i]) :
    ∀ k (hk : k < l.length), l[k] + (k + (if Even η then 1 else 0)) / 2 ≤ μ := by
  intro k
  induction k with
  | zero =>
    intro hk
    cases l with
    | nil => simp at hk
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst a
      split_ifs <;> simp
  | succ k ih =>
    intro hk
    have hk' : k < l.length := by omega
    have hprev := ih hk'
    have hst := hstep k hk
    by_cases hη : Even η
    · by_cases hk_even : Even k
      · have hke : Even (k + η) := hk_even.add hη
        rw [if_pos hke] at hst
        rw [if_pos hη] at hprev ⊢
        rcases hk_even with ⟨r, rfl⟩
        omega
      · have hko : ¬ Even (k + η) := by
          intro h; apply hk_even
          rcases hη with ⟨a, rfl⟩; rcases h with ⟨b, hb⟩
          exact ⟨b - a, by omega⟩
        rw [if_neg hko] at hst
        rw [if_pos hη] at hprev ⊢
        rw [Nat.not_even_iff_odd] at hk_even
        rcases hk_even with ⟨r, rfl⟩
        omega
    · by_cases hk_even : Even k
      · have hko : ¬ Even (k + η) := by
          intro h; apply hη
          rcases hk_even with ⟨a, rfl⟩; rcases h with ⟨b, hb⟩
          exact ⟨b - a, by omega⟩
        rw [if_neg hko] at hst
        rw [if_neg hη] at hprev ⊢
        rcases hk_even with ⟨r, rfl⟩
        omega
      · have hke : Even (k + η) := by
          rw [Nat.not_even_iff_odd] at hk_even hη
          exact hk_even.add_odd hη
        rw [if_pos hke] at hst
        rw [if_neg hη] at hprev ⊢
        rw [Nat.not_even_iff_odd] at hk_even
        rcases hk_even with ⟨r, rfl⟩
        omega

private lemma F_len_le {n ν μ η : ℕ} {l : List ℕ} (hν : 1 ≤ ν) (hμn : μ ≤ n)
    (h1 : 1 ≤ l.length) (hh : l.head? = some μ)
    (hbd : ∀ m ∈ l, ν ≤ m ∧ m ≤ μ)
    (hstep : ∀ i (h : i + 1 < l.length), if Even (i + η) then l[i + 1] < l[i] else l[i + 1] ≤ l[i]) :
    l.length ≤ 2 * n := by
  have hlast : l.length - 1 < l.length := by omega
  have hle := F_len_bound h1 hh hbd hstep (l.length - 1) hlast
  have hν_le : ν ≤ l[l.length - 1] := (hbd _ (List.getElem_mem hlast)).1
  split_ifs at hle <;> omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_19804.main := by
  intro n ν μ hν hνμ hμn
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hνμ
  subst hd
  simp only [Nat.add_sub_cancel_left]
  induction d with
  | zero =>
    simp only [add_zero, mul_zero, zero_add]
    have hF2 : F n ν ν 2 = {[ν]} := by
      ext l
      simp only [F, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, _, hh, hbd, hst⟩
        cases l with
        | nil => simp at h1
        | cons a t =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst a
          cases t with
          | nil => rfl
          | cons b t' =>
            have h0 := hst 0 (by simp)
            simp only [zero_add, even_two, ↓reduceIte, List.getElem_cons_succ, List.getElem_cons_zero] at h0
            have hb := (hbd b (by simp)).1
            omega
      · rintro rfl
        refine ⟨by simp, by simp; omega, by simp, by simp, fun i h => by simp at h⟩
    have hF1 : F n ν ν 1 = {[ν], [ν, ν]} := by
      ext l
      simp only [F, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, _, hh, hbd, hst⟩
        cases l with
        | nil => simp at h1
        | cons a t =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst a
          cases t with
          | nil => exact Or.inl rfl
          | cons b t' =>
            have hb_eq : b = ν := by
              have hb := hbd b (by simp)
              omega
            subst hb_eq
            cases t' with
            | nil => exact Or.inr rfl
            | cons c t'' =>
              have hst1 := hst 1 (by simp)
              simp only [Nat.reduceAdd, even_two, ↓reduceIte, List.getElem_cons_succ, List.getElem_cons_zero] at hst1
              have hc := (hbd c (by simp)).1
              omega
      · rintro (rfl | rfl)
        · refine ⟨by simp, by simp; omega, by simp, by simp, fun i h => by simp at h⟩
        · refine ⟨by simp, by simp; omega, by simp, by simp, fun i h => ?_⟩
          have hi : i = 0 := by simp at h; omega
          subst hi; simp
    have hne_pair : ([ν] : List ℕ) ≠ [ν, ν] := by intro h; cases h
    rw [hF1, hF2, Set.ncard_singleton, Set.ncard_pair hne_pair]
    decide
  | succ d ih =>
    have hμ_prev : ν + d ≤ n := by omega
    obtain ⟨ih1, ih2⟩ := ih (by omega) hμ_prev
    set μ' := ν + d
    have hμ_eq : ν + (d + 1) = μ' + 1 := by omega
    -- Step 1: |F_2(ν, μ'+1)| = |F_1(ν, μ')| + |F_2(ν, μ')|
    let S2A : Set (List ℕ) := {l ∈ F n ν (μ' + 1) 2 | ∃ rest, l = (μ' + 1) :: μ' :: rest}
    let S2B : Set (List ℕ) := {l ∈ F n ν (μ' + 1) 2 | ¬ ∃ rest, l = (μ' + 1) :: μ' :: rest}
    have hS2_union : F n ν (μ' + 1) 2 = S2A ∪ S2B := by
      ext l; simp [S2A, S2B]; tauto
    have hS2_disj : Disjoint S2A S2B := Set.disjoint_left.2 fun _ h1 h2 => h2.2 h1.2
    have hS2A_eq : S2A = List.cons (μ' + 1) '' F n ν μ' 1 := by
      ext l
      simp only [S2A, Set.mem_setOf_eq, Set.mem_image]
      constructor
      · rintro ⟨⟨h1, _, hh, hbd, hst⟩, ⟨rest, rfl⟩⟩
        refine ⟨μ' :: rest, ⟨by simp, ?_, by simp, ?_, ?_⟩, rfl⟩
        · refine F_len_le (η := 1) hν hμ_prev (by simp) (by simp) ?_ ?_
          · intro m hm
            have hm' := hbd m (List.mem_cons_of_mem _ hm)
            have hle : m ≤ μ' := by
              -- Every entry after μ' in l is ≤ μ'
              rcases List.mem_iff_getElem.1 hm with ⟨j, hj, rfl⟩
              have hdec : ∀ k (hk : k < (μ' :: rest).length), (μ' :: rest)[k] ≤ μ' := by
                intro k
                induction k with
                | zero => intro _; simp
                | succ k ihk =>
                  intro hk
                  have hprev := ihk (by omega)
                  have hk_st := hst (k + 1) (by simpa using hk)
                  split_ifs at hk_st <;> first | exact le_trans (Nat.le_of_lt hk_st) hprev | exact le_trans hk_st hprev
              exact hdec j hj
            exact ⟨hm'.1, hle⟩
          · intro i hi
            have hst' := hst (i + 1) (by simpa using hi)
            have hev : Even (i + 1 + 2) ↔ Even (i + 1) := by
              simp [Nat.even_add]
            simpa [hev] using hst'
        · intro m hm
          have hm' := hbd m (List.mem_cons_of_mem _ hm)
          rcases List.mem_iff_getElem.1 hm with ⟨j, hj, rfl⟩
          have hdec : ∀ k (hk : k < (μ' :: rest).length), (μ' :: rest)[k] ≤ μ' := by
            intro k
            induction k with
            | zero => intro _; simp
            | succ k ihk =>
              intro hk
              have hprev := ihk (by omega)
              have hk_st := hst (k + 1) (by simpa using hk)
              split_ifs at hk_st <;> first | exact le_trans (Nat.le_of_lt hk_st) hprev | exact le_trans hk_st hprev
          exact ⟨hm'.1, hdec j hj⟩
        · intro i hi
          have hst' := hst (i + 1) (by simpa using hi)
          have hev : Even (i + 1 + 2) ↔ Even (i + 1) := by simp [Nat.even_add]
          simpa [hev] using hst'
      · rintro ⟨l', ⟨h1', _, hh', hbd', hst'⟩, rfl⟩
        cases l' with
        | nil => simp at h1'
        | cons a rest =>
          simp only [List.head?_cons, Option.some.injEq] at hh'
          subst a
          refine ⟨⟨by simp, ?_, by simp, ?_, ?_⟩, ⟨rest, rfl⟩⟩
          · refine F_len_le (η := 2) hν (by omega : μ' + 1 ≤ n) (by simp) (by simp) ?_ ?_
            · intro m hm
              rcases List.mem_cons.1 hm with rfl | hm'
              · omega
              · have := hbd' m hm'; omega
            · intro i hi
              cases i with
              | zero => simp
              | succ i =>
                have hst0 := hst' i (by simpa using hi)
                have hev : Even (i + 1 + 2) ↔ Even (i + 1) := by simp [Nat.even_add]
                simpa [hev] using hst0
          · intro m hm
            rcases List.mem_cons.1 hm with rfl | hm'
            · omega
            · have := hbd' m hm'; omega
          · intro i hi
            cases i with
            | zero => simp
            | succ i =>
              have hst0 := hst' i (by simpa using hi)
              have hev : Even (i + 1 + 2) ↔ Even (i + 1) := by simp [Nat.even_add]
              simpa [hev] using hst0
    let bump : List ℕ → List ℕ
      | [] => []
      | _ :: rest => (μ' + 1) :: rest
    have hS2B_eq : S2B = bump '' F n ν μ' 2 := by
      ext l
      simp only [S2B, Set.mem_setOf_eq, Set.mem_image]
      constructor
      · rintro ⟨⟨h1, _, hh, hbd, hst⟩, hnot⟩
        cases l with
        | nil => simp at h1
        | cons a rest =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst a
          have hrest_lt : ∀ m ∈ rest, m < μ' := by
            cases rest with
            | nil => intro _ h; cases h
            | cons b t =>
              have hb_lt : b < μ' + 1 := by
                have := hst 0 (by simp); simpa using this
              have hb_ne : b ≠ μ' := fun h => hnot ⟨t, by rw [h]⟩
              have hb_lt' : b < μ' := by omega
              intro m hm
              rcases List.mem_iff_getElem.1 hm with ⟨j, hj, rfl⟩
              have hdec : ∀ k (hk : k < (b :: t).length), (b :: t)[k] ≤ b := by
                intro k
                induction k with
                | zero => intro _; simp
                | succ k ihk =>
                  intro hk
                  have hprev := ihk (by omega)
                  have hk_st := hst (k + 1) (by simpa using hk)
                  split_ifs at hk_st <;> first | exact le_trans (Nat.le_of_lt hk_st) hprev | exact le_trans hk_st hprev
              exact lt_of_le_of_lt (hdec j hj) hb_lt'
          refine ⟨μ' :: rest, ⟨by simp, ?_, by simp, ?_, ?_⟩, rfl⟩
          · refine F_len_le (η := 2) hν hμ_prev (by simp) (by simp) ?_ ?_
            · intro m hm
              rcases List.mem_cons.1 hm with rfl | hm'
              · omega
              · exact ⟨(hbd m (List.mem_cons_of_mem _ hm')).1, le_of_lt (hrest_lt m hm')⟩
            · intro i hi
              cases i with
              | zero =>
                cases rest with
                | nil => simp at hi
                | cons b t =>
                  simp only [zero_add, even_two, ↓reduceIte, List.getElem_cons_succ, List.getElem_cons_zero]
                  exact hrest_lt b (by simp)
              | succ i =>
                have := hst (i + 1) hi
                simpa using this
          · intro m hm
            rcases List.mem_cons.1 hm with rfl | hm'
            · omega
            · exact ⟨(hbd m (List.mem_cons_of_mem _ hm')).1, le_of_lt (hrest_lt m hm')⟩
          · intro i hi
            cases i with
            | zero =>
              cases rest with
              | nil => simp at hi
              | cons b t =>
                simp only [zero_add, even_two, ↓reduceIte, List.getElem_cons_succ, List.getElem_cons_zero]
                exact hrest_lt b (by simp)
            | succ i =>
              have := hst (i + 1) hi
              simpa using this
      · rintro ⟨l', ⟨h1', _, hh', hbd', hst'⟩, rfl⟩
        cases l' with
        | nil => simp at h1'
        | cons a rest =>
          simp only [List.head?_cons, Option.some.injEq] at hh'
          subst a
          dsimp only [bump]
          refine ⟨⟨by simp, ?_, by simp, ?_, ?_⟩, ?_⟩
          · refine F_len_le (η := 2) hν (by omega : μ' + 1 ≤ n) (by simp) (by simp) ?_ ?_
            · intro m hm
              rcases List.mem_cons.1 hm with rfl | hm'
              · omega
              · have := hbd' m (List.mem_cons_of_mem _ hm'); omega
            · intro i hi
              cases i with
              | zero =>
                have h0 := hst' 0 hi
                simp only [zero_add, even_two, ↓reduceIte, List.getElem_cons_succ, List.getElem_cons_zero] at h0 ⊢
                omega
              | succ i => exact hst' (i + 1) hi
          · intro m hm
            rcases List.mem_cons.1 hm with rfl | hm'
            · omega
            · have := hbd' m (List.mem_cons_of_mem _ hm'); omega
          · intro i hi
            cases i with
            | zero =>
              have h0 := hst' 0 hi
              simp only [zero_add, even_two, ↓reduceIte, List.getElem_cons_succ, List.getElem_cons_zero] at h0 ⊢
              omega
            | succ i => exact hst' (i + 1) hi
          · rintro ⟨t, hEq⟩
            have hrest : rest = μ' :: t := List.cons.inj hEq |>.2
            subst hrest
            have h0 := hst' 0 (by simp)
            simp at h0
    have hbump_inj2 : Set.InjOn bump (F n ν μ' 2) := by
      intro x hx y hy hEq
      cases x with
      | nil => have := hx.1; simp at this
      | cons ax tx =>
        cases y with
        | nil => have := hy.1; simp at this
        | cons ay ty =>
          have hax : ax = μ' := Option.some.inj hx.2.2.1
          have hay : ay = μ' := Option.some.inj hy.2.2.1
          subst hax; subst hay
          dsimp only [bump] at hEq; have htx : tx = ty := List.cons.inj hEq |>.2
          rw [htx]
    have hcard_F2 : (F n ν (μ' + 1) 2).ncard = Nat.fib (2 * d + 4) := by
      rw [hS2_union, Set.ncard_union_eq hS2_disj
        ((F_finite n ν (μ' + 1) 2).subset fun _ h => h.1)
        ((F_finite n ν (μ' + 1) 2).subset fun _ h => h.1),
        hS2A_eq, hS2B_eq,
        Set.ncard_image_of_injective _ (List.cons_injective),
        Set.ncard_image_of_injOn hbump_inj2, ih1, ih2]
      have hfib : Nat.fib (2 * d + 4) = Nat.fib (2 * d + 2) + Nat.fib (2 * d + 3) := by
        simpa [add_assoc] using Nat.fib_add_two (n := 2 * d + 2)
      omega
    -- Step 2: |F_1(ν, μ'+1)| = |F_2(ν, μ'+1)| + |F_1(ν, μ')|
    let S1A : Set (List ℕ) := {l ∈ F n ν (μ' + 1) 1 | ∃ rest, l = (μ' + 1) :: (μ' + 1) :: rest}
    let S1B : Set (List ℕ) := {l ∈ F n ν (μ' + 1) 1 | ¬ ∃ rest, l = (μ' + 1) :: (μ' + 1) :: rest}
    have hS1_union : F n ν (μ' + 1) 1 = S1A ∪ S1B := by
      ext l; simp [S1A, S1B]; tauto
    have hS1_disj : Disjoint S1A S1B := Set.disjoint_left.2 fun _ h1 h2 => h2.2 h1.2
    have hS1A_eq : S1A = List.cons (μ' + 1) '' F n ν (μ' + 1) 2 := by
      ext l
      simp only [S1A, Set.mem_setOf_eq, Set.mem_image]
      constructor
      · rintro ⟨⟨h1, _, hh, hbd, hst⟩, ⟨rest, rfl⟩⟩
        refine ⟨(μ' + 1) :: rest, ⟨by simp, ?_, by simp, fun m hm => hbd m (List.mem_cons_of_mem _ hm), ?_⟩, rfl⟩
        · refine F_len_le (η := 2) hν (by omega : μ' + 1 ≤ n) (by simp) (by simp)
            (fun m hm => hbd m (List.mem_cons_of_mem _ hm)) (fun i hi => by
              have := hst (i + 1) (by simpa using hi)
              simpa [add_assoc] using this)
        · intro i hi
          have := hst (i + 1) (by simpa using hi)
          simpa [add_assoc] using this
      · rintro ⟨l', ⟨h1', _, hh', hbd', hst'⟩, rfl⟩
        cases l' with
        | nil => simp at h1'
        | cons a rest =>
          simp only [List.head?_cons, Option.some.injEq] at hh'
          subst a
          refine ⟨⟨by simp, ?_, by simp, ?_, ?_⟩, ⟨rest, rfl⟩⟩
          · refine F_len_le (η := 1) hν (by omega : μ' + 1 ≤ n) (by simp) (by simp) ?_ ?_
            · intro m hm
              rcases List.mem_cons.1 hm with rfl | hm'
              · omega
              · have := hbd' m hm'; omega
            · intro i hi
              cases i with
              | zero => simp
              | succ i =>
                have h := hst' i (by simpa using hi)
                simp only [List.getElem_cons_succ] at h ⊢
                exact h
          · intro m hm
            rcases List.mem_cons.1 hm with rfl | hm'
            · omega
            · have := hbd' m hm'; omega
          · intro i hi
            cases i with
            | zero => simp
            | succ i =>
              have h := hst' i (by simpa using hi)
              simp only [List.getElem_cons_succ] at h ⊢
              exact h
    have hS1B_eq : S1B = bump '' F n ν μ' 1 := by
      ext l
      simp only [S1B, Set.mem_setOf_eq, Set.mem_image]
      constructor
      · rintro ⟨⟨h1, _, hh, hbd, hst⟩, hnot⟩
        cases l with
        | nil => simp at h1
        | cons a rest =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst a
          have hrest_le : ∀ m ∈ rest, m ≤ μ' := by
            cases rest with
            | nil => intro _ h; cases h
            | cons b t =>
              have hb_le : b ≤ μ' + 1 := (hbd b (by simp)).2
              have hb_ne : b ≠ μ' + 1 := fun h => hnot ⟨t, by rw [h]⟩
              have hb_le' : b ≤ μ' := by omega
              intro m hm
              rcases List.mem_iff_getElem.1 hm with ⟨j, hj, rfl⟩
              have hdec : ∀ k (hk : k < (b :: t).length), (b :: t)[k] ≤ b := by
                intro k
                induction k with
                | zero => intro _; simp
                | succ k ihk =>
                  intro hk
                  have hprev := ihk (by omega)
                  have hk_st := hst (k + 1) (by simpa using hk)
                  split_ifs at hk_st <;> first | exact le_trans (Nat.le_of_lt hk_st) hprev | exact le_trans hk_st hprev
              exact (hdec j hj).trans hb_le'
          refine ⟨μ' :: rest, ⟨by simp, ?_, by simp, ?_, ?_⟩, rfl⟩
          · refine F_len_le (η := 1) hν hμ_prev (by simp) (by simp) ?_ ?_
            · intro m hm
              rcases List.mem_cons.1 hm with rfl | hm'
              · omega
              · exact ⟨(hbd m (List.mem_cons_of_mem _ hm')).1, hrest_le m hm'⟩
            · intro i hi
              cases i with
              | zero =>
                cases rest with
                | nil => simp at hi
                | cons b t => simp [hrest_le b (by simp)]
              | succ i => exact hst (i + 1) hi
          · intro m hm
            rcases List.mem_cons.1 hm with rfl | hm'
            · omega
            · exact ⟨(hbd m (List.mem_cons_of_mem _ hm')).1, hrest_le m hm'⟩
          · intro i hi
            cases i with
            | zero =>
              cases rest with
              | nil => simp at hi
              | cons b t => simp [hrest_le b (by simp)]
            | succ i => exact hst (i + 1) hi
      · rintro ⟨l', ⟨h1', _, hh', hbd', hst'⟩, rfl⟩
        cases l' with
        | nil => simp at h1'
        | cons a rest =>
          simp only [List.head?_cons, Option.some.injEq] at hh'
          subst a
          dsimp only [bump]
          refine ⟨⟨by simp, ?_, by simp, ?_, ?_⟩, ?_⟩
          · refine F_len_le (η := 1) hν (by omega : μ' + 1 ≤ n) (by simp) (by simp) ?_ ?_
            · intro m hm
              rcases List.mem_cons.1 hm with rfl | hm'
              · omega
              · have := hbd' m (List.mem_cons_of_mem _ hm'); omega
            · intro i hi
              cases i with
              | zero =>
                have h0 := hst' 0 hi
                simp at h0 ⊢; omega
              | succ i => exact hst' (i + 1) hi
          · intro m hm
            rcases List.mem_cons.1 hm with rfl | hm'
            · omega
            · have := hbd' m (List.mem_cons_of_mem _ hm'); omega
          · intro i hi
            cases i with
            | zero =>
              have h0 := hst' 0 hi
              simp at h0 ⊢; omega
            | succ i => exact hst' (i + 1) hi
          · rintro ⟨t, hEq⟩
            have hrest : rest = (μ' + 1) :: t := List.cons.inj hEq |>.2
            subst hrest
            have h0 := (hbd' (μ' + 1) (by simp)).2
            omega
    have hbump_inj1 : Set.InjOn bump (F n ν μ' 1) := by
      intro x hx y hy hEq
      cases x with
      | nil => have := hx.1; simp at this
      | cons ax tx =>
        cases y with
        | nil => have := hy.1; simp at this
        | cons ay ty =>
          have hax : ax = μ' := Option.some.inj hx.2.2.1
          have hay : ay = μ' := Option.some.inj hy.2.2.1
          subst hax; subst hay
          dsimp only [bump] at hEq; rw [List.cons.inj hEq |>.2]
    have hcard_F1 : (F n ν (μ' + 1) 1).ncard = Nat.fib (2 * d + 5) := by
      rw [hS1_union, Set.ncard_union_eq hS1_disj
        ((F_finite n ν (μ' + 1) 1).subset fun _ h => h.1)
        ((F_finite n ν (μ' + 1) 1).subset fun _ h => h.1),
        hS1A_eq, hS1B_eq,
        Set.ncard_image_of_injective _ (List.cons_injective),
        Set.ncard_image_of_injOn hbump_inj1, hcard_F2, ih1]
      have hfib : Nat.fib (2 * d + 5) = Nat.fib (2 * d + 3) + Nat.fib (2 * d + 4) := by
        simpa [add_assoc] using Nat.fib_add_two (n := 2 * d + 3)
      omega
    rw [hμ_eq]
    exact ⟨by simpa [show 2 * (d + 1) + 3 = 2 * d + 5 by omega] using hcard_F1,
           by simpa [show 2 * (d + 1) + 2 = 2 * d + 4 by omega] using hcard_F2⟩
