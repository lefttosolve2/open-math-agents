import OMAStatements.S_mo_498868

open OMA.S_mo_498868

lemma oxtoby_family {X : Type*} [TopologicalSpace X] (O : Set X) (hO : IsOpen O)
    (g : Set X → Set X)
    (hg : ∀ V, IsOpen V → V.Nonempty → V ⊆ O → IsOpen (g V) ∧ (g V).Nonempty ∧ g V ⊆ V) :
    ∃ C : Set (Set X), (∀ V ∈ C, IsOpen V ∧ V.Nonempty ∧ V ⊆ O) ∧
      C.Pairwise (Function.onFun Disjoint g) ∧ O ⊆ closure (⋃ V ∈ C, g V) := by
  let S : Set (Set (Set X)) := {C | (∀ V ∈ C, IsOpen V ∧ V.Nonempty ∧ V ⊆ O) ∧
      C.Pairwise (Function.onFun Disjoint g)}
  obtain ⟨m, hm⟩ := zorn_subset S (by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro V ⟨s, hs, hV⟩
      exact (hc hs).1 V hV
    · rintro V ⟨s, hs, hV⟩ W ⟨t, ht, hW⟩ hne
      rcases hch.total hs ht with h | h
      · exact (hc ht).2 (h hV) hW hne
      · exact (hc hs).2 hV (h hW) hne)
  obtain ⟨⟨h1, h2⟩, hmax⟩ := hm
  refine ⟨m, h1, h2, ?_⟩
  by_contra hnot
  rw [Set.not_subset] at hnot
  obtain ⟨x, hxO, hxn⟩ := hnot
  set D : Set X := ⋃ V ∈ m, g V with hD
  have hVo : IsOpen (O ∩ (closure D)ᶜ) := hO.inter isClosed_closure.isOpen_compl
  have hVne : (O ∩ (closure D)ᶜ).Nonempty := ⟨x, hxO, fun h => hxn h⟩
  obtain ⟨hg1, hg2, hg3⟩ := hg _ hVo hVne Set.inter_subset_left
  have hgD : ∀ W ∈ m, g W ⊆ D := fun W hW =>
    Set.subset_biUnion_of_mem (u := g) hW
  have hnotin : O ∩ (closure D)ᶜ ∉ m := by
    intro hin
    obtain ⟨y, hy⟩ := hg2
    have h1 : y ∈ D := hgD _ hin hy
    have h2 : y ∈ (closure D)ᶜ := (hg3 hy).2
    exact h2 (subset_closure h1)
  have hmem : insert (O ∩ (closure D)ᶜ) m ∈ S := by
    refine ⟨?_, ?_⟩
    · intro V hV
      rcases hV with rfl | hV
      · exact ⟨hVo, hVne, Set.inter_subset_left⟩
      · exact h1 V hV
    · rw [Set.pairwise_insert]
      refine ⟨h2, fun b hb _ => ?_⟩
      have hd : Disjoint (g (O ∩ (closure D)ᶜ)) (g b) := by
        refine Set.disjoint_left.2 fun y hy hy' => ?_
        have : y ∈ D := hgD b hb hy'
        exact (hg3 hy).2 (subset_closure this)
      exact ⟨hd, hd.symm⟩
  have := hmax hmem (Set.subset_insert _ _)
  exact hnotin (this (Set.mem_insert _ _))

lemma oxtoby_legal_append {X : Type*} [TopologicalSpace X] (σ : List (Set X) → Set X)
    (p : List (Set X)) (V : Set X) (hp : LegalPos σ p) (h1 : IsOpen V) (h2 : V.Nonempty)
    (h3 : V ⊆ σ p) : LegalPos σ (p ++ [V]) := by
  intro k W hk
  by_cases hlt : k < p.length
  · rw [List.getElem?_append_left hlt] at hk
    rw [List.take_append_of_le_length hlt.le]
    exact hp k W hk
  · by_cases heq : k = p.length
    · subst heq
      rw [List.getElem?_append_right (le_refl _)] at hk
      simp at hk
      subst hk
      rw [List.take_left]
      exact ⟨h1, h2, h3⟩
    · have : p.length + 1 ≤ k := by omega
      rw [List.getElem?_eq_none (by simp; omega)] at hk
      exact absurd hk (by simp)

lemma oxtoby_hard {X : Type*} [TopologicalSpace X] [BaireSpace X]
    (σ : List (Set X) → Set X) (hL : LegalStrategy σ) (hW : WinningStrategy σ) : False := by
  have hnil : LegalPos σ [] := by
    intro k V hk
    simp at hk
  have hfam : ∀ p : List (Set X), ∃ C : Set (Set X), LegalPos σ p →
      ((∀ V ∈ C, IsOpen V ∧ V.Nonempty ∧ V ⊆ σ p) ∧
        C.Pairwise (Function.onFun Disjoint (fun V => σ (p ++ [V]))) ∧
        σ p ⊆ closure (⋃ V ∈ C, σ (p ++ [V]))) := by
    intro p
    by_cases hp : LegalPos σ p
    · obtain ⟨C, hC⟩ := oxtoby_family (σ p) (hL p hp).1 (fun V => σ (p ++ [V]))
        (by
          intro V hV1 hV2 hV3
          have hl := oxtoby_legal_append σ p V hp hV1 hV2 hV3
          have := hL _ hl
          exact ⟨this.1, this.2.1, this.2.2 V (by simp)⟩)
      exact ⟨C, fun _ => hC⟩
    · exact ⟨∅, fun h => absurd h hp⟩
  choose C hC using hfam
  obtain ⟨F, hF0, hFs⟩ : ∃ F : ℕ → Set (List (Set X)), F 0 = {[]} ∧
      ∀ n, F (n + 1) = {q | ∃ p ∈ F n, ∃ V ∈ C p, q = p ++ [V]} :=
    ⟨fun n => Nat.rec {[]} (fun _ Fn => {q | ∃ p ∈ Fn, ∃ V ∈ C p, q = p ++ [V]}) n,
      rfl, fun _ => rfl⟩
  have inv : ∀ n, ∀ p ∈ F n, LegalPos σ p := by
    intro n
    induction n with
    | zero => intro p hp; rw [hF0] at hp; rw [Set.mem_singleton_iff.1 hp]; exact hnil
    | succ n ih =>
      intro q hq
      rw [hFs] at hq
      obtain ⟨p, hp, V, hV, rfl⟩ := hq
      have h := (hC p (ih p hp)).1 V hV
      exact oxtoby_legal_append σ p V (ih p hp) h.1 h.2.1 h.2.2
  have sub : ∀ n, ∀ p ∈ F n, ∀ V ∈ C p, IsOpen (σ (p ++ [V])) ∧ σ (p ++ [V]) ⊆ σ p := by
    intro n p hp V hV
    have h := (hC p (inv n p hp)).1 V hV
    have hl := oxtoby_legal_append σ p V (inv n p hp) h.1 h.2.1 h.2.2
    have := hL _ hl
    exact ⟨this.1, (this.2.2 V (by simp)).trans h.2.2⟩
  have disj : ∀ n, ∀ p ∈ F n, ∀ q ∈ F n, p ≠ q → Disjoint (σ p) (σ q) := by
    intro n
    induction n with
    | zero =>
      intro p hp q hq hne
      rw [hF0] at hp hq
      exact absurd ((Set.mem_singleton_iff.1 hp).trans (Set.mem_singleton_iff.1 hq).symm) hne
    | succ n ih =>
      intro p' hp' q' hq' hne
      rw [hFs] at hp' hq'
      obtain ⟨p, hp, V, hV, rfl⟩ := hp'
      obtain ⟨q, hq, W, hW, rfl⟩ := hq'
      by_cases hpq : p = q
      · subst hpq
        have hVW : V ≠ W := fun h => hne (by rw [h])
        exact (hC p (inv n p hp)).2.1 hV hW hVW
      · exact (ih p hp q hq hpq).mono (sub n p hp V hV).2 (sub n q hq W hW).2
  have hU0 := hL [] hnil
  set U0 : Set X := σ [] with hU0def
  let W : ℕ → Set X := fun n => ⋃ p ∈ F n, σ p
  have hWopen : ∀ n, IsOpen (W n) := by
    intro n
    refine isOpen_biUnion fun p hp => ?_
    exact (hL p (inv n p hp)).1
  have hWdense : ∀ n, U0 ⊆ closure (W n) := by
    intro n
    induction n with
    | zero =>
      intro y hy
      apply subset_closure
      show y ∈ ⋃ p ∈ F 0, σ p
      rw [hF0]
      simpa using hy
    | succ n ih =>
      have : W n ⊆ closure (W (n + 1)) := by
        refine Set.iUnion₂_subset fun p hp => ?_
        refine (hC p (inv n p hp)).2.2.trans (closure_mono ?_)
        refine Set.iUnion₂_subset fun V hV => ?_
        intro y hy
        show y ∈ ⋃ q ∈ F (n + 1), σ q
        rw [hFs]
        exact Set.mem_biUnion ⟨p, hp, V, hV, rfl⟩ hy
      exact ih.trans (closure_minimal this isClosed_closure)
  let G : ℕ → Set X := fun n => W n ∪ (closure U0)ᶜ
  have hGopen : ∀ n, IsOpen (G n) := fun n =>
    (hWopen n).union isClosed_closure.isOpen_compl
  have hGdense : ∀ n, Dense (G n) := by
    intro n
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro y
    by_cases hy : y ∈ closure U0
    · have : closure U0 ⊆ closure (W n) := closure_minimal (hWdense n) isClosed_closure
      exact closure_mono Set.subset_union_left (this hy)
    · exact subset_closure (Or.inr hy)
  have hBaire := BaireSpace.baire_property G hGopen hGdense
  obtain ⟨x, hxU, hxG⟩ := hBaire.inter_open_nonempty U0 hU0.1 hU0.2.1
  have hxW : ∀ n, x ∈ W n := by
    intro n
    have := Set.mem_iInter.1 hxG n
    rcases this with h | h
    · exact h
    · exact absurd (subset_closure hxU) h
  have hex : ∀ n, ∃ p ∈ F n, x ∈ σ p := by
    intro n
    have := hxW n
    simpa [W] using this
  choose P hPF hPx using hex
  have uniq : ∀ n, ∀ p ∈ F n, x ∈ σ p → p = P n := by
    intro n p hp hxp
    by_contra hne
    exact Set.disjoint_left.1 (disj n p hp (P n) (hPF n) hne) hxp (hPx n)
  have step : ∀ n, ∃ V ∈ C (P n), P (n + 1) = P n ++ [V] := by
    intro n
    have h := hPF (n + 1)
    rw [hFs] at h
    obtain ⟨q, hq, V, hV, hqV⟩ := h
    have hxq : x ∈ σ q := (sub n q hq V hV).2 (by rw [← hqV]; exact hPx (n + 1))
    have := uniq n q hq hxq
    subst this
    exact ⟨V, hV, hqV⟩
  choose Vn hVnC hVnP using step
  have hP : ∀ n, P n = (List.range n).map Vn := by
    intro n
    induction n with
    | zero =>
      have := hPF 0
      rw [hF0] at this
      simpa using Set.mem_singleton_iff.1 this
    | succ n ih =>
      rw [hVnP n, ih, List.range_succ, List.map_append]
      simp
  have hplay : ∀ n, IsOpen (Vn n) ∧ (Vn n).Nonempty ∧ Vn n ⊆ σ ((List.range n).map Vn) := by
    intro n
    have h := (hC (P n) (inv n _ (hPF n))).1 _ (hVnC n)
    rw [hP n] at h
    exact h
  have hwin := hW Vn hplay
  have : x ∈ ⋂ n, σ ((List.range n).map Vn) := by
    refine Set.mem_iInter.2 fun n => ?_
    rw [← hP n]
    exact hPx n
  rw [hwin] at this
  exact this

lemma oxtoby_easy {X : Type*} [TopologicalSpace X] (hB : ¬ BaireSpace X) :
    ∃ σ : List (Set X) → Set X, LegalStrategy σ ∧ WinningStrategy σ := by
  have : ∃ f : ℕ → Set X, (∀ n, IsOpen (f n)) ∧ (∀ n, Dense (f n)) ∧ ¬ Dense (⋂ n, f n) := by
    by_contra h
    push Not at h
    exact hB ⟨fun f h1 h2 => h f h1 h2⟩
  obtain ⟨f, hfo, hfd, hnd⟩ := this
  rw [dense_iff_inter_open] at hnd
  push Not at hnd
  obtain ⟨U0, hU0o, hU0n, hU0e⟩ := hnd
  refine ⟨fun p => match p.getLast? with
    | none => U0
    | some V => V ∩ f (p.length - 1), ?_, ?_⟩
  · intro p hp
    cases h : p.getLast? with
    | none => simp [h, hU0o, hU0n]
    | some V =>
      have hk : p[p.length - 1]? = some V := by rw [← List.getLast?_eq_getElem?]; exact h
      obtain ⟨hV1, hV2, -⟩ := hp _ V hk
      simp only [h]
      refine ⟨hV1.inter (hfo _), (hfd _).inter_open_nonempty V hV1 hV2, ?_⟩
      · intro V' hV'
        have : V = V' := Option.some.inj hV'
        subst this
        exact Set.inter_subset_left
  · intro V hV
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    have h0 := Set.mem_iInter.1 hx 0
    have hn : ∀ n, x ∈ f n := by
      intro n
      have := Set.mem_iInter.1 hx (n + 1)
      simp [List.range_succ] at this
      exact this.2
    simp at h0
    have : x ∈ U0 ∩ ⋂ n, f n := ⟨h0, Set.mem_iInter.2 hn⟩
    rw [hU0e] at this
    exact this

theorem OMA.solution : type_of% @OMA.S_mo_498868.main := by
  intro X _
  constructor
  · intro hB ⟨σ, hL, hW⟩
    exact oxtoby_hard σ hL hW
  · intro h
    by_contra hnB
    obtain ⟨σ, hL, hW⟩ := oxtoby_easy hnB
    exact h ⟨σ, hL, hW⟩
