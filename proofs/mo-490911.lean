import OMAStatements.S_mo_490911

open OMA.S_mo_490911

def myTop (n : ℕ) : TopologicalSpace (Option (Fin n)) where
  IsOpen S := none ∈ S → S = Set.univ
  isOpen_univ := fun _ => rfl
  isOpen_inter := by
    intro s t hs ht h
    rw [hs h.1, ht h.2]; simp
  isOpen_sUnion := by
    intro F hF h
    obtain ⟨t, htF, ht⟩ := Set.mem_sUnion.1 h
    have := hF t htF ht
    apply Set.eq_univ_of_univ_subset
    rw [← this]
    exact Set.subset_sUnion_of_mem htF

lemma none_mem_closure (n : ℕ) (S : Set (Option (Fin n))) (h : S.Nonempty) :
    letI := myTop n; none ∈ closure S := by
  letI := myTop n
  rw [mem_closure_iff]
  intro o ho hn
  have : o = Set.univ := ho hn
  subst this
  simpa using h

lemma some_mem_closure (n : ℕ) (S : Set (Option (Fin n))) (k : Fin n)
    (h : letI := myTop n; some k ∈ closure S) : some k ∈ S := by
  letI := myTop n
  rw [mem_closure_iff] at h
  have ho : IsOpen ({some k} : Set (Option (Fin n))) := by
    intro hn; simp at hn
  obtain ⟨y, hy1, hy2⟩ := h _ ho rfl
  simp at hy1; subst hy1; exact hy2

lemma nonempty_of_none_mem_closure (n : ℕ) (S : Set (Option (Fin n)))
    (h : letI := myTop n; none ∈ closure S) : S.Nonempty := by
  letI := myTop n
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  subst hne
  simp at h

lemma pn1 (n : ℕ) (hn : 2 ≤ n) : letI := myTop n; P (n + 1) (Option (Fin n)) := by
  letI := myTop n
  intro U hU y hy
  rw [Set.mem_iInter] at hy
  have hne : ∀ i : Fin (n+1), ∃ i' : Fin (n+1), i' ≠ i := by
    intro i
    by_cases h : i = 0
    · exact ⟨1, by subst h; simp; omega⟩
    · exact ⟨0, fun h0 => h h0.symm⟩
  cases y with
  | some k =>
    have hk : ∀ i, some k ∈ ⋂ j, ⋂ (_ : j ≠ i), U j := fun i => some_mem_closure n _ k (hy i)
    apply subset_closure
    rw [Set.mem_iInter]
    intro j
    obtain ⟨i, hi⟩ := hne j
    have := hk i
    simp only [Set.mem_iInter] at this
    exact this j hi.symm
  | none =>
    have hw : ∀ i, ∃ w, w ∈ ⋂ j, ⋂ (_ : j ≠ i), U j := fun i =>
      nonempty_of_none_mem_closure n _ (hy i)
    choose w hw using hw
    apply none_mem_closure
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hnot : ∀ i, w i ∉ U i := by
      intro i hi
      have : w i ∈ ⋂ i, U i := by
        rw [Set.mem_iInter]; intro j
        by_cases hj : j = i
        · subst hj; exact hi
        · have := hw i; simp only [Set.mem_iInter] at this; exact this j hj
      rw [hemp] at this; exact this
    by_cases hnone : ∃ i, w i = none
    · obtain ⟨i, hi⟩ := hnone
      obtain ⟨i', hi'⟩ := hne i
      have h1 : none ∈ U i' := by
        have := hw i; simp only [Set.mem_iInter] at this
        rw [← hi]; exact this i' hi'
      have : U i' = Set.univ := hU i' h1
      exact hnot i' (by rw [this]; trivial)
    · push_neg at hnone
      have hs : ∀ i, ∃ k : Fin n, w i = some k := by
        intro i
        cases h : w i with
        | none => exact absurd h (hnone i)
        | some k => exact ⟨k, rfl⟩
      choose a ha using hs
      obtain ⟨i, i', hne', heq⟩ := Fintype.exists_ne_map_eq_of_card_lt a (by simp)
      have := hw i; simp only [Set.mem_iInter] at this
      have h2 := this i' (Ne.symm hne')
      have h3 : w i = w i' := by rw [ha i, ha i', heq]
      rw [h3] at h2
      exact hnot i' h2

lemma pn_fail (n : ℕ) (hn : 2 ≤ n) : letI := myTop n; ¬ P n (Option (Fin n)) := by
  letI := myTop n
  intro hP
  let U : Fin n → Set (Option (Fin n)) := fun i => {y | ∃ j, y = some j ∧ j ≠ i}
  have hU : ∀ i, IsOpen (U i) := by
    intro i hn'
    obtain ⟨j, hj, _⟩ := hn'
    simp at hj
  have hmem : none ∈ ⋂ i, closure (⋂ j, ⋂ (_ : j ≠ i), U j) := by
    rw [Set.mem_iInter]; intro i
    apply none_mem_closure
    refine ⟨some i, ?_⟩
    simp only [Set.mem_iInter]
    intro j hj
    exact ⟨i, rfl, fun h => hj h.symm⟩
  have := hP U hU hmem
  have hemp : (⋂ i, U i) = ∅ := by
    ext y
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro h
    cases y with
    | none =>
      have := h ⟨0, by omega⟩
      obtain ⟨j, hj, _⟩ := this; simp at hj
    | some k =>
      obtain ⟨j, hj, hjk⟩ := h k
      simp at hj; exact hjk hj.symm
  rw [hemp] at this
  simp at this

theorem OMA.solution : type_of% @OMA.S_mo_490911.main := by
  intro n hn
  exact ⟨Option (Fin n), myTop n, pn1 n hn, pn_fail n hn⟩
