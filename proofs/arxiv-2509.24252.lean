import OMAStatements.S_arxiv_2509_24252

namespace OMA.X_arxiv_2509_24252

open OMA.S_arxiv_2509_24252

/-- Number of entries at least `w`. -/
def cnt (l : List ℕ) (w : ℕ) : ℕ := l.countP (fun x => decide (w ≤ x))

/-- Count criterion for the lexicographic order of sorted lists. -/
def Crit (a b : List ℕ) : Prop :=
  ∃ v, cnt a v < cnt b v ∧ ∀ w, v < w → cnt a w = cnt b w

theorem cnt_cons (x : ℕ) (l : List ℕ) (w : ℕ) :
    cnt (x :: l) w = cnt l w + if w ≤ x then 1 else 0 := by
  unfold cnt
  rw [List.countP_cons]
  simp

theorem cnt_append (a b : List ℕ) (w : ℕ) : cnt (a ++ b) w = cnt a w + cnt b w := by
  unfold cnt
  rw [List.countP_append]

theorem cnt_perm {a b : List ℕ} (h : a.Perm b) (w : ℕ) : cnt a w = cnt b w :=
  h.countP_eq _

theorem cnt_zero (l : List ℕ) (y : ℕ) (h : ∀ z ∈ l, z ≤ y) (w : ℕ) (hw : y < w) :
    cnt l w = 0 := by
  unfold cnt
  rw [List.countP_eq_zero]
  intro z hz
  have := h z hz
  simp only [decide_eq_true_eq, not_le]
  omega

theorem bound (x : ℕ) (s : List ℕ) (hs : (x :: s).Pairwise (· ≥ ·)) :
    ∀ z ∈ x :: s, z ≤ x := by
  intro z hz
  rw [List.pairwise_cons] at hs
  rcases List.mem_cons.mp hz with rfl | hz
  · exact le_rfl
  · exact hs.1 z hz

theorem crit_of_lt : ∀ (s t : List ℕ), s.Pairwise (· ≥ ·) → t.Pairwise (· ≥ ·) →
    s.length = t.length → s < t → Crit s t
  | [], [], _, _, _, h => absurd h (List.not_lt_nil _)
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | x :: s, y :: t, hs, ht, hl, h => by
    rcases List.cons_lt_cons_iff.mp h with hxy | ⟨rfl, h'⟩
    · refine ⟨y, ?_, fun w hw => ?_⟩
      · rw [cnt_zero (x :: s) x (bound x s hs) y hxy, cnt_cons]
        simp
      · rw [cnt_zero (x :: s) x (bound x s hs) w (lt_trans hxy hw),
          cnt_zero (y :: t) y (bound y t ht) w hw]
    · obtain ⟨v, hv1, hv2⟩ := crit_of_lt s t (List.pairwise_cons.mp hs).2
        (List.pairwise_cons.mp ht).2 (by simpa using hl) h'
      refine ⟨v, ?_, fun w hw => ?_⟩
      · rw [cnt_cons, cnt_cons]
        omega
      · rw [cnt_cons, cnt_cons, hv2 w hw]

theorem crit_asymm {a b : List ℕ} (h1 : Crit a b) (h2 : Crit b a) : False := by
  obtain ⟨v, hv1, hv2⟩ := h1
  obtain ⟨u, hu1, hu2⟩ := h2
  rcases lt_trichotomy v u with h | rfl | h
  · have := hv2 u h
    omega
  · omega
  · have := hu2 v h
    omega

theorem crit_not_eq {a b : List ℕ} (h1 : Crit a b) (h2 : ∀ w, cnt a w = cnt b w) : False := by
  obtain ⟨v, hv1, -⟩ := h1
  have := h2 v
  omega

theorem crit_append {a b c d : List ℕ} (h1 : Crit a b ∨ ∀ w, cnt a w = cnt b w)
    (h2 : Crit c d ∨ ∀ w, cnt c w = cnt d w) (h3 : Crit a b ∨ Crit c d) :
    Crit (a ++ c) (b ++ d) := by
  simp only [Crit, cnt_append]
  rcases h1 with ⟨v, hv1, hv2⟩ | e1 <;> rcases h2 with ⟨u, hu1, hu2⟩ | e2
  · rcases lt_trichotomy v u with h | rfl | h
    · refine ⟨u, ?_, fun w hw => ?_⟩
      · have := hv2 u h
        omega
      · rw [hv2 w (lt_trans h hw), hu2 w hw]
    · refine ⟨v, by omega, fun w hw => ?_⟩
      rw [hv2 w hw, hu2 w hw]
    · refine ⟨v, ?_, fun w hw => ?_⟩
      · have := hu2 v h
        omega
      · rw [hv2 w hw, hu2 w (lt_trans h hw)]
  · refine ⟨v, ?_, fun w hw => ?_⟩
    · have := e2 v
      omega
    · rw [hv2 w hw, e2 w]
  · refine ⟨u, ?_, fun w hw => ?_⟩
    · have := e1 u
      omega
    · rw [hu2 w hw, e1 w]
  · exfalso
    rcases h3 with h | h
    · exact crit_not_eq h e1
    · exact crit_not_eq h e2

theorem lt_trich : ∀ (x y : List ℕ), x < y ∨ x = y ∨ y < x
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl (List.nil_lt_cons _ _)
  | _ :: _, [] => Or.inr (Or.inr (List.nil_lt_cons _ _))
  | a :: x, b :: y => by
    rcases lt_trichotomy a b with h | rfl | h
    · exact Or.inl (List.cons_lt_cons_iff.mpr (Or.inl h))
    · rcases lt_trich x y with h | rfl | h
      · exact Or.inl (List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, h⟩))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, h⟩)))
    · exact Or.inr (Or.inr (List.cons_lt_cons_iff.mpr (Or.inl h)))

theorem lex_merge {n : ℕ} (α β : Fin n → ℕ) (p : Fin n → Bool) : ∀ l : List (Fin n),
    ((l.filter p).map α < (l.filter p).map β ∨ (l.filter p).map α = (l.filter p).map β) →
    ((l.filter (fun i => !p i)).map α < (l.filter (fun i => !p i)).map β ∨
      (l.filter (fun i => !p i)).map α = (l.filter (fun i => !p i)).map β) →
    (l.map α < l.map β ∨ l.map α = l.map β)
  | [], _, _ => Or.inr rfl
  | i :: l, h1, h2 => by
    rcases lt_trichotomy (α i) (β i) with h | e | h
    · exact Or.inl (List.cons_lt_cons_iff.mpr (Or.inl h))
    · have ih : l.map α < l.map β ∨ l.map α = l.map β := by
        cases hp : p i
        · simp only [List.filter_cons, hp, Bool.false_eq_true, if_false] at h1
          simp only [List.filter_cons, hp, Bool.not_false, if_true, List.map_cons] at h2
          refine lex_merge α β p l h1 ?_
          rcases h2 with h2 | h2
          · rcases List.cons_lt_cons_iff.mp h2 with h2 | ⟨-, h2⟩
            · omega
            · exact Or.inl h2
          · exact Or.inr (List.cons.inj h2).2
        · simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, if_false] at h2
          simp only [List.filter_cons, hp, if_true, List.map_cons] at h1
          refine lex_merge α β p l ?_ h2
          rcases h1 with h1 | h1
          · rcases List.cons_lt_cons_iff.mp h1 with h1 | ⟨-, h1⟩
            · omega
            · exact Or.inl h1
          · exact Or.inr (List.cons.inj h1).2
      simp only [List.map_cons]
      rcases ih with ih | ih
      · exact Or.inl (List.cons_lt_cons_iff.mpr (Or.inr ⟨e, ih⟩))
      · exact Or.inr (by rw [e, ih])
    · exfalso
      cases hp : p i
      · simp only [List.filter_cons, hp, Bool.not_false, if_true, List.map_cons] at h2
        rcases h2 with h2 | h2
        · rcases List.cons_lt_cons_iff.mp h2 with h2 | ⟨h2, -⟩ <;> omega
        · have := (List.cons.inj h2).1
          omega
      · simp only [List.filter_cons, hp, if_true, List.map_cons] at h1
        rcases h1 with h1 | h1
        · rcases List.cons_lt_cons_iff.mp h1 with h1 | ⟨h1, -⟩ <;> omega
        · have := (List.cons.inj h1).1
          omega

theorem restr_compl {n : ℕ} (α : Fin n → ℕ) (A : Finset (Fin n)) :
    restr α Aᶜ = ((List.finRange n).filter (fun i => !decide (i ∈ A))).map α := by
  unfold restr
  congr 1
  apply List.filter_congr
  intro i _
  simp [Finset.mem_compl]

theorem perm_split {n : ℕ} (α : Fin n → ℕ) (A : Finset (Fin n)) :
    (List.ofFn α).Perm (restr α A ++ restr α Aᶜ) := by
  rw [restr_compl, List.ofFn_eq_map]
  unfold restr
  rw [← List.map_append]
  exact ((List.filter_append_perm _ _).map α).symm

theorem sorted_desc (l : List ℕ) : (sortDesc l).Pairwise (· ≥ ·) :=
  List.pairwise_insertionSort _ _

theorem sort_perm (l : List ℕ) : (sortDesc l).Perm l := List.perm_insertionSort _ _

theorem key (x y : List ℕ) (hl : x.length = y.length) (h : sortDesc x < sortDesc y) :
    Crit x y := by
  obtain ⟨v, hv1, hv2⟩ := crit_of_lt _ _ (sorted_desc x) (sorted_desc y)
    (by unfold sortDesc; rw [List.length_insertionSort, List.length_insertionSort]; exact hl) h
  refine ⟨v, ?_, fun w hw => ?_⟩
  · rwa [cnt_perm (sort_perm x), cnt_perm (sort_perm y)] at hv1
  · have := hv2 w hw
    rwa [cnt_perm (sort_perm x), cnt_perm (sort_perm y)] at this

theorem perm_of_sort_eq {x y : List ℕ} (h : sortDesc x = sortDesc y) : x.Perm y :=
  (sort_perm x).symm.trans (h ▸ sort_perm y)

theorem X_main : ∀ (n : ℕ) (A : Finset (Fin n)) (α β : Fin n → ℕ),
    desLE (restr α A) (restr β A) → desLE (restr α Aᶜ) (restr β Aᶜ) →
    desLE (List.ofFn α) (List.ofFn β) := by
  intro n A α β h1 h2
  have hpa := perm_split α A
  have hpb := perm_split β A
  have len1 : (restr α A).length = (restr β A).length := by unfold restr; simp
  have len2 : (restr α Aᶜ).length = (restr β Aᶜ).length := by unfold restr; simp
  have lenf : (List.ofFn α).length = (List.ofFn β).length := by simp
  unfold desLE at h1 h2 ⊢
  by_cases hs : sortDesc (restr α A) < sortDesc (restr β A) ∨
      sortDesc (restr α Aᶜ) < sortDesc (restr β Aᶜ)
  · left
    have W1 : Crit (restr α A) (restr β A) ∨ ∀ w, cnt (restr α A) w = cnt (restr β A) w := by
      rcases h1 with h | ⟨h, -⟩
      · exact Or.inl (key _ _ len1 h)
      · exact Or.inr (cnt_perm (perm_of_sort_eq h))
    have W2 : Crit (restr α Aᶜ) (restr β Aᶜ) ∨
        ∀ w, cnt (restr α Aᶜ) w = cnt (restr β Aᶜ) w := by
      rcases h2 with h | ⟨h, -⟩
      · exact Or.inl (key _ _ len2 h)
      · exact Or.inr (cnt_perm (perm_of_sort_eq h))
    have hc := crit_append W1 W2 (hs.imp (key _ _ len1) (key _ _ len2))
    have hc' : Crit (List.ofFn α) (List.ofFn β) := by
      obtain ⟨v, hv1, hv2⟩ := hc
      refine ⟨v, ?_, fun w hw => ?_⟩
      · rwa [cnt_perm hpa, cnt_perm hpb]
      · rw [cnt_perm hpa, cnt_perm hpb]; exact hv2 w hw
    rcases lt_trich (sortDesc (List.ofFn α)) (sortDesc (List.ofFn β)) with h | h | h
    · exact h
    · exact absurd (cnt_perm (perm_of_sort_eq h)) (fun e => crit_not_eq hc' e)
    · exact absurd (key _ _ lenf.symm h) (fun e => crit_asymm hc' e)
  · right
    rw [not_or] at hs
    obtain ⟨e1, l1⟩ := h1.resolve_left hs.1
    obtain ⟨e2, l2⟩ := h2.resolve_left hs.2
    have hp : (List.ofFn α).Perm (List.ofFn β) :=
      hpa.trans (((perm_of_sort_eq e1).append (perm_of_sort_eq e2)).trans hpb.symm)
    refine ⟨List.Perm.eq_of_pairwise' (sorted_desc _) (sorted_desc _)
      (((sort_perm _).trans hp).trans (sort_perm _).symm), ?_⟩
    rw [restr_compl, restr_compl] at l2
    unfold restr at l1
    rw [List.ofFn_eq_map, List.ofFn_eq_map]
    exact lex_merge α β (fun i => decide (i ∈ A)) _ l1 l2

end OMA.X_arxiv_2509_24252

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_24252.main := OMA.X_arxiv_2509_24252.X_main
