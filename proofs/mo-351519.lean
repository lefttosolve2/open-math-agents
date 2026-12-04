import OMAStatements.S_mo_351519
import Mathlib

open OMA.S_mo_351519

private lemma scan : ∀ (n : ℕ) (xs : List Edge), xs.length ≤ n →
    scanBudget xs ≤ xs.length * (xs.length + 1) := by
  intro n
  induction n with
  | zero =>
    intro xs h
    obtain rfl : xs = [] := List.length_eq_zero_iff.1 (by omega)
    simp [scanBudget]
  | succ n ih =>
    intro xs h
    cases xs with
    | nil => simp [scanBudget]
    | cons e es =>
      have hl : (remainder e es).length ≤ es.length := List.length_filter_le _ _
      have h1 := ih (remainder e es) (by simp only [List.length_cons] at h; omega)
      have h2 : (remainder e es).length * ((remainder e es).length + 1) ≤
          es.length * (es.length + 1) := Nat.mul_le_mul hl (by omega)
      rw [scanBudget]
      simp only [List.length_cons]
      nlinarith

private def Dj (a b : Edge) : Prop := a.1 ≠ b.1 ∧ a.2 ≠ b.2

private lemma lemA : ∀ (ms : List Edge) (c : Finset Cut), ms.Pairwise Dj →
    Covers c ms → ms.length ≤ c.card := by
  intro ms
  induction ms with
  | nil => intro c _ _; simp
  | cons e ms ih =>
    intro c hp hc
    rw [List.pairwise_cons] at hp
    obtain ⟨x, hx, hxe⟩ : ∃ x ∈ c, x = Sum.inl e.1 ∨ x = Sum.inr e.2 := by
      rcases hc e (by simp) with h | h
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl⟩
    have h1 := ih (c.erase x) hp.2 (by
      intro f hf
      have hd := hp.1 f hf
      rcases hc f (by simp [hf]) with h | h
      · left
        refine Finset.mem_erase.2 ⟨?_, h⟩
        rcases hxe with rfl | rfl
        · intro h'; exact hd.1 (Sum.inl.inj h').symm
        · intro h'; cases h'
      · right
        refine Finset.mem_erase.2 ⟨?_, h⟩
        rcases hxe with rfl | rfl
        · intro h'; cases h'
        · intro h'; exact hd.2 (Sum.inr.inj h').symm)
    rw [Finset.card_erase_of_mem hx] at h1
    have := Finset.card_pos.2 ⟨x, hx⟩
    simp only [List.length_cons]
    omega

private lemma lemB : ∀ (n : ℕ) (es : List Edge), es.length ≤ n → es.Pairwise Precedes →
    Covers (solve es).1 es ∧ (solve es).1.card ≤ (solve es).2.length ∧
    (solve es).2.Pairwise Dj ∧ (∀ e ∈ (solve es).2, e ∈ es) ∧
    (solve es).2.length ≤ es.length := by
  intro n
  induction n with
  | zero =>
    intro es h _
    obtain rfl : es = [] := List.length_eq_zero_iff.1 (by omega)
    simp [solve, Covers]
  | succ n ih =>
    intro es h hp
    cases es with
    | nil => simp [solve, Covers]
    | cons e es =>
      have hl : (remainder e es).length ≤ es.length := List.length_filter_le _ _
      rw [List.pairwise_cons] at hp
      obtain ⟨c1, c2, c3, c4, c5⟩ := ih (remainder e es)
        (by simp only [List.length_cons] at h; omega) (hp.2.sublist List.filter_sublist)
      have hsym : es.Pairwise (fun a b => Precedes a b ∨ Precedes b a) :=
        hp.2.imp Or.inl
      have : Std.Symm (fun a b : Edge => Precedes a b ∨ Precedes b a) := ⟨fun _ _ h => h.symm⟩
      have hall := hsym.forall
      rw [solve]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · unfold chosen
          split_ifs
          · left; simp
          · right; simp
        · by_cases hr : f ∈ remainder e es
          · rcases c1 f hr with h' | h'
            · left; exact Finset.mem_insert_of_mem h'
            · right; exact Finset.mem_insert_of_mem h'
          · have hne : ¬ (f.1 ≠ e.1 ∧ f.2 ≠ e.2) := by
              intro h'
              exact hr (List.mem_filter.2 ⟨hf, by simpa using h'⟩)
            unfold chosen
            split_ifs with hany
            · left
              rw [List.any_eq_true] at hany
              obtain ⟨g, hg, hg'⟩ := hany
              simp only [decide_eq_true_eq] at hg'
              by_cases h1 : f.1 = e.1
              · simp [h1]
              · exfalso
                have h2 : f.2 = e.2 := by
                  by_contra h2; exact hne ⟨h1, h2⟩
                have pf := hp.1 f hf
                have pg := hp.1 g hg
                have hfg : f ≠ g := by
                  rintro rfl; exact h1 hg'.1
                have := hall hf hg hfg
                unfold Precedes at pf pg this
                omega
            · right
              by_cases h2 : f.2 = e.2
              · simp [h2]
              · exfalso
                have h1 : f.1 = e.1 := by
                  by_contra h1; exact hne ⟨h1, h2⟩
                exact hany (List.any_eq_true.2 ⟨f, hf, by simpa using ⟨h1, h2⟩⟩)
      · have := Finset.card_insert_le (chosen e es) (solve (remainder e es)).1
        simp only [List.length_cons]
        omega
      · rw [List.pairwise_cons]
        refine ⟨fun m hm => ?_, c3⟩
        have := (List.mem_filter.1 (c4 m hm)).2
        simp only [decide_eq_true_eq] at this
        exact ⟨fun h => this.1 h.symm, fun h => this.2 h.symm⟩
      · intro m hm
        rcases List.mem_cons.1 hm with rfl | hm
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_filter.1 (c4 m hm)).1
      · simp only [List.length_cons]
        omega

private lemma strip (es : List Edge) (hp : es.Pairwise Precedes) (c : Finset Cut)
    (hc : Covers c es) : (solve es).1.card ≤ c.card := by
  obtain ⟨-, c2, c3, c4, -⟩ := lemB es.length es le_rfl hp
  exact c2.trans (lemA _ c c3 fun e he => hc e (c4 e he))

private lemma conj2 : ∀ {p ps} (g : Diagram p ps),
    successful g (plan g) ∧ Minimum g (count (plan g)) := by
  intro p ps g
  induction g with
  | nil p =>
    refine ⟨rfl, ⟨[], rfl, rfl⟩, ?_⟩
    rintro u ⟨cs, -, rfl⟩
    exact Nat.zero_le _
  | cons es ordered within tail ih =>
    have hs : successful (Diagram.cons es ordered within tail)
        (plan (Diagram.cons es ordered within tail)) :=
      ⟨(lemB es.length es le_rfl ordered).1, ih.1⟩
    refine ⟨hs, ⟨_, hs, rfl⟩, ?_⟩
    rintro u ⟨cs, hcs, rfl⟩
    cases cs with
    | nil => exact hcs.elim
    | cons c cs =>
      have h1 := strip es ordered c hcs.1
      have h2 := ih.2.2 ⟨cs, hcs.2, rfl⟩
      simp only [plan, count, List.map_cons, List.sum_cons] at h2 ⊢
      omega

private lemma scoreS : ∀ (bs : List ℕ) (a d : ℕ),
    score a bs ≤ score (a + d) bs ∧ score (a + d) bs ≤ score a bs + d := by
  intro bs
  induction bs with
  | nil => intro a d; simp [score]
  | cons b bs ih =>
    intro a d
    obtain ⟨h1, h2⟩ := ih (b - min (a + d) b) (min (a + d) b - min a b)
    have : b - min (a + d) b + (min (a + d) b - min a b) = b - min a b := by omega
    rw [this] at h1 h2
    simp only [score]
    omega

private lemma upper : ∀ {p ps} (g : Diagram p ps) (a : ℕ), p.1 ≤ a →
    count (plan g) ≤ score a (ps.map fun q : Population => q.1 + q.2) := by
  intro p ps g
  induction g with
  | nil p => intro a _; simp [plan, count]
  | @cons p q ps es ordered within tail ih =>
    intro a ha
    have h1 : (solve es).1.card ≤ p.1 := by
      have := strip es ordered ((Finset.range p.1).map ⟨Sum.inl, Sum.inl_injective⟩)
        (fun e he => Or.inl (Finset.mem_map.2 ⟨e.1, Finset.mem_range.2 (within e he).1, rfl⟩))
      simpa using this
    have h2 : (solve es).1.card ≤ q.2 := by
      have := strip es ordered ((Finset.range q.2).map ⟨Sum.inr, Sum.inr_injective⟩)
        (fun e he => Or.inr (Finset.mem_map.2 ⟨e.2, Finset.mem_range.2 (within e he).2, rfl⟩))
      simpa using this
    have h3 := ih q.1 le_rfl
    simp only [plan, count, List.map_cons, List.sum_cons, score] at h3 ⊢
    rcases le_total q.1 (q.1 + q.2 - min a (q.1 + q.2)) with h | h
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      have := (scoreS (ps.map fun q : Population => q.1 + q.2) q.1 k).1
      rw [← hk] at this
      omega
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      have := (scoreS (ps.map fun q : Population => q.1 + q.2)
        (q.1 + q.2 - min a (q.1 + q.2)) k).2
      rw [← hk] at this
      omega

private lemma exist : ∀ (bs : List ℕ) (a c : ℕ), ∃ ps : List Population,
    ps.map (fun q : Population => q.1 + q.2) = bs ∧
    ∃ g : Diagram (a, c) ps, count (plan g) = score a bs := by
  intro bs
  induction bs with
  | nil => intro a c; exact ⟨[], rfl, .nil _, rfl⟩
  | cons b bs ih =>
    intro a c
    obtain ⟨ps, hps, g, hg⟩ := ih (b - min a b) (min a b)
    have ord : ((List.range (min a b)).map fun i => ((i, i) : Edge)).Pairwise Precedes :=
      List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => ⟨h.le, h.le⟩)
    have dj : ((List.range (min a b)).map fun i => ((i, i) : Edge)).Pairwise Dj :=
      List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => ⟨h.ne, h.ne⟩)
    have wi : ∀ e ∈ (List.range (min a b)).map fun i => ((i, i) : Edge),
        e.1 < (a, c).1 ∧ e.2 < (b - min a b, min a b).2 := by
      intro e he
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
      have := List.mem_range.1 hi
      simp only
      omega
    refine ⟨(b - min a b, min a b) :: ps, ?_, Diagram.cons _ ord wi g, ?_⟩
    · simp only [List.map_cons, hps]
      congr 1
      omega
    · obtain ⟨b1, b2, -, -, b5⟩ := lemB _ _ le_rfl ord
      have := lemA _ _ dj b1
      simp only [List.length_map, List.length_range] at this b5
      simp only [plan, count, List.map_cons, List.sum_cons, score] at hg ⊢
      omega

theorem OMA.solution : type_of% @OMA.S_mo_351519.main := by
  refine ⟨fun n ns => ⟨?_, ?_⟩, fun g => conj2 g, fun xs => scan _ xs le_rfl⟩
  · obtain ⟨ps, hps, g, hg⟩ := exist ns n 0
    exact ⟨(n, 0), ps, rfl, hps, g, hg ▸ (conj2 g).2⟩
  · rintro k ⟨p, ps, rfl, rfl, g, hg⟩
    rw [hg.unique (conj2 g).2]
    exact (upper g p.1 le_rfl).trans (scoreS _ p.1 p.2).1
