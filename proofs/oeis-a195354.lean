import OMAStatements.S_oeis_a195354
open OMA.S_oeis_a195354

lemma a195354_search (n k q : ℕ) :
    search n k = some q ↔
      Valid n q ∧ q ≤ k ∧ ∀ s, s ≤ k → Valid n s → s ≤ q := by
  induction k with
  | zero =>
    by_cases hq : q = 0
    · subst q
      by_cases hv : Valid n 0 <;> simp [search, hv]
    · have hle : ¬ q ≤ 0 := by omega
      by_cases hv : Valid n 0 <;> simp [search, hv, hle, Ne.symm hq]
  | succ k ih =>
    by_cases hv : Valid n (k+1)
    · rw [search, if_pos hv]
      constructor
      · intro h
        have hq : k+1 = q := Option.some.inj h
        subst q
        exact ⟨hv, le_rfl, fun _ hs _ => hs⟩
      · rintro ⟨_, hle, hmax⟩
        have hh := hmax (k+1) le_rfl hv
        exact congrArg some (by omega)
    · rw [search, if_neg hv, ih]
      constructor
      · rintro ⟨hq, hle, hmax⟩
        refine ⟨hq, by omega, ?_⟩
        intro s hs hvs
        have hsk : s ≤ k := by
          by_contra hn
          have he : s = k+1 := by omega
          exact hv (he ▸ hvs)
        exact hmax s hsk hvs
      · rintro ⟨hq, hle, hmax⟩
        have hqk : q ≤ k := by
          by_contra hn
          have he : q = k+1 := by omega
          exact hv (he ▸ hq)
        exact ⟨hq, hqk, fun s hs hvs => hmax s (by omega) hvs⟩

lemma a195354_selected (n p : ℕ) : selected n = some p ↔ Best n p := by
  by_cases hn : 5 < n ∧ n % 2 = 1
  · rw [selected, if_pos hn]
    constructor
    · intro hs
      cases hfind : search n n with
      | none => simp [hfind] at hs
      | some q =>
        have hp : (n-q)/2 = p := by simpa [hfind] using hs
        obtain ⟨⟨hq, hprime, he⟩, _, hmax⟩ := (a195354_search n n q).mp hfind
        refine ⟨hn.1, hn.2, hp ▸ hprime, q, hq, ?_, ?_⟩
        · simpa only [hp] using he
        · intro r s hr hsp hrep
          have hsle : s ≤ n := by omega
          have hrval : (n-s)/2 = r := by omega
          exact hmax s hsle ⟨hsp, by simpa only [hrval] using hr,
            by simpa only [hrval] using hrep⟩
    · rintro ⟨_, _, hp, q, hq, he, hmax⟩
      have hqp : (n-q)/2 = p := by omega
      have hfind : search n n = some q := by
        apply (a195354_search n n q).mpr
        refine ⟨⟨hq, by simpa only [hqp] using hp, by simpa only [hqp] using he⟩,
          by omega, ?_⟩
        intro s _ hvalid
        exact hmax ((n-s)/2) s hvalid.2.1 hvalid.1 hvalid.2.2
      simp [hfind, hqp]
  · rw [selected, if_neg hn]
    constructor
    · simp
    · intro h
      exact (hn ⟨h.1,h.2.1⟩).elim

lemma a195354_run_none (k : ℕ) (h : selected (k+1) = none) :
    run (k+1) = run k := by
  cases he : run k with
  | mk b out => simp [run, he, h]

lemma a195354_run_some (k p : ℕ) (h : selected (k+1) = some p) :
    run (k+1) =
      if (run k).1 < p then (p, (run k).2 ++ [(k+1,p)]) else run k := by
  cases he : run k with
  | mk b out => simp [run, he, h]

lemma a195354_bound (N p : ℕ) (hp : 0 < p) :
    (run N).1 < p ↔ ∀ m r, m ≤ N → selected m = some r → r < p := by
  induction N with
  | zero =>
    constructor
    · intro _ m r hm hs
      have he : m = 0 := by omega
      subst m
      simp [selected] at hs
    · intro _
      exact hp
  | succ N ih =>
    have hsplit : (∀ m r, m ≤ N+1 → selected m = some r → r < p) ↔
        (∀ m r, m ≤ N → selected m = some r → r < p) ∧
        (∀ r, selected (N+1) = some r → r < p) := by
      constructor
      · intro h
        exact ⟨fun m r hm => h m r (by omega), fun r => h (N+1) r le_rfl⟩
      · rintro ⟨hprev, hlast⟩ m r hm hr
        by_cases h : m ≤ N
        · exact hprev m r h hr
        · have he : m = N+1 := by omega
          subst m
          exact hlast r hr
    rw [hsplit, ← ih]
    cases hs : selected (N+1) with
    | none => simp [a195354_run_none N hs]
    | some r =>
      rw [a195354_run_some N r hs]
      simp only [Option.some.injEq, forall_eq']
      split <;> omega

lemma a195354_records (N n p : ℕ) :
    (n,p) ∈ (run N).2 ↔
      n ≤ N ∧ selected n = some p ∧
        ∀ m r, m < n → selected m = some r → r < p := by
  induction N with
  | zero =>
    constructor
    · simp [run]
    · rintro ⟨hn, hs, _⟩
      have he : n = 0 := by omega
      subst n
      simp [selected] at hs
  | succ N ih =>
    have hsplit :
        (n ≤ N+1 ∧ selected n = some p ∧
          ∀ m r, m < n → selected m = some r → r < p) ↔
        (n ≤ N ∧ selected n = some p ∧
          ∀ m r, m < n → selected m = some r → r < p) ∨
        (n = N+1 ∧ selected (N+1) = some p ∧
          ∀ m r, m ≤ N → selected m = some r → r < p) := by
      constructor
      · rintro ⟨hn, hs, hlt⟩
        by_cases h : n ≤ N
        · exact Or.inl ⟨h, hs, hlt⟩
        · have he : n = N+1 := by omega
          subst n
          exact Or.inr ⟨rfl, hs, fun m r hm => hlt m r (by omega)⟩
      · rintro (⟨hn, hs, hlt⟩ | ⟨rfl, hs, hlt⟩)
        · exact ⟨by omega, hs, hlt⟩
        · exact ⟨le_rfl, hs, fun m r hm => hlt m r (by omega)⟩
    rw [hsplit, ← ih]
    cases hs : selected (N+1) with
    | none => simp [a195354_run_none N hs]
    | some r =>
      have hr : 0 < r := ((a195354_selected (N+1) r).mp hs).2.2.1.pos
      have hb := a195354_bound N r hr
      rw [a195354_run_some N r hs]
      by_cases h : (run N).1 < r
      · have hlt := hb.mp h
        simp only [if_pos h, List.mem_append, List.mem_singleton,
          Prod.mk.injEq, Option.some.injEq]
        constructor
        · rintro (ha | ⟨hn, hp⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨hn, hp.symm, by subst p; exact hlt⟩
        · rintro (ha | ⟨hn, hp, _⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨hn, hp.symm⟩
      · simp only [if_neg h, Option.some.injEq]
        constructor
        · exact Or.inl
        · rintro (ha | ⟨_, hp, hlt⟩)
          · exact ha
          · subst p
            exact (h (hb.mpr hlt)).elim

theorem OMA.solution : type_of% @OMA.S_oeis_a195354.main := by
  refine ⟨a195354_selected, ?_⟩
  intro N n p
  simpa only [a195354_selected] using a195354_records N n p
