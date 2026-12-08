import OMAStatements.S_mo_283411

open OMA.S_mo_283411

theorem OMA.solution : type_of% @OMA.S_mo_283411.main := by
  intro C Q _ step edge region start h1 h2 h3
  classical
  have : Fintype Q := Fintype.ofFinite Q
  let InfEdge : Q → Prop := fun q => ∃ g : ℕ → Q, g 0 = q ∧ ∀ n, edge (g n) (g (n + 1))
  have hB : ∀ c, InfEdge (region c) → ∃ f : ℕ → C, f 0 = c ∧ ∀ n, step (f n) (f (n + 1)) := by
    rintro c ⟨g, hg0, hg⟩
    have key : ∀ n (s : {c' : C // region c' = g n}),
        ∃ d : {d : C // region d = g (n + 1)}, step s.1 d.1 := by
      intro n s
      obtain ⟨d, hd, hdr⟩ := h2 s.1 (g (n + 1)) (by rw [s.2]; exact hg n)
      exact ⟨⟨d, hdr⟩, hd⟩
    choose F hF using key
    let seq : (n : ℕ) → {c' : C // region c' = g n} := fun n =>
      Nat.rec (motive := fun n => {c' : C // region c' = g n}) ⟨c, hg0.symm⟩
        (fun n s => F n s) n
    exact ⟨fun n => (seq n).1, rfl, fun n => hF n (seq n)⟩
  have hpre : ∀ q q', edge q q' → InfEdge q' → InfEdge q := by
    rintro q q' hq ⟨g, hg0, hg⟩
    refine ⟨fun n => Nat.casesOn (motive := fun _ => Q) n q (fun k => g k), rfl, ?_⟩
    intro n
    cases n with
    | zero => show edge q (g 0); rw [hg0]; exact hq
    | succ k => exact hg k
  have hwf : WellFounded (fun y x : {q : Q // ¬ InfEdge q} => edge x.1 y.1) := by
    rw [wellFounded_iff_isEmpty_descending_chain]
    exact ⟨fun ⟨f, hf⟩ => (f 0).2 ⟨fun n => (f n).1, rfl, fun n => hf n⟩⟩
  have hbdd : ∀ q, ¬ InfEdge q →
      ∃ B : ℕ, ∀ c, region c = q → ∀ m, HasTrace step c m → m ≤ B := by
    intro q hq
    refine hwf.induction (C := fun x : {q : Q // ¬ InfEdge q} =>
      ∃ B : ℕ, ∀ c, region c = x.1 → ∀ m, HasTrace step c m → m ≤ B) ⟨q, hq⟩ ?_
    intro x ih
    have hs : ∀ q' : Q, ∃ B : ℕ,
        edge x.1 q' → ∀ c, region c = q' → ∀ m, HasTrace step c m → m ≤ B := by
      intro q'
      by_cases h : edge x.1 q'
      · obtain ⟨B, hB⟩ := ih ⟨q', fun hinf => x.2 (hpre _ _ h hinf)⟩ h
        exact ⟨B, fun _ => hB⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose Bf hBf using hs
    refine ⟨Finset.univ.sup Bf + 1, ?_⟩
    intro c hc m hm
    cases hm with
    | zero => omega
    | next hstep htr =>
      rename_i d m'
      have e1 := hBf (region d) (by rw [← hc]; exact h1 _ _ hstep) d rfl m' htr
      have e2 := Finset.le_sup (f := Bf) (Finset.mem_univ (region d))
      omega
  have hnot : ¬ InfEdge (region start) := fun hinf => h3 (hB start hinf)
  obtain ⟨B, hB'⟩ := hbdd _ hnot
  let S : Set ℕ := {m | HasTrace step start m}
  have hne : S.Nonempty := ⟨0, HasTrace.zero start⟩
  have hbd : BddAbove S := ⟨B, fun m hm => hB' start rfl m hm⟩
  exact ⟨sSup S, Nat.sSup_mem hne hbd, fun m hm => le_csSup hbd hm⟩
