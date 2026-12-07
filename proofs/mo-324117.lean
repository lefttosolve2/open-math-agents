import OMAStatements.S_mo_324117

open OMA.S_mo_324117

namespace OMA.P_mo_324117

theorem run_nil (i : ℕ) : run [] i = [i] := by
  simp [run]

theorem run_true (w : List Bool) (i : ℕ) : run (true :: w) i = run w (i + 1) := by
  simp [run]

theorem run_false (w : List Bool) (i : ℕ) : run (false :: w) i = i :: run w 1 := by
  simp [run]

theorem run_maps : ∀ (w : List Bool) (i : ℕ), 0 < i →
    (∀ x ∈ run w i, 0 < x) ∧ (run w i).sum = w.length + i := by
  intro w
  induction w with
  | nil =>
    intro i hi
    rw [run_nil]
    refine ⟨?_, by simp⟩
    intro x hx
    simp at hx
    omega
  | cons l w ih =>
    intro i hi
    cases l with
    | true =>
      rw [run_true]
      obtain ⟨h1, h2⟩ := ih (i + 1) (by omega)
      refine ⟨h1, ?_⟩
      rw [h2]
      simp only [List.length_cons]
      omega
    | false =>
      rw [run_false]
      obtain ⟨h1, h2⟩ := ih 1 (by omega)
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hi
        · exact h1 x hx
      · rw [List.sum_cons, h2]
        simp only [List.length_cons]
        omega

theorem run_head : ∀ (w : List Bool) (i : ℕ), ∃ h t, run w i = h :: t ∧ i ≤ h := by
  intro w
  induction w with
  | nil =>
    intro i
    exact ⟨i, [], run_nil i, le_refl i⟩
  | cons l w ih =>
    intro i
    cases l with
    | true =>
      obtain ⟨h, t, e, hle⟩ := ih (i + 1)
      exact ⟨h, t, by rw [run_true, e], by omega⟩
    | false =>
      exact ⟨i, run w 1, run_false w i, le_refl i⟩

theorem run_inj : ∀ (w w' : List Bool) (i : ℕ), w.length = w'.length →
    run w i = run w' i → w = w' := by
  intro w
  induction w with
  | nil =>
    intro w' i hl _
    cases w' with
    | nil => rfl
    | cons a b => simp at hl
  | cons l w ih =>
    intro w' i hl he
    cases w' with
    | nil => simp at hl
    | cons l' w' =>
      have hl' : w.length = w'.length := by simpa using hl
      cases l <;> cases l'
      · rw [run_false, run_false] at he
        have := ih w' 1 hl' (List.cons.inj he).2
        rw [this]
      · rw [run_false, run_true] at he
        obtain ⟨h, t, e, hle⟩ := run_head w' (i + 1)
        rw [e] at he
        have := (List.cons.inj he).1
        omega
      · rw [run_true, run_false] at he
        obtain ⟨h, t, e, hle⟩ := run_head w (i + 1)
        rw [e] at he
        have := (List.cons.inj he).1
        omega
      · rw [run_true, run_true] at he
        rw [ih w' (i + 1) hl' he]

theorem run_rep : ∀ (k : ℕ) (w : List Bool) (i : ℕ),
    run (List.replicate k true ++ w) i = run w (i + k) := by
  intro k
  induction k with
  | zero =>
    intro w i
    simp
  | succ k ih =>
    intro w i
    rw [List.replicate_succ, List.cons_append, run_true, ih]
    have : i + 1 + k = i + (k + 1) := by omega
    rw [this]

theorem run_surj : ∀ (c : List ℕ), (∀ x ∈ c, 0 < x) → ∀ (k i : ℕ),
    ∃ w : List Bool, w.length = k + c.sum ∧ run w i = (i + k) :: c := by
  intro c
  induction c with
  | nil =>
    intro _ k i
    refine ⟨List.replicate k true, by simp, ?_⟩
    have := run_rep k [] i
    rw [List.append_nil, run_nil] at this
    exact this
  | cons y c ih =>
    intro hpos k i
    have hy : 0 < y := hpos y (by simp)
    obtain ⟨w', hw'l, hw'⟩ :=
      ih (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) (y - 1) 1
    refine ⟨List.replicate k true ++ false :: w', ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate, List.length_cons,
        List.sum_cons, hw'l]
      omega
    · rw [run_rep, run_false, hw']
      have : 1 + (y - 1) = y := by omega
      rw [this]

end OMA.P_mo_324117

theorem OMA.solution : type_of% @OMA.S_mo_324117.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    have hw' : w.length = n := hw
    obtain ⟨h1, h2⟩ := OMA.P_mo_324117.run_maps w 1 (by omega)
    show (∀ x ∈ run w 1, 0 < x) ∧ (run w 1).sum = n + 1
    exact ⟨h1, by rw [h2, hw']⟩
  · intro w hw w' hw' he
    have h1 : w.length = n := hw
    have h2 : w'.length = n := hw'
    exact OMA.P_mo_324117.run_inj w w' 1 (by rw [h1, h2]) he
  · intro c hc
    obtain ⟨hpos, hsum⟩ := hc
    cases c with
    | nil => simp at hsum
    | cons x c =>
      have hx : 0 < x := hpos x (by simp)
      obtain ⟨w, hl, hw⟩ := OMA.P_mo_324117.run_surj c
        (fun y hy => hpos y (List.mem_cons_of_mem _ hy)) (x - 1) 1
      refine ⟨w, ?_, ?_⟩
      · show w.length = n
        rw [List.sum_cons] at hsum
        omega
      · show run w 1 = x :: c
        rw [hw]
        have : 1 + (x - 1) = x := by omega
        rw [this]
