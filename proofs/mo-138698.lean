import OMAStatements.S_mo_138698

open OMA.S_mo_138698

theorem OMA.solution : type_of% @OMA.S_mo_138698.main := by
  intro A _ F val hsat n hn φ edge hedge
  have hn0 : 0 < n := by omega
  have hle : ∀ x : Fin n → A, ∀ i : Fin n,
      (φ (x i) (x (finRotate n i)) : ℝ) ≤ cycleMax hn0 φ x := by
    intro x i
    unfold cycleMax
    apply Finset.le_max'
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hnn : ∀ x : Fin n → A, 0 ≤ cycleMax hn0 φ x := fun x =>
    le_trans (φ (x ⟨0, hn0⟩) (x (finRotate n ⟨0, hn0⟩))).2.1 (hle x ⟨0, hn0⟩)
  have hbdd : BddBelow (Set.range (cycleMax hn0 φ)) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hnn x⟩
  have hne : (Set.range (cycleMax hn0 φ)).Nonempty :=
    ⟨_, ⟨fun _ => Classical.arbitrary A, rfl⟩⟩
  constructor
  · rintro ⟨a, ha, hno⟩
    refine ⟨a, ha, ?_⟩
    by_contra hcon
    push_neg at hcon
    apply hno
    have hsInf0 : ∀ ε : ℝ, 0 < ε → ∃ x, cycleMax hn0 φ x < ε := by
      intro ε hε
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Real.lt_sInf_add_pos hne hε
      exact ⟨x, by linarith⟩
    obtain ⟨x, hx⟩ := hsat n (fun k => edge ⟨k % n, Nat.mod_lt _ hn0⟩) (fun _ => 0) (by
      intro s ε hε
      obtain ⟨x, hx⟩ := hsInf0 ε hε
      refine ⟨x, fun k _ => ?_⟩
      show (val (edge ⟨k % n, Nat.mod_lt _ hn0⟩) x : ℝ) ≤ 0 + ε
      rw [hedge]
      have := hle x ⟨k % n, Nat.mod_lt _ hn0⟩
      linarith)
    refine ⟨x, fun i => ?_⟩
    have h1 : (val (edge ⟨i.val % n, Nat.mod_lt _ hn0⟩) x : ℝ) ≤ 0 := hx i.val
    have hi : (⟨i.val % n, Nat.mod_lt _ hn0⟩ : Fin n) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [hi, hedge] at h1
    exact le_antisymm h1 (φ _ _).2.1
  · rintro ⟨a, ha, hpos⟩
    refine ⟨a, ha, ?_⟩
    rintro ⟨x, hx⟩
    have h0 : cycleMax hn0 φ x ≤ 0 := by
      unfold cycleMax
      apply Finset.max'_le
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact (hx i).le
    have : sInf (Set.range (cycleMax hn0 φ)) ≤ 0 := csInf_le_of_le hbdd ⟨x, rfl⟩ h0
    linarith
