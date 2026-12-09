import OMAStatements.S_mo_392236

open OMA.S_mo_392236

private theorem encode {n m : ℕ} (a b : Fin m → Fin n) (rev : Fin m → Bool) (v : Fin n) :
    linearDegree a b (fun e => if rev e then 1 else 0) v = degree a b rev v := by
  unfold linearDegree degree
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro e _
  cases h : rev e <;> simp [h]

theorem OMA.solution : type_of% @OMA.S_mo_392236.main := by
  intro n m a b r
  constructor
  · rintro ⟨rev, hr⟩
    let d := degree a b rev
    cases n with
    | zero => exact ⟨fun e => if rev e then 1 else 0, 0, 0, fun e => by cases h : rev e <;> simp [h],
        le_rfl, by omega, fun v => Fin.elim0 v⟩
    | succ n =>
      obtain ⟨v, hv, hmin⟩ := (Finset.univ : Finset (Fin (n+1))).exists_min_image d Finset.univ_nonempty
      obtain ⟨w, hw, hmax⟩ := (Finset.univ : Finset (Fin (n+1))).exists_max_image d Finset.univ_nonempty
      refine ⟨fun e => if rev e then 1 else 0, d v, d w, fun e => by cases h : rev e <;> simp [h],
        hmin w hw, ?_, fun t => ?_⟩
      · exact Nat.sub_le_of_le_add (by simpa [d, Nat.add_comm] using hr w v)
      · rw [encode]
        exact ⟨hmin _ (Finset.mem_univ _), hmax _ (Finset.mem_univ _)⟩
  · rintro ⟨z,lo,hi,hz,hlh,hd,hbound⟩
    let rev := fun e => decide (z e = 1)
    have ez : (fun e => if rev e then 1 else 0) = z := by
      funext e
      have := hz e
      by_cases he : z e = 1 <;> simp [rev,he] <;> omega
    refine ⟨rev, fun v w => ?_⟩
    rw [← encode, ← encode, ez]
    have := (hbound v).2
    have := (hbound w).1
    omega
