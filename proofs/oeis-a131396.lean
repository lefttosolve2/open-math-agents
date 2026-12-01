import OMAStatements.S_oeis_a131396

open OMA.S_oeis_a131396

theorem OMA.solution : type_of% @OMA.S_oeis_a131396.main := by
  intro tail hd
  let d := difference tail
  have hzero : d 0 = 0 := rfl
  have covers (s : Set ℤ) : s ⊆ Set.range d := fun z _ => hd.surjective z
  have hp : (Set.ofPred fun i => 0 < d i).Infinite :=
    (Set.Ioi_infinite (0 : ℤ)).preimage (covers _)
  have hn : (Set.ofPred fun i => d i < 0).Infinite :=
    (Set.Iio_infinite (0 : ℤ)).preimage (covers _)
  change Set.range (Nat.nth (fun i => 0 < d i)) =
    Set.Ioi 0 \ Set.range (Nat.nth (fun i => d i < 0))
  rw [Nat.range_nth_of_infinite hp, Nat.range_nth_of_infinite hn]
  ext i
  change 0 < d i ↔ 0 < i ∧ ¬ d i < 0
  constructor
  · intro h
    refine ⟨Nat.pos_of_ne_zero ?_, not_lt_of_gt h⟩
    rintro rfl
    exact (ne_of_gt h) hzero
  · rintro ⟨hi, h⟩
    have hne : d i ≠ 0 := fun e => hi.ne' (hd.injective (e.trans hzero.symm))
    omega
