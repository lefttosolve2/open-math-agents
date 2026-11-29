import OMAStatements.S_mo_357250

open Finset

private def zeroIndicator (b : Bool) : ZMod 3 := if b = false then 1 else 0

private theorem cast_zero_count {α : Type} [Fintype α] (f : α → Bool) :
    ((univ.filter (fun j => f j = false)).card : ZMod 3) = ∑ j, zeroIndicator (f j) := by
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  simp [zeroIndicator]

/-- The three changed positions contribute zero in the count modulo three, before and after
the flip. The complement of those positions makes the same contribution on both sides. -/
theorem OMA.solution : type_of% @OMA.S_mo_357250.main := by
  intro n _ hn A B reach
  classical
  have nat_distinct {a b : ℕ} (ha : a < n) (hb : b < n) (ne : a ≠ b) :
      (a : ZMod n) ≠ (b : ZMod n) := by
    intro e
    have values := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at values
    exact ne values
  have single {A B : ZMod n → Bool} (flip : OMA.S_mo_357250.Flip A B) :
      (∑ j, zeroIndicator (A j)) = ∑ j, zeroIndicator (B j) := by
    obtain ⟨i, e01, e12, hf⟩ := flip
    have h01 : i ≠ i + 1 := by
      intro h
      have h' : i + (0 : ZMod n) = i + 1 := by simpa using h
      exact nat_distinct (by omega : 0 < n) (by omega : 1 < n) (by decide)
        (by simpa using (add_left_cancel h' : (0 : ZMod n) = 1))
    have h02 : i ≠ i + 2 := by
      intro h
      have h' : i + (0 : ZMod n) = i + 2 := by simpa using h
      exact nat_distinct (by omega : 0 < n) (by omega : 2 < n) (by decide)
        (by simpa using (add_left_cancel h' : (0 : ZMod n) = 2))
    have h12 : i + 1 ≠ i + 2 := by
      intro h
      exact nat_distinct (by omega : 1 < n) (by omega : 2 < n) (by decide)
        (by simpa using (add_left_cancel h : (1 : ZMod n) = 2))
    let T : Finset (ZMod n) := {i, i + 1, i + 2}
    have cardT : T.card = 3 := by
      simp [T, card_insert_of_notMem, h01, h02, h12]
    have uniformA {j : ZMod n} (hj : j ∈ T) : A j = A i := by
      simp only [T, mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · rfl
      · exact e01.symm
      · exact (e01.trans e12).symm
    have uniformB {j : ZMod n} (hj : j ∈ T) : B j = !A i := by
      rw [hf, if_pos (by simpa only [T, mem_insert, mem_singleton] using hj), uniformA hj]
    have insideA : ∑ j ∈ T, zeroIndicator (A j) = 0 := by
      calc
        _ = ∑ _j ∈ T, zeroIndicator (A i) :=
          sum_congr rfl (fun j hj => by rw [uniformA hj])
        _ = 0 := by simp [cardT, nsmul_eq_mul, show (3 : ZMod 3) = 0 by decide]
    have insideB : ∑ j ∈ T, zeroIndicator (B j) = 0 := by
      calc
        _ = ∑ _j ∈ T, zeroIndicator (!A i) :=
          sum_congr rfl (fun j hj => by rw [uniformB hj])
        _ = 0 := by simp [cardT, nsmul_eq_mul, show (3 : ZMod 3) = 0 by decide]
    have outside : ∑ j ∈ univ \ T, zeroIndicator (A j) =
        ∑ j ∈ univ \ T, zeroIndicator (B j) := by
      apply sum_congr rfl
      intro j hj
      have out : ¬(j = i ∨ j = i + 1 ∨ j = i + 2) := by
        simpa only [T, mem_insert, mem_singleton] using (mem_sdiff.mp hj).2
      rw [hf, if_neg out]
    have splitA := sum_sdiff (subset_univ T) (f := fun j => zeroIndicator (A j))
    have splitB := sum_sdiff (subset_univ T) (f := fun j => zeroIndicator (B j))
    rw [insideA, add_zero] at splitA
    rw [insideB, add_zero] at splitB
    exact splitA.symm.trans (outside.trans splitB)
  rw [← ZMod.natCast_eq_natCast_iff, cast_zero_count, cast_zero_count]
  induction reach with
  | refl => rfl
  | tail _ flip ih => exact ih.trans (single flip)
