import OMAReductions.R_oeis_a116943_R1

namespace A116943Finite

/-- A nonzero residue at a specified base-five digit position occurs in the digit list. -/
private theorem digit_mem {m i d : ℕ} (hd : d ≠ 0) (h : m / 5 ^ i % 5 = d) :
    d ∈ Nat.digits 5 m := by
  have hg := (Nat.getD_digits m i (b := 5) (by decide)).trans h
  rw [List.getD_eq_getElem?_getD] at hg
  cases hi : (Nat.digits 5 m)[i]? with
  | none =>
    rw [hi] at hg
    exact (hd hg.symm).elim
  | some v =>
    rw [hi] at hg
    have hv : v = d := hg
    exact hv ▸ List.mem_of_getElem? hi

/-- Dropping the units digit lets the second search count only non-final threes. -/
private theorem positions : ∀ j : Fin 40,
    (∃ i : Fin 8, (2 : ℕ) ^ (j.val + 9) / 5 ^ i.val % 5 = 4) ∨
    (∃ i : Fin 7, (2 : ℕ) ^ (j.val + 9) / 5 / 5 ^ i.val % 5 = 3) := by
  decide +kernel

end A116943Finite

theorem OMA.solution : OMA.R_oeis_a116943_R1.H1 := by
  intro n hn48 hn9
  let j : Fin 40 := ⟨n - 9, by omega⟩
  have hj : j.val + 9 = n := by dsimp [j]; omega
  have h := A116943Finite.positions j
  rw [hj] at h
  unfold OMA.S_oeis_a116943.a
  rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
  · have hm := A116943Finite.digit_mem (by decide : (4 : ℕ) ≠ 0) hi
    have hc := List.count_pos_iff.mpr hm
    omega
  · have ht : (Nat.digits 5 (2 ^ n)).tail = Nat.digits 5 (2 ^ n / 5) :=
      congrArg List.tail (Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 5)
        (pow_pos (by decide : 0 < (2 : ℕ)) n))
    rw [ht]
    have hm := A116943Finite.digit_mem (by decide : (3 : ℕ) ≠ 0) hi
    have hc := List.count_pos_iff.mpr hm
    omega
