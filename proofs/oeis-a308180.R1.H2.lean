import OMAReductions.R_oeis_a308180_R1

open OMA.S_oeis_a308180

private theorem bottom_row {T : ℕ → ℕ → ℕ} (hT : IsQueenTriangle T) (k : ℕ) :
    T k 0 = k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let available := {v : ℕ | ∀ x y : ℕ, y ≤ x → Precedes x y k 0 →
      SameLine x y k 0 → T x y ≠ v}
    have corner : T k 0 = sInf available := hT k 0 (Nat.zero_le k)
    have allowed : k ∈ available := by
      intro x y _ before line
      unfold Precedes at before
      unfold SameLine at line
      have hy : y = 0 := by omega
      have hx : x < k := by omega
      simpa [hy, ih x hx] using hx.ne
    rw [corner]
    apply le_antisymm (Nat.sInf_le allowed)
    by_contra! lt
    have absent := Nat.sInf_mem (Set.nonempty_of_mem allowed)
    exact absent (sInf available) 0 (Nat.zero_le _) (Or.inl (by simpa using lt))
      (Or.inr (Or.inl rfl)) (ih _ lt)

theorem OMA.solution : OMA.R_oeis_a308180_R1.H2 := by
  intro T hT n fixed
  by_contra hn
  let available := {v : ℕ | ∀ x y : ℕ, y ≤ x → Precedes x y n n →
    SameLine x y n n → T x y ≠ v}
  have value : sInf available = n := (hT n n le_rfl).symm.trans fixed
  have nonempty := Nat.nonempty_of_pos_sInf (s := available) (by omega)
  have absent := Nat.sInf_mem nonempty
  exact absent n 0 (Nat.zero_le n) (Or.inl (by omega)) (Or.inl rfl)
    ((bottom_row hT n).trans value.symm)
