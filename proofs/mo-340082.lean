import OMAStatements.S_mo_340082

open OMA.S_mo_340082

private theorem shortRows (m n p : ℕ) (hm : m < n) (hp : n ≤ p) :
    ∃ fill : Fin m → Fin n → Fin p, RainbowLatin m n p fill := by
  have hn : 0 < n := by omega
  let shift (i : ℕ) := if 2 * i < n then i else i + (1 - n % 2)
  have hshiftBound (i : Fin m) : shift i.val < n := by
    have hi := i.isLt
    simp only [shift]
    split <;> omega
  have hshiftInj (i j : Fin m) (h : shift i.val = shift j.val) : i = j := by
    apply Fin.ext
    simp only [shift] at h
    split at h <;> split at h <;> omega
  let fill (i : Fin m) (j : Fin n) : Fin p :=
    ⟨(shift i.val + j.val) % n, (Nat.mod_lt _ hn).trans_le hp⟩
  refine ⟨fill, ?_, ?_, ?_⟩
  · intro i j k hjk
    have h : shift i.val + j.val ≡ shift i.val + k.val [MOD n] :=
      congrArg Fin.val hjk
    have h' := Nat.ModEq.add_left_cancel' (shift i.val) h
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt k.isLt] using h')
  · intro j i k hik
    have h : shift i.val + j.val ≡ shift k.val + j.val [MOD n] :=
      congrArg Fin.val hik
    have h' := Nat.ModEq.add_right_cancel' j.val h
    apply hshiftInj i k
    change shift i.val % n = shift k.val % n at h'
    rwa [Nat.mod_eq_of_lt (hshiftBound i), Nat.mod_eq_of_lt (hshiftBound k)] at h' 
  · intro i j hij
    apply Fin.ext
    have hi := i.isLt.trans_le (Nat.min_le_left m n)
    have hj := j.isLt.trans_le (Nat.min_le_left m n)
    have h : (shift i.val + i.val) % n = (shift j.val + j.val) % n :=
      congrArg Fin.val hij
    have hdiag (k : ℕ) (hk : k < m) :
        (shift k + k) % n = if 2 * k < n then 2 * k else 2 * k + (1 - n % 2) - n := by
      by_cases hlt : 2 * k < n
      · simp only [shift, if_pos hlt]
        rw [show k + k = 2 * k by omega, Nat.mod_eq_of_lt hlt]
      · simp only [shift, if_neg hlt]
        have he : k + (1 - n % 2) + k = (2 * k + (1 - n % 2) - n) + n := by omega
        have hlt' : 2 * k + (1 - n % 2) - n < n := by omega
        rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hlt']
    rw [hdiag i.val hi, hdiag j.val hj] at h
    split at h <;> split at h <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_340082.main := by
  intro m n p _ _ hne hp
  rcases lt_or_gt_of_ne hne with h | h
  · exact shortRows m n p h ((le_max_right _ _).trans hp)
  · obtain ⟨f, hrow, hcol, hdiag⟩ := shortRows n m p h ((le_max_left _ _).trans hp)
    refine ⟨fun i j => f j i, hcol, hrow, ?_⟩
    intro i j hij
    let e : Fin (min m n) ≃ Fin (min n m) := finCongr (min_comm m n)
    exact e.injective (hdiag (show
      f (Fin.castLE (min_le_left _ _) (e i)) (Fin.castLE (min_le_right _ _) (e i)) =
      f (Fin.castLE (min_le_left _ _) (e j)) (Fin.castLE (min_le_right _ _) (e j)) from hij))
