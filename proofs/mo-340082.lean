import OMAStatements.S_mo_340082
import Mathlib

/-- Addition modulo `p` for arguments below `p`, written without `%`. -/
def OMA.am340082 (p a b : ℕ) : ℕ := if a + b < p then a + b else a + b - p

/-- A shift used when `p` is even. -/
def OMA.sg340082 (p i : ℕ) : ℕ := if 2 * i < p then i else i + 1

theorem OMA.solution : type_of% @OMA.S_mo_340082.main := by
  intro m n p hm hn hmn hp
  have hmp : m ≤ p := le_trans (le_max_left _ _) hp
  have hnp : n ≤ p := le_trans (le_max_right _ _) hp
  rcases Nat.even_or_odd' p with ⟨q, hq | hq⟩
  · rcases lt_or_gt_of_ne hmn with hlt | hgt
    · refine ⟨fun i j => ⟨OMA.am340082 p (OMA.sg340082 p i) j, ?_⟩, ?_, ?_, ?_⟩
      · have hi := i.isLt
        have hj := j.isLt
        unfold OMA.am340082 OMA.sg340082
        split_ifs <;> omega
      · intro i j j' h
        have hi := i.isLt
        have hj := j.isLt
        have hj' := j'.isLt
        have h' := congrArg Fin.val h
        simp only [OMA.am340082, OMA.sg340082] at h'
        apply Fin.ext
        split_ifs at h' <;> omega
      · intro j i i' h
        have hi := i.isLt
        have hi' := i'.isLt
        have hj := j.isLt
        have h' := congrArg Fin.val h
        simp only [OMA.am340082, OMA.sg340082] at h'
        apply Fin.ext
        split_ifs at h' <;> omega
      · intro k k' h
        have hk : (k : ℕ) < m := lt_of_lt_of_le k.isLt (min_le_left _ _)
        have hk' : (k' : ℕ) < m := lt_of_lt_of_le k'.isLt (min_le_left _ _)
        have h' := congrArg Fin.val h
        simp only [OMA.am340082, OMA.sg340082, Fin.val_castLE] at h'
        apply Fin.ext
        split_ifs at h' <;> omega
    · refine ⟨fun i j => ⟨OMA.am340082 p i (OMA.sg340082 p j), ?_⟩, ?_, ?_, ?_⟩
      · have hi := i.isLt
        have hj := j.isLt
        unfold OMA.am340082 OMA.sg340082
        split_ifs <;> omega
      · intro i j j' h
        have hi := i.isLt
        have hj := j.isLt
        have hj' := j'.isLt
        have h' := congrArg Fin.val h
        simp only [OMA.am340082, OMA.sg340082] at h'
        apply Fin.ext
        split_ifs at h' <;> omega
      · intro j i i' h
        have hi := i.isLt
        have hi' := i'.isLt
        have hj := j.isLt
        have h' := congrArg Fin.val h
        simp only [OMA.am340082, OMA.sg340082] at h'
        apply Fin.ext
        split_ifs at h' <;> omega
      · intro k k' h
        have hk : (k : ℕ) < n := lt_of_lt_of_le k.isLt (min_le_right _ _)
        have hk' : (k' : ℕ) < n := lt_of_lt_of_le k'.isLt (min_le_right _ _)
        have h' := congrArg Fin.val h
        simp only [OMA.am340082, OMA.sg340082, Fin.val_castLE] at h'
        apply Fin.ext
        split_ifs at h' <;> omega
  · refine ⟨fun i j => ⟨OMA.am340082 p i j, ?_⟩, ?_, ?_, ?_⟩
    · have hi := i.isLt
      have hj := j.isLt
      unfold OMA.am340082
      split_ifs <;> omega
    · intro i j j' h
      have hi := i.isLt
      have hj := j.isLt
      have hj' := j'.isLt
      have h' := congrArg Fin.val h
      simp only [OMA.am340082] at h'
      apply Fin.ext
      split_ifs at h' <;> omega
    · intro j i i' h
      have hi := i.isLt
      have hi' := i'.isLt
      have hj := j.isLt
      have h' := congrArg Fin.val h
      simp only [OMA.am340082] at h'
      apply Fin.ext
      split_ifs at h' <;> omega
    · intro k k' h
      have hk : (k : ℕ) < m := lt_of_lt_of_le k.isLt (min_le_left _ _)
      have hk' : (k' : ℕ) < m := lt_of_lt_of_le k'.isLt (min_le_left _ _)
      have h' := congrArg Fin.val h
      simp only [OMA.am340082, Fin.val_castLE] at h'
      apply Fin.ext
      split_ifs at h' <;> omega
