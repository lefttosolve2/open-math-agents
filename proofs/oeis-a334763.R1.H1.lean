import OMAReductions.R_oeis_a334763_R1

open OMA.S_oeis_a334763

namespace OMA.UlamFiniteRange

private def values : List ℕ :=
  [1, 2, 3, 4, 6, 8, 11, 13, 16, 18, 26, 28, 36, 38, 47, 48, 53, 57, 62, 69, 72, 77, 82, 87]

private def checkedPrefix (k : ℕ) : List ℕ := (values.take (k + 2)).reverse

private def candidate (l : List ℕ) (m : ℕ) : Prop :=
  l.getD 0 0 < m ∧
    ((l.toFinset ×ˢ l.toFinset).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = m).card = 1

private theorem next_of_certificate {l : List ℕ} {m : ℕ}
    (hm : candidate l m) (hsmall : ∀ j : Fin m, ¬ candidate l j.val) :
    next l = m := by
  change sInf {j | candidate l j} = m
  apply le_antisymm (Nat.sInf_le hm)
  apply le_of_not_gt
  intro h
  exact hsmall ⟨_, h⟩ (Nat.sInf_mem (s := {j | candidate l j}) ⟨m, hm⟩)

-- Verify both existence and minimality for each new entry in the table.
set_option maxHeartbeats 6000000 in
private theorem checkedCandidates : ∀ k : Fin 22,
    let m := values.getD (k.val + 2) 0
    candidate (checkedPrefix k.val) m ∧ ∀ j : Fin m, ¬ candidate (checkedPrefix k.val) j.val := by
  unfold candidate
  decide

private theorem checkedPrefixes : ∀ k : Fin 22,
    checkedPrefix (k.val + 1) = values.getD (k.val + 2) 0 :: checkedPrefix k.val := by
  decide

private theorem terms_eq_prefix {k : ℕ} (hk : k ≤ 22) : terms k = checkedPrefix k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let i : Fin 22 := ⟨k, by omega⟩
    have h := checkedCandidates i
    rw [terms, ih (by omega), next_of_certificate h.1 h.2]
    exact (checkedPrefixes i).symm

private theorem ulam_eq_value {n : ℕ} (hn : n ≤ 22) :
    ulam n = values.getD (n - 1) 0 := by
  simp only [ulam, terms_eq_prefix hn, checkedPrefix, List.reverse_reverse, List.getD_eq_getElem?_getD]
  rw [List.getElem?_take_of_lt (by omega)]

private theorem checkedTriangles : ∀ n : Fin 21, 1 ≤ n.val →
    (values.getD (n.val + 2 - 1) 0 ^ 2 <
      values.getD (n.val - 1) 0 ^ 2 + values.getD (n.val + 1 - 1) 0 ^ 2 ↔
      n.val ∉ ({1, 2, 3, 4, 5, 9} : Finset ℕ)) := by
  decide

end OMA.UlamFiniteRange

open OMA.UlamFiniteRange

theorem OMA.solution : OMA.R_oeis_a334763_R1.H1 := by
  intro n hn hbound
  rw [ulam_eq_value (n := n + 2) (by omega), ulam_eq_value (n := n) (by omega),
    ulam_eq_value (n := n + 1) (by omega)]
  exact checkedTriangles ⟨n, by omega⟩ hn
