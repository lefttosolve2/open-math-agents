import OMAStatements.S_mo_120027

open OMA.S_mo_120027 Finset

private lemma upper {n m d : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    (hf : FeasibleOutdegree n m d) : d ≤ n / 2 := by
  classical
  obtain ⟨adj, _, hclosed, hdeg⟩ := hf
  by_contra! h
  let ins (v : Fin n) := univ.filter fun u => adj u v
  have hsum : (∑ _ : Fin n, d) ≤ ∑ v, (ins v).card := by
    have : (∑ v, outdegree adj v) = ∑ v, (ins v).card := by
      simp only [outdegree, ins, card_filter]; rw [sum_comm]
    exact this ▸ sum_le_sum fun v _ => hdeg v
  obtain ⟨v, -, hv⟩ := exists_le_of_sum_le ⟨⟨0, hn⟩, mem_univ _⟩ hsum
  have two (u : Fin n) : Walk adj u v 2 := by
    obtain ⟨w, hw⟩ := inter_nonempty_of_card_lt_card_add_card
      (subset_univ (univ.filter (adj u))) (subset_univ (ins v))
      (by have := hdeg u; simp [outdegree] at *; omega)
    simp only [ins, mem_inter, mem_filter, mem_univ, true_and] at hw
    exact .step hw.1 (.step hw.2 (.nil v))
  have paths (k : ℕ) (u : Fin n) : Walk adj u v (2 + k) := by
    induction k generalizing u with
    | zero => exact two u
    | succ k ih => cases two u with | step he _ => exact .step he (ih _)
  exact hclosed v (by simpa [Nat.add_sub_of_le hm] using paths (m - 2) v)

theorem OMA.solution : type_of% @OMA.S_mo_120027.main := by
  classical
  refine ⟨fun n m d hn hm hf => ?_, fun n m hn hm hodd => ⟨?_, fun _ hd => upper hn (by omega) hd⟩⟩
  · by_cases hm1 : m = 1
    · subst hm1
      obtain ⟨a, hloop, _, hd⟩ := hf
      have := (hd ⟨0, hn⟩).trans_lt ((card_lt_iff_ne_univ (univ.filter (a ⟨0, hn⟩))).2 fun h =>
        hloop ⟨0, hn⟩ (mem_filter.mp (h.symm ▸ mem_univ _)).2)
      simp [outdegree] at this; omega
    · have : 2 * d ≤ n := by have := upper hn (by omega) hf; omega
      have : 2 * m - 1 + 1 = 2 * m := by omega
      nlinarith
  · obtain ⟨s, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := n / 2) (by simp; omega)
    let adj (u v : Fin n) := ¬ (u ∈ s ↔ v ∈ s)
    refine ⟨adj, by simp [adj], fun v p => ?_, fun v => ?_⟩
    · have parity {u v : Fin n} {k : ℕ} (p : Walk adj u v k) : Even k ↔ (u ∈ s ↔ v ∈ s) := by
        induction p with
        | nil => simp
        | step huv _ ih => simp [Nat.even_add_one, ih, adj] at huv ⊢; tauto
      exact Nat.not_even_iff_odd.mpr hodd ((parity p).2 Iff.rfl)
    · have : outdegree adj v = (if v ∈ s then sᶜ else s).card := by
        unfold outdegree; congr 1; ext u; by_cases hv : v ∈ s <;> simp [adj, hv]
      rw [this]; split <;> simp [card_compl, hs] <;> omega
