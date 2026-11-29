import OMAReductions.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1

/-!
# Proof of `OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1.H1`

Proves that `{v | 0 < v ∧ n! ∣ ∏ i ∈ Finset.range r, (v + i)}` is nonempty for
every `r ≥ 1` (witnessed by `v = n!`), deduces `t k (n!) ≤ m` and
`m + 2 ≤ t (k - 1) (n!)`, and concludes `t k (n!) < t (k - 1) (n!) - 1`.
-/

open scoped Nat

theorem OMA.solution : OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1.H1 := by
  intro hH2
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, hgap⟩ := hH2 (N + 1)
  refine ⟨n, fun k hk2 hkn => ?_, by omega⟩
  obtain ⟨m, hmpos, hmdvd, hno⟩ := hgap k hk2 hkn
  have htk_le : Erdos394.t k (n !) ≤ m := Nat.sInf_le ⟨hmpos, hmdvd⟩
  have hne_prev : {v : ℕ | 0 < v ∧ n ! ∣ ∏ i ∈ Finset.range (k - 1), (v + i)}.Nonempty := by
    refine ⟨n !, Nat.factorial_pos n, ?_⟩
    have h0mem : 0 ∈ Finset.range (k - 1) := Finset.mem_range.mpr (by omega)
    have hdvd := Finset.dvd_prod_of_mem (fun i => n ! + i) h0mem
    simpa using hdvd
  have htprev_ge : m + 2 ≤ Erdos394.t (k - 1) (n !) := by
    refine le_csInf hne_prev fun u hu => ?_
    by_contra hlt
    exact hno u hu.1 (by omega) hu.2
  omega
