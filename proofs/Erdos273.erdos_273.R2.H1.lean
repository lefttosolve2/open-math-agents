import OMAReductions.R_Erdos273_erdos_273_R2

private def coverPrimes : List ℕ := [5, 7, 11, 13, 17, 19, 31, 37, 41, 61, 73, 181, 241]

private def periodOf (p : ℕ) : ℕ := (p - 1) / 2

private def residue : ℕ → ℕ
  | 7 => 2
  | 11 => 4
  | 13 => 3
  | 17 => 5
  | 19 => 4
  | 31 => 13
  | 37 => 1
  | 41 => 1
  | 61 => 1
  | 73 => 7
  | 181 => 7
  | 241 => 25
  | _ => 0

set_option maxRecDepth 8192 in
private theorem admissible : ∀ p ∈ coverPrimes, p.Prime ∧ 5 ≤ p ∧ periodOf p ∣ 360 := by
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem coverPeriod : ∀ m < 360, ∃ p ∈ coverPrimes, m % periodOf p = residue p % periodOf p := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos273_erdos_273_R2.H1 := by
  refine ⟨coverPrimes.toFinset, residue, ⟨5, by decide⟩,
    fun p hp => (admissible p (List.mem_toFinset.1 hp)).imp_right And.left, fun m _ => ?_⟩
  obtain ⟨p, hp, he⟩ := coverPeriod (m % 360) (Nat.mod_lt _ (by decide))
  exact ⟨p, List.mem_toFinset.2 hp, by rwa [Nat.mod_mod_of_dvd _ (admissible p hp).2.2] at he⟩
