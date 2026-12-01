import OMAStatements.S_mo_391547

open OMA.S_mo_391547

lemma OMA.P_mo_391547.big (L : List (List ℕ))
    (hb' : L.filter (fun p => 3 < (peaks p).length ∨ 3 < (peaks (runsort p)).length) = [])
    (k : ℕ) (hk : 3 < k) :
    (L.filter (fun p => (peaks p).length = k)).length =
      (L.filter (fun p => (peaks (runsort p)).length = k)).length := by
  have hb : ∀ p ∈ L, (peaks p).length ≤ 3 ∧ (peaks (runsort p)).length ≤ 3 := by
    intro p hp
    have := List.filter_eq_nil_iff.mp hb' p hp
    simp only [decide_eq_true_eq, not_or, not_lt] at this
    exact this
  rw [List.filter_eq_nil_iff.mpr, List.filter_eq_nil_iff.mpr]
  · intro p hp; have := (hb p hp).2; simp only [decide_eq_true_eq]; omega
  · intro p hp; have := (hb p hp).1; simp only [decide_eq_true_eq]; omega

set_option maxHeartbeats 10000000 in
theorem OMA.solution : type_of% @OMA.S_mo_391547.main := by
  intro n hn k
  rcases le_or_gt k 3 with hk | hk
  · interval_cases n <;> interval_cases k <;> decide +kernel
  · interval_cases n <;> exact OMA.P_mo_391547.big _ (by decide +kernel) k hk
