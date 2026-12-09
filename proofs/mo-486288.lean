import OMAStatements.S_mo_486288

theorem OMA.solution : type_of% @OMA.S_mo_486288.main := by
  intro p k hp
  let S := {n : ℕ | p < n ∧ ¬ n ∣ p.factorial ^ n + n.factorial ^ p}
  let T := {n : ℕ | p < n ∧ n.Prime}
  have self (q : ℕ) (hq : 0 < q) : q ∣ q.factorial ^ p :=
    dvd_pow (Nat.dvd_factorial hq le_rfl) hp.ne_zero
  have sub : T ⊆ S := fun q ⟨hpq, hq⟩ => ⟨hpq, fun h =>
    hpq.not_ge
      (hq.dvd_factorial.1 (hq.dvd_of_dvd_pow ((Nat.dvd_add_left (self q hq.pos)).1 h)))⟩
  have low {j} (hj : j ∈ S) : ∃ r ∈ T, r ≤ j := by
    by_contra! h
    have hj0 := (Nat.zero_le p).trans_lt hj.1
    refine hj.2 (dvd_add ?_ (self j hj0))
    rw [← Nat.factorization_le_iff_dvd hj0.ne' (pow_ne_zero _ p.factorial_ne_zero), Nat.factorization_pow]
    intro r
    change j.factorization r ≤ j * _
    by_cases hz : j.factorization r = 0
    · simp [hz]
    simp only [Nat.factorization_eq_zero_iff, not_or, not_not] at hz
    have hrp : r ≤ p := le_of_not_gt fun hp' => (h r ⟨hp', hz.1⟩).not_ge (Nat.le_of_dvd hj0 hz.2.1)
    nlinarith [Nat.factorization_lt r hj0.ne', hz.1.factorization_pos_of_dvd p.factorial_ne_zero (hz.1.dvd_factorial.2 hrp)]
  refine ⟨fun ⟨hk, hkmin⟩ => ?_, fun ⟨hk, hkmin⟩ => ⟨sub hk, ?_⟩⟩
  · obtain ⟨r, hr, hrk⟩ := low hk
    exact ⟨le_antisymm hrk (hkmin (sub hr)) ▸ hr, fun _ hq => hkmin (sub hq)⟩
  · intro j hj
    obtain ⟨r, hr, hrj⟩ := low hj
    exact (hkmin hr).trans hrj
