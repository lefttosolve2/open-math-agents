import OMAStatements.S_mo_289277

open OMA.S_mo_289277 Function

theorem OMA.solution : type_of% @OMA.S_mo_289277.main := by
  intro N
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes (N + 1)
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨ZMod p, inferInstance, fun _ y => y + 1, ?_, ?_⟩
  · intro x y z
    rfl
  · intro Y inst hY n t e he h
    have hs : e (0 : ZMod p) ≠ e 1 := fun hh => zero_ne_one (he hh)
    obtain ⟨i, hi⟩ : ∃ i, e 0 i ≠ e 1 i := by
      by_contra! hn
      exact hs (funext hn)
    let g : Y → Y := t (e 0)
    let a : Y := e 0 i
    have hstep (z : ZMod p) : e (z + 1) i = g (e z i) :=
      congrFun (h 0 z) i
    have horbit (k : ℕ) : g^[k] a = e (k : ZMod p) i := by
      induction k with
      | zero => simp [a]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, Nat.cast_succ, hstep]
    have hperiod : IsPeriodicPt g p a := by
      show g^[p] a = a
      rw [horbit, ZMod.natCast_self]
    have hmin : minimalPeriod g a = p := by
      rcases (Nat.dvd_prime hp).mp hperiod.minimalPeriod_dvd with h1 | hp'
      · have hfix := isPeriodicPt_minimalPeriod g a
        rw [h1] at hfix
        have hf : g^[1] a = a := hfix
        rw [horbit, Nat.cast_one] at hf
        exact (hi hf.symm).elim
      · exact hp'
    have hinj : Injective (fun k : Fin p => g^[k.val] a) := by
      intro j k hjk
      apply Fin.ext
      have hj : j.val < minimalPeriod g a := by rw [hmin]; exact j.isLt
      have hk : k.val < minimalPeriod g a := by rw [hmin]; exact k.isLt
      exact (iterate_eq_iterate_iff_of_lt_minimalPeriod hj hk).mp hjk
    have hc := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin] at hc
    omega