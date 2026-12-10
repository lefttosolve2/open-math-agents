import OMAReductions.R_mo_368734_R2

open Function OMA.R_mo_368734_R2

private def orbit (n : ℕ) : ℕ := (fun x : ℕ => x ^ 5 + 3)^[n] 0

private theorem orbit_pos (n : ℕ) (hn : 0 < n) : 0 < orbit n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change 0 < (fun x : ℕ => x ^ 5 + 3)^[j.succ] 0
  rw [Function.iterate_succ_apply']
  exact Nat.add_pos_right _ (by decide)

private theorem cast_orbit (M n : ℕ) :
    (orbit n : ZMod M) = (fun x : ZMod M => x ^ 5 + 3)^[n] 0 := by
  have sem : Function.Semiconj (Nat.cast : ℕ → ZMod M)
      (fun x : ℕ => x ^ 5 + 3) (fun x : ZMod M => x ^ 5 + 3) := by
    intro x
    push_cast
    rfl
  simpa [orbit] using sem.iterate_right n 0

theorem OMA.solution : OMA.R_mo_368734_R2.H1 := by
  intro p hp
  let f : ZMod p → ZMod p := fun x => x ^ 5 + 3
  let m := minimalPeriod f 0
  by_cases hm : 0 < m
  · let e := (orbit m).factorization p
    let M := p ^ (e + 1)
    have mpos := orbit_pos m hm
    have ret : p ∣ orbit m := (orbit_return p m).2 (isPeriodicPt_minimalPeriod f 0)
    have he : 0 < e := hp.factorization_pos_of_dvd mpos.ne' ret
    have nondiv : ¬ M ∣ orbit m := by
      intro h
      have hle : e + 1 ≤ e := (hp.pow_dvd_iff_le_factorization mpos.ne').1 h
      omega
    -- At modulus p^(e+1), the first positive return modulo p is nonzero,
    -- but taking its fifth power gives zero.
    have vanish : M ∣ (orbit m)^5 := by
      apply (pow_dvd_pow p (show e + 1 ≤ e * 5 by omega)).trans
      rw [pow_mul]
      exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd (orbit m) p) 5
    let g : ZMod M → ZMod M := fun x => x ^ 5 + 3
    let z := g^[m] 0
    have castz : (orbit m : ZMod M) = z := cast_orbit M m
    have zne : z ≠ 0 := by
      exact fun h => nondiv ((ZMod.natCast_eq_zero_iff _ _).1 (castz.trans h))
    have zpow : z^5 = 0 := by
      rw [← castz, ← Nat.cast_pow]
      exact (ZMod.natCast_eq_zero_iff _ _).2 vanish
    have start : g z = g 0 := by simp [g, zpow]
    have fixed : IsFixedPt (g^[m]) z := by
      change g^[m] z = g^[m] 0
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      rw [hj, iterate_succ_apply, iterate_succ_apply, start]
    refine ⟨e, ?_⟩
    intro n hn
    by_contra! bigger
    have hd : M ∣ orbit n := (hp.pow_dvd_iff_le_factorization (orbit_pos n hn).ne').2 bigger
    have hpn : p ∣ orbit n := (dvd_pow_self p (Nat.succ_ne_zero e)).trans hd
    have mn : m ∣ n := ((orbit_return p n).1 hpn).minimalPeriod_dvd
    obtain ⟨k, rfl⟩ := mn
    cases k with
    | zero => simp at hn
    | succ k =>
      have hzero : g^[m * (k + 1)] 0 = 0 := (orbit_return M _).1 hd
      rw [Nat.mul_succ, iterate_add_apply, iterate_mul] at hzero
      exact zne ((fixed.iterate k).symm.trans hzero)
  · refine ⟨0, ?_⟩
    intro n hn
    have hnot : ¬ p ∣ orbit n := fun hd => hm (((orbit_return p n).1 hd).minimalPeriod_pos hn)
    exact (Nat.factorization_eq_zero_of_not_dvd hnot).le
