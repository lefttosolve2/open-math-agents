import OMAStatements.S_arxiv_2011_03268

namespace OMA.X_arxiv_2011_03268

private abbrev geom (a m : ℕ) : ℕ := ∑ i ∈ Finset.range m, a ^ i

private lemma geom_blocks (a m n : ℕ) : geom a (m * n) = geom a m * geom (a ^ m) n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
      unfold geom at *
      rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih, mul_add]
      congr 1
      simp only [pow_add, pow_mul, ← Finset.mul_sum]
      ac_rfl

private lemma prime_dvd_geom {p a : ℕ} (h : a ≡ 1 [MOD p]) : p ∣ geom a p := by
  apply Nat.modEq_zero_iff_dvd.mp
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have ha : (a : ZMod p) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff a 1 p).2 h
  simp [geom, ha]

private lemma prime_pow_dvd_geom {p a : ℕ} (h : a ≡ 1 [MOD p]) (k : ℕ) :
    p ^ k ∣ geom a (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, geom_blocks]
      exact Nat.mul_dvd_mul ih (prime_dvd_geom (by simpa using h.pow (p ^ k)))

end OMA.X_arxiv_2011_03268

open OMA.X_arxiv_2011_03268 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_03268.main := by
  intro N p q hp hcop hq _ hqp d _ _ hd _ _ k _
  let M := N * d ^ (k + 1)
  let f := Nat.totient M
  change N ∣ geom p f
  have hprd : d ∣ N := hd ▸ Nat.gcd_dvd_left _ _
  have hcopd := hcop.coprime_dvd_right hprd
  have hcopM : Nat.Coprime p M := hcop.mul_right (hcopd.pow_right _)
  have hEuler : M ∣ p ^ f - 1 := (Nat.ModEq.pow_totient hcopM).symm.dvd'
  have hEuler' : M ∣ geom p f * (p - 1) := by
    rwa [geom_sum_mul_of_one_le hp.pos]
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro l v hl hdiv
  cases v with
  | zero => simp
  | succ v =>
      have hlN : l ∣ N := (dvd_pow_self _ (Nat.succ_ne_zero _)).trans hdiv
      by_cases hlp : l ∣ p - 1
      · have hpEq : 1 ≡ p [MOD l] := Nat.modEq_of_dvd' hp.pos hlp
        have hqEq : 1 ≡ q [MOD l] := hpEq.trans (hqp.of_dvd hlN).symm
        have hld : l ∣ d := hd ▸ Nat.dvd_gcd hlN hqEq.dvd'
        have hdivM : l ^ (v + 1 + 1) ∣ M := by
          rw [pow_succ]
          exact Nat.mul_dvd_mul hdiv (hld.trans (dvd_pow_self _ (Nat.succ_ne_zero _)))
        have htot := Nat.totient_dvd_of_dvd hdivM
        rw [Nat.totient_prime_pow_succ hl] at htot
        have hlen : l ^ (v + 1) ∣ f := (dvd_mul_right _ _).trans htot
        obtain ⟨u, hu⟩ := hlen
        rw [hu, geom_blocks]
        exact dvd_mul_of_dvd_left (prime_pow_dvd_geom hpEq.symm _) _
      · have hlcop := (hl.coprime_iff_not_dvd).2 hlp
        have hmul : l ^ (v + 1) ∣ geom p f * (p - 1) :=
          (hdiv.trans (dvd_mul_right _ _)).trans hEuler'
        exact (hlcop.pow_left _).dvd_mul_right.mp hmul
