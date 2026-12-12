import OMAReductions.R_oeis_a001605_R1

theorem OMA.solution : OMA.R_oeis_a001605_R1.H2 := by
  intro p d hp hd hdp n
  constructor
  · intro hdn
    by_contra hn
    have h := Nat.dvd_gcd hdp hdn
    rw [← Nat.fib_gcd, (hp.coprime_iff_not_dvd.mpr hn).gcd_eq_one, Nat.fib_one] at h
    exact hd.ne' (Nat.eq_one_of_dvd_one h)
  · intro hn
    exact hdp.trans (Nat.fib_dvd p n hn)
