import OMAReductions.R_oeis_a037225_R2_H1_R2

/-! Extraction of the two least prime factors of a hypothetical Lehmer number.
The prime-square obstruction comes from the parent reduction by @hafidh561. -/

/-- Extract the two smallest prime factors and a coprime squarefree cofactor. -/
theorem OMA.solution : OMA.R_oeis_a037225_R2_H1_R2.H1 := by
  intro n hw hleh
  let m := 2*n+1
  obtain ⟨w,hw,dw,hwlt⟩ := hw
  have hsf : Squarefree m := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro r hr hr2
    have hs : r^2 ∣ m := by simpa [pow_two] using hr2
    have hφ := OMA.R_oeis_a037225_R2.prime_dvd_totient_of_sq_dvd hr hs
    exact hr.not_dvd_one (OMA.R_oeis_a037225_R2.dvd_one_of_dvd_succ
      ((dvd_mul_right r r).trans hr2) (hφ.trans hleh))
  let p := m.minFac
  have hm1 : 1 < m := by dsimp [m]; omega
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨t, ht⟩ := Nat.minFac_dvd m
  have hp_le : p ≤ w := Nat.minFac_le_of_dvd dw hw
  change m = p*t at ht
  change w < m at hwlt
  have ht1 : 1 < t := by
    by_contra! h
    have hj := Nat.mul_le_mul_left p h
    rw [Nat.mul_one,←ht] at hj
    omega
  let q := t.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  obtain ⟨a, ha⟩ := Nat.minFac_dvd t
  have hap : 0 < a := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.mul_zero] at ha
    omega
  have hst : Squarefree (p*t) := ht ▸ hsf
  have hpt := Nat.coprime_of_squarefree_mul hst
  have hqa : Squarefree (q*a) := ha ▸ hst.of_mul_right
  have hpq : p ≤ q := Nat.minFac_le_of_dvd hq.one_lt ((Nat.minFac_dvd t).trans (ht ▸ dvd_mul_left t p))
  have hnot : p ≠ q := by
    intro he
    exact (hp.coprime_iff_not_dvd.mp hpt) (he ▸ Nat.minFac_dvd t)
  have hpa : p.Coprime a := hpt.coprime_dvd_right (ha ▸ dvd_mul_left a q)
  have hqac := Nat.coprime_of_squarefree_mul hqa
  obtain ⟨k,hk⟩ := hleh
  have htm : m.totient = (p-1)*((q-1)*a.totient) := by
    calc
      m.totient = p.totient*t.totient := ht ▸ Nat.totient_mul hpt
      _ = (p-1)*(q.totient*a.totient) := by rw [Nat.totient_prime hp,show t.totient = _ from ha ▸ Nat.totient_mul hqac]
      _ = _ := by rw [Nat.totient_prime hq]
  change 2*n = m.totient*k at hk
  rw [htm] at hk
  have hpf : p-1+1 = p := Nat.sub_add_cancel hp.pos
  have hqf : q-1+1 = q := Nat.sub_add_cancel hq.pos
  refine ⟨a,k,p-1,q-1,hap,hqa.of_mul_right,by have := hp.one_lt; omega,by omega,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [hpf, hqf]
  all_goals first | exact hp | exact hq | exact hpa | exact hqac | skip
  all_goals
    change 2*n+1 = p*t at ht
    rw [ha] at ht
    nlinarith only [ht,hk]
