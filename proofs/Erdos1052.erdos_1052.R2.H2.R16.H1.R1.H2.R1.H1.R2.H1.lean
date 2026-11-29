import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H1_R2.H1 := by
  classical
  intro c hc _ _ a _
  dsimp only
  intro S _ hsub hp hbal
  let A := S.filter (fun p => (¬ ∃ q ∈ S, q < p ∧ q ∣ p+1) ∧
    ¬ (∃ k : ℕ, p+1 = 2^k))
  have parts (p : ℕ) : ∃ k m : ℕ, Odd m ∧ p+1 = 2^k*m :=
    Nat.exists_eq_two_pow_mul_odd (by omega)
  choose k m hm he using parts
  have hd (p : ℕ) : m p ∣ 1+p := by
    rw [Nat.add_comm, he]
    exact dvd_mul_left _ _
  let D := ∏ p ∈ A, m p
  have hD : D ∣ ∏ p ∈ S, (1+p) :=
    (Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => hd p)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have hr : D ∣ (2*(2^a*c)) * ∏ q ∈ S, q := by
    rw [← hbal]
    exact hD.trans (dvd_mul_left _ _)
  have hcop : D.Coprime (∏ q ∈ S, q) := by
    apply Nat.Coprime.prod_left
    intro p h
    obtain ⟨hps, hroot, _⟩ := Finset.mem_filter.mp h
    have hp3 := (Finset.mem_Icc.mp (hsub hps)).1
    have hop := (hp p hps).1.odd_of_ne_two (by omega)
    apply Nat.Coprime.prod_right
    intro q hq
    apply Nat.Coprime.symm
    apply (hp q hq).1.coprime_iff_not_dvd.mpr
    intro hqm
    have hqdiv : q ∣ p+1 := by simpa [Nat.add_comm] using hqm.trans (hd p)
    apply hroot ⟨q, hq, ?_, hqdiv⟩
    have hmp := he p
    have hmod := hm p
    obtain ⟨v, hv⟩ := hmod
    obtain ⟨w, hw⟩ := hop
    have hk : 2 ≤ 2^(k p) := by
      cases hx : k p with
      | zero => rw [hx, pow_zero, one_mul] at hmp; omega
      | succ n =>
        rw [pow_succ]
        have : 0 < (2:ℕ)^n := by positivity
        omega
    have hl := Nat.le_of_dvd (show 0 < m p by omega) hqm
    have hp2 := (hp q hq).1.two_le
    nlinarith
  have htwo : D.Coprime 2 := Nat.Coprime.prod_left fun p _ => (hm p).coprime_two_right
  have hdc := (htwo.pow_right a).dvd_of_dvd_mul_left
    (htwo.dvd_of_dvd_mul_left (hcop.dvd_of_dvd_mul_right hr))
  have hle : (∏ _p ∈ A, 2) ≤ D := by
    apply Finset.prod_le_prod'
    intro p h
    obtain ⟨_, _, hn⟩ := Finset.mem_filter.mp h
    have hne : m p ≠ 1 := fun h1 => hn ⟨k p, by simpa [h1] using he p⟩
    obtain ⟨v, hv⟩ := hm p
    omega
  obtain ⟨t, ht⟩ := hc
  simpa [A] using hle.trans (Nat.le_of_dvd (by omega : 0 < c) hdc)
