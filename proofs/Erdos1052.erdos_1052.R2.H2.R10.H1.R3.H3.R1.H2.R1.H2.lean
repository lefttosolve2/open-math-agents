import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R1

-- Reused by lts-wiki: OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R1.H2 states the same proposition as OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R2.H2,
-- solved in proofs/Erdos1052.erdos_1052.R2.H2.R10.H1.R3.H3.R1.H2.R2.H2.lean (LTS 8df6f28). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos1052.erdos_1052.R2.H2.R10.H1.R3.H3.R1.H2.R2.H2.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R1.H2 := by
  intro a b hb P hp bal
  have p17 : Nat.Prime 17 := by decide
  have hd : 17 ∣ 2^(a+1)*1565001*(∏ q ∈ P, q) := by
    rw [← bal, hb]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 17 b) _) _
  have hprod : 17 ∣ ∏ q ∈ P, q := by
    rcases p17.dvd_mul.mp hd with h | h
    · rcases p17.dvd_mul.mp h with h | h
      · exact False.elim ((by decide : ¬17 ∣ 2) (p17.dvd_of_dvd_pow h))
      · exact False.elim ((by decide : ¬17 ∣ 1565001) h)
    · exact h
  obtain ⟨q, hq, d⟩ := ((p17.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hprod)
  have he : 17 = q := (Nat.prime_dvd_prime_iff_eq p17 (hp q hq)).mp d
  have hm : 17 ∈ P := he ▸ hq
  rw [← Finset.mul_prod_erase P (fun q : ℕ => q+1) hm,
      ← Finset.mul_prod_erase P (fun q : ℕ => q) hm, hb] at bal
  generalize 2^(a+1) = t at bal ⊢
  generalize (∏ q ∈ P.erase 17, (q+1)) = u at bal ⊢
  generalize (∏ q ∈ P.erase 17, q) = v at bal ⊢
  change 17*b*2^21*(18*u) = t*1565001*(17*v) at bal
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 153)
  calc
    _ = 17*b*2^21*(18*u) := by ring
    _ = t*1565001*(17*v) := bal
    _ = _ := by ring
