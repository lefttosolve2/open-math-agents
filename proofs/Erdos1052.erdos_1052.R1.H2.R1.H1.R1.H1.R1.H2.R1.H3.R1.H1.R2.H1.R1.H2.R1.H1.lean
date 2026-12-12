import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1_H2_R1


namespace Case409Cert

theorem lc {p : ℕ} (a : ZMod p) (L : List ℕ) (hL : ∀ q ∈ L, q.Prime := by norm_num) (h : p - 1 = L.prod := by norm_num)
    (h1 : a ^ (p - 1) = 1 := by reduce_mod_char)
    (h2 : ∀ q ∈ L, a ^ ((p - 1) / q) ≠ 1 := by simp; reduce_mod_char; decide) : p.Prime := by
  refine lucas_primality p a h1 fun q hq hd => ?_
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp (h ▸ hd)
  rw [(Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx]
  exact h2 x hx

theorem c1 : Nat.Prime 55624103 :=
  lc 5 [2, 17, 73, 73, 307]

theorem c2 : Nat.Prime 1303947917 :=
  lc 2 [2, 2, 31, 137, 76757]

theorem c3 : Nat.Prime 1481112700037870778417029 :=
  lc 2 [2, 2, 7, 729301, 55624103, 1303947917] (by simp [c1, c2] <;> norm_num)

theorem c4 : Nat.Prime 26660028600681674011506523 :=
  lc 2 [2, 3, 3, 1481112700037870778417029] (by simp [c3] <;> norm_num)

theorem c5 : Nat.Prime 4905445262525428018117200233 :=
  lc 3 [2, 2, 2, 23, 26660028600681674011506523] (by simp [c4] <;> norm_num)

theorem c6 : Nat.Prime 29390981 :=
  lc 10 [2, 2, 5, 47, 31267]

theorem c7 : Nat.Prime 477572942758053959 :=
  lc 11 [2, 52859, 153701, 29390981] (by simp [c6] <;> norm_num)

theorem c8 : Nat.Prime 176596029450915408652219208387 :=
  lc 5 [2, 409, 761, 594023, 477572942758053959] (by simp [c7] <;> norm_num)

end Case409Cert

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
  (two_pow_add_one_dvd_of_odd_mul)

namespace Case409

/-- The binary seed forces a prime whose successor is divisible by 13 and 139.
Both then supply 7, which has exponent one. -/
theorem exclude {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : padicValNat 2 n % 818 = 409) : False := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple (p : ℕ) (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (h3 : p ≠ 3) :
      n.factorization p = 1 := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬ 2 ≤ n.factorization p := fun h =>
      h3 ((hs p).mp ⟨hpr, h2, (hpr.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hs 3).mpr rfl).2.2
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, hbalance⟩ := kernel_balance_one hn h3pf (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at hbalance
  have hkernel : ∀ r : ℕ, r.Prime → r ∣ 3 ^ n.factorization 3 → r ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by decide)
  obtain ⟨shift, binary, unique, _, _, _, _, _⟩ := facts hP hkernel hbalance
  let A : ℕ := 176596029450915408652219208387
  let B : ℕ := 4905445262525428018117200233
  have hroot := two_pow_add_one_dvd_of_odd_mul (d := 409) ha
  have hA := binary A Case409Cert.c8
    (by decide) (by decide) ((by decide +kernel : A ∣ 2 ^ 409 + 1).trans hroot)
  have hB := shift B Case409Cert.c5
    (by decide) (by decide) A hA (by decide)
  have h13 := shift 13 (by decide) (by decide) (by decide) B hB (by decide)
  have h139 := shift 139 (by decide) (by decide) (by decide) B hB (by decide)
  exact (by decide : (13 : ℕ) ≠ 139) (unique 7 (by decide) (by decide) (by decide)
    13 h13 139 h139 (by decide) (by decide))

end Case409

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hs _ _ _ _ _ _ ha
  exact (Case409.exclude hn hs ha).elim
