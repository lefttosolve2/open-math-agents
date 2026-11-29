import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H1_R1

/-!
# The small Fermat divisors in the simple-prime bound

A divisor congruent to 2 modulo 3 of the prescribed form for a Fermat
number with index at least six is at least 2424833, with exactly two
smaller exceptions. Neither exception can be the only repeated odd prime.
In the first case a further Fermat divisor would force 43 into the number
if it occurred just once. In the second case the analogous prime is 11.
The next candidate 2424833 itself divides the ninth Fermat number.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H1_R1_H2_R1

/-- Bounds with one of the two possible small Fermat witnesses. -/
def H1 : Prop :=
  ∀ t : Fin 1100221, (t : ℕ).Prime → 2100 ≤ (t : ℕ) → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n → ¬ 3967 ∣ n →
    (t : ℕ) ∈ S → S.card ≤ 44 → ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → p ∣ 2 ^ padicValNat 2 n + 1 →
    48 ≤ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    64 ∣ padicValNat 2 n →
    ∀ s m : ℕ, 6 ≤ s → Odd m → padicValNat 2 n = 2^s*m → (s=6 → ¬3 ∣ m) →
    2633 ≤ (t : ℕ) → 2 ≤ S.card →
    ((s=11 ∧ 974849∈S ∧ 319489∈S) ∨ (s=12 ∧ 114689∈S ∧ 26017793∈S)) →
    2593 ≤ p ∧ p % 96 = 1 ∧ 2 ^ (padicValNat 2 (padicValNat 2 n) + 1) ∣ p - 1 → p ≤ B

/-- Bounds with a Fermat witness larger than every possible distinguished prime. -/
def H2 : Prop :=
  ∀ t : Fin 1100221, (t : ℕ).Prime → 2100 ≤ (t : ℕ) → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n → ¬ 3967 ∣ n →
    (t : ℕ) ∈ S → S.card ≤ 44 → ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → p ∣ 2 ^ padicValNat 2 n + 1 →
    48 ≤ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    64 ∣ padicValNat 2 n →
    ∀ s m : ℕ, 6 ≤ s → Odd m → padicValNat 2 n = 2^s*m → (s=6 → ¬3 ∣ m) →
    2633 ≤ (t : ℕ) → 2 ≤ S.card →
    (∃ r ∈ S, 2424833 ≤ r ∧ r % 3 = 2 ∧ r ∣ Nat.fermatNumber s ∧
      ∃ b : ℕ, r = b * 2^(s+2) + 1) →
    2593 ≤ p ∧ p % 96 = 1 ∧ 2 ^ (padicValNat 2 (padicValNat 2 n) + 1) ∣ p - 1 → p ≤ B


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem pairs {s r b : ℕ} (hs : 6 ≤ s) (hr : r < 2424833) (hmod : r % 3 = 2)
    (hd : r ∣ Nat.fermatNumber s) (eq : r = b * 2 ^ (s+2) + 1) :
    (s = 11 ∧ r = 974849) ∨ (s = 12 ∧ r = 114689) := by
  have hb : 1 ≤ b := by
    by_contra! h
    have : b = 0 := by omega
    simp [this] at eq
    omega
  have top : s ≤ 19 := by
    by_contra! h
    have big : 2 ^ 22 ≤ (2:ℕ) ^ (s+2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hh : (2:ℕ) ^ (s+2) ≤ b * 2 ^ (s+2) := Nat.le_mul_of_pos_left _ hb
    norm_num at big
    omega
  have rem := Nat.mod_eq_zero_of_dvd hd
  clear hd
  subst r
  interval_cases s
  · change b * 256 + 1 < 2424833 at hr
    change (b * 256 + 1) % 3 = 2 at hmod
    have repr : b * 256 + 1 = (b/3) * 768 + 257 := by omega
    have hk : b/3 < 3157 := by omega
    have check : ∀ x : Fin 3157, Nat.fermatNumber 6 % (x.val * 768 + 257) = 0 →
        False := by decide +kernel
    change Nat.fermatNumber 6 % (b * 256 + 1) = 0 at rem
    rw [repr] at rem
    have hit := check ⟨b/3,hk⟩ rem
    exact hit.elim
  · change b * 512 + 1 < 2424833 at hr
    change (b * 512 + 1) % 3 = 2 at hmod
    have repr : b * 512 + 1 = (b/3) * 1536 + 1025 := by omega
    have hk : b/3 < 1578 := by omega
    have check : ∀ x : Fin 1578, Nat.fermatNumber 7 % (x.val * 1536 + 1025) = 0 →
        False := by decide +kernel
    change Nat.fermatNumber 7 % (b * 512 + 1) = 0 at rem
    rw [repr] at rem
    have hit := check ⟨b/3,hk⟩ rem
    exact hit.elim
  · change b * 1024 + 1 < 2424833 at hr
    change (b * 1024 + 1) % 3 = 2 at hmod
    have repr : b * 1024 + 1 = (b/3) * 3072 + 1025 := by omega
    have hk : b/3 < 789 := by omega
    have check : ∀ x : Fin 789, Nat.fermatNumber 8 % (x.val * 3072 + 1025) = 0 →
        False := by decide +kernel
    change Nat.fermatNumber 8 % (b * 1024 + 1) = 0 at rem
    rw [repr] at rem
    have hit := check ⟨b/3,hk⟩ rem
    exact hit.elim
  · change b * 2048 + 1 < 2424833 at hr
    change (b * 2048 + 1) % 3 = 2 at hmod
    have repr : b * 2048 + 1 = (b/3) * 6144 + 4097 := by omega
    have hk : b/3 < 394 := by omega
    have check : ∀ x : Fin 394, Nat.fermatNumber 9 % (x.val * 6144 + 4097) = 0 →
        False := by decide +kernel
    change Nat.fermatNumber 9 % (b * 2048 + 1) = 0 at rem
    rw [repr] at rem
    have hit := check ⟨b/3,hk⟩ rem
    exact hit.elim
  · change b * 4096 + 1 < 2424833 at hr
    change (b * 4096 + 1) % 3 = 2 at hmod
    have repr : b * 4096 + 1 = (b/3) * 12288 + 4097 := by omega
    have hk : b/3 < 197 := by omega
    have check : ∀ x : Fin 197, Nat.fermatNumber 10 % (x.val * 12288 + 4097) = 0 →
        False := by decide +kernel
    change Nat.fermatNumber 10 % (b * 4096 + 1) = 0 at rem
    rw [repr] at rem
    have hit := check ⟨b/3,hk⟩ rem
    exact hit.elim
  · change b * 8192 + 1 < 2424833 at hr
    change (b * 8192 + 1) % 3 = 2 at hmod
    have repr : b * 8192 + 1 = (b/3) * 24576 + 16385 := by omega
    have hk : b/3 < 98 := by omega
    have check : ∀ x : Fin 98, Nat.fermatNumber 11 % (x.val * 24576 + 16385) = 0 →
        x.val * 24576 + 16385 = 974849 := by decide +kernel
    change Nat.fermatNumber 11 % (b * 8192 + 1) = 0 at rem
    rw [repr] at rem
    have hit := check ⟨b/3,hk⟩ rem
    exact Or.inl ⟨rfl,repr.trans hit⟩
  · change b * 16384 + 1 < 2424833 at hr
    change (b * 16384 + 1) % 3 = 2 at hmod
    have repr : b * 16384 + 1 = (b/3) * 49152 + 16385 := by omega
    have hk : b/3 < 49 := by omega
    have check : ∀ x : Fin 49, Nat.fermatNumber 12 % (x.val * 49152 + 16385) = 0 →
        x.val * 49152 + 16385 = 114689 := by decide +kernel
    change Nat.fermatNumber 12 % (b * 16384 + 1) = 0 at rem
    rw [repr] at rem
    have hit := check ⟨b/3,hk⟩ rem
    exact Or.inr ⟨rfl,repr.trans hit⟩
  · change b * 32768 + 1 < 2424833 at hr
    change (b * 32768 + 1) % 3 = 2 at hmod
    have repr : b * 32768 + 1 = (b/3) * 98304 + 65537 := by omega
    have hk : b/3 < 24 := by omega
    have check : ∀ x : Fin 24, Nat.fermatNumber 13 % (x.val * 98304 + 65537) = 0 →
        False := by decide +kernel
    change Nat.fermatNumber 13 % (b * 32768 + 1) = 0 at rem
    rw [repr] at rem
    have hit := check ⟨b/3,hk⟩ rem
    exact hit.elim
  · change b * 65536 + 1 < 2424833 at hr
    change (b * 65536 + 1) % 3 = 2 at hmod
    have repr : b * 65536 + 1 = (b/3) * 196608 + 65537 := by omega
    have hk : b/3 < 12 := by omega
    have check : ∀ x : Fin 12, Nat.fermatNumber 14 % (x.val * 196608 + 65537) = 0 →
        False := by decide +kernel
    change Nat.fermatNumber 14 % (b * 65536 + 1) = 0 at rem
    rw [repr] at rem
    have hit := check ⟨b/3,hk⟩ rem
    exact hit.elim
  · change b * 131072 + 1 < 2424833 at hr
    change (b * 131072 + 1) % 3 = 2 at hmod
    have repr : b * 131072 + 1 = (b/3) * 393216 + 262145 := by omega
    have hk : b/3 < 6 := by omega
    have check : ∀ x : Fin 6, Nat.fermatNumber 15 % (x.val * 393216 + 262145) = 0 →
        False := by decide +kernel
    change Nat.fermatNumber 15 % (b * 131072 + 1) = 0 at rem
    rw [repr] at rem
    have hit := check ⟨b/3,hk⟩ rem
    exact hit.elim
  · change b * 262144 + 1 < 2424833 at hr
    change (b * 262144 + 1) % 3 = 2 at hmod
    have repr : b * 262144 + 1 = (b/3) * 786432 + 262145 := by omega
    have hk : b/3 < 3 := by omega
    have check : ∀ x : Fin 3, Nat.fermatNumber 16 % (x.val * 786432 + 262145) = 0 →
        False := by decide +kernel
    change Nat.fermatNumber 16 % (b * 262144 + 1) = 0 at rem
    rw [repr] at rem
    have hit := check ⟨b/3,hk⟩ rem
    exact hit.elim
  · change b * 524288 + 1 < 2424833 at hr
    change (b * 524288 + 1) % 3 = 2 at hmod
    have repr : b * 524288 + 1 = (b/3) * 1572864 + 1048577 := by omega
    have hk : b/3 < 1 := by omega
    have check : ∀ x : Fin 1, Nat.fermatNumber 17 % (x.val * 1572864 + 1048577) = 0 →
        False := by decide +kernel
    change Nat.fermatNumber 17 % (b * 524288 + 1) = 0 at rem
    rw [repr] at rem
    have hit := check ⟨b/3,hk⟩ rem
    exact hit.elim
  · change b * 1048576 + 1 < 2424833 at hr
    change (b * 1048576 + 1) % 3 = 2 at hmod
    have repr : b * 1048576 + 1 = (b/3) * 3145728 + 1048577 := by omega
    have hk : b/3 < 1 := by omega
    have check : ∀ x : Fin 1, Nat.fermatNumber 18 % (x.val * 3145728 + 1048577) = 0 →
        False := by decide +kernel
    change Nat.fermatNumber 18 % (b * 1048576 + 1) = 0 at rem
    rw [repr] at rem
    have hit := check ⟨b/3,hk⟩ rem
    exact hit.elim
  · change b * 2097152 + 1 < 2424833 at hr
    change (b * 2097152 + 1) % 3 = 2 at hmod
    have repr : b * 2097152 + 1 = (b/3) * 6291456 + 4194305 := by omega
    have hk : b/3 < 0 := by omega
    have check : ∀ x : Fin 0, Nat.fermatNumber 19 % (x.val * 6291456 + 4194305) = 0 →
        False := by decide +kernel
    change Nat.fermatNumber 19 % (b * 2097152 + 1) = 0 at rem
    rw [repr] at rem
    have hit := check ⟨b/3,hk⟩ rem
    exact hit.elim


private theorem successor {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpdiv : p ∣ n) (hq : q.Prime) (hne : q ≠ 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∣ n := by
  have mem := Nat.mem_primeFactors.mpr ⟨hp, hpdiv, h.2.ne'⟩
  have prod := Finset.dvd_prod_of_mem (fun j => 1 + j ^ n.factorization j) mem
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at prod
  exact (hq.dvd_mul.mp (hd.trans prod)).resolve_left
    (fun d => hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d))

private theorem extra {n s m u q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hm : Odd m)
    (hpos : 0 < padicValNat 2 n) (he : padicValNat 2 n = 2 ^ s * m)
    (hu : u.Prime) (hu2 : u ≠ 2) (hF : u ∣ Nat.fermatNumber s)
    (hq : q.Prime) (hq2 : q ≠ 2) (hbad : ¬ q ∣ n) (hsucc : q ∣ u+1) : u^2 ∣ n := by
  have ht : 2 ∣ n := by
    by_contra no
    rw [padicValNat.eq_zero_of_not_dvd no] at hpos
    omega
  have lift : Nat.fermatNumber s ∣ 1 + 2 ^ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two, he, pow_mul]
    simpa [Nat.fermatNumber, add_comm] using (hm.nat_add_dvd_pow_add_pow (2 ^ (2 ^ s)) 1)
  have un := successor h Nat.prime_two ht hu hu2 (hF.trans lift)
  apply (hu.pow_dvd_iff_le_factorization h.2.ne').mpr
  have pos := hu.factorization_pos_of_dvd h.2.ne' un
  by_contra! lt
  have one : n.factorization u = 1 := by omega
  apply hbad
  apply successor h hu un hq hq2
  simpa [one, add_comm] using hsucc

theorem extra11 {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hm : Odd m)
    (hpos : 0 < padicValNat 2 n) (he : padicValNat 2 n = 2 ^ 11 * m)
    (bad : ¬43 ∣ n) : 319489^2 ∣ n :=
  extra h hm hpos he (by norm_num) (by decide)
    (by decide +kernel) (by norm_num : Nat.Prime 43) (by decide) bad (by decide)

theorem extra12 {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hm : Odd m)
    (hpos : 0 < padicValNat 2 n) (he : padicValNat 2 n = 2 ^ 12 * m)
    (bad : ¬11 ∣ n) : 26017793^2 ∣ n :=
  extra h hm hpos he (by norm_num) (by decide)
    (by decide +kernel) (by norm_num : Nat.Prime 11) (by decide) bad (by decide)


/-- The individual-factor estimate from the sibling reduction with 3967 in the repeated set. -/
theorem squareful_budget (S : Finset ℕ) (hA : ∀ z∈S, 128≤z ∧ S.card+3≤z)
    (hB : ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    {p : ℕ} (hp : p∈S) : 2101*S.card+6299 ≤ 4*p := by
  have lower (z : ℕ) (hz : z∈S) : 1 ≤ ((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)) := by
    have hq' : (S.card:ℚ)+3≤z := by exact_mod_cast (hA z hz).2
    have hc : 0≤(S.card:ℚ) := by positivity
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hs : {p} ⊆ S := Finset.singleton_subset_iff.mpr hp
  have H := Finset.prod_le_prod_of_subset_of_one_le hs
    (fun z hz => zero_le_one.trans (lower z (hs hz))) (fun z hz _ => lower z hz)
  simp only [Finset.prod_singleton] at H
  have H' := H.trans hB
  have hq' : (S.card:ℚ)+3≤p := by exact_mod_cast (hA p hp).2
  rw [div_le_iff₀ (by linarith)] at H'
  exact_mod_cast (show 2101*(S.card:ℚ)+6299≤4*(p:ℚ) by linarith)

private theorem distinguished_bound {t : ℕ} {S : Finset ℕ} (ht : t.Prime) (htS : t ∈ S)
    (floor : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (weight : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (two : 2 ≤ S.card) : 2633 ≤ t := by
  have budget := squareful_budget S floor weight htS
  by_contra! small
  have lo : 2626 ≤ t := by omega
  interval_cases t <;> norm_num at ht

/-- Both exceptional pairs occur arithmetically and the lower endpoint of the
remaining range is attained for the ninth Fermat number. -/
theorem sieve_endpoints :
    974849 ∣ Nat.fermatNumber 11 ∧ 114689 ∣ Nat.fermatNumber 12 ∧
    (Nat.Prime 2424833 ∧ 2424833 % 3 = 2 ∧ 2424833 ∣ Nat.fermatNumber 9 ∧
      2424833 = 1184 * 2^(9+2) + 1) := by
  refine ⟨by decide +kernel, by decide +kernel, by norm_num, by decide, by decide +kernel, by decide⟩

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H1_R1.H2 := by
  intro short long t prime tmin
  obtain ⟨B, bs⟩ := short t prime tmin
  obtain ⟨C, bl⟩ := long t prime tmin
  refine ⟨max B C, ?_⟩
  intro n hn ns S hS floor weight d4 d3 d5 d7 d19 res d16 n32 d31 small
    d607 d223 n433 n991 n1213 n1783 n3967 tS card p pn p2 pS seed a48 low d64
  rintro ⟨s,m,s6,mo,he,six,r,rin,r3,rf,b,rb⟩ pp
  have pos : 0 < padicValNat 2 n := lt_of_lt_of_le (by decide : 0 < 48) a48
  by_cases smallr : r < 2424833
  · have data : ((s=11 ∧ 974849∈S ∧ 319489∈S) ∨
        (s=12 ∧ 114689∈S ∧ 26017793∈S)) := by
      rcases pairs s6 smallr r3 rf rb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have no43 : ¬43 ∣ n := fun d => by
          have hh := low 43 (by norm_num) d (by decide)
          norm_num [Finset.mem_insert, Finset.mem_singleton] at hh
        exact Or.inl ⟨rfl,rin,(hS _).mpr ⟨by norm_num,by decide,extra11 hn mo pos he no43⟩⟩
      · have no11 : ¬11 ∣ n := fun d => by
          have hh := low 11 (by norm_num) d (by decide)
          norm_num [Finset.mem_insert, Finset.mem_singleton] at hh
        exact Or.inr ⟨rfl,rin,(hS _).mpr ⟨by norm_num,by decide,extra12 hn mo pos he no11⟩⟩
    have two : 2 ≤ S.card := by
      rcases data with ⟨_, h, h'⟩ | ⟨_, h, h'⟩ <;>
        exact Finset.one_lt_card.mpr ⟨_,h,_,h',by decide⟩
    exact (bs n hn ns S hS floor weight d4 d3 d5 d7 d19 res d16 n32 d31 small
      d607 d223 n433 n991 n1213 n1783 n3967 tS card p pn p2 pS seed a48 low d64
      s m s6 mo he six (distinguished_bound prime tS floor weight two) two data pp).trans (le_max_left _ _)
  · have rt : (t:ℕ) ≠ r := (t.isLt.trans_le ((by decide : 1100221 ≤ 2424833).trans (Nat.le_of_not_lt smallr))).ne
    have two := Finset.one_lt_card.mpr ⟨_,tS,_,rin,rt⟩
    exact (bl n hn ns S hS floor weight d4 d3 d5 d7 d19 res d16 n32 d31 small
      d607 d223 n433 n991 n1213 n1783 n3967 tS card p pn p2 pS seed a48 low d64
      s m s6 mo he six (distinguished_bound prime tS floor weight two) two ⟨r,rin,Nat.le_of_not_lt smallr,r3,rf,b,rb⟩ pp).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H1_R1_H2_R1
