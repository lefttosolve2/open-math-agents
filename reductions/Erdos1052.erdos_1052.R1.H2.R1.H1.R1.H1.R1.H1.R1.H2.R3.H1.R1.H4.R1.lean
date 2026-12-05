import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1

/-!
Prime descent for the septic branch of Erdős 1052. For a = v₂(n) odd and
q = (2^a+1)/3 prime, n/(4q) is unitary perfect and has binary exponent a−2.
The product identity comes from the first merged reduction of Erdős 1052.
VestigeClub used a two-step contraction for ternary exponent eleven
(upstream commit 55a16aca). MacChan1203 used the one-step seed identity
in a septic product reduction (0ef36afb). Here the contraction is applied
to actual unitary-perfect integers in the present H4 branch.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1_H4_R1


def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    (¬1291 ∣ n) → (¬1048576 ∣ padicValNat 2 n) →
    padicValNat 2 n % 4 = 3 → ¬ Nat.Prime ((2 ^ padicValNat 2 n + 1) / 3) →
    padicValNat 2 n ≤ A

/-- Bound the final predecessor after one or two prime descents. -/
def H2 : Prop := ∃ B : ℕ, ∀ M : ℕ, Erdos1052.IsUnitaryPerfect M →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ M ↔ p = 3) →
    M.factorization 3 = 7 → 258 ≤ padicValNat 2 M →
    padicValNat 2 M % 2 = 1 → (¬1291 ∣ M) →
    ¬ Nat.Prime ((2 ^ padicValNat 2 M + 1) / 3) →
    Nat.Prime ((2 ^ (padicValNat 2 M + 2) + 1) / 3) → padicValNat 2 M ≤ B

open Finset OMA.R_Erdos1052_erdos_1052_R1

theorem remove_four_prime {n a q : ℕ} (nn : n ≠ 0) (ha : n.factorization 2 = a)
    (large : 3 ≤ a) (qp : q.Prime) (qbig : 3 < q) (qe : n.factorization q = 1) :
    ∃ M : ℕ, n = (4*q)*M ∧ M ≠ 0 ∧ M.factorization 2 = a-2 ∧
      (∀ r, r ≠ 2 → r ≠ q → M.factorization r = n.factorization r) ∧
      M.primeFactors = n.primeFactors.erase q := by
  have q2 : q ≠ 2 := by omega
  have w : (4*q).factorization = Finsupp.single 2 2 + Finsupp.single q 1 := by
    rw [Nat.factorization_mul (by decide) qp.ne_zero, qp.factorization]
    exact congrArg (fun v : ℕ →₀ ℕ => v + Finsupp.single q 1)
      (Nat.prime_two.factorization_pow (k := 2))
  have nz : 4*q ≠ 0 := Nat.mul_ne_zero (by decide) qp.ne_zero
  have divides : 4*q ∣ n := by
    rw [← Nat.factorization_le_iff_dvd nz nn, w]
    intro r
    by_cases t : r = 2
    · subst r
      simp [q2,ha,large.trans' (by decide : 2 ≤ 3)]
    by_cases eq : r = q
    · subst r
      simp [Ne.symm q2,qe]
    simp [Ne.symm t,Ne.symm eq]
  obtain ⟨M,hM⟩ := divides
  have m0 : M ≠ 0 := by rintro rfl; simp [hM] at nn
  have balance (r : ℕ) : n.factorization r =
      (if 2 = r then 2 else 0) + (if q = r then 1 else 0) + M.factorization r := by
    conv_lhs => rw [hM, Nat.factorization_mul nz m0, w]
    simp [Finsupp.single_apply]
  have two : M.factorization 2 = a-2 := by
    have e : a = 2 + M.factorization 2 := by simpa [ha,q2] using balance 2
    omega
  have other (r : ℕ) (t : r ≠ 2) (s : r ≠ q) : M.factorization r = n.factorization r := by
    simpa [Ne.symm t,Ne.symm s] using (balance r).symm
  refine ⟨M,hM,m0,two,other,?_⟩
  ext r
  rw [Finset.mem_erase, ← Nat.support_factorization, ← Nat.support_factorization,
    Finsupp.mem_support_iff, Finsupp.mem_support_iff]
  by_cases eq : r = q
  · subst r
    have e := balance q
    simp [Ne.symm q2,qe] at e
    simp [e]
  by_cases t : r = 2
  · subst r
    simp [Ne.symm q2,two,ha]
    omega
  simp [eq,other r t eq]

open OMA.R_Erdos1052_erdos_1052_R1

theorem desc_repeated {n M q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hM : Erdos1052.IsUnitaryPerfect M)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (large : 3 < q)
    (agree : ∀ r, r ≠ 2 → r ≠ q → M.factorization r = n.factorization r)
    (pr : M.primeFactors = n.primeFactors.erase q) :
    ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ M ↔ p = 3 := by
  intro p
  constructor
  · rintro ⟨hp, h2, hd⟩
    have he := (hp.pow_dvd_iff_le_factorization hM.2.ne').mp hd
    have hmem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp, Nat.dvd_of_factorization_pos (by omega), hM.2.ne'⟩
    have hq := (Finset.mem_erase.mp (pr ▸ hmem)).1
    rw [agree p h2 hq] at he
    exact (rep p).mp ⟨hp, h2, (hp.pow_dvd_iff_le_factorization h.2.ne').mpr he⟩
  · rintro rfl
    obtain ⟨hp, h2, hd⟩ := (rep 3).mpr rfl
    refine ⟨hp, h2, (hp.pow_dvd_iff_le_factorization hM.2.ne').mpr ?_⟩
    rw [agree 3 h2 (by omega)]
    exact (hp.pow_dvd_iff_le_factorization h.2.ne').mp hd

theorem desc_seed {n a q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (ha : n.factorization 2 = a) (large : 3 ≤ a)
    (hq : q.Prime) (big : 3 < q) (eq : 3*q = 2^a+1) :
    n.factorization q = 1 := by
  have mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), h.2.ne'⟩
  have qd : q ∣ 1 + 2 ^ n.factorization 2 := by
    rw [ha, Nat.add_comm, ← eq]
    exact Nat.dvd_mul_left q 3
  have d : q ∣ 2*n := by
    rw [← prod_eq_two_mul h]
    exact qd.trans (Finset.dvd_prod_of_mem _ mem)
  have qn := hq.dvd_mul.mp d
  have h2 : ¬ q ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have pos := hq.factorization_pos_of_dvd h.2.ne' (qn.resolve_left h2)
  have low : ¬ 2 ≤ n.factorization q := fun he =>
    (by omega : q ≠ 3) <| (rep q).mp
      ⟨hq, by omega, (hq.pow_dvd_iff_le_factorization h.2.ne').mpr he⟩
  omega

lemma desc_perfect {n M a q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (M0 : M ≠ 0) (hu : n = (4*q)*M)
    (ha : n.factorization 2 = a) (hm : M.factorization 2 = a-2) (hlarge : 3 ≤ a)
    (hq : q.Prime) (hbig : 3 < q) (hs : n.factorization q = 1)
    (base : 3*q = 2^a+1) (agree : ∀ r, r ≠ 2 → r ≠ q → M.factorization r = n.factorization r)
    (pr : M.primeFactors = n.primeFactors.erase q) : Erdos1052.IsUnitaryPerfect M := by
  have qn : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,
    Nat.dvd_of_factorization_pos (by omega), hn.2.ne'⟩
  have two : 2 ∈ n.primeFactors.erase q := mem_erase.mpr ⟨by omega,
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn.2.ne'⟩⟩
  have same : ∏ r ∈ (n.primeFactors.erase q).erase 2, (1+r^M.factorization r) =
      ∏ r ∈ (n.primeFactors.erase q).erase 2, (1+r^n.factorization r) := by
    apply prod_congr rfl
    intro r hr
    rw [agree r (ne_of_mem_erase hr) (ne_of_mem_erase (mem_of_mem_erase hr))]
  have eq := prod_eq_two_mul hn
  rw [← mul_prod_erase _ _ qn, ← mul_prod_erase _ _ two, hs, pow_one, ha] at eq
  have powEq : 2^a = 4*2^(a-2) := by
    conv_lhs => rw [show a = (a-2)+2 by omega, pow_add]
    ring
  have three : 3*(q+1) = 4*(1+2^(a-2)) := by omega
  have scale : (1+q)*(1+2^a) = (4*q)*(1+2^(a-2)) := by
    calc
      _ = q*(3*(q+1)) := by rw [Nat.add_comm 1 (2^a), ← base]; ring
      _ = _ := by rw [three]; ring
  have prodM : ∏ r ∈ M.primeFactors, (1+r^M.factorization r) = 2*M := by
    rw [pr, ← mul_prod_erase _ _ two, hm, same]
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 4*q)
    rw [← Nat.mul_assoc, ← scale, Nat.mul_assoc, eq, hu]
    ring
  have sum1 := sum_udiv_eq_prod M0
  have sum2 := sum_udiv_eq_sum_proper_add M0
  unfold Erdos1052.IsUnitaryPerfect
  exact ⟨by omega, Nat.pos_of_ne_zero M0⟩


/-- When the entire primitive part of the binary source is one prime,
removing four and that prime preserves unitary perfection. -/
theorem prime_descent {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (ha : n.factorization 2=a) (large : 4≤a) (odd : a%2=1)
    (qp : Nat.Prime ((2^a+1)/3)) :
    ∃ M : ℕ, M ∣ n ∧ Erdos1052.IsUnitaryPerfect M ∧
      (∀ p, p.Prime ∧ p≠2 ∧ p^2∣M ↔ p=3) ∧
      M.factorization 3 = n.factorization 3 ∧ padicValNat 2 M = a-2 := by
  let q := (2^a+1)/3
  have qpr : q.Prime := qp
  have d : 3 ∣ 2^a+1 := by
    simpa only [one_pow] using (Nat.odd_iff.mpr odd).nat_add_dvd_pow_add_pow 2 1
  have eq : 3*q = 2^a+1 := Nat.mul_div_cancel' d
  have lo : (2:ℕ)^4≤2^a := Nat.pow_le_pow_right (by decide) large
  have big : 3<q := by omega
  have exp := desc_seed hn rep ha (by omega) qpr big eq
  obtain ⟨M,hu,M0,hm,agree,pr⟩ := remove_four_prime hn.2.ne' ha (by omega) qpr big exp
  have hM := desc_perfect hn M0 hu ha hm (by omega) qpr big exp eq agree pr
  refine ⟨M,⟨4*q,by rw [hu,M.mul_comm]⟩,hM,desc_repeated hn hM rep big agree pr,
    agree 3 (by decide) (by omega),?_⟩
  rwa [← Nat.factorization_def M Nat.prime_two]


lemma composite_source_of_three {a : ℕ} (large : 4 ≤ a) (res : a % 6 = 3) :
    ¬ Nat.Prime ((2^a+1)/3) := by
  have form : a = 3*(2*(a/6)+1) := by omega
  have od : Odd (2*(a/6)+1) := ⟨a/6,rfl⟩
  have nine : 9 ∣ 2^a+1 := by
    rw [form, pow_mul]
    simpa using od.nat_add_dvd_pow_add_pow 8 1
  have three : 3 ∣ (2^a+1)/3 := by omega
  have big : (2:ℕ)^4 ≤ 2^a := Nat.pow_le_pow_right (by decide) large
  intro hp
  have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp three
  omega

lemma one_source_composite {a : ℕ} (large : 8 ≤ a) (odd : a % 2 = 1) :
    ¬ Nat.Prime ((2^a+1)/3) ∨ ¬ Nat.Prime ((2^(a-2)+1)/3) ∨
      ¬ Nat.Prime ((2^(a-4)+1)/3) := by
  have res : a % 6 = 3 ∨ (a-2) % 6 = 3 ∨ (a-4) % 6 = 3 := by omega
  rcases res with h|h|h
  · exact Or.inl (composite_source_of_three (by omega) h)
  · exact Or.inr (Or.inl (composite_source_of_three (by omega) h))
  · exact Or.inr (Or.inr (composite_source_of_three (by omega) h))


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1.H4 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A (B + 4), ?_⟩
  intro n hn rep he large sieve powers card no1291 noBig residue
  let a := padicValNat 2 n
  have largeA : 262 ≤ a := large
  have odd : a % 2 = 1 := by dsimp [a]; omega
  change a ≤ max A (B + 4)
  by_cases start : Nat.Prime ((2^a + 1) / 3)
  · obtain ⟨M, hd, hM, repM, eM, bval⟩ :=
      prime_descent hn rep (show n.factorization 2 = a from Nat.factorization_def n Nat.prime_two)
        (by omega) odd start
    let b := padicValNat 2 M
    have step : b + 2 = a := by dsimp [b]; omega
    have oddB : b % 2 = 1 := by omega
    have eM7 := eM.trans he
    have noM : ¬1291 ∣ M := fun h => no1291 (h.trans hd)
    by_cases nextPrime : Nat.Prime ((2^b + 1) / 3)
    · obtain ⟨L, hdL, hL, repL, eL, cval⟩ :=
        prime_descent hM repM (show M.factorization 2 = b from Nat.factorization_def M Nat.prime_two)
          (by omega) oddB nextPrime
      have stepL : padicValNat 2 L + 2 = b := by omega
      have composite : ¬ Nat.Prime ((2 ^ padicValNat 2 L + 1) / 3) := by
        obtain h | h | h := one_source_composite (a := a) (by omega) odd
        · exact (h start).elim
        · rw [show a - 2 = b by omega] at h
          exact (h nextPrime).elim
        · rwa [show padicValNat 2 L = a - 4 by omega]
      have bound := hB L hL repL (eL.trans eM7) (by omega) (by omega)
        (fun h => noM (h.trans hdL)) composite (by rw [stepL]; exact nextPrime)
      exact (show a ≤ B + 4 by omega).trans (Nat.le_max_right ..)
    · have bound := hB M hM repM eM7 (show 258 ≤ b by omega) oddB noM nextPrime
        (by change Nat.Prime ((2^(b+2) + 1) / 3); rw [step]; exact start)
      exact (show a ≤ B + 4 by omega).trans (Nat.le_max_right ..)
  · exact (hA n hn rep he large sieve powers card no1291 noBig residue start).trans
      (Nat.le_max_left ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1_H4_R1
