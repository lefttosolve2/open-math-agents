import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3

/-! Four incompatible residue classes for the exponent of two in a unitary perfect number. -/

namespace OMA.Erdos1052BundlePrimes

-- Repeated squaring keeps the intermediate arithmetic in the kernel small.
def residue (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d + 1, e => (residue n a d (e / 2) ^ 2 * a ^ (e % 2)) % n

lemma residue_eq {n a : ℕ} (hn : 1 < n) (d e : ℕ) (he : e < 2 ^ d) :
    residue n a d e = a ^ e % n := by
  induction d generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    simp [this, residue, Nat.mod_eq_of_lt hn]
  | succ d ih =>
    have hh : e / 2 < 2 ^ d := by
      rw [pow_succ] at he
      omega
    have split : e / 2 * 2 + e % 2 = e := by omega
    rw [residue, ih _ hh, Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod,
      ← pow_mul, ← pow_add, split]

lemma certified (p a d : ℕ) (L : List ℕ) (hpr : ∀ q ∈ L, Nat.Prime q := by simp only [List.forall_mem_cons]; norm_num)
    (hp : 1 < p := by decide) (hd : p ≤ 2 ^ d := by decide)
    (hprod : L.prod = p - 1 := by decide)
    (hfull : residue p a d (p - 1) = 1 := by decide +kernel)
    (hpart : ∀ q ∈ L, residue p a d ((p - 1) / q) ≠ 1 := by decide +kernel) : p.Prime := by
  have hlt : p - 1 < 2 ^ d := by omega
  have test (e : ℕ) (he : e < 2 ^ d) :
      (a : ZMod p) ^ e = 1 ↔ residue p a d e = 1 := by
    rw [residue_eq hp _ _ he, ← Nat.cast_pow, ← Nat.cast_one,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]
  refine lucas_primality p (a : ZMod p) ((test _ hlt).mpr hfull) ?_
  intro q hq hdiv
  rw [← hprod] at hdiv
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdiv
  have eq := (Nat.prime_dvd_prime_iff_eq hq (hpr _ hr)).mp hqr
  exact fun h => hpart q (eq ▸ hr) ((test _ (lt_of_le_of_lt (Nat.div_le_self ..) hlt)).mp h)

lemma c0 : Nat.Prime 1407323 := certified _ 5 21 [2, 7, 100523]

lemma c1 : Nat.Prime 1593583 := certified _ 5 21 [2, 3, 47, 5651]

lemma c2 : Nat.Prime 16887877 := certified _ 5 25 [2, 2, 3, 1407323] (by simp only [List.forall_mem_cons, c0]; norm_num)

lemma c3 : Nat.Prime 21705241 := certified _ 7 25 [2, 2, 2, 3, 5, 191, 947]

lemma c4 : Nat.Prime 27855029 := certified _ 2 25 [2, 2, 991, 7027]

lemma c5 : Nat.Prime 34878073 := certified _ 5 26 [2, 2, 2, 3, 19, 76487]

lemma c6 : Nat.Prime 59005559 := certified _ 7 26 [2, 983, 30013]

lemma c7 : Nat.Prime 86574721 := certified _ 11 27 [2, 2, 2, 2, 2, 2, 2, 3, 5, 67, 673]

lemma c8 : Nat.Prime 589793557 := certified _ 5 30 [2, 2, 3, 11, 113, 39541]

lemma c9 : Nat.Prime 1831882271 := certified _ 7 31 [2, 5, 3119, 58733]

lemma c10 : Nat.Prime 1854165013 := certified _ 2 31 [2, 2, 3, 7, 281, 78553]

lemma c11 : Nat.Prime 47616096551 := certified _ 7 36 [2, 5, 5, 11, 86574721] (by simp only [List.forall_mem_cons, c7]; norm_num)

lemma c12 : Nat.Prime 233128306493 := certified _ 2 38 [2, 2, 19, 919, 1637, 2039]

lemma c13 : Nat.Prime 439827436787 := certified _ 2 39 [2, 3727, 59005559] (by simp only [List.forall_mem_cons, c6]; norm_num)

lemma c14 : Nat.Prime 585916144109 := certified _ 2 40 [2, 2, 79, 1854165013] (by simp only [List.forall_mem_cons, c10]; norm_num)

lemma c15 : Nat.Prime 1988170086631 := certified _ 6 41 [2, 3, 5, 7, 13, 457, 1593583] (by simp only [List.forall_mem_cons, c1]; norm_num)

lemma c16 : Nat.Prime 54660981897803 := certified _ 2 46 [2, 7, 140167, 27855029] (by simp only [List.forall_mem_cons, c4]; norm_num)

lemma c17 : Nat.Prime 1958346987901459 := certified _ 3 51 [2, 3, 7, 11, 7187, 589793557] (by simp only [List.forall_mem_cons, c8]; norm_num)

lemma c18 : Nat.Prime 6059942424051287 := certified _ 5 53 [2, 83, 83, 439827436787] (by simp only [List.forall_mem_cons, c13]; norm_num)

lemma c19 : Nat.Prime 2024020769633129857 := certified _ 5 61 [2, 2, 2, 2, 2, 2, 2, 3, 83, 157, 907, 20897, 21341]

lemma c20 : Nat.Prime 203948178144992163293 := certified _ 2 68 [2, 2, 107, 809, 16887877, 34878073] (by simp only [List.forall_mem_cons, c2, c5]; norm_num)

lemma c21 : Nat.Prime 1245514201104379165363 := certified _ 3 71 [2, 3, 3, 3, 3, 13, 157, 79111, 47616096551] (by simp only [List.forall_mem_cons, c11]; norm_num)

lemma c22 : Nat.Prime 28446190055464352013730996921 := certified _ 11 95 [2, 2, 2, 3, 3, 5, 7, 269, 8293, 21705241, 233128306493] (by simp only [List.forall_mem_cons, c3, c12]; norm_num)

lemma c23 : Nat.Prime 31942895365945771388863597711223 := certified _ 7 105 [2, 7, 1831882271, 1245514201104379165363] (by simp only [List.forall_mem_cons, c9, c21]; norm_num)

lemma c24 : Nat.Prime 78628716829994155080184337578036547 := certified _ 2 116 [2, 7, 47, 585916144109, 203948178144992163293] (by simp only [List.forall_mem_cons, c14, c20]; norm_num)

lemma c25 : Nat.Prime 31564691484812973455619452714322119681 := certified _ 31 125 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 193, 31942895365945771388863597711223] (by simp only [List.forall_mem_cons, c23]; norm_num)

lemma c26 : Nat.Prime 991350861792566307250964128183884784577 := certified _ 3 130 [2, 2, 2, 2, 2, 2, 197, 78628716829994155080184337578036547] (by simp only [List.forall_mem_cons, c24]; norm_num)

lemma c27 : Nat.Prime 3649242312614474433351969822813739057633 := certified _ 5 132 [2, 2, 2, 2, 2, 3, 3, 223, 281, 1889, 54660981897803, 1958346987901459] (by simp only [List.forall_mem_cons, c16, c17]; norm_num)

end OMA.Erdos1052BundlePrimes

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts prime_dvd_three_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Erdos1052BundlePrimes

lemma exclude {m e k : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hk : k ∈ ({193, 281, 197, 157} : Finset ℕ)) (hm : m % (16 * k) = 8 * k) : False := by
  obtain ⟨nextPrime, seedPrime, uniqueParent, avoidSeed, _, avoidSquare, _, _⟩ :=
    facts hP prime_dvd_three_pow balance
  have hbase : 2 ^ (8 * k) + 1 ∣ 2 ^ m + 1 := by
    apply two_pow_add_one_dvd_of_odd_mul
    simpa only [← Nat.mul_assoc] using hm
  have seed {q : ℕ} (hprime : q.Prime) (hlt : 3 < q) (hd : q ∣ 2 ^ (8 * k) + 1) : q ∈ P :=
    seedPrime q hprime (by omega) (by simpa using (show q ≠ 3 by omega)) (hd.trans hbase)
  have step {p q : ℕ} (hp : p ∈ P) (hq : q.Prime) (hlt : 3 < q) (hd : q ∣ p + 1) : q ∈ P :=
    nextPrime q hq (by omega) (by simpa using (show q ≠ 3 by omega)) p hp hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · -- The two distinct parents of 7 would contribute two copies of 7.
    have hp := seed (q := 37057) (by norm_num) (by decide) (by decide +kernel)
    have hr := seed c25 (by decide) (by decide +kernel)
    exact absurd (uniqueParent 7 (by decide) (by decide) (by decide) _ hp _ hr
      (by decide) (by decide)) (by decide)
  · -- The successor of 46643 is divisible by the square of 13.
    have hp := seed c27 (by decide) (by decide +kernel)
    have hr := step (q := 46643) hp (by norm_num) (by decide) (by decide)
    exact avoidSquare 13 (by decide) (by decide) (by decide) _ hr (by decide)
  · -- The chains from the large seed and from 257 both reach 11.
    have hp := seed c26 (by decide) (by decide +kernel)
    have hr := step hp c22 (by decide) (by decide)
    have hs := seed (q := 257) (by norm_num) (by decide) (by decide +kernel)
    have ht := step (q := 43) hs (by norm_num) (by decide) (by decide)
    exact absurd (uniqueParent 11 (by decide) (by decide) (by decide) _ hr _ ht
      (by decide) (by decide)) (by decide)
  · -- Here 257 occurs in the binary factor and in the successor of 1988170086631.
    have hp := seed c19 (by decide) (by decide +kernel)
    have hr := step hp c18 (by decide) (by decide)
    have hs := step hr c15 (by decide) (by decide)
    have hd : 257 ∣ 2 ^ (8 * 157) + 1 := by decide +kernel
    exact avoidSeed 257 (by norm_num) (by decide) (by decide) (hd.trans hbase) _ hs (by decide)

end OMA.Erdos1052BundlePrimes

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3.H3 := by
  refine ⟨0, ?_⟩
  rintro n hn hrep ⟨k, hk, hm⟩
  have hn0 := hn.2.ne'
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hsmall : ¬ 2 ≤ n.factorization p := fun hle =>
      hp3 ((hrep p).mp ⟨hprime, hp2, (hprime.pow_dvd_iff_le_factorization hn0).mpr hle⟩)
    omega
  have h3sq := ((hrep 3).mpr rfl).2.2
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, dvd_trans (by decide : 3 ∣ 3 ^ 2) h3sq, hn0⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one hn h3 (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at balance
  exact (OMA.Erdos1052BundlePrimes.exclude hP balance hk hm).elim
