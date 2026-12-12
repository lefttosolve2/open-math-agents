import OMAReductions.R_oeis_a072868_R1_H2_R2

/-!
# A072868: removing all higher prime powers and reconstructing the prime case

Credit: @para1lel. The paired sum is from @csjune #106497. The two Pell
arguments in `fourth_only` and `odd_length_impossible` and the preceding
triangle descent adapt @laurilehtinen's proof of Ljunggren's theorem in
proofs/oeis-a208242.R1.H4.R1.H1.lean (receipt 12875, LTS Wiki 611578).
We use the prime-base valuation argument only for primes at least five.
For the square shape in the remaining almost-perfect problem compare
@ordinarybob #170981 and Antalan and Dris, arXiv:1602.04248.

Write R(n) for the length-n repunit to base p. The equation makes
σ(R(n)) odd. Since R(j) and p^j+1 have no common odd prime, oddness
passes from R(2j) to both factors. An odd length above one is impossible
by the odd-length Pell argument. At length four both p+1 and p²+1 are
twice squares by reduction modulo three. This forces p=7, already excluded.
Thus only length two can occur, so the partner is a prime.

Write p+1 = 2^a m r^b where r is the largest odd prime, m=t², b even.
For M=2^(a+1)-1 put B=(M+1)m and D=B-Mσ(m). Then D>1 and
D-1=(B-Dr)R_r(b). In particular r is the quotient and B-Dr the remainder
when B is divided by D. The largest-prime gap gives D<M(σ(m)-m), so
M+1 is determined by the leading binary digit of σ(m)/(σ(m)-m).
Consequently t alone determines every variable, including r^b. Two
one-variable exclusions remain, distinguished by b=2 versus b≥4.
-/

namespace OMA.R_oeis_a072868_R1_H2_R2_H1_R1
open Finset ArithmeticFunction

private lemma exists_sq_of_mul_eq_sq {a b c : ℕ} (hcop : Nat.Coprime a b) (heq : a * b = c ^ 2) :
    (∃ u : ℕ, a = u ^ 2) ∧ (∃ v : ℕ, b = v ^ 2) := by
  have hu : ∃ u : ℕ, a = u ^ 2 := by
    obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (by
      change IsUnit (a.gcd b); rw [hcop.gcd_eq_one]; exact isUnit_one) heq
    exact ⟨u, hu⟩
  have hv : ∃ v : ℕ, b = v ^ 2 := by
    obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (by
      change IsUnit (b.gcd a); rw [hcop.symm.gcd_eq_one]; exact isUnit_one) (mul_comm a b ▸ heq)
    exact ⟨v, hv⟩
  exact ⟨hu, hv⟩

private lemma prim_pyth_even_nat {x y z : ℕ} (hpyth : x ^ 2 + y ^ 2 = z ^ 2)
    (hxpos : 0 < x) (hx : x % 2 = 0) (hy : y % 2 = 1) (hcop : Nat.Coprime x y) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ x = 2 * m * n ∧ y = m ^ 2 - n ^ 2 ∧ z = m ^ 2 + n ^ 2 ∧
      Nat.Coprime m n ∧ (m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0) := by
  have hpt : PythagoreanTriple (x : ℤ) (y : ℤ) (z : ℤ) := by
    change (x : ℤ) * x + (y : ℤ) * y = (z : ℤ) * z
    exact_mod_cast (by simpa only [sq] using hpyth)
  have hgcd : (x : ℤ).gcd (y : ℤ) = 1 := by
    simpa [Int.gcd_natCast_natCast] using hcop.gcd_eq_one
  obtain ⟨m, n, hform, hmn_gcd, hpar⟩ := hpt.isPrimitiveClassified_of_coprime hgcd
  have hcase : (x : ℤ) = 2 * m * n ∧ (y : ℤ) = m ^ 2 - n ^ 2 := by
    rcases hform with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso
      have hodd : (m ^ 2 - n ^ 2) % 2 = 1 := by
        rcases hpar with ⟨hm, hn⟩ | ⟨hm, hn⟩
        · have hm2 : m ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, hm]; norm_num
          have hn2 : n ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hn]; norm_num
          omega
        · have hm2 : m ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hm]; norm_num
          have hn2 : n ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, hn]; norm_num
          omega
      omega
    · exact ⟨h1, h2⟩
  let M := m.natAbs
  let N := n.natAbs
  have hM2 : (M : ℤ) ^ 2 = m ^ 2 := Int.natAbs_sq m
  have hN2 : (N : ℤ) ^ 2 = n ^ 2 := Int.natAbs_sq n
  have hcopMN : Nat.Coprime M N := by
    change M.gcd N = 1
    simpa [M, N, Int.gcd] using hmn_gcd
  have hparMN : M % 2 = 0 ∧ N % 2 = 1 ∨ M % 2 = 1 ∧ N % 2 = 0 := by
    have hmabs : (M : ℤ) % 2 = m % 2 := by rcases Int.natAbs_eq m with h | h <;> omega
    have hnabs : (N : ℤ) % 2 = n % 2 := by rcases Int.natAbs_eq n with h | h <;> omega
    rcases hpar with ⟨hm, hn⟩ | ⟨hm, hn⟩
    · left; omega
    · right; omega
  have hxMN : x = 2 * M * N := by
    have h1 := congrArg Int.natAbs hcase.1
    simpa [M, N, Int.natAbs_mul, mul_assoc] using h1
  have hNpos : 0 < N := by
    by_contra! h0
    have hN0 : N = 0 := by omega
    rw [hN0, mul_zero] at hxMN
    omega
  have hNM : N < M := by
    have hy0 : (0 : ℤ) < y := by omega
    have : (N : ℤ) ^ 2 < (M : ℤ) ^ 2 := by linarith [hcase.2, hM2, hN2]
    nlinarith
  have hyMN : y = M ^ 2 - N ^ 2 := by
    have h2 : (y : ℤ) = (M : ℤ) ^ 2 - (N : ℤ) ^ 2 := by rw [hM2, hN2]; exact hcase.2
    have hNle : N ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hNM.le 2
    zify [hNle]
    exact h2
  have hzMN : z = M ^ 2 + N ^ 2 := by
    have hz2 : z ^ 2 = (M ^ 2 + N ^ 2) ^ 2 := by
      have hNle : N ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hNM.le 2
      zify [hNle] at hyMN ⊢
      have hpy : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = (z : ℤ) ^ 2 := by exact_mod_cast hpyth
      have hxZ : (x : ℤ) = 2 * M * N := by exact_mod_cast hxMN
      nlinarith
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hz2
  exact ⟨M, N, hNpos, hNM, hxMN, hyMN, hzMN, hcopMN, hparMN⟩

private theorem fermat_diff_fourth :
    ∀ x : ℕ, ∀ y z : ℕ, x % 2 = 1 → y % 2 = 0 → 0 < y → 0 < z →
      Nat.Coprime x y → x ^ 4 ≠ y ^ 4 + z ^ 2 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y z hxodd hyeven hypos hzpos hcop heq
    have hzodd : z % 2 = 1 := by
      have hx4 : x ^ 4 % 2 = 1 := by
        rw [show x ^ 4 = (x * x) * (x * x) by ring]
        simp [Nat.mul_mod, hxodd]
      have hy4 : y ^ 4 % 2 = 0 := by
        rw [show y ^ 4 = (y * y) * (y * y) by ring]
        simp [Nat.mul_mod, hyeven]
      have hz2 : z ^ 2 % 2 = 1 := by omega
      rcases Nat.mod_two_eq_zero_or_one z with h | h
      · have : z ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, h]
        omega
      · exact h
    have hpy1 : (y ^ 2) ^ 2 + z ^ 2 = (x ^ 2) ^ 2 := by linarith [heq]
    have hcop1 : Nat.Coprime (y ^ 2) z := by
      by_contra h
      obtain ⟨p, hp, dp1, dp2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have dpy : p ∣ y := hp.dvd_of_dvd_pow dp1
      have dpx4 : p ∣ x ^ 4 := heq ▸ dvd_add (dvd_pow dpy (by decide)) (dvd_pow dp2 (by decide))
      have dpx : p ∣ x := hp.dvd_of_dvd_pow dpx4
      exact hp.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd dpx dpy))
    have hy2even : y ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, hyeven]
    obtain ⟨m, n, hnpos, hnm, hy2mn, hzmn, hx2mn, hcopmn, hparmn⟩ :=
      prim_pyth_even_nat hpy1 (by positivity) hy2even hzodd hcop1
    obtain ⟨u, v, hupos, hvpos, hueven, hvodd, hy2uv, hx2uv, hcopuv⟩ :
        ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u % 2 = 0 ∧ v % 2 = 1 ∧
          y ^ 2 = 2 * u * v ∧ x ^ 2 = u ^ 2 + v ^ 2 ∧ Nat.Coprime u v := by
      rcases hparmn with ⟨hm, hn⟩ | ⟨hm, hn⟩
      · exact ⟨m, n, by omega, hnpos, hm, hn, hy2mn, hx2mn, hcopmn⟩
      · exact ⟨n, m, hnpos, by omega, hn, hm, by linarith, by linarith, hcopmn.symm⟩
    have hcop2uv : Nat.Coprime (2 * u) v := by
      have h2v : Nat.Coprime 2 v := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      exact h2v.mul_left hcopuv
    obtain ⟨⟨p2, hp2⟩, ⟨q, hq⟩⟩ := exists_sq_of_mul_eq_sq hcop2uv hy2uv.symm
    have hp2even : p2 % 2 = 0 := by
      have : p2 ^ 2 % 2 = 0 := by omega
      rcases Nat.mod_two_eq_zero_or_one p2 with h | h
      · exact h
      · have : p2 ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, h]
        omega
    let p := p2 / 2
    have hu2p : u = 2 * p ^ 2 := by
      have hp2eq : p2 = 2 * p := by omega
      rw [hp2eq] at hp2
      linarith
    have hppos : 0 < p := by
      by_contra! h0
      have : p = 0 := by omega
      rw [this] at hu2p
      omega
    have hqpos : 0 < q := by
      by_contra! h0
      have : q = 0 := by omega
      rw [this] at hq
      omega
    obtain ⟨a, b, hbpos, hba, hu2ab, hvab, hxab, hcopab, hparab⟩ :=
      prim_pyth_even_nat hx2uv.symm hupos hueven hvodd hcopuv
    have habp : a * b = p ^ 2 := by linarith [hu2ab, hu2p]
    obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := exists_sq_of_mul_eq_sq hcopab habp
    have hspos : 0 < s := by
      by_contra! h0
      have : s = 0 := by omega
      rw [this] at hs
      omega
    have hcoprs : Nat.Coprime r s := by
      have h1 : Nat.Coprime (r ^ 2) (s ^ 2) := hr ▸ hs ▸ hcopab
      exact (Nat.coprime_pow_left_iff (by decide : 0 < 2) _ _).mp
        ((Nat.coprime_pow_right_iff (by decide : 0 < 2) _ _).mp h1)
    have hr4 : r ^ 4 = s ^ 4 + q ^ 2 := by
      have hble : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hba.le 2
      have hq2 : q ^ 2 = a ^ 2 - b ^ 2 := hq.symm.trans hvab
      have h1 : a ^ 2 = b ^ 2 + q ^ 2 := by omega
      rw [hr, hs] at h1
      linarith
    have hparrs : r % 2 = 0 ∧ s % 2 = 1 ∨ r % 2 = 1 ∧ s % 2 = 0 := by
      have hr2 : r ^ 2 % 2 = r % 2 := by rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [sq, Nat.mul_mod, h]
      have hs2 : s ^ 2 % 2 = s % 2 := by rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [sq, Nat.mul_mod, h]
      rw [hr, hs] at hparab
      omega
    have hrodd : r % 2 = 1 ∧ s % 2 = 0 := by
      rcases hparrs with ⟨hre, hso⟩ | h
      · exfalso
        have hr4m : r ^ 4 % 4 = 0 := by
          obtain ⟨k, hk⟩ : ∃ k, r = 2 * k := ⟨r / 2, by omega⟩
          rw [hk, show (2 * k) ^ 4 = 4 * (4 * k ^ 4) by ring]
          omega
        have hs4m : s ^ 4 % 4 = 1 := by
          obtain ⟨k, hk⟩ : ∃ k, s = 2 * k + 1 := ⟨s / 2, by omega⟩
          rw [hk, show (2 * k + 1) ^ 4 = 4 * (4 * k ^ 4 + 8 * k ^ 3 + 6 * k ^ 2 + 2 * k) + 1 by ring]
          omega
        have hq2m : q ^ 2 % 4 = 0 ∨ q ^ 2 % 4 = 1 := by
          have : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
          rcases this with h | h | h | h <;> simp [sq, Nat.mul_mod, h]
        omega
      · exact h
    have hrltx : r < x := by
      have ha1 : r ≤ a := by rw [hr]; exact Nat.le_self_pow (by decide) r
      have ha2 : a ≤ a ^ 2 := Nat.le_self_pow (by decide) a
      have hb2 : 0 < b ^ 2 := pow_pos hbpos 2
      omega
    exact ih r hrltx s q hrodd.1 hrodd.2 hspos hqpos hcoprs hr4

private theorem no_fourth_plus_one_eq_two_sq {X u : ℕ} (hX : 1 < X) (hXodd : X % 2 = 1)
    (heq : X ^ 4 + 1 = 2 * u ^ 2) : False := by
  have hX2mod : X ^ 2 % 8 = 1 := by
    have : X % 8 = 1 ∨ X % 8 = 3 ∨ X % 8 = 5 ∨ X % 8 = 7 := by omega
    rcases this with h | h | h | h <;> simp [sq, Nat.mul_mod, h]
  let A := (X ^ 2 + 1) / 2
  let B := (X ^ 2 - 1) / 2
  have hA2 : 2 * A = X ^ 2 + 1 := by dsimp [A]; omega
  have hB2 : 2 * B = X ^ 2 - 1 := by dsimp [B]; omega
  have hAodd : A % 2 = 1 := by dsimp [A]; omega
  have hBeven : B % 2 = 0 := by dsimp [B]; omega
  have hBpos : 0 < B := by
    have hX2ge : 4 ≤ X ^ 2 := by nlinarith
    omega
  have hupos : 0 < u := by nlinarith
  have hABdiff : A = B + 1 := by omega
  have hcopAB : Nat.Coprime A B := by
    rw [hABdiff]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left B)
  have hsum : A ^ 2 + B ^ 2 = u ^ 2 := by
    have h1 : (2 * A) ^ 2 + (2 * B) ^ 2 = 2 * (X ^ 4 + 1) := by
      rw [hA2, hB2]
      have hX2ge : 1 ≤ X ^ 2 := by nlinarith
      zify [hX2ge]
      ring
    nlinarith [h1, heq]
  have hdiff : B ^ 2 + X ^ 2 = A ^ 2 := by
    have h1 : (2 * B) ^ 2 + 4 * X ^ 2 = (2 * A) ^ 2 := by
      rw [hA2, hB2]
      have hX2ge : 1 ≤ X ^ 2 := by nlinarith
      zify [hX2ge]
      ring
    nlinarith [h1]
  have h4 : A ^ 4 = B ^ 4 + (X * u) ^ 2 := by
    zify at hsum hdiff ⊢
    linear_combination (A ^ 2 + B ^ 2) * (-hdiff) + X ^ 2 * hsum
  exact fermat_diff_fourth A B (X * u) hAodd hBeven hBpos (mul_pos (by omega) hupos) hcopAB h4

set_option maxHeartbeats 5000000 in
private theorem fourth_only {p u v : ℕ} (hp : 1 < p) (h2 : p ^ 2 + 1 = 2 * u ^ 2)
    (h1 : p + 1 = 2 * v ^ 2) : p = 7 := by
  let pell2 : ℕ → ℕ × ℕ := Nat.rec (motive := fun _ => ℕ × ℕ) (1, 0)
    (fun _ a => (a.1 + 2 * a.2, a.1 + a.2))
  let Q2 (n : ℕ) : ℕ := (pell2 n).1
  let P2 (n : ℕ) : ℕ := (pell2 n).2
  have pell2_norm (n : ℕ) :
      ((Q2 n : ℤ) ^ 2 - 2 * (P2 n : ℤ) ^ 2) = (-1 : ℤ) ^ n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change ((Q2 n + 2 * P2 n : ℕ) : ℤ) ^ 2 - 2 * ((Q2 n + P2 n : ℕ) : ℤ) ^ 2 = (-1) ^ (n + 1)
      push_cast
      rw [pow_succ]
      linear_combination -ih
  have Q2_odd (n : ℕ) : Q2 n % 2 = 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (Q2 n + 2 * P2 n) % 2 = 1
      omega
  have P2_parity (n : ℕ) : P2 n % 2 = n % 2 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (Q2 n + P2 n) % 2 = (n + 1) % 2
      have := Q2_odd n
      omega
  have coprime_Q2_P2 (n : ℕ) : Nat.Coprime (Q2 n) (P2 n) := by
    by_contra h
    obtain ⟨p, hp, dq, dp⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have h1 : (p : ℤ) ∣ (-1 : ℤ) ^ n := by
      rw [← pell2_norm n]
      have dq' : (p : ℤ) ∣ (Q2 n : ℤ) := Int.natCast_dvd_natCast.mpr dq
      have dp' : (p : ℤ) ∣ (P2 n : ℤ) := Int.natCast_dvd_natCast.mpr dp
      exact dvd_sub (dvd_pow dq' (by decide)) (dvd_mul_of_dvd_right (dvd_pow dp' (by decide)) 2)
    have h2 : p ∣ 1 := by
      have := Int.natAbs_dvd_natAbs.mpr h1
      simpa using this
    exact hp.ne_one (Nat.dvd_one.mp h2)
  have coprime_Q2_succ (n : ℕ) : Nat.Coprime (Q2 n) (Q2 (n + 1)) := by
    by_contra h
    obtain ⟨p, hp, dq0, dq1⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have h2p : p ∣ 2 * P2 n := by
      change p ∣ Q2 n + 2 * P2 n at dq1
      exact (Nat.dvd_add_right dq0).mp dq1
    have hp2 : p ≠ 2 := by
      intro he; subst he
      have := Q2_odd n
      obtain ⟨k, hk⟩ := dq0
      omega
    have dp : p ∣ P2 n := (hp.dvd_mul.mp h2p).resolve_left fun h2 =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    exact hp.ne_one (Nat.dvd_one.mp ((coprime_Q2_P2 n).gcd_eq_one ▸ Nat.dvd_gcd dq0 dp))
  have coprime_P2_succ (n : ℕ) : Nat.Coprime (P2 n) (P2 (n + 1)) := by
    by_contra h
    obtain ⟨p, hp, dp0, dp1⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have dq : p ∣ Q2 n := by
      change p ∣ Q2 n + P2 n at dp1
      exact (Nat.dvd_add_left dp0).mp dp1
    exact hp.ne_one (Nat.dvd_one.mp ((coprime_Q2_P2 n).gcd_eq_one ▸ Nat.dvd_gcd dq dp0))
  have pell2_add (m k : ℕ) :
      Q2 (m + k) = Q2 m * Q2 k + 2 * P2 m * P2 k ∧
      P2 (m + k) = P2 m * Q2 k + Q2 m * P2 k := by
    induction k with
    | zero => simp [Q2, P2, pell2]
    | succ k ih =>
      rw [← Nat.add_assoc]
      change Q2 (m + k) + 2 * P2 (m + k) = Q2 m * (Q2 k + 2 * P2 k) + 2 * P2 m * (Q2 k + P2 k) ∧
        Q2 (m + k) + P2 (m + k) = P2 m * (Q2 k + 2 * P2 k) + Q2 m * (Q2 k + P2 k)
      rw [ih.1, ih.2]
      constructor <;> ring
  have pell2_two_mul_add_one (n : ℕ) :
      (Q2 (2 * n + 1) : ℤ) + (-1 : ℤ) ^ n = 2 * (Q2 n : ℤ) * (Q2 (n + 1) : ℤ) ∧
      (Q2 (2 * n + 1) : ℤ) - (-1 : ℤ) ^ n = 4 * (P2 n : ℤ) * (P2 (n + 1) : ℤ) := by
    have hadd := (pell2_add n (n + 1)).1
    rw [show n + (n + 1) = 2 * n + 1 by omega] at hadd
    have hnorm := pell2_norm n
    have h1 : (Q2 n : ℤ) * (Q2 (n + 1) : ℤ) - 2 * (P2 n : ℤ) * (P2 (n + 1) : ℤ) = (-1 : ℤ) ^ n := by
      change (Q2 n : ℤ) * ((Q2 n + 2 * P2 n : ℕ) : ℤ) - 2 * (P2 n : ℤ) * ((Q2 n + P2 n : ℕ) : ℤ) = _
      push_cast
      linear_combination hnorm
    have haddZ : (Q2 (2 * n + 1) : ℤ) = (Q2 n : ℤ) * (Q2 (n + 1) : ℤ) + 2 * (P2 n : ℤ) * (P2 (n + 1) : ℤ) := by
      exact_mod_cast hadd
    constructor <;> linarith
  have pell2_neg_classified :
      ∀ B u : ℕ, B ^ 2 + 1 = 2 * u ^ 2 → ∃ n : ℕ, B = Q2 (2 * n + 1) ∧ u = P2 (2 * n + 1) := by
    intro B
    induction B using Nat.strong_induction_on with
    | _ B ih =>
      intro u heq
      have hBpos : 0 < B := by
        by_contra! h0
        have hB0 : B = 0 := by omega
        rw [hB0] at heq
        omega
      by_cases hB1 : B = 1
      · subst hB1
        have hu1 : u = 1 := by nlinarith
        exact ⟨0, rfl, hu1⟩
      · have hBodd : B % 2 = 1 := by
          have : B ^ 2 % 2 = 1 := by omega
          rcases Nat.mod_two_eq_zero_or_one B with h | h
          · have : B ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, h]
            omega
          · exact h
        have hB3 : 3 ≤ B := by omega
        have hB2u : B < 2 * u := by nlinarith
        have h2B3u : 2 * B < 3 * u := by nlinarith
        have h4u3B : 4 * u < 3 * B := by nlinarith
        let B' := 3 * B - 4 * u
        let u' := 3 * u - 2 * B
        have heq' : B' ^ 2 + 1 = 2 * u' ^ 2 := by
          dsimp only [B', u']
          zify [h4u3B.le, h2B3u.le] at heq ⊢
          linear_combination heq
        have hBlt : B' < B := by dsimp [B']; omega
        obtain ⟨n, hBn, hun⟩ := ih B' hBlt u' heq'
        refine ⟨n + 1, ?_, ?_⟩
        · have hstep : Q2 (2 * (n + 1) + 1) = 3 * Q2 (2 * n + 1) + 4 * P2 (2 * n + 1) := by
            rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, (pell2_add (2 * n + 1) 2).1]
            have hq2 : Q2 2 = 3 := rfl
            have hp2 : P2 2 = 2 := rfl
            rw [hq2, hp2]; ring
          rw [hstep, ← hBn, ← hun]
          dsimp [B', u']
          omega
        · have hstep : P2 (2 * (n + 1) + 1) = 2 * Q2 (2 * n + 1) + 3 * P2 (2 * n + 1) := by
            rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, (pell2_add (2 * n + 1) 2).2]
            have hq2 : Q2 2 = 3 := rfl
            have hp2 : P2 2 = 2 := rfl
            rw [hq2, hp2]; ring
          rw [hstep, ← hBn, ← hun]
          dsimp [B', u']
          omega
  have Q2_sq_even_zero {m r : ℕ} (heven : Even m) (hsq : Q2 m = r ^ 2) : m = 0 := by
    have hnorm : (r : ℤ) ^ 4 - 2 * (P2 m : ℤ) ^ 2 = 1 := by
      have hn := pell2_norm m
      rw [heven.neg_one_pow, hsq] at hn
      push_cast at hn
      linarith
    have hrodd : r % 2 = 1 := by
      have : r ^ 2 % 2 = 1 := hsq ▸ Q2_odd m
      rcases Nat.mod_two_eq_zero_or_one r with h | h
      · have : r ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, h]
        omega
      · exact h
    have hr2mod : r ^ 2 % 4 = 1 := by
      obtain ⟨k, hk⟩ : ∃ k, r = 2 * k + 1 := ⟨r / 2, by omega⟩
      rw [hk, show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring]; omega
    have hP2even : P2 m % 2 = 0 := by
      rw [P2_parity]
      obtain ⟨t, rfl⟩ := heven
      omega
    let w := P2 m / 2
    have hPw : P2 m = 2 * w := by omega
    let A := (r ^ 2 - 1) / 4
    let B := (r ^ 2 + 1) / 2
    have hA4 : 4 * A = r ^ 2 - 1 := by dsimp [A]; omega
    have hB2 : 2 * B = r ^ 2 + 1 := by dsimp [B]; omega
    have hAB : A * B = w ^ 2 := by
      have h1 : (4 * A) * (2 * B) = 8 * w ^ 2 := by
        rw [hA4, hB2]
        have hr1 : 1 ≤ r ^ 2 := by nlinarith
        zify [hr1] at hnorm hPw ⊢
        nlinarith
      linarith
    have hcopAB : Nat.Coprime A B := by
      have h2AB : 1 + A * 2 = B := by omega
      rw [← h2AB]
      exact (Nat.coprime_add_mul_left_right A 1 2).mpr (Nat.coprime_one_right A)
    obtain ⟨⟨c, hc⟩, _⟩ := exists_sq_of_mul_eq_sq hcopAB hAB
    have hr2c : r ^ 2 = (2 * c) ^ 2 + 1 := by
      have hr1 : 1 ≤ r ^ 2 := by nlinarith
      rw [hc] at hA4
      rw [show (2 * c) ^ 2 = 4 * c ^ 2 by ring]
      omega
    have hc0 : c = 0 := by
      by_contra hcne
      have hc1 : 1 ≤ c := by omega
      have : (2 * c) ^ 2 < r ^ 2 := by omega
      have hlt : 2 * c < r := by nlinarith
      have hle : 2 * c + 1 ≤ r := by omega
      nlinarith
    have hr1 : r = 1 := by rw [hc0] at hr2c; nlinarith
    have hP0 : P2 m = 0 := by
      rw [hr1] at hnorm
      norm_num at hnorm
      exact hnorm
    cases m with
    | zero => rfl
    | succ k =>
      exfalso
      have hQpos : 0 < Q2 k := by
        have := Q2_odd k
        omega
      change Q2 k + P2 k = 0 at hP0
      omega
  have Q2_strict_mono_from_one : ∀ t : ℕ, 1 < t → 1 < Q2 t := by
    intro t ht
    induction t with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => omega
      | succ j =>
        cases j with
        | zero => exact (by decide : 1 < 3)
        | succ i =>
          have h1 := ih (by omega)
          change 1 < Q2 (i + 1 + 1) + 2 * P2 (i + 1 + 1)
          omega
  obtain ⟨n, hBn, _⟩ := pell2_neg_classified p u h2
  rcases Nat.even_or_odd n with heven | hodd
  · have hid := (pell2_two_mul_add_one n).1
    rw [heven.neg_one_pow, ← hBn] at hid
    have hmul : Q2 n * Q2 (n + 1) = v ^ 2 := by
      have h2Z : (p : ℤ) + 1 = 2 * (v : ℤ) ^ 2 := by exact_mod_cast h1
      have : (Q2 n : ℤ) * Q2 (n + 1) = v ^ 2 := by linarith
      exact_mod_cast this
    obtain ⟨⟨r, hr⟩, _⟩ := exists_sq_of_mul_eq_sq (coprime_Q2_succ n) hmul
    have hn0 : n = 0 := Q2_sq_even_zero heven hr
    rw [hn0] at hBn
    change p = 1 at hBn
    omega
  · have hid := (pell2_two_mul_add_one n).2
    rw [hodd.neg_one_pow, ← hBn] at hid
    have hv2 : P2 n * (2 * P2 (n + 1)) = v ^ 2 := by
      have h2Z : (p : ℤ) + 1 = 2 * (v : ℤ) ^ 2 := by exact_mod_cast h1
      have : (P2 n : ℤ) * (2 * P2 (n + 1)) = v ^ 2 := by linarith
      exact_mod_cast this
    have hP2n_odd : P2 n % 2 = 1 := by
      rw [P2_parity]
      obtain ⟨t, rfl⟩ := hodd
      omega
    have hcop_2 : Nat.Coprime (P2 n) (2 * P2 (n + 1)) := by
      have h2p : Nat.Coprime (P2 n) 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
      exact h2p.mul_right (coprime_P2_succ n)
    obtain ⟨_, ⟨s2, hs2⟩⟩ := exists_sq_of_mul_eq_sq hcop_2 hv2
    have hs2even : s2 % 2 = 0 := by
      have : s2 ^ 2 % 2 = 0 := by omega
      rcases Nat.mod_two_eq_zero_or_one s2 with h | h
      · exact h
      · have : s2 ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, h]
        omega
    let s := s2 / 2
    have hPn1 : P2 (n + 1) = 2 * s ^ 2 := by
      have : s2 = 2 * s := by omega
      rw [this] at hs2
      linarith
    obtain ⟨t, ht⟩ : ∃ t, n + 1 = 2 * t := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k + 1, by omega⟩
    have htpos : 0 < t := by omega
    have hP2t : P2 (2 * t) = 2 * P2 t * Q2 t := by
      rw [two_mul, (pell2_add t t).2]
      ring
    rw [ht, hP2t] at hPn1
    have hPQ : P2 t * Q2 t = s ^ 2 := by linarith
    obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := exists_sq_of_mul_eq_sq (coprime_Q2_P2 t).symm hPQ
    rcases Nat.even_or_odd t with hteven | htodd
    · have ht0 := Q2_sq_even_zero hteven hc
      omega
    · have hnorm := pell2_norm t
      rw [htodd.neg_one_pow, ha, hc] at hnorm
      push_cast at hnorm
      have hc4 : c ^ 4 + 1 = 2 * (a ^ 2) ^ 2 := by
        have : (c : ℤ) ^ 4 + 1 = 2 * ((a ^ 2 : ℕ) : ℤ) ^ 2 := by push_cast; linarith
        exact_mod_cast this
      have hcodd : c % 2 = 1 := by
        have : c ^ 2 % 2 = 1 := hc ▸ Q2_odd t
        rcases Nat.mod_two_eq_zero_or_one c with h | h
        · have : c ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, h]
          omega
        · exact h
      have hc1 : c = 1 := by
        by_contra hcne
        exact no_fourth_plus_one_eq_two_sq (by omega) hcodd hc4
      have hQt1 : Q2 t = 1 := by rw [hc, hc1]; norm_num
      have ht1 : t = 1 := by
        by_contra htne
        have := Q2_strict_mono_from_one t (by omega)
        omega
      have hn1 : n = 1 := by omega
      rw [hn1] at hBn
      exact hBn

set_option maxHeartbeats 5000000 in
private theorem odd_length_impossible {p k y : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k)
    (he : (∑ i ∈ range (2*k+1), p^i) = y^2) : False := by
  let pellB (b : ℕ) : ℕ → ℕ × ℕ := Nat.rec (motive := fun _ => ℕ × ℕ) (1, 1)
    (fun _ w => ((2 * b - 1) * w.1 + 2 * (b - 1) * w.2,
                 2 * b * w.1 + (2 * b - 1) * w.2))
  let XB (b j : ℕ) : ℕ := (pellB b j).1
  let YB (b j : ℕ) : ℕ := (pellB b j).2
  -- Descend the generalized Pell equation to the initial pair.
  have pellB_classified {b : ℕ} (hb : 1 < b) :
      ∀ X Y : ℕ, b * X ^ 2 = (b - 1) * Y ^ 2 + 1 → ∃ j : ℕ, X = XB b j ∧ Y = YB b j := by
    intro X
    induction X using Nat.strong_induction_on with
    | _ X ih =>
      intro Y heq
      have hXpos : 0 < X := by
        by_contra! h0
        have hX0 : X = 0 := by omega
        rw [hX0] at heq
        omega
      by_cases hX1 : X = 1
      · subst hX1
        have hY1 : Y = 1 := by
          have : (b - 1) * Y ^ 2 = (b - 1) * 1 := by omega
          have hY2 : Y ^ 2 = 1 := Nat.eq_of_mul_eq_mul_left (by omega) this
          nlinarith
        exact ⟨0, rfl, hY1⟩
      · have hXgt : 1 < X := by omega
        have hXY : X < Y := by
          by_contra! hle
          have hsq : Y ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hle 2
          have hmul : (b - 1) * Y ^ 2 ≤ (b - 1) * X ^ 2 := Nat.mul_le_mul_left _ hsq
          zify [show 1 ≤ b by omega] at heq hmul hXgt ⊢
          nlinarith
        have hX'pos : 2 * (b - 1) * Y < (2 * b - 1) * X := by
          have hsq : (2 * (b - 1) * Y) ^ 2 < ((2 * b - 1) * X) ^ 2 := by
            zify [show 1 ≤ b by omega, show 1 ≤ 2 * b by omega] at heq ⊢
            nlinarith
          exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
        have hY'pos : 2 * b * X < (2 * b - 1) * Y := by
          by_contra! hle
          have h1 : ((2 * b - 1) * Y) ^ 2 ≤ (2 * b * X) ^ 2 := Nat.pow_le_pow_left hle 2
          have hY2 : Y ^ 2 ≤ 4 * b := by
            zify [show 1 ≤ b by omega, show 1 ≤ 2 * b by omega] at heq h1 ⊢
            have h4b : (4 * (b : ℤ)) * ((b : ℤ) * (X : ℤ) ^ 2) =
                (4 * (b : ℤ)) * (((b : ℤ) - 1) * (Y : ℤ) ^ 2 + 1) := congrArg _ heq
            linarith
          have hdiff : Y ^ 2 - 1 = b * (Y ^ 2 - X ^ 2) := by
            have hYX2 : X ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left hXY.le 2
            have hY1 : 1 ≤ Y ^ 2 := by nlinarith
            zify [hYX2, hY1, show 1 ≤ b by omega] at heq ⊢
            linarith
          have hgap : X ^ 2 + 4 ≤ Y ^ 2 := by nlinarith
          have hmul : b * 4 ≤ b * (Y ^ 2 - X ^ 2) := Nat.mul_le_mul_left _ (by omega)
          omega
        let X' := (2 * b - 1) * X - 2 * (b - 1) * Y
        let Y' := (2 * b - 1) * Y - 2 * b * X
        have hX'lt : X' < X := by
          dsimp [X']
          zify [hX'pos.le, show 1 ≤ b by omega, show 1 ≤ 2 * b by omega]
          nlinarith
        have heq' : b * X' ^ 2 = (b - 1) * Y' ^ 2 + 1 := by
          dsimp [X', Y']
          zify [hX'pos.le, hY'pos.le, show 1 ≤ b by omega, show 1 ≤ 2 * b by omega] at heq ⊢
          linear_combination heq
        obtain ⟨j, hXj, hYj⟩ := ih X' hX'lt Y' heq'
        refine ⟨j + 1, ?_, ?_⟩
        · change X = (2 * b - 1) * XB b j + 2 * (b - 1) * YB b j
          rw [← hXj, ← hYj]
          dsimp [X', Y']
          zify [hX'pos.le, hY'pos.le, show 1 ≤ b by omega, show 1 ≤ 2 * b by omega]
          ring
        · change Y = 2 * b * XB b j + (2 * b - 1) * YB b j
          rw [← hXj, ← hYj]
          dsimp [X', Y']
          zify [hX'pos.le, hY'pos.le, show 1 ≤ b by omega, show 1 ≤ 2 * b by omega]
          ring

  have real_binom_split (r : ℕ) (u v : ℝ) :
      (∑ s ∈ range (r + 1), ((2 * r + 1).choose (2 * s + 1) : ℝ) * u ^ (2 * s + 1) * v ^ (2 * r - 2 * s)) =
        ((u + v) ^ (2 * r + 1) + (u - v) ^ (2 * r + 1)) / 2 := by
    have hsplit : ∀ m (f : ℕ → ℝ), ∑ k ∈ range (2 * m + 2), f k =
        (∑ s ∈ range (m + 1), f (2 * s)) + ∑ s ∈ range (m + 1), f (2 * s + 1) := by
      intro m f
      induction m with
      | zero => simp [Finset.sum_range_succ]
      | succ k ih =>
        rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ (f := fun s => f (2 * s)) (k + 1),
          Finset.sum_range_succ (f := fun s => f (2 * s + 1)) (k + 1),
          show 2 * (k + 1) = 2 * k + 2 by omega,
          show 2 * k + 2 + 1 = 2 * k + 3 by omega]
        ring
    have hadd := add_pow u v (2 * r + 1)
    have hsub : (u - v) ^ (2 * r + 1) =
        ∑ k ∈ range (2 * r + 2), u ^ k * (-v) ^ (2 * r + 1 - k) * ((2 * r + 1).choose k : ℝ) := by
      simpa [sub_eq_add_neg] using add_pow u (-v) (2 * r + 1)
    have h1 := hsplit r (fun k => u ^ k * v ^ (2 * r + 1 - k) * ((2 * r + 1).choose k : ℝ))
    have h2 := hsplit r (fun k => u ^ k * (-v) ^ (2 * r + 1 - k) * ((2 * r + 1).choose k : ℝ))
    have hev : ∀ s ∈ range (r + 1),
        u ^ (2 * s) * (-v) ^ (2 * r + 1 - 2 * s) * ((2 * r + 1).choose (2 * s) : ℝ) =
        -(u ^ (2 * s) * v ^ (2 * r + 1 - 2 * s) * ((2 * r + 1).choose (2 * s) : ℝ)) := by
      intro s hs
      have hsle : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [neg_pow, show 2 * r + 1 - 2 * s = 2 * (r - s) + 1 by omega, Odd.neg_one_pow ⟨r - s, rfl⟩]
      ring
    have hodd : ∀ s ∈ range (r + 1),
        u ^ (2 * s + 1) * (-v) ^ (2 * r + 1 - (2 * s + 1)) * ((2 * r + 1).choose (2 * s + 1) : ℝ) =
        u ^ (2 * s + 1) * v ^ (2 * r + 1 - (2 * s + 1)) * ((2 * r + 1).choose (2 * s + 1) : ℝ) := by
      intro s hs
      have hsle : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [neg_pow, show 2 * r + 1 - (2 * s + 1) = 2 * (r - s) by omega, Even.neg_one_pow ⟨r - s, by ring⟩]
      ring
    rw [Finset.sum_congr rfl hev, Finset.sum_neg_distrib, Finset.sum_congr rfl hodd] at h2
    have heq1 : ∑ s ∈ range (r + 1), ((2 * r + 1).choose (2 * s + 1) : ℝ) * u ^ (2 * s + 1) * v ^ (2 * r - 2 * s) =
        ∑ s ∈ range (r + 1), u ^ (2 * s + 1) * v ^ (2 * r + 1 - (2 * s + 1)) * ((2 * r + 1).choose (2 * s + 1) : ℝ) := by
      apply Finset.sum_congr rfl; intro s _; rw [show 2 * r + 1 - (2 * s + 1) = 2 * r - 2 * s by omega]; ring
    linarith only [hadd, hsub, h1, h2, heq1]
  have hp1 := hp.one_lt
  have hpell : p * (p ^ k) ^ 2 = (p - 1) * y ^ 2 + 1 := by
    have hid : (∑ i ∈ range (2 * k + 1), p ^ i) * (p - 1) + 1 = p ^ (2 * k + 1) := by
      simpa only [show p - 1 + 1 = p by omega] using geom_sum_mul_add (p - 1) (2 * k + 1)
    rw [he] at hid
    rw [← pow_mul, mul_comm k 2, ← pow_succ', ← hid, mul_comm (y ^ 2)]
  obtain ⟨j, hXj, _⟩ := pellB_classified hp1 (p ^ k) y hpell
  have hjpos : 0 < j := by
    by_contra! h0
    rw [show j = 0 by omega] at hXj
    change p ^ k = 1 at hXj
    exact (one_lt_pow₀ hp1 hk.ne').ne' hXj
  -- Express the first coordinate by the odd part of a binomial expansion.
  let u := Real.sqrt (p : ℝ)
  let v := Real.sqrt ((p - 1 : ℕ) : ℝ)
  have hu : u ^ 2 = (p : ℝ) := Real.sq_sqrt (by positivity)
  have hv : v ^ 2 = ((p - 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hclosed (z : ℝ) (hz : z ^ 2 = ((p - 1 : ℕ) : ℝ)) (r : ℕ) :
      (u + z) ^ (2 * r + 1) = (XB p r : ℝ) * u + (YB p r : ℝ) * z := by
    induction r with
    | zero =>
      change (u + z) ^ 1 = ((1 : ℕ) : ℝ) * u + ((1 : ℕ) : ℝ) * z
      simp
    | succ r ih =>
      have hsq : (u + z) ^ 2 = ((2 * p - 1 : ℕ) : ℝ) + 2 * u * z := by
        push_cast [show 1 ≤ p by omega, show 1 ≤ 2 * p by omega] at hz ⊢
        linarith only [hu, hz]
      rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, pow_add, ih, hsq]
      change _ = (((2 * p - 1) * XB p r + 2 * (p - 1) * YB p r : ℕ) : ℝ) * u +
        ((2 * p * XB p r + (2 * p - 1) * YB p r : ℕ) : ℝ) * z
      push_cast
      linear_combination 2 * (XB p r : ℝ) * z * hu + 2 * (YB p r : ℝ) * u * hz
  have hXeq : XB p j = ∑ s ∈ range (j + 1),
      (2 * j + 1).choose (2 * s + 1) * p ^ s * (p - 1) ^ (j - s) := by
    have hupos : 0 < u := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
    apply Nat.cast_injective (R := ℝ)
    apply mul_right_cancel₀ hupos.ne'
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Eq.trans ?_ (Eq.symm (Finset.sum_congr rfl ?_ : _ =
      ∑ s ∈ range (j + 1), ((2 * j + 1).choose (2 * s + 1) : ℝ) * u ^ (2 * s + 1) * v ^ (2 * j - 2 * s)))
    · rw [real_binom_split, sub_eq_add_neg, hclosed v hv, hclosed (-v) (by rw [neg_sq, hv])]
      ring
    · intro s hs
      have hsle : s ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      push_cast
      rw [pow_succ u, pow_mul u, hu, show 2 * j - 2 * s = 2 * (j - s) by omega, pow_mul v, hv]
      ring
  have hbound (s : ℕ) (hs : 0 < s) : 2 * s + 1 < p ^ s := by
    have h : 4 * s + 1 ≤ 5 ^ s := by
      clear hs
      induction s with
      | zero => decide
      | succ s ih => rw [pow_succ]; omega
    have hle := Nat.pow_le_pow_left hp5 s
    omega
  have hge (r : ℕ) : p ^ r ≤ XB p r := by
    induction r with
    | zero => exact le_refl 1
    | succ r ih =>
      change p ^ (r + 1) ≤ (2 * p - 1) * XB p r + 2 * (p - 1) * YB p r
      rw [pow_succ']
      exact le_trans (Nat.mul_le_mul (by omega) ih) (Nat.le_add_right _ _)
  -- All terms after the first have strictly larger p-adic valuation.
  have : Fact p.Prime := ⟨hp⟩
  let a := padicValNat p (2 * j + 1)
  have hak : a < k := by
    by_contra! hle
    have hd : p ^ k ∣ 2 * j + 1 := (padicValNat_dvd_iff_le (by omega)).mpr hle
    have := Nat.le_of_dvd (by omega) hd
    have := hge j
    have := hbound j hjpos
    omega
  have hdiv : p ^ (a + 1) ∣ XB p j := hXj ▸ Nat.pow_dvd_pow p hak
  rw [hXeq, Finset.sum_range_succ'] at hdiv
  have htail : p ^ (a + 1) ∣ ∑ t ∈ range j,
      (2 * j + 1).choose (2 * (t + 1) + 1) * p ^ (t + 1) * (p - 1) ^ (j - (t + 1)) := by
    apply Finset.dvd_sum
    intro t ht
    let s := t + 1
    have hs : 0 < s := Nat.succ_pos _
    have hsj : s ≤ j := Finset.mem_range.mp ht
    have hlt : padicValNat p (2 * s + 1) < s := by
      by_contra! hle
      have hd : p ^ s ∣ 2 * s + 1 := (padicValNat_dvd_iff_le (by omega)).mpr hle
      exact (hbound s hs).not_ge (Nat.le_of_dvd (by omega) hd)
    have hmul : (2 * s + 1) * (2 * j + 1).choose (2 * s + 1) =
        (2 * j + 1) * (2 * j).choose (2 * s) := by
      linarith only [Nat.add_one_mul_choose_eq (2 * j) (2 * s)]
    have hd : p ^ a ∣ (2 * s + 1) * (2 * j + 1).choose (2 * s + 1) := by
      rw [hmul]
      exact dvd_mul_of_dvd_left pow_padicValNat_dvd _
    have hpos : 0 < (2 * j + 1).choose (2 * s + 1) := Nat.choose_pos (by omega)
    have hle := (padicValNat_dvd_iff_le (by positivity)).mp hd
    rw [padicValNat.mul (by omega) hpos.ne'] at hle
    apply dvd_mul_of_dvd_left
    refine dvd_trans (Nat.pow_dvd_pow p (show a + 1 ≤
      padicValNat p ((2 * j + 1).choose (2 * s + 1)) + s by omega)) ?_
    rw [pow_add]
    exact mul_dvd_mul pow_padicValNat_dvd (dvd_refl _)
  have hhead := (Nat.dvd_add_right htail).mp hdiv
  simp only [mul_zero, zero_add, Nat.choose_one_right, pow_zero, mul_one, Nat.sub_zero] at hhead
  have hcop : Nat.Coprime (p ^ (a + 1)) ((p - 1) ^ j) :=
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).pow_right j).pow_left _
  have hbad := (padicValNat_dvd_iff_le (by omega : 2 * j + 1 ≠ 0)).mp
    (hcop.dvd_of_dvd_mul_right hhead)
  omega

private lemma odd_sigma_square (k : ℕ) (hk : Odd k) (hs : Odd (sigma 1 k)) : IsSquare k := by
  induction k using Nat.recOnPosPrimePosCoprime with
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨1, by simp⟩
  | prime_pow p n hp hn =>
    have hpo := (Nat.odd_pow_iff hn.ne').mp hk
    rw [sigma_one_apply_prime_pow hp, Finset.odd_sum_iff_odd_card_odd,
      Finset.filter_eq_self.mpr (fun i _ => hpo.pow), Finset.card_range, Nat.odd_iff] at hs
    have he : Even n := Nat.even_iff.mpr (by omega)
    exact he.isSquare_pow p
  | coprime a b _ _ hab ha hb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab, Nat.odd_mul] at hs
    rw [Nat.odd_mul] at hk
    exact (ha hk.1 hs.1).mul (hb hk.2 hs.2)

private lemma sigma_strip {a b : ℕ} (ha : 0 < a) (hc : ∀ r : ℕ, r.Prime → r ∣ a → r ∣ b → r = 2)
    (h : Odd (sigma 1 (a*b))) : Odd (sigma 1 a) := by
  obtain ⟨e,t,ht,rfl⟩ := Nat.exists_eq_two_pow_mul_odd ha.ne'
  have hco : t.Coprime b := by
    apply Nat.coprime_of_dvd
    intro r hr hd hb
    have he := hc _ hr (dvd_mul_of_dvd_right hd _) hb
    subst r
    exact (Nat.not_even_iff_odd.mpr ht) (even_iff_two_dvd.mpr hd)
  rw [mul_comm (2^e),mul_assoc, isMultiplicative_sigma.map_mul_of_coprime
    ((ht.coprime_two_right.pow_right e).mul_right hco), Nat.odd_mul] at h
  rw [isMultiplicative_sigma.map_mul_of_coprime (ht.coprime_two_left.pow_left e),Nat.odd_mul]
  refine ⟨?_,h.1⟩
  rw [sigma_one_apply_prime_pow Nat.prime_two,Nat.odd_iff]
  have := geom_sum_mul_add (1:ℕ) (e+1)
  simp only [one_add_one_eq_two, mul_one,pow_succ] at this
  omega

private lemma sum_double (p n : ℕ) :
    (∑ i ∈ range (2*n), p^i) = (∑ i ∈ range n, p^i) * (p^n+1) := by
  rw [two_mul, sum_range_add, mul_add,mul_one,mul_comm _ (p^n),mul_sum]
  simp only [pow_add,add_comm]

private lemma sigma_halves {p n : ℕ} (hp : 1 < p) (hn : 0 < n)
    (h : Odd (sigma 1 (∑ i ∈ range (2*n), p^i))) :
    Odd (sigma 1 (∑ i ∈ range n, p^i)) ∧ Odd (sigma 1 (p^n+1)) := by
  rw [sum_double] at h
  have hc (r : ℕ) (hr : r.Prime) (ha : r ∣ ∑ i ∈ range n, p^i) (hb : r ∣ p^n+1) : r = 2 := by
    have hid : (∑ i ∈ range n, p^i)*(p-1)+1 = p^n := by
      simpa only [show p-1+1 = p by omega] using geom_sum_mul_add (p-1) n
    rw [← hid, add_assoc] at hb
    exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp ((Nat.dvd_add_right (dvd_mul_of_dvd_left ha _)).mp hb)
  constructor
  · exact sigma_strip (Finset.sum_pos (fun i _ => pow_pos (by omega) _) (Finset.nonempty_range_iff.mpr hn.ne')) hc h
  · rw [mul_comm] at h
    exact sigma_strip (by omega) (fun r hr hb ha => hc r hr ha hb) h

private lemma twice_square {n : ℕ} (hn : n%3 = 2) (hs : Odd (sigma 1 n)) :
    ∃ y : ℕ, n = 2*y^2 := by
  obtain ⟨a,t,ht,he⟩ := Nat.exists_eq_two_pow_mul_odd (show n ≠ 0 by omega)
  rw [he,isMultiplicative_sigma.map_mul_of_coprime (ht.coprime_two_left.pow_left a),Nat.odd_mul] at hs
  obtain ⟨x, hx⟩ := odd_sigma_square t ht hs.2
  rw [← sq] at hx
  have hoa : Odd a := by
    by_contra! heven
    obtain ⟨b,hb⟩ := Nat.not_odd_iff_even.mp heven
    rw [he,hx,hb,pow_add, ← sq, ← mul_pow] at hn
    have : ∀ z : ZMod 3, z^2 ≠ 2 := by decide
    apply this (↑((2:ℕ)^b*x))
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, hn]; rfl
  obtain ⟨b,hb⟩ := hoa
  exact ⟨2^b*x, by rw [he,hx,hb,pow_succ, two_mul, pow_add, mul_pow];ring⟩

private lemma length_two {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp3 : p%3 = 1)
    (hp7 : p ≠ 7) (hn : 1 < n) (hs : Odd (sigma 1 (∑ i ∈ range n, p^i)))
    (hodd : ∀ k y : ℕ, 0 < k → (∑ i ∈ range (2*k+1), p^i) ≠ y^2)
    (hfour : ∀ u v : ℕ, p^2+1=2*u^2 → p+1=2*v^2 → p=7) : n=2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with he|ho
    · obtain ⟨j,hj⟩ := he
      rw [hj, ← two_mul] at hs
      obtain ⟨ht,_⟩ := sigma_halves hp.one_lt (show 0 < j by omega) hs
      by_cases h : j = 1
      · omega
      have hj2 := ih j (by omega) (by omega) ht
      subst j
      have h2 := (sigma_halves hp.one_lt (by decide : 0 < 2) hs).2
      have h1 := (sigma_halves hp.one_lt (by decide : 0 < 1) ht).2
      rw [pow_one] at h1
      obtain ⟨u,hu⟩ := twice_square (show (p^2+1)%3 = 2 by rw [Nat.add_mod, Nat.pow_mod, hp3]) h2
      obtain ⟨v,hv⟩ := twice_square (by omega) h1
      exact (hp7 (hfour u v hu hv)).elim
    · have hr : Odd (∑ i ∈ range n, p^i) := by
        rw [Finset.odd_sum_iff_odd_card_odd,filter_eq_self.mpr (fun i _ => (hp.odd_of_ne_two (by omega)).pow),card_range]
        exact ho
      obtain ⟨y,hy⟩ := odd_sigma_square _ hr hs
      obtain ⟨k,hk⟩ := ho
      rw [hk,← sq] at hy
      exact (hodd k y (by omega) hy).elim

private theorem paired_sum (p e : ℕ) :
    (∑ i ∈ range (2*e+1+1), p^i) = (p+1) * ∑ j ∈ range (e+1), p^(2*j) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show 2*(e+1)+1+1 = (2*e+1+1)+1+1 by omega, sum_range_succ, sum_range_succ,
      ih, sum_range_succ (f := fun j => p^(2*j)) (e+1)]
    ring


/-- Recover the last prime by Euclidean division. The remainder is small enough
that the exponent is determined by a second division. -/
private lemma recover_largest {M m S r b : ℕ} (hM : Odd M) (hr : 2 ≤ r) (ho : Odd r) (hb : 2 ≤ b)
    (he : M*S*(∑ i ∈ range (b+1), r^i)+1 = (M+1)*m*r^b) :
    let D := (M+1)*m-M*S
    let h := (M+1)*m-D*r
    M*S < (M+1)*m ∧ 1 < D ∧ 0 < h ∧ h < D ∧
    (M+1)*m/D = r ∧ D-1 = h*(∑ i ∈ range b, r^i) ∧
    r^b = (D-1)/h*(r-1)+1 := by
  let B := (M+1)*m
  let A := M*S
  let T := ∑ i ∈ range b, r^i
  have hT : 1+r ≤ T := by
    have hw := sum_le_sum_of_subset (f := fun i => r^i) (range_mono hb)
    simpa [sum_range_succ,T] using hw
  have hg : T*(r-1)+1 = r^b := by
    simpa only [show r-1+1=r by omega] using geom_sum_mul_add (r-1) b
  have hg' : T*r+1 = r^b+T := by
    rw [Nat.mul_sub, mul_one] at hg
    have := Nat.mul_le_mul_left T (show 1 ≤ r by omega)
    omega
  change A*_+1 = B*r^b at he
  rw [sum_range_succ] at he
  have hAB : A < B := by
    by_contra! h
    have := Nat.mul_le_mul_right (r^b) h
    rw [mul_add] at he
    omega
  let D := B-A
  have eD : D+A=B := by unfold D;omega
  have eT : D*r*T+1+D = B*T+2 := by
    change A*(T+r^b)+1 = B*r^b at he
    nlinarith only [he,congrArg (D*·) hg',congrArg (·*r^b) eD,congrArg (·*T) eD]
  have hD : 1 < D := by
    by_contra! hd
    have eq : D = 1 := by omega
    rw [eq,one_mul] at eT
    have hbr : r=B := Nat.eq_of_mul_eq_mul_right (by omega : 0 < T) (by omega)
    have heven : Even r := hbr.symm ▸ (hM.add_one.mul_right m)
    exact Nat.not_even_iff_odd.mpr ho heven
  have hlt : D*r < B := by
    by_contra! h
    have := Nat.mul_le_mul_right T h
    omega
  let H := B-D*r
  have hH : H+D*r = B := by unfold H;omega
  have hx : D-1=H*T := by
    have h := congrArg (·*T) hH
    rw [add_mul] at h
    omega
  have hp : 0 < H := by omega
  have hsmall : H < D := by nlinarith only [hx, show 1 ≤ T by omega, hp, Nat.sub_add_cancel (show 1 ≤ D by omega)]
  refine ⟨hAB,hD,hp,hsmall,?_,hx,?_⟩
  · change B/D = r
    exact Nat.div_eq_of_lt_le (by nlinarith only [hlt]) (by nlinarith only [hH,hsmall])
  · change r^b = (D-1)/H*(r-1)+1
    rw [hx, Nat.mul_div_cancel_left _ hp, hg]

private lemma take_last {x : ℕ} (hx : 1 < x) (ho : Odd x) :
    ∃ t r b : ℕ, 0 < t ∧ Odd t ∧ r.Prime ∧ Odd r ∧ 2 ≤ b ∧ Even b ∧
      (t^2).Coprime (r^b) ∧ x^2=t^2*r^b ∧ (∀ p : ℕ, p.Prime → p ∣ t^2 → p+2 ≤ r) := by
  have hs := Nat.nonempty_primeFactors.mpr hx
  let r := x.primeFactors.max' hs
  have hr : r ∈ x.primeFactors := Finset.max'_mem _ hs
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have hrOdd := ho.of_dvd_nat hd
  let t := ordCompl[r] x
  let j := x.factorization r
  have ht : 0 < t := Nat.ordCompl_pos r (by omega)
  have hxt : t ∣ x := Nat.ordCompl_dvd x r
  have hco : t.Coprime r := (Nat.coprime_ordCompl hp hx.ne_zero).symm
  have hj : 0 < j := by
    by_contra! h
    have he : r^j*t=x := Nat.ordProj_mul_ordCompl_eq_self x r
    rw [show j=0 by omega,pow_zero,one_mul] at he
    exact hp.coprime_iff_not_dvd.mp hco.symm (he.symm ▸ hd)
  refine ⟨t,r,j*2,ht,ho.of_dvd_nat hxt,hp,hrOdd,by omega,by rw [Nat.even_iff];omega,
    (hco.pow_left _).pow_right _,?_,?_⟩
  · have he : r^j*t=x := Nat.ordProj_mul_ordCompl_eq_self x r
    rw [pow_mul,← mul_pow,mul_comm t,he]
  · intro p hpp hpt
    have hpt' := hpp.dvd_of_dvd_pow hpt
    have hpx := hpt'.trans hxt
    have hle : p ≤ r := le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hpp,hpx,by omega⟩)
    have hne : p ≠ r := by rintro rfl;exact hp.coprime_iff_not_dvd.mp hco.symm hpt'
    have hop := ho.of_dvd_nat hpx
    exact (show ∀ a b : ℕ, Odd a → Odd b → a ≤ b → a ≠ b → a+2 ≤ b from by
      intro a b oa ob hab hne; rw [Nat.odd_iff] at oa ob;omega) _ _ hop hrOdd hle hne

private lemma select_power {m M r : ℕ} (hm : 1 < m)
    (hr : ∀ p : ℕ, p.Prime → p ∣ m → p+2 ≤ r)
    (hAB : M*sigma 1 m < (M+1)*m)
    (hh : 0 < (M+1)*m - ((M+1)*m-M*sigma 1 m)*r)
    {a : ℕ} (ha : M+1=2^a) : Nat.log 2 (sigma 1 m / (sigma 1 m-m)) = a := by
  let S := sigma 1 m
  let s := S-m
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime hm.ne'
  have hd : p ∣ m := Nat.minFac_dvd m
  have hpr := hr p hp hd
  obtain ⟨u,hu⟩ := hd
  have hu0 : 0 < u := Nat.pos_of_dvd_of_pos (show u ∣ m from ⟨p,by rw [mul_comm,← hu]⟩) (by omega)
  have hus : u ≤ s := by
    have hlt : u < m := by rw [hu]; simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hu0
    have hmem := Nat.mem_properDivisors.mpr ⟨show u ∣ m from ⟨p,by rw [mul_comm,← hu]⟩,hlt⟩
    unfold s S
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,Nat.add_sub_cancel]
    exact single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hmem
  have hs : S = m+s := by unfold s at *;omega
  have sml : M*s < m := by change M*S < _ at hAB; nlinarith only [hAB,congrArg (M*·) hs]
  have hsr : m+2*s ≤ r*s := by
    nlinarith only [Nat.mul_le_mul_right s hpr, Nat.mul_le_mul_left p hus,hu]
  let D := (M+1)*m-M*S
  have hD : D+M*s = m := by
    have := Nat.sub_add_cancel hAB.le
    change ((M+1)*m-M*S)+M*S = _ at this
    unfold D
    nlinarith only [this,congrArg (M*·) hs]
  have hlarge : D < M*s := by
    by_contra! h
    have hlt : D*r < (M+1)*m := Nat.lt_of_sub_pos hh
    have hstep : M*s*r+D ≤ D*r+M*s := by
      have := hp.two_le
      nlinarith only [Nat.mul_le_mul_right (r-1) h, Nat.sub_add_cancel (show 1 ≤ r by omega),
        congrArg (D*·) (Nat.sub_add_cancel (show 1 ≤ r by omega)),
        congrArg (M*s*·) (Nat.sub_add_cancel (show 1 ≤ r by omega))]
    nlinarith only [hstep, Nat.mul_le_mul_left M hsr, hlt,hD]
  have hs0 : 0 < s := by omega
  change Nat.log 2 (S/s) = _
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [← ha,Nat.le_div_iff_mul_le hs0]; nlinarith only [hs,sml]
  · rw [pow_succ, ← ha,Nat.div_lt_iff_lt_mul hs0]; nlinarith only [hs,hD,hlarge,hs0]

/-- The reconstructed terminal block is a prime square. -/
def H1 : Prop := ∀ t : ℕ, 1 < t → Odd t →
  let m := t^2
  let S := sigma 1 m
  let A := 2 ^ Nat.log 2 (S / (S-m))
  let B := A*m
  let D := B-(A-1)*S
  let r := B/D
  let h := B-D*r
  let V := (D-1)/h*(r-1)+1
  4 ≤ A → 1 < D → 0 < h → h ∣ D-1 → r.Prime → Odd r →
    (∀ q : ℕ, q.Prime → q ∣ m → q+2 ≤ r) → (B/2*V-1).Prime → V ≠ r^2

/-- The reconstructed terminal block is a higher even power. -/
def H2 : Prop := ∀ t : ℕ, 1 < t → Odd t →
  let m := t^2
  let S := sigma 1 m
  let A := 2 ^ Nat.log 2 (S / (S-m))
  let B := A*m
  let D := B-(A-1)*S
  let r := B/D
  let h := B-D*r
  let V := (D-1)/h*(r-1)+1
  let b := Nat.log r V
  4 ≤ A → 1 < D → 0 < h → h ∣ D-1 → r.Prime → Odd r →
    (∀ q : ℕ, q.Prime → q ∣ m → q+2 ≤ r) → (B/2*V-1).Prime → 4 ≤ b → Even b → V ≠ r^b

lemma prime_partner (h1 : H1) (h2 : H2) {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (hn : ∀ a : ℕ, p+1 ≠ 2^a) (he : sigma 1 (p+1) = p+1+p) : False := by
  obtain ⟨a,u,hu,hpu⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero p)
  have ha : 0 < a := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero,one_mul] at hpu
    rw [← hpu,Nat.odd_iff] at hu
    rw [Nat.odd_iff] at ho;omega
  have hu1 : 1 < u := by
    rcases Nat.eq_zero_or_pos u with h|h
    · simp [h] at hpu
    by_contra! h'
    exact hn a (by rwa [show u=1 by omega,mul_one] at hpu)
  let M := sigma 1 (2^a)
  have hM : M+1=2^(a+1) := by
    unfold M
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    simpa using geom_sum_mul_add (1:ℕ) (a+1)
  have hMo : Odd M := by rw [Nat.odd_iff];rw [pow_succ] at hM;omega
  have h4 : 4 ≤ M+1 := hM.symm ▸ (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ a+1 by omega))
  have eq : M * sigma 1 u+1 = (M+1)*u := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime (hu.coprime_two_left.pow_left a), ← hpu,he,hM,pow_succ',mul_assoc,← hpu];omega
  have hodd : Odd (sigma 1 u) := by
    apply (Nat.odd_mul.mp (show Odd (M*sigma 1 u) by
      rw [Nat.odd_iff];rw [hM,pow_succ',mul_assoc] at eq;omega)).2
  obtain ⟨x,hx⟩ := odd_sigma_square u hu hodd
  have hxo := hu.of_dvd_nat (show x ∣ u from ⟨x,hx⟩)
  have hx1 : 1 < x := by nlinarith only [hx,hu1]
  rw [← sq] at hx
  obtain ⟨t,r,b,ht,hto,hr,hro,hb,hbe,hco,hx',hpr⟩ := take_last hx1 hxo
  rw [hx,hx',isMultiplicative_sigma.map_mul_of_coprime hco, sigma_one_apply_prime_pow hr,
    ← mul_assoc,← mul_assoc] at eq
  obtain ⟨hAB,hD,hh,_,hquo,hdiv,hv⟩ := recover_largest hMo hr.two_le hro hb eq
  have ht1 : 1 < t := by
    by_contra! h
    simp [show t=1 by omega] at hD
  have hl := select_power (one_lt_pow₀ ht1 (by decide : 2 ≠ 0)) hpr hAB hh hM
  have hp' : ((M+1)*t^2/2*r^b-1).Prime := by
    rw [hM,pow_succ',mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2),mul_assoc,← hx',← hx,← hpu]
    exact hp
  by_cases h : b=2
  · have test := h1 t ht1 hto
    dsimp only at test
    rw [hl,← hM,Nat.add_sub_cancel,hquo,← hv] at test
    exact test h4 hD hh ⟨_,hdiv⟩ hr hro hpr hp' (by rw [h])
  · have test := h2 t ht1 hto
    dsimp only at test
    rw [hl,← hM,Nat.add_sub_cancel,hquo,← hv,Nat.log_pow hr.one_lt] at test
    exact test h4 hD hh ⟨_,hdiv⟩ hr hro hpr hp' (by rw [Nat.even_iff] at hbe; omega) hbe rfl

theorem main : H1 → H2 → OMA.R_oeis_a072868_R1_H2_R2.H1 := by
  intro h1 h2 p e hp ho k _ hn h6 _ he
  have hp3 : p%3 = 1 := by
    have h3 : ¬3 ∣ p := by
      intro hd
      have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
      exact hn 2 (by rw [← heq]; decide)
    rw [Nat.odd_iff] at ho;omega
  have hp5 : 5 ≤ p := by have := hp.two_le;rw [Nat.odd_iff] at ho;omega
  have hp7 : p ≠ 7 := by rintro rfl;exact hn 3 rfl
  have hs : Odd (sigma 1 (∑ i ∈ range (2*e+1+1), p^i)) := by
    rw [paired_sum,he]
    exact (ho.add_one.mul_right _).add_odd ho.pow
  have hlen := length_two hp hp5 hp3 hp7 (by omega : 1 < 2*e+1+1) hs
    (fun _ _ hk heq => odd_length_impossible hp hp5 hk heq) (fun _ _ => fourth_only hp.one_lt)
  have he0 : e = 0 := by omega
  exact prime_partner h1 h2 hp ho hn (by simpa [k,he0] using he)

end OMA.R_oeis_a072868_R1_H2_R2_H1_R1

