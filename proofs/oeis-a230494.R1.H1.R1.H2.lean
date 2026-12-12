import OMAReductions.R_oeis_a230494_R1_H1_R1
import Mathlib
/-!
# The cubic prime-power step for OEIS A230494

For positive u, the only solution of v² + 6u² = 12u⁴ + 1 is (2,13).
The same descent gives x = 23 and y = 78 whenever 1 < x and x³ + 1 = 2y².

The host reduction and its factorization of the cubic are by @drobison00
(OMA #161711), following the parent reduction by @perturbedmuffin. For the
classical cubic classification see Zhu, Le and Togbé, Lemma 2.7,
https://doi.org/10.1017/S000497271200010X. Bennett and Skinner treat the
stronger general exponent problem, https://doi.org/10.4153/CJM-2004-002-2.

The Fermat descent in the next namespace is Daniel Veljjanoski's MIT-licensed
proof, via OMA's congruent-number reduction. Its application to x⁴+1=2y²
is also in @MMexicann's OMA #260286. The Pell argument uses Mathlib's
classification of positive solutions. The source conjecture is due to
Zhi-Wei Sun, https://oeis.org/A230494.
-/


/-
MIT License

Copyright (c) 2026 Daniel Veljjanoski

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
Source: https://github.com/veljjanoski/formal-conjectures-proofs/blob/11f00a9b53956ee79ae72574ff8348b1bdeb5ac2/FcProofs/CongruentNumberOne.lean
Reuse via https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/reductions/CongruentNumber.Tunnell_odd.R2.H1.R1.lean
-/
namespace CongruentNumberOneProof

/-- Descent step. From `y ≠ 0`, `x ^ 2 = m ^ 2 + n ^ 2` and `y ^ 2 = 2 * m * n` with `m` even,
`n` odd and `m`, `n` coprime, we get a solution of `R ^ 4 - S ^ 4 = v ^ 2` in nonzero integers
with `R ^ 2 < x ^ 2`. -/
theorem descent_step {x y m n : ℤ} (hy : y ≠ 0)
    (h1 : x ^ 2 = m ^ 2 + n ^ 2) (h2 : y ^ 2 = 2 * m * n) (hg : Int.gcd m n = 1)
    (hm : m % 2 = 0) (hn : n % 2 = 1) :
    ∃ R S v : ℤ, R ≠ 0 ∧ S ≠ 0 ∧ v ≠ 0 ∧ R ^ 4 - S ^ 4 = v ^ 2 ∧ R ^ 2 < x ^ 2 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = 2 * m' := ⟨m / 2, by omega⟩
  have hye : Even y := (Int.even_pow' two_ne_zero).mp ⟨2 * m' * n, by rw [h2]; ring⟩
  obtain ⟨y', rfl⟩ := hye
  have hy' : y' ≠ 0 := by
    rintro rfl
    exact hy (by simp)
  -- `m' * n` is a square and `m'`, `n` are coprime, so both are squares up to sign
  have h3 : m' * n = y' ^ 2 := by
    have : 4 * (m' * n) = 4 * y' ^ 2 := by linear_combination (-1 : ℤ) * h2
    linarith
  have hc : IsCoprime m' n := (Int.isCoprime_iff_gcd_eq_one.mpr hg).of_mul_left_right
  obtain ⟨u, hu⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc) h3
  obtain ⟨v, hv⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc.symm)
    (by rw [mul_comm]; exact h3)
  have hm2 : m' ^ 2 = u ^ 4 := by rcases hu with h | h <;> rw [h] <;> ring
  have hn2 : n ^ 2 = v ^ 4 := by rcases hv with h | h <;> rw [h] <;> ring
  have hy2 : y' ^ 2 ≠ 0 := pow_ne_zero 2 hy'
  have hm'0 : m' ≠ 0 := by
    rintro rfl
    exact hy2 (by rw [← h3]; ring)
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hy2 (by rw [← h3]; ring)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rcases hu with h | h <;> exact hm'0 (by rw [h]; ring)
  have hv0 : v ≠ 0 := by
    rintro rfl
    rcases hv with h | h <;> exact hn0 (by rw [h]; ring)
  have hv2odd : v ^ 2 % 2 = 1 := by rcases hv with h | h <;> omega
  -- `x ^ 2 = (2 * u ^ 2) ^ 2 + (v ^ 2) ^ 2` is a second primitive Pythagorean triple
  have hpt : PythagoreanTriple (2 * u ^ 2) (v ^ 2) x := by
    show 2 * u ^ 2 * (2 * u ^ 2) + v ^ 2 * v ^ 2 = x * x
    linear_combination (-1 : ℤ) * h1 - 4 * hm2 - hn2
  have hgcd2 : Int.gcd (2 * u ^ 2) (v ^ 2) = 1 := by
    have e1 : (2 * u ^ 2) ^ 2 = (2 * m') ^ 2 := by linear_combination (-4 : ℤ) * hm2
    have e2 : (v ^ 2) ^ 2 = n ^ 2 := by linear_combination (-1 : ℤ) * hn2
    have hc2 : IsCoprime ((2 * u ^ 2) ^ 2) ((v ^ 2) ^ 2) := by
      rw [e1, e2]
      exact (Int.isCoprime_iff_gcd_eq_one.mpr hg).pow
    exact Int.isCoprime_iff_gcd_eq_one.mp
      ((IsCoprime.pow_iff (by norm_num) (by norm_num)).mp hc2)
  obtain ⟨M, N, hcase, hxMN, hMN, -⟩ :=
    PythagoreanTriple.coprime_classification.mp ⟨hpt, hgcd2⟩
  rcases hcase with ⟨-, h⟩ | ⟨h21, h22⟩
  · exfalso
    have : v ^ 2 = 2 * (M * N) := by rw [h]; ring
    omega
  -- `M * N = u ^ 2` with `M`, `N` coprime, so both are squares up to sign
  have h4 : M * N = u ^ 2 := by linarith
  obtain ⟨R, hR⟩ := Int.sq_of_gcd_eq_one hMN h4
  obtain ⟨S, hS⟩ := Int.sq_of_gcd_eq_one (by rwa [Int.gcd_comm]) (by rw [mul_comm]; exact h4)
  have hM2 : M ^ 2 = R ^ 4 := by rcases hR with h | h <;> rw [h] <;> ring
  have hN2 : N ^ 2 = S ^ 4 := by rcases hS with h | h <;> rw [h] <;> ring
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  have hM0 : M ≠ 0 := by
    rintro rfl
    exact hu2 (by rw [← h4]; ring)
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact hu2 (by rw [← h4]; ring)
  have hR0 : R ≠ 0 := by
    rintro rfl
    rcases hR with h | h <;> exact hM0 (by rw [h]; ring)
  have hS0 : S ≠ 0 := by
    rintro rfl
    rcases hS with h | h <;> exact hN0 (by rw [h]; ring)
  refine ⟨R, S, v, hR0, hS0, hv0, by linear_combination (-1 : ℤ) * hM2 + hN2 - h22, ?_⟩
  -- size: `R ^ 2 ≤ R ^ 4 = M ^ 2 < M ^ 2 + N ^ 2 ≤ (M ^ 2 + N ^ 2) ^ 2 = x ^ 2`
  have hx2 : x ^ 2 = (M ^ 2 + N ^ 2) ^ 2 := by
    rcases hxMN with h | h
    · rw [h]
    · rw [h]
      ring
  have hR1 : 1 ≤ R ^ 2 := by
    have : 0 < R ^ 2 := by positivity
    omega
  have hN1 : 1 ≤ N ^ 2 := by
    have : 0 < N ^ 2 := by positivity
    omega
  have hR4 : R ^ 2 ≤ R ^ 4 := by nlinarith
  have ht : R ^ 2 + 1 ≤ M ^ 2 + N ^ 2 := by linarith
  have ht2 : M ^ 2 + N ^ 2 ≤ (M ^ 2 + N ^ 2) ^ 2 := by nlinarith
  linarith

/-- Strong induction on `|x|` for Fermat's right triangle theorem. -/
theorem fermat_right_triangle_aux : ∀ N : ℕ, ∀ x y z : ℤ, x.natAbs = N → x ≠ 0 → y ≠ 0 → z ≠ 0 →
    x ^ 4 - y ^ 4 ≠ z ^ 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro x y z hxN hx hy hz heq
    by_cases hg : Int.gcd x y = 1
    · -- Coprime case: `(z, y ^ 2, x ^ 2)` is a primitive Pythagorean triple.
      have hpt : PythagoreanTriple z (y ^ 2) (x ^ 2) := by
        show z * z + y ^ 2 * y ^ 2 = x ^ 2 * x ^ 2
        linear_combination (-1 : ℤ) * heq
      have hgz : Int.gcd z (y ^ 2) = 1 := by
        have hc : IsCoprime (x ^ 4) (y ^ 2) := (Int.isCoprime_iff_gcd_eq_one.mpr hg).pow
        have hc' : IsCoprime (x ^ 4 + y ^ 2 * (-(y ^ 2))) (y ^ 2) := hc.add_mul_left_left _
        have e : x ^ 4 + y ^ 2 * (-(y ^ 2)) = z ^ 2 := by linear_combination heq
        rw [e] at hc'
        exact Int.isCoprime_iff_gcd_eq_one.mp ((IsCoprime.pow_left_iff (by norm_num)).mp hc')
      obtain ⟨m, n, hcase, hx2, hmn, hpar⟩ :=
        PythagoreanTriple.coprime_classification.mp ⟨hpt, hgz⟩
      have hxpos : 0 < x ^ 2 := by positivity
      have hx2' : x ^ 2 = m ^ 2 + n ^ 2 := by
        rcases hx2 with h | h
        · exact h
        · exfalso
          linarith [sq_nonneg m, sq_nonneg n]
      rcases hcase with ⟨-, hy2⟩ | ⟨hz', hy2⟩
      · -- `y ^ 2 = 2 * m * n`: the descent step gives a smaller solution.
        have key : ∃ R S v : ℤ, R ≠ 0 ∧ S ≠ 0 ∧ v ≠ 0 ∧ R ^ 4 - S ^ 4 = v ^ 2 ∧
            R ^ 2 < x ^ 2 := by
          rcases hpar with ⟨hm, hn⟩ | ⟨hm, hn⟩
          · exact descent_step hy hx2' hy2 hmn hm hn
          · exact descent_step hy (by rw [hx2']; ring) (by rw [hy2]; ring)
              (by rwa [Int.gcd_comm]) hn hm
        obtain ⟨R, S, v, hR, hS, hv, hRS, hlt⟩ := key
        exact ih R.natAbs (by rw [← hxN]; exact Int.natAbs_lt_iff_sq_lt.mpr hlt) R S v rfl
          hR hS hv hRS
      · -- `z = 2 * m * n` and `y ^ 2 = m ^ 2 - n ^ 2`: then `m ^ 4 - n ^ 4 = (x * y) ^ 2`.
        have hm0 : m ≠ 0 := by
          rintro rfl
          exact hz (by rw [hz']; ring)
        have hn0 : n ≠ 0 := by
          rintro rfl
          exact hz (by rw [hz']; ring)
        have hn1 : 0 < n ^ 2 := by positivity
        refine ih m.natAbs (by rw [← hxN]; exact Int.natAbs_lt_iff_sq_lt.mpr (by linarith))
          m n (x * y) rfl hm0 hn0 (mul_ne_zero hx hy) ?_
        linear_combination (-(y ^ 2)) * hx2' - (m ^ 2 + n ^ 2) * hy2
    · -- Common factor `g`: divide it out.
      have hg0 : Int.gcd x y ≠ 0 := fun h => hx (Int.gcd_eq_zero_iff.mp h).1
      obtain ⟨g, hgdef⟩ : ∃ g : ℤ, g = (Int.gcd x y : ℤ) := ⟨_, rfl⟩
      obtain ⟨x', hx'⟩ : g ∣ x := hgdef ▸ Int.gcd_dvd_left ..
      obtain ⟨y', hy'⟩ : g ∣ y := hgdef ▸ Int.gcd_dvd_right ..
      have hgne : g ≠ 0 := by
        rw [hgdef]
        exact_mod_cast hg0
      have hdvd : g ^ 2 ∣ z := by
        have h : (g ^ 2) ^ 2 ∣ z ^ 2 := ⟨x' ^ 4 - y' ^ 4, by rw [← heq, hx', hy']; ring⟩
        exact (Int.pow_dvd_pow_iff (by norm_num)).mp h
      obtain ⟨z', hz'⟩ := hdvd
      have hx'0 : x' ≠ 0 := by
        rintro rfl
        exact hx (by rw [hx']; ring)
      have hy'0 : y' ≠ 0 := by
        rintro rfl
        exact hy (by rw [hy']; ring)
      have hz'0 : z' ≠ 0 := by
        rintro rfl
        exact hz (by rw [hz']; ring)
      have heq' : x' ^ 4 - y' ^ 4 = z' ^ 2 := by
        have h : g ^ 4 * (x' ^ 4 - y' ^ 4) = g ^ 4 * z' ^ 2 := by
          have h0 := heq
          rw [hx', hy', hz'] at h0
          linear_combination h0
        exact mul_left_cancel₀ (pow_ne_zero 4 hgne) h
      have hlt : x'.natAbs < N := by
        have h1 : x.natAbs = Int.gcd x y * x'.natAbs := by
          conv_lhs => rw [hx']
          rw [Int.natAbs_mul, hgdef, Int.natAbs_natCast]
        have h2 : 0 < x'.natAbs := Int.natAbs_pos.mpr hx'0
        have h3 : 2 ≤ Int.gcd x y := by omega
        rw [← hxN, h1]
        nlinarith
      exact ih x'.natAbs hlt x' y' z' rfl hx'0 hy'0 hz'0 heq'

/-- **Fermat's right triangle theorem**, in the form: `x ^ 4 - y ^ 4 = z ^ 2` has no solution in
nonzero integers. -/
theorem fermat_right_triangle (x y z : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 4 - y ^ 4 ≠ z ^ 2 :=
  fermat_right_triangle_aux x.natAbs x y z rfl hx hy hz
end CongruentNumberOneProof

namespace QuarticFermat
theorem rigid (a c : ℕ) (h : a^4+1=2*c^2) : a ≤ 1 := by
  by_contra! ha
  have he : (a:ℤ)^4+1=2*(c:ℤ)^2 := by exact_mod_cast h
  have hh : 1 < a^4 := Nat.one_lt_pow (by decide) ha
  have hc : 1 < (c:ℤ)^2 := by exact_mod_cast (show 1<c^2 by omega)
  have hc0 : (c:ℤ) ≠ 0 := by intro e; simp [e] at hc
  apply CongruentNumberOneProof.fermat_right_triangle (c:ℤ) a ((c:ℤ)^2-1) hc0 (by omega) (by omega)
  linear_combination -he
end QuarticFermat

namespace QuarticPell
def coords : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 =>
    let z := coords n
    (2*z.1 + 3*z.2, z.1 + 2*z.2)
abbrev T (n : ℕ) := (coords n).1
abbrev U (n : ℕ) := (coords n).2
theorem tstep (n : ℕ) : T (n+1) = 2*T n + 3*U n := rfl
theorem ustep (n : ℕ) : U (n+1) = T n + 2*U n := rfl
theorem norm (n : ℕ) : T n ^ 2 = 3 * U n ^ 2 + 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [tstep, ustep]; nlinarith [ih]
theorem tpos (n : ℕ) : 0 < T n := by have := norm n; by_contra! h; simp_all
theorem tlarge (n : ℕ) (hn : 0 < n) : 1 < T n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [tstep]; have := tpos k; omega
theorem plus (n k : ℕ) :
    T (n+k) = T n*T k + 3*U n*U k ∧ U (n+k) = T n*U k + U n*T k := by
  induction k with
  | zero => change _ = _ * 1 + _ * 0 ∧ _ = _ * 0 + _ * 1; simp
  | succ k ih =>
    rw [Nat.add_succ, tstep (n+k), ustep (n+k), ih.1, ih.2, tstep, ustep]
    constructor <;> ring
theorem triple (k : ℕ) : T (3*k) + 3*T k = 4*T k^3 := by
  have a := plus k k
  have b := (plus (k+k) k).1
  rw [a.1,a.2, show k+k+k=3*k by omega] at b
  nlinarith [congrArg (· * T k) (norm k)]
theorem three_mod_five (n : ℕ) : T (n+3)%5=T n%5 ∧ U (n+3)%5=U n%5 := by
  rcases plus n 3 with ⟨hx,hy⟩
  rw [show T 3=26 by decide,show U 3=15 by decide] at hx hy
  omega
theorem mod_three_index (k i : ℕ) : T (3*k+i)%5=T i%5 := by
  induction k with
  | zero => simp
  | succ k ih => rw [show 3*(k+1)+i=3*k+i+3 by omega,(three_mod_five _).1,ih]
theorem factor_pow {a b c k : ℕ} (h : a.Coprime b) (eq : a*b=c^k) :
    ∃ d : ℕ, a=d^k := by
  apply exists_eq_pow_of_mul_eq_pow (b:=b) (c:=c) _ eq
  exact (Nat.isUnit_iff).mpr h
/-- Modulo five a square forces a triple index. The triple-angle factor is between squares. -/
theorem nonsquare_T (n z : ℕ) (hn : 0 < n) (he : T n = z^2) : False := by
  have hmod := mod_three_index (n/3) (n%3)
  rw [show 3*(n/3)+n%3=n by omega,he] at hmod
  have hn3 : n%3=0 := by
    have hsmall := Nat.mod_lt n (by decide : 0 < 3)
    have hz : z^2%5 = (z%5)^2%5 := (Nat.pow_mod ..)
    have hh : ∀ s : Fin 5, s.val^2%5 ≠ 2 := by decide
    have hx : (z%5)^2%5 ≠ 2 := hh ⟨z%5,Nat.mod_lt _ (by decide)⟩
    rcases (by omega : n%3=0 ∨ n%3=1 ∨ n%3=2) with h|h|h
    · exact h
    · rw [h,show T 1%5=2 by decide] at hmod; omega
    · rw [h,show T 2%5=2 by decide] at hmod; omega
  let k := n/3
  have hk : n=3*k := by dsimp [k]; omega
  have ht := tlarge k (by omega)
  let t := T k
  let b := 4*t^2-3
  have hfac : t*b=z^2 := by
    have hh := triple k
    rw [←hk,he] at hh
    have hb : b+3=4*t^2 := by exact Nat.sub_add_cancel (by change 3 ≤ 4*(T k)^2; nlinarith : 3 ≤ 4*t^2)
    change t*b=z^2
    change z^2+3*t=4*t^3 at hh
    nlinarith [congrArg (t * ·) hb]
  have hcop : b.Coprime t := by
    rw [Nat.coprime_iff_gcd_eq_one]
    let g := b.gcd t
    have g1 : g ∣ b := Nat.gcd_dvd_left ..
    have g2 : g ∣ t := Nat.gcd_dvd_right ..
    have hpow : g ∣ 4*t^2 := by exact dvd_mul_of_dvd_right (dvd_pow g2 (by decide : 2 ≠ 0)) _
    have g3 : g ∣ 3 := by
      have eq : b+3=4*t^2 := by exact Nat.sub_add_cancel (by change 3 ≤ 4*(T k)^2; nlinarith : 3 ≤ 4*t^2)
      exact (Nat.dvd_add_right g1).mp (eq.symm ▸ hpow)
    have ng : ¬3∣t := by
      intro h
      obtain ⟨a,ha⟩ := h
      have hnorm := norm k
      change t^2 = _ at hnorm
      rw [ha] at hnorm
      have hlin : 3 * (3*a^2) = 3 * U k^2 + 1 := by nlinarith
      omega
    rcases (Nat.dvd_prime Nat.prime_three).mp g3 with h|h
    · exact h
    · exact False.elim (ng (h ▸ g2))
  obtain ⟨v,hv⟩ := factor_pow hcop (by simpa [mul_comm] using hfac)
  have hb : b+3=4*t^2 := by exact Nat.sub_add_cancel (by change 3 ≤ 4*(T k)^2; nlinarith : 3 ≤ 4*t^2)
  have tt : 1<t := ht
  rcases le_or_gt (2*t) v with h|h
  · nlinarith [Nat.pow_le_pow_left h 2]
  · have hvv : v+1≤2*t := by omega
    nlinarith [Nat.mul_self_le_mul_self hvv, Nat.mul_self_le_mul_self (show v≤2*t-1 by omega),
      Nat.sub_add_cancel (show 1≤2*t by omega)]
end QuarticPell

namespace QuarticPell
theorem cop (n : ℕ) : (T n).Coprime (U n) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  let d := (T n).gcd (U n)
  have hx : d ∣ T n ^ 2 := dvd_pow (Nat.gcd_dvd_left ..) (by decide)
  have hy : d ∣ 3 * U n ^ 2 := dvd_mul_of_dvd_right (dvd_pow (Nat.gcd_dvd_right ..) (by decide)) _
  rw [norm] at hx
  exact Nat.dvd_one.mp ((Nat.dvd_add_right hy).mp hx)
/-- A square at a positive even Pell index forces its half-index coordinates. -/
theorem two_even_square {n z : ℕ} (hn : 0<n) (hs : 2*T n*U n=z^2) :
    T n = 2 ∧ U n = 1 := by
  let a := T n
  let b := U n
  have normab : a^2=3*b^2+1 := norm n
  have hab : a.Coprime b := cop n
  have ha : 1<a := tlarge n hn
  change 2*a*b=z^2 at hs
  by_cases haodd : Odd a
  · have c : a.Coprime (2*b) := haodd.coprime_two_right.mul_right hab
    obtain ⟨w,hw⟩ := factor_pow c (show a*(2*b)=z^2 by nlinarith)
    exact (nonsquare_T n w hn hw).elim
  · have hae : a%2=0 := by rw [Nat.odd_iff] at haodd; omega
    set t := a/2
    have he : a=2*t := by dsimp [t]; omega
    have hd : t ∣ a := ⟨2,by omega⟩
    have htb : t.Coprime b := hab.of_dvd_left hd
    have hze : 2 ∣ z := Nat.prime_two.dvd_of_dvd_pow (show 2∣z^2 by rw [←hs]; exact ⟨a*b,by ring⟩)
    obtain ⟨w,hw⟩ := hze
    have hmul : t*b=w^2 := by rw [he,hw] at hs; nlinarith
    obtain ⟨c,hc⟩ := factor_pow htb hmul
    obtain ⟨d,hd2⟩ := factor_pow htb.symm (mul_comm t b ▸ hmul)
    let l := a-1
    have hl : l+1=a := by dsimp [l]; omega
    have hlodd : Odd l := by rw [Nat.odd_iff]; omega
    have h3 : ¬3∣l := by
      intro hh
      have hl0 : l%3=0 := Nat.mod_eq_zero_of_dvd hh
      have hres : (2*c^2)%3=1 := by rw [←hc,←he,←hl]; omega
      rw [Nat.mul_mod, Nat.pow_mod] at hres
      have hmod : ∀ i : Fin 3, (2*(i.val^2%3))%3 ≠ 1 := by decide
      have hcontra : (2*((c%3)^2%3))%3 ≠ 1 := hmod ⟨c%3,Nat.mod_lt _ (by decide)⟩
      contradiction
    have hdiv : 3∣a+1 := by
      have hprod : l*(a+1)=3*b^2 := by nlinarith [congrArg (·*(a+1)) hl]
      exact (Nat.prime_three.dvd_mul.mp (show 3∣l*(a+1) by rw [hprod]; simp)).resolve_left h3
    obtain ⟨j,hj⟩ := hdiv
    have hcj : l.Coprime j := by
      have hco : l.Coprime (a+1) := by rw [←hl,show l+1+1=l+2 by omega]; simpa using hlodd.coprime_two_right
      exact hco.of_dvd_right ⟨3,by omega⟩
    have heq : l*j=d^4 := by nlinarith [congrArg (l * ·) hj,congrArg (· * (a+1)) hl,congrArg (·^2) hd2]
    obtain ⟨s,hsl⟩ := factor_pow hcj heq
    have hs1 := QuarticFermat.rigid s c (by omega)
    have hsl1 : s^4 ≤ 1 := by simpa using Nat.pow_le_pow_left hs1 4
    change a=2 ∧ b=1
    constructor
    · omega
    · have : a=2 := by omega
      rw [this] at normab
      have hb2 : b^2 = 1 := by omega
      exact (Nat.pow_eq_one.mp hb2).resolve_right (by decide)
end QuarticPell

namespace QuarticPell
def generator : Pell.Solution₁ 3 := .mk 2 1 (by decide)
theorem fundamental : Pell.IsFundamental generator := by
  refine ⟨by decide, by decide, fun {b} hb => ?_⟩
  change 2 ≤ b.x; omega
theorem pow_coords (n : ℕ) : (generator^n).x = (T n:ℤ) ∧ (generator^n).y = (U n:ℤ) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,Pell.Solution₁.x_mul,Pell.Solution₁.y_mul,ih.1,ih.2,tstep,ustep]
    change _ * 2 + 3 * (_ * 1) = _ ∧ _ * 1 + _ * 2 = _
    push_cast
    constructor <;> ring
theorem represent {u v : ℕ} (hu : 0<u) (eq : v^2+6*u^2=12*u^4+1) :
    ∃ n, U n+1=4*u^2 := by
  have he : (v:ℤ)^2+6*(u:ℤ)^2=12*(u:ℤ)^4+1 := by exact_mod_cast eq
  have hp : (2*(v:ℤ))^2-3*(4*(u:ℤ)^2-1)^2=1 := by linear_combination 4*he
  let a := Pell.Solution₁.mk (2*(v:ℤ)) (4*(u:ℤ)^2-1) hp
  have hu1 : (1:ℤ)≤(u:ℤ)^2 := by exact_mod_cast (Nat.one_le_pow _ _ hu)
  have hav : 0<a.x := by
    change 0<2*(v:ℤ)
    by_contra! h
    have hv0 : v=0 := by omega
    subst v
    norm_num at he
    nlinarith [sq_nonneg ((u:ℤ)^2-1)]
  obtain ⟨n,hn⟩ := fundamental.eq_pow_of_nonneg hav (show 0≤a.y by change 0≤4*(u:ℤ)^2-1; omega)
  have hx := congrArg Pell.Solution₁.y hn
  change 4*(u:ℤ)^2-1 = _ at hx
  rw [(pow_coords n).2] at hx
  exact ⟨n,by exact_mod_cast (show (U n:ℤ)+1=4*(u:ℤ)^2 by omega)⟩
theorem four_class (k i : ℕ) : U (4*k+i)%4=U i%4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := (plus (4*k+i) 4).2
    rw [show U 4=56 by decide,show T 4=97 by decide] at e
    rw [show 4*(k+1)+i=4*k+i+4 by omega,e]
    omega
theorem odd_real (j : ℕ) : T (2*j+1)%4=2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have e := (plus (2*j+1) 2).1
    rw [show T 2=7 by decide,show U 2=4 by decide] at e
    rw [show 2*(j+1)+1=2*j+1+2 by omega,e]
    omega
theorem half (k : ℕ) : U (2*k+1)+1=2*U (k+1)*T k := by
  rw [show 2*k+1=(k+k)+1 by omega,ustep,(plus k k).1,(plus k k).2,ustep]
  nlinarith [norm k]
end QuarticPell

namespace QuarticPell
/-- All positive solutions of the quartic in the host step. -/
theorem positive_case {u v : ℕ} (hu : 0<u) (he : v^2+6*u^2=12*u^4+1) : u=2 ∧ v=13 := by
  obtain ⟨n,hn⟩ := represent hu he
  have hclass := four_class (n/4) (n%4)
  rw [show 4*(n/4)+n%4=n by omega] at hclass
  have hr : n%4=3 := by
    rcases (by omega : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3) with h|h|h|h
    · rw [h,show U 0%4=0 by decide] at hclass; omega
    · rw [h,show U 1%4=1 by decide] at hclass; omega
    · rw [h,show U 2%4=0 by decide] at hclass; omega
    · exact h
  let j := n/4
  let k := 2*j+1
  have hj : n=4*j+3 := by dsimp [j]; omega
  have hk : n=2*k+1 := by dsimp [k]; omega
  let c := T k/2
  have htmod : T k%4=2 := odd_real j
  have ht : T k=2*c := by dsimp [c]; omega
  have hodd : Odd c := by rw [Nat.odd_iff]; dsimp [c]; omega
  have hcop : c.Coprime (U k) := (cop k).of_dvd_left ⟨2,by omega⟩
  have hstep : U (k+1)=2*(c+U k) := by rw [ustep,ht]; ring
  have hcop' : c.Coprime (U (k+1)) := by
    rw [hstep]
    exact hodd.coprime_two_right.mul_right (by simpa using hcop)
  have hrel := half k
  rw [←hk,hn,ht] at hrel
  have hprod : U (k+1)*c=u^2 := by nlinarith only [hrel]
  obtain ⟨z,hz⟩ := factor_pow hcop'.symm hprod
  have hd := (plus (j+1) (j+1)).2
  rw [show j+1+(j+1)=k+1 by dsimp [k]; omega,hz] at hd
  obtain ⟨hx,_⟩ := two_even_square (by omega : 0<j+1)
    (show 2*T (j+1)*U (j+1)=z^2 by nlinarith only [hd])
  have hj0 : j=0 := by
    by_contra! h
    have hgt := tlarge j (by omega)
    rw [tstep] at hx
    omega
  rw [hj,hj0,show U (4*0+3)=15 by decide] at hn
  have hu2 : u=2 := by
    rcases lt_trichotomy u 2 with h|h|h
    · have h1 : u=1 := by omega
      rw [h1] at hn
      norm_num at hn
    · exact h
    · nlinarith only [hn,Nat.pow_le_pow_left (by omega : 3≤u) 2]
  subst u
  norm_num at he
  constructor
  · rfl
  · rcases lt_trichotomy v 13 with h|h|h
    · nlinarith only [he,Nat.pow_le_pow_left (by omega : v≤12) 2]
    · exact h
    · nlinarith only [he,Nat.pow_le_pow_left (by omega : 14≤v) 2]
end QuarticPell

namespace QuarticPell
/- The gcd normalization and cubic factorization specialize @drobison00's
   A230494 descent in OMA PR 161711. -/
private lemma normalized {a b y : ℕ} (ha : 0 < a) (h : a*b=y^2) :
    ∃ u v : ℕ, a = a.gcd b * u^2 ∧ b = a.gcd b * v^2 := by
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hga : g ∣ a := Nat.gcd_dvd_left _ _
  have hgb : g ∣ b := Nat.gcd_dvd_right _ _
  have hgy : g ∣ y := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (by
    rw [← h, pow_two]
    exact Nat.mul_dvd_mul hga hgb)
  have hA := Nat.div_mul_cancel hga
  have hB := Nat.div_mul_cancel hgb
  have hY := Nat.div_mul_cancel hgy
  have h' : (a/g)*(b/g) = (y/g)^2 := by
    apply Nat.mul_left_cancel (Nat.pow_pos hg : 0 < g^2)
    calc
      g^2*((a/g)*(b/g)) = ((a/g)*g)*((b/g)*g) := by ring
      _ = y^2 := by rw [hA,hB,h]
      _ = ((y/g)*g)^2 := congrArg (·^2) hY.symm
      _ = g^2*(y/g)^2 := by ring
  have hc : (a/g).Coprime (b/g) := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.gcd_eq_one) h'
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.symm.gcd_eq_one) (show (b/g)*(a/g)=(y/g)^2 by rw [mul_comm]; exact h')
  exact ⟨u,v,by rw [←hu,mul_comm]; exact hA.symm,by rw [←hv,mul_comm]; exact hB.symm⟩


/-- The cubic classification requires no primality condition on the base. -/
theorem cubic {x y : ℕ} (hx : 1 < x) (eqn : x^3+1=2*y^2) : x=23 ∧ y=78 := by
  have xodd : Odd x := by
    rw [Nat.odd_iff]; by_contra! h
    have ev : Even (x^3) := (Nat.even_pow (m:=x) (n:=3)).mpr ⟨Nat.even_iff.mpr (by omega),by decide⟩
    rw [Nat.even_iff] at ev; omega
  obtain ⟨t,ht⟩ := xodd
  let a := t+1
  let B := x*(x-1)+1
  let g := a.gcd B
  have ha : x+1=2*a := by dsimp [a]; omega
  have hsub : x-1+1=x := Nat.sub_add_cancel hx.le
  have value : B+x=x^2+1 := by dsimp [B]; nlinarith only [congrArg (x * ·) hsub]
  have hprod : a*B=y^2 := by nlinarith only [value,congrArg (x * ·) value,congrArg (· * B) ha,eqn]
  obtain ⟨u,v,hu,hv⟩ := normalized (by dsimp [a]; omega : 0<a) hprod
  change a=g*u^2 at hu
  change B=g*v^2 at hv
  have hz : (x:ZMod g) = -1 := by
    have ha0 := (ZMod.natCast_eq_zero_iff a g).mpr (Nat.gcd_dvd_left ..)
    have hab := congrArg (fun k : ℕ => (k : ZMod g)) ha
    push_cast at hab
    linear_combination hab + 2*ha0
  have hg : g∣3 := by
    apply (ZMod.natCast_eq_zero_iff 3 g).mp
    have hb0 := (ZMod.natCast_eq_zero_iff B g).mpr (Nat.gcd_dvd_right ..)
    have hvb := congrArg (fun k : ℕ => (k : ZMod g)) value
    push_cast at hvb ⊢
    rw [hb0,hz] at hvb
    linear_combination -hvb
  have gd' := (Nat.dvd_prime Nat.prime_three).mp hg
  have gg : g=3 := by
    rcases gd' with one | three
    · rw [one,one_mul] at hv
      have lo : x-1 < v := by
        by_contra! hv'
        have bound := Nat.pow_le_pow_left hv' 2
        obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hx.le
        have s : 1+i-1=i := by omega
        rw [s] at bound
        nlinarith
      have hi : v < x := by
        by_contra! hv'
        have bound := Nat.pow_le_pow_left hv' 2
        nlinarith
      omega
    · exact three
  rw [gg] at hu hv
  have q : v^2+6*u^2=12*u^4+1 := by
    have fix : x+1=6*u^2 := by rw [hu] at ha; omega
    nlinarith only [value,hv,fix,congrArg (·^2) fix]
  have u0 : 0<u := by by_contra! eq; simp [a,show u=0 by omega] at hu
  have u2 := (positive_case u0 q).1
  rw [u2] at hu
  have h23 : x=23 := by omega
  refine ⟨h23, ?_⟩
  rw [h23] at eqn
  apply (Nat.pow_left_inj (by decide : 2≠0)).mp
  norm_num at eqn ⊢
  omega
end QuarticPell

theorem OMA.solution : OMA.R_oeis_a230494_R1_H1_R1.H2 := by
  intro u v hu h
  have := (QuarticPell.positive_case (by omega) h).1
  omega
