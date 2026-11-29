import OMAReductions.R_mo_315770_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Proof of step mo-315770.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2 (MathOverflow 315770): n = a^k b c d with odd primes a < b < c < d
-- and k >= 3. The divisor sum is G a b c d k. For k >= K: G K <= G k < U K = G K + (geometric tail), all antitone in each
-- prime. a >= 7 and large b, c are settled by one bound each. For the remaining prefixes (a, b) and 528 odd c a kernel
-- computation (decide +kernel on fractions in ℕ) finds, for T = 1 and T = 2 and all odd d > c: T <= (sum without d), or
-- the bound at c + 2 is below T, or an odd t with G(t) > T > U(t + 2); where the bounds straddle T it treats the exponent
-- K exactly and continues with K + 1 (depth up to 21). At (a, b) = (3, 13) the sum without c, d is below 1 for k = 3 and
-- above 1 for k >= 4, so k = 3 is done exactly (target 1) and k >= 4 separately (target 2).

namespace OMA315770K0

/-! n = R ^ k * x * y * z (distinct odd primes): the divisor sum is `G R x y z k`. -/

def G (R x y z K : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (K + 1),
    (1 / ((R : ℚ) ^ i + 1) + 1 / ((R : ℚ) ^ i * (x : ℚ) + 1) + 1 / ((R : ℚ) ^ i * (y : ℚ) + 1)
      + 1 / ((R : ℚ) ^ i * ((x : ℚ) * (y : ℚ)) + 1) + 1 / ((R : ℚ) ^ i * (z : ℚ) + 1)
      + 1 / ((R : ℚ) ^ i * ((x : ℚ) * (z : ℚ)) + 1) + 1 / ((R : ℚ) ^ i * ((y : ℚ) * (z : ℚ)) + 1)
      + 1 / ((R : ℚ) ^ i * ((x : ℚ) * (y : ℚ) * (z : ℚ)) + 1))

/-- Geometric tail: bounds the terms with exponent above `K`. -/
def TQ (R x y z K : ℕ) : ℚ :=
  1 / ((R : ℚ) ^ K * ((R : ℚ) - 1)) + 1 / ((R : ℚ) ^ K * ((R : ℚ) - 1) * (x : ℚ))
    + 1 / ((R : ℚ) ^ K * ((R : ℚ) - 1) * (y : ℚ)) + 1 / ((R : ℚ) ^ K * ((R : ℚ) - 1) * ((x : ℚ) * (y : ℚ)))
    + 1 / ((R : ℚ) ^ K * ((R : ℚ) - 1) * (z : ℚ)) + 1 / ((R : ℚ) ^ K * ((R : ℚ) - 1) * ((x : ℚ) * (z : ℚ)))
    + 1 / ((R : ℚ) ^ K * ((R : ℚ) - 1) * ((y : ℚ) * (z : ℚ)))
    + 1 / ((R : ℚ) ^ K * ((R : ℚ) - 1) * ((x : ℚ) * (y : ℚ) * (z : ℚ)))

def U (R x y z K : ℕ) : ℚ := G R x y z K + TQ R x y z K

/-- The terms of `G` without `z` (limit `z → ∞`). -/
def AZ (R x y K : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (K + 1),
    (1 / ((R : ℚ) ^ i + 1) + 1 / ((R : ℚ) ^ i * (x : ℚ) + 1) + 1 / ((R : ℚ) ^ i * (y : ℚ) + 1)
      + 1 / ((R : ℚ) ^ i * ((x : ℚ) * (y : ℚ)) + 1))

/-- The terms of `G` without `R` (limit `R → ∞`). -/
def AR (x y z : ℕ) : ℚ :=
  1 / ((1 : ℚ) + 1) + 1 / ((x : ℚ) + 1) + 1 / ((y : ℚ) + 1) + 1 / ((x : ℚ) * (y : ℚ) + 1) + 1 / ((z : ℚ) + 1)
    + 1 / ((x : ℚ) * (z : ℚ) + 1) + 1 / ((y : ℚ) * (z : ℚ) + 1) + 1 / ((x : ℚ) * (y : ℚ) * (z : ℚ) + 1)

/-- The terms of `G` with `R` and `x` only. -/
def PR (R x K : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (K + 1), (1 / ((R : ℚ) ^ i + 1) + 1 / ((R : ℚ) ^ i * (x : ℚ) + 1))

/-- The terms of `G` with `x` and `y` only. -/
def PS (x y : ℕ) : ℚ :=
  1 / ((1 : ℚ) + 1) + 1 / ((x : ℚ) + 1) + 1 / ((y : ℚ) + 1) + 1 / ((x : ℚ) * (y : ℚ) + 1)

/-! The same sums as lists of natural denominators. -/

def E3 (x y z : ℕ) : List ℕ := [1, x, y, x * y, z, x * z, y * z, x * y * z]
def E2 (x y : ℕ) : List ℕ := [1, x, y, x * y]
def E1 (x : ℕ) : List ℕ := [1, x]

def DG (R x y z K : ℕ) : List ℕ := (List.range (K + 1)).flatMap (fun i => (E3 x y z).map (fun e => R ^ i * e + 1))
def DT (R x y z K : ℕ) : List ℕ := (E3 x y z).map (fun e => R ^ K * (R - 1) * e)
def DAZ (R x y K : ℕ) : List ℕ := (List.range (K + 1)).flatMap (fun i => (E2 x y).map (fun e => R ^ i * e + 1))
def DAR (x y z : ℕ) : List ℕ := (E3 x y z).map (fun e => e + 1)
def DPR (R x K : ℕ) : List ℕ := (List.range (K + 1)).flatMap (fun i => (E1 x).map (fun e => R ^ i * e + 1))
def DPS (x y : ℕ) : List ℕ := (E2 x y).map (fun e => e + 1)

/-- Sum of the unit fractions `1 / x` over a list. -/
def sumQ (l : List ℕ) : ℚ := (l.map (fun x : ℕ => 1 / (x : ℚ))).sum

/-- The same sum as an unnormalised pair (numerator, denominator). -/
def fr (l : List ℕ) : ℕ × ℕ := l.foldr (fun x a => (a.1 * x + a.2, a.2 * x)) (0, 1)

def ltL (l : List ℕ) (T : ℕ) : Bool := decide ((fr l).1 < T * (fr l).2)
def gtL (l : List ℕ) (T : ℕ) : Bool := decide (T * (fr l).2 < (fr l).1)
def geL (l : List ℕ) (T : ℕ) : Bool := decide (T * (fr l).2 ≤ (fr l).1)

/-! The checker. `m = false`: the varying prime `t` is `z` (fixed `R = u`, `x = v`, `y = w`);
`m = true`: the varying prime is `R` (fixed `x = u`, `y = v`, `z = w`). -/

def gQ (m : Bool) (u v w t K : ℕ) : ℚ := if m then G t u v w K else G u v w t K
def gL (m : Bool) (u v w t K : ℕ) : List ℕ := if m then DG t u v w K else DG u v w t K
def uL (m : Bool) (u v w t K : ℕ) : List ℕ :=
  if m then DG t u v w K ++ DT t u v w K else DG u v w t K ++ DT u v w t K
def aL (m : Bool) (u v w K : ℕ) : List ℕ := if m then DAR u v w else DAZ u v w K

/-- Candidate threshold `⌊c / (T - A)⌋`. Soundness does not depend on this formula. -/
def cand (m : Bool) (u v w K T : ℕ) : ℕ :=
  ((fr ((aL m u v w K).map (fun e => e - 1))).1 * (fr (aL m u v w K)).2) /
    ((fr ((aL m u v w K).map (fun e => e - 1))).2 * (T * (fr (aL m u v w K)).2 - (fr (aL m u v w K)).1))

def cands (m : Bool) (u v w K T : ℕ) : List ℕ := (List.range 7).map (fun i => cand m u v w K T + i - 3)

/-- All `k ≥ K` at once. -/
def unif (m : Bool) (u v w c0 K T : ℕ) : Bool :=
  geL (aL m u v w K) T || ltL (uL m u v w (c0 + 2) K) T ||
    (cands m u v w K T).any (fun t => decide (t % 2 = 1) && decide (c0 < t) && gtL (gL m u v w t K) T
      && ltL (uL m u v w (t + 2) K) T)

/-- `k = K` exactly. -/
def exac (m : Bool) (u v w c0 K T : ℕ) : Bool :=
  ltL (gL m u v w (c0 + 2) K) T ||
    (cands m u v w K T).any (fun t => decide (t % 2 = 1) && decide (c0 < t) && gtL (gL m u v w t K) T
      && ltL (gL m u v w (t + 2) K) T)

def node (m : Bool) (u v w c0 T : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, K => unif m u v w c0 K T || (exac m u v w c0 K T && node m u v w c0 T f (K + 1))

def tri (m : Bool) (u v w c0 : ℕ) : Bool := node m u v w c0 1 12 3 && node m u v w c0 2 12 3

/-! Patterns: odd primes a < b < c < d, exponent on a (j = 0), b (1), c (2) or d (3). -/

def GJ (j a b c d k : ℕ) : ℚ :=
  match j with
  | 0 => G a b c d k
  | 1 => G b a c d k
  | 2 => G c a b d k
  | _ => G d a b c k

def UJ (j a b c d K : ℕ) : List ℕ :=
  match j with
  | 0 => DG a b c d K ++ DT a b c d K
  | 1 => DG b a c d K ++ DT b a c d K
  | 2 => DG c a b d K ++ DT c a b d K
  | _ => DG d a b c K ++ DT d a b c K

def TRI (j a b c : ℕ) : Bool :=
  match j with
  | 0 => tri false a b c c
  | 1 => tri false b a c c
  | 2 => tri false c a b c
  | _ => tri true a b c c

def PJ (j a b : ℕ) : List ℕ :=
  match j with
  | 0 => DPR a b 3
  | 1 => DPR b a 3
  | _ => DPS a b

/-- Not an integer. -/
def NI (x : ℚ) : Prop := ∀ z : ℤ, x ≠ z

-- The divisor sum and its size bounds.

theorem sum_div_mul {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℚ) :
    ∑ d ∈ (m * n).divisors, g d = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a * b) := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product]

theorem sum_eq (R x y z k : ℕ) (hR : R.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hRx : R ≠ x) (hRy : R ≠ y) (hRz : R ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∑ d ∈ ((R ^ k * x * y * z : ℕ)).divisors, (1 : ℚ) / ((d : ℚ) + 1) = G R x y z k := by
  have h1x := hx.one_lt
  have h1y := hy.one_lt
  have h1z := hz.one_lt
  have cxR : x.Coprime R := (Nat.coprime_primes hx hR).2 (Ne.symm hRx)
  have cyR : y.Coprime R := (Nat.coprime_primes hy hR).2 (Ne.symm hRy)
  have czR : z.Coprime R := (Nat.coprime_primes hz hR).2 (Ne.symm hRz)
  have cxy : x.Coprime y := (Nat.coprime_primes hx hy).2 hxy
  have cxz : x.Coprime z := (Nat.coprime_primes hx hz).2 hxz
  have cyz : y.Coprime z := (Nat.coprime_primes hy hz).2 hyz
  rw [show R ^ k * x * y * z = (x * y * z) * R ^ k by ring]
  rw [sum_div_mul (Nat.Coprime.pow_right k (Nat.Coprime.mul (Nat.Coprime.mul cxR cyR) czR)),
    Nat.divisors_prime_pow hR k]
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
  rw [Finset.sum_comm]
  unfold G
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sum_div_mul (Nat.Coprime.mul cxz cyz), sum_div_mul cxy]
  rw [hx.divisors, hy.divisors, hz.divisors]
  simp only [Finset.sum_pair (show (1 : ℕ) ≠ x by omega), Finset.sum_pair (show (1 : ℕ) ≠ y by omega),
    Finset.sum_pair (show (1 : ℕ) ≠ z by omega)]
  push_cast
  ring

theorem G_anti {R x y z R' x' y' z' : ℕ} (K : ℕ) (hR : R ≤ R') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') :
    G R' x' y' z' K ≤ G R x y z K := by
  unfold G
  gcongr

theorem tpos (r e : ℚ) (K : ℕ) (hr : 2 ≤ r) (he : 0 < e) : 0 < 1 / (r ^ K * (r - 1) * e) := by
  have h1 : 0 < r - 1 := by linarith
  have h2 : 0 < r ^ K := pow_pos (by linarith) K
  exact div_pos one_pos (mul_pos (mul_pos h2 h1) he)

theorem tanti (r r' e e' : ℚ) (K : ℕ) (hr : 2 ≤ r) (hrr : r ≤ r') (he : 0 < e) (hee : e ≤ e') :
    1 / (r' ^ K * (r' - 1) * e') ≤ 1 / (r ^ K * (r - 1) * e) := by
  have h1 : 0 < r - 1 := by linarith
  have h2 : 0 < r ^ K := pow_pos (by linarith) K
  apply one_div_le_one_div_of_le (mul_pos (mul_pos h2 h1) he)
  have h3 : r ^ K ≤ r' ^ K := pow_le_pow_left₀ (by linarith) hrr K
  have h4 : r - 1 ≤ r' - 1 := by linarith
  have h5 : r ^ K * (r - 1) ≤ r' ^ K * (r' - 1) := mul_le_mul h3 h4 h1.le (by linarith)
  exact mul_le_mul h5 hee he.le (by nlinarith)

theorem U_anti {R x y z R' x' y' z' : ℕ} (K : ℕ) (h2 : 2 ≤ R) (h1x : 1 ≤ x) (h1y : 1 ≤ y) (h1z : 1 ≤ z)
    (hR : R ≤ R') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') :
    U R' x' y' z' K ≤ U R x y z K := by
  have hg := G_anti K hR hx hy hz
  have r2 : (2 : ℚ) ≤ R := by exact_mod_cast h2
  have rr : (R : ℚ) ≤ R' := by exact_mod_cast hR
  have ax : (1 : ℚ) ≤ x := by exact_mod_cast h1x
  have ay : (1 : ℚ) ≤ y := by exact_mod_cast h1y
  have az : (1 : ℚ) ≤ z := by exact_mod_cast h1z
  have bx : (x : ℚ) ≤ x' := by exact_mod_cast hx
  have bY : (y : ℚ) ≤ y' := by exact_mod_cast hy
  have bz : (z : ℚ) ≤ z' := by exact_mod_cast hz
  have t1 := tanti (R : ℚ) R' 1 1 K r2 rr one_pos le_rfl
  have t2 := tanti (R : ℚ) R' x x' K r2 rr (by linarith) bx
  have t3 := tanti (R : ℚ) R' y y' K r2 rr (by linarith) bY
  have t4 := tanti (R : ℚ) R' ((x : ℚ) * y) ((x' : ℚ) * y') K r2 rr (by nlinarith)
    (mul_le_mul bx bY (by linarith) (by linarith))
  have t5 := tanti (R : ℚ) R' z z' K r2 rr (by linarith) bz
  have t6 := tanti (R : ℚ) R' ((x : ℚ) * z) ((x' : ℚ) * z') K r2 rr (by nlinarith)
    (mul_le_mul bx bz (by linarith) (by linarith))
  have t7 := tanti (R : ℚ) R' ((y : ℚ) * z) ((y' : ℚ) * z') K r2 rr (by nlinarith)
    (mul_le_mul bY bz (by linarith) (by linarith))
  have pxy : (0 : ℚ) < x * y := by nlinarith
  have t8 := tanti (R : ℚ) R' ((x : ℚ) * y * z) ((x' : ℚ) * y' * z') K r2 rr (by nlinarith)
    (mul_le_mul (mul_le_mul bx bY (by linarith) (by linarith)) bz (by linarith) (by nlinarith))
  simp only [mul_one] at t1
  unfold U TQ
  linarith

theorem G_mono_k (R x y z : ℕ) {K k : ℕ} (h : K ≤ k) : G R x y z K ≤ G R x y z k := by
  unfold G
  apply Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by simp only [Finset.mem_range] at hi ⊢; omega)
  intro i _ _
  positivity

theorem stp (r e : ℚ) (k : ℕ) (hr : 2 ≤ r) (he : 0 < e) :
    1 / (r ^ (k + 1) * e + 1) + 1 / (r ^ (k + 1) * (r - 1) * e) ≤ 1 / (r ^ k * (r - 1) * e) := by
  have h1 : 0 < r - 1 := by linarith
  have h2 : 0 < r ^ k := pow_pos (by linarith) k
  have h3 : 0 < r ^ (k + 1) * e := mul_pos (pow_pos (by linarith) _) he
  have a : 1 / (r ^ (k + 1) * e + 1) ≤ 1 / (r ^ (k + 1) * e) :=
    one_div_le_one_div_of_le h3 (by linarith)
  have b : 1 / (r ^ (k + 1) * e) + 1 / (r ^ (k + 1) * (r - 1) * e) = 1 / (r ^ k * (r - 1) * e) := by
    rw [pow_succ]
    field_simp
    ring
  linarith

theorem U_step (R x y z : ℕ) (h2 : 2 ≤ R) (h1x : 1 ≤ x) (h1y : 1 ≤ y) (h1z : 1 ≤ z) (k : ℕ) :
    U R x y z (k + 1) ≤ U R x y z k := by
  have r2 : (2 : ℚ) ≤ R := by exact_mod_cast h2
  have ax : (1 : ℚ) ≤ x := by exact_mod_cast h1x
  have ay : (1 : ℚ) ≤ y := by exact_mod_cast h1y
  have az : (1 : ℚ) ≤ z := by exact_mod_cast h1z
  have pxy : (0 : ℚ) < x * y := by nlinarith
  have t1 := stp (R : ℚ) 1 k r2 one_pos
  have t2 := stp (R : ℚ) x k r2 (by linarith)
  have t3 := stp (R : ℚ) y k r2 (by linarith)
  have t4 := stp (R : ℚ) ((x : ℚ) * y) k r2 pxy
  have t5 := stp (R : ℚ) z k r2 (by linarith)
  have t6 := stp (R : ℚ) ((x : ℚ) * z) k r2 (by nlinarith)
  have t7 := stp (R : ℚ) ((y : ℚ) * z) k r2 (by nlinarith)
  have t8 := stp (R : ℚ) ((x : ℚ) * y * z) k r2 (by nlinarith)
  simp only [mul_one] at t1
  unfold U G TQ
  rw [Finset.sum_range_succ _ (k + 1)]
  linarith

theorem G_lt_U (R x y z : ℕ) (h2 : 2 ≤ R) (h1x : 1 ≤ x) (h1y : 1 ≤ y) (h1z : 1 ≤ z) {K k : ℕ} (h : K ≤ k) :
    G R x y z k < U R x y z K := by
  have hU : U R x y z k ≤ U R x y z K := by
    induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih => exact (U_step R x y z h2 h1x h1y h1z n).trans ih
  have r2 : (2 : ℚ) ≤ R := by exact_mod_cast h2
  have ax : (1 : ℚ) ≤ x := by exact_mod_cast h1x
  have ay : (1 : ℚ) ≤ y := by exact_mod_cast h1y
  have az : (1 : ℚ) ≤ z := by exact_mod_cast h1z
  have pxy : (0 : ℚ) < x * y := by nlinarith
  have t1 := tpos (R : ℚ) 1 k r2 one_pos
  have t2 := tpos (R : ℚ) x k r2 (by linarith)
  have t3 := tpos (R : ℚ) y k r2 (by linarith)
  have t4 := tpos (R : ℚ) ((x : ℚ) * y) k r2 pxy
  have t5 := tpos (R : ℚ) z k r2 (by linarith)
  have t6 := tpos (R : ℚ) ((x : ℚ) * z) k r2 (by nlinarith)
  have t7 := tpos (R : ℚ) ((y : ℚ) * z) k r2 (by nlinarith)
  have t8 := tpos (R : ℚ) ((x : ℚ) * y * z) k r2 (by nlinarith)
  simp only [mul_one] at t1
  have hT : 0 < TQ R x y z k := by unfold TQ; linarith
  unfold U at hU ⊢
  linarith

theorem AZ_lt_G (R x y z K : ℕ) : AZ R x y K < G R x y z K := by
  unfold AZ G
  apply Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩
  intro i _
  have : (0 : ℚ) < 1 / ((R : ℚ) ^ i * (z : ℚ) + 1) := by positivity
  have : (0 : ℚ) < 1 / ((R : ℚ) ^ i * ((x : ℚ) * (z : ℚ)) + 1) := by positivity
  have : (0 : ℚ) < 1 / ((R : ℚ) ^ i * ((y : ℚ) * (z : ℚ)) + 1) := by positivity
  have : (0 : ℚ) < 1 / ((R : ℚ) ^ i * ((x : ℚ) * (y : ℚ) * (z : ℚ)) + 1) := by positivity
  linarith

theorem AR_lt_G (R x y z K : ℕ) (hK : 1 ≤ K) : AR x y z < G R x y z K := by
  unfold G
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul]
  refine lt_add_of_pos_of_le ?_ (le_of_eq ?_)
  · exact Finset.sum_pos (fun i _ => by positivity) ⟨0, by simp; omega⟩
  · unfold AR
    ring

theorem PR_lt_G (R x y z K : ℕ) : PR R x K < G R x y z K := by
  unfold PR G
  apply Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩
  intro i _
  have : (0 : ℚ) < 1 / ((R : ℚ) ^ i * (y : ℚ) + 1) := by positivity
  have : (0 : ℚ) < 1 / ((R : ℚ) ^ i * ((x : ℚ) * (y : ℚ)) + 1) := by positivity
  have : (0 : ℚ) < 1 / ((R : ℚ) ^ i * (z : ℚ) + 1) := by positivity
  have : (0 : ℚ) < 1 / ((R : ℚ) ^ i * ((x : ℚ) * (z : ℚ)) + 1) := by positivity
  have : (0 : ℚ) < 1 / ((R : ℚ) ^ i * ((y : ℚ) * (z : ℚ)) + 1) := by positivity
  have : (0 : ℚ) < 1 / ((R : ℚ) ^ i * ((x : ℚ) * (y : ℚ) * (z : ℚ)) + 1) := by positivity
  linarith

theorem PS_lt_G (R x y z K : ℕ) : PS x y < G R x y z K := by
  unfold G
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul]
  refine lt_add_of_nonneg_of_lt (Finset.sum_nonneg (fun i _ => by positivity)) ?_
  unfold PS
  have : (0 : ℚ) < 1 / ((z : ℚ) + 1) := by positivity
  have : (0 : ℚ) < 1 / ((x : ℚ) * (z : ℚ) + 1) := by positivity
  have : (0 : ℚ) < 1 / ((y : ℚ) * (z : ℚ) + 1) := by positivity
  have : (0 : ℚ) < 1 / ((x : ℚ) * (y : ℚ) * (z : ℚ) + 1) := by positivity
  linarith

theorem G_pos (R x y z K : ℕ) : 0 < G R x y z K := by
  unfold G
  exact Finset.sum_pos (fun i _ => by positivity) ⟨0, by simp⟩

theorem U3 : U 3 3 3 3 3 < 3 := by
  norm_num [U, G, TQ, Finset.sum_range_succ]

theorem G_lt_three (R x y z k : ℕ) (hR : 3 ≤ R) (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z) (hk : 3 ≤ k) :
    G R x y z k < 3 := by
  have a := G_lt_U R x y z (by omega) (by omega) (by omega) (by omega) hk
  have b := U_anti (R := 3) (x := 3) (y := 3) (z := 3) 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hR hx hy hz
  linarith [U3]

-- Fractions in ℕ.

theorem fr_cons (x : ℕ) (l : List ℕ) :
    fr (x :: l) = ((fr l).1 * x + (fr l).2, (fr l).2 * x) := rfl

theorem fr_spec (l : List ℕ) (h : ∀ x ∈ l, 0 < x) :
    0 < (fr l).2 ∧ (((fr l).1 : ℚ) / ((fr l).2 : ℚ)) = sumQ l := by
  induction l with
  | nil => simp [fr, sumQ]
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hx : 0 < x := h x List.mem_cons_self
    rw [fr_cons]
    refine ⟨Nat.mul_pos h1 hx, ?_⟩
    simp only [sumQ, List.map_cons, List.sum_cons] at h2 ⊢
    rw [← h2]
    have h1' : (0 : ℚ) < (fr l).2 := by exact_mod_cast h1
    have hx' : (0 : ℚ) < x := by exact_mod_cast hx
    push_cast
    field_simp
    ring

theorem ltL_spec (l : List ℕ) (T : ℕ) (hl : ∀ x ∈ l, 0 < x) (h : ltL l T = true) : sumQ l < T := by
  unfold ltL at h
  rw [decide_eq_true_eq] at h
  obtain ⟨hD, hE⟩ := fr_spec l hl
  rw [← hE, div_lt_iff₀ (by exact_mod_cast hD)]
  exact_mod_cast h

theorem gtL_spec (l : List ℕ) (T : ℕ) (hl : ∀ x ∈ l, 0 < x) (h : gtL l T = true) : (T : ℚ) < sumQ l := by
  unfold gtL at h
  rw [decide_eq_true_eq] at h
  obtain ⟨hD, hE⟩ := fr_spec l hl
  rw [← hE, lt_div_iff₀ (by exact_mod_cast hD)]
  exact_mod_cast h

theorem geL_spec (l : List ℕ) (T : ℕ) (hl : ∀ x ∈ l, 0 < x) (h : geL l T = true) : (T : ℚ) ≤ sumQ l := by
  unfold geL at h
  rw [decide_eq_true_eq] at h
  obtain ⟨hD, hE⟩ := fr_spec l hl
  rw [← hE, le_div_iff₀ (by exact_mod_cast hD)]
  exact_mod_cast h

theorem DG_pos (R x y z K : ℕ) : ∀ e ∈ DG R x y z K, 0 < e := by
  intro e he
  simp only [DG, List.mem_flatMap, List.mem_map] at he
  obtain ⟨i, _, a, _, rfl⟩ := he
  exact Nat.succ_pos _

theorem E3_pos (x y z : ℕ) (h1x : 1 ≤ x) (h1y : 1 ≤ y) (h1z : 1 ≤ z) : ∀ a ∈ E3 x y z, 0 < a := by
  intro a ha
  simp only [E3, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Nat.pos_of_ne_zero (by simp <;> omega)

theorem DGT_pos (R x y z K : ℕ) (h2 : 2 ≤ R) (h1x : 1 ≤ x) (h1y : 1 ≤ y) (h1z : 1 ≤ z) :
    ∀ e ∈ DG R x y z K ++ DT R x y z K, 0 < e := by
  intro e he
  rw [List.mem_append] at he
  rcases he with he | he
  · exact DG_pos R x y z K e he
  · simp only [DT, List.mem_map] at he
    obtain ⟨a, ha, rfl⟩ := he
    exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (n := K) (by omega)) (by omega))
      (E3_pos x y z h1x h1y h1z a ha)

theorem DAZ_pos (R x y K : ℕ) : ∀ e ∈ DAZ R x y K, 0 < e := by
  intro e he
  simp only [DAZ, List.mem_flatMap, List.mem_map] at he
  obtain ⟨i, _, a, _, rfl⟩ := he
  exact Nat.succ_pos _

theorem DAR_pos (x y z : ℕ) : ∀ e ∈ DAR x y z, 0 < e := by
  intro e he
  simp only [DAR, List.mem_map] at he
  obtain ⟨a, _, rfl⟩ := he
  exact Nat.succ_pos _

theorem DPR_pos (R x K : ℕ) : ∀ e ∈ DPR R x K, 0 < e := by
  intro e he
  simp only [DPR, List.mem_flatMap, List.mem_map] at he
  obtain ⟨i, _, a, _, rfl⟩ := he
  exact Nat.succ_pos _

theorem DPS_pos (x y : ℕ) : ∀ e ∈ DPS x y, 0 < e := by
  intro e he
  simp only [DPS, List.mem_map] at he
  obtain ⟨a, _, rfl⟩ := he
  exact Nat.succ_pos _

theorem sumQ_append (l1 l2 : List ℕ) : sumQ (l1 ++ l2) = sumQ l1 + sumQ l2 := by
  simp [sumQ, List.map_append, List.sum_append]

theorem sumQ_flatMap_range (f : ℕ → List ℕ) (n : ℕ) :
    sumQ ((List.range n).flatMap f) = ∑ i ∈ Finset.range n, sumQ (f i) := by
  induction n with
  | zero => simp [sumQ]
  | succ n ih => rw [List.range_succ, List.flatMap_append, sumQ_append, ih, Finset.sum_range_succ]; simp

theorem G_eq (R x y z K : ℕ) : G R x y z K = sumQ (DG R x y z K) := by
  rw [DG, sumQ_flatMap_range, G]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp [sumQ, E3]
  ring

theorem U_eq (R x y z K : ℕ) (h1 : 1 ≤ R) : U R x y z K = sumQ (DG R x y z K ++ DT R x y z K) := by
  rw [U, sumQ_append, G_eq]
  congr 1
  simp [TQ, sumQ, DT, E3, Nat.cast_sub h1]
  ring

theorem AZ_eq (R x y K : ℕ) : AZ R x y K = sumQ (DAZ R x y K) := by
  rw [DAZ, sumQ_flatMap_range, AZ]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp [sumQ, E2]
  ring

theorem AR_eq (x y z : ℕ) : AR x y z = sumQ (DAR x y z) := by
  simp [AR, sumQ, DAR, E3]
  ring

theorem PR_eq (R x K : ℕ) : PR R x K = sumQ (DPR R x K) := by
  rw [DPR, sumQ_flatMap_range, PR]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp [sumQ, E1]

theorem PS_eq (x y : ℕ) : PS x y = sumQ (DPS x y) := by
  simp [PS, sumQ, DPS, E2]
  ring

-- Soundness of the kernel check and the uniform-bound lemmas.

/-- Strictly between two consecutive integers. -/
theorem NI_of_between (x : ℚ) (T : ℕ) (h1 : (T : ℚ) - 1 < x) (h2 : x < T) : NI x := by
  intro z hz
  rw [hz] at h1 h2
  have h1' : ((T : ℤ) : ℚ) - 1 < (z : ℚ) := by push_cast; exact h1
  have h1'' : (T : ℤ) - 1 < z := by exact_mod_cast h1'
  have h2' : z < (T : ℤ) := by exact_mod_cast h2
  omega

theorem C_gl (m : Bool) (u v w t K T : ℕ) (h : ltL (gL m u v w t K) T = true) :
    gQ m u v w t K < T := by
  cases m
  · simp only [gL, gQ, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [G_eq]; exact ltL_spec _ _ (DG_pos _ _ _ _ _) h
  · simp only [gL, gQ, ↓reduceIte] at h ⊢
    rw [G_eq]; exact ltL_spec _ _ (DG_pos _ _ _ _ _) h

theorem C_gg (m : Bool) (u v w t K T : ℕ) (h : gtL (gL m u v w t K) T = true) :
    (T : ℚ) < gQ m u v w t K := by
  cases m
  · simp only [gL, gQ, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [G_eq]; exact gtL_spec _ _ (DG_pos _ _ _ _ _) h
  · simp only [gL, gQ, ↓reduceIte] at h ⊢
    rw [G_eq]; exact gtL_spec _ _ (DG_pos _ _ _ _ _) h

theorem C_ul (m : Bool) (u v w t K T : ℕ) (hu : 2 ≤ u) (hv : 2 ≤ v) (hw : 2 ≤ w) (ht : 2 ≤ t)
    (h : ltL (uL m u v w t K) T = true) :
    (if m then U t u v w K else U u v w t K) < T := by
  cases m
  · simp only [uL, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [U_eq _ _ _ _ _ (by omega)]
    exact ltL_spec _ _ (DGT_pos _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)) h
  · simp only [uL, ↓reduceIte] at h ⊢
    rw [U_eq _ _ _ _ _ (by omega)]
    exact ltL_spec _ _ (DGT_pos _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)) h

theorem C_al (m : Bool) (u v w K T : ℕ) (h : geL (aL m u v w K) T = true) (hK : 1 ≤ K)
    (t k : ℕ) (hk : K ≤ k) : (T : ℚ) < gQ m u v w t k := by
  cases m
  · simp only [aL, gQ, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have h1 := geL_spec _ _ (DAZ_pos _ _ _ _) h
    rw [← AZ_eq] at h1
    calc (T : ℚ) ≤ AZ u v w K := h1
      _ < G u v w t K := AZ_lt_G _ _ _ _ _
      _ ≤ G u v w t k := G_mono_k _ _ _ _ hk
  · simp only [aL, gQ, ↓reduceIte] at h ⊢
    have h1 := geL_spec _ _ (DAR_pos _ _ _) h
    rw [← AR_eq] at h1
    calc (T : ℚ) ≤ AR u v w := h1
      _ < G t u v w k := AR_lt_G _ _ _ _ _ (by omega)

theorem C_ganti (m : Bool) (u v w t t' K : ℕ) (h : t ≤ t') : gQ m u v w t' K ≤ gQ m u v w t K := by
  cases m
  · simp only [gQ, Bool.false_eq_true, ↓reduceIte]
    exact G_anti K le_rfl le_rfl le_rfl h
  · simp only [gQ, ↓reduceIte]
    exact G_anti K h le_rfl le_rfl le_rfl

theorem C_uanti (m : Bool) (u v w t t' K : ℕ) (hu : 2 ≤ u) (hv : 2 ≤ v) (hw : 2 ≤ w) (ht : 2 ≤ t)
    (h : t ≤ t') :
    (if m then U t' u v w K else U u v w t' K) ≤ (if m then U t u v w K else U u v w t K) := by
  cases m
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact U_anti K hu (by omega) (by omega) (by omega) le_rfl le_rfl le_rfl h
  · simp only [↓reduceIte]
    exact U_anti K ht (by omega) (by omega) (by omega) h le_rfl le_rfl le_rfl

theorem C_mono (m : Bool) (u v w t K k : ℕ) (h : K ≤ k) : gQ m u v w t K ≤ gQ m u v w t k := by
  cases m
  · simp only [gQ, Bool.false_eq_true, ↓reduceIte]; exact G_mono_k _ _ _ _ h
  · simp only [gQ, ↓reduceIte]; exact G_mono_k _ _ _ _ h

theorem C_lu (m : Bool) (u v w t K k : ℕ) (hu : 2 ≤ u) (hv : 2 ≤ v) (hw : 2 ≤ w) (ht : 2 ≤ t)
    (h : K ≤ k) : gQ m u v w t k < (if m then U t u v w K else U u v w t K) := by
  cases m
  · simp only [gQ, Bool.false_eq_true, ↓reduceIte]
    exact G_lt_U _ _ _ _ hu (by omega) (by omega) (by omega) h
  · simp only [gQ, ↓reduceIte]
    exact G_lt_U _ _ _ _ ht (by omega) (by omega) (by omega) h

theorem node_sound (m : Bool) (u v w c0 T f K : ℕ) (hu : 2 ≤ u) (hv : 2 ≤ v) (hw : 2 ≤ w) (hc0 : 2 ≤ c0)
    (hK : 1 ≤ K) (h : node m u v w c0 T f K = true) (k : ℕ) (hk : K ≤ k) (t : ℕ) (ht2 : t % 2 = 1)
    (ht : c0 + 2 ≤ t) : gQ m u v w t k ≠ T := by
  induction f generalizing K with
  | zero => simp [node] at h
  | succ f ih =>
    simp only [node, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with hun | ⟨hex, hn⟩
    · simp only [unif, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hun
      rcases hun with (h1 | h2) | ⟨s, -, ⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩
      · exact (C_al m u v w K T h1 hK t k hk).ne'
      · exact (((C_lu m u v w t K k hu hv hw (by omega) hk).trans_le
          (C_uanti m u v w (c0 + 2) t K hu hv hw (by omega) ht)).trans
          (C_ul m u v w (c0 + 2) K T hu hv hw (by omega) h2)).ne
      · by_cases hts : t ≤ s
        · exact ((C_gg m u v w s K T hs3).trans_le
            ((C_ganti m u v w t s K hts).trans (C_mono m u v w t K k hk))).ne'
        · have hst : s + 2 ≤ t := by omega
          exact (((C_lu m u v w t K k hu hv hw (by omega) hk).trans_le
            (C_uanti m u v w (s + 2) t K hu hv hw (by omega) hst)).trans
            (C_ul m u v w (s + 2) K T hu hv hw (by omega) hs4)).ne
    · by_cases hkK : k = K
      · rw [hkK]
        simp only [exac, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
          decide_eq_true_eq] at hex
        rcases hex with g1 | ⟨s, -, ⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩
        · exact ((C_ganti m u v w (c0 + 2) t K ht).trans_lt (C_gl m u v w (c0 + 2) K T g1)).ne
        · by_cases hts : t ≤ s
          · exact ((C_gg m u v w s K T hs3).trans_le (C_ganti m u v w t s K hts)).ne'
          · have hst : s + 2 ≤ t := by omega
            exact ((C_ganti m u v w (s + 2) t K hst).trans_lt (C_gl m u v w (s + 2) K T hs4)).ne
      · exact ih (K + 1) (by omega) hn (by omega)

theorem GJ_pos (j a b c d k : ℕ) : 0 < GJ j a b c d k := by
  unfold GJ; split <;> exact G_pos _ _ _ _ _

theorem PJ_lt (j a b c d k T : ℕ) (h : geL (PJ j a b) T = true) (hk : 3 ≤ k) : (T : ℚ) < GJ j a b c d k := by
  rcases j with _ | _ | _ | j
  · change geL (DPR a b 3) T = true at h
    change (T : ℚ) < G a b c d k
    have h1 := geL_spec _ _ (DPR_pos _ _ _) h
    rw [← PR_eq] at h1
    calc (T : ℚ) ≤ PR a b 3 := h1
      _ < G a b c d 3 := PR_lt_G _ _ _ _ _
      _ ≤ G a b c d k := G_mono_k _ _ _ _ hk
  · change geL (DPR b a 3) T = true at h
    change (T : ℚ) < G b a c d k
    have h1 := geL_spec _ _ (DPR_pos _ _ _) h
    rw [← PR_eq] at h1
    calc (T : ℚ) ≤ PR b a 3 := h1
      _ < G b a c d 3 := PR_lt_G _ _ _ _ _
      _ ≤ G b a c d k := G_mono_k _ _ _ _ hk
  · change geL (DPS a b) T = true at h
    change (T : ℚ) < G c a b d k
    have h1 := geL_spec _ _ (DPS_pos _ _) h
    rw [← PS_eq] at h1
    exact h1.trans_lt (PS_lt_G _ _ _ _ _)
  · change geL (DPS a b) T = true at h
    change (T : ℚ) < G d a b c k
    have h1 := geL_spec _ _ (DPS_pos _ _) h
    rw [← PS_eq] at h1
    exact h1.trans_lt (PS_lt_G _ _ _ _ _)

theorem C_big (R x y z R0 x0 y0 z0 k T : ℕ) (h : ltL (DG R0 x0 y0 z0 3 ++ DT R0 x0 y0 z0 3) T = true)
    (h2 : 2 ≤ R0) (h1x : 1 ≤ x0) (h1y : 1 ≤ y0) (h1z : 1 ≤ z0)
    (hR : R0 ≤ R) (hx : x0 ≤ x) (hy : y0 ≤ y) (hz : z0 ≤ z) (hk : 3 ≤ k) : G R x y z k < T := by
  have h3 := ltL_spec _ _ (DGT_pos _ _ _ _ _ h2 h1x h1y h1z) h
  rw [← U_eq _ _ _ _ _ (by omega)] at h3
  calc G R x y z k < U R x y z 3 := G_lt_U _ _ _ _ (by omega) (by omega) (by omega) (by omega) hk
    _ ≤ U R0 x0 y0 z0 3 := U_anti 3 h2 h1x h1y h1z hR hx hy hz
    _ < T := h3

/-- One uniform bound for everything above `(a0, b0, c0, d0)`. -/
theorem NI_big (j a0 b0 c0 d0 T a b c d k : ℕ) (h : ltL (UJ j a0 b0 c0 d0 3) T = true)
    (hlo : (T : ℚ) - 1 < GJ j a b c d k) (h2a : 2 ≤ a0) (h2b : 2 ≤ b0) (h2c : 2 ≤ c0) (h2d : 2 ≤ d0)
    (ha : a0 ≤ a) (hb : b0 ≤ b) (hc : c0 ≤ c) (hd : d0 ≤ d) (hk : 3 ≤ k) : NI (GJ j a b c d k) := by
  refine NI_of_between _ T hlo ?_
  rcases j with _ | _ | _ | j
  · exact C_big a b c d a0 b0 c0 d0 k T h (by omega) (by omega) (by omega) (by omega) ha hb hc hd hk
  · exact C_big b a c d b0 a0 c0 d0 k T h (by omega) (by omega) (by omega) (by omega) hb ha hc hd hk
  · exact C_big c a b d c0 a0 b0 d0 k T h (by omega) (by omega) (by omega) (by omega) hc ha hb hd hk
  · exact C_big d a b c d0 a0 b0 c0 k T h (by omega) (by omega) (by omega) (by omega) hd ha hb hc hk

theorem C_int (x : ℚ) (h0 : 0 < x) (h3 : x < 3) (h1 : x ≠ 1) (h2 : x ≠ 2) : NI x := by
  intro z hz
  subst hz
  have a0 : (0 : ℤ) < z := by exact_mod_cast h0
  have a3 : z < (3 : ℤ) := by exact_mod_cast h3
  have : z = 1 ∨ z = 2 := by omega
  rcases this with e | e <;> subst e
  · exact h1 (by norm_num)
  · exact h2 (by norm_num)

/-- A prefix `(a, b)`: `c ≥ C0` by one uniform bound, odd `c` in `(b, C0)` by the kernel-checked list. -/
theorem pref (j a b C0 n T : ℕ) (ha : 3 ≤ a) (hab : a < b) (hb2 : b % 2 = 1)
    (hlo : T = 1 ∨ geL (PJ j a b) (T - 1) = true) (hU : ltL (UJ j a b C0 (C0 + 2) 3) T = true)
    (hn : b + 2 + 2 * n = C0) (hc : (List.range' (b + 2) n 2).all (TRI j a b) = true)
    (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : b < c) (hcd : c < d) (hk : 3 ≤ k) :
    NI (GJ j a b c d k) := by
  have hpos := GJ_pos j a b c d k
  by_cases hC : C0 ≤ c
  · have hlow : (T : ℚ) - 1 < GJ j a b c d k := by
      rcases hlo with h1 | h1
      · rw [h1]; push_cast; linarith
      · rcases Nat.eq_zero_or_pos T with h0 | h0
        · rw [h0]; push_cast; linarith
        · have h2 := PJ_lt j a b c d k (T - 1) h1 hk
          rw [Nat.cast_sub h0] at h2
          push_cast at h2
          exact h2
    exact NI_big j a b C0 (C0 + 2) T a b c d k hU hlow (by omega) (by omega) (by omega) (by omega)
      le_rfl le_rfl hC (by omega) hk
  · have hmem : c ∈ List.range' (b + 2) n 2 := by
      rw [List.mem_range']
      exact ⟨(c - (b + 2)) / 2, by omega, by omega⟩
    have hT := List.all_eq_true.mp hc c hmem
    rcases j with _ | _ | _ | j
    · change tri false a b c c = true at hT
      simp only [tri, Bool.and_eq_true] at hT
      have n1 := node_sound false a b c c 1 12 3 (by omega) (by omega) (by omega) (by omega)
        (by norm_num) hT.1 k hk d hd2 (by omega)
      have n2 := node_sound false a b c c 2 12 3 (by omega) (by omega) (by omega) (by omega)
        (by norm_num) hT.2 k hk d hd2 (by omega)
      simp only [gQ, Bool.false_eq_true, ↓reduceIte] at n1 n2
      push_cast at n1 n2
      exact C_int _ hpos (G_lt_three _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) hk) n1 n2
    · change tri false b a c c = true at hT
      simp only [tri, Bool.and_eq_true] at hT
      have n1 := node_sound false b a c c 1 12 3 (by omega) (by omega) (by omega) (by omega)
        (by norm_num) hT.1 k hk d hd2 (by omega)
      have n2 := node_sound false b a c c 2 12 3 (by omega) (by omega) (by omega) (by omega)
        (by norm_num) hT.2 k hk d hd2 (by omega)
      simp only [gQ, Bool.false_eq_true, ↓reduceIte] at n1 n2
      push_cast at n1 n2
      exact C_int _ hpos (G_lt_three _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) hk) n1 n2
    · change tri false c a b c = true at hT
      simp only [tri, Bool.and_eq_true] at hT
      have n1 := node_sound false c a b c 1 12 3 (by omega) (by omega) (by omega) (by omega)
        (by norm_num) hT.1 k hk d hd2 (by omega)
      have n2 := node_sound false c a b c 2 12 3 (by omega) (by omega) (by omega) (by omega)
        (by norm_num) hT.2 k hk d hd2 (by omega)
      simp only [gQ, Bool.false_eq_true, ↓reduceIte] at n1 n2
      push_cast at n1 n2
      exact C_int _ hpos (G_lt_three _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) hk) n1 n2
    · change tri true a b c c = true at hT
      simp only [tri, Bool.and_eq_true] at hT
      have n1 := node_sound true a b c c 1 12 3 (by omega) (by omega) (by omega) (by omega)
        (by norm_num) hT.1 k hk d hd2 (by omega)
      have n2 := node_sound true a b c c 2 12 3 (by omega) (by omega) (by omega) (by omega)
        (by norm_num) hT.2 k hk d hd2 (by omega)
      simp only [gQ, ↓reduceIte] at n1 n2
      push_cast at n1 n2
      exact C_int _ hpos (G_lt_three _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) hk) n1 n2

-- Starting exponent K and exact exponent.
-- Exponent on the smallest prime a: the prefix lemmas with a starting exponent K, and with the exponent exact.

def triK (a b c K : ℕ) : Bool := node false a b c c 1 24 K && node false a b c c 2 24 K
def exacA (m : Bool) (u v w c0 K T : ℕ) : Bool := geL (aL m u v w K) T || exac m u v w c0 K T
def triE (a b c K : ℕ) : Bool := exacA false a b c c K 1 && exacA false a b c c K 2

/-- `k = K` exactly: `exac` settles every odd `t ≥ c0 + 2`. -/
theorem exac_sound (m : Bool) (u v w c0 T K : ℕ) (hu : 2 ≤ u) (hv : 2 ≤ v) (hw : 2 ≤ w) (hc0 : 2 ≤ c0)
    (h : exac m u v w c0 K T = true) (t : ℕ) (ht2 : t % 2 = 1) (ht : c0 + 2 ≤ t) : gQ m u v w t K ≠ T := by
  simp only [exac, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  rcases h with g1 | ⟨s, -, ⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩
  · exact ((C_ganti m u v w (c0 + 2) t K ht).trans_lt (C_gl m u v w (c0 + 2) K T g1)).ne
  · by_cases hts : t ≤ s
    · exact ((C_gg m u v w s K T hs3).trans_le (C_ganti m u v w t s K hts)).ne'
    · have hst : s + 2 ≤ t := by omega
      exact ((C_ganti m u v w (s + 2) t K hst).trans_lt (C_gl m u v w (s + 2) K T hs4)).ne

theorem exacA_sound (m : Bool) (u v w c0 T K : ℕ) (hu : 2 ≤ u) (hv : 2 ≤ v) (hw : 2 ≤ w) (hc0 : 2 ≤ c0)
    (hK : 1 ≤ K) (h : exacA m u v w c0 K T = true) (t : ℕ) (ht2 : t % 2 = 1) (ht : c0 + 2 ≤ t) :
    gQ m u v w t K ≠ T := by
  simp only [exacA, Bool.or_eq_true] at h
  rcases h with h | h
  · exact ne_of_gt (C_al m u v w K T h hK t K le_rfl)
  · exact exac_sound m u v w c0 T K hu hv hw hc0 h t ht2 ht

/-- Prefix `(a, b)`, all `k ≥ K`. -/
theorem pref0K (a b C0 n T K : ℕ) (ha : 3 ≤ a) (hab : a < b) (hb2 : b % 2 = 1) (hK : 3 ≤ K)
    (hlo : T = 1 ∨ geL (DPR a b K) (T - 1) = true)
    (hU : ltL (DG a b C0 (C0 + 2) K ++ DT a b C0 (C0 + 2) K) T = true)
    (hn : b + 2 + 2 * n = C0) (hc : (List.range' (b + 2) n 2).all (fun c => triK a b c K) = true)
    (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : b < c) (hcd : c < d) (hk : K ≤ k) :
    NI (G a b c d k) := by
  have hpos := G_pos a b c d k
  by_cases hC : C0 ≤ c
  · have hlow : (T : ℚ) - 1 < G a b c d k := by
      rcases hlo with h1 | h1
      · rw [h1]; push_cast; linarith
      · rcases Nat.eq_zero_or_pos T with h0 | h0
        · rw [h0]; push_cast; linarith
        · have h2 := geL_spec _ _ (DPR_pos _ _ _) h1
          rw [← PR_eq, Nat.cast_sub h0] at h2
          push_cast at h2
          calc (T : ℚ) - 1 ≤ PR a b K := h2
            _ < G a b c d K := PR_lt_G _ _ _ _ _
            _ ≤ G a b c d k := G_mono_k _ _ _ _ hk
    refine NI_of_between _ T hlow ?_
    have h3 := ltL_spec _ _ (DGT_pos _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)) hU
    rw [← U_eq _ _ _ _ _ (by omega)] at h3
    calc G a b c d k < U a b c d K := G_lt_U _ _ _ _ (by omega) (by omega) (by omega) (by omega) hk
      _ ≤ U a b C0 (C0 + 2) K := U_anti K (by omega) (by omega) (by omega) (by omega) le_rfl le_rfl hC
          (by omega)
      _ < T := h3
  · have hmem : c ∈ List.range' (b + 2) n 2 := by
      rw [List.mem_range']
      exact ⟨(c - (b + 2)) / 2, by omega, by omega⟩
    have hT := List.all_eq_true.mp hc c hmem
    simp only [triK, Bool.and_eq_true] at hT
    have n1 := node_sound false a b c c 1 24 K (by omega) (by omega) (by omega) (by omega)
      (by omega) hT.1 k hk d hd2 (by omega)
    have n2 := node_sound false a b c c 2 24 K (by omega) (by omega) (by omega) (by omega)
      (by omega) hT.2 k hk d hd2 (by omega)
    simp only [gQ, Bool.false_eq_true, ↓reduceIte] at n1 n2
    push_cast at n1 n2
    exact C_int _ hpos (G_lt_three _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) n1 n2

/-- Prefix `(a, b)`, `k = K` exactly. -/
theorem pref0E (a b C0 n T K : ℕ) (ha : 3 ≤ a) (hab : a < b) (hb2 : b % 2 = 1) (hK : 3 ≤ K)
    (hlo : T = 1 ∨ geL (DPR a b K) (T - 1) = true)
    (hU : ltL (DG a b C0 (C0 + 2) K) T = true)
    (hn : b + 2 + 2 * n = C0) (hc : (List.range' (b + 2) n 2).all (fun c => triE a b c K) = true)
    (c d : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : b < c) (hcd : c < d) :
    NI (G a b c d K) := by
  have hpos := G_pos a b c d K
  by_cases hC : C0 ≤ c
  · have hlow : (T : ℚ) - 1 < G a b c d K := by
      rcases hlo with h1 | h1
      · rw [h1]; push_cast; linarith
      · rcases Nat.eq_zero_or_pos T with h0 | h0
        · rw [h0]; push_cast; linarith
        · have h2 := geL_spec _ _ (DPR_pos _ _ _) h1
          rw [← PR_eq, Nat.cast_sub h0] at h2
          push_cast at h2
          calc (T : ℚ) - 1 ≤ PR a b K := h2
            _ < G a b c d K := PR_lt_G _ _ _ _ _
    refine NI_of_between _ T hlow ?_
    have h3 := ltL_spec _ _ (DG_pos _ _ _ _ _) hU
    rw [← G_eq] at h3
    calc G a b c d K ≤ G a b C0 (C0 + 2) K := G_anti K le_rfl le_rfl hC (by omega)
      _ < T := h3
  · have hmem : c ∈ List.range' (b + 2) n 2 := by
      rw [List.mem_range']
      exact ⟨(c - (b + 2)) / 2, by omega, by omega⟩
    have hT := List.all_eq_true.mp hc c hmem
    simp only [triE, Bool.and_eq_true] at hT
    have n1 := exacA_sound false a b c c 1 K (by omega) (by omega) (by omega) (by omega) (by omega)
      hT.1 d hd2 (by omega)
    have n2 := exacA_sound false a b c c 2 K (by omega) (by omega) (by omega) (by omega) (by omega)
      hT.2 d hd2 (by omega)
    simp only [gQ, Bool.false_eq_true, ↓reduceIte] at n1 n2
    push_cast at n1 n2
    exact C_int _ hpos (G_lt_three _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) hK) n1 n2

/-- One uniform bound for all `k ≥ 3` (exponent on `a`). -/
theorem big0 (a0 b0 c0 d0 a b c d k : ℕ) (h : ltL (DG a0 b0 c0 d0 3 ++ DT a0 b0 c0 d0 3) 1 = true)
    (h2a : 2 ≤ a0) (h2b : 2 ≤ b0) (h2c : 2 ≤ c0) (h2d : 2 ≤ d0)
    (ha : a0 ≤ a) (hb : b0 ≤ b) (hc : c0 ≤ c) (hd : d0 ≤ d) (hk : 3 ≤ k) : NI (G a b c d k) := by
  refine NI_of_between _ 1 ?_ ?_
  · have := G_pos a b c d k
    push_cast; linarith
  · exact C_big a b c d a0 b0 c0 d0 k 1 h h2a (by omega) (by omega) (by omega) ha hb hc hd hk

theorem all_split (f : ℕ → Bool) (s m n : ℕ) (h1 : (List.range' s m 2).all f = true)
    (h2 : (List.range' (s + 2 * m) n 2).all f = true) : (List.range' s (m + n) 2).all f = true := by
  rw [List.all_eq_true] at *
  intro x hx
  rw [List.mem_range'] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  rcases Nat.lt_or_ge i m with h | h
  · exact h1 _ (List.mem_range'.2 ⟨i, h, rfl⟩)
  · exact h2 _ (List.mem_range'.2 ⟨i - m, by omega, by omega⟩)

set_option maxHeartbeats 4000000 in
theorem r0_3_5_3 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 5 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 3 5 c d k) :=
  pref0K 3 5 7 0 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr (by decide +kernel))
    (by decide +kernel) (by norm_num) (by decide +kernel) c d k hc2 hd2 hbc hcd hk

theorem p0_3_5 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 5 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 3 5 c d k) := by
  exact r0_3_5_3 c d k hc2 hd2 hbc hcd (by omega)

set_option maxHeartbeats 4000000 in
theorem r0_3_7_3 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 7 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 3 7 c d k) :=
  pref0K 3 7 9 0 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr (by decide +kernel))
    (by decide +kernel) (by norm_num) (by decide +kernel) c d k hc2 hd2 hbc hcd hk

theorem p0_3_7 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 7 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 3 7 c d k) := by
  exact r0_3_7_3 c d k hc2 hd2 hbc hcd (by omega)

set_option maxHeartbeats 4000000 in
theorem r0_3_11_3 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 11 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 3 11 c d k) :=
  pref0K 3 11 13 0 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr (by decide +kernel))
    (by decide +kernel) (by norm_num) (by decide +kernel) c d k hc2 hd2 hbc hcd hk

theorem p0_3_11 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 11 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 3 11 c d k) := by
  exact r0_3_11_3 c d k hc2 hd2 hbc hcd (by omega)

set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_0 : (List.range' 15 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_1 : (List.range' 31 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_2 : (List.range' 47 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_3 : (List.range' 63 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_4 : (List.range' 79 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_5 : (List.range' 95 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_6 : (List.range' 111 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_7 : (List.range' 127 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_8 : (List.range' 143 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_9 : (List.range' 159 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_10 : (List.range' 175 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_11 : (List.range' 191 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_12 : (List.range' 207 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_13 : (List.range' 223 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_14 : (List.range' 239 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_15 : (List.range' 255 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_16 : (List.range' 271 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_17 : (List.range' 287 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_18 : (List.range' 303 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_19 : (List.range' 319 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_20 : (List.range' 335 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_21 : (List.range' 351 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_22 : (List.range' 367 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_23 : (List.range' 383 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_24 : (List.range' 399 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_25 : (List.range' 415 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_26 : (List.range' 431 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_27 : (List.range' 447 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_28 : (List.range' 463 8 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_13_3_exact_29 : (List.range' 479 4 2).all (fun c => triE 3 13 c 3) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem e0_3_13_3 (c d : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 13 < c) (hcd : c < d) :
    NI (G 3 13 c d 3) :=
  pref0E 3 13 487 236 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
    (by decide +kernel) (by norm_num) (all_split _ 15 8 228 h0_3_13_3_exact_0 (all_split _ 31 8 220 h0_3_13_3_exact_1 (all_split _ 47 8 212 h0_3_13_3_exact_2 (all_split _ 63 8 204 h0_3_13_3_exact_3 (all_split _ 79 8 196 h0_3_13_3_exact_4 (all_split _ 95 8 188 h0_3_13_3_exact_5 (all_split _ 111 8 180 h0_3_13_3_exact_6 (all_split _ 127 8 172 h0_3_13_3_exact_7 (all_split _ 143 8 164 h0_3_13_3_exact_8 (all_split _ 159 8 156 h0_3_13_3_exact_9 (all_split _ 175 8 148 h0_3_13_3_exact_10 (all_split _ 191 8 140 h0_3_13_3_exact_11 (all_split _ 207 8 132 h0_3_13_3_exact_12 (all_split _ 223 8 124 h0_3_13_3_exact_13 (all_split _ 239 8 116 h0_3_13_3_exact_14 (all_split _ 255 8 108 h0_3_13_3_exact_15 (all_split _ 271 8 100 h0_3_13_3_exact_16 (all_split _ 287 8 92 h0_3_13_3_exact_17 (all_split _ 303 8 84 h0_3_13_3_exact_18 (all_split _ 319 8 76 h0_3_13_3_exact_19 (all_split _ 335 8 68 h0_3_13_3_exact_20 (all_split _ 351 8 60 h0_3_13_3_exact_21 (all_split _ 367 8 52 h0_3_13_3_exact_22 (all_split _ 383 8 44 h0_3_13_3_exact_23 (all_split _ 399 8 36 h0_3_13_3_exact_24 (all_split _ 415 8 28 h0_3_13_3_exact_25 (all_split _ 431 8 20 h0_3_13_3_exact_26 (all_split _ 447 8 12 h0_3_13_3_exact_27 (all_split _ 463 8 4 h0_3_13_3_exact_28 h0_3_13_3_exact_29))))))))))))))))))))))))))))) c d hc2 hd2 hbc hcd

set_option maxHeartbeats 4000000 in
theorem r0_3_13_4 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 13 < c) (hcd : c < d)
    (hk : 4 ≤ k) : NI (G 3 13 c d k) :=
  pref0K 3 13 15 0 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr (by decide +kernel))
    (by decide +kernel) (by norm_num) (by decide +kernel) c d k hc2 hd2 hbc hcd hk

theorem p0_3_13 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 13 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 3 13 c d k) := by
  rcases Nat.eq_or_lt_of_le (show 3 ≤ k by omega) with h | h
  · subst h
    exact e0_3_13_3 c d hc2 hd2 hbc hcd
  exact r0_3_13_4 c d k hc2 hd2 hbc hcd (by omega)

set_option maxHeartbeats 4000000 in
theorem h0_3_17_3_ge_0 : (List.range' 19 8 2).all (fun c => triK 3 17 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_17_3_ge_1 : (List.range' 35 8 2).all (fun c => triK 3 17 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_17_3_ge_2 : (List.range' 51 8 2).all (fun c => triK 3 17 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_17_3_ge_3 : (List.range' 67 8 2).all (fun c => triK 3 17 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_17_3_ge_4 : (List.range' 83 8 2).all (fun c => triK 3 17 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_17_3_ge_5 : (List.range' 99 8 2).all (fun c => triK 3 17 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_17_3_ge_6 : (List.range' 115 8 2).all (fun c => triK 3 17 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_17_3_ge_7 : (List.range' 131 8 2).all (fun c => triK 3 17 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_17_3_ge_8 : (List.range' 147 8 2).all (fun c => triK 3 17 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_17_3_ge_9 : (List.range' 163 8 2).all (fun c => triK 3 17 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_17_3_ge_10 : (List.range' 179 8 2).all (fun c => triK 3 17 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_17_3_ge_11 : (List.range' 195 8 2).all (fun c => triK 3 17 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_17_3_ge_12 : (List.range' 211 8 2).all (fun c => triK 3 17 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_17_3_ge_13 : (List.range' 227 8 2).all (fun c => triK 3 17 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_17_3_ge_14 : (List.range' 243 8 2).all (fun c => triK 3 17 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_17_3_ge_15 : (List.range' 259 8 2).all (fun c => triK 3 17 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_17_3_ge_16 : (List.range' 275 4 2).all (fun c => triK 3 17 c 3) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem r0_3_17_3 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 17 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 3 17 c d k) :=
  pref0K 3 17 283 132 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
    (by decide +kernel) (by norm_num) (all_split _ 19 8 124 h0_3_17_3_ge_0 (all_split _ 35 8 116 h0_3_17_3_ge_1 (all_split _ 51 8 108 h0_3_17_3_ge_2 (all_split _ 67 8 100 h0_3_17_3_ge_3 (all_split _ 83 8 92 h0_3_17_3_ge_4 (all_split _ 99 8 84 h0_3_17_3_ge_5 (all_split _ 115 8 76 h0_3_17_3_ge_6 (all_split _ 131 8 68 h0_3_17_3_ge_7 (all_split _ 147 8 60 h0_3_17_3_ge_8 (all_split _ 163 8 52 h0_3_17_3_ge_9 (all_split _ 179 8 44 h0_3_17_3_ge_10 (all_split _ 195 8 36 h0_3_17_3_ge_11 (all_split _ 211 8 28 h0_3_17_3_ge_12 (all_split _ 227 8 20 h0_3_17_3_ge_13 (all_split _ 243 8 12 h0_3_17_3_ge_14 (all_split _ 259 8 4 h0_3_17_3_ge_15 h0_3_17_3_ge_16)))))))))))))))) c d k hc2 hd2 hbc hcd hk

theorem p0_3_17 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 17 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 3 17 c d k) := by
  exact r0_3_17_3 c d k hc2 hd2 hbc hcd (by omega)

set_option maxHeartbeats 4000000 in
theorem h0_3_19_3_ge_0 : (List.range' 21 8 2).all (fun c => triK 3 19 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_19_3_ge_1 : (List.range' 37 8 2).all (fun c => triK 3 19 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_19_3_ge_2 : (List.range' 53 8 2).all (fun c => triK 3 19 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_19_3_ge_3 : (List.range' 69 8 2).all (fun c => triK 3 19 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_19_3_ge_4 : (List.range' 85 8 2).all (fun c => triK 3 19 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_19_3_ge_5 : (List.range' 101 8 2).all (fun c => triK 3 19 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_19_3_ge_6 : (List.range' 117 8 2).all (fun c => triK 3 19 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_19_3_ge_7 : (List.range' 133 8 2).all (fun c => triK 3 19 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_19_3_ge_8 : (List.range' 149 5 2).all (fun c => triK 3 19 c 3) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem r0_3_19_3 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 19 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 3 19 c d k) :=
  pref0K 3 19 159 69 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
    (by decide +kernel) (by norm_num) (all_split _ 21 8 61 h0_3_19_3_ge_0 (all_split _ 37 8 53 h0_3_19_3_ge_1 (all_split _ 53 8 45 h0_3_19_3_ge_2 (all_split _ 69 8 37 h0_3_19_3_ge_3 (all_split _ 85 8 29 h0_3_19_3_ge_4 (all_split _ 101 8 21 h0_3_19_3_ge_5 (all_split _ 117 8 13 h0_3_19_3_ge_6 (all_split _ 133 8 5 h0_3_19_3_ge_7 h0_3_19_3_ge_8)))))))) c d k hc2 hd2 hbc hcd hk

theorem p0_3_19 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 19 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 3 19 c d k) := by
  exact r0_3_19_3 c d k hc2 hd2 hbc hcd (by omega)

set_option maxHeartbeats 4000000 in
theorem h0_3_23_3_ge_0 : (List.range' 25 8 2).all (fun c => triK 3 23 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_23_3_ge_1 : (List.range' 41 8 2).all (fun c => triK 3 23 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_23_3_ge_2 : (List.range' 57 8 2).all (fun c => triK 3 23 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_23_3_ge_3 : (List.range' 73 8 2).all (fun c => triK 3 23 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_23_3_ge_4 : (List.range' 89 3 2).all (fun c => triK 3 23 c 3) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem r0_3_23_3 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 23 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 3 23 c d k) :=
  pref0K 3 23 95 35 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
    (by decide +kernel) (by norm_num) (all_split _ 25 8 27 h0_3_23_3_ge_0 (all_split _ 41 8 19 h0_3_23_3_ge_1 (all_split _ 57 8 11 h0_3_23_3_ge_2 (all_split _ 73 8 3 h0_3_23_3_ge_3 h0_3_23_3_ge_4)))) c d k hc2 hd2 hbc hcd hk

theorem p0_3_23 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 23 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 3 23 c d k) := by
  exact r0_3_23_3 c d k hc2 hd2 hbc hcd (by omega)

set_option maxHeartbeats 4000000 in
theorem h0_3_29_3_ge_0 : (List.range' 31 8 2).all (fun c => triK 3 29 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_29_3_ge_1 : (List.range' 47 8 2).all (fun c => triK 3 29 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_29_3_ge_2 : (List.range' 63 3 2).all (fun c => triK 3 29 c 3) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem r0_3_29_3 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 29 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 3 29 c d k) :=
  pref0K 3 29 69 19 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
    (by decide +kernel) (by norm_num) (all_split _ 31 8 11 h0_3_29_3_ge_0 (all_split _ 47 8 3 h0_3_29_3_ge_1 h0_3_29_3_ge_2)) c d k hc2 hd2 hbc hcd hk

theorem p0_3_29 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 29 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 3 29 c d k) := by
  exact r0_3_29_3 c d k hc2 hd2 hbc hcd (by omega)

set_option maxHeartbeats 4000000 in
theorem h0_3_31_3_ge_0 : (List.range' 33 8 2).all (fun c => triK 3 31 c 3) = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem h0_3_31_3_ge_1 : (List.range' 49 7 2).all (fun c => triK 3 31 c 3) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem r0_3_31_3 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 31 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 3 31 c d k) :=
  pref0K 3 31 63 15 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
    (by decide +kernel) (by norm_num) (all_split _ 33 8 7 h0_3_31_3_ge_0 h0_3_31_3_ge_1) c d k hc2 hd2 hbc hcd hk

theorem p0_3_31 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 31 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 3 31 c d k) := by
  exact r0_3_31_3 c d k hc2 hd2 hbc hcd (by omega)

set_option maxHeartbeats 4000000 in
theorem r0_3_37_3 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 37 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 3 37 c d k) :=
  pref0K 3 37 55 8 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
    (by decide +kernel) (by norm_num) (by decide +kernel) c d k hc2 hd2 hbc hcd hk

theorem p0_3_37 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 37 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 3 37 c d k) := by
  exact r0_3_37_3 c d k hc2 hd2 hbc hcd (by omega)

set_option maxHeartbeats 4000000 in
theorem r0_3_41_3 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 41 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 3 41 c d k) :=
  pref0K 3 41 51 4 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
    (by decide +kernel) (by norm_num) (by decide +kernel) c d k hc2 hd2 hbc hcd hk

theorem p0_3_41 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 41 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 3 41 c d k) := by
  exact r0_3_41_3 c d k hc2 hd2 hbc hcd (by omega)

set_option maxHeartbeats 4000000 in
theorem r0_3_43_3 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 43 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 3 43 c d k) :=
  pref0K 3 43 49 2 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
    (by decide +kernel) (by norm_num) (by decide +kernel) c d k hc2 hd2 hbc hcd hk

theorem p0_3_43 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 43 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 3 43 c d k) := by
  exact r0_3_43_3 c d k hc2 hd2 hbc hcd (by omega)

set_option maxHeartbeats 4000000 in
theorem r0_5_7_3 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 7 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 5 7 c d k) :=
  pref0K 5 7 23 7 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
    (by decide +kernel) (by norm_num) (by decide +kernel) c d k hc2 hd2 hbc hcd hk

theorem p0_5_7 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 7 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 5 7 c d k) := by
  exact r0_5_7_3 c d k hc2 hd2 hbc hcd (by omega)

set_option maxHeartbeats 4000000 in
theorem r0_5_11_3 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 11 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 5 11 c d k) :=
  pref0K 5 11 15 1 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
    (by decide +kernel) (by norm_num) (by decide +kernel) c d k hc2 hd2 hbc hcd hk

theorem p0_5_11 (c d k : ℕ) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1) (hbc : 11 < c) (hcd : c < d)
    (hk : 3 ≤ k) : NI (G 5 11 c d k) := by
  exact r0_5_11_3 c d k hc2 hd2 hbc hcd (by omega)

theorem q0_3 (b c d k : ℕ) (hb : b.Prime) (hab : 3 < b) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1)
    (hbc : b < c) (hcd : c < d) (hk : 3 ≤ k) : NI (G 3 b c d k) := by
  rcases Nat.lt_or_ge b 47 with h | h
  · have hb' : b = 5 ∨ b = 7 ∨ b = 11 ∨ b = 13 ∨ b = 17 ∨ b = 19 ∨ b = 23 ∨ b = 29 ∨ b = 31 ∨ b = 37 ∨ b = 41 ∨ b = 43 := by
      interval_cases b <;> first | decide | exact absurd hb (by norm_num)
    rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p0_3_5 c d k hc2 hd2 hbc hcd hk
    · exact p0_3_7 c d k hc2 hd2 hbc hcd hk
    · exact p0_3_11 c d k hc2 hd2 hbc hcd hk
    · exact p0_3_13 c d k hc2 hd2 hbc hcd hk
    · exact p0_3_17 c d k hc2 hd2 hbc hcd hk
    · exact p0_3_19 c d k hc2 hd2 hbc hcd hk
    · exact p0_3_23 c d k hc2 hd2 hbc hcd hk
    · exact p0_3_29 c d k hc2 hd2 hbc hcd hk
    · exact p0_3_31 c d k hc2 hd2 hbc hcd hk
    · exact p0_3_37 c d k hc2 hd2 hbc hcd hk
    · exact p0_3_41 c d k hc2 hd2 hbc hcd hk
    · exact p0_3_43 c d k hc2 hd2 hbc hcd hk
  · exact big0 3 47 49 51 3 b c d k (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) le_rfl h (by omega) (by omega) hk

theorem q0_5 (b c d k : ℕ) (hb : b.Prime) (hab : 5 < b) (hc2 : c % 2 = 1) (hd2 : d % 2 = 1)
    (hbc : b < c) (hcd : c < d) (hk : 3 ≤ k) : NI (G 5 b c d k) := by
  rcases Nat.lt_or_ge b 13 with h | h
  · have hb' : b = 7 ∨ b = 11 := by
      interval_cases b <;> first | decide | exact absurd hb (by norm_num)
    rcases hb' with rfl | rfl
    · exact p0_5_7 c d k hc2 hd2 hbc hcd hk
    · exact p0_5_11 c d k hc2 hd2 hbc hcd hk
  · exact big0 5 13 15 17 5 b c d k (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) le_rfl h (by omega) (by omega) hk

theorem odd_of_prime {p : ℕ} (hp : p.Prime) (tp : 2 < p) : p % 2 = 1 := by
  rcases hp.eq_two_or_odd with h | h <;> omega

theorem fam0 (a b c d k : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (ta : 2 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hk : 3 ≤ k) (z : ℤ) :
    ∑ m ∈ ((a ^ k * b * c * d : ℕ)).divisors, (1 : ℚ) / ((m : ℚ) + 1) ≠ z := by
  rw [sum_eq a b c d k ha hb hc hd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have a2 := odd_of_prime ha ta
  have b2 := odd_of_prime hb (by omega)
  have c2 := odd_of_prime hc (by omega)
  have d2 := odd_of_prime hd (by omega)
  rcases Nat.lt_or_ge a 7 with h | h
  · have ha' : a = 3 ∨ a = 5 := by
      interval_cases a <;> first | decide | exact absurd ha (by norm_num)
    rcases ha' with rfl | rfl
    · exact q0_3 b c d k hb hab c2 d2 hbc hcd hk z
    · exact q0_5 b c d k hb hab c2 d2 hbc hcd hk z
  · exact big0 7 9 11 13 a b c d k (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h (by omega) (by omega) (by omega) hk z

end OMA315770K0

theorem OMA.solution : OMA.R_mo_315770_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro a b c d k ha hb hc hd ta hab hbc hcd hk z
  exact OMA315770K0.fam0 a b c d k ha hb hc hd ta hab hbc hcd hk z
