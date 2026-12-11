import Mathlib

-- ===== ThmAStatement =====




/-!
# Theorem A: statement

A *closed squarefree configuration* is a finite set `Q` of odd primes such that, writing
`m = ∏ p` and `σ*(m) = ∏ (p+1)` (the unitary divisor sum of the squarefree number `m`),
the odd part of `σ*(m)` divides `m`.  Equivalently: `σ*(m) ∣ 2^B * m` for some `B`.

`rho Q = ∏ (1 + 1/p) = σ*(m)/m`.

Theorem A: `rho Q` is never `2`, and stays away from `2` by explicit amounts on both sides.
(If `2^a * m` is unitary perfect with `m` odd squarefree, then the prime set of `m` is closed
and `rho = 2 - 2/(2^a+1)`.)
-/

namespace ThmA

open Finset

/-- `Q` is a set of odd primes and the odd part of `∏ (p+1)` divides `∏ p`. -/
def Closed (Q : Finset ℕ) : Prop :=
  (∀ p ∈ Q, p.Prime ∧ p ≠ 2) ∧ ∃ B : ℕ, (∏ p ∈ Q, (p + 1)) ∣ 2 ^ B * ∏ p ∈ Q, p

/-- `σ*(m)/m` for `m = ∏_{p ∈ Q} p`. -/
def rho (Q : Finset ℕ) : ℚ := ∏ p ∈ Q, (1 + 1 / (p : ℚ))

/-- Theorem A. -/
def TheoremA : Prop :=
  ∀ Q : Finset ℕ, Closed Q →
    rho Q ≠ 2 ∧
    (rho Q < 2 → 2 - rho Q > 1 / 17645000000) ∧
    (rho Q > 2 → rho Q - 2 ≥
      3279440713572311808638054941250 / 10889035739830310474041831533497555295967)

end ThmA


-- ===== ThmAGrahamStatement =====



/-!
# Graham's theorem (1989): statement

Unitary perfect numbers whose odd part is squarefree are exactly 6, 60 and 87360.
The definitions of `properUnitaryDivisors` and `IsUnitaryPerfect` are copied verbatim from
`FormalConjectures/ErdosProblems/1052.lean`.
-/

namespace ThmA

/-- A proper unitary divisor of `n` is a divisor `d` of `n` such that `d` is coprime to `n/d`,
and `d < n`. -/
def properUnitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Ico 1 n | d ∣ n ∧ d.Coprime (n / d)}

/-- `n > 0` is unitary perfect if it is the sum of its proper unitary divisors. -/
def IsUnitaryPerfect (n : ℕ) : Prop :=
  ∑ i ∈ properUnitaryDivisors n, i = n ∧ 0 < n

/-- Graham's theorem: if `n = 2^a * m` is unitary perfect with `m` odd and squarefree,
then `n ∈ {6, 60, 87360}`. -/
def GrahamTheorem : Prop :=
  ∀ n a m : ℕ, IsUnitaryPerfect n → n = 2 ^ a * m → Odd m → Squarefree m →
    n = 6 ∨ n = 60 ∨ n = 87360

end ThmA


-- ===== UPNBasic =====




/-!
# Basic facts about the unitary divisor sum, for general `n`

`UPN.sigmaStar n = ∑ {d ∣ n, gcd(d, n/d) = 1} d`.  For a unitary perfect `n` (definition
`ThmA.IsUnitaryPerfect`, copied from formal-conjectures) `sigmaStar n = 2 n`; `sigmaStar` is
multiplicative on coprime arguments and `sigmaStar (p^e) = p^e + 1`.  Consequently for every
prime `p ∣ n` the "component" `p^(v_p n)` satisfies `p^(v_p n) + 1 ∣ sigmaStar n`, and two distinct
components give `(p^(v_p n) + 1) (q^(v_q n) + 1) ∣ sigmaStar n`.

(The first two lemmas repeat `ThmA.sigmaStar_of_perfect` and `ThmA.sigmaStar_mul` from
`ThmAGraham.lean`, so that this file does not need the whole of Mathlib.)
-/

namespace UPN

open ThmA (IsUnitaryPerfect properUnitaryDivisors)

def sigmaStar (n : ℕ) : ℕ := ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d

theorem sigmaStar_of_perfect {n : ℕ} (h : IsUnitaryPerfect n) : sigmaStar n = 2 * n := by
  obtain ⟨hs, hn⟩ := h
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (properUnitaryDivisors n) := by
    ext d
    simp only [properUnitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, _⟩, hc⟩
      have hle := Nat.le_of_dvd hn hd
      have hpos := Nat.pos_of_dvd_of_pos hd hn
      by_cases hdn : d = n
      · exact Or.inl hdn
      · exact Or.inr ⟨⟨hpos, by omega⟩, hd, hc⟩
    · rintro (hdn | ⟨⟨_, _⟩, hd, hc⟩)
      · rw [hdn]
        refine ⟨⟨dvd_refl _, by omega⟩, ?_⟩
        rw [Nat.div_self hn]
        exact Nat.coprime_one_right _
      · exact ⟨⟨hd, by omega⟩, hc⟩
  have hnot : n ∉ properUnitaryDivisors n := by
    simp [properUnitaryDivisors]
  unfold sigmaStar
  rw [hset, Finset.sum_insert hnot, hs]
  ring

theorem sigmaStar_mul {u v : ℕ} (huv : Nat.Coprime u v) (hu : 0 < u) (hv : 0 < v) :
    sigmaStar (u * v) = sigmaStar u * sigmaStar v := by
  unfold sigmaStar
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun p _ => p.1 * p.2)
  · rintro ⟨d1, d2⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨⟨h1, _⟩, c1⟩, ⟨⟨h2, _⟩, c2⟩⟩ := hp
    refine ⟨⟨mul_dvd_mul h1 h2, by positivity⟩, ?_⟩
    rw [Nat.mul_div_mul_comm h1 h2]
    have c12 : Nat.Coprime d1 (v / d2) :=
      Nat.Coprime.coprime_dvd_left h1 (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd h2) huv)
    have c21 : Nat.Coprime d2 (u / d1) :=
      Nat.Coprime.coprime_dvd_left h2
        (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd h1) huv.symm)
    exact Nat.coprime_mul_iff_left.2
      ⟨Nat.coprime_mul_iff_right.2 ⟨c1, c12⟩, Nat.coprime_mul_iff_right.2 ⟨c21, c2⟩⟩
  · rintro ⟨d1, d2⟩ hp ⟨e1, e2⟩ hq heq
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hp hq
    obtain ⟨⟨⟨hd1, _⟩, _⟩, ⟨⟨hd2, _⟩, _⟩⟩ := hp
    obtain ⟨⟨⟨he1, _⟩, _⟩, ⟨⟨he2, _⟩, _⟩⟩ := hq
    have heq' : d1 * d2 = e1 * e2 := heq
    have cde : Nat.Coprime d1 e2 :=
      Nat.Coprime.coprime_dvd_left hd1 (Nat.Coprime.coprime_dvd_right he2 huv)
    have ced : Nat.Coprime e1 d2 :=
      Nat.Coprime.coprime_dvd_left he1 (Nat.Coprime.coprime_dvd_right hd2 huv)
    have h1 : d1 ∣ e1 := cde.dvd_of_dvd_mul_right (heq' ▸ dvd_mul_right d1 d2)
    have h2 : e1 ∣ d1 := ced.dvd_of_dvd_mul_right (heq'.symm ▸ dvd_mul_right e1 e2)
    have h3 : d1 = e1 := Nat.dvd_antisymm h1 h2
    have hd1pos : 0 < d1 := Nat.pos_of_dvd_of_pos hd1 hu
    rw [h3] at heq' hd1pos
    have h4 : d2 = e2 := Nat.eq_of_mul_eq_mul_left hd1pos heq'
    rw [h3, h4]
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hd, _⟩, hc⟩ := hd
    obtain ⟨d1, d2, h1, h2, rfl⟩ := (Nat.dvd_mul).1 hd
    rw [Nat.mul_div_mul_comm h1 h2] at hc
    obtain ⟨ca, cb⟩ := Nat.coprime_mul_iff_left.1 hc
    refine ⟨(d1, d2), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨⟨h1, hu.ne'⟩, (Nat.coprime_mul_iff_right.1 ca).1⟩,
      ⟨⟨h2, hv.ne'⟩, (Nat.coprime_mul_iff_right.1 cb).2⟩⟩
  · intro p _
    rfl

theorem sigmaStar_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    sigmaStar (p ^ a) = p ^ a + 1 := by
  have hp2 := hp.two_le
  have h2a : p ≤ p ^ a := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
  have hpa0 : p ^ a ≠ 0 := (pow_pos hp.pos a).ne'
  have hset : (p ^ a).divisors.filter (fun d : ℕ => Nat.Coprime d (p ^ a / d)) = {1, p ^ a} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, _⟩, hc⟩
      obtain ⟨i, hi, hdi⟩ := (Nat.dvd_prime_pow hp).1 hd
      rw [hdi, Nat.pow_div hi hp.pos] at hc
      by_cases h0 : i = 0
      · left; rw [hdi, h0]; rfl
      · by_cases hia : i = a
        · right; rw [hdi, hia]
        · exfalso
          have hx : p ∣ p ^ i := dvd_pow_self p h0
          have hy : p ∣ p ^ (a - i) := dvd_pow_self p (by omega)
          have hg := Nat.dvd_gcd hx hy
          have hc' : Nat.gcd (p ^ i) (p ^ (a - i)) = 1 := hc
          rw [hc'] at hg
          exact hp.one_lt.ne' (Nat.dvd_one.1 hg)
    · rintro (hd | hd)
      · rw [hd]
        exact ⟨⟨one_dvd _, hpa0⟩, Nat.coprime_one_left _⟩
      · rw [hd]
        refine ⟨⟨dvd_refl _, hpa0⟩, ?_⟩
        rw [Nat.div_self (Nat.pos_of_ne_zero hpa0)]
        exact Nat.coprime_one_right _
  unfold sigmaStar
  rw [hset, Finset.sum_pair (by omega)]
  ring

/-- the component `p^(v_p n)` of `n` contributes the factor `p^(v_p n) + 1` to `σ*(n)` -/
theorem comp_dvd {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n) :
    p ^ n.factorization p + 1 ∣ sigmaStar n := by
  have hk : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hn.ne' hpn
  have hcop : Nat.Coprime (p ^ n.factorization p) (n / p ^ n.factorization p) :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp hn.ne')
  have hm : 0 < n / p ^ n.factorization p := Nat.ordCompl_pos p hn.ne'
  have he : p ^ n.factorization p * (n / p ^ n.factorization p) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n p
  have hs := sigmaStar_mul hcop (pow_pos hp.pos _) hm
  rw [he, sigmaStar_prime_pow hp hk] at hs
  rw [hs]
  exact dvd_mul_right _ _

/-- two distinct components -/
theorem comp2_dvd {n p q : ℕ} (hn : 0 < n) (hp : p.Prime) (hq : q.Prime) (hpn : p ∣ n)
    (hqn : q ∣ n) (hpq : p ≠ q) :
    (p ^ n.factorization p + 1) * (q ^ n.factorization q + 1) ∣ sigmaStar n := by
  have hk : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hn.ne' hpn
  have hcop : Nat.Coprime (p ^ n.factorization p) (n / p ^ n.factorization p) :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp hn.ne')
  have hm : 0 < n / p ^ n.factorization p := Nat.ordCompl_pos p hn.ne'
  have he : p ^ n.factorization p * (n / p ^ n.factorization p) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n p
  have hs := sigmaStar_mul hcop (pow_pos hp.pos _) hm
  rw [he, sigmaStar_prime_pow hp hk] at hs
  have hqm : q ∣ n / p ^ n.factorization p := by
    have hc : Nat.Coprime q (p ^ n.factorization p) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes hq hp).2 hpq.symm)
    have hqn' : q ∣ p ^ n.factorization p * (n / p ^ n.factorization p) := by rw [he]; exact hqn
    exact hc.dvd_of_dvd_mul_left hqn'
  have hfq : (n / p ^ n.factorization p).factorization q = n.factorization q := by
    rw [Nat.factorization_ordCompl n p]
    exact Finsupp.erase_ne hpq.symm
  have h2 := comp_dvd hm hq hqm
  rw [hfq] at h2
  rw [hs]
  exact mul_dvd_mul_left _ h2

end UPN


-- ===== ThmAChecker =====
/-!
# Theorem A: the certificate checker (no Mathlib; only core `Nat` and `List` operations)

A certificate is a binary tree.  A node is checked against a state `(rts, n, d, L)`:
`rts` = roots of the truncated configuration `Q ∩ [1, L)`, `n = ∏ (p+1)`, `d = ∏ p` over it.

* `U`  : `n/d > 2` and `n/d - 2 ≥ UN/UD`.
* `T`  : the tail bound certifies `rho < 2 - 1/NN`.
* `A L' ws t` : every candidate prime `2^b * ∏ S - 1` (`S ⊆ rts`) in `[L, L')` has a nontrivial
  divisor listed in `ws`; continue with `t` at level `L'`.
* `K S b t1 t2` : `L = 2^b * ∏ S - 1` is a candidate; `t1` handles `L ∈ Q`, `t2` handles `L ∉ Q`.
-/

namespace ThmA

inductive Cert where
  | U : Cert
  | T : Cert
  | A (L' : Nat) (ws : List Nat) (t : Cert) : Cert
  | K (S : List Nat) (b : Nat) (t1 t2 : Cert) : Cert

def lprod : List Nat → Nat
  | [] => 1
  | a :: l => a * lprod l

def subl : List Nat → List (List Nat)
  | [] => [[]]
  | a :: l => subl l ++ (subl l).map (fun s => a :: s)

def NN : Nat := 17645000000
def UN : Nat := 3279440713572311808638054941250
def UD : Nat := 10889035739830310474041831533497555295967

def TnOf (rts : List Nat) (L : Nat) : Nat := lprod (rts.map (fun r => max L (2 * r - 1) + 1))
def TdOf (rts : List Nat) (L : Nat) : Nat := lprod (rts.map (fun r => max L (2 * r - 1) - 1))

def tailOk (rts : List Nat) (n d L : Nat) : Bool :=
  decide (4 ≤ L) &&
  decide (n * (2 ^ (Nat.log2 L + 1) * TnOf rts L) * NN
      < (2 * NN - 1) * d * ((2 ^ (Nat.log2 L + 1) - 4) * TdOf rts L))

def candTest (y L L' : Nat) (ws : List Nat) : Bool :=
  !(decide (L ≤ y) && decide (y < L')) ||
    ws.any fun f => decide (1 < f) && decide (f < y) && (y % f == 0)

/-- tests the candidates `2^b * D - 1` for `b = B, B-1, …`, stopping once `2^b * D ≤ L`. -/
def candLoop (D L L' : Nat) (ws : List Nat) : Nat → Bool
  | 0 => candTest (2 ^ 0 * D - 1) L L' ws
  | b + 1 => decide (2 ^ (b + 1) * D ≤ L) ||
      (candTest (2 ^ (b + 1) * D - 1) L L' ws && candLoop D L L' ws b)

def candOk (rts : List Nat) (L L' : Nat) (ws : List Nat) : Bool :=
  (subl rts).all fun S => candLoop (lprod S) L L' ws (Nat.log2 (L' / lprod S) + 1)

def check : Cert → List Nat → Nat → Nat → Nat → Bool
  | .U, _, n, d, _ => decide (2 * d < n) && decide (UN * d ≤ (n - 2 * d) * UD)
  | .T, rts, n, d, L => tailOk rts n d L
  | .A L' ws t, rts, n, d, L => decide (L ≤ L') && candOk rts L L' ws && check t rts n d L'
  | .K S b t1 t2, rts, n, d, L =>
      (2 ^ b * lprod S == L + 1) && S.all (fun s => rts.contains s) &&
      check t1 (rts.filter (fun r => !S.contains r) ++ [L]) (n * (L + 1)) (d * L) (L + 1) &&
      check t2 rts n d (L + 1)

end ThmA


-- ===== ClassifyChecker =====


/-!
# Finite classification step: the checker (no Mathlib; core `Nat`/`List` only)

Setting: `n = 2^a z^e m` unitary perfect, `m` odd squarefree, `z` an odd prime not dividing `m`,
`Q` = primes of `m`.  Then `cA a * (z^e + 1) * ∏_{p∈Q} (p+1) = 2^(a+1) z^e ∏_{p∈Q} p` with `cA 0 = 1`,
`cA a = 2^a + 1` (`a ≥ 1`).  For each `a ≤ A` a chase `F` lists primes forced into `Q` (each divides
the running product `acc`), and ends with
* `X q` : an odd prime `q ≠ z` with `q² ∣ acc` (impossible),
* `Z`   : `z^(e+1) ∣ acc` (impossible),
* `C u v` : `acc = 2^u z^v ∏ F`; then `Q = F`, and if `2^u z^v = 2^(a+1) z^e` the number
  `2^a z^e ∏ F` must be in the list `sols`.
Primality: trial division (`isPrimeT`) below `2^20`, Pratt certificates (`prattOk`) for larger primes.
-/

namespace Classify

open ThmA (lprod)

def rbound (q : Nat) : Nat := 2 ^ (Nat.log2 q / 2 + 1)

def isPrimeT (q : Nat) : Bool :=
  decide (2 ≤ q) && (List.range (rbound q)).all (fun d => decide (d < 2) || (q % d != 0))

/-- `pmAux k b e m = b^e % m` whenever `e < 2^k` -/
def pmAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | k + 1, b, e, m =>
      if e = 0 then 1 % m else
      if e % 2 = 1 then pmAux k (b * b % m) (e / 2) m * b % m else pmAux k (b * b % m) (e / 2) m

def powMod (b e m : Nat) : Nat := pmAux (Nat.log2 e + 1) b e m

/-- Pratt certificates, checked in order; a factor `q` of `p - 1` must be certified earlier or pass
trial division. -/
def prattOk : List Nat → List (Nat × Nat × List (Nat × Nat)) → Bool
  | _, [] => true
  | known, (p, a, fs) :: rest =>
      decide (2 ≤ p) && (p - 1 == lprod (fs.map fun x => x.1 ^ x.2)) &&
      fs.all (fun x => known.contains x.1 || (decide (x.1 < 2 ^ 20) && isPrimeT x.1)) &&
      (powMod a (p - 1) p == 1) && fs.all (fun x => powMod a ((p - 1) / x.1) p != 1) &&
      prattOk (p :: known) rest

def primeOk (big : List Nat) (q : Nat) : Bool :=
  big.contains q || (decide (q < 2 ^ 20) && isPrimeT q)

inductive Kind where
  | X (q : Nat) : Kind
  | Z : Kind
  | C (u v : Nat) : Kind

def cA (a : Nat) : Nat := if a = 0 then 1 else 2 ^ a + 1

def chaseZ (big : List Nat) (z : Nat) : Nat → List Nat → List Nat → Bool
  | _, _, [] => true
  | acc, P, q :: rest =>
      primeOk big q && (q != 2) && (q != z) && (acc % q == 0) && !P.contains q &&
      chaseZ big z (acc * (q + 1)) (q :: P) rest

def entryOk (big : List Nat) (z e a : Nat) (sols : List Nat) (F : List Nat) : Kind → Bool
  | .X q => chaseZ big z (cA a * (z ^ e + 1)) [] F && primeOk big q && (q != 2) && (q != z) &&
      ((cA a * (z ^ e + 1) * lprod (F.map (· + 1))) % (q * q) == 0)
  | .Z => chaseZ big z (cA a * (z ^ e + 1)) [] F &&
      ((cA a * (z ^ e + 1) * lprod (F.map (· + 1))) % z ^ (e + 1) == 0)
  | .C u v => chaseZ big z (cA a * (z ^ e + 1)) [] F &&
      (cA a * (z ^ e + 1) * lprod (F.map (· + 1)) == 2 ^ u * z ^ v * lprod F) &&
      ((2 ^ u * z ^ v != 2 ^ (a + 1) * z ^ e) || sols.contains (2 ^ a * z ^ e * lprod F))

def caseOk (big : List Nat) (z e A : Nat) (sols : List Nat)
    (cert : List (Nat × List Nat × Kind)) : Bool :=
  (List.range (A + 1)).all fun a =>
    match cert.lookup a with
    | some (F, k) => entryOk big z e a sols F k
    | none => false

end Classify


-- ===== ThmASound =====




/-!
# Theorem A (squarefree closed configurations stay away from 2): soundness of the certificate checker

`Closed Q`  : Q is a finite set of odd primes and the odd part of ∏(p+1) divides ∏ p
              (stated as: ∏(p+1) ∣ 2^B * ∏ p for some B).
`rho Q`     : ∏ (1 + 1/p) = σ*(m)/m for m = ∏ p.
`Good Q`    : the conclusion of Theorem A.
`check_sound` : a certificate accepted by `check` proves `Good Q` for every closed `Q`.
-/

set_option maxRecDepth 100000

namespace ThmA

open Finset

/-! ## Conclusion of Theorem A for one configuration -/

def Good (Q : Finset ℕ) : Prop :=
  rho Q ≠ 2 ∧ (rho Q < 2 → 2 - rho Q > 1 / 17645000000) ∧
  (rho Q > 2 → rho Q - 2 ≥
    3279440713572311808638054941250 / 10889035739830310474041831533497555295967)

/-! ## Structure of closed configurations (L1-type facts) -/

theorem not_sq_dvd_prod_primes {q : ℕ} (hq : q.Prime) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    ¬ q ^ 2 ∣ ∏ p ∈ Q, p := by
  induction Q using Finset.induction_on with
  | empty =>
    intro h
    rw [Finset.prod_empty, Nat.dvd_one] at h
    have h4 : 2 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq.two_le 2
    omega
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro h
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hQ p (Finset.mem_insert_of_mem hp)
    have hap : a.Prime := hQ a (Finset.mem_insert_self a s)
    by_cases hqa : q ∣ a
    · have hqa' : q = a := (Nat.prime_dvd_prime_iff_eq hq hap).1 hqa
      subst hqa'
      rw [pow_two] at h
      have h2 : q ∣ ∏ p ∈ s, p := Nat.dvd_of_mul_dvd_mul_left hq.pos h
      obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h2
      have h3 : q = r := (Nat.prime_dvd_prime_iff_eq hq (hs r hr)).1 hqr
      exact ha (h3 ▸ hr)
    · have hc : Nat.Coprime (q ^ 2) a :=
        Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hq).2 hqa)
      exact ih hs (hc.dvd_of_dvd_mul_left h)

variable {Q : Finset ℕ}

theorem Closed.prime (h : Closed Q) {p : ℕ} (hp : p ∈ Q) : p.Prime := (h.1 p hp).1

theorem Closed.ne_two (h : Closed Q) {p : ℕ} (hp : p ∈ Q) : p ≠ 2 := (h.1 p hp).2

theorem Closed.odd (h : Closed Q) {p : ℕ} (hp : p ∈ Q) : Odd p :=
  (h.prime hp).odd_of_ne_two (h.ne_two hp)

theorem Closed.not_sq_dvd (h : Closed Q) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ¬ q ^ 2 ∣ ∏ p ∈ Q, (p + 1) := by
  obtain ⟨hpr, B, hB⟩ := h
  intro hd
  have h2 : q ^ 2 ∣ 2 ^ B * ∏ p ∈ Q, p := hd.trans hB
  have hc : Nat.Coprime (q ^ 2) (2 ^ B) :=
    Nat.Coprime.pow 2 B ((Nat.coprime_primes hq Nat.prime_two).2 hq2)
  exact not_sq_dvd_prod_primes hq Q (fun p hp => (hpr p hp).1) (hc.dvd_of_dvd_mul_left h2)

/-- every odd prime factor of `p+1` (`p ∈ Q`) lies in `Q` -/
theorem Closed.mem (h : Closed Q) {p q : ℕ} (hp : p ∈ Q) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ p + 1) : q ∈ Q := by
  obtain ⟨hpr, B, hB⟩ := h
  have h1 : q ∣ ∏ p ∈ Q, (p + 1) := hd.trans (Finset.dvd_prod_of_mem _ hp)
  have h2 : q ∣ 2 ^ B * ∏ p ∈ Q, p := h1.trans hB
  rcases (Nat.Prime.dvd_mul hq).1 h2 with h3 | h3
  · have h4 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h3)
    exact absurd h4 hq2
  · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h3
    have h4 : q = r := (Nat.prime_dvd_prime_iff_eq hq (hpr r hr).1).1 hqr
    exact h4 ▸ hr

/-- unique supply: an odd prime divides at most one `p+1` -/
theorem Closed.parent_unique (h : Closed Q) {q p p' : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hp : p ∈ Q) (hp' : p' ∈ Q) (hd : q ∣ p + 1) (hd' : q ∣ p' + 1) : p = p' := by
  by_contra hne
  apply h.not_sq_dvd hq hq2
  have hsub : ({p, p'} : Finset ℕ) ⊆ Q := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have h1 : ∏ y ∈ ({p, p'} : Finset ℕ), (y + 1) ∣ ∏ y ∈ Q, (y + 1) :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  rw [Finset.prod_pair hne] at h1
  have h2 : q ^ 2 ∣ (p + 1) * (p' + 1) := by rw [pow_two]; exact mul_dvd_mul hd hd'
  exact h2.trans h1

theorem Closed.not_sq_dvd_succ (h : Closed Q) {q p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hp : p ∈ Q) : ¬ q ^ 2 ∣ p + 1 :=
  fun hd => h.not_sq_dvd hq hq2 (hd.trans (Finset.dvd_prod_of_mem _ hp))

/-! ## Truncations, roots, children (L3, L4) -/

def below (Q : Finset ℕ) (L : ℕ) : Finset ℕ := Q.filter (· < L)

def roots (Q : Finset ℕ) (L : ℕ) : Finset ℕ :=
  (below Q L).filter (fun r => ∀ p ∈ below Q L, ¬ r ∣ p + 1)

def kids (Q : Finset ℕ) (x : ℕ) : Finset ℕ := Q.filter (· ∣ x + 1)

theorem mem_below {L y : ℕ} : y ∈ below Q L ↔ y ∈ Q ∧ y < L := by
  simp [below]

theorem mem_roots {L r : ℕ} :
    r ∈ roots Q L ↔ (r ∈ Q ∧ r < L) ∧ ∀ p, p ∈ Q → p < L → ¬ r ∣ p + 1 := by
  unfold roots
  rw [Finset.mem_filter, mem_below]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun p hp hpL => h2 p (mem_below.2 ⟨hp, hpL⟩)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun p hp => h2 p (mem_below.1 hp).1 (mem_below.1 hp).2⟩

theorem mem_kids {x q : ℕ} : q ∈ kids Q x ↔ q ∈ Q ∧ q ∣ x + 1 := by
  simp [kids]

section step
variable {L x : ℕ} (h : Closed Q) (hx : x ∈ Q) (hLx : L ≤ x) (hmin : ∀ y ∈ Q, L ≤ y → x ≤ y)
include h hx hLx hmin

theorem kids_lt {q : ℕ} (hq : q ∈ kids Q x) : q < L := by
  rw [mem_kids] at hq
  by_contra hcon
  have h1 : x ≤ q := hmin q hq.1 (not_lt.1 hcon)
  have h2 : q ≤ x + 1 := Nat.le_of_dvd (Nat.succ_pos x) hq.2
  obtain ⟨a, ha⟩ := h.odd hx
  obtain ⟨b, hb⟩ := h.odd hq.1
  have hxq : q = x := by omega
  subst hxq
  have h3 : q ∣ 1 := (Nat.dvd_add_right (dvd_refl q)).1 hq.2
  have h4 := (h.prime hx).two_le
  have h5 := Nat.le_of_dvd one_pos h3
  omega

theorem kids_sub_roots {q : ℕ} (hq : q ∈ kids Q x) : q ∈ roots Q L := by
  have hlt := kids_lt h hx hLx hmin hq
  rw [mem_kids] at hq
  rw [mem_roots]
  refine ⟨⟨hq.1, hlt⟩, fun p hp hpL hd => ?_⟩
  have h1 := h.parent_unique (h.prime hq.1) (h.ne_two hq.1) hp hx hd hq.2
  omega

theorem below_succ : below Q (x + 1) = insert x (below Q L) := by
  ext y
  simp only [mem_below, Finset.mem_insert]
  constructor
  · rintro ⟨hy, hyx⟩
    by_cases hyL : y < L
    · exact Or.inr ⟨hy, hyL⟩
    · left
      have h1 := hmin y hy (not_lt.1 hyL)
      omega
  · rintro (hyx | ⟨hy, hyL⟩)
    · rw [hyx]; exact ⟨hx, Nat.lt_succ_self _⟩
    · exact ⟨hy, by omega⟩

theorem roots_succ : roots Q (x + 1) = insert x (roots Q L \ kids Q x) := by
  ext r
  simp only [mem_roots, Finset.mem_insert, Finset.mem_sdiff, mem_kids]
  constructor
  · rintro ⟨⟨hr, hrx⟩, hroot⟩
    by_cases hrL : r < L
    · right
      refine ⟨⟨⟨hr, hrL⟩, fun p hp hpL => hroot p hp (by omega)⟩, ?_⟩
      rintro ⟨_, hd⟩
      exact hroot x hx (Nat.lt_succ_self x) hd
    · left
      have h1 := hmin r hr (not_lt.1 hrL)
      omega
  · rintro (hrx | ⟨⟨⟨hr, hrL⟩, hroot⟩, hnk⟩)
    · rw [hrx]
      refine ⟨⟨hx, Nat.lt_succ_self _⟩, fun p hp hpx hd => ?_⟩
      have h1 : x ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hd
      obtain ⟨a, ha⟩ := h.odd hx
      obtain ⟨b, hb⟩ := h.odd hp
      have hpx' : p = x := by omega
      rw [hpx'] at hd
      have h3 : x ∣ 1 := (Nat.dvd_add_right (dvd_refl x)).1 hd
      have h4 := (h.prime hx).two_le
      have h5 := Nat.le_of_dvd one_pos h3
      omega
    · refine ⟨⟨hr, by omega⟩, fun p hp hpx hd => ?_⟩
      by_cases hpL : p < L
      · exact hroot p hp hpL hd
      · have h1 := hmin p hp (not_lt.1 hpL)
        have hpx' : p = x := by omega
        rw [hpx'] at hd
        exact hnk ⟨hr, hd⟩

end step

/-- L4: `x+1 = 2^b * ∏ (children of x)` -/
theorem succ_eq (h : Closed Q) {x : ℕ} (hx : x ∈ Q) :
    ∃ b, x + 1 = 2 ^ b * ∏ q ∈ kids Q x, q := by
  obtain ⟨b, m, hm, hxm0⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero x)
  have hxm : x + 1 = 2 ^ b * m := hxm0
  refine ⟨b, ?_⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  have hodd : ¬ 2 ∣ m := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.2 hm
  have hsq : Squarefree m := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact hodd ((dvd_mul_right 2 2).trans hqq)
    apply h.not_sq_dvd_succ hq hq2 hx
    rw [pow_two, hxm]
    exact hqq.trans (dvd_mul_left _ _)
  have hk : m.primeFactors = kids Q x := by
    ext q
    rw [Nat.mem_primeFactors, mem_kids]
    constructor
    · rintro ⟨hq, hqm, _⟩
      have hq2 : q ≠ 2 := by
        rintro rfl
        exact hodd hqm
      have hd : q ∣ x + 1 := by
        rw [hxm]
        exact hqm.trans (dvd_mul_left _ _)
      exact ⟨h.mem hx hq hq2 hd, hd⟩
    · rintro ⟨hqQ, hd⟩
      have hq := h.prime hqQ
      refine ⟨hq, ?_, hm0⟩
      have hd' : q ∣ 2 ^ b * m := by
        rw [← hxm]
        exact hd
      rcases (Nat.Prime.dvd_mul hq).1 hd' with h3 | h3
      · have h4 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h3)
        exact absurd h4 (h.ne_two hqQ)
      · exact h3
  rw [← hk, Nat.prod_primeFactors_of_squarefree hsq]
  exact hxm

/-! ## The potential (L1, L2, L5 in potential-function form) -/

def hh (a : ℚ) : ℚ := (a + 1) / (a - 1)

def aa (L r : ℕ) : ℕ := max L (2 * r - 1)

def g (L r : ℕ) : ℚ := hh (aa L r)

def PP (L : ℕ) : ℕ := 2 ^ (Nat.log2 L + 1)

def mf (P : ℚ) : ℚ := P / (P - 4)

def mm (L : ℕ) : ℚ := mf (PP L)

theorem hh_anti {a a' : ℚ} (ha : 1 < a) (h : a ≤ a') : hh a' ≤ hh a := by
  unfold hh
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_le_hh {a : ℚ} (ha : 1 < a) : 1 ≤ hh a := by
  unfold hh
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem hh_step {x : ℚ} (hx : 1 < x) : (1 + 1 / x) * hh (2 * x - 1) = hh x := by
  unfold hh
  have h1 : x ≠ 0 := by linarith
  have h2 : x - 1 ≠ 0 := by linarith
  have h3 : 2 * x - 1 - 1 ≠ 0 := by linarith
  have e1 : (2 * x - 1 + 1) / (2 * x - 1 - 1) = x / (x - 1) := by
    rw [div_eq_div_iff h3 h2]
    ring
  rw [e1, ← mul_div_assoc, div_left_inj' h2, add_mul, one_mul, one_div, inv_mul_cancel₀ h1]

theorem mf_anti {P P' : ℚ} (hP : 4 < P) (h : P ≤ P') : mf P' ≤ mf P := by
  unfold mf
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_le_mf {P : ℚ} (hP : 4 < P) : 1 ≤ mf P := by
  unfold mf
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem mers_ineq {y : ℚ} (hy : 4 < y) : (y / (y - 2)) * mf (2 * y) ≤ mf y := by
  unfold mf
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  nlinarith

theorem aa_cast_gt {L : ℕ} (hL : 4 ≤ L) (r : ℕ) : (1 : ℚ) < (aa L r : ℚ) := by
  have h1 : 4 ≤ aa L r := le_trans hL (le_max_left _ _)
  have h2 : (4 : ℚ) ≤ (aa L r : ℚ) := by exact_mod_cast h1
  linarith

theorem one_le_g {L : ℕ} (hL : 4 ≤ L) (r : ℕ) : 1 ≤ g L r := one_le_hh (aa_cast_gt hL r)

theorem g_anti {L L' : ℕ} (hL : 4 ≤ L) (hLL : L ≤ L') (r : ℕ) : g L' r ≤ g L r := by
  unfold g
  apply hh_anti (aa_cast_gt hL r)
  have h1 : aa L r ≤ aa L' r := max_le_max hLL le_rfl
  exact_mod_cast h1

theorem g_step_eq {x : ℕ} (hx : 2 ≤ x) : (1 + 1 / (x : ℚ)) * g (x + 1) x = hh x := by
  have h1 : aa (x + 1) x = 2 * x - 1 := by
    unfold aa
    exact max_eq_right (by omega)
  have h2 : ((2 * x - 1 : ℕ) : ℚ) = 2 * (x : ℚ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ 2 * x by omega)]
    norm_num
  unfold g
  rw [h1, h2]
  apply hh_step
  have h3 : (2 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
  linarith

theorem g_step {L x s : ℕ} (hL : 4 ≤ L) (hLx : L ≤ x) (hs : 2 * s - 1 ≤ x) :
    (1 + 1 / (x : ℚ)) * g (x + 1) x ≤ g L s := by
  rw [g_step_eq (show 2 ≤ x by omega)]
  unfold g
  apply hh_anti (aa_cast_gt hL s)
  have h1 : aa L s ≤ x := max_le hLx hs
  exact_mod_cast h1

theorem PP_gt (L : ℕ) : L < PP L := Nat.lt_log2_self

theorem PP_cast_gt {L : ℕ} (hL : 4 ≤ L) : (4 : ℚ) < (PP L : ℚ) := by
  have h1 := PP_gt L
  have h2 : 4 < PP L := by omega
  exact_mod_cast h2

theorem PP_mono {L L' : ℕ} (hL : L ≠ 0) (hLL : L ≤ L') : PP L ≤ PP L' := by
  unfold PP
  apply Nat.pow_le_pow_right (by norm_num)
  have h1 : 2 ^ L.log2 ≤ L := Nat.log2_self_le hL
  have h2 : L' < 2 ^ (L'.log2 + 1) := Nat.lt_log2_self
  have h3 : 2 ^ L.log2 < 2 ^ (L'.log2 + 1) := by omega
  have h4 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h3
  omega

theorem one_le_mm {L : ℕ} (hL : 4 ≤ L) : 1 ≤ mm L := one_le_mf (PP_cast_gt hL)

theorem mm_anti {L L' : ℕ} (hL : 4 ≤ L) (hLL : L ≤ L') : mm L' ≤ mm L := by
  unfold mm
  apply mf_anti (PP_cast_gt hL)
  have h1 := PP_mono (by omega : L ≠ 0) hLL
  exact_mod_cast h1

theorem mm_step {L x b : ℕ} (hL : 4 ≤ L) (hLx : L ≤ x) (hb : x + 1 = 2 ^ b) :
    hh x * mm (x + 1) ≤ mm L := by
  have h1 : PP (x + 1) = 2 * 2 ^ b := by
    unfold PP
    rw [hb, Nat.log2_two_pow, pow_succ]
    ring
  have h2 : PP L ≤ 2 ^ b := by
    unfold PP
    apply Nat.pow_le_pow_right (by norm_num)
    have h3 : 2 ^ L.log2 ≤ L := Nat.log2_self_le (by omega)
    have h4 : 2 ^ L.log2 < 2 ^ b := by omega
    have h5 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h4
    omega
  have hy : ((2 ^ b : ℕ) : ℚ) = (x : ℚ) + 1 := by
    rw [← hb]
    norm_num
  have hx4 : (4 : ℚ) ≤ (x : ℚ) := by exact_mod_cast (le_trans hL hLx)
  have hy4 : (4 : ℚ) < ((2 ^ b : ℕ) : ℚ) := by rw [hy]; linarith
  have e1 : hh x = ((2 ^ b : ℕ) : ℚ) / (((2 ^ b : ℕ) : ℚ) - 2) := by
    unfold hh
    rw [hy]
    congr 1
    ring
  have e2 : mm (x + 1) = mf (2 * ((2 ^ b : ℕ) : ℚ)) := by
    unfold mm
    rw [h1, Nat.cast_mul, Nat.cast_ofNat]
  rw [e1, e2]
  refine le_trans (mers_ineq hy4) ?_
  show mf _ ≤ mf (PP L)
  apply mf_anti (PP_cast_gt hL)
  exact_mod_cast h2

/-! ## rho and the tail bound (L5) -/

theorem one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  calc (1 : ℚ) = ∏ _i ∈ s, (1 : ℚ) := by simp
    _ ≤ ∏ i ∈ s, f i := Finset.prod_le_prod (fun _ _ => zero_le_one) h

theorem rho_nonneg (s : Finset ℕ) : 0 ≤ rho s :=
  Finset.prod_nonneg (fun p _ => by positivity)

theorem rho_mono {s t : Finset ℕ} (h : s ⊆ t) : rho s ≤ rho t := by
  have h1 : 1 ≤ ∏ p ∈ t \ s, (1 + 1 / (p : ℚ)) :=
    one_le_prod _ _ (fun p _ => by
      have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith)
  have h0 := rho_nonneg s
  have h2 : (∏ p ∈ t \ s, (1 + 1 / (p : ℚ))) * rho s = rho t := Finset.prod_sdiff h
  nlinarith [mul_nonneg (sub_nonneg.2 h1) h0]

theorem tail_base (h : Closed Q) {L : ℕ} (hL : 4 ≤ L) (he : Q.filter (L ≤ ·) = ∅) :
    rho Q ≤ rho (below Q L) * (∏ r ∈ roots Q L, g L r) * mm L := by
  have hb : below Q L = Q := by
    ext y
    rw [mem_below]
    constructor
    · exact fun hy => hy.1
    · intro hy
      refine ⟨hy, ?_⟩
      by_contra hc
      have : y ∈ Q.filter (L ≤ ·) := Finset.mem_filter.2 ⟨hy, not_lt.1 hc⟩
      rw [he] at this
      simp at this
  rw [hb]
  have h1 := one_le_prod (roots Q L) (g L) (fun r _ => one_le_g hL r)
  have h2 := one_le_mm hL
  have h0 := rho_nonneg Q
  have h3 : rho Q * 1 ≤ rho Q * ∏ r ∈ roots Q L, g L r := mul_le_mul_of_nonneg_left h1 h0
  have h4 : rho Q * (∏ r ∈ roots Q L, g L r) * 1 ≤ rho Q * (∏ r ∈ roots Q L, g L r) * mm L :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 (le_trans zero_le_one h1))
  linarith

theorem tail_key (h : Closed Q) {L x : ℕ} (hL : 4 ≤ L) (hx : x ∈ Q) (hLx : L ≤ x)
    (hmin : ∀ y ∈ Q, L ≤ y → x ≤ y) :
    (1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1) ≤ (∏ r ∈ kids Q x, g L r) * mm L := by
  have hm0 : 0 ≤ mm (x + 1) := le_trans zero_le_one (one_le_mm (by omega))
  by_cases he : kids Q x = ∅
  · rw [he, Finset.prod_empty, one_mul, g_step_eq (show 2 ≤ x by omega)]
    obtain ⟨b, hb⟩ := succ_eq h hx
    rw [he, Finset.prod_empty, mul_one] at hb
    exact mm_step hL hLx hb
  · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.2 he
    have hs' := mem_kids.1 hs
    have h2s : 2 * s - 1 ≤ x := by
      obtain ⟨t, ht⟩ := hs'.2
      obtain ⟨a, ha⟩ := h.odd hx
      obtain ⟨c, hc⟩ := h.odd hs'.1
      have ht2 : 2 ≤ t := by
        by_contra hcon
        have ht' : t = 0 ∨ t = 1 := by omega
        rcases ht' with rfl | rfl
        · omega
        · omega
      have h3 : s * 2 ≤ s * t := Nat.mul_le_mul_left s ht2
      omega
    have h1 := g_step hL hLx h2s
    have h2 : g L s ≤ ∏ r ∈ kids Q x, g L r := by
      rw [← Finset.mul_prod_erase _ _ hs]
      have h3 := one_le_prod ((kids Q x).erase s) (g L) (fun r _ => one_le_g hL r)
      have h4 : 0 ≤ g L s := le_trans zero_le_one (one_le_g hL s)
      nlinarith [mul_nonneg h4 (sub_nonneg.2 h3)]
    have h5 := mm_anti hL (by omega : L ≤ x + 1)
    have h6 : 0 ≤ g L s := le_trans zero_le_one (one_le_g hL s)
    calc (1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1)
        ≤ g L s * mm (x + 1) := mul_le_mul_of_nonneg_right h1 hm0
      _ ≤ g L s * mm L := mul_le_mul_of_nonneg_left h5 h6
      _ ≤ (∏ r ∈ kids Q x, g L r) * mm L :=
          mul_le_mul_of_nonneg_right h2 (le_trans zero_le_one (one_le_mm hL))

theorem tail_bound (h : Closed Q) : ∀ (k L : ℕ), 4 ≤ L → (Q.filter (L ≤ ·)).card ≤ k →
    rho Q ≤ rho (below Q L) * (∏ r ∈ roots Q L, g L r) * mm L := by
  intro k
  induction k with
  | zero =>
    intro L hL hc
    exact tail_base h hL (Finset.card_eq_zero.1 (Nat.le_zero.1 hc))
  | succ k ih =>
    intro L hL hc
    by_cases he : Q.filter (L ≤ ·) = ∅
    · exact tail_base h hL he
    · have hne : (Q.filter (L ≤ ·)).Nonempty := Finset.nonempty_iff_ne_empty.2 he
      have hxF := Finset.min'_mem _ hne
      set x := (Q.filter (L ≤ ·)).min' hne with hxdef
      have hx : x ∈ Q := (Finset.mem_filter.1 hxF).1
      have hLx : L ≤ x := (Finset.mem_filter.1 hxF).2
      have hmin : ∀ y ∈ Q, L ≤ y → x ≤ y := fun y hy hLy =>
        Finset.min'_le _ y (Finset.mem_filter.2 ⟨hy, hLy⟩)
      have hcard : (Q.filter (x + 1 ≤ ·)).card ≤ k := by
        have hss : Q.filter (x + 1 ≤ ·) ⊂ Q.filter (L ≤ ·) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨x, hxF, ?_⟩
            intro hmem
            have := (Finset.mem_filter.1 hmem).2
            omega
          · intro y hy
            rw [Finset.mem_filter] at hy ⊢
            exact ⟨hy.1, by omega⟩
        have := Finset.card_lt_card hss
        omega
      have IH := ih (x + 1) (by omega) hcard
      have hxnb : x ∉ below Q L := fun hm => by
        have := (mem_below.1 hm).2
        omega
      have hxnr : x ∉ roots Q L \ kids Q x := fun hm => by
        have := (mem_roots.1 (Finset.mem_sdiff.1 hm).1).1.2
        omega
      have hksub : kids Q x ⊆ roots Q L := fun q hq => kids_sub_roots h hx hLx hmin hq
      rw [below_succ h hx hLx hmin, roots_succ h hx hLx hmin, Finset.prod_insert hxnr] at IH
      have hrho : rho (insert x (below Q L)) = (1 + 1 / (x : ℚ)) * rho (below Q L) := by
        unfold rho
        rw [Finset.prod_insert hxnb]
      rw [hrho] at IH
      have hsplit : (∏ r ∈ roots Q L \ kids Q x, g L r) * (∏ r ∈ kids Q x, g L r)
          = ∏ r ∈ roots Q L, g L r := Finset.prod_sdiff hksub
      have hC0 : 0 ≤ ∏ r ∈ roots Q L \ kids Q x, g (x + 1) r :=
        Finset.prod_nonneg (fun r _ => le_trans zero_le_one (one_le_g (by omega) r))
      have hCC : ∏ r ∈ roots Q L \ kids Q x, g (x + 1) r ≤ ∏ r ∈ roots Q L \ kids Q x, g L r :=
        Finset.prod_le_prod (fun r _ => le_trans zero_le_one (one_le_g (by omega) r))
          (fun r _ => g_anti hL (by omega) r)
      have key := tail_key h hL hx hLx hmin
      have hA := rho_nonneg (below Q L)
      have hx0 : (0 : ℚ) ≤ 1 + 1 / (x : ℚ) := by positivity
      have hg0 : 0 ≤ g (x + 1) x := le_trans zero_le_one (one_le_g (by omega) x)
      have hm0 : 0 ≤ mm (x + 1) := le_trans zero_le_one (one_le_mm (by omega))
      have hK0 : 0 ≤ (1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1) :=
        mul_nonneg (mul_nonneg hx0 hg0) hm0
      have hC0' : 0 ≤ ∏ r ∈ roots Q L \ kids Q x, g L r := le_trans hC0 hCC
      calc rho Q ≤ (1 + 1 / (x : ℚ)) * rho (below Q L) *
              (g (x + 1) x * ∏ r ∈ roots Q L \ kids Q x, g (x + 1) r) * mm (x + 1) := IH
        _ = rho (below Q L) * (∏ r ∈ roots Q L \ kids Q x, g (x + 1) r) *
              ((1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1)) := by ring
        _ ≤ rho (below Q L) * (∏ r ∈ roots Q L \ kids Q x, g L r) *
              ((∏ r ∈ kids Q x, g L r) * mm L) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hCC hA) key hK0 (mul_nonneg hA hC0')
        _ = rho (below Q L) * ((∏ r ∈ roots Q L \ kids Q x, g L r) * (∏ r ∈ kids Q x, g L r)) *
              mm L := by ring
        _ = rho (below Q L) * (∏ r ∈ roots Q L, g L r) * mm L := by rw [hsplit]

/-! ## Link between the Mathlib-free checker and Mathlib -/

theorem lprod_eq (l : List ℕ) : lprod l = l.prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [lprod, ih]

theorem mem_subl_filter (p : ℕ → Bool) (l : List ℕ) : l.filter p ∈ subl l := by
  induction l with
  | nil => simp [subl]
  | cons a l ih =>
    rw [List.filter_cons]
    split
    · simp only [subl, List.mem_append, List.mem_map]
      exact Or.inr ⟨_, ih, rfl⟩
    · simp only [subl, List.mem_append]
      exact Or.inl ih

theorem candLoop_sound {D L L' : ℕ} {ws : List ℕ} (hD : 0 < D) : ∀ (B : ℕ),
    candLoop D L L' ws B = true → ∀ b, b ≤ B → L ≤ 2 ^ b * D - 1 →
    candTest (2 ^ b * D - 1) L L' ws = true := by
  intro B
  induction B with
  | zero =>
    intro hl b hb _
    have hb0 : b = 0 := by omega
    rw [hb0]
    exact hl
  | succ B ih =>
    intro hl b hb hLb
    have hpos : 0 < 2 ^ b * D := Nat.mul_pos (by positivity) hD
    have hmono : 2 ^ b * D ≤ 2 ^ (B + 1) * D :=
      Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by norm_num) hb)
    simp only [candLoop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
    rcases hl with hl | ⟨ht, hl⟩
    · omega
    · by_cases hbB : b = B + 1
      · rw [hbB]
        exact ht
      · exact ih hl b (by omega) hLb

/-! ## Invariant and soundness -/

structure Inv (Q : Finset ℕ) (L : ℕ) (rts : List ℕ) (n d : ℕ) : Prop where
  nodup : rts.Nodup
  mem : ∀ r, r ∈ rts ↔ r ∈ roots Q L
  hn : n = ∏ p ∈ below Q L, (p + 1)
  hd : d = ∏ p ∈ below Q L, p

theorem Inv.rho_eq (h : Closed Q) {L n d : ℕ} {rts : List ℕ} (i : Inv Q L rts n d) :
    rho (below Q L) = (n : ℚ) / d ∧ 0 < d := by
  have hpos : ∀ p ∈ below Q L, 0 < p := fun p hp => (h.prime (mem_below.1 hp).1).pos
  refine ⟨?_, ?_⟩
  · rw [i.hn, i.hd]
    push_cast
    unfold rho
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have h1 : (p : ℚ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
    rw [eq_div_iff h1, add_mul, one_mul, one_div, inv_mul_cancel₀ h1]
  · rw [i.hd]
    exact Finset.prod_pos hpos

theorem Inv.advance {L L' n d : ℕ} {rts : List ℕ} (i : Inv Q L rts n d) (hLL : L ≤ L')
    (hno : ∀ y ∈ Q, L ≤ y → L' ≤ y) : Inv Q L' rts n d := by
  have hb : below Q L' = below Q L := by
    ext y
    simp only [mem_below]
    constructor
    · rintro ⟨hy, hyL⟩
      refine ⟨hy, ?_⟩
      by_contra hc
      have := hno y hy (not_lt.1 hc)
      omega
    · rintro ⟨hy, hyL⟩
      exact ⟨hy, by omega⟩
  have hr : roots Q L' = roots Q L := by
    unfold roots
    rw [hb]
  exact ⟨i.nodup, by rw [hr]; exact i.mem, by rw [hb]; exact i.hn, by rw [hb]; exact i.hd⟩

theorem Inv.take (h : Closed Q) {L n d : ℕ} {rts : List ℕ} (i : Inv Q L rts n d) (hx : L ∈ Q)
    (S : List ℕ) (b : ℕ) (hS0 : 2 ^ b * lprod S = L + 1) (hsub : ∀ s ∈ S, s ∈ rts) :
    Inv Q (L + 1) (rts.filter (fun r => !S.contains r) ++ [L]) (n * (L + 1)) (d * L) := by
  have hS : 2 ^ b * S.prod = L + 1 := by rw [← lprod_eq]; exact hS0
  have hmin : ∀ y ∈ Q, L ≤ y → L ≤ y := fun _ _ hy => hy
  have hbs := below_succ h hx le_rfl hmin
  have hrs := roots_succ h hx le_rfl hmin
  have hnb : L ∉ below Q L := fun hm => by
    have := (mem_below.1 hm).2
    omega
  have hQ_of_rts : ∀ r, r ∈ rts → r ∈ Q := fun r hr => (mem_roots.1 ((i.mem r).1 hr)).1.1
  have hkS : ∀ r, r ∈ kids Q L ↔ r ∈ S := by
    intro r
    rw [mem_kids]
    constructor
    · rintro ⟨hrQ, hd⟩
      have hr := h.prime hrQ
      rw [← hS] at hd
      rcases (Nat.Prime.dvd_mul hr).1 hd with h3 | h3
      · have h4 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h3)
        exact absurd h4 (h.ne_two hrQ)
      · obtain ⟨a, haS, hra⟩ := (Prime.dvd_prod_iff hr.prime).1 h3
        have ha := h.prime (hQ_of_rts a (hsub a haS))
        have hra' : r = a := (Nat.prime_dvd_prime_iff_eq hr ha).1 hra
        exact hra' ▸ haS
    · intro hrS
      refine ⟨hQ_of_rts r (hsub r hrS), ?_⟩
      rw [← hS]
      exact (List.dvd_prod hrS).trans (dvd_mul_left _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← List.concat_eq_append]
    apply List.Nodup.concat
    · intro hmem
      have h1 := (List.mem_filter.1 hmem).1
      have h2 := (mem_roots.1 ((i.mem L).1 h1)).1.2
      omega
    · exact i.nodup.filter _
  · intro r
    rw [hrs, List.mem_append, List.mem_singleton, Finset.mem_insert, Finset.mem_sdiff,
      List.mem_filter, hkS r, ← i.mem r]
    simp <;> tauto
  · rw [hbs, Finset.prod_insert hnb, i.hn]
    ring
  · rw [hbs, Finset.prod_insert hnb, i.hd]
    ring

theorem list_g {L : ℕ} (hL : 4 ≤ L) (rts : List ℕ) :
    (rts.map (g L)).prod = (TnOf rts L : ℚ) / (TdOf rts L : ℚ) := by
  unfold TnOf TdOf
  induction rts with
  | nil => simp [lprod]
  | cons r t ih =>
    simp only [List.map_cons, List.prod_cons, lprod, Nat.cast_mul]
    rw [ih]
    have h1 : 1 ≤ max L (2 * r - 1) := le_trans (by omega) (le_max_left _ _)
    have h2 : g L r = ((max L (2 * r - 1) + 1 : ℕ) : ℚ) / ((max L (2 * r - 1) - 1 : ℕ) : ℚ) := by
      unfold g hh aa
      rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]
    rw [h2, div_mul_div_comm]

theorem TdOf_pos {L : ℕ} (hL : 4 ≤ L) (rts : List ℕ) : 0 < TdOf rts L := by
  unfold TdOf
  rw [lprod_eq]
  apply List.prod_pos
  intro a ha
  rw [List.mem_map] at ha
  obtain ⟨r, _, rfl⟩ := ha
  have h1 : 4 ≤ max L (2 * r - 1) := le_trans hL (le_max_left _ _)
  omega

theorem final_ineq {n d A B P4 P N : ℚ} (hd : 0 < d) (hB : 0 < B) (hP : 0 < P4) (hN : 0 < N)
    (h : n * (P * A) * N < (2 * N - 1) * d * (P4 * B)) :
    n / d * (A / B) * (P / P4) < 2 - 1 / N := by
  have e2 : (2 : ℚ) - 1 / N = (2 * N - 1) / N := by
    rw [eq_div_iff hN.ne', sub_mul, one_div, inv_mul_cancel₀ hN.ne']
  rw [div_mul_div_comm, div_mul_div_comm, e2, div_lt_div_iff₀ (by positivity) hN]
  have e3 : n * A * P * N = n * (P * A) * N := by ring
  have e4 : (2 * N - 1) * (d * B * P4) = (2 * N - 1) * d * (P4 * B) := by ring
  rw [e3, e4]
  exact h

theorem check_sound : ∀ (c : Cert) (rts : List ℕ) (n d L : ℕ), check c rts n d L = true →
    ∀ Q : Finset ℕ, Closed Q → Inv Q L rts n d → Good Q := by
  intro c
  induction c with
  | U =>
    intro rts n d L hc Q h i
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨h1, h2⟩ := hc
    obtain ⟨hre, hd⟩ := i.rho_eq h
    have hmono : rho (below Q L) ≤ rho Q := rho_mono (Finset.filter_subset _ _)
    have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
    have h1q : (2 : ℚ) * d < n := by exact_mod_cast h1
    have h2q : (UN : ℚ) * d ≤ ((n : ℚ) - 2 * d) * UD := by
      have h3 := (Nat.cast_le (α := ℚ)).2 h2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1.le] at h3
      push_cast at h3
      exact h3
    have hUD : (0 : ℚ) < (UD : ℚ) := by norm_num [UD]
    have hgt : 2 < (n : ℚ) / d := by
      rw [lt_div_iff₀ hdq]
      linarith
    have hge : (UN : ℚ) / UD ≤ (n : ℚ) / d - 2 := by
      have e : (n : ℚ) / d - 2 = ((n : ℚ) - 2 * d) / d := by
        rw [sub_div, mul_div_assoc, div_self hdq.ne', mul_one]
      rw [e, div_le_div_iff₀ hUD hdq]
      exact h2q
    have hconst : (UN : ℚ) / UD =
        3279440713572311808638054941250 / 10889035739830310474041831533497555295967 := by
      norm_num [UN, UD]
    unfold Good
    refine ⟨?_, ?_, ?_⟩
    · rw [hre] at hmono
      intro heq
      linarith
    · intro hlt
      rw [hre] at hmono
      linarith
    · intro _
      rw [hre] at hmono
      rw [← hconst]
      linarith
  | T =>
    intro rts n d L hc Q h i
    simp only [check, tailOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hL, hlt⟩ := hc
    obtain ⟨hre, hd⟩ := i.rho_eq h
    have tb := tail_bound h _ L hL le_rfl
    have hroots : roots Q L = rts.toFinset := by
      ext r
      rw [List.mem_toFinset]
      exact (i.mem r).symm
    rw [hroots, List.prod_toFinset _ i.nodup, list_g hL, hre] at tb
    have hP4 : 4 ≤ 2 ^ (Nat.log2 L + 1) := by
      have := PP_gt L
      unfold PP at this
      omega
    have hNN : 1 ≤ 2 * NN := by norm_num [NN]
    have hltq := (Nat.cast_lt (α := ℚ)).2 hlt
    push_cast [Nat.cast_sub hNN, Nat.cast_sub hP4] at hltq
    have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
    have hB : (0 : ℚ) < (TdOf rts L : ℚ) := by exact_mod_cast TdOf_pos hL rts
    have hP : (0 : ℚ) < (2 : ℚ) ^ (Nat.log2 L + 1) - 4 := by
      have h5 : 4 < 2 ^ (Nat.log2 L + 1) := by
        have := PP_gt L
        unfold PP at this
        omega
      have h6 : (4 : ℚ) < ((2 ^ (Nat.log2 L + 1) : ℕ) : ℚ) := by exact_mod_cast h5
      push_cast at h6
      linarith
    have hN : (0 : ℚ) < (NN : ℚ) := by norm_num [NN]
    have fin := final_ineq hdq hB hP hN hltq
    have hmm : mm L = (2 : ℚ) ^ (Nat.log2 L + 1) / ((2 : ℚ) ^ (Nat.log2 L + 1) - 4) := by
      unfold mm mf PP
      rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [hmm] at tb
    have hlt2 : rho Q < 2 - 1 / (NN : ℚ) := lt_of_le_of_lt tb fin
    have hNc : (NN : ℚ) = 17645000000 := by norm_num [NN]
    rw [hNc] at hlt2
    have hpos : (0 : ℚ) < 1 / 17645000000 := by norm_num
    unfold Good
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      linarith
    · intro _
      linarith
    · intro hgt
      linarith
  | A L' ws t ih =>
    intro rts n d L hc Q h i
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hLL, hcand⟩, hrec⟩ := hc
    apply ih rts n d L' hrec Q h
    apply i.advance hLL
    intro y hy hLy
    by_contra hcon
    have hyL' : y < L' := not_le.1 hcon
    have hne : (Q.filter (L ≤ ·)).Nonempty := ⟨y, Finset.mem_filter.2 ⟨hy, hLy⟩⟩
    have hxF := Finset.min'_mem _ hne
    set x := (Q.filter (L ≤ ·)).min' hne with hxdef
    have hx : x ∈ Q := (Finset.mem_filter.1 hxF).1
    have hLx : L ≤ x := (Finset.mem_filter.1 hxF).2
    have hmin : ∀ z ∈ Q, L ≤ z → x ≤ z := fun z hz hLz =>
      Finset.min'_le _ z (Finset.mem_filter.2 ⟨hz, hLz⟩)
    have hxL' : x < L' := lt_of_le_of_lt (hmin y hy hLy) hyL'
    obtain ⟨b, hb⟩ := succ_eq h hx
    have hk : ∀ q ∈ kids Q x, q ∈ rts := fun q hq =>
      (i.mem q).2 (kids_sub_roots h hx hLx hmin hq)
    have hslf : (rts.filter (fun r => decide (r ∈ kids Q x))).toFinset = kids Q x := by
      ext q
      rw [List.mem_toFinset, List.mem_filter]
      simp only [decide_eq_true_eq]
      exact ⟨fun hq => hq.2, fun hq => ⟨hk q hq, hq⟩⟩
    have hprod : lprod (rts.filter (fun r => decide (r ∈ kids Q x))) = ∏ q ∈ kids Q x, q := by
      rw [lprod_eq]
      have e : ∏ q ∈ kids Q x, q
          = ∏ q ∈ (rts.filter (fun r => decide (r ∈ kids Q x))).toFinset, q := by rw [hslf]
      rw [e, List.prod_toFinset _ (i.nodup.filter _)]
      simp
    have hsl : rts.filter (fun r => decide (r ∈ kids Q x)) ∈ subl rts := mem_subl_filter _ _
    have hppos : 0 < ∏ q ∈ kids Q x, q := by
      rcases Nat.eq_zero_or_pos (∏ q ∈ kids Q x, q) with h0 | h0
      · rw [h0] at hb
        omega
      · exact h0
    have hb2 : 2 ^ b * (∏ q ∈ kids Q x, q) ≤ L' := by omega
    have hbr : b ≤ Nat.log2 (L' / ∏ q ∈ kids Q x, q) + 1 := by
      have h1 : 2 ^ b ≤ L' / ∏ q ∈ kids Q x, q := (Nat.le_div_iff_mul_le hppos).2 hb2
      have h3 := (Nat.le_log2 (by
        have : 0 < 2 ^ b := by positivity
        omega)).2 h1
      omega
    unfold candOk at hcand
    have h1 := List.all_eq_true.1 hcand _ hsl
    rw [hprod] at h1
    have hxe : 2 ^ b * (∏ q ∈ kids Q x, q) - 1 = x := by
      rw [← hb]
      rfl
    have h2 := candLoop_sound hppos _ h1 b hbr (by rw [hxe]; exact hLx)
    rw [hxe] at h2
    unfold candTest at h2
    have h3 : (ws.any fun f => decide (1 < f) && decide (f < x) && (x % f == 0)) = true := by
      simp only [Bool.or_eq_true] at h2
      rcases h2 with h4 | h4
      · exfalso
        simp at h4
        omega
      · exact h4
    obtain ⟨f, _, hf⟩ := List.any_eq_true.1 h3
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
    obtain ⟨⟨hf1, hf2⟩, hf3⟩ := hf
    have hfd : f ∣ x := Nat.dvd_of_mod_eq_zero hf3
    rcases (Nat.dvd_prime (h.prime hx)).1 hfd with h5 | h5 <;> omega
  | K S b t1 t2 ih1 ih2 =>
    intro rts n d L hc Q h i
    simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨hS, hsub⟩, h1⟩, h2⟩ := hc
    have hsub' : ∀ s ∈ S, s ∈ rts := fun s hs => by simpa using hsub s hs
    by_cases hx : L ∈ Q
    · exact ih1 _ _ _ _ h1 Q h (i.take h hx S b hS hsub')
    · apply ih2 _ _ _ _ h2 Q h
      apply i.advance (Nat.le_succ L)
      intro y hy hLy
      have hne : y ≠ L := fun he => hx (he ▸ hy)
      omega

theorem inv0 (h : Closed Q) : Inv Q 3 [] 1 1 := by
  have hb : below Q 3 = ∅ := by
    ext y
    constructor
    · intro hm
      have h0 := mem_below.1 hm
      have h1 := (h.prime h0.1).two_le
      have h2 := h.ne_two h0.1
      omega
    · intro hm
      simp at hm
  have hr : roots Q 3 = ∅ := by
    unfold roots
    rw [hb]
    simp
  exact ⟨List.nodup_nil, by intro r; rw [hr]; simp, by rw [hb]; simp, by rw [hb]; simp⟩

end ThmA


-- ===== ThmAGraham =====





/-!
# Graham's theorem from Theorem A

`graham_of_theoremA : TheoremA → GrahamTheorem`.

Steps: (1) the unitary divisor sum of `2^a * m` (`m` odd squarefree) is `(2^a+1) * ∏ (p+1)`;
(2) Theorem A bounds `a ≤ 35`; (3) a kernel-checked closure chase settles each `a ≤ 35`.
-/

set_option maxRecDepth 100000

namespace ThmA

open Finset

/-! ## The unitary divisor sum -/

def sigmaStar (n : ℕ) : ℕ := ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d

theorem sigmaStar_of_perfect {n : ℕ} (h : IsUnitaryPerfect n) : sigmaStar n = 2 * n := by
  obtain ⟨hs, hn⟩ := h
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (properUnitaryDivisors n) := by
    ext d
    simp only [properUnitaryDivisors, Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, _⟩, hc⟩
      have hle := Nat.le_of_dvd hn hd
      have hpos := Nat.pos_of_dvd_of_pos hd hn
      by_cases hdn : d = n
      · exact Or.inl hdn
      · exact Or.inr ⟨⟨hpos, by omega⟩, hd, hc⟩
    · rintro (hdn | ⟨⟨_, _⟩, hd, hc⟩)
      · rw [hdn]
        refine ⟨⟨dvd_refl _, by omega⟩, ?_⟩
        rw [Nat.div_self hn]
        exact Nat.coprime_one_right _
      · exact ⟨⟨hd, by omega⟩, hc⟩
  have hnot : n ∉ properUnitaryDivisors n := by
    simp [properUnitaryDivisors]
  unfold sigmaStar
  rw [hset, Finset.sum_insert hnot, hs]
  ring

theorem sigmaStar_mul {u v : ℕ} (huv : Nat.Coprime u v) (hu : 0 < u) (hv : 0 < v) :
    sigmaStar (u * v) = sigmaStar u * sigmaStar v := by
  unfold sigmaStar
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun p _ => p.1 * p.2)
  · rintro ⟨d1, d2⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨⟨h1, _⟩, c1⟩, ⟨⟨h2, _⟩, c2⟩⟩ := hp
    refine ⟨⟨mul_dvd_mul h1 h2, by positivity⟩, ?_⟩
    rw [Nat.mul_div_mul_comm h1 h2]
    have c12 : Nat.Coprime d1 (v / d2) :=
      Nat.Coprime.coprime_dvd_left h1 (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd h2) huv)
    have c21 : Nat.Coprime d2 (u / d1) :=
      Nat.Coprime.coprime_dvd_left h2
        (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd h1) huv.symm)
    exact Nat.coprime_mul_iff_left.2
      ⟨Nat.coprime_mul_iff_right.2 ⟨c1, c12⟩, Nat.coprime_mul_iff_right.2 ⟨c21, c2⟩⟩
  · rintro ⟨d1, d2⟩ hp ⟨e1, e2⟩ hq heq
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hp hq
    obtain ⟨⟨⟨hd1, _⟩, _⟩, ⟨⟨hd2, _⟩, _⟩⟩ := hp
    obtain ⟨⟨⟨he1, _⟩, _⟩, ⟨⟨he2, _⟩, _⟩⟩ := hq
    have heq' : d1 * d2 = e1 * e2 := heq
    have cde : Nat.Coprime d1 e2 :=
      Nat.Coprime.coprime_dvd_left hd1 (Nat.Coprime.coprime_dvd_right he2 huv)
    have ced : Nat.Coprime e1 d2 :=
      Nat.Coprime.coprime_dvd_left he1 (Nat.Coprime.coprime_dvd_right hd2 huv)
    have h1 : d1 ∣ e1 := cde.dvd_of_dvd_mul_right (heq' ▸ dvd_mul_right d1 d2)
    have h2 : e1 ∣ d1 := ced.dvd_of_dvd_mul_right (heq'.symm ▸ dvd_mul_right e1 e2)
    have h3 : d1 = e1 := Nat.dvd_antisymm h1 h2
    have hd1pos : 0 < d1 := Nat.pos_of_dvd_of_pos hd1 hu
    rw [h3] at heq' hd1pos
    have h4 : d2 = e2 := Nat.eq_of_mul_eq_mul_left hd1pos heq'
    rw [h3, h4]
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hd, _⟩, hc⟩ := hd
    obtain ⟨d1, d2, h1, h2, rfl⟩ := (Nat.dvd_mul).1 hd
    rw [Nat.mul_div_mul_comm h1 h2] at hc
    obtain ⟨ca, cb⟩ := Nat.coprime_mul_iff_left.1 hc
    refine ⟨(d1, d2), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨⟨h1, hu.ne'⟩, (Nat.coprime_mul_iff_right.1 ca).1⟩,
      ⟨⟨h2, hv.ne'⟩, (Nat.coprime_mul_iff_right.1 cb).2⟩⟩
  · intro p _
    rfl

theorem sigmaStar_prime {p : ℕ} (hp : p.Prime) : sigmaStar p = p + 1 := by
  unfold sigmaStar
  rw [hp.divisors, Finset.filter_true_of_mem, Finset.sum_pair hp.one_lt.ne]
  · ring
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with hd | hd
    · rw [hd]; exact Nat.coprime_one_left _
    · rw [hd, Nat.div_self hp.pos]; exact Nat.coprime_one_right _

theorem sigmaStar_two_pow {a : ℕ} (ha : 1 ≤ a) : sigmaStar (2 ^ a) = 2 ^ a + 1 := by
  have h2a : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hset : (2 ^ a).divisors.filter (fun d : ℕ => Nat.Coprime d (2 ^ a / d)) = {1, 2 ^ a} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, _⟩, hc⟩
      obtain ⟨i, hi, hdi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
      rw [hdi, Nat.pow_div hi (by norm_num)] at hc
      by_cases h0 : i = 0
      · left; rw [hdi, h0]; rfl
      · by_cases hia : i = a
        · right; rw [hdi, hia]
        · exfalso
          have hx : 2 ∣ 2 ^ i := dvd_pow_self 2 h0
          have hy : 2 ∣ 2 ^ (a - i) := dvd_pow_self 2 (by omega)
          have hg := Nat.dvd_gcd hx hy
          have hc' : Nat.gcd (2 ^ i) (2 ^ (a - i)) = 1 := hc
          rw [hc'] at hg
          omega
    · rintro (hd | hd)
      · rw [hd]
        exact ⟨⟨one_dvd _, by omega⟩, Nat.coprime_one_left _⟩
      · rw [hd]
        refine ⟨⟨dvd_refl _, by omega⟩, ?_⟩
        rw [Nat.div_self (by omega)]
        exact Nat.coprime_one_right _
  unfold sigmaStar
  rw [hset, Finset.sum_pair (by omega)]
  ring

theorem sigmaStar_one : sigmaStar 1 = 1 := by
  decide

theorem sigmaStar_prod (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    sigmaStar (∏ p ∈ Q, p) = ∏ p ∈ Q, (p + 1) := by
  induction Q using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact sigmaStar_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hQ p (Finset.mem_insert_of_mem hp)
    have hap := hQ a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes hap (hs p hp)).2 (fun he => ha (he ▸ hp))
    rw [sigmaStar_mul hcop hap.pos (Finset.prod_pos (fun p hp => (hs p hp).pos)),
      sigmaStar_prime hap, ih hs]

/-! ## rho as a quotient -/

theorem rho_eq_div (Q : Finset ℕ) (hpos : ∀ p ∈ Q, 0 < p) :
    rho Q = ((∏ p ∈ Q, (p + 1) : ℕ) : ℚ) / ((∏ p ∈ Q, p : ℕ) : ℚ) := by
  push_cast
  unfold rho
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have h1 : (p : ℚ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
  rw [eq_div_iff h1, add_mul, one_mul, one_div, inv_mul_cancel₀ h1]

/-! ## The closure chase for a fixed exponent `a` -/

def rbound (q : ℕ) : ℕ := 2 ^ (Nat.log2 q / 2 + 1)

def isPrimeB (q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range (rbound q)).all (fun d => decide (d < 2) || (q % d != 0))

theorem isPrimeB_sound {q : ℕ} (h : isPrimeB q = true) : q.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hf2 := Nat.minFac_prime (by omega : q ≠ 1)
  have hfd := Nat.minFac_dvd q
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < q) hnp
  have hlt : Nat.minFac q < rbound q := by
    unfold rbound
    by_contra hc
    have h1 : 2 ^ (Nat.log2 q / 2 + 1) ≤ Nat.minFac q := not_lt.1 hc
    have h2' : (2 ^ (Nat.log2 q / 2 + 1)) ^ 2 ≤ (Nat.minFac q) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : q < 2 ^ (Nat.log2 q + 1) := Nat.lt_log2_self
    have h4 : 2 ^ (Nat.log2 q + 1) ≤ (2 ^ (Nat.log2 q / 2 + 1)) ^ 2 := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by norm_num)
      omega
    omega
  rcases hall _ hlt with h5 | h5
  · have := hf2.two_le
    omega
  · exact h5 (Nat.mod_eq_zero_of_dvd hfd)

def chase : ℕ → List ℕ → List ℕ → Bool
  | _, _, [] => true
  | acc, P, q :: rest =>
      isPrimeB q && (q != 2) && (acc % q == 0) && !P.contains q &&
      chase (acc * (q + 1)) (q :: P) rest

def entryOk (a : ℕ) (F : List ℕ) (k : Option ℕ) : Bool :=
  chase (2 ^ a + 1) [] F &&
  match k with
  | some q => isPrimeB q && (q != 2) &&
      (((2 ^ a + 1) * (F.map (· + 1)).prod) % (q * q) == 0)
  | none => ((2 ^ a + 1) * (F.map (· + 1)).prod == 2 ^ (a + 1) * F.prod)

section chase
variable {a : ℕ} {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2)
  (hE : (2 ^ a + 1) * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * ∏ p ∈ Q, p)
include hQ hE

theorem g_mem {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ (2 ^ a + 1) * ∏ p ∈ Q, (p + 1)) : q ∈ Q := by
  rw [hE] at hd
  rcases (Nat.Prime.dvd_mul hq).1 hd with h3 | h3
  · have h4 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h3)
    exact absurd h4 hq2
  · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h3
    have h4 : q = r := (Nat.prime_dvd_prime_iff_eq hq (hQ r hr).1).1 hqr
    exact h4 ▸ hr

theorem g_not_sq {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ¬ q ^ 2 ∣ (2 ^ a + 1) * ∏ p ∈ Q, (p + 1) := by
  rw [hE]
  intro hd
  have hc : Nat.Coprime (q ^ 2) (2 ^ (a + 1)) :=
    Nat.Coprime.pow 2 (a + 1) ((Nat.coprime_primes hq Nat.prime_two).2 hq2)
  exact not_sq_dvd_prod_primes hq Q (fun p hp => (hQ p hp).1) (hc.dvd_of_dvd_mul_left hd)

omit hQ hE in
theorem list_prod_dvd (f : ℕ → ℕ) (P : List ℕ) (hP : P.Nodup) (hPQ : ∀ p ∈ P, p ∈ Q) :
    (P.map f).prod ∣ ∏ p ∈ Q, f p := by
  rw [← List.prod_toFinset f hP]
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  exact hPQ p (List.mem_toFinset.1 hp)

theorem chase_sound : ∀ (F P : List ℕ) (acc : ℕ), chase acc P F = true → P.Nodup →
    (∀ p ∈ P, p ∈ Q) → acc = (2 ^ a + 1) * (P.map (· + 1)).prod →
    (F.reverse ++ P).Nodup ∧ ∀ p ∈ F.reverse ++ P, p ∈ Q := by
  intro F
  induction F with
  | nil =>
    intro P acc _ hP hPQ _
    simpa using ⟨hP, hPQ⟩
  | cons q rest ih =>
    intro P acc hc hP hPQ hacc
    simp only [chase, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not] at hc
    obtain ⟨⟨⟨⟨hpr, hq2⟩, hmod⟩, hnotin⟩, hrec⟩ := hc
    have hq := isPrimeB_sound hpr
    have hqQ : q ∈ Q := by
      apply g_mem hQ hE hq hq2
      have h1 : q ∣ acc := Nat.dvd_of_mod_eq_zero hmod
      rw [hacc] at h1
      exact h1.trans (mul_dvd_mul_left _ (list_prod_dvd (· + 1) P hP hPQ))
    have hres := ih (q :: P) (acc * (q + 1)) hrec (List.nodup_cons.2 ⟨hnotin, hP⟩)
      (by
        intro p hp
        rcases List.mem_cons.1 hp with hp | hp
        · rw [hp]; exact hqQ
        · exact hPQ p hp)
      (by
        rw [hacc, List.map_cons, List.prod_cons]
        ring)
    simpa using hres

theorem entry_sound {F : List ℕ} {k : Option ℕ} (h : entryOk a F k = true) :
    k = none ∧ ∏ p ∈ Q, p = F.prod := by
  unfold entryOk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hch, hk⟩ := h
  have hcs := chase_sound hQ hE F [] (2 ^ a + 1) hch List.nodup_nil (by simp) (by simp)
  rw [List.append_nil] at hcs
  have hFn : F.Nodup := List.nodup_reverse.1 hcs.1
  have hFQ : ∀ p ∈ F, p ∈ Q := fun p hp => hcs.2 p (List.mem_reverse.2 hp)
  cases k with
  | some q =>
    exfalso
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hk
    obtain ⟨⟨hpr, hq2⟩, hmod⟩ := hk
    have hq := isPrimeB_sound hpr
    apply g_not_sq hQ hE hq hq2
    rw [pow_two]
    exact (Nat.dvd_of_mod_eq_zero hmod).trans
      (mul_dvd_mul_left _ (list_prod_dvd (· + 1) F hFn hFQ))
  | none =>
    refine ⟨rfl, ?_⟩
    simp only [beq_iff_eq] at hk
    have hsub : F.toFinset ⊆ Q := fun p hp => hFQ p (List.mem_toFinset.1 hp)
    have e1 : ∏ p ∈ F.toFinset, (p + 1) = (F.map (· + 1)).prod := List.prod_toFinset _ hFn
    have e0 : ∏ p ∈ F.toFinset, p = F.prod := by
      rw [List.prod_toFinset _ hFn]
      simp
    have s1 := Finset.prod_sdiff (f := fun p => p + 1) hsub
    have s0 := Finset.prod_sdiff (f := fun p => p) hsub
    have hpos0 : 0 < ∏ p ∈ F.toFinset, p :=
      Finset.prod_pos (fun p hp => (hQ p (hsub hp)).1.pos)
    have hG : ∏ p ∈ Q \ F.toFinset, (p + 1) = ∏ p ∈ Q \ F.toFinset, p := by
      have hE' := hE
      rw [← s1, ← s0] at hE'
      have hk' : (2 ^ a + 1) * ∏ p ∈ F.toFinset, (p + 1) = 2 ^ (a + 1) * ∏ p ∈ F.toFinset, p := by
        rw [e1, e0]
        exact hk
      have h3 : 2 ^ (a + 1) * (∏ p ∈ F.toFinset, p) * ∏ p ∈ Q \ F.toFinset, (p + 1)
          = 2 ^ (a + 1) * (∏ p ∈ F.toFinset, p) * ∏ p ∈ Q \ F.toFinset, p := by
        calc 2 ^ (a + 1) * (∏ p ∈ F.toFinset, p) * ∏ p ∈ Q \ F.toFinset, (p + 1)
            = (2 ^ a + 1) * (∏ p ∈ F.toFinset, (p + 1)) * ∏ p ∈ Q \ F.toFinset, (p + 1) := by
              rw [hk']
          _ = (2 ^ a + 1) * ((∏ p ∈ Q \ F.toFinset, (p + 1)) * ∏ p ∈ F.toFinset, (p + 1)) := by
              ring
          _ = 2 ^ (a + 1) * ((∏ p ∈ Q \ F.toFinset, p) * ∏ p ∈ F.toFinset, p) := hE'
          _ = 2 ^ (a + 1) * (∏ p ∈ F.toFinset, p) * ∏ p ∈ Q \ F.toFinset, p := by
              ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by positivity) hpos0) h3
    have hempty : Q \ F.toFinset = ∅ := by
      by_contra hne
      have hne' : (Q \ F.toFinset).Nonempty := Finset.nonempty_iff_ne_empty.2 hne
      have hlt : ∏ p ∈ Q \ F.toFinset, p < ∏ p ∈ Q \ F.toFinset, (p + 1) :=
        Finset.prod_lt_prod_of_nonempty
          (fun p hp => (hQ p (Finset.mem_sdiff.1 hp).1).1.pos) (fun p _ => Nat.lt_succ_self p) hne'
      omega
    have hQF : Q = F.toFinset :=
      Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 hempty) hsub
    rw [← e0, ← hQF]

end chase

def gcert : List (ℕ × List ℕ × Option ℕ) :=
  [(1, [3], none),
   (2, [5, 3], none),
   (3, [], some 3),
   (4, [17], some 3),
   (5, [3, 11], some 3),
   (6, [5, 3, 13, 7], none),
   (7, [3, 43, 11], some 3),
   (8, [257, 3, 43, 11], some 3),
   (9, [], some 3),
   (10, [], some 5),
   (11, [3, 683], some 3),
   (12, [17], some 3),
   (13, [3, 2731, 683], some 3),
   (14, [5, 3, 29], some 3),
   (15, [], some 3),
   (16, [65537], some 3),
   (17, [3, 43691], some 3),
   (18, [5, 3, 13, 7, 37, 19], some 5),
   (19, [3, 174763, 43691], some 3),
   (20, [17], some 3),
   (21, [], some 3),
   (22, [5, 3, 397, 199], some 5),
   (23, [3, 2796203], some 3),
   (24, [97], some 7),
   (25, [3, 11], some 3),
   (26, [5, 3, 53], some 3),
   (27, [], some 3),
   (28, [17], some 3),
   (29, [3, 59], some 3),
   (30, [], some 5),
   (31, [3, 715827883, 59], some 3),
   (32, [641, 3, 107], some 3),
   (33, [], some 3),
   (34, [5, 3, 137], some 3),
   (35, [3, 11], some 3)]

def gsol (n : ℕ) : Bool := n == 6 || n == 60 || n == 87360

def gOk (a : ℕ) : Bool :=
  match gcert.lookup a with
  | some (F, k) => entryOk a F k && (k.isSome || gsol (2 ^ a * F.prod))
  | none => false

theorem gcert_ok : (List.range 36).all (fun a => a == 0 || gOk a) = true := by
  decide +kernel

theorem graham_finite {a : ℕ} (h1 : 1 ≤ a) (h35 : a ≤ 35) {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2)
    (hE : (2 ^ a + 1) * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * ∏ p ∈ Q, p) :
    2 ^ a * ∏ p ∈ Q, p = 6 ∨ 2 ^ a * ∏ p ∈ Q, p = 60 ∨ 2 ^ a * ∏ p ∈ Q, p = 87360 := by
  have hall := List.all_eq_true.1 gcert_ok a (List.mem_range.2 (by omega))
  have hok : gOk a = true := by
    rcases Bool.or_eq_true_iff.1 hall with h0 | h0
    · rw [beq_iff_eq] at h0
      omega
    · exact h0
  unfold gOk at hok
  cases hl : gcert.lookup a with
  | none =>
    rw [hl] at hok
    exact absurd hok (by simp)
  | some Fk =>
    obtain ⟨F, k⟩ := Fk
    rw [hl] at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨he, hs⟩ := hok
    obtain ⟨hk, hprod⟩ := entry_sound hQ hE he
    rw [hk] at hs
    rw [hprod]
    simpa [gsol, or_assoc] using hs

/-! ## Graham's theorem -/

theorem graham_of_theoremA (hA : TheoremA) : GrahamTheorem := by
  intro n a m hperf hn hodd hsq
  have hsig := sigmaStar_of_perfect hperf
  have hm : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hsq
  have hQ : ∀ p ∈ m.primeFactors, p.Prime ∧ p ≠ 2 := by
    intro p hp
    refine ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
    intro h2
    have hd := Nat.dvd_of_mem_primeFactors hp
    rw [h2] at hd
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hd)
  have hpos : ∀ p ∈ m.primeFactors, 0 < p := fun p hp => (hQ p hp).1.pos
  have hprodpos : 0 < ∏ p ∈ m.primeFactors, p := Finset.prod_pos hpos
  have hsm : sigmaStar m = ∏ p ∈ m.primeFactors, (p + 1) := by
    have := sigmaStar_prod m.primeFactors (fun p hp => (hQ p hp).1)
    rw [hm] at this
    exact this
  have hre := rho_eq_div m.primeFactors hpos
  have hDq : (0 : ℚ) < ((∏ p ∈ m.primeFactors, p : ℕ) : ℚ) := by exact_mod_cast hprodpos
  by_cases ha : a = 0
  · exfalso
    rw [ha, pow_zero, one_mul] at hn
    rw [hn, hsm] at hsig
    have hcl : Closed m.primeFactors := ⟨hQ, 1, by rw [hm, hsig]; norm_num⟩
    apply (hA _ hcl).1
    rw [hre, hsig, hm]
    have hmq : (m : ℚ) ≠ 0 := by
      rw [hm] at hDq
      exact hDq.ne'
    push_cast
    field_simp
  · have ha1 : 1 ≤ a := by omega
    have hcop : Nat.Coprime (2 ^ a) m := by
      apply Nat.Coprime.pow_left
      rw [Nat.coprime_two_left]
      exact hodd
    have hmpos : 0 < m := by
      rw [← hm]
      exact hprodpos
    have hE : (2 ^ a + 1) * ∏ p ∈ m.primeFactors, (p + 1)
        = 2 ^ (a + 1) * ∏ p ∈ m.primeFactors, p := by
      rw [hn, sigmaStar_mul hcop (by positivity) hmpos, sigmaStar_two_pow ha1, hsm] at hsig
      rw [hsig, hm]
      ring
    have hcl : Closed m.primeFactors := ⟨hQ, a + 1, Dvd.intro_left _ hE⟩
    have hEq : ((2 : ℚ) ^ a + 1) * ((∏ p ∈ m.primeFactors, (p + 1) : ℕ) : ℚ)
        = (2 : ℚ) ^ (a + 1) * ((∏ p ∈ m.primeFactors, p : ℕ) : ℚ) := by
      exact_mod_cast hE
    have hpa : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
    have hrho : rho m.primeFactors = (2 : ℚ) ^ (a + 1) / ((2 : ℚ) ^ a + 1) := by
      rw [hre, div_eq_div_iff hDq.ne' (by positivity)]
      linarith
    have hlt : rho m.primeFactors < 2 := by
      rw [hrho, div_lt_iff₀ (by positivity), pow_succ]
      linarith
    have hgap := (hA _ hcl).2.1 hlt
    have hgap2 : (2 : ℚ) - rho m.primeFactors = 2 / ((2 : ℚ) ^ a + 1) := by
      rw [hrho, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity), pow_succ]
      ring
    rw [hgap2, gt_iff_lt, div_lt_div_iff₀ (by norm_num) (by positivity)] at hgap
    have ha35 : a ≤ 35 := by
      by_contra hcon
      have h36 : (2 : ℚ) ^ 36 ≤ (2 : ℚ) ^ a :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at h36
      linarith
    rw [hn, ← hm]
    exact graham_finite ha1 ha35 hQ hE

end ThmA


-- ===== Row6Checker =====


/-!
# Gap certificates for a fixed repeated part `K = z^e` (PROVEN row 6): the checker (no Mathlib)

Configuration: `Q` a finite set of odd primes `≠ z` with `(z^e+1) ∏_{p∈Q} (p+1) ∣ 2^B z^e ∏_{p∈Q} p`.
Claim checked: `ρ(K) ρ(Q) ≤ 2 - 1/N` or `ρ(K) ρ(Q) > 2`, `ρ(K) = 1 + z^-e`.

State `(rts, c, n, d, L)`: `rts` = roots of `Q ∩ [1, L)` (members with no parent below `L` and not dividing `z^e+1`),
`c = e - Σ_{p ∈ Q, p < L} v_z(p+1)`, `n = (z^e+1) ∏ (p+1)`, `d = z^e ∏ p` over `Q ∩ [1, L)`.

* `U` : `n/d > 2`.
* `T` : tail bound `n/d · P/(P-4) · ∏_r hh(max(L, 2r-1)) · hh(L)^c ≤ 2 - 1/N`, `P = 2^(log2 L + 1)`.
* `A L' ws t` : every candidate `2^b z^j ∏S - 1` (`S ⊆ rts`, `j ≤ c`) in `[L, L')` is `z` or has a divisor in `ws`.
* `K S j b t1 t2` : `L + 1 = 2^b z^j ∏S`; `t1`: `L ∈ Q`, `t2`: `L ∉ Q`.
* `O o` : `1 < o < L`, `o` odd, `o ∣ z^e+1`, `z ∤ o`, `gcd(o, d) = 1`: impossible (a prime of `o` must be in `Q`).
-/

namespace Row6

open ThmA (lprod subl TnOf TdOf)

inductive Cert where
  | U : Cert
  | T : Cert
  | A (L' : Nat) (ws : List Nat) (t : Cert) : Cert
  | K (S : List Nat) (j b : Nat) (t1 t2 : Cert) : Cert
  | O (o : Nat) : Cert

structure Params where
  z : Nat
  e : Nat
  N : Nat

def tailOk (P : Params) (rts : List Nat) (c n d L : Nat) : Bool :=
  decide (4 ≤ L) &&
  decide (n * (2 ^ (Nat.log2 L + 1) * TnOf rts L * (L + 1) ^ c) * P.N
      ≤ (2 * P.N - 1) * d * ((2 ^ (Nat.log2 L + 1) - 4) * TdOf rts L * (L - 1) ^ c))

def candTest (P : Params) (y L L' : Nat) (ws : List Nat) : Bool :=
  !(decide (L ≤ y) && decide (y < L')) || (y == P.z) ||
    ws.any fun f => decide (1 < f) && decide (f < y) && (y % f == 0)

def candLoop (P : Params) (D L L' : Nat) (ws : List Nat) : Nat → Bool
  | 0 => candTest P (2 ^ 0 * D - 1) L L' ws
  | b + 1 => decide (2 ^ (b + 1) * D ≤ L) ||
      (candTest P (2 ^ (b + 1) * D - 1) L L' ws && candLoop P D L L' ws b)

def candOk (P : Params) (rts : List Nat) (c L L' : Nat) (ws : List Nat) : Bool :=
  (subl rts).all fun S => (List.range (c + 1)).all fun j =>
    candLoop P (P.z ^ j * lprod S) L L' ws (Nat.log2 (L' / (P.z ^ j * lprod S)) + 1)

def check (P : Params) : Cert → List Nat → Nat → Nat → Nat → Nat → Bool
  | .U, _, _, n, d, _ => decide (2 * d < n)
  | .T, rts, c, n, d, L => tailOk P rts c n d L
  | .A L' ws t, rts, c, n, d, L => decide (L ≤ L') && candOk P rts c L L' ws && check P t rts c n d L'
  | .K S j b t1 t2, rts, c, n, d, L =>
      (2 ^ b * (P.z ^ j * lprod S) == L + 1) && S.all (fun s => rts.contains s) && decide (j ≤ c) &&
      check P t1 (rts.filter (fun r => !S.contains r) ++ (if (P.z ^ P.e + 1) % L == 0 then [] else [L]))
        (c - j) (n * (L + 1)) (d * L) (L + 1) &&
      check P t2 rts c n d (L + 1)
  | .O o, _, _, _, d, L =>
      decide (1 < o) && decide (o < L) && (o % 2 == 1) && ((P.z ^ P.e + 1) % o == 0) &&
      (o % P.z != 0) && (Nat.gcd o d == 1)

def run (P : Params) (cert : Cert) : Bool :=
  check P cert [] P.e (P.z ^ P.e + 1) (P.z ^ P.e) 3

end Row6


-- ===== Row6Sound =====



/-!
# Gap certificates for a fixed repeated part `K = z^e`: soundness of `Row6.check`

`KConf z e Q`: `Q` a finite set of odd primes `≠ z` with `(z^e+1) ∏ (p+1) ∣ 2^B z^e ∏ p` (global/PROOFS.txt §0,
a finite configuration `(z^e, Q)`).  `rhoK z e Q = (1 + z^-e) ρ(Q)`.
`check_sound`: an accepted certificate proves `rhoK ≤ 2 - 1/N ∨ rhoK > 2` for every such `Q`.
Same structure as `ThmASound` (Theorem A); new: `z`-capacity `c`, members dividing `z^e+1` (never roots),
tail factor `hh(L)^c` for future bottoms `2^b z^j - 1`, and the obligation node `O`.
-/

namespace Row6

open ThmA (rho hh g aa mm PP lprod subl TnOf TdOf one_le_prod rho_nonneg rho_mono hh_anti one_le_hh
  g_anti one_le_g g_step g_step_eq mm_anti one_le_mm mm_step PP_gt lprod_eq mem_subl_filter list_g TdOf_pos
  not_sq_dvd_prod_primes below mem_below kids mem_kids)

def KConf (z e : ℕ) (Q : Finset ℕ) : Prop :=
  (∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ z) ∧ ∃ B, (z ^ e + 1) * ∏ p ∈ Q, (p + 1) ∣ 2 ^ B * (z ^ e * ∏ p ∈ Q, p)

def rhoK (z e : ℕ) (Q : Finset ℕ) : ℚ := (1 + 1 / (z : ℚ) ^ e) * rho Q

def GoodK (z e N : ℕ) (Q : Finset ℕ) : Prop := rhoK z e Q ≤ 2 - 1 / (N : ℚ) ∨ rhoK z e Q > 2

def roots (z e : ℕ) (Q : Finset ℕ) (L : ℕ) : Finset ℕ :=
  (below Q L).filter (fun r => ¬ r ∣ z ^ e + 1 ∧ ∀ p ∈ below Q L, ¬ r ∣ p + 1)

variable {z e : ℕ} {Q : Finset ℕ}

theorem mem_roots {L r : ℕ} : r ∈ roots z e Q L ↔
    (r ∈ Q ∧ r < L) ∧ ¬ r ∣ z ^ e + 1 ∧ ∀ p, p ∈ Q → p < L → ¬ r ∣ p + 1 := by
  unfold roots
  rw [Finset.mem_filter, mem_below]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun p hp hpL => h3 p (mem_below.2 ⟨hp, hpL⟩)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun p hp => h3 p (mem_below.1 hp).1 (mem_below.1 hp).2⟩

section conf
variable (hz : z.Prime) (hz2 : z ≠ 2) (h : KConf z e Q)
include hz hz2 h

theorem KC.prime {p : ℕ} (hp : p ∈ Q) : p.Prime := (h.1 p hp).1
theorem KC.ne_two {p : ℕ} (hp : p ∈ Q) : p ≠ 2 := (h.1 p hp).2.1
theorem KC.ne_z {p : ℕ} (hp : p ∈ Q) : p ≠ z := (h.1 p hp).2.2
theorem KC.odd {p : ℕ} (hp : p ∈ Q) : Odd p := (KC.prime hz hz2 h hp).odd_of_ne_two (KC.ne_two hz hz2 h hp)

/-- an odd prime `q ≠ z` dividing a divisor of `(z^e+1) ∏(p+1)` divides `∏Q`, and `q²` does not divide it -/
theorem KC.div {q D : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z) (hD : D ∣ (z ^ e + 1) * ∏ p ∈ Q, (p + 1)) :
    (q ∣ D → q ∣ ∏ p ∈ Q, p) ∧ ¬ q ^ 2 ∣ D := by
  obtain ⟨B, hB⟩ := h.2
  have hcop : Nat.Coprime q (2 ^ B * z ^ e) :=
    Nat.Coprime.mul_right (Nat.Coprime.pow_right _ ((Nat.coprime_primes hq Nat.prime_two).2 hq2))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes hq hz).2 hqz))
  refine ⟨fun hd => ?_, fun h2 => ?_⟩
  · have := hd.trans (hD.trans hB)
    rw [← mul_assoc] at this
    exact hcop.dvd_of_dvd_mul_left this
  · have := h2.trans (hD.trans hB)
    rw [← mul_assoc] at this
    exact not_sq_dvd_prod_primes hq Q (fun p hp => KC.prime hz hz2 h hp)
      ((Nat.Coprime.pow_left 2 hcop).dvd_of_dvd_mul_left this)

theorem KC.dvd_of_sub {A : Finset ℕ} (hA : A ⊆ Q) :
    (z ^ e + 1) * ∏ p ∈ A, (p + 1) ∣ (z ^ e + 1) * ∏ p ∈ Q, (p + 1) :=
  mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset _ _ _ hA)

theorem KC.mem_of_dvd {q D : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z)
    (hD : D ∣ (z ^ e + 1) * ∏ p ∈ Q, (p + 1)) (hd : q ∣ D) : q ∈ Q := by
  have h1 := (KC.div hz hz2 h hq hq2 hqz hD).1 hd
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h1
  rwa [(Nat.prime_dvd_prime_iff_eq hq (KC.prime hz hz2 h hp)).1 hqp]

theorem KC.mem {x q : ℕ} (hx : x ∈ Q) (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z) (hd : q ∣ x + 1) : q ∈ Q :=
  KC.mem_of_dvd hz hz2 h hq hq2 hqz
    ((Finset.dvd_prod_of_mem _ hx).trans (dvd_mul_left _ _)) hd

theorem KC.mem_obl {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z) (hd : q ∣ z ^ e + 1) : q ∈ Q :=
  KC.mem_of_dvd hz hz2 h hq hq2 hqz (dvd_mul_right _ _) hd

theorem KC.parent_unique {q p p' : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z) (hp : p ∈ Q) (hp' : p' ∈ Q)
    (h1 : q ∣ p + 1) (h2 : q ∣ p' + 1) : p = p' := by
  by_contra hne
  have hsub : ({p, p'} : Finset ℕ) ⊆ Q := by
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact hp
    · rw [Finset.mem_singleton.1 hw]; exact hp'
  have hD := (KC.dvd_of_sub hz hz2 h hsub).trans (dvd_refl _)
  rw [Finset.prod_pair hne] at hD
  exact (KC.div hz hz2 h hq hq2 hqz ((dvd_mul_left _ _).trans hD)).2 (by rw [pow_two]; exact mul_dvd_mul h1 h2)

theorem KC.not_obl_kid {q p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z) (hp : p ∈ Q)
    (h1 : q ∣ z ^ e + 1) (h2 : q ∣ p + 1) : False := by
  have hD : (z ^ e + 1) * (p + 1) ∣ (z ^ e + 1) * ∏ p ∈ Q, (p + 1) :=
    mul_dvd_mul_left _ (Finset.dvd_prod_of_mem _ hp)
  exact (KC.div hz hz2 h hq hq2 hqz hD).2 (by rw [pow_two]; exact mul_dvd_mul h1 h2)

/-- the total `z`-demand of the members is at most `e` -/
theorem KC.cap : ∑ p ∈ Q, (p + 1).factorization z ≤ e := by
  obtain ⟨B, hB⟩ := h.2
  have hne : ∀ p ∈ Q, p + 1 ≠ 0 := fun p _ => Nat.succ_ne_zero p
  have h1 : z ^ (∑ p ∈ Q, (p + 1).factorization z) ∣ ∏ p ∈ Q, (p + 1) := by
    have := Nat.ordProj_dvd (∏ p ∈ Q, (p + 1)) z
    rwa [Nat.factorization_prod hne, Finsupp.finset_sum_apply] at this
  have h2 := h1.trans ((dvd_mul_left _ _).trans hB)
  have hcop : Nat.Coprime (z ^ (∑ p ∈ Q, (p + 1).factorization z)) (2 ^ B * ∏ p ∈ Q, p) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hz Nat.prime_two).2 hz2)
    · exact Nat.Coprime.prod_right (fun p hp =>
        (Nat.coprime_primes hz (KC.prime hz hz2 h hp)).2 (Ne.symm (KC.ne_z hz hz2 h hp)))
  have h3 : z ^ (∑ p ∈ Q, (p + 1).factorization z) ∣ z ^ e := by
    rw [mul_left_comm] at h2
    exact hcop.dvd_of_dvd_mul_right h2
  exact (Nat.pow_dvd_pow_iff_le_right hz.one_lt).1 h3

/-- `x + 1 = 2^b z^j ∏ kids`, `j = v_z(x+1)` -/
theorem KC.succ_eq {x : ℕ} (hx : x ∈ Q) :
    ∃ b, x + 1 = 2 ^ b * (z ^ (x + 1).factorization z * ∏ q ∈ kids Q x, q) := by
  obtain ⟨b, m, hm, hxm0⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero x)
  have hxm : x + 1 = 2 ^ b * m := hxm0
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  obtain ⟨j, m', hzm', hmm'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 z hz.one_lt.ne'
  have hm'0 : m' ≠ 0 := by rintro rfl; simp at hmm'; exact hm0 hmm'
  have hj : (x + 1).factorization z = j := by
    rw [hxm, hmm', Nat.factorization_mul (by positivity) (mul_ne_zero (pow_ne_zero _ hz.ne_zero) hm'0),
      Nat.factorization_mul (pow_ne_zero _ hz.ne_zero) hm'0, Nat.prime_two.factorization_pow,
      hz.factorization_pow]
    simp [Finsupp.single_apply, Nat.factorization_eq_zero_of_not_dvd hzm', Ne.symm hz2]
  refine ⟨b, ?_⟩
  rw [hj]
  have hodd : ¬ 2 ∣ m' := by
    intro h2
    rw [← even_iff_two_dvd] at h2
    apply Nat.not_even_iff_odd.2 hm
    rw [hmm']
    exact h2.mul_left _
  have hsq : Squarefree m' := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact hodd ((dvd_mul_right 2 2).trans hqq)
    have hqz : q ≠ z := by
      rintro rfl
      exact hzm' ((dvd_mul_right q q).trans hqq)
    have hD : x + 1 ∣ (z ^ e + 1) * ∏ p ∈ Q, (p + 1) := (Finset.dvd_prod_of_mem _ hx).trans (dvd_mul_left _ _)
    apply (KC.div hz hz2 h hq hq2 hqz hD).2
    rw [pow_two, hxm, hmm']
    exact hqq.trans ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
  have hk : m'.primeFactors = kids Q x := by
    ext q
    rw [Nat.mem_primeFactors, mem_kids]
    constructor
    · rintro ⟨hq, hqm, _⟩
      have hq2 : q ≠ 2 := by rintro rfl; exact hodd hqm
      have hqz : q ≠ z := by rintro rfl; exact hzm' hqm
      have hd : q ∣ x + 1 := by
        rw [hxm, hmm']
        exact hqm.trans ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
      exact ⟨KC.mem hz hz2 h hx hq hq2 hqz hd, hd⟩
    · rintro ⟨hqQ, hd⟩
      have hq := KC.prime hz hz2 h hqQ
      refine ⟨hq, ?_, hm'0⟩
      rw [hxm, hmm'] at hd
      rcases (Nat.Prime.dvd_mul hq).1 hd with h3 | h3
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h3))
          (KC.ne_two hz hz2 h hqQ)
      · rcases (Nat.Prime.dvd_mul hq).1 h3 with h4 | h4
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hz).1 (hq.dvd_of_dvd_pow h4)) (KC.ne_z hz hz2 h hqQ)
        · exact h4
  rw [← hk, Nat.prod_primeFactors_of_squarefree hsq, hxm, hmm']

section step
variable {L x : ℕ} (hx : x ∈ Q) (hLx : L ≤ x) (hmin : ∀ y ∈ Q, L ≤ y → x ≤ y)
include hx hLx hmin

theorem kids_lt {q : ℕ} (hq : q ∈ kids Q x) : q < L := by
  rw [mem_kids] at hq
  by_contra hcon
  have h1 : x ≤ q := hmin q hq.1 (not_lt.1 hcon)
  have h2 : q ≤ x + 1 := Nat.le_of_dvd (Nat.succ_pos x) hq.2
  obtain ⟨a, ha⟩ := KC.odd hz hz2 h hx
  obtain ⟨b, hb⟩ := KC.odd hz hz2 h hq.1
  have hxq : q = x := by omega
  subst hxq
  have h3 : q ∣ 1 := (Nat.dvd_add_right (dvd_refl q)).1 hq.2
  have h4 := (KC.prime hz hz2 h hx).two_le
  have h5 := Nat.le_of_dvd one_pos h3
  omega

theorem kids_sub_roots {q : ℕ} (hq : q ∈ kids Q x) : q ∈ roots z e Q L := by
  have hlt := kids_lt hz hz2 h hx hLx hmin hq
  rw [mem_kids] at hq
  have hqp := KC.prime hz hz2 h hq.1
  have hq2 := KC.ne_two hz hz2 h hq.1
  have hqz := KC.ne_z hz hz2 h hq.1
  rw [mem_roots]
  refine ⟨⟨hq.1, hlt⟩, fun ho => KC.not_obl_kid hz hz2 h hqp hq2 hqz hx ho hq.2, fun p hp hpL hd => ?_⟩
  have h1 := KC.parent_unique hz hz2 h hqp hq2 hqz hp hx hd hq.2
  omega

theorem below_succ : below Q (x + 1) = insert x (below Q L) := by
  ext y
  simp only [mem_below, Finset.mem_insert]
  constructor
  · rintro ⟨hy, hyx⟩
    by_cases hyL : y < L
    · exact Or.inr ⟨hy, hyL⟩
    · left
      have h1 := hmin y hy (not_lt.1 hyL)
      omega
  · rintro (hyx | ⟨hy, hyL⟩)
    · rw [hyx]; exact ⟨hx, Nat.lt_succ_self _⟩
    · exact ⟨hy, by omega⟩

theorem roots_succ : roots z e Q (x + 1) =
    (if x ∣ z ^ e + 1 then roots z e Q L \ kids Q x else insert x (roots z e Q L \ kids Q x)) := by
  ext r
  have hnp : ∀ p ∈ Q, p < x + 1 → x ∣ p + 1 → False := by
    intro p hp hpx hd
    have h1 : x ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hd
    obtain ⟨a, ha⟩ := KC.odd hz hz2 h hx
    obtain ⟨b, hb⟩ := KC.odd hz hz2 h hp
    have hpx' : p = x := by omega
    rw [hpx'] at hd
    have h3 : x ∣ 1 := (Nat.dvd_add_right (dvd_refl x)).1 hd
    have h4 := (KC.prime hz hz2 h hx).two_le
    have h5 := Nat.le_of_dvd one_pos h3
    omega
  have key : r ∈ roots z e Q (x + 1) ↔ (r = x ∧ ¬ x ∣ z ^ e + 1) ∨ (r ∈ roots z e Q L ∧ r ∉ kids Q x) := by
    simp only [mem_roots, mem_kids]
    constructor
    · rintro ⟨⟨hr, hrx⟩, ho, hroot⟩
      by_cases hrL : r < L
      · right
        refine ⟨⟨⟨hr, hrL⟩, ho, fun p hp hpL => hroot p hp (by omega)⟩, ?_⟩
        rintro ⟨_, hd⟩
        exact hroot x hx (Nat.lt_succ_self x) hd
      · left
        have h1 := hmin r hr (not_lt.1 hrL)
        have : r = x := by omega
        subst this
        exact ⟨rfl, ho⟩
    · rintro (⟨rfl, ho⟩ | ⟨⟨⟨hr, hrL⟩, ho, hroot⟩, hnk⟩)
      · exact ⟨⟨hx, Nat.lt_succ_self _⟩, ho, fun p hp hpx hd => hnp p hp hpx hd⟩
      · refine ⟨⟨hr, by omega⟩, ho, fun p hp hpx hd => ?_⟩
        by_cases hpL : p < L
        · exact hroot p hp hpL hd
        · have h1 := hmin p hp (not_lt.1 hpL)
          have hpx' : p = x := by omega
          rw [hpx'] at hd
          exact hnk ⟨hr, hd⟩
  rw [key]
  split_ifs with ho
  · rw [Finset.mem_sdiff]
    constructor
    · rintro (⟨_, h2⟩ | h3)
      · exact absurd ho h2
      · exact h3
    · exact Or.inr
  · rw [Finset.mem_insert, Finset.mem_sdiff]
    constructor
    · rintro (⟨h1, _⟩ | h3)
      · exact Or.inl h1
      · exact Or.inr h3
    · rintro (h1 | h3)
      · exact Or.inl ⟨h1, ho⟩
      · exact Or.inr h3

end step

/-! ## tail bound -/

omit hz hz2 h in
theorem hhL_ge {L x : ℕ} (hL : 4 ≤ L) (hLx : L ≤ x) : hh (x : ℚ) ≤ hh (L : ℚ) := by
  have h1 : (4 : ℚ) ≤ L := by exact_mod_cast hL
  have h2 : (L : ℚ) ≤ x := by exact_mod_cast hLx
  exact hh_anti (by linarith) h2

omit hz hz2 h in
theorem one_le_hhL {L : ℕ} (hL : 4 ≤ L) : 1 ≤ hh (L : ℚ) := by
  have h1 : (4 : ℚ) ≤ L := by exact_mod_cast hL
  exact one_le_hh (by linarith)

theorem tail_key {L x c : ℕ} (hL : 4 ≤ L) (hx : x ∈ Q) (hLx : L ≤ x)
    (hmin : ∀ y ∈ Q, L ≤ y → x ≤ y) (hjc : (x + 1).factorization z ≤ c) :
    (1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1) * hh ((x + 1 : ℕ) : ℚ) ^ (c - (x + 1).factorization z)
      ≤ (∏ r ∈ kids Q x, g L r) * mm L * hh (L : ℚ) ^ c := by
  set j := (x + 1).factorization z
  have hm0 : 0 ≤ mm (x + 1) := le_trans zero_le_one (one_le_mm (by omega))
  have hmL : 0 ≤ mm L := le_trans zero_le_one (one_le_mm hL)
  have hH := one_le_hhL hL
  have hH1 : hh ((x + 1 : ℕ) : ℚ) ≤ hh (L : ℚ) := hhL_ge hL (by omega)
  have hH10 : 0 ≤ hh ((x + 1 : ℕ) : ℚ) := le_trans zero_le_one (one_le_hhL (by omega))
  have hpow : ∀ k, hh ((x + 1 : ℕ) : ℚ) ^ k ≤ hh (L : ℚ) ^ k := fun k => pow_le_pow_left₀ hH10 hH1 k
  have hpowc : hh (L : ℚ) ^ (c - j) ≤ hh (L : ℚ) ^ c := pow_le_pow_right₀ hH (by omega)
  have hP0 : ∀ k, 0 ≤ hh ((x + 1 : ℕ) : ℚ) ^ k := fun k => pow_nonneg hH10 k
  have hgx : (1 + 1 / (x : ℚ)) * g (x + 1) x = hh x := g_step_eq (by omega)
  rw [hgx]
  obtain ⟨b, hb⟩ := KC.succ_eq hz hz2 h hx
  by_cases he : kids Q x = ∅
  · rw [he, Finset.prod_empty, one_mul]
    rw [he, Finset.prod_empty, mul_one] at hb
    by_cases hj0 : j = 0
    · have hj0' : (x + 1).factorization z = 0 := hj0
      rw [hj0', pow_zero, mul_one] at hb
      have h1 := mm_step hL hLx hb
      rw [hj0, Nat.sub_zero]
      calc hh (x : ℚ) * mm (x + 1) * hh ((x + 1 : ℕ) : ℚ) ^ c ≤ mm L * hh ((x + 1 : ℕ) : ℚ) ^ c :=
            mul_le_mul_of_nonneg_right h1 (hP0 c)
        _ ≤ mm L * hh (L : ℚ) ^ c := mul_le_mul_of_nonneg_left (hpow c) hmL
    · have hc1 : 1 ≤ c := by omega
      have hx1 : hh (x : ℚ) ≤ hh (L : ℚ) := hhL_ge hL hLx
      have hx0 : 0 ≤ hh (x : ℚ) := le_trans zero_le_one (one_le_hhL (by omega))
      have hmm := mm_anti hL (show L ≤ x + 1 by omega)
      have e1 : hh (L : ℚ) ^ c = hh (L : ℚ) * hh (L : ℚ) ^ (c - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      have hp1 : hh (L : ℚ) ^ (c - j) ≤ hh (L : ℚ) ^ (c - 1) := pow_le_pow_right₀ hH (by omega)
      calc hh (x : ℚ) * mm (x + 1) * hh ((x + 1 : ℕ) : ℚ) ^ (c - j)
          ≤ hh (L : ℚ) * mm L * hh (L : ℚ) ^ (c - 1) := by
            apply mul_le_mul (mul_le_mul hx1 hmm hm0 (le_trans zero_le_one hH)) ((hpow _).trans hp1)
              (hP0 _) (mul_nonneg (le_trans zero_le_one hH) hmL)
        _ = mm L * hh (L : ℚ) ^ c := by rw [e1]; ring
  · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.2 he
    have hs' := mem_kids.1 hs
    have h2s : 2 * s - 1 ≤ x := by
      obtain ⟨t, ht⟩ := hs'.2
      obtain ⟨a, ha⟩ := KC.odd hz hz2 h hx
      obtain ⟨c', hc⟩ := KC.odd hz hz2 h hs'.1
      have ht2 : 2 ≤ t := by
        by_contra hcon
        have ht' : t = 0 ∨ t = 1 := by omega
        rcases ht' with rfl | rfl <;> omega
      have h3 : s * 2 ≤ s * t := Nat.mul_le_mul_left s ht2
      omega
    have h1 := g_step hL hLx h2s
    rw [g_step_eq (show 2 ≤ x by omega)] at h1
    have h2 : g L s ≤ ∏ r ∈ kids Q x, g L r := by
      rw [← Finset.mul_prod_erase _ _ hs]
      have h3 := one_le_prod ((kids Q x).erase s) (g L) (fun r _ => one_le_g hL r)
      have h4 : 0 ≤ g L s := le_trans zero_le_one (one_le_g hL s)
      nlinarith [mul_nonneg h4 (sub_nonneg.2 h3)]
    have h5 := mm_anti hL (by omega : L ≤ x + 1)
    have h6 : 0 ≤ g L s := le_trans zero_le_one (one_le_g hL s)
    have hx0 : 0 ≤ hh (x : ℚ) := le_trans zero_le_one (one_le_hhL (by omega))
    calc hh (x : ℚ) * mm (x + 1) * hh ((x + 1 : ℕ) : ℚ) ^ (c - j)
        ≤ g L s * mm L * hh (L : ℚ) ^ c := by
          apply mul_le_mul (mul_le_mul h1 h5 hm0 h6) ((hpow _).trans hpowc) (hP0 _)
            (mul_nonneg h6 hmL)
      _ ≤ (∏ r ∈ kids Q x, g L r) * mm L * hh (L : ℚ) ^ c := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hmL)
          exact pow_nonneg (le_trans zero_le_one hH) c

theorem tail_bound : ∀ (k L c : ℕ), 4 ≤ L → (Q.filter (L ≤ ·)).card ≤ k →
    ∑ p ∈ Q.filter (L ≤ ·), (p + 1).factorization z ≤ c →
    rho Q ≤ rho (below Q L) * (∏ r ∈ roots z e Q L, g L r) * mm L * hh (L : ℚ) ^ c := by
  intro k
  induction k with
  | zero =>
    intro L c hL hc _
    have he := Finset.card_eq_zero.1 (Nat.le_zero.1 hc)
    have hb : below Q L = Q := by
      ext y
      rw [mem_below]
      constructor
      · exact fun hy => hy.1
      · intro hy
        refine ⟨hy, ?_⟩
        by_contra hcon
        have : y ∈ Q.filter (L ≤ ·) := Finset.mem_filter.2 ⟨hy, not_lt.1 hcon⟩
        rw [he] at this
        simp at this
    rw [hb]
    have h1 := one_le_prod (roots z e Q L) (g L) (fun r _ => one_le_g hL r)
    have h2 := one_le_mm hL
    have h3 : 1 ≤ hh (L : ℚ) ^ c := one_le_pow₀ (one_le_hhL hL)
    have h0 := rho_nonneg Q
    have hA : 1 ≤ (∏ r ∈ roots z e Q L, g L r) * mm L * hh (L : ℚ) ^ c := by
      have := mul_le_mul h1 h2 zero_le_one (le_trans zero_le_one h1)
      have := mul_le_mul this h3 zero_le_one (by positivity)
      simpa using this
    nlinarith
  | succ k ih =>
    intro L c hL hcard hcap
    by_cases he : Q.filter (L ≤ ·) = ∅
    · exact ih L c hL (by rw [he]; simp) hcap
    · have hne : (Q.filter (L ≤ ·)).Nonempty := Finset.nonempty_iff_ne_empty.2 he
      have hxF := Finset.min'_mem _ hne
      set x := (Q.filter (L ≤ ·)).min' hne with hxdef
      have hx : x ∈ Q := (Finset.mem_filter.1 hxF).1
      have hLx : L ≤ x := (Finset.mem_filter.1 hxF).2
      have hmin : ∀ y ∈ Q, L ≤ y → x ≤ y := fun y hy hLy =>
        Finset.min'_le _ y (Finset.mem_filter.2 ⟨hy, hLy⟩)
      have hfeq : Q.filter (L ≤ ·) = insert x (Q.filter (x + 1 ≤ ·)) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hy, hLy⟩
          have := hmin y hy hLy
          by_cases hyx : y = x
          · exact Or.inl hyx
          · exact Or.inr ⟨hy, by omega⟩
        · rintro (rfl | ⟨hy, hxy⟩)
          · exact ⟨hx, hLx⟩
          · exact ⟨hy, by omega⟩
      have hxn : x ∉ Q.filter (x + 1 ≤ ·) := fun hm => by
        have := (Finset.mem_filter.1 hm).2
        omega
      rw [hfeq, Finset.sum_insert hxn] at hcap
      rw [hfeq, Finset.card_insert_of_notMem hxn] at hcard
      set j := (x + 1).factorization z
      have IH := ih (x + 1) (c - j) (by omega) (by omega) (by omega)
      have hxnb : x ∉ below Q L := fun hm => by
        have := (mem_below.1 hm).2
        omega
      have hxnr : x ∉ roots z e Q L \ kids Q x := fun hm => by
        have := (mem_roots.1 (Finset.mem_sdiff.1 hm).1).1.2
        omega
      have hksub : kids Q x ⊆ roots z e Q L := fun q hq => kids_sub_roots hz hz2 h hx hLx hmin hq
      have hrho : rho (insert x (below Q L)) = (1 + 1 / (x : ℚ)) * rho (below Q L) := by
        unfold rho
        rw [Finset.prod_insert hxnb]
      rw [below_succ hz hz2 h hx hLx hmin, hrho] at IH
      -- in both cases: `∏ roots(x+1) g ≤ g(x+1, x) * ∏ (roots L \ kids) g(x+1)`
      have hgx1 : 1 ≤ g (x + 1) x := one_le_g (by omega) x
      have hC0 : 0 ≤ ∏ r ∈ roots z e Q L \ kids Q x, g (x + 1) r :=
        Finset.prod_nonneg (fun r _ => le_trans zero_le_one (one_le_g (by omega) r))
      have hroots : ∏ r ∈ roots z e Q (x + 1), g (x + 1) r
          ≤ g (x + 1) x * ∏ r ∈ roots z e Q L \ kids Q x, g (x + 1) r := by
        rw [roots_succ hz hz2 h hx hLx hmin]
        split_ifs
        · nlinarith
        · rw [Finset.prod_insert hxnr]
      have hA := rho_nonneg (below Q L)
      have hm0 : 0 ≤ mm (x + 1) := le_trans zero_le_one (one_le_mm (by omega))
      have hp0 : 0 ≤ hh ((x + 1 : ℕ) : ℚ) ^ (c - j) := pow_nonneg (le_trans zero_le_one (one_le_hhL (by omega))) _
      have hx0 : (0 : ℚ) ≤ 1 + 1 / (x : ℚ) := by positivity
      have IH' : rho Q ≤ (1 + 1 / (x : ℚ)) * rho (below Q L) *
          (g (x + 1) x * ∏ r ∈ roots z e Q L \ kids Q x, g (x + 1) r) * mm (x + 1) *
          hh ((x + 1 : ℕ) : ℚ) ^ (c - j) := by
        refine IH.trans ?_
        apply mul_le_mul_of_nonneg_right _ hp0
        apply mul_le_mul_of_nonneg_right _ hm0
        exact mul_le_mul_of_nonneg_left hroots (mul_nonneg hx0 hA)
      have hsplit : (∏ r ∈ roots z e Q L \ kids Q x, g L r) * (∏ r ∈ kids Q x, g L r)
          = ∏ r ∈ roots z e Q L, g L r := Finset.prod_sdiff hksub
      have hCC : ∏ r ∈ roots z e Q L \ kids Q x, g (x + 1) r ≤ ∏ r ∈ roots z e Q L \ kids Q x, g L r :=
        Finset.prod_le_prod (fun r _ => le_trans zero_le_one (one_le_g (by omega) r))
          (fun r _ => g_anti hL (by omega) r)
      have key := tail_key hz hz2 h hL hx hLx hmin (show j ≤ c by omega)
      have hg0 : 0 ≤ g (x + 1) x := le_trans zero_le_one hgx1
      have hK0 : 0 ≤ (1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1) * hh ((x + 1 : ℕ) : ℚ) ^ (c - j) :=
        mul_nonneg (mul_nonneg (mul_nonneg hx0 hg0) hm0) hp0
      have hC0' : 0 ≤ ∏ r ∈ roots z e Q L \ kids Q x, g L r := le_trans hC0 hCC
      calc rho Q ≤ (1 + 1 / (x : ℚ)) * rho (below Q L) *
              (g (x + 1) x * ∏ r ∈ roots z e Q L \ kids Q x, g (x + 1) r) * mm (x + 1) *
              hh ((x + 1 : ℕ) : ℚ) ^ (c - j) := IH'
        _ = rho (below Q L) * (∏ r ∈ roots z e Q L \ kids Q x, g (x + 1) r) *
              ((1 + 1 / (x : ℚ)) * g (x + 1) x * mm (x + 1) * hh ((x + 1 : ℕ) : ℚ) ^ (c - j)) := by ring
        _ ≤ rho (below Q L) * (∏ r ∈ roots z e Q L \ kids Q x, g L r) *
              ((∏ r ∈ kids Q x, g L r) * mm L * hh (L : ℚ) ^ c) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hCC hA) key hK0 (mul_nonneg hA hC0')
        _ = rho (below Q L) * ((∏ r ∈ roots z e Q L \ kids Q x, g L r) * (∏ r ∈ kids Q x, g L r)) *
              mm L * hh (L : ℚ) ^ c := by ring
        _ = rho (below Q L) * (∏ r ∈ roots z e Q L, g L r) * mm L * hh (L : ℚ) ^ c := by rw [hsplit]

end conf

/-! ## Invariant and soundness -/

structure Inv (z e : ℕ) (Q : Finset ℕ) (L : ℕ) (rts : List ℕ) (c n d : ℕ) : Prop where
  nodup : rts.Nodup
  mem : ∀ r, r ∈ rts ↔ r ∈ roots z e Q L
  hn : n = (z ^ e + 1) * ∏ p ∈ below Q L, (p + 1)
  hd : d = z ^ e * ∏ p ∈ below Q L, p
  hc : ∑ p ∈ Q.filter (L ≤ ·), (p + 1).factorization z ≤ c

section sound
variable (hz : z.Prime) (hz2 : z ≠ 2) (h : KConf z e Q)
include hz hz2 h

theorem Inv.rho_eq {L c n d : ℕ} {rts : List ℕ} (i : Inv z e Q L rts c n d) :
    (1 + 1 / (z : ℚ) ^ e) * rho (below Q L) = (n : ℚ) / d ∧ 0 < d := by
  have hpos : ∀ p ∈ below Q L, 0 < p := fun p hp => (KC.prime hz hz2 h (mem_below.1 hp).1).pos
  have hzp : (0 : ℚ) < (z : ℚ) ^ e := by have := hz.pos; positivity
  refine ⟨?_, ?_⟩
  · rw [i.hn, i.hd]
    push_cast
    unfold rho
    have e1 : ∏ p ∈ below Q L, (1 + 1 / (p : ℚ)) = (∏ p ∈ below Q L, ((p : ℚ) + 1)) / ∏ p ∈ below Q L, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have h1 : (p : ℚ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
      field_simp
    rw [e1]
    have hD : (0 : ℚ) < ∏ p ∈ below Q L, (p : ℚ) := Finset.prod_pos (fun p hp => by exact_mod_cast hpos p hp)
    field_simp
  · rw [i.hd]
    exact Nat.mul_pos (pow_pos hz.pos e) (Finset.prod_pos hpos)

theorem Inv.advance {L L' c n d : ℕ} {rts : List ℕ} (i : Inv z e Q L rts c n d) (hLL : L ≤ L')
    (hno : ∀ y ∈ Q, L ≤ y → L' ≤ y) : Inv z e Q L' rts c n d := by
  have hb : below Q L' = below Q L := by
    ext y
    simp only [mem_below]
    constructor
    · rintro ⟨hy, hyL⟩
      refine ⟨hy, ?_⟩
      by_contra hcon
      have := hno y hy (not_lt.1 hcon)
      omega
    · rintro ⟨hy, hyL⟩
      exact ⟨hy, by omega⟩
  have hr : roots z e Q L' = roots z e Q L := by
    unfold roots
    rw [hb]
  have hcs : ∑ p ∈ Q.filter (L' ≤ ·), (p + 1).factorization z ≤ ∑ p ∈ Q.filter (L ≤ ·), (p + 1).factorization z :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => by
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, by omega⟩) (fun _ _ _ => Nat.zero_le _)
  exact ⟨i.nodup, by rw [hr]; exact i.mem, by rw [hb]; exact i.hn, by rw [hb]; exact i.hd, hcs.trans i.hc⟩

theorem Inv.take {L c n d : ℕ} {rts : List ℕ} (i : Inv z e Q L rts c n d) (hx : L ∈ Q)
    (S : List ℕ) (j b : ℕ) (hS0 : 2 ^ b * (z ^ j * lprod S) = L + 1) (hsub : ∀ s ∈ S, s ∈ rts) :
    Inv z e Q (L + 1) (rts.filter (fun r => !S.contains r) ++ (if (z ^ e + 1) % L == 0 then [] else [L]))
      (c - j) (n * (L + 1)) (d * L) := by
  have hS : 2 ^ b * (z ^ j * S.prod) = L + 1 := by rw [← lprod_eq]; exact hS0
  have hmin : ∀ y ∈ Q, L ≤ y → L ≤ y := fun _ _ hy => hy
  have hbs := below_succ hz hz2 h hx le_rfl hmin
  have hrs := roots_succ hz hz2 h hx le_rfl hmin
  have hnb : L ∉ below Q L := fun hm => by
    have := (mem_below.1 hm).2
    omega
  have hQ_of_rts : ∀ r, r ∈ rts → r ∈ Q := fun r hr => (mem_roots.1 ((i.mem r).1 hr)).1.1
  have hSQ : ∀ s ∈ S, s ∈ Q := fun s hs => hQ_of_rts s (hsub s hs)
  have hkS : ∀ r, r ∈ kids Q L ↔ r ∈ S := by
    intro r
    rw [mem_kids]
    constructor
    · rintro ⟨hrQ, hd⟩
      have hr := KC.prime hz hz2 h hrQ
      rw [← hS] at hd
      rcases (Nat.Prime.dvd_mul hr).1 hd with h3 | h3
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h3))
          (KC.ne_two hz hz2 h hrQ)
      · rcases (Nat.Prime.dvd_mul hr).1 h3 with h4 | h4
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hz).1 (hr.dvd_of_dvd_pow h4)) (KC.ne_z hz hz2 h hrQ)
        · obtain ⟨a, haS, hra⟩ := (Prime.dvd_prod_iff hr.prime).1 h4
          have ha := KC.prime hz hz2 h (hSQ a haS)
          have hra' : r = a := (Nat.prime_dvd_prime_iff_eq hr ha).1 hra
          exact hra' ▸ haS
    · intro hrS
      refine ⟨hSQ r hrS, ?_⟩
      rw [← hS]
      exact (List.dvd_prod hrS).trans ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
  -- `v_z(L+1) = j`
  have hzS : ¬ z ∣ S.prod := by
    intro hd
    obtain ⟨a, haS, hza⟩ := (Prime.dvd_prod_iff hz.prime).1 hd
    have ha := KC.prime hz hz2 h (hSQ a haS)
    exact KC.ne_z hz hz2 h (hSQ a haS) ((Nat.prime_dvd_prime_iff_eq hz ha).1 hza).symm
  have hS0' : S.prod ≠ 0 := fun h0 => hzS (h0 ▸ dvd_zero z)
  have hj : (L + 1).factorization z = j := by
    rw [← hS, Nat.factorization_mul (by positivity) (mul_ne_zero (pow_ne_zero _ hz.ne_zero) hS0'),
      Nat.factorization_mul (pow_ne_zero _ hz.ne_zero) hS0', Nat.prime_two.factorization_pow,
      hz.factorization_pow]
    simp [Finsupp.single_apply, Nat.factorization_eq_zero_of_not_dvd hzS, Ne.symm hz2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply List.Nodup.append (i.nodup.filter _)
    · split_ifs <;> simp
    · intro a ha hb'
      split_ifs at hb' with hh'
      · simp at hb'
      · rw [List.mem_singleton] at hb'
        subst hb'
        have h2 := (mem_roots.1 ((i.mem a).1 (List.mem_filter.1 ha).1)).1.2
        omega
  · intro r
    rw [hrs]
    have hiff : (z ^ e + 1) % L == 0 ↔ L ∣ z ^ e + 1 := by
      rw [beq_iff_eq]; exact Nat.dvd_iff_mod_eq_zero.symm
    by_cases ho : L ∣ z ^ e + 1
    · have hb' : ((z ^ e + 1) % L == 0) = true := hiff.2 ho
      rw [if_pos hb', if_pos ho, List.append_nil, Finset.mem_sdiff, List.mem_filter, hkS r, ← i.mem r]
      simp
    · have hb' : ((z ^ e + 1) % L == 0) = false := by
        cases hc' : ((z ^ e + 1) % L == 0)
        · rfl
        · exact absurd (hiff.1 hc') ho
      rw [hb', if_neg (by simp), if_neg ho, List.mem_append, List.mem_singleton, Finset.mem_insert,
        Finset.mem_sdiff, List.mem_filter, hkS r, ← i.mem r]
      simp <;> tauto
  · rw [hbs, Finset.prod_insert hnb, i.hn]
    ring
  · rw [hbs, Finset.prod_insert hnb, i.hd]
    ring
  · have hc := i.hc
    have hfeq : Q.filter (L ≤ ·) = insert L (Q.filter (L + 1 ≤ ·)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hy, hLy⟩
        by_cases hyx : y = L
        · exact Or.inl hyx
        · exact Or.inr ⟨hy, by omega⟩
      · rintro (rfl | ⟨hy, hxy⟩)
        · exact ⟨hx, le_rfl⟩
        · exact ⟨hy, by omega⟩
    have hxn : L ∉ Q.filter (L + 1 ≤ ·) := fun hm => by
      have := (Finset.mem_filter.1 hm).2
      omega
    rw [hfeq, Finset.sum_insert hxn, hj] at hc
    omega

omit hz hz2 h in
theorem final_le {n d A B P4 P H1 H2 N : ℚ} (hd : 0 < d) (hB : 0 < B) (hP : 0 < P4) (hH : 0 < H2) (hN : 0 < N)
    (h : n * (P * A * H1) * N ≤ (2 * N - 1) * d * (P4 * B * H2)) :
    n / d * (A / B) * (P / P4) * (H1 / H2) ≤ 2 - 1 / N := by
  have e2 : (2 : ℚ) - 1 / N = (2 * N - 1) / N := by
    rw [eq_div_iff hN.ne', sub_mul, one_div, inv_mul_cancel₀ hN.ne']
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, e2, div_le_div_iff₀ (by positivity) hN]
  have e3 : n * A * P * H1 * N = n * (P * A * H1) * N := by ring
  have e4 : (2 * N - 1) * (d * B * P4 * H2) = (2 * N - 1) * d * (P4 * B * H2) := by ring
  rw [e3, e4]
  exact h

end sound

theorem candLoop_sound (P : Params) {D L L' : ℕ} {ws : List ℕ} (hD : 0 < D) : ∀ (B : ℕ),
    candLoop P D L L' ws B = true → ∀ b, b ≤ B → L ≤ 2 ^ b * D - 1 →
    candTest P (2 ^ b * D - 1) L L' ws = true := by
  intro B
  induction B with
  | zero =>
    intro hl b hb _
    have hb0 : b = 0 := by omega
    rw [hb0]
    exact hl
  | succ B ih =>
    intro hl b hb hLb
    have hpos : 0 < 2 ^ b * D := Nat.mul_pos (by positivity) hD
    have hmono : 2 ^ b * D ≤ 2 ^ (B + 1) * D :=
      Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by norm_num) hb)
    simp only [candLoop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
    rcases hl with hl | ⟨ht, hl⟩
    · omega
    · by_cases hbB : b = B + 1
      · rw [hbB]
        exact ht
      · exact ih hl b (by omega) hLb

theorem check_sound (P : Params) (hz : P.z.Prime) (hz2 : P.z ≠ 2) (hN : 0 < P.N) :
    ∀ (cert : Cert) (rts : List ℕ) (c n d L : ℕ), check P cert rts c n d L = true →
    ∀ Q : Finset ℕ, KConf P.z P.e Q → Inv P.z P.e Q L rts c n d → GoodK P.z P.e P.N Q := by
  intro cert
  induction cert with
  | U =>
    intro rts c n d L hc Q h i
    simp only [check, decide_eq_true_eq] at hc
    obtain ⟨hre, hd⟩ := i.rho_eq hz hz2 h
    have hmono : rho (below Q L) ≤ rho Q := rho_mono (Finset.filter_subset _ _)
    have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
    have h1q : (2 : ℚ) * d < n := by exact_mod_cast hc
    have hgt : 2 < (n : ℚ) / d := by rw [lt_div_iff₀ hdq]; linarith
    have hz0 : (0 : ℚ) ≤ 1 + 1 / (P.z : ℚ) ^ P.e := by positivity
    right
    unfold rhoK
    calc (2 : ℚ) < (n : ℚ) / d := hgt
      _ = (1 + 1 / (P.z : ℚ) ^ P.e) * rho (below Q L) := hre.symm
      _ ≤ (1 + 1 / (P.z : ℚ) ^ P.e) * rho Q := mul_le_mul_of_nonneg_left hmono hz0
  | T =>
    intro rts c n d L hc Q h i
    simp only [check, tailOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hL, hle⟩ := hc
    obtain ⟨hre, hd⟩ := i.rho_eq hz hz2 h
    have tb := tail_bound hz hz2 h _ L c hL le_rfl i.hc
    have hroots : roots P.z P.e Q L = rts.toFinset := by
      ext r
      rw [List.mem_toFinset]
      exact (i.mem r).symm
    rw [hroots, List.prod_toFinset _ i.nodup, list_g hL] at tb
    have hP4 : 4 < 2 ^ (Nat.log2 L + 1) := by
      have := PP_gt L
      unfold PP at this
      omega
    have hN1 : 1 ≤ 2 * P.N := by omega
    have hL1 : 1 ≤ L := by omega
    have hleq := (Nat.cast_le (α := ℚ)).2 hle
    push_cast [Nat.cast_sub hN1, Nat.cast_sub hP4.le, Nat.cast_sub hL1] at hleq
    have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
    have hB : (0 : ℚ) < (TdOf rts L : ℚ) := by exact_mod_cast TdOf_pos hL rts
    have hP : (0 : ℚ) < (2 : ℚ) ^ (Nat.log2 L + 1) - 4 := by
      have h6 : (4 : ℚ) < ((2 ^ (Nat.log2 L + 1) : ℕ) : ℚ) := by exact_mod_cast hP4
      push_cast at h6
      linarith
    have hLq : (4 : ℚ) ≤ L := by exact_mod_cast hL
    have hH : (0 : ℚ) < ((L : ℚ) - 1) ^ c := pow_pos (by linarith) c
    have hNq : (0 : ℚ) < (P.N : ℚ) := by exact_mod_cast hN
    have fin := final_le hdq hB hP hH hNq hleq
    have hmm : mm L = (2 : ℚ) ^ (Nat.log2 L + 1) / ((2 : ℚ) ^ (Nat.log2 L + 1) - 4) := by
      unfold mm ThmA.mf PP
      rw [Nat.cast_pow, Nat.cast_ofNat]
    have hhh : hh (L : ℚ) ^ c = ((L : ℚ) + 1) ^ c / ((L : ℚ) - 1) ^ c := by
      unfold hh
      rw [div_pow]
    rw [hmm, hhh] at tb
    have hz0 : (0 : ℚ) ≤ 1 + 1 / (P.z : ℚ) ^ P.e := by positivity
    left
    unfold rhoK
    calc (1 + 1 / (P.z : ℚ) ^ P.e) * rho Q
        ≤ (1 + 1 / (P.z : ℚ) ^ P.e) * (rho (below Q L) * ((TnOf rts L : ℚ) / (TdOf rts L : ℚ)) *
            ((2 : ℚ) ^ (Nat.log2 L + 1) / ((2 : ℚ) ^ (Nat.log2 L + 1) - 4)) *
            (((L : ℚ) + 1) ^ c / ((L : ℚ) - 1) ^ c)) := mul_le_mul_of_nonneg_left tb hz0
      _ = (n : ℚ) / d * ((TnOf rts L : ℚ) / (TdOf rts L : ℚ)) *
            ((2 : ℚ) ^ (Nat.log2 L + 1) / ((2 : ℚ) ^ (Nat.log2 L + 1) - 4)) *
            (((L : ℚ) + 1) ^ c / ((L : ℚ) - 1) ^ c) := by rw [← hre]; ring
      _ ≤ 2 - 1 / (P.N : ℚ) := fin
  | O o =>
    intro rts c n d L hc Q h i
    exfalso
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨⟨⟨⟨ho1, hoL⟩, hodd⟩, hdiv⟩, hoz⟩, hg⟩ := hc
    have hq := Nat.minFac_prime (show o ≠ 1 by omega)
    have hqo : o.minFac ∣ o := Nat.minFac_dvd o
    have hq2 : o.minFac ≠ 2 := by
      intro h2
      rw [h2] at hqo
      omega
    have hqz : o.minFac ≠ P.z := by
      intro h2
      rw [h2] at hqo
      exact hoz (Nat.mod_eq_zero_of_dvd hqo)
    have hmem := KC.mem_obl hz hz2 h hq hq2 hqz (hqo.trans (Nat.dvd_of_mod_eq_zero hdiv))
    have hqL : o.minFac < L := lt_of_le_of_lt (Nat.minFac_le (by omega)) hoL
    have hqd : o.minFac ∣ d := by
      rw [i.hd]
      exact (Finset.dvd_prod_of_mem (fun p => p) (mem_below.2 ⟨hmem, hqL⟩)).trans (dvd_mul_left _ _)
    have := Nat.dvd_gcd hqo hqd
    rw [hg] at this
    exact hq.one_lt.ne' (Nat.dvd_one.1 this)
  | A L' ws t ih =>
    intro rts c n d L hc Q h i
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hLL, hcand⟩, hrec⟩ := hc
    apply ih rts c n d L' hrec Q h
    apply i.advance hz hz2 h hLL
    intro y hy hLy
    by_contra hcon
    have hyL' : y < L' := not_le.1 hcon
    have hne : (Q.filter (L ≤ ·)).Nonempty := ⟨y, Finset.mem_filter.2 ⟨hy, hLy⟩⟩
    have hxF := Finset.min'_mem _ hne
    set x := (Q.filter (L ≤ ·)).min' hne with hxdef
    have hx : x ∈ Q := (Finset.mem_filter.1 hxF).1
    have hLx : L ≤ x := (Finset.mem_filter.1 hxF).2
    have hmin : ∀ w ∈ Q, L ≤ w → x ≤ w := fun w hw hLw =>
      Finset.min'_le _ w (Finset.mem_filter.2 ⟨hw, hLw⟩)
    have hxL' : x < L' := lt_of_le_of_lt (hmin y hy hLy) hyL'
    obtain ⟨b, hb⟩ := KC.succ_eq hz hz2 h hx
    set j := (x + 1).factorization P.z
    have hjc : j ≤ c := by
      have h1 : j ≤ ∑ p ∈ Q.filter (L ≤ ·), (p + 1).factorization P.z :=
        Finset.single_le_sum (f := fun p => (p + 1).factorization P.z) (fun _ _ => Nat.zero_le _) hxF
      exact h1.trans i.hc
    have hk : ∀ q ∈ kids Q x, q ∈ rts := fun q hq =>
      (i.mem q).2 (kids_sub_roots hz hz2 h hx hLx hmin hq)
    have hslf : (rts.filter (fun r => decide (r ∈ kids Q x))).toFinset = kids Q x := by
      ext q
      rw [List.mem_toFinset, List.mem_filter]
      simp only [decide_eq_true_eq]
      exact ⟨fun hq => hq.2, fun hq => ⟨hk q hq, hq⟩⟩
    have hprod : lprod (rts.filter (fun r => decide (r ∈ kids Q x))) = ∏ q ∈ kids Q x, q := by
      rw [lprod_eq]
      have e : ∏ q ∈ kids Q x, q
          = ∏ q ∈ (rts.filter (fun r => decide (r ∈ kids Q x))).toFinset, q := by rw [hslf]
      rw [e, List.prod_toFinset _ (i.nodup.filter _)]
      simp
    have hsl : rts.filter (fun r => decide (r ∈ kids Q x)) ∈ subl rts := mem_subl_filter _ _
    set D := P.z ^ j * ∏ q ∈ kids Q x, q
    have hppos : 0 < D := by
      rcases Nat.eq_zero_or_pos D with h0 | h0
      · rw [h0] at hb
        omega
      · exact h0
    have hb2 : 2 ^ b * D ≤ L' := by omega
    have hbr : b ≤ Nat.log2 (L' / D) + 1 := by
      have h1 : 2 ^ b ≤ L' / D := (Nat.le_div_iff_mul_le hppos).2 hb2
      have h3 := (Nat.le_log2 (by
        have : 0 < 2 ^ b := by positivity
        omega)).2 h1
      omega
    unfold candOk at hcand
    have h1 := List.all_eq_true.1 (List.all_eq_true.1 hcand _ hsl) j (List.mem_range.2 (by omega))
    rw [hprod] at h1
    have hxe : 2 ^ b * D - 1 = x := by
      rw [← hb]
      rfl
    have h2 := candLoop_sound P hppos _ h1 b hbr (by rw [hxe]; exact hLx)
    rw [hxe] at h2
    unfold candTest at h2
    simp only [Bool.or_eq_true, beq_iff_eq] at h2
    rcases h2 with (h4 | h4) | h4
    · exfalso
      simp at h4
      omega
    · exact absurd h4 (KC.ne_z hz hz2 h hx)
    · obtain ⟨f, _, hf⟩ := List.any_eq_true.1 h4
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
      obtain ⟨⟨hf1, hf2⟩, hf3⟩ := hf
      have hfd : f ∣ x := Nat.dvd_of_mod_eq_zero hf3
      rcases (Nat.dvd_prime (KC.prime hz hz2 h hx)).1 hfd with h5 | h5 <;> omega
  | K S j b t1 t2 ih1 ih2 =>
    intro rts c n d L hc Q h i
    simp only [check, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨hS0, hsub⟩, hjc⟩, h1⟩, h2⟩ := hc
    have hS := beq_iff_eq.1 hS0
    have hsub' : ∀ s ∈ S, s ∈ rts := fun s hs => by simpa using List.all_eq_true.1 hsub s hs
    by_cases hx : L ∈ Q
    · exact ih1 _ _ _ _ _ h1 Q h (i.take hz hz2 h hx S j b hS hsub')
    · apply ih2 _ _ _ _ _ h2 Q h
      apply i.advance hz hz2 h (Nat.le_succ L)
      intro y hy hLy
      have hne : y ≠ L := fun he => hx (he ▸ hy)
      omega

theorem inv0 {z e : ℕ} {Q : Finset ℕ} (hz : z.Prime) (hz2 : z ≠ 2) (h : KConf z e Q) :
    Inv z e Q 3 [] e (z ^ e + 1) (z ^ e) := by
  have hb : below Q 3 = ∅ := by
    ext y
    constructor
    · intro hm
      have h0 := mem_below.1 hm
      have h1 := (KC.prime hz hz2 h h0.1).two_le
      have h2 := KC.ne_two hz hz2 h h0.1
      omega
    · intro hm
      simp at hm
  have hr : roots z e Q 3 = ∅ := by
    unfold roots
    rw [hb]
    simp
  have hf : Q.filter (3 ≤ ·) = Q := by
    apply Finset.filter_true_of_mem
    intro p hp
    have h1 := (KC.prime hz hz2 h hp).two_le
    have h2 := KC.ne_two hz hz2 h hp
    omega
  exact ⟨List.nodup_nil, by intro r; rw [hr]; simp, by rw [hb]; simp, by rw [hb]; simp,
    by rw [hf]; exact KC.cap hz hz2 h⟩

/-- an accepted certificate proves the gap for every configuration `(z^e, Q)` -/
theorem run_sound (P : Params) (hz : P.z.Prime) (hz2 : P.z ≠ 2) (hN : 0 < P.N) (cert : Cert)
    (hok : run P cert = true) : ∀ Q : Finset ℕ, KConf P.z P.e Q → GoodK P.z P.e P.N Q := fun Q h =>
  check_sound P hz hz2 hN cert [] P.e (P.z ^ P.e + 1) (P.z ^ P.e) 3 hok Q h (inv0 hz hz2 h)

end Row6


set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Row6

def Pc139e2 : Params := ⟨139, 2, 2 ^ 40⟩

def cert_c139e2 : Cert := (.A 3 [] (.K [] 0 2 (.A 5 [] (.K [3] 0 1 (.A 7 [] (.K [] 0 3 (.A 13 [3] (.K [7] 0 1 (.A 19 [3] (.K [5] 0 2 .U (.A 28 [5] (.A 31 [] (.K [] 0 5 .U (.A 56 [3] (.A 79 [2,3] (.K [5] 0 4 (.A 103 [] (.K [13] 0 3 .U (.A 127 [] (.K [] 0 7 .U (.A 157 [2] (.K [79] 0 1 .U (.A 160 [] (.A 277 [3] (.K [] 1 1 .U (.A 320 [3] (.A 631 [3,5,7] (.K [79] 0 3 (.A 1264 [3,11,13] (.A 1663 [] (.K [13] 0 7 (.A 3328 [3,5,23] (.A 4447 [3] (.K [] 1 5 (.A 8191 [3,7] (.K [] 0 13 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,53] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,53] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5,53] (.O 9661)) (.A 8896 [3] (.A 17791 [3,53] (.K [] 1 7 (.O 9661) (.A 17792 [] (.O 9661))))))))) (.A 6656 [3,7] (.A 8191 [] (.K [] 0 13 (.A 16381 [3,53] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 13312 [3,53] (.O 9661)))))))) (.A 2528 [2,3,23] (.A 3613 [3] (.K [13] 1 1 (.A 4447 [3] (.K [] 1 5 (.A 8191 [5,7] (.K [] 0 13 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5] (.O 9661)) (.A 8896 [] (.A 17792 [3] (.O 9661))))))) (.A 7228 [5,7] (.A 8191 [] (.K [] 0 13 (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 14456 [3] (.O 9661))))))) (.A 4447 [3] (.K [] 1 5 (.A 8191 [3,5,7] (.K [] 0 13 (.A 8893 [2] (.K [4447] 0 1 (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [2] (.K [4447] 0 1 (.A 17788 [3,5] (.O 9661)) (.A 8896 [3] (.A 17791 [3,5] (.K [] 1 7 (.O 9661) (.A 17792 [] (.O 9661))))))))) (.A 5056 [7] (.A 8191 [3,5] (.K [] 0 13 (.A 16381 [2,3,5] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 10112 [2,3] (.O 9661))))))))))))) (.A 640 [] (.A 1280 [2,3,11] (.A 1663 [] (.K [13] 0 7 (.A 3328 [3,5,7,23] (.A 4447 [3] (.K [] 1 5 (.A 8191 [3] (.K [] 0 13 .T (.A 8893 [] (.K [4447] 0 1 .T (.A 8896 [3] .T))))) (.A 6656 [3] .T)))) (.A 2053 [2,23] (.K [13,79] 0 1 (.A 4108 [3,5] .T) (.A 2560 [3,7] (.A 3613 [3] (.K [13] 1 1 .T (.A 4447 [3] (.K [] 1 5 .T (.A 5120 [3] .T)))))))))))))))))))))))) (.A 103 [] (.K [13] 0 3 (.A 127 [] (.K [] 0 7 .U (.A 208 [2,3,5] (.A 277 [3] (.K [] 1 1 (.A 556 [2,3,7,11] (.A 823 [2,3] (.K [103] 0 3 (.A 1279 [3,11] (.K [5] 0 8 (.A 2557 [3,5,23] (.K [1279] 0 1 .U (.A 2560 [] (.A 4447 [3] (.K [] 1 5 .U (.A 5120 [3] (.A 8191 [29] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 .U (.A 16381 [3,13] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8863 [] (.K [277] 0 5 (.A 17728 [3,5,13] (.O 9661)) (.A 10240 [3,13] (.O 9661)))))))))))) (.A 1648 [2,3,5] (.A 3296 [3,5,7,23] (.A 4447 [2,3] (.K [] 1 5 (.A 5119 [] (.K [5] 0 10 (.A 8191 [29] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,29] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,29] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,29] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,29] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))) (.A 8863 [] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5,29] (.O 9661)) (.A 17728 [3,5,29] (.O 9661)))) (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5,29] (.O 9661)) (.A 10240 [29] (.O 9661)))))))) (.A 8191 [29] (.K [] 0 13 (.A 8863 [3] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5,109] (.O 9661)))) (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5,109] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5,109] (.O 9661)))) (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))) (.A 8863 [3] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5,109] (.O 9661)) (.A 17728 [3,5,109] (.O 9661)))) (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5,109] (.O 9661)) (.A 8896 [] (.A 17792 [3,109] (.O 9661))))))))))) (.A 5119 [] (.K [5] 0 10 (.A 8191 [29] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 (.A 16381 [3,29] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))) (.A 16381 [3,29] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8863 [] (.K [277] 0 5 (.A 17728 [3,5,29] (.O 9661)) (.A 10240 [3,29] (.O 9661)))))) (.A 6592 [3,29] (.A 8191 [] (.K [] 0 13 (.A 8863 [3] (.K [277] 0 5 (.A 11119 [3] (.K [5] 1 4 (.O 9661) (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5,109] (.O 9661)))))) (.A 11119 [3] (.K [5] 1 4 (.O 9661) (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))) (.A 8863 [3] (.K [277] 0 5 (.A 11119 [3] (.K [5] 1 4 (.O 9661) (.A 17728 [3,5,109] (.O 9661)))) (.A 11119 [3] (.K [5] 1 4 (.O 9661) (.A 13184 [3] (.O 9661))))))))))))))))) (.A 1112 [3,11] (.A 1279 [] (.K [5] 0 8 (.A 2557 [3,5,23] (.K [1279] 0 1 (.A 4447 [3,5] (.K [] 1 5 (.A 5113 [] (.K [2557] 0 1 (.A 8191 [3] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 13183 [5] (.K [103] 0 7 (.O 9661) (.A 16381 [] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))))) (.A 13183 [5] (.K [103] 0 7 (.O 9661) (.A 16381 [] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))))))) (.A 8893 [] (.K [4447] 0 1 (.A 13183 [5] (.K [103] 0 7 (.O 9661) (.A 16381 [] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))))) (.A 13183 [5] (.K [103] 0 7 (.O 9661) (.A 16381 [] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))))) (.A 8863 [] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 13183 [5] (.K [103] 0 7 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 13183 [5] (.K [103] 0 7 (.O 9661) (.A 17728 [3,5] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 13183 [5] (.K [103] 0 7 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 10228 [5] (.O 9661)))))))) (.A 8191 [3] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 13183 [3] (.K [103] 0 7 (.O 9661) (.A 16381 [] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))))) (.A 13183 [3] (.K [103] 0 7 (.O 9661) (.A 16381 [] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))))))) (.A 8893 [] (.K [4447] 0 1 (.A 13183 [3] (.K [103] 0 7 (.O 9661) (.A 16381 [] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))))) (.A 13183 [3] (.K [103] 0 7 (.O 9661) (.A 16381 [] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))))) (.A 8863 [] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 13183 [3] (.K [103] 0 7 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 13183 [3] (.K [103] 0 7 (.O 9661) (.A 17728 [3,5] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 13183 [3] (.K [103] 0 7 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 8896 [] (.A 13183 [3] (.K [103] 0 7 (.O 9661) (.A 17792 [3] (.O 9661))))))))))))) (.A 5113 [] (.K [2557] 0 1 (.A 8191 [3] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 (.A 13183 [3,5] (.K [103] 0 7 (.O 9661) (.A 16381 [2] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))))) (.A 13183 [3,5] (.K [103] 0 7 (.O 9661) (.A 16381 [2] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))) (.A 8863 [] (.K [277] 0 5 (.A 13183 [3,5] (.K [103] 0 7 (.O 9661) (.A 17728 [2,3,5] (.O 9661)))) (.A 10228 [3,5] (.O 9661)))))) (.A 5116 [] (.A 8191 [3] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 (.A 13183 [3] (.K [103] 0 7 (.O 9661) (.A 16381 [2] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))))) (.A 13183 [3] (.K [103] 0 7 (.O 9661) (.A 16381 [2] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))) (.A 8863 [] (.K [277] 0 5 (.A 13183 [3] (.K [103] 0 7 (.O 9661) (.A 17728 [2,3,5] (.O 9661)))) (.A 10232 [3] (.O 9661))))))))))) (.A 2560 [] (.A 4447 [3,5] (.K [] 1 5 (.A 8191 [3] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 13183 [13] (.K [103] 0 7 (.O 9661) (.A 16381 [] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))))) (.A 13183 [13] (.K [103] 0 7 (.O 9661) (.A 16381 [] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))))))) (.A 8893 [] (.K [4447] 0 1 (.A 13183 [13] (.K [103] 0 7 (.O 9661) (.A 16381 [] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))))) (.A 13183 [13] (.K [103] 0 7 (.O 9661) (.A 16381 [] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))))) (.A 8863 [] (.K [277] 0 5 .T (.A 8893 [] (.K [4447] 0 1 .T (.A 8896 [] .T))))))) (.A 5120 [3] (.A 8191 [3] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 .T (.A 13183 [3,13] (.K [103] 0 7 (.O 9661) (.A 16381 [2] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))) (.A 8863 [] (.K [277] 0 5 .T (.A 10240 [3,13] (.O 9661)))))))))))) (.A 2224 [2,3,5,23,29] (.A 4447 [3,5,7] (.K [] 1 5 (.A 5119 [] (.K [5] 0 10 .T (.A 8191 [3,29] (.K [] 0 13 .T (.A 8863 [7] (.K [277] 0 5 .T (.A 8893 [] (.K [4447] 0 1 .T (.A 8896 [] .T))))))))) (.A 4448 [] (.A 5119 [] (.K [5] 0 10 .T (.A 8191 [3,29] (.K [] 0 13 .T (.A 8863 [7] (.K [277] 0 5 .T (.A 8896 [3] .T))))))))))))))))) (.A 416 [3,11] (.A 823 [2,3,7] (.K [103] 0 3 (.A 1279 [3,11] (.K [5] 0 8 (.A 2557 [3,5,23] (.K [1279] 0 1 (.A 4447 [3] (.K [] 1 5 .T (.A 5113 [] (.K [2557] 0 1 .T (.A 5116 [] .T))))) (.A 2560 [] (.A 4447 [3] (.K [] 1 5 .T (.A 5120 [3] .T)))))) (.A 1648 [3,5] (.A 3296 [3,7,23] .T)))) (.A 832 [] (.A 1279 [3,11] (.K [5] 0 8 (.A 2557 [3,23] (.K [1279] 0 1 .T (.A 2560 [] .T))) (.A 1664 [3] (.A 3328 [3,5,7,23,29] .T))))))))))))) (.A 112 [] (.A 127 [] (.K [] 0 7 (.A 256 [2,3,11] (.A 277 [7] (.K [] 1 1 (.A 556 [3,5,7,11] (.A 1039 [2,3,5] (.K [5,13] 0 4 (.A 2080 [3,11,23,31] (.A 4160 [3,5,17] .T)) (.A 1112 [3,11] (.A 1279 [3] (.K [5] 0 8 (.A 1663 [2] (.K [13] 0 7 (.A 2557 [3,5,23] (.K [1279] 0 1 (.A 4447 [3,5,17] (.K [] 1 5 (.A 5113 [] (.K [2557] 0 1 (.A 8191 [3] (.K [] 0 13 .T (.A 8863 [] (.K [277] 0 5 .T (.A 8893 [] (.K [4447] 0 1 .T (.A 10228 [5] (.O 9661)))))))) (.A 8191 [3] (.K [] 0 13 .T (.A 8863 [] (.K [277] 0 5 .T (.A 8893 [] (.K [4447] 0 1 .T (.A 8896 [] .T))))))))) (.A 5113 [] (.K [2557] 0 1 (.A 8191 [3] (.K [] 0 13 .T (.A 8863 [] (.K [277] 0 5 .T (.A 10228 [3,5] (.O 9661)))))) (.A 5116 [] (.A 8191 [3] (.K [] 0 13 .T (.A 8863 [] (.K [277] 0 5 .T (.A 10232 [3] (.O 9661))))))))))) (.A 3328 [5] (.A 4447 [3,17] (.K [] 1 5 (.A 8191 [3] (.K [] 0 13 .T (.A 8863 [] (.K [277] 0 5 .T (.A 8893 [] (.K [4447] 0 1 .T (.A 8896 [] .T))))))) (.A 6656 [3] .T)))))) (.A 2557 [2,3,5,23] (.K [1279] 0 1 (.A 3301 [] (.K [13,127] 0 1 (.A 4447 [3] (.K [] 1 5 .T (.A 5113 [] (.K [2557] 0 1 .T (.A 6604 [7] .T))))) (.A 3613 [2,3] (.K [13] 1 1 (.A 5113 [3,17] (.K [2557] 0 1 .T (.A 7228 [5] .T))) (.A 4447 [3,17] (.K [] 1 5 .T (.A 5113 [] (.K [2557] 0 1 .T (.A 5116 [] .T))))))))) (.A 2560 [] (.A 3301 [] (.K [13,127] 0 1 (.A 4447 [3] (.K [] 1 5 .T (.A 6604 [3,7] .T))) (.A 3613 [2,3] (.K [13] 1 1 .T (.A 4447 [3,17] (.K [] 1 5 .T (.A 5120 [3] .T)))))))))))) (.A 1663 [2,3] (.K [13] 0 7 (.A 2539 [3,5,23] (.K [5,127] 0 2 (.A 4447 [3,5] (.K [] 1 5 .T (.A 5077 [] (.K [2539] 0 1 .T (.A 5080 [] .T))))) (.A 3328 [3,5,7] (.A 4447 [3,17] (.K [] 1 5 .T (.A 5119 [3] (.K [5] 0 10 .T (.A 6656 [3,29] .T)))))))) (.A 2224 [2,3,5,23] (.A 2539 [] (.K [5,127] 0 2 (.A 3613 [2,3] (.K [13] 1 1 .T (.A 4447 [3] (.K [] 1 5 .T (.A 5077 [] (.K [2539] 0 1 .T (.A 5080 [] .T))))))) (.A 3301 [3,7] (.K [13,127] 0 1 .T (.A 3613 [2,3] (.K [13] 1 1 .T (.A 4159 [3,17] (.K [5,13] 0 6 .T (.A 4447 [3] (.K [] 1 5 .T (.A 4448 [] .T)))))))))))))))))))) (.A 512 [3,5,7,11] (.A 1024 [2,3,5] (.A 1039 [] (.K [5,13] 0 4 (.A 2080 [3,11,23,31] .T) (.A 1279 [3,11] (.K [5] 0 8 (.A 1663 [2] (.K [13] 0 7 (.A 2557 [3,23] (.K [1279] 0 1 .T (.A 3328 [5] .T))) (.A 2557 [2,3,23] (.K [1279] 0 1 .T (.A 2560 [] .T))))) (.A 1663 [2,3] (.K [13] 0 7 (.A 2539 [3,23] (.K [5,127] 0 2 .T (.A 3328 [3,5,7] .T))) (.A 2048 [2,3,23] .T)))))))))))) (.A 224 [2,3] (.A 277 [3,7] (.K [] 1 1 (.A 556 [3,5,7,11] (.A 1039 [2,3] (.K [5,13] 0 4 .T (.A 1112 [3,11] .T)))) (.A 448 [5,11] (.A 896 [2,3,7] .T)))))))))))))))))) (.A 16 [3] (.A 19 [] (.K [5] 0 2 (.A 31 [3] (.K [] 0 5 (.A 37 [] (.K [19] 0 1 .U (.A 61 [5] (.K [31] 0 1 .U (.A 64 [3] (.A 127 [3] (.K [] 0 7 .U (.A 128 [] (.A 151 [2] (.K [19] 0 3 .U (.A 223 [2] (.K [7] 0 5 (.A 277 [3,13] (.K [] 1 1 .U (.A 448 [3,5] (.A 607 [2,3,7] (.K [19] 0 5 (.A 991 [3] (.K [31] 0 5 .U (.A 1213 [3,11] (.K [607] 0 1 .U (.A 1216 [] (.A 1783 [] (.K [223] 0 3 .U (.A 2432 [3,23] (.A 3967 [3] (.K [31] 0 7 (.A 4447 [3] (.K [] 1 5 .U (.A 7933 [5] (.K [3967] 0 1 (.A 8191 [] (.K [] 0 13 .U (.A 15868 [3,5] (.O 9661)))) (.A 7936 [] (.A 8191 [] (.K [] 0 13 (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 15872 [3] (.O 9661))))))))) (.A 4447 [2,3] (.K [] 1 5 (.A 8191 [2,3,5] (.K [] 0 13 (.A 8893 [7] (.K [4447] 0 1 .U (.A 16381 [3,5,59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [7] (.K [4447] 0 1 (.A 17788 [3,5,59] (.O 9661)) (.A 8896 [3] (.A 17791 [3,5,59] (.K [] 1 7 (.O 9661) (.A 17792 [] (.O 9661))))))))) (.A 4864 [5] (.A 8191 [2,3,5] (.K [] 0 13 (.A 16381 [3,5,7,59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 9728 [3,7] (.O 9661))))))))))))))))) (.A 896 [3] (.A 991 [] (.K [31] 0 5 (.A 1783 [3,11] (.K [223] 0 3 (.A 3568 [2,3,5,7,11,23] (.A 4447 [3] (.K [] 1 5 (.A 5281 [3] (.K [19] 1 1 (.A 7927 [3] (.K [991] 0 3 .U (.A 8191 [] (.K [] 0 13 .U (.A 8893 [] (.K [4447] 0 1 .U (.A 10564 [59] (.O 9661)))))))) (.A 7927 [3] (.K [991] 0 3 (.A 8191 [] (.K [] 0 13 (.A 8893 [] (.K [4447] 0 1 .U (.A 16381 [3,17,71,83] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5,17,71,83] (.O 9661)) (.A 15856 [3,17,71,83] (.O 9661)))))) (.A 8191 [] (.K [] 0 13 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,17,71] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,17,71] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5,17,71] (.O 9661)) (.A 8896 [3] (.A 17791 [3,17,71] (.K [] 1 7 (.O 9661) (.A 17792 [] (.O 9661))))))))))))) (.A 5281 [3] (.K [19] 1 1 (.A 7927 [3] (.K [991] 0 3 (.A 8191 [] (.K [] 0 13 (.A 16381 [3,17,59,83] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 15856 [3,17,59,83] (.O 9661)))) (.A 8191 [] (.K [] 0 13 (.A 16381 [3,17,59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 10564 [3,59] (.O 9661)))))) (.A 7136 [3] (.A 7927 [] (.K [991] 0 3 (.A 8191 [] (.K [] 0 13 (.A 16381 [3,17,71,83] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 15856 [3,17,71,83] (.O 9661)))) (.A 8191 [] (.K [] 0 13 (.A 16381 [3,17,71] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 14272 [3,17,71] (.O 9661)))))))))))) (.A 1984 [7] (.A 3968 [2,3,11,23] (.A 4447 [2,3] (.K [] 1 5 (.A 5281 [3] (.K [19] 1 1 (.A 7927 [5] (.K [991] 0 3 (.A 8191 [] (.K [] 0 13 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,59,83] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,59,83] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5,59,83] (.O 9661)) (.A 15856 [3,59,83] (.O 9661)))))) (.A 8191 [] (.K [] 0 13 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,59] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5,59] (.O 9661)) (.A 10564 [59] (.O 9661)))))))) (.A 7927 [5] (.K [991] 0 3 (.A 8191 [] (.K [] 0 13 (.A 8893 [37] (.K [4447] 0 1 (.A 16381 [3,71,83] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,71,83] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [37] (.K [4447] 0 1 (.A 17788 [3,5,71,83] (.O 9661)) (.A 15856 [3,71,83] (.O 9661)))))) (.A 8191 [] (.K [] 0 13 (.A 8893 [37] (.K [4447] 0 1 (.A 16381 [3,71] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,71] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [37] (.K [4447] 0 1 (.A 17788 [3,5,71] (.O 9661)) (.A 8896 [3] (.A 17791 [3,71] (.K [] 1 7 (.O 9661) (.A 17792 [] (.O 9661))))))))))))) (.A 5281 [3] (.K [19] 1 1 (.A 7927 [5] (.K [991] 0 3 (.A 8191 [] (.K [] 0 13 (.A 16381 [3,59,83] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 15856 [3,59,83] (.O 9661)))) (.A 8191 [] (.K [] 0 13 (.A 16381 [3,59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 10564 [3,59] (.O 9661)))))) (.A 7927 [5] (.K [991] 0 3 (.A 8191 [] (.K [] 0 13 (.A 16381 [3,37,71,83] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 15856 [3,37,71,83] (.O 9661)))) (.A 7936 [] (.A 8191 [] (.K [] 0 13 (.A 16381 [3,37,71] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 15872 [3,37,71] (.O 9661))))))))))))))) (.A 1783 [3,11] (.K [223] 0 3 (.A 3568 [2,3,5,11,23] (.A 3967 [] (.K [31] 0 7 (.A 4447 [3] (.K [] 1 5 (.A 5281 [3] (.K [19] 1 1 (.A 7933 [3] (.K [3967] 0 1 (.A 8191 [] (.K [] 0 13 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [5,17,59] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [5,17,59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5,17,59] (.O 9661)) (.A 15868 [5,17,59] (.O 9661)))))) (.A 8191 [] (.K [] 0 13 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,17,59] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,17,59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5,17,59] (.O 9661)) (.A 10564 [59] (.O 9661)))))))) (.A 7933 [3] (.K [3967] 0 1 (.A 8191 [] (.K [] 0 13 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,5,17,71] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,5,17,71] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5,17,71] (.O 9661)) (.A 15868 [3,5,17,71] (.O 9661)))))) (.A 8191 [] (.K [] 0 13 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,17,71] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,17,71] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5,17,71] (.O 9661)) (.A 8896 [3] (.A 17791 [3,17,71] (.K [] 1 7 (.O 9661) (.A 17792 [] (.O 9661))))))))))))) (.A 5281 [3] (.K [19] 1 1 (.A 7933 [3] (.K [3967] 0 1 (.A 8191 [] (.K [] 0 13 (.A 16381 [3,5,17,59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 15868 [3,5,17,59] (.O 9661)))) (.A 8191 [] (.K [] 0 13 (.A 16381 [3,17,59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 10564 [3,59] (.O 9661)))))) (.A 7933 [3] (.K [3967] 0 1 (.A 8191 [] (.K [] 0 13 (.A 16381 [3,5,17,71] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 15868 [3,5,17,71] (.O 9661)))) (.A 7936 [] (.A 8191 [] (.K [] 0 13 (.A 16381 [3,17,71] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 15872 [3,17,71] (.O 9661))))))))))) (.A 4447 [2,3] (.K [] 1 5 (.A 5281 [3,7] (.K [19] 1 1 (.A 8191 [3] (.K [] 0 13 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [17,59] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [17,59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5,17,59] (.O 9661)) (.A 10564 [59] (.O 9661)))))) (.A 8191 [3] (.K [] 0 13 (.A 8893 [7] (.K [4447] 0 1 (.A 16381 [3,17,59,71] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,17,59,71] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [7] (.K [4447] 0 1 (.A 17788 [3,5,17,59,71] (.O 9661)) (.A 8896 [3] (.A 17791 [3,17,59,71] (.K [] 1 7 (.O 9661) (.A 17792 [] (.O 9661))))))))))) (.A 5281 [3,7] (.K [19] 1 1 (.A 8191 [3] (.K [] 0 13 (.A 16381 [3,7,17,59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 10564 [3,7,59] (.O 9661)))) (.A 7136 [3] (.A 8191 [3] (.K [] 0 13 (.A 16381 [3,7,17,59,71] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 14272 [3,7,17,71] (.O 9661)))))))))))) (.A 1792 [] (.A 3584 [2,3,11,23] (.A 3967 [] (.K [31] 0 7 (.A 4447 [2,3] (.K [] 1 5 (.A 5281 [3] (.K [19] 1 1 (.A 7933 [5] (.K [3967] 0 1 (.A 8191 [] (.K [] 0 13 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,5,59] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,5,59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 .T (.A 15868 [3,5,59] (.O 9661)))))) (.A 8191 [] (.K [] 0 13 (.A 8893 [] (.K [4447] 0 1 .T (.A 16381 [3,59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 .T (.A 10564 [59] (.O 9661)))))))) (.A 7933 [5] (.K [3967] 0 1 (.A 8191 [] (.K [] 0 13 (.A 8893 [37] (.K [4447] 0 1 (.A 16381 [3,5,71] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,5,71] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [37] (.K [4447] 0 1 .T (.A 15868 [3,5,71] (.O 9661)))))) (.A 8191 [] (.K [] 0 13 (.A 8893 [37] (.K [4447] 0 1 (.A 16381 [3,71] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,71] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [37] (.K [4447] 0 1 .T (.A 8896 [3] .T))))))))) (.A 5281 [3] (.K [19] 1 1 (.A 7933 [5] (.K [3967] 0 1 .T (.A 8191 [] (.K [] 0 13 .T (.A 10564 [3,59] (.O 9661)))))) (.A 7933 [5] (.K [3967] 0 1 .T (.A 7936 [] .T))))))) (.A 4447 [2,3] (.K [] 1 5 (.A 5281 [3,7] (.K [19] 1 1 (.A 8191 [2,3,5] (.K [] 0 13 .T (.A 8893 [] (.K [4447] 0 1 .T (.A 10564 [59] (.O 9661)))))) (.A 8191 [2,3,5] (.K [] 0 13 .T (.A 8893 [7,37] (.K [4447] 0 1 .T (.A 8896 [3] .T))))))) (.A 5281 [3,7] (.K [19] 1 1 .T (.A 7168 [2,5] .T))))))))))))))))))) (.A 256 [3,13] (.A 277 [5] (.K [] 1 1 (.A 433 [3] (.K [7,31] 0 1 (.A 607 [3,7] (.K [19] 0 5 .U (.A 868 [5] (.A 1736 [3,11] (.A 3463 [2,3,5,11,23] (.K [433] 0 3 (.A 4447 [3] (.K [] 1 5 (.A 8191 [2,3,5] (.K [] 0 13 .U (.A 8863 [] (.K [277] 0 5 .U (.A 8893 [] (.K [4447] 0 1 .U (.A 8896 [] (.A 17792 [3,5,71] (.O 9661))))))))) (.A 5281 [2,3] (.K [19] 1 1 (.A 8191 [5] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 .U (.A 16381 [3,59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8863 [] (.K [277] 0 5 (.A 17728 [3,5,59] (.O 9661)) (.A 10564 [59] (.O 9661)))))) (.A 6928 [5] (.A 8191 [] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 (.A 16381 [3,71] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))) (.A 16381 [3,5,71] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8863 [] (.K [277] 0 5 (.A 17728 [3,5,71] (.O 9661)) (.A 13856 [3,5,71] (.O 9661))))))))))) (.A 3472 [] (.A 4447 [3] (.K [] 1 5 (.A 8191 [2,3] (.K [] 0 13 (.A 8863 [2] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [5,71] (.K [8191] 0 1 (.O 9661) (.A 16453 [3] (.K [19,433] 0 1 (.O 9661) (.A 17788 [5] (.O 9661)))))) (.A 16381 [5,71] (.K [8191] 0 1 (.O 9661) (.A 16453 [3] (.K [19,433] 0 1 (.O 9661) (.A 17728 [5] (.O 9661)))))))) (.A 8893 [] (.K [4447] 0 1 (.A 16381 [5,71] (.K [8191] 0 1 (.O 9661) (.A 16453 [3] (.K [19,433] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))))) (.A 16381 [5,71] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))) (.A 8863 [2] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 16453 [3,5,71] (.K [19,433] 0 1 (.O 9661) (.A 17788 [5] (.O 9661)))) (.A 16453 [3,5,71] (.K [19,433] 0 1 (.O 9661) (.A 17728 [5] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 16453 [3,5,71] (.K [19,433] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 8896 [] (.A 16453 [3,5,71] (.K [19,433] 0 1 (.O 9661) (.A 17792 [3] (.O 9661))))))))))) (.A 5281 [2,3] (.K [19] 1 1 (.A 8191 [3] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 (.A 16381 [5,59] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))) (.A 16381 [5,59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8863 [] (.K [277] 0 5 (.A 17728 [3,5,59] (.O 9661)) (.A 10564 [59] (.O 9661)))))) (.A 6944 [3] (.A 8191 [] (.K [] 0 13 (.A 8863 [2] (.K [277] 0 5 (.A 16381 [3,5,71] (.K [8191] 0 1 (.O 9661) (.A 16453 [3] (.K [19,433] 0 1 (.O 9661) (.A 17728 [5] (.O 9661)))))) (.A 16381 [3,5,71] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8863 [2] (.K [277] 0 5 (.A 16453 [3,5,71] (.K [19,433] 0 1 (.O 9661) (.A 17728 [5] (.O 9661)))) (.A 13888 [3,5,71] (.O 9661)))))))))))))))))) (.A 556 [3,7] (.A 607 [2] (.K [19] 0 5 (.A 991 [2,3,5] (.K [31] 0 5 (.A 1213 [3,11] (.K [607] 0 1 .U (.A 1984 [2,3,5,7] (.A 3583 [3,5,23] (.K [7] 0 9 .U (.A 3877 [] (.K [7,277] 0 1 (.A 4447 [3] (.K [] 1 5 .U (.A 7753 [5] (.K [3877] 0 1 .U (.A 7756 [] (.A 7927 [] (.K [991] 0 3 .U (.A 8191 [] (.K [] 0 13 .U (.A 15512 [3] (.O 9661))))))))))) (.A 3968 [3] (.A 4447 [2,3] (.K [] 1 5 (.A 7927 [2,3,5] (.K [991] 0 3 .U (.A 8191 [] (.K [] 0 13 .U (.A 8863 [29] (.K [277] 0 5 .U (.A 8893 [] (.K [4447] 0 1 .U (.A 8896 [] (.A 13873 [3] (.K [7,991] 0 1 (.O 9661) (.A 15511 [5] (.K [7,277] 0 3 (.O 9661) (.A 17792 [3] (.O 9661))))))))))))))) (.A 7927 [2,3,5,43] (.K [991] 0 3 (.A 8191 [] (.K [] 0 13 (.A 8863 [29] (.K [277] 0 5 .U (.A 15511 [3,5] (.K [7,277] 0 3 (.O 9661) (.A 16381 [3,83] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))) (.A 8863 [29] (.K [277] 0 5 (.A 17728 [3,5,83] (.O 9661)) (.A 15511 [3,5] (.K [7,277] 0 3 (.O 9661) (.A 15856 [3,83] (.O 9661)))))))) (.A 7936 [] (.A 8191 [] (.K [] 0 13 (.A 8863 [29] (.K [277] 0 5 (.A 13873 [3] (.K [7,991] 0 1 (.O 9661) (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))))) (.A 13873 [3] (.K [7,991] 0 1 (.O 9661) (.A 15511 [5] (.K [7,277] 0 3 (.O 9661) (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))))) (.A 8863 [29] (.K [277] 0 5 (.A 13873 [3] (.K [7,991] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))) (.A 13873 [3] (.K [7,991] 0 1 (.O 9661) (.A 15511 [5] (.K [7,277] 0 3 (.O 9661) (.A 15872 [3] (.O 9661))))))))))))))))))))))) (.A 1213 [3,11] (.K [607] 0 1 (.A 2428 [2,3,5,23] (.A 3583 [3] (.K [7] 0 9 (.A 3967 [] (.K [31] 0 7 .U (.A 4447 [2,3] (.K [] 1 5 .U (.A 7168 [3,5] (.A 8191 [3] (.K [] 0 13 (.A 8863 [2,7] (.K [277] 0 5 .U (.A 16381 [3,31,59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8863 [2,7] (.K [277] 0 5 (.A 17728 [3,5,31,59] (.O 9661)) (.A 14336 [3,31] (.O 9661))))))))))) (.A 3877 [] (.K [7,277] 0 1 (.A 3967 [] (.K [31] 0 7 .U (.A 4447 [2,3] (.K [] 1 5 .U (.A 7753 [3] (.K [3877] 0 1 (.A 8191 [3] (.K [] 0 13 .U (.A 15508 [3,5,7,31] (.O 9661)))) (.A 7756 [] (.A 8191 [3] (.K [] 0 13 (.A 16381 [3,7,31,59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 15512 [3,7,31] (.O 9661))))))))))) (.A 3967 [3] (.K [31] 0 7 (.A 4447 [3] (.K [] 1 5 .U (.A 7933 [3,43] (.K [3967] 0 1 (.A 8191 [] (.K [] 0 13 .U (.A 8863 [2] (.K [277] 0 5 .U (.A 15511 [3,5,31] (.K [7,277] 0 3 (.O 9661) (.A 15868 [3,5] (.O 9661)))))))) (.A 7936 [] (.A 8191 [] (.K [] 0 13 (.A 8863 [2] (.K [277] 0 5 .U (.A 15511 [3,5,31] (.K [7,277] 0 3 (.O 9661) (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))) (.A 8863 [2] (.K [277] 0 5 (.A 16981 [3,5,31] (.K [7,1213] 0 1 (.O 9661) (.A 17728 [5] (.O 9661)))) (.A 15511 [3,5,31] (.K [7,277] 0 3 (.O 9661) (.A 15872 [3] (.O 9661))))))))))))) (.A 4447 [2,3] (.K [] 1 5 (.A 8191 [3,53] (.K [] 0 13 (.A 8863 [2] (.K [277] 0 5 .U (.A 8893 [] (.K [4447] 0 1 .U (.A 15511 [3,5,31] (.K [7,277] 0 3 (.O 9661) (.A 16381 [59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))))) (.A 8863 [2] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 .U (.A 16981 [3,5,31,59] (.K [7,1213] 0 1 (.O 9661) (.A 17728 [5] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 15511 [3,5,31] (.K [7,277] 0 3 (.O 9661) (.A 16981 [3,59] (.K [7,1213] 0 1 (.O 9661) (.A 17788 [3,5,13] (.O 9661)))))) (.A 8896 [] (.A 15511 [3,5,31] (.K [7,277] 0 3 (.O 9661) (.A 16981 [3,59] (.K [7,1213] 0 1 (.O 9661) (.A 17792 [3,13] (.O 9661))))))))))))) (.A 4856 [3] (.A 8191 [3,43,53] (.K [] 0 13 (.A 8863 [2,7] (.K [277] 0 5 (.A 16381 [3,5,31,59] (.K [8191] 0 1 (.O 9661) (.A 16981 [3] (.K [7,1213] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))))) (.A 15511 [3,5,31] (.K [7,277] 0 3 (.O 9661) (.A 16381 [3,59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))) (.A 8863 [2,7] (.K [277] 0 5 (.A 16981 [3,5,31,59] (.K [7,1213] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))) (.A 9712 [3,31] (.O 9661)))))))))))))))) (.A 1216 [] (.A 2432 [2,3,5,23] (.A 3583 [3] (.K [7] 0 9 (.A 3967 [] (.K [31] 0 7 (.A 4447 [3] (.K [] 1 5 (.A 7933 [5] (.K [3967] 0 1 (.A 8191 [] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))) (.A 8863 [] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5] (.O 9661)) (.A 17728 [3,5] (.O 9661)))) (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5] (.O 9661)) (.A 15868 [3,5] (.O 9661)))))))) (.A 8191 [] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))) (.A 8863 [] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5] (.O 9661)) (.A 17728 [3,5] (.O 9661)))) (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5] (.O 9661)) (.A 8896 [] (.A 17792 [3] (.O 9661))))))))))) (.A 7933 [5] (.K [3967] 0 1 (.A 8191 [] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))) (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8863 [] (.K [277] 0 5 (.A 17728 [3,5] (.O 9661)) (.A 15868 [3,5] (.O 9661)))))) (.A 7936 [] (.A 8191 [] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))) (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8863 [] (.K [277] 0 5 (.A 17728 [3,5] (.O 9661)) (.A 15872 [3] (.O 9661))))))))))) (.A 4447 [2,3] (.K [] 1 5 (.A 8191 [3,5] (.K [] 0 13 (.A 8863 [2] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,59] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,59] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,59] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5,13] (.O 9661)))) (.A 16381 [3,59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))) (.A 8863 [2] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5,59] (.O 9661)) (.A 17728 [3,5,59] (.O 9661)))) (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5,13,59] (.O 9661)) (.A 8896 [] (.A 17792 [3,13,59] (.O 9661))))))))) (.A 7168 [5] (.A 8191 [3] (.K [] 0 13 (.A 8863 [2,7] (.K [277] 0 5 (.A 16381 [3,59] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))) (.A 16381 [3,59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8863 [2,7] (.K [277] 0 5 (.A 17728 [3,5,59] (.O 9661)) (.A 14336 [3] (.O 9661))))))))))) (.A 3877 [] (.K [7,277] 0 1 (.A 3967 [] (.K [31] 0 7 (.A 4447 [3] (.K [] 1 5 (.A 7753 [5] (.K [3877] 0 1 (.A 7933 [] (.K [3967] 0 1 (.A 8191 [] (.K [] 0 13 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5] (.O 9661)) (.A 15868 [3,5] (.O 9661)))))) (.A 8191 [] (.K [] 0 13 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5] (.O 9661)) (.A 15508 [3,5] (.O 9661)))))))) (.A 7933 [] (.K [3967] 0 1 (.A 8191 [] (.K [] 0 13 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5] (.O 9661)) (.A 15868 [3,5] (.O 9661)))))) (.A 8191 [] (.K [] 0 13 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5] (.O 9661)) (.A 8896 [] (.A 17792 [3] (.O 9661))))))))))) (.A 7753 [5] (.K [3877] 0 1 (.A 7933 [] (.K [3967] 0 1 (.A 8191 [] (.K [] 0 13 (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 15868 [3,5] (.O 9661)))) (.A 8191 [] (.K [] 0 13 (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 15508 [3,5] (.O 9661)))))) (.A 7933 [] (.K [3967] 0 1 (.A 8191 [] (.K [] 0 13 (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 15868 [3,5] (.O 9661)))) (.A 7936 [] (.A 8191 [] (.K [] 0 13 (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 15872 [3] (.O 9661))))))))))) (.A 4447 [2,3] (.K [] 1 5 (.A 7753 [5] (.K [3877] 0 1 (.A 8191 [3] (.K [] 0 13 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,5,59] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,5,59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5,59] (.O 9661)) (.A 15508 [3,5] (.O 9661)))))) (.A 8191 [3] (.K [] 0 13 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,59] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5,59] (.O 9661)) (.A 8896 [] (.A 17792 [3,59] (.O 9661))))))))) (.A 7753 [5] (.K [3877] 0 1 (.A 8191 [3] (.K [] 0 13 (.A 16381 [3,5,7,59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 15508 [3,5,7] (.O 9661)))) (.A 7756 [] (.A 8191 [3] (.K [] 0 13 (.A 16381 [3,7,59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 15512 [3,7] (.O 9661))))))))))) (.A 3967 [3] (.K [31] 0 7 (.A 4447 [2,3] (.K [] 1 5 (.A 7933 [3,5] (.K [3967] 0 1 (.A 8191 [] (.K [] 0 13 (.A 8863 [29] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 15511 [3,5] (.K [7,277] 0 3 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))))) (.A 15511 [3,5] (.K [7,277] 0 3 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))))) (.A 8863 [29] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5] (.O 9661)) (.A 17728 [3,5] (.O 9661)))) (.A 8893 [] (.K [4447] 0 1 (.A 15511 [3,5] (.K [7,277] 0 3 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 15511 [3,5] (.K [7,277] 0 3 (.O 9661) (.A 15868 [5] (.O 9661)))))))))) (.A 8191 [] (.K [] 0 13 (.A 8863 [29] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 15511 [3,5] (.K [7,277] 0 3 (.O 9661) (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))))) (.A 15511 [3,5] (.K [7,277] 0 3 (.O 9661) (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))))) (.A 8863 [29] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5] (.O 9661)) (.A 17728 [3,5] (.O 9661)))) (.A 8893 [] (.K [4447] 0 1 (.A 15511 [3,5] (.K [7,277] 0 3 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 8896 [] (.A 15511 [3,5] (.K [7,277] 0 3 (.O 9661) (.A 17792 [3] (.O 9661))))))))))))) (.A 7933 [3,5,43] (.K [3967] 0 1 (.A 8191 [] (.K [] 0 13 (.A 8863 [29] (.K [277] 0 5 (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))) (.A 15511 [3,5] (.K [7,277] 0 3 (.O 9661) (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))) (.A 8863 [29] (.K [277] 0 5 (.A 17728 [3,5] (.O 9661)) (.A 15511 [3,5] (.K [7,277] 0 3 (.O 9661) (.A 15868 [3,5] (.O 9661)))))))) (.A 7936 [] (.A 8191 [] (.K [] 0 13 (.A 8863 [29] (.K [277] 0 5 (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))) (.A 15511 [3,5] (.K [7,277] 0 3 (.O 9661) (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))) (.A 8863 [29] (.K [277] 0 5 (.A 17728 [3,5] (.O 9661)) (.A 15511 [3,5] (.K [7,277] 0 3 (.O 9661) (.A 15872 [3] (.O 9661))))))))))))) (.A 4447 [2,3] (.K [] 1 5 (.A 8191 [3,5,53] (.K [] 0 13 (.A 8863 [2,29] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,5,59] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,5,59] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 15511 [3,5] (.K [7,277] 0 3 (.O 9661) (.A 16381 [59] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5,13] (.O 9661)))))) (.A 15511 [3,5] (.K [7,277] 0 3 (.O 9661) (.A 16381 [59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))))) (.A 8863 [2,29] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5,59] (.O 9661)) (.A 17728 [3,5,59] (.O 9661)))) (.A 8893 [] (.K [4447] 0 1 (.A 15511 [3,5] (.K [7,277] 0 3 (.O 9661) (.A 17788 [3,5,13,59] (.O 9661)))) (.A 8896 [] (.A 15511 [3,5] (.K [7,277] 0 3 (.O 9661) (.A 17792 [3,13,59] (.O 9661))))))))))) (.A 4864 [5] (.A 8191 [3,43,53] (.K [] 0 13 (.A 8863 [2,7,29] (.K [277] 0 5 (.A 16381 [3,5,59] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))) (.A 15511 [3,5] (.K [7,277] 0 3 (.O 9661) (.A 16381 [3,59] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))) (.A 8863 [2,7,29] (.K [277] 0 5 (.A 17728 [3,5,59] (.O 9661)) (.A 9728 [3] (.O 9661))))))))))))))))))))) (.A 991 [2,3,5] (.K [31] 0 5 (.A 1063 [3] (.K [7,19] 0 3 (.A 2128 [3,5,7,11,23] (.A 4256 [3,5] (.A 4447 [3] (.K [] 1 5 (.A 7927 [] (.K [991] 0 3 (.A 8191 [] (.K [] 0 13 (.A 8863 [11] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [83] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [83] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 16381 [83] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [83] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))) (.A 8863 [11] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5,83] (.O 9661)) (.A 17728 [3,5,83] (.O 9661)))) (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5,83] (.O 9661)) (.A 15856 [83] (.O 9661)))))))) (.A 8191 [] (.K [] 0 13 (.A 8863 [11] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))) (.A 8863 [11] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5] (.O 9661)) (.A 17728 [3,5] (.O 9661)))) (.A 8893 [] (.K [4447] 0 1 (.A 17788 [3,5] (.O 9661)) (.A 8896 [] (.A 17792 [3] (.O 9661))))))))))) (.A 7927 [] (.K [991] 0 3 (.A 8191 [] (.K [] 0 13 (.A 8863 [11] (.K [277] 0 5 (.A 16381 [3,83] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))) (.A 16381 [3,83] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8863 [11] (.K [277] 0 5 (.A 17728 [3,5,83] (.O 9661)) (.A 15856 [3,83] (.O 9661)))))) (.A 8191 [] (.K [] 0 13 (.A 8863 [11] (.K [277] 0 5 (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))) (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8512 [11] (.A 8863 [] (.K [277] 0 5 (.A 17728 [3,5] (.O 9661)) (.A 17024 [3] (.O 9661))))))))))))) (.A 1984 [2,3,5,7,11] (.A 3583 [2,3,5,11,23] (.K [7] 0 9 (.A 4447 [3] (.K [] 1 5 (.A 7927 [2,3,5] (.K [991] 0 3 (.A 8191 [] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,71,83] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,71,83] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,5,71,83] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,5,71,83] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))) (.A 8863 [] (.K [277] 0 5 .T (.A 8893 [] (.K [4447] 0 1 .T (.A 15856 [3,5,71,83] (.O 9661)))))))) (.A 8191 [] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,71] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,71] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,5,71] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,5,71] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))) (.A 8863 [] (.K [277] 0 5 .T (.A 8893 [] (.K [4447] 0 1 .T (.A 8896 [] .T))))))))) (.A 5281 [2,3] (.K [19] 1 1 (.A 7927 [5] (.K [991] 0 3 .T (.A 8191 [] (.K [] 0 13 .T (.A 8863 [] (.K [277] 0 5 .T (.A 10564 [59] (.O 9661)))))))) (.A 7168 [5] (.A 7927 [] (.K [991] 0 3 (.A 8191 [] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 (.A 16381 [3,71,83] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))) (.A 16381 [3,5,71,83] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8863 [] (.K [277] 0 5 .T (.A 15856 [3,5,71,83] (.O 9661)))))) (.A 8191 [] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 .T (.A 16381 [3,5,71] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8863 [] (.K [277] 0 5 .T (.A 14336 [3,5,71] (.O 9661))))))))))))) (.A 3877 [] (.K [7,277] 0 1 (.A 4447 [3] (.K [] 1 5 (.A 7753 [3] (.K [3877] 0 1 (.A 7927 [] (.K [991] 0 3 (.A 8191 [] (.K [] 0 13 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [5,71,83] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [5,71,83] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 .T (.A 15856 [5,71,83] (.O 9661)))))) (.A 8191 [] (.K [] 0 13 (.A 8893 [] (.K [4447] 0 1 .T (.A 16381 [3,5,71] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 .T (.A 15508 [5,71] (.O 9661)))))))) (.A 7927 [] (.K [991] 0 3 (.A 8191 [] (.K [] 0 13 (.A 8893 [] (.K [4447] 0 1 .T (.A 16381 [3,71,83] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 .T (.A 15856 [3,71,83] (.O 9661)))))) (.A 8191 [] (.K [] 0 13 (.A 8893 [] (.K [4447] 0 1 .T (.A 16381 [3,71] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 .T (.A 8896 [] .T))))))))) (.A 5281 [3] (.K [19] 1 1 .T (.A 7753 [] (.K [3877] 0 1 .T (.A 7756 [] .T))))))) (.A 3968 [3] (.A 4447 [3,5] (.K [] 1 5 (.A 7927 [2,3] (.K [991] 0 3 (.A 8191 [] (.K [] 0 13 (.A 8863 [3] (.K [277] 0 5 .T (.A 8893 [] (.K [4447] 0 1 .T (.A 15511 [5,71] (.K [7,277] 0 3 (.O 9661) (.A 16381 [83] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))))) (.A 8863 [3] (.K [277] 0 5 .T (.A 8893 [] (.K [4447] 0 1 .T (.A 15511 [5,71] (.K [7,277] 0 3 (.O 9661) (.A 15856 [83] (.O 9661)))))))))) (.A 8191 [] (.K [] 0 13 (.A 8863 [3] (.K [277] 0 5 .T (.A 8893 [] (.K [4447] 0 1 .T (.A 13873 [5,71] (.K [7,991] 0 1 (.O 9661) (.A 15511 [5] (.K [7,277] 0 3 (.O 9661) (.A 16381 [3] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))))))) (.A 8863 [3] (.K [277] 0 5 .T (.A 8893 [] (.K [4447] 0 1 .T (.A 8896 [] .T))))))))) (.A 5281 [2,3] (.K [19] 1 1 (.A 7927 [2,3] (.K [991] 0 3 .T (.A 8191 [] (.K [] 0 13 .T (.A 8863 [] (.K [277] 0 5 .T (.A 10564 [59] (.O 9661)))))))) (.A 7927 [2,3,43] (.K [991] 0 3 .T (.A 7936 [] .T))))))))))))))) (.A 1063 [3] (.K [7,19] 0 3 (.A 2128 [3,5,11,23] (.A 3967 [3,5] (.K [31] 0 7 (.A 4447 [3] (.K [] 1 5 (.A 7933 [] (.K [3967] 0 1 .T (.A 8191 [] (.K [] 0 13 .T (.A 8863 [11] (.K [277] 0 5 .T (.A 8893 [] (.K [4447] 0 1 .T (.A 8896 [] .T))))))))) (.A 7933 [] (.K [3967] 0 1 .T (.A 7936 [] .T))))) (.A 4256 [3] (.A 4447 [2,3] (.K [] 1 5 (.A 8191 [3] (.K [] 0 13 .T (.A 8863 [2,11] (.K [277] 0 5 .T (.A 8893 [] (.K [4447] 0 1 .T (.A 8896 [] .T))))))) (.A 8191 [3] (.K [] 0 13 .T (.A 8512 [11] .T))))))))) (.A 1112 [3,11] (.A 2224 [2,3,5,11,23] (.A 3583 [2,3,11] (.K [7] 0 9 (.A 3967 [] (.K [31] 0 7 (.A 4447 [3] (.K [] 1 5 .T (.A 5281 [2,3] (.K [19] 1 1 .T (.A 7933 [5] (.K [3967] 0 1 .T (.A 7936 [] .T))))))) (.A 4447 [2,3] (.K [] 1 5 .T (.A 5281 [2,3,7] (.K [19] 1 1 .T (.A 7168 [5] .T))))))) (.A 3877 [] (.K [7,277] 0 1 (.A 3967 [] (.K [31] 0 7 (.A 4447 [3] (.K [] 1 5 .T (.A 5281 [3] (.K [19] 1 1 .T (.A 7753 [] (.K [3877] 0 1 .T (.A 7933 [] (.K [3967] 0 1 .T (.A 7936 [] .T))))))))) (.A 4447 [2,3] (.K [] 1 5 .T (.A 5281 [3,7] (.K [19] 1 1 .T (.A 7753 [] (.K [3877] 0 1 .T (.A 7756 [] .T))))))))) (.A 3967 [3] (.K [31] 0 7 (.A 4447 [3,5] (.K [] 1 5 .T (.A 5281 [2,3] (.K [19] 1 1 .T (.A 7933 [3,43] (.K [3967] 0 1 .T (.A 7936 [] .T))))))) (.A 4447 [2,3,5] (.K [] 1 5 .T (.A 4448 [] .T)))))))))))))))))))) (.A 433 [3] (.K [7,31] 0 1 (.A 607 [3,7] (.K [19] 0 5 (.A 1213 [3,5,11] (.K [607] 0 1 (.A 2428 [3,5,23] (.A 3463 [] (.K [433] 0 3 (.A 4447 [3] (.K [] 1 5 (.A 8191 [3,5] (.K [] 0 13 (.A 8893 [] (.K [4447] 0 1 (.A 16381 [3,31] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 16381 [3,31] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 .T (.A 8896 [3] .T))))) (.A 6928 [3,5] (.A 8191 [] (.K [] 0 13 (.A 16381 [3,31] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))) (.A 13856 [3,31] (.O 9661))))))) (.A 4447 [3] (.K [] 1 5 (.A 8191 [3] (.K [] 0 13 .T (.A 8893 [] (.K [4447] 0 1 .T (.A 8896 [3] .T))))) (.A 4856 [3] (.A 8191 [3] (.K [] 0 13 .T (.A 9712 [3,31] (.O 9661)))))))))) (.A 1216 [] (.A 2432 [3,23] (.A 3463 [] (.K [433] 0 3 (.A 4447 [3] (.K [] 1 5 .T (.A 6928 [5] .T))) (.A 4447 [3] (.K [] 1 5 .T (.A 4864 [5] .T))))))))) (.A 868 [5] (.A 1736 [3,11] (.A 3463 [2,3,11,23] (.K [433] 0 3 .T (.A 3472 [] .T))))))) (.A 512 [3,7] (.A 607 [2,3] (.K [19] 0 5 (.A 991 [2,3,5] (.K [31] 0 5 (.A 1213 [3,11] (.K [607] 0 1 (.A 2428 [3,5,7,23] (.A 3583 [] (.K [7] 0 9 (.A 4447 [3] (.K [] 1 5 .T (.A 7168 [3,5] .T))) (.A 4447 [3] (.K [] 1 5 .T (.A 4856 [3] .T)))))) (.A 1984 [3,5,7] (.A 3583 [3,23] (.K [7] 0 9 .T (.A 3968 [3] .T)))))) (.A 1213 [3,11] (.K [607] 0 1 (.A 2428 [3,5,23] (.A 3583 [3] (.K [7] 0 9 .T (.A 3967 [3] (.K [31] 0 7 .T (.A 4447 [2,3] (.K [] 1 5 .T (.A 4856 [3] .T)))))))) (.A 1216 [] (.A 2432 [3,5,23] (.A 3583 [3] (.K [7] 0 9 .T (.A 3967 [3] (.K [31] 0 7 .T (.A 4447 [2,3] (.K [] 1 5 .T (.A 4864 [5] .T))))))))))))) (.A 991 [2,3,5] (.K [31] 0 5 (.A 1063 [3] (.K [7,19] 0 3 (.A 2128 [5,7,11,23] (.A 4256 [3] .T)) (.A 1984 [3,5,7,11] (.A 3583 [2,3,11,23] (.K [7] 0 9 .T (.A 3968 [3] .T)))))) (.A 1024 [3] (.A 1063 [] (.K [7,19] 0 3 (.A 2128 [3,5,11,23] .T) (.A 2048 [3,5,11,23] .T)))))))))))))))))))))))))) (.A 37 [] (.K [19] 0 1 (.A 73 [3,5] (.K [37] 0 1 .U (.A 76 [] (.A 127 [3] (.K [] 0 7 (.A 223 [2,3] (.K [7] 0 5 .U (.A 256 [3,11] (.A 277 [2] (.K [] 1 1 (.A 556 [3,5,7,11] (.A 1112 [2,3,5,11] (.A 1777 [7] (.K [7,127] 0 1 .U (.A 2224 [2,3,5,19,23] (.A 3583 [3] (.K [7] 0 9 .U (.A 3877 [] (.K [7,277] 0 1 .U (.A 4447 [3,17] (.K [] 1 5 .U (.A 4448 [] (.A 8191 [2,3,5,13,43] (.K [] 0 13 (.A 8287 [] (.K [7,37] 0 5 .U (.A 8863 [] (.K [277] 0 5 .U (.A 9397 [3] (.K [37,127] 0 1 .U (.A 15511 [2,3,5] (.K [7,277] 0 3 (.O 9661) (.A 16381 [3,5] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))))))) (.A 8287 [] (.K [7,37] 0 5 (.A 8863 [] (.K [277] 0 5 .U (.A 16573 [3,5] (.K [8287] 0 1 (.O 9661) (.A 16576 [] (.O 9661)))))) (.A 8863 [] (.K [277] 0 5 (.A 9397 [3] (.K [37,127] 0 1 .U (.A 17728 [2,3,5] (.O 9661)))) (.A 8896 [3] (.A 9397 [] (.K [37,127] 0 1 (.A 15511 [5] (.K [7,277] 0 3 (.O 9661) (.A 17791 [3] (.K [] 1 7 (.O 9661) (.A 18793 [] (.K [9397] 0 1 (.O 9661) (.A 18796 [] (.O 9661)))))))) (.A 15511 [2,3,5] (.K [7,277] 0 3 (.O 9661) (.A 17791 [2,3,5] (.K [] 1 7 (.O 9661) (.A 17792 [] (.O 9661))))))))))))))))))))))))))) (.A 512 [3,5,7] (.A 1024 [2,3,5,11] (.A 1777 [3,7,11] (.K [7,127] 0 1 (.A 3556 [3,11,23] (.A 4447 [3] (.K [] 1 5 .T (.A 7112 [2,3,5] .T)))) (.A 2048 [3,5,23] (.A 3583 [3,19] (.K [7] 0 9 (.A 4447 [3,17] (.K [] 1 5 .T (.A 7168 [2,5] .T))) (.A 4096 [3,17] .T))))))))))))) (.A 152 [2,3] (.A 223 [] (.K [7] 0 5 (.A 277 [3] (.K [] 1 1 (.A 556 [3,5,7] (.A 1112 [3,11] (.A 1783 [7] (.K [223] 0 3 (.A 3568 [3,5,23] (.A 4447 [3] (.K [] 1 5 .T (.A 7136 [2,3,5] .T)))) (.A 2224 [3,5,23] (.A 4447 [3] (.K [] 1 5 .T (.A 4448 [] .T)))))))) (.A 448 [5] (.A 896 [3,7] (.A 1783 [3,7,11] (.K [223] 0 3 .T (.A 1792 [] .T))))))) (.A 277 [2,3] (.K [] 1 1 (.A 556 [3,5,7,11] (.A 1112 [2,3,5,11] (.A 2224 [2,3,5,7,19,23] .T))) (.A 304 [5] (.A 608 [3,7,11] (.A 1216 [2,3,5,7,11] .T))))))))))))) (.A 40 [] (.A 80 [3,5] (.A 127 [3] (.K [] 0 7 (.A 151 [2] (.K [19] 0 3 (.A 223 [] (.K [7] 0 5 (.A 277 [3,11] (.K [] 1 1 (.A 556 [3,5,7] (.A 1112 [3,5,11] .T)) (.A 448 [5,7] (.A 896 [3,7] .T)))) (.A 277 [3,11] (.K [] 1 1 (.A 556 [3,7] (.A 1112 [2,3,5,11] .T)) (.A 304 [7] (.A 608 [3,7] .T)))))) (.A 223 [] (.K [7] 0 5 (.A 277 [3,11] (.K [] 1 1 (.A 556 [3,5,7] .T) (.A 448 [3,5] (.A 607 [3,7] (.K [19] 0 5 .T (.A 896 [3] .T)))))) (.A 256 [3,11] (.A 277 [5] (.K [] 1 1 (.A 556 [3,7] .T) (.A 512 [3,7] .T)))))))) (.A 151 [2] (.K [19] 0 3 (.A 223 [] (.K [7] 0 5 (.A 277 [3] (.K [] 1 1 (.A 556 [3,5,7] .T) (.A 448 [5,7] .T))) (.A 277 [3] (.K [] 1 1 (.A 556 [3,7] .T) (.A 304 [7] (.A 608 [3,7] .T)))))) (.A 160 [] (.A 223 [] (.K [7] 0 5 (.A 277 [3] (.K [] 1 1 (.A 556 [3,5,7] .T) (.A 448 [3,5] .T))) (.A 277 [3,5] (.K [] 1 1 .T (.A 320 [3] .T)))))))))))))))) (.A 31 [3] (.K [] 0 5 (.A 61 [2,3,5] (.K [31] 0 1 (.A 79 [3] (.K [5] 0 4 (.A 127 [3,11] (.K [] 0 7 (.A 157 [2] (.K [79] 0 1 (.A 223 [] (.K [7] 0 5 (.A 277 [3,11] (.K [] 1 1 (.A 313 [] (.K [157] 0 1 (.A 487 [5] (.K [61] 0 3 (.A 976 [3,5,7] (.A 1783 [3,5,11] (.K [223] 0 3 (.A 2503 [3,5,23] (.K [313] 0 3 (.A 4447 [3,5,17] (.K [] 1 5 (.A 8191 [3,5] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 .U (.A 15583 [3,17] (.K [487] 0 5 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))))))) (.A 8893 [] (.K [4447] 0 1 (.A 15583 [3,17] (.K [487] 0 5 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))))) (.A 15583 [3,17] (.K [487] 0 5 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))))) (.A 8863 [] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 15583 [3,17] (.K [487] 0 5 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 15583 [3,17] (.K [487] 0 5 (.O 9661) (.A 17728 [3,5] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 15583 [3,17] (.K [487] 0 5 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 8896 [] (.A 15583 [3,17] (.K [487] 0 5 (.O 9661) (.A 17792 [3,5] (.O 9661))))))))))) (.A 5008 [5] (.A 8191 [3] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 (.A 15583 [3,17] (.K [487] 0 5 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 17728 [2,3,5] (.O 9661)))))) (.A 15583 [3,17] (.K [487] 0 5 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))) (.A 8863 [] (.K [277] 0 5 (.A 15583 [3,17] (.K [487] 0 5 (.O 9661) (.A 17728 [2,3,5] (.O 9661)))) (.A 10016 [3] (.O 9661))))))))) (.A 3568 [5] (.A 4447 [3,5,17] (.K [] 1 5 (.A 8191 [3] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 15583 [5,17] (.K [487] 0 5 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))))) (.A 15583 [5,17] (.K [487] 0 5 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))))))) (.A 8893 [] (.K [4447] 0 1 (.A 15583 [5,17] (.K [487] 0 5 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))))) (.A 15583 [5,17] (.K [487] 0 5 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))))) (.A 8863 [] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 15583 [5,17] (.K [487] 0 5 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 15583 [5,17] (.K [487] 0 5 (.O 9661) (.A 17728 [3,5] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 15583 [5,17] (.K [487] 0 5 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 8896 [] (.A 15583 [5,17] (.K [487] 0 5 (.O 9661) (.A 17792 [3,5] (.O 9661))))))))))) (.A 7136 [3] (.A 8191 [3] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 (.A 15583 [3,5,17] (.K [487] 0 5 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 17728 [2,3,5] (.O 9661)))))) (.A 15583 [3,5,17] (.K [487] 0 5 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))) (.A 8863 [] (.K [277] 0 5 (.A 15583 [3,5,17] (.K [487] 0 5 (.O 9661) (.A 17728 [2,3,5] (.O 9661)))) (.A 14272 [3,5,17] (.O 9661)))))))))))) (.A 1952 [3] (.A 2503 [3,5,23] (.K [313] 0 3 (.A 4447 [3,5,17] (.K [] 1 5 (.A 8191 [3,5] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 15583 [3] (.K [487] 0 5 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))))) (.A 15583 [3] (.K [487] 0 5 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))))))) (.A 8893 [] (.K [4447] 0 1 (.A 15583 [3] (.K [487] 0 5 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))))) (.A 15583 [3] (.K [487] 0 5 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))))) (.A 8863 [] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 15583 [3] (.K [487] 0 5 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 15583 [3] (.K [487] 0 5 (.O 9661) (.A 17728 [3,5] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 15583 [3] (.K [487] 0 5 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 8896 [] (.A 15583 [3] (.K [487] 0 5 (.O 9661) (.A 17792 [3,5] (.O 9661))))))))))) (.A 5008 [5] (.A 8191 [3,5] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 (.A 15583 [3] (.K [487] 0 5 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 17728 [2,3,5] (.O 9661)))))) (.A 15583 [3] (.K [487] 0 5 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))) (.A 8863 [] (.K [277] 0 5 (.A 15583 [3] (.K [487] 0 5 (.O 9661) (.A 17728 [2,3,5] (.O 9661)))) (.A 10016 [3] (.O 9661))))))))) (.A 3904 [3,5] (.A 4447 [3,17] (.K [] 1 5 (.A 8191 [3,5] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 15583 [3,5] (.K [487] 0 5 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))))) (.A 15583 [3,5] (.K [487] 0 5 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))))))) (.A 8893 [] (.K [4447] 0 1 (.A 15583 [3,5] (.K [487] 0 5 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))))) (.A 15583 [3,5] (.K [487] 0 5 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))))) (.A 8863 [] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 15583 [3,5] (.K [487] 0 5 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 15583 [3,5] (.K [487] 0 5 (.O 9661) (.A 17728 [3,5] (.O 9661)))))) (.A 8893 [] (.K [4447] 0 1 (.A 15583 [3,5] (.K [487] 0 5 (.O 9661) (.A 17788 [3,5] (.O 9661)))) (.A 8896 [] (.A 15583 [3,5] (.K [487] 0 5 (.O 9661) (.A 17792 [3,5] (.O 9661))))))))))) (.A 7808 [3,5] (.A 8191 [3] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 (.A 15583 [3,5] (.K [487] 0 5 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 17728 [2,3,5] (.O 9661)))))) (.A 15583 [3,5] (.K [487] 0 5 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))) (.A 8863 [] (.K [277] 0 5 (.A 15583 [3,5] (.K [487] 0 5 (.O 9661) (.A 17728 [2,3,5] (.O 9661)))) (.A 15583 [3,5] (.K [487] 0 5 (.O 9661) (.A 15616 [] (.O 9661)))))))))))))))))) (.A 628 [3,5,7] (.A 1256 [3,5,11] (.A 1783 [] (.K [223] 0 3 (.A 1951 [] (.K [61] 0 5 (.A 2503 [3,5,23] (.K [313] 0 3 (.A 4447 [3,5,17,47] (.K [] 1 5 (.A 8191 [3,5] (.K [] 0 13 (.A 8863 [] (.K [277] 0 5 (.A 8893 [] (.K [4447] 0 1 (.A 15607 [3,17] (.K [1951] 0 3 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))))) (.A 15607 [3,17] (.K [1951] 0 3 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 17728 [3,5] (.O 9661)))))))) (.A 8893 [] (.K [4447] 0 1 (.A 15607 [3,17] (.K [1951] 0 3 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 17788 [3,5] (.O 9661)))))) (.A 15607 [3,17] (.K [1951] 0 3 (.O 9661) (.A 16381 [5] (.K [8191] 0 1 (.O 9661) (.A 16384 [3] (.O 9661)))))))))) (.A 8863 [] (.K [277] 0 5 .T (.A 8893 [] (.K [4447] 0 1 .T (.A 8896 [] .T))))))) (.A 5008 [5] (.A 8191 [3] (.K [] 0 13 .T (.A 8863 [] (.K [277] 0 5 .T (.A 10016 [3] (.O 9661))))))))) (.A 3904 [5,47] (.A 4447 [3,17] (.K [] 1 5 (.A 8191 [3] (.K [] 0 13 .T (.A 8863 [] (.K [277] 0 5 .T (.A 8893 [] (.K [4447] 0 1 .T (.A 8896 [] .T))))))) (.A 7808 [3] .T)))))) (.A 2503 [3,5,23] (.K [313] 0 3 (.A 4447 [3,5,17] (.K [] 1 5 (.A 8191 [2,3,5,37] (.K [] 0 13 .T (.A 8863 [] (.K [277] 0 5 .T (.A 8893 [] (.K [4447] 0 1 .T (.A 8896 [] .T))))))) (.A 5008 [5] (.A 8191 [2,3,37] (.K [] 0 13 .T (.A 8863 [2] (.K [277] 0 5 .T (.A 10016 [3] (.O 9661))))))))) (.A 3568 [5] (.A 4447 [3,17] (.K [] 1 5 (.A 8191 [2,3,37] (.K [] 0 13 .T (.A 8863 [] (.K [277] 0 5 .T (.A 8893 [] (.K [4447] 0 1 .T (.A 8896 [] .T))))))) (.A 7136 [3] .T)))))))) (.A 1951 [] (.K [61] 0 5 (.A 2503 [3,5,23] (.K [313] 0 3 (.A 4447 [3,17,47] (.K [] 1 5 (.A 8191 [3,5] (.K [] 0 13 .T (.A 8863 [] (.K [277] 0 5 .T (.A 8893 [] (.K [4447] 0 1 .T (.A 8896 [] .T))))))) (.A 5008 [5] (.A 8191 [3,5] (.K [] 0 13 .T (.A 8863 [] (.K [277] 0 5 .T (.A 10016 [3] (.O 9661))))))))) (.A 3904 [3,47] (.A 4447 [3,17] (.K [] 1 5 (.A 8191 [3,5] (.K [] 0 13 .T (.A 8863 [] (.K [277] 0 5 .T (.A 8893 [] (.K [4447] 0 1 .T (.A 8896 [] .T))))))) (.A 7808 [3,5] .T)))))) (.A 2503 [3,5,23] (.K [313] 0 3 (.A 4447 [3,17] (.K [] 1 5 (.A 8191 [2,3,5,37] (.K [] 0 13 .T (.A 8863 [] (.K [277] 0 5 .T (.A 8893 [] (.K [4447] 0 1 .T (.A 8896 [] .T))))))) (.A 5008 [5] .T))) (.A 2512 [] (.A 4447 [3,17] (.K [] 1 5 .T (.A 5024 [3] .T)))))))))))))) (.A 487 [5] (.K [61] 0 3 (.A 976 [3,7] (.A 1783 [3,5,11] (.K [223] 0 3 (.A 3568 [3,5,23] (.A 4447 [3,5,17] (.K [] 1 5 .T (.A 5023 [] (.K [157] 0 5 .T (.A 7136 [3] .T)))))) (.A 1952 [3] (.A 3904 [3,5,23] .T))))) (.A 556 [3,7] (.A 1112 [3,5,11] (.A 1783 [5] (.K [223] 0 3 (.A 1951 [] (.K [61] 0 5 (.A 3904 [3,5,23,47] .T) (.A 3568 [3,5,23] .T))) (.A 1951 [] (.K [61] 0 5 (.A 3904 [3,5,23,47] .T) (.A 2224 [3,5,23] .T))))))))))) (.A 313 [] (.K [157] 0 1 (.A 487 [5] (.K [61] 0 3 (.A 976 [3,5,7] (.A 1783 [3,5,11] (.K [223] 0 3 (.A 2503 [3,23] (.K [313] 0 3 (.A 4447 [3,5,17] (.K [] 1 5 .T (.A 5008 [5] .T))) (.A 3568 [5] .T))) (.A 1952 [3] (.A 2503 [3,23] (.K [313] 0 3 (.A 4447 [3,5,17] (.K [] 1 5 .T (.A 5008 [5] .T))) (.A 3904 [3,5] .T))))))) (.A 628 [3,5,7] (.A 1256 [3,5,11] (.A 1783 [] (.K [223] 0 3 (.A 1951 [] (.K [61] 0 5 (.A 2503 [3,23] (.K [313] 0 3 .T (.A 3904 [5,47] .T))) (.A 2503 [3,23] (.K [313] 0 3 .T (.A 3568 [5] .T))))) (.A 1951 [] (.K [61] 0 5 (.A 2503 [3,23] (.K [313] 0 3 .T (.A 3904 [3,47] .T))) (.A 2503 [3,23] (.K [313] 0 3 .T (.A 2512 [] .T))))))))))) (.A 448 [5] (.A 487 [] (.K [61] 0 3 (.A 976 [3,7] (.A 1783 [3,5,11] (.K [223] 0 3 (.A 3568 [3,5,23] .T) (.A 1952 [3] .T)))) (.A 896 [3,7] (.A 1783 [3,5,11] (.K [223] 0 3 .T (.A 1792 [] .T))))))))))) (.A 277 [3,11] (.K [] 1 1 (.A 313 [] (.K [157] 0 1 (.A 487 [2,3] (.K [61] 0 3 (.A 976 [2,3,5,7] (.A 1777 [3,5,11] (.K [7,127] 0 1 (.A 2503 [3,5,23] (.K [313] 0 3 .T (.A 3556 [11] .T))) (.A 1952 [2,3,5] (.A 2503 [2,3,5,23] (.K [313] 0 3 .T (.A 3583 [2,3] (.K [7] 0 9 .T (.A 3877 [] (.K [7,277] 0 1 .T (.A 3904 [3,5] .T))))))))))) (.A 628 [3,5,7] (.A 853 [] (.K [7,61] 0 1 (.A 1708 [3,5,11] (.A 2503 [3,5,23] (.K [313] 0 3 .T (.A 3416 [3] .T)))) (.A 1256 [2,3,5,11] (.A 1777 [3] (.K [7,127] 0 1 .T (.A 1951 [2,3,5] (.K [61] 0 5 (.A 2503 [2,3,5,23] (.K [313] 0 3 .T (.A 3583 [3] (.K [7] 0 9 .T (.A 3877 [] (.K [7,277] 0 1 .T (.A 3904 [3,47] .T))))))) (.A 2503 [2,3,5,23] (.K [313] 0 3 .T (.A 2512 [] .T))))))))))))) (.A 487 [2,3] (.K [61] 0 3 (.A 976 [2,3,5,7] (.A 1777 [2,3,5,11] (.K [7,127] 0 1 .T (.A 1952 [2,3,5] .T)))) (.A 556 [3,7] (.A 853 [3] (.K [7,61] 0 1 (.A 1708 [3,5,11] .T) (.A 1112 [2,3,5,11] (.A 1777 [3,5] (.K [7,127] 0 1 .T (.A 1951 [2,3,5] (.K [61] 0 5 .T (.A 2224 [3,5,13,23] .T))))))))))))) (.A 313 [] (.K [157] 0 1 (.A 487 [2,3] (.K [61] 0 3 (.A 976 [2,3,5,7] (.A 1777 [3,5,11] (.K [7,127] 0 1 .T (.A 1952 [3,5] .T)))) (.A 628 [3,5,7] (.A 853 [] (.K [7,61] 0 1 (.A 1708 [3,5,11] .T) (.A 1256 [2,3,5,11] .T)))))) (.A 316 [] (.A 487 [2,3] (.K [61] 0 3 (.A 976 [2,3,5,7] (.A 1777 [2,3,5,11] (.K [7,127] 0 1 .T (.A 1952 [3,5] .T)))) (.A 632 [3,7] (.A 853 [] (.K [7,61] 0 1 (.A 1708 [3,5,11] .T) (.A 1264 [2,3,5,11] .T))))))))))))) (.A 223 [] (.K [7] 0 5 (.A 277 [3,11] (.K [] 1 1 (.A 487 [3,5] (.K [61] 0 3 (.A 631 [3,7] (.K [79] 0 3 (.A 1264 [3,5,7,11,13] (.A 1783 [] (.K [223] 0 3 .T (.A 2528 [3,5,23] .T)))) (.A 976 [3,7] (.A 1783 [3,5,11] (.K [223] 0 3 .T (.A 1952 [3] .T)))))) (.A 556 [3,7] (.A 631 [] (.K [79] 0 3 (.A 1264 [3,5,11,13] .T) (.A 1112 [3,5,11] .T)))))) (.A 448 [3,5] (.A 487 [] (.K [61] 0 3 (.A 631 [3,7] (.K [79] 0 3 (.A 1264 [3,5,7,11,13] .T) (.A 976 [3,7] (.A 1783 [3,5,11] (.K [223] 0 3 .T (.A 1952 [3] .T)))))) (.A 631 [3,7] (.K [79] 0 3 (.A 1264 [3,5,11,13] .T) (.A 896 [3] (.A 1783 [3,5,11] (.K [223] 0 3 .T (.A 1792 [] .T))))))))))) (.A 256 [3,11] (.A 277 [] (.K [] 1 1 (.A 487 [2,3] (.K [61] 0 3 (.A 631 [2,3,7] (.K [79] 0 3 (.A 1264 [2,3,5,7,11,13] .T) (.A 976 [2,5,7] (.A 1777 [3,5,11] (.K [7,127] 0 1 .T (.A 1952 [2,3,5] .T)))))) (.A 556 [2,3,7] (.A 631 [] (.K [79] 0 3 (.A 853 [] (.K [7,61] 0 1 .T (.A 1264 [2,3,5,11,13] .T))) (.A 853 [] (.K [7,61] 0 1 .T (.A 1112 [2,3,5,11] .T)))))))) (.A 487 [2,3] (.K [61] 0 3 (.A 631 [2,3,7] (.K [79] 0 3 (.A 1264 [2,3,5,7,11,13] .T) (.A 976 [2,5,7] .T))) (.A 512 [3,7] (.A 631 [2,3] (.K [79] 0 3 (.A 853 [] (.K [7,61] 0 1 .T (.A 1264 [2,3,5,11,13] .T))) (.A 853 [] (.K [7,61] 0 1 .T (.A 1024 [2,3,5] .T))))))))))))))) (.A 157 [2] (.K [79] 0 1 (.A 223 [] (.K [7] 0 5 (.A 277 [3] (.K [] 1 1 (.A 313 [] (.K [157] 0 1 (.A 487 [5] (.K [61] 0 3 (.A 976 [3,5,7] (.A 1783 [3,11] (.K [223] 0 3 .T (.A 1952 [3] .T)))) (.A 628 [3,5,7] (.A 1256 [3,11] .T)))) (.A 487 [5] (.K [61] 0 3 (.A 976 [3,7] (.A 1783 [3,5,11] (.K [223] 0 3 .T (.A 1952 [3] .T)))) (.A 556 [3,7] (.A 1112 [3,11] .T)))))) (.A 313 [] (.K [157] 0 1 (.A 487 [5] (.K [61] 0 3 (.A 976 [3,5,7] (.A 1783 [3,11] (.K [223] 0 3 .T (.A 1952 [3] .T)))) (.A 628 [3,5,7] (.A 1256 [3,11] .T)))) (.A 448 [5] (.A 487 [] (.K [61] 0 3 (.A 976 [3,7] .T) (.A 896 [3,7] .T)))))))) (.A 277 [3] (.K [] 1 1 (.A 313 [] (.K [157] 0 1 (.A 487 [2,3] (.K [61] 0 3 (.A 976 [2,3,5,7] (.A 1952 [2,3,5,11] .T)) (.A 628 [3,5,7] (.A 853 [] (.K [7,61] 0 1 .T (.A 1256 [2,3,5,11] .T)))))) (.A 487 [2,3] (.K [61] 0 3 (.A 976 [2,3,5,7] .T) (.A 556 [3,7] (.A 853 [3] (.K [7,61] 0 1 .T (.A 1112 [2,3,5,11] .T)))))))) (.A 313 [] (.K [157] 0 1 (.A 487 [2,3] (.K [61] 0 3 (.A 976 [2,3,5,7] .T) (.A 628 [3,5,7] (.A 853 [] (.K [7,61] 0 1 .T (.A 1256 [2,3,5,11] .T)))))) (.A 316 [] (.A 487 [2,3] (.K [61] 0 3 (.A 976 [2,3,5,7] .T) (.A 632 [3,7] .T)))))))))) (.A 160 [] (.A 223 [] (.K [7] 0 5 (.A 277 [3] (.K [] 1 1 (.A 487 [3,5] (.K [61] 0 3 (.A 631 [3,7] (.K [79] 0 3 .T (.A 976 [3,7] .T))) (.A 556 [3,7] (.A 631 [] (.K [79] 0 3 .T (.A 1112 [3,11] .T)))))) (.A 448 [3,5] (.A 487 [] (.K [61] 0 3 (.A 631 [3,7] (.K [79] 0 3 .T (.A 976 [3,7] .T))) (.A 631 [3,7] (.K [79] 0 3 .T (.A 896 [3] .T)))))))) (.A 277 [3] (.K [] 1 1 (.A 487 [2,3] (.K [61] 0 3 (.A 631 [2,3,7] (.K [79] 0 3 .T (.A 976 [2,5,7] .T))) (.A 556 [2,3,7] .T))) (.A 320 [3] (.A 487 [2,3] (.K [61] 0 3 .T (.A 631 [2,3,7] (.K [79] 0 3 .T (.A 640 [] .T))))))))))))))) (.A 124 [3,11] (.A 127 [] (.K [] 0 7 (.A 223 [2,3] (.K [7] 0 5 (.A 277 [3,11] (.K [] 1 1 (.A 487 [2,5,11] (.K [61] 0 3 (.A 976 [2,3,7] .T) (.A 556 [3,7] .T))) (.A 448 [2,5,11] (.A 487 [] (.K [61] 0 3 (.A 976 [2,3,7] .T) (.A 896 [2,3,7] .T)))))) (.A 256 [3,11] (.A 277 [] (.K [] 1 1 (.A 487 [2,3,11] (.K [61] 0 3 (.A 976 [2,3,5,7,13] .T) (.A 556 [3,7] .T))) (.A 487 [2,3,11] (.K [61] 0 3 .T (.A 512 [3,7] .T)))))))) (.A 223 [2,3] (.K [7] 0 5 (.A 277 [3] (.K [] 1 1 (.A 487 [2,5,11] (.K [61] 0 3 .T (.A 556 [3,7] .T))) (.A 448 [2,5,11] .T))) (.A 248 [3] (.A 277 [3] (.K [] 1 1 (.A 487 [2,3,11] (.K [61] 0 3 .T (.A 556 [3,7] .T))) (.A 487 [2,3,11] (.K [61] 0 3 .T (.A 496 [] .T))))))))))))) (.A 64 [3] (.A 79 [3] (.K [5] 0 4 (.A 127 [3] (.K [] 0 7 (.A 157 [2] (.K [79] 0 1 (.A 223 [2] (.K [7] 0 5 (.A 277 [3,11,13] (.K [] 1 1 (.A 313 [] (.K [157] 0 1 (.A 628 [3,5,7] (.A 991 [3] (.K [31] 0 5 .T (.A 1256 [3,5,11] .T)))) (.A 556 [3,5,7] (.A 991 [3] (.K [31] 0 5 .T (.A 1112 [3,5,11] .T)))))) (.A 313 [] (.K [157] 0 1 (.A 628 [3,5,7] .T) (.A 448 [5] (.A 896 [3,7] .T)))))) (.A 277 [3,11,13] (.K [] 1 1 (.A 313 [] (.K [157] 0 1 (.A 433 [] (.K [7,31] 0 1 (.A 868 [3,5,7] .T) (.A 628 [3,5,7] .T))) (.A 433 [] (.K [7,31] 0 1 (.A 868 [3,5,7] .T) (.A 556 [3,7] .T))))) (.A 313 [] (.K [157] 0 1 (.A 433 [] (.K [7,31] 0 1 (.A 868 [3,5,7] .T) (.A 628 [3,5,7] .T))) (.A 316 [] (.A 433 [] (.K [7,31] 0 1 .T (.A 632 [3,7] .T)))))))))) (.A 223 [2] (.K [7] 0 5 (.A 277 [3,11,13] (.K [] 1 1 (.A 556 [3,5,7] .T) (.A 448 [3,5] (.A 631 [3,7] (.K [79] 0 3 .T (.A 896 [3] .T)))))) (.A 256 [3,11,13] (.A 277 [] (.K [] 1 1 (.A 433 [3] (.K [7,31] 0 1 .T (.A 556 [2,3,7] .T))) (.A 433 [3] (.K [7,31] 0 1 .T (.A 512 [3,7] .T)))))))))) (.A 157 [2] (.K [79] 0 1 (.A 223 [2] (.K [7] 0 5 (.A 277 [3,13] (.K [] 1 1 (.A 313 [] (.K [157] 0 1 (.A 628 [3,5,7] .T) (.A 556 [3,5,7] .T))) (.A 313 [] (.K [157] 0 1 (.A 628 [3,5,7] .T) (.A 448 [5] .T))))) (.A 277 [3,13] (.K [] 1 1 (.A 313 [] (.K [157] 0 1 (.A 433 [] (.K [7,31] 0 1 .T (.A 628 [3,5,7] .T))) (.A 433 [] (.K [7,31] 0 1 .T (.A 556 [3,7] .T))))) (.A 313 [] (.K [157] 0 1 (.A 433 [] (.K [7,31] 0 1 .T (.A 628 [3,5,7] .T))) (.A 316 [] (.A 433 [] (.K [7,31] 0 1 .T (.A 632 [3,7] .T)))))))))) (.A 160 [] (.A 223 [2] (.K [7] 0 5 (.A 277 [3,13] (.K [] 1 1 (.A 556 [3,5,7] .T) (.A 448 [3,5] .T))) (.A 277 [3,13] (.K [] 1 1 .T (.A 320 [3] .T)))))))))) (.A 127 [3] (.K [] 0 7 (.A 223 [2,3] (.K [7] 0 5 (.A 277 [3,11,13] (.K [] 1 1 (.A 556 [3,5,7,11] .T) (.A 448 [3,5,11] .T))) (.A 256 [3,11,13] (.A 277 [] (.K [] 1 1 (.A 433 [3,11] (.K [7,31] 0 1 .T (.A 556 [3,7] .T))) (.A 433 [3,11] (.K [7,31] 0 1 .T (.A 512 [3,7] .T)))))))) (.A 128 [] (.A 223 [2,3] (.K [7] 0 5 (.A 277 [3,13] (.K [] 1 1 .T (.A 448 [3,5,11] .T))) (.A 256 [3,13] .T))))))))))) (.A 32 [] (.A 64 [2,3,5] (.A 79 [3] (.K [5] 0 4 (.A 127 [3] (.K [] 0 7 (.A 157 [2] (.K [79] 0 1 (.A 223 [] (.K [7] 0 5 .T (.A 277 [3,11] (.K [] 1 1 .T (.A 313 [] (.K [157] 0 1 .T (.A 316 [] .T))))))) (.A 223 [] (.K [7] 0 5 .T (.A 256 [3,11] .T))))) (.A 157 [2] (.K [79] 0 1 .T (.A 160 [] .T))))) (.A 127 [3] (.K [] 0 7 (.A 223 [2,3] (.K [7] 0 5 .T (.A 256 [3,11] .T))) (.A 128 [] .T)))))))))))))) (.A 12 [3] (.A 19 [3] (.K [5] 0 2 (.A 31 [] (.K [] 0 5 (.A 37 [] (.K [19] 0 1 (.A 61 [] (.K [31] 0 1 (.A 73 [3] (.K [37] 0 1 (.A 127 [11] (.K [] 0 7 (.A 256 [2,3,5,11] .T) (.A 148 [2,5] .T))) (.A 124 [11] .T))) (.A 73 [3] (.K [37] 0 1 (.A 127 [3] (.K [] 0 7 .T (.A 148 [2,5] .T))) (.A 76 [] (.A 127 [3] (.K [] 0 7 .T (.A 152 [2,3] .T)))))))) (.A 61 [] (.K [31] 0 1 (.A 124 [3,11] .T) (.A 64 [3] (.A 127 [3] (.K [] 0 7 .T (.A 128 [] .T)))))))) (.A 37 [] (.K [19] 0 1 (.A 73 [3] (.K [37] 0 1 .T (.A 76 [] .T))) (.A 40 [] (.A 80 [3] .T)))))) (.A 24 [] (.A 31 [] (.K [] 0 5 (.A 61 [3] (.K [31] 0 1 (.A 79 [3] (.K [5] 0 4 .T (.A 124 [11] .T))) (.A 64 [3] .T))) (.A 48 [3] .T))))))))) (.A 7 [] (.K [] 0 3 (.A 11 [] (.K [3] 0 2 (.A 13 [] (.K [7] 0 1 (.A 28 [3,5] (.A 31 [] (.K [] 0 5 (.A 43 [] (.K [11] 0 2 (.A 61 [3] (.K [31] 0 1 (.A 103 [3,5] (.K [13] 0 3 (.A 127 [11] (.K [] 0 7 (.A 256 [2,3,5,11] (.A 277 [] (.K [] 1 1 (.A 487 [3,7] (.K [61] 0 3 (.A 823 [3,7] (.K [103] 0 3 (.A 1648 [3,5,7,11] .T) (.A 976 [7] .T))) (.A 556 [3,7] (.A 823 [3] (.K [103] 0 3 .T (.A 1112 [3,5,11] .T)))))) (.A 487 [3,7] (.K [61] 0 3 (.A 823 [3,7] (.K [103] 0 3 .T (.A 976 [7] .T))) (.A 512 [3,7] (.A 823 [3] (.K [103] 0 3 .T (.A 1024 [3,5] .T))))))))) (.A 208 [2,3,5] (.A 277 [3] (.K [] 1 1 (.A 487 [3,7] (.K [61] 0 3 (.A 823 [3,7] (.K [103] 0 3 .T (.A 976 [7] .T))) (.A 556 [3,7] .T))) (.A 416 [3,7] (.A 487 [] (.K [61] 0 3 .T (.A 823 [3,7] (.K [103] 0 3 .T (.A 832 [] .T))))))))))) (.A 124 [11] (.A 127 [] (.K [] 0 7 (.A 256 [2,3,11] (.A 277 [] (.K [] 1 1 (.A 487 [5,7] (.K [61] 0 3 (.A 976 [2,3,7] .T) (.A 556 [3,7] .T))) (.A 487 [5,7] (.K [61] 0 3 (.A 976 [2,3,7] .T) (.A 512 [3,7] .T)))))) (.A 248 [2,3] (.A 277 [3] (.K [] 1 1 (.A 487 [5,7] (.K [61] 0 3 .T (.A 556 [3,7] .T))) (.A 487 [5,7] (.K [61] 0 3 .T (.A 496 [] .T))))))))))) (.A 88 [3,5] (.A 103 [] (.K [13] 0 3 (.A 127 [3] (.K [] 0 7 (.A 256 [2,3,5,11,13] (.A 277 [] (.K [] 1 1 (.A 556 [3,7] .T) (.A 512 [3,7] .T)))) (.A 208 [2,3,5] (.A 277 [3,13] (.K [] 1 1 .T (.A 416 [3,7] .T)))))) (.A 127 [3] (.K [] 0 7 (.A 256 [2,3,11,13] (.A 277 [] (.K [] 1 1 (.A 556 [2,3,5,7] .T) (.A 512 [2,3,5,7] .T)))) (.A 176 [2,3] (.A 277 [3,13] (.K [] 1 1 .T (.A 352 [7] .T))))))))))) (.A 61 [3] (.K [31] 0 1 (.A 103 [3] (.K [13] 0 3 (.A 127 [11] (.K [] 0 7 (.A 256 [2,3,5,11] (.A 277 [] (.K [] 1 1 (.A 487 [3] (.K [61] 0 3 .T (.A 556 [3,7] .T))) (.A 487 [3] (.K [61] 0 3 .T (.A 512 [3,7] .T)))))) (.A 208 [2,5] (.A 277 [3] (.K [] 1 1 .T (.A 416 [3] .T)))))) (.A 124 [11] (.A 127 [] (.K [] 0 7 (.A 256 [2,3,5,11] .T) (.A 248 [2,3,5] .T)))))) (.A 64 [3] (.A 103 [3] (.K [13] 0 3 (.A 127 [3] (.K [] 0 7 (.A 256 [2,3,5,11,13] .T) (.A 208 [2,5] .T))) (.A 127 [3] (.K [] 0 7 (.A 256 [2,3,5,11,13] .T) (.A 128 [] (.A 256 [2,3,5,13] .T))))))))))) (.A 43 [] (.K [11] 0 2 (.A 88 [3,5] (.A 103 [] (.K [13] 0 3 (.A 127 [] (.K [] 0 7 (.A 256 [2,3,5,11] .T) (.A 208 [2,3,5] .T))) (.A 127 [] (.K [] 0 7 (.A 256 [2,3,11] .T) (.A 176 [2,3] .T)))))) (.A 56 [3] (.A 103 [3] (.K [13] 0 3 .T (.A 112 [] .T))))))))) (.A 24 [3] (.A 31 [3] (.K [] 0 5 (.A 43 [] (.K [11] 0 2 (.A 61 [5] (.K [31] 0 1 (.A 124 [3,5,11] .T) (.A 88 [3,5] (.A 127 [3] (.K [] 0 7 .T (.A 176 [2,3] .T)))))) (.A 61 [5] (.K [31] 0 1 (.A 124 [2,3,11] .T) (.A 64 [3] (.A 127 [2,3] (.K [] 0 7 .T (.A 128 [] .T)))))))) (.A 43 [] (.K [11] 0 2 (.A 88 [3,5] .T) (.A 48 [] (.A 96 [2,3,5] .T))))))))) (.A 13 [] (.K [7] 0 1 (.A 23 [3] (.K [3] 0 3 (.A 31 [5] (.K [] 0 5 (.A 61 [3] (.K [31] 0 1 (.A 103 [3,7] (.K [13] 0 3 (.A 127 [11] (.K [] 0 7 (.A 256 [2,3,5,11] .T) (.A 208 [2,3,5] .T))) (.A 124 [11] (.A 127 [] (.K [] 0 7 (.A 256 [2,3,11] .T) (.A 248 [2,3] .T)))))) (.A 64 [3] (.A 103 [7] (.K [13] 0 3 (.A 127 [3] (.K [] 0 7 .T (.A 208 [2,3,5] .T))) (.A 127 [3] (.K [] 0 7 .T (.A 128 [] .T)))))))) (.A 48 [3] (.A 96 [3,7] .T)))) (.A 28 [5] (.A 31 [] (.K [] 0 5 (.A 47 [2] (.K [3] 0 4 (.A 61 [3] (.K [31] 0 1 (.A 103 [3] (.K [13] 0 3 .T (.A 124 [11] .T))) (.A 96 [3] .T))) (.A 61 [3] (.K [31] 0 1 (.A 103 [3,5,7] (.K [13] 0 3 .T (.A 124 [11] .T))) (.A 64 [3] (.A 103 [2,5,7] (.K [13] 0 3 .T (.A 127 [3] (.K [] 0 7 .T (.A 128 [] .T)))))))))) (.A 47 [2] (.K [3] 0 4 (.A 96 [3] .T) (.A 56 [3] (.A 103 [3,5,7] (.K [13] 0 3 .T (.A 112 [] .T))))))))))) (.A 16 [3] (.A 23 [2] (.K [3] 0 3 (.A 31 [3] (.K [] 0 5 (.A 61 [3,5] (.K [31] 0 1 (.A 124 [3,7,11] .T) (.A 64 [3] .T))) (.A 48 [3] (.A 96 [3,5,7] .T)))) (.A 31 [3] (.K [] 0 5 (.A 41 [] (.K [3,7] 0 1 (.A 61 [] (.K [31] 0 1 .T (.A 84 [3] .T))) (.A 47 [] (.K [3] 0 4 (.A 61 [5] (.K [31] 0 1 .T (.A 96 [3] .T))) (.A 61 [5] (.K [31] 0 1 .T (.A 64 [3] .T))))))) (.A 32 [] (.A 41 [] (.K [3,7] 0 1 .T (.A 47 [] (.K [3] 0 4 .T (.A 64 [3,5] .T))))))))))))))) (.A 8 [] (.A 11 [] (.K [3] 0 2 (.A 24 [3] (.A 31 [] (.K [] 0 5 .T (.A 43 [] (.K [11] 0 2 .T (.A 48 [] .T)))))) (.A 16 [3] (.A 23 [] (.K [3] 0 3 .T (.A 31 [] (.K [] 0 5 .T (.A 32 [] .T))))))))))))) (.A 6 [] (.A 7 [] (.K [] 0 3 (.A 13 [] (.K [7] 0 1 (.A 28 [3,5] .T) (.A 16 [3] .T))) (.A 12 [] .T))))))

theorem cert_c139e2_ok : run Pc139e2 cert_c139e2 = true := by decide +kernel

end Row6

namespace Row6

open ThmA (rho)

def ABoundLocal (z e A : ℕ) : Prop :=
  ∀ n a m : ℕ, ThmA.IsUnitaryPerfect n → n = 2 ^ a * z ^ e * m → Odd m →
    Squarefree m → ¬ z ∣ m → a ≤ A

theorem abound_of_run {z e A : ℕ} (hz : z.Prime) (hz2 : z ≠ 2) (he : 1 ≤ e) (cert : Cert)
    (hok : run ⟨z, e, 2 ^ A⟩ cert = true) : ABoundLocal z e A := by
  intro n a m hperf hn hodd hsq hzm
  have hsig := ThmA.sigmaStar_of_perfect hperf
  have hm : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hsq
  have hQ : ∀ p ∈ m.primeFactors, p.Prime ∧ p ≠ 2 := by
    intro p hp
    refine ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
    intro h2
    have hd := Nat.dvd_of_mem_primeFactors hp
    rw [h2] at hd
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hd)
  have hzQ : z ∉ m.primeFactors := fun h => hzm (Nat.dvd_of_mem_primeFactors h)
  have hmpos : 0 < m := hodd.pos
  have hsm : ThmA.sigmaStar m = ∏ p ∈ m.primeFactors, (p + 1) := by
    have := ThmA.sigmaStar_prod m.primeFactors (fun p hp => (hQ p hp).1)
    rw [hm] at this
    exact this
  have hsz : ThmA.sigmaStar (z ^ e) = z ^ e + 1 := UPN.sigmaStar_prime_pow hz he
  have hs2 : ThmA.sigmaStar (2 ^ a) = Classify.cA a := by
    unfold Classify.cA
    split_ifs with ha
    · rw [ha, pow_zero]
      exact ThmA.sigmaStar_one
    · exact ThmA.sigmaStar_two_pow (by omega)
  have hzpos : 0 < z ^ e := pow_pos hz.pos e
  have hzm' : Nat.Coprime (z ^ e) m :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hz).2 hzm)
  have hoddzm : Odd (z ^ e * m) := ((hz.odd_of_ne_two hz2).pow).mul hodd
  have h2c : Nat.Coprime (2 ^ a) (z ^ e * m) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hoddzm)
  have hn' : n = 2 ^ a * (z ^ e * m) := by rw [hn, mul_assoc]
  rw [hn', ThmA.sigmaStar_mul h2c (by positivity) (Nat.mul_pos hzpos hmpos),
    ThmA.sigmaStar_mul hzm' hzpos hmpos, hs2, hsz, hsm] at hsig
  have hE : Classify.cA a * ((z ^ e + 1) * ∏ p ∈ m.primeFactors, (p + 1))
      = 2 ^ (a + 1) * (z ^ e * ∏ p ∈ m.primeFactors, p) := by
    rw [hm, hsig, pow_succ]
    ring
  have hKC : KConf z e m.primeFactors := by
    refine ⟨fun p hp => ⟨(hQ p hp).1, (hQ p hp).2, fun hpz => hzQ (hpz ▸ hp)⟩, a + 1, ?_⟩
    rw [← hE]
    exact dvd_mul_left _ _
  have hG := run_sound ⟨z, e, 2 ^ A⟩ hz hz2 (by positivity) cert hok _ hKC
  -- `ρK = 2^(a+1) / cA a`
  have hpos : ∀ p ∈ m.primeFactors, 0 < p := fun p hp => (hQ p hp).1.pos
  have hP0 : (0 : ℚ) < ((∏ p ∈ m.primeFactors, p : ℕ) : ℚ) := by exact_mod_cast Finset.prod_pos hpos
  have hz0 : (0 : ℚ) < (z : ℚ) ^ e := by have := hz.pos; positivity
  have hcA : (0 : ℚ) < (Classify.cA a : ℚ) := by
    unfold Classify.cA; split_ifs <;> positivity
  have hrho : rhoK z e m.primeFactors * (Classify.cA a : ℚ) = 2 ^ (a + 1) := by
    unfold rhoK
    rw [ThmA.rho_eq_div _ hpos]
    have hEq : (Classify.cA a : ℚ) * (((z : ℚ) ^ e + 1) * ((∏ p ∈ m.primeFactors, (p + 1) : ℕ) : ℚ))
        = 2 ^ (a + 1) * ((z : ℚ) ^ e * ((∏ p ∈ m.primeFactors, p : ℕ) : ℚ)) := by exact_mod_cast hE
    field_simp
    linarith [hEq]
  by_cases ha : a = 0
  · exfalso
    have hc1 : (Classify.cA a : ℚ) = 1 := by unfold Classify.cA; rw [if_pos ha]; norm_num
    rw [hc1, mul_one, ha] at hrho
    have hN : (0 : ℚ) < 1 / (2 : ℚ) ^ A := by positivity
    rcases hG with h1 | h1
    · push_cast at h1; norm_num at hrho; linarith
    · norm_num at hrho; linarith
  · have hc1 : (Classify.cA a : ℚ) = 2 ^ a + 1 := by unfold Classify.cA; rw [if_neg ha]; push_cast; ring
    rw [hc1] at hrho
    have hx : (0 : ℚ) < 2 ^ a := by positivity
    rcases hG with h1 | h1
    · push_cast at h1
      -- `2^(a+1)/(2^a+1) ≤ 2 - 1/2^A`  ⇒  `2^a + 1 ≤ 2^(A+1)`
      by_contra hcon
      push_neg at hcon
      have hpow : (2 : ℚ) ^ (A + 1) ≤ 2 ^ a := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (show A + 1 ≤ a by omega)
      have hA : (0 : ℚ) < 2 ^ A := by positivity
      have e1 : rhoK z e m.primeFactors = 2 ^ (a + 1) / (2 ^ a + 1) := by
        rw [eq_div_iff (by positivity)]; exact hrho
      rw [e1, div_le_iff₀ (by positivity)] at h1
      have h2 : (2 : ℚ) ^ (a + 1) = 2 * 2 ^ a := by ring
      have h3 : (2 : ℚ) ^ (A + 1) = 2 * 2 ^ A := by ring
      rw [h2] at h1
      rw [h3] at hpow
      have h4 : (2 - 1 / (2 : ℚ) ^ A) * (2 ^ a + 1) = 2 * 2 ^ a + 2 - (2 ^ a + 1) / 2 ^ A := by
        field_simp
      rw [h4] at h1
      have h5 : (2 ^ a + 1) / (2 : ℚ) ^ A ≤ 2 := by linarith
      rw [div_le_iff₀ hA] at h5
      linarith
    · exfalso
      have e1 : rhoK z e m.primeFactors = 2 ^ (a + 1) / (2 ^ a + 1) := by
        rw [eq_div_iff (by positivity)]; exact hrho
      rw [e1, gt_iff_lt, lt_div_iff₀ (by positivity)] at h1
      have h2 : (2 : ℚ) ^ (a + 1) = 2 * 2 ^ a := by ring
      rw [h2] at h1
      linarith

theorem abound_139_2_local : ABoundLocal 139 2 40 :=
  abound_of_run (by norm_num) (by norm_num) (by norm_num) cert_c139e2 cert_c139e2_ok

#print axioms abound_139_2_local

end Row6

/-- Finiteness from an `ABound`: UPNs of the form `2^a * z^e * m` with
`m` odd squarefree, `z ∤ m`, are finite in number (given `a ≤ A`).
Every prime divisor `p` of `m` is `≤ cA a * (z^e + 1)`: otherwise the
largest prime divisor `M` of `m` (which exceeds `p`) divides
`cA a * (z^e + 1) * ∏ (q+1)`, hence `cA a * (z^e + 1)` or some `q + 1`
with `q < M` — the latter forces `M = q + 1`, impossible by parity. -/
theorem finite_of_abound {z e A : ℕ} (hz : z.Prime) (hz2 : z ≠ 2) (he : 1 ≤ e)
    (hAB : Row6.ABoundLocal z e A) :
    {n : ℕ | ThmA.IsUnitaryPerfect n ∧ ∃ a m : ℕ,
      n = 2 ^ a * z ^ e * m ∧ Odd m ∧ Squarefree m ∧ ¬ z ∣ m}.Finite := by
  set C1max := (2 ^ A + 1) * (z ^ e + 1) with hC1max
  set PB := ∏ q ∈ (Finset.range (C1max + 1)).filter (fun q => q.Prime ∧ q ≠ 2), q with hPB
  apply Set.Finite.subset (s := ↑(Finset.range (2 ^ A * z ^ e * PB + 1)))
    (Finset.finite_toSet _)
  rintro n ⟨hperf, a, m, hn, hodd, hsq, hzm⟩
  have haA : a ≤ A := hAB n a m hperf hn hodd hsq hzm
  have hm : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hsq
  have hQ : ∀ p ∈ m.primeFactors, p.Prime ∧ p ≠ 2 := by
    intro p hp
    refine ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
    intro h2
    have hd := Nat.dvd_of_mem_primeFactors hp
    rw [h2] at hd
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hd)
  have hmpos : 0 < m := hodd.pos
  have hsm : ThmA.sigmaStar m = ∏ p ∈ m.primeFactors, (p + 1) := by
    have := ThmA.sigmaStar_prod m.primeFactors (fun p hp => (hQ p hp).1)
    rw [hm] at this
    exact this
  have hsz : ThmA.sigmaStar (z ^ e) = z ^ e + 1 := UPN.sigmaStar_prime_pow hz he
  have hs2 : ThmA.sigmaStar (2 ^ a) = Classify.cA a := by
    unfold Classify.cA
    split_ifs with ha
    · rw [ha, pow_zero]
      exact ThmA.sigmaStar_one
    · exact ThmA.sigmaStar_two_pow (by omega)
  have hzpos : 0 < z ^ e := pow_pos hz.pos e
  have hzm' : Nat.Coprime (z ^ e) m :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hz).2 hzm)
  have hoddzm : Odd (z ^ e * m) := ((hz.odd_of_ne_two hz2).pow).mul hodd
  have h2c : Nat.Coprime (2 ^ a) (z ^ e * m) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hoddzm)
  have hn' : n = 2 ^ a * (z ^ e * m) := by rw [hn, mul_assoc]
  have hsig := ThmA.sigmaStar_of_perfect hperf
  rw [hn', ThmA.sigmaStar_mul h2c (by positivity) (Nat.mul_pos hzpos hmpos),
    ThmA.sigmaStar_mul hzm' hzpos hmpos, hs2, hsz, hsm] at hsig
  have hE : Classify.cA a * ((z ^ e + 1) * ∏ p ∈ m.primeFactors, (p + 1))
      = 2 ^ (a + 1) * (z ^ e * ∏ p ∈ m.primeFactors, p) := by
    rw [hm, hsig, pow_succ]
    ring
  have hcA_le : Classify.cA a ≤ 2 ^ A + 1 := by
    unfold Classify.cA
    split_ifs with ha
    · exact Nat.le_add_left 1 _
    · have : 2 ^ a ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) haA
      omega
  set C1 := Classify.cA a * (z ^ e + 1) with hC1
  have hC1le : C1 ≤ C1max := Nat.mul_le_mul hcA_le le_rfl
  have hC1pos : 0 < C1 := by
    rw [hC1]
    have : 0 < Classify.cA a := by
      unfold Classify.cA
      split_ifs <;> positivity
    positivity
  -- every prime factor of m is ≤ C1
  have hprime_bound : ∀ p ∈ m.primeFactors, p ≤ C1 := by
    intro p hp
    by_contra hgt
    push_neg at hgt
    set M := m.primeFactors.max' ⟨p, hp⟩ with hMdef
    have hMmem : M ∈ m.primeFactors := Finset.max'_mem _ _
    have hMmax : ∀ q ∈ m.primeFactors, q ≤ M := fun q hq => Finset.le_max' _ _ hq
    have hMprime : M.Prime := (hQ M hMmem).1
    have hMne2 : M ≠ 2 := (hQ M hMmem).2
    have hMge : p ≤ M := hMmax p hp
    have hMdvd : M ∣ C1 * ∏ q ∈ m.primeFactors, (q + 1) := by
      have h1 : M ∣ 2 ^ (a + 1) * (z ^ e * ∏ q ∈ m.primeFactors, q) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hMmem) _) _
      have h2 : C1 * ∏ q ∈ m.primeFactors, (q + 1)
          = Classify.cA a * ((z ^ e + 1) * ∏ q ∈ m.primeFactors, (q + 1)) := by
        rw [hC1]; ring
      rw [h2, hE]
      exact h1
    rcases (Nat.Prime.dvd_mul hMprime).1 hMdvd with hM1 | hM2
    · have : M ≤ C1 := Nat.le_of_dvd hC1pos hM1
      omega
    · -- M prime divides a finite product, so divides some factor q+1
      obtain ⟨q, hqmem, hqdvd⟩ := (Prime.dvd_finsetProd_iff hMprime.prime (fun q => q + 1)).1 hM2
      have hqM : q ≤ M := hMmax q hqmem
      have hqne : q ≠ M := by
        rintro rfl
        obtain ⟨t, ht⟩ := hqdvd
        have h2le := hMprime.two_le
        have ht1 : t = 1 := by
          by_contra hne
          have htpos : 0 < t := by
            by_contra h0
            push_neg at h0
            interval_cases t
            simp at ht
          have ht2 : 2 ≤ t := by omega
          have hge : M * 2 ≤ M * t := Nat.mul_le_mul_left M ht2
          omega
        rw [ht1, mul_one] at ht
        omega
      have hqlt : q < M := lt_of_le_of_ne hqM hqne
      have hle : M ≤ q + 1 := Nat.le_of_dvd (by omega) hqdvd
      have hqodd : Odd q := (hQ q hqmem).1.odd_of_ne_two (hQ q hqmem).2
      have hMeq : M = q + 1 := by omega
      have hModd : Odd M := hMprime.odd_of_ne_two hMne2
      obtain ⟨k1, hk1⟩ := hModd
      obtain ⟨k2, hk2⟩ := hqodd
      omega
  -- hence m ≤ PB
  have hm_le : m ≤ PB := by
    rw [← hm, hPB]
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro q hq
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_range.2 ?_, (hQ q hq).1, (hQ q hq).2⟩
      have h1 := hprime_bound q hq
      omega
    · intro q hq _
      exact (Finset.mem_filter.1 hq).2.1.pos
  have hnle : n ≤ 2 ^ A * z ^ e * PB := by
    rw [hn]
    have h1 : 2 ^ a * z ^ e ≤ 2 ^ A * z ^ e :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) haA)
    exact Nat.mul_le_mul h1 hm_le
  rw [Finset.mem_coe, Finset.mem_range]
  omega

#print axioms finite_of_abound

/-- Conversion: the H1-style set for a fixed prime `z` (unique repeated
odd prime `z` with factorization exactly 2) is finite, given an
`ABoundLocal z 2 A`. -/
theorem finite_h1_fixed {z A : ℕ} (hz : z.Prime) (hz2 : z ≠ 2)
    (hAB : Row6.ABoundLocal z 2 A) :
    {n : ℕ | ThmA.IsUnitaryPerfect n ∧
      (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) ∧
        n.factorization z = 2}.Finite := by
  apply Set.Finite.subset (finite_of_abound hz hz2 (by norm_num) hAB)
  rintro n ⟨hperf, honly, hfact⟩
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hn0' : 0 < n := hperf.2
  have h2dvd : 2 ^ (n.factorization 2) ∣ n :=
    (by norm_num : Nat.Prime 2).pow_dvd_iff_le_factorization hn0 |>.2 le_rfl
  have hzpdvd : z ^ 2 ∣ n :=
    (hz.pow_dvd_iff_le_factorization hn0).2 hfact.ge
  have hcop : Nat.Coprime (2 ^ (n.factorization 2)) (z ^ 2) := by
    apply Nat.Coprime.pow
    exact (Nat.coprime_primes (by norm_num) hz).2 hz2.symm
  have hprod : 2 ^ (n.factorization 2) * z ^ 2 ∣ n :=
    hcop.mul_dvd_of_dvd_of_dvd h2dvd hzpdvd
  set m := n / (2 ^ (n.factorization 2) * z ^ 2) with hmdef
  have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn0' hprod) (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos hz.pos 2))
  have hfm : m.factorization =
      n.factorization - (2 ^ (n.factorization 2) * z ^ 2).factorization :=
    Nat.factorization_div hprod
  have hfactm : ∀ p : ℕ, m.factorization p =
      n.factorization p - (2 ^ (n.factorization 2) * z ^ 2).factorization p := by
    intro p
    rw [hfm]
    rfl
  have hfact2pow : ∀ p : ℕ, (2 ^ (n.factorization 2) * z ^ 2).factorization p =
      (2 ^ (n.factorization 2)).factorization p + (z ^ 2).factorization p := by
    intro p
    rw [Nat.factorization_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hz.ne_zero), Finsupp.add_apply]
  have hzfact2 : (z ^ 2).factorization 2 = 0 := by
    rw [Nat.factorization_pow]
    simp [hz.factorization, hz2]
  have h2fact2 : (2 ^ (n.factorization 2)).factorization 2 = n.factorization 2 := by
    rw [Nat.factorization_pow]
    simp [(by norm_num : Nat.Prime 2).factorization]
  refine ⟨hperf, n.factorization 2, m, ?_, ?_, ?_, ?_⟩
  · exact (Nat.mul_div_cancel' hprod).symm
  · -- Odd m
    have h0 : m.factorization 2 = 0 := by
      rw [hfactm 2, hfact2pow 2, h2fact2, hzfact2, add_zero, Nat.sub_self]
    by_contra hodd
    have hEven : Even m := Nat.not_odd_iff_even.1 hodd
    have h2dvd1 : 2 ^ 1 ∣ m := by
      rw [pow_one]
      exact even_iff_two_dvd.1 hEven
    have hge := ((by norm_num : Nat.Prime 2).pow_dvd_iff_le_factorization
      hmpos.ne').1 h2dvd1
    omega
  · -- Squarefree m
    apply (Nat.squarefree_iff_factorization_le_one hmpos.ne').2
    intro p
    rw [hfactm p, hfact2pow p]
    by_cases hp2 : p = 2
    · subst hp2
      rw [h2fact2, hzfact2, add_zero, Nat.sub_self]
      exact Nat.zero_le 1
    · by_cases hpz : p = z
      · rw [hpz]
        have hza : (2 ^ (n.factorization 2)).factorization z = 0 := by
          rw [Nat.factorization_pow]
          simp [(by norm_num : Nat.Prime 2).factorization, hz2]
        have hzz : (z ^ 2).factorization z = 2 := by
          rw [Nat.factorization_pow]
          simp [hz.factorization]
        rw [hza, hzz, hfact]
        simp
      · have hple : n.factorization p ≤ 1 := by
          by_contra hcon
          push_neg at hcon
          have hpprime : p.Prime := by
            by_contra hnot
            have h0 : n.factorization p = 0 := by
              rw [Nat.factorization_eq_zero_iff]
              exact Or.inl hnot
            omega
          have hpdvd : p ^ 2 ∣ n :=
            (hpprime.pow_dvd_iff_le_factorization hn0).2 hcon
          have hcontra := (honly p).1 ⟨hpprime, hp2, hpdvd⟩
          exact hpz hcontra
        omega
  · -- ¬ z ∣ m
    intro hzdvd
    have h1 : z ^ 1 ∣ m := by rwa [pow_one]
    have hge := (hz.pow_dvd_iff_le_factorization hmpos.ne').1 h1
    rw [hfactm z, hfact2pow z] at hge
    have hza : (2 ^ (n.factorization 2)).factorization z = 0 := by
      rw [Nat.factorization_pow]
      simp [(by norm_num : Nat.Prime 2).factorization, hz2]
    have hzz : (z ^ 2).factorization z = 2 := by
      rw [Nat.factorization_pow]
      simp [hz.factorization]
    rw [hza, hzz, hfact] at hge
    simp at hge

#print axioms finite_h1_fixed
