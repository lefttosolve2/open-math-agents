import OMAReductions.R_arxiv_1906_02538_R1
import Mathlib

/-!
# The small-prime rows of Hejda–Kala's table

This file proves the 17 listed universality statements at p = 2, 3, 5
in Hejda and Kala, arXiv:1906.02538, Conjecture 3. These cases were
established previously. See Pehlivan and Williams, Integers 18 (2018), A20.

The declarations in HejdaKala.Kitamura are adapted from
Submission/ConwayFifteen.lean in KitaKen1/lean-eval-conway-schneeberger-fifteen,
revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c.
Copyright 2026 Kenta Kitamura. Licensed under Apache-2.0.
https://github.com/KitaKen1/lean-eval-conway-schneeberger-fifteen/blob/4fafb6bb0d8fb1129b11e348b7ede02330da8b5c/NOTICE

The adaptation selects and renames the required developments. The remaining
proof gives the mod-three transfers and extends both auxiliary-prime
constructions to squarefree even inputs 2v by selecting at 7v.
-/

namespace HejdaKala.Kitamura
open Matrix
private lemma pair_half (c d : ℤ) (h : Even (c + d)) :
    ∃ u v : ℤ, 2 * u ^ 2 + 2 * v ^ 2 = c ^ 2 + d ^ 2 := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, c - e, ?_⟩
  have hd : d = e + e - c := by linarith
  subst hd
  ring

namespace ThreeSquares

/-- Nearest-multiple approximation: for `d > 0` every integer `p` admits `a`
with `|2(p − d·a)| ≤ d`. -/
private lemma exists_near (d p : ℤ) (hd : 0 < d) :
    ∃ a : ℤ, (2 * (p - d * a)) ^ 2 ≤ d ^ 2 := by
  refine ⟨(2 * p + d) / (2 * d), ?_⟩
  have h2d : (0 : ℤ) < 2 * d := by linarith
  have hdef := Int.emod_def (2 * p + d) (2 * d)
  have hmod0 : 0 ≤ (2 * p + d) % (2 * d) := Int.emod_nonneg _ (by linarith)
  have hmodlt : (2 * p + d) % (2 * d) < 2 * d := Int.emod_lt_of_pos _ h2d
  nlinarith [hdef, hmod0, hmodlt]

private lemma sq_pos_of_ne {x y : ℤ} (h : x ≠ y) : 0 < (x - y) ^ 2 := by
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr h) with h' | h' <;> nlinarith

/-- **Aubry–Davenport–Cassels descent** for sums of three squares. -/
theorem descent (n : ℤ) : ∀ d : ℕ, 0 < d → ∀ p q r : ℤ,
    p ^ 2 + q ^ 2 + r ^ 2 = n * (d : ℤ) ^ 2 →
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = n := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IH =>
    intro hd p q r hpqr
    by_cases hd1 : d = 1
    · subst hd1
      exact ⟨p, q, r, by push_cast at hpqr; linarith⟩
    have hDpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
    have hDne : ((d : ℤ)) ≠ 0 := hDpos.ne'
    -- nearest lattice point `(a, b, c)` to `(p/d, q/d, r/d)`
    obtain ⟨a, hna⟩ := exists_near (d : ℤ) p hDpos
    obtain ⟨b, hnb⟩ := exists_near (d : ℤ) q hDpos
    obtain ⟨c, hnc⟩ := exists_near (d : ℤ) r hDpos
    by_cases hPA : p = (d : ℤ) * a ∧ q = (d : ℤ) * b ∧ r = (d : ℤ) * c
    · -- the rational point is integral
      obtain ⟨h1, h2, h3⟩ := hPA
      subst h1; subst h2; subst h3
      refine ⟨a, b, c, mul_left_cancel₀ (pow_ne_zero 2 hDne) ?_⟩
      linear_combination hpqr
    · -- genuine descent step
      obtain ⟨u, hA⟩ : ∃ u : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = n + u :=
        ⟨a ^ 2 + b ^ 2 + c ^ 2 - n, by ring⟩
      obtain ⟨e, he⟩ : ∃ e : ℤ,
          (p - (d : ℤ) * a) ^ 2 + (q - (d : ℤ) * b) ^ 2 + (r - (d : ℤ) * c) ^ 2
            = (d : ℤ) * e :=
        ⟨2 * n * (d : ℤ) - 2 * (p * a + q * b + r * c) + (d : ℤ) * u, by
          linear_combination hpqr + ((d : ℤ) ^ 2) * hA⟩
      -- the residual is nonzero …
      have hpos : 0 < (p - (d : ℤ) * a) ^ 2 + (q - (d : ℤ) * b) ^ 2
          + (r - (d : ℤ) * c) ^ 2 := by
        rcases not_and_or.mp hPA with h | hbc
        · nlinarith [sq_pos_of_ne h, sq_nonneg (q - (d : ℤ) * b),
            sq_nonneg (r - (d : ℤ) * c)]
        · rcases not_and_or.mp hbc with h | h
          · nlinarith [sq_pos_of_ne h, sq_nonneg (p - (d : ℤ) * a),
              sq_nonneg (r - (d : ℤ) * c)]
          · nlinarith [sq_pos_of_ne h, sq_nonneg (p - (d : ℤ) * a),
              sq_nonneg (q - (d : ℤ) * b)]
      rw [he] at hpos
      have he_pos : 0 < e := by nlinarith [hpos, hDpos]
      -- … and small: `4·d·e ≤ 3·d²`, hence `e < d`
      have h4 : 4 * ((d : ℤ) * e) ≤ 3 * (d : ℤ) ^ 2 := by
        rw [← he]; nlinarith [hna, hnb, hnc]
      have helt : e < (d : ℤ) := by
        nlinarith [h4, hDpos, mul_pos hDpos hDpos]
      -- the reflected point solves the equation with denominator `e`
      have hR : 2 * (p * a + q * b + r * c)
          = 2 * n * (d : ℤ) + (d : ℤ) * u - e := by
        refine mul_left_cancel₀ hDne ?_
        linear_combination (-1 : ℤ) * he + hpqr + ((d : ℤ) ^ 2) * hA
      obtain ⟨A, B, C, hfin⟩ :=
        IH e.toNat (by omega) (by omega)
          (u * p + (e - u * (d : ℤ)) * a)
          (u * q + (e - u * (d : ℤ)) * b)
          (u * r + (e - u * (d : ℤ)) * c)
          (by
            rw [Int.toNat_of_nonneg he_pos.le]
            linear_combination (u ^ 2) * hpqr + ((e - u * (d : ℤ)) ^ 2) * hA
              + (u * (e - u * (d : ℤ))) * hR)
      exact ⟨A, B, C, hfin⟩

/-- Davenport–Cassels, denominator-cleared form: a sum of three rational
squares with integer value is a sum of three integer squares. -/
theorem sum_three_squares_of_mul_sq (n : ℤ) (d : ℕ) (hd : 0 < d)
    (p q r : ℤ) (h : p ^ 2 + q ^ 2 + r ^ 2 = n * (d : ℤ) ^ 2) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = n :=
  descent n d hd p q r h

/-! ### §8  Three squares: necessity, and reduction of sufficiency
to the squarefree core

`4^a (8b+7)` is never a sum of three squares (mod-8 obstruction plus descent
by 4).  Conversely, sufficiency reduces — by stripping powers of 4 and square
factors — to the **core case**: `n` squarefree with
`n % 8 ∈ {1, 2, 3, 5, 6}`.  The core (Ankeny's geometry-of-numbers argument)
is taken as an explicit hypothesis `core` for now, so this file stays
sorry-free while the interface is pinned down. -/

/-- `n` is a sum of three integer squares. -/
def IsSum3Sq (n : ℤ) : Prop := ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n

theorem IsSum3Sq.mul_sq {n : ℤ} (k : ℤ) (h : IsSum3Sq n) :
    IsSum3Sq (k ^ 2 * n) := by
  obtain ⟨x, y, z, hxyz⟩ := h
  exact ⟨k * x, k * y, k * z, by linear_combination (k ^ 2) * hxyz⟩

/-- Numbers `≡ 7 (mod 8)` are not sums of three squares. -/
theorem not_isSum3Sq_of_mod8 {n : ℤ} (hn : n % 8 = 7) : ¬ IsSum3Sq n := by
  rintro ⟨x, y, z, h⟩
  obtain ⟨k, hk⟩ : ∃ k, n = 8 * k + 7 := ⟨n / 8, by omega⟩
  subst hk
  have hdec : ∀ a b c : ZMod 8, a ^ 2 + b ^ 2 + c ^ 2 ≠ 7 := by decide
  have hmod : ((x : ZMod 8)) ^ 2 + ((y : ZMod 8)) ^ 2 + ((z : ZMod 8)) ^ 2
      = 8 * (k : ZMod 8) + 7 := by
    have hcast := congrArg (fun t : ℤ => (t : ZMod 8)) h
    push_cast at hcast
    exact hcast
  have h8 : (8 : ZMod 8) = 0 := by decide
  rw [h8, zero_mul, zero_add] at hmod
  exact hdec _ _ _ hmod

private lemma no_4k1 (t m : ℤ) (h : 4 * t + 1 = 4 * m) : False := by omega
private lemma no_4k2 (t m : ℤ) (h : 4 * t + 2 = 4 * m) : False := by omega
private lemma no_4k3 (t m : ℤ) (h : 4 * t + 3 = 4 * m) : False := by omega

/-- If a sum of three squares is divisible by 4, all three are even. -/
private lemma even_of_sum_sq_four_mul {x y z m : ℤ}
    (h : x ^ 2 + y ^ 2 + z ^ 2 = 4 * m) : Even x ∧ Even y ∧ Even z := by
  rcases Int.even_or_odd x with hx | hx <;>
    rcases Int.even_or_odd y with hy | hy <;>
      rcases Int.even_or_odd z with hz | hz
  · exact ⟨hx, hy, hz⟩
  · obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; obtain ⟨c, rfl⟩ := hz
    exact (no_4k1 (a ^ 2 + b ^ 2 + c ^ 2 + c) m (by linear_combination h)).elim
  · obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; obtain ⟨c, rfl⟩ := hz
    exact (no_4k1 (a ^ 2 + b ^ 2 + b + c ^ 2) m (by linear_combination h)).elim
  · obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; obtain ⟨c, rfl⟩ := hz
    exact (no_4k2 (a ^ 2 + b ^ 2 + b + c ^ 2 + c) m (by linear_combination h)).elim
  · obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; obtain ⟨c, rfl⟩ := hz
    exact (no_4k1 (a ^ 2 + a + b ^ 2 + c ^ 2) m (by linear_combination h)).elim
  · obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; obtain ⟨c, rfl⟩ := hz
    exact (no_4k2 (a ^ 2 + a + b ^ 2 + c ^ 2 + c) m (by linear_combination h)).elim
  · obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; obtain ⟨c, rfl⟩ := hz
    exact (no_4k2 (a ^ 2 + a + b ^ 2 + b + c ^ 2) m (by linear_combination h)).elim
  · obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; obtain ⟨c, rfl⟩ := hz
    exact (no_4k3 (a ^ 2 + a + b ^ 2 + b + c ^ 2 + c) m
      (by linear_combination h)).elim

/-- Descent by 4 for sums of three squares. -/
theorem isSum3Sq_of_four_mul {n : ℤ} (h : IsSum3Sq (4 * n)) : IsSum3Sq n := by
  obtain ⟨x, y, z, hxyz⟩ := h
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩ := even_of_sum_sq_four_mul hxyz
  refine ⟨a, b, c, mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) ?_⟩
  linear_combination hxyz

/-- **Necessity**: `4^a (8b+7)` is never a sum of three squares. -/
theorem not_isSum3Sq_form (a b : ℕ) :
    ¬ IsSum3Sq ((4 : ℤ) ^ a * (8 * (b : ℤ) + 7)) := by
  induction a with
  | zero =>
    intro h
    refine not_isSum3Sq_of_mod8 (n := (4 : ℤ) ^ 0 * (8 * (b : ℤ) + 7)) ?_ h
    have hb : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg b
    rw [pow_zero, one_mul]
    omega
  | succ k IH =>
    intro h
    apply IH
    have hrw : (4 : ℤ) ^ (k + 1) * (8 * (b : ℤ) + 7)
        = 4 * ((4 : ℤ) ^ k * (8 * (b : ℤ) + 7)) := by ring
    rw [hrw] at h
    exact isSum3Sq_of_four_mul h

/-- Odd squares are `≡ 1 (mod 8)`. -/
private lemma odd_sq_mod8 {k : ℕ} (hk : ¬ 2 ∣ k) : k ^ 2 % 8 = 1 := by
  obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, j * (j + 1) = 2 * t := (Nat.even_mul_succ_self j).exists_two_nsmul _
  have : k ^ 2 = 8 * t + 1 := by subst hj; ring_nf; nlinarith [ht]
  omega

/-- **Sufficiency, reduced to the squarefree core.**  Given the core case
(squarefree `m` with admissible residue mod 8 — Ankeny's theorem, to be
proven), every positive integer avoiding `4^a (8b+7)` is a sum of three
squares. -/
theorem isSum3Sq_of_core
    (core : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) →
      IsSum3Sq (m : ℤ)) :
    ∀ n : ℕ, 0 < n → (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) →
      IsSum3Sq (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn hform
    by_cases h4 : 4 ∣ n
    · obtain ⟨m, rfl⟩ := h4
      have hm : IsSum3Sq (m : ℤ) :=
        IH m (by omega) (by omega)
          (fun a b hab => hform (a + 1) b (by rw [hab]; ring))
      obtain ⟨x, y, z, hxyz⟩ := hm
      exact ⟨2 * x, 2 * y, 2 * z, by push_cast; linear_combination (4 : ℤ) * hxyz⟩
    · by_cases h8 : n % 8 = 7
      · exact absurd (by omega : n = 4 ^ 0 * (8 * (n / 8) + 7))
          (hform 0 (n / 8))
      · -- strip the square part
        obtain ⟨m, k, hmk, hsf⟩ := Nat.sq_mul_squarefree n
        have hk2 : ¬ 2 ∣ k := by
          intro ⟨j, hj⟩
          exact h4 ⟨j ^ 2 * m, by subst hj; rw [← hmk]; ring⟩
        have hkodd : k ^ 2 % 8 = 1 := odd_sq_mod8 hk2
        have hmmod : m % 8 = n % 8 := by
          have h1 : n % 8 = k ^ 2 % 8 * (m % 8) % 8 := by
            rw [← Nat.mul_mod, hmk]
          rw [hkodd, one_mul] at h1
          omega
        have hcore : IsSum3Sq (m : ℤ) := by
          refine core m hsf ?_
          have hmod4 : ¬ n % 4 = 0 := fun hc => h4 (Nat.dvd_of_mod_eq_zero hc)
          omega
        have := hcore.mul_sq (k : ℤ)
        rwa [show ((k : ℤ)) ^ 2 * (m : ℤ) = ((n : ℕ) : ℤ) by
          rw [← hmk]; push_cast; ring] at this

/-- The full three-squares characterization, conditional on the core. -/
theorem isSum3Sq_iff_of_core
    (core : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) →
      IsSum3Sq (m : ℤ))
    (n : ℕ) (hn : 0 < n) :
    IsSum3Sq (n : ℤ) ↔ ∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7) := by
  constructor
  · intro h a b hab
    refine not_isSum3Sq_form a b ?_
    rwa [show ((4 : ℤ) ^ a * (8 * (b : ℤ) + 7)) = ((n : ℕ) : ℤ) by
      rw [hab]; push_cast; ring]
  · exact isSum3Sq_of_core core n hn

/-! ### §8b  Rational-to-integral interface for Davenport–Cassels -/

/-- A rational representation as a sum of three squares descends to an
integral one (Davenport–Cassels for `x² + y² + z²`). -/
theorem isSum3Sq_of_rat (n : ℤ) (x y z : ℚ)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = (n : ℚ)) : IsSum3Sq n := by
  have hdpos : 0 < x.den * y.den * z.den := by
    have := x.pos; have := y.pos; have := z.pos
    positivity
  have hxden : ((x.den : ℚ)) ≠ 0 := by exact_mod_cast x.den_nz
  have hyden : ((y.den : ℚ)) ≠ 0 := by exact_mod_cast y.den_nz
  have hzden : ((z.den : ℚ)) ≠ 0 := by exact_mod_cast z.den_nz
  have hx := Rat.num_div_den x
  have hy := Rat.num_div_den y
  have hz := Rat.num_div_den z
  rw [div_eq_iff hxden] at hx
  rw [div_eq_iff hyden] at hy
  rw [div_eq_iff hzden] at hz
  have key : ((x.num * (y.den * z.den) : ℤ) : ℚ) ^ 2
      + ((y.num * (x.den * z.den) : ℤ) : ℚ) ^ 2
      + ((z.num * (x.den * y.den) : ℤ) : ℚ) ^ 2
      = (n : ℚ) * ((x.den * y.den * z.den : ℕ) : ℚ) ^ 2 := by
    push_cast
    rw [hx, hy, hz]
    linear_combination
      (((x.den : ℚ)) ^ 2 * ((y.den : ℚ)) ^ 2 * ((z.den : ℚ)) ^ 2) * h
  have key' : (x.num * ((y.den : ℤ) * (z.den : ℤ))) ^ 2
      + (y.num * ((x.den : ℤ) * (z.den : ℤ))) ^ 2
      + (z.num * ((x.den : ℤ) * (y.den : ℤ))) ^ 2
      = n * (((x.den * y.den * z.den : ℕ) : ℤ)) ^ 2 := by
    exact_mod_cast key
  exact sum_three_squares_of_mul_sq n (x.den * y.den * z.den) hdpos _ _ _ key'

end ThreeSquares

namespace Dirichlet

open Finset Function

theorem exists_prime_with_residues (n : ℕ) (hn : Squarefree n)
    (hodd : ¬ 2 ∣ n) (hpos : 0 < n) (c : ZMod 8) (hc : IsUnit c)
    (b : ∀ i : n.primeFactors, ZMod (i : ℕ)) (hb : ∀ i, b i ≠ 0) (N₀ : ℕ) :
    ∃ q : ℕ, q.Prime ∧ N₀ < q ∧ (q : ZMod 8) = c ∧
      ∀ i : n.primeFactors, (q : ZMod (i : ℕ)) = b i := by
  classical
  have hprime : ∀ i : n.primeFactors, Nat.Prime (i : ℕ) := fun i =>
    Nat.prime_of_mem_primeFactors i.2
  set a : n.primeFactors → ℕ := fun i => (i : ℕ) with ha
  have hprod : ∏ i, a i = n := by
    rw [ha]
    calc (∏ i : n.primeFactors, ((i : ℕ) : ℕ))
        = ∏ p ∈ n.primeFactors, p :=
          Finset.prod_coe_sort n.primeFactors (fun p => p)
      _ = n := Nat.prod_primeFactors_of_squarefree hn
  have hcop : Pairwise (Nat.Coprime on a) := by
    intro i j hij
    have hne : (i : ℕ) ≠ (j : ℕ) := fun hc' => hij (Subtype.ext hc')
    exact (Nat.coprime_primes (hprime i) (hprime j)).mpr hne
  have h8P : Nat.Coprime 8 (∏ i, a i) := by
    rw [hprod]
    have h2 : Nat.Coprime 2 n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have := h2.pow_left 3
    norm_num at this
    exact this
  haveI : NeZero (8 * ∏ i, a i) :=
    ⟨by rw [hprod]; exact Nat.mul_ne_zero (by norm_num) hpos.ne'⟩
  set eP := ZMod.prodEquivPi a hcop with heP
  set e2 := ZMod.chineseRemainder h8P with he2
  set β : ZMod (∏ i, a i) := eP.symm b with hβ
  set α : ZMod (8 * ∏ i, a i) := e2.symm (c, β) with hα
  have hunitβ : IsUnit β := by
    refine IsUnit.map eP.symm ?_
    rw [Pi.isUnit_iff]
    intro i
    haveI : Fact (Nat.Prime (i : ℕ)) := ⟨hprime i⟩
    exact isUnit_iff_ne_zero.mpr (hb i)
  have hunitα : IsUnit α := by
    refine IsUnit.map e2.symm ?_
    rw [Prod.isUnit_iff]
    exact ⟨hc, hunitβ⟩
  obtain ⟨q, hqgt, hqp, hqeq⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod hunitα N₀
  refine ⟨q, hqp, hqgt, ?_, ?_⟩
  all_goals
    have hsplit : ((q : ZMod 8), (q : ZMod (∏ i, a i))) = (c, β) := by
      have h1 : e2 ((q : ℕ) : ZMod (8 * ∏ i, a i)) = (c, β) := by
        rw [hqeq, hα, RingEquiv.apply_symm_apply]
      rw [map_natCast] at h1
      rw [← h1, Prod.ext_iff]
      exact ⟨(Prod.fst_natCast q).symm, (Prod.snd_natCast q).symm⟩
  · exact (Prod.mk.injEq _ _ _ _).mp hsplit |>.1
  · intro i
    have hβq : (q : ZMod (∏ i, a i)) = β :=
      (Prod.mk.injEq _ _ _ _).mp hsplit |>.2
    have h2 : eP ((q : ℕ) : ZMod (∏ i, a i)) = b := by
      rw [hβq, hβ, RingEquiv.apply_symm_apply]
    rw [map_natCast] at h2
    have := congrFun h2 i
    simpa using this

end Dirichlet

/-! ## §11  Ankeny's forms: the algebraic core of the three-squares proof

Given the arithmetic data `(q, c, b, h', t)` produced by the prime-selection
step (§12, to come) — with `c·h' = b² + m`, `m ∣ c·t² + 1`, `gcd(c, m) = 1` —
Ankeny's integer forms are

  `R = t(cx + by) + mz`,  `ψ = cx² + 2bxy + h'y²`,  `Q = R² + ψ`.

`Q` is positive definite, `m ∣ Q` on all of `ℤ³`, and the Minkowski point
with `Q < 2m` forces `Q = m`.  Everything here is `ring`-level algebra. -/

namespace Ankeny

/-- Ankeny's linear form `R`. -/
def formR (m c b t x y z : ℤ) : ℤ := t * (c * x + b * y) + m * z

/-- Ankeny's binary form `ψ`. -/
def formPsi (c b h' x y : ℤ) : ℤ := c * x ^ 2 + 2 * b * x * y + h' * y ^ 2

/-- Ankeny's ternary form `Q = R² + ψ`. -/
def formQ (m c b h' t x y z : ℤ) : ℤ :=
  formR m c b t x y z ^ 2 + formPsi c b h' x y

/-- The fundamental identity `c·ψ = (cx + by)² + m·y²`. -/
theorem c_mul_formPsi {m c b h' : ℤ} (hch : c * h' = b ^ 2 + m) (x y : ℤ) :
    c * formPsi c b h' x y = (c * x + b * y) ^ 2 + m * y ^ 2 := by
  unfold formPsi
  linear_combination y ^ 2 * hch

theorem formPsi_nonneg {m c b h' : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) (x y : ℤ) : 0 ≤ formPsi c b h' x y := by
  have h := c_mul_formPsi hch x y
  nlinarith [sq_nonneg (c * x + b * y), sq_nonneg y]

theorem formPsi_pos {m c b h' : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < formPsi c b h' x y := by
  have h := c_mul_formPsi hch x y
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by
      rcases hxy with h' | h'
      · exact h'
      · exact absurd rfl h'
    have hcx : c * x ≠ 0 := mul_ne_zero hc.ne' hx
    have h2 : 0 < (c * x) ^ 2 := by
      rcases lt_or_gt_of_ne hcx with h' | h' <;> nlinarith
    nlinarith [h]
  · have hy2 : 0 < y ^ 2 := by
      rcases lt_or_gt_of_ne hy with h' | h' <;> nlinarith
    nlinarith [h, sq_nonneg (c * x + b * y), mul_pos hm hy2]

theorem formQ_pos {m c b h' t : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) {x y z : ℤ}
    (hxyz : ¬(x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < formQ m c b h' t x y z := by
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    have hz : z ≠ 0 := fun hz => hxyz ⟨rfl, rfl, hz⟩
    have hQ : formQ m c b h' t 0 0 z = (m * z) ^ 2 := by
      unfold formQ formR formPsi
      ring
    rw [hQ]
    have hmz : m * z ≠ 0 := mul_ne_zero hm.ne' hz
    rcases lt_or_gt_of_ne hmz with h' | h' <;> nlinarith
  · have hxy' : x ≠ 0 ∨ y ≠ 0 := by tauto
    have h1 := formPsi_pos hc hm hch hxy'
    have h2 := sq_nonneg (formR m c b t x y z)
    unfold formQ
    linarith

/-- `m` divides every value of `Q`: from `c·Q ≡ (c·t² + 1)(cx + by)² (mod m)`
and `m ∣ c·t² + 1`, then cancel the unit `c`. -/
theorem m_dvd_formQ {m c b h' t : ℤ} (hch : c * h' = b ^ 2 + m)
    (hmt : m ∣ c * t ^ 2 + 1) (hcm : IsCoprime c m) (x y z : ℤ) :
    m ∣ formQ m c b h' t x y z := by
  obtain ⟨k, hk⟩ := hmt
  have hdvd : m ∣ c * formQ m c b h' t x y z := by
    refine ⟨k * (c * x + b * y) ^ 2 + 2 * c * t * (c * x + b * y) * z
      + c * m * z ^ 2 + y ^ 2, ?_⟩
    unfold formQ formR formPsi
    linear_combination ((c * x + b * y) ^ 2) * hk + y ^ 2 * hch
  exact hcm.symm.dvd_of_dvd_mul_left hdvd

/-- Sandwich: a positive multiple of `m` below `2m` equals `m`. -/
theorem eq_of_dvd_of_lt_two_mul {m v : ℤ} (hm : 0 < m) (hv : m ∣ v)
    (h0 : 0 < v) (h2 : v < 2 * m) : v = m := by
  obtain ⟨k, rfl⟩ := hv
  have h1 : 1 ≤ k := by nlinarith
  have hk2 : k < 2 := by nlinarith
  have hk : k = 1 := by omega
  rw [hk, mul_one]

/-- **The value extraction.**  At any nonzero point where `Q < 2m`, in fact
`Q = m`; unfolding, `m = R₁² + ψ(x₁, y₁)` with `ψ(x₁, y₁) ≥ 0`. -/
theorem formQ_eq_m {m c b h' t : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) (hmt : m ∣ c * t ^ 2 + 1) (hcm : IsCoprime c m)
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : formQ m c b h' t x y z < 2 * m) :
    formQ m c b h' t x y z = m :=
  eq_of_dvd_of_lt_two_mul hm (m_dvd_formQ hch hmt hcm x y z)
    (formQ_pos hc hm hch hne) hlt

/-! ### §12  The descent lemma

If `−m` is a nonsquare mod `p`, then `p` divides `a² + m·b²` to even order:
the parity engine behind "every prime `≡ 3 (mod 4)` divides `ψ(x₁,y₁)` to
even order". -/

theorem even_padicValNat_of_not_isSquare {p m : ℕ} [hp : Fact p.Prime]
    (hns : ¬ IsSquare (-(m : ZMod p))) :
    ∀ N a b : ℕ, N = a ^ 2 + m * b ^ 2 → N ≠ 0 → Even (padicValNat p N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro a b hN hN0
    by_cases hpN : p ∣ N
    · have hpb : p ∣ b := by
        by_contra hpb
        apply hns
        have hb0 : (b : ZMod p) ≠ 0 := fun hb0 =>
          hpb ((CharP.cast_eq_zero_iff (ZMod p) p b).mp hb0)
        have hzero : ((a : ZMod p)) ^ 2 + (m : ZMod p) * ((b : ZMod p)) ^ 2 = 0 := by
          have h1 : ((N : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff _ p N).mpr hpN
          rw [hN] at h1
          push_cast at h1
          exact h1
        refine ⟨(a : ZMod p) * ((b : ZMod p))⁻¹, ?_⟩
        field_simp
        linear_combination -hzero
      have hpa : p ∣ a := by
        have hmb : p ∣ m * b ^ 2 := Dvd.dvd.mul_left (dvd_pow hpb two_ne_zero) m
        have ha2 : p ∣ a ^ 2 := by
          have hsub := Nat.dvd_sub hpN hmb
          have heq : N - m * b ^ 2 = a ^ 2 := by omega
          rwa [heq] at hsub
        exact hp.out.dvd_of_dvd_pow ha2
      obtain ⟨a', rfl⟩ := hpa
      obtain ⟨b', rfl⟩ := hpb
      have hNfac : N = p ^ 2 * (a' ^ 2 + m * b' ^ 2) := by rw [hN]; ring
      have hN'0 : a' ^ 2 + m * b' ^ 2 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hNfac
        exact hN0 hNfac
      have hplt : 2 ≤ p := hp.out.two_le
      have hlt : a' ^ 2 + m * b' ^ 2 < N := by
        have h1 : 0 < a' ^ 2 + m * b' ^ 2 := Nat.pos_of_ne_zero hN'0
        have hp4 : 4 ≤ p ^ 2 := by nlinarith
        nlinarith [hNfac, h1, hp4]
      have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.out.pos.ne'
      have hval : padicValNat p N
          = 2 + padicValNat p (a' ^ 2 + m * b' ^ 2) := by
        rw [hNfac, padicValNat.mul hp2 hN'0, padicValNat.prime_pow]
      rw [hval]
      exact Even.add ⟨1, rfl⟩ (IH _ hlt a' b' rfl hN'0)
    · rw [padicValNat.eq_zero_of_not_dvd hpN]
      exact Even.zero

/-! ### §13  The Ankeny endgame

Given the arithmetic data and a Minkowski point, `m` is a sum of three
squares.  The two-squares analysis of `v = ψ(x₁,y₁)` runs through
`Nat.eq_sq_add_sq_iff`: every prime `p ≡ 3 (mod 4)` divides `v` to even
order — the `p ∣ m` branch is impossible (squarefree cancellation makes
`c` a square mod `p`, against condition (C1)), and the `p ∤ m` branch
feeds the descent lemma. -/

theorem core_of_minkowski_point
    {m : ℕ} (hm : 0 < m) (hsf : Squarefree m)
    {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    {δ c b h' t : ℤ} (hδ : δ = 1 ∨ δ = 2) (hcδ : c = δ * q)
    (hch : c * h' = b ^ 2 + (m : ℤ))
    (hmt : (m : ℤ) ∣ c * t ^ 2 + 1)
    (hcm : IsCoprime c (m : ℤ))
    (hC1 : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ 2 → IsSquare ((-c : ℤ) : ZMod p))
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : formQ (m : ℤ) c b h' t x y z < 2 * m) :
    ThreeSquares.IsSum3Sq (m : ℤ) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
  have hc : 0 < c := by
    rcases hδ with h1 | h1 <;> rw [hcδ, h1] <;> linarith
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hQm := formQ_eq_m hc hmZ hch hmt hcm hne hlt
  have hcpsi := c_mul_formPsi hch x y
  have hv0 : 0 ≤ formPsi c b h' x y := formPsi_nonneg hc hmZ hch x y
  set v : ℤ := formPsi c b h' x y with hvd
  set R₁ : ℤ := formR (m : ℤ) c b t x y z with hRd
  have hv : R₁ ^ 2 + v = (m : ℤ) := by rw [hRd, hvd]; exact hQm
  have hVv : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg hv0
  have h2sq : ∃ X Y : ℕ, v.toNat = X ^ 2 + Y ^ 2 := by
    rw [Nat.eq_sq_add_sq_iff]
    intro p hpmem hp43
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    haveI : Fact p.Prime := ⟨hpp⟩
    have hpV : p ∣ v.toNat := Nat.dvd_of_mem_primeFactors hpmem
    have hV0 : v.toNat ≠ 0 := (Nat.mem_primeFactors.mp hpmem).2.2
    have hp2 : p ≠ 2 := by omega
    have hpq : p ≠ q := by intro h; rw [h] at hp43; omega
    have hppZ : Prime ((p : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have hpvZ : ((p : ℕ) : ℤ) ∣ v := by
      have h := Int.natCast_dvd_natCast.mpr hpV
      rwa [hVv] at h
    have hpc : ¬ ((p : ℕ) : ℤ) ∣ c := by
      rw [hcδ]
      intro hdvd
      rcases hppZ.dvd_mul.mp hdvd with hdδ | hdq
      · rcases hδ with h1 | h1 <;> rw [h1] at hdδ
        · exact hppZ.not_unit (isUnit_of_dvd_one hdδ)
        · have h2' : p ∣ 2 := by exact_mod_cast hdδ
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2')
      · have hq' : p ∣ q := by exact_mod_cast hdq
        exact hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp hq')
    have hpcZ : ((c : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      exact hpc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
    by_cases hpm : p ∣ m
    · -- impossible branch
      exfalso
      have hpmZ : ((p : ℕ) : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpm
      have hpR : ((p : ℕ) : ℤ) ∣ R₁ := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hRe : R₁ ^ 2 = (m : ℤ) - v := by rw [← hv]; ring
        rw [hRe]
        exact dvd_sub hpmZ hpvZ
      have hpA : ((p : ℕ) : ℤ) ∣ (c * x + b * y) := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hAe : (c * x + b * y) ^ 2 = c * v - (m : ℤ) * y ^ 2 := by
          rw [hvd, hcpsi]; ring
        rw [hAe]
        exact dvd_sub (Dvd.dvd.mul_left hpvZ c) (Dvd.dvd.mul_right hpmZ (y ^ 2))
      obtain ⟨m₁, hm₁⟩ := hpm
      have hpm₁ : ¬ p ∣ m₁ := by
        rintro ⟨k, hk⟩
        have hu := Nat.isUnit_iff.mp (hsf p ⟨k, by rw [hm₁, hk]; ring⟩)
        have h2le := hpp.two_le
        omega
      obtain ⟨R', hR'⟩ := hpR
      obtain ⟨A', hA'⟩ := hpA
      have hmZcast : (m : ℤ) = ((p : ℕ) : ℤ) * ((m₁ : ℕ) : ℤ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hm₁
      have hpne : ((p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
      have hcancel : (c - y ^ 2) * ((m₁ : ℕ) : ℤ)
          = ((p : ℕ) : ℤ) * (c * R' ^ 2 + A' ^ 2) := by
        refine mul_left_cancel₀ hpne ?_
        linear_combination (-c) * hv + hcpsi + (c * (R₁ + ((p : ℕ) : ℤ) * R')) * hR'
          + ((c * x + b * y) + ((p : ℕ) : ℤ) * A') * hA'
          + (-(c - y ^ 2)) * hmZcast
      have hdvd2 : ((p : ℕ) : ℤ) ∣ (c - y ^ 2) := by
        rcases hppZ.dvd_mul.mp ⟨c * R' ^ 2 + A' ^ 2, hcancel⟩ with h | h
        · exact h
        · exact absurd (Int.natCast_dvd_natCast.mp h) hpm₁
      have hsqc : IsSquare ((c : ℤ) : ZMod p) := by
        have h0 : ((c - y ^ 2 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd2
        push_cast at h0
        exact ⟨((y : ℤ) : ZMod p), by linear_combination h0⟩
      have hsqnc : IsSquare ((-c : ℤ) : ZMod p) := hC1 p hpp ⟨m₁, hm₁⟩ hp2
      have hsqneg : IsSquare (-1 : ZMod p) := by
        have hmul := hsqnc.mul hsqc.inv
        have he : ((-c : ℤ) : ZMod p) * ((c : ℤ) : ZMod p)⁻¹ = -1 := by
          push_cast
          field_simp
        rwa [he] at hmul
      rw [ZMod.exists_sq_eq_neg_one_iff] at hsqneg
      exact hsqneg hp43
    · -- descent branch
      have hmp0 : ((m : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        exact hpm ((CharP.cast_eq_zero_iff (ZMod p) p m).mp h0)
      have hnsm : ¬ IsSquare (-((m : ℕ)) : ZMod p) := by
        intro hsq
        have hsqm : IsSquare ((m : ℕ) : ZMod p) := by
          have hveq : ((v : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpvZ
          have hcast := congrArg (fun w : ℤ => (w : ZMod p)) hv
          push_cast at hcast
          rw [hveq] at hcast  -- placeholder; fixed below if needed
          exact ⟨((R₁ : ℤ) : ZMod p), by linear_combination -hcast⟩
        have hone : IsSquare (-1 : ZMod p) := by
          have hmul := hsq.mul hsqm.inv
          have he : (-((m : ℕ)) : ZMod p) * ((m : ℕ) : ZMod p)⁻¹ = -1 := by
            field_simp
          rwa [he] at hmul
        rw [ZMod.exists_sq_eq_neg_one_iff] at hone
        exact hone hp43
      -- ℕ-side equation `c·v = A² + m·y²`
      have hcN : ((c.natAbs : ℕ) : ℤ) = c := Int.natAbs_of_nonneg hc.le
      have hEqN : c.natAbs * v.toNat
          = (c * x + b * y).natAbs ^ 2 + m * y.natAbs ^ 2 := by
        have hcast : ((c.natAbs * v.toNat : ℕ) : ℤ)
            = (((c * x + b * y).natAbs ^ 2 + m * y.natAbs ^ 2 : ℕ) : ℤ) := by
          push_cast
          rw [abs_of_nonneg hc.le, sq_abs, sq_abs, hVv]
          linarith [hcpsi]
        exact_mod_cast hcast
      have hcabs0 : c.natAbs ≠ 0 := by
        intro h0
        rw [Int.natAbs_eq_zero] at h0
        exact hc.ne' h0
      have hprod0 : c.natAbs * v.toNat ≠ 0 := Nat.mul_ne_zero hcabs0 hV0
      have heven := even_padicValNat_of_not_isSquare hnsm
        (c.natAbs * v.toNat) (c * x + b * y).natAbs y.natAbs hEqN hprod0
      have hpcabs : ¬ p ∣ c.natAbs := by
        intro hdvd
        exact hpc (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd))
      rw [padicValNat.mul hcabs0 hV0,
        padicValNat.eq_zero_of_not_dvd hpcabs, zero_add] at heven
      exact heven
  obtain ⟨X, Y, hXY⟩ := h2sq
  refine ⟨R₁, X, Y, ?_⟩
  have hvXY : v = (X : ℤ) ^ 2 + (Y : ℤ) ^ 2 := by
    rw [← hVv]
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hXY
  linarith [hv, hvXY]

/-! ### §14  Prime selection (W2)

The residue class is engineered so that everything degenerates:
`δ·q ≡ −1 (mod m₀)` (odd part `m₀`) makes condition (C1) read
`−c ≡ 1 (mod p)` — a square for free — and makes `t = 1` work.
The one genuine reciprocity computation left is `J(−m | q) = 1`. -/

/-- Dirichlet selection: a prime `q > N₀` with `q ≡ r (mod 8)` and
`δ·q ≡ −1 (mod m₀)`, for odd `m₀` and `δ ∈ {1, 2}`. -/
theorem exists_prime_delta (m₀ : ℕ) (hm₀ : 0 < m₀) (hodd : ¬ 2 ∣ m₀)
    (δ : ℕ) (hδ : δ = 1 ∨ δ = 2) (r : ℕ) (hr : r = 1 ∨ r = 5) (N₀ : ℕ) :
    ∃ q : ℕ, q.Prime ∧ N₀ < q ∧ q % 8 = r ∧ (m₀ : ℤ) ∣ (δ : ℤ) * q + 1 := by
  haveI : NeZero m₀ := ⟨hm₀.ne'⟩
  haveI : NeZero (8 * m₀) := ⟨by positivity⟩
  have h8m : Nat.Coprime 8 m₀ := by
    have h2 : Nat.Coprime 2 m₀ := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h8 := h2.pow_left 3
    norm_num at h8
    exact h8
  have hδu : IsUnit ((δ : ℕ) : ZMod m₀) := by
    rcases hδ with h1 | h1 <;> subst h1
    · simp
    · rw [Nat.cast_ofNat]
      refine (ZMod.isUnit_iff_coprime 2 m₀).mpr ?_
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
  have hru : IsUnit ((r : ℕ) : ZMod 8) := by
    rcases hr with h1 | h1 <;> subst h1
    · simp
    · exact ⟨⟨5, 5, by decide, by decide⟩, by rfl⟩
  set w : ZMod m₀ := -(((δ : ℕ) : ZMod m₀))⁻¹ with hw
  have hwu : IsUnit w := by
    rw [hw]
    have hmul : (-((((δ : ℕ) : ZMod m₀)))⁻¹) * (-(((δ : ℕ) : ZMod m₀))) = 1 := by
      rw [neg_mul_neg, mul_comm]
      exact ZMod.mul_inv_of_unit _ hδu
    exact ⟨⟨_, _, hmul, by rwa [mul_comm] at hmul⟩, rfl⟩
  set e2 := ZMod.chineseRemainder h8m with he2
  set α : ZMod (8 * m₀) := e2.symm (((r : ℕ) : ZMod 8), w) with hα
  have hunitα : IsUnit α := by
    refine IsUnit.map e2.symm ?_
    rw [Prod.isUnit_iff]
    exact ⟨hru, hwu⟩
  obtain ⟨q, hqgt, hqp, hqeq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunitα N₀
  have hsplit : ((q : ZMod 8), (q : ZMod m₀)) = (((r : ℕ) : ZMod 8), w) := by
    have h1 : e2 ((q : ℕ) : ZMod (8 * m₀)) = (((r : ℕ) : ZMod 8), w) := by
      rw [hqeq, hα, RingEquiv.apply_symm_apply]
    rw [map_natCast] at h1
    rw [← h1, Prod.ext_iff]
    exact ⟨(Prod.fst_natCast q).symm, (Prod.snd_natCast q).symm⟩
  have hq8 : q % 8 = r := by
    have h1 : (q : ZMod 8) = ((r : ℕ) : ZMod 8) := (Prod.mk.injEq _ _ _ _).mp hsplit |>.1
    have h2 : q % 8 = r % 8 := (ZMod.natCast_eq_natCast_iff' q r 8).mp h1
    rcases hr with h3 | h3 <;> omega
  have hqm₀ : (m₀ : ℤ) ∣ (δ : ℤ) * q + 1 := by
    have h1 : (q : ZMod m₀) = w := (Prod.mk.injEq _ _ _ _).mp hsplit |>.2
    have h2 : (((δ : ℤ) * q + 1 : ℤ) : ZMod m₀) = 0 := by
      push_cast
      rw [h1, hw]
      have := ZMod.mul_inv_of_unit _ hδu
      ring_nf
      ring_nf at this
      linear_combination -this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m₀).mp h2
  exact ⟨q, hqp, hqgt, hq8, hqm₀⟩

open scoped NumberTheorySymbols in
/-- The reciprocity chain, odd case: `m` odd, `δ·q ≡ −1 (mod m)`,
`q ≡ 1 (mod 4)`, with `(δ, m mod 8)` as in Ankeny.  Then `J(−m|q) = 1`. -/
theorem jacobi_chain_odd {m : ℕ} (hm2 : m % 2 = 1)
    {δ q : ℕ} (hq4 : q % 4 = 1) (hqodd : q % 2 = 1)
    (hδcase : (δ = 1 ∧ m % 4 = 1) ∨ (δ = 2 ∧ m % 8 = 3))
    (hres : (m : ℤ) ∣ (δ : ℤ) * q + 1) :
    J((-(m : ℤ)) | q) = 1 := by
  have hoddm : Odd m := Nat.odd_iff.mpr hm2
  have hoddq : Odd q := Nat.odd_iff.mpr hqodd
  have h1 : J((-(m : ℤ)) | q) = J((-1 : ℤ) | q) * J(((m : ℕ) : ℤ) | q) := by
    rw [← jacobiSym.mul_left]
    congr 1
    ring
  have h2 : J((-1 : ℤ) | q) = 1 := by
    rw [jacobiSym.at_neg_one hoddq, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hqodd, hq4]
  have h3 : J(((m : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | m) :=
    (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hoddm).symm
  have hδm : Int.gcd ((δ : ℕ) : ℤ) m = 1 := by
    rcases hδcase with ⟨h6, _⟩ | ⟨h6, _⟩ <;> subst h6
    · simp
    · have hcop : Nat.Coprime 2 m :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      simpa [Int.gcd] using hcop
  have h4 : J(((δ : ℕ) : ℤ) | m) * J(((q : ℕ) : ℤ) | m) = J((-1 : ℤ) | m) := by
    rw [← jacobiSym.mul_left]
    refine jacobiSym.mod_left' ?_
    have hmodeq : (((δ : ℕ) : ℤ) * ((q : ℕ) : ℤ)) ≡ (-1 : ℤ) [ZMOD (m : ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (((δ : ℕ) : ℤ) * ((q : ℕ) : ℤ)) - (-1) = (δ : ℤ) * q + 1 by ring]
        exact hres))
    exact hmodeq
  have hsq := jacobiSym.sq_one hδm
  have h5 : J(((q : ℕ) : ℤ) | m)
      = J(((δ : ℕ) : ℤ) | m) * J((-1 : ℤ) | m) := by
    calc J(((q : ℕ) : ℤ) | m)
        = J(((δ : ℕ) : ℤ) | m) ^ 2 * J(((q : ℕ) : ℤ) | m) := by rw [hsq, one_mul]
      _ = J(((δ : ℕ) : ℤ) | m)
          * (J(((δ : ℕ) : ℤ) | m) * J(((q : ℕ) : ℤ) | m)) := by ring
      _ = J(((δ : ℕ) : ℤ) | m) * J((-1 : ℤ) | m) := by rw [h4]
  rcases hδcase with ⟨h6, hm4⟩ | ⟨h6, hm8⟩ <;> subst h6
  · have e1 : J(((1 : ℕ) : ℤ) | m) = 1 := by
      norm_num [jacobiSym.one_left]
    have e2 : J((-1 : ℤ) | m) = 1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm2, hm4]
    rw [h1, h2, h3, h5, e1, e2]
    norm_num
  · have hm4 : m % 4 = 3 := by omega
    have e1 : J(((2 : ℕ) : ℤ) | m) = -1 := by
      rw [show ((2 : ℕ) : ℤ) = (2 : ℤ) by norm_num,
        jacobiSym.at_two hoddm, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hm2, hm8]
    have e2 : J((-1 : ℤ) | m) = -1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm2, hm4]
    rw [h1, h2, h3, h5, e1, e2]
    norm_num

open scoped NumberTheorySymbols in
/-- The reciprocity chain, even case: `m = 2·m₀` with `m₀` odd,
`q ≡ −1 (mod m₀)`, and the mod-8 class of `q` tuned to `m₀ mod 4`.
Then `J(−m|q) = 1`. -/
theorem jacobi_chain_even {m₀ : ℕ} (hm₀2 : m₀ % 2 = 1)
    {q : ℕ} (hqodd : q % 2 = 1) (hq4 : q % 4 = 1)
    (hcase : (m₀ % 4 = 1 ∧ q % 8 = 1) ∨ (m₀ % 4 = 3 ∧ q % 8 = 5))
    (hres : (m₀ : ℤ) ∣ (q : ℤ) + 1) :
    J((-((2 * m₀ : ℕ) : ℤ)) | q) = 1 := by
  have hoddm : Odd m₀ := Nat.odd_iff.mpr hm₀2
  have hoddq : Odd q := Nat.odd_iff.mpr hqodd
  have h1 : J((-((2 * m₀ : ℕ) : ℤ)) | q)
      = J((-1 : ℤ) | q) * (J((2 : ℤ) | q) * J(((m₀ : ℕ) : ℤ) | q)) := by
    rw [← jacobiSym.mul_left, ← jacobiSym.mul_left]
    congr 1
    push_cast
    ring
  have h2 : J((-1 : ℤ) | q) = 1 := by
    rw [jacobiSym.at_neg_one hoddq, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hqodd, hq4]
  have h3 : J(((m₀ : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | m₀) :=
    (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hoddm).symm
  have h4 : J(((q : ℕ) : ℤ) | m₀) = J((-1 : ℤ) | m₀) := by
    refine jacobiSym.mod_left' ?_
    have hmodeq : (((q : ℕ) : ℤ)) ≡ (-1 : ℤ) [ZMOD (m₀ : ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (((q : ℕ) : ℤ)) - (-1) = (q : ℤ) + 1 by ring]
        exact hres))
    exact hmodeq
  rcases hcase with ⟨hm4, hq8⟩ | ⟨hm4, hq8⟩
  · have e1 : J((2 : ℤ) | q) = 1 := by
      rw [jacobiSym.at_two hoddq, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hqodd, hq8]
    have e2 : J((-1 : ℤ) | m₀) = 1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm₀2, hm4]
    rw [h1, h2, h3, h4, e1, e2]
    norm_num
  · have e1 : J((2 : ℤ) | q) = -1 := by
      rw [jacobiSym.at_two hoddq, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hqodd, hq8]
    have e2 : J((-1 : ℤ) | m₀) = -1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm₀2, hm4]
    rw [h1, h2, h3, h4, e1, e2]
    norm_num

/-- Extraction of `b, h'` with `(δq)·h' = b² + m` from `−m` being a square
mod `q` (with the parity adjustment `b ↦ b + q` in the `δ = 2` case). -/
theorem exists_b_h' {m q : ℕ} [Fact q.Prime] (hqodd : q % 2 = 1)
    {δ : ℕ} (hδ : δ = 1 ∨ δ = 2) (hmδ : δ = 2 → m % 2 = 1)
    (hsq : IsSquare (-((m : ℕ) : ZMod q))) :
    ∃ b h' : ℤ, ((δ : ℤ) * q) * h' = b ^ 2 + (m : ℤ) := by
  obtain ⟨r, hr⟩ := hsq
  have hb₀ : (q : ℤ) ∣ ((r.val : ℤ)) ^ 2 + m := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast at hr ⊢
    rw [ZMod.natCast_rightInverse r]
    linear_combination -hr
  rcases hδ with h1 | h1 <;> subst h1
  · obtain ⟨h', hh'⟩ := hb₀
    refine ⟨(r.val : ℤ), h', ?_⟩
    push_cast
    linarith [hh']
  · have hm2 := hmδ rfl
    set b : ℤ := if 2 ∣ (r.val : ℤ) then (r.val : ℤ) + q else (r.val : ℤ) with hb
    have hqb : (q : ℤ) ∣ b ^ 2 + m := by
      rw [hb]
      split_ifs with h
      · have hexp : ((r.val : ℤ) + q) ^ 2 + m
            = ((r.val : ℤ) ^ 2 + m) + (q : ℤ) * (2 * r.val + q) := by ring
        rw [hexp]
        exact dvd_add hb₀ (Dvd.intro _ rfl)
      · exact hb₀
    have hbodd : ¬ (2 : ℤ) ∣ b := by
      rw [hb]
      split_ifs with h
      · intro h2
        omega
      · exact h
    have h2b : (2 : ℤ) ∣ b ^ 2 + m := by
      obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨(b - 1) / 2, by omega⟩
      obtain ⟨j, hj⟩ : ∃ j, (m : ℤ) = 2 * j + 1 := ⟨((m : ℤ) - 1) / 2, by omega⟩
      exact ⟨2 * k ^ 2 + 2 * k + j + 1, by rw [hk, hj]; ring⟩
    have hcop : IsCoprime (2 : ℤ) (q : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hc : Nat.Coprime 2 q :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      simpa [Int.gcd] using hc
    obtain ⟨h', hh'⟩ := hcop.mul_dvd h2b hqb
    refine ⟨b, h', ?_⟩
    push_cast
    linarith [hh']

/-- **The full arithmetic data for Ankeny's construction.**  For squarefree-
free admissible `m` this produces everything `core_of_minkowski_point`
consumes on the arithmetic side. -/
theorem exists_ankeny_data {m : ℕ} (hm : 0 < m)
    (hmod : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) :
    ∃ (q : ℕ) (δ c b h' t : ℤ),
      q.Prime ∧ q % 4 = 1 ∧ (δ = 1 ∨ δ = 2) ∧ c = δ * q ∧
      c * h' = b ^ 2 + (m : ℤ) ∧ ((m : ℤ) ∣ c * t ^ 2 + 1) ∧
      IsCoprime c (m : ℤ) ∧
      (∀ p : ℕ, p.Prime → p ∣ m → p ≠ 2 → IsSquare ((-c : ℤ) : ZMod p)) := by
  by_cases hpar : m % 2 = 1
  · -- odd case
    set δN : ℕ := if m % 8 = 3 then 2 else 1 with hδN
    have hδN12 : δN = 1 ∨ δN = 2 := by rw [hδN]; split_ifs <;> simp
    obtain ⟨q, hqp, hqgt, hq8, hres⟩ :=
      exists_prime_delta m hm (by omega) δN hδN12 1 (Or.inl rfl) m
    haveI : Fact q.Prime := ⟨hqp⟩
    have hq4 : q % 4 = 1 := by omega
    have hqodd : q % 2 = 1 := by omega
    have hδcase : (δN = 1 ∧ m % 4 = 1) ∨ (δN = 2 ∧ m % 8 = 3) := by
      rw [hδN]
      split_ifs with h
      · exact Or.inr ⟨rfl, h⟩
      · exact Or.inl ⟨rfl, by omega⟩
    have hJ := jacobi_chain_odd hpar hq4 hqodd hδcase hres
    have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
      have hs := ZMod.isSquare_of_jacobiSym_eq_one hJ
      push_cast at hs
      exact hs
    obtain ⟨b, h', hch⟩ := exists_b_h' hqodd hδN12 (fun _ => hpar) hsq
    have hqm : Nat.Coprime q m := by
      have hd1 : (Nat.gcd q m : ℤ) ∣ (δN : ℤ) * q + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q m)) hres
      have hd2 : (Nat.gcd q m : ℤ) ∣ (δN : ℤ) * q :=
        Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q m)) _
      have hd3 : (Nat.gcd q m : ℤ) ∣ 1 := by
        have hsub := dvd_sub hd1 hd2
        simpa using hsub
      have hd4 : (Nat.gcd q m : ℤ) = 1 :=
        Int.eq_one_of_dvd_one (by positivity) hd3
      exact_mod_cast hd4
    have hδm : Nat.Coprime δN m := by
      rcases hδN12 with h1 | h1 <;> rw [h1]
      · exact Nat.coprime_one_left m
      · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    have hcm : IsCoprime ((δN : ℤ) * q) ((m : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hcast : ((δN : ℤ) * q) = (((δN * q : ℕ)) : ℤ) := by push_cast; ring
      rw [hcast, Int.gcd_natCast_natCast]
      exact Nat.Coprime.mul_left hδm hqm
    refine ⟨q, (δN : ℤ), (δN : ℤ) * q, b, h', 1, hqp, hq4, ?_, rfl, hch, ?_, hcm, ?_⟩
    · rcases hδN12 with h1 | h1
      · exact Or.inl (by rw [h1]; norm_num)
      · exact Or.inr (by rw [h1]; norm_num)
    · rw [one_pow, mul_one]
      exact hres
    · intro p hpp hpm hp2
      have hpd : ((p : ℕ) : ℤ) ∣ (δN : ℤ) * q + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hpm) hres
      have h0 : (((δN : ℤ) * q + 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
      refine ⟨1, ?_⟩
      push_cast at h0 ⊢
      linear_combination -h0
  · -- even case
    have hm₀odd : (m / 2) % 2 = 1 := by omega
    have hm₀pos : 0 < m / 2 := by omega
    have hm2 : m = 2 * (m / 2) := by omega
    set r : ℕ := if m % 8 = 2 then 1 else 5 with hrdef
    have hr15 : r = 1 ∨ r = 5 := by rw [hrdef]; split_ifs <;> simp
    obtain ⟨q, hqp, hqgt, hq8, hres⟩ :=
      exists_prime_delta (m / 2) hm₀pos (by omega) 1 (Or.inl rfl) r hr15 m
    haveI : Fact q.Prime := ⟨hqp⟩
    have hq4 : q % 4 = 1 := by rcases hr15 with h | h <;> omega
    have hqodd : q % 2 = 1 := by rcases hr15 with h | h <;> omega
    have hres' : ((m / 2 : ℕ) : ℤ) ∣ (q : ℤ) + 1 := by
      have hres2 := hres
      rw [Nat.cast_one, one_mul] at hres2
      exact hres2
    have hcase : ((m / 2) % 4 = 1 ∧ q % 8 = 1) ∨ ((m / 2) % 4 = 3 ∧ q % 8 = 5) := by
      rw [hrdef] at hq8
      split_ifs at hq8 with h
      · exact Or.inl ⟨by omega, hq8⟩
      · exact Or.inr ⟨by omega, hq8⟩
    have hJ := jacobi_chain_even hm₀odd hqodd hq4 hcase hres'
    have hJm : jacobiSym (-(m : ℤ)) q = 1 := by
      have hmcast : ((m : ℕ) : ℤ) = ((2 * (m / 2) : ℕ) : ℤ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hm2
      rw [hmcast]
      exact hJ
    have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
      have hs := ZMod.isSquare_of_jacobiSym_eq_one hJm
      push_cast at hs
      exact hs
    obtain ⟨b, h', hch⟩ :=
      exists_b_h' hqodd (Or.inl rfl) (fun h => absurd h (by norm_num)) hsq
    have hmdvd : (m : ℤ) ∣ (q : ℤ) + 1 := by
      have h2d : (2 : ℤ) ∣ (q : ℤ) + 1 := by omega
      have hcop2 : IsCoprime (2 : ℤ) ((m / 2 : ℕ) : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one,
          show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, Int.gcd_natCast_natCast]
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      have hmul := hcop2.mul_dvd h2d hres'
      have hmcast : ((m : ℕ) : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) := by
        push_cast
        omega
      rw [hmcast]
      exact hmul
    have hqm : Nat.Coprime q m := by
      have hd1 : (Nat.gcd q m : ℤ) ∣ (q : ℤ) + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q m)) hmdvd
      have hd2 : (Nat.gcd q m : ℤ) ∣ (q : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q m)
      have hd3 : (Nat.gcd q m : ℤ) ∣ 1 := by
        have hsub := dvd_sub hd1 hd2
        simpa using hsub
      have hd4 : (Nat.gcd q m : ℤ) = 1 :=
        Int.eq_one_of_dvd_one (by positivity) hd3
      exact_mod_cast hd4
    have hcm : IsCoprime ((1 : ℤ) * q) ((m : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, one_mul, Int.gcd_natCast_natCast]
      exact hqm
    refine ⟨q, 1, (1 : ℤ) * q, b, h', 1, hqp, hq4, Or.inl rfl, rfl, ?_, ?_, hcm, ?_⟩
    · have hch2 := hch
      rw [Nat.cast_one] at hch2
      exact hch2
    · rw [one_pow, mul_one, one_mul]
      exact hmdvd
    · intro p hpp hpm hp2
      have hpm₀ : p ∣ m / 2 := by
        rcases (Nat.Prime.dvd_mul hpp).mp (hm2 ▸ hpm) with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h) hp2
        · exact h
      have hpd : ((p : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hpm₀) hres'
      have h0 : (((q : ℤ) + 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
      refine ⟨1, ?_⟩
      push_cast at h0 ⊢
      linear_combination -h0

/-! ### §15  The three-squares theorem, conditional only on the
Minkowski point

Everything arithmetic is now proven.  `MinkowskiPoint` — the existence of a
nonzero lattice point with `Q < 2m`, a purely measure-theoretic statement —
is the single remaining gap (W3). -/

/-- The Minkowski-point interface: the only remaining unproven ingredient
of the three-squares theorem. -/
def MinkowskiPoint : Prop :=
  ∀ m c b h' t : ℤ, 0 < m → 0 < c → c * h' = b ^ 2 + m →
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ formQ m c b h' t x y z < 2 * m

/-- **The three-squares theorem, given the Minkowski point.** -/
theorem isSum3Sq_of_minkowskiPoint (W3 : MinkowskiPoint) :
    ∀ n : ℕ, 0 < n → (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) →
      ThreeSquares.IsSum3Sq (n : ℤ) := by
  refine ThreeSquares.isSum3Sq_of_core ?_
  intro m hsf hmod
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
  obtain ⟨q, δ, c, b, h', t, hqp, hq4, hδ, hcδ, hch, hmt, hcm, hC1⟩ :=
    exists_ankeny_data hm hmod
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqp.pos
  have hc : 0 < c := by
    rcases hδ with h1 | h1 <;> rw [hcδ, h1] <;> linarith
  obtain ⟨x, y, z, hne, hlt⟩ :=
    W3 ((m : ℕ) : ℤ) c b h' t (by exact_mod_cast hm) hc hch
  exact core_of_minkowski_point hm hsf hqp hq4 hδ hcδ hch hmt hcm hC1 hne hlt

/-- The full three-squares characterization, given the Minkowski point. -/
theorem isSum3Sq_iff_of_minkowskiPoint (W3 : MinkowskiPoint)
    (n : ℕ) (hn : 0 < n) :
    ThreeSquares.IsSum3Sq (n : ℤ) ↔ ∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7) :=
  ThreeSquares.isSum3Sq_iff_of_core
    (fun m hsf hmod => by
      have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
      obtain ⟨q, δ, c, b, h', t, hqp, hq4, hδ, hcδ, hch, hmt, hcm, hC1⟩ :=
        exists_ankeny_data hm hmod
      have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqp.pos
      have hc : 0 < c := by
        rcases hδ with h1 | h1 <;> rw [hcδ, h1] <;> linarith
      obtain ⟨x, y, z, hne, hlt⟩ :=
        W3 ((m : ℕ) : ℤ) c b h' t (by exact_mod_cast hm) hc hch
      exact core_of_minkowski_point hm hsf hqp hq4 hδ hcδ hch hmt hcm hC1 hne hlt)
    n hn

/-! ### §16  The Minkowski point (W3): setup lemmas -/

private lemma gamma_five_half : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
  rw [Real.Gamma_add_one (by norm_num), show ((3 : ℝ) / 2) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

private lemma sqrt_pi_pos : 0 < Real.sqrt Real.pi :=
  Real.sqrt_pos.mpr Real.pi_pos

/-- The volume constant: `√(2m)³ · (√π³ / Γ(5/2)) > 8 · m^{3/2}`,
i.e. the ellipsoid beats the Minkowski threshold (uniformly in `m`). -/
private lemma volume_const_gt {m : ℝ} (hm : 0 < m) :
    8 * (m * Real.sqrt m)
      < Real.sqrt (2 * m) ^ 3
        * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1)) := by
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsπ := sqrt_pi_pos
  have h2m : Real.sqrt (2 * m) = Real.sqrt 2 * Real.sqrt m :=
    Real.sqrt_mul (by norm_num) m
  have hmm : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm.le
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hππ : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hπ3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hs21 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hgam : Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi)
      = 4 / 3 * Real.pi := by
    rw [div_eq_iff (by positivity)]
    linear_combination Real.sqrt Real.pi * hππ
  have hcube : (Real.sqrt 2 * Real.sqrt m) ^ 3
      = 2 * Real.sqrt 2 * (m * Real.sqrt m) := by
    linear_combination (Real.sqrt 2 * Real.sqrt m ^ 3) * h22
      + (2 * Real.sqrt 2 * Real.sqrt m) * hmm
  rw [gamma_five_half, h2m, hgam, hcube,
    show 2 * Real.sqrt 2 * (m * Real.sqrt m) * (4 / 3 * Real.pi)
      = 2 * Real.sqrt 2 * (4 / 3 * Real.pi) * (m * Real.sqrt m) by ring]
  refine mul_lt_mul_of_pos_right ?_ (mul_pos hm hsm)
  nlinarith [hπ3, hs21, hs2]

/-- Ankeny's real matrix `M`: the rows realize `Q(w) = ‖M·w‖²`. -/
private noncomputable def matM (m c b t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![t * c, t * b, m;
     Real.sqrt c, b / Real.sqrt c, 0;
     0, Real.sqrt (m / c), 0]

private lemma matM_entries (m c b t : ℝ) (w : Fin 3 → ℝ) :
    (matM m c b t).mulVec w 0 = t * c * w 0 + t * b * w 1 + m * w 2
    ∧ (matM m c b t).mulVec w 1
        = Real.sqrt c * w 0 + b / Real.sqrt c * w 1
    ∧ (matM m c b t).mulVec w 2 = Real.sqrt (m / c) * w 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [matM, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma matM_det {m c b t : ℝ} (hc : 0 < c) :
    (matM m c b t).det = m * Real.sqrt m := by
  have h1 : Real.sqrt c * Real.sqrt (m / c) = Real.sqrt m := by
    rw [← Real.sqrt_mul hc.le, mul_div_cancel₀ _ hc.ne']
  rw [matM, Matrix.det_fin_three]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_fin_const,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  linear_combination m * h1

private lemma matM_normsq {m c b h' t : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hch : c * h' = b ^ 2 + m) (w : Fin 3 → ℝ) :
    ((matM m c b t).mulVec w 0) ^ 2 + ((matM m c b t).mulVec w 1) ^ 2
      + ((matM m c b t).mulVec w 2) ^ 2
      = (t * (c * w 0 + b * w 1) + m * w 2) ^ 2
        + (c * w 0 ^ 2 + 2 * b * w 0 * w 1 + h' * w 1 ^ 2) := by
  obtain ⟨e0, e1, e2⟩ := matM_entries m c b t w
  rw [e0, e1, e2]
  set sc : ℝ := Real.sqrt c with hscdef
  set u : ℝ := Real.sqrt (m / c) with hudef
  have hscpos : 0 < sc := Real.sqrt_pos.mpr hc
  have hscne : sc ≠ 0 := hscpos.ne'
  have hsc : sc * sc = c := Real.mul_self_sqrt hc.le
  have hu : u * u * c = m := by
    rw [hudef, Real.mul_self_sqrt (by positivity)]
    exact div_mul_cancel₀ m hc.ne'
  have hbs : b / sc = b * sc / c := by
    rw [div_eq_div_iff hscne hc.ne']
    linear_combination (-b) * hsc
  rw [hbs]
  field_simp
  ring_nf
  linear_combination (w 1 ^ 2 * c) * hu + ((c * w 0 + b * w 1) ^ 2) * hsc
    + (-(c * w 1 ^ 2)) * hch

open MeasureTheory in
/-- The geometry-of-numbers core: a nonzero integer point in the open
ellipsoid `{Q < 2m}`. -/
private theorem exists_int_point {m c b h' t : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hch : c * h' = b ^ 2 + m) :
    ∃ n : Fin 3 → ℤ, ¬(n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0) ∧
      (t * (c * (n 0 : ℝ) + b * (n 1 : ℝ)) + m * (n 2 : ℝ)) ^ 2
        + (c * (n 0 : ℝ) ^ 2 + 2 * b * (n 0 : ℝ) * (n 1 : ℝ)
            + h' * (n 1 : ℝ) ^ 2) < 2 * m := by
  classical
  have hsqm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have h2m : (0 : ℝ) < 2 * m := by linarith
  have hrpos : (0 : ℝ) < Real.sqrt (2 * m) := Real.sqrt_pos.mpr h2m
  have hdet : LinearMap.det (Matrix.toLin' (matM m c b t)) = m * Real.sqrt m := by
    rw [LinearMap.det_toLin']
    exact matM_det hc
  have hdetpos : (0 : ℝ) < m * Real.sqrt m := mul_pos hm hsqm
  have hdetne : LinearMap.det (Matrix.toLin' (matM m c b t)) ≠ 0 := by
    rw [hdet]
    exact hdetpos.ne'
  have hs₀ball : {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m}
      = (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
          Metric.ball 0 (Real.sqrt (2 * m)) := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    rw [EuclideanSpace.norm_eq]
    have hcoords : ∀ i : Fin 3,
        ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3)) i‖ = |v i| := fun i => rfl
    simp only [hcoords, Fin.sum_univ_three, sq_abs]
    rw [Real.sqrt_lt_sqrt_iff (by positivity)]
  have hs₀vol : volume {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m}
      = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2 * m))) := by
    rw [hs₀ball]
    exact (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet
  have hs₀conv : Convex ℝ {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m} := by
    rw [hs₀ball]
    exact Convex.linear_preimage
      (f := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap)
      (convex_ball 0 _)
  set S : Set (Fin 3 → ℝ) :=
    ⇑(Matrix.toLin' (matM m c b t)) ⁻¹'
      {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m} with hSdef
  have hSconv : Convex ℝ S :=
    Convex.linear_preimage hs₀conv (Matrix.toLin' (matM m c b t))
  have hSsymm : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    simp only [hSdef, Set.mem_preimage, map_neg, Set.mem_setOf_eq, Pi.neg_apply,
      neg_sq] at hx ⊢
    exact hx
  have hSvol : volume S
      = ENNReal.ofReal ((m * Real.sqrt m)⁻¹)
        * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2 * m))) := by
    rw [hSdef, Measure.addHaar_preimage_linearMap volume hdetne, hdet,
      hs₀vol, abs_of_pos (inv_pos.mpr hdetpos)]
  have hfund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) volume
  have hvolF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have hone : (Matrix.of ⇑(Pi.basisFun ℝ (Fin 3)))
        = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [hone, Matrix.det_one]
    simp
  have hballvol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3))
        (Real.sqrt (2 * m)))
      = ENNReal.ofReal (Real.sqrt (2 * m) ^ 3
          * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1))) := by
    rw [EuclideanSpace.volume_ball]
    rw [← ENNReal.ofReal_pow hrpos.le, ← ENNReal.ofReal_mul (by positivity)]
    norm_num [Fintype.card_fin]
  have hineq : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)))
      * 2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume S := by
    rw [hvolF, one_mul, hSvol, hballvol, ← ENNReal.ofReal_mul (by positivity)]
    have hrank : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
      simp
    rw [hrank, show ((2 : ENNReal) ^ 3) = ENNReal.ofReal 8 by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ENNReal.ofReal_pow (by norm_num)]
      norm_num]
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hkey := volume_const_gt hm
    rw [lt_inv_mul_iff₀ hdetpos]
    linarith
  haveI : Countable
      ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))).toAddSubgroup :=
    (inferInstance :
      Countable ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))))
  obtain ⟨x, hx0, hxS⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund hSsymm hSconv hineq
  have hxmem : (x : Fin 3 → ℝ)
      ∈ Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3))) := by
    have := x.2
    rwa [Submodule.mem_toAddSubgroup] at this
  obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hxmem
  have hxfun : ∀ j, (x : Fin 3 → ℝ) j = (n j : ℝ) := by
    intro j
    rw [← hn]
    simp [Pi.basisFun_apply, Pi.single_apply, zsmul_eq_mul]
  refine ⟨n, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    apply hx0
    have hcoe : (x : Fin 3 → ℝ) = 0 := by
      funext j
      rw [hxfun j]
      fin_cases j <;> simp [h0, h1, h2]
    exact (ZeroMemClass.coe_eq_zero).mp hcoe
  · have hxS' := hxS
    rw [hSdef, Set.mem_preimage, Matrix.toLin'_apply, Set.mem_setOf_eq] at hxS'
    rw [matM_normsq hm hc hch] at hxS'
    rw [hxfun 0, hxfun 1, hxfun 2] at hxS'
    exact hxS'

/-- **W3 is proven**: the Minkowski point exists. -/
theorem minkowskiPoint_holds : MinkowskiPoint := by
  intro m c b h' t hm hc hch
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hchR : (c : ℝ) * (h' : ℝ) = (b : ℝ) ^ 2 + (m : ℝ) := by exact_mod_cast hch
  obtain ⟨n, hn0, hnlt⟩ := exists_int_point (t := (t : ℝ)) hmR hcR hchR
  refine ⟨n 0, n 1, n 2, hn0, ?_⟩
  have hcast : ((formQ m c b h' t (n 0) (n 1) (n 2) : ℤ) : ℝ)
      < (((2 : ℤ) * m : ℤ) : ℝ) := by
    unfold formQ formR formPsi
    push_cast
    ring_nf
    ring_nf at hnlt
    linarith
  exact_mod_cast hcast

/-- **The three-squares theorem** (Legendre–Gauss, sufficiency direction):
every positive integer not of the form `4^a (8b+7)` is a sum of three
integer squares. -/
theorem sum_three_squares (n : ℕ) (hn : 0 < n)
    (hform : ∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) :=
  isSum3Sq_of_minkowskiPoint minkowskiPoint_holds n hn hform

/-- **The three-squares theorem, full characterization.** -/
theorem sum_three_squares_iff (n : ℕ) (hn : 0 < n) :
    (∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ))
      ↔ ∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7) :=
  isSum3Sq_iff_of_minkowskiPoint minkowskiPoint_holds n hn

end Ankeny

namespace Ternary

private lemma no_4k1_two (t n : ℤ) (h : 4 * t + 1 = 2 * n) : False := by omega
private lemma no_4k3_two (t n : ℤ) (h : 4 * t + 3 = 2 * n) : False := by omega

/-- `⟨1,2,2⟩` represents every sum of three squares. -/
theorem repr_122_of_sum3sq {n : ℤ} (h : ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 = n := by
  obtain ⟨a, b, c, habc⟩ := h
  rcases Int.even_or_odd a with ha | ha <;>
    rcases Int.even_or_odd b with hb | hb <;>
      rcases Int.even_or_odd c with hc | hc
  · obtain ⟨u, v, huv⟩ := pair_half b c (hb.add hc)
    exact ⟨a, u, v, by linarith⟩
  · obtain ⟨u, v, huv⟩ := pair_half a b (ha.add hb)
    exact ⟨c, u, v, by linarith⟩
  · obtain ⟨u, v, huv⟩ := pair_half a c (ha.add hc)
    exact ⟨b, u, v, by linarith⟩
  · obtain ⟨u, v, huv⟩ := pair_half b c (hb.add_odd hc)
    exact ⟨a, u, v, by linarith⟩
  · obtain ⟨u, v, huv⟩ := pair_half b c (hb.add hc)
    exact ⟨a, u, v, by linarith⟩
  · obtain ⟨u, v, huv⟩ := pair_half a c (ha.add_odd hc)
    exact ⟨b, u, v, by linarith⟩
  · obtain ⟨u, v, huv⟩ := pair_half a b (ha.add_odd hb)
    exact ⟨c, u, v, by linarith⟩
  · obtain ⟨u, v, huv⟩ := pair_half b c (hb.add_odd hc)
    exact ⟨a, u, v, by linarith⟩

/-- `⟨1,1,2⟩` represents `n` whenever `2n` is a sum of three squares. -/
theorem repr_112_of_sum3sq_double {n : ℤ}
    (h : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = 2 * n) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 = n := by
  obtain ⟨u, v, w, huvw⟩ := h
  rcases Int.even_or_odd u with hu | hu <;>
    rcases Int.even_or_odd v with hv | hv <;>
      rcases Int.even_or_odd w with hw | hw
  · -- all even: `n = 2(a²+b²+c²) = (a+b)² + (a−b)² + 2c²`
    obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv; obtain ⟨c, rfl⟩ := hw
    exact ⟨a + b, a - b, c, by linarith⟩
  · -- u, v even, w odd: parity contradiction
    obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv; obtain ⟨c, rfl⟩ := hw
    exact (no_4k1_two (a ^ 2 + b ^ 2 + c ^ 2 + c) n
      (by linear_combination huvw)).elim
  · obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv; obtain ⟨c, rfl⟩ := hw
    exact (no_4k1_two (a ^ 2 + b ^ 2 + b + c ^ 2) n
      (by linear_combination huvw)).elim
  · -- u even, v w odd: pair (v, w)
    obtain ⟨a, rfl⟩ := hu; obtain ⟨p, rfl⟩ := hv; obtain ⟨q, rfl⟩ := hw
    exact ⟨p + q + 1, p - q, a, by linarith⟩
  · obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv; obtain ⟨c, rfl⟩ := hw
    exact (no_4k1_two (a ^ 2 + a + b ^ 2 + c ^ 2) n
      (by linear_combination huvw)).elim
  · -- u w odd, v even: pair (u, w)
    obtain ⟨p, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv; obtain ⟨q, rfl⟩ := hw
    exact ⟨p + q + 1, p - q, b, by linarith⟩
  · -- u v odd, w even: pair (u, v)
    obtain ⟨p, rfl⟩ := hu; obtain ⟨q, rfl⟩ := hv; obtain ⟨c, rfl⟩ := hw
    exact ⟨p + q + 1, p - q, c, by linarith⟩
  · -- all odd: parity contradiction
    obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv; obtain ⟨c, rfl⟩ := hw
    exact (no_4k3_two (a ^ 2 + a + b ^ 2 + b + c ^ 2 + c) n
      (by linear_combination huvw)).elim

/-- **Representation theorem for `x² + y² + 2z²`** (sufficiency): if `2n`
avoids `4^a(8b+7)` then `n` is represented. -/
theorem represents_112 (n : ℕ) (hn : 0 < n)
    (h : ∀ a b : ℕ, 2 * n ≠ 4 ^ a * (8 * b + 7)) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 = (n : ℤ) := by
  have h3 := Ankeny.sum_three_squares (2 * n) (by omega) h
  refine repr_112_of_sum3sq_double ?_
  obtain ⟨x, y, z, hxyz⟩ := h3
  exact ⟨x, y, z, by push_cast at hxyz ⊢; linarith⟩

/-- **Representation theorem for `x² + 2y² + 2z²`** (sufficiency): if `n`
avoids `4^a(8b+7)` then `n` is represented. -/
theorem represents_122 (n : ℕ) (hn : 0 < n)
    (h : ∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 = (n : ℤ) :=
  repr_122_of_sum3sq (Ankeny.sum_three_squares n hn h)

/-! ### §18  Avoidance certificates and the leaf ⟨1,1,1,2⟩ -/

/-- If `u ≢ 0 (mod 4)` and `u ≢ 7 (mod 8)` then `u` avoids `4^a(8b+7)`. -/
theorem avoids_of_mod (u : ℕ) (h4 : u % 4 ≠ 0) (h8 : u % 8 ≠ 7) :
    ∀ a b : ℕ, u ≠ 4 ^ a * (8 * b + 7) := by
  intro a b hab
  cases a with
  | zero =>
    rw [pow_zero, one_mul] at hab
    omega
  | succ a' =>
    have h : u = 4 * (4 ^ a' * (8 * b + 7)) := by rw [hab]; ring
    omega

/-- Avoidance ascends along multiplication by 4. -/
theorem avoids_four_mul (v : ℕ) (h : ∀ a b : ℕ, v ≠ 4 ^ a * (8 * b + 7)) :
    ∀ a b : ℕ, 4 * v ≠ 4 ^ a * (8 * b + 7) := by
  intro a b hab
  cases a with
  | zero =>
    rw [pow_zero, one_mul] at hab
    omega
  | succ a' =>
    have h4 : 4 * v = 4 * (4 ^ a' * (8 * b + 7)) := by rw [hab]; ring
    exact h a' b (by omega)

theorem repr112_odd (u : ℕ) (hu : u % 2 = 1) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 = (u : ℤ) :=
  represents_112 u (by omega) (avoids_of_mod (2 * u) (by omega) (by omega))

/-- Every odd number is represented by `x² + 2y² + 4z²`. -/
theorem repr_124_odd (u : ℕ) (hu : u % 2 = 1) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 4 * z ^ 2 = (u : ℤ) := by
  obtain ⟨x, y, z, h⟩ := repr112_odd u hu
  rcases Int.even_or_odd x with ⟨a, rfl⟩ | ⟨a, hx⟩
  · exact ⟨y, z, a, by linear_combination h⟩
  · rcases Int.even_or_odd y with ⟨b, rfl⟩ | ⟨b, hy⟩
    · exact ⟨x, z, b, by linear_combination h⟩
    · exfalso
      have h2 : (2 : ℤ) * (2 * a ^ 2 + 2 * a + 2 * b ^ 2 + 2 * b + 1 + z ^ 2)
          = (u : ℤ) := by
        linear_combination h - (x + 2 * a + 1) * hx - (y + 2 * b + 1) * hy
      omega

end Ternary
open MeasureTheory in
theorem exists_int_point_of_det {M : Matrix (Fin 3) (Fin 3) ℝ} {lam : ℝ}
    (hlam : 0 < lam)
    (hdetne : LinearMap.det (Matrix.toLin' M) ≠ 0)
    (hvol : 8 * |LinearMap.det (Matrix.toLin' M)|
        < Real.sqrt lam ^ 3
          * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1))) :
    ∃ v : Fin 3 → ℤ, ¬(v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) ∧
      (M.mulVec (fun i => (v i : ℝ)) 0) ^ 2
        + (M.mulVec (fun i => (v i : ℝ)) 1) ^ 2
        + (M.mulVec (fun i => (v i : ℝ)) 2) ^ 2 < lam := by
  classical
  have hrpos : (0 : ℝ) < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have habs : (0 : ℝ) < |LinearMap.det (Matrix.toLin' M)| := abs_pos.mpr hdetne
  have hs₀ball : {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < lam}
      = (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
          Metric.ball 0 (Real.sqrt lam) := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    rw [EuclideanSpace.norm_eq]
    have hcoords : ∀ i : Fin 3,
        ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3)) i‖ = |v i| := fun i => rfl
    simp only [hcoords, Fin.sum_univ_three, sq_abs]
    rw [Real.sqrt_lt_sqrt_iff (by positivity)]
  have hs₀vol : volume {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < lam}
      = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt lam)) := by
    rw [hs₀ball]
    exact (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet
  have hs₀conv : Convex ℝ {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < lam} := by
    rw [hs₀ball]
    exact Convex.linear_preimage
      (f := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap)
      (convex_ball 0 _)
  set S : Set (Fin 3 → ℝ) :=
    ⇑(Matrix.toLin' M) ⁻¹'
      {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < lam} with hSdef
  have hSconv : Convex ℝ S := Convex.linear_preimage hs₀conv (Matrix.toLin' M)
  have hSsymm : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    simp only [hSdef, Set.mem_preimage, map_neg, Set.mem_setOf_eq, Pi.neg_apply,
      neg_sq] at hx ⊢
    exact hx
  have hSvol : volume S
      = ENNReal.ofReal (|LinearMap.det (Matrix.toLin' M)|⁻¹)
        * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt lam)) := by
    rw [hSdef, Measure.addHaar_preimage_linearMap volume hdetne, hs₀vol, abs_inv]
  have hfund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) volume
  have hvolF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have hone : (Matrix.of ⇑(Pi.basisFun ℝ (Fin 3)))
        = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [hone, Matrix.det_one]
    simp
  have hballvol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3))
        (Real.sqrt lam))
      = ENNReal.ofReal (Real.sqrt lam ^ 3
          * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1))) := by
    rw [EuclideanSpace.volume_ball]
    rw [← ENNReal.ofReal_pow hrpos.le, ← ENNReal.ofReal_mul (by positivity)]
    norm_num [Fintype.card_fin]
  have hineq : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)))
      * 2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume S := by
    rw [hvolF, one_mul, hSvol, hballvol, ← ENNReal.ofReal_mul (by positivity)]
    have hrank : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
      simp
    rw [hrank, show ((2 : ENNReal) ^ 3) = ENNReal.ofReal 8 by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ENNReal.ofReal_pow (by norm_num)]
      norm_num]
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    rw [lt_inv_mul_iff₀ habs]
    linarith
  haveI : Countable
      ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))).toAddSubgroup :=
    (inferInstance :
      Countable ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))))
  obtain ⟨x, hx0, hxS⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund hSsymm hSconv hineq
  have hxmem : (x : Fin 3 → ℝ)
      ∈ Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3))) := by
    have := x.2
    rwa [Submodule.mem_toAddSubgroup] at this
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hxmem
  have hxfun : ∀ j, (x : Fin 3 → ℝ) j = (v j : ℝ) := by
    intro j
    rw [← hv]
    simp [Pi.basisFun_apply, Pi.single_apply, zsmul_eq_mul]
  have hfuneq : (fun i => ((v i : ℤ) : ℝ)) = (x : Fin 3 → ℝ) := by
    funext j
    rw [hxfun j]
  refine ⟨v, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    apply hx0
    have hcoe : (x : Fin 3 → ℝ) = 0 := by
      funext j
      rw [hxfun j]
      fin_cases j <;> simp [h0, h1, h2]
    exact (ZeroMemClass.coe_eq_zero).mp hcoe
  · have hxS' := hxS
    rw [hSdef, Set.mem_preimage, Matrix.toLin'_apply, Set.mem_setOf_eq] at hxS'
    rw [hfuneq]
    exact hxS'

end HejdaKala.Kitamura

namespace HejdaKala.Kitamura
open Matrix
namespace Ankeny113

open Ankeny

/-- Machine I linear form: `R = t(cx + By) + 2m·z`. -/
def formR1 (m c B t x y z : ℤ) : ℤ := t * (c * x + B * y) + 2 * m * z

/-- Machine I ternary form: `Q₁ = 3R² + ψ`; every value is `≡ 0 (mod 4m)`. -/
def formQ1 (m c B h' t x y z : ℤ) : ℤ :=
  3 * formR1 m c B t x y z ^ 2 + formPsi c B h' x y

/-- Machine II linear form: `R = t(cx + by) + 2u·z`. -/
def formR2 (u c b t x y z : ℤ) : ℤ := t * (c * x + b * y) + 2 * u * z

/-- Machine II ternary form: `Q₂ = R² + 3ψ`; every value is `≡ 0 (mod 4u)`. -/
def formQ2 (u c b h' t x y z : ℤ) : ℤ :=
  formR2 u c b t x y z ^ 2 + 3 * formPsi c b h' x y

theorem formQ1_pos {m c B h' t : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = B ^ 2 + 12 * m) {x y z : ℤ}
    (hxyz : ¬(x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < formQ1 m c B h' t x y z := by
  have h12 : (0 : ℤ) < 12 * m := by linarith
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    have hz : z ≠ 0 := fun hz => hxyz ⟨rfl, rfl, hz⟩
    have hQ : formQ1 m c B h' t 0 0 z = 3 * (2 * m * z) ^ 2 := by
      unfold formQ1 formR1 formPsi
      ring
    rw [hQ]
    have hmz : 2 * m * z ≠ 0 := mul_ne_zero (by positivity) hz
    rcases lt_or_gt_of_ne hmz with h' | h' <;> nlinarith
  · have hxy' : x ≠ 0 ∨ y ≠ 0 := by tauto
    have h1 := formPsi_pos hc h12 hch hxy'
    have h2 := sq_nonneg (formR1 m c B t x y z)
    unfold formQ1
    linarith

theorem formQ2_pos {u c b h' t : ℤ} (hc : 0 < c) (hu : 0 < u)
    (hch : c * h' = b ^ 2 + 4 * u) {x y z : ℤ}
    (hxyz : ¬(x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < formQ2 u c b h' t x y z := by
  have h4 : (0 : ℤ) < 4 * u := by linarith
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    have hz : z ≠ 0 := fun hz => hxyz ⟨rfl, rfl, hz⟩
    have hQ : formQ2 u c b h' t 0 0 z = (2 * u * z) ^ 2 := by
      unfold formQ2 formR2 formPsi
      ring
    rw [hQ]
    have hmz : 2 * u * z ≠ 0 := mul_ne_zero (by positivity) hz
    rcases lt_or_gt_of_ne hmz with h' | h' <;> nlinarith
  · have hxy' : x ≠ 0 ∨ y ≠ 0 := by tauto
    have h1 := formPsi_pos hc h4 hch hxy'
    have h2 := sq_nonneg (formR2 u c b t x y z)
    unfold formQ2
    linarith

/-- `4m` divides every value of `Q₁`, given `4m ∣ 3ct² + 1`. -/
theorem mu_dvd_formQ1 {m c B h' t : ℤ} (hch : c * h' = B ^ 2 + 12 * m)
    (hmt : 4 * m ∣ 3 * c * t ^ 2 + 1) (hcm : IsCoprime c (4 * m)) (x y z : ℤ) :
    4 * m ∣ formQ1 m c B h' t x y z := by
  obtain ⟨k, hk⟩ := hmt
  have hdvd : 4 * m ∣ c * formQ1 m c B h' t x y z := by
    refine ⟨k * (c * x + B * y) ^ 2 + 3 * c * t * (c * x + B * y) * z
      + 3 * c * m * z ^ 2 + 3 * y ^ 2, ?_⟩
    unfold formQ1 formR1 formPsi
    linear_combination ((c * x + B * y) ^ 2) * hk + y ^ 2 * hch
  exact hcm.symm.dvd_of_dvd_mul_left hdvd

/-- `4u` divides every value of `Q₂`, given `4u ∣ ct² + 3`. -/
theorem mu_dvd_formQ2 {u c b h' t : ℤ} (hch : c * h' = b ^ 2 + 4 * u)
    (hut : 4 * u ∣ c * t ^ 2 + 3) (hcu : IsCoprime c (4 * u)) (x y z : ℤ) :
    4 * u ∣ formQ2 u c b h' t x y z := by
  obtain ⟨k, hk⟩ := hut
  have hdvd : 4 * u ∣ c * formQ2 u c b h' t x y z := by
    refine ⟨k * (c * x + b * y) ^ 2 + c * t * (c * x + b * y) * z
      + c * u * z ^ 2 + 3 * y ^ 2, ?_⟩
    unfold formQ2 formR2 formPsi
    linear_combination ((c * x + b * y) ^ 2) * hk + 3 * y ^ 2 * hch
  exact hcu.symm.dvd_of_dvd_mul_left hdvd

/-- Sandwich: a positive multiple of `μ` with `2v < 5μ` is `μ` or `2μ`. -/
theorem eq_mu_or_two_mu {μ v : ℤ} (hμ : 0 < μ) (hv : μ ∣ v)
    (h0 : 0 < v) (h2 : 2 * v < 5 * μ) : v = μ ∨ v = 2 * μ := by
  obtain ⟨k, rfl⟩ := hv
  have h1 : 1 ≤ k := by nlinarith
  have hk2 : k < 3 := by nlinarith
  interval_cases k
  · exact Or.inl (by ring)
  · exact Or.inr (by ring)

/-- Machine I mod-3 identity: `c·Q₁ = A² + 3·(…)` with `A = cx + By`. -/
theorem cQ1_eq_sq_add_three {m c B h' t : ℤ} (hch : c * h' = B ^ 2 + 12 * m)
    (x y z : ℤ) :
    c * formQ1 m c B h' t x y z
      = (c * x + B * y) ^ 2
        + 3 * (c * t ^ 2 * (c * x + B * y) ^ 2
          + 4 * c * t * (c * x + B * y) * m * z + 4 * c * m ^ 2 * z ^ 2
          + 4 * m * y ^ 2) := by
  unfold formQ1 formR1 formPsi
  linear_combination y ^ 2 * hch

private lemma zmod3_no_sq_eq_two : ∀ a : ZMod 3, a ^ 2 ≠ 2 := by decide

private lemma zmod3_sq_of_ne_zero (a : ZMod 3) (ha : a ≠ 0) : a ^ 2 = 1 := by
  revert ha; revert a; decide

/-- The `8m`-kill, machine I: with `c ≡ m (mod 3)` and `3 ∤ m`,
no value of `Q₁` equals `8m`. -/
theorem formQ1_ne_eight_mul {m c B h' t : ℤ}
    (hch : c * h' = B ^ 2 + 12 * m)
    (hc3 : ((c : ZMod 3)) = ((m : ℤ) : ZMod 3))
    (hm3 : ((m : ℤ) : ZMod 3) ≠ 0) (x y z : ℤ) :
    formQ1 m c B h' t x y z ≠ 8 * m := by
  intro hQ
  have hkey := cQ1_eq_sq_add_three (t := t) hch x y z
  rw [hQ] at hkey
  have hcast := congrArg (fun w : ℤ => (w : ZMod 3)) hkey
  push_cast at hcast
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3, zero_mul, add_zero] at hcast
  -- hcast : c * (8 * m) = (c x + B y)^2  in ZMod 3
  rw [hc3] at hcast
  have h8 : (8 : ZMod 3) = 2 := by decide
  rw [h8] at hcast
  have hm2 : ((m : ℤ) : ZMod 3) ^ 2 = 1 := zmod3_sq_of_ne_zero _ hm3
  exact zmod3_no_sq_eq_two
    ((m : ZMod 3) * (x : ZMod 3) + (B : ZMod 3) * (y : ZMod 3))
    (by linear_combination -hcast + 2 * hm2)

/-- The `8u`-kill, machine II: with `u ≡ 1 (mod 3)`,
no value of `Q₂` equals `8u`. -/
theorem formQ2_ne_eight_mul {u c b h' t : ℤ}
    (hu3 : ((u : ℤ) : ZMod 3) = 1) (x y z : ℤ) :
    formQ2 u c b h' t x y z ≠ 8 * u := by
  intro hQ
  have hkey : formR2 u c b t x y z ^ 2 + 3 * formPsi c b h' x y = 8 * u := hQ
  have hcast := congrArg (fun w : ℤ => (w : ZMod 3)) hkey
  push_cast at hcast
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3, zero_mul, add_zero] at hcast
  rw [hu3] at hcast
  have h8 : (8 : ZMod 3) * 1 = 2 := by decide
  rw [h8] at hcast
  exact zmod3_no_sq_eq_two _ hcast

/-- Value extraction, machine I: a nonzero point with `2Q₁ < 5·(4m)`
has `Q₁ = 4m` exactly. -/
theorem formQ1_eq_mu {m c B h' t : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = B ^ 2 + 12 * m)
    (hmt : 4 * m ∣ 3 * c * t ^ 2 + 1) (hcm : IsCoprime c (4 * m))
    (hc3 : ((c : ZMod 3)) = ((m : ℤ) : ZMod 3))
    (hm3 : ((m : ℤ) : ZMod 3) ≠ 0)
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : 2 * formQ1 m c B h' t x y z < 5 * (4 * m)) :
    formQ1 m c B h' t x y z = 4 * m := by
  have hμ : (0 : ℤ) < 4 * m := by linarith
  rcases eq_mu_or_two_mu hμ (mu_dvd_formQ1 hch hmt hcm x y z)
    (formQ1_pos hc hm hch (t := t) hne) hlt with h | h
  · exact h
  · exfalso
    exact formQ1_ne_eight_mul hch hc3 hm3 x y z (by linarith [h])

/-- Value extraction, machine II: a nonzero point with `2Q₂ < 5·(4u)`
has `Q₂ = 4u` exactly. -/
theorem formQ2_eq_mu {u c b h' t : ℤ} (hc : 0 < c) (hu : 0 < u)
    (hch : c * h' = b ^ 2 + 4 * u)
    (hut : 4 * u ∣ c * t ^ 2 + 3) (hcu : IsCoprime c (4 * u))
    (hu3 : ((u : ℤ) : ZMod 3) = 1)
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : 2 * formQ2 u c b h' t x y z < 5 * (4 * u)) :
    formQ2 u c b h' t x y z = 4 * u := by
  have hμ : (0 : ℤ) < 4 * u := by linarith
  rcases eq_mu_or_two_mu hμ (mu_dvd_formQ2 hch hut hcu x y z)
    (formQ2_pos hc hu hch (t := t) hne) hlt with h | h
  · exact h
  · exfalso
    exact formQ2_ne_eight_mul hu3 x y z (by linarith [h])

/-! ### §35b  The elementary 4-descents

`4m = 3R² + X² + Y²` descends to `m = a² + b² + 3c²`, and
`4u = R² + 3X² + 3Y²` descends to `u = a² + 3b² + 3c²`.  The engine: for an
odd pair `(X, R)`, one of `(X±3R)/2, (X∓R)/2` is an even pair representing
`X² + 3R²`; everything else is parity bookkeeping (omega on square atoms). -/

private theorem descent_I_oo {m R X Y : ℤ} (h : 3 * R ^ 2 + X ^ 2 + Y ^ 2 = 4 * m)
    (hR : Odd R) (hX : Odd X) (hY : Even Y) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + 3 * c ^ 2 = m := by
  obtain ⟨t, rfl⟩ := hY
  obtain ⟨a, ha⟩ := hR
  obtain ⟨b, hb⟩ := hX
  rcases Int.even_or_odd (a + b) with ⟨j, hj⟩ | ⟨j, hj⟩
  · -- `4 ∣ X − R`, write `X = R + 4k`
    have hk : X = R + 4 * (j - a) := by omega
    refine ⟨R + (j - a), t, j - a, ?_⟩
    have h4 : 4 * ((R + (j - a)) ^ 2 + t ^ 2 + 3 * (j - a) ^ 2) = 4 * m := by
      linear_combination h - (X + R + 4 * (j - a)) * hk
    omega
  · -- `4 ∣ X + R`, write `X = 4k − R`
    have hk : X = 4 * (j + 1) - R := by omega
    refine ⟨R - (j + 1), t, j + 1, ?_⟩
    have h4 : 4 * ((R - (j + 1)) ^ 2 + t ^ 2 + 3 * (j + 1) ^ 2) = 4 * m := by
      linear_combination h - (X - R + 4 * (j + 1)) * hk
    omega

/-- **Descent I.** `4m = 3R² + X² + Y²` implies `m = a² + b² + 3c²`. -/
theorem descent_I {m R X Y : ℤ} (h : 3 * R ^ 2 + X ^ 2 + Y ^ 2 = 4 * m) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + 3 * c ^ 2 = m := by
  rcases Int.even_or_odd R with ⟨r, rfl⟩ | hR
  · rcases Int.even_or_odd X with ⟨s, rfl⟩ | ⟨s, hs⟩
    · rcases Int.even_or_odd Y with ⟨t, rfl⟩ | ⟨t, ht⟩
      · refine ⟨s, t, r, ?_⟩
        have h4 : 4 * (s ^ 2 + t ^ 2 + 3 * r ^ 2) = 4 * m := by linear_combination h
        omega
      · exfalso
        subst ht
        have hexp : 12 * r ^ 2 + 4 * s ^ 2 + (4 * t ^ 2 + 4 * t + 1) = 4 * m := by
          linear_combination h
        omega
    · subst hs
      rcases Int.even_or_odd Y with ⟨t, rfl⟩ | ⟨t, ht⟩
      · exfalso
        have hexp : 12 * r ^ 2 + (4 * s ^ 2 + 4 * s + 1) + 4 * t ^ 2 = 4 * m := by
          linear_combination h
        omega
      · exfalso
        subst ht
        have hexp : 12 * r ^ 2 + (4 * s ^ 2 + 4 * s + 1)
            + (4 * t ^ 2 + 4 * t + 1) = 4 * m := by
          linear_combination h
        omega
  · rcases Int.even_or_odd X with ⟨s, hs⟩ | hX
    · -- X even: Y must be odd, swap X and Y
      rcases Int.even_or_odd Y with ⟨t, rfl⟩ | hY
      · exfalso
        obtain ⟨r, rfl⟩ := hR
        subst hs
        have hexp : (12 * r ^ 2 + 12 * r + 3) + 4 * s ^ 2 + 4 * t ^ 2 = 4 * m := by
          linear_combination h
        omega
      · exact descent_I_oo (by linear_combination h) hR hY ⟨s, hs⟩
    · rcases Int.even_or_odd Y with hY | ⟨t, ht⟩
      · exact descent_I_oo h hR hX hY
      · exfalso
        obtain ⟨r, rfl⟩ := hR
        obtain ⟨s, rfl⟩ := hX
        subst ht
        have hexp : (12 * r ^ 2 + 12 * r + 3) + (4 * s ^ 2 + 4 * s + 1)
            + (4 * t ^ 2 + 4 * t + 1) = 4 * m := by
          linear_combination h
        omega

private theorem descent_II_oo {u R X Y : ℤ} (h : R ^ 2 + 3 * X ^ 2 + 3 * Y ^ 2 = 4 * u)
    (hR : Odd R) (hX : Odd X) (hY : Even Y) :
    ∃ a b c : ℤ, a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 = u := by
  obtain ⟨t, rfl⟩ := hY
  obtain ⟨a, ha⟩ := hR
  obtain ⟨b, hb⟩ := hX
  rcases Int.even_or_odd (a + b) with ⟨j, hj⟩ | ⟨j, hj⟩
  · -- `4 ∣ R − X`, write `R = X + 4k`
    have hk : R = X + 4 * (a - j) := by omega
    refine ⟨X + (a - j), a - j, t, ?_⟩
    have h4 : 4 * ((X + (a - j)) ^ 2 + 3 * (a - j) ^ 2 + 3 * t ^ 2) = 4 * u := by
      linear_combination h - (R + X + 4 * (a - j)) * hk
    omega
  · -- `4 ∣ R + X`, write `R = 4k − X`
    have hk : R = 4 * (j + 1) - X := by omega
    refine ⟨X - (j + 1), j + 1, t, ?_⟩
    have h4 : 4 * ((X - (j + 1)) ^ 2 + 3 * (j + 1) ^ 2 + 3 * t ^ 2) = 4 * u := by
      linear_combination h - (R - X + 4 * (j + 1)) * hk
    omega

/-- **Descent II.** `4u = R² + 3X² + 3Y²` implies `u = a² + 3b² + 3c²`. -/
theorem descent_II {u R X Y : ℤ} (h : R ^ 2 + 3 * X ^ 2 + 3 * Y ^ 2 = 4 * u) :
    ∃ a b c : ℤ, a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 = u := by
  rcases Int.even_or_odd R with ⟨r, rfl⟩ | hR
  · rcases Int.even_or_odd X with ⟨s, rfl⟩ | ⟨s, hs⟩
    · rcases Int.even_or_odd Y with ⟨t, rfl⟩ | ⟨t, ht⟩
      · refine ⟨r, s, t, ?_⟩
        have h4 : 4 * (r ^ 2 + 3 * s ^ 2 + 3 * t ^ 2) = 4 * u := by
          linear_combination h
        omega
      · exfalso
        subst ht
        have hexp : 4 * r ^ 2 + 12 * s ^ 2 + (12 * t ^ 2 + 12 * t + 3) = 4 * u := by
          linear_combination h
        omega
    · subst hs
      rcases Int.even_or_odd Y with ⟨t, rfl⟩ | ⟨t, ht⟩
      · exfalso
        have hexp : 4 * r ^ 2 + (12 * s ^ 2 + 12 * s + 3) + 12 * t ^ 2 = 4 * u := by
          linear_combination h
        omega
      · exfalso
        subst ht
        have hexp : 4 * r ^ 2 + (12 * s ^ 2 + 12 * s + 3)
            + (12 * t ^ 2 + 12 * t + 3) = 4 * u := by
          linear_combination h
        omega
  · rcases Int.even_or_odd X with ⟨s, hs⟩ | hX
    · rcases Int.even_or_odd Y with ⟨t, rfl⟩ | hY
      · exfalso
        obtain ⟨r, rfl⟩ := hR
        subst hs
        have hexp : (4 * r ^ 2 + 4 * r + 1) + 12 * s ^ 2 + 12 * t ^ 2 = 4 * u := by
          linear_combination h
        omega
      · exact descent_II_oo (by linear_combination h) hR hY ⟨s, hs⟩
    · rcases Int.even_or_odd Y with hY | ⟨t, ht⟩
      · exact descent_II_oo h hR hX hY
      · exfalso
        obtain ⟨r, rfl⟩ := hR
        obtain ⟨s, rfl⟩ := hX
        subst ht
        have hexp : (4 * r ^ 2 + 4 * r + 1) + (12 * s ^ 2 + 12 * s + 3)
            + (12 * t ^ 2 + 12 * t + 3) = 4 * u := by
          linear_combination h
        omega

/-! ### §35c  The two-squares endgame cores

Clones of §13 `core_of_minkowski_point`.  At a nonzero point of the
Minkowski body, the value is exactly `μ`; the binary part is a sum of two
squares because every prime `p ≡ 3 (mod 4)` divides it to even order:
the `p ∣ m` branch dies by squarefree cancellation (`c ≡ 3y²` resp.
`c ≡ 3y²` against the automatic `−3c ≡ (3ct)²`/`(ct)²·(−3)` square),
and the `p ∤ m` branch feeds the §12 descent lemma with parameter `12m`
resp. `4u`. -/

/-- Machine I core: from the arithmetic data and a Minkowski point,
`4m = 3R² + X² + Y²`. -/
theorem core_I {m : ℕ} (hm : 0 < m) (hsf : Squarefree m) (hm3 : ¬ 3 ∣ m)
    {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    {c B h' t : ℤ} (hcq : c = (q : ℤ))
    (hch : c * h' = B ^ 2 + 12 * (m : ℤ))
    (hmt : 4 * (m : ℤ) ∣ 3 * c * t ^ 2 + 1)
    (hcm : IsCoprime c (4 * (m : ℤ)))
    (hc3 : (c : ZMod 3) = (((m : ℕ) : ℤ) : ZMod 3))
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : formQ1 (m : ℤ) c B h' t x y z < 10 * (m : ℤ)) :
    ∃ R X Y : ℤ, 3 * R ^ 2 + X ^ 2 + Y ^ 2 = 4 * (m : ℤ) := by
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hc : 0 < c := by
    rw [hcq]
    exact_mod_cast hq.pos
  have hm30 : (((m : ℕ) : ℤ) : ZMod 3) ≠ 0 := by
    intro h0
    apply hm3
    have h1 : (3 : ℤ) ∣ ((m : ℕ) : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0
    exact_mod_cast h1
  have hQm : formQ1 (m : ℤ) c B h' t x y z = 4 * (m : ℤ) :=
    formQ1_eq_mu hc hmZ hch hmt hcm hc3 hm30 hne (by linarith)
  set v : ℤ := formPsi c B h' x y with hvd
  set R₁ : ℤ := formR1 (m : ℤ) c B t x y z with hRd
  have hv : 3 * R₁ ^ 2 + v = 4 * (m : ℤ) := by rw [hRd, hvd]; exact hQm
  have hcpsi : c * v = (c * x + B * y) ^ 2 + 12 * (m : ℤ) * y ^ 2 := by
    rw [hvd]; exact c_mul_formPsi hch x y
  have hv0 : 0 ≤ v := by
    rw [hvd]; exact formPsi_nonneg hc (by linarith) hch x y
  have hVv : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg hv0
  have h2sq : ∃ X Y : ℕ, v.toNat = X ^ 2 + Y ^ 2 := by
    rw [Nat.eq_sq_add_sq_iff]
    intro p hpmem hp43
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    haveI : Fact p.Prime := ⟨hpp⟩
    have hpV : p ∣ v.toNat := Nat.dvd_of_mem_primeFactors hpmem
    have hV0 : v.toNat ≠ 0 := (Nat.mem_primeFactors.mp hpmem).2.2
    have hp2 : p ≠ 2 := by omega
    have hpq : p ≠ q := by intro h; rw [h] at hp43; omega
    have hppZ : Prime ((p : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have hpvZ : ((p : ℕ) : ℤ) ∣ v := by
      have h := Int.natCast_dvd_natCast.mpr hpV
      rwa [hVv] at h
    have hpc : ¬ ((p : ℕ) : ℤ) ∣ c := by
      rw [hcq]
      intro hdvd
      have hq' : p ∣ q := by exact_mod_cast hdvd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp hq')
    have hp3 : p ≠ 3 := by
      intro rfl3
      subst rfl3
      have h3v : (3 : ℤ) ∣ v := by exact_mod_cast hpvZ
      have h3m : (3 : ℤ) ∣ 4 * (m : ℤ) := by
        have : (3 : ℤ) ∣ 3 * R₁ ^ 2 + v := dvd_add ⟨R₁ ^ 2, by ring⟩ h3v
        rwa [hv] at this
      have h3mN : (3 : ℤ) ∣ (m : ℤ) := by omega
      exact hm3 (by exact_mod_cast h3mN)
    by_cases hpm : p ∣ m
    · -- impossible branch: cancellation gives `c ≡ 3y²`, against `−3c` square
      exfalso
      have hpmZ : ((p : ℕ) : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpm
      have hpR : ((p : ℕ) : ℤ) ∣ R₁ := by
        have hp3Z : ¬ ((p : ℕ) : ℤ) ∣ (3 : ℤ) := by
          intro hd
          have h3' : p ∣ 3 := by exact_mod_cast hd
          exact hp3 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h3')
        have hd32 : ((p : ℕ) : ℤ) ∣ 3 * R₁ ^ 2 := by
          have hRe : 3 * R₁ ^ 2 = 4 * (m : ℤ) - v := by rw [← hv]; ring
          rw [hRe]
          exact dvd_sub (Dvd.dvd.mul_left hpmZ 4) hpvZ
        rcases hppZ.dvd_mul.mp hd32 with h3 | hR2
        · exact absurd h3 hp3Z
        · exact hppZ.dvd_of_dvd_pow (n := 2) hR2
      have hpA : ((p : ℕ) : ℤ) ∣ (c * x + B * y) := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hAe : (c * x + B * y) ^ 2 = c * v - 12 * (m : ℤ) * y ^ 2 := by
          rw [hcpsi]; ring
        rw [hAe]
        exact dvd_sub (Dvd.dvd.mul_left hpvZ c)
          ((hpmZ.mul_left 12).mul_right (y ^ 2))
      obtain ⟨m₁, hm₁⟩ := hpm
      have hpm₁ : ¬ p ∣ m₁ := by
        rintro ⟨k, hk⟩
        have hu := Nat.isUnit_iff.mp (hsf p ⟨k, by rw [hm₁, hk]; ring⟩)
        have h2le := hpp.two_le
        omega
      obtain ⟨R', hR'⟩ := hpR
      obtain ⟨A', hA'⟩ := hpA
      have hmZcast : (m : ℤ) = ((p : ℕ) : ℤ) * ((m₁ : ℕ) : ℤ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hm₁
      have hpne : ((p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
      have hcancel : 4 * ((m₁ : ℕ) : ℤ) * (c - 3 * y ^ 2)
          = ((p : ℕ) : ℤ) * (3 * c * R' ^ 2 + A' ^ 2) := by
        refine mul_left_cancel₀ hpne ?_
        linear_combination (-c) * hv + hcpsi
          + (3 * c * (R₁ + ((p : ℕ) : ℤ) * R')) * hR'
          + ((c * x + B * y) + ((p : ℕ) : ℤ) * A') * hA'
          + (-(4 * c - 12 * y ^ 2)) * hmZcast
      have hdvd2 : ((p : ℕ) : ℤ) ∣ (c - 3 * y ^ 2) := by
        rcases hppZ.dvd_mul.mp ⟨3 * c * R' ^ 2 + A' ^ 2, hcancel⟩ with h | h
        · rcases hppZ.dvd_mul.mp h with h4 | hm₁'
          · exfalso
            have h4' : p ∣ 4 := by exact_mod_cast h4
            have h2' : p ∣ 2 := hpp.dvd_of_dvd_pow
              (n := 2) (by rwa [show (2 : ℕ) ^ 2 = 4 by norm_num])
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h2')
          · exact absurd (Int.natCast_dvd_natCast.mp hm₁') hpm₁
        · exact h
      have hsq3c : IsSquare ((3 * c : ℤ) : ZMod p) := by
        have h0 : ((c - 3 * y ^ 2 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd2
        push_cast at h0 ⊢
        exact ⟨3 * ((y : ℤ) : ZMod p), by linear_combination 3 * h0⟩
      have hsqn3c : IsSquare ((-(3 * c) : ℤ) : ZMod p) := by
        have hpd : ((p : ℕ) : ℤ) ∣ 3 * c * t ^ 2 + 1 :=
          dvd_trans (Dvd.dvd.mul_left hpmZ 4) hmt
        have h0 : ((3 * c * t ^ 2 + 1 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
        push_cast at h0 ⊢
        exact ⟨3 * ((c : ℤ) : ZMod p) * ((t : ℤ) : ZMod p),
          by linear_combination (-(3 : ZMod p) * ((c : ℤ) : ZMod p)) * h0⟩
      have h3c0 : ((3 * c : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        have hd : ((p : ℕ) : ℤ) ∣ 3 * c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
        rcases hppZ.dvd_mul.mp hd with h3 | hc'
        · have h3' : p ∣ 3 := by exact_mod_cast h3
          exact hp3 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h3')
        · exact hpc hc'
      have hsqneg : IsSquare (-1 : ZMod p) := by
        have hmul := hsqn3c.mul hsq3c.inv
        have he : ((-(3 * c) : ℤ) : ZMod p) * (((3 * c : ℤ) : ZMod p))⁻¹ = -1 := by
          push_cast at h3c0 ⊢
          rw [neg_mul, mul_inv_cancel₀ h3c0]
        rwa [he] at hmul
      rw [ZMod.exists_sq_eq_neg_one_iff] at hsqneg
      exact hsqneg hp43
    · -- descent branch
      have hmp0 : ((12 * m : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have hd : p ∣ 12 * m := (CharP.cast_eq_zero_iff (ZMod p) p _).mp h0
        rcases (Nat.Prime.dvd_mul hpp).mp hd with h12 | hm'
        · have h12' : p ∣ 4 * 3 := by rwa [show (4 * 3 : ℕ) = 12 by norm_num]
          rcases (Nat.Prime.dvd_mul hpp).mp h12' with h4 | h3
          · have h2' : p ∣ 2 := hpp.dvd_of_dvd_pow
              (n := 2) (by rwa [show (2 : ℕ) ^ 2 = 4 by norm_num])
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h2')
          · exact hp3 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h3)
        · exact hpm hm'
      have hnsm : ¬ IsSquare (-((12 * m : ℕ)) : ZMod p) := by
        intro hsq
        have hsqm : IsSquare (((12 * m : ℕ)) : ZMod p) := by
          have hveq : ((v : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpvZ
          have hcast := congrArg (fun w : ℤ => (w : ZMod p)) hv
          push_cast at hcast
          refine ⟨3 * ((R₁ : ℤ) : ZMod p), ?_⟩
          push_cast
          linear_combination -3 * hcast + 3 * hveq
        have hone : IsSquare (-1 : ZMod p) := by
          have hmul := hsq.mul hsqm.inv
          have he : (-((12 * m : ℕ)) : ZMod p) * (((12 * m : ℕ)) : ZMod p)⁻¹ = -1 := by
            field_simp
          rwa [he] at hmul
        rw [ZMod.exists_sq_eq_neg_one_iff] at hone
        exact hone hp43
      have hcN : ((c.natAbs : ℕ) : ℤ) = c := Int.natAbs_of_nonneg hc.le
      have hEqN : c.natAbs * v.toNat
          = (c * x + B * y).natAbs ^ 2 + (12 * m) * y.natAbs ^ 2 := by
        have hcast : ((c.natAbs * v.toNat : ℕ) : ℤ)
            = (((c * x + B * y).natAbs ^ 2 + (12 * m) * y.natAbs ^ 2 : ℕ) : ℤ) := by
          push_cast
          rw [abs_of_nonneg hc.le, sq_abs, sq_abs, hVv]
          linarith [hcpsi]
        exact_mod_cast hcast
      have hcabs0 : c.natAbs ≠ 0 := by
        intro h0
        rw [Int.natAbs_eq_zero] at h0
        exact hc.ne' h0
      have hprod0 : c.natAbs * v.toNat ≠ 0 := Nat.mul_ne_zero hcabs0 hV0
      have heven := even_padicValNat_of_not_isSquare hnsm
        (c.natAbs * v.toNat) (c * x + B * y).natAbs y.natAbs hEqN hprod0
      have hpcabs : ¬ p ∣ c.natAbs := by
        intro hdvd
        exact hpc (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd))
      rw [padicValNat.mul hcabs0 hV0,
        padicValNat.eq_zero_of_not_dvd hpcabs, zero_add] at heven
      exact heven
  obtain ⟨X, Y, hXY⟩ := h2sq
  refine ⟨R₁, X, Y, ?_⟩
  have hvXY : v = (X : ℤ) ^ 2 + (Y : ℤ) ^ 2 := by
    rw [← hVv]
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hXY
  linarith [hv, hvXY]

/-- Machine II core: from the arithmetic data and a Minkowski point,
`4u = R² + 3X² + 3Y²`.  Here `p = 3` flows through the descent branch
(`3 ∤ 4u`), where `¬IsSquare(−4u mod 3)` holds because `u ≡ 1 (mod 3)` —
this is exactly where the excluded set `9^a(9b+6)` enters. -/
theorem core_II {u : ℕ} (hu : 0 < u) (hsf : Squarefree u) (hu3 : u % 3 = 1)
    {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    {c b h' t : ℤ} (hcq : c = (q : ℤ))
    (hch : c * h' = b ^ 2 + 4 * (u : ℤ))
    (hut : 4 * (u : ℤ) ∣ c * t ^ 2 + 3)
    (hcu : IsCoprime c (4 * (u : ℤ)))
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : formQ2 (u : ℤ) c b h' t x y z < 10 * (u : ℤ)) :
    ∃ R X Y : ℤ, R ^ 2 + 3 * X ^ 2 + 3 * Y ^ 2 = 4 * (u : ℤ) := by
  have huZ : (0 : ℤ) < (u : ℤ) := by exact_mod_cast hu
  have hc : 0 < c := by
    rw [hcq]
    exact_mod_cast hq.pos
  have hu3Z : (((u : ℕ) : ℤ) : ZMod 3) = 1 := by
    have h1 : ((u : ℕ) : ZMod 3) = ((u % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod u 3).symm
    rw [hu3] at h1
    push_cast at h1 ⊢
    rw [h1]
  have hQm : formQ2 (u : ℤ) c b h' t x y z = 4 * (u : ℤ) :=
    formQ2_eq_mu hc huZ hch hut hcu hu3Z hne (by linarith)
  set v : ℤ := formPsi c b h' x y with hvd
  set R₁ : ℤ := formR2 (u : ℤ) c b t x y z with hRd
  have hv : R₁ ^ 2 + 3 * v = 4 * (u : ℤ) := by rw [hRd, hvd]; exact hQm
  have hcpsi : c * v = (c * x + b * y) ^ 2 + 4 * (u : ℤ) * y ^ 2 := by
    rw [hvd]; exact c_mul_formPsi hch x y
  have hv0 : 0 ≤ v := by
    rw [hvd]; exact formPsi_nonneg hc (by linarith) hch x y
  have hVv : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg hv0
  have h2sq : ∃ X Y : ℕ, v.toNat = X ^ 2 + Y ^ 2 := by
    rw [Nat.eq_sq_add_sq_iff]
    intro p hpmem hp43
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    haveI : Fact p.Prime := ⟨hpp⟩
    have hpV : p ∣ v.toNat := Nat.dvd_of_mem_primeFactors hpmem
    have hV0 : v.toNat ≠ 0 := (Nat.mem_primeFactors.mp hpmem).2.2
    have hp2 : p ≠ 2 := by omega
    have hpq : p ≠ q := by intro h; rw [h] at hp43; omega
    have hppZ : Prime ((p : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have hpvZ : ((p : ℕ) : ℤ) ∣ v := by
      have h := Int.natCast_dvd_natCast.mpr hpV
      rwa [hVv] at h
    have hpc : ¬ ((p : ℕ) : ℤ) ∣ c := by
      rw [hcq]
      intro hdvd
      have hq' : p ∣ q := by exact_mod_cast hdvd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp hq')
    by_cases hpu : p ∣ u
    · -- impossible branch
      exfalso
      have hp3 : p ≠ 3 := by
        rintro rfl
        obtain ⟨k, hk⟩ := hpu
        omega
      have hpuZ : ((p : ℕ) : ℤ) ∣ (u : ℤ) := Int.natCast_dvd_natCast.mpr hpu
      have hpR : ((p : ℕ) : ℤ) ∣ R₁ := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hRe : R₁ ^ 2 = 4 * (u : ℤ) - 3 * v := by rw [← hv]; ring
        rw [hRe]
        exact dvd_sub (Dvd.dvd.mul_left hpuZ 4) (Dvd.dvd.mul_left hpvZ 3)
      have hpA : ((p : ℕ) : ℤ) ∣ (c * x + b * y) := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hAe : (c * x + b * y) ^ 2 = c * v - 4 * (u : ℤ) * y ^ 2 := by
          rw [hcpsi]; ring
        rw [hAe]
        exact dvd_sub (Dvd.dvd.mul_left hpvZ c)
          ((hpuZ.mul_left 4).mul_right (y ^ 2))
      obtain ⟨u₁, hu₁⟩ := hpu
      have hpu₁ : ¬ p ∣ u₁ := by
        rintro ⟨k, hk⟩
        have hunit := Nat.isUnit_iff.mp (hsf p ⟨k, by rw [hu₁, hk]; ring⟩)
        have h2le := hpp.two_le
        omega
      obtain ⟨R', hR'⟩ := hpR
      obtain ⟨A', hA'⟩ := hpA
      have huZcast : (u : ℤ) = ((p : ℕ) : ℤ) * ((u₁ : ℕ) : ℤ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hu₁
      have hpne : ((p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
      have hcancel : 4 * ((u₁ : ℕ) : ℤ) * (c - 3 * y ^ 2)
          = ((p : ℕ) : ℤ) * (c * R' ^ 2 + 3 * A' ^ 2) := by
        refine mul_left_cancel₀ hpne ?_
        linear_combination (-c) * hv + 3 * hcpsi
          + (c * (R₁ + ((p : ℕ) : ℤ) * R')) * hR'
          + (3 * ((c * x + b * y) + ((p : ℕ) : ℤ) * A')) * hA'
          + (-(4 * c - 12 * y ^ 2)) * huZcast
      have hdvd2 : ((p : ℕ) : ℤ) ∣ (c - 3 * y ^ 2) := by
        rcases hppZ.dvd_mul.mp ⟨c * R' ^ 2 + 3 * A' ^ 2, hcancel⟩ with h | h
        · rcases hppZ.dvd_mul.mp h with h4 | hu₁'
          · exfalso
            have h4' : p ∣ 4 := by exact_mod_cast h4
            have h2' : p ∣ 2 := hpp.dvd_of_dvd_pow
              (n := 2) (by rwa [show (2 : ℕ) ^ 2 = 4 by norm_num])
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h2')
          · exact absurd (Int.natCast_dvd_natCast.mp hu₁') hpu₁
        · exact h
      have hsq3c : IsSquare ((3 * c : ℤ) : ZMod p) := by
        have h0 : ((c - 3 * y ^ 2 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd2
        push_cast at h0 ⊢
        exact ⟨3 * ((y : ℤ) : ZMod p), by linear_combination 3 * h0⟩
      have hsqn3c : IsSquare ((-(3 * c) : ℤ) : ZMod p) := by
        have hpd : ((p : ℕ) : ℤ) ∣ c * t ^ 2 + 3 :=
          dvd_trans (Dvd.dvd.mul_left hpuZ 4) hut
        have h0 : ((c * t ^ 2 + 3 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
        push_cast at h0 ⊢
        exact ⟨((c : ℤ) : ZMod p) * ((t : ℤ) : ZMod p),
          by linear_combination (-((c : ℤ) : ZMod p)) * h0⟩
      have h3c0 : ((3 * c : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        have hd : ((p : ℕ) : ℤ) ∣ 3 * c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
        rcases hppZ.dvd_mul.mp hd with h3 | hc'
        · have h3' : p ∣ 3 := by exact_mod_cast h3
          exact hp3 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h3')
        · exact hpc hc'
      have hsqneg : IsSquare (-1 : ZMod p) := by
        have hmul := hsqn3c.mul hsq3c.inv
        have he : ((-(3 * c) : ℤ) : ZMod p) * (((3 * c : ℤ) : ZMod p))⁻¹ = -1 := by
          push_cast at h3c0 ⊢
          rw [neg_mul, mul_inv_cancel₀ h3c0]
        rwa [he] at hmul
      rw [ZMod.exists_sq_eq_neg_one_iff] at hsqneg
      exact hsqneg hp43
    · -- descent branch (includes `p = 3`, since `3 ∤ 4u`)
      have hmp0 : ((4 * u : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have hd : p ∣ 4 * u := (CharP.cast_eq_zero_iff (ZMod p) p _).mp h0
        rcases (Nat.Prime.dvd_mul hpp).mp hd with h4 | hu'
        · have h2' : p ∣ 2 := hpp.dvd_of_dvd_pow
            (n := 2) (by rwa [show (2 : ℕ) ^ 2 = 4 by norm_num])
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h2')
        · exact hpu hu'
      have hnsm : ¬ IsSquare (-((4 * u : ℕ)) : ZMod p) := by
        intro hsq
        have hveq : ((v : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpvZ
        have hsqm : IsSquare (((4 * u : ℕ)) : ZMod p) := by
          have hcast := congrArg (fun w : ℤ => (w : ZMod p)) hv
          push_cast at hcast
          refine ⟨((R₁ : ℤ) : ZMod p), ?_⟩
          push_cast
          linear_combination -hcast + 3 * hveq
        have hone : IsSquare (-1 : ZMod p) := by
          have hmul := hsq.mul hsqm.inv
          have he : (-((4 * u : ℕ)) : ZMod p) * (((4 * u : ℕ)) : ZMod p)⁻¹ = -1 := by
            field_simp
          rwa [he] at hmul
        rw [ZMod.exists_sq_eq_neg_one_iff] at hone
        exact hone hp43
      have hcN : ((c.natAbs : ℕ) : ℤ) = c := Int.natAbs_of_nonneg hc.le
      have hEqN : c.natAbs * v.toNat
          = (c * x + b * y).natAbs ^ 2 + (4 * u) * y.natAbs ^ 2 := by
        have hcast : ((c.natAbs * v.toNat : ℕ) : ℤ)
            = (((c * x + b * y).natAbs ^ 2 + (4 * u) * y.natAbs ^ 2 : ℕ) : ℤ) := by
          push_cast
          rw [abs_of_nonneg hc.le, sq_abs, sq_abs, hVv]
          linarith [hcpsi]
        exact_mod_cast hcast
      have hcabs0 : c.natAbs ≠ 0 := by
        intro h0
        rw [Int.natAbs_eq_zero] at h0
        exact hc.ne' h0
      have hprod0 : c.natAbs * v.toNat ≠ 0 := Nat.mul_ne_zero hcabs0 hV0
      have heven := even_padicValNat_of_not_isSquare hnsm
        (c.natAbs * v.toNat) (c * x + b * y).natAbs y.natAbs hEqN hprod0
      have hpcabs : ¬ p ∣ c.natAbs := by
        intro hdvd
        exact hpc (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd))
      rw [padicValNat.mul hcabs0 hV0,
        padicValNat.eq_zero_of_not_dvd hpcabs, zero_add] at heven
      exact heven
  obtain ⟨X, Y, hXY⟩ := h2sq
  refine ⟨R₁, X, Y, ?_⟩
  have hvXY : v = (X : ℤ) ^ 2 + (Y : ℤ) ^ 2 := by
    rw [← hVv]
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hXY
  linarith [hv, hvXY]

/-! ### §35d  Prime selection for the two machines

Machine I: a prime `q` with `3q ≡ −1 (mod 4m)` and `q ≡ m (mod 3)` — the
first condition makes `t = 1` work and trivializes (C1'), the second kills
the value `8m` mod 3.  Machine II: a prime `q ≡ −3 (mod 4u)`.
Both come from Dirichlet (`Nat.forall_exists_prime_gt_and_eq_mod`). -/

theorem exists_prime_I (m : ℕ) (hm : 0 < m) (hm3 : ¬ 3 ∣ m) :
    ∃ q : ℕ, q.Prime ∧ 4 * m < q ∧
      ((4 * m : ℕ) : ℤ) ∣ 3 * (q : ℤ) + 1 ∧
      ((q : ℕ) : ZMod 3) = ((m : ℕ) : ZMod 3) := by
  haveI : NeZero (4 * m) := ⟨by positivity⟩
  haveI : NeZero (4 * m * 3) := ⟨by positivity⟩
  have hcop3 : Nat.Coprime 3 (4 * m) := by
    refine (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr ?_
    intro hd
    rcases (Nat.Prime.dvd_mul (by decide)).mp hd with h4 | hm'
    · revert h4; decide
    · exact hm3 hm'
  have hcop : Nat.Coprime (4 * m) 3 := hcop3.symm
  have h3u : IsUnit ((3 : ℕ) : ZMod (4 * m)) :=
    (ZMod.isUnit_iff_coprime 3 (4 * m)).mpr hcop3
  set w₁ : ZMod (4 * m) := -(((3 : ℕ) : ZMod (4 * m)))⁻¹ with hw₁
  have hw₁u : IsUnit w₁ := by
    rw [hw₁]
    exact (IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ h3u)).neg
  have hmu : IsUnit ((m : ℕ) : ZMod 3) := by
    refine (ZMod.isUnit_iff_coprime m 3).mpr ?_
    exact ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hm3).symm
  set e2 := ZMod.chineseRemainder hcop with he2
  set α : ZMod (4 * m * 3) := e2.symm (w₁, ((m : ℕ) : ZMod 3)) with hα
  have hunitα : IsUnit α := by
    refine IsUnit.map e2.symm ?_
    rw [Prod.isUnit_iff]
    exact ⟨hw₁u, hmu⟩
  obtain ⟨q, hqgt, hqp, hqeq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunitα (4 * m)
  have hsplit : ((q : ZMod (4 * m)), (q : ZMod 3)) = (w₁, ((m : ℕ) : ZMod 3)) := by
    have h1 : e2 ((q : ℕ) : ZMod (4 * m * 3)) = (w₁, ((m : ℕ) : ZMod 3)) := by
      rw [hqeq, hα, RingEquiv.apply_symm_apply]
    rw [map_natCast] at h1
    rw [← h1, Prod.ext_iff]
    exact ⟨(Prod.fst_natCast q).symm, (Prod.snd_natCast q).symm⟩
  have hq4m : ((4 * m : ℕ) : ℤ) ∣ 3 * (q : ℤ) + 1 := by
    have h1 : (q : ZMod (4 * m)) = w₁ := (Prod.mk.injEq _ _ _ _).mp hsplit |>.1
    have h2 : ((3 * (q : ℤ) + 1 : ℤ) : ZMod (4 * m)) = 0 := by
      push_cast
      rw [h1, hw₁]
      have hmul := ZMod.mul_inv_of_unit _ h3u
      push_cast at hmul
      ring_nf
      ring_nf at hmul
      linear_combination -hmul
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (4 * m)).mp h2
  exact ⟨q, hqp, hqgt, hq4m, (Prod.mk.injEq _ _ _ _).mp hsplit |>.2⟩

theorem exists_prime_II (u : ℕ) (hu : 0 < u) (hu3 : ¬ 3 ∣ u) :
    ∃ q : ℕ, q.Prime ∧ 4 * u < q ∧ ((4 * u : ℕ) : ℤ) ∣ (q : ℤ) + 3 := by
  haveI : NeZero (4 * u) := ⟨by positivity⟩
  have hcop3 : Nat.Coprime 3 (4 * u) := by
    refine (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr ?_
    intro hd
    rcases (Nat.Prime.dvd_mul (by decide)).mp hd with h4 | hu'
    · revert h4; decide
    · exact hu3 hu'
  have h3u : IsUnit ((3 : ℕ) : ZMod (4 * u)) :=
    (ZMod.isUnit_iff_coprime 3 (4 * u)).mpr hcop3
  set α : ZMod (4 * u) := -(((3 : ℕ) : ZMod (4 * u))) with hα
  have hunitα : IsUnit α := by
    rw [hα]
    exact h3u.neg
  obtain ⟨q, hqgt, hqp, hqeq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunitα (4 * u)
  have hq4u : ((4 * u : ℕ) : ℤ) ∣ (q : ℤ) + 3 := by
    have h2 : (((q : ℤ) + 3 : ℤ) : ZMod (4 * u)) = 0 := by
      push_cast
      rw [hqeq, hα]
      push_cast
      ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (4 * u)).mp h2
  exact ⟨q, hqp, hqgt, hq4u⟩

/-! ### §35e  The Jacobi chains -/

open scoped NumberTheorySymbols

/-- The recurring reciprocity kernel: for odd `w` coprime to 3,
`J(−1|w)·J(3|w)·J(w|3) = 1`. -/
private theorem jacobi_aux {w : ℕ} (hw2 : w % 2 = 1) (h3w : ¬ 3 ∣ w) :
    J((-1 : ℤ) | w) * J((3 : ℤ) | w) * J(((w : ℕ) : ℤ) | 3) = 1 := by
  have hoddw : Odd w := Nat.odd_iff.mpr hw2
  have hg3w : Int.gcd (3 : ℤ) w = 1 := by
    have hc : Nat.Coprime 3 w := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3w
    simpa [Int.gcd] using hc
  have hneg : J((-1 : ℤ) | w) = ZMod.χ₄ w := jacobiSym.at_neg_one hoddw
  rcases Nat.even_or_odd (w / 2) with h4 | h4
  · -- w ≡ 1 (mod 4)
    have hw4 : w % 4 = 1 := by
      rcases h4 with ⟨j, hj⟩
      omega
    have hrec : J(((w : ℕ) : ℤ) | 3) = J(((3 : ℕ) : ℤ) | w) :=
      jacobiSym.quadratic_reciprocity_one_mod_four hw4 (by decide)
    have hχ : ZMod.χ₄ w = 1 := by
      rw [ZMod.χ₄_nat_eq_if_mod_four]
      simp [hw2, hw4]
    rw [hneg, hχ, hrec, one_mul]
    have := jacobiSym.sq_one hg3w
    push_cast
    linear_combination this
  · -- w ≡ 3 (mod 4)
    have hw4 : w % 4 = 3 := by
      rcases h4 with ⟨j, hj⟩
      omega
    have hrec : J(((w : ℕ) : ℤ) | 3) = -J(((3 : ℕ) : ℤ) | w) :=
      jacobiSym.quadratic_reciprocity_three_mod_four hw4 (by norm_num)
    have hχ : ZMod.χ₄ w = -1 := by
      rw [ZMod.χ₄_nat_eq_if_mod_four]
      simp [hw2, hw4]
    rw [hneg, hχ, hrec]
    have := jacobiSym.sq_one hg3w
    push_cast
    linear_combination this

/-- The `−1`-trick: if `3q ≡ −1 (mod w)` (odd `w` coprime to 3) then
`J(q|w) = J(3|w)·J(−1|w)`. -/
private theorem jacobi_neg_one_trick {w q : ℕ} (hw2 : w % 2 = 1) (h3w : ¬ 3 ∣ w)
    (hdvd : ((w : ℕ) : ℤ) ∣ 3 * (q : ℤ) + 1) :
    J(((q : ℕ) : ℤ) | w) = J((3 : ℤ) | w) * J((-1 : ℤ) | w) := by
  have hg3w : Int.gcd (3 : ℤ) w = 1 := by
    have hc : Nat.Coprime 3 w := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3w
    simpa [Int.gcd] using hc
  have hmodeq : (3 * (q : ℤ)) ≡ (-1 : ℤ) [ZMOD (w : ℕ)] :=
    Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
      rw [show (3 * (q : ℤ)) - (-1) = 3 * (q : ℤ) + 1 by ring]
      exact hdvd))
  have h1 : J((3 * (q : ℤ)) | w) = J((-1 : ℤ) | w) := jacobiSym.mod_left' hmodeq
  have h2 : J((3 : ℤ) | w) * J(((q : ℕ) : ℤ) | w) = J((-1 : ℤ) | w) := by
    rw [← jacobiSym.mul_left]
    exact h1
  have hsq := jacobiSym.sq_one hg3w
  calc J(((q : ℕ) : ℤ) | w)
      = J((3 : ℤ) | w) ^ 2 * J(((q : ℕ) : ℤ) | w) := by rw [hsq, one_mul]
    _ = J((3 : ℤ) | w) * (J((3 : ℤ) | w) * J(((q : ℕ) : ℤ) | w)) := by ring
    _ = J((3 : ℤ) | w) * J((-1 : ℤ) | w) := by rw [h2]

/-- Machine I Jacobi chain: `J(−12m | q) = 1`. -/
theorem jacobi_chain_I {m q : ℕ} (hm : 0 < m) (hm3 : ¬ 3 ∣ m) (hsf : Squarefree m)
    (hq2 : q % 2 = 1)
    (hdvd : ((4 * m : ℕ) : ℤ) ∣ 3 * (q : ℤ) + 1)
    (hq3 : ((q : ℕ) : ZMod 3) = ((m : ℕ) : ZMod 3)) :
    J((-(12 * ((m : ℕ) : ℤ))) | q) = 1 := by
  have hoddq : Odd q := Nat.odd_iff.mpr hq2
  have h4dvd : (4 : ℤ) ∣ 3 * (q : ℤ) + 1 :=
    dvd_trans ⟨(m : ℤ), by push_cast; ring⟩ hdvd
  have hq4 : q % 4 = 1 := by omega
  have hg2q : Int.gcd (2 : ℤ) q = 1 := by
    have hc : Nat.Coprime 2 q := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by omega)
    simpa [Int.gcd] using hc
  have e1 : J((-1 : ℤ) | q) = 1 := by
    rw [jacobiSym.at_neg_one hoddq, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hq2, hq4]
  have e4 : J((4 : ℤ) | q) = 1 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    exact jacobiSym.sq_one' hg2q
  have hsplit : J((-(12 * ((m : ℕ) : ℤ))) | q)
      = J((-1 : ℤ) | q) * (J((4 : ℤ) | q) * (J((3 : ℤ) | q) * J(((m : ℕ) : ℤ) | q))) := by
    rw [show (-(12 * ((m : ℕ) : ℤ))) = (-1) * (4 * (3 * ((m : ℕ) : ℤ))) by ring,
      jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left]
  have hqmod3 : ((q : ℕ) : ℤ) % 3 = ((m : ℕ) : ℤ) % 3 := by
    have h0 : (((q : ℤ) - (m : ℤ) : ℤ) : ZMod 3) = 0 := by
      push_cast
      rw [hq3]
      ring
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0
    omega
  have e3 : J((3 : ℤ) | q) = J(((m : ℕ) : ℤ) | 3) := by
    have h3q : J(((q : ℕ) : ℤ) | 3) = J(((3 : ℕ) : ℤ) | q) :=
      jacobiSym.quadratic_reciprocity_one_mod_four hq4 (by decide)
    have hqm : J(((q : ℕ) : ℤ) | 3) = J(((m : ℕ) : ℤ) | 3) :=
      jacobiSym.mod_left' hqmod3
    rw [← hqm, h3q]
    norm_num
  rcases Nat.even_or_odd m with hme | hmo
  · -- even case: m = 2 m₀
    obtain ⟨m₀, hm₀⟩ := hme
    have hm₀' : m = 2 * m₀ := by omega
    have h4m : ¬ 4 ∣ m := by
      rintro ⟨k, hk⟩
      have := Nat.isUnit_iff.mp (hsf 2 ⟨k, by omega⟩)
      omega
    have hm₀2 : m₀ % 2 = 1 := by omega
    have hoddm₀ : Odd m₀ := Nat.odd_iff.mpr hm₀2
    have h3m₀ : ¬ 3 ∣ m₀ := fun h => hm3 (hm₀' ▸ h.mul_left 2)
    have h8dvd : (8 : ℤ) ∣ 3 * (q : ℤ) + 1 := by
      refine dvd_trans ?_ hdvd
      exact ⟨(m₀ : ℤ), by push_cast; rw [hm₀']; push_cast; ring⟩
    have hq8 : q % 8 = 5 := by omega
    have e2 : J((2 : ℤ) | q) = -1 := by
      rw [jacobiSym.at_two hoddq, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hq2, hq8]
    have e23 : J((2 : ℤ) | 3) = -1 := by
      rw [jacobiSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
      norm_num
    have hm₀dvd : ((m₀ : ℕ) : ℤ) ∣ 3 * (q : ℤ) + 1 := by
      refine dvd_trans ?_ hdvd
      exact ⟨4 * 2, by push_cast; rw [hm₀']; push_cast; ring⟩
    have hqm₀ : J(((q : ℕ) : ℤ) | m₀) = J((3 : ℤ) | m₀) * J((-1 : ℤ) | m₀) :=
      jacobi_neg_one_trick hm₀2 h3m₀ hm₀dvd
    have hrecq : J(((m₀ : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | m₀) :=
      (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hoddm₀).symm
    have hmsplit : J(((m : ℕ) : ℤ) | q) = J((2 : ℤ) | q) * J(((m₀ : ℕ) : ℤ) | q) := by
      rw [← jacobiSym.mul_left]
      have : ((m : ℕ) : ℤ) = 2 * ((m₀ : ℕ) : ℤ) := by
        rw [hm₀']; push_cast; ring
      rw [this]
    have hm3split : J(((m : ℕ) : ℤ) | 3) = J((2 : ℤ) | 3) * J(((m₀ : ℕ) : ℤ) | 3) := by
      rw [← jacobiSym.mul_left]
      have : ((m : ℕ) : ℤ) = 2 * ((m₀ : ℕ) : ℤ) := by
        rw [hm₀']; push_cast; ring
      rw [this]
    have haux := jacobi_aux hm₀2 h3m₀
    rw [hsplit, e1, e4, e3, hm3split, e23, hmsplit, e2, hrecq, hqm₀]
    linear_combination haux
  · -- odd case
    have hm2 : m % 2 = 1 := Nat.odd_iff.mp hmo
    have hmdvd : ((m : ℕ) : ℤ) ∣ 3 * (q : ℤ) + 1 := by
      refine dvd_trans ?_ hdvd
      exact ⟨4, by push_cast; ring⟩
    have hqm : J(((q : ℕ) : ℤ) | m) = J((3 : ℤ) | m) * J((-1 : ℤ) | m) :=
      jacobi_neg_one_trick hm2 hm3 hmdvd
    have hrecq : J(((m : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | m) :=
      (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hmo).symm
    have haux := jacobi_aux hm2 hm3
    rw [hsplit, e1, e4, e3, hrecq, hqm]
    linear_combination haux

/-- Machine II Jacobi chain: `J(−4u | q) = 1`. -/
theorem jacobi_chain_II {u q : ℕ} (hu : 0 < u) (hu3 : u % 3 = 1) (hsf : Squarefree u)
    (hq2 : q % 2 = 1)
    (hdvd : ((4 * u : ℕ) : ℤ) ∣ (q : ℤ) + 3) :
    J((-(4 * ((u : ℕ) : ℤ))) | q) = 1 := by
  have hoddq : Odd q := Nat.odd_iff.mpr hq2
  have h3u : ¬ 3 ∣ u := by omega
  have h4dvd : (4 : ℤ) ∣ (q : ℤ) + 3 :=
    dvd_trans ⟨(u : ℤ), by push_cast; ring⟩ hdvd
  have hq4 : q % 4 = 1 := by omega
  have hg2q : Int.gcd (2 : ℤ) q = 1 := by
    have hc : Nat.Coprime 2 q := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by omega)
    simpa [Int.gcd] using hc
  have e1 : J((-1 : ℤ) | q) = 1 := by
    rw [jacobiSym.at_neg_one hoddq, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hq2, hq4]
  have e4 : J((4 : ℤ) | q) = 1 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    exact jacobiSym.sq_one' hg2q
  have hsplit : J((-(4 * ((u : ℕ) : ℤ))) | q)
      = J((-1 : ℤ) | q) * (J((4 : ℤ) | q) * J(((u : ℕ) : ℤ) | q)) := by
    rw [show (-(4 * ((u : ℕ) : ℤ))) = (-1) * (4 * ((u : ℕ) : ℤ)) by ring,
      jacobiSym.mul_left, jacobiSym.mul_left]
  -- `q ≡ −3 (mod w)` gives `J(q|w) = J(−3|w) = J(−1|w)·J(3|w)` for `w ∣ 4u`
  have neg3trick : ∀ w : ℕ, w % 2 = 1 → ((w : ℕ) : ℤ) ∣ (q : ℤ) + 3 →
      J(((q : ℕ) : ℤ) | w) = J((-1 : ℤ) | w) * J((3 : ℤ) | w) := by
    intro w hw2 hwdvd
    have hmodeq : ((q : ℕ) : ℤ) ≡ (-3 : ℤ) [ZMOD (w : ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show ((q : ℕ) : ℤ) - (-3) = (q : ℤ) + 3 by ring]
        exact hwdvd))
    have h1 : J(((q : ℕ) : ℤ) | w) = J((-3 : ℤ) | w) := jacobiSym.mod_left' hmodeq
    rw [h1, show (-3 : ℤ) = (-1) * 3 by ring, jacobiSym.mul_left]
  rcases Nat.even_or_odd u with hue | huo
  · -- even case: u = 2 u₀
    obtain ⟨u₀, hu₀⟩ := hue
    have hu₀' : u = 2 * u₀ := by omega
    have h4u : ¬ 4 ∣ u := by
      rintro ⟨k, hk⟩
      have := Nat.isUnit_iff.mp (hsf 2 ⟨k, by omega⟩)
      omega
    have hu₀2 : u₀ % 2 = 1 := by omega
    have hoddu₀ : Odd u₀ := Nat.odd_iff.mpr hu₀2
    have h3u₀ : ¬ 3 ∣ u₀ := fun h => h3u (hu₀' ▸ h.mul_left 2)
    have hu₀3 : u₀ % 3 = 2 := by omega
    have h8dvd : (8 : ℤ) ∣ (q : ℤ) + 3 := by
      refine dvd_trans ?_ hdvd
      exact ⟨(u₀ : ℤ), by push_cast; rw [hu₀']; push_cast; ring⟩
    have hq8 : q % 8 = 5 := by omega
    have e2 : J((2 : ℤ) | q) = -1 := by
      rw [jacobiSym.at_two hoddq, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hq2, hq8]
    have e23 : J((2 : ℤ) | 3) = -1 := by
      rw [jacobiSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
      norm_num
    have hu₀dvd : ((u₀ : ℕ) : ℤ) ∣ (q : ℤ) + 3 := by
      refine dvd_trans ?_ hdvd
      exact ⟨4 * 2, by push_cast; rw [hu₀']; push_cast; ring⟩
    have husplit : J(((u : ℕ) : ℤ) | q) = J((2 : ℤ) | q) * J(((u₀ : ℕ) : ℤ) | q) := by
      rw [← jacobiSym.mul_left]
      have : ((u : ℕ) : ℤ) = 2 * ((u₀ : ℕ) : ℤ) := by
        rw [hu₀']; push_cast; ring
      rw [this]
    have hrecq : J(((u₀ : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | u₀) :=
      (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hoddu₀).symm
    have hqu₀ := neg3trick u₀ hu₀2 hu₀dvd
    have haux := jacobi_aux hu₀2 h3u₀
    -- J(u₀|3) = J(2|3) = −1  (u₀ ≡ 2 mod 3)
    have hu₀m3 : ((u₀ : ℕ) : ℤ) % 3 = (2 : ℤ) % 3 := by omega
    have hu₀3J : J(((u₀ : ℕ) : ℤ) | 3) = -1 := by
      rw [jacobiSym.mod_left' hu₀m3]
      exact e23
    rw [hsplit, e1, e4, husplit, e2, hrecq, hqu₀]
    have haux' := haux
    rw [hu₀3J] at haux'
    linear_combination haux'
  · -- odd case
    have hu2 : u % 2 = 1 := Nat.odd_iff.mp huo
    have hudvd : ((u : ℕ) : ℤ) ∣ (q : ℤ) + 3 := by
      refine dvd_trans ?_ hdvd
      exact ⟨4, by push_cast; ring⟩
    have hrecq : J(((u : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | u) :=
      (jacobiSym.quadratic_reciprocity_one_mod_four hq4 huo).symm
    have hqu := neg3trick u hu2 hudvd
    have haux := jacobi_aux hu2 h3u
    -- J(u|3) = J(1|3) = 1  (u ≡ 1 mod 3)
    have hum3 : ((u : ℕ) : ℤ) % 3 = (1 : ℤ) % 3 := by omega
    have hu3J : J(((u : ℕ) : ℤ) | 3) = 1 := by
      rw [jacobiSym.mod_left' hum3]
      exact jacobiSym.one_left 3
    rw [hsplit, e1, e4, hrecq, hqu]
    have haux' := haux
    rw [hu3J, mul_one] at haux'
    linear_combination haux'


/-! ### §35g  The Minkowski points for the two machines -/

private lemma gamma_five_half' :
    Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
  rw [Real.Gamma_add_one (by norm_num), show ((3 : ℝ) / 2) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

private lemma sqrt_ten_gt_three : (3 : ℝ) < Real.sqrt 10 := by
  rw [show (3 : ℝ) = Real.sqrt 9 by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- The volume margin for both machines: `8·12·x^{3/2} < √(10x)³·(√π³/Γ(5/2))`. -/
private lemma volume_const_113 {x : ℝ} (hx : 0 < x) :
    8 * (12 * (x * Real.sqrt x))
      < Real.sqrt (10 * x) ^ 3
        * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1)) := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hs10 : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hsπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h10x : Real.sqrt (10 * x) = Real.sqrt 10 * Real.sqrt x :=
    Real.sqrt_mul (by norm_num) x
  have hxx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have h1010 : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
  have hππ : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hπ3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h103 := sqrt_ten_gt_three
  have hgam : Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi)
      = 4 / 3 * Real.pi := by
    rw [div_eq_iff (by positivity)]
    linear_combination Real.sqrt Real.pi * hππ
  have hcube : (Real.sqrt 10 * Real.sqrt x) ^ 3
      = 10 * Real.sqrt 10 * (x * Real.sqrt x) := by
    linear_combination (Real.sqrt 10 * Real.sqrt x ^ 3) * h1010
      + (10 * Real.sqrt 10 * Real.sqrt x) * hxx
  rw [gamma_five_half', h10x, hgam, hcube,
    show 10 * Real.sqrt 10 * (x * Real.sqrt x) * (4 / 3 * Real.pi)
      = 10 * Real.sqrt 10 * (4 / 3 * Real.pi) * (x * Real.sqrt x) by ring,
    show (8 : ℝ) * (12 * (x * Real.sqrt x)) = 96 * (x * Real.sqrt x) by ring]
  refine mul_lt_mul_of_pos_right ?_ (mul_pos hx hsx)
  nlinarith [hπ3, h103, hs10, Real.pi_pos]

/-- Machine I matrix: rows realize `Q₁(w) = ‖M·w‖²`. -/
private noncomputable def matM1 (m c B t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.sqrt 3 * (t * c), Real.sqrt 3 * (t * B), Real.sqrt 3 * (2 * m);
     Real.sqrt c, B / Real.sqrt c, 0;
     0, Real.sqrt (12 * m / c), 0]

private lemma matM1_entries (m c B t : ℝ) (w : Fin 3 → ℝ) :
    (matM1 m c B t).mulVec w 0
        = Real.sqrt 3 * (t * c) * w 0 + Real.sqrt 3 * (t * B) * w 1
          + Real.sqrt 3 * (2 * m) * w 2
    ∧ (matM1 m c B t).mulVec w 1
        = Real.sqrt c * w 0 + B / Real.sqrt c * w 1
    ∧ (matM1 m c B t).mulVec w 2 = Real.sqrt (12 * m / c) * w 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [matM1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma matM1_det {m c B t : ℝ} (hc : 0 < c) :
    (matM1 m c B t).det = 12 * (m * Real.sqrt m) := by
  have h1 : Real.sqrt c * Real.sqrt (12 * m / c) = Real.sqrt (12 * m) := by
    rw [← Real.sqrt_mul hc.le, mul_div_cancel₀ _ hc.ne']
  have h2 : Real.sqrt 3 * Real.sqrt (12 * m) = 6 * Real.sqrt m := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),
      show (3 : ℝ) * (12 * m) = 36 * m by ring,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 36),
      show Real.sqrt 36 = 6 by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 6)]]
  rw [matM1, Matrix.det_fin_three]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_fin_const,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  linear_combination (Real.sqrt 3 * 2 * m) * h1 + (2 * m) * h2

private lemma matM1_normsq {m c B h' t : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hch : c * h' = B ^ 2 + 12 * m) (w : Fin 3 → ℝ) :
    ((matM1 m c B t).mulVec w 0) ^ 2 + ((matM1 m c B t).mulVec w 1) ^ 2
      + ((matM1 m c B t).mulVec w 2) ^ 2
      = 3 * (t * (c * w 0 + B * w 1) + 2 * m * w 2) ^ 2
        + (c * w 0 ^ 2 + 2 * B * w 0 * w 1 + h' * w 1 ^ 2) := by
  obtain ⟨e0, e1, e2⟩ := matM1_entries m c B t w
  rw [e0, e1, e2]
  set sc : ℝ := Real.sqrt c with hscdef
  set s3 : ℝ := Real.sqrt 3 with hs3def
  set u : ℝ := Real.sqrt (12 * m / c) with hudef
  have hscpos : 0 < sc := Real.sqrt_pos.mpr hc
  have hscne : sc ≠ 0 := hscpos.ne'
  have hsc : sc * sc = c := Real.mul_self_sqrt hc.le
  have hs3 : s3 * s3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hu : u * u * c = 12 * m := by
    rw [hudef, Real.mul_self_sqrt (by positivity)]
    exact div_mul_cancel₀ _ hc.ne'
  have hbs : B / sc = B * sc / c := by
    rw [div_eq_div_iff hscne hc.ne']
    linear_combination (-B) * hsc
  rw [hbs]
  field_simp
  ring_nf
  linear_combination (w 1 ^ 2 * c) * hu + ((c * w 0 + B * w 1) ^ 2) * hsc
    + (-(c * w 1 ^ 2)) * hch
    + ((t * (c * w 0 + B * w 1) + 2 * m * w 2) ^ 2 * c ^ 2) * hs3

/-- Machine II matrix. -/
private noncomputable def matM2 (u c b t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![t * c, t * b, 2 * u;
     Real.sqrt (3 * c), Real.sqrt 3 * b / Real.sqrt c, 0;
     0, Real.sqrt (12 * u / c), 0]

private lemma matM2_entries (u c b t : ℝ) (w : Fin 3 → ℝ) :
    (matM2 u c b t).mulVec w 0 = t * c * w 0 + t * b * w 1 + 2 * u * w 2
    ∧ (matM2 u c b t).mulVec w 1
        = Real.sqrt (3 * c) * w 0 + Real.sqrt 3 * b / Real.sqrt c * w 1
    ∧ (matM2 u c b t).mulVec w 2 = Real.sqrt (12 * u / c) * w 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [matM2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma matM2_det {u c b t : ℝ} (hc : 0 < c) :
    (matM2 u c b t).det = 12 * (u * Real.sqrt u) := by
  have h1 : Real.sqrt (3 * c) * Real.sqrt (12 * u / c) = 6 * Real.sqrt u := by
    rw [← Real.sqrt_mul (by positivity : (0:ℝ) ≤ 3 * c),
      show (3 * c) * (12 * u / c) = 36 * u * (c / c) by ring,
      div_self hc.ne', mul_one,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 36),
      show Real.sqrt 36 = 6 by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 6)]]
  rw [matM2, Matrix.det_fin_three]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_fin_const,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  linear_combination (2 * u) * h1

private lemma matM2_normsq {u c b h' t : ℝ} (hu : 0 < u) (hc : 0 < c)
    (hch : c * h' = b ^ 2 + 4 * u) (w : Fin 3 → ℝ) :
    ((matM2 u c b t).mulVec w 0) ^ 2 + ((matM2 u c b t).mulVec w 1) ^ 2
      + ((matM2 u c b t).mulVec w 2) ^ 2
      = (t * (c * w 0 + b * w 1) + 2 * u * w 2) ^ 2
        + 3 * (c * w 0 ^ 2 + 2 * b * w 0 * w 1 + h' * w 1 ^ 2) := by
  obtain ⟨e0, e1, e2⟩ := matM2_entries u c b t w
  rw [e0, e1, e2]
  set sc : ℝ := Real.sqrt c with hscdef
  set s3 : ℝ := Real.sqrt 3 with hs3def
  set s3c : ℝ := Real.sqrt (3 * c) with hs3cdef
  set v : ℝ := Real.sqrt (12 * u / c) with hvdef
  have hscpos : 0 < sc := Real.sqrt_pos.mpr hc
  have hscne : sc ≠ 0 := hscpos.ne'
  have hsc : sc * sc = c := Real.mul_self_sqrt hc.le
  have hs3 : s3 * s3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs3c : s3c = s3 * sc := by
    rw [hs3cdef, hs3def, hscdef, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
  have hv : v * v * c = 12 * u := by
    rw [hvdef, Real.mul_self_sqrt (by positivity)]
    exact div_mul_cancel₀ _ hc.ne'
  have hbs : s3 * b / sc = s3 * b * sc / c := by
    rw [div_eq_div_iff hscne hc.ne']
    linear_combination (-(s3 * b)) * hsc
  rw [hs3c, hbs]
  field_simp
  ring_nf
  linear_combination (w 1 ^ 2 * c) * hv
    + ((c * w 0 + b * w 1) ^ 2 * c) * hs3
    + ((c * w 0 + b * w 1) ^ 2 * s3 * s3) * hsc
    + (-(3 * c * w 1 ^ 2)) * hch

open MeasureTheory in
/-- Machine I Minkowski point (over `ℝ`). -/
private theorem exists_point_I_real {m c B h' t : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hch : c * h' = B ^ 2 + 12 * m) :
    ∃ n : Fin 3 → ℤ, ¬(n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0) ∧
      3 * (t * (c * (n 0 : ℝ) + B * (n 1 : ℝ)) + 2 * m * (n 2 : ℝ)) ^ 2
        + (c * (n 0 : ℝ) ^ 2 + 2 * B * (n 0 : ℝ) * (n 1 : ℝ)
            + h' * (n 1 : ℝ) ^ 2) < 10 * m := by
  have hdet : LinearMap.det (Matrix.toLin' (matM1 m c B t)) = 12 * (m * Real.sqrt m) := by
    rw [LinearMap.det_toLin']
    exact matM1_det hc
  have hdetpos : (0 : ℝ) < 12 * (m * Real.sqrt m) := by
    have := Real.sqrt_pos.mpr hm
    positivity
  obtain ⟨v, hv0, hvlt⟩ := exists_int_point_of_det (M := matM1 m c B t)
    (lam := 10 * m) (by linarith)
    (by rw [hdet]; exact hdetpos.ne')
    (by rw [hdet, abs_of_pos hdetpos]; exact volume_const_113 hm)
  refine ⟨v, hv0, ?_⟩
  have := hvlt
  rwa [matM1_normsq hm hc hch] at this

open MeasureTheory in
/-- Machine II Minkowski point (over `ℝ`). -/
private theorem exists_point_II_real {u c b h' t : ℝ} (hu : 0 < u) (hc : 0 < c)
    (hch : c * h' = b ^ 2 + 4 * u) :
    ∃ n : Fin 3 → ℤ, ¬(n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0) ∧
      (t * (c * (n 0 : ℝ) + b * (n 1 : ℝ)) + 2 * u * (n 2 : ℝ)) ^ 2
        + 3 * (c * (n 0 : ℝ) ^ 2 + 2 * b * (n 0 : ℝ) * (n 1 : ℝ)
            + h' * (n 1 : ℝ) ^ 2) < 10 * u := by
  have hdet : LinearMap.det (Matrix.toLin' (matM2 u c b t)) = 12 * (u * Real.sqrt u) := by
    rw [LinearMap.det_toLin']
    exact matM2_det hc
  have hdetpos : (0 : ℝ) < 12 * (u * Real.sqrt u) := by
    have := Real.sqrt_pos.mpr hu
    positivity
  obtain ⟨v, hv0, hvlt⟩ := exists_int_point_of_det (M := matM2 u c b t)
    (lam := 10 * u) (by linarith)
    (by rw [hdet]; exact hdetpos.ne')
    (by rw [hdet, abs_of_pos hdetpos]; exact volume_const_113 hu)
  refine ⟨v, hv0, ?_⟩
  have := hvlt
  rwa [matM2_normsq hu hc hch] at this

/-- Machine I Minkowski point, integer form. -/
theorem exists_point_I {m : ℕ} (hm : 0 < m) {c B h' t : ℤ} (hc : 0 < c)
    (hch : c * h' = B ^ 2 + 12 * (m : ℤ)) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      formQ1 (m : ℤ) c B h' t x y z < 10 * (m : ℤ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hchR : (c : ℝ) * (h' : ℝ) = (B : ℝ) ^ 2 + 12 * (m : ℝ) := by exact_mod_cast hch
  obtain ⟨n, hn0, hnlt⟩ := exists_point_I_real (t := (t : ℝ)) hmR hcR hchR
  refine ⟨n 0, n 1, n 2, hn0, ?_⟩
  have hcast : ((formQ1 (m : ℤ) c B h' t (n 0) (n 1) (n 2) : ℤ) : ℝ)
      < ((10 * (m : ℤ) : ℤ) : ℝ) := by
    unfold formQ1 formR1 formPsi
    push_cast
    ring_nf
    ring_nf at hnlt
    linarith
  exact_mod_cast hcast

/-- Machine II Minkowski point, integer form. -/
theorem exists_point_II {u : ℕ} (hu : 0 < u) {c b h' t : ℤ} (hc : 0 < c)
    (hch : c * h' = b ^ 2 + 4 * (u : ℤ)) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      formQ2 (u : ℤ) c b h' t x y z < 10 * (u : ℤ) := by
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hchR : (c : ℝ) * (h' : ℝ) = (b : ℝ) ^ 2 + 4 * (u : ℝ) := by exact_mod_cast hch
  obtain ⟨n, hn0, hnlt⟩ := exists_point_II_real (t := (t : ℝ)) huR hcR hchR
  refine ⟨n 0, n 1, n 2, hn0, ?_⟩
  have hcast : ((formQ2 (u : ℤ) c b h' t (n 0) (n 1) (n 2) : ℤ) : ℝ)
      < ((10 * (u : ℤ) : ℤ) : ℝ) := by
    unfold formQ2 formR2 formPsi
    push_cast
    ring_nf
    ring_nf at hnlt
    linarith
  exact_mod_cast hcast

/-! ### §35h  Full arithmetic data for the two machines -/

/-- Machine I data: prime `q ≡ 1 (mod 4)` with `3q ≡ −1 (mod 4m)`,
`q ≡ m (mod 3)`, and `B, h'` with `q·h' = B² + 12m`. -/
theorem exists_data_I (m : ℕ) (hm : 0 < m) (hm3 : ¬ 3 ∣ m) (hsf : Squarefree m) :
    ∃ (q : ℕ) (B h' : ℤ), q.Prime ∧ q % 4 = 1 ∧
      ((q : ℤ)) * h' = B ^ 2 + 12 * (m : ℤ) ∧
      (4 * (m : ℤ) ∣ 3 * (q : ℤ) * 1 ^ 2 + 1) ∧
      IsCoprime ((q : ℤ) : ℤ) (4 * (m : ℤ)) ∧
      (((q : ℤ) : ℤ) : ZMod 3) = (((m : ℕ) : ℤ) : ZMod 3) := by
  obtain ⟨q, hqp, hqgt, hdvd, hq3⟩ := exists_prime_I m hm hm3
  haveI : Fact q.Prime := ⟨hqp⟩
  have hq2 : q % 2 = 1 := Nat.odd_iff.mp (hqp.odd_of_ne_two (by omega))
  have h4dvd : (4 : ℤ) ∣ 3 * (q : ℤ) + 1 :=
    dvd_trans ⟨(m : ℤ), by push_cast; ring⟩ hdvd
  have hq4 : q % 4 = 1 := by omega
  have hJ := jacobi_chain_I hm hm3 hsf hq2 hdvd hq3
  have hsq : IsSquare ((-(12 * ((m : ℕ) : ℤ)) : ℤ) : ZMod q) :=
    ZMod.isSquare_of_jacobiSym_eq_one hJ
  obtain ⟨r, hr⟩ := hsq
  have hb₀ : (q : ℤ) ∣ ((r.val : ℤ)) ^ 2 + 12 * (m : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast at hr ⊢
    rw [ZMod.natCast_rightInverse r]
    linear_combination -hr
  obtain ⟨h', hh'⟩ := hb₀
  have hcop : Nat.Coprime q (4 * m) := by
    have hd1 : (Nat.gcd q (4 * m) : ℤ) ∣ 3 * (q : ℤ) + 1 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q (4 * m))) hdvd
    have hd2 : (Nat.gcd q (4 * m) : ℤ) ∣ 3 * (q : ℤ) :=
      Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q (4 * m))) 3
    have hd3 : (Nat.gcd q (4 * m) : ℤ) ∣ 1 := by
      have hsub := dvd_sub hd1 hd2
      simpa using hsub
    have hd4 : (Nat.gcd q (4 * m) : ℤ) = 1 :=
      Int.eq_one_of_dvd_one (by positivity) hd3
    exact_mod_cast hd4
  have hcm : IsCoprime ((q : ℤ) : ℤ) (4 * (m : ℤ)) := by
    rw [Int.isCoprime_iff_gcd_eq_one,
      show (4 * (m : ℤ)) = ((4 * m : ℕ) : ℤ) by push_cast; ring,
      Int.gcd_natCast_natCast]
    exact hcop
  refine ⟨q, (r.val : ℤ), h', hqp, hq4, by linarith [hh'], ?_, hcm, ?_⟩
  · rw [one_pow, mul_one]
    exact hdvd
  · push_cast
    exact hq3

/-- Machine II data: prime `q ≡ −3 (mod 4u)` and `b, h'` with
`q·h' = b² + 4u`. -/
theorem exists_data_II (u : ℕ) (hu : 0 < u) (hu3 : u % 3 = 1) (hsf : Squarefree u) :
    ∃ (q : ℕ) (b h' : ℤ), q.Prime ∧ q % 4 = 1 ∧
      ((q : ℤ)) * h' = b ^ 2 + 4 * (u : ℤ) ∧
      (4 * (u : ℤ) ∣ (q : ℤ) * 1 ^ 2 + 3) ∧
      IsCoprime ((q : ℤ) : ℤ) (4 * (u : ℤ)) := by
  have h3u : ¬ 3 ∣ u := by omega
  obtain ⟨q, hqp, hqgt, hdvd⟩ := exists_prime_II u hu h3u
  haveI : Fact q.Prime := ⟨hqp⟩
  have hq2 : q % 2 = 1 := Nat.odd_iff.mp (hqp.odd_of_ne_two (by omega))
  have hJ := jacobi_chain_II hu hu3 hsf hq2 hdvd
  have hsq : IsSquare ((-(4 * ((u : ℕ) : ℤ)) : ℤ) : ZMod q) :=
    ZMod.isSquare_of_jacobiSym_eq_one hJ
  obtain ⟨r, hr⟩ := hsq
  have hb₀ : (q : ℤ) ∣ ((r.val : ℤ)) ^ 2 + 4 * (u : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast at hr ⊢
    rw [ZMod.natCast_rightInverse r]
    linear_combination -hr
  obtain ⟨h', hh'⟩ := hb₀
  have hcop : Nat.Coprime q (4 * u) := by
    have hd1 : (Nat.gcd q (4 * u) : ℤ) ∣ (q : ℤ) + 3 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q (4 * u))) hdvd
    have hd2 : (Nat.gcd q (4 * u) : ℤ) ∣ (q : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q (4 * u))
    have hd3 : (Nat.gcd q (4 * u) : ℤ) ∣ 3 := by
      have hsub := dvd_sub hd1 hd2
      simpa using hsub
    have hd3' : Nat.gcd q (4 * u) ∣ 3 := by exact_mod_cast hd3
    have hcop3 : Nat.Coprime 3 (4 * u) := by
      refine (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr ?_
      intro hd
      rcases (Nat.Prime.dvd_mul (by decide)).mp hd with h4 | hu'
      · revert h4; decide
      · exact h3u hu'
    have hd1' : Nat.gcd q (4 * u) ∣ Nat.gcd 3 (4 * u) :=
      Nat.dvd_gcd hd3' (Nat.gcd_dvd_right q (4 * u))
    have hgcd1 : Nat.gcd 3 (4 * u) = 1 := hcop3
    rw [hgcd1] at hd1'
    exact Nat.dvd_one.mp hd1'
  have hcm : IsCoprime ((q : ℤ) : ℤ) (4 * (u : ℤ)) := by
    rw [Int.isCoprime_iff_gcd_eq_one,
      show (4 * (u : ℤ)) = ((4 * u : ℕ) : ℤ) by push_cast; ring,
      Int.gcd_natCast_natCast]
    exact hcop
  have hq4 : q % 4 = 1 := by
    have h4dvd : (4 : ℤ) ∣ (q : ℤ) + 3 :=
      dvd_trans ⟨(u : ℤ), by push_cast; ring⟩ hdvd
    omega
  refine ⟨q, (r.val : ℤ), h', hqp, hq4, by linarith [hh'], ?_, hcm⟩
  rw [one_pow, mul_one]
  exact hdvd

/-! ### §35i  Assembly: the representation theorem for x² + y² + 3z² -/

/-- The squarefree core: both machines assembled. -/
theorem represents_113_core (m : ℕ) (hm : 0 < m) (hsf : Squarefree m)
    (h9 : m % 9 ≠ 6) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 = (m : ℤ) := by
  by_cases hm3 : 3 ∣ m
  · -- machine II on u = m / 3
    obtain ⟨u, rfl⟩ := hm3
    have hu : 0 < u := by omega
    have hsfu : Squarefree u := hsf.squarefree_of_dvd ⟨3, by ring⟩
    have h3u : ¬ 3 ∣ u := by
      rintro ⟨w, rfl⟩
      have := Nat.isUnit_iff.mp (hsf 3 ⟨w, by ring⟩)
      omega
    have hu3 : u % 3 = 1 := by omega
    obtain ⟨q, b, h', hqp, hq4, hch, hut, hcu⟩ := exists_data_II u hu hu3 hsfu
    haveI : Fact q.Prime := ⟨hqp⟩
    have hc : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqp.pos
    obtain ⟨x, y, z, hne, hlt⟩ := exists_point_II hu (t := 1) hc hch
    obtain ⟨R, X, Y, hRXY⟩ := core_II hu hsfu hu3 hqp hq4 rfl hch hut hcu hne hlt
    obtain ⟨a, b₂, c₂, habc⟩ := descent_II hRXY
    exact ⟨3 * b₂, 3 * c₂, a, by push_cast; linear_combination (3 : ℤ) * habc⟩
  · -- machine I on m
    obtain ⟨q, B, h', hqp, hq4, hch, hmt, hcm, hc3⟩ := exists_data_I m hm hm3 hsf
    haveI : Fact q.Prime := ⟨hqp⟩
    have hc : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqp.pos
    obtain ⟨x, y, z, hne, hlt⟩ := exists_point_I hm (t := 1) hc hch
    obtain ⟨R, X, Y, hRXY⟩ := core_I hm hsf hm3 hqp hq4 rfl hch hmt hcm hc3 hne hlt
    obtain ⟨a, b₂, c₂, habc⟩ := descent_I hRXY
    exact ⟨a, b₂, c₂, habc⟩

/-- Scaling by a square. -/
theorem repr113_mul_sq {n : ℤ} (k : ℤ)
    (h : ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 = n) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 = k ^ 2 * n := by
  obtain ⟨x, y, z, hxyz⟩ := h
  exact ⟨k * x, k * y, k * z, by linear_combination (k ^ 2) * hxyz⟩

/-- **Sufficiency for x² + y² + 3z².**  Every positive `n` avoiding
`9^a (9b+6)` is represented. -/
theorem represents_113 (n : ℕ) (hn : 0 < n)
    (hform : ∀ a b : ℕ, n ≠ 9 ^ a * (9 * b + 6)) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 = (n : ℤ) := by
  revert hn hform
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn hform
    by_cases h9 : 9 ∣ n
    · obtain ⟨n', rfl⟩ := h9
      have hrec : ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 = (n' : ℤ) :=
        IH n' (by omega) (by omega)
          (fun a b hab => hform (a + 1) b (by rw [hab]; ring))
      obtain ⟨x, y, z, hxyz⟩ := hrec
      exact ⟨3 * x, 3 * y, 3 * z, by push_cast; linear_combination (9 : ℤ) * hxyz⟩
    · by_cases h6 : n % 9 = 6
      · exact absurd (by omega : n = 9 ^ 0 * (9 * (n / 9) + 6))
          (hform 0 (n / 9))
      · obtain ⟨m, k, hmk, hsf⟩ := Nat.sq_mul_squarefree n
        have hk0 : k ≠ 0 := by
          rintro rfl
          simp at hmk
          omega
        have hk3 : ¬ 3 ∣ k := by
          rintro ⟨j, rfl⟩
          exact h9 ⟨j ^ 2 * m, by rw [← hmk]; ring⟩
        have hk21 : k ^ 2 % 3 = 1 := by
          have hkm3 : k % 3 = 1 ∨ k % 3 = 2 := by omega
          rcases hkm3 with h | h
          · obtain ⟨j, hj⟩ : ∃ j, k = 3 * j + 1 := ⟨k / 3, by omega⟩
            have hexp : k ^ 2 = 3 * (3 * j ^ 2 + 2 * j) + 1 := by rw [hj]; ring
            omega
          · obtain ⟨j, hj⟩ : ∃ j, k = 3 * j + 2 := ⟨k / 3, by omega⟩
            have hexp : k ^ 2 = 3 * (3 * j ^ 2 + 4 * j + 1) + 1 := by rw [hj]; ring
            omega
        have hm0 : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · subst h; simp at hmk; omega
          · exact h
        have hm9 : m % 9 ≠ 6 := by
          intro hm6
          apply h6
          obtain ⟨T, hT⟩ : ∃ T, k ^ 2 = 3 * T + 1 := ⟨k ^ 2 / 3, by omega⟩
          obtain ⟨s, hs⟩ : ∃ s, m = 9 * s + 6 := ⟨m / 9, by omega⟩
          have hn' : n = 9 * (3 * T * s + 2 * T + s) + 6 := by
            rw [← hmk, hT, hs]; ring
          omega
        obtain ⟨x, y, z, hxyz⟩ := represents_113_core m hm0 hsf hm9
        refine ⟨k * x, k * y, k * z, ?_⟩
        have hcast : ((k : ℤ)) ^ 2 * ((m : ℕ) : ℤ) = ((n : ℕ) : ℤ) := by
          exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hmk
        push_cast
        linear_combination ((k : ℤ) ^ 2) * hxyz + hcast

end Ankeny113
namespace Ternary
private lemma sq_mod_three (t : ℤ) :
    (t ^ 2 % 3 = 0 ∧ t % 3 = 0) ∨ (t ^ 2 % 3 = 1 ∧ t % 3 ≠ 0) := by
  rcases (by omega : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2) with h | h | h
  · obtain ⟨s, hs⟩ : ∃ s, t = 3 * s := ⟨t / 3, by omega⟩
    have h2 : t ^ 2 = 3 * (3 * s ^ 2) := by
      rw [hs]; ring
    omega
  · obtain ⟨s, hs⟩ : ∃ s, t = 3 * s + 1 := ⟨t / 3, by omega⟩
    have h2 : t ^ 2 = 3 * (3 * s ^ 2 + 2 * s) + 1 := by
      rw [hs]; ring
    omega
  · obtain ⟨s, hs⟩ : ∃ s, t = 3 * s + 2 := ⟨t / 3, by omega⟩
    have h2 : t ^ 2 = 3 * (3 * s ^ 2 + 4 * s + 1) + 1 := by
      rw [hs]; ring
    omega


/-- Unwinding the normalized pattern. -/
theorem repr123_of_pattern {m A B C : ℤ} (h : A ^ 2 + B ^ 2 + C ^ 2 = 6 * m)
    (h1 : (6 : ℤ) ∣ B - A) (h2 : (6 : ℤ) ∣ A + B - C) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 = m := by
  obtain ⟨z, hz⟩ := h1
  obtain ⟨w, hw⟩ := h2
  have hB : B = A + 6 * z := by linarith
  subst hB
  have hC : C = 2 * A + 6 * z - 6 * w := by linarith
  subst hC
  refine ⟨A + 3 * z - 2 * w, w, z, ?_⟩
  have h6 : (6 : ℤ) ≠ 0 := by norm_num
  refine mul_left_cancel₀ h6 ?_
  linear_combination h

/-- Sign normalization: make the residue mod 3 equal to 1. -/
private lemma sign_to_one {v : ℤ} (h3 : ¬ (3 : ℤ) ∣ v) :
    ∃ w : ℤ, (w = v ∨ w = -v) ∧ w % 3 = 1 := by
  have hv3 : v % 3 = 1 ∨ v % 3 = 2 := by omega
  rcases hv3 with h | h
  · exact ⟨v, Or.inl rfl, h⟩
  · exact ⟨-v, Or.inr rfl, by omega⟩

/-- Sign normalization: make the residue mod 3 equal to 2. -/
private lemma sign_to_two {v : ℤ} (h3 : ¬ (3 : ℤ) ∣ v) :
    ∃ w : ℤ, (w = v ∨ w = -v) ∧ w % 3 = 2 := by
  have hv3 : v % 3 = 1 ∨ v % 3 = 2 := by omega
  rcases hv3 with h | h
  · exact ⟨-v, Or.inr rfl, by omega⟩
  · exact ⟨v, Or.inl rfl, h⟩

/-- In a representation `a² + b² + c² = 6m` with `3 ∤ m`, all three
entries are coprime to 3. -/
private lemma coprime_three_of_sum {m a b c : ℤ} (hm3 : ¬ (3 : ℤ) ∣ m)
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 6 * m) :
    ¬ (3 : ℤ) ∣ a ∧ ¬ (3 : ℤ) ∣ b ∧ ¬ (3 : ℤ) ∣ c := by
  have hsum : (a ^ 2 + b ^ 2 + c ^ 2) % 3 = 0 := by omega
  rcases sq_mod_three a with ⟨ha2, ha⟩ | ⟨ha2, ha⟩ <;>
    rcases sq_mod_three b with ⟨hb2, hb⟩ | ⟨hb2, hb⟩ <;>
      rcases sq_mod_three c with ⟨hc2, hc⟩ | ⟨hc2, hc⟩
  · -- all divisible: 9 ∣ 6m forces 3 ∣ m
    exfalso
    obtain ⟨a', rfl⟩ : ∃ t, a = 3 * t := ⟨a / 3, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ t, b = 3 * t := ⟨b / 3, by omega⟩
    obtain ⟨c', rfl⟩ : ∃ t, c = 3 * t := ⟨c / 3, by omega⟩
    have h9 : 3 * (a' ^ 2 + b' ^ 2 + c' ^ 2) = 2 * m := by linarith
    have h3m : (3 : ℤ) ∣ 2 * m := ⟨a' ^ 2 + b' ^ 2 + c' ^ 2, h9.symm⟩
    omega
  all_goals first
    | (exact ⟨by omega, by omega, by omega⟩)
    | (exfalso; omega)

/-- Slotting plus sign normalization produce the pattern. -/
private lemma pattern_of_slots {m p q r : ℤ} (h : p ^ 2 + q ^ 2 + r ^ 2 = 6 * m)
    (hpq : p % 2 = q % 2) (hr2 : r % 2 = 0)
    (h3p : ¬ (3 : ℤ) ∣ p) (h3q : ¬ (3 : ℤ) ∣ q) (h3r : ¬ (3 : ℤ) ∣ r) :
    ∃ A B C : ℤ, A ^ 2 + B ^ 2 + C ^ 2 = 6 * m ∧
      (6 : ℤ) ∣ B - A ∧ (6 : ℤ) ∣ A + B - C := by
  obtain ⟨A, hAe, hA3⟩ := sign_to_one h3p
  obtain ⟨B, hBe, hB3⟩ := sign_to_one h3q
  obtain ⟨C, hCe, hC3⟩ := sign_to_two h3r
  have hA2 : A ^ 2 = p ^ 2 := by rcases hAe with rfl | rfl <;> ring
  have hB2 : B ^ 2 = q ^ 2 := by rcases hBe with rfl | rfl <;> ring
  have hC2 : C ^ 2 = r ^ 2 := by rcases hCe with rfl | rfl <;> ring
  have hApar : A % 2 = p % 2 := by rcases hAe with rfl | rfl <;> omega
  have hBpar : B % 2 = q % 2 := by rcases hBe with rfl | rfl <;> omega
  have hCpar : C % 2 = 0 := by rcases hCe with rfl | rfl <;> omega
  refine ⟨A, B, C, by linear_combination h + hA2 + hB2 + hC2, by omega, by omega⟩

/-- Every three-squares representation of `6m` (`3 ∤ m`) normalizes into
the pattern. -/
theorem exists_pattern {m : ℤ} (hm3 : ¬ (3 : ℤ) ∣ m) {a b c : ℤ}
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 6 * m) :
    ∃ A B C : ℤ, A ^ 2 + B ^ 2 + C ^ 2 = 6 * m ∧
      (6 : ℤ) ∣ B - A ∧ (6 : ℤ) ∣ A + B - C := by
  obtain ⟨h3a, h3b, h3c⟩ := coprime_three_of_sum hm3 h
  rcases Int.even_or_odd a with ⟨s, hs⟩ | ⟨s, hs⟩ <;>
    rcases Int.even_or_odd b with ⟨t, ht⟩ | ⟨t, ht⟩ <;>
      rcases Int.even_or_odd c with ⟨u, hu⟩ | ⟨u, hu⟩
  · -- (e, e, e)
    exact pattern_of_slots h (by omega) (by omega) h3a h3b h3c
  · -- (e, e, o): one odd — parity contradiction
    exfalso
    have hexp : a ^ 2 + b ^ 2 + c ^ 2
        = 2 * (2 * s ^ 2 + 2 * t ^ 2 + 2 * u ^ 2 + 2 * u) + 1 := by
      rw [hs, ht, hu]; ring
    omega
  · -- (e, o, e): slots (b ↦ A?) no — odds {b}: contradiction
    exfalso
    have hexp : a ^ 2 + b ^ 2 + c ^ 2
        = 2 * (2 * s ^ 2 + 2 * t ^ 2 + 2 * t + 2 * u ^ 2) + 1 := by
      rw [hs, ht, hu]; ring
    omega
  · -- (e, o, o): odds {b, c} → slots (b, c, a)
    exact pattern_of_slots (m := m) (p := b) (q := c) (r := a)
      (by linear_combination h) (by omega) (by omega) h3b h3c h3a
  · -- (o, e, e): odds {a}: contradiction
    exfalso
    have hexp : a ^ 2 + b ^ 2 + c ^ 2
        = 2 * (2 * s ^ 2 + 2 * s + 2 * t ^ 2 + 2 * u ^ 2) + 1 := by
      rw [hs, ht, hu]; ring
    omega
  · -- (o, e, o): odds {a, c} → slots (a, c, b)
    exact pattern_of_slots (m := m) (p := a) (q := c) (r := b)
      (by linear_combination h) (by omega) (by omega) h3a h3c h3b
  · -- (o, o, e): slots (a, b, c)
    exact pattern_of_slots h (by omega) (by omega) h3a h3b h3c
  · -- (o, o, o): contradiction
    exfalso
    have hexp : a ^ 2 + b ^ 2 + c ^ 2
        = 2 * (2 * s ^ 2 + 2 * s + 2 * t ^ 2 + 2 * t + 2 * u ^ 2 + 2 * u) + 3 := by
      rw [hs, ht, hu]; ring
    omega

/-- The core case: `3 ∤ m`, `4 ∤ m`, `m ≢ 10 (mod 16)`. -/
theorem repr123_core (m : ℕ) (hm : 0 < m) (hm3 : ¬ 3 ∣ m) (hm4 : ¬ 4 ∣ m)
    (h16 : m % 16 ≠ 10) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 = (m : ℤ) := by
  have havoid : ∀ a b : ℕ, 6 * m ≠ 4 ^ a * (8 * b + 7) := by
    intro a b hab
    match a with
    | 0 =>
      rw [pow_zero, one_mul] at hab
      omega
    | 1 =>
      rw [pow_one] at hab
      omega
    | (a' + 2) =>
      have hexp : 6 * m = 16 * (4 ^ a' * (8 * b + 7)) := by
        rw [hab]; ring
      have h8 : (8 : ℕ) ∣ 3 * m := ⟨4 ^ a' * (8 * b + 7), by omega⟩
      omega
  obtain ⟨x, y, z, hxyz⟩ := Ankeny.sum_three_squares (6 * m) (by omega) havoid
  have hxyz' : x ^ 2 + y ^ 2 + z ^ 2 = 6 * (m : ℤ) := by
    push_cast at hxyz
    linarith
  have hm3Z : ¬ (3 : ℤ) ∣ (m : ℤ) := by
    intro hd
    exact hm3 (by exact_mod_cast hd)
  obtain ⟨A, B, C, hp, h1, h2⟩ := exists_pattern hm3Z hxyz'
  exact repr123_of_pattern hp h1 h2

/-- The `3 ∣ m` bridge: `3(b² + 2c²) = (b+2c)² + 2(b−c)²`. -/
theorem repr123_three_mul (u : ℕ) (hu : 0 < u)
    (h112 : ∀ a b : ℕ, 2 * u ≠ 4 ^ a * (8 * b + 7)) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 = ((3 * u : ℕ) : ℤ) := by
  obtain ⟨x, y, z, h⟩ := represents_112 u hu h112
  refine ⟨y + 2 * z, y - z, x, ?_⟩
  push_cast
  linear_combination (3 : ℤ) * h

/-- **Sufficiency for x² + 2y² + 3z².** -/
theorem represents_123 (n : ℕ) (hn : 0 < n)
    (hform : ∀ a b : ℕ, n ≠ 4 ^ a * (16 * b + 10)) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 = (n : ℤ) := by
  revert hn hform
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn hform
    by_cases h4 : 4 ∣ n
    · obtain ⟨n', rfl⟩ := h4
      obtain ⟨x, y, z, hxyz⟩ := IH n' (by omega) (by omega)
        (fun a b hab => hform (a + 1) b (by rw [hab]; ring))
      exact ⟨2 * x, 2 * y, 2 * z, by push_cast; linear_combination (4 : ℤ) * hxyz⟩
    · by_cases h3 : 3 ∣ n
      · obtain ⟨u, rfl⟩ := h3
        have hu : 0 < u := by omega
        have h112 : ∀ a b : ℕ, 2 * u ≠ 4 ^ a * (8 * b + 7) := by
          intro a b hab
          match a with
          | 0 =>
            rw [pow_zero, one_mul] at hab
            omega
          | (a' + 1) =>
            have hu2 : u = 2 * (4 ^ a' * (8 * b + 7)) := by
              have hexp : 2 * u = 4 * (4 ^ a' * (8 * b + 7)) := by
                rw [hab]; ring
              omega
            refine hform a' (3 * b + 2) ?_
            rw [hu2]; ring
        exact repr123_three_mul u hu h112
      · have h16 : n % 16 ≠ 10 := by
          intro h10
          exact hform 0 (n / 16) (by rw [pow_zero, one_mul]; omega)
        exact repr123_core n hn h3 h4 h16

end Ternary
namespace Ternary125

/-! ### §39  The binary theorem x² + 2y²: Euler descent and criterion -/

private lemma comp12 (x y u v : ℤ) :
    (x ^ 2 + 2 * y ^ 2) * (u ^ 2 + 2 * v ^ 2)
      = (x * u + 2 * y * v) ^ 2 + 2 * (x * v - y * u) ^ 2 := by
  ring

private lemma balanced12 (x : ℤ) (k : ℕ) (hk : 0 < k) :
    ∃ t s : ℤ, x - t = (k : ℤ) * s ∧ 4 * t ^ 2 ≤ ((k : ℕ) : ℤ) ^ 2 := by
  have hkz : (0:ℤ) < (k:ℤ) := by exact_mod_cast hk
  have h0 : 0 ≤ x % (k:ℤ) := Int.emod_nonneg x (by omega)
  have h1 : x % (k:ℤ) < (k:ℤ) := Int.emod_lt_of_pos x hkz
  by_cases hb : 2 * (x % (k:ℤ)) ≤ (k:ℤ)
  · refine ⟨x % (k:ℤ), x / (k:ℤ), ?_, by nlinarith⟩
    rw [Int.emod_def]
    ring
  · refine ⟨x % (k:ℤ) - (k:ℤ), x / (k:ℤ) + 1, ?_, by nlinarith⟩
    rw [Int.emod_def]
    ring

private lemma descent12 : ∀ k : ℕ, 0 < k → ∀ p : ℕ, p.Prime → k < p →
    (∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = (k : ℤ) * p) →
    ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = (p : ℤ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    intro hk p hp hkp hex
    obtain ⟨x, y, hxy⟩ := hex
    by_cases h1 : k = 1
    · subst h1
      exact ⟨x, y, by simpa using hxy⟩
    · have hkz : ((k:ℕ):ℤ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      obtain ⟨x', sx, hsx, hxb⟩ := balanced12 x k (by omega)
      obtain ⟨y', sy, hsy, hyb⟩ := balanced12 y k (by omega)
      have hx' : x' = x - (k:ℤ) * sx := by omega
      have hy' : y' = y - (k:ℤ) * sy := by omega
      rw [hx'] at hxb
      rw [hy'] at hyb
      set K : ℤ := (p:ℤ) + (k:ℤ)*sx^2 - 2*sx*x + 2*(k:ℤ)*sy^2 - 4*sy*y with hKdef
      have hE1 : (x - (k:ℤ)*sx)^2 + 2*(y - (k:ℤ)*sy)^2 = (k:ℤ) * K := by
        rw [hKdef]
        linear_combination hxy
      have hK0 : 0 ≤ K := by
        nlinarith [sq_nonneg (x - (k:ℤ)*sx), sq_nonneg (y - (k:ℤ)*sy), hE1]
      have hKk : 4 * K ≤ 3 * (k:ℤ) := by nlinarith [hE1, hxb, hyb]
      have hKlt : K < (k:ℤ) := by omega
      rcases (by omega : K = 0 ∨ (1 ≤ K ∧ K < (k:ℤ))) with h0 | ⟨hK1, hKlt'⟩
      · -- K = 0 : both residues vanish, forcing k ∣ p
        exfalso
        have hx0 : (x - (k:ℤ)*sx)^2 = 0 := by
          nlinarith [sq_nonneg (x - (k:ℤ)*sx), sq_nonneg (y - (k:ℤ)*sy), hE1]
        have hy0 : (y - (k:ℤ)*sy)^2 = 0 := by
          nlinarith [sq_nonneg (x - (k:ℤ)*sx), sq_nonneg (y - (k:ℤ)*sy), hE1]
        have hxe : x = (k:ℤ)*sx := by nlinarith [sq_nonneg (x - (k:ℤ)*sx)]
        have hye : y = (k:ℤ)*sy := by nlinarith [sq_nonneg (y - (k:ℤ)*sy)]
        have hdp : ((k:ℕ):ℤ) * (p:ℤ) = (k:ℤ) * ((k:ℤ) * (sx^2 + 2*sy^2)) := by
          linear_combination -hxy + (x + (k:ℤ)*sx) * hxe + 2 * (y + (k:ℤ)*sy) * hye
        have hpk : (p:ℤ) = (k:ℤ) * (sx^2 + 2*sy^2) :=
          mul_left_cancel₀ hkz hdp
        have hdvd : (k:ℕ) ∣ p := by
          have : ((k:ℕ):ℤ) ∣ (p:ℤ) := Dvd.intro _ hpk.symm
          exact_mod_cast this
        rcases (Nat.Prime.eq_one_or_self_of_dvd hp k hdvd) with h | h <;> omega
      · -- 1 ≤ K < k : compose and recurse
        have hbig : ((k:ℕ):ℤ)^2 * (((p:ℤ) - sx*x - 2*sy*y)^2 + 2*(y*sx - x*sy)^2)
            = ((k:ℕ):ℤ)^2 * (K * p) := by
          rw [hKdef]
          linear_combination ((k:ℤ)^2*sx^2 + 2*(k:ℤ)^2*sy^2) * hxy
        have hcomp : (((p:ℤ) - sx*x - 2*sy*y)^2 + 2*(y*sx - x*sy)^2)
            = K * p := by
          have hk2 : ((k:ℕ):ℤ)^2 ≠ 0 := pow_ne_zero 2 hkz
          exact mul_left_cancel₀ hk2 hbig
        have hKt : K.toNat < k := by omega
        have hKt0 : 0 < K.toNat := by omega
        have hKtp : K.toNat < p := by omega
        refine IH K.toNat hKt hKt0 p hp hKtp ⟨(p:ℤ) - sx*x - 2*sy*y, y*sx - x*sy, ?_⟩
        have hc : ((K.toNat : ℕ) : ℤ) = K := Int.toNat_of_nonneg hK0
        rw [hc]
        exact hcomp

/-- A prime `p ≡ 1, 3 (mod 8)` is of the form `x² + 2y²`. -/
theorem prime_sq_add_two_sq (p : ℕ) (hp : p.Prime)
    (h8 : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = (p : ℤ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hsq : IsSquare (-2 : ZMod p) :=
    (ZMod.exists_sq_eq_neg_two_iff hp2).mpr h8
  obtain ⟨r, hr⟩ := hsq
  set s : ℤ := ((r.val : ℕ) : ℤ) with hs
  have hcast : ((s : ℤ) : ZMod p) = r := by
    rw [hs]
    push_cast
    rw [ZMod.natCast_val, ZMod.cast_id]
  have hdvd : (p : ℤ) ∣ s ^ 2 + 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hcast]
    linear_combination -hr
  obtain ⟨kz, hkz⟩ := hdvd
  have hkpos : 0 < kz := by nlinarith [sq_nonneg s]
  have hsbound : s < p := by
    rw [hs]
    exact_mod_cast ZMod.val_lt r
  have hs0 : 0 ≤ s := by
    rw [hs]
    positivity
  have hkbound : kz < p := by nlinarith [hkz]
  refine descent12 kz.toNat (by omega) p hp (by omega) ⟨s, 1, ?_⟩
  have hc : ((kz.toNat : ℕ) : ℤ) = kz := Int.toNat_of_nonneg (by omega)
  rw [hc]
  linear_combination hkz

private lemma sq2_mul {a b : ℤ} (ha : ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = a)
    (hb : ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = b) :
    ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = a * b := by
  obtain ⟨x, y, hx⟩ := ha
  obtain ⟨u, v, hu⟩ := hb
  refine ⟨x * u + 2 * y * v, x * v - y * u, ?_⟩
  rw [← hx, ← hu]
  exact (comp12 x y u v).symm

private lemma sq2_squarefree : ∀ c : ℕ, Squarefree c →
    (∀ p : ℕ, p.Prime → p ∣ c → p % 8 ≠ 5 ∧ p % 8 ≠ 7) →
    ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = (c : ℤ) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c IH =>
    intro hsf hcond
    by_cases hc1 : c = 1
    · exact ⟨1, 0, by rw [hc1]; norm_num⟩
    · have hc0 : c ≠ 0 := by
        intro h0
        rw [h0] at hsf
        exact not_squarefree_zero hsf
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hc1
      obtain ⟨c', rfl⟩ := hpd
      have hc'0 : c' ≠ 0 := by
        intro h0
        exact hc0 (by rw [h0, Nat.mul_zero])
      have hp8 := hcond p hp (dvd_mul_right p c')
      have hsf' : Squarefree c' := Squarefree.squarefree_of_dvd (dvd_mul_left c' p) hsf
      have hlt : c' < p * c' := by
        have h2 := hp.two_le
        have h1 : 1 ≤ c' := by omega
        nlinarith
      have hrepc' := IH c' hlt hsf'
        (fun q hq hqd => hcond q hq (hqd.mul_left p))
      have hrepp : ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = (p : ℤ) := by
        by_cases hp2 : p = 2
        · exact ⟨0, 1, by rw [hp2]; norm_num⟩
        · have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
          exact prime_sq_add_two_sq p hp (by omega)
      have := sq2_mul hrepp hrepc'
      rwa [show ((p : ℤ)) * (c' : ℤ) = ((p * c' : ℕ) : ℤ) by push_cast; ring] at this

/-- **The x² + 2y² criterion** (sufficiency): if every prime `≡ 5, 7 (mod 8)`
divides `v` to even order, then `v = x² + 2y²`. -/
theorem sq_add_two_sq_of_even_valuations (v : ℕ) (hv : v ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p % 8 = 5 ∨ p % 8 = 7 → Even (padicValNat p v)) :
    ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = (v : ℤ) := by
  obtain ⟨c, k, hck, hsf⟩ := Nat.sq_mul_squarefree v
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0] at hck
    simp at hck
    exact hv hck.symm
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0] at hck
    simp at hck
    exact hv hck.symm
  have hcond : ∀ p : ℕ, p.Prime → p ∣ c → p % 8 ≠ 5 ∧ p % 8 ≠ 7 := by
    intro p hpp hpc
    haveI : Fact p.Prime := ⟨hpp⟩
    have key : ¬ (p % 8 = 5 ∨ p % 8 = 7) := by
      intro h8
      have heven := h p hpp h8
      obtain ⟨c', hc'⟩ := hpc
      have hc'ne : c' ≠ 0 := by
        rintro rfl
        rw [Nat.mul_zero] at hc'
        exact hc0 hc'
      have hpc' : ¬ p ∣ c' := by
        rintro ⟨w, hw⟩
        have hunit := Nat.isUnit_iff.mp (hsf p ⟨w, by rw [hc', hw]; ring⟩)
        have h2le := hpp.two_le
        omega
      have hval : padicValNat p v = 2 * padicValNat p k + 1 := by
        rw [← hck, hc']
        rw [show k ^ 2 * (p * c') = p * (c' * k ^ 2) by ring]
        rw [padicValNat.mul hpp.pos.ne'
            (Nat.mul_ne_zero hc'ne (pow_ne_zero 2 hk0)),
          padicValNat.self hpp.one_lt,
          padicValNat.mul hc'ne (pow_ne_zero 2 hk0),
          padicValNat.pow]
        have h0 : padicValNat p c' = 0 := padicValNat.eq_zero_of_not_dvd hpc'
        omega
      rw [hval] at heven
      obtain ⟨j, hj⟩ := heven
      omega
    exact ⟨fun h5 => key (Or.inl h5), fun h7 => key (Or.inr h7)⟩
  obtain ⟨x, y, hxy⟩ := sq2_squarefree c hsf hcond
  refine ⟨(k : ℤ) * x, (k : ℤ) * y, ?_⟩
  rw [← hck]
  push_cast
  linear_combination ((k : ℤ) ^ 2) * hxy

end Ternary125


namespace Ankeny125
open Ankeny

private lemma gamma_five_half' :
    Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
  rw [Real.Gamma_add_one (by norm_num), show ((3 : ℝ) / 2) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring


/-! ### §40a  Machine algebra for x² + 2y² + 5z² -/

open Ankeny Ternary125

/-- Machine I: `R = t(cx + By) + 2m z`, `Q = 5R² + ψ`, `ch' = B² + 40m`. -/
def formR125 (m c B t x y z : ℤ) : ℤ := t * (c * x + B * y) + 2 * m * z

def formQ125I (m c B h' t x y z : ℤ) : ℤ :=
  5 * formR125 m c B t x y z ^ 2 + formPsi c B h' x y

/-- Machine II: `Q = R² + 5ψ`, `ch' = b² + 8u`. -/
def formQ125II (u c b h' t x y z : ℤ) : ℤ :=
  formR125 u c b t x y z ^ 2 + 5 * formPsi c b h' x y

theorem formQ125I_pos {m c B h' t : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = B ^ 2 + 40 * m) {x y z : ℤ}
    (hxyz : ¬(x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < formQ125I m c B h' t x y z := by
  have h40 : (0 : ℤ) < 40 * m := by linarith
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    have hz : z ≠ 0 := fun hz => hxyz ⟨rfl, rfl, hz⟩
    have hQ : formQ125I m c B h' t 0 0 z = 5 * (2 * m * z) ^ 2 := by
      unfold formQ125I formR125 formPsi
      ring
    rw [hQ]
    have hmz : 2 * m * z ≠ 0 := mul_ne_zero (by positivity) hz
    rcases lt_or_gt_of_ne hmz with h' | h' <;> nlinarith
  · have hxy' : x ≠ 0 ∨ y ≠ 0 := by tauto
    have h1 := formPsi_pos hc h40 hch hxy'
    have h2 := sq_nonneg (formR125 m c B t x y z)
    unfold formQ125I
    linarith

theorem formQ125II_pos {u c b h' t : ℤ} (hc : 0 < c) (hu : 0 < u)
    (hch : c * h' = b ^ 2 + 8 * u) {x y z : ℤ}
    (hxyz : ¬(x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < formQ125II u c b h' t x y z := by
  have h8 : (0 : ℤ) < 8 * u := by linarith
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    have hz : z ≠ 0 := fun hz => hxyz ⟨rfl, rfl, hz⟩
    have hQ : formQ125II u c b h' t 0 0 z = (2 * u * z) ^ 2 := by
      unfold formQ125II formR125 formPsi
      ring
    rw [hQ]
    have hmz : 2 * u * z ≠ 0 := mul_ne_zero (by positivity) hz
    rcases lt_or_gt_of_ne hmz with h' | h' <;> nlinarith
  · have hxy' : x ≠ 0 ∨ y ≠ 0 := by tauto
    have h1 := formPsi_pos hc h8 hch hxy'
    have h2 := sq_nonneg (formR125 u c b t x y z)
    unfold formQ125II
    linarith

theorem mu_dvd_formQ125I {m c B h' t : ℤ} (hch : c * h' = B ^ 2 + 40 * m)
    (hmt : 4 * m ∣ 5 * c * t ^ 2 + 1) (hcm : IsCoprime c (4 * m)) (x y z : ℤ) :
    4 * m ∣ formQ125I m c B h' t x y z := by
  obtain ⟨k, hk⟩ := hmt
  have hdvd : 4 * m ∣ c * formQ125I m c B h' t x y z := by
    refine ⟨k * (c * x + B * y) ^ 2 + 5 * c * t * (c * x + B * y) * z
      + 5 * c * m * z ^ 2 + 10 * y ^ 2, ?_⟩
    unfold formQ125I formR125 formPsi
    linear_combination ((c * x + B * y) ^ 2) * hk + y ^ 2 * hch
  exact hcm.symm.dvd_of_dvd_mul_left hdvd

theorem mu_dvd_formQ125II {u c b h' t : ℤ} (hch : c * h' = b ^ 2 + 8 * u)
    (hut : 4 * u ∣ c * t ^ 2 + 5) (hcu : IsCoprime c (4 * u)) (x y z : ℤ) :
    4 * u ∣ formQ125II u c b h' t x y z := by
  obtain ⟨k, hk⟩ := hut
  have hdvd : 4 * u ∣ c * formQ125II u c b h' t x y z := by
    refine ⟨k * (c * x + b * y) ^ 2 + c * t * (c * x + b * y) * z
      + c * u * z ^ 2 + 10 * y ^ 2, ?_⟩
    unfold formQ125II formR125 formPsi
    linear_combination ((c * x + b * y) ^ 2) * hk + 5 * y ^ 2 * hch
  exact hcu.symm.dvd_of_dvd_mul_left hdvd

/-- Sandwich: a positive multiple of `μ` with `4v < 15μ` is `μ`, `2μ` or `3μ`. -/
theorem eq_mu_or_23 {μ v : ℤ} (hμ : 0 < μ) (hv : μ ∣ v)
    (h0 : 0 < v) (h2 : 4 * v < 15 * μ) : v = μ ∨ v = 2 * μ ∨ v = 3 * μ := by
  obtain ⟨k, rfl⟩ := hv
  have h1 : 1 ≤ k := by nlinarith
  have hk2 : k < 4 := by nlinarith
  interval_cases k
  · exact Or.inl (by ring)
  · exact Or.inr (Or.inl (by ring))
  · exact Or.inr (Or.inr (by ring))

private lemma zmod5_sq (a : ZMod 5) : a ^ 2 ≠ 2 ∧ a ^ 2 ≠ 3 := by
  revert a; decide

/-- Machine I mod-5 identity: `c·Q = A² + 5(…)`. -/
theorem cQ125I_mod5 {m c B h' t : ℤ} (hch : c * h' = B ^ 2 + 40 * m) (x y z : ℤ) :
    c * formQ125I m c B h' t x y z
      = (c * x + B * y) ^ 2
        + 5 * (c * t ^ 2 * (c * x + B * y) ^ 2
          + 4 * c * t * (c * x + B * y) * m * z + 4 * c * m ^ 2 * z ^ 2
          + 8 * m * y ^ 2) := by
  unfold formQ125I formR125 formPsi
  linear_combination y ^ 2 * hch

/-- Machine II mod-5 identity: `c·Q = cR² + 5(A² + 8u y²)`. -/
theorem cQ125II_mod5 {u c b h' t : ℤ} (hch : c * h' = b ^ 2 + 8 * u) (x y z : ℤ) :
    c * formQ125II u c b h' t x y z
      = c * formR125 u c b t x y z ^ 2
        + 5 * ((c * x + b * y) ^ 2 + 8 * u * y ^ 2) := by
  unfold formQ125II formR125 formPsi
  linear_combination 5 * y ^ 2 * hch

/-- Kill `8m` and `12m` for machine I (`cm ≡ 1 (mod 5)`). -/
theorem formQ125I_kill {m c B h' t : ℤ} (hch : c * h' = B ^ 2 + 40 * m)
    (hc5 : ((c * m : ℤ) : ZMod 5) = 1) (x y z : ℤ) :
    formQ125I m c B h' t x y z ≠ 8 * m ∧ formQ125I m c B h' t x y z ≠ 12 * m := by
  constructor <;> intro hQ <;>
  · have hkey := cQ125I_mod5 (t := t) hch x y z
    rw [hQ] at hkey
    have hcast := congrArg (fun w : ℤ => (w : ZMod 5)) hkey
    push_cast at hcast
    have h5 : (5 : ZMod 5) = 0 := by decide
    rw [h5, zero_mul, add_zero] at hcast
    push_cast at hc5
    first
      | (exact (zmod5_sq (((c : ℤ) : ZMod 5) * ((x : ℤ) : ZMod 5)
          + ((B : ℤ) : ZMod 5) * ((y : ℤ) : ZMod 5))).2
          (by linear_combination -hcast + 8 * hc5 + h5))
      | (exact (zmod5_sq (((c : ℤ) : ZMod 5) * ((x : ℤ) : ZMod 5)
          + ((B : ℤ) : ZMod 5) * ((y : ℤ) : ZMod 5))).1
          (by linear_combination -hcast + 12 * hc5 + 2 * h5))

/-- Kill `8u` and `12u` for machine II (`u ≡ ±1 (mod 5)`). -/
theorem formQ125II_kill {u c b h' t : ℤ} (hch : c * h' = b ^ 2 + 8 * u)
    (hc0 : ((c : ℤ) : ZMod 5) ≠ 0)
    (hu5 : ((u : ℤ) : ZMod 5) = 1 ∨ ((u : ℤ) : ZMod 5) = 4) (x y z : ℤ) :
    formQ125II u c b h' t x y z ≠ 8 * u ∧ formQ125II u c b h' t x y z ≠ 12 * u := by
  have hbad : ∀ cc w v5 : ZMod 5, cc ≠ 0 → (v5 = 1 ∨ v5 = 4) →
      cc * (8 * v5) ≠ cc * w ^ 2 ∧ cc * (12 * v5) ≠ cc * w ^ 2 := by decide
  constructor <;> intro hQ <;>
  · have hkey := cQ125II_mod5 (t := t) hch x y z
    rw [hQ] at hkey
    have hcast := congrArg (fun w : ℤ => (w : ZMod 5)) hkey
    push_cast at hcast
    have h5 : (5 : ZMod 5) = 0 := by decide
    rw [h5, zero_mul, add_zero] at hcast
    first
      | (exact (hbad ((c : ℤ) : ZMod 5) ((formR125 u c b t x y z : ℤ) : ZMod 5)
          ((u : ℤ) : ZMod 5) hc0 hu5).1 (by push_cast; linear_combination hcast))
      | (exact (hbad ((c : ℤ) : ZMod 5) ((formR125 u c b t x y z : ℤ) : ZMod 5)
          ((u : ℤ) : ZMod 5) hc0 hu5).2 (by push_cast; linear_combination hcast))

/-! ### §40b  Descents and cores -/

/-- Descent I: `4m = 5R² + X² + 2Y²` with `m` odd forces all even. -/
theorem descent125I {m R X Y : ℤ} (hodd : m % 2 = 1)
    (h : 5 * R ^ 2 + X ^ 2 + 2 * Y ^ 2 = 4 * m) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = m := by
  rcases Int.even_or_odd R with ⟨r, hR⟩ | ⟨r, hR⟩ <;>
    rcases Int.even_or_odd X with ⟨s, hX⟩ | ⟨s, hX⟩ <;>
      rcases Int.even_or_odd Y with ⟨w, hY⟩ | ⟨w, hY⟩
  · -- (e,e,e)
    refine ⟨s, w, r, ?_⟩
    have h4 : 4 * (s ^ 2 + 2 * w ^ 2 + 5 * r ^ 2) = 4 * m := by
      rw [hR, hX, hY] at h
      linear_combination h
    omega
  · exfalso
    rw [hR, hX, hY] at h
    have hexp : 5 * (r + r) ^ 2 + (s + s) ^ 2 + 2 * (2 * w + 1) ^ 2
        = 4 * (5 * r ^ 2 + s ^ 2 + 2 * w ^ 2 + 2 * w) + 2 := by ring
    omega
  · exfalso
    rw [hR, hX, hY] at h
    have hexp : 5 * (r + r) ^ 2 + (2 * s + 1) ^ 2 + 2 * (w + w) ^ 2
        = 4 * (5 * r ^ 2 + s ^ 2 + s + 2 * w ^ 2) + 1 := by ring
    omega
  · exfalso
    rw [hR, hX, hY] at h
    have hexp : 5 * (r + r) ^ 2 + (2 * s + 1) ^ 2 + 2 * (2 * w + 1) ^ 2
        = 4 * (5 * r ^ 2 + s ^ 2 + s + 2 * w ^ 2 + 2 * w) + 3 := by ring
    omega
  · exfalso
    rw [hR, hX, hY] at h
    have hexp : 5 * (2 * r + 1) ^ 2 + (s + s) ^ 2 + 2 * (w + w) ^ 2
        = 4 * (5 * r ^ 2 + 5 * r + s ^ 2 + 2 * w ^ 2 + 1) + 1 := by ring
    omega
  · exfalso
    rw [hR, hX, hY] at h
    have hexp : 5 * (2 * r + 1) ^ 2 + (s + s) ^ 2 + 2 * (2 * w + 1) ^ 2
        = 4 * (5 * r ^ 2 + 5 * r + s ^ 2 + 2 * w ^ 2 + 2 * w + 1) + 3 := by ring
    omega
  · exfalso
    rw [hR, hX, hY] at h
    have hexp : 5 * (2 * r + 1) ^ 2 + (2 * s + 1) ^ 2 + 2 * (w + w) ^ 2
        = 4 * (5 * r ^ 2 + 5 * r + s ^ 2 + s + 2 * w ^ 2 + 1) + 2 := by ring
    omega
  · -- (o,o,o): dies because m would be even
    exfalso
    rw [hR, hX, hY] at h
    obtain ⟨e, he⟩ := Int.even_mul_succ_self r
    obtain ⟨f, hf⟩ := Int.even_mul_succ_self s
    obtain ⟨g, hg⟩ := Int.even_mul_succ_self w
    have hexp : 5 * (2 * r + 1) ^ 2 + (2 * s + 1) ^ 2 + 2 * (2 * w + 1) ^ 2
        = 8 * (5 * e + f + 2 * g + 1) := by
      linear_combination 20 * he + 4 * hf + 8 * hg
    omega

/-- Descent II: `4u = R² + 5X² + 10Y²` with `u` odd forces all even. -/
theorem descent125II {u R X Y : ℤ} (hodd : u % 2 = 1)
    (h : R ^ 2 + 5 * X ^ 2 + 10 * Y ^ 2 = 4 * u) :
    ∃ x y z : ℤ, x ^ 2 + 5 * y ^ 2 + 10 * z ^ 2 = u := by
  rcases Int.even_or_odd R with ⟨r, hR⟩ | ⟨r, hR⟩ <;>
    rcases Int.even_or_odd X with ⟨s, hX⟩ | ⟨s, hX⟩ <;>
      rcases Int.even_or_odd Y with ⟨w, hY⟩ | ⟨w, hY⟩
  · refine ⟨r, s, w, ?_⟩
    have h4 : 4 * (r ^ 2 + 5 * s ^ 2 + 10 * w ^ 2) = 4 * u := by
      rw [hR, hX, hY] at h
      linear_combination h
    omega
  · exfalso
    rw [hR, hX, hY] at h
    have hexp : (r + r) ^ 2 + 5 * (s + s) ^ 2 + 10 * (2 * w + 1) ^ 2
        = 4 * (r ^ 2 + 5 * s ^ 2 + 10 * w ^ 2 + 10 * w + 2) + 2 := by ring
    omega
  · exfalso
    rw [hR, hX, hY] at h
    have hexp : (r + r) ^ 2 + 5 * (2 * s + 1) ^ 2 + 10 * (w + w) ^ 2
        = 4 * (r ^ 2 + 5 * s ^ 2 + 5 * s + 10 * w ^ 2 + 1) + 1 := by ring
    omega
  · exfalso
    rw [hR, hX, hY] at h
    have hexp : (r + r) ^ 2 + 5 * (2 * s + 1) ^ 2 + 10 * (2 * w + 1) ^ 2
        = 4 * (r ^ 2 + 5 * s ^ 2 + 5 * s + 10 * w ^ 2 + 10 * w + 3) + 3 := by ring
    omega
  · exfalso
    rw [hR, hX, hY] at h
    have hexp : (2 * r + 1) ^ 2 + 5 * (s + s) ^ 2 + 10 * (w + w) ^ 2
        = 4 * (r ^ 2 + r + 5 * s ^ 2 + 10 * w ^ 2) + 1 := by ring
    omega
  · exfalso
    rw [hR, hX, hY] at h
    have hexp : (2 * r + 1) ^ 2 + 5 * (s + s) ^ 2 + 10 * (2 * w + 1) ^ 2
        = 4 * (r ^ 2 + r + 5 * s ^ 2 + 10 * w ^ 2 + 10 * w + 2) + 3 := by ring
    omega
  · exfalso
    rw [hR, hX, hY] at h
    have hexp : (2 * r + 1) ^ 2 + 5 * (2 * s + 1) ^ 2 + 10 * (w + w) ^ 2
        = 4 * (r ^ 2 + r + 5 * s ^ 2 + 5 * s + 10 * w ^ 2 + 1) + 2 := by ring
    omega
  · -- (o,o,o): dies because u would be even
    exfalso
    rw [hR, hX, hY] at h
    obtain ⟨e, he⟩ := Int.even_mul_succ_self r
    obtain ⟨f, hf⟩ := Int.even_mul_succ_self s
    obtain ⟨g, hg⟩ := Int.even_mul_succ_self w
    have hexp : (2 * r + 1) ^ 2 + 5 * (2 * s + 1) ^ 2 + 10 * (2 * w + 1) ^ 2
        = 8 * (e + 5 * f + 10 * g + 2) := by
      linear_combination 4 * he + 20 * hf + 40 * hg
    omega

/-! ### §40c  Cores -/

/-- Machine I core: value `4m`, then `ψ`-value is `x² + 2y²`. -/
theorem core125I {m : ℕ} (hm : 0 < m) (hsf : Squarefree m) (hm5 : ¬ 5 ∣ m)
    {q : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3)
    {c B h' t : ℤ} (hcq : c = (q : ℤ))
    (hch : c * h' = B ^ 2 + 40 * (m : ℤ))
    (hmt : 4 * (m : ℤ) ∣ 5 * c * t ^ 2 + 1)
    (hcm : IsCoprime c (4 * (m : ℤ)))
    (hc5 : ((c * (m : ℤ) : ℤ) : ZMod 5) = 1)
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : 4 * formQ125I (m : ℤ) c B h' t x y z < 15 * (4 * (m : ℤ))) :
    ∃ R X Y : ℤ, 5 * R ^ 2 + X ^ 2 + 2 * Y ^ 2 = 4 * (m : ℤ) := by
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hc : 0 < c := by
    rw [hcq]
    exact_mod_cast hq.pos
  have hμ : (0 : ℤ) < 4 * (m : ℤ) := by linarith
  have hQ4 : formQ125I (m : ℤ) c B h' t x y z = 4 * (m : ℤ) := by
    rcases eq_mu_or_23 hμ (mu_dvd_formQ125I hch hmt hcm x y z)
      (formQ125I_pos hc hmZ hch (t := t) hne) hlt with h | h | h
    · exact h
    · exact absurd (by linarith [h] : formQ125I (m : ℤ) c B h' t x y z = 8 * (m : ℤ))
        (formQ125I_kill hch hc5 x y z).1
    · exact absurd (by linarith [h] : formQ125I (m : ℤ) c B h' t x y z = 12 * (m : ℤ))
        (formQ125I_kill hch hc5 x y z).2
  set v : ℤ := formPsi c B h' x y with hvd
  set R₁ : ℤ := formR125 (m : ℤ) c B t x y z with hRd
  have hv : 5 * R₁ ^ 2 + v = 4 * (m : ℤ) := by rw [hRd, hvd]; exact hQ4
  have hcpsi : c * v = (c * x + B * y) ^ 2 + 40 * (m : ℤ) * y ^ 2 := by
    rw [hvd]; exact c_mul_formPsi hch x y
  have hv0 : 0 ≤ v := by
    rw [hvd]; exact formPsi_nonneg hc (by linarith) hch x y
  have hVv : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg hv0
  by_cases hV0 : v.toNat = 0
  · -- ψ value zero: 4m = 5R² is impossible (5 ∤ m), so this cannot occur
    exfalso
    have hv00 : v = 0 := by omega
    rw [hv00] at hv
    have h5d : (5 : ℤ) ∣ 4 * (m : ℤ) := ⟨R₁ ^ 2, by linarith⟩
    have : (5 : ℤ) ∣ (m : ℤ) := by omega
    exact hm5 (by exact_mod_cast this)
  have h2sq : ∃ X Y : ℤ, X ^ 2 + 2 * Y ^ 2 = ((v.toNat : ℕ) : ℤ) := by
    refine sq_add_two_sq_of_even_valuations v.toNat hV0 ?_
    intro p hpp hp8
    haveI : Fact p.Prime := ⟨hpp⟩
    by_cases hpV : p ∣ v.toNat
    swap
    · rw [padicValNat.eq_zero_of_not_dvd hpV]
      exact Even.zero
    have hp2 : p ≠ 2 := by omega
    have hpq : p ≠ q := by
      intro h
      rw [h] at hp8
      omega
    have hppZ : Prime ((p : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have hpvZ : ((p : ℕ) : ℤ) ∣ v := by
      have h := Int.natCast_dvd_natCast.mpr hpV
      rwa [hVv] at h
    have hpc : ¬ ((p : ℕ) : ℤ) ∣ c := by
      rw [hcq]
      intro hdvd
      have hq' : p ∣ q := by exact_mod_cast hdvd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp hq')
    have hp5 : p ≠ 5 := by
      intro rfl5
      subst rfl5
      have h5v : (5 : ℤ) ∣ v := by exact_mod_cast hpvZ
      have h5m : (5 : ℤ) ∣ 4 * (m : ℤ) := by
        have : (5 : ℤ) ∣ 5 * R₁ ^ 2 + v := dvd_add ⟨R₁ ^ 2, by ring⟩ h5v
        rwa [hv] at this
      have : (5 : ℤ) ∣ (m : ℤ) := by omega
      exact hm5 (by exact_mod_cast this)
    by_cases hpm : p ∣ m
    · -- impossible: cancellation gives IsSquare(10c), against −5c square
      exfalso
      have hpmZ : ((p : ℕ) : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpm
      have hpR : ((p : ℕ) : ℤ) ∣ R₁ := by
        have hp5Z : ¬ ((p : ℕ) : ℤ) ∣ (5 : ℤ) := by
          intro hd
          have h5' : p ∣ 5 := by exact_mod_cast hd
          exact hp5 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h5')
        have hd52 : ((p : ℕ) : ℤ) ∣ 5 * R₁ ^ 2 := by
          have hRe : 5 * R₁ ^ 2 = 4 * (m : ℤ) - v := by rw [← hv]; ring
          rw [hRe]
          exact dvd_sub (Dvd.dvd.mul_left hpmZ 4) hpvZ
        rcases hppZ.dvd_mul.mp hd52 with h5 | hR2
        · exact absurd h5 hp5Z
        · exact hppZ.dvd_of_dvd_pow (n := 2) hR2
      have hpA : ((p : ℕ) : ℤ) ∣ (c * x + B * y) := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hAe : (c * x + B * y) ^ 2 = c * v - 40 * (m : ℤ) * y ^ 2 := by
          rw [hcpsi]; ring
        rw [hAe]
        exact dvd_sub (Dvd.dvd.mul_left hpvZ c)
          ((hpmZ.mul_left 40).mul_right (y ^ 2))
      obtain ⟨m₁, hm₁⟩ := hpm
      have hpm₁ : ¬ p ∣ m₁ := by
        rintro ⟨k, hk⟩
        have hu := Nat.isUnit_iff.mp (hsf p ⟨k, by rw [hm₁, hk]; ring⟩)
        have h2le := hpp.two_le
        omega
      obtain ⟨R', hR'⟩ := hpR
      obtain ⟨A', hA'⟩ := hpA
      have hmZcast : (m : ℤ) = ((p : ℕ) : ℤ) * ((m₁ : ℕ) : ℤ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hm₁
      have hpne : ((p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
      have hcancel : 4 * ((m₁ : ℕ) : ℤ) * (c - 10 * y ^ 2)
          = ((p : ℕ) : ℤ) * (5 * c * R' ^ 2 + A' ^ 2) := by
        refine mul_left_cancel₀ hpne ?_
        linear_combination (-c) * hv + hcpsi
          + (5 * c * (R₁ + ((p : ℕ) : ℤ) * R')) * hR'
          + ((c * x + B * y) + ((p : ℕ) : ℤ) * A') * hA'
          + (-(4 * c - 40 * y ^ 2)) * hmZcast
      have hdvd2 : ((p : ℕ) : ℤ) ∣ (c - 10 * y ^ 2) := by
        rcases hppZ.dvd_mul.mp ⟨5 * c * R' ^ 2 + A' ^ 2, hcancel⟩ with h | h
        · rcases hppZ.dvd_mul.mp h with h4 | hm₁'
          · exfalso
            have h4' : p ∣ 4 := by exact_mod_cast h4
            have h2' : p ∣ 2 := hpp.dvd_of_dvd_pow
              (n := 2) (by rwa [show (2 : ℕ) ^ 2 = 4 by norm_num])
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h2')
          · exact absurd (Int.natCast_dvd_natCast.mp hm₁') hpm₁
        · exact h
      have hsq10c : IsSquare ((10 * c : ℤ) : ZMod p) := by
        have h0 : ((c - 10 * y ^ 2 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd2
        push_cast at h0 ⊢
        exact ⟨10 * ((y : ℤ) : ZMod p), by linear_combination 10 * h0⟩
      have hsqn5c : IsSquare ((-(5 * c) : ℤ) : ZMod p) := by
        have hpd : ((p : ℕ) : ℤ) ∣ 5 * c * t ^ 2 + 1 :=
          dvd_trans (Dvd.dvd.mul_left hpmZ 4) hmt
        have h0 : ((5 * c * t ^ 2 + 1 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
        push_cast at h0 ⊢
        exact ⟨5 * ((c : ℤ) : ZMod p) * ((t : ℤ) : ZMod p),
          by linear_combination (-(5 : ZMod p) * ((c : ℤ) : ZMod p)) * h0⟩
      -- product: −50c² = −2·(5c)², so −2 is a square, contradicting p ≡ 5,7 (mod 8)
      obtain ⟨r₁, hr₁⟩ := hsq10c
      obtain ⟨r₂, hr₂⟩ := hsqn5c
      have hc0p : ((c : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        exact hpc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
      have h5cne : ((5 * c : ℤ) : ZMod p) ≠ 0 := by
        push_cast
        intro h0
        rcases mul_eq_zero.mp h0 with h5' | hc'
        · have : ((5 : ℤ) : ZMod p) = 0 := by push_cast at h5' ⊢; exact h5'
          have hd : ((p : ℕ) : ℤ) ∣ 5 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
          have h5'' : p ∣ 5 := by exact_mod_cast hd
          exact hp5 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h5'')
        · exact hc0p hc'
      have hsqneg2 : IsSquare (-2 : ZMod p) := by
        refine ⟨r₁ * r₂ * (((5 * c : ℤ) : ZMod p))⁻¹, ?_⟩
        have hinv := mul_inv_cancel₀ h5cne
        have hkey : (r₁ * r₂) ^ 2 = -2 * ((5 * c : ℤ) : ZMod p) ^ 2 := by
          have e1 : ((10 * c : ℤ) : ZMod p) * ((-(5 * c) : ℤ) : ZMod p)
              = -2 * ((5 * c : ℤ) : ZMod p) ^ 2 := by
            push_cast
            ring
          calc (r₁ * r₂) ^ 2 = (r₁ * r₁) * (r₂ * r₂) := by ring
            _ = ((10 * c : ℤ) : ZMod p) * ((-(5 * c) : ℤ) : ZMod p) := by
                rw [← hr₁, ← hr₂]
            _ = -2 * ((5 * c : ℤ) : ZMod p) ^ 2 := e1
        calc (-2 : ZMod p)
            = -2 * (((5 * c : ℤ) : ZMod p) * (((5 * c : ℤ) : ZMod p))⁻¹) ^ 2 := by
              rw [hinv]; ring
          _ = (r₁ * r₂) ^ 2 * ((((5 * c : ℤ) : ZMod p))⁻¹) ^ 2 := by
              rw [hkey]; ring
          _ = (r₁ * r₂ * (((5 * c : ℤ) : ZMod p))⁻¹)
              * (r₁ * r₂ * (((5 * c : ℤ) : ZMod p))⁻¹) := by ring
      have h813 := (ZMod.exists_sq_eq_neg_two_iff (p := p) hp2).mp hsqneg2
      omega
    · -- descent branch
      have hns : ¬ IsSquare (-((40 * m : ℕ)) : ZMod p) := by
        intro hsq
        have hveq : ((v : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpvZ
        have hsqm : IsSquare (((20 * m : ℕ)) : ZMod p) := by
          have hcast := congrArg (fun w : ℤ => (w : ZMod p)) hv
          push_cast at hcast
          refine ⟨5 * ((R₁ : ℤ) : ZMod p), ?_⟩
          push_cast
          linear_combination -5 * hcast + 5 * hveq
        obtain ⟨r₁, hr₁⟩ := hsq
        obtain ⟨r₂, hr₂⟩ := hsqm
        have h20ne : (((20 * m : ℕ)) : ZMod p) ≠ 0 := by
          intro h0
          have hd : p ∣ 20 * m := (CharP.cast_eq_zero_iff (ZMod p) p _).mp h0
          rcases (Nat.Prime.dvd_mul hpp).mp hd with h20 | hm'
          · have h45 : p ∣ 4 * 5 := by rwa [show (4 * 5 : ℕ) = 20 by norm_num]
            rcases (Nat.Prime.dvd_mul hpp).mp h45 with h4 | h5
            · have h2' : p ∣ 2 := hpp.dvd_of_dvd_pow
                (n := 2) (by rwa [show (2 : ℕ) ^ 2 = 4 by norm_num])
              exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h2')
            · exact hp5 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h5)
          · exact hpm hm'
        have hsqneg2 : IsSquare (-2 : ZMod p) := by
          refine ⟨r₁ * r₂ * ((((20 * m : ℕ)) : ZMod p))⁻¹, ?_⟩
          have hinv := mul_inv_cancel₀ h20ne
          have hkey : (r₁ * r₂) ^ 2 = -2 * (((20 * m : ℕ)) : ZMod p) ^ 2 := by
            have e1 : (-((40 * m : ℕ)) : ZMod p) * (((20 * m : ℕ)) : ZMod p)
                = -2 * (((20 * m : ℕ)) : ZMod p) ^ 2 := by
              push_cast
              ring
            calc (r₁ * r₂) ^ 2 = (r₁ * r₁) * (r₂ * r₂) := by ring
              _ = (-((40 * m : ℕ)) : ZMod p) * (((20 * m : ℕ)) : ZMod p) := by
                  rw [← hr₁, ← hr₂]
              _ = -2 * (((20 * m : ℕ)) : ZMod p) ^ 2 := e1
          calc (-2 : ZMod p)
              = -2 * ((((20 * m : ℕ)) : ZMod p) * ((((20 * m : ℕ)) : ZMod p))⁻¹) ^ 2 := by
                rw [hinv]; ring
            _ = (r₁ * r₂) ^ 2 * (((((20 * m : ℕ)) : ZMod p))⁻¹) ^ 2 := by
                rw [hkey]; ring
            _ = (r₁ * r₂ * ((((20 * m : ℕ)) : ZMod p))⁻¹)
                * (r₁ * r₂ * ((((20 * m : ℕ)) : ZMod p))⁻¹) := by ring
        have h813 := (ZMod.exists_sq_eq_neg_two_iff (p := p) hp2).mp hsqneg2
        omega
      have hcN : ((c.natAbs : ℕ) : ℤ) = c := Int.natAbs_of_nonneg hc.le
      have hEqN : c.natAbs * v.toNat
          = (c * x + B * y).natAbs ^ 2 + (40 * m) * y.natAbs ^ 2 := by
        have hcast : ((c.natAbs * v.toNat : ℕ) : ℤ)
            = (((c * x + B * y).natAbs ^ 2 + (40 * m) * y.natAbs ^ 2 : ℕ) : ℤ) := by
          push_cast
          rw [abs_of_nonneg hc.le, sq_abs, sq_abs, hVv]
          linarith [hcpsi]
        exact_mod_cast hcast
      have hcabs0 : c.natAbs ≠ 0 := by
        intro h0
        rw [Int.natAbs_eq_zero] at h0
        exact hc.ne' h0
      have hprod0 : c.natAbs * v.toNat ≠ 0 := Nat.mul_ne_zero hcabs0 hV0
      have heven := even_padicValNat_of_not_isSquare hns
        (c.natAbs * v.toNat) (c * x + B * y).natAbs y.natAbs hEqN hprod0
      have hpcabs : ¬ p ∣ c.natAbs := by
        intro hdvd
        exact hpc (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd))
      rw [padicValNat.mul hcabs0 hV0,
        padicValNat.eq_zero_of_not_dvd hpcabs, zero_add] at heven
      exact heven
  obtain ⟨X, Y, hXY⟩ := h2sq
  refine ⟨R₁, X, Y, ?_⟩
  rw [hVv] at hXY
  linarith [hv, hXY]

private lemma zmod5_no_neg8u : ∀ v5 : ZMod 5, (v5 = 1 ∨ v5 = 4) →
    ¬ IsSquare (-(8 * v5)) := by decide

/-- Machine II core: value `4u`, then `ψ`-value is `x² + 2y²`;
`p = 5` flows through the descent branch, where `u ≡ ±1 (mod 5)` makes
`−8u` a nonsquare mod 5. -/
theorem core125II {u : ℕ} (hu : 0 < u) (hsf : Squarefree u)
    (hu5 : u % 5 = 1 ∨ u % 5 = 4)
    {q : ℕ} (hq : q.Prime) (hq8 : q % 8 = 3)
    {c b h' t : ℤ} (hcq : c = (q : ℤ))
    (hch : c * h' = b ^ 2 + 8 * (u : ℤ))
    (hut : 4 * (u : ℤ) ∣ c * t ^ 2 + 5)
    (hcu : IsCoprime c (4 * (u : ℤ)))
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : 4 * formQ125II (u : ℤ) c b h' t x y z < 15 * (4 * (u : ℤ))) :
    ∃ R X Y : ℤ, R ^ 2 + 5 * X ^ 2 + 10 * Y ^ 2 = 4 * (u : ℤ) := by
  have huZ : (0 : ℤ) < (u : ℤ) := by exact_mod_cast hu
  have hc : 0 < c := by
    rw [hcq]
    exact_mod_cast hq.pos
  have hμ : (0 : ℤ) < 4 * (u : ℤ) := by linarith
  have hq5 : ¬ (5 : ℕ) ∣ q := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp hd
    omega
  have hc50 : ((c : ℤ) : ZMod 5) ≠ 0 := by
    rw [hcq]
    intro h0
    have hd : ((5 : ℕ) : ℤ) ∣ (q : ℤ) := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (q : ℤ) 5).mp (by push_cast at h0 ⊢; exact h0)
      exact_mod_cast this
    exact hq5 (by exact_mod_cast hd)
  have hu5Z : ((u : ℤ) : ZMod 5) = 1 ∨ ((u : ℤ) : ZMod 5) = 4 := by
    rcases hu5 with h | h
    · left
      have h1 : ((u : ℕ) : ZMod 5) = ((u % 5 : ℕ) : ZMod 5) := (ZMod.natCast_mod u 5).symm
      rw [h] at h1
      push_cast at h1 ⊢
      rw [h1]
    · right
      have h1 : ((u : ℕ) : ZMod 5) = ((u % 5 : ℕ) : ZMod 5) := (ZMod.natCast_mod u 5).symm
      rw [h] at h1
      push_cast at h1 ⊢
      rw [h1]
  have hQ4 : formQ125II (u : ℤ) c b h' t x y z = 4 * (u : ℤ) := by
    rcases eq_mu_or_23 hμ (mu_dvd_formQ125II hch hut hcu x y z)
      (formQ125II_pos hc huZ hch (t := t) hne) hlt with h | h | h
    · exact h
    · exact absurd (by linarith [h] : formQ125II (u : ℤ) c b h' t x y z = 8 * (u : ℤ))
        (formQ125II_kill hch hc50 hu5Z x y z).1
    · exact absurd (by linarith [h] : formQ125II (u : ℤ) c b h' t x y z = 12 * (u : ℤ))
        (formQ125II_kill hch hc50 hu5Z x y z).2
  set v : ℤ := formPsi c b h' x y with hvd
  set R₁ : ℤ := formR125 (u : ℤ) c b t x y z with hRd
  have hv : R₁ ^ 2 + 5 * v = 4 * (u : ℤ) := by rw [hRd, hvd]; exact hQ4
  have hcpsi : c * v = (c * x + b * y) ^ 2 + 8 * (u : ℤ) * y ^ 2 := by
    rw [hvd]; exact c_mul_formPsi hch x y
  have hv0 : 0 ≤ v := by
    rw [hvd]; exact formPsi_nonneg hc (by linarith) hch x y
  have hVv : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg hv0
  by_cases hV0 : v.toNat = 0
  · -- ψ = 0: then 4u = R², forcing u even (u odd will contradict)…
    -- actually 4u = R² gives u = (R/2)², contradicting squarefreeness unless u = 1;
    -- for u = 1: 4 = R², ψ = 0 gives the representation 4·1 = R², u = 1 = 1²+0+0.
    have hv00 : v = 0 := by omega
    rw [hv00] at hv
    refine ⟨R₁, 0, 0, ?_⟩
    linarith [hv]
  have h2sq : ∃ X Y : ℤ, X ^ 2 + 2 * Y ^ 2 = ((v.toNat : ℕ) : ℤ) := by
    refine sq_add_two_sq_of_even_valuations v.toNat hV0 ?_
    intro p hpp hp8
    haveI : Fact p.Prime := ⟨hpp⟩
    by_cases hpV : p ∣ v.toNat
    swap
    · rw [padicValNat.eq_zero_of_not_dvd hpV]
      exact Even.zero
    have hp2 : p ≠ 2 := by omega
    have hpq : p ≠ q := by
      intro h
      rw [h] at hp8
      omega
    have hppZ : Prime ((p : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have hpvZ : ((p : ℕ) : ℤ) ∣ v := by
      have h := Int.natCast_dvd_natCast.mpr hpV
      rwa [hVv] at h
    have hpc : ¬ ((p : ℕ) : ℤ) ∣ c := by
      rw [hcq]
      intro hdvd
      have hq' : p ∣ q := by exact_mod_cast hdvd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp hq')
    by_cases hpu : p ∣ u
    · -- impossible: cancellation, IsSquare(10c) against −5c square
      exfalso
      have hp5 : p ≠ 5 := by
        intro rfl5
        subst rfl5
        obtain ⟨w, hw⟩ := hpu
        omega
      have hpuZ : ((p : ℕ) : ℤ) ∣ (u : ℤ) := Int.natCast_dvd_natCast.mpr hpu
      have hpR : ((p : ℕ) : ℤ) ∣ R₁ := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hRe : R₁ ^ 2 = 4 * (u : ℤ) - 5 * v := by rw [← hv]; ring
        rw [hRe]
        exact dvd_sub (Dvd.dvd.mul_left hpuZ 4) (Dvd.dvd.mul_left hpvZ 5)
      have hpA : ((p : ℕ) : ℤ) ∣ (c * x + b * y) := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hAe : (c * x + b * y) ^ 2 = c * v - 8 * (u : ℤ) * y ^ 2 := by
          rw [hcpsi]; ring
        rw [hAe]
        exact dvd_sub (Dvd.dvd.mul_left hpvZ c)
          ((hpuZ.mul_left 8).mul_right (y ^ 2))
      obtain ⟨u₁, hu₁⟩ := hpu
      have hpu₁ : ¬ p ∣ u₁ := by
        rintro ⟨k, hk⟩
        have hun := Nat.isUnit_iff.mp (hsf p ⟨k, by rw [hu₁, hk]; ring⟩)
        have h2le := hpp.two_le
        omega
      obtain ⟨R', hR'⟩ := hpR
      obtain ⟨A', hA'⟩ := hpA
      have huZcast : (u : ℤ) = ((p : ℕ) : ℤ) * ((u₁ : ℕ) : ℤ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hu₁
      have hpne : ((p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
      have hcancel : 4 * ((u₁ : ℕ) : ℤ) * (c - 10 * y ^ 2)
          = ((p : ℕ) : ℤ) * (c * R' ^ 2 + 5 * A' ^ 2) := by
        refine mul_left_cancel₀ hpne ?_
        linear_combination (-c) * hv + 5 * hcpsi
          + (c * (R₁ + ((p : ℕ) : ℤ) * R')) * hR'
          + (5 * ((c * x + b * y) + ((p : ℕ) : ℤ) * A')) * hA'
          + (-(4 * c - 40 * y ^ 2)) * huZcast
      have hdvd2 : ((p : ℕ) : ℤ) ∣ (c - 10 * y ^ 2) := by
        rcases hppZ.dvd_mul.mp ⟨c * R' ^ 2 + 5 * A' ^ 2, hcancel⟩ with h | h
        · rcases hppZ.dvd_mul.mp h with h4 | hu₁'
          · exfalso
            have h4' : p ∣ 4 := by exact_mod_cast h4
            have h2' : p ∣ 2 := hpp.dvd_of_dvd_pow
              (n := 2) (by rwa [show (2 : ℕ) ^ 2 = 4 by norm_num])
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h2')
          · exact absurd (Int.natCast_dvd_natCast.mp hu₁') hpu₁
        · exact h
      have hsq10c : IsSquare ((10 * c : ℤ) : ZMod p) := by
        have h0 : ((c - 10 * y ^ 2 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd2
        push_cast at h0 ⊢
        exact ⟨10 * ((y : ℤ) : ZMod p), by linear_combination 10 * h0⟩
      have hsqn5c : IsSquare ((-(5 * c) : ℤ) : ZMod p) := by
        have hpd : ((p : ℕ) : ℤ) ∣ c * t ^ 2 + 5 :=
          dvd_trans (Dvd.dvd.mul_left hpuZ 4) hut
        have h0 : ((c * t ^ 2 + 5 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
        push_cast at h0 ⊢
        exact ⟨((c : ℤ) : ZMod p) * ((t : ℤ) : ZMod p),
          by linear_combination (-((c : ℤ) : ZMod p)) * h0⟩
      obtain ⟨r₁, hr₁⟩ := hsq10c
      obtain ⟨r₂, hr₂⟩ := hsqn5c
      have hc0p : ((c : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        exact hpc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
      have h5cne : ((5 * c : ℤ) : ZMod p) ≠ 0 := by
        push_cast
        intro h0
        rcases mul_eq_zero.mp h0 with h5' | hc'
        · have : ((5 : ℤ) : ZMod p) = 0 := by push_cast at h5' ⊢; exact h5'
          have hd : ((p : ℕ) : ℤ) ∣ 5 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
          have h5'' : p ∣ 5 := by exact_mod_cast hd
          exact hp5 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h5'')
        · exact hc0p hc'
      have hsqneg2 : IsSquare (-2 : ZMod p) := by
        refine ⟨r₁ * r₂ * (((5 * c : ℤ) : ZMod p))⁻¹, ?_⟩
        have hinv := mul_inv_cancel₀ h5cne
        have hkey : (r₁ * r₂) ^ 2 = -2 * ((5 * c : ℤ) : ZMod p) ^ 2 := by
          have e1 : ((10 * c : ℤ) : ZMod p) * ((-(5 * c) : ℤ) : ZMod p)
              = -2 * ((5 * c : ℤ) : ZMod p) ^ 2 := by
            push_cast
            ring
          calc (r₁ * r₂) ^ 2 = (r₁ * r₁) * (r₂ * r₂) := by ring
            _ = ((10 * c : ℤ) : ZMod p) * ((-(5 * c) : ℤ) : ZMod p) := by
                rw [← hr₁, ← hr₂]
            _ = -2 * ((5 * c : ℤ) : ZMod p) ^ 2 := e1
        calc (-2 : ZMod p)
            = -2 * (((5 * c : ℤ) : ZMod p) * (((5 * c : ℤ) : ZMod p))⁻¹) ^ 2 := by
              rw [hinv]; ring
          _ = (r₁ * r₂) ^ 2 * ((((5 * c : ℤ) : ZMod p))⁻¹) ^ 2 := by
              rw [hkey]; ring
          _ = (r₁ * r₂ * (((5 * c : ℤ) : ZMod p))⁻¹)
              * (r₁ * r₂ * (((5 * c : ℤ) : ZMod p))⁻¹) := by ring
      have h813 := (ZMod.exists_sq_eq_neg_two_iff (p := p) hp2).mp hsqneg2
      omega
    · -- descent branch (includes p = 5: u ≡ ±1 (mod 5) kills −8u there)
      have hns : ¬ IsSquare (-((8 * u : ℕ)) : ZMod p) := by
        by_cases hp5 : p = 5
        · subst hp5
          intro hsq
          refine zmod5_no_neg8u ((u : ℤ) : ZMod 5) hu5Z ?_
          have hrw : (-((8 * u : ℕ)) : ZMod 5) = -(8 * ((u : ℤ) : ZMod 5)) := by
            push_cast
            ring
          rwa [hrw] at hsq
        · intro hsq
          have hveq : ((v : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpvZ
          have hsqm : IsSquare (((4 * u : ℕ)) : ZMod p) := by
            have hcast := congrArg (fun w : ℤ => (w : ZMod p)) hv
            push_cast at hcast
            refine ⟨((R₁ : ℤ) : ZMod p), ?_⟩
            push_cast
            linear_combination -hcast + 5 * hveq
          obtain ⟨r₁, hr₁⟩ := hsq
          obtain ⟨r₂, hr₂⟩ := hsqm
          have h4une : (((4 * u : ℕ)) : ZMod p) ≠ 0 := by
            intro h0
            have hd : p ∣ 4 * u := (CharP.cast_eq_zero_iff (ZMod p) p _).mp h0
            rcases (Nat.Prime.dvd_mul hpp).mp hd with h4 | hu'
            · have h2' : p ∣ 2 := hpp.dvd_of_dvd_pow
                (n := 2) (by rwa [show (2 : ℕ) ^ 2 = 4 by norm_num])
              exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h2')
            · exact hpu hu'
          have hsqneg2 : IsSquare (-2 : ZMod p) := by
            refine ⟨r₁ * r₂ * ((((4 * u : ℕ)) : ZMod p))⁻¹, ?_⟩
            have hinv := mul_inv_cancel₀ h4une
            have hkey : (r₁ * r₂) ^ 2 = -2 * (((4 * u : ℕ)) : ZMod p) ^ 2 := by
              have e1 : (-((8 * u : ℕ)) : ZMod p) * (((4 * u : ℕ)) : ZMod p)
                  = -2 * (((4 * u : ℕ)) : ZMod p) ^ 2 := by
                push_cast
                ring
              calc (r₁ * r₂) ^ 2 = (r₁ * r₁) * (r₂ * r₂) := by ring
                _ = (-((8 * u : ℕ)) : ZMod p) * (((4 * u : ℕ)) : ZMod p) := by
                    rw [← hr₁, ← hr₂]
                _ = -2 * (((4 * u : ℕ)) : ZMod p) ^ 2 := e1
            calc (-2 : ZMod p)
                = -2 * ((((4 * u : ℕ)) : ZMod p) * ((((4 * u : ℕ)) : ZMod p))⁻¹) ^ 2 := by
                  rw [hinv]; ring
              _ = (r₁ * r₂) ^ 2 * (((((4 * u : ℕ)) : ZMod p))⁻¹) ^ 2 := by
                  rw [hkey]; ring
              _ = (r₁ * r₂ * ((((4 * u : ℕ)) : ZMod p))⁻¹)
                  * (r₁ * r₂ * ((((4 * u : ℕ)) : ZMod p))⁻¹) := by ring
          have h813 := (ZMod.exists_sq_eq_neg_two_iff (p := p) hp2).mp hsqneg2
          omega
      have hcN : ((c.natAbs : ℕ) : ℤ) = c := Int.natAbs_of_nonneg hc.le
      have hEqN : c.natAbs * v.toNat
          = (c * x + b * y).natAbs ^ 2 + (8 * u) * y.natAbs ^ 2 := by
        have hcast : ((c.natAbs * v.toNat : ℕ) : ℤ)
            = (((c * x + b * y).natAbs ^ 2 + (8 * u) * y.natAbs ^ 2 : ℕ) : ℤ) := by
          push_cast
          rw [abs_of_nonneg hc.le, sq_abs, sq_abs, hVv]
          linarith [hcpsi]
        exact_mod_cast hcast
      have hcabs0 : c.natAbs ≠ 0 := by
        intro h0
        rw [Int.natAbs_eq_zero] at h0
        exact hc.ne' h0
      have hprod0 : c.natAbs * v.toNat ≠ 0 := Nat.mul_ne_zero hcabs0 hV0
      have heven := even_padicValNat_of_not_isSquare hns
        (c.natAbs * v.toNat) (c * x + b * y).natAbs y.natAbs hEqN hprod0
      have hpcabs : ¬ p ∣ c.natAbs := by
        intro hdvd
        exact hpc (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd))
      rw [padicValNat.mul hcabs0 hV0,
        padicValNat.eq_zero_of_not_dvd hpcabs, zero_add] at heven
      exact heven
  obtain ⟨X, Y, hXY⟩ := h2sq
  refine ⟨R₁, X, Y, ?_⟩
  rw [hVv] at hXY
  linarith [hv, hXY]


/-! ### §40d  Prime selection and Jacobi chains -/

open scoped NumberTheorySymbols

/-- Machine I selection: `q ≡ 3 (mod 8)`, `5q ≡ −1 (mod m)`, `qm ≡ 1 (mod 5)`. -/
theorem exists_prime_125I (m : ℕ) (hm : 0 < m) (hmodd : m % 2 = 1) (hm5 : ¬ 5 ∣ m) :
    ∃ q : ℕ, q.Prime ∧ 4 * m < q ∧ q % 8 = 3 ∧
      ((m : ℕ) : ℤ) ∣ 5 * (q : ℤ) + 1 ∧ ((q * m : ℕ) : ZMod 5) = 1 := by
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero (m * 5) := ⟨by positivity⟩
  haveI : NeZero (8 * (m * 5)) := ⟨by positivity⟩
  have hcopm5 : Nat.Coprime m 5 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hm5).symm
  have hcop8 : Nat.Coprime 8 (m * 5) := by
    have h2 : Nat.Coprime 2 (m * 5) := by
      refine (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr ?_
      intro hd
      rcases (Nat.Prime.dvd_mul (by decide)).mp hd with h | h
      · omega
      · revert h; decide
    have h8 := h2.pow_left 3
    norm_num at h8
    exact h8
  have h5u : IsUnit ((5 : ℕ) : ZMod m) := by
    rw [ZMod.isUnit_iff_coprime]
    exact hcopm5.symm
  have hmu : IsUnit ((m : ℕ) : ZMod 5) := by
    rw [ZMod.isUnit_iff_coprime]
    exact hcopm5
  set wm : ZMod m := -(((5 : ℕ) : ZMod m))⁻¹ with hwm
  have hwmu : IsUnit wm := by
    rw [hwm]
    exact (IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ h5u)).neg
  set w5 : ZMod 5 := (((m : ℕ) : ZMod 5))⁻¹ with hw5
  have hw5u : IsUnit w5 := by
    rw [hw5]
    exact IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ hmu)
  have h8u3 : IsUnit ((3 : ℕ) : ZMod 8) := by
    refine ⟨⟨3, 3, by decide, by decide⟩, ?_⟩
    decide
  set e2 := ZMod.chineseRemainder hcopm5 with he2
  set e1 := ZMod.chineseRemainder hcop8 with he1
  set α : ZMod (8 * (m * 5)) := e1.symm (((3 : ℕ) : ZMod 8), e2.symm (wm, w5)) with hα
  have hunitα : IsUnit α := by
    refine IsUnit.map e1.symm ?_
    rw [Prod.isUnit_iff]
    refine ⟨h8u3, ?_⟩
    refine IsUnit.map e2.symm ?_
    rw [Prod.isUnit_iff]
    exact ⟨hwmu, hw5u⟩
  obtain ⟨q, hqgt, hqp, hqeq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunitα (4 * m)
  have hsplit1 : ((q : ZMod 8), (q : ZMod (m * 5)))
      = (((3 : ℕ) : ZMod 8), e2.symm (wm, w5)) := by
    have h1 : e1 ((q : ℕ) : ZMod (8 * (m * 5)))
        = (((3 : ℕ) : ZMod 8), e2.symm (wm, w5)) := by
      rw [hqeq, hα, RingEquiv.apply_symm_apply]
    rw [map_natCast] at h1
    rw [← h1, Prod.ext_iff]
    exact ⟨(Prod.fst_natCast q).symm, (Prod.snd_natCast q).symm⟩
  have hsplit2 : ((q : ZMod m), (q : ZMod 5)) = (wm, w5) := by
    have h2 : (q : ZMod (m * 5)) = e2.symm (wm, w5) :=
      (Prod.mk.injEq _ _ _ _).mp hsplit1 |>.2
    have h3 : e2 ((q : ℕ) : ZMod (m * 5)) = (wm, w5) := by
      rw [h2, RingEquiv.apply_symm_apply]
    rw [map_natCast] at h3
    rw [← h3, Prod.ext_iff]
    exact ⟨(Prod.fst_natCast q).symm, (Prod.snd_natCast q).symm⟩
  have hq8 : q % 8 = 3 := by
    have h1 : (q : ZMod 8) = ((3 : ℕ) : ZMod 8) := (Prod.mk.injEq _ _ _ _).mp hsplit1 |>.1
    have h2 : q % 8 = 3 % 8 := (ZMod.natCast_eq_natCast_iff' q 3 8).mp h1
    omega
  have hqm : ((m : ℕ) : ℤ) ∣ 5 * (q : ℤ) + 1 := by
    have h1 : (q : ZMod m) = wm := (Prod.mk.injEq _ _ _ _).mp hsplit2 |>.1
    have h2 : ((5 * (q : ℤ) + 1 : ℤ) : ZMod m) = 0 := by
      push_cast
      rw [h1, hwm]
      have hmul := ZMod.mul_inv_of_unit _ h5u
      push_cast at hmul
      ring_nf
      ring_nf at hmul
      linear_combination -hmul
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp h2
  have hq5 : ((q * m : ℕ) : ZMod 5) = 1 := by
    have h1 : (q : ZMod 5) = w5 := (Prod.mk.injEq _ _ _ _).mp hsplit2 |>.2
    push_cast
    rw [h1, hw5]
    exact ZMod.inv_mul_of_unit _ hmu
  exact ⟨q, hqp, hqgt, hq8, hqm, hq5⟩


/-- Machine II selection: `q ≡ 3 (mod 8)`, `q ≡ −5 (mod u)` (needs `5 ∤ u`). -/
theorem exists_prime_125II (u : ℕ) (hu : 0 < u) (huodd : u % 2 = 1) (hu5 : ¬ 5 ∣ u) :
    ∃ q : ℕ, q.Prime ∧ 4 * u < q ∧ q % 8 = 3 ∧
      ((u : ℕ) : ℤ) ∣ (q : ℤ) + 5 := by
  haveI : NeZero u := ⟨by omega⟩
  haveI : NeZero (8 * u) := ⟨by positivity⟩
  have hcop8 : Nat.Coprime 8 u := by
    have h2 : Nat.Coprime 2 u :=
      (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by omega)
    have h8 := h2.pow_left 3
    norm_num at h8
    exact h8
  have h5unit : IsUnit ((5 : ℕ) : ZMod u) := by
    rw [ZMod.isUnit_iff_coprime]
    exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hu5
  set wu : ZMod u := -(((5 : ℕ) : ZMod u)) with hwu
  have hwuu : IsUnit wu := by
    rw [hwu]
    exact h5unit.neg
  have h8u3 : IsUnit ((3 : ℕ) : ZMod 8) := by
    refine ⟨⟨3, 3, by decide, by decide⟩, ?_⟩
    decide
  set e1 := ZMod.chineseRemainder hcop8 with he1
  set α : ZMod (8 * u) := e1.symm (((3 : ℕ) : ZMod 8), wu) with hα
  have hunitα : IsUnit α := by
    refine IsUnit.map e1.symm ?_
    rw [Prod.isUnit_iff]
    exact ⟨h8u3, hwuu⟩
  obtain ⟨q, hqgt, hqp, hqeq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunitα (4 * u)
  have hsplit : ((q : ZMod 8), (q : ZMod u)) = (((3 : ℕ) : ZMod 8), wu) := by
    have h1 : e1 ((q : ℕ) : ZMod (8 * u)) = (((3 : ℕ) : ZMod 8), wu) := by
      rw [hqeq, hα, RingEquiv.apply_symm_apply]
    rw [map_natCast] at h1
    rw [← h1, Prod.ext_iff]
    exact ⟨(Prod.fst_natCast q).symm, (Prod.snd_natCast q).symm⟩
  have hq8 : q % 8 = 3 := by
    have h1 : (q : ZMod 8) = ((3 : ℕ) : ZMod 8) := (Prod.mk.injEq _ _ _ _).mp hsplit |>.1
    have h2 : q % 8 = 3 % 8 := (ZMod.natCast_eq_natCast_iff' q 3 8).mp h1
    omega
  have hqu : ((u : ℕ) : ℤ) ∣ (q : ℤ) + 5 := by
    have h1 : (q : ZMod u) = wu := (Prod.mk.injEq _ _ _ _).mp hsplit |>.2
    have h2 : (((q : ℤ) + 5 : ℤ) : ZMod u) = 0 := by
      push_cast
      rw [h1, hwu]
      push_cast
      ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ u).mp h2
  exact ⟨q, hqp, hqgt, hq8, hqu⟩


/-- Jacobi chain I: `J(−40m | q) = 1`. -/
theorem jacobi_chain_125I {m q : ℕ} (hm : 0 < m) (hmodd : m % 2 = 1) (hm5 : ¬ 5 ∣ m)
    (hq2 : q % 2 = 1) (hq8 : q % 8 = 3)
    (hdvdm : ((m : ℕ) : ℤ) ∣ 5 * (q : ℤ) + 1)
    (hq5 : ((q * m : ℕ) : ZMod 5) = 1) :
    J((-(40 * ((m : ℕ) : ℤ))) | q) = 1 := by
  have hoddq : Odd q := Nat.odd_iff.mpr hq2
  have hoddm : Odd m := Nat.odd_iff.mpr hmodd
  have hq4 : q % 4 = 3 := by omega
  have hg2q : Int.gcd (2 : ℤ) q = 1 := by
    have hc : Nat.Coprime 2 q := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by omega)
    simpa [Int.gcd] using hc
  have hg5m : Int.gcd (5 : ℤ) m = 1 := by
    have hc : Nat.Coprime 5 m := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hm5
    simpa [Int.gcd] using hc
  have hgm5 : Int.gcd ((m : ℕ) : ℤ) 5 = 1 := by
    have hc : Nat.Coprime m 5 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hm5).symm
    simpa [Int.gcd] using hc
  have hsplit : J((-(40 * ((m : ℕ) : ℤ))) | q)
      = J((-1 : ℤ) | q) * (J((4 : ℤ) | q) * (J((2 : ℤ) | q)
          * (J((5 : ℤ) | q) * J(((m : ℕ) : ℤ) | q)))) := by
    rw [show (-(40 * ((m : ℕ) : ℤ))) = (-1) * (4 * (2 * (5 * ((m : ℕ) : ℤ)))) by ring,
      jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left]
  have e1 : J((-1 : ℤ) | q) = -1 := by
    rw [jacobiSym.at_neg_one hoddq, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hq2, hq4]
  have e4 : J((4 : ℤ) | q) = 1 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    exact jacobiSym.sq_one' hg2q
  have e2 : J((2 : ℤ) | q) = -1 := by
    rw [jacobiSym.at_two hoddq, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hq2, hq8]
  -- J(5|q) = J(q|5) = J(m|5)
  have e5 : J((5 : ℤ) | q) = J(((m : ℕ) : ℤ) | 5) := by
    have h5q : J(((5 : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | 5) :=
      jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num) hoddq
    have hqm5 : ((q : ℤ) * (m : ℤ)) % 5 = (1 : ℤ) % 5 := by
      have h0 : (((q : ℤ) * (m : ℤ) - 1 : ℤ) : ZMod 5) = 0 := by
        push_cast
        push_cast at hq5
        linear_combination hq5
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h0
      omega
    have hmul : J((((q : ℕ) : ℤ) * ((m : ℕ) : ℤ)) | 5) = 1 := by
      have := jacobiSym.mod_left' (b := 5) (a₁ := ((q : ℕ) : ℤ) * ((m : ℕ) : ℤ))
        (a₂ := 1) (by push_cast; omega)
      rw [this]
      exact jacobiSym.one_left 5
    have hprod : J(((q : ℕ) : ℤ) | 5) * J(((m : ℕ) : ℤ) | 5) = 1 := by
      rw [← jacobiSym.mul_left]
      exact hmul
    have hsq := jacobiSym.sq_one hgm5
    have : J(((q : ℕ) : ℤ) | 5) = J(((m : ℕ) : ℤ) | 5) := by
      calc J(((q : ℕ) : ℤ) | 5)
          = J(((q : ℕ) : ℤ) | 5) * (J(((m : ℕ) : ℤ) | 5) ^ 2) := by rw [hsq, mul_one]
        _ = (J(((q : ℕ) : ℤ) | 5) * J(((m : ℕ) : ℤ) | 5)) * J(((m : ℕ) : ℤ) | 5) := by
            ring
        _ = J(((m : ℕ) : ℤ) | 5) := by rw [hprod, one_mul]
    calc J((5 : ℤ) | q) = J(((5 : ℕ) : ℤ) | q) := by norm_num
      _ = J(((q : ℕ) : ℤ) | 5) := h5q
      _ = J(((m : ℕ) : ℤ) | 5) := this
  -- J(q|m) = J(5|m) · J(−1|m)  via 5q ≡ −1 (mod m)
  have hqm : J(((q : ℕ) : ℤ) | m) = J((5 : ℤ) | m) * J((-1 : ℤ) | m) := by
    have hmodeq : (5 * (q : ℤ)) ≡ (-1 : ℤ) [ZMOD (m : ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (5 * (q : ℤ)) - (-1) = 5 * (q : ℤ) + 1 by ring]
        exact hdvdm))
    have h1 : J((5 * (q : ℤ)) | m) = J((-1 : ℤ) | m) := jacobiSym.mod_left' hmodeq
    have h2 : J((5 : ℤ) | m) * J(((q : ℕ) : ℤ) | m) = J((-1 : ℤ) | m) := by
      rw [← jacobiSym.mul_left]
      exact h1
    have hsq := jacobiSym.sq_one hg5m
    calc J(((q : ℕ) : ℤ) | m)
        = J((5 : ℤ) | m) ^ 2 * J(((q : ℕ) : ℤ) | m) := by rw [hsq, one_mul]
      _ = J((5 : ℤ) | m) * (J((5 : ℤ) | m) * J(((q : ℕ) : ℤ) | m)) := by ring
      _ = J((5 : ℤ) | m) * J((-1 : ℤ) | m) := by rw [h2]
  have e5m : J((5 : ℤ) | m) = J(((m : ℕ) : ℤ) | 5) := by
    have h5m : J(((5 : ℕ) : ℤ) | m) = J(((m : ℕ) : ℤ) | 5) :=
      jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num) hoddm
    calc J((5 : ℤ) | m) = J(((5 : ℕ) : ℤ) | m) := by norm_num
      _ = J(((m : ℕ) : ℤ) | 5) := h5m
  have hsqm5 := jacobiSym.sq_one hgm5
  rcases Nat.even_or_odd (m / 2) with h4 | h4
  · -- m ≡ 1 (mod 4)
    have hm4 : m % 4 = 1 := by
      rcases h4 with ⟨j, hj⟩
      omega
    have em : J(((m : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | m) :=
      jacobiSym.quadratic_reciprocity_one_mod_four hm4 hoddq
    have em1 : J((-1 : ℤ) | m) = 1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hmodd, hm4]
    rw [hsplit, e1, e4, e2, e5, em, hqm, e5m, em1]
    first
      | linear_combination hsqm5
      | linear_combination -hsqm5
  · -- m ≡ 3 (mod 4)
    have hm4 : m % 4 = 3 := by
      rcases h4 with ⟨j, hj⟩
      omega
    have em : J(((m : ℕ) : ℤ) | q) = -J(((q : ℕ) : ℤ) | m) :=
      jacobiSym.quadratic_reciprocity_three_mod_four hm4 hq4
    have em1 : J((-1 : ℤ) | m) = -1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hmodd, hm4]
    rw [hsplit, e1, e4, e2, e5, em, hqm, e5m, em1]
    first
      | linear_combination hsqm5
      | linear_combination -hsqm5

/-- Jacobi chain II: `J(−8u | q) = 1`. -/
theorem jacobi_chain_125II {u q : ℕ} (hu : 0 < u) (huodd : u % 2 = 1)
    (hu5 : u % 5 = 1 ∨ u % 5 = 4)
    (hq2 : q % 2 = 1) (hq8 : q % 8 = 3)
    (hdvdu : ((u : ℕ) : ℤ) ∣ (q : ℤ) + 5) :
    J((-(8 * ((u : ℕ) : ℤ))) | q) = 1 := by
  have hoddq : Odd q := Nat.odd_iff.mpr hq2
  have hoddu : Odd u := Nat.odd_iff.mpr huodd
  have hq4 : q % 4 = 3 := by omega
  have hg2q : Int.gcd (2 : ℤ) q = 1 := by
    have hc : Nat.Coprime 2 q := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by omega)
    simpa [Int.gcd] using hc
  have hsplit : J((-(8 * ((u : ℕ) : ℤ))) | q)
      = J((-1 : ℤ) | q) * (J((4 : ℤ) | q) * (J((2 : ℤ) | q) * J(((u : ℕ) : ℤ) | q))) := by
    rw [show (-(8 * ((u : ℕ) : ℤ))) = (-1) * (4 * (2 * ((u : ℕ) : ℤ))) by ring,
      jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left]
  have e1 : J((-1 : ℤ) | q) = -1 := by
    rw [jacobiSym.at_neg_one hoddq, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hq2, hq4]
  have e4 : J((4 : ℤ) | q) = 1 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    exact jacobiSym.sq_one' hg2q
  have e2 : J((2 : ℤ) | q) = -1 := by
    rw [jacobiSym.at_two hoddq, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hq2, hq8]
  -- J(q|u) = J(−5|u) = J(−1|u)·J(5|u), and J(5|u) = J(u|5) = 1
  have hqu : J(((q : ℕ) : ℤ) | u) = J((-1 : ℤ) | u) * J((5 : ℤ) | u) := by
    have hmodeq : (((q : ℕ) : ℤ)) ≡ (-5 : ℤ) [ZMOD (u : ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show ((q : ℕ) : ℤ) - (-5) = (q : ℤ) + 5 by ring]
        exact hdvdu))
    have h1 : J(((q : ℕ) : ℤ) | u) = J((-5 : ℤ) | u) := jacobiSym.mod_left' hmodeq
    rw [h1, show (-5 : ℤ) = (-1) * 5 by ring, jacobiSym.mul_left]
  have e5u : J((5 : ℤ) | u) = J(((u : ℕ) : ℤ) | 5) := by
    have h5u' : J(((5 : ℕ) : ℤ) | u) = J(((u : ℕ) : ℤ) | 5) :=
      jacobiSym.quadratic_reciprocity_one_mod_four (by norm_num) hoddu
    calc J((5 : ℤ) | u) = J(((5 : ℕ) : ℤ) | u) := by norm_num
      _ = J(((u : ℕ) : ℤ) | 5) := h5u'
  have eu5 : J(((u : ℕ) : ℤ) | 5) = 1 := by
    rcases hu5 with h | h
    · have hmod : ((u : ℕ) : ℤ) % 5 = (1 : ℤ) % 5 := by omega
      rw [jacobiSym.mod_left' hmod]
      exact jacobiSym.one_left 5
    · have hmod : ((u : ℕ) : ℤ) % 5 = (4 : ℤ) % 5 := by omega
      rw [jacobiSym.mod_left' hmod, show (4 : ℤ) = 2 ^ 2 by norm_num]
      exact jacobiSym.sq_one' (by simpa [Int.gcd] using
        (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by decide : ¬ (5:ℕ) ∣ 2)|>.symm)
  rcases Nat.even_or_odd (u / 2) with h4 | h4
  · have hu4 : u % 4 = 1 := by
      rcases h4 with ⟨j, hj⟩
      omega
    have eu : J(((u : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | u) :=
      jacobiSym.quadratic_reciprocity_one_mod_four hu4 hoddq
    have eu1 : J((-1 : ℤ) | u) = 1 := by
      rw [jacobiSym.at_neg_one hoddu, ZMod.χ₄_nat_eq_if_mod_four]
      simp [huodd, hu4]
    rw [hsplit, e1, e4, e2, eu, hqu, eu1, e5u, eu5]
    ring
  · have hu4 : u % 4 = 3 := by
      rcases h4 with ⟨j, hj⟩
      omega
    have eu : J(((u : ℕ) : ℤ) | q) = -J(((q : ℕ) : ℤ) | u) :=
      jacobiSym.quadratic_reciprocity_three_mod_four hu4 hq4
    have eu1 : J((-1 : ℤ) | u) = -1 := by
      rw [jacobiSym.at_neg_one hoddu, ZMod.χ₄_nat_eq_if_mod_four]
      simp [huodd, hu4]
    rw [hsplit, e1, e4, e2, eu, hqu, eu1, e5u, eu5]
    ring

/-! ### §40e  Minkowski points -/

private lemma sqrt_two_lt : Real.sqrt 2 < 1.41422 := by
  rw [show (1.41422 : ℝ) = Real.sqrt (1.41422 ^ 2) from
    (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_fifteen_gt : (3.8729 : ℝ) < Real.sqrt 15 := by
  rw [show (3.8729 : ℝ) = Real.sqrt (3.8729 ^ 2) from
    (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma volume_const_125 {x : ℝ} (hx : 0 < x) :
    8 * (20 * Real.sqrt 2 * (x * Real.sqrt x))
      < Real.sqrt (15 * x) ^ 3
        * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1)) := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hs15 : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  have hsπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h15x : Real.sqrt (15 * x) = Real.sqrt 15 * Real.sqrt x :=
    Real.sqrt_mul (by norm_num) x
  have hxx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have h1515 : Real.sqrt 15 * Real.sqrt 15 = 15 := Real.mul_self_sqrt (by norm_num)
  have hππ : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hπ3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h2lt := sqrt_two_lt
  have h15gt := sqrt_fifteen_gt
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hgam : Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi)
      = 4 / 3 * Real.pi := by
    rw [div_eq_iff (by positivity)]
    linear_combination Real.sqrt Real.pi * hππ
  have hcube : (Real.sqrt 15 * Real.sqrt x) ^ 3
      = 15 * Real.sqrt 15 * (x * Real.sqrt x) := by
    linear_combination (Real.sqrt 15 * Real.sqrt x ^ 3) * h1515
      + (15 * Real.sqrt 15 * Real.sqrt x) * hxx
  rw [gamma_five_half', h15x, hgam, hcube,
    show 15 * Real.sqrt 15 * (x * Real.sqrt x) * (4 / 3 * Real.pi)
      = 15 * Real.sqrt 15 * (4 / 3 * Real.pi) * (x * Real.sqrt x) by ring,
    show (8 : ℝ) * (20 * Real.sqrt 2 * (x * Real.sqrt x))
      = 160 * Real.sqrt 2 * (x * Real.sqrt x) by ring]
  refine mul_lt_mul_of_pos_right ?_ (mul_pos hx hsx)
  nlinarith [hπ3, h15gt, h2lt, hs15, hs2pos]

private noncomputable def matM125I (m c B t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.sqrt 5 * (t * c), Real.sqrt 5 * (t * B), Real.sqrt 5 * (2 * m);
     Real.sqrt c, B / Real.sqrt c, 0;
     0, Real.sqrt (40 * m / c), 0]

private lemma matM125I_entries (m c B t : ℝ) (w : Fin 3 → ℝ) :
    (matM125I m c B t).mulVec w 0
        = Real.sqrt 5 * (t * c) * w 0 + Real.sqrt 5 * (t * B) * w 1
          + Real.sqrt 5 * (2 * m) * w 2
    ∧ (matM125I m c B t).mulVec w 1
        = Real.sqrt c * w 0 + B / Real.sqrt c * w 1
    ∧ (matM125I m c B t).mulVec w 2 = Real.sqrt (40 * m / c) * w 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [matM125I, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma matM125I_det {m c B t : ℝ} (hc : 0 < c) :
    (matM125I m c B t).det = 20 * Real.sqrt 2 * (m * Real.sqrt m) := by
  have h1 : Real.sqrt c * Real.sqrt (40 * m / c) = Real.sqrt (40 * m) := by
    rw [← Real.sqrt_mul hc.le, mul_div_cancel₀ _ hc.ne']
  have h2 : Real.sqrt 5 * Real.sqrt (40 * m) = 10 * Real.sqrt 2 * Real.sqrt m := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 5),
      show (5 : ℝ) * (40 * m) = 200 * m by ring,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 200),
      show (200 : ℝ) = 2 * 10 ^ 2 by norm_num,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 10)]
    ring
  rw [matM125I, Matrix.det_fin_three]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_fin_const,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  linear_combination (Real.sqrt 5 * 2 * m) * h1 + (2 * m) * h2

private lemma matM125I_normsq {m c B h' t : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hch : c * h' = B ^ 2 + 40 * m) (w : Fin 3 → ℝ) :
    ((matM125I m c B t).mulVec w 0) ^ 2 + ((matM125I m c B t).mulVec w 1) ^ 2
      + ((matM125I m c B t).mulVec w 2) ^ 2
      = 5 * (t * (c * w 0 + B * w 1) + 2 * m * w 2) ^ 2
        + (c * w 0 ^ 2 + 2 * B * w 0 * w 1 + h' * w 1 ^ 2) := by
  obtain ⟨e0, e1, e2⟩ := matM125I_entries m c B t w
  rw [e0, e1, e2]
  set sc : ℝ := Real.sqrt c with hscdef
  set s5 : ℝ := Real.sqrt 5 with hs5def
  set u : ℝ := Real.sqrt (40 * m / c) with hudef
  have hscpos : 0 < sc := Real.sqrt_pos.mpr hc
  have hscne : sc ≠ 0 := hscpos.ne'
  have hsc : sc * sc = c := Real.mul_self_sqrt hc.le
  have hs5 : s5 * s5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hu : u * u * c = 40 * m := by
    rw [hudef, Real.mul_self_sqrt (by positivity)]
    exact div_mul_cancel₀ _ hc.ne'
  have hbs : B / sc = B * sc / c := by
    rw [div_eq_div_iff hscne hc.ne']
    linear_combination (-B) * hsc
  rw [hbs]
  field_simp
  ring_nf
  linear_combination (w 1 ^ 2 * c) * hu + ((c * w 0 + B * w 1) ^ 2) * hsc
    + (-(c * w 1 ^ 2)) * hch
    + ((t * (c * w 0 + B * w 1) + 2 * m * w 2) ^ 2 * c ^ 2) * hs5

private noncomputable def matM125II (u c b t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![t * c, t * b, 2 * u;
     Real.sqrt (5 * c), Real.sqrt 5 * b / Real.sqrt c, 0;
     0, Real.sqrt (40 * u / c), 0]

private lemma matM125II_entries (u c b t : ℝ) (w : Fin 3 → ℝ) :
    (matM125II u c b t).mulVec w 0 = t * c * w 0 + t * b * w 1 + 2 * u * w 2
    ∧ (matM125II u c b t).mulVec w 1
        = Real.sqrt (5 * c) * w 0 + Real.sqrt 5 * b / Real.sqrt c * w 1
    ∧ (matM125II u c b t).mulVec w 2 = Real.sqrt (40 * u / c) * w 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [matM125II, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma matM125II_det {u c b t : ℝ} (hc : 0 < c) :
    (matM125II u c b t).det = 20 * Real.sqrt 2 * (u * Real.sqrt u) := by
  have h1 : Real.sqrt (5 * c) * Real.sqrt (40 * u / c)
      = 10 * Real.sqrt 2 * Real.sqrt u := by
    rw [← Real.sqrt_mul (by positivity : (0:ℝ) ≤ 5 * c),
      show (5 * c) * (40 * u / c) = 200 * u * (c / c) by ring,
      div_self hc.ne', mul_one,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 200),
      show (200 : ℝ) = 2 * 10 ^ 2 by norm_num,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 10)]
    ring
  rw [matM125II, Matrix.det_fin_three]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_fin_const,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  linear_combination (2 * u) * h1

private lemma matM125II_normsq {u c b h' t : ℝ} (hu : 0 < u) (hc : 0 < c)
    (hch : c * h' = b ^ 2 + 8 * u) (w : Fin 3 → ℝ) :
    ((matM125II u c b t).mulVec w 0) ^ 2 + ((matM125II u c b t).mulVec w 1) ^ 2
      + ((matM125II u c b t).mulVec w 2) ^ 2
      = (t * (c * w 0 + b * w 1) + 2 * u * w 2) ^ 2
        + 5 * (c * w 0 ^ 2 + 2 * b * w 0 * w 1 + h' * w 1 ^ 2) := by
  obtain ⟨e0, e1, e2⟩ := matM125II_entries u c b t w
  rw [e0, e1, e2]
  set sc : ℝ := Real.sqrt c with hscdef
  set s5 : ℝ := Real.sqrt 5 with hs5def
  set s5c : ℝ := Real.sqrt (5 * c) with hs5cdef
  set v : ℝ := Real.sqrt (40 * u / c) with hvdef
  have hscpos : 0 < sc := Real.sqrt_pos.mpr hc
  have hscne : sc ≠ 0 := hscpos.ne'
  have hsc : sc * sc = c := Real.mul_self_sqrt hc.le
  have hs5 : s5 * s5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hs5c : s5c = s5 * sc := by
    rw [hs5cdef, hs5def, hscdef, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 5)]
  have hv : v * v * c = 40 * u := by
    rw [hvdef, Real.mul_self_sqrt (by positivity)]
    exact div_mul_cancel₀ _ hc.ne'
  have hbs : s5 * b / sc = s5 * b * sc / c := by
    rw [div_eq_div_iff hscne hc.ne']
    linear_combination (-(s5 * b)) * hsc
  rw [hs5c, hbs]
  field_simp
  ring_nf
  linear_combination (w 1 ^ 2 * c) * hv
    + ((c * w 0 + b * w 1) ^ 2 * c) * hs5
    + ((c * w 0 + b * w 1) ^ 2 * s5 * s5) * hsc
    + (-(5 * c * w 1 ^ 2)) * hch

open MeasureTheory in
private theorem exists_point_125I_real {m c B h' t : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hch : c * h' = B ^ 2 + 40 * m) :
    ∃ n : Fin 3 → ℤ, ¬(n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0) ∧
      5 * (t * (c * (n 0 : ℝ) + B * (n 1 : ℝ)) + 2 * m * (n 2 : ℝ)) ^ 2
        + (c * (n 0 : ℝ) ^ 2 + 2 * B * (n 0 : ℝ) * (n 1 : ℝ)
            + h' * (n 1 : ℝ) ^ 2) < 15 * m := by
  have hdet : LinearMap.det (Matrix.toLin' (matM125I m c B t))
      = 20 * Real.sqrt 2 * (m * Real.sqrt m) := by
    rw [LinearMap.det_toLin']
    exact matM125I_det hc
  have hdetpos : (0 : ℝ) < 20 * Real.sqrt 2 * (m * Real.sqrt m) := by
    have h1 := Real.sqrt_pos.mpr hm
    have h2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  obtain ⟨v, hv0, hvlt⟩ := exists_int_point_of_det (M := matM125I m c B t)
    (lam := 15 * m) (by linarith)
    (by rw [hdet]; exact hdetpos.ne')
    (by rw [hdet, abs_of_pos hdetpos]
        have := volume_const_125 hm
        linarith)
  refine ⟨v, hv0, ?_⟩
  have := hvlt
  rwa [matM125I_normsq hm hc hch] at this

open MeasureTheory in
private theorem exists_point_125II_real {u c b h' t : ℝ} (hu : 0 < u) (hc : 0 < c)
    (hch : c * h' = b ^ 2 + 8 * u) :
    ∃ n : Fin 3 → ℤ, ¬(n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0) ∧
      (t * (c * (n 0 : ℝ) + b * (n 1 : ℝ)) + 2 * u * (n 2 : ℝ)) ^ 2
        + 5 * (c * (n 0 : ℝ) ^ 2 + 2 * b * (n 0 : ℝ) * (n 1 : ℝ)
            + h' * (n 1 : ℝ) ^ 2) < 15 * u := by
  have hdet : LinearMap.det (Matrix.toLin' (matM125II u c b t))
      = 20 * Real.sqrt 2 * (u * Real.sqrt u) := by
    rw [LinearMap.det_toLin']
    exact matM125II_det hc
  have hdetpos : (0 : ℝ) < 20 * Real.sqrt 2 * (u * Real.sqrt u) := by
    have h1 := Real.sqrt_pos.mpr hu
    have h2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  obtain ⟨v, hv0, hvlt⟩ := exists_int_point_of_det (M := matM125II u c b t)
    (lam := 15 * u) (by linarith)
    (by rw [hdet]; exact hdetpos.ne')
    (by rw [hdet, abs_of_pos hdetpos]
        have := volume_const_125 hu
        linarith)
  refine ⟨v, hv0, ?_⟩
  have := hvlt
  rwa [matM125II_normsq hu hc hch] at this

theorem exists_point_125I {m : ℕ} (hm : 0 < m) {c B h' t : ℤ} (hc : 0 < c)
    (hch : c * h' = B ^ 2 + 40 * (m : ℤ)) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      4 * formQ125I (m : ℤ) c B h' t x y z < 15 * (4 * (m : ℤ)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hchR : (c : ℝ) * (h' : ℝ) = (B : ℝ) ^ 2 + 40 * (m : ℝ) := by exact_mod_cast hch
  obtain ⟨n, hn0, hnlt⟩ := exists_point_125I_real (t := (t : ℝ)) hmR hcR hchR
  refine ⟨n 0, n 1, n 2, hn0, ?_⟩
  have hcast : ((formQ125I (m : ℤ) c B h' t (n 0) (n 1) (n 2) : ℤ) : ℝ)
      < ((15 * (m : ℤ) : ℤ) : ℝ) := by
    unfold formQ125I formR125 formPsi
    push_cast
    ring_nf
    ring_nf at hnlt
    linarith
  have hZ : formQ125I (m : ℤ) c B h' t (n 0) (n 1) (n 2) < 15 * (m : ℤ) := by
    exact_mod_cast hcast
  linarith

theorem exists_point_125II {u : ℕ} (hu : 0 < u) {c b h' t : ℤ} (hc : 0 < c)
    (hch : c * h' = b ^ 2 + 8 * (u : ℤ)) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      4 * formQ125II (u : ℤ) c b h' t x y z < 15 * (4 * (u : ℤ)) := by
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hchR : (c : ℝ) * (h' : ℝ) = (b : ℝ) ^ 2 + 8 * (u : ℝ) := by exact_mod_cast hch
  obtain ⟨n, hn0, hnlt⟩ := exists_point_125II_real (t := (t : ℝ)) huR hcR hchR
  refine ⟨n 0, n 1, n 2, hn0, ?_⟩
  have hcast : ((formQ125II (u : ℤ) c b h' t (n 0) (n 1) (n 2) : ℤ) : ℝ)
      < ((15 * (u : ℤ) : ℤ) : ℝ) := by
    unfold formQ125II formR125 formPsi
    push_cast
    ring_nf
    ring_nf at hnlt
    linarith
  have hZ : formQ125II (u : ℤ) c b h' t (n 0) (n 1) (n 2) < 15 * (u : ℤ) := by
    exact_mod_cast hcast
  linarith


/-! ### §40f  Data assembly and the odd representation theorem -/

theorem exists_data_125I (m : ℕ) (hm : 0 < m) (hmodd : m % 2 = 1)
    (hm5 : ¬ 5 ∣ m) (hsf : Squarefree m) :
    ∃ (q : ℕ) (B h' : ℤ), q.Prime ∧ q % 8 = 3 ∧
      ((q : ℤ)) * h' = B ^ 2 + 40 * (m : ℤ) ∧
      (4 * (m : ℤ) ∣ 5 * (q : ℤ) * 1 ^ 2 + 1) ∧
      IsCoprime ((q : ℤ) : ℤ) (4 * (m : ℤ)) ∧
      (((q : ℤ) * (m : ℤ) : ℤ) : ZMod 5) = 1 := by
  obtain ⟨q, hqp, hqgt, hq8, hqm, hq5⟩ := exists_prime_125I m hm hmodd hm5
  haveI : Fact q.Prime := ⟨hqp⟩
  have hq2 : q % 2 = 1 := by omega
  have hdvd4 : (4 : ℤ) ∣ 5 * (q : ℤ) + 1 := by omega
  have hcop4m : IsCoprime (4 : ℤ) ((m : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one,
      show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, Int.gcd_natCast_natCast]
    have h2 : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by omega)
    have h4 := h2.pow_left 2
    norm_num at h4
    exact h4
  have hdvd4m : 4 * (m : ℤ) ∣ 5 * (q : ℤ) + 1 := hcop4m.mul_dvd hdvd4 hqm
  have hJ := jacobi_chain_125I hm hmodd hm5 hq2 hq8 hqm hq5
  have hsq : IsSquare ((-(40 * ((m : ℕ) : ℤ)) : ℤ) : ZMod q) :=
    ZMod.isSquare_of_jacobiSym_eq_one hJ
  obtain ⟨r, hr⟩ := hsq
  have hb₀ : (q : ℤ) ∣ ((r.val : ℤ)) ^ 2 + 40 * (m : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast at hr ⊢
    rw [ZMod.natCast_val, ZMod.cast_id]
    linear_combination -hr
  obtain ⟨h', hh'⟩ := hb₀
  have hcop : Nat.Coprime q (4 * m) := by
    have hd1 : (Nat.gcd q (4 * m) : ℤ) ∣ 5 * (q : ℤ) + 1 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q (4 * m)))
        (by exact_mod_cast hdvd4m)
    have hd2 : (Nat.gcd q (4 * m) : ℤ) ∣ 5 * (q : ℤ) :=
      Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q (4 * m))) 5
    have hd3 : (Nat.gcd q (4 * m) : ℤ) ∣ 1 := by
      have hsub := dvd_sub hd1 hd2
      simpa using hsub
    have hd4 : (Nat.gcd q (4 * m) : ℤ) = 1 :=
      Int.eq_one_of_dvd_one (by positivity) hd3
    exact_mod_cast hd4
  have hcm : IsCoprime ((q : ℤ) : ℤ) (4 * (m : ℤ)) := by
    rw [Int.isCoprime_iff_gcd_eq_one,
      show (4 * (m : ℤ)) = ((4 * m : ℕ) : ℤ) by push_cast; ring,
      Int.gcd_natCast_natCast]
    exact hcop
  refine ⟨q, (r.val : ℤ), h', hqp, hq8, by linarith [hh'], ?_, hcm, ?_⟩
  · rw [one_pow, mul_one]
    have hcast : 4 * (m : ℤ) = ((4 * m : ℕ) : ℤ) := by push_cast; ring
    exact hdvd4m
  · push_cast
    push_cast at hq5
    linear_combination hq5


theorem exists_data_125II (u : ℕ) (hu : 0 < u) (huodd : u % 2 = 1)
    (hu5mod : u % 5 = 1 ∨ u % 5 = 4) :
    ∃ (q : ℕ) (b h' : ℤ), q.Prime ∧ q % 8 = 3 ∧
      ((q : ℤ)) * h' = b ^ 2 + 8 * (u : ℤ) ∧
      (4 * (u : ℤ) ∣ (q : ℤ) * 1 ^ 2 + 5) ∧
      IsCoprime ((q : ℤ) : ℤ) (4 * (u : ℤ)) := by
  have hu5 : ¬ 5 ∣ u := by omega
  obtain ⟨q, hqp, hqgt, hq8, hqu⟩ := exists_prime_125II u hu huodd hu5
  haveI : Fact q.Prime := ⟨hqp⟩
  have hq2 : q % 2 = 1 := by omega
  have hdvd4 : (4 : ℤ) ∣ (q : ℤ) + 5 := by omega
  have hcop4u : IsCoprime (4 : ℤ) ((u : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one,
      show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, Int.gcd_natCast_natCast]
    have h2 : Nat.Coprime 2 u := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by omega)
    have h4 := h2.pow_left 2
    norm_num at h4
    exact h4
  have hdvd4u : 4 * (u : ℤ) ∣ (q : ℤ) + 5 := hcop4u.mul_dvd hdvd4 hqu
  have hJ := jacobi_chain_125II hu huodd hu5mod hq2 hq8 hqu
  have hsq : IsSquare ((-(8 * ((u : ℕ) : ℤ)) : ℤ) : ZMod q) :=
    ZMod.isSquare_of_jacobiSym_eq_one hJ
  obtain ⟨r, hr⟩ := hsq
  have hb₀ : (q : ℤ) ∣ ((r.val : ℤ)) ^ 2 + 8 * (u : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast at hr ⊢
    rw [ZMod.natCast_val, ZMod.cast_id]
    linear_combination -hr
  obtain ⟨h', hh'⟩ := hb₀
  have hcop : Nat.Coprime q (4 * u) := by
    have hd1 : (Nat.gcd q (4 * u) : ℤ) ∣ (q : ℤ) + 5 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q (4 * u)))
        (by exact_mod_cast hdvd4u)
    have hd2 : (Nat.gcd q (4 * u) : ℤ) ∣ (q : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q (4 * u))
    have hd3 : (Nat.gcd q (4 * u) : ℤ) ∣ 5 := by
      have hsub := dvd_sub hd1 hd2
      simpa using hsub
    have hd3' : Nat.gcd q (4 * u) ∣ 5 := by exact_mod_cast hd3
    have hcop5 : Nat.Coprime 5 (4 * u) := by
      refine (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr ?_
      intro hd
      rcases (Nat.Prime.dvd_mul (by decide)).mp hd with h4 | hu'
      · revert h4; decide
      · exact hu5 hu'
    have hd1' : Nat.gcd q (4 * u) ∣ Nat.gcd 5 (4 * u) :=
      Nat.dvd_gcd hd3' (Nat.gcd_dvd_right q (4 * u))
    have hgcd1 : Nat.gcd 5 (4 * u) = 1 := hcop5
    rw [hgcd1] at hd1'
    exact Nat.dvd_one.mp hd1'
  have hcm : IsCoprime ((q : ℤ) : ℤ) (4 * (u : ℤ)) := by
    rw [Int.isCoprime_iff_gcd_eq_one,
      show (4 * (u : ℤ)) = ((4 * u : ℕ) : ℤ) by push_cast; ring,
      Int.gcd_natCast_natCast]
    exact hcop
  refine ⟨q, (r.val : ℤ), h', hqp, hq8, by linarith [hh'], ?_, hcm⟩
  rw [one_pow, mul_one]
  exact hdvd4u


/-! ### §40g  The odd representation theorem for x² + 2y² + 5z² -/

/-- The squarefree odd core. -/
theorem repr125_core (m : ℕ) (hm : 0 < m) (hmodd : m % 2 = 1) (hsf : Squarefree m)
    (hm5 : ¬ 5 ∣ m) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = (m : ℤ) := by
  obtain ⟨q, B, h', hqp, hq8, hch, hmt, hcm, hc5⟩ := exists_data_125I m hm hmodd hm5 hsf
  haveI : Fact q.Prime := ⟨hqp⟩
  have hc : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqp.pos
  obtain ⟨x, y, z, hne, hlt⟩ := exists_point_125I hm (t := 1) hc hch
  obtain ⟨R, X, Y, hRXY⟩ := core125I hm hsf hm5 hqp hq8 rfl hch hmt hcm hc5 hne hlt
  have hmoddZ : ((m : ℕ) : ℤ) % 2 = 1 := by omega
  obtain ⟨a, b₂, c₂, habc⟩ := descent125I hmoddZ hRXY
  exact ⟨a, b₂, c₂, habc⟩

/-- The squarefree odd `5u` core. -/
theorem repr125_core5 (u : ℕ) (hu : 0 < u) (huodd : u % 2 = 1) (hsf : Squarefree u)
    (hu5mod : u % 5 = 1 ∨ u % 5 = 4) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = ((5 * u : ℕ) : ℤ) := by
  obtain ⟨q, b, h', hqp, hq8, hch, hut, hcu⟩ := exists_data_125II u hu huodd hu5mod
  haveI : Fact q.Prime := ⟨hqp⟩
  have hc : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqp.pos
  obtain ⟨x, y, z, hne, hlt⟩ := exists_point_125II hu (t := 1) hc hch
  obtain ⟨R, X, Y, hRXY⟩ := core125II hu hsf hu5mod hqp hq8 rfl hch hut hcu hne hlt
  have huoddZ : ((u : ℕ) : ℤ) % 2 = 1 := by omega
  obtain ⟨a, b₂, c₂, habc⟩ := descent125II huoddZ hRXY
  refine ⟨5 * b₂, 5 * c₂, a, ?_⟩
  push_cast
  linear_combination (5 : ℤ) * habc

end Ankeny125
private lemma odd_sign_choice_125 (X Y Z : ℤ) (hX : Odd X) (hY : Odd Y) (hZ : Odd Z) :
    ∃ X' Y' Z' q : ℤ,
      (X' = X ∨ X' = -X) ∧ (Y' = Y ∨ Y' = -Y) ∧ (Z' = Z ∨ Z' = -Z) ∧
      X' + 2 * Y' + 5 * Z' = 8 * q + 4 := by
  obtain ⟨a, ha⟩ := hX
  obtain ⟨b, hb⟩ := hY
  obtain ⟨c, hc⟩ := hZ
  have hcases :
      (X + 2 * Y + 5 * Z) % 8 = 4 ∨ (X + 2 * Y - 5 * Z) % 8 = 4 ∨
      (X - 2 * Y + 5 * Z) % 8 = 4 ∨ (X - 2 * Y - 5 * Z) % 8 = 4 := by
    omega
  rcases hcases with hcase | hcase | hcase | hcase
  · exact ⟨X, Y, Z, (X + 2 * Y + 5 * Z - 4) / 8,
      Or.inl rfl, Or.inl rfl, Or.inl rfl, by omega⟩
  · exact ⟨X, Y, -Z, (X + 2 * Y - 5 * Z - 4) / 8,
      Or.inl rfl, Or.inl rfl, Or.inr rfl, by omega⟩
  · exact ⟨X, -Y, Z, (X - 2 * Y + 5 * Z - 4) / 8,
      Or.inl rfl, Or.inr rfl, Or.inl rfl, by omega⟩
  · exact ⟨X, -Y, -Z, (X - 2 * Y - 5 * Z - 4) / 8,
      Or.inl rfl, Or.inr rfl, Or.inr rfl, by omega⟩

/-- If an eightfold value of `x² + 2y² + 5z²` has an all-odd witness,
then the value descends by a factor of four. -/
theorem descent_125_all_odd {v X Y Z : ℤ}
    (hX : Odd X) (hY : Odd Y) (hZ : Odd Z)
    (h : X ^ 2 + 2 * Y ^ 2 + 5 * Z ^ 2 = 8 * v) :
    ∃ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 = 2 * v := by
  obtain ⟨X', Y', Z', q, hXs, hYs, hZs, hsum⟩ :=
    odd_sign_choice_125 X Y Z hX hY hZ
  have hX'o : Odd X' := by
    rcases hXs with rfl | rfl
    · exact hX
    · exact hX.neg
  have hY'o : Odd Y' := by
    rcases hYs with rfl | rfl
    · exact hY
    · exact hY.neg
  have hZ'o : Odd Z' := by
    rcases hZs with rfl | rfl
    · exact hZ
    · exact hZ.neg
  obtain ⟨a, ha⟩ := hX'o
  obtain ⟨b, hb⟩ := hY'o
  obtain ⟨c, hc⟩ := hZ'o
  have h' : X' ^ 2 + 2 * Y' ^ 2 + 5 * Z' ^ 2 = 8 * v := by
    rcases hXs with rfl | rfl <;> rcases hYs with rfl | rfl <;>
      rcases hZs with rfl | rfl <;> nlinarith
  refine ⟨a - q, b - q, c - q, ?_⟩
  rw [ha, hb, hc] at hsum h'
  have hlin : a + 2 * b + 5 * c + 2 = 4 * q := by omega
  have hfour :
      4 * ((a - q) ^ 2 + 2 * (b - q) ^ 2 + 5 * (c - q) ^ 2) =
        4 * (2 * v) := by
    linear_combination h' + 4 * (-1 - 2 * q) * hlin
  nlinarith only [hfour]

end HejdaKala.Kitamura

namespace HejdaKala

def Rep (a b c n : ℤ) : Prop := ∃ x y z : ℤ, a*x^2 + b*y^2 + c*z^2 = n

private theorem halve113 {x y z n : ℤ} (h : x^2+y^2+3*z^2=2*n) (hz : 2 ∣ z) : Rep 1 1 6 n := by
  obtain ⟨w,rfl⟩ := hz
  have hp : (x+y)%2=0 := by
    have t := congrArg (fun t : ℤ => (t : ZMod 2)) h
    push_cast at t
    have ht : ∀ a b : ZMod 2, a^2+b^2=0 → a+b=0 := by decide
    have two : (2 : ZMod 2)=0 := by decide
    have t' : ((x+y : ℤ) : ZMod 2)=0 := by push_cast; exact ht _ _ (by simpa [two] using t)
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp t'
    omega
  have h₁ : 2*((x+y)/2)=x+y := by omega
  have h₂ : 2*((x-y)/2)=x-y := by omega
  refine ⟨(x+y)/2,(x-y)/2,w,?_⟩
  nlinarith only [h,congrArg (fun t : ℤ => t^2) h₁,congrArg (fun t : ℤ => t^2) h₂]

private theorem make_even {x y z n : ℤ} (hx : x%2=1) (hz : z%2=1)
    (h : x^2+y^2+3*z^2=2*n) : Rep 1 1 6 n := by
  obtain ⟨t,ht,ht'⟩ : ∃ t : ℤ, (t=z ∨ t= -z) ∧ (x-t)%4=0 := by
    by_cases hh : (x-z)%4=0
    · exact ⟨z,Or.inl rfl,hh⟩
    · exact ⟨-z,Or.inr rfl,by omega⟩
  have htz : t^2=z^2 := by rcases ht with rfl | rfl <;> ring
  let w := (x-t)/4
  have hw : 4*w=x-t := by dsimp [w]; omega
  apply halve113 (x := 2*(w+t)) (y := y) (z := 2*w) _ ⟨w,rfl⟩
  linear_combination h + 3 * htz + (4*w+x+t)*hw

theorem half113 {n : ℤ} (h : Rep 1 1 3 (2*n)) : Rep 1 1 6 n := by
  obtain ⟨x,y,z,h⟩ := h
  simp only [one_mul] at h
  by_cases hz : 2 ∣ z
  · exact halve113 h hz
  have hz' : z%2=1 := by omega
  by_cases hx : x%2=1
  · exact make_even hx hz' h
  apply make_even (x := y) (y := x) _ hz' (by linear_combination h)
  have hmod := congrArg (fun t : ℤ => (t : ZMod 2)) h
  have x0 : (x : ZMod 2)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by omega)
  by_contra hh
  have y0 : (y : ZMod 2)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by omega)
  have zz : (z : ZMod 2) ≠ 0 := fun e => hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp e)
  push_cast at hmod
  have dbl : (2 : ZMod 2)=0 := by decide
  have zz' : ∀ a : ZMod 2, 3*a^2=0 → a=0 := by decide
  exact zz (zz' _ (by simpa [x0,y0,dbl] using hmod))

theorem divide_three {b n : ℤ} (h : Rep 1 1 (3*b) (3*n)) : Rep b 3 3 n := by
  obtain ⟨x,y,z,h⟩ := h
  have hmod := congrArg (fun t : ℤ => (t : ZMod 3)) h
  push_cast at hmod
  have zero : (3 : ZMod 3)=0 := by decide
  have qr : ∀ x y : ZMod 3, x^2+y^2=0 → x=0 ∧ y=0 := by decide
  obtain ⟨hx,hy⟩ := qr (x : ZMod 3) (y : ZMod 3) (by simpa [zero] using hmod)
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hx
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hy
  refine ⟨z,u,v,?_⟩
  rw [hu,hv] at h
  norm_num at h
  nlinarith only [h]

theorem one_three {b n : ℤ} (hn : n%3=1) (h : Rep 1 1 (3*b) n) : Rep 1 (3*b) 9 n := by
  obtain ⟨x,y,z,h⟩ := h
  have hmod := congrArg (fun t : ℤ => (t : ZMod 3)) h
  push_cast at hmod
  have zero : (3 : ZMod 3)=0 := by decide
  have one : (n : ZMod 3)=1 := by
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (n-1) 3).mpr (by omega)
    push_cast at hd
    linear_combination hd
  have qr : ∀ x y : ZMod 3, x^2+y^2=1 → x=0 ∨ y=0 := by decide
  rcases qr (x : ZMod 3) (y : ZMod 3) (by simpa [zero,one] using hmod) with hx | hy
  · obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hx
    exact ⟨y,z,u,by rw [hu] at h; linear_combination h⟩
  · obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hy
    exact ⟨x,z,u,by rw [hu] at h; linear_combination h⟩

theorem divide_five {n : ℤ} (h : Rep 1 2 5 (5*n)) : Rep 1 5 10 n := by
  obtain ⟨x,y,z,h⟩ := h
  have hmod := congrArg (fun t : ℤ => (t : ZMod 5)) h
  push_cast at hmod
  have zero : (5 : ZMod 5)=0 := by decide
  have qr : ∀ x y : ZMod 5, x^2+2*y^2=0 → x=0 ∧ y=0 := by decide
  obtain ⟨hx,hy⟩ := qr (x : ZMod 5) (y : ZMod 5) (by simpa [zero] using hmod)
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hx
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hy
  refine ⟨z,u,v,?_⟩
  rw [hu,hv] at h
  norm_num at h
  nlinarith only [h]

end HejdaKala

namespace HejdaKala
open scoped NumberTheorySymbols

/-- Auxiliary primes for the odd parameter 7v can also be used for 2v. -/
theorem switch_aux {q : ℕ} (hq : q % 8 = 3) (hr : q % 7 = 2 ∨ q % 7 = 4) (a : ℤ) :
    J(a * 2 | q) = J(a * 7 | q) := by
  have hodd : q % 2 = 1 := by omega
  have h₂ : J(2 | q) = -1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr hodd), ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hodd,hq]
  have h₇q : J((7 : ℤ) | q) = -J((q : ℤ) | 7) :=
    jacobiSym.quadratic_reciprocity_three_mod_four (a := 7) (by decide) (by omega)
  have hq₇ : J((q : ℤ) | 7) = 1 := by
    rcases hr with h | h
    · rw [jacobiSym.mod_left' (a₂ := 2) (by push_cast; omega)]; norm_num
    · rw [jacobiSym.mod_left' (a₂ := 4) (by push_cast; omega)]; norm_num
  rw [jacobiSym.mul_left, jacobiSym.mul_left, h₂,h₇q,hq₇]

theorem lift_root {q : ℕ} (hp : q.Prime) (a : ℤ) (hs : J(-a | q)=1) :
    ∃ B h' : ℤ, (q : ℤ)*h' = B^2+a := by
  haveI : Fact q.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hs
  have hd : (q : ℤ) ∣ (r.val : ℤ)^2+a := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast at hr ⊢
    rw [ZMod.natCast_val,ZMod.cast_id]
    linear_combination -hr
  obtain ⟨s,hs'⟩ := hd
  exact ⟨r.val,s,hs'.symm⟩

theorem eight_dvd_lift {v : ℕ} (hv : v %2=1) {a : ℤ} (h₈ : 8 ∣ a) (hv' : (v : ℤ) ∣ a) :
    4*((2*v : ℕ) : ℤ) ∣ a := by
  have c : Nat.Coprime 2 v := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by omega)
  have d : Nat.Coprime 8 v := c.pow_left 3
  have e : IsCoprime (8 : ℤ) (v : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one,show (8 : ℤ)=(8 : ℕ) by rfl,Int.gcd_natCast_natCast]
    exact d
  rw [show 4*((2*v : ℕ) : ℤ) = 8*(v : ℤ) by push_cast; ring]
  exact e.mul_dvd h₈ hv'

theorem prime_away {v q : ℕ} (h : q.Prime) (h₈ : q%8=3) (hv : 0<v) (hqv : v<q) :
    IsCoprime (q : ℤ) (4*((2*v : ℕ) : ℤ)) := by
  have hq2 : ¬ q ∣ 2 := by
    intro hd
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  have c : Nat.Coprime q (2^3*v) := by
    apply (h.coprime_iff_not_dvd).mpr
    intro hd
    rcases h.dvd_mul.mp hd with hpow | hdv
    · exact hq2 (h.dvd_of_dvd_pow hpow)
    · exact (not_lt_of_ge (Nat.le_of_dvd hv hdv)) hqv
  rw [show 4*((2*v : ℕ) : ℤ)=((2^3*v : ℕ) : ℤ) by push_cast; ring,
      Int.isCoprime_iff_gcd_eq_one,Int.gcd_natCast_natCast]
  exact c

end HejdaKala

namespace HejdaKala
open Kitamura Kitamura.Ankeny125
open scoped NumberTheorySymbols

/-- At an even value, a representation of four times the value descends.
The all-odd case uses Kitamura's reflection. -/
theorem four_down {v : ℤ} (h : Rep 1 2 5 (8*v)) : Rep 1 2 5 (2*v) := by
  obtain ⟨x,y,z,h⟩ := h
  simp only [one_mul] at h
  have red := congrArg (fun t : ℤ => (t : ZMod 4)) h
  push_cast at red
  have f : ∀ x y z : ZMod 4, x^2+2*y^2+5*z^2=0 →
      (2*x=0 ∧ 2*y=0 ∧ 2*z=0) ∨ (2*x≠0 ∧ 2*y≠0 ∧ 2*z≠0) := by decide
  have even (w : ℤ) : 2*(w : ZMod 4)=0 ↔ 2 ∣ w := by
    rw [← show (((2*w : ℤ) : ZMod 4))=2*(w : ZMod 4) by push_cast; rfl,
       ZMod.intCast_zmod_eq_zero_iff_dvd]
    omega
  rcases f _ _ _ (by simpa [show (8 : ZMod 4)=0 by decide] using red) with H | H
  · obtain ⟨a,ha⟩ := (even _).mp H.1
    obtain ⟨b,hb⟩ := (even _).mp H.2.1
    obtain ⟨c,hc⟩ := (even _).mp H.2.2
    refine ⟨a,b,c,?_⟩
    rw [ha,hb,hc] at h
    nlinarith only [h]
  · have odd (w : ℤ) (hz : 2*(w : ZMod 4)≠0) : Odd w := by
      obtain hw | hw := Int.even_or_odd w
      · exact False.elim (hz ((even _).mpr (even_iff_two_dvd.mp hw)))
      · exact hw
    simpa [Rep] using descent_125_all_odd (odd _ H.1) (odd _ H.2.1) (odd _ H.2.2) h

theorem even_first {v : ℕ} (hv : v%2=1) (hm5 : ¬ 5 ∣ 2*v) (hs : Squarefree (2*v)) :
    Rep 1 2 5 ((2*v : ℕ) : ℤ) := by
  have h5 : ¬ 5 ∣ 7*v := by omega
  obtain ⟨q,hp,hbig,h8,hd,h5q⟩ := exists_prime_125I (7*v) (by omega) (by omega) h5
  have j := jacobi_chain_125I (m:=7*v) (by omega) (by omega) h5 (by omega) h8 hd h5q
  haveI : Fact q.Prime := ⟨hp⟩
  push_cast at hd j h5q
  have d7 : (7 : ℤ) ∣ 5*(q : ℤ)+1 := dvd_trans (dvd_mul_right _ _) hd
  have dv : (v : ℤ) ∣ 5*(q : ℤ)+1 := dvd_trans (dvd_mul_left _ _) hd
  have hroot : J(-(40*((2*v : ℕ) : ℤ)) | q)=1 := by
    push_cast
    rw [show -(40*(2*(v : ℤ)))=(-40*(v : ℤ))*2 by ring,
       switch_aux h8 (Or.inr (by omega)) (-40*(v : ℤ)),
       show -40*(v : ℤ)*7= -(40*(7*(v : ℤ))) by ring]
    exact j
  obtain ⟨B,h',hc⟩ := lift_root hp _ hroot
  have hdiv := eight_dvd_lift hv (show (8 : ℤ) ∣ 5*(q : ℤ)+1 by omega) dv
  have hcop := prime_away hp h8 (by omega : 0<v) (by omega)
  have hres : (((q : ℤ)*((2*v : ℕ) : ℤ) : ℤ) : ZMod 5)=1 := by
    push_cast
    simpa [show (7 : ZMod 5)=2 by decide] using h5q
  obtain ⟨x,y,z,hne,hlt⟩ := exists_point_125I (m:=2*v) (by omega) (t:=1)
    (by exact_mod_cast hp.pos : (0 : ℤ)<(q : ℤ)) hc
  obtain ⟨R,X,Y,h⟩ := core125I (by omega : 0<2*v) hs hm5 hp h8 rfl hc
     (by simpa using hdiv) hcop hres hne hlt
  push_cast at h ⊢
  apply four_down (v := (v : ℤ))
  exact ⟨X,Y,R,by linear_combination h⟩

theorem even_second {v : ℕ} (hv : v%2=1) (hm5 : (2*v)%5=1 ∨ (2*v)%5=4)
    (hs : Squarefree (2*v)) : Rep 1 5 10 ((2*v : ℕ) : ℤ) := by
  have h5 : ¬ 5 ∣ 7*v := by omega
  obtain ⟨q,hp,hbig,h8,hd⟩ := exists_prime_125II (7*v) (by omega) (by omega) h5
  have j := jacobi_chain_125II (u:=7*v) (by omega) (by omega) (by omega) (by omega) h8 hd
  haveI : Fact q.Prime := ⟨hp⟩
  push_cast at hd j
  have d7 : (7 : ℤ) ∣ (q : ℤ)+5 := dvd_trans (dvd_mul_right _ _) hd
  have dv : (v : ℤ) ∣ (q : ℤ)+5 := dvd_trans (dvd_mul_left _ _) hd
  have hroot : J(-(8*((2*v : ℕ) : ℤ)) | q)=1 := by
    push_cast
    rw [show -(8*(2*(v : ℤ)))=(-8*(v : ℤ))*2 by ring,
       switch_aux h8 (Or.inl (by omega)) (-8*(v : ℤ)),
       show -8*(v : ℤ)*7= -(8*(7*(v : ℤ))) by ring]
    exact j
  obtain ⟨B,h',hc⟩ := lift_root hp _ hroot
  have hdiv := eight_dvd_lift hv (show (8 : ℤ) ∣ (q : ℤ)+5 by omega) dv
  have hcop := prime_away hp h8 (by omega : 0<v) (by omega)
  obtain ⟨x,y,z,hne,hlt⟩ := exists_point_125II (u:=2*v) (by omega) (t:=1)
    (by exact_mod_cast hp.pos : (0 : ℤ)<(q : ℤ)) hc
  obtain ⟨R,X,Y,h⟩ := core125II (by omega : 0<2*v) hs hm5 hp h8 rfl hc
     (by simpa using hdiv) hcop hne hlt
  push_cast at h ⊢
  apply divide_five
  rw [show 5*(2*(v : ℤ))=2*(5*(v : ℤ)) by ring]
  apply four_down
  exact ⟨5*X,5*Y,R,by linear_combination 5*h⟩

end HejdaKala

namespace HejdaKala
open Kitamura Kitamura.Ankeny125 OMA.S_arxiv_1906_02538

theorem scale {a b c : ℤ} {m k n : ℕ} (h : Rep a b c (m : ℤ)) (hn : k^2*m=n) :
    Rep a b c (n : ℤ) := by
  obtain ⟨x,y,z,h⟩ := h
  refine ⟨k*x,k*y,k*z,?_⟩
  rw [← hn]
  push_cast
  linear_combination (k : ℤ)^2*h

theorem odd_core_or_twice {m : ℕ} (hs : Squarefree m) :
    m%2=1 ∨ ∃ v : ℕ, m=2*v ∧ v%2=1 := by
  by_cases hm : m%2=1
  · exact Or.inl hm
  · right
    refine ⟨m/2,by omega,?_⟩
    by_contra hh
    have hd : 2*2 ∣ m := by omega
    have hu := hs 2 hd
    norm_num at hu

theorem five_first (n : ℕ) (hn : ¬ 5 ∣ n) : Rep 1 2 5 (n : ℤ) := by
  obtain ⟨m,k,h,hs⟩ := Nat.sq_mul_squarefree n
  have hm : ¬ 5 ∣ m := fun hd => hn (h ▸ hd.mul_left _)
  have hpos : 0 < m := by omega
  apply scale (k:=k) _ h
  rcases odd_core_or_twice hs with hodd | ⟨v,rfl,hv⟩
  · simpa [Rep] using repr125_core m hpos hodd hs hm
  · exact even_first hv hm hs

theorem five_second (n : ℕ) (hn : n%5=1 ∨ n%5=4) : Rep 1 5 10 (n : ℤ) := by
  obtain ⟨m,k,h,hs⟩ := Nat.sq_mul_squarefree n
  have hm : m%5=1 ∨ m%5=4 := by
    rw [← h,Nat.mul_mod,Nat.pow_mod] at hn
    have hk : k%5<5 := Nat.mod_lt _ (by decide)
    have hv : m%5<5 := Nat.mod_lt _ (by decide)
    interval_cases k%5 <;> interval_cases m%5 <;> norm_num at *
  have hpos : 0 < m := by omega
  apply scale (k:=k) _ h
  rcases odd_core_or_twice hs with hodd | ⟨v,rfl,hv⟩
  · apply divide_five
    simpa [Rep] using repr125_core5 m hpos hodd hs hm
  · exact even_second hv hm hs

theorem three_basic (n : ℕ) (hn : n%3≠0 ∨ n%9=3) : Rep 1 1 3 (n : ℤ) := by
  apply (show _ → Rep 1 1 3 (n : ℤ) from fun h => by simpa [Rep] using h)
  refine Ankeny113.represents_113 n (by omega) ?_
  intro a b h
  cases a with
  | zero => simp at h; omega
  | succ a => rw [pow_succ] at h; have h₉ : 9 ∣ n := ⟨9^a*(9*b+6),by rw [h]; ring⟩; omega

theorem two_123 (n : ℕ) (hn : n%2=1) : Rep 1 2 3 (n : ℤ) := by
  apply (show _ → Rep 1 2 3 (n : ℤ) from fun h => by simpa [Rep] using h)
  refine Ternary.represents_123 n (by omega) ?_
  intro a b h
  have he : 2 ∣ n := ⟨4^a*(8*b+5),by rw [h]; ring⟩
  omega

theorem verified : OMA.R_arxiv_1906_02538_R1.H3 := by
  intro p l a b c ht hp x
  simp only [table,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ht
  rcases ht with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h <;> try omega
  all_goals change Rep _ _ _ _
  · simpa [Rep] using Ternary.repr112_odd (2*x+1) (by omega)
  · simpa using two_123 (2*x+1) (by omega)
  · simpa [Rep] using Ternary.repr_124_odd (2*x+1) (by omega)
  · simpa using three_basic (3*x+1) (by omega)
  · apply half113
    simpa using three_basic (2*(3*x+1)) (by omega)
  · apply divide_three (b:=1)
    simpa using three_basic (3*(3*x+1)) (by omega)
  · apply one_three (b:=1) (by omega)
    simpa using three_basic (3*x+1) (by omega)
  · apply one_three (b:=2) (by omega)
    apply half113
    simpa using three_basic (2*(3*x+1)) (by omega)
  · simpa using three_basic (3*x+2) (by omega)
  · apply half113
    simpa using three_basic (2*(3*x+2)) (by omega)
  · apply divide_three (b:=2)
    apply half113
    simpa using three_basic (2*(3*(3*x+2))) (by omega)
  · simpa using five_first (5*x+1) (by omega)
  · simpa using five_second (5*x+1) (by omega)
  · simpa using five_first (5*x+2) (by omega)
  · simpa using five_first (5*x+3) (by omega)
  · simpa using five_first (5*x+4) (by omega)
  · simpa using five_second (5*x+4) (by omega)

end HejdaKala

theorem OMA.solution : OMA.R_arxiv_1906_02538_R1.H3 := HejdaKala.verified
