import OMAReductions.R_SternPrime_isSternPrime_iff_R1
import Mathlib.NumberTheory.Chebyshev

/-!
# Stern primes and proper prime powers

For prime q we bound the error in replacing a logarithmically weighted
prime count along q - 2b² by the corresponding von Mangoldt sum.
Even exponents give a single quadratic form, and for each prime p
all odd exponents at least three give one more form. Uniqueness for
each form saves a factor of the number of possible exponents.

We verify all inputs below 65536 in the kernel. For larger q, reduction
modulo eight restricts the possible bases and excludes squares altogether
in two classes. What remains is a pointwise lower bound on each of the
two resulting families of von Mangoldt sums.
-/

namespace OMA.R_SternPrime_isSternPrime_iff_R1_H1_R3

open Finset
open scoped ArithmeticFunction

/-- For fixed positive d a prime has at most one positive representation
by d X² + 2 Y². The sum and difference of the cross products are
both strictly smaller than q in absolute value. -/
lemma unique_shift {q d x y b c : ℕ} (hq : q.Prime) (hd : 0 < d)
    (hx : 0 < x) (hb : 0 < b) (hc : 0 < c)
    (h₁ : d * x ^ 2 + 2 * b ^ 2 = q) (h₂ : d * y ^ 2 + 2 * c ^ 2 = q) :
    b = c := by
  have hp := Nat.prime_iff_prime_int.mp hq
  have e₁ : (d : ℤ) * x ^ 2 + 2 * b ^ 2 = q := by exact_mod_cast h₁
  have e₂ : (d : ℤ) * y ^ 2 + 2 * c ^ 2 = q := by exact_mod_cast h₂
  let u : ℤ := x * (c : ℤ)
  let v : ℤ := y * (b : ℤ)
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have small : u + v < q := by
    have dx : (x : ℤ)^2 ≤ d * (x : ℤ)^2 := le_mul_of_one_le_left
      (sq_nonneg _) (by omega)
    have dy : (y : ℤ)^2 ≤ d * (y : ℤ)^2 := le_mul_of_one_le_left
      (sq_nonneg _) (by omega)
    unfold u v
    nlinarith only [dx, dy, e₁, e₂, sq_pos_of_pos (show (0 : ℤ) < b by omega),
      sq_nonneg ((x : ℤ) - c), sq_nonneg ((y : ℤ) - b), sq_nonneg (c : ℤ)]
  have prod : (d : ℤ) * ((u - v) * (u + v)) = (q : ℤ) * ((c : ℤ)^2 - (b : ℤ)^2) := by
    unfold u v
    linear_combination (c : ℤ)^2 * e₁ - (b : ℤ)^2 * e₂
  have dq : d < q := by
    nlinarith [Nat.mul_le_mul_left d (show 1 ≤ x ^ 2 by nlinarith)]
  have nd : ¬ (q : ℤ) ∣ d := fun h ↦
    (by omega : (d : ℤ) ≠ 0) (Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) h)
  have ns : ¬ (q : ℤ) ∣ u + v := fun h ↦
    (by omega : u + v ≠ 0) (Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) small h)
  have dvd := (hp.dvd_or_dvd (show (q : ℤ) ∣ d * ((u - v) * (u + v)) from
    ⟨_, prod⟩)).resolve_left nd
  have det := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((hp.dvd_or_dvd dvd).resolve_right ns) (by omega)
  rw [det, zero_mul, mul_zero] at prod
  have e := (mul_eq_zero.mp prod.symm).resolve_left hp.ne_zero
  have he := (sq_eq_sq₀ (Int.natCast_nonneg c) (Int.natCast_nonneg b)).mp (sub_eq_zero.mp e)
  omega

/-- Assign a proper prime power to 1 if it is a square, and to its
prime base otherwise. In the second case the exponent is at least 3. -/
lemma power_class {q n : ℕ} (hn : n ≤ q) (hpow : IsPrimePow n) (hnp : ¬ n.Prime) :
    ∃ d ∈ insert 1 (Nat.primesLE ⌊(q : ℝ) ^ (1 / 3 : ℝ)⌋₊),
      (∃ x : ℕ, 0 < x ∧ n = d * x ^ 2) ∧
      Λ n ≤ if d = 1 then Real.log q / 2 else Real.log d := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
  have hk2 : 2 ≤ k := by
    by_contra! h
    exact hnp (by simpa [show k = 1 by omega] using hp)
  have he := ArithmeticFunction.vonMangoldt_apply_pow (n := p) hk.ne'
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp] at he
  rw [he]
  rcases Nat.even_or_odd k with ⟨a, ha⟩ | ⟨a, ha⟩
  · refine ⟨1, mem_insert_self _ _, ⟨p ^ a, pow_pos hp.pos _, ?_⟩, ?_⟩
    · rw [ha, pow_add, one_mul, sq]
    · rw [if_pos rfl]
      have hsq := (Nat.pow_le_pow_right hp.pos hk2).trans hn
      have hpos := hp.pos
      have hlog := Real.log_le_log (by positivity : 0 < (p : ℝ)^2)
        (show (p : ℝ)^2 ≤ q by exact_mod_cast hsq)
      rw [Real.log_pow] at hlog
      norm_num at hlog
      linarith
  · have hc := (Nat.pow_le_pow_right hp.pos (show 3 ≤ k by omega)).trans hn
    have hr : (p : ℝ) ≤ (q : ℝ) ^ (1 / 3 : ℝ) := by
      rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num)]
      exact_mod_cast hc
    refine ⟨p, mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨Nat.le_floor hr, hp⟩),
      ⟨p ^ a, pow_pos hp.pos _, ?_⟩, ?_⟩
    · rw [ha, pow_succ, mul_comm 2 a, pow_mul, mul_comm]
    · rw [if_neg hp.ne_one]

/-- For odd q, reducing the representing form modulo eight leaves
only two possible residue classes for its first coefficient. -/
lemma allowed_class {q d x b : ℕ} (hodd : q % 2 = 1)
    (he : d * x ^ 2 + 2 * b ^ 2 = q) :
    q % 8 = d % 8 ∨ q % 8 = (d + 2) % 8 := by
  have hx : x % 2 = 1 := by
    by_contra h
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero (show x % 2 = 0 by omega)
    have : q = 2 * (2 * d * k ^ 2 + b ^ 2) := by rw [← he, hk]; ring
    omega
  have hx8 : x ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]
    have : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
    rcases this with e | e | e | e <;> rw [e] <;> decide
  have hb8 : 2 * b ^ 2 % 8 = 0 ∨ 2 * b ^ 2 % 8 = 2 := by
    rw [Nat.mul_mod, Nat.pow_mod]
    have h : b % 8 < 8 := Nat.mod_lt _ (by decide)
    interval_cases b % 8 <;> decide
  have h : q % 8 = (d % 8 + 2 * b ^ 2 % 8) % 8 := by
    rw [← he, Nat.add_mod, Nat.mul_mod d, hx8, mul_one, Nat.mod_mod]
  omega

/-- Bound the nonprime terms for any set of positive shifts. Only
coefficients of forms representing q need to be counted. -/
theorem proper_power_bound {q : ℕ} (hq : q.Prime) (s : Finset ℕ)
    (hs : ∀ b ∈ s, 0 < b) (hcomp : ∀ b ∈ s, ¬ (q - 2 * b ^ 2).Prime)
    (good : ℕ → Prop) [DecidablePred good]
    (hadm : ∀ d x b : ℕ, d * x ^ 2 + 2 * b ^ 2 = q → good d) :
    ∑ b ∈ s, Λ (q - 2 * b ^ 2) ≤
      (if good 1 then Real.log q / 2 else 0) +
        ∑ p ∈ Nat.primesLE ⌊(q : ℝ) ^ (1 / 3 : ℝ)⌋₊ with good p, Real.log p := by
  classical
  let t := s.filter (fun b ↦ Λ (q - 2 * b ^ 2) ≠ 0)
  let P := Nat.primesLE ⌊(q : ℝ) ^ (1 / 3 : ℝ)⌋₊
  let w := fun d : ℕ ↦ if d = 1 then Real.log q / 2 else Real.log d
  have classify : ∀ b ∈ t, ∃ d ∈ insert 1 P,
      (∃ x : ℕ, 0 < x ∧ d * x ^ 2 + 2 * b ^ 2 = q) ∧ Λ (q - 2 * b ^ 2) ≤ w d := by
    intro b hb
    obtain ⟨hb', hn⟩ := mem_filter.mp hb
    obtain ⟨d, hd, ⟨x, hx, he⟩, hw⟩ := power_class (Nat.sub_le q (2 * b ^ 2))
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn) (hcomp b hb')
    have pos : 0 < q - 2 * b ^ 2 := Nat.pos_of_ne_zero (fun h ↦ hn (by rw [h]; simp))
    exact ⟨d, hd, ⟨x, hx, by omega⟩, hw⟩
  choose! f hf hrep hw using classify
  have inj : Set.InjOn f ↑t := by
    intro b hb c hc he
    obtain ⟨x, hx, ex⟩ := hrep b hb
    obtain ⟨y, _, ey⟩ := hrep c hc
    rw [← he] at ey
    have hd : 0 < f b := by
      rcases mem_insert.mp (hf b hb) with h | h
      · omega
      · exact (Nat.mem_primesLE.mp h).2.pos
    exact unique_shift hq hd hx (hs b (mem_filter.mp hb).1) (hs c (mem_filter.mp hc).1) ex ey
  have sub : t.image f ⊆ (insert 1 P).filter good := by
    intro d hd
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hd
    obtain ⟨x, _, he⟩ := hrep b hb
    exact mem_filter.mpr ⟨hf b hb, hadm _ x b he⟩
  calc
    _ = ∑ b ∈ t, Λ (q - 2 * b ^ 2) := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro b hb h
      exact Classical.byContradiction fun hn ↦ h (mem_filter.mpr ⟨hb, hn⟩)
    _ ≤ ∑ b ∈ t, w (f b) := sum_le_sum hw
    _ = ∑ d ∈ t.image f, w d := (sum_image inj).symm
    _ ≤ ∑ d ∈ (insert 1 P).filter good, w d := by
      refine sum_le_sum_of_subset_of_nonneg sub ?_
      intro d _ _
      unfold w
      split
      · exact div_nonneg (Real.log_natCast_nonneg q) (by norm_num)
      · exact Real.log_natCast_nonneg d
    _ = _ := by
      have h1 : 1 ∉ P.filter good := fun h ↦
        Nat.not_prime_one (Nat.mem_primesLE.mp (mem_filter.mp h).1).2
      have hwP : ∑ d ∈ P.filter good, w d = ∑ d ∈ P.filter good, Real.log d := by
        refine sum_congr rfl ?_
        intro p hp
        exact if_neg (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.ne_one
      rw [filter_insert]
      by_cases hg : good 1
      · rw [if_pos hg, sum_insert h1, hwP, if_pos hg]
        simp [w, P]
      · rw [if_neg hg, hwP, if_neg hg, zero_add]

/-- Without local restrictions the error is bounded by half a logarithm
plus Chebyshev theta at the cube root. -/
theorem theta_bound {q : ℕ} (hq : q.Prime) (s : Finset ℕ)
    (hs : ∀ b ∈ s, 0 < b) (hcomp : ∀ b ∈ s, ¬ (q - 2 * b ^ 2).Prime) :
    ∑ b ∈ s, Λ (q - 2 * b ^ 2) ≤
      Real.log q / 2 + Chebyshev.theta ((q : ℝ) ^ (1 / 3 : ℝ)) := by
  simpa [Chebyshev.theta_eq_sum_primesLE] using
    proper_power_bound hq s hs hcomp (fun _ ↦ True) (by intros; trivial)

/- A kernel check of the first 65536 inputs. A search up to 87 suffices
on this interval. Both membership and primality are checked in Lean. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 64000000 in
theorem initial_range {q : ℕ} (h : q < 65536) (hq : SternPrime.IsSternPrime q) :
    q ∈ ({2, 3, 17, 137, 227, 977, 1187, 1493} : Set ℕ) := by
  let prime := fun n : ℕ ↦ @decide n.Prime (Nat.decidablePrime' n)
  let known : List ℕ := [2, 3, 17, 137, 227, 977, 1187, 1493]
  let test := fun n : ℕ ↦ !prime n || known.contains n ||
    (List.range 87).any (fun a ↦ prime (n - 2 * (a + 1) ^ 2))
  have ok : (List.range 256).all (fun i ↦
      (List.range 256).all (fun j ↦ test (256 * i + j))) = true := by
    unfold test prime known
    decide +kernel
  have row := List.all_eq_true.mp ok (q / 256) (List.mem_range.mpr (by omega))
  have check := List.all_eq_true.mp row (q % 256) (List.mem_range.mpr (by omega))
  have spec (n : ℕ) : prime n = true ↔ n.Prime :=
    @decide_eq_true_iff n.Prime (Nat.decidablePrime' n)
  simp only [show 256 * (q / 256) + q % 256 = q by omega, test, (spec q).mpr hq.1,
    Bool.not_true, Bool.false_or, Bool.or_eq_true] at check
  rcases check with hk | hw
  · simpa [known] using hk
  · obtain ⟨a, _, ha⟩ := List.any_eq_true.mp hw
    have hp := (spec _).mp ha
    have := hp.pos
    exact (hq.2 ⟨_, a + 1, hp, by omega, by omega⟩).elim

/-- For q congruent to 1 or 3 modulo eight, a square can contribute
up to half a logarithm in addition to the odd powers. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 65536 ≤ q → (q % 8 = 1 ∨ q % 8 = 3) →
    Real.log q / 2 +
      (∑ p ∈ Nat.primesLE ⌊(q : ℝ) ^ (1 / 3 : ℝ)⌋₊
        with q % 8 = p % 8 ∨ q % 8 = (p + 2) % 8, Real.log p) <
      ∑ b ∈ Icc 1 (q / 2).sqrt, Λ (q - 2 * b ^ 2)

/-- For q congruent to 5 or 7 modulo eight, only odd powers contribute
to the error. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 65536 ≤ q → (q % 8 = 5 ∨ q % 8 = 7) →
    (∑ p ∈ Nat.primesLE ⌊(q : ℝ) ^ (1 / 3 : ℝ)⌋₊
      with q % 8 = p % 8 ∨ q % 8 = (p + 2) % 8, Real.log p) <
      ∑ b ∈ Icc 1 (q / 2).sqrt, Λ (q - 2 * b ^ 2)

theorem main : H1 → H2 → OMA.R_SternPrime_isSternPrime_iff_R1.H1 := by
  intro h₁ h₂ q hq
  by_cases small : q < 65536
  · exact initial_range small hq
  have large := Nat.le_of_not_lt small
  have odd := hq.1.eq_two_or_odd.resolve_left (by omega)
  exfalso
  have comp (b : ℕ) (hb : b ∈ Icc 1 (q / 2).sqrt) : ¬ (q - 2 * b ^ 2).Prime := by
    intro hp
    have := hp.pos
    exact hq.2 ⟨_, b, hp, (mem_Icc.mp hb).1, by omega⟩
  have upper := proper_power_bound hq.1 (Icc 1 (q / 2).sqrt)
    (fun _ hb ↦ (mem_Icc.mp hb).1) comp
    (fun d ↦ q % 8 = d % 8 ∨ q % 8 = (d + 2) % 8)
    (fun _ _ _ he ↦ allowed_class odd he)
  by_cases hs : q % 8 = 1 ∨ q % 8 = 3
  · rw [if_pos (show q % 8 = 1 % 8 ∨ q % 8 = (1 + 2) % 8 from hs)] at upper
    exact (not_lt_of_ge upper) (h₁ q hq.1 large hs)
  · rw [if_neg (show ¬ (q % 8 = 1 % 8 ∨ q % 8 = (1 + 2) % 8) from hs), zero_add] at upper
    exact (not_lt_of_ge upper) (h₂ q hq.1 large (by omega))

end OMA.R_SternPrime_isSternPrime_iff_R1_H1_R3
