import OMAStatements.S_oeis_a393870
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Proof of OEIS A393870: integrality and oddness of Hanna's functional-iteration series

We prove existence, uniqueness, integrality, and oddness of all positive-index coefficients
of the formal power series `f ∈ ℚ⟦X⟧` satisfying `Tangent f`, `coeff 2 f = 1`, and
`coeff (n + 2) (iterate f (2 ^ n)) = n * 2 ^ n * coeff (n + 1) (iterate f (2 ^ n))` for `n > 0`.

## Strategy
1. **Uniqueness and 2-local denominators (`ℤ[1/2]`):**
   For any tangent series `f, g` agreeing below degree `k ≥ 2`, `coeff k (iterate f m)` differs
   from `coeff k (iterate g m)` by `m * (coeff k f - coeff k g)`. With `m = 2 ^ n`, this uniquely
   determines `coeff (n + 2) f` from lower coefficients, and by induction every `coeff k f` has
   a power-of-2 denominator (`f ∈ ℤ[1/2]⟦X⟧`).
2. **Formal conjugacy to `h(X) = X / (1 - X)`:**
   We construct `φ(X) = X + ∑_{j ≥ 3} c_j X^j ∈ ℚ⟦X⟧` recursively so that
   `f = ψ(h(φ(X)))` (where `ψ = φ⁻¹` and `h(X) = ∑_{k ≥ 1} X^k`) satisfies `Defines f`.
   Specifically, `iterate f m = ψ(h_m(φ(X)))` where `h_m(X) = ∑_{k ≥ 1} m^{k-1} X^k`.
   In degree `n + 2`, the coefficient of `c_{n+1}` in `G_n = ψ(h_{2^n}(φ(X)))` is
   `-(n - 1) * 2^n`, which uniquely determines `c_{n+1}` from `c_3, ..., c_n`.
3. **2-adic valuation bound on `φ`:**
   We prove by strong induction on `j ≥ 3` that `v_2(c_j) ≥ w(j) := (j - 1) - v_2((j - 2)!) ≥ 2`.
   The superadditivity `w(a) + w(b) ≥ W2(a + b - 1)` where `W2(n + 1) = w(n + 1) + v_2(n - 1)`
   compensates exactly for the factor `n - 1` when solving for `c_{n+1}`.
4. **Integrality and oddness:**
   Since `v_2(c_j) ≥ 2 ≥ 1` for `j ≥ 3`, both `φ` and `ψ` lie in `ℤ_{(2)}⟦X⟧` and are congruent
   to `X` modulo `2`. Hence `f = ψ(h(φ(X))) ∈ ℤ_{(2)}⟦X⟧` and `f ≡ h = ∑_{k ≥ 1} X^k (mod 2)`,
   so every `coeff (k + 1) f` is a 2-adic unit. Combining `ℤ[1/2]` and `ℤ_{(2)}×` gives an odd
   integer for every `k`.
-/

namespace OMA.P_oeis_a393870

open PowerSeries OMA.S_oeis_a393870
open scoped PowerSeries

noncomputable section

/-! ### Section 1: Basic PowerSeries and substitution helpers -/

lemma hasSubst_of_const_zero {R : Type*} [CommRing R] {a : R⟦X⟧}
    (ha : constantCoeff a = 0) : HasSubst a :=
  HasSubst.of_constantCoeff_zero' ha

lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {a : R⟦X⟧}
    (ha : constantCoeff a = 0) : ∀ {d k : ℕ}, k < d → coeff k (a ^ d) = 0
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | d + 1, k, hk => by
    rw [pow_succ, coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    by_cases hx2 : x.2 = 0
    · simp [hx2, ha]
    · have hx1 : x.1 < d := by omega
      rw [coeff_pow_eq_zero_of_lt ha hx1, zero_mul]

lemma coeff_pow_self {R : Type*} [CommRing R] {a : R⟦X⟧}
    (ha : constantCoeff a = 0) : ∀ d : ℕ, coeff d (a ^ d) = (coeff 1 a) ^ d
  | 0 => by simp
  | d + 1 => by
    rw [pow_succ, pow_succ, coeff_mul, Finset.sum_eq_single (d, 1)]
    · rw [coeff_pow_self ha d]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx2 : x.2 = 0
      · rw [hx2, coeff_zero_eq_constantCoeff, ha, mul_zero]
      · have hx1 : x.1 < d := by
          rcases x with ⟨x1, x2⟩
          simp only [ne_eq, Prod.mk.injEq, not_and] at hne
          omega
        rw [coeff_pow_eq_zero_of_lt ha hx1, zero_mul]
    · intro h; simp at h

lemma coeff_pow_succ_self {R : Type*} [CommRing R] {a : R⟦X⟧}
    (ha0 : constantCoeff a = 0) (ha1 : coeff 1 a = 1) :
    ∀ d : ℕ, coeff (d + 1) (a ^ d) = (d : R) * coeff 2 a
  | 0 => by simp
  | d + 1 => by
    rw [pow_succ, coeff_mul]
    have hsub : ∀ x ∈ Finset.antidiagonal (d + 2),
        x ≠ (d, 2) ∧ x ≠ (d + 1, 1) → coeff x.1 (a ^ d) * coeff x.2 a = 0 := by
      intro ⟨x1, x2⟩ hx ⟨h1, h2⟩
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx2 : x2 = 0
      · rw [hx2, coeff_zero_eq_constantCoeff, ha0, mul_zero]
      · have hx1 : x1 < d := by
          simp only [ne_eq, Prod.mk.injEq, not_and] at h1 h2
          omega
        rw [coeff_pow_eq_zero_of_lt ha0 hx1, zero_mul]
    have hmem1 : (d, 2) ∈ Finset.antidiagonal (d + 2) := by simp
    have hmem2 : (d + 1, 1) ∈ Finset.antidiagonal (d + 2) := by simp
    have hne : (d, 2) ≠ (d + 1, 1) := by simp
    rw [Finset.sum_eq_add (d, 2) (d + 1, 1) hne hsub
      (fun h => absurd hmem1 h) (fun h => absurd hmem2 h)]
    simp only
    rw [coeff_pow_self ha0 d, ha1, one_pow, one_mul,
        coeff_pow_succ_self ha0 ha1 d, mul_one]
    push_cast
    ring

lemma coeff_subst_eq_sum {R : Type*} [CommRing R] {a : R⟦X⟧}
    (ha : constantCoeff a = 0) (f : R⟦X⟧) (e : ℕ) :
    coeff e (subst a f) = ∑ d ∈ Finset.range (e + 1), coeff d f * coeff e (a ^ d) := by
  rw [coeff_subst' (hasSubst_of_const_zero ha)]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (e + 1))]
  · simp [smul_eq_mul]
  · intro d hd
    simp only [Function.mem_support, smul_eq_mul, ne_eq] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra h
    have hlt : e < d := by omega
    exact hd (by rw [coeff_pow_eq_zero_of_lt ha hlt, mul_zero])

lemma coeff_pow_congr {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    ∀ {e : ℕ}, (∀ j ≤ e, coeff j a = coeff j b) → ∀ d : ℕ, coeff e (a ^ d) = coeff e (b ^ d)
  | _, _, 0 => rfl
  | e, hab, d + 1 => by
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro ⟨x1, x2⟩ hx
    rw [Finset.mem_antidiagonal] at hx
    rw [coeff_pow_congr ha hb (fun j hj => hab j (by omega)) d, hab x2 (by omega)]

lemma coeff_subst_congr {R : Type*} [CommRing R] {a b f g : R⟦X⟧}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) {e : ℕ}
    (hab : ∀ j ≤ e, coeff j a = coeff j b) (hfg : ∀ j ≤ e, coeff j f = coeff j g) :
    coeff e (subst a f) = coeff e (subst b g) := by
  rw [coeff_subst_eq_sum ha, coeff_subst_eq_sum hb]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mem_range] at hd
  rw [hfg d (by omega), coeff_pow_congr ha hb hab d]

lemma coeff_pow_congr_slack {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    ∀ {d k : ℕ}, 1 ≤ d → (∀ j, j + d ≤ k + 1 → coeff j a = coeff j b) →
      coeff k (a ^ d) = coeff k (b ^ d)
  | 0, _, hd, _ => by omega
  | 1, k, _, hab => by simpa using hab k (by omega)
  | d + 2, k, _, hab => by
    rw [pow_succ a (d + 1), pow_succ b (d + 1), coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro ⟨x1, x2⟩ hx
    rw [Finset.mem_antidiagonal] at hx
    by_cases hx1 : x1 < d + 1
    · rw [coeff_pow_eq_zero_of_lt ha hx1, coeff_pow_eq_zero_of_lt hb hx1, zero_mul, zero_mul]
    · by_cases hx2 : x2 = 0
      · simp [hx2, ha, hb]
      · congr 1
        · exact coeff_pow_congr_slack ha hb (by omega) (fun j hj => hab j (by omega))
        · exact hab x2 (by omega)

lemma coeff_pow_pert {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (ha0 : constantCoeff a = 0) (hb0 : constantCoeff b = 0)
    {k : ℕ} (_hk : 2 ≤ k) (hab : ∀ j < k, coeff j a = coeff j b) :
    ∀ d : ℕ,
      coeff k (a ^ d) = coeff k (b ^ d) + (if d = 1 then coeff k a - coeff k b else 0)
  | 0 => by simp
  | 1 => by simp
  | d + 2 => by
    have hslack : ∀ j, j + (d + 2) ≤ k + 1 → coeff j a = coeff j b :=
      fun j hj => hab j (by omega)
    rw [coeff_pow_congr_slack ha0 hb0 (by omega) hslack]
    simp

lemma coeff_pow_pert_succ {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (ha0 : constantCoeff a = 0) (ha1 : coeff 1 a = 1)
    (hb0 : constantCoeff b = 0) (hb1 : coeff 1 b = 1)
    {k : ℕ} (hk : 3 ≤ k) (hab : ∀ j < k, coeff j a = coeff j b) :
    ∀ d : ℕ,
      coeff (k + 1) (a ^ d) = coeff (k + 1) (b ^ d) +
        (if d = 1 then coeff (k + 1) a - coeff (k + 1) b
         else if d = 2 then 2 * (coeff k a - coeff k b)
         else 0)
  | 0 => by simp
  | 1 => by simp
  | 2 => by
    simp only [OfNat.ofNat_ne_one, ↓reduceIte, sq, coeff_mul]
    have hsplit : ∀ f : R⟦X⟧, constantCoeff f = 0 → coeff 1 f = 1 →
        ∑ x ∈ Finset.antidiagonal (k + 1), coeff x.1 f * coeff x.2 f =
          2 * coeff k f +
          ∑ x ∈ (Finset.antidiagonal (k + 1)).filter (fun x => 2 ≤ x.1 ∧ 2 ≤ x.2),
            coeff x.1 f * coeff x.2 f := by
      intro f hf0 hf1
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal (k + 1))
            (fun x => 2 ≤ x.1 ∧ 2 ≤ x.2)]
      rw [add_comm]
      congr 1
      have hsub : ∀ x ∈ (Finset.antidiagonal (k + 1)).filter (fun x => ¬(2 ≤ x.1 ∧ 2 ≤ x.2)),
          x ≠ (1, k) ∧ x ≠ (k, 1) → coeff x.1 f * coeff x.2 f = 0 := by
        intro ⟨x1, x2⟩ hx ⟨h1, h2⟩
        simp only [Finset.mem_filter, Finset.mem_antidiagonal, not_and_or, not_le] at hx
        simp only [ne_eq, Prod.mk.injEq, not_and] at h1 h2
        rcases hx.2 with hlt | hlt
        · have : x1 = 0 := by omega
          rw [this, coeff_zero_eq_constantCoeff, hf0, zero_mul]
        · have : x2 = 0 := by omega
          rw [this, coeff_zero_eq_constantCoeff, hf0, mul_zero]
      have hmem1 : (1, k) ∈ (Finset.antidiagonal (k + 1)).filter (fun x => ¬(2 ≤ x.1 ∧ 2 ≤ x.2)) := by
        rw [Finset.mem_filter, Finset.mem_antidiagonal]; omega
      have hmem2 : (k, 1) ∈ (Finset.antidiagonal (k + 1)).filter (fun x => ¬(2 ≤ x.1 ∧ 2 ≤ x.2)) := by
        rw [Finset.mem_filter, Finset.mem_antidiagonal]; omega
      have hne : (1, k) ≠ (k, 1) := by
        intro h; simp only [Prod.mk.injEq] at h; omega
      rw [Finset.sum_eq_add (1, k) (k, 1) hne hsub
        (fun h => absurd hmem1 h) (fun h => absurd hmem2 h)]
      simp only [hf1, one_mul, mul_one]; ring
    rw [hsplit a ha0 ha1, hsplit b hb0 hb1]
    have hsum :
        ∑ x ∈ (Finset.antidiagonal (k + 1)).filter (fun x => 2 ≤ x.1 ∧ 2 ≤ x.2),
          coeff x.1 a * coeff x.2 a =
        ∑ x ∈ (Finset.antidiagonal (k + 1)).filter (fun x => 2 ≤ x.1 ∧ 2 ≤ x.2),
          coeff x.1 b * coeff x.2 b := by
      apply Finset.sum_congr rfl
      intro ⟨x1, x2⟩ hx
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx
      rw [hab x1 (by omega), hab x2 (by omega)]
    rw [hsum]; ring
  | d + 3 => by
    have hslack : ∀ j, j + (d + 3) ≤ (k + 1) + 1 → coeff j a = coeff j b :=
      fun j hj => hab j (by omega)
    rw [coeff_pow_congr_slack ha0 hb0 (by omega) hslack]
    simp

/-! ### Section 2: Tangent iteration, uniqueness, and `ℤ[1/2]` denominators -/

lemma tangent_iterate {R : Type*} [CommRing R] {f : R⟦X⟧} (hf : Tangent f) :
    ∀ m : ℕ, Tangent (iterate f m)
  | 0 => ⟨by simp [iterate], by simp [iterate]⟩
  | m + 1 => by
    have ihm := tangent_iterate hf m
    refine ⟨?_, ?_⟩
    · simp only [iterate]
      exact constantCoeff_subst_eq_zero hf.1 _ ihm.1
    · simp only [iterate]
      rw [coeff_subst_eq_sum hf.1]
      simp [Finset.sum_range_succ, ihm.1, ihm.2, hf.1, hf.2]

lemma iterate_pert {R : Type*} [CommRing R] {f g : R⟦X⟧}
    (hf : Tangent f) (hg : Tangent g) {k : ℕ} (hk : 2 ≤ k)
    (hfg : ∀ j < k, coeff j f = coeff j g) :
    ∀ m : ℕ,
      (∀ j < k, coeff j (iterate f m) = coeff j (iterate g m)) ∧
      coeff k (iterate f m) = coeff k (iterate g m) + (m : R) * (coeff k f - coeff k g)
  | 0 => ⟨fun _ _ => rfl, by simp [iterate]⟩
  | m + 1 => by
    have ihm := iterate_pert hf hg hk hfg m
    have htf := tangent_iterate hf m
    have htg := tangent_iterate hg m
    refine ⟨?_, ?_⟩
    · intro j hj
      simp only [iterate]
      exact coeff_subst_congr hf.1 hg.1
        (fun i hi => hfg i (by omega))
        (fun i hi => ihm.1 i (by omega))
    · simp only [iterate]
      rw [coeff_subst_eq_sum hf.1, coeff_subst_eq_sum hg.1]
      have hterm : ∀ d ∈ Finset.range (k + 1),
          coeff d (iterate f m) * coeff k (f ^ d) =
          coeff d (iterate g m) * coeff k (g ^ d) +
            (if d = 1 then coeff k f - coeff k g
             else if d = k then (m : R) * (coeff k f - coeff k g)
             else 0) := by
        intro d hd
        rw [Finset.mem_range] at hd
        by_cases hd1 : d = 1
        · subst hd1
          simp [htf.2, htg.2]
        · by_cases hdk : d = k
          · rw [hdk, coeff_pow_self hf.1 k, coeff_pow_self hg.1 k, hf.2, hg.2, one_pow,
                mul_one, mul_one, ihm.2]
            have hkne1 : k ≠ 1 := by omega
            simp [hkne1]
          · have hlt : d < k := by omega
            rw [ihm.1 d hlt, coeff_pow_pert hf.1 hg.1 hk hfg d]
            simp [hd1, hdk]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have h1mem : 1 ∈ Finset.range (k + 1) := by rw [Finset.mem_range]; omega
      have hkmem : k ∈ Finset.range (k + 1) := by rw [Finset.mem_range]; omega
      have h1nek : (1 : ℕ) ≠ k := by omega
      have hsum2 : ∑ d ∈ Finset.range (k + 1),
          (if d = 1 then coeff k f - coeff k g
           else if d = k then (m : R) * (coeff k f - coeff k g)
           else 0) =
          (coeff k f - coeff k g) + (m : R) * (coeff k f - coeff k g) := by
        rw [Finset.sum_eq_add 1 k h1nek
          (fun d _ ⟨hd1, hdk⟩ => by simp [hd1, hdk])
          (fun h => absurd h1mem h) (fun h => absurd hkmem h)]
        simp [h1nek.symm]
      rw [hsum2]
      push_cast
      ring

lemma defines_unique {f g : ℚ⟦X⟧} (hf : Defines f) (hg : Defines g) : f = g := by
  ext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => rw [coeff_zero_eq_constantCoeff, hf.1.1, hg.1.1]
    | 1 => rw [hf.1.2, hg.1.2]
    | 2 => rw [hf.2.1, hg.2.1]
    | n + 3 =>
      have hpert := iterate_pert hf.1 hg.1 (k := n + 3) (by omega) ih (2 ^ (n + 1))
      have heq1 : coeff (n + 2) (iterate f (2 ^ (n + 1))) =
          coeff (n + 2) (iterate g (2 ^ (n + 1))) := hpert.1 (n + 2) (by omega)
      have hdef_f := hf.2.2 (n + 1) (by omega)
      have hdef_g := hg.2.2 (n + 1) (by omega)
      have hdiff : ((2 ^ (n + 1) : ℕ) : ℚ) * (coeff (n + 3) f - coeff (n + 3) g) = 0 := by
        have := hpert.2
        rw [hdef_f, hdef_g, heq1] at this
        linarith
      have h2ne : ((2 ^ (n + 1) : ℕ) : ℚ) ≠ 0 := by positivity
      have := (mul_eq_zero.mp hdiff).resolve_left h2ne
      linarith

/-- A rational number lies in `ℤ[1/2]`, i.e. has a power-of-2 denominator. -/
def IsDyadic (q : ℚ) : Prop :=
  ∃ (m : ℕ) (z : ℤ), q * (2 : ℚ) ^ m = (z : ℚ)

lemma isDyadic_zero : IsDyadic 0 := ⟨0, 0, by simp⟩
lemma isDyadic_one : IsDyadic 1 := ⟨0, 1, by simp⟩
lemma isDyadic_natCast (n : ℕ) : IsDyadic (n : ℚ) := ⟨0, n, by simp⟩

lemma isDyadic_add {p q : ℚ} (hp : IsDyadic p) (hq : IsDyadic q) : IsDyadic (p + q) := by
  rcases hp with ⟨m1, z1, h1⟩
  rcases hq with ⟨m2, z2, h2⟩
  refine ⟨m1 + m2, z1 * 2 ^ m2 + z2 * 2 ^ m1, ?_⟩
  push_cast
  calc (p + q) * (2 : ℚ) ^ (m1 + m2)
      = (p * 2 ^ m1) * 2 ^ m2 + (q * 2 ^ m2) * 2 ^ m1 := by rw [pow_add]; ring
    _ = (z1 : ℚ) * 2 ^ m2 + (z2 : ℚ) * 2 ^ m1 := by rw [h1, h2]

lemma isDyadic_sub {p q : ℚ} (hp : IsDyadic p) (hq : IsDyadic q) : IsDyadic (p - q) := by
  rcases hp with ⟨m1, z1, h1⟩
  rcases hq with ⟨m2, z2, h2⟩
  refine ⟨m1 + m2, z1 * 2 ^ m2 - z2 * 2 ^ m1, ?_⟩
  push_cast
  calc (p - q) * (2 : ℚ) ^ (m1 + m2)
      = (p * 2 ^ m1) * 2 ^ m2 - (q * 2 ^ m2) * 2 ^ m1 := by rw [pow_add]; ring
    _ = (z1 : ℚ) * 2 ^ m2 - (z2 : ℚ) * 2 ^ m1 := by rw [h1, h2]

lemma isDyadic_mul {p q : ℚ} (hp : IsDyadic p) (hq : IsDyadic q) : IsDyadic (p * q) := by
  rcases hp with ⟨m1, z1, h1⟩
  rcases hq with ⟨m2, z2, h2⟩
  refine ⟨m1 + m2, z1 * z2, ?_⟩
  push_cast
  calc (p * q) * (2 : ℚ) ^ (m1 + m2)
      = (p * 2 ^ m1) * (q * 2 ^ m2) := by rw [pow_add]; ring
    _ = (z1 : ℚ) * (z2 : ℚ) := by rw [h1, h2]

lemma isDyadic_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsDyadic (f i)) : IsDyadic (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [isDyadic_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isDyadic_add (hf a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma isDyadic_div_pow_two {q : ℚ} (k : ℕ) (hq : IsDyadic q) : IsDyadic (q / (2 : ℚ) ^ k) := by
  rcases hq with ⟨m, z, h⟩
  refine ⟨m + k, z, ?_⟩
  have h2 : (2 : ℚ) ^ k ≠ 0 := by positivity
  rw [pow_add, ← mul_assoc, div_mul_eq_mul_div, div_mul_cancel₀ _ h2, h]

lemma isDyadic_coeff_pow {a : ℚ⟦X⟧} (ha : ∀ j, IsDyadic (coeff j a)) :
    ∀ d j, IsDyadic (coeff j (a ^ d))
  | 0, j => by
    rw [pow_zero, coeff_one]
    split_ifs <;> [exact isDyadic_one; exact isDyadic_zero]
  | d + 1, j => by
    rw [pow_succ, coeff_mul]
    exact isDyadic_sum _ _ fun x _ => isDyadic_mul (isDyadic_coeff_pow ha d x.1) (ha x.2)

lemma isDyadic_coeff_subst {a f : ℚ⟦X⟧} (ha0 : constantCoeff a = 0)
    (ha : ∀ j, IsDyadic (coeff j a)) (hf : ∀ j, IsDyadic (coeff j f)) (e : ℕ) :
    IsDyadic (coeff e (subst a f)) := by
  rw [coeff_subst_eq_sum ha0]
  exact isDyadic_sum _ _ fun d _ => isDyadic_mul (hf d) (isDyadic_coeff_pow ha d e)

lemma isDyadic_coeff_iterate {f : ℚ⟦X⟧} (hf0 : constantCoeff f = 0)
    (hf : ∀ j, IsDyadic (coeff j f)) : ∀ m e, IsDyadic (coeff e (iterate f m))
  | 0, e => by
    simp only [iterate, coeff_X]
    split_ifs <;> [exact isDyadic_one; exact isDyadic_zero]
  | m + 1, e => isDyadic_coeff_subst hf0 hf (isDyadic_coeff_iterate hf0 hf m) e

lemma defines_isDyadic {f : ℚ⟦X⟧} (hf : Defines f) : ∀ k, IsDyadic (coeff k f) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => rw [coeff_zero_eq_constantCoeff, hf.1.1]; exact isDyadic_zero
    | 1 => rw [hf.1.2]; exact isDyadic_one
    | 2 => rw [hf.2.1]; exact isDyadic_one
    | n + 3 =>
      let g : ℚ⟦X⟧ := mk (fun j => if j < n + 3 then coeff j f else 0)
      have hg_coeff : ∀ j, coeff j g = if j < n + 3 then coeff j f else 0 :=
        fun j => coeff_mk j _
      have hg_tan : Tangent g := by
        refine ⟨?_, ?_⟩
        · rw [← coeff_zero_eq_constantCoeff, hg_coeff 0]
          simp [hf.1.1]
        · rw [hg_coeff 1]; simp [hf.1.2]
      have hg_dy : ∀ j, IsDyadic (coeff j g) := by
        intro j
        rw [hg_coeff j]
        split_ifs with h
        · exact ih j h
        · exact isDyadic_zero
      have hfg : ∀ j < n + 3, coeff j f = coeff j g := by
        intro j hj; rw [hg_coeff j, if_pos hj]
      have hpert := iterate_pert hf.1 hg_tan (k := n + 3) (by omega) hfg (2 ^ (n + 1))
      have hgn3 : coeff (n + 3) g = 0 := by rw [hg_coeff]; simp
      have hdef := hf.2.2 (n + 1) (by omega)
      have heq1 : coeff (n + 2) (iterate f (2 ^ (n + 1))) =
          coeff (n + 2) (iterate g (2 ^ (n + 1))) := hpert.1 (n + 2) (by omega)
      have hsol : coeff (n + 3) f =
          (((n + 1 : ℕ) : ℚ) * (2 : ℚ) ^ (n + 1) * coeff (n + 2) (iterate g (2 ^ (n + 1))) -
            coeff (n + 3) (iterate g (2 ^ (n + 1)))) / (2 : ℚ) ^ (n + 1) := by
        have h2 : (2 : ℚ) ^ (n + 1) ≠ 0 := by positivity
        have h := hpert.2
        rw [hdef, heq1, hgn3, sub_zero] at h
        push_cast at h ⊢
        field_simp [h2]
        linarith
      rw [hsol]
      apply isDyadic_div_pow_two
      apply isDyadic_sub
      · apply isDyadic_mul
        · exact isDyadic_mul (isDyadic_natCast (n + 1)) (by
            simpa using isDyadic_natCast (2 ^ (n + 1)))
        · exact isDyadic_coeff_iterate hg_tan.1 hg_dy _ _
      · exact isDyadic_coeff_iterate hg_tan.1 hg_dy _ _

/-! ### Section 3: 2-adic valuation predicate `v2Ge` on `ℚ` and weight function `w` -/

/-- `v2Ge m q` means `q ∈ 2^m * ℤ_{(2)}`. -/
def v2Ge (m : ℕ) (q : ℚ) : Prop :=
  ∃ a b : ℤ, Odd b ∧ q * (b : ℚ) = (2 : ℚ) ^ m * (a : ℚ)

lemma v2Ge_zero (m : ℕ) : v2Ge m 0 := ⟨0, 1, odd_one, by simp⟩

lemma v2Ge_one : v2Ge 0 1 := ⟨1, 1, odd_one, by simp⟩

lemma v2Ge_natCast (k : ℕ) : v2Ge 0 (k : ℚ) := ⟨k, 1, odd_one, by simp⟩

lemma v2Ge_pow_two (m : ℕ) : v2Ge m ((2 : ℚ) ^ m) := ⟨1, 1, odd_one, by simp⟩

lemma v2Ge_of_le {m1 m2 : ℕ} (h : m1 ≤ m2) {q : ℚ} (hq : v2Ge m2 q) : v2Ge m1 q := by
  rcases hq with ⟨a, b, hb, eq⟩
  refine ⟨2 ^ (m2 - m1) * a, b, hb, ?_⟩
  rw [eq]
  push_cast
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h]

lemma v2Ge_neg {m : ℕ} {q : ℚ} (hq : v2Ge m q) : v2Ge m (-q) := by
  rcases hq with ⟨a, b, hb, eq⟩
  refine ⟨-a, b, hb, ?_⟩
  push_cast; linarith

lemma v2Ge_add {m : ℕ} {p q : ℚ} (hp : v2Ge m p) (hq : v2Ge m q) : v2Ge m (p + q) := by
  rcases hp with ⟨a1, b1, hb1, eq1⟩
  rcases hq with ⟨a2, b2, hb2, eq2⟩
  refine ⟨a1 * b2 + a2 * b1, b1 * b2, hb1.mul hb2, ?_⟩
  push_cast
  calc (p + q) * ((b1 : ℚ) * b2)
      = (p * b1) * b2 + (q * b2) * b1 := by ring
    _ = (2 : ℚ) ^ m * a1 * b2 + (2 : ℚ) ^ m * a2 * b1 := by rw [eq1, eq2]
    _ = (2 : ℚ) ^ m * (a1 * b2 + a2 * b1) := by ring

lemma v2Ge_sub {m : ℕ} {p q : ℚ} (hp : v2Ge m p) (hq : v2Ge m q) : v2Ge m (p - q) := by
  rw [sub_eq_add_neg]; exact v2Ge_add hp (v2Ge_neg hq)

lemma v2Ge_sum {ι : Type*} (s : Finset ι) {m : ℕ} (f : ι → ℚ)
    (hf : ∀ i ∈ s, v2Ge m (f i)) : v2Ge m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [v2Ge_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact v2Ge_add (hf a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma v2Ge_mul {m1 m2 : ℕ} {p q : ℚ} (hp : v2Ge m1 p) (hq : v2Ge m2 q) :
    v2Ge (m1 + m2) (p * q) := by
  rcases hp with ⟨a1, b1, hb1, eq1⟩
  rcases hq with ⟨a2, b2, hb2, eq2⟩
  refine ⟨a1 * a2, b1 * b2, hb1.mul hb2, ?_⟩
  push_cast
  calc (p * q) * ((b1 : ℚ) * b2)
      = (p * b1) * (q * b2) := by ring
    _ = ((2 : ℚ) ^ m1 * a1) * ((2 : ℚ) ^ m2 * a2) := by rw [eq1, eq2]
    _ = (2 : ℚ) ^ (m1 + m2) * (a1 * a2) := by rw [pow_add]; ring

lemma v2Ge_div_pow_two {m k : ℕ} {q : ℚ} (hq : v2Ge (m + k) q) :
    v2Ge m (q / (2 : ℚ) ^ k) := by
  rcases hq with ⟨a, b, hb, eq⟩
  refine ⟨a, b, hb, ?_⟩
  have h2 : (2 : ℚ) ^ k ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq, pow_add, mul_right_comm, mul_div_cancel_right₀ _ h2]

lemma v2Ge_div_nat {n : ℕ} (hn : n ≠ 0) {m : ℕ} {q : ℚ}
    (hq : v2Ge (m + padicValNat 2 n) q) : v2Ge m (q / (n : ℚ)) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set v := padicValNat 2 n
  have hdvd : 2 ^ v ∣ n := pow_padicValNat_dvd
  obtain ⟨u, hu⟩ := hdvd
  have hu_odd : Odd (u : ℤ) := by
    have hnot : ¬ (2 ∣ u) := by
      intro h2u
      have h2pow : 2 ^ (v + 1) ∣ n := by
        rw [hu, pow_succ]
        exact mul_dvd_mul_left (2 ^ v) h2u
      have hle := (padicValNat_dvd_iff_le hn).mp h2pow
      omega
    rw [Int.odd_iff]
    have : u % 2 = 1 := by omega
    omega
  rcases hq with ⟨a, b, hb, eq⟩
  refine ⟨a, b * (u : ℤ), hb.mul hu_odd, ?_⟩
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h2v : (2 : ℚ) ^ v ≠ 0 := by positivity
  have huq : (n : ℚ) = (2 : ℚ) ^ v * (u : ℚ) := by exact_mod_cast hu
  have hu0 : (u : ℚ) ≠ 0 := by
    intro h; rw [h, mul_zero] at huq; exact hn0 huq
  push_cast
  calc (q / (n : ℚ)) * ((b : ℚ) * (u : ℚ))
      = (q * b) * u / ((2 : ℚ) ^ v * u) := by rw [huq]; ring
    _ = ((2 : ℚ) ^ (m + v) * a) * u / ((2 : ℚ) ^ v * u) := by rw [eq]
    _ = (2 : ℚ) ^ m * a := by
        rw [pow_add]
        field_simp [h2v, hu0]

lemma v2Ge_coeff_mul {m1 m2 : ℕ} {a b : ℚ⟦X⟧}
    (ha : ∀ j, v2Ge m1 (coeff j a)) (hb : ∀ j, v2Ge m2 (coeff j b)) (k : ℕ) :
    v2Ge (m1 + m2) (coeff k (a * b)) := by
  rw [coeff_mul]
  exact v2Ge_sum _ _ fun x _ => v2Ge_mul (ha x.1) (hb x.2)

lemma v2Ge_zero_coeff_pow {a : ℚ⟦X⟧} (ha : ∀ j, v2Ge 0 (coeff j a)) :
    ∀ d k, v2Ge 0 (coeff k (a ^ d))
  | 0, k => by
    rw [pow_zero, coeff_one]
    split_ifs <;> [exact v2Ge_one; exact v2Ge_zero 0]
  | d + 1, k => by
    rw [pow_succ]
    simpa using v2Ge_coeff_mul (v2Ge_zero_coeff_pow ha d) ha k

lemma v2Ge_zero_coeff_subst {a f : ℚ⟦X⟧} (ha0 : constantCoeff a = 0)
    (ha : ∀ j, v2Ge 0 (coeff j a)) (hf : ∀ j, v2Ge 0 (coeff j f)) (e : ℕ) :
    v2Ge 0 (coeff e (subst a f)) := by
  rw [coeff_subst_eq_sum ha0]
  exact v2Ge_sum _ _ fun d _ => by simpa using v2Ge_mul (hf d) (v2Ge_zero_coeff_pow ha d e)

lemma odd_int_of_dyadic_and_v2Ge_sub_one {q : ℚ} (hdy : IsDyadic q) (hv : v2Ge 1 (q - 1)) :
    ∃ z : ℤ, Odd z ∧ q = (z : ℚ) := by
  rcases hdy with ⟨m, z, hz⟩
  rcases hv with ⟨a, b, hb, hab⟩
  have hqb : q * (b : ℚ) = ((2 * a + b : ℤ) : ℚ) := by
    push_cast; linarith
  have hzb_q : ((z * b : ℤ) : ℚ) = (((2 * a + b) * (2 : ℤ) ^ m : ℤ) : ℚ) := by
    push_cast
    calc (z : ℚ) * b = (q * 2 ^ m) * b := by rw [hz]
      _ = (q * b) * 2 ^ m := by ring
      _ = ((2 * a + b : ℤ) : ℚ) * 2 ^ m := by rw [hqb]
      _ = (2 * (a : ℚ) + b) * 2 ^ m := by push_cast; ring
  have hzb : z * b = (2 * a + b) * (2 : ℤ) ^ m := Int.cast_injective hzb_q
  have hdvd : (2 : ℤ) ^ m ∣ z := by
    have haux : ∀ k : ℕ, ∀ x : ℤ, (2 : ℤ) ^ k ∣ x * b → (2 : ℤ) ^ k ∣ x := by
      intro k
      induction k with
      | zero => intro x _; simp
      | succ k ih =>
        intro x hx
        have h2 : (2 : ℤ) ∣ x * b := dvd_trans ⟨(2 : ℤ) ^ k, by rw [pow_succ']⟩ hx
        have h2x : (2 : ℤ) ∣ x := by
          have hev : Even (x * b) := even_iff_two_dvd.mpr h2
          rcases Int.even_mul.mp hev with hx' | hb'
          · exact even_iff_two_dvd.mp hx'
          · exact absurd hb' (Int.not_even_iff_odd.mpr hb)
        obtain ⟨x', rfl⟩ := h2x
        have hkx : (2 : ℤ) ^ k ∣ x' * b := by
          rcases hx with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          rw [pow_succ'] at hc
          linarith
        obtain ⟨y, rfl⟩ := ih x' hkx
        exact ⟨y, by rw [pow_succ']; ring⟩
    exact haux m z ⟨2 * a + b, by linarith⟩
  obtain ⟨u, rfl⟩ := hdvd
  have hqu : q = (u : ℚ) := by
    have h2m : (2 : ℚ) ^ m ≠ 0 := by positivity
    have : q * (2 : ℚ) ^ m = (u : ℚ) * (2 : ℚ) ^ m := by
      rw [hz]; push_cast; ring
    exact mul_right_cancel₀ h2m this
  have hub : u * b = 2 * a + b := by
    have h2m : (2 : ℤ) ^ m ≠ 0 := by positivity
    have : (2 : ℤ) ^ m * (u * b) = (2 : ℤ) ^ m * (2 * a + b) := by linarith
    exact mul_left_cancel₀ h2m this
  have hu_odd : Odd u := by
    have hodd_prod : Odd (u * b) := by
      rw [hub]
      rcases hb with ⟨k, rfl⟩
      exact ⟨a + k, by ring⟩
    exact (Int.odd_mul.mp hodd_prod).1
  exact ⟨u, hu_odd, hqu⟩

/-- Weight function `w j = (j - 1) - v_2((j - 2)!)` for `j ≥ 3`. -/
def w (j : ℕ) : ℕ := (j - 1) - padicValNat 2 (Nat.factorial (j - 2))

/-- Enhanced weight `W2 k = (k - 1) - v_2((k - 3)!)` for `k ≥ 3`. -/
def W2 (k : ℕ) : ℕ := (k - 1) - padicValNat 2 (Nat.factorial (k - 3))

lemma padicValNat_two_factorial_lt {m : ℕ} (hm : 0 < m) :
    padicValNat 2 (Nat.factorial m) < m := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact padicValNat_factorial_lt_of_ne_zero 2 (Nat.pos_iff_ne_zero.mp hm)

lemma padicValNat_two_factorial_le (m : ℕ) :
    padicValNat 2 (Nat.factorial m) ≤ m := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact padicValNat_factorial_le 2 m

lemma w_ge_two {j : ℕ} (hj : 3 ≤ j) : 2 ≤ w j := by
  unfold w
  have h := padicValNat_two_factorial_lt (m := j - 2) (by omega)
  omega

lemma w_le_W2 (k : ℕ) : w k ≤ W2 k := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold w W2
  have hdvd : Nat.factorial (k - 3) ∣ Nat.factorial (k - 2) :=
    Nat.factorial_dvd_factorial (by omega)
  have hle : padicValNat 2 (Nat.factorial (k - 3)) ≤ padicValNat 2 (Nat.factorial (k - 2)) :=
    (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp
      (dvd_trans pow_padicValNat_dvd hdvd)
  omega

lemma W2_le_pred (n : ℕ) : W2 (n + 1) ≤ n := by
  unfold W2; omega

lemma W2_eq_w_add_padicValNat {n : ℕ} (hn : 2 ≤ n) :
    W2 (n + 1) = w (n + 1) + padicValNat 2 (n - 1) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold W2 w
  have hfac : Nat.factorial (n - 1) = (n - 1) * Nat.factorial (n - 2) := by
    have : n - 1 = (n - 2) + 1 := by omega
    rw [this, Nat.factorial_succ]
  have hv : padicValNat 2 (Nat.factorial (n - 1)) =
      padicValNat 2 (n - 1) + padicValNat 2 (Nat.factorial (n - 2)) := by
    rw [hfac, padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
  have hlt : padicValNat 2 (Nat.factorial (n - 1)) < n - 1 :=
    padicValNat_two_factorial_lt (by omega)
  have heq1 : n + 1 - 1 = n := by omega
  have heq2 : n + 1 - 2 = n - 1 := by omega
  have heq3 : n + 1 - 3 = n - 2 := by omega
  rw [heq1, heq2, heq3, hv]
  omega

lemma w_add_w_ge_W2 {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    W2 (a + b - 1) ≤ w a + w b := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold W2 w
  have h1 := padicValNat_two_factorial_lt (m := a - 2) (by omega)
  have h2 := padicValNat_two_factorial_lt (m := b - 2) (by omega)
  have hdvd : Nat.factorial (a - 2) * Nat.factorial (b - 2) ∣
      Nat.factorial ((a - 2) + (b - 2)) :=
    Nat.factorial_mul_factorial_dvd_factorial_add (a - 2) (b - 2)
  have hadd : (a - 2) + (b - 2) = a + b - 1 - 3 := by omega
  rw [hadd] at hdvd
  have hle : padicValNat 2 (Nat.factorial (a - 2)) + padicValNat 2 (Nat.factorial (b - 2)) ≤
      padicValNat 2 (Nat.factorial (a + b - 1 - 3)) := by
    rw [← padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
    exact (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp
      (dvd_trans pow_padicValNat_dvd hdvd)
  omega

/-! ### Section 4: The model series `h_r(X) = X / (1 - r X)` -/

/-- `hSeries r = ∑_{k ≥ 1} r^{k-1} X^k = X / (1 - r X)`. -/
def hSeries (r : ℚ) : ℚ⟦X⟧ :=
  mk (fun k => if k = 0 then 0 else r ^ (k - 1))

lemma coeff_hSeries (r : ℚ) (k : ℕ) :
    coeff k (hSeries r) = if k = 0 then 0 else r ^ (k - 1) :=
  coeff_mk k _

lemma constantCoeff_hSeries (r : ℚ) : constantCoeff (hSeries r) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_hSeries]; simp

lemma coeff_one_hSeries (r : ℚ) : coeff 1 (hSeries r) = 1 := by
  rw [coeff_hSeries]; simp

lemma coeff_two_hSeries (r : ℚ) : coeff 2 (hSeries r) = r := by
  rw [coeff_hSeries]; simp

lemma one_sub_CX_mul_hSeries (r : ℚ) : (1 - C r * X) * hSeries r = X := by
  ext k
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul]
  cases k with
  | zero => simp [coeff_hSeries]
  | succ k =>
    rw [coeff_succ_X_mul, coeff_hSeries, coeff_hSeries, coeff_X]
    cases k with
    | zero => simp
    | succ k =>
      have hne1 : k + 1 + 1 ≠ 1 := by omega
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hne1]
      rw [pow_succ']
      ring

lemma cancel_one_sub_CX (r : ℚ) {A B : ℚ⟦X⟧}
    (h : (1 - C r * X) * A = (1 - C r * X) * B) : A = B := by
  ext k
  induction k with
  | zero =>
    have h0 := congrArg (coeff 0) h
    simpa [sub_mul, mul_assoc] using h0
  | succ k ih =>
    have hk := congrArg (coeff (k + 1)) h
    rw [sub_mul, one_mul, sub_mul, one_mul, map_sub, map_sub,
        mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul,
        coeff_succ_X_mul, coeff_succ_X_mul, ih] at hk
    linarith

lemma subst_hSeries (a b : ℚ) : subst (hSeries a) (hSeries b) = hSeries (a + b) := by
  have ha : HasSubst (hSeries a) := hasSubst_of_const_zero (constantCoeff_hSeries a)
  have h1 : subst (hSeries a) ((1 - C b * X) * hSeries b) = subst (hSeries a) X :=
    congrArg (subst (hSeries a)) (one_sub_CX_mul_hSeries b)
  rw [subst_mul ha, subst_sub ha, subst_mul ha, subst_X ha,
      show (1 : ℚ⟦X⟧) = C 1 from rfl, subst_C, subst_C] at h1
  have h2 : (1 - C a * X) * ((1 - C b * hSeries a) * subst (hSeries a) (hSeries b)) =
      (1 - C a * X) * hSeries a := congrArg ((1 - C a * X) * ·) h1
  rw [one_sub_CX_mul_hSeries a, ← mul_assoc] at h2
  have h3 : (1 - C a * X) * (1 - C b * hSeries a) = 1 - C (a + b) * X := by
    calc (1 - C a * X) * (1 - C b * hSeries a)
        = (1 - C a * X) - C b * ((1 - C a * X) * hSeries a) := by ring
      _ = (1 - C a * X) - C b * X := by rw [one_sub_CX_mul_hSeries a]
      _ = 1 - C (a + b) * X := by rw [map_add]; ring
  rw [h3] at h2
  exact cancel_one_sub_CX (a + b) (h2.trans (one_sub_CX_mul_hSeries (a + b)).symm)

lemma iterate_hSeries_one : ∀ m : ℕ, iterate (hSeries 1) m = hSeries (m : ℚ)
  | 0 => by
    ext k
    simp only [iterate, coeff_X, coeff_hSeries]
    cases k with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ k => simp
  | m + 1 => by
    simp only [iterate, iterate_hSeries_one m, subst_hSeries]
    congr 1
    push_cast
    ring

/-! ### Section 5: Compositional inverse, conjugacy perturbation, and 2-adic valuation induction -/

def invSeries (P : ℚ⟦X⟧) (h1 : coeff 1 P = 1) : ℚ⟦X⟧ :=
  substInvOfIsUnit P (by rw [h1]; exact isUnit_one)

lemma constantCoeff_invSeries (P : ℚ⟦X⟧) (h1 : coeff 1 P = 1) :
    constantCoeff (invSeries P h1) = 0 :=
  constantCoeff_substInvOfIsUnit P _

lemma coeff_one_invSeries (P : ℚ⟦X⟧) (h1 : coeff 1 P = 1) :
    coeff 1 (invSeries P h1) = 1 := by
  unfold invSeries
  rw [coeff_one_substInvOfIsUnit]
  have : (by rw [h1]; exact isUnit_one : IsUnit (coeff 1 P)).unit = 1 := by
    ext; exact h1
  rw [this, inv_one, Units.val_one]

lemma subst_invSeries_left (P : ℚ⟦X⟧) (h0 : constantCoeff P = 0) (h1 : coeff 1 P = 1) :
    subst P (invSeries P h1) = X :=
  subst_substInvOfIsUnit_left P h0 _

lemma subst_invSeries_right (P : ℚ⟦X⟧) (h0 : constantCoeff P = 0) (h1 : coeff 1 P = 1) :
    subst (invSeries P h1) P = X :=
  subst_substInvOfIsUnit_right P h0 _

lemma coeff_two_invSeries (P : ℚ⟦X⟧) (h0 : constantCoeff P = 0) (h1 : coeff 1 P = 1)
    (h2 : coeff 2 P = 0) : coeff 2 (invSeries P h1) = 0 := by
  have h := congrArg (coeff 2) (subst_invSeries_left P h0 h1)
  rw [coeff_subst_eq_sum h0, coeff_X] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, coeff_one, coeff_zero_eq_constantCoeff, constantCoeff_invSeries,
    coeff_one_invSeries, h0, h1, h2, coeff_pow_self h0 2, one_pow, mul_one, zero_mul,
    one_mul, add_zero, OfNat.ofNat_ne_one, ↓reduceIte] at h
  exact h

/-- Conjugated iteration: `iterate (ψ ∘ h_1 ∘ φ) m = ψ ∘ h_m ∘ φ`. -/
lemma iterate_conj_hSeries (φ : ℚ⟦X⟧) (h0 : constantCoeff φ = 0) (h1 : coeff 1 φ = 1) :
    ∀ m : ℕ,
      iterate (subst (subst φ (hSeries 1)) (invSeries φ h1)) m =
      subst (subst φ (hSeries (m : ℚ))) (invSeries φ h1)
  | 0 => by
    simp only [iterate, Nat.cast_zero]
    have h0_eq : hSeries 0 = X := by
      ext k; simp only [coeff_hSeries, coeff_X]
      cases k with
      | zero => simp
      | succ k => cases k with | zero => simp | succ k => simp
    rw [h0_eq, subst_X (hasSubst_of_const_zero h0), subst_invSeries_left φ h0 h1]
  | m + 1 => by
    simp only [iterate, iterate_conj_hSeries φ h0 h1 m]
    set ψ := invSeries φ h1
    have hφ : HasSubst φ := hasSubst_of_const_zero h0
    have hψ0 : constantCoeff ψ = 0 := constantCoeff_invSeries φ h1
    have hψ : HasSubst ψ := hasSubst_of_const_zero hψ0
    have h1_0 : constantCoeff (subst φ (hSeries 1)) = 0 :=
      constantCoeff_subst_eq_zero h0 _ (constantCoeff_hSeries 1)
    have h1_s : HasSubst (subst φ (hSeries 1)) := hasSubst_of_const_zero h1_0
    have hm_0 : constantCoeff (subst φ (hSeries (m : ℚ))) = 0 :=
      constantCoeff_subst_eq_zero h0 _ (constantCoeff_hSeries _)
    have hm_s : HasSubst (subst φ (hSeries (m : ℚ))) := hasSubst_of_const_zero hm_0
    have hf0 : constantCoeff (subst (subst φ (hSeries 1)) ψ) = 0 :=
      constantCoeff_subst_eq_zero h1_0 _ hψ0
    have hf_s : HasSubst (subst (subst φ (hSeries 1)) ψ) := hasSubst_of_const_zero hf0
    rw [subst_comp_subst_apply hm_s hf_s ψ]
    congr 1
    rw [subst_comp_subst_apply hφ hf_s (hSeries (m : ℚ))]
    rw [← subst_comp_subst_apply hψ h1_s φ, subst_invSeries_right φ h0 h1, subst_X h1_s]
    rw [← subst_comp_subst_apply (hasSubst_of_const_zero (constantCoeff_hSeries 1)) hφ,
        subst_hSeries]
    congr 2
    push_cast
    ring

/-- Perturbation of `invSeries`: if `φ, φ0` agree up to degree `n ≥ 2` and have `coeff 2 = 0`,
then `ψ = invSeries φ` and `ψ0 = invSeries φ0` satisfy:
- `coeff j ψ = coeff j ψ0` for `j ≤ n`
- `coeff (n + 1) ψ = coeff (n + 1) ψ0 - (coeff (n + 1) φ - coeff (n + 1) φ0)`
- `coeff (n + 2) ψ = coeff (n + 2) ψ0 - (coeff (n + 2) φ - coeff (n + 2) φ0)`. -/
lemma invSeries_pert {φ φ0 : ℚ⟦X⟧}
    (hφ0 : constantCoeff φ = 0) (hφ1 : coeff 1 φ = 1) (hφ2 : coeff 2 φ = 0)
    (h00 : constantCoeff φ0 = 0) (h01 : coeff 1 φ0 = 1) (h02 : coeff 2 φ0 = 0)
    {n : ℕ} (hn : 2 ≤ n) (heq : ∀ j ≤ n, coeff j φ = coeff j φ0) :
    (∀ j ≤ n, coeff j (invSeries φ hφ1) = coeff j (invSeries φ0 h01)) ∧
    coeff (n + 1) (invSeries φ hφ1) =
      coeff (n + 1) (invSeries φ0 h01) - (coeff (n + 1) φ - coeff (n + 1) φ0) ∧
    coeff (n + 2) (invSeries φ hφ1) =
      coeff (n + 2) (invSeries φ0 h01) - (coeff (n + 2) φ - coeff (n + 2) φ0) := by
  set ψ := invSeries φ hφ1
  set ψ0 := invSeries φ0 h01
  have hψ0 : constantCoeff ψ = 0 := constantCoeff_invSeries φ hφ1
  have hψ1 : coeff 1 ψ = 1 := coeff_one_invSeries φ hφ1
  have hψ2 : coeff 2 ψ = 0 := coeff_two_invSeries φ hφ0 hφ1 hφ2
  have hψ0_0 : constantCoeff ψ0 = 0 := constantCoeff_invSeries φ0 h01
  have hψ0_1 : coeff 1 ψ0 = 1 := coeff_one_invSeries φ0 h01
  have hψ0_2 : coeff 2 ψ0 = 0 := coeff_two_invSeries φ0 h00 h01 h02
  have hle : ∀ j ≤ n, coeff j ψ = coeff j ψ0 := by
    intro j hj
    induction j using Nat.strong_induction_on with
    | h j ih =>
      match j with
      | 0 => rw [coeff_zero_eq_constantCoeff, hψ0, hψ0_0]
      | 1 => rw [hψ1, hψ0_1]
      | j + 2 =>
        have hL := congrArg (coeff (j + 2)) (subst_invSeries_left φ hφ0 hφ1)
        have hR := congrArg (coeff (j + 2)) (subst_invSeries_left φ0 h00 h01)
        rw [coeff_subst_eq_sum hφ0, Finset.sum_range_succ, coeff_pow_self hφ0, hφ1, one_pow,
            mul_one] at hL
        rw [coeff_subst_eq_sum h00, Finset.sum_range_succ, coeff_pow_self h00, h01, one_pow,
            mul_one] at hR
        have hsum : ∑ d ∈ Finset.range (j + 2), coeff d ψ * coeff (j + 2) (φ ^ d) =
            ∑ d ∈ Finset.range (j + 2), coeff d ψ0 * coeff (j + 2) (φ0 ^ d) := by
          apply Finset.sum_congr rfl
          intro d hd
          rw [Finset.mem_range] at hd
          rw [ih d hd (by omega), coeff_pow_congr hφ0 h00 (fun i hi => heq i (by omega)) d]
        linarith
  have hn1 : coeff (n + 1) ψ = coeff (n + 1) ψ0 - (coeff (n + 1) φ - coeff (n + 1) φ0) := by
    have hL := congrArg (coeff (n + 1)) (subst_invSeries_left φ hφ0 hφ1)
    have hR := congrArg (coeff (n + 1)) (subst_invSeries_left φ0 h00 h01)
    rw [coeff_subst_eq_sum hφ0, Finset.sum_range_succ, coeff_pow_self hφ0, hφ1, one_pow,
        mul_one] at hL
    rw [coeff_subst_eq_sum h00, Finset.sum_range_succ, coeff_pow_self h00, h01, one_pow,
        mul_one] at hR
    have hterm : ∀ d ∈ Finset.range (n + 1),
        coeff d ψ * coeff (n + 1) (φ ^ d) =
        coeff d ψ0 * coeff (n + 1) (φ0 ^ d) +
          (if d = 1 then coeff (n + 1) φ - coeff (n + 1) φ0 else 0) := by
      intro d hd
      rw [Finset.mem_range] at hd
      rw [hle d (by omega), coeff_pow_pert hφ0 h00 (k := n + 1) (by omega)
          (fun j hj => heq j (by omega)) d]
      by_cases hd1 : d = 1
      · subst hd1; simp [hψ0_1]
      · simp [hd1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib] at hL
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) 1] at hL
    have h1mem : 1 ∈ Finset.range (n + 1) := by rw [Finset.mem_range]; omega
    simp only [h1mem, ↓reduceIte] at hL
    linarith
  have hn2 : coeff (n + 2) ψ = coeff (n + 2) ψ0 - (coeff (n + 2) φ - coeff (n + 2) φ0) := by
    have hL := congrArg (coeff (n + 2)) (subst_invSeries_left φ hφ0 hφ1)
    have hR := congrArg (coeff (n + 2)) (subst_invSeries_left φ0 h00 h01)
    rw [coeff_subst_eq_sum hφ0, Finset.sum_range_succ, coeff_pow_self hφ0, hφ1, one_pow,
        mul_one] at hL
    rw [coeff_subst_eq_sum h00, Finset.sum_range_succ, coeff_pow_self h00, h01, one_pow,
        mul_one] at hR
    have hterm : ∀ d ∈ Finset.range (n + 2),
        coeff d ψ * coeff (n + 2) (φ ^ d) =
        coeff d ψ0 * coeff (n + 2) (φ0 ^ d) +
          (if d = 1 then coeff (n + 2) φ - coeff (n + 2) φ0 else 0) := by
      intro d hd
      rw [Finset.mem_range] at hd
      by_cases hd1 : d = 1
      · subst hd1; simp [hψ1, hψ0_1]
      · by_cases hd2 : d = 2
        · subst hd2; simp [hψ2, hψ0_2]
        · by_cases hdn1 : d = n + 1
          · rw [hdn1, coeff_pow_succ_self hφ0 hφ1 (n + 1), coeff_pow_succ_self h00 h01 (n + 1),
                hφ2, h02]
            have hne : n + 1 ≠ 1 := by omega
            simp only [hne, ↓reduceIte, mul_zero, add_zero]
          · have hdl : d ≤ n := by omega
            have hdge : d = 0 ∨ 3 ≤ d := by omega
            rcases hdge with rfl | hd3
            · simp [coeff_zero_eq_constantCoeff, hψ0, hψ0_0]
            · rw [hle d hdl, coeff_pow_congr_slack hφ0 h00 (by omega)
                (fun j hj => heq j (by omega))]
              simp [hd1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib] at hL
    rw [Finset.sum_ite_eq' (Finset.range (n + 2)) 1] at hL
    have h1mem : 1 ∈ Finset.range (n + 2) := by rw [Finset.mem_range]; omega
    simp only [h1mem, ↓reduceIte] at hL
    linarith
  exact ⟨hle, hn1, hn2⟩

/-- Conjugacy perturbation at degrees `n + 1` and `n + 2`:
when `φ` and `φ0` agree up to degree `n ≥ 2` and have `coeff 2 = 0`,
`G = ψ(h_m(φ))` and `G0 = ψ0(h_m(φ0))` satisfy:
- `coeff (n + 1) G = coeff (n + 1) G0`
- `coeff (n + 2) G = coeff (n + 2) G0 - ((n - 1 : ℕ) : ℚ) * m * (coeff (n + 1) φ - coeff (n + 1) φ0)`. -/
lemma conj_hSeries_pert {φ φ0 : ℚ⟦X⟧}
    (hφ0 : constantCoeff φ = 0) (hφ1 : coeff 1 φ = 1) (hφ2 : coeff 2 φ = 0)
    (h00 : constantCoeff φ0 = 0) (h01 : coeff 1 φ0 = 1) (h02 : coeff 2 φ0 = 0)
    {n : ℕ} (hn : 2 ≤ n) (heq : ∀ j ≤ n, coeff j φ = coeff j φ0) (m : ℚ) :
    let G := subst (subst φ (hSeries m)) (invSeries φ hφ1)
    let G0 := subst (subst φ0 (hSeries m)) (invSeries φ0 h01)
    coeff (n + 1) G = coeff (n + 1) G0 ∧
    coeff (n + 2) G = coeff (n + 2) G0 -
      ((n - 1 : ℕ) : ℚ) * m * (coeff (n + 1) φ - coeff (n + 1) φ0) := by
  intro G G0
  set ψ := invSeries φ hφ1
  set ψ0 := invSeries φ0 h01
  set Y := subst φ (hSeries m)
  set Y0 := subst φ0 (hSeries m)
  have hinv := invSeries_pert hφ0 hφ1 hφ2 h00 h01 h02 hn heq
  have hψ0 : constantCoeff ψ = 0 := constantCoeff_invSeries φ hφ1
  have hψ1 : coeff 1 ψ = 1 := coeff_one_invSeries φ hφ1
  have hψ2 : coeff 2 ψ = 0 := coeff_two_invSeries φ hφ0 hφ1 hφ2
  have hψ0_0 : constantCoeff ψ0 = 0 := constantCoeff_invSeries φ0 h01
  have hψ0_1 : coeff 1 ψ0 = 1 := coeff_one_invSeries φ0 h01
  have hψ0_2 : coeff 2 ψ0 = 0 := coeff_two_invSeries φ0 h00 h01 h02
  have hY0 : constantCoeff Y = 0 := constantCoeff_subst_eq_zero hφ0 _ (constantCoeff_hSeries m)
  have hY0_0 : constantCoeff Y0 = 0 := constantCoeff_subst_eq_zero h00 _ (constantCoeff_hSeries m)
  have hY1 : coeff 1 Y = 1 := by
    rw [coeff_subst_eq_sum hφ0]
    simp [Finset.sum_range_succ, coeff_hSeries, hφ0, hφ1]
  have hY0_1 : coeff 1 Y0 = 1 := by
    rw [coeff_subst_eq_sum h00]
    simp [Finset.sum_range_succ, coeff_hSeries, h00, h01]
  have hY2 : coeff 2 Y = m := by
    rw [coeff_subst_eq_sum hφ0]
    simp [Finset.sum_range_succ, coeff_hSeries, hφ0, hφ1, hφ2, coeff_pow_self hφ0 2]
  have hY0_2 : coeff 2 Y0 = m := by
    rw [coeff_subst_eq_sum h00]
    simp [Finset.sum_range_succ, coeff_hSeries, h00, h01, h02, coeff_pow_self h00 2]
  have hY_le : ∀ j ≤ n, coeff j Y = coeff j Y0 :=
    fun j hj => coeff_subst_congr hφ0 h00 (fun i hi => heq i (by omega)) (fun _ _ => rfl)
  have hY_n1 : coeff (n + 1) Y = coeff (n + 1) Y0 + (coeff (n + 1) φ - coeff (n + 1) φ0) := by
    rw [coeff_subst_eq_sum hφ0, coeff_subst_eq_sum h00]
    have hterm : ∀ d ∈ Finset.range (n + 2),
        coeff d (hSeries m) * coeff (n + 1) (φ ^ d) =
        coeff d (hSeries m) * coeff (n + 1) (φ0 ^ d) +
          (if d = 1 then coeff (n + 1) φ - coeff (n + 1) φ0 else 0) := by
      intro d _
      rw [coeff_pow_pert hφ0 h00 (k := n + 1) (by omega) (fun j hj => heq j (by omega)) d]
      by_cases hd1 : d = 1
      · subst hd1; simp [coeff_one_hSeries]
      · simp [hd1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
        Finset.sum_ite_eq' (Finset.range (n + 2)) 1]
    have h1mem : 1 ∈ Finset.range (n + 2) := by rw [Finset.mem_range]; omega
    simp [h1mem]
  have hY_n2 : coeff (n + 2) Y = coeff (n + 2) Y0 +
      (coeff (n + 2) φ - coeff (n + 2) φ0) + 2 * m * (coeff (n + 1) φ - coeff (n + 1) φ0) := by
    rw [coeff_subst_eq_sum hφ0, coeff_subst_eq_sum h00]
    have hterm : ∀ d ∈ Finset.range (n + 3),
        coeff d (hSeries m) * coeff (n + 2) (φ ^ d) =
        coeff d (hSeries m) * coeff (n + 2) (φ0 ^ d) +
          (if d = 1 then coeff (n + 2) φ - coeff (n + 2) φ0
           else if d = 2 then 2 * m * (coeff (n + 1) φ - coeff (n + 1) φ0)
           else 0) := by
      intro d _
      rw [coeff_pow_pert_succ hφ0 hφ1 h00 h01 (k := n + 1) (by omega)
          (fun j hj => heq j (by omega)) d]
      by_cases hd1 : d = 1
      · subst hd1; simp [coeff_one_hSeries]
      · by_cases hd2 : d = 2
        · subst hd2; simp [coeff_two_hSeries]; ring
        · simp [hd1, hd2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have h1mem : 1 ∈ Finset.range (n + 3) := by rw [Finset.mem_range]; omega
    have h2mem : 2 ∈ Finset.range (n + 3) := by rw [Finset.mem_range]; omega
    have h1ne2 : (1 : ℕ) ≠ 2 := by omega
    have hsum_y2 : ∑ d ∈ Finset.range (n + 3),
        (if d = 1 then coeff (n + 2) φ - coeff (n + 2) φ0
         else if d = 2 then 2 * m * (coeff (n + 1) φ - coeff (n + 1) φ0)
         else 0) =
        (coeff (n + 2) φ - coeff (n + 2) φ0) +
          2 * m * (coeff (n + 1) φ - coeff (n + 1) φ0) := by
      rw [Finset.sum_eq_add 1 2 h1ne2
        (fun d _ ⟨hd1, hd2⟩ => by simp [hd1, hd2])
        (fun h => absurd h1mem h) (fun h => absurd h2mem h)]
      simp [h1ne2.symm]
    rw [hsum_y2]; ring
  refine ⟨?_, ?_⟩
  · -- Degree n + 1
    show coeff (n + 1) (subst Y ψ) = coeff (n + 1) (subst Y0 ψ0)
    rw [coeff_subst_eq_sum hY0, coeff_subst_eq_sum hY0_0]
    have hterm : ∀ d ∈ Finset.range (n + 2),
        coeff d ψ * coeff (n + 1) (Y ^ d) =
        coeff d ψ0 * coeff (n + 1) (Y0 ^ d) +
          (if d = 1 then coeff (n + 1) φ - coeff (n + 1) φ0
           else if d = n + 1 then -(coeff (n + 1) φ - coeff (n + 1) φ0)
           else 0) := by
      intro d hd
      rw [Finset.mem_range] at hd
      by_cases hd1 : d = 1
      · subst hd1; simp [hψ1, hψ0_1, hY_n1]
      · by_cases hdn1 : d = n + 1
        · rw [hdn1, coeff_pow_self hY0 (n + 1), coeff_pow_self hY0_0 (n + 1),
              hY1, hY0_1, one_pow, mul_one, mul_one, hinv.2.1]
          have hne : n + 1 ≠ 1 := by omega
          simp only [hne, ↓reduceIte]; ring
        · rw [hinv.1 d (by omega), coeff_pow_pert hY0 hY0_0 (k := n + 1) (by omega)
              (fun j hj => hY_le j (by omega)) d]
          simp only [hd1, hdn1, ↓reduceIte, add_zero]; rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have h1mem : 1 ∈ Finset.range (n + 2) := by rw [Finset.mem_range]; omega
    have hn1mem : n + 1 ∈ Finset.range (n + 2) := by rw [Finset.mem_range]; omega
    have h1nen1 : (1 : ℕ) ≠ n + 1 := by omega
    have hsum_g1 : ∑ d ∈ Finset.range (n + 2),
        (if d = 1 then coeff (n + 1) φ - coeff (n + 1) φ0
         else if d = n + 1 then -(coeff (n + 1) φ - coeff (n + 1) φ0)
         else 0) = 0 := by
      rw [Finset.sum_eq_add 1 (n + 1) h1nen1
        (fun d _ ⟨hd1, hdn1⟩ => by simp [hd1, hdn1])
        (fun h => absurd h1mem h) (fun h => absurd hn1mem h)]
      simp only [↓reduceIte, h1nen1.symm]; ring
    rw [hsum_g1, add_zero]
  · -- Degree n + 2
    show coeff (n + 2) (subst Y ψ) = coeff (n + 2) (subst Y0 ψ0) -
        ((n - 1 : ℕ) : ℚ) * m * (coeff (n + 1) φ - coeff (n + 1) φ0)
    rw [coeff_subst_eq_sum hY0, coeff_subst_eq_sum hY0_0]
    set δ := coeff (n + 1) φ - coeff (n + 1) φ0
    set δ' := coeff (n + 2) φ - coeff (n + 2) φ0
    have hterm : ∀ d ∈ Finset.range (n + 3),
        coeff d ψ * coeff (n + 2) (Y ^ d) =
        coeff d ψ0 * coeff (n + 2) (Y0 ^ d) +
          (if d = 1 then δ' + 2 * m * δ
           else if d = n + 1 then -(((n + 1 : ℕ) : ℚ) * m * δ)
           else if d = n + 2 then -δ'
           else 0) := by
      intro d hd
      rw [Finset.mem_range] at hd
      by_cases hd1 : d = 1
      · subst hd1; simp [hψ1, hψ0_1, hY_n2, δ, δ']; ring
      · by_cases hd2 : d = 2
        · have h2nen1 : (2 : ℕ) ≠ n + 1 := by omega
          have h2nen2 : (2 : ℕ) ≠ n + 2 := by omega
          rw [hd2, hψ2, hψ0_2]
          simp only [OfNat.ofNat_ne_one, h2nen1, h2nen2, ↓reduceIte, zero_mul, add_zero]
        · by_cases hdn1 : d = n + 1
          · rw [hdn1, coeff_pow_succ_self hY0 hY1 (n + 1), coeff_pow_succ_self hY0_0 hY0_1 (n + 1),
                hY2, hY0_2, hinv.2.1]
            have hne : n + 1 ≠ 1 := by omega
            simp only [hne, ↓reduceIte, δ]; ring
          · by_cases hdn2 : d = n + 2
            · rw [hdn2, coeff_pow_self hY0 (n + 2), coeff_pow_self hY0_0 (n + 2),
                  hY1, hY0_1, one_pow, mul_one, mul_one, hinv.2.2]
              have hne1 : n + 2 ≠ 1 := by omega
              have hne2 : n + 2 ≠ n + 1 := by omega
              simp only [hne1, hne2, ↓reduceIte, δ']; ring
            · have hdl : d ≤ n := by omega
              have hdge : d = 0 ∨ 3 ≤ d := by omega
              rcases hdge with rfl | hd3
              · simp [coeff_zero_eq_constantCoeff, hψ0, hψ0_0, hd1, hdn1, hdn2]
              · rw [hinv.1 d hdl, coeff_pow_congr_slack hY0 hY0_0 (by omega)
                  (fun j hj => hY_le j (by omega))]
                simp only [hd1, hdn1, hdn2, ↓reduceIte, add_zero]; rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hsum3 :
        ∑ d ∈ Finset.range (n + 3),
          (if d = 1 then δ' + 2 * m * δ
           else if d = n + 1 then -(((n + 1 : ℕ) : ℚ) * m * δ)
           else if d = n + 2 then -δ'
           else 0) =
        (δ' + 2 * m * δ) + (-(((n + 1 : ℕ) : ℚ) * m * δ)) + (-δ') := by
      have h1mem : 1 ∈ Finset.range (n + 3) := by rw [Finset.mem_range]; omega
      have hn1mem : n + 1 ∈ Finset.range (n + 3) := by rw [Finset.mem_range]; omega
      have hn2mem : n + 2 ∈ Finset.range (n + 3) := by rw [Finset.mem_range]; omega
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h1ne2 : n + 2 ≠ 1 := by omega
      have h1ne1 : n + 1 ≠ 1 := by omega
      have hn2ne1 : n + 2 ≠ n + 1 := by omega
      simp only [h1ne2, h1ne1, hn2ne1, ↓reduceIte]
      have hrest : ∑ d ∈ Finset.range (n + 1),
          (if d = 1 then δ' + 2 * m * δ
           else if d = n + 1 then -(((n + 1 : ℕ) : ℚ) * m * δ)
           else if d = n + 2 then -δ'
           else 0) = δ' + 2 * m * δ := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro d hd hd1
          rw [Finset.mem_range] at hd
          have h1 : d ≠ n + 1 := by omega
          have h2 : d ≠ n + 2 := by omega
          simp [hd1, h1, h2]
        · intro h; rw [Finset.mem_range] at h; omega
      rw [hrest]
    rw [hsum3]
    have hcast : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    rw [hcast]
    push_cast
    ring

/-- The inductive 2-adic weight invariant on a tangent series with `coeff 2 = 0`. -/
def Good (n : ℕ) (A : ℚ⟦X⟧) : Prop :=
  constantCoeff A = 0 ∧ coeff 1 A = 1 ∧ coeff 2 A = 0 ∧
  (∀ j, 3 ≤ j → j ≤ n → v2Ge (w j) (coeff j A)) ∧
  v2Ge (W2 (n + 1)) (coeff (n + 1) A)

lemma v2Ge_coeff_pow_of_good {n : ℕ} (hn : 2 ≤ n) {A : ℚ⟦X⟧} (hA : Good n A) :
    ∀ d : ℕ, 1 ≤ d →
      (∀ k, d + 2 ≤ k → k ≤ d + n - 1 → v2Ge (w (k - d + 1)) (coeff k (A ^ d))) ∧
      v2Ge (W2 (n + 1)) (coeff (d + n) (A ^ d))
  | 0, hd => by omega
  | 1, _ => by
    refine ⟨fun k hk1 hk2 => ?_, ?_⟩
    · have hk_eq : k - 1 + 1 = k := by omega
      rw [hk_eq, pow_one]
      exact hA.2.2.2.1 k (by omega) (by omega)
    · simpa [add_comm] using hA.2.2.2.2
  | d + 2, _ => by
    have ih := v2Ge_coeff_pow_of_good hn hA (d + 1) (by omega)
    have hA0 := hA.1
    have hA1 := hA.2.1
    have hA2 := hA.2.2.1
    have hstep : ∀ k, (d + 2) + 2 ≤ k → k ≤ (d + 2) + n →
        v2Ge (if k = (d + 2) + n then W2 (n + 1) else w (k - (d + 2) + 1))
          (coeff k (A ^ (d + 2))) := by
      intro k hk1 hk2
      rw [pow_succ, coeff_mul]
      apply v2Ge_sum
      intro ⟨i, j⟩ hij
      rw [Finset.mem_antidiagonal] at hij
      by_cases hj0 : j = 0
      · simp [hj0, hA0, v2Ge_zero]
      · by_cases hi_lt : i < d + 1
        · rw [coeff_pow_eq_zero_of_lt hA0 hi_lt, zero_mul]; exact v2Ge_zero _
        · by_cases hi_eq : i = d + 1
          · subst hi_eq
            rw [coeff_pow_self hA0 (d + 1), hA1, one_pow, one_mul]
            by_cases hkn : k = d + 2 + n
            · subst hkn
              have hj_eq : j = n + 1 := by omega
              subst hj_eq
              simp [hA.2.2.2.2]
            · simp only [hkn, ↓reduceIte]
              have hj_eq : j = k - (d + 2) + 1 := by omega
              rw [← hj_eq]
              exact hA.2.2.2.1 j (by omega) (by omega)
          · by_cases hi_s : i = d + 2
            · subst hi_s
              rw [coeff_pow_succ_self hA0 hA1 (d + 1), hA2, mul_zero, zero_mul]
              exact v2Ge_zero _
            · by_cases hj1 : j = 1
              · subst hj1
                rw [hA1, mul_one]
                by_cases hkn : k = d + 2 + n
                · subst hkn
                  have hi_eq : i = d + 1 + n := by omega
                  subst hi_eq
                  simp [ih.2]
                · simp only [hkn, ↓reduceIte]
                  have hi_eq : i - (d + 1) + 1 = k - (d + 2) + 1 := by omega
                  rw [← hi_eq]
                  exact ih.1 i (by omega) (by omega)
              · by_cases hj2 : j = 2
                · subst hj2; rw [hA2, mul_zero]; exact v2Ge_zero _
                · -- Both i ≥ d + 3 and j ≥ 3
                  have hi3 : (d + 1) + 2 ≤ i := by omega
                  have hj3 : 3 ≤ j := by omega
                  have hi_le : i ≤ (d + 1) + n - 1 := by omega
                  have hj_le : j ≤ n := by omega
                  have hv1 := ih.1 i hi3 hi_le
                  have hv2 := hA.2.2.2.1 j hj3 hj_le
                  have hmul := v2Ge_mul hv1 hv2
                  have hsup := w_add_w_ge_W2 (a := i - (d + 1) + 1) (b := j) (by omega) hj3
                  have hidx : (i - (d + 1) + 1) + j - 1 = k - (d + 2) + 1 := by omega
                  rw [hidx] at hsup
                  split_ifs with hkn
                  · subst hkn
                    have : d + 2 + n - (d + 2) + 1 = n + 1 := by omega
                    rw [this] at hsup
                    exact v2Ge_of_le hsup hmul
                  · exact v2Ge_of_le (le_trans (w_le_W2 _) hsup) hmul
    refine ⟨fun k hk1 hk2 => ?_, ?_⟩
    · have h := hstep k hk1 (by omega)
      have hne : k ≠ d + 2 + n := by omega
      simpa [hne] using h
    · simpa using hstep (d + 2 + n) (by omega) (le_refl _)

lemma good_invSeries {n : ℕ} (hn : 2 ≤ n) {P : ℚ⟦X⟧} (hP : Good n P)
    (hP0 : ∀ j, v2Ge 0 (coeff j P)) :
    Good n (invSeries P hP.2.1) ∧ ∀ k ≤ n + 2, v2Ge 0 (coeff k (invSeries P hP.2.1)) := by
  set Q := invSeries P hP.2.1
  have hP1 : coeff 1 P = 1 := hP.2.1
  have hQ0 : constantCoeff Q = 0 := constantCoeff_invSeries P hP.2.1
  have hQ1 : coeff 1 Q = 1 := coeff_one_invSeries P hP.2.1
  have hQ2 : coeff 2 Q = 0 := coeff_two_invSeries P hP.1 hP.2.1 hP.2.2.1
  have hrec : ∀ k, 2 ≤ k →
      coeff k Q = - ∑ d ∈ Finset.range k, coeff d Q * coeff k (P ^ d) := by
    intro k hk
    have h := congrArg (coeff k) (subst_invSeries_left P hP.1 hP.2.1)
    change coeff k (subst P Q) = coeff k X at h
    rw [coeff_subst_eq_sum hP.1, Finset.sum_range_succ, coeff_pow_self hP.1, hP1,
        one_pow, mul_one, coeff_X] at h
    have hk1 : k ≠ 1 := by omega
    simp only [hk1, ↓reduceIte] at h
    linarith
  have hgood_le : ∀ k, 3 ≤ k → k ≤ n + 1 →
      v2Ge (if k = n + 1 then W2 (n + 1) else w k) (coeff k Q) := by
    intro k hk1 hk2
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rw [hrec k (by omega)]
      apply v2Ge_neg
      apply v2Ge_sum
      intro d hd
      rw [Finset.mem_range] at hd
      by_cases hd0 : d = 0
      · subst hd0; rw [coeff_zero_eq_constantCoeff, hQ0, zero_mul]; exact v2Ge_zero _
      · by_cases hd1 : d = 1
        · subst hd1
          rw [hQ1, one_mul, pow_one]
          split_ifs with hkn
          · subst hkn; exact hP.2.2.2.2
          · exact hP.2.2.2.1 k (by omega) (by omega)
        · by_cases hd2 : d = 2
          · subst hd2; rw [hQ2, zero_mul]; exact v2Ge_zero _
          · by_cases hdk1 : d + 1 = k
            · rw [← hdk1, coeff_pow_succ_self hP.1 hP.2.1 d, hP.2.2.1, mul_zero, mul_zero]
              exact v2Ge_zero _
            · have hd3 : 3 ≤ d := by omega
              have hvQ : v2Ge (w d) (coeff d Q) := by
                have h := ih d hd hd3 (by omega)
                have hne : d ≠ n + 1 := by omega
                simpa [hne] using h
              have hvP : v2Ge (w (k - d + 1)) (coeff k (P ^ d)) :=
                (v2Ge_coeff_pow_of_good hn hP d (by omega)).1 k (by omega) (by omega)
              have hmul := v2Ge_mul hvQ hvP
              have hsup := w_add_w_ge_W2 hd3 (b := k - d + 1) (by omega)
              have hidx : d + (k - d + 1) - 1 = k := by omega
              rw [hidx] at hsup
              split_ifs with hkn
              · subst hkn; exact v2Ge_of_le hsup hmul
              · exact v2Ge_of_le (le_trans (w_le_W2 k) hsup) hmul
  have hgoodQ : Good n Q :=
    ⟨hQ0, hQ1, hQ2,
      fun j hj1 hj2 => by
        have h := hgood_le j hj1 (by omega)
        have hne : j ≠ n + 1 := by omega
        simpa [hne] using h,
      by simpa using hgood_le (n + 1) (by omega) (le_refl _)⟩
  have hQ_v0 : ∀ k ≤ n + 2, v2Ge 0 (coeff k Q) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; rw [coeff_zero_eq_constantCoeff, hQ0]; exact v2Ge_zero 0
    · by_cases hk1 : k = 1
      · subst hk1; rw [hQ1]; exact v2Ge_one
      · by_cases hk2 : k = 2
        · subst hk2; rw [hQ2]; exact v2Ge_zero 0
        · by_cases hkn1 : k ≤ n + 1
          · exact v2Ge_of_le (Nat.zero_le _) (hgood_le k (by omega) hkn1)
          · have hkeq : k = n + 2 := by omega
            subst hkeq
            rw [hrec (n + 2) (by omega)]
            apply v2Ge_neg
            apply v2Ge_sum
            intro d hd
            rw [Finset.mem_range] at hd
            have hvQ_d : v2Ge 0 (coeff d Q) := by
              by_cases hd0 : d = 0
              · subst hd0; rw [coeff_zero_eq_constantCoeff, hQ0]; exact v2Ge_zero 0
              · by_cases hd1 : d = 1
                · subst hd1; rw [hQ1]; exact v2Ge_one
                · by_cases hd2 : d = 2
                  · subst hd2; rw [hQ2]; exact v2Ge_zero 0
                  · exact v2Ge_of_le (Nat.zero_le _) (hgood_le d (by omega) (by omega))
            simpa using v2Ge_mul hvQ_d (v2Ge_zero_coeff_pow hP0 d (n + 2))
  exact ⟨hgoodQ, hQ_v0⟩

/-- Core 2-adic valuation bound on `G0 = ψ0(h_{2^n}(φ0))` when `φ0` is `Good n`. -/
lemma v2Ge_G0_of_good {n : ℕ} (hn : 2 ≤ n) {φ0 : ℚ⟦X⟧}
    (hφ : Good n φ0) (hφ_v0 : ∀ j, v2Ge 0 (coeff j φ0)) :
    let G0 := subst (subst φ0 (hSeries ((2 : ℚ) ^ n))) (invSeries φ0 hφ.2.1)
    v2Ge n (coeff (n + 1) G0) ∧ v2Ge (n + W2 (n + 1)) (coeff (n + 2) G0) := by
  intro G0
  set ψ0 := invSeries φ0 hφ.2.1
  set r : ℚ := (2 : ℚ) ^ n
  set Y := subst φ0 (hSeries r)
  have hψ_all := good_invSeries hn hφ hφ_v0
  have hψ : Good n ψ0 := hψ_all.1
  have hψ_v0 : ∀ k ≤ n + 2, v2Ge 0 (coeff k ψ0) := hψ_all.2
  -- Decompose hSeries r = X + C r * (X ^ 2 + C r * Zh)
  let Zh : ℚ⟦X⟧ := mk (fun k => if k ≤ 2 then 0 else r ^ (k - 3))
  have hZh_coeff : ∀ k, coeff k Zh = if k ≤ 2 then 0 else r ^ (k - 3) := fun k => coeff_mk k _
  have hZh_v0 : ∀ k, v2Ge 0 (coeff k Zh) := by
    intro k; rw [hZh_coeff k]
    split_ifs
    · exact v2Ge_zero 0
    · exact v2Ge_of_le (Nat.zero_le _) (by
        show v2Ge (n * (k - 3)) (((2 : ℚ) ^ n) ^ (k - 3))
        rw [← pow_mul]; exact v2Ge_pow_two _)
  have hh_decomp : hSeries r = X + C r * (X ^ 2 + C r * Zh) := by
    ext k
    rw [map_add, coeff_C_mul, map_add, coeff_C_mul, coeff_hSeries, coeff_X, coeff_X_pow, hZh_coeff]
    match k with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | k + 3 =>
      have h1 : k + 3 ≠ 0 := by omega
      have h2 : k + 3 ≠ 1 := by omega
      have h3 : k + 3 ≠ 2 := by omega
      have h4 : ¬(k + 3 ≤ 2) := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte, zero_add]
      rw [show k + 3 - 1 = (k + 1) + 1 by omega, show k + 3 - 3 = k by omega,
          pow_succ', pow_succ']
  have hφ_hs : HasSubst φ0 := hasSubst_of_const_zero hφ.1
  set Z := subst φ0 Zh
  set U := φ0 ^ 2 + C r * Z
  have hY_eq : Y = φ0 + C r * U := by
    show subst φ0 (hSeries r) = φ0 + C r * (φ0 ^ 2 + C r * subst φ0 Zh)
    rw [hh_decomp, subst_add hφ_hs, subst_X hφ_hs, subst_mul hφ_hs, subst_C,
        subst_add hφ_hs, subst_pow hφ_hs, subst_X hφ_hs, subst_mul hφ_hs, subst_C]
    rfl
  have hZ_v0 : ∀ k, v2Ge 0 (coeff k Z) :=
    fun k => v2Ge_zero_coeff_subst hφ.1 hφ_v0 hZh_v0 k
  have hU_v0 : ∀ k, v2Ge 0 (coeff k U) := by
    intro k
    rw [map_add, coeff_C_mul]
    apply v2Ge_add (v2Ge_zero_coeff_pow hφ_v0 2 k)
    exact v2Ge_of_le (Nat.zero_le n) (by
      simpa using v2Ge_mul (v2Ge_pow_two n) (hZ_v0 k))
  have hY0 : constantCoeff Y = 0 :=
    constantCoeff_subst_eq_zero hφ.1 _ (constantCoeff_hSeries r)
  have hpow_split : ∀ d e : ℕ,
      coeff e (Y ^ d) = coeff e (φ0 ^ d) +
        ∑ j ∈ (Finset.range (d + 1)).erase 0,
          (d.choose j : ℚ) * r ^ j * coeff e (φ0 ^ (d - j) * U ^ j) := by
    intro d e
    rw [hY_eq, add_comm φ0 (C r * U), add_pow]
    rw [map_sum]
    have h0mem : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ d)
    rw [← Finset.add_sum_erase _ _ h0mem]
    congr 1
    · simp [Nat.choose_zero_right]
    · apply Finset.sum_congr rfl
      intro j _
      have hre : (C r * U) ^ j * φ0 ^ (d - j) * (d.choose j : ℚ⟦X⟧) =
          C ((d.choose j : ℚ) * r ^ j) * (φ0 ^ (d - j) * U ^ j) := by
        rw [mul_pow, map_mul, map_natCast, ← map_pow C r j]
        ring
      rw [hre, coeff_C_mul]
  -- Helper: v2Ge (n * j) for each j-th term
  have hterm_v2 : ∀ d j e, v2Ge (n * j)
      ((d.choose j : ℚ) * r ^ j * coeff e (φ0 ^ (d - j) * U ^ j)) := by
    intro d j e
    have h1 : v2Ge 0 (d.choose j : ℚ) := v2Ge_natCast _
    have h2 : v2Ge (n * j) (r ^ j) := by
      show v2Ge (n * j) (((2 : ℚ) ^ n) ^ j)
      rw [← pow_mul]; exact v2Ge_pow_two _
    have h3 : v2Ge 0 (coeff e (φ0 ^ (d - j) * U ^ j)) := by
      simpa using v2Ge_coeff_mul (v2Ge_zero_coeff_pow hφ_v0 (d - j))
        (v2Ge_zero_coeff_pow hU_v0 j) e
    simpa [Nat.zero_add, Nat.add_zero] using v2Ge_mul (v2Ge_mul h1 h2) h3
  -- Part 1: v2Ge n (coeff (n + 1) G0)
  have hG0_n1 : v2Ge n (coeff (n + 1) G0) := by
    show v2Ge n (coeff (n + 1) (subst Y ψ0))
    rw [coeff_subst_eq_sum hY0]
    have hX0 : ∑ d ∈ Finset.range (n + 2), coeff d ψ0 * coeff (n + 1) (φ0 ^ d) = 0 := by
      rw [← coeff_subst_eq_sum hφ.1, subst_invSeries_left φ0 hφ.1 hφ.2.1, coeff_X]
      exact if_neg (by omega)
    have hrew : ∑ d ∈ Finset.range (n + 2), coeff d ψ0 * coeff (n + 1) (Y ^ d) =
        ∑ d ∈ Finset.range (n + 2),
          coeff d ψ0 * ∑ j ∈ (Finset.range (d + 1)).erase 0,
            (d.choose j : ℚ) * r ^ j * coeff (n + 1) (φ0 ^ (d - j) * U ^ j) := by
      calc ∑ d ∈ Finset.range (n + 2), coeff d ψ0 * coeff (n + 1) (Y ^ d)
          = ∑ d ∈ Finset.range (n + 2),
              (coeff d ψ0 * coeff (n + 1) (φ0 ^ d) +
                coeff d ψ0 * ∑ j ∈ (Finset.range (d + 1)).erase 0,
                  (d.choose j : ℚ) * r ^ j * coeff (n + 1) (φ0 ^ (d - j) * U ^ j)) := by
            apply Finset.sum_congr rfl
            intro d _; rw [hpow_split d (n + 1), mul_add]
        _ = _ := by rw [Finset.sum_add_distrib, hX0, zero_add]
    rw [hrew]
    apply v2Ge_sum
    intro d hd
    rw [Finset.mem_range] at hd
    have hψd : v2Ge 0 (coeff d ψ0) := hψ_v0 d (by omega)
    have hinner : v2Ge n (∑ j ∈ (Finset.range (d + 1)).erase 0,
        (d.choose j : ℚ) * r ^ j * coeff (n + 1) (φ0 ^ (d - j) * U ^ j)) := by
      apply v2Ge_sum
      intro j hj
      have hj_pos : 0 < j := Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1
      exact v2Ge_of_le (Nat.le_mul_of_pos_right n hj_pos) (hterm_v2 d j (n + 1))
    simpa using v2Ge_mul hψd hinner
  -- Part 2: v2Ge (n + W2 (n + 1)) (coeff (n + 2) G0)
  have hG0_n2 : v2Ge (n + W2 (n + 1)) (coeff (n + 2) G0) := by
    show v2Ge (n + W2 (n + 1)) (coeff (n + 2) (subst Y ψ0))
    rw [coeff_subst_eq_sum hY0]
    have hX0 : ∑ d ∈ Finset.range (n + 3), coeff d ψ0 * coeff (n + 2) (φ0 ^ d) = 0 := by
      rw [← coeff_subst_eq_sum hφ.1, subst_invSeries_left φ0 hφ.1 hφ.2.1, coeff_X]
      have : n + 2 ≠ 1 := by omega
      simp [this]
    have hrew : ∑ d ∈ Finset.range (n + 3), coeff d ψ0 * coeff (n + 2) (Y ^ d) =
        ∑ d ∈ Finset.range (n + 3),
          coeff d ψ0 * ∑ j ∈ (Finset.range (d + 1)).erase 0,
            (d.choose j : ℚ) * r ^ j * coeff (n + 2) (φ0 ^ (d - j) * U ^ j) := by
      calc ∑ d ∈ Finset.range (n + 3), coeff d ψ0 * coeff (n + 2) (Y ^ d)
          = ∑ d ∈ Finset.range (n + 3),
              (coeff d ψ0 * coeff (n + 2) (φ0 ^ d) +
                coeff d ψ0 * ∑ j ∈ (Finset.range (d + 1)).erase 0,
                  (d.choose j : ℚ) * r ^ j * coeff (n + 2) (φ0 ^ (d - j) * U ^ j)) := by
            apply Finset.sum_congr rfl
            intro d _; rw [hpow_split d (n + 2), mul_add]
        _ = _ := by rw [Finset.sum_add_distrib, hX0, zero_add]
    rw [hrew]
    apply v2Ge_sum
    intro d hd
    rw [Finset.mem_range] at hd
    rw [Finset.mul_sum]
    apply v2Ge_sum
    intro j hj
    have hj_ne0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)
    by_cases hj2 : 2 ≤ j
    · -- j ≥ 2: factor r^j = 2^(n*j) gives v2Ge (2*n) ≥ n + W2 (n + 1)
      have hle : n + W2 (n + 1) ≤ n * j := by
        have hW := W2_le_pred n
        have : 2 * n ≤ n * j := by nlinarith
        omega
      have hψd : v2Ge 0 (coeff d ψ0) := hψ_v0 d (by omega)
      exact v2Ge_of_le hle (by simpa using v2Ge_mul hψd (hterm_v2 d j (n + 2)))
    · -- j = 1
      have hj1 : j = 1 := by omega
      subst hj1
      simp only [Nat.choose_one_right, pow_one]
      have hsplit1 : φ0 ^ (d - 1) * U = φ0 ^ (d + 1) + C r * (φ0 ^ (d - 1) * Z) := by
        show φ0 ^ (d - 1) * (φ0 ^ 2 + C r * Z) = φ0 ^ (d + 1) + C r * (φ0 ^ (d - 1) * Z)
        have hd1 : d - 1 + 2 = d + 1 := by omega
        rw [mul_add, ← pow_add, hd1]; ring
      rw [hsplit1, map_add, coeff_C_mul, mul_add, mul_add]
      apply v2Ge_add
      · -- Main term: coeff d ψ0 * (d * r * coeff (n + 2) (φ0 ^ (d + 1)))
        by_cases hd1 : d = 1
        · rw [hd1, hψ.2.1, one_mul, Nat.cast_one, one_mul]
          have hpow := (v2Ge_coeff_pow_of_good hn hφ 2 (by omega)).2
          have : 2 + n = n + 2 := by omega
          rw [this] at hpow
          exact v2Ge_mul (v2Ge_pow_two n) hpow
        · by_cases hd2 : d = 2
          · rw [hd2, hψ.2.2.1, zero_mul]; exact v2Ge_zero _
          · by_cases hdn : d = n
            · rw [hdn, coeff_pow_succ_self hφ.1 hφ.2.1 (n + 1), hφ.2.2.1,
                  mul_zero, mul_zero, mul_zero]
              exact v2Ge_zero _
            · by_cases hdn1 : d = n + 1
              · rw [hdn1, coeff_pow_self hφ.1 (n + 2), hφ.2.1, one_pow, mul_one]
                have h1 := hψ.2.2.2.2
                have h2 : v2Ge n (((n + 1 : ℕ) : ℚ) * r) := by
                  simpa using v2Ge_mul (v2Ge_natCast (n + 1)) (v2Ge_pow_two n)
                simpa [add_comm] using v2Ge_mul h1 h2
              · by_cases hdn2 : d = n + 2
                · rw [hdn2, coeff_pow_eq_zero_of_lt hφ.1 (d := n + 3) (k := n + 2) (by omega),
                      mul_zero, mul_zero]
                  exact v2Ge_zero _
                · -- 3 ≤ d ≤ n - 1
                  have hd3 : 3 ≤ d := by omega
                  have hvψ : v2Ge (w d) (coeff d ψ0) := hψ.2.2.2.1 d hd3 (by omega)
                  have hvφ : v2Ge (w (n + 2 - (d + 1) + 1)) (coeff (n + 2) (φ0 ^ (d + 1))) :=
                    (v2Ge_coeff_pow_of_good hn hφ (d + 1) (by omega)).1 (n + 2) (by omega) (by omega)
                  have hsup := w_add_w_ge_W2 hd3 (b := n + 2 - (d + 1) + 1) (by omega)
                  have hidx : d + (n + 2 - (d + 1) + 1) - 1 = n + 1 := by omega
                  rw [hidx] at hsup
                  have hprod : v2Ge (W2 (n + 1)) (coeff d ψ0 * coeff (n + 2) (φ0 ^ (d + 1))) :=
                    v2Ge_of_le hsup (v2Ge_mul hvψ hvφ)
                  have hdr : v2Ge n ((d : ℚ) * r) := by
                    simpa using v2Ge_mul (v2Ge_natCast d) (v2Ge_pow_two n)
                  have heq : coeff d ψ0 * ((d : ℚ) * r * coeff (n + 2) (φ0 ^ (d + 1))) =
                      ((d : ℚ) * r) * (coeff d ψ0 * coeff (n + 2) (φ0 ^ (d + 1))) := by ring
                  rw [heq]
                  exact v2Ge_mul hdr hprod
      · -- Remainder term: has factor r * r = 2^(2*n)
        have hψd : v2Ge 0 (coeff d ψ0) := hψ_v0 d (by omega)
        have hZterm : v2Ge 0 (coeff (n + 2) (φ0 ^ (d - 1) * Z)) := by
          simpa using v2Ge_coeff_mul (v2Ge_zero_coeff_pow hφ_v0 (d - 1)) hZ_v0 (n + 2)
        have hle : n + W2 (n + 1) ≤ 2 * n := by
          have := W2_le_pred n; omega
        have heq : coeff d ψ0 * ((d : ℚ) * r * (r * coeff (n + 2) (φ0 ^ (d - 1) * Z))) =
            (r * r) * ((d : ℚ) * (coeff d ψ0 * coeff (n + 2) (φ0 ^ (d - 1) * Z))) := by ring
        rw [heq]
        apply v2Ge_of_le hle
        have hrr : v2Ge (2 * n) (r * r) := by
          have : 2 * n = n + n := by omega
          rw [this]; exact v2Ge_mul (v2Ge_pow_two n) (v2Ge_pow_two n)
        have hrest : v2Ge 0 ((d : ℚ) * (coeff d ψ0 * coeff (n + 2) (φ0 ^ (d - 1) * Z))) := by
          simpa using v2Ge_mul (v2Ge_natCast d) (v2Ge_mul hψd hZterm)
        simpa using v2Ge_mul hrr hrest
  exact ⟨hG0_n1, hG0_n2⟩

/-! ### Section 6: Construction of `φ`, `f`, existence, integrality, and oddness -/

/-- Step function for constructing the coefficients of `φ`. -/
def phiStep (n : ℕ) (f : ∀ j, j < n + 1 → ℚ) : ℚ :=
  let φ0 : ℚ⟦X⟧ := mk (fun j =>
    if j = 0 then 0
    else if j = 1 then 1
    else if j = 2 then 0
    else if h : j ≤ n then f j (by omega) else 0)
  have h1 : coeff 1 φ0 = 1 := by simp [φ0]
  let G0 := subst (subst φ0 (hSeries ((2 : ℚ) ^ n))) (invSeries φ0 h1)
  ((n : ℚ) * (2 : ℚ) ^ n * coeff (n + 1) G0 - coeff (n + 2) G0) /
    (-(((n - 1 : ℕ) : ℚ)) * (2 : ℚ) ^ n)

/-- Recursive construction of the coefficients `c_k` of the conjugating series `φ`. -/
def phiCoeff (k : ℕ) : ℚ :=
  match k with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | n + 3 => phiStep (n + 2) (fun j _ => phiCoeff j)
termination_by k

lemma phiCoeff_zero : phiCoeff 0 = 0 := by rw [phiCoeff]
lemma phiCoeff_one : phiCoeff 1 = 1 := by rw [phiCoeff]
lemma phiCoeff_two : phiCoeff 2 = 0 := by rw [phiCoeff]

/-- Truncated series `φ_n` agreeing with `φ` up to degree `n` and zero above. -/
def phiTrunc (n : ℕ) : ℚ⟦X⟧ :=
  mk (fun j => if j ≤ n then phiCoeff j else 0)

lemma coeff_phiTrunc (n j : ℕ) :
    coeff j (phiTrunc n) = if j ≤ n then phiCoeff j else 0 :=
  coeff_mk j _

lemma constantCoeff_phiTrunc (n : ℕ) : constantCoeff (phiTrunc n) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_phiTrunc]; simp [phiCoeff_zero]

lemma coeff_one_phiTrunc {n : ℕ} (hn : 1 ≤ n) : coeff 1 (phiTrunc n) = 1 := by
  rw [coeff_phiTrunc, if_pos hn, phiCoeff_one]

lemma coeff_two_phiTrunc {n : ℕ} (hn : 2 ≤ n) : coeff 2 (phiTrunc n) = 0 := by
  rw [coeff_phiTrunc, if_pos hn, phiCoeff_two]

lemma phiCoeff_eq_step {n : ℕ} (hn : 2 ≤ n) :
    let φ0 := phiTrunc n
    let h1 : coeff 1 φ0 = 1 := coeff_one_phiTrunc (by omega)
    let G0 := subst (subst φ0 (hSeries ((2 : ℚ) ^ n))) (invSeries φ0 h1)
    phiCoeff (n + 1) =
      ((n : ℚ) * (2 : ℚ) ^ n * coeff (n + 1) G0 - coeff (n + 2) G0) /
        (-(((n - 1 : ℕ) : ℚ)) * (2 : ℚ) ^ n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 + 1 = m + 3 by omega, phiCoeff]
  unfold phiStep
  have hφ : mk (fun j =>
      if j = 0 then 0
      else if j = 1 then 1
      else if j = 2 then 0
      else if _ : j ≤ m + 2 then phiCoeff j else 0) = phiTrunc (m + 2) := by
    ext j
    rw [coeff_mk, coeff_phiTrunc]
    by_cases h0 : j = 0
    · subst h0; simp [phiCoeff_zero]
    · by_cases h1 : j = 1
      · subst h1; simp [phiCoeff_one]
      · by_cases h2 : j = 2
        · subst h2; simp [phiCoeff_two]
        · simp [h0, h1, h2]
  have hG_eq : ∀ (A B : ℚ⟦X⟧) (hA : coeff 1 A = 1) (hB : coeff 1 B = 1), A = B →
      subst (subst A (hSeries ((2 : ℚ) ^ (m + 2)))) (invSeries A hA) =
      subst (subst B (hSeries ((2 : ℚ) ^ (m + 2)))) (invSeries B hB) := by
    intro A B hA hB hab
    subst hab
    rfl
  dsimp only
  rw [hG_eq _ _ _ (coeff_one_phiTrunc (by omega)) hφ]

lemma v2Ge_phiCoeff : ∀ k, 3 ≤ k → v2Ge (w k) (phiCoeff k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have hn : 2 ≤ n := by omega
    have hgood : Good n (phiTrunc n) := by
      refine ⟨constantCoeff_phiTrunc n, coeff_one_phiTrunc (by omega),
        coeff_two_phiTrunc hn, ?_, ?_⟩
      · intro j hj1 hj2
        rw [coeff_phiTrunc, if_pos hj2]
        exact ih j (by omega) hj1
      · rw [coeff_phiTrunc, if_neg (by omega)]
        exact v2Ge_zero _
    have hv0 : ∀ j, v2Ge 0 (coeff j (phiTrunc n)) := by
      intro j
      rw [coeff_phiTrunc]
      split_ifs with hle
      · match j with
        | 0 => rw [phiCoeff_zero]; exact v2Ge_zero 0
        | 1 => rw [phiCoeff_one]; exact v2Ge_one
        | 2 => rw [phiCoeff_two]; exact v2Ge_zero 0
        | j + 3 => exact v2Ge_of_le (Nat.zero_le _) (ih (j + 3) (by omega) (by omega))
      · exact v2Ge_zero 0
    have hG0 := v2Ge_G0_of_good hn hgood hv0
    rw [phiCoeff_eq_step hn]
    set G0 := subst (subst (phiTrunc n) (hSeries ((2 : ℚ) ^ n)))
        (invSeries (phiTrunc n) (coeff_one_phiTrunc (by omega)))
    have hnum : v2Ge (n + W2 (n + 1))
        ((n : ℚ) * (2 : ℚ) ^ n * coeff (n + 1) G0 - coeff (n + 2) G0) := by
      apply v2Ge_sub
      · have h1 : v2Ge (2 * n) ((n : ℚ) * (2 : ℚ) ^ n * coeff (n + 1) G0) := by
          have ha : v2Ge n ((n : ℚ) * (2 : ℚ) ^ n) := by
            simpa using v2Ge_mul (v2Ge_natCast n) (v2Ge_pow_two n)
          have := v2Ge_mul ha hG0.1
          simpa [two_mul] using this
        have hle : n + W2 (n + 1) ≤ 2 * n := by
          have := W2_le_pred n; omega
        exact v2Ge_of_le hle h1
      · exact hG0.2
    have hdiv_eq :
        ((n : ℚ) * (2 : ℚ) ^ n * coeff (n + 1) G0 - coeff (n + 2) G0) /
          (-(((n - 1 : ℕ) : ℚ)) * (2 : ℚ) ^ n) =
        -((((n : ℚ) * (2 : ℚ) ^ n * coeff (n + 1) G0 - coeff (n + 2) G0) /
          (2 : ℚ) ^ n) / ((n - 1 : ℕ) : ℚ)) := by
      have h2 : (2 : ℚ) ^ n ≠ 0 := by positivity
      have hn1 : ((n - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [h2, hn1]
    rw [hdiv_eq]
    apply v2Ge_neg
    apply v2Ge_div_nat (by omega : n - 1 ≠ 0)
    apply v2Ge_div_pow_two
    have hW := W2_eq_w_add_padicValNat hn
    have hidx : w (n + 1) + padicValNat 2 (n - 1) + n = n + W2 (n + 1) := by omega
    rw [hidx]
    exact hnum

/-- The conjugating power series `φ = X + ∑_{j ≥ 3} c_j X^j`. -/
def phiSeries : ℚ⟦X⟧ := mk phiCoeff

lemma coeff_phiSeries (k : ℕ) : coeff k phiSeries = phiCoeff k := coeff_mk k _

lemma constantCoeff_phiSeries : constantCoeff phiSeries = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_phiSeries, phiCoeff_zero]

lemma coeff_one_phiSeries : coeff 1 phiSeries = 1 := by
  rw [coeff_phiSeries, phiCoeff_one]

lemma coeff_two_phiSeries : coeff 2 phiSeries = 0 := by
  rw [coeff_phiSeries, phiCoeff_two]

/-- The inverse conjugating series `ψ = φ⁻¹`. -/
def psiSeries : ℚ⟦X⟧ := invSeries phiSeries coeff_one_phiSeries

/-- The target series `f = ψ(h_1(φ(X)))`. -/
def fSeries : ℚ⟦X⟧ := subst (subst phiSeries (hSeries 1)) psiSeries

lemma defines_fSeries : Defines fSeries := by
  have hφ0 := constantCoeff_phiSeries
  have hφ1 := coeff_one_phiSeries
  have hφ2 := coeff_two_phiSeries
  have hψ0 : constantCoeff psiSeries = 0 := constantCoeff_invSeries phiSeries hφ1
  have hψ1 : coeff 1 psiSeries = 1 := coeff_one_invSeries phiSeries hφ1
  have hψ2 : coeff 2 psiSeries = 0 := coeff_two_invSeries phiSeries hφ0 hφ1 hφ2
  have hY0 : constantCoeff (subst phiSeries (hSeries 1)) = 0 :=
    constantCoeff_subst_eq_zero hφ0 _ (constantCoeff_hSeries 1)
  have hY1 : coeff 1 (subst phiSeries (hSeries 1)) = 1 := by
    rw [coeff_subst_eq_sum hφ0]; simp [Finset.sum_range_succ, coeff_hSeries, hφ0, hφ1]
  have hY2 : coeff 2 (subst phiSeries (hSeries 1)) = 1 := by
    rw [coeff_subst_eq_sum hφ0]
    simp [Finset.sum_range_succ, coeff_hSeries, hφ0, hφ1, hφ2, coeff_pow_self hφ0 2]
  have hf_tan : Tangent fSeries := by
    refine ⟨constantCoeff_subst_eq_zero hY0 _ hψ0, ?_⟩
    show coeff 1 (subst (subst phiSeries (hSeries 1)) psiSeries) = 1
    rw [coeff_subst_eq_sum hY0]
    simp [Finset.sum_range_succ, hψ0, hψ1, hY0, hY1]
  have hf2 : coeff 2 fSeries = 1 := by
    show coeff 2 (subst (subst phiSeries (hSeries 1)) psiSeries) = 1
    rw [coeff_subst_eq_sum hY0]
    simp [Finset.sum_range_succ, hψ0, hψ1, hψ2, hY0, hY1, hY2, coeff_pow_self hY0 2]
  refine ⟨hf_tan, hf2, ?_⟩
  intro n hn
  rw [fSeries, psiSeries, iterate_conj_hSeries phiSeries hφ0 hφ1 (2 ^ n)]
  by_cases hn1 : n = 1
  · subst hn1
    have hphi0_0 : constantCoeff (X : ℚ⟦X⟧) = 0 := by simp
    have hphi0_1 : coeff 1 (X : ℚ⟦X⟧) = 1 := by simp
    have hphi0_2 : coeff 2 (X : ℚ⟦X⟧) = 0 := by rw [coeff_X]; simp
    have hinv_X : invSeries (X : ℚ⟦X⟧) hphi0_1 = X := by
      have h := subst_invSeries_left (X : ℚ⟦X⟧) hphi0_0 hphi0_1
      simpa [X_subst] using h
    have heq2 : ∀ j ≤ 2, coeff j phiSeries = coeff j (X : ℚ⟦X⟧) := by
      intro j hj
      match j with
      | 0 => rw [coeff_zero_eq_constantCoeff, hφ0, hphi0_0]
      | 1 => rw [hφ1, hphi0_1]
      | 2 => rw [hφ2, hphi0_2]
    have hpert := conj_hSeries_pert hφ0 hφ1 hφ2 hphi0_0 hphi0_1 hphi0_2
      (n := 2) (le_refl 2) heq2 ((2 ^ 1 : ℕ) : ℚ)
    have hG0_eq : subst (subst (X : ℚ⟦X⟧) (hSeries ((2 ^ 1 : ℕ) : ℚ)))
        (invSeries (X : ℚ⟦X⟧) hphi0_1) = hSeries 2 := by
      rw [hinv_X, X_subst, subst_X (hasSubst_of_const_zero (constantCoeff_hSeries _))]
      norm_num
    have h3 : coeff 3 (subst (subst phiSeries (hSeries ((2 ^ 1 : ℕ) : ℚ)))
        (invSeries phiSeries hφ1)) = 4 := by
      have := hpert.1
      rw [hG0_eq, coeff_hSeries] at this
      norm_num at this ⊢
      exact this
    have h2 : coeff 2 (subst (subst phiSeries (hSeries ((2 ^ 1 : ℕ) : ℚ)))
        (invSeries phiSeries hφ1)) = 2 := by
      have hinv2 := invSeries_pert hφ0 hφ1 hφ2 hphi0_0 hphi0_1 hphi0_2 (n := 2) (le_refl 2) heq2
      have hY2_0 : constantCoeff (subst phiSeries (hSeries ((2 ^ 1 : ℕ) : ℚ))) = 0 :=
        constantCoeff_subst_eq_zero hφ0 _ (constantCoeff_hSeries _)
      have hY2_eq : ∀ j ≤ 2,
          coeff j (subst phiSeries (hSeries ((2 ^ 1 : ℕ) : ℚ))) = coeff j (hSeries 2) := by
        intro j hj
        have h := coeff_subst_congr (e := j) hφ0 hphi0_0
            (fun i hi => heq2 i (by omega)) (fun _ _ => rfl)
            (f := hSeries ((2 ^ 1 : ℕ) : ℚ)) (g := hSeries ((2 ^ 1 : ℕ) : ℚ))
        rw [h, X_subst]; norm_num
      have hsub := coeff_subst_congr (e := 2) hY2_0 (constantCoeff_hSeries 2) hY2_eq
        (fun j hj => by rw [hinv2.1 j hj, hinv_X])
        (f := invSeries phiSeries hφ1) (g := X)
      rw [hsub, subst_X (hasSubst_of_const_zero (constantCoeff_hSeries 2)), coeff_hSeries]
      norm_num
    rw [h3, h2]
    norm_num
  · have hn2 : 2 ≤ n := by omega
    have heq : ∀ j ≤ n, coeff j phiSeries = coeff j (phiTrunc n) := by
      intro j hj; rw [coeff_phiSeries, coeff_phiTrunc, if_pos hj]
    have hpert := conj_hSeries_pert hφ0 hφ1 hφ2
      (constantCoeff_phiTrunc n) (coeff_one_phiTrunc (by omega)) (coeff_two_phiTrunc hn2)
      hn2 heq ((2 ^ n : ℕ) : ℚ)
    have htr_n1 : coeff (n + 1) (phiTrunc n) = 0 := by rw [coeff_phiTrunc, if_neg (by omega)]
    have hcast : ((2 ^ n : ℕ) : ℚ) = (2 : ℚ) ^ n := by push_cast; rfl
    rw [hcast] at hpert ⊢
    rw [hpert.2, hpert.1, coeff_phiSeries, htr_n1, sub_zero, phiCoeff_eq_step hn2]
    have h2n : (2 : ℚ) ^ n ≠ 0 := by positivity
    have hn1' : ((n - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [h2n, hn1']
    ring

lemma v2Ge_one_coeff_sub_X_pow {A : ℚ⟦X⟧} (hA0 : ∀ j, v2Ge 0 (coeff j A))
    (hA1 : ∀ j, v2Ge 1 (coeff j (A - X))) :
    ∀ d j, v2Ge 1 (coeff j (A ^ d - X ^ d))
  | 0, j => by simp [v2Ge_zero]
  | d + 1, j => by
    have hsplit : A ^ (d + 1) - X ^ (d + 1) = (A ^ d - X ^ d) * A + X ^ d * (A - X) := by ring
    rw [hsplit, map_add]
    apply v2Ge_add
    · simpa using v2Ge_coeff_mul (v2Ge_one_coeff_sub_X_pow hA0 hA1 d) hA0 j
    · have hXd : ∀ i, v2Ge 0 (coeff i (X ^ d : ℚ⟦X⟧)) := by
        intro i; rw [coeff_X_pow]
        split_ifs <;> [exact v2Ge_one; exact v2Ge_zero 0]
      simpa using v2Ge_coeff_mul hXd hA1 j

lemma v2Ge_one_coeff_subst_sub {A B : ℚ⟦X⟧} (hA_c0 : constantCoeff A = 0)
    (hA0 : ∀ j, v2Ge 0 (coeff j A)) (hA1 : ∀ j, v2Ge 1 (coeff j (A - X)))
    (hB0 : ∀ j, v2Ge 0 (coeff j B)) (e : ℕ) :
    v2Ge 1 (coeff e (subst A B - B)) := by
  rw [map_sub, coeff_subst_eq_sum hA_c0]
  have hB_eq : coeff e B = ∑ d ∈ Finset.range (e + 1), coeff d B * coeff e (X ^ d) := by
    rw [Finset.sum_eq_single e]
    · simp [coeff_X_pow]
    · intro d _ hde; simp [coeff_X_pow, hde.symm]
    · intro h; simp at h
  rw [hB_eq, ← Finset.sum_sub_distrib]
  apply v2Ge_sum
  intro d _
  rw [← mul_sub, ← map_sub]
  simpa using v2Ge_mul (hB0 d) (v2Ge_one_coeff_sub_X_pow hA0 hA1 d e)

lemma v2Ge_one_coeff_fSeries_sub_one (k : ℕ) : v2Ge 1 (coeff (k + 1) fSeries - 1) := by
  have hφ0 := constantCoeff_phiSeries
  have hφ1 := coeff_one_phiSeries
  have hφ2 := coeff_two_phiSeries
  have hφ_sub : ∀ j, v2Ge 1 (coeff j (phiSeries - X)) := by
    intro j
    rw [map_sub, coeff_phiSeries, coeff_X]
    match j with
    | 0 => simp [phiCoeff_zero, v2Ge_zero]
    | 1 => simp [phiCoeff_one, v2Ge_zero]
    | 2 => simp [phiCoeff_two, v2Ge_zero]
    | j + 3 =>
      simp only [show j + 3 ≠ 1 by omega, ↓reduceIte, sub_zero]
      exact v2Ge_of_le (le_trans (by omega : 1 ≤ 2) (w_ge_two (by omega)))
        (v2Ge_phiCoeff (j + 3) (by omega))
  have hφ_v0 : ∀ j, v2Ge 0 (coeff j phiSeries) := by
    intro j
    have hX : v2Ge 0 (coeff j (X : ℚ⟦X⟧)) := by
      rw [coeff_X]; split_ifs <;> [exact v2Ge_one; exact v2Ge_zero 0]
    have h := v2Ge_add (v2Ge_of_le (Nat.zero_le 1) (hφ_sub j)) hX
    simpa [map_sub] using h
  have hh_v0 : ∀ j, v2Ge 0 (coeff j (hSeries 1)) := by
    intro j; rw [coeff_hSeries]
    split_ifs <;> [exact v2Ge_zero 0; simpa using v2Ge_one]
  -- Step 1: ψ - X has v2Ge 1 in every coefficient
  have hψ_sub : ∀ j, v2Ge 1 (coeff j (psiSeries - X)) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rw [map_sub, coeff_X]
      match j with
      | 0 =>
        rw [coeff_zero_eq_constantCoeff, psiSeries, constantCoeff_invSeries]; simp [v2Ge_zero]
      | 1 =>
        rw [psiSeries, coeff_one_invSeries]; simp [v2Ge_zero]
      | j + 2 =>
        simp only [show j + 2 ≠ 1 by omega, ↓reduceIte, sub_zero]
        have h := congrArg (coeff (j + 2)) (subst_invSeries_left phiSeries hφ0 hφ1)
        change coeff (j + 2) (subst phiSeries psiSeries) = coeff (j + 2) X at h
        rw [coeff_subst_eq_sum hφ0, Finset.sum_range_succ, coeff_pow_self hφ0, hφ1, one_pow,
            mul_one, coeff_X] at h
        simp only [show j + 2 ≠ 1 by omega, ↓reduceIte] at h
        have heq : coeff (j + 2) psiSeries =
            - ∑ d ∈ Finset.range (j + 2), coeff d psiSeries * coeff (j + 2) (phiSeries ^ d) := by
          linarith
        rw [heq]
        apply v2Ge_neg
        apply v2Ge_sum
        intro d hd
        rw [Finset.mem_range] at hd
        have hpow_v1 : v2Ge 1 (coeff (j + 2) (phiSeries ^ d)) := by
          have h1 := v2Ge_one_coeff_sub_X_pow hφ_v0 hφ_sub d (j + 2)
          rw [map_sub, coeff_X_pow, if_neg (by omega), sub_zero] at h1
          exact h1
        have hψd_v0 : v2Ge 0 (coeff d psiSeries) := by
          have hX : v2Ge 0 (coeff d (X : ℚ⟦X⟧)) := by
            rw [coeff_X]; split_ifs <;> [exact v2Ge_one; exact v2Ge_zero 0]
          have := v2Ge_add (v2Ge_of_le (Nat.zero_le 1) (ih d hd)) hX
          simpa [map_sub] using this
        simpa using v2Ge_mul hψd_v0 hpow_v1
  -- Step 2: Y = subst phiSeries (hSeries 1) has Y - hSeries 1 with v2Ge 1
  set Y := subst phiSeries (hSeries 1)
  have hY_c0 : constantCoeff Y = 0 :=
    constantCoeff_subst_eq_zero hφ0 _ (constantCoeff_hSeries 1)
  have hY_v0 : ∀ j, v2Ge 0 (coeff j Y) :=
    fun j => v2Ge_zero_coeff_subst hφ0 hφ_v0 hh_v0 j
  have hY_sub : ∀ j, v2Ge 1 (coeff j (Y - hSeries 1)) :=
    fun j => v2Ge_one_coeff_subst_sub hφ0 hφ_v0 hφ_sub hh_v0 j
  -- Step 3: fSeries - Y = subst Y (psiSeries - X) has v2Ge 1
  have hf_sub_Y : ∀ j, v2Ge 1 (coeff j (fSeries - Y)) := by
    intro j
    have heq : fSeries - Y = subst Y (psiSeries - X) := by
      show subst Y psiSeries - Y = subst Y (psiSeries - X)
      rw [subst_sub (hasSubst_of_const_zero hY_c0), subst_X (hasSubst_of_const_zero hY_c0)]
    rw [heq, coeff_subst_eq_sum hY_c0]
    apply v2Ge_sum
    intro d _
    simpa using v2Ge_mul (hψ_sub d) (v2Ge_zero_coeff_pow hY_v0 d j)
  -- Step 4: combine at k + 1
  have hcomb := v2Ge_add (hf_sub_Y (k + 1)) (hY_sub (k + 1))
  rw [map_sub, map_sub, coeff_hSeries] at hcomb
  simpa using hcomb

theorem result : type_of% @OMA.S_oeis_a393870.main := by
  refine ⟨⟨fSeries, defines_fSeries, fun g hg => defines_unique hg defines_fSeries⟩, ?_⟩
  intro f hf k
  have hfeq : f = fSeries := defines_unique hf defines_fSeries
  subst hfeq
  exact odd_int_of_dyadic_and_v2Ge_sub_one (defines_isDyadic defines_fSeries (k + 1))
    (v2Ge_one_coeff_fSeries_sub_one k)

end
end OMA.P_oeis_a393870

theorem OMA.solution : type_of% @OMA.S_oeis_a393870.main := OMA.P_oeis_a393870.result

