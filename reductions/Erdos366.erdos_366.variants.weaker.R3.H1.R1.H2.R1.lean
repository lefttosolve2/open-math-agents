import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.FLT.Three
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Reduction Erdos366.erdos_366.variants.weaker.R3.H1.R1.H2.R1 of step Erdos366.erdos_366.variants.weaker.R3.H1.R1.H2
-- Credit: @wwise657

/-!
# Unconstrained Squarefree-Core Thue Reduction with `FLT(3)` Infinite-Family and Modular Exclusions

Eliminates the prime-radical divisibility side-conditions on `(X, Y)` in
`OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1.H2` (`A * X^3 + 1 = B * Y^3`) by factoring the
cubefree cores into pairwise-coprime squarefree components `A = a₁ * a₂^2`, `B = b₁ * b₂^2` with
`X = a₁ * a₂ * u` and `Y = b₁ * b₂ * v`, while proving four unconditional all-height arithmetic
obstructions inside the module:

* `H1` (Squarefree core reconstruction, standalone provable theorem):
  pairwise-coprime squarefree `(a₁, a₂, b₁, b₂)` reconstruct coprime cubefree `A = a₁ * a₂^2` and
  `B = b₁ * b₂^2` whose prime factors divide `a₁ * a₂ * u` and `b₁ * b₂ * v` respectively.
* `H2` (Unconstrained weighted Thue equation `a₁^4 * a₂^5 * u^3 + 1 = b₁^4 * b₂^5 * v^3` enriched
  with `FLT(3)` non-triviality `1 < a₁ * a₂ * b₁ * b₂`, all-height exclusion of all `12` `{2, 3}`-smooth
  `3`-divisible cube-neighbor families `A = 1, B ∈ {3, 6, 9, 12, 18, 36}` and
  `B = 1, A ∈ {3, 6, 9, 12, 18, 36}`, `9`-adic core reciprocity, and `16`-adic parity laws).

We prove the full converse `unconstrained_thue_of_h2` inside this module, certifying that `H2` is
100% lossless (`R3.H1.R1.H2 ↔ H2`).
-/

open Finset

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1_H2_R1

/-- Squarefree exponent-`(1, 2)` core reconstruction: pairwise-coprime squarefree positive
`(a₁, a₂, b₁, b₂)` produce coprime cubefree cores `a₁ * a₂^2` and `b₁ * b₂^2` whose prime factors
divide `a₁ * a₂ * u` and `b₁ * b₂ * v`. -/
def H1 : Prop :=
  ∀ a₁ a₂ b₁ b₂ u v : ℕ,
    0 < a₁ → 0 < a₂ → 0 < b₁ → 0 < b₂ → 0 < u → 0 < v →
    Squarefree a₁ → Squarefree a₂ → Squarefree b₁ → Squarefree b₂ →
    Nat.Coprime (a₁ * a₂) (b₁ * b₂) →
    Nat.Coprime a₁ a₂ → Nat.Coprime b₁ b₂ →
    Nat.Coprime (a₁ * a₂ ^ 2) (b₁ * b₂ ^ 2) ∧
    (∀ p ∈ (a₁ * a₂ ^ 2).primeFactors,
      p ∣ a₁ * a₂ * u ∧ ¬ p ^ 3 ∣ a₁ * a₂ ^ 2) ∧
    (∀ p ∈ (b₁ * b₂ ^ 2).primeFactors,
      p ∣ b₁ * b₂ * v ∧ ¬ p ^ 3 ∣ b₁ * b₂ ^ 2)

/-- Unconstrained squarefree-core weighted Thue system `a₁^4 * a₂^5 * u^3 + 1 = b₁^4 * b₂^5 * v^3`
with `FLT(3)` `{2, 3}`-smooth cube-neighbor exclusions and `9`-adic / `16`-adic reciprocity laws. -/
def H2 : Prop :=
  ∃ a₁ a₂ b₁ b₂ u v : ℕ,
    0 < a₁ ∧ 0 < a₂ ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < u ∧ 0 < v ∧
    Squarefree a₁ ∧ Squarefree a₂ ∧ Squarefree b₁ ∧ Squarefree b₂ ∧
    Nat.Coprime (a₁ * a₂) (b₁ * b₂) ∧
    Nat.Coprime a₁ a₂ ∧ Nat.Coprime b₁ b₂ ∧
    1 < a₁ * a₂ * b₁ * b₂ ∧
    a₁ ^ 4 * a₂ ^ 5 * u ^ 3 + 1 = b₁ ^ 4 * b₂ ^ 5 * v ^ 3 ∧
    (a₁ * a₂ = 1 → 3 ∣ b₁ * b₂ → ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ b₁ * b₂) ∧
    (b₁ * b₂ = 1 → 3 ∣ a₁ * a₂ → ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ a₁ * a₂) ∧
    (3 ∣ a₁ * a₂ → (b₁ * b₂ ^ 2) % 9 = 1 ∨ (b₁ * b₂ ^ 2) % 9 = 8) ∧
    (3 ∣ b₁ * b₂ → (a₁ * a₂ ^ 2) % 9 = 1 ∨ (a₁ * a₂ ^ 2) % 9 = 8) ∧
    (2 ∣ a₁ * a₂ → (b₁ ^ 4 * b₂ ^ 5 * v ^ 3) % 16 = 1) ∧
    (2 ∣ b₁ * b₂ → (a₁ ^ 4 * a₂ ^ 5 * u ^ 3) % 16 = 15)

lemma no_consecutive_cubes (x y : ℕ) (hx : 0 < x) : x ^ 3 + 1 ≠ y ^ 3 := by
  intro h
  have hy : y ≠ 0 := by
    intro hy0
    rw [hy0] at h
    norm_num at h
  exact fermatLastTheoremThree (a := x) (b := 1) (c := y) hx.ne' one_ne_zero hy (by simpa using h)

lemma cyclotomic_plus_ne_three_mul_cube (t y : ℕ) (ht : 1 < t) :
    t ^ 2 + t + 1 ≠ 3 * y ^ 3 := by
  intro h
  by_cases hy : y = 0
  · subst hy
    nlinarith
  · have hid_z : ((t - 1 : ℕ) : ℤ) ^ 3 + ((3 * y : ℕ) : ℤ) ^ 3 = ((t + 2 : ℕ) : ℤ) ^ 3 := by
      have ht1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := Int.ofNat_sub (by omega)
      have hz : (t : ℤ) ^ 2 + (t : ℤ) + 1 = 3 * (y : ℤ) ^ 3 := by exact_mod_cast h
      rw [ht1]
      push_cast
      linear_combination -9 * hz
    have hid : (t - 1) ^ 3 + (3 * y) ^ 3 = (t + 2) ^ 3 := by exact_mod_cast hid_z
    exact fermatLastTheoremThree (a := t - 1) (b := 3 * y) (c := t + 2)
      (by omega) (by omega) (by omega) hid

lemma cyclotomic_minus_ne_three_mul_cube (t y : ℕ) (ht : 2 < t) :
    t ^ 2 - t + 1 ≠ 3 * y ^ 3 := by
  intro h
  by_cases hy : y = 0
  · subst hy
    have : t + 1 ≤ t ^ 2 := by nlinarith
    omega
  · have hid_z : ((t - 2 : ℕ) : ℤ) ^ 3 + ((3 * y : ℕ) : ℤ) ^ 3 = ((t + 1 : ℕ) : ℤ) ^ 3 := by
      have ht2 : ((t - 2 : ℕ) : ℤ) = (t : ℤ) - 2 := Int.ofNat_sub (by omega)
      have htsq : ((t ^ 2 - t : ℕ) : ℤ) = (t : ℤ) ^ 2 - (t : ℤ) := Int.ofNat_sub (by nlinarith)
      have hz : (t : ℤ) ^ 2 - (t : ℤ) + 1 = 3 * (y : ℤ) ^ 3 := by
        have hc : (((t ^ 2 - t + 1 : ℕ) : ℤ)) = ((3 * y ^ 3 : ℕ) : ℤ) := congrArg Nat.cast h
        push_cast at hc
        rw [htsq] at hc
        exact hc
      rw [ht2]
      push_cast
      linear_combination -9 * hz
    have hid : (t - 2) ^ 3 + (3 * y) ^ 3 = (t + 1) ^ 3 := by exact_mod_cast hid_z
    exact fermatLastTheoremThree (a := t - 2) (b := 3 * y) (c := t + 1)
      (by omega) (by omega) (by omega) hid

lemma not_nine_dvd_cyclotomic_plus (t : ℕ) : ¬ 9 ∣ t ^ 2 + t + 1 := by
  intro ⟨k, hk⟩
  have hmod : (t % 9) ^ 2 + (t % 9) + 1 ≡ 0 [MOD 9] := by
    have h1 : (t ^ 2 + t + 1) % 9 = 0 := by omega
    calc
      (t % 9) ^ 2 + (t % 9) + 1 ≡ t ^ 2 + t + 1 [MOD 9] :=
        ((Nat.mod_modEq t 9).pow 2).add (Nat.mod_modEq t 9) |>.add_right 1
      _ ≡ 0 [MOD 9] := h1
  have hr : t % 9 < 9 := Nat.mod_lt t (by norm_num)
  revert hmod
  generalize t % 9 = r at hr
  interval_cases r <;> decide

lemma not_nine_dvd_cyclotomic_minus (t : ℕ) : ¬ 9 ∣ t ^ 2 - t + 1 := by
  rcases eq_or_ne t 0 with rfl | ht0
  · norm_num
  · intro ⟨k, hk⟩
    have hge : t ≤ t ^ 2 := by nlinarith
    have hmod : ((t % 9) ^ 2 + 1) % 9 = t % 9 := by
      have : (t ^ 2 + 1) % 9 = t % 9 := by omega
      calc
        ((t % 9) ^ 2 + 1) % 9 = (t ^ 2 + 1) % 9 := ((Nat.mod_modEq t 9).pow 2).add_right 1
        _ = t % 9 := this
    have hr : t % 9 < 9 := Nat.mod_lt t (by norm_num)
    revert hmod
    generalize t % 9 = r at hr
    interval_cases r <;> decide

lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
    have haP : a.Prime := hS a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    refine ⟨?_, haP.squarefree, ih hsP⟩
    refine Nat.Coprime.prod_right fun p hp => ?_
    exact (Nat.coprime_primes haP (hsP p hp)).mpr (fun heq => ha (heq ▸ hp))

lemma prod_primes_dvd {S : Finset ℕ} {Z : ℕ} (hS : ∀ p ∈ S, p.Prime ∧ p ∣ Z) :
    (∏ p ∈ S, p) ∣ Z := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have haP : a.Prime := (hS a (Finset.mem_insert_self a s)).1
    have haZ : a ∣ Z := (hS a (Finset.mem_insert_self a s)).2
    have hsZ : (∏ p ∈ s, p) ∣ Z := ih fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hpP : p.Prime := (hS p (Finset.mem_insert_of_mem hp)).1
      exact (Nat.coprime_primes haP hpP).mpr (fun heq => ha (heq ▸ hp))
    exact hcop.mul_dvd_of_dvd_of_dvd haZ hsZ

lemma cubefree_decomp {M Z : ℕ} (hM : 0 < M) (hZ : 0 < Z)
    (hMrad : ∀ p ∈ M.primeFactors, p ∣ Z ∧ ¬ p ^ 3 ∣ M) :
    ∃ m₁ m₂ w : ℕ, 0 < m₁ ∧ 0 < m₂ ∧ 0 < w ∧
      Squarefree m₁ ∧ Squarefree m₂ ∧ Nat.Coprime m₁ m₂ ∧
      M = m₁ * m₂ ^ 2 ∧ Z = m₁ * m₂ * w := by
  let P := M.primeFactors
  let e := M.factorization
  have hpP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  let S₁ := P.filter (fun p => e p = 1)
  let S₂ := P.filter (fun p => e p = 2)
  let m₁ := ∏ p ∈ S₁, p
  let m₂ := ∏ p ∈ S₂, p
  have hm₁_pos : 0 < m₁ := Finset.prod_pos fun p hp => (hpP p (Finset.mem_filter.mp hp).1).pos
  have hm₂_pos : 0 < m₂ := Finset.prod_pos fun p hp => (hpP p (Finset.mem_filter.mp hp).1).pos
  have hm₁_sf : Squarefree m₁ := squarefree_prod_primes S₁ fun p hp => hpP p (Finset.mem_filter.mp hp).1
  have hm₂_sf : Squarefree m₂ := squarefree_prod_primes S₂ fun p hp => hpP p (Finset.mem_filter.mp hp).1
  have hcop12 : Nat.Coprime m₁ m₂ := by
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    have hp1 := Finset.mem_filter.mp hp
    have hq2 := Finset.mem_filter.mp hq
    refine (Nat.coprime_primes (hpP p hp1.1) (hpP q hq2.1)).mpr ?_
    intro heq
    subst heq
    omega
  have he_bounds : ∀ p ∈ P, e p = 1 ∨ e p = 2 := by
    intro p hp
    have he_pos : 0 < e p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hnot3 : ¬ 3 ≤ e p := by
      rw [← (hpP p hp).pow_dvd_iff_le_factorization hM.ne']
      exact (hMrad p hp).2
    omega
  have hM_eq : M = m₁ * m₂ ^ 2 := by
    have hm₁_ite : m₁ = ∏ p ∈ P, if e p = 1 then p else 1 := by
      dsimp [m₁, S₁]
      rw [Finset.prod_filter]
    have hm₂_ite : m₂ = ∏ p ∈ P, if e p = 2 then p else 1 := by
      dsimp [m₂, S₂]
      rw [Finset.prod_filter]
    rw [hm₁_ite, hm₂_ite, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hM.ne']
    change (∏ p ∈ P, p ^ e p) = _
    refine Finset.prod_congr rfl fun p hp => ?_
    rcases he_bounds p hp with h1 | h2
    · simp [h1]
    · simp [h2]
  have hm12_eq : m₁ * m₂ = ∏ p ∈ P, p := by
    have hm₁_ite : m₁ = ∏ p ∈ P, if e p = 1 then p else 1 := by
      dsimp [m₁, S₁]
      rw [Finset.prod_filter]
    have hm₂_ite : m₂ = ∏ p ∈ P, if e p = 2 then p else 1 := by
      dsimp [m₂, S₂]
      rw [Finset.prod_filter]
    rw [hm₁_ite, hm₂_ite, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rcases he_bounds p hp with h1 | h2
    · simp [h1]
    · simp [h2]
  have hdvdZ : m₁ * m₂ ∣ Z := by
    rw [hm12_eq]
    exact prod_primes_dvd fun p hp => ⟨hpP p hp, (hMrad p hp).1⟩
  obtain ⟨w, hw⟩ := hdvdZ
  have hw_pos : 0 < w := by
    by_contra hw0
    have hw0' : w = 0 := by omega
    rw [hw0', mul_zero] at hw
    omega
  exact ⟨m₁, m₂, w, hm₁_pos, hm₂_pos, hw_pos, hm₁_sf, hm₂_sf, hcop12, hM_eq, hw⟩

lemma mod9_inv_cube {K S : ℕ} (h : (K * S ^ 3) % 9 = 1 ∨ (K * S ^ 3) % 9 = 8) :
    K % 9 = 1 ∨ K % 9 = 8 := by
  have hS3 : (S % 9) ^ 3 % 9 = 0 ∨ (S % 9) ^ 3 % 9 = 1 ∨ (S % 9) ^ 3 % 9 = 8 := by
    have hs : S % 9 < 9 := Nat.mod_lt S (by norm_num)
    generalize S % 9 = s at hs ⊢
    interval_cases s <;> decide
  have hmod : ((K % 9) * ((S % 9) ^ 3 % 9)) % 9 = (K * S ^ 3) % 9 := by
    rw [← Nat.mul_mod]
    exact (Nat.ModEq.refl K).mul ((Nat.mod_modEq S 9).pow 3)
  rw [← hmod] at h
  have hr : K % 9 < 9 := Nat.mod_lt K (by norm_num)
  rcases hS3 with hc | hc | hc <;> rw [hc] at h <;>
    (revert h; generalize K % 9 = r at hr; interval_cases r <;> decide)

lemma eighty_one_dvd_weights {x₁ x₂ : ℕ} (h3 : 3 ∣ x₁ * x₂) : 81 ∣ x₁ ^ 4 * x₂ ^ 5 := by
  rcases Nat.prime_three.dvd_mul.mp h3 with h31 | h32
  · have h81 : 3 ^ 4 ∣ x₁ ^ 4 := pow_dvd_pow_of_dvd h31 4
    exact dvd_mul_of_dvd_left (by simpa using h81) (x₂ ^ 5)
  · have h243 : 3 ^ 5 ∣ x₂ ^ 5 := pow_dvd_pow_of_dvd h32 5
    have h81 : 81 ∣ x₂ ^ 5 := dvd_trans (by norm_num : 81 ∣ 3 ^ 5) h243
    exact dvd_mul_of_dvd_right h81 (x₁ ^ 4)

lemma sixteen_dvd_weights {x₁ x₂ : ℕ} (h2 : 2 ∣ x₁ * x₂) : 16 ∣ x₁ ^ 4 * x₂ ^ 5 := by
  rcases Nat.prime_two.dvd_mul.mp h2 with h21 | h22
  · have h16 : 2 ^ 4 ∣ x₁ ^ 4 := pow_dvd_pow_of_dvd h21 4
    exact dvd_mul_of_dvd_left (by simpa using h16) (x₂ ^ 5)
  · have h32 : 2 ^ 5 ∣ x₂ ^ 5 := pow_dvd_pow_of_dvd h22 5
    have h16 : 16 ∣ x₂ ^ 5 := dvd_trans (by norm_num : 16 ∣ 2 ^ 5) h32
    exact dvd_mul_of_dvd_right h16 (x₁ ^ 4)

lemma excl_low_of_eq {b₁ b₂ u v : ℕ} (hu_eq : u ^ 3 + 1 = b₁ ^ 4 * b₂ ^ 5 * v ^ 3)
    (h3b : 3 ∣ b₁ * b₂) : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ b₁ * b₂ := by
  by_contra hno5
  have h81_rhs : 81 ∣ u ^ 3 + 1 := by
    rw [hu_eq]
    exact dvd_mul_of_dvd_left (eighty_one_dvd_weights h3b) (v ^ 3)
  have hu_gt2 : 2 < u := by
    by_contra hle2
    interval_cases u <;> norm_num at h81_rhs
  have hfac : (u + 1) * (u ^ 2 - u + 1) = u ^ 3 + 1 := by
    have htsq : ((u ^ 2 - u : ℕ) : ℤ) = (u : ℤ) ^ 2 - (u : ℤ) := Int.ofNat_sub (by nlinarith)
    have hz : ((u + 1 : ℕ) : ℤ) * ((u ^ 2 - u + 1 : ℕ) : ℤ) = ((u ^ 3 + 1 : ℕ) : ℤ) := by
      push_cast
      rw [htsq]
      ring
    exact_mod_cast hz
  have h3_qm : 3 ∣ u ^ 2 - u + 1 := by
    have h3_u3 : (u ^ 3 + 1) % 3 = 0 := by omega
    have hmod3 : ((u % 3) ^ 3 + 1) % 3 = 0 := by
      calc
        ((u % 3) ^ 3 + 1) % 3 = (u ^ 3 + 1) % 3 := ((Nat.mod_modEq u 3).pow 3).add_right 1
        _ = 0 := h3_u3
    have hru : u % 3 < 3 := Nat.mod_lt u (by norm_num)
    have hru2 : u % 3 = 2 := by
      revert hmod3
      generalize u % 3 = r at hru
      interval_cases r <;> decide
    have hge : u ≤ u ^ 2 := by nlinarith
    have hqmod : ((u ^ 2 - u + 1) + u) % 3 = (u ^ 2 + 1) % 3 := by
      congr 1
      omega
    have hsqmod : (u ^ 2 + 1) % 3 = 2 := by
      calc
        (u ^ 2 + 1) % 3 = ((u % 3) ^ 2 + 1) % 3 :=
          (((Nat.mod_modEq u 3).pow 2).add_right 1).symm
        _ = 2 := by rw [hru2]; norm_num
    omega
  obtain ⟨Q, hQ⟩ := h3_qm
  have hnot3Q : ¬ 3 ∣ Q := by
    intro ⟨k, hk⟩
    exact not_nine_dvd_cyclotomic_minus u ⟨k, by rw [hQ, hk]; ring⟩
  have hnot2Q : ¬ 2 ∣ Q := by
    intro ⟨k, hk⟩
    have hge : u ≤ u ^ 2 := by nlinarith
    have hr2 : u % 2 < 2 := Nat.mod_lt u (by norm_num)
    have hpar : ((u % 2) ^ 2 + 1) % 2 = u % 2 := by
      calc
        ((u % 2) ^ 2 + 1) % 2 = (u ^ 2 + 1) % 2 := ((Nat.mod_modEq u 2).pow 2).add_right 1
        _ = u % 2 := by omega
    revert hpar
    generalize u % 2 = r at hr2
    interval_cases r <;> decide
  have hcop_u1_Q : Nat.Coprime (u + 1) Q := by
    by_contra hnc
    obtain ⟨p, hp, hpu1, hpQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hrel : (u + 1) * (u - 2) + 3 = 3 * Q := by
      have hu2 : ((u - 2 : ℕ) : ℤ) = (u : ℤ) - 2 := Int.ofNat_sub (by omega)
      have htsq : ((u ^ 2 - u : ℕ) : ℤ) = (u : ℤ) ^ 2 - (u : ℤ) := Int.ofNat_sub (by nlinarith)
      have hz : ((u + 1 : ℕ) : ℤ) * ((u - 2 : ℕ) : ℤ) + 3 = ((u ^ 2 - u + 1 : ℕ) : ℤ) := by
        push_cast
        rw [hu2, htsq]
        ring
      have hnat : (u + 1) * (u - 2) + 3 = u ^ 2 - u + 1 := by exact_mod_cast hz
      omega
    have hp_lhs : p ∣ (u + 1) * (u - 2) := dvd_mul_of_dvd_left hpu1 (u - 2)
    have hp_rhs : p ∣ 3 * Q := dvd_mul_of_dvd_right hpQ 3
    rw [← hrel] at hp_rhs
    have hp3 : p ∣ 3 := (Nat.dvd_add_right hp_lhs).mp hp_rhs
    have heq3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
    exact hnot3Q (heq3 ▸ hpQ)
  have hcop_bQ : Nat.Coprime (b₁ * b₂) Q := by
    by_contra hnc
    obtain ⟨p, hp, hpb, hpQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hp_ne2 : p ≠ 2 := fun h2 => hnot2Q (h2 ▸ hpQ)
    have hp_ne3 : p ≠ 3 := fun h3 => hnot3Q (h3 ▸ hpQ)
    have hp_ne4 : p ≠ 4 := by
      intro h4
      subst h4
      norm_num at hp
    exact hno5 ⟨p, hp, by omega, hpb⟩
  have hcop_b1Q : Nat.Coprime b₁ Q :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_right b₁ b₂) hcop_bQ
  have hcop_b2Q : Nat.Coprime b₂ Q :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_left b₂ b₁) hcop_bQ
  have hcop_3Q : Nat.Coprime 3 Q := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnot3Q
  have hcop_all : Nat.Coprime Q (3 * b₁ ^ 2 * b₂ * (u + 1)) := by
    refine (Nat.Coprime.mul_left ?_ hcop_u1_Q).symm
    refine Nat.Coprime.mul_left ?_ hcop_b2Q
    exact Nat.Coprime.mul_left hcop_3Q (hcop_b1Q.pow_left 2)
  have hcube_prod : Q * (3 * b₁ ^ 2 * b₂ * (u + 1)) = (b₁ ^ 2 * b₂ ^ 2 * v) ^ 3 := by
    calc
      Q * (3 * b₁ ^ 2 * b₂ * (u + 1))
          = b₁ ^ 2 * b₂ * ((u + 1) * (3 * Q)) := by ring
      _ = b₁ ^ 2 * b₂ * ((u + 1) * (u ^ 2 - u + 1)) := by rw [← hQ]
      _ = b₁ ^ 2 * b₂ * (u ^ 3 + 1) := by rw [hfac]
      _ = b₁ ^ 2 * b₂ * (b₁ ^ 4 * b₂ ^ 5 * v ^ 3) := by rw [hu_eq]
      _ = (b₁ ^ 2 * b₂ ^ 2 * v) ^ 3 := by ring
  have hunit : IsUnit (GCDMonoid.gcd Q (3 * b₁ ^ 2 * b₂ * (u + 1))) := by
    change IsUnit (Nat.gcd Q (3 * b₁ ^ 2 * b₂ * (u + 1)))
    simp [hcop_all.gcd_eq_one]
  obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow hunit hcube_prod
  exact cyclotomic_minus_ne_three_mul_cube u y hu_gt2 (by rw [hQ, hy])

lemma excl_high_of_eq {a₁ a₂ u v : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hu : 0 < u)
    (hv_eq : a₁ ^ 4 * a₂ ^ 5 * u ^ 3 + 1 = v ^ 3)
    (h3a : 3 ∣ a₁ * a₂) : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ a₁ * a₂ := by
  by_contra hno5
  have hv_gt1 : 1 < v := by
    have hlhs_pos : 0 < a₁ ^ 4 * a₂ ^ 5 * u ^ 3 := by positivity
    by_contra hle1
    interval_cases v <;> norm_num at hv_eq <;> omega
  have hv_ge1 : 1 ≤ v ^ 3 := Nat.one_le_pow 3 v (by omega)
  have hv_sub : v ^ 3 - 1 = a₁ ^ 4 * a₂ ^ 5 * u ^ 3 := by omega
  have hfac : (v - 1) * (v ^ 2 + v + 1) = v ^ 3 - 1 := by
    have hv1 : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := Int.ofNat_sub (by omega)
    have hv3 : ((v ^ 3 - 1 : ℕ) : ℤ) = (v : ℤ) ^ 3 - 1 := Int.ofNat_sub hv_ge1
    have hz : ((v - 1 : ℕ) : ℤ) * ((v ^ 2 + v + 1 : ℕ) : ℤ) = ((v ^ 3 - 1 : ℕ) : ℤ) := by
      push_cast
      rw [hv1, hv3]
      ring
    exact_mod_cast hz
  have h81_v3 : 81 ∣ v ^ 3 - 1 := by
    rw [hv_sub]
    exact dvd_mul_of_dvd_left (eighty_one_dvd_weights h3a) (u ^ 3)
  have h3_qp : 3 ∣ v ^ 2 + v + 1 := by
    have h3_sub : (v ^ 3 - 1) % 3 = 0 := by omega
    have hmod3 : (v % 3) ^ 3 % 3 = 1 := by
      calc
        (v % 3) ^ 3 % 3 = v ^ 3 % 3 := (Nat.mod_modEq v 3).pow 3
        _ = 1 := by omega
    have hrv : v % 3 < 3 := Nat.mod_lt v (by norm_num)
    have hrv1 : v % 3 = 1 := by
      revert hmod3
      generalize v % 3 = r at hrv
      interval_cases r <;> decide
    have hqp_mod : (v ^ 2 + v + 1) % 3 = 0 := by
      calc
        (v ^ 2 + v + 1) % 3 = ((v % 3) ^ 2 + (v % 3) + 1) % 3 :=
          (((Nat.mod_modEq v 3).pow 2).add (Nat.mod_modEq v 3) |>.add_right 1).symm
        _ = 0 := by rw [hrv1]; norm_num
    exact Nat.dvd_of_mod_eq_zero hqp_mod
  obtain ⟨Q, hQ⟩ := h3_qp
  have hnot3Q : ¬ 3 ∣ Q := by
    intro ⟨k, hk⟩
    exact not_nine_dvd_cyclotomic_plus v ⟨k, by rw [hQ, hk]; ring⟩
  have hnot2Q : ¬ 2 ∣ Q := by
    intro ⟨k, hk⟩
    have h3Q_even : (v ^ 2 + v + 1) % 2 = 0 := by omega
    have hqp2 : ((v % 2) ^ 2 + (v % 2) + 1) % 2 = 0 := by
      calc
        ((v % 2) ^ 2 + (v % 2) + 1) % 2 = (v ^ 2 + v + 1) % 2 :=
          ((Nat.mod_modEq v 2).pow 2).add (Nat.mod_modEq v 2) |>.add_right 1
        _ = 0 := h3Q_even
    have hr2 : v % 2 < 2 := Nat.mod_lt v (by norm_num)
    revert hqp2
    generalize v % 2 = r at hr2
    interval_cases r <;> decide
  have hcop_v1_Q : Nat.Coprime (v - 1) Q := by
    by_contra hnc
    obtain ⟨p, hp, hpv1, hpQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hrel : (v - 1) * (v + 2) + 3 = 3 * Q := by
      have hv1 : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := Int.ofNat_sub (by omega)
      have hz : ((v - 1 : ℕ) : ℤ) * ((v + 2 : ℕ) : ℤ) + 3 = ((v ^ 2 + v + 1 : ℕ) : ℤ) := by
        push_cast
        rw [hv1]
        ring
      have hnat : (v - 1) * (v + 2) + 3 = v ^ 2 + v + 1 := by exact_mod_cast hz
      omega
    have hp_lhs : p ∣ (v - 1) * (v + 2) := dvd_mul_of_dvd_left hpv1 (v + 2)
    have hp_rhs : p ∣ 3 * Q := dvd_mul_of_dvd_right hpQ 3
    rw [← hrel] at hp_rhs
    have hp3 : p ∣ 3 := (Nat.dvd_add_right hp_lhs).mp hp_rhs
    have heq3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
    exact hnot3Q (heq3 ▸ hpQ)
  have hcop_aQ : Nat.Coprime (a₁ * a₂) Q := by
    by_contra hnc
    obtain ⟨p, hp, hpa, hpQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hp_ne2 : p ≠ 2 := fun h2 => hnot2Q (h2 ▸ hpQ)
    have hp_ne3 : p ≠ 3 := fun h3 => hnot3Q (h3 ▸ hpQ)
    have hp_ne4 : p ≠ 4 := by
      intro h4
      subst h4
      norm_num at hp
    exact hno5 ⟨p, hp, by omega, hpa⟩
  have hcop_a1Q : Nat.Coprime a₁ Q :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_right a₁ a₂) hcop_aQ
  have hcop_a2Q : Nat.Coprime a₂ Q :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_left a₂ a₁) hcop_aQ
  have hcop_3Q : Nat.Coprime 3 Q := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnot3Q
  have hcop_all : Nat.Coprime Q (3 * a₁ ^ 2 * a₂ * (v - 1)) := by
    refine (Nat.Coprime.mul_left ?_ hcop_v1_Q).symm
    refine Nat.Coprime.mul_left ?_ hcop_a2Q
    exact Nat.Coprime.mul_left hcop_3Q (hcop_a1Q.pow_left 2)
  have hcube_prod : Q * (3 * a₁ ^ 2 * a₂ * (v - 1)) = (a₁ ^ 2 * a₂ ^ 2 * u) ^ 3 := by
    calc
      Q * (3 * a₁ ^ 2 * a₂ * (v - 1))
          = a₁ ^ 2 * a₂ * ((v - 1) * (3 * Q)) := by ring
      _ = a₁ ^ 2 * a₂ * ((v - 1) * (v ^ 2 + v + 1)) := by rw [← hQ]
      _ = a₁ ^ 2 * a₂ * (v ^ 3 - 1) := by rw [hfac]
      _ = a₁ ^ 2 * a₂ * (a₁ ^ 4 * a₂ ^ 5 * u ^ 3) := by rw [hv_sub]
      _ = (a₁ ^ 2 * a₂ ^ 2 * u) ^ 3 := by ring
  have hunit : IsUnit (GCDMonoid.gcd Q (3 * a₁ ^ 2 * a₂ * (v - 1))) := by
    change IsUnit (Nat.gcd Q (3 * a₁ ^ 2 * a₂ * (v - 1)))
    simp [hcop_all.gcd_eq_one]
  obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow hunit hcube_prod
  exact cyclotomic_plus_ne_three_mul_cube v y hv_gt1 (by rw [hQ, hy])

/-- Converse certifying losslessness: every witness to `R3.H1.R1.H2` yields a canonical squarefree
core tuple satisfying `H2` and all its `FLT(3)` and modular exclusions. -/
theorem unconstrained_thue_of_h2
    (h : OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1.H2) : H2 := by
  obtain ⟨A, B, X, Y, hA, hB, hX, hY, hcopAB, hArad, hBrad, hthue⟩ := h
  obtain ⟨a₁, a₂, u, ha₁, ha₂, hu, hsfa₁, hsfa₂, hcopa, hAeq, hXeq⟩ :=
    cubefree_decomp hA hX hArad
  obtain ⟨b₁, b₂, v, hb₁, hb₂, hv, hsfb₁, hsfb₂, hcopb, hBeq, hYeq⟩ :=
    cubefree_decomp hB hY hBrad
  have ha12_dvd_A : a₁ * a₂ ∣ A := by
    rw [hAeq]
    exact ⟨a₂, by ring⟩
  have hb12_dvd_B : b₁ * b₂ ∣ B := by
    rw [hBeq]
    exact ⟨b₂, by ring⟩
  have hcop_ab : Nat.Coprime (a₁ * a₂) (b₁ * b₂) :=
    Nat.Coprime.coprime_dvd_left ha12_dvd_A (Nat.Coprime.coprime_dvd_right hb12_dvd_B hcopAB)
  have heq_thue : a₁ ^ 4 * a₂ ^ 5 * u ^ 3 + 1 = b₁ ^ 4 * b₂ ^ 5 * v ^ 3 := by
    calc
      a₁ ^ 4 * a₂ ^ 5 * u ^ 3 + 1
          = (a₁ * a₂ ^ 2) * (a₁ * a₂ * u) ^ 3 + 1 := by ring
      _ = A * X ^ 3 + 1 := by rw [← hAeq, ← hXeq]
      _ = B * Y ^ 3 := hthue
      _ = (b₁ * b₂ ^ 2) * (b₁ * b₂ * v) ^ 3 := by rw [hBeq, hYeq]
      _ = b₁ ^ 4 * b₂ ^ 5 * v ^ 3 := by ring
  have hgt1 : 1 < a₁ * a₂ * b₁ * b₂ := by
    have hpos_prod : 0 < a₁ * a₂ * b₁ * b₂ := by positivity
    by_contra hle1
    have heq1 : a₁ * a₂ * b₁ * b₂ = 1 := by omega
    have hab1 : (a₁ * a₂) * (b₁ * b₂) = 1 := by linarith
    have ha_one : a₁ * a₂ = 1 := Nat.eq_one_of_mul_eq_one_right hab1
    have hb_one : b₁ * b₂ = 1 := Nat.eq_one_of_mul_eq_one_left hab1
    have ha1_1 : a₁ = 1 := Nat.eq_one_of_mul_eq_one_right ha_one
    have ha2_1 : a₂ = 1 := Nat.eq_one_of_mul_eq_one_left ha_one
    have hb1_1 : b₁ = 1 := Nat.eq_one_of_mul_eq_one_right hb_one
    have hb2_1 : b₂ = 1 := Nat.eq_one_of_mul_eq_one_left hb_one
    rw [ha1_1, ha2_1, hb1_1, hb2_1] at heq_thue
    simp only [one_pow, one_mul] at heq_thue
    exact no_consecutive_cubes u v hu heq_thue
  have hexcl_low : a₁ * a₂ = 1 → 3 ∣ b₁ * b₂ → ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ b₁ * b₂ := by
    intro ha_one h3b
    have ha1_1 : a₁ = 1 := Nat.eq_one_of_mul_eq_one_right ha_one
    have ha2_1 : a₂ = 1 := Nat.eq_one_of_mul_eq_one_left ha_one
    exact excl_low_of_eq (by simpa [ha1_1, ha2_1] using heq_thue) h3b
  have hexcl_high : b₁ * b₂ = 1 → 3 ∣ a₁ * a₂ → ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ a₁ * a₂ := by
    intro hb_one h3a
    have hb1_1 : b₁ = 1 := Nat.eq_one_of_mul_eq_one_right hb_one
    have hb2_1 : b₂ = 1 := Nat.eq_one_of_mul_eq_one_left hb_one
    exact excl_high_of_eq ha₁ ha₂ hu (by simpa [hb1_1, hb2_1] using heq_thue) h3a
  have hmod9_a : 3 ∣ a₁ * a₂ → (b₁ * b₂ ^ 2) % 9 = 1 ∨ (b₁ * b₂ ^ 2) % 9 = 8 := by
    intro h3a
    have h9 : 9 ∣ a₁ ^ 4 * a₂ ^ 5 * u ^ 3 :=
      dvd_mul_of_dvd_left (dvd_trans (by norm_num : 9 ∣ 81) (eighty_one_dvd_weights h3a)) (u ^ 3)
    have hrhs1 : ((b₁ * b₂ ^ 2) * (b₁ * b₂ * v) ^ 3) % 9 = 1 := by
      have hid : (b₁ * b₂ ^ 2) * (b₁ * b₂ * v) ^ 3 = b₁ ^ 4 * b₂ ^ 5 * v ^ 3 := by ring
      rw [hid, ← heq_thue]
      omega
    exact mod9_inv_cube (Or.inl hrhs1)
  have hmod9_b : 3 ∣ b₁ * b₂ → (a₁ * a₂ ^ 2) % 9 = 1 ∨ (a₁ * a₂ ^ 2) % 9 = 8 := by
    intro h3b
    have h9 : 9 ∣ b₁ ^ 4 * b₂ ^ 5 * v ^ 3 :=
      dvd_mul_of_dvd_left (dvd_trans (by norm_num : 9 ∣ 81) (eighty_one_dvd_weights h3b)) (v ^ 3)
    have hrhs_pos : 0 < b₁ ^ 4 * b₂ ^ 5 * v ^ 3 := by positivity
    have hlhs8 : ((a₁ * a₂ ^ 2) * (a₁ * a₂ * u) ^ 3) % 9 = 8 := by
      have hid : (a₁ * a₂ ^ 2) * (a₁ * a₂ * u) ^ 3 = a₁ ^ 4 * a₂ ^ 5 * u ^ 3 := by ring
      rw [hid]
      omega
    exact mod9_inv_cube (Or.inr hlhs8)
  have hmod16_a : 2 ∣ a₁ * a₂ → (b₁ ^ 4 * b₂ ^ 5 * v ^ 3) % 16 = 1 := by
    intro h2a
    have h16 : 16 ∣ a₁ ^ 4 * a₂ ^ 5 * u ^ 3 :=
      dvd_mul_of_dvd_left (sixteen_dvd_weights h2a) (u ^ 3)
    rw [← heq_thue]
    omega
  have hmod16_b : 2 ∣ b₁ * b₂ → (a₁ ^ 4 * a₂ ^ 5 * u ^ 3) % 16 = 15 := by
    intro h2b
    have h16 : 16 ∣ b₁ ^ 4 * b₂ ^ 5 * v ^ 3 :=
      dvd_mul_of_dvd_left (sixteen_dvd_weights h2b) (v ^ 3)
    have hrhs_pos : 0 < b₁ ^ 4 * b₂ ^ 5 * v ^ 3 := by positivity
    omega
  exact ⟨a₁, a₂, b₁, b₂, u, v, ha₁, ha₂, hb₁, hb₂, hu, hv, hsfa₁, hsfa₂, hsfb₁, hsfb₂,
    hcop_ab, hcopa, hcopb, hgt1, heq_thue, hexcl_low, hexcl_high,
    hmod9_a, hmod9_b, hmod16_a, hmod16_b⟩

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1.H2 := by
  rintro hRecon ⟨a₁, a₂, b₁, b₂, u, v, ha₁, ha₂, hb₁, hb₂, hu, hv, hsfa₁, hsfa₂, hsfb₁, hsfb₂,
    hcop_ab, hcopa, hcopb, _, heq_thue, _, _, _, _, _, _⟩
  obtain ⟨hcopAB, hArad, hBrad⟩ :=
    hRecon a₁ a₂ b₁ b₂ u v ha₁ ha₂ hb₁ hb₂ hu hv hsfa₁ hsfa₂ hsfb₁ hsfb₂ hcop_ab hcopa hcopb
  refine ⟨a₁ * a₂ ^ 2, b₁ * b₂ ^ 2, a₁ * a₂ * u, b₁ * b₂ * v,
    by positivity, by positivity, by positivity, by positivity, hcopAB, hArad, hBrad, ?_⟩
  calc
    (a₁ * a₂ ^ 2) * (a₁ * a₂ * u) ^ 3 + 1
        = a₁ ^ 4 * a₂ ^ 5 * u ^ 3 + 1 := by ring
    _ = b₁ ^ 4 * b₂ ^ 5 * v ^ 3 := heq_thue
    _ = (b₁ * b₂ ^ 2) * (b₁ * b₂ * v) ^ 3 := by ring

end OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1_H2_R1
