import FormalConjectures.ErdosProblems.«242»
import Mathlib

/-!
Reduction R2 for Erdős Problem 242 (Schinzel's generalization):
Strong induction on the numerator `a` reduces `a / n` to coprime pairs
`Nat.Coprime a n` (whenever `g = gcd(a, n) > 1`, `a / n = (a / g) / (n / g)`
with `a / g < a`), and the complementary divisor-pair lemma eliminates every
denominator `n > a` having two divisors `u < v` with `a ∣ u + v`.
-/

open Filter

namespace OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2

/-- Hard core: for `a ≥ 4`, eventually all `n` coprime to `a` with no
complementary divisor pair `u < v` (`u ∣ n`, `v ∣ n`, `a ∣ u + v`) have a
3-term Egyptian fraction representation of `a / n`. -/
def H1 : Prop :=
  ∀ a : ℕ, 4 ≤ a →
    ∀ᶠ n : ℕ in atTop,
      Nat.Coprime a n →
      (∀ u v : ℕ, u ∣ n → v ∣ n → u < v → ¬ (a ∣ u + v)) →
      ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
        (a / n : ℚ) = 1 / x + 1 / y + 1 / z

/-- Complementary divisor-pair lemma: whenever `0 < a < n` and `n` has
divisors `u < v` with `a ∣ u + v`, `a / n` is a sum of 3 distinct unit
fractions (provable by splitting the 2-term decomposition). -/
def H2 : Prop :=
  ∀ a n : ℕ, 0 < a → a < n →
    (∃ u v : ℕ, u ∣ n ∧ v ∣ n ∧ u < v ∧ a ∣ u + v) →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (a / n : ℚ) = 1 / x + 1 / y + 1 / z

/-- Base cases `1 ≤ a ≤ 3` (provable directly). -/
def H3 : Prop :=
  ∀ a : ℕ, 1 ≤ a → a ≤ 3 →
    ∀ᶠ n : ℕ in atTop,
      ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
        (a / n : ℚ) = 1 / x + 1 / y + 1 / z

section Proof

private theorem rep_of_div {a n g : ℕ} (hg : 0 < g) (hga : g ∣ a) (hgn : g ∣ n)
    (h : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      ((a / g : ℕ) / (n / g : ℕ) : ℚ) = 1 / x + 1 / y + 1 / z) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (a / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨x, y, z, hx, hxy, hyz, hEq⟩ := h
  refine ⟨x, y, z, hx, hxy, hyz, ?_⟩
  have ha : (a : ℚ) = (g : ℚ) * ((a / g : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hga).symm
  have hn : (n : ℚ) = (g : ℚ) * ((n / g : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hgn).symm
  have hgq : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ha, hn, mul_div_mul_left _ _ hgq]
  exact hEq

private theorem bound_divisors (a : ℕ) (ha : 0 < a)
    (ih : ∀ a' : ℕ, 0 < a' → a' < a →
      ∀ᶠ n' : ℕ in atTop, ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
        (a' / n' : ℚ) = 1 / x + 1 / y + 1 / z) :
    ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ g : ℕ, 2 ≤ g → g ≤ m → g ∣ a → g ∣ n →
        ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
          (a / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  intro m
  induction m with
  | zero =>
      exact ⟨0, fun _ _ g hg h0 => by omega⟩
  | succ k ihk =>
      obtain ⟨Nk, hNk⟩ := ihk
      by_cases hdiv : (k + 1) ∣ a ∧ 2 ≤ k + 1
      · have hpos : 0 < a / (k + 1) := by
          rcases hdiv.1 with ⟨q, hq⟩
          have hqpos : 0 < q := by
            rcases Nat.eq_zero_or_pos q with rfl | hp
            · simp at hq; omega
            · exact hp
          have hdiv_eq : a / (k + 1) = q := by
            rw [hq, Nat.mul_div_cancel_left _ (by omega)]
          omega
        have hlt : a / (k + 1) < a := Nat.div_lt_self ha (by omega)
        obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (ih (a / (k + 1)) hpos hlt)
        refine ⟨max Nk ((k + 1) * N1), fun n hn g hg2 hgle hga hgn => ?_⟩
        by_cases hgk : g ≤ k
        · exact hNk n (Nat.le_trans (Nat.le_max_left _ _) hn) g hg2 hgk hga hgn
        · have hgeq : g = k + 1 := by omega
          subst hgeq
          have hn1 : N1 ≤ n / (k + 1) := by
            have hle : (k + 1) * N1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
            exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hle)
          exact rep_of_div (by omega) hga hgn (hN1 (n / (k + 1)) hn1)
      · refine ⟨Nk, fun n hn g hg2 hgle hga hgn => ?_⟩
        have hgk : g ≤ k := by
          by_cases h : g ≤ k
          · exact h
          · have hgeq : g = k + 1 := by omega
            subst hgeq
            exact False.elim (hdiv ⟨hga, hg2⟩)
        exact hNk n hn g hg2 hgk hga hgn

theorem main :
    H1 → H2 → H3 → type_of% @Erdos242.erdos_242.variants.schinzel_generalization := by
  classical
  intro h1 h2 h3 a
  refine Nat.strongRecOn (motive := fun a => 0 < a →
    ∀ᶠ n : ℕ in atTop, ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (a / n : ℚ) = 1 / x + 1 / y + 1 / z) a ?_
  intro a ih ha
  by_cases h4 : 4 ≤ a
  · obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (h1 a h4)
    obtain ⟨Ndiv, hNdiv⟩ := bound_divisors a ha (fun a' ha' hlt => ih a' hlt ha') a
    refine Filter.eventually_atTop.mpr ⟨max (a + 1) (max N1 Ndiv), fun n hn => ?_⟩
    have hna : a < n := by
      have := Nat.le_trans (Nat.le_max_left _ _) hn; omega
    have hn1 : N1 ≤ n :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hnd : Ndiv ≤ n :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hn)
    by_cases hcop : Nat.Coprime a n
    · by_cases hpair : ∃ u v : ℕ, u ∣ n ∧ v ∣ n ∧ u < v ∧ a ∣ u + v
      · exact h2 a n ha hna hpair
      · apply hN1 n hn1 hcop
        intro u v hu hv huv hdiv
        exact hpair ⟨u, v, hu, hv, huv, hdiv⟩
    · have hgpos : 0 < Nat.gcd a n := Nat.gcd_pos_of_pos_left n ha
      have hgcd_ne : Nat.gcd a n ≠ 1 := hcop
      have hg2 : 2 ≤ Nat.gcd a n := by omega
      have hgle : Nat.gcd a n ≤ a := Nat.le_of_dvd ha (Nat.gcd_dvd_left a n)
      exact hNdiv n hnd (Nat.gcd a n) hg2 hgle (Nat.gcd_dvd_left a n) (Nat.gcd_dvd_right a n)
  · exact h3 a (by omega) (by omega)

theorem converse :
    (type_of% @Erdos242.erdos_242.variants.schinzel_generalization) → H1 := by
  intro h a ha
  filter_upwards [h a (by omega)] with n hn _ _
  exact hn

end Proof

end OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2
