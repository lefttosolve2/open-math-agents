import OMAStatements.S_oeis_a079296

-- Reduction oeis-a079296.R1 of A079296: Primes ordered by decreasing value of the function p -> sqrt(q) - sqrt(p) where q is the next prime after p.
-- Credit: @para1lel
-- A gap either crosses a square or stays within one interval between squares.

namespace OMA.R_oeis_a079296_R1

open Filter

/-- Every large square has primes on both sides within a short square-root distance. -/
def H1 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
  (∃ r : ℕ, r.Prime ∧ (m : ℝ) - ε < Real.sqrt r ∧ Real.sqrt r < m) ∧
  (∃ s : ℕ, s.Prime ∧ (m : ℝ) < Real.sqrt s ∧ Real.sqrt s < (m : ℝ) + ε)

/-- Consecutive-prime gaps inside the block from `m²` to `(m+1)²` are `o(m)`. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
  ∀ p q : ℕ, p.Prime → q.Prime → p < q → m ^ 2 ≤ p → q < (m + 1) ^ 2 →
    (∀ r : ℕ, r.Prime → ¬ (p < r ∧ r < q)) → (q : ℝ) - p < ε * m

theorem no_prime_between_prime_indices (n r : ℕ) (hr : r.Prime) :
    ¬ (Nat.nth Nat.Prime n < r ∧ r < Nat.nth Nat.Prime (n + 1)) := by
  rintro ⟨hl, hu⟩
  rw [← Nat.nth_count hr] at hl hu
  have h₁ := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).1 hl
  have h₂ := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).1 hu
  omega

theorem lt_of_sqrt_nat_lt {p q : ℕ} (h : Real.sqrt p < Real.sqrt q) : p < q := by
  exact_mod_cast (Real.sqrt_lt_sqrt_iff (Nat.cast_nonneg p)).1 h

theorem gap_crossing_square {p q m : ℕ} {δ : ℝ}
    (hp : Real.sqrt p < m) (hq : (m : ℝ) ≤ Real.sqrt q)
    (hgap : ∀ r : ℕ, r.Prime → ¬ (p < r ∧ r < q))
    (hleft : ∃ r : ℕ, r.Prime ∧ (m : ℝ) - δ < Real.sqrt r ∧ Real.sqrt r < m)
    (hright : ∃ s : ℕ, s.Prime ∧ (m : ℝ) < Real.sqrt s ∧ Real.sqrt s < (m : ℝ) + δ) :
    Real.sqrt q - Real.sqrt p < 2 * δ := by
  obtain ⟨r, hr, hrl, hru⟩ := hleft
  obtain ⟨s, hs, hsl, hsu⟩ := hright
  have hpr : Real.sqrt r ≤ Real.sqrt p := by
    by_contra! h
    exact hgap r hr ⟨lt_of_sqrt_nat_lt h, lt_of_sqrt_nat_lt (hru.trans_le hq)⟩
  have hqs : Real.sqrt q ≤ Real.sqrt s := by
    by_contra! h
    exact hgap s hs ⟨lt_of_sqrt_nat_lt (hp.trans hsl), lt_of_sqrt_nat_lt h⟩
  linarith

theorem gap_within_square {p q m : ℕ} {ε : ℝ} (hpq : p ≤ q) (hp : m ^ 2 ≤ p)
    (hgap : (q : ℝ) - p < ε * m) : Real.sqrt q - Real.sqrt p < ε := by
  have hm : (m : ℝ) ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by exact_mod_cast hp)
  have hmono : Real.sqrt p ≤ Real.sqrt q := Real.sqrt_le_sqrt (by exact_mod_cast hpq)
  have hsum : (m : ℝ) ≤ Real.sqrt q + Real.sqrt p :=
    hm.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hprod : (Real.sqrt q - Real.sqrt p) * (Real.sqrt q + Real.sqrt p) = (q : ℝ) - p := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg p : (0 : ℝ) ≤ p),
      Real.sq_sqrt (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  by_contra! h
  have hle := mul_le_mul h hsum (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (sub_nonneg.mpr hmono)
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a079296.main := by
  intro hcross hwithin
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((hcross (ε / 2) (by positivity)).and (hwithin ε hε))
  filter_upwards [eventually_ge_atTop (M ^ 2)] with n hn
  let p := Nat.nth Nat.Prime n
  let q := Nat.nth Nat.Prime (n + 1)
  let m := Nat.sqrt p
  have hpq : p < q := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2 (Nat.lt_succ_self n)
  have hmp : M ≤ m := Nat.le_sqrt'.2 (hn.trans ((Nat.add_two_le_nth_prime n).trans' (by omega)))
  have hgap : ∀ r : ℕ, r.Prime → ¬ (p < r ∧ r < q) := no_prime_between_prime_indices n
  have hnonneg : 0 ≤ Real.sqrt q - Real.sqrt p :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast hpq.le))
  change dist (Real.sqrt q - Real.sqrt p) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  by_cases hq : q < (m + 1) ^ 2
  · have hp := Nat.sqrt_le' p
    exact gap_within_square hpq.le hp ((hM m hmp).2 p q (Nat.prime_nth_prime n)
      (Nat.prime_nth_prime (n + 1)) hpq hp hq hgap)
  · have hp : Real.sqrt p < ((m + 1 : ℕ) : ℝ) := by
      apply (Real.sqrt_lt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).2
      exact_mod_cast Nat.lt_succ_sqrt' p
    have hq' : ((m + 1 : ℕ) : ℝ) ≤ Real.sqrt q :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (le_of_not_gt hq))
    obtain ⟨hl, hu⟩ := (hM (m + 1) (by omega)).1
    have h := gap_crossing_square hp hq' hgap hl hu
    linarith

end OMA.R_oeis_a079296_R1
