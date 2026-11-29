import OMAStatements.S_oeis_a325690

/-!
# Proof of OEIS A325690 (Colin Barker's recurrence and generating function)

We prove that the sequence `a n` counting length-3 integer partitions `x ≥ y ≥ z ≥ 1` of `n`
with `x ≠ y + z` satisfies the closed form
`a n = (n ^ 2 + 6) / 12 - (if n % 2 = 0 then n / 4 else 0)`,
from which both the linear recurrence for `n > 8` and the rational generating function identity
in `PowerSeries ℤ` follow directly.
-/

namespace OMA.P_oeis_a325690

open OMA.S_oeis_a325690

/-- All length-3 partitions `x ≥ y ≥ z ≥ 1` of `n`. -/
private def p3Finset (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun t =>
    t.1 + t.2.1 + t.2.2 = n ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1

/-- Length-3 partitions `x ≥ y ≥ z ≥ 1` of `n` with `x = y + z`. -/
private def eq3Finset (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun t =>
    t.1 + t.2.1 + t.2.2 = n ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1 ∧ t.1 = t.2.1 + t.2.2

private lemma card_eq3_add_a (n : ℕ) : (eq3Finset n).card + a n = (p3Finset n).card := by
  have h1 : eq3Finset n = (p3Finset n).filter fun t => t.1 = t.2.1 + t.2.2 := by
    ext t
    simp only [eq3Finset, p3Finset, Finset.mem_filter]
    tauto
  have h2 : a n = ((p3Finset n).filter fun t => ¬ (t.1 = t.2.1 + t.2.2)).card := by
    unfold a
    congr 1
    ext t
    simp only [p3Finset, Finset.mem_filter, ne_eq]
    tauto
  rw [h1, h2, Finset.card_filter_add_card_filter_not]

private lemma card_eq3 (n : ℕ) : (eq3Finset n).card = if n % 2 = 0 then n / 4 else 0 := by
  split_ifs with h
  · have hbij : (Finset.Icc 1 (n / 4)).card = (eq3Finset n).card := by
      refine Finset.card_nbij (fun z => (n / 2, n / 2 - z, z)) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_coe, Finset.mem_Icc] at hz
        simp only [Finset.mem_coe, eq3Finset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
      · intro z₁ _ z₂ _ heq
        exact congrArg (fun t => t.2.2) heq
      · intro t ht
        simp only [Finset.mem_coe, eq3Finset, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc] at ht
        refine ⟨t.2.2, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_Icc]
          omega
        · ext <;> dsimp <;> omega
    rw [← hbij, Nat.card_Icc]
    omega
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro t ht
    simp only [eq3Finset, Finset.mem_filter] at ht
    omega

private lemma card_p3_step (n : ℕ) : (p3Finset (n + 3)).card = (p3Finset n).card + (n + 2) / 2 := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := p3Finset (n + 3))
    (p := fun t : ℕ × ℕ × ℕ => t.2.2 = 1)
  have h_one : ((p3Finset (n + 3)).filter fun t => t.2.2 = 1).card = (n + 2) / 2 := by
    have hbij : (Finset.Icc 1 ((n + 2) / 2)).card =
        ((p3Finset (n + 3)).filter fun t => t.2.2 = 1).card := by
      refine Finset.card_nbij (fun y => (n + 2 - y, y, 1)) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_Icc] at hy
        simp only [Finset.mem_coe, p3Finset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
          by omega, by omega, by omega⟩, trivial⟩
      · intro y₁ _ y₂ _ heq
        exact congrArg (fun t => t.2.1) heq
      · intro t ht
        simp only [Finset.mem_coe, p3Finset, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc] at ht
        refine ⟨t.2.1, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_Icc]
          omega
        · ext <;> dsimp <;> omega
    rw [← hbij, Nat.card_Icc]
    omega
  have h_gt : ((p3Finset (n + 3)).filter fun t => ¬ (t.2.2 = 1)).card = (p3Finset n).card := by
    symm
    refine Finset.card_nbij (fun t => (t.1 + 1, t.2.1 + 1, t.2.2 + 1)) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe, p3Finset, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at ht ⊢
      omega
    · intro t₁ _ t₂ _ heq
      ext
      · exact Nat.succ.inj (congrArg (fun t => t.1) heq)
      · exact Nat.succ.inj (congrArg (fun t => t.2.1) heq)
      · exact Nat.succ.inj (congrArg (fun t => t.2.2) heq)
    · intro t ht
      simp only [Finset.mem_coe, p3Finset, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at ht
      refine ⟨(t.1 - 1, t.2.1 - 1, t.2.2 - 1), ?_, ?_⟩
      · simp only [Finset.mem_coe, p3Finset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
      · ext <;> dsimp <;> omega
  omega

private lemma sq_add_six_div_twelve_step (n : ℕ) :
    ((n + 3) ^ 2 + 6) / 12 = (n ^ 2 + 6) / 12 + (n + 2) / 2 := by
  set q := n / 12
  set r := n % 12
  have hn : n = 12 * q + r := by omega
  have hr : r < 12 := Nat.mod_lt n (by decide)
  have h1 : (12 * q + r) ^ 2 + 6 = 12 * (12 * q ^ 2 + 2 * q * r) + (r ^ 2 + 6) := by ring
  have h2 : (12 * q + r + 3) ^ 2 + 6 =
      12 * (12 * q ^ 2 + 2 * q * (r + 3)) + ((r + 3) ^ 2 + 6) := by ring
  have h3 : 12 * q + r + 2 = 2 * (6 * q) + (r + 2) := by ring
  have hlin : 12 * q ^ 2 + 2 * q * (r + 3) = 12 * q ^ 2 + 2 * q * r + 6 * q := by ring
  rw [hn, h1, h2, h3, Nat.mul_add_div (by decide), Nat.mul_add_div (by decide),
    Nat.mul_add_div (by decide), hlin]
  have hrem : ((r + 3) ^ 2 + 6) / 12 = (r ^ 2 + 6) / 12 + (r + 2) / 2 := by
    interval_cases r <;> decide
  omega

private lemma card_p3 (n : ℕ) : (p3Finset n).card = (n ^ 2 + 6) / 12 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h3 : n < 3
    · have hempty : p3Finset n = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        simp only [p3Finset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
        omega
      rw [hempty, Finset.card_empty]
      interval_cases n <;> decide
    · have hn : n = (n - 3) + 3 := by omega
      rw [hn, card_p3_step, ih (n - 3) (by omega), sq_add_six_div_twelve_step]

private lemma a_cast (n : ℕ) :
    (a n : ℤ) = ((n ^ 2 + 6) / 12 : ℕ) - (if n % 2 = 0 then (n / 4 : ℕ) else 0) := by
  have h := card_eq3_add_a n
  rw [card_eq3, card_p3] at h
  split_ifs at h ⊢ <;> omega

private lemma a_mod12 (q k : ℕ) :
    (a (12 * q + k) : ℤ) =
      (12 * q ^ 2 + 2 * q * k + (k ^ 2 + 6) / 12 : ℕ) -
        (if k % 2 = 0 then (3 * q + k / 4 : ℕ) else 0) := by
  rw [a_cast]
  have hsq : (12 * q + k) ^ 2 + 6 = 12 * (12 * q ^ 2 + 2 * q * k) + (k ^ 2 + 6) := by ring
  have hdiv : ((12 * q + k) ^ 2 + 6) / 12 = 12 * q ^ 2 + 2 * q * k + (k ^ 2 + 6) / 12 := by
    rw [hsq, Nat.mul_add_div (by decide)]
  have hmod : (12 * q + k) % 2 = k % 2 := by omega
  have h4 : (12 * q + k) / 4 = 3 * q + k / 4 := by omega
  rw [hdiv, hmod, h4]

private lemma a_recurrence (n : ℕ) (hn : 8 < n) :
    (a n : ℤ) = a (n - 2) + a (n - 3) + a (n - 4) - a (n - 5) - a (n - 6) - a (n - 7) +
      a (n - 9) := by
  set m := n - 9
  have h2 : n - 7 = m + 2 := by omega
  have h3 : n - 6 = m + 3 := by omega
  have h4 : n - 5 = m + 4 := by omega
  have h5 : n - 4 = m + 5 := by omega
  have h6 : n - 3 = m + 6 := by omega
  have h7 : n - 2 = m + 7 := by omega
  have h9 : n = m + 9 := by omega
  rw [h2, h3, h4, h5, h6, h7, h9]
  set q := m / 12
  set r := m % 12
  have hm : m = 12 * q + r := by omega
  have hr : r < 12 := Nat.mod_lt m (by decide)
  rw [hm]
  have e9 : 12 * q + r + 9 = 12 * q + (r + 9) := by omega
  have e7 : 12 * q + r + 7 = 12 * q + (r + 7) := by omega
  have e6 : 12 * q + r + 6 = 12 * q + (r + 6) := by omega
  have e5 : 12 * q + r + 5 = 12 * q + (r + 5) := by omega
  have e4 : 12 * q + r + 4 = 12 * q + (r + 4) := by omega
  have e3 : 12 * q + r + 3 = 12 * q + (r + 3) := by omega
  have e2 : 12 * q + r + 2 = 12 * q + (r + 2) := by omega
  rw [e9, e7, e6, e5, e4, e3, e2]
  simp only [a_mod12]
  interval_cases r <;> norm_num <;> ring

open PowerSeries in
private lemma coeff_mul_X_pow_eq (f : PowerSeries ℤ) (k n : ℕ) :
    PowerSeries.coeff n (f * X ^ k) = if k ≤ n then PowerSeries.coeff (n - k) f else 0 := by
  rw [PowerSeries.coeff_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single (n - k, k)]
    · simp [PowerSeries.coeff_X_pow]
    · intro p hp hne
      simp at hp
      have hp2 : p.2 ≠ k := by
        intro h2
        apply hne
        ext <;> dsimp <;> omega
      simp [PowerSeries.coeff_X_pow, hp2]
    · intro hmem
      exfalso
      apply hmem
      simp
      omega
  · apply Finset.sum_eq_zero
    intro p hp
    simp at hp
    have hp2 : p.2 ≠ k := by omega
    simp [PowerSeries.coeff_X_pow, hp2]

open PowerSeries in
private lemma gf_eq :
    PowerSeries.mk (fun n => (a n : ℤ)) *
        ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2)) =
      X ^ 3 * (1 + X ^ 2 + X ^ 3 + X ^ 4) := by
  have hden :
      ((1 - X : PowerSeries ℤ) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2)) =
        1 - X ^ 2 - X ^ 3 - X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 - X ^ 9 := by ring
  have hnum :
      (X : PowerSeries ℤ) ^ 3 * (1 + X ^ 2 + X ^ 3 + X ^ 4) =
        X ^ 3 + X ^ 5 + X ^ 6 + X ^ 7 := by ring
  rw [hden, hnum]
  set f : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ))
  have hexp :
      f * (1 - X ^ 2 - X ^ 3 - X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 - X ^ 9) =
        f - f * X ^ 2 - f * X ^ 3 - f * X ^ 4 + f * X ^ 5 + f * X ^ 6 + f * X ^ 7 -
          f * X ^ 9 := by ring
  rw [hexp]
  ext n
  simp only [map_sub, map_add, coeff_mul_X_pow_eq, PowerSeries.coeff_X_pow, f,
    PowerSeries.coeff_mk]
  by_cases hn : 8 < n
  · have hrec := a_recurrence n hn
    have h2 : 2 ≤ n := by omega
    have h3 : 3 ≤ n := by omega
    have h4 : 4 ≤ n := by omega
    have h5 : 5 ≤ n := by omega
    have h6 : 6 ≤ n := by omega
    have h7 : 7 ≤ n := by omega
    have h9 : 9 ≤ n := by omega
    have hn3 : n ≠ 3 := by omega
    have hn5 : n ≠ 5 := by omega
    have hn6 : n ≠ 6 := by omega
    have hn7 : n ≠ 7 := by omega
    simp only [h2, h3, h4, h5, h6, h7, h9, hn3, hn5, hn6, hn7, ↓reduceIte]
    linarith
  · have hle : n ≤ 8 := Nat.le_of_not_lt hn
    interval_cases n <;> simp only [a_cast] <;> norm_num

end OMA.P_oeis_a325690

theorem OMA.solution : type_of% @OMA.S_oeis_a325690.main := by
  exact ⟨OMA.P_oeis_a325690.a_recurrence, OMA.P_oeis_a325690.gf_eq⟩
