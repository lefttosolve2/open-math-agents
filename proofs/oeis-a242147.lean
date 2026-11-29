import OMAStatements.S_oeis_a242147
import Mathlib

/-!
# Proof of OEIS A242147

We prove both conjectures in `OMA.S_oeis_a242147.main`:
1. The rational generating function with denominator `(1 - X)^9`.
2. The 9-th order linear recurrence for `n ≥ 10`.

## Method
Write `S = x 2 + x 3 + x 4 + x 5`. The three 6-element window inequalities decouple into:
- `x 2 + x 3 + x 4 + x 5 = S` (counted by `f4 n S`), and
- `x 0 + x 1 ≤ 3 * n - S`, `x 1 + x 6 ≤ 3 * n - S`, `x 6 + x 7 ≤ 3 * n - S`
  (counted by `g4 n (3 * n - S)`).

Both `f4 n S` and `g4 n M` admit explicit piecewise polynomial formulas on the three
intervals `[0, n]`, `[n, 2 * n]`, and `[2 * n, 3 * n]`. Summing their product over `S`
yields the exact degree-8 polynomial closed form for `a n` valid for all `n : ℕ`,
from which both the generating function identity and the recurrence follow immediately.
-/

namespace OMA.A242147Proof

open OMA.S_oeis_a242147

/-! ### Power sum identities -/

private lemma sum_pow_1 (m : ℕ) :
    (∑ j ∈ Finset.range m, (j : ℚ)) = ((m : ℚ) ^ 2 - m) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_pow_2 (m : ℕ) :
    (∑ j ∈ Finset.range m, (j : ℚ) ^ 2) = (2 * (m : ℚ) ^ 3 - 3 * m ^ 2 + m) / 6 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_pow_3 (m : ℕ) :
    (∑ j ∈ Finset.range m, (j : ℚ) ^ 3) = ((m : ℚ) ^ 4 - 2 * m ^ 3 + m ^ 2) / 4 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_pow_4 (m : ℕ) :
    (∑ j ∈ Finset.range m, (j : ℚ) ^ 4) =
      (6 * (m : ℚ) ^ 5 - 15 * m ^ 4 + 10 * m ^ 3 - m) / 30 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_pow_5 (m : ℕ) :
    (∑ j ∈ Finset.range m, (j : ℚ) ^ 5) =
      (2 * (m : ℚ) ^ 6 - 6 * m ^ 5 + 5 * m ^ 4 - m ^ 2) / 12 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_pow_6 (m : ℕ) :
    (∑ j ∈ Finset.range m, (j : ℚ) ^ 6) =
      (6 * (m : ℚ) ^ 7 - 21 * m ^ 6 + 21 * m ^ 5 - 7 * m ^ 3 + m) / 42 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_pow_7 (m : ℕ) :
    (∑ j ∈ Finset.range m, (j : ℚ) ^ 7) =
      (3 * (m : ℚ) ^ 8 - 12 * m ^ 7 + 14 * m ^ 6 - 7 * m ^ 4 + 2 * m ^ 2) / 24 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-! ### Combinatorial factorization -/

private def R (n : ℕ) : Finset ℕ := Finset.range (n + 1)

private def F2 (n S : ℕ) : Finset (ℕ × ℕ) :=
  (R n ×ˢ R n).filter (fun p => p.1 + p.2 = S)

private def f2 (n S : ℕ) : ℕ := (F2 n S).card

private def F4 (n S : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((R n ×ˢ R n) ×ˢ (R n ×ˢ R n)).filter (fun p => p.1.1 + p.1.2 + p.2.1 + p.2.2 = S)

private def f4 (n S : ℕ) : ℕ := (F4 n S).card

private def G4 (n M : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((R n ×ˢ R n) ×ˢ (R n ×ˢ R n)).filter
    (fun q => q.1.1 + q.1.2 ≤ M ∧ q.1.2 + q.2.1 ≤ M ∧ q.2.1 + q.2.2 ≤ M)

private def g4 (n M : ℕ) : ℕ := (G4 n M).card

private lemma mem_R {n x : ℕ} : x ∈ R n ↔ x ≤ n := by
  simp [R]

private lemma get_of_lt {n : ℕ} (x : Fin 8 → Fin (n + 1)) (k : ℕ) (hk : k < 8) :
    OMA.S_oeis_a242147.get x k = (x ⟨k, hk⟩ : ℕ) := by
  simp [OMA.S_oeis_a242147.get, hk]

private lemma sum_window_0 {n : ℕ} (x : Fin 8 → Fin (n + 1)) :
    (∑ t ∈ Finset.range 6, OMA.S_oeis_a242147.get x (0 + t)) =
      (x 0 : ℕ) + x 1 + x 2 + x 3 + x 4 + x 5 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [get_of_lt x 0 (by omega), get_of_lt x 1 (by omega), get_of_lt x 2 (by omega),
    get_of_lt x 3 (by omega), get_of_lt x 4 (by omega), get_of_lt x 5 (by omega)]
  rfl

private lemma sum_window_1 {n : ℕ} (x : Fin 8 → Fin (n + 1)) :
    (∑ t ∈ Finset.range 6, OMA.S_oeis_a242147.get x (1 + t)) =
      (x 1 : ℕ) + x 2 + x 3 + x 4 + x 5 + x 6 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [get_of_lt x 1 (by omega), get_of_lt x 2 (by omega), get_of_lt x 3 (by omega),
    get_of_lt x 4 (by omega), get_of_lt x 5 (by omega), get_of_lt x 6 (by omega)]
  rfl

private lemma sum_window_2 {n : ℕ} (x : Fin 8 → Fin (n + 1)) :
    (∑ t ∈ Finset.range 6, OMA.S_oeis_a242147.get x (2 + t)) =
      (x 2 : ℕ) + x 3 + x 4 + x 5 + x 6 + x 7 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [get_of_lt x 2 (by omega), get_of_lt x 3 (by omega), get_of_lt x 4 (by omega),
    get_of_lt x 5 (by omega), get_of_lt x 6 (by omega), get_of_lt x 7 (by omega)]
  rfl

private lemma good_iff {n : ℕ} (x : Fin 8 → Fin (n + 1)) :
    good x = true ↔
      (x 0 : ℕ) + x 1 + (x 2 + x 3 + x 4 + x 5) ≤ 3 * n ∧
      (x 1 : ℕ) + x 6 + (x 2 + x 3 + x 4 + x 5) ≤ 3 * n ∧
      (x 6 : ℕ) + x 7 + (x 2 + x 3 + x 4 + x 5) ≤ 3 * n := by
  simp only [good, decide_eq_true_eq]
  constructor
  · intro h
    have h0 := h 0 (by omega); rw [sum_window_0] at h0
    have h1 := h 1 (by omega); rw [sum_window_1] at h1
    have h2 := h 2 (by omega); rw [sum_window_2] at h2
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨h0, h1, h2⟩ i hi
    interval_cases i
    · rw [sum_window_0]; omega
    · rw [sum_window_1]; omega
    · rw [sum_window_2]; omega

private lemma a_eq_sum_nat (n : ℕ) :
    ((Finset.univ : Finset (Fin 8 → Fin (n + 1))).filter (fun x => good x)).card =
      ∑ S ∈ Finset.range (3 * n + 1), f4 n S * g4 n (3 * n - S) := by
  let U := (Finset.range (3 * n + 1)).biUnion (fun S => F4 n S ×ˢ G4 n (3 * n - S))
  have hcardU : U.card = ∑ S ∈ Finset.range (3 * n + 1), f4 n S * g4 n (3 * n - S) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.card_product, f4, g4]
    · intro S₁ _ S₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_product, F4, Finset.mem_filter] at hz1 hz2
      exact hne (hz1.1.2.symm.trans hz2.1.2)
  rw [← hcardU]
  refine Finset.card_bij
    (fun x _ => (((((x 2 : ℕ), (x 3 : ℕ)), ((x 4 : ℕ), (x 5 : ℕ))),
                  (((x 0 : ℕ), (x 1 : ℕ)), ((x 6 : ℕ), (x 7 : ℕ)))))) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, good_iff] at hx
    rcases hx with ⟨h0, h1, h2⟩
    refine Finset.mem_biUnion.mpr ⟨(x 2 : ℕ) + x 3 + x 4 + x 5, ?_, ?_⟩
    · simp only [Finset.mem_range]; omega
    · simp only [Finset.mem_product, F4, G4, Finset.mem_filter, mem_R]
      refine ⟨⟨⟨⟨Nat.lt_succ_iff.mp (x 2).2, Nat.lt_succ_iff.mp (x 3).2⟩,
               ⟨Nat.lt_succ_iff.mp (x 4).2, Nat.lt_succ_iff.mp (x 5).2⟩⟩, trivial⟩,
              ⟨⟨⟨Nat.lt_succ_iff.mp (x 0).2, Nat.lt_succ_iff.mp (x 1).2⟩,
                ⟨Nat.lt_succ_iff.mp (x 6).2, Nat.lt_succ_iff.mp (x 7).2⟩⟩,
               by omega, by omega, by omega⟩⟩
  · intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    rcases hxy with ⟨⟨⟨h2, h3⟩, ⟨h4, h5⟩⟩, ⟨⟨h0, h1⟩, ⟨h6, h7⟩⟩⟩
    funext i
    fin_cases i <;> exact Fin.ext (by assumption)
  · intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨S, hS, hzS⟩
    simp only [Finset.mem_range] at hS
    simp only [Finset.mem_product, F4, G4, Finset.mem_filter, mem_R] at hzS
    rcases hzS with ⟨⟨⟨⟨hp1, hp2⟩, ⟨hp3, hp4⟩⟩, hsum⟩, ⟨⟨⟨hq1, hq2⟩, ⟨hq3, hq4⟩⟩, h0, h1, h2⟩⟩
    let x : Fin 8 → Fin (n + 1) := ![
      ⟨z.2.1.1, Nat.lt_succ_of_le hq1⟩,
      ⟨z.2.1.2, Nat.lt_succ_of_le hq2⟩,
      ⟨z.1.1.1, Nat.lt_succ_of_le hp1⟩,
      ⟨z.1.1.2, Nat.lt_succ_of_le hp2⟩,
      ⟨z.1.2.1, Nat.lt_succ_of_le hp3⟩,
      ⟨z.1.2.2, Nat.lt_succ_of_le hp4⟩,
      ⟨z.2.2.1, Nat.lt_succ_of_le hq3⟩,
      ⟨z.2.2.2, Nat.lt_succ_of_le hq4⟩]
    refine ⟨x, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, good_iff]
      dsimp [x]
      exact ⟨by omega, by omega, by omega⟩
    · rfl

private lemma a_eq_sum (n : ℕ) :
    (a n : ℚ) = ∑ S ∈ Finset.range (3 * n + 1), (f4 n S : ℚ) * (g4 n (3 * n - S) : ℚ) := by
  simp only [a]
  rw [a_eq_sum_nat]
  push_cast
  rfl

/-! ### Closed forms for `f2` and `f4` -/

private lemma f2_low {n S : ℕ} (hS : S ≤ n) : f2 n S = S + 1 := by
  unfold f2 F2
  rw [← Finset.card_range (S + 1)]
  symm
  refine Finset.card_bij (fun k _ => (k, S - k)) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_range] at hk
    simp only [Finset.mem_filter, Finset.mem_product, mem_R]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact h.1
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, mem_R] at hp
    refine ⟨p.1, Finset.mem_range.mpr (by omega), ?_⟩
    exact Prod.ext rfl (by omega)

private lemma f2_mid {n S : ℕ} (h1 : n ≤ S) (h2 : S ≤ 2 * n) : f2 n S = 2 * n + 1 - S := by
  unfold f2 F2
  rw [← Finset.card_range (2 * n + 1 - S)]
  symm
  refine Finset.card_bij (fun j _ => (S - n + j, n - j)) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_filter, Finset.mem_product, mem_R]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, mem_R] at hp
    refine ⟨n - p.2, Finset.mem_range.mpr (by omega), ?_⟩
    exact Prod.ext (by omega) (by omega)

private lemma f2_high {n S : ℕ} (hS : 2 * n < S) : f2 n S = 0 := by
  unfold f2 F2
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  simp only [Finset.mem_product, mem_R] at hp
  omega

private lemma f4_eq_conv (n S : ℕ) :
    f4 n S = ∑ s ∈ Finset.range (S + 1), f2 n s * f2 n (S - s) := by
  have hU : F4 n S = (Finset.range (S + 1)).biUnion (fun s => F2 n s ×ˢ F2 n (S - s)) := by
    ext p
    simp only [F4, F2, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hsum⟩
      exact ⟨p.1.1 + p.1.2, by omega, ⟨⟨h1, h2⟩, rfl⟩, ⟨⟨h3, h4⟩, by omega⟩⟩
    · rintro ⟨s, hs, ⟨⟨h1, h2⟩, hs1⟩, ⟨⟨h3, h4⟩, hs2⟩⟩
      exact ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, by omega⟩
  unfold f4
  rw [hU, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.card_product, f2, f2]
  · intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_product, F2, Finset.mem_filter] at hp1 hp2
    exact hne (hp1.1.2.symm.trans hp2.1.2)

private lemma f4_low {n S : ℕ} (hS : S ≤ n) :
    (f4 n S : ℚ) = ((S : ℚ) + 1) * (S + 2) * (S + 3) / 6 := by
  rw [f4_eq_conv]
  push_cast
  have hterm : ∀ s ∈ Finset.range (S + 1),
      (f2 n s : ℚ) * (f2 n (S - s) : ℚ) =
        ((S : ℚ) + 1) + (S : ℚ) * (s : ℚ) - (s : ℚ) ^ 2 := by
    intro s hs
    have hs' : s ≤ S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [f2_low (by omega), f2_low (by omega)]
    have hsub : ((S - s : ℕ) : ℚ) = (S : ℚ) - s := Nat.cast_sub hs'
    push_cast
    rw [hsub]
    ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [sum_pow_1, sum_pow_2]
  push_cast
  ring

private lemma f4_mid {n k : ℕ} (hk : k ≤ n) :
    (f4 n (n + k) : ℚ) =
      ((n : ℚ) + k + 3) * (n + k + 2) * (n + k + 1) / 6 -
        4 * (k + 2) * (k + 1) * k / 6 := by
  rw [f4_eq_conv]
  have hsplit : n + k + 1 = k + (n - k + 1) + k := by omega
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_add]
  push_cast
  have h1 : (∑ s ∈ Finset.range k, (f2 n s : ℚ) * (f2 n (n + k - s) : ℚ)) =
      ∑ s ∈ Finset.range k,
        (((n : ℚ) - k + 1) + ((n : ℚ) - k + 2) * (s : ℚ) + (s : ℚ) ^ 2) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' : s < k := Finset.mem_range.mp hs
    rw [f2_low (by omega), f2_mid (by omega) (by omega)]
    have hsub : ((2 * n + 1 - (n + k - s) : ℕ) : ℚ) = (n : ℚ) - k + s + 1 := by
      have : 2 * n + 1 - (n + k - s) = n - k + s + 1 := by omega
      rw [this]; push_cast [Nat.cast_sub hk]; ring
    rw [hsub]; push_cast; ring
  have h2 : (∑ j ∈ Finset.range (n - k + 1), (f2 n (k + j) : ℚ) * (f2 n (n + k - (k + j)) : ℚ)) =
      ∑ j ∈ Finset.range (n - k + 1),
        (((k : ℚ) + 1) * (n + 1) + ((n : ℚ) - k) * (j : ℚ) - (j : ℚ) ^ 2) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [f2_low (by omega), f2_low (by omega)]
    have hsub : ((n + k - (k + j) : ℕ) : ℚ) = (n : ℚ) - j := by
      have : n + k - (k + j) = n - j := by omega
      rw [this, Nat.cast_sub (by omega)]
    push_cast; rw [hsub]; ring
  have h3 : (∑ j ∈ Finset.range k,
      (f2 n (k + (n - k + 1) + j) : ℚ) * (f2 n (n + k - (k + (n - k + 1) + j)) : ℚ)) =
      ∑ j ∈ Finset.range k,
        ((n : ℚ) * k - ((n : ℚ) + k) * (j : ℚ) + (j : ℚ) ^ 2) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < k := Finset.mem_range.mp hj
    rw [f2_mid (by omega) (by omega), f2_low (by omega)]
    have ha : ((2 * n + 1 - (k + (n - k + 1) + j) : ℕ) : ℚ) = (n : ℚ) - j := by
      have : 2 * n + 1 - (k + (n - k + 1) + j) = n - j := by omega
      rw [this, Nat.cast_sub (by omega)]
    have hb : ((n + k - (k + (n - k + 1) + j) + 1 : ℕ) : ℚ) = (k : ℚ) - j := by
      have : n + k - (k + (n - k + 1) + j) + 1 = k - j := by omega
      rw [this, Nat.cast_sub (by omega)]
    rw [ha, hb]; ring
  rw [h1, h2, h3]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_pow_1, sum_pow_2]
  push_cast [Nat.cast_sub hk]
  ring

private lemma f4_high {n k : ℕ} (hk : k ≤ n) :
    (f4 n (2 * n + k) : ℚ) =
      (2 * (n : ℚ) + k + 3) * (2 * n + k + 2) * (2 * n + k + 1) / 6 -
        4 * (n + k + 2) * (n + k + 1) * (n + k) / 6 +
        6 * (k + 1) * k * (k - 1) / 6 := by
  rw [f4_eq_conv]
  have hsplit : 2 * n + k + 1 = k + (n - k) + (k + 1) + (n - k) + k := by omega
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_range_add]
  push_cast
  have h0 : (∑ s ∈ Finset.range k, (f2 n s : ℚ) * (f2 n (2 * n + k - s) : ℚ)) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    have hs' : s < k := Finset.mem_range.mp hs
    rw [f2_high (S := 2 * n + k - s) (by omega)]; simp
  have h4 : (∑ j ∈ Finset.range k,
      (f2 n (k + (n - k) + (k + 1) + (n - k) + j) : ℚ) *
        (f2 n (2 * n + k - (k + (n - k) + (k + 1) + (n - k) + j)) : ℚ)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [f2_high (S := k + (n - k) + (k + 1) + (n - k) + j) (by omega)]; simp
  have h1 : (∑ j ∈ Finset.range (n - k),
      (f2 n (k + j) : ℚ) * (f2 n (2 * n + k - (k + j)) : ℚ)) =
      ∑ j ∈ Finset.range (n - k),
        (((k : ℚ) + 1) + ((k : ℚ) + 2) * (j : ℚ) + (j : ℚ) ^ 2) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < n - k := Finset.mem_range.mp hj
    rw [f2_low (by omega), f2_mid (by omega) (by omega)]
    have hb : ((2 * n + 1 - (2 * n + k - (k + j)) : ℕ) : ℚ) = (j : ℚ) + 1 := by
      have : 2 * n + 1 - (2 * n + k - (k + j)) = j + 1 := by omega
      rw [this]; push_cast; ring
    rw [hb]; push_cast; ring
  have h2 : (∑ j ∈ Finset.range (k + 1),
      (f2 n (k + (n - k) + j) : ℚ) * (f2 n (2 * n + k - (k + (n - k) + j)) : ℚ)) =
      ∑ j ∈ Finset.range (k + 1),
        (((n : ℚ) + 1) * (n + 1 - k) + (k : ℚ) * (j : ℚ) - (j : ℚ) ^ 2) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [f2_mid (by omega) (by omega), f2_mid (by omega) (by omega)]
    have ha : ((2 * n + 1 - (k + (n - k) + j) : ℕ) : ℚ) = (n : ℚ) + 1 - j := by
      have : 2 * n + 1 - (k + (n - k) + j) = n + 1 - j := by omega
      rw [this, Nat.cast_sub (by omega)]; push_cast; ring
    have hb : ((2 * n + 1 - (2 * n + k - (k + (n - k) + j)) : ℕ) : ℚ) =
        (n : ℚ) + 1 - k + j := by
      have : 2 * n + 1 - (2 * n + k - (k + (n - k) + j)) = n + 1 - k + j := by omega
      rw [this]; push_cast [Nat.cast_sub (by omega : k ≤ n + 1)]; ring
    rw [ha, hb]; ring
  have h3 : (∑ j ∈ Finset.range (n - k),
      (f2 n (k + (n - k) + (k + 1) + j) : ℚ) *
        (f2 n (2 * n + k - (k + (n - k) + (k + 1) + j)) : ℚ)) =
      ∑ j ∈ Finset.range (n - k),
        (((n : ℚ) - k) * n - (2 * (n : ℚ) - k) * (j : ℚ) + (j : ℚ) ^ 2) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < n - k := Finset.mem_range.mp hj
    rw [f2_mid (by omega) (by omega), f2_low (by omega)]
    have ha : ((2 * n + 1 - (k + (n - k) + (k + 1) + j) : ℕ) : ℚ) = (n : ℚ) - k - j := by
      have : 2 * n + 1 - (k + (n - k) + (k + 1) + j) = n - k - j := by omega
      rw [this, Nat.cast_sub (by omega), Nat.cast_sub hk]
    have hb : ((2 * n + k - (k + (n - k) + (k + 1) + j) + 1 : ℕ) : ℚ) = (n : ℚ) - j := by
      have : 2 * n + k - (k + (n - k) + (k + 1) + j) + 1 = n - j := by omega
      rw [this, Nat.cast_sub (by omega)]
    rw [ha, hb]; ring
  rw [h0, h1, h2, h3, h4]
  simp only [zero_add, add_zero, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_pow_1, sum_pow_2]
  push_cast [Nat.cast_sub hk]
  ring

/-! ### Closed forms for `g4` -/

private def g4Emb (x1 x6 : ℕ) : (ℕ × ℕ) ↪ ((ℕ × ℕ) × (ℕ × ℕ)) where
  toFun p := ((p.1, x1), (x6, p.2))
  inj' a b h := by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.1 h.2.2

private lemma g4Emb_apply (x1 x6 : ℕ) (p : ℕ × ℕ) :
    g4Emb x1 x6 p = ((p.1, x1), (x6, p.2)) := rfl

private lemma g4_eq_sum (n M : ℕ) :
    g4 n M = ∑ x1 ∈ R n, ∑ x6 ∈ (R n).filter (fun x6 => x1 + x6 ≤ M),
      (min n (M - x1) + 1) * (min n (M - x6) + 1) := by
  let S (x1 x6 : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (Finset.range (min n (M - x1) + 1) ×ˢ Finset.range (min n (M - x6) + 1)).map (g4Emb x1 x6)
  have hG : G4 n M = (R n).biUnion (fun x1 =>
      ((R n).filter (fun x6 => x1 + x6 ≤ M)).biUnion (fun x6 => S x1 x6)) := by
    ext q
    simp only [G4, S, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_map, Finset.mem_range, g4Emb_apply, mem_R]
    constructor
    · rintro ⟨⟨⟨h0, h1⟩, ⟨h6, h7⟩⟩, c1, c2, c3⟩
      refine ⟨q.1.2, h1, q.2.1, ⟨h6, c2⟩, (q.1.1, q.2.2), ⟨?_, ?_⟩, rfl⟩
      · omega
      · omega
    · rintro ⟨x1, hx1, x6, ⟨hx6, hx16⟩, ⟨x0, x7⟩, ⟨hx0, hx7⟩, rfl⟩
      dsimp only
      exact ⟨⟨⟨by omega, hx1⟩, ⟨hx6, by omega⟩⟩, by omega, hx16, by omega⟩
  unfold g4
  rw [hG, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun x1 _ => ?_
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x6 _ => ?_
      simp [S]
    · intro a _ b _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hqa hqb
      simp only [S, Finset.mem_map, g4Emb_apply] at hqa hqb
      rcases hqa with ⟨_, _, rfl⟩
      rcases hqb with ⟨_, _, h⟩
      simp only [Prod.mk.injEq] at h
      exact hne h.2.1.symm
  · intro a _ b _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hqa hqb
    simp only [Finset.mem_biUnion, S, Finset.mem_map, g4Emb_apply] at hqa hqb
    rcases hqa with ⟨_, _, _, _, rfl⟩
    rcases hqb with ⟨_, _, _, _, h⟩
    simp only [Prod.mk.injEq] at h
    exact hne h.1.2.symm

private lemma g4_high {n M : ℕ} (hM : 2 * n ≤ M) :
    (g4 n M : ℚ) = ((n : ℚ) + 1) ^ 4 := by
  have hG : G4 n M = (R n ×ˢ R n) ×ˢ (R n ×ˢ R n) := by
    ext q
    simp only [G4, Finset.mem_filter, Finset.mem_product, mem_R, and_iff_left_iff_imp]
    rintro ⟨⟨h0, h1⟩, ⟨h6, h7⟩⟩
    exact ⟨by omega, by omega, by omega⟩
  unfold g4
  rw [hG]
  simp only [Finset.card_product, R, Finset.card_range]
  push_cast
  ring

private lemma g4_low {n M : ℕ} (hM : M ≤ n) :
    (g4 n M : ℚ) = (24 + 66 * (M : ℚ) + 67 * M ^ 2 + 30 * M ^ 3 + 5 * M ^ 4) / 24 := by
  rw [g4_eq_sum]
  have houter : (∑ x1 ∈ R n, ∑ x6 ∈ (R n).filter (fun x6 => x1 + x6 ≤ M),
      (min n (M - x1) + 1) * (min n (M - x6) + 1)) =
      ∑ x1 ∈ Finset.range (M + 1), ∑ x6 ∈ Finset.range (M - x1 + 1),
        (M - x1 + 1) * (M - x6 + 1) := by
    have hsub : Finset.range (M + 1) ⊆ R n := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun x1 hx1 => ?_
      have hx1' : x1 ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx1)
      have hflt : (R n).filter (fun x6 => x1 + x6 ≤ M) = Finset.range (M - x1 + 1) := by
        ext x6; simp only [Finset.mem_filter, mem_R, Finset.mem_range]; omega
      rw [hflt]
      refine Finset.sum_congr rfl fun x6 hx6 => ?_
      have hx6' : x6 ≤ M - x1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx6)
      rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
    · intro x1 _ hx1
      have hx1' : M < x1 := by simp only [Finset.mem_range] at hx1; omega
      have hflt : (R n).filter (fun x6 => x1 + x6 ≤ M) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro x6 _; omega
      rw [hflt, Finset.sum_empty]
  rw [houter]
  push_cast
  have hinner : ∀ x1 ∈ Finset.range (M + 1),
      (∑ x6 ∈ Finset.range (M - x1 + 1),
        (((M - x1 : ℕ) : ℚ) + 1) * (((M - x6 : ℕ) : ℚ) + 1)) =
        (((M : ℚ) + 1) ^ 2 * (M + 2) / 2) +
          (-((M : ℚ) + 1) * (M + 3) / 2) * (x1 : ℚ) +
          (-(M : ℚ) / 2) * (x1 : ℚ) ^ 2 +
          (1 / 2 : ℚ) * (x1 : ℚ) ^ 3 := by
    intro x1 hx1
    have hx1' : x1 ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx1)
    rw [← Finset.mul_sum]
    have h6 : (∑ x6 ∈ Finset.range (M - x1 + 1), (((M - x6 : ℕ) : ℚ) + 1)) =
        ∑ x6 ∈ Finset.range (M - x1 + 1), (((M : ℚ) + 1) - (x6 : ℚ)) := by
      refine Finset.sum_congr rfl fun x6 hx6 => ?_
      have hx6' : x6 ≤ M - x1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx6)
      rw [Nat.cast_sub (by omega)]; ring
    rw [h6, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      sum_pow_1]
    push_cast [Nat.cast_sub hx1']
    ring
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sum_pow_1, sum_pow_2, sum_pow_3]
  push_cast
  ring

private lemma g4_mid_inner {n t L : ℕ} (htL : t ≤ L) (hLn : L ≤ n) :
    (∑ x6 ∈ Finset.range (L + 1), ((((min n (n + t - x6) : ℕ) : ℚ) + 1))) =
      ((L : ℚ) + 1) * (n + 1) - ((L : ℚ) - t) * (L - t + 1) / 2 := by
  have hsplit : L + 1 = (t + 1) + (L - t) := by omega
  rw [hsplit, Finset.sum_range_add]
  have h1 : (∑ x6 ∈ Finset.range (t + 1), (((min n (n + t - x6) : ℕ) : ℚ) + 1)) =
      ((t : ℚ) + 1) * (n + 1) := by
    have : ∀ x6 ∈ Finset.range (t + 1),
        (((min n (n + t - x6) : ℕ) : ℚ) + 1) = (n : ℚ) + 1 := by
      intro x6 hx6
      have hx6' : x6 ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx6)
      have hm : min n (n + t - x6) = n := Nat.min_eq_left (by omega)
      rw [hm]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  have h2 : (∑ j ∈ Finset.range (L - t),
      (((min n (n + t - (t + 1 + j)) : ℕ) : ℚ) + 1)) =
      ∑ j ∈ Finset.range (L - t), ((n : ℚ) - (j : ℚ)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < L - t := Finset.mem_range.mp hj
    have hm : min n (n + t - (t + 1 + j)) = n - 1 - j := by omega
    rw [hm]
    have hcast : ((n - 1 - j : ℕ) : ℚ) + 1 = (n : ℚ) - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    exact hcast
  rw [h1, h2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    sum_pow_1]
  push_cast [Nat.cast_sub htL]
  ring

private lemma g4_mid {n t : ℕ} (ht : t ≤ n) :
    (g4 n (n + t) : ℚ) =
      (24 + 30 * (t : ℚ) - 13 * t ^ 2 - 18 * t ^ 3 + t ^ 4 +
        (66 + 90 * t + 6 * t ^ 2 - 20 * t ^ 3) * n +
        (67 + 78 * t + 18 * t ^ 2) * n ^ 2 +
        (30 + 20 * t) * n ^ 3 + 5 * n ^ 4) / 24 := by
  rw [g4_eq_sum]
  unfold R
  have hsplit : n + 1 = (t + 1) + (n - t) := by omega
  rw [hsplit, Finset.sum_range_add]
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_one]
  have h1 : (∑ x1 ∈ Finset.range (t + 1),
      ∑ x6 ∈ (Finset.range ((t + 1) + (n - t))).filter (fun x6 => x1 + x6 ≤ n + t),
        (((min n (n + t - x1) : ℕ) : ℚ) + 1) * (((min n (n + t - x6) : ℕ) : ℚ) + 1)) =
      ((t : ℚ) + 1) * (n + 1) * (((n : ℚ) + 1) * (n + 1) - ((n : ℚ) - t) * (n - t + 1) / 2) := by
    have hterm : ∀ x1 ∈ Finset.range (t + 1),
        (∑ x6 ∈ (Finset.range ((t + 1) + (n - t))).filter (fun x6 => x1 + x6 ≤ n + t),
          (((min n (n + t - x1) : ℕ) : ℚ) + 1) * (((min n (n + t - x6) : ℕ) : ℚ) + 1)) =
        ((n : ℚ) + 1) * (((n : ℚ) + 1) * (n + 1) - ((n : ℚ) - t) * (n - t + 1) / 2) := by
      intro x1 hx1
      have hx1' : x1 ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx1)
      have hflt : (Finset.range ((t + 1) + (n - t))).filter (fun x6 => x1 + x6 ≤ n + t) =
          Finset.range (n + 1) := by
        ext x6; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hflt, ← Finset.mul_sum]
      have hm : min n (n + t - x1) = n := Nat.min_eq_left (by omega)
      rw [hm, g4_mid_inner ht (le_refl n)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  have h2 : (∑ i ∈ Finset.range (n - t),
      ∑ x6 ∈ (Finset.range ((t + 1) + (n - t))).filter (fun x6 => (t + 1 + i) + x6 ≤ n + t),
        (((min n (n + t - (t + 1 + i)) : ℕ) : ℚ) + 1) *
          (((min n (n + t - x6) : ℕ) : ℚ) + 1)) =
      ∑ i ∈ Finset.range (n - t),
        (((n : ℚ) - (i : ℚ)) *
          (((n : ℚ) - i) * (n + 1) - ((n : ℚ) - 1 - i - t) * (n - i - t) / 2)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < n - t := Finset.mem_range.mp hi
    have hflt : (Finset.range ((t + 1) + (n - t))).filter (fun x6 => (t + 1 + i) + x6 ≤ n + t) =
        Finset.range ((n - 1 - i) + 1) := by
      ext x6; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hflt, ← Finset.mul_sum]
    have hm : min n (n + t - (t + 1 + i)) = n - 1 - i := by omega
    rw [hm, g4_mid_inner (by omega : t ≤ n - 1 - i) (by omega : n - 1 - i ≤ n)]
    have hcast : ((n - 1 - i : ℕ) : ℚ) = (n : ℚ) - 1 - i := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]
    ring
  rw [h1, h2]
  have h2' : (∑ i ∈ Finset.range (n - t),
      (((n : ℚ) - (i : ℚ)) *
        (((n : ℚ) - i) * (n + 1) - ((n : ℚ) - 1 - i - t) * (n - i - t) / 2))) =
      ∑ i ∈ Finset.range (n - t),
        (((n : ℚ) ^ 3 / 2 + (n : ℚ) ^ 2 * t + 3 * (n : ℚ) ^ 2 / 2 -
            (n : ℚ) * t ^ 2 / 2 - (n : ℚ) * t / 2) +
          (-(n : ℚ) ^ 2 / 2 - 2 * (n : ℚ) * t - 3 * (n : ℚ) +
            (t : ℚ) ^ 2 / 2 + (t : ℚ) / 2) * (i : ℚ) +
          (-(n : ℚ) / 2 + (t : ℚ) + 3 / 2) * (i : ℚ) ^ 2 +
          (1 / 2 : ℚ) * (i : ℚ) ^ 3) := by
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h2']
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sum_pow_1, sum_pow_2, sum_pow_3]
  push_cast [Nat.cast_sub ht]
  ring

/-! ### Exact degree-8 polynomial closed form for `a n` -/

private lemma a_closed_form (n : ℕ) :
    (a n : ℚ) =
      (20160 + 126576 * (n : ℚ) + 368044 * n ^ 2 + 636524 * n ^ 3 +
        705397 * n ^ 4 + 507584 * n ^ 5 + 230146 * n ^ 6 + 59876 * n ^ 7 +
        6813 * n ^ 8) / 20160 := by
  rw [a_eq_sum]
  have hsplit : 3 * n + 1 = n + n + (n + 1) := by omega
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_add]
  have hI1 : (∑ k ∈ Finset.range n, (f4 n k : ℚ) * (g4 n (3 * n - k) : ℚ)) =
      ∑ k ∈ Finset.range n,
        (((n : ℚ) + 1) ^ 4 +
          (11 / 6 : ℚ) * ((n : ℚ) + 1) ^ 4 * (k : ℚ) +
          ((n : ℚ) + 1) ^ 4 * (k : ℚ) ^ 2 +
          (1 / 6 : ℚ) * ((n : ℚ) + 1) ^ 4 * (k : ℚ) ^ 3) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < n := Finset.mem_range.mp hk
    rw [f4_low (by omega), g4_high (by omega)]
    ring
  have hI2 : (∑ k ∈ Finset.range n, (f4 n (n + k) : ℚ) * (g4 n (3 * n - (n + k)) : ℚ)) =
      ∑ k ∈ Finset.range n,
        (((n : ℚ) + k + 3) * (n + k + 2) * (n + k + 1) / 6 -
          4 * (k + 2) * (k + 1) * k / 6) *
        ((24 + 30 * ((n : ℚ) - k) - 13 * ((n : ℚ) - k) ^ 2 -
            18 * ((n : ℚ) - k) ^ 3 + ((n : ℚ) - k) ^ 4 +
          (66 + 90 * ((n : ℚ) - k) + 6 * ((n : ℚ) - k) ^ 2 -
            20 * ((n : ℚ) - k) ^ 3) * n +
          (67 + 78 * ((n : ℚ) - k) + 18 * ((n : ℚ) - k) ^ 2) * n ^ 2 +
          (30 + 20 * ((n : ℚ) - k)) * n ^ 3 + 5 * n ^ 4) / 24) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < n := Finset.mem_range.mp hk
    have hsub : 3 * n - (n + k) = n + (n - k) := by omega
    rw [hsub, f4_mid (by omega), g4_mid (by omega : n - k ≤ n)]
    rw [Nat.cast_sub (by omega : k ≤ n)]
  have hI3 : (∑ k ∈ Finset.range (n + 1),
      (f4 n (n + n + k) : ℚ) * (g4 n (3 * n - (n + n + k)) : ℚ)) =
      ∑ k ∈ Finset.range (n + 1),
        ((2 * (n : ℚ) + k + 3) * (2 * n + k + 2) * (2 * n + k + 1) / 6 -
          4 * (n + k + 2) * (n + k + 1) * (n + k) / 6 +
          6 * (k + 1) * k * (k - 1) / 6) *
        ((24 + 66 * ((n : ℚ) - k) + 67 * ((n : ℚ) - k) ^ 2 +
          30 * ((n : ℚ) - k) ^ 3 + 5 * ((n : ℚ) - k) ^ 4) / 24) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h2n : n + n + k = 2 * n + k := by omega
    have hsub : 3 * n - (2 * n + k) = n - k := by omega
    rw [h2n, hsub, f4_high hk', g4_low (by omega : n - k ≤ n)]
    rw [Nat.cast_sub hk']
  rw [hI1, hI2, hI3]
  have hI2' : (∑ k ∈ Finset.range n,
      (((n : ℚ) + k + 3) * (n + k + 2) * (n + k + 1) / 6 -
        4 * (k + 2) * (k + 1) * k / 6) *
      ((24 + 30 * ((n : ℚ) - k) - 13 * ((n : ℚ) - k) ^ 2 -
          18 * ((n : ℚ) - k) ^ 3 + ((n : ℚ) - k) ^ 4 +
        (66 + 90 * ((n : ℚ) - k) + 6 * ((n : ℚ) - k) ^ 2 -
          20 * ((n : ℚ) - k) ^ 3) * n +
        (67 + 78 * ((n : ℚ) - k) + 18 * ((n : ℚ) - k) ^ 2) * n ^ 2 +
        (30 + 20 * ((n : ℚ) - k)) * n ^ 3 + 5 * n ^ 4) / 24)) =
      ∑ k ∈ Finset.range n,
        (((1 / 6 : ℚ) * (n : ℚ) ^ 7 + (5 / 3 : ℚ) * (n : ℚ) ^ 6 +
            (41 / 6 : ℚ) * (n : ℚ) ^ 5 + (15 : ℚ) * (n : ℚ) ^ 4 +
            (115 / 6 : ℚ) * (n : ℚ) ^ 3 + (43 / 3 : ℚ) * (n : ℚ) ^ 2 +
            (35 / 6 : ℚ) * (n : ℚ) + (1 : ℚ)) +
          ((1 / 2 : ℚ) * (n : ℚ) ^ 6 + (15 / 4 : ℚ) * (n : ℚ) ^ 5 +
            (86 / 9 : ℚ) * (n : ℚ) ^ 4 + (83 / 8 : ℚ) * (n : ℚ) ^ 3 +
            (139 / 36 : ℚ) * (n : ℚ) ^ 2 + (-23 / 24 : ℚ) * (n : ℚ) + (-3 / 4 : ℚ)) * (k : ℚ) +
          ((1 / 4 : ℚ) * (n : ℚ) ^ 5 + (-19 / 12 : ℚ) * (n : ℚ) ^ 4 +
            (-1465 / 144 : ℚ) * (n : ℚ) ^ 3 + (-197 / 12 : ℚ) * (n : ℚ) ^ 2 +
            (-1487 / 144 : ℚ) * (n : ℚ) + (-13 / 6 : ℚ)) * (k : ℚ) ^ 2 +
          ((-41 / 36 : ℚ) * (n : ℚ) ^ 4 + (-143 / 24 : ℚ) * (n : ℚ) ^ 3 +
            (-847 / 144 : ℚ) * (n : ℚ) ^ 2 + (59 / 48 : ℚ)) * (k : ℚ) ^ 3 +
          ((-59 / 144 : ℚ) * (n : ℚ) ^ 3 + (3 : ℚ) * (n : ℚ) ^ 2 +
            (179 / 36 : ℚ) * (n : ℚ) + (19 / 12 : ℚ)) * (k : ℚ) ^ 4 +
          ((53 / 48 : ℚ) * (n : ℚ) ^ 2 + (19 / 24 : ℚ) * (n : ℚ) + (-11 / 24 : ℚ)) * (k : ℚ) ^ 5 +
          ((-5 / 16 : ℚ) * (n : ℚ) + (-5 / 12 : ℚ)) * (k : ℚ) ^ 6 +
          ((-1 / 48 : ℚ)) * (k : ℚ) ^ 7) := by
    refine Finset.sum_congr rfl fun k _ => by ring
  have hI3' : (∑ k ∈ Finset.range (n + 1),
      ((2 * (n : ℚ) + k + 3) * (2 * n + k + 2) * (2 * n + k + 1) / 6 -
        4 * (n + k + 2) * (n + k + 1) * (n + k) / 6 +
        6 * (k + 1) * k * (k - 1) / 6) *
      ((24 + 66 * ((n : ℚ) - k) + 67 * ((n : ℚ) - k) ^ 2 +
        30 * ((n : ℚ) - k) ^ 3 + 5 * ((n : ℚ) - k) ^ 4) / 24)) =
      ∑ k ∈ Finset.range (n + 1),
        (((5 / 36 : ℚ) * (n : ℚ) ^ 7 + (5 / 4 : ℚ) * (n : ℚ) ^ 6 +
            (349 / 72 : ℚ) * (n : ℚ) ^ 5 + (253 / 24 : ℚ) * (n : ℚ) ^ 4 +
            (1003 / 72 : ℚ) * (n : ℚ) ^ 3 + (269 / 24 : ℚ) * (n : ℚ) ^ 2 +
            (61 / 12 : ℚ) * (n : ℚ) + (1 : ℚ)) +
          ((-5 / 9 : ℚ) * (n : ℚ) ^ 6 + (-25 / 6 : ℚ) * (n : ℚ) ^ 5 +
            (-637 / 48 : ℚ) * (n : ℚ) ^ 4 + (-557 / 24 : ℚ) * (n : ℚ) ^ 3 +
            (-3409 / 144 : ℚ) * (n : ℚ) ^ 2 + (-107 / 8 : ℚ) * (n : ℚ) + (-13 / 4 : ℚ)) * (k : ℚ) +
          ((5 / 8 : ℚ) * (n : ℚ) ^ 5 + (85 / 24 : ℚ) * (n : ℚ) ^ 4 +
            (623 / 72 : ℚ) * (n : ℚ) ^ 3 + (143 / 12 : ℚ) * (n : ℚ) ^ 2 +
            (335 / 36 : ℚ) * (n : ℚ) + (19 / 6 : ℚ)) * (k : ℚ) ^ 2 +
          ((55 / 144 : ℚ) * (n : ℚ) ^ 4 + (65 / 24 : ℚ) * (n : ℚ) ^ 3 +
            (815 / 144 : ℚ) * (n : ℚ) ^ 2 + (49 / 12 : ℚ) * (n : ℚ) + (29 / 48 : ℚ)) * (k : ℚ) ^ 3 +
          ((-55 / 36 : ℚ) * (n : ℚ) ^ 3 + (-155 / 24 : ℚ) * (n : ℚ) ^ 2 +
            (-607 / 72 : ℚ) * (n : ℚ) + (-10 / 3 : ℚ)) * (k : ℚ) ^ 4 +
          ((35 / 24 : ℚ) * (n : ℚ) ^ 2 + (95 / 24 : ℚ) * (n : ℚ) + (61 / 24 : ℚ)) * (k : ℚ) ^ 5 +
          ((-5 / 8 : ℚ) * (n : ℚ) + (-5 / 6 : ℚ)) * (k : ℚ) ^ 6 +
          ((5 / 48 : ℚ)) * (k : ℚ) ^ 7) := by
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hI2', hI3']
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sum_pow_1, sum_pow_2, sum_pow_3, sum_pow_4, sum_pow_5, sum_pow_6, sum_pow_7]
  push_cast
  ring

/-! ### Proof of the generating function and recurrence -/

private lemma a_recurrence :
    ∀ n : ℕ, 10 ≤ n →
      (a n : ℚ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) -
        126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) +
        36 * a (n - 7) - 9 * a (n - 8) + a (n - 9) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  simp only [show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega,
    show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega,
    show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega,
    show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega,
    show m + 9 - 9 = m by omega]
  simp only [a_closed_form]
  push_cast
  ring

open PowerSeries in
private lemma a_gf :
    PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) *
      ((1 - X) ^ 9 : PowerSeries ℚ) =
    X * (132 + 1714 * X + 5658 * X ^ 2 + 4815 * X ^ 3 + 1309 * X ^ 4 -
      30 * X ^ 5 + 36 * X ^ 6 - 9 * X ^ 7 + X ^ 8) := by
  set F : PowerSeries ℚ := PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ))
  have hmul : F * ((1 - X) ^ 9 : PowerSeries ℚ) =
      F - (9 : ℚ) • (F * X ^ 1) + (36 : ℚ) • (F * X ^ 2) - (84 : ℚ) • (F * X ^ 3) +
        (126 : ℚ) • (F * X ^ 4) - (126 : ℚ) • (F * X ^ 5) + (84 : ℚ) • (F * X ^ 6) -
        (36 : ℚ) • (F * X ^ 7) + (9 : ℚ) • (F * X ^ 8) - F * X ^ 9 := by
    simp only [smul_eq_C_mul, map_ofNat]
    ring
  have hrhs : (X : PowerSeries ℚ) *
      (132 + 1714 * X + 5658 * X ^ 2 + 4815 * X ^ 3 + 1309 * X ^ 4 -
        30 * X ^ 5 + 36 * X ^ 6 - 9 * X ^ 7 + X ^ 8) =
      (132 : ℚ) • (X : PowerSeries ℚ) + (1714 : ℚ) • X ^ 2 + (5658 : ℚ) • X ^ 3 +
        (4815 : ℚ) • X ^ 4 + (1309 : ℚ) • X ^ 5 - (30 : ℚ) • X ^ 6 +
        (36 : ℚ) • X ^ 7 - (9 : ℚ) • X ^ 8 + X ^ 9 := by
    simp only [smul_eq_C_mul, map_ofNat]
    ring
  rw [hmul, hrhs]
  ext k
  simp only [map_sub, map_add, map_smul, coeff_X, coeff_X_pow, coeff_mul_X_pow', smul_eq_mul]
  have hF : ∀ n, PowerSeries.coeff n F = if n < 1 then 0 else (a n : ℚ) := by
    intro n; simp [F]
  simp only [hF]
  by_cases hk : k < 10
  · interval_cases k <;> simp [a_closed_form] <;> norm_num
  · have hge : 10 ≤ k := by omega
    simp only [show ¬(k < 1) by omega, show ¬(k = 1) by omega, show ¬(k = 2) by omega,
      show ¬(k = 3) by omega, show ¬(k = 4) by omega, show ¬(k = 5) by omega,
      show ¬(k = 6) by omega, show ¬(k = 7) by omega, show ¬(k = 8) by omega,
      show ¬(k = 9) by omega, show 1 ≤ k by omega, show 2 ≤ k by omega, show 3 ≤ k by omega,
      show 4 ≤ k by omega, show 5 ≤ k by omega, show 6 ≤ k by omega, show 7 ≤ k by omega,
      show 8 ≤ k by omega, show 9 ≤ k by omega, show ¬(k - 1 < 1) by omega,
      show ¬(k - 2 < 1) by omega, show ¬(k - 3 < 1) by omega, show ¬(k - 4 < 1) by omega,
      show ¬(k - 5 < 1) by omega, show ¬(k - 6 < 1) by omega, show ¬(k - 7 < 1) by omega,
      show ¬(k - 8 < 1) by omega, show ¬(k - 9 < 1) by omega, ↓reduceIte, mul_zero,
      add_zero, sub_zero]
    have hrec := a_recurrence k hge
    linarith

end OMA.A242147Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a242147.main :=
  ⟨OMA.A242147Proof.a_gf, OMA.A242147Proof.a_recurrence⟩
