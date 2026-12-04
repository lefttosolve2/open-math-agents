import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1

/-! Local reduction for row-distance attainment. Previously known cyclic witnesses through order 79 and the
associated lemmas are from open PR #159004 (commit 4ae7cfcd59db4534ea703207226c340525833aa7),
including work from #118414 by @jan23456789 and the merged H1 proof by @amp2600.
The paired-column reconstruction below works without group symmetry. Orders 10, 16, 25,
28, 40 and 49 in the dispatch use the local nonassociative or direct-product witnesses.
The local quarter-turn construction adds order 85. For every admissible order,
regular_graph_mean realizes any regular high-distance graph in the mean of genuine
Latin squares; latin_mean_all_orders gives a cyclic family for canonical high shifts.
The remaining hypotheses cover 70, 76, and admissible orders at least 82 other than 85. -/

namespace OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R4

open Finset OMA.S_aist_latin_square_imbalance_1_mod_3

def H1 : Prop :=
  ∀ n : ℕ, n = 70 ∨ n = 76 → ∃ (B : Fin n → Fin n → ℕ) (e : Fin n → Fin n → Fin 2),
    (∀ r s, 2 * B r s + (e r s).val < n) ∧
    (∀ r s t, B r s = B r t → e r s = e r t → s = t) ∧
    (∀ r t s, B r s = B t s → e r s = e t s → r = t) ∧
    ∀ r t, r < t →
      3 * (∑ s, (if B r s < B t s then
          2*((B t s:ℤ)-B r s)+(e t s).val-(e r s).val
        else if B t s < B r s then
          2*((B r s:ℤ)-B t s)+(e r s).val-(e t s).val else 1)) -
        (n:ℤ)*(n+1) ∈ ({-2,4} : Finset ℤ)

def H2 : Prop :=
  ∀ n : ℕ, n % 3 = 1 → 82 ≤ n → n ≠ 85 → ∃ (B : Fin n → Fin n → ℕ) (e : Fin n → Fin n → Fin 2),
    (∀ r s, 2 * B r s + (e r s).val < n) ∧
    (∀ r s t, B r s = B r t → e r s = e r t → s = t) ∧
    (∀ r t s, B r s = B t s → e r s = e t s → r = t) ∧
    ∀ r t, r < t →
      3 * (∑ s, (if B r s < B t s then
          2*((B t s:ℤ)-B r s)+(e t s).val-(e r s).val
        else if B t s < B r s then
          2*((B r s:ℤ)-B t s)+(e r s).val-(e t s).val else 1)) -
        (n:ℤ)*(n+1) ∈ ({-2,4} : Finset ℤ)

theorem row_sum (k : ℕ) : 2 * ∑ i ∈ range k, |(i : ℤ) - k| = (k : ℤ) * (k + 1) := by
  have h1 : ∀ i ∈ range k, |(i : ℤ) - k| = (k : ℤ) - i := by
    intro i hi
    have : (i : ℤ) < k := by exact_mod_cast mem_range.mp hi
    rw [abs_of_neg (by linarith)]; ring
  rw [sum_congr rfl h1, sum_sub_distrib, sum_const, card_range]
  have h2 := sum_range_id_mul_two k
  have h3 : (∑ i ∈ range k, (i : ℤ)) * 2 = (k : ℤ) * (k - 1) := by
    have : ((∑ i ∈ range k, i : ℕ) : ℤ) * 2 = ((k * (k - 1) : ℕ) : ℤ) := by exact_mod_cast h2
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · push_cast [Nat.cast_sub hk] at this; linarith
  simp only [nsmul_eq_mul]
  nlinarith [h3]

/-- `3 ∑_{i,j<n} |i - j| = n^3 - n`. -/
theorem double_sum (n : ℕ) :
    3 * ∑ i ∈ range n, ∑ j ∈ range n, |(i : ℤ) - j| = (n : ℤ) ^ 3 - n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    simp only [sum_range_succ (fun j => |((_ : ℕ) : ℤ) - (j : ℤ)|)]
    rw [sum_add_distrib]
    have hr := row_sum k
    have hr' : 2 * ∑ j ∈ range k, |(k : ℤ) - j| = (k : ℤ) * (k + 1) := by
      rw [← hr]; congr 1; apply sum_congr rfl; intro j _; rw [abs_sub_comm]
    push_cast
    simp only [sub_self, abs_zero, add_zero]
    nlinarith [ih, hr, hr']

theorem symm_split {n : ℕ} (f : Fin n → Fin n → ℤ) (hf : ∀ a b, f a b = f b a) :
    ∑ a, ∑ b, f a b = 2 * (∑ a, ∑ b, if a < b then f a b else 0) + ∑ a, f a a := by
  have hpt : ∀ a b, f a b = (if a < b then f a b else 0) + (if b < a then f b a else 0) +
      (if a = b then f a b else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.mpr h.le, hf a b]
  have hsw : (∑ a, ∑ b, if b < a then f b a else 0) = ∑ a, ∑ b, if a < b then f a b else 0 :=
    Finset.sum_comm
  have hd : (∑ a : Fin n, ∑ b : Fin n, if a = b then f a b else 0) = ∑ a, f a a := by
    apply sum_congr rfl; intro a _; simp
  calc ∑ a, ∑ b, f a b
      = ∑ a, ∑ b, ((if a < b then f a b else 0) + (if b < a then f b a else 0) +
          (if a = b then f a b else 0)) := by
        apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; exact hpt a b
    _ = _ := by simp only [sum_add_distrib]; rw [hsw, hd]; ring

/-- The row distance is symmetric (for any array). -/
theorem rowDist_symm {n : ℕ} (L : Fin n → Fin n → Fin n) (a b : Fin n) :
    rowDist L a b = rowDist L b a := by
  unfold rowDist
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
  by_cases h : L a v = L b u
  · rw [if_pos h, if_pos h.symm, abs_sub_comm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

/-- A row of a Latin square is at distance `0` from itself. -/
theorem rowDist_self {n : ℕ} {L : Fin n → Fin n → Fin n} (h : IsLatin L) (a : Fin n) :
    rowDist L a a = 0 := by
  unfold rowDist
  apply sum_eq_zero; intro c₁ _; apply sum_eq_zero; intro c₂ _
  split_ifs with hc
  · have : c₁ = c₂ := (h.1 a).1 hc
    subst this; simp
  · rfl

/-- If every pair of rows has `3 d - n(n+1) ∈ {-2, 4}` and the distances have the right total,
the imbalance is exactly `4n(n-1)/9`. -/
theorem imbalance_eq_of_two_values {n : ℕ} {L : Fin n → Fin n → Fin n} (h : IsLatin L)
    (hT : 3 * ∑ r₁, ∑ r₂, rowDist L r₁ r₂ = n * ((n : ℤ) ^ 3 - n))
    (hx : ∀ r₁ r₂ : Fin n, r₁ < r₂ →
      3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1) = -2 ∨ 3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1) = 4) :
    imbalance L = (4 * n * (n - 1) / 9 : ℚ) := by
  set x : Fin n → Fin n → ℤ := fun r₁ r₂ => 3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1) with hxdef
  set P : (Fin n → Fin n → ℤ) → ℤ := fun f => ∑ a, ∑ b, if a < b then f a b else 0 with hP
  have hD := symm_split (fun a b => rowDist L a b) (rowDist_symm L)
  simp only [rowDist_self h, sum_const_zero, add_zero] at hD
  have hM := symm_split (n := n) (fun (_ : Fin n) (_ : Fin n) => (1 : ℤ)) (fun _ _ => rfl)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hM
  have hsumx : P x = 3 * P (fun a b => rowDist L a b) - (n : ℤ) * (n + 1) * P (fun _ _ => 1) := by
    simp only [hP, hxdef, mul_sum]
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro a _
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro b _
    split_ifs <;> ring
  have hM2 : (2 : ℤ) * P (fun _ _ => 1) = n * n - n := by
    simp only [hP]; linarith
  have hx0 : P x = 0 := by
    rw [hsumx]
    have e1 : (2 : ℤ) * P (fun a b => rowDist L a b) = ∑ a, ∑ b, rowDist L a b := hD.symm
    have : (2 : ℤ) * (3 * P (fun a b => rowDist L a b) - (n : ℤ) * (n + 1) * P (fun _ _ => 1)) =
        0 := by
      nlinarith [e1, hM2, hT]
    linarith
  have heq : 3 * P (fun a b => |x a b|) = 8 * P (fun _ _ => 1) + P x := by
    simp only [hP, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
    split_ifs with hab
    · rcases hx a b hab with h1 | h1
      · have h2 : x a b = -2 := h1
        rw [h2]; norm_num
      · have h2 : x a b = 4 := h1
        rw [h2]; norm_num
    · simp
  have himb : imbalance L = (1 / 3 : ℚ) * (P (fun a b => |x a b|) : ℚ) := by
    simp only [imbalance, hP, hxdef]
    push_cast
    rfl
  rw [himb]
  have hfin : (3 : ℤ) * P (fun a b => |x a b|) = 4 * (n * n - n) := by rw [heq, hx0]; linarith
  have hq : (3 : ℚ) * (P (fun a b => |x a b|) : ℚ) = 4 * (n * n - n) := by exact_mod_cast hfin
  linarith

/-- Row distances of the cyclic square `L r c = e⁻¹(c) - r`. -/
theorem rowDist_cyclic {n : ℕ} [NeZero n] (e : Fin n ≃ Fin n) (r₁ r₂ : Fin n) :
    rowDist (fun r c => e.symm c - r) r₁ r₂ =
      ∑ x : Fin n, |((e x : ℕ) : ℤ) - ((e (x + (r₂ - r₁)) : ℕ) : ℤ)| := by
  unfold rowDist
  have hin : ∀ c₁ : Fin n,
      (∑ c₂ : Fin n, if e.symm c₁ - r₁ = e.symm c₂ - r₂ then |(c₁ : ℤ) - (c₂ : ℤ)| else 0)
        = |(c₁ : ℤ) - ((e (e.symm c₁ + (r₂ - r₁)) : ℕ) : ℤ)| := by
    intro c₁
    have hc : ∀ c₂ : Fin n,
        (e.symm c₁ - r₁ = e.symm c₂ - r₂) ↔ (e (e.symm c₁ + (r₂ - r₁)) = c₂) := by
      intro c₂
      constructor
      · intro hh
        have h2 : e.symm c₂ = e.symm c₁ + (r₂ - r₁) := by
          have h3 : e.symm c₂ = (e.symm c₂ - r₂) + r₂ := by abel
          rw [h3, ← hh]; abel
        rw [← h2]; simp
      · intro hh
        rw [← hh, Equiv.symm_apply_apply]; abel
    simp_rw [hc]
    simp
  simp_rw [hin]
  rw [← Equiv.sum_comp e]
  apply sum_congr rfl; intro x _
  simp

/-- The distances of the cyclic square add up as for every Latin square. -/
theorem total_cyclic {n : ℕ} [NeZero n] (e : Fin n ≃ Fin n) :
    3 * ∑ r₁ : Fin n, ∑ r₂ : Fin n,
        ∑ x : Fin n, |((e x : ℕ) : ℤ) - ((e (x + (r₂ - r₁)) : ℕ) : ℤ)|
      = n * ((n : ℤ) ^ 3 - n) := by
  have h1 : ∀ r₁ : Fin n,
      ∑ r₂ : Fin n, ∑ x : Fin n, |((e x : ℕ) : ℤ) - ((e (x + (r₂ - r₁)) : ℕ) : ℤ)|
        = ∑ i : Fin n, ∑ j : Fin n, |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| := by
    intro r₁
    rw [Finset.sum_comm]
    rw [← Equiv.sum_comp e (fun i => ∑ j : Fin n, |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)|)]
    apply sum_congr rfl; intro x _
    exact Equiv.sum_comp (((Equiv.subRight r₁).trans (Equiv.addLeft x)).trans e)
      (fun j => |((e x : ℕ) : ℤ) - ((j : ℕ) : ℤ)|)
  simp_rw [h1]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd := double_sum n
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, |(i : ℤ) - j|)] at hd
  simp_rw [← Fin.sum_univ_eq_sum_range (fun j => |((_ : ℕ) : ℤ) - (j : ℤ)|)] at hd
  rw [← hd]; ring

/-- A near-perfect permutation gives a Latin square of minimum imbalance. -/
theorem cyclic {n : ℕ} (hn : n % 3 = 1) (σ : Fin n → Fin n) (hσ : Function.Bijective σ)
    (hD : ∀ t : Fin n, (t : ℕ) ≠ 0 →
      (∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 ∨
        ∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 + 2)) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨e, he⟩ : ∃ e : Fin n ≃ Fin n, ∀ x, e x = σ x := ⟨Equiv.ofBijective σ hσ, fun _ => rfl⟩
  have hL : IsLatin (fun r c : Fin n => e.symm c - r) := by
    refine ⟨fun r => ?_, fun c => ?_⟩
    · exact (Equiv.subRight r).bijective.comp e.symm.bijective
    · exact (Equiv.subLeft (e.symm c)).bijective
  refine ⟨fun r c => e.symm c - r, hL, ?_⟩
  apply imbalance_eq_of_two_values hL
  · simp_rw [rowDist_cyclic e]
    exact total_cyclic e
  · intro r₁ r₂ hlt
    rw [rowDist_cyclic e]
    have ht : ((r₂ - r₁ : Fin n) : ℕ) ≠ 0 := by
      intro h0
      have h1 : r₂ - r₁ = 0 := Fin.ext (by simpa using h0)
      exact (ne_of_gt hlt) (sub_eq_zero.mp h1)
    have hdvd : (3 : ℤ) ∣ ((n : ℤ) - 1) * (n + 2) := Dvd.dvd.mul_right (by omega) _
    have h3 : ((n : ℤ) - 1) * (n + 2) / 3 * 3 = ((n : ℤ) - 1) * (n + 2) := Int.ediv_mul_cancel hdvd
    have hk : ((n : ℤ) - 1) * (n + 2) = (n : ℤ) * (n + 1) - 2 := by ring
    simp_rw [he]
    rcases hD (r₂ - r₁) ht with h | h
    · left; rw [h]; linarith
    · right; rw [h]; linarith

/-- The shift sums for `t` and `-t` agree. -/
theorem shift_symm {n : ℕ} [NeZero n] (σ : Fin n → Fin n) (t : Fin n) :
    ∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| =
      ∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + (-t)) : ℕ) : ℤ)| := by
  rw [← Equiv.sum_comp (Equiv.addRight t)
    (fun x => |((σ x : ℕ) : ℤ) - ((σ (x + (-t)) : ℕ) : ℤ)|)]
  apply sum_congr rfl; intro x _
  simp only [Equiv.coe_addRight, add_neg_cancel_right]
  rw [abs_sub_comm]

/-- Variant of `cyclic`: by symmetry it suffices to check the shifts `t` with `2t ≤ n`. -/
theorem cyclic_half {n : ℕ} (hn : n % 3 = 1) (σ : Fin n → Fin n) (hσ : Function.Bijective σ)
    (hD : ∀ t : Fin n, (t : ℕ) ≠ 0 → 2 * (t : ℕ) ≤ n →
      (∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 ∨
        ∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 + 2)) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ) := by
  have : NeZero n := ⟨by omega⟩
  apply cyclic hn σ hσ
  intro t ht
  by_cases h2 : 2 * (t : ℕ) ≤ n
  · exact hD t ht h2
  · have hlt : (t : ℕ) < n := t.isLt
    have hneg : ((-t : Fin n) : ℕ) = n - (t : ℕ) := by
      rw [Fin.val_neg']
      exact Nat.mod_eq_of_lt (by omega)
    have h3 := hD (-t) (by rw [hneg]; omega) (by rw [hneg]; omega)
    rw [shift_symm σ t]
    exact h3

/-- An optimal Latin square of order `1`, from a near-perfect permutation of `ℤ_1`.
(Trivial: the single `1 × 1` square.) -/
theorem latin1 : ∃ L : Fin 1 → Fin 1 → Fin 1,
    IsLatin L ∧ imbalance L = (4 * (1 : ℕ) * ((1 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 1) (by decide)
    ![0]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `4`, from a near-perfect permutation of `ℤ_4`. -/
theorem latin4 : ∃ L : Fin 4 → Fin 4 → Fin 4,
    IsLatin L ∧ imbalance L = (4 * (4 : ℕ) * ((4 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 4) (by decide)
    ![1, 2, 3, 0]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `7`, from a near-perfect permutation of `ℤ_7`. -/
theorem latin7 : ∃ L : Fin 7 → Fin 7 → Fin 7,
    IsLatin L ∧ imbalance L = (4 * (7 : ℕ) * ((7 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 7) (by decide)
    ![3, 1, 0, 5, 2, 4, 6]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `13`, from a near-perfect permutation of `ℤ_13`. -/
theorem latin13 : ∃ L : Fin 13 → Fin 13 → Fin 13,
    IsLatin L ∧ imbalance L = (4 * (13 : ℕ) * ((13 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 13) (by decide)
    ![10, 1, 5, 6, 0, 2, 11, 4, 9, 3, 7, 8, 12]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `19`, from a near-perfect permutation of `ℤ_19`. -/
theorem latin19 : ∃ L : Fin 19 → Fin 19 → Fin 19,
    IsLatin L ∧ imbalance L = (4 * (19 : ℕ) * ((19 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 19) (by decide)
    ![2, 13, 11, 17, 10, 9, 8, 16, 4, 12, 1, 6, 5, 7, 14, 3, 15, 18, 0]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `22`, from a near-perfect permutation of `ℤ_22`. -/
theorem latin22 : ∃ L : Fin 22 → Fin 22 → Fin 22,
    IsLatin L ∧ imbalance L = (4 * (22 : ℕ) * ((22 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 22) (by decide)
    ![4, 8, 20, 12, 18, 16, 14, 9, 15, 2, 21, 0, 7, 13, 6, 10, 11, 5, 1, 19, 17, 3]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `31`, from a near-perfect permutation of `ℤ_31`. -/
theorem latin31 : ∃ L : Fin 31 → Fin 31 → Fin 31,
    IsLatin L ∧ imbalance L = (4 * (31 : ℕ) * ((31 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 31) (by decide)
    ![14, 17, 25, 1, 30, 20, 5, 27, 7, 6, 19, 28, 22, 2, 10, 11, 21, 8, 29, 12, 18, 4, 13, 9, 3,
      0, 15, 16, 23, 26, 24]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `34`, from a near-perfect permutation of `ℤ_34`. -/
theorem latin34 : ∃ L : Fin 34 → Fin 34 → Fin 34,
    IsLatin L ∧ imbalance L = (4 * (34 : ℕ) * ((34 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 34) (by decide)
    ![11, 10, 28, 20, 19, 17, 30, 18, 32, 29, 5, 25, 16, 7, 0, 27, 13, 8, 3, 1, 33, 12, 26, 15,
      14, 21, 4, 9, 22, 2, 31, 23, 24, 6]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `37`, from a near-perfect permutation of `ℤ_37`. -/
theorem latin37 : ∃ L : Fin 37 → Fin 37 → Fin 37,
    IsLatin L ∧ imbalance L = (4 * (37 : ℕ) * ((37 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 37) (by decide)
    ![7, 25, 12, 8, 27, 2, 20, 6, 28, 0, 10, 1, 14, 30, 31, 16, 3, 9, 33, 34, 21, 26, 36, 18, 5,
      15, 19, 11, 4, 29, 32, 17, 35, 22, 13, 23, 24]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `43`, from a near-perfect permutation of `ℤ_43`. -/
theorem latin43 : ∃ L : Fin 43 → Fin 43 → Fin 43,
    IsLatin L ∧ imbalance L = (4 * (43 : ℕ) * ((43 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 43) (by decide)
    ![4, 2, 21, 41, 34, 22, 24, 15, 26, 10, 1, 17, 18, 29, 28, 12, 42, 9, 20, 30, 7, 25, 35, 6,
      16, 5, 38, 0, 11, 3, 37, 14, 8, 32, 36, 39, 23, 40, 13, 31, 33, 27, 19]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `46`, from a near-perfect permutation of `ℤ_46`. -/
theorem latin46 : ∃ L : Fin 46 → Fin 46 → Fin 46,
    IsLatin L ∧ imbalance L = (4 * (46 : ℕ) * ((46 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 46) (by decide)
    ![0, 23, 44, 22, 28, 19, 39, 20, 35, 37, 14, 6, 40, 41, 33, 17, 32, 3, 7, 13, 15, 16, 34, 21,
      29, 5, 10, 27, 4, 2, 43, 11, 12, 25, 24, 42, 45, 9, 31, 36, 26, 18, 8, 38, 1, 30]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `52`, from a near-perfect permutation of `ℤ_52`. -/
theorem latin52 : ∃ L : Fin 52 → Fin 52 → Fin 52,
    IsLatin L ∧ imbalance L = (4 * (52 : ℕ) * ((52 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 52) (by decide)
    ![29, 38, 1, 0, 13, 11, 21, 25, 45, 14, 30, 4, 15, 28, 23, 24, 31, 12, 48, 50, 10, 34, 37, 49,
      41, 26, 17, 35, 19, 46, 8, 6, 9, 51, 18, 20, 44, 40, 5, 47, 32, 39, 33, 3, 27, 22, 36, 2,
      16, 42, 7, 43]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `55`, from a near-perfect permutation of `ℤ_55`.
Beyond the range `4 ≤ n ≤ 52` of Theorem 6 of the source. -/
theorem latin55 : ∃ L : Fin 55 → Fin 55 → Fin 55,
    IsLatin L ∧ imbalance L = (4 * (55 : ℕ) * ((55 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 55) (by decide)
    ![0, 43, 44, 39, 21, 17, 9, 54, 4, 5, 8, 46, 49, 48, 29, 19, 2, 42, 25, 6, 53, 15, 13, 1, 3,
      26, 33, 18, 35, 47, 10, 28, 51, 50, 7, 45, 23, 40, 24, 38, 52, 14, 34, 16, 32, 30, 22, 20,
      27, 36, 12, 31, 37, 11, 41]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `58`, from a near-perfect permutation of `ℤ_58`.
Beyond the range `4 ≤ n ≤ 52` of Theorem 6 of the source. -/
theorem latin58 : ∃ L : Fin 58 → Fin 58 → Fin 58,
    IsLatin L ∧ imbalance L = (4 * (58 : ℕ) * ((58 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 58) (by decide)
    ![35, 20, 27, 54, 46, 28, 17, 6, 43, 33, 12, 8, 10, 9, 4, 19, 18, 56, 49, 3, 26, 53, 11, 44,
      25, 38, 7, 32, 29, 42, 2, 24, 36, 39, 16, 40, 14, 22, 45, 50, 55, 23, 51, 1, 15, 34, 5, 48,
      37, 52, 47, 41, 0, 31, 21, 30, 57, 13]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `61`, from a near-perfect permutation of `ℤ_61`.
Beyond the range `4 ≤ n ≤ 52` of Theorem 6 of the source. -/
theorem latin61 : ∃ L : Fin 61 → Fin 61 → Fin 61,
    IsLatin L ∧ imbalance L = (4 * (61 : ℕ) * ((61 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 61) (by decide)
    ![0, 22, 55, 58, 45, 43, 19, 41, 37, 4, 39, 34, 25, 23, 52, 26, 47, 20, 16, 59, 48, 35, 30,
      14, 42, 46, 57, 3, 9, 36, 40, 12, 51, 56, 27, 8, 33, 10, 21, 60, 50, 32, 28, 38, 15, 31, 1,
      24, 53, 2, 49, 18, 44, 17, 11, 13, 5, 6, 29, 7, 54]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `64`, from a near-perfect permutation of `ℤ_64`.
Beyond the range `4 ≤ n ≤ 52` of Theorem 6 of the source. -/
theorem latin64 : ∃ L : Fin 64 → Fin 64 → Fin 64,
    IsLatin L ∧ imbalance L = (4 * (64 : ℕ) * ((64 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 64) (by decide)
    ![37, 40, 18, 43, 6, 56, 24, 30, 29, 17, 19, 4, 60, 34, 63, 41, 45, 57, 58, 11, 1, 32, 54, 3,
      48, 46, 22, 55, 31, 20, 5, 52, 49, 50, 0, 51, 36, 39, 27, 35, 33, 15, 8, 26, 14, 38, 2, 10,
      13, 44, 42, 21, 7, 62, 9, 47, 59, 12, 28, 16, 25, 61, 53, 23]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `67`, from a near-perfect permutation of `ℤ_67`.
Beyond the range `4 ≤ n ≤ 52` of Theorem 6 of the source. -/
theorem latin67 : ∃ L : Fin 67 → Fin 67 → Fin 67,
    IsLatin L ∧ imbalance L = (4 * (67 : ℕ) * ((67 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 67) (by decide)
    ![0, 45, 62, 23, 1, 13, 19, 63, 34, 26, 31, 15, 7, 9, 3, 58, 47, 17, 41, 59, 24, 21, 33, 38,
      16, 4, 18, 29, 35, 43, 51, 36, 11, 60, 52, 32, 56, 44, 50, 55, 20, 64, 8, 66, 22, 10, 28,
      39, 53, 2, 65, 14, 54, 42, 5, 6, 46, 12, 61, 57, 27, 30, 48, 40, 37, 25, 49]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `73`, from a near-perfect permutation of `ℤ_73`.
Beyond the range `4 ≤ n ≤ 52` of Theorem 6 of the source. -/
theorem latin73 : ∃ L : Fin 73 → Fin 73 → Fin 73,
    IsLatin L ∧ imbalance L = (4 * (73 : ℕ) * ((73 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 73) (by decide)
    ![0, 6, 42, 18, 66, 30, 70, 31, 4, 38, 32, 13, 50, 55, 7, 14, 41, 19, 69, 71, 8, 62, 61, 49,
      17, 34, 43, 54, 29, 57, 63, 56, 64, 2, 60, 11, 48, 65, 51, 9, 28, 46, 22, 27, 24, 1, 16, 15,
      72, 53, 10, 25, 26, 58, 35, 40, 33, 67, 44, 59, 23, 12, 45, 21, 5, 39, 20, 36, 3, 47, 52,
      68, 37]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- An optimal Latin square of order `79`, from a near-perfect permutation of `ℤ_79`.
Beyond the range `4 ≤ n ≤ 52` of Theorem 6 of the source. -/
theorem latin79 : ∃ L : Fin 79 → Fin 79 → Fin 79,
    IsLatin L ∧ imbalance L = (4 * (79 : ℕ) * ((79 : ℕ) - 1) / 9 : ℚ) :=
  cyclic_half (n := 79) (by decide)
    ![0, 3, 68, 10, 50, 53, 9, 12, 22, 19, 26, 47, 70, 51, 8, 40, 46, 77, 32, 33, 66, 21, 57, 1,
      60, 56, 24, 18, 72, 42, 4, 67, 55, 75, 63, 41, 54, 34, 52, 71, 45, 38, 31, 37, 28, 23, 69,
      15, 74, 20, 29, 43, 48, 61, 13, 2, 59, 14, 6, 7, 35, 36, 49, 16, 30, 65, 76, 44, 17, 11, 5,
      62, 25, 64, 39, 78, 27, 73, 58]
    (Finite.injective_iff_bijective.mp (by decide +kernel)) (by decide +kernel)

/-- For two distinct slots in paired columns, their distance is affine in the
two orientations once their coarse block numbers are fixed. -/
theorem paired_distance (u v : ℕ) (i j : Fin 2) (hne : 2*u+i.val ≠ 2*v+j.val) :
    |(2*(u:ℤ)+i.val) - (2*(v:ℤ)+j.val)| =
    if u < v then 2*((v:ℤ)-u)+j.val-i.val
    else if v < u then 2*((u:ℤ)-v)+i.val-j.val else 1 := by
  have hi := i.isLt
  have hj := j.isLt
  split_ifs with h₁ h₂
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega
  · rcases abs_cases (2 * (u:ℤ) + i.val - (2*(v:ℤ)+j.val)) with h | h <;> omega

theorem position_distance {n : ℕ} (P : Fin n → Fin n ≃ Fin n) (r t : Fin n) :
    rowDist (fun r c => (P r).symm c) r t = ∑ s, |((P r s).val : ℤ) - (P t s).val| := by
  unfold rowDist
  rw [← Equiv.sum_comp (P r)]
  apply sum_congr rfl; intro s _
  rw [← Equiv.sum_comp (P t)]
  simp

/-- Summing the distances from a fixed row gives the same answer for every row. -/
theorem fixed_row_total {n : ℕ} (P : Fin n → Fin n ≃ Fin n)
    (hc : ∀ s, Function.Injective (fun r => P r s)) (r : Fin n) :
    3 * (∑ t, rowDist (fun r c => (P r).symm c) r t) = (n:ℤ)^3-n := by
  let L : Fin n → Fin n → Fin n := fun r => (P r).symm
  have hr : (∑ t, rowDist L r t) = ∑ i : Fin n, ∑ j : Fin n, |(i.val:ℤ)-j.val| := by

    simp_rw [show ∀ t, rowDist L r t = _ from fun t => position_distance P r t]
    rw [Finset.sum_comm]
    calc
      _ = ∑ s, ∑ j : Fin n, |((P r s).val:ℤ) - j.val| := by
        apply sum_congr rfl; intro s _
        let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hc s))
        exact Equiv.sum_comp e (fun j : Fin n => |((P r s).val:ℤ) - j.val|)
      _ = _ := Equiv.sum_comp (P r) (fun i : Fin n => ∑ j : Fin n, |(i.val:ℤ)-j.val|)
  change 3*(∑ t, rowDist L r t) = _
  rw [hr]
  have h := double_sum n
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, |(i:ℤ)-j|)] at h
  simp_rw [← Fin.sum_univ_eq_sum_range (fun j => |((_ : ℕ):ℤ)-j|)] at h
  exact h

theorem position_total {n : ℕ} (P : Fin n → Fin n ≃ Fin n)
    (hc : ∀ s, Function.Injective (fun r => P r s)) :
    3 * (∑ r, ∑ t, rowDist (fun r c => (P r).symm c) r t) = n*((n:ℤ)^3-n) := by
  rw [mul_sum]
  simp_rw [fixed_row_total P hc]
  simp; ring

theorem position_even {n : ℕ} (P : Fin n → Fin n ≃ Fin n) (r t : Fin n) :
    (2:ℤ) ∣ rowDist (fun r c => (P r).symm c) r t := by
  rw [position_distance]
  have eqAbs (a b : ℤ) : |a-b| = a+b-2*min a b := by
    rcases le_total a b with h | h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  simp_rw [eqAbs,sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [Equiv.sum_comp (P r) (fun i : Fin n => (i.val:ℤ)),
      Equiv.sum_comp (P t) (fun i : Fin n => (i.val:ℤ))]
  exact ⟨(∑ i : Fin n, (i.val:ℤ)) - ∑ i, min ((P r i).val:ℤ) (P t i).val, by ring⟩

/-- Reconstruct a Latin square from the positions of its symbols. -/
theorem positions_attain {n : ℕ} (P : Fin n → Fin n ≃ Fin n)
    (hc : ∀ s, Function.Injective (fun r => P r s))
    (hw : ∀ r t, r < t →
      3 * (∑ s, |((P r s).val : ℤ) - (P t s).val|) - (n : ℤ)*(n+1) ∈ ({-2,4} : Finset ℤ)) :
    IsLatin (fun r c => (P r).symm c) ∧
      imbalance (fun r c => (P r).symm c) = (4*n*(n-1)/9 : ℚ) := by
  let L : Fin n → Fin n → Fin n := fun r => (P r).symm
  have hL : IsLatin L := by
    refine ⟨fun r => (P r).symm.bijective, fun c => Finite.injective_iff_bijective.mp ?_⟩
    intro r t he
    change (P r).symm c = (P t).symm c at he
    apply hc ((P r).symm c)
    change (P r) ((P r).symm c) = (P t) ((P r).symm c)
    rw [(P r).apply_symm_apply, he, (P t).apply_symm_apply]
  change IsLatin L ∧ imbalance L = _
  refine ⟨hL, imbalance_eq_of_two_values (L := L) hL ?_ ?_⟩
  · exact position_total P hc
  · intro r t hrt
    simpa [L,position_distance] using hw r t hrt

theorem of_positions {n : ℕ} (P : Fin n → Fin n ≃ Fin n)
    (hc : ∀ s, Function.Injective (fun r => P r s))
    (hw : ∀ r t, r < t →
      3 * (∑ s, |((P r s).val : ℤ) - (P t s).val|) - (n : ℤ)*(n+1) ∈ ({-2,4} : Finset ℤ)) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4*n*(n-1)/9 : ℚ) :=
  ⟨_, positions_attain P hc hw⟩

/-- A binary block certificate can specify positions on any Latin square.
The two injectivity conditions only compare incidences in a common block. -/
theorem of_pairs {n : ℕ} (B : Fin n → Fin n → ℕ) (e : Fin n → Fin n → Fin 2)
    (bound : ∀ r s, 2 * B r s + (e r s).val < n)
    (hr : ∀ r s t, B r s = B r t → e r s = e r t → s = t)
    (hc : ∀ r t s, B r s = B t s → e r s = e t s → r = t)
    (hw : ∀ r t, r < t →
      3 * (∑ s, (if B r s < B t s then
          2*((B t s:ℤ)-B r s)+(e t s).val-(e r s).val
        else if B t s < B r s then
          2*((B r s:ℤ)-B t s)+(e r s).val-(e t s).val else 1)) -
        (n:ℤ)*(n+1) ∈ ({-2,4} : Finset ℤ)) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4*n*(n-1)/9 : ℚ) := by
  let p (r s : Fin n) : Fin n := ⟨2*B r s+(e r s).val, bound r s⟩
  have splitPos {r t s u : Fin n} (he : p r s = p t u) :
      B r s = B t u ∧ e r s = e t u := by
    have he' := congrArg Fin.val he
    change 2*B r s+(e r s).val = 2*B t u+(e t u).val at he'
    have h₁ := (e r s).isLt
    have h₂ := (e t u).isLt
    exact ⟨by omega, Fin.ext (by omega)⟩
  have inj (r : Fin n) : Function.Injective (p r) := fun s t h =>
    hr r s t (splitPos h).1 (splitPos h).2
  let P (r : Fin n) := Equiv.ofBijective (p r) (Finite.injective_iff_bijective.mp (inj r))
  have cols (s : Fin n) : Function.Injective (fun r => P r s) := fun r t h =>
    hc r t s (splitPos h).1 (splitPos h).2
  apply of_positions P cols
  intro r t hrt
  convert hw r t hrt using 3
  apply sum_congr rfl; intro s _
  have hne : (p r s).val ≠ (p t s).val :=
    fun h => hrt.ne (cols s (Fin.ext h))
  simpa [P,p] using paired_distance (B r s) (B t s) (e r s) (e t s) hne

/-- Merging positions zero and one removes a constant two from the distance
of two distinct rows. This proves invariance under an extreme-column trade. -/
theorem merge_first_two {n : ℕ} [NeZero n] (P : Fin n → Fin n ≃ Fin n)
    (hc : ∀ s, Function.Injective (fun r => P r s)) (r t : Fin n) (hrt : r ≠ t) :
    rowDist (fun r c => (P r).symm c) r t =
      (∑ s, |max 1 ((P r s).val:ℤ) - max 1 ((P t s).val:ℤ)|) + 2 := by
  have point (a b : ℕ) (hne : a ≠ b) : |(a:ℤ)-b| =
      |max 1 (a:ℤ)-max 1 (b:ℤ)| + (if a=0 then 1 else 0) + (if b=0 then 1 else 0) := by
    simp only [abs_eq_max_neg,max_def]
    split_ifs <;> omega
  have zero_sum (a : Fin n) : (∑ s, if (P a s).val=0 then (1:ℤ) else 0)=1 := by
    rw [Equiv.sum_comp (P a) (fun i : Fin n => if i.val=0 then (1:ℤ) else 0)]
    have hc0 (i : Fin n) : i.val=0 ↔ i=0 := ⟨fun h => Fin.ext (by simpa using h), fun h => by simp [h]⟩
    simp_rw [hc0]; simp
  rw [position_distance]
  have apply_point (s : Fin n) := point (P r s).val (P t s).val (fun h => hrt (hc s (Fin.ext h)))
  simp_rw [apply_point, sum_add_distrib, zero_sum]
  ring

theorem extreme_trade_invariance {n : ℕ} [NeZero n] (P Q : Fin n → Fin n ≃ Fin n)
    (hp : ∀ s, Function.Injective (fun r => P r s))
    (hq : ∀ s, Function.Injective (fun r => Q r s))
    (same : ∀ r s, max 1 ((P r s).val:ℤ) = max 1 ((Q r s).val:ℤ)) (r t : Fin n) (hrt : r ≠ t) :
    rowDist (fun r c => (P r).symm c) r t = rowDist (fun r c => (Q r).symm c) r t := by
  rw [merge_first_two P hp r t hrt, merge_first_two Q hq r t hrt]
  simp_rw [same]

/-- Any loop isotopic to a group is associative: transport its operation to
the group, where it is multiplication with a fixed middle factor. -/
theorem assoc_of_group_isotope {A G : Type} [Group G] (L : A → A → A) (e : A)
    (idL : ∀ x, L e x = x) (idR : ∀ x, L x e = x)
    (α β γ : A ≃ G) (isotopy : ∀ x y, γ (L x y) = α x * β y) (x y z : A) :
    L (L x y) z = L x (L y z) := by
  have ha (i : A) : α i = γ i * (β e)⁻¹ := by
    calc
      α i = (α i * β e) * (β e)⁻¹ := by group
      _ = _ := by rw [← isotopy,idR]
  have hb (i : A) : β i = (α e)⁻¹ * γ i := by
    calc
      β i = (α e)⁻¹ * (α e * β i) := by group
      _ = _ := by rw [← isotopy,idL]
  let c := (β e)⁻¹ * (α e)⁻¹
  have form (i j : A) : γ (L i j) = γ i * c * γ j := by
    rw [isotopy,ha i,hb j]; simp [c,mul_assoc]
  apply γ.injective
  simp only [form,mul_assoc]

/-- A reduced optimal loop of order 10 with an explicit failure of associativity. -/
theorem nonassociative10 :
    ∃ L : Fin 10 → Fin 10 → Fin 10, IsLatin L ∧ imbalance L = (40:ℚ) ∧
      (∀ x, L 0 x = x ∧ L x 0 = x) ∧ L (L 1 1) 2 ≠ L 1 (L 1 2) := by
  let L : Fin 10 → Fin 10 → Fin 10 :=
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
      ![1, 3, 8, 9, 7, 4, 0, 6, 2, 5],
      ![2, 8, 7, 5, 1, 0, 9, 3, 6, 4],
      ![3, 9, 5, 2, 6, 7, 1, 0, 4, 8],
      ![4, 7, 1, 6, 2, 9, 5, 8, 0, 3],
      ![5, 4, 0, 7, 9, 3, 8, 2, 1, 6],
      ![6, 0, 9, 1, 5, 8, 7, 4, 3, 2],
      ![7, 6, 3, 0, 8, 2, 4, 5, 9, 1],
      ![8, 5, 6, 4, 3, 1, 2, 9, 7, 0],
      ![9, 2, 4, 8, 0, 6, 3, 1, 5, 7]]
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · unfold IsLatin; dsimp only [L]; constructor <;> decide +kernel
  · dsimp only [L]; decide +kernel
  · dsimp only [L]; decide +kernel
  · dsimp only [L]; decide +kernel

/-- A reduced optimal loop of order 16 with an explicit failure of associativity. -/
theorem nonassociative16 :
    ∃ L : Fin 16 → Fin 16 → Fin 16, IsLatin L ∧ imbalance L = (320/3:ℚ) ∧
      (∀ x, L 0 x = x ∧ L x 0 = x) ∧ L (L 2 1) 1 ≠ L 2 (L 1 1) := by
  let L : Fin 16 → Fin 16 → Fin 16 :=
    ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
      ![1, 4, 13, 12, 15, 11, 7, 3, 2, 8, 14, 10, 6, 9, 5, 0],
      ![2, 8, 15, 5, 13, 6, 10, 14, 4, 1, 3, 7, 11, 0, 12, 9],
      ![3, 7, 5, 8, 12, 4, 13, 9, 14, 10, 0, 15, 2, 11, 1, 6],
      ![4, 15, 9, 6, 0, 10, 3, 12, 13, 2, 5, 14, 7, 8, 11, 1],
      ![5, 14, 6, 4, 11, 13, 0, 1, 12, 3, 8, 9, 15, 7, 2, 10],
      ![6, 12, 10, 13, 7, 0, 8, 2, 11, 5, 4, 1, 9, 14, 15, 3],
      ![7, 6, 14, 9, 3, 1, 2, 13, 10, 11, 15, 4, 8, 5, 0, 12],
      ![8, 9, 4, 14, 2, 12, 11, 10, 1, 0, 7, 6, 5, 15, 3, 13],
      ![9, 13, 1, 10, 8, 3, 5, 11, 0, 15, 6, 12, 14, 4, 7, 2],
      ![10, 11, 3, 0, 14, 8, 4, 15, 7, 6, 13, 2, 1, 12, 9, 5],
      ![11, 5, 7, 15, 10, 9, 1, 4, 6, 12, 2, 8, 0, 3, 13, 14],
      ![12, 3, 11, 2, 6, 15, 9, 8, 5, 14, 1, 0, 13, 10, 4, 7],
      ![13, 2, 0, 11, 9, 7, 14, 5, 15, 4, 12, 3, 10, 1, 6, 8],
      ![14, 10, 12, 1, 5, 2, 15, 0, 3, 7, 9, 13, 4, 6, 8, 11],
      ![15, 0, 8, 7, 1, 14, 12, 6, 9, 13, 11, 5, 3, 2, 10, 4]]
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · unfold IsLatin; dsimp only [L]; constructor <;> decide +kernel
  · dsimp only [L]; decide +kernel
  · dsimp only [L]; decide +kernel
  · dsimp only [L]; decide +kernel

/-- At equality every pair saturates the parity bound. The finite sum of
nonnegative slacks is zero, so each individual slack is zero. -/
theorem window_of_optimal {n : ℕ} {L : Fin n → Fin n → Fin n} (h : IsLatin L)
    (hn : n % 3 = 1)
    (hT : 3 * ∑ r, ∑ t, rowDist L r t = n * ((n:ℤ)^3-n))
    (evenD : ∀ r t, (2:ℤ) ∣ rowDist L r t)
    (opt : imbalance L = (4*n*(n-1)/9 : ℚ)) (r t : Fin n) (hrt : r<t) :
    3*rowDist L r t-(n:ℤ)*(n+1) ∈ ({-2,4} : Finset ℤ) := by
  classical
  set x : Fin n → Fin n → ℤ := fun r₁ r₂ => 3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1) with hxdef
  set P : (Fin n → Fin n → ℤ) → ℤ := fun f => ∑ a, ∑ b, if a < b then f a b else 0 with hP
  have hD := symm_split (fun a b => rowDist L a b) (rowDist_symm L)
  simp only [rowDist_self h, sum_const_zero, add_zero] at hD
  have hM := symm_split (n := n) (fun (_ : Fin n) (_ : Fin n) => (1 : ℤ)) (fun _ _ => rfl)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hM
  have hsumx : P x = 3 * P (fun a b => rowDist L a b) - (n : ℤ) * (n + 1) * P (fun _ _ => 1) := by
    simp only [hP, hxdef, mul_sum]
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro a _
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro b _
    split_ifs <;> ring
  have hM2 : (2 : ℤ) * P (fun _ _ => 1) = n * n - n := by
    simp only [hP]; linarith
  have hx0 : P x = 0 := by
    rw [hsumx]
    have e1 : (2 : ℤ) * P (fun a b => rowDist L a b) = ∑ a, ∑ b, rowDist L a b := hD.symm
    have : (2 : ℤ) * (3 * P (fun a b => rowDist L a b) - (n : ℤ) * (n + 1) * P (fun _ _ => 1)) =
        0 := by
      nlinarith [e1, hM2, hT]
    linarith
  have hN : ((n:ℤ)*(n+1)) % 6 = 2 := by
    have hn6 : (n:ℤ)%6 = 1 ∨ (n:ℤ)%6=4 := by omega
    rcases hn6 with h1 | h1 <;> rw [Int.mul_emod, Int.add_emod, h1] <;> norm_num
  have modx (a b : Fin n) : x a b % 6 = 4 := by
    obtain ⟨w, hw⟩ := evenD a b
    have h' : x a b = 6*w-(n:ℤ)*(n+1) := by simp only [hxdef, hw]; ring
    omega
  let slack (a b : Fin n) := if a<b then 3*|x a b|-x a b-8 else 0
  have nonneg (a b : Fin n) : 0 ≤ slack a b := by
    dsimp [slack]
    split_ifs
    · have hm := modx a b
      rcases abs_cases (x a b) with hh | hh <;> omega
    · omega
  have himb : imbalance L = (1/3:ℚ)*(P (fun a b => |x a b|):ℚ) := by
    simp only [imbalance,hP,hxdef]; push_cast; rfl
  rw [himb] at opt
  have hq : (3:ℚ)*(P (fun a b => |x a b|):ℚ) = 4*((n:ℚ)*n-n) := by linarith [opt]
  have habs : (3:ℤ)*P (fun a b => |x a b|) = 4*((n:ℤ)*n-n) := by exact_mod_cast hq
  have allzero : ∑ a, ∑ b, slack a b = 0 := by
    have he : ∑ a, ∑ b, slack a b =
        3*P (fun a b => |x a b|) - P x - 8*P (fun _ _ => 1) := by
      simp only [hP, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
      simp only [slack]; split_ifs <;> ring
    rw [he,hx0]; linarith
  have rz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a (_ : a ∈ (univ : Finset (Fin n))) => sum_nonneg (fun b _ => nonneg a b))).mp allzero r (mem_univ r)
  have sz := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => nonneg r b)).mp rz t (mem_univ t)
  simp only [slack,if_pos hrt] at sz
  change x r t ∈ ({-2,4} : Finset ℤ)
  simp only [mem_insert,mem_singleton]
  rcases abs_cases (x r t) with hh | hh <;> omega

/-- Forgetting the low binary digit of every column recovers a feasible
certificate from any attaining square. The paired-block formulation is exact. -/
theorem pairs_of_attainment {n : ℕ} (hn : n%3=1) (L : Fin n → Fin n → Fin n)
    (latin : IsLatin L) (opt : imbalance L = (4*n*(n-1)/9 : ℚ)) :
    ∃ (B : Fin n → Fin n → ℕ) (e : Fin n → Fin n → Fin 2),
    (∀ r s, 2 * B r s + (e r s).val < n) ∧
    (∀ r s t, B r s = B r t → e r s = e r t → s = t) ∧
    (∀ r t s, B r s = B t s → e r s = e t s → r = t) ∧
    ∀ r t, r < t →
      3 * (∑ s, (if B r s < B t s then
          2*((B t s:ℤ)-B r s)+(e t s).val-(e r s).val
        else if B t s < B r s then
          2*((B r s:ℤ)-B t s)+(e r s).val-(e t s).val else 1)) -
        (n:ℤ)*(n+1) ∈ ({-2,4} : Finset ℤ) := by
  let P (r : Fin n) : Fin n ≃ Fin n := (Equiv.ofBijective _ (latin.1 r)).symm
  have hc (s : Fin n) : Function.Injective (fun r => P r s) := by
    intro r t he
    change P r s = P t s at he
    apply (latin.2 (P t s)).1
    have eqv (a : Fin n) : L a (P a s) = s := (Equiv.ofBijective _ (latin.1 a)).apply_symm_apply s
    calc
      L r (P t s) = L r (P r s) := by rw [he]
      _ = s := eqv r
      _ = L t (P t s) := (eqv t).symm
  have win (r t : Fin n) (hrt : r<t) := window_of_optimal latin hn
    (position_total P hc) (position_even P) opt r t hrt
  let B (r s : Fin n) := (P r s).val / 2
  let e (r s : Fin n) : Fin 2 := ⟨(P r s).val % 2, Nat.mod_lt _ (by decide)⟩
  have decomp (r s : Fin n) : 2*B r s + (e r s).val = (P r s).val := by
    exact Nat.div_add_mod _ _
  refine ⟨B,e, fun r s => by rw [decomp]; exact (P r s).isLt, ?_, ?_, ?_⟩
  · intro r s t hb he
    apply (P r).injective
    apply Fin.ext
    rw [← decomp r s, ← decomp r t, hb, he]
  · intro r t s hb he
    apply hc s
    apply Fin.ext
    rw [← decomp r s, ← decomp t s, hb, he]
  · intro r t hrt
    have hh := win r t hrt
    change 3*rowDist (fun r c => (P r).symm c) r t - _ ∈ _ at hh
    rw [position_distance] at hh
    convert hh using 3
    apply sum_congr rfl; intro s _
    have neq : 2*B r s+(e r s).val ≠ 2*B t s+(e t s).val := by
      rw [decomp, decomp]
      exact fun h => hrt.ne (hc s (Fin.ext h))
    have h := paired_distance (B r s) (B t s) (e r s) (e t s) neq
    have dr : (2:ℤ)*B r s+(e r s).val = (P r s).val := by exact_mod_cast decomp r s
    have dt : (2:ℤ)*B t s+(e t s).val = (P t s).val := by exact_mod_cast decomp t s
    rw [dr,dt] at h
    exact h.symm

/-- A rank layout on a finite abelian group provides row positions by translation.
The ordering of the group elements used as row and symbol names is arbitrary. -/
theorem of_additive_layout {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ}
    (name : G ≃ Fin n) (σ : G → Fin n) (bij : Function.Bijective σ)
    (win : ∀ t : G, t ≠ 0 →
      3 * (∑ x : G, |((σ x).val:ℤ) - (σ (x+t)).val|) - (n:ℤ)*(n+1) ∈
        ({-2,4} : Finset ℤ)) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4*n*(n-1)/9 : ℚ) := by
  let e := Equiv.ofBijective σ bij
  let T (r : Fin n) := name.symm.trans (Equiv.addRight (name.symm r))
  let P (r : Fin n) := (T r).trans e
  apply of_positions P
  · intro s r t h
    change σ (name.symm s + name.symm r) = σ (name.symm s + name.symm t) at h
    exact name.symm.injective (add_left_cancel (bij.1 h))
  · intro r t hrt
    let u := name.symm t - name.symm r
    have hu : u ≠ 0 := fun h => hrt.ne ((name.symm.injective (sub_eq_zero.mp h)).symm)
    have h := win u hu
    rw [← Equiv.sum_comp (T r) (fun x => |((σ x).val:ℤ) - (σ (x+u)).val|)] at h
    simpa [P,T,e,u,add_assoc] using h

theorem product4x4 :
    ∃ L : Fin 16 → Fin 16 → Fin 16, IsLatin L ∧ imbalance L = (4*(16:ℕ)*((16:ℕ)-1)/9 : ℚ) := by
  let σ : Fin 4 × Fin 4 → Fin 16 := fun x =>
    ![6, 4, 14, 9, 12, 0, 10, 13, 3, 1, 11, 2, 7, 15, 5, 8] (finProdFinEquiv x)
  have hi : Function.Bijective σ := by constructor <;> unfold σ <;> decide +kernel
  exact of_additive_layout finProdFinEquiv σ hi
    (by unfold σ; decide +kernel)

theorem product2x8 :
    ∃ L : Fin 16 → Fin 16 → Fin 16, IsLatin L ∧ imbalance L = (4*(16:ℕ)*((16:ℕ)-1)/9 : ℚ) := by
  let σ : Fin 2 × Fin 8 → Fin 16 := fun x =>
    ![0, 6, 7, 2, 4, 5, 14, 13, 10, 12, 9, 8, 11, 3, 15, 1] (finProdFinEquiv x)
  have hi : Function.Bijective σ := by constructor <;> unfold σ <;> decide +kernel
  exact of_additive_layout finProdFinEquiv σ hi
    (by unfold σ; decide +kernel)

theorem product5x5 :
    ∃ L : Fin 25 → Fin 25 → Fin 25, IsLatin L ∧ imbalance L = (4*(25:ℕ)*((25:ℕ)-1)/9 : ℚ) := by
  let σ : Fin 5 × Fin 5 → Fin 25 := fun x =>
    ![22, 9, 11, 10, 13, 15, 18, 4, 2, 24, 23, 8, 12, 19, 17, 14, 16, 6, 20, 3, 1, 5, 0, 21, 7] (finProdFinEquiv x)
  have hi : Function.Bijective σ := by constructor <;> unfold σ <;> decide +kernel
  exact of_additive_layout finProdFinEquiv σ hi
    (by unfold σ; decide +kernel)

theorem product2x14 :
    ∃ L : Fin 28 → Fin 28 → Fin 28, IsLatin L ∧ imbalance L = (4*(28:ℕ)*((28:ℕ)-1)/9 : ℚ) := by
  let σ : Fin 2 × Fin 14 → Fin 28 := fun x =>
    ![11, 22, 15, 10, 21, 12, 1, 27, 24, 25, 2, 9, 4, 26, 3, 17, 5, 20, 23, 0, 18, 19, 16, 8, 13, 14, 7, 6] (finProdFinEquiv x)
  have hi : Function.Bijective σ := by constructor <;> unfold σ <;> decide +kernel
  exact of_additive_layout finProdFinEquiv σ hi
    (by unfold σ; decide +kernel)

theorem product4x10 :
    ∃ L : Fin 40 → Fin 40 → Fin 40, IsLatin L ∧ imbalance L = (4*(40:ℕ)*((40:ℕ)-1)/9 : ℚ) := by
  let σ : Fin 4 × Fin 10 → Fin 40 := fun x =>
    ![30, 16, 9, 18, 5, 15, 6, 2, 20, 27, 12, 32, 38, 23, 39, 37, 19, 3, 29, 21, 13, 36, 1, 24, 7, 31, 25, 11, 17, 35, 33, 34, 28, 10, 4, 22, 14, 26, 0, 8] (finProdFinEquiv x)
  have hi : Function.Bijective σ := by constructor <;> unfold σ <;> decide +kernel
  exact of_additive_layout finProdFinEquiv σ hi
    (by unfold σ; decide +kernel)

theorem product7x7 :
    ∃ L : Fin 49 → Fin 49 → Fin 49, IsLatin L ∧ imbalance L = (4*(49:ℕ)*((49:ℕ)-1)/9 : ℚ) := by
  let σ : Fin 7 × Fin 7 → Fin 49 := fun x =>
    ![41, 33, 13, 48, 15, 32, 0, 24, 1, 6, 12, 43, 27, 47, 25, 17, 18, 4, 45, 20, 19, 30, 2, 14, 29, 46, 44, 3, 10, 7, 42, 5, 8, 11, 36, 38, 37, 22, 35, 34, 26, 21, 16, 31, 23, 40, 39, 28, 9] (finProdFinEquiv x)
  have hi : Function.Bijective σ := by constructor <;> unfold σ <;> decide +kernel
  exact of_additive_layout finProdFinEquiv σ hi
    (by unfold σ; decide +kernel)

/-- For a fixed-point-free involution the distance residue modulo four is
independent of the pairing. Both copies of each shorter endpoint cancel. -/
theorem involution_distance_mod_four {G : Type} [Fintype G]
    (v : G → ℤ) (inj : Function.Injective v) (f : G ≃ G)
    (inv : ∀ x, f (f x) = x) (free : ∀ x, f x ≠ x) :
    (4 : ℤ) ∣ (∑ x, |v x - v (f x)|) - 2 * ∑ x, v x := by
  let low (x : G) : ℤ := if v x < v (f x) then v x else 0
  have point (x : G) : |v x - v (f x)| =
      v x + v (f x) - 2 * (low x + low (f x)) := by
    have hne : v (f x) ≠ v x := fun h => free x (inj h)
    rcases lt_or_gt_of_ne hne with h | h
    · simp [low,inv,h,not_lt.mpr h.le,abs_of_nonneg (sub_nonneg.mpr h.le)]; ring
    · simp [low,inv,h,not_lt.mpr h.le,abs_of_nonpos (sub_nonpos.mpr h.le)]; ring
  refine ⟨-(∑ x, low x), ?_⟩
  simp_rw [point]
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib,
    Equiv.sum_comp f v, Equiv.sum_comp f low]
  ring

/-- No labeling of an elementary abelian 2-group of admissible order > 1 can
have all nonzero shift distances in the target window. -/
theorem no_exponent_two_layout {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ}
    (large : 1 < n) (name : G ≃ Fin n)
    (expTwo : ∀ x : G, x+x=0) :
    ¬ ∀ t : G, t ≠ 0 →
      3 * (∑ x : G, |((name x).val:ℤ) - (name (x+t)).val|) - (n:ℤ)*(n+1)
        ∈ ({-2,4} : Finset ℤ) := by
  intro window
  let v (x : G) : ℤ := (name x).val
  let D (t : G) : ℤ := ∑ x, |v x - v (x+t)|
  have inj : Function.Injective v := by
    intro x y h
    apply name.injective
    apply Fin.ext
    change ((name x).val : ℤ) = (name y).val at h
    exact_mod_cast h
  have res (t : G) (ht : t ≠ 0) : (4:ℤ) ∣ D t - 2*∑ x, v x := by
    apply involution_distance_mod_four v inj (Equiv.addRight t)
    · intro x; simp [add_assoc, expTwo]
    · intro x h; exact ht (by simpa using h)
  let t₀ : G := name.symm ⟨0,by omega⟩
  let t₁ : G := name.symm ⟨1,by omega⟩
  have diff : t₀ ≠ t₁ := fun h => by
    have he := congrArg (fun x => (name x).val) h
    simp [t₀,t₁] at he
  obtain ⟨u, hu⟩ : ∃ u : G, u ≠ 0 := by
    by_cases h : t₀ = 0
    · exact ⟨t₁,fun h' => diff (h.trans h'.symm)⟩
    · exact ⟨_,h⟩
  have same (t : G) (ht : t≠0) : D t = D u := by
    have h₁ := window t ht
    have h₂ := window u hu
    change 3*D t - _ ∈ _ at h₁
    change 3*D u - _ ∈ _ at h₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    obtain ⟨a, ha⟩ := res t ht
    obtain ⟨b, hb⟩ := res u hu
    omega
  have tally : ∑ t, D t = ((n:ℤ)-1)*D u := by
    classical
    have each (t : G) : D t = if t=0 then 0 else D u := by
      split_ifs with h
      · subst t; simp [D]
      · exact same t h
    rw [sum_congr rfl (fun t _ => each t)]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
    have hf : (univ.filter (fun t : G => ¬t=0)) = univ.erase 0 := by ext x; simp
    rw [hf, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_congr name,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n)]
    simp
  have total : 3 * ∑ t, D t = (n:ℤ)^3-n := by
    have h := double_sum n
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, |(i:ℤ)-j|)] at h
    simp_rw [← Fin.sum_univ_eq_sum_range (fun j => |((_ : ℕ):ℤ)-j|)] at h
    rw [← h]
    congr 1
    unfold D
    rw [Finset.sum_comm, ← Equiv.sum_comp name (fun i : Fin n => ∑ j : Fin n, |(i.val:ℤ)-j.val|)]
    apply sum_congr rfl; intro x _
    exact Equiv.sum_comp ((Equiv.addLeft x).trans name)
      (fun j : Fin n => |(v x) - j.val|)
  rw [tally] at total
  have he : ((n:ℤ)-1)*(3*D u-(n:ℤ)*(n+1))=0 := by nlinarith [total]
  rcases mul_eq_zero.mp he with h | h
  · omega
  · have hwin := window u hu
    change 3*D u - _ ∈ _ at hwin
    simp [h] at hwin

/-- At even orders, each nonidentity involution in a regular group layout
must have the upper distance. The row total bounds their number. -/
theorem involution_count_bound {G : Type} [Fintype G] [Group G] {n : ℕ}
    (hn : Even n) (e : G ≃ Fin n) (S : Finset G)
    (hs : ∀ t ∈ S, t ≠ 1 ∧ t*t=1)
    (win : ∀ t : G, t ≠ 1 →
      3*(∑ x : G, |((e x).val:ℤ)-(e (x*t)).val|) - (n:ℤ)*(n+1) ∈ ({-2,4} : Finset ℤ)) :
    3*S.card ≤ n-1 := by
  classical
  let v (x : G) : ℤ := (e x).val
  let D (t : G) := ∑ x : G, |v x-v (x*t)|
  let U := (univ : Finset G).erase 1
  have hp : 0 < n := Nat.zero_lt_of_lt (e 1).isLt
  have hv : 2*∑ x, v x = (n:ℤ)*(n-1) := by
    change 2*(∑ x, (fun i : Fin n => (i.val:ℤ)) (e x)) = _
    rw [Equiv.sum_comp e (fun i : Fin n => (i.val:ℤ)), Fin.sum_univ_eq_sum_range]
    have h := sum_range_id_mul_two n
    have z : ((∑ i ∈ range n, i : ℕ):ℤ)*2 = ((n*(n-1):ℕ):ℤ) := by exact_mod_cast h
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at z
    linarith
  have inj : Function.Injective v := by
    intro x y h; apply e.injective; apply Fin.ext
    change ((e x).val:ℤ) = (e y).val at h
    exact_mod_cast h
  have high (t : G) (ht : t ∈ S) : 3*D t-(n:ℤ)*(n+1)=4 := by
    obtain ⟨hne,inv⟩ := hs t ht
    obtain ⟨a, ha⟩ := involution_distance_mod_four v inj (Equiv.mulRight t)
      (fun x => by change x*t*t=x; simp [mul_assoc,inv])
      (fun x h => hne (mul_left_cancel (show x*t=x*1 by simpa using h)))
    change D t-2*∑ x, v x = 4*a at ha
    rw [hv] at ha
    have h := win t hne
    change 3*D t-(n:ℤ)*(n+1) ∈ _ at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h | h
    · obtain ⟨k,hk⟩ := hn
      have he : (n:ℤ)=2*(k:ℤ) := by omega
      have ez : 2*(3*a+2*(k:ℤ)^2-2*k) = -1 := by rw [he] at ha h; nlinarith
      omega
    · exact h
  have total : 3 * ∑ t, D t = (n:ℤ)^3-n := by
    have h := double_sum n
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, |(i:ℤ)-j|)] at h
    simp_rw [← Fin.sum_univ_eq_sum_range (fun j => |((_ : ℕ):ℤ)-j|)] at h
    rw [← h]; congr 1; unfold D
    rw [Finset.sum_comm, ← Equiv.sum_comp e (fun i : Fin n => ∑ j : Fin n, |(i.val:ℤ)-j.val|)]
    apply sum_congr rfl; intro x _
    exact Equiv.sum_comp ((Equiv.mulLeft x).trans e) (fun j : Fin n => |v x-j.val|)
  have z : D 1 = 0 := by simp [D]
  have reduced : ∑ t ∈ U, D t = ∑ t, D t := by
    simpa only [U,z,add_zero] using (sum_erase_add univ D (mem_univ (1:G)))
  have size : (U.card:ℤ) = (n:ℤ)-1 := by
    simp [U,card_erase_of_mem,Fintype.card_congr e,Nat.cast_sub (by omega : 1 ≤ n)]
  have sub : S ⊆ U := fun t ht => mem_erase.mpr ⟨(hs t ht).1, mem_univ t⟩
  have le : ∑ t ∈ U, (if t ∈ S then (6:ℤ) else 0) ≤
      ∑ t ∈ U, (3*D t - ((n:ℤ)*(n+1)-2)) := by
    apply sum_le_sum; intro t ht
    by_cases h : t ∈ S
    · rw [if_pos h]; linarith [high t h]
    · rw [if_neg h]
      have ha := win t (mem_erase.mp ht).1
      change 3*D t-(n:ℤ)*(n+1) ∈ _ at ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with ha | ha <;> linarith
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul] at le
  have filter : U.filter (fun t => t ∈ S) = S := by ext t; simp only [mem_filter]; exact ⟨And.right,fun ht => ⟨sub ht,ht⟩⟩
  rw [filter,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,size,reduced,total] at le
  have card : 3*(S.card:ℤ) ≤ (n:ℤ)-1 := by nlinarith
  omega

/-- Every dihedral group of order 2m has m reflections, too many for
a layout with all nonzero shifts in the optimal distance window. -/
theorem no_dihedral_layout (m : ℕ) [NeZero m] (e : DihedralGroup m ≃ Fin (2*m)) :
    ¬ ∀ t : DihedralGroup m, t ≠ 1 →
      3*(∑ x, |((e x).val:ℤ)-(e (x*t)).val|) - (2*m:ℕ)*(↑(2*m:ℕ)+1:ℤ)
        ∈ ({-2,4} : Finset ℤ) := by
  classical
  intro win
  let f : ZMod m ↪ DihedralGroup m := ⟨DihedralGroup.sr,fun _ _ h => DihedralGroup.sr.inj h⟩
  let S := univ.map f
  have hs (t) (ht : t ∈ S) : t ≠ 1 ∧ t*t=1 := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp ht
    change DihedralGroup.sr i ≠ 1 ∧ _
    constructor
    · rw [DihedralGroup.one_def]; intro h; cases h
    · exact DihedralGroup.sr_mul_self i
  have bound := involution_count_bound (even_two_mul _) e S hs win
  have size : S.card = m := by simp [S]
  rw [size] at bound
  have := NeZero.pos m
  omega

/-- Ordering the rows, symbols and physical columns of a group table independently
still forces every right shift to satisfy the distance window at equality. -/
theorem regular_window_of_attainment {G : Type} [Fintype G] [Group G] {n : ℕ}
    (hn : n%3=1) (rows syms cols : G ≃ Fin n) :
    let P (r : Fin n) := (syms.symm.trans (Equiv.mulRight (rows.symm r))).trans cols
    let L (r c : Fin n) := (P r).symm c
    IsLatin L → imbalance L = (4*n*(n-1)/9 : ℚ) →
    ∀ t : G, t ≠ 1 → 3*(∑ x, |((cols x).val:ℤ)-(cols (x*t)).val|)
      - (n:ℤ)*(n+1) ∈ ({-2,4} : Finset ℤ) := by
  intro P L latin opt t ht
  have hc (s : Fin n) : Function.Injective (fun r => P r s) := by
    intro r q h
    exact rows.symm.injective (mul_left_cancel (cols.injective h))
  have hw (r q : Fin n) (h : r<q) := window_of_optimal latin hn
    (position_total P hc) (position_even P) opt r q h
  have distinct : rows (1:G) ≠ rows t := fun h => ht (rows.injective h).symm
  have win : 3*rowDist L (rows 1) (rows t) - (n:ℤ)*(n+1) ∈ ({-2,4} : Finset ℤ) := by
    rcases lt_or_gt_of_ne distinct with h | h
    · exact hw _ _ h
    · rw [rowDist_symm]; exact hw _ _ h
  change 3*rowDist (fun r c => (P r).symm c) _ _ - _ ∈ _ at win
  rw [position_distance] at win
  rw [← Equiv.sum_comp syms (fun s => |((P (rows 1) s).val:ℤ)-(P (rows t) s).val|)] at win
  simpa [P] using win

theorem no_dihedral_attainment (m : ℕ) [NeZero m] (hn : (2*m)%3=1)
    (rows syms cols : DihedralGroup m ≃ Fin (2*m)) :
    let P (r : Fin (2*m)) := (syms.symm.trans (Equiv.mulRight (rows.symm r))).trans cols
    let L (r c : Fin (2*m)) := (P r).symm c
    ¬ (IsLatin L ∧ imbalance L = (4*(2*m:ℕ)*((2*m:ℕ)-1)/9 : ℚ)) := by
  intro P L h
  exact no_dihedral_layout m cols (regular_window_of_attainment hn rows syms cols h.1 h.2)

/-- The footrule distance splits exactly at any integer cut. -/
theorem split_at_level (a b m : ℤ) : |a-b| =
    |max 0 (m-a)-max 0 (m-b)| + |max 0 (a-m)-max 0 (b-m)| := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> omega

theorem neg_shift_distance {G : Type} [Fintype G] [AddCommGroup G] (v : G → ℤ) (t : G) :
    (∑ x, |v x - v (x + -t)|) = ∑ x, |v x - v (x+t)| := by
  rw [← Equiv.sum_comp (Equiv.addRight t) (fun x => |v x-v (x + -t)|)]
  apply sum_congr rfl; intro x _
  simp [abs_sub_comm]

/-- A quarter turn on the domain carries all lower weights to upper weights.
Its square is negation. Each pair of opposite shifts has the same distance,
so it suffices to use one representative of each four-element orbit. -/
theorem quarter_turn_distance {G : Type} [Fintype G] [AddCommGroup G]
    (g : G ≃+ G) (v : G → ℤ) (m : ℤ) (square : ∀ x, g (g x) = -x)
    (paired : ∀ x, max 0 (v (g x)-m) = max 0 (m-v x)) (t : G) :
    (∑ x, |v x-v (x+g t)|) = ∑ x, |v x-v (x+t)| := by
  let w (x : G) := max 0 (m-v x)
  let hi (x : G) := max 0 (v x-m)
  let D (f : G → ℤ) (s : G) := ∑ x, |f x-f (x+s)|
  have components (s : G) : D v s = D w s + D hi s := by
    dsimp [D]
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun x _ => split_at_level _ _ _)
  have upper (s : G) : D hi (g s) = D w s := by
    dsimp [D]
    rw [← Equiv.sum_comp g.toEquiv (fun x => |hi x - hi (x+g s)|)]
    apply sum_congr rfl; intro x _
    change |hi (g x)-hi (g x+g s)| = _
    rw [←map_add]
    simp only [hi,paired,w]
  have atTurn (s : G) : D v (g s) = D w (g s)+D w s := by rw [components,upper]
  have h₁ := atTurn t
  have h₂ := atTurn (g t)
  rw [square] at h₂
  have he (f : G → ℤ) : D f (-t) = D f t := neg_shift_distance f t
  rw [he v,he w] at h₂
  change D v (g t) = D v t
  linarith

/-- The weighted overlap of the lower half and its shifts gives the entire
distance. For positive weights h-i in increasing rank order, each overlap
contributes h-max(i,j). -/
theorem quarter_turn_overlap {G : Type} [Fintype G] [AddCommGroup G]
    (g : G ≃+ G) (v : G → ℤ) (m : ℤ) (square : ∀ x, g (g x) = -x)
    (paired : ∀ x, max 0 (v (g x)-m) = max 0 (m-v x)) (t : G) :
    let w (x : G) := max 0 (m-v x)
    (∑ x, |v x-v (x+t)|) = 4*∑ x, w x -
      2*((∑ x, min (w x) (w (x+t))) + ∑ x, min (w x) (w (x+g t))) := by
  dsimp only
  let w (x : G) := max 0 (m-v x)
  let h (x : G) := max 0 (v x-m)
  have delta (s : G) : (∑ x, |w x-w (x+s)|) =
      2*∑ x, w x - 2*∑ x, min (w x) (w (x+s)) := by
    have ab (a b : ℤ) : |a-b| = a+b-2*min a b := by
      rcases le_total a b with hl | hl
      · rw [min_eq_left hl,abs_of_nonpos (sub_nonpos.mpr hl)]; ring
      · rw [min_eq_right hl,abs_of_nonneg (sub_nonneg.mpr hl)]; ring
    simp_rw [ab,sum_sub_distrib,sum_add_distrib,←mul_sum]
    have eq := Equiv.sum_comp (Equiv.addRight s) w
    change (∑ x, w (x+s)) = ∑ x, w x at eq
    rw [eq]; ring
  rw [← quarter_turn_distance g v m square paired t]
  have dec : (∑ x, |v x-v (x+g t)|) =
      (∑ x, |w x-w (x+g t)|) + ∑ x, |h x-h (x+g t)| := by
    rw [←sum_add_distrib]; exact sum_congr rfl (fun x _ => split_at_level _ _ _)
  have eqh : (∑ x, |h x-h (x+g t)|) = ∑ x, |w x-w (x+t)| := by
    rw [← Equiv.sum_comp g.toEquiv (fun x => |h x - h (x+g t)|)]
    apply sum_congr rfl; intro x _
    change |h (g x)-h (g x+g t)| = _
    rw [←map_add]; simp only [h,paired,w]
  rw [dec,eqh,delta,delta]
  change _ = 4*(∑ x, w x)-2*((∑ x, min (w x) (w (x+t))) + ∑ x, min (w x) (w (x+g t)))
  ring

/-- Weighted overlaps on a covering set of shift representatives suffice to build
the Latin square. The orbit may have fewer than four distinct elements. -/
theorem of_quarter_turn_layout {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ}
    (σ : G ≃ Fin n) (g : G ≃+ G) (m : ℤ)
    (square : ∀ x, g (g x) = -x)
    (paired : ∀ x, max 0 (((σ (g x)).val:ℤ)-m) = max 0 (m-(σ x).val))
    (reps : Finset G)
    (covers : ∀ t : G, t ≠ 0 → ∃ u ∈ reps, t=u ∨ t= -u ∨ t=g u ∨ t= -(g u))
    (window : let w (x : G) := max 0 (m-(σ x).val)
              ∀ u ∈ reps, 3*(4*(∑ x, w x) - 2*((∑ x, min (w x) (w (x+u))) +
                ∑ x, min (w x) (w (x+g u)))) - (n:ℤ)*(n+1) ∈ ({-2,4} : Finset ℤ)) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4*n*(n-1)/9 : ℚ) := by
  let v (x : G) : ℤ := (σ x).val
  let D (t : G) := ∑ x, |v x-v (x+t)|
  have hn (u : G) : D (-u) = D u := neg_shift_distance v u
  have hg (u : G) : D (g u) = D u := quarter_turn_distance g v m square paired u
  apply of_additive_layout σ σ σ.bijective
  intro t ht
  obtain ⟨u, hu, orbit⟩ := covers t ht
  have hd : D t = D u := by
    rcases orbit with h | h | h | h
    · rw [h]
    · rw [h, hn]
    · rw [h, hg]
    · rw [h, hn, hg]
  change 3 * D t - (n:ℤ)*(n+1) ∈ _
  rw [hd]
  change 3 * (∑ x, |v x-v (x+u)|) - _ ∈ _
  rw [quarter_turn_overlap g v m square paired u]
  exact window u hu

private def gridTurn (p : ℕ) [NeZero p] : (Fin p × Fin p) ≃+ (Fin p × Fin p) :=
  { toFun := fun x => (-x.2,x.1)
    invFun := fun x => (x.2,-x.1)
    left_inv := fun x => by simp
    right_inv := fun x => by simp
    map_add' := fun x y => by ext <;> simp [add_comm] }

/-- A noncyclic quarter-turn certificate on the square grid of side 5. -/
theorem quarterGrid5 : ∃ L : Fin 25 → Fin 25 → Fin 25,
    IsLatin L ∧ imbalance L = (4*(25:ℕ)*((25:ℕ)-1)/9 : ℚ) := by
  let σ (x : Fin 5 × Fin 5) : Fin 25 :=
    (#[12, 15, 10, 5, 13, 9, 22, 24, 21, 2, 19, 7, 20, 4, 0, 14, 1, 6, 18, 3, 11, 8, 17, 23, 16] : Array (Fin 25))[(finProdFinEquiv x).val]'(by exact (finProdFinEquiv x).isLt)
  let e := Equiv.ofBijective σ (by constructor <;> unfold σ <;> decide +kernel)
  let reps : Finset (Fin 5 × Fin 5) := {(0,1), (0,2), (1,1), (1,2), (1,3), (2,2)}
  exact of_quarter_turn_layout e (gridTurn 5) 12
    (by unfold gridTurn; decide +kernel) (by unfold e σ gridTurn; decide +kernel) reps
    (by unfold reps gridTurn; decide +kernel) (by unfold reps e σ gridTurn; decide +kernel)

/-- A noncyclic quarter-turn certificate on the square grid of side 7. -/
theorem quarterGrid7 : ∃ L : Fin 49 → Fin 49 → Fin 49,
    IsLatin L ∧ imbalance L = (4*(49:ℕ)*((49:ℕ)-1)/9 : ℚ) := by
  let σ (x : Fin 7 × Fin 7) : Fin 49 :=
    (#[24, 14, 16, 48, 46, 18, 12, 36, 37, 25, 27, 33, 1, 11, 30, 47, 19, 45, 20, 44, 23, 0, 10, 28, 42, 6, 3, 21, 2, 22, 9, 7, 41, 43, 15, 32, 13, 29, 5, 39, 4, 40, 34, 17, 8, 38, 26, 35, 31] : Array (Fin 49))[(finProdFinEquiv x).val]'(by exact (finProdFinEquiv x).isLt)
  let e := Equiv.ofBijective σ (by constructor <;> unfold σ <;> decide +kernel)
  let reps : Finset (Fin 7 × Fin 7) := {(0,1), (0,2), (0,3), (1,1), (1,2), (1,3), (1,4), (1,5), (2,2), (2,3), (2,4), (3,3)}
  exact of_quarter_turn_layout e (gridTurn 7) 24
    (by unfold gridTurn; decide +kernel) (by unfold e σ gridTurn; decide +kernel) reps
    (by unfold reps gridTurn; decide +kernel) (by unfold reps e σ gridTurn; decide +kernel)

/-- The 21 shift representatives certify the order-85 Latin square. -/
theorem latin85 : ∃ L : Fin 85 → Fin 85 → Fin 85,
    IsLatin L ∧ imbalance L = (4 * (85 : ℕ) * ((85 : ℕ) - 1) / 9 : ℚ) := by
  let σ (i : Fin 85) : Fin 85 := (#[42, 10, 12, 71, 40, 58, 70, 60, 53, 73, 82, 3, 65, 7, 64, 39, 62, 59, 75, 28, 34, 6, 37, 48, 27, 68, 55, 14, 41, 15, 79, 32, 29, 78, 25, 8, 31, 84, 74, 0, 1, 67, 56, 61, 43, 2, 30, 80, 54, 38, 5, 33, 63, 35, 19, 76, 13, 17, 18, 49, 45, 36, 57, 20, 21, 26, 23, 44, 51, 77, 16, 47, 22, 52, 24, 83, 72, 46, 81, 66, 50, 9, 69, 11, 4] : Array (Fin 85))[i.val]'(by exact i.isLt)
  let e : Fin 85 ≃ Fin 85 := Equiv.ofBijective σ
    (Finite.injective_iff_bijective.mp (by unfold σ; decide +kernel))
  let g : Fin 85 ≃+ Fin 85 :=
    { toFun := fun x => 38*x
      invFun := fun x => 47*x
      left_inv := by decide +kernel
      right_inv := by decide +kernel
      map_add' := fun x y => mul_add 38 x y }
  let reps : Finset (Fin 85) := {1,2,3,4,5,6,7,8,10,12,13,14,15,17,19,21,23,26,28,30,37}
  exact of_quarter_turn_layout e g 42
    (by unfold g; decide +kernel) (by unfold e σ g; decide +kernel) reps
    (by unfold reps g; decide +kernel) (by unfold reps e σ g; decide +kernel)

/-- For a cyclic layout one row of shift distances determines the full imbalance,
including when distances outside the two optimal values occur. -/
theorem cyclic_imbalance_spectrum {n : ℕ} [NeZero n] (e : Fin n ≃ Fin n)
    (d : Fin n → ℤ)
    (hd : ∀ t : Fin n, ∑ x : Fin n, |((e x).val : ℤ)-(e (x+t)).val| = d t) :
    imbalance (fun r c => e.symm c - r) =
      (n:ℚ)/6 * ((∑ t : Fin n, if t=0 then 0 else |3*d t-(n:ℤ)*(n+1)| : ℤ) : ℚ) := by
  let L (r c : Fin n) := e.symm c - r
  let F (t : Fin n) : ℤ := if t=0 then 0 else |3*d t-(n:ℤ)*(n+1)|
  have dist (a b : Fin n) : rowDist L a b = d (b-a) := (rowDist_cyclic e a b).trans (hd _)
  have symm (a b : Fin n) : F (b-a) = F (a-b) := by
    by_cases h : a=b
    · subst b; rfl
    · simp only [F, if_neg (sub_ne_zero.mpr (Ne.symm h)), if_neg (sub_ne_zero.mpr h),
        ← dist, rowDist_symm L a b]
  have allrows (a : Fin n) : (∑ b : Fin n, F (b-a)) = ∑ t : Fin n, F t :=
    Equiv.sum_comp (Equiv.subRight a) F
  let P := ∑ a : Fin n, ∑ b : Fin n, if a < b then F (b-a) else 0
  have counted := symm_split (fun a b : Fin n => F (b-a)) symm
  have z : F 0 = 0 := by simp [F]
  simp only [allrows, sub_self, z, sum_const_zero, add_zero, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at counted
  have eq : (n:ℤ)*(∑ t : Fin n, F t) = 2*P := counted
  have hq : (n:ℚ)*((∑ t : Fin n, F t : ℤ):ℚ) = 2*(P:ℚ) := by exact_mod_cast eq
  have hp : imbalance L = (1/3:ℚ)*(P:ℚ) := by
    unfold imbalance P
    push_cast
    congr 1
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    split_ifs with h
    · simp [F, sub_ne_zero.mpr (ne_of_gt h),dist]
    · rfl
  change imbalance L = (n:ℚ)/6 * ((∑ t : Fin n, F t : ℤ):ℚ)
  rw [hp]
  linarith

private def near70Rank (i : Fin 70) : Fin 70 := (#[41, 13, 12, 21, 68, 26, 27, 32, 62, 23, 24, 49, 25, 20, 11, 1, 8, 52, 17, 63, 2, 9, 43, 60, 69, 3, 54, 38, 16, 55, 58, 0, 61, 40, 10, 46, 56, 42, 36, 14, 15, 22, 4, 50, 39, 44, 59, 67, 53, 7, 28, 6, 51, 47, 31, 18, 37, 29, 34, 5, 45, 35, 57, 19, 64, 33, 66, 48, 30, 65] : Array (Fin 70))[i.val]'(by exact i.isLt)

private noncomputable def near70Perm : Fin 70 ≃ Fin 70 := Equiv.ofBijective near70Rank
  (Finite.injective_iff_bijective.mp (by unfold near70Rank; decide +kernel))

private theorem near70_imbalance : imbalance (fun r c => near70Perm.symm c - r) = 7000/3 := by
  let d (i : Fin 70) : ℤ := (#[0, 1658, 1658, 1656, 1656, 1658, 1658, 1658, 1658, 1656, 1656, 1656, 1656, 1656, 1658, 1658, 1656, 1656, 1656, 1656, 1658, 1658, 1658, 1656, 1656, 1656, 1658, 1656, 1656, 1656, 1656, 1654, 1656, 1656, 1656, 1658, 1656, 1656, 1656, 1654, 1656, 1656, 1656, 1656, 1658, 1656, 1656, 1656, 1658, 1658, 1658, 1656, 1656, 1656, 1656, 1658, 1658, 1656, 1656, 1656, 1656, 1656, 1658, 1658, 1658, 1658, 1656, 1656, 1658, 1658] : Array ℤ)[i.val]'(by exact i.isLt)
  rw [cyclic_imbalance_spectrum near70Perm d (by unfold near70Perm near70Rank d; decide +kernel)]
  decide +kernel

/-- The near-optimal order-70 example gives a verified upper bound. -/
theorem upper70 : ∃ L : Fin 70 → Fin 70 → Fin 70, IsLatin L ∧ imbalance L = 7000/3 := by
  exact ⟨fun r c => near70Perm.symm c - r, ⟨fun r => (Equiv.subRight r).bijective.comp near70Perm.symm.bijective,
    fun c => (Equiv.subLeft (near70Perm.symm c)).bijective⟩, near70_imbalance⟩

namespace ThirdRound

/-- A distribution on a finite permutation group, written as a rational mean. -/
private noncomputable def mean {α : Type} [Fintype α] (f : α → ℚ) : ℚ :=
  (∑ a, f a) / Fintype.card α

private theorem mean_const {α : Type} [Fintype α] [Nonempty α] (x : ℚ) :
    mean (fun _ : α => x) = x := by
  have hc : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, nsmul_eq_mul, hc]

private theorem mean_comp {α : Type} [Fintype α] (e : α ≃ α) (f : α → ℚ) :
    mean (fun a => f (e a)) = mean f := by rw [mean,mean,Equiv.sum_comp e f]

private theorem mean_sum {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℚ) :
    mean (fun a => ∑ b, f a b) = ∑ b, mean (fun a => f a b) := by
  unfold mean; rw [Finset.sum_comm, Finset.sum_div]

private theorem mean_add {α : Type} [Fintype α] (f g : α → ℚ) :
    mean (fun a => f a + g a) = mean f + mean g := by
  simp [mean,sum_add_distrib,add_div]

private theorem mean_sub {α : Type} [Fintype α] (f g : α → ℚ) :
    mean (fun a => f a - g a) = mean f - mean g := by
  simp [mean,sum_sub_distrib,sub_div]

private theorem perm_pair {α : Type} [DecidableEq α] (a b c d : α) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ p : Equiv.Perm α, p a = c ∧ p b = d := by
  let q := Equiv.swap a c
  have qa : q a = c := Equiv.swap_apply_left _ _
  have qb : q b ≠ c := fun h => hab (q.injective (qa.trans h.symm))
  refine ⟨q.trans (Equiv.swap (q b) d), ?_, ?_⟩
  · simp only [Equiv.trans_apply,qa,Equiv.swap_apply_of_ne_of_ne (Ne.symm qb) hcd]
  · exact Equiv.swap_apply_left _ _

private theorem mean_rank_fun {m : ℕ} (i : Fin m) (f : Fin m → ℚ) :
    (m:ℚ) * mean (fun p : Equiv.Perm (Fin m) => f (p i)) = ∑ j, f j := by
  have same (j : Fin m) : mean (fun p : Equiv.Perm (Fin m) => f (p j)) =
      mean (fun p : Equiv.Perm (Fin m) => f (p i)) := by
    simpa [Equiv.Perm.mul_apply] using mean_comp (Equiv.mulRight (Equiv.swap i j))
      (fun p : Equiv.Perm (Fin m) => f (p i))
  have h := mean_sum (fun (p : Equiv.Perm (Fin m)) j => f (p j))
  simp_rw [same] at h
  simp only [Equiv.sum_comp, mean_const, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h.symm

private theorem rank_mean {m : ℕ} (i : Fin m) :
    mean (fun p : Equiv.Perm (Fin m) => ((p i).val : ℚ)) = (m-1:ℚ)/2 := by
  have h := mean_rank_fun i (fun j => (j.val:ℚ))
  rw [Fin.sum_univ_eq_sum_range] at h
  have hz : ((∑ j ∈ range m, j : ℕ):ℚ) * 2 = ((m*(m-1):ℕ):ℚ) := by
    exact_mod_cast sum_range_id_mul_two m
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at hz
  have hp : (m:ℚ) ≠ 0 := by positivity
  apply (mul_left_cancel₀ hp)
  rw [h]; nlinarith

private theorem pair_distance_mean {m : ℕ} (i j : Fin m) (hij : i≠j) :
    mean (fun p : Equiv.Perm (Fin m) => |((p i).val:ℚ)-(p j).val|) = (m+1:ℚ)/3 := by
  let d (p : Equiv.Perm (Fin m)) (u v : Fin m) : ℚ := |((p u).val:ℚ)-(p v).val|
  let A := mean (fun p => d p i j)
  have hd (u v : Fin m) : mean (fun p => d p u v) = if u=v then 0 else A := by
    split_ifs with h
    · subst v; simp [d,mean]
    · obtain ⟨q,hu,hv⟩ := perm_pair i j u v hij h
      simpa [A,d,Equiv.Perm.mul_apply,hu,hv] using
        mean_comp (Equiv.mulRight q) (fun p : Equiv.Perm (Fin m) => d p i j)
  have tot (p : Equiv.Perm (Fin m)) : (∑ u, ∑ v, d p u v) = ((m:ℚ)^3-m)/3 := by
    unfold d
    have inner (u : Fin m) := Equiv.sum_comp p (fun v => |((p u).val:ℚ)-v.val|)
    simp_rw [inner]
    rw [Equiv.sum_comp p (fun u => ∑ v : Fin m, |(u.val:ℚ)-v.val|)]
    have h := double_sum m
    rw [← Fin.sum_univ_eq_sum_range (fun u => ∑ v ∈ range m, |(u:ℤ)-v|)] at h
    simp_rw [← Fin.sum_univ_eq_sum_range (fun v => |((_ : ℕ):ℤ)-v|)] at h
    have hh : 3*(∑ u : Fin m, ∑ v : Fin m, |(u.val:ℚ)-v.val|) = (m:ℚ)^3-m := by exact_mod_cast h
    linarith
  have h := mean_sum (fun (p : Equiv.Perm (Fin m)) u => ∑ v, d p u v)
  simp_rw [mean_sum (fun (p : Equiv.Perm (Fin m)) v => d p _ v),hd] at h
  simp_rw [tot] at h
  have hm : 1 < m := by by_contra! hc; apply hij; apply Fin.ext; omega
  have count (u : Fin m) : (∑ v : Fin m, if u=v then (0:ℚ) else A) = ((m:ℚ)-1)*A := by
    have he : univ.filter (fun v : Fin m => ¬u=v) = univ.erase u := by ext x; simp [ne_comm]
    rw [sum_ite]; simp [he,card_erase_of_mem,Nat.cast_sub (by omega : 1 ≤ m),nsmul_eq_mul]
  simp_rw [count] at h
  simp only [mean_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  change A = _
  have nz : (m:ℚ)*((m:ℚ)-1) ≠ 0 := by
    have hm' : (1:ℚ) < m := by exact_mod_cast hm
    exact mul_ne_zero (by linarith) (by linarith)
  apply mul_left_cancel₀ nz
  nlinarith [h]

private abbrev Slot (m : ℕ) := Option (Option (Fin m))

private def slotRank {m : ℕ} : Slot m → Fin (m+2)
  | none => ⟨0, by omega⟩
  | some none => ⟨m+1, by omega⟩
  | some (some i) => ⟨i.val+1, by omega⟩

private noncomputable def slotEquiv (m : ℕ) : Slot m ≃ Fin (m+2) :=
  Equiv.ofBijective slotRank (by
    constructor
    · intro a b h
      have e := congrArg Fin.val h
      rcases a with _ | (_ | i) <;> rcases b with _ | (_ | j) <;> simp [slotRank] at e ⊢ <;>
        first | exact Fin.ext e | omega
    · intro j
      by_cases h₀ : j.val=0
      · exact ⟨none,Fin.ext (by simpa [slotRank] using h₀.symm)⟩
      by_cases h₁ : j.val=m+1
      · exact ⟨some none,Fin.ext (by simpa [slotRank] using h₁.symm)⟩
      · exact ⟨some (some ⟨j.val-1,by omega⟩),Fin.ext (by change j.val-1+1=j.val; omega)⟩)

private noncomputable def completeRanks {m : ℕ} (p : Equiv.Perm (Fin m)) :
    Slot m ≃ Fin (m+2) := ((p.optionCongr).optionCongr).trans (slotEquiv m)

private theorem cr_low {m} (p : Equiv.Perm (Fin m)) : ((completeRanks p none).val:ℚ)=0 := rfl
private theorem cr_high {m} (p : Equiv.Perm (Fin m)) :
    ((completeRanks p (some none)).val:ℚ)=m+1 := by
  change ((m+1:ℕ):ℚ)=_; push_cast; rfl
private theorem cr_middle {m} (p : Equiv.Perm (Fin m)) (i : Fin m) :
    ((completeRanks p (some (some i))).val:ℚ)=(p i).val+1 := by
  change (((p i).val+1:ℕ):ℚ)=_; push_cast; rfl

private def extremal {m} : Slot m → ℚ
  | none => 1
  | some none => 1
  | some (some _) => 0

private theorem conditional_distance {m : ℕ} (a b : Slot m) (hab : a≠b) :
    mean (fun p : Equiv.Perm (Fin m) =>
      |((completeRanks p a).val:ℚ)-(completeRanks p b).val|) =
    (m+1:ℚ)/6 * (2+extremal a+extremal b+2*extremal a*extremal b) := by
  have lo (i : Fin m) : mean (fun p : Equiv.Perm (Fin m) => ((p i).val:ℚ)+1) = (m+1:ℚ)/2 := by
    rw [mean_add (fun p : Equiv.Perm (Fin m) => ((p i).val:ℚ)) (fun _ => 1),rank_mean,mean_const]
    ring
  have hi (i : Fin m) : mean (fun p : Equiv.Perm (Fin m) => (m:ℚ)-(p i).val) = (m+1:ℚ)/2 := by
    rw [mean_sub (fun _ : Equiv.Perm (Fin m) => (m:ℚ)) (fun p => ((p i).val:ℚ)),mean_const,rank_mean]
    ring
  have pos (p : Equiv.Perm (Fin m)) (i : Fin m) : 0 ≤ (m:ℚ)-(p i).val := by
    have := (p i).isLt; exact sub_nonneg.mpr (by exact_mod_cast this.le)
  have pos1 (p : Equiv.Perm (Fin m)) (i : Fin m) : 0 ≤ ((p i).val:ℚ)+1 := by positivity
  rcases a with _ | (_ | i) <;> rcases b with _ | (_ | j)
  · exact (hab rfl).elim
  · simp only [cr_low,cr_high,zero_sub,abs_neg,abs_of_nonneg (by positivity : 0≤(m:ℚ)+1),mean_const,extremal]; ring
  · simp only [cr_low,cr_middle,zero_sub,abs_neg,abs_of_nonneg (pos1 _ _)]; rw [lo]; simp [extremal]; ring
  · simp only [cr_low,cr_high,sub_zero,abs_of_nonneg (by positivity : 0≤(m:ℚ)+1),mean_const,extremal]; ring
  · exact (hab rfl).elim
  · simp only [cr_high,cr_middle,add_sub_add_right_eq_sub,abs_of_nonneg (pos _ _),hi,extremal]; ring
  · simp only [cr_low,cr_middle,sub_zero,abs_of_nonneg (pos1 _ _)]; rw [lo]; simp [extremal]; ring
  · simp_rw [abs_sub_comm ((completeRanks _ (some (some i))).val:ℚ),cr_high,cr_middle,add_sub_add_right_eq_sub,abs_of_nonneg (pos _ _)]
    rw [hi]; simp [extremal]; ring
  · have h : i≠j := fun he => hab (by rw [he])
    simp only [cr_middle,add_sub_add_right_eq_sub,pair_distance_mean i j h,extremal]; ring

private noncomputable def labelEdge {m : ℕ} (u v : Fin (m+2)) (h : u ≠ v) :
    {e : Fin (m+2) ≃ Slot m // e u = none ∧ e v = some none} := by
  let base := (slotEquiv m).symm
  have hb : base u ≠ base v := fun he => h (base.injective he)
  let p := Classical.choose (perm_pair (base u) (base v) none (some none) hb (by simp))
  have spec := Classical.choose_spec (perm_pair (base u) (base v) none (some none) hb (by simp))
  exact ⟨base.trans p,spec⟩

private def mark {α : Type} [DecidableEq α] (a x : α) : ℚ := if x=a then 1 else 0

private theorem mark_sum {α : Type} [Fintype α] [DecidableEq α] (a : α) :
    ∑ x, mark a x = 1 := by simp [mark]

private theorem endpoint_mark {m : ℕ} {u v : Fin (m+2)} (h : u ≠ v) (x : Fin (m+2)) :
    extremal ((labelEdge u v h).val x) = mark u x + mark v x := by
  obtain ⟨e,hu,hv⟩ := labelEdge u v h
  change extremal (e x) = _
  by_cases a : x=u
  · subst x; simp [hu,mark,extremal,h]
  by_cases b : x=v
  · subst x; simp [hv,mark,extremal,Ne.symm h]
  have h₁ : e x ≠ none := fun he => a (e.injective (he.trans hu.symm))
  have h₂ : e x ≠ some none := fun he => b (e.injective (he.trans hv.symm))
  cases hx : e x with
  | none => exact (h₁ hx).elim
  | some z => cases z <;> simp_all [extremal,mark]

private noncomputable def layout {m : ℕ} (a : Fin (m+2)) (ha : a≠0) (p : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m+2)) := (labelEdge 0 a (Ne.symm ha)).val.trans (completeRanks p)

/-- A layout is a bijection from cyclic positions to physical columns. -/
private def spectrum {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (t : Fin n) : ℚ :=
  ∑ x : Fin n, |((p x).val:ℚ)-(p (x+t)).val|

private theorem conditional_spectrum {m : ℕ} (a t : Fin (m+2)) (ha : a≠0) (ht : t≠0) :
    mean (fun p => spectrum (layout a ha p) t) =
      (m+1:ℚ)/3 * ((m+4:ℚ) + mark a t + mark a (-t)) := by
  let f (x : Fin (m+2)) := mark 0 x + mark a x
  have mass : ∑ x, f x = 2 := by simp [f,sum_add_distrib,mark_sum]; norm_num
  have trans : ∑ x, f (x+t) = 2 := (Equiv.sum_comp (Equiv.addRight t) f).trans mass
  have overlap : (∑ x, f x*f (x+t)) = mark a t + mark a (-t) := by
    simp only [f,mark,ite_mul,one_mul,zero_mul,add_mul,sum_add_distrib]
    simp [ht,add_eq_zero_iff_eq_neg,eq_comm]
  have coord (x : Fin (m+2)) : mean (fun p => |(((layout a ha p) x).val:ℚ)-((layout a ha p) (x+t)).val|) =
      (m+1:ℚ)/6 * (2+f x+f (x+t)+2*(f x*f (x+t))) := by
    let e := (labelEdge 0 a (Ne.symm ha)).val
    have ne : e x ≠ e (x+t) := fun h => ht (by simpa using (e.injective h).symm)
    have h := conditional_distance (e x) (e (x+t)) ne
    simpa only [layout,Equiv.trans_apply,e,endpoint_mark,f,mul_assoc] using h
  unfold spectrum
  rw [mean_sum]
  simp_rw [coord]
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,mass,trans,overlap]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
  ring

/-- Exact fractional attainment for any symmetric admissible choice of high shifts.
Each member of the finite family is itself a cyclic Latin layout. -/
theorem fractional_spectrum {m : ℕ} (H : Finset (Fin (m+2))) (hn : 3*H.card=m+1)
    (h₀ : 0 ∉ H) (hs : ∀ t, -t ∈ H ↔ t ∈ H) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (family : I → Equiv.Perm (Fin (m+2))),
      ∀ t : Fin (m+2), t ≠ 0 →
        (∑ i, spectrum (family i) t) / (Fintype.card I : ℚ) =
          (m+1:ℚ)*(m+4)/3 + (if t ∈ H then 2 else 0) := by
  classical
  have hpos : 0 < H.card := by omega
  have hne := Finset.card_pos.mp hpos
  let : Nonempty H := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let I := H × Equiv.Perm (Fin m)
  let fam (i : I) := layout i.1.val (fun h => h₀ (h ▸ i.1.property)) i.2
  refine ⟨I,inferInstance,inferInstance,fam,?_⟩
  intro t ht
  have cardP : (Fintype.card (Equiv.Perm (Fin m)):ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have cardH : (H.card:ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hc : 3*(H.card:ℚ) = (m:ℚ)+1 := by exact_mod_cast hn
  have one (s : Fin (m+2)) : (∑ a : H, mark a.val s) = if s∈H then 1 else 0 := by
    rw [Finset.sum_coe_sort H (fun a => mark a s)]
    classical
    simp [mark]
  have each (a : H) : (∑ p, spectrum (fam (a,p)) t) =
      ((m+1:ℚ)/3 * ((m+4:ℚ) + mark a.val t + mark a.val (-t))) * Fintype.card (Equiv.Perm (Fin m)) := by
    apply (div_eq_iff cardP).mp
    exact conditional_spectrum a.val t (fun h => h₀ (h ▸ a.property)) ht
  change (∑ i : H × Equiv.Perm (Fin m), spectrum (fam i) t) / _ = _
  rw [Fintype.sum_prod_type]; simp_rw [each]
  rw [←sum_mul,←mul_sum,sum_add_distrib,sum_add_distrib,one,one]
  simp only [I,Fintype.card_prod,Fintype.card_coe,sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul,hs t]
  split_ifs <;> field_simp <;> nlinarith [hc]

private def highShifts (k : ℕ) : Finset (Fin (3*k+1)) :=
  univ.map ⟨fun j : Fin k => ⟨3*j.val+2,by omega⟩,by
    intro x y he; apply Fin.ext; have := congrArg Fin.val he; dsimp at this; omega⟩

private theorem high_card (k : ℕ) : (highShifts k).card=k := by simp [highShifts]

private theorem high_mem {k : ℕ} (t : Fin (3*k+1)) : t ∈ highShifts k ↔ t.val%3=2 := by
  constructor
  · intro h; obtain ⟨i,_,he⟩ := mem_map.mp h
    have hval := congrArg Fin.val he; change 3*i.val+2=t.val at hval; omega
  · intro h; apply mem_map.mpr
    exact ⟨⟨t.val/3,by omega⟩, mem_univ _, Fin.ext (by change 3*(t.val/3)+2=t.val; omega)⟩

private theorem high_neg {k : ℕ} (t : Fin (3*k+1)) : -t ∈ highShifts k ↔ t ∈ highShifts k := by
  rw [high_mem,high_mem,Fin.val_neg']
  by_cases h : t.val=0
  · simp [h]
  · rw [Nat.mod_eq_of_lt (show 3*k+1-t.val < 3*k+1 by omega)]; omega

/-- For every admissible order, a finite equally weighted collection of actual
Latin squares has exactly the requested two row distances on average.
The high shifts in this construction are 2 modulo 3 in their natural representatives. -/
theorem latin_mean_all_orders (k : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I)
      (L : I → Fin (3*k+1) → Fin (3*k+1) → Fin (3*k+1)),
      (∀ i, IsLatin (L i)) ∧ ∀ r t : Fin (3*k+1), r≠t →
        (∑ i, (rowDist (L i) r t : ℚ)) / (Fintype.card I : ℚ) =
          ((3*k:ℕ):ℚ)*(3*k+3)/3 + (if (t-r).val%3=2 then 2 else 0) := by
  cases k with
  | zero =>
    simp only [Nat.mul_zero]
    refine ⟨Unit,inferInstance,inferInstance,fun _ _ c => c, ?_,?_⟩
    · intro i; change IsLatin (fun (_ c : Fin 1) => c)
      exact ⟨fun _ => Function.bijective_id,fun _ => Finite.injective_iff_bijective.mp (fun _ _ _ => Subsingleton.elim _ _)⟩
    · intro r t h; exact (h (Fin.ext (by omega))).elim
  | succ l =>
    let H := highShifts (l+1)
    have hz : 0 ∉ H := by simp [H,high_mem]
    have hc : 3*H.card=3*l+2+1 := by rw [high_card]; omega
    obtain ⟨I,fi,ne,fam,hw⟩ := fractional_spectrum (m:=3*l+2) H hc hz (high_neg (k:=l+1))
    let L (i : I) (r c : Fin (3*(l+1)+1)) := (fam i).symm c - r
    refine ⟨I,fi,ne,L,?_,?_⟩
    · intro i; exact ⟨fun r => (Equiv.subRight r).bijective.comp (fam i).symm.bijective,
        fun c => (Equiv.subLeft ((fam i).symm c)).bijective⟩
    · intro r t h
      have d (i : I) : (rowDist (L i) r t : ℚ) = spectrum (fam i) (t-r) := by
        unfold L spectrum
        exact_mod_cast rowDist_cyclic (fam i) r t
      simp_rw [d]
      rw [hw (t-r) (sub_ne_zero.mpr (Ne.symm h))]
      simp only [H,high_mem,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      ring

private def swapRank (i j x : ℕ) := if x=i then j else if x=j then i else x

private def edgeTerm (a b x y : ℕ) : ℤ :=
  if (x=a ∧ y=b) ∨ (x=b ∧ y=a) then 1 else 0

/-- A signed trade on four rank columns has zero one-point marginals. -/
theorem four_column_marginal (x j : ℕ) :
    (if swapRank 1 2 x=j then (1:ℤ) else 0) + (if swapRank 0 3 x=j then 1 else 0) =
    (if x=j then 1 else 0) + (if swapRank 1 2 (swapRank 0 3 x)=j then 1 else 0) := by
  by_cases hx : x ≤ 3
  · interval_cases x <;> norm_num [swapRank] <;> ring
  · simp [swapRank,show x≠0 by omega,show x≠1 by omega,show x≠2 by omega,show x≠3 by omega]

/-- Its change of pair distances is twice an alternating four-cycle. -/
theorem four_column_trade (x y : ℕ) :
    let D (f : ℕ → ℕ) := |(f x : ℤ)-f y|
    D (swapRank 1 2) + D (swapRank 0 3) - D id - D ((swapRank 1 2) ∘ (swapRank 0 3)) =
    2*(edgeTerm 0 1 x y + edgeTerm 2 3 x y - edgeTerm 0 2 x y - edgeTerm 1 3 x y) := by
  dsimp only [Function.comp_apply,id_eq]
  by_cases hx : x ≤ 3 <;> by_cases hy : y ≤ 3
  · interval_cases x <;> interval_cases y <;> norm_num [swapRank,edgeTerm]
  · have ne (i : ℕ) (h : i≤3) : y≠i := by omega
    interval_cases x <;> simp [swapRank,edgeTerm,ne _ (by decide : 0≤3),
      ne _ (by decide : 1≤3),ne _ (by decide : 2≤3),ne _ (by decide : 3≤3)]
  · have ne (i : ℕ) (h : i≤3) : x≠i := by omega
    interval_cases y <;> simp [swapRank,edgeTerm,ne _ (by decide : 0≤3),
      ne _ (by decide : 1≤3),ne _ (by decide : 2≤3),ne _ (by decide : 3≤3)]
  · have nx (i : ℕ) (h : i≤3) : x≠i := by omega
    have ny (i : ℕ) (h : i≤3) : y≠i := by omega
    simp [swapRank,edgeTerm,nx _ (by decide : 0≤3),nx _ (by decide : 1≤3),
      nx _ (by decide : 2≤3),nx _ (by decide : 3≤3),ny _ (by decide : 0≤3),
      ny _ (by decide : 1≤3),ny _ (by decide : 2≤3),ny _ (by decide : 3≤3)]

private def bias (x : ℕ) : ℤ := (if x=2 then 1 else 0) - (if x=1 then 1 else 0)

private theorem rank_transfer (x y : ℕ) (ne : x≠y) :
    |((swapRank 1 2 x):ℤ)-(swapRank 1 2 y)| - |(x:ℤ)-y| =
      bias x + bias y + 2*(edgeTerm 0 1 x y-edgeTerm 0 2 x y) := by
  by_cases hx : x ≤ 2 <;> by_cases hy : y ≤ 2
  · interval_cases x <;> interval_cases y <;> norm_num [swapRank,bias,edgeTerm] at *
  · have ny (i : ℕ) (h : i≤2) : y≠i := by omega
    interval_cases x <;> simp [swapRank,bias,edgeTerm,ny _ (by decide : 0≤2),ny _ (by decide : 1≤2),ny _ (by decide : 2≤2)] <;>
      simp only [abs_eq_max_neg,max_def] <;> split_ifs <;> omega
  · have nx (i : ℕ) (h : i≤2) : x≠i := by omega
    interval_cases y <;> simp [swapRank,bias,edgeTerm,nx _ (by decide : 0≤2),nx _ (by decide : 1≤2),nx _ (by decide : 2≤2)] <;>
      simp only [abs_eq_max_neg,max_def] <;> split_ifs <;> omega
  · have nx (i : ℕ) (h : i≤2) : x≠i := by omega
    have ny (i : ℕ) (h : i≤2) : y≠i := by omega
    simp [swapRank,bias,edgeTerm,nx _ (by decide : 0≤2),nx _ (by decide : 1≤2),
      nx _ (by decide : 2≤2),ny _ (by decide : 0≤2),ny _ (by decide : 1≤2),ny _ (by decide : 2≤2)]

/-- Swapping physical ranks 1 and 2 moves a single unit between any two
unsigned shift classes. An involutive shift counts both orientations. -/
theorem cyclic_unit_transfer {n : ℕ} [NeZero n] (v : Fin n → ℕ) (inj : Function.Injective v)
    (u z : Fin n) (zero : ∀ x, v x=0 ↔ x=0)
    (one : ∀ x, v x=1 ↔ x=u) (two : ∀ x, v x=2 ↔ x=z)
    (t : Fin n) (ht : t ≠ 0) :
    (∑ x, |((swapRank 1 2 (v x)):ℤ)-swapRank 1 2 (v (x+t))|) -
      (∑ x, |(v x:ℤ)-v (x+t)|) =
      2*(((if t=u then 1 else 0) + (if -t=u then 1 else 0)) -
         ((if t=z then 1 else 0) + (if -t=z then 1 else 0))) := by
  have no (x : Fin n) : v x ≠ v (x+t) := fun h => ht (by simpa using (inj h).symm)
  have mass : ∑ x, bias (v x) = 0 := by simp [bias,one,two,sum_sub_distrib]
  have shift : (∑ x, bias (v (x+t))) = 0 :=
    (Equiv.sum_comp (Equiv.addRight t) (fun x => bias (v x))).trans mass
  have edges (s : Fin n) (j : ℕ) (hj : ∀ x, v x=j ↔ x=s) (hz : s≠0) :
      ∑ x, edgeTerm 0 j (v x) (v (x+t)) =
        ((if t=s then 1 else 0) + (if -t=s then 1 else 0) : ℤ) := by
    have point (x : Fin n) : edgeTerm 0 j (v x) (v (x+t)) =
        (if x=0 then (if t=s then 1 else 0) else 0) +
        (if x=s then (if -t=s then 1 else 0) else 0) := by
      simp only [edgeTerm,zero,hj,add_eq_zero_iff_eq_neg]
      by_cases h : x=0
      · subst x; simp [Ne.symm hz]
      by_cases hs : x=s
      · subst x; simp [hz,eq_comm]
      · simp [h,hs]
    simp_rw [point]; rw [sum_add_distrib]; simp
  have hu : u≠0 := fun e => by have := (one u).mpr rfl; have := (zero u).mpr e; omega
  have hz : z≠0 := fun e => by have := (two z).mpr rfl; have := (zero z).mpr e; omega
  rw [←sum_sub_distrib]
  simp_rw [rank_transfer _ _ (no _)]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_sub_distrib,mass,shift,edges u 1 one hu,edges z 2 two hz]
  ring

/-- Selecting whole rank columns once with unit row marginals produces one
Latin square. The last hypothesis is linear in the selected columns. -/
theorem of_integral_selection {n : ℕ} [NeZero n] (S : Finset (Equiv.Perm (Fin n)))
    (marginal : ∀ r : Fin n, Function.Bijective (fun p : S => p.val r))
    (window : ∀ r t : Fin n, r < t →
      3*(∑ p : S, |((p.val r).val:ℤ)-(p.val t).val|) - (n:ℤ)*(n+1) ∈ ({-2,4} : Finset ℤ)) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4*n*(n-1)/9 : ℚ) := by
  let codes (r : Fin n) : S ≃ Fin n := Equiv.ofBijective _ (marginal r)
  let P (r : Fin n) := (codes 0).symm.trans (codes r)
  apply of_positions P
  · intro s r t h; exact ((codes 0).symm s).val.injective h
  · intro r t h
    rw [←Equiv.sum_comp (codes 0) (fun s : Fin n => |((P r s).val:ℤ)-(P t s).val|)]
    simpa [P,codes] using window r t h

/-- Two explicit order-seven squares average to the target profile with high
graph a disjoint triangle and four-cycle. -/
theorem triangle_square_average :
    ∃ L₁ L₂ : Fin 7 → Fin 7 → Fin 7, IsLatin L₁ ∧ IsLatin L₂ ∧
      ∀ r t : Fin 7, r≠t →
        rowDist L₁ r t + rowDist L₂ r t =
        if (r.val<3 ∧ t.val<3) ∨
          (3≤r.val ∧ 3≤t.val ∧ ((r.val+t.val)%2=1)) then 40 else 36 := by
  let ρ (i : Fin 7) : Fin 7 := (![0,1,2,5,3,4,6] : Fin 7 → Fin 7) i
  let e := Equiv.ofBijective ρ (by constructor <;> unfold ρ <;> decide +kernel)
  let a (i : Fin 7) : Fin 7 := (![0,2,4,1,5,3,6] : Fin 7 → Fin 7) i
  let b (i : Fin 7) : Fin 7 := (![0,2,4,5,1,6,3] : Fin 7 → Fin 7) i
  have ok (h : Equiv.Perm (Fin 7)) : IsLatin (fun r c => e.symm c - h r) :=
    ⟨fun r => (Equiv.subRight (h r)).bijective.comp e.symm.bijective,
     fun c => (Equiv.subLeft (e.symm c)).bijective.comp h.bijective⟩
  let f := Equiv.ofBijective a (by constructor <;> unfold a <;> decide +kernel)
  let g := Equiv.ofBijective b (by constructor <;> unfold b <;> decide +kernel)
  refine ⟨_,_,ok f,ok g,?_⟩
  have dist (h : Equiv.Perm (Fin 7)) (r t : Fin 7) :
      rowDist (fun x c => e.symm c - h x) r t =
      ∑ x : Fin 7, |((ρ x).val:ℤ)-(ρ (x+(h t-h r))).val| :=
    rowDist_cyclic e (h r) (h t)
  simp_rw [dist]
  unfold f g a b ρ
  decide +kernel

/-- Relabel all middle physical columns of one arbitrary Latin square in all
possible ways, keeping ranks zero and n-1 fixed. The mean distance differs
from the low target only through the columns where the rows share the two
extremes. No group action on the rows is assumed. -/
theorem middle_relabel_distance {m : ℕ} (P : Fin (m+2) → Equiv.Perm (Fin (m+2)))
    (hc : ∀ s, Function.Injective (fun r => P r s)) :
    let slot (r s) := (slotEquiv m).symm (P r s)
    let pairCount (r t) := ∑ s, extremal (slot r s)*extremal (slot t s)
    let Q (p : Equiv.Perm (Fin m)) (r : Fin (m+2)) :=
      ((P r).trans (slotEquiv m).symm).trans (completeRanks p)
    let L p r c := (Q p r).symm c
    (∀ p, IsLatin (L p)) ∧ ∀ r t, r≠t →
      (∑ p, (rowDist (L p) r t : ℚ)) / Fintype.card (Equiv.Perm (Fin m)) =
        (m+1:ℚ)/3 * ((m+4:ℚ) + pairCount r t) := by
  intro slot pairCount Q L
  have marg (r : Fin (m+2)) : ∑ s, extremal (slot r s) = 2 := by
    rw [show (∑ s, extremal (slot r s)) = (∑ i : Slot m, extremal i) from
      Equiv.sum_comp ((P r).trans (slotEquiv m).symm) extremal]
    simp [Fintype.sum_option,extremal]
    norm_num
  constructor
  · intro p
    refine ⟨fun r => (Q p r).symm.bijective, fun c => Finite.injective_iff_bijective.mp ?_⟩
    intro r t he
    change (Q p r).symm c = (Q p t).symm c at he
    apply hc ((Q p r).symm c)
    apply ((slotEquiv m).symm.trans (completeRanks p)).injective
    change Q p r ((Q p r).symm c) = Q p t ((Q p r).symm c)
    rw [(Q p r).apply_symm_apply,he,(Q p t).apply_symm_apply]
  · intro r t hrt
    have d (p) : (rowDist (L p) r t:ℚ) =
        ∑ s, |((completeRanks p (slot r s)).val:ℚ)-(completeRanks p (slot t s)).val| := by
      exact_mod_cast position_distance (Q p) r t
    simp_rw [d]
    change mean _ = _
    rw [mean_sum]
    have ne (s) : slot r s ≠ slot t s := fun h => hrt (hc s ((slotEquiv m).symm.injective h))
    simp_rw [conditional_distance _ _ (ne _),mul_assoc (2:ℚ)]
    rw [←mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,marg,marg]
    change _ = (m+1:ℚ)/3*((m+4:ℚ)+(∑ s, extremal (slot r s)*extremal (slot t s)))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
    ring

private theorem regular_factors {α : Type} [Fintype α] [DecidableEq α] (k : ℕ)
    (N : α → Finset α) (rows : ∀ r, (N r).card = k)
    (cols : ∀ t, (univ.filter (fun r => t∈N r)).card = k) :
    ∃ F : Fin k → Equiv.Perm α, (∀ r, Function.Injective (fun i => F i r)) ∧
      ∀ r t, t ∈ N r ↔ ∃ i, F i r=t := by
  classical
  induction k generalizing N with
  | zero =>
    refine ⟨Fin.elim0,fun _ => fun i => i.elim0,?_⟩
    intro r t; simp [card_eq_zero.mp (rows r)]
  | succ k ih =>
    have hall (A : Finset α) : A.card ≤ (A.biUnion N).card := by
      apply Nat.le_of_mul_le_mul_right (c:=k+1) _ (by omega)
      apply card_mul_le_card_mul (fun r t => t∈N r)
      · intro r hr
        have eq : (A.biUnion N).bipartiteAbove (fun r t => t∈N r) r = N r := by
          ext t; simp only [bipartiteAbove,mem_filter,mem_biUnion]
          exact ⟨And.right,fun h => ⟨⟨r,hr,h⟩,h⟩⟩
        rw [eq,rows]
      · intro t _
        rw [← cols t]
        exact card_le_card (filter_subset_filter _ (subset_univ A))
    obtain ⟨g,gi,gm⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
    let f : Equiv.Perm α := Equiv.ofBijective g (Finite.injective_iff_bijective.mp gi)
    have mem (r) : f r∈N r := gm r
    let M (r : α) := (N r).erase (f r)
    have mr (r) : (M r).card=k := by simp [M,card_erase_of_mem (mem r),rows]
    have mc (t) : (univ.filter (fun r => t∈M r)).card=k := by
      have eq : univ.filter (fun r => t∈M r) = (univ.filter (fun r => t∈N r)).erase (f.symm t) := by
        ext r; simp [M,Equiv.eq_symm_apply,ne_comm,and_comm]
      have h : t∈N (f.symm t) := by simpa using mem (f.symm t)
      rw [eq,card_erase_of_mem (by simpa using h),cols]; omega
    obtain ⟨G,inj,cover⟩ := ih M mr mc
    have avoid (r) (i : Fin k) : G i r≠f r :=
      (mem_erase.mp ((cover r _).mpr ⟨i,rfl⟩)).1
    refine ⟨Fin.cases f G,?_,?_⟩
    · intro r i j; refine Fin.cases ?_ (fun u => ?_) i <;> refine Fin.cases ?_ (fun v => ?_) j
      · exact fun _ => rfl
      · exact fun h => ((avoid r v) h.symm).elim
      · exact fun h => ((avoid r u) h).elim
      · exact fun h => congrArg Fin.succ (inj r h)
    · intro r t; constructor
      · intro ht; by_cases he : t=f r
        · exact ⟨0,he.symm⟩
        · obtain ⟨i,hi⟩ := (cover r t).mp (mem_erase.mpr ⟨he,ht⟩)
          exact ⟨i.succ,hi⟩
      · rintro ⟨i,hi⟩
        refine Fin.cases (motive:=fun j => (Fin.cases (motive:=fun _ => Equiv.Perm α) f G j) r=t → t∈N r) ?_ (fun j h => ?_) i hi
        · rintro rfl; exact mem r
        · exact mem_of_mem_erase ((cover r t).mpr ⟨j,h⟩)

private theorem latin_with_endpoints {m : ℕ} (f : Equiv.Perm (Fin (m+2))) (nf : ∀ s, f s≠s) :
    ∃ P : Fin (m+2) → Equiv.Perm (Fin (m+2)),
      (∀ s, Function.Injective (fun r => P r s)) ∧
      ∀ r s, extremal ((slotEquiv m).symm (P r s)) = mark s r + mark (f s) r := by
  classical
  let N (s : Fin (m+2)) := (univ.erase s).erase (f s)
  have rows (s) : (N s).card=m := by
    dsimp only [N]; rw [card_erase_of_mem (by simp [nf]),card_erase_of_mem (mem_univ s)]; simp
  have cols (r : Fin (m+2)) : (univ.filter (fun s => r∈N s)).card=m := by
    have ne : f.symm r≠r := by intro h; exact nf r (by rw [←h, f.apply_symm_apply]; exact h.symm)
    have eq : univ.filter (fun s => r∈N s) = (univ.erase r).erase (f.symm r) := by
      ext s; simp [N,Equiv.eq_symm_apply,ne_comm]
    rw [eq,card_erase_of_mem (by simpa using ne),card_erase_of_mem (mem_univ r)]
    simp
  obtain ⟨G,inj,cover⟩ := regular_factors m N rows cols
  let B : Slot m → Equiv.Perm (Fin (m+2)) := fun z => match z with
    | none => Equiv.refl _
    | some none => f
    | some (some i) => G i
  have avoid (s) (i : Fin m) : G i s≠f s ∧ G i s≠s := by
    have := (cover s _).mpr ⟨i,rfl⟩
    simpa [N] using this
  have bij (s : Fin (m+2)) : Function.Bijective (fun z => B z s) := by
    constructor
    · intro x y h
      rcases x with _|(_|i) <;> rcases y with _|(_|j)
      all_goals first | rfl | exact ((nf s) h).elim | exact ((nf s) h.symm).elim |
        exact ((avoid s i).1 h).elim | exact ((avoid s i).2 h).elim |
        exact ((avoid s j).1 h.symm).elim | exact ((avoid s j).2 h.symm).elim |
        exact congrArg (fun i => some (some i)) (inj s h)
    · intro r
      by_cases h : r=s
      · exact ⟨none,h.symm⟩
      by_cases h' : r=f s
      · exact ⟨some none,h'.symm⟩
      obtain ⟨i,hi⟩ := (cover s r).mp (by simp [N,h,h'])
      exact ⟨some (some i),hi⟩
  let E (s : Fin (m+2)) := Equiv.ofBijective (fun z => B z s) (bij s)
  let p (r s : Fin (m+2)) := slotEquiv m ((E s).symm r)
  have pinj (r) : Function.Injective (p r) := by
    intro s t h
    have he := (slotEquiv m).injective h
    apply (B ((E s).symm r)).injective
    change E s ((E s).symm r) = E t ((E s).symm r)
    rw [(E s).apply_symm_apply,he,(E t).apply_symm_apply]
  let P (r) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (pinj r))
  refine ⟨P,fun s r t h => (E s).symm.injective ((slotEquiv m).injective h),?_⟩
  intro r s
  change extremal ((slotEquiv m).symm (slotEquiv m ((E s).symm r))) = _
  rw [Equiv.symm_apply_apply]
  obtain ⟨z,rfl⟩ := (E s).surjective r
  rw [Equiv.symm_apply_apply]
  cases z with
  | none => simp [E,B,extremal,mark,Ne.symm (nf s)]
  | some z => cases z with
    | none => simp [E,B,extremal,mark,nf s]
    | some i => simp [E,B,extremal,mark,(avoid s i).1,(avoid s i).2]

/-- Any regular simple graph of the required degree can be prescribed as the
high-distance pairs of an equally weighted family of genuine Latin squares. -/
theorem regular_graph_mean {m k : ℕ} (hk : 3*k=m+1) (N : Fin (m+2) → Finset (Fin (m+2)))
    (deg : ∀ r, (N r).card=k) (loopless : ∀ r, r∉N r) (sym : ∀ r t, t∈N r ↔ r∈N t) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I)
      (L : I → Fin (m+2) → Fin (m+2) → Fin (m+2)), (∀ i, IsLatin (L i)) ∧
        ∀ r t, r≠t → (∑ i, (rowDist (L i) r t : ℚ))/(Fintype.card I : ℚ) =
          (m+1:ℚ)*(m+4)/3 + (if t∈N r then 2 else 0) := by
  classical
  have col (t) : (univ.filter (fun r => t∈N r)).card=k := by
    rw [show univ.filter (fun r => t∈N r) = N t by ext r; simp [sym r t],deg]
  obtain ⟨F,inj,cover⟩ := regular_factors k N deg col
  have nf (i : Fin k) (s) : F i s≠s := fun h => loopless s ((cover s s).mpr ⟨i,h⟩)
  choose P hc endpoints using fun i => latin_with_endpoints (F i) (nf i)
  let T := Equiv.Perm (Fin m)
  let Q (i : Fin k) (p : T) (r : Fin (m+2)) :=
      (((P i r).trans (slotEquiv m).symm).trans (completeRanks p))
  let L (u : Fin k × T) (r c : Fin (m+2)) := (Q u.1 u.2 r).symm c
  have kp : 0<k := by omega
  let : Nonempty (Fin k) := ⟨⟨0,kp⟩⟩
  refine ⟨Fin k × T,inferInstance,inferInstance,L,?_,?_⟩
  · intro u; exact (middle_relabel_distance (P u.1) (hc u.1)).1 u.2
  intro r t hrt
  have noShared (i : Fin k) (s) :
      (mark s r + mark (F i s) r)*(mark s t + mark (F i s) t) =
      (if s=r then mark (F i r) t else 0) + (if s=t then mark (F i t) r else 0) := by
    by_cases a : s=r
    · subst s; simp [mark,hrt,Ne.symm hrt,Ne.symm (nf i r)]
    by_cases b : s=t
    · subst s; simp [mark,hrt,Ne.symm hrt,Ne.symm (nf i t)]
    · simp only [if_neg a,if_neg b,mark,if_neg (Ne.symm a),if_neg (Ne.symm b),zero_add]
      by_cases e : r=F i s
      · have h : t≠F i s := fun eq => hrt (e.trans eq.symm)
        rw [if_neg h,mul_zero]
      · rw [if_neg e,zero_mul]
  have cnt (r t : Fin (m+2)) : (∑ i, mark (F i r) t) = (if t∈N r then 1 else 0) := by
    by_cases a : t∈N r
    · obtain ⟨j,hj⟩ := (cover r t).mp a
      have eq (i : Fin k) : mark (F i r) t = if i=j then 1 else 0 := by
        simp [mark,←hj,(inj r).eq_iff,eq_comm]
      simp [eq,a]
    · have neq (i : Fin k) : t≠F i r := fun h => a ((cover r t).mpr ⟨i,h.symm⟩)
      simp [mark,neq,a]
  have cp : (Fintype.card T : ℚ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have each (i : Fin k) : (∑ p : T, (rowDist (L (i,p)) r t : ℚ)) =
      ((m+1:ℚ)/3*((m+4:ℚ)+mark (F i r) t+mark (F i t) r))*Fintype.card T := by
    apply (div_eq_iff cp).mp
    have h := (middle_relabel_distance (P i) (hc i)).2 r t hrt
    dsimp only at h
    simp_rw [endpoints,noShared] at h
    simpa [L,Q,sum_add_distrib,add_assoc] using h
  rw [Fintype.sum_prod_type]; simp_rw [each]
  rw [←sum_mul,←mul_sum,sum_add_distrib,sum_add_distrib,cnt,cnt]
  simp only [Fintype.card_prod,Fintype.card_fin,sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul,sym t r]
  have hq : 3*(k:ℚ) = (m:ℚ)+1 := by exact_mod_cast hk
  have kn : (k:ℚ)≠0 := by exact_mod_cast kp.ne'
  split_ifs <;> field_simp <;> nlinarith [hq]

/-- Within a three-column block the distance of distinct slots depends only on
which slots are the middle. Different blocks contribute an affine expression. -/
theorem triple_distance (u v : ℕ) (i j : Fin 3) (hne : 3*u+i.val ≠ 3*v+j.val) :
    |(3*(u:ℤ)+i.val) - (3*(v:ℤ)+j.val)| =
    if u < v then 3*((v:ℤ)-u)+j.val-i.val
    else if v < u then 3*((u:ℤ)-v)+i.val-j.val
    else 2 - (if i.val=1 then 1 else 0) - (if j.val=1 then 1 else 0) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [abs_eq_max_neg,max_def]
  split_ifs <;> omega

/-- Restore a Latin square from a three-column block certificate. -/
theorem of_triples {n : ℕ} (B : Fin n → Fin n → ℕ) (e : Fin n → Fin n → Fin 3)
    (bound : ∀ r s, 3 * B r s + (e r s).val < n)
    (hr : ∀ r s t, B r s = B r t → e r s = e r t → s = t)
    (hc : ∀ r t s, B r s = B t s → e r s = e t s → r = t)
    (hw : ∀ r t, r < t →
      3 * (∑ s, (if B r s < B t s then
          3*((B t s:ℤ)-B r s)+(e t s).val-(e r s).val
        else if B t s < B r s then
          3*((B r s:ℤ)-B t s)+(e r s).val-(e t s).val else 2 - (if (e r s).val=1 then 1 else 0) - (if (e t s).val=1 then 1 else 0))) -
        (n:ℤ)*(n+1) ∈ ({-2,4} : Finset ℤ)) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4*n*(n-1)/9 : ℚ) := by
  let p (r s : Fin n) : Fin n := ⟨3*B r s+(e r s).val, bound r s⟩
  have splitPos {r t s u : Fin n} (he : p r s = p t u) :
      B r s = B t u ∧ e r s = e t u := by
    have he' := congrArg Fin.val he
    change 3*B r s+(e r s).val = 3*B t u+(e t u).val at he'
    have h₁ := (e r s).isLt
    have h₂ := (e t u).isLt
    exact ⟨by omega, Fin.ext (by omega)⟩
  have inj (r : Fin n) : Function.Injective (p r) := fun s t h =>
    hr r s t (splitPos h).1 (splitPos h).2
  let P (r : Fin n) := Equiv.ofBijective (p r) (Finite.injective_iff_bijective.mp (inj r))
  have cols (s : Fin n) : Function.Injective (fun r => P r s) := fun r t h =>
    hc r t s (splitPos h).1 (splitPos h).2
  apply of_positions P cols
  intro r t hrt
  convert hw r t hrt using 3
  apply sum_congr rfl; intro s _
  have hne : (p r s).val ≠ (p t s).val :=
    fun h => hrt.ne (cols s (Fin.ext h))
  simpa [P,p] using triple_distance (B r s) (B t s) (e r s) (e t s) hne

/-- Every attaining square has a three-column block certificate. -/
theorem triples_of_attainment {n : ℕ} (hn : n%3=1) (L : Fin n → Fin n → Fin n)
    (latin : IsLatin L) (opt : imbalance L = (4*n*(n-1)/9 : ℚ)) :
    ∃ (B : Fin n → Fin n → ℕ) (e : Fin n → Fin n → Fin 3),
    (∀ r s, 3 * B r s + (e r s).val < n) ∧
    (∀ r s t, B r s = B r t → e r s = e r t → s = t) ∧
    (∀ r t s, B r s = B t s → e r s = e t s → r = t) ∧
    ∀ r t, r < t →
      3 * (∑ s, (if B r s < B t s then
          3*((B t s:ℤ)-B r s)+(e t s).val-(e r s).val
        else if B t s < B r s then
          3*((B r s:ℤ)-B t s)+(e r s).val-(e t s).val else 2 - (if (e r s).val=1 then 1 else 0) - (if (e t s).val=1 then 1 else 0))) -
        (n:ℤ)*(n+1) ∈ ({-2,4} : Finset ℤ) := by
  let P (r : Fin n) : Fin n ≃ Fin n := (Equiv.ofBijective _ (latin.1 r)).symm
  have hc (s : Fin n) : Function.Injective (fun r => P r s) := by
    intro r t he
    change P r s = P t s at he
    apply (latin.2 (P t s)).1
    have eqv (a : Fin n) : L a (P a s) = s := (Equiv.ofBijective _ (latin.1 a)).apply_symm_apply s
    calc
      L r (P t s) = L r (P r s) := by rw [he]
      _ = s := eqv r
      _ = L t (P t s) := (eqv t).symm
  have win (r t : Fin n) (hrt : r<t) := window_of_optimal latin hn
    (position_total P hc) (position_even P) opt r t hrt
  let B (r s : Fin n) := (P r s).val / 3
  let e (r s : Fin n) : Fin 3 := ⟨(P r s).val % 3, Nat.mod_lt _ (by decide)⟩
  have decomp (r s : Fin n) : 3*B r s + (e r s).val = (P r s).val := by
    exact Nat.div_add_mod _ _
  refine ⟨B,e, fun r s => by rw [decomp]; exact (P r s).isLt, ?_, ?_, ?_⟩
  · intro r s t hb he
    apply (P r).injective
    apply Fin.ext
    rw [← decomp r s, ← decomp r t, hb, he]
  · intro r t s hb he
    apply hc s
    apply Fin.ext
    rw [← decomp r s, ← decomp t s, hb, he]
  · intro r t hrt
    have hh := win r t hrt
    change 3*rowDist (fun r c => (P r).symm c) r t - _ ∈ _ at hh
    rw [position_distance] at hh
    convert hh using 3
    apply sum_congr rfl; intro s _
    have neq : 3*B r s+(e r s).val ≠ 3*B t s+(e t s).val := by
      rw [decomp, decomp]
      exact fun h => hrt.ne (hc s (Fin.ext h))
    have h := triple_distance (B r s) (B t s) (e r s) (e t s) neq
    have dr : (3:ℤ)*B r s+(e r s).val = (P r s).val := by exact_mod_cast decomp r s
    have dt : (3:ℤ)*B t s+(e t s).val = (P t s).val := by exact_mod_cast decomp t s
    rw [dr,dt] at h
    exact h.symm

private theorem center_sum (b : ℕ) :
    2 * ∑ i : Fin b, |2*(i.val:ℤ)-((b:ℤ)-1)| ≤ (b:ℤ)^2 := by
  induction b using Nat.twoStepInduction with
  | zero => simp
  | one => norm_num [Fin.sum_univ_one]
  | more b ih _ =>
    rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last, Nat.cast_zero, Nat.cast_succ]
    have mid (i : Fin b) : 2*((i.val:ℤ)+1)-((b+1+1:ℤ)-1) = 2*i.val-((b:ℤ)-1) := by ring
    simp_rw [mid]
    rw [abs_of_nonpos (by linarith : 2*(0:ℤ)-((b+1+1:ℤ)-1)≤0),
      abs_of_nonneg (by linarith : 0≤2*((b:ℤ)+1)-((b+1+1:ℤ)-1))]
    nlinarith

/-- Coarse displacement forced by the footrule. This applies to arbitrary
permutations of the physical columns and arbitrary consecutive block width. -/
theorem coarse_displacement {a b : ℕ} (p q : Equiv.Perm (Fin (a*b))) :
    2*(∑ s, |((p s).val:ℤ)-(q s).val|) ≤
    2*b*(∑ s, |(((p s).divNat : Fin a).val:ℤ)-((q s).divNat : Fin a).val|) + a*(b:ℤ)^2 := by
  let e : Fin (a*b) ≃ Fin a × Fin b := finProdFinEquiv.symm
  let F (x : Fin (a*b)) := |2*(((e x).2.val):ℤ)-((b:ℤ)-1)|
  have split (x : Fin (a*b)) :
      (x.val:ℤ) = (b:ℤ)*(e x).1.val+(e x).2.val := by
    have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply x)
    change (e x).2.val + b*(e x).1.val = x.val at h
    exact_mod_cast (by omega : x.val = b*(e x).1.val+(e x).2.val)
  have point (x y : Fin (a*b)) :
      2*|(x.val:ℤ)-y.val| ≤ 2*b*|(((e x).1.val):ℤ)-(e y).1.val|+F x+F y := by
    have he : 2*((x.val:ℤ)-y.val) =
        2*b*((((e x).1.val):ℤ)-(e y).1.val) +
        (2*(((e x).2.val):ℤ)-((b:ℤ)-1)) -
        (2*(((e y).2.val):ℤ)-((b:ℤ)-1)) := by rw [split x,split y]; ring
    have tri := abs_sub_le (2*b*((((e x).1.val):ℤ)-(e y).1.val) +
      (2*(((e x).2.val):ℤ)-((b:ℤ)-1))) 0 (2*(((e y).2.val):ℤ)-((b:ℤ)-1))
    simp only [sub_zero, zero_sub, abs_neg, ←he] at tri
    have tri' := abs_add_le (2*b*((((e x).1.val):ℤ)-(e y).1.val))
        (2*(((e x).2.val):ℤ)-((b:ℤ)-1))
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(2:ℤ)*b)] at tri'
    rw [abs_mul,abs_of_nonneg (by decide : (0:ℤ)≤2)] at tri
    dsimp [F]
    linarith
  have mass (u : Equiv.Perm (Fin (a*b))) :
      ∑ s, F (u s) = (a:ℤ)*∑ i : Fin b, |2*(i.val:ℤ)-((b:ℤ)-1)| := by
    rw [Equiv.sum_comp u F]
    unfold F
    rw [Equiv.sum_comp e (fun z => |2*(z.2.val:ℤ)-((b:ℤ)-1)|),Fintype.sum_prod_type]
    simp
  have bound := Finset.sum_le_sum (s:= (univ : Finset (Fin (a*b)))) (fun s _ => point (p s) (q s))
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum,mass p,mass q] at bound
  have hh := mul_le_mul_of_nonneg_left (center_sum b) (Nat.cast_nonneg (α:=ℤ) a)
  change 2*(∑ s, |((p s).val:ℤ)-(q s).val|) ≤
    2*b*(∑ s, |(((e (p s)).1.val):ℤ)-(e (q s)).1.val|) + a*(b:ℤ)^2
  linarith

/-- Two different rows of an attaining square cannot send every symbol to the
same coarse column block when there are at least two equal blocks. -/
theorem no_block_twins {a b : ℕ} (ha : 2≤a) (hb : 0<b)
    (p q : Equiv.Perm (Fin (a*b)))
    (close : ∀ s, ((p s).divNat : Fin a) = (q s).divNat)
    (win : 3 * (∑ s, |((p s).val:ℤ)-(q s).val|) - (a*b:ℕ)*(a*b+1:ℕ) ∈ ({-2,4} : Finset ℤ)) :
    False := by
  have bound := coarse_displacement p q
  simp only [close, sub_self, abs_zero, sum_const_zero, mul_zero, zero_add] at bound
  simp only [mem_insert,mem_singleton] at win
  push_cast at win
  have ha' : (2:ℤ)≤a := by exact_mod_cast ha
  have hb' : (1:ℤ)≤b := by exact_mod_cast hb
  have sq : (2:ℤ)*a*b^2 ≤ (a:ℤ)^2*b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha') (mul_nonneg (Nat.cast_nonneg (α:=ℤ) a) (sq_nonneg (b:ℤ)))]
  have ab : (2:ℤ)≤a*b := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℤ) a) (sub_nonneg.mpr hb')]
  have pos : (0:ℤ)<a*b^2 := by positivity
  rcases win with h|h <;> nlinarith

/-- Three explicit order-seven squares also attain the prescribed disconnected
high graph in their mean. The third table was found without cyclic symmetry. -/
theorem triangle_three_average :
    ∃ A B C : Fin 7 → Fin 7 → Fin 7, IsLatin A ∧ IsLatin B ∧ IsLatin C ∧
      ∀ r t, r≠t → rowDist A r t + rowDist B r t + rowDist C r t = 3*(if (r.val<3 ∧ t.val<3) ∨ (3≤r.val ∧ 3≤t.val ∧ (r.val+t.val)%2=1) then 20 else 18 : ℤ) := by
  let A : Fin 7 → Fin 7 → Fin 7 :=
    ![![0, 1, 2, 4, 5, 3, 6],
      ![5, 6, 0, 2, 3, 1, 4],
      ![3, 4, 5, 0, 1, 6, 2],
      ![6, 0, 1, 3, 4, 2, 5],
      ![2, 3, 4, 6, 0, 5, 1],
      ![4, 5, 6, 1, 2, 0, 3],
      ![1, 2, 3, 5, 6, 4, 0]]
  let B : Fin 7 → Fin 7 → Fin 7 :=
    ![![0, 1, 2, 4, 3, 5, 6],
      ![5, 6, 0, 2, 1, 3, 4],
      ![3, 4, 5, 0, 6, 1, 2],
      ![2, 3, 4, 6, 5, 0, 1],
      ![6, 0, 1, 3, 2, 4, 5],
      ![1, 2, 3, 5, 4, 6, 0],
      ![4, 5, 6, 1, 0, 2, 3]]
  let C : Fin 7 → Fin 7 → Fin 7 :=
    ![![0, 1, 2, 3, 4, 5, 6],
      ![2, 3, 4, 6, 5, 1, 0],
      ![1, 6, 3, 5, 0, 2, 4],
      ![5, 2, 1, 4, 6, 0, 3],
      ![6, 5, 0, 2, 3, 4, 1],
      ![3, 4, 5, 0, 1, 6, 2],
      ![4, 0, 6, 1, 2, 3, 5]]
  refine ⟨A,B,C,?_,?_,?_,?_⟩
  · unfold IsLatin; dsimp only [A]; constructor <;> decide +kernel
  · unfold IsLatin; dsimp only [B]; constructor <;> decide +kernel
  · unfold IsLatin; dsimp only [C]; constructor <;> decide +kernel
  · dsimp only [A,B,C]; decide +kernel

/-- Every layer count at least two works for the triangle plus four-cycle
profile. Choosing one layer is the extra requirement in the original problem. -/
theorem triangle_all_layer_counts (j : ℕ) :
    ∃ W : List (Fin 7 → Fin 7 → Fin 7), W.length=j+2 ∧ (∀ A∈W, IsLatin A) ∧
      ∀ r t, r≠t → (W.map (fun A => rowDist A r t)).sum = ((j:ℤ)+2)*(if (r.val<3 ∧ t.val<3) ∨ (3≤r.val ∧ 3≤t.val ∧ (r.val+t.val)%2=1) then 20 else 18 : ℤ) := by
  let goal (r t : Fin 7) := (if (r.val<3 ∧ t.val<3) ∨ (3≤r.val ∧ 3≤t.val ∧ (r.val+t.val)%2=1) then 20 else 18 : ℤ)
  obtain ⟨A,B,hA,hB,pair⟩ := triangle_square_average
  have two (r t : Fin 7) (ne : r≠t) : rowDist A r t + rowDist B r t = 2*goal r t := by
    specialize pair r t ne
    unfold goal; split_ifs at * <;> omega
  induction j using Nat.twoStepInduction with
  | zero =>
    refine ⟨[A,B],rfl,by simp [hA,hB],?_⟩
    intro r t h; simpa using pair r t h
  | one =>
    obtain ⟨X,Y,Z,hX,hY,hZ,d⟩ := triangle_three_average
    refine ⟨[X,Y,Z],rfl,by simp [hX,hY,hZ],?_⟩
    intro r t h
    simpa [add_assoc] using d r t h
  | more j ih _ =>
    obtain ⟨W,len,latin,ds⟩ := ih
    refine ⟨A::B::W,by simp [len],?_,?_⟩
    · intro X hx; simp only [List.mem_cons] at hx
      rcases hx with rfl|rfl|hx
      · exact hA
      · exact hB
      · exact latin X hx
    · intro r t h
      have h₀ := two r t h
      have h₁ := ds r t h
      change _ = _*goal r t at h₁ ⊢
      simp only [List.map_cons,List.sum_cons,Nat.cast_succ]
      linarith

end ThirdRound

namespace FourthRound

/-- The total distance from a row to one class of rows is invariant under
arbitrary Latin refills of an additive array of blocks. -/
theorem block_distance_sum {n : ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G]
    (P : Fin n → Fin n ≃ Fin n) (hc : ∀ s, Function.Injective (fun r => P r s))
    (R S C : Fin n → G) (blocks : ∀ r s, C (P r s) = R r + S s) (r : Fin n) (d : G) :
    (∑ t, if R t = R r + d then rowDist (fun a c => (P a).symm c) r t else 0) =
      ∑ i, ∑ j, if C j = C i + d then |(i.val : ℤ) - j.val| else 0 := by
  classical
  calc
    _ = ∑ t, ∑ s, if C (P t s) = C (P r s) + d then
          |((P r s).val : ℤ) - (P t s).val| else 0 := by
      apply sum_congr rfl
      intro t _
      have eqv (s : Fin n) : C (P t s) = C (P r s) + d ↔ R t = R r + d := by
        rw [blocks, blocks, add_right_comm (R r)]
        exact add_left_inj _
      simp_rw [eqv]
      split_ifs <;> simp [position_distance]
    _ = ∑ s, ∑ j, if C j = C (P r s) + d then |((P r s).val : ℤ) - j.val| else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hc s))
      exact Equiv.sum_comp e (fun j => if C j = C (P r s) + d then
        |((P r s).val : ℤ) - j.val| else 0)
    _ = _ := Equiv.sum_comp (P r) (fun i => ∑ j, if C j = C i + d then
        |(i.val : ℤ) - j.val| else 0)

/-- For a nonzero quotient difference, the block sum determines the exact
number of high neighbors whenever one row meets the two-value condition. -/
theorem block_high_count {n : ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G]
    (P : Fin n → Fin n ≃ Fin n) (hc : ∀ s, Function.Injective (fun r => P r s))
    (R S C : Fin n → G) (blocks : ∀ r s, C (P r s) = R r + S s)
    (r : Fin n) (d : G) (hd : d ≠ 0) (k : ℤ)
    (window : ∀ t, t ≠ r →
      rowDist (fun a c => (P a).symm c) r t = k ∨
      rowDist (fun a c => (P a).symm c) r t = k+2) :
    (∑ i, ∑ j, if C j = C i + d then |(i.val : ℤ) - j.val| else 0) =
      k * (∑ t, if R t = R r + d then (1 : ℤ) else 0) +
      2 * (∑ t, if R t = R r + d ∧ rowDist (fun a c => (P a).symm c) r t = k+2
        then (1 : ℤ) else 0) := by
  rw [← block_distance_sum P hc R S C blocks r d,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  by_cases ht : R t = R r + d
  · have ne : t ≠ r := by
      intro he
      subst t
      apply hd
      exact add_left_cancel (show R r + d = R r + 0 by simpa using ht.symm)
    rcases window t ne with h|h <;> simp [ht,h]
  · simp [ht]

private def residue (r : Fin 70) : Fin 7 := ⟨r.val % 7, Nat.mod_lt _ (by decide)⟩

private def rankColor (c : Fin 70) : Fin 7 :=
  (#[3, 1, 6, 4, 0, 3, 2, 0, 2, 0, 6, 0, 2, 1, 4, 5, 0, 4, 6, 0, 6, 3, 6, 2, 3, 5, 5, 6, 1, 1, 5, 5, 0, 2, 2, 5, 3, 0, 6, 2, 5, 0, 2, 1, 3, 4, 0, 4, 4, 4, 1, 3, 3, 6, 5, 1, 1, 6, 2, 4, 2, 4, 1, 5, 1, 6, 3, 5, 4, 3] : Array (Fin 7))[c.val]'(by exact c.isLt)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem colorTotal (d : Fin 7) (hd : d = 3 ∨ d = 4) :
    (∑ i : Fin 70, ∑ j : Fin 70, if rankColor j = rankColor i + d then
      |(i.val : ℤ) - j.val| else 0) = 16558 := by
  rcases hd with rfl | rfl <;> decide +kernel

private theorem residueCount (a : Fin 7) :
    (∑ t : Fin 70, if residue t = a then (1 : ℤ) else 0) = 10 := by
  revert a
  decide +kernel

/-- A sharp lower bound for all Latin refills of the 49 blocks of the order-70
witness partition. The row-distance graph is unrestricted. -/
theorem modSeven_refill_lower (P : Fin 70 → Fin 70 ≃ Fin 70)
    (hc : ∀ s, Function.Injective (fun r => P r s))
    (blocks : ∀ r s, rankColor (P r s) = residue r + residue s) :
    (7000 / 3 : ℚ) ≤ imbalance (fun r c => (P r).symm c) := by
  classical
  let L (r c : Fin 70) := (P r).symm c
  let D := rowDist L
  let A (r t : Fin 70) : ℤ := if r = t then 0 else |3 * D r t - 4970|
  let E (r t : Fin 70) : ℤ := if r = t then 0 else 3 * D r t - 4970
  let B (r : Fin 70) (d : Fin 7) (t : Fin 70) : ℤ :=
    if residue t = residue r + d then 1656 - D r t else 0
  have defect (r : Fin 70) (d : Fin 7) (hd : d = 3 ∨ d = 4) : ∑ t, B r d t = 2 := by
    have h := block_distance_sum P hc residue residue rankColor blocks r d
    rw [colorTotal d hd] at h
    calc
      _ = 1656 * (∑ t, if residue t = residue r + d then (1 : ℤ) else 0) -
          ∑ t, if residue t = residue r + d then D r t else 0 := by
        rw [mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro t _
        simp only [B]
        split_ifs <;> ring
      _ = 2 := by
        change (∑ t, if residue t = residue r + d then D r t else 0) = 16558 at h
        rw [residueCount,h]
        decide
  have esum (r : Fin 70) : ∑ t, E r t = 0 := by
    have h := fixed_row_total P hc r
    change 3 * (∑ t, D r t) = _ at h
    have diag : D r r = 0 := by simp [D,L,position_distance]
    calc
      _ = (∑ t, (3 * D r t - 4970)) + ∑ t, if r = t then (4970 : ℤ) else 0 := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro t _
        by_cases ht : r = t
        · subst t; simp [E,diag]
        · simp [E,ht]
      _ = 0 := by simp [sum_sub_distrib, ← mul_sum]; norm_num at h; linarith
  have row (r : Fin 70) : 200 ≤ ∑ t, A r t := by
    have coeff (x : ℤ) (hx : (2 : ℤ) ∣ x) :
        0 ≤ 3 * |3*x-4970| - (3*x-4970) - 8 ∧
        12*(1656-x) ≤ 3 * |3*x-4970| - (3*x-4970) - 8 := by
      obtain ⟨y,rfl⟩ := hx
      rcases abs_cases (3*(2*y)-4970) with h|h <;> omega
    have one (t : Fin 70) :
        (if r = t then (0 : ℤ) else 8) + 12 * (B r 3 t + B r 4 t) ≤
          3 * A r t - E r t := by
      have h := coeff (D r t) (position_even P r t)
      have diff : residue r + 3 ≠ residue r + 4 :=
        fun he => (by decide : (3 : Fin 7) ≠ 4) (add_left_cancel he)
      have nonzero (a : Fin 7) : a ≠ a + 3 ∧ a ≠ a + 4 := by revert a; decide
      by_cases ht : r = t
      · subst t; simp [A,E,B,(nonzero (residue r)).1,(nonzero (residue r)).2]
      · simp only [A,E,B,if_neg ht]
        split_ifs <;> omega
    have hs := Finset.sum_le_sum (s := (univ : Finset (Fin 70))) (fun t _ => one t)
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,esum,
      defect r 3 (Or.inl rfl),defect r 4 (Or.inr rfl)] at hs
    have eight : (∑ t : Fin 70, if r = t then (0 : ℤ) else 8) = 552 := by
      exact (by decide +kernel : ∀ a : Fin 70, (∑ t : Fin 70, if a = t then (0 : ℤ) else 8) = 552) r
    omega
  have asymm : ∀ r t, A r t = A t r := by
    intro r t
    by_cases he : r = t
    · subst t; rfl
    · simp [A,he,Ne.symm he,D,rowDist_symm L r t]
  have hsum := Finset.sum_le_sum (s := (univ : Finset (Fin 70))) (fun r _ => row r)
  have hs := symm_split A asymm
  have diag (r : Fin 70) : A r r = 0 := by simp [A]
  simp only [diag,sum_const_zero,add_zero] at hs
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  let U : ℤ := ∑ r : Fin 70, ∑ t : Fin 70, if r < t then A r t else 0
  have bound : (7000 : ℤ) ≤ U := by change _ = 2*U at hs; omega
  have hp : imbalance L = (1/3 : ℚ) * (U : ℚ) := by
    unfold imbalance U
    push_cast
    congr 1
    apply sum_congr rfl; intro r _
    apply sum_congr rfl; intro t _
    split_ifs with h
    · norm_num [A,ne_of_lt h,D]
    · rfl
  change _ ≤ imbalance L
  rw [hp]
  have hq : (7000 : ℚ) ≤ (U : ℚ) := by exact_mod_cast bound
  linarith

/-- A concrete order-70 cyclic square attains the exact minimum throughout
its entire family of order-ten block refills, including noncyclic ones. -/
theorem sharp70_single_blocks :
    ∃ e : Fin 70 ≃ Fin 70, IsLatin (fun r c => e.symm c - r) ∧
      imbalance (fun r c => e.symm c - r) = 7000/3 ∧
      ∀ P : Fin 70 → Fin 70 ≃ Fin 70, (∀ s, Function.Injective (fun r => P r s)) →
        (∀ r s, (e.symm (P r s)).val % 7 = (r.val + s.val) % 7) →
        (7000/3 : ℚ) ≤ imbalance (fun r c => (P r).symm c) := by
  refine ⟨near70Perm, ⟨fun r => (Equiv.subRight r).bijective.comp near70Perm.symm.bijective,
    fun c => (Equiv.subLeft (near70Perm.symm c)).bijective⟩, near70_imbalance, ?_⟩
  have color (j : Fin 70) : rankColor j = residue (near70Perm.symm j) := by
    obtain ⟨i,rfl⟩ := near70Perm.surjective j
    rw [Equiv.symm_apply_apply]
    revert i
    unfold rankColor residue near70Perm near70Rank
    decide +kernel
  intro P hc h
  apply modSeven_refill_lower P hc
  intro r s
  rw [color]
  apply Fin.ext
  change (near70Perm.symm (P r s)).val % 7 = (r.val % 7 + s.val % 7) % 7
  rw [h, ← Nat.add_mod]

/-- Develop a square from an array of permutations of the individual palettes.
Every pair of row classes needs only one distance per relative shift. -/
theorem developed_single {m h : ℕ} [NeZero m] [NeZero h]
    (V : Fin m → Fin m → Fin h → Fin (m*h)) (C : Fin (m*h) → Fin m)
    (palette : ∀ g j k, C (V g j k) = g+j)
    (unique : ∀ g j, Function.Injective (V g j)) :
    ∃ L : Fin (m*h) → Fin (m*h) → Fin (m*h), IsLatin L ∧
      ∀ (g j : Fin m) (i k : Fin h),
        rowDist L (finProdFinEquiv (g,i)) (finProdFinEquiv (j,k)) =
          ∑ s : Fin m × Fin h, |((V g s.1 s.2).val : ℤ) - (V j s.1 (k-i+s.2)).val| := by
  let e : Fin m × Fin h ≃ Fin (m*h) := finProdFinEquiv
  let U (r s : Fin m × Fin h) := V r.1 s.1 (r.2+s.2)
  have ri (r : Fin m × Fin h) : Function.Injective (U r) := by
    rintro ⟨j,k⟩ ⟨j',k'⟩ he
    change V r.1 j (r.2+k) = V r.1 j' (r.2+k') at he
    have hc := congrArg C he
    simp only [palette] at hc
    have hj : j = j' := add_left_cancel hc
    subst j'
    have hk : k = k' := add_left_cancel (unique _ _ he)
    subst k'; rfl
  have ci (s : Fin m × Fin h) : Function.Injective (fun r => U r s) := by
    rintro ⟨g,i⟩ ⟨g',i'⟩ he
    change V g s.1 (i+s.2) = V g' s.1 (i'+s.2) at he
    have hc := congrArg C he
    simp only [palette] at hc
    have hg : g = g' := add_right_cancel hc
    subst g'
    have hi : i = i' := add_right_cancel (unique _ _ he)
    subst i'; rfl
  let P (r : Fin (m*h)) : Fin (m*h) ≃ Fin (m*h) := Equiv.ofBijective
    (fun s => U (e.symm r) (e.symm s))
    (Finite.injective_iff_bijective.mp ((ri _).comp e.symm.injective))
  have hc (s : Fin (m*h)) : Function.Injective (fun r => P r s) :=
    (ci _).comp e.symm.injective
  refine ⟨fun r c => (P r).symm c, ⟨fun r => (P r).symm.bijective, fun c =>
    Finite.injective_iff_bijective.mp ?_⟩, ?_⟩
  · intro r t he
    change (P r).symm c = (P t).symm c at he
    apply hc ((P r).symm c)
    change P r ((P r).symm c) = P t ((P r).symm c)
    rw [Equiv.apply_symm_apply,he,Equiv.apply_symm_apply]
  · intro g j i k
    rw [position_distance,← Equiv.sum_comp e]
    change (∑ s, |((U (e.symm (e (g,i))) (e.symm (e s))).val : ℤ) -
      (U (e.symm (e (j,k))) (e.symm (e s))).val|) = _
    simp only [Equiv.symm_apply_apply,U]
    let shift : Fin m × Fin h ≃ Fin m × Fin h := (Equiv.refl _).prodCongr (Equiv.addLeft i)
    rw [← Equiv.sum_comp shift (fun s : Fin m × Fin h =>
      |((V g s.1 s.2).val : ℤ) - (V j s.1 (k-i+s.2)).val|)]
    apply sum_congr rfl
    intro s _
    change |((V g s.1 (i+s.2)).val : ℤ) - (V j s.1 (k+s.2)).val| =
      |((V g s.1 (i+s.2)).val : ℤ) - (V j s.1 (k-i+(i+s.2))).val|
    rw [show k-i+(i+s.2) = k+s.2 by abel]

private def partialRank (x : Fin 70) : Fin 70 :=
  (#[41, 14, 12, 23, 65, 26, 27, 32, 60, 22, 24, 49, 25, 21, 11, 5, 9, 51, 17, 67, 1, 8, 43, 61, 62, 4, 53, 38, 16, 57, 58, 2, 68, 40, 10, 47, 55, 42, 37, 13, 15, 20, 0, 50, 39, 44, 59, 64, 54, 7, 29, 3, 52, 46, 31, 18, 36, 30, 35, 6, 45, 34, 56, 19, 69, 33, 66, 48, 28, 63] : Array (Fin 70))[x.val]'(by exact x.isLt)

private def partialRoute (g j : Fin 7) (k : Fin 10) : Fin 10 :=
    if g = 1 ∧ j = 0 then (#[0, 1, 2, 6, 4, 5, 3, 7, 8, 9] : Array (Fin 10))[k.val]!
    else if g = 1 ∧ j = 3 then (#[4, 1, 2, 3, 0, 5, 6, 8, 7, 9] : Array (Fin 10))[k.val]!
    else if g = 1 ∧ j = 4 then (#[1, 0, 6, 3, 4, 5, 2, 7, 8, 9] : Array (Fin 10))[k.val]!
    else if g = 1 ∧ j = 5 then (#[0, 5, 2, 3, 4, 1, 8, 7, 6, 9] : Array (Fin 10))[k.val]!
    else if g = 6 ∧ j = 0 then (#[0, 7, 2, 3, 4, 1, 6, 5, 8, 9] : Array (Fin 10))[k.val]!
    else if g = 6 ∧ j = 4 then (#[9, 1, 2, 3, 4, 5, 6, 7, 8, 0] : Array (Fin 10))[k.val]!
    else if g = 6 ∧ j = 5 then (#[6, 1, 2, 3, 4, 5, 8, 7, 0, 9] : Array (Fin 10))[k.val]!
    else if g = 6 ∧ j = 6 then (#[9, 1, 2, 3, 4, 5, 6, 7, 0, 8] : Array (Fin 10))[k.val]!
    else k

private def partialBlock (g j : Fin 7) (k : Fin 10) : Fin 70 :=
  partialRank (Fin.ofNat 70 (g.val+j.val+7*(partialRoute g j k).val))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- In a single order-70 Latin square, each of 10 rows has all its distances
to every other row in the required window. -/
theorem whole_rows70 : ∃ L : Fin 70 → Fin 70 → Fin 70, IsLatin L ∧
    ∃ F : Finset (Fin 70), F.card = 10 ∧ ∀ r ∈ F, ∀ t, t ≠ r →
      rowDist L r t ∈ ({1656,1658} : Finset ℤ) := by
  let C (x : Fin 70) : Fin 7 := (#[0, 6, 3, 2, 4, 1, 3, 0, 0, 2, 6, 0, 2, 4, 1, 5, 0, 4, 6, 0, 6, 6, 2, 3, 3, 5, 5, 6, 5, 1, 1, 5, 0, 2, 5, 2, 0, 3, 6, 2, 5, 0, 2, 1, 3, 4, 4, 0, 4, 4, 1, 3, 3, 5, 6, 1, 6, 1, 2, 4, 1, 2, 3, 6, 5, 4, 3, 5, 4, 1] : Array (Fin 7))[x.val]'(by exact x.isLt)
  have hc : ∀ g j k, C (partialBlock g j k) = g+j := by
    unfold C partialBlock partialRank partialRoute
    decide +kernel
  have hi : ∀ g j, Function.Injective (partialBlock g j) := by
    unfold partialBlock partialRank partialRoute
    decide +kernel
  obtain ⟨L,latin,ds⟩ := developed_single partialBlock C hc hi
  let keep (g : Fin 7) : Bool := decide (g = 0)
  let e : Fin 7 × Fin 10 ≃ Fin 70 := finProdFinEquiv
  let F := Finset.univ.filter (fun r : Fin 70 => keep (e.symm r).1 = true)
  have cert : ∀ (g j : Fin 7) (u : Fin 10), keep g = true → (j ≠ g ∨ u ≠ 0) →
      (∑ s : Fin 7 × Fin 10, |((partialBlock g s.1 s.2).val : ℤ) -
        (partialBlock j s.1 (u+s.2)).val|) ∈ ({1656,1658} : Finset ℤ) := by
    unfold keep partialBlock partialRank partialRoute
    decide +kernel
  refine ⟨L,latin,F,?_,?_⟩
  · unfold F keep e
    decide +kernel
  · intro r hr t ht
    obtain ⟨⟨g,i⟩,rfl⟩ := e.surjective r
    obtain ⟨⟨j,k⟩,rfl⟩ := e.surjective t
    have hg : keep g = true := by simpa [F] using hr
    rw [ds]
    apply cert g j (k-i) hg
    by_contra! h
    obtain ⟨rfl,z⟩ := h
    exact ht (by rw [sub_eq_zero.mp z])

end FourthRound

namespace FifthRound

/-- At the optimal distance floor, the total imbalance is determined by the
number of unordered pairs at that floor, regardless of the larger distances. -/
theorem imbalance_of_floor {n : ℕ} (hn : n%3=1) (L : Fin n → Fin n → Fin n)
    (latin : IsLatin L) (floor : ∀ a b, a≠b → (n:ℤ)*(n+1)-2 ≤ 3*rowDist L a b) :
    3*imbalance L = 4*((∑ a : Fin n, ∑ b : Fin n,
      if a<b ∧ 3*rowDist L a b=(n:ℤ)*(n+1)-2 then (1:ℤ) else 0 : ℤ) : ℚ) := by
  classical
  let P (a : Fin n) : Fin n ≃ Fin n := (Equiv.ofBijective _ (latin.1 a)).symm
  have hc (s : Fin n) : Function.Injective (fun a => P a s) := by
    intro a b he
    change P a s = P b s at he
    apply (latin.2 (P b s)).1
    have eqv (t : Fin n) : L t (P t s) = s := (Equiv.ofBijective _ (latin.1 t)).apply_symm_apply s
    calc
      L a (P b s) = L a (P a s) := by rw [he]
      _ = s := eqv a
      _ = L b (P b s) := (eqv b).symm
  let u := (n:ℤ)*(n+1)
  let x (a b : Fin n) := if a=b then (0:ℤ) else 3*rowDist L a b-u
  have mod : u % 3 = 2 := by
    have nz : (n:ℤ)%3=1 := by omega
    dsimp [u]; rw [Int.mul_emod,Int.add_emod,nz]; norm_num
  have sumx (a : Fin n) : ∑ b, x a b=0 := by
    have f := fixed_row_total P hc a
    change 3*∑ b, rowDist L a b = _ at f
    have pt (b : Fin n) : x a b = 3*rowDist L a b-u+(if a=b then u else 0) := by
      by_cases h : a=b
      · subst b; simp [x,rowDist_self latin]
      · simp [x,h]
    simp_rw [pt]
    simp [sum_add_distrib,sum_sub_distrib,←mul_sum,f,u]; ring
  have sy := symm_split x (by
    intro a b; by_cases h : a=b
    · subst b; rfl
    · simp [x,h,Ne.symm h,rowDist_symm L a b])
  have diag (a : Fin n) : x a a=0 := by simp [x]
  simp only [sumx,diag,sum_const_zero,add_zero] at sy
  let F (a b : Fin n) : ℤ := if a<b ∧ 3*rowDist L a b=u-2 then 1 else 0
  have pt (a b : Fin n) :
      (if a<b then |3*rowDist L a b-u| else 0) =
        (if a<b then x a b else 0) + 4*F a b := by
    by_cases h : a<b
    · have lo := floor a b h.ne
      change u-2 ≤ 3*rowDist L a b at lo
      by_cases eq : 3*rowDist L a b = u-2
      · simp [h,x,F,h.ne,eq]
      · have ge : 0 ≤ 3*rowDist L a b-u := by omega
        simp [h,x,F,h.ne,eq,abs_of_nonneg ge]
    · simp [F,h]
  have sums : (∑ a : Fin n, ∑ b : Fin n, if a<b then |3*rowDist L a b-u| else 0) =
      4*(∑ a, ∑ b, F a b) := by
    simp_rw [pt]
    simp only [sum_add_distrib,←mul_sum]
    omega
  have rat := congrArg (fun z : ℤ => (z:ℚ)) sums
  dsimp [F,u] at rat
  push_cast at rat
  unfold imbalance
  change 3*((1/3:ℚ)*_) = _
  push_cast
  linarith
end FifthRound

namespace FifthRound

private def floorRank (i : Fin 70) : Fin 70 :=
  (#[43, 17, 14, 23, 69, 26, 31, 30, 55, 21, 22, 47, 25, 24, 7, 0, 8, 51, 15, 68, 6, 10, 41, 59, 63, 5, 49, 36, 13, 54, 60, 4, 67, 39, 2, 48, 57, 40, 37, 12, 16, 20, 9, 50, 42, 45, 58, 65, 53, 1, 28, 11, 56, 46, 29, 18, 38, 32, 35, 3, 44, 33, 61, 19, 66, 34, 64, 52, 27, 62] : Array (Fin 70))[i.val]'(by exact i.isLt)

private noncomputable def floorPerm : Fin 70 ≃ Fin 70 := Equiv.ofBijective floorRank
  (Finite.injective_iff_bijective.mp (by unfold floorRank; decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- A cyclic square attains the largest possible minimum distance. Only the
four oriented shifts ±24 and ±34 exceed the two-distance window. -/
theorem floor70 : ∃ L : Fin 70 → Fin 70 → Fin 70, IsLatin L ∧ imbalance L = 7000/3 ∧
    ∀ r t, r ≠ t → 1656 ≤ rowDist L r t ∧
      (if t-r ∈ ({24,34,36,46} : Finset (Fin 70)) then rowDist L r t = 1660
        else rowDist L r t ∈ ({1656,1658} : Finset ℤ)) := by
  let d (i : Fin 70) : ℤ := (#[0, 1658, 1656, 1656, 1658, 1656, 1656, 1656, 1658, 1658, 1656, 1656, 1656, 1656, 1658, 1656, 1656, 1656, 1656, 1656, 1658, 1656, 1656, 1656, 1660, 1656, 1656, 1656, 1656, 1658, 1656, 1656, 1656, 1656, 1660, 1658, 1660, 1656, 1656, 1656, 1656, 1658, 1656, 1656, 1656, 1656, 1660, 1656, 1656, 1656, 1658, 1656, 1656, 1656, 1656, 1656, 1658, 1656, 1656, 1656, 1656, 1658, 1658, 1656, 1656, 1656, 1658, 1656, 1656, 1658] : Array ℤ)[i.val]'(by exact i.isLt)
  have hd : ∀ t : Fin 70, ∑ x : Fin 70, |((floorPerm x).val : ℤ)-(floorPerm (x+t)).val| = d t := by
    unfold floorPerm floorRank d; decide +kernel
  have hw : ∀ u : Fin 70, u ≠ 0 → 1656 ≤ d u ∧
      (if u ∈ ({24,34,36,46} : Finset (Fin 70)) then d u = 1660
        else d u ∈ ({1656,1658} : Finset ℤ)) := by unfold d; decide +kernel
  refine ⟨fun r c => floorPerm.symm c - r, ⟨fun r => (Equiv.subRight r).bijective.comp floorPerm.symm.bijective,
    fun c => (Equiv.subLeft (floorPerm.symm c)).bijective⟩, ?_, ?_⟩
  · rw [cyclic_imbalance_spectrum floorPerm d hd]
    decide +kernel
  · intro r t h
    rw [rowDist_cyclic, hd]
    exact hw _ (sub_ne_zero.mpr h.symm)

/-- In every Latin square the mean distance from each row to the other rows
is n(n+1)/3. In particular at least one of the distances is at most this mean. -/
theorem neighbor_le_mean {n : ℕ} (hn : 1 < n) (L : Fin n → Fin n → Fin n)
    (latin : IsLatin L) (r : Fin n) : ∃ t, t ≠ r ∧ 3*rowDist L r t ≤ (n:ℤ)*(n+1) := by
  classical
  let P (a : Fin n) : Fin n ≃ Fin n := (Equiv.ofBijective _ (latin.1 a)).symm
  have hc (s : Fin n) : Function.Injective (fun a => P a s) := by
    intro a b he
    change P a s = P b s at he
    apply (latin.2 (P b s)).1
    have eqv (t : Fin n) : L t (P t s) = s := (Equiv.ofBijective _ (latin.1 t)).apply_symm_apply s
    calc
      L a (P b s) = L a (P a s) := by rw [he]
      _ = s := eqv a
      _ = L b (P b s) := (eqv b).symm
  have fixed := fixed_row_total P hc r
  change 3 * (∑ t, rowDist L r t) = _ at fixed
  have diag : rowDist L r r = 0 := by
    change rowDist (fun a c => (P a).symm c) r r = 0
    simp [position_distance]
  by_contra! h
  have bound : ∑ t : Fin n, (if r=t then (0:ℤ) else (n:ℤ)*(n+1)+1) ≤
      ∑ t : Fin n, 3*rowDist L r t := by
    apply sum_le_sum
    intro t _
    by_cases ht : r=t
    · subst t; simp [diag]
    · simpa [ht] using (show (n:ℤ)*(n+1)+1 ≤ 3*rowDist L r t by have := h t (Ne.symm ht); omega)
  rw [← mul_sum] at bound
  have card : (∑ t : Fin n, if r=t then (0:ℤ) else (n:ℤ)*(n+1)+1) =
      ((n:ℤ)-1)*((n:ℤ)*(n+1)+1) := by
    have part : ∀ t : Fin n, (if r=t then (0:ℤ) else (n:ℤ)*(n+1)+1) =
        ((n:ℤ)*(n+1)+1) - (if r=t then (n:ℤ)*(n+1)+1 else 0) := by
      intro t; split_ifs <;> ring
    simp_rw [part]
    simp [sum_sub_distrib]; ring
  rw [card, fixed] at bound
  have hn' : 1 < (n:ℤ) := by exact_mod_cast hn
  nlinarith
end FifthRound

namespace FifthRound

/-- Count the selected rows in the physical columns strictly before the cut. -/
private def occupancy {n : ℕ} (P : Fin n → Fin n ≃ Fin n) (F : Finset (Fin n))
    (c s : Fin n) : ℤ := ∑ r ∈ F, if P r s < c then 1 else 0

private theorem abs_from_cuts {n : ℕ} (a b : Fin n) :
    (∑ c : Fin n, ((if a < c then (1:ℤ) else 0) - (if b < c then 1 else 0))^2) =
      |(a.val : ℤ) - b.val| := by
  wlog h : a ≤ b generalizing a b
  · rw [abs_sub_comm, ← this b a (le_of_not_ge h)]
    apply sum_congr rfl
    intro c _
    ring
  have hc (c : Fin n) : ((if a < c then (1:ℤ) else 0) - (if b < c then 1 else 0))^2 =
      if c ∈ Ioc a b then 1 else 0 := by
    simp only [mem_Ioc]
    split_ifs <;> first | rfl | omega
  simp_rw [hc]
  simp only [Finset.sum_ite_mem, Finset.univ_inter, sum_const, nsmul_eq_mul, mul_one]
  rw [Fin.card_Ioc, Nat.cast_sub h, abs_of_nonpos (by have hab : a.val ≤ b.val := h; omega)]
  ring

private theorem binary_scatter {α : Type*} (F : Finset α) (x : α → ℤ)
    (hx : ∀ a, x a = 0 ∨ x a = 1) :
    (∑ a ∈ F, ∑ b ∈ F, (x a-x b)^2) =
      2 * (∑ a ∈ F, x a) * ((F.card : ℤ) - ∑ a ∈ F, x a) := by
  have eq (a b : α) : (x a-x b)^2 = x a + x b - 2*x a*x b := by
    rcases hx a with h|h <;> rcases hx b with k|k <;> rw [h,k] <;> decide
  simp_rw [eq,sum_sub_distrib,sum_add_distrib,← mul_sum]
  simp only [sum_const,nsmul_eq_mul]
  simp_rw [← mul_sum, ← sum_mul]
  simp only [← sum_mul, mul_comm 2 (x _)]
  ring

/-- The ordered sum of distances in any row subset is twice its sum of
prefix-cut crossing counts. This only uses the row permutations. -/
theorem subset_distance_cuts {n : ℕ} (P : Fin n → Fin n ≃ Fin n) (F : Finset (Fin n)) :
    (∑ r ∈ F, ∑ t ∈ F, rowDist (fun a c => (P a).symm c) r t) =
      2 * ∑ c, ∑ s, occupancy P F c s * ((F.card : ℤ)-occupancy P F c s) := by
  let f (r t c s : Fin n) : ℤ :=
    ((if P r s < c then 1 else 0) - (if P t s < c then 1 else 0))^2
  have hd (r t : Fin n) : rowDist (fun a c => (P a).symm c) r t = ∑ c, ∑ s, f r t c s := by
    rw [position_distance, Finset.sum_comm (f := fun c s => f r t c s)]
    apply sum_congr rfl
    intro s _
    exact (abs_from_cuts (P r s) (P t s)).symm
  have shuffle : (∑ r ∈ F, ∑ t ∈ F, ∑ c, ∑ s, f r t c s) =
      ∑ c, ∑ s, ∑ r ∈ F, ∑ t ∈ F, f r t c s := by
    calc
      _ = ∑ r ∈ F, ∑ c, ∑ s, ∑ t ∈ F, f r t c s := by
        apply sum_congr rfl; intro r _
        rw [sum_comm]
        apply sum_congr rfl; intro c _
        rw [sum_comm]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl; intro c _
        rw [sum_comm]
  simp_rw [hd]
  rw [shuffle,mul_sum]
  apply sum_congr rfl; intro c _
  rw [mul_sum]
  apply sum_congr rfl; intro s _
  simpa only [f,occupancy,mul_assoc] using
    (binary_scatter F (fun a => if P a s < c then (1:ℤ) else 0)
      (fun a => by split_ifs <;> simp))

private theorem sum_occupancy {n : ℕ} (P : Fin n → Fin n ≃ Fin n) (F : Finset (Fin n))
    (c : Fin n) : ∑ s, occupancy P F c s = (F.card : ℤ) * c.val := by
  unfold occupancy
  rw [sum_comm]
  have h (r : Fin n) : (∑ s, if P r s < c then (1:ℤ) else 0) = c.val := by
    rw [Equiv.sum_comp (P r) (fun u => if u < c then (1:ℤ) else 0)]
    have same : (univ.filter (fun x : Fin n => x < c)) = Iio c := by ext x; simp
    simp [same]
  simp_rw [h]
  simp

/-- For any reference count at each cut, the loss from the indicated upper
bound is a sum of nonnegative even integers. The floor of |F| c / n is the
sharp reference for each cut. -/
theorem subset_distance_energy {n : ℕ} (P : Fin n → Fin n ≃ Fin n)
    (F : Finset (Fin n)) (q : Fin n → ℤ) :
    (∑ r ∈ F, ∑ t ∈ F, rowDist (fun a c => (P a).symm c) r t) +
      2*(∑ c, ∑ s, (occupancy P F c s-q c)*(occupancy P F c s-q c-1)) =
      2*∑ c, (((F.card:ℤ)-2*q c-1)*((F.card:ℤ)*c.val)+(n:ℤ)*q c*(q c+1)) := by
  rw [subset_distance_cuts,← mul_add,← sum_add_distrib]
  congr 1
  apply sum_congr rfl; intro c _
  rw [← sum_add_distrib]
  have eq (s : Fin n) :
    occupancy P F c s*((F.card:ℤ)-occupancy P F c s)+
      (occupancy P F c s-q c)*(occupancy P F c s-q c-1) =
      ((F.card:ℤ)-2*q c-1)*occupancy P F c s+q c*(q c+1) := by ring
  simp_rw [eq,sum_add_distrib,← mul_sum,sum_occupancy]
  simp
  ring

end FifthRound

namespace FifthRound

/-- Across any 35-by-35 cut of the rows, the cross-distance sum is exactly a
constant plus twice the squared prefix discrepancy on one side. -/
theorem half70_cross_budget (P : Fin 70 → Fin 70 ≃ Fin 70)
    (latin : ∀ s, Function.Injective (fun r => P r s))
    (F : Finset (Fin 70)) (card : F.card = 35) :
    (∑ r ∈ F, ∑ t ∈ Fᶜ, rowDist (fun a c => (P a).symm c) r t) =
       2001650 + 2 * ∑ c, ∑ s, (occupancy P F c s - (c.val/2:ℕ)) *
         (occupancy P F c s - (c.val/2:ℕ) - 1) := by
  let D := rowDist (fun a c => (P a).symm c)
  have both : (∑ r ∈ F, ∑ t ∈ F, D r t) + (∑ r ∈ F, ∑ t ∈ Fᶜ, D r t) = 4000850 := by
    rw [← sum_add_distrib]
    have h (r : Fin 70) : (∑ t ∈ F, D r t) + (∑ t ∈ Fᶜ, D r t) = 114310 := by
      rw [sum_add_sum_compl]
      have h := fixed_row_total P latin r
      change 3 * (∑ t, D r t) = _ at h
      norm_num at h
      omega
    simp [h,card]
  have eg := subset_distance_energy P F (fun c => ((c.val/2 : ℕ) : ℤ))
  rw [card] at eg
  have num : (∑ c : Fin 70, ((((35:ℕ):ℤ)-2*(c.val/2:ℕ)-1) *
      (((35:ℕ):ℤ)*c.val)+(70:ℤ)*(c.val/2:ℕ)*((c.val/2:ℕ)+1))) = 999600 := by decide +kernel
  norm_num only [Nat.cast_ofNat] at eg num
  rw [num] at eg
  change (∑ r ∈ F, ∑ t ∈ Fᶜ, D r t) = _
  dsimp only [D] at both ⊢
  linarith

/-- Discrepancy forced by the low-distance lower bound across the cut. -/
theorem half70_required_energy (P : Fin 70 → Fin 70 ≃ Fin 70)
    (latin : ∀ s, Function.Injective (fun r => P r s))
    (F : Finset (Fin 70)) (card : F.card = 35)
    (cross : ∀ r ∈ F, ∀ t ∈ Fᶜ, 1656 ≤ rowDist (fun a c => (P a).symm c) r t) :
    13476 ≤ ∑ c, ∑ s, (occupancy P F c s - (c.val/2:ℕ)) *
       (occupancy P F c s - (c.val/2:ℕ) - 1) := by
  let E (c s : Fin 70) : ℤ := (occupancy P F c s - (c.val/2:ℕ)) *
       (occupancy P F c s - (c.val/2:ℕ) - 1)
  have cc : Fᶜ.card = 35 := by simp [Finset.card_compl,card]
  have b := Finset.sum_le_sum (s := F) (fun r hr =>
    Finset.sum_le_sum (s := Fᶜ) (fun t ht => cross r hr t ht))
  rw [half70_cross_budget P latin F card] at b
  simp only [sum_const,card,cc,nsmul_eq_mul] at b
  change _ ≤ 2001650 + 2 * (∑ c, ∑ s, E c s) at b
  have ev (c s : Fin 70) : (2:ℤ) ∣ E c s := by
    let x := occupancy P F c s - (c.val/2:ℕ)
    change (2:ℤ) ∣ x*(x-1)
    by_cases h : 2 ∣ x
    · exact dvd_mul_of_dvd_left h _
    · apply dvd_mul_of_dvd_right
      omega
  have two : (2:ℤ) ∣ ∑ c, ∑ s, E c s :=
    Finset.dvd_sum (fun c _ => Finset.dvd_sum (fun s _ => ev c s))
  change 13476 ≤ ∑ c, ∑ s, E c s
  omega

end FifthRound

namespace FifthRound

/-- Each physical rank can induce its own permutation of the row and symbol classes. -/
theorem free_development {m h : ℕ} [NeZero m] [NeZero h]
    (V : Fin m → Fin m → Fin h → Fin (m*h))
    (byRow : ∀ g, Function.Injective (fun s : Fin m × Fin h => V g s.1 s.2))
    (bySymbol : ∀ j, Function.Injective (fun r : Fin m × Fin h => V r.1 j r.2)) :
    ∃ L : Fin (m*h) → Fin (m*h) → Fin (m*h), IsLatin L ∧
      ∀ (g j : Fin m) (i k : Fin h),
        rowDist L (finProdFinEquiv (g,i)) (finProdFinEquiv (j,k)) =
          ∑ s : Fin m × Fin h, |((V g s.1 s.2).val : ℤ) - (V j s.1 (k-i+s.2)).val| := by
  let e : Fin m × Fin h ≃ Fin (m*h) := finProdFinEquiv
  let U (r s : Fin m × Fin h) := V r.1 s.1 (r.2+s.2)
  have ri (r : Fin m × Fin h) : Function.Injective (U r) := by
    rintro ⟨j,k⟩ ⟨j',k'⟩ he
    have hh := byRow r.1 (a₁ := (j,r.2+k)) (a₂ := (j',r.2+k')) he
    have hj := congrArg Prod.fst hh
    have hk := congrArg Prod.snd hh
    exact Prod.ext hj (add_left_cancel hk)
  have ci (s : Fin m × Fin h) : Function.Injective (fun r => U r s) := by
    rintro ⟨g,i⟩ ⟨g',i'⟩ he
    have hh := bySymbol s.1 (a₁ := (g,i+s.2)) (a₂ := (g',i'+s.2)) he
    have hg := congrArg Prod.fst hh
    have hi := congrArg Prod.snd hh
    exact Prod.ext hg (add_right_cancel hi)
  let P (r : Fin (m*h)) : Fin (m*h) ≃ Fin (m*h) := Equiv.ofBijective
    (fun s => U (e.symm r) (e.symm s))
    (Finite.injective_iff_bijective.mp ((ri _).comp e.symm.injective))
  have hc (s : Fin (m*h)) : Function.Injective (fun r => P r s) :=
    (ci _).comp e.symm.injective
  refine ⟨fun r c => (P r).symm c, ⟨fun r => (P r).symm.bijective, fun c =>
    Finite.injective_iff_bijective.mp ?_⟩, ?_⟩
  · intro r t he
    change (P r).symm c = (P t).symm c at he
    apply hc ((P r).symm c)
    change P r ((P r).symm c) = P t ((P r).symm c)
    rw [Equiv.apply_symm_apply,he,Equiv.apply_symm_apply]
  · intro g j i k
    rw [position_distance,← Equiv.sum_comp e]
    change (∑ s, |((U (e.symm (e (g,i))) (e.symm (e s))).val : ℤ) -
      (U (e.symm (e (j,k))) (e.symm (e s))).val|) = _
    simp only [Equiv.symm_apply_apply,U]
    let shift : Fin m × Fin h ≃ Fin m × Fin h := (Equiv.refl _).prodCongr (Equiv.addLeft i)
    rw [← Equiv.sum_comp shift (fun s : Fin m × Fin h =>
      |((V g s.1 s.2).val : ℤ) - (V j s.1 (k-i+s.2)).val|)]
    apply sum_congr rfl
    intro s _
    change |((V g s.1 (i+s.2)).val : ℤ) - (V j s.1 (k+s.2)).val| =
      |((V g s.1 (i+s.2)).val : ℤ) - (V j s.1 (k-i+(i+s.2))).val|
    rw [show k-i+(i+s.2) = k+s.2 by abel]

end FifthRound

namespace FifthRound

/-- Count each ordered orbit of row pairs once before passing to unordered pairs. -/
theorem developed_imbalance {m h : ℕ} [NeZero h]
    (L : Fin (m*h) → Fin (m*h) → Fin (m*h))
    (d : Fin m → Fin m → Fin h → ℤ)
    (hd : ∀ g j i k, rowDist L (finProdFinEquiv (g,i)) (finProdFinEquiv (j,k)) = d g j (k-i)) :
    imbalance L = (h:ℚ)/6 * ((∑ g, ∑ j, ∑ u,
      if g = j ∧ u = 0 then 0 else |3*d g j u-(m*h:ℕ)*((m*h:ℕ)+1)| : ℤ) : ℚ) := by
  let e : Fin m × Fin h ≃ Fin (m*h) := finProdFinEquiv
  let A (r t : Fin (m*h)) : ℤ := if r=t then 0 else
    |3*rowDist L r t-(m*h:ℕ)*((m*h:ℕ)+1)|
  let V (g j : Fin m) (u : Fin h) : ℤ := if g=j ∧ u=0 then 0 else
    |3*d g j u-(m*h:ℕ)*((m*h:ℕ)+1)|
  have pair (g j : Fin m) (i k : Fin h) : A (e (g,i)) (e (j,k)) = V g j (k-i) := by
    have same : e (g,i)=e (j,k) ↔ g=j ∧ k-i=0 := by
      simp only [Equiv.apply_eq_iff_eq,Prod.mk.injEq,sub_eq_zero]
      exact and_congr_right (fun _ => eq_comm)
    simp only [A,V,same,e,hd]
  have symm (r t : Fin (m*h)) : A r t = A t r := by
    by_cases q : r=t
    · subst t; rfl
    · simp [A,q,Ne.symm q,rowDist_symm L r t]
  have row (g : Fin m) (i : Fin h) : ∑ t, A (e (g,i)) t = ∑ j, ∑ u, V g j u := by
    rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
    apply sum_congr rfl; intro j _
    simp_rw [pair]
    exact Equiv.sum_comp (Equiv.subRight i) (V g j)
  have total : (∑ r, ∑ t, A r t) = (h:ℤ)*(∑ g, ∑ j, ∑ u, V g j u) := by
    rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
    simp [row,Finset.mul_sum]
  let X := ∑ r, ∑ t, if r<t then A r t else 0
  have two := symm_split A symm
  have diag (r : Fin (m*h)) : A r r=0 := by simp [A]
  simp only [total,diag,sum_const_zero,add_zero] at two
  have rat : (h:ℚ)*((∑ g, ∑ j, ∑ u, V g j u : ℤ):ℚ)=2*(X:ℚ) := by
    exact_mod_cast two
  have clean : imbalance L = (1/3:ℚ)*(X:ℚ) := by
    unfold imbalance X
    push_cast
    congr 1
    apply sum_congr rfl; intro r _
    apply sum_congr rfl; intro t _
    split_ifs with ne
    · simp [A,ne.ne]
    · rfl
  change imbalance L = (h:ℚ)/6 * ((∑ g, ∑ j, ∑ u, V g j u : ℤ):ℚ)
  rw [clean]; linarith

end FifthRound

namespace FifthRound
private def fourteen70Block (g j : Fin 5) (k : Fin 14) : Fin 70 :=
  (#[41, 26, 24, 3, 0, 2, 58, 46, 15, 44, 28, 18, 45, 33, 13, 27, 49, 8, 9, 54, 1, 56, 21, 59, 6, 37, 35, 67, 12, 32, 25, 52, 43, 38, 61, 42, 4, 66, 51, 29, 57, 48, 22, 62, 20, 17, 60, 16, 40, 36, 50, 53, 47, 34, 19, 30, 65, 23, 11, 68, 63, 55, 10, 14, 39, 7, 31, 5, 64, 69, 13, 27, 49, 8, 9, 54, 1, 56, 21, 59, 6, 37, 35, 67, 12, 32, 25, 52, 43, 38, 61, 42, 4, 66, 51, 29, 57, 48, 22, 62, 20, 17, 60, 16, 40, 36, 50, 53, 47, 34, 19, 30, 65, 23, 11, 68, 63, 55, 10, 14, 39, 7, 31, 5, 64, 69, 26, 24, 3, 0, 2, 58, 46, 15, 44, 28, 18, 45, 33, 41, 12, 32, 25, 51, 42, 38, 61, 43, 4, 66, 52, 29, 57, 48, 22, 62, 19, 17, 60, 16, 40, 36, 47, 53, 50, 34, 20, 30, 65, 23, 11, 63, 68, 55, 7, 14, 39, 10, 31, 5, 64, 69, 26, 24, 2, 0, 3, 58, 45, 15, 44, 28, 18, 46, 33, 41, 27, 49, 9, 6, 54, 1, 56, 21, 59, 8, 37, 35, 67, 13, 22, 62, 19, 17, 60, 16, 40, 36, 50, 53, 47, 34, 20, 30, 69, 23, 11, 68, 63, 55, 10, 14, 39, 5, 31, 7, 64, 65, 26, 24, 3, 2, 0, 58, 46, 15, 44, 28, 18, 45, 33, 41, 27, 49, 8, 9, 54, 1, 56, 21, 59, 6, 37, 35, 67, 13, 32, 25, 51, 43, 38, 61, 42, 4, 66, 52, 29, 57, 48, 12, 65, 23, 11, 68, 63, 55, 10, 14, 39, 7, 31, 5, 64, 69, 26, 24, 3, 0, 2, 58, 46, 15, 44, 28, 18, 45, 33, 41, 27, 49, 8, 9, 54, 1, 56, 21, 59, 6, 37, 35, 67, 13, 32, 25, 52, 43, 38, 61, 42, 4, 66, 51, 29, 57, 48, 12, 62, 20, 17, 60, 16, 40, 36, 50, 53, 47, 34, 19, 30, 22] : Array (Fin 70))[(5*g.val+j.val)*14+k.val]!

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- A single order-70 Latin square with 14 complete rows. -/
theorem fourteen70_complete : ∃ L : Fin 70 → Fin 70 → Fin 70, IsLatin L ∧
    imbalance L = 16576/3 ∧ ∃ F : Finset (Fin 70), F.card = 14 ∧ ∀ r ∈ F, ∀ t, t ≠ r →
      rowDist L r t ∈ ({1656,1658} : Finset ℤ) := by
  have byRow : ∀ g, Function.Injective (fun s : Fin 5 × Fin 14 => fourteen70Block g s.1 s.2) := by
    unfold fourteen70Block
    decide +kernel
  have bySymbol : ∀ j, Function.Injective (fun r : Fin 5 × Fin 14 => fourteen70Block r.1 j r.2) := by
    unfold fourteen70Block
    decide +kernel
  obtain ⟨L,latin,ds⟩ := free_development fourteen70Block byRow bySymbol
  let keep (g : Fin 5) : Bool := decide (g = 0)
  let e : Fin 5 × Fin 14 ≃ Fin 70 := finProdFinEquiv
  let F := Finset.univ.filter (fun r : Fin 70 => keep (e.symm r).1 = true)
  have cert : ∀ (g j : Fin 5) (u : Fin 14), keep g = true → (j ≠ g ∨ u ≠ 0) →
      (∑ s : Fin 5 × Fin 14, |((fourteen70Block g s.1 s.2).val : ℤ) -
        (fourteen70Block j s.1 (u+s.2)).val|) ∈ ({1656,1658} : Finset ℤ) := by
    unfold keep fourteen70Block
    decide +kernel
  let dist (g j : Fin 5) (u : Fin 14) : ℤ :=
    ∑ s : Fin 5 × Fin 14, |((fourteen70Block g s.1 s.2).val : ℤ) - (fourteen70Block j s.1 (u+s.2)).val|
  have spec := developed_imbalance L dist ds
  have count : (∑ g, ∑ j, ∑ u, if g = j ∧ u = 0 then 0 else
      |3*dist g j u - ((5*14:ℕ):ℤ)*(((5*14:ℕ):ℤ)+1)| : ℤ) = 2368 := by
    unfold dist fourteen70Block
    decide +kernel
  rw [count] at spec
  refine ⟨L,latin,(by convert spec using 1; norm_num),F,?_,?_⟩
  · unfold F keep e
    decide +kernel
  · intro r hr t ht
    obtain ⟨⟨g,i⟩,rfl⟩ := e.surjective r
    obtain ⟨⟨j,k⟩,rfl⟩ := e.surjective t
    have hg : keep g = true := by simpa [F] using hr
    rw [ds]
    apply cert g j (k-i) hg
    by_contra! h
    obtain ⟨rfl,z⟩ := h
    exact ht (by rw [sub_eq_zero.mp z])
end FifthRound

namespace FifthRound

private def bipartiteBlock (g j : Fin 2) (k : Fin 35) : Fin 70 :=
  (#[40, 8, 68, 26, 63, 23, 24, 15, 0, 17, 5, 46, 69, 52, 21, 64, 60, 7, 53, 33, 16, 6, 38, 59, 50, 28, 56, 37, 35, 34, 45, 58, 61, 65, 29, 14, 20, 27, 32, 22, 47, 13, 1, 55, 67, 9, 57, 4, 39, 54, 2, 43, 44, 41, 11, 25, 49, 42, 66, 12, 10, 48, 18, 30, 3, 36, 19, 31, 51, 62, 14, 20, 27, 32, 22, 47, 13, 1, 54, 66, 9, 57, 2, 39, 55, 3, 43, 44, 41, 11, 25, 49, 42, 67, 12, 10, 48, 18, 30, 4, 36, 19, 31, 51, 62, 8, 69, 26, 64, 23, 24, 15, 0, 17, 6, 46, 65, 52, 21, 63, 60, 7, 53, 33, 16, 5, 38, 58, 50, 28, 56, 37, 35, 34, 45, 59, 61, 68, 29, 40] : Array (Fin 70))[(g.val*2+j.val)*35+k.val]!

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- All 1,225 cross pairs meet the window. Within one half the only
exceptions have displacements ±14 and distance 1654. -/
theorem bipartite70 : ∃ L : Fin 70 → Fin 70 → Fin 70, IsLatin L ∧
    ∃ e : Fin 2 × Fin 35 ≃ Fin 70, ∀ i k,
      rowDist L (e (0,i)) (e (1,k)) ∈ ({1656,1658} : Finset ℤ) ∧
      (k≠i → if k-i ∈ ({14,21} : Finset (Fin 35)) then
          rowDist L (e (0,i)) (e (0,k)) = 1654 else
          rowDist L (e (0,i)) (e (0,k)) ∈ ({1656,1658} : Finset ℤ)) := by
  have hr : ∀ g, Function.Injective (fun s : Fin 2 × Fin 35 => bipartiteBlock g s.1 s.2) := by
    unfold bipartiteBlock; decide +kernel
  have hc : ∀ j, Function.Injective (fun r : Fin 2 × Fin 35 => bipartiteBlock r.1 j r.2) := by
    unfold bipartiteBlock; decide +kernel
  obtain ⟨L,lat,ds⟩ := free_development bipartiteBlock hr hc
  let d (j : Fin 2) (u : Fin 35) : ℤ := ∑ s : Fin 2 × Fin 35,
    |((bipartiteBlock 0 s.1 s.2).val : ℤ)-(bipartiteBlock j s.1 (u+s.2)).val|
  have test : ∀ u, d 1 u ∈ ({1656,1658} : Finset ℤ) ∧
      (u≠0 → if u ∈ ({14,21} : Finset (Fin 35)) then d 0 u=1654 else
        d 0 u ∈ ({1656,1658} : Finset ℤ)) := by
    unfold d bipartiteBlock; decide +kernel
  refine ⟨L,lat,finProdFinEquiv,fun i k => ?_⟩
  simp only [ds]
  exact ⟨(test (k-i)).1,fun ne => (test (k-i)).2 (sub_ne_zero.mpr ne)⟩

end FifthRound

namespace FifthRound

/-- Complete prescribed pairwise column-disjoint position permutations to one
Latin square; distances between these rows keep exactly their prescribed values. -/
theorem complete_rectangle {p k : ℕ} (V : Fin p → Equiv.Perm (Fin (p+k)))
    (distinct : ∀ s, Function.Injective (fun i => V i s)) :
    ∃ L : Fin (p+k) → Fin (p+k) → Fin (p+k), IsLatin L ∧
      ∀ i j, rowDist L (finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin k))
        (finSumFinEquiv (Sum.inl j : Fin p ⊕ Fin k)) =
        ∑ s, |((V i s).val : ℤ)-(V j s).val| := by
  classical
  let N (s : Fin (p+k)) : Finset (Fin (p+k)) := (univ.image (fun i => V i s))ᶜ
  have inv (c : Fin (p+k)) : Function.Injective (fun i => (V i).symm c) := by
    intro i j h
    change (V i).symm c = (V j).symm c at h
    apply distinct ((V i).symm c)
    change V i ((V i).symm c) = V j ((V i).symm c)
    rw [Equiv.apply_symm_apply,h,Equiv.apply_symm_apply]
  have first (s) : (N s).card = k := by
    simp [N,card_compl,card_image_of_injective _ (distinct s)]
  have second (c) : (univ.filter (fun s => c ∈ N s)).card = k := by
    have eq : univ.filter (fun s => c ∈ N s) = (univ.image (fun i => (V i).symm c))ᶜ := by
      ext s
      simp only [mem_filter,mem_univ,true_and,N,mem_compl,mem_image]
      have z (i : Fin p) : V i s = c ↔ (V i).symm c = s := by
        constructor
        · intro h; rw [← h,Equiv.symm_apply_apply]
        · intro h; rw [← h,Equiv.apply_symm_apply]
      exact not_congr (exists_congr z)
    rw [eq]
    simp [card_compl,card_image_of_injective _ (inv c)]
  obtain ⟨Q,qi,cover⟩ := ThirdRound.regular_factors k N first second
  have disjoint (s) (a : Fin p) (b : Fin k) : V a s ≠ Q b s := by
    have h := (cover s (Q b s)).mpr ⟨b,rfl⟩
    simp only [N,mem_compl,mem_image,mem_univ,true_and,not_exists] at h
    exact h a
  let T : Fin p ⊕ Fin k → Equiv.Perm (Fin (p+k)) := Sum.elim V Q
  have ti (s) : Function.Injective (fun i => T i s) := by
    rintro (a|a) (b|b) he
    · exact congrArg Sum.inl (distinct s he)
    · exact (disjoint s a b he).elim
    · exact (disjoint s b a he.symm).elim
    · exact congrArg Sum.inr (qi s he)
  let e : Fin p ⊕ Fin k ≃ Fin (p+k) := finSumFinEquiv
  let P (r : Fin (p+k)) := T (e.symm r)
  have hc (s) : Function.Injective (fun r => P r s) := (ti s).comp e.symm.injective
  refine ⟨fun r c => (P r).symm c,⟨fun r => (P r).symm.bijective,fun c =>
    Finite.injective_iff_bijective.mp ?_⟩,?_⟩
  · intro r t he
    change (P r).symm c = (P t).symm c at he
    apply hc ((P r).symm c)
    change P r ((P r).symm c) = P t ((P r).symm c)
    rw [Equiv.apply_symm_apply,he,Equiv.apply_symm_apply]
  · intro i j
    rw [position_distance]
    simp [P,T,e]

end FifthRound

namespace Twofold

/-- Two occurrences of a coarse rank are given opposite labels. -/
private theorem orient_pair_fibers {ι α : Type*} [LinearOrder ι]
    (f : ι → α) (thin : ∀ x y z, f x = f y → f y = f z → x = y ∨ x = z ∨ y = z) :
    ∃ c : ι → Fin 2, ∀ x y, f x = f y → c x = c y → x = y := by
  classical
  let c (x : ι) : Fin 2 := if ∃ z, z < x ∧ f z = f x then 1 else 0
  have move {x y : ι} (h : x < y) (hf : f x = f y) : c x ≠ c y := by
    have hy : ∃ z, z < y ∧ f z = f y := ⟨x,h,hf⟩
    have hx : ¬ ∃ z, z < x ∧ f z = f x := by
      rintro ⟨z,hz,hf'⟩
      rcases thin z x y hf' hf with e|e|e
      · exact hz.ne e
      · exact (hz.trans h).ne e
      · exact h.ne e
    simp [c,hx,hy]
  refine ⟨c,fun x y hf hc => ?_⟩
  rcases lt_trichotomy x y with h|h|h
  · exact (move h hf hc).elim
  · exact h
  · exact (move h hf.symm hc.symm).elim

private theorem adjacent_pair_sum (u v : ℕ) (i j : Fin 2) (h : u = v → i ≠ j) :
    (∑ b : Fin 2, |(2*(u:ℤ)+((i+b).val:ℤ)) - (2*(v:ℤ)+((j+b).val:ℤ))|) =
      4*|(u:ℤ) - v| + (if u=v then 2 else 0) := by
  rcases lt_trichotomy u v with hv|hv|hv <;> fin_cases i <;> fin_cases j <;>
    simp_all [Fin.sum_univ_two] <;> simp only [abs_eq_max_neg] <;> omega

/-- Double a list of coarse permutations with fibers of size at most two into
one Latin square. Its distances depend only on footrule and agreement count
of the coarse rows, regardless of the binary orientations. -/
theorem lift {m : ℕ} (p : Fin (m*2) → Fin m ≃ Fin m)
    (thin : ∀ j r t u, p r j = p t j → p t j = p u j → r = t ∨ r = u ∨ t = u) :
    ∃ L : Fin (m*2) → Fin (m*2) → Fin (m*2), IsLatin L ∧ ∀ r t, r ≠ t →
      rowDist L r t = 4*(∑ j, |((p r j).val : ℤ) - (p t j).val|) +
        2*(∑ j, if p r j = p t j then (1:ℤ) else 0) := by
  classical
  choose c hc using fun j => orient_pair_fibers (fun r => p r j) (thin j)
  let E : Fin m × Fin 2 ≃ Fin (m*2) := finProdFinEquiv
  let U (r : Fin (m*2)) (s : Fin m × Fin 2) : Fin m × Fin 2 := (p r s.1, c s.1 r + s.2)
  have ri (r : Fin (m*2)) : Function.Injective (U r) := by
    rintro ⟨j,b⟩ ⟨k,d⟩ he
    have ej : j=k := (p r).injective (congrArg Prod.fst he)
    subst k
    exact Prod.ext rfl (add_left_cancel (show c j r+b = c j r+d from congrArg Prod.snd he))
  let P (r : Fin (m*2)) : Fin (m*2) ≃ Fin (m*2) :=
    E.symm |>.trans ((Equiv.ofBijective (U r) (Finite.injective_iff_bijective.mp (ri r))).trans E)
  have ci (s : Fin (m*2)) : Function.Injective (fun r => P r s) := by
    intro r t he
    have eq : U r (E.symm s) = U t (E.symm s) := E.injective he
    apply hc (E.symm s).1 r t (congrArg Prod.fst eq)
    exact add_right_cancel (show c (E.symm s).1 r + (E.symm s).2 =
      c (E.symm s).1 t + (E.symm s).2 from congrArg Prod.snd eq)
  refine ⟨fun r k => (P r).symm k, ⟨fun r => (P r).symm.bijective, fun k =>
    Finite.injective_iff_bijective.mp ?_⟩, ?_⟩
  · intro r t he
    change (P r).symm k = (P t).symm k at he
    apply ci ((P r).symm k)
    change P r ((P r).symm k) = P t ((P r).symm k)
    rw [Equiv.apply_symm_apply,he,Equiv.apply_symm_apply]
  · intro r t hrt
    rw [position_distance,← Equiv.sum_comp E]
    change (∑ s, |((E (U r (E.symm (E s)))).val : ℤ) -
                       (E (U t (E.symm (E s)))).val|) = _
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have neq (h : (p r j).val = (p t j).val) : c j r ≠ c j t :=
      fun h' => hrt (hc j r t (Fin.ext h) h')
    have sum := adjacent_pair_sum (p r j).val (p t j).val (c j r) (c j t) neq
    convert sum using 1
    · apply Finset.sum_congr rfl
      intro b _
      change |((↑((c j r + b).val + 2 * (p r j).val) : ℤ) -
               ↑((c j t + b).val + 2 * (p t j).val))| = _
      push_cast
      congr 1
      ring
    · by_cases eq : p r j = p t j
      · simp [eq]
      · simp [eq,show (p r j).val ≠ (p t j).val from fun h => eq (Fin.ext h)]

end Twofold

namespace HamiltonCycle

/-- A permutation of positions `0,…,k` with endpoints `0,k` and closed-tour length `2*s`. -/
private def Route (k s : ℕ) : Prop :=
  ∃ p : ℕ → ℕ,
    (∀ i ∈ range (k+1), p i ≤ k) ∧
    (∀ i ∈ range (k+1), ∀ j ∈ range (k+1), p i = p j → i = j) ∧
    p 0 = 0 ∧ p k = k ∧
    (∑ i ∈ range k, |(p (i+1) : ℤ) - p i|) + k = 2*s

/-- Adding the two outside ranks can extend or reverse the orientation of the interior tour. -/
theorem extend {k s : ℕ} (h : Route k s) (b : Bool) :
    Route (k+2) (s + if b then k+2 else 2) := by
  obtain ⟨p, hb, hi, h0, hk, hs⟩ := h
  let v (i : ℕ) := if b then k + 1 - p i else p i + 1
  let q (i : ℕ) := if i=0 then 0 else if i=k+2 then k+2 else v (i-1)
  have pbd (i : ℕ) (u : i ≤ k) := hb i (mem_range.mpr (by omega : i < k+1))
  have vbd (i : ℕ) (u : i ≤ k) : 0 < v i ∧ v i ≤ k+1 := by
    have := pbd i u
    cases b <;> simp [v] <;> omega
  have v_inj (i j : ℕ) (u : i ≤ k) (v' : j ≤ k) (eq : v i = v j) : i = j := by
    apply hi i (mem_range.mpr (by omega)) j (mem_range.mpr (by omega))
    have := pbd i u
    have := pbd j v'
    cases b <;> simp [v] at eq <;> omega
  have q0 : q 0 = 0 := by simp [q]
  have qend : q (k+2) = k+2 := by simp [q]
  have qmid (i : ℕ) (u : i ≤ k) : q (i+1) = v i := by
    have : i+1 ≠ k+2 := by omega
    simp only [q, Nat.add_one_ne_zero, if_false, if_neg this, Nat.add_sub_cancel]
  refine ⟨q, ?_, ?_, q0, qend, ?_⟩
  · intro i mi
    have u := mem_range.mp mi
    rcases i with _|i
    · simp [q0]
    · by_cases eq : i+1 = k+2
      · rw [eq, qend]
      · rw [qmid i (by omega)]
        have := vbd i (by omega)
        omega
  · intro i mi j mj eq
    have u := mem_range.mp mi
    have v' := mem_range.mp mj
    rcases i with _|i <;> rcases j with _|j
    · rfl
    · by_cases a : j+1 = k+2
      · rw [a, qend, q0] at eq; omega
      · rw [q0,qmid j (by omega)] at eq
        have := vbd j (by omega); omega
    · by_cases a : i+1 = k+2
      · rw [a, qend, q0] at eq; omega
      · rw [q0,qmid i (by omega)] at eq
        have := vbd i (by omega); omega
    · by_cases a : i+1 = k+2 <;> by_cases c : j+1 = k+2
      · omega
      · rw [a,qend,qmid j (by omega)] at eq
        have := vbd j (by omega); omega
      · rw [c,qend,qmid i (by omega)] at eq
        have := vbd i (by omega); omega
      · rw [qmid i (by omega),qmid j (by omega)] at eq
        exact congrArg Nat.succ (v_inj i j (by omega) (by omega) eq)
  · have middle : ∑ i ∈ range k, |(q (i+1+1) : ℤ) - q (i+1)| =
                    ∑ i ∈ range k, |(p (i+1) : ℤ) - p i| := by
      apply sum_congr rfl
      intro i mi
      have u := mem_range.mp mi
      rw [qmid (i+1) (by omega), qmid i (by omega)]
      have bound₁ := pbd i (by omega)
      have bound₂ := pbd (i+1) (by omega)
      cases b
      · simp [v]
      · simp only [v, if_true, Nat.cast_sub (show p i ≤ k+1 by omega),
          Nat.cast_sub (show p (i+1) ≤ k+1 by omega)]
        rw [show (↑(k+1) - (p (i+1) : ℤ)) - (↑(k+1) - (p i : ℤ)) =
              (p i : ℤ) - p (i+1) by ring, abs_sub_comm]
    rw [sum_range_succ, sum_range_succ', middle, q0, qend, qmid 0 (by omega), qmid k (by omega)]
    have vl := vbd k (le_refl k)
    rw [Nat.cast_zero, sub_zero, abs_of_nonneg (Int.natCast_nonneg _),
        abs_of_nonneg (show 0 ≤ (↑(k+2) : ℤ) - v k by omega)]
    cases b <;> simp [v, h0, hk] <;> omega

private theorem small {k s : ℕ} (hk : k ≤ 6) (lo : k ≤ s) (hi : 4*s ≤ (k+1)^2) : Route k s := by
  interval_cases k
  · have u : s ≤ 0 := by norm_num at hi; omega
    interval_cases s
    · exact ⟨fun i => [0].getD i 0, by decide +kernel⟩
  · have u : s ≤ 1 := by norm_num at hi; omega
    interval_cases s
    · exact ⟨fun i => [0,1].getD i 0, by decide +kernel⟩
  · have u : s ≤ 2 := by norm_num at hi; omega
    interval_cases s
    · exact ⟨fun i => [0,1,2].getD i 0, by decide +kernel⟩
  · have u : s ≤ 4 := by norm_num at hi; omega
    interval_cases s
    · exact ⟨fun i => [0,1,2,3].getD i 0, by decide +kernel⟩
    · exact ⟨fun i => [0,2,1,3].getD i 0, by decide +kernel⟩
  · have u : s ≤ 6 := by norm_num at hi; omega
    interval_cases s
    · exact ⟨fun i => [0,1,2,3,4].getD i 0, by decide +kernel⟩
    · exact ⟨fun i => [0,1,3,2,4].getD i 0, by decide +kernel⟩
    · exact ⟨fun i => [0,2,3,1,4].getD i 0, by decide +kernel⟩
  · have u : s ≤ 9 := by norm_num at hi; omega
    interval_cases s
    · exact ⟨fun i => [0,1,2,3,4,5].getD i 0, by decide +kernel⟩
    · exact ⟨fun i => [0,1,2,4,3,5].getD i 0, by decide +kernel⟩
    · exact ⟨fun i => [0,1,3,4,2,5].getD i 0, by decide +kernel⟩
    · exact ⟨fun i => [0,2,3,4,1,5].getD i 0, by decide +kernel⟩
    · exact ⟨fun i => [0,3,1,4,2,5].getD i 0, by decide +kernel⟩
  · have u : s ≤ 12 := by norm_num at hi; omega
    interval_cases s
    · exact ⟨fun i => [0,1,2,3,4,5,6].getD i 0, by decide +kernel⟩
    · exact ⟨fun i => [0,1,2,3,5,4,6].getD i 0, by decide +kernel⟩
    · exact ⟨fun i => [0,1,2,4,5,3,6].getD i 0, by decide +kernel⟩
    · exact ⟨fun i => [0,1,3,4,5,2,6].getD i 0, by decide +kernel⟩
    · exact ⟨fun i => [0,1,4,2,5,3,6].getD i 0, by decide +kernel⟩
    · exact ⟨fun i => [0,2,4,1,5,3,6].getD i 0, by decide +kernel⟩
    · exact ⟨fun i => [0,3,4,1,5,2,6].getD i 0, by decide +kernel⟩

/-- Every even length between the minimum and maximum is attained by a cycle
through the consecutive integer ranks. -/
theorem all_lengths {k s : ℕ} (lo : k ≤ s) (hi : 4*s ≤ (k+1)^2) : Route k s := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    by_cases sm : k ≤ 6
    · exact small sm lo hi
    let a := k-2
    have e : k = a+2 := by dsimp [a]; omega
    have ha : 5 ≤ a := by omega
    have al : a < k := by omega
    by_cases u : 4*(s-2) ≤ (a+1)^2
    · have h' := extend (ih a al (s := s-2) (by omega) u) false
      have ds : s-2+2=s := by omega
      rw [e]; simpa [ds] using h'
    · have q : 8*a ≤ (a+1)^2+4 := by
        obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le ha
        rw [hz]; ring_nf; omega
      have v : a ≤ s-(a+2) := by omega
      have eqs : s-(a+2)+(a+2)=s := by omega
      have ub : 4*(s-(a+2)) ≤ (a+1)^2 := by rw [e] at hi; nlinarith
      have h' := extend (ih a al v ub) true
      rw [e]; simpa [eqs] using h'

/-- Each row displacement by one in this single cyclic Latin square is realized by
the same physical tour. -/
theorem square {k s : ℕ} (h : Route k s) :
    ∃ L : Fin (k+1) → Fin (k+1) → Fin (k+1), IsLatin L ∧
      ∀ r, rowDist L r (r+1) = 2*s := by
  obtain ⟨p,hb,hi,h0,hk,hs⟩ := h
  let f (x : Fin (k+1)) : Fin (k+1) := ⟨p x, Nat.lt_succ_of_le (hb x (mem_range.mpr x.isLt))⟩
  have inj : Function.Injective f := by
    intro x y he
    exact Fin.ext (hi x (mem_range.mpr x.isLt) y (mem_range.mpr y.isLt)
      (congrArg Fin.val he))
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨fun r c => e.symm c - r, ⟨fun r => (Equiv.subRight r).bijective.comp e.symm.bijective,
    fun c => (Equiv.subLeft (e.symm c)).bijective⟩, ?_⟩
  intro r
  rw [rowDist_cyclic, add_sub_cancel_left, Fin.sum_univ_castSucc]
  change (∑ i : Fin k, |(p (i.castSucc).val : ℤ) - p (i.castSucc+1).val|) +
    |(p (Fin.last k).val : ℤ) - p (Fin.last k+1).val| = _
  have mid (i : Fin k) : (i.castSucc+1).val = (i:ℕ)+1 :=
    Fin.val_add_one_of_lt (by exact i.isLt)
  simp_rw [mid]
  simp only [Fin.val_castSucc, Fin.last_add_one, Fin.val_last, Fin.val_zero, hk, h0,
    Nat.cast_zero, sub_zero, abs_of_nonneg (Int.natCast_nonneg k)]
  rw [Fin.sum_univ_eq_sum_range (fun i => |(p i : ℤ) - p (i+1)|) k]
  simpa only [abs_sub_comm] using hs

/-- At every admissible order at least four, either endpoint of the optimum
distance window can be prescribed simultaneously around a Hamilton cycle of rows.
At order one the same conclusion holds for the lower endpoint. -/
theorem admissible {n : ℕ} [NeZero n] (hn : n % 3 = 1) (b : Fin 2)
    (hb : b.val = 0 ∨ 4 ≤ n) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧
      ∀ r, rowDist L r (r+1) = ((n:ℤ)-1)*(n+2)/3 + 2*b.val := by
  obtain ⟨u, ne⟩ : ∃ u : ℕ, n = 3*u+1 := ⟨n/3, by omega⟩
  subst n
  let n := 3*u+1
  have ne : n=3*u+1 := rfl
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self u
  have bd := b.isLt
  have lo : 3*u ≤ 3*t+b.val := by
    cases u with
    | zero => omega
    | succ w => nlinarith [Nat.zero_le (w*w)]
  have hi : 4*(3*t+b.val) ≤ (3*u+1)^2 := by
    by_cases uu : u=0
    · have : b.val=0 := by omega
      simp [uu] at ht ⊢; omega
    · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show 1 ≤ u by omega)
      rw [hz] at ht ⊢
      nlinarith [Nat.zero_le (z*z)]
  have he : ((n:ℤ)-1)*(n+2) = 18*t := by
    have e : (n:ℤ) = 3*(u:ℤ)+1 := by exact_mod_cast ne
    have f : (u:ℤ)*(u+1) = t+t := by exact_mod_cast ht
    rw [e]; nlinarith
  have span : ∃ L : Fin (3*u+1) → Fin (3*u+1) → Fin (3*u+1), IsLatin L ∧
      ∀ r, rowDist L r (r+1) = 2*(3*t+b.val:ℕ) := by
    obtain ⟨L,lat,d⟩ := square (all_lengths lo hi)
    exact ⟨L,lat, by simpa using d⟩
  obtain ⟨L,lat,d⟩ := span
  refine ⟨L,lat,fun r => ?_⟩
  rw [d, he]
  push_cast
  omega
end HamiltonCycle

namespace TwoShifts

private def segment (p : ℤ → ℤ) (a d : ℤ) (len : ℕ) : ℤ :=
  ∑ j ∈ range len, |p (a+j+d)-p (a+j)|

private theorem segment_add (p : ℤ → ℤ) (a d : ℤ) (n m : ℕ) :
    segment p a d (n+m) = segment p a d n + segment p (a+n) d m := by
  simp only [segment, sum_range_add, Nat.cast_add]
  simp only [add_assoc]

private def first (k : ℕ) (p : ℤ → ℤ) := segment p 0 1 (k+1) + |p (k+1)-p 0|
private def second (k : ℕ) (p : ℤ → ℤ) :=
  segment p 0 2 k + |p k-p 0| + |p (k+1)-p 1|

private def wrap (k : ℤ) (p : ℤ → ℤ) (i : ℤ) : ℤ :=
  if i<6 then
    if i=0 then k+13 else if i=1 then 3 else if i=2 then 4
    else if i=3 then k+10 else if i=4 then 0 else 1
  else if i<k+8 then p (i-6)+6
  else if i=k+8 then k+8 else if i=k+9 then k+9 else if i=k+10 then 5
    else if i=k+11 then k+11 else if i=k+12 then k+12 else 2

private theorem mid {k : ℕ} (p : ℤ → ℤ) {d len : ℕ} (hd : len+d=k+2) :
    segment (wrap k p) 6 d len = segment p 0 d len := by
  apply sum_congr rfl
  intro i hi
  have bi := mem_range.mp hi
  have hu : (6:ℤ)+i+d < k+8 := by omega
  have hv : (6:ℤ)+i < k+8 := by omega
  have l₁ : ¬ (6:ℤ)+i+d < 6 := by omega
  have l₂ : ¬ (6:ℤ)+i < 6 := by omega
  simp only [wrap,if_neg l₁,if_neg l₂,if_pos hu,if_pos hv,
    show (6:ℤ)+i+d-6=(i:ℤ)+d by omega, show (6:ℤ)+i-6=i by omega,
    add_sub_add_right_eq_sub, zero_add]

private theorem seg_six (p : ℤ → ℤ) (a d : ℤ) :
    segment p a d 6 = |p (a+0+d)-p (a+0)| + |p (a+1+d)-p (a+1)| + |p (a+2+d)-p (a+2)| + |p (a+3+d)-p (a+3)| + |p (a+4+d)-p (a+4)| + |p (a+5+d)-p (a+5)| := by
  norm_num [segment, sum_range_succ]

set_option maxHeartbeats 1500000 in
/-- Wrapping by six ranks at either end preserves both distance errors. -/
private theorem add_dist {k : ℕ} (hk : 4 ≤ k) (p : ℤ → ℤ)
    (p0 : p 0 = k+1) (p1 : p 1 = 3) (pz : p k = k) (ps : p (k+1) = 2) :
    first (k+12) (wrap k p) = first k p + (8*(k:ℤ)+68) ∧
    second (k+12) (wrap k p) = second k p + (8*(k:ℤ)+68) := by
  have u₁ := mid (k:=k) p (d:=1) (len:=k+1) (by omega)
  have u₂ := mid (k:=k) p (d:=2) (len:=k) (by omega)
  norm_num at u₁ u₂
  have v₁ : segment (wrap k p) 0 1 (k+12+1) =
      segment (wrap k p) 0 1 6 + segment p 0 1 (k+1) +
        segment (wrap k p) ((k:ℤ)+7) 1 6 := by
    conv_lhs => rw [show k+12+1 = (6+(k+1))+6 by omega, segment_add, segment_add]
    simp only [Nat.cast_add, Nat.cast_ofNat, zero_add]
    rw [u₁]; congr 2; ring
  have v₂ : segment (wrap k p) 0 2 (k+12) =
      segment (wrap k p) 0 2 6 + segment p 0 2 k +
        segment (wrap k p) ((k:ℤ)+6) 2 6 := by
    conv_lhs => rw [show k+12 = (6+k)+6 by omega, segment_add, segment_add]
    simp only [Nat.cast_add, Nat.cast_ofNat, zero_add]
    rw [u₂]; congr 2; ring
  have H0 : wrap k p (0) = (k:ℤ)+13 := by
    simp (disch := omega) [wrap] <;> try omega
  have H1 : wrap k p (1) = 3 := by
    simp (disch := omega) [wrap] <;> try omega
  have H2 : wrap k p (2) = 4 := by
    simp (disch := omega) [wrap] <;> try omega
  have H3 : wrap k p (3) = (k:ℤ)+10 := by
    simp (disch := omega) [wrap] <;> try omega
  have H4 : wrap k p (4) = 0 := by
    simp (disch := omega) [wrap] <;> try omega
  have H5 : wrap k p (5) = 1 := by
    simp (disch := omega) [wrap] <;> try omega
  have H6 : wrap k p (6) = (k:ℤ)+7 := by
    simp (disch := omega) [wrap] <;> try omega
  have H7 : wrap k p (7) = 9 := by
    simp (disch := omega) [wrap] <;> try omega
  have H8 : wrap k p ((k:ℤ)+6) = (k:ℤ)+6 := by
    simp (disch := omega) [wrap] <;> try omega
  have H9 : wrap k p ((k:ℤ)+7) = 8 := by
    rw [wrap,if_neg (by omega),if_pos (by omega), show (k:ℤ)+7-6=k+1 by omega,ps]
    norm_num
  have H10 : wrap k p ((k:ℤ)+8) = (k:ℤ)+8 := by
    simp (disch := omega) [wrap] <;> try omega
  have H11 : wrap k p ((k:ℤ)+9) = (k:ℤ)+9 := by
    simp (disch := omega) [wrap] <;> try omega
  have H12 : wrap k p ((k:ℤ)+10) = 5 := by
    simp (disch := omega) [wrap] <;> try omega
  have H13 : wrap k p ((k:ℤ)+11) = (k:ℤ)+11 := by
    simp (disch := omega) [wrap] <;> try omega
  have H14 : wrap k p ((k:ℤ)+12) = (k:ℤ)+12 := by
    simp (disch := omega) [wrap] <;> try omega
  have H15 : wrap k p ((k:ℤ)+13) = 2 := by
    simp (disch := omega) [wrap] <;> try omega
  ring_nf at p0 ps H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
  constructor <;> simp only [first,second,v₁,v₂,seg_six,Nat.cast_add,Nat.cast_ofNat]
  all_goals
    ring_nf
    simp only [p0,p1,pz,ps,H0,H1,H2,H3,H4,H5,H6,H7,H8,H9,H10,H11,H12,H13,H14,H15]
    try simp (disch := omega) only [abs_of_nonneg, abs_of_nonpos]
    try omega
private def invwrap (k : ℤ) (u : ℤ → ℤ) (y : ℤ) : ℤ :=
  if y<6 then
    if y=0 then 4 else if y=1 then 5 else if y=2 then k+13
    else if y=3 then 1 else if y=4 then 2 else k+10
  else if y<k+8 then u (y-6)+6
  else if y=k+10 then 3 else if y=k+13 then 0 else y

private def Ranks (k : ℕ) (p u : ℤ → ℤ) : Prop :=
  ∀ i ∈ range (k+2), 0 ≤ p i ∧ p i < k+2 ∧ u (p i)=i

private theorem wrap_ranks {k : ℕ} (hk : 4 ≤ k) {p u : ℤ → ℤ} (h : Ranks k p u) :
    Ranks (k+12) (wrap k p) (invwrap k u) := by
  intro i mi
  have bi := mem_range.mp mi
  have bk : (4:ℤ) ≤ k := by omega
  by_cases a : i<6
  · interval_cases i <;> norm_num [wrap,invwrap] <;> omega
  by_cases b : i<k+8
  · have ri := h (i-6) (mem_range.mpr (by omega))
    have co : ((i-6:ℕ):ℤ)=(i:ℤ)-6 := by omega
    rw [co] at ri
    have d : wrap k p i = p ((i:ℤ)-6)+6 := by
      rw [wrap,if_neg (by omega),if_pos (by omega)]
    rw [d]
    simp only [invwrap, if_neg (show ¬ p ((i:ℤ)-6)+6<6 by omega),
      if_pos (show p ((i:ℤ)-6)+6<k+8 by omega), add_sub_cancel_right]
    omega
  have cases : i=k+8 ∨ i=k+9 ∨ i=k+10 ∨ i=k+11 ∨ i=k+12 ∨ i=k+13 := by omega
  rcases cases with a|a|a|a|a|a <;> subst i <;> push_cast <;>
    simp (disch := omega) [wrap,invwrap] <;> omega

private def Frame (k : ℕ) : Prop :=
  ∃ (p u : ℤ → ℤ), Ranks k p u ∧ p 0=k+1 ∧ p 1=3 ∧ p k=k ∧ p (k+1)=2 ∧
    3*first k p=((k:ℤ)+1)*(k+4) ∧ 3*second k p=((k:ℤ)+1)*(k+4)

private theorem next {k : ℕ} (hk : 4 ≤ k) (h : Frame k) : Frame (k+12) := by
  obtain ⟨p,u,hr,p0,p1,pz,ps,d1,d2⟩ := h
  obtain ⟨a,b⟩ := add_dist hk p p0 p1 pz ps
  refine ⟨wrap k p,invwrap k u, wrap_ranks hk hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [wrap]; omega
  · simp [wrap]
  · push_cast; simp (disch := omega) [wrap] <;> omega
  · push_cast; simp (disch := omega) [wrap] <;> omega
  · rw [a]; push_cast; nlinarith
  · rw [b]; push_cast; nlinarith

private def fromList (v : List ℤ) (i : ℤ) := v.getD i.toNat 0
private def inverseList (v : List ℤ) (i : ℤ) : ℤ := v.idxOf i

private theorem small_frame {k : ℕ} (hk : 8 ≤ k) (ub : k ≤ 19) (ad : (k+2)%3=1) :
    Frame k := by
  have h : k=8 ∨ k=11 ∨ k=14 ∨ k=17 := by omega
  rcases h with h|h|h|h <;> subst k
  · let v : List ℤ := [9,3,0,1,6,7,4,5,8,2]
    exact ⟨fromList v,inverseList v, by unfold Ranks; decide +kernel⟩
  · let v : List ℤ := [12,3,6,0,1,8,10,4,5,7,9,11,2]
    exact ⟨fromList v,inverseList v, by unfold Ranks; decide +kernel⟩
  · let v : List ℤ := [15,3,6,7,12,11,1,9,8,4,5,0,10,13,14,2]
    exact ⟨fromList v,inverseList v, by unfold Ranks; decide +kernel⟩
  · let v : List ℤ := [18,3,0,1,8,9,11,16,5,14,12,6,10,15,7,4,13,17,2]
    exact ⟨fromList v,inverseList v, by unfold Ranks; decide +kernel⟩

private theorem frames {k : ℕ} (hk : 8 ≤ k) (ad : (k+2)%3=1) : Frame k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k≤19
    · exact small_frame hk small ad
    let j := k-12
    have eq : k=j+12 := by dsimp [j]; omega
    have lower : 8 ≤ j := by omega
    have jmod : (j+2)%3=1 := by omega
    exact eq ▸ next (by omega : 4 ≤ j) (ih j (by omega) lower jmod)
private theorem scores {k : ℕ} (hk : 3 ≤ k) (p : ℤ → ℤ) :
    (∑ i ∈ range (k+2), |p ((i+1)%(k+2):ℕ)-p i|) = first k p ∧
    (∑ i ∈ range (k+2), |p ((i+2)%(k+2):ℕ)-p i|) = second k p := by
  constructor
  · rw [sum_range_succ]
    have eq : ∑ i ∈ range (k+1), |p ((i+1)%(k+2):ℕ)-p i| = segment p 0 1 (k+1) := by
      apply sum_congr rfl
      intro i mi
      rw [Nat.mod_eq_of_lt (by have := mem_range.mp mi; omega)]
      simp
    rw [eq]
    simp [first, abs_sub_comm]
  · rw [sum_range_succ,sum_range_succ]
    have eq : ∑ i ∈ range k, |p ((i+2)%(k+2):ℕ)-p i| = segment p 0 2 k := by
      apply sum_congr rfl
      intro i mi
      rw [Nat.mod_eq_of_lt (by have := mem_range.mp mi; omega)]
      simp
    rw [eq]
    have mod1 : (k+1+2)%(k+2) = 1 := by
      rw [show k+1+2=(k+2)+1 by omega, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    simp [second, mod1, abs_sub_comm]

private theorem square {k : ℕ} (hk : 3 ≤ k) {p u : ℤ → ℤ}
    (hr : Ranks k p u) (d₁ : 3*first k p=((k:ℤ)+1)*(k+4))
    (d₂ : 3*second k p=((k:ℤ)+1)*(k+4)) :
    ∃ L : Fin (k+2) → Fin (k+2) → Fin (k+2), IsLatin L ∧ ∀ r,
      rowDist L r (r+1) = ((k:ℤ)+1)*(k+4)/3 ∧
      rowDist L r (r+2) = ((k:ℤ)+1)*(k+4)/3 := by
  have ranked (x : Fin (k+2)) := hr x (mem_range.mpr x.isLt)
  let f (x : Fin (k+2)) : Fin (k+2) := ⟨(p x.val).toNat, by have := ranked x; omega⟩
  have inj : Function.Injective f := by
    intro x y he
    have ax := ranked x
    have ay := ranked y
    have eq := congrArg Fin.val he
    change (p x.val).toNat = (p y.val).toNat at eq
    have q : p x.val=p y.val := by omega
    exact Fin.ext (by have := congrArg u q; omega)
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have he (x : Fin (k+2)) : ((e x).val:ℤ)=p x.val :=
    Int.toNat_of_nonneg (ranked x).1
  let L (r c : Fin (k+2)) := e.symm c - r
  have dist (r : Fin (k+2)) (d : ℕ) (hd : d<k+2) :
      rowDist L r (r+(⟨d,hd⟩ : Fin (k+2))) = ∑ i ∈ range (k+2), |p ((i+d)%(k+2):ℕ)-p i| := by
    rw [show rowDist L r (r+(⟨d,hd⟩ : Fin (k+2))) = _ from rowDist_cyclic e r (r+(⟨d,hd⟩ : Fin (k+2))), add_sub_cancel_left,
      ← Fin.sum_univ_eq_sum_range (fun i => |p ((i+d)%(k+2):ℕ)-p i|) (k+2)]
    apply sum_congr rfl
    intro x _
    rw [he,he,abs_sub_comm]
    have val : (x+(⟨d,hd⟩ : Fin (k+2))).val = (x.val+d)%(k+2) := by
      rfl
    rw [val]
  refine ⟨L, ⟨fun r => (Equiv.subRight r).bijective.comp e.symm.bijective,
    fun c => (Equiv.subLeft (e.symm c)).bijective⟩, ?_⟩
  intro r
  obtain ⟨a,b⟩ := scores hk p
  have h₁ := (dist r 1 (by omega)).trans a
  have h₂ := (dist r 2 (by omega)).trans b
  have one : (⟨1,by omega⟩ : Fin (k+2))=1 := by
    apply Fin.ext; change 1 = 1%(k+2); exact (Nat.mod_eq_of_lt (by omega)).symm
  have two : (⟨2,by omega⟩ : Fin (k+2))=2 := by
    apply Fin.ext; change 2 = 2%(k+2); exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [one] at h₁
  rw [two] at h₂
  omega

/-- All four row displacements `±1,±2` lie at the lower endpoint in one
cyclic Latin square at each admissible order at least seven. The displayed
positive displacements imply the two negative ones by symmetry. -/
theorem admissible {n : ℕ} [NeZero n] (hn : n%3=1) (h7 : 7≤n) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ ∀ r,
      rowDist L r (r+1) = ((n:ℤ)-1)*(n+2)/3 ∧
      rowDist L r (r+2) = ((n:ℤ)-1)*(n+2)/3 := by
  obtain ⟨k,ne⟩ : ∃ k : ℕ, n=k+2 := ⟨n-2,by omega⟩
  subst n
  have k3 : 3≤k := by omega
  have wit : ∃ (p u : ℤ → ℤ), Ranks k p u ∧ 3*first k p=((k:ℤ)+1)*(k+4) ∧
      3*second k p=((k:ℤ)+1)*(k+4) := by
    by_cases small : k=5
    · subst k
      let v : List ℤ := [0,1,3,4,5,2,6]
      exact ⟨fromList v,inverseList v,by unfold Ranks; decide +kernel⟩
    obtain ⟨p,u,hr,_,_,_,_,a,b⟩ := frames (by omega : 8 ≤ k) hn
    exact ⟨p,u,hr,a,b⟩
  obtain ⟨p,u,hr,a,b⟩ := wit
  obtain ⟨L,lat,d⟩ := square k3 hr a b
  refine ⟨L,lat,fun r => ?_⟩
  convert d r using 4 <;> push_cast <;> ring
end TwoShifts

namespace ShellWindow

private def span (p q : ℕ → ℤ) (a b l : ℕ) : ℤ :=
  ∑ j ∈ range l, |p (a+j)-q (b+j)|

private def cyclicCost (n d : ℕ) (p : ℕ → ℤ) : ℤ :=
  span p p 0 d (n-d) + span p p (n-d) 0 d

private def join (n : ℕ) (p q : ℕ → ℤ) (i : ℕ) := if i<n then p i else q (i-n)

private theorem cat (p q : ℕ → ℤ) (a b m n : ℕ) :
    span p q a b (m+n) = span p q a b m + span p q (a+m) (b+m) n := by
  simp [span, sum_range_add, add_assoc]

/-- Cutting the cyclic tour at a concatenation leaves the two directed sets
of edges across the cut and each component's internal edges. -/
private theorem join_cost {n m d : ℕ} (hn : d ≤ n) (hm : d ≤ m) (p q : ℕ → ℤ) :
    cyclicCost (n+m) d (join n p q) =
      span p p 0 d (n-d) + span q q 0 d (m-d) +
        span p q (n-d) 0 d + span q p (m-d) 0 d := by
  let z := join n p q
  have a : span z z 0 d (n-d) = span p p 0 d (n-d) := by
    apply sum_congr rfl; intro i hi
    have := mem_range.mp hi
    simp only [z,join,zero_add,if_pos (show i<n by omega),if_pos (show d+i<n by omega)]
  have b : span z z (n-d) n d = span p q (n-d) 0 d := by
    apply sum_congr rfl; intro i hi
    have := mem_range.mp hi
    simp [z,join,show n-d+i<n by omega]
  have c : span z z n (n+d) (m-d) = span q q 0 d (m-d) := by
    apply sum_congr rfl; intro i hi
    simp [z,join,add_assoc]
  have e : span z z (n+m-d) 0 d = span q p (m-d) 0 d := by
    apply sum_congr rfl; intro i hi
    have := mem_range.mp hi
    simp only [z,join,zero_add,if_neg (show ¬ n+m-d+i<n by omega),if_pos (show i<n by omega),
      show n+m-d+i-n=m-d+i by omega]
  change span z z 0 d (n+m-d) + span z z (n+m-d) 0 d = _
  rw [e]
  conv_lhs => lhs; rw [show n+m-d=(n-d+d)+(m-d) by omega,cat,cat]
  simp only [zero_add, Nat.sub_add_cancel hn, show d+(n-d)=n by omega,
    show d+n=n+d by omega, a,b,c]
  ring

private theorem join_comm {n m d : ℕ} (hn : d ≤ n) (hm : d ≤ m) (p q : ℕ → ℤ) :
    cyclicCost (n+m) d (join n p q) = cyclicCost (m+n) d (join m q p) := by
  rw [join_cost hn hm,join_cost hm hn]; ring

private theorem join_assoc (n m : ℕ) (p q r : ℕ → ℤ) :
    join (n+m) (join n p q) r = join n p (join m q r) := by
  funext i
  simp only [join]
  split_ifs <;> first | rfl | (congr 1 <;> omega) | omega

private def shell (m : ℕ) (a : ℕ → ℤ) (n : ℕ) (i : ℕ) : ℤ :=
  if a i < m then a i else (n:ℤ)+a i-2*m

private def insert (m n : ℕ) (a p : ℕ → ℤ) :=
  join m (fun i => shell m a (n+2*m) (m+i))
    (join n (fun i => p i+m) (shell m a (n+2*m)))

private def Anchored (m T n : ℕ) (a p : ℕ → ℤ) : Prop :=
  (∀ j ∈ range T, p j = shell m a n (m+j)) ∧
  ∀ j ∈ range T, p (n-T+j) = shell m a n (m-T+j)

private def gain (m n d : ℕ) (a : ℕ → ℤ) : ℤ :=
  let z := shell m a (n+2*m)
  let a' i := shell m a n i + m
  span z z 0 d (2*m-d) + span a' z (m-d) 0 d +
    span z a' (2*m-d) m d - span a' a' (m-d) m d

private theorem inserted_cost {m T n d : ℕ} {a p : ℕ → ℤ} (hm : T ≤ m) (hn : T ≤ n)
    (hd : d ≤ T) (anc : Anchored m T n a p) :
    cyclicCost (n+2*m) d (insert m n a p) = cyclicCost n d p + gain m n d a := by
  let z := shell m a (n+2*m)
  let l (i : ℕ) := z (m+i)
  let f (i : ℕ) := p i+m
  let az (i : ℕ) := shell m a n i+m
  have il (i : ℕ) (hi : i<T) : f i = az (m+i) := by
    simp [f, az, anc.1 _ (mem_range.mpr hi)]
  have ir (i : ℕ) (hi : i<d) : f (n-d+i) = az (m-d+i) := by
    have h := anc.2 (T-d+i) (mem_range.mpr (by omega))
    rw [show n-T+(T-d+i)=n-d+i by omega,show m-T+(T-d+i)=m-d+i by omega] at h
    simp [f,az,h]
  have shell_eq (i : ℕ) : join m z l i = z i := by
    dsimp [join,l]; split_ifs <;> congr 1 <;> omega
  have shell_fun : join m z l = z := funext shell_eq
  have rotate : cyclicCost (n+2*m) d (insert m n a p) = cyclicCost (n+(m+m)) d (join n f z) := by
    change cyclicCost (n+2*m) d (join m l (join n f z)) = _
    rw [show n+2*m=m+(n+m) by omega, join_comm (by omega) (by omega),join_assoc,shell_fun]
    congr 1 <;> omega
  rw [rotate,join_cost (by omega) (by omega)]
  have core : span f f 0 d (n-d) = span p p 0 d (n-d) := by simp [span,f]
  have t₁ : span f z (n-d) 0 d = span az z (m-d) 0 d := by
    apply sum_congr rfl;intro i hi;rw [ir i (mem_range.mp hi)]
  have t₂ : span z f ((m+m)-d) 0 d = span z az (2*m-d) m d := by
    apply sum_congr rfl;intro i hi
    simp only [zero_add,il i (by have := mem_range.mp hi;omega),two_mul]
  have old : span p p (n-d) 0 d = span az az (m-d) m d := by
    apply sum_congr rfl;intro i hi
    have := mem_range.mp hi
    have h₁ := ir i this
    have h₂ := il i (by omega)
    simp only [f] at h₁ h₂
    simp only [zero_add,← h₁,← h₂,add_sub_add_right_eq_sub]
  rw [core,t₁,t₂, cyclicCost,old]
  simp only [gain,two_mul,z,az];ring
private def Ranked (n : ℕ) (p : ℕ → ℤ) (u : ℤ → ℕ) : Prop :=
  ∀ i ∈ range n, 0 ≤ p i ∧ p i < n ∧ u (p i)=i

private theorem inserted_ranked {m n : ℕ} {a p : ℕ → ℤ} {b u : ℤ → ℕ}
    (ht : Ranked (2*m) a b) (hp : Ranked n p u) :
    ∃ v, Ranked (n+2*m) (insert m n a p) v := by
  let loc (j : ℕ) := if j < m then m+n+j else j-m
  let v (y : ℤ) := if y < m then loc (b y) else if y<(n:ℤ)+m then m+u (y-m) else loc (b (y-n))
  have outside (j : ℕ) (hj : j<2*m) :
      0 ≤ shell m a (n+2*m) j ∧ shell m a (n+2*m) j < n+2*m ∧
        v (shell m a (n+2*m) j)=loc j := by
    obtain ⟨hl,hh,hi⟩ := ht j (mem_range.mpr hj)
    by_cases h : a j < m
    · simp [shell,h,v,hi] <;> omega
    · have eq : shell m a (n+2*m) j = (n:ℤ)+a j := by
        simp [shell,h];ring
      rw [eq]
      push_cast at hh
      refine ⟨by omega,by omega,?_⟩
      simp only [v,if_neg (show ¬ (n:ℤ)+a j < m by omega),
        if_neg (show ¬ (n:ℤ)+a j<(n:ℤ)+m by omega),show (n:ℤ)+a j-n=a j by omega,hi]
  refine ⟨v,?_⟩
  intro i hi
  have bi := mem_range.mp hi
  by_cases left : i < m
  · have eq : insert m n a p i = shell m a (n+2*m) (m+i) := by simp [insert,join,left]
    obtain ⟨l,u',v'⟩ := outside (m+i) (by omega)
    rw [eq,v']; simp [loc,l,u']
  by_cases mid : i-m<n
  · have eq : insert m n a p i = p (i-m)+m := by simp [insert,join,left,mid]
    obtain ⟨l,u',v'⟩ := hp (i-m) (mem_range.mpr mid)
    rw [eq]
    simp only [v,if_neg (show ¬ p (i-m)+m < m by omega),if_pos (show p (i-m)+m<(n:ℤ)+m by omega),
      add_sub_cancel_right,v']
    omega
  · have eq : insert m n a p i = shell m a (n+2*m) (i-m-n) := by simp [insert,join,left,mid]
    obtain ⟨l,u',v'⟩ := outside (i-m-n) (by omega)
    rw [eq,v']; simp only [l,u',loc,if_pos (show i-m-n < m by omega),true_and]; omega

private theorem inserted_anchor {m T n : ℕ} (a p : ℕ → ℤ) (hm : T ≤ m) :
    Anchored m T (n+2*m) a (insert m n a p) := by
  constructor
  · intro j hj
    have := mem_range.mp hj
    simp [insert,join,show j < m by omega]
  · intro j hj
    have := mem_range.mp hj
    simp only [insert,join,if_neg (show ¬ n+2*m-T+j < m by omega),
      if_neg (show ¬ n+2*m-T+j-m<n by omega),show n+2*m-T+j-m-n=m-T+j by omega]

/-- Beyond the initial order the value of a rank difference has constant slope. -/
private def Ray (f : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 70 ≤ n → f n = f 70 + (n-70:ℤ)*(f 71-f 70)

private structure Line where
  high : Bool
  c : ℤ

private def Line.atN (x : Line) (n : ℕ) := if x.high then (n:ℤ)+x.c else x.c
private def Line.separated (x : Line) :=
  if x.high then 48 ≤ x.atN 70 else x.atN 70 < 48

private theorem line_dist (x y : Line) (hx : x.separated) (hy : y.separated) :
    Ray (fun n => |x.atN n-y.atN n|) := by
  obtain ⟨x,a⟩ := x
  obtain ⟨y,b⟩ := y
  intro n hn
  cases x <;> cases y <;> simp [Line.atN,Line.separated] at * <;>
    simp (disch := omega) only [abs_of_nonneg,abs_of_nonpos] <;> ring_nf <;> omega

private def line (v : ℤ) (old : Bool) : Line :=
  if v<24 then ⟨false,v+(if old then 24 else 0)⟩
  else ⟨true,v-(if old then 24 else 0)⟩

private theorem line_ok {v : ℤ} (h : 0 ≤ v ∧ v < 48) (b : Bool) : (line v b).separated := by
  by_cases u : v<24 <;> cases b <;> simp [line,u,Line.separated,Line.atN] <;> omega

private theorem line_new (a : ℕ → ℤ) (i n : ℕ) :
    shell 24 a (n+2*24) i = (line (a i) false).atN n := by
  by_cases u : a i<24 <;> simp [shell,line,u,Line.atN] <;> ring

private theorem line_old (a : ℕ → ℤ) (i n : ℕ) :
    shell 24 a n i+24 = (line (a i) true).atN n := by
  by_cases u : a i<24 <;> simp [shell,line,u,Line.atN] <;> ring

private theorem ray_span (a : ℕ → ℤ) {b : ℤ → ℕ} (ha : Ranked 48 a b) (p q : Bool)
    (x y l : ℕ) (hx : x+l ≤ 48) (hy : y+l ≤ 48) :
    Ray (fun n => span (fun i => (line (a i) p).atN n)
      (fun i => (line (a i) q).atN n) x y l) := by
  intro n hn
  simp only [span]
  rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have bd := mem_range.mp hi
  have rx := ha (x+i) (mem_range.mpr (by omega))
  have ry := ha (y+i) (mem_range.mpr (by omega))
  exact line_dist _ _ (line_ok ⟨rx.1,rx.2.1⟩ p) (line_ok ⟨ry.1,ry.2.1⟩ q) n hn

private theorem ray_gain {a : ℕ → ℤ} {b : ℤ → ℕ} (ha : Ranked 48 a b) {d : ℕ} (hd : d≤24) :
    Ray (fun n => gain 24 n d a) := by
  intro n hn
  have z₁ := ray_span a ha false false 0 d (48-d) (by omega) (by omega) n hn
  have z₂ := ray_span a ha true false (24-d) 0 d (by omega) (by omega) n hn
  have z₃ := ray_span a ha false true (48-d) 24 d (by omega) (by omega) n hn
  have z₄ := ray_span a ha true true (24-d) 24 d (by omega) (by omega) n hn
  have fn (x : ℕ) : shell 24 a (x+2*24) = fun i => (line (a i) false).atN x :=
    funext fun i => line_new a i x
  have fo (x : ℕ) : (fun i => shell 24 a x i+24) = fun i => (line (a i) true).atN x :=
    funext fun i => line_old a i x
  let B (n' : ℕ) (p q : Bool) (x y l : ℕ) :=
    span (fun i => (line (a i) p).atN n') (fun i => (line (a i) q).atN n') x y l
  have fm (x : ℕ) : gain 24 x d a = B x false false 0 d (48-d) +
      B x true false (24-d) 0 d + B x false true (48-d) 24 d - B x true true (24-d) 24 d := by
    simp only [gain,B,Nat.cast_ofNat,fo x,fn x,show 2*24=48 by decide]
  simp only [fm,B]
  dsimp only at z₁ z₂ z₃ z₄
  linear_combination z₁+z₂+z₃-z₄
/-- The selected cyclic displacements occur in one square at each admissible order. -/
private def steps : Finset ℕ := {1,2,4,5,7,8,10,11,13,14}

private def word : List ℤ := [11,28,41,12,47,43,5,44,37,19,39,45,8,38,33,21,40,35,18,34,36,23,29,46,24,0,15,31,6,20,30,16,9,32,10,7,27,14,13,25,1,17,26,2,4,42,3,22]
private def arr (v : List ℤ) (i : ℕ) := v.getD i 0
private def inv (v : List ℤ) (i : ℤ) : ℕ := v.idxOf i

private theorem ranked_word : Ranked 48 (arr word) (inv word) := by
  unfold Ranked; decide +kernel

private theorem bounded : ∀ d ∈ steps, d ≤ 14 := by decide +kernel

private theorem initial_gains :
    ∀ d ∈ steps, gain 24 70 d (arr word)=3024 ∧ gain 24 71 d (arr word)=3056 := by
  decide +kernel

private def Frame (n : ℕ) : Prop :=
  ∃ (p : ℕ → ℤ) (u : ℤ → ℕ), Ranked n p u ∧ Anchored 24 14 n (arr word) p ∧
    ∀ d ∈ steps, 3*cyclicCost n d p = ((n:ℤ)-1)*(n+2)

private theorem next {n : ℕ} (hn : 70 ≤ n) (h : Frame n) : Frame (n+48) := by
  obtain ⟨p,u,hr,anchor,dists⟩ := h
  obtain ⟨v,hv⟩ := inserted_ranked (m:=24) ranked_word hr
  refine ⟨insert 24 n (arr word) p,v,hv,inserted_anchor _ _ (by decide),?_⟩
  intro d hd
  have du := bounded d hd
  have d₂ : d ≤ 24 := by omega
  have g := ray_gain ranked_word d₂ n hn
  obtain ⟨lo,hi⟩ := initial_gains d hd
  dsimp only at g
  rw [lo,hi] at g
  have new := inserted_cost (m:=24) (T:=14) (n:=n) (d:=d)
    (a:=arr word) (p:=p) (by decide) (by omega) du anchor
  change 3*cyclicCost (n+2*24) d (insert 24 n (arr word) p) = _
  rw [new,g];push_cast;nlinarith [dists d hd]

set_option maxHeartbeats 0 in
private theorem small {n : ℕ} (hn : 70 ≤ n) (hu : n < 118) (hr : n%3=1) : Frame n := by
  have opts : n=70 ∨ n=73 ∨ n=76 ∨ n=79 ∨ n=82 ∨ n=85 ∨ n=88 ∨ n=91 ∨ n=94 ∨ n=97 ∨ n=100 ∨ n=103 ∨ n=106 ∨ n=109 ∨ n=112 ∨ n=115 := by omega
  rcases opts with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst n
  · let v : List ℤ := [46,0,15,53,6,20,52,16,9,54,10,7,49,14,5,50,3,35,13,65,69,28,11,45,48,59,40,24,41,27,37,63,43,31,66,29,47,33,36,30,64,34,44,12,4,2,1,42,26,38,17,22,39,19,32,25,61,67,8,60,55,21,62,57,18,56,58,23,51,68]
    exact ⟨arr v, inv v, by unfold Ranked Anchored; decide +kernel⟩
  · let v : List ℤ := [49,0,15,56,6,20,55,16,9,57,10,7,52,14,1,68,3,53,72,28,22,2,39,69,46,37,62,67,38,47,29,30,12,19,17,34,45,27,32,44,25,40,24,41,5,33,13,36,31,4,35,48,11,26,50,42,66,43,51,64,70,8,63,58,21,65,60,18,59,61,23,54,71]
    exact ⟨arr v, inv v, by unfold Ranked Anchored; decide +kernel⟩
  · let v : List ℤ := [52,0,15,59,6,20,58,16,9,60,10,7,55,14,12,25,11,65,40,31,3,70,19,38,75,69,50,49,44,48,39,35,34,54,42,17,13,30,27,46,47,29,37,28,24,43,2,26,71,33,41,51,36,72,45,4,22,1,53,5,56,32,67,73,8,66,61,21,68,63,18,62,64,23,57,74]
    exact ⟨arr v, inv v, by unfold Ranked Anchored; decide +kernel⟩
  · let v : List ℤ := [55,0,15,62,6,20,61,16,9,63,10,7,58,14,59,72,49,53,40,30,4,41,37,51,17,57,36,78,68,33,38,2,43,35,27,73,25,52,24,22,46,48,47,12,45,75,56,42,31,34,74,3,19,11,13,5,29,44,32,1,28,54,26,50,39,70,76,8,69,64,21,71,66,18,65,67,23,60,77]
    exact ⟨arr v, inv v, by unfold Ranked Anchored; decide +kernel⟩
  · let v : List ℤ := [58,0,15,65,6,20,64,16,9,66,10,7,61,14,52,46,27,48,50,32,44,55,71,36,49,3,12,29,75,25,30,76,38,78,35,42,33,28,43,40,41,45,60,1,11,57,47,2,37,13,62,24,26,17,19,22,4,31,54,34,53,77,59,51,5,56,81,39,73,79,8,72,67,21,74,69,18,68,70,23,63,80]
    exact ⟨arr v, inv v, by unfold Ranked Anchored; decide +kernel⟩
  · let v : List ℤ := [61,0,15,68,6,20,67,16,9,69,10,7,64,14,34,41,13,31,24,39,38,30,29,33,56,22,53,57,5,45,40,55,79,26,27,59,46,25,65,78,35,74,60,37,80,36,19,63,11,50,52,58,84,42,3,28,81,48,51,12,47,4,44,1,2,17,43,32,49,54,62,76,82,8,75,70,21,77,72,18,71,73,23,66,83]
    exact ⟨arr v, inv v, by unfold Ranked Anchored; decide +kernel⟩
  · let v : List ℤ := [64,0,15,71,6,20,70,16,9,72,10,7,67,14,33,26,11,65,56,61,50,84,19,53,27,52,77,58,12,29,51,54,38,44,13,43,36,35,47,60,34,30,42,4,59,1,25,87,55,83,46,81,31,22,28,68,40,48,17,41,37,66,32,39,2,45,63,49,24,3,5,82,62,57,79,85,8,78,73,21,80,75,18,74,76,23,69,86]
    exact ⟨arr v, inv v, by unfold Ranked Anchored; decide +kernel⟩
  · let v : List ℤ := [67,0,15,74,6,20,73,16,9,75,10,7,70,14,71,84,29,65,56,37,17,59,64,58,44,31,13,27,42,32,50,4,3,34,53,12,47,61,38,85,54,33,63,1,55,87,51,36,69,2,68,22,52,49,57,86,62,45,30,41,35,66,25,43,11,5,26,48,19,24,46,90,28,40,39,60,80,82,88,8,81,76,21,83,78,18,77,79,23,72,89]
    exact ⟨arr v, inv v, by unfold Ranked Anchored; decide +kernel⟩
  · let v : List ℤ := [70,0,15,77,6,20,76,16,9,78,10,7,73,14,61,87,38,24,1,62,60,88,39,63,53,90,35,68,33,65,41,69,28,17,74,26,57,50,52,46,13,30,59,22,5,34,11,67,72,56,49,44,55,40,64,36,32,93,89,51,2,4,29,43,25,58,3,42,12,19,31,47,66,27,48,83,37,45,71,54,85,91,8,84,79,21,86,81,18,80,82,23,75,92]
    exact ⟨arr v, inv v, by unfold Ranked Anchored; decide +kernel⟩
  · let v : List ℤ := [73,0,15,80,6,20,79,16,9,81,10,7,76,14,56,45,27,53,70,54,60,65,47,55,69,3,74,86,12,5,90,35,59,39,4,44,68,51,67,63,33,49,43,91,26,62,30,61,93,58,13,22,25,72,41,64,66,29,17,57,24,40,28,38,11,1,48,52,42,32,34,96,31,36,19,37,2,71,77,92,50,75,46,88,94,8,87,82,21,89,84,18,83,85,23,78,95]
    exact ⟨arr v, inv v, by unfold Ranked Anchored; decide +kernel⟩
  · let v : List ℤ := [76,0,15,83,6,20,82,16,9,84,10,7,79,14,99,19,43,28,78,34,11,42,62,89,40,30,17,12,2,52,35,96,47,49,73,94,48,72,70,58,93,50,45,13,74,24,65,29,71,75,1,36,4,5,41,61,66,46,26,68,77,44,56,95,67,55,25,22,51,60,57,39,80,37,69,53,3,31,38,32,59,64,54,33,63,27,91,97,8,90,85,21,92,87,18,86,88,23,81,98]
    exact ⟨arr v, inv v, by unfold Ranked Anchored; decide +kernel⟩
  · let v : List ℤ := [79,0,15,86,6,20,85,16,9,87,10,7,82,14,49,68,54,43,102,35,46,29,45,70,58,37,13,72,71,83,96,63,5,73,52,78,59,64,3,62,22,76,30,39,48,53,25,19,17,67,97,24,32,77,36,69,47,2,11,61,4,98,28,33,27,1,38,40,99,12,26,34,75,81,74,60,44,31,80,41,92,57,56,66,55,50,42,65,51,94,100,8,93,88,21,95,90,18,89,91,23,84,101]
    exact ⟨arr v, inv v, by unfold Ranked Anchored; decide +kernel⟩
  · let v : List ℤ := [82,0,15,89,6,20,88,16,9,90,10,7,85,14,34,72,39,80,22,40,50,45,56,55,71,70,101,57,84,52,2,12,78,32,4,3,33,102,35,48,63,51,25,37,58,29,54,74,28,75,83,42,67,64,68,61,95,53,86,69,43,105,5,1,24,49,73,76,11,79,27,100,30,77,47,31,60,44,36,13,38,66,17,81,99,65,26,19,59,62,46,41,97,103,8,96,91,21,98,93,18,92,94,23,87,104]
    exact ⟨arr v, inv v, by unfold Ranked Anchored; decide +kernel⟩
  · let v : List ℤ := [85,0,15,92,6,20,91,16,9,93,10,7,88,14,45,70,5,62,39,19,25,47,64,87,68,59,4,103,98,51,89,30,54,63,29,41,38,52,37,40,46,13,11,12,79,53,28,67,74,83,58,65,108,86,60,66,82,56,24,75,34,104,2,105,33,77,55,36,72,71,49,81,50,102,43,32,80,42,17,78,1,44,69,61,73,76,26,31,84,57,48,3,22,27,35,100,106,8,99,94,21,101,96,18,95,97,23,90,107]
    exact ⟨arr v, inv v, by unfold Ranked Anchored; decide +kernel⟩
  · let v : List ℤ := [88,0,15,95,6,20,94,16,9,96,10,7,91,14,69,86,35,106,62,79,34,67,29,70,36,60,76,43,11,5,46,12,33,63,66,42,22,26,108,25,27,65,78,45,87,80,19,52,107,101,30,2,59,13,71,105,17,82,73,72,89,81,57,74,49,24,1,50,54,47,39,55,48,38,64,44,85,84,4,90,41,111,92,51,58,75,32,68,3,77,56,28,31,40,53,37,61,83,103,109,8,102,97,21,104,99,18,98,100,23,93,110]
    exact ⟨arr v, inv v, by unfold Ranked Anchored; decide +kernel⟩
  · let v : List ℤ := [91,0,15,98,6,20,97,16,9,99,10,7,94,14,85,30,57,48,86,72,44,109,51,5,41,13,42,37,53,31,74,40,55,19,28,81,95,66,110,12,73,79,11,17,68,67,49,39,104,47,25,3,71,38,88,36,32,83,59,80,45,63,27,26,87,76,24,62,2,61,114,93,90,84,82,108,89,56,29,46,43,34,92,22,33,75,35,4,69,78,54,60,50,77,1,52,111,65,58,70,64,106,112,8,105,100,21,107,102,18,101,103,23,96,113]
    exact ⟨arr v, inv v, by unfold Ranked Anchored; decide +kernel⟩

private theorem frames {n : ℕ} (hn : 70 ≤ n) (hr : n%3=1) : Frame n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small' : n < 118
    · exact small hn small' hr
    let j := n-48
    have eq : n=j+48 := by dsimp [j];omega
    have lower : 70 ≤ j := by omega
    exact eq ▸ next lower (ih j (by omega) lower (by omega))
set_option maxHeartbeats 0 in
private theorem layouts_from_31 {n : ℕ} (hn : 31 ≤ n) (ad : n%3=1) :
    ∃ (p : ℕ → ℤ) (u : ℤ → ℕ), Ranked n p u ∧
      ∀ d ∈ steps, 3*cyclicCost n d p = ((n:ℤ)-1)*(n+2) := by
  by_cases high : 70 ≤ n
  · obtain ⟨p,u,hr,_,hc⟩ := frames high ad
    exact ⟨p,u,hr,hc⟩
  have opts : n=31 ∨ n=34 ∨ n=37 ∨ n=40 ∨ n=43 ∨ n=46 ∨ n=49 ∨ n=52 ∨ n=55 ∨ n=58 ∨ n=61 ∨ n=64 ∨ n=67 := by omega
  rcases opts with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst n
  · let v : List ℤ := [4,7,3,17,27,6,23,12,18,2,10,14,9,0,25,20,22,15,1,21,16,29,13,19,11,26,24,8,30,28,5]
    exact ⟨arr v, inv v, by unfold Ranked; decide +kernel⟩
  · let v : List ℤ := [15,33,12,31,28,1,25,30,26,2,4,27,10,11,23,0,13,3,19,14,20,32,8,18,17,21,22,24,9,29,16,6,5,7]
    exact ⟨arr v, inv v, by unfold Ranked; decide +kernel⟩
  · let v : List ℤ := [6,2,31,36,18,30,21,34,32,8,4,25,14,33,29,23,5,17,20,15,16,13,19,3,12,28,11,24,26,0,9,27,1,22,10,35,7]
    exact ⟨arr v, inv v, by unfold Ranked; decide +kernel⟩
  · let v : List ℤ := [17,36,0,21,8,1,2,18,11,38,28,29,10,31,30,6,25,32,7,37,33,19,4,9,34,35,13,20,5,16,3,15,23,22,24,12,39,14,26,27]
    exact ⟨arr v, inv v, by unfold Ranked; decide +kernel⟩
  · let v : List ℤ := [12,32,31,40,3,33,35,30,41,10,6,14,37,2,27,34,26,39,7,0,16,22,18,8,15,42,5,9,38,1,20,21,36,17,13,4,19,24,23,25,29,11,28]
    exact ⟨arr v, inv v, by unfold Ranked; decide +kernel⟩
  · let v : List ℤ := [43,3,10,8,22,18,39,42,23,6,34,19,33,14,4,29,0,2,7,16,40,45,32,35,12,27,31,37,25,13,44,30,1,41,15,24,20,36,26,28,5,17,38,9,21,11]
    exact ⟨arr v, inv v, by unfold Ranked; decide +kernel⟩
  · let v : List ℤ := [44,26,4,24,35,3,37,5,30,8,28,0,29,16,22,15,12,21,38,43,2,14,11,41,48,25,9,6,27,40,18,36,32,23,39,7,19,45,42,20,34,33,10,13,1,31,17,47,46]
    exact ⟨arr v, inv v, by unfold Ranked; decide +kernel⟩
  · let v : List ℤ := [46,14,3,33,15,24,0,5,28,43,51,38,9,21,11,32,20,37,19,29,13,49,44,39,18,34,26,23,10,12,8,16,40,30,41,27,4,48,31,35,25,42,1,50,47,17,7,45,36,6,22,2]
    exact ⟨arr v, inv v, by unfold Ranked; decide +kernel⟩
  · let v : List ℤ := [47,51,23,41,39,12,30,5,40,50,4,42,49,32,10,53,45,9,27,6,8,17,29,37,14,13,38,36,52,2,48,3,43,16,15,28,35,54,46,26,21,25,7,24,1,0,31,18,33,22,34,44,20,11,19]
    exact ⟨arr v, inv v, by unfold Ranked; decide +kernel⟩
  · let v : List ℤ := [36,19,21,24,31,16,48,50,33,22,1,38,5,17,27,18,37,8,45,41,10,35,56,14,2,47,6,15,34,13,52,53,42,46,55,39,0,49,26,54,51,30,12,29,43,44,9,32,40,28,20,3,4,23,25,11,57,7]
    exact ⟨arr v, inv v, by unfold Ranked; decide +kernel⟩
  · let v : List ℤ := [38,40,28,3,15,11,13,7,55,42,22,10,35,18,32,37,16,25,59,44,21,29,43,57,45,17,24,2,20,5,14,51,26,27,46,9,47,52,1,60,23,4,19,56,34,12,30,49,39,31,58,50,54,36,48,6,41,0,33,53,8]
    exact ⟨arr v, inv v, by unfold Ranked; decide +kernel⟩
  · let v : List ℤ := [14,24,44,41,36,40,33,23,6,51,30,12,57,53,43,16,48,49,50,34,10,60,28,3,9,8,26,47,25,61,7,2,52,4,17,20,29,27,38,37,55,32,54,5,22,11,1,59,15,21,45,39,0,19,56,31,35,42,13,58,18,62,46,63]
    exact ⟨arr v, inv v, by unfold Ranked; decide +kernel⟩
  · let v : List ℤ := [21,64,47,19,16,7,3,42,26,24,15,63,18,41,8,22,33,36,12,38,0,49,10,31,34,14,56,43,66,54,17,29,55,25,6,51,2,30,35,65,1,59,48,32,52,40,50,61,23,45,53,60,9,4,13,57,37,58,28,27,11,5,62,46,44,39,20]
    exact ⟨arr v, inv v, by unfold Ranked; decide +kernel⟩
private theorem cyclic_sum {n d : ℕ} (hn : 0<n) (hd : d≤n) (p : ℕ → ℤ) :
    (∑ i ∈ range n, |p i-p ((i+d)%n)|) = cyclicCost n d p := by
  have split : (∑ i ∈ range n, |p i-p ((i+d)%n)|) =
      (∑ i ∈ range (n-d), |p i-p ((i+d)%n)|) +
        ∑ j ∈ range d, |p (n-d+j)-p ((n-d+j+d)%n)| := by
    have h := sum_range_add (fun i => |p i-p ((i+d)%n)|) (n-d) d
    rwa [Nat.sub_add_cancel hd] at h
  rw [split,cyclicCost]
  congr 1
  · apply sum_congr rfl;intro i hi
    have := mem_range.mp hi
    simp [Nat.mod_eq_of_lt (by omega : i+d<n),add_comm d i]
  · apply sum_congr rfl;intro i hi
    have := mem_range.mp hi
    rw [show n-d+i+d=n+i by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
    simp

/-- All ten positive displacements, and hence by symmetry their negatives, take
the optimum's lower endpoint simultaneously in one Latin square. -/
theorem admissible {n : ℕ} [NeZero n] (hn : n%3=1) (large : 31 ≤ n) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ ∀ (r d : Fin n), d.val ∈ steps →
      rowDist L r (r+d) = ((n:ℤ)-1)*(n+2)/3 := by
  obtain ⟨p,u,hr,hcost⟩ := layouts_from_31 large hn
  have ranked (x : Fin n) := hr x (mem_range.mpr x.isLt)
  let f (x : Fin n) : Fin n := ⟨(p x.val).toNat, by have := ranked x; omega⟩
  have inj : Function.Injective f := by
    intro x y he
    have ax := ranked x
    have ay := ranked y
    have eq := congrArg Fin.val he
    change (p x.val).toNat = (p y.val).toNat at eq
    have q : p x.val=p y.val := by omega
    exact Fin.ext ((ax.2.2.symm.trans (congrArg u q)).trans ay.2.2)
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have he (x : Fin n) : ((e x).val:ℤ)=p x.val := Int.toNat_of_nonneg (ranked x).1
  refine ⟨fun r c => e.symm c-r, ⟨fun r => (Equiv.subRight r).bijective.comp e.symm.bijective,
    fun c => (Equiv.subLeft (e.symm c)).bijective⟩, ?_⟩
  intro r d hd
  rw [rowDist_cyclic,add_sub_cancel_left]
  have w : (∑ x : Fin n, |((e x).val:ℤ)-(e (x+d)).val|) = cyclicCost n d.val p := by
    rw [← cyclic_sum (by omega) d.isLt.le p,
      ← Fin.sum_univ_eq_sum_range (fun i => |p i-p ((i+d.val)%n)|) n]
    apply sum_congr rfl;intro x _;rw [he,he];rfl
  rw [w]
  have := hcost d.val hd
  omega
private def site (m : ℕ) (n v : ℤ) (old : Bool) : ℤ :=
  if v < m then v+(if old then m else 0) else n+v-(if old then m else 0)

private def bit (m : ℕ) (v : ℤ) : ℤ := if v < m then 0 else 1

private theorem abs_increment {m base n : ℕ} (hbase : 2*m ≤ base) (hn : base≤n)
    {x y : ℤ} (hx : 0≤x ∧ x<2*m) (hy : 0≤y ∧ y<2*m) (p q : Bool) :
    |site m n x p-site m n y q| = |site m base x p-site m base y q| +
      ((n:ℤ)-base)*|bit m x-bit m y| := by
  by_cases a : x < m <;> by_cases b : y < m <;> cases p <;> cases q <;>
    simp [site,bit,a,b] <;> simp (disch := omega) only [abs_of_nonneg,abs_of_nonpos] <;>
    first | ring | (congr 1 <;> omega) | omega

private theorem span_increment {m base n : ℕ} (hbase : 2*m ≤ base) (hn : base ≤ n)
    (a : ℕ → ℤ) {u : ℤ → ℕ} (ha : Ranked (2*m) a u) (p q : Bool)
    (x y l : ℕ) (hx : x+l ≤ 2*m) (hy : y+l ≤ 2*m) :
    span (fun i => site m n (a i) p) (fun i => site m n (a i) q) x y l =
    span (fun i => site m base (a i) p) (fun i => site m base (a i) q) x y l +
      ((n:ℤ)-base)*span (fun i => bit m (a i)) (fun i => bit m (a i)) x y l := by
  simp only [span,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have bi := mem_range.mp hi
  have u₁ := ha (x+i) (mem_range.mpr (by omega))
  have u₂ := ha (y+i) (mem_range.mpr (by omega))
  exact abs_increment hbase hn ⟨u₁.1,by exact_mod_cast u₁.2.1⟩
    ⟨u₂.1,by exact_mod_cast u₂.2.1⟩ p q

private theorem bit_split {m d : ℕ} (hd : d ≤ m) (f : ℕ→ℤ) :
    span f f 0 d (2*m-d) + span f f (m-d) 0 d +
      span f f (2*m-d) m d - span f f (m-d) m d =
      cyclicCost m d f + cyclicCost m d (fun i => f (m+i)) := by
  have u : span f f 0 d (2*m-d) = span f f 0 d (m-d) + span f f (m-d) m d +
      span f f m (m+d) (m-d) := by
    conv_lhs => rw [show 2*m-d=(m-d+d)+(m-d) by omega,cat,cat]
    simp only [zero_add,Nat.sub_add_cancel hd, show d+(m-d)=m by omega,
      show d+m=m+d by omega]
  rw [u]
  have v : span (fun i => f (m+i)) (fun i => f (m+i)) 0 d (m-d) =
      span f f m (m+d) (m-d) := by simp [span,add_assoc]
  have w : span (fun i => f (m+i)) (fun i => f (m+i)) (m-d) 0 d =
      span f f (2*m-d) m d := by
    apply sum_congr rfl;intro i _
    simp only [zero_add,show m+(m-d+i)=2*m-d+i by omega]
  rw [cyclicCost,cyclicCost,v,w];ring

/-- At every width the slope of a stationary shell increment is the sum of two
cyclic binary Hamming distances on its two parts. -/
theorem gain_slope {m base n d : ℕ} (hbase : 2*m ≤ base) (hn : base≤n)
    (hd : d ≤ m) (a : ℕ → ℤ) {u : ℤ → ℕ} (ha : Ranked (2*m) a u) :
    gain m n d a = gain m base d a + ((n:ℤ)-base)*
      (cyclicCost m d (fun i => bit m (a i)) +
       cyclicCost m d (fun i => bit m (a (m+i)))) := by
  let f (i : ℕ) := bit m (a i)
  let B (n' : ℕ) (p q : Bool) (x y l : ℕ) :=
    span (fun i => site m n' (a i) p) (fun i => site m n' (a i) q) x y l
  have eval (x : ℕ) : gain m x d a =
      B x false false 0 d (2*m-d) + B x true false (m-d) 0 d +
        B x false true (2*m-d) m d - B x true true (m-d) m d := by
    have ns : shell m a (x+2*m) = fun i => site m x (a i) false := by
      funext i; by_cases e : a i < m <;> simp [shell,site,e] <;> ring
    have os : (fun i => shell m a x i+(m:ℤ)) = fun i => site m x (a i) true := by
      funext i; by_cases e : a i < m <;> simp [shell,site,e] <;> ring
    simp only [B,gain,os,ns]
  rw [eval n,eval base,← bit_split hd f]
  dsimp only [B,f]
  have z₁ := span_increment hbase hn a ha false false 0 d (2*m-d) (by omega) (by omega)
  have z₂ := span_increment hbase hn a ha true false (m-d) 0 d (by omega) (by omega)
  have z₃ := span_increment hbase hn a ha false true (2*m-d) m d (by omega) (by omega)
  have z₄ := span_increment hbase hn a ha true true (m-d) m d (by omega) (by omega)
  linear_combination z₁+z₂+z₃-z₄
private theorem five_binary {a b c d e : ℤ} (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1)
    (hc : c=0 ∨ c=1) (hd : d=0 ∨ d=1) (he : e=0 ∨ e=1) :
    |a-b|+|a-c|+|a-d|+|a-e|+|b-c|+|b-d|+|b-e|+|c-d|+|c-e|+|d-e| ≤ 6 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    rcases hd with rfl|rfl <;> rcases he with rfl|rfl <;> decide

private theorem four_cost {m : ℕ} (hm : 5 ≤ m) (p : ℕ → ℤ)
    (hp : ∀ i, p i=0 ∨ p i=1) :
    4*cyclicCost m 1 p+3*cyclicCost m 2 p+2*cyclicCost m 3 p+cyclicCost m 4 p ≤ 6*m := by
  letI : NeZero m := ⟨by omega⟩
  let F (i j : Fin m) := ∑ x : Fin m, |p (x+i).val - p (x+j).val|
  have shift (i j: Fin m) : F i (i+j) = F 0 j := by
    dsimp [F]
    simp only [add_zero,← add_assoc]
    exact Equiv.sum_comp (Equiv.addRight i) (fun x => |p x.val-p (x+j).val|)
  have h : F 0 1+F 0 2+F 0 3+F 0 4+F 1 2+F 1 3+F 1 4+F 2 3+F 2 4+F 3 4 ≤ 6*m := by
    simp only [F,← sum_add_distrib]
    trans ∑ _x : Fin m, (6:ℤ)
    · apply sum_le_sum;intro x _
      exact five_binary (hp _) (hp _) (hp _) (hp _) (hp _)
    · simp [nsmul_eq_mul];omega
  have pair (i j k:Fin m) (eq : j=i+k) : F i j=F 0 k := eq ▸ shift i k
  have num (x : ℕ) (u : x < m) : x % m=x := Nat.mod_eq_of_lt u
  have num_add (x y z : ℕ) (hx : x ≤ 4) (hy : y ≤ 4) (hz : z ≤ 4) (eq : x=y+z) :
      Fin.ofNat m x=Fin.ofNat m y+Fin.ofNat m z := by
    apply Fin.ext
    change x%m=((y%m)+(z%m))%m
    rw [num x (by omega),num y (by omega),num z (by omega),←eq,num x (by omega)]
  rw [pair 1 2 1 (num_add 2 1 1 (by decide) (by decide) (by decide) rfl),
    pair 1 3 2 (num_add 3 1 2 (by decide) (by decide) (by decide) rfl),
    pair 1 4 3 (num_add 4 1 3 (by decide) (by decide) (by decide) rfl),
    pair 2 3 1 (num_add 3 2 1 (by decide) (by decide) (by decide) rfl),
    pair 2 4 2 (num_add 4 2 2 (by decide) (by decide) (by decide) rfl),
    pair 3 4 1 (num_add 4 3 1 (by decide) (by decide) (by decide) rfl)] at h
  have edge (d : Fin m) : F 0 d=cyclicCost m d.val p := by
    rw [←cyclic_sum (by omega) d.isLt.le p,
      ←Fin.sum_univ_eq_sum_range (fun i => |p i-p ((i+d.val)%m)|) m]
    dsimp [F];simp only [add_zero];rfl
  have h₁ := edge 1
  have h₂ := edge 2
  have h₃ := edge 3
  have h₄ := edge 4
  change F 0 1=cyclicCost m (1%m) p at h₁
  change F 0 2=cyclicCost m (2%m) p at h₂
  change F 0 3=cyclicCost m (3%m) p at h₃
  change F 0 4=cyclicCost m (4%m) p at h₄
  rw [num 1 (by omega)] at h₁
  rw [num 2 (by omega)] at h₂
  rw [num 3 (by omega)] at h₃
  rw [num 4 (by omega)] at h₄
  linarith

/-- No stationary pair of extreme-rank shells preserves the target distance
increments at all of the first four displacements. -/
theorem four_shell_obstruction {m base : ℕ} (hm : 5 ≤ m) (hb : 2*m ≤ base)
    (a : ℕ → ℤ) {u : ℤ → ℕ} (ha : Ranked (2*m) a u) :
    ¬ (∀ d ∈ ({1,2,3,4} : Finset ℕ),
      3*(gain m (base+1) d a-gain m base d a)=4*m) := by
  intro target
  let f (i : ℕ) := bit m (a i)
  let g (i : ℕ) := bit m (a (m+i))
  have slope (d : ℕ) (h : d ∈ ({1,2,3,4} : Finset ℕ)) (hd : d ≤ m) :
      3*(cyclicCost m d f+cyclicCost m d g)=4*m := by
    have z := gain_slope hb (show base ≤ base+1 by omega) hd a ha
    have h' := target d h
    change gain m (base+1) d a= gain m base d a+
      ((↑(base+1):ℤ)-base)*(cyclicCost m d f+cyclicCost m d g) at z
    push_cast at z;linarith
  have fbin (i : ℕ) : f i=0 ∨ f i=1 := by simp [f,bit];omega
  have gbin (i : ℕ) : g i=0 ∨ g i=1 := by simp [g,bit];omega
  have h₁ := slope 1 (by decide) (by omega)
  have h₂ := slope 2 (by decide) (by omega)
  have h₃ := slope 3 (by decide) (by omega)
  have h₄ := slope 4 (by decide) (by omega)
  linarith [four_cost hm f fbin,four_cost hm g gbin]

end ShellWindow

namespace FiveFinite

private def certified (n : ℕ) (b : Bool) (v : List ℤ) : Prop :=
  (∀ i ∈ range n, 0 ≤ v.getD i 0 ∧ v.getD i 0 < (n : ℤ) ∧ v.idxOf (v.getD i 0) = i) ∧
  (∀ t ∈ range 4, (∑ i ∈ range n, |v.getD i 0 - v.getD ((i+(t+1)*(n/5))%n) 0|)
    = ((n:ℤ)-1)*(n+2)/3 + if b then 2 else 0)

private theorem from_certified {n : ℕ} [NeZero n] {b : Bool} {v : List ℤ} (h : certified n b v) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ ∀ (r : Fin n) (t : ℕ), t ∈ range 4 →
      rowDist L r (r+Fin.ofNat n ((t+1)*(n/5))) = ((n:ℤ)-1)*(n+2)/3 + if b then 2 else 0 := by
  have ranked (x : Fin n) := h.1 x (mem_range.mpr x.isLt)
  let f (x : Fin n) : Fin n := ⟨(v.getD x.val 0).toNat, by have := ranked x; omega⟩
  have inj : Function.Injective f := by
    intro x y he
    have ax := ranked x
    have ay := ranked y
    have z := congrArg Fin.val he
    change (v.getD x.val 0).toNat = (v.getD y.val 0).toNat at z
    have eq : v.getD x.val 0=v.getD y.val 0 := by omega
    exact Fin.ext ((ax.2.2.symm.trans (congrArg (v.idxOf ·) eq)).trans ay.2.2)
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have he (x : Fin n) : ((e x).val:ℤ)=v.getD x.val 0 := Int.toNat_of_nonneg (ranked x).1
  refine ⟨fun r c => e.symm c-r, ⟨fun r => (Equiv.subRight r).bijective.comp e.symm.bijective,
    fun c => (Equiv.subLeft (e.symm c)).bijective⟩, ?_⟩
  intro r t ht
  rw [rowDist_cyclic,add_sub_cancel_left]
  convert h.2 t ht using 1
  rw [← Fin.sum_univ_eq_sum_range (fun i => |v.getD i 0 - v.getD ((i+(t+1)*(n/5))%n) 0|) n]
  apply sum_congr rfl
  intro x _
  rw [he,he]
  congr 2
  change v.getD ((x.val+((t+1)*(n/5))%n)%n) 0 = _
  rw [Nat.add_mod_mod]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert10 (b : Bool) : ∃ v : List ℤ, certified 10 b v := by
  cases b
  · exact ⟨[2,8,4,0,9,7,3,6,1,5], by unfold certified; decide +kernel⟩
  · exact ⟨[5,8,1,6,7,9,4,0,3,2], by unfold certified; decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert25 (b : Bool) : ∃ v : List ℤ, certified 25 b v := by
  cases b
  · exact ⟨[12,0,10,19,23,13,24,18,2,21,16,7,20,9,14,1,3,6,4,8,15,17,5,11,22], by unfold certified; decide +kernel⟩
  · exact ⟨[3,22,17,23,15,12,6,18,9,4,10,2,24,8,11,13,21,5,16,7,1,0,14,19,20], by unfold certified; decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert40 (b : Bool) : ∃ v : List ℤ, certified 40 b v := by
  cases b
  · exact ⟨[38,21,34,10,6,12,2,35,29,3,7,22,0,11,17,27,31,28,20,32,14,1,30,37,8,26,13,5,9,16,23,18,33,15,36,25,19,39,24,4], by unfold certified; decide +kernel⟩
  · exact ⟨[28,11,21,29,31,9,7,39,16,0,6,10,4,20,15,37,38,23,17,14,5,26,12,35,19,24,1,27,22,3,36,18,8,25,32,34,13,33,2,30], by unfold certified; decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert55 (b : Bool) : ∃ v : List ℤ, certified 55 b v := by
  cases b
  · exact ⟨[37,18,24,40,12,7,21,25,48,33,2,31,0,22,6,53,47,38,23,42,28,9,4,45,32,29,30,39,10,54,26,1,3,8,27,44,51,43,15,13,34,52,20,17,16,35,46,36,50,41,5,14,11,19,49], by unfold certified; decide +kernel⟩
  · exact ⟨[2,32,42,36,4,33,3,30,1,15,6,29,51,48,47,17,25,11,0,31,39,27,40,44,7,37,10,21,9,38,19,5,52,12,8,28,54,16,35,22,43,13,24,34,14,20,46,18,50,23,53,41,26,49,45], by unfold certified; decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert70 (b : Bool) : ∃ v : List ℤ, certified 70 b v := by
  cases b
  · exact ⟨[50,25,4,49,47,7,61,44,35,55,31,5,9,34,23,22,30,67,26,14,39,29,37,59,0,69,24,68,21,40,64,66,51,17,18,46,53,36,54,8,11,16,19,52,45,1,28,65,6,15,60,63,2,57,32,3,27,12,62,10,58,48,13,42,43,41,56,20,33,38], by unfold certified; decide +kernel⟩
  · exact ⟨[67,58,45,42,54,9,53,24,37,60,2,16,40,57,50,13,14,30,5,12,49,61,64,36,26,65,35,21,41,51,43,68,11,34,31,56,38,63,18,8,1,32,66,23,4,22,6,69,7,59,25,10,47,62,0,15,46,39,28,17,44,55,19,29,33,52,20,48,27,3], by unfold certified; decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert85 (b : Bool) : ∃ v : List ℤ, certified 85 b v := by
  cases b
  · exact ⟨[31,73,3,81,79,72,28,69,15,2,19,49,53,36,4,63,42,24,5,65,64,8,25,56,17,11,47,18,33,37,68,48,22,54,7,10,13,66,84,52,0,46,27,82,44,9,40,62,76,70,75,16,20,71,14,83,23,30,60,26,78,50,51,32,80,43,34,58,61,67,74,55,45,57,29,12,59,21,35,1,77,38,39,6,41], by unfold certified; decide +kernel⟩
  · exact ⟨[18,9,43,84,46,68,35,81,62,71,75,63,47,73,8,11,67,52,69,24,41,55,80,29,42,3,50,38,7,0,32,33,45,61,51,22,83,82,78,2,77,5,17,1,31,37,66,13,64,27,76,70,48,25,10,23,19,79,40,6,30,53,54,20,26,16,34,65,57,36,15,60,44,12,56,14,39,72,28,58,4,49,21,59,74], by unfold certified; decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert100 (b : Bool) : ∃ v : List ℤ, certified 100 b v := by
  cases b
  · exact ⟨[50,99,9,86,19,27,24,77,78,47,41,59,88,17,65,37,93,1,20,95,52,91,57,18,92,44,38,16,80,8,94,53,55,5,43,96,13,0,58,33,69,61,29,81,60,72,64,40,23,39,2,49,22,97,73,31,82,21,45,12,70,15,89,35,79,7,26,28,54,85,4,42,76,98,3,67,63,32,83,48,84,74,11,71,34,36,75,51,56,25,6,14,66,87,30,90,62,46,68,10], by unfold certified; decide +kernel⟩
  · exact ⟨[77,99,54,4,61,19,26,81,83,64,31,20,43,1,24,84,52,75,92,48,67,82,68,58,59,88,15,89,42,28,50,27,80,74,91,73,36,71,69,49,11,85,45,10,57,0,32,94,38,90,25,62,16,53,70,63,47,78,6,13,97,29,95,72,2,79,55,46,34,21,65,87,35,30,37,33,7,44,96,14,40,56,12,3,86,76,23,60,51,39,93,9,18,22,17,98,66,5,41,8], by unfold certified; decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert115 (b : Bool) : ∃ v : List ℤ, certified 115 b v := by
  cases b
  · exact ⟨[83,61,82,56,36,75,88,27,28,44,57,29,23,25,15,93,14,69,43,78,32,108,91,42,102,50,47,59,0,17,3,30,90,34,109,45,8,41,62,13,58,2,26,96,80,63,104,110,54,1,76,99,5,48,7,49,73,4,38,92,68,37,81,101,71,9,70,24,79,114,31,87,40,66,89,64,33,20,18,95,113,6,107,55,84,111,16,97,19,94,11,60,53,65,35,106,74,51,21,67,100,86,46,105,12,10,112,52,77,98,22,72,85,39,103], by unfold certified; decide +kernel⟩
  · exact ⟨[94,83,112,45,72,68,14,22,108,10,84,79,75,58,70,29,82,62,19,16,105,43,38,25,67,8,54,71,114,74,41,56,65,63,3,24,15,50,26,80,109,104,103,23,33,106,96,34,46,27,98,17,7,110,40,95,5,81,64,44,61,77,93,60,86,87,2,99,48,0,47,36,92,73,9,85,12,37,107,42,90,35,39,55,53,30,59,52,32,28,102,31,97,101,11,49,113,51,4,69,66,91,13,78,21,89,57,6,76,88,111,20,100,18,1], by unfold certified; decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert130 (b : Bool) : ∃ v : List ℤ, certified 130 b v := by
  cases b
  · exact ⟨[99,30,105,68,123,76,73,74,93,40,15,104,96,33,120,1,39,3,35,111,102,107,83,50,11,72,18,5,78,38,115,49,75,37,13,53,125,69,58,118,77,129,26,24,12,60,85,103,70,121,28,126,117,7,41,98,86,94,90,22,95,10,84,92,16,45,34,54,17,52,101,66,4,44,97,63,59,87,27,100,61,62,43,112,20,110,80,36,128,113,124,119,21,114,46,51,55,64,57,14,42,81,65,127,23,47,56,89,108,48,9,32,0,91,29,122,82,116,6,25,109,106,2,67,31,8,88,71,79,19], by unfold certified; decide +kernel⟩
  · exact ⟨[114,120,10,71,47,43,113,38,90,107,8,16,32,12,102,36,0,104,4,37,9,33,84,45,89,109,94,129,51,122,29,21,99,110,72,64,124,30,3,108,39,27,13,81,79,15,62,100,74,93,17,1,31,14,111,85,98,25,128,28,97,95,42,83,52,105,65,76,55,87,78,11,60,57,121,59,127,75,41,69,88,6,50,61,112,66,117,103,115,44,92,53,56,96,54,68,23,106,119,101,34,20,19,2,82,70,123,35,73,46,67,77,63,48,49,26,40,118,116,86,126,80,5,18,22,24,7,125,91,58], by unfold certified; decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert145 (b : Bool) : ∃ v : List ℤ, certified 145 b v := by
  cases b
  · exact ⟨[120,108,135,143,22,113,140,81,95,68,59,66,69,1,90,45,76,41,106,39,30,122,125,88,7,28,11,91,27,118,6,62,92,141,24,97,101,99,126,3,70,109,80,121,94,110,64,46,112,26,96,128,139,51,23,105,10,2,85,38,134,65,15,53,56,63,138,32,35,93,84,49,127,0,78,102,133,18,144,4,54,129,71,42,103,52,115,19,89,33,37,60,86,75,87,9,130,36,100,131,82,136,43,48,50,104,44,83,40,117,12,31,25,114,74,57,34,132,47,98,67,79,119,17,137,142,123,61,20,13,21,29,73,111,72,5,14,8,16,116,77,55,58,124,107], by unfold certified; decide +kernel⟩
  · exact ⟨[90,99,128,30,139,91,45,129,82,125,101,5,48,133,73,117,53,14,25,106,131,78,46,15,6,9,96,0,103,104,8,52,56,49,24,7,127,32,140,143,83,28,144,120,118,109,108,54,23,19,112,86,141,111,123,18,114,88,107,77,116,12,35,22,75,95,10,100,11,137,121,113,41,138,135,27,67,33,80,55,59,51,134,122,115,71,136,69,84,94,44,92,1,20,62,70,93,124,74,64,39,85,87,40,97,58,105,65,66,47,130,76,29,26,50,37,34,142,68,17,2,4,31,13,89,60,57,42,43,36,61,63,3,102,72,126,81,21,119,132,38,79,16,98,110], by unfold certified; decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert160 (b : Bool) : ∃ v : List ℤ, certified 160 b v := by
  cases b
  · exact ⟨[140,79,106,40,22,152,136,24,59,109,44,39,110,45,125,158,141,122,146,108,77,12,73,52,23,49,18,70,31,38,82,155,19,103,86,92,64,95,133,78,42,62,4,138,46,117,99,57,14,47,48,37,55,93,159,25,33,56,69,111,20,124,144,129,130,71,148,114,72,32,16,89,131,41,94,143,1,101,118,142,54,126,147,132,150,13,5,120,100,0,84,6,113,105,151,66,75,134,85,7,116,104,3,9,83,63,156,58,26,102,139,112,107,74,137,35,27,15,121,90,17,157,8,36,51,65,149,67,53,128,80,91,145,76,153,61,10,96,43,87,11,29,28,115,97,30,135,154,2,60,88,68,98,119,123,34,50,81,21,127], by unfold certified; decide +kernel⟩
  · exact ⟨[125,29,1,113,63,140,68,66,37,20,82,115,60,114,14,81,21,15,42,12,33,27,31,79,111,52,6,91,35,128,101,154,59,157,145,7,147,64,18,11,47,84,116,56,142,143,49,100,58,74,80,150,72,151,32,9,39,13,135,106,26,55,152,109,121,25,92,148,38,158,129,40,69,146,45,94,87,98,105,10,44,93,99,159,5,110,131,17,139,141,70,22,107,16,65,19,89,30,36,108,136,118,155,50,41,46,112,138,51,104,120,102,83,133,28,90,130,97,75,57,71,103,137,24,43,48,123,34,119,62,53,78,95,54,134,86,85,127,122,117,67,124,156,132,153,77,61,0,2,3,126,23,96,73,144,8,76,88,149,4], by unfold certified; decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert175 (b : Bool) : ∃ v : List ℤ, certified 175 b v := by
  cases b
  · exact ⟨[124,120,1,5,87,123,42,22,90,131,89,148,0,74,64,104,44,62,144,138,137,155,29,43,80,63,24,66,96,69,83,52,93,164,129,111,25,9,133,45,12,7,160,88,141,121,16,48,151,158,167,117,4,99,55,107,86,134,161,47,71,169,37,67,92,41,10,82,31,132,15,76,56,119,122,128,81,171,109,17,65,130,72,77,3,101,125,14,98,163,108,165,8,75,20,139,114,79,35,149,13,153,32,162,50,60,172,18,28,150,116,136,2,84,57,19,40,51,126,34,143,113,46,27,173,168,102,147,70,58,23,73,21,11,145,140,26,146,105,53,170,118,100,36,94,95,33,135,97,115,166,110,106,39,112,157,91,78,174,61,159,59,68,6,152,142,54,85,38,49,154,156,103,127,30], by unfold certified; decide +kernel⟩
  · exact ⟨[168,166,102,40,157,51,103,147,33,60,144,98,62,36,173,43,41,171,132,155,115,106,114,28,80,37,14,125,35,54,111,52,87,127,118,32,2,18,156,123,158,13,83,3,63,151,172,122,110,70,59,93,139,140,134,137,167,9,78,162,160,133,113,165,126,89,117,121,164,44,170,53,163,17,47,38,169,23,161,71,148,91,95,143,20,50,0,64,152,174,128,67,5,84,21,136,109,146,79,92,138,25,72,153,101,149,73,96,97,34,75,12,119,65,94,120,49,4,129,81,16,66,131,61,57,45,141,6,31,11,8,30,150,159,22,135,55,46,19,42,77,76,56,124,104,82,142,74,107,85,15,48,116,1,68,90,99,100,105,7,88,86,108,29,154,39,26,145,112,130,58,27,24,69,10], by unfold certified; decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert190 (b : Bool) : ∃ v : List ℤ, certified 190 b v := by
  cases b
  · exact ⟨[74,161,32,137,103,76,113,158,26,127,168,72,132,62,53,68,141,16,40,29,177,5,34,188,23,175,51,183,4,10,136,181,109,36,150,77,7,8,87,155,162,164,70,66,171,128,135,96,24,9,48,154,144,67,124,105,163,104,156,170,122,43,11,182,28,138,3,110,184,126,54,78,117,101,185,56,180,65,118,45,85,2,63,134,83,151,157,6,50,84,107,92,95,79,93,97,140,64,173,81,60,38,39,33,58,148,169,30,61,20,153,59,130,88,57,114,147,116,49,129,12,165,115,142,145,111,187,121,89,19,42,73,98,13,15,69,17,80,90,94,46,102,37,1,139,75,119,108,18,25,47,123,52,146,35,86,106,27,0,21,159,176,99,100,82,167,174,71,14,189,178,120,55,160,179,31,172,143,166,152,22,149,133,41,131,125,44,186,91,112], by unfold certified; decide +kernel⟩
  · exact ⟨[56,34,157,103,155,182,167,21,101,72,116,43,135,92,177,47,6,28,133,164,148,79,104,189,134,94,85,55,27,0,136,169,125,83,100,179,18,15,31,46,80,131,149,173,51,184,44,65,20,39,57,178,166,75,118,37,91,2,144,60,152,7,107,73,25,170,105,158,126,165,59,162,1,68,88,81,142,82,97,114,71,140,172,180,147,89,52,120,151,123,42,99,76,23,122,183,156,9,112,174,22,186,40,86,176,69,67,62,45,108,66,11,102,33,127,3,106,48,124,41,141,93,90,84,70,143,54,13,58,113,36,171,26,185,98,138,154,150,96,32,53,4,159,14,161,129,153,145,30,50,17,77,24,109,146,139,175,35,117,115,12,64,8,10,187,78,110,16,163,188,29,111,63,181,160,38,87,19,168,119,74,95,132,49,61,130,5,121,128,137], by unfold certified; decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert205 (b : Bool) : ∃ v : List ℤ, certified 205 b v := by
  cases b
  · exact ⟨[17,11,55,58,56,44,46,107,41,33,193,189,129,141,112,135,71,171,174,111,176,119,134,75,194,200,54,18,115,159,186,102,173,110,117,204,6,31,125,65,166,179,51,163,94,73,80,10,160,66,67,127,37,124,21,126,88,184,87,81,84,122,131,113,154,97,4,19,180,40,132,128,158,76,182,108,143,116,106,196,157,30,138,178,145,167,114,105,149,98,42,188,136,170,5,140,104,15,53,22,187,151,70,197,100,3,23,152,146,103,201,79,2,50,91,60,93,162,199,92,43,147,49,101,45,165,69,16,99,12,32,63,77,83,177,144,181,155,190,82,29,48,175,191,130,95,192,39,85,61,137,123,198,133,20,90,47,62,64,120,156,183,27,52,14,74,109,142,9,28,59,89,78,153,96,203,195,161,150,148,13,8,7,26,35,1,121,24,139,185,0,164,68,202,172,72,25,168,36,34,118,38,86,169,57], by unfold certified; decide +kernel⟩
  · exact ⟨[176,83,95,145,146,123,19,87,1,186,144,10,52,9,26,70,82,56,86,118,172,137,169,43,94,163,28,191,7,30,179,193,49,23,153,27,85,174,91,99,14,90,98,148,100,126,112,156,96,107,24,60,31,84,40,195,62,141,181,110,35,20,53,170,25,196,54,29,125,59,22,134,79,185,127,130,6,160,8,47,75,71,88,104,162,46,142,203,199,177,192,198,55,180,143,80,38,0,33,159,106,178,41,103,15,16,17,200,168,37,147,12,74,51,93,108,154,157,161,173,3,92,121,190,194,167,201,187,72,65,44,105,63,155,150,45,77,102,18,165,184,139,119,197,50,5,2,152,183,128,158,76,151,188,115,36,57,109,135,67,81,21,124,114,11,48,132,66,101,204,182,117,73,175,129,140,42,116,39,69,89,111,166,113,97,189,136,133,202,64,164,78,34,120,138,122,58,131,68,13,32,149,171,4,61], by unfold certified; decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert220 (b : Bool) : ∃ v : List ℤ, certified 220 b v := by
  cases b
  · exact ⟨[22,158,183,196,20,166,4,179,9,72,184,66,16,144,110,75,133,194,34,106,148,98,210,86,213,111,147,84,0,141,182,206,15,41,32,142,61,42,60,197,195,88,124,25,12,80,143,97,101,119,129,57,33,5,94,192,37,102,93,21,185,171,205,209,27,140,54,172,207,43,116,117,115,120,39,62,83,55,134,28,121,24,76,107,149,1,201,38,214,79,215,3,178,193,30,14,7,53,78,167,35,11,165,89,154,164,56,118,99,59,87,169,123,81,63,157,159,58,85,108,125,177,200,135,155,105,91,136,51,181,132,126,162,217,50,52,216,112,139,114,130,104,161,103,44,74,128,92,212,96,77,203,163,190,2,191,211,176,45,13,65,113,204,127,64,8,95,173,122,186,146,202,49,82,198,47,70,180,175,100,218,160,29,18,188,199,36,189,145,187,69,40,31,152,19,17,219,174,208,10,23,137,90,138,168,170,73,26,151,48,131,156,46,150,67,71,153,6,109,68], by unfold certified; decide +kernel⟩
  · exact ⟨[215,218,40,184,79,126,141,162,115,181,87,34,65,199,93,149,147,63,101,26,178,9,108,37,94,29,163,204,51,104,59,167,32,24,114,138,146,0,209,86,132,102,188,45,30,191,92,193,206,31,3,97,123,98,124,214,4,48,177,106,143,89,205,21,134,50,2,8,189,78,46,210,197,68,90,44,43,128,109,171,84,16,165,7,170,23,133,208,145,190,42,85,88,105,99,118,129,61,139,18,150,81,95,113,107,12,200,14,140,6,148,195,164,173,202,13,39,182,67,125,66,160,5,83,75,157,38,156,10,117,185,131,142,56,71,52,175,158,180,172,33,69,161,47,54,217,80,76,100,154,27,62,70,174,130,216,183,169,196,25,121,57,144,155,22,120,96,203,136,28,179,212,73,153,166,1,137,53,219,19,103,82,151,111,159,192,116,36,55,119,213,60,168,11,186,122,58,198,211,49,20,17,41,187,201,135,35,110,194,207,15,74,72,64,176,127,91,112,77,152], by unfold certified; decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert235 (b : Bool) : ∃ v : List ℤ, certified 235 b v := by
  cases b
  · exact ⟨[61,103,100,7,101,224,211,205,80,108,75,218,135,72,102,130,233,47,181,89,59,231,120,138,36,38,118,196,122,110,117,176,182,109,177,22,219,215,68,24,128,90,173,228,63,56,186,160,165,197,170,48,83,34,0,180,65,222,140,13,64,190,69,199,66,115,217,216,150,162,33,166,15,35,179,77,46,230,227,119,221,156,16,2,208,229,54,151,134,17,94,79,136,200,232,146,19,91,121,74,107,40,41,223,5,4,9,132,76,12,192,129,53,42,31,125,220,174,1,78,153,183,154,98,149,213,142,20,50,126,8,60,70,3,88,143,202,139,51,26,44,148,203,45,106,67,234,184,163,27,43,39,206,37,97,198,147,144,96,92,185,95,111,226,85,104,204,167,62,195,201,178,157,81,52,86,169,84,172,133,155,21,116,188,49,55,158,113,11,171,209,210,6,14,164,191,10,159,105,124,207,187,212,168,193,57,114,123,93,131,152,30,87,82,58,225,18,71,194,141,214,112,32,73,161,23,127,189,145,28,25,29,137,99,175], by unfold certified; decide +kernel⟩
  · exact ⟨[179,22,217,55,216,215,120,0,102,176,200,188,186,38,153,160,116,65,147,100,62,183,142,230,145,225,129,48,93,5,110,78,59,82,4,19,2,151,33,32,189,210,199,89,72,108,111,43,166,146,51,113,83,98,9,212,221,41,7,156,227,124,30,136,39,122,226,117,187,15,170,139,233,169,37,87,125,50,150,69,135,67,137,8,198,92,218,203,104,158,154,177,197,164,112,53,56,20,97,99,18,213,184,191,168,86,195,119,12,202,165,162,79,103,196,159,85,172,73,214,25,81,106,6,134,70,220,138,229,14,224,118,35,107,63,163,31,49,178,114,193,140,76,127,148,66,143,232,173,192,133,74,231,3,174,185,34,223,40,90,75,88,71,157,57,152,206,77,204,21,201,207,44,219,190,16,52,46,181,24,27,205,60,222,175,42,80,131,180,132,95,11,68,155,141,47,45,182,128,171,61,105,234,96,167,23,149,91,10,26,29,144,115,54,94,58,130,209,64,17,208,228,101,211,36,1,161,194,109,84,123,121,126,28,13], by unfold certified; decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert250 (b : Bool) : ∃ v : List ℤ, certified 250 b v := by
  cases b
  · exact ⟨[234,225,128,30,181,78,126,60,42,53,63,22,172,18,72,12,231,35,161,219,121,120,8,196,91,16,168,150,131,118,79,223,10,82,0,5,94,71,207,27,145,125,190,144,119,147,136,102,173,137,242,203,93,29,206,106,238,89,122,243,195,52,58,101,75,13,134,111,47,50,41,57,191,80,232,170,36,87,123,2,81,151,138,88,15,179,19,208,209,159,43,175,222,189,67,38,4,233,245,24,115,155,48,133,31,228,160,167,146,154,140,188,237,220,104,68,66,116,114,169,99,174,9,20,240,86,34,61,64,14,224,103,157,127,44,32,49,149,221,76,51,124,211,130,200,202,28,73,100,21,74,184,83,25,201,194,46,186,152,185,62,164,239,139,180,77,230,105,241,171,95,39,182,246,59,54,218,213,142,229,178,227,107,6,143,132,65,226,198,158,192,153,96,85,1,56,249,90,235,156,217,7,45,166,148,97,244,212,193,236,183,215,199,165,176,210,248,112,113,187,110,141,11,23,33,214,40,135,205,108,109,204,37,98,216,84,162,117,17,197,129,177,26,70,69,92,55,163,3,247], by unfold certified; decide +kernel⟩
  · exact ⟨[239,192,79,135,156,165,51,1,218,117,149,141,144,11,46,82,119,202,150,210,143,185,222,90,219,38,7,212,232,227,194,173,3,249,36,61,60,196,168,246,224,8,52,136,208,120,43,155,172,151,34,40,201,179,17,122,158,186,83,118,178,146,193,85,41,30,183,154,190,128,213,217,66,45,133,162,139,23,112,0,127,189,121,47,129,54,105,99,207,22,226,169,100,13,245,21,94,89,50,103,29,116,181,109,26,113,88,137,243,86,199,211,5,104,157,78,31,110,114,14,32,115,200,244,191,28,147,80,148,131,233,20,238,65,107,74,180,102,152,69,81,27,71,170,48,33,223,205,57,19,49,240,241,35,84,97,98,70,166,247,15,106,42,6,93,126,44,174,130,77,153,220,62,230,123,12,175,198,234,53,55,214,76,10,159,195,63,236,206,177,64,140,221,164,75,59,142,73,67,37,95,87,134,248,235,125,203,216,124,229,101,242,231,56,24,9,182,204,2,18,58,184,161,25,132,228,145,215,72,209,237,16,96,4,187,92,108,197,167,160,188,68,225,171,39,163,138,176,111,91], by unfold certified; decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert265 (b : Bool) : ∃ v : List ℤ, certified 265 b v := by
  cases b
  · exact ⟨[21,131,38,117,255,195,57,110,66,224,158,126,263,225,36,73,234,20,194,191,148,192,227,240,46,79,44,182,123,136,258,82,257,4,55,144,237,180,95,90,204,106,214,22,140,43,120,85,162,188,134,228,93,10,133,156,101,74,113,149,151,56,60,187,174,217,47,139,51,238,72,172,210,97,252,138,84,233,100,170,241,29,223,127,185,91,92,49,94,32,209,27,236,251,107,25,17,104,124,167,253,221,186,250,132,165,212,122,203,80,6,65,71,98,193,30,175,201,135,219,232,181,31,197,215,178,3,169,0,2,198,1,41,184,26,137,11,164,155,246,157,254,99,159,199,63,109,125,37,130,116,259,53,16,242,118,114,77,83,154,261,200,211,88,105,147,264,75,213,59,68,142,108,168,218,141,45,183,226,244,189,115,15,160,243,143,61,52,260,205,216,153,64,249,58,69,171,39,42,262,54,119,103,111,62,177,145,179,163,33,19,222,28,248,202,230,70,102,173,152,9,121,231,247,239,7,50,235,24,23,40,129,18,87,150,81,86,220,229,256,89,14,67,206,112,5,34,176,166,13,190,48,161,245,96,208,146,78,196,8,207,12,35,128,76], by unfold certified; decide +kernel⟩
  · exact ⟨[90,230,72,126,71,121,19,17,44,136,152,188,109,80,232,135,204,13,162,75,236,241,215,157,120,176,1,12,248,52,117,168,142,186,10,101,5,129,41,70,100,178,85,66,55,37,163,24,240,144,175,221,239,218,229,257,192,56,255,143,97,187,57,7,6,199,50,49,145,184,58,95,87,213,133,68,180,165,86,212,226,244,134,251,151,252,247,161,177,193,65,242,210,53,29,182,96,132,124,237,202,113,197,189,111,98,207,123,185,23,148,15,107,195,74,46,48,25,73,228,35,61,260,156,245,76,31,130,30,263,249,128,4,194,169,67,116,200,211,34,127,131,118,78,209,216,3,172,22,89,217,112,94,190,28,170,235,149,198,179,233,140,92,147,262,214,106,243,81,33,174,26,114,110,159,254,64,205,154,62,253,250,155,246,150,138,220,146,125,16,91,103,208,201,84,99,206,32,40,227,196,54,261,39,105,21,93,59,104,8,141,160,181,258,79,173,225,63,38,222,69,0,167,51,158,36,164,14,183,191,18,47,43,2,171,203,137,9,256,166,11,82,115,264,231,153,223,102,27,122,77,108,83,234,139,42,45,224,20,219,60,238,88,259,119], by unfold certified; decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert280 (b : Bool) : ∃ v : List ℤ, certified 280 b v := by
  cases b
  · exact ⟨[216,118,69,86,55,245,200,206,240,1,235,160,57,87,269,156,3,224,133,82,39,25,163,49,126,134,8,170,135,38,229,154,260,130,178,95,243,10,268,100,155,278,165,151,80,114,70,47,98,132,137,111,254,251,236,275,16,159,24,183,99,96,142,33,68,56,192,188,29,146,67,127,58,244,124,259,72,101,162,131,103,172,102,9,195,50,180,191,209,153,158,220,74,182,257,223,59,174,76,22,190,249,60,125,197,228,44,214,15,43,184,242,79,143,26,276,75,157,169,263,54,258,89,119,6,234,238,45,66,78,212,201,88,37,51,264,5,173,248,53,150,122,144,85,164,161,41,0,253,77,2,136,262,194,179,104,31,116,42,28,215,227,202,97,73,246,34,105,185,198,123,140,32,277,121,199,221,272,117,217,63,62,247,267,168,152,203,145,84,181,250,113,141,20,110,219,17,52,21,233,90,27,108,225,93,208,120,273,23,222,46,210,177,147,176,167,4,138,261,166,218,213,175,139,271,241,18,196,64,40,266,186,193,94,36,129,81,205,265,71,239,204,106,255,237,270,230,207,232,148,149,274,35,14,226,231,13,279,61,30,115,128,112,12,91,171,65,83,19,189,107,109,92,11,7,256,187,211,252,48], by unfold certified; decide +kernel⟩
  · exact ⟨[60,161,154,110,34,13,18,140,144,263,20,47,227,211,28,76,9,245,115,108,271,84,46,160,57,63,221,237,189,90,64,105,56,244,155,26,181,121,239,120,167,6,158,255,157,54,3,65,118,72,97,70,99,238,91,260,131,276,104,101,151,159,117,137,83,185,175,232,52,174,172,132,48,170,50,42,197,5,0,156,194,169,95,53,268,203,17,85,210,233,265,220,217,218,14,196,252,113,112,275,205,12,126,212,78,207,143,37,98,40,240,25,31,208,250,122,130,148,7,16,254,230,269,198,178,186,165,204,264,176,149,246,272,214,191,88,107,39,247,223,234,43,183,35,129,179,229,262,279,38,201,273,27,61,23,163,184,168,222,11,242,114,24,193,225,10,142,103,192,206,164,226,136,2,258,19,202,44,94,277,81,231,74,182,75,270,87,62,171,253,199,8,59,278,146,224,150,73,45,134,102,109,236,49,21,135,190,166,58,219,266,89,180,216,82,188,4,267,123,1,119,68,33,79,187,86,251,147,29,100,55,106,249,177,209,274,111,228,30,152,138,22,124,96,162,133,15,256,195,69,71,241,32,125,248,77,93,243,66,116,51,128,36,92,200,141,173,259,139,127,261,153,215,235,41,145,67,257,80,213], by unfold certified; decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem cert295 (b : Bool) : ∃ v : List ℤ, certified 295 b v := by
  cases b
  · exact ⟨[234,283,159,54,83,44,259,235,105,136,89,196,53,35,294,227,215,96,177,57,3,256,111,277,127,225,244,10,236,112,34,117,11,148,125,1,278,42,149,80,85,240,181,73,56,92,79,146,179,98,166,172,158,249,84,25,263,9,65,15,132,120,275,81,241,165,220,33,217,50,38,154,170,153,113,68,243,281,201,88,187,74,90,167,272,94,91,208,292,122,109,265,63,269,26,286,72,115,157,248,210,200,116,190,93,133,119,184,49,282,195,194,285,31,289,186,62,183,221,230,270,22,290,21,129,162,134,140,233,151,247,66,224,147,55,163,193,250,258,118,20,188,82,180,139,253,12,30,37,47,155,252,267,130,211,218,43,135,114,131,213,7,254,214,291,242,255,104,28,175,138,46,41,199,239,36,58,232,71,207,185,212,152,205,168,178,228,14,48,128,257,51,261,141,276,75,27,97,161,182,86,268,245,45,101,145,271,52,293,150,40,67,156,18,64,222,229,59,110,280,171,100,223,4,108,274,107,284,237,164,142,198,6,219,69,279,121,23,99,106,226,32,231,287,78,126,29,204,144,216,209,288,169,197,70,246,174,238,8,173,203,143,2,19,251,202,264,260,123,60,17,102,0,176,206,124,39,24,273,103,137,95,13,76,160,191,5,16,61,77,87,189,192,266,262], by unfold certified; decide +kernel⟩
  · exact ⟨[18,39,9,24,62,260,102,225,143,209,283,80,162,2,193,61,261,259,288,171,179,165,238,174,65,196,157,140,292,21,31,252,226,63,242,201,79,181,254,151,202,250,27,8,7,282,285,188,228,249,87,198,48,52,203,94,189,25,19,20,145,56,64,100,207,154,240,232,294,244,275,16,144,153,276,279,263,245,54,103,89,137,267,235,152,92,32,234,98,17,190,270,81,163,147,57,121,59,218,26,77,195,114,141,51,214,85,274,268,155,172,258,134,38,277,160,33,286,91,50,12,78,49,104,229,251,110,119,146,126,278,241,164,34,111,74,97,3,90,205,73,67,231,212,187,71,45,289,256,220,120,290,106,158,88,178,293,72,149,206,208,136,66,173,22,123,0,236,108,176,223,53,128,83,230,69,36,167,186,95,156,148,224,210,23,99,177,175,239,37,6,132,222,197,213,131,150,284,118,124,122,233,70,204,101,159,142,130,82,113,35,14,133,191,281,40,247,76,44,84,116,75,221,248,216,180,30,107,168,217,272,105,246,117,291,257,93,243,264,139,47,5,170,199,46,194,55,112,1,211,86,129,219,10,269,237,271,60,11,161,184,182,273,135,287,166,169,58,4,253,28,43,215,125,41,185,227,68,13,200,29,280,265,127,138,115,192,183,266,262,15,96,42,109,255], by unfold certified; decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- Both endpoint choices on every pair in the spanning order-five subgroup
cliques, simultaneously in one Latin square for each endpoint choice. -/
theorem admissible {n : ℕ} [NeZero n] (hn : n%15=10) (bounded : n≤295) (b : Bool) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ ∀ (r : Fin n) (t : ℕ), t ∈ range 4 →
      rowDist L r (r+Fin.ofNat n ((t+1)*(n/5))) = ((n:ℤ)-1)*(n+2)/3 + if b then 2 else 0 := by
  have opts : n=10 ∨ n=25 ∨ n=40 ∨ n=55 ∨ n=70 ∨ n=85 ∨ n=100 ∨ n=115 ∨ n=130 ∨ n=145 ∨ n=160 ∨ n=175 ∨ n=190 ∨ n=205 ∨ n=220 ∨ n=235 ∨ n=250 ∨ n=265 ∨ n=280 ∨ n=295 := by omega
  rcases opts with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst n
  · obtain ⟨v,hv⟩ := cert10 b
    exact from_certified hv
  · obtain ⟨v,hv⟩ := cert25 b
    exact from_certified hv
  · obtain ⟨v,hv⟩ := cert40 b
    exact from_certified hv
  · obtain ⟨v,hv⟩ := cert55 b
    exact from_certified hv
  · obtain ⟨v,hv⟩ := cert70 b
    exact from_certified hv
  · obtain ⟨v,hv⟩ := cert85 b
    exact from_certified hv
  · obtain ⟨v,hv⟩ := cert100 b
    exact from_certified hv
  · obtain ⟨v,hv⟩ := cert115 b
    exact from_certified hv
  · obtain ⟨v,hv⟩ := cert130 b
    exact from_certified hv
  · obtain ⟨v,hv⟩ := cert145 b
    exact from_certified hv
  · obtain ⟨v,hv⟩ := cert160 b
    exact from_certified hv
  · obtain ⟨v,hv⟩ := cert175 b
    exact from_certified hv
  · obtain ⟨v,hv⟩ := cert190 b
    exact from_certified hv
  · obtain ⟨v,hv⟩ := cert205 b
    exact from_certified hv
  · obtain ⟨v,hv⟩ := cert220 b
    exact from_certified hv
  · obtain ⟨v,hv⟩ := cert235 b
    exact from_certified hv
  · obtain ⟨v,hv⟩ := cert250 b
    exact from_certified hv
  · obtain ⟨v,hv⟩ := cert265 b
    exact from_certified hv
  · obtain ⟨v,hv⟩ := cert280 b
    exact from_certified hv
  · obtain ⟨v,hv⟩ := cert295 b
    exact from_certified hv
end FiveFinite

namespace PrimePalette

/-- Multiplier copies of any prime-order palette cover every unordered pair
once at each nonzero displacement. The right side counts both orientations. -/
theorem multiplier_cover {q : ℕ} [Fact q.Prime] (hq : q%2=1)
    (v : ZMod q → ℤ) (t : ZMod q) (ht : t≠0) :
    2*(∑ u ∈ univ.filter (fun u : ZMod q => 0<u.val ∧ u.val≤(q-1)/2),
        ∑ x : ZMod q, |v (u*x)-v (u*(x+t))|) =
      ∑ x : ZMod q, ∑ y : ZMod q, |v x-v y| := by
  let S := univ.filter (fun u : ZMod q => 0<u.val ∧ u.val≤(q-1)/2)
  let g (u : ZMod q) := ∑ x : ZMod q, |v (u*x)-v (u*(x+t))|
  have reindex (u : ZMod q) :
      g u = ∑ x : ZMod q, |v x-v (x+u*t)| := by
    by_cases zero : u=0
    · simp [g,zero]
    · simp only [g,mul_add]
      exact Equiv.sum_comp (Equiv.mulLeft₀ u zero) (fun x => |v x-v (x+u*t)|)
  have opposite (u : ZMod q) : g (-u)=g u := by
    rw [reindex,reindex,neg_mul]
    rw [← Equiv.sum_comp (Equiv.addRight (u*t)) (fun x => |v x-v (x+ -(u*t))|)]
    simp only [Equiv.coe_addRight,add_neg_cancel_right]
    apply sum_congr rfl;intro x _;rw [abs_sub_comm]
  have z : g 0=0 := by simp [g]
  have split (u : ZMod q) :
      (if u∈S then g u else 0)+(if -u∈S then g (-u) else 0)=g u := by
    by_cases zero : u=0
    · simp [zero,z,S]
    have : NeZero u := ⟨zero⟩
    have non := (ZMod.val_eq_zero u).not.mpr zero
    have lt := ZMod.val_lt u
    have rev := ZMod.val_neg_of_ne_zero u
    have comp : u∈S ↔ -u∉S := by
      simp only [S,mem_filter,mem_univ,true_and,rev]
      omega
    by_cases yes : u∈S
    · simp [yes,comp.mp yes]
    · have hrev : -u∈S := by by_contra ng;exact yes (comp.mpr ng)
      simp [yes,hrev,opposite]
  have revsum :
      (∑ u : ZMod q, if -u∈S then g (-u) else 0) = ∑ u : ZMod q, if u∈S then g u else 0 :=
    Equiv.sum_comp (Equiv.neg _) (fun u => if u∈S then g u else 0)
  have hsum : (∑ u : ZMod q, g u)=2*∑ u∈S,g u := by
    rw [← sum_congr rfl (fun u _ => split u),sum_add_distrib,revsum]
    simp [two_mul]
  change 2*(∑ u ∈ S,g u)=_
  rw [← hsum]
  simp_rw [reindex]
  rw [sum_comm]
  apply sum_congr rfl;intro x _
  exact Equiv.sum_comp ((Equiv.mulRight₀ t ht).trans (Equiv.addLeft x))
    (fun y => |v x-v y|)


private theorem cayley_rows {n : ℕ} {G : Type*} [Fintype G] [AddCommGroup G]
    (name layout : G ≃ Fin n) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ ∀ (r : Fin n) (d : G),
      rowDist L r (name (name.symm r+d)) =
        ∑ x : G, |((layout x).val:ℤ)-(layout (x+d)).val| := by
  let R (r : Fin n) := name.symm.trans ((Equiv.addRight (name.symm r)).trans layout)
  have column (x : Fin n) : Function.Injective (fun r => R r x) := by
    intro r t eq
    exact name.symm.injective (add_left_cancel (layout.injective eq))
  refine ⟨fun r c => (R r).symm c, ⟨fun r => (R r).symm.bijective, fun c =>
    Finite.injective_iff_bijective.mp ?_⟩, ?_⟩
  · intro r t h
    apply column ((R r).symm c)
    change R r ((R r).symm c) = R t ((R r).symm c)
    change (R r).symm c=(R t).symm c at h
    rw [Equiv.apply_symm_apply,h,Equiv.apply_symm_apply]
  · intro r d
    rw [position_distance,← Equiv.sum_comp name]
    simp only [R,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.coe_addRight]
    simpa [add_assoc] using Equiv.sum_comp (Equiv.addRight (name.symm r))
      (fun x => |((layout x).val:ℤ)-(layout (x+d)).val|)

/-- With a bijective physical rank assignment, the multiplier identity controls
the same subgroup in every row of one Latin square. -/
theorem latin_of_palettes {q k n : ℕ} [Fact q.Prime] [NeZero k] (hq : q%2=1)
    {B : Type*} [Fintype B] (name layout : (Fin k × ZMod q) ≃ Fin n)
    (indices : (B × ↥(univ.filter (fun u : ZMod q => 0<u.val ∧ u.val≤(q-1)/2))) ≃ Fin k)
    (pal : B → ZMod q → ℤ) (scale : B → ℤ) (hs : ∀ b, 0 ≤ scale b)
    (off : Fin k → ℤ) (h : ∀ (b : B) u (x : ZMod q),
      ((layout (indices (b,u),x)).val:ℤ)=scale b*pal b (u.val*x)+off (indices (b,u))) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧
      ∀ (r : Fin n) (d : ZMod q), d≠0 →
        2*rowDist L r (name (name.symm r+(0,d))) =
          ∑ b, scale b*∑ x : ZMod q, ∑ y : ZMod q, |pal b x-pal b y| := by
  obtain ⟨L,lat,dist⟩ := cayley_rows name layout
  refine ⟨L,lat,?_⟩
  intro r d hd
  rw [dist,Fintype.sum_prod_type,← Equiv.sum_comp indices]
  simp only [Fintype.sum_prod_type,Prod.mk_add_mk,add_zero,h,add_sub_add_right_eq_sub,
    ← mul_sub,abs_mul,abs_of_nonneg (hs _)]
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  have ell := multiplier_cover hq (pal b) d hd
  rw [← Finset.sum_coe_sort] at ell
  simp only [← mul_sum]
  linear_combination scale b*ell

/-- A monotone finite tuning procedure whose jumps are at most `k` can stop
with any positive residual in the indicated bounded interval. -/
theorem crossing {f : ℕ → ℤ} {R k : ℤ} {n : ℕ} (h0 : f 0=0) (lo : 3≤R)
    (hi : R-2≤f n) (step : ∀ i<n, f (i+1)≤f i+k) :
    ∃ i<n, 3≤R-f i ∧ R-f i≤k+2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hit : R-2≤f n
    · obtain ⟨i,u,v⟩ := ih hit (fun j hj => step j (by omega))
      exact ⟨i,by omega,v⟩
    · have h := step n (by omega)
      exact ⟨n,by omega,by omega,by omega⟩

/-- Independent primary role pairs can realize every permitted aggregate
exchange cost by assigning a zero or an integer in `[3,B+1]` per pair. -/
theorem reserve {B r x : ℕ} (hB : 4≤B) (small : x=0 ∨ 3≤x) (bound : x≤(B+1)*r) :
    ∃ w : Fin r → ℕ, (∀ i, w i=0 ∨ 3≤w i ∧ w i≤B+1) ∧ ∑ i,w i=x := by
  induction r generalizing x with
  | zero => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,by simp_all⟩
  | succ r ih =>
    by_cases z : x≤B+1
    · refine ⟨Fin.cases x (fun _ => 0),?_,?_⟩
      · intro i;refine Fin.cases ?_ (fun _ => ?_) i
        · rcases small with s|s
          · exact Or.inl s
          · exact Or.inr ⟨s,z⟩
        · exact Or.inl rfl
      · simp [Fin.sum_univ_succ]
    · let c := min (B+1) (x-3)
      have rc : 3≤c ∧ c≤B+1 := by dsimp [c];omega
      have rem : 3≤x-c := by dsimp [c];omega
      have rb : x-c≤(B+1)*r := by
        rw [Nat.mul_succ] at bound
        by_cases h : x-3≤B+1
        · have rr : 0<r := by
            by_cases z' : r=0
            · simp [z'] at bound;omega
            · omega
          have cap : B+1 ≤ (B+1)*r := by simpa using Nat.mul_le_mul_left (B+1) rr
          dsimp [c];rw [min_eq_right h];omega
        · dsimp [c];rw [min_eq_left (by omega)];omega
      obtain ⟨f,ok,sum⟩ := ih (Or.inr rem) rb
      refine ⟨Fin.cases c f,fun i => Fin.cases (Or.inr rc) ok i,?_⟩
      simp [Fin.sum_univ_succ,sum];omega

/-- The area and residue equations force the primary reduction into the
available tuning range for all the widths in the quadratic construction. -/
theorem general_reduction_bounds {m q P B H C W R u b : ℤ}
    (hm : 5 ≤ m) (hp : 7 ≤ P) (hq : q=2*m+1) (hc : 12*C=q*(q^2-1))
    (hw : 6*W=(P*q*m)^2+P*q*m-2+6*b) (hb : b=0 ∨ b=1)
    (hu : 0 ≤ u ∧ u < m) (hr : m*R=P^2*m*C-W-u*(P*m-1))
    (capacity : P^2*q*(q-1) ≤ B*(B-1)*H*(H^2-1)) :
    3 ≤ R ∧ 12*R ≤ B*(B-1)*H*(H^2-1) := by
  have pos : 0 < m := by omega
  have b₁ : 0≤b ∧ b≤1 := by omega
  have eq : 12*m*R=P^2*m*q*(q-1)-2*P*q*m+4-12*b-12*u*(P*m-1) := by
    subst q
    linear_combination 12*hr+P^2*m*hc-2*hw
  have posq : 0 ≤ q := by omega
  have pospq : 0 ≤ P*q := mul_nonneg (by omega) posq
  have minN : (2:ℤ) ≤ P*q*m := by
    calc (2:ℤ) ≤ 7*11*5 := by norm_num
         _ ≤ _ := by gcongr; omega
  have ar : 0≤P*m-1 := by
    have e : (7:ℤ)*5≤P*m := by gcongr
    omega
  have umax := mul_nonneg (show 0 ≤ m-u by omega) ar
  have umin := mul_nonneg hu.1 ar
  have lower : 0≤ P^2*m*q*(q-1)-2*P*q*m+4-12-12*m*(P*m-1)-36*m := by
    let x := m-5
    let y := P-7
    have ix : 0≤x := by dsimp [x];omega
    have iy : 0≤y := by dsimp [y];omega
    have mx : m=x+5 := by dsimp [x];omega
    have py : P=y+7 := by dsimp [y];omega
    rw [hq,mx,py];ring_nf;positivity
  constructor
  · by_contra! h
    have := mul_pos pos (show 0<3-R by omega)
    nlinarith
  · have upper : 12*R≤P^2*q*(q-1) := by
      by_contra! h
      have := mul_pos pos (show 0<12*R-P^2*q*(q-1) by omega)
      nlinarith
    exact upper.trans capacity

/-- All documented widths satisfy the final bulk-capacity inequality. -/
theorem bulk_capacity {m q P B H : ℤ} (hq : q=2*m+1) (hp : P=B+2)
    (cases : (11 ≤ m ∧ H=m ∧ 5≤B) ∨ (m=8 ∧ H=8 ∧ 11≤B) ∨ (m=5 ∧ H=7 ∧ 11≤B)) :
    P^2*q*(q-1) ≤ B*(B-1)*H*(H^2-1) := by
  subst q; subst P
  rcases cases with ⟨hm,he,hB⟩|⟨rfl,rfl,hB⟩|⟨rfl,rfl,hB⟩
  · subst H
    have eB := mul_nonneg (show 0≤B-5 by omega) (show 0≤29*B+16 by omega)
    have em := mul_nonneg (show 0 ≤ m-11 by omega) (show 0≤20*m+24 by omega)
    have A : 0≤49*B*(B-1)-20*(B+2)^2 := by nlinarith
    have T : 0≤20*m*(m^2-1)-49*(2*m+1)*(2*m) := by
      have u : 0≤20*m^2-196*m-118 := by nlinarith
      nlinarith [mul_nonneg (by omega : 0 ≤ m) u]
    have x := mul_nonneg A (show 0≤(2*m+1)*(2*m) by positivity)
    have y := mul_nonneg T (show 0≤B*(B-1) by exact mul_nonneg (by omega) (by omega))
    nlinarith
  · have := mul_nonneg (show 0≤B-11 by omega) (show 0≤59*B+40 by omega)
    nlinarith [sq_nonneg B]
  · have := mul_nonneg (show 0≤B-11 by omega) (show 0≤59*B+40 by omega)
    nlinarith [sq_nonneg B]

/-- The energy of a sorted integer palette is twice its weighted rank sum. -/
theorem ordered_palette {n : ℕ} (p : Fin n → ℤ) (hp : Monotone p) :
    (∑ i : Fin n, ∑ j : Fin n, |p i-p j|) =
      2*∑ j : Fin n,(2*(j.val:ℤ)+1-n)*p j := by
  let A (i j : Fin n) : ℤ := if i < j then p j-p i else 0
  have split (i j:Fin n) : |p i-p j|=A i j+A j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [A,h,not_lt.mpr h.le,abs_of_nonpos (sub_nonpos.mpr (hp h.le))]
    · simp [A,h]
    · simp [A,h,not_lt.mpr h.le,abs_of_nonneg (sub_nonneg.mpr (hp h.le))]
  have lo (v : Fin n) : (∑ i : Fin n, if i < v then p v else 0) = (v.val:ℤ)*p v := by
    rw [← sum_filter]
    have eq : univ.filter (fun i : Fin n => i < v)=Iio v := by ext; simp
    rw [eq];simp [Fin.card_Iio]
  have hi (v : Fin n) : (∑ i : Fin n, if v < i then p v else 0) = ((n:ℤ)-1-v.val)*p v := by
    rw [← sum_filter]
    have eq : univ.filter (fun i : Fin n => v < i)=Ioi v := by ext; simp
    have bd := v.isLt
    rw [eq];simp only [sum_const, Fin.card_Ioi,nsmul_eq_mul]
    congr 1;omega
  have a (i j : Fin n) :
      A i j=(if i < j then p j else 0)-(if i < j then p i else 0) := by
    by_cases h : i < j <;> simp [A,h]
  have half : (∑ i:Fin n,∑ j:Fin n,A i j) =
      ∑ j : Fin n,(2*(j.val:ℤ)+1-n)*p j := by
    simp_rw [a,sum_sub_distrib]
    rw [sum_comm (f:=fun i j : Fin n => if i < j then p j else 0)]
    simp_rw [lo,hi]
    rw [←sum_sub_distrib]
    apply sum_congr rfl;intro i _;ring
  simp_rw [split,sum_add_distrib]
  rw [sum_comm (f:=fun i j : Fin n => A j i),half];ring

/-- The coefficient of a perfectly interleaved odd palette of size `2m+1`. -/
theorem odd_coefficient (m : ℕ) :
    12*∑ j ∈ range (2*m+1), ((j:ℤ)-m)*j =
      (2*(m:ℤ)+1)*((2*m+1)^2-1) := by
  have powers (n : ℕ) : 2*∑ j ∈ range n, (j:ℤ)=(n:ℤ)*(n-1) ∧
      6*∑ j ∈ range n,(j:ℤ)^2=(n:ℤ)*(n-1)*(2*n-1) := by
    induction n with
    | zero => simp
    | succ k ih => rw [sum_range_succ,sum_range_succ];push_cast;constructor <;> nlinarith [ih.1,ih.2]
  obtain ⟨a,b⟩ := powers (2*m+1)
  push_cast at a b
  simp only [sub_mul,←sq,sum_sub_distrib,←mul_sum]
  linear_combination 2*b-6*(m:ℤ)*a

end PrimePalette

theorem main : H1 → H2 → OMA.R_aist_latin_square_imbalance_1_mod_3_R1.H2 := by
  intro h1 h2 n hn
  by_cases hbig : 82 ≤ n
  · by_cases h85 : n = 85
    · subst n; exact latin85
    obtain ⟨B,e,hb,hr,hc,hw⟩ := h2 n hn hbig h85
    exact of_pairs B e hb hr hc hw
  rcases (by omega : n < 70 ∨ n = 70 ∨ n = 73 ∨ n = 76 ∨ n = 79) with hlt | rfl | rfl | rfl | rfl
  · interval_cases n <;> first
      | omega
      | exact latin1
      | exact latin4
      | exact latin7
      | exact (by obtain ⟨L,hL,hI,_⟩ := nonassociative10; exact ⟨L,hL,by convert hI using 1; norm_num⟩)
      | exact latin13
      | exact product4x4
      | exact latin19
      | exact latin22
      | exact product5x5
      | exact product2x14
      | exact latin31
      | exact latin34
      | exact latin37
      | exact product4x10
      | exact latin43
      | exact latin46
      | exact product7x7
      | exact latin52
      | exact latin55
      | exact latin58
      | exact latin61
      | exact latin64
      | exact latin67
  · obtain ⟨B,e,hb,hr,hc,hw⟩ := h1 70 (Or.inl rfl)
    exact of_pairs B e hb hr hc hw
  · exact latin73
  · obtain ⟨B,e,hb,hr,hc,hw⟩ := h1 76 (Or.inr rfl)
    exact of_pairs B e hb hr hc hw
  · exact latin79

end OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R4
