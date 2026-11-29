import OMAStatements.S_oeis_a389539
import Mathlib

/-!
# OEIS A389539: Maximum Blocked Edges in the Hexagonal Grid

We prove that for every `n : ℕ`, the maximum number `a n` of edges blocked from infinity by `n`
cones in the brick-wall hexagonal grid on `ℤ × ℤ` equals
`max 0 (2 * n - 3 + 3 * floor (((n - 3)^2 + 3) / 12))`.

## Proof Overview
1. **Cube Coordinates**: The brick-wall hexagonal grid is isomorphic to
   `{(p, q, r) ∈ ℤ³ | p + q + r ∈ {0, 1}}`, where `(p, q, r)` with sum `0` is adjacent to
   `(p + 1, q, r)`, `(p, q + 1, r)`, and `(p, q, r + 1)`.
2. **Reduction to Inner Boundary**: For any finite cone set `S`, the enclosed set `E` is finite,
   its inner vertex boundary `B = ∂_in(E)` satisfies `B ⊆ S`, and `2 * blockedCount S` equals the
   sum of degrees in `E`.
3. **Projection Bound & Push-Out**: Writing `I = E \ B`, each `s ∈ B` contributes at most `2` to
   the endpoints of the `p`, `q`, `r` slices of `I`, giving `|P_I| + |Q_I| + |R_I| ≤ |B|` (and
   moreover only vertices with `1` or `2` neighbors in `I` contribute). Hence `|E|` is bounded in
   terms of `|B|`. Pushing out any `s ∈ B` of degree `2` in `E` increases `|E|` and `blockedCount`
   without increasing `|B|`, reducing the upper bound to the case where every `s ∈ B` has degree
   at most `1` in `E`.
4. **2-Sperner Bound via Symmetric Chain Decomposition**: Mapping `I` into
   `[0, A) × [0, B) × [0, C)` via the order isomorphisms of its three coordinate projections gives
   a subset with no 3-chain (since `p + q + r ∈ {0, 1}`). A two-stage symmetric chain decomposition
   bounds `|I|` by the sum of the two middle rank levels, which evaluates via inclusion-exclusion to
   `h(m) = m - 2 + 2 * floor (((m - 3)^2 + 3) / 12)`, yielding `2 * M(E) ≤ 3 * h(n) + n = 2 * f(n)`.
5. **Lower Bound**: For `n ≥ 3`, taking `I` to be the balanced box with side lengths
   `((n + 2) / 3, (n + 1) / 3, n / 3)` and `p + q + r ∈ {0, 1}` achieves `|I| = h(n)` and exactly
   `n` boundary edges leaving `I`, giving `|∂_out(I)| ≤ n` and `blockedCount ≥ f(n)`.
-/

namespace OMA.P389539

open OMA.S_oeis_a389539

/-! ### Section 1: Arithmetic and Rank-Level Counts -/

/-- The target formula as an integer. -/
def formula (n : ℕ) : ℤ :=
  max 0 (2 * (n : ℤ) - 3 + 3 * ((((n : ℤ) - 3) ^ 2 + 3) / 12))

/-- Maximum size of the interior `I` for projection sum `m ≥ 3`. -/
def hVal (m : ℕ) : ℤ :=
  (m : ℤ) - 2 + 2 * ((((m : ℤ) - 3) ^ 2 + 3) / 12)

lemma formula_nonneg (n : ℕ) : 0 ≤ formula n := le_max_left _ _

lemma formula_eq_of_ge_two {n : ℕ} (hn : 2 ≤ n) :
    formula n = 2 * (n : ℤ) - 3 + 3 * ((((n : ℤ) - 3) ^ 2 + 3) / 12) := by
  unfold formula
  have h1 : 0 ≤ (((n : ℤ) - 3) ^ 2 + 3) / 12 := by
    apply Int.ediv_nonneg (by nlinarith) (by norm_num)
  have h2 : 0 ≤ 2 * (n : ℤ) - 3 + 3 * ((((n : ℤ) - 3) ^ 2 + 3) / 12) := by omega
  exact max_eq_right h2

lemma two_mul_formula_eq {n : ℕ} (hn : 2 ≤ n) :
    2 * formula n = 3 * hVal n + (n : ℤ) := by
  rw [formula_eq_of_ge_two hn, hVal]
  ring

lemma hVal_mono {m₁ m₂ : ℕ} (h1 : 3 ≤ m₁) (h12 : m₁ ≤ m₂) : hVal m₁ ≤ hVal m₂ := by
  unfold hVal
  have hsq : ((m₁ : ℤ) - 3) ^ 2 + 3 ≤ ((m₂ : ℤ) - 3) ^ 2 + 3 := by nlinarith
  have hdiv : (((m₁ : ℤ) - 3) ^ 2 + 3) / 12 ≤ (((m₂ : ℤ) - 3) ^ 2 + 3) / 12 :=
    Int.ediv_le_ediv (by norm_num) hsq
  omega

/-- Number of `(i, j, k) ∈ [0, A) × [0, B) × [0, C)` with `i + j + k = s`. -/
def rankCard (A B C s : ℕ) : ℕ :=
  ((Finset.range A ×ˢ (Finset.range B ×ˢ Finset.range C)).filter
    (fun t => t.1 + t.2.1 + t.2.2 = s)).card

lemma card_simplex2 (s : ℕ) :
    ((Finset.range (s + 1) ×ˢ Finset.range (s + 1)).filter
      (fun p => p.1 + p.2 ≤ s)).card = (s + 1) * (s + 2) / 2 := by
  induction s with
  | zero => decide
  | succ s ih =>
    have hsplit :
        ((Finset.range (s + 2) ×ˢ Finset.range (s + 2)).filter (fun p => p.1 + p.2 ≤ s + 1)) =
        ((Finset.range (s + 1) ×ˢ Finset.range (s + 1)).filter (fun p => p.1 + p.2 ≤ s)) ∪
        ((Finset.range (s + 2)).image (fun i => (i, s + 1 - i))) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro ⟨⟨hi, hj⟩, hsum⟩
        by_cases hlt : i + j ≤ s
        · left; exact ⟨⟨by omega, by omega⟩, hlt⟩
        · right; exact ⟨i, hi, rfl, by omega⟩
      · rintro (⟨⟨hi, hj⟩, hsum⟩ | ⟨i', hi', rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · exact ⟨⟨hi', by omega⟩, by omega⟩
    have hdisj : Disjoint
        ((Finset.range (s + 1) ×ˢ Finset.range (s + 1)).filter (fun p => p.1 + p.2 ≤ s))
        ((Finset.range (s + 2)).image (fun i => (i, s + 1 - i))) := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h1 h2
      rcases h2 with ⟨i', hi', rfl, rfl⟩
      omega
    have himg : ((Finset.range (s + 2)).image (fun i => (i, s + 1 - i))).card = s + 2 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using congrArg Prod.fst h),
        Finset.card_range]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, himg]
    have hmul : 2 ∣ (s + 1) * (s + 2) := (Nat.even_mul_succ_self (s + 1)).two_dvd
    have hmul2 : 2 ∣ (s + 2) * (s + 3) := (Nat.even_mul_succ_self (s + 2)).two_dvd
    have h1 := Nat.mul_div_cancel' hmul
    have h2 := Nat.mul_div_cancel' hmul2
    have h3 : (s + 1) * (s + 2) + 2 * (s + 2) = (s + 2) * (s + 3) := by ring
    change (s + 1) * (s + 2) / 2 + (s + 2) = (s + 2) * (s + 3) / 2
    omega

/-- Total number of `(i, j, k) ∈ ℕ³` with `i + j + k = s`. -/
lemma card_nat_triple_sum (s : ℕ) :
    ((Finset.range (s + 1) ×ˢ (Finset.range (s + 1) ×ˢ Finset.range (s + 1))).filter
      (fun t => t.1 + t.2.1 + t.2.2 = s)).card = (s + 1) * (s + 2) / 2 := by
  rw [← card_simplex2 s]
  apply Finset.card_bij (fun t _ => (t.1, t.2.1))
  · intro ⟨i, j, k⟩ ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro ⟨i1, j1, k1⟩ h1 ⟨i2, j2, k2⟩ h2 heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h2
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    congr 1; congr 1; omega
  · intro ⟨i, j⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    refine ⟨(i, j, s - (i + j)), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hp.1.1, hp.1.2, by omega⟩, by omega⟩

lemma card_bad_slice (A s : ℕ) :
    ((Finset.range (s + 1) ×ˢ (Finset.range (s + 1) ×ˢ Finset.range (s + 1))).filter
      (fun t => t.1 + t.2.1 + t.2.2 = s ∧ A ≤ t.1)).card =
    if A ≤ s then (s - A + 1) * (s - A + 2) / 2 else 0 := by
  split_ifs with hAs
  · rw [← card_nat_triple_sum (s - A)]
    apply Finset.card_bij (fun t _ => (t.1 - A, t.2.1, t.2.2))
    · intro ⟨i, j, k⟩ ht
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
      exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
    · intro ⟨i1, j1, k1⟩ h1 ⟨i2, j2, k2⟩ h2 heq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h2
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨h12, rfl, rfl⟩
      congr 1; omega
    · intro ⟨i, j, k⟩ ht
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
      refine ⟨(i + A, j, k), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨i, j, k⟩ _ h
    omega

/-- Exact inclusion-exclusion formula for `rankCard` when `s < A + B, B + C, C + A`. -/
lemma two_mul_rankCard_eq {A B C s : ℕ}
    (h1 : A - 1 ≤ s) (h2 : B - 1 ≤ s) (h3 : C - 1 ≤ s)
    (h12 : s < A + B) (h23 : s < B + C) (h31 : s < C + A) :
    2 * (rankCard A B C s : ℤ) =
      ((s : ℤ) + 1) * ((s : ℤ) + 2) -
      ((s : ℤ) - A + 1) * ((s : ℤ) - A + 2) -
      ((s : ℤ) - B + 1) * ((s : ℤ) - B + 2) -
      ((s : ℤ) - C + 1) * ((s : ℤ) - C + 2) := by
  set U := (Finset.range (s + 1) ×ˢ (Finset.range (s + 1) ×ˢ Finset.range (s + 1))).filter
    (fun t => t.1 + t.2.1 + t.2.2 = s)
  set G := U.filter (fun t => t.1 < A ∧ t.2.1 < B ∧ t.2.2 < C)
  set BA := U.filter (fun t => A ≤ t.1)
  set BB := U.filter (fun t => B ≤ t.2.1)
  set BC := U.filter (fun t => C ≤ t.2.2)
  have hG_eq : G.card = rankCard A B C s := by
    unfold rankCard
    congr 1
    ext ⟨i, j, k⟩
    simp only [G, U, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hsum⟩, hi, hj, hk⟩; exact ⟨⟨hi, hj, hk⟩, hsum⟩
    · rintro ⟨⟨hi, hj, hk⟩, hsum⟩; exact ⟨⟨⟨by omega, by omega, by omega⟩, hsum⟩, hi, hj, hk⟩
  have hU_eq : U = G ∪ BA ∪ BB ∪ BC := by
    ext ⟨i, j, k⟩
    simp only [G, BA, BB, BC, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      by_cases hi : i < A
      · by_cases hj : j < B
        · by_cases hk : k < C
          · left; left; left; exact ⟨h, hi, hj, hk⟩
          · right; exact ⟨h, by omega⟩
        · left; right; exact ⟨h, by omega⟩
      · left; left; right; exact ⟨h, by omega⟩
    · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd_GA : Disjoint G BA := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [G, BA, Finset.mem_filter] at hx1 hx2; omega
  have hd_GAB : Disjoint (G ∪ BA) BB := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [G, BA, BB, U, Finset.mem_union, Finset.mem_filter] at hx1 hx2
    rcases hx1 with ⟨_, _, hj, _⟩ | ⟨⟨_, hsum⟩, hi⟩ <;> omega
  have hd_GABC : Disjoint (G ∪ BA ∪ BB) BC := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [G, BA, BB, BC, U, Finset.mem_union, Finset.mem_filter] at hx1 hx2
    rcases hx1 with (⟨_, _, _, hk⟩ | ⟨⟨_, hsum⟩, hi⟩) | ⟨⟨_, hsum⟩, hj⟩ <;> omega
  have hcardU : U.card = G.card + BA.card + BB.card + BC.card := by
    rw [hU_eq, Finset.card_union_of_disjoint hd_GABC, Finset.card_union_of_disjoint hd_GAB,
      Finset.card_union_of_disjoint hd_GA]
  have hU : U.card = (s + 1) * (s + 2) / 2 := card_nat_triple_sum s
  have hBA : BA.card = if A ≤ s then (s - A + 1) * (s - A + 2) / 2 else 0 := by
    simpa only [BA, U, Finset.filter_filter] using card_bad_slice A s
  have hBB : BB.card = if B ≤ s then (s - B + 1) * (s - B + 2) / 2 else 0 := by
    have hbij : BB.card = ((Finset.range (s + 1) ×ˢ (Finset.range (s + 1) ×ˢ Finset.range (s + 1))).filter
        (fun t => t.1 + t.2.1 + t.2.2 = s ∧ B ≤ t.1)).card := by
      apply Finset.card_bij (fun t _ => (t.2.1, t.1, t.2.2))
      · intro ⟨i, j, k⟩ ht
        simp only [BB, U, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
        exact ⟨⟨ht.1.1.2.1, ht.1.1.1, ht.1.1.2.2⟩, by omega, ht.2⟩
      · intro ⟨i1, j1, k1⟩ _ ⟨i2, j2, k2⟩ _ heq
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩; rfl
      · intro ⟨j, i, k⟩ ht
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
        refine ⟨(i, j, k), ?_, rfl⟩
        simp only [BB, U, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨ht.1.2.1, ht.1.1, ht.1.2.2⟩, by omega⟩, ht.2.2⟩
    rw [hbij, card_bad_slice B s]
  have hBC : BC.card = if C ≤ s then (s - C + 1) * (s - C + 2) / 2 else 0 := by
    have hbij : BC.card = ((Finset.range (s + 1) ×ˢ (Finset.range (s + 1) ×ˢ Finset.range (s + 1))).filter
        (fun t => t.1 + t.2.1 + t.2.2 = s ∧ C ≤ t.1)).card := by
      apply Finset.card_bij (fun t _ => (t.2.2, t.2.1, t.1))
      · intro ⟨i, j, k⟩ ht
        simp only [BC, U, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
        exact ⟨⟨ht.1.1.2.2, ht.1.1.2.1, ht.1.1.1⟩, by omega, ht.2⟩
      · intro ⟨i1, j1, k1⟩ _ ⟨i2, j2, k2⟩ _ heq
        simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩; rfl
      · intro ⟨k, j, i⟩ ht
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
        refine ⟨(i, j, k), ?_, rfl⟩
        simp only [BC, U, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨ht.1.2.2, ht.1.2.1, ht.1.1⟩, by omega⟩, ht.2.2⟩
    rw [hbij, card_bad_slice C s]
  have hterm : ∀ X : ℕ, X - 1 ≤ s →
      2 * ((if X ≤ s then (s - X + 1) * (s - X + 2) / 2 else 0 : ℕ) : ℤ) =
        ((s : ℤ) - X + 1) * ((s : ℤ) - X + 2) := by
    intro X hX
    split_ifs with hle
    · have hd : 2 ∣ (s - X + 1) * (s - X + 2) := Nat.even_mul_succ_self (s - X + 1) |>.two_dvd
      have hnat : 2 * ((s - X + 1) * (s - X + 2) / 2) = (s - X + 1) * (s - X + 2) :=
        Nat.mul_div_cancel' hd
      have hz : ((s - X + 1 : ℕ) : ℤ) = (s : ℤ) - X + 1 := by omega
      have hz2 : ((s - X + 2 : ℕ) : ℤ) = (s : ℤ) - X + 2 := by omega
      calc 2 * (((s - X + 1) * (s - X + 2) / 2 : ℕ) : ℤ)
          = ((2 * ((s - X + 1) * (s - X + 2) / 2) : ℕ) : ℤ) := by push_cast; ring
        _ = (((s - X + 1) * (s - X + 2) : ℕ) : ℤ) := by rw [hnat]
        _ = ((s - X + 1 : ℕ) : ℤ) * ((s - X + 2 : ℕ) : ℤ) := by push_cast; ring
        _ = ((s : ℤ) - X + 1) * ((s : ℤ) - X + 2) := by rw [hz, hz2]
    · have hEq : (s : ℤ) - X + 1 = 0 := by omega
      simp [hEq]
  have hU2 : 2 * ((U.card : ℕ) : ℤ) = ((s : ℤ) + 1) * ((s : ℤ) + 2) := by
    rw [hU]
    have hd : 2 ∣ (s + 1) * (s + 2) := Nat.even_mul_succ_self (s + 1) |>.two_dvd
    have hnat : 2 * ((s + 1) * (s + 2) / 2) = (s + 1) * (s + 2) := Nat.mul_div_cancel' hd
    calc 2 * (((s + 1) * (s + 2) / 2 : ℕ) : ℤ)
        = ((2 * ((s + 1) * (s + 2) / 2) : ℕ) : ℤ) := by push_cast; ring
      _ = (((s + 1) * (s + 2) : ℕ) : ℤ) := by rw [hnat]
      _ = ((s : ℤ) + 1) * ((s : ℤ) + 2) := by push_cast; ring
  have h1' := hterm A h1
  have h2' := hterm B h2
  have h3' := hterm C h3
  rw [← hBA] at h1'
  rw [← hBB] at h2'
  rw [← hBC] at h3'
  have hsumZ : (U.card : ℤ) = (G.card : ℤ) + (BA.card : ℤ) + (BB.card : ℤ) + (BC.card : ℤ) := by
    exact_mod_cast hcardU
  rw [← hG_eq]
  linarith

lemma rankCard_le_mul_left (A B C s : ℕ) : rankCard A B C s ≤ A * B := by
  unfold rankCard
  calc ((Finset.range A ×ˢ (Finset.range B ×ˢ Finset.range C)).filter
          (fun t => t.1 + t.2.1 + t.2.2 = s)).card
      ≤ (Finset.range A ×ˢ Finset.range B).card := by
        apply Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1))
        · intro ⟨i, j, k⟩ ht
          simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_product,
            Finset.mem_range] at ht ⊢
          exact ⟨ht.1.1, ht.1.2.1⟩
        · intro ⟨i1, j1, k1⟩ h1 ⟨i2, j2, k2⟩ h2 heq
          simp only [Finset.coe_filter, Set.mem_setOf_eq] at h1 h2
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          congr 1; congr 1; omega
    _ = A * B := by simp

lemma rankCard_le_mul_mid (A B C s : ℕ) : rankCard A B C s ≤ A * C := by
  unfold rankCard
  calc ((Finset.range A ×ˢ (Finset.range B ×ˢ Finset.range C)).filter
          (fun t => t.1 + t.2.1 + t.2.2 = s)).card
      ≤ (Finset.range A ×ˢ Finset.range C).card := by
        apply Finset.card_le_card_of_injOn (fun t => (t.1, t.2.2))
        · intro ⟨i, j, k⟩ ht
          simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_product,
            Finset.mem_range] at ht ⊢
          exact ⟨ht.1.1, ht.1.2.2⟩
        · intro ⟨i1, j1, k1⟩ h1 ⟨i2, j2, k2⟩ h2 heq
          simp only [Finset.coe_filter, Set.mem_setOf_eq] at h1 h2
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          congr 1; congr 1; omega
    _ = A * C := by simp

lemma rankCard_le_mul_right (A B C s : ℕ) : rankCard A B C s ≤ B * C := by
  unfold rankCard
  calc ((Finset.range A ×ˢ (Finset.range B ×ˢ Finset.range C)).filter
          (fun t => t.1 + t.2.1 + t.2.2 = s)).card
      ≤ (Finset.range B ×ˢ Finset.range C).card := by
        apply Finset.card_le_card_of_injOn (fun t => (t.2.1, t.2.2))
        · intro ⟨i, j, k⟩ ht
          simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_product,
            Finset.mem_range] at ht ⊢
          exact ⟨ht.1.2.1, ht.1.2.2⟩
        · intro ⟨i1, j1, k1⟩ h1 ⟨i2, j2, k2⟩ h2 heq
          simp only [Finset.coe_filter, Set.mem_setOf_eq] at h1 h2
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          congr 1; omega
    _ = B * C := by simp

/-- Helper: `3 * (A^2 + B^2 + C^2) ≥ (A + B + C)^2`, sharpened when `3 ∤ A + B + C`. -/
lemma sum_sq_lower_bound (A B C : ℤ) :
    let m := A + B + C
    3 * (A ^ 2 + B ^ 2 + C ^ 2) ≥ m ^ 2 + if m % 3 = 0 then 0 else 2 := by
  intro m
  have h1 : 3 * (A ^ 2 + B ^ 2 + C ^ 2) - m ^ 2 =
      (A - B) ^ 2 + (B - C) ^ 2 + (C - A) ^ 2 := by
    dsimp [m]; ring
  split_ifs with hm
  · nlinarith
  · have hne : ¬ (A = B ∧ B = C) := by
      rintro ⟨rfl, rfl⟩
      apply hm
      dsimp [m]; omega
    by_cases hab : A = B
    · have hbc : B ≠ C := fun h => hne ⟨hab, h⟩
      have h1' : 0 < (B - C) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hbc)
      have h2' : 0 < (C - A) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (by omega))
      have h0' : 0 ≤ (A - B) ^ 2 := sq_nonneg _
      omega
    · by_cases hbc : B = C
      · have h1' : 0 < (A - B) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
        have h2' : 0 < (C - A) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (by omega))
        have h0' : 0 ≤ (B - C) ^ 2 := sq_nonneg _
        omega
      · have h1' : 0 < (A - B) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
        have h2' : 0 < (B - C) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hbc)
        have h3' : 0 ≤ (C - A) ^ 2 := sq_nonneg _
        omega

/-- Degenerate case of the rank sum bound when one side is at least the sum of the other two. -/
lemma two_mul_prod_le_hVal {X Y Z : ℕ} (hX : 1 ≤ X) (hY : 1 ≤ Y) (hZ : X + Y ≤ Z) :
    2 * ((X * Y : ℕ) : ℤ) ≤ hVal (X + Y + Z) := by
  set m : ℕ := X + Y + Z
  have hm4 : 4 ≤ m := by omega
  have hXY : 4 * (X : ℤ) * (Y : ℤ) ≤ ((X : ℤ) + Y) ^ 2 := by nlinarith [sq_nonneg ((X : ℤ) - Y)]
  have hmZ : 2 * ((X : ℤ) + Y) ≤ (m : ℤ) := by omega
  have h8 : 16 * ((X : ℤ) * (Y : ℤ)) ≤ (m : ℤ) ^ 2 := by nlinarith
  have hdiv : ((m : ℤ) - 3) ^ 2 + 3 - 11 ≤ 12 * ((((m : ℤ) - 3) ^ 2 + 3) / 12) := by omega
  have h6 : (m : ℤ) ^ 2 - 11 ≤ 6 * hVal m := by
    unfold hVal; linarith
  by_cases hm6 : m ≤ 6
  · interval_cases m
    · have : X = 1 ∧ Y = 1 := by omega
      rcases this with ⟨rfl, rfl⟩; unfold hVal; norm_num
    · have : X = 1 ∧ Y = 1 := by omega
      rcases this with ⟨rfl, rfl⟩; unfold hVal; norm_num
    · have hXY2 : X * Y ≤ 2 := by
        rcases (by omega : X = 1 ∨ X = 2) with rfl | rfl <;> omega
      unfold hVal; omega
  · have hm7 : 7 ≤ (m : ℤ) := by omega
    have : 12 * ((X : ℤ) * (Y : ℤ)) ≤ 6 * hVal m := by nlinarith
    push_cast; linarith

/-- Exact middle two rank levels sum when `A, B, C` satisfy the strict triangle inequality. -/
lemma rankCard_mid_sum_triangle {A B C : ℕ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (h1 : A < B + C) (h2 : B < C + A) (h3 : C < A + B) :
    let m := A + B + C
    let d := (m - 3) / 2
    ((rankCard A B C d + rankCard A B C (d + 1) : ℕ) : ℤ) =
      (((m : ℤ) ^ 2 - (m % 2 : ℕ)) / 2) - ((A : ℤ) ^ 2 + (B : ℤ) ^ 2 + (C : ℤ) ^ 2) := by
  intro m d
  have hm3 : 3 ≤ m := by omega
  have hd_eq : 2 * (d : ℤ) = (m : ℤ) - 3 - ((m - 3) % 2 : ℕ) := by
    dsimp [d]; omega
  have heq1 := two_mul_rankCard_eq (A := A) (B := B) (C := C) (s := d)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have heq2 := two_mul_rankCard_eq (A := A) (B := B) (C := C) (s := d + 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rcases Nat.even_or_odd' m with ⟨k, hk | hk⟩
  · have hd : (d : ℤ) = (k : ℤ) - 2 := by dsimp [d]; omega
    have hmZ : (m : ℤ) = 2 * (k : ℤ) := by omega
    have hmod : m % 2 = 0 := by omega
    rw [hmod]
    push_cast at heq1 heq2 ⊢
    have hABC : (A : ℤ) + (B : ℤ) + (C : ℤ) = 2 * (k : ℤ) := by omega
    have e1 : 2 * (rankCard A B C d : ℤ) =
        -2 * (d : ℤ) ^ 2 + (2 * ((A : ℤ) + B + C) - 6) * (d : ℤ) +
        3 * ((A : ℤ) + B + C) - 4 - ((A : ℤ) ^ 2 + (B : ℤ) ^ 2 + (C : ℤ) ^ 2) := by
      linarith
    have e2 : 2 * (rankCard A B C (d + 1) : ℤ) =
        -2 * ((d : ℤ) + 1) ^ 2 + (2 * ((A : ℤ) + B + C) - 6) * ((d : ℤ) + 1) +
        3 * ((A : ℤ) + B + C) - 4 - ((A : ℤ) ^ 2 + (B : ℤ) ^ 2 + (C : ℤ) ^ 2) := by
      linarith
    rw [hd, hABC] at e1 e2
    have hdiv2 : ((m : ℤ) ^ 2 - (0 : ℤ)) / 2 = 2 * (k : ℤ) ^ 2 := by
      have hnum : (m : ℤ) ^ 2 - (0 : ℤ) = 2 * (2 * (k : ℤ) ^ 2) := by rw [hmZ]; ring
      rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num)]
    rw [hdiv2]; linarith
  · have hd : (d : ℤ) = (k : ℤ) - 1 := by dsimp [d]; omega
    have hmZ : (m : ℤ) = 2 * (k : ℤ) + 1 := by omega
    have hmod : m % 2 = 1 := by omega
    rw [hmod]
    push_cast at heq1 heq2 ⊢
    have hABC : (A : ℤ) + (B : ℤ) + (C : ℤ) = 2 * (k : ℤ) + 1 := by omega
    have e1 : 2 * (rankCard A B C d : ℤ) =
        -2 * (d : ℤ) ^ 2 + (2 * ((A : ℤ) + B + C) - 6) * (d : ℤ) +
        3 * ((A : ℤ) + B + C) - 4 - ((A : ℤ) ^ 2 + (B : ℤ) ^ 2 + (C : ℤ) ^ 2) := by
      linarith
    have e2 : 2 * (rankCard A B C (d + 1) : ℤ) =
        -2 * ((d : ℤ) + 1) ^ 2 + (2 * ((A : ℤ) + B + C) - 6) * ((d : ℤ) + 1) +
        3 * ((A : ℤ) + B + C) - 4 - ((A : ℤ) ^ 2 + (B : ℤ) ^ 2 + (C : ℤ) ^ 2) := by
      linarith
    rw [hd, hABC] at e1 e2
    have hdiv2 : ((m : ℤ) ^ 2 - (1 : ℤ)) / 2 = 2 * (k : ℤ) ^ 2 + 2 * (k : ℤ) := by
      have hnum : (m : ℤ) ^ 2 - (1 : ℤ) = 2 * (2 * (k : ℤ) ^ 2 + 2 * (k : ℤ)) := by rw [hmZ]; ring
      rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num)]
    rw [hdiv2]; linarith

/-- Closed form of `hVal m` by residue mod 6. -/
lemma six_mul_hVal_eq (m : ℕ) :
    6 * hVal m = (m : ℤ) ^ 2 -
      (if m % 6 = 0 then 0
       else if m % 6 = 3 then 3
       else if m % 6 = 2 ∨ m % 6 = 4 then 4
       else 7) := by
  set q : ℤ := ((m / 6 : ℕ) : ℤ)
  set r : ℕ := m % 6
  have hm : (m : ℤ) = 6 * q + (r : ℤ) := by dsimp [q, r]; omega
  have hr : r < 6 := Nat.mod_lt m (by norm_num)
  unfold hVal
  rw [hm]
  interval_cases r
  · have hdiv : ((6 * q + (0 : ℕ) - 3) ^ 2 + 3) / 12 = 3 * q ^ 2 - 3 * q + 1 := by
      have : (6 * q + (0 : ℕ) - 3) ^ 2 + 3 = 12 * (3 * q ^ 2 - 3 * q + 1) := by push_cast; ring
      rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
    rw [hdiv]; norm_num; ring
  · have hdiv : ((6 * q + (1 : ℕ) - 3) ^ 2 + 3) / 12 = 3 * q ^ 2 - 2 * q := by
      have : (6 * q + (1 : ℕ) - 3) ^ 2 + 3 = 12 * (3 * q ^ 2 - 2 * q) + 7 := by push_cast; ring
      omega
    rw [hdiv]; norm_num; ring
  · have hdiv : ((6 * q + (2 : ℕ) - 3) ^ 2 + 3) / 12 = 3 * q ^ 2 - q := by
      have : (6 * q + (2 : ℕ) - 3) ^ 2 + 3 = 12 * (3 * q ^ 2 - q) + 4 := by push_cast; ring
      omega
    rw [hdiv]; norm_num; ring
  · have hdiv : ((6 * q + (3 : ℕ) - 3) ^ 2 + 3) / 12 = 3 * q ^ 2 := by
      have : (6 * q + (3 : ℕ) - 3) ^ 2 + 3 = 12 * (3 * q ^ 2) + 3 := by push_cast; ring
      omega
    rw [hdiv]; norm_num; ring
  · have hdiv : ((6 * q + (4 : ℕ) - 3) ^ 2 + 3) / 12 = 3 * q ^ 2 + q := by
      have : (6 * q + (4 : ℕ) - 3) ^ 2 + 3 = 12 * (3 * q ^ 2 + q) + 4 := by push_cast; ring
      omega
    rw [hdiv]; norm_num; ring
  · have hdiv : ((6 * q + (5 : ℕ) - 3) ^ 2 + 3) / 12 = 3 * q ^ 2 + 2 * q := by
      have : (6 * q + (5 : ℕ) - 3) ^ 2 + 3 = 12 * (3 * q ^ 2 + 2 * q) + 7 := by push_cast; ring
      omega
    rw [hdiv]; norm_num; ring

/-- Main upper bound on the sum of the two middle rank levels. -/
lemma rankCard_mid_sum_le {A B C : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) :
    ((rankCard A B C ((A + B + C - 3) / 2) +
      rankCard A B C ((A + B + C - 3) / 2 + 1) : ℕ) : ℤ) ≤ hVal (A + B + C) := by
  by_cases h1 : B + C ≤ A
  · have hle := Nat.add_le_add (rankCard_le_mul_right A B C ((A + B + C - 3) / 2))
      (rankCard_le_mul_right A B C ((A + B + C - 3) / 2 + 1))
    have h2 := two_mul_prod_le_hVal hB hC h1
    have hcomm : B + C + A = A + B + C := by omega
    rw [hcomm] at h2
    have : ((rankCard A B C ((A + B + C - 3) / 2) +
        rankCard A B C ((A + B + C - 3) / 2 + 1) : ℕ) : ℤ) ≤ 2 * ((B * C : ℕ) : ℤ) := by
      exact_mod_cast (by omega : rankCard A B C ((A + B + C - 3) / 2) +
        rankCard A B C ((A + B + C - 3) / 2 + 1) ≤ 2 * (B * C))
    linarith
  · by_cases h2 : C + A ≤ B
    · have hle := Nat.add_le_add (rankCard_le_mul_mid A B C ((A + B + C - 3) / 2))
        (rankCard_le_mul_mid A B C ((A + B + C - 3) / 2 + 1))
      have h2' := two_mul_prod_le_hVal hA hC (by omega : A + C ≤ B)
      have hcomm : A + C + B = A + B + C := by omega
      rw [hcomm] at h2'
      have : ((rankCard A B C ((A + B + C - 3) / 2) +
          rankCard A B C ((A + B + C - 3) / 2 + 1) : ℕ) : ℤ) ≤ 2 * ((A * C : ℕ) : ℤ) := by
        exact_mod_cast (by omega : rankCard A B C ((A + B + C - 3) / 2) +
          rankCard A B C ((A + B + C - 3) / 2 + 1) ≤ 2 * (A * C))
      linarith
    · by_cases h3 : A + B ≤ C
      · have hle := Nat.add_le_add (rankCard_le_mul_left A B C ((A + B + C - 3) / 2))
          (rankCard_le_mul_left A B C ((A + B + C - 3) / 2 + 1))
        have h3' := two_mul_prod_le_hVal hA hB h3
        have : ((rankCard A B C ((A + B + C - 3) / 2) +
            rankCard A B C ((A + B + C - 3) / 2 + 1) : ℕ) : ℤ) ≤ 2 * ((A * B : ℕ) : ℤ) := by
          exact_mod_cast (by omega : rankCard A B C ((A + B + C - 3) / 2) +
            rankCard A B C ((A + B + C - 3) / 2 + 1) ≤ 2 * (A * B))
        linarith
      · rw [rankCard_mid_sum_triangle hA hB hC (by omega) (by omega) (by omega)]
        set m := A + B + C
        have hsq := sum_sq_lower_bound (A : ℤ) (B : ℤ) (C : ℤ)
        have h6 := six_mul_hVal_eq m
        have hmZ : (A : ℤ) + (B : ℤ) + (C : ℤ) = (m : ℤ) := by omega
        rw [hmZ] at hsq
        have hmod2 : 2 * (((m : ℤ) ^ 2 - (m % 2 : ℕ)) / 2) = (m : ℤ) ^ 2 - (m % 2 : ℕ) := by
          have : ((m : ℤ) ^ 2 - (m % 2 : ℕ)) % 2 = 0 := by
            rcases Nat.even_or_odd' m with ⟨k, hk | hk⟩
            · have h1 : (m : ℤ) = 2 * (k : ℤ) := by omega
              have h2 : m % 2 = 0 := by omega
              rw [h1, h2]; ring_nf; omega
            · have h1 : (m : ℤ) = 2 * (k : ℤ) + 1 := by omega
              have h2 : m % 2 = 1 := by omega
              rw [h1, h2]; ring_nf; omega
          omega
        have hrem : (m : ℤ) % 3 = ((m % 3 : ℕ) : ℤ) := by omega
        have hr6 : m % 6 < 6 := Nat.mod_lt m (by norm_num)
        have hm2 : m % 2 = (m % 6) % 2 := by omega
        have hm3 : m % 3 = (m % 6) % 3 := by omega
        set r := m % 6
        interval_cases r <;> simp_all <;> linarith

/-- Exact equality for balanced side lengths `((n+2)/3, (n+1)/3, n/3)`. -/
lemma rankCard_mid_sum_balanced {n : ℕ} (hn : 3 ≤ n) :
    ((rankCard ((n + 2) / 3) ((n + 1) / 3) (n / 3) ((n - 3) / 2) +
      rankCard ((n + 2) / 3) ((n + 1) / 3) (n / 3) ((n - 3) / 2 + 1) : ℕ) : ℤ) = hVal n := by
  by_cases hn5 : n < 5
  · interval_cases n
    · have h1 : rankCard 1 1 1 0 = 1 := by decide
      have h2 : rankCard 1 1 1 1 = 0 := by decide
      norm_num [hVal, h1, h2]
    · have h1 : rankCard 2 1 1 0 = 1 := by decide
      have h2 : rankCard 2 1 1 1 = 1 := by decide
      norm_num [hVal, h1, h2]
  set A := (n + 2) / 3
  set B := (n + 1) / 3
  set C := n / 3
  have hsum : A + B + C = n := by omega
  have hA : 1 ≤ A := by omega
  have hB : 1 ≤ B := by omega
  have hC : 1 ≤ C := by omega
  have h1 : A < B + C := by omega
  have h2 : B < C + A := by omega
  have h3 : C < A + B := by omega
  have htri := rankCard_mid_sum_triangle hA hB hC h1 h2 h3
  rw [hsum] at htri
  rw [htri]
  have h6 := six_mul_hVal_eq n
  have hmod2 : 2 * (((n : ℤ) ^ 2 - (n % 2 : ℕ)) / 2) = (n : ℤ) ^ 2 - (n % 2 : ℕ) := by
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · have h1 : (n : ℤ) = 2 * (k : ℤ) := by omega
      have h2 : n % 2 = 0 := by omega
      have h3 : (n : ℤ) ^ 2 - (0 : ℤ) = 2 * (2 * (k : ℤ) ^ 2) := by rw [h1]; ring
      rw [h2]; push_cast; rw [h3, Int.mul_ediv_cancel_left _ (by norm_num)]
    · have h1 : (n : ℤ) = 2 * (k : ℤ) + 1 := by omega
      have h2 : n % 2 = 1 := by omega
      have h3 : (n : ℤ) ^ 2 - (1 : ℤ) = 2 * (2 * (k : ℤ) ^ 2 + 2 * (k : ℤ)) := by rw [h1]; ring
      rw [h2]; push_cast; rw [h3, Int.mul_ediv_cancel_left _ (by norm_num)]
  set q : ℕ := n / 6
  set r : ℕ := n % 6
  have hnqr : n = 6 * q + r := by omega
  have hr : r < 6 := Nat.mod_lt n (by norm_num)
  interval_cases r
  · have hA' : (A : ℤ) = 2 * (q : ℤ) := by omega
    have hB' : (B : ℤ) = 2 * (q : ℤ) := by omega
    have hC' : (C : ℤ) = 2 * (q : ℤ) := by omega
    have hn' : (n : ℤ) = 6 * (q : ℤ) := by omega
    have hm2 : n % 2 = 0 := by omega
    have hsq : (A : ℤ) ^ 2 + (B : ℤ) ^ 2 + (C : ℤ) ^ 2 = 12 * (q : ℤ) ^ 2 := by rw [hA', hB', hC']; ring
    have hnsq : (n : ℤ) ^ 2 = 36 * (q : ℤ) ^ 2 := by rw [hn']; ring
    norm_num at h6
    rw [hm2] at hmod2 ⊢; push_cast at hmod2 ⊢
    linarith
  · have hA' : (A : ℤ) = 2 * (q : ℤ) + 1 := by omega
    have hB' : (B : ℤ) = 2 * (q : ℤ) := by omega
    have hC' : (C : ℤ) = 2 * (q : ℤ) := by omega
    have hn' : (n : ℤ) = 6 * (q : ℤ) + 1 := by omega
    have hm2 : n % 2 = 1 := by omega
    have hsq : (A : ℤ) ^ 2 + (B : ℤ) ^ 2 + (C : ℤ) ^ 2 = 12 * (q : ℤ) ^ 2 + 4 * (q : ℤ) + 1 := by rw [hA', hB', hC']; ring
    have hnsq : (n : ℤ) ^ 2 = 36 * (q : ℤ) ^ 2 + 12 * (q : ℤ) + 1 := by rw [hn']; ring
    norm_num at h6
    rw [hm2] at hmod2 ⊢; push_cast at hmod2 ⊢
    linarith
  · have hA' : (A : ℤ) = 2 * (q : ℤ) + 1 := by omega
    have hB' : (B : ℤ) = 2 * (q : ℤ) + 1 := by omega
    have hC' : (C : ℤ) = 2 * (q : ℤ) := by omega
    have hn' : (n : ℤ) = 6 * (q : ℤ) + 2 := by omega
    have hm2 : n % 2 = 0 := by omega
    have hsq : (A : ℤ) ^ 2 + (B : ℤ) ^ 2 + (C : ℤ) ^ 2 = 12 * (q : ℤ) ^ 2 + 8 * (q : ℤ) + 2 := by rw [hA', hB', hC']; ring
    have hnsq : (n : ℤ) ^ 2 = 36 * (q : ℤ) ^ 2 + 24 * (q : ℤ) + 4 := by rw [hn']; ring
    norm_num at h6
    rw [hm2] at hmod2 ⊢; push_cast at hmod2 ⊢
    linarith
  · have hA' : (A : ℤ) = 2 * (q : ℤ) + 1 := by omega
    have hB' : (B : ℤ) = 2 * (q : ℤ) + 1 := by omega
    have hC' : (C : ℤ) = 2 * (q : ℤ) + 1 := by omega
    have hn' : (n : ℤ) = 6 * (q : ℤ) + 3 := by omega
    have hm2 : n % 2 = 1 := by omega
    have hsq : (A : ℤ) ^ 2 + (B : ℤ) ^ 2 + (C : ℤ) ^ 2 = 12 * (q : ℤ) ^ 2 + 12 * (q : ℤ) + 3 := by rw [hA', hB', hC']; ring
    have hnsq : (n : ℤ) ^ 2 = 36 * (q : ℤ) ^ 2 + 36 * (q : ℤ) + 9 := by rw [hn']; ring
    norm_num at h6
    rw [hm2] at hmod2 ⊢; push_cast at hmod2 ⊢
    linarith
  · have hA' : (A : ℤ) = 2 * (q : ℤ) + 2 := by omega
    have hB' : (B : ℤ) = 2 * (q : ℤ) + 1 := by omega
    have hC' : (C : ℤ) = 2 * (q : ℤ) + 1 := by omega
    have hn' : (n : ℤ) = 6 * (q : ℤ) + 4 := by omega
    have hm2 : n % 2 = 0 := by omega
    have hsq : (A : ℤ) ^ 2 + (B : ℤ) ^ 2 + (C : ℤ) ^ 2 = 12 * (q : ℤ) ^ 2 + 16 * (q : ℤ) + 6 := by rw [hA', hB', hC']; ring
    have hnsq : (n : ℤ) ^ 2 = 36 * (q : ℤ) ^ 2 + 48 * (q : ℤ) + 16 := by rw [hn']; ring
    norm_num at h6
    rw [hm2] at hmod2 ⊢; push_cast at hmod2 ⊢
    linarith
  · have hA' : (A : ℤ) = 2 * (q : ℤ) + 2 := by omega
    have hB' : (B : ℤ) = 2 * (q : ℤ) + 2 := by omega
    have hC' : (C : ℤ) = 2 * (q : ℤ) + 1 := by omega
    have hn' : (n : ℤ) = 6 * (q : ℤ) + 5 := by omega
    have hm2 : n % 2 = 1 := by omega
    have hsq : (A : ℤ) ^ 2 + (B : ℤ) ^ 2 + (C : ℤ) ^ 2 = 12 * (q : ℤ) ^ 2 + 20 * (q : ℤ) + 9 := by rw [hA', hB', hC']; ring
    have hnsq : (n : ℤ) ^ 2 = 36 * (q : ℤ) ^ 2 + 60 * (q : ℤ) + 25 := by rw [hn']; ring
    norm_num at h6
    rw [hm2] at hmod2 ⊢; push_cast at hmod2 ⊢
    linarith

/-! ### Section 2: Symmetric Chain Decomposition and 2-Sperner Bound -/

/-- Fiber identifier for the two-stage symmetric chain decomposition of `[0, A) × [0, B) × [0, C)`. -/
def scdFiber (B C : ℕ) (x : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  let t1 := min x.1 (B - 1 - x.2.1)
  let u := x.1 + x.2.1 - t1
  let t2 := min u (C - 1 - x.2.2)
  (t1, t2)

lemma scdFiber_mono {A B C : ℕ} {x y : ℕ × ℕ × ℕ}
    (hx : x ∈ Finset.range A ×ˢ (Finset.range B ×ˢ Finset.range C))
    (hy : y ∈ Finset.range A ×ˢ (Finset.range B ×ˢ Finset.range C))
    (hf : scdFiber B C x = scdFiber B C y)
    (hsum : x.1 + x.2.1 + x.2.2 ≤ y.1 + y.2.1 + y.2.2) :
    x.1 ≤ y.1 ∧ x.2.1 ≤ y.2.1 ∧ x.2.2 ≤ y.2.2 := by
  simp only [Finset.mem_product, Finset.mem_range] at hx hy
  simp only [scdFiber, Prod.mk.injEq] at hf
  omega

lemma scdFiber_eq_of_sum_eq {A B C : ℕ} {x y : ℕ × ℕ × ℕ}
    (hx : x ∈ Finset.range A ×ˢ (Finset.range B ×ˢ Finset.range C))
    (hy : y ∈ Finset.range A ×ˢ (Finset.range B ×ˢ Finset.range C))
    (hf : scdFiber B C x = scdFiber B C y)
    (hsum : x.1 + x.2.1 + x.2.2 = y.1 + y.2.1 + y.2.2) :
    x = y := by
  have h1 := scdFiber_mono hx hy hf (le_of_eq hsum)
  have h2 := scdFiber_mono hy hx hf.symm (le_of_eq hsum.symm)
  rcases x with ⟨x1, x2, x3⟩
  rcases y with ⟨y1, y2, y3⟩
  rcases h1 with ⟨a1, a2, a3⟩
  rcases h2 with ⟨b1, b2, b3⟩
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

lemma scdFiber_exists_at_rank {A B C t1 t2 s : ℕ}
    (hx : ∃ x ∈ Finset.range A ×ˢ (Finset.range B ×ˢ Finset.range C), scdFiber B C x = (t1, t2))
    (hlo : t1 + t2 ≤ s)
    (hhi : s ≤ A + B + C - 3 - (t1 + t2)) :
    ∃ x ∈ Finset.range A ×ˢ (Finset.range B ×ˢ Finset.range C),
      scdFiber B C x = (t1, t2) ∧ x.1 + x.2.1 + x.2.2 = s := by
  rcases hx with ⟨⟨x1, x2, x3⟩, hxmem, hxf⟩
  simp only [Finset.mem_product, Finset.mem_range] at hxmem
  simp only [scdFiber, Prod.mk.injEq] at hxf
  set upk := s - t1
  set u := if upk ≤ C - 1 then t2 else upk - (C - 1 - t2)
  set k := if upk ≤ C - 1 then upk - t2 else C - 1 - t2
  set ipj := u + t1
  set i := if ipj ≤ B - 1 then t1 else ipj - (B - 1 - t1)
  set j := if ipj ≤ B - 1 then ipj - t1 else B - 1 - t1
  refine ⟨(i, j, k), ?_, ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    dsimp only [i, j, k, ipj, u, upk]
    split_ifs <;> omega
  · simp only [scdFiber, Prod.mk.injEq]
    dsimp only [i, j, k, ipj, u, upk]
    split_ifs <;> omega
  · dsimp only [i, j, k, ipj, u, upk]
    split_ifs <;> omega

/-- Any subset of `[0, A) × [0, B) × [0, C)` with no 3-chain has size at most the sum of the two
middle rank levels. -/
lemma two_sperner_bound {A B C : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (T : Finset (ℕ × ℕ × ℕ))
    (hTsub : T ⊆ Finset.range A ×ˢ (Finset.range B ×ˢ Finset.range C))
    (hno3 : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
      x.1 ≤ y.1 → x.2.1 ≤ y.2.1 → x.2.2 ≤ y.2.2 → x ≠ y →
      y.1 ≤ z.1 → y.2.1 ≤ z.2.1 → y.2.2 ≤ z.2.2 → y ≠ z → False) :
    T.card ≤ rankCard A B C ((A + B + C - 3) / 2) +
      rankCard A B C ((A + B + C - 3) / 2 + 1) := by
  set box := Finset.range A ×ˢ (Finset.range B ×ˢ Finset.range C)
  set d := (A + B + C - 3) / 2
  set mid := box.filter (fun x => x.1 + x.2.1 + x.2.2 = d ∨ x.1 + x.2.1 + x.2.2 = d + 1)
  have hmid_card : mid.card = rankCard A B C d + rankCard A B C (d + 1) := by
    have hsplit : mid = box.filter (fun x => x.1 + x.2.1 + x.2.2 = d) ∪
        box.filter (fun x => x.1 + x.2.1 + x.2.2 = d + 1) := by
      ext x; simp only [mid, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint (box.filter (fun x => x.1 + x.2.1 + x.2.2 = d))
        (box.filter (fun x => x.1 + x.2.1 + x.2.2 = d + 1)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj]; rfl
  rw [← hmid_card]
  set Fset := box.image (scdFiber B C)
  have hT_sum : T.card = ∑ f ∈ Fset, (T.filter (fun x => scdFiber B C x = f)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Fset, Finset.mem_image]
      constructor
      · intro hx; exact ⟨scdFiber B C x, ⟨x, hTsub hx, rfl⟩, hx, rfl⟩
      · rintro ⟨_, _, hx, _⟩; exact hx
    · intro f1 _ f2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  have hmid_sum : mid.card = ∑ f ∈ Fset, (mid.filter (fun x => scdFiber B C x = f)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Fset, Finset.mem_image]
      constructor
      · intro hx; exact ⟨scdFiber B C x, ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩, hx, rfl⟩
      · rintro ⟨_, _, hx, _⟩; exact hx
    · intro f1 _ f2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  rw [hT_sum, hmid_sum]
  apply Finset.sum_le_sum
  intro ⟨t1, t2⟩ hf
  have hne : ∃ x ∈ box, scdFiber B C x = (t1, t2) := by
    simpa only [Fset, Finset.mem_image] using hf
  have hle_two : (T.filter (fun x => scdFiber B C x = (t1, t2))).card ≤ 2 := by
    by_contra hgt
    push_neg at hgt
    have h3 : 3 ≤ (T.filter (fun x => scdFiber B C x = (t1, t2))).card := hgt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :
        ∃ a ∈ T.filter (fun x => scdFiber B C x = (t1, t2)),
        ∃ b ∈ T.filter (fun x => scdFiber B C x = (t1, t2)),
        ∃ c ∈ T.filter (fun x => scdFiber B C x = (t1, t2)),
        a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      rcases Finset.two_lt_card.mp hgt with ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
      exact ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
    have hchain : ∀ u v w : ℕ × ℕ × ℕ,
        u ∈ T.filter (fun x => scdFiber B C x = (t1, t2)) →
        v ∈ T.filter (fun x => scdFiber B C x = (t1, t2)) →
        w ∈ T.filter (fun x => scdFiber B C x = (t1, t2)) →
        u ≠ v → v ≠ w →
        u.1 + u.2.1 + u.2.2 ≤ v.1 + v.2.1 + v.2.2 →
        v.1 + v.2.1 + v.2.2 ≤ w.1 + w.2.1 + w.2.2 → False := by
      intro u v w hu hv hw huv hvw h1 h2
      simp only [Finset.mem_filter] at hu hv hw
      have m1 := scdFiber_mono (hTsub hu.1) (hTsub hv.1) (hu.2.trans hv.2.symm) h1
      have m2 := scdFiber_mono (hTsub hv.1) (hTsub hw.1) (hv.2.trans hw.2.symm) h2
      exact hno3 u hu.1 v hv.1 w hw.1 m1.1 m1.2.1 m1.2.2 huv m2.1 m2.2.1 m2.2.2 hvw
    rcases le_total (a.1 + a.2.1 + a.2.2) (b.1 + b.2.1 + b.2.2) with h1 | h1
    · rcases le_total (b.1 + b.2.1 + b.2.2) (c.1 + c.2.1 + c.2.2) with h2 | h2
      · exact hchain a b c ha hb hc hab hbc h1 h2
      · rcases le_total (a.1 + a.2.1 + a.2.2) (c.1 + c.2.1 + c.2.2) with h3 | h3
        · exact hchain a c b ha hc hb hac hbc.symm h3 h2
        · exact hchain c a b hc ha hb hac.symm hab h3 h1
    · rcases le_total (a.1 + a.2.1 + a.2.2) (c.1 + c.2.1 + c.2.2) with h2 | h2
      · exact hchain b a c hb ha hc hab.symm hac h1 h2
      · rcases le_total (b.1 + b.2.1 + b.2.2) (c.1 + c.2.1 + c.2.2) with h3 | h3
        · exact hchain b c a hb hc ha hbc hac.symm h3 h2
        · exact hchain c b a hc hb ha hbc.symm hab.symm h3 h1
  rcases hne with ⟨x0, hx0, hxf0⟩
  have hbounds : t1 + t2 ≤ x0.1 + x0.2.1 + x0.2.2 ∧
      x0.1 + x0.2.1 + x0.2.2 ≤ A + B + C - 3 - (t1 + t2) := by
    simp only [box, Finset.mem_product, Finset.mem_range] at hx0
    simp only [scdFiber, Prod.mk.injEq] at hxf0
    omega
  have hlo_le_hi : t1 + t2 ≤ A + B + C - 3 - (t1 + t2) := le_trans hbounds.1 hbounds.2
  by_cases heq : t1 + t2 = A + B + C - 3 - (t1 + t2)
  · have hT_le_one : (T.filter (fun x => scdFiber B C x = (t1, t2))).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      have hba : a.1 + a.2.1 + a.2.2 = t1 + t2 := by
        have := hTsub ha.1
        simp only [box, Finset.mem_product, Finset.mem_range] at this
        have hf' := ha.2
        simp only [scdFiber, Prod.mk.injEq] at hf'
        omega
      have hbb : b.1 + b.2.1 + b.2.2 = t1 + t2 := by
        have := hTsub hb.1
        simp only [box, Finset.mem_product, Finset.mem_range] at this
        have hf' := hb.2
        simp only [scdFiber, Prod.mk.injEq] at hf'
        omega
      exact scdFiber_eq_of_sum_eq (hTsub ha.1) (hTsub hb.1) (ha.2.trans hb.2.symm) (by omega)
    have hd_eq : t1 + t2 = d := by dsimp [d]; omega
    have hmid_pos : 1 ≤ (mid.filter (fun x => scdFiber B C x = (t1, t2))).card := by
      rw [Finset.one_le_card]
      refine ⟨x0, ?_⟩
      simp only [mid, Finset.mem_filter]
      exact ⟨⟨hx0, Or.inl (by omega)⟩, hxf0⟩
    omega
  · have hlt : t1 + t2 < A + B + C - 3 - (t1 + t2) := lt_of_le_of_ne hlo_le_hi heq
    have hd_lo : t1 + t2 ≤ d := by dsimp [d]; omega
    have hd_hi : d + 1 ≤ A + B + C - 3 - (t1 + t2) := by dsimp [d]; omega
    obtain ⟨y1, hy1box, hy1f, hy1s⟩ := scdFiber_exists_at_rank ⟨x0, hx0, hxf0⟩ hd_lo (by omega)
    obtain ⟨y2, hy2box, hy2f, hy2s⟩ := scdFiber_exists_at_rank ⟨x0, hx0, hxf0⟩ (by omega) hd_hi
    have hy12 : y1 ≠ y2 := fun h => by subst h; omega
    have hmid_ge : 2 ≤ (mid.filter (fun x => scdFiber B C x = (t1, t2))).card := by
      have hsub : ({y1, y2} : Finset _) ⊆ mid.filter (fun x => scdFiber B C x = (t1, t2)) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · simp only [mid, Finset.mem_filter]; exact ⟨⟨hy1box, Or.inl hy1s⟩, hy1f⟩
        · simp only [mid, Finset.mem_filter]; exact ⟨⟨hy2box, Or.inr hy2s⟩, hy2f⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hy12] at h2
      exact h2
    omega

/-! ### Section 3: Cube Coordinates and Hexagonal Grid Helpers -/

/-- Cube coordinates `(p, q, r)` of a brick-wall vertex `(x, y)`. -/
def toCube (v : ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (v.2, (v.1 - v.2 + 1) / 2, -((v.1 + v.2) / 2))

/-- Brick-wall coordinates `(x, y)` of a cube vertex `(p, q, r)`. -/
def ofCube (c : ℤ × ℤ × ℤ) : ℤ × ℤ :=
  (c.2.1 - c.2.2, c.1)

lemma toCube_sum (v : ℤ × ℤ) :
    (toCube v).1 + (toCube v).2.1 + (toCube v).2.2 =
      if Even (v.1 + v.2) then 0 else 1 := by
  unfold toCube
  dsimp only
  split_ifs with h
  · rcases h with ⟨k, hk⟩; omega
  · have hodd : (v.1 + v.2) % 2 = 1 := by
      by_contra hne
      apply h
      exact ⟨(v.1 + v.2) / 2, by omega⟩
    omega

lemma ofCube_toCube (v : ℤ × ℤ) : ofCube (toCube v) = v := by
  unfold ofCube toCube
  exact Prod.ext (by dsimp only; omega) rfl

lemma toCube_ofCube {c : ℤ × ℤ × ℤ}
    (hc : c.1 + c.2.1 + c.2.2 = 0 ∨ c.1 + c.2.1 + c.2.2 = 1) :
    toCube (ofCube c) = c := by
  unfold toCube ofCube
  rcases c with ⟨p, q, r⟩
  dsimp only at hc ⊢
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> omega

lemma toCube_injective : Function.Injective toCube :=
  Function.LeftInverse.injective ofCube_toCube

/-- The 3 neighbors of a vertex in the brick-wall hexagonal grid. -/
def nbrs (v : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(v.1 + 1, v.2), (v.1 - 1, v.2), if Even (v.1 + v.2) then (v.1, v.2 + 1) else (v.1, v.2 - 1)}

lemma mem_nbrs_iff_adj (u v : ℤ × ℤ) : v ∈ nbrs u ↔ Adj u v := by
  unfold nbrs Adj
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases u with ⟨ux, uy⟩
  rcases v with ⟨vx, vy⟩
  split_ifs with he
  · simp only [Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · left; exact ⟨rfl, Or.inl rfl⟩
      · left; exact ⟨rfl, Or.inr (by omega)⟩
      · right; exact ⟨rfl, Or.inl ⟨rfl, he⟩⟩
    · rintro (⟨h1, h2 | h2⟩ | ⟨h1, ⟨h2, _⟩ | ⟨h2, he2⟩⟩)
      · left; exact ⟨h2, h1⟩
      · right; left; exact ⟨by omega, h1⟩
      · right; right; exact ⟨h1, h2⟩
      · exfalso
        rcases he with ⟨k1, hk1⟩
        rcases he2 with ⟨k2, hk2⟩
        omega
  · simp only [Prod.mk.injEq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; exact ⟨h2, Or.inl h1⟩
      · left; exact ⟨h2, Or.inr (by omega)⟩
      · right; refine ⟨h1, Or.inr ⟨by omega, ?_⟩⟩
        have hodd : (ux + uy) % 2 = 1 := by
          by_contra hne; apply he; exact ⟨(ux + uy) / 2, by omega⟩
        exact ⟨(vx + vy) / 2, by omega⟩
    · rintro (⟨h1, h2 | h2⟩ | ⟨h1, ⟨h2, he1⟩ | ⟨h2, _⟩⟩)
      · left; exact ⟨h2, h1⟩
      · right; left; exact ⟨by omega, h1⟩
      · exact absurd he1 he
      · right; right; exact ⟨h1, by omega⟩

lemma adj_symm {u v : ℤ × ℤ} (h : Adj u v) : Adj v u := by
  unfold Adj at h ⊢
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
  · left; exact ⟨h1.symm, Or.inr h2⟩
  · left; exact ⟨h1.symm, Or.inl h2⟩
  · right; exact ⟨h1.symm, Or.inr ⟨h2, h3⟩⟩
  · right; exact ⟨h1.symm, Or.inl ⟨h2, h3⟩⟩

lemma adj_irrefl (u : ℤ × ℤ) : ¬ Adj u u := by
  unfold Adj; omega

lemma card_nbrs (v : ℤ × ℤ) : (nbrs v).card = 3 := by
  unfold nbrs
  split_ifs
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp
    · simp; omega
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp
    · simp; omega

/-- Neighbor of `v` along cube direction `0` (`p`), `1` (`q`), or `2` (`r`). -/
def dirNbr (d : Fin 3) (v : ℤ × ℤ) : ℤ × ℤ :=
  let c := toCube v
  if c.1 + c.2.1 + c.2.2 = 0 then
    match d with
    | 0 => ofCube (c.1 + 1, c.2.1, c.2.2)
    | 1 => ofCube (c.1, c.2.1 + 1, c.2.2)
    | 2 => ofCube (c.1, c.2.1, c.2.2 + 1)
  else
    match d with
    | 0 => ofCube (c.1 - 1, c.2.1, c.2.2)
    | 1 => ofCube (c.1, c.2.1 - 1, c.2.2)
    | 2 => ofCube (c.1, c.2.1, c.2.2 - 1)

lemma dirNbr_eq_explicit (v : ℤ × ℤ) :
    (dirNbr 0 v = if Even (v.1 + v.2) then (v.1, v.2 + 1) else (v.1, v.2 - 1)) ∧
    (dirNbr 1 v = if Even (v.1 + v.2) then (v.1 + 1, v.2) else (v.1 - 1, v.2)) ∧
    (dirNbr 2 v = if Even (v.1 + v.2) then (v.1 - 1, v.2) else (v.1 + 1, v.2)) := by
  unfold dirNbr ofCube toCube
  have hs := toCube_sum v
  unfold toCube at hs
  dsimp only at hs ⊢
  refine ⟨?_, ?_, ?_⟩ <;> (split_ifs at hs ⊢ <;> (ext <;> dsimp only <;> omega))

lemma nbrs_eq_dirNbr (v : ℤ × ℤ) :
    nbrs v = {dirNbr 0 v, dirNbr 1 v, dirNbr 2 v} := by
  rcases dirNbr_eq_explicit v with ⟨h0, h1, h2⟩
  unfold nbrs
  rw [h0, h1, h2]
  split_ifs <;> ext x <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto

lemma dirNbr_mem_nbrs (d : Fin 3) (v : ℤ × ℤ) : dirNbr d v ∈ nbrs v := by
  rw [nbrs_eq_dirNbr]
  fin_cases d <;> simp

lemma dirNbr_invol (d : Fin 3) (v : ℤ × ℤ) : dirNbr d (dirNbr d v) = v := by
  rcases dirNbr_eq_explicit v with ⟨h0, h1, h2⟩
  fin_cases d
  · change dirNbr 0 (dirNbr 0 v) = v
    rw [h0]
    rcases dirNbr_eq_explicit (if Even (v.1 + v.2) then (v.1, v.2 + 1) else (v.1, v.2 - 1)) with ⟨h0', _, _⟩
    rw [h0']
    split_ifs with he1 he2 he3
    · exfalso; rcases he1 with ⟨k1, hk1⟩; rcases he2 with ⟨k2, hk2⟩; omega
    · ext <;> simp
    · ext <;> simp
    · exfalso
      have : (v.1 + v.2) % 2 = 1 := by by_contra h; apply he1; exact ⟨(v.1 + v.2) / 2, by omega⟩
      apply he3; exact ⟨(v.1 + (v.2 - 1)) / 2, by omega⟩
  · change dirNbr 1 (dirNbr 1 v) = v
    rw [h1]
    rcases dirNbr_eq_explicit (if Even (v.1 + v.2) then (v.1 + 1, v.2) else (v.1 - 1, v.2)) with ⟨_, h1', _⟩
    rw [h1']
    split_ifs with he1 he2 he3
    · exfalso; rcases he1 with ⟨k1, hk1⟩; rcases he2 with ⟨k2, hk2⟩; omega
    · ext <;> simp
    · ext <;> simp
    · exfalso
      have : (v.1 + v.2) % 2 = 1 := by by_contra h; apply he1; exact ⟨(v.1 + v.2) / 2, by omega⟩
      apply he3; exact ⟨(v.1 - 1 + v.2) / 2, by omega⟩
  · change dirNbr 2 (dirNbr 2 v) = v
    rw [h2]
    rcases dirNbr_eq_explicit (if Even (v.1 + v.2) then (v.1 - 1, v.2) else (v.1 + 1, v.2)) with ⟨_, _, h2'⟩
    rw [h2']
    split_ifs with he1 he2 he3
    · exfalso; rcases he1 with ⟨k1, hk1⟩; rcases he2 with ⟨k2, hk2⟩; omega
    · ext <;> simp
    · ext <;> simp
    · exfalso
      have : (v.1 + v.2) % 2 = 1 := by by_contra h; apply he1; exact ⟨(v.1 + v.2) / 2, by omega⟩
      apply he3; exact ⟨(v.1 + 1 + v.2) / 2, by omega⟩

lemma dirNbr_injective_dir (v : ℤ × ℤ) : Function.Injective (fun d : Fin 3 => dirNbr d v) := by
  intro d1 d2 h
  rcases dirNbr_eq_explicit v with ⟨h0, h1, h2⟩
  fin_cases d1 <;> fin_cases d2 <;> simp_all <;> split_ifs at h <;> simp_all <;> omega

lemma toCube_dirNbr (d : Fin 3) (v : ℤ × ℤ) :
    toCube (dirNbr d v) =
      let c := toCube v
      if c.1 + c.2.1 + c.2.2 = 0 then
        match d with
        | 0 => (c.1 + 1, c.2.1, c.2.2)
        | 1 => (c.1, c.2.1 + 1, c.2.2)
        | 2 => (c.1, c.2.1, c.2.2 + 1)
      else
        match d with
        | 0 => (c.1 - 1, c.2.1, c.2.2)
        | 1 => (c.1, c.2.1 - 1, c.2.2)
        | 2 => (c.1, c.2.1, c.2.2 - 1) := by
  have hs := toCube_sum v
  unfold dirNbr
  dsimp only
  split_ifs with h0
  · fin_cases d <;> dsimp only <;> apply toCube_ofCube <;> dsimp only <;> omega
  · have h1 : (toCube v).1 + (toCube v).2.1 + (toCube v).2.2 = 1 := by split_ifs at hs <;> omega
    fin_cases d <;> dsimp only <;> apply toCube_ofCube <;> dsimp only <;> omega

/-- Coordinate `d` of `toCube v`. -/
def cubeCoord (d : Fin 3) (v : ℤ × ℤ) : ℤ :=
  match d with
  | 0 => (toCube v).1
  | 1 => (toCube v).2.1
  | 2 => (toCube v).2.2

/-- Position along a slice of constant `cubeCoord d`. -/
def slicePos (d : Fin 3) (v : ℤ × ℤ) : ℤ :=
  match d with
  | 0 => (toCube v).2.1 - (toCube v).2.2
  | 1 => (toCube v).2.2 - (toCube v).1
  | 2 => (toCube v).1 - (toCube v).2.1

/-- Step `+1` along a slice of constant `cubeCoord d`. -/
def sliceNext (d : Fin 3) (v : ℤ × ℤ) : ℤ × ℤ :=
  let c := toCube v
  if c.1 + c.2.1 + c.2.2 = 0 then
    match d with
    | 0 => dirNbr 1 v
    | 1 => dirNbr 2 v
    | 2 => dirNbr 0 v
  else
    match d with
    | 0 => dirNbr 2 v
    | 1 => dirNbr 0 v
    | 2 => dirNbr 1 v

/-- Step `-1` along a slice of constant `cubeCoord d`. -/
def slicePrev (d : Fin 3) (v : ℤ × ℤ) : ℤ × ℤ :=
  let c := toCube v
  if c.1 + c.2.1 + c.2.2 = 0 then
    match d with
    | 0 => dirNbr 2 v
    | 1 => dirNbr 0 v
    | 2 => dirNbr 1 v
  else
    match d with
    | 0 => dirNbr 1 v
    | 1 => dirNbr 2 v
    | 2 => dirNbr 0 v

lemma sliceNext_props (d : Fin 3) (v : ℤ × ℤ) :
    sliceNext d v ∈ nbrs v ∧
    cubeCoord d (sliceNext d v) = cubeCoord d v ∧
    slicePos d (sliceNext d v) = slicePos d v + 1 ∧
    slicePrev d (sliceNext d v) = v := by
  have hs := toCube_sum v
  by_cases h0 : (toCube v).1 + (toCube v).2.1 + (toCube v).2.2 = 0
  · match d with
    | 0 =>
      have hsn : sliceNext 0 v = dirNbr 1 v := by unfold sliceNext; dsimp only; rw [if_pos h0]
      rw [hsn]
      have htc : toCube (dirNbr 1 v) = ((toCube v).1, (toCube v).2.1 + 1, (toCube v).2.2) := by
        rw [toCube_dirNbr]; dsimp only; rw [if_pos h0]
      refine ⟨dirNbr_mem_nbrs 1 v, by unfold cubeCoord; rw [htc], by unfold slicePos; rw [htc]; dsimp only; omega, ?_⟩
      unfold slicePrev; dsimp only; rw [htc]; dsimp only; rw [if_neg (by omega)]; exact dirNbr_invol 1 v
    | 1 =>
      have hsn : sliceNext 1 v = dirNbr 2 v := by unfold sliceNext; dsimp only; rw [if_pos h0]
      rw [hsn]
      have htc : toCube (dirNbr 2 v) = ((toCube v).1, (toCube v).2.1, (toCube v).2.2 + 1) := by
        rw [toCube_dirNbr]; dsimp only; rw [if_pos h0]
      refine ⟨dirNbr_mem_nbrs 2 v, by unfold cubeCoord; rw [htc], by unfold slicePos; rw [htc]; dsimp only; omega, ?_⟩
      unfold slicePrev; dsimp only; rw [htc]; dsimp only; rw [if_neg (by omega)]; exact dirNbr_invol 2 v
    | 2 =>
      have hsn : sliceNext 2 v = dirNbr 0 v := by unfold sliceNext; dsimp only; rw [if_pos h0]
      rw [hsn]
      have htc : toCube (dirNbr 0 v) = ((toCube v).1 + 1, (toCube v).2.1, (toCube v).2.2) := by
        rw [toCube_dirNbr]; dsimp only; rw [if_pos h0]
      refine ⟨dirNbr_mem_nbrs 0 v, by unfold cubeCoord; rw [htc], by unfold slicePos; rw [htc]; dsimp only; omega, ?_⟩
      unfold slicePrev; dsimp only; rw [htc]; dsimp only; rw [if_neg (by omega)]; exact dirNbr_invol 0 v
  · have h1 : (toCube v).1 + (toCube v).2.1 + (toCube v).2.2 = 1 := by split_ifs at hs <;> omega
    match d with
    | 0 =>
      have hsn : sliceNext 0 v = dirNbr 2 v := by unfold sliceNext; dsimp only; rw [if_neg h0]
      rw [hsn]
      have htc : toCube (dirNbr 2 v) = ((toCube v).1, (toCube v).2.1, (toCube v).2.2 - 1) := by
        rw [toCube_dirNbr]; dsimp only; rw [if_neg h0]
      refine ⟨dirNbr_mem_nbrs 2 v, by unfold cubeCoord; rw [htc], by unfold slicePos; rw [htc]; dsimp only; omega, ?_⟩
      unfold slicePrev; dsimp only; rw [htc]; dsimp only; rw [if_pos (by omega)]; exact dirNbr_invol 2 v
    | 1 =>
      have hsn : sliceNext 1 v = dirNbr 0 v := by unfold sliceNext; dsimp only; rw [if_neg h0]
      rw [hsn]
      have htc : toCube (dirNbr 0 v) = ((toCube v).1 - 1, (toCube v).2.1, (toCube v).2.2) := by
        rw [toCube_dirNbr]; dsimp only; rw [if_neg h0]
      refine ⟨dirNbr_mem_nbrs 0 v, by unfold cubeCoord; rw [htc], by unfold slicePos; rw [htc]; dsimp only; omega, ?_⟩
      unfold slicePrev; dsimp only; rw [htc]; dsimp only; rw [if_pos (by omega)]; exact dirNbr_invol 0 v
    | 2 =>
      have hsn : sliceNext 2 v = dirNbr 1 v := by unfold sliceNext; dsimp only; rw [if_neg h0]
      rw [hsn]
      have htc : toCube (dirNbr 1 v) = ((toCube v).1, (toCube v).2.1 - 1, (toCube v).2.2) := by
        rw [toCube_dirNbr]; dsimp only; rw [if_neg h0]
      refine ⟨dirNbr_mem_nbrs 1 v, by unfold cubeCoord; rw [htc], by unfold slicePos; rw [htc]; dsimp only; omega, ?_⟩
      unfold slicePrev; dsimp only; rw [htc]; dsimp only; rw [if_pos (by omega)]; exact dirNbr_invol 1 v

lemma slicePrev_props (d : Fin 3) (v : ℤ × ℤ) :
    slicePrev d v ∈ nbrs v ∧
    cubeCoord d (slicePrev d v) = cubeCoord d v ∧
    slicePos d (slicePrev d v) = slicePos d v - 1 ∧
    sliceNext d (slicePrev d v) = v := by
  have hs := toCube_sum v
  by_cases h0 : (toCube v).1 + (toCube v).2.1 + (toCube v).2.2 = 0
  · match d with
    | 0 =>
      have hsp : slicePrev 0 v = dirNbr 2 v := by unfold slicePrev; dsimp only; rw [if_pos h0]
      rw [hsp]
      have htc : toCube (dirNbr 2 v) = ((toCube v).1, (toCube v).2.1, (toCube v).2.2 + 1) := by
        rw [toCube_dirNbr]; dsimp only; rw [if_pos h0]
      refine ⟨dirNbr_mem_nbrs 2 v, by unfold cubeCoord; rw [htc], by unfold slicePos; rw [htc]; dsimp only; omega, ?_⟩
      unfold sliceNext; dsimp only; rw [htc]; dsimp only; rw [if_neg (by omega)]; exact dirNbr_invol 2 v
    | 1 =>
      have hsp : slicePrev 1 v = dirNbr 0 v := by unfold slicePrev; dsimp only; rw [if_pos h0]
      rw [hsp]
      have htc : toCube (dirNbr 0 v) = ((toCube v).1 + 1, (toCube v).2.1, (toCube v).2.2) := by
        rw [toCube_dirNbr]; dsimp only; rw [if_pos h0]
      refine ⟨dirNbr_mem_nbrs 0 v, by unfold cubeCoord; rw [htc], by unfold slicePos; rw [htc]; dsimp only; omega, ?_⟩
      unfold sliceNext; dsimp only; rw [htc]; dsimp only; rw [if_neg (by omega)]; exact dirNbr_invol 0 v
    | 2 =>
      have hsp : slicePrev 2 v = dirNbr 1 v := by unfold slicePrev; dsimp only; rw [if_pos h0]
      rw [hsp]
      have htc : toCube (dirNbr 1 v) = ((toCube v).1, (toCube v).2.1 + 1, (toCube v).2.2) := by
        rw [toCube_dirNbr]; dsimp only; rw [if_pos h0]
      refine ⟨dirNbr_mem_nbrs 1 v, by unfold cubeCoord; rw [htc], by unfold slicePos; rw [htc]; dsimp only; omega, ?_⟩
      unfold sliceNext; dsimp only; rw [htc]; dsimp only; rw [if_neg (by omega)]; exact dirNbr_invol 1 v
  · have h1 : (toCube v).1 + (toCube v).2.1 + (toCube v).2.2 = 1 := by split_ifs at hs <;> omega
    match d with
    | 0 =>
      have hsp : slicePrev 0 v = dirNbr 1 v := by unfold slicePrev; dsimp only; rw [if_neg h0]
      rw [hsp]
      have htc : toCube (dirNbr 1 v) = ((toCube v).1, (toCube v).2.1 - 1, (toCube v).2.2) := by
        rw [toCube_dirNbr]; dsimp only; rw [if_neg h0]
      refine ⟨dirNbr_mem_nbrs 1 v, by unfold cubeCoord; rw [htc], by unfold slicePos; rw [htc]; dsimp only; omega, ?_⟩
      unfold sliceNext; dsimp only; rw [htc]; dsimp only; rw [if_pos (by omega)]; exact dirNbr_invol 1 v
    | 1 =>
      have hsp : slicePrev 1 v = dirNbr 2 v := by unfold slicePrev; dsimp only; rw [if_neg h0]
      rw [hsp]
      have htc : toCube (dirNbr 2 v) = ((toCube v).1, (toCube v).2.1, (toCube v).2.2 - 1) := by
        rw [toCube_dirNbr]; dsimp only; rw [if_neg h0]
      refine ⟨dirNbr_mem_nbrs 2 v, by unfold cubeCoord; rw [htc], by unfold slicePos; rw [htc]; dsimp only; omega, ?_⟩
      unfold sliceNext; dsimp only; rw [htc]; dsimp only; rw [if_pos (by omega)]; exact dirNbr_invol 2 v
    | 2 =>
      have hsp : slicePrev 2 v = dirNbr 0 v := by unfold slicePrev; dsimp only; rw [if_neg h0]
      rw [hsp]
      have htc : toCube (dirNbr 0 v) = ((toCube v).1 - 1, (toCube v).2.1, (toCube v).2.2) := by
        rw [toCube_dirNbr]; dsimp only; rw [if_neg h0]
      refine ⟨dirNbr_mem_nbrs 0 v, by unfold cubeCoord; rw [htc], by unfold slicePos; rw [htc]; dsimp only; omega, ?_⟩
      unfold sliceNext; dsimp only; rw [htc]; dsimp only; rw [if_pos (by omega)]; exact dirNbr_invol 0 v

/-! ### Section 4: Inner Boundary, Projection Bound, and Interior Size Bound -/

/-- Inner vertex boundary of a finite set `E`: vertices of `E` with a neighbor outside `E`. -/
def innerBdry (E : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  E.filter (fun v => ∃ w ∈ nbrs v, w ∉ E)

/-- Twice the number of edges induced by `E`. -/
def twiceEdges (E : Finset (ℤ × ℤ)) : ℕ :=
  ∑ v ∈ E, (nbrs v ∩ E).card

/-- Predicate that `s` has exactly one of its two `d`-slice neighbors in `I`. -/
def hasOneSliceNbr (d : Fin 3) (I : Finset (ℤ × ℤ)) (s : ℤ × ℤ) : Prop :=
  Xor' (sliceNext d s ∈ I) (slicePrev d s ∈ I)

instance (d : Fin 3) (I : Finset (ℤ × ℤ)) (s : ℤ × ℤ) :
    Decidable (hasOneSliceNbr d I s) := by
  unfold hasOneSliceNbr Xor'; infer_instance

lemma slice_bound_dir (d : Fin 3) (E : Finset (ℤ × ℤ)) :
    let B := innerBdry E
    let I := E \ B
    2 * (I.image (cubeCoord d)).card ≤ (B.filter (hasOneSliceNbr d I)).card := by
  intro B I
  set P := I.image (cubeCoord d)
  have hfiber : ∀ p ∈ P, 2 ≤ ((B.filter (hasOneSliceNbr d I)).filter (fun s => cubeCoord d s = p)).card := by
    intro p hp
    have hne : (I.filter (fun v => cubeCoord d v = p)).Nonempty := by
      rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
    obtain ⟨vmax, hvmax, hmax⟩ := Finset.exists_max_image _ (slicePos d) hne
    obtain ⟨vmin, hvmin, hmin⟩ := Finset.exists_min_image _ (slicePos d) hne
    have hvmaxI : vmax ∈ I := (Finset.mem_filter.mp hvmax).1
    have hvmaxP : cubeCoord d vmax = p := (Finset.mem_filter.mp hvmax).2
    have hvminI : vmin ∈ I := (Finset.mem_filter.mp hvmin).1
    have hvminP : cubeCoord d vmin = p := (Finset.mem_filter.mp hvmin).2
    set wmax := sliceNext d vmax
    set wmin := slicePrev d vmin
    rcases sliceNext_props d vmax with ⟨hn1, hn2, hn3, hn4⟩
    rcases slicePrev_props d vmin with ⟨hp1, hp2, hp3, hp4⟩
    change slicePos d wmax = slicePos d vmax + 1 at hn3
    change slicePos d wmin = slicePos d vmin - 1 at hp3
    have hI_nbrs : ∀ v ∈ I, ∀ w ∈ nbrs v, w ∈ E := by
      intro v hv w hw
      have h1 := Finset.mem_sdiff.mp hv
      by_contra hwE
      exact h1.2 (Finset.mem_filter.mpr ⟨h1.1, w, hw, hwE⟩)
    have hwmax_notI : wmax ∉ I := by
      intro hwI
      have hmem : wmax ∈ I.filter (fun v => cubeCoord d v = p) :=
        Finset.mem_filter.mpr ⟨hwI, by rw [hn2, hvmaxP]⟩
      have hle := hmax wmax hmem
      omega
    have hwmax_B : wmax ∈ B := by
      have hwE : wmax ∈ E := hI_nbrs vmax hvmaxI wmax hn1
      by_contra hwB
      exact hwmax_notI (Finset.mem_sdiff.mpr ⟨hwE, hwB⟩)
    have hwmax_one : hasOneSliceNbr d I wmax := by
      right
      refine ⟨by rw [hn4]; exact hvmaxI, ?_⟩
      intro hnnI
      rcases sliceNext_props d wmax with ⟨_, hnn2, hnn3, _⟩
      have hmem : sliceNext d wmax ∈ I.filter (fun v => cubeCoord d v = p) :=
        Finset.mem_filter.mpr ⟨hnnI, by rw [hnn2, hn2, hvmaxP]⟩
      have hle := hmax _ hmem
      omega
    have hwmin_notI : wmin ∉ I := by
      intro hwI
      have hmem : wmin ∈ I.filter (fun v => cubeCoord d v = p) :=
        Finset.mem_filter.mpr ⟨hwI, by rw [hp2, hvminP]⟩
      have hle := hmin wmin hmem
      omega
    have hwmin_B : wmin ∈ B := by
      have hwE : wmin ∈ E := hI_nbrs vmin hvminI wmin hp1
      by_contra hwB
      exact hwmin_notI (Finset.mem_sdiff.mpr ⟨hwE, hwB⟩)
    have hwmin_one : hasOneSliceNbr d I wmin := by
      left
      refine ⟨by rw [hp4]; exact hvminI, ?_⟩
      intro hppI
      rcases slicePrev_props d wmin with ⟨_, hpp2, hpp3, _⟩
      have hmem : slicePrev d wmin ∈ I.filter (fun v => cubeCoord d v = p) :=
        Finset.mem_filter.mpr ⟨hppI, by rw [hpp2, hp2, hvminP]⟩
      have hle := hmin _ hmem
      omega
    have hne_w : wmax ≠ wmin := by
      intro heq
      have hpos : slicePos d wmax = slicePos d wmin := congrArg (slicePos d) heq
      have hminmax : slicePos d vmin ≤ slicePos d vmax := hmax vmin hvmin
      omega
    have hsub : ({wmax, wmin} : Finset _) ⊆
        (B.filter (hasOneSliceNbr d I)).filter (fun s => cubeCoord d s = p) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · simp only [Finset.mem_filter]; exact ⟨⟨hwmax_B, hwmax_one⟩, by rw [hn2, hvmaxP]⟩
      · simp only [Finset.mem_filter]; exact ⟨⟨hwmin_B, hwmin_one⟩, by rw [hp2, hvminP]⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne_w] at hc
    exact hc
  calc 2 * P.card = ∑ _p ∈ P, 2 := by simp [mul_comm]
    _ ≤ ∑ p ∈ P, ((B.filter (hasOneSliceNbr d I)).filter (fun s => cubeCoord d s = p)).card :=
        Finset.sum_le_sum hfiber
    _ = (P.biUnion (fun p => (B.filter (hasOneSliceNbr d I)).filter (fun s => cubeCoord d s = p))).card := by
        rw [Finset.card_biUnion]
        intro p1 _ p2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro s h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    _ ≤ (B.filter (hasOneSliceNbr d I)).card := by
        apply Finset.card_le_card
        intro s hs
        simp only [Finset.mem_biUnion, Finset.mem_filter] at hs
        rcases hs with ⟨_, _, h, _⟩
        exact Finset.mem_filter.mpr h

lemma count_hasOneSliceNbr (I : Finset (ℤ × ℤ)) (s : ℤ × ℤ) :
    (if hasOneSliceNbr 0 I s then 1 else 0) +
    (if hasOneSliceNbr 1 I s then 1 else 0) +
    (if hasOneSliceNbr 2 I s then 1 else 0) =
    if (nbrs s ∩ I).card = 1 ∨ (nbrs s ∩ I).card = 2 then 2 else 0 := by
  have hnbrs : nbrs s = {dirNbr 0 s, dirNbr 1 s, dirNbr 2 s} := nbrs_eq_dirNbr s
  have hinj := dirNbr_injective_dir s
  have h01 : dirNbr 0 s ≠ dirNbr 1 s := fun h => by have := hinj h; contradiction
  have h02 : dirNbr 0 s ≠ dirNbr 2 s := fun h => by have := hinj h; contradiction
  have h12 : dirNbr 1 s ≠ dirNbr 2 s := fun h => by have := hinj h; contradiction
  have hcard : (nbrs s ∩ I).card =
      (if dirNbr 0 s ∈ I then 1 else 0) +
      (if dirNbr 1 s ∈ I then 1 else 0) +
      (if dirNbr 2 s ∈ I then 1 else 0) := by
    have hbij : (Finset.univ.filter (fun d : Fin 3 => dirNbr d s ∈ I)).card = (nbrs s ∩ I).card := by
      apply Finset.card_bij (fun d _ => dirNbr d s)
      · intro d hd
        exact Finset.mem_inter.mpr ⟨dirNbr_mem_nbrs d s, (Finset.mem_filter.mp hd).2⟩
      · intro d1 _ d2 _ heq; exact hinj heq
      · intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
        rw [hnbrs] at hx1; simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        rcases hx1 with rfl | rfl | rfl
        · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩, rfl⟩
        · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩, rfl⟩
        · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩, rfl⟩
    rw [← hbij, Finset.card_filter, Fin.sum_univ_three]
  rw [hcard]
  unfold hasOneSliceNbr sliceNext slicePrev Xor'
  by_cases hs0 : (toCube s).1 + (toCube s).2.1 + (toCube s).2.2 = 0 <;>
    by_cases b0 : dirNbr 0 s ∈ I <;> by_cases b1 : dirNbr 1 s ∈ I <;> by_cases b2 : dirNbr 2 s ∈ I <;>
    simp [hs0, b0, b1, b2]

/-- Projection bound: `|P_I| + |Q_I| + |R_I|` is at most the number of boundary vertices with `1` or
`2` neighbors in `I`. -/
lemma proj_bound (E : Finset (ℤ × ℤ)) :
    let B := innerBdry E
    let I := E \ B
    (I.image (cubeCoord 0)).card + (I.image (cubeCoord 1)).card + (I.image (cubeCoord 2)).card ≤
      (B.filter (fun s => (nbrs s ∩ I).card = 1 ∨ (nbrs s ∩ I).card = 2)).card := by
  intro B I
  have h0 := slice_bound_dir 0 E
  have h1 := slice_bound_dir 1 E
  have h2 := slice_bound_dir 2 E
  dsimp only at h0 h1 h2
  have hsum : (B.filter (hasOneSliceNbr 0 I)).card +
      (B.filter (hasOneSliceNbr 1 I)).card +
      (B.filter (hasOneSliceNbr 2 I)).card =
      2 * (B.filter (fun s => (nbrs s ∩ I).card = 1 ∨ (nbrs s ∩ I).card = 2)).card := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    calc ∑ x ∈ B, ((if hasOneSliceNbr 0 I x then 1 else 0) +
            (if hasOneSliceNbr 1 I x then 1 else 0) +
            (if hasOneSliceNbr 2 I x then 1 else 0))
        = ∑ x ∈ B, (if (nbrs x ∩ I).card = 1 ∨ (nbrs x ∩ I).card = 2 then 2 else 0) :=
          Finset.sum_congr rfl fun x _ => count_hasOneSliceNbr I x
      _ = ∑ x ∈ B, 2 * (if (nbrs x ∩ I).card = 1 ∨ (nbrs x ∩ I).card = 2 then 1 else 0) :=
          Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
      _ = 2 * ∑ x ∈ B, (if (nbrs x ∩ I).card = 1 ∨ (nbrs x ∩ I).card = 2 then 1 else 0) := by
          rw [← Finset.mul_sum]
  dsimp only [B, I] at hsum ⊢
  omega

/-- Bound on `|I|` in terms of the sum of its three cube-coordinate projection sizes. -/
lemma interior_card_le_hVal {I : Finset (ℤ × ℤ)} (hI : I.Nonempty) :
    (I.card : ℤ) ≤ hVal ((I.image (cubeCoord 0)).card +
      (I.image (cubeCoord 1)).card + (I.image (cubeCoord 2)).card) := by
  set P := I.image (cubeCoord 0)
  set Q := I.image (cubeCoord 1)
  set R := I.image (cubeCoord 2)
  have hP : 1 ≤ P.card := Finset.card_pos.mpr (hI.image _)
  have hQ : 1 ≤ Q.card := Finset.card_pos.mpr (hI.image _)
  have hR : 1 ≤ R.card := Finset.card_pos.mpr (hI.image _)
  let eP := P.orderIsoOfFin rfl
  let eQ := Q.orderIsoOfFin rfl
  let eR := R.orderIsoOfFin rfl
  let idxP : ℤ → ℕ := fun x => if hx : x ∈ P then (eP.symm ⟨x, hx⟩).1 else 0
  let idxQ : ℤ → ℕ := fun x => if hx : x ∈ Q then (eQ.symm ⟨x, hx⟩).1 else 0
  let idxR : ℤ → ℕ := fun x => if hx : x ∈ R then (eR.symm ⟨x, hx⟩).1 else 0
  let φ : ℤ × ℤ → ℕ × ℕ × ℕ := fun v => (idxP (cubeCoord 0 v), idxQ (cubeCoord 1 v), idxR (cubeCoord 2 v))
  have hP_lt : ∀ a ∈ P, ∀ b ∈ P, idxP a ≤ idxP b ↔ a ≤ b := by
    intro a ha b hb
    simp only [idxP, dif_pos ha, dif_pos hb]
    exact eP.symm.le_iff_le (x := ⟨a, ha⟩) (y := ⟨b, hb⟩)
  have hQ_lt : ∀ a ∈ Q, ∀ b ∈ Q, idxQ a ≤ idxQ b ↔ a ≤ b := by
    intro a ha b hb
    simp only [idxQ, dif_pos ha, dif_pos hb]
    exact eQ.symm.le_iff_le (x := ⟨a, ha⟩) (y := ⟨b, hb⟩)
  have hR_lt : ∀ a ∈ R, ∀ b ∈ R, idxR a ≤ idxR b ↔ a ≤ b := by
    intro a ha b hb
    simp only [idxR, dif_pos ha, dif_pos hb]
    exact eR.symm.le_iff_le (x := ⟨a, ha⟩) (y := ⟨b, hb⟩)
  have hφ_inj : Set.InjOn φ I := by
    intro u hu v hv heq
    simp only [φ, Prod.mk.injEq] at heq
    have h0 : cubeCoord 0 u = cubeCoord 0 v := le_antisymm
      ((hP_lt _ (Finset.mem_image_of_mem _ hu) _ (Finset.mem_image_of_mem _ hv)).mp (le_of_eq heq.1))
      ((hP_lt _ (Finset.mem_image_of_mem _ hv) _ (Finset.mem_image_of_mem _ hu)).mp (le_of_eq heq.1.symm))
    have h1 : cubeCoord 1 u = cubeCoord 1 v := le_antisymm
      ((hQ_lt _ (Finset.mem_image_of_mem _ hu) _ (Finset.mem_image_of_mem _ hv)).mp (le_of_eq heq.2.1))
      ((hQ_lt _ (Finset.mem_image_of_mem _ hv) _ (Finset.mem_image_of_mem _ hu)).mp (le_of_eq heq.2.1.symm))
    have h2 : cubeCoord 2 u = cubeCoord 2 v := le_antisymm
      ((hR_lt _ (Finset.mem_image_of_mem _ hu) _ (Finset.mem_image_of_mem _ hv)).mp (le_of_eq heq.2.2))
      ((hR_lt _ (Finset.mem_image_of_mem _ hv) _ (Finset.mem_image_of_mem _ hu)).mp (le_of_eq heq.2.2.symm))
    apply toCube_injective
    unfold cubeCoord at h0 h1 h2
    exact Prod.ext h0 (Prod.ext h1 h2)
  set T := I.image φ
  have hTcard : T.card = I.card := Finset.card_image_of_injOn hφ_inj
  have hTsub : T ⊆ Finset.range P.card ×ˢ (Finset.range Q.card ×ˢ Finset.range R.card) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range]
    dsimp only [φ, idxP, idxQ, idxR]
    rw [dif_pos (Finset.mem_image_of_mem (cubeCoord 0) hv),
      dif_pos (Finset.mem_image_of_mem (cubeCoord 1) hv),
      dif_pos (Finset.mem_image_of_mem (cubeCoord 2) hv)]
    exact ⟨(eP.symm _).2, (eQ.symm _).2, (eR.symm _).2⟩
  have hno3 : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
      x.1 ≤ y.1 → x.2.1 ≤ y.2.1 → x.2.2 ≤ y.2.2 → x ≠ y →
      y.1 ≤ z.1 → y.2.1 ≤ z.2.1 → y.2.2 ≤ z.2.2 → y ≠ z → False := by
    intro x hx y hy z hz hxy1 hxy2 hxy3 hxy hzy1 hzy2 hzy3 hyz
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    have c1 : cubeCoord 0 u ≤ cubeCoord 0 v :=
      (hP_lt _ (Finset.mem_image_of_mem _ hu) _ (Finset.mem_image_of_mem _ hv)).mp hxy1
    have c2 : cubeCoord 1 u ≤ cubeCoord 1 v :=
      (hQ_lt _ (Finset.mem_image_of_mem _ hu) _ (Finset.mem_image_of_mem _ hv)).mp hxy2
    have c3 : cubeCoord 2 u ≤ cubeCoord 2 v :=
      (hR_lt _ (Finset.mem_image_of_mem _ hu) _ (Finset.mem_image_of_mem _ hv)).mp hxy3
    have d1 : cubeCoord 0 v ≤ cubeCoord 0 w :=
      (hP_lt _ (Finset.mem_image_of_mem _ hv) _ (Finset.mem_image_of_mem _ hw)).mp hzy1
    have d2 : cubeCoord 1 v ≤ cubeCoord 1 w :=
      (hQ_lt _ (Finset.mem_image_of_mem _ hv) _ (Finset.mem_image_of_mem _ hw)).mp hzy2
    have d3 : cubeCoord 2 v ≤ cubeCoord 2 w :=
      (hR_lt _ (Finset.mem_image_of_mem _ hv) _ (Finset.mem_image_of_mem _ hw)).mp hzy3
    have huv : u ≠ v := fun h => hxy (congrArg φ h)
    have hvw : v ≠ w := fun h => hyz (congrArg φ h)
    unfold cubeCoord at c1 c2 c3 d1 d2 d3
    dsimp only at c1 c2 c3 d1 d2 d3
    have hlt1 : (toCube u).1 + (toCube u).2.1 + (toCube u).2.2 <
        (toCube v).1 + (toCube v).2.1 + (toCube v).2.2 := by
      by_contra hge
      apply huv; apply toCube_injective
      exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
    have hlt2 : (toCube v).1 + (toCube v).2.1 + (toCube v).2.2 <
        (toCube w).1 + (toCube w).2.1 + (toCube w).2.2 := by
      by_contra hge
      apply hvw; apply toCube_injective
      exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
    have su := toCube_sum u
    have sv := toCube_sum v
    have sw := toCube_sum w
    split_ifs at su sv sw <;> omega
  have hsp := two_sperner_bound hP hQ hR T hTsub hno3
  have hmid := rankCard_mid_sum_le hP hQ hR
  rw [← hTcard]
  exact le_trans (by exact_mod_cast hsp) hmid

/-- Crude quadratic bound `|E| ≤ 2 * |B|^2 + |B|` used for push-out termination. -/
lemma card_le_of_innerBdry (E : Finset (ℤ × ℤ)) :
    E.card ≤ 2 * (innerBdry E).card ^ 2 + (innerBdry E).card := by
  set B := innerBdry E
  set I := E \ B
  have hBsub : B ⊆ E := Finset.filter_subset _ _
  have hE : E.card = I.card + B.card := (Finset.card_sdiff_add_card_eq_card hBsub).symm
  rw [hE]
  suffices hI : I.card ≤ 2 * B.card ^ 2 by omega
  by_cases hne : I.Nonempty
  · have h1 := interior_card_le_hVal hne
    have h2 := proj_bound E
    have h3 : (B.filter (fun s => (nbrs s ∩ I).card = 1 ∨ (nbrs s ∩ I).card = 2)).card ≤ B.card :=
      Finset.card_filter_le _ _
    set m := (I.image (cubeCoord 0)).card + (I.image (cubeCoord 1)).card + (I.image (cubeCoord 2)).card
    have hmB : m ≤ B.card := le_trans h2 h3
    have hhm : hVal m ≤ 2 * (m : ℤ) ^ 2 := by
      unfold hVal
      have hdiv : (((m : ℤ) - 3) ^ 2 + 3) / 12 ≤ ((m : ℤ) - 3) ^ 2 + 3 := by
        apply Int.ediv_le_self; nlinarith
      have hm3 : 3 ≤ m := by
        have := Finset.card_pos.mpr (hne.image (cubeCoord 0))
        have := Finset.card_pos.mpr (hne.image (cubeCoord 1))
        have := Finset.card_pos.mpr (hne.image (cubeCoord 2))
        omega
      nlinarith
    have hI_Z : (I.card : ℤ) ≤ 2 * (B.card : ℤ) ^ 2 := by
      calc (I.card : ℤ) ≤ hVal m := h1
        _ ≤ 2 * (m : ℤ) ^ 2 := hhm
        _ ≤ 2 * (B.card : ℤ) ^ 2 := by nlinarith
    exact_mod_cast hI_Z
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-! ### Section 5: Push-Out Reduction and Upper Bound on `twiceEdges` -/

lemma twiceEdges_mono {E1 E2 : Finset (ℤ × ℤ)} (h : E1 ⊆ E2) :
    twiceEdges E1 ≤ twiceEdges E2 := by
  unfold twiceEdges
  calc ∑ v ∈ E1, (nbrs v ∩ E1).card
      ≤ ∑ v ∈ E1, (nbrs v ∩ E2).card :=
        Finset.sum_le_sum fun v _ => Finset.card_le_card (Finset.inter_subset_inter_left h)
    _ ≤ ∑ v ∈ E2, (nbrs v ∩ E2).card :=
        Finset.sum_le_sum_of_subset h

/-- Base case of push-out: when no boundary vertex has degree 2 in `E`. -/
lemma twiceEdges_le_of_no_deg2 (n : ℕ) (E : Finset (ℤ × ℤ)) (hB : (innerBdry E).card ≤ n)
    (hdeg2 : ∀ s ∈ innerBdry E, (nbrs s ∩ E).card ≠ 2) :
    (twiceEdges E : ℤ) ≤ 2 * formula n := by
  set B := innerBdry E
  set I := E \ B
  have hBsub : B ⊆ E := Finset.filter_subset _ _
  have hdeg_le1 : ∀ s ∈ B, (nbrs s ∩ E).card ≤ 1 := by
    intro s hs
    have hlt3 : (nbrs s ∩ E).card < 3 := by
      rcases (Finset.mem_filter.mp hs).2 with ⟨w, hw1, hw2⟩
      have h1 : (nbrs s ∩ E) ⊂ nbrs s := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.inter_subset_left, fun heq => hw2 ?_⟩
        have : w ∈ nbrs s ∩ E := heq.symm ▸ hw1
        exact (Finset.mem_inter.mp this).2
      have := Finset.card_lt_card h1
      rwa [card_nbrs] at this
    have hne2 := hdeg2 s hs
    omega
  have hdeg_I : ∀ v ∈ I, (nbrs v ∩ E).card = 3 := by
    intro v hv
    have h1 := Finset.mem_sdiff.mp hv
    have hsub : nbrs v ⊆ E := by
      intro w hw
      by_contra hwE
      exact h1.2 (Finset.mem_filter.mpr ⟨h1.1, w, hw, hwE⟩)
    rw [Finset.inter_eq_left.mpr hsub, card_nbrs]
  have htw : twiceEdges E ≤ 3 * I.card + B.card := by
    unfold twiceEdges
    have hdisj : Disjoint I B := disjoint_sdiff_self_left
    have hunion : I ∪ B = E := Finset.sdiff_union_of_subset hBsub
    rw [show ∑ v ∈ E, (nbrs v ∩ E).card = ∑ v ∈ I ∪ B, (nbrs v ∩ E).card by rw [hunion],
      Finset.sum_union hdisj]
    have h1 : ∑ v ∈ I, (nbrs v ∩ E).card = 3 * I.card := by
      rw [Finset.sum_congr rfl hdeg_I]; simp [mul_comm]
    have h2 : ∑ v ∈ B, (nbrs v ∩ E).card ≤ B.card := by
      calc ∑ v ∈ B, (nbrs v ∩ E).card ≤ ∑ _v ∈ B, 1 := Finset.sum_le_sum hdeg_le1
        _ = B.card := by simp
    omega
  by_cases hIne : I.Nonempty
  · have hI1 := interior_card_le_hVal hIne
    have hI2 := proj_bound E
    dsimp only at hI2
    have hI3 : (B.filter (fun s => (nbrs s ∩ I).card = 1 ∨ (nbrs s ∩ I).card = 2)).card ≤ B.card :=
      Finset.card_filter_le _ _
    set m := (I.image (cubeCoord 0)).card + (I.image (cubeCoord 1)).card + (I.image (cubeCoord 2)).card
    have hm3 : 3 ≤ m := by
      have := Finset.card_pos.mpr (hIne.image (cubeCoord 0))
      have := Finset.card_pos.mpr (hIne.image (cubeCoord 1))
      have := Finset.card_pos.mpr (hIne.image (cubeCoord 2))
      omega
    have hmn : m ≤ n := le_trans (le_trans hI2 hI3) hB
    have hhn := hVal_mono hm3 hmn
    have hf := two_mul_formula_eq (by omega : 2 ≤ n)
    have htwZ : (twiceEdges E : ℤ) ≤ 3 * (I.card : ℤ) + (B.card : ℤ) := by exact_mod_cast htw
    have hBZ : (B.card : ℤ) ≤ (n : ℤ) := by exact_mod_cast hB
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hIne
    rw [hIne, Finset.card_empty, mul_zero, zero_add] at htw
    have htw' : twiceEdges E ≤ n := le_trans htw hB
    by_cases hn2 : n < 2
    · interval_cases n
      · have hE0 : twiceEdges E = 0 := by omega
        rw [hE0]; unfold formula; norm_num
      · have hB1 : B.card ≤ 1 := hB
        have hE_eq_B : E = B := by
          have := Finset.sdiff_union_of_subset hBsub
          change I ∪ B = E at this
          rw [hIne, Finset.empty_union] at this; exact this.symm
        have hE0 : twiceEdges E = 0 := by
          unfold twiceEdges
          apply Finset.sum_eq_zero
          intro v hv
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
          have hvw : v = w := by
            rw [hE_eq_B] at hv hw2
            exact Finset.card_le_one.mp hB1 v hv w hw2
          subst hvw
          exact adj_irrefl v ((mem_nbrs_iff_adj v v).mp hw1)
        rw [hE0]; unfold formula; norm_num
    · have hf := formula_eq_of_ge_two (by omega : 2 ≤ n)
      have hdiv : 0 ≤ (((n : ℤ) - 3) ^ 2 + 3) / 12 :=
        Int.ediv_nonneg (by nlinarith) (by norm_num)
      omega

/-- Main upper bound for any finite set `E` with `|∂_in(E)| ≤ n`. -/
lemma twiceEdges_le_two_formula (n : ℕ) (E : Finset (ℤ × ℤ)) (hB : (innerBdry E).card ≤ n) :
    (twiceEdges E : ℤ) ≤ 2 * formula n := by
  suffices h : ∀ k : ℕ, ∀ E : Finset (ℤ × ℤ),
      (innerBdry E).card ≤ n → 2 * n ^ 2 + n - E.card ≤ k →
      (twiceEdges E : ℤ) ≤ 2 * formula n from
    h (2 * n ^ 2 + n - E.card) E hB le_rfl
  intro k
  induction k with
  | zero =>
    intro E hB hk
    by_cases hdeg2 : ∃ s ∈ innerBdry E, (nbrs s ∩ E).card = 2
    · rcases hdeg2 with ⟨s, hsB, hsdeg⟩
      have hcard_sdiff : (nbrs s \ E).card = 1 := by
        have := Finset.card_sdiff_add_card_inter (nbrs s) E
        rw [card_nbrs] at this
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (nbrs s \ E).card)
      have hw_notE : w ∉ E := (Finset.mem_sdiff.mp hw).2
      set E' := insert w E
      have hB'_sub : innerBdry E' ⊆ insert w ((innerBdry E).erase s) := by
        intro v hv
        simp only [innerBdry, Finset.mem_filter] at hv
        rcases hv with ⟨hvE', u, hu_nbr, hu_notE'⟩
        have hu_notE : u ∉ E := fun h => hu_notE' (Finset.mem_insert_of_mem h)
        by_cases hvw : v = w
        · subst hvw; exact Finset.mem_insert_self _ _
        · have hvE : v ∈ E := (Finset.mem_insert.mp hvE').resolve_left hvw
          have hvs : v ≠ s := by
            intro hvs
            have h1 : u ∈ nbrs s \ E := Finset.mem_sdiff.mpr ⟨hvs ▸ hu_nbr, hu_notE⟩
            have huw : u = w := by
              rcases Finset.card_eq_one.mp hcard_sdiff with ⟨z, hz⟩
              have hz1 : u = z := Finset.mem_singleton.mp (hz ▸ h1)
              have hz2 : w = z := Finset.mem_singleton.mp (hz ▸ hw)
              exact hz1.trans hz2.symm
            exact hu_notE' (huw ▸ Finset.mem_insert_self _ _)
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvs, Finset.mem_filter.mpr ⟨hvE, u, hu_nbr, hu_notE⟩⟩)
      have hB'_card : (innerBdry E').card ≤ n := by
        calc (innerBdry E').card ≤ (insert w ((innerBdry E).erase s)).card := Finset.card_le_card hB'_sub
          _ ≤ ((innerBdry E).erase s).card + 1 := Finset.card_insert_le _ _
          _ = (innerBdry E).card := by rw [Finset.card_erase_add_one hsB]
          _ ≤ n := hB
      have hE'_card : E'.card = E.card + 1 := Finset.card_insert_of_notMem hw_notE
      have hbound := card_le_of_innerBdry E'
      have hbound2 : 2 * (innerBdry E').card ^ 2 + (innerBdry E').card ≤ 2 * n ^ 2 + n := by
        nlinarith
      omega
    · push Not at hdeg2
      exact twiceEdges_le_of_no_deg2 n E hB hdeg2
  | succ k ih =>
    intro E hB hk
    by_cases hdeg2 : ∃ s ∈ innerBdry E, (nbrs s ∩ E).card = 2
    · rcases hdeg2 with ⟨s, hsB, hsdeg⟩
      have hcard_sdiff : (nbrs s \ E).card = 1 := by
        have := Finset.card_sdiff_add_card_inter (nbrs s) E
        rw [card_nbrs] at this
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (nbrs s \ E).card)
      have hw_notE : w ∉ E := (Finset.mem_sdiff.mp hw).2
      set E' := insert w E
      have hB'_sub : innerBdry E' ⊆ insert w ((innerBdry E).erase s) := by
        intro v hv
        simp only [innerBdry, Finset.mem_filter] at hv
        rcases hv with ⟨hvE', u, hu_nbr, hu_notE'⟩
        have hu_notE : u ∉ E := fun h => hu_notE' (Finset.mem_insert_of_mem h)
        by_cases hvw : v = w
        · subst hvw; exact Finset.mem_insert_self _ _
        · have hvE : v ∈ E := (Finset.mem_insert.mp hvE').resolve_left hvw
          have hvs : v ≠ s := by
            intro hvs
            have h1 : u ∈ nbrs s \ E := Finset.mem_sdiff.mpr ⟨hvs ▸ hu_nbr, hu_notE⟩
            have huw : u = w := by
              rcases Finset.card_eq_one.mp hcard_sdiff with ⟨z, hz⟩
              have hz1 : u = z := Finset.mem_singleton.mp (hz ▸ h1)
              have hz2 : w = z := Finset.mem_singleton.mp (hz ▸ hw)
              exact hz1.trans hz2.symm
            exact hu_notE' (huw ▸ Finset.mem_insert_self _ _)
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvs, Finset.mem_filter.mpr ⟨hvE, u, hu_nbr, hu_notE⟩⟩)
      have hB'_card : (innerBdry E').card ≤ n := by
        calc (innerBdry E').card ≤ (insert w ((innerBdry E).erase s)).card := Finset.card_le_card hB'_sub
          _ ≤ ((innerBdry E).erase s).card + 1 := Finset.card_insert_le _ _
          _ = (innerBdry E).card := by rw [Finset.card_erase_add_one hsB]
          _ ≤ n := hB
      have hE'_card : E'.card = E.card + 1 := Finset.card_insert_of_notMem hw_notE
      have hbound := card_le_of_innerBdry E'
      have hbound2 : 2 * (innerBdry E').card ^ 2 + (innerBdry E').card ≤ 2 * n ^ 2 + n := by
        nlinarith
      have hmono : (twiceEdges E : ℤ) ≤ (twiceEdges E' : ℤ) := by
        exact_mod_cast twiceEdges_mono (Finset.subset_insert w E)
      exact le_trans hmono (ih E' hB'_card (by omega))
    · push Not at hdeg2
      exact twiceEdges_le_of_no_deg2 n E hB hdeg2

/-! ### Section 6: Connecting `Enclosed` and `blockedCount` to `twiceEdges` -/

lemma horiz_ray_right (S : Finset (ℤ × ℤ)) (v : ℤ × ℤ)
    (havoid : ∀ k : ℕ, (v.1 + k, v.2) ∉ S) :
    ¬ Enclosed S v := by
  rintro (hvS | hfin)
  · exact havoid 0 (by simpa using hvS)
  · have hsub : Set.range (fun k : ℕ => (v.1 + (k : ℤ), v.2)) ⊆
        {w | Relation.ReflTransGen (fun a b => Adj a b ∧ b ∉ S) v w} := by
      rintro _ ⟨k, rfl⟩
      induction k with
      | zero => simpa using Relation.ReflTransGen.refl
      | succ k ih =>
        apply Relation.ReflTransGen.tail ih
        refine ⟨?_, havoid (k + 1)⟩
        left; exact ⟨rfl, Or.inl (by push_cast; ring)⟩
    have hinf : (Set.range (fun k : ℕ => (v.1 + (k : ℤ), v.2))).Infinite :=
      Set.infinite_range_of_injective (fun a b h => by
        simp only [Prod.mk.injEq] at h; omega)
    exact hinf (hfin.subset hsub)

lemma horiz_ray_left (S : Finset (ℤ × ℤ)) (v : ℤ × ℤ)
    (havoid : ∀ k : ℕ, (v.1 - k, v.2) ∉ S) :
    ¬ Enclosed S v := by
  rintro (hvS | hfin)
  · exact havoid 0 (by simpa using hvS)
  · have hsub : Set.range (fun k : ℕ => (v.1 - (k : ℤ), v.2)) ⊆
        {w | Relation.ReflTransGen (fun a b => Adj a b ∧ b ∉ S) v w} := by
      rintro _ ⟨k, rfl⟩
      induction k with
      | zero => simpa using Relation.ReflTransGen.refl
      | succ k ih =>
        apply Relation.ReflTransGen.tail ih
        refine ⟨?_, havoid (k + 1)⟩
        left; exact ⟨rfl, Or.inr (by push_cast; ring)⟩
    have hinf : (Set.range (fun k : ℕ => (v.1 - (k : ℤ), v.2))).Infinite :=
      Set.infinite_range_of_injective (fun a b h => by
        simp only [Prod.mk.injEq] at h; omega)
    exact hinf (hfin.subset hsub)

/-- The set of vertices enclosed by a finite cone set `S` is finite. -/
lemma enclosed_finite (S : Finset (ℤ × ℤ)) : {v | Enclosed S v}.Finite := by
  set M : ℤ := (S.sup (fun v => max v.1.natAbs v.2.natAbs) : ℕ) + 1
  have hsub : {v | Enclosed S v} ⊆ (Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M : Finset (ℤ × ℤ)) := by
    intro v hv
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    by_contra hout
    have hS_lt : ∀ s ∈ S, s.1 < M ∧ -M < s.1 ∧ s.2 < M ∧ -M < s.2 := by
      intro s hs
      have hle : max s.1.natAbs s.2.natAbs ≤ S.sup (fun v => max v.1.natAbs v.2.natAbs) :=
        Finset.le_sup (f := fun v : ℤ × ℤ => max v.1.natAbs v.2.natAbs) hs
      have h1 : s.1.natAbs ≤ S.sup (fun v => max v.1.natAbs v.2.natAbs) := le_trans (le_max_left _ _) hle
      have h2 : s.2.natAbs ≤ S.sup (fun v => max v.1.natAbs v.2.natAbs) := le_trans (le_max_right _ _) hle
      dsimp [M]
      omega
    by_cases h1 : M ≤ v.1
    · exact horiz_ray_right S v (fun k hmem => by have := (hS_lt _ hmem).1; omega) hv
    · by_cases h2 : v.1 ≤ -M
      · exact horiz_ray_left S v (fun k hmem => by have := (hS_lt _ hmem).2.1; omega) hv
      · by_cases h3 : M ≤ v.2
        · exact horiz_ray_right S v (fun k hmem => by have := (hS_lt _ hmem).2.2.1; omega) hv
        · have h4 : v.2 ≤ -M := by omega
          exact horiz_ray_right S v (fun k hmem => by have := (hS_lt _ hmem).2.2.2; omega) hv
  exact (Finset.finite_toSet _).subset hsub

lemma enclosed_nbr_of_not_mem {S : Finset (ℤ × ℤ)} {v w : ℤ × ℤ}
    (hv : Enclosed S v) (hvS : v ∉ S) (hadj : Adj v w) : Enclosed S w := by
  by_cases hwS : w ∈ S
  · exact Or.inl hwS
  · right
    rcases hv with hvS' | hfin
    · exact absurd hvS' hvS
    · apply hfin.subset
      intro u hu
      exact Relation.ReflTransGen.head ⟨hadj, hwS⟩ hu

lemma blockedOrdered_ncard_eq_twiceEdges (S : Finset (ℤ × ℤ)) :
    (blockedOrdered S).ncard = twiceEdges (enclosed_finite S).toFinset := by
  set E := (enclosed_finite S).toFinset
  have hmemE : ∀ v, v ∈ E ↔ Enclosed S v := fun v => Set.Finite.mem_toFinset _
  have hset : blockedOrdered S = (E.biUnion (fun u => (nbrs u ∩ E).image (fun v => (u, v))) : Set _) := by
    ext ⟨u, v⟩
    simp only [blockedOrdered, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_inter, Prod.mk.injEq]
    constructor
    · rintro ⟨hadj, hu, hv⟩
      exact ⟨u, (hmemE u).mpr hu, v, ⟨(mem_nbrs_iff_adj u v).mpr hadj, (hmemE v).mpr hv⟩, rfl, rfl⟩
    · rintro ⟨u', hu', v', ⟨hv1, hv2⟩, rfl, rfl⟩
      exact ⟨(mem_nbrs_iff_adj u' v').mp hv1, (hmemE u').mp hu', (hmemE v').mp hv2⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_biUnion]
  · unfold twiceEdges
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  · intro u1 _ u2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_image] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩
    rcases h2 with ⟨_, _, h⟩
    exact hne (congrArg Prod.fst h).symm

/-- Upper bound for any cone set `S`. -/
lemma blockedCount_le_formula (S : Finset (ℤ × ℤ)) :
    (blockedCount S : ℤ) ≤ formula S.card := by
  set E := (enclosed_finite S).toFinset
  have hmemE : ∀ v, v ∈ E ↔ Enclosed S v := fun v => Set.Finite.mem_toFinset (enclosed_finite S)
  have hBsub : innerBdry E ⊆ S := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvE, w, hw_nbr, hw_notE⟩
    by_contra hvS
    have hw_enc := enclosed_nbr_of_not_mem ((hmemE v).mp hvE) hvS
      ((mem_nbrs_iff_adj v w).mp hw_nbr)
    exact hw_notE ((hmemE w).mpr hw_enc)
  have hBcard : (innerBdry E).card ≤ S.card := Finset.card_le_card hBsub
  have htw := twiceEdges_le_two_formula S.card E hBcard
  unfold blockedCount
  rw [blockedOrdered_ncard_eq_twiceEdges]
  change ((twiceEdges E / 2 : ℕ) : ℤ) ≤ formula S.card
  omega

/-! ### Section 7: Lower Bound Construction -/

/-- If `E` is finite and `S ⊇ ∂_in(E)`, then every vertex of `E` is enclosed by `S`. -/
lemma enclosed_of_innerBdry_subset' {S E : Finset (ℤ × ℤ)} (hB : innerBdry E ⊆ S)
    {v : ℤ × ℤ} (hv : v ∈ E) : Enclosed S v := by
  by_cases hvS : v ∈ S
  · exact Or.inl hvS
  · right
    have hreach : ∀ u, u ∈ E → u ∉ S → ∀ w,
        Relation.ReflTransGen (fun a b => Adj a b ∧ b ∉ S) u w → w ∈ E := by
      intro u huE huS w hpath
      induction hpath using Relation.ReflTransGen.head_induction_on with
      | refl => exact huE
      | @head a b hstep _ ih =>
        rcases hstep with ⟨hadj, hbS⟩
        have hbE : b ∈ E := by
          by_contra hbE
          exact huS (hB (Finset.mem_filter.mpr ⟨huE, b, (mem_nbrs_iff_adj a b).mpr hadj, hbE⟩))
        exact ih hbE hbS
    exact (Finset.finite_toSet E).subset (fun w hw => hreach v hv hvS w hw)

lemma exists_superset_card (B : Finset (ℤ × ℤ)) (n : ℕ) (h : B.card ≤ n) :
    ∃ S : Finset (ℤ × ℤ), B ⊆ S ∧ S.card = n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact ⟨B, subset_rfl, by simp⟩
  | succ k ih =>
    rcases ih (by omega) with ⟨S, hBS, hScard⟩
    have hinf : (Set.univ : Set (ℤ × ℤ)).Infinite := Set.infinite_univ
    obtain ⟨x, -, hxS⟩ := (hinf.sdiff (Finset.finite_toSet S)).nonempty
    exact ⟨insert x S, hBS.trans (Finset.subset_insert x S), by rw [Finset.card_insert_of_notMem hxS, hScard]; omega⟩

lemma twiceEdges_even (E : Finset (ℤ × ℤ)) : Even (twiceEdges E) := by
  -- Every edge `{u, v}` inside `E` connects an even-parity vertex to an odd-parity vertex!
  set E0 := E.filter (fun v => Even (v.1 + v.2))
  set E1 := E.filter (fun v => ¬ Even (v.1 + v.2))
  have hdisj : Disjoint E0 E1 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [E0, E1, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
  have hunion : E0 ∪ E1 = E := by
    ext v; simp only [E0, E1, Finset.mem_union, Finset.mem_filter]; tauto
  have hEq : ∑ v ∈ E0, (nbrs v ∩ E).card = ∑ v ∈ E1, (nbrs v ∩ E).card := by
    have hbij : (E0.biUnion (fun u => (nbrs u ∩ E).image (fun v => (u, v)))).card =
        (E1.biUnion (fun v => (nbrs v ∩ E).image (fun u => (u, v)))).card := by
      congr 1
      ext ⟨u, v⟩
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter, Prod.mk.injEq, E0, E1,
        Finset.mem_filter]
      constructor
      · rintro ⟨u', ⟨huE, huEven⟩, v', ⟨huv, hvE⟩, rfl, rfl⟩
        have hadj := (mem_nbrs_iff_adj u' v').mp huv
        have hvOdd : ¬ Even (v'.1 + v'.2) := by
          unfold Adj at hadj
          rcases huEven with ⟨k, hk⟩
          rintro ⟨m, hm⟩
          rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, ⟨h2, _⟩ | ⟨h2, _⟩⟩ <;> omega
        exact ⟨v', ⟨hvE, hvOdd⟩, u', ⟨(mem_nbrs_iff_adj v' u').mpr (adj_symm hadj), huE⟩, rfl, rfl⟩
      · rintro ⟨v', ⟨hvE, hvOdd⟩, u', ⟨hvu, huE⟩, rfl, rfl⟩
        have hadj := (mem_nbrs_iff_adj v' u').mp hvu
        have huEven : Even (u'.1 + u'.2) := by
          unfold Adj at hadj
          have hodd : (v'.1 + v'.2) % 2 = 1 := by
            by_contra h; apply hvOdd; exact ⟨(v'.1 + v'.2) / 2, by omega⟩
          rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, ⟨h2, _⟩ | ⟨h2, _⟩⟩
          · exact ⟨(u'.1 + u'.2) / 2, by omega⟩
          · exact ⟨(u'.1 + u'.2) / 2, by omega⟩
          · exact ⟨(u'.1 + u'.2) / 2, by omega⟩
          · exact ⟨(u'.1 + u'.2) / 2, by omega⟩
        exact ⟨u', ⟨huE, huEven⟩, v', ⟨(mem_nbrs_iff_adj u' v').mpr (adj_symm hadj), hvE⟩, rfl, rfl⟩
    rw [Finset.card_biUnion, Finset.card_biUnion] at hbij
    · have hl : ∑ u ∈ E0, ((nbrs u ∩ E).image (fun v => (u, v))).card = ∑ u ∈ E0, (nbrs u ∩ E).card :=
        Finset.sum_congr rfl fun u _ => Finset.card_image_of_injective _ (fun a b h => by simpa using h)
      have hr : ∑ v ∈ E1, ((nbrs v ∩ E).image (fun u => (u, v))).card = ∑ v ∈ E1, (nbrs v ∩ E).card :=
        Finset.sum_congr rfl fun v _ => Finset.card_image_of_injective _ (fun a b h => by simpa using h)
      rw [hl, hr] at hbij
      exact hbij
    · intro v1 _ v2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
      exact hne (congrArg Prod.snd h).symm
    · intro u1 _ u2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
      exact hne (congrArg Prod.fst h).symm
  unfold twiceEdges
  rw [show ∑ v ∈ E, (nbrs v ∩ E).card = ∑ v ∈ E0 ∪ E1, (nbrs v ∩ E).card by rw [hunion],
    Finset.sum_union hdisj, hEq]
  exact ⟨_, rfl⟩

/-- Lower bound construction for every `n : ℕ`. -/
lemma exists_cone_set_eq_formula (n : ℕ) :
    ∃ S : Finset (ℤ × ℤ), S.card = n ∧ (blockedCount S : ℤ) = formula n := by
  by_cases hn3 : n < 3
  · interval_cases n
    · refine ⟨∅, by simp, ?_⟩
      have hle := blockedCount_le_formula ∅
      rw [Finset.card_empty] at hle
      have hf : formula 0 = 0 := by unfold formula; norm_num
      omega
    · refine ⟨{(0, 0)}, by simp, ?_⟩
      have hle := blockedCount_le_formula {(0, 0)}
      rw [Finset.card_singleton] at hle
      have hf : formula 1 = 0 := by unfold formula; norm_num
      omega
    · set S : Finset (ℤ × ℤ) := {(0, 0), (1, 0)}
      have hScard : S.card = 2 := by decide
      have hle := blockedCount_le_formula S
      rw [hScard] at hle
      have hge : 1 ≤ blockedCount S := by
        unfold blockedCount
        rw [blockedOrdered_ncard_eq_twiceEdges]
        set E := (enclosed_finite S).toFinset
        have hSE : S ⊆ E := fun v hv => (Set.Finite.mem_toFinset _).mpr (Or.inl hv)
        have htw : twiceEdges S ≤ twiceEdges E := twiceEdges_mono hSE
        have htwS : twiceEdges S = 2 := by
          unfold twiceEdges S
          rw [Finset.sum_pair (by decide)]
          have h1 : (nbrs (0, 0) ∩ {(0, 0), (1, 0)}).card = 1 := by decide
          have h2 : (nbrs (1, 0) ∩ {(0, 0), (1, 0)}).card = 1 := by decide
          omega
        omega
      have hf : formula 2 = 1 := by unfold formula; norm_num
      exact ⟨S, hScard, by omega⟩
  · push Not at hn3
    set A : ℕ := (n + 2) / 3
    set B : ℕ := (n + 1) / 3
    set C : ℕ := n / 3
    set d : ℕ := (n - 3) / 2
    have hABC : A + B + C = n := by omega
    -- Construct the balanced cube box `I_cube` shifted by `-d` in `r`.
    set box := (Finset.range A ×ˢ (Finset.range B ×ˢ Finset.range C)).filter
      (fun t => t.1 + t.2.1 + t.2.2 = d ∨ t.1 + t.2.1 + t.2.2 = d + 1)
    let toVert : ℕ × ℕ × ℕ → ℤ × ℤ := fun t => ofCube ((t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ) - (d : ℤ))
    set I : Finset (ℤ × ℤ) := box.image toVert
    have htoVert_cube : ∀ t ∈ box, toCube (toVert t) = ((t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ) - d) := by
      intro t ht
      simp only [box, Finset.mem_filter] at ht
      apply toCube_ofCube
      dsimp only
      rcases ht.2 with h | h <;> omega
    have htoVert_inj : Set.InjOn toVert box := by
      intro ⟨a1, b1, c1⟩ ht1 ⟨a2, b2, c2⟩ ht2 heq
      have h1 := htoVert_cube (a1, b1, c1) ht1
      have h2 := htoVert_cube (a2, b2, c2) ht2
      rw [heq] at h1
      have h3 := h1.symm.trans h2
      simp only [Prod.mk.injEq] at h3
      rcases h3 with ⟨e1, e2, e3⟩
      congr 1
      · omega
      · congr 1 <;> omega
    have hIcard : (I.card : ℤ) = hVal n := by
      rw [Finset.card_image_of_injOn htoVert_inj]
      have hbox_card : box.card = rankCard A B C d + rankCard A B C (d + 1) := by
        have hsplit : box =
            (Finset.range A ×ˢ (Finset.range B ×ˢ Finset.range C)).filter (fun t => t.1 + t.2.1 + t.2.2 = d) ∪
            (Finset.range A ×ˢ (Finset.range B ×ˢ Finset.range C)).filter (fun t => t.1 + t.2.1 + t.2.2 = d + 1) := by
          ext t; simp only [box, Finset.mem_union, Finset.mem_filter]; tauto
        have hdisj : Disjoint
            ((Finset.range A ×ˢ (Finset.range B ×ˢ Finset.range C)).filter (fun t => t.1 + t.2.1 + t.2.2 = d))
            ((Finset.range A ×ˢ (Finset.range B ×ˢ Finset.range C)).filter (fun t => t.1 + t.2.1 + t.2.2 = d + 1)) := by
          rw [Finset.disjoint_left]; intro t h1 h2
          simp only [Finset.mem_filter] at h1 h2; omega
        rw [hsplit, Finset.card_union_of_disjoint hdisj]; rfl
      rw [hbox_card]
      exact rankCard_mid_sum_balanced hn3
    -- Characterize membership in `I` by cube coordinates.
    have hmemI : ∀ v, v ∈ I ↔
        0 ≤ (toCube v).1 ∧ (toCube v).1 < A ∧
        0 ≤ (toCube v).2.1 ∧ (toCube v).2.1 < B ∧
        -(d : ℤ) ≤ (toCube v).2.2 ∧ (toCube v).2.2 < (C : ℤ) - d := by
      intro v
      constructor
      · intro hv
        rcases Finset.mem_image.mp hv with ⟨t, ht, rfl⟩
        rw [htoVert_cube t ht]
        dsimp only
        simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
        omega
      · intro ⟨h1, h2, h3, h4, h5, h6⟩
        have hs := toCube_sum v
        have h1' : ((toCube v).1.toNat : ℤ) = (toCube v).1 := Int.toNat_of_nonneg h1
        have h3' : ((toCube v).2.1.toNat : ℤ) = (toCube v).2.1 := Int.toNat_of_nonneg h3
        have h5' : (((toCube v).2.2 + d).toNat : ℤ) = (toCube v).2.2 + d := Int.toNat_of_nonneg (by omega)
        refine Finset.mem_image.mpr ⟨((toCube v).1.toNat, (toCube v).2.1.toNat, ((toCube v).2.2 + d).toNat), ?_, ?_⟩
        · simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          split_ifs at hs <;> omega
        · unfold toVert
          have htc : (((toCube v).1.toNat : ℤ), ((toCube v).2.1.toNat : ℤ),
              (((toCube v).2.2 + d).toNat : ℤ) - d) = toCube v := by
            refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (dsimp only; omega)
          rw [htc, ofCube_toCube]
    -- Count the boundary edges leaving `I` by direction `0, 1, 2`.
    have hout_dir : ∀ dir : Fin 3,
        (I.filter (fun v => dirNbr dir v ∉ I)).card =
          match dir with
          | 0 => (d + 2 - A) + (B + C - d - 2)
          | 1 => (d + 2 - B) + (C + A - d - 2)
          | 2 => (d + 2 - C) + (A + B - d - 2) := by
      intro dir
      classical
      -- Split by sum `0` vs sum `1` of `toCube v`.
      have hsplit : (I.filter (fun v => dirNbr dir v ∉ I)).card =
          (box.filter (fun t => t.1 + t.2.1 + t.2.2 = d ∧
            match dir with | 0 => t.1 = A - 1 | 1 => t.2.1 = B - 1 | 2 => t.2.2 = C - 1)).card +
          (box.filter (fun t => t.1 + t.2.1 + t.2.2 = d + 1 ∧
            match dir with | 0 => t.1 = 0 | 1 => t.2.1 = 0 | 2 => t.2.2 = 0)).card := by
        have hdisj : Disjoint
            (box.filter (fun t => t.1 + t.2.1 + t.2.2 = d ∧
              match dir with | 0 => t.1 = A - 1 | 1 => t.2.1 = B - 1 | 2 => t.2.2 = C - 1))
            (box.filter (fun t => t.1 + t.2.1 + t.2.2 = d + 1 ∧
              match dir with | 0 => t.1 = 0 | 1 => t.2.1 = 0 | 2 => t.2.2 = 0)) := by
          rw [Finset.disjoint_left]; intro t h1 h2
          simp only [Finset.mem_filter] at h1 h2; omega
        rw [← Finset.card_union_of_disjoint hdisj]
        apply Finset.card_bij (fun v _ => ((toCube v).1.toNat, (toCube v).2.1.toNat, ((toCube v).2.2 + d).toNat))
        · intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvI, hnotI⟩
          have hI' := (hmemI v).mp hvI
          have hnot' : ¬ (0 ≤ (toCube (dirNbr dir v)).1 ∧ (toCube (dirNbr dir v)).1 < A ∧
              0 ≤ (toCube (dirNbr dir v)).2.1 ∧ (toCube (dirNbr dir v)).2.1 < B ∧
              -(d : ℤ) ≤ (toCube (dirNbr dir v)).2.2 ∧ (toCube (dirNbr dir v)).2.2 < (C : ℤ) - d) :=
            fun h => hnotI ((hmemI _).mpr h)
          rw [toCube_dirNbr] at hnot'
          have hs := toCube_sum v
          have hsum : (toCube v).1 + (toCube v).2.1 + (toCube v).2.2 = 0 ∨
              (toCube v).1 + (toCube v).2.1 + (toCube v).2.2 = 1 := by
            split_ifs at hs <;> omega
          simp only [Finset.mem_union, Finset.mem_filter, box, Finset.mem_product, Finset.mem_range]
          fin_cases dir <;> dsimp only at hnot' ⊢ <;>
            rcases hsum with hs0 | hs1
          · rw [if_pos hs0] at hnot'; dsimp only at hnot'; left; omega
          · rw [if_neg (by omega)] at hnot'; dsimp only at hnot'; right; omega
          · rw [if_pos hs0] at hnot'; dsimp only at hnot'; left; omega
          · rw [if_neg (by omega)] at hnot'; dsimp only at hnot'; right; omega
          · rw [if_pos hs0] at hnot'; dsimp only at hnot'; left; omega
          · rw [if_neg (by omega)] at hnot'; dsimp only at hnot'; right; omega
        · intro v1 hv1 v2 hv2 heq
          have h1 := (hmemI v1).mp (Finset.mem_filter.mp hv1).1
          have h2 := (hmemI v2).mp (Finset.mem_filter.mp hv2).1
          simp only [Prod.mk.injEq] at heq
          apply toCube_injective; exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
        · intro t ht
          have htbox : t ∈ box := by
            simp only [Finset.mem_union, Finset.mem_filter] at ht
            rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
          refine ⟨toVert t, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ htbox, ?_⟩
            intro hinI
            have hcube := htoVert_cube t htbox
            have hI' := (hmemI (dirNbr dir (toVert t))).mp hinI
            rw [toCube_dirNbr, hcube] at hI'
            simp only [Finset.mem_union, Finset.mem_filter, box, Finset.mem_product, Finset.mem_range] at ht
            fin_cases dir <;> dsimp only at ht hI' <;>
              rcases ht with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;>
              split_ifs at hI' <;> dsimp only at hI' <;> omega
          · rw [htoVert_cube t htbox]
            rcases t with ⟨a, b, c⟩
            refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> omega
      rw [hsplit]
      fin_cases dir
      · -- dir = 0: `t.1 = A - 1` (sum `d`) and `t.1 = 0` (sum `d + 1`)
        have c1 : (box.filter (fun t => t.1 + t.2.1 + t.2.2 = d ∧ t.1 = A - 1)).card = d + 2 - A := by
          have hbij : (box.filter (fun t => t.1 + t.2.1 + t.2.2 = d ∧ t.1 = A - 1)).card =
              (Finset.range (d + 2 - A)).card := by
            apply Finset.card_bij (fun t _ => t.2.1)
            · intro t ht
              simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_range] at ht ⊢
              omega
            · intro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 heq
              simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_range] at h1 h2
              rcases h1 with ⟨_, hs1, ha1⟩; rcases h2 with ⟨_, hs2, ha2⟩
              dsimp only at heq hs1 ha1 hs2 ha2
              congr 1; · omega
              · congr 1 <;> omega
            · intro q hq
              simp only [Finset.mem_range] at hq
              refine ⟨(A - 1, q, d + 1 - A - q), ?_, rfl⟩
              simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_range]
              exact ⟨⟨⟨by omega, by omega, by omega⟩, Or.inl (by omega)⟩, by omega, trivial⟩
          rw [hbij, Finset.card_range]
        have c2 : (box.filter (fun t => t.1 + t.2.1 + t.2.2 = d + 1 ∧ t.1 = 0)).card = B + C - d - 2 := by
          have hbij : (box.filter (fun t => t.1 + t.2.1 + t.2.2 = d + 1 ∧ t.1 = 0)).card =
              (Finset.Ico (d + 2 - C) B).card := by
            apply Finset.card_bij (fun t _ => t.2.1)
            · intro t ht
              simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at ht ⊢
              omega
            · intro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 heq
              simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_range] at h1 h2
              rcases h1 with ⟨_, hs1, ha1⟩; rcases h2 with ⟨_, hs2, ha2⟩
              dsimp only at heq hs1 ha1 hs2 ha2
              congr 1; · omega
              · congr 1 <;> omega
            · intro q hq
              simp only [Finset.mem_Ico] at hq
              refine ⟨(0, q, d + 1 - q), ?_, rfl⟩
              simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_range]
              exact ⟨⟨⟨by omega, by omega, by omega⟩, Or.inr (by omega)⟩, by omega, trivial⟩
          rw [hbij, Nat.card_Ico]; omega
        dsimp only; convert congrArg₂ (· + ·) c1 c2
      · -- dir = 1
        have c1 : (box.filter (fun t => t.1 + t.2.1 + t.2.2 = d ∧ t.2.1 = B - 1)).card = d + 2 - B := by
          have hbij : (box.filter (fun t => t.1 + t.2.1 + t.2.2 = d ∧ t.2.1 = B - 1)).card =
              (Finset.range (d + 2 - B)).card := by
            apply Finset.card_bij (fun t _ => t.1)
            · intro t ht
              simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_range] at ht ⊢
              omega
            · intro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 heq
              simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_range] at h1 h2
              rcases h1 with ⟨_, hs1, hb1⟩; rcases h2 with ⟨_, hs2, hb2⟩
              dsimp only at heq hs1 hb1 hs2 hb2
              have ha : a1 = a2 := heq
              have hb : b1 = b2 := by omega
              have hc : c1 = c2 := by omega
              subst ha hb hc; rfl
            · intro p hp
              simp only [Finset.mem_range] at hp
              refine ⟨(p, B - 1, d + 1 - B - p), ?_, rfl⟩
              simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_range]
              exact ⟨⟨⟨by omega, by omega, by omega⟩, Or.inl (by omega)⟩, by omega, trivial⟩
          rw [hbij, Finset.card_range]
        have c2 : (box.filter (fun t => t.1 + t.2.1 + t.2.2 = d + 1 ∧ t.2.1 = 0)).card = C + A - d - 2 := by
          have hbij : (box.filter (fun t => t.1 + t.2.1 + t.2.2 = d + 1 ∧ t.2.1 = 0)).card =
              (Finset.Ico (d + 2 - C) A).card := by
            apply Finset.card_bij (fun t _ => t.1)
            · intro t ht
              simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at ht ⊢
              omega
            · intro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 heq
              simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_range] at h1 h2
              rcases h1 with ⟨_, hs1, hb1⟩; rcases h2 with ⟨_, hs2, hb2⟩
              dsimp only at heq hs1 hb1 hs2 hb2
              have ha : a1 = a2 := heq
              have hb : b1 = b2 := by omega
              have hc : c1 = c2 := by omega
              subst ha hb hc; rfl
            · intro p hp
              simp only [Finset.mem_Ico] at hp
              refine ⟨(p, 0, d + 1 - p), ?_, rfl⟩
              simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_range]
              exact ⟨⟨⟨by omega, by omega, by omega⟩, Or.inr (by omega)⟩, by omega, trivial⟩
          rw [hbij, Nat.card_Ico]; omega
        dsimp only; convert congrArg₂ (· + ·) c1 c2
      · -- dir = 2
        have c1 : (box.filter (fun t => t.1 + t.2.1 + t.2.2 = d ∧ t.2.2 = C - 1)).card = d + 2 - C := by
          have hbij : (box.filter (fun t => t.1 + t.2.1 + t.2.2 = d ∧ t.2.2 = C - 1)).card =
              (Finset.range (d + 2 - C)).card := by
            apply Finset.card_bij (fun t _ => t.1)
            · intro t ht
              simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_range] at ht ⊢
              omega
            · intro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 heq
              simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_range] at h1 h2
              rcases h1 with ⟨_, hs1, hc1⟩; rcases h2 with ⟨_, hs2, hc2⟩
              dsimp only at heq hs1 hc1 hs2 hc2
              have ha : a1 = a2 := heq
              have hb : b1 = b2 := by omega
              have hc : c1 = c2 := by omega
              subst ha hb hc; rfl
            · intro p hp
              simp only [Finset.mem_range] at hp
              refine ⟨(p, d + 1 - C - p, C - 1), ?_, rfl⟩
              simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_range]
              exact ⟨⟨⟨by omega, by omega, by omega⟩, Or.inl (by omega)⟩, by omega, trivial⟩
          rw [hbij, Finset.card_range]
        have c2 : (box.filter (fun t => t.1 + t.2.1 + t.2.2 = d + 1 ∧ t.2.2 = 0)).card = A + B - d - 2 := by
          have hbij : (box.filter (fun t => t.1 + t.2.1 + t.2.2 = d + 1 ∧ t.2.2 = 0)).card =
              (Finset.Ico (d + 2 - B) A).card := by
            apply Finset.card_bij (fun t _ => t.1)
            · intro t ht
              simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at ht ⊢
              omega
            · intro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 heq
              simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_range] at h1 h2
              rcases h1 with ⟨_, hs1, hc1⟩; rcases h2 with ⟨_, hs2, hc2⟩
              dsimp only at heq hs1 hc1 hs2 hc2
              have ha : a1 = a2 := heq
              have hb : b1 = b2 := by omega
              have hc : c1 = c2 := by omega
              subst ha hb hc; rfl
            · intro p hp
              simp only [Finset.mem_Ico] at hp
              refine ⟨(p, d + 1 - p, 0), ?_, rfl⟩
              simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_range]
              exact ⟨⟨⟨by omega, by omega, by omega⟩, Or.inr (by omega)⟩, by omega, trivial⟩
          rw [hbij, Nat.card_Ico]; omega
        dsimp only; convert congrArg₂ (· + ·) c1 c2
    -- Total outgoing edges from `I` equals `n`.
    have hout_sum : ∑ v ∈ I, (nbrs v \ I).card = n := by
      have hper : ∀ v ∈ I, (nbrs v \ I).card =
          (if dirNbr 0 v ∉ I then 1 else 0) +
          (if dirNbr 1 v ∉ I then 1 else 0) +
          (if dirNbr 2 v ∉ I then 1 else 0) := by
        intro v _
        have hbij : (Finset.univ.filter (fun dir : Fin 3 => dirNbr dir v ∉ I)).card = (nbrs v \ I).card := by
          apply Finset.card_bij (fun dir _ => dirNbr dir v)
          · intro dir hd
            exact Finset.mem_sdiff.mpr ⟨dirNbr_mem_nbrs dir v, (Finset.mem_filter.mp hd).2⟩
          · intro d1 _ d2 _ heq; exact dirNbr_injective_dir v heq
          · intro x hx
            rcases Finset.mem_sdiff.mp hx with ⟨hx1, hx2⟩
            rw [nbrs_eq_dirNbr] at hx1; simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
            rcases hx1 with rfl | rfl | rfl
            · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩, rfl⟩
            · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩, rfl⟩
            · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩, rfl⟩
        rw [← hbij, Finset.card_filter, Fin.sum_univ_three]
      rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [← Finset.card_filter]
      rw [hout_dir 0, hout_dir 1, hout_dir 2]
      dsimp only
      omega
    -- Outer vertex boundary of `I` has size ≤ `n`.
    set Bout := (I.biUnion nbrs) \ I
    have hBout_card : Bout.card ≤ n := by
      calc Bout.card = (I.biUnion (fun v => nbrs v \ I)).card := by
            congr 1; ext w
            simp only [Bout, Finset.mem_sdiff, Finset.mem_biUnion]; tauto
        _ ≤ ∑ v ∈ I, (nbrs v \ I).card := Finset.card_biUnion_le
        _ = n := hout_sum
    -- Set `E = I ∪ Bout` and pad `Bout` to size `n`.
    set E := I ∪ Bout
    have hBsub : innerBdry E ⊆ Bout := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvE, w, hw_nbr, hw_notE⟩
      rcases Finset.mem_union.mp hvE with hvI | hvB
      · exfalso
        apply hw_notE
        by_cases hwI : w ∈ I
        · exact Finset.mem_union_left _ hwI
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v, hvI, hw_nbr⟩, hwI⟩)
      · exact hvB
    obtain ⟨S, hBoutS, hScard⟩ := exists_superset_card Bout n hBout_card
    have hE_enc : E ⊆ (enclosed_finite S).toFinset := by
      intro v hv
      exact (Set.Finite.mem_toFinset _).mpr (enclosed_of_innerBdry_subset' (hBsub.trans hBoutS) hv)
    -- Lower bound `twiceEdges E ≥ 3 * I.card + n`.
    have htwE : 3 * I.card + n ≤ twiceEdges E := by
      unfold twiceEdges
      have hdisj : Disjoint I Bout := disjoint_sdiff_self_right
      rw [Finset.sum_union hdisj]
      have h1 : ∑ v ∈ I, (nbrs v ∩ E).card = 3 * I.card := by
        have hper : ∀ v ∈ I, (nbrs v ∩ E).card = 3 := by
          intro v hv
          have hsub : nbrs v ⊆ E := by
            intro w hw
            by_cases hwI : w ∈ I
            · exact Finset.mem_union_left _ hwI
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v, hv, hw⟩, hwI⟩)
          rw [Finset.inter_eq_left.mpr hsub, card_nbrs]
        rw [Finset.sum_congr rfl hper]; simp [mul_comm]
      have h2 : n ≤ ∑ w ∈ Bout, (nbrs w ∩ E).card := by
        have h3 : ∑ w ∈ Bout, (nbrs w ∩ I).card = ∑ v ∈ I, (nbrs v \ I).card := by
          have hbij : (Bout.biUnion (fun w => (nbrs w ∩ I).image (fun v => (v, w)))).card =
              (I.biUnion (fun v => (nbrs v \ I).image (fun w => (v, w)))).card := by
            congr 1; ext ⟨v, w⟩
            simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter, Finset.mem_sdiff,
              Prod.mk.injEq, Bout]
            constructor
            · rintro ⟨w', ⟨_, hw'I⟩, v', ⟨hwv, hv'I⟩, rfl, rfl⟩
              exact ⟨v', hv'I, w', ⟨(mem_nbrs_iff_adj v' w').mpr (adj_symm ((mem_nbrs_iff_adj w' v').mp hwv)), hw'I⟩, rfl, rfl⟩
            · rintro ⟨v', hv'I, w', ⟨hvw, hw'I⟩, rfl, rfl⟩
              exact ⟨w', ⟨⟨v', hv'I, hvw⟩, hw'I⟩, v', ⟨(mem_nbrs_iff_adj w' v').mpr (adj_symm ((mem_nbrs_iff_adj v' w').mp hvw)), hv'I⟩, rfl, rfl⟩
          rw [Finset.card_biUnion, Finset.card_biUnion] at hbij
          · have hl : ∑ w ∈ Bout, ((nbrs w ∩ I).image (fun v => (v, w))).card = ∑ w ∈ Bout, (nbrs w ∩ I).card :=
              Finset.sum_congr rfl fun w _ => Finset.card_image_of_injective _ (fun a b h => by simpa using h)
            have hr : ∑ v ∈ I, ((nbrs v \ I).image (fun w => (v, w))).card = ∑ v ∈ I, (nbrs v \ I).card :=
              Finset.sum_congr rfl fun v _ => Finset.card_image_of_injective _ (fun a b h => by simpa using h)
            rw [hl, hr] at hbij
            exact hbij
          · intro v1 _ v2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
            simp only [Finset.mem_image] at h1 h2
            rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
            exact hne (congrArg Prod.fst h).symm
          · intro w1 _ w2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
            simp only [Finset.mem_image] at h1 h2
            rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
            exact hne (congrArg Prod.snd h).symm
        calc n = ∑ v ∈ I, (nbrs v \ I).card := hout_sum.symm
          _ = ∑ w ∈ Bout, (nbrs w ∩ I).card := h3.symm
          _ ≤ ∑ w ∈ Bout, (nbrs w ∩ E).card :=
              Finset.sum_le_sum fun w _ => Finset.card_le_card (Finset.inter_subset_inter_left Finset.subset_union_left)
      omega
    have hge : formula n ≤ (blockedCount S : ℤ) := by
      unfold blockedCount
      rw [blockedOrdered_ncard_eq_twiceEdges]
      have hmono := twiceEdges_mono hE_enc
      have hev := twiceEdges_even (enclosed_finite S).toFinset
      have h2f := two_mul_formula_eq (by omega : 2 ≤ n)
      rcases hev with ⟨m, hm⟩
      have hdiv : twiceEdges (enclosed_finite S).toFinset / 2 = m := by omega
      rw [hdiv]
      have htwZ : 3 * (I.card : ℤ) + (n : ℤ) ≤ 2 * (m : ℤ) := by
        exact_mod_cast (by omega : 3 * I.card + n ≤ 2 * m)
      rw [hIcard] at htwZ
      linarith
    have hle := blockedCount_le_formula S
    rw [hScard] at hle
    exact ⟨S, hScard, le_antisymm hle hge⟩

end OMA.P389539

open OMA.S_oeis_a389539 OMA.P389539 in
theorem OMA.solution : type_of% @OMA.S_oeis_a389539.main := by
  intro n
  set F : ℕ := (formula n).toNat
  have hF : (F : ℤ) = formula n := Int.toNat_of_nonneg (formula_nonneg n)
  have ha_eq : a n = F := by
    unfold a
    apply le_antisymm
    · apply csSup_le
      · obtain ⟨S, hScard, hSval⟩ := exists_cone_set_eq_formula n
        exact ⟨blockedCount S, S, hScard, rfl⟩
      · rintro k ⟨S, rfl, rfl⟩
        have hle := blockedCount_le_formula S
        omega
    · apply le_csSup
      · refine ⟨F, ?_⟩
        rintro k ⟨S, rfl, rfl⟩
        have hle := blockedCount_le_formula S
        omega
      · obtain ⟨S, hScard, hSval⟩ := exists_cone_set_eq_formula n
        exact ⟨S, hScard, by omega⟩
  rw [ha_eq, hF]
  rfl
