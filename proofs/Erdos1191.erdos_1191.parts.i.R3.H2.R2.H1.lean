import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R3_H2_R2
import Mathlib

-- Problem: Erdős Problem 1191 (i), reduction step R3.H2.R2.H1
-- Credit: @heilcheng
--
-- Proof outline. Put h = 2^(4n), W = S ∩ (2^(5n), 2^(6n)], and for r < n let m r be the
-- number of marks of W in the band [2^(5n+r), 2^(5n+r+1)) and P r the number of short
-- pairs whose lower mark is in that band.
--   * All short pairs have distinct differences below h, so the P r sum to at most h.
--   * Splitting a band into 2^(n+r) cells of length h and applying Cauchy-Schwarz gives
--     (m r)^2 ≤ 2^(n+r) * (m r + 2 * P r).
--   * Summing the lower bounds on the prefix counts at the even exponents 2l,
--     3n - n/4 ≤ l ≤ 3n, with weights 2^(-l), bounds a weighted sum of the m r from below.
--   * Cauchy-Schwarz, applied separately to the capped and the uncapped bands, turns this
--     into n * h ≤ 16 * a * M.

namespace OMA.E1191R3H2R2H1
open Finset

lemma q12 {S : Finset ℕ} (hS : IsSidon (S : Set ℕ))
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ ∈ S) (hb₁ : b₁ ∈ S) (ha₂ : a₂ ∈ S) (hb₂ : b₂ ∈ S)
    (h₁ : a₁ < b₁) (q20 : b₁ + a₂ = b₂ + a₁) : a₁ = a₂ ∧ b₁ = b₂ := by
  rcases hS b₁ (mem_coe.2 hb₁) b₂ (mem_coe.2 hb₂) a₂ (mem_coe.2 ha₂)
    a₁ (mem_coe.2 ha₁) q20 with ⟨hb, ha⟩ | ⟨hba, _⟩
  · exact ⟨ha.symm, hb⟩
  · omega

/-- Short pairs of a Sidon set have distinct differences. -/
lemma q2 {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) (h : ℕ) (Q : Finset (ℕ × ℕ))
    (hQ : ∀ p ∈ Q, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 ∧ p.2 < p.1 + h) : Q.card ≤ h := by
  have hc : Q.card ≤ (range h).card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.2 - p.1)
    · intro p hp
      have := hQ p hp
      simp only [coe_range, Set.mem_Iio]
      omega
    · intro p hp q hq hpq
      have h1 := hQ p hp
      have h2 := hQ q hq
      simp only at hpq
      have := q12 hS h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 (by omega)
      exact Prod.ext this.1 this.2
  simpa using hc

/-- Size bound for the part of a Sidon set below `X`. -/
lemma q11 {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) (X : ℕ) :
    (S.filter (· ≤ X)).card * (S.filter (· ≤ X)).card ≤
      2 * (X + 1) + 2 * (S.filter (· ≤ X)).card := by
  set F := S.filter (· ≤ X) with hF
  set Q := (F ×ˢ F).filter (fun p : ℕ × ℕ => p.1 < p.2) with hQ
  have hQle : Q.card ≤ X + 1 := by
    apply q2 hS
    intro p hp
    simp only [hQ, hF, mem_filter, mem_product] at hp
    refine ⟨hp.1.1.1, hp.1.2.1, hp.2, ?_⟩
    omega
  have q15 : F ×ˢ F ⊆ (F.image (fun x => (x, x))) ∪ Q ∪ Q.image Prod.swap := by
    intro p hp
    simp only [mem_product] at hp
    simp only [mem_union, mem_image, hQ, mem_filter, mem_product]
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact Or.inl (Or.inr ⟨hp, hlt⟩)
    · exact Or.inl (Or.inl ⟨p.1, hp.1, Prod.ext rfl heq⟩)
    · exact Or.inr ⟨(p.2, p.1), ⟨⟨hp.2, hp.1⟩, hgt⟩, rfl⟩
  have q13 := card_le_card q15
  rw [card_product] at q13
  have h1 := card_union_le ((F.image (fun x => (x, x))) ∪ Q) (Q.image Prod.swap)
  have h2 := card_union_le (F.image (fun x => (x, x))) Q
  have h3 : (F.image (fun x => (x, x))).card ≤ F.card := card_image_le
  have h4 : (Q.image Prod.swap).card ≤ Q.card := card_image_le
  omega

lemma q4 {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) (l : ℕ) :
    (S.filter (· ≤ 2 ^ l * 2 ^ l)).card ≤ 3 * 2 ^ l := by
  have h := q11 hS (2 ^ l * 2 ^ l)
  set c := (S.filter (· ≤ 2 ^ l * 2 ^ l)).card
  have hy : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  by_contra hcon
  rw [not_le] at hcon
  nlinarith [Nat.mul_le_mul_right c hcon.le, Nat.mul_le_mul_left (3 * 2 ^ l) hcon.le]

/-- Cauchy-Schwarz for collisions of a map into a finite set. -/
lemma q14 {B : Finset ℕ} (f : ℕ → ℕ) (T : Finset ℕ) (hf : ∀ x ∈ B, f x ∈ T) :
    B.card ^ 2 ≤ T.card * ((B ×ˢ B).filter (fun p : ℕ × ℕ => f p.1 = f p.2)).card := by
  have h1 : B.card = ∑ t ∈ T, (B.filter (fun x => f x = t)).card :=
    card_eq_sum_card_fiberwise hf
  have h2 : ((B ×ˢ B).filter (fun p : ℕ × ℕ => f p.1 = f p.2)).card =
      ∑ t ∈ T, (B.filter (fun x => f x = t)).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => f p.1) (t := T)]
    · apply sum_congr rfl
      intro t _
      rw [sq, ← card_product]
      congr 1
      ext ⟨x, y⟩
      simp only [mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hxt⟩
        exact ⟨⟨hx, hxt⟩, ⟨hy, by rw [← hxy]; exact hxt⟩⟩
      · rintro ⟨⟨hx, hxt⟩, ⟨hy, hyt⟩⟩
        exact ⟨⟨⟨hx, hy⟩, by rw [hxt, hyt]⟩, hxt⟩
    · intro p hp
      have hp' := mem_filter.1 (mem_coe.1 hp)
      exact hf _ (mem_product.1 hp'.1).1
  rw [h1, h2]
  exact sq_sum_le_card_mul_sum_sq

/-- Collisions are the diagonal plus twice the increasing collisions. -/
lemma q5 (B : Finset ℕ) (f : ℕ → ℕ) :
    ((B ×ˢ B).filter (fun p : ℕ × ℕ => f p.1 = f p.2)).card ≤
      B.card + 2 * ((B ×ˢ B).filter (fun p : ℕ × ℕ => f p.1 = f p.2 ∧ p.1 < p.2)).card := by
  set Q := (B ×ˢ B).filter (fun p : ℕ × ℕ => f p.1 = f p.2 ∧ p.1 < p.2) with hQ
  have q15 : (B ×ˢ B).filter (fun p : ℕ × ℕ => f p.1 = f p.2) ⊆
      (B.image (fun x => (x, x))) ∪ Q ∪ Q.image Prod.swap := by
    intro p hp
    simp only [mem_filter, mem_product] at hp
    simp only [mem_union, mem_image, hQ, mem_filter, mem_product]
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact Or.inl (Or.inr ⟨hp.1, hp.2, hlt⟩)
    · exact Or.inl (Or.inl ⟨p.1, hp.1.1, Prod.ext rfl heq⟩)
    · exact Or.inr ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm, hgt⟩, rfl⟩
  have q13 := card_le_card q15
  have h1 := card_union_le ((B.image (fun x => (x, x))) ∪ Q) (Q.image Prod.swap)
  have h2 := card_union_le (B.image (fun x => (x, x))) Q
  have h3 : (B.image (fun x => (x, x))).card ≤ B.card := card_image_le
  have h4 : (Q.image Prod.swap).card ≤ Q.card := card_image_le
  omega

lemma q3 {n r r' x : ℕ} (h1 : 2 ^ (5 * n + r) ≤ x) (h2 : x < 2 ^ (5 * n + r + 1))
    (h3 : 2 ^ (5 * n + r') ≤ x) (h4 : x < 2 ^ (5 * n + r' + 1)) : r = r' := by
  rcases lt_trichotomy r r' with hlt | heq | hgt
  · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 5 * n + r + 1 ≤ 5 * n + r' by omega)
    omega
  · exact heq
  · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 5 * n + r' + 1 ≤ 5 * n + r by omega)
    omega

/-- Filters indexed by `r` that are pairwise exclusive have total size at most the whole. -/
lemma q1 {α : Type} (T : Finset α) (n : ℕ) (b : ℕ → α → Prop)
    [∀ r, DecidablePred (b r)] (huniq : ∀ x r r', b r x → b r' x → r = r') :
    ∑ r ∈ range n, (T.filter (b r)).card ≤ T.card := by
  simp_rw [card_filter]
  rw [sum_comm]
  calc ∑ x ∈ T, ∑ r ∈ range n, (if b r x then 1 else 0)
      ≤ ∑ x ∈ T, 1 := by
        apply sum_le_sum
        intro x _
        rw [← card_filter]
        apply card_le_one.2
        intro r hr r' hr'
        simp only [mem_filter] at hr hr'
        exact huniq x r r' hr.2 hr'.2
    _ = T.card := by simp

/-- The early window. -/
def W (S : Finset ℕ) (n : ℕ) : Finset ℕ := S.filter (fun a => 2 ^ (5 * n) < a ∧ a ≤ 2 ^ (6 * n))

/-- The marks of the window in band `r`. -/
def B (S : Finset ℕ) (n r : ℕ) : Finset ℕ :=
  (W S n).filter (fun x => 2 ^ (5 * n + r) ≤ x ∧ x < 2 ^ (5 * n + r + 1))

/-- The short pairs whose lower mark is in band `r`. -/
def Pr (S : Finset ℕ) (n r : ℕ) : Finset (ℕ × ℕ) :=
  (W S n ×ˢ W S n).filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 < p.1 + 2 ^ (4 * n) ∧
    2 ^ (5 * n + r) ≤ p.1 ∧ p.1 < 2 ^ (5 * n + r + 1))

lemma q16 {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) (n : ℕ) :
    ∑ r ∈ range n, (Pr S n r).card ≤ 2 ^ (4 * n) := by
  set T := (W S n ×ˢ W S n).filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 < p.1 + 2 ^ (4 * n)) with hT
  have hrw : ∀ r, Pr S n r = T.filter (fun p : ℕ × ℕ =>
      2 ^ (5 * n + r) ≤ p.1 ∧ p.1 < 2 ^ (5 * n + r + 1)) := by
    intro r
    ext p
    simp only [Pr, hT, mem_filter]
    tauto
  simp_rw [hrw]
  refine le_trans (q1 T n _ ?_) (q2 hS _ T ?_)
  · intro x r r' h1 h2
    exact q3 h1.1 h1.2 h2.1 h2.2
  · intro p hp
    simp only [hT, W, mem_filter, mem_product] at hp
    exact ⟨hp.1.1.1, hp.1.2.1, hp.2.1, hp.2.2⟩

lemma q17 (S : Finset ℕ) (n : ℕ) :
    ∑ r ∈ range n, (B S n r).card ≤ (W S n).card := by
  refine q1 (W S n) n _ ?_
  intro x r r' h1 h2
  exact q3 h1.1 h1.2 h2.1 h2.2

lemma q10 (S : Finset ℕ) (n r : ℕ) :
    (B S n r).card ^ 2 ≤ 2 ^ (n + r) * ((B S n r).card + 2 * (Pr S n r).card) := by
  have q18 : 0 < 2 ^ (4 * n) := by positivity
  have e1 : 2 ^ (n + r) * 2 ^ (4 * n) = 2 ^ (5 * n + r) := by
    rw [← pow_add]; congr 1; omega
  have e2 : 2 ^ (n + r + 1) * 2 ^ (4 * n) = 2 ^ (5 * n + r + 1) := by
    rw [← pow_add]; congr 1; omega
  have hf : ∀ x ∈ B S n r, x / 2 ^ (4 * n) ∈ Ico (2 ^ (n + r)) (2 ^ (n + r + 1)) := by
    intro x hx
    simp only [B, mem_filter] at hx
    rw [mem_Ico]
    refine ⟨(Nat.le_div_iff_mul_le q18).2 (by rw [e1]; exact hx.2.1),
      (Nat.div_lt_iff_lt_mul q18).2 (by rw [e2]; exact hx.2.2)⟩
  have h1 := q14 (B := B S n r) (fun x => x / 2 ^ (4 * n)) _ hf
  have hT : (Ico (2 ^ (n + r)) (2 ^ (n + r + 1))).card = 2 ^ (n + r) := by
    rw [Nat.card_Ico, pow_succ]; omega
  rw [hT] at h1
  have h2 := q5 (B S n r) (fun x => x / 2 ^ (4 * n))
  have h3 : ((B S n r ×ˢ B S n r).filter (fun p : ℕ × ℕ =>
      p.1 / 2 ^ (4 * n) = p.2 / 2 ^ (4 * n) ∧ p.1 < p.2)).card ≤ (Pr S n r).card := by
    apply card_le_card
    intro p hp
    simp only [B, mem_filter, mem_product] at hp
    simp only [Pr, mem_filter, mem_product]
    obtain ⟨⟨⟨hp1, hb1⟩, ⟨hp2, _⟩⟩, heq, hlt⟩ := hp
    refine ⟨⟨hp1, hp2⟩, hlt, ?_, hb1.1, hb1.2⟩
    have d1 := Nat.div_add_mod p.1 (2 ^ (4 * n))
    have d2 := Nat.div_add_mod p.2 (2 ^ (4 * n))
    have d3 := Nat.mod_lt p.2 q18
    rw [heq] at d1
    omega
  calc (B S n r).card ^ 2
      ≤ 2 ^ (n + r) * ((B S n r ×ˢ B S n r).filter (fun p : ℕ × ℕ =>
          p.1 / 2 ^ (4 * n) = p.2 / 2 ^ (4 * n))).card := h1
    _ ≤ 2 ^ (n + r) * ((B S n r).card + 2 * (Pr S n r).card) := by
        apply Nat.mul_le_mul_left
        omega

lemma q8 (S : Finset ℕ) (n l : ℕ) (hl : 2 * l ≤ 6 * n) :
    (S.filter (· ≤ 2 ^ (2 * l))).card ≤ (S.filter (· ≤ 2 ^ (5 * n))).card + 1 +
      ∑ r ∈ range n, (if 5 * n + r ≤ 2 * l then (B S n r).card else 0) := by
  have q15 : S.filter (· ≤ 2 ^ (2 * l)) ⊆ (S.filter (· ≤ 2 ^ (5 * n)) ∪ {2 ^ (6 * n)}) ∪
      (range n).biUnion (fun r => if 5 * n + r ≤ 2 * l then B S n r else ∅) := by
    intro x hx
    obtain ⟨hxS, hxl⟩ := mem_filter.1 hx
    by_cases h1 : x ≤ 2 ^ (5 * n)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hxS, h1⟩))
    by_cases h2 : x = 2 ^ (6 * n)
    · exact mem_union_left _ (mem_union_right _ (mem_singleton.2 h2))
    apply mem_union_right
    have h6 : 2 ^ (2 * l) ≤ 2 ^ (6 * n) := Nat.pow_le_pow_right (by norm_num) hl
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact h1 (Nat.zero_le _)
    have hlo := Nat.pow_log_le_self 2 hx0
    have q23 : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
    have a1 : 5 * n < Nat.log 2 x + 1 :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (lt_trans (not_le.1 h1) q23)
    have a2 : Nat.log 2 x < 6 * n :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1
        (lt_of_le_of_lt hlo (lt_of_le_of_ne (hxl.trans h6) h2))
    have a3 : Nat.log 2 x ≤ 2 * l :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (hlo.trans hxl)
    rw [mem_biUnion]
    refine ⟨Nat.log 2 x - 5 * n, mem_range.2 (by omega), ?_⟩
    have e : 5 * n + (Nat.log 2 x - 5 * n) = Nat.log 2 x := by omega
    rw [if_pos (by omega)]
    simp only [B, W, mem_filter]
    rw [e]
    exact ⟨⟨hxS, not_le.1 h1, hxl.trans h6⟩, hlo, q23⟩
  have h1 := card_le_card q15
  have h2 := card_union_le (S.filter (· ≤ 2 ^ (5 * n)) ∪ {2 ^ (6 * n)})
    ((range n).biUnion (fun r => if 5 * n + r ≤ 2 * l then B S n r else ∅))
  have h3 := card_union_le (S.filter (· ≤ 2 ^ (5 * n))) {2 ^ (6 * n)}
  rw [card_singleton] at h3
  have h4 : ((range n).biUnion
      (fun r => if 5 * n + r ≤ 2 * l then B S n r else ∅)).card ≤
      ∑ r ∈ range n, (if 5 * n + r ≤ 2 * l then B S n r else ∅).card :=
    card_biUnion_le
  have h5 : ∑ r ∈ range n, (if 5 * n + r ≤ 2 * l then B S n r else ∅).card =
      ∑ r ∈ range n, (if 5 * n + r ≤ 2 * l then (B S n r).card else 0) := by
    apply sum_congr rfl
    intro r _
    split_ifs <;> simp
  omega

lemma q24 (A C E : ℕ) :
    ∑ l ∈ Icc A C, (if E ≤ l then (1 / 2 : ℝ) ^ l else 0) ≤ 2 * (1 / 2 : ℝ) ^ E := by
  rw [← sum_filter]
  calc ∑ l ∈ (Icc A C).filter (fun l => E ≤ l), (1 / 2 : ℝ) ^ l
      ≤ ∑ l ∈ Ico E (E + (C + 1)), (1 / 2 : ℝ) ^ l := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro l hl
          simp only [mem_filter, mem_Icc] at hl
          rw [mem_Ico]
          omega
        · intro l _ _
          positivity
    _ = ∑ k ∈ range (C + 1), (1 / 2 : ℝ) ^ (E + k) := by
        rw [sum_Ico_eq_sum_range]
        simp
    _ = (1 / 2 : ℝ) ^ E * ∑ k ∈ range (C + 1), (1 / 2 : ℝ) ^ k := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        rw [pow_add]
    _ ≤ (1 / 2 : ℝ) ^ E * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = 2 * (1 / 2 : ℝ) ^ E := mul_comm _ _

lemma q0 (k : ℕ) : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by
  rw [← mul_pow]; norm_num

lemma q9 (s : Finset ℕ) (u v : ℕ → ℝ) (N : ℝ) (q13 : (s.card : ℝ) ≤ N)
    (huv : ∀ r ∈ s, u r ^ 2 ≤ v r) (hv : ∀ r ∈ s, 0 ≤ v r) :
    (∑ r ∈ s, u r) ^ 2 ≤ N * ∑ r ∈ s, v r :=
  calc (∑ r ∈ s, u r) ^ 2 ≤ s.card * ∑ r ∈ s, u r ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ s.card * ∑ r ∈ s, v r :=
        mul_le_mul_of_nonneg_left (sum_le_sum huv) (by positivity)
    _ ≤ N * ∑ r ∈ s, v r := mul_le_mul_of_nonneg_right q13 (sum_nonneg hv)

/-- The weighted band counts are controlled by the capped pair mass. -/
lemma q6 {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) (n : ℕ) :
    (∑ r ∈ range n, ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2)) ^ 2 ≤
      (4 * n * (∑ r ∈ range n, ((B S n r).card : ℝ)) +
        4 * ((∑ r ∈ range n, min (2 ^ (4 * n)) (n * (Pr S n r).card) : ℕ) : ℝ)) *
        (1 / 2 : ℝ) ^ (4 * n) := by
  have hε : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (4 * n) := by positivity
  have hεh := q0 (4 * n)
  have hu : ∀ r, (((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2)) ^ 2 ≤
      (((B S n r).card : ℝ) + 2 * (Pr S n r).card) * (1 / 2 : ℝ) ^ (4 * n) := by
    intro r
    have hER : ((B S n r).card : ℝ) ^ 2 ≤
        2 ^ (n + r) * (((B S n r).card : ℝ) + 2 * (Pr S n r).card) := by
      exact_mod_cast q10 S n r
    have hw : ((1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2)) ^ 2 ≤ (1 / 2 : ℝ) ^ (5 * n + r) := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have e : (1 / 2 : ℝ) ^ (5 * n + r) = (1 / 2 : ℝ) ^ (4 * n) * (1 / 2 : ℝ) ^ (n + r) := by
      rw [← pow_add]; congr 1; omega
    have hh := q0 (n + r)
    calc (((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2)) ^ 2
        = ((B S n r).card : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2)) ^ 2 := by ring
      _ ≤ ((B S n r).card : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (5 * n + r) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ (2 ^ (n + r) * (((B S n r).card : ℝ) + 2 * (Pr S n r).card)) *
            (1 / 2 : ℝ) ^ (5 * n + r) := mul_le_mul_of_nonneg_right hER (by positivity)
      _ = (((B S n r).card : ℝ) + 2 * (Pr S n r).card) * (1 / 2 : ℝ) ^ (4 * n) *
            ((1 / 2 : ℝ) ^ (n + r) * 2 ^ (n + r)) := by rw [e]; ring
      _ = (((B S n r).card : ℝ) + 2 * (Pr S n r).card) * (1 / 2 : ℝ) ^ (4 * n) := by
          rw [hh, mul_one]
  have hPsum : (∑ r ∈ range n, ((Pr S n r).card : ℝ)) ≤ 2 ^ (4 * n) := by
    exact_mod_cast q16 hS n
  set K := (range n).filter (fun r => 2 ^ (4 * n) < n * (Pr S n r).card) with hK
  set Kc := (range n).filter (fun r => ¬ 2 ^ (4 * n) < n * (Pr S n r).card) with hKc
  set Sm := ∑ r ∈ range n, ((B S n r).card : ℝ) with q25
  have q21 : 0 ≤ Sm := sum_nonneg (fun r _ => by positivity)
  have hMnat : ∑ r ∈ range n, min (2 ^ (4 * n)) (n * (Pr S n r).card) =
      K.card * 2 ^ (4 * n) + ∑ r ∈ Kc, n * (Pr S n r).card := by
    rw [← sum_filter_add_sum_filter_not (range n)
      (fun r => 2 ^ (4 * n) < n * (Pr S n r).card)]
    congr 1
    · rw [sum_congr rfl (fun r hr => min_eq_left (le_of_lt (mem_filter.1 hr).2))]
      rw [sum_const, smul_eq_mul]
    · exact sum_congr rfl (fun r hr => min_eq_right (not_lt.1 (mem_filter.1 hr).2))
  have hM : ((∑ r ∈ range n, min (2 ^ (4 * n)) (n * (Pr S n r).card) : ℕ) : ℝ) =
      (K.card : ℝ) * 2 ^ (4 * n) + ∑ r ∈ Kc, (n : ℝ) * (Pr S n r).card := by
    rw [hMnat]; push_cast; ring
  rw [hM]
  have hKcard : (K.card : ℝ) ≤ n := by
    have := card_filter_le (range n) (fun r => 2 ^ (4 * n) < n * (Pr S n r).card)
    rw [card_range] at this
    exact_mod_cast this
  have hKccard : (Kc.card : ℝ) ≤ n := by
    have := card_filter_le (range n)
      (fun r => ¬ 2 ^ (4 * n) < n * (Pr S n r).card)
    rw [card_range] at this
    exact_mod_cast this
  have q19 : K ⊆ range n := filter_subset _ _
  have hsubKc : Kc ⊆ range n := filter_subset _ _
  have hmK : ∑ r ∈ K, ((B S n r).card : ℝ) ≤ Sm :=
    sum_le_sum_of_subset_of_nonneg q19 (fun r _ _ => by positivity)
  have hmKc : ∑ r ∈ Kc, ((B S n r).card : ℝ) ≤ Sm :=
    sum_le_sum_of_subset_of_nonneg hsubKc (fun r _ _ => by positivity)
  have hPK : ∑ r ∈ K, ((Pr S n r).card : ℝ) ≤ 2 ^ (4 * n) :=
    le_trans (sum_le_sum_of_subset_of_nonneg q19 (fun r _ _ => by positivity)) hPsum
  have h1 : (∑ r ∈ K, ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2)) ^ 2 ≤
      ((n : ℝ) * Sm + 2 * ((K.card : ℝ) * 2 ^ (4 * n))) * (1 / 2 : ℝ) ^ (4 * n) := by
    have q22 := q9 K (fun r => ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2))
      (fun r => (((B S n r).card : ℝ) + 2 * (Pr S n r).card) * (1 / 2 : ℝ) ^ (4 * n))
      (K.card : ℝ) le_rfl (fun r _ => hu r) (fun r _ => by positivity)
    have q20 : ∑ r ∈ K, (((B S n r).card : ℝ) + 2 * (Pr S n r).card) * (1 / 2 : ℝ) ^ (4 * n) ≤
        (Sm + 2 * 2 ^ (4 * n)) * (1 / 2 : ℝ) ^ (4 * n) := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ hε
      rw [sum_add_distrib, ← mul_sum]
      linarith
    have hKc0 : (0 : ℝ) ≤ K.card := by positivity
    calc _ ≤ (K.card : ℝ) * ∑ r ∈ K,
          (((B S n r).card : ℝ) + 2 * (Pr S n r).card) * (1 / 2 : ℝ) ^ (4 * n) := q22
      _ ≤ (K.card : ℝ) * ((Sm + 2 * 2 ^ (4 * n)) * (1 / 2 : ℝ) ^ (4 * n)) :=
          mul_le_mul_of_nonneg_left q20 hKc0
      _ = ((K.card : ℝ) * Sm + 2 * ((K.card : ℝ) * 2 ^ (4 * n))) * (1 / 2 : ℝ) ^ (4 * n) := by
          ring
      _ ≤ ((n : ℝ) * Sm + 2 * ((K.card : ℝ) * 2 ^ (4 * n))) * (1 / 2 : ℝ) ^ (4 * n) := by
          apply mul_le_mul_of_nonneg_right _ hε
          have := mul_le_mul_of_nonneg_right hKcard q21
          linarith
  have h2 : (∑ r ∈ Kc, ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2)) ^ 2 ≤
      ((n : ℝ) * Sm + 2 * ∑ r ∈ Kc, (n : ℝ) * (Pr S n r).card) * (1 / 2 : ℝ) ^ (4 * n) := by
    have q22 := q9 Kc
      (fun r => ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2))
      (fun r => (((B S n r).card : ℝ) + 2 * (Pr S n r).card) * (1 / 2 : ℝ) ^ (4 * n))
      (n : ℝ) hKccard (fun r _ => hu r) (fun r _ => by positivity)
    have hn0 : (0 : ℝ) ≤ n := by positivity
    calc _ ≤ (n : ℝ) * ∑ r ∈ Kc,
          (((B S n r).card : ℝ) + 2 * (Pr S n r).card) * (1 / 2 : ℝ) ^ (4 * n) := q22
      _ = ((n : ℝ) * (∑ r ∈ Kc, ((B S n r).card : ℝ)) +
            2 * ∑ r ∈ Kc, (n : ℝ) * (Pr S n r).card) * (1 / 2 : ℝ) ^ (4 * n) := by
          rw [← sum_mul, sum_add_distrib, ← mul_sum, ← mul_sum]
          ring
      _ ≤ ((n : ℝ) * Sm + 2 * ∑ r ∈ Kc, (n : ℝ) * (Pr S n r).card) * (1 / 2 : ℝ) ^ (4 * n) := by
          apply mul_le_mul_of_nonneg_right _ hε
          have := mul_le_mul_of_nonneg_left hmKc hn0
          linarith
  have hsplit : ∑ r ∈ range n,
      ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2) =
      ∑ r ∈ K, ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2) +
      ∑ r ∈ Kc, ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2) :=
    (sum_filter_add_sum_filter_not (range n)
      (fun r => 2 ^ (4 * n) < n * (Pr S n r).card) _).symm
  rw [hsplit]
  nlinarith [sq_nonneg (∑ r ∈ K, ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2) -
      ∑ r ∈ Kc, ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2)), h1, h2]

/-- Lower bound for the weighted band counts from the prefix lower bounds. -/
lemma q7 {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) (a n : ℕ) (ha : 0 < a)
    (hn : 4 * a + 20 ≤ n)
    (hlow : ∀ j ∈ Icc (5 * n) (6 * n),
      512 * 2 ^ j < (2 * a) * (S.filter (· ≤ 2 ^ j)).card ^ 2 * j) :
    ((n / 4 : ℕ) + 1 : ℝ) * Real.sqrt (128 / (3 * a * n)) ≤
      8 * (1 / 2 : ℝ) ^ (n / 4) +
      2 * ∑ r ∈ range n, ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hnR : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hg4 : 4 * (n / 4) ≤ n := by omega
  have hx : ∀ l ∈ Icc (3 * n - n / 4) (3 * n), Real.sqrt (128 / (3 * a * n)) ≤
      ((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) * (1 / 2 : ℝ) ^ l := by
    intro l hl
    rw [mem_Icc] at hl
    have hj := hlow (2 * l) (mem_Icc.2 ⟨by omega, by omega⟩)
    have hjR : (512 : ℝ) * 2 ^ (2 * l) <
        2 * a * ((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) ^ 2 * (2 * l) := by
      exact_mod_cast hj
    have hln : (l : ℝ) ≤ 3 * n := by exact_mod_cast hl.2
    have hac : (0 : ℝ) ≤ a * ((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) ^ 2 := by positivity
    have h1 : (512 : ℝ) * 2 ^ (2 * l) <
        12 * a * n * ((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) ^ 2 := by
      nlinarith
    have hpw : (2 : ℝ) ^ (2 * l) = 2 ^ l * 2 ^ l := by rw [two_mul, pow_add]
    have hw := q0 l
    have hxnn : (0 : ℝ) ≤ ((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) * (1 / 2 : ℝ) ^ l := by
      positivity
    have hq : (128 : ℝ) / (3 * a * n) ≤
        (((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) * (1 / 2 : ℝ) ^ l) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : (512 : ℝ) * 2 ^ (2 * l) * ((1 / 2 : ℝ) ^ l * (1 / 2 : ℝ) ^ l) <
          12 * a * n * ((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) ^ 2 *
            ((1 / 2 : ℝ) ^ l * (1 / 2 : ℝ) ^ l) :=
        mul_lt_mul_of_pos_right h1 (by positivity)
      have e : (2 : ℝ) ^ (2 * l) * ((1 / 2 : ℝ) ^ l * (1 / 2 : ℝ) ^ l) = 1 := by
        rw [hpw]
        calc (2 : ℝ) ^ l * 2 ^ l * ((1 / 2 : ℝ) ^ l * (1 / 2 : ℝ) ^ l)
            = ((1 / 2 : ℝ) ^ l * 2 ^ l) * ((1 / 2 : ℝ) ^ l * 2 ^ l) := by ring
          _ = 1 := by rw [hw]; norm_num
      rw [mul_assoc, e] at h2
      nlinarith
    calc Real.sqrt (128 / (3 * a * n))
        ≤ Real.sqrt ((((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) * (1 / 2 : ℝ) ^ l) ^ 2) :=
          Real.sqrt_le_sqrt hq
      _ = ((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) * (1 / 2 : ℝ) ^ l := Real.sqrt_sq hxnn
  have hLow : ((n / 4 : ℕ) + 1 : ℝ) * Real.sqrt (128 / (3 * a * n)) ≤
      ∑ l ∈ Icc (3 * n - n / 4) (3 * n),
        ((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) * (1 / 2 : ℝ) ^ l := by
    have h := card_nsmul_le_sum (Icc (3 * n - n / 4) (3 * n)) _ _ hx
    rw [Nat.card_Icc] at h
    have hc : 3 * n + 1 - (3 * n - n / 4) = n / 4 + 1 := by omega
    rw [hc, nsmul_eq_mul] at h
    push_cast at h
    exact h
  have hup : ∀ l ∈ Icc (3 * n - n / 4) (3 * n),
      ((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) * (1 / 2 : ℝ) ^ l ≤
      (((S.filter (· ≤ 2 ^ (5 * n))).card : ℝ) + 1) *
        (if 3 * n - n / 4 ≤ l then (1 / 2 : ℝ) ^ l else 0) +
      ∑ r ∈ range n, ((B S n r).card : ℝ) *
        (if (5 * n + r + 1) / 2 ≤ l then (1 / 2 : ℝ) ^ l else 0) := by
    intro l hl
    rw [mem_Icc] at hl
    have hd := (Nat.cast_le (α := ℝ)).2 (q8 S n l (by omega))
    push_cast at hd
    rw [if_pos hl.1]
    have hwpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ l := by positivity
    calc ((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) * (1 / 2 : ℝ) ^ l
        ≤ (((S.filter (· ≤ 2 ^ (5 * n))).card : ℝ) + 1 +
            ∑ r ∈ range n, (if 5 * n + r ≤ 2 * l then ((B S n r).card : ℝ) else 0)) *
            (1 / 2 : ℝ) ^ l := mul_le_mul_of_nonneg_right hd hwpos
      _ = (((S.filter (· ≤ 2 ^ (5 * n))).card : ℝ) + 1) * (1 / 2 : ℝ) ^ l +
            ∑ r ∈ range n,
              (if 5 * n + r ≤ 2 * l then ((B S n r).card : ℝ) else 0) * (1 / 2 : ℝ) ^ l := by
          rw [add_mul, sum_mul]
      _ = _ := by
          congr 1
          apply sum_congr rfl
          intro r _
          by_cases hc : 5 * n + r ≤ 2 * l
          · rw [if_pos hc, if_pos (by omega)]
          · rw [if_neg hc, if_neg (by omega)]; simp
  have hUp : ∑ l ∈ Icc (3 * n - n / 4) (3 * n),
        ((S.filter (· ≤ 2 ^ (2 * l))).card : ℝ) * (1 / 2 : ℝ) ^ l ≤
      (((S.filter (· ≤ 2 ^ (5 * n))).card : ℝ) + 1) * (2 * (1 / 2 : ℝ) ^ (3 * n - n / 4)) +
      ∑ r ∈ range n, ((B S n r).card : ℝ) *
        (2 * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2)) := by
    refine le_trans (sum_le_sum hup) ?_
    rw [sum_add_distrib, ← mul_sum, sum_comm]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (q24 _ _ _) (by positivity)
    · apply sum_le_sum
      intro r _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (q24 _ _ _) (by positivity)
  have hC5 : (S.filter (· ≤ 2 ^ (5 * n))).card ≤ 3 * 2 ^ (3 * n - 2 * (n / 4)) := by
    refine le_trans (card_le_card ?_) (q4 hS (3 * n - 2 * (n / 4)))
    intro x hx
    rw [mem_filter] at hx ⊢
    refine ⟨hx.1, hx.2.trans ?_⟩
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hδ : (((S.filter (· ≤ 2 ^ (5 * n))).card : ℝ) + 1) *
      (2 * (1 / 2 : ℝ) ^ (3 * n - n / 4)) ≤ 8 * (1 / 2 : ℝ) ^ (n / 4) := by
    have hC5R : ((S.filter (· ≤ 2 ^ (5 * n))).card : ℝ) ≤ 3 * 2 ^ (3 * n - 2 * (n / 4)) := by
      exact_mod_cast hC5
    have h1 : (1 : ℝ) ≤ 2 ^ (3 * n - 2 * (n / 4)) := one_le_pow₀ (by norm_num)
    have e : (1 / 2 : ℝ) ^ (3 * n - n / 4) =
        (1 / 2 : ℝ) ^ (3 * n - 2 * (n / 4)) * (1 / 2 : ℝ) ^ (n / 4) := by
      rw [← pow_add]; congr 1; omega
    have hw := q0 (3 * n - 2 * (n / 4))
    rw [e]
    calc (((S.filter (· ≤ 2 ^ (5 * n))).card : ℝ) + 1) *
          (2 * ((1 / 2 : ℝ) ^ (3 * n - 2 * (n / 4)) * (1 / 2 : ℝ) ^ (n / 4)))
        ≤ (4 * 2 ^ (3 * n - 2 * (n / 4))) *
          (2 * ((1 / 2 : ℝ) ^ (3 * n - 2 * (n / 4)) * (1 / 2 : ℝ) ^ (n / 4))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 8 * ((1 / 2 : ℝ) ^ (3 * n - 2 * (n / 4)) * 2 ^ (3 * n - 2 * (n / 4))) *
            (1 / 2 : ℝ) ^ (n / 4) := by ring
      _ = 8 * (1 / 2 : ℝ) ^ (n / 4) := by rw [hw]; ring
  have hsum2 : ∑ r ∈ range n, ((B S n r).card : ℝ) *
        (2 * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2)) =
      2 * ∑ r ∈ range n, ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    ring
  rw [hsum2] at hUp
  linarith

set_option maxHeartbeats 1000000 in
theorem core (a n : ℕ) (ha : 0 < a) (hn : 4 * a + 20 ≤ n) (S : Finset ℕ)
    (hS : IsSidon (S : Set ℕ))
    (hlow : ∀ j ∈ Icc (5 * n) (6 * n),
      512 * 2 ^ j < (2 * a) * (S.filter (· ≤ 2 ^ j)).card ^ 2 * j) :
    n * 2 ^ (4 * n) <
      (17 * a) * ∑ r ∈ range n, min (2 ^ (4 * n)) (n * (Pr S n r).card) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hgn : n < 4 * (n / 4 + 1) := by omega
  have hgnR : (n : ℝ) ≤ 4 * (((n / 4 : ℕ) : ℝ) + 1) := by exact_mod_cast hgn.le
  have hga : a + 5 ≤ n / 4 := by omega
  -- powers of two
  have ha2 : a < 2 ^ a := Nat.lt_two_pow_self
  have hG : 384 * a ≤ 2 ^ (n / 4) * 2 ^ (n / 4) := by
    have h1 : 2 ^ (a + 5) ≤ 2 ^ (n / 4) := Nat.pow_le_pow_right (by norm_num) hga
    have h2 : 2 ^ (a + 5) = 2 ^ a * 32 := by rw [pow_add]; norm_num
    nlinarith
  have hN : 288 * a ≤ 2 ^ n := by
    have h1 : 2 ^ (a + 9) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (a + 9) = 2 ^ a * 512 := by rw [pow_add]; norm_num
    omega
  have hGR : (384 : ℝ) * a ≤ 2 ^ (n / 4) * 2 ^ (n / 4) := by exact_mod_cast hG
  have hNR : (288 : ℝ) * a ≤ 2 ^ n := by exact_mod_cast hN
  -- sizes
  have hWle : (W S n).card ≤ 3 * 2 ^ (3 * n) := by
    refine le_trans (card_le_card ?_) (q4 hS (3 * n))
    intro x hx
    simp only [W, mem_filter] at hx
    rw [mem_filter]
    refine ⟨hx.1, hx.2.2.trans ?_⟩
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have q25 : (∑ r ∈ range n, ((B S n r).card : ℝ)) ≤ 3 * 2 ^ (3 * n) := by
    exact_mod_cast (q17 S n).trans hWle
  have q21 : (0 : ℝ) ≤ ∑ r ∈ range n, ((B S n r).card : ℝ) :=
    sum_nonneg (fun r _ => by positivity)
  have hA := q7 hS a n ha hn hlow
  have hB := q6 hS n
  set U := ∑ r ∈ range n, ((B S n r).card : ℝ) * (1 / 2 : ℝ) ^ ((5 * n + r + 1) / 2)
    with hU
  set Sm := ∑ r ∈ range n, ((B S n r).card : ℝ) with hSmdef
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ∑ r ∈ range n, min (2 ^ (4 * n)) (n * (Pr S n r).card) :=
    ⟨_, rfl⟩
  rw [← hM] at hB ⊢
  set sq := Real.sqrt (128 / (3 * a * n)) with hsq
  set wg := (1 / 2 : ℝ) ^ (n / 4) with hwg
  set ε := (1 / 2 : ℝ) ^ (4 * n) with hε
  have hU0 : 0 ≤ U := sum_nonneg (fun r _ => by positivity)
  have hwg0 : 0 ≤ wg := by positivity
  have hε0 : 0 ≤ ε := by positivity
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hsqsq : sq ^ 2 * (3 * a * n) = 128 := by
    rw [hsq, Real.sq_sqrt (by positivity)]
    field_simp
  have hwg2 : wg * 2 ^ (n / 4) = 1 := q0 _
  have hεh : ε * 2 ^ (4 * n) = 1 := q0 _
  have hwn : ε * 2 ^ (3 * n) = (1 / 2 : ℝ) ^ n := by
    have e : (1 / 2 : ℝ) ^ (4 * n) = (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (3 * n) := by
      rw [← pow_add]; congr 1; omega
    rw [hε, e, mul_assoc, q0, mul_one]
  have hwn2 : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := q0 _
  have hwn0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  -- 384 a wg^2 ≤ 1
  have k1 : 384 * (a : ℝ) * wg ^ 2 ≤ 1 := by
    have : 384 * (a : ℝ) * wg ^ 2 ≤ (2 ^ (n / 4) * 2 ^ (n / 4)) * wg ^ 2 :=
      mul_le_mul_of_nonneg_right hGR (by positivity)
    have e : ((2 : ℝ) ^ (n / 4) * 2 ^ (n / 4)) * wg ^ 2 = (wg * 2 ^ (n / 4)) ^ 2 := by ring
    rw [e, hwg2] at this
    linarith
  -- 288 a (1/2)^n ≤ 1
  have k2 : 288 * (a : ℝ) * (1 / 2 : ℝ) ^ n ≤ 1 := by
    have : 288 * (a : ℝ) * (1 / 2 : ℝ) ^ n ≤ 2 ^ n * (1 / 2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right hNR hwn0
    rw [mul_comm ((2 : ℝ) ^ n), hwn2] at this
    exact this
  -- Sm ε ≤ 3 (1/2)^n
  have k3 : Sm * ε ≤ 3 * (1 / 2 : ℝ) ^ n := by
    have := mul_le_mul_of_nonneg_right q25 hε0
    calc Sm * ε ≤ 3 * 2 ^ (3 * n) * ε := this
      _ = 3 * (ε * 2 ^ (3 * n)) := by ring
      _ = 3 * (1 / 2 : ℝ) ^ n := by rw [hwn]
  -- square the lower bound
  have hg0 : (0 : ℝ) ≤ ((n / 4 : ℕ) : ℝ) + 1 := by positivity
  have s1 : ((((n / 4 : ℕ) : ℝ) + 1) * sq) ^ 2 ≤ (8 * wg + 2 * U) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hg0 hsq0) hA 2
  have s2 : (8 * wg + 2 * U) ^ 2 ≤ 128 * wg ^ 2 + 8 * U ^ 2 := by
    nlinarith [sq_nonneg (8 * wg - 2 * U)]
  have s3 : (n : ℝ) ^ 2 * sq ^ 2 ≤ 16 * ((((n / 4 : ℕ) : ℝ) + 1) * sq) ^ 2 := by
    have : (n : ℝ) ^ 2 ≤ (4 * (((n / 4 : ℕ) : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgnR 2
    nlinarith [sq_nonneg sq]
  -- n^2 sq^2 * 3a = 128 n
  have s4 : (n : ℝ) ^ 2 * sq ^ 2 * (3 * a) = 128 * n := by
    have e : (n : ℝ) ^ 2 * sq ^ 2 * (3 * a) = (n : ℝ) * (sq ^ 2 * (3 * a * n)) := by ring
    rw [e, hsqsq]
    ring
  have hMR0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  -- combine
  have s5 : (128 : ℝ) * n ≤ 16 * (128 * wg ^ 2 + 8 * ((4 * n * Sm + 4 * (M : ℝ)) * ε)) * (3 * a) := by
    have h1 : (n : ℝ) ^ 2 * sq ^ 2 ≤ 16 * (128 * wg ^ 2 + 8 * ((4 * n * Sm + 4 * (M : ℝ)) * ε)) := by
      linarith
    have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 3 * a by positivity)
    rw [s4] at this
    exact this
  have s6 : (n : ℝ) ≤ 16 * a * ((M : ℝ) * ε) := by
    have t1 : (a : ℝ) * (n * (Sm * ε)) ≤ a * (n * (3 * (1 / 2 : ℝ) ^ n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k3 (by positivity)) haR.le
    have t2 : (n : ℝ) * (288 * (a : ℝ) * (1 / 2 : ℝ) ^ n) ≤ n * 1 :=
      mul_le_mul_of_nonneg_left k2 (by positivity)
    nlinarith
  have s7 : (n : ℝ) * 2 ^ (4 * n) ≤ 16 * a * (M : ℝ) := by
    have := mul_le_mul_of_nonneg_right s6 (show (0 : ℝ) ≤ 2 ^ (4 * n) by positivity)
    calc (n : ℝ) * 2 ^ (4 * n) ≤ 16 * a * ((M : ℝ) * ε) * 2 ^ (4 * n) := this
      _ = 16 * a * (M : ℝ) * (ε * 2 ^ (4 * n)) := by ring
      _ = 16 * a * (M : ℝ) := by rw [hεh, mul_one]
  have s8 : n * 2 ^ (4 * n) ≤ 16 * a * M := by exact_mod_cast s7
  have q18 : 0 < n * 2 ^ (4 * n) := by positivity
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · rw [h0] at s8; omega
    · exact h0
  nlinarith

end OMA.E1191R3H2R2H1

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R3_H2_R2.H1 := by
  intro a ha
  refine ⟨17 * a, 4 * a + 20, by omega, by omega, ?_⟩
  intro n hn S hS hlow
  exact OMA.E1191R3H2R2H1.core a n ha hn S hS hlow
