import OMAStatements.S_mo_198442
import Mathlib

namespace OMA.P_mo_198442
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- `rep A B x` is the number of ways to write `x = a + b` with `a ∈ A` and `b ∈ B`,
counted by the first summand `a`. -/
def rep (A B : Finset G) (x : G) : ℕ := (A.filter fun a => x - a ∈ B).card

/-- Counting pairs `(a, b)` with `a + b = x` is the same as counting the first summands. -/
lemma rep_eq_prod (A B : Finset G) (x : G) :
    ((A ×ˢ B).filter fun ab : G × G => ab.1 + ab.2 = x).card = rep A B x := by
  unfold rep
  refine Finset.card_bij' (fun ab _ => ab.1) (fun a _ => (a, x - a)) ?_ ?_ ?_ ?_
  · intro ab hab
    simp only [mem_filter, mem_product] at hab ⊢
    obtain ⟨⟨ha, hb⟩, h⟩ := hab
    refine ⟨ha, ?_⟩
    rw [← h, add_sub_cancel_left]
    exact hb
  · intro a ha
    simp only [mem_filter, mem_product] at ha ⊢
    exact ⟨⟨ha.1, ha.2⟩, add_sub_cancel _ _⟩
  · intro ab hab
    simp only [mem_filter, mem_product] at hab
    ext
    · rfl
    · simp [← hab.2]
  · intro a ha
    rfl

/-- The representation count is symmetric in the two sets. -/
lemma rep_comm (A B : Finset G) (x : G) : rep A B x = rep B A x := by
  unfold rep
  refine Finset.card_bij' (fun a _ => x - a) (fun b _ => x - b) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter] at ha ⊢
    exact ⟨ha.2, by rw [sub_sub_cancel]; exact ha.1⟩
  · intro b hb
    simp only [mem_filter] at hb ⊢
    exact ⟨hb.2, by rw [sub_sub_cancel]; exact hb.1⟩
  · intro a _
    exact sub_sub_cancel _ _
  · intro b _
    exact sub_sub_cancel _ _

/-- The count is additive over a disjoint union in the first set. -/
lemma rep_union_left {A₁ A₂ : Finset G} (B : Finset G) (h : Disjoint A₁ A₂) (x : G) :
    rep (A₁ ∪ A₂) B x = rep A₁ B x + rep A₂ B x := by
  unfold rep
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

/-- The count is additive over a disjoint union in the second set. -/
lemma rep_union_right (A : Finset G) {B₁ B₂ : Finset G} (h : Disjoint B₁ B₂) (x : G) :
    rep A (B₁ ∪ B₂) x = rep A B₁ x + rep A B₂ x := by
  rw [rep_comm, rep_union_left A h, rep_comm B₁, rep_comm B₂]

/-- No residue has more representations than the second set has elements. -/
lemma rep_le_right (A B : Finset G) (x : G) : rep A B x ≤ B.card := by
  rw [rep_comm]
  exact card_filter_le _ _

/-- Translating the second set translates the count. -/
lemma rep_translate (A B : Finset G) (e x : G) :
    rep A (B.image (· + e)) x = rep A B (x - e) := by
  unfold rep
  congr 1
  apply filter_congr
  intro a _
  simp only [mem_image]
  constructor
  · rintro ⟨b, hb, h⟩
    have hb' : x - e - a = b := by rw [sub_right_comm, ← h, add_sub_cancel_right]
    rw [hb']
    exact hb
  · intro h
    exact ⟨x - e - a, h, by abel⟩

/-- The key identity behind the transform: the count for `(A, B)` is the count for
`(A ∪ B, A ∩ B)` plus the count for `(A \ B, B \ A)`. -/
lemma rep_decomp (A B : Finset G) (x : G) :
    rep A B x = rep (A ∪ B) (A ∩ B) x + rep (A \ B) (B \ A) x := by
  have hB : (A ∩ B) ∪ (B \ A) = B := by
    ext y; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hA : (A ∩ B) ∪ (A \ B) = A := by
    ext y; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hU : A ∪ B = A ∪ (B \ A) := by
    ext y; simp only [mem_union, mem_sdiff]; tauto
  have d1 : Disjoint (A ∩ B) (B \ A) := by
    rw [disjoint_left]; intro y h1 h2
    exact (mem_sdiff.1 h2).2 (mem_inter.1 h1).1
  have d2 : Disjoint (A ∩ B) (A \ B) := by
    rw [disjoint_left]; intro y h1 h2
    exact (mem_sdiff.1 h2).2 (mem_inter.1 h1).2
  have d3 : Disjoint A (B \ A) := disjoint_sdiff
  have s1 := rep_union_right A d1 x
  rw [hB] at s1
  have s2 := rep_union_left (B \ A) d2 x
  rw [hA] at s2
  have s3 := rep_union_left (A ∩ B) d3 x
  rw [← hU] at s3
  rw [s1, s2, s3, rep_comm (A ∩ B) (B \ A)]
  ring

section fin
variable [Fintype G]

/-- Double counting: the counts add up to `|A| * |B|`. -/
lemma sum_rep (A B : Finset G) : ∑ x, rep A B x = A.card * B.card := by
  simp_rw [← rep_eq_prod]
  rw [← card_product]
  symm
  exact card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)

/-- Pigeonhole: `|A| + |B| ≤ r(x) + |G|` for every `x`. -/
lemma rep_ge (A B : Finset G) (x : G) : A.card + B.card ≤ rep A B x + Fintype.card G := by
  have hf : A.filter (fun a => x - a ∈ B) = A ∩ B.image (fun b => x - b) := by
    ext a
    simp only [mem_filter, mem_inter, mem_image]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨ha, x - a, hb, sub_sub_cancel _ _⟩
    · rintro ⟨ha, b, hb, h⟩
      refine ⟨ha, ?_⟩
      rw [← h, sub_sub_cancel]
      exact hb
  have hc : (B.image (fun b => x - b)).card = B.card :=
    card_image_of_injective _ (sub_right_injective)
  have hu := card_union_add_card_inter A (B.image (fun b => x - b))
  have hle : (A ∪ B.image (fun b => x - b)).card ≤ Fintype.card G := card_le_univ _
  unfold rep
  rw [hf]
  omega

/-- `S t A B` is the sum over all `x` of `min t (r x)`. -/
def S (t : ℕ) (A B : Finset G) : ℕ := ∑ x, min t (rep A B x)

/-- Swapping the order of summation: `N_1 + ... + N_t = S t A B`. -/
lemma sum_N_eq_S (A B : Finset G) (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 t,
        (Finset.univ.filter fun x : G =>
          i ≤ ((A ×ˢ B).filter fun ab : G × G => ab.1 + ab.2 = x).card).card = S t A B := by
  simp_rw [rep_eq_prod, card_filter]
  rw [sum_comm]
  unfold S
  refine sum_congr rfl fun x _ => ?_
  rw [← card_filter]
  have h : (Icc 1 t).filter (fun i => i ≤ rep A B x) = Icc 1 (min t (rep A B x)) := by
    ext i
    simp only [mem_filter, mem_Icc, le_min_iff]
    tauto
  rw [h, Nat.card_Icc]
  omega

/-- When `t = |B|` the truncation does nothing, so `S` is `|A| * |B|`. -/
lemma S_card (A B : Finset G) : S B.card A B = A.card * B.card := by
  unfold S
  rw [← sum_rep]
  exact sum_congr rfl fun x _ => min_eq_right (rep_le_right A B x)

/-- `S` does not change when the second set is translated. -/
lemma S_translate (t : ℕ) (A B : Finset G) (e : G) : S t A (B.image (· + e)) = S t A B := by
  unfold S
  simp_rw [rep_translate]
  exact Fintype.sum_equiv (Equiv.subRight e) _ _ (fun x => by simp)

end fin

/-- In `ZMod p` a nonempty proper subset is not closed under adding a nonzero `d`. -/
lemma exists_shift (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (hA : A.Nonempty)
    (hAp : A.card < p) (d : ZMod p) (hd : d ≠ 0) : ∃ a ∈ A, a + d ∉ A := by
  by_contra h
  push Not at h
  obtain ⟨a0, ha0⟩ := hA
  have key : ∀ n : ℕ, a0 + (n : ZMod p) * d ∈ A := by
    intro n
    induction n with
    | zero => simpa using ha0
    | succ n ih =>
      have := h _ ih
      rwa [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
  have huniv : A = univ := by
    ext y
    simp only [mem_univ, iff_true]
    have := key ((y - a0) * d⁻¹).val
    rwa [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hd, mul_one, add_sub_cancel] at this
  rw [huniv, card_univ, ZMod.card] at hAp
  exact lt_irrefl _ hAp

/-- The arithmetic that closes the induction step. -/
lemma arith (n t j s s' : ℕ) (hjt : j < t) (htn : t + j ≤ n)
    (h1 : (t - j) * (n - t - j) ≤ s') (h2 : (n - j) * j + s' ≤ s) : t * (n - t) ≤ s := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hjt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le htn
  have a1 : j + u + 1 + j + m - (j + u + 1) - j = m := by omega
  have a2 : j + u + 1 + j + m - j = j + u + 1 + m := by omega
  have a3 : j + u + 1 + j + m - (j + u + 1) = j + m := by omega
  have a4 : j + u + 1 - j = u + 1 := by omega
  rw [a1, a4] at h1
  rw [a2] at h2
  rw [a3]
  nlinarith

/-- Pollard's theorem in terms of `S`, by strong induction on `|B|`. -/
theorem pollard_S (p : ℕ) [Fact p.Prime] : ∀ (l : ℕ) (A B : Finset (ZMod p)) (t : ℕ),
    B.card = l → B.card ≤ A.card → t ≤ B.card →
    min (t * (A.card + B.card - t)) (t * p) ≤ S t A B := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
  intro A B t hl hBA ht
  rcases Nat.eq_or_lt_of_le ht with rfl | hlt
  · rw [S_card]
    refine le_trans (min_le_left _ _) (le_of_eq ?_)
    rw [Nat.add_sub_cancel, mul_comm]
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · simp
  by_cases hp : p ≤ A.card + B.card - t
  · have hall : ∀ x, t ≤ rep A B x := by
      intro x
      have := rep_ge A B x
      rw [ZMod.card] at this
      omega
    have hS : S t A B = t * p := by
      unfold S
      rw [Finset.sum_congr rfl (fun x _ => min_eq_left (hall x)), sum_const, card_univ,
        ZMod.card, smul_eq_mul, Nat.mul_comm]
    rw [hS]
    exact min_le_right _ _
  push Not at hp
  have hl2 : 1 < B.card := by omega
  obtain ⟨b1, hb1, b2, hb2, hne⟩ := Finset.one_lt_card.1 hl2
  have hAne : A.Nonempty := card_pos.1 (by omega)
  obtain ⟨a, ha, had⟩ :=
    exists_shift p A hAne (by omega) (b2 - b1) (sub_ne_zero.2 (Ne.symm hne))
  obtain ⟨B', hB'⟩ : ∃ B' : Finset (ZMod p), B' = B.image (· + (a - b1)) := ⟨_, rfl⟩
  have hcard' : B'.card = B.card := by
    rw [hB']
    exact card_image_of_injective _ (add_left_injective (a - b1))
  have hS : S t A B = S t A B' := by
    rw [hB']
    exact (S_translate t A B (a - b1)).symm
  have h1 : a ∈ A ∩ B' := by
    rw [hB']
    exact mem_inter.2 ⟨ha, mem_image.2 ⟨b1, hb1, by abel⟩⟩
  have h2 : a + (b2 - b1) ∈ B' := by
    rw [hB']
    exact mem_image.2 ⟨b2, hb2, by abel⟩
  have hjpos : 0 < (A ∩ B').card := card_pos.2 ⟨a, h1⟩
  have hjlt : (A ∩ B').card < B'.card :=
    card_lt_card ((ssubset_iff_of_subset inter_subset_right).2
      ⟨_, h2, fun h => had (mem_inter.1 h).1⟩)
  have hUI : (A ∪ B').card + (A ∩ B').card = A.card + B'.card := card_union_add_card_inter A B'
  have hA0 : (A \ B').card + (A ∩ B').card = A.card := card_sdiff_add_card_inter A B'
  have hB0 : (B' \ A).card + (A ∩ B').card = B'.card := by
    rw [inter_comm]
    exact card_sdiff_add_card_inter B' A
  have hdec : ∀ x, rep A B' x = rep (A ∪ B') (A ∩ B') x + rep (A \ B') (B' \ A) x :=
    rep_decomp A B'
  rw [hS]
  refine le_trans (min_le_left _ _) ?_
  by_cases htj : t ≤ (A ∩ B').card
  · have hih := ih (A ∩ B').card (by omega) (A ∪ B') (A ∩ B') t rfl
      (card_le_card inter_subset_union) htj
    have hmono : S t (A ∪ B') (A ∩ B') ≤ S t A B' :=
      sum_le_sum fun x _ => min_le_min_left _ (by rw [hdec x]; exact Nat.le_add_right _ _)
    have hmin : min (t * ((A ∪ B').card + (A ∩ B').card - t)) (t * p)
        = t * (A.card + B.card - t) := by
      rw [hUI, hcard']
      exact min_eq_left (Nat.mul_le_mul_left _ (by omega))
    rw [hmin] at hih
    exact le_trans hih hmono
  · push Not at htj
    have hsplit : S (A ∩ B').card (A ∪ B') (A ∩ B')
        + S (t - (A ∩ B').card) (A \ B') (B' \ A) ≤ S t A B' := by
      unfold S
      rw [← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      rw [hdec x]
      omega
    rw [S_card] at hsplit
    have hih := ih (B' \ A).card (by omega) (A \ B') (B' \ A) (t - (A ∩ B').card) rfl
      (by omega) (by omega)
    have e1 : (A \ B').card + (B' \ A).card - (t - (A ∩ B').card)
        = A.card + B.card - t - (A ∩ B').card := by omega
    have e2 : (A ∪ B').card = A.card + B.card - (A ∩ B').card := by omega
    rw [e1, min_eq_left (Nat.mul_le_mul_left _ (by omega))] at hih
    rw [e2] at hsplit
    exact arith (A.card + B.card) t (A ∩ B').card _ _ htj (by omega) hih hsplit

end OMA.P_mo_198442

open OMA.P_mo_198442 in
theorem OMA.solution : type_of% @OMA.S_mo_198442.main := by
  intro p _ A B t hBA _ ht
  rw [sum_N_eq_S]
  exact pollard_S p B.card A B t rfl hBA ht
