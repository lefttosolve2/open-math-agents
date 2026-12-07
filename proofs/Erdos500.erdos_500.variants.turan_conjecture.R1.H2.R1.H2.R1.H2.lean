import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-!
Standalone proof of `OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H2_R1.H2`:
the bipartite triangle counting lemma and the 4-vertex 3-graph counting lemma for regular triads.
-/

namespace H2R1H2

noncomputable section

open Finset BigOperators

section Bipartite

variable {α β γ : Type*}

def bipSum (P : α → β → Bool) (A : Finset α) (B : Finset β) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ B, if P a b then (1 : ℝ) else 0

def bipDens (P : α → β → Bool) (A : Finset α) (B : Finset β) : ℝ :=
  bipSum P A B / ((A.card : ℝ) * (B.card : ℝ))

def IsBipReg (P : α → β → Bool) (A : Finset α) (B : Finset β) (ε : ℝ) : Prop :=
  ∀ A' ⊆ A, ∀ B' ⊆ B,
    ε * (A.card : ℝ) ≤ (A'.card : ℝ) →
    ε * (B.card : ℝ) ≤ (B'.card : ℝ) →
    |bipDens P A' B' - bipDens P A B| ≤ ε

def octSum (f : α → β → γ → ℝ) (U : Finset α) (V : Finset β) (W : Finset γ) : ℝ :=
  ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
    f x0 y0 z0 * f x0 y0 z1 * f x0 y1 z0 * f x0 y1 z1 *
    f x1 y0 z0 * f x1 y0 z1 * f x1 y1 z0 * f x1 y1 z1

def triCount (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) : ℝ :=
  ∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W, if P12 x y && P13 x z && P23 y z then (1 : ℝ) else 0

def triEdgeCount (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) : ℝ :=
  ∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
    if H x y z && P12 x y && P13 x z && P23 y z then (1 : ℝ) else 0

def triDens (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) : ℝ :=
  triEdgeCount H P12 P13 P23 U V W / triCount P12 P13 P23 U V W

def triadDev (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (p : ℝ) (x : α) (y : β) (z : γ) : ℝ :=
  if P12 x y && P13 x z && P23 y z then (if H x y z then (1 : ℝ) else 0) - p else 0

def IsTriadReg (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) (ε : ℝ) : Prop :=
  let d12 := bipDens P12 U V
  let d13 := bipDens P13 U W
  let d23 := bipDens P23 V W
  let p := triDens H P12 P13 P23 U V W
  octSum (triadDev H P12 P13 P23 p) U V W ≤
    ε ^ 8 * (d12 * d13 * d23) ^ 4 * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2

end Bipartite

section BipartiteCounting

variable {α β γ δ : Type*}

lemma bipSum_nonneg (P : α → β → Bool) (A : Finset α) (B : Finset β) :
    0 ≤ bipSum P A B := by
  unfold bipSum
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  split_ifs <;> norm_num

lemma bipSum_le_card_mul (P : α → β → Bool) (A : Finset α) (B : Finset β) :
    bipSum P A B ≤ (A.card : ℝ) * (B.card : ℝ) := by
  unfold bipSum
  calc ∑ a ∈ A, ∑ b ∈ B, (if P a b then (1 : ℝ) else 0)
      ≤ ∑ _a ∈ A, ∑ _b ∈ B, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro b _
        split_ifs <;> norm_num
    _ = (A.card : ℝ) * (B.card : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]

lemma bipDens_nonneg (P : α → β → Bool) (A : Finset α) (B : Finset β) :
    0 ≤ bipDens P A B :=
  div_nonneg (bipSum_nonneg P A B) (by positivity)

lemma bipDens_le_one (P : α → β → Bool) (A : Finset α) (B : Finset β) :
    bipDens P A B ≤ 1 := by
  unfold bipDens
  by_cases h : (A.card : ℝ) * (B.card : ℝ) = 0
  · rw [h, div_zero]
    norm_num
  · have hpos : 0 < (A.card : ℝ) * (B.card : ℝ) :=
      lt_of_le_of_ne (by positivity) (Ne.symm h)
    rw [div_le_one hpos]
    exact bipSum_le_card_mul P A B

lemma bipSum_symm (P : α → β → Bool) (A : Finset α) (B : Finset β) :
    bipSum (fun b a => P a b) B A = bipSum P A B := by
  unfold bipSum
  exact Finset.sum_comm

lemma bipDens_symm (P : α → β → Bool) (A : Finset α) (B : Finset β) :
    bipDens (fun b a => P a b) B A = bipDens P A B := by
  unfold bipDens
  rw [bipSum_symm, mul_comm]

lemma IsBipReg.symm {P : α → β → Bool} {A : Finset α} {B : Finset β} {ε : ℝ}
    (h : IsBipReg P A B ε) : IsBipReg (fun b a => P a b) B A ε := by
  intro B' hB' A' hA' hBcard hAcard
  rw [bipDens_symm P A' B', bipDens_symm P A B]
  exact h A' hA' B' hB' hAcard hBcard

lemma bipSum_eq_sum_filter_card (P : α → β → Bool) (A : Finset α) (B : Finset β) :
    bipSum P A B = ∑ a ∈ A, ((B.filter (fun b => P a b = true)).card : ℝ) := by
  unfold bipSum
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro b _
  cases P a b <;> simp

private lemma abs_sub_le_of_nonneg_le {x y M : ℝ}
    (hx0 : 0 ≤ x) (hxM : x ≤ M) (hy0 : 0 ≤ y) (hyM : y ≤ M) :
    |x - y| ≤ M := by
  rw [abs_le]
  constructor <;> linarith

private lemma abs_sq_sub_sq_le {a b M : ℝ}
    (ha0 : 0 ≤ a) (haM : a ≤ M) (hb0 : 0 ≤ b) (hbM : b ≤ M) :
    |a ^ 2 - b ^ 2| ≤ 2 * M * |a - b| := by
  have h : a ^ 2 - b ^ 2 = (a + b) * (a - b) := by ring
  rw [h, abs_mul, abs_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

lemma abs_bipSum_sub_le {P : α → β → Bool} {A : Finset α} {B : Finset β} {d ε : ℝ}
    (h : |bipDens P A B - d| ≤ ε) :
    |bipSum P A B - d * (A.card : ℝ) * (B.card : ℝ)| ≤
      ε * (A.card : ℝ) * (B.card : ℝ) := by
  by_cases h0 : (A.card : ℝ) * (B.card : ℝ) = 0
  · have hAB : A = ∅ ∨ B = ∅ := by
      rcases mul_eq_zero.mp h0 with hA | hB
      · left; exact Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hA)
      · right; exact Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hB)
    have hsum : bipSum P A B = 0 := by
      rcases hAB with rfl | rfl <;> simp [bipSum]
    rw [hsum, mul_assoc d, h0, mul_zero, sub_zero, abs_zero, mul_assoc ε, h0, mul_zero]
  · have hpos : 0 < (A.card : ℝ) * (B.card : ℝ) :=
      lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have hAB0 := mul_ne_zero_iff.mp h0
    have h2 : bipSum P A B - d * (A.card : ℝ) * (B.card : ℝ) =
        (bipDens P A B - d) * ((A.card : ℝ) * (B.card : ℝ)) := by
      unfold bipDens
      field_simp [hAB0.1, hAB0.2]
    rw [h2, abs_mul, abs_of_pos hpos]
    calc |bipDens P A B - d| * ((A.card : ℝ) * (B.card : ℝ))
        ≤ ε * ((A.card : ℝ) * (B.card : ℝ)) := mul_le_mul_of_nonneg_right h (le_of_lt hpos)
      _ = ε * (A.card : ℝ) * (B.card : ℝ) := by ring

lemma bipReg_sum_sub_le {P : α → β → Bool} {A : Finset α} {B : Finset β} {ε : ℝ}
    (hreg : IsBipReg P A B ε) (hε : 0 ≤ ε)
    {A' : Finset α} {B' : Finset β} (hA' : A' ⊆ A) (hB' : B' ⊆ B) :
    |bipSum P A' B' - bipDens P A B * (A'.card : ℝ) * (B'.card : ℝ)| ≤
      ε * (A.card : ℝ) * (B.card : ℝ) := by
  have hAcard : (A'.card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hA')
  have hBcard : (B'.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hB')
  have hd0 : 0 ≤ bipDens P A B := bipDens_nonneg P A B
  have hd1 : bipDens P A B ≤ 1 := bipDens_le_one P A B
  have hd_le : bipDens P A B * (A'.card : ℝ) * (B'.card : ℝ) ≤ (A'.card : ℝ) * (B'.card : ℝ) := by
    rw [mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hd1
  by_cases hAsz : ε * (A.card : ℝ) ≤ (A'.card : ℝ)
  · by_cases hBsz : ε * (B.card : ℝ) ≤ (B'.card : ℝ)
    · have h1 := abs_bipSum_sub_le (hreg A' hA' B' hB' hAsz hBsz)
      calc |bipSum P A' B' - bipDens P A B * (A'.card : ℝ) * (B'.card : ℝ)|
          ≤ ε * (A'.card : ℝ) * (B'.card : ℝ) := h1
        _ ≤ ε * (A.card : ℝ) * (B.card : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hAcard hε) hBcard (by positivity) (by positivity)
    · push Not at hBsz
      have hM : |bipSum P A' B' - bipDens P A B * (A'.card : ℝ) * (B'.card : ℝ)| ≤
          (A'.card : ℝ) * (B'.card : ℝ) :=
        abs_sub_le_of_nonneg_le (bipSum_nonneg P A' B') (bipSum_le_card_mul P A' B')
          (by positivity) hd_le
      calc |bipSum P A' B' - bipDens P A B * (A'.card : ℝ) * (B'.card : ℝ)|
          ≤ (A'.card : ℝ) * (B'.card : ℝ) := hM
        _ ≤ (A.card : ℝ) * (ε * (B.card : ℝ)) :=
            mul_le_mul hAcard (le_of_lt hBsz) (by positivity) (by positivity)
        _ = ε * (A.card : ℝ) * (B.card : ℝ) := by ring
  · push Not at hAsz
    have hM : |bipSum P A' B' - bipDens P A B * (A'.card : ℝ) * (B'.card : ℝ)| ≤
        (A'.card : ℝ) * (B'.card : ℝ) :=
      abs_sub_le_of_nonneg_le (bipSum_nonneg P A' B') (bipSum_le_card_mul P A' B')
        (by positivity) hd_le
    calc |bipSum P A' B' - bipDens P A B * (A'.card : ℝ) * (B'.card : ℝ)|
        ≤ (A'.card : ℝ) * (B'.card : ℝ) := hM
      _ ≤ (ε * (A.card : ℝ)) * (B.card : ℝ) :=
          mul_le_mul (le_of_lt hAsz) hBcard (by positivity) (by positivity)
      _ = ε * (A.card : ℝ) * (B.card : ℝ) := by ring

open scoped Classical in
lemma bipReg_typical_deg {P : α → β → Bool} {A : Finset α} {B B' : Finset β} {ε : ℝ}
    (hreg : IsBipReg P A B ε) (hε : 0 ≤ ε)
    (hB' : B' ⊆ B) (hB'sz : ε * (B.card : ℝ) ≤ (B'.card : ℝ)) :
    ((A.filter (fun a =>
      ε * (B'.card : ℝ) <
        |((B'.filter (fun b => P a b = true)).card : ℝ) -
          bipDens P A B * (B'.card : ℝ)|)).card : ℝ) ≤
      2 * ε * (A.card : ℝ) := by
  let d := bipDens P A B
  let Ahi := A.filter (fun a =>
    d * (B'.card : ℝ) + ε * (B'.card : ℝ) < ((B'.filter (fun b => P a b = true)).card : ℝ))
  let Alo := A.filter (fun a =>
    ((B'.filter (fun b => P a b = true)).card : ℝ) < d * (B'.card : ℝ) - ε * (B'.card : ℝ))
  have hhi : (Ahi.card : ℝ) ≤ ε * (A.card : ℝ) := by
    by_contra hgt
    push Not at hgt
    have hne : Ahi.Nonempty := by
      have hpos : (0 : ℝ) < (Ahi.card : ℝ) := lt_of_le_of_lt (by positivity) hgt
      exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
    have hup := abs_bipSum_sub_le
      (hreg Ahi (Finset.filter_subset _ _) B' hB' (le_of_lt hgt) hB'sz)
    have hupper : bipSum P Ahi B' ≤ (Ahi.card : ℝ) * (d * (B'.card : ℝ) + ε * (B'.card : ℝ)) := by
      have := (abs_le.mp hup).2
      linarith
    have hstrict : (Ahi.card : ℝ) * (d * (B'.card : ℝ) + ε * (B'.card : ℝ)) < bipSum P Ahi B' := by
      rw [bipSum_eq_sum_filter_card]
      have hc : (Ahi.card : ℝ) * (d * (B'.card : ℝ) + ε * (B'.card : ℝ)) =
          ∑ _a ∈ Ahi, (d * (B'.card : ℝ) + ε * (B'.card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hc]
      exact Finset.sum_lt_sum_of_nonempty hne (fun a ha => (Finset.mem_filter.mp ha).2)
    linarith
  have hlo : (Alo.card : ℝ) ≤ ε * (A.card : ℝ) := by
    by_contra hgt
    push Not at hgt
    have hne : Alo.Nonempty := by
      have hpos : (0 : ℝ) < (Alo.card : ℝ) := lt_of_le_of_lt (by positivity) hgt
      exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
    have hdn := abs_bipSum_sub_le
      (hreg Alo (Finset.filter_subset _ _) B' hB' (le_of_lt hgt) hB'sz)
    have hlower : (Alo.card : ℝ) * (d * (B'.card : ℝ) - ε * (B'.card : ℝ)) ≤ bipSum P Alo B' := by
      have := (abs_le.mp hdn).1
      linarith
    have hstrict : bipSum P Alo B' < (Alo.card : ℝ) * (d * (B'.card : ℝ) - ε * (B'.card : ℝ)) := by
      rw [bipSum_eq_sum_filter_card]
      have hc : (Alo.card : ℝ) * (d * (B'.card : ℝ) - ε * (B'.card : ℝ)) =
          ∑ _a ∈ Alo, (d * (B'.card : ℝ) - ε * (B'.card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hc]
      exact Finset.sum_lt_sum_of_nonempty hne (fun a ha => (Finset.mem_filter.mp ha).2)
    linarith
  have hsub : A.filter (fun a =>
      ε * (B'.card : ℝ) <
        |((B'.filter (fun b => P a b = true)).card : ℝ) - d * (B'.card : ℝ)|) ⊆ Ahi ∪ Alo := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_union]
    rcases le_or_gt 0 (((B'.filter (fun b => P a b = true)).card : ℝ) - d * (B'.card : ℝ)) with h | h
    · left
      rw [abs_of_nonneg h] at ha
      exact Finset.mem_filter.mpr ⟨ha.1, by linarith⟩
    · right
      rw [abs_of_neg h] at ha
      exact Finset.mem_filter.mpr ⟨ha.1, by linarith⟩
  have hcard : ((A.filter (fun a =>
      ε * (B'.card : ℝ) <
        |((B'.filter (fun b => P a b = true)).card : ℝ) - d * (B'.card : ℝ)|)).card : ℝ) ≤
      (Ahi.card : ℝ) + (Alo.card : ℝ) := by
    have h1 : (A.filter (fun a =>
        ε * (B'.card : ℝ) <
          |((B'.filter (fun b => P a b = true)).card : ℝ) - d * (B'.card : ℝ)|)).card ≤
        Ahi.card + Alo.card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le Ahi Alo)
    exact_mod_cast h1
  linarith

lemma bipReg_sum_abs_deg_sub {P : α → β → Bool} {A : Finset α} {B B' : Finset β} {ε : ℝ}
    (hreg : IsBipReg P A B ε) (hε : 0 ≤ ε) (hB' : B' ⊆ B) :
    ∑ a ∈ A, |((B'.filter (fun b => P a b = true)).card : ℝ) -
        bipDens P A B * (B'.card : ℝ)| ≤
      3 * ε * (A.card : ℝ) * (B.card : ℝ) := by
  classical
  let d := bipDens P A B
  have hd0 : 0 ≤ d := bipDens_nonneg P A B
  have hd1 : d ≤ 1 := bipDens_le_one P A B
  have hBcard : (B'.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hB')
  have hterm : ∀ a : α, |((B'.filter (fun b => P a b = true)).card : ℝ) - d * (B'.card : ℝ)| ≤
      (B'.card : ℝ) := by
    intro a
    exact abs_sub_le_of_nonneg_le (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
      (by positivity) (mul_le_of_le_one_left (Nat.cast_nonneg _) hd1)
  by_cases hB'sz : ε * (B.card : ℝ) ≤ (B'.card : ℝ)
  · let p : α → Prop := fun a =>
      ε * (B'.card : ℝ) < |((B'.filter (fun b => P a b = true)).card : ℝ) - d * (B'.card : ℝ)|
    rw [← Finset.sum_filter_add_sum_filter_not A p]
    have hbad : ∑ a ∈ A.filter p,
        |((B'.filter (fun b => P a b = true)).card : ℝ) - d * (B'.card : ℝ)| ≤
        2 * ε * (A.card : ℝ) * (B.card : ℝ) := by
      have hbad_card : ((A.filter p).card : ℝ) ≤ 2 * ε * (A.card : ℝ) :=
        bipReg_typical_deg hreg hε hB' hB'sz
      calc ∑ a ∈ A.filter p, |((B'.filter (fun b => P a b = true)).card : ℝ) - d * (B'.card : ℝ)|
          ≤ ∑ _a ∈ A.filter p, (B'.card : ℝ) := Finset.sum_le_sum (fun a _ => hterm a)
        _ = ((A.filter p).card : ℝ) * (B'.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * ε * (A.card : ℝ)) * (B.card : ℝ) :=
            mul_le_mul hbad_card hBcard (Nat.cast_nonneg _) (by positivity)
        _ = 2 * ε * (A.card : ℝ) * (B.card : ℝ) := by ring
    have hgood : ∑ a ∈ A.filter (fun a => ¬ p a),
        |((B'.filter (fun b => P a b = true)).card : ℝ) - d * (B'.card : ℝ)| ≤
        ε * (A.card : ℝ) * (B.card : ℝ) := by
      have hgc : ((A.filter (fun a => ¬ p a)).card : ℝ) ≤ (A.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
      calc ∑ a ∈ A.filter (fun a => ¬ p a),
            |((B'.filter (fun b => P a b = true)).card : ℝ) - d * (B'.card : ℝ)|
          ≤ ∑ _a ∈ A.filter (fun a => ¬ p a), (ε * (B'.card : ℝ)) :=
            Finset.sum_le_sum (fun a ha => not_lt.mp (Finset.mem_filter.mp ha).2)
        _ = ((A.filter (fun a => ¬ p a)).card : ℝ) * (ε * (B'.card : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (A.card : ℝ) * (ε * (B.card : ℝ)) :=
            mul_le_mul hgc (mul_le_mul_of_nonneg_left hBcard hε) (by positivity) (Nat.cast_nonneg _)
        _ = ε * (A.card : ℝ) * (B.card : ℝ) := by ring
    linarith
  · push Not at hB'sz
    calc ∑ a ∈ A, |((B'.filter (fun b => P a b = true)).card : ℝ) - d * (B'.card : ℝ)|
        ≤ ∑ _a ∈ A, (B'.card : ℝ) := Finset.sum_le_sum (fun a _ => hterm a)
      _ = (A.card : ℝ) * (B'.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A.card : ℝ) * (ε * (B.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_of_lt hB'sz) (Nat.cast_nonneg _)
      _ ≤ 3 * ε * (A.card : ℝ) * (B.card : ℝ) := by
          have : 0 ≤ ε * (A.card : ℝ) * (B.card : ℝ) := by positivity
          linarith

lemma bipReg_two_step_abs_sum {P : α → β → Bool} {A : Finset α} {B B' : Finset β} {ε : ℝ}
    (hreg : IsBipReg P A B ε) (hε : 0 ≤ ε) (hB' : B' ⊆ B) :
    ∑ a0 ∈ A, ∑ a1 ∈ A,
      |(((B'.filter (fun b => P a0 b = true)).filter (fun b => P a1 b = true)).card : ℝ) -
        (bipDens P A B) ^ 2 * (B'.card : ℝ)| ≤
      6 * ε * (A.card : ℝ) ^ 2 * (B.card : ℝ) := by
  let d := bipDens P A B
  have hd0 : 0 ≤ d := bipDens_nonneg P A B
  have hd1 : d ≤ 1 := bipDens_le_one P A B
  have hpoint : ∀ a0 ∈ A, ∀ a1 ∈ A,
      |(((B'.filter (fun b => P a0 b = true)).filter (fun b => P a1 b = true)).card : ℝ) -
        d ^ 2 * (B'.card : ℝ)| ≤
      |(((B'.filter (fun b => P a0 b = true)).filter (fun b => P a1 b = true)).card : ℝ) -
        d * ((B'.filter (fun b => P a0 b = true)).card : ℝ)| +
      |((B'.filter (fun b => P a0 b = true)).card : ℝ) - d * (B'.card : ℝ)| := by
    intro a0 _ a1 _
    let B0 := B'.filter (fun b => P a0 b = true)
    let B1 := B0.filter (fun b => P a1 b = true)
    have hsplit : (B1.card : ℝ) - d ^ 2 * (B'.card : ℝ) =
        ((B1.card : ℝ) - d * (B0.card : ℝ)) + d * ((B0.card : ℝ) - d * (B'.card : ℝ)) := by ring
    calc |(B1.card : ℝ) - d ^ 2 * (B'.card : ℝ)|
        = |((B1.card : ℝ) - d * (B0.card : ℝ)) + d * ((B0.card : ℝ) - d * (B'.card : ℝ))| := by
          rw [hsplit]
      _ ≤ |(B1.card : ℝ) - d * (B0.card : ℝ)| + |d * ((B0.card : ℝ) - d * (B'.card : ℝ))| :=
          abs_add_le _ _
      _ = |(B1.card : ℝ) - d * (B0.card : ℝ)| + d * |(B0.card : ℝ) - d * (B'.card : ℝ)| := by
          rw [abs_mul, abs_of_nonneg hd0]
      _ ≤ |(B1.card : ℝ) - d * (B0.card : ℝ)| + |(B0.card : ℝ) - d * (B'.card : ℝ)| := by
          have := mul_le_of_le_one_left (abs_nonneg ((B0.card : ℝ) - d * (B'.card : ℝ))) hd1
          linarith
  have h1 : ∑ a0 ∈ A, ∑ a1 ∈ A,
      |(((B'.filter (fun b => P a0 b = true)).filter (fun b => P a1 b = true)).card : ℝ) -
        d * ((B'.filter (fun b => P a0 b = true)).card : ℝ)| ≤
      3 * ε * (A.card : ℝ) ^ 2 * (B.card : ℝ) := by
    calc ∑ a0 ∈ A, ∑ a1 ∈ A,
          |(((B'.filter (fun b => P a0 b = true)).filter (fun b => P a1 b = true)).card : ℝ) -
            d * ((B'.filter (fun b => P a0 b = true)).card : ℝ)|
        ≤ ∑ _a0 ∈ A, (3 * ε * (A.card : ℝ) * (B.card : ℝ)) := by
          apply Finset.sum_le_sum
          intro a0 _
          exact bipReg_sum_abs_deg_sub hreg hε
            (Finset.Subset.trans (Finset.filter_subset _ _) hB')
      _ = (A.card : ℝ) * (3 * ε * (A.card : ℝ) * (B.card : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = 3 * ε * (A.card : ℝ) ^ 2 * (B.card : ℝ) := by ring
  have h2 : ∑ a0 ∈ A, ∑ _a1 ∈ A,
      |((B'.filter (fun b => P a0 b = true)).card : ℝ) - d * (B'.card : ℝ)| ≤
      3 * ε * (A.card : ℝ) ^ 2 * (B.card : ℝ) := by
    calc ∑ a0 ∈ A, ∑ _a1 ∈ A,
          |((B'.filter (fun b => P a0 b = true)).card : ℝ) - d * (B'.card : ℝ)|
        = (A.card : ℝ) * ∑ a0 ∈ A,
            |((B'.filter (fun b => P a0 b = true)).card : ℝ) - d * (B'.card : ℝ)| := by
          simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      _ ≤ (A.card : ℝ) * (3 * ε * (A.card : ℝ) * (B.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (bipReg_sum_abs_deg_sub hreg hε hB') (Nat.cast_nonneg _)
      _ = 3 * ε * (A.card : ℝ) ^ 2 * (B.card : ℝ) := by ring
  calc ∑ a0 ∈ A, ∑ a1 ∈ A,
        |(((B'.filter (fun b => P a0 b = true)).filter (fun b => P a1 b = true)).card : ℝ) -
          d ^ 2 * (B'.card : ℝ)|
      ≤ ∑ a0 ∈ A, ∑ a1 ∈ A,
          (|(((B'.filter (fun b => P a0 b = true)).filter (fun b => P a1 b = true)).card : ℝ) -
            d * ((B'.filter (fun b => P a0 b = true)).card : ℝ)| +
           |((B'.filter (fun b => P a0 b = true)).card : ℝ) - d * (B'.card : ℝ)|) := by
        apply Finset.sum_le_sum
        intro a0 ha0
        apply Finset.sum_le_sum
        intro a1 ha1
        exact hpoint a0 ha0 a1 ha1
    _ = (∑ a0 ∈ A, ∑ a1 ∈ A,
          |(((B'.filter (fun b => P a0 b = true)).filter (fun b => P a1 b = true)).card : ℝ) -
            d * ((B'.filter (fun b => P a0 b = true)).card : ℝ)|) +
        (∑ a0 ∈ A, ∑ _a1 ∈ A,
          |((B'.filter (fun b => P a0 b = true)).card : ℝ) - d * (B'.card : ℝ)|) := by
        simp [Finset.sum_add_distrib]
    _ ≤ 3 * ε * (A.card : ℝ) ^ 2 * (B.card : ℝ) + 3 * ε * (A.card : ℝ) ^ 2 * (B.card : ℝ) :=
        add_le_add h1 h2
    _ = 6 * ε * (A.card : ℝ) ^ 2 * (B.card : ℝ) := by ring

lemma triCount_eq_sum_bipSum (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) :
    triCount P12 P13 P23 U V W =
      ∑ x ∈ U, bipSum P23 (V.filter (fun y => P12 x y = true))
        (W.filter (fun z => P13 x z = true)) := by
  unfold triCount bipSum
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h12 : P12 x y = true
  · rw [if_pos h12, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    cases h13 : P13 x z <;> cases h23 : P23 y z <;> simp [h12]
  · rw [if_neg h12]
    have h12f : P12 x y = false := Bool.eq_false_iff.mpr h12
    simp [h12f]

lemma triCount_approx {P12 : α → β → Bool} {P13 : α → γ → Bool} {P23 : β → γ → Bool}
    {U : Finset α} {V : Finset β} {W : Finset γ} {ε : ℝ}
    (h12 : IsBipReg P12 U V ε) (h13 : IsBipReg P13 U W ε) (h23 : IsBipReg P23 V W ε)
    (hε : 0 ≤ ε) :
    |triCount P12 P13 P23 U V W -
      bipDens P12 U V * bipDens P13 U W * bipDens P23 V W *
        (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ)| ≤
      10 * ε * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) := by
  let d12 := bipDens P12 U V
  let d13 := bipDens P13 U W
  let d23 := bipDens P23 V W
  have hd12_0 : 0 ≤ d12 := bipDens_nonneg P12 U V
  have hd12_1 : d12 ≤ 1 := bipDens_le_one P12 U V
  have hd23_0 : 0 ≤ d23 := bipDens_nonneg P23 V W
  have hd23_1 : d23 ≤ 1 := bipDens_le_one P23 V W
  rw [triCount_eq_sum_bipSum]
  have hconst : d12 * d13 * d23 * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) =
      ∑ _x ∈ U, (d23 * (d12 * (V.card : ℝ)) * (d13 * (W.card : ℝ))) := by
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hconst, ← Finset.sum_sub_distrib]
  have hpoint : ∀ x ∈ U,
      |bipSum P23 (V.filter (fun y => P12 x y = true)) (W.filter (fun z => P13 x z = true)) -
        d23 * (d12 * (V.card : ℝ)) * (d13 * (W.card : ℝ))| ≤
      ε * (V.card : ℝ) * (W.card : ℝ) +
      (W.card : ℝ) * |((V.filter (fun y => P12 x y = true)).card : ℝ) - d12 * (V.card : ℝ)| +
      (V.card : ℝ) * |((W.filter (fun z => P13 x z = true)).card : ℝ) - d13 * (W.card : ℝ)| := by
    intro x _
    let Vx := V.filter (fun y => P12 x y = true)
    let Wx := W.filter (fun z => P13 x z = true)
    have hWx_le : (Wx.card : ℝ) ≤ (W.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    have hsplit : bipSum P23 Vx Wx - d23 * (d12 * (V.card : ℝ)) * (d13 * (W.card : ℝ)) =
        (bipSum P23 Vx Wx - d23 * (Vx.card : ℝ) * (Wx.card : ℝ)) +
        (d23 * ((Vx.card : ℝ) - d12 * (V.card : ℝ)) * (Wx.card : ℝ) +
         d23 * (d12 * (V.card : ℝ)) * ((Wx.card : ℝ) - d13 * (W.card : ℝ))) := by ring
    have ht1 : |bipSum P23 Vx Wx - d23 * (Vx.card : ℝ) * (Wx.card : ℝ)| ≤
        ε * (V.card : ℝ) * (W.card : ℝ) :=
      bipReg_sum_sub_le h23 hε (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have ht2 : |d23 * ((Vx.card : ℝ) - d12 * (V.card : ℝ)) * (Wx.card : ℝ)| ≤
        (W.card : ℝ) * |(Vx.card : ℝ) - d12 * (V.card : ℝ)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hd23_0,
        abs_of_nonneg (a := (Wx.card : ℝ)) (Nat.cast_nonneg _)]
      have h1 : d23 * |(Vx.card : ℝ) - d12 * (V.card : ℝ)| ≤
          |(Vx.card : ℝ) - d12 * (V.card : ℝ)| :=
        mul_le_of_le_one_left (abs_nonneg _) hd23_1
      calc d23 * |(Vx.card : ℝ) - d12 * (V.card : ℝ)| * (Wx.card : ℝ)
          ≤ |(Vx.card : ℝ) - d12 * (V.card : ℝ)| * (W.card : ℝ) :=
            mul_le_mul h1 hWx_le (Nat.cast_nonneg _) (abs_nonneg _)
        _ = (W.card : ℝ) * |(Vx.card : ℝ) - d12 * (V.card : ℝ)| := by ring
    have ht3 : |d23 * (d12 * (V.card : ℝ)) * ((Wx.card : ℝ) - d13 * (W.card : ℝ))| ≤
        (V.card : ℝ) * |(Wx.card : ℝ) - d13 * (W.card : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ d23 * (d12 * (V.card : ℝ)) by positivity)]
      have h1 : d23 * (d12 * (V.card : ℝ)) ≤ (V.card : ℝ) :=
        le_trans (mul_le_of_le_one_left (by positivity) hd23_1)
          (mul_le_of_le_one_left (Nat.cast_nonneg V.card) hd12_1)
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    calc |bipSum P23 Vx Wx - d23 * (d12 * (V.card : ℝ)) * (d13 * (W.card : ℝ))|
        = |(bipSum P23 Vx Wx - d23 * (Vx.card : ℝ) * (Wx.card : ℝ)) +
            (d23 * ((Vx.card : ℝ) - d12 * (V.card : ℝ)) * (Wx.card : ℝ) +
             d23 * (d12 * (V.card : ℝ)) * ((Wx.card : ℝ) - d13 * (W.card : ℝ)))| := by rw [hsplit]
      _ ≤ |bipSum P23 Vx Wx - d23 * (Vx.card : ℝ) * (Wx.card : ℝ)| +
            (|d23 * ((Vx.card : ℝ) - d12 * (V.card : ℝ)) * (Wx.card : ℝ)| +
             |d23 * (d12 * (V.card : ℝ)) * ((Wx.card : ℝ) - d13 * (W.card : ℝ))|) :=
          le_trans (abs_add_le _ _) (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ ε * (V.card : ℝ) * (W.card : ℝ) +
            ((W.card : ℝ) * |(Vx.card : ℝ) - d12 * (V.card : ℝ)| +
             (V.card : ℝ) * |(Wx.card : ℝ) - d13 * (W.card : ℝ)|) :=
          add_le_add ht1 (add_le_add ht2 ht3)
      _ = _ := by ring
  have hs12 : ∑ x ∈ U, |((V.filter (fun y => P12 x y = true)).card : ℝ) - d12 * (V.card : ℝ)| ≤
      3 * ε * (U.card : ℝ) * (V.card : ℝ) :=
    bipReg_sum_abs_deg_sub h12 hε Finset.Subset.rfl
  have hs13 : ∑ x ∈ U, |((W.filter (fun z => P13 x z = true)).card : ℝ) - d13 * (W.card : ℝ)| ≤
      3 * ε * (U.card : ℝ) * (W.card : ℝ) :=
    bipReg_sum_abs_deg_sub h13 hε Finset.Subset.rfl
  calc |∑ x ∈ U, (bipSum P23 (V.filter (fun y => P12 x y = true))
          (W.filter (fun z => P13 x z = true)) -
          d23 * (d12 * (V.card : ℝ)) * (d13 * (W.card : ℝ)))|
      ≤ ∑ x ∈ U, |bipSum P23 (V.filter (fun y => P12 x y = true))
          (W.filter (fun z => P13 x z = true)) -
          d23 * (d12 * (V.card : ℝ)) * (d13 * (W.card : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ U, (ε * (V.card : ℝ) * (W.card : ℝ) +
          (W.card : ℝ) * |((V.filter (fun y => P12 x y = true)).card : ℝ) - d12 * (V.card : ℝ)| +
          (V.card : ℝ) * |((W.filter (fun z => P13 x z = true)).card : ℝ) - d13 * (W.card : ℝ)|) :=
        Finset.sum_le_sum hpoint
    _ = (U.card : ℝ) * (ε * (V.card : ℝ) * (W.card : ℝ)) +
        (W.card : ℝ) * (∑ x ∈ U, |((V.filter (fun y => P12 x y = true)).card : ℝ) -
          d12 * (V.card : ℝ)|) +
        (V.card : ℝ) * (∑ x ∈ U, |((W.filter (fun z => P13 x z = true)).card : ℝ) -
          d13 * (W.card : ℝ)|) := by
        simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    _ ≤ (U.card : ℝ) * (ε * (V.card : ℝ) * (W.card : ℝ)) +
        (W.card : ℝ) * (3 * ε * (U.card : ℝ) * (V.card : ℝ)) +
        (V.card : ℝ) * (3 * ε * (U.card : ℝ) * (W.card : ℝ)) := by
        apply add_le_add
        · apply add_le_add le_rfl
          exact mul_le_mul_of_nonneg_left hs12 (Nat.cast_nonneg _)
        · exact mul_le_mul_of_nonneg_left hs13 (Nat.cast_nonneg _)
    _ = 7 * ε * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) := by ring
    _ ≤ 10 * ε * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) := by
        have : 0 ≤ ε * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) := by positivity
        linarith

def k4Count (P12 : α → β → Bool) (P13 : α → γ → Bool) (P14 : α → δ → Bool)
    (P23 : β → γ → Bool) (P24 : β → δ → Bool) (P34 : γ → δ → Bool)
    (U1 : Finset α) (U2 : Finset β) (U3 : Finset γ) (U4 : Finset δ) : ℝ :=
  ∑ x1 ∈ U1, ∑ x2 ∈ U2, ∑ x3 ∈ U3, ∑ x4 ∈ U4,
    if P12 x1 x2 && P13 x1 x3 && P14 x1 x4 && P23 x2 x3 && P24 x2 x4 && P34 x3 x4
    then (1 : ℝ) else 0

lemma k4Count_eq_sum_sum_bipSum
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P14 : α → δ → Bool)
    (P23 : β → γ → Bool) (P24 : β → δ → Bool) (P34 : γ → δ → Bool)
    (U1 : Finset α) (U2 : Finset β) (U3 : Finset γ) (U4 : Finset δ) :
    k4Count P12 P13 P14 P23 P24 P34 U1 U2 U3 U4 =
      ∑ x1 ∈ U1,
        ∑ x2 ∈ U2.filter (fun y => P12 x1 y = true),
          bipSum P34
            ((U3.filter (fun z => P13 x1 z = true)).filter (fun z => P23 x2 z = true))
            ((U4.filter (fun w => P14 x1 w = true)).filter (fun w => P24 x2 w = true)) := by
  unfold k4Count bipSum
  apply Finset.sum_congr rfl
  intro x1 _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x2 _
  by_cases h12 : P12 x1 x2 = true
  · rw [if_pos h12, Finset.filter_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x3 _
    by_cases h3 : P13 x1 x3 = true ∧ P23 x2 x3 = true
    · rw [if_pos h3, Finset.filter_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x4 _
      cases h14 : P14 x1 x4 <;> cases h24 : P24 x2 x4 <;> cases h34 : P34 x3 x4 <;>
        simp [h12, h3.1, h3.2]
    · rw [if_neg h3]
      apply Finset.sum_eq_zero
      intro x4 _
      cases h13 : P13 x1 x3 <;> cases h23 : P23 x2 x3 <;> simp_all
  · rw [if_neg h12]
    have h12f : P12 x1 x2 = false := Bool.eq_false_iff.mpr h12
    simp [h12f]

lemma k4Count_approx
    {P12 : α → β → Bool} {P13 : α → γ → Bool} {P14 : α → δ → Bool}
    {P23 : β → γ → Bool} {P24 : β → δ → Bool} {P34 : γ → δ → Bool}
    {U1 : Finset α} {U2 : Finset β} {U3 : Finset γ} {U4 : Finset δ} {ε : ℝ}
    (h12 : IsBipReg P12 U1 U2 ε) (h13 : IsBipReg P13 U1 U3 ε) (h14 : IsBipReg P14 U1 U4 ε)
    (h23 : IsBipReg P23 U2 U3 ε) (h24 : IsBipReg P24 U2 U4 ε) (h34 : IsBipReg P34 U3 U4 ε)
    (hε : 0 ≤ ε) :
    |k4Count P12 P13 P14 P23 P24 P34 U1 U2 U3 U4 -
      (bipDens P12 U1 U2 * bipDens P13 U1 U3 * bipDens P14 U1 U4 *
       bipDens P23 U2 U3 * bipDens P24 U2 U4 * bipDens P34 U3 U4) *
      (U1.card : ℝ) * (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ)| ≤
      40 * ε * (U1.card : ℝ) * (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ) := by
  let d12 := bipDens P12 U1 U2
  let d13 := bipDens P13 U1 U3
  let d14 := bipDens P14 U1 U4
  let d23 := bipDens P23 U2 U3
  let d24 := bipDens P24 U2 U4
  let d34 := bipDens P34 U3 U4
  have hd12_0 : 0 ≤ d12 := bipDens_nonneg P12 U1 U2
  have hd12_1 : d12 ≤ 1 := bipDens_le_one P12 U1 U2
  have hd13_0 : 0 ≤ d13 := bipDens_nonneg P13 U1 U3
  have hd13_1 : d13 ≤ 1 := bipDens_le_one P13 U1 U3
  have hd23_0 : 0 ≤ d23 := bipDens_nonneg P23 U2 U3
  have hd23_1 : d23 ≤ 1 := bipDens_le_one P23 U2 U3
  have hd24_0 : 0 ≤ d24 := bipDens_nonneg P24 U2 U4
  have hd24_1 : d24 ≤ 1 := bipDens_le_one P24 U2 U4
  have hd34_0 : 0 ≤ d34 := bipDens_nonneg P34 U3 U4
  have hd34_1 : d34 ≤ 1 := bipDens_le_one P34 U3 U4
  let V1 : α → Finset β := fun x1 => U2.filter (fun y => P12 x1 y = true)
  let W1 : α → Finset γ := fun x1 => U3.filter (fun z => P13 x1 z = true)
  let X1 : α → Finset δ := fun x1 => U4.filter (fun w => P14 x1 w = true)
  have hinner : ∀ x1 ∈ U1,
      |∑ x2 ∈ V1 x1,
          bipSum P34 ((W1 x1).filter (fun z => P23 x2 z = true))
            ((X1 x1).filter (fun w => P24 x2 w = true)) -
        d23 * d24 * d34 * ((V1 x1).card : ℝ) * ((W1 x1).card : ℝ) * ((X1 x1).card : ℝ)| ≤
      7 * ε * (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ) := by
    intro x1 _
    have hV1sub : V1 x1 ⊆ U2 := Finset.filter_subset _ _
    have hW1sub : W1 x1 ⊆ U3 := Finset.filter_subset _ _
    have hX1sub : X1 x1 ⊆ U4 := Finset.filter_subset _ _
    have hV1c : ((V1 x1).card : ℝ) ≤ (U2.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hV1sub)
    have hW1c : ((W1 x1).card : ℝ) ≤ (U3.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hW1sub)
    have hX1c : ((X1 x1).card : ℝ) ≤ (U4.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hX1sub)
    have hc : d23 * d24 * d34 * ((V1 x1).card : ℝ) * ((W1 x1).card : ℝ) * ((X1 x1).card : ℝ) =
        ∑ _x2 ∈ V1 x1, (d34 * (d23 * ((W1 x1).card : ℝ)) * (d24 * ((X1 x1).card : ℝ))) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hc, ← Finset.sum_sub_distrib]
    have hp : ∀ x2 ∈ V1 x1,
        |bipSum P34 ((W1 x1).filter (fun z => P23 x2 z = true))
            ((X1 x1).filter (fun w => P24 x2 w = true)) -
          d34 * (d23 * ((W1 x1).card : ℝ)) * (d24 * ((X1 x1).card : ℝ))| ≤
        ε * (U3.card : ℝ) * (U4.card : ℝ) +
        (U4.card : ℝ) * |(((W1 x1).filter (fun z => P23 x2 z = true)).card : ℝ) -
          d23 * ((W1 x1).card : ℝ)| +
        (U3.card : ℝ) * |(((X1 x1).filter (fun w => P24 x2 w = true)).card : ℝ) -
          d24 * ((X1 x1).card : ℝ)| := by
      intro x2 _
      let W12 := (W1 x1).filter (fun z => P23 x2 z = true)
      let X12 := (X1 x1).filter (fun w => P24 x2 w = true)
      have hX12c : (X12.card : ℝ) ≤ (U4.card : ℝ) :=
        le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) hX1c
      have hsp : bipSum P34 W12 X12 -
            d34 * (d23 * ((W1 x1).card : ℝ)) * (d24 * ((X1 x1).card : ℝ)) =
          (bipSum P34 W12 X12 - d34 * (W12.card : ℝ) * (X12.card : ℝ)) +
          (d34 * ((W12.card : ℝ) - d23 * ((W1 x1).card : ℝ)) * (X12.card : ℝ) +
           d34 * (d23 * ((W1 x1).card : ℝ)) * ((X12.card : ℝ) - d24 * ((X1 x1).card : ℝ))) := by
        ring
      have ha1 : |bipSum P34 W12 X12 - d34 * (W12.card : ℝ) * (X12.card : ℝ)| ≤
          ε * (U3.card : ℝ) * (U4.card : ℝ) :=
        bipReg_sum_sub_le h34 hε (Finset.Subset.trans (Finset.filter_subset _ _) hW1sub)
          (Finset.Subset.trans (Finset.filter_subset _ _) hX1sub)
      have ha2 : |d34 * ((W12.card : ℝ) - d23 * ((W1 x1).card : ℝ)) * (X12.card : ℝ)| ≤
          (U4.card : ℝ) * |(W12.card : ℝ) - d23 * ((W1 x1).card : ℝ)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hd34_0,
          abs_of_nonneg (a := (X12.card : ℝ)) (Nat.cast_nonneg _)]
        calc d34 * |(W12.card : ℝ) - d23 * ((W1 x1).card : ℝ)| * (X12.card : ℝ)
            ≤ |(W12.card : ℝ) - d23 * ((W1 x1).card : ℝ)| * (U4.card : ℝ) :=
              mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) hd34_1) hX12c
                (Nat.cast_nonneg _) (abs_nonneg _)
          _ = (U4.card : ℝ) * |(W12.card : ℝ) - d23 * ((W1 x1).card : ℝ)| := by ring
      have ha3 : |d34 * (d23 * ((W1 x1).card : ℝ)) * ((X12.card : ℝ) - d24 * ((X1 x1).card : ℝ))| ≤
          (U3.card : ℝ) * |(X12.card : ℝ) - d24 * ((X1 x1).card : ℝ)| := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ d34 * (d23 * ((W1 x1).card : ℝ)) by positivity)]
        have hcoef : d34 * (d23 * ((W1 x1).card : ℝ)) ≤ (U3.card : ℝ) :=
          le_trans (mul_le_of_le_one_left (by positivity) hd34_1)
            (le_trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hd23_1) hW1c)
        exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
      calc |bipSum P34 W12 X12 - d34 * (d23 * ((W1 x1).card : ℝ)) * (d24 * ((X1 x1).card : ℝ))|
          = |(bipSum P34 W12 X12 - d34 * (W12.card : ℝ) * (X12.card : ℝ)) +
             (d34 * ((W12.card : ℝ) - d23 * ((W1 x1).card : ℝ)) * (X12.card : ℝ) +
              d34 * (d23 * ((W1 x1).card : ℝ)) * ((X12.card : ℝ) - d24 * ((X1 x1).card : ℝ)))| := by
            rw [hsp]
        _ ≤ |bipSum P34 W12 X12 - d34 * (W12.card : ℝ) * (X12.card : ℝ)| +
            (|d34 * ((W12.card : ℝ) - d23 * ((W1 x1).card : ℝ)) * (X12.card : ℝ)| +
             |d34 * (d23 * ((W1 x1).card : ℝ)) * ((X12.card : ℝ) - d24 * ((X1 x1).card : ℝ))|) :=
            le_trans (abs_add_le _ _) (add_le_add le_rfl (abs_add_le _ _))
        _ ≤ _ := by linarith
    have hs23 : ∑ x2 ∈ V1 x1,
        |(((W1 x1).filter (fun z => P23 x2 z = true)).card : ℝ) - d23 * ((W1 x1).card : ℝ)| ≤
        3 * ε * (U2.card : ℝ) * (U3.card : ℝ) :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hV1sub (fun _ _ _ => abs_nonneg _))
        (bipReg_sum_abs_deg_sub h23 hε hW1sub)
    have hs24 : ∑ x2 ∈ V1 x1,
        |(((X1 x1).filter (fun w => P24 x2 w = true)).card : ℝ) - d24 * ((X1 x1).card : ℝ)| ≤
        3 * ε * (U2.card : ℝ) * (U4.card : ℝ) :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hV1sub (fun _ _ _ => abs_nonneg _))
        (bipReg_sum_abs_deg_sub h24 hε hX1sub)
    calc |∑ x2 ∈ V1 x1, (bipSum P34 ((W1 x1).filter (fun z => P23 x2 z = true))
            ((X1 x1).filter (fun w => P24 x2 w = true)) -
            d34 * (d23 * ((W1 x1).card : ℝ)) * (d24 * ((X1 x1).card : ℝ)))|
        ≤ ∑ x2 ∈ V1 x1, |bipSum P34 ((W1 x1).filter (fun z => P23 x2 z = true))
            ((X1 x1).filter (fun w => P24 x2 w = true)) -
            d34 * (d23 * ((W1 x1).card : ℝ)) * (d24 * ((X1 x1).card : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x2 ∈ V1 x1, (ε * (U3.card : ℝ) * (U4.card : ℝ) +
            (U4.card : ℝ) * |(((W1 x1).filter (fun z => P23 x2 z = true)).card : ℝ) -
              d23 * ((W1 x1).card : ℝ)| +
            (U3.card : ℝ) * |(((X1 x1).filter (fun w => P24 x2 w = true)).card : ℝ) -
              d24 * ((X1 x1).card : ℝ)|) := Finset.sum_le_sum hp
      _ = ((V1 x1).card : ℝ) * (ε * (U3.card : ℝ) * (U4.card : ℝ)) +
          (U4.card : ℝ) * (∑ x2 ∈ V1 x1, |(((W1 x1).filter (fun z => P23 x2 z = true)).card : ℝ) -
            d23 * ((W1 x1).card : ℝ)|) +
          (U3.card : ℝ) * (∑ x2 ∈ V1 x1, |(((X1 x1).filter (fun w => P24 x2 w = true)).card : ℝ) -
            d24 * ((X1 x1).card : ℝ)|) := by
          simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      _ ≤ (U2.card : ℝ) * (ε * (U3.card : ℝ) * (U4.card : ℝ)) +
          (U4.card : ℝ) * (3 * ε * (U2.card : ℝ) * (U3.card : ℝ)) +
          (U3.card : ℝ) * (3 * ε * (U2.card : ℝ) * (U4.card : ℝ)) := by
          apply add_le_add
          · apply add_le_add
            · exact mul_le_mul_of_nonneg_right hV1c (by positivity)
            · exact mul_le_mul_of_nonneg_left hs23 (Nat.cast_nonneg _)
          · exact mul_le_mul_of_nonneg_left hs24 (Nat.cast_nonneg _)
      _ = 7 * ε * (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ) := by ring
  let mid := ∑ x1 ∈ U1, d23 * d24 * d34 * ((V1 x1).card : ℝ) * ((W1 x1).card : ℝ) * ((X1 x1).card : ℝ)
  have hpart1 : |k4Count P12 P13 P14 P23 P24 P34 U1 U2 U3 U4 - mid| ≤
      7 * ε * (U1.card : ℝ) * (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ) := by
    rw [k4Count_eq_sum_sum_bipSum]
    dsimp only [mid]
    rw [← Finset.sum_sub_distrib]
    calc |∑ x1 ∈ U1, (∑ x2 ∈ V1 x1,
            bipSum P34 ((W1 x1).filter (fun z => P23 x2 z = true))
              ((X1 x1).filter (fun w => P24 x2 w = true)) -
            d23 * d24 * d34 * ((V1 x1).card : ℝ) * ((W1 x1).card : ℝ) * ((X1 x1).card : ℝ))|
        ≤ ∑ x1 ∈ U1, |∑ x2 ∈ V1 x1,
            bipSum P34 ((W1 x1).filter (fun z => P23 x2 z = true))
              ((X1 x1).filter (fun w => P24 x2 w = true)) -
            d23 * d24 * d34 * ((V1 x1).card : ℝ) * ((W1 x1).card : ℝ) * ((X1 x1).card : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x1 ∈ U1, (7 * ε * (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ)) :=
          Finset.sum_le_sum hinner
      _ = (U1.card : ℝ) * (7 * ε * (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = 7 * ε * (U1.card : ℝ) * (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ) := by ring
  have hd234_0 : 0 ≤ d23 * d24 * d34 := by positivity
  have hd234_1 : d23 * d24 * d34 ≤ 1 := by
    calc d23 * d24 * d34 ≤ 1 * 1 * 1 :=
          mul_le_mul (mul_le_mul hd23_1 hd24_1 hd24_0 (by norm_num)) hd34_1 hd34_0 (by norm_num)
      _ = 1 := by ring
  have hpart2 : |mid - (d12 * d13 * d14 * d23 * d24 * d34) *
      (U1.card : ℝ) * (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ)| ≤
      9 * ε * (U1.card : ℝ) * (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ) := by
    have htarget : (d12 * d13 * d14 * d23 * d24 * d34) *
        (U1.card : ℝ) * (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ) =
        ∑ _x1 ∈ U1, (d23 * d24 * d34 * (d12 * (U2.card : ℝ)) *
          (d13 * (U3.card : ℝ)) * (d14 * (U4.card : ℝ))) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [htarget]
    dsimp only [mid]
    rw [← Finset.sum_sub_distrib]
    have hp : ∀ x1 ∈ U1,
        |d23 * d24 * d34 * ((V1 x1).card : ℝ) * ((W1 x1).card : ℝ) * ((X1 x1).card : ℝ) -
          d23 * d24 * d34 * (d12 * (U2.card : ℝ)) * (d13 * (U3.card : ℝ)) * (d14 * (U4.card : ℝ))| ≤
        (U3.card : ℝ) * (U4.card : ℝ) * |((V1 x1).card : ℝ) - d12 * (U2.card : ℝ)| +
        (U2.card : ℝ) * (U4.card : ℝ) * |((W1 x1).card : ℝ) - d13 * (U3.card : ℝ)| +
        (U2.card : ℝ) * (U3.card : ℝ) * |((X1 x1).card : ℝ) - d14 * (U4.card : ℝ)| := by
      intro x1 _
      have hW1c : ((W1 x1).card : ℝ) ≤ (U3.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
      have hX1c : ((X1 x1).card : ℝ) ≤ (U4.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
      have hsp :
          d23 * d24 * d34 * ((V1 x1).card : ℝ) * ((W1 x1).card : ℝ) * ((X1 x1).card : ℝ) -
          d23 * d24 * d34 * (d12 * (U2.card : ℝ)) * (d13 * (U3.card : ℝ)) * (d14 * (U4.card : ℝ)) =
          (d23 * d24 * d34) *
            ((((V1 x1).card : ℝ) - d12 * (U2.card : ℝ)) * ((W1 x1).card : ℝ) * ((X1 x1).card : ℝ) +
             ((d12 * (U2.card : ℝ)) * (((W1 x1).card : ℝ) - d13 * (U3.card : ℝ)) * ((X1 x1).card : ℝ) +
              (d12 * (U2.card : ℝ)) * (d13 * (U3.card : ℝ)) * (((X1 x1).card : ℝ) - d14 * (U4.card : ℝ)))) := by
        ring
      rw [hsp, abs_mul, abs_of_nonneg hd234_0]
      refine le_trans (mul_le_of_le_one_left (abs_nonneg _) hd234_1) ?_
      refine le_trans (abs_add_le _ _) ?_
      refine le_trans (add_le_add le_rfl (abs_add_le _ _)) ?_
      have hb1 : |(((V1 x1).card : ℝ) - d12 * (U2.card : ℝ)) * ((W1 x1).card : ℝ) * ((X1 x1).card : ℝ)| ≤
          (U3.card : ℝ) * (U4.card : ℝ) * |((V1 x1).card : ℝ) - d12 * (U2.card : ℝ)| := by
        rw [abs_mul, abs_mul,
          abs_of_nonneg (a := ((W1 x1).card : ℝ)) (Nat.cast_nonneg _),
          abs_of_nonneg (a := ((X1 x1).card : ℝ)) (Nat.cast_nonneg _)]
        have hWX : ((W1 x1).card : ℝ) * ((X1 x1).card : ℝ) ≤ (U3.card : ℝ) * (U4.card : ℝ) :=
          mul_le_mul hW1c hX1c (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        calc |((V1 x1).card : ℝ) - d12 * (U2.card : ℝ)| * ((W1 x1).card : ℝ) * ((X1 x1).card : ℝ)
            = (((W1 x1).card : ℝ) * ((X1 x1).card : ℝ)) * |((V1 x1).card : ℝ) - d12 * (U2.card : ℝ)| := by ring
          _ ≤ (U3.card : ℝ) * (U4.card : ℝ) * |((V1 x1).card : ℝ) - d12 * (U2.card : ℝ)| :=
              mul_le_mul_of_nonneg_right hWX (abs_nonneg _)
      have hb2 : |(d12 * (U2.card : ℝ)) * (((W1 x1).card : ℝ) - d13 * (U3.card : ℝ)) * ((X1 x1).card : ℝ)| ≤
          (U2.card : ℝ) * (U4.card : ℝ) * |((W1 x1).card : ℝ) - d13 * (U3.card : ℝ)| := by
        rw [abs_mul, abs_mul,
          abs_of_nonneg (a := d12 * (U2.card : ℝ)) (by positivity),
          abs_of_nonneg (a := ((X1 x1).card : ℝ)) (Nat.cast_nonneg _)]
        have hUX : (d12 * (U2.card : ℝ)) * ((X1 x1).card : ℝ) ≤ (U2.card : ℝ) * (U4.card : ℝ) :=
          mul_le_mul (mul_le_of_le_one_left (Nat.cast_nonneg _) hd12_1) hX1c
            (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        calc d12 * (U2.card : ℝ) * |((W1 x1).card : ℝ) - d13 * (U3.card : ℝ)| * ((X1 x1).card : ℝ)
            = ((d12 * (U2.card : ℝ)) * ((X1 x1).card : ℝ)) * |((W1 x1).card : ℝ) - d13 * (U3.card : ℝ)| := by ring
          _ ≤ (U2.card : ℝ) * (U4.card : ℝ) * |((W1 x1).card : ℝ) - d13 * (U3.card : ℝ)| :=
              mul_le_mul_of_nonneg_right hUX (abs_nonneg _)
      have hb3 : |(d12 * (U2.card : ℝ)) * (d13 * (U3.card : ℝ)) * (((X1 x1).card : ℝ) - d14 * (U4.card : ℝ))| ≤
          (U2.card : ℝ) * (U3.card : ℝ) * |((X1 x1).card : ℝ) - d14 * (U4.card : ℝ)| := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ (d12 * (U2.card : ℝ)) * (d13 * (U3.card : ℝ)) by positivity)]
        have hU23 : (d12 * (U2.card : ℝ)) * (d13 * (U3.card : ℝ)) ≤ (U2.card : ℝ) * (U3.card : ℝ) :=
          mul_le_mul (mul_le_of_le_one_left (Nat.cast_nonneg _) hd12_1)
            (mul_le_of_le_one_left (Nat.cast_nonneg _) hd13_1) (by positivity) (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right hU23 (abs_nonneg _)
      linarith
    have hs12 : ∑ x1 ∈ U1, |((V1 x1).card : ℝ) - d12 * (U2.card : ℝ)| ≤
        3 * ε * (U1.card : ℝ) * (U2.card : ℝ) :=
      bipReg_sum_abs_deg_sub h12 hε Finset.Subset.rfl
    have hs13 : ∑ x1 ∈ U1, |((W1 x1).card : ℝ) - d13 * (U3.card : ℝ)| ≤
        3 * ε * (U1.card : ℝ) * (U3.card : ℝ) :=
      bipReg_sum_abs_deg_sub h13 hε Finset.Subset.rfl
    have hs14 : ∑ x1 ∈ U1, |((X1 x1).card : ℝ) - d14 * (U4.card : ℝ)| ≤
        3 * ε * (U1.card : ℝ) * (U4.card : ℝ) :=
      bipReg_sum_abs_deg_sub h14 hε Finset.Subset.rfl
    calc |∑ x1 ∈ U1, (d23 * d24 * d34 * ((V1 x1).card : ℝ) * ((W1 x1).card : ℝ) * ((X1 x1).card : ℝ) -
            d23 * d24 * d34 * (d12 * (U2.card : ℝ)) * (d13 * (U3.card : ℝ)) * (d14 * (U4.card : ℝ)))|
        ≤ ∑ x1 ∈ U1, |d23 * d24 * d34 * ((V1 x1).card : ℝ) * ((W1 x1).card : ℝ) * ((X1 x1).card : ℝ) -
            d23 * d24 * d34 * (d12 * (U2.card : ℝ)) * (d13 * (U3.card : ℝ)) * (d14 * (U4.card : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x1 ∈ U1, ((U3.card : ℝ) * (U4.card : ℝ) * |((V1 x1).card : ℝ) - d12 * (U2.card : ℝ)| +
            (U2.card : ℝ) * (U4.card : ℝ) * |((W1 x1).card : ℝ) - d13 * (U3.card : ℝ)| +
            (U2.card : ℝ) * (U3.card : ℝ) * |((X1 x1).card : ℝ) - d14 * (U4.card : ℝ)|) :=
          Finset.sum_le_sum hp
      _ = (U3.card : ℝ) * (U4.card : ℝ) * (∑ x1 ∈ U1, |((V1 x1).card : ℝ) - d12 * (U2.card : ℝ)|) +
          (U2.card : ℝ) * (U4.card : ℝ) * (∑ x1 ∈ U1, |((W1 x1).card : ℝ) - d13 * (U3.card : ℝ)|) +
          (U2.card : ℝ) * (U3.card : ℝ) * (∑ x1 ∈ U1, |((X1 x1).card : ℝ) - d14 * (U4.card : ℝ)|) := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (U3.card : ℝ) * (U4.card : ℝ) * (3 * ε * (U1.card : ℝ) * (U2.card : ℝ)) +
          (U2.card : ℝ) * (U4.card : ℝ) * (3 * ε * (U1.card : ℝ) * (U3.card : ℝ)) +
          (U2.card : ℝ) * (U3.card : ℝ) * (3 * ε * (U1.card : ℝ) * (U4.card : ℝ)) := by
          apply add_le_add
          · apply add_le_add
            · exact mul_le_mul_of_nonneg_left hs12 (by positivity)
            · exact mul_le_mul_of_nonneg_left hs13 (by positivity)
          · exact mul_le_mul_of_nonneg_left hs14 (by positivity)
      _ = 9 * ε * (U1.card : ℝ) * (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ) := by ring
  have htri := abs_sub_le (k4Count P12 P13 P14 P23 P24 P34 U1 U2 U3 U4) mid
    ((d12 * d13 * d14 * d23 * d24 * d34) *
      (U1.card : ℝ) * (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ))
  have hnonneg : 0 ≤ ε * (U1.card : ℝ) * (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ) := by
    positivity
  linarith


lemma octCommonNbr_approx
    {P14 : α → δ → Bool} {P24 : β → δ → Bool} {P34 : γ → δ → Bool}
    {U : Finset α} {V : Finset β} {W : Finset γ} {X : Finset δ} {ε : ℝ}
    (h14 : IsBipReg P14 U X ε) (h24 : IsBipReg P24 V X ε) (h34 : IsBipReg P34 W X ε)
    (hε : 0 ≤ ε) :
    ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
      |((X.filter (fun w =>
          (P14 x0 w && P14 x1 w && P24 y0 w && P24 y1 w && P34 z0 w && P34 z1 w) = true)).card : ℝ) -
        ((bipDens P14 U X) ^ 2 * (bipDens P24 V X) ^ 2 * (bipDens P34 W X) ^ 2) * (X.card : ℝ)| ≤
      18 * ε * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) := by
  let d14 := bipDens P14 U X
  let d24 := bipDens P24 V X
  let d34 := bipDens P34 W X
  have hd14_0 : 0 ≤ d14 := bipDens_nonneg P14 U X
  have hd24_0 : 0 ≤ d24 := bipDens_nonneg P24 V X
  have hd24_1 : d24 ≤ 1 := bipDens_le_one P24 V X
  have hd34_0 : 0 ≤ d34 := bipDens_nonneg P34 W X
  have hd34_1 : d34 ≤ 1 := bipDens_le_one P34 W X
  have hd24_2 : d24 ^ 2 ≤ 1 := by nlinarith
  have hd34_2 : d34 ^ 2 ≤ 1 := by nlinarith
  let X2 : α → α → Finset δ := fun x0 x1 =>
    (X.filter (fun w => P14 x0 w = true)).filter (fun w => P14 x1 w = true)
  let X4 : α → α → β → β → Finset δ := fun x0 x1 y0 y1 =>
    ((X2 x0 x1).filter (fun w => P24 y0 w = true)).filter (fun w => P24 y1 w = true)
  let X6 : α → α → β → β → γ → γ → Finset δ := fun x0 x1 y0 y1 z0 z1 =>
    ((X4 x0 x1 y0 y1).filter (fun w => P34 z0 w = true)).filter (fun w => P34 z1 w = true)
  have hX6eq : ∀ x0 x1 y0 y1 z0 z1,
      X.filter (fun w =>
        (P14 x0 w && P14 x1 w && P24 y0 w && P24 y1 w && P34 z0 w && P34 z1 w) = true) =
      X6 x0 x1 y0 y1 z0 z1 := by
    intro x0 x1 y0 y1 z0 z1
    ext w
    simp only [X6, X4, X2, Finset.mem_filter, Bool.and_eq_true]
    tauto
  have hpt : ∀ x0 x1 y0 y1 z0 z1,
      |((X6 x0 x1 y0 y1 z0 z1).card : ℝ) - (d14 ^ 2 * d24 ^ 2 * d34 ^ 2) * (X.card : ℝ)| ≤
      |((X6 x0 x1 y0 y1 z0 z1).card : ℝ) - d34 ^ 2 * ((X4 x0 x1 y0 y1).card : ℝ)| +
      |((X4 x0 x1 y0 y1).card : ℝ) - d24 ^ 2 * ((X2 x0 x1).card : ℝ)| +
      |((X2 x0 x1).card : ℝ) - d14 ^ 2 * (X.card : ℝ)| := by
    intro x0 x1 y0 y1 z0 z1
    have hsp :
        ((X6 x0 x1 y0 y1 z0 z1).card : ℝ) - (d14 ^ 2 * d24 ^ 2 * d34 ^ 2) * (X.card : ℝ) =
        (((X6 x0 x1 y0 y1 z0 z1).card : ℝ) - d34 ^ 2 * ((X4 x0 x1 y0 y1).card : ℝ)) +
        (d34 ^ 2 * (((X4 x0 x1 y0 y1).card : ℝ) - d24 ^ 2 * ((X2 x0 x1).card : ℝ)) +
         (d34 ^ 2 * d24 ^ 2) * (((X2 x0 x1).card : ℝ) - d14 ^ 2 * (X.card : ℝ))) := by ring
    have hb2 : |d34 ^ 2 * (((X4 x0 x1 y0 y1).card : ℝ) - d24 ^ 2 * ((X2 x0 x1).card : ℝ))| ≤
        |((X4 x0 x1 y0 y1).card : ℝ) - d24 ^ 2 * ((X2 x0 x1).card : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ d34 ^ 2 by positivity)]
      exact mul_le_of_le_one_left (abs_nonneg _) hd34_2
    have hb3 : |(d34 ^ 2 * d24 ^ 2) * (((X2 x0 x1).card : ℝ) - d14 ^ 2 * (X.card : ℝ))| ≤
        |((X2 x0 x1).card : ℝ) - d14 ^ 2 * (X.card : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ d34 ^ 2 * d24 ^ 2 by positivity)]
      have hle1 : d34 ^ 2 * d24 ^ 2 ≤ 1 := by
        calc d34 ^ 2 * d24 ^ 2 ≤ 1 * 1 := mul_le_mul hd34_2 hd24_2 (by positivity) (by norm_num)
          _ = 1 := one_mul 1
      exact mul_le_of_le_one_left (abs_nonneg _) hle1
    calc |((X6 x0 x1 y0 y1 z0 z1).card : ℝ) - (d14 ^ 2 * d24 ^ 2 * d34 ^ 2) * (X.card : ℝ)|
        = |(((X6 x0 x1 y0 y1 z0 z1).card : ℝ) - d34 ^ 2 * ((X4 x0 x1 y0 y1).card : ℝ)) +
           (d34 ^ 2 * (((X4 x0 x1 y0 y1).card : ℝ) - d24 ^ 2 * ((X2 x0 x1).card : ℝ)) +
            (d34 ^ 2 * d24 ^ 2) * (((X2 x0 x1).card : ℝ) - d14 ^ 2 * (X.card : ℝ)))| := by
          rw [hsp]
      _ ≤ |((X6 x0 x1 y0 y1 z0 z1).card : ℝ) - d34 ^ 2 * ((X4 x0 x1 y0 y1).card : ℝ)| +
          (|d34 ^ 2 * (((X4 x0 x1 y0 y1).card : ℝ) - d24 ^ 2 * ((X2 x0 x1).card : ℝ))| +
           |(d34 ^ 2 * d24 ^ 2) * (((X2 x0 x1).card : ℝ) - d14 ^ 2 * (X.card : ℝ))|) :=
          le_trans (abs_add_le _ _) (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ _ := by linarith
  have hS3 : ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
      |((X6 x0 x1 y0 y1 z0 z1).card : ℝ) - d34 ^ 2 * ((X4 x0 x1 y0 y1).card : ℝ)| ≤
      6 * ε * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) := by
    calc ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
          |((X6 x0 x1 y0 y1 z0 z1).card : ℝ) - d34 ^ 2 * ((X4 x0 x1 y0 y1).card : ℝ)|
        ≤ ∑ _x0 ∈ U, ∑ _x1 ∈ U, ∑ _y0 ∈ V, ∑ _y1 ∈ V,
            (6 * ε * (W.card : ℝ) ^ 2 * (X.card : ℝ)) := by
          apply Finset.sum_le_sum; intro x0 _
          apply Finset.sum_le_sum; intro x1 _
          apply Finset.sum_le_sum; intro y0 _
          apply Finset.sum_le_sum; intro y1 _
          have hsub : X4 x0 x1 y0 y1 ⊆ X :=
            Finset.Subset.trans (Finset.filter_subset _ _)
              (Finset.Subset.trans (Finset.filter_subset _ _)
                (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)))
          exact bipReg_two_step_abs_sum h34 hε hsub
      _ = 6 * ε * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
  have hS2 : ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ _z0 ∈ W, ∑ _z1 ∈ W,
      |((X4 x0 x1 y0 y1).card : ℝ) - d24 ^ 2 * ((X2 x0 x1).card : ℝ)| ≤
      6 * ε * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) := by
    calc ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ _z0 ∈ W, ∑ _z1 ∈ W,
          |((X4 x0 x1 y0 y1).card : ℝ) - d24 ^ 2 * ((X2 x0 x1).card : ℝ)|
        = (W.card : ℝ) ^ 2 * ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V,
            |((X4 x0 x1 y0 y1).card : ℝ) - d24 ^ 2 * ((X2 x0 x1).card : ℝ)| := by
          simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, sq, mul_assoc]
      _ ≤ (W.card : ℝ) ^ 2 * ∑ _x0 ∈ U, ∑ _x1 ∈ U, (6 * ε * (V.card : ℝ) ^ 2 * (X.card : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro x0 _
          apply Finset.sum_le_sum; intro x1 _
          have hsub : X2 x0 x1 ⊆ X :=
            Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          exact bipReg_two_step_abs_sum h24 hε hsub
      _ = 6 * ε * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
  have hS1 : ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ _y0 ∈ V, ∑ _y1 ∈ V, ∑ _z0 ∈ W, ∑ _z1 ∈ W,
      |((X2 x0 x1).card : ℝ) - d14 ^ 2 * (X.card : ℝ)| ≤
      6 * ε * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) := by
    calc ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ _y0 ∈ V, ∑ _y1 ∈ V, ∑ _z0 ∈ W, ∑ _z1 ∈ W,
          |((X2 x0 x1).card : ℝ) - d14 ^ 2 * (X.card : ℝ)|
        = ((V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2) * ∑ x0 ∈ U, ∑ x1 ∈ U,
            |((X2 x0 x1).card : ℝ) - d14 ^ 2 * (X.card : ℝ)| := by
          simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, sq, mul_assoc]
      _ ≤ ((V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2) * (6 * ε * (U.card : ℝ) ^ 2 * (X.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (bipReg_two_step_abs_sum h14 hε Finset.Subset.rfl) (by positivity)
      _ = 6 * ε * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) := by ring
  calc ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
        |((X.filter (fun w =>
            (P14 x0 w && P14 x1 w && P24 y0 w && P24 y1 w && P34 z0 w && P34 z1 w) = true)).card : ℝ) -
          (d14 ^ 2 * d24 ^ 2 * d34 ^ 2) * (X.card : ℝ)|
      = ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
          |((X6 x0 x1 y0 y1 z0 z1).card : ℝ) - (d14 ^ 2 * d24 ^ 2 * d34 ^ 2) * (X.card : ℝ)| := by
        simp_rw [hX6eq]
    _ ≤ ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
          (|((X6 x0 x1 y0 y1 z0 z1).card : ℝ) - d34 ^ 2 * ((X4 x0 x1 y0 y1).card : ℝ)| +
           |((X4 x0 x1 y0 y1).card : ℝ) - d24 ^ 2 * ((X2 x0 x1).card : ℝ)| +
           |((X2 x0 x1).card : ℝ) - d14 ^ 2 * (X.card : ℝ)|) := by
        apply Finset.sum_le_sum; intro x0 _
        apply Finset.sum_le_sum; intro x1 _
        apply Finset.sum_le_sum; intro y0 _
        apply Finset.sum_le_sum; intro y1 _
        apply Finset.sum_le_sum; intro z0 _
        apply Finset.sum_le_sum; intro z1 _
        exact hpt x0 x1 y0 y1 z0 z1
    _ = (∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
          |((X6 x0 x1 y0 y1 z0 z1).card : ℝ) - d34 ^ 2 * ((X4 x0 x1 y0 y1).card : ℝ)|) +
        (∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ _z0 ∈ W, ∑ _z1 ∈ W,
          |((X4 x0 x1 y0 y1).card : ℝ) - d24 ^ 2 * ((X2 x0 x1).card : ℝ)|) +
        (∑ x0 ∈ U, ∑ x1 ∈ U, ∑ _y0 ∈ V, ∑ _y1 ∈ V, ∑ _z0 ∈ W, ∑ _z1 ∈ W,
          |((X2 x0 x1).card : ℝ) - d14 ^ 2 * (X.card : ℝ)|) := by
        simp [Finset.sum_add_distrib]
    _ ≤ 6 * ε * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) +
        6 * ε * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) +
        6 * ε * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) :=
        add_le_add (add_le_add hS3 hS2) hS1
    _ = 18 * ε * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) := by ring

end BipartiteCounting

section HypergraphCounting

variable {α β γ δ : Type*}

/- ### Section 2.0: Elementary algebraic, Cauchy-Schwarz, and averaging helpers -/

private lemma le_of_sq_le_sq_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hlt
  push Not at hlt
  nlinarith

private lemma le_of_pow8_le_pow8 {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 8 ≤ y ^ 8) : x ≤ y := by
  have h4 : (x ^ 4) ^ 2 ≤ (y ^ 4) ^ 2 := by
    have e1 : (x ^ 4) ^ 2 = x ^ 8 := by ring
    have e2 : (y ^ 4) ^ 2 = y ^ 8 := by ring
    linarith
  have h4' : x ^ 4 ≤ y ^ 4 := le_of_sq_le_sq_nonneg (pow_nonneg hy 4) h4
  have h2 : (x ^ 2) ^ 2 ≤ (y ^ 2) ^ 2 := by
    have e1 : (x ^ 2) ^ 2 = x ^ 4 := by ring
    have e2 : (y ^ 2) ^ 2 = y ^ 4 := by ring
    linarith
  have h2' : x ^ 2 ≤ y ^ 2 := le_of_sq_le_sq_nonneg (pow_nonneg hy 2) h2
  exact le_of_sq_le_sq_nonneg hy h2'


private lemma cs_sum {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have ht1 : ∑ i ∈ s, ∑ j ∈ s, (a i * b j) ^ 2 = (∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) := by
    simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  have ht3 : ∑ i ∈ s, ∑ j ∈ s, (a j * b i) ^ 2 = (∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) := by
    rw [Finset.sum_comm]
    simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  have ht2 : ∑ i ∈ s, ∑ j ∈ s, 2 * (a i * b j) * (a j * b i) = 2 * (∑ i ∈ s, a i * b i) ^ 2 := by
    have hEq : ∀ i j, 2 * (a i * b j) * (a j * b i) = 2 * ((a i * b i) * (a j * b j)) :=
      fun _ _ => by ring
    simp_rw [hEq, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
      2 * ((∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) := by
    have hsub : ∀ i j, (a i * b j - a j * b i) ^ 2 =
        (a i * b j) ^ 2 - 2 * (a i * b j) * (a j * b i) + (a j * b i) ^ 2 := fun _ _ => by ring
    simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [ht1, ht2, ht3]
    ring
  linarith

private lemma cs_sum2 {ι1 ι2 : Type*} (s1 : Finset ι1) (s2 : Finset ι2)
    (a b : ι1 → ι2 → ℝ) :
    (∑ i1 ∈ s1, ∑ i2 ∈ s2, a i1 i2 * b i1 i2) ^ 2 ≤
      (∑ i1 ∈ s1, ∑ i2 ∈ s2, a i1 i2 ^ 2) * (∑ i1 ∈ s1, ∑ i2 ∈ s2, b i1 i2 ^ 2) := by
  have h := cs_sum (s1 ×ˢ s2) (fun p => a p.1 p.2) (fun p => b p.1 p.2)
  simpa only [Finset.sum_product] using h

private lemma cs_sum3 {ι1 ι2 ι3 : Type*} (s1 : Finset ι1) (s2 : Finset ι2) (s3 : Finset ι3)
    (a b : ι1 → ι2 → ι3 → ℝ) :
    (∑ i1 ∈ s1, ∑ i2 ∈ s2, ∑ i3 ∈ s3, a i1 i2 i3 * b i1 i2 i3) ^ 2 ≤
      (∑ i1 ∈ s1, ∑ i2 ∈ s2, ∑ i3 ∈ s3, a i1 i2 i3 ^ 2) *
      (∑ i1 ∈ s1, ∑ i2 ∈ s2, ∑ i3 ∈ s3, b i1 i2 i3 ^ 2) := by
  have h := cs_sum ((s1 ×ˢ s2) ×ˢ s3)
    (fun p => a p.1.1 p.1.2 p.2) (fun p => b p.1.1 p.1.2 p.2)
  simpa only [Finset.sum_product] using h

private lemma cs_sum4 {ι1 ι2 ι3 ι4 : Type*}
    (s1 : Finset ι1) (s2 : Finset ι2) (s3 : Finset ι3) (s4 : Finset ι4)
    (a b : ι1 → ι2 → ι3 → ι4 → ℝ) :
    (∑ i1 ∈ s1, ∑ i2 ∈ s2, ∑ i3 ∈ s3, ∑ i4 ∈ s4, a i1 i2 i3 i4 * b i1 i2 i3 i4) ^ 2 ≤
      (∑ i1 ∈ s1, ∑ i2 ∈ s2, ∑ i3 ∈ s3, ∑ i4 ∈ s4, a i1 i2 i3 i4 ^ 2) *
      (∑ i1 ∈ s1, ∑ i2 ∈ s2, ∑ i3 ∈ s3, ∑ i4 ∈ s4, b i1 i2 i3 i4 ^ 2) := by
  have h := cs_sum (((s1 ×ˢ s2) ×ˢ s3) ×ˢ s4)
    (fun p => a p.1.1.1 p.1.1.2 p.1.2 p.2) (fun p => b p.1.1.1 p.1.1.2 p.1.2 p.2)
  simpa only [Finset.sum_product] using h

private lemma ite_sum_zero {ι : Type*} (p : Prop) [Decidable p] (s : Finset ι) (f : ι → ℝ) :
    (if p then ∑ i ∈ s, f i else 0) = ∑ i ∈ s, if p then f i else 0 := by
  split_ifs <;> simp

private lemma ite_ite_and (b1 b2 : Bool) (r : ℝ) :
    (if b1 = true then if b2 = true then r else 0 else 0) =
    if (b1 && b2) = true then r else 0 := by
  cases b1 <;> cases b2 <;> simp

private lemma ite_bool_true {τ : Type*} (a b : τ) :
    (if (true : Bool) = true then a else b) = a := rfl

private lemma ite_bool_false {τ : Type*} (a b : τ) :
    (if (false : Bool) = true then a else b) = b := rfl

private lemma pow4_nonneg (x : ℝ) : 0 ≤ x ^ 4 := by
  have h : x ^ 4 = (x ^ 2) ^ 2 := by ring
  rw [h]
  exact sq_nonneg _


private lemma bool_filter6_prod (b12 b13 b14 b23 b24 b34 : Bool) (r0 r12 r13 r23 : ℝ) :
    (if b14 = true then if b24 = true then if b34 = true then
      r0 * (if b12 = true then r12 else 0) * (if b13 = true then r13 else 0) *
        (if b23 = true then r23 else 0)
    else 0 else 0 else 0) =
    if (b12 && b13 && b14 && b23 && b24 && b34) = true then r0 * r12 * r13 * r23 else 0 := by
  cases b14; · simp
  cases b24; · simp
  cases b34; · simp
  cases b12; · simp
  cases b13; · simp
  cases b23 <;> simp

private lemma bool_filter3_sq (b12 b14 b24 : Bool) :
    (if b14 = true then if b24 = true then (if b12 = true then (1 : ℝ) else 0) ^ 2 else 0 else 0) =
    if (b12 && b14 && b24) = true then (1 : ℝ) else 0 := by
  cases b14; · simp
  cases b24; · simp
  cases b12 <;> simp

private lemma bool_filter5_sq (b14 b130 b131 b340 b341 : Bool) :
    (if b14 = true then if b340 = true then if b341 = true then
      (if b130 = true then (1 : ℝ) else 0) ^ 2 * (if b131 = true then (1 : ℝ) else 0) ^ 2
    else 0 else 0 else 0) =
    if (b14 && b130 && b131 && b340 && b341) = true then (1 : ℝ) else 0 := by
  cases b14; · simp
  cases b340; · simp
  cases b341; · simp
  cases b130; · simp
  cases b131 <;> simp

private lemma bool_filter8_sq (b1 b2 b3 b4 c1 c2 c3 c4 : Bool) :
    (if c1 = true then if c2 = true then if c3 = true then if c4 = true then
      (if b1 = true then (1 : ℝ) else 0) ^ 2 *
      (if b2 = true then (1 : ℝ) else 0) ^ 2 *
      (if b3 = true then (1 : ℝ) else 0) ^ 2 *
      (if b4 = true then (1 : ℝ) else 0) ^ 2
    else 0 else 0 else 0 else 0) =
    if (b1 && b2 && b3 && b4 && c1 && c2 && c3 && c4) = true then (1 : ℝ) else 0 := by
  cases c1; · simp
  cases c2; · simp
  cases c3; · simp
  cases c4; · simp
  cases b1; · simp
  cases b2; · simp
  cases b3; · simp
  cases b4 <;> simp


private lemma sum_swap_1_4 {ι1 ι2 ι3 ι4 ι5 : Type*}
    (s : Finset ι1) (t1 : Finset ι2) (t2 : Finset ι3) (t3 : Finset ι4) (t4 : Finset ι5)
    (f : ι1 → ι2 → ι3 → ι4 → ι5 → ℝ) :
    (∑ x ∈ s, ∑ y0 ∈ t1, ∑ y1 ∈ t2, ∑ z0 ∈ t3, ∑ z1 ∈ t4, f x y0 y1 z0 z1) =
    ∑ y0 ∈ t1, ∑ y1 ∈ t2, ∑ z0 ∈ t3, ∑ z1 ∈ t4, ∑ x ∈ s, f x y0 y1 z0 z1 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y0 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z0 _ => ?_
  rw [Finset.sum_comm]

private lemma sum_swap_2_4 {ι1 ι2 ι3 ι4 ι5 ι6 : Type*}
    (s1 : Finset ι1) (s2 : Finset ι2)
    (t1 : Finset ι3) (t2 : Finset ι4) (t3 : Finset ι5) (t4 : Finset ι6)
    (f : ι1 → ι2 → ι3 → ι4 → ι5 → ι6 → ℝ) :
    (∑ x0 ∈ s1, ∑ x1 ∈ s2, ∑ y0 ∈ t1, ∑ y1 ∈ t2, ∑ z0 ∈ t3, ∑ z1 ∈ t4, f x0 x1 y0 y1 z0 z1) =
    ∑ y0 ∈ t1, ∑ y1 ∈ t2, ∑ z0 ∈ t3, ∑ z1 ∈ t4, ∑ x0 ∈ s1, ∑ x1 ∈ s2, f x0 x1 y0 y1 z0 z1 := by
  have h1 : ∀ x0 ∈ s1,
      (∑ x1 ∈ s2, ∑ y0 ∈ t1, ∑ y1 ∈ t2, ∑ z0 ∈ t3, ∑ z1 ∈ t4, f x0 x1 y0 y1 z0 z1) =
      ∑ y0 ∈ t1, ∑ y1 ∈ t2, ∑ z0 ∈ t3, ∑ z1 ∈ t4, ∑ x1 ∈ s2, f x0 x1 y0 y1 z0 z1 :=
    fun x0 _ => sum_swap_1_4 s2 t1 t2 t3 t4 (f x0)
  rw [Finset.sum_congr rfl h1]
  exact sum_swap_1_4 s1 t1 t2 t3 t4 (fun x0 y0 y1 z0 z1 => ∑ x1 ∈ s2, f x0 x1 y0 y1 z0 z1)

private lemma sum_swap_1_2 {ι1 ι2 ι3 : Type*}
    (s : Finset ι1) (t1 : Finset ι2) (t2 : Finset ι3)
    (f : ι1 → ι2 → ι3 → ℝ) :
    (∑ x ∈ s, ∑ y ∈ t1, ∑ z ∈ t2, f x y z) = ∑ y ∈ t1, ∑ z ∈ t2, ∑ x ∈ s, f x y z := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]

private lemma sum_swap_2_2 {ι1 ι2 ι3 ι4 : Type*}
    (s1 : Finset ι1) (s2 : Finset ι2) (t1 : Finset ι3) (t2 : Finset ι4)
    (f : ι1 → ι2 → ι3 → ι4 → ℝ) :
    (∑ y0 ∈ s1, ∑ y1 ∈ s2, ∑ z0 ∈ t1, ∑ z1 ∈ t2, f y0 y1 z0 z1) =
    ∑ z0 ∈ t1, ∑ z1 ∈ t2, ∑ y0 ∈ s1, ∑ y1 ∈ s2, f y0 y1 z0 z1 := by
  have h1 : ∀ y0 ∈ s1,
      (∑ y1 ∈ s2, ∑ z0 ∈ t1, ∑ z1 ∈ t2, f y0 y1 z0 z1) =
      ∑ z0 ∈ t1, ∑ z1 ∈ t2, ∑ y1 ∈ s2, f y0 y1 z0 z1 :=
    fun y0 _ => sum_swap_1_2 s2 t1 t2 (f y0)
  rw [Finset.sum_congr rfl h1]
  exact sum_swap_1_2 s1 t1 t2 (fun y0 z0 z1 => ∑ y1 ∈ s2, f y0 y1 z0 z1)


lemma bipDens_flip (P : α → β → Bool) (A : Finset α) (B : Finset β) :
    bipDens (fun b a => P a b) B A = bipDens P A B := by
  unfold bipDens bipSum
  rw [Finset.sum_comm, mul_comm (B.card : ℝ)]

lemma triCount_nonneg (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) :
    0 ≤ triCount P12 P13 P23 U V W := by
  unfold triCount
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma triEdgeCount_nonneg (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) :
    0 ≤ triEdgeCount H P12 P13 P23 U V W := by
  unfold triEdgeCount
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma triEdgeCount_le_triCount (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) :
    triEdgeCount H P12 P13 P23 U V W ≤ triCount P12 P13 P23 U V W := by
  unfold triEdgeCount triCount
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
  cases H x y z <;> cases P12 x y <;> cases P13 x z <;> cases P23 y z <;> norm_num

lemma triDens_nonneg (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) :
    0 ≤ triDens H P12 P13 P23 U V W :=
  div_nonneg (triEdgeCount_nonneg H P12 P13 P23 U V W) (triCount_nonneg P12 P13 P23 U V W)

lemma triDens_le_one (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) :
    triDens H P12 P13 P23 U V W ≤ 1 := by
  unfold triDens
  by_cases h0 : triCount P12 P13 P23 U V W = 0
  · rw [h0, div_zero]; norm_num
  · have hpos : 0 < triCount P12 P13 P23 U V W :=
      lt_of_le_of_ne (triCount_nonneg P12 P13 P23 U V W) (Ne.symm h0)
    exact (div_le_one hpos).mpr (triEdgeCount_le_triCount H P12 P13 P23 U V W)


lemma octSum_eq_sum_sq (f : α → β → γ → ℝ) (U : Finset α) (V : Finset β) (W : Finset γ) :
    octSum f U V W =
      ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V,
        (∑ z ∈ W, f x0 y0 z * f x0 y1 z * f x1 y0 z * f x1 y1 z) ^ 2 := by
  unfold octSum
  refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ =>
    Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun y1 _ => ?_
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z0 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z1 _ => ?_
  ring

lemma octSum_nonneg (f : α → β → γ → ℝ) (U : Finset α) (V : Finset β) (W : Finset γ) :
    0 ≤ octSum f U V W := by
  rw [octSum_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _


/- ### Section 2.3: 3-step Cauchy-Schwarz (`oct_inner_le`) and 8th-power Hoelder (`hoelder_8`) -/

theorem oct_inner_le (f : α → β → γ → ℝ)
    (g12 : α → β → ℝ) (g13 : α → γ → ℝ) (g23 : β → γ → ℝ)
    (u12 : α → β → ℝ) (u13 : α → γ → ℝ) (u23 : β → γ → ℝ)
    (U : Finset α) (V : Finset β) (W : Finset γ)
    (h12 : ∀ x ∈ U, ∀ y ∈ V, |g12 x y| ≤ u12 x y)
    (h13 : ∀ x ∈ U, ∀ z ∈ W, |g13 x z| ≤ u13 x z)
    (h23 : ∀ y ∈ V, ∀ z ∈ W, |g23 y z| ≤ u23 y z) :
    (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W, f x y z * g12 x y * g13 x z * g23 y z) ^ 8 ≤
      (∑ x ∈ U, ∑ y ∈ V, (u12 x y) ^ 2) ^ 4 *
      (∑ x ∈ U, ∑ z0 ∈ W, ∑ z1 ∈ W, u13 x z0 ^ 2 * u13 x z1 ^ 2) ^ 2 *
      (∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
        u23 y0 z0 ^ 2 * u23 y0 z1 ^ 2 * u23 y1 z0 ^ 2 * u23 y1 z1 ^ 2) *
      octSum f U V W := by
  let S : ℝ := ∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W, f x y z * g12 x y * g13 x z * g23 y z
  let A : ℝ := ∑ x ∈ U, ∑ y ∈ V, (u12 x y) ^ 2
  let B : ℝ := ∑ x ∈ U, ∑ z0 ∈ W, ∑ z1 ∈ W, u13 x z0 ^ 2 * u13 x z1 ^ 2
  let C : ℝ := ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
    u23 y0 z0 ^ 2 * u23 y0 z1 ^ 2 * u23 y1 z0 ^ 2 * u23 y1 z1 ^ 2
  let S1 : ℝ := ∑ x ∈ U, ∑ y ∈ V, (∑ z ∈ W, f x y z * g13 x z * g23 y z) ^ 2
  let S2 : ℝ := ∑ x ∈ U, ∑ z0 ∈ W, ∑ z1 ∈ W,
    (∑ y ∈ V, f x y z0 * f x y z1 * g23 y z0 * g23 y z1) ^ 2
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
  have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Step 1: CS over (x, y)
  have hstep1 : S ^ 2 ≤ A * S1 := by
    have hS_eq : S = ∑ x ∈ U, ∑ y ∈ V, g12 x y * (∑ z ∈ W, f x y z * g13 x z * g23 y z) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      ring
    rw [hS_eq]
    have hcs := cs_sum2 U V g12 (fun x y => ∑ z ∈ W, f x y z * g13 x z * g23 y z)
    have h12_sq : ∑ x ∈ U, ∑ y ∈ V, g12 x y ^ 2 ≤ A := by
      refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
      have h := h12 x hx y hy
      have hu : 0 ≤ u12 x y := (abs_nonneg _).trans h
      have hsq : |g12 x y| ^ 2 ≤ u12 x y ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa [sq_abs] using hsq
    exact hcs.trans (mul_le_mul_of_nonneg_right h12_sq hS1_nn)
  -- Step 2: expand S1 and apply CS over (x, z0, z1)
  have hstep2 : S1 ^ 2 ≤ B * S2 := by
    have hS1_eq : S1 = ∑ x ∈ U, ∑ z0 ∈ W, ∑ z1 ∈ W,
        (g13 x z0 * g13 x z1) * (∑ y ∈ V, f x y z0 * f x y z1 * g23 y z0 * g23 y z1) := by
      simp only [S1]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hexp : ∀ y ∈ V, (∑ z ∈ W, f x y z * g13 x z * g23 y z) ^ 2 =
          ∑ z0 ∈ W, ∑ z1 ∈ W, (g13 x z0 * g13 x z1) *
            (f x y z0 * f x y z1 * g23 y z0 * g23 y z1) := by
        intro y _
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z0 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z1 _ => ?_
        ring
      rw [Finset.sum_congr rfl hexp, sum_swap_1_2]
      refine Finset.sum_congr rfl fun z0 _ => Finset.sum_congr rfl fun z1 _ => ?_
      rw [Finset.mul_sum]
    rw [hS1_eq]
    have hcs := cs_sum3 U W W (fun x z0 z1 => g13 x z0 * g13 x z1)
      (fun x z0 z1 => ∑ y ∈ V, f x y z0 * f x y z1 * g23 y z0 * g23 y z1)
    have h13_sq : ∑ x ∈ U, ∑ z0 ∈ W, ∑ z1 ∈ W, (g13 x z0 * g13 x z1) ^ 2 ≤ B := by
      refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun z0 hz0 =>
        Finset.sum_le_sum fun z1 hz1 => ?_
      rw [mul_pow]
      have h0 : g13 x z0 ^ 2 ≤ u13 x z0 ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (h13 x hx z0 hz0) 2
        simpa [sq_abs] using this
      have h1 : g13 x z1 ^ 2 ≤ u13 x z1 ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (h13 x hx z1 hz1) 2
        simpa [sq_abs] using this
      exact mul_le_mul h0 h1 (sq_nonneg _) (sq_nonneg _)
    exact hcs.trans (mul_le_mul_of_nonneg_right h13_sq hS2_nn)
  -- Step 3: expand S2 and apply CS over (y0, y1, z0, z1)
  have hstep3 : S2 ^ 2 ≤ C * octSum f U V W := by
    have hS2_eq : S2 = ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
        (g23 y0 z0 * g23 y0 z1 * g23 y1 z0 * g23 y1 z1) *
        (∑ x ∈ U, f x y0 z0 * f x y0 z1 * f x y1 z0 * f x y1 z1) := by
      simp only [S2]
      have hexp : ∀ x ∈ U, ∀ z0 ∈ W, ∀ z1 ∈ W,
          (∑ y ∈ V, f x y z0 * f x y z1 * g23 y z0 * g23 y z1) ^ 2 =
          ∑ y0 ∈ V, ∑ y1 ∈ V,
            (g23 y0 z0 * g23 y0 z1 * g23 y1 z0 * g23 y1 z1) *
            (f x y0 z0 * f x y0 z1 * f x y1 z0 * f x y1 z1) := by
        intro x _ z0 _ z1 _
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y0 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y1 _ => ?_
        ring
      have h1 : (∑ x ∈ U, ∑ z0 ∈ W, ∑ z1 ∈ W,
            (∑ y ∈ V, f x y z0 * f x y z1 * g23 y z0 * g23 y z1) ^ 2) =
          ∑ x ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
            (g23 y0 z0 * g23 y0 z1 * g23 y1 z0 * g23 y1 z1) *
            (f x y0 z0 * f x y0 z1 * f x y1 z0 * f x y1 z1) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hinner : (∑ z0 ∈ W, ∑ z1 ∈ W,
              (∑ y ∈ V, f x y z0 * f x y z1 * g23 y z0 * g23 y z1) ^ 2) =
            ∑ z0 ∈ W, ∑ z1 ∈ W, ∑ y0 ∈ V, ∑ y1 ∈ V,
              (g23 y0 z0 * g23 y0 z1 * g23 y1 z0 * g23 y1 z1) *
              (f x y0 z0 * f x y0 z1 * f x y1 z0 * f x y1 z1) :=
          Finset.sum_congr rfl fun z0 hz0 => Finset.sum_congr rfl fun z1 hz1 =>
            hexp x hx z0 hz0 z1 hz1
        rw [hinner, sum_swap_2_2]
      rw [h1, sum_swap_1_4]
      refine Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun y1 _ =>
        Finset.sum_congr rfl fun z0 _ => Finset.sum_congr rfl fun z1 _ => ?_
      rw [Finset.mul_sum]
    have hoct_eq : octSum f U V W =
        ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
          (∑ x ∈ U, f x y0 z0 * f x y0 z1 * f x y1 z0 * f x y1 z1) ^ 2 := by
      unfold octSum
      rw [sum_swap_2_4]
      refine Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun y1 _ =>
        Finset.sum_congr rfl fun z0 _ => Finset.sum_congr rfl fun z1 _ => ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x0 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      ring
    rw [hS2_eq, hoct_eq]
    have hcs := cs_sum4 V V W W
      (fun y0 y1 z0 z1 => g23 y0 z0 * g23 y0 z1 * g23 y1 z0 * g23 y1 z1)
      (fun y0 y1 z0 z1 => ∑ x ∈ U, f x y0 z0 * f x y0 z1 * f x y1 z0 * f x y1 z1)
    have h23_sq : ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
        (g23 y0 z0 * g23 y0 z1 * g23 y1 z0 * g23 y1 z1) ^ 2 ≤ C := by
      refine Finset.sum_le_sum fun y0 hy0 => Finset.sum_le_sum fun y1 hy1 =>
        Finset.sum_le_sum fun z0 hz0 => Finset.sum_le_sum fun z1 hz1 => ?_
      have hsq : ∀ y ∈ V, ∀ z ∈ W, g23 y z ^ 2 ≤ u23 y z ^ 2 := fun y hy z hz => by
        have := pow_le_pow_left₀ (abs_nonneg _) (h23 y hy z hz) 2
        simpa [sq_abs] using this
      have hm1 : g23 y0 z0 ^ 2 * g23 y0 z1 ^ 2 ≤ u23 y0 z0 ^ 2 * u23 y0 z1 ^ 2 :=
        mul_le_mul (hsq y0 hy0 z0 hz0) (hsq y0 hy0 z1 hz1) (sq_nonneg _) (sq_nonneg _)
      have hm2 : g23 y1 z0 ^ 2 * g23 y1 z1 ^ 2 ≤ u23 y1 z0 ^ 2 * u23 y1 z1 ^ 2 :=
        mul_le_mul (hsq y1 hy1 z0 hz0) (hsq y1 hy1 z1 hz1) (sq_nonneg _) (sq_nonneg _)
      have hmul : (g23 y0 z0 * g23 y0 z1 * g23 y1 z0 * g23 y1 z1) ^ 2 =
          (g23 y0 z0 ^ 2 * g23 y0 z1 ^ 2) * (g23 y1 z0 ^ 2 * g23 y1 z1 ^ 2) := by ring
      have hmul' : u23 y0 z0 ^ 2 * u23 y0 z1 ^ 2 * u23 y1 z0 ^ 2 * u23 y1 z1 ^ 2 =
          (u23 y0 z0 ^ 2 * u23 y0 z1 ^ 2) * (u23 y1 z0 ^ 2 * u23 y1 z1 ^ 2) := by ring
      rw [hmul, hmul']
      exact mul_le_mul hm1 hm2 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hoct_nn : 0 ≤ ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
        (∑ x ∈ U, f x y0 z0 * f x y0 z1 * f x y1 z0 * f x y1 z1) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact hcs.trans (mul_le_mul_of_nonneg_right h23_sq hoct_nn)
  -- Combine Steps 1, 2, 3
  have h4 : S ^ 4 ≤ A ^ 2 * (B * S2) := by
    have hsq1 : (S ^ 2) ^ 2 ≤ (A * S1) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hstep1 2
    have e1 : (S ^ 2) ^ 2 = S ^ 4 := by ring
    have e2 : (A * S1) ^ 2 = A ^ 2 * S1 ^ 2 := by ring
    rw [e1, e2] at hsq1
    exact hsq1.trans (mul_le_mul_of_nonneg_left hstep2 (sq_nonneg A))
  have h8 : (S ^ 4) ^ 2 ≤ (A ^ 2 * (B * S2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h4 2
  have e3 : (S ^ 4) ^ 2 = S ^ 8 := by ring
  have e4 : (A ^ 2 * (B * S2)) ^ 2 = (A ^ 4 * B ^ 2) * S2 ^ 2 := by ring
  rw [e3, e4] at h8
  have hfin := h8.trans (mul_le_mul_of_nonneg_left hstep3 (mul_nonneg (pow_nonneg hA_nn 4) (sq_nonneg B)))
  have e5 : (A ^ 4 * B ^ 2) * (C * octSum f U V W) = A ^ 4 * B ^ 2 * C * octSum f U V W := by ring
  rw [e5] at hfin
  exact hfin

theorem hoelder_8 {ι : Type*} (s : Finset ι) (S A B C D : ι → ℝ)
    (hA : ∀ i ∈ s, 0 ≤ A i) (hB : ∀ i ∈ s, 0 ≤ B i)
    (hC : ∀ i ∈ s, 0 ≤ C i) (hD : ∀ i ∈ s, 0 ≤ D i)
    (hS : ∀ i ∈ s, S i ^ 8 ≤ A i ^ 4 * B i ^ 2 * C i * D i) :
    (∑ i ∈ s, |S i|) ^ 8 ≤
      (∑ i ∈ s, A i) ^ 4 * (∑ i ∈ s, B i) ^ 2 * (∑ i ∈ s, C i) * (∑ i ∈ s, D i) := by
  let rCD : ι → ℝ := fun i => Real.sqrt (C i * D i)
  let rBCD : ι → ℝ := fun i => Real.sqrt (B i * rCD i)
  have hrCD_nn : ∀ i, 0 ≤ rCD i := fun i => Real.sqrt_nonneg _
  have hrBCD_nn : ∀ i, 0 ≤ rBCD i := fun i => Real.sqrt_nonneg _
  have hpt : ∀ i ∈ s, |S i| ≤ Real.sqrt (A i) * Real.sqrt (rBCD i) := by
    intro i hi
    have hAi := hA i hi
    have hBi := hB i hi
    have hCi := hC i hi
    have hDi := hD i hi
    have h1 : (|S i| ^ 4) ^ 2 ≤ (A i ^ 2 * B i * rCD i) ^ 2 := by
      have e1 : (|S i| ^ 4) ^ 2 = S i ^ 8 := by
        have : |S i| ^ 2 = S i ^ 2 := sq_abs _
        calc (|S i| ^ 4) ^ 2 = (|S i| ^ 2) ^ 4 := by ring
          _ = (S i ^ 2) ^ 4 := by rw [this]
          _ = S i ^ 8 := by ring
      have e2 : (A i ^ 2 * B i * rCD i) ^ 2 = A i ^ 4 * B i ^ 2 * (C i * D i) := by
        have hsq : rCD i ^ 2 = C i * D i := Real.sq_sqrt (mul_nonneg hCi hDi)
        calc (A i ^ 2 * B i * rCD i) ^ 2 = A i ^ 4 * B i ^ 2 * rCD i ^ 2 := by ring
          _ = A i ^ 4 * B i ^ 2 * (C i * D i) := by rw [hsq]
      rw [e1, e2]
      have hSi := hS i hi
      linarith
    have h4 : |S i| ^ 4 ≤ A i ^ 2 * B i * rCD i :=
      le_of_sq_le_sq_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hBi) (hrCD_nn i)) h1
    have h2sq : (|S i| ^ 2) ^ 2 ≤ (A i * rBCD i) ^ 2 := by
      have e1 : (|S i| ^ 2) ^ 2 = |S i| ^ 4 := by ring
      have e2 : (A i * rBCD i) ^ 2 = A i ^ 2 * (B i * rCD i) := by
        have hsq : rBCD i ^ 2 = B i * rCD i := Real.sq_sqrt (mul_nonneg hBi (hrCD_nn i))
        calc (A i * rBCD i) ^ 2 = A i ^ 2 * rBCD i ^ 2 := by ring
          _ = A i ^ 2 * (B i * rCD i) := by rw [hsq]
      rw [e1, e2]
      linarith
    have h2 : |S i| ^ 2 ≤ A i * rBCD i :=
      le_of_sq_le_sq_nonneg (mul_nonneg hAi (hrBCD_nn i)) h2sq
    have h1sq : |S i| ^ 2 ≤ (Real.sqrt (A i) * Real.sqrt (rBCD i)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hAi, Real.sq_sqrt (hrBCD_nn i)]
      exact h2
    exact le_of_sq_le_sq_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h1sq
  have hsum_le : ∑ i ∈ s, |S i| ≤ ∑ i ∈ s, Real.sqrt (A i) * Real.sqrt (rBCD i) :=
    Finset.sum_le_sum hpt
  have hsum_nn : 0 ≤ ∑ i ∈ s, |S i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- CS step 1
  have hcs1 : (∑ i ∈ s, |S i|) ^ 2 ≤ (∑ i ∈ s, A i) * (∑ i ∈ s, rBCD i) := by
    have hsq := pow_le_pow_left₀ hsum_nn hsum_le 2
    have hcs := cs_sum s (fun i => Real.sqrt (A i)) (fun i => Real.sqrt (rBCD i))
    have hA_eq : ∑ i ∈ s, Real.sqrt (A i) ^ 2 = ∑ i ∈ s, A i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hA i hi)
    have hR_eq : ∑ i ∈ s, Real.sqrt (rBCD i) ^ 2 = ∑ i ∈ s, rBCD i :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hrBCD_nn i)
    rw [hA_eq, hR_eq] at hcs
    exact hsq.trans hcs
  -- CS step 2
  have hcs2 : (∑ i ∈ s, rBCD i) ^ 2 ≤ (∑ i ∈ s, B i) * (∑ i ∈ s, rCD i) := by
    have hEq : ∑ i ∈ s, rBCD i = ∑ i ∈ s, Real.sqrt (B i) * Real.sqrt (rCD i) :=
      Finset.sum_congr rfl fun i hi => Real.sqrt_mul (hB i hi) (rCD i)
    rw [hEq]
    have hcs := cs_sum s (fun i => Real.sqrt (B i)) (fun i => Real.sqrt (rCD i))
    have hB_eq : ∑ i ∈ s, Real.sqrt (B i) ^ 2 = ∑ i ∈ s, B i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hB i hi)
    have hR_eq : ∑ i ∈ s, Real.sqrt (rCD i) ^ 2 = ∑ i ∈ s, rCD i :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hrCD_nn i)
    rw [hB_eq, hR_eq] at hcs
    exact hcs
  -- CS step 3
  have hcs3 : (∑ i ∈ s, rCD i) ^ 2 ≤ (∑ i ∈ s, C i) * (∑ i ∈ s, D i) := by
    have hEq : ∑ i ∈ s, rCD i = ∑ i ∈ s, Real.sqrt (C i) * Real.sqrt (D i) :=
      Finset.sum_congr rfl fun i hi => Real.sqrt_mul (hC i hi) (D i)
    rw [hEq]
    have hcs := cs_sum s (fun i => Real.sqrt (C i)) (fun i => Real.sqrt (D i))
    have hC_eq : ∑ i ∈ s, Real.sqrt (C i) ^ 2 = ∑ i ∈ s, C i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hC i hi)
    have hD_eq : ∑ i ∈ s, Real.sqrt (D i) ^ 2 = ∑ i ∈ s, D i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hD i hi)
    rw [hC_eq, hD_eq] at hcs
    exact hcs
  -- Combine
  have hSA_nn : 0 ≤ ∑ i ∈ s, A i := Finset.sum_nonneg hA
  have hSB_nn : 0 ≤ ∑ i ∈ s, B i := Finset.sum_nonneg hB
  have h4 : (∑ i ∈ s, |S i|) ^ 4 ≤
      (∑ i ∈ s, A i) ^ 2 * ((∑ i ∈ s, B i) * (∑ i ∈ s, rCD i)) := by
    have hs := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    have e1 : ((∑ i ∈ s, |S i|) ^ 2) ^ 2 = (∑ i ∈ s, |S i|) ^ 4 := by ring
    have e2 : ((∑ i ∈ s, A i) * (∑ i ∈ s, rBCD i)) ^ 2 =
        (∑ i ∈ s, A i) ^ 2 * (∑ i ∈ s, rBCD i) ^ 2 := by ring
    rw [e1, e2] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _))
  have h8 := pow_le_pow_left₀ (by positivity) h4 2
  have e3 : ((∑ i ∈ s, |S i|) ^ 4) ^ 2 = (∑ i ∈ s, |S i|) ^ 8 := by ring
  have e4 : ((∑ i ∈ s, A i) ^ 2 * ((∑ i ∈ s, B i) * (∑ i ∈ s, rCD i))) ^ 2 =
      ((∑ i ∈ s, A i) ^ 4 * (∑ i ∈ s, B i) ^ 2) * (∑ i ∈ s, rCD i) ^ 2 := by ring
  rw [e3, e4] at h8
  have hfin := h8.trans (mul_le_mul_of_nonneg_left hcs3
    (mul_nonneg (pow_nonneg hSA_nn 4) (sq_nonneg _)))
  have e5 : ((∑ i ∈ s, A i) ^ 4 * (∑ i ∈ s, B i) ^ 2) * ((∑ i ∈ s, C i) * (∑ i ∈ s, D i)) =
      (∑ i ∈ s, A i) ^ 4 * (∑ i ∈ s, B i) ^ 2 * (∑ i ∈ s, C i) * (∑ i ∈ s, D i) := by ring
  rw [e5] at hfin
  exact hfin

/- ### Section 2.4: 2-graph count definitions and single-face 4-vertex telescoping step -/

def isOct (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (x0 x1 : α) (y0 y1 : β) (z0 z1 : γ) : Bool :=
  P12 x0 y0 && P12 x0 y1 && P12 x1 y0 && P12 x1 y1 &&
  P13 x0 z0 && P13 x0 z1 && P13 x1 z0 && P13 x1 z1 &&
  P23 y0 z0 && P23 y0 z1 && P23 y1 z0 && P23 y1 z1


def diamondCount (P13 : α → γ → Bool) (P14 : α → δ → Bool) (P34 : γ → δ → Bool)
    (U : Finset α) (W : Finset γ) (X : Finset δ) : ℝ :=
  ∑ x ∈ U, ∑ w ∈ X, ∑ z0 ∈ W, ∑ z1 ∈ W,
    if P14 x w && P13 x z0 && P13 x z1 && P34 z0 w && P34 z1 w then (1 : ℝ) else 0

def pyramidCount (P23 : β → γ → Bool) (P24 : β → δ → Bool) (P34 : γ → δ → Bool)
    (V : Finset β) (W : Finset γ) (X : Finset δ) : ℝ :=
  ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W, ∑ w ∈ X,
    if P23 y0 z0 && P23 y0 z1 && P23 y1 z0 && P23 y1 z1 &&
       P24 y0 w && P24 y1 w && P34 z0 w && P34 z1 w then (1 : ℝ) else 0

def octCommonNbr (P14 : α → δ → Bool) (P24 : β → δ → Bool) (P34 : γ → δ → Bool)
    (X : Finset δ) (x0 x1 : α) (y0 y1 : β) (z0 z1 : γ) : ℝ :=
  ∑ w ∈ X,
    if P14 x0 w && P14 x1 w && P24 y0 w && P24 y1 w && P34 z0 w && P34 z1 w
    then (1 : ℝ) else 0

def octCommonNbrErr (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (P14 : α → δ → Bool) (P24 : β → δ → Bool) (P34 : γ → δ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) (X : Finset δ)
    (d14 d24 d34 : ℝ) : ℝ :=
  ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
    if isOct P12 P13 P23 x0 x1 y0 y1 z0 z1
    then |octCommonNbr P14 P24 P34 X x0 x1 y0 y1 z0 z1 -
          d14 ^ 2 * d24 ^ 2 * d34 ^ 2 * (X.card : ℝ)|
    else 0

structure FaceCountBounds
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (P14 : α → δ → Bool) (P24 : β → δ → Bool) (P34 : γ → δ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) (X : Finset δ) (ε : ℝ) : Prop where
  hTri : triCount P12 P14 P24 U V X ≤
    2 * (bipDens P12 U V * bipDens P14 U X * bipDens P24 V X) *
      (U.card : ℝ) * (V.card : ℝ) * (X.card : ℝ)
  hDiamond : diamondCount P13 P14 P34 U W X ≤
    2 * (bipDens P13 U W ^ 2 * bipDens P14 U X * bipDens P34 W X ^ 2) *
      (U.card : ℝ) * (W.card : ℝ) ^ 2 * (X.card : ℝ)
  hPyramid : pyramidCount P23 P24 P34 V W X ≤
    2 * (bipDens P23 V W ^ 4 * bipDens P24 V X ^ 2 * bipDens P34 W X ^ 2) *
      (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ)
  hOctErr : octCommonNbrErr P12 P13 P23 P14 P24 P34 U V W X
      (bipDens P14 U X) (bipDens P24 V X) (bipDens P34 W X) ≤
    ε ^ 8 * (bipDens P12 U V * bipDens P13 U W * bipDens P23 V W) ^ 4 *
      (bipDens P14 U X * bipDens P24 V X * bipDens P34 W X) ^ 2 *
      (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ)

private lemma oct_prod_zero_of_not_isOct (f : α → β → γ → ℝ)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (hsupp : ∀ x y z, (P12 x y && P13 x z && P23 y z) = false → f x y z = 0)
    (x0 x1 : α) (y0 y1 : β) (z0 z1 : γ)
    (hnot : isOct P12 P13 P23 x0 x1 y0 y1 z0 z1 = false) :
    f x0 y0 z0 * f x0 y0 z1 * f x0 y1 z0 * f x0 y1 z1 *
    f x1 y0 z0 * f x1 y0 z1 * f x1 y1 z0 * f x1 y1 z1 = 0 := by
  by_contra hne
  have h1 : f x0 y0 z0 ≠ 0 := fun h => hne (by simp [h])
  have h2 : f x0 y0 z1 ≠ 0 := fun h => hne (by simp [h])
  have h3 : f x0 y1 z0 ≠ 0 := fun h => hne (by simp [h])
  have h4 : f x0 y1 z1 ≠ 0 := fun h => hne (by simp [h])
  have h5 : f x1 y0 z0 ≠ 0 := fun h => hne (by simp [h])
  have h6 : f x1 y0 z1 ≠ 0 := fun h => hne (by simp [h])
  have h7 : f x1 y1 z0 ≠ 0 := fun h => hne (by simp [h])
  have h8 : f x1 y1 z1 ≠ 0 := fun h => hne (by simp [h])
  have ht : ∀ x y z, f x y z ≠ 0 → P12 x y = true ∧ P13 x z = true ∧ P23 y z = true := by
    intro x y z hf
    cases hP : P12 x y && P13 x z && P23 y z
    · exact (hf (hsupp x y z hP)).elim
    · simp only [Bool.and_eq_true] at hP
      exact ⟨hP.1.1, hP.1.2, hP.2⟩
  obtain ⟨e1, e2, e3⟩ := ht x0 y0 z0 h1
  obtain ⟨_, e4, e5⟩ := ht x0 y0 z1 h2
  obtain ⟨e6, _, e7⟩ := ht x0 y1 z0 h3
  obtain ⟨_, _, e8⟩ := ht x0 y1 z1 h4
  obtain ⟨e9, e10, _⟩ := ht x1 y0 z0 h5
  obtain ⟨_, e11, _⟩ := ht x1 y0 z1 h6
  obtain ⟨e12, _, _⟩ := ht x1 y1 z0 h7
  simp only [isOct, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, Bool.and_true] at hnot
  cases hnot

private lemma abs_prod8_le_one {a1 a2 a3 a4 a5 a6 a7 a8 : ℝ}
    (h1 : |a1| ≤ 1) (h2 : |a2| ≤ 1) (h3 : |a3| ≤ 1) (h4 : |a4| ≤ 1)
    (h5 : |a5| ≤ 1) (h6 : |a6| ≤ 1) (h7 : |a7| ≤ 1) (h8 : |a8| ≤ 1) :
    |a1 * a2 * a3 * a4 * a5 * a6 * a7 * a8| ≤ 1 := by
  simp only [abs_mul]
  have m2 : |a1| * |a2| ≤ 1 := by nlinarith [abs_nonneg a1, abs_nonneg a2]
  have m3 : |a1| * |a2| * |a3| ≤ 1 := by nlinarith [abs_nonneg a1, abs_nonneg a2, abs_nonneg a3]
  have m4 : |a1| * |a2| * |a3| * |a4| ≤ 1 := by
    nlinarith [mul_nonneg (mul_nonneg (abs_nonneg a1) (abs_nonneg a2)) (abs_nonneg a3), abs_nonneg a4]
  have m5 : |a1| * |a2| * |a3| * |a4| * |a5| ≤ 1 := by
    have : 0 ≤ |a1| * |a2| * |a3| * |a4| := by positivity
    nlinarith [abs_nonneg a5]
  have m6 : |a1| * |a2| * |a3| * |a4| * |a5| * |a6| ≤ 1 := by
    have : 0 ≤ |a1| * |a2| * |a3| * |a4| * |a5| := by positivity
    nlinarith [abs_nonneg a6]
  have m7 : |a1| * |a2| * |a3| * |a4| * |a5| * |a6| * |a7| ≤ 1 := by
    have : 0 ≤ |a1| * |a2| * |a3| * |a4| * |a5| * |a6| := by positivity
    nlinarith [abs_nonneg a7]
  have : 0 ≤ |a1| * |a2| * |a3| * |a4| * |a5| * |a6| * |a7| := by positivity
  nlinarith [abs_nonneg a8]

private lemma sum_filter_octSum (f : α → β → γ → ℝ)
    (P14 : α → δ → Bool) (P24 : β → δ → Bool) (P34 : γ → δ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) (X : Finset δ) :
    (∑ w ∈ X, octSum f
      (U.filter fun x => P14 x w = true)
      (V.filter fun y => P24 y w = true)
      (W.filter fun z => P34 z w = true)) =
    ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
      (f x0 y0 z0 * f x0 y0 z1 * f x0 y1 z0 * f x0 y1 z1 *
       f x1 y0 z0 * f x1 y0 z1 * f x1 y1 z0 * f x1 y1 z1) *
      octCommonNbr P14 P24 P34 X x0 x1 y0 y1 z0 z1 := by
  have hw : ∀ w ∈ X,
      octSum f
        (U.filter fun x => P14 x w = true)
        (V.filter fun y => P24 y w = true)
        (W.filter fun z => P34 z w = true) =
      ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
        if P14 x0 w && P14 x1 w && P24 y0 w && P24 y1 w && P34 z0 w && P34 z1 w
        then f x0 y0 z0 * f x0 y0 z1 * f x0 y1 z0 * f x0 y1 z1 *
             f x1 y0 z0 * f x1 y0 z1 * f x1 y1 z0 * f x1 y1 z1
        else 0 := by
    intro w _
    unfold octSum
    simp only [Finset.sum_filter, ite_sum_zero, ite_ite_and, Bool.and_assoc]
  rw [Finset.sum_congr rfl hw]
  -- Move w inside the 6 sums
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x0 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y0 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z0 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z1 _ => ?_
  unfold octCommonNbr
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> ring

theorem telescoping_step
    (f : α → β → γ → ℝ)
    (g124 : α → β → δ → ℝ) (g134 : α → γ → δ → ℝ) (g234 : β → γ → δ → ℝ)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (P14 : α → δ → Bool) (P24 : β → δ → Bool) (P34 : γ → δ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) (X : Finset δ) (ε : ℝ)
    (hε : 0 ≤ ε)
    (hf_supp : ∀ x y z, (P12 x y && P13 x z && P23 y z) = false → f x y z = 0)
    (hf_bdd : ∀ x ∈ U, ∀ y ∈ V, ∀ z ∈ W, |f x y z| ≤ 1)
    (hg124 : ∀ x ∈ U, ∀ y ∈ V, ∀ w ∈ X, |g124 x y w| ≤ 1)
    (hg134 : ∀ x ∈ U, ∀ z ∈ W, ∀ w ∈ X, |g134 x z w| ≤ 1)
    (hg234 : ∀ y ∈ V, ∀ z ∈ W, ∀ w ∈ X, |g234 y z w| ≤ 1)
    (hoct : octSum f U V W ≤
      ε ^ 8 * (bipDens P12 U V * bipDens P13 U W * bipDens P23 V W) ^ 4 *
        (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2)
    (hfb : FaceCountBounds P12 P13 P23 P14 P24 P34 U V W X ε) :
    |∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W, ∑ w ∈ X,
      if P12 x y && P13 x z && P14 x w && P23 y z && P24 y w && P34 z w
      then f x y z * g124 x y w * g134 x z w * g234 y z w
      else 0| ≤
    2 * ε *
      (bipDens P12 U V * bipDens P13 U W * bipDens P23 V W *
       bipDens P14 U X * bipDens P24 V X * bipDens P34 W X) *
      (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) * (X.card : ℝ) := by
  let Uw : δ → Finset α := fun w => U.filter fun x => P14 x w = true
  let Vw : δ → Finset β := fun w => V.filter fun y => P24 y w = true
  let Ww : δ → Finset γ := fun w => W.filter fun z => P34 z w = true
  let u12 : α → β → ℝ := fun x y => if P12 x y then (1 : ℝ) else 0
  let u13 : α → γ → ℝ := fun x z => if P13 x z then (1 : ℝ) else 0
  let u23 : β → γ → ℝ := fun y z => if P23 y z then (1 : ℝ) else 0
  let S : δ → ℝ := fun w =>
    ∑ x ∈ Uw w, ∑ y ∈ Vw w, ∑ z ∈ Ww w,
      f x y z * (if P12 x y then g124 x y w else 0) *
      (if P13 x z then g134 x z w else 0) * (if P23 y z then g234 y z w else 0)
  let A : δ → ℝ := fun w => ∑ x ∈ Uw w, ∑ y ∈ Vw w, u12 x y ^ 2
  let B : δ → ℝ := fun w => ∑ x ∈ Uw w, ∑ z0 ∈ Ww w, ∑ z1 ∈ Ww w, u13 x z0 ^ 2 * u13 x z1 ^ 2
  let C : δ → ℝ := fun w => ∑ y0 ∈ Vw w, ∑ y1 ∈ Vw w, ∑ z0 ∈ Ww w, ∑ z1 ∈ Ww w,
    u23 y0 z0 ^ 2 * u23 y0 z1 ^ 2 * u23 y1 z0 ^ 2 * u23 y1 z1 ^ 2
  let D : δ → ℝ := fun w => octSum f (Uw w) (Vw w) (Ww w)
  -- Express LHS as |∑ w ∈ X, S w|
  have hLHS :
      (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W, ∑ w ∈ X,
        if P12 x y && P13 x z && P14 x w && P23 y z && P24 y w && P34 z w
        then f x y z * g124 x y w * g134 x z w * g234 y z w
        else 0) = ∑ w ∈ X, S w := by
    have hw_eq : ∀ w ∈ X,
        S w = ∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
          if P12 x y && P13 x z && P14 x w && P23 y z && P24 y w && P34 z w
          then f x y z * g124 x y w * g134 x z w * g234 y z w
          else 0 := by
      intro w _
      simp only [S, Uw, Vw, Ww, Finset.sum_filter]
      simp_rw [ite_sum_zero]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun z _ =>
          bool_filter6_prod (P12 x y) (P13 x z) (P14 x w) (P23 y z) (P24 y w) (P34 z w)
            (f x y z) (g124 x y w) (g134 x z w) (g234 y z w)
    symm
    rw [Finset.sum_congr rfl hw_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
  -- Pointwise 8th-power bound from oct_inner_le
  have hS_pt : ∀ w ∈ X, S w ^ 8 ≤ A w ^ 4 * B w ^ 2 * C w * D w := by
    intro w hw
    apply oct_inner_le f
      (fun x y => if P12 x y then g124 x y w else 0)
      (fun x z => if P13 x z then g134 x z w else 0)
      (fun y z => if P23 y z then g234 y z w else 0)
      u12 u13 u23 (Uw w) (Vw w) (Ww w)
    · intro x hx y hy
      simp only [u12]
      split_ifs
      · exact hg124 x (Finset.mem_of_mem_filter x hx) y (Finset.mem_of_mem_filter y hy) w hw
      · simp
    · intro x hx z hz
      simp only [u13]
      split_ifs
      · exact hg134 x (Finset.mem_of_mem_filter x hx) z (Finset.mem_of_mem_filter z hz) w hw
      · simp
    · intro y hy z hz
      simp only [u23]
      split_ifs
      · exact hg234 y (Finset.mem_of_mem_filter y hy) z (Finset.mem_of_mem_filter z hz) w hw
      · simp
  have hA_nn : ∀ w ∈ X, 0 ≤ A w := fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB_nn : ∀ w ∈ X, 0 ≤ B w := fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hC_nn : ∀ w ∈ X, 0 ≤ C w := fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
  have hD_nn : ∀ w ∈ X, 0 ≤ D w := fun w _ => octSum_nonneg f (Uw w) (Vw w) (Ww w)
  have hhoelder := hoelder_8 X S A B C D hA_nn hB_nn hC_nn hD_nn hS_pt
  -- Identify ∑ A, ∑ B, ∑ C, and bound ∑ D
  have hsumA : ∑ w ∈ X, A w = triCount P12 P14 P24 U V X := by
    have hw : ∀ w ∈ X, A w = ∑ x ∈ U, ∑ y ∈ V,
        if P12 x y && P14 x w && P24 y w then (1 : ℝ) else 0 := by
      intro w _
      simp only [A, Uw, Vw, u12, Finset.sum_filter]
      simp_rw [ite_sum_zero]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        bool_filter3_sq (P12 x y) (P14 x w) (P24 y w)
    rw [Finset.sum_congr rfl hw]
    unfold triCount
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  have hsumB : ∑ w ∈ X, B w = diamondCount P13 P14 P34 U W X := by
    have hw : ∀ w ∈ X, B w = ∑ x ∈ U, ∑ z0 ∈ W, ∑ z1 ∈ W,
        if P14 x w && P13 x z0 && P13 x z1 && P34 z0 w && P34 z1 w then (1 : ℝ) else 0 := by
      intro w _
      simp only [B, Uw, Ww, u13, Finset.sum_filter]
      simp_rw [ite_sum_zero]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z0 _ =>
        Finset.sum_congr rfl fun z1 _ =>
          bool_filter5_sq (P14 x w) (P13 x z0) (P13 x z1) (P34 z0 w) (P34 z1 w)
    rw [Finset.sum_congr rfl hw]
    unfold diamondCount
    rw [Finset.sum_comm]
  have hsumC : ∑ w ∈ X, C w = pyramidCount P23 P24 P34 V W X := by
    have hw : ∀ w ∈ X, C w = ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
        if P23 y0 z0 && P23 y0 z1 && P23 y1 z0 && P23 y1 z1 &&
           P24 y0 w && P24 y1 w && P34 z0 w && P34 z1 w then (1 : ℝ) else 0 := by
      intro w _
      simp only [C, Vw, Ww, u23, Finset.sum_filter]
      simp_rw [ite_sum_zero]
      refine Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun y1 _ =>
        Finset.sum_congr rfl fun z0 _ => Finset.sum_congr rfl fun z1 _ =>
          bool_filter8_sq (P23 y0 z0) (P23 y0 z1) (P23 y1 z0) (P23 y1 z1)
            (P24 y0 w) (P24 y1 w) (P34 z0 w) (P34 z1 w)
    rw [Finset.sum_congr rfl hw]
    unfold pyramidCount
    exact sum_swap_1_4 X V V W W _
  let d12 := bipDens P12 U V
  let d13 := bipDens P13 U W
  let d23 := bipDens P23 V W
  let d14 := bipDens P14 U X
  let d24 := bipDens P24 V X
  let d34 := bipDens P34 W X
  have hd12 : 0 ≤ d12 := bipDens_nonneg P12 U V
  have hd13 : 0 ≤ d13 := bipDens_nonneg P13 U W
  have hd23 : 0 ≤ d23 := bipDens_nonneg P23 V W
  have hd14 : 0 ≤ d14 := bipDens_nonneg P14 U X
  have hd24 : 0 ≤ d24 := bipDens_nonneg P24 V X
  have hd34 : 0 ≤ d34 := bipDens_nonneg P34 W X
  have hsumD : ∑ w ∈ X, D w ≤
      2 * ε ^ 8 * (d12 * d13 * d23) ^ 4 * (d14 * d24 * d34) ^ 2 *
        (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) := by
    have hD_eq := sum_filter_octSum f P14 P24 P34 U V W X
    change ∑ w ∈ X, octSum f (Uw w) (Vw w) (Ww w) ≤ _
    rw [hD_eq]
    let c0 : ℝ := d14 ^ 2 * d24 ^ 2 * d34 ^ 2 * (X.card : ℝ)
    have hsplit :
        (∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
          (f x0 y0 z0 * f x0 y0 z1 * f x0 y1 z0 * f x0 y1 z1 *
           f x1 y0 z0 * f x1 y0 z1 * f x1 y1 z0 * f x1 y1 z1) *
          octCommonNbr P14 P24 P34 X x0 x1 y0 y1 z0 z1) ≤
        c0 * octSum f U V W + octCommonNbrErr P12 P13 P23 P14 P24 P34 U V W X d14 d24 d34 := by
      have hc0_oct : c0 * octSum f U V W =
          ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
            (f x0 y0 z0 * f x0 y0 z1 * f x0 y1 z0 * f x0 y1 z1 *
             f x1 y0 z0 * f x1 y0 z1 * f x1 y1 z0 * f x1 y1 z1) * c0 := by
        unfold octSum
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        ring
      rw [hc0_oct]
      unfold octCommonNbrErr
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x0 hx0 => Finset.sum_le_sum fun x1 hx1 =>
        Finset.sum_le_sum fun y0 hy0 => Finset.sum_le_sum fun y1 hy1 =>
        Finset.sum_le_sum fun z0 hz0 => Finset.sum_le_sum fun z1 hz1 => ?_
      set prodF := f x0 y0 z0 * f x0 y0 z1 * f x0 y1 z0 * f x0 y1 z1 *
        f x1 y0 z0 * f x1 y0 z1 * f x1 y1 z0 * f x1 y1 z1
      cases hO : isOct P12 P13 P23 x0 x1 y0 y1 z0 z1
      · have hp0 : prodF = 0 := oct_prod_zero_of_not_isOct f P12 P13 P23 hf_supp x0 x1 y0 y1 z0 z1 hO
        simp [hp0]
      · simp only [ite_true]
        have habs : |prodF| ≤ 1 := abs_prod8_le_one
          (hf_bdd x0 hx0 y0 hy0 z0 hz0) (hf_bdd x0 hx0 y0 hy0 z1 hz1)
          (hf_bdd x0 hx0 y1 hy1 z0 hz0) (hf_bdd x0 hx0 y1 hy1 z1 hz1)
          (hf_bdd x1 hx1 y0 hy0 z0 hz0) (hf_bdd x1 hx1 y0 hy0 z1 hz1)
          (hf_bdd x1 hx1 y1 hy1 z0 hz0) (hf_bdd x1 hx1 y1 hy1 z1 hz1)
        have hdiff : prodF * (octCommonNbr P14 P24 P34 X x0 x1 y0 y1 z0 z1 - c0) ≤
            |octCommonNbr P14 P24 P34 X x0 x1 y0 y1 z0 z1 - c0| := by
          have h1 := le_abs_self (prodF * (octCommonNbr P14 P24 P34 X x0 x1 y0 y1 z0 z1 - c0))
          rw [abs_mul] at h1
          nlinarith [abs_nonneg (octCommonNbr P14 P24 P34 X x0 x1 y0 y1 z0 z1 - c0)]
        change prodF * octCommonNbr P14 P24 P34 X x0 x1 y0 y1 z0 z1 ≤
          prodF * c0 + |octCommonNbr P14 P24 P34 X x0 x1 y0 y1 z0 z1 - c0|
        linarith
    have hc0_nn : 0 ≤ c0 :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (Nat.cast_nonneg _)
    have hoct' : octSum f U V W ≤
        ε ^ 8 * (d12 * d13 * d23) ^ 4 *
          (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := hoct
    have hmain : c0 * octSum f U V W ≤
        ε ^ 8 * (d12 * d13 * d23) ^ 4 * (d14 * d24 * d34) ^ 2 *
          (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hoct' hc0_nn
      have hring : c0 * (ε ^ 8 * (d12 * d13 * d23) ^ 4 *
            (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2) =
          ε ^ 8 * (d12 * d13 * d23) ^ 4 * (d14 * d24 * d34) ^ 2 *
            (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) := by
        simp only [c0]; ring
      linarith
    have herr : octCommonNbrErr P12 P13 P23 P14 P24 P34 U V W X d14 d24 d34 ≤
        ε ^ 8 * (d12 * d13 * d23) ^ 4 * (d14 * d24 * d34) ^ 2 *
          (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) := hfb.hOctErr
    linarith
  -- Combine all 4 factors in the 8th-power inequality
  rw [hLHS]
  have habs_le : |∑ w ∈ X, S w| ≤ ∑ w ∈ X, |S w| := Finset.abs_sum_le_sum_abs _ _
  have hpow_abs : |∑ w ∈ X, S w| ^ 8 ≤ (∑ w ∈ X, |S w|) ^ 8 :=
    pow_le_pow_left₀ (abs_nonneg _) habs_le 8
  have hA_le : ∑ w ∈ X, A w ≤ 2 * (d12 * d14 * d24) * (U.card : ℝ) * (V.card : ℝ) * (X.card : ℝ) := by
    rw [hsumA]; exact hfb.hTri
  have hB_le : ∑ w ∈ X, B w ≤ 2 * (d13 ^ 2 * d14 * d34 ^ 2) * (U.card : ℝ) * (W.card : ℝ) ^ 2 * (X.card : ℝ) := by
    rw [hsumB]; exact hfb.hDiamond
  have hC_le : ∑ w ∈ X, C w ≤ 2 * (d23 ^ 4 * d24 ^ 2 * d34 ^ 2) * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) := by
    rw [hsumC]; exact hfb.hPyramid
  have hSA_nn : 0 ≤ ∑ w ∈ X, A w := Finset.sum_nonneg hA_nn
  have hSB_nn : 0 ≤ ∑ w ∈ X, B w := Finset.sum_nonneg hB_nn
  have hSC_nn : 0 ≤ ∑ w ∈ X, C w := Finset.sum_nonneg hC_nn
  have hSD_nn : 0 ≤ ∑ w ∈ X, D w := Finset.sum_nonneg hD_nn
  have hA4 : (∑ w ∈ X, A w) ^ 4 ≤
      (2 * (d12 * d14 * d24) * (U.card : ℝ) * (V.card : ℝ) * (X.card : ℝ)) ^ 4 :=
    pow_le_pow_left₀ hSA_nn hA_le 4
  have hB2 : (∑ w ∈ X, B w) ^ 2 ≤
      (2 * (d13 ^ 2 * d14 * d34 ^ 2) * (U.card : ℝ) * (W.card : ℝ) ^ 2 * (X.card : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hSB_nn hB_le 2
  have hprod1 : (∑ w ∈ X, A w) ^ 4 * (∑ w ∈ X, B w) ^ 2 ≤
      (2 * (d12 * d14 * d24) * (U.card : ℝ) * (V.card : ℝ) * (X.card : ℝ)) ^ 4 *
      (2 * (d13 ^ 2 * d14 * d34 ^ 2) * (U.card : ℝ) * (W.card : ℝ) ^ 2 * (X.card : ℝ)) ^ 2 :=
    mul_le_mul hA4 hB2 (sq_nonneg _) (pow4_nonneg _)
  have hprod2 : (∑ w ∈ X, A w) ^ 4 * (∑ w ∈ X, B w) ^ 2 * (∑ w ∈ X, C w) ≤
      (2 * (d12 * d14 * d24) * (U.card : ℝ) * (V.card : ℝ) * (X.card : ℝ)) ^ 4 *
      (2 * (d13 ^ 2 * d14 * d34 ^ 2) * (U.card : ℝ) * (W.card : ℝ) ^ 2 * (X.card : ℝ)) ^ 2 *
      (2 * (d23 ^ 4 * d24 ^ 2 * d34 ^ 2) * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ)) :=
    mul_le_mul hprod1 hC_le hSC_nn (mul_nonneg (pow4_nonneg _) (sq_nonneg _))
  have hC_rhs_nn : 0 ≤ 2 * (d23 ^ 4 * d24 ^ 2 * d34 ^ 2) *
      (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (pow4_nonneg _) (sq_nonneg _)) (sq_nonneg _)))
      (sq_nonneg _)) (sq_nonneg _)) (Nat.cast_nonneg _)
  have hprod3 :
      (∑ w ∈ X, A w) ^ 4 * (∑ w ∈ X, B w) ^ 2 * (∑ w ∈ X, C w) * (∑ w ∈ X, D w) ≤
      (2 * (d12 * d14 * d24) * (U.card : ℝ) * (V.card : ℝ) * (X.card : ℝ)) ^ 4 *
      (2 * (d13 ^ 2 * d14 * d34 ^ 2) * (U.card : ℝ) * (W.card : ℝ) ^ 2 * (X.card : ℝ)) ^ 2 *
      (2 * (d23 ^ 4 * d24 ^ 2 * d34 ^ 2) * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ)) *
      (2 * ε ^ 8 * (d12 * d13 * d23) ^ 4 * (d14 * d24 * d34) ^ 2 *
        (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ)) :=
    mul_le_mul hprod2 hsumD hSD_nn
      (mul_nonneg (mul_nonneg (pow4_nonneg _) (sq_nonneg _)) hC_rhs_nn)
  have hRHS_eq :
      (2 * (d12 * d14 * d24) * (U.card : ℝ) * (V.card : ℝ) * (X.card : ℝ)) ^ 4 *
      (2 * (d13 ^ 2 * d14 * d34 ^ 2) * (U.card : ℝ) * (W.card : ℝ) ^ 2 * (X.card : ℝ)) ^ 2 *
      (2 * (d23 ^ 4 * d24 ^ 2 * d34 ^ 2) * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ)) *
      (2 * ε ^ 8 * (d12 * d13 * d23) ^ 4 * (d14 * d24 * d34) ^ 2 *
        (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ)) =
      (2 * ε * (d12 * d13 * d23 * d14 * d24 * d34) *
        (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) * (X.card : ℝ)) ^ 8 := by
    ring
  have hpow8 : |∑ w ∈ X, S w| ^ 8 ≤
      (2 * ε * (d12 * d13 * d23 * d14 * d24 * d34) *
        (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) * (X.card : ℝ)) ^ 8 :=
    hpow_abs.trans (hhoelder.trans (hprod3.trans_eq hRHS_eq))
  have hRHS_nn : 0 ≤ 2 * ε * (d12 * d13 * d23 * d14 * d24 * d34) *
      (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) * (X.card : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hd12 hd13) hd23) hd14) hd24) hd34))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  exact le_of_pow8_le_pow8 hRHS_nn hpow8


def k4HyperCount
    (H123 : α → β → γ → Bool) (H124 : α → β → δ → Bool)
    (H134 : α → γ → δ → Bool) (H234 : β → γ → δ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P14 : α → δ → Bool)
    (P23 : β → γ → Bool) (P24 : β → δ → Bool) (P34 : γ → δ → Bool)
    (U1 : Finset α) (U2 : Finset β) (U3 : Finset γ) (U4 : Finset δ) : ℝ :=
  ∑ x1 ∈ U1, ∑ x2 ∈ U2, ∑ x3 ∈ U3, ∑ x4 ∈ U4,
    if H123 x1 x2 x3 && H124 x1 x2 x4 && H134 x1 x3 x4 && H234 x2 x3 x4 &&
       P12 x1 x2 && P13 x1 x3 && P14 x1 x4 && P23 x2 x3 && P24 x2 x4 && P34 x3 x4
    then (1 : ℝ) else 0

private lemma triadDev_supp (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool) (p : ℝ) :
    ∀ x y z, (P12 x y && P13 x z && P23 y z) = false →
      triadDev H P12 P13 P23 p x y z = 0 := by
  intro x y z hP
  simp [triadDev, hP]

private lemma triadDev_abs_le_one (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ x y z, |triadDev H P12 P13 P23 p x y z| ≤ 1 := by
  intro x y z
  unfold triadDev
  split_ifs
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · simp

theorem counting_4vtx_3graph
    (H123 : α → β → γ → Bool) (H124 : α → β → δ → Bool)
    (H134 : α → γ → δ → Bool) (H234 : β → γ → δ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P14 : α → δ → Bool)
    (P23 : β → γ → Bool) (P24 : β → δ → Bool) (P34 : γ → δ → Bool)
    (U1 : Finset α) (U2 : Finset β) (U3 : Finset γ) (U4 : Finset δ) (ε_t : ℝ)
    (hε : 0 ≤ ε_t)
    (hreg123 : IsTriadReg H123 P12 P13 P23 U1 U2 U3 ε_t)
    (hreg124 : IsTriadReg H124 P12 P14 P24 U1 U2 U4 ε_t)
    (hreg134 : IsTriadReg H134 P13 P14 P34 U1 U3 U4 ε_t)
    (hreg234 : IsTriadReg H234 P23 P24 P34 U2 U3 U4 ε_t)
    (hfb123 : FaceCountBounds P12 P13 P23 P14 P24 P34 U1 U2 U3 U4 ε_t)
    (hfb124 : FaceCountBounds P12 P14 P24 P13 P23 (fun w z => P34 z w) U1 U2 U4 U3 ε_t)
    (hfb134 : FaceCountBounds P13 P14 P34 P12 (fun z y => P23 y z) (fun w y => P24 y w) U1 U3 U4 U2 ε_t)
    (hfb234 : FaceCountBounds P23 P24 P34 (fun y x => P12 x y) (fun z x => P13 x z) (fun w x => P14 x w) U2 U3 U4 U1 ε_t)
    (hk4 : |k4Count P12 P13 P14 P23 P24 P34 U1 U2 U3 U4 -
        (bipDens P12 U1 U2 * bipDens P13 U1 U3 * bipDens P14 U1 U4 *
         bipDens P23 U2 U3 * bipDens P24 U2 U4 * bipDens P34 U3 U4) *
        (U1.card : ℝ) * (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ)| ≤
      ε_t *
        (bipDens P12 U1 U2 * bipDens P13 U1 U3 * bipDens P14 U1 U4 *
         bipDens P23 U2 U3 * bipDens P24 U2 U4 * bipDens P34 U3 U4) *
        (U1.card : ℝ) * (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ)) :
    |k4HyperCount H123 H124 H134 H234 P12 P13 P14 P23 P24 P34 U1 U2 U3 U4 -
      triDens H123 P12 P13 P23 U1 U2 U3 *
      triDens H124 P12 P14 P24 U1 U2 U4 *
      triDens H134 P13 P14 P34 U1 U3 U4 *
      triDens H234 P23 P24 P34 U2 U3 U4 *
      (bipDens P12 U1 U2 * bipDens P13 U1 U3 * bipDens P14 U1 U4 *
       bipDens P23 U2 U3 * bipDens P24 U2 U4 * bipDens P34 U3 U4) *
      (U1.card : ℝ) * (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ)| ≤
    9 * ε_t *
      (bipDens P12 U1 U2 * bipDens P13 U1 U3 * bipDens P14 U1 U4 *
       bipDens P23 U2 U3 * bipDens P24 U2 U4 * bipDens P34 U3 U4) *
      (U1.card : ℝ) * (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ) := by
  let p1 := triDens H123 P12 P13 P23 U1 U2 U3
  let p2 := triDens H124 P12 P14 P24 U1 U2 U4
  let p3 := triDens H134 P13 P14 P34 U1 U3 U4
  let p4 := triDens H234 P23 P24 P34 U2 U3 U4
  have hp1_0 : 0 ≤ p1 := triDens_nonneg _ _ _ _ _ _ _
  have hp1_1 : p1 ≤ 1 := triDens_le_one _ _ _ _ _ _ _
  have hp2_0 : 0 ≤ p2 := triDens_nonneg _ _ _ _ _ _ _
  have hp2_1 : p2 ≤ 1 := triDens_le_one _ _ _ _ _ _ _
  have hp3_0 : 0 ≤ p3 := triDens_nonneg _ _ _ _ _ _ _
  have hp3_1 : p3 ≤ 1 := triDens_le_one _ _ _ _ _ _ _
  have hp4_0 : 0 ≤ p4 := triDens_nonneg _ _ _ _ _ _ _
  have hp4_1 : p4 ≤ 1 := triDens_le_one _ _ _ _ _ _ _
  let D_all : ℝ :=
    (bipDens P12 U1 U2 * bipDens P13 U1 U3 * bipDens P14 U1 U4 *
     bipDens P23 U2 U3 * bipDens P24 U2 U4 * bipDens P34 U3 U4) *
    (U1.card : ℝ) * (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ)
  -- Define the 4 telescoping error sums
  let T1 : ℝ := ∑ x1 ∈ U1, ∑ x2 ∈ U2, ∑ x3 ∈ U3, ∑ x4 ∈ U4,
    if P12 x1 x2 && P13 x1 x3 && P14 x1 x4 && P23 x2 x3 && P24 x2 x4 && P34 x3 x4
    then triadDev H123 P12 P13 P23 p1 x1 x2 x3 *
      (if H124 x1 x2 x4 then (1 : ℝ) else 0) *
      (if H134 x1 x3 x4 then (1 : ℝ) else 0) *
      (if H234 x2 x3 x4 then (1 : ℝ) else 0)
    else 0
  let T2 : ℝ := ∑ x1 ∈ U1, ∑ x2 ∈ U2, ∑ x4 ∈ U4, ∑ x3 ∈ U3,
    if P12 x1 x2 && P14 x1 x4 && P13 x1 x3 && P24 x2 x4 && P23 x2 x3 && P34 x3 x4
    then triadDev H124 P12 P14 P24 p2 x1 x2 x4 *
      p1 *
      (if H134 x1 x3 x4 then (1 : ℝ) else 0) *
      (if H234 x2 x3 x4 then (1 : ℝ) else 0)
    else 0
  let T3 : ℝ := ∑ x1 ∈ U1, ∑ x3 ∈ U3, ∑ x4 ∈ U4, ∑ x2 ∈ U2,
    if P13 x1 x3 && P14 x1 x4 && P12 x1 x2 && P34 x3 x4 && P23 x2 x3 && P24 x2 x4
    then triadDev H134 P13 P14 P34 p3 x1 x3 x4 *
      p1 * p2 * (if H234 x2 x3 x4 then (1 : ℝ) else 0)
    else 0
  let T4 : ℝ := ∑ x2 ∈ U2, ∑ x3 ∈ U3, ∑ x4 ∈ U4, ∑ x1 ∈ U1,
    if P23 x2 x3 && P24 x2 x4 && P12 x1 x2 && P34 x3 x4 && P13 x1 x3 && P14 x1 x4
    then triadDev H234 P23 P24 P34 p4 x2 x3 x4 * p1 * p2 * p3
    else 0
  -- Bound each of T1, T2, T3, T4 by 2 * ε_t * D_all via telescoping_step
  have hT1 : |T1| ≤ 2 * ε_t * D_all := by
    have h := telescoping_step
      (triadDev H123 P12 P13 P23 p1)
      (fun x1 x2 x4 => if H124 x1 x2 x4 then (1 : ℝ) else 0)
      (fun x1 x3 x4 => if H134 x1 x3 x4 then (1 : ℝ) else 0)
      (fun x2 x3 x4 => if H234 x2 x3 x4 then (1 : ℝ) else 0)
      P12 P13 P23 P14 P24 P34 U1 U2 U3 U4 ε_t hε
      (triadDev_supp _ _ _ _ _)
      (fun x _ y _ z _ => triadDev_abs_le_one _ _ _ _ hp1_0 hp1_1 x y z)
      (fun _ _ _ _ _ _ => by split_ifs <;> norm_num)
      (fun _ _ _ _ _ _ => by split_ifs <;> norm_num)
      (fun _ _ _ _ _ _ => by split_ifs <;> norm_num)
      hreg123 hfb123
    have hEq : 2 * ε_t *
        (bipDens P12 U1 U2 * bipDens P13 U1 U3 * bipDens P23 U2 U3 *
         bipDens P14 U1 U4 * bipDens P24 U2 U4 * bipDens P34 U3 U4) *
        (U1.card : ℝ) * (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ) =
        2 * ε_t * D_all := by simp only [D_all]; ring
    rw [hEq] at h
    exact h
  have hT2 : |T2| ≤ 2 * ε_t * D_all := by
    have h := telescoping_step
      (triadDev H124 P12 P14 P24 p2)
      (fun _ _ _ => p1)
      (fun x1 x4 x3 => if H134 x1 x3 x4 then (1 : ℝ) else 0)
      (fun x2 x4 x3 => if H234 x2 x3 x4 then (1 : ℝ) else 0)
      P12 P14 P24 P13 P23 (fun w z => P34 z w) U1 U2 U4 U3 ε_t hε
      (triadDev_supp _ _ _ _ _)
      (fun x _ y _ z _ => triadDev_abs_le_one _ _ _ _ hp2_0 hp2_1 x y z)
      (fun _ _ _ _ _ _ => by rw [abs_of_nonneg hp1_0]; exact hp1_1)
      (fun _ _ _ _ _ _ => by split_ifs <;> norm_num)
      (fun _ _ _ _ _ _ => by split_ifs <;> norm_num)
      hreg124 hfb124
    have hEq : 2 * ε_t *
        (bipDens P12 U1 U2 * bipDens P14 U1 U4 * bipDens P24 U2 U4 *
         bipDens P13 U1 U3 * bipDens P23 U2 U3 * bipDens (fun w z => P34 z w) U4 U3) *
        (U1.card : ℝ) * (U2.card : ℝ) * (U4.card : ℝ) * (U3.card : ℝ) =
        2 * ε_t * D_all := by
      rw [bipDens_flip P34]; simp only [D_all]; ring
    rw [hEq] at h
    exact h
  have hT3 : |T3| ≤ 2 * ε_t * D_all := by
    have h := telescoping_step
      (triadDev H134 P13 P14 P34 p3)
      (fun _ _ _ => p1)
      (fun _ _ _ => p2)
      (fun x3 x4 x2 => if H234 x2 x3 x4 then (1 : ℝ) else 0)
      P13 P14 P34 P12 (fun z y => P23 y z) (fun w y => P24 y w) U1 U3 U4 U2 ε_t hε
      (triadDev_supp _ _ _ _ _)
      (fun x _ y _ z _ => triadDev_abs_le_one _ _ _ _ hp3_0 hp3_1 x y z)
      (fun _ _ _ _ _ _ => by rw [abs_of_nonneg hp1_0]; exact hp1_1)
      (fun _ _ _ _ _ _ => by rw [abs_of_nonneg hp2_0]; exact hp2_1)
      (fun _ _ _ _ _ _ => by split_ifs <;> norm_num)
      hreg134 hfb134
    have hEq : 2 * ε_t *
        (bipDens P13 U1 U3 * bipDens P14 U1 U4 * bipDens P34 U3 U4 *
         bipDens P12 U1 U2 * bipDens (fun z y => P23 y z) U3 U2 *
         bipDens (fun w y => P24 y w) U4 U2) *
        (U1.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ) * (U2.card : ℝ) =
        2 * ε_t * D_all := by
      rw [bipDens_flip P23, bipDens_flip P24]; simp only [D_all]; ring
    rw [hEq] at h
    exact h
  have hT4 : |T4| ≤ 2 * ε_t * D_all := by
    have h := telescoping_step
      (triadDev H234 P23 P24 P34 p4)
      (fun _ _ _ => p1)
      (fun _ _ _ => p2)
      (fun _ _ _ => p3)
      P23 P24 P34 (fun y x => P12 x y) (fun z x => P13 x z) (fun w x => P14 x w)
      U2 U3 U4 U1 ε_t hε
      (triadDev_supp _ _ _ _ _)
      (fun x _ y _ z _ => triadDev_abs_le_one _ _ _ _ hp4_0 hp4_1 x y z)
      (fun _ _ _ _ _ _ => by rw [abs_of_nonneg hp1_0]; exact hp1_1)
      (fun _ _ _ _ _ _ => by rw [abs_of_nonneg hp2_0]; exact hp2_1)
      (fun _ _ _ _ _ _ => by rw [abs_of_nonneg hp3_0]; exact hp3_1)
      hreg234 hfb234
    have hEq : 2 * ε_t *
        (bipDens P23 U2 U3 * bipDens P24 U2 U4 * bipDens P34 U3 U4 *
         bipDens (fun y x => P12 x y) U2 U1 * bipDens (fun z x => P13 x z) U3 U1 *
         bipDens (fun w x => P14 x w) U4 U1) *
        (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ) * (U1.card : ℝ) =
        2 * ε_t * D_all := by
      rw [bipDens_flip P12, bipDens_flip P13, bipDens_flip P14]; simp only [D_all]; ring
    rw [hEq] at h
    exact h
  -- Rewrite T2, T3, T4 in the common summation order (x1, x2, x3, x4)
  have hT2_eq : T2 = ∑ x1 ∈ U1, ∑ x2 ∈ U2, ∑ x3 ∈ U3, ∑ x4 ∈ U4,
      if P12 x1 x2 && P13 x1 x3 && P14 x1 x4 && P23 x2 x3 && P24 x2 x4 && P34 x3 x4
      then p1 * ((if H124 x1 x2 x4 then (1 : ℝ) else 0) - p2) *
        (if H134 x1 x3 x4 then (1 : ℝ) else 0) * (if H234 x2 x3 x4 then (1 : ℝ) else 0)
      else 0 := by
    simp only [T2]
    refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x3 _ => Finset.sum_congr rfl fun x4 _ => ?_
    unfold triadDev
    cases P12 x1 x2; · simp
    cases P13 x1 x3; · simp
    cases P14 x1 x4; · simp
    cases P23 x2 x3; · simp
    cases P24 x2 x4; · simp
    cases P34 x3 x4; · simp
    simp; ring
  have hT3_eq : T3 = ∑ x1 ∈ U1, ∑ x2 ∈ U2, ∑ x3 ∈ U3, ∑ x4 ∈ U4,
      if P12 x1 x2 && P13 x1 x3 && P14 x1 x4 && P23 x2 x3 && P24 x2 x4 && P34 x3 x4
      then p1 * p2 * ((if H134 x1 x3 x4 then (1 : ℝ) else 0) - p3) *
        (if H234 x2 x3 x4 then (1 : ℝ) else 0)
      else 0 := by
    simp only [T3]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    rw [← sum_swap_1_2 U2 U3 U4]
    refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x3 _ =>
      Finset.sum_congr rfl fun x4 _ => ?_
    unfold triadDev
    cases P12 x1 x2; · simp
    cases P13 x1 x3; · simp
    cases P14 x1 x4; · simp
    cases P23 x2 x3; · simp
    cases P24 x2 x4; · simp
    cases P34 x3 x4; · simp
    simp; ring
  have hT4_eq : T4 = ∑ x1 ∈ U1, ∑ x2 ∈ U2, ∑ x3 ∈ U3, ∑ x4 ∈ U4,
      if P12 x1 x2 && P13 x1 x3 && P14 x1 x4 && P23 x2 x3 && P24 x2 x4 && P34 x3 x4
      then p1 * p2 * p3 * ((if H234 x2 x3 x4 then (1 : ℝ) else 0) - p4)
      else 0 := by
    simp only [T4]
    have hsw : ∀ f : α → β → γ → δ → ℝ,
        (∑ x2 ∈ U2, ∑ x3 ∈ U3, ∑ x4 ∈ U4, ∑ x1 ∈ U1, f x1 x2 x3 x4) =
        ∑ x1 ∈ U1, ∑ x2 ∈ U2, ∑ x3 ∈ U3, ∑ x4 ∈ U4, f x1 x2 x3 x4 := by
      intro f
      have h1 : ∀ x2 ∈ U2, (∑ x3 ∈ U3, ∑ x4 ∈ U4, ∑ x1 ∈ U1, f x1 x2 x3 x4) =
          ∑ x1 ∈ U1, ∑ x3 ∈ U3, ∑ x4 ∈ U4, f x1 x2 x3 x4 :=
        fun x2 _ => (sum_swap_1_2 U1 U3 U4 (fun x1 x3 x4 => f x1 x2 x3 x4)).symm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hsw (fun x1 x2 x3 x4 =>
      if P23 x2 x3 && P24 x2 x4 && P12 x1 x2 && P34 x3 x4 && P13 x1 x3 && P14 x1 x4
      then triadDev H234 P23 P24 P34 p4 x2 x3 x4 * p1 * p2 * p3 else 0)]
    refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ =>
      Finset.sum_congr rfl fun x3 _ => Finset.sum_congr rfl fun x4 _ => ?_
    unfold triadDev
    cases P12 x1 x2; · simp
    cases P13 x1 x3; · simp
    cases P14 x1 x4; · simp
    cases P23 x2 x3; · simp
    cases P24 x2 x4; · simp
    cases P34 x3 x4; · simp
    simp; ring
  -- Telescoping identity
  have htelesc :
      k4HyperCount H123 H124 H134 H234 P12 P13 P14 P23 P24 P34 U1 U2 U3 U4 -
        p1 * p2 * p3 * p4 * k4Count P12 P13 P14 P23 P24 P34 U1 U2 U3 U4 =
      T1 + T2 + T3 + T4 := by
    rw [hT2_eq, hT3_eq, hT4_eq]
    unfold k4HyperCount k4Count
    simp only [T1, Finset.mul_sum]
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ =>
      Finset.sum_congr rfl fun x3 _ => Finset.sum_congr rfl fun x4 _ => ?_
    unfold triadDev
    cases P12 x1 x2; · simp
    cases P13 x1 x3; · simp
    cases P14 x1 x4; · simp
    cases P23 x2 x3; · simp
    cases P24 x2 x4; · simp
    cases P34 x3 x4; · simp
    have hHprod : ∀ b1 b2 b3 b4 : Bool,
        (if b1 && b2 && b3 && b4 then (1 : ℝ) else 0) =
        (if b1 then (1 : ℝ) else 0) * (if b2 then (1 : ℝ) else 0) *
        (if b3 then (1 : ℝ) else 0) * (if b4 then (1 : ℝ) else 0) := by
      intro b1 b2 b3 b4; cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> norm_num
    simp only [Bool.and_true, ite_true]
    rw [hHprod]
    ring
  have hp_prod_0 : 0 ≤ p1 * p2 * p3 * p4 := by positivity
  have hp_prod_1 : p1 * p2 * p3 * p4 ≤ 1 := by
    have h12 : p1 * p2 ≤ 1 := by nlinarith
    have h123 : p1 * p2 * p3 ≤ 1 := by nlinarith [mul_nonneg hp1_0 hp2_0]
    nlinarith [mul_nonneg (mul_nonneg hp1_0 hp2_0) hp3_0]
  have hdiff_eq :
      k4HyperCount H123 H124 H134 H234 P12 P13 P14 P23 P24 P34 U1 U2 U3 U4 -
        p1 * p2 * p3 * p4 * D_all =
      (T1 + T2 + T3 + T4) +
        p1 * p2 * p3 * p4 * (k4Count P12 P13 P14 P23 P24 P34 U1 U2 U3 U4 - D_all) := by
    linarith [htelesc]
  have hk4_term :
      |p1 * p2 * p3 * p4 * (k4Count P12 P13 P14 P23 P24 P34 U1 U2 U3 U4 - D_all)| ≤
      ε_t * D_all := by
    rw [abs_mul, abs_of_nonneg hp_prod_0]
    have hle1 : p1 * p2 * p3 * p4 * |k4Count P12 P13 P14 P23 P24 P34 U1 U2 U3 U4 - D_all| ≤
        1 * |k4Count P12 P13 P14 P23 P24 P34 U1 U2 U3 U4 - D_all| :=
      mul_le_mul_of_nonneg_right hp_prod_1 (abs_nonneg _)
    have hEqD : ε_t *
        (bipDens P12 U1 U2 * bipDens P13 U1 U3 * bipDens P14 U1 U4 *
         bipDens P23 U2 U3 * bipDens P24 U2 U4 * bipDens P34 U3 U4) *
        (U1.card : ℝ) * (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ) = ε_t * D_all := by
      simp only [D_all]; ring
    have hk4' : |k4Count P12 P13 P14 P23 P24 P34 U1 U2 U3 U4 - D_all| ≤ ε_t * D_all := by
      have h1 : |k4Count P12 P13 P14 P23 P24 P34 U1 U2 U3 U4 - D_all| ≤
          ε_t *
            (bipDens P12 U1 U2 * bipDens P13 U1 U3 * bipDens P14 U1 U4 *
             bipDens P23 U2 U3 * bipDens P24 U2 U4 * bipDens P34 U3 U4) *
            (U1.card : ℝ) * (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ) := hk4
      linarith [hEqD]
    linarith [hle1, hk4']
  have htri : |k4HyperCount H123 H124 H134 H234 P12 P13 P14 P23 P24 P34 U1 U2 U3 U4 -
        p1 * p2 * p3 * p4 * D_all| ≤
      |T1| + |T2| + |T3| + |T4| +
        |p1 * p2 * p3 * p4 * (k4Count P12 P13 P14 P23 P24 P34 U1 U2 U3 U4 - D_all)| := by
    rw [hdiff_eq]
    have h1 := abs_add_le (T1 + T2 + T3 + T4)
      (p1 * p2 * p3 * p4 * (k4Count P12 P13 P14 P23 P24 P34 U1 U2 U3 U4 - D_all))
    have h2 := abs_add_le (T1 + T2 + T3) T4
    have h3 := abs_add_le (T1 + T2) T3
    have h4 := abs_add_le T1 T2
    linarith
  have hgoal_eq :
      p1 * p2 * p3 * p4 *
        (bipDens P12 U1 U2 * bipDens P13 U1 U3 * bipDens P14 U1 U4 *
         bipDens P23 U2 U3 * bipDens P24 U2 U4 * bipDens P34 U3 U4) *
        (U1.card : ℝ) * (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ) =
      p1 * p2 * p3 * p4 * D_all := by
    simp only [D_all]; ring
  have hRHS_goal :
      9 * ε_t *
        (bipDens P12 U1 U2 * bipDens P13 U1 U3 * bipDens P14 U1 U4 *
         bipDens P23 U2 U3 * bipDens P24 U2 U4 * bipDens P34 U3 U4) *
        (U1.card : ℝ) * (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ) =
      9 * ε_t * D_all := by
    simp only [D_all]; ring
  change |k4HyperCount H123 H124 H134 H234 P12 P13 P14 P23 P24 P34 U1 U2 U3 U4 -
      p1 * p2 * p3 * p4 *
        (bipDens P12 U1 U2 * bipDens P13 U1 U3 * bipDens P14 U1 U4 *
         bipDens P23 U2 U3 * bipDens P24 U2 U4 * bipDens P34 U3 U4) *
        (U1.card : ℝ) * (U2.card : ℝ) * (U3.card : ℝ) * (U4.card : ℝ)| ≤ _
  rw [hgoal_eq, hRHS_goal]
  linarith


end HypergraphCounting

/- ### Section 3: Diamond, Pyramid, FaceCountBounds, and Bridge to H2 -/

section BridgeH2

variable {α β γ δ : Type*}

private lemma bool_diamond_eq (b14 b130 b131 b340 b341 : Bool) :
    (if (b14 && b130 && b131 && b340 && b341) = true then (1 : ℝ) else 0) =
    if b130 = true then if b131 = true then if b340 = true then if b341 = true then
      if b14 = true then (1 : ℝ) else 0
    else 0 else 0 else 0 else 0 := by
  cases b130; · simp
  cases b131; · simp
  cases b340; · simp
  cases b341; · simp
  cases b14 <;> simp

lemma diamondCount_eq_sum_bipSum
    (P13 : α → γ → Bool) (P14 : α → δ → Bool) (P34 : γ → δ → Bool)
    (U : Finset α) (W : Finset γ) (X : Finset δ) :
    diamondCount P13 P14 P34 U W X =
      ∑ z0 ∈ W, ∑ z1 ∈ W,
        bipSum P14
          ((U.filter (fun x => P13 x z0 = true)).filter (fun x => P13 x z1 = true))
          ((X.filter (fun w => P34 z0 w = true)).filter (fun w => P34 z1 w = true)) := by
  unfold diamondCount bipSum
  rw [sum_swap_2_2 U X W W]
  refine Finset.sum_congr rfl fun z0 _ => Finset.sum_congr rfl fun z1 _ => ?_
  simp_rw [Finset.sum_filter, ite_sum_zero]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ =>
    bool_diamond_eq (P14 x w) (P13 x z0) (P13 x z1) (P34 z0 w) (P34 z1 w)

lemma diamondCount_approx
    {P13 : α → γ → Bool} {P14 : α → δ → Bool} {P34 : γ → δ → Bool}
    {U : Finset α} {W : Finset γ} {X : Finset δ} {ε : ℝ}
    (h13 : IsBipReg P13 U W ε) (h14 : IsBipReg P14 U X ε) (h34 : IsBipReg P34 W X ε)
    (hε : 0 ≤ ε) :
    diamondCount P13 P14 P34 U W X ≤
      bipDens P13 U W ^ 2 * bipDens P14 U X * bipDens P34 W X ^ 2 *
        (U.card : ℝ) * (W.card : ℝ) ^ 2 * (X.card : ℝ) +
      13 * ε * (U.card : ℝ) * (W.card : ℝ) ^ 2 * (X.card : ℝ) := by
  let d13 := bipDens P13 U W
  let d14 := bipDens P14 U X
  let d34 := bipDens P34 W X
  have hd13_0 : 0 ≤ d13 := bipDens_nonneg P13 U W
  have hd13_1 : d13 ≤ 1 := bipDens_le_one P13 U W
  have hd13_2 : d13 ^ 2 ≤ 1 := by nlinarith
  have hd14_0 : 0 ≤ d14 := bipDens_nonneg P14 U X
  have hd14_1 : d14 ≤ 1 := bipDens_le_one P14 U X
  let Uz : γ → γ → Finset α := fun z0 z1 =>
    (U.filter (fun x => P13 x z0 = true)).filter (fun x => P13 x z1 = true)
  let Xz : γ → γ → Finset δ := fun z0 z1 =>
    (X.filter (fun w => P34 z0 w = true)).filter (fun w => P34 z1 w = true)
  rw [diamondCount_eq_sum_bipSum]
  have hpt : ∀ z0 ∈ W, ∀ z1 ∈ W,
      bipSum P14 (Uz z0 z1) (Xz z0 z1) ≤
        d13 ^ 2 * d14 * d34 ^ 2 * (U.card : ℝ) * (X.card : ℝ) +
        ε * (U.card : ℝ) * (X.card : ℝ) +
        (X.card : ℝ) * |((Uz z0 z1).card : ℝ) - d13 ^ 2 * (U.card : ℝ)| +
        (U.card : ℝ) * |((Xz z0 z1).card : ℝ) - d34 ^ 2 * (X.card : ℝ)| := by
    intro z0 _ z1 _
    have hUz_sub : Uz z0 z1 ⊆ U :=
      Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hXz_sub : Xz z0 z1 ⊆ X :=
      Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hXz_le : ((Xz z0 z1).card : ℝ) ≤ (X.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hXz_sub)
    have hreg : bipSum P14 (Uz z0 z1) (Xz z0 z1) -
        d14 * ((Uz z0 z1).card : ℝ) * ((Xz z0 z1).card : ℝ) ≤
        ε * (U.card : ℝ) * (X.card : ℝ) :=
      (abs_le.mp (bipReg_sum_sub_le h14 hε hUz_sub hXz_sub)).2
    have hsp : d14 * ((Uz z0 z1).card : ℝ) * ((Xz z0 z1).card : ℝ) -
        d13 ^ 2 * d14 * d34 ^ 2 * (U.card : ℝ) * (X.card : ℝ) =
        d14 * (((Uz z0 z1).card : ℝ) - d13 ^ 2 * (U.card : ℝ)) * ((Xz z0 z1).card : ℝ) +
        d14 * (d13 ^ 2 * (U.card : ℝ)) * (((Xz z0 z1).card : ℝ) - d34 ^ 2 * (X.card : ℝ)) := by
      ring
    have ht1 : d14 * (((Uz z0 z1).card : ℝ) - d13 ^ 2 * (U.card : ℝ)) * ((Xz z0 z1).card : ℝ) ≤
        (X.card : ℝ) * |((Uz z0 z1).card : ℝ) - d13 ^ 2 * (U.card : ℝ)| := by
      have ha := le_abs_self (d14 * (((Uz z0 z1).card : ℝ) - d13 ^ 2 * (U.card : ℝ)) * ((Xz z0 z1).card : ℝ))
      rw [abs_mul, abs_mul, abs_of_nonneg hd14_0,
        abs_of_nonneg (a := ((Xz z0 z1).card : ℝ)) (Nat.cast_nonneg _)] at ha
      have h1 : d14 * |((Uz z0 z1).card : ℝ) - d13 ^ 2 * (U.card : ℝ)| ≤
          |((Uz z0 z1).card : ℝ) - d13 ^ 2 * (U.card : ℝ)| :=
        mul_le_of_le_one_left (abs_nonneg _) hd14_1
      have h2 := mul_le_mul h1 hXz_le (Nat.cast_nonneg _) (abs_nonneg _)
      have hr : |((Uz z0 z1).card : ℝ) - d13 ^ 2 * (U.card : ℝ)| * (X.card : ℝ) =
          (X.card : ℝ) * |((Uz z0 z1).card : ℝ) - d13 ^ 2 * (U.card : ℝ)| := mul_comm _ _
      linarith
    have ht2 : d14 * (d13 ^ 2 * (U.card : ℝ)) * (((Xz z0 z1).card : ℝ) - d34 ^ 2 * (X.card : ℝ)) ≤
        (U.card : ℝ) * |((Xz z0 z1).card : ℝ) - d34 ^ 2 * (X.card : ℝ)| := by
      have ha := le_abs_self (d14 * (d13 ^ 2 * (U.card : ℝ)) * (((Xz z0 z1).card : ℝ) - d34 ^ 2 * (X.card : ℝ)))
      have hnn : 0 ≤ d14 * (d13 ^ 2 * (U.card : ℝ)) :=
        mul_nonneg hd14_0 (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      rw [abs_mul, abs_of_nonneg hnn] at ha
      have h1 : d14 * (d13 ^ 2 * (U.card : ℝ)) ≤ (U.card : ℝ) :=
        le_trans (mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hd14_1)
          (mul_le_of_le_one_left (Nat.cast_nonneg _) hd13_2)
      have h2 := mul_le_mul_of_nonneg_right h1
        (abs_nonneg (((Xz z0 z1).card : ℝ) - d34 ^ 2 * (X.card : ℝ)))
      linarith
    linarith
  have hs13 : ∑ z0 ∈ W, ∑ z1 ∈ W, |((Uz z0 z1).card : ℝ) - d13 ^ 2 * (U.card : ℝ)| ≤
      6 * ε * (W.card : ℝ) ^ 2 * (U.card : ℝ) := by
    have h := bipReg_two_step_abs_sum h13.symm hε Finset.Subset.rfl
    rw [bipDens_symm P13 U W] at h
    exact h
  have hs34 : ∑ z0 ∈ W, ∑ z1 ∈ W, |((Xz z0 z1).card : ℝ) - d34 ^ 2 * (X.card : ℝ)| ≤
      6 * ε * (W.card : ℝ) ^ 2 * (X.card : ℝ) :=
    bipReg_two_step_abs_sum h34 hε Finset.Subset.rfl
  calc ∑ z0 ∈ W, ∑ z1 ∈ W, bipSum P14 (Uz z0 z1) (Xz z0 z1)
      ≤ ∑ z0 ∈ W, ∑ z1 ∈ W,
          (d13 ^ 2 * d14 * d34 ^ 2 * (U.card : ℝ) * (X.card : ℝ) +
           ε * (U.card : ℝ) * (X.card : ℝ) +
           (X.card : ℝ) * |((Uz z0 z1).card : ℝ) - d13 ^ 2 * (U.card : ℝ)| +
           (U.card : ℝ) * |((Xz z0 z1).card : ℝ) - d34 ^ 2 * (X.card : ℝ)|) :=
        Finset.sum_le_sum fun z0 hz0 => Finset.sum_le_sum fun z1 hz1 => hpt z0 hz0 z1 hz1
    _ = (W.card : ℝ) ^ 2 * (d13 ^ 2 * d14 * d34 ^ 2 * (U.card : ℝ) * (X.card : ℝ) +
          ε * (U.card : ℝ) * (X.card : ℝ)) +
        (X.card : ℝ) * (∑ z0 ∈ W, ∑ z1 ∈ W, |((Uz z0 z1).card : ℝ) - d13 ^ 2 * (U.card : ℝ)|) +
        (U.card : ℝ) * (∑ z0 ∈ W, ∑ z1 ∈ W, |((Xz z0 z1).card : ℝ) - d34 ^ 2 * (X.card : ℝ)|) := by
        simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, sq, mul_assoc]
        ring
    _ ≤ (W.card : ℝ) ^ 2 * (d13 ^ 2 * d14 * d34 ^ 2 * (U.card : ℝ) * (X.card : ℝ) +
          ε * (U.card : ℝ) * (X.card : ℝ)) +
        (X.card : ℝ) * (6 * ε * (W.card : ℝ) ^ 2 * (U.card : ℝ)) +
        (U.card : ℝ) * (6 * ε * (W.card : ℝ) ^ 2 * (X.card : ℝ)) := by
        apply add_le_add
        · apply add_le_add le_rfl
          exact mul_le_mul_of_nonneg_left hs13 (Nat.cast_nonneg _)
        · exact mul_le_mul_of_nonneg_left hs34 (Nat.cast_nonneg _)
    _ = d13 ^ 2 * d14 * d34 ^ 2 * (U.card : ℝ) * (W.card : ℝ) ^ 2 * (X.card : ℝ) +
        13 * ε * (U.card : ℝ) * (W.card : ℝ) ^ 2 * (X.card : ℝ) := by ring

private lemma card_filter3_sq_eq (W : Finset γ) (p1 p2 p3 : γ → Bool) :
    ((((W.filter (fun z => p1 z = true)).filter (fun z => p2 z = true)).filter
        (fun z => p3 z = true)).card : ℝ) ^ 2 =
    ∑ z0 ∈ W, ∑ z1 ∈ W,
      if p1 z0 && p1 z1 && p2 z0 && p2 z1 && p3 z0 && p3 z1 then (1 : ℝ) else 0 := by
  have h1 : ((((W.filter (fun z => p1 z = true)).filter (fun z => p2 z = true)).filter
        (fun z => p3 z = true)).card : ℝ) =
      ∑ z ∈ W, if p1 z && p2 z && p3 z then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    cases p1 z; · simp
    cases p2 z; · simp
    cases p3 z <;> simp
  rw [h1, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z0 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z1 _ => ?_
  cases p1 z0; · simp
  cases p1 z1; · simp
  cases p2 z0; · simp
  cases p2 z1; · simp
  cases p3 z0; · simp
  cases p3 z1 <;> simp

private lemma bool_pyramid_eq (b1 b2 b3 b4 c1 c2 c3 c4 : Bool) :
    (if (b1 && b2 && b3 && b4 && c1 && c2 && c3 && c4) = true then (1 : ℝ) else 0) =
    if c1 = true then if c2 = true then
      if (c3 && c4 && b1 && b2 && b3 && b4) = true then (1 : ℝ) else 0
    else 0 else 0 := by
  cases c1; · simp
  cases c2; · simp
  cases c3; · simp
  cases c4; · simp
  cases b1; · simp
  cases b2; · simp
  cases b3; · simp
  cases b4 <;> simp

lemma pyramidCount_eq_sum_sq
    (P23 : β → γ → Bool) (P24 : β → δ → Bool) (P34 : γ → δ → Bool)
    (V : Finset β) (W : Finset γ) (X : Finset δ) :
    pyramidCount P23 P24 P34 V W X =
      ∑ w ∈ X,
        ∑ y0 ∈ V.filter (fun y => P24 y w = true),
        ∑ y1 ∈ V.filter (fun y => P24 y w = true),
          ((((W.filter (fun z => P34 z w = true)).filter (fun z => P23 y0 z = true)).filter
            (fun z => P23 y1 z = true)).card : ℝ) ^ 2 := by
  unfold pyramidCount
  rw [← sum_swap_1_4 X V V W W]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp_rw [Finset.sum_filter, ite_sum_zero, card_filter3_sq_eq, ite_sum_zero]
  refine Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun y1 _ =>
    Finset.sum_congr rfl fun z0 _ => Finset.sum_congr rfl fun z1 _ =>
      bool_pyramid_eq (P23 y0 z0) (P23 y0 z1) (P23 y1 z0) (P23 y1 z1)
        (P24 y0 w) (P24 y1 w) (P34 z0 w) (P34 z1 w)

lemma pyramidCount_approx
    {P23 : β → γ → Bool} {P24 : β → δ → Bool} {P34 : γ → δ → Bool}
    {V : Finset β} {W : Finset γ} {X : Finset δ} {ε : ℝ}
    (h23 : IsBipReg P23 V W ε) (h24 : IsBipReg P24 V X ε) (h34 : IsBipReg P34 W X ε)
    (hε : 0 ≤ ε) :
    pyramidCount P23 P24 P34 V W X ≤
      bipDens P23 V W ^ 4 * bipDens P24 V X ^ 2 * bipDens P34 W X ^ 2 *
        (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) +
      24 * ε * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) := by
  let d23 := bipDens P23 V W
  let d24 := bipDens P24 V X
  let d34 := bipDens P34 W X
  have hd23_0 : 0 ≤ d23 := bipDens_nonneg P23 V W
  have hd23_1 : d23 ≤ 1 := bipDens_le_one P23 V W
  have hd23_2 : d23 ^ 2 ≤ 1 := by nlinarith
  have hd23_4 : d23 ^ 4 ≤ 1 := by nlinarith [sq_nonneg d23]
  have hd24_0 : 0 ≤ d24 := bipDens_nonneg P24 V X
  have hd24_1 : d24 ≤ 1 := bipDens_le_one P24 V X
  have hd34_0 : 0 ≤ d34 := bipDens_nonneg P34 W X
  have hd34_1 : d34 ≤ 1 := bipDens_le_one P34 W X
  let Vw : δ → Finset β := fun w => V.filter (fun y => P24 y w = true)
  let Ww : δ → Finset γ := fun w => W.filter (fun z => P34 z w = true)
  rw [pyramidCount_eq_sum_sq]
  have hinner : ∀ w ∈ X,
      (∑ y0 ∈ Vw w, ∑ y1 ∈ Vw w,
        ((((Ww w).filter (fun z => P23 y0 z = true)).filter
          (fun z => P23 y1 z = true)).card : ℝ) ^ 2) ≤
      d23 ^ 4 * ((Vw w).card : ℝ) ^ 2 * ((Ww w).card : ℝ) ^ 2 +
      12 * ε * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := by
    intro w _
    have hWw_sub : Ww w ⊆ W := Finset.filter_subset _ _
    have hWw_le : ((Ww w).card : ℝ) ≤ (W.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hWw_sub)
    have hconst : d23 ^ 4 * ((Vw w).card : ℝ) ^ 2 * ((Ww w).card : ℝ) ^ 2 =
        ∑ _y0 ∈ Vw w, ∑ _y1 ∈ Vw w, (d23 ^ 2 * ((Ww w).card : ℝ)) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hdiff :
        (∑ y0 ∈ Vw w, ∑ y1 ∈ Vw w,
          ((((Ww w).filter (fun z => P23 y0 z = true)).filter
            (fun z => P23 y1 z = true)).card : ℝ) ^ 2) -
        d23 ^ 4 * ((Vw w).card : ℝ) ^ 2 * ((Ww w).card : ℝ) ^ 2 ≤
        12 * ε * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := by
      rw [hconst, ← Finset.sum_sub_distrib]
      have h1 : (∑ y0 ∈ Vw w, ((∑ y1 ∈ Vw w,
            ((((Ww w).filter (fun z => P23 y0 z = true)).filter
              (fun z => P23 y1 z = true)).card : ℝ) ^ 2) -
            ∑ _y1 ∈ Vw w, (d23 ^ 2 * ((Ww w).card : ℝ)) ^ 2)) ≤
          ∑ y0 ∈ Vw w, ∑ y1 ∈ Vw w,
            2 * (W.card : ℝ) *
              |((((Ww w).filter (fun z => P23 y0 z = true)).filter
                (fun z => P23 y1 z = true)).card : ℝ) - d23 ^ 2 * ((Ww w).card : ℝ)| := by
        refine Finset.sum_le_sum fun y0 _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun y1 _ => ?_
        have hN_le : ((((Ww w).filter (fun z => P23 y0 z = true)).filter
            (fun z => P23 y1 z = true)).card : ℝ) ≤ (W.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Finset.Subset.trans (Finset.filter_subset _ _)
            (Finset.Subset.trans (Finset.filter_subset _ _) hWw_sub)))
        have hdW_le : d23 ^ 2 * ((Ww w).card : ℝ) ≤ (W.card : ℝ) :=
          le_trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hd23_2) hWw_le
        exact (le_abs_self _).trans (abs_sq_sub_sq_le (Nat.cast_nonneg _) hN_le
          (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hdW_le)
      have h2 : (∑ y0 ∈ Vw w, ∑ y1 ∈ Vw w,
            2 * (W.card : ℝ) *
              |((((Ww w).filter (fun z => P23 y0 z = true)).filter
                (fun z => P23 y1 z = true)).card : ℝ) - d23 ^ 2 * ((Ww w).card : ℝ)|) ≤
          ∑ y0 ∈ V, ∑ y1 ∈ V,
            2 * (W.card : ℝ) *
              |((((Ww w).filter (fun z => P23 y0 z = true)).filter
                (fun z => P23 y1 z = true)).card : ℝ) - d23 ^ 2 * ((Ww w).card : ℝ)| := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Finset.sum_nonneg fun _ _ =>
            mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (abs_nonneg _))).trans ?_
        refine Finset.sum_le_sum fun y0 _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (abs_nonneg _))
      have h3 : (∑ y0 ∈ V, ∑ y1 ∈ V,
            2 * (W.card : ℝ) *
              |((((Ww w).filter (fun z => P23 y0 z = true)).filter
                (fun z => P23 y1 z = true)).card : ℝ) - d23 ^ 2 * ((Ww w).card : ℝ)|) ≤
          12 * ε * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := by
        simp_rw [← Finset.mul_sum]
        have hstep : ∑ y0 ∈ V, ∑ y1 ∈ V,
            |((((Ww w).filter (fun z => P23 y0 z = true)).filter
                (fun z => P23 y1 z = true)).card : ℝ) - d23 ^ 2 * ((Ww w).card : ℝ)| ≤
            6 * ε * (V.card : ℝ) ^ 2 * (W.card : ℝ) :=
          bipReg_two_step_abs_sum h23 hε hWw_sub
        have hm := mul_le_mul_of_nonneg_left hstep
          (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (Nat.cast_nonneg W.card))
        have hring : 2 * (W.card : ℝ) * (6 * ε * (V.card : ℝ) ^ 2 * (W.card : ℝ)) =
            12 * ε * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := by ring
        linarith
      exact h1.trans (h2.trans h3)
    linarith
  have hmid : ∀ w ∈ X,
      d23 ^ 4 * ((Vw w).card : ℝ) ^ 2 * ((Ww w).card : ℝ) ^ 2 ≤
      d23 ^ 4 * d24 ^ 2 * d34 ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 +
      2 * (V.card : ℝ) * (W.card : ℝ) ^ 2 * |((Vw w).card : ℝ) - d24 * (V.card : ℝ)| +
      2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) * |((Ww w).card : ℝ) - d34 * (W.card : ℝ)| := by
    intro w _
    have hVw_le : ((Vw w).card : ℝ) ≤ (V.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    have hWw_le : ((Ww w).card : ℝ) ≤ (W.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    have hdV_le : d24 * (V.card : ℝ) ≤ (V.card : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) hd24_1
    have hdW_le : d34 * (W.card : ℝ) ≤ (W.card : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) hd34_1
    have hsp : d23 ^ 4 * ((Vw w).card : ℝ) ^ 2 * ((Ww w).card : ℝ) ^ 2 -
        d23 ^ 4 * d24 ^ 2 * d34 ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 =
        d23 ^ 4 * (((Vw w).card : ℝ) ^ 2 - (d24 * (V.card : ℝ)) ^ 2) * ((Ww w).card : ℝ) ^ 2 +
        d23 ^ 4 * (d24 * (V.card : ℝ)) ^ 2 * (((Ww w).card : ℝ) ^ 2 - (d34 * (W.card : ℝ)) ^ 2) := by
      ring
    have ht1 : d23 ^ 4 * (((Vw w).card : ℝ) ^ 2 - (d24 * (V.card : ℝ)) ^ 2) * ((Ww w).card : ℝ) ^ 2 ≤
        2 * (V.card : ℝ) * (W.card : ℝ) ^ 2 * |((Vw w).card : ℝ) - d24 * (V.card : ℝ)| := by
      have ha := le_abs_self
        (d23 ^ 4 * (((Vw w).card : ℝ) ^ 2 - (d24 * (V.card : ℝ)) ^ 2) * ((Ww w).card : ℝ) ^ 2)
      rw [abs_mul, abs_mul, abs_of_nonneg (a := d23 ^ 4) (pow4_nonneg _),
        abs_of_nonneg (a := ((Ww w).card : ℝ) ^ 2) (sq_nonneg _)] at ha
      have hsqW : ((Ww w).card : ℝ) ^ 2 ≤ (W.card : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hWw_le 2
      have h1 : d23 ^ 4 * |((Vw w).card : ℝ) ^ 2 - (d24 * (V.card : ℝ)) ^ 2| ≤
          2 * (V.card : ℝ) * |((Vw w).card : ℝ) - d24 * (V.card : ℝ)| :=
        (mul_le_of_le_one_left (abs_nonneg _) hd23_4).trans
          (abs_sq_sub_sq_le (Nat.cast_nonneg _) hVw_le (mul_nonneg hd24_0 (Nat.cast_nonneg _)) hdV_le)
      have h2 := mul_le_mul h1 hsqW (sq_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (abs_nonneg _))
      have hr : (2 * (V.card : ℝ) * |((Vw w).card : ℝ) - d24 * (V.card : ℝ)|) * (W.card : ℝ) ^ 2 =
          2 * (V.card : ℝ) * (W.card : ℝ) ^ 2 * |((Vw w).card : ℝ) - d24 * (V.card : ℝ)| := by ring
      linarith
    have ht2 : d23 ^ 4 * (d24 * (V.card : ℝ)) ^ 2 * (((Ww w).card : ℝ) ^ 2 - (d34 * (W.card : ℝ)) ^ 2) ≤
        2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) * |((Ww w).card : ℝ) - d34 * (W.card : ℝ)| := by
      have ha := le_abs_self
        (d23 ^ 4 * (d24 * (V.card : ℝ)) ^ 2 * (((Ww w).card : ℝ) ^ 2 - (d34 * (W.card : ℝ)) ^ 2))
      rw [abs_mul, abs_of_nonneg (mul_nonneg (pow4_nonneg _) (sq_nonneg _))] at ha
      have hsqV : (d24 * (V.card : ℝ)) ^ 2 ≤ (V.card : ℝ) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hd24_0 (Nat.cast_nonneg _)) hdV_le 2
      have h1 : d23 ^ 4 * (d24 * (V.card : ℝ)) ^ 2 ≤ (V.card : ℝ) ^ 2 :=
        (mul_le_of_le_one_left (sq_nonneg _) hd23_4).trans hsqV
      have h2 := mul_le_mul h1
        (abs_sq_sub_sq_le (Nat.cast_nonneg _) hWw_le (mul_nonneg hd34_0 (Nat.cast_nonneg _)) hdW_le)
        (abs_nonneg _) (sq_nonneg _)
      have hr : (V.card : ℝ) ^ 2 * (2 * (W.card : ℝ) * |((Ww w).card : ℝ) - d34 * (W.card : ℝ)|) =
          2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) * |((Ww w).card : ℝ) - d34 * (W.card : ℝ)| := by ring
      linarith
    linarith
  have hs24 : ∑ w ∈ X, |((Vw w).card : ℝ) - d24 * (V.card : ℝ)| ≤
      3 * ε * (X.card : ℝ) * (V.card : ℝ) := by
    have h := bipReg_sum_abs_deg_sub h24.symm hε Finset.Subset.rfl
    rw [bipDens_symm P24 V X] at h
    exact h
  have hs34 : ∑ w ∈ X, |((Ww w).card : ℝ) - d34 * (W.card : ℝ)| ≤
      3 * ε * (X.card : ℝ) * (W.card : ℝ) := by
    have h := bipReg_sum_abs_deg_sub h34.symm hε Finset.Subset.rfl
    rw [bipDens_symm P34 W X] at h
    exact h
  calc ∑ w ∈ X, ∑ y0 ∈ Vw w, ∑ y1 ∈ Vw w,
        ((((Ww w).filter (fun z => P23 y0 z = true)).filter
          (fun z => P23 y1 z = true)).card : ℝ) ^ 2
      ≤ ∑ w ∈ X,
          (d23 ^ 4 * d24 ^ 2 * d34 ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 +
           12 * ε * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 +
           2 * (V.card : ℝ) * (W.card : ℝ) ^ 2 * |((Vw w).card : ℝ) - d24 * (V.card : ℝ)| +
           2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) * |((Ww w).card : ℝ) - d34 * (W.card : ℝ)|) := by
        refine Finset.sum_le_sum fun w hw => ?_
        have h1 := hinner w hw
        have h2 := hmid w hw
        linarith
    _ = (X.card : ℝ) * (d23 ^ 4 * d24 ^ 2 * d34 ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 +
          12 * ε * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2) +
        2 * (V.card : ℝ) * (W.card : ℝ) ^ 2 * (∑ w ∈ X, |((Vw w).card : ℝ) - d24 * (V.card : ℝ)|) +
        2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) * (∑ w ∈ X, |((Ww w).card : ℝ) - d34 * (W.card : ℝ)|) := by
        simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        ring
    _ ≤ (X.card : ℝ) * (d23 ^ 4 * d24 ^ 2 * d34 ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 +
          12 * ε * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2) +
        2 * (V.card : ℝ) * (W.card : ℝ) ^ 2 * (3 * ε * (X.card : ℝ) * (V.card : ℝ)) +
        2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) * (3 * ε * (X.card : ℝ) * (W.card : ℝ)) := by
        apply add_le_add
        · apply add_le_add le_rfl
          exact mul_le_mul_of_nonneg_left hs24
            (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _))
        · exact mul_le_mul_of_nonneg_left hs34
            (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Nat.cast_nonneg _))
    _ = d23 ^ 4 * d24 ^ 2 * d34 ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) +
        24 * ε * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) := by ring

lemma octCommonNbrErr_le
    {P12 : α → β → Bool} {P13 : α → γ → Bool} {P23 : β → γ → Bool}
    {P14 : α → δ → Bool} {P24 : β → δ → Bool} {P34 : γ → δ → Bool}
    {U : Finset α} {V : Finset β} {W : Finset γ} {X : Finset δ} {ε : ℝ}
    (h14 : IsBipReg P14 U X ε) (h24 : IsBipReg P24 V X ε) (h34 : IsBipReg P34 W X ε)
    (hε : 0 ≤ ε) :
    octCommonNbrErr P12 P13 P23 P14 P24 P34 U V W X
        (bipDens P14 U X) (bipDens P24 V X) (bipDens P34 W X) ≤
      18 * ε * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) := by
  have hcard : ∀ x0 x1 y0 y1 z0 z1,
      octCommonNbr P14 P24 P34 X x0 x1 y0 y1 z0 z1 =
      ((X.filter (fun w =>
        (P14 x0 w && P14 x1 w && P24 y0 w && P24 y1 w && P34 z0 w && P34 z1 w) = true)).card : ℝ) := by
    intro x0 x1 y0 y1 z0 z1
    unfold octCommonNbr
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  have hle : octCommonNbrErr P12 P13 P23 P14 P24 P34 U V W X
        (bipDens P14 U X) (bipDens P24 V X) (bipDens P34 W X) ≤
      ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
        |((X.filter (fun w =>
            (P14 x0 w && P14 x1 w && P24 y0 w && P24 y1 w && P34 z0 w && P34 z1 w) = true)).card : ℝ) -
          ((bipDens P14 U X) ^ 2 * (bipDens P24 V X) ^ 2 * (bipDens P34 W X) ^ 2) * (X.card : ℝ)| := by
    unfold octCommonNbrErr
    refine Finset.sum_le_sum fun x0 _ => Finset.sum_le_sum fun x1 _ =>
      Finset.sum_le_sum fun y0 _ => Finset.sum_le_sum fun y1 _ =>
      Finset.sum_le_sum fun z0 _ => Finset.sum_le_sum fun z1 _ => ?_
    rw [hcard]
    have hring : bipDens P14 U X ^ 2 * bipDens P24 V X ^ 2 * bipDens P34 W X ^ 2 * (X.card : ℝ) =
        ((bipDens P14 U X) ^ 2 * (bipDens P24 V X) ^ 2 * (bipDens P34 W X) ^ 2) * (X.card : ℝ) := by ring
    rw [hring]
    split_ifs
    · exact le_rfl
    · exact abs_nonneg _
  exact hle.trans (octCommonNbr_approx h14 h24 h34 hε)

private lemma pow_le_pow_small {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {m n : ℕ} (hmn : m ≤ n) :
    x ^ n ≤ x ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add]
  exact mul_le_of_le_one_right (pow_nonneg hx0 _) (pow_le_one₀ hx0 hx1)

lemma mkFaceCountBounds
    {P12 : α → β → Bool} {P13 : α → γ → Bool} {P23 : β → γ → Bool}
    {P14 : α → δ → Bool} {P24 : β → δ → Bool} {P34 : γ → δ → Bool}
    {U : Finset α} {V : Finset β} {W : Finset γ} {X : Finset δ}
    {εt dm εp : ℝ}
    (hεt : 0 < εt) (hdm : 0 < dm)
    (hεp_nn : 0 ≤ εp)
    (hεp_le : εp ≤ (min εt 1) ^ 8 * (min dm 1) ^ 18 / 40)
    (h12 : IsBipReg P12 U V εp) (h13 : IsBipReg P13 U W εp) (h23 : IsBipReg P23 V W εp)
    (h14 : IsBipReg P14 U X εp) (h24 : IsBipReg P24 V X εp) (h34 : IsBipReg P34 W X εp)
    (hd12 : dm ≤ bipDens P12 U V) (hd13 : dm ≤ bipDens P13 U W) (hd23 : dm ≤ bipDens P23 V W)
    (hd14 : dm ≤ bipDens P14 U X) (hd24 : dm ≤ bipDens P24 V X) (hd34 : dm ≤ bipDens P34 W X) :
    FaceCountBounds P12 P13 P23 P14 P24 P34 U V W X εt := by
  let e := min εt 1
  let d := min dm 1
  have he0 : 0 ≤ e := (lt_min hεt zero_lt_one).le
  have he1 : e ≤ 1 := min_le_right _ _
  have he_le : e ≤ εt := min_le_left _ _
  have hd0 : 0 ≤ d := (lt_min hdm zero_lt_one).le
  have hd1 : d ≤ 1 := min_le_right _ _
  have hd_le : d ≤ dm := min_le_left _ _
  have h12' : d ≤ bipDens P12 U V := hd_le.trans hd12
  have h13' : d ≤ bipDens P13 U W := hd_le.trans hd13
  have h23' : d ≤ bipDens P23 V W := hd_le.trans hd23
  have h14' : d ≤ bipDens P14 U X := hd_le.trans hd14
  have h24' : d ≤ bipDens P24 V X := hd_le.trans hd24
  have h34' : d ≤ bipDens P34 W X := hd_le.trans hd34
  have he8_le1 : e ^ 8 ≤ 1 := pow_le_one₀ he0 he1
  have he8_le : e ^ 8 ≤ εt ^ 8 := pow_le_pow_left₀ he0 he_le 8
  have hεp_le' : εp ≤ e ^ 8 * d ^ 18 / 40 := hεp_le
  have h40 : 40 * εp ≤ e ^ 8 * d ^ 18 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- hTri
    have happrox := (abs_le.mp (triCount_approx h12 h14 h24 hεp_nn)).2
    have hcoeff : 10 * εp ≤ bipDens P12 U V * bipDens P14 U X * bipDens P24 V X := by
      have h1 : 10 * εp ≤ e ^ 8 * d ^ 18 := by linarith
      have h2 : e ^ 8 * d ^ 18 ≤ d ^ 3 :=
        (mul_le_of_le_one_left (pow_nonneg hd0 18) he8_le1).trans (pow_le_pow_small hd0 hd1 (by omega))
      have h3 : d ^ 3 ≤ bipDens P12 U V * bipDens P14 U X * bipDens P24 V X := by
        have ha : d * d ≤ bipDens P12 U V * bipDens P14 U X := mul_le_mul h12' h14' hd0 (hd0.trans h12')
        have hb : (d * d) * d ≤ (bipDens P12 U V * bipDens P14 U X) * bipDens P24 V X :=
          mul_le_mul ha h24' hd0 (mul_nonneg (hd0.trans h12') (hd0.trans h14'))
        have hc : d ^ 3 = (d * d) * d := by ring
        linarith
      linarith
    have hm := mul_le_mul_of_nonneg_right hcoeff
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg U.card) (Nat.cast_nonneg V.card)) (Nat.cast_nonneg X.card))
    have hr1 : 10 * εp * ((U.card : ℝ) * (V.card : ℝ) * (X.card : ℝ)) =
        10 * εp * (U.card : ℝ) * (V.card : ℝ) * (X.card : ℝ) := by ring
    have hr2 : bipDens P12 U V * bipDens P14 U X * bipDens P24 V X *
        ((U.card : ℝ) * (V.card : ℝ) * (X.card : ℝ)) =
        bipDens P12 U V * bipDens P14 U X * bipDens P24 V X *
          (U.card : ℝ) * (V.card : ℝ) * (X.card : ℝ) := by ring
    have hr3 : 2 * (bipDens P12 U V * bipDens P14 U X * bipDens P24 V X) *
        (U.card : ℝ) * (V.card : ℝ) * (X.card : ℝ) =
        2 * (bipDens P12 U V * bipDens P14 U X * bipDens P24 V X *
          (U.card : ℝ) * (V.card : ℝ) * (X.card : ℝ)) := by ring
    linarith
  · -- hDiamond
    have happrox := diamondCount_approx h13 h14 h34 hεp_nn
    have hcoeff : 13 * εp ≤ bipDens P13 U W ^ 2 * bipDens P14 U X * bipDens P34 W X ^ 2 := by
      have h1 : 13 * εp ≤ e ^ 8 * d ^ 18 := by linarith
      have h2 : e ^ 8 * d ^ 18 ≤ d ^ 5 :=
        (mul_le_of_le_one_left (pow_nonneg hd0 18) he8_le1).trans (pow_le_pow_small hd0 hd1 (by omega))
      have h3 : d ^ 5 ≤ bipDens P13 U W ^ 2 * bipDens P14 U X * bipDens P34 W X ^ 2 := by
        have ha : d ^ 2 ≤ bipDens P13 U W ^ 2 := pow_le_pow_left₀ hd0 h13' 2
        have hb : d ^ 2 ≤ bipDens P34 W X ^ 2 := pow_le_pow_left₀ hd0 h34' 2
        have hc : d ^ 2 * d ≤ bipDens P13 U W ^ 2 * bipDens P14 U X :=
          mul_le_mul ha h14' hd0 (sq_nonneg _)
        have hd : (d ^ 2 * d) * d ^ 2 ≤
            (bipDens P13 U W ^ 2 * bipDens P14 U X) * bipDens P34 W X ^ 2 :=
          mul_le_mul hc hb (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hd0.trans h14'))
        have he : d ^ 5 = (d ^ 2 * d) * d ^ 2 := by ring
        linarith
      linarith
    have hm := mul_le_mul_of_nonneg_right hcoeff
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg U.card) (sq_nonneg (W.card : ℝ))) (Nat.cast_nonneg X.card))
    have hr1 : 13 * εp * ((U.card : ℝ) * (W.card : ℝ) ^ 2 * (X.card : ℝ)) =
        13 * εp * (U.card : ℝ) * (W.card : ℝ) ^ 2 * (X.card : ℝ) := by ring
    have hr2 : bipDens P13 U W ^ 2 * bipDens P14 U X * bipDens P34 W X ^ 2 *
        ((U.card : ℝ) * (W.card : ℝ) ^ 2 * (X.card : ℝ)) =
        bipDens P13 U W ^ 2 * bipDens P14 U X * bipDens P34 W X ^ 2 *
          (U.card : ℝ) * (W.card : ℝ) ^ 2 * (X.card : ℝ) := by ring
    have hr3 : 2 * (bipDens P13 U W ^ 2 * bipDens P14 U X * bipDens P34 W X ^ 2) *
        (U.card : ℝ) * (W.card : ℝ) ^ 2 * (X.card : ℝ) =
        2 * (bipDens P13 U W ^ 2 * bipDens P14 U X * bipDens P34 W X ^ 2 *
          (U.card : ℝ) * (W.card : ℝ) ^ 2 * (X.card : ℝ)) := by ring
    linarith
  · -- hPyramid
    have happrox := pyramidCount_approx h23 h24 h34 hεp_nn
    have hcoeff : 24 * εp ≤ bipDens P23 V W ^ 4 * bipDens P24 V X ^ 2 * bipDens P34 W X ^ 2 := by
      have h1 : 24 * εp ≤ e ^ 8 * d ^ 18 := by linarith
      have h2 : e ^ 8 * d ^ 18 ≤ d ^ 8 :=
        (mul_le_of_le_one_left (pow_nonneg hd0 18) he8_le1).trans (pow_le_pow_small hd0 hd1 (by omega))
      have h3 : d ^ 8 ≤ bipDens P23 V W ^ 4 * bipDens P24 V X ^ 2 * bipDens P34 W X ^ 2 := by
        have ha : d ^ 4 ≤ bipDens P23 V W ^ 4 := pow_le_pow_left₀ hd0 h23' 4
        have hb : d ^ 2 ≤ bipDens P24 V X ^ 2 := pow_le_pow_left₀ hd0 h24' 2
        have hc : d ^ 2 ≤ bipDens P34 W X ^ 2 := pow_le_pow_left₀ hd0 h34' 2
        have hd : d ^ 4 * d ^ 2 ≤ bipDens P23 V W ^ 4 * bipDens P24 V X ^ 2 :=
          mul_le_mul ha hb (sq_nonneg _) (pow4_nonneg _)
        have he : (d ^ 4 * d ^ 2) * d ^ 2 ≤
            (bipDens P23 V W ^ 4 * bipDens P24 V X ^ 2) * bipDens P34 W X ^ 2 :=
          mul_le_mul hd hc (sq_nonneg _) (mul_nonneg (pow4_nonneg _) (sq_nonneg _))
        have hf : d ^ 8 = (d ^ 4 * d ^ 2) * d ^ 2 := by ring
        linarith
      linarith
    have hm := mul_le_mul_of_nonneg_right hcoeff
      (mul_nonneg (mul_nonneg (sq_nonneg (V.card : ℝ)) (sq_nonneg (W.card : ℝ))) (Nat.cast_nonneg X.card))
    have hr1 : 24 * εp * ((V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ)) =
        24 * εp * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) := by ring
    have hr2 : bipDens P23 V W ^ 4 * bipDens P24 V X ^ 2 * bipDens P34 W X ^ 2 *
        ((V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ)) =
        bipDens P23 V W ^ 4 * bipDens P24 V X ^ 2 * bipDens P34 W X ^ 2 *
          (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) := by ring
    have hr3 : 2 * (bipDens P23 V W ^ 4 * bipDens P24 V X ^ 2 * bipDens P34 W X ^ 2) *
        (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) =
        2 * (bipDens P23 V W ^ 4 * bipDens P24 V X ^ 2 * bipDens P34 W X ^ 2 *
          (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ)) := by ring
    linarith
  · -- hOctErr
    have happrox := octCommonNbrErr_le (P12 := P12) (P13 := P13) (P23 := P23) h14 h24 h34 hεp_nn
    have hcoeff : 18 * εp ≤
        εt ^ 8 * (bipDens P12 U V * bipDens P13 U W * bipDens P23 V W) ^ 4 *
          (bipDens P14 U X * bipDens P24 V X * bipDens P34 W X) ^ 2 := by
      have h1 : 18 * εp ≤ e ^ 8 * d ^ 18 := by linarith
      have ha : d ^ 3 ≤ bipDens P12 U V * bipDens P13 U W * bipDens P23 V W := by
        have h123 : d * d ≤ bipDens P12 U V * bipDens P13 U W := mul_le_mul h12' h13' hd0 (hd0.trans h12')
        have h123' := mul_le_mul h123 h23' hd0 (mul_nonneg (hd0.trans h12') (hd0.trans h13'))
        have hr : d ^ 3 = d * d * d := by ring
        linarith
      have hb : d ^ 3 ≤ bipDens P14 U X * bipDens P24 V X * bipDens P34 W X := by
        have h123 : d * d ≤ bipDens P14 U X * bipDens P24 V X := mul_le_mul h14' h24' hd0 (hd0.trans h14')
        have h123' := mul_le_mul h123 h34' hd0 (mul_nonneg (hd0.trans h14') (hd0.trans h24'))
        have hr : d ^ 3 = d * d * d := by ring
        linarith
      have ha4 : d ^ 12 ≤ (bipDens P12 U V * bipDens P13 U W * bipDens P23 V W) ^ 4 := by
        have hs := pow_le_pow_left₀ (pow_nonneg hd0 3) ha 4
        have hr : (d ^ 3) ^ 4 = d ^ 12 := by ring
        linarith
      have hb2 : d ^ 6 ≤ (bipDens P14 U X * bipDens P24 V X * bipDens P34 W X) ^ 2 := by
        have hs := pow_le_pow_left₀ (pow_nonneg hd0 3) hb 2
        have hr : (d ^ 3) ^ 2 = d ^ 6 := by ring
        linarith
      have hc1 : e ^ 8 * d ^ 12 ≤ εt ^ 8 * (bipDens P12 U V * bipDens P13 U W * bipDens P23 V W) ^ 4 :=
        mul_le_mul he8_le ha4 (pow_nonneg hd0 12) (pow_nonneg hεt.le 8)
      have hc2 : (e ^ 8 * d ^ 12) * d ^ 6 ≤
          (εt ^ 8 * (bipDens P12 U V * bipDens P13 U W * bipDens P23 V W) ^ 4) *
            (bipDens P14 U X * bipDens P24 V X * bipDens P34 W X) ^ 2 :=
        mul_le_mul hc1 hb2 (pow_nonneg hd0 6) (mul_nonneg (pow_nonneg hεt.le 8) (pow4_nonneg _))
      have hr : e ^ 8 * d ^ 18 = (e ^ 8 * d ^ 12) * d ^ 6 := by ring
      linarith
    have hm := mul_le_mul_of_nonneg_right hcoeff
      (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (U.card : ℝ)) (sq_nonneg (V.card : ℝ)))
        (sq_nonneg (W.card : ℝ))) (Nat.cast_nonneg X.card))
    have hr1 : 18 * εp * ((U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ)) =
        18 * εp * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) := by ring
    have hr2 : εt ^ 8 * (bipDens P12 U V * bipDens P13 U W * bipDens P23 V W) ^ 4 *
        (bipDens P14 U X * bipDens P24 V X * bipDens P34 W X) ^ 2 *
        ((U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ)) =
        εt ^ 8 * (bipDens P12 U V * bipDens P13 U W * bipDens P23 V W) ^ 4 *
          (bipDens P14 U X * bipDens P24 V X * bipDens P34 W X) ^ 2 *
          (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 * (X.card : ℝ) := by ring
    linarith

theorem h2_main : OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H2_R1.H2
  dsimp only
  constructor
  · intro n P Q R U V W ε hP hQ hR hε
    have hP' : IsBipReg P U V ε := hP
    have hQ' : IsBipReg Q U W ε := hQ
    have hR' : IsBipReg R V W ε := hR
    exact triCount_approx hP' hQ' hR' hε
  · intro εt dm hεt hdm
    let e := min εt 1
    let d := min dm 1
    have he_pos : 0 < e := lt_min hεt zero_lt_one
    have hd_pos : 0 < d := lt_min hdm zero_lt_one
    let εp : ℝ := e ^ 8 * d ^ 18 / 40
    have hεp_pos : 0 < εp :=
      div_pos (mul_pos (pow_pos he_pos 8) (pow_pos hd_pos 18)) (by norm_num)
    refine ⟨εp, hεp_pos, ?_⟩
    intro n H P U hP ht0 ht1 ht2 ht3
    have h01 : IsBipReg (P 0 1) (U 0) (U 1) εp := (hP 0 1 (by decide)).1
    have hd01 : dm ≤ bipDens (P 0 1) (U 0) (U 1) := (hP 0 1 (by decide)).2
    have h02 : IsBipReg (P 0 2) (U 0) (U 2) εp := (hP 0 2 (by decide)).1
    have hd02 : dm ≤ bipDens (P 0 2) (U 0) (U 2) := (hP 0 2 (by decide)).2
    have h03 : IsBipReg (P 0 3) (U 0) (U 3) εp := (hP 0 3 (by decide)).1
    have hd03 : dm ≤ bipDens (P 0 3) (U 0) (U 3) := (hP 0 3 (by decide)).2
    have h12 : IsBipReg (P 1 2) (U 1) (U 2) εp := (hP 1 2 (by decide)).1
    have hd12 : dm ≤ bipDens (P 1 2) (U 1) (U 2) := (hP 1 2 (by decide)).2
    have h13 : IsBipReg (P 1 3) (U 1) (U 3) εp := (hP 1 3 (by decide)).1
    have hd13 : dm ≤ bipDens (P 1 3) (U 1) (U 3) := (hP 1 3 (by decide)).2
    have h23 : IsBipReg (P 2 3) (U 2) (U 3) εp := (hP 2 3 (by decide)).1
    have hd23 : dm ≤ bipDens (P 2 3) (U 2) (U 3) := (hP 2 3 (by decide)).2
    have hreg123 : IsTriadReg (H 0) (P 0 1) (P 0 2) (P 1 2) (U 0) (U 1) (U 2) εt := by
      unfold IsTriadReg; dsimp only; rw [octSum_eq_sum_sq]; exact ht0
    have hreg124 : IsTriadReg (H 1) (P 0 1) (P 0 3) (P 1 3) (U 0) (U 1) (U 3) εt := by
      unfold IsTriadReg; dsimp only; rw [octSum_eq_sum_sq]; exact ht1
    have hreg134 : IsTriadReg (H 2) (P 0 2) (P 0 3) (P 2 3) (U 0) (U 2) (U 3) εt := by
      unfold IsTriadReg; dsimp only; rw [octSum_eq_sum_sq]; exact ht2
    have hreg234 : IsTriadReg (H 3) (P 1 2) (P 1 3) (P 2 3) (U 1) (U 2) (U 3) εt := by
      unfold IsTriadReg; dsimp only; rw [octSum_eq_sum_sq]; exact ht3
    have hfb123 := mkFaceCountBounds hεt hdm hεp_pos.le le_rfl
      h01 h02 h12 h03 h13 h23 hd01 hd02 hd12 hd03 hd13 hd23
    have hfb124 := mkFaceCountBounds hεt hdm hεp_pos.le le_rfl
      h01 h03 h13 h02 h12 h23.symm hd01 hd03 hd13 hd02 hd12
      (by rw [bipDens_symm (P 2 3) (U 2) (U 3)]; exact hd23)
    have hfb134 := mkFaceCountBounds hεt hdm hεp_pos.le le_rfl
      h02 h03 h23 h01 h12.symm h13.symm hd02 hd03 hd23 hd01
      (by rw [bipDens_symm (P 1 2) (U 1) (U 2)]; exact hd12)
      (by rw [bipDens_symm (P 1 3) (U 1) (U 3)]; exact hd13)
    have hfb234 := mkFaceCountBounds hεt hdm hεp_pos.le le_rfl
      h12 h13 h23 h01.symm h02.symm h03.symm hd12 hd13 hd23
      (by rw [bipDens_symm (P 0 1) (U 0) (U 1)]; exact hd01)
      (by rw [bipDens_symm (P 0 2) (U 0) (U 2)]; exact hd02)
      (by rw [bipDens_symm (P 0 3) (U 0) (U 3)]; exact hd03)
    have hk4 : |k4Count (P 0 1) (P 0 2) (P 0 3) (P 1 2) (P 1 3) (P 2 3) (U 0) (U 1) (U 2) (U 3) -
        (bipDens (P 0 1) (U 0) (U 1) * bipDens (P 0 2) (U 0) (U 2) * bipDens (P 0 3) (U 0) (U 3) *
         bipDens (P 1 2) (U 1) (U 2) * bipDens (P 1 3) (U 1) (U 3) * bipDens (P 2 3) (U 2) (U 3)) *
        ((U 0).card : ℝ) * ((U 1).card : ℝ) * ((U 2).card : ℝ) * ((U 3).card : ℝ)| ≤
      εt *
        (bipDens (P 0 1) (U 0) (U 1) * bipDens (P 0 2) (U 0) (U 2) * bipDens (P 0 3) (U 0) (U 3) *
         bipDens (P 1 2) (U 1) (U 2) * bipDens (P 1 3) (U 1) (U 3) * bipDens (P 2 3) (U 2) (U 3)) *
        ((U 0).card : ℝ) * ((U 1).card : ℝ) * ((U 2).card : ℝ) * ((U 3).card : ℝ) := by
      have hk4_ap := k4Count_approx h01 h02 h03 h12 h13 h23 hεp_pos.le
      have he1 : e ≤ 1 := min_le_right _ _
      have he_le : e ≤ εt := min_le_left _ _
      have hd1 : d ≤ 1 := min_le_right _ _
      have hd_le : d ≤ dm := min_le_left _ _
      have h40_le : 40 * εp ≤ εt *
          (bipDens (P 0 1) (U 0) (U 1) * bipDens (P 0 2) (U 0) (U 2) * bipDens (P 0 3) (U 0) (U 3) *
           bipDens (P 1 2) (U 1) (U 2) * bipDens (P 1 3) (U 1) (U 3) * bipDens (P 2 3) (U 2) (U 3)) := by
        have h1 : 40 * εp = e ^ 8 * d ^ 18 := by simp only [εp]; ring
        have h2 : e ^ 8 ≤ εt :=
          (pow_le_pow_small he_pos.le he1 (by omega : 1 ≤ 8)).trans (by rw [pow_one]; exact he_le)
        have h3 : d ^ 18 ≤ d ^ 6 := pow_le_pow_small hd_pos.le hd1 (by omega)
        have h01' : d ≤ bipDens (P 0 1) (U 0) (U 1) := hd_le.trans hd01
        have h02' : d ≤ bipDens (P 0 2) (U 0) (U 2) := hd_le.trans hd02
        have h03' : d ≤ bipDens (P 0 3) (U 0) (U 3) := hd_le.trans hd03
        have h12' : d ≤ bipDens (P 1 2) (U 1) (U 2) := hd_le.trans hd12
        have h13' : d ≤ bipDens (P 1 3) (U 1) (U 3) := hd_le.trans hd13
        have h23' : d ≤ bipDens (P 2 3) (U 2) (U 3) := hd_le.trans hd23
        have ha : d ^ 3 ≤ bipDens (P 0 1) (U 0) (U 1) * bipDens (P 0 2) (U 0) (U 2) * bipDens (P 0 3) (U 0) (U 3) := by
          have m1 : d * d ≤ bipDens (P 0 1) (U 0) (U 1) * bipDens (P 0 2) (U 0) (U 2) :=
            mul_le_mul h01' h02' hd_pos.le (hd_pos.le.trans h01')
          have m2 := mul_le_mul m1 h03' hd_pos.le (mul_nonneg (hd_pos.le.trans h01') (hd_pos.le.trans h02'))
          have hr : d ^ 3 = d * d * d := by ring
          linarith
        have hb : d ^ 3 ≤ bipDens (P 1 2) (U 1) (U 2) * bipDens (P 1 3) (U 1) (U 3) * bipDens (P 2 3) (U 2) (U 3) := by
          have m1 : d * d ≤ bipDens (P 1 2) (U 1) (U 2) * bipDens (P 1 3) (U 1) (U 3) :=
            mul_le_mul h12' h13' hd_pos.le (hd_pos.le.trans h12')
          have m2 := mul_le_mul m1 h23' hd_pos.le (mul_nonneg (hd_pos.le.trans h12') (hd_pos.le.trans h13'))
          have hr : d ^ 3 = d * d * d := by ring
          linarith
        have hd6 : d ^ 6 ≤
            bipDens (P 0 1) (U 0) (U 1) * bipDens (P 0 2) (U 0) (U 2) * bipDens (P 0 3) (U 0) (U 3) *
            bipDens (P 1 2) (U 1) (U 2) * bipDens (P 1 3) (U 1) (U 3) * bipDens (P 2 3) (U 2) (U 3) := by
          have m := mul_le_mul ha hb (pow_nonneg hd_pos.le 3)
            (mul_nonneg (mul_nonneg (hd_pos.le.trans h01') (hd_pos.le.trans h02')) (hd_pos.le.trans h03'))
          have hr1 : d ^ 6 = d ^ 3 * d ^ 3 := by ring
          have hr2 : (bipDens (P 0 1) (U 0) (U 1) * bipDens (P 0 2) (U 0) (U 2) * bipDens (P 0 3) (U 0) (U 3)) *
              (bipDens (P 1 2) (U 1) (U 2) * bipDens (P 1 3) (U 1) (U 3) * bipDens (P 2 3) (U 2) (U 3)) =
              bipDens (P 0 1) (U 0) (U 1) * bipDens (P 0 2) (U 0) (U 2) * bipDens (P 0 3) (U 0) (U 3) *
              bipDens (P 1 2) (U 1) (U 2) * bipDens (P 1 3) (U 1) (U 3) * bipDens (P 2 3) (U 2) (U 3) := by ring
          linarith
        have hm := mul_le_mul h2 (h3.trans hd6) (pow_nonneg hd_pos.le 18) hεt.le
        linarith
      have hmul := mul_le_mul_of_nonneg_right h40_le
        (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg (U 0).card) (Nat.cast_nonneg (U 1).card))
          (Nat.cast_nonneg (U 2).card)) (Nat.cast_nonneg (U 3).card))
      have hring1 : 40 * εp * (((U 0).card : ℝ) * ((U 1).card : ℝ) * ((U 2).card : ℝ) * ((U 3).card : ℝ)) =
          40 * εp * ((U 0).card : ℝ) * ((U 1).card : ℝ) * ((U 2).card : ℝ) * ((U 3).card : ℝ) := by ring
      have hring2 : εt *
          (bipDens (P 0 1) (U 0) (U 1) * bipDens (P 0 2) (U 0) (U 2) * bipDens (P 0 3) (U 0) (U 3) *
           bipDens (P 1 2) (U 1) (U 2) * bipDens (P 1 3) (U 1) (U 3) * bipDens (P 2 3) (U 2) (U 3)) *
          (((U 0).card : ℝ) * ((U 1).card : ℝ) * ((U 2).card : ℝ) * ((U 3).card : ℝ)) =
          εt *
          (bipDens (P 0 1) (U 0) (U 1) * bipDens (P 0 2) (U 0) (U 2) * bipDens (P 0 3) (U 0) (U 3) *
           bipDens (P 1 2) (U 1) (U 2) * bipDens (P 1 3) (U 1) (U 3) * bipDens (P 2 3) (U 2) (U 3)) *
          ((U 0).card : ℝ) * ((U 1).card : ℝ) * ((U 2).card : ℝ) * ((U 3).card : ℝ) := by ring
      linarith
    have hcnt := counting_4vtx_3graph
      (H 0) (H 1) (H 2) (H 3)
      (P 0 1) (P 0 2) (P 0 3) (P 1 2) (P 1 3) (P 2 3)
      (U 0) (U 1) (U 2) (U 3) εt hεt.le
      hreg123 hreg124 hreg134 hreg234
      hfb123 hfb124 hfb134 hfb234 hk4
    let dp : ℝ :=
      bipDens (P 0 1) (U 0) (U 1) * bipDens (P 0 2) (U 0) (U 2) * bipDens (P 0 3) (U 0) (U 3) *
      bipDens (P 1 2) (U 1) (U 2) * bipDens (P 1 3) (U 1) (U 3) * bipDens (P 2 3) (U 2) (U 3) *
      ((U 0).card : ℝ) * ((U 1).card : ℝ) * ((U 2).card : ℝ) * ((U 3).card : ℝ)
    have hdp_nn : 0 ≤ dp :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (bipDens_nonneg _ _ _) (bipDens_nonneg _ _ _)) (bipDens_nonneg _ _ _))
          (bipDens_nonneg _ _ _)) (bipDens_nonneg _ _ _)) (bipDens_nonneg _ _ _))
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hLHS_eq :
        triDens (H 0) (P 0 1) (P 0 2) (P 1 2) (U 0) (U 1) (U 2) *
        triDens (H 1) (P 0 1) (P 0 3) (P 1 3) (U 0) (U 1) (U 3) *
        triDens (H 2) (P 0 2) (P 0 3) (P 2 3) (U 0) (U 2) (U 3) *
        triDens (H 3) (P 1 2) (P 1 3) (P 2 3) (U 1) (U 2) (U 3) *
        (bipDens (P 0 1) (U 0) (U 1) * bipDens (P 0 2) (U 0) (U 2) * bipDens (P 0 3) (U 0) (U 3) *
         bipDens (P 1 2) (U 1) (U 2) * bipDens (P 1 3) (U 1) (U 3) * bipDens (P 2 3) (U 2) (U 3)) *
        ((U 0).card : ℝ) * ((U 1).card : ℝ) * ((U 2).card : ℝ) * ((U 3).card : ℝ) =
        triDens (H 0) (P 0 1) (P 0 2) (P 1 2) (U 0) (U 1) (U 2) *
        triDens (H 1) (P 0 1) (P 0 3) (P 1 3) (U 0) (U 1) (U 3) *
        triDens (H 2) (P 0 2) (P 0 3) (P 2 3) (U 0) (U 2) (U 3) *
        triDens (H 3) (P 1 2) (P 1 3) (P 2 3) (U 1) (U 2) (U 3) * dp := by
      simp only [dp]; ring
    have hRHS_eq :
        9 * εt *
        (bipDens (P 0 1) (U 0) (U 1) * bipDens (P 0 2) (U 0) (U 2) * bipDens (P 0 3) (U 0) (U 3) *
         bipDens (P 1 2) (U 1) (U 2) * bipDens (P 1 3) (U 1) (U 3) * bipDens (P 2 3) (U 2) (U 3)) *
        ((U 0).card : ℝ) * ((U 1).card : ℝ) * ((U 2).card : ℝ) * ((U 3).card : ℝ) =
        9 * εt * dp := by
      simp only [dp]; ring
    rw [hLHS_eq, hRHS_eq] at hcnt
    change |k4HyperCount (H 0) (H 1) (H 2) (H 3)
        (P 0 1) (P 0 2) (P 0 3) (P 1 2) (P 1 3) (P 2 3) (U 0) (U 1) (U 2) (U 3) -
      triDens (H 0) (P 0 1) (P 0 2) (P 1 2) (U 0) (U 1) (U 2) *
      triDens (H 1) (P 0 1) (P 0 3) (P 1 3) (U 0) (U 1) (U 3) *
      triDens (H 2) (P 0 2) (P 0 3) (P 2 3) (U 0) (U 2) (U 3) *
      triDens (H 3) (P 1 2) (P 1 3) (P 2 3) (U 1) (U 2) (U 3) * dp| ≤ 10 * εt * dp
    have h9_le_10 : 9 * εt * dp ≤ 10 * εt * dp := by
      have : 0 ≤ εt * dp := mul_nonneg hεt.le hdp_nn
      linarith
    exact hcnt.trans h9_le_10

end BridgeH2

end

end H2R1H2

theorem OMA.solution : OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H2_R1.H2 :=
  H2R1H2.h2_main
