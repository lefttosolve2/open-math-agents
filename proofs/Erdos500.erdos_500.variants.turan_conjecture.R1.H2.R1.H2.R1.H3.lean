import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-!
Standalone proof of `OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H2_R1.H3`:
Ordinary 3-graph regularity (non-equitable pairs) refining an arbitrary equitable 3-partition,
proved via 2-graph counting, octahedral L2 energy increment, equitable vertex atomisation,
and simultaneous pair refinement.
-/

namespace H2R1H3

noncomputable section

open Finset BigOperators

section Bipartite

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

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

section Partitions

structure Partition3 (n : ℕ) where
  t : ℕ
  ht : 0 < t
  ℓ : ℕ
  hℓ : 0 < ℓ
  vcol : Fin n → Fin t
  pcol : Fin n → Fin n → Fin ℓ
  pcol_symm : ∀ x y, pcol x y = pcol y x

def cluster {n : ℕ} (P : Partition3 n) (a : Fin P.t) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => P.vcol x = a)

def pairRel {n : ℕ} (P : Partition3 n) (α : Fin P.ℓ) (x y : Fin n) : Bool :=
  decide (P.pcol x y = α)

def IsEquitable {n : ℕ} (P : Partition3 n) : Prop :=
  ∀ a : Fin P.t, n / P.t ≤ (cluster P a).card ∧ (cluster P a).card ≤ n / P.t + 1

structure Refines {n : ℕ} (S P : Partition3 n) where
  vproj : Fin S.t → Fin P.t
  vproj_eq : ∀ x, vproj (S.vcol x) = P.vcol x
  pproj : Fin S.t → Fin S.t → Fin S.ℓ → Fin P.ℓ
  pproj_symm : ∀ a b α, pproj a b α = pproj b a α
  pproj_eq : ∀ x y, pproj (S.vcol x) (S.vcol y) (S.pcol x y) = P.pcol x y

def IsSubdiv {n : ℕ} (S P : Partition3 n) (R : Refines S P) (m : ℕ) : Prop :=
  S.t = P.t * m ∧ ∀ a : Fin P.t, (Finset.univ.filter (fun u : Fin S.t => R.vproj u = a)).card = m

def cellTriples {n : ℕ} (P : Partition3 n) (a b c : Fin P.t) (α β γ : Fin P.ℓ) : ℝ :=
  triCount (pairRel P α) (pairRel P β) (pairRel P γ) (cluster P a) (cluster P b) (cluster P c)

def energy3 {n : ℕ} (H : Fin n → Fin n → Fin n → Bool) (P : Partition3 n) : ℝ :=
  (∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
   ∑ α : Fin P.ℓ, ∑ β : Fin P.ℓ, ∑ γ : Fin P.ℓ,
     cellTriples P a b c α β γ *
       (triDens H (pairRel P α) (pairRel P β) (pairRel P γ)
         (cluster P a) (cluster P b) (cluster P c)) ^ 2) /
  ((n : ℝ) ^ 3)

def energy2 {n t ℓ : ℕ} (vcol : Fin n → Fin t) (pcol : Fin n → Fin n → Fin ℓ) : ℝ :=
  (∑ a : Fin t, ∑ b : Fin t, ∑ α : Fin ℓ,
    ((Finset.univ.filter (fun x : Fin n => vcol x = a)).card : ℝ) *
    ((Finset.univ.filter (fun y : Fin n => vcol y = b)).card : ℝ) *
    (bipDens (fun x y => decide (pcol x y = α))
      (Finset.univ.filter (fun x : Fin n => vcol x = a))
      (Finset.univ.filter (fun y : Fin n => vcol y = b))) ^ 2) /
  ((n : ℝ) ^ 2)

def adjH {n : ℕ} (H : Finset (Finset (Fin n))) (x y z : Fin n) : Bool :=
  decide (x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ({x, y, z} : Finset (Fin n)) ∈ H)

end Partitions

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


def octCount1 (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) : ℝ :=
  octSum (fun x y z => if P12 x y && P13 x z && P23 y z then (1 : ℝ) else 0) U V W

private lemma ite_one_zero_mul (a b : Bool) :
    (if a then (1 : ℝ) else 0) * (if b then (1 : ℝ) else 0) =
      if a && b then (1 : ℝ) else 0 := by
  cases a <;> cases b <;> simp

private lemma ite_bool_eq {b1 b2 : Bool} (h : b1 = true ↔ b2 = true) :
    (if b1 then (1 : ℝ) else 0) = (if b2 then (1 : ℝ) else 0) := by
  rw [Bool.eq_iff_iff.mpr h]

private lemma ite_bool_eq_zero {b : Bool} (h : b ≠ true) :
    (if b then (1 : ℝ) else 0) = 0 := by
  rw [if_neg h]

lemma octCount1_eq_sum_sq (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) :
    octCount1 P12 P13 P23 U V W =
      ∑ x0 ∈ U, ∑ x1 ∈ U,
        ∑ y0 ∈ (V.filter (fun y => P12 x0 y = true)).filter (fun y => P12 x1 y = true),
        ∑ y1 ∈ (V.filter (fun y => P12 x0 y = true)).filter (fun y => P12 x1 y = true),
          (((((W.filter (fun z => P13 x0 z = true)).filter (fun z => P13 x1 z = true)).filter
            (fun z => P23 y0 z = true)).filter (fun z => P23 y1 z = true)).card : ℝ) ^ 2 := by
  unfold octCount1 octSum
  apply Finset.sum_congr rfl; intro x0 _
  apply Finset.sum_congr rfl; intro x1 _
  rw [Finset.filter_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro y0 _
  by_cases hy0 : P12 x0 y0 = true ∧ P12 x1 y0 = true
  · rw [if_pos hy0, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro y1 _
    by_cases hy1 : P12 x0 y1 = true ∧ P12 x1 y1 = true
    · rw [if_pos hy1]
      have hcard :
          (((((W.filter (fun z => P13 x0 z = true)).filter (fun z => P13 x1 z = true)).filter
            (fun z => P23 y0 z = true)).filter (fun z => P23 y1 z = true)).card : ℝ) =
          ∑ z ∈ W, if P13 x0 z && P13 x1 z && P23 y0 z && P23 y1 z then (1 : ℝ) else 0 := by
        rw [Finset.filter_filter, Finset.filter_filter, Finset.filter_filter,
          Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_congr rfl; intro z _
        cases P13 x0 z <;> cases P13 x1 z <;> cases P23 y0 z <;> cases P23 y1 z <;> simp
      rw [hcard, sq, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro z0 _
      apply Finset.sum_congr rfl; intro z1 _
      dsimp only
      simp only [ite_one_zero_mul]
      apply ite_bool_eq
      simp only [Bool.and_eq_true]
      tauto
    · rw [if_neg hy1]
      apply Finset.sum_eq_zero; intro z0 _
      apply Finset.sum_eq_zero; intro z1 _
      dsimp only
      simp only [ite_one_zero_mul]
      apply ite_bool_eq_zero
      intro h; simp only [Bool.and_eq_true] at h hy1
      tauto
  · rw [if_neg hy0]
    apply Finset.sum_eq_zero; intro y1 _
    apply Finset.sum_eq_zero; intro z0 _
    apply Finset.sum_eq_zero; intro z1 _
    dsimp only
    simp only [ite_one_zero_mul]
    apply ite_bool_eq_zero
    intro h; simp only [Bool.and_eq_true] at h hy0
    tauto

lemma octCount1_approx {P12 : α → β → Bool} {P13 : α → γ → Bool} {P23 : β → γ → Bool}
    {U : Finset α} {V : Finset β} {W : Finset γ} {ε : ℝ}
    (h12 : IsBipReg P12 U V ε) (h13 : IsBipReg P13 U W ε) (h23 : IsBipReg P23 V W ε)
    (hε : 0 ≤ ε) :
    |octCount1 P12 P13 P23 U V W -
      (bipDens P12 U V * bipDens P13 U W * bipDens P23 V W) ^ 4 *
        (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2| ≤
      36 * ε * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := by
  let d12 := bipDens P12 U V
  let d13 := bipDens P13 U W
  let d23 := bipDens P23 V W
  have hd12_0 : 0 ≤ d12 := bipDens_nonneg P12 U V
  have hd12_1 : d12 ≤ 1 := bipDens_le_one P12 U V
  have hd13_0 : 0 ≤ d13 := bipDens_nonneg P13 U W
  have hd13_1 : d13 ≤ 1 := bipDens_le_one P13 U W
  have hd23_0 : 0 ≤ d23 := bipDens_nonneg P23 V W
  have hd23_1 : d23 ≤ 1 := bipDens_le_one P23 V W
  let V12 : α → α → Finset β := fun x0 x1 =>
    (V.filter (fun y => P12 x0 y = true)).filter (fun y => P12 x1 y = true)
  let W13 : α → α → Finset γ := fun x0 x1 =>
    (W.filter (fun z => P13 x0 z = true)).filter (fun z => P13 x1 z = true)
  have hinner : ∀ x0 ∈ U, ∀ x1 ∈ U,
      |∑ y0 ∈ V12 x0 x1, ∑ y1 ∈ V12 x0 x1,
          ((((W13 x0 x1).filter (fun z => P23 y0 z = true)).filter
            (fun z => P23 y1 z = true)).card : ℝ) ^ 2 -
        d23 ^ 4 * ((V12 x0 x1).card : ℝ) ^ 2 * ((W13 x0 x1).card : ℝ) ^ 2| ≤
      12 * ε * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := by
    intro x0 _ x1 _
    have hVsub : V12 x0 x1 ⊆ V :=
      Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hWsub : W13 x0 x1 ⊆ W :=
      Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hW13c : ((W13 x0 x1).card : ℝ) ≤ (W.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hWsub)
    have hconst : d23 ^ 4 * ((V12 x0 x1).card : ℝ) ^ 2 * ((W13 x0 x1).card : ℝ) ^ 2 =
        ∑ _y0 ∈ V12 x0 x1, ∑ _y1 ∈ V12 x0 x1, (d23 ^ 2 * ((W13 x0 x1).card : ℝ)) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hconst, ← Finset.sum_sub_distrib]
    have hstep : ∀ y0 ∈ V12 x0 x1, ∀ y1 ∈ V12 x0 x1,
        |((((W13 x0 x1).filter (fun z => P23 y0 z = true)).filter
            (fun z => P23 y1 z = true)).card : ℝ) ^ 2 -
          (d23 ^ 2 * ((W13 x0 x1).card : ℝ)) ^ 2| ≤
        2 * (W.card : ℝ) *
          |((((W13 x0 x1).filter (fun z => P23 y0 z = true)).filter
            (fun z => P23 y1 z = true)).card : ℝ) -
            d23 ^ 2 * ((W13 x0 x1).card : ℝ)| := by
      intro y0 _ y1 _
      have haM : ((((W13 x0 x1).filter (fun z => P23 y0 z = true)).filter
          (fun z => P23 y1 z = true)).card : ℝ) ≤ (W.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card
          (Finset.Subset.trans (Finset.filter_subset _ _)
            (Finset.Subset.trans (Finset.filter_subset _ _) hWsub)))
      have hbM : d23 ^ 2 * ((W13 x0 x1).card : ℝ) ≤ (W.card : ℝ) := by
        have hd2 : d23 ^ 2 ≤ 1 := by nlinarith
        calc d23 ^ 2 * ((W13 x0 x1).card : ℝ) ≤ 1 * (W.card : ℝ) :=
              mul_le_mul hd2 hW13c (Nat.cast_nonneg _) (by norm_num)
          _ = (W.card : ℝ) := one_mul _
      exact abs_sq_sub_sq_le (Nat.cast_nonneg _) haM (by positivity) hbM
    have h2step := bipReg_two_step_abs_sum h23 hε hWsub
    calc |∑ y0 ∈ V12 x0 x1,
            (∑ y1 ∈ V12 x0 x1,
              ((((W13 x0 x1).filter (fun z => P23 y0 z = true)).filter
                (fun z => P23 y1 z = true)).card : ℝ) ^ 2 -
             ∑ _y1 ∈ V12 x0 x1, (d23 ^ 2 * ((W13 x0 x1).card : ℝ)) ^ 2)|
        ≤ ∑ y0 ∈ V12 x0 x1,
            |∑ y1 ∈ V12 x0 x1,
              (((((W13 x0 x1).filter (fun z => P23 y0 z = true)).filter
                (fun z => P23 y1 z = true)).card : ℝ) ^ 2 -
               (d23 ^ 2 * ((W13 x0 x1).card : ℝ)) ^ 2)| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun y0 _ => ?_)
          rw [← Finset.sum_sub_distrib]
      _ ≤ ∑ y0 ∈ V12 x0 x1, ∑ y1 ∈ V12 x0 x1,
            |((((W13 x0 x1).filter (fun z => P23 y0 z = true)).filter
              (fun z => P23 y1 z = true)).card : ℝ) ^ 2 -
             (d23 ^ 2 * ((W13 x0 x1).card : ℝ)) ^ 2| :=
          Finset.sum_le_sum (fun y0 _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ y0 ∈ V12 x0 x1, ∑ y1 ∈ V12 x0 x1,
            (2 * (W.card : ℝ) *
              |((((W13 x0 x1).filter (fun z => P23 y0 z = true)).filter
                (fun z => P23 y1 z = true)).card : ℝ) -
                d23 ^ 2 * ((W13 x0 x1).card : ℝ)|) :=
          Finset.sum_le_sum (fun y0 hy0 => Finset.sum_le_sum (fun y1 hy1 => hstep y0 hy0 y1 hy1))
      _ ≤ ∑ y0 ∈ V, ∑ y1 ∈ V,
            (2 * (W.card : ℝ) *
              |((((W13 x0 x1).filter (fun z => P23 y0 z = true)).filter
                (fun z => P23 y1 z = true)).card : ℝ) -
                d23 ^ 2 * ((W13 x0 x1).card : ℝ)|) := by
          refine le_trans (Finset.sum_le_sum fun y0 _ =>
            Finset.sum_le_sum_of_subset_of_nonneg hVsub (fun _ _ _ => by positivity)) ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg hVsub
            (fun _ _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
      _ = 2 * (W.card : ℝ) * ∑ y0 ∈ V, ∑ y1 ∈ V,
            |((((W13 x0 x1).filter (fun z => P23 y0 z = true)).filter
              (fun z => P23 y1 z = true)).card : ℝ) -
              d23 ^ 2 * ((W13 x0 x1).card : ℝ)| := by
          simp [Finset.mul_sum]
      _ ≤ 2 * (W.card : ℝ) * (6 * ε * (V.card : ℝ) ^ 2 * (W.card : ℝ)) :=
          mul_le_mul_of_nonneg_left h2step (by positivity)
      _ = 12 * ε * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := by ring
  let mid := ∑ x0 ∈ U, ∑ x1 ∈ U,
    d23 ^ 4 * ((V12 x0 x1).card : ℝ) ^ 2 * ((W13 x0 x1).card : ℝ) ^ 2
  have hpart1 : |octCount1 P12 P13 P23 U V W - mid| ≤
      12 * ε * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := by
    rw [octCount1_eq_sum_sq]
    dsimp only [mid]
    calc |∑ x0 ∈ U, ∑ x1 ∈ U,
            (∑ y0 ∈ V12 x0 x1, ∑ y1 ∈ V12 x0 x1,
              ((((W13 x0 x1).filter (fun z => P23 y0 z = true)).filter
                (fun z => P23 y1 z = true)).card : ℝ) ^ 2) -
          ∑ x0 ∈ U, ∑ x1 ∈ U,
            d23 ^ 4 * ((V12 x0 x1).card : ℝ) ^ 2 * ((W13 x0 x1).card : ℝ) ^ 2|
        = |∑ x0 ∈ U, ∑ x1 ∈ U,
            ((∑ y0 ∈ V12 x0 x1, ∑ y1 ∈ V12 x0 x1,
              ((((W13 x0 x1).filter (fun z => P23 y0 z = true)).filter
                (fun z => P23 y1 z = true)).card : ℝ) ^ 2) -
             d23 ^ 4 * ((V12 x0 x1).card : ℝ) ^ 2 * ((W13 x0 x1).card : ℝ) ^ 2)| := by
          simp [Finset.sum_sub_distrib]
      _ ≤ ∑ x0 ∈ U, ∑ x1 ∈ U,
            |(∑ y0 ∈ V12 x0 x1, ∑ y1 ∈ V12 x0 x1,
              ((((W13 x0 x1).filter (fun z => P23 y0 z = true)).filter
                (fun z => P23 y1 z = true)).card : ℝ) ^ 2) -
             d23 ^ 4 * ((V12 x0 x1).card : ℝ) ^ 2 * ((W13 x0 x1).card : ℝ) ^ 2| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum (fun x0 _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ _x0 ∈ U, ∑ _x1 ∈ U, (12 * ε * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2) :=
          Finset.sum_le_sum (fun x0 hx0 => Finset.sum_le_sum (fun x1 hx1 => hinner x0 hx0 x1 hx1))
      _ = 12 * ε * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
  have hd23_4_1 : d23 ^ 4 ≤ 1 := by
    have h2 : d23 ^ 2 ≤ 1 := by nlinarith
    have h2_0 : 0 ≤ d23 ^ 2 := by positivity
    nlinarith [show d23 ^ 4 = d23 ^ 2 * d23 ^ 2 by ring]
  have hpart2 : |mid - (d12 * d13 * d23) ^ 4 * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2| ≤
      24 * ε * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := by
    have htarget : (d12 * d13 * d23) ^ 4 * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 =
        ∑ _x0 ∈ U, ∑ _x1 ∈ U,
          (d23 ^ 4 * (d12 ^ 2 * (V.card : ℝ)) ^ 2 * (d13 ^ 2 * (W.card : ℝ)) ^ 2) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [htarget]
    dsimp only [mid]
    have hpt : ∀ x0 ∈ U, ∀ x1 ∈ U,
        |d23 ^ 4 * ((V12 x0 x1).card : ℝ) ^ 2 * ((W13 x0 x1).card : ℝ) ^ 2 -
          d23 ^ 4 * (d12 ^ 2 * (V.card : ℝ)) ^ 2 * (d13 ^ 2 * (W.card : ℝ)) ^ 2| ≤
        2 * (V.card : ℝ) * (W.card : ℝ) ^ 2 * |((V12 x0 x1).card : ℝ) - d12 ^ 2 * (V.card : ℝ)| +
        2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) * |((W13 x0 x1).card : ℝ) - d13 ^ 2 * (W.card : ℝ)| := by
      intro x0 _ x1 _
      have hVc : ((V12 x0 x1).card : ℝ) ≤ (V.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card
          (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)))
      have hWc : ((W13 x0 x1).card : ℝ) ≤ (W.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card
          (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)))
      have hd12_2 : d12 ^ 2 ≤ 1 := by nlinarith
      have hd13_2 : d13 ^ 2 ≤ 1 := by nlinarith
      have hV0c : d12 ^ 2 * (V.card : ℝ) ≤ (V.card : ℝ) :=
        mul_le_of_le_one_left (Nat.cast_nonneg _) hd12_2
      have hW0c : d13 ^ 2 * (W.card : ℝ) ≤ (W.card : ℝ) :=
        mul_le_of_le_one_left (Nat.cast_nonneg _) hd13_2
      have hVsq : |((V12 x0 x1).card : ℝ) ^ 2 - (d12 ^ 2 * (V.card : ℝ)) ^ 2| ≤
          2 * (V.card : ℝ) * |((V12 x0 x1).card : ℝ) - d12 ^ 2 * (V.card : ℝ)| :=
        abs_sq_sub_sq_le (Nat.cast_nonneg _) hVc (by positivity) hV0c
      have hWsq : |((W13 x0 x1).card : ℝ) ^ 2 - (d13 ^ 2 * (W.card : ℝ)) ^ 2| ≤
          2 * (W.card : ℝ) * |((W13 x0 x1).card : ℝ) - d13 ^ 2 * (W.card : ℝ)| :=
        abs_sq_sub_sq_le (Nat.cast_nonneg _) hWc (by positivity) hW0c
      have hsp :
          d23 ^ 4 * ((V12 x0 x1).card : ℝ) ^ 2 * ((W13 x0 x1).card : ℝ) ^ 2 -
          d23 ^ 4 * (d12 ^ 2 * (V.card : ℝ)) ^ 2 * (d13 ^ 2 * (W.card : ℝ)) ^ 2 =
          d23 ^ 4 *
            ((((V12 x0 x1).card : ℝ) ^ 2 - (d12 ^ 2 * (V.card : ℝ)) ^ 2) * ((W13 x0 x1).card : ℝ) ^ 2 +
             (d12 ^ 2 * (V.card : ℝ)) ^ 2 * (((W13 x0 x1).card : ℝ) ^ 2 - (d13 ^ 2 * (W.card : ℝ)) ^ 2)) := by
        ring
      rw [hsp, abs_mul, abs_of_nonneg (show 0 ≤ d23 ^ 4 by positivity)]
      refine le_trans (mul_le_of_le_one_left (abs_nonneg _) hd23_4_1) ?_
      refine le_trans (abs_add_le _ _) ?_
      have hb1 : |(((V12 x0 x1).card : ℝ) ^ 2 - (d12 ^ 2 * (V.card : ℝ)) ^ 2) *
            ((W13 x0 x1).card : ℝ) ^ 2| ≤
          2 * (V.card : ℝ) * (W.card : ℝ) ^ 2 *
            |((V12 x0 x1).card : ℝ) - d12 ^ 2 * (V.card : ℝ)| := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ ((W13 x0 x1).card : ℝ) ^ 2 by positivity)]
        have hW2 : ((W13 x0 x1).card : ℝ) ^ 2 ≤ (W.card : ℝ) ^ 2 := by nlinarith
        calc |((V12 x0 x1).card : ℝ) ^ 2 - (d12 ^ 2 * (V.card : ℝ)) ^ 2| * ((W13 x0 x1).card : ℝ) ^ 2
            ≤ (2 * (V.card : ℝ) * |((V12 x0 x1).card : ℝ) - d12 ^ 2 * (V.card : ℝ)|) * (W.card : ℝ) ^ 2 :=
              mul_le_mul hVsq hW2 (by positivity) (by positivity)
          _ = 2 * (V.card : ℝ) * (W.card : ℝ) ^ 2 *
              |((V12 x0 x1).card : ℝ) - d12 ^ 2 * (V.card : ℝ)| := by ring
      have hb2 : |(d12 ^ 2 * (V.card : ℝ)) ^ 2 *
            (((W13 x0 x1).card : ℝ) ^ 2 - (d13 ^ 2 * (W.card : ℝ)) ^ 2)| ≤
          2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) *
            |((W13 x0 x1).card : ℝ) - d13 ^ 2 * (W.card : ℝ)| := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ (d12 ^ 2 * (V.card : ℝ)) ^ 2 by positivity)]
        have hV2 : (d12 ^ 2 * (V.card : ℝ)) ^ 2 ≤ (V.card : ℝ) ^ 2 := by
          have : 0 ≤ d12 ^ 2 * (V.card : ℝ) := by positivity
          nlinarith
        calc (d12 ^ 2 * (V.card : ℝ)) ^ 2 *
              |((W13 x0 x1).card : ℝ) ^ 2 - (d13 ^ 2 * (W.card : ℝ)) ^ 2|
            ≤ (V.card : ℝ) ^ 2 *
              (2 * (W.card : ℝ) * |((W13 x0 x1).card : ℝ) - d13 ^ 2 * (W.card : ℝ)|) :=
              mul_le_mul hV2 hWsq (abs_nonneg _) (by positivity)
          _ = 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) *
              |((W13 x0 x1).card : ℝ) - d13 ^ 2 * (W.card : ℝ)| := by ring
      linarith
    have hs12 := bipReg_two_step_abs_sum h12 hε Finset.Subset.rfl
    have hs13 := bipReg_two_step_abs_sum h13 hε Finset.Subset.rfl
    calc |∑ x0 ∈ U, ∑ x1 ∈ U, d23 ^ 4 * ((V12 x0 x1).card : ℝ) ^ 2 * ((W13 x0 x1).card : ℝ) ^ 2 -
          ∑ x0 ∈ U, ∑ x1 ∈ U, d23 ^ 4 * (d12 ^ 2 * (V.card : ℝ)) ^ 2 * (d13 ^ 2 * (W.card : ℝ)) ^ 2|
        = |∑ x0 ∈ U, ∑ x1 ∈ U,
            (d23 ^ 4 * ((V12 x0 x1).card : ℝ) ^ 2 * ((W13 x0 x1).card : ℝ) ^ 2 -
             d23 ^ 4 * (d12 ^ 2 * (V.card : ℝ)) ^ 2 * (d13 ^ 2 * (W.card : ℝ)) ^ 2)| := by
          simp [Finset.sum_sub_distrib]
      _ ≤ ∑ x0 ∈ U, ∑ x1 ∈ U,
            |d23 ^ 4 * ((V12 x0 x1).card : ℝ) ^ 2 * ((W13 x0 x1).card : ℝ) ^ 2 -
             d23 ^ 4 * (d12 ^ 2 * (V.card : ℝ)) ^ 2 * (d13 ^ 2 * (W.card : ℝ)) ^ 2| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum (fun x0 _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ x0 ∈ U, ∑ x1 ∈ U,
            (2 * (V.card : ℝ) * (W.card : ℝ) ^ 2 * |((V12 x0 x1).card : ℝ) - d12 ^ 2 * (V.card : ℝ)| +
             2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) * |((W13 x0 x1).card : ℝ) - d13 ^ 2 * (W.card : ℝ)|) :=
          Finset.sum_le_sum (fun x0 hx0 => Finset.sum_le_sum (fun x1 hx1 => hpt x0 hx0 x1 hx1))
      _ = 2 * (V.card : ℝ) * (W.card : ℝ) ^ 2 *
            (∑ x0 ∈ U, ∑ x1 ∈ U, |((V12 x0 x1).card : ℝ) - d12 ^ 2 * (V.card : ℝ)|) +
          2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) *
            (∑ x0 ∈ U, ∑ x1 ∈ U, |((W13 x0 x1).card : ℝ) - d13 ^ 2 * (W.card : ℝ)|) := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * (V.card : ℝ) * (W.card : ℝ) ^ 2 * (6 * ε * (U.card : ℝ) ^ 2 * (V.card : ℝ)) +
          2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) * (6 * ε * (U.card : ℝ) ^ 2 * (W.card : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hs12 (by positivity))
            (mul_le_mul_of_nonneg_left hs13 (by positivity))
      _ = 24 * ε * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := by ring
  have htri := abs_sub_le (octCount1 P12 P13 P23 U V W) mid
    ((d12 * d13 * d23) ^ 4 * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2)
  linarith


end BipartiteCounting

section Mod2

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

private lemma rpow_inv8_pow8 {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 8)) ^ (8 : ℕ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have h1 : (1 : ℝ) / 8 * ((8 : ℕ) : ℝ) = 1 := by norm_num
  rw [h1, Real.rpow_one]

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

private lemma bool_not_and_sum (b b1 b2 b3 : Bool) :
    (if (!b && b1 && b2 && b3) = true then (1 : ℝ) else 0) +
    (if (b && b1 && b2 && b3) = true then (1 : ℝ) else 0) =
    if (b1 && b2 && b3) = true then (1 : ℝ) else 0 := by
  cases b <;> cases b1 <;> cases b2 <;> cases b3 <;> norm_num

private lemma bool_not_sub_one (b : Bool) (p : ℝ) :
    (if (!b) = true then (1 : ℝ) else 0) - (1 - p) =
    -((if b = true then (1 : ℝ) else 0) - p) := by
  cases b <;> simp

private lemma bool_and4_eq (b b1 b2 b3 : Bool) :
    (b && b1 && b2 && b3) = (b && (b1 && b2 && b3)) := by
  cases b <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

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

private lemma sign_sq_eq_one (b : Bool) : (if b = true then (1 : ℝ) else -1) ^ 2 = 1 := by
  cases b <;> norm_num

private lemma sign_step_bound {ι : Type*} (s : Finset ι) (w u : ι → ℝ) (S_pred : ι → Bool)
    [DecidablePred fun i => 0 ≤ w i]
    (hu : ∀ i ∈ s, |u i| ≤ if S_pred i then (1 : ℝ) else 0) :
    |∑ i ∈ s, w i * u i| ≤
      ∑ i ∈ s, w i * (if S_pred i then (if decide (0 ≤ w i) then (1 : ℝ) else -1) else 0) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul]
  cases hS : S_pred i
  · have hui := hu i hi
    rw [hS, ite_bool_false] at hui
    have hu0 : |u i| = 0 := le_antisymm hui (abs_nonneg _)
    simp [hu0]
  · have hui := hu i hi
    rw [hS, ite_bool_true] at hui
    rw [ite_bool_true]
    have h1 : |w i| * |u i| ≤ |w i| := by nlinarith [abs_nonneg (w i)]
    by_cases hw : 0 ≤ w i
    · have hR : w i * (if decide (0 ≤ w i) = true then (1 : ℝ) else -1) = |w i| := by
        rw [decide_eq_true hw, ite_bool_true, mul_one, abs_of_nonneg hw]
      rw [hR]
      exact h1
    · have hR : w i * (if decide (0 ≤ w i) = true then (1 : ℝ) else -1) = |w i| := by
        rw [decide_eq_false hw, ite_bool_false, mul_neg_one, abs_of_neg (not_le.mp hw)]
      rw [hR]
      exact h1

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

private lemma exists_ge_of_sum_ge {ι : Type*} (s : Finset ι) (f : ι → ℝ) (w : ι → ℝ) (c : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hwpos : 0 < ∑ i ∈ s, w i)
    (hsum : c * (∑ i ∈ s, w i) ≤ ∑ i ∈ s, w i * f i) :
    ∃ i ∈ s, 0 < w i ∧ c ≤ f i := by
  by_contra hall
  push Not at hall
  have hlt : ∑ i ∈ s, w i * f i < ∑ i ∈ s, w i * c := by
    apply Finset.sum_lt_sum
    · intro i hi
      rcases (hw i hi).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · exact mul_le_mul_of_nonneg_left (hall i hi hpos).le hpos.le
    · have hne : ∃ i ∈ s, 0 < w i := by
        by_contra hnone
        push Not at hnone
        have hz : ∑ i ∈ s, w i = 0 :=
          Finset.sum_eq_zero fun i hi => le_antisymm (hnone i hi) (hw i hi)
        linarith
      obtain ⟨i, hi, hpos⟩ := hne
      exact ⟨i, hi, mul_lt_mul_of_pos_left (hall i hi hpos) hpos⟩
  rw [← Finset.sum_mul] at hlt
  linarith

/- ### Section 2.1: Basic density, triad, and `octSum` properties -/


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

lemma triCount_mul_triDens (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) :
    triCount P12 P13 P23 U V W * triDens H P12 P13 P23 U V W =
      triEdgeCount H P12 P13 P23 U V W := by
  unfold triDens
  by_cases h0 : triCount P12 P13 P23 U V W = 0
  · have he0 : triEdgeCount H P12 P13 P23 U V W = 0 :=
      le_antisymm ((triEdgeCount_le_triCount H P12 P13 P23 U V W).trans_eq h0)
        (triEdgeCount_nonneg H P12 P13 P23 U V W)
    rw [h0, he0]; simp
  · exact mul_div_cancel₀ _ h0

lemma triEdgeCount_not (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) :
    triEdgeCount (fun x y z => !(H x y z)) P12 P13 P23 U V W +
      triEdgeCount H P12 P13 P23 U V W = triCount P12 P13 P23 U V W := by
  unfold triEdgeCount triCount
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ =>
      bool_not_and_sum (H x y z) (P12 x y) (P13 x z) (P23 y z)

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

lemma octSum_neg (f : α → β → γ → ℝ) (U : Finset α) (V : Finset β) (W : Finset γ) :
    octSum (fun x y z => -f x y z) U V W = octSum f U V W := by
  unfold octSum
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma octSum_congr (f g : α → β → γ → ℝ) (U : Finset α) (V : Finset β) (W : Finset γ)
    (h : ∀ x ∈ U, ∀ y ∈ V, ∀ z ∈ W, f x y z = g x y z) :
    octSum f U V W = octSum g U V W := by
  unfold octSum
  refine Finset.sum_congr rfl fun x0 hx0 => Finset.sum_congr rfl fun x1 hx1 =>
    Finset.sum_congr rfl fun y0 hy0 => Finset.sum_congr rfl fun y1 hy1 =>
    Finset.sum_congr rfl fun z0 hz0 => Finset.sum_congr rfl fun z1 hz1 => ?_
  rw [h x0 hx0 y0 hy0 z0 hz0, h x0 hx0 y0 hy0 z1 hz1,
      h x0 hx0 y1 hy1 z0 hz0, h x0 hx0 y1 hy1 z1 hz1,
      h x1 hx1 y0 hy0 z0 hz0, h x1 hx1 y0 hy0 z1 hz1,
      h x1 hx1 y1 hy1 z0 hz0, h x1 hx1 y1 hy1 z1 hz1]

lemma IsTriadReg_not (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) (ε : ℝ) :
    IsTriadReg (fun x y z => !(H x y z)) P12 P13 P23 U V W ε ↔
      IsTriadReg H P12 P13 P23 U V W ε := by
  unfold IsTriadReg
  dsimp only
  suffices hEq :
      octSum (triadDev (fun x y z => !(H x y z)) P12 P13 P23
        (triDens (fun x y z => !(H x y z)) P12 P13 P23 U V W)) U V W =
      octSum (triadDev H P12 P13 P23 (triDens H P12 P13 P23 U V W)) U V W by
    rw [hEq]
  by_cases hT : triCount P12 P13 P23 U V W = 0
  · have hno : ∀ x ∈ U, ∀ y ∈ V, ∀ z ∈ W, (P12 x y && P13 x z && P23 y z) = false := by
      have h0 : ∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
          (if P12 x y && P13 x z && P23 y z then (1 : ℝ) else 0) = 0 := hT
      have hnn1 : ∀ x ∈ U, 0 ≤ ∑ y ∈ V, ∑ z ∈ W,
          if P12 x y && P13 x z && P23 y z then (1 : ℝ) else 0 := fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      intro x hx y hy z hz
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn1).mp h0 x hx
      have hnn2 : ∀ y' ∈ V, 0 ≤ ∑ z' ∈ W,
          if P12 x y' && P13 x z' && P23 y' z' then (1 : ℝ) else 0 := fun _ _ =>
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg hnn2).mp h1 y hy
      have hnn3 : ∀ z' ∈ W, 0 ≤ (if P12 x y && P13 x z' && P23 y z' then (1 : ℝ) else 0) :=
        fun _ _ => by split_ifs <;> norm_num
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg hnn3).mp h2 z hz
      cases hP : P12 x y && P13 x z && P23 y z
      · rfl
      · simp [hP] at h3
    apply octSum_congr
    intro x hx y hy z hz
    simp only [triadDev, hno x hx y hy z hz, Bool.false_eq_true, ↓reduceIte]
  · have hp : triDens (fun x y z => !(H x y z)) P12 P13 P23 U V W =
        1 - triDens H P12 P13 P23 U V W := by
      unfold triDens
      have hsum := triEdgeCount_not H P12 P13 P23 U V W
      have hsub : triEdgeCount (fun x y z => !(H x y z)) P12 P13 P23 U V W =
          triCount P12 P13 P23 U V W - triEdgeCount H P12 P13 P23 U V W := by linarith
      rw [hsub, sub_div, div_self hT]
    rw [hp, ← octSum_neg (triadDev H P12 P13 P23 (triDens H P12 P13 P23 U V W)) U V W]
    apply octSum_congr
    intro x _ y _ z _
    unfold triadDev
    cases hP : P12 x y && P13 x z && P23 y z
    · simp
    · simp only [ite_true]
      exact bool_not_sub_one (H x y z) _

/- ### Section 2.2: Gowers-Cauchy-Schwarz for 8 functions (`oct_cauchy_schwarz_8`) -/

def octInner (F : Bool → Bool → Bool → α → β → γ → ℝ)
    (U : Finset α) (V : Finset β) (W : Finset γ) : ℝ :=
  ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
    F false false false x0 y0 z0 * F false false true x0 y0 z1 *
    F false true false x0 y1 z0 * F false true true x0 y1 z1 *
    F true false false x1 y0 z0 * F true false true x1 y0 z1 *
    F true true false x1 y1 z0 * F true true true x1 y1 z1

private lemma octInner_dup_x_nonneg (F : Bool → Bool → Bool → α → β → γ → ℝ) (a : Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) :
    0 ≤ octInner (fun _ b c => F a b c) U V W := by
  unfold octInner
  rw [sum_swap_2_4]
  refine Finset.sum_nonneg fun y0 _ => Finset.sum_nonneg fun y1 _ =>
    Finset.sum_nonneg fun z0 _ => Finset.sum_nonneg fun z1 _ => ?_
  have hsq :
      (∑ x0 ∈ U, ∑ x1 ∈ U,
        F a false false x0 y0 z0 * F a false true x0 y0 z1 *
        F a true false x0 y1 z0 * F a true true x0 y1 z1 *
        F a false false x1 y0 z0 * F a false true x1 y0 z1 *
        F a true false x1 y1 z0 * F a true true x1 y1 z1) =
      (∑ x ∈ U,
        F a false false x y0 z0 * F a false true x y0 z1 *
        F a true false x y1 z0 * F a true true x y1 z1) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x0 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    ring
  rw [hsq]
  exact sq_nonneg _

private lemma octInner_dup_y_nonneg (F : Bool → Bool → Bool → α → β → γ → ℝ) (b : Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) :
    0 ≤ octInner (fun a _ c => F a b c) U V W := by
  unfold octInner
  refine Finset.sum_nonneg fun x0 _ => Finset.sum_nonneg fun x1 _ => ?_
  rw [sum_swap_2_2]
  refine Finset.sum_nonneg fun z0 _ => Finset.sum_nonneg fun z1 _ => ?_
  have hsq :
      (∑ y0 ∈ V, ∑ y1 ∈ V,
        F false b false x0 y0 z0 * F false b true x0 y0 z1 *
        F false b false x0 y1 z0 * F false b true x0 y1 z1 *
        F true b false x1 y0 z0 * F true b true x1 y0 z1 *
        F true b false x1 y1 z0 * F true b true x1 y1 z1) =
      (∑ y ∈ V,
        F false b false x0 y z0 * F false b true x0 y z1 *
        F true b false x1 y z0 * F true b true x1 y z1) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y0 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y1 _ => ?_
    ring
  rw [hsq]
  exact sq_nonneg _

private lemma octInner_cs_x (F : Bool → Bool → Bool → α → β → γ → ℝ)
    (U : Finset α) (V : Finset β) (W : Finset γ) :
    (octInner F U V W) ^ 2 ≤
      octInner (fun _ b c => F false b c) U V W *
      octInner (fun _ b c => F true b c) U V W := by
  let L : β → β → γ → γ → ℝ := fun y0 y1 z0 z1 =>
    ∑ x0 ∈ U, F false false false x0 y0 z0 * F false false true x0 y0 z1 *
      F false true false x0 y1 z0 * F false true true x0 y1 z1
  let R : β → β → γ → γ → ℝ := fun y0 y1 z0 z1 =>
    ∑ x1 ∈ U, F true false false x1 y0 z0 * F true false true x1 y0 z1 *
      F true true false x1 y1 z0 * F true true true x1 y1 z1
  have hLHS : octInner F U V W =
      ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W, L y0 y1 z0 z1 * R y0 y1 z0 z1 := by
    unfold octInner
    rw [sum_swap_2_4]
    refine Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun y1 _ =>
      Finset.sum_congr rfl fun z0 _ => Finset.sum_congr rfl fun z1 _ => ?_
    simp only [L, R, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x0 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    ring
  have hLsq : octInner (fun _ b c => F false b c) U V W =
      ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W, L y0 y1 z0 z1 ^ 2 := by
    unfold octInner
    rw [sum_swap_2_4]
    refine Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun y1 _ =>
      Finset.sum_congr rfl fun z0 _ => Finset.sum_congr rfl fun z1 _ => ?_
    simp only [L, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x0 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    ring
  have hRsq : octInner (fun _ b c => F true b c) U V W =
      ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W, R y0 y1 z0 z1 ^ 2 := by
    unfold octInner
    rw [sum_swap_2_4]
    refine Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun y1 _ =>
      Finset.sum_congr rfl fun z0 _ => Finset.sum_congr rfl fun z1 _ => ?_
    simp only [R, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x0 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    ring
  rw [hLHS, hLsq, hRsq]
  exact cs_sum4 V V W W L R

private lemma octInner_cs_y (F : Bool → Bool → Bool → α → β → γ → ℝ)
    (U : Finset α) (V : Finset β) (W : Finset γ) :
    (octInner F U V W) ^ 2 ≤
      octInner (fun a _ c => F a false c) U V W *
      octInner (fun a _ c => F a true c) U V W := by
  let L : α → α → γ → γ → ℝ := fun x0 x1 z0 z1 =>
    ∑ y0 ∈ V, F false false false x0 y0 z0 * F false false true x0 y0 z1 *
      F true false false x1 y0 z0 * F true false true x1 y0 z1
  let R : α → α → γ → γ → ℝ := fun x0 x1 z0 z1 =>
    ∑ y1 ∈ V, F false true false x0 y1 z0 * F false true true x0 y1 z1 *
      F true true false x1 y1 z0 * F true true true x1 y1 z1
  have hLHS : octInner F U V W =
      ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ z0 ∈ W, ∑ z1 ∈ W, L x0 x1 z0 z1 * R x0 x1 z0 z1 := by
    unfold octInner
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ => ?_
    rw [sum_swap_2_2]
    refine Finset.sum_congr rfl fun z0 _ => Finset.sum_congr rfl fun z1 _ => ?_
    simp only [L, R, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y0 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y1 _ => ?_
    ring
  have hLsq : octInner (fun a _ c => F a false c) U V W =
      ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ z0 ∈ W, ∑ z1 ∈ W, L x0 x1 z0 z1 ^ 2 := by
    unfold octInner
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ => ?_
    rw [sum_swap_2_2]
    refine Finset.sum_congr rfl fun z0 _ => Finset.sum_congr rfl fun z1 _ => ?_
    simp only [L, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y0 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y1 _ => ?_
    ring
  have hRsq : octInner (fun a _ c => F a true c) U V W =
      ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ z0 ∈ W, ∑ z1 ∈ W, R x0 x1 z0 z1 ^ 2 := by
    unfold octInner
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ => ?_
    rw [sum_swap_2_2]
    refine Finset.sum_congr rfl fun z0 _ => Finset.sum_congr rfl fun z1 _ => ?_
    simp only [R, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y0 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y1 _ => ?_
    ring
  rw [hLHS, hLsq, hRsq]
  exact cs_sum4 U U W W L R

private lemma octInner_cs_z (F : Bool → Bool → Bool → α → β → γ → ℝ)
    (U : Finset α) (V : Finset β) (W : Finset γ) :
    (octInner F U V W) ^ 2 ≤
      octInner (fun a b _ => F a b false) U V W *
      octInner (fun a b _ => F a b true) U V W := by
  let L : α → α → β → β → ℝ := fun x0 x1 y0 y1 =>
    ∑ z0 ∈ W, F false false false x0 y0 z0 * F false true false x0 y1 z0 *
      F true false false x1 y0 z0 * F true true false x1 y1 z0
  let R : α → α → β → β → ℝ := fun x0 x1 y0 y1 =>
    ∑ z1 ∈ W, F false false true x0 y0 z1 * F false true true x0 y1 z1 *
      F true false true x1 y0 z1 * F true true true x1 y1 z1
  have hLHS : octInner F U V W =
      ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, L x0 x1 y0 y1 * R x0 x1 y0 y1 := by
    unfold octInner
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ =>
      Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun y1 _ => ?_
    simp only [L, R, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z0 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z1 _ => ?_
    ring
  have hLsq : octInner (fun a b _ => F a b false) U V W =
      ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, L x0 x1 y0 y1 ^ 2 := by
    unfold octInner
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ =>
      Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun y1 _ => ?_
    simp only [L, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z0 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z1 _ => ?_
    ring
  have hRsq : octInner (fun a b _ => F a b true) U V W =
      ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, R x0 x1 y0 y1 ^ 2 := by
    unfold octInner
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ =>
      Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun y1 _ => ?_
    simp only [R, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z0 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z1 _ => ?_
    ring
  rw [hLHS, hLsq, hRsq]
  exact cs_sum4 U U V V L R

private lemma octInner_const (f : α → β → γ → ℝ) (U : Finset α) (V : Finset β) (W : Finset γ) :
    octInner (fun _ _ _ => f) U V W = octSum f U V W := rfl

theorem oct_cauchy_schwarz_8 (F : Bool → Bool → Bool → α → β → γ → ℝ)
    (U : Finset α) (V : Finset β) (W : Finset γ) :
    (octInner F U V W) ^ 8 ≤
      octSum (F false false false) U V W * octSum (F false false true) U V W *
      octSum (F false true false) U V W * octSum (F false true true) U V W *
      octSum (F true false false) U V W * octSum (F true false true) U V W *
      octSum (F true true false) U V W * octSum (F true true true) U V W := by
  have hx := octInner_cs_x F U V W
  have hx0_nn : 0 ≤ octInner (fun _ b c => F false b c) U V W := octInner_dup_x_nonneg F false U V W
  have hx1_nn : 0 ≤ octInner (fun _ b c => F true b c) U V W := octInner_dup_x_nonneg F true U V W
  have hy0 := octInner_cs_y (fun _ b c => F false b c) U V W
  have hy1 := octInner_cs_y (fun _ b c => F true b c) U V W
  have hy00_nn : 0 ≤ octInner (fun _ _ c => F false false c) U V W :=
    octInner_dup_y_nonneg (fun _ b c => F false b c) false U V W
  have hy01_nn : 0 ≤ octInner (fun _ _ c => F false true c) U V W :=
    octInner_dup_y_nonneg (fun _ b c => F false b c) true U V W
  have hy10_nn : 0 ≤ octInner (fun _ _ c => F true false c) U V W :=
    octInner_dup_y_nonneg (fun _ b c => F true b c) false U V W
  have hy11_nn : 0 ≤ octInner (fun _ _ c => F true true c) U V W :=
    octInner_dup_y_nonneg (fun _ b c => F true b c) true U V W
  have hz00 := octInner_cs_z (fun _ _ c => F false false c) U V W
  have hz01 := octInner_cs_z (fun _ _ c => F false true c) U V W
  have hz10 := octInner_cs_z (fun _ _ c => F true false c) U V W
  have hz11 := octInner_cs_z (fun _ _ c => F true true c) U V W
  simp only [octInner_const] at hz00 hz01 hz10 hz11
  have h4 : (octInner F U V W) ^ 4 ≤
      (octInner (fun _ _ c => F false false c) U V W *
       octInner (fun _ _ c => F false true c) U V W) *
      (octInner (fun _ _ c => F true false c) U V W *
       octInner (fun _ _ c => F true true c) U V W) := by
    have hs : ((octInner F U V W) ^ 2) ^ 2 ≤
        (octInner (fun _ b c => F false b c) U V W *
         octInner (fun _ b c => F true b c) U V W) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hx 2
    have hpow : ((octInner F U V W) ^ 2) ^ 2 = (octInner F U V W) ^ 4 := by ring
    have hmul : (octInner (fun _ b c => F false b c) U V W *
        octInner (fun _ b c => F true b c) U V W) ^ 2 =
        octInner (fun _ b c => F false b c) U V W ^ 2 *
        octInner (fun _ b c => F true b c) U V W ^ 2 := by ring
    rw [hpow, hmul] at hs
    exact hs.trans (mul_le_mul hy0 hy1 (sq_nonneg _) (mul_nonneg hy00_nn hy01_nn))
  have h8 : ((octInner F U V W) ^ 4) ^ 2 ≤
      ((octInner (fun _ _ c => F false false c) U V W *
        octInner (fun _ _ c => F false true c) U V W) *
       (octInner (fun _ _ c => F true false c) U V W *
        octInner (fun _ _ c => F true true c) U V W)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h4 2
  have hpow8 : ((octInner F U V W) ^ 4) ^ 2 = (octInner F U V W) ^ 8 := by ring
  have hmul8 :
      ((octInner (fun _ _ c => F false false c) U V W *
        octInner (fun _ _ c => F false true c) U V W) *
       (octInner (fun _ _ c => F true false c) U V W *
        octInner (fun _ _ c => F true true c) U V W)) ^ 2 =
      (octInner (fun _ _ c => F false false c) U V W ^ 2 *
       octInner (fun _ _ c => F false true c) U V W ^ 2) *
      (octInner (fun _ _ c => F true false c) U V W ^ 2 *
       octInner (fun _ _ c => F true true c) U V W ^ 2) := by ring
  rw [hpow8, hmul8] at h8
  have h000 := octSum_nonneg (F false false false) U V W
  have h001 := octSum_nonneg (F false false true) U V W
  have h010 := octSum_nonneg (F false true false) U V W
  have h011 := octSum_nonneg (F false true true) U V W
  have h100 := octSum_nonneg (F true false false) U V W
  have h101 := octSum_nonneg (F true false true) U V W
  have h110 := octSum_nonneg (F true true false) U V W
  have h111 := octSum_nonneg (F true true true) U V W
  have hL : octInner (fun _ _ c => F false false c) U V W ^ 2 *
      octInner (fun _ _ c => F false true c) U V W ^ 2 ≤
      (octSum (F false false false) U V W * octSum (F false false true) U V W) *
      (octSum (F false true false) U V W * octSum (F false true true) U V W) :=
    mul_le_mul hz00 hz01 (sq_nonneg _) (mul_nonneg h000 h001)
  have hR : octInner (fun _ _ c => F true false c) U V W ^ 2 *
      octInner (fun _ _ c => F true true c) U V W ^ 2 ≤
      (octSum (F true false false) U V W * octSum (F true false true) U V W) *
      (octSum (F true true false) U V W * octSum (F true true true) U V W) :=
    mul_le_mul hz10 hz11 (sq_nonneg _) (mul_nonneg h100 h101)
  have hfin := h8.trans (mul_le_mul hL hR (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (mul_nonneg h000 h001) (mul_nonneg h010 h011)))
  linarith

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

def octCount (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) : ℝ :=
  ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
    if isOct P12 P13 P23 x0 x1 y0 y1 z0 z1 then (1 : ℝ) else 0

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


private lemma triadDev_supp (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool) (p : ℝ) :
    ∀ x y z, (P12 x y && P13 x z && P23 y z) = false →
      triadDev H P12 P13 P23 p x y z = 0 := by
  intro x y z hP
  simp [triadDev, hP]

private lemma prod8_add_eq_sum_bool (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : ℝ) :
    (a0 + b0) * (a1 + b1) * (a2 + b2) * (a3 + b3) *
    (a4 + b4) * (a5 + b5) * (a6 + b6) * (a7 + b7) =
    ∑ c0 : Bool, ∑ c1 : Bool, ∑ c2 : Bool, ∑ c3 : Bool,
    ∑ c4 : Bool, ∑ c5 : Bool, ∑ c6 : Bool, ∑ c7 : Bool,
      (if c0 then a0 else b0) * (if c1 then a1 else b1) *
      (if c2 then a2 else b2) * (if c3 then a3 else b3) *
      (if c4 then a4 else b4) * (if c5 then a5 else b5) *
      (if c6 then a6 else b6) * (if c7 then a7 else b7) := by
  have h1 : ∀ (a b c : ℝ), (a + b) * c = ∑ x : Bool, (if x then a else b) * c := fun a b c => by
    rw [Fintype.sum_bool]; simp [add_mul]
  have h1m : ∀ (p a b c : ℝ), p * ((a + b) * c) = ∑ x : Bool, (p * (if x then a else b)) * c :=
    fun p a b c => by rw [Fintype.sum_bool]; simp [add_mul, mul_add, mul_assoc]
  have h2 : ∀ (p a b : ℝ), p * (a + b) = ∑ x : Bool, p * (if x then a else b) := fun p a b => by
    rw [Fintype.sum_bool]; simp [mul_add]
  have hlhs : (a0 + b0) * (a1 + b1) * (a2 + b2) * (a3 + b3) * (a4 + b4) * (a5 + b5) * (a6 + b6) * (a7 + b7) =
      (a0 + b0) * ((a1 + b1) * ((a2 + b2) * ((a3 + b3) * ((a4 + b4) * ((a5 + b5) * ((a6 + b6) * (a7 + b7))))))) := by
    ring
  rw [hlhs]
  rw [h1]; refine Finset.sum_congr rfl fun c0 _ => ?_
  rw [h1m]; refine Finset.sum_congr rfl fun c1 _ => ?_
  rw [h1m]; refine Finset.sum_congr rfl fun c2 _ => ?_
  rw [h1m]; refine Finset.sum_congr rfl fun c3 _ => ?_
  rw [h1m]; refine Finset.sum_congr rfl fun c4 _ => ?_
  rw [h1m]; refine Finset.sum_congr rfl fun c5 _ => ?_
  rw [h1m]; refine Finset.sum_congr rfl fun c6 _ => ?_
  exact h2 _ _ _

private lemma sum6_comm_bool (U : Finset α) (V : Finset β) (W : Finset γ)
    (F : α → α → β → β → γ → γ → Bool → ℝ) :
    (∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
      ∑ c : Bool, F x0 x1 y0 y1 z0 z1 c) =
    ∑ c : Bool, ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
      F x0 x1 y0 y1 z0 z1 c := by
  simp_rw [Fintype.sum_bool, Finset.sum_add_distrib]

theorem oct_triangle_ineq (f g : α → β → γ → ℝ)
    (U : Finset α) (V : Finset β) (W : Finset γ) :
    octSum (fun x y z => f x y z + g x y z) U V W ≤
      ((octSum f U V W) ^ ((1 : ℝ) / 8) + (octSum g U V W) ^ ((1 : ℝ) / 8)) ^ 8 := by
  let u : ℝ := (octSum f U V W) ^ ((1 : ℝ) / 8)
  let v : ℝ := (octSum g U V W) ^ ((1 : ℝ) / 8)
  have hu_nn : 0 ≤ u := Real.rpow_nonneg (octSum_nonneg f U V W) _
  have hv_nn : 0 ≤ v := Real.rpow_nonneg (octSum_nonneg g U V W) _
  have hu8 : u ^ 8 = octSum f U V W := rpow_inv8_pow8 (octSum_nonneg f U V W)
  have hv8 : v ^ 8 = octSum g U V W := rpow_inv8_pow8 (octSum_nonneg g U V W)
  let pick : Bool → α → β → γ → ℝ := fun c => if c then f else g
  let pickN : Bool → ℝ := fun c => if c then u else v
  have hpickN_nn : ∀ c : Bool, 0 ≤ pickN c := fun c => by cases c <;> assumption
  have hpickN_pow : ∀ c : Bool, pickN c ^ 8 = octSum (pick c) U V W := fun c => by
    cases c <;> simp [pick, pickN, hu8, hv8]
  -- Expand LHS into 8 nested Bool sums of octInner
  have hLHS : octSum (fun x y z => f x y z + g x y z) U V W =
      ∑ c0 : Bool, ∑ c1 : Bool, ∑ c2 : Bool, ∑ c3 : Bool,
      ∑ c4 : Bool, ∑ c5 : Bool, ∑ c6 : Bool, ∑ c7 : Bool,
        octInner (fun a b d =>
          match a, b, d with
          | false, false, false => pick c0
          | false, false, true  => pick c1
          | false, true,  false => pick c2
          | false, true,  true  => pick c3
          | true,  false, false => pick c4
          | true,  false, true  => pick c5
          | true,  true,  false => pick c6
          | true,  true,  true  => pick c7) U V W := by
    have hpt : ∀ x0 x1 y0 y1 z0 z1,
        (f x0 y0 z0 + g x0 y0 z0) * (f x0 y0 z1 + g x0 y0 z1) *
        (f x0 y1 z0 + g x0 y1 z0) * (f x0 y1 z1 + g x0 y1 z1) *
        (f x1 y0 z0 + g x1 y0 z0) * (f x1 y0 z1 + g x1 y0 z1) *
        (f x1 y1 z0 + g x1 y1 z0) * (f x1 y1 z1 + g x1 y1 z1) =
        ∑ c0 : Bool, ∑ c1 : Bool, ∑ c2 : Bool, ∑ c3 : Bool,
        ∑ c4 : Bool, ∑ c5 : Bool, ∑ c6 : Bool, ∑ c7 : Bool,
          pick c0 x0 y0 z0 * pick c1 x0 y0 z1 * pick c2 x0 y1 z0 * pick c3 x0 y1 z1 *
          pick c4 x1 y0 z0 * pick c5 x1 y0 z1 * pick c6 x1 y1 z0 * pick c7 x1 y1 z1 := by
      intro x0 x1 y0 y1 z0 z1
      rw [prod8_add_eq_sum_bool]
      refine Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun c1 _ =>
        Finset.sum_congr rfl fun c2 _ => Finset.sum_congr rfl fun c3 _ =>
        Finset.sum_congr rfl fun c4 _ => Finset.sum_congr rfl fun c5 _ =>
        Finset.sum_congr rfl fun c6 _ => Finset.sum_congr rfl fun c7 _ => ?_
      have hpick : ∀ (c : Bool) (x : α) (y : β) (z : γ),
          (if c then f x y z else g x y z) = pick c x y z := fun c _ _ _ => by
        cases c <;> rfl
      simp only [hpick]
    unfold octSum
    have h1 : (∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
          (f x0 y0 z0 + g x0 y0 z0) * (f x0 y0 z1 + g x0 y0 z1) *
          (f x0 y1 z0 + g x0 y1 z0) * (f x0 y1 z1 + g x0 y1 z1) *
          (f x1 y0 z0 + g x1 y0 z0) * (f x1 y0 z1 + g x1 y0 z1) *
          (f x1 y1 z0 + g x1 y1 z0) * (f x1 y1 z1 + g x1 y1 z1)) =
        ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W,
          ∑ c0 : Bool, ∑ c1 : Bool, ∑ c2 : Bool, ∑ c3 : Bool,
          ∑ c4 : Bool, ∑ c5 : Bool, ∑ c6 : Bool, ∑ c7 : Bool,
            pick c0 x0 y0 z0 * pick c1 x0 y0 z1 * pick c2 x0 y1 z0 * pick c3 x0 y1 z1 *
            pick c4 x1 y0 z0 * pick c5 x1 y0 z1 * pick c6 x1 y1 z0 * pick c7 x1 y1 z1 :=
      Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ =>
        Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun y1 _ =>
        Finset.sum_congr rfl fun z0 _ => Finset.sum_congr rfl fun z1 _ =>
          hpt x0 x1 y0 y1 z0 z1
    rw [h1]
    rw [sum6_comm_bool]
    refine Finset.sum_congr rfl fun c0 _ => ?_
    rw [sum6_comm_bool]
    refine Finset.sum_congr rfl fun c1 _ => ?_
    rw [sum6_comm_bool]
    refine Finset.sum_congr rfl fun c2 _ => ?_
    rw [sum6_comm_bool]
    refine Finset.sum_congr rfl fun c3 _ => ?_
    rw [sum6_comm_bool]
    refine Finset.sum_congr rfl fun c4 _ => ?_
    rw [sum6_comm_bool]
    refine Finset.sum_congr rfl fun c5 _ => ?_
    rw [sum6_comm_bool]
    refine Finset.sum_congr rfl fun c6 _ => ?_
    rw [sum6_comm_bool]
    refine Finset.sum_congr rfl fun c7 _ => ?_
    rfl
  -- Expand RHS into the matching 8 nested Bool sums
  have hRHS : (u + v) ^ 8 =
      ∑ c0 : Bool, ∑ c1 : Bool, ∑ c2 : Bool, ∑ c3 : Bool,
      ∑ c4 : Bool, ∑ c5 : Bool, ∑ c6 : Bool, ∑ c7 : Bool,
        pickN c0 * pickN c1 * pickN c2 * pickN c3 *
        pickN c4 * pickN c5 * pickN c6 * pickN c7 := by
    have h8 : (u + v) ^ 8 =
        (u + v) * (u + v) * (u + v) * (u + v) *
        (u + v) * (u + v) * (u + v) * (u + v) := by ring
    rw [h8, prod8_add_eq_sum_bool]
  rw [hLHS, hRHS]
  refine Finset.sum_le_sum fun c0 _ => Finset.sum_le_sum fun c1 _ =>
    Finset.sum_le_sum fun c2 _ => Finset.sum_le_sum fun c3 _ =>
    Finset.sum_le_sum fun c4 _ => Finset.sum_le_sum fun c5 _ =>
    Finset.sum_le_sum fun c6 _ => Finset.sum_le_sum fun c7 _ => ?_
  have hcs := oct_cauchy_schwarz_8 (fun a b d =>
    match a, b, d with
    | false, false, false => pick c0
    | false, false, true  => pick c1
    | false, true,  false => pick c2
    | false, true,  true  => pick c3
    | true,  false, false => pick c4
    | true,  false, true  => pick c5
    | true,  true,  false => pick c6
    | true,  true,  true  => pick c7) U V W
  dsimp only at hcs
  have hprod_nn : 0 ≤ pickN c0 * pickN c1 * pickN c2 * pickN c3 *
      pickN c4 * pickN c5 * pickN c6 * pickN c7 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (hpickN_nn c0) (hpickN_nn c1)) (hpickN_nn c2)) (hpickN_nn c3))
      (hpickN_nn c4)) (hpickN_nn c5)) (hpickN_nn c6)) (hpickN_nn c7)
  have hpow_rhs :
      (pickN c0 * pickN c1 * pickN c2 * pickN c3 *
       pickN c4 * pickN c5 * pickN c6 * pickN c7) ^ 8 =
      octSum (pick c0) U V W * octSum (pick c1) U V W *
      octSum (pick c2) U V W * octSum (pick c3) U V W *
      octSum (pick c4) U V W * octSum (pick c5) U V W *
      octSum (pick c6) U V W * octSum (pick c7) U V W := by
    simp only [mul_pow, hpickN_pow]
  rw [← hpow_rhs] at hcs
  exact le_of_pow8_le_pow8 hprod_nn hcs

theorem octNorm_add_le (f g : α → β → γ → ℝ)
    (U : Finset α) (V : Finset β) (W : Finset γ) :
    (octSum (fun x y z => f x y z + g x y z) U V W) ^ ((1 : ℝ) / 8) ≤
      (octSum f U V W) ^ ((1 : ℝ) / 8) + (octSum g U V W) ^ ((1 : ℝ) / 8) := by
  have htri := oct_triangle_ineq f g U V W
  have hnn_sum : 0 ≤ octSum (fun x y z => f x y z + g x y z) U V W := octSum_nonneg _ U V W
  have hnn_rhs : 0 ≤ (octSum f U V W) ^ ((1 : ℝ) / 8) + (octSum g U V W) ^ ((1 : ℝ) / 8) :=
    add_nonneg (Real.rpow_nonneg (octSum_nonneg f U V W) _)
      (Real.rpow_nonneg (octSum_nonneg g U V W) _)
  rw [← rpow_inv8_pow8 hnn_sum] at htri
  exact le_of_pow8_le_pow8 hnn_rhs htri

/- ### Section 2.7: Lemma 2.3 — Fixed-Jump Octahedral Energy Increment (`oct_energy_increment`) -/

def octExt (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) (x0 : α) (y0 : β) (z0 : γ) : ℝ :=
  ∑ x1 ∈ U, ∑ y1 ∈ V, ∑ z1 ∈ W,
    if isOct P12 P13 P23 x0 x1 y0 y1 z0 z1 then (1 : ℝ) else 0

def octExtSqSum (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) : ℝ :=
  ∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W,
    if P12 x0 y0 && P13 x0 z0 && P23 y0 z0
    then (octExt P12 P13 P23 U V W x0 y0 z0) ^ 2
    else 0

def sig {r : ℕ} (A : Fin r → α → β → Bool) (x : α) (y : β) : Fin r → Bool :=
  fun i => A i x y

def subRel {r : ℕ} (P : α → β → Bool) (A : Fin r → α → β → Bool)
    (s : Fin r → Bool) (x : α) (y : β) : Bool :=
  P x y && decide (∀ i : Fin r, A i x y = s i)

def refinedTriadEnergy (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ)
    {r : ℕ} (A : Fin r → α → β → Bool) (B : Fin r → α → γ → Bool) (C : Fin r → β → γ → Bool) : ℝ :=
  ∑ s12 : Fin r → Bool, ∑ s13 : Fin r → Bool, ∑ s23 : Fin r → Bool,
    triCount (subRel P12 A s12) (subRel P13 B s13) (subRel P23 C s23) U V W *
      (triDens H (subRel P12 A s12) (subRel P13 B s13) (subRel P23 C s23) U V W) ^ 2

def condExp (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ)
    {r : ℕ} (A : Fin r → α → β → Bool) (B : Fin r → α → γ → Bool) (C : Fin r → β → γ → Bool)
    (x : α) (y : β) (z : γ) : ℝ :=
  if P12 x y && P13 x z && P23 y z then
    triDens H (subRel P12 A (sig A x y)) (subRel P13 B (sig B x z))
      (subRel P23 C (sig C y z)) U V W
  else 0

def residual (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ)
    {r : ℕ} (A : Fin r → α → β → Bool) (B : Fin r → α → γ → Bool) (C : Fin r → β → γ → Bool)
    (x : α) (y : β) (z : γ) : ℝ :=
  if P12 x y && P13 x z && P23 y z then
    (if H x y z then (1 : ℝ) else 0) - condExp H P12 P13 P23 U V W A B C x y z
  else 0

private def extend2 {r : ℕ} {τ : Type*} (f : Fin r → τ) (g1 g2 : τ) : Fin (r + 2) → τ :=
  fun i =>
    if h1 : i.val < r then f ⟨i.val, h1⟩
    else if i.val = r then g1
    else g2

private def restrict2 {r : ℕ} (s : Fin (r + 2) → Bool) : Fin r → Bool :=
  fun i => s ⟨i.val, by omega⟩

private lemma restrict2_sig_extend2 {r : ℕ}
    (A : Fin r → α → β → Bool) (A1 A2 : α → β → Bool) (x : α) (y : β) :
    restrict2 (sig (extend2 A A1 A2) x y) = sig A x y := by
  funext i
  simp [restrict2, sig, extend2, i.isLt]

private lemma sig_extend2_r {r : ℕ}
    (A : Fin r → α → β → Bool) (A1 A2 : α → β → Bool) (x : α) (y : β) :
    sig (extend2 A A1 A2) x y ⟨r, by omega⟩ = A1 x y := by
  simp [sig, extend2]

private lemma sig_extend2_r1 {r : ℕ}
    (A : Fin r → α → β → Bool) (A1 A2 : α → β → Bool) (x : α) (y : β) :
    sig (extend2 A A1 A2) x y ⟨r + 1, by omega⟩ = A2 x y := by
  simp [sig, extend2]

private lemma subRel_tri_iff {r : ℕ}
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (A : Fin r → α → β → Bool) (B : Fin r → α → γ → Bool) (C : Fin r → β → γ → Bool)
    (s12 s13 s23 : Fin r → Bool) (x : α) (y : β) (z : γ) :
    (subRel P12 A s12 x y && subRel P13 B s13 x z && subRel P23 C s23 y z) = true ↔
      (P12 x y && P13 x z && P23 y z) = true ∧
      sig A x y = s12 ∧ sig B x z = s13 ∧ sig C y z = s23 := by
  simp only [subRel, sig, Bool.and_eq_true, decide_eq_true_iff, funext_iff]
  tauto

private lemma sum_tri_by_cell {r : ℕ}
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ)
    (A : Fin r → α → β → Bool) (B : Fin r → α → γ → Bool) (C : Fin r → β → γ → Bool)
    (F : α → β → γ → ℝ) :
    (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
      if P12 x y && P13 x z && P23 y z then F x y z else 0) =
    ∑ s12 : Fin r → Bool, ∑ s13 : Fin r → Bool, ∑ s23 : Fin r → Bool,
      ∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
        if subRel P12 A s12 x y && subRel P13 B s13 x z && subRel P23 C s23 y z
        then F x y z else 0 := by
  -- Swap the 3 signature sums inside (x, y, z)
  have hswap : ∀ G : (Fin r → Bool) → (Fin r → Bool) → (Fin r → Bool) → α → β → γ → ℝ,
      (∑ s12 : Fin r → Bool, ∑ s13 : Fin r → Bool, ∑ s23 : Fin r → Bool,
        ∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W, G s12 s13 s23 x y z) =
      ∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
        ∑ s12 : Fin r → Bool, ∑ s13 : Fin r → Bool, ∑ s23 : Fin r → Bool,
          G s12 s13 s23 x y z := by
    intro G
    have h1 : ∀ s12 s13,
        (∑ s23 : Fin r → Bool, ∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W, G s12 s13 s23 x y z) =
        ∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W, ∑ s23 : Fin r → Bool, G s12 s13 s23 x y z := by
      intro s12 s13
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
    have h2 : ∀ s12,
        (∑ s13 : Fin r → Bool, ∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
          ∑ s23 : Fin r → Bool, G s12 s13 s23 x y z) =
        ∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
          ∑ s13 : Fin r → Bool, ∑ s23 : Fin r → Bool, G s12 s13 s23 x y z := by
      intro s12
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  cases hP : P12 x y && P13 x z && P23 y z
  · symm
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Finset.sum_eq_zero fun s12 _ => Finset.sum_eq_zero fun s13 _ =>
      Finset.sum_eq_zero fun s23 _ => ?_
    have hneg : ¬ (subRel P12 A s12 x y && subRel P13 B s13 x z && subRel P23 C s23 y z) = true := by
      rw [subRel_tri_iff]; simp [hP]
    rw [if_neg hneg]
  · simp only [ite_true]
    symm
    have hpt : ∀ s12 s13 s23 : Fin r → Bool,
        (if subRel P12 A s12 x y && subRel P13 B s13 x z && subRel P23 C s23 y z
         then F x y z else 0) =
        if sig A x y = s12 then
          if sig B x z = s13 then
            if sig C y z = s23 then F x y z else 0
          else 0
        else 0 := by
      intro s12 s13 s23
      by_cases h1 : sig A x y = s12 <;> by_cases h2 : sig B x z = s13 <;>
        by_cases h3 : sig C y z = s23
      · rw [if_pos ((subRel_tri_iff P12 P13 P23 A B C s12 s13 s23 x y z).mpr ⟨hP, h1, h2, h3⟩),
            if_pos h1, if_pos h2, if_pos h3]
      · rw [if_neg (fun h => h3 ((subRel_tri_iff P12 P13 P23 A B C s12 s13 s23 x y z).mp h).2.2.2),
            if_pos h1, if_pos h2, if_neg h3]
      · rw [if_neg (fun h => h2 ((subRel_tri_iff P12 P13 P23 A B C s12 s13 s23 x y z).mp h).2.2.1),
            if_pos h1, if_neg h2]
      · rw [if_neg (fun h => h2 ((subRel_tri_iff P12 P13 P23 A B C s12 s13 s23 x y z).mp h).2.2.1),
            if_pos h1, if_neg h2]
      · rw [if_neg (fun h => h1 ((subRel_tri_iff P12 P13 P23 A B C s12 s13 s23 x y z).mp h).2.1),
            if_neg h1]
      · rw [if_neg (fun h => h1 ((subRel_tri_iff P12 P13 P23 A B C s12 s13 s23 x y z).mp h).2.1),
            if_neg h1]
      · rw [if_neg (fun h => h1 ((subRel_tri_iff P12 P13 P23 A B C s12 s13 s23 x y z).mp h).2.1),
            if_neg h1]
      · rw [if_neg (fun h => h1 ((subRel_tri_iff P12 P13 P23 A B C s12 s13 s23 x y z).mp h).2.1),
            if_neg h1]
    simp_rw [hpt]
    simp [Finset.sum_ite_eq]

private lemma sum_tri_residual_mul_const {r : ℕ}
    (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ)
    (A : Fin r → α → β → Bool) (B : Fin r → α → γ → Bool) (C : Fin r → β → γ → Bool)
    (φ : (Fin r → Bool) → (Fin r → Bool) → (Fin r → Bool) → ℝ) :
    (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
      if P12 x y && P13 x z && P23 y z
      then residual H P12 P13 P23 U V W A B C x y z * φ (sig A x y) (sig B x z) (sig C y z)
      else 0) = 0 := by
  rw [sum_tri_by_cell P12 P13 P23 U V W A B C]
  refine Finset.sum_eq_zero fun s12 _ => Finset.sum_eq_zero fun s13 _ =>
    Finset.sum_eq_zero fun s23 _ => ?_
  let Q12 := subRel P12 A s12
  let Q13 := subRel P13 B s13
  let Q23 := subRel P23 C s23
  have hcell :
      (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
        if Q12 x y && Q13 x z && Q23 y z
        then residual H P12 P13 P23 U V W A B C x y z * φ (sig A x y) (sig B x z) (sig C y z)
        else 0) =
      φ s12 s13 s23 *
        (triEdgeCount H Q12 Q13 Q23 U V W -
         triCount Q12 Q13 Q23 U V W * triDens H Q12 Q13 Q23 U V W) := by
    unfold triEdgeCount triCount
    rw [mul_sub]
    simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => ?_
    by_cases hQ : (Q12 x y && Q13 x z && Q23 y z) = true
    · obtain ⟨hP, hs12, hs13, hs23⟩ :=
        (subRel_tri_iff P12 P13 P23 A B C s12 s13 s23 x y z).mp hQ
      rw [if_pos hQ, if_pos hQ, bool_and4_eq, hQ, Bool.and_true]
      simp only [residual, condExp, hP, hs12, hs13, hs23, ite_true, Q12, Q13, Q23]
      ring
    · have hQ' : (Q12 x y && Q13 x z && Q23 y z) = false := Bool.eq_false_iff.mpr hQ
      rw [if_neg hQ, if_neg hQ, bool_and4_eq, hQ', Bool.and_false, ite_bool_false]
      ring
  rw [hcell, triCount_mul_triDens, sub_self, mul_zero]

private lemma sum_tri_condExp_sq {r : ℕ}
    (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ)
    (A : Fin r → α → β → Bool) (B : Fin r → α → γ → Bool) (C : Fin r → β → γ → Bool) :
    (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
      if P12 x y && P13 x z && P23 y z
      then (condExp H P12 P13 P23 U V W A B C x y z) ^ 2
      else 0) =
    refinedTriadEnergy H P12 P13 P23 U V W A B C := by
  rw [sum_tri_by_cell P12 P13 P23 U V W A B C]
  unfold refinedTriadEnergy
  refine Finset.sum_congr rfl fun s12 _ => Finset.sum_congr rfl fun s13 _ =>
    Finset.sum_congr rfl fun s23 _ => ?_
  let Q12 := subRel P12 A s12
  let Q13 := subRel P13 B s13
  let Q23 := subRel P23 C s23
  unfold triCount
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hQ : (Q12 x y && Q13 x z && Q23 y z) = true
  · obtain ⟨hP, hs12, hs13, hs23⟩ :=
      (subRel_tri_iff P12 P13 P23 A B C s12 s13 s23 x y z).mp hQ
    rw [if_pos hQ, if_pos hQ]
    simp only [condExp, hP, hs12, hs13, hs23, ite_true, one_mul]
  · rw [if_neg hQ, if_neg hQ, zero_mul]

private lemma sum_tri_condExp_diff_sq_base {r : ℕ}
    (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ)
    (A : Fin r → α → β → Bool) (B : Fin r → α → γ → Bool) (C : Fin r → β → γ → Bool) :
    (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
      if P12 x y && P13 x z && P23 y z
      then (condExp H P12 P13 P23 U V W A B C x y z - triDens H P12 P13 P23 U V W) ^ 2
      else 0) =
    refinedTriadEnergy H P12 P13 P23 U V W A B C -
      triCount P12 P13 P23 U V W * (triDens H P12 P13 P23 U V W) ^ 2 := by
  let g := condExp H P12 P13 P23 U V W A B C
  let p0 := triDens H P12 P13 P23 U V W
  have hsum_g :
      (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W, if P12 x y && P13 x z && P23 y z then g x y z else 0) =
      triCount P12 P13 P23 U V W * p0 := by
    have horth := sum_tri_residual_mul_const H P12 P13 P23 U V W A B C (fun _ _ _ => 1)
    have hdiff :
        (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
          if P12 x y && P13 x z && P23 y z
          then residual H P12 P13 P23 U V W A B C x y z * 1 else 0) =
        triEdgeCount H P12 P13 P23 U V W -
          ∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W, if P12 x y && P13 x z && P23 y z then g x y z else 0 := by
      unfold triEdgeCount
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun z _ => ?_
      cases hP : P12 x y && P13 x z && P23 y z
      · rw [bool_and4_eq, hP, Bool.and_false]
        simp
      · rw [bool_and4_eq, hP, Bool.and_true]
        simp only [ite_true, residual, hP, g, mul_one]
    have hm : triCount P12 P13 P23 U V W * p0 = triEdgeCount H P12 P13 P23 U V W :=
      triCount_mul_triDens H P12 P13 P23 U V W
    linarith
  have hexp :
      (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
        if P12 x y && P13 x z && P23 y z then (g x y z - p0) ^ 2 else 0) =
      (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W, if P12 x y && P13 x z && P23 y z then g x y z ^ 2 else 0) -
      2 * p0 * (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W, if P12 x y && P13 x z && P23 y z then g x y z else 0) +
      p0 ^ 2 * triCount P12 P13 P23 U V W := by
    unfold triCount
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  have hgsq : (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W, if P12 x y && P13 x z && P23 y z then g x y z ^ 2 else 0) =
      refinedTriadEnergy H P12 P13 P23 U V W A B C :=
    sum_tri_condExp_sq H P12 P13 P23 U V W A B C
  rw [hexp, hgsq, hsum_g]
  ring

private lemma sum_tri_condExp_diff_sq_extend2 {r : ℕ}
    (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ)
    (A : Fin r → α → β → Bool) (B : Fin r → α → γ → Bool) (C : Fin r → β → γ → Bool)
    (A1 A2 : α → β → Bool) (B1 B2 : α → γ → Bool) (C1 C2 : β → γ → Bool) :
    (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
      if P12 x y && P13 x z && P23 y z
      then (condExp H P12 P13 P23 U V W (extend2 A A1 A2) (extend2 B B1 B2) (extend2 C C1 C2) x y z -
            condExp H P12 P13 P23 U V W A B C x y z) ^ 2
      else 0) =
    refinedTriadEnergy H P12 P13 P23 U V W (extend2 A A1 A2) (extend2 B B1 B2) (extend2 C C1 C2) -
      refinedTriadEnergy H P12 P13 P23 U V W A B C := by
  let A' := extend2 A A1 A2
  let B' := extend2 B B1 B2
  let C' := extend2 C C1 C2
  let g := condExp H P12 P13 P23 U V W A B C
  let g' := condExp H P12 P13 P23 U V W A' B' C'
  let φ : (Fin r → Bool) → (Fin r → Bool) → (Fin r → Bool) → ℝ := fun s12 s13 s23 =>
    triDens H (subRel P12 A s12) (subRel P13 B s13) (subRel P23 C s23) U V W
  have horth1 : (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
      if P12 x y && P13 x z && P23 y z
      then residual H P12 P13 P23 U V W A B C x y z * g x y z else 0) = 0 := by
    trans (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
      if P12 x y && P13 x z && P23 y z
      then residual H P12 P13 P23 U V W A B C x y z * φ (sig A x y) (sig B x z) (sig C y z)
      else 0)
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun z _ => ?_
      cases hP : P12 x y && P13 x z && P23 y z
      · simp
      · simp only [ite_true, g, condExp, φ, hP]
    · exact sum_tri_residual_mul_const H P12 P13 P23 U V W A B C φ
  have horth2 : (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
      if P12 x y && P13 x z && P23 y z
      then residual H P12 P13 P23 U V W A' B' C' x y z * g x y z else 0) = 0 := by
    trans (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
      if P12 x y && P13 x z && P23 y z
      then residual H P12 P13 P23 U V W A' B' C' x y z *
        φ (restrict2 (sig A' x y)) (restrict2 (sig B' x z)) (restrict2 (sig C' y z))
      else 0)
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun z _ => ?_
      cases hP : P12 x y && P13 x z && P23 y z
      · simp
      · simp only [ite_true, g, condExp, φ, A', B', C', restrict2_sig_extend2, hP]
    · exact sum_tri_residual_mul_const H P12 P13 P23 U V W A' B' C'
        (fun s12 s13 s23 => φ (restrict2 s12) (restrict2 s13) (restrict2 s23))
  have hcross : (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
      if P12 x y && P13 x z && P23 y z then (g' x y z - g x y z) * g x y z else 0) = 0 := by
    have hsub : (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
        if P12 x y && P13 x z && P23 y z then (g' x y z - g x y z) * g x y z else 0) =
      (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
        if P12 x y && P13 x z && P23 y z
        then residual H P12 P13 P23 U V W A B C x y z * g x y z else 0) -
      (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
        if P12 x y && P13 x z && P23 y z
        then residual H P12 P13 P23 U V W A' B' C' x y z * g x y z else 0) := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun z _ => ?_
      cases hP : P12 x y && P13 x z && P23 y z
      · simp
      · simp only [ite_true, residual, hP]
        change (g' x y z - g x y z) * g x y z =
          ((if H x y z then (1 : ℝ) else 0) - g x y z) * g x y z -
          ((if H x y z then (1 : ℝ) else 0) - g' x y z) * g x y z
        ring
    rw [hsub, horth1, horth2, sub_self]
  have hexp :
      (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
        if P12 x y && P13 x z && P23 y z then (g' x y z - g x y z) ^ 2 else 0) =
      (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W, if P12 x y && P13 x z && P23 y z then g' x y z ^ 2 else 0) -
      (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W, if P12 x y && P13 x z && P23 y z then g x y z ^ 2 else 0) -
      2 * (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
        if P12 x y && P13 x z && P23 y z then (g' x y z - g x y z) * g x y z else 0) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  have hg_sq : (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W, if P12 x y && P13 x z && P23 y z then g x y z ^ 2 else 0) =
      refinedTriadEnergy H P12 P13 P23 U V W A B C :=
    sum_tri_condExp_sq H P12 P13 P23 U V W A B C
  have hg'_sq : (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W, if P12 x y && P13 x z && P23 y z then g' x y z ^ 2 else 0) =
      refinedTriadEnergy H P12 P13 P23 U V W A' B' C' :=
    sum_tri_condExp_sq H P12 P13 P23 U V W A' B' C'
  rw [hexp, hg'_sq, hg_sq, hcross]
  ring

private lemma subRel_elim0 (P : α → β → Bool) :
    subRel P (Fin.elim0 : Fin 0 → α → β → Bool) Fin.elim0 = P := by
  funext x y
  simp [subRel]

lemma refinedTriadEnergy_zero (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) :
    refinedTriadEnergy H P12 P13 P23 U V W Fin.elim0 Fin.elim0 Fin.elim0 =
      triCount P12 P13 P23 U V W * (triDens H P12 P13 P23 U V W) ^ 2 := by
  unfold refinedTriadEnergy
  have huniq : ∀ s : Fin 0 → Bool, s = Fin.elim0 := fun s => funext fun i => Fin.elim0 i
  rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Bool)
        (fun s _ hs => (hs (huniq s)).elim) (fun h => (h (Finset.mem_univ _)).elim)]
  rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Bool)
        (fun s _ hs => (hs (huniq s)).elim) (fun h => (h (Finset.mem_univ _)).elim)]
  rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Bool)
        (fun s _ hs => (hs (huniq s)).elim) (fun h => (h (Finset.mem_univ _)).elim)]
  rw [subRel_elim0 P12, subRel_elim0 P13, subRel_elim0 P23]

private lemma octSum_delta_le {r : ℕ}
    (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ)
    (A : Fin r → α → β → Bool) (B : Fin r → α → γ → Bool) (C : Fin r → β → γ → Bool) :
    (octSum (fun x y z =>
        if P12 x y && P13 x z && P23 y z
        then condExp H P12 P13 P23 U V W A B C x y z - triDens H P12 P13 P23 U V W
        else 0) U V W) ^ 2 ≤
      (refinedTriadEnergy H P12 P13 P23 U V W A B C -
        triCount P12 P13 P23 U V W * (triDens H P12 P13 P23 U V W) ^ 2) *
      octExtSqSum P12 P13 P23 U V W := by
  let Δ : α → β → γ → ℝ := fun x y z =>
    if P12 x y && P13 x z && P23 y z
    then condExp H P12 P13 P23 U V W A B C x y z - triDens H P12 P13 P23 U V W
    else 0
  have hΔ_supp : ∀ x y z, (P12 x y && P13 x z && P23 y z) = false → Δ x y z = 0 := by
    intro x y z hP; simp only [Δ, hP, ite_bool_false]
  have hΔ_bdd : ∀ x y z, |Δ x y z| ≤ 1 := by
    intro x y z
    simp only [Δ]
    cases hP : P12 x y && P13 x z && P23 y z
    · simp
    · simp only [ite_true, condExp, hP]
      have h1_0 := triDens_nonneg H (subRel P12 A (sig A x y))
        (subRel P13 B (sig B x z)) (subRel P23 C (sig C y z)) U V W
      have h1_1 := triDens_le_one H (subRel P12 A (sig A x y))
        (subRel P13 B (sig B x z)) (subRel P23 C (sig C y z)) U V W
      have h0_0 := triDens_nonneg H P12 P13 P23 U V W
      have h0_1 := triDens_le_one H P12 P13 P23 U V W
      rw [abs_le]; constructor <;> linarith
  have hle1 : octSum Δ U V W ≤
      ∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W,
        |Δ x0 y0 z0| * (if P12 x0 y0 && P13 x0 z0 && P23 y0 z0
          then octExt P12 P13 P23 U V W x0 y0 z0 else 0) := by
    -- Reorder octSum Δ to outer (x0, y0, z0) and inner (x1, y1, z1)
    have hreord : octSum Δ U V W =
        ∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, ∑ x1 ∈ U, ∑ y1 ∈ V, ∑ z1 ∈ W,
          Δ x0 y0 z0 * Δ x0 y0 z1 * Δ x0 y1 z0 * Δ x0 y1 z1 *
          Δ x1 y0 z0 * Δ x1 y0 z1 * Δ x1 y1 z0 * Δ x1 y1 z1 := by
      unfold octSum
      refine Finset.sum_congr rfl fun x0 _ => ?_
      rw [sum_swap_1_2 U V V]
      refine Finset.sum_congr rfl fun y0 _ => ?_
      have hinner : ∀ y1 ∈ V,
          (∑ x1 ∈ U, ∑ z0 ∈ W, ∑ z1 ∈ W,
            Δ x0 y0 z0 * Δ x0 y0 z1 * Δ x0 y1 z0 * Δ x0 y1 z1 *
            Δ x1 y0 z0 * Δ x1 y0 z1 * Δ x1 y1 z0 * Δ x1 y1 z1) =
          ∑ z0 ∈ W, ∑ x1 ∈ U, ∑ z1 ∈ W,
            Δ x0 y0 z0 * Δ x0 y0 z1 * Δ x0 y1 z0 * Δ x0 y1 z1 *
            Δ x1 y0 z0 * Δ x1 y0 z1 * Δ x1 y1 z0 * Δ x1 y1 z1 :=
        fun y1 _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun z0 _ => ?_
      rw [Finset.sum_comm]
    rw [hreord]
    refine Finset.sum_le_sum fun x0 _ => Finset.sum_le_sum fun y0 _ =>
      Finset.sum_le_sum fun z0 _ => ?_
    cases hP : P12 x0 y0 && P13 x0 z0 && P23 y0 z0
    · have h0 : Δ x0 y0 z0 = 0 := hΔ_supp x0 y0 z0 hP
      simp [h0]
    · simp only [ite_true, octExt, Finset.mul_sum]
      refine Finset.sum_le_sum fun x1 _ => Finset.sum_le_sum fun y1 _ =>
        Finset.sum_le_sum fun z1 _ => ?_
      cases hO : isOct P12 P13 P23 x0 x1 y0 y1 z0 z1
      · have hp0 := oct_prod_zero_of_not_isOct Δ P12 P13 P23 hΔ_supp x0 x1 y0 y1 z0 z1 hO
        simp [hp0]
      · simp only [ite_true, mul_one]
        have h7 : |Δ x0 y0 z1 * Δ x0 y1 z0 * Δ x0 y1 z1 *
            Δ x1 y0 z0 * Δ x1 y0 z1 * Δ x1 y1 z0 * Δ x1 y1 z1| ≤ 1 := by
          have := abs_prod8_le_one (by norm_num : |(1 : ℝ)| ≤ 1)
            (hΔ_bdd x0 y0 z1) (hΔ_bdd x0 y1 z0) (hΔ_bdd x0 y1 z1)
            (hΔ_bdd x1 y0 z0) (hΔ_bdd x1 y0 z1) (hΔ_bdd x1 y1 z0) (hΔ_bdd x1 y1 z1)
          simpa using this
        have hle := le_abs_self (Δ x0 y0 z0 * (Δ x0 y0 z1 * Δ x0 y1 z0 * Δ x0 y1 z1 *
            Δ x1 y0 z0 * Δ x1 y0 z1 * Δ x1 y1 z0 * Δ x1 y1 z1))
        rw [abs_mul] at hle
        have hring : Δ x0 y0 z0 * Δ x0 y0 z1 * Δ x0 y1 z0 * Δ x0 y1 z1 *
            Δ x1 y0 z0 * Δ x1 y0 z1 * Δ x1 y1 z0 * Δ x1 y1 z1 =
            Δ x0 y0 z0 * (Δ x0 y0 z1 * Δ x0 y1 z0 * Δ x0 y1 z1 *
            Δ x1 y0 z0 * Δ x1 y0 z1 * Δ x1 y1 z0 * Δ x1 y1 z1) := by ring
        rw [hring]
        nlinarith [abs_nonneg (Δ x0 y0 z0)]
  have hsq1 := pow_le_pow_left₀ (octSum_nonneg Δ U V W) hle1 2
  have hcs := cs_sum3 U V W (fun x0 y0 z0 => |Δ x0 y0 z0|)
    (fun x0 y0 z0 => if P12 x0 y0 && P13 x0 z0 && P23 y0 z0
      then octExt P12 P13 P23 U V W x0 y0 z0 else 0)
  have hΔsq : (∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, |Δ x0 y0 z0| ^ 2) =
      refinedTriadEnergy H P12 P13 P23 U V W A B C -
        triCount P12 P13 P23 U V W * (triDens H P12 P13 P23 U V W) ^ 2 := by
    rw [← sum_tri_condExp_diff_sq_base H P12 P13 P23 U V W A B C]
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun y0 _ =>
      Finset.sum_congr rfl fun z0 _ => ?_
    rw [sq_abs]
    simp only [Δ]
    split_ifs <;> simp
  have hEsq : (∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W,
      (if P12 x0 y0 && P13 x0 z0 && P23 y0 z0
       then octExt P12 P13 P23 U V W x0 y0 z0 else 0) ^ 2) =
      octExtSqSum P12 P13 P23 U V W := by
    unfold octExtSqSum
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun y0 _ =>
      Finset.sum_congr rfl fun z0 _ => ?_
    split_ifs <;> simp
  rw [hΔsq, hEsq] at hcs
  exact hsq1.trans hcs

private lemma bool_and3_false_of_outer (a b c : Bool) (h : (a && c) = false) :
    (a && b && c) = false := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma isOct_false_of_tri1_false
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (x0 x1 : α) (y0 y1 : β) (z0 z1 : γ)
    (hP : (P12 x1 y1 && P13 x1 z1 && P23 y1 z1) = false) :
    isOct P12 P13 P23 x0 x1 y0 y1 z0 z1 = false := by
  unfold isOct
  cases h1 : P12 x1 y1
  · simp
  · cases h2 : P13 x1 z1
    · simp
    · cases h3 : P23 y1 z1
      · simp
      · simp [h1, h2, h3] at hP

private lemma isOct_iff_tri_S
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (x0 x1 : α) (y0 y1 : β) (z0 z1 : γ) :
    isOct P12 P13 P23 x0 x1 y0 y1 z0 z1 = true ↔
      (P12 x0 y0 && P13 x0 z0 && P23 y0 z0) = true ∧
      (P12 x1 y1 && P13 x1 z1 && P23 y1 z1) = true ∧
      (P13 x0 z1 && P23 y0 z1) = true ∧
      (P12 x0 y1 && P23 y1 z0) = true ∧
      (P12 x1 y0 && P13 x1 z0) = true := by
  simp only [isOct, Bool.and_eq_true]
  tauto

private lemma oct_energy_single_step {r : ℕ}
    (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ)
    (A : Fin r → α → β → Bool) (B : Fin r → α → γ → Bool) (C : Fin r → β → γ → Bool)
    (hOct_pos : 0 < octCount P12 P13 P23 U V W)
    (hTri_pos : 0 < triCount P12 P13 P23 U V W)
    (hoct_h_pos : 0 < octSum (residual H P12 P13 P23 U V W A B C) U V W) :
    ∃ (A1 A2 : α → β → Bool) (B1 B2 : α → γ → Bool) (C1 C2 : β → γ → Bool),
      refinedTriadEnergy H P12 P13 P23 U V W (extend2 A A1 A2) (extend2 B B1 B2) (extend2 C C1 C2) -
        refinedTriadEnergy H P12 P13 P23 U V W A B C ≥
      (octSum (residual H P12 P13 P23 U V W A B C) U V W) ^ 2 /
        (octCount P12 P13 P23 U V W * triCount P12 P13 P23 U V W) := by
  classical
  let h := residual H P12 P13 P23 U V W A B C
  have hh_supp : ∀ x y z, (P12 x y && P13 x z && P23 y z) = false → h x y z = 0 := by
    intro x y z hP; simp only [h, residual, hP, ite_bool_false]
  have hh_bdd : ∀ x y z, |h x y z| ≤ 1 := by
    intro x y z
    simp only [h, residual]
    cases hP : P12 x y && P13 x z && P23 y z
    · simp
    · simp only [ite_true, condExp, hP]
      have h1_0 := triDens_nonneg H (subRel P12 A (sig A x y))
        (subRel P13 B (sig B x z)) (subRel P23 C (sig C y z)) U V W
      have h1_1 := triDens_le_one H (subRel P12 A (sig A x y))
        (subRel P13 B (sig B x z)) (subRel P23 C (sig C y z)) U V W
      have hH : (if H x y z = true then (1 : ℝ) else 0) = 0 ∨
          (if H x y z = true then (1 : ℝ) else 0) = 1 := by
        cases H x y z <;> simp
      rcases hH with hH | hH <;> rw [hH, abs_le] <;> constructor <;> linarith
  -- Define K(x1, y1, z1) and I(x1, y1, z1)
  let K : α → β → γ → ℝ := fun x1 y1 z1 =>
    ∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W,
      if isOct P12 P13 P23 x0 x1 y0 y1 z0 z1 then (1 : ℝ) else 0
  let I : α → β → γ → ℝ := fun x1 y1 z1 =>
    ∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W,
      h x0 y0 z0 * h x0 y0 z1 * h x0 y1 z0 * h x0 y1 z1 *
      h x1 y0 z0 * h x1 y0 z1 * h x1 y1 z0 * h x1 y1 z1
  have hK_nn : ∀ x1 y1 z1, 0 ≤ K x1 y1 z1 := fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hK_sum : ∑ x1 ∈ U, ∑ y1 ∈ V, ∑ z1 ∈ W, K x1 y1 z1 = octCount P12 P13 P23 U V W := by
    unfold octCount
    simp only [K]
    -- Reorder (x0, x1, y0, y1, z0, z1) to (x1, y1, z1, x0, y0, z0)
    have hreord : ∀ F : α → α → β → β → γ → γ → ℝ,
        (∑ x1 ∈ U, ∑ y1 ∈ V, ∑ z1 ∈ W, ∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, F x0 x1 y0 y1 z0 z1) =
        ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W, F x0 x1 y0 y1 z0 z1 := by
      intro F
      have h1 : ∀ x1 ∈ U,
          (∑ y1 ∈ V, ∑ z1 ∈ W, ∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, F x0 x1 y0 y1 z0 z1) =
          ∑ x0 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W, F x0 x1 y0 y1 z0 z1 := by
        intro x1 _
        rw [← sum_swap_1_2 U V W (fun x0 y1 z1 => ∑ y0 ∈ V, ∑ z0 ∈ W, F x0 x1 y0 y1 z0 z1)]
        refine Finset.sum_congr rfl fun x0 _ => ?_
        have h2 : ∀ y1 ∈ V, (∑ z1 ∈ W, ∑ y0 ∈ V, ∑ z0 ∈ W, F x0 x1 y0 y1 z0 z1) =
            ∑ y0 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W, F x0 x1 y0 y1 z0 z1 := by
          intro y1 _
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y0 _ => Finset.sum_comm
        rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact hreord _
  have hI_sum : ∑ x1 ∈ U, ∑ y1 ∈ V, ∑ z1 ∈ W, I x1 y1 z1 = octSum h U V W := by
    unfold octSum
    simp only [I]
    have hreord : ∀ F : α → α → β → β → γ → γ → ℝ,
        (∑ x1 ∈ U, ∑ y1 ∈ V, ∑ z1 ∈ W, ∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, F x0 x1 y0 y1 z0 z1) =
        ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W, F x0 x1 y0 y1 z0 z1 := by
      intro F
      have h1 : ∀ x1 ∈ U,
          (∑ y1 ∈ V, ∑ z1 ∈ W, ∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, F x0 x1 y0 y1 z0 z1) =
          ∑ x0 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W, F x0 x1 y0 y1 z0 z1 := by
        intro x1 _
        rw [← sum_swap_1_2 U V W (fun x0 y1 z1 => ∑ y0 ∈ V, ∑ z0 ∈ W, F x0 x1 y0 y1 z0 z1)]
        refine Finset.sum_congr rfl fun x0 _ => ?_
        have h2 : ∀ y1 ∈ V, (∑ z1 ∈ W, ∑ y0 ∈ V, ∑ z0 ∈ W, F x0 x1 y0 y1 z0 z1) =
            ∑ y0 ∈ V, ∑ z0 ∈ W, ∑ z1 ∈ W, F x0 x1 y0 y1 z0 z1 := by
          intro y1 _
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y0 _ => Finset.sum_comm
        rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact hreord _
  have hI_zero_of_K : ∀ x1 y1 z1, K x1 y1 z1 = 0 → I x1 y1 z1 = 0 := by
    intro x1 y1 z1 hK0
    have hnn1 : ∀ x0 ∈ U, 0 ≤ ∑ y0 ∈ V, ∑ z0 ∈ W,
        if isOct P12 P13 P23 x0 x1 y0 y1 z0 z1 then (1 : ℝ) else 0 := fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    refine Finset.sum_eq_zero fun x0 hx0 => ?_
    have hx := (Finset.sum_eq_zero_iff_of_nonneg hnn1).mp hK0 x0 hx0
    have hnn2 : ∀ y0 ∈ V, 0 ≤ ∑ z0 ∈ W,
        if isOct P12 P13 P23 x0 x1 y0 y1 z0 z1 then (1 : ℝ) else 0 := fun _ _ =>
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    refine Finset.sum_eq_zero fun y0 hy0 => ?_
    have hy := (Finset.sum_eq_zero_iff_of_nonneg hnn2).mp hx y0 hy0
    have hnn3 : ∀ z0 ∈ W, 0 ≤ (if isOct P12 P13 P23 x0 x1 y0 y1 z0 z1 then (1 : ℝ) else 0) :=
      fun _ _ => by split_ifs <;> norm_num
    refine Finset.sum_eq_zero fun z0 hz0 => ?_
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn3).mp hy z0 hz0
    cases hO : isOct P12 P13 P23 x0 x1 y0 y1 z0 z1
    · exact oct_prod_zero_of_not_isOct h P12 P13 P23 hh_supp x0 x1 y0 y1 z0 z1 hO
    · simp [hO] at hz
  have hK_zero_of_not_tri : ∀ x1 y1 z1, (P12 x1 y1 && P13 x1 z1 && P23 y1 z1) = false →
      K x1 y1 z1 = 0 := by
    intro x1 y1 z1 hP
    refine Finset.sum_eq_zero fun x0 _ => Finset.sum_eq_zero fun y0 _ =>
      Finset.sum_eq_zero fun z0 _ => ?_
    simp only [isOct_false_of_tri1_false P12 P13 P23 x0 x1 y0 y1 z0 z1 hP, ite_bool_false]
  -- CS over (x1, y1, z1) to get ∑ I^2 / K ≥ (octSum h)^2 / octCount
  let Q : α → β → γ → ℝ := fun x1 y1 z1 =>
    if K x1 y1 z1 = 0 then 0 else I x1 y1 z1 ^ 2 / K x1 y1 z1
  have hCS_Q : (octSum h U V W) ^ 2 ≤
      octCount P12 P13 P23 U V W * ∑ x1 ∈ U, ∑ y1 ∈ V, ∑ z1 ∈ W, Q x1 y1 z1 := by
    rw [← hI_sum, ← hK_sum]
    have hcs := cs_sum3 U V W
      (fun x1 y1 z1 => Real.sqrt (K x1 y1 z1))
      (fun x1 y1 z1 => if K x1 y1 z1 = 0 then 0 else I x1 y1 z1 / Real.sqrt (K x1 y1 z1))
    have hL : (∑ x1 ∈ U, ∑ y1 ∈ V, ∑ z1 ∈ W,
        Real.sqrt (K x1 y1 z1) *
          (if K x1 y1 z1 = 0 then 0 else I x1 y1 z1 / Real.sqrt (K x1 y1 z1))) =
        ∑ x1 ∈ U, ∑ y1 ∈ V, ∑ z1 ∈ W, I x1 y1 z1 := by
      refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun y1 _ =>
        Finset.sum_congr rfl fun z1 _ => ?_
      by_cases hK0 : K x1 y1 z1 = 0
      · rw [if_pos hK0, mul_zero, hI_zero_of_K x1 y1 z1 hK0]
      · rw [if_neg hK0]
        have hpos : 0 < K x1 y1 z1 := lt_of_le_of_ne (hK_nn x1 y1 z1) (Ne.symm hK0)
        have hsqne : Real.sqrt (K x1 y1 z1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        exact mul_div_cancel₀ _ hsqne
    have hR1 : (∑ x1 ∈ U, ∑ y1 ∈ V, ∑ z1 ∈ W, Real.sqrt (K x1 y1 z1) ^ 2) =
        ∑ x1 ∈ U, ∑ y1 ∈ V, ∑ z1 ∈ W, K x1 y1 z1 :=
      Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun y1 _ =>
        Finset.sum_congr rfl fun z1 _ => Real.sq_sqrt (hK_nn x1 y1 z1)
    have hR2 : (∑ x1 ∈ U, ∑ y1 ∈ V, ∑ z1 ∈ W,
        (if K x1 y1 z1 = 0 then 0 else I x1 y1 z1 / Real.sqrt (K x1 y1 z1)) ^ 2) =
        ∑ x1 ∈ U, ∑ y1 ∈ V, ∑ z1 ∈ W, Q x1 y1 z1 := by
      refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun y1 _ =>
        Finset.sum_congr rfl fun z1 _ => ?_
      simp only [Q]
      by_cases hK0 : K x1 y1 z1 = 0
      · simp [hK0]
      · rw [if_neg hK0, if_neg hK0, div_pow, Real.sq_sqrt (hK_nn x1 y1 z1)]
    rw [hL, hR1, hR2] at hcs
    exact hcs
  -- Average Q over the triCount triangles (x1, y1, z1)
  let c_target : ℝ := (octSum h U V W) ^ 2 /
    (octCount P12 P13 P23 U V W * triCount P12 P13 P23 U V W)
  have hc_pos : 0 < c_target := div_pos (sq_pos_of_pos hoct_h_pos) (mul_pos hOct_pos hTri_pos)
  have havg_sum :
      c_target * (∑ p ∈ (U ×ˢ V) ×ˢ W,
        if P12 p.1.1 p.1.2 && P13 p.1.1 p.2 && P23 p.1.2 p.2 then (1 : ℝ) else 0) ≤
      ∑ p ∈ (U ×ˢ V) ×ˢ W,
        (if P12 p.1.1 p.1.2 && P13 p.1.1 p.2 && P23 p.1.2 p.2 then (1 : ℝ) else 0) *
          Q p.1.1 p.1.2 p.2 := by
    have hW_eq : (∑ p ∈ (U ×ˢ V) ×ˢ W,
        if P12 p.1.1 p.1.2 && P13 p.1.1 p.2 && P23 p.1.2 p.2 then (1 : ℝ) else 0) =
        triCount P12 P13 P23 U V W := by
      simp only [Finset.sum_product]; rfl
    have hQ_eq : (∑ p ∈ (U ×ˢ V) ×ˢ W,
        (if P12 p.1.1 p.1.2 && P13 p.1.1 p.2 && P23 p.1.2 p.2 then (1 : ℝ) else 0) *
          Q p.1.1 p.1.2 p.2) =
        ∑ x1 ∈ U, ∑ y1 ∈ V, ∑ z1 ∈ W, Q x1 y1 z1 := by
      simp only [Finset.sum_product]
      refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun y1 _ =>
        Finset.sum_congr rfl fun z1 _ => ?_
      cases hP : P12 x1 y1 && P13 x1 z1 && P23 y1 z1
      · simp [Q, hK_zero_of_not_tri x1 y1 z1 hP]
      · simp
    rw [hW_eq, hQ_eq]
    have hdiv : (octSum h U V W) ^ 2 / octCount P12 P13 P23 U V W ≤
        ∑ x1 ∈ U, ∑ y1 ∈ V, ∑ z1 ∈ W, Q x1 y1 z1 :=
      (div_le_iff₀ hOct_pos).mpr (by linarith [hCS_Q])
    have hc_mul : c_target * triCount P12 P13 P23 U V W =
        (octSum h U V W) ^ 2 / octCount P12 P13 P23 U V W := by
      simp only [c_target]
      field_simp [hOct_pos.ne', hTri_pos.ne']
    linarith
  have hW_pos : 0 < ∑ p ∈ (U ×ˢ V) ×ˢ W,
      if P12 p.1.1 p.1.2 && P13 p.1.1 p.2 && P23 p.1.2 p.2 then (1 : ℝ) else 0 := by
    simp only [Finset.sum_product]; exact hTri_pos
  obtain ⟨⟨⟨x1, y1⟩, z1⟩, hp_mem, hw_pos, hQ_ge⟩ :=
    exists_ge_of_sum_ge ((U ×ˢ V) ×ˢ W)
      (fun p => Q p.1.1 p.1.2 p.2)
      (fun p => if P12 p.1.1 p.1.2 && P13 p.1.1 p.2 && P23 p.1.2 p.2 then (1 : ℝ) else 0)
      c_target (fun _ _ => by split_ifs <;> norm_num) hW_pos havg_sum
  have htri1 : (P12 x1 y1 && P13 x1 z1 && P23 y1 z1) = true := by
    cases hP : P12 x1 y1 && P13 x1 z1 && P23 y1 z1
    · simp [hP] at hw_pos
    · rfl
  have hK1_pos : 0 < K x1 y1 z1 := by
    by_contra hle
    have hK0 : K x1 y1 z1 = 0 := le_antisymm (not_lt.mp hle) (hK_nn x1 y1 z1)
    have hQ0 : Q x1 y1 z1 = 0 := by simp [Q, hK0]
    linarith
  have hI1_sq_div : c_target ≤ I x1 y1 z1 ^ 2 / K x1 y1 z1 := by
    have hQ_val : Q x1 y1 z1 = I x1 y1 z1 ^ 2 / K x1 y1 z1 := by
      simp [Q, hK1_pos.ne']
    linarith
  -- Construct the 2 cuts per pair: support cuts S12, S13, S23 and sign cuts A_sign, B_sign, C_sign
  let S12 : α → β → Bool := fun x0 y0 => P13 x0 z1 && P23 y0 z1
  let S13 : α → γ → Bool := fun x0 z0 => P12 x0 y1 && P23 y1 z0
  let S23 : β → γ → Bool := fun y0 z0 => P12 x1 y0 && P13 x1 z0
  let u12 : α → β → ℝ := fun x0 y0 => if S12 x0 y0 then h x0 y0 z1 * h x0 y1 z1 else 0
  let u13 : α → γ → ℝ := fun x0 z0 => if S13 x0 z0 then h x0 y1 z0 * h x1 y1 z0 else 0
  let u23 : β → γ → ℝ := fun y0 z0 => if S23 y0 z0 then h x1 y0 z0 * h x1 y0 z1 else 0
  have hu12_bdd : ∀ x0 y0, |u12 x0 y0| ≤ if S12 x0 y0 then (1 : ℝ) else 0 := by
    intro x0 y0
    simp only [u12]
    split_ifs
    · rw [abs_mul]
      have h1 := hh_bdd x0 y0 z1
      have h2 := hh_bdd x0 y1 z1
      nlinarith [abs_nonneg (h x0 y0 z1), abs_nonneg (h x0 y1 z1)]
    · simp
  have hu13_bdd : ∀ x0 z0, |u13 x0 z0| ≤ if S13 x0 z0 then (1 : ℝ) else 0 := by
    intro x0 z0
    simp only [u13]
    split_ifs
    · rw [abs_mul]
      have h1 := hh_bdd x0 y1 z0
      have h2 := hh_bdd x1 y1 z0
      nlinarith [abs_nonneg (h x0 y1 z0), abs_nonneg (h x1 y1 z0)]
    · simp
  have hu23_bdd : ∀ y0 z0, |u23 y0 z0| ≤ if S23 y0 z0 then (1 : ℝ) else 0 := by
    intro y0 z0
    simp only [u23]
    split_ifs
    · rw [abs_mul]
      have h1 := hh_bdd x1 y0 z0
      have h2 := hh_bdd x1 y0 z1
      nlinarith [abs_nonneg (h x1 y0 z0), abs_nonneg (h x1 y0 z1)]
    · simp
  have hI_le_u : |I x1 y1 z1| ≤
      |∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, h x0 y0 z0 * u12 x0 y0 * u13 x0 z0 * u23 y0 z0| := by
    have hI_eq : I x1 y1 z1 =
        h x1 y1 z1 * ∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W,
          h x0 y0 z0 * u12 x0 y0 * u13 x0 z0 * u23 y0 z0 := by
      simp only [I, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun y0 _ =>
        Finset.sum_congr rfl fun z0 _ => ?_
      simp only [u12, u13, u23]
      by_cases h12 : S12 x0 y0 = true
      · rw [if_pos h12]
        by_cases h13 : S13 x0 z0 = true
        · rw [if_pos h13]
          by_cases h23 : S23 y0 z0 = true
          · rw [if_pos h23]; ring
          · rw [if_neg h23]
            have hf23 : (P12 x1 y0 && P13 x1 z0) = false := Bool.eq_false_iff.mpr h23
            have hz : h x1 y0 z0 = 0 := hh_supp x1 y0 z0 (by rw [hf23, Bool.false_and])
            simp [hz]
        · rw [if_neg h13]
          have hf13 : (P12 x0 y1 && P23 y1 z0) = false := Bool.eq_false_iff.mpr h13
          have hz : h x0 y1 z0 = 0 := hh_supp x0 y1 z0 (bool_and3_false_of_outer _ _ _ hf13)
          simp [hz]
      · rw [if_neg h12]
        have hf12 : (P13 x0 z1 && P23 y0 z1) = false := Bool.eq_false_iff.mpr h12
        have hz : h x0 y0 z1 = 0 := hh_supp x0 y0 z1 (by rw [Bool.and_assoc, hf12, Bool.and_false])
        simp [hz]
    rw [hI_eq, abs_mul]
    have hb := hh_bdd x1 y1 z1
    nlinarith [abs_nonneg (∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W,
      h x0 y0 z0 * u12 x0 y0 * u13 x0 z0 * u23 y0 z0)]
  -- Greedy sign choices for A_sign, B_sign, C_sign
  let w12 : α → β → ℝ := fun x0 y0 => ∑ z0 ∈ W, h x0 y0 z0 * u13 x0 z0 * u23 y0 z0
  let A_sign : α → β → Bool := fun x0 y0 => decide (0 ≤ w12 x0 y0)
  let a12 : α → β → ℝ := fun x0 y0 =>
    if S12 x0 y0 then (if A_sign x0 y0 then (1 : ℝ) else -1) else 0
  let w13 : α → γ → ℝ := fun x0 z0 => ∑ y0 ∈ V, h x0 y0 z0 * a12 x0 y0 * u23 y0 z0
  let B_sign : α → γ → Bool := fun x0 z0 => decide (0 ≤ w13 x0 z0)
  let b13 : α → γ → ℝ := fun x0 z0 =>
    if S13 x0 z0 then (if B_sign x0 z0 then (1 : ℝ) else -1) else 0
  let w23 : β → γ → ℝ := fun y0 z0 => ∑ x0 ∈ U, h x0 y0 z0 * a12 x0 y0 * b13 x0 z0
  let C_sign : β → γ → Bool := fun y0 z0 => decide (0 ≤ w23 y0 z0)
  let c23 : β → γ → ℝ := fun y0 z0 =>
    if S23 y0 z0 then (if C_sign y0 z0 then (1 : ℝ) else -1) else 0
  -- Step 1: replace u12 by a12
  have hs1 : |∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, h x0 y0 z0 * u12 x0 y0 * u13 x0 z0 * u23 y0 z0| ≤
      ∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, h x0 y0 z0 * a12 x0 y0 * u13 x0 z0 * u23 y0 z0 := by
    have hL : (∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, h x0 y0 z0 * u12 x0 y0 * u13 x0 z0 * u23 y0 z0) =
        ∑ p ∈ U ×ˢ V, w12 p.1 p.2 * u12 p.1 p.2 := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun y0 _ => ?_
      simp only [w12, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z0 _ => by ring
    have hR : (∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, h x0 y0 z0 * a12 x0 y0 * u13 x0 z0 * u23 y0 z0) =
        ∑ p ∈ U ×ˢ V, w12 p.1 p.2 * a12 p.1 p.2 := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun y0 _ => ?_
      simp only [w12, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z0 _ => by ring
    rw [hL, hR]
    exact sign_step_bound (U ×ˢ V) (fun p => w12 p.1 p.2) (fun p => u12 p.1 p.2)
      (fun p => S12 p.1 p.2) (fun p _ => hu12_bdd p.1 p.2)
  -- Step 2: replace u13 by b13
  have hs2 : |∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, h x0 y0 z0 * a12 x0 y0 * u13 x0 z0 * u23 y0 z0| ≤
      ∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, h x0 y0 z0 * a12 x0 y0 * b13 x0 z0 * u23 y0 z0 := by
    have hL : (∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, h x0 y0 z0 * a12 x0 y0 * u13 x0 z0 * u23 y0 z0) =
        ∑ p ∈ U ×ˢ W, w13 p.1 p.2 * u13 p.1 p.2 := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun x0 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z0 _ => ?_
      simp only [w13, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y0 _ => by ring
    have hR : (∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, h x0 y0 z0 * a12 x0 y0 * b13 x0 z0 * u23 y0 z0) =
        ∑ p ∈ U ×ˢ W, w13 p.1 p.2 * b13 p.1 p.2 := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun x0 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z0 _ => ?_
      simp only [w13, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y0 _ => by ring
    rw [hL, hR]
    exact sign_step_bound (U ×ˢ W) (fun p => w13 p.1 p.2) (fun p => u13 p.1 p.2)
      (fun p => S13 p.1 p.2) (fun p _ => hu13_bdd p.1 p.2)
  -- Step 3: replace u23 by c23
  have hs3 : |∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, h x0 y0 z0 * a12 x0 y0 * b13 x0 z0 * u23 y0 z0| ≤
      ∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, h x0 y0 z0 * a12 x0 y0 * b13 x0 z0 * c23 y0 z0 := by
    have hL : (∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, h x0 y0 z0 * a12 x0 y0 * b13 x0 z0 * u23 y0 z0) =
        ∑ p ∈ V ×ˢ W, w23 p.1 p.2 * u23 p.1 p.2 := by
      rw [Finset.sum_product, sum_swap_1_2]
      refine Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun z0 _ => ?_
      simp only [w23, Finset.sum_mul]
    have hR : (∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, h x0 y0 z0 * a12 x0 y0 * b13 x0 z0 * c23 y0 z0) =
        ∑ p ∈ V ×ˢ W, w23 p.1 p.2 * c23 p.1 p.2 := by
      rw [Finset.sum_product, sum_swap_1_2]
      refine Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun z0 _ => ?_
      simp only [w23, Finset.sum_mul]
    rw [hL, hR]
    exact sign_step_bound (V ×ˢ W) (fun p => w23 p.1 p.2) (fun p => u23 p.1 p.2)
      (fun p => S23 p.1 p.2) (fun p _ => hu23_bdd p.1 p.2)
  let Φ : α → β → γ → ℝ := fun x0 y0 z0 => a12 x0 y0 * b13 x0 z0 * c23 y0 z0
  have hI_le_Phi : |I x1 y1 z1| ≤ ∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, h x0 y0 z0 * Φ x0 y0 z0 := by
    have h1 := hI_le_u.trans hs1
    have h2 : ∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, h x0 y0 z0 * a12 x0 y0 * u13 x0 z0 * u23 y0 z0 ≤
        ∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, h x0 y0 z0 * a12 x0 y0 * b13 x0 z0 * u23 y0 z0 :=
      (le_abs_self _).trans hs2
    have h3 : ∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, h x0 y0 z0 * a12 x0 y0 * b13 x0 z0 * u23 y0 z0 ≤
        ∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, h x0 y0 z0 * a12 x0 y0 * b13 x0 z0 * c23 y0 z0 :=
      (le_abs_self _).trans hs3
    have h4 : (∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, h x0 y0 z0 * a12 x0 y0 * b13 x0 z0 * c23 y0 z0) =
        ∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, h x0 y0 z0 * Φ x0 y0 z0 := by
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by simp only [Φ]; ring
    linarith
  -- Extend (A, B, C) by (S12, A_sign), (S13, B_sign), (S23, C_sign)
  refine ⟨S12, A_sign, S13, B_sign, S23, C_sign, ?_⟩
  let A' := extend2 A S12 A_sign
  let B' := extend2 B S13 B_sign
  let C' := extend2 C S23 C_sign
  let g := condExp H P12 P13 P23 U V W A B C
  let g' := condExp H P12 P13 P23 U V W A' B' C'
  -- Φ is constant on every cell of (A', B', C'), so residual' is orthogonal to Φ
  let φ_cell : (Fin (r + 2) → Bool) → (Fin (r + 2) → Bool) → (Fin (r + 2) → Bool) → ℝ :=
    fun s12 s13 s23 =>
      (if s12 ⟨r, by omega⟩ then (if s12 ⟨r + 1, by omega⟩ then (1 : ℝ) else -1) else 0) *
      (if s13 ⟨r, by omega⟩ then (if s13 ⟨r + 1, by omega⟩ then (1 : ℝ) else -1) else 0) *
      (if s23 ⟨r, by omega⟩ then (if s23 ⟨r + 1, by omega⟩ then (1 : ℝ) else -1) else 0)
  have hPhi_eq : ∀ x0 y0 z0, Φ x0 y0 z0 = φ_cell (sig A' x0 y0) (sig B' x0 z0) (sig C' y0 z0) := by
    intro x0 y0 z0
    simp only [Φ, φ_cell, a12, b13, c23, A', B', C', sig_extend2_r, sig_extend2_r1]
  have horth_Phi : (∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W,
      if P12 x0 y0 && P13 x0 z0 && P23 y0 z0
      then residual H P12 P13 P23 U V W A' B' C' x0 y0 z0 * Φ x0 y0 z0 else 0) = 0 := by
    trans (∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W,
      if P12 x0 y0 && P13 x0 z0 && P23 y0 z0
      then residual H P12 P13 P23 U V W A' B' C' x0 y0 z0 *
        φ_cell (sig A' x0 y0) (sig B' x0 z0) (sig C' y0 z0)
      else 0)
    · refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun y0 _ =>
        Finset.sum_congr rfl fun z0 _ => by rw [hPhi_eq]
    · exact sum_tri_residual_mul_const H P12 P13 P23 U V W A' B' C' φ_cell
  have hdiff_Phi :
      (∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, h x0 y0 z0 * Φ x0 y0 z0) =
      ∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W,
        (if P12 x0 y0 && P13 x0 z0 && P23 y0 z0 then g' x0 y0 z0 - g x0 y0 z0 else 0) *
        (if P12 x0 y0 && P13 x0 z0 && P23 y0 z0 then Φ x0 y0 z0 else 0) := by
    have h1 : (∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, h x0 y0 z0 * Φ x0 y0 z0) -
        (∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W,
          if P12 x0 y0 && P13 x0 z0 && P23 y0 z0
          then residual H P12 P13 P23 U V W A' B' C' x0 y0 z0 * Φ x0 y0 z0 else 0) =
        ∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W,
          (if P12 x0 y0 && P13 x0 z0 && P23 y0 z0 then g' x0 y0 z0 - g x0 y0 z0 else 0) *
          (if P12 x0 y0 && P13 x0 z0 && P23 y0 z0 then Φ x0 y0 z0 else 0) := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun y0 _ =>
        Finset.sum_congr rfl fun z0 _ => ?_
      cases hP : P12 x0 y0 && P13 x0 z0 && P23 y0 z0
      · simp [h, residual, hP]
      · simp only [ite_true, h, residual, hP]
        change ((if H x0 y0 z0 then (1 : ℝ) else 0) - g x0 y0 z0) * Φ x0 y0 z0 -
          ((if H x0 y0 z0 then (1 : ℝ) else 0) - g' x0 y0 z0) * Φ x0 y0 z0 =
          (g' x0 y0 z0 - g x0 y0 z0) * Φ x0 y0 z0
        ring
    linarith [horth_Phi, h1]
  -- Apply CS to |I x1 y1 z1| ≤ ∑ (g' - g) * Φ
  have hPhi_sq : (∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W,
      (if P12 x0 y0 && P13 x0 z0 && P23 y0 z0 then Φ x0 y0 z0 else 0) ^ 2) = K x1 y1 z1 := by
    simp only [K]
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun y0 _ =>
      Finset.sum_congr rfl fun z0 _ => ?_
    simp only [Φ, a12, b13, c23, S12, S13, S23]
    by_cases hO : isOct P12 P13 P23 x0 x1 y0 y1 z0 z1 = true
    · obtain ⟨h0, _, hs12, hs13, hs23⟩ :=
        (isOct_iff_tri_S P12 P13 P23 x0 x1 y0 y1 z0 z1).mp hO
      rw [if_pos hO, if_pos h0, if_pos hs12, if_pos hs13, if_pos hs23]
      simp only [mul_pow, sign_sq_eq_one, mul_one]
    · rw [if_neg hO]
      have hnot : ¬ ((P12 x0 y0 && P13 x0 z0 && P23 y0 z0) = true ∧
          (P13 x0 z1 && P23 y0 z1) = true ∧
          (P12 x0 y1 && P23 y1 z0) = true ∧
          (P12 x1 y0 && P13 x1 z0) = true) := by
        intro ⟨h0, hs12, hs13, hs23⟩
        exact hO ((isOct_iff_tri_S P12 P13 P23 x0 x1 y0 y1 z0 z1).mpr
          ⟨h0, htri1, hs12, hs13, hs23⟩)
      by_cases h0 : (P12 x0 y0 && P13 x0 z0 && P23 y0 z0) = true
      · rw [if_pos h0]
        by_cases hs12 : (P13 x0 z1 && P23 y0 z1) = true
        · by_cases hs13 : (P12 x0 y1 && P23 y1 z0) = true
          · have hs23 : ¬ (P12 x1 y0 && P13 x1 z0) = true :=
              fun h => hnot ⟨h0, hs12, hs13, h⟩
            rw [if_neg hs23]; ring
          · rw [if_neg hs13]; ring
        · rw [if_neg hs12]; ring
      · rw [if_neg h0]; ring
  have hg_sq : (∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W,
      (if P12 x0 y0 && P13 x0 z0 && P23 y0 z0 then g' x0 y0 z0 - g x0 y0 z0 else 0) ^ 2) =
      refinedTriadEnergy H P12 P13 P23 U V W A' B' C' -
        refinedTriadEnergy H P12 P13 P23 U V W A B C := by
    rw [← sum_tri_condExp_diff_sq_extend2 H P12 P13 P23 U V W A B C S12 A_sign S13 B_sign S23 C_sign]
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun y0 _ =>
      Finset.sum_congr rfl fun z0 _ => by split_ifs <;> ring
  have hcs_final := cs_sum3 U V W
    (fun x0 y0 z0 => if P12 x0 y0 && P13 x0 z0 && P23 y0 z0 then g' x0 y0 z0 - g x0 y0 z0 else 0)
    (fun x0 y0 z0 => if P12 x0 y0 && P13 x0 z0 && P23 y0 z0 then Φ x0 y0 z0 else 0)
  rw [← hdiff_Phi, hg_sq, hPhi_sq] at hcs_final
  have hI_sq_le : I x1 y1 z1 ^ 2 ≤
      (refinedTriadEnergy H P12 P13 P23 U V W A' B' C' -
        refinedTriadEnergy H P12 P13 P23 U V W A B C) * K x1 y1 z1 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hI_le_Phi 2
    rw [sq_abs] at hsq
    exact hsq.trans hcs_final
  have hdiv_ge : I x1 y1 z1 ^ 2 / K x1 y1 z1 ≤
      refinedTriadEnergy H P12 P13 P23 U V W A' B' C' -
        refinedTriadEnergy H P12 P13 P23 U V W A B C :=
    (div_le_iff₀ hK1_pos).mpr hI_sq_le
  exact hI1_sq_div.trans hdiv_ge

theorem oct_energy_increment
    (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ)
    (ε d_min : ℝ) (hε : 0 < ε) (hd_min : 0 < d_min)
    (hd12 : d_min ≤ bipDens P12 U V)
    (hd13 : d_min ≤ bipDens P13 U W)
    (hd23 : d_min ≤ bipDens P23 V W)
    (hTri : triCount P12 P13 P23 U V W ≤
      2 * (bipDens P12 U V * bipDens P13 U W * bipDens P23 V W) *
        (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ))
    (hOct : octCount P12 P13 P23 U V W ≤
      2 * (bipDens P12 U V * bipDens P13 U W * bipDens P23 V W) ^ 4 *
        (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2)
    (hExtSq : octExtSqSum P12 P13 P23 U V W ≤
      2 * (bipDens P12 U V * bipDens P13 U W * bipDens P23 V W) ^ 7 *
        (U.card : ℝ) ^ 3 * (V.card : ℝ) ^ 3 * (W.card : ℝ) ^ 3)
    (hnot : ¬ IsTriadReg H P12 P13 P23 U V W ε) :
    ∃ (r : ℕ) (A : Fin r → α → β → Bool) (B : Fin r → α → γ → Bool) (C : Fin r → β → γ → Bool),
      r ≤ 2 * Nat.ceil ((5 : ℝ) ^ 14 / d_min ^ 6) ∧
      refinedTriadEnergy H P12 P13 P23 U V W A B C ≥
        triCount P12 P13 P23 U V W * (triDens H P12 P13 P23 U V W) ^ 2 +
          (ε ^ 16 / 200) * triCount P12 P13 P23 U V W := by
  let d12 := bipDens P12 U V
  let d13 := bipDens P13 U W
  let d23 := bipDens P23 V W
  let p0 := triDens H P12 P13 P23 U V W
  let T := triCount P12 P13 P23 U V W
  let f0 := triadDev H P12 P13 P23 p0
  let Q0 : ℝ := (d12 * d13 * d23) ^ 4 * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2
  have hd12_nn : 0 ≤ d12 := hd_min.le.trans hd12
  have hd13_nn : 0 ≤ d13 := hd_min.le.trans hd13
  have hd23_nn : 0 ≤ d23 := hd_min.le.trans hd23
  have hTri' : T ≤ 2 * (d12 * d13 * d23) * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) := hTri
  have hOct' : octCount P12 P13 P23 U V W ≤ 2 * Q0 := by
    have hEq : 2 * (bipDens P12 U V * bipDens P13 U W * bipDens P23 V W) ^ 4 *
        (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 = 2 * Q0 := by
      simp only [Q0, d12, d13, d23]; ring
    linarith [hOct]
  have hExtSq' : octExtSqSum P12 P13 P23 U V W ≤
      2 * (d12 * d13 * d23) ^ 7 * (U.card : ℝ) ^ 3 * (V.card : ℝ) ^ 3 * (W.card : ℝ) ^ 3 := hExtSq
  have hf0_gt : ε ^ 8 * Q0 < octSum f0 U V W := by
    unfold IsTriadReg at hnot
    dsimp only at hnot
    have hgt := not_le.mp hnot
    change ε ^ 8 * (bipDens P12 U V * bipDens P13 U W * bipDens P23 V W) ^ 4 *
      (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 < octSum f0 U V W at hgt
    have hEq : ε ^ 8 * (bipDens P12 U V * bipDens P13 U W * bipDens P23 V W) ^ 4 *
        (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 = ε ^ 8 * Q0 := by
      simp only [Q0, d12, d13, d23]; ring
    linarith [hgt]
  have hQ0_nn : 0 ≤ Q0 := by simp only [Q0]; positivity
  have hf0_pos : 0 < octSum f0 U V W := lt_of_le_of_lt (by positivity) hf0_gt
  have hT_pos : 0 < T := by
    by_contra hle
    have hT0 : T = 0 := le_antisymm (not_lt.mp hle) (triCount_nonneg P12 P13 P23 U V W)
    have hno : ∀ x ∈ U, ∀ y ∈ V, ∀ z ∈ W, (P12 x y && P13 x z && P23 y z) = false := by
      have hnn1 : ∀ x ∈ U, 0 ≤ ∑ y ∈ V, ∑ z ∈ W,
          if P12 x y && P13 x z && P23 y z then (1 : ℝ) else 0 := fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      intro x hx y hy z hz
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn1).mp hT0 x hx
      have hnn2 : ∀ y' ∈ V, 0 ≤ ∑ z' ∈ W,
          if P12 x y' && P13 x z' && P23 y' z' then (1 : ℝ) else 0 := fun _ _ =>
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg hnn2).mp h1 y hy
      have hnn3 : ∀ z' ∈ W, 0 ≤ (if P12 x y && P13 x z' && P23 y z' then (1 : ℝ) else 0) :=
        fun _ _ => by split_ifs <;> norm_num
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg hnn3).mp h2 z hz
      cases hP : P12 x y && P13 x z && P23 y z
      · rfl
      · simp [hP] at h3
    have hoct0 : octSum f0 U V W = 0 := by
      unfold octSum
      refine Finset.sum_eq_zero fun x0 hx0 => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun y0 hy0 => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun z0 hz0 => Finset.sum_eq_zero fun _ _ => ?_
      have h0 : f0 x0 y0 z0 = 0 := by simp [f0, triadDev, hno x0 hx0 y0 hy0 z0 hz0]
      simp [h0]
    linarith
  have hOct_pos : 0 < octCount P12 P13 P23 U V W := by
    by_contra hle
    have hO_nn : 0 ≤ octCount P12 P13 P23 U V W := by
      unfold octCount
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hO0 : octCount P12 P13 P23 U V W = 0 := le_antisymm (not_lt.mp hle) hO_nn
    have hoct0 : octSum f0 U V W = 0 := by
      unfold octSum
      have hzero : ∀ x0 ∈ U, ∀ x1 ∈ U, ∀ y0 ∈ V, ∀ y1 ∈ V, ∀ z0 ∈ W, ∀ z1 ∈ W,
          isOct P12 P13 P23 x0 x1 y0 y1 z0 z1 = false := by
        intro x0 hx0 x1 hx1 y0 hy0 y1 hy1 z0 hz0 z1 hz1
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)).mp hO0 x0 hx0
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
            split_ifs <;> norm_num)).mp h1 x1 hx1
        have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)).mp h2 y0 hy0
        have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
            split_ifs <;> norm_num)).mp h3 y1 hy1
        have h5 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
          Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)).mp h4 z0 hz0
        have h6 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by
          split_ifs <;> norm_num)).mp h5 z1 hz1
        cases hO : isOct P12 P13 P23 x0 x1 y0 y1 z0 z1
        · rfl
        · simp [hO] at h6
      refine Finset.sum_eq_zero fun x0 hx0 => Finset.sum_eq_zero fun x1 hx1 =>
        Finset.sum_eq_zero fun y0 hy0 => Finset.sum_eq_zero fun y1 hy1 =>
        Finset.sum_eq_zero fun z0 hz0 => Finset.sum_eq_zero fun z1 hz1 => ?_
      exact oct_prod_zero_of_not_isOct f0 P12 P13 P23 (triadDev_supp _ _ _ _ _)
        x0 x1 y0 y1 z0 z1 (hzero x0 hx0 x1 hx1 y0 hy0 y1 hy1 z0 hz0 z1 hz1)
    linarith
  have hd_prod_ge : d_min ^ 3 ≤ d12 * d13 * d23 := by
    have h12 : d_min ^ 2 ≤ d12 * d13 := by
      rw [sq]
      exact mul_le_mul hd12 hd13 hd_min.le hd12_nn
    have h123 : d_min ^ 2 * d_min ≤ (d12 * d13) * d23 :=
      mul_le_mul h12 hd23 hd_min.le (mul_nonneg hd12_nn hd13_nn)
    have h3 : d_min ^ 3 = d_min ^ 2 * d_min := by ring
    linarith
  have hd_prod_pos : 0 < d12 * d13 * d23 := lt_of_lt_of_le (pow_pos hd_min 3) hd_prod_ge
  have hT2 : T ^ 2 ≤ 4 * (d12 * d13 * d23) ^ 2 *
      (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := by
    have hs := pow_le_pow_left₀ hT_pos.le hTri' 2
    have heq : (2 * (d12 * d13 * d23) * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ)) ^ 2 =
        4 * (d12 * d13 * d23) ^ 2 *
        (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := by ring
    linarith
  have hQ0_ge : (d12 * d13 * d23) ^ 2 * T ^ 2 ≤ 4 * Q0 := by
    have hm := mul_le_mul_of_nonneg_left hT2 (sq_nonneg (d12 * d13 * d23))
    have heq : (d12 * d13 * d23) ^ 2 *
        (4 * (d12 * d13 * d23) ^ 2 *
          (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2) = 4 * Q0 := by
      simp only [Q0]; ring
    linarith
  have hQ0_pos : 0 < Q0 := by
    have hpos_l : 0 < (d12 * d13 * d23) ^ 2 * T ^ 2 :=
      mul_pos (sq_pos_of_pos hd_prod_pos) (sq_pos_of_pos hT_pos)
    linarith
  have hQ0_lower : (d_min ^ 6 / 4) * T ^ 2 ≤ Q0 := by
    have hd6 : d_min ^ 6 ≤ (d12 * d13 * d23) ^ 2 := by
      have hs := pow_le_pow_left₀ (pow_nonneg hd_min.le 3) hd_prod_ge 2
      have e1 : (d_min ^ 3) ^ 2 = d_min ^ 6 := by ring
      linarith
    have h1 : d_min ^ 6 * T ^ 2 ≤ (d12 * d13 * d23) ^ 2 * T ^ 2 :=
      mul_le_mul_of_nonneg_right hd6 (sq_nonneg T)
    linarith
  let step : ℝ := (ε ^ 16 * d_min ^ 6 / (8 * 5 ^ 16)) * T
  have hstep_nn : 0 ≤ step := by simp only [step]; positivity
  -- Induction on k: either target jump (ε^16 / 200) * T is reached, or energy ≥ base + k * step
  have hind : ∀ k : ℕ, ∃ (r : ℕ) (A : Fin r → α → β → Bool) (B : Fin r → α → γ → Bool)
      (C : Fin r → β → γ → Bool),
      r ≤ 2 * k ∧
      (refinedTriadEnergy H P12 P13 P23 U V W A B C ≥ T * p0 ^ 2 + (ε ^ 16 / 200) * T ∨
       refinedTriadEnergy H P12 P13 P23 U V W A B C ≥ T * p0 ^ 2 + (k : ℝ) * step) := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, le_refl 0, Or.inr ?_⟩
      rw [refinedTriadEnergy_zero]
      simp [T, p0]
    | succ k ih =>
      obtain ⟨r, A, B, C, hr, hcase⟩ := ih
      rcases hcase with hdone | hprog
      · exact ⟨r, A, B, C, by omega, Or.inl hdone⟩
      · by_cases hreach : refinedTriadEnergy H P12 P13 P23 U V W A B C ≥
            T * p0 ^ 2 + (ε ^ 16 / 200) * T
        · exact ⟨r, A, B, C, by omega, Or.inl hreach⟩
        · push Not at hreach
          -- Show octSum of residual h_r is ≥ (1/5)^8 * ε^8 * Q0
          let Δ : α → β → γ → ℝ := fun x y z =>
            if P12 x y && P13 x z && P23 y z
            then condExp H P12 P13 P23 U V W A B C x y z - p0 else 0
          let hr_fn := residual H P12 P13 P23 U V W A B C
          have hf0_eq : ∀ x y z, f0 x y z = hr_fn x y z + Δ x y z := by
            intro x y z
            simp only [f0, triadDev, hr_fn, residual, Δ]
            split_ifs <;> ring
          have hΔ_oct_sq : (octSum Δ U V W) ^ 2 ≤ ((4 / 5 : ℝ) ^ 8 * ε ^ 8 * Q0) ^ 2 := by
            have h1 : (octSum Δ U V W) ^ 2 ≤
                (refinedTriadEnergy H P12 P13 P23 U V W A B C - T * p0 ^ 2) *
                  octExtSqSum P12 P13 P23 U V W :=
              octSum_delta_le H P12 P13 P23 U V W A B C
            have hEdiff : refinedTriadEnergy H P12 P13 P23 U V W A B C - T * p0 ^ 2 ≤
                (ε ^ 16 / 200) * T := by linarith
            have hEdiff_nn : 0 ≤ refinedTriadEnergy H P12 P13 P23 U V W A B C - T * p0 ^ 2 := by
              have hbase : (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
                  if P12 x y && P13 x z && P23 y z
                  then (condExp H P12 P13 P23 U V W A B C x y z - p0) ^ 2 else 0) =
                  refinedTriadEnergy H P12 P13 P23 U V W A B C - T * p0 ^ 2 :=
                sum_tri_condExp_diff_sq_base H P12 P13 P23 U V W A B C
              rw [← hbase]
              exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
            have hExt_nn : 0 ≤ octExtSqSum P12 P13 P23 U V W := by
              unfold octExtSqSum
              exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
            have h2 : (refinedTriadEnergy H P12 P13 P23 U V W A B C - T * p0 ^ 2) *
                octExtSqSum P12 P13 P23 U V W ≤
                ((ε ^ 16 / 200) * T) *
                (2 * (d12 * d13 * d23) ^ 7 * (U.card : ℝ) ^ 3 * (V.card : ℝ) ^ 3 * (W.card : ℝ) ^ 3) :=
              mul_le_mul hEdiff hExtSq' hExt_nn (by positivity)
            have h3 : ((ε ^ 16 / 200) * T) *
                (2 * (d12 * d13 * d23) ^ 7 * (U.card : ℝ) ^ 3 * (V.card : ℝ) ^ 3 * (W.card : ℝ) ^ 3) ≤
                ((ε ^ 16 / 200) * (2 * (d12 * d13 * d23) * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ))) *
                (2 * (d12 * d13 * d23) ^ 7 * (U.card : ℝ) ^ 3 * (V.card : ℝ) ^ 3 * (W.card : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hTri' (by positivity)) (by positivity)
            have h4 : ((ε ^ 16 / 200) * (2 * (d12 * d13 * d23) * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ))) *
                (2 * (d12 * d13 * d23) ^ 7 * (U.card : ℝ) ^ 3 * (V.card : ℝ) ^ 3 * (W.card : ℝ) ^ 3) =
                (1 / 50 : ℝ) * (ε ^ 8 * Q0) ^ 2 := by
              simp only [Q0]; ring
            have hconst : (1 / 50 : ℝ) ≤ ((4 / 5 : ℝ) ^ 8) ^ 2 := by norm_num
            have h5 : (1 / 50 : ℝ) * (ε ^ 8 * Q0) ^ 2 ≤ ((4 / 5 : ℝ) ^ 8 * ε ^ 8 * Q0) ^ 2 := by
              have hring : ((4 / 5 : ℝ) ^ 8 * ε ^ 8 * Q0) ^ 2 = ((4 / 5 : ℝ) ^ 8) ^ 2 * (ε ^ 8 * Q0) ^ 2 := by ring
              rw [hring]
              exact mul_le_mul_of_nonneg_right hconst (sq_nonneg _)
            exact h1.trans (h2.trans (h3.trans (h4.le.trans h5)))
          have hΔ_oct_le : octSum Δ U V W ≤ (4 / 5 : ℝ) ^ 8 * ε ^ 8 * Q0 :=
            le_of_sq_le_sq_nonneg (by positivity) hΔ_oct_sq
          -- Take 8th roots and apply octNorm_add_le
          have hQ0_rpow_nn : 0 ≤ Q0 ^ ((1 : ℝ) / 8) := Real.rpow_nonneg hQ0_pos.le _
          have hQ0_rpow8 : (Q0 ^ ((1 : ℝ) / 8)) ^ 8 = Q0 := rpow_inv8_pow8 hQ0_pos.le
          have hf0_norm_ge : ε * Q0 ^ ((1 : ℝ) / 8) ≤ (octSum f0 U V W) ^ ((1 : ℝ) / 8) := by
            have h8 : (ε * Q0 ^ ((1 : ℝ) / 8)) ^ 8 ≤ ((octSum f0 U V W) ^ ((1 : ℝ) / 8)) ^ 8 := by
              rw [mul_pow, hQ0_rpow8, rpow_inv8_pow8 (octSum_nonneg _ _ _ _)]
              exact hf0_gt.le
            exact le_of_pow8_le_pow8 (Real.rpow_nonneg (octSum_nonneg _ _ _ _) _) h8
          have hΔ_norm_le : (octSum Δ U V W) ^ ((1 : ℝ) / 8) ≤ (4 / 5 : ℝ) * ε * Q0 ^ ((1 : ℝ) / 8) := by
            have h8 : ((octSum Δ U V W) ^ ((1 : ℝ) / 8)) ^ 8 ≤ ((4 / 5 : ℝ) * ε * Q0 ^ ((1 : ℝ) / 8)) ^ 8 := by
              rw [rpow_inv8_pow8 (octSum_nonneg _ _ _ _), mul_pow, mul_pow, hQ0_rpow8]
              exact hΔ_oct_le
            exact le_of_pow8_le_pow8 (mul_nonneg (mul_nonneg (by norm_num) hε.le) hQ0_rpow_nn) h8
          have htri_norm : (octSum f0 U V W) ^ ((1 : ℝ) / 8) ≤
              (octSum hr_fn U V W) ^ ((1 : ℝ) / 8) + (octSum Δ U V W) ^ ((1 : ℝ) / 8) := by
            have hEq : octSum f0 U V W = octSum (fun x y z => hr_fn x y z + Δ x y z) U V W :=
              octSum_congr f0 (fun x y z => hr_fn x y z + Δ x y z) U V W (fun x _ y _ z _ => hf0_eq x y z)
            rw [hEq]
            exact octNorm_add_le hr_fn Δ U V W
          have hhr_norm_ge : (1 / 5 : ℝ) * ε * Q0 ^ ((1 : ℝ) / 8) ≤ (octSum hr_fn U V W) ^ ((1 : ℝ) / 8) := by
            linarith
          have hhr_oct_ge : (1 / 5 : ℝ) ^ 8 * ε ^ 8 * Q0 ≤ octSum hr_fn U V W := by
            have h8 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) hε.le) hQ0_rpow_nn) hhr_norm_ge 8
            rw [mul_pow, mul_pow, hQ0_rpow8, rpow_inv8_pow8 (octSum_nonneg _ _ _ _)] at h8
            exact h8
          have hhr_oct_pos : 0 < octSum hr_fn U V W := lt_of_lt_of_le (by positivity) hhr_oct_ge
          -- Apply single-step energy extraction
          obtain ⟨A1, A2, B1, B2, C1, C2, hjump⟩ :=
            oct_energy_single_step H P12 P13 P23 U V W A B C hOct_pos hT_pos hhr_oct_pos
          have hjump' :
              refinedTriadEnergy H P12 P13 P23 U V W
                (extend2 A A1 A2) (extend2 B B1 B2) (extend2 C C1 C2) -
              refinedTriadEnergy H P12 P13 P23 U V W A B C ≥
              (octSum hr_fn U V W) ^ 2 / (octCount P12 P13 P23 U V W * T) := hjump
          have hstep_le : step ≤
              (octSum hr_fn U V W) ^ 2 / (octCount P12 P13 P23 U V W * T) := by
            rw [le_div_iff₀ (mul_pos hOct_pos hT_pos)]
            have hnum : ((1 / 5 : ℝ) ^ 8 * ε ^ 8 * Q0) ^ 2 ≤ (octSum hr_fn U V W) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hhr_oct_ge 2
            have hden : step * (octCount P12 P13 P23 U V W * T) ≤
                step * ((2 * Q0) * T) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hOct' hT_pos.le) hstep_nn
            have hmid : step * ((2 * Q0) * T) ≤ ((1 / 5 : ℝ) ^ 8 * ε ^ 8 * Q0) ^ 2 := by
              have h1 : step * ((2 * Q0) * T) =
                  (ε ^ 16 / (4 * 5 ^ 16)) * Q0 * (d_min ^ 6 * T ^ 2) := by
                simp only [step]; ring
              have h2 : (d_min ^ 6 * T ^ 2) ≤ 4 * Q0 := by linarith [hQ0_lower]
              have h3 : (ε ^ 16 / (4 * 5 ^ 16)) * Q0 * (d_min ^ 6 * T ^ 2) ≤
                  (ε ^ 16 / (4 * 5 ^ 16)) * Q0 * (4 * Q0) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
              have h4 : (ε ^ 16 / (4 * 5 ^ 16)) * Q0 * (4 * Q0) =
                  ((1 / 5 : ℝ) ^ 8 * ε ^ 8 * Q0) ^ 2 := by ring
              linarith
            linarith
          refine ⟨r + 2, extend2 A A1 A2, extend2 B B1 B2, extend2 C C1 C2, by omega, Or.inr ?_⟩
          have hcast : ((k + 1 : ℕ) : ℝ) * step = (k : ℝ) * step + step := by
            push_cast; ring
          linarith [hprog, hjump', hstep_le, hcast]
  -- Instantiate at k = Nat.ceil (5^14 / d_min^6)
  let K_max : ℕ := Nat.ceil ((5 : ℝ) ^ 14 / d_min ^ 6)
  obtain ⟨r, A, B, C, hr, hcase⟩ := hind K_max
  refine ⟨r, A, B, C, hr, ?_⟩
  change refinedTriadEnergy H P12 P13 P23 U V W A B C ≥ T * p0 ^ 2 + (ε ^ 16 / 200) * T
  rcases hcase with hdone | hprog
  · exact hdone
  · have hK_ge : (5 : ℝ) ^ 14 / d_min ^ 6 ≤ (K_max : ℝ) := Nat.le_ceil _
    have hmul : ((5 : ℝ) ^ 14 / d_min ^ 6) * step ≤ (K_max : ℝ) * step :=
      mul_le_mul_of_nonneg_right hK_ge hstep_nn
    have hcancel : ((5 : ℝ) ^ 14 / d_min ^ 6) * step = (ε ^ 16 / 200) * T := by
      simp only [step]
      have hd6_ne : d_min ^ 6 ≠ 0 := (pow_pos hd_min 6).ne'
      field_simp [hd6_ne]
      ring
    linarith

end Mod2


section Mod3Basics

/-- Helper cluster definition for a raw vertex coloring `vcol : Fin n → Fin t`. -/
def vCluster {n t : ℕ} (vcol : Fin n → Fin t) (a : Fin t) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => vcol x = a)

/-- Equitability predicate for a raw vertex coloring `vcol : Fin n → Fin t`. -/
def IsEquitableVcol {n t : ℕ} (vcol : Fin n → Fin t) : Prop :=
  ∀ a : Fin t, n / t ≤ (vCluster vcol a).card ∧ (vCluster vcol a).card ≤ n / t + 1

lemma mod3_cluster_eq_vCluster {n : ℕ} (P : Partition3 n) (a : Fin P.t) :
    cluster P a = vCluster P.vcol a := rfl

lemma mod3_isEquitable_iff {n : ℕ} (P : Partition3 n) :
    IsEquitable P ↔ IsEquitableVcol P.vcol := Iff.rfl

/-- Elementary union upper bound for sums of nonneg real functions. -/
lemma mod3_sum_union_le {ι : Type*} [DecidableEq ι] (s₁ s₂ : Finset ι) (f : ι → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + (∑ x ∈ s₂, f x) := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hi : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

/-- Elementary division bound `a < (a / b + 1) * b` for `0 < b`. -/
lemma mod3_lt_div_add_one_mul {a b : ℕ} (hb : 0 < b) : a < (a / b + 1) * b := by
  have h1 := Nat.div_add_mod a b
  have h2 := Nat.mod_lt a hb
  nlinarith

/-- Fiberwise reindexing of a triple sum over `Fin t' × Fin t' × Fin ℓ` along `vproj : Fin t' → Fin t`. -/
lemma mod3_sum_fiber_pair {t t' ℓ : ℕ} (vproj : Fin t' → Fin t)
    (f : Fin t' → Fin t' → Fin ℓ → ℝ) :
    (∑ a' : Fin t', ∑ b' : Fin t', ∑ α : Fin ℓ, f a' b' α) =
    ∑ a : Fin t, ∑ b : Fin t, ∑ α : Fin ℓ,
      ∑ p ∈ (Finset.univ.filter (fun u : Fin t' => vproj u = a)) ×ˢ
            (Finset.univ.filter (fun v : Fin t' => vproj v = b)), f p.1 p.2 α := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := vproj) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hinner : ∀ a' : Fin t',
      (∑ b' : Fin t', ∑ α : Fin ℓ, f a' b' α) =
      ∑ b : Fin t, ∑ b' ∈ Finset.univ.filter (fun v : Fin t' => vproj v = b),
        ∑ α : Fin ℓ, f a' b' α :=
    fun a' => (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := vproj) (fun _ _ => Finset.mem_univ _) _).symm
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  calc ∑ a' ∈ Finset.univ.filter (fun u : Fin t' => vproj u = a),
          ∑ b' ∈ Finset.univ.filter (fun v : Fin t' => vproj v = b), ∑ α : Fin ℓ, f a' b' α
      = ∑ a' ∈ Finset.univ.filter (fun u : Fin t' => vproj u = a),
          ∑ α : Fin ℓ, ∑ b' ∈ Finset.univ.filter (fun v : Fin t' => vproj v = b), f a' b' α :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ α : Fin ℓ,
          ∑ a' ∈ Finset.univ.filter (fun u : Fin t' => vproj u = a),
            ∑ b' ∈ Finset.univ.filter (fun v : Fin t' => vproj v = b), f a' b' α :=
        Finset.sum_comm
    _ = ∑ α : Fin ℓ,
          ∑ p ∈ (Finset.univ.filter (fun u : Fin t' => vproj u = a)) ×ˢ
                (Finset.univ.filter (fun v : Fin t' => vproj v = b)), f p.1 p.2 α :=
        Finset.sum_congr rfl fun α _ => by rw [Finset.sum_product]

/-- Elementary 4-way Boolean conjunction `if` identity. -/
lemma mod3_ite_and4 (b0 b1 b2 b3 : Bool) :
    (if (b1 && b2 && b3) = true then (if b0 = true then (1 : ℝ) else 0) else 0) =
    if (b0 && b1 && b2 && b3) = true then (1 : ℝ) else 0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

/-- Elementary sub-triad indicator monotonicity. -/
lemma mod3_ite_tri_sub (p1 p2 p3 q1 q2 q3 : Bool) :
    (if ((p1 && q1) && (p2 && q2) && (p3 && q3)) = true then (1 : ℝ) else 0) ≤
    if (p1 && p2 && p3) = true then (1 : ℝ) else 0 := by
  cases p1 <;> cases p2 <;> cases p3 <;> simp
  split_ifs <;> norm_num

/-- Weighted Cauchy-Schwarz inequality, proved directly from expanding the double sum of squares. -/
lemma mod3_weighted_cs {ι : Type*} (s : Finset ι) (w d : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * d i) ^ 2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * d i ^ 2) := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (d i - d j) ^ 2 :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)
  have h1 : ∀ i ∈ s, ∑ j ∈ s, w i * w j * (d i - d j) ^ 2 =
      w i * d i ^ 2 * (∑ j ∈ s, w j) - 2 * (w i * d i) * (∑ j ∈ s, w j * d j) +
      w i * (∑ j ∈ s, w j * d j ^ 2) := by
    intro i _
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hexp : ∑ i ∈ s, ∑ j ∈ s, w i * w j * (d i - d j) ^ 2 =
      2 * ((∑ i ∈ s, w i) * (∑ i ∈ s, w i * d i ^ 2) - (∑ i ∈ s, w i * d i) ^ 2) := by
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ha : ∑ i ∈ s, w i * d i ^ 2 * (∑ j ∈ s, w j) =
        (∑ i ∈ s, w i * d i ^ 2) * (∑ j ∈ s, w j) := (Finset.sum_mul ..).symm
    have hb : ∑ i ∈ s, 2 * (w i * d i) * (∑ j ∈ s, w j * d j) =
        2 * (∑ i ∈ s, w i * d i) * (∑ j ∈ s, w j * d j) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hc : ∑ i ∈ s, w i * (∑ j ∈ s, w j * d j ^ 2) =
        (∑ i ∈ s, w i) * (∑ j ∈ s, w j * d j ^ 2) := (Finset.sum_mul ..).symm
    rw [ha, hb, hc]
    ring
  linarith

/-- Exact weighted Pythagoras / variance identity for any nonneg weight function `w`
    and numerator `e` vanishing wherever `w` vanishes. -/
lemma weighted_variance_identity {ι : Type*} (s : Finset ι) (w e : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (h0 : ∀ i ∈ s, w i = 0 → e i = 0) :
    let W := ∑ i ∈ s, w i
    let E := ∑ i ∈ s, e i
    let D := E / W
    ∑ i ∈ s, w i * (e i / w i - D) ^ 2 =
      (∑ i ∈ s, w i * (e i / w i) ^ 2) - W * D ^ 2 := by
  intro W E D
  have hwe : ∀ i ∈ s, w i * (e i / w i) = e i := by
    intro i hi
    by_cases hwi : w i = 0
    · simp [hwi, h0 i hi hwi]
    · exact mul_div_cancel₀ (e i) hwi
  have hWD : W * D = E := by
    by_cases hW : W = 0
    · have hall : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW
      have hE : E = 0 := Finset.sum_eq_zero fun i hi => h0 i hi (hall i hi)
      simp [hW, hE, D]
    · exact mul_div_cancel₀ E hW
  have hexp : ∀ i ∈ s,
      w i * (e i / w i - D) ^ 2 =
      w i * (e i / w i) ^ 2 - 2 * D * e i + D ^ 2 * w i := by
    intro i hi
    have hmul : w i * (e i / w i) = e i := hwe i hi
    calc w i * (e i / w i - D) ^ 2
        = w i * (e i / w i) ^ 2 - 2 * D * (w i * (e i / w i)) + D ^ 2 * w i := by ring
      _ = w i * (e i / w i) ^ 2 - 2 * D * e i + D ^ 2 * w i := by rw [hmul]
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  change (∑ i ∈ s, w i * (e i / w i) ^ 2) - 2 * D * E + D ^ 2 * W =
    (∑ i ∈ s, w i * (e i / w i) ^ 2) - W * D ^ 2
  rw [← hWD]
  ring

/-- Refining a weighted partition only increases the weighted variance around the global mean. -/
lemma weighted_variance_refinement {ι κ : Type*} [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (f : ι → κ) (hf : ∀ i ∈ s, f i ∈ t)
    (w e : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (h0 : ∀ i ∈ s, w i = 0 → e i = 0) :
    let Wk (k : κ) := ∑ i ∈ s.filter (fun i => f i = k), w i
    let Ek (k : κ) := ∑ i ∈ s.filter (fun i => f i = k), e i
    let W := ∑ i ∈ s, w i
    let E := ∑ i ∈ s, e i
    ∑ k ∈ t, Wk k * (Ek k / Wk k - E / W) ^ 2 ≤
      ∑ i ∈ s, w i * (e i / w i - E / W) ^ 2 := by
  intro Wk Ek W E
  have hWk_nonneg : ∀ k ∈ t, 0 ≤ Wk k := fun k _ =>
    Finset.sum_nonneg fun i hi => hw i (Finset.mem_of_mem_filter i hi)
  have hWk_zero : ∀ k ∈ t, Wk k = 0 → Ek k = 0 := by
    intro k _ hWk
    have hall : ∀ i ∈ s.filter (fun i => f i = k), w i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => hw i (Finset.mem_of_mem_filter i hi))).mp hWk
    exact Finset.sum_eq_zero fun i hi => h0 i (Finset.mem_of_mem_filter i hi) (hall i hi)
  have hsumW : ∑ k ∈ t, Wk k = W := Finset.sum_fiberwise_of_maps_to hf w
  have hsumE : ∑ k ∈ t, Ek k = E := Finset.sum_fiberwise_of_maps_to hf e
  have hid_s := weighted_variance_identity s w e hw h0
  have hid_t := weighted_variance_identity t Wk Ek hWk_nonneg hWk_zero
  simp only [hsumW, hsumE] at hid_t
  rw [hid_s, hid_t]
  have hfine : ∑ k ∈ t, Wk k * (Ek k / Wk k) ^ 2 ≤ ∑ i ∈ s, w i * (e i / w i) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to hf (fun i => w i * (e i / w i) ^ 2)]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk_id := weighted_variance_identity (s.filter (fun i => f i = k)) w e
      (fun i hi => hw i (Finset.mem_of_mem_filter i hi))
      (fun i hi => h0 i (Finset.mem_of_mem_filter i hi))
    have hk_nonneg : 0 ≤ ∑ i ∈ s.filter (fun i => f i = k),
        w i * (e i / w i - Ek k / Wk k) ^ 2 :=
      Finset.sum_nonneg fun i hi =>
        mul_nonneg (hw i (Finset.mem_of_mem_filter i hi)) (sq_nonneg _)
    linarith
  linarith

/- Basic bounds on `bipSum`, `bipDens`, `triCount`, `triEdgeCount`, `triDens`. -/

lemma mod3_bipSum_nonneg {α β : Type*} (P : α → β → Bool) (A : Finset α) (B : Finset β) :
    0 ≤ bipSum P A B := by
  unfold bipSum
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  split_ifs <;> norm_num

lemma mod3_bipSum_le_card_mul {α β : Type*} (P : α → β → Bool) (A : Finset α) (B : Finset β) :
    bipSum P A B ≤ (A.card : ℝ) * (B.card : ℝ) := by
  unfold bipSum
  calc ∑ a ∈ A, ∑ b ∈ B, (if P a b then (1 : ℝ) else 0)
      ≤ ∑ a ∈ A, ∑ b ∈ B, (1 : ℝ) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        split_ifs <;> norm_num
    _ = (A.card : ℝ) * (B.card : ℝ) := by simp

lemma mod3_bipDens_nonneg {α β : Type*} (P : α → β → Bool) (A : Finset α) (B : Finset β) :
    0 ≤ bipDens P A B :=
  div_nonneg (mod3_bipSum_nonneg P A B) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

lemma mod3_bipDens_le_one {α β : Type*} (P : α → β → Bool) (A : Finset α) (B : Finset β) :
    bipDens P A B ≤ 1 := by
  unfold bipDens
  by_cases h : (A.card : ℝ) * (B.card : ℝ) = 0
  · simp [h]
  · have hpos : 0 < (A.card : ℝ) * (B.card : ℝ) :=
      lt_of_le_of_ne (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Ne.symm h)
    exact (div_le_one hpos).mpr (mod3_bipSum_le_card_mul P A B)

lemma mod3_bipSum_eq_zero_of_card_mul_zero {α β : Type*} (P : α → β → Bool)
    (A : Finset α) (B : Finset β) (h : (A.card : ℝ) * (B.card : ℝ) = 0) :
    bipSum P A B = 0 := by
  have hle := mod3_bipSum_le_card_mul P A B
  have hge := mod3_bipSum_nonneg P A B
  linarith

lemma mod3_bipSum_mono {α β : Type*} (P : α → β → Bool)
    {A₁ A₂ : Finset α} {B₁ B₂ : Finset β} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    bipSum P A₁ B₁ ≤ bipSum P A₂ B₂ := by
  unfold bipSum
  calc ∑ a ∈ A₁, ∑ b ∈ B₁, (if P a b then (1 : ℝ) else 0)
      ≤ ∑ a ∈ A₁, ∑ b ∈ B₂, (if P a b then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun a _ =>
          Finset.sum_le_sum_of_subset_of_nonneg hB (fun b _ _ => by split_ifs <;> norm_num)
    _ ≤ ∑ a ∈ A₂, ∑ b ∈ B₂, (if P a b then (1 : ℝ) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hA
          (fun a _ _ => Finset.sum_nonneg fun b _ => by split_ifs <;> norm_num)

lemma mod3_bipSum_sub_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : α → β → Bool) {A₁ A₂ : Finset α} {B₁ B₂ : Finset β}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    bipSum P A₂ B₂ - bipSum P A₁ B₁ ≤
      ((A₂ \ A₁).card : ℝ) * (B₂.card : ℝ) + (A₂.card : ℝ) * ((B₂ \ B₁).card : ℝ) := by
  have hsplitA : A₂ = A₁ ∪ (A₂ \ A₁) := (Finset.union_sdiff_of_subset hA).symm
  have hdisjA : Disjoint A₁ (A₂ \ A₁) := disjoint_sdiff
  have hsplitB : B₂ = B₁ ∪ (B₂ \ B₁) := (Finset.union_sdiff_of_subset hB).symm
  have hdisjB : Disjoint B₁ (B₂ \ B₁) := disjoint_sdiff
  have h1 : bipSum P A₂ B₂ = bipSum P A₁ B₂ + bipSum P (A₂ \ A₁) B₂ := by
    unfold bipSum
    conv_lhs => rw [hsplitA]
    exact Finset.sum_union hdisjA
  have h2 : bipSum P A₁ B₂ = bipSum P A₁ B₁ + bipSum P A₁ (B₂ \ B₁) := by
    unfold bipSum
    have hinner : ∀ a ∈ A₁,
        (∑ b ∈ B₂, if P a b then (1 : ℝ) else 0) =
        (∑ b ∈ B₁, if P a b then (1 : ℝ) else 0) +
        (∑ b ∈ B₂ \ B₁, if P a b then (1 : ℝ) else 0) := by
      intro a _
      conv_lhs => rw [hsplitB]
      exact Finset.sum_union hdisjB
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  have hb1 : bipSum P (A₂ \ A₁) B₂ ≤ ((A₂ \ A₁).card : ℝ) * (B₂.card : ℝ) :=
    mod3_bipSum_le_card_mul P (A₂ \ A₁) B₂
  have hb2 : bipSum P A₁ (B₂ \ B₁) ≤ (A₁.card : ℝ) * ((B₂ \ B₁).card : ℝ) :=
    mod3_bipSum_le_card_mul P A₁ (B₂ \ B₁)
  have hAcard : (A₁.card : ℝ) ≤ (A₂.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hA)
  have hb2' : (A₁.card : ℝ) * ((B₂ \ B₁).card : ℝ) ≤ (A₂.card : ℝ) * ((B₂ \ B₁).card : ℝ) :=
    mul_le_mul_of_nonneg_right hAcard (Nat.cast_nonneg _)
  linarith

lemma isBipReg_mono {α β : Type*} [DecidableEq α] [DecidableEq β]
    {P : α → β → Bool} {A : Finset α} {B : Finset β} {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) (hreg : IsBipReg P A B ε₁) : IsBipReg P A B ε₂ := by
  intro A' hA' B' hB' hAc hBc
  have h1 : ε₁ * (A.card : ℝ) ≤ (A'.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)) hAc
  have h2 : ε₁ * (B.card : ℝ) ≤ (B'.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)) hBc
  exact le_trans (hreg A' hA' B' hB' h1 h2) hε

lemma mod3_triCount_nonneg {α β γ : Type*}
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) :
    0 ≤ triCount P12 P13 P23 U V W := by
  unfold triCount
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    Finset.sum_nonneg fun z _ => ?_
  split_ifs <;> norm_num

lemma mod3_triEdgeCount_nonneg {α β γ : Type*} (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) :
    0 ≤ triEdgeCount H P12 P13 P23 U V W := by
  unfold triEdgeCount
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    Finset.sum_nonneg fun z _ => ?_
  split_ifs <;> norm_num

lemma mod3_triEdgeCount_le_triCount {α β γ : Type*} (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) :
    triEdgeCount H P12 P13 P23 U V W ≤ triCount P12 P13 P23 U V W := by
  unfold triEdgeCount triCount
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    Finset.sum_le_sum fun z _ => ?_
  cases H x y z <;> cases P12 x y <;> cases P13 x z <;> cases P23 y z <;> norm_num

lemma mod3_triEdgeCount_eq_zero_of_triCount_zero {α β γ : Type*} (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ)
    (h : triCount P12 P13 P23 U V W = 0) :
    triEdgeCount H P12 P13 P23 U V W = 0 := by
  have h1 := mod3_triEdgeCount_nonneg H P12 P13 P23 U V W
  have h2 := mod3_triEdgeCount_le_triCount H P12 P13 P23 U V W
  linarith

lemma mod3_triDens_nonneg {α β γ : Type*} (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) :
    0 ≤ triDens H P12 P13 P23 U V W :=
  div_nonneg (mod3_triEdgeCount_nonneg H P12 P13 P23 U V W)
    (mod3_triCount_nonneg P12 P13 P23 U V W)

lemma mod3_triDens_le_one {α β γ : Type*} (H : α → β → γ → Bool)
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) :
    triDens H P12 P13 P23 U V W ≤ 1 := by
  unfold triDens
  by_cases h : triCount P12 P13 P23 U V W = 0
  · simp [h]
  · have hpos : 0 < triCount P12 P13 P23 U V W :=
      lt_of_le_of_ne (mod3_triCount_nonneg P12 P13 P23 U V W) (Ne.symm h)
    exact (div_le_one hpos).mpr (mod3_triEdgeCount_le_triCount H P12 P13 P23 U V W)

/- ### Energy2 basic properties & exact variance identity -/

lemma energy2_nonneg {n t ℓ : ℕ} (vcol : Fin n → Fin t) (pcol : Fin n → Fin n → Fin ℓ) :
    0 ≤ energy2 vcol pcol := by
  unfold energy2
  refine div_nonneg ?_ (sq_nonneg _)
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun α _ => ?_
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)

lemma mod3_sum_vCluster_card {n t : ℕ} (vcol : Fin n → Fin t) :
    ∑ a : Fin t, (vCluster vcol a).card = n := by
  have h := Finset.card_eq_sum_card_fiberwise (f := vcol) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  simpa [vCluster] using h.symm

lemma mod3_sum_vCluster_card_real {n t : ℕ} (vcol : Fin n → Fin t) :
    ∑ a : Fin t, ((vCluster vcol a).card : ℝ) = (n : ℝ) := by
  exact_mod_cast mod3_sum_vCluster_card vcol

lemma mod3_sum_bipSum_colors {n ℓ : ℕ} (pcol : Fin n → Fin n → Fin ℓ)
    (A B : Finset (Fin n)) :
    ∑ α : Fin ℓ, bipSum (fun x y => decide (pcol x y = α)) A B =
      (A.card : ℝ) * (B.card : ℝ) := by
  unfold bipSum
  calc ∑ α : Fin ℓ, ∑ x ∈ A, ∑ y ∈ B, (if decide (pcol x y = α) then (1 : ℝ) else 0)
      = ∑ x ∈ A, ∑ α : Fin ℓ, ∑ y ∈ B, (if decide (pcol x y = α) then (1 : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ x ∈ A, ∑ y ∈ B, ∑ α : Fin ℓ, (if decide (pcol x y = α) then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x ∈ A, ∑ y ∈ B, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        simp
    _ = (A.card : ℝ) * (B.card : ℝ) := by simp

lemma energy2_le_one {n t ℓ : ℕ} (vcol : Fin n → Fin t) (pcol : Fin n → Fin n → Fin ℓ) :
    energy2 vcol pcol ≤ 1 := by
  unfold energy2
  by_cases hn : n = 0
  · simp [hn]
  have hnpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [div_le_one hnpos]
  have hstep : ∀ a b : Fin t, ∀ α : Fin ℓ,
      ((vCluster vcol a).card : ℝ) * ((vCluster vcol b).card : ℝ) *
        (bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol a) (vCluster vcol b)) ^ 2 ≤
      bipSum (fun x y => decide (pcol x y = α)) (vCluster vcol a) (vCluster vcol b) := by
    intro a b α
    set c : ℝ := ((vCluster vcol a).card : ℝ) * ((vCluster vcol b).card : ℝ)
    set s : ℝ := bipSum (fun x y => decide (pcol x y = α)) (vCluster vcol a) (vCluster vcol b)
    have hd0 : 0 ≤ bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol a) (vCluster vcol b) :=
      mod3_bipDens_nonneg _ _ _
    have hd1 : bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol a) (vCluster vcol b) ≤ 1 :=
      mod3_bipDens_le_one _ _ _
    have hsq : (bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol a) (vCluster vcol b)) ^ 2 ≤
        bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol a) (vCluster vcol b) := by
      nlinarith
    have hc0 : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hmul : c * (s / c) = s := by
      by_cases hc : c = 0
      · simp [hc, s, mod3_bipSum_eq_zero_of_card_mul_zero _ _ _ hc]
      · exact mul_div_cancel₀ s hc
    calc c * (s / c) ^ 2 ≤ c * (s / c) := mul_le_mul_of_nonneg_left hsq hc0
      _ = s := hmul
  calc ∑ a : Fin t, ∑ b : Fin t, ∑ α : Fin ℓ,
          ((vCluster vcol a).card : ℝ) * ((vCluster vcol b).card : ℝ) *
            (bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol a) (vCluster vcol b)) ^ 2
      ≤ ∑ a : Fin t, ∑ b : Fin t, ∑ α : Fin ℓ,
          bipSum (fun x y => decide (pcol x y = α)) (vCluster vcol a) (vCluster vcol b) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          Finset.sum_le_sum fun α _ => hstep a b α
    _ = ∑ a : Fin t, ∑ b : Fin t,
          ((vCluster vcol a).card : ℝ) * ((vCluster vcol b).card : ℝ) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        exact mod3_sum_bipSum_colors pcol (vCluster vcol a) (vCluster vcol b)
    _ = (∑ a : Fin t, ((vCluster vcol a).card : ℝ)) *
        (∑ b : Fin t, ((vCluster vcol b).card : ℝ)) := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (n : ℝ) ^ 2 := by
        rw [mod3_sum_vCluster_card_real vcol]
        ring

lemma mod3_vCluster_card_fiber {n t t' : ℕ}
    (vcol : Fin n → Fin t) (vcol' : Fin n → Fin t')
    (vproj : Fin t' → Fin t) (hv : ∀ x, vproj (vcol' x) = vcol x) (a : Fin t) :
    ∑ a' ∈ Finset.univ.filter (fun u : Fin t' => vproj u = a),
      ((vCluster vcol' a').card : ℝ) = ((vCluster vcol a).card : ℝ) := by
  have hnat : ∑ a' ∈ Finset.univ.filter (fun u : Fin t' => vproj u = a),
      (vCluster vcol' a').card = (vCluster vcol a).card := by
    have hmap : ∀ x ∈ vCluster vcol a, vcol' x ∈ Finset.univ.filter (fun u : Fin t' => vproj u = a) := by
      intro x hx
      simp only [vCluster, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hv x, hx]
    have hfib := Finset.card_eq_sum_card_fiberwise (f := vcol') (s := vCluster vcol a)
      (t := Finset.univ.filter (fun u : Fin t' => vproj u = a)) hmap
    rw [hfib]
    refine Finset.sum_congr rfl fun a' ha' => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha'
    congr 1
    ext x
    simp only [vCluster, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx; exact ⟨by rw [← hv x, hx, ha'], hx⟩
    · intro hx; exact hx.2
  exact_mod_cast hnat

lemma mod3_bipSum_fiber {n t t' : ℕ}
    (P : Fin n → Fin n → Bool)
    (vcol : Fin n → Fin t) (vcol' : Fin n → Fin t')
    (vproj : Fin t' → Fin t) (hv : ∀ x, vproj (vcol' x) = vcol x) (a b : Fin t) :
    ∑ a' ∈ Finset.univ.filter (fun u : Fin t' => vproj u = a),
      ∑ b' ∈ Finset.univ.filter (fun v : Fin t' => vproj v = b),
        bipSum P (vCluster vcol' a') (vCluster vcol' b') =
      bipSum P (vCluster vcol a) (vCluster vcol b) := by
  set Fa := Finset.univ.filter (fun u : Fin t' => vproj u = a)
  set Fb := Finset.univ.filter (fun v : Fin t' => vproj v = b)
  have hrewrite : ∀ a' b' : Fin t',
      bipSum P (vCluster vcol' a') (vCluster vcol' b') =
      ∑ x : Fin n, ∑ y : Fin n,
        if vcol' x = a' then (if vcol' y = b' then (if P x y then (1 : ℝ) else 0) else 0) else 0 := by
    intro a' b'
    unfold bipSum vCluster
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rw [Finset.sum_filter]
    · simp
  simp_rw [hrewrite]
  have hswap1 :
      ∑ a' ∈ Fa, ∑ b' ∈ Fb, ∑ x : Fin n, ∑ y : Fin n,
        (if vcol' x = a' then (if vcol' y = b' then (if P x y then (1 : ℝ) else 0) else 0) else 0) =
      ∑ x : Fin n, ∑ y : Fin n, ∑ a' ∈ Fa, ∑ b' ∈ Fb,
        (if vcol' x = a' then (if vcol' y = b' then (if P x y then (1 : ℝ) else 0) else 0) else 0) := by
    calc ∑ a' ∈ Fa, ∑ b' ∈ Fb, ∑ x : Fin n, ∑ y : Fin n,
            (if vcol' x = a' then (if vcol' y = b' then (if P x y then (1 : ℝ) else 0) else 0) else 0)
        = ∑ a' ∈ Fa, ∑ x : Fin n, ∑ b' ∈ Fb, ∑ y : Fin n,
            (if vcol' x = a' then (if vcol' y = b' then (if P x y then (1 : ℝ) else 0) else 0) else 0) := by
          refine Finset.sum_congr rfl fun a' _ => Finset.sum_comm
      _ = ∑ x : Fin n, ∑ a' ∈ Fa, ∑ b' ∈ Fb, ∑ y : Fin n,
            (if vcol' x = a' then (if vcol' y = b' then (if P x y then (1 : ℝ) else 0) else 0) else 0) :=
          Finset.sum_comm
      _ = ∑ x : Fin n, ∑ a' ∈ Fa, ∑ y : Fin n, ∑ b' ∈ Fb,
            (if vcol' x = a' then (if vcol' y = b' then (if P x y then (1 : ℝ) else 0) else 0) else 0) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a' _ => Finset.sum_comm
      _ = ∑ x : Fin n, ∑ y : Fin n, ∑ a' ∈ Fa, ∑ b' ∈ Fb,
            (if vcol' x = a' then (if vcol' y = b' then (if P x y then (1 : ℝ) else 0) else 0) else 0) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [hswap1]
  have hrhs : bipSum P (vCluster vcol a) (vCluster vcol b) =
      ∑ x : Fin n, ∑ y : Fin n,
        if vcol x = a then (if vcol y = b then (if P x y then (1 : ℝ) else 0) else 0) else 0 := by
    unfold bipSum vCluster
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rw [Finset.sum_filter]
    · simp
  rw [hrhs]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hinner : ∑ a' ∈ Fa, ∑ b' ∈ Fb,
      (if vcol' x = a' then (if vcol' y = b' then (if P x y then (1 : ℝ) else 0) else 0) else 0) =
      ∑ a' ∈ Fa, if vcol' x = a' then
        (∑ b' ∈ Fb, if vcol' y = b' then (if P x y then (1 : ℝ) else 0) else 0) else 0 := by
    refine Finset.sum_congr rfl fun a' _ => ?_
    split_ifs <;> simp
  rw [hinner, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp [Fa, Fb, hv x, hv y]

/-- Exact Pythagoras / variance identity for `energy2` under vertex refinement. -/
theorem energy2_sub_eq_variance {n t t' ℓ : ℕ}
    (vcol : Fin n → Fin t) (vcol' : Fin n → Fin t')
    (vproj : Fin t' → Fin t) (hv : ∀ x, vproj (vcol' x) = vcol x)
    (pcol : Fin n → Fin n → Fin ℓ) :
    energy2 vcol' pcol - energy2 vcol pcol =
      (∑ a' : Fin t', ∑ b' : Fin t', ∑ α : Fin ℓ,
        ((vCluster vcol' a').card : ℝ) * ((vCluster vcol' b').card : ℝ) *
          (bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol' a') (vCluster vcol' b') -
           bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol (vproj a')) (vCluster vcol (vproj b'))) ^ 2) /
      ((n : ℝ) ^ 2) := by
  unfold energy2
  rw [← sub_div]
  congr 1
  have hpair : ∀ a b : Fin t, ∀ α : Fin ℓ,
      ∑ p ∈ (Finset.univ.filter (fun u : Fin t' => vproj u = a)) ×ˢ
            (Finset.univ.filter (fun v : Fin t' => vproj v = b)),
        ((vCluster vcol' p.1).card : ℝ) * ((vCluster vcol' p.2).card : ℝ) *
          (bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol' p.1) (vCluster vcol' p.2) -
           bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol a) (vCluster vcol b)) ^ 2 =
      (∑ p ∈ (Finset.univ.filter (fun u : Fin t' => vproj u = a)) ×ˢ
            (Finset.univ.filter (fun v : Fin t' => vproj v = b)),
        ((vCluster vcol' p.1).card : ℝ) * ((vCluster vcol' p.2).card : ℝ) *
          (bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol' p.1) (vCluster vcol' p.2)) ^ 2) -
      ((vCluster vcol a).card : ℝ) * ((vCluster vcol b).card : ℝ) *
        (bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol a) (vCluster vcol b)) ^ 2 := by
    intro a b α
    set Fa := Finset.univ.filter (fun u : Fin t' => vproj u = a)
    set Fb := Finset.univ.filter (fun v : Fin t' => vproj v = b)
    set w : Fin t' × Fin t' → ℝ :=
      fun p => ((vCluster vcol' p.1).card : ℝ) * ((vCluster vcol' p.2).card : ℝ)
    set e : Fin t' × Fin t' → ℝ :=
      fun p => bipSum (fun x y => decide (pcol x y = α)) (vCluster vcol' p.1) (vCluster vcol' p.2)
    have hw : ∀ p ∈ Fa ×ˢ Fb, 0 ≤ w p := fun p _ =>
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h0 : ∀ p ∈ Fa ×ˢ Fb, w p = 0 → e p = 0 := fun p _ hp =>
      mod3_bipSum_eq_zero_of_card_mul_zero _ _ _ hp
    have hW : ∑ p ∈ Fa ×ˢ Fb, w p = ((vCluster vcol a).card : ℝ) * ((vCluster vcol b).card : ℝ) := by
      rw [Finset.sum_product]
      simp only [w, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [mod3_vCluster_card_fiber vcol vcol' vproj hv a,
          mod3_vCluster_card_fiber vcol vcol' vproj hv b]
    have hE : ∑ p ∈ Fa ×ˢ Fb, e p =
        bipSum (fun x y => decide (pcol x y = α)) (vCluster vcol a) (vCluster vcol b) := by
      rw [Finset.sum_product]
      exact mod3_bipSum_fiber (fun x y => decide (pcol x y = α)) vcol vcol' vproj hv a b
    have hid := weighted_variance_identity (Fa ×ˢ Fb) w e hw h0
    simp only [hW, hE] at hid
    simpa only [w, e, bipDens] using hid
  have hsum_coarse :
      (∑ a' : Fin t', ∑ b' : Fin t', ∑ α : Fin ℓ,
        ((vCluster vcol' a').card : ℝ) * ((vCluster vcol' b').card : ℝ) *
          (bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol' a') (vCluster vcol' b') -
           bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol (vproj a')) (vCluster vcol (vproj b'))) ^ 2) =
      (∑ a : Fin t, ∑ b : Fin t, ∑ α : Fin ℓ,
        ∑ p ∈ (Finset.univ.filter (fun u : Fin t' => vproj u = a)) ×ˢ
              (Finset.univ.filter (fun v : Fin t' => vproj v = b)),
          ((vCluster vcol' p.1).card : ℝ) * ((vCluster vcol' p.2).card : ℝ) *
            (bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol' p.1) (vCluster vcol' p.2) -
             bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol a) (vCluster vcol b)) ^ 2) := by
    rw [mod3_sum_fiber_pair vproj]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_product] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hp.1, hp.2]
  rw [hsum_coarse]
  have hsplit : ∀ a b : Fin t,
      (∑ α : Fin ℓ,
        ∑ p ∈ (Finset.univ.filter (fun u : Fin t' => vproj u = a)) ×ˢ
              (Finset.univ.filter (fun v : Fin t' => vproj v = b)),
          ((vCluster vcol' p.1).card : ℝ) * ((vCluster vcol' p.2).card : ℝ) *
            (bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol' p.1) (vCluster vcol' p.2) -
             bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol a) (vCluster vcol b)) ^ 2) =
      (∑ α : Fin ℓ,
        ∑ p ∈ (Finset.univ.filter (fun u : Fin t' => vproj u = a)) ×ˢ
              (Finset.univ.filter (fun v : Fin t' => vproj v = b)),
          ((vCluster vcol' p.1).card : ℝ) * ((vCluster vcol' p.2).card : ℝ) *
            (bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol' p.1) (vCluster vcol' p.2)) ^ 2) -
      (∑ α : Fin ℓ,
        ((vCluster vcol a).card : ℝ) * ((vCluster vcol b).card : ℝ) *
          (bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol a) (vCluster vcol b)) ^ 2) := by
    intro a b
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ => hpair a b α
  simp_rw [hsplit, Finset.sum_sub_distrib]
  congr 1
  exact mod3_sum_fiber_pair vproj (fun a' b' α =>
    ((vCluster vcol' a').card : ℝ) * ((vCluster vcol' b').card : ℝ) *
      (bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol' a') (vCluster vcol' b')) ^ 2)

lemma energy2_mono {n t t' ℓ : ℕ}
    (vcol : Fin n → Fin t) (vcol' : Fin n → Fin t')
    (vproj : Fin t' → Fin t) (hv : ∀ x, vproj (vcol' x) = vcol x)
    (pcol : Fin n → Fin n → Fin ℓ) :
    energy2 vcol pcol ≤ energy2 vcol' pcol := by
  have h := energy2_sub_eq_variance vcol vcol' vproj hv pcol
  have hnn : 0 ≤ energy2 vcol' pcol - energy2 vcol pcol := by
    rw [h]
    refine div_nonneg ?_ (sq_nonneg _)
    refine Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b' _ =>
      Finset.sum_nonneg fun α _ => ?_
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)
  linarith

/- ### Energy3 basic properties & exact variance identity -/

/-- Packed index type for a triad cell `(a, b, c, α, β, γ)`. -/
abbrev TriadIdx (t ℓ : ℕ) := Fin t × Fin t × Fin t × Fin ℓ × Fin ℓ × Fin ℓ

/-- Projection of fine triad cell indices under `R : Refines S P`. -/
def cellProj {n : ℕ} {S P : Partition3 n} (R : Refines S P) :
    TriadIdx S.t S.ℓ → TriadIdx P.t P.ℓ :=
  fun u =>
    (R.vproj u.1, R.vproj u.2.1, R.vproj u.2.2.1,
     R.pproj u.1 u.2.1 u.2.2.2.1,
     R.pproj u.1 u.2.2.1 u.2.2.2.2.1,
     R.pproj u.2.1 u.2.2.1 u.2.2.2.2.2)

lemma mod3_sum_triadIdx {t ℓ : ℕ} (f : TriadIdx t ℓ → ℝ) :
    (∑ u : TriadIdx t ℓ, f u) =
      ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
        ∑ α : Fin ℓ, ∑ β : Fin ℓ, ∑ γ : Fin ℓ, f (a, b, c, α, β, γ) := by
  simp only [Fintype.sum_prod_type]

/-- Sum of any function `g x y z` over triples belonging to triad cell `u`. -/
def cellWeightedSum {n : ℕ} (P : Partition3 n) (g : Fin n → Fin n → Fin n → ℝ)
    (u : TriadIdx P.t P.ℓ) : ℝ :=
  ∑ x ∈ cluster P u.1, ∑ y ∈ cluster P u.2.1, ∑ z ∈ cluster P u.2.2.1,
    if pairRel P u.2.2.2.1 x y && pairRel P u.2.2.2.2.1 x z && pairRel P u.2.2.2.2.2 y z
    then g x y z else 0

lemma mod3_cellWeightedSum_eq_univ {n : ℕ} (P : Partition3 n)
    (g : Fin n → Fin n → Fin n → ℝ) (u : TriadIdx P.t P.ℓ) :
    cellWeightedSum P g u =
      ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if (P.vcol x, P.vcol y, P.vcol z, P.pcol x y, P.pcol x z, P.pcol y z) = u
        then g x y z else 0 := by
  rcases u with ⟨a, b, c, α, β, γ⟩
  unfold cellWeightedSum cluster pairRel
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : P.vcol x = a
  · simp only [hx, ↓reduceIte]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : P.vcol y = b
    · simp only [hy, ↓reduceIte]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : P.vcol z = c
      · simp only [hz, ↓reduceIte, Prod.mk.injEq, true_and, Bool.and_eq_true, decide_eq_true_eq,
          and_assoc]
      · simp [hz]
    · simp [hy]
  · simp [hx]

lemma mod3_sum_cellWeightedSum_univ {n : ℕ} (P : Partition3 n)
    (g : Fin n → Fin n → Fin n → ℝ) :
    ∑ u : TriadIdx P.t P.ℓ, cellWeightedSum P g u =
      ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, g x y z := by
  simp_rw [mod3_cellWeightedSum_eq_univ]
  calc ∑ u : TriadIdx P.t P.ℓ, ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
          (if (P.vcol x, P.vcol y, P.vcol z, P.pcol x y, P.pcol x z, P.pcol y z) = u
           then g x y z else 0)
      = ∑ x : Fin n, ∑ u : TriadIdx P.t P.ℓ, ∑ y : Fin n, ∑ z : Fin n,
          (if (P.vcol x, P.vcol y, P.vcol z, P.pcol x y, P.pcol x z, P.pcol y z) = u
           then g x y z else 0) := Finset.sum_comm
    _ = ∑ x : Fin n, ∑ y : Fin n, ∑ u : TriadIdx P.t P.ℓ, ∑ z : Fin n,
          (if (P.vcol x, P.vcol y, P.vcol z, P.pcol x y, P.pcol x z, P.pcol y z) = u
           then g x y z else 0) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, ∑ u : TriadIdx P.t P.ℓ,
          (if (P.vcol x, P.vcol y, P.vcol z, P.pcol x y, P.pcol x z, P.pcol y z) = u
           then g x y z else 0) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, g x y z := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun z _ => ?_
        simp

lemma mod3_sum_cellWeightedSum_fiber {n : ℕ} {S P : Partition3 n} (R : Refines S P)
    (g : Fin n → Fin n → Fin n → ℝ) (v : TriadIdx P.t P.ℓ) :
    ∑ u ∈ Finset.univ.filter (fun u : TriadIdx S.t S.ℓ => cellProj R u = v),
      cellWeightedSum S g u = cellWeightedSum P g v := by
  set F := Finset.univ.filter (fun u : TriadIdx S.t S.ℓ => cellProj R u = v)
  simp_rw [mod3_cellWeightedSum_eq_univ]
  calc ∑ u ∈ F, ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
          (if (S.vcol x, S.vcol y, S.vcol z, S.pcol x y, S.pcol x z, S.pcol y z) = u
           then g x y z else 0)
      = ∑ x : Fin n, ∑ u ∈ F, ∑ y : Fin n, ∑ z : Fin n,
          (if (S.vcol x, S.vcol y, S.vcol z, S.pcol x y, S.pcol x z, S.pcol y z) = u
           then g x y z else 0) := Finset.sum_comm
    _ = ∑ x : Fin n, ∑ y : Fin n, ∑ u ∈ F, ∑ z : Fin n,
          (if (S.vcol x, S.vcol y, S.vcol z, S.pcol x y, S.pcol x z, S.pcol y z) = u
           then g x y z else 0) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, ∑ u ∈ F,
          (if (S.vcol x, S.vcol y, S.vcol z, S.pcol x y, S.pcol x z, S.pcol y z) = u
           then g x y z else 0) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
          if (P.vcol x, P.vcol y, P.vcol z, P.pcol x y, P.pcol x z, P.pcol y z) = v
          then g x y z else 0 := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_ite_eq]
        dsimp only [F]
        refine if_congr ?_ rfl rfl
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, cellProj, R.vproj_eq, R.pproj_eq]

lemma mod3_cellTriples_eq_weighted {n : ℕ} (P : Partition3 n) (u : TriadIdx P.t P.ℓ) :
    cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 =
      cellWeightedSum P (fun _ _ _ => 1) u := rfl

lemma mod3_triEdgeCount_eq_weighted {n : ℕ} (H : Fin n → Fin n → Fin n → Bool)
    (P : Partition3 n) (u : TriadIdx P.t P.ℓ) :
    triEdgeCount H (pairRel P u.2.2.2.1) (pairRel P u.2.2.2.2.1) (pairRel P u.2.2.2.2.2)
      (cluster P u.1) (cluster P u.2.1) (cluster P u.2.2.1) =
      cellWeightedSum P (fun x y z => if H x y z then 1 else 0) u := by
  unfold triEdgeCount cellWeightedSum
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  dsimp only
  cases H x y z <;>
    cases pairRel P u.2.2.2.1 x y <;>
    cases pairRel P u.2.2.2.2.1 x z <;>
    cases pairRel P u.2.2.2.2.2 y z <;> rfl

lemma mod3_sum_cellTriples_eq_cube {n : ℕ} (P : Partition3 n) :
    ∑ u : TriadIdx P.t P.ℓ,
      cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 = (n : ℝ) ^ 3 := by
  simp_rw [mod3_cellTriples_eq_weighted]
  rw [mod3_sum_cellWeightedSum_univ]
  simp [pow_three]

lemma energy3_nonneg {n : ℕ} (H : Fin n → Fin n → Fin n → Bool) (P : Partition3 n) :
    0 ≤ energy3 H P := by
  unfold energy3
  refine div_nonneg ?_ (pow_nonneg (Nat.cast_nonneg _) 3)
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun α _ =>
    Finset.sum_nonneg fun β _ => Finset.sum_nonneg fun γ _ => ?_
  exact mul_nonneg (mod3_triCount_nonneg _ _ _ _ _ _) (sq_nonneg _)

lemma energy3_le_one {n : ℕ} (H : Fin n → Fin n → Fin n → Bool) (P : Partition3 n) :
    energy3 H P ≤ 1 := by
  unfold energy3
  by_cases hn : n = 0
  · simp [hn]
  have hnpos : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  rw [div_le_one hnpos]
  rw [← mod3_sum_triadIdx (fun u : TriadIdx P.t P.ℓ =>
    cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 *
      (triDens H (pairRel P u.2.2.2.1) (pairRel P u.2.2.2.2.1) (pairRel P u.2.2.2.2.2)
        (cluster P u.1) (cluster P u.2.1) (cluster P u.2.2.1)) ^ 2)]
  calc ∑ u : TriadIdx P.t P.ℓ,
          cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 *
            (triDens H (pairRel P u.2.2.2.1) (pairRel P u.2.2.2.2.1) (pairRel P u.2.2.2.2.2)
              (cluster P u.1) (cluster P u.2.1) (cluster P u.2.2.1)) ^ 2
      ≤ ∑ u : TriadIdx P.t P.ℓ,
          cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 := by
        refine Finset.sum_le_sum fun u _ => ?_
        have h0 := mod3_triDens_nonneg H (pairRel P u.2.2.2.1) (pairRel P u.2.2.2.2.1)
          (pairRel P u.2.2.2.2.2) (cluster P u.1) (cluster P u.2.1) (cluster P u.2.2.1)
        have h1 := mod3_triDens_le_one H (pairRel P u.2.2.2.1) (pairRel P u.2.2.2.2.1)
          (pairRel P u.2.2.2.2.2) (cluster P u.1) (cluster P u.2.1) (cluster P u.2.2.1)
        have hsq : (triDens H (pairRel P u.2.2.2.1) (pairRel P u.2.2.2.2.1)
          (pairRel P u.2.2.2.2.2) (cluster P u.1) (cluster P u.2.1) (cluster P u.2.2.1)) ^ 2 ≤ 1 := by
          nlinarith
        have hc := mod3_triCount_nonneg (pairRel P u.2.2.2.1) (pairRel P u.2.2.2.2.1)
          (pairRel P u.2.2.2.2.2) (cluster P u.1) (cluster P u.2.1) (cluster P u.2.2.1)
        calc cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 *
                (triDens H (pairRel P u.2.2.2.1) (pairRel P u.2.2.2.2.1) (pairRel P u.2.2.2.2.2)
                  (cluster P u.1) (cluster P u.2.1) (cluster P u.2.2.1)) ^ 2
            ≤ cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 * 1 :=
              mul_le_mul_of_nonneg_left hsq hc
          _ = cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 := mul_one _
    _ = (n : ℝ) ^ 3 := mod3_sum_cellTriples_eq_cube P

/-- Exact Pythagoras / variance identity for `energy3` under any refinement `R : Refines S P`. -/
theorem energy3_sub_eq_variance {n : ℕ} (H : Fin n → Fin n → Fin n → Bool)
    {S P : Partition3 n} (R : Refines S P) :
    energy3 H S - energy3 H P =
      (∑ u : TriadIdx S.t S.ℓ,
        let v := cellProj R u
        cellTriples S u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 *
          (triDens H (pairRel S u.2.2.2.1) (pairRel S u.2.2.2.2.1) (pairRel S u.2.2.2.2.2)
            (cluster S u.1) (cluster S u.2.1) (cluster S u.2.2.1) -
           triDens H (pairRel P v.2.2.2.1) (pairRel P v.2.2.2.2.1) (pairRel P v.2.2.2.2.2)
            (cluster P v.1) (cluster P v.2.1) (cluster P v.2.2.1)) ^ 2) /
      ((n : ℝ) ^ 3) := by
  unfold energy3
  rw [← sub_div]
  congr 1
  rw [← mod3_sum_triadIdx (fun u : TriadIdx S.t S.ℓ =>
    cellTriples S u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 *
      (triDens H (pairRel S u.2.2.2.1) (pairRel S u.2.2.2.2.1) (pairRel S u.2.2.2.2.2)
        (cluster S u.1) (cluster S u.2.1) (cluster S u.2.2.1)) ^ 2),
      ← mod3_sum_triadIdx (fun v : TriadIdx P.t P.ℓ =>
    cellTriples P v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2 *
      (triDens H (pairRel P v.2.2.2.1) (pairRel P v.2.2.2.2.1) (pairRel P v.2.2.2.2.2)
        (cluster P v.1) (cluster P v.2.1) (cluster P v.2.2.1)) ^ 2)]
  set wS : TriadIdx S.t S.ℓ → ℝ :=
    fun u => cellTriples S u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2
  set eS : TriadIdx S.t S.ℓ → ℝ :=
    fun u => triEdgeCount H (pairRel S u.2.2.2.1) (pairRel S u.2.2.2.2.1) (pairRel S u.2.2.2.2.2)
      (cluster S u.1) (cluster S u.2.1) (cluster S u.2.2.1)
  set wP : TriadIdx P.t P.ℓ → ℝ :=
    fun v => cellTriples P v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2
  set eP : TriadIdx P.t P.ℓ → ℝ :=
    fun v => triEdgeCount H (pairRel P v.2.2.2.1) (pairRel P v.2.2.2.2.1) (pairRel P v.2.2.2.2.2)
      (cluster P v.1) (cluster P v.2.1) (cluster P v.2.2.1)
  have hfib_sum :
      (∑ u : TriadIdx S.t S.ℓ, wS u * (eS u / wS u - eP (cellProj R u) / wP (cellProj R u)) ^ 2) =
      ∑ v : TriadIdx P.t P.ℓ,
        ∑ u ∈ Finset.univ.filter (fun u : TriadIdx S.t S.ℓ => cellProj R u = v),
          wS u * (eS u / wS u - eP v / wP v) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := cellProj R) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u hu => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [hu]
  have hcell : ∀ v : TriadIdx P.t P.ℓ,
      ∑ u ∈ Finset.univ.filter (fun u : TriadIdx S.t S.ℓ => cellProj R u = v),
        wS u * (eS u / wS u - eP v / wP v) ^ 2 =
      (∑ u ∈ Finset.univ.filter (fun u : TriadIdx S.t S.ℓ => cellProj R u = v),
        wS u * (eS u / wS u) ^ 2) - wP v * (eP v / wP v) ^ 2 := by
    intro v
    set F := Finset.univ.filter (fun u : TriadIdx S.t S.ℓ => cellProj R u = v)
    have hw : ∀ u ∈ F, 0 ≤ wS u := fun u _ => mod3_triCount_nonneg _ _ _ _ _ _
    have h0 : ∀ u ∈ F, wS u = 0 → eS u = 0 := fun u _ hu =>
      mod3_triEdgeCount_eq_zero_of_triCount_zero H _ _ _ _ _ _ hu
    have hW : ∑ u ∈ F, wS u = wP v := by
      simpa only [wS, wP, mod3_cellTriples_eq_weighted] using
        mod3_sum_cellWeightedSum_fiber R (fun _ _ _ => 1) v
    have hE : ∑ u ∈ F, eS u = eP v := by
      simpa only [eS, eP, mod3_triEdgeCount_eq_weighted] using
        mod3_sum_cellWeightedSum_fiber R (fun x y z => if H x y z then 1 else 0) v
    have hid := weighted_variance_identity F wS eS hw h0
    simpa only [hW, hE] using hid
  have hS_fib :
      (∑ u : TriadIdx S.t S.ℓ, wS u * (eS u / wS u) ^ 2) =
      ∑ v : TriadIdx P.t P.ℓ,
        ∑ u ∈ Finset.univ.filter (fun u : TriadIdx S.t S.ℓ => cellProj R u = v),
          wS u * (eS u / wS u) ^ 2 :=
    (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := cellProj R) (fun _ _ => Finset.mem_univ _) _).symm
  change (∑ u : TriadIdx S.t S.ℓ, wS u * (eS u / wS u) ^ 2) -
      (∑ v : TriadIdx P.t P.ℓ, wP v * (eP v / wP v) ^ 2) =
    ∑ u : TriadIdx S.t S.ℓ, wS u * (eS u / wS u - eP (cellProj R u) / wP (cellProj R u)) ^ 2
  rw [hfib_sum, Finset.sum_congr rfl (fun v _ => hcell v), Finset.sum_sub_distrib, ← hS_fib]

lemma energy3_mono {n : ℕ} (H : Fin n → Fin n → Fin n → Bool)
    {S P : Partition3 n} (R : Refines S P) :
    energy3 H P ≤ energy3 H S := by
  have h := energy3_sub_eq_variance H R
  have hnn : 0 ≤ energy3 H S - energy3 H P := by
    rw [h]
    refine div_nonneg ?_ (pow_nonneg (Nat.cast_nonneg _) 3)
    refine Finset.sum_nonneg fun u _ =>
      mul_nonneg (mod3_triCount_nonneg _ _ _ _ _ _) (sq_nonneg _)
  linarith

/- ### Reflexivity and transitivity of `Refines` and `IsSubdiv` -/

def refines_refl {n : ℕ} (P : Partition3 n) : Refines P P where
  vproj := id
  vproj_eq := fun _ => rfl
  pproj := fun _ _ α => α
  pproj_symm := fun _ _ _ => rfl
  pproj_eq := fun _ _ => rfl

lemma isSubdiv_refl {n : ℕ} (P : Partition3 n) : IsSubdiv P P (refines_refl P) 1 := by
  refine ⟨by simp, fun a => ?_⟩
  have h : Finset.univ.filter (fun u : Fin P.t => (refines_refl P).vproj u = a) = {a} := by
    ext u
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp [refines_refl]
  rw [h, Finset.card_singleton]

def refines_trans {n : ℕ} {T S P : Partition3 n}
    (R1 : Refines T S) (R2 : Refines S P) : Refines T P where
  vproj := fun u => R2.vproj (R1.vproj u)
  vproj_eq := fun x => by rw [R1.vproj_eq, R2.vproj_eq]
  pproj := fun a b α => R2.pproj (R1.vproj a) (R1.vproj b) (R1.pproj a b α)
  pproj_symm := fun a b α => by rw [R1.pproj_symm, R2.pproj_symm]
  pproj_eq := fun x y => by rw [R1.vproj_eq, R1.vproj_eq, R1.pproj_eq, R2.pproj_eq]

theorem isSubdiv_trans {n : ℕ} {T S P : Partition3 n}
    {R1 : Refines T S} {R2 : Refines S P} {m1 m2 : ℕ}
    (h1 : IsSubdiv T S R1 m1) (h2 : IsSubdiv S P R2 m2) :
    IsSubdiv T P (refines_trans R1 R2) (m2 * m1) := by
  refine ⟨?_, fun a => ?_⟩
  · rw [h1.1, h2.1, mul_assoc]
  · set Fa := Finset.univ.filter (fun v : Fin S.t => R2.vproj v = a)
    set Ga := Finset.univ.filter (fun u : Fin T.t => (refines_trans R1 R2).vproj u = a)
    have hmap : ∀ u ∈ Ga, R1.vproj u ∈ Fa := by
      intro u hu
      dsimp only [Ga, Fa] at hu ⊢
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_univ _, hu.2⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := R1.vproj) (s := Ga) (t := Fa) hmap]
    have hfiber : ∀ v ∈ Fa, (Ga.filter (fun u => R1.vproj u = v)).card = m1 := by
      intro v hv
      dsimp only [Fa] at hv
      rw [Finset.mem_filter] at hv
      have heq : Ga.filter (fun u => R1.vproj u = v) =
          Finset.univ.filter (fun u : Fin T.t => R1.vproj u = v) := by
        ext u
        dsimp only [Ga]
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
        constructor
        · intro h; exact ⟨Finset.mem_univ _, h.2⟩
        · intro h
          refine ⟨⟨Finset.mem_univ _, ?_⟩, h.2⟩
          dsimp only [refines_trans]
          rw [h.2, hv.2]
      rw [heq]
      exact h1.2 v
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, h2.2 a]

end Mod3Basics

/-
## Part 2: Equitable Vertex Refinement and Atomisation on `Fin n → Fin t`
-/

section EquitableAtomisation

/-- Start index of the `r`-th slice when splitting `m * q + d` items into `d` blocks
    of size `q + 1` followed by `m - d` blocks of size `q`. -/
def sliceLo (q d r : ℕ) : ℕ :=
  if r < d then r * (q + 1) else d * (q + 1) + (r - d) * q

/-- Slice index assigned to position `i < m * q + d`. -/
def sliceIdx (q d i : ℕ) : ℕ :=
  if i < d * (q + 1) then i / (q + 1) else d + (i - d * (q + 1)) / q

lemma sliceLo_zero (q d : ℕ) : sliceLo q d 0 = 0 := by
  unfold sliceLo
  split_ifs with h
  · simp
  · have hd0 : d = 0 := by omega
    subst hd0; simp

lemma sliceLo_succ_sub (q d r : ℕ) :
    sliceLo q d (r + 1) - sliceLo q d r = if r < d then q + 1 else q := by
  unfold sliceLo
  split_ifs with h1 h2 h3
  · exact Nat.sub_eq_of_eq_add (by ring)
  · omega
  · have : r + 1 = d := by omega
    subst this
    simp only [Nat.sub_self, zero_mul, add_zero]
    exact Nat.sub_eq_of_eq_add (by ring)
  · have : r + 1 - d = (r - d) + 1 := by omega
    rw [this]
    exact Nat.sub_eq_of_eq_add (by ring)

lemma sliceLo_le_succ (q d r : ℕ) : sliceLo q d r ≤ sliceLo q d (r + 1) := by
  unfold sliceLo
  split_ifs with h1 h2 h3
  · nlinarith
  · have : r + 1 = d := by omega
    subst this; nlinarith
  · omega
  · have : r + 1 - d = (r - d) + 1 := by omega
    rw [this]; nlinarith

lemma sliceLo_mono (q d : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    sliceLo q d r₁ ≤ sliceLo q d r₂ := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (sliceLo_le_succ q d _)

lemma sliceLo_end (q d m : ℕ) (hd : d ≤ m) :
    sliceLo q d m = m * q + d := by
  unfold sliceLo
  have hnd : ¬ m < d := by omega
  simp only [hnd, ↓reduceIte]
  have : d * (q + 1) + (m - d) * q = (d + (m - d)) * q + d := by ring
  rw [this, Nat.add_sub_cancel' hd]

lemma sliceIdx_eq_iff {q d m i r : ℕ} (hd : d ≤ m) (hi : i < m * q + d) (_hr : r < m) :
    sliceIdx q d i = r ↔ sliceLo q d r ≤ i ∧ i < sliceLo q d (r + 1) := by
  unfold sliceIdx sliceLo
  by_cases hlt : i < d * (q + 1)
  · simp only [hlt, ↓reduceIte]
    have hdiv_lt : i / (q + 1) < d := (Nat.div_lt_iff_lt_mul (Nat.succ_pos q)).mpr hlt
    by_cases hrd : r < d
    · simp only [hrd, ↓reduceIte]
      have hsucc : (if r + 1 < d then (r + 1) * (q + 1) else d * (q + 1) + (r + 1 - d) * q) =
          (r + 1) * (q + 1) := by
        split_ifs with h1
        · rfl
        · have : r + 1 = d := by omega
          rw [this]; simp
      rw [hsucc]
      constructor
      · intro h
        rw [← h]
        exact ⟨Nat.div_mul_le_self i (q + 1), mod3_lt_div_add_one_mul (Nat.succ_pos q)⟩
      · rintro ⟨h1, h2⟩
        have hlo : r ≤ i / (q + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos q)).mpr h1
        have hhi : i / (q + 1) < r + 1 := (Nat.div_lt_iff_lt_mul (Nat.succ_pos q)).mpr h2
        omega
    · simp only [hrd, ↓reduceIte]
      constructor
      · intro h; omega
      · rintro ⟨h1, _⟩; omega
  · simp only [hlt, ↓reduceIte]
    have hq_pos : 0 < q := by
      by_contra hq0
      have hq : q = 0 := by omega
      subst hq
      omega
    have hsub_lt : i - d * (q + 1) < (m - d) * q := by
      have : m * q + d = d * (q + 1) + (m - d) * q := (sliceLo_end q d m hd).symm.trans (by
        unfold sliceLo; simp [show ¬ m < d by omega])
      omega
    by_cases hrd : r < d
    · simp only [hrd, ↓reduceIte]
      have hsucc : (if r + 1 < d then (r + 1) * (q + 1) else d * (q + 1) + (r + 1 - d) * q) =
          (r + 1) * (q + 1) := by
        split_ifs with h1
        · rfl
        · have : r + 1 = d := by omega
          rw [this]; simp
      rw [hsucc]
      constructor
      · intro h
        have hnn : 0 ≤ (i - d * (q + 1)) / q := Nat.zero_le _
        omega
      · rintro ⟨_, h2⟩
        have : (r + 1) * (q + 1) ≤ d * (q + 1) := Nat.mul_le_mul_right (q + 1) (by omega)
        omega
    · have hr1 : ¬ r + 1 < d := by omega
      simp only [hrd, hr1, ↓reduceIte]
      have hsub1 : r + 1 - d = (r - d) + 1 := by omega
      rw [hsub1]
      constructor
      · intro h
        have hqeq : (i - d * (q + 1)) / q = r - d := by omega
        have h1 : (r - d) * q ≤ i - d * (q + 1) := by
          rw [← hqeq]; exact Nat.div_mul_le_self _ q
        have h2 : i - d * (q + 1) < (r - d + 1) * q := by
          rw [← hqeq]
          exact mod3_lt_div_add_one_mul hq_pos
        omega
      · rintro ⟨h1, h2⟩
        have hlo : r - d ≤ (i - d * (q + 1)) / q :=
          (Nat.le_div_iff_mul_le hq_pos).mpr (by omega)
        have hhi : (i - d * (q + 1)) / q < r - d + 1 :=
          (Nat.div_lt_iff_lt_mul hq_pos).mpr (by omega)
        omega

lemma sliceIdx_lt {q d m i : ℕ} (hd : d ≤ m) (hi : i < m * q + d) :
    sliceIdx q d i < m := by
  unfold sliceIdx
  split_ifs with hlt
  · have : i / (q + 1) < d := (Nat.div_lt_iff_lt_mul (Nat.succ_pos q)).mpr hlt
    omega
  · have hq_pos : 0 < q := by
      by_contra hq0
      have hq : q = 0 := by omega
      subst hq; omega
    have hsplit : m * q + d = d * (q + 1) + (m - d) * q := by
      have := sliceLo_end q d m hd
      unfold sliceLo at this
      simp only [show ¬ m < d by omega, ↓reduceIte] at this
      omega
    have hsub : i - d * (q + 1) < (m - d) * q := by omega
    have hdiv : (i - d * (q + 1)) / q < m - d := (Nat.div_lt_iff_lt_mul hq_pos).mpr hsub
    omega

lemma filter_sliceIdx_eq_Ico {q d m r : ℕ} (hd : d ≤ m) (hr : r < m) :
    (Finset.range (m * q + d)).filter (fun i => sliceIdx q d i = r) =
      Finset.Ico (sliceLo q d r) (sliceLo q d (r + 1)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨hi, heq⟩
    exact (sliceIdx_eq_iff hd hi hr).mp heq
  · rintro ⟨h1, h2⟩
    have hle : sliceLo q d (r + 1) ≤ sliceLo q d m := sliceLo_mono q d (by omega)
    rw [sliceLo_end q d m hd] at hle
    have hi : i < m * q + d := lt_of_lt_of_le h2 hle
    exact ⟨hi, (sliceIdx_eq_iff hd hi hr).mpr ⟨h1, h2⟩⟩

lemma card_filter_sliceIdx {q d m r : ℕ} (hd : d ≤ m) (hr : r < m) :
    ((Finset.range (m * q + d)).filter (fun i => sliceIdx q d i = r)).card =
      if r < d then q + 1 else q := by
  rw [filter_sliceIdx_eq_Ico hd hr, Nat.card_Ico, sliceLo_succ_sub]

/-- Sorted list of elements of `U` ordered by `(atom x).val`. -/
def atomSortedList {n K : ℕ} (U : Finset (Fin n)) (atom : Fin n → Fin K) : List (Fin n) :=
  U.toList.mergeSort (fun x y => decide ((atom x).val ≤ (atom y).val))

lemma atomSortedList_perm {n K : ℕ} (U : Finset (Fin n)) (atom : Fin n → Fin K) :
    (atomSortedList U atom).Perm U.toList :=
  List.mergeSort_perm U.toList _

lemma atomSortedList_nodup {n K : ℕ} (U : Finset (Fin n)) (atom : Fin n → Fin K) :
    (atomSortedList U atom).Nodup :=
  (atomSortedList_perm U atom).nodup_iff.mpr U.nodup_toList

lemma atomSortedList_length {n K : ℕ} (U : Finset (Fin n)) (atom : Fin n → Fin K) :
    (atomSortedList U atom).length = U.card := by
  rw [(atomSortedList_perm U atom).length_eq, Finset.length_toList]

lemma mem_atomSortedList {n K : ℕ} (U : Finset (Fin n)) (atom : Fin n → Fin K) (x : Fin n) :
    x ∈ atomSortedList U atom ↔ x ∈ U := by
  rw [(atomSortedList_perm U atom).mem_iff, Finset.mem_toList]

lemma atomSortedList_mono {n K : ℕ} (U : Finset (Fin n)) (atom : Fin n → Fin K)
    {i j : ℕ} (hi : i < (atomSortedList U atom).length)
    (hj : j < (atomSortedList U atom).length) (hij : i ≤ j) :
    (atom (atomSortedList U atom)[i]).val ≤ (atom (atomSortedList U atom)[j]).val := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_refl _
  · have hpw : (atomSortedList U atom).Pairwise
        (fun x y => decide ((atom x).val ≤ (atom y).val) = true) :=
      List.pairwise_mergeSort
        (le := fun x y => decide ((atom x).val ≤ (atom y).val))
        (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
        (fun a b => by simp; omega)
        U.toList
    have hrel := List.pairwise_iff_getElem.mp hpw i j hi hj hlt
    simpa using hrel

lemma atomSortedList_idxOf_lt {n K : ℕ} (U : Finset (Fin n)) (atom : Fin n → Fin K)
    {x : Fin n} (hx : x ∈ U) :
    (atomSortedList U atom).idxOf x < U.card := by
  rw [← atomSortedList_length U atom]
  exact List.idxOf_lt_length_iff.mpr ((mem_atomSortedList U atom x).mpr hx)

lemma atomSortedList_idxOf_getElem {n K : ℕ} (U : Finset (Fin n)) (atom : Fin n → Fin K)
    {i : ℕ} (hi : i < (atomSortedList U atom).length) :
    (atomSortedList U atom).idxOf (atomSortedList U atom)[i] = i := by
  set L := atomSortedList U atom
  have hmem : L[i] ∈ L := List.getElem_mem hi
  have hlt : L.idxOf L[i] < L.length := List.idxOf_lt_length_iff.mpr hmem
  have hget : L[L.idxOf L[i]] = L[i] := List.getElem_idxOf hlt
  exact ((atomSortedList_nodup U atom).getElem_inj_iff).mp hget

open Classical in
/-- Telescoping bound: at most `K` slices of a sorted list into `Fin K` can be non-monochromatic. -/
lemma atom_mixed_slices_card_le {n K m q d : ℕ} (_hK : 0 < K)
    (U : Finset (Fin n)) (atom : Fin n → Fin K)
    (hd : d ≤ m) (hcard : U.card = m * q + d) :
    let L := atomSortedList U atom
    let isMixed (r : Fin m) : Prop :=
      ∃ i j : ℕ, ∃ (hi : i < L.length) (hj : j < L.length),
        sliceLo q d r.val ≤ i ∧ i < sliceLo q d (r.val + 1) ∧
        sliceLo q d r.val ≤ j ∧ j < sliceLo q d (r.val + 1) ∧
        atom (L.get ⟨i, hi⟩) ≠ atom (L.get ⟨j, hj⟩)
    (Finset.univ.filter isMixed).card ≤ K := by
  intro L isMixed
  have hLdef : (atomSortedList U atom).length = L.length := rfl
  have hLlen : L.length = m * q + d := (atomSortedList_length U atom).trans hcard
  have hlo_le : ∀ k ≤ m, sliceLo q d k ≤ L.length := by
    intro k hk
    rw [hLlen, ← sliceLo_end q d m hd]
    exact sliceLo_mono q d hk
  let jump (r : ℕ) : ℕ :=
    if h : sliceLo q d r < sliceLo q d (r + 1) ∧ sliceLo q d (r + 1) ≤ L.length then
      (atom (L.get ⟨sliceLo q d (r + 1) - 1, by omega⟩)).val -
      (atom (L.get ⟨sliceLo q d r, by omega⟩)).val
    else 0
  have htele : ∀ k (hk : k ≤ m),
      ∑ r ∈ Finset.range k, jump r ≤
        if h : 0 < sliceLo q d k then
          (atom (L.get ⟨sliceLo q d k - 1, by have := hlo_le k hk; omega⟩)).val
        else 0 := by
    intro k hk
    induction k with
    | zero =>
      simp [sliceLo_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk_le : k ≤ m := by omega
      have hih := ih hk_le
      have hle_k1 : sliceLo q d (k + 1) ≤ L.length := hlo_le (k + 1) hk
      by_cases hlt : sliceLo q d k < sliceLo q d (k + 1)
      · have hpos1 : 0 < sliceLo q d (k + 1) := by omega
        simp only [hpos1, ↓reduceDIte]
        have hjump_eq : jump k =
            (atom (L.get ⟨sliceLo q d (k + 1) - 1, by omega⟩)).val -
            (atom (L.get ⟨sliceLo q d k, by omega⟩)).val := by
          simp [jump, hlt, hle_k1]
        rw [hjump_eq]
        by_cases hpos0 : 0 < sliceLo q d k
        · simp only [hpos0, ↓reduceDIte] at hih
          have hmono1 :
              (atom (L.get ⟨sliceLo q d k - 1, by omega⟩)).val ≤
              (atom (L.get ⟨sliceLo q d k, by omega⟩)).val :=
            atomSortedList_mono U atom (by rw [hLdef]; omega) (by rw [hLdef]; omega) (by omega)
          have hmono2 :
              (atom (L.get ⟨sliceLo q d k, by omega⟩)).val ≤
              (atom (L.get ⟨sliceLo q d (k + 1) - 1, by omega⟩)).val :=
            atomSortedList_mono U atom (by rw [hLdef]; omega) (by rw [hLdef]; omega) (by omega)
          omega
        · simp only [hpos0, ↓reduceDIte] at hih
          omega
      · have heq : sliceLo q d (k + 1) = sliceLo q d k :=
          le_antisymm (by omega) (sliceLo_le_succ q d k)
        have hjump0 : jump k = 0 := by simp [jump, hlt]
        rw [hjump0, add_zero]
        by_cases hpos0 : 0 < sliceLo q d k
        · have hpos1 : 0 < sliceLo q d (k + 1) := by omega
          simp only [hpos1, ↓reduceDIte]
          simp only [hpos0, ↓reduceDIte] at hih
          have hget_eq : L.get ⟨sliceLo q d (k + 1) - 1, by omega⟩ =
              L.get ⟨sliceLo q d k - 1, by omega⟩ := by
            congr 1; apply Fin.ext; simp [heq]
          rw [hget_eq]
          exact hih
        · have hnpos1 : ¬ 0 < sliceLo q d (k + 1) := by omega
          simp only [hnpos1, ↓reduceDIte]
          simp only [hpos0, ↓reduceDIte] at hih
          exact hih
  have hsum_le_K : ∑ r ∈ Finset.range m, jump r ≤ K := by
    have h := htele m (le_refl m)
    split_ifs at h with hpos
    · have hltK : (atom (L.get ⟨sliceLo q d m - 1, by have := hlo_le m (le_refl m); omega⟩)).val < K :=
        (atom _).isLt
      omega
    · omega
  have hmixed_ge : ∀ r : Fin m, isMixed r → 1 ≤ jump r.val := by
    intro r ⟨i, j, hi, hj, hi1, hi2, hj1, hj2, hne⟩
    have hlt : sliceLo q d r.val < sliceLo q d (r.val + 1) := by omega
    have hle : sliceLo q d (r.val + 1) ≤ L.length := hlo_le (r.val + 1) (by omega)
    have hjump_eq : jump r.val =
        (atom (L.get ⟨sliceLo q d (r.val + 1) - 1, by omega⟩)).val -
        (atom (L.get ⟨sliceLo q d r.val, by omega⟩)).val := by
      simp [jump, hlt, hle]
    rw [hjump_eq]
    have h1i : (atom (L.get ⟨sliceLo q d r.val, by omega⟩)).val ≤ (atom (L.get ⟨i, hi⟩)).val :=
      atomSortedList_mono U atom (by rw [hLdef]; omega) hi hi1
    have hi2' : (atom (L.get ⟨i, hi⟩)).val ≤ (atom (L.get ⟨sliceLo q d (r.val + 1) - 1, by omega⟩)).val :=
      atomSortedList_mono U atom hi (by rw [hLdef]; omega) (by omega)
    have h1j : (atom (L.get ⟨sliceLo q d r.val, by omega⟩)).val ≤ (atom (L.get ⟨j, hj⟩)).val :=
      atomSortedList_mono U atom (by rw [hLdef]; omega) hj hj1
    have hj2' : (atom (L.get ⟨j, hj⟩)).val ≤ (atom (L.get ⟨sliceLo q d (r.val + 1) - 1, by omega⟩)).val :=
      atomSortedList_mono U atom hj (by rw [hLdef]; omega) (by omega)
    have hval_ne : (atom (L.get ⟨i, hi⟩)).val ≠ (atom (L.get ⟨j, hj⟩)).val :=
      fun heq => hne (Fin.ext heq)
    omega
  have hcard_le : (Finset.univ.filter isMixed).card ≤ ∑ r : Fin m, jump r.val := by
    calc (Finset.univ.filter isMixed).card
        = ∑ _r ∈ Finset.univ.filter isMixed, (1 : ℕ) := by simp
      _ ≤ ∑ r ∈ Finset.univ.filter isMixed, jump r.val :=
          Finset.sum_le_sum fun r hr => hmixed_ge r (Finset.mem_filter.mp hr).2
      _ ≤ ∑ r : Fin m, jump r.val :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hfin_eq : ∑ r : Fin m, jump r.val = ∑ r ∈ Finset.range m, jump r :=
    Fin.sum_univ_eq_sum_range jump m
  omega

/-- Construct an equitable subdivision `vcol' : Fin n → Fin (t * m)` of an equitable
    `vcol : Fin n → Fin t` by sorting each cluster according to `atom a : Fin n → Fin K`
    and slicing it into `m` contiguous equitable blocks. -/
def equitableAtomColor {n t m K : ℕ} (hm : 0 < m)
    (vcol : Fin n → Fin t) (atom : Fin t → Fin n → Fin K)
    (x : Fin n) : Fin (t * m) :=
  let a := vcol x
  let q := n / (t * m)
  let U := vCluster vcol a
  let d := U.card - m * q
  let idx := (atomSortedList U (atom a)).idxOf x
  let r := sliceIdx q d idx
  if h : r < m then
    ⟨a.val * m + r, by
      have ha : a.val + 1 ≤ t := a.isLt
      calc a.val * m + r < a.val * m + m := by omega
        _ = (a.val + 1) * m := by ring
        _ ≤ t * m := Nat.mul_le_mul_right m ha⟩
  else
    ⟨a.val * m, by
      have ha : a.val + 1 ≤ t := a.isLt
      calc a.val * m < (a.val + 1) * m := by nlinarith
        _ ≤ t * m := Nat.mul_le_mul_right m ha⟩

lemma mod3_equitable_cluster_bounds {n t m : ℕ} (_ht : 0 < t) (hm : 0 < m)
    {vcol : Fin n → Fin t} (heq : IsEquitableVcol vcol) (a : Fin t) :
    let q := n / (t * m)
    m * q ≤ (vCluster vcol a).card ∧ (vCluster vcol a).card ≤ m * (q + 1) := by
  intro q
  have hq : q = (n / t) / m := (Nat.div_div_eq_div_mul n t m).symm
  have hlo : m * q ≤ n / t := by
    rw [hq, mul_comm]; exact Nat.div_mul_le_self (n / t) m
  have hhi : n / t < m * (q + 1) := by
    rw [hq, mul_comm]
    exact mod3_lt_div_add_one_mul hm
  have ⟨h1, h2⟩ := heq a
  omega

lemma equitableAtomColor_val_eq {n t m K : ℕ} (ht : 0 < t) (hm : 0 < m)
    {vcol : Fin n → Fin t} (heq : IsEquitableVcol vcol)
    (atom : Fin t → Fin n → Fin K) (x : Fin n) :
    let a := vcol x
    let q := n / (t * m)
    let U := vCluster vcol a
    let d := U.card - m * q
    (equitableAtomColor hm vcol atom x).val =
      a.val * m + sliceIdx q d ((atomSortedList U (atom a)).idxOf x) ∧
    sliceIdx q d ((atomSortedList U (atom a)).idxOf x) < m := by
  intro a q U d
  have ⟨hlo, hhi⟩ := mod3_equitable_cluster_bounds ht hm heq a
  change m * q ≤ U.card at hlo
  change U.card ≤ m * (q + 1) at hhi
  have hmul : m * (q + 1) = m * q + m := by ring
  have hd : d ≤ m := by dsimp only [d]; omega
  have hcard : U.card = m * q + d := by dsimp only [d]; omega
  have hxU : x ∈ U := by simp [U, vCluster, a]
  have hidx : (atomSortedList U (atom a)).idxOf x < m * q + d := by
    rw [← hcard]; exact atomSortedList_idxOf_lt U (atom a) hxU
  have hr : sliceIdx q d ((atomSortedList U (atom a)).idxOf x) < m :=
    sliceIdx_lt hd hidx
  refine ⟨?_, hr⟩
  unfold equitableAtomColor
  simp [a, q, U, d, hr]

lemma equitableAtomColor_proj {n t m K : ℕ} (ht : 0 < t) (hm : 0 < m)
    {vcol : Fin n → Fin t} (heq : IsEquitableVcol vcol)
    (atom : Fin t → Fin n → Fin K) (x : Fin n) :
    (equitableAtomColor hm vcol atom x).val / m = (vcol x).val := by
  have ⟨hval, hr⟩ := equitableAtomColor_val_eq ht hm heq atom x
  rw [hval, mul_comm (vcol x).val m, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]

lemma mod3_div_fiber_card {t m : ℕ} (hm : 0 < m) (a : Fin t) :
    (Finset.univ.filter (fun u : Fin (t * m) => u.val / m = a.val)).card = m := by
  have hbij :
      (Finset.univ.filter (fun u : Fin (t * m) => u.val / m = a.val)).card =
      (Finset.univ : Finset (Fin m)).card := by
    refine Finset.card_bij
      (fun u _ => ⟨u.val % m, Nat.mod_lt u.val hm⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun u1 hu1 u2 hu2 heq => ?_)
      (fun r _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
      have hmod : u1.val % m = u2.val % m := congrArg Fin.val heq
      apply Fin.ext
      have h1 := Nat.div_add_mod u1.val m
      have h2 := Nat.div_add_mod u2.val m
      rw [hu1] at h1
      rw [hu2] at h2
      omega
    · refine ⟨⟨a.val * m + r.val, by
        have ha : a.val + 1 ≤ t := a.isLt
        have hr : r.val < m := r.isLt
        calc a.val * m + r.val < a.val * m + m := by omega
          _ = (a.val + 1) * m := by ring
          _ ≤ t * m := Nat.mul_le_mul_right m ha⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [mul_comm a.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt r.isLt, add_zero]
      · apply Fin.ext
        dsimp only
        rw [mul_comm a.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  simpa using hbij

lemma equitableAtomColor_isEquitable {n t m K : ℕ} (ht : 0 < t) (hm : 0 < m)
    {vcol : Fin n → Fin t} (heq : IsEquitableVcol vcol)
    (atom : Fin t → Fin n → Fin K) :
    IsEquitableVcol (equitableAtomColor hm vcol atom) := by
  intro u
  set q := n / (t * m)
  set a : Fin t := ⟨u.val / m, (Nat.div_lt_iff_lt_mul hm).mpr u.isLt⟩
  set r : ℕ := u.val % m
  have hr : r < m := Nat.mod_lt u.val hm
  have hu_eq : u.val = a.val * m + r := by
    have hdm := Nat.div_add_mod u.val m
    dsimp [a, r]
    rw [mul_comm] at hdm
    omega
  set U := vCluster vcol a
  set d := U.card - m * q
  have ⟨hlo, hhi⟩ := mod3_equitable_cluster_bounds ht hm heq a
  change m * q ≤ U.card at hlo
  change U.card ≤ m * (q + 1) at hhi
  have hmul : m * (q + 1) = m * q + m := by ring
  have hd : d ≤ m := by dsimp only [d]; omega
  have hcard : U.card = m * q + d := by dsimp only [d]; omega
  set L := atomSortedList U (atom a)
  have hLlen : L.length = m * q + d := (atomSortedList_length U (atom a)).trans hcard
  have hbij :
      (vCluster (equitableAtomColor hm vcol atom) u).card =
      ((Finset.range (m * q + d)).filter (fun i => sliceIdx q d i = r)).card := by
    refine Finset.card_bij
      (fun x _ => L.idxOf x)
      (fun x hx => ?_)
      (fun x1 hx1 x2 hx2 hidx => ?_)
      (fun i hi => ?_)
    · simp only [vCluster, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hproj : (vcol x).val = a.val := by
        rw [← equitableAtomColor_proj ht hm heq atom x, hx]
      have hva : vcol x = a := Fin.ext hproj
      have hxU : x ∈ U := by simp [U, vCluster, hva]
      have hlt : L.idxOf x < m * q + d := by rw [← hcard]; exact atomSortedList_idxOf_lt U (atom a) hxU
      have ⟨hval, hr'⟩ := equitableAtomColor_val_eq ht hm heq atom x
      rw [hx, hu_eq] at hval
      simp only [hva] at hval hr'
      change a.val * m + r = a.val * m + sliceIdx q d (L.idxOf x) at hval
      have hs : sliceIdx q d (L.idxOf x) = r := by omega
      simp [hlt, hs]
    · simp only [vCluster, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      have hv1 : vcol x1 = a := Fin.ext (by rw [← equitableAtomColor_proj ht hm heq atom x1, hx1])
      have hx1L : x1 ∈ L := (mem_atomSortedList U (atom a) x1).mpr (by simp [U, vCluster, hv1])
      exact (List.idxOf_inj hx1L).mp hidx
    · simp only [Finset.mem_filter, Finset.mem_range] at hi
      have hiL : i < L.length := by omega
      refine ⟨L[i], ?_, atomSortedList_idxOf_getElem U (atom a) hiL⟩
      have hmemU : L[i] ∈ U := (mem_atomSortedList U (atom a) L[i]).mp (List.getElem_mem hiL)
      have hva : vcol L[i] = a := by simpa [U, vCluster] using hmemU
      have ⟨hval, _⟩ := equitableAtomColor_val_eq ht hm heq atom L[i]
      simp only [hva] at hval
      rw [atomSortedList_idxOf_getElem U (atom a) hiL, hi.2] at hval
      simp only [vCluster, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Fin.ext (by omega)
  rw [hbij, card_filter_sliceIdx hd hr]
  split_ifs <;> omega

open Classical in
lemma equitableAtomColor_impure_card_le {n t m K : ℕ} (ht : 0 < t) (hm : 0 < m) (hK : 0 < K)
    {vcol : Fin n → Fin t} (heq : IsEquitableVcol vcol)
    (atom : Fin t → Fin n → Fin K) (a : Fin t) :
    let vcol' := equitableAtomColor hm vcol atom
    let isImpure (u : Fin (t * m)) : Prop :=
      u.val / m = a.val ∧ ∃ x ∈ vCluster vcol' u, ∃ y ∈ vCluster vcol' u, atom a x ≠ atom a y
    (Finset.univ.filter isImpure).card ≤ K := by
  intro vcol' isImpure
  set q := n / (t * m)
  set U := vCluster vcol a
  set d := U.card - m * q
  have ⟨hlo, hhi⟩ := mod3_equitable_cluster_bounds ht hm heq a
  change m * q ≤ U.card at hlo
  change U.card ≤ m * (q + 1) at hhi
  have hmul : m * (q + 1) = m * q + m := by ring
  have hd : d ≤ m := by dsimp only [d]; omega
  have hcard : U.card = m * q + d := by dsimp only [d]; omega
  set L := atomSortedList U (atom a)
  have hLlen : L.length = m * q + d := (atomSortedList_length U (atom a)).trans hcard
  let isMixed (r : Fin m) : Prop :=
    ∃ i j : ℕ, ∃ (hi : i < L.length) (hj : j < L.length),
      sliceLo q d r.val ≤ i ∧ i < sliceLo q d (r.val + 1) ∧
      sliceLo q d r.val ≤ j ∧ j < sliceLo q d (r.val + 1) ∧
      atom a (L.get ⟨i, hi⟩) ≠ atom a (L.get ⟨j, hj⟩)
  have hle_mixed : (Finset.univ.filter isImpure).card ≤ (Finset.univ.filter isMixed).card := by
    refine Finset.card_le_card_of_injOn (fun u => ⟨u.val % m, Nat.mod_lt u.val hm⟩) ?_ ?_
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rcases hu with ⟨hu_div, x, hx, y, hy, hne⟩
      set r : Fin m := ⟨u.val % m, Nat.mod_lt u.val hm⟩
      have hu_eq : u.val = a.val * m + r.val := by
        have hdm := Nat.div_add_mod u.val m
        rw [hu_div, mul_comm] at hdm
        dsimp [r]; omega
      simp only [vCluster, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      change equitableAtomColor hm vcol atom x = u at hx
      change equitableAtomColor hm vcol atom y = u at hy
      have hxv : vcol x = a := Fin.ext (by rw [← equitableAtomColor_proj ht hm heq atom x, hx, hu_div])
      have hyv : vcol y = a := Fin.ext (by rw [← equitableAtomColor_proj ht hm heq atom y, hy, hu_div])
      have hxU : x ∈ U := by simp [U, vCluster, hxv]
      have hyU : y ∈ U := by simp [U, vCluster, hyv]
      have hi : L.idxOf x < L.length := by rw [hLlen, ← hcard]; exact atomSortedList_idxOf_lt U (atom a) hxU
      have hj : L.idxOf y < L.length := by rw [hLlen, ← hcard]; exact atomSortedList_idxOf_lt U (atom a) hyU
      have ⟨hvalx, _⟩ := equitableAtomColor_val_eq ht hm heq atom x
      have ⟨hvaly, _⟩ := equitableAtomColor_val_eq ht hm heq atom y
      simp only [hxv] at hvalx
      simp only [hyv] at hvaly
      rw [hx, hu_eq] at hvalx
      rw [hy, hu_eq] at hvaly
      change a.val * m + r.val = a.val * m + sliceIdx q d (L.idxOf x) at hvalx
      change a.val * m + r.val = a.val * m + sliceIdx q d (L.idxOf y) at hvaly
      have hsx : sliceIdx q d (L.idxOf x) = r.val := by omega
      have hsy : sliceIdx q d (L.idxOf y) = r.val := by omega
      have ⟨hi1, hi2⟩ := (sliceIdx_eq_iff hd (by omega) r.isLt).mp hsx
      have ⟨hj1, hj2⟩ := (sliceIdx_eq_iff hd (by omega) r.isLt).mp hsy
      refine ⟨L.idxOf x, L.idxOf y, hi, hj, hi1, hi2, hj1, hj2, ?_⟩
      change atom a L[L.idxOf x] ≠ atom a L[L.idxOf y]
      rwa [List.getElem_idxOf hi, List.getElem_idxOf hj]
    · intro u1 hu1 u2 hu2 heq_r
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
      have hmod : u1.val % m = u2.val % m := congrArg Fin.val heq_r
      apply Fin.ext
      have h1 := Nat.div_add_mod u1.val m
      have h2 := Nat.div_add_mod u2.val m
      rw [hu1.1] at h1
      rw [hu2.1] at h2
      omega
  exact le_trans hle_mixed (atom_mixed_slices_card_le hK U (atom a) hd hcard)

open Classical in
/-- Subclusters inside cluster `a` that cut across at least one subset `S a j`. -/
def impureSubclusters {n t m k : ℕ} (vcol' : Fin n → Fin (t * m))
    (S : Fin t → Fin k → Finset (Fin n)) (a : Fin t) : Finset (Fin (t * m)) :=
  Finset.univ.filter (fun u : Fin (t * m) =>
    u.val / m = a.val ∧
    ¬ (∀ j : Fin k, vCluster vcol' u ⊆ S a j ∨ Disjoint (vCluster vcol' u) (S a j)))

/-- Equitable subset-atomisation theorem: given `k` subsets per cluster `S a : Fin k → Finset (Fin n)`,
    produces an equitable subdivision `vcol' : Fin n → Fin (t * m)` such that in each cluster `a`,
    at most `2 ^ k` subclusters cut across any `S a j`, and the total number of vertices in such
    impure subclusters across all clusters is at most `t * 2 ^ k * (n / (t * m) + 1)`. -/
theorem equitableSubsetAtomRefine {n t m k : ℕ} (ht : 0 < t) (hm : 0 < m)
    (vcol : Fin n → Fin t) (heq : IsEquitableVcol vcol)
    (S : Fin t → Fin k → Finset (Fin n)) :
    ∃ vcol' : Fin n → Fin (t * m),
      IsEquitableVcol vcol' ∧
      (∀ x, (vcol' x).val / m = (vcol x).val) ∧
      (∀ a : Fin t, (impureSubclusters vcol' S a).card ≤ 2 ^ k) ∧
      (∀ a : Fin t,
        ∑ u ∈ impureSubclusters vcol' S a, (vCluster vcol' u).card ≤
          2 ^ k * (n / (t * m) + 1)) := by
  let eAtom : (Fin k → Bool) ≃ Fin (2 ^ k) :=
    Fintype.equivFinOfCardEq (by simp)
  let atom : Fin t → Fin n → Fin (2 ^ k) :=
    fun a x => eAtom (fun j => decide (x ∈ S a j))
  let vcol' := equitableAtomColor hm vcol atom
  have hK : 0 < 2 ^ k := by positivity
  have heq' : IsEquitableVcol vcol' := equitableAtomColor_isEquitable ht hm heq atom
  have hproj : ∀ x, (vcol' x).val / m = (vcol x).val :=
    equitableAtomColor_proj ht hm heq atom
  have himpure : ∀ a : Fin t, (impureSubclusters vcol' S a).card ≤ 2 ^ k := by
    intro a
    refine le_trans ?_ (equitableAtomColor_impure_card_le ht hm hK heq atom a)
    refine Finset.card_le_card fun u hu => ?_
    simp only [impureSubclusters, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    refine ⟨hu.1, ?_⟩
    push Not at hu
    rcases hu.2 with ⟨j, hnsub, hndisj⟩
    rw [Finset.not_subset] at hnsub
    rw [Finset.not_disjoint_iff] at hndisj
    rcases hnsub with ⟨x, hxu, hxS⟩
    rcases hndisj with ⟨y, hyu, hyS⟩
    refine ⟨x, hxu, y, hyu, ?_⟩
    intro heq_atom
    have hfun := eAtom.injective heq_atom
    have hj := congrFun hfun j
    simp [hxS, hyS] at hj
  refine ⟨vcol', heq', hproj, himpure, fun a => ?_⟩
  calc ∑ u ∈ impureSubclusters vcol' S a, (vCluster vcol' u).card
      ≤ ∑ _u ∈ impureSubclusters vcol' S a, (n / (t * m) + 1) :=
        Finset.sum_le_sum fun u _ => (heq' u).2
    _ = (impureSubclusters vcol' S a).card * (n / (t * m) + 1) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ k * (n / (t * m) + 1) := Nat.mul_le_mul_right _ (himpure a)

/-- Simple equitable subdivision of `vcol : Fin n → Fin t` into `t * m` equitable clusters
    (without atomising any subsets). -/
lemma equitableSimpleSubdiv {n t m : ℕ} (ht : 0 < t) (hm : 0 < m)
    (vcol : Fin n → Fin t) (heq : IsEquitableVcol vcol) :
    ∃ vcol' : Fin n → Fin (t * m),
      IsEquitableVcol vcol' ∧
      (∀ x, (vcol' x).val / m = (vcol x).val) := by
  let atom : Fin t → Fin n → Fin 1 := fun _ _ => ⟨0, Nat.zero_lt_one⟩
  exact ⟨equitableAtomColor hm vcol atom,
    equitableAtomColor_isEquitable ht hm heq atom,
    equitableAtomColor_proj ht hm heq atom⟩

/-- Single-pair variance lower bound when a witness `(A, B)` is approximated by unions of
    pure subclusters with small impure remainder. -/
lemma bip_witness_variance_lb {n t t' : ℕ}
    (P : Fin n → Fin n → Bool)
    (vcol : Fin n → Fin t) (vcol' : Fin n → Fin t')
    (vproj : Fin t' → Fin t) (_hv : ∀ x, vproj (vcol' x) = vcol x)
    (a b : Fin t) (A B : Finset (Fin n)) (ε : ℝ)
    (hε : 0 < ε)
    (hAU : A ⊆ vCluster vcol a) (hBV : B ⊆ vCluster vcol b)
    (hAcard : ε * ((vCluster vcol a).card : ℝ) ≤ (A.card : ℝ))
    (hBcard : ε * ((vCluster vcol b).card : ℝ) ≤ (B.card : ℝ))
    (hdev : ε < |bipDens P A B - bipDens P (vCluster vcol a) (vCluster vcol b)|)
    (hAimp :
      let Fa := Finset.univ.filter (fun u : Fin t' => vproj u = a)
      let F_A := Fa.filter (fun u => vCluster vcol' u ⊆ A)
      ((A \ F_A.biUnion (vCluster vcol')).card : ℝ) ≤
        (ε ^ 2 / 4) * ((vCluster vcol a).card : ℝ))
    (hBimp :
      let Fb := Finset.univ.filter (fun v : Fin t' => vproj v = b)
      let F_B := Fb.filter (fun v => vCluster vcol' v ⊆ B)
      ((B \ F_B.biUnion (vCluster vcol')).card : ℝ) ≤
        (ε ^ 2 / 4) * ((vCluster vcol b).card : ℝ)) :
    let Fa := Finset.univ.filter (fun u : Fin t' => vproj u = a)
    let Fb := Finset.univ.filter (fun v : Fin t' => vproj v = b)
    (ε ^ 4 / 4) * ((vCluster vcol a).card : ℝ) * ((vCluster vcol b).card : ℝ) ≤
      ∑ u ∈ Fa, ∑ v ∈ Fb,
        ((vCluster vcol' u).card : ℝ) * ((vCluster vcol' v).card : ℝ) *
          (bipDens P (vCluster vcol' u) (vCluster vcol' v) -
           bipDens P (vCluster vcol a) (vCluster vcol b)) ^ 2 := by
  intro Fa Fb
  set U := vCluster vcol a
  set V := vCluster vcol b
  set d := bipDens P U V
  have hUpos : 0 < (U.card : ℝ) := by
    by_contra h
    have h0 : U.card = 0 := by
      have : (U.card : ℝ) ≤ 0 := le_of_not_gt h
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    have hUe : U = ∅ := Finset.card_eq_zero.mp h0
    have hAe : A = ∅ := Finset.subset_empty.mp (hUe ▸ hAU)
    have h1 : bipDens P A B = 0 := by simp [bipDens, hAe, bipSum]
    have h2 : bipDens P U V = 0 := by simp [bipDens, hUe, bipSum]
    dsimp only [d] at hdev
    rw [h1, h2, sub_self, abs_zero] at hdev
    linarith
  have hVpos : 0 < (V.card : ℝ) := by
    by_contra h
    have h0 : V.card = 0 := by
      have : (V.card : ℝ) ≤ 0 := le_of_not_gt h
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    have hVe : V = ∅ := Finset.card_eq_zero.mp h0
    have hBe : B = ∅ := Finset.subset_empty.mp (hVe ▸ hBV)
    have h1 : bipDens P A B = 0 := by simp [bipDens, hBe, bipSum]
    have h2 : bipDens P U V = 0 := by simp [bipDens, hVe, bipSum]
    dsimp only [d] at hdev
    rw [h1, h2, sub_self, abs_zero] at hdev
    linarith
  have hApos : 0 < (A.card : ℝ) := lt_of_lt_of_le (mul_pos hε hUpos) hAcard
  have hBpos : 0 < (B.card : ℝ) := lt_of_lt_of_le (mul_pos hε hVpos) hBcard
  have hABpos : 0 < (A.card : ℝ) * (B.card : ℝ) := mul_pos hApos hBpos
  set F_A := Fa.filter (fun u => vCluster vcol' u ⊆ A)
  set F_B := Fb.filter (fun v => vCluster vcol' v ⊆ B)
  set Ap := F_A.biUnion (vCluster vcol')
  set Bp := F_B.biUnion (vCluster vcol')
  have hAp_sub : Ap ⊆ A := Finset.biUnion_subset.mpr fun u hu => (Finset.mem_filter.mp hu).2
  have hBp_sub : Bp ⊆ B := Finset.biUnion_subset.mpr fun v hv => (Finset.mem_filter.mp hv).2
  have hdisj_v : ∀ s : Finset (Fin t'), (s : Set (Fin t')).PairwiseDisjoint (vCluster vcol') := by
    intro s u1 _ u2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [vCluster, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact hne (hx1.symm.trans hx2)
  have hAp_card : (Ap.card : ℝ) = ∑ u ∈ F_A, ((vCluster vcol' u).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion (hdisj_v F_A)
  have hBp_card : (Bp.card : ℝ) = ∑ v ∈ F_B, ((vCluster vcol' v).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion (hdisj_v F_B)
  have hAp_bipSum : bipSum P Ap Bp = ∑ u ∈ F_A, ∑ v ∈ F_B, bipSum P (vCluster vcol' u) (vCluster vcol' v) := by
    unfold bipSum
    rw [Finset.sum_biUnion (hdisj_v F_A)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hinner : ∀ x ∈ vCluster vcol' u,
        (∑ y ∈ Bp, if P x y then (1 : ℝ) else 0) =
        ∑ v ∈ F_B, ∑ y ∈ vCluster vcol' v, if P x y then (1 : ℝ) else 0 :=
      fun x _ => Finset.sum_biUnion (hdisj_v F_B)
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have hdisc_AB : ε * ((A.card : ℝ) * (B.card : ℝ)) <
      |bipSum P A B - d * ((A.card : ℝ) * (B.card : ℝ))| := by
    have hEq : bipSum P A B - d * ((A.card : ℝ) * (B.card : ℝ)) =
        ((A.card : ℝ) * (B.card : ℝ)) * (bipDens P A B - d) := by
      unfold bipDens
      field_simp [ne_of_gt hABpos]
    rw [hEq, abs_mul, abs_of_pos hABpos]
    nlinarith
  -- Error between `(A, B)` and `(Ap, Bp)`
  set M : ℝ := ((A \ Ap).card : ℝ) * (B.card : ℝ) + (A.card : ℝ) * ((B \ Bp).card : ℝ)
  have hX0 : 0 ≤ bipSum P A B - bipSum P Ap Bp :=
    sub_nonneg.mpr (mod3_bipSum_mono P hAp_sub hBp_sub)
  have hXM : bipSum P A B - bipSum P Ap Bp ≤ M := mod3_bipSum_sub_le P hAp_sub hBp_sub
  have hd0 : 0 ≤ d := mod3_bipDens_nonneg P U V
  have hd1 : d ≤ 1 := mod3_bipDens_le_one P U V
  have hcard_diff :
      (A.card : ℝ) * (B.card : ℝ) - (Ap.card : ℝ) * (Bp.card : ℝ) ≤ M := by
    have hAeq : (A.card : ℝ) = (Ap.card : ℝ) + ((A \ Ap).card : ℝ) := by
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card hAp_sub).symm.trans (add_comm _ _)
    have hBeq : (B.card : ℝ) = (Bp.card : ℝ) + ((B \ Bp).card : ℝ) := by
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card hBp_sub).symm.trans (add_comm _ _)
    have hAp_le : (Ap.card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hAp_sub)
    have hid : (A.card : ℝ) * (B.card : ℝ) - (Ap.card : ℝ) * (Bp.card : ℝ) =
        ((A \ Ap).card : ℝ) * (B.card : ℝ) + (Ap.card : ℝ) * ((B \ Bp).card : ℝ) := by
      rw [hAeq, hBeq]; ring
    rw [hid]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hAp_le (Nat.cast_nonneg _))
  have hcard_diff0 : 0 ≤ (A.card : ℝ) * (B.card : ℝ) - (Ap.card : ℝ) * (Bp.card : ℝ) := by
    have h1 : (Ap.card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hAp_sub)
    have h2 : (Bp.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hBp_sub)
    have hprod := mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hY0 : 0 ≤ d * ((A.card : ℝ) * (B.card : ℝ) - (Ap.card : ℝ) * (Bp.card : ℝ)) :=
    mul_nonneg hd0 hcard_diff0
  have hYM : d * ((A.card : ℝ) * (B.card : ℝ) - (Ap.card : ℝ) * (Bp.card : ℝ)) ≤ M := by
    calc d * ((A.card : ℝ) * (B.card : ℝ) - (Ap.card : ℝ) * (Bp.card : ℝ))
        ≤ 1 * ((A.card : ℝ) * (B.card : ℝ) - (Ap.card : ℝ) * (Bp.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hd1 hcard_diff0
      _ = (A.card : ℝ) * (B.card : ℝ) - (Ap.card : ℝ) * (Bp.card : ℝ) := one_mul _
      _ ≤ M := hcard_diff
  have hM_le : M ≤ (ε / 2) * ((A.card : ℝ) * (B.card : ℝ)) := by
    have h1 : ((A \ Ap).card : ℝ) ≤ (ε / 4) * (A.card : ℝ) := by
      calc ((A \ Ap).card : ℝ) ≤ (ε ^ 2 / 4) * (U.card : ℝ) := hAimp
        _ = (ε / 4) * (ε * (U.card : ℝ)) := by ring
        _ ≤ (ε / 4) * (A.card : ℝ) := mul_le_mul_of_nonneg_left hAcard (by positivity)
    have h2 : ((B \ Bp).card : ℝ) ≤ (ε / 4) * (B.card : ℝ) := by
      calc ((B \ Bp).card : ℝ) ≤ (ε ^ 2 / 4) * (V.card : ℝ) := hBimp
        _ = (ε / 4) * (ε * (V.card : ℝ)) := by ring
        _ ≤ (ε / 4) * (B.card : ℝ) := mul_le_mul_of_nonneg_left hBcard (by positivity)
    calc M = ((A \ Ap).card : ℝ) * (B.card : ℝ) + (A.card : ℝ) * ((B \ Bp).card : ℝ) := rfl
      _ ≤ ((ε / 4) * (A.card : ℝ)) * (B.card : ℝ) + (A.card : ℝ) * ((ε / 4) * (B.card : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
      _ = (ε / 2) * ((A.card : ℝ) * (B.card : ℝ)) := by ring
  have hdiff_abs :
      |(bipSum P A B - d * ((A.card : ℝ) * (B.card : ℝ))) -
       (bipSum P Ap Bp - d * ((Ap.card : ℝ) * (Bp.card : ℝ)))| ≤ M := by
    set X := bipSum P A B - bipSum P Ap Bp
    set Y := d * ((A.card : ℝ) * (B.card : ℝ) - (Ap.card : ℝ) * (Bp.card : ℝ))
    have hXY : (bipSum P A B - d * ((A.card : ℝ) * (B.card : ℝ))) -
        (bipSum P Ap Bp - d * ((Ap.card : ℝ) * (Bp.card : ℝ))) = X - Y := by
      dsimp only [X, Y]; ring
    rw [hXY, abs_le]
    constructor <;> linarith
  have hdisc_pure : (ε / 2) * ((A.card : ℝ) * (B.card : ℝ)) ≤
      |bipSum P Ap Bp - d * ((Ap.card : ℝ) * (Bp.card : ℝ))| := by
    have htri := abs_sub_abs_le_abs_sub
      (bipSum P A B - d * ((A.card : ℝ) * (B.card : ℝ)))
      (bipSum P Ap Bp - d * ((Ap.card : ℝ) * (Bp.card : ℝ)))
    linarith
  -- Express pure discrepancy as weighted sum over `F_A ×ˢ F_B` and apply weighted CS
  set w : Fin t' × Fin t' → ℝ :=
    fun p => ((vCluster vcol' p.1).card : ℝ) * ((vCluster vcol' p.2).card : ℝ)
  set Δ : Fin t' × Fin t' → ℝ :=
    fun p => bipDens P (vCluster vcol' p.1) (vCluster vcol' p.2) - d
  have hsum_w : ∑ p ∈ F_A ×ˢ F_B, w p = (Ap.card : ℝ) * (Bp.card : ℝ) := by
    rw [Finset.sum_product]
    simp only [w, ← Finset.mul_sum, ← Finset.sum_mul, hAp_card, hBp_card]
  have hsum_wΔ : ∑ p ∈ F_A ×ˢ F_B, w p * Δ p =
      bipSum P Ap Bp - d * ((Ap.card : ℝ) * (Bp.card : ℝ)) := by
    have hterm : ∀ p ∈ F_A ×ˢ F_B,
        w p * Δ p = bipSum P (vCluster vcol' p.1) (vCluster vcol' p.2) - d * w p := by
      intro p _
      dsimp only [w, Δ, bipDens]
      by_cases hw : ((vCluster vcol' p.1).card : ℝ) * ((vCluster vcol' p.2).card : ℝ) = 0
      · simp [hw, mod3_bipSum_eq_zero_of_card_mul_zero P _ _ hw]
      · have hcancel := mul_div_cancel₀
          (bipSum P (vCluster vcol' p.1) (vCluster vcol' p.2)) hw
        linarith [show (((vCluster vcol' p.1).card : ℝ) * ((vCluster vcol' p.2).card : ℝ)) *
          (bipSum P (vCluster vcol' p.1) (vCluster vcol' p.2) /
            (((vCluster vcol' p.1).card : ℝ) * ((vCluster vcol' p.2).card : ℝ)) - d) =
          (((vCluster vcol' p.1).card : ℝ) * ((vCluster vcol' p.2).card : ℝ)) *
            (bipSum P (vCluster vcol' p.1) (vCluster vcol' p.2) /
              (((vCluster vcol' p.1).card : ℝ) * ((vCluster vcol' p.2).card : ℝ))) -
          d * (((vCluster vcol' p.1).card : ℝ) * ((vCluster vcol' p.2).card : ℝ)) by ring]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_w,
        Finset.sum_product, hAp_bipSum]
  have hcs := mod3_weighted_cs (F_A ×ˢ F_B) w Δ
    (fun p _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [hsum_w, hsum_wΔ] at hcs
  have hsq_lb : ((ε / 2) * ((A.card : ℝ) * (B.card : ℝ))) ^ 2 ≤
      (bipSum P Ap Bp - d * ((Ap.card : ℝ) * (Bp.card : ℝ))) ^ 2 := by
    rw [← sq_abs (bipSum P Ap Bp - d * ((Ap.card : ℝ) * (Bp.card : ℝ)))]
    exact pow_le_pow_left₀ (by positivity) hdisc_pure 2
  have hApBp_le : (Ap.card : ℝ) * (Bp.card : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by
    linarith
  have hvar_nn : 0 ≤ ∑ p ∈ F_A ×ˢ F_B, w p * Δ p ^ 2 :=
    Finset.sum_nonneg fun p _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)
  have hcs2 : ((ε / 2) * ((A.card : ℝ) * (B.card : ℝ))) ^ 2 ≤
      ((A.card : ℝ) * (B.card : ℝ)) * (∑ p ∈ F_A ×ˢ F_B, w p * Δ p ^ 2) :=
    le_trans hsq_lb (le_trans hcs (mul_le_mul_of_nonneg_right hApBp_le hvar_nn))
  have hvar_FAFB : (ε ^ 2 / 4) * ((A.card : ℝ) * (B.card : ℝ)) ≤
      ∑ p ∈ F_A ×ˢ F_B, w p * Δ p ^ 2 := by
    have : ((A.card : ℝ) * (B.card : ℝ)) * ((ε ^ 2 / 4) * ((A.card : ℝ) * (B.card : ℝ))) ≤
        ((A.card : ℝ) * (B.card : ℝ)) * (∑ p ∈ F_A ×ˢ F_B, w p * Δ p ^ 2) := by
      linarith [show ((ε / 2) * ((A.card : ℝ) * (B.card : ℝ))) ^ 2 =
        ((A.card : ℝ) * (B.card : ℝ)) * ((ε ^ 2 / 4) * ((A.card : ℝ) * (B.card : ℝ))) by ring]
    exact le_of_mul_le_mul_left this hABpos
  have hsub_var : ∑ p ∈ F_A ×ˢ F_B, w p * Δ p ^ 2 ≤
      ∑ u ∈ Fa, ∑ v ∈ Fb, w (u, v) * Δ (u, v) ^ 2 := by
    rw [← Finset.sum_product (f := fun p : Fin t' × Fin t' => w p * Δ p ^ 2)]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (fun p _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _))
  have hε4 : (ε ^ 4 / 4) * (U.card : ℝ) * (V.card : ℝ) ≤
      (ε ^ 2 / 4) * ((A.card : ℝ) * (B.card : ℝ)) := by
    have hAB_ge : ε ^ 2 * ((U.card : ℝ) * (V.card : ℝ)) ≤ (A.card : ℝ) * (B.card : ℝ) := by
      have hm := mul_le_mul hAcard hBcard (by positivity) (Nat.cast_nonneg _)
      calc ε ^ 2 * ((U.card : ℝ) * (V.card : ℝ))
          = (ε * (U.card : ℝ)) * (ε * (V.card : ℝ)) := by ring
        _ ≤ (A.card : ℝ) * (B.card : ℝ) := hm
    have hε2_nn : 0 ≤ ε ^ 2 / 4 := by positivity
    calc (ε ^ 4 / 4) * (U.card : ℝ) * (V.card : ℝ)
        = (ε ^ 2 / 4) * (ε ^ 2 * ((U.card : ℝ) * (V.card : ℝ))) := by ring
      _ ≤ (ε ^ 2 / 4) * ((A.card : ℝ) * (B.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hAB_ge hε2_nn
  exact le_trans hε4 (le_trans hvar_FAFB hsub_var)

/-- Subdivision factor per step of the 2-regularity energy increment. -/
def stepFactor (ε_reg : ℝ) (t : ℕ) : ℕ :=
  max 1 ⌈8 * ((2 ^ (2 * t) : ℕ) : ℝ) / ε_reg ^ 2⌉₊

lemma stepFactor_pos (ε_reg : ℝ) (t : ℕ) : 0 < stepFactor ε_reg t :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

lemma stepFactor_mono (ε_reg : ℝ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    stepFactor ε_reg t₁ ≤ stepFactor ε_reg t₂ := by
  unfold stepFactor
  refine max_le_max (le_refl 1) (Nat.ceil_mono ?_)
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hpow : (2 ^ (2 * t₁) : ℕ) ≤ 2 ^ (2 * t₂) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpowR : ((2 ^ (2 * t₁) : ℕ) : ℝ) ≤ ((2 ^ (2 * t₂) : ℕ) : ℝ) := Nat.cast_le.mpr hpow
  linarith

lemma stepFactor_ge_bound {ε_reg : ℝ} (t : ℕ) :
    8 * ((2 ^ (2 * t) : ℕ) : ℝ) / ε_reg ^ 2 ≤ (stepFactor ε_reg t : ℝ) := by
  have h1 : (⌈8 * ((2 ^ (2 * t) : ℕ) : ℝ) / ε_reg ^ 2⌉₊ : ℝ) ≤ (stepFactor ε_reg t : ℝ) :=
    Nat.cast_le.mpr (le_max_right _ _)
  exact le_trans (Nat.le_ceil _) h1

open Classical in
/-- Set of cluster pairs `(a, b)` for which some pair-color `α` fails `IsBipReg ... ε_reg`. -/
def badBipPairs {n t ℓ : ℕ} (vcol : Fin n → Fin t) (pcol : Fin n → Fin n → Fin ℓ)
    (ε_reg : ℝ) : Finset (Fin t × Fin t) :=
  Finset.univ.filter (fun p : Fin t × Fin t =>
    ∃ α : Fin ℓ, ¬ IsBipReg (fun x y => decide (pcol x y = α))
      (vCluster vcol p.1) (vCluster vcol p.2) ε_reg)

/-- Single energy2 increment step: if more than `ε_bad * t^2` cluster pairs have some
    irregular color graph, then equitable atomisation with `m = stepFactor ε_reg t` increases
    `energy2` by at least `ε_bad * ε_reg^4 / 8`. -/
theorem energy2_increment_step {n t ℓ : ℕ} (ht : 0 < t)
    (vcol : Fin n → Fin t) (pcol : Fin n → Fin n → Fin ℓ)
    (heq : IsEquitableVcol vcol)
    {ε_bad ε_reg : ℝ} (hε_bad : 0 < ε_bad) (hε_reg : 0 < ε_reg)
    (hn : max (4 * t) (t * stepFactor ε_reg t) ≤ n)
    (hbad : ε_bad * (t : ℝ) ^ 2 < ((badBipPairs vcol pcol ε_reg).card : ℝ)) :
    let m := stepFactor ε_reg t
    ∃ vcol' : Fin n → Fin (t * m),
      IsEquitableVcol vcol' ∧
      (∀ x, (vcol' x).val / m = (vcol x).val) ∧
      energy2 vcol pcol + ε_bad * ε_reg ^ 4 / 8 ≤ energy2 vcol' pcol := by
  classical
  intro m
  have hm : 0 < m := stepFactor_pos ε_reg t
  have hwit : ∀ p : Fin t × Fin t, p ∈ badBipPairs vcol pcol ε_reg →
      ∃ (α : Fin ℓ) (A B : Finset (Fin n)),
        A ⊆ vCluster vcol p.1 ∧ B ⊆ vCluster vcol p.2 ∧
        ε_reg * ((vCluster vcol p.1).card : ℝ) ≤ (A.card : ℝ) ∧
        ε_reg * ((vCluster vcol p.2).card : ℝ) ≤ (B.card : ℝ) ∧
        ε_reg < |bipDens (fun x y => decide (pcol x y = α)) A B -
                 bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol p.1) (vCluster vcol p.2)| := by
    intro p hp
    simp only [badBipPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨α, hnot⟩
    unfold IsBipReg at hnot
    push Not at hnot
    rcases hnot with ⟨A, hA, B, hB, hAc, hBc, hdev⟩
    exact ⟨α, A, B, hA, hB, hAc, hBc, hdev⟩
  let witA (a b : Fin t) : Finset (Fin n) :=
    if h : (a, b) ∈ badBipPairs vcol pcol ε_reg then
      (hwit (a, b) h).choose_spec.choose
    else ∅
  let witB (a b : Fin t) : Finset (Fin n) :=
    if h : (a, b) ∈ badBipPairs vcol pcol ε_reg then
      (hwit (a, b) h).choose_spec.choose_spec.choose
    else ∅
  let S (a : Fin t) (j : Fin (2 * t)) : Finset (Fin n) :=
    if h : j.val < t then witA a ⟨j.val, h⟩
    else witB ⟨j.val - t, by omega⟩ a
  obtain ⟨vcol', heq', hproj, _, himp_sum⟩ :=
    equitableSubsetAtomRefine ht hm vcol heq S
  refine ⟨vcol', heq', hproj, ?_⟩
  let vproj : Fin (t * m) → Fin t :=
    fun u => ⟨u.val / m, (Nat.div_lt_iff_lt_mul hm).mpr u.isLt⟩
  have hvproj : ∀ x, vproj (vcol' x) = vcol x := fun x => Fin.ext (hproj x)
  have h4t : 4 * t ≤ n := le_trans (le_max_left _ _) hn
  have htm_n : t * m ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnt_ge_m : m ≤ n / t := (Nat.le_div_iff_mul_le ht).mpr (by rw [mul_comm]; exact htm_n)
  have himp_bound : ∀ a : Fin t,
      (((2 ^ (2 * t) : ℕ) * (n / (t * m) + 1) : ℕ) : ℝ) ≤
        (ε_reg ^ 2 / 4) * ((vCluster vcol a).card : ℝ) := by
    intro a
    set K : ℝ := ((2 ^ (2 * t) : ℕ) : ℝ)
    have hK_nn : 0 ≤ K := Nat.cast_nonneg _
    have hm_ge : 8 * K / ε_reg ^ 2 ≤ (m : ℝ) := stepFactor_ge_bound t
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hε2_pos : 0 < ε_reg ^ 2 := sq_pos_of_pos hε_reg
    have hK_div_m : K / (m : ℝ) ≤ ε_reg ^ 2 / 8 := by
      rw [div_le_iff₀ hm_pos]
      have h1 : 8 * K ≤ (m : ℝ) * ε_reg ^ 2 := (div_le_iff₀ hε2_pos).mp hm_ge
      linarith
    have hnt_ge : 8 * K / ε_reg ^ 2 ≤ ((n / t : ℕ) : ℝ) :=
      le_trans hm_ge (Nat.cast_le.mpr hnt_ge_m)
    have hK_le : K ≤ (ε_reg ^ 2 / 8) * ((n / t : ℕ) : ℝ) := by
      have h1 : 8 * K ≤ ((n / t : ℕ) : ℝ) * ε_reg ^ 2 := (div_le_iff₀ hε2_pos).mp hnt_ge
      linarith
    have hq_le : ((n / (t * m) : ℕ) : ℝ) ≤ ((n / t : ℕ) : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      have hnat : (n / (t * m)) * m ≤ n / t := by
        rw [← Nat.div_div_eq_div_mul]; exact Nat.div_mul_le_self (n / t) m
      exact_mod_cast hnat
    have hKq : K * ((n / (t * m) : ℕ) : ℝ) ≤ (ε_reg ^ 2 / 8) * ((n / t : ℕ) : ℝ) := by
      calc K * ((n / (t * m) : ℕ) : ℝ)
          ≤ K * (((n / t : ℕ) : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_left hq_le hK_nn
        _ = (K / (m : ℝ)) * ((n / t : ℕ) : ℝ) := by ring
        _ ≤ (ε_reg ^ 2 / 8) * ((n / t : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hK_div_m (Nat.cast_nonneg _)
    have hUa : ((n / t : ℕ) : ℝ) ≤ ((vCluster vcol a).card : ℝ) := Nat.cast_le.mpr (heq a).1
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc K * (((n / (t * m) : ℕ) : ℝ) + 1)
        = K * ((n / (t * m) : ℕ) : ℝ) + K := by ring
      _ ≤ (ε_reg ^ 2 / 8) * ((n / t : ℕ) : ℝ) + (ε_reg ^ 2 / 8) * ((n / t : ℕ) : ℝ) := by
          linarith
      _ = (ε_reg ^ 2 / 4) * ((n / t : ℕ) : ℝ) := by ring
      _ ≤ (ε_reg ^ 2 / 4) * ((vCluster vcol a).card : ℝ) :=
          mul_le_mul_of_nonneg_left hUa (by positivity)
  have hsdiff_le : ∀ (a : Fin t) (j : Fin (2 * t)), S a j ⊆ vCluster vcol a →
      let Fa := Finset.univ.filter (fun u : Fin (t * m) => vproj u = a)
      let F_sub := Fa.filter (fun u => vCluster vcol' u ⊆ S a j)
      ((S a j \ F_sub.biUnion (vCluster vcol')).card : ℝ) ≤
        (ε_reg ^ 2 / 4) * ((vCluster vcol a).card : ℝ) := by
    intro a j hSsub Fa F_sub
    have hcov : S a j \ F_sub.biUnion (vCluster vcol') ⊆
        (impureSubclusters vcol' S a).biUnion (vCluster vcol') := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rcases hx with ⟨hxS, hxnot⟩
      have hxv : vcol x = a := by
        have := hSsub hxS
        simpa [vCluster] using this
      set u := vcol' x
      have hu_div : u.val / m = a.val := by rw [hproj x, hxv]
      have hu_Fa : u ∈ Fa := by simp [Fa, vproj, Fin.ext_iff, hu_div]
      have hxu : x ∈ vCluster vcol' u := by simp [vCluster, u]
      have hnsub : ¬ vCluster vcol' u ⊆ S a j := by
        intro hsub
        apply hxnot
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨hu_Fa, hsub⟩, hxu⟩
      have hndisj : ¬ Disjoint (vCluster vcol' u) (S a j) := by
        rw [Finset.not_disjoint_iff]
        exact ⟨x, hxu, hxS⟩
      have hu_Imp : u ∈ impureSubclusters vcol' S a := by
        simp only [impureSubclusters, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hu_div, fun hall => (hall j).elim hnsub hndisj⟩
      exact Finset.mem_biUnion.mpr ⟨u, hu_Imp, hxu⟩
    have hcard_nat : (S a j \ F_sub.biUnion (vCluster vcol')).card ≤
        2 ^ (2 * t) * (n / (t * m) + 1) :=
      le_trans (Finset.card_le_card hcov) (le_trans Finset.card_biUnion_le (himp_sum a))
    exact le_trans (Nat.cast_le.mpr hcard_nat) (himp_bound a)
  have hvar_eq := energy2_sub_eq_variance vcol vcol' vproj hvproj pcol
  have hreidx :
      (∑ a' : Fin (t * m), ∑ b' : Fin (t * m), ∑ α : Fin ℓ,
        ((vCluster vcol' a').card : ℝ) * ((vCluster vcol' b').card : ℝ) *
          (bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol' a') (vCluster vcol' b') -
           bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol (vproj a')) (vCluster vcol (vproj b'))) ^ 2) =
      ∑ p : Fin t × Fin t,
        ∑ α : Fin ℓ,
          ∑ u ∈ Finset.univ.filter (fun u : Fin (t * m) => vproj u = p.1),
            ∑ v ∈ Finset.univ.filter (fun v : Fin (t * m) => vproj v = p.2),
              ((vCluster vcol' u).card : ℝ) * ((vCluster vcol' v).card : ℝ) *
                (bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol' u) (vCluster vcol' v) -
                 bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol p.1) (vCluster vcol p.2)) ^ 2 := by
    rw [Fintype.sum_prod_type, mod3_sum_fiber_pair vproj]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rw [hu, hv]
  have hnt_lb : (3 / 4 : ℝ) * ((n : ℝ) / (t : ℝ)) ≤ ((n / t : ℕ) : ℝ) := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hdiv : n < (n / t + 1) * t := mod3_lt_div_add_one_mul ht
    have hdivR : (n : ℝ) < (((n / t : ℕ) : ℝ) + 1) * (t : ℝ) := by exact_mod_cast hdiv
    have h4tR : 4 * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4t
    have hmul_lb : (3 / 4 : ℝ) * (n : ℝ) ≤ ((n / t : ℕ) : ℝ) * (t : ℝ) := by linarith
    calc (3 / 4 : ℝ) * ((n : ℝ) / (t : ℝ))
        = ((3 / 4 : ℝ) * (n : ℝ)) / (t : ℝ) := by ring
      _ ≤ (((n / t : ℕ) : ℝ) * (t : ℝ)) / (t : ℝ) :=
          div_le_div_of_nonneg_right hmul_lb (le_of_lt ht_pos)
      _ = ((n / t : ℕ) : ℝ) := mul_div_cancel_right₀ _ (ne_of_gt ht_pos)
  have hpair_lb : ∀ p ∈ badBipPairs vcol pcol ε_reg,
      (ε_reg ^ 4 / 8) * ((n : ℝ) / (t : ℝ)) ^ 2 ≤
      ∑ α : Fin ℓ,
        ∑ u ∈ Finset.univ.filter (fun u : Fin (t * m) => vproj u = p.1),
          ∑ v ∈ Finset.univ.filter (fun v : Fin (t * m) => vproj v = p.2),
            ((vCluster vcol' u).card : ℝ) * ((vCluster vcol' v).card : ℝ) *
              (bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol' u) (vCluster vcol' v) -
               bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol p.1) (vCluster vcol p.2)) ^ 2 := by
    intro p hp
    rcases p with ⟨a, b⟩
    set α := (hwit (a, b) hp).choose
    set A := (hwit (a, b) hp).choose_spec.choose
    set B := (hwit (a, b) hp).choose_spec.choose_spec.choose
    have hspec := (hwit (a, b) hp).choose_spec.choose_spec.choose_spec
    rcases hspec with ⟨hAU, hBV, hAc, hBc, hdev⟩
    have hAeq : S a ⟨b.val, by omega⟩ = A := by
      simp [S, b.isLt, witA, hp, A]
    have hBeq : S b ⟨t + a.val, by omega⟩ = B := by
      have hnt : ¬ t + a.val < t := by omega
      have hsub : t + a.val - t = a.val := by omega
      simp [S, hnt, hsub, witB, hp, B]
    have hAimp := hsdiff_le a ⟨b.val, by omega⟩ (by rw [hAeq]; exact hAU)
    rw [hAeq] at hAimp
    have hBimp := hsdiff_le b ⟨t + a.val, by omega⟩ (by rw [hBeq]; exact hBV)
    rw [hBeq] at hBimp
    have hsingle := bip_witness_variance_lb (fun x y => decide (pcol x y = α))
      vcol vcol' vproj hvproj a b A B ε_reg hε_reg hAU hBV hAc hBc hdev hAimp hBimp
    have hdrop :
        ∑ u ∈ Finset.univ.filter (fun u : Fin (t * m) => vproj u = a),
          ∑ v ∈ Finset.univ.filter (fun v : Fin (t * m) => vproj v = b),
            ((vCluster vcol' u).card : ℝ) * ((vCluster vcol' v).card : ℝ) *
              (bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol' u) (vCluster vcol' v) -
               bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol a) (vCluster vcol b)) ^ 2 ≤
        ∑ α' : Fin ℓ,
          ∑ u ∈ Finset.univ.filter (fun u : Fin (t * m) => vproj u = a),
            ∑ v ∈ Finset.univ.filter (fun v : Fin (t * m) => vproj v = b),
              ((vCluster vcol' u).card : ℝ) * ((vCluster vcol' v).card : ℝ) *
                (bipDens (fun x y => decide (pcol x y = α')) (vCluster vcol' u) (vCluster vcol' v) -
                 bipDens (fun x y => decide (pcol x y = α')) (vCluster vcol a) (vCluster vcol b)) ^ 2 :=
      Finset.single_le_sum
        (f := fun α' : Fin ℓ =>
          ∑ u ∈ Finset.univ.filter (fun u : Fin (t * m) => vproj u = a),
            ∑ v ∈ Finset.univ.filter (fun v : Fin (t * m) => vproj v = b),
              ((vCluster vcol' u).card : ℝ) * ((vCluster vcol' v).card : ℝ) *
                (bipDens (fun x y => decide (pcol x y = α')) (vCluster vcol' u) (vCluster vcol' v) -
                 bipDens (fun x y => decide (pcol x y = α')) (vCluster vcol a) (vCluster vcol b)) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _))
        (Finset.mem_univ α)
    have hUa : (3 / 4 : ℝ) * ((n : ℝ) / (t : ℝ)) ≤ ((vCluster vcol a).card : ℝ) :=
      le_trans hnt_lb (Nat.cast_le.mpr (heq a).1)
    have hUb : (3 / 4 : ℝ) * ((n : ℝ) / (t : ℝ)) ≤ ((vCluster vcol b).card : ℝ) :=
      le_trans hnt_lb (Nat.cast_le.mpr (heq b).1)
    have hprod_lb : (1 / 2 : ℝ) * ((n : ℝ) / (t : ℝ)) ^ 2 ≤
        ((vCluster vcol a).card : ℝ) * ((vCluster vcol b).card : ℝ) := by
      have h916 : ((3 / 4 : ℝ) * ((n : ℝ) / (t : ℝ))) * ((3 / 4 : ℝ) * ((n : ℝ) / (t : ℝ))) ≤
          ((vCluster vcol a).card : ℝ) * ((vCluster vcol b).card : ℝ) :=
        mul_le_mul hUa hUb (by positivity) (Nat.cast_nonneg _)
      have hsq : (1 / 2 : ℝ) * ((n : ℝ) / (t : ℝ)) ^ 2 ≤
          ((3 / 4 : ℝ) * ((n : ℝ) / (t : ℝ))) * ((3 / 4 : ℝ) * ((n : ℝ) / (t : ℝ))) := by
        have hnn : 0 ≤ ((n : ℝ) / (t : ℝ)) ^ 2 := sq_nonneg _
        linarith [show ((3 / 4 : ℝ) * ((n : ℝ) / (t : ℝ))) * ((3 / 4 : ℝ) * ((n : ℝ) / (t : ℝ))) =
          (9 / 16 : ℝ) * ((n : ℝ) / (t : ℝ)) ^ 2 by ring]
      exact le_trans hsq h916
    have hfinal : (ε_reg ^ 4 / 8) * ((n : ℝ) / (t : ℝ)) ^ 2 ≤
        (ε_reg ^ 4 / 4) * ((vCluster vcol a).card : ℝ) * ((vCluster vcol b).card : ℝ) := by
      have hε4_nn : 0 ≤ ε_reg ^ 4 / 4 := by positivity
      calc (ε_reg ^ 4 / 8) * ((n : ℝ) / (t : ℝ)) ^ 2
          = (ε_reg ^ 4 / 4) * ((1 / 2 : ℝ) * ((n : ℝ) / (t : ℝ)) ^ 2) := by ring
        _ ≤ (ε_reg ^ 4 / 4) * (((vCluster vcol a).card : ℝ) * ((vCluster vcol b).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod_lb hε4_nn
        _ = (ε_reg ^ 4 / 4) * ((vCluster vcol a).card : ℝ) * ((vCluster vcol b).card : ℝ) := by ring
    exact le_trans hfinal (le_trans hsingle hdrop)
  -- Sum over all bad pairs and divide by `n^2`
  have hsum_lb :
      ((badBipPairs vcol pcol ε_reg).card : ℝ) * ((ε_reg ^ 4 / 8) * ((n : ℝ) / (t : ℝ)) ^ 2) ≤
      ∑ a' : Fin (t * m), ∑ b' : Fin (t * m), ∑ α : Fin ℓ,
        ((vCluster vcol' a').card : ℝ) * ((vCluster vcol' b').card : ℝ) *
          (bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol' a') (vCluster vcol' b') -
           bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol (vproj a')) (vCluster vcol (vproj b'))) ^ 2 := by
    rw [hreidx]
    calc ((badBipPairs vcol pcol ε_reg).card : ℝ) * ((ε_reg ^ 4 / 8) * ((n : ℝ) / (t : ℝ)) ^ 2)
        = ∑ _p ∈ badBipPairs vcol pcol ε_reg, ((ε_reg ^ 4 / 8) * ((n : ℝ) / (t : ℝ)) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ badBipPairs vcol pcol ε_reg,
            ∑ α : Fin ℓ,
              ∑ u ∈ Finset.univ.filter (fun u : Fin (t * m) => vproj u = p.1),
                ∑ v ∈ Finset.univ.filter (fun v : Fin (t * m) => vproj v = p.2),
                  ((vCluster vcol' u).card : ℝ) * ((vCluster vcol' v).card : ℝ) *
                    (bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol' u) (vCluster vcol' v) -
                     bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol p.1) (vCluster vcol p.2)) ^ 2 :=
          Finset.sum_le_sum hpair_lb
      _ ≤ ∑ p : Fin t × Fin t,
            ∑ α : Fin ℓ,
              ∑ u ∈ Finset.univ.filter (fun u : Fin (t * m) => vproj u = p.1),
                ∑ v ∈ Finset.univ.filter (fun v : Fin (t * m) => vproj v = p.2),
                  ((vCluster vcol' u).card : ℝ) * ((vCluster vcol' v).card : ℝ) *
                    (bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol' u) (vCluster vcol' v) -
                     bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol p.1) (vCluster vcol p.2)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ =>
                mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _))
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt ht)
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have hgain : ε_bad * ε_reg ^ 4 / 8 ≤ energy2 vcol' pcol - energy2 vcol pcol := by
    rw [hvar_eq, le_div_iff₀ hn2_pos]
    have hmul : (ε_bad * (t : ℝ) ^ 2) * ((ε_reg ^ 4 / 8) * ((n : ℝ) / (t : ℝ)) ^ 2) ≤
        ((badBipPairs vcol pcol ε_reg).card : ℝ) * ((ε_reg ^ 4 / 8) * ((n : ℝ) / (t : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_right (le_of_lt hbad) (by positivity)
    have hsimp : (ε_bad * (t : ℝ) ^ 2) * ((ε_reg ^ 4 / 8) * ((n : ℝ) / (t : ℝ)) ^ 2) =
        (ε_bad * ε_reg ^ 4 / 8) * (n : ℝ) ^ 2 := by
      field_simp [ht_ne]
    linarith
  linarith

end EquitableAtomisation

/-
## Part 3: Multi-Graph 2-Regularity Refining an Existing Equipartition (`multigraph_regularity2`)
-/

section MultigraphRegularity2

/-- Iterated upper bound on the number of clusters after `k` steps of `stepFactor`. -/
def tTower (ε_reg : ℝ) : ℕ → ℕ → ℕ
  | t, 0 => t
  | t, k + 1 => tTower ε_reg (t * stepFactor ε_reg t) k

lemma tTower_le_self (ε_reg : ℝ) (t k : ℕ) : t ≤ tTower ε_reg t k := by
  induction k generalizing t with
  | zero => exact le_refl t
  | succ k ih =>
    simp only [tTower]
    have h1 : t ≤ t * stepFactor ε_reg t :=
      Nat.le_mul_of_pos_right t (stepFactor_pos ε_reg t)
    exact le_trans h1 (ih (t * stepFactor ε_reg t))

lemma tTower_mono_t (ε_reg : ℝ) (k : ℕ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    tTower ε_reg t₁ k ≤ tTower ε_reg t₂ k := by
  induction k generalizing t₁ t₂ with
  | zero => exact h
  | succ k ih =>
    simp only [tTower]
    exact ih (Nat.mul_le_mul h (stepFactor_mono ε_reg h))

/-- Maximum number of energy2 increment iterations. -/
def reg2_steps (ε_bad ε_reg : ℝ) : ℕ :=
  ⌈8 / (ε_bad * ε_reg ^ 4)⌉₊ + 1

/-- Explicit cluster-count upper bound for `multigraph_regularity2`. -/
def reg2_M (t_in m_min : ℕ) (ε_bad ε_reg : ℝ) : ℕ :=
  tTower ε_reg (t_in * m_min) (reg2_steps ε_bad ε_reg)

/-- Explicit vertex-count threshold `N0` for `multigraph_regularity2`. -/
def reg2_N (t_in m_min : ℕ) (ε_bad ε_reg : ℝ) : ℕ :=
  let M := reg2_M t_in m_min ε_bad ε_reg
  max (4 * M) (M * stepFactor ε_reg M)

lemma reg2_M_mono_t {t₁ t₂ m_min : ℕ} (h : t₁ ≤ t₂) (ε_bad ε_reg : ℝ) :
    reg2_M t₁ m_min ε_bad ε_reg ≤ reg2_M t₂ m_min ε_bad ε_reg :=
  tTower_mono_t ε_reg _ (Nat.mul_le_mul_right m_min h)

lemma reg2_N_mono_t {t₁ t₂ m_min : ℕ} (h : t₁ ≤ t₂) (ε_bad ε_reg : ℝ) :
    reg2_N t₁ m_min ε_bad ε_reg ≤ reg2_N t₂ m_min ε_bad ε_reg := by
  have hM := reg2_M_mono_t (m_min := m_min) h ε_bad ε_reg
  unfold reg2_N
  exact max_le_max (Nat.mul_le_mul_left 4 hM) (Nat.mul_le_mul hM (stepFactor_mono ε_reg hM))

lemma mod3_cast_vcol_equitable {n a b : ℕ} (h : a = b)
    (vcol : Fin n → Fin a) (heq : IsEquitableVcol vcol) :
    IsEquitableVcol (fun x => Fin.cast h (vcol x)) := by
  subst h; exact heq

lemma mod3_cast_vcol_energy2 {n a b ℓ : ℕ} (h : a = b)
    (vcol : Fin n → Fin a) (pcol : Fin n → Fin n → Fin ℓ) :
    energy2 (fun x => Fin.cast h (vcol x)) pcol = energy2 vcol pcol := by
  subst h; rfl

lemma mod3_cast_vcol_badBipPairs {n a b ℓ : ℕ} (h : a = b)
    (vcol : Fin n → Fin a) (pcol : Fin n → Fin n → Fin ℓ) (ε_reg : ℝ) :
    (badBipPairs (fun x => Fin.cast h (vcol x)) pcol ε_reg).card =
      (badBipPairs vcol pcol ε_reg).card := by
  subst h; rfl

/-- Bounded iteration of the 2-regularity energy increment for `k` steps. -/
lemma multigraph_reg2_loop (ε_bad ε_reg : ℝ) (hε_bad : 0 < ε_bad) (hε_reg : 0 < ε_reg) :
    ∀ (k : ℕ) {n t ℓ : ℕ} (_ht : 0 < t)
      (vcol : Fin n → Fin t) (pcol : Fin n → Fin n → Fin ℓ)
      (_heq : IsEquitableVcol vcol)
      (_hn : max (4 * tTower ε_reg t k)
                 (tTower ε_reg t k * stepFactor ε_reg (tTower ε_reg t k)) ≤ n),
      (∃ m : ℕ, 1 ≤ m ∧ t * m ≤ tTower ε_reg t k ∧
        ∃ vcol' : Fin n → Fin (t * m),
          IsEquitableVcol vcol' ∧
          (∀ x, (vcol' x).val / m = (vcol x).val) ∧
          ((badBipPairs vcol' pcol ε_reg).card : ℝ) ≤ ε_bad * ((t * m : ℕ) : ℝ) ^ 2)
      ∨
      (∃ m : ℕ, 1 ≤ m ∧ t * m ≤ tTower ε_reg t k ∧
        ∃ vcol' : Fin n → Fin (t * m),
          IsEquitableVcol vcol' ∧
          (∀ x, (vcol' x).val / m = (vcol x).val) ∧
          energy2 vcol pcol + (k : ℝ) * (ε_bad * ε_reg ^ 4 / 8) ≤ energy2 vcol' pcol) := by
  intro k
  induction k with
  | zero =>
    intro n t ℓ _ht vcol pcol heq _hn
    right
    refine ⟨1, le_refl 1, by simp [tTower], fun x => Fin.cast (Nat.mul_one t).symm (vcol x), ?_, ?_, ?_⟩
    · exact mod3_cast_vcol_equitable (Nat.mul_one t).symm vcol heq
    · intro x; simp
    · rw [mod3_cast_vcol_energy2]; simp
  | succ k ih =>
    intro n t ℓ ht vcol pcol heq hn
    by_cases hgood : ((badBipPairs vcol pcol ε_reg).card : ℝ) ≤ ε_bad * (t : ℝ) ^ 2
    · left
      refine ⟨1, le_refl 1, ?_, fun x => Fin.cast (Nat.mul_one t).symm (vcol x), ?_, ?_, ?_⟩
      · simpa using tTower_le_self ε_reg t (k + 1)
      · exact mod3_cast_vcol_equitable (Nat.mul_one t).symm vcol heq
      · intro x; simp
      · rw [mod3_cast_vcol_badBipPairs]
        simpa using hgood
    · push Not at hgood
      set m1 := stepFactor ε_reg t
      have hm1 : 0 < m1 := stepFactor_pos ε_reg t
      have ht_le_T : t ≤ tTower ε_reg t (k + 1) := tTower_le_self ε_reg t (k + 1)
      have hn_step : max (4 * t) (t * m1) ≤ n := by
        refine le_trans ?_ hn
        exact max_le_max (Nat.mul_le_mul_left 4 ht_le_T)
          (Nat.mul_le_mul ht_le_T (stepFactor_mono ε_reg ht_le_T))
      obtain ⟨vcol1, heq1, hproj1, hgain1⟩ :=
        energy2_increment_step ht vcol pcol heq hε_bad hε_reg hn_step hgood
      have ht1 : 0 < t * m1 := Nat.mul_pos ht hm1
      have hih := ih ht1 vcol1 pcol heq1 (by simpa only [tTower] using hn)
      rcases hih with ⟨m2, hm2, htm2, vcol2, heq2, hproj2, hbad2⟩ |
                      ⟨m2, hm2, htm2, vcol2, heq2, hproj2, hgain2⟩
      · left
        have hassoc : t * m1 * m2 = t * (m1 * m2) := mul_assoc t m1 m2
        refine ⟨m1 * m2, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (ne_of_gt hm1) (by omega)),
          by simpa only [tTower, ← hassoc] using htm2,
          fun x => Fin.cast hassoc (vcol2 x),
          mod3_cast_vcol_equitable hassoc vcol2 heq2, ?_, ?_⟩
        · intro x
          simp only [Fin.val_cast]
          rw [mul_comm m1 m2, ← Nat.div_div_eq_div_mul, hproj2 x, hproj1 x]
        · rw [mod3_cast_vcol_badBipPairs]
          simpa only [← hassoc] using hbad2
      · right
        have hassoc : t * m1 * m2 = t * (m1 * m2) := mul_assoc t m1 m2
        refine ⟨m1 * m2, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (ne_of_gt hm1) (by omega)),
          by simpa only [tTower, ← hassoc] using htm2,
          fun x => Fin.cast hassoc (vcol2 x),
          mod3_cast_vcol_equitable hassoc vcol2 heq2, ?_, ?_⟩
        · intro x
          simp only [Fin.val_cast]
          rw [mul_comm m1 m2, ← Nat.div_div_eq_div_mul, hproj2 x, hproj1 x]
        · rw [mod3_cast_vcol_energy2]
          push_cast
          linarith

/-- Multi-Graph 2-Regularity refining an existing equitable vertex partition:
    for every `n ≥ reg2_N t_in m_min ε_bad ε_reg`, every equitable `vcol : Fin n → Fin t_in`,
    and every `pcol : Fin n → Fin n → Fin ℓ`, there exists an equitable subdivision
    `vcol' : Fin n → Fin (t_in * m)` with `m_min ≤ m`, `t_in * m ≤ reg2_M t_in m_min ε_bad ε_reg`,
    such that all but at most `ε_bad * (t_in * m)^2` cluster pairs are `ε_reg`-regular
    in EVERY color `α : Fin ℓ`. -/
theorem multigraph_regularity2_explicit {n t_in ℓ m_min : ℕ}
    (ht : 0 < t_in) (hm_min : 1 ≤ m_min)
    {ε_bad ε_reg : ℝ} (hε_bad : 0 < ε_bad) (hε_reg : 0 < ε_reg)
    (vcol : Fin n → Fin t_in) (pcol : Fin n → Fin n → Fin ℓ)
    (heq : IsEquitableVcol vcol)
    (hn : reg2_N t_in m_min ε_bad ε_reg ≤ n) :
    ∃ m : ℕ, m_min ≤ m ∧ t_in * m ≤ reg2_M t_in m_min ε_bad ε_reg ∧
      ∃ vcol' : Fin n → Fin (t_in * m),
        IsEquitableVcol vcol' ∧
        (∀ x, (vcol' x).val / m = (vcol x).val) ∧
        ((badBipPairs vcol' pcol ε_reg).card : ℝ) ≤ ε_bad * ((t_in * m : ℕ) : ℝ) ^ 2 := by
  have hm0 : 0 < m_min := by omega
  obtain ⟨vcol0, heq0, hproj0⟩ := equitableSimpleSubdiv ht hm0 vcol heq
  have ht0 : 0 < t_in * m_min := Nat.mul_pos ht hm0
  set K := reg2_steps ε_bad ε_reg
  have hloop := multigraph_reg2_loop ε_bad ε_reg hε_bad hε_reg K ht0 vcol0 pcol heq0 hn
  rcases hloop with ⟨m1, hm1, htm1, vcol1, heq1, hproj1, hbad1⟩ |
                    ⟨m1, _hm1, _htm1, vcol1, _heq1, _hproj1, hgain1⟩
  · have hassoc : t_in * m_min * m1 = t_in * (m_min * m1) := mul_assoc t_in m_min m1
    refine ⟨m_min * m1, Nat.le_mul_of_pos_right m_min (by omega),
      by simpa only [reg2_M, ← hassoc] using htm1,
      fun x => Fin.cast hassoc (vcol1 x),
      mod3_cast_vcol_equitable hassoc vcol1 heq1, ?_, ?_⟩
    · intro x
      simp only [Fin.val_cast]
      rw [mul_comm m_min m1, ← Nat.div_div_eq_div_mul, hproj1 x, hproj0 x]
    · rw [mod3_cast_vcol_badBipPairs]
      simpa only [← hassoc] using hbad1
  · exfalso
    have hΔ_pos : 0 < ε_bad * ε_reg ^ 4 / 8 := by positivity
    have hK_gt : 1 < (K : ℝ) * (ε_bad * ε_reg ^ 4 / 8) := by
      have hceil : 8 / (ε_bad * ε_reg ^ 4) ≤ (⌈8 / (ε_bad * ε_reg ^ 4)⌉₊ : ℝ) := Nat.le_ceil _
      have hK_cast : (K : ℝ) = (⌈8 / (ε_bad * ε_reg ^ 4)⌉₊ : ℝ) + 1 := by
        simp [K, reg2_steps]
      have h1 : 1 ≤ (⌈8 / (ε_bad * ε_reg ^ 4)⌉₊ : ℝ) * (ε_bad * ε_reg ^ 4 / 8) := by
        have hmul := mul_le_mul_of_nonneg_right hceil (le_of_lt hΔ_pos)
        have hsimp : (8 / (ε_bad * ε_reg ^ 4)) * (ε_bad * ε_reg ^ 4 / 8) = 1 := by
          field_simp [ne_of_gt hε_bad, ne_of_gt hε_reg]
        linarith
      rw [hK_cast]
      linarith
    have h0 := energy2_nonneg vcol0 pcol
    have h1 := energy2_le_one vcol1 pcol
    linarith

/-- Existential form of Multi-Graph 2-Regularity refining an existing equipartition. -/
theorem multigraph_regularity2 (t_in ℓ m_min : ℕ)
    (ht : 0 < t_in) (_hℓ : 0 < ℓ) (hm_min : 1 ≤ m_min)
    (ε_bad ε_reg : ℝ) (hε_bad : 0 < ε_bad) (hε_reg : 0 < ε_reg) :
    ∃ M2 N0 : ℕ, ∀ (n : ℕ), N0 ≤ n →
      ∀ (vcol : Fin n → Fin t_in) (pcol : Fin n → Fin n → Fin ℓ),
        IsEquitableVcol vcol →
        (∀ x y, pcol x y = pcol y x) →
        ∃ m : ℕ, m_min ≤ m ∧ t_in * m ≤ M2 ∧
          ∃ vcol' : Fin n → Fin (t_in * m),
            IsEquitableVcol vcol' ∧
            (∀ x, (vcol' x).val / m = (vcol x).val) ∧
            ((badBipPairs vcol' pcol ε_reg).card : ℝ) ≤ ε_bad * ((t_in * m : ℕ) : ℝ) ^ 2 := by
  refine ⟨reg2_M t_in m_min ε_bad ε_reg, reg2_N t_in m_min ε_bad ε_reg, ?_⟩
  intro n hn vcol pcol heq _hsymm
  exact multigraph_regularity2_explicit ht hm_min hε_bad hε_reg vcol pcol heq hn

/-- Wrapper of `multigraph_regularity2_explicit` on a `Partition3 n`, keeping pair colors fixed
    and returning a refined `Partition3 n` with `Refines` and `IsSubdiv`. -/
lemma partition3_regularize2 {n m_min : ℕ} (P : Partition3 n)
    (heq : IsEquitable P) (hm_min : 1 ≤ m_min)
    {ε_bad ε_reg : ℝ} (hε_bad : 0 < ε_bad) (hε_reg : 0 < ε_reg)
    (hn : reg2_N P.t m_min ε_bad ε_reg ≤ n) :
    ∃ (S : Partition3 n) (R : Refines S P) (m : ℕ),
      m_min ≤ m ∧
      IsSubdiv S P R m ∧
      IsEquitable S ∧
      S.ℓ = P.ℓ ∧
      S.t ≤ reg2_M P.t m_min ε_bad ε_reg ∧
      ((badBipPairs S.vcol S.pcol ε_reg).card : ℝ) ≤ ε_bad * (S.t : ℝ) ^ 2 := by
  obtain ⟨m, hm_ge, htm_le, vcol', heq', hproj', hbad'⟩ :=
    multigraph_regularity2_explicit P.ht hm_min hε_bad hε_reg P.vcol P.pcol heq hn
  have hm_pos : 0 < m := by omega
  let S : Partition3 n := {
    t := P.t * m
    ht := Nat.mul_pos P.ht hm_pos
    ℓ := P.ℓ
    hℓ := P.hℓ
    vcol := vcol'
    pcol := P.pcol
    pcol_symm := P.pcol_symm
  }
  let R : Refines S P := {
    vproj := fun u => ⟨u.val / m, (Nat.div_lt_iff_lt_mul hm_pos).mpr u.isLt⟩
    vproj_eq := fun x => Fin.ext (hproj' x)
    pproj := fun _ _ α => α
    pproj_symm := fun _ _ _ => rfl
    pproj_eq := fun _ _ => rfl
  }
  have hsub : IsSubdiv S P R m := by
    refine ⟨rfl, fun a => ?_⟩
    have hfilt : Finset.univ.filter (fun u : Fin (P.t * m) => R.vproj u = a) =
        Finset.univ.filter (fun u : Fin (P.t * m) => u.val / m = a.val) := by
      ext u
      rw [Finset.mem_filter, Finset.mem_filter]
      simp [R, Fin.ext_iff]
    rw [hfilt]
    exact mod3_div_fiber_card hm_pos a
  exact ⟨S, R, m, hm_ge, hsub, heq', rfl, htm_le, hbad'⟩

end MultigraphRegularity2

/-
## Part 4: Ordinary 3-Graph Regularity (`regularity3` — Theorem 3.1)
-/

section Regularity3

/-- Clean interface to Module 1 + Module 2 single-triad octahedral energy increment.
    Given a triad `(U, V, W; P12, P13, P23)` that is dense (`≥ d_min`), sufficiently
    2-regular (`δ_reg ε d_min`), large enough (`≥ n_min ε d_min`), and fails
    `IsTriadReg H P12 P13 P23 U V W ε`, returns pair-colorings `c12, c13, c23` into `Fin r`
    whose induced triad variance is at least `c_gain * ε^16 * triCount P12 P13 P23 U V W`. -/
structure TriadOctOracle where
  r : ℝ → ℕ
  hr : ∀ d, 0 < d → 0 < r d
  c_gain : ℝ
  hc_gain : 0 < c_gain
  δ_reg : ℝ → ℝ → ℝ
  hδ_reg : ∀ ε d, 0 < ε → 0 < d → 0 < δ_reg ε d
  n_min : ℝ → ℝ → ℕ
  increment :
    ∀ {n : ℕ} (H : Fin n → Fin n → Fin n → Bool)
      (P12 P13 P23 : Fin n → Fin n → Bool)
      (U V W : Finset (Fin n)) (ε d_min : ℝ),
      0 < ε → 0 < d_min →
      n_min ε d_min ≤ U.card →
      n_min ε d_min ≤ V.card →
      n_min ε d_min ≤ W.card →
      d_min ≤ bipDens P12 U V →
      d_min ≤ bipDens P13 U W →
      d_min ≤ bipDens P23 V W →
      IsBipReg P12 U V (δ_reg ε d_min) →
      IsBipReg P13 U W (δ_reg ε d_min) →
      IsBipReg P23 V W (δ_reg ε d_min) →
      ¬ IsTriadReg H P12 P13 P23 U V W ε →
      ∃ (c12 c13 c23 : Fin n → Fin n → Fin (r d_min)),
        c_gain * ε ^ 16 * triCount P12 P13 P23 U V W ≤
          ∑ i : Fin (r d_min), ∑ j : Fin (r d_min), ∑ k : Fin (r d_min),
            let Q12 := fun x y => P12 x y && decide (c12 x y = i)
            let Q13 := fun x z => P13 x z && decide (c13 x z = j)
            let Q23 := fun y z => P23 y z && decide (c23 y z = k)
            triCount Q12 Q13 Q23 U V W *
              (triDens H Q12 Q13 Q23 U V W - triDens H P12 P13 P23 U V W) ^ 2


open Classical in
/-- Set of triad cells failing `IsTriadReg H ... ε_triad`. -/
def irregTriads {n : ℕ} (H : Fin n → Fin n → Fin n → Bool) (P : Partition3 n)
    (ε_triad : ℝ) : Finset (TriadIdx P.t P.ℓ) :=
  Finset.univ.filter (fun u : TriadIdx P.t P.ℓ =>
    ¬ IsTriadReg H (pairRel P u.2.2.2.1) (pairRel P u.2.2.2.2.1) (pairRel P u.2.2.2.2.2)
      (cluster P u.1) (cluster P u.2.1) (cluster P u.2.2.1) ε_triad)

/-- Total number of ordered triples `(x, y, z)` lying in irregular triads. -/
def irregTriadTriples {n : ℕ} (H : Fin n → Fin n → Fin n → Bool) (P : Partition3 n)
    (ε_triad : ℝ) : ℝ :=
  ∑ u ∈ irregTriads H P ε_triad,
    cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2

/-- Total triples in triads whose cluster pair `(a, b)` lies in a subset `B ⊆ Fin t × Fin t`. -/
lemma mod3_sum_triples_pair12 {n : ℕ} (P : Partition3 n) (B : Finset (Fin P.t × Fin P.t)) :
    ∑ u ∈ Finset.univ.filter (fun u : TriadIdx P.t P.ℓ => (u.1, u.2.1) ∈ B),
      cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 =
      ∑ p ∈ B, ((cluster P p.1).card : ℝ) * ((cluster P p.2).card : ℝ) * (n : ℝ) := by
  have h1 :
      ∑ u ∈ Finset.univ.filter (fun u : TriadIdx P.t P.ℓ => (u.1, u.2.1) ∈ B),
        cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 =
      ∑ u : TriadIdx P.t P.ℓ,
        cellWeightedSum P (fun x y _ => if (P.vcol x, P.vcol y) ∈ B then (1 : ℝ) else 0) u := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mod3_cellTriples_eq_weighted, mod3_cellWeightedSum_eq_univ, mod3_cellWeightedSum_eq_univ]
    by_cases hu : (u.1, u.2.1) ∈ B
    · simp only [hu, ↓reduceIte]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun z _ => ?_
      by_cases heq : (P.vcol x, P.vcol y, P.vcol z, P.pcol x y, P.pcol x z, P.pcol y z) = u
      · have hx : P.vcol x = u.1 := congrArg Prod.fst heq
        have hy : P.vcol y = u.2.1 := congrArg (fun q => q.2.1) heq
        simp only [hx, hy, hu, ↓reduceIte]
      · simp only [heq, ↓reduceIte]
    · simp only [hu, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
        Finset.sum_eq_zero fun z _ => ?_
      by_cases heq : (P.vcol x, P.vcol y, P.vcol z, P.pcol x y, P.pcol x z, P.pcol y z) = u
      · have hx : P.vcol x = u.1 := congrArg Prod.fst heq
        have hy : P.vcol y = u.2.1 := congrArg (fun q => q.2.1) heq
        simp only [hx, hy, hu, ↓reduceIte, ite_self]
      · simp only [heq, ↓reduceIte]
  rw [h1, mod3_sum_cellWeightedSum_univ]
  have h2 :
      (∑ x : Fin n, ∑ y : Fin n, ∑ _z : Fin n,
        if (P.vcol x, P.vcol y) ∈ B then (1 : ℝ) else 0) =
      (∑ x : Fin n, ∑ y : Fin n, if (P.vcol x, P.vcol y) ∈ B then (1 : ℝ) else 0) * (n : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  rw [h2]
  have h3 :
      (∑ x : Fin n, ∑ y : Fin n, if (P.vcol x, P.vcol y) ∈ B then (1 : ℝ) else 0) =
      ∑ p ∈ B, ((cluster P p.1).card : ℝ) * ((cluster P p.2).card : ℝ) := by
    calc (∑ x : Fin n, ∑ y : Fin n, if (P.vcol x, P.vcol y) ∈ B then (1 : ℝ) else 0)
        = ∑ x : Fin n, ∑ y : Fin n, ∑ p ∈ B,
            if (P.vcol x, P.vcol y) = p then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_ite_eq]
      _ = ∑ p ∈ B, ∑ x : Fin n, ∑ y : Fin n,
            if (P.vcol x, P.vcol y) = p then (1 : ℝ) else 0 := by
          calc _ = ∑ x : Fin n, ∑ p ∈ B, ∑ y : Fin n,
                    if (P.vcol x, P.vcol y) = p then (1 : ℝ) else 0 :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
      _ = ∑ p ∈ B, ((cluster P p.1).card : ℝ) * ((cluster P p.2).card : ℝ) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rcases p with ⟨a, b⟩
          have hx : ∀ x : Fin n,
              (∑ y : Fin n, if (P.vcol x, P.vcol y) = (a, b) then (1 : ℝ) else 0) =
              if P.vcol x = a then ((cluster P b).card : ℝ) else 0 := by
            intro x
            by_cases hxp : P.vcol x = a
            · simp only [hxp, ↓reduceIte, Prod.mk.injEq, true_and]
              calc (∑ y : Fin n, if P.vcol y = b then (1 : ℝ) else 0)
                  = ∑ _y ∈ cluster P b, (1 : ℝ) := (Finset.sum_filter ..).symm
                _ = ((cluster P b).card : ℝ) := by simp
            · simp only [hxp, ↓reduceIte]
              refine Finset.sum_eq_zero fun y _ => ?_
              have hne : (P.vcol x, P.vcol y) ≠ (a, b) := fun h => hxp (congrArg Prod.fst h)
              simp [hne]
          simp_rw [hx]
          calc (∑ x : Fin n, if P.vcol x = a then ((cluster P b).card : ℝ) else 0)
              = ∑ _x ∈ cluster P a, ((cluster P b).card : ℝ) := (Finset.sum_filter ..).symm
            _ = ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) := by simp
  rw [h3, Finset.sum_mul]

/-- Same as `mod3_sum_triples_pair12`, for the `(a, c)` pair. -/
lemma mod3_sum_triples_pair13 {n : ℕ} (P : Partition3 n) (B : Finset (Fin P.t × Fin P.t)) :
    ∑ u ∈ Finset.univ.filter (fun u : TriadIdx P.t P.ℓ => (u.1, u.2.2.1) ∈ B),
      cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 =
      ∑ p ∈ B, ((cluster P p.1).card : ℝ) * ((cluster P p.2).card : ℝ) * (n : ℝ) := by
  have h1 :
      ∑ u ∈ Finset.univ.filter (fun u : TriadIdx P.t P.ℓ => (u.1, u.2.2.1) ∈ B),
        cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 =
      ∑ u : TriadIdx P.t P.ℓ,
        cellWeightedSum P (fun x _ z => if (P.vcol x, P.vcol z) ∈ B then (1 : ℝ) else 0) u := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mod3_cellTriples_eq_weighted, mod3_cellWeightedSum_eq_univ, mod3_cellWeightedSum_eq_univ]
    by_cases hu : (u.1, u.2.2.1) ∈ B
    · simp only [hu, ↓reduceIte]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun z _ => ?_
      by_cases heq : (P.vcol x, P.vcol y, P.vcol z, P.pcol x y, P.pcol x z, P.pcol y z) = u
      · have hx : P.vcol x = u.1 := congrArg Prod.fst heq
        have hz : P.vcol z = u.2.2.1 := congrArg (fun q => q.2.2.1) heq
        simp only [hx, hz, hu, ↓reduceIte]
      · simp only [heq, ↓reduceIte]
    · simp only [hu, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
        Finset.sum_eq_zero fun z _ => ?_
      by_cases heq : (P.vcol x, P.vcol y, P.vcol z, P.pcol x y, P.pcol x z, P.pcol y z) = u
      · have hx : P.vcol x = u.1 := congrArg Prod.fst heq
        have hz : P.vcol z = u.2.2.1 := congrArg (fun q => q.2.2.1) heq
        simp only [hx, hz, hu, ↓reduceIte, ite_self]
      · simp only [heq, ↓reduceIte]
  rw [h1, mod3_sum_cellWeightedSum_univ]
  have hswap :
      (∑ x : Fin n, ∑ _y : Fin n, ∑ z : Fin n,
        if (P.vcol x, P.vcol z) ∈ B then (1 : ℝ) else 0) =
      (∑ x : Fin n, ∑ z : Fin n, if (P.vcol x, P.vcol z) ∈ B then (1 : ℝ) else 0) * (n : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  rw [hswap]
  have h3 :
      (∑ x : Fin n, ∑ z : Fin n, if (P.vcol x, P.vcol z) ∈ B then (1 : ℝ) else 0) =
      ∑ p ∈ B, ((cluster P p.1).card : ℝ) * ((cluster P p.2).card : ℝ) := by
    calc (∑ x : Fin n, ∑ z : Fin n, if (P.vcol x, P.vcol z) ∈ B then (1 : ℝ) else 0)
        = ∑ x : Fin n, ∑ z : Fin n, ∑ p ∈ B,
            if (P.vcol x, P.vcol z) = p then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_ite_eq]
      _ = ∑ p ∈ B, ∑ x : Fin n, ∑ z : Fin n,
            if (P.vcol x, P.vcol z) = p then (1 : ℝ) else 0 := by
          calc _ = ∑ x : Fin n, ∑ p ∈ B, ∑ z : Fin n,
                    if (P.vcol x, P.vcol z) = p then (1 : ℝ) else 0 :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
      _ = ∑ p ∈ B, ((cluster P p.1).card : ℝ) * ((cluster P p.2).card : ℝ) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rcases p with ⟨a, b⟩
          have hx : ∀ x : Fin n,
              (∑ z : Fin n, if (P.vcol x, P.vcol z) = (a, b) then (1 : ℝ) else 0) =
              if P.vcol x = a then ((cluster P b).card : ℝ) else 0 := by
            intro x
            by_cases hxp : P.vcol x = a
            · simp only [hxp, ↓reduceIte, Prod.mk.injEq, true_and]
              calc (∑ z : Fin n, if P.vcol z = b then (1 : ℝ) else 0)
                  = ∑ _z ∈ cluster P b, (1 : ℝ) := (Finset.sum_filter ..).symm
                _ = ((cluster P b).card : ℝ) := by simp
            · simp only [hxp, ↓reduceIte]
              refine Finset.sum_eq_zero fun z _ => ?_
              have hne : (P.vcol x, P.vcol z) ≠ (a, b) := fun h => hxp (congrArg Prod.fst h)
              simp [hne]
          simp_rw [hx]
          calc (∑ x : Fin n, if P.vcol x = a then ((cluster P b).card : ℝ) else 0)
              = ∑ _x ∈ cluster P a, ((cluster P b).card : ℝ) := (Finset.sum_filter ..).symm
            _ = ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) := by simp
  rw [h3, Finset.sum_mul]

/-- Same as `mod3_sum_triples_pair12`, for the `(b, c)` pair. -/
lemma mod3_sum_triples_pair23 {n : ℕ} (P : Partition3 n) (B : Finset (Fin P.t × Fin P.t)) :
    ∑ u ∈ Finset.univ.filter (fun u : TriadIdx P.t P.ℓ => (u.2.1, u.2.2.1) ∈ B),
      cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 =
      ∑ p ∈ B, ((cluster P p.1).card : ℝ) * ((cluster P p.2).card : ℝ) * (n : ℝ) := by
  have h1 :
      ∑ u ∈ Finset.univ.filter (fun u : TriadIdx P.t P.ℓ => (u.2.1, u.2.2.1) ∈ B),
        cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 =
      ∑ u : TriadIdx P.t P.ℓ,
        cellWeightedSum P (fun _ y z => if (P.vcol y, P.vcol z) ∈ B then (1 : ℝ) else 0) u := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mod3_cellTriples_eq_weighted, mod3_cellWeightedSum_eq_univ, mod3_cellWeightedSum_eq_univ]
    by_cases hu : (u.2.1, u.2.2.1) ∈ B
    · simp only [hu, ↓reduceIte]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun z _ => ?_
      by_cases heq : (P.vcol x, P.vcol y, P.vcol z, P.pcol x y, P.pcol x z, P.pcol y z) = u
      · have hy : P.vcol y = u.2.1 := congrArg (fun q => q.2.1) heq
        have hz : P.vcol z = u.2.2.1 := congrArg (fun q => q.2.2.1) heq
        simp only [hy, hz, hu, ↓reduceIte]
      · simp only [heq, ↓reduceIte]
    · simp only [hu, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
        Finset.sum_eq_zero fun z _ => ?_
      by_cases heq : (P.vcol x, P.vcol y, P.vcol z, P.pcol x y, P.pcol x z, P.pcol y z) = u
      · have hy : P.vcol y = u.2.1 := congrArg (fun q => q.2.1) heq
        have hz : P.vcol z = u.2.2.1 := congrArg (fun q => q.2.2.1) heq
        simp only [hy, hz, hu, ↓reduceIte, ite_self]
      · simp only [heq, ↓reduceIte]
  rw [h1, mod3_sum_cellWeightedSum_univ]
  have hswap :
      (∑ _x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if (P.vcol y, P.vcol z) ∈ B then (1 : ℝ) else 0) =
      (∑ y : Fin n, ∑ z : Fin n, if (P.vcol y, P.vcol z) ∈ B then (1 : ℝ) else 0) * (n : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hswap]
  have h3 :
      (∑ y : Fin n, ∑ z : Fin n, if (P.vcol y, P.vcol z) ∈ B then (1 : ℝ) else 0) =
      ∑ p ∈ B, ((cluster P p.1).card : ℝ) * ((cluster P p.2).card : ℝ) := by
    calc (∑ y : Fin n, ∑ z : Fin n, if (P.vcol y, P.vcol z) ∈ B then (1 : ℝ) else 0)
        = ∑ y : Fin n, ∑ z : Fin n, ∑ p ∈ B,
            if (P.vcol y, P.vcol z) = p then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_ite_eq]
      _ = ∑ p ∈ B, ∑ y : Fin n, ∑ z : Fin n,
            if (P.vcol y, P.vcol z) = p then (1 : ℝ) else 0 := by
          calc _ = ∑ y : Fin n, ∑ p ∈ B, ∑ z : Fin n,
                    if (P.vcol y, P.vcol z) = p then (1 : ℝ) else 0 :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
      _ = ∑ p ∈ B, ((cluster P p.1).card : ℝ) * ((cluster P p.2).card : ℝ) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rcases p with ⟨a, b⟩
          have hy : ∀ y : Fin n,
              (∑ z : Fin n, if (P.vcol y, P.vcol z) = (a, b) then (1 : ℝ) else 0) =
              if P.vcol y = a then ((cluster P b).card : ℝ) else 0 := by
            intro y
            by_cases hyp : P.vcol y = a
            · simp only [hyp, ↓reduceIte, Prod.mk.injEq, true_and]
              calc (∑ z : Fin n, if P.vcol z = b then (1 : ℝ) else 0)
                  = ∑ _z ∈ cluster P b, (1 : ℝ) := (Finset.sum_filter ..).symm
                _ = ((cluster P b).card : ℝ) := by simp
            · simp only [hyp, ↓reduceIte]
              refine Finset.sum_eq_zero fun z _ => ?_
              have hne : (P.vcol y, P.vcol z) ≠ (a, b) := fun h => hyp (congrArg Prod.fst h)
              simp [hne]
          simp_rw [hy]
          calc (∑ y : Fin n, if P.vcol y = a then ((cluster P b).card : ℝ) else 0)
              = ∑ _y ∈ cluster P a, ((cluster P b).card : ℝ) := (Finset.sum_filter ..).symm
            _ = ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) := by simp
  rw [h3, Finset.sum_mul]

/-- Bound on cluster size for equitable `P` when `4 * P.t ≤ n`: `|cluster a| ≤ (5/4) * (n / t)`. -/
lemma mod3_equitable_card_ub {n : ℕ} (P : Partition3 n) (heq : IsEquitable P)
    (hn : 4 * P.t ≤ n) (a : Fin P.t) :
    ((cluster P a).card : ℝ) ≤ (5 / 4 : ℝ) * ((n : ℝ) / (P.t : ℝ)) := by
  have ht_pos : (0 : ℝ) < (P.t : ℝ) := Nat.cast_pos.mpr P.ht
  have h1 : ((cluster P a).card : ℝ) ≤ ((n / P.t : ℕ) : ℝ) + 1 := by
    exact_mod_cast (heq a).2
  have h2 : ((n / P.t : ℕ) : ℝ) ≤ (n : ℝ) / (P.t : ℝ) := by
    rw [le_div_iff₀ ht_pos]
    exact_mod_cast Nat.div_mul_le_self n P.t
  have h3 : (1 : ℝ) ≤ (1 / 4 : ℝ) * ((n : ℝ) / (P.t : ℝ)) := by
    have h4 : 4 * (P.t : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h4' : (4 : ℝ) ≤ (n : ℝ) / (P.t : ℝ) := (le_div_iff₀ ht_pos).mpr h4
    linarith
  linarith

/-- Negligible category 1: triples in triads with at least one 2-irregular pair. -/
lemma irreg_pairs_triples_le {n : ℕ} (P : Partition3 n) (heq : IsEquitable P)
    (hn : 4 * P.t ≤ n) {ε_bad ε_2 : ℝ}
    (hbad : ((badBipPairs P.vcol P.pcol ε_2).card : ℝ) ≤ ε_bad * (P.t : ℝ) ^ 2) :
    let B := badBipPairs P.vcol P.pcol ε_2
    ∑ u ∈ Finset.univ.filter (fun u : TriadIdx P.t P.ℓ =>
        (u.1, u.2.1) ∈ B ∨ (u.1, u.2.2.1) ∈ B ∨ (u.2.1, u.2.2.1) ∈ B),
      cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 ≤
      6 * ε_bad * (n : ℝ) ^ 3 := by
  intro B
  have hpair_ub : ∀ p ∈ B,
      ((cluster P p.1).card : ℝ) * ((cluster P p.2).card : ℝ) * (n : ℝ) ≤
      2 * ((n : ℝ) / (P.t : ℝ)) ^ 2 * (n : ℝ) := by
    intro p _
    have h1 := mod3_equitable_card_ub P heq hn p.1
    have h2 := mod3_equitable_card_ub P heq hn p.2
    have hprod : ((cluster P p.1).card : ℝ) * ((cluster P p.2).card : ℝ) ≤
        2 * ((n : ℝ) / (P.t : ℝ)) ^ 2 := by
      have hm := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      nlinarith [sq_nonneg ((n : ℝ) / (P.t : ℝ))]
    exact mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg _)
  have hBsum : ∑ p ∈ B, ((cluster P p.1).card : ℝ) * ((cluster P p.2).card : ℝ) * (n : ℝ) ≤
      2 * ε_bad * (n : ℝ) ^ 3 := by
    have ht_ne : (P.t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt P.ht)
    calc ∑ p ∈ B, ((cluster P p.1).card : ℝ) * ((cluster P p.2).card : ℝ) * (n : ℝ)
        ≤ ∑ _p ∈ B, (2 * ((n : ℝ) / (P.t : ℝ)) ^ 2 * (n : ℝ)) :=
          Finset.sum_le_sum hpair_ub
      _ = (B.card : ℝ) * (2 * ((n : ℝ) / (P.t : ℝ)) ^ 2 * (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (ε_bad * (P.t : ℝ) ^ 2) * (2 * ((n : ℝ) / (P.t : ℝ)) ^ 2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hbad (by positivity)
      _ = 2 * ε_bad * (n : ℝ) ^ 3 := by field_simp [ht_ne]
  set F1 := Finset.univ.filter (fun u : TriadIdx P.t P.ℓ => (u.1, u.2.1) ∈ B)
  set F2 := Finset.univ.filter (fun u : TriadIdx P.t P.ℓ => (u.1, u.2.2.1) ∈ B)
  set F3 := Finset.univ.filter (fun u : TriadIdx P.t P.ℓ => (u.2.1, u.2.2.1) ∈ B)
  have hsub : Finset.univ.filter (fun u : TriadIdx P.t P.ℓ =>
        (u.1, u.2.1) ∈ B ∨ (u.1, u.2.2.1) ∈ B ∨ (u.2.1, u.2.2.1) ∈ B) ⊆ (F1 ∪ F2) ∪ F3 := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, F1, F2, F3] at hu ⊢
    tauto
  have hnn : ∀ u : TriadIdx P.t P.ℓ,
      0 ≤ cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 :=
    fun _ => mod3_triCount_nonneg _ _ _ _ _ _
  have hunion :
      ∑ u ∈ (F1 ∪ F2) ∪ F3, cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 ≤
      (∑ u ∈ F1, cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) +
      (∑ u ∈ F2, cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) +
      (∑ u ∈ F3, cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) := by
    have h12 := mod3_sum_union_le F1 F2
      (fun u : TriadIdx P.t P.ℓ => cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) hnn
    have h123 := mod3_sum_union_le (F1 ∪ F2) F3
      (fun u : TriadIdx P.t P.ℓ => cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) hnn
    linarith
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hnn u)
  rw [mod3_sum_triples_pair12 P B, mod3_sum_triples_pair13 P B, mod3_sum_triples_pair23 P B] at hunion
  linarith

/-- Negligible category 2: triples in diagonal triads (`a = b ∨ a = c ∨ b = c`). -/
lemma diag_triads_triples_le {n : ℕ} (P : Partition3 n) (heq : IsEquitable P)
    (hn : 4 * P.t ≤ n) :
    ∑ u ∈ Finset.univ.filter (fun u : TriadIdx P.t P.ℓ =>
        u.1 = u.2.1 ∨ u.1 = u.2.2.1 ∨ u.2.1 = u.2.2.1),
      cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 ≤
      6 * (n : ℝ) ^ 3 / (P.t : ℝ) := by
  let D : Finset (Fin P.t × Fin P.t) := Finset.univ.filter (fun p => p.1 = p.2)
  have hDcard : D.card = P.t := by
    have hbij : D.card = (Finset.univ : Finset (Fin P.t)).card := by
      refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
        (fun p1 hp1 p2 hp2 heq1 => ?_) (fun a _ => ⟨(a, a), by simp [D], rfl⟩)
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact Prod.ext heq1 (by rw [← hp1, ← hp2, heq1])
    simpa using hbij
  have hpair_ub : ∀ p ∈ D,
      ((cluster P p.1).card : ℝ) * ((cluster P p.2).card : ℝ) * (n : ℝ) ≤
      2 * ((n : ℝ) / (P.t : ℝ)) ^ 2 * (n : ℝ) := by
    intro p _
    have h1 := mod3_equitable_card_ub P heq hn p.1
    have h2 := mod3_equitable_card_ub P heq hn p.2
    have hprod : ((cluster P p.1).card : ℝ) * ((cluster P p.2).card : ℝ) ≤
        2 * ((n : ℝ) / (P.t : ℝ)) ^ 2 := by
      have hm := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      nlinarith [sq_nonneg ((n : ℝ) / (P.t : ℝ))]
    exact mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg _)
  have hDsum : ∑ p ∈ D, ((cluster P p.1).card : ℝ) * ((cluster P p.2).card : ℝ) * (n : ℝ) ≤
      2 * (n : ℝ) ^ 3 / (P.t : ℝ) := by
    have ht_ne : (P.t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt P.ht)
    calc ∑ p ∈ D, ((cluster P p.1).card : ℝ) * ((cluster P p.2).card : ℝ) * (n : ℝ)
        ≤ ∑ _p ∈ D, (2 * ((n : ℝ) / (P.t : ℝ)) ^ 2 * (n : ℝ)) := Finset.sum_le_sum hpair_ub
      _ = (D.card : ℝ) * (2 * ((n : ℝ) / (P.t : ℝ)) ^ 2 * (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (P.t : ℝ) * (2 * ((n : ℝ) / (P.t : ℝ)) ^ 2 * (n : ℝ)) := by rw [hDcard]
      _ = 2 * (n : ℝ) ^ 3 / (P.t : ℝ) := by field_simp [ht_ne]
  set F1 := Finset.univ.filter (fun u : TriadIdx P.t P.ℓ => (u.1, u.2.1) ∈ D)
  set F2 := Finset.univ.filter (fun u : TriadIdx P.t P.ℓ => (u.1, u.2.2.1) ∈ D)
  set F3 := Finset.univ.filter (fun u : TriadIdx P.t P.ℓ => (u.2.1, u.2.2.1) ∈ D)
  have hsub : Finset.univ.filter (fun u : TriadIdx P.t P.ℓ =>
        u.1 = u.2.1 ∨ u.1 = u.2.2.1 ∨ u.2.1 = u.2.2.1) ⊆ (F1 ∪ F2) ∪ F3 := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [Finset.mem_union, F1, F2, F3, Finset.mem_filter, Finset.mem_univ, true_and, D]
    tauto
  have hnn : ∀ u : TriadIdx P.t P.ℓ,
      0 ≤ cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 :=
    fun _ => mod3_triCount_nonneg _ _ _ _ _ _
  have hunion :
      ∑ u ∈ (F1 ∪ F2) ∪ F3, cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 ≤
      (∑ u ∈ F1, cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) +
      (∑ u ∈ F2, cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) +
      (∑ u ∈ F3, cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) := by
    have h12 := mod3_sum_union_le F1 F2
      (fun u : TriadIdx P.t P.ℓ => cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) hnn
    have h123 := mod3_sum_union_le (F1 ∪ F2) F3
      (fun u : TriadIdx P.t P.ℓ => cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) hnn
    linarith
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hnn u)
  rw [mod3_sum_triples_pair12 P D, mod3_sum_triples_pair13 P D, mod3_sum_triples_pair23 P D] at hunion
  have h6 : 3 * (2 * (n : ℝ) ^ 3 / (P.t : ℝ)) = 6 * (n : ℝ) ^ 3 / (P.t : ℝ) := by ring
  linarith

/-- Negligible category 3: triples in sparse triads (at least one pair density `< d_min`). -/
lemma sparse_triads_triples_le {n : ℕ} (P : Partition3 n) {d_min : ℝ} (hd : 0 ≤ d_min) :
    ∑ u ∈ Finset.univ.filter (fun u : TriadIdx P.t P.ℓ =>
        bipDens (pairRel P u.2.2.2.1) (cluster P u.1) (cluster P u.2.1) < d_min ∨
        bipDens (pairRel P u.2.2.2.2.1) (cluster P u.1) (cluster P u.2.2.1) < d_min ∨
        bipDens (pairRel P u.2.2.2.2.2) (cluster P u.2.1) (cluster P u.2.2.1) < d_min),
      cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 ≤
      3 * (P.ℓ : ℝ) * d_min * (n : ℝ) ^ 3 := by
  have h12 :
      ∑ u ∈ Finset.univ.filter (fun u : TriadIdx P.t P.ℓ =>
          bipDens (pairRel P u.2.2.2.1) (cluster P u.1) (cluster P u.2.1) < d_min),
        cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 ≤
      (P.ℓ : ℝ) * d_min * (n : ℝ) ^ 3 := by
    rw [Finset.sum_filter, mod3_sum_triadIdx]
    have hinner : ∀ a b : Fin P.t, ∀ α : Fin P.ℓ,
        (∑ c : Fin P.t, ∑ β : Fin P.ℓ, ∑ γ : Fin P.ℓ,
          if bipDens (pairRel P α) (cluster P a) (cluster P b) < d_min
          then cellTriples P a b c α β γ else 0) ≤
        d_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * (n : ℝ) := by
      intro a b α
      by_cases hlt : bipDens (pairRel P α) (cluster P a) (cluster P b) < d_min
      · simp only [hlt, ↓reduceIte]
        have hsum_c :
            ∑ c : Fin P.t, ∑ β : Fin P.ℓ, ∑ γ : Fin P.ℓ, cellTriples P a b c α β γ =
            bipSum (pairRel P α) (cluster P a) (cluster P b) * (n : ℝ) := by
          have hstep : ∀ c : Fin P.t,
              ∑ β : Fin P.ℓ, ∑ γ : Fin P.ℓ, cellTriples P a b c α β γ =
              bipSum (pairRel P α) (cluster P a) (cluster P b) * ((cluster P c).card : ℝ) := by
            intro c
            unfold cellTriples triCount bipSum
            calc ∑ β : Fin P.ℓ, ∑ γ : Fin P.ℓ, ∑ x ∈ cluster P a, ∑ y ∈ cluster P b, ∑ z ∈ cluster P c,
                    (if pairRel P α x y && pairRel P β x z && pairRel P γ y z then (1 : ℝ) else 0)
                = ∑ x ∈ cluster P a, ∑ y ∈ cluster P b, ∑ z ∈ cluster P c,
                    ∑ β : Fin P.ℓ, ∑ γ : Fin P.ℓ,
                      (if pairRel P α x y && pairRel P β x z && pairRel P γ y z then (1 : ℝ) else 0) := by
                  calc _ = ∑ β : Fin P.ℓ, ∑ x ∈ cluster P a, ∑ y ∈ cluster P b, ∑ z ∈ cluster P c,
                            ∑ γ : Fin P.ℓ,
                              (if pairRel P α x y && pairRel P β x z && pairRel P γ y z then (1 : ℝ) else 0) := by
                            refine Finset.sum_congr rfl fun β _ => ?_
                            rw [Finset.sum_comm]
                            refine Finset.sum_congr rfl fun x _ => ?_
                            rw [Finset.sum_comm]
                            refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
                    _ = _ := by
                            rw [Finset.sum_comm]
                            refine Finset.sum_congr rfl fun x _ => ?_
                            rw [Finset.sum_comm]
                            refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
              _ = ∑ x ∈ cluster P a, ∑ y ∈ cluster P b, ∑ _z ∈ cluster P c,
                    (if pairRel P α x y then (1 : ℝ) else 0) := by
                  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
                    Finset.sum_congr rfl fun z _ => ?_
                  cases pairRel P α x y
                  · simp
                  · have hinner_γ : ∀ β : Fin P.ℓ,
                        (∑ γ : Fin P.ℓ,
                          if true && pairRel P β x z && pairRel P γ y z then (1 : ℝ) else 0) =
                        if P.pcol x z = β then (1 : ℝ) else 0 := by
                      intro β
                      by_cases hβ : P.pcol x z = β
                      · simp [pairRel, hβ]
                      · simp [pairRel, hβ]
                    simp_rw [hinner_γ]
                    simp
              _ = (∑ x ∈ cluster P a, ∑ y ∈ cluster P b, if pairRel P α x y then (1 : ℝ) else 0) *
                    ((cluster P c).card : ℝ) := by
                  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
                  ring
          simp_rw [hstep, ← Finset.mul_sum, mod3_cluster_eq_vCluster]
          rw [mod3_sum_vCluster_card_real P.vcol]
        rw [hsum_c]
        have hbip_le : bipSum (pairRel P α) (cluster P a) (cluster P b) ≤
            d_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) := by
          by_cases hc : ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) = 0
          · rw [mod3_bipSum_eq_zero_of_card_mul_zero _ _ _ hc]
            have : d_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) = 0 := by
              rw [mul_assoc, hc, mul_zero]
            linarith
          · have hc_pos : 0 < ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) :=
              lt_of_le_of_ne (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Ne.symm hc)
            unfold bipDens at hlt
            have h1 := (div_lt_iff₀ hc_pos).mp hlt
            linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      · simp only [hlt, ↓reduceIte, Finset.sum_const_zero]
        positivity
    calc ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t, ∑ α : Fin P.ℓ, ∑ β : Fin P.ℓ, ∑ γ : Fin P.ℓ,
            (if bipDens (pairRel P α) (cluster P a) (cluster P b) < d_min
             then cellTriples P a b c α β γ else 0)
        = ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ α : Fin P.ℓ, ∑ c : Fin P.t, ∑ β : Fin P.ℓ, ∑ γ : Fin P.ℓ,
            (if bipDens (pairRel P α) (cluster P a) (cluster P b) < d_min
             then cellTriples P a b c α β γ else 0) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ ≤ ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ _α : Fin P.ℓ,
            (d_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * (n : ℝ)) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            Finset.sum_le_sum fun α _ => hinner a b α
      _ = (P.ℓ : ℝ) * d_min * (n : ℝ) ^ 3 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hAB : ∑ a : Fin P.t, ∑ b : Fin P.t,
              (P.ℓ : ℝ) * (d_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * (n : ℝ)) =
              (P.ℓ : ℝ) * d_min * (n : ℝ) *
                ((∑ a : Fin P.t, ((cluster P a).card : ℝ)) *
                 (∑ b : Fin P.t, ((cluster P b).card : ℝ))) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            ring
          rw [hAB]
          simp_rw [mod3_cluster_eq_vCluster]
          rw [mod3_sum_vCluster_card_real P.vcol]
          ring
  have h13 :
      ∑ u ∈ Finset.univ.filter (fun u : TriadIdx P.t P.ℓ =>
          bipDens (pairRel P u.2.2.2.2.1) (cluster P u.1) (cluster P u.2.2.1) < d_min),
        cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 ≤
      (P.ℓ : ℝ) * d_min * (n : ℝ) ^ 3 := by
    have hperm :
        ∑ u ∈ Finset.univ.filter (fun u : TriadIdx P.t P.ℓ =>
            bipDens (pairRel P u.2.2.2.2.1) (cluster P u.1) (cluster P u.2.2.1) < d_min),
          cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 =
        ∑ u ∈ Finset.univ.filter (fun u : TriadIdx P.t P.ℓ =>
            bipDens (pairRel P u.2.2.2.1) (cluster P u.1) (cluster P u.2.1) < d_min),
          cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 := by
      let σ : TriadIdx P.t P.ℓ → TriadIdx P.t P.ℓ :=
        fun ⟨a, b, c, α, β, γ⟩ => (a, c, b, β, α, γ)
      refine Finset.sum_bij (fun u _ => σ u) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ] at hu ⊢
        exact hu
      · intro u1 _ u2 _ heq
        rcases u1 with ⟨a1, b1, c1, α1, β1, γ1⟩
        rcases u2 with ⟨a2, b2, c2, α2, β2, γ2⟩
        simp only [σ, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        rfl
      · intro v hv
        rcases v with ⟨a, b, c, α, β, γ⟩
        refine ⟨(a, c, b, β, α, γ), ?_, rfl⟩
        simpa [σ] using hv
      · intro u _
        rcases u with ⟨a, b, c, α, β, γ⟩
        unfold cellTriples triCount
        dsimp only [σ]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
        have hsymm : pairRel P γ y z = pairRel P γ z y := by simp [pairRel, P.pcol_symm]
        rw [hsymm]
        cases pairRel P α x y <;> cases pairRel P β x z <;> cases pairRel P γ z y <;> rfl
    rw [hperm]; exact h12
  have h23 :
      ∑ u ∈ Finset.univ.filter (fun u : TriadIdx P.t P.ℓ =>
          bipDens (pairRel P u.2.2.2.2.2) (cluster P u.2.1) (cluster P u.2.2.1) < d_min),
        cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 ≤
      (P.ℓ : ℝ) * d_min * (n : ℝ) ^ 3 := by
    have hperm :
        ∑ u ∈ Finset.univ.filter (fun u : TriadIdx P.t P.ℓ =>
            bipDens (pairRel P u.2.2.2.2.2) (cluster P u.2.1) (cluster P u.2.2.1) < d_min),
          cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 =
        ∑ u ∈ Finset.univ.filter (fun u : TriadIdx P.t P.ℓ =>
            bipDens (pairRel P u.2.2.2.1) (cluster P u.1) (cluster P u.2.1) < d_min),
          cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 := by
      let σ : TriadIdx P.t P.ℓ → TriadIdx P.t P.ℓ :=
        fun ⟨a, b, c, α, β, γ⟩ => (b, c, a, γ, α, β)
      refine Finset.sum_bij (fun u _ => σ u) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ] at hu ⊢
        exact hu
      · intro u1 _ u2 _ heq
        rcases u1 with ⟨a1, b1, c1, α1, β1, γ1⟩
        rcases u2 with ⟨a2, b2, c2, α2, β2, γ2⟩
        simp only [σ, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        rfl
      · intro v hv
        rcases v with ⟨a, b, c, α, β, γ⟩
        refine ⟨(c, a, b, β, γ, α), ?_, rfl⟩
        simpa [σ] using hv
      · intro u _
        rcases u with ⟨a, b, c, α, β, γ⟩
        unfold cellTriples triCount
        dsimp only [σ]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
        have hs1 : pairRel P α x y = pairRel P α y x := by simp [pairRel, P.pcol_symm]
        have hs2 : pairRel P β x z = pairRel P β z x := by simp [pairRel, P.pcol_symm]
        rw [hs1, hs2]
        cases pairRel P α y x <;> cases pairRel P β z x <;> cases pairRel P γ y z <;> rfl
    rw [hperm]; exact h12
  set F1 := Finset.univ.filter (fun u : TriadIdx P.t P.ℓ =>
    bipDens (pairRel P u.2.2.2.1) (cluster P u.1) (cluster P u.2.1) < d_min)
  set F2 := Finset.univ.filter (fun u : TriadIdx P.t P.ℓ =>
    bipDens (pairRel P u.2.2.2.2.1) (cluster P u.1) (cluster P u.2.2.1) < d_min)
  set F3 := Finset.univ.filter (fun u : TriadIdx P.t P.ℓ =>
    bipDens (pairRel P u.2.2.2.2.2) (cluster P u.2.1) (cluster P u.2.2.1) < d_min)
  have hsub : Finset.univ.filter (fun u : TriadIdx P.t P.ℓ =>
        bipDens (pairRel P u.2.2.2.1) (cluster P u.1) (cluster P u.2.1) < d_min ∨
        bipDens (pairRel P u.2.2.2.2.1) (cluster P u.1) (cluster P u.2.2.1) < d_min ∨
        bipDens (pairRel P u.2.2.2.2.2) (cluster P u.2.1) (cluster P u.2.2.1) < d_min) ⊆
      (F1 ∪ F2) ∪ F3 := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, F1, F2, F3] at hu ⊢
    tauto
  have hnn : ∀ u : TriadIdx P.t P.ℓ,
      0 ≤ cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 :=
    fun _ => mod3_triCount_nonneg _ _ _ _ _ _
  have hunion :
      ∑ u ∈ (F1 ∪ F2) ∪ F3, cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 ≤
      (∑ u ∈ F1, cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) +
      (∑ u ∈ F2, cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) +
      (∑ u ∈ F3, cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) := by
    have h12' := mod3_sum_union_le F1 F2
      (fun u : TriadIdx P.t P.ℓ => cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) hnn
    have h123 := mod3_sum_union_le (F1 ∪ F2) F3
      (fun u : TriadIdx P.t P.ℓ => cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) hnn
    linarith
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hnn u)
  linarith

/-- Single simultaneous octahedral pair-refinement step:
    when `P` is equitable, has at most `(ε_triad / 24) * P.t^2` pairs failing `ε_2`-regularity
    (with `ε_2 ≤ oracle.δ_reg ε_triad d_min`), has `⌈24 / ε_triad⌉₊ ≤ P.t`, `4 * P.t ≤ n`,
    `P.t * oracle.n_min ε_triad d_min ≤ n`, and `irregTriadTriples H P ε_triad > ε_triad * n^3`,
    there exists a pure pair-refinement `S` (`S.t = P.t`, `S.vcol = P.vcol`,
    `S.ℓ = P.ℓ * oracle.r ^ (6 * P.t * P.ℓ ^ 2)`) such that
    `energy3 H P + oracle.c_gain * ε_triad^17 / 4 ≤ energy3 H S`. -/
theorem simultaneous_oct_refine (oracle : TriadOctOracle) {n : ℕ}
    (H : Fin n → Fin n → Fin n → Bool) (P : Partition3 n)
    (heq : IsEquitable P)
    {ε_triad ε_bad ε_2 : ℝ} (hε : 0 < ε_triad)
    (hε_bad : ε_bad ≤ ε_triad / 24)
    (hε_2 : ε_2 ≤ oracle.δ_reg ε_triad (ε_triad / (12 * (P.ℓ : ℝ))))
    (ht_big : ⌈24 / ε_triad⌉₊ ≤ P.t)
    (hn4 : 4 * P.t ≤ n)
    (hn_min : P.t * oracle.n_min ε_triad (ε_triad / (12 * (P.ℓ : ℝ))) ≤ n)
    (hbad_pairs : ((badBipPairs P.vcol P.pcol ε_2).card : ℝ) ≤ ε_bad * (P.t : ℝ) ^ 2)
    (hirreg : ε_triad * (n : ℝ) ^ 3 < irregTriadTriples H P ε_triad) :
    ∃ (S : Partition3 n) (R : Refines S P),
      IsSubdiv S P R 1 ∧
      IsEquitable S ∧
      S.t = P.t ∧
      S.ℓ = P.ℓ * (oracle.r (ε_triad / (12 * (P.ℓ : ℝ)))) ^ (6 * P.t * P.ℓ ^ 2) ∧
      energy3 H P + oracle.c_gain * ε_triad ^ 17 / 4 ≤ energy3 H S := by
  classical
  set d_min : ℝ := ε_triad / (12 * (P.ℓ : ℝ))
  have hℓ_pos : (0 : ℝ) < (P.ℓ : ℝ) := Nat.cast_pos.mpr P.hℓ
  have hd_pos : 0 < d_min := by positivity
  let r_cur : ℕ := oracle.r d_min
  have hr_cur : 0 < r_cur := oracle.hr d_min hd_pos
  set B := badBipPairs P.vcol P.pcol ε_2
  -- Define the set of good irregular triads (distinct clusters, all 3 pairs regular and dense)
  let goodIrreg : Finset (TriadIdx P.t P.ℓ) :=
    (irregTriads H P ε_triad).filter (fun u =>
      u.1 ≠ u.2.1 ∧ u.1 ≠ u.2.2.1 ∧ u.2.1 ≠ u.2.2.1 ∧
      (u.1, u.2.1) ∉ B ∧ (u.1, u.2.2.1) ∉ B ∧ (u.2.1, u.2.2.1) ∉ B ∧
      d_min ≤ bipDens (pairRel P u.2.2.2.1) (cluster P u.1) (cluster P u.2.1) ∧
      d_min ≤ bipDens (pairRel P u.2.2.2.2.1) (cluster P u.1) (cluster P u.2.2.1) ∧
      d_min ≤ bipDens (pairRel P u.2.2.2.2.2) (cluster P u.2.1) (cluster P u.2.2.1))
  -- Lower bound the triples in `goodIrreg`
  have hgood_triples : (ε_triad / 4) * (n : ℝ) ^ 3 <
      ∑ u ∈ goodIrreg, cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 := by
    set N1 := Finset.univ.filter (fun u : TriadIdx P.t P.ℓ =>
      (u.1, u.2.1) ∈ B ∨ (u.1, u.2.2.1) ∈ B ∨ (u.2.1, u.2.2.1) ∈ B)
    set N2 := Finset.univ.filter (fun u : TriadIdx P.t P.ℓ =>
      u.1 = u.2.1 ∨ u.1 = u.2.2.1 ∨ u.2.1 = u.2.2.1)
    set N3 := Finset.univ.filter (fun u : TriadIdx P.t P.ℓ =>
      bipDens (pairRel P u.2.2.2.1) (cluster P u.1) (cluster P u.2.1) < d_min ∨
      bipDens (pairRel P u.2.2.2.2.1) (cluster P u.1) (cluster P u.2.2.1) < d_min ∨
      bipDens (pairRel P u.2.2.2.2.2) (cluster P u.2.1) (cluster P u.2.2.1) < d_min)
    have hcov : irregTriads H P ε_triad ⊆ ((goodIrreg ∪ N1) ∪ N2) ∪ N3 := by
      intro u hu
      simp only [Finset.mem_union, goodIrreg, N1, N2, N3, Finset.mem_filter, Finset.mem_univ,
        true_and]
      by_cases h1 : (u.1, u.2.1) ∈ B ∨ (u.1, u.2.2.1) ∈ B ∨ (u.2.1, u.2.2.1) ∈ B
      · left; left; right; exact h1
      · by_cases h2 : u.1 = u.2.1 ∨ u.1 = u.2.2.1 ∨ u.2.1 = u.2.2.1
        · left; right; exact h2
        · by_cases h3 :
            bipDens (pairRel P u.2.2.2.1) (cluster P u.1) (cluster P u.2.1) < d_min ∨
            bipDens (pairRel P u.2.2.2.2.1) (cluster P u.1) (cluster P u.2.2.1) < d_min ∨
            bipDens (pairRel P u.2.2.2.2.2) (cluster P u.2.1) (cluster P u.2.2.1) < d_min
          · right; exact h3
          · push Not at h1 h2 h3
            left; left; left
            exact ⟨hu, h2.1, h2.2.1, h2.2.2, h1.1, h1.2.1, h1.2.2, h3.1, h3.2.1, h3.2.2⟩
    have hnn : ∀ u : TriadIdx P.t P.ℓ,
        0 ≤ cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 :=
      fun _ => mod3_triCount_nonneg _ _ _ _ _ _
    have hsum_le : irregTriadTriples H P ε_triad ≤
        (∑ u ∈ goodIrreg, cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) +
        (∑ u ∈ N1, cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) +
        (∑ u ∈ N2, cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) +
        (∑ u ∈ N3, cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) := by
      have h0 := Finset.sum_le_sum_of_subset_of_nonneg hcov (fun u _ _ => hnn u)
      have ha := mod3_sum_union_le goodIrreg N1
        (fun u : TriadIdx P.t P.ℓ => cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) hnn
      have hb := mod3_sum_union_le (goodIrreg ∪ N1) N2
        (fun u : TriadIdx P.t P.ℓ => cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) hnn
      have hc := mod3_sum_union_le ((goodIrreg ∪ N1) ∪ N2) N3
        (fun u : TriadIdx P.t P.ℓ => cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) hnn
      unfold irregTriadTriples
      linarith
    have hb1 : ∑ u ∈ N1, cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 ≤
        (ε_triad / 4) * (n : ℝ) ^ 3 := by
      have h := irreg_pairs_triples_le P heq hn4 hbad_pairs
      have hn3 : 0 ≤ (n : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg _) 3
      nlinarith
    have hb2 : ∑ u ∈ N2, cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 ≤
        (ε_triad / 4) * (n : ℝ) ^ 3 := by
      have h := diag_triads_triples_le P heq hn4
      have ht_pos : (0 : ℝ) < (P.t : ℝ) := Nat.cast_pos.mpr P.ht
      have ht_ge : 24 / ε_triad ≤ (P.t : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr ht_big)
      have hdiv : 6 / (P.t : ℝ) ≤ ε_triad / 4 := by
        rw [div_le_iff₀ ht_pos]
        have h1 : 24 ≤ (P.t : ℝ) * ε_triad := (div_le_iff₀ hε).mp ht_ge
        linarith
      have hn3 : 0 ≤ (n : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg _) 3
      calc ∑ u ∈ N2, cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2
          ≤ 6 * (n : ℝ) ^ 3 / (P.t : ℝ) := h
        _ = (6 / (P.t : ℝ)) * (n : ℝ) ^ 3 := by ring
        _ ≤ (ε_triad / 4) * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hdiv hn3
    have hb3 : ∑ u ∈ N3, cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 ≤
        (ε_triad / 4) * (n : ℝ) ^ 3 := by
      have h := sparse_triads_triples_le P (le_of_lt hd_pos)
      have h3 : 3 * (P.ℓ : ℝ) * d_min = ε_triad / 4 := by
        dsimp only [d_min]
        field_simp [ne_of_gt hℓ_pos]
        ring
      rw [h3] at h
      exact h
    linarith
  -- Invoke `oracle.increment` on every triad `u ∈ goodIrreg`
  have horacle : ∀ u ∈ goodIrreg,
      ∃ (c12 c13 c23 : Fin n → Fin n → Fin r_cur),
        oracle.c_gain * ε_triad ^ 16 *
          cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 ≤
        ∑ i : Fin r_cur, ∑ j : Fin r_cur, ∑ k : Fin r_cur,
          let Q12 := fun x y => pairRel P u.2.2.2.1 x y && decide (c12 x y = i)
          let Q13 := fun x z => pairRel P u.2.2.2.2.1 x z && decide (c13 x z = j)
          let Q23 := fun y z => pairRel P u.2.2.2.2.2 y z && decide (c23 y z = k)
          triCount Q12 Q13 Q23 (cluster P u.1) (cluster P u.2.1) (cluster P u.2.2.1) *
            (triDens H Q12 Q13 Q23 (cluster P u.1) (cluster P u.2.1) (cluster P u.2.2.1) -
             triDens H (pairRel P u.2.2.2.1) (pairRel P u.2.2.2.2.1) (pairRel P u.2.2.2.2.2)
               (cluster P u.1) (cluster P u.2.1) (cluster P u.2.2.1)) ^ 2 := by
    intro u hu
    simp only [goodIrreg, irregTriads, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨hnot, _, _, _, hB12, hB13, hB23, hd12, hd13, hd23⟩
    have hcard_min : ∀ a : Fin P.t, oracle.n_min ε_triad d_min ≤ (cluster P a).card := by
      intro a
      have hdiv : oracle.n_min ε_triad d_min ≤ n / P.t :=
        (Nat.le_div_iff_mul_le P.ht).mpr (by rw [mul_comm]; exact hn_min)
      exact le_trans hdiv (heq a).1
    have hreg : ∀ a b : Fin P.t, ∀ α : Fin P.ℓ, (a, b) ∉ B →
        IsBipReg (pairRel P α) (cluster P a) (cluster P b) (oracle.δ_reg ε_triad d_min) := by
      intro a b α hnotB
      simp only [B, badBipPairs, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
        not_not] at hnotB
      exact isBipReg_mono hε_2 (hnotB α)
    exact oracle.increment H (pairRel P u.2.2.2.1) (pairRel P u.2.2.2.2.1) (pairRel P u.2.2.2.2.2)
      (cluster P u.1) (cluster P u.2.1) (cluster P u.2.2.1) ε_triad d_min hε hd_pos
      (hcard_min u.1) (hcard_min u.2.1) (hcard_min u.2.2.1)
      hd12 hd13 hd23
      (hreg u.1 u.2.1 u.2.2.2.1 hB12)
      (hreg u.1 u.2.2.1 u.2.2.2.2.1 hB13)
      (hreg u.2.1 u.2.2.1 u.2.2.2.2.2 hB23)
      hnot
  -- Default color in `Fin r_cur`
  let r0 : Fin r_cur := ⟨0, hr_cur⟩
  let col12 (u : TriadIdx P.t P.ℓ) : Fin n → Fin n → Fin r_cur :=
    if h : u ∈ goodIrreg then (horacle u h).choose else fun _ _ => r0
  let col13 (u : TriadIdx P.t P.ℓ) : Fin n → Fin n → Fin r_cur :=
    if h : u ∈ goodIrreg then (horacle u h).choose_spec.choose else fun _ _ => r0
  let col23 (u : TriadIdx P.t P.ℓ) : Fin n → Fin n → Fin r_cur :=
    if h : u ∈ goodIrreg then (horacle u h).choose_spec.choose_spec.choose else fun _ _ => r0
  -- Index type for all splits hitting an unordered pair `{u, v}` (`u < v`) and color `α`
  let SplitIdx := Fin 3 × Fin 2 × Fin P.t × Fin P.ℓ × Fin P.ℓ
  have hcard_split : Fintype.card (Fin P.ℓ × (SplitIdx → Fin r_cur)) =
      P.ℓ * r_cur ^ (6 * P.t * P.ℓ ^ 2) := by
    simp only [SplitIdx, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    congr 1; congr 1; ring
  let eCol : (Fin P.ℓ × (SplitIdx → Fin r_cur)) ≃ Fin (P.ℓ * r_cur ^ (6 * P.t * P.ℓ ^ 2)) :=
    Fintype.equivFinOfCardEq hcard_split
  -- Evaluate the split vector on an ordered pair `(x, y)` with `P.vcol x < P.vcol y`
  let rawVec (x y : Fin n) (idx : SplitIdx) : Fin r_cur :=
    let u := P.vcol x
    let v := P.vcol y
    let α := P.pcol x y
    match idx with
    | (pos, dir, w, β, γ) =>
      match pos.val, dir.val with
      | 0, 0 => col12 (u, v, w, α, β, γ) x y
      | 0, _ => col12 (v, u, w, α, β, γ) y x
      | 1, 0 => col13 (u, w, v, β, α, γ) x y
      | 1, _ => col13 (v, w, u, β, α, γ) y x
      | _, 0 => col23 (w, u, v, β, γ, α) x y
      | _, _ => col23 (w, v, u, β, γ, α) y x
  -- Symmetrize `rawVec` across `P.vcol x < P.vcol y` vs `P.vcol y < P.vcol x`
  let symVec (x y : Fin n) : SplitIdx → Fin r_cur :=
    if P.vcol x < P.vcol y then rawVec x y
    else if P.vcol y < P.vcol x then rawVec y x
    else fun _ => r0
  have hsymVec : ∀ x y, symVec x y = symVec y x := by
    intro x y
    dsimp only [symVec]
    rcases lt_trichotomy (P.vcol x) (P.vcol y) with hlt | heq_v | hgt
    · have hngt : ¬ P.vcol y < P.vcol x := not_lt_of_gt hlt
      simp [hlt, hngt]
    · simp [heq_v]
    · have hnlt : ¬ P.vcol x < P.vcol y := not_lt_of_gt hgt
      simp [hgt, hnlt]
  -- Define the refined `Partition3 n`
  let S : Partition3 n := {
    t := P.t
    ht := P.ht
    ℓ := P.ℓ * r_cur ^ (6 * P.t * P.ℓ ^ 2)
    hℓ := Nat.mul_pos P.hℓ (Nat.pow_pos hr_cur)
    vcol := P.vcol
    pcol := fun x y => eCol (P.pcol x y, symVec x y)
    pcol_symm := fun x y => by simp [P.pcol_symm x y, hsymVec x y]
  }
  let R : Refines S P := {
    vproj := id
    vproj_eq := fun _ => rfl
    pproj := fun _ _ α' => (eCol.symm α').1
    pproj_symm := fun _ _ _ => rfl
    pproj_eq := fun x y => by simp [S]
  }
  have hsub1 : IsSubdiv S P R 1 := by
    refine ⟨by simp [S], fun a => ?_⟩
    have h : Finset.univ.filter (fun u : Fin S.t => R.vproj u = a) = {a} := by
      ext u
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp [R]
    rw [h, Finset.card_singleton]
  have heqS : IsEquitable S := heq
  -- For each `u ∈ goodIrreg`, read off `col12 u`, `col13 u`, `col23 u` from `S.pcol`
  have hcell_var : ∀ u ∈ goodIrreg,
      oracle.c_gain * ε_triad ^ 16 *
        cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 ≤
      ∑ v ∈ Finset.univ.filter (fun v : TriadIdx S.t S.ℓ => cellProj R v = u),
        cellTriples S v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2 *
          (triDens H (pairRel S v.2.2.2.1) (pairRel S v.2.2.2.2.1) (pairRel S v.2.2.2.2.2)
            (cluster S v.1) (cluster S v.2.1) (cluster S v.2.2.1) -
           triDens H (pairRel P u.2.2.2.1) (pairRel P u.2.2.2.2.1) (pairRel P u.2.2.2.2.2)
            (cluster P u.1) (cluster P u.2.1) (cluster P u.2.2.1)) ^ 2 := by
    intro u hu
    rcases u with ⟨a, b, c, α, β, γ⟩
    have hu_props := hu
    simp only [goodIrreg, Finset.mem_filter] at hu_props
    rcases hu_props with ⟨_, hab, hac, hbc, _, _, _, _, _, _⟩
    -- Define the 3 projection maps `π12, π13, π23 : Fin S.ℓ → Fin r_cur` for `(a, b, c, α, β, γ)`
    let idx12 : SplitIdx :=
      if a < b then (⟨0, by omega⟩, ⟨0, by omega⟩, c, β, γ)
      else (⟨0, by omega⟩, ⟨1, by omega⟩, c, β, γ)
    let idx13 : SplitIdx :=
      if a < c then (⟨1, by omega⟩, ⟨0, by omega⟩, b, α, γ)
      else (⟨1, by omega⟩, ⟨1, by omega⟩, b, α, γ)
    let idx23 : SplitIdx :=
      if b < c then (⟨2, by omega⟩, ⟨0, by omega⟩, a, α, β)
      else (⟨2, by omega⟩, ⟨1, by omega⟩, a, α, β)
    let π12 : Fin S.ℓ → Fin r_cur := fun α' => (eCol.symm α').2 idx12
    let π13 : Fin S.ℓ → Fin r_cur := fun β' => (eCol.symm β').2 idx13
    let π23 : Fin S.ℓ → Fin r_cur := fun γ' => (eCol.symm γ').2 idx23
    let c12 : Fin n → Fin n → Fin r_cur := (horacle (a, b, c, α, β, γ) hu).choose
    let c13 : Fin n → Fin n → Fin r_cur := (horacle (a, b, c, α, β, γ) hu).choose_spec.choose
    let c23 : Fin n → Fin n → Fin r_cur :=
      (horacle (a, b, c, α, β, γ) hu).choose_spec.choose_spec.choose
    have hc12_eq : col12 (a, b, c, α, β, γ) = c12 := dif_pos hu
    have hc13_eq : col13 (a, b, c, α, β, γ) = c13 := dif_pos hu
    have hc23_eq : col23 (a, b, c, α, β, γ) = c23 := dif_pos hu
    have hπ12 : ∀ x y : Fin n, P.vcol x = a → P.vcol y = b → P.pcol x y = α →
        π12 (S.pcol x y) = c12 x y := by
      intro x y hx hy hp
      rw [← hc12_eq]
      simp only [π12, S, Equiv.symm_apply_apply]
      dsimp only [symVec]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · simp [hx, hy, hlt, idx12, rawVec, hp]
      · have hnlt : ¬ a < b := not_lt_of_gt hgt
        have hp' : P.pcol y x = α := by rw [P.pcol_symm, hp]
        simp [hx, hy, hnlt, hgt, idx12, rawVec, hp']
    have hπ13 : ∀ x z : Fin n, P.vcol x = a → P.vcol z = c → P.pcol x z = β →
        π13 (S.pcol x z) = c13 x z := by
      intro x z hx hz hp
      rw [← hc13_eq]
      simp only [π13, S, Equiv.symm_apply_apply]
      dsimp only [symVec]
      rcases lt_or_gt_of_ne hac with hlt | hgt
      · simp [hx, hz, hlt, idx13, rawVec, hp]
      · have hnlt : ¬ a < c := not_lt_of_gt hgt
        have hp' : P.pcol z x = β := by rw [P.pcol_symm, hp]
        simp [hx, hz, hnlt, hgt, idx13, rawVec, hp']
    have hπ23 : ∀ y z : Fin n, P.vcol y = b → P.vcol z = c → P.pcol y z = γ →
        π23 (S.pcol y z) = c23 y z := by
      intro y z hy hz hp
      rw [← hc23_eq]
      simp only [π23, S, Equiv.symm_apply_apply]
      dsimp only [symVec]
      rcases lt_or_gt_of_ne hbc with hlt | hgt
      · simp [hy, hz, hlt, idx23, rawVec, hp]
      · have hnlt : ¬ b < c := not_lt_of_gt hgt
        have hp' : P.pcol z y = γ := by rw [P.pcol_symm, hp]
        simp [hy, hz, hnlt, hgt, idx23, rawVec, hp']
    -- Apply `weighted_variance_refinement` on the fiber `F` of `cellProj R` over `(a, b, c, α, β, γ)`
    set F := Finset.univ.filter (fun v : TriadIdx S.t S.ℓ => cellProj R v = (a, b, c, α, β, γ))
    let fProj : TriadIdx S.t S.ℓ → Fin r_cur × Fin r_cur × Fin r_cur :=
      fun v => (π12 v.2.2.2.1, π13 v.2.2.2.2.1, π23 v.2.2.2.2.2)
    set wS : TriadIdx S.t S.ℓ → ℝ :=
      fun v => cellTriples S v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2
    set eS : TriadIdx S.t S.ℓ → ℝ :=
      fun v => triEdgeCount H (pairRel S v.2.2.2.1) (pairRel S v.2.2.2.2.1) (pairRel S v.2.2.2.2.2)
        (cluster S v.1) (cluster S v.2.1) (cluster S v.2.2.1)
    have hW_F : ∑ v ∈ F, wS v = cellTriples P a b c α β γ := by
      calc ∑ v ∈ F, wS v
          = ∑ v ∈ F, cellWeightedSum S (fun _ _ _ => 1) v := rfl
        _ = cellWeightedSum P (fun _ _ _ => 1) (a, b, c, α, β, γ) :=
            mod3_sum_cellWeightedSum_fiber R (fun _ _ _ => 1) (a, b, c, α, β, γ)
        _ = cellTriples P a b c α β γ := rfl
    have hE_F : ∑ v ∈ F, eS v =
        triEdgeCount H (pairRel P α) (pairRel P β) (pairRel P γ) (cluster P a) (cluster P b) (cluster P c) := by
      calc ∑ v ∈ F, eS v
          = ∑ v ∈ F, cellWeightedSum S (fun x y z => if H x y z then 1 else 0) v :=
            Finset.sum_congr rfl fun v _ => mod3_triEdgeCount_eq_weighted H S v
        _ = cellWeightedSum P (fun x y z => if H x y z then 1 else 0) (a, b, c, α, β, γ) :=
            mod3_sum_cellWeightedSum_fiber R (fun x y z => if H x y z then 1 else 0) (a, b, c, α, β, γ)
        _ = triEdgeCount H (pairRel P α) (pairRel P β) (pairRel P γ) (cluster P a) (cluster P b) (cluster P c) :=
            (mod3_triEdgeCount_eq_weighted H P (a, b, c, α, β, γ)).symm
    -- Fiber sum of `cellWeightedSum S g` over `F.filter (fProj · = (i, j, k))`
    have hsub_fib : ∀ (g : Fin n → Fin n → Fin n → ℝ) (i j k : Fin r_cur),
        ∑ v ∈ F.filter (fun v => fProj v = (i, j, k)), cellWeightedSum S g v =
        ∑ x ∈ cluster P a, ∑ y ∈ cluster P b, ∑ z ∈ cluster P c,
          if (pairRel P α x y && decide (c12 x y = i)) &&
             (pairRel P β x z && decide (c13 x z = j)) &&
             (pairRel P γ y z && decide (c23 y z = k))
          then g x y z else 0 := by
      intro g i j k
      set Fijk := F.filter (fun v => fProj v = (i, j, k))
      simp_rw [mod3_cellWeightedSum_eq_univ]
      calc ∑ v ∈ Fijk, ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
              (if (S.vcol x, S.vcol y, S.vcol z, S.pcol x y, S.pcol x z, S.pcol y z) = v
               then g x y z else 0)
          = ∑ x : Fin n, ∑ v ∈ Fijk, ∑ y : Fin n, ∑ z : Fin n,
              (if (S.vcol x, S.vcol y, S.vcol z, S.pcol x y, S.pcol x z, S.pcol y z) = v
               then g x y z else 0) := Finset.sum_comm
        _ = ∑ x : Fin n, ∑ y : Fin n, ∑ v ∈ Fijk, ∑ z : Fin n,
              (if (S.vcol x, S.vcol y, S.vcol z, S.pcol x y, S.pcol x z, S.pcol y z) = v
               then g x y z else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, ∑ v ∈ Fijk,
              (if (S.vcol x, S.vcol y, S.vcol z, S.pcol x y, S.pcol x z, S.pcol y z) = v
               then g x y z else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
              if (S.vcol x, S.vcol y, S.vcol z, S.pcol x y, S.pcol x z, S.pcol y z) ∈ Fijk
              then g x y z else 0 := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
              Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_ite_eq]
        _ = ∑ x ∈ cluster P a, ∑ y ∈ cluster P b, ∑ z ∈ cluster P c,
              if (pairRel P α x y && decide (c12 x y = i)) &&
                 (pairRel P β x z && decide (c13 x z = j)) &&
                 (pairRel P γ y z && decide (c23 y z = k))
              then g x y z else 0 := by
            unfold cluster
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : P.vcol x = a
            · simp only [hx, ↓reduceIte]
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun y _ => ?_
              by_cases hy : P.vcol y = b
              · simp only [hy, ↓reduceIte]
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun z _ => ?_
                by_cases hz : P.vcol z = c
                · simp only [hz, ↓reduceIte]
                  refine if_congr ?_ rfl rfl
                  dsimp only [Fijk, F]
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, cellProj, fProj,
                    R.vproj_eq, R.pproj_eq, Prod.mk.injEq, hx, hy, hz, pairRel,
                    Bool.and_eq_true, decide_eq_true_eq]
                  constructor
                  · rintro ⟨⟨hp1, hp2, hp3⟩, hc1, hc2, hc3⟩
                    rw [hπ12 x y hx hy hp1] at hc1
                    rw [hπ13 x z hx hz hp2] at hc2
                    rw [hπ23 y z hy hz hp3] at hc3
                    exact ⟨⟨⟨hp1, hc1⟩, ⟨hp2, hc2⟩⟩, ⟨hp3, hc3⟩⟩
                  · rintro ⟨⟨⟨hp1, hc1⟩, ⟨hp2, hc2⟩⟩, ⟨hp3, hc3⟩⟩
                    refine ⟨⟨hp1, hp2, hp3⟩, ?_, ?_, ?_⟩
                    · rw [hπ12 x y hx hy hp1]; exact hc1
                    · rw [hπ13 x z hx hz hp2]; exact hc2
                    · rw [hπ23 y z hy hz hp3]; exact hc3
                · simp only [hz, ↓reduceIte]
                  have hnotmem : (S.vcol x, S.vcol y, S.vcol z, S.pcol x y, S.pcol x z, S.pcol y z) ∉ Fijk := by
                    dsimp only [Fijk, F]
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cellProj,
                      R.vproj_eq, Prod.mk.injEq]
                    intro h; exact hz h.1.2.2.1
                  simp [hnotmem]
              · simp only [hy, ↓reduceIte]
                refine Finset.sum_eq_zero fun z _ => ?_
                have hnotmem : (S.vcol x, S.vcol y, S.vcol z, S.pcol x y, S.pcol x z, S.pcol y z) ∉ Fijk := by
                  dsimp only [Fijk, F]
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, cellProj,
                    R.vproj_eq, Prod.mk.injEq]
                  intro h; exact hy h.1.2.1
                simp [hnotmem]
            · simp only [hx, ↓reduceIte]
              refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
              have hnotmem : (S.vcol x, S.vcol y, S.vcol z, S.pcol x y, S.pcol x z, S.pcol y z) ∉ Fijk := by
                dsimp only [Fijk, F]
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, cellProj,
                  R.vproj_eq, Prod.mk.injEq]
                intro h; exact hx h.1.1
              simp [hnotmem]
    have href := weighted_variance_refinement F (Finset.univ : Finset (Fin r_cur × Fin r_cur × Fin r_cur))
      fProj (fun _ _ => Finset.mem_univ _) wS eS
      (fun _ _ => mod3_triCount_nonneg _ _ _ _ _ _)
      (fun _ _ h0 => mod3_triEdgeCount_eq_zero_of_triCount_zero H _ _ _ _ _ _ h0)
    simp only [hW_F, hE_F] at href
    have hor_spec :
        oracle.c_gain * ε_triad ^ 16 * cellTriples P a b c α β γ ≤
        ∑ i : Fin r_cur, ∑ j : Fin r_cur, ∑ k : Fin r_cur,
          let Q12 := fun x y => pairRel P α x y && decide (c12 x y = i)
          let Q13 := fun x z => pairRel P β x z && decide (c13 x z = j)
          let Q23 := fun y z => pairRel P γ y z && decide (c23 y z = k)
          triCount Q12 Q13 Q23 (cluster P a) (cluster P b) (cluster P c) *
            (triDens H Q12 Q13 Q23 (cluster P a) (cluster P b) (cluster P c) -
             triDens H (pairRel P α) (pairRel P β) (pairRel P γ)
               (cluster P a) (cluster P b) (cluster P c)) ^ 2 :=
      (horacle (a, b, c, α, β, γ) hu).choose_spec.choose_spec.choose_spec
    have hlhs_eq :
        (∑ q : Fin r_cur × Fin r_cur × Fin r_cur,
          (∑ v ∈ F.filter (fun v => fProj v = q), wS v) *
            ((∑ v ∈ F.filter (fun v => fProj v = q), eS v) /
              (∑ v ∈ F.filter (fun v => fProj v = q), wS v) -
             triEdgeCount H (pairRel P α) (pairRel P β) (pairRel P γ) (cluster P a) (cluster P b) (cluster P c) /
              cellTriples P a b c α β γ) ^ 2) =
        ∑ i : Fin r_cur, ∑ j : Fin r_cur, ∑ k : Fin r_cur,
          let Q12 := fun x y => pairRel P α x y && decide (c12 x y = i)
          let Q13 := fun x z => pairRel P β x z && decide (c13 x z = j)
          let Q23 := fun y z => pairRel P γ y z && decide (c23 y z = k)
          triCount Q12 Q13 Q23 (cluster P a) (cluster P b) (cluster P c) *
            (triDens H Q12 Q13 Q23 (cluster P a) (cluster P b) (cluster P c) -
             triDens H (pairRel P α) (pairRel P β) (pairRel P γ) (cluster P a) (cluster P b) (cluster P c)) ^ 2 := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      have hWijk : ∑ v ∈ F.filter (fun v => fProj v = (i, j, k)), wS v =
          triCount (fun x y => pairRel P α x y && decide (c12 x y = i))
            (fun x z => pairRel P β x z && decide (c13 x z = j))
            (fun y z => pairRel P γ y z && decide (c23 y z = k))
            (cluster P a) (cluster P b) (cluster P c) := by
        simpa only [wS, mod3_cellTriples_eq_weighted, triCount] using
          hsub_fib (fun _ _ _ => 1) i j k
      have hEijk : ∑ v ∈ F.filter (fun v => fProj v = (i, j, k)), eS v =
          triEdgeCount H (fun x y => pairRel P α x y && decide (c12 x y = i))
            (fun x z => pairRel P β x z && decide (c13 x z = j))
            (fun y z => pairRel P γ y z && decide (c23 y z = k))
            (cluster P a) (cluster P b) (cluster P c) := by
        have h := hsub_fib (fun x y z => if H x y z then 1 else 0) i j k
        simp only [eS, mod3_triEdgeCount_eq_weighted]
        rw [h]
        unfold triEdgeCount
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun z _ => ?_
        exact mod3_ite_and4 (H x y z)
          (pairRel P α x y && decide (c12 x y = i))
          (pairRel P β x z && decide (c13 x z = j))
          (pairRel P γ y z && decide (c23 y z = k))
      rw [hWijk, hEijk]
      simp only [triDens, cellTriples]
    rw [hlhs_eq] at href
    refine le_trans hor_spec (le_trans href (le_of_eq ?_))
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [wS, eS, triDens, cellTriples]
  -- Assemble global `energy3` increment using `energy3_sub_eq_variance`
  refine ⟨S, R, hsub1, heqS, rfl, rfl, ?_⟩
  have hvar := energy3_sub_eq_variance H R
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by have := P.ht; omega
    exact Nat.cast_pos.mpr this
  have hn3_pos : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hn_pos 3
  have hfib_all :
      (∑ v : TriadIdx S.t S.ℓ,
        let u := cellProj R v
        cellTriples S v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2 *
          (triDens H (pairRel S v.2.2.2.1) (pairRel S v.2.2.2.2.1) (pairRel S v.2.2.2.2.2)
            (cluster S v.1) (cluster S v.2.1) (cluster S v.2.2.1) -
           triDens H (pairRel P u.2.2.2.1) (pairRel P u.2.2.2.2.1) (pairRel P u.2.2.2.2.2)
            (cluster P u.1) (cluster P u.2.1) (cluster P u.2.2.1)) ^ 2) =
      ∑ u : TriadIdx P.t P.ℓ,
        ∑ v ∈ Finset.univ.filter (fun v : TriadIdx S.t S.ℓ => cellProj R v = u),
          cellTriples S v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2 *
            (triDens H (pairRel S v.2.2.2.1) (pairRel S v.2.2.2.2.1) (pairRel S v.2.2.2.2.2)
              (cluster S v.1) (cluster S v.2.1) (cluster S v.2.2.1) -
             triDens H (pairRel P u.2.2.2.1) (pairRel P u.2.2.2.2.1) (pairRel P u.2.2.2.2.2)
              (cluster P u.1) (cluster P u.2.1) (cluster P u.2.2.1)) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := cellProj R) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [hv]
  have hgain : oracle.c_gain * ε_triad ^ 17 / 4 ≤ energy3 H S - energy3 H P := by
    rw [hvar, le_div_iff₀ hn3_pos, hfib_all]
    have hsum_good :
        (oracle.c_gain * ε_triad ^ 16) *
          (∑ u ∈ goodIrreg, cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2) ≤
        ∑ u : TriadIdx P.t P.ℓ,
          ∑ v ∈ Finset.univ.filter (fun v : TriadIdx S.t S.ℓ => cellProj R v = u),
            cellTriples S v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2 *
              (triDens H (pairRel S v.2.2.2.1) (pairRel S v.2.2.2.2.1) (pairRel S v.2.2.2.2.2)
                (cluster S v.1) (cluster S v.2.1) (cluster S v.2.2.1) -
               triDens H (pairRel P u.2.2.2.1) (pairRel P u.2.2.2.2.1) (pairRel P u.2.2.2.2.2)
                (cluster P u.1) (cluster P u.2.1) (cluster P u.2.2.1)) ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ u ∈ goodIrreg,
              oracle.c_gain * ε_triad ^ 16 *
                cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2
          ≤ ∑ u ∈ goodIrreg,
              ∑ v ∈ Finset.univ.filter (fun v : TriadIdx S.t S.ℓ => cellProj R v = u),
                cellTriples S v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2 *
                  (triDens H (pairRel S v.2.2.2.1) (pairRel S v.2.2.2.2.1) (pairRel S v.2.2.2.2.2)
                    (cluster S v.1) (cluster S v.2.1) (cluster S v.2.2.1) -
                   triDens H (pairRel P u.2.2.2.1) (pairRel P u.2.2.2.2.1) (pairRel P u.2.2.2.2.2)
                    (cluster P u.1) (cluster P u.2.1) (cluster P u.2.2.1)) ^ 2 :=
            Finset.sum_le_sum hcell_var
        _ ≤ _ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => Finset.sum_nonneg fun _ _ =>
                mul_nonneg (mod3_triCount_nonneg _ _ _ _ _ _) (sq_nonneg _))
    have hc_pos : 0 < oracle.c_gain * ε_triad ^ 16 :=
      mul_pos oracle.hc_gain (pow_pos hε 16)
    have hmul := mul_le_mul_of_nonneg_left (le_of_lt hgood_triples) (le_of_lt hc_pos)
    have hrw : oracle.c_gain * ε_triad ^ 16 * (ε_triad / 4 * (n : ℝ) ^ 3) =
        oracle.c_gain * ε_triad ^ 17 / 4 * (n : ℝ) ^ 3 := by ring
    linarith
  linarith

/- ### Monotone envelopes for arbitrary `ε_pair : ℕ → ℝ` and `oracle.n_min` -/

/-- Antitone positive envelope of `f : ℕ → ℝ` over `{1, ..., L}`. -/
def minPosFrom1 (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 1
  | k + 1 => min (minPosFrom1 f k) (f (k + 1))

lemma minPosFrom1_pos {f : ℕ → ℝ} (hf : ∀ k, 1 ≤ k → 0 < f k) :
    ∀ L, 0 < minPosFrom1 f L
  | 0 => hf 1 (le_refl 1)
  | k + 1 => lt_min (minPosFrom1_pos hf k) (hf (k + 1) (by omega))

lemma minPosFrom1_le {f : ℕ → ℝ} :
    ∀ {ℓ L : ℕ}, 1 ≤ ℓ → ℓ ≤ L → minPosFrom1 f L ≤ f ℓ := by
  intro ℓ L
  induction L with
  | zero => intro h1 h2; omega
  | succ k ih =>
    intro h1 h2
    simp only [minPosFrom1]
    rcases eq_or_lt_of_le h2 with rfl | hlt
    · exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (ih h1 (by omega))

/-- Monotone envelope of `f : ℕ → ℕ` over `{0, ..., L}`. -/
def maxNatPrefix (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | k + 1 => max (maxNatPrefix f k) (f (k + 1))

lemma le_maxNatPrefix (f : ℕ → ℕ) : ∀ {ℓ L : ℕ}, ℓ ≤ L → f ℓ ≤ maxNatPrefix f L := by
  intro ℓ L
  induction L with
  | zero => intro h; rw [Nat.le_zero.mp h]; exact le_refl _
  | succ k ih =>
    intro h
    simp only [maxNatPrefix]
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_max_right _ _
    · exact le_trans (ih (by omega)) (le_max_left _ _)

/-- Required 2-regularity parameter for all pair-counts `1 ≤ ℓ ≤ L`. -/
def reg3_ε2 (oracle : TriadOctOracle) (ε_triad : ℝ) (ε_pair : ℕ → ℝ) (L : ℕ) : ℝ :=
  minPosFrom1 (fun ℓ => min (ε_pair ℓ) (oracle.δ_reg ε_triad (ε_triad / (12 * (ℓ : ℝ))))) L

lemma reg3_ε2_pos (oracle : TriadOctOracle) {ε_triad : ℝ} (hε : 0 < ε_triad)
    {ε_pair : ℕ → ℝ} (hεp : ∀ ℓ, 0 < ε_pair ℓ) (L : ℕ) :
    0 < reg3_ε2 oracle ε_triad ε_pair L := by
  refine minPosFrom1_pos (fun k hk => ?_) L
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  exact lt_min (hεp k) (oracle.hδ_reg ε_triad _ hε (by positivity))

lemma reg3_ε2_le_pair (oracle : TriadOctOracle) (ε_triad : ℝ) (ε_pair : ℕ → ℝ)
    {ℓ L : ℕ} (hℓ : 0 < ℓ) (hL : ℓ ≤ L) :
    reg3_ε2 oracle ε_triad ε_pair L ≤ ε_pair ℓ :=
  le_trans (minPosFrom1_le hℓ hL) (min_le_left _ _)

lemma reg3_ε2_le_oracle (oracle : TriadOctOracle) (ε_triad : ℝ) (ε_pair : ℕ → ℝ)
    {ℓ L : ℕ} (hℓ : 0 < ℓ) (hL : ℓ ≤ L) :
    reg3_ε2 oracle ε_triad ε_pair L ≤ oracle.δ_reg ε_triad (ε_triad / (12 * (ℓ : ℝ))) :=
  le_trans (minPosFrom1_le hℓ hL) (min_le_right _ _)

/-- Required minimum cluster size across all pair-counts `ℓ ≤ L`. -/
def reg3_nMin (oracle : TriadOctOracle) (ε_triad : ℝ) (L : ℕ) : ℕ :=
  maxNatPrefix (fun ℓ => oracle.n_min ε_triad (ε_triad / (12 * (ℓ : ℝ)))) L

/-- Monotone upper bound on `oracle.r` across all pair-counts `ℓ ≤ L`. -/
def reg3_rMax (oracle : TriadOctOracle) (ε_triad : ℝ) (L : ℕ) : ℕ :=
  max 1 (maxNatPrefix (fun ℓ => oracle.r (ε_triad / (12 * (ℓ : ℝ)))) L)

lemma reg3_rMax_pos (oracle : TriadOctOracle) (ε_triad : ℝ) (L : ℕ) :
    0 < reg3_rMax oracle ε_triad L :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

lemma reg3_r_le_rMax (oracle : TriadOctOracle) (ε_triad : ℝ) {ℓ L : ℕ} (hL : ℓ ≤ L) :
    oracle.r (ε_triad / (12 * (ℓ : ℝ))) ≤ reg3_rMax oracle ε_triad L :=
  le_trans (le_maxNatPrefix (fun k => oracle.r (ε_triad / (12 * (k : ℝ)))) hL) (le_max_right _ _)

/-- Recursive upper bounds `(T_max, L_max, N_max)` for `k` outer iterations of `regularity3`. -/
def outerBound (oracle : TriadOctOracle) (ε_triad : ℝ) (ε_pair : ℕ → ℝ) :
    ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, T, L => (T, L, 0)
  | k + 1, T, L =>
    let ε_bad := min ε_triad (ε_triad / 24)
    let ε_2 := reg3_ε2 oracle ε_triad ε_pair L
    let T' := reg2_M T 1 ε_bad ε_2
    let N_A := reg2_N T 1 ε_bad ε_2
    let N_B := max (4 * T') (T' * reg3_nMin oracle ε_triad L)
    let L' := L * (reg3_rMax oracle ε_triad L) ^ (6 * T' * L ^ 2)
    let res := outerBound oracle ε_triad ε_pair k T' L'
    (res.1, res.2.1, max (max N_A N_B) res.2.2)

lemma outerBound_ge_T (oracle : TriadOctOracle) (ε_triad : ℝ) (ε_pair : ℕ → ℝ) :
    ∀ k T L, T ≤ (outerBound oracle ε_triad ε_pair k T L).1
  | 0, T, _ => le_refl T
  | k + 1, T, L => by
    simp only [outerBound]
    have hT : T ≤ reg2_M T 1 (min ε_triad (ε_triad / 24)) (reg3_ε2 oracle ε_triad ε_pair L) := by
      simpa [reg2_M] using tTower_le_self (reg3_ε2 oracle ε_triad ε_pair L) T _
    exact le_trans hT (outerBound_ge_T oracle ε_triad ε_pair k _ _)

lemma outerBound_ge_L (oracle : TriadOctOracle) (ε_triad : ℝ) (ε_pair : ℕ → ℝ) :
    ∀ k T L, L ≤ (outerBound oracle ε_triad ε_pair k T L).2.1
  | 0, _, L => le_refl L
  | k + 1, T, L => by
    simp only [outerBound]
    have hL : L ≤ L * (reg3_rMax oracle ε_triad L) ^ (6 * reg2_M T 1 (min ε_triad (ε_triad / 24))
        (reg3_ε2 oracle ε_triad ε_pair L) * L ^ 2) :=
      Nat.le_mul_of_pos_right L (Nat.pow_pos (reg3_rMax_pos oracle ε_triad L))
    exact le_trans hL (outerBound_ge_L oracle ε_triad ε_pair k _ _)

/-- Bounded outer iteration for Theorem 3.1 (`regularity3`):
    in at most `k` iterations, either produces a regular `Partition3 n` or increases `energy3`
    by `k * (oracle.c_gain * ε_triad^17 / 4)`. -/
lemma regularity3_loop (oracle : TriadOctOracle)
    {ε_triad : ℝ} (hε : 0 < ε_triad)
    {ε_pair : ℕ → ℝ} (hεp : ∀ ℓ, 0 < ε_pair ℓ) :
    ∀ (k T L : ℕ) {n : ℕ} (H : Fin n → Fin n → Fin n → Bool) (P : Partition3 n)
      (_heq : IsEquitable P)
      (_ht_le : P.t ≤ T) (_hℓ_le : P.ℓ ≤ L)
      (_ht_big : ⌈24 / ε_triad⌉₊ ≤ P.t)
      (_hn : (outerBound oracle ε_triad ε_pair k T L).2.2 ≤ n),
      (∃ (S : Partition3 n) (R : Refines S P) (m : ℕ),
        1 ≤ m ∧ IsSubdiv S P R m ∧ IsEquitable S ∧
        S.t ≤ (outerBound oracle ε_triad ε_pair k T L).1 ∧
        S.ℓ ≤ (outerBound oracle ε_triad ε_pair k T L).2.1 ∧
        ((badBipPairs S.vcol S.pcol (ε_pair S.ℓ)).card : ℝ) ≤ ε_triad * (S.t : ℝ) ^ 2 ∧
        irregTriadTriples H S ε_triad ≤ ε_triad * (n : ℝ) ^ 3)
      ∨
      (∃ (S : Partition3 n) (R : Refines S P) (m : ℕ),
        1 ≤ m ∧ IsSubdiv S P R m ∧ IsEquitable S ∧
        S.t ≤ (outerBound oracle ε_triad ε_pair k T L).1 ∧
        S.ℓ ≤ (outerBound oracle ε_triad ε_pair k T L).2.1 ∧
        energy3 H P + (k : ℝ) * (oracle.c_gain * ε_triad ^ 17 / 4) ≤ energy3 H S) := by
  intro k
  induction k with
  | zero =>
    intro T L n H P heq ht_le hℓ_le _ht_big _hn
    right
    refine ⟨P, refines_refl P, 1, le_refl 1, isSubdiv_refl P, heq, ht_le, hℓ_le, by simp⟩
  | succ k ih =>
    intro T L n H P heq ht_le hℓ_le ht_big hn
    set ε_bad := min ε_triad (ε_triad / 24)
    set ε_2 := reg3_ε2 oracle ε_triad ε_pair L
    set T' := reg2_M T 1 ε_bad ε_2
    set N_A := reg2_N T 1 ε_bad ε_2
    set N_B := max (4 * T') (T' * reg3_nMin oracle ε_triad L)
    set L' := L * (reg3_rMax oracle ε_triad L) ^ (6 * T' * L ^ 2)
    have hε_bad_pos : 0 < ε_bad := lt_min hε (by positivity)
    have hε_2_pos : 0 < ε_2 := reg3_ε2_pos oracle hε hεp L
    have hn_NA : N_A ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn_NB : N_B ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_rec : (outerBound oracle ε_triad ε_pair k T' L').2.2 ≤ n :=
      le_trans (le_max_right _ _) hn
    -- Sub-step A: 2-regularize `P` keeping `ℓ` fixed
    have hn_P : reg2_N P.t 1 ε_bad ε_2 ≤ n :=
      le_trans (reg2_N_mono_t (m_min := 1) ht_le ε_bad ε_2) hn_NA
    obtain ⟨Q, R1, m1, hm1, hsub1, heqQ, hQℓ, hQt_le_P, hbadQ⟩ :=
      partition3_regularize2 P heq (le_refl 1) hε_bad_pos hε_2_pos hn_P
    have hQt_le : Q.t ≤ T' := le_trans hQt_le_P (reg2_M_mono_t (m_min := 1) ht_le ε_bad ε_2)
    have hQℓ_le : Q.ℓ ≤ L := by rw [hQℓ]; exact hℓ_le
    have hQt_big : ⌈24 / ε_triad⌉₊ ≤ Q.t := by
      have h1 : P.t ≤ P.t * m1 := Nat.le_mul_of_pos_right P.t (by omega)
      rw [hsub1.1]
      exact le_trans ht_big h1
    have hE_PQ : energy3 H P ≤ energy3 H Q := energy3_mono H R1
    -- Check if `Q` already satisfies triad regularity
    by_cases htriad : irregTriadTriples H Q ε_triad ≤ ε_triad * (n : ℝ) ^ 3
    · left
      have hbad_pair_Q : ((badBipPairs Q.vcol Q.pcol (ε_pair Q.ℓ)).card : ℝ) ≤
          ε_triad * (Q.t : ℝ) ^ 2 := by
        have hsub_bad : badBipPairs Q.vcol Q.pcol (ε_pair Q.ℓ) ⊆ badBipPairs Q.vcol Q.pcol ε_2 := by
          intro p hp
          simp only [badBipPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rcases hp with ⟨α, hnot⟩
          refine ⟨α, fun hreg => hnot (isBipReg_mono ?_ hreg)⟩
          exact reg3_ε2_le_pair oracle ε_triad ε_pair Q.hℓ hQℓ_le
        have hcard_le : ((badBipPairs Q.vcol Q.pcol (ε_pair Q.ℓ)).card : ℝ) ≤
            ((badBipPairs Q.vcol Q.pcol ε_2).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub_bad)
        have hε_le : ε_bad ≤ ε_triad := min_le_left _ _
        have hQt2 : 0 ≤ (Q.t : ℝ) ^ 2 := sq_nonneg _
        exact le_trans hcard_le (le_trans hbadQ (mul_le_mul_of_nonneg_right hε_le hQt2))
      refine ⟨Q, R1, m1, hm1, hsub1, heqQ, ?_, ?_, hbad_pair_Q, htriad⟩
      · exact le_trans hQt_le (outerBound_ge_T oracle ε_triad ε_pair k T' L')
      · have hL_le : L ≤ L' := Nat.le_mul_of_pos_right L (Nat.pow_pos (reg3_rMax_pos oracle ε_triad L))
        exact le_trans hQℓ_le (le_trans hL_le (outerBound_ge_L oracle ε_triad ε_pair k T' L'))
    · -- Sub-step B: simultaneous octahedral pair refinement on `Q`
      push Not at htriad
      have hn4Q : 4 * Q.t ≤ n :=
        le_trans (Nat.mul_le_mul_left 4 hQt_le) (le_trans (le_max_left _ _) hn_NB)
      have hnminQ : Q.t * oracle.n_min ε_triad (ε_triad / (12 * (Q.ℓ : ℝ))) ≤ n := by
        have h1 : oracle.n_min ε_triad (ε_triad / (12 * (Q.ℓ : ℝ))) ≤ reg3_nMin oracle ε_triad L :=
          le_maxNatPrefix (fun ℓ => oracle.n_min ε_triad (ε_triad / (12 * (ℓ : ℝ)))) hQℓ_le
        exact le_trans (Nat.mul_le_mul hQt_le h1) (le_trans (le_max_right _ _) hn_NB)
      obtain ⟨Q', R2, hsub2, heqQ', hQ't, hQ'ℓ, hgainQ⟩ :=
        simultaneous_oct_refine oracle H Q heqQ hε (min_le_right _ _)
          (reg3_ε2_le_oracle oracle ε_triad ε_pair Q.hℓ hQℓ_le)
          hQt_big hn4Q hnminQ hbadQ htriad
      have hQ't_le : Q'.t ≤ T' := by rw [hQ't]; exact hQt_le
      have hQ't_big : ⌈24 / ε_triad⌉₊ ≤ Q'.t := by rw [hQ't]; exact hQt_big
      have hQ'ℓ_le : Q'.ℓ ≤ L' := by
        rw [hQ'ℓ]
        have hexp : 6 * Q.t * Q.ℓ ^ 2 ≤ 6 * T' * L ^ 2 := by
          have hsq : Q.ℓ ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hQℓ_le 2
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 6 hQt_le) hsq
        have hr_le : oracle.r (ε_triad / (12 * (Q.ℓ : ℝ))) ≤ reg3_rMax oracle ε_triad L :=
          reg3_r_le_rMax oracle ε_triad hQℓ_le
        have hpow1 : (oracle.r (ε_triad / (12 * (Q.ℓ : ℝ)))) ^ (6 * Q.t * Q.ℓ ^ 2) ≤
            (reg3_rMax oracle ε_triad L) ^ (6 * Q.t * Q.ℓ ^ 2) :=
          Nat.pow_le_pow_left hr_le _
        have hpow2 : (reg3_rMax oracle ε_triad L) ^ (6 * Q.t * Q.ℓ ^ 2) ≤
            (reg3_rMax oracle ε_triad L) ^ (6 * T' * L ^ 2) :=
          Nat.pow_le_pow_right (reg3_rMax_pos oracle ε_triad L) hexp
        exact Nat.mul_le_mul hQℓ_le (le_trans hpow1 hpow2)
      let hR12 : Refines Q' P := refines_trans R2 R1
      have hsub12 : IsSubdiv Q' P hR12 m1 := by
        simpa only [mul_one] using isSubdiv_trans hsub2 hsub1
      have hih := ih T' L' H Q' heqQ' hQ't_le hQ'ℓ_le hQ't_big hn_rec
      rcases hih with ⟨S, R3, m3, hm3, hsub3, heqS, hSt, hSℓ, hbadS, htriadS⟩ |
                      ⟨S, R3, m3, hm3, hsub3, heqS, hSt, hSℓ, hgainS⟩
      · left
        refine ⟨S, refines_trans R3 hR12, m1 * m3,
          Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
          isSubdiv_trans hsub3 hsub12, heqS, hSt, hSℓ, hbadS, htriadS⟩
      · right
        refine ⟨S, refines_trans R3 hR12, m1 * m3,
          Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
          isSubdiv_trans hsub3 hsub12, heqS, hSt, hSℓ, ?_⟩
        push_cast
        linarith

/-- Theorem 3.1 (`regularity3`): Ordinary 3-Graph Regularity (Non-Equitable Pairs).
    Refines any equitable `P_in : Partition3 n` (with `P_in.t = t_in`, `P_in.ℓ = ℓ_in`)
    into an equitable subdivision `S` with `m_min ≤ m`, `S.t ≤ M_reg`, `S.ℓ ≤ M_reg`,
    at most `ε_triad * S.t^2` cluster pairs failing `∀ α, IsBipReg (pairRel S α) ... (ε_pair S.ℓ)`,
    and at most `ε_triad * n^3` ordered triples lying in irregular triads. -/
theorem regularity3 (oracle : TriadOctOracle)
    (t_in ℓ_in m_min : ℕ) (_ht_in : 0 < t_in) (_hℓ_in : 0 < ℓ_in) (_hm_min : 1 ≤ m_min)
    (ε_triad : ℝ) (hε : 0 < ε_triad)
    (ε_pair : ℕ → ℝ) (hεp : ∀ ℓ, 0 < ε_pair ℓ) :
    ∃ M_reg N0 : ℕ, ∀ (n : ℕ), N0 ≤ n →
      ∀ (H : Fin n → Fin n → Fin n → Bool) (P_in : Partition3 n),
        IsEquitable P_in → P_in.t = t_in → P_in.ℓ = ℓ_in →
        ∃ (S : Partition3 n) (R : Refines S P_in) (m : ℕ),
          m_min ≤ m ∧
          IsSubdiv S P_in R m ∧
          IsEquitable S ∧
          S.t ≤ M_reg ∧
          S.ℓ ≤ M_reg ∧
          ((badBipPairs S.vcol S.pcol (ε_pair S.ℓ)).card : ℝ) ≤ ε_triad * (S.t : ℝ) ^ 2 ∧
          irregTriadTriples H S ε_triad ≤ ε_triad * (n : ℝ) ^ 3 := by
  let m0 : ℕ := max m_min (max 1 ⌈24 / ε_triad⌉₊)
  have hm0_ge_min : m_min ≤ m0 := le_max_left _ _
  have hm0_pos : 0 < m0 := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) (le_max_right _ _))
  have hm0_big : ⌈24 / ε_triad⌉₊ ≤ m0 := le_trans (le_max_right _ _) (le_max_right _ _)
  let step_gain : ℝ := oracle.c_gain * ε_triad ^ 17 / 4
  have hgain_pos : 0 < step_gain := by
    have := oracle.hc_gain; positivity
  let K_max : ℕ := ⌈1 / step_gain⌉₊ + 1
  let bnd := outerBound oracle ε_triad ε_pair K_max (t_in * m0) ℓ_in
  refine ⟨max bnd.1 bnd.2.1, bnd.2.2, ?_⟩
  intro n hn H P_in heq_in ht_eq hℓ_eq
  -- Initial equitable subdivision by `m0` so that `P0.t ≥ ⌈24 / ε_triad⌉₊` and `m_min ≤ m0`
  obtain ⟨vcol0, heq0, hproj0⟩ := equitableSimpleSubdiv P_in.ht hm0_pos P_in.vcol heq_in
  let P0 : Partition3 n := {
    t := P_in.t * m0
    ht := Nat.mul_pos P_in.ht hm0_pos
    ℓ := P_in.ℓ
    hℓ := P_in.hℓ
    vcol := vcol0
    pcol := P_in.pcol
    pcol_symm := P_in.pcol_symm
  }
  let R0 : Refines P0 P_in := {
    vproj := fun u => ⟨u.val / m0, (Nat.div_lt_iff_lt_mul hm0_pos).mpr u.isLt⟩
    vproj_eq := fun x => Fin.ext (hproj0 x)
    pproj := fun _ _ α => α
    pproj_symm := fun _ _ _ => rfl
    pproj_eq := fun _ _ => rfl
  }
  have hsub0 : IsSubdiv P0 P_in R0 m0 := by
    refine ⟨rfl, fun a => ?_⟩
    have hfilt : Finset.univ.filter (fun u : Fin (P_in.t * m0) => R0.vproj u = a) =
        Finset.univ.filter (fun u : Fin (P_in.t * m0) => u.val / m0 = a.val) := by
      ext u
      rw [Finset.mem_filter, Finset.mem_filter]
      simp [R0, Fin.ext_iff]
    rw [hfilt]
    exact mod3_div_fiber_card hm0_pos a
  have hP0t_le : P0.t ≤ t_in * m0 := by simp [P0, ht_eq]
  have hP0ℓ_le : P0.ℓ ≤ ℓ_in := by simp [P0, hℓ_eq]
  have hP0t_big : ⌈24 / ε_triad⌉₊ ≤ P0.t := by
    have h1 : m0 ≤ P_in.t * m0 := Nat.le_mul_of_pos_left m0 P_in.ht
    exact le_trans hm0_big h1
  have hloop := regularity3_loop oracle hε hεp K_max (t_in * m0) ℓ_in H P0
    heq0 hP0t_le hP0ℓ_le hP0t_big hn
  rcases hloop with ⟨S, R1, m1, hm1, hsub1, heqS, hSt, hSℓ, hbadS, htriadS⟩ |
                    ⟨S, _R1, _m1, _hm1, _hsub1, _heqS, _hSt, _hSℓ, hgainS⟩
  · refine ⟨S, refines_trans R1 R0, m0 * m1,
      le_trans hm0_ge_min (Nat.le_mul_of_pos_right m0 (by omega)),
      isSubdiv_trans hsub1 hsub0, heqS,
      le_trans hSt (le_max_left _ _),
      le_trans hSℓ (le_max_right _ _),
      hbadS, htriadS⟩
  · exfalso
    have hK_gt : 1 < (K_max : ℝ) * step_gain := by
      have hceil : 1 / step_gain ≤ (⌈1 / step_gain⌉₊ : ℝ) := Nat.le_ceil _
      have hK_cast : (K_max : ℝ) = (⌈1 / step_gain⌉₊ : ℝ) + 1 := by simp [K_max]
      have h1 : 1 ≤ (⌈1 / step_gain⌉₊ : ℝ) * step_gain := by
        have hmul := mul_le_mul_of_nonneg_right hceil (le_of_lt hgain_pos)
        have hsimp : (1 / step_gain) * step_gain = 1 := one_div_mul_cancel (ne_of_gt hgain_pos)
        linarith
      rw [hK_cast]
      linarith
    have h0 := energy3_nonneg H P0
    have h1 := energy3_le_one H S
    change energy3 H P0 + (K_max : ℝ) * step_gain ≤ energy3 H S at hgainS
    linarith

end Regularity3

/-
## Part 5: Connecting Module 1 + Module 2 to `TriadOctOracle` and Bridging to `H3`
-/

section BridgeToH3

private lemma h3_ite1_mul (a b : Bool) :
    (if a then (1 : ℝ) else 0) * (if b then (1 : ℝ) else 0) =
      if a && b then (1 : ℝ) else 0 := by
  cases a <;> cases b <;> simp

lemma octCount_eq_octCount1 {α β γ : Type*}
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ) :
    octCount P12 P13 P23 U V W = octCount1 P12 P13 P23 U V W := by
  unfold octCount octCount1 octSum isOct
  refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ =>
    Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun y1 _ =>
    Finset.sum_congr rfl fun z0 _ => Finset.sum_congr rfl fun z1 _ => ?_
  simp only [h3_ite1_mul]
  refine if_congr ?_ rfl rfl
  simp only [Bool.and_eq_true]
  tauto

lemma triCount_sub_le {α β γ : Type*}
    {P12 : α → β → Bool} {P13 : α → γ → Bool} {P23 : β → γ → Bool}
    {U U0 : Finset α} {V V0 : Finset β} {W W0 : Finset γ} {ε : ℝ}
    (h12 : IsBipReg P12 U V ε) (h13 : IsBipReg P13 U W ε) (h23 : IsBipReg P23 V W ε)
    (hε : 0 ≤ ε) (hU0 : U0 ⊆ U) (hV0 : V0 ⊆ V) (hW0 : W0 ⊆ W) :
    triCount P12 P13 P23 U0 V0 W0 ≤
      bipDens P12 U V * bipDens P13 U W * bipDens P23 V W *
        (U0.card : ℝ) * (V0.card : ℝ) * (W0.card : ℝ) +
      7 * ε * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) := by
  let d12 := bipDens P12 U V
  let d13 := bipDens P13 U W
  let d23 := bipDens P23 V W
  have hd12_0 : 0 ≤ d12 := bipDens_nonneg P12 U V
  have hd12_1 : d12 ≤ 1 := bipDens_le_one P12 U V
  have hd23_0 : 0 ≤ d23 := bipDens_nonneg P23 V W
  have hd23_1 : d23 ≤ 1 := bipDens_le_one P23 V W
  have hU0c : (U0.card : ℝ) ≤ (U.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hU0)
  have hV0c : (V0.card : ℝ) ≤ (V.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hV0)
  rw [triCount_eq_sum_bipSum]
  have hpt : ∀ x ∈ U0,
      bipSum P23 (V0.filter (fun y => P12 x y = true)) (W0.filter (fun z => P13 x z = true)) ≤
        d12 * d13 * d23 * (V0.card : ℝ) * (W0.card : ℝ) +
        ε * (V.card : ℝ) * (W.card : ℝ) +
        (W.card : ℝ) * |((V0.filter (fun y => P12 x y = true)).card : ℝ) - d12 * (V0.card : ℝ)| +
        (V.card : ℝ) * |((W0.filter (fun z => P13 x z = true)).card : ℝ) - d13 * (W0.card : ℝ)| := by
    intro x _
    let Vx := V0.filter (fun y => P12 x y = true)
    let Wx := W0.filter (fun z => P13 x z = true)
    have hVx_sub : Vx ⊆ V := Finset.Subset.trans (Finset.filter_subset _ _) hV0
    have hWx_sub : Wx ⊆ W := Finset.Subset.trans (Finset.filter_subset _ _) hW0
    have hWx_c : (Wx.card : ℝ) ≤ (W.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hWx_sub)
    have hb23 := (abs_le.mp (bipReg_sum_sub_le h23 hε hVx_sub hWx_sub)).2
    have h1 : d23 * ((Vx.card : ℝ) - d12 * (V0.card : ℝ)) * (Wx.card : ℝ) ≤
        (W.card : ℝ) * |(Vx.card : ℝ) - d12 * (V0.card : ℝ)| := by
      have ha : (Vx.card : ℝ) - d12 * (V0.card : ℝ) ≤ |(Vx.card : ℝ) - d12 * (V0.card : ℝ)| :=
        le_abs_self _
      have hm1 : d23 * ((Vx.card : ℝ) - d12 * (V0.card : ℝ)) ≤
          |(Vx.card : ℝ) - d12 * (V0.card : ℝ)| :=
        le_trans (mul_le_mul_of_nonneg_left ha hd23_0)
          (mul_le_of_le_one_left (abs_nonneg _) hd23_1)
      have hm2 : d23 * ((Vx.card : ℝ) - d12 * (V0.card : ℝ)) * (Wx.card : ℝ) ≤
          |(Vx.card : ℝ) - d12 * (V0.card : ℝ)| * (W.card : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right hm1 (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left hWx_c (abs_nonneg _))
      rw [mul_comm |(Vx.card : ℝ) - d12 * (V0.card : ℝ)| (W.card : ℝ)] at hm2
      exact hm2
    have h2 : d23 * (d12 * (V0.card : ℝ)) * ((Wx.card : ℝ) - d13 * (W0.card : ℝ)) ≤
        (V.card : ℝ) * |(Wx.card : ℝ) - d13 * (W0.card : ℝ)| := by
      have ha : (Wx.card : ℝ) - d13 * (W0.card : ℝ) ≤ |(Wx.card : ℝ) - d13 * (W0.card : ℝ)| :=
        le_abs_self _
      have hc : d23 * (d12 * (V0.card : ℝ)) ≤ (V.card : ℝ) := by
        have h12v : d12 * (V0.card : ℝ) ≤ (V.card : ℝ) :=
          le_trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hd12_1) hV0c
        exact le_trans (mul_le_of_le_one_left (by positivity) hd23_1) h12v
      exact le_trans (mul_le_mul_of_nonneg_left ha (by positivity))
        (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
    have hid : d23 * (Vx.card : ℝ) * (Wx.card : ℝ) =
        d12 * d13 * d23 * (V0.card : ℝ) * (W0.card : ℝ) +
        d23 * ((Vx.card : ℝ) - d12 * (V0.card : ℝ)) * (Wx.card : ℝ) +
        d23 * (d12 * (V0.card : ℝ)) * ((Wx.card : ℝ) - d13 * (W0.card : ℝ)) := by ring
    linarith
  have hs12 : ∑ x ∈ U0, |((V0.filter (fun y => P12 x y = true)).card : ℝ) - d12 * (V0.card : ℝ)| ≤
      3 * ε * (U.card : ℝ) * (V.card : ℝ) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hU0 (fun _ _ _ => abs_nonneg _))
      (bipReg_sum_abs_deg_sub h12 hε hV0)
  have hs13 : ∑ x ∈ U0, |((W0.filter (fun z => P13 x z = true)).card : ℝ) - d13 * (W0.card : ℝ)| ≤
      3 * ε * (U.card : ℝ) * (W.card : ℝ) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hU0 (fun _ _ _ => abs_nonneg _))
      (bipReg_sum_abs_deg_sub h13 hε hW0)
  calc ∑ x ∈ U0, bipSum P23 (V0.filter (fun y => P12 x y = true)) (W0.filter (fun z => P13 x z = true))
      ≤ ∑ x ∈ U0, (d12 * d13 * d23 * (V0.card : ℝ) * (W0.card : ℝ) +
          ε * (V.card : ℝ) * (W.card : ℝ) +
          (W.card : ℝ) * |((V0.filter (fun y => P12 x y = true)).card : ℝ) - d12 * (V0.card : ℝ)| +
          (V.card : ℝ) * |((W0.filter (fun z => P13 x z = true)).card : ℝ) - d13 * (W0.card : ℝ)|) :=
        Finset.sum_le_sum hpt
    _ = (U0.card : ℝ) * (d12 * d13 * d23 * (V0.card : ℝ) * (W0.card : ℝ)) +
        (U0.card : ℝ) * (ε * (V.card : ℝ) * (W.card : ℝ)) +
        (W.card : ℝ) * (∑ x ∈ U0, |((V0.filter (fun y => P12 x y = true)).card : ℝ) - d12 * (V0.card : ℝ)|) +
        (V.card : ℝ) * (∑ x ∈ U0, |((W0.filter (fun z => P13 x z = true)).card : ℝ) - d13 * (W0.card : ℝ)|) := by
        simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    _ ≤ (U0.card : ℝ) * (d12 * d13 * d23 * (V0.card : ℝ) * (W0.card : ℝ)) +
        (U.card : ℝ) * (ε * (V.card : ℝ) * (W.card : ℝ)) +
        (W.card : ℝ) * (3 * ε * (U.card : ℝ) * (V.card : ℝ)) +
        (V.card : ℝ) * (3 * ε * (U.card : ℝ) * (W.card : ℝ)) := by
        have hεU : (U0.card : ℝ) * (ε * (V.card : ℝ) * (W.card : ℝ)) ≤
            (U.card : ℝ) * (ε * (V.card : ℝ) * (W.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hU0c (by positivity)
        have hW : (W.card : ℝ) * (∑ x ∈ U0, |((V0.filter (fun y => P12 x y = true)).card : ℝ) - d12 * (V0.card : ℝ)|) ≤
            (W.card : ℝ) * (3 * ε * (U.card : ℝ) * (V.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hs12 (Nat.cast_nonneg _)
        have hV : (V.card : ℝ) * (∑ x ∈ U0, |((W0.filter (fun z => P13 x z = true)).card : ℝ) - d13 * (W0.card : ℝ)|) ≤
            (V.card : ℝ) * (3 * ε * (U.card : ℝ) * (W.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hs13 (Nat.cast_nonneg _)
        linarith
    _ = d12 * d13 * d23 * (U0.card : ℝ) * (V0.card : ℝ) * (W0.card : ℝ) +
        7 * ε * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) := by ring

lemma bipReg_two_graph_abs_sum {α β γ : Type*}
    {P : α → β → Bool} {Q : α → γ → Bool}
    {A : Finset α} {B : Finset β} {C : Finset γ} {ε : ℝ}
    (hP : IsBipReg P A B ε) (hQ : IsBipReg Q A C ε) (hε : 0 ≤ ε) :
    ∑ b ∈ B, ∑ c ∈ C,
      |((A.filter (fun a => (P a b && Q a c) = true)).card : ℝ) -
        bipDens P A B * bipDens Q A C * (A.card : ℝ)| ≤
      6 * ε * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) := by
  let dP := bipDens P A B
  let dQ := bipDens Q A C
  have hdQ0 : 0 ≤ dQ := bipDens_nonneg Q A C
  have hdQ1 : dQ ≤ 1 := bipDens_le_one Q A C
  have hfilt : ∀ b c,
      A.filter (fun a => (P a b && Q a c) = true) =
      (A.filter (fun a => P a b = true)).filter (fun a => Q a c = true) := by
    intro b c
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun a _ => iff_of_eq (Bool.and_eq_true (P a b) (Q a c))
  have hpt : ∀ b ∈ B, ∀ c ∈ C,
      |((A.filter (fun a => (P a b && Q a c) = true)).card : ℝ) - dP * dQ * (A.card : ℝ)| ≤
      |(((A.filter (fun a => P a b = true)).filter (fun a => Q a c = true)).card : ℝ) -
        dQ * ((A.filter (fun a => P a b = true)).card : ℝ)| +
      |((A.filter (fun a => P a b = true)).card : ℝ) - dP * (A.card : ℝ)| := by
    intro b _ c _
    rw [hfilt b c]
    let Ab := A.filter (fun a => P a b = true)
    let Abc := Ab.filter (fun a => Q a c = true)
    have hsp : (Abc.card : ℝ) - dP * dQ * (A.card : ℝ) =
        ((Abc.card : ℝ) - dQ * (Ab.card : ℝ)) + dQ * ((Ab.card : ℝ) - dP * (A.card : ℝ)) := by ring
    calc |(Abc.card : ℝ) - dP * dQ * (A.card : ℝ)|
        = |((Abc.card : ℝ) - dQ * (Ab.card : ℝ)) + dQ * ((Ab.card : ℝ) - dP * (A.card : ℝ))| := by
          rw [hsp]
      _ ≤ |(Abc.card : ℝ) - dQ * (Ab.card : ℝ)| + |dQ * ((Ab.card : ℝ) - dP * (A.card : ℝ))| :=
          abs_add_le _ _
      _ = |(Abc.card : ℝ) - dQ * (Ab.card : ℝ)| + dQ * |(Ab.card : ℝ) - dP * (A.card : ℝ)| := by
          rw [abs_mul, abs_of_nonneg hdQ0]
      _ ≤ |(Abc.card : ℝ) - dQ * (Ab.card : ℝ)| + |(Ab.card : ℝ) - dP * (A.card : ℝ)| := by
          have := mul_le_of_le_one_left (abs_nonneg ((Ab.card : ℝ) - dP * (A.card : ℝ))) hdQ1
          linarith
  have h1 : ∑ b ∈ B, ∑ c ∈ C,
      |(((A.filter (fun a => P a b = true)).filter (fun a => Q a c = true)).card : ℝ) -
        dQ * ((A.filter (fun a => P a b = true)).card : ℝ)| ≤
      3 * ε * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) := by
    have hinner : ∀ b ∈ B,
        ∑ c ∈ C,
          |(((A.filter (fun a => P a b = true)).filter (fun a => Q a c = true)).card : ℝ) -
            dQ * ((A.filter (fun a => P a b = true)).card : ℝ)| ≤
          3 * ε * (C.card : ℝ) * (A.card : ℝ) := by
      intro b _
      have hsub := bipReg_sum_abs_deg_sub hQ.symm hε (Finset.filter_subset (fun a => P a b = true) A)
      rw [bipDens_symm] at hsub
      exact hsub
    calc ∑ b ∈ B, ∑ c ∈ C,
          |(((A.filter (fun a => P a b = true)).filter (fun a => Q a c = true)).card : ℝ) -
            dQ * ((A.filter (fun a => P a b = true)).card : ℝ)|
        ≤ ∑ _b ∈ B, (3 * ε * (C.card : ℝ) * (A.card : ℝ)) := Finset.sum_le_sum hinner
      _ = 3 * ε * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have h2 : ∑ b ∈ B, ∑ _c ∈ C,
      |((A.filter (fun a => P a b = true)).card : ℝ) - dP * (A.card : ℝ)| ≤
      3 * ε * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) := by
    have hP' : ∑ b ∈ B, |((A.filter (fun a => P a b = true)).card : ℝ) - dP * (A.card : ℝ)| ≤
        3 * ε * (B.card : ℝ) * (A.card : ℝ) := by
      have hsub := bipReg_sum_abs_deg_sub hP.symm hε Finset.Subset.rfl
      rw [bipDens_symm] at hsub
      exact hsub
    calc ∑ b ∈ B, ∑ _c ∈ C,
          |((A.filter (fun a => P a b = true)).card : ℝ) - dP * (A.card : ℝ)|
        = (C.card : ℝ) * ∑ b ∈ B, |((A.filter (fun a => P a b = true)).card : ℝ) - dP * (A.card : ℝ)| := by
          simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      _ ≤ (C.card : ℝ) * (3 * ε * (B.card : ℝ) * (A.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hP' (Nat.cast_nonneg _)
      _ = 3 * ε * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) := by ring
  calc ∑ b ∈ B, ∑ c ∈ C,
        |((A.filter (fun a => (P a b && Q a c) = true)).card : ℝ) - dP * dQ * (A.card : ℝ)|
      ≤ ∑ b ∈ B, ∑ c ∈ C,
          (|(((A.filter (fun a => P a b = true)).filter (fun a => Q a c = true)).card : ℝ) -
            dQ * ((A.filter (fun a => P a b = true)).card : ℝ)| +
           |((A.filter (fun a => P a b = true)).card : ℝ) - dP * (A.card : ℝ)|) :=
        Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c hc => hpt b hb c hc
    _ = (∑ b ∈ B, ∑ c ∈ C,
          |(((A.filter (fun a => P a b = true)).filter (fun a => Q a c = true)).card : ℝ) -
            dQ * ((A.filter (fun a => P a b = true)).card : ℝ)|) +
        (∑ b ∈ B, ∑ _c ∈ C,
          |((A.filter (fun a => P a b = true)).card : ℝ) - dP * (A.card : ℝ)|) := by
        simp [Finset.sum_add_distrib]
    _ ≤ 3 * ε * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) +
        3 * ε * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) := add_le_add h1 h2
    _ = 6 * ε * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) := by ring

private lemma octExt_eq_triCount {α β γ : Type*}
    (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ)
    {x0 : α} {y0 : β} {z0 : γ} (hT : (P12 x0 y0 && P13 x0 z0 && P23 y0 z0) = true) :
    octExt P12 P13 P23 U V W x0 y0 z0 =
      triCount P12 P13 P23
        (U.filter (fun x1 => (P12 x1 y0 && P13 x1 z0) = true))
        (V.filter (fun y1 => (P12 x0 y1 && P23 y1 z0) = true))
        (W.filter (fun z1 => (P13 x0 z1 && P23 y0 z1) = true)) := by
  unfold octExt triCount isOct
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x1 _ => ?_
  by_cases hx1 : (P12 x1 y0 && P13 x1 z0) = true
  · rw [if_pos hx1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y1 _ => ?_
    by_cases hy1 : (P12 x0 y1 && P23 y1 z0) = true
    · rw [if_pos hy1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z1 _ => ?_
      by_cases hz1 : (P13 x0 z1 && P23 y0 z1) = true
      · rw [if_pos hz1]
        refine if_congr ?_ rfl rfl
        simp only [Bool.and_eq_true] at hT hx1 hy1 hz1 ⊢
        tauto
      · rw [if_neg hz1]
        refine if_neg fun h => hz1 ?_
        simp only [Bool.and_eq_true] at h ⊢
        tauto
    · rw [if_neg hy1]
      refine Finset.sum_eq_zero fun z1 _ => if_neg fun h => hy1 ?_
      simp only [Bool.and_eq_true] at h ⊢
      tauto
  · rw [if_neg hx1]
    refine Finset.sum_eq_zero fun y1 _ => Finset.sum_eq_zero fun z1 _ => if_neg fun h => hx1 ?_
    simp only [Bool.and_eq_true] at h ⊢
    tauto

private lemma h3_sq_le_sq_add {X A E M : ℝ}
    (hX0 : 0 ≤ X) (hXM : X ≤ M) (hA0 : 0 ≤ A) (hAM : A ≤ M) (hE0 : 0 ≤ E) (h : X ≤ A + E) :
    X ^ 2 ≤ A ^ 2 + 2 * M * E := by
  by_cases hXA : X ≤ A
  · nlinarith
  · push Not at hXA
    nlinarith

lemma octExtSqSum_le {α β γ : Type*}
    {P12 : α → β → Bool} {P13 : α → γ → Bool} {P23 : β → γ → Bool}
    {U : Finset α} {V : Finset β} {W : Finset γ} {ε : ℝ}
    (h12 : IsBipReg P12 U V ε) (h13 : IsBipReg P13 U W ε) (h23 : IsBipReg P23 V W ε)
    (hε : 0 ≤ ε) :
    octExtSqSum P12 P13 P23 U V W ≤
      ((bipDens P12 U V * bipDens P13 U W * bipDens P23 V W) ^ 7 + 60 * ε) *
        (U.card : ℝ) ^ 3 * (V.card : ℝ) ^ 3 * (W.card : ℝ) ^ 3 := by
  let d12 := bipDens P12 U V
  let d13 := bipDens P13 U W
  let d23 := bipDens P23 V W
  have hd12_0 : 0 ≤ d12 := bipDens_nonneg P12 U V
  have hd12_1 : d12 ≤ 1 := bipDens_le_one P12 U V
  have hd13_0 : 0 ≤ d13 := bipDens_nonneg P13 U W
  have hd13_1 : d13 ≤ 1 := bipDens_le_one P13 U W
  have hd23_0 : 0 ≤ d23 := bipDens_nonneg P23 V W
  have hd23_1 : d23 ≤ 1 := bipDens_le_one P23 V W
  have hd123_0 : 0 ≤ d12 * d13 * d23 := by positivity
  have hd123_1 : d12 * d13 * d23 ≤ 1 := by
    have h12' : d12 * d13 ≤ 1 := le_trans (mul_le_of_le_one_left hd13_0 hd12_1) hd13_1
    exact le_trans (mul_le_of_le_one_left hd23_0 h12') hd23_1
  let M : ℝ := (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ)
  have hM_nn : 0 ≤ M := by positivity
  let A : ℝ := (d12 * d13 * d23) ^ 3 * M
  have hA_nn : 0 ≤ A := by positivity
  have hA_le_M : A ≤ M := by
    have hp : (d12 * d13 * d23) ^ 3 ≤ 1 := by
      calc (d12 * d13 * d23) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hd123_0 hd123_1 3
        _ = 1 := by norm_num
    exact mul_le_of_le_one_left hM_nn hp
  let u : β → γ → ℝ := fun y0 z0 => ((U.filter (fun x1 => (P12 x1 y0 && P13 x1 z0) = true)).card : ℝ)
  let v : α → γ → ℝ := fun x0 z0 => ((V.filter (fun y1 => (P12 x0 y1 && P23 y1 z0) = true)).card : ℝ)
  let w : α → β → ℝ := fun x0 y0 => ((W.filter (fun z1 => (P13 x0 z1 && P23 y0 z1) = true)).card : ℝ)
  let u0 : ℝ := d12 * d13 * (U.card : ℝ)
  let v0 : ℝ := d12 * d23 * (V.card : ℝ)
  let w0 : ℝ := d13 * d23 * (W.card : ℝ)
  have hu0_le : u0 ≤ (U.card : ℝ) :=
    mul_le_of_le_one_left (Nat.cast_nonneg _) (le_trans (mul_le_of_le_one_left hd13_0 hd12_1) hd13_1)
  have hv0_le : v0 ≤ (V.card : ℝ) :=
    mul_le_of_le_one_left (Nat.cast_nonneg _) (le_trans (mul_le_of_le_one_left hd23_0 hd12_1) hd23_1)
  let E : α → β → γ → ℝ := fun x0 y0 z0 =>
    |u y0 z0 - u0| * (V.card : ℝ) * (W.card : ℝ) +
    (U.card : ℝ) * |v x0 z0 - v0| * (W.card : ℝ) +
    (U.card : ℝ) * (V.card : ℝ) * |w x0 y0 - w0| +
    7 * ε * M
  have hE_nn : ∀ x0 y0 z0, 0 ≤ E x0 y0 z0 := fun _ _ _ => by dsimp only [E]; positivity
  have hpt : ∀ x0 ∈ U, ∀ y0 ∈ V, ∀ z0 ∈ W,
      (if P12 x0 y0 && P13 x0 z0 && P23 y0 z0
       then (octExt P12 P13 P23 U V W x0 y0 z0) ^ 2 else 0) ≤
      (if P12 x0 y0 && P13 x0 z0 && P23 y0 z0 then A ^ 2 else 0) +
      2 * M * E x0 y0 z0 := by
    intro x0 _ y0 _ z0 _
    by_cases hT : (P12 x0 y0 && P13 x0 z0 && P23 y0 z0) = true
    · rw [if_pos hT, if_pos hT]
      have hX_eq := octExt_eq_triCount P12 P13 P23 U V W hT
      have hX0 : 0 ≤ octExt P12 P13 P23 U V W x0 y0 z0 := by
        rw [hX_eq]; exact triCount_nonneg _ _ _ _ _ _
      have hXM : octExt P12 P13 P23 U V W x0 y0 z0 ≤ M := by
        unfold octExt
        calc ∑ x1 ∈ U, ∑ y1 ∈ V, ∑ z1 ∈ W,
                (if isOct P12 P13 P23 x0 x1 y0 y1 z0 z1 then (1 : ℝ) else 0)
            ≤ ∑ _x1 ∈ U, ∑ _y1 ∈ V, ∑ _z1 ∈ W, (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
                Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
          _ = M := by simp [M, Finset.sum_const, nsmul_eq_mul]; ring
      have htri := triCount_sub_le h12 h13 h23 hε
        (Finset.filter_subset (fun x1 => (P12 x1 y0 && P13 x1 z0) = true) U)
        (Finset.filter_subset (fun y1 => (P12 x0 y1 && P23 y1 z0) = true) V)
        (Finset.filter_subset (fun z1 => (P13 x0 z1 && P23 y0 z1) = true) W)
      rw [← hX_eq] at htri
      have hv_le : v x0 z0 ≤ (V.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
      have hw_le : w x0 y0 ≤ (W.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
      have hprod_diff :
          u y0 z0 * v x0 z0 * w x0 y0 - u0 * v0 * w0 ≤
          |u y0 z0 - u0| * (V.card : ℝ) * (W.card : ℝ) +
          (U.card : ℝ) * |v x0 z0 - v0| * (W.card : ℝ) +
          (U.card : ℝ) * (V.card : ℝ) * |w x0 y0 - w0| := by
        have hid : u y0 z0 * v x0 z0 * w x0 y0 - u0 * v0 * w0 =
            (u y0 z0 - u0) * (v x0 z0 * w x0 y0) +
            (u0 * w x0 y0) * (v x0 z0 - v0) +
            (u0 * v0) * (w x0 y0 - w0) := by ring
        have ht1 : (u y0 z0 - u0) * (v x0 z0 * w x0 y0) ≤
            |u y0 z0 - u0| * (V.card : ℝ) * (W.card : ℝ) := by
          have hvw : v x0 z0 * w x0 y0 ≤ (V.card : ℝ) * (W.card : ℝ) :=
            mul_le_mul hv_le hw_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have h1 := mul_le_mul_of_nonneg_right (le_abs_self (u y0 z0 - u0)) (by positivity : 0 ≤ v x0 z0 * w x0 y0)
          have h2 := mul_le_mul_of_nonneg_left hvw (abs_nonneg (u y0 z0 - u0))
          rw [← mul_assoc |u y0 z0 - u0| (V.card : ℝ) (W.card : ℝ)] at h2
          exact le_trans h1 h2
        have ht2 : (u0 * w x0 y0) * (v x0 z0 - v0) ≤
            (U.card : ℝ) * |v x0 z0 - v0| * (W.card : ℝ) := by
          have huw : u0 * w x0 y0 ≤ (U.card : ℝ) * (W.card : ℝ) :=
            mul_le_mul hu0_le hw_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have h1 := mul_le_mul_of_nonneg_left (le_abs_self (v x0 z0 - v0)) (by positivity : 0 ≤ u0 * w x0 y0)
          have h2 := mul_le_mul_of_nonneg_right huw (abs_nonneg (v x0 z0 - v0))
          have hr : (U.card : ℝ) * (W.card : ℝ) * |v x0 z0 - v0| =
              (U.card : ℝ) * |v x0 z0 - v0| * (W.card : ℝ) := by ring
          exact le_trans h1 (le_trans h2 hr.le)
        have ht3 : (u0 * v0) * (w x0 y0 - w0) ≤
            (U.card : ℝ) * (V.card : ℝ) * |w x0 y0 - w0| := by
          have huv : u0 * v0 ≤ (U.card : ℝ) * (V.card : ℝ) :=
            mul_le_mul hu0_le hv0_le (by positivity) (Nat.cast_nonneg _)
          have h1 := mul_le_mul_of_nonneg_left (le_abs_self (w x0 y0 - w0)) (by positivity : 0 ≤ u0 * v0)
          have h2 := mul_le_mul_of_nonneg_right huv (abs_nonneg (w x0 y0 - w0))
          exact le_trans h1 h2
        linarith
      have hX_le : octExt P12 P13 P23 U V W x0 y0 z0 ≤ A + E x0 y0 z0 := by
        have hdist : (d12 * d13 * d23) * (u y0 z0 * v x0 z0 * w x0 y0) =
            (d12 * d13 * d23) * (u y0 z0 * v x0 z0 * w x0 y0 - u0 * v0 * w0) + A := by
          dsimp only [A, M, u0, v0, w0]; ring
        have hmul_diff :
            (d12 * d13 * d23) * (u y0 z0 * v x0 z0 * w x0 y0 - u0 * v0 * w0) ≤
            |u y0 z0 - u0| * (V.card : ℝ) * (W.card : ℝ) +
            (U.card : ℝ) * |v x0 z0 - v0| * (W.card : ℝ) +
            (U.card : ℝ) * (V.card : ℝ) * |w x0 y0 - w0| :=
          le_trans (mul_le_mul_of_nonneg_left hprod_diff hd123_0)
            (mul_le_of_le_one_left (by positivity) hd123_1)
        have htri' : octExt P12 P13 P23 U V W x0 y0 z0 ≤
            (d12 * d13 * d23) * (u y0 z0 * v x0 z0 * w x0 y0) + 7 * ε * M := by
          have hr : bipDens P12 U V * bipDens P13 U W * bipDens P23 V W *
              u y0 z0 * v x0 z0 * w x0 y0 + 7 * ε * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) =
              (d12 * d13 * d23) * (u y0 z0 * v x0 z0 * w x0 y0) + 7 * ε * M := by
            dsimp only [d12, d13, d23, M]; ring
          rw [← hr]
          exact htri
        dsimp only [E]
        linarith
      exact h3_sq_le_sq_add hX0 hXM hA_nn hA_le_M (hE_nn x0 y0 z0) hX_le
    · rw [if_neg hT, if_neg hT, zero_add]
      exact mul_nonneg (by positivity) (hE_nn x0 y0 z0)
  have hsum_A :
      (∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, if P12 x0 y0 && P13 x0 z0 && P23 y0 z0 then A ^ 2 else 0) ≤
      ((d12 * d13 * d23) ^ 7 + 10 * ε) * M ^ 3 := by
    have hpull :
        (∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, if P12 x0 y0 && P13 x0 z0 && P23 y0 z0 then A ^ 2 else 0) =
        triCount P12 P13 P23 U V W * A ^ 2 := by
      unfold triCount
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun y0 _ =>
        Finset.sum_congr rfl fun z0 _ => by split_ifs <;> ring
    rw [hpull]
    have htc := (abs_le.mp (triCount_approx h12 h13 h23 hε)).2
    have htc_le : triCount P12 P13 P23 U V W ≤ (d12 * d13 * d23 + 10 * ε) * M := by
      have hr : (d12 * d13 * d23 + 10 * ε) * M =
          d12 * d13 * d23 * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) +
          10 * ε * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) := by
        dsimp only [M]; ring
      rw [hr]
      dsimp only [d12, d13, d23] at htc ⊢
      linarith
    have hA2_le_M2 : A ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hA_nn hA_le_M 2
    calc triCount P12 P13 P23 U V W * A ^ 2
        ≤ ((d12 * d13 * d23 + 10 * ε) * M) * A ^ 2 :=
          mul_le_mul_of_nonneg_right htc_le (sq_nonneg _)
      _ = (d12 * d13 * d23) ^ 7 * M ^ 3 + 10 * ε * M * A ^ 2 := by
          dsimp only [A]; ring
      _ ≤ (d12 * d13 * d23) ^ 7 * M ^ 3 + 10 * ε * M * M ^ 2 := by
          have := mul_le_mul_of_nonneg_left hA2_le_M2 (by positivity : 0 ≤ 10 * ε * M)
          linarith
      _ = ((d12 * d13 * d23) ^ 7 + 10 * ε) * M ^ 3 := by ring
  have hsum_u :
      (∑ _x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, |u y0 z0 - u0| * (V.card : ℝ) * (W.card : ℝ)) ≤
      6 * ε * M ^ 2 := by
    have h1 : (∑ _x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, |u y0 z0 - u0| * (V.card : ℝ) * (W.card : ℝ)) =
        (U.card : ℝ) * ((V.card : ℝ) * (W.card : ℝ)) * (∑ y0 ∈ V, ∑ z0 ∈ W, |u y0 z0 - u0|) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : (∑ y0 ∈ V, ∑ z0 ∈ W, |u y0 z0 - u0| * (V.card : ℝ) * (W.card : ℝ)) =
          (∑ y0 ∈ V, ∑ z0 ∈ W, |u y0 z0 - u0|) * ((V.card : ℝ) * (W.card : ℝ)) := by
        simp_rw [mul_assoc, ← Finset.sum_mul]
      rw [h2]; ring
    rw [h1]
    have hb := bipReg_two_graph_abs_sum h12 h13 hε
    calc (U.card : ℝ) * ((V.card : ℝ) * (W.card : ℝ)) * (∑ y0 ∈ V, ∑ z0 ∈ W, |u y0 z0 - u0|)
        ≤ (U.card : ℝ) * ((V.card : ℝ) * (W.card : ℝ)) *
            (6 * ε * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 6 * ε * M ^ 2 := by dsimp only [M]; ring
  have hsum_v :
      (∑ x0 ∈ U, ∑ _y0 ∈ V, ∑ z0 ∈ W, (U.card : ℝ) * |v x0 z0 - v0| * (W.card : ℝ)) ≤
      6 * ε * M ^ 2 := by
    have h1 : (∑ x0 ∈ U, ∑ _y0 ∈ V, ∑ z0 ∈ W, (U.card : ℝ) * |v x0 z0 - v0| * (W.card : ℝ)) =
        (V.card : ℝ) * ((U.card : ℝ) * (W.card : ℝ)) * (∑ x0 ∈ U, ∑ z0 ∈ W, |v x0 z0 - v0|) := by
      have hinner : ∀ x0 ∈ U,
          (∑ _y0 ∈ V, ∑ z0 ∈ W, (U.card : ℝ) * |v x0 z0 - v0| * (W.card : ℝ)) =
          (V.card : ℝ) * ((U.card : ℝ) * (W.card : ℝ)) * (∑ z0 ∈ W, |v x0 z0 - v0|) := by
        intro x0 _
        rw [Finset.sum_const, nsmul_eq_mul]
        have h2 : (∑ z0 ∈ W, (U.card : ℝ) * |v x0 z0 - v0| * (W.card : ℝ)) =
            (U.card : ℝ) * (W.card : ℝ) * (∑ z0 ∈ W, |v x0 z0 - v0|) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [h2]; ring
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    rw [h1]
    have hb : ∑ x0 ∈ U, ∑ z0 ∈ W, |v x0 z0 - v0| ≤
        6 * ε * (V.card : ℝ) * (U.card : ℝ) * (W.card : ℝ) := by
      have h := bipReg_two_graph_abs_sum h12.symm h23 hε
      rw [bipDens_symm] at h
      exact h
    calc (V.card : ℝ) * ((U.card : ℝ) * (W.card : ℝ)) * (∑ x0 ∈ U, ∑ z0 ∈ W, |v x0 z0 - v0|)
        ≤ (V.card : ℝ) * ((U.card : ℝ) * (W.card : ℝ)) *
            (6 * ε * (V.card : ℝ) * (U.card : ℝ) * (W.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 6 * ε * M ^ 2 := by dsimp only [M]; ring
  have hsum_w :
      (∑ x0 ∈ U, ∑ y0 ∈ V, ∑ _z0 ∈ W, (U.card : ℝ) * (V.card : ℝ) * |w x0 y0 - w0|) ≤
      6 * ε * M ^ 2 := by
    have h1 : (∑ x0 ∈ U, ∑ y0 ∈ V, ∑ _z0 ∈ W, (U.card : ℝ) * (V.card : ℝ) * |w x0 y0 - w0|) =
        (W.card : ℝ) * ((U.card : ℝ) * (V.card : ℝ)) * (∑ x0 ∈ U, ∑ y0 ∈ V, |w x0 y0 - w0|) := by
      have hinner : ∀ x0 ∈ U,
          (∑ y0 ∈ V, ∑ _z0 ∈ W, (U.card : ℝ) * (V.card : ℝ) * |w x0 y0 - w0|) =
          (W.card : ℝ) * ((U.card : ℝ) * (V.card : ℝ)) * (∑ y0 ∈ V, |w x0 y0 - w0|) := by
        intro x0 _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y0 _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    rw [h1]
    have hb : ∑ x0 ∈ U, ∑ y0 ∈ V, |w x0 y0 - w0| ≤
        6 * ε * (W.card : ℝ) * (U.card : ℝ) * (V.card : ℝ) := by
      have h := bipReg_two_graph_abs_sum h13.symm h23.symm hε
      rw [bipDens_symm P13 U W, bipDens_symm P23 V W] at h
      exact h
    calc (W.card : ℝ) * ((U.card : ℝ) * (V.card : ℝ)) * (∑ x0 ∈ U, ∑ y0 ∈ V, |w x0 y0 - w0|)
        ≤ (W.card : ℝ) * ((U.card : ℝ) * (V.card : ℝ)) *
            (6 * ε * (W.card : ℝ) * (U.card : ℝ) * (V.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 6 * ε * M ^ 2 := by dsimp only [M]; ring
  have hsum_E : ∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, E x0 y0 z0 ≤ 25 * ε * M ^ 2 := by
    have hsplit : (∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, E x0 y0 z0) =
        (∑ _x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, |u y0 z0 - u0| * (V.card : ℝ) * (W.card : ℝ)) +
        (∑ x0 ∈ U, ∑ _y0 ∈ V, ∑ z0 ∈ W, (U.card : ℝ) * |v x0 z0 - v0| * (W.card : ℝ)) +
        (∑ x0 ∈ U, ∑ y0 ∈ V, ∑ _z0 ∈ W, (U.card : ℝ) * (V.card : ℝ) * |w x0 y0 - w0|) +
        (∑ _x0 ∈ U, ∑ _y0 ∈ V, ∑ _z0 ∈ W, 7 * ε * M) := by
      simp only [E, Finset.sum_add_distrib]
    have hconst : (∑ _x0 ∈ U, ∑ _y0 ∈ V, ∑ _z0 ∈ W, 7 * ε * M) = 7 * ε * M ^ 2 := by
      simp [M, Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  calc octExtSqSum P12 P13 P23 U V W
      ≤ ∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W,
          ((if P12 x0 y0 && P13 x0 z0 && P23 y0 z0 then A ^ 2 else 0) + 2 * M * E x0 y0 z0) :=
        Finset.sum_le_sum fun x0 hx0 => Finset.sum_le_sum fun y0 hy0 =>
          Finset.sum_le_sum fun z0 hz0 => hpt x0 hx0 y0 hy0 z0 hz0
    _ = (∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, if P12 x0 y0 && P13 x0 z0 && P23 y0 z0 then A ^ 2 else 0) +
        2 * M * (∑ x0 ∈ U, ∑ y0 ∈ V, ∑ z0 ∈ W, E x0 y0 z0) := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ((d12 * d13 * d23) ^ 7 + 10 * ε) * M ^ 3 + 2 * M * (25 * ε * M ^ 2) :=
        add_le_add hsum_A (mul_le_mul_of_nonneg_left hsum_E (by positivity))
    _ = ((d12 * d13 * d23) ^ 7 + 60 * ε) * (U.card : ℝ) ^ 3 * (V.card : ℝ) ^ 3 * (W.card : ℝ) ^ 3 := by
        dsimp only [M]; ring

/- ### Padding boolean pair families and constructing `myOracle : TriadOctOracle` -/

private def padRel {α β : Type*} {r R : ℕ} (A : Fin r → α → β → Bool) : Fin R → α → β → Bool :=
  fun i x y => if h : i.val < r then A ⟨i.val, h⟩ x y else false

private def extSig {r R : ℕ} (s : Fin r → Bool) : Fin R → Bool :=
  fun i => if h : i.val < r then s ⟨i.val, h⟩ else false

private def resSig {r R : ℕ} (hr : r ≤ R) (s : Fin R → Bool) : Fin r → Bool :=
  fun i => s ⟨i.val, lt_of_lt_of_le i.isLt hr⟩

private lemma subRel_pad_extSig {α β : Type*} {r R : ℕ} (hr : r ≤ R)
    (P : α → β → Bool) (A : Fin r → α → β → Bool) (s : Fin r → Bool) :
    subRel P (padRel (R := R) A) (extSig s) = subRel P A s := by
  funext x y
  simp only [subRel]
  congr 1
  rw [decide_eq_decide]
  constructor
  · intro hall j
    have h := hall ⟨j.val, lt_of_lt_of_le j.isLt hr⟩
    simpa only [padRel, extSig, j.isLt, dite_true] using h
  · intro hall i
    by_cases hi : i.val < r
    · simpa only [padRel, extSig, hi, dite_true] using hall ⟨i.val, hi⟩
    · simp only [padRel, extSig, hi, dite_false]

private lemma subRel_pad_false_of_tail {α β : Type*} {r R : ℕ}
    (P : α → β → Bool) (A : Fin r → α → β → Bool) {s : Fin R → Bool}
    (hs : ¬ ∀ i : Fin R, ¬ i.val < r → s i = false) :
    ∀ x y, subRel P (padRel (R := R) A) s x y = false := by
  intro x y
  push Not at hs
  rcases hs with ⟨i, hi, hsi⟩
  simp only [subRel, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right
  intro hall
  have h := hall i
  have hnotlt : ¬ i.val < r := by omega
  rw [padRel, dif_neg hnotlt] at h
  exact hsi h.symm

private lemma triCount_eq_zero_of_false1 {α β γ : Type*}
    {P12 : α → β → Bool} {P13 : α → γ → Bool} {P23 : β → γ → Bool}
    (U : Finset α) (V : Finset β) (W : Finset γ) (h : ∀ x y, P12 x y = false) :
    triCount P12 P13 P23 U V W = 0 := by
  unfold triCount
  exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
    Finset.sum_eq_zero fun z _ => by simp [h x y]

private lemma triCount_eq_zero_of_false2 {α β γ : Type*}
    {P12 : α → β → Bool} {P13 : α → γ → Bool} {P23 : β → γ → Bool}
    (U : Finset α) (V : Finset β) (W : Finset γ) (h : ∀ x z, P13 x z = false) :
    triCount P12 P13 P23 U V W = 0 := by
  unfold triCount
  exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
    Finset.sum_eq_zero fun z _ => by simp [h x z]

private lemma triCount_eq_zero_of_false3 {α β γ : Type*}
    {P12 : α → β → Bool} {P13 : α → γ → Bool} {P23 : β → γ → Bool}
    (U : Finset α) (V : Finset β) (W : Finset γ) (h : ∀ y z, P23 y z = false) :
    triCount P12 P13 P23 U V W = 0 := by
  unfold triCount
  exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
    Finset.sum_eq_zero fun z _ => by simp [h y z]

private lemma sum_sig_pad {r R : ℕ} (hr : r ≤ R) (F : (Fin R → Bool) → ℝ)
    (hzero : ∀ s : Fin R → Bool, (¬ ∀ i : Fin R, ¬ i.val < r → s i = false) → F s = 0) :
    (∑ s : Fin R → Bool, F s) = ∑ s : Fin r → Bool, F (extSig s) := by
  classical
  let S_good : Finset (Fin R → Bool) :=
    Finset.univ.filter (fun s => ∀ i : Fin R, ¬ i.val < r → s i = false)
  have hsub : (∑ s : Fin R → Bool, F s) = ∑ s ∈ S_good, F s := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
    simp only [S_good, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact hzero s hs
  rw [hsub]
  symm
  refine Finset.sum_bij (fun s _ => extSig (R := R) s) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s _
    simp only [S_good, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    simp only [extSig, hi, dite_false]
  · intro s1 _ s2 _ heq
    funext j
    have h := congrFun heq ⟨j.val, lt_of_lt_of_le j.isLt hr⟩
    simpa only [extSig, j.isLt, dite_true] using h
  · intro s' hs'
    simp only [S_good, Finset.mem_filter, Finset.mem_univ, true_and] at hs'
    refine ⟨resSig hr s', Finset.mem_univ _, ?_⟩
    funext i
    by_cases hi : i.val < r
    · simp only [extSig, resSig, hi, dite_true]
    · simp only [extSig, hi, dite_false, hs' i hi]

private lemma refinedTriadEnergy_pad {α β γ : Type*} {r R : ℕ} (hr : r ≤ R)
    (H : α → β → γ → Bool) (P12 : α → β → Bool) (P13 : α → γ → Bool) (P23 : β → γ → Bool)
    (U : Finset α) (V : Finset β) (W : Finset γ)
    (A : Fin r → α → β → Bool) (B : Fin r → α → γ → Bool) (C : Fin r → β → γ → Bool) :
    refinedTriadEnergy H P12 P13 P23 U V W
      (padRel (R := R) A) (padRel (R := R) B) (padRel (R := R) C) =
    refinedTriadEnergy H P12 P13 P23 U V W A B C := by
  unfold refinedTriadEnergy
  rw [sum_sig_pad hr]
  · refine Finset.sum_congr rfl fun s12 _ => ?_
    rw [sum_sig_pad hr]
    · refine Finset.sum_congr rfl fun s13 _ => ?_
      rw [sum_sig_pad hr]
      · refine Finset.sum_congr rfl fun s23 _ => ?_
        rw [subRel_pad_extSig hr, subRel_pad_extSig hr, subRel_pad_extSig hr]
      · intro s23 hs23
        rw [triCount_eq_zero_of_false3 U V W (subRel_pad_false_of_tail P23 C hs23), zero_mul]
    · intro s13 hs13
      refine Finset.sum_eq_zero fun s23 _ => ?_
      rw [triCount_eq_zero_of_false2 U V W (subRel_pad_false_of_tail P13 B hs13), zero_mul]
  · intro s12 hs12
    refine Finset.sum_eq_zero fun s13 _ => Finset.sum_eq_zero fun s23 _ => ?_
    rw [triCount_eq_zero_of_false1 U V W (subRel_pad_false_of_tail P12 A hs12), zero_mul]

/-- Concrete `TriadOctOracle` instantiated from `oct_energy_increment` (Module 2)
    together with 2-graph counting (Module 1 + `octExtSqSum_le`). -/
def myOracle : TriadOctOracle where
  r := fun d => 2 ^ (2 * Nat.ceil ((5 : ℝ) ^ 14 / d ^ 6))
  hr := fun _ _ => Nat.pow_pos (by norm_num)
  c_gain := 1 / 200
  hc_gain := by norm_num
  δ_reg := fun _ d => d ^ 21 / 100
  hδ_reg := fun _ _ _ hd => by positivity
  n_min := fun _ _ => 0
  increment := by
    intro n H P12 P13 P23 U V W ε d_min hε hd _hU _hV _hW hd12 hd13 hd23 hr12 hr13 hr23 hnot
    let d12 := bipDens P12 U V
    let d13 := bipDens P13 U W
    let d23 := bipDens P23 V W
    have hd_le1 : d_min ≤ 1 := le_trans hd12 (bipDens_le_one P12 U V)
    let ε2 : ℝ := d_min ^ 21 / 100
    have hε2_nn : 0 ≤ ε2 := by positivity
    have hd3 : d_min ^ 3 ≤ d12 * d13 * d23 := by
      have h1 : d_min * d_min ≤ d12 * d13 :=
        mul_le_mul hd12 hd13 hd.le (le_trans hd.le hd12)
      have h2 : d_min * d_min * d_min ≤ d12 * d13 * d23 :=
        mul_le_mul h1 hd23 hd.le (mul_nonneg (le_trans hd.le hd12) (le_trans hd.le hd13))
      linarith [show d_min ^ 3 = d_min * d_min * d_min by ring]
    have hd12p : d_min ^ 12 ≤ (d12 * d13 * d23) ^ 4 := by
      have h := pow_le_pow_left₀ (by positivity) hd3 4
      linarith [show (d_min ^ 3) ^ 4 = d_min ^ 12 by ring]
    have hd21p : d_min ^ 21 ≤ (d12 * d13 * d23) ^ 7 := by
      have h := pow_le_pow_left₀ (by positivity) hd3 7
      linarith [show (d_min ^ 3) ^ 7 = d_min ^ 21 by ring]
    have hd21_le_12 : d_min ^ 21 ≤ d_min ^ 12 :=
      pow_le_pow_of_le_one hd.le hd_le1 (by omega)
    have hd21_le_3 : d_min ^ 21 ≤ d_min ^ 3 :=
      pow_le_pow_of_le_one hd.le hd_le1 (by omega)
    have hTri : triCount P12 P13 P23 U V W ≤
        2 * (d12 * d13 * d23) * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) := by
      have h := (abs_le.mp (triCount_approx hr12 hr13 hr23 hε2_nn)).2
      have h10 : 10 * ε2 ≤ d12 * d13 * d23 := by
        have : 10 * ε2 ≤ d_min ^ 21 := by dsimp only [ε2]; linarith [pow_nonneg hd.le 21]
        linarith
      have hmul := mul_le_mul_of_nonneg_right h10
        (by positivity : 0 ≤ (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ))
      have hr1 : 10 * ε2 * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) =
          (10 * ε2) * ((U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ)) := by ring
      have hr2 : (d12 * d13 * d23) * ((U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ)) =
          d12 * d13 * d23 * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) := by ring
      have hr3 : 2 * (d12 * d13 * d23) * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) =
          d12 * d13 * d23 * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) +
          d12 * d13 * d23 * (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) := by ring
      dsimp only [d12, d13, d23, ε2] at h hmul hr1 hr2 hr3 ⊢
      linarith
    have hOct : octCount P12 P13 P23 U V W ≤
        2 * (d12 * d13 * d23) ^ 4 * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := by
      rw [octCount_eq_octCount1]
      have h := (abs_le.mp (octCount1_approx hr12 hr13 hr23 hε2_nn)).2
      have h36 : 36 * ε2 ≤ (d12 * d13 * d23) ^ 4 := by
        have : 36 * ε2 ≤ d_min ^ 21 := by dsimp only [ε2]; linarith [pow_nonneg hd.le 21]
        linarith
      have hmul := mul_le_mul_of_nonneg_right h36
        (by positivity : 0 ≤ (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2)
      have hr1 : 36 * ε2 * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 =
          (36 * ε2) * ((U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2) := by ring
      have hr2 : (d12 * d13 * d23) ^ 4 * ((U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2) =
          (d12 * d13 * d23) ^ 4 * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := by ring
      have hr3 : 2 * (d12 * d13 * d23) ^ 4 * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 =
          (d12 * d13 * d23) ^ 4 * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 +
          (d12 * d13 * d23) ^ 4 * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := by ring
      dsimp only [d12, d13, d23, ε2] at h hmul hr1 hr2 hr3 ⊢
      linarith
    have hExtSq : octExtSqSum P12 P13 P23 U V W ≤
        2 * (d12 * d13 * d23) ^ 7 * (U.card : ℝ) ^ 3 * (V.card : ℝ) ^ 3 * (W.card : ℝ) ^ 3 := by
      have h := octExtSqSum_le hr12 hr13 hr23 hε2_nn
      have h60 : 60 * ε2 ≤ (d12 * d13 * d23) ^ 7 := by
        have : 60 * ε2 ≤ d_min ^ 21 := by dsimp only [ε2]; linarith [pow_nonneg hd.le 21]
        linarith
      have hmul := mul_le_mul_of_nonneg_right h60
        (by positivity : 0 ≤ (U.card : ℝ) ^ 3 * (V.card : ℝ) ^ 3 * (W.card : ℝ) ^ 3)
      have hr1 : ((d12 * d13 * d23) ^ 7 + 60 * ε2) *
          (U.card : ℝ) ^ 3 * (V.card : ℝ) ^ 3 * (W.card : ℝ) ^ 3 =
          (d12 * d13 * d23) ^ 7 * ((U.card : ℝ) ^ 3 * (V.card : ℝ) ^ 3 * (W.card : ℝ) ^ 3) +
          (60 * ε2) * ((U.card : ℝ) ^ 3 * (V.card : ℝ) ^ 3 * (W.card : ℝ) ^ 3) := by ring
      have hr2 : 2 * (d12 * d13 * d23) ^ 7 * (U.card : ℝ) ^ 3 * (V.card : ℝ) ^ 3 * (W.card : ℝ) ^ 3 =
          (d12 * d13 * d23) ^ 7 * ((U.card : ℝ) ^ 3 * (V.card : ℝ) ^ 3 * (W.card : ℝ) ^ 3) +
          (d12 * d13 * d23) ^ 7 * ((U.card : ℝ) ^ 3 * (V.card : ℝ) ^ 3 * (W.card : ℝ) ^ 3) := by ring
      dsimp only [d12, d13, d23, ε2] at h hmul hr1 hr2 ⊢
      linarith
    obtain ⟨r_bits, A, B, C, hr_le, henergy⟩ :=
      oct_energy_increment H P12 P13 P23 U V W ε d_min hε hd hd12 hd13 hd23 hTri hOct hExtSq hnot
    let R_max : ℕ := 2 * Nat.ceil ((5 : ℝ) ^ 14 / d_min ^ 6)
    let A' := padRel (R := R_max) A
    let B' := padRel (R := R_max) B
    let C' := padRel (R := R_max) C
    have hcard_e : Fintype.card (Fin R_max → Bool) = 2 ^ R_max := by
      simp [Fintype.card_bool, Fintype.card_fin]
    let e : (Fin R_max → Bool) ≃ Fin (2 ^ R_max) := Fintype.equivFinOfCardEq hcard_e
    let c12 : Fin n → Fin n → Fin (2 ^ R_max) := fun x y => e (fun i => A' i x y)
    let c13 : Fin n → Fin n → Fin (2 ^ R_max) := fun x z => e (fun i => B' i x z)
    let c23 : Fin n → Fin n → Fin (2 ^ R_max) := fun y z => e (fun i => C' i y z)
    refine ⟨c12, c13, c23, ?_⟩
    have hmatch12 : ∀ s : Fin R_max → Bool,
        (fun x y => P12 x y && decide (c12 x y = e s)) = subRel P12 A' s := by
      intro s; funext x y; simp only [c12, subRel]; congr 1; rw [decide_eq_decide]
      exact ⟨fun h i => congrFun (e.injective h) i, fun h => congrArg e (funext h)⟩
    have hmatch13 : ∀ s : Fin R_max → Bool,
        (fun x z => P13 x z && decide (c13 x z = e s)) = subRel P13 B' s := by
      intro s; funext x z; simp only [c13, subRel]; congr 1; rw [decide_eq_decide]
      exact ⟨fun h i => congrFun (e.injective h) i, fun h => congrArg e (funext h)⟩
    have hmatch23 : ∀ s : Fin R_max → Bool,
        (fun y z => P23 y z && decide (c23 y z = e s)) = subRel P23 C' s := by
      intro s; funext y z; simp only [c23, subRel]; congr 1; rw [decide_eq_decide]
      exact ⟨fun h i => congrFun (e.injective h) i, fun h => congrArg e (funext h)⟩
    have hreindex :
        (∑ i : Fin (2 ^ R_max), ∑ j : Fin (2 ^ R_max), ∑ k : Fin (2 ^ R_max),
          let Q12 := fun x y => P12 x y && decide (c12 x y = i)
          let Q13 := fun x z => P13 x z && decide (c13 x z = j)
          let Q23 := fun y z => P23 y z && decide (c23 y z = k)
          triCount Q12 Q13 Q23 U V W *
            (triDens H Q12 Q13 Q23 U V W - triDens H P12 P13 P23 U V W) ^ 2) =
        ∑ s12 : Fin R_max → Bool, ∑ s13 : Fin R_max → Bool, ∑ s23 : Fin R_max → Bool,
          triCount (subRel P12 A' s12) (subRel P13 B' s13) (subRel P23 C' s23) U V W *
            (triDens H (subRel P12 A' s12) (subRel P13 B' s13) (subRel P23 C' s23) U V W -
             triDens H P12 P13 P23 U V W) ^ 2 := by
      symm
      refine Fintype.sum_equiv e _ _ fun s12 => ?_
      refine Fintype.sum_equiv e _ _ fun s13 => ?_
      refine Fintype.sum_equiv e _ _ fun s23 => ?_
      dsimp only
      rw [hmatch12 s12, hmatch13 s13, hmatch23 s23]
    let wQ : ((Fin R_max → Bool) × (Fin R_max → Bool) × (Fin R_max → Bool)) → ℝ :=
      fun q => triCount (subRel P12 A' q.1) (subRel P13 B' q.2.1) (subRel P23 C' q.2.2) U V W
    let eQ : ((Fin R_max → Bool) × (Fin R_max → Bool) × (Fin R_max → Bool)) → ℝ :=
      fun q => triEdgeCount H (subRel P12 A' q.1) (subRel P13 B' q.2.1) (subRel P23 C' q.2.2) U V W
    have hsumW : ∑ q, wQ q = triCount P12 P13 P23 U V W := by
      simp only [Fintype.sum_prod_type, wQ, triCount]
      exact (sum_tri_by_cell P12 P13 P23 U V W A' B' C' (fun _ _ _ => 1)).symm
    have hsumE : ∑ q, eQ q = triEdgeCount H P12 P13 P23 U V W := by
      simp only [Fintype.sum_prod_type, eQ, triEdgeCount]
      have hcell := (sum_tri_by_cell P12 P13 P23 U V W A' B' C'
        (fun x y z => if H x y z then (1 : ℝ) else 0)).symm
      have hlhs :
          (∑ s12 : Fin R_max → Bool, ∑ s13 : Fin R_max → Bool, ∑ s23 : Fin R_max → Bool,
            ∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
              if H x y z && subRel P12 A' s12 x y && subRel P13 B' s13 x z && subRel P23 C' s23 y z
              then (1 : ℝ) else 0) =
          ∑ s12 : Fin R_max → Bool, ∑ s13 : Fin R_max → Bool, ∑ s23 : Fin R_max → Bool,
            ∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
              if subRel P12 A' s12 x y && subRel P13 B' s13 x z && subRel P23 C' s23 y z
              then (if H x y z then (1 : ℝ) else 0) else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              (mod3_ite_and4 _ _ _ _).symm
      have hrhs :
          (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
            if P12 x y && P13 x z && P23 y z then (if H x y z then (1 : ℝ) else 0) else 0) =
          ∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W,
            if H x y z && P12 x y && P13 x z && P23 y z then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => mod3_ite_and4 _ _ _ _
      rw [hlhs, hcell, hrhs]
    have hvar := weighted_variance_identity Finset.univ wQ eQ
      (fun q _ => mod3_triCount_nonneg _ _ _ _ _ _)
      (fun q _ h0 => mod3_triEdgeCount_eq_zero_of_triCount_zero H _ _ _ _ _ _ h0)
    dsimp only at hvar
    rw [hsumW, hsumE] at hvar
    have hvar' :
        (∑ s12 : Fin R_max → Bool, ∑ s13 : Fin R_max → Bool, ∑ s23 : Fin R_max → Bool,
          triCount (subRel P12 A' s12) (subRel P13 B' s13) (subRel P23 C' s23) U V W *
            (triDens H (subRel P12 A' s12) (subRel P13 B' s13) (subRel P23 C' s23) U V W -
             triDens H P12 P13 P23 U V W) ^ 2) =
        refinedTriadEnergy H P12 P13 P23 U V W A' B' C' -
          triCount P12 P13 P23 U V W * (triDens H P12 P13 P23 U V W) ^ 2 := by
      simpa only [Fintype.sum_prod_type, wQ, eQ, triDens, refinedTriadEnergy] using hvar
    rw [hreindex, hvar', refinedTriadEnergy_pad hr_le H P12 P13 P23 U V W A B C]
    have hmul_eq : (1 / 200 : ℝ) * ε ^ 16 * triCount P12 P13 P23 U V W =
        (ε ^ 16 / 200) * triCount P12 P13 P23 U V W := by ring
    linarith

/- ### Main theorem proving `H3` from `regularity3 myOracle` -/

theorem h3_main : OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H2_R1.H3 := by
  intro t ℓ m0 ht hℓ hm0 εt hεt εp hεp
  obtain ⟨M, N0, hreg⟩ := regularity3 myOracle t ℓ m0 ht hℓ hm0 εt hεt εp hεp
  refine ⟨M, N0, fun n hn H v p hp_symm heq_v => ?_⟩
  let P_in : Partition3 n := {
    t := t
    ht := ht
    ℓ := ℓ
    hℓ := hℓ
    vcol := v
    pcol := p
    pcol_symm := hp_symm
  }
  obtain ⟨S, R, m, hm, hsub, heqS, hStM, hSℓM, hbad, hirreg⟩ :=
    hreg n hn H P_in heq_v rfl rfl
  let eS : Fin S.t ≃ Fin (t * m) := {
    toFun := Fin.cast hsub.1
    invFun := Fin.cast hsub.1.symm
    left_inv := fun _ => Fin.ext rfl
    right_inv := fun _ => Fin.ext rfl
  }
  let v' : Fin n → Fin (t * m) := fun x => eS (S.vcol x)
  let vp : Fin (t * m) → Fin t := fun a => R.vproj (eS.symm a)
  let pp : Fin (t * m) → Fin (t * m) → Fin S.ℓ → Fin ℓ :=
    fun a b α => R.pproj (eS.symm a) (eS.symm b) α
  have hcl' : ∀ a : Fin S.t, Finset.univ.filter (fun x : Fin n => v' x = eS a) = cluster S a := by
    intro a
    ext x
    simp only [cluster, v', eS, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff, Fin.val_cast]
  have hcl : ∀ a : Fin (t * m),
      Finset.univ.filter (fun x : Fin n => v' x = a) = cluster S (eS.symm a) := fun a => by
    simpa only [Equiv.apply_symm_apply] using hcl' (eS.symm a)
  refine ⟨m, S.ℓ, v', S.pcol, vp, pp, hm, S.hℓ, hsub.1 ▸ hStM, hSℓM, S.pcol_symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [vp, v', Equiv.symm_apply_apply]
    exact R.vproj_eq x
  · intro a b α
    exact R.pproj_symm (eS.symm a) (eS.symm b) α
  · intro x y
    simp only [pp, v', Equiv.symm_apply_apply]
    exact R.pproj_eq x y
  · intro a
    have hcard : (Finset.univ.filter (fun u : Fin (t * m) => vp u = a)).card =
        (Finset.univ.filter (fun u : Fin S.t => R.vproj u = a)).card := by
      refine Finset.card_bij (fun u _ => eS.symm u) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, vp] at hu ⊢
        exact hu
      · intro u1 _ u2 _ h
        exact eS.symm.injective h
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨eS u, ?_, eS.symm_apply_apply u⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, vp, Equiv.symm_apply_apply]
        exact hu
    rw [hcard, hsub.2 a]
  · intro a
    change n / (t * m) ≤ (Finset.univ.filter (fun x : Fin n => v' x = a)).card ∧
      (Finset.univ.filter (fun x : Fin n => v' x = a)).card ≤ n / (t * m) + 1
    rw [hcl a]
    have hdiv : n / (t * m) = n / S.t := congrArg (n / ·) hsub.1.symm
    rw [hdiv]
    exact heqS (eS.symm a)
  · classical
    have hbad_eq :
        (∑ a : Fin (t * m), ∑ b : Fin (t * m),
          if ∀ α : Fin S.ℓ, IsBipReg (pairRel S α)
              (Finset.univ.filter (fun x : Fin n => v' x = a))
              (Finset.univ.filter (fun x : Fin n => v' x = b)) (εp S.ℓ)
          then (0 : ℝ) else 1) =
        ((badBipPairs S.vcol S.pcol (εp S.ℓ)).card : ℝ) := by
      have h1 :
          (∑ a : Fin (t * m), ∑ b : Fin (t * m),
            if ∀ α : Fin S.ℓ, IsBipReg (pairRel S α)
                (Finset.univ.filter (fun x : Fin n => v' x = a))
                (Finset.univ.filter (fun x : Fin n => v' x = b)) (εp S.ℓ)
            then (0 : ℝ) else 1) =
          ∑ a : Fin S.t, ∑ b : Fin S.t,
            if ∀ α : Fin S.ℓ, IsBipReg (pairRel S α) (cluster S a) (cluster S b) (εp S.ℓ)
            then (0 : ℝ) else 1 := by
        symm
        refine Fintype.sum_equiv eS _ _ fun a => ?_
        refine Fintype.sum_equiv eS _ _ fun b => ?_
        refine if_congr ?_ rfl rfl
        rw [hcl' a, hcl' b]
      rw [h1, badBipPairs, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases h : ∀ α : Fin S.ℓ, IsBipReg (pairRel S α) (cluster S a) (cluster S b) (εp S.ℓ)
      · have hnot : ¬ ∃ α : Fin S.ℓ, ¬ IsBipReg (fun x y => decide (S.pcol x y = α))
            (vCluster S.vcol a) (vCluster S.vcol b) (εp S.ℓ) := by
          push Not; exact h
        rw [if_pos h, if_neg hnot]; norm_num
      · have hex : ∃ α : Fin S.ℓ, ¬ IsBipReg (fun x y => decide (S.pcol x y = α))
            (vCluster S.vcol a) (vCluster S.vcol b) (εp S.ℓ) := by
          push Not at h; exact h
        rw [if_neg h, if_pos hex]; norm_num
    have htm_cast : ((t : ℝ) * (m : ℝ)) ^ 2 = (S.t : ℝ) ^ 2 := by
      rw [hsub.1]; push_cast; rfl
    have hmatch_bad :
        (∑ a : Fin (t * m), ∑ b : Fin (t * m),
          if ∀ α : Fin S.ℓ, IsBipReg (pairRel S α)
              (Finset.univ.filter (fun x : Fin n => v' x = a))
              (Finset.univ.filter (fun x : Fin n => v' x = b)) (εp S.ℓ)
          then (0 : ℝ) else 1) ≤ εt * ((t : ℝ) * (m : ℝ)) ^ 2 := by
      rw [hbad_eq, htm_cast]
      exact hbad
    refine le_trans (le_of_eq ?_) hmatch_bad
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      if_congr Iff.rfl rfl rfl
  · classical
    have hirreg_eq :
        (∑ a : Fin (t * m), ∑ b : Fin (t * m), ∑ c : Fin (t * m),
         ∑ α : Fin S.ℓ, ∑ β : Fin S.ℓ, ∑ γ : Fin S.ℓ,
           if IsTriadReg H (pairRel S α) (pairRel S β) (pairRel S γ)
               (Finset.univ.filter (fun x : Fin n => v' x = a))
               (Finset.univ.filter (fun x : Fin n => v' x = b))
               (Finset.univ.filter (fun x : Fin n => v' x = c)) εt
           then (0 : ℝ)
           else triCount (pairRel S α) (pairRel S β) (pairRel S γ)
               (Finset.univ.filter (fun x : Fin n => v' x = a))
               (Finset.univ.filter (fun x : Fin n => v' x = b))
               (Finset.univ.filter (fun x : Fin n => v' x = c))) =
        irregTriadTriples H S εt := by
      have h1 :
          (∑ a : Fin (t * m), ∑ b : Fin (t * m), ∑ c : Fin (t * m),
           ∑ α : Fin S.ℓ, ∑ β : Fin S.ℓ, ∑ γ : Fin S.ℓ,
             if IsTriadReg H (pairRel S α) (pairRel S β) (pairRel S γ)
                 (Finset.univ.filter (fun x : Fin n => v' x = a))
                 (Finset.univ.filter (fun x : Fin n => v' x = b))
                 (Finset.univ.filter (fun x : Fin n => v' x = c)) εt
             then (0 : ℝ)
             else triCount (pairRel S α) (pairRel S β) (pairRel S γ)
                 (Finset.univ.filter (fun x : Fin n => v' x = a))
                 (Finset.univ.filter (fun x : Fin n => v' x = b))
                 (Finset.univ.filter (fun x : Fin n => v' x = c))) =
          ∑ a : Fin S.t, ∑ b : Fin S.t, ∑ c : Fin S.t,
          ∑ α : Fin S.ℓ, ∑ β : Fin S.ℓ, ∑ γ : Fin S.ℓ,
            if IsTriadReg H (pairRel S α) (pairRel S β) (pairRel S γ)
                (cluster S a) (cluster S b) (cluster S c) εt
            then (0 : ℝ)
            else cellTriples S a b c α β γ := by
        symm
        refine Fintype.sum_equiv eS _ _ fun a => ?_
        refine Fintype.sum_equiv eS _ _ fun b => ?_
        refine Fintype.sum_equiv eS _ _ fun c => ?_
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
          Finset.sum_congr rfl fun γ _ => ?_
        refine if_congr ?_ rfl ?_
        · rw [hcl' a, hcl' b, hcl' c]
        · simp only [cellTriples, hcl' a, hcl' b, hcl' c]
      rw [h1]
      unfold irregTriadTriples irregTriads
      rw [Finset.sum_filter, mod3_sum_triadIdx]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
      by_cases h : IsTriadReg H (pairRel S α) (pairRel S β) (pairRel S γ)
          (cluster S a) (cluster S b) (cluster S c) εt
      · rw [if_pos h, if_neg (not_not.mpr h)]
      · rw [if_neg h, if_pos h]
    have hmatch_irreg :
        (∑ a : Fin (t * m), ∑ b : Fin (t * m), ∑ c : Fin (t * m),
         ∑ α : Fin S.ℓ, ∑ β : Fin S.ℓ, ∑ γ : Fin S.ℓ,
           if IsTriadReg H (pairRel S α) (pairRel S β) (pairRel S γ)
               (Finset.univ.filter (fun x : Fin n => v' x = a))
               (Finset.univ.filter (fun x : Fin n => v' x = b))
               (Finset.univ.filter (fun x : Fin n => v' x = c)) εt
           then (0 : ℝ)
           else triCount (pairRel S α) (pairRel S β) (pairRel S γ)
               (Finset.univ.filter (fun x : Fin n => v' x = a))
               (Finset.univ.filter (fun x : Fin n => v' x = b))
               (Finset.univ.filter (fun x : Fin n => v' x = c))) ≤ εt * (n : ℝ) ^ 3 := by
      rw [hirreg_eq]
      exact hirreg
    refine le_trans (le_of_eq ?_) hmatch_irreg
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
    refine if_congr ?_ rfl rfl
    unfold IsTriadReg
    dsimp only
    rw [octSum_eq_sum_sq]
    rfl

end BridgeToH3

end

end H2R1H3

theorem OMA.solution : OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H2_R1.H3 :=
  H2R1H3.h3_main
