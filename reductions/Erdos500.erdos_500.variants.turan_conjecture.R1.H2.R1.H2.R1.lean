import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1
import Mathlib.Tactic

-- Reduction Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H2.R1 of step Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H2
-- Credit: @TheProshkaPro25

namespace OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H2_R1

noncomputable section

open Finset BigOperators Filter Classical

/- Section 1: Internal Private Definitions and Basic Bounds -/

private def boolToReal (b : Bool) : ℝ :=
  if b then 1 else 0

private def bipSum {n : ℕ} (P : Fin n → Fin n → Bool) (A B : Finset (Fin n)) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ B, boolToReal (P a b)

private def bipDens {n : ℕ} (P : Fin n → Fin n → Bool) (A B : Finset (Fin n)) : ℝ :=
  bipSum P A B / ((A.card : ℝ) * (B.card : ℝ))

private def IsBipReg {n : ℕ} (P : Fin n → Fin n → Bool) (A B : Finset (Fin n)) (ε : ℝ) : Prop :=
  ∀ A' ⊆ A, ∀ B' ⊆ B,
    ε * (A.card : ℝ) ≤ (A'.card : ℝ) →
    ε * (B.card : ℝ) ≤ (B'.card : ℝ) →
    |bipDens P A' B' - bipDens P A B| ≤ ε

private def triCount {n : ℕ} (P12 P13 P23 : Fin n → Fin n → Bool)
    (U V W : Finset (Fin n)) : ℝ :=
  ∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W, boolToReal (P12 x y && P13 x z && P23 y z)

private def triEdgeCount {n : ℕ} (H : Fin n → Fin n → Fin n → Bool)
    (P12 P13 P23 : Fin n → Fin n → Bool) (U V W : Finset (Fin n)) : ℝ :=
  ∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W, boolToReal (H x y z && P12 x y && P13 x z && P23 y z)

private def triDens {n : ℕ} (H : Fin n → Fin n → Fin n → Bool)
    (P12 P13 P23 : Fin n → Fin n → Bool) (U V W : Finset (Fin n)) : ℝ :=
  triEdgeCount H P12 P13 P23 U V W / triCount P12 P13 P23 U V W

private def triadDev {n : ℕ} (H : Fin n → Fin n → Fin n → Bool)
    (P12 P13 P23 : Fin n → Fin n → Bool) (p : ℝ) (x y z : Fin n) : ℝ :=
  if P12 x y && P13 x z && P23 y z then boolToReal (H x y z) - p else 0

private def octSumSq {n : ℕ} (f : Fin n → Fin n → Fin n → ℝ)
    (U V W : Finset (Fin n)) : ℝ :=
  ∑ x0 ∈ U, ∑ x1 ∈ U, ∑ y0 ∈ V, ∑ y1 ∈ V,
    (∑ z ∈ W, f x0 y0 z * f x0 y1 z * f x1 y0 z * f x1 y1 z) ^ 2

private def IsTriadReg {n : ℕ} (H : Fin n → Fin n → Fin n → Bool)
    (P12 P13 P23 : Fin n → Fin n → Bool) (U V W : Finset (Fin n)) (ε : ℝ) : Prop :=
  let d12 := bipDens P12 U V
  let d13 := bipDens P13 U W
  let d23 := bipDens P23 V W
  let p := triDens H P12 P13 P23 U V W
  octSumSq (triadDev H P12 P13 P23 p) U V W ≤
    ε ^ 8 * (d12 * d13 * d23) ^ 4 * (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2

private def k4HyperCount {n : ℕ}
    (H0 H1 H2 H3 : Fin n → Fin n → Fin n → Bool)
    (P01 P02 P03 P12 P13 P23 : Fin n → Fin n → Bool)
    (U0 U1 U2 U3 : Finset (Fin n)) : ℝ :=
  ∑ x ∈ U0, ∑ y ∈ U1, ∑ z ∈ U2, ∑ w ∈ U3,
    boolToReal (H0 x y z && H1 x y w && H2 x z w && H3 y z w &&
      P01 x y && P02 x z && P03 x w && P12 y z && P13 y w && P23 z w)

private structure Partition3 (n : ℕ) where
  t : ℕ
  ht : 0 < t
  ℓ : ℕ
  hℓ : 0 < ℓ
  vcol : Fin n → Fin t
  pcol : Fin n → Fin n → Fin ℓ
  pcol_symm : ∀ x y, pcol x y = pcol y x

private def vCluster {n t : ℕ} (vcol : Fin n → Fin t) (a : Fin t) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => vcol x = a)

private def cluster {n : ℕ} (P : Partition3 n) (a : Fin P.t) : Finset (Fin n) :=
  vCluster P.vcol a

private def pairRel {n : ℕ} (P : Partition3 n) (α : Fin P.ℓ) (x y : Fin n) : Bool :=
  decide (P.pcol x y = α)

private def IsEquitable {n : ℕ} (P : Partition3 n) : Prop :=
  ∀ a : Fin P.t, n / P.t ≤ (cluster P a).card ∧ (cluster P a).card ≤ n / P.t + 1

private structure Refines {n : ℕ} (S P : Partition3 n) where
  vproj : Fin S.t → Fin P.t
  vproj_eq : ∀ x, vproj (S.vcol x) = P.vcol x
  pproj : Fin S.t → Fin S.t → Fin S.ℓ → Fin P.ℓ
  pproj_symm : ∀ a b α, pproj a b α = pproj b a α
  pproj_eq : ∀ x y, pproj (S.vcol x) (S.vcol y) (S.pcol x y) = P.pcol x y

private def IsSubdiv {n : ℕ} (S P : Partition3 n) (R : Refines S P) (m : ℕ) : Prop :=
  S.t = P.t * m ∧ ∀ a : Fin P.t, (Finset.univ.filter (fun u : Fin S.t => R.vproj u = a)).card = m

private def cellTriples {n : ℕ} (P : Partition3 n) (a b c : Fin P.t) (α β γ : Fin P.ℓ) : ℝ :=
  triCount (pairRel P α) (pairRel P β) (pairRel P γ) (cluster P a) (cluster P b) (cluster P c)

private def energy3 {n : ℕ} (H : Fin n → Fin n → Fin n → Bool) (P : Partition3 n) : ℝ :=
  (∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
   ∑ α : Fin P.ℓ, ∑ β : Fin P.ℓ, ∑ γ : Fin P.ℓ,
     cellTriples P a b c α β γ *
       (triDens H (pairRel P α) (pairRel P β) (pairRel P γ)
         (cluster P a) (cluster P b) (cluster P c)) ^ 2) /
  ((n : ℝ) ^ 3)

private def energy2 {n t ℓ : ℕ} (vcol : Fin n → Fin t) (pcol : Fin n → Fin n → Fin ℓ) : ℝ :=
  (∑ a : Fin t, ∑ b : Fin t, ∑ α : Fin ℓ,
    ((vCluster vcol a).card : ℝ) * ((vCluster vcol b).card : ℝ) *
    (bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol a) (vCluster vcol b)) ^ 2) /
  ((n : ℝ) ^ 2)

private def badBipPairs {n t ℓ : ℕ} (vcol : Fin n → Fin t) (pcol : Fin n → Fin n → Fin ℓ)
    (ε : ℝ) : Finset (Fin t × Fin t) :=
  Finset.univ.filter (fun p : Fin t × Fin t =>
    ∃ α : Fin ℓ, ¬ IsBipReg (fun x y => decide (pcol x y = α)) (vCluster vcol p.1) (vCluster vcol p.2) ε)

private abbrev TriadIdx (t ℓ : ℕ) := Fin t × Fin t × Fin t × Fin ℓ × Fin ℓ × Fin ℓ

private def irregTriadTriples {n : ℕ} (H : Fin n → Fin n → Fin n → Bool)
    (P : Partition3 n) (ε : ℝ) : ℝ :=
  ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
  ∑ α : Fin P.ℓ, ∑ β : Fin P.ℓ, ∑ γ : Fin P.ℓ,
    if IsTriadReg H (pairRel P α) (pairRel P β) (pairRel P γ)
        (cluster P a) (cluster P b) (cluster P c) ε
    then 0 else cellTriples P a b c α β γ

private def adjH {n : ℕ} (H : Finset (Finset (Fin n))) (x y z : Fin n) : Bool :=
  decide (x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ({x, y, z} : Finset (Fin n)) ∈ H)

private def neg3 {n : ℕ} (H : Fin n → Fin n → Fin n → Bool) (x y z : Fin n) : Bool :=
  !(H x y z)

/- Rounding into Fin 3: 0 = zero, 1 = one, 2 = mixed -/
private def round3 (γ p : ℝ) : Fin 3 :=
  if p ≤ γ then 0 else if 1 - γ ≤ p then 1 else 2

private lemma round3_true_gt {γ p : ℝ} {b : Bool}
    (hz : round3 γ p = 0 → b = false) (hb : b = true) : γ < p := by
  by_contra hle
  push_neg at hle
  have hr : round3 γ p = 0 := by unfold round3; rw [if_pos hle]
  have hf := hz hr
  rw [hb] at hf
  simp at hf

private lemma round3_false_gt {γ p : ℝ} (hγ4 : γ ≤ 1 / 4) {b : Bool}
    (ho : round3 γ p = 1 → b = true) (hb : b = false) : γ < 1 - p := by
  by_cases h1 : p ≤ γ
  · linarith
  · by_contra hle
    push_neg at hle
    have h2 : 1 - γ ≤ p := by linarith
    have hr : round3 γ p = 1 := by unfold round3; rw [if_neg h1, if_pos h2]
    have ht := ho hr
    rw [hb] at ht
    simp at ht

private lemma pow4_lt_mul4 {γ a b c d : ℝ} (hγ : 0 < γ)
    (ha : γ < a) (hb : γ < b) (hc : γ < c) (hd : γ < d) :
    γ ^ 4 < a * b * c * d := by
  have ha0 : 0 < a := lt_trans hγ ha
  have hb0 : 0 < b := lt_trans hγ hb
  have hc0 : 0 < c := lt_trans hγ hc
  have h1 : γ * γ < a * b :=
    lt_trans (mul_lt_mul_of_pos_right ha hγ) (mul_lt_mul_of_pos_left hb ha0)
  have h2 : γ * γ < c * d :=
    lt_trans (mul_lt_mul_of_pos_right hc hγ) (mul_lt_mul_of_pos_left hd hc0)
  have h3 : (γ * γ) * (γ * γ) < (a * b) * (c * d) :=
    lt_trans (mul_lt_mul_of_pos_right h1 (mul_pos hγ hγ))
      (mul_lt_mul_of_pos_left h2 (mul_pos ha0 hb0))
  have hγ4 : γ ^ 4 = (γ * γ) * (γ * γ) := by ring
  have habcd : a * b * c * d = (a * b) * (c * d) := by ring
  linarith

private lemma four_density_dichotomy {γ α p1 p2 p3 p4 : ℝ}
    (hγ0 : 0 < γ) (hγ4 : γ ≤ 1 / 4) (hα : α < γ ^ 4)
    (hk4 : p1 * p2 * p3 * p4 ≤ α)
    (he1 : p1 * (1 - p2) * (1 - p3) * (1 - p4) ≤ α)
    (he2 : (1 - p1) * p2 * (1 - p3) * (1 - p4) ≤ α)
    (he3 : (1 - p1) * (1 - p2) * p3 * (1 - p4) ≤ α)
    (he4 : (1 - p1) * (1 - p2) * (1 - p3) * p4 ≤ α) :
    ∀ b1 b2 b3 b4 : Bool,
      (round3 γ p1 = 0 → b1 = false) → (round3 γ p1 = 1 → b1 = true) →
      (round3 γ p2 = 0 → b2 = false) → (round3 γ p2 = 1 → b2 = true) →
      (round3 γ p3 = 0 → b3 = false) → (round3 γ p3 = 1 → b3 = true) →
      (round3 γ p4 = 0 → b4 = false) → (round3 γ p4 = 1 → b4 = true) →
      let cnt := (if b1 then 1 else 0) + (if b2 then 1 else 0) +
        (if b3 then 1 else 0) + (if b4 then 1 else 0)
      cnt ≠ 1 ∧ cnt ≠ 4 := by
  intro b1 b2 b3 b4 hz1 ho1 hz2 ho2 hz3 ho3 hz4 ho4
  have h1t : b1 = true → γ < p1 := round3_true_gt hz1
  have h1f : b1 = false → γ < 1 - p1 := round3_false_gt hγ4 ho1
  have h2t : b2 = true → γ < p2 := round3_true_gt hz2
  have h2f : b2 = false → γ < 1 - p2 := round3_false_gt hγ4 ho2
  have h3t : b3 = true → γ < p3 := round3_true_gt hz3
  have h3f : b3 = false → γ < 1 - p3 := round3_false_gt hγ4 ho3
  have h4t : b4 = true → γ < p4 := round3_true_gt hz4
  have h4f : b4 = false → γ < 1 - p4 := round3_false_gt hγ4 ho4
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4
  · dsimp only; norm_num
  · exfalso; have := pow4_lt_mul4 hγ0 (h1f rfl) (h2f rfl) (h3f rfl) (h4t rfl); linarith
  · exfalso; have := pow4_lt_mul4 hγ0 (h1f rfl) (h2f rfl) (h3t rfl) (h4f rfl); linarith
  · dsimp only; norm_num
  · exfalso; have := pow4_lt_mul4 hγ0 (h1f rfl) (h2t rfl) (h3f rfl) (h4f rfl); linarith
  · dsimp only; norm_num
  · dsimp only; norm_num
  · dsimp only; norm_num
  · exfalso; have := pow4_lt_mul4 hγ0 (h1t rfl) (h2f rfl) (h3f rfl) (h4f rfl); linarith
  · dsimp only; norm_num
  · dsimp only; norm_num
  · dsimp only; norm_num
  · dsimp only; norm_num
  · dsimp only; norm_num
  · dsimp only; norm_num
  · exfalso; have := pow4_lt_mul4 hγ0 (h1t rfl) (h2t rfl) (h3t rfl) (h4t rfl); linarith

/- Basic bounds on bipSum, bipDens, triCount, triEdgeCount, triDens -/

private lemma boolToReal_nonneg (b : Bool) : 0 ≤ boolToReal b := by
  cases b <;> simp [boolToReal]

private lemma boolToReal_le_one (b : Bool) : boolToReal b ≤ 1 := by
  cases b <;> simp [boolToReal]

private lemma bipSum_nonneg {n : ℕ} (P : Fin n → Fin n → Bool) (A B : Finset (Fin n)) :
    0 ≤ bipSum P A B := by
  unfold bipSum
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => boolToReal_nonneg _

private lemma bipSum_le_card_mul {n : ℕ} (P : Fin n → Fin n → Bool) (A B : Finset (Fin n)) :
    bipSum P A B ≤ (A.card : ℝ) * (B.card : ℝ) := by
  unfold bipSum
  calc ∑ a ∈ A, ∑ b ∈ B, boolToReal (P a b)
      ≤ ∑ _a ∈ A, ∑ _b ∈ B, (1 : ℝ) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => boolToReal_le_one _
    _ = (A.card : ℝ) * (B.card : ℝ) := by simp

private lemma bipDens_nonneg {n : ℕ} (P : Fin n → Fin n → Bool) (A B : Finset (Fin n)) :
    0 ≤ bipDens P A B :=
  div_nonneg (bipSum_nonneg P A B) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

private lemma bipDens_le_one {n : ℕ} (P : Fin n → Fin n → Bool) (A B : Finset (Fin n)) :
    bipDens P A B ≤ 1 := by
  unfold bipDens
  by_cases h : (A.card : ℝ) * (B.card : ℝ) = 0
  · simp [h]
  · have hpos : 0 < (A.card : ℝ) * (B.card : ℝ) :=
      lt_of_le_of_ne (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Ne.symm h)
    exact (div_le_one hpos).mpr (bipSum_le_card_mul P A B)

private lemma bipSum_eq_zero_of_card_mul_zero {n : ℕ} (P : Fin n → Fin n → Bool)
    (A B : Finset (Fin n)) (h : (A.card : ℝ) * (B.card : ℝ) = 0) :
    bipSum P A B = 0 := by
  linarith [bipSum_nonneg P A B, bipSum_le_card_mul P A B]

private lemma bipSum_symm {n : ℕ} {P : Fin n → Fin n → Bool}
    (hsym : ∀ x y, P x y = P y x) (A B : Finset (Fin n)) :
    bipSum P A B = bipSum P B A := by
  unfold bipSum
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [hsym]

private lemma bipDens_symm {n : ℕ} {P : Fin n → Fin n → Bool}
    (hsym : ∀ x y, P x y = P y x) (A B : Finset (Fin n)) :
    bipDens P A B = bipDens P B A := by
  unfold bipDens
  rw [bipSum_symm hsym, mul_comm]

private lemma isBipReg_symm {n : ℕ} {P : Fin n → Fin n → Bool}
    (hsym : ∀ x y, P x y = P y x) {A B : Finset (Fin n)} {ε : ℝ}
    (hreg : IsBipReg P A B ε) : IsBipReg P B A ε := by
  intro B' hB' A' hA' hBc hAc
  rw [bipDens_symm hsym B' A', bipDens_symm hsym B A]
  exact hreg A' hA' B' hB' hAc hBc

private lemma isBipReg_mono {n : ℕ} {P : Fin n → Fin n → Bool}
    {A B : Finset (Fin n)} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (hreg : IsBipReg P A B ε₁) :
    IsBipReg P A B ε₂ := by
  intro A' hA' B' hB' hAc hBc
  exact le_trans (hreg A' hA' B' hB'
    (le_trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)) hAc)
    (le_trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)) hBc)) hε

private lemma isBipReg_const_true {n : ℕ} (A B : Finset (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    IsBipReg (fun _ _ => true) A B ε := by
  intro A' hA' B' hB' hAc hBc
  have hd : ∀ X Y : Finset (Fin n),
      bipDens (fun _ _ => true) X Y = if (X.card : ℝ) * (Y.card : ℝ) = 0 then 0 else 1 := by
    intro X Y
    unfold bipDens bipSum boolToReal
    simp only [↓reduceIte, Finset.sum_const, nsmul_eq_mul, mul_one]
    split_ifs with h0
    · simp [h0]
    · exact div_self h0
  rw [hd A' B', hd A B]
  by_cases hAB : (A.card : ℝ) * (B.card : ℝ) = 0
  · have hA'B' : (A'.card : ℝ) * (B'.card : ℝ) = 0 := by
      rcases mul_eq_zero.mp hAB with hA | hB
      · have hA0 : A.card = 0 := by exact_mod_cast hA
        have hA'0 : A'.card = 0 := Nat.eq_zero_of_le_zero (hA0 ▸ Finset.card_le_card hA')
        simp [hA'0]
      · have hB0 : B.card = 0 := by exact_mod_cast hB
        have hB'0 : B'.card = 0 := Nat.eq_zero_of_le_zero (hB0 ▸ Finset.card_le_card hB')
        simp [hB'0]
    simp [hAB, hA'B', le_of_lt hε]
  · have hApos : (0 : ℝ) < (A.card : ℝ) := by
      rcases mul_ne_zero_iff.mp hAB with ⟨hA, _⟩
      exact lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hA)
    have hBpos : (0 : ℝ) < (B.card : ℝ) := by
      rcases mul_ne_zero_iff.mp hAB with ⟨_, hB⟩
      exact lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hB)
    have hA'pos : (0 : ℝ) < (A'.card : ℝ) := lt_of_lt_of_le (mul_pos hε hApos) hAc
    have hB'pos : (0 : ℝ) < (B'.card : ℝ) := lt_of_lt_of_le (mul_pos hε hBpos) hBc
    have hA'B' : (A'.card : ℝ) * (B'.card : ℝ) ≠ 0 := ne_of_gt (mul_pos hA'pos hB'pos)
    simp [hAB, hA'B', le_of_lt hε]

private lemma bipDens_refines_sum {n : ℕ} {S P : Partition3 n} (R : Refines S P)
    (u v : Fin S.t) (α : Fin P.ℓ) {A B : Finset (Fin n)}
    (hA : A ⊆ cluster S u) (hB : B ⊆ cluster S v) :
    bipDens (pairRel P α) A B =
      ∑ β ∈ Finset.univ.filter (fun β : Fin S.ℓ => R.pproj u v β = α),
        bipDens (pairRel S β) A B := by
  unfold bipDens
  rw [← Finset.sum_div]
  congr 1
  unfold bipSum pairRel
  calc ∑ x ∈ A, ∑ y ∈ B, boolToReal (decide (P.pcol x y = α))
      = ∑ x ∈ A, ∑ y ∈ B,
          ∑ β ∈ Finset.univ.filter (fun β : Fin S.ℓ => R.pproj u v β = α),
            boolToReal (decide (S.pcol x y = β)) := by
        refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
        have hxu : S.vcol x = u := (Finset.mem_filter.mp (hA hx)).2
        have hyv : S.vcol y = v := (Finset.mem_filter.mp (hB hy)).2
        have hproj : R.pproj u v (S.pcol x y) = P.pcol x y := by
          rw [← hxu, ← hyv]; exact R.pproj_eq x y
        have hsum : ∑ β ∈ Finset.univ.filter (fun β : Fin S.ℓ => R.pproj u v β = α),
            boolToReal (decide (S.pcol x y = β)) =
            if S.pcol x y ∈ Finset.univ.filter (fun β : Fin S.ℓ => R.pproj u v β = α)
            then (1 : ℝ) else 0 := by
          trans ∑ β ∈ Finset.univ.filter (fun β : Fin S.ℓ => R.pproj u v β = α),
              if S.pcol x y = β then (1 : ℝ) else 0
          · refine Finset.sum_congr rfl fun β _ => ?_
            by_cases h : S.pcol x y = β <;> simp [boolToReal, h]
          · exact Finset.sum_ite_eq _ _ _
        rw [hsum]
        have hmem : (S.pcol x y ∈ Finset.univ.filter (fun β : Fin S.ℓ => R.pproj u v β = α)) ↔
            P.pcol x y = α := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hproj]
        by_cases h : P.pcol x y = α <;> simp [boolToReal, h, hmem]
    _ = ∑ x ∈ A, ∑ β ∈ Finset.univ.filter (fun β : Fin S.ℓ => R.pproj u v β = α),
          ∑ y ∈ B, boolToReal (decide (S.pcol x y = β)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ β ∈ Finset.univ.filter (fun β : Fin S.ℓ => R.pproj u v β = α),
          ∑ x ∈ A, ∑ y ∈ B, boolToReal (decide (S.pcol x y = β)) :=
        Finset.sum_comm

private lemma isBipReg_refines_coarse {n : ℕ} {S P : Partition3 n} (R : Refines S P)
    (u v : Fin S.t) {ε_fine ε_coarse : ℝ} (hεf : 0 ≤ ε_fine)
    (hbound : (S.ℓ : ℝ) * ε_fine ≤ ε_coarse)
    (hreg : ∀ β : Fin S.ℓ, IsBipReg (pairRel S β) (cluster S u) (cluster S v) ε_fine) :
    ∀ α : Fin P.ℓ, IsBipReg (pairRel P α) (cluster S u) (cluster S v) ε_coarse := by
  intro α A' hA' B' hB' hAc hBc
  have hfe : ε_fine ≤ ε_coarse := by
    have h1 : (1 : ℝ) ≤ (S.ℓ : ℝ) := by exact_mod_cast S.hℓ
    nlinarith
  have hAc' : ε_fine * ((cluster S u).card : ℝ) ≤ (A'.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hfe (Nat.cast_nonneg _)) hAc
  have hBc' : ε_fine * ((cluster S v).card : ℝ) ≤ (B'.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hfe (Nat.cast_nonneg _)) hBc
  rw [bipDens_refines_sum R u v α hA' hB',
      bipDens_refines_sum R u v α (Finset.Subset.refl _) (Finset.Subset.refl _),
      ← Finset.sum_sub_distrib]
  set F := Finset.univ.filter (fun β : Fin S.ℓ => R.pproj u v β = α)
  calc |∑ β ∈ F, (bipDens (pairRel S β) A' B' - bipDens (pairRel S β) (cluster S u) (cluster S v))|
      ≤ ∑ β ∈ F, |bipDens (pairRel S β) A' B' - bipDens (pairRel S β) (cluster S u) (cluster S v)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _β ∈ F, ε_fine := Finset.sum_le_sum fun β _ => hreg β A' hA' B' hB' hAc' hBc'
    _ = (F.card : ℝ) * ε_fine := by simp
    _ ≤ (S.ℓ : ℝ) * ε_fine := by
        have hFc : (F.card : ℝ) ≤ (S.ℓ : ℝ) := by
          have := Finset.card_le_univ F
          simpa using (Nat.cast_le (α := ℝ).mpr this)
        exact mul_le_mul_of_nonneg_right hFc hεf
    _ ≤ ε_coarse := hbound

private lemma badBipPairs_refines_subset {n : ℕ} {S P : Partition3 n} (R : Refines S P)
    {ε_fine ε_coarse : ℝ} (hεf : 0 ≤ ε_fine) (hbound : (S.ℓ : ℝ) * ε_fine ≤ ε_coarse) :
    badBipPairs S.vcol P.pcol ε_coarse ⊆ badBipPairs S.vcol S.pcol ε_fine := by
  intro p hp
  simp only [badBipPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  by_contra hgood
  push_neg at hgood
  rcases hp with ⟨α, hnot⟩
  exact hnot (isBipReg_refines_coarse R p.1 p.2 hεf hbound hgood α)

private lemma triCount_nonneg {n : ℕ} (P12 P13 P23 : Fin n → Fin n → Bool)
    (U V W : Finset (Fin n)) : 0 ≤ triCount P12 P13 P23 U V W := by
  unfold triCount
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => boolToReal_nonneg _

private lemma triEdgeCount_nonneg {n : ℕ} (H : Fin n → Fin n → Fin n → Bool)
    (P12 P13 P23 : Fin n → Fin n → Bool) (U V W : Finset (Fin n)) :
    0 ≤ triEdgeCount H P12 P13 P23 U V W := by
  unfold triEdgeCount
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => boolToReal_nonneg _

private lemma triEdgeCount_le_triCount {n : ℕ} (H : Fin n → Fin n → Fin n → Bool)
    (P12 P13 P23 : Fin n → Fin n → Bool) (U V W : Finset (Fin n)) :
    triEdgeCount H P12 P13 P23 U V W ≤ triCount P12 P13 P23 U V W := by
  unfold triEdgeCount triCount
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    Finset.sum_le_sum fun z _ => ?_
  cases H x y z <;> cases P12 x y <;> cases P13 x z <;> cases P23 y z <;> simp [boolToReal]

private lemma triEdgeCount_eq_zero_of_triCount_zero {n : ℕ} (H : Fin n → Fin n → Fin n → Bool)
    (P12 P13 P23 : Fin n → Fin n → Bool) (U V W : Finset (Fin n))
    (h : triCount P12 P13 P23 U V W = 0) :
    triEdgeCount H P12 P13 P23 U V W = 0 := by
  linarith [triEdgeCount_nonneg H P12 P13 P23 U V W, triEdgeCount_le_triCount H P12 P13 P23 U V W]

private lemma triDens_nonneg {n : ℕ} (H : Fin n → Fin n → Fin n → Bool)
    (P12 P13 P23 : Fin n → Fin n → Bool) (U V W : Finset (Fin n)) :
    0 ≤ triDens H P12 P13 P23 U V W :=
  div_nonneg (triEdgeCount_nonneg H P12 P13 P23 U V W) (triCount_nonneg P12 P13 P23 U V W)

private lemma triDens_le_one {n : ℕ} (H : Fin n → Fin n → Fin n → Bool)
    (P12 P13 P23 : Fin n → Fin n → Bool) (U V W : Finset (Fin n)) :
    triDens H P12 P13 P23 U V W ≤ 1 := by
  unfold triDens
  by_cases h : triCount P12 P13 P23 U V W = 0
  · simp [h]
  · have hpos : 0 < triCount P12 P13 P23 U V W :=
      lt_of_le_of_ne (triCount_nonneg P12 P13 P23 U V W) (Ne.symm h)
    exact (div_le_one hpos).mpr (triEdgeCount_le_triCount H P12 P13 P23 U V W)

private lemma triEdgeCount_neg3 {n : ℕ} (H : Fin n → Fin n → Fin n → Bool)
    (P12 P13 P23 : Fin n → Fin n → Bool) (U V W : Finset (Fin n)) :
    triEdgeCount (neg3 H) P12 P13 P23 U V W + triEdgeCount H P12 P13 P23 U V W =
      triCount P12 P13 P23 U V W := by
  unfold triEdgeCount triCount neg3
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  cases H x y z <;> cases P12 x y <;> cases P13 x z <;> cases P23 y z <;> simp [boolToReal]

private lemma triDens_neg3 {n : ℕ} (H : Fin n → Fin n → Fin n → Bool)
    (P12 P13 P23 : Fin n → Fin n → Bool) (U V W : Finset (Fin n))
    (htc : triCount P12 P13 P23 U V W ≠ 0) :
    triDens (neg3 H) P12 P13 P23 U V W = 1 - triDens H P12 P13 P23 U V W := by
  unfold triDens
  have hsum := triEdgeCount_neg3 H P12 P13 P23 U V W
  have h1 : triEdgeCount (neg3 H) P12 P13 P23 U V W =
      triCount P12 P13 P23 U V W - triEdgeCount H P12 P13 P23 U V W := by linarith
  rw [h1, sub_div, div_self htc]

private lemma isTriadReg_neg3 {n : ℕ} (H : Fin n → Fin n → Fin n → Bool)
    (P12 P13 P23 : Fin n → Fin n → Bool) (U V W : Finset (Fin n)) {ε : ℝ}
    (htc : triCount P12 P13 P23 U V W ≠ 0)
    (hreg : IsTriadReg H P12 P13 P23 U V W ε) :
    IsTriadReg (neg3 H) P12 P13 P23 U V W ε := by
  unfold IsTriadReg at hreg ⊢
  dsimp only at hreg ⊢
  rw [triDens_neg3 H P12 P13 P23 U V W htc]
  have hdev : ∀ x y z,
      triadDev (neg3 H) P12 P13 P23 (1 - triDens H P12 P13 P23 U V W) x y z =
      - triadDev H P12 P13 P23 (triDens H P12 P13 P23 U V W) x y z := by
    intro x y z
    unfold triadDev neg3
    cases H x y z <;> cases P12 x y <;> cases P13 x z <;> cases P23 y z <;>
      simp [boolToReal] <;> ring
  have hoct : octSumSq (triadDev (neg3 H) P12 P13 P23 (1 - triDens H P12 P13 P23 U V W)) U V W =
      octSumSq (triadDev H P12 P13 P23 (triDens H P12 P13 P23 U V W)) U V W := by
    unfold octSumSq
    refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ =>
      Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun y1 _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [hdev]
    ring
  rw [hoct]
  exact hreg

private lemma isTriadReg_mono {n : ℕ} {H : Fin n → Fin n → Fin n → Bool}
    {P12 P13 P23 : Fin n → Fin n → Bool} {U V W : Finset (Fin n)} {ε₁ ε₂ : ℝ}
    (hε1 : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) (hreg : IsTriadReg H P12 P13 P23 U V W ε₁) :
    IsTriadReg H P12 P13 P23 U V W ε₂ := by
  unfold IsTriadReg at hreg ⊢
  dsimp only at hreg ⊢
  have hpow : ε₁ ^ 8 ≤ ε₂ ^ 8 := pow_le_pow_left₀ hε1 hε 8
  have hnn : 0 ≤ (bipDens P12 U V * bipDens P13 U W * bipDens P23 V W) ^ 4 *
      (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := by positivity
  calc octSumSq _ U V W
      ≤ ε₁ ^ 8 * (bipDens P12 U V * bipDens P13 U W * bipDens P23 V W) ^ 4 *
          (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := hreg
    _ = ε₁ ^ 8 * ((bipDens P12 U V * bipDens P13 U W * bipDens P23 V W) ^ 4 *
          (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2) := by ring
    _ ≤ ε₂ ^ 8 * ((bipDens P12 U V * bipDens P13 U W * bipDens P23 V W) ^ 4 *
          (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hpow hnn
    _ = ε₂ ^ 8 * (bipDens P12 U V * bipDens P13 U W * bipDens P23 V W) ^ 4 *
          (U.card : ℝ) ^ 2 * (V.card : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := by ring

private lemma adjH_perm12 {n : ℕ} (H : Finset (Finset (Fin n))) (x y z : Fin n) :
    adjH H x y z = adjH H y x z := by
  unfold adjH
  have hset : ({x, y, z} : Finset (Fin n)) = {y, x, z} := by
    ext w; simp [or_comm, or_left_comm, or_assoc]
  rw [hset]
  by_cases h1 : x = y <;> by_cases h2 : x = z <;> by_cases h3 : y = z <;>
    simp [h1, h2, h3, eq_comm]

private lemma adjH_perm23 {n : ℕ} (H : Finset (Finset (Fin n))) (x y z : Fin n) :
    adjH H x y z = adjH H x z y := by
  unfold adjH
  have hset : ({x, y, z} : Finset (Fin n)) = {x, z, y} := by
    ext w; simp [or_comm, or_left_comm, or_assoc]
  rw [hset]
  by_cases h1 : x = y <;> by_cases h2 : x = z <;> by_cases h3 : y = z <;>
    simp [h1, h2, h3, eq_comm]

private lemma triCount_swap23 {n : ℕ} {P12 P13 P23 : Fin n → Fin n → Bool}
    (hsym23 : ∀ y z, P23 y z = P23 z y) (U V W : Finset (Fin n)) :
    triCount P12 P13 P23 U V W = triCount P13 P12 P23 U W V := by
  unfold triCount
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  rw [hsym23 y z]
  cases P12 x y <;> cases P13 x z <;> cases P23 z y <;> rfl

private lemma triCount_swap12 {n : ℕ} {P12 P13 P23 : Fin n → Fin n → Bool}
    (hsym12 : ∀ x y, P12 x y = P12 y x) (U V W : Finset (Fin n)) :
    triCount P12 P13 P23 U V W = triCount P12 P23 P13 V U W := by
  unfold triCount
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun z _ => ?_
  rw [hsym12 x y]
  cases P12 y x <;> cases P13 x z <;> cases P23 y z <;> rfl

private lemma triEdgeCount_swap23 {n : ℕ} {H : Fin n → Fin n → Fin n → Bool}
    {P12 P13 P23 : Fin n → Fin n → Bool}
    (hH23 : ∀ x y z, H x y z = H x z y)
    (hsym23 : ∀ y z, P23 y z = P23 z y) (U V W : Finset (Fin n)) :
    triEdgeCount H P12 P13 P23 U V W = triEdgeCount H P13 P12 P23 U W V := by
  unfold triEdgeCount
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  rw [hH23 x y z, hsym23 y z]
  cases H x z y <;> cases P12 x y <;> cases P13 x z <;> cases P23 z y <;> rfl

private lemma triEdgeCount_swap12 {n : ℕ} {H : Fin n → Fin n → Fin n → Bool}
    {P12 P13 P23 : Fin n → Fin n → Bool}
    (hH12 : ∀ x y z, H x y z = H y x z)
    (hsym12 : ∀ x y, P12 x y = P12 y x) (U V W : Finset (Fin n)) :
    triEdgeCount H P12 P13 P23 U V W = triEdgeCount H P12 P23 P13 V U W := by
  unfold triEdgeCount
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun z _ => ?_
  rw [hH12 x y z, hsym12 x y]
  cases H y x z <;> cases P12 y x <;> cases P13 x z <;> cases P23 y z <;> rfl

private lemma triDens_swap23 {n : ℕ} {H : Fin n → Fin n → Fin n → Bool}
    {P12 P13 P23 : Fin n → Fin n → Bool}
    (hH23 : ∀ x y z, H x y z = H x z y)
    (hsym23 : ∀ y z, P23 y z = P23 z y) (U V W : Finset (Fin n)) :
    triDens H P12 P13 P23 U V W = triDens H P13 P12 P23 U W V := by
  unfold triDens
  rw [triEdgeCount_swap23 hH23 hsym23, triCount_swap23 hsym23]

private lemma triDens_swap12 {n : ℕ} {H : Fin n → Fin n → Fin n → Bool}
    {P12 P13 P23 : Fin n → Fin n → Bool}
    (hH12 : ∀ x y z, H x y z = H y x z)
    (hsym12 : ∀ x y, P12 x y = P12 y x) (U V W : Finset (Fin n)) :
    triDens H P12 P13 P23 U V W = triDens H P12 P23 P13 V U W := by
  unfold triDens
  rw [triEdgeCount_swap12 hH12 hsym12, triCount_swap12 hsym12]

/- Weighted Cauchy-Schwarz, L1-L2 bound, and exact Energy2 / Energy3 identities -/

private lemma weighted_cs {ι : Type*} (s : Finset ι) (w d : ι → ℝ)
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

private lemma weighted_l1_le_sqrt {ι : Type*} (s : Finset ι) (w d : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, w i * |d i| ≤
      Real.sqrt (∑ i ∈ s, w i) * Real.sqrt (∑ i ∈ s, w i * d i ^ 2) := by
  have hcs := weighted_cs s w (fun i => |d i|) hw
  have hsq : ∀ i ∈ s, w i * |d i| ^ 2 = w i * d i ^ 2 := fun i _ => by rw [sq_abs]
  rw [Finset.sum_congr rfl hsq] at hcs
  have hnn : 0 ≤ ∑ i ∈ s, w i * |d i| :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (abs_nonneg _)
  have hW : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hw
  have hD : 0 ≤ ∑ i ∈ s, w i * d i ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  rw [← Real.sqrt_mul hW]
  exact Real.le_sqrt_of_sq_le hcs

private lemma weighted_variance_identity {ι : Type*} (s : Finset ι) (w e : ι → ℝ)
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

private lemma sum_vCluster_card {n t : ℕ} (vcol : Fin n → Fin t) :
    ∑ a : Fin t, (vCluster vcol a).card = n := by
  have h := Finset.card_eq_sum_card_fiberwise (f := vcol) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  simpa [vCluster] using h.symm

private lemma sum_vCluster_card_real {n t : ℕ} (vcol : Fin n → Fin t) :
    ∑ a : Fin t, ((vCluster vcol a).card : ℝ) = (n : ℝ) := by
  exact_mod_cast sum_vCluster_card vcol

private lemma sum_bipSum_colors {n ℓ : ℕ} (pcol : Fin n → Fin n → Fin ℓ)
    (A B : Finset (Fin n)) :
    ∑ α : Fin ℓ, bipSum (fun x y => decide (pcol x y = α)) A B =
      (A.card : ℝ) * (B.card : ℝ) := by
  unfold bipSum
  calc ∑ α : Fin ℓ, ∑ x ∈ A, ∑ y ∈ B, boolToReal (decide (pcol x y = α))
      = ∑ x ∈ A, ∑ α : Fin ℓ, ∑ y ∈ B, boolToReal (decide (pcol x y = α)) := Finset.sum_comm
    _ = ∑ x ∈ A, ∑ y ∈ B, ∑ α : Fin ℓ, boolToReal (decide (pcol x y = α)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x ∈ A, ∑ y ∈ B, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        have h : ∑ α : Fin ℓ, boolToReal (decide (pcol x y = α)) =
            ∑ α : Fin ℓ, if pcol x y = α then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun α _ => by by_cases h : pcol x y = α <;> simp [boolToReal, h]
        rw [h]; simp
    _ = (A.card : ℝ) * (B.card : ℝ) := by simp

private lemma sum_bipDens_colors {n ℓ : ℕ} (pcol : Fin n → Fin n → Fin ℓ)
    (A B : Finset (Fin n)) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∑ α : Fin ℓ, bipDens (fun x y => decide (pcol x y = α)) A B = 1 := by
  unfold bipDens
  rw [← Finset.sum_div, sum_bipSum_colors]
  have hpos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := by
    exact mul_pos (Nat.cast_pos.mpr hA.card_pos) (Nat.cast_pos.mpr hB.card_pos)
  exact div_self (ne_of_gt hpos)

private lemma energy2_nonneg {n t ℓ : ℕ} (vcol : Fin n → Fin t) (pcol : Fin n → Fin n → Fin ℓ) :
    0 ≤ energy2 vcol pcol := by
  unfold energy2
  refine div_nonneg ?_ (sq_nonneg _)
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)

private lemma energy2_le_one {n t ℓ : ℕ} (vcol : Fin n → Fin t) (pcol : Fin n → Fin n → Fin ℓ) :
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
      bipDens_nonneg _ _ _
    have hd1 : bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol a) (vCluster vcol b) ≤ 1 :=
      bipDens_le_one _ _ _
    have hsq : (s / c) ^ 2 ≤ s / c := by
      change (bipDens _ _ _) ^ 2 ≤ bipDens _ _ _
      nlinarith
    have hc0 : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hmul : c * (s / c) = s := by
      by_cases hc : c = 0
      · simp [hc, s, bipSum_eq_zero_of_card_mul_zero _ _ _ hc]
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
    _ = ∑ a : Fin t, ∑ b : Fin t, ((vCluster vcol a).card : ℝ) * ((vCluster vcol b).card : ℝ) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          sum_bipSum_colors pcol (vCluster vcol a) (vCluster vcol b)
    _ = (∑ a : Fin t, ((vCluster vcol a).card : ℝ)) *
        (∑ b : Fin t, ((vCluster vcol b).card : ℝ)) := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (n : ℝ) ^ 2 := by rw [sum_vCluster_card_real vcol]; ring

private lemma sum_fiber_pair {t t' ℓ : ℕ} (vproj : Fin t' → Fin t)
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
        Finset.sum_congr rfl fun α _ => by
          rw [Finset.sum_product]

private lemma vCluster_card_fiber {n t t' : ℕ}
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
    exact ⟨fun hx => ⟨by rw [← hv x, hx, ha'], hx⟩, fun hx => hx.2⟩
  exact_mod_cast hnat

private lemma bipSum_fiber {n t t' : ℕ}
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
        if vcol' x = a' then (if vcol' y = b' then boolToReal (P x y) else 0) else 0 := by
    intro a' b'
    unfold bipSum vCluster
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rw [Finset.sum_filter]
    · simp
  simp_rw [hrewrite]
  have hswap :
      ∑ a' ∈ Fa, ∑ b' ∈ Fb, ∑ x : Fin n, ∑ y : Fin n,
        (if vcol' x = a' then (if vcol' y = b' then boolToReal (P x y) else 0) else 0) =
      ∑ x : Fin n, ∑ y : Fin n, ∑ a' ∈ Fa, ∑ b' ∈ Fb,
        (if vcol' x = a' then (if vcol' y = b' then boolToReal (P x y) else 0) else 0) := by
    calc ∑ a' ∈ Fa, ∑ b' ∈ Fb, ∑ x : Fin n, ∑ y : Fin n,
            (if vcol' x = a' then (if vcol' y = b' then boolToReal (P x y) else 0) else 0)
        = ∑ a' ∈ Fa, ∑ x : Fin n, ∑ b' ∈ Fb, ∑ y : Fin n,
            (if vcol' x = a' then (if vcol' y = b' then boolToReal (P x y) else 0) else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x : Fin n, ∑ a' ∈ Fa, ∑ b' ∈ Fb, ∑ y : Fin n,
            (if vcol' x = a' then (if vcol' y = b' then boolToReal (P x y) else 0) else 0) :=
          Finset.sum_comm
      _ = ∑ x : Fin n, ∑ a' ∈ Fa, ∑ y : Fin n, ∑ b' ∈ Fb,
            (if vcol' x = a' then (if vcol' y = b' then boolToReal (P x y) else 0) else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x : Fin n, ∑ y : Fin n, ∑ a' ∈ Fa, ∑ b' ∈ Fb,
            (if vcol' x = a' then (if vcol' y = b' then boolToReal (P x y) else 0) else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  have hrhs : bipSum P (vCluster vcol a) (vCluster vcol b) =
      ∑ x : Fin n, ∑ y : Fin n,
        if vcol x = a then (if vcol y = b then boolToReal (P x y) else 0) else 0 := by
    unfold bipSum vCluster
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rw [Finset.sum_filter]
    · simp
  rw [hrhs]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hinner : ∑ a' ∈ Fa, ∑ b' ∈ Fb,
      (if vcol' x = a' then (if vcol' y = b' then boolToReal (P x y) else 0) else 0) =
      ∑ a' ∈ Fa, if vcol' x = a' then
        (∑ b' ∈ Fb, if vcol' y = b' then boolToReal (P x y) else 0) else 0 :=
    Finset.sum_congr rfl fun a' _ => by split_ifs <;> simp
  rw [hinner, Finset.sum_ite_eq, Finset.sum_ite_eq]
  dsimp only [Fa, Fb]
  simp [Finset.mem_filter, hv x, hv y]

private lemma energy2_sub_eq_variance {n t t' ℓ : ℕ}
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
    have hw : ∀ p ∈ Fa ×ˢ Fb, 0 ≤ w p := fun _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h0 : ∀ p ∈ Fa ×ˢ Fb, w p = 0 → e p = 0 := fun _ _ hp =>
      bipSum_eq_zero_of_card_mul_zero _ _ _ hp
    have hW : ∑ p ∈ Fa ×ˢ Fb, w p = ((vCluster vcol a).card : ℝ) * ((vCluster vcol b).card : ℝ) := by
      rw [Finset.sum_product]
      simp only [w, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [vCluster_card_fiber vcol vcol' vproj hv a, vCluster_card_fiber vcol vcol' vproj hv b]
    have hE : ∑ p ∈ Fa ×ˢ Fb, e p =
        bipSum (fun x y => decide (pcol x y = α)) (vCluster vcol a) (vCluster vcol b) := by
      rw [Finset.sum_product]
      exact bipSum_fiber (fun x y => decide (pcol x y = α)) vcol vcol' vproj hv a b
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
    rw [sum_fiber_pair vproj]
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
  exact sum_fiber_pair vproj (fun a' b' α =>
    ((vCluster vcol' a').card : ℝ) * ((vCluster vcol' b').card : ℝ) *
      (bipDens (fun x y => decide (pcol x y = α)) (vCluster vcol' a') (vCluster vcol' b')) ^ 2)

private lemma energy2_mono {n t t' ℓ : ℕ}
    (vcol : Fin n → Fin t) (vcol' : Fin n → Fin t')
    (vproj : Fin t' → Fin t) (hv : ∀ x, vproj (vcol' x) = vcol x)
    (pcol : Fin n → Fin n → Fin ℓ) :
    energy2 vcol pcol ≤ energy2 vcol' pcol := by
  have h := energy2_sub_eq_variance vcol vcol' vproj hv pcol
  have hnn : 0 ≤ energy2 vcol' pcol - energy2 vcol pcol := by
    rw [h]
    refine div_nonneg ?_ (sq_nonneg _)
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)
  linarith

private def cellProj {n : ℕ} {S P : Partition3 n} (R : Refines S P) :
    TriadIdx S.t S.ℓ → TriadIdx P.t P.ℓ :=
  fun u =>
    (R.vproj u.1, R.vproj u.2.1, R.vproj u.2.2.1,
     R.pproj u.1 u.2.1 u.2.2.2.1,
     R.pproj u.1 u.2.2.1 u.2.2.2.2.1,
     R.pproj u.2.1 u.2.2.1 u.2.2.2.2.2)

private lemma sum_triadIdx {t ℓ : ℕ} (f : TriadIdx t ℓ → ℝ) :
    (∑ u : TriadIdx t ℓ, f u) =
      ∑ a : Fin t, ∑ b : Fin t, ∑ c : Fin t,
        ∑ α : Fin ℓ, ∑ β : Fin ℓ, ∑ γ : Fin ℓ, f (a, b, c, α, β, γ) := by
  simp only [Fintype.sum_prod_type]

private def cellWeightedSum {n : ℕ} (P : Partition3 n) (g : Fin n → Fin n → Fin n → ℝ)
    (u : TriadIdx P.t P.ℓ) : ℝ :=
  ∑ x ∈ cluster P u.1, ∑ y ∈ cluster P u.2.1, ∑ z ∈ cluster P u.2.2.1,
    if pairRel P u.2.2.2.1 x y && pairRel P u.2.2.2.2.1 x z && pairRel P u.2.2.2.2.2 y z
    then g x y z else 0

private lemma cellWeightedSum_eq_univ {n : ℕ} (P : Partition3 n)
    (g : Fin n → Fin n → Fin n → ℝ) (u : TriadIdx P.t P.ℓ) :
    cellWeightedSum P g u =
      ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if (P.vcol x, P.vcol y, P.vcol z, P.pcol x y, P.pcol x z, P.pcol y z) = u
        then g x y z else 0 := by
  rcases u with ⟨a, b, c, α, β, γ⟩
  unfold cellWeightedSum cluster vCluster pairRel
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

private lemma sum_cellWeightedSum_univ {n : ℕ} (P : Partition3 n)
    (g : Fin n → Fin n → Fin n → ℝ) :
    ∑ u : TriadIdx P.t P.ℓ, cellWeightedSum P g u =
      ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, g x y z := by
  simp_rw [cellWeightedSum_eq_univ]
  calc ∑ u : TriadIdx P.t P.ℓ, ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
          (if (P.vcol x, P.vcol y, P.vcol z, P.pcol x y, P.pcol x z, P.pcol y z) = u
           then g x y z else 0)
      = ∑ x : Fin n, ∑ u : TriadIdx P.t P.ℓ, ∑ y : Fin n, ∑ z : Fin n,
          (if (P.vcol x, P.vcol y, P.vcol z, P.pcol x y, P.pcol x z, P.pcol y z) = u
           then g x y z else 0) := Finset.sum_comm
    _ = ∑ x : Fin n, ∑ y : Fin n, ∑ u : TriadIdx P.t P.ℓ, ∑ z : Fin n,
          (if (P.vcol x, P.vcol y, P.vcol z, P.pcol x y, P.pcol x z, P.pcol y z) = u
           then g x y z else 0) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, ∑ u : TriadIdx P.t P.ℓ,
          (if (P.vcol x, P.vcol y, P.vcol z, P.pcol x y, P.pcol x z, P.pcol y z) = u
           then g x y z else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, g x y z := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun z _ => by simp

private lemma sum_cellWeightedSum_fiber {n : ℕ} {S P : Partition3 n} (R : Refines S P)
    (g : Fin n → Fin n → Fin n → ℝ) (v : TriadIdx P.t P.ℓ) :
    ∑ u ∈ Finset.univ.filter (fun u : TriadIdx S.t S.ℓ => cellProj R u = v),
      cellWeightedSum S g u = cellWeightedSum P g v := by
  set F := Finset.univ.filter (fun u : TriadIdx S.t S.ℓ => cellProj R u = v)
  simp_rw [cellWeightedSum_eq_univ]
  calc ∑ u ∈ F, ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
          (if (S.vcol x, S.vcol y, S.vcol z, S.pcol x y, S.pcol x z, S.pcol y z) = u
           then g x y z else 0)
      = ∑ x : Fin n, ∑ u ∈ F, ∑ y : Fin n, ∑ z : Fin n,
          (if (S.vcol x, S.vcol y, S.vcol z, S.pcol x y, S.pcol x z, S.pcol y z) = u
           then g x y z else 0) := Finset.sum_comm
    _ = ∑ x : Fin n, ∑ y : Fin n, ∑ u ∈ F, ∑ z : Fin n,
          (if (S.vcol x, S.vcol y, S.vcol z, S.pcol x y, S.pcol x z, S.pcol y z) = u
           then g x y z else 0) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, ∑ u ∈ F,
          (if (S.vcol x, S.vcol y, S.vcol z, S.pcol x y, S.pcol x z, S.pcol y z) = u
           then g x y z else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
          if (P.vcol x, P.vcol y, P.vcol z, P.pcol x y, P.pcol x z, P.pcol y z) = v
          then g x y z else 0 := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_ite_eq]
        refine if_congr ?_ rfl rfl
        dsimp only [F]
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, cellProj, R.vproj_eq, R.pproj_eq]

private lemma cellTriples_eq_weighted {n : ℕ} (P : Partition3 n) (u : TriadIdx P.t P.ℓ) :
    cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 =
      cellWeightedSum P (fun _ _ _ => 1) u := by
  unfold cellTriples triCount cellWeightedSum boolToReal
  rfl

private lemma triEdgeCount_eq_weighted {n : ℕ} (H : Fin n → Fin n → Fin n → Bool)
    (P : Partition3 n) (u : TriadIdx P.t P.ℓ) :
    triEdgeCount H (pairRel P u.2.2.2.1) (pairRel P u.2.2.2.2.1) (pairRel P u.2.2.2.2.2)
      (cluster P u.1) (cluster P u.2.1) (cluster P u.2.2.1) =
      cellWeightedSum P (fun x y z => boolToReal (H x y z)) u := by
  unfold triEdgeCount cellWeightedSum boolToReal
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  dsimp only
  cases H x y z <;> cases pairRel P u.2.2.2.1 x y <;>
    cases pairRel P u.2.2.2.2.1 x z <;> cases pairRel P u.2.2.2.2.2 y z <;> rfl

private lemma sum_cellTriples_eq_cube {n : ℕ} (P : Partition3 n) :
    ∑ u : TriadIdx P.t P.ℓ,
      cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 = (n : ℝ) ^ 3 := by
  simp_rw [cellTriples_eq_weighted]
  rw [sum_cellWeightedSum_univ]
  simp [pow_three]

private lemma energy3_nonneg {n : ℕ} (H : Fin n → Fin n → Fin n → Bool) (P : Partition3 n) :
    0 ≤ energy3 H P := by
  unfold energy3
  refine div_nonneg ?_ (pow_nonneg (Nat.cast_nonneg _) 3)
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (triCount_nonneg _ _ _ _ _ _) (sq_nonneg _)

private lemma energy3_le_one {n : ℕ} (H : Fin n → Fin n → Fin n → Bool) (P : Partition3 n) :
    energy3 H P ≤ 1 := by
  unfold energy3
  by_cases hn : n = 0
  · simp [hn]
  have hnpos : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  rw [div_le_one hnpos]
  rw [← sum_triadIdx (f := fun u : TriadIdx P.t P.ℓ =>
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
        have h0 := triDens_nonneg H (pairRel P u.2.2.2.1) (pairRel P u.2.2.2.2.1)
          (pairRel P u.2.2.2.2.2) (cluster P u.1) (cluster P u.2.1) (cluster P u.2.2.1)
        have h1 := triDens_le_one H (pairRel P u.2.2.2.1) (pairRel P u.2.2.2.2.1)
          (pairRel P u.2.2.2.2.2) (cluster P u.1) (cluster P u.2.1) (cluster P u.2.2.1)
        have hsq : (triDens H (pairRel P u.2.2.2.1) (pairRel P u.2.2.2.2.1)
          (pairRel P u.2.2.2.2.2) (cluster P u.1) (cluster P u.2.1) (cluster P u.2.2.1)) ^ 2 ≤ 1 := by
          nlinarith
        have hc := triCount_nonneg (pairRel P u.2.2.2.1) (pairRel P u.2.2.2.2.1)
          (pairRel P u.2.2.2.2.2) (cluster P u.1) (cluster P u.2.1) (cluster P u.2.2.1)
        calc cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 *
                (triDens H _ _ _ _ _ _) ^ 2
            ≤ cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 * 1 :=
              mul_le_mul_of_nonneg_left hsq hc
          _ = cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 := mul_one _
    _ = (n : ℝ) ^ 3 := sum_cellTriples_eq_cube P

private lemma energy3_sub_eq_variance {n : ℕ} (H : Fin n → Fin n → Fin n → Bool)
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
  rw [← sum_triadIdx (fun u : TriadIdx S.t S.ℓ =>
    cellTriples S u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 *
      (triDens H (pairRel S u.2.2.2.1) (pairRel S u.2.2.2.2.1) (pairRel S u.2.2.2.2.2)
        (cluster S u.1) (cluster S u.2.1) (cluster S u.2.2.1)) ^ 2),
      ← sum_triadIdx (fun v : TriadIdx P.t P.ℓ =>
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
    have hw : ∀ u ∈ F, 0 ≤ wS u := fun _ _ => triCount_nonneg _ _ _ _ _ _
    have h0 : ∀ u ∈ F, wS u = 0 → eS u = 0 := fun _ _ hu =>
      triEdgeCount_eq_zero_of_triCount_zero H _ _ _ _ _ _ hu
    have hW : ∑ u ∈ F, wS u = wP v := by
      simpa only [wS, wP, cellTriples_eq_weighted] using
        sum_cellWeightedSum_fiber R (fun _ _ _ => 1) v
    have hE : ∑ u ∈ F, eS u = eP v := by
      simpa only [eS, eP, triEdgeCount_eq_weighted] using
        sum_cellWeightedSum_fiber R (fun x y z => boolToReal (H x y z)) v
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

private lemma energy3_mono {n : ℕ} (H : Fin n → Fin n → Fin n → Bool)
    {S P : Partition3 n} (R : Refines S P) :
    energy3 H P ≤ energy3 H S := by
  have h := energy3_sub_eq_variance H R
  have hnn : 0 ≤ energy3 H S - energy3 H P := by
    rw [h]
    refine div_nonneg ?_ (pow_nonneg (Nat.cast_nonneg _) 3)
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (triCount_nonneg _ _ _ _ _ _) (sq_nonneg _)
  linarith

private def refines_refl {n : ℕ} (P : Partition3 n) : Refines P P where
  vproj := id
  vproj_eq _ := rfl
  pproj _ _ α := α
  pproj_symm _ _ _ := rfl
  pproj_eq _ _ := rfl

private def refines_trans {n : ℕ} {S Q P : Partition3 n}
    (R1 : Refines S Q) (R2 : Refines Q P) : Refines S P where
  vproj u := R2.vproj (R1.vproj u)
  vproj_eq x := by rw [R1.vproj_eq, R2.vproj_eq]
  pproj u v α := R2.pproj (R1.vproj u) (R1.vproj v) (R1.pproj u v α)
  pproj_symm u v α := by rw [R1.pproj_symm, R2.pproj_symm]
  pproj_eq x y := by rw [R1.vproj_eq, R1.vproj_eq, R1.pproj_eq, R2.pproj_eq]

/- Equitability bounds -/

private lemma mod_partition_equitable (n t : ℕ) (ht : 0 < t) :
    ∀ a : Fin t,
      n / t ≤ (vCluster (fun x : Fin n => (⟨x.val % t, Nat.mod_lt x.val ht⟩ : Fin t)) a).card ∧
      (vCluster (fun x : Fin n => (⟨x.val % t, Nat.mod_lt x.val ht⟩ : Fin t)) a).card ≤ n / t + 1 := by
  intro a
  set cl := vCluster (fun x : Fin n => (⟨x.val % t, Nat.mod_lt x.val ht⟩ : Fin t)) a
  have hq : ∀ q : ℕ, q * t + a.val < n ↔
      ∃ h : q * t + a.val < n, (⟨q * t + a.val, h⟩ : Fin n) ∈ cl := by
    intro q
    constructor
    · intro h
      refine ⟨h, ?_⟩
      simp only [cl, vCluster, Finset.mem_filter, Finset.mem_univ, true_and]
      ext
      simp [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt a.isLt]
    · rintro ⟨h, _⟩; exact h
  have hinj : ∀ q : ℕ, q < n / t → q * t + a.val < n := by
    intro q hq
    have hdiv := Nat.div_add_mod n t
    have ha := a.isLt
    have hmul : q * t + t ≤ t * (n / t) := by
      have h1 : (q + 1) * t ≤ (n / t) * t := Nat.mul_le_mul_right t (Nat.succ_le_of_lt hq)
      nlinarith
    omega
  have hlo : n / t ≤ cl.card := by
    let f : Fin (n / t) ↪ Fin n :=
      ⟨fun q => ⟨q.val * t + a.val, hinj q.val q.isLt⟩, fun q1 q2 heq => by
        have hv : q1.val * t + a.val = q2.val * t + a.val := congrArg Fin.val heq
        have hmul : q1.val * t = q2.val * t := by omega
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right ht hmul)⟩
    have hsub : (Finset.univ.map f) ⊆ cl := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨q, _, rfl⟩
      exact ((hq q.val).mp (hinj q.val q.isLt)).2
    have := Finset.card_le_card hsub
    simpa [Finset.card_map] using this
  have hhi : cl.card ≤ n / t + 1 := by
    have hmap : ∀ x ∈ cl, x.val / t ∈ Finset.range (n / t + 1) := by
      intro x _
      rw [Finset.mem_range]
      have : x.val / t ≤ n / t := Nat.div_le_div_right (le_of_lt x.isLt)
      omega
    have hinj' : Set.InjOn (fun x : Fin n => x.val / t) (cl : Set (Fin n)) := by
      intro x hx y hy hdiv
      simp only [Finset.mem_coe, cl, vCluster, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have hmodx : x.val % t = a.val := congrArg Fin.val hx
      have hmody : y.val % t = a.val := congrArg Fin.val hy
      apply Fin.ext
      dsimp only at hdiv
      have hdx := Nat.div_add_mod x.val t
      have hdy := Nat.div_add_mod y.val t
      rw [← hdx, ← hdy, hdiv, hmodx, hmody]
    have := Finset.card_le_card_of_injOn (fun x : Fin n => x.val / t) hmap hinj'
    simpa using this
  exact ⟨hlo, hhi⟩

private lemma equitable_cluster_bounds {n : ℕ} {P : Partition3 n}
    (heq : IsEquitable P) (hn : 2 * P.t ≤ n) (a : Fin P.t) :
    (n : ℝ) / (2 * (P.t : ℝ)) ≤ ((cluster P a).card : ℝ) ∧
    ((cluster P a).card : ℝ) ≤ 2 * (n : ℝ) / (P.t : ℝ) := by
  obtain ⟨hlo, hhi⟩ := heq a
  have htpos : (0 : ℝ) < (P.t : ℝ) := Nat.cast_pos.mpr P.ht
  have hdiv := Nat.div_add_mod n P.t
  have hmod := Nat.mod_lt n P.ht
  have hq1 : 1 ≤ n / P.t := by
    have : 2 * P.t ≤ n := hn
    have := Nat.div_le_div_right (c := P.t) this
    rw [Nat.mul_div_cancel 2 P.ht] at this
    omega
  constructor
  · have hnat : n ≤ 2 * (n / P.t) * P.t := by nlinarith
    have hreal : (n : ℝ) ≤ 2 * ((n / P.t : ℕ) : ℝ) * (P.t : ℝ) := by exact_mod_cast hnat
    have hlo' : ((n / P.t : ℕ) : ℝ) ≤ ((cluster P a).card : ℝ) := Nat.cast_le.mpr hlo
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · have hnat : (n / P.t + 1) * P.t ≤ 2 * n := by
      have hmul : (n / P.t + 1) * P.t = P.t * (n / P.t) + P.t := by ring
      omega
    have hreal : ((n / P.t + 1 : ℕ) : ℝ) * (P.t : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hnat
    have hhi' : ((cluster P a).card : ℝ) ≤ ((n / P.t + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hhi
    rw [le_div_iff₀ htpos]
    nlinarith

private lemma equitable_subdiv_ratio {n : ℕ} {P S : Partition3 n} {m : ℕ}
    (heqP : IsEquitable P) (heqS : IsEquitable S) (hSt : S.t = P.t * m)
    (hn : S.t ≤ n) (a : Fin P.t) (u : Fin S.t) :
    ((cluster P a).card : ℝ) ≤ 2 * (m : ℝ) * ((cluster S u).card : ℝ) := by
  have hm : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    rw [this, mul_zero] at hSt
    exact absurd hSt (ne_of_gt S.ht)
  have hP := (heqP a).2
  have hS := (heqS u).1
  have hdiv : n / P.t / m = n / (P.t * m) := Nat.div_div_eq_div_mul n P.t m
  have hq : 1 ≤ n / S.t := (Nat.le_div_iff_mul_le S.ht).mpr (by simpa using hn)
  have hdm := Nat.div_add_mod (n / P.t) m
  have hml := Nat.mod_lt (n / P.t) hm
  have hnat : n / P.t + 1 ≤ 2 * m * (n / S.t) := by
    rw [hSt] at hq ⊢
    rw [hdiv] at hdm
    nlinarith
  have hnat' : (cluster P a).card ≤ 2 * m * (cluster S u).card := by
    calc (cluster P a).card ≤ n / P.t + 1 := hP
      _ ≤ 2 * m * (n / S.t) := hnat
      _ ≤ 2 * m * (cluster S u).card := Nat.mul_le_mul_left (2 * m) hS
  exact_mod_cast hnat'

/- Section 2: Y-Family Counting, Finite Product Averaging, and Hypergraph Helpers -/

private lemma choose_sub_le_ratio_pow {m R k : ℕ} (hk : k ≤ R) (hRm : R ≤ m) (hm : 0 < m) :
    (((m - k).choose (R - k) : ℕ) : ℝ) ≤ ((R : ℝ) / (m : ℝ)) ^ k * (m.choose R : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkR : k ≤ R := Nat.le_of_succ_le hk
    have hprev := ih hkR
    have hmk_pos : 0 < m - k := by omega
    have hRk_pos : 0 < R - k := by omega
    have hident : (m - k) * (m - (k + 1)).choose (R - (k + 1)) =
        (m - k).choose (R - k) * (R - k) := by
      have h1 : m - (k + 1) + 1 = m - k := by omega
      have h2 : R - (k + 1) + 1 = R - k := by omega
      have h := Nat.add_one_mul_choose_eq (m - (k + 1)) (R - (k + 1))
      rwa [h1, h2] at h
    have hident_r : ((m - k : ℕ) : ℝ) * (((m - (k + 1)).choose (R - (k + 1)) : ℕ) : ℝ) =
        (((m - k).choose (R - k) : ℕ) : ℝ) * ((R - k : ℕ) : ℝ) := by
      exact_mod_cast hident
    have hmk_rpos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := Nat.cast_pos.mpr hmk_pos
    have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hratio : ((R - k : ℕ) : ℝ) / ((m - k : ℕ) : ℝ) ≤ (R : ℝ) / (m : ℝ) := by
      rw [div_le_div_iff₀ hmk_rpos hm_rpos]
      have hnat : (R - k) * m ≤ R * (m - k) := by
        have h1 : (R - k) * m + k * m = R * m := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hkR]
        have h2 : R * (m - k) + R * k = R * m := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (le_trans hkR hRm)]
        have h3 : R * k ≤ k * m := by
          rw [Nat.mul_comm R k]
          exact Nat.mul_le_mul_left k hRm
        omega
      exact_mod_cast hnat
    have hstep : (((m - (k + 1)).choose (R - (k + 1)) : ℕ) : ℝ) =
        (((m - k).choose (R - k) : ℕ) : ℝ) * (((R - k : ℕ) : ℝ) / ((m - k : ℕ) : ℝ)) := by
      rw [mul_div_assoc', eq_div_iff (ne_of_gt hmk_rpos), mul_comm]
      exact hident_r
    rw [hstep, pow_succ]
    calc (((m - k).choose (R - k) : ℕ) : ℝ) * (((R - k : ℕ) : ℝ) / ((m - k : ℕ) : ℝ))
        ≤ (((m - k).choose (R - k) : ℕ) : ℝ) * ((R : ℝ) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
      _ ≤ (((R : ℝ) / (m : ℝ)) ^ k * (m.choose R : ℝ)) * ((R : ℝ) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hprev (by positivity)
      _ = ((R : ℝ) / (m : ℝ)) ^ k * ((R : ℝ) / (m : ℝ)) * (m.choose R : ℝ) := by ring

private lemma card_powersetCard_superset {m R : ℕ} (s : Finset (Fin m)) (hs : s.card ≤ R) :
    (((Finset.univ : Finset (Fin m)).powersetCard R).filter (fun t => s ⊆ t)).card =
      (m - s.card).choose (R - s.card) := by
  let U := (Finset.univ : Finset (Fin m)) \ s
  have hUcard : U.card = m - s.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin]
  have hbij : (((Finset.univ : Finset (Fin m)).powersetCard R).filter (fun t => s ⊆ t)).card =
      (U.powersetCard (R - s.card)).card := by
    refine Finset.card_bij (fun t _ => t \ s) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at ht
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨Finset.mem_univ x, hx.2⟩
      · rw [Finset.card_sdiff_of_subset ht.2, ht.1]
    · intro t1 ht1 t2 ht2 heq
      simp only [Finset.mem_filter] at ht1 ht2
      have h1 : t1 = s ∪ (t1 \ s) := (Finset.union_sdiff_of_subset ht1.2).symm
      have h2 : t2 = s ∪ (t2 \ s) := (Finset.union_sdiff_of_subset ht2.2).symm
      rw [h1, h2, heq]
    · intro u hu
      rw [Finset.mem_powersetCard] at hu
      refine ⟨s ∪ u, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        have hdisj : Disjoint s u := by
          rw [Finset.disjoint_left]
          intro x hxs hxu
          exact (Finset.mem_sdiff.mp (hu.1 hxu)).2 hxs
        refine ⟨?_, Finset.subset_union_left⟩
        rw [Finset.card_union_of_disjoint hdisj, hu.2]
        omega
      · have hdisj : Disjoint s u := by
          rw [Finset.disjoint_left]
          intro x hxs hxu
          exact (Finset.mem_sdiff.mp (hu.1 hxu)).2 hxs
        exact Finset.union_sdiff_cancel_left hdisj
  rw [hbij, Finset.card_powersetCard, hUcard]

private lemma card_Y_containing_finset {T m R : ℕ} (hRm : R ≤ m) (hm : 0 < m)
    (A : Finset (Fin T × Fin m)) (hA : A.card ≤ R) :
    (((Finset.univ : Finset (Fin T → Finset (Fin m))).filter
      (fun Y => (∀ a, (Y a).card = R) ∧ ∀ p ∈ A, p.2 ∈ Y p.1)).card : ℝ) ≤
      ((R : ℝ) / (m : ℝ)) ^ A.card * ((m.choose R : ℝ) ^ T) := by
  let req : Fin T → Finset (Fin m) := fun a => (A.filter (fun p => p.1 = a)).image Prod.snd
  have hreq_card : ∀ a : Fin T, (req a).card = (A.filter (fun p => p.1 = a)).card := by
    intro a
    refine Finset.card_image_of_injOn ?_
    intro p hp q hq heq
    simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) heq
  have hreq_sum : ∑ a : Fin T, (req a).card = A.card := by
    simp_rw [hreq_card]
    exact (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := A) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm
  have hreq_le : ∀ a : Fin T, (req a).card ≤ R := by
    intro a
    rw [hreq_card]
    exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hA
  let P : Fin T → Finset (Finset (Fin m)) :=
    fun a => ((Finset.univ : Finset (Fin m)).powersetCard R).filter (fun s => req a ⊆ s)
  have hset_eq : (Finset.univ : Finset (Fin T → Finset (Fin m))).filter
      (fun Y => (∀ a, (Y a).card = R) ∧ ∀ p ∈ A, p.2 ∈ Y p.1) = Fintype.piFinset P := by
    ext Y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, P,
      Finset.mem_powersetCard, Finset.subset_univ, req]
    constructor
    · rintro ⟨hcard, hmem⟩ a
      refine ⟨hcard a, ?_⟩
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      rw [Finset.mem_filter] at hp
      rw [← hp.2]
      exact hmem p hp.1
    · intro h
      refine ⟨fun a => (h a).1, fun p hp => ?_⟩
      exact (h p.1).2 (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩)
  rw [hset_eq, Fintype.card_piFinset]
  push_cast
  calc ∏ a : Fin T, ((P a).card : ℝ)
      = ∏ a : Fin T, (((m - (req a).card).choose (R - (req a).card) : ℕ) : ℝ) := by
        refine Finset.prod_congr rfl fun a _ => ?_
        exact_mod_cast card_powersetCard_superset (req a) (hreq_le a)
    _ ≤ ∏ a : Fin T, (((R : ℝ) / (m : ℝ)) ^ (req a).card * (m.choose R : ℝ)) := by
        refine Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun a _ => ?_
        exact choose_sub_le_ratio_pow (hreq_le a) hRm hm
    _ = (∏ a : Fin T, ((R : ℝ) / (m : ℝ)) ^ (req a).card) * (∏ _a : Fin T, (m.choose R : ℝ)) :=
        Finset.prod_mul_distrib
    _ = ((R : ℝ) / (m : ℝ)) ^ (∑ a : Fin T, (req a).card) * ((m.choose R : ℝ) ^ T) := by
        rw [Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = ((R : ℝ) / (m : ℝ)) ^ A.card * ((m.choose R : ℝ) ^ T) := by rw [hreq_sum]

/- Finite-product probability weights -/

private def prodWeight {ι κ : Type*} [Fintype ι] (w : ι → κ → ℝ) (q : ι → κ) : ℝ :=
  ∏ e : ι, w e (q e)

private lemma prodWeight_nonneg {ι κ : Type*} [Fintype ι] {w : ι → κ → ℝ}
    (hw : ∀ e b, 0 ≤ w e b) (q : ι → κ) : 0 ≤ prodWeight w q :=
  Finset.prod_nonneg fun e _ => hw e (q e)

private lemma prodWeight_sum_eq_one {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {w : ι → κ → ℝ} (hsum : ∀ e, ∑ b : κ, w e b = 1) :
    ∑ q : ι → κ, prodWeight w q = 1 := by
  unfold prodWeight
  rw [← Fintype.prod_sum w]
  simp [hsum]

private lemma prodWeight_marginal1 {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {w : ι → κ → ℝ} (hsum : ∀ e, ∑ b : κ, w e b = 1)
    (e1 : ι) (g : κ → ℝ) :
    ∑ q : ι → κ, prodWeight w q * g (q e1) = ∑ b1 : κ, w e1 b1 * g b1 := by
  have hrew : ∀ q : ι → κ,
      prodWeight w q * g (q e1) =
        ∏ e : ι, if e = e1 then w e (q e) * g (q e) else w e (q e) := by
    intro q
    unfold prodWeight
    rw [← Finset.mul_prod_erase Finset.univ (fun e => w e (q e)) (Finset.mem_univ e1)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun e => if e = e1 then w e (q e) * g (q e) else w e (q e)) (Finset.mem_univ e1)]
    simp only [↓reduceIte]
    have hrest : ∏ e ∈ Finset.univ.erase e1, (if e = e1 then w e (q e) * g (q e) else w e (q e)) =
        ∏ e ∈ Finset.univ.erase e1, w e (q e) :=
      Finset.prod_congr rfl fun e he => if_neg (Finset.mem_erase.mp he).1
    rw [hrest]
    ring
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun e b => if e = e1 then w e b * g b else w e b)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e1)]
  simp only [↓reduceIte]
  have hrest : ∏ e ∈ Finset.univ.erase e1, ∑ b : κ, (if e = e1 then w e b * g b else w e b) = 1 := by
    refine Finset.prod_eq_one fun e he => ?_
    have hne : e ≠ e1 := (Finset.mem_erase.mp he).1
    simp [hne, hsum e]
  rw [hrest, mul_one]

private lemma prodWeight_marginal3 {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {w : ι → κ → ℝ} (hsum : ∀ e, ∑ b : κ, w e b = 1)
    {e1 e2 e3 : ι} (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3)
    (g : κ → κ → κ → ℝ) :
    ∑ q : ι → κ, prodWeight w q * g (q e1) (q e2) (q e3) =
      ∑ b1 : κ, ∑ b2 : κ, ∑ b3 : κ, w e1 b1 * w e2 b2 * w e3 b3 * g b1 b2 b3 := by
  have hind : ∀ (b1 b2 b3 : κ),
      ∑ q : ι → κ, (if q e1 = b1 ∧ q e2 = b2 ∧ q e3 = b3 then prodWeight w q else 0) =
        w e1 b1 * w e2 b2 * w e3 b3 := by
    intro b1 b2 b3
    let h : ι → κ → ℝ := fun e b =>
      if e = e1 then (if b = b1 then w e b else 0)
      else if e = e2 then (if b = b2 then w e b else 0)
      else if e = e3 then (if b = b3 then w e b else 0)
      else w e b
    have hprod : ∀ q : ι → κ,
        (if q e1 = b1 ∧ q e2 = b2 ∧ q e3 = b3 then prodWeight w q else 0) = ∏ e : ι, h e (q e) := by
      intro q
      by_cases hq : q e1 = b1 ∧ q e2 = b2 ∧ q e3 = b3
      · rw [if_pos hq]
        unfold prodWeight
        refine Finset.prod_congr rfl fun e _ => ?_
        dsimp only [h]
        split_ifs with he1 he2 he3 <;> simp_all
      · rw [if_neg hq]
        symm
        apply Finset.prod_eq_zero_iff.mpr
        by_cases h1 : q e1 = b1
        · by_cases h2 : q e2 = b2
          · have h3 : q e3 ≠ b3 := fun h3 => hq ⟨h1, h2, h3⟩
            exact ⟨e3, Finset.mem_univ _, by simp [h, h13.symm, h23.symm, h3]⟩
          · exact ⟨e2, Finset.mem_univ _, by simp [h, h12.symm, h2]⟩
        · exact ⟨e1, Finset.mem_univ _, by simp [h, h1]⟩
    simp_rw [hprod]
    rw [← Fintype.prod_sum h]
    have hfactor : ∀ e : ι, ∑ b : κ, h e b =
        if e = e1 then w e1 b1 else if e = e2 then w e2 b2 else if e = e3 then w e3 b3 else 1 := by
      intro e
      dsimp only [h]
      by_cases he1 : e = e1
      · subst he1; simp
      · by_cases he2 : e = e2
        · subst he2; simp [he1]
        · by_cases he3 : e = e3
          · subst he3; simp [he1, he2]
          · simp [he1, he2, he3, hsum e]
    simp_rw [hfactor]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e1)]
    simp only [↓reduceIte]
    have he2m : e2 ∈ Finset.univ.erase e1 := Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ he2m]
    simp only [h12.symm, ↓reduceIte]
    have he3m : e3 ∈ (Finset.univ.erase e1).erase e2 :=
      Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ _⟩⟩
    rw [← Finset.mul_prod_erase _ _ he3m]
    simp only [h13.symm, h23.symm, ↓reduceIte]
    have hrest : ∏ e ∈ ((Finset.univ.erase e1).erase e2).erase e3,
        (if e = e1 then w e1 b1 else if e = e2 then w e2 b2 else if e = e3 then w e3 b3 else 1) = 1 := by
      refine Finset.prod_eq_one fun e he => ?_
      have hne3 : e ≠ e3 := (Finset.mem_erase.mp he).1
      have hne2 : e ≠ e2 := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
      have hne1 : e ≠ e1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).2).1
      simp [hne1, hne2, hne3]
    rw [hrest, mul_one, mul_assoc]
  have hsplit : ∀ q : ι → κ,
      prodWeight w q * g (q e1) (q e2) (q e3) =
        ∑ b1 : κ, ∑ b2 : κ, ∑ b3 : κ,
          (if q e1 = b1 ∧ q e2 = b2 ∧ q e3 = b3 then prodWeight w q else 0) * g b1 b2 b3 := by
    intro q
    trans ∑ b1 : κ, ∑ b2 : κ, ∑ b3 : κ,
        if q e1 = b1 then (if q e2 = b2 then (if q e3 = b3 then prodWeight w q * g b1 b2 b3 else 0) else 0) else 0
    · simp
    · refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ =>
        Finset.sum_congr rfl fun b3 _ => ?_
      by_cases h1 : q e1 = b1 <;> by_cases h2 : q e2 = b2 <;> by_cases h3 : q e3 = b3 <;>
        simp [h1, h2, h3]
  simp_rw [hsplit]
  calc ∑ q : ι → κ, ∑ b1 : κ, ∑ b2 : κ, ∑ b3 : κ,
          (if q e1 = b1 ∧ q e2 = b2 ∧ q e3 = b3 then prodWeight w q else 0) * g b1 b2 b3
      = ∑ b1 : κ, ∑ q : ι → κ, ∑ b2 : κ, ∑ b3 : κ,
          (if q e1 = b1 ∧ q e2 = b2 ∧ q e3 = b3 then prodWeight w q else 0) * g b1 b2 b3 :=
        Finset.sum_comm
    _ = ∑ b1 : κ, ∑ b2 : κ, ∑ q : ι → κ, ∑ b3 : κ,
          (if q e1 = b1 ∧ q e2 = b2 ∧ q e3 = b3 then prodWeight w q else 0) * g b1 b2 b3 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b1 : κ, ∑ b2 : κ, ∑ b3 : κ, ∑ q : ι → κ,
          (if q e1 = b1 ∧ q e2 = b2 ∧ q e3 = b3 then prodWeight w q else 0) * g b1 b2 b3 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b1 : κ, ∑ b2 : κ, ∑ b3 : κ, w e1 b1 * w e2 b2 * w e3 b3 * g b1 b2 b3 := by
        refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ =>
          Finset.sum_congr rfl fun b3 _ => ?_
        rw [← Finset.sum_mul, hind b1 b2 b3]

private lemma exists_good_of_three_expectations {Ω : Type*} [Fintype Ω]
    {W F1 F2 F3 : Ω → ℝ} {A1 A2 A3 : ℝ}
    (hW0 : ∀ q, 0 ≤ W q) (hWsum : ∑ q : Ω, W q = 1)
    (hF1 : ∀ q, 0 ≤ F1 q) (hF2 : ∀ q, 0 ≤ F2 q) (hF3 : ∀ q, 0 ≤ F3 q)
    (hA1 : 0 < A1) (hA2 : 0 < A2) (hA3 : 0 < A3)
    (hE1 : ∑ q : Ω, W q * F1 q ≤ A1)
    (hE2 : ∑ q : Ω, W q * F2 q ≤ A2)
    (hE3 : ∑ q : Ω, W q * F3 q ≤ A3) :
    ∃ q : Ω, 0 < W q ∧ F1 q < 4 * A1 ∧ F2 q < 4 * A2 ∧ F3 q < 4 * A3 := by
  let F : Ω → ℝ := fun q => F1 q / (4 * A1) + F2 q / (4 * A2) + F3 q / (4 * A3)
  have hEF : ∑ q : Ω, W q * F q ≤ 3 / 4 := by
    have hexp : ∑ q : Ω, W q * F q =
        (∑ q : Ω, W q * F1 q) / (4 * A1) +
        (∑ q : Ω, W q * F2 q) / (4 * A2) +
        (∑ q : Ω, W q * F3 q) / (4 * A3) := by
      simp_rw [F, mul_add, Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div]
    rw [hexp]
    have h1 : (∑ q : Ω, W q * F1 q) / (4 * A1) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : (∑ q : Ω, W q * F2 q) / (4 * A2) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h3 : (∑ q : Ω, W q * F3 q) / (4 * A3) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hex : ∃ q : Ω, 0 < W q ∧ F q < 1 := by
    by_contra hall
    push_neg at hall
    have hge : ∑ q : Ω, W q ≤ ∑ q : Ω, W q * F q := by
      refine Finset.sum_le_sum fun q _ => ?_
      by_cases hWq : W q = 0
      · simp [hWq]
      · have hWpos : 0 < W q := lt_of_le_of_ne (hW0 q) (Ne.symm hWq)
        have hFq : 1 ≤ F q := hall q hWpos
        nlinarith
    linarith
  rcases hex with ⟨q, hWq, hFq⟩
  have h1nn : 0 ≤ F1 q / (4 * A1) := div_nonneg (hF1 q) (by positivity)
  have h2nn : 0 ≤ F2 q / (4 * A2) := div_nonneg (hF2 q) (by positivity)
  have h3nn : 0 ≤ F3 q / (4 * A3) := div_nonneg (hF3 q) (by positivity)
  have h1lt : F1 q / (4 * A1) < 1 := by dsimp only [F] at hFq; linarith
  have h2lt : F2 q / (4 * A2) < 1 := by dsimp only [F] at hFq; linarith
  have h3lt : F3 q / (4 * A3) < 1 := by dsimp only [F] at hFq; linarith
  exact ⟨q, hWq,
    (div_lt_one (by positivity)).mp h1lt,
    (div_lt_one (by positivity)).mp h2lt,
    (div_lt_one (by positivity)).mp h3lt⟩

/- Hypergraph 4-set and 3-set combinatorial helpers -/

private lemma powersetCard_3_of_4 {n : ℕ} {v0 v1 v2 v3 : Fin n}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3) :
    ({v0, v1, v2, v3} : Finset (Fin n)).powersetCard 3 =
      {{v0, v1, v2}, {v0, v1, v3}, {v0, v2, v3}, {v1, v2, v3}} := by
  ext e
  rw [Finset.mem_powersetCard]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hsub, hcard⟩
    have h4 : ({v0, v1, v2, v3} : Finset (Fin n)).card = 4 := by
      simp [Finset.card_insert_of_notMem, h01, h02, h03, h12, h13, h23]
    have hsdiff : (({v0, v1, v2, v3} : Finset (Fin n)) \ e).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, h4, hcard]
    rcases Finset.card_eq_one.mp hsdiff with ⟨w, hw⟩
    have hw_mem : w ∈ ({v0, v1, v2, v3} : Finset (Fin n)) \ e := by
      rw [hw]; exact Finset.mem_singleton_self w
    have hwe : e = ({v0, v1, v2, v3} : Finset (Fin n)).erase w := by
      ext x
      rw [Finset.mem_erase]
      constructor
      · intro hx
        refine ⟨fun hxw => (Finset.mem_sdiff.mp hw_mem).2 (hxw ▸ hx), hsub hx⟩
      · rintro ⟨hxw, hx4⟩
        by_contra hxe
        have hxmem : x ∈ ({v0, v1, v2, v3} : Finset (Fin n)) \ e := Finset.mem_sdiff.mpr ⟨hx4, hxe⟩
        rw [hw, Finset.mem_singleton] at hxmem
        exact hxw hxmem
    have hw4 := (Finset.mem_sdiff.mp hw_mem).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw4
    rcases hw4 with rfl | rfl | rfl | rfl
    · right; right; right; rw [hwe]; ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl | rfl | rfl⟩ <;> simp_all
      · rintro (rfl | rfl | rfl) <;> simp [h01.symm, h02.symm, h03.symm]
    · right; right; left; rw [hwe]; ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl | rfl | rfl⟩ <;> simp_all
      · rintro (rfl | rfl | rfl) <;> simp [h01, h12.symm, h13.symm]
    · right; left; rw [hwe]; ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl | rfl | rfl⟩ <;> simp_all
      · rintro (rfl | rfl | rfl) <;> simp [h02, h12, h23.symm]
    · left; rw [hwe]; ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl | rfl | rfl⟩ <;> simp_all
      · rintro (rfl | rfl | rfl) <;> simp [h03, h13, h23]
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨by intro x; simp; tauto, by simp [Finset.card_insert_of_notMem, h01, h02, h12]⟩
    · refine ⟨by intro x; simp; tauto, by simp [Finset.card_insert_of_notMem, h01, h03, h13]⟩
    · refine ⟨by intro x; simp; tauto, by simp [Finset.card_insert_of_notMem, h02, h03, h23]⟩
    · refine ⟨by intro x; simp; tauto, by simp [Finset.card_insert_of_notMem, h12, h13, h23]⟩

private lemma hypergraphInduce_card_4 {n : ℕ} {G : Finset (Finset (Fin n))}
    (hG : G ⊆ Finset.univ.powersetCard 3)
    {v0 v1 v2 v3 : Fin n}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3) :
    (G.hypergraphInduce {v0, v1, v2, v3}).card =
      (if ({v0, v1, v2} : Finset (Fin n)) ∈ G then 1 else 0) +
      (if ({v0, v1, v3} : Finset (Fin n)) ∈ G then 1 else 0) +
      (if ({v0, v2, v3} : Finset (Fin n)) ∈ G then 1 else 0) +
      (if ({v1, v2, v3} : Finset (Fin n)) ∈ G then 1 else 0) := by
  have heq : G.hypergraphInduce {v0, v1, v2, v3} =
      (({v0, v1, v2, v3} : Finset (Fin n)).powersetCard 3).filter (fun e => e ∈ G) := by
    ext e
    simp only [Finset.hypergraphInduce, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨heG, hsub⟩
      have he3 := (Finset.mem_powersetCard.mp (hG heG)).2
      exact ⟨⟨hsub, he3⟩, heG⟩
    · rintro ⟨⟨hsub, _⟩, heG⟩
      exact ⟨heG, hsub⟩
  rw [heq, powersetCard_3_of_4 h01 h02 h03 h12 h13 h23]
  have hd12 : ({v0, v1, v2} : Finset (Fin n)) ≠ {v0, v1, v3} := by
    intro h; have : v2 ∈ ({v0, v1, v3} : Finset (Fin n)) := h ▸ by simp
    simp [h02.symm, h12.symm, h23] at this
  have hd13 : ({v0, v1, v2} : Finset (Fin n)) ≠ {v0, v2, v3} := by
    intro h; have : v1 ∈ ({v0, v2, v3} : Finset (Fin n)) := h ▸ by simp
    simp [h01.symm, h12, h13] at this
  have hd14 : ({v0, v1, v2} : Finset (Fin n)) ≠ {v1, v2, v3} := by
    intro h; have : v0 ∈ ({v1, v2, v3} : Finset (Fin n)) := h ▸ by simp
    simp [h01, h02, h03] at this
  have hd23 : ({v0, v1, v3} : Finset (Fin n)) ≠ {v0, v2, v3} := by
    intro h; have : v1 ∈ ({v0, v2, v3} : Finset (Fin n)) := h ▸ by simp
    simp [h01.symm, h12, h13] at this
  have hd24 : ({v0, v1, v3} : Finset (Fin n)) ≠ {v1, v2, v3} := by
    intro h; have : v0 ∈ ({v1, v2, v3} : Finset (Fin n)) := h ▸ by simp
    simp [h01, h02, h03] at this
  have hd34 : ({v0, v2, v3} : Finset (Fin n)) ≠ {v1, v2, v3} := by
    intro h; have : v0 ∈ ({v1, v2, v3} : Finset (Fin n)) := h ▸ by simp
    simp [h01, h02, h03] at this
  rw [Finset.card_filter]
  rw [Finset.sum_insert (by simp [hd12, hd13, hd14])]
  rw [Finset.sum_insert (by simp [hd23, hd24])]
  rw [Finset.sum_insert (by simp [hd34])]
  rw [Finset.sum_singleton]
  omega

private lemma not_K4_and_no_E1_of_ord4 {n : ℕ} {G : Finset (Finset (Fin n))}
    (hG : G ⊆ Finset.univ.powersetCard 3)
    (hord : ∀ v0 v1 v2 v3 : Fin n, v0 < v1 → v1 < v2 → v2 < v3 →
      let cnt := (if ({v0, v1, v2} : Finset (Fin n)) ∈ G then 1 else 0) +
        (if ({v0, v1, v3} : Finset (Fin n)) ∈ G then 1 else 0) +
        (if ({v0, v2, v3} : Finset (Fin n)) ∈ G then 1 else 0) +
        (if ({v1, v2, v3} : Finset (Fin n)) ∈ G then 1 else 0)
      cnt ≠ 1 ∧ cnt ≠ 4) :
    ¬ G.ContainsCompleteHypergraph 3 4 ∧
      ∀ S : Finset (Fin n), S.card = 4 → (G.hypergraphInduce S).card ≠ 1 := by
  have hS : ∀ S : Finset (Fin n), S.card = 4 →
      (G.hypergraphInduce S).card ≠ 1 ∧ (G.hypergraphInduce S).card ≠ 4 := by
    intro S hcard
    let emb := S.orderEmbOfFin hcard
    let v0 := emb 0
    let v1 := emb 1
    let v2 := emb 2
    let v3 := emb 3
    have h01 : v0 < v1 := emb.strictMono (by decide)
    have h12 : v1 < v2 := emb.strictMono (by decide)
    have h23 : v2 < v3 := emb.strictMono (by decide)
    have hSeq : S = {v0, v1, v2, v3} := by
      have hsub : ({v0, v1, v2, v3} : Finset (Fin n)) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem S hcard _
      have hc4 : ({v0, v1, v2, v3} : Finset (Fin n)).card = 4 := by
        simp [Finset.card_insert_of_notMem, ne_of_lt h01, ne_of_lt (lt_trans h01 h12),
          ne_of_lt (lt_trans (lt_trans h01 h12) h23), ne_of_lt h12,
          ne_of_lt (lt_trans h12 h23), ne_of_lt h23]
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc4, hcard])).symm
    rw [hSeq, hypergraphInduce_card_4 hG (ne_of_lt h01) (ne_of_lt (lt_trans h01 h12))
      (ne_of_lt (lt_trans (lt_trans h01 h12) h23)) (ne_of_lt h12)
      (ne_of_lt (lt_trans h12 h23)) (ne_of_lt h23)]
    exact hord v0 v1 v2 v3 h01 h12 h23
  refine ⟨?_, fun S hcard => (hS S hcard).1⟩
  rintro ⟨S, hcard, hsub⟩
  have h4 : (G.hypergraphInduce S).card = 4 := by
    have h1 : S.powersetCard 3 ⊆ G.hypergraphInduce S := by
      intro e he
      exact Finset.mem_filter.mpr ⟨hsub he, (Finset.mem_powersetCard.mp he).1⟩
    have h2 : G.hypergraphInduce S ⊆ S.powersetCard 3 := by
      intro e he
      rw [Finset.mem_powersetCard]
      have hf := Finset.mem_filter.mp he
      exact ⟨hf.2, (Finset.mem_powersetCard.mp (hG hf.1)).2⟩
    rw [Finset.Subset.antisymm h2 h1, Finset.card_powersetCard, hcard]
    decide
  exact (hS S hcard).2 h4

private lemma k4HyperCount_K4_eq_zero {n : ℕ} {H : Finset (Finset (Fin n))}
    (hfree : ¬ H.ContainsCompleteHypergraph 3 4)
    (P01 P02 P03 P12 P13 P23 : Fin n → Fin n → Bool)
    {U0 U1 U2 U3 : Finset (Fin n)}
    (hd01 : Disjoint U0 U1) (hd02 : Disjoint U0 U2) (hd03 : Disjoint U0 U3)
    (hd12 : Disjoint U1 U2) (hd13 : Disjoint U1 U3) (hd23 : Disjoint U2 U3) :
    k4HyperCount (adjH H) (adjH H) (adjH H) (adjH H)
      P01 P02 P03 P12 P13 P23 U0 U1 U2 U3 = 0 := by
  unfold k4HyperCount
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy =>
    Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun w hw => ?_
  have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hd01 hx (h ▸ hy)
  have hxz : x ≠ z := fun h => Finset.disjoint_left.mp hd02 hx (h ▸ hz)
  have hxw : x ≠ w := fun h => Finset.disjoint_left.mp hd03 hx (h ▸ hw)
  have hyz : y ≠ z := fun h => Finset.disjoint_left.mp hd12 hy (h ▸ hz)
  have hyw : y ≠ w := fun h => Finset.disjoint_left.mp hd13 hy (h ▸ hw)
  have hzw : z ≠ w := fun h => Finset.disjoint_left.mp hd23 hz (h ▸ hw)
  by_cases hall : adjH H x y z = true ∧ adjH H x y w = true ∧
      adjH H x z w = true ∧ adjH H y z w = true
  · exfalso
    rcases hall with ⟨h1, h2, h3, h4⟩
    simp only [adjH, decide_eq_true_eq] at h1 h2 h3 h4
    apply hfree
    refine ⟨{x, y, z, w}, ?_, ?_⟩
    · simp [Finset.card_insert_of_notMem, hxy, hxz, hxw, hyz, hyw, hzw]
    · rw [powersetCard_3_of_4 hxy hxz hxw hyz hyw hzw]
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact h1.2.2.2
      · exact h2.2.2.2
      · exact h3.2.2.2
      · exact h4.2.2.2
  · have hf : (adjH H x y z && adjH H x y w && adjH H x z w && adjH H y z w &&
        P01 x y && P02 x z && P03 x w && P12 y z && P13 y w && P23 z w) = false := by
      cases h1 : adjH H x y z <;> cases h2 : adjH H x y w <;>
        cases h3 : adjH H x z w <;> cases h4 : adjH H y z w <;> simp_all
    rw [hf]; rfl

private lemma k4HyperCount_E1_le {n : ℕ} {H : Finset (Finset (Fin n))}
    (hH : H ⊆ Finset.univ.powersetCard 3)
    (b0 b1 b2 b3 : Bool)
    (hcnt1 : (if b0 then 1 else 0) + (if b1 then 1 else 0) +
      (if b2 then 1 else 0) + (if b3 then 1 else 0) = 1)
    (P01 P02 P03 P12 P13 P23 : Fin n → Fin n → Bool)
    {U0 U1 U2 U3 : Finset (Fin n)}
    (hd01 : Disjoint U0 U1) (hd02 : Disjoint U0 U2) (hd03 : Disjoint U0 U3)
    (hd12 : Disjoint U1 U2) (hd13 : Disjoint U1 U3) (hd23 : Disjoint U2 U3) :
    let fn (b : Bool) := if b then adjH H else neg3 (adjH H)
    k4HyperCount (fn b0) (fn b1) (fn b2) (fn b3) P01 P02 P03 P12 P13 P23 U0 U1 U2 U3 ≤
      ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) := by
  intro fn
  let Prod4 := U0 ×ˢ (U1 ×ˢ (U2 ×ˢ U3))
  let Good := Prod4.filter (fun q =>
    (fn b0 q.1 q.2.1 q.2.2.1 && fn b1 q.1 q.2.1 q.2.2.2 &&
     fn b2 q.1 q.2.2.1 q.2.2.2 && fn b3 q.2.1 q.2.2.1 q.2.2.2) = true)
  have hle_good : k4HyperCount (fn b0) (fn b1) (fn b2) (fn b3)
      P01 P02 P03 P12 P13 P23 U0 U1 U2 U3 ≤ (Good.card : ℝ) := by
    unfold k4HyperCount
    have hsum : (Good.card : ℝ) = ∑ x ∈ U0, ∑ y ∈ U1, ∑ z ∈ U2, ∑ w ∈ U3,
        if (fn b0 x y z && fn b1 x y w && fn b2 x z w && fn b3 y z w) = true then (1 : ℝ) else 0 := by
      rw [Finset.card_filter]
      push_cast
      simp only [Prod4, Finset.sum_product]
    rw [hsum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => ?_
    cases fn b0 x y z <;> cases fn b1 x y w <;> cases fn b2 x z w <;> cases fn b3 y z w <;>
      cases P01 x y <;> cases P02 x z <;> cases P03 x w <;>
      cases P12 y z <;> cases P13 y w <;> cases P23 z w <;> simp [boolToReal]
  refine le_trans hle_good ?_
  have hcard_le : Good.card ≤ (((Finset.univ : Finset (Fin n)).powersetCard 4).filter
      (fun S => (H.hypergraphInduce S).card = 1)).card := by
    let φ : Fin n × Fin n × Fin n × Fin n → Finset (Fin n) := fun q => {q.1, q.2.1, q.2.2.1, q.2.2.2}
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe, Good, Prod4, Finset.mem_filter, Finset.mem_product] at hq
      rcases hq with ⟨⟨hx, hy, hz, hw⟩, hcond⟩
      have hxy : q.1 ≠ q.2.1 := fun h => Finset.disjoint_left.mp hd01 hx (h ▸ hy)
      have hxz : q.1 ≠ q.2.2.1 := fun h => Finset.disjoint_left.mp hd02 hx (h ▸ hz)
      have hxw : q.1 ≠ q.2.2.2 := fun h => Finset.disjoint_left.mp hd03 hx (h ▸ hw)
      have hyz : q.2.1 ≠ q.2.2.1 := fun h => Finset.disjoint_left.mp hd12 hy (h ▸ hz)
      have hyw : q.2.1 ≠ q.2.2.2 := fun h => Finset.disjoint_left.mp hd13 hy (h ▸ hw)
      have hzw : q.2.2.1 ≠ q.2.2.2 := fun h => Finset.disjoint_left.mp hd23 hz (h ▸ hw)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, φ]
      refine ⟨by simp [Finset.card_insert_of_notMem, hxy, hxz, hxw, hyz, hyw, hzw], ?_⟩
      rw [hypergraphInduce_card_4 hH hxy hxz hxw hyz hyw hzw]
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
      have hiff : ∀ (b : Bool) (u v t : Fin n), u ≠ v → u ≠ t → v ≠ t →
          fn b u v t = true → (({u, v, t} : Finset (Fin n)) ∈ H ↔ b = true) := by
        intro b u v t huv hut hvt hfn
        cases b
        · simp only [fn, Bool.false_eq_true, ↓reduceIte, neg3, Bool.not_eq_true',
            adjH, decide_eq_false_iff_not, not_and] at hfn
          exact ⟨fun hmem => absurd (hfn huv hut hvt hmem) (by decide), fun h => by cases h⟩
        · simp only [fn, ↓reduceIte, adjH, decide_eq_true_eq] at hfn
          exact ⟨fun _ => rfl, fun _ => hfn.2.2.2⟩
      have he0 := hiff b0 q.1 q.2.1 q.2.2.1 hxy hxz hyz h0
      have he1 := hiff b1 q.1 q.2.1 q.2.2.2 hxy hxw hyw h1
      have he2 := hiff b2 q.1 q.2.2.1 q.2.2.2 hxz hxw hzw h2
      have he3 := hiff b3 q.2.1 q.2.2.1 q.2.2.2 hyz hyw hzw h3
      simp only [he0, he1, he2, he3]
      exact hcnt1
    · intro q1 hq1 q2 hq2 heq
      simp only [Finset.mem_coe, Good, Prod4, Finset.mem_filter, Finset.mem_product] at hq1 hq2
      rcases hq1.1 with ⟨hx1, hy1, hz1, hw1⟩
      rcases hq2.1 with ⟨hx2, hy2, hz2, hw2⟩
      have h1 : q1.1 = q2.1 := by
        have hmem : q1.1 ∈ φ q2 := heq ▸ by simp [φ]
        simp only [φ, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h
        · exact h
        · exact absurd (h ▸ hy2) (Finset.disjoint_left.mp hd01 hx1)
        · exact absurd (h ▸ hz2) (Finset.disjoint_left.mp hd02 hx1)
        · exact absurd (h ▸ hw2) (Finset.disjoint_left.mp hd03 hx1)
      have h2 : q1.2.1 = q2.2.1 := by
        have hmem : q1.2.1 ∈ φ q2 := heq ▸ by simp [φ]
        simp only [φ, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h
        · exact absurd (h ▸ hx2) (Finset.disjoint_right.mp hd01 hy1)
        · exact h
        · exact absurd (h ▸ hz2) (Finset.disjoint_left.mp hd12 hy1)
        · exact absurd (h ▸ hw2) (Finset.disjoint_left.mp hd13 hy1)
      have h3 : q1.2.2.1 = q2.2.2.1 := by
        have hmem : q1.2.2.1 ∈ φ q2 := heq ▸ by simp [φ]
        simp only [φ, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h
        · exact absurd (h ▸ hx2) (Finset.disjoint_right.mp hd02 hz1)
        · exact absurd (h ▸ hy2) (Finset.disjoint_right.mp hd12 hz1)
        · exact h
        · exact absurd (h ▸ hw2) (Finset.disjoint_left.mp hd23 hz1)
      have h4 : q1.2.2.2 = q2.2.2.2 := by
        have hmem : q1.2.2.2 ∈ φ q2 := heq ▸ by simp [φ]
        simp only [φ, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h | h
        · exact absurd (h ▸ hx2) (Finset.disjoint_right.mp hd03 hw1)
        · exact absurd (h ▸ hy2) (Finset.disjoint_right.mp hd13 hw1)
        · exact absurd (h ▸ hz2) (Finset.disjoint_right.mp hd23 hw1)
        · exact h
      exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  exact_mod_cast hcard_le

private lemma choose4_le_pow4 (n : ℕ) : (n.choose 4 : ℝ) ≤ (n : ℝ) ^ 4 := by
  have h1 : n.choose 4 ≤ n.descFactorial 4 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n 4
    have hf : 1 ≤ (4 : ℕ).factorial := by decide
    nlinarith
  have h2 : n.descFactorial 4 ≤ n ^ 4 := Nat.descFactorial_le_pow n 4
  exact_mod_cast le_trans h1 h2

private lemma six_mul_choose3_ge {n : ℕ} (hn : 10 ≤ n) :
    (n : ℝ) ^ 3 / 2 ≤ 6 * (n.choose 3 : ℝ) := by
  have hdesc : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n 3
    have hf : (3 : ℕ).factorial = 6 := by decide
    have hd : n.descFactorial 3 = n * (n - 1) * (n - 2) := by
      simp [Nat.descFactorial_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [hf, hd] at h
    exact h.symm
  have hnat : n ^ 3 ≤ 2 * (6 * n.choose 3) := by
    rw [hdesc]
    set k := n - 2
    have hk : 8 ≤ k := by omega
    have h1 : n = k + 2 := by omega
    have h2 : n - 1 = k + 1 := by omega
    rw [h2, h1]
    have hk2 : 8 * k ≤ k * k := by nlinarith
    have hk3 : 64 * k ≤ k * k * k := by nlinarith
    nlinarith
  have hreal : (n : ℝ) ^ 3 ≤ 2 * (6 * (n.choose 3 : ℝ)) := by exact_mod_cast hnat
  linarith

private lemma symmDiff_card_eq_ordered {n : ℕ} {H G : Finset (Finset (Fin n))}
    (hH : H ⊆ Finset.univ.powersetCard 3) (hG : G ⊆ Finset.univ.powersetCard 3) :
    6 * (((H \ G).card : ℝ) + ((G \ H).card : ℝ)) =
      ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ adjH H x y z ≠ adjH G x y z then (1 : ℝ) else 0 := by
  let D := (H \ G) ∪ (G \ H)
  have hDcard : (D.card : ℝ) = ((H \ G).card : ℝ) + ((G \ H).card : ℝ) := by
    have hdisj : Disjoint (H \ G) (G \ H) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    exact_mod_cast Finset.card_union_of_disjoint hdisj
  rw [← hDcard]
  have hDsub : D ⊆ Finset.univ.powersetCard 3 := by
    intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · exact hH (Finset.mem_sdiff.mp h1).1
    · exact hG (Finset.mem_sdiff.mp h2).1
  have hfiber : ∀ e ∈ D,
      (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ({x, y, z} : Finset (Fin n)) = e then (1 : ℝ) else 0) = 6 := by
    intro e he
    have he3 : e.card = 3 := (Finset.mem_powersetCard.mp (hDsub he)).2
    let emb := e.orderEmbOfFin he3
    let a := emb 0
    let b := emb 1
    let c := emb 2
    have hab : a ≠ b := ne_of_lt (emb.strictMono (by decide))
    have hac : a ≠ c := ne_of_lt (emb.strictMono (by decide))
    have hbc : b ≠ c := ne_of_lt (emb.strictMono (by decide))
    have heeq : e = {a, b, c} := by
      have hsub : ({a, b, c} : Finset (Fin n)) ⊆ e := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem e he3 _
      have hc3 : ({a, b, c} : Finset (Fin n)).card = 3 := by
        simp [Finset.card_insert_of_notMem, hab, hac, hbc]
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc3, he3])).symm
    have hiff : ∀ x y z : Fin n,
        (x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ({x, y, z} : Finset (Fin n)) = e) ↔
          ((x, y, z) = (a, b, c) ∨ (x, y, z) = (a, c, b) ∨ (x, y, z) = (b, a, c) ∨
           (x, y, z) = (b, c, a) ∨ (x, y, z) = (c, a, b) ∨ (x, y, z) = (c, b, a)) := by
      intro x y z
      rw [heeq]
      constructor
      · rintro ⟨hxy, hxz, hyz, hset⟩
        have hx : x ∈ ({a, b, c} : Finset (Fin n)) := hset ▸ by simp
        have hy : y ∈ ({a, b, c} : Finset (Fin n)) := hset ▸ by simp
        have hz : z ∈ ({a, b, c} : Finset (Fin n)) := hset ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          rcases hz with rfl | rfl | rfl <;> simp_all
      · rintro (h | h | h | h | h | h) <;>
          simp only [Prod.mk.injEq] at h <;> rcases h with ⟨rfl, rfl, rfl⟩
        · exact ⟨hab, hac, hbc, rfl⟩
        · exact ⟨hac, hab, hbc.symm, by ext w; simp; tauto⟩
        · exact ⟨hab.symm, hbc, hac, by ext w; simp; tauto⟩
        · exact ⟨hbc, hab.symm, hac.symm, by ext w; simp; tauto⟩
        · exact ⟨hac.symm, hbc.symm, hab, by ext w; simp; tauto⟩
        · exact ⟨hbc.symm, hac.symm, hab.symm, by ext w; simp; tauto⟩
    let S6 : Finset (Fin n × Fin n × Fin n) :=
      {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
    have hS6 : S6.card = 6 := by
      simp [S6, Finset.card_insert_of_notMem, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
    calc (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
            if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ({x, y, z} : Finset (Fin n)) = e then (1 : ℝ) else 0)
        = ∑ p : Fin n × Fin n × Fin n, if p ∈ S6 then (1 : ℝ) else 0 := by
          simp only [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun z _ => ?_
          have hmem : (x, y, z) ∈ S6 ↔
              ((x, y, z) = (a, b, c) ∨ (x, y, z) = (a, c, b) ∨ (x, y, z) = (b, a, c) ∨
               (x, y, z) = (b, c, a) ∨ (x, y, z) = (c, a, b) ∨ (x, y, z) = (c, b, a)) := by
            simp [S6]
          simp only [hiff x y z, ← hmem]
      _ = (S6.card : ℝ) := by simp [Finset.sum_ite_mem]
      _ = 6 := by exact_mod_cast hS6
  calc 6 * (D.card : ℝ)
      = ∑ e ∈ D, (6 : ℝ) := by simp [mul_comm]
    _ = ∑ e ∈ D, ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
          if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ({x, y, z} : Finset (Fin n)) = e then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun e he => (hfiber e he).symm
    _ = ∑ x : Fin n, ∑ e ∈ D, ∑ y : Fin n, ∑ z : Fin n,
          if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ({x, y, z} : Finset (Fin n)) = e then (1 : ℝ) else 0 :=
        Finset.sum_comm
    _ = ∑ x : Fin n, ∑ y : Fin n, ∑ e ∈ D, ∑ z : Fin n,
          if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ({x, y, z} : Finset (Fin n)) = e then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, ∑ e ∈ D,
          if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ({x, y, z} : Finset (Fin n)) = e then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
          if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ adjH H x y z ≠ adjH G x y z then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun z _ => ?_
        by_cases hd : x ≠ y ∧ x ≠ z ∧ y ≠ z
        · rcases hd with ⟨hxy, hxz, hyz⟩
          have hsum : (∑ e ∈ D,
              if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ({x, y, z} : Finset (Fin n)) = e then (1 : ℝ) else 0) =
              if ({x, y, z} : Finset (Fin n)) ∈ D then (1 : ℝ) else 0 := by
            trans ∑ e ∈ D, if ({x, y, z} : Finset (Fin n)) = e then (1 : ℝ) else 0
            · exact Finset.sum_congr rfl fun e _ => by simp [hxy, hxz, hyz]
            · exact Finset.sum_ite_eq _ _ _
          rw [hsum]
          have hmemD : ({x, y, z} : Finset (Fin n)) ∈ D ↔ adjH H x y z ≠ adjH G x y z := by
            by_cases h1 : ({x, y, z} : Finset (Fin n)) ∈ H <;>
              by_cases h2 : ({x, y, z} : Finset (Fin n)) ∈ G <;>
              simp [D, adjH, hxy, hxz, hyz, h1, h2]
          simp [hxy, hxz, hyz, hmemD]
        · have hnot : ∀ e, ¬ (x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ({x, y, z} : Finset (Fin n)) = e) :=
            fun _ h => hd ⟨h.1, h.2.1, h.2.2.1⟩
          have hnot2 : ¬ (x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ adjH H x y z ≠ adjH G x y z) :=
            fun h => hd ⟨h.1, h.2.1, h.2.2.1⟩
          simp [hnot, hnot2]

/- Section 3: Stage A - The 2-Tier Hybrid Regularity Loop -/

private abbrev Reg3Stmt : Prop :=
  ∀ (t_in ℓ_in m_min : ℕ), 0 < t_in → 0 < ℓ_in → 1 ≤ m_min →
    ∀ (ε_triad : ℝ), 0 < ε_triad → ∀ (ε_pair : ℕ → ℝ), (∀ ℓ, 0 < ε_pair ℓ) →
    ∃ M_reg N0 : ℕ, ∀ (n : ℕ), N0 ≤ n →
      ∀ (H : Fin n → Fin n → Fin n → Bool) (P_in : Partition3 n),
        IsEquitable P_in → P_in.t = t_in → P_in.ℓ = ℓ_in →
        ∃ (S : Partition3 n) (R : Refines S P_in) (m : ℕ),
          m_min ≤ m ∧ IsSubdiv S P_in R m ∧ IsEquitable S ∧
          S.t ≤ M_reg ∧ S.ℓ ≤ M_reg ∧
          ((badBipPairs S.vcol S.pcol (ε_pair S.ℓ)).card : ℝ) ≤ ε_triad * (S.t : ℝ) ^ 2 ∧
          irregTriadTriples H S ε_triad ≤ ε_triad * (n : ℝ) ^ 3

private lemma badBipPairs_mono_eps {n t ℓ : ℕ} (vcol : Fin n → Fin t) (pcol : Fin n → Fin n → Fin ℓ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    badBipPairs vcol pcol ε₂ ⊆ badBipPairs vcol pcol ε₁ := by
  intro p hp
  simp only [badBipPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  rcases hp with ⟨α, hnot⟩
  exact ⟨α, fun hreg => hnot (isBipReg_mono hε hreg)⟩

private lemma refines_card_le {n : ℕ} {S P : Partition3 n} (R : Refines S P)
    (heq : IsEquitable P) (hn : P.t ≤ n) : P.t ≤ S.t := by
  have hsurj : Function.Surjective R.vproj := by
    intro a
    have hpos : 0 < (cluster P a).card := by
      have h1 : 1 ≤ n / P.t := (Nat.le_div_iff_mul_le P.ht).mpr (by simpa using hn)
      exact lt_of_lt_of_le Nat.zero_lt_one (le_trans h1 (heq a).1)
    rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
    have hxa : P.vcol x = a := (Finset.mem_filter.mp hx).2
    exact ⟨S.vcol x, by rw [R.vproj_eq, hxa]⟩
  have hcard := Fintype.card_le_of_surjective R.vproj hsurj
  simpa using hcard

private lemma reg3_uniform_t (hReg3 : Reg3Stmt)
    (m_req : ℕ → ℕ → ℕ) (hm_req : ∀ t ℓ, 1 ≤ m_req t ℓ)
    (ε_S_req : ℕ → ℕ → ℝ) (hεS_pos : ∀ t ℓ, 0 < ε_S_req t ℓ)
    (ε_p_req : ℕ → ℕ → ℕ → ℝ) (hεp_pos : ∀ t ℓ L, 0 < ε_p_req t ℓ L)
    (t_max ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∃ M_out N_out : ℕ, t_max ≤ M_out ∧ ℓ ≤ M_out ∧ t_max ≤ N_out ∧
      ∀ (n : ℕ), N_out ≤ n → ∀ (H : Fin n → Fin n → Fin n → Bool) (P : Partition3 n),
        IsEquitable P → P.t ≤ t_max → P.ℓ = ℓ →
        ∃ (S : Partition3 n) (R : Refines S P) (m : ℕ),
          m_req P.t ℓ ≤ m ∧ IsSubdiv S P R m ∧ IsEquitable S ∧
          S.t ≤ M_out ∧ S.ℓ ≤ M_out ∧
          ((badBipPairs S.vcol S.pcol (ε_p_req P.t ℓ S.ℓ)).card : ℝ) ≤ ε_S_req P.t ℓ * (S.t : ℝ) ^ 2 ∧
          irregTriadTriples H S (ε_S_req P.t ℓ) ≤ ε_S_req P.t ℓ * (n : ℝ) ^ 3 := by
  have hchoice : ∀ t : ℕ, 0 < t → ∃ M N0 : ℕ, ∀ (n : ℕ), N0 ≤ n →
      ∀ (H : Fin n → Fin n → Fin n → Bool) (P : Partition3 n),
        IsEquitable P → P.t = t → P.ℓ = ℓ →
        ∃ (S : Partition3 n) (R : Refines S P) (m : ℕ),
          m_req t ℓ ≤ m ∧ IsSubdiv S P R m ∧ IsEquitable S ∧
          S.t ≤ M ∧ S.ℓ ≤ M ∧
          ((badBipPairs S.vcol S.pcol (ε_p_req t ℓ S.ℓ)).card : ℝ) ≤ ε_S_req t ℓ * (S.t : ℝ) ^ 2 ∧
          irregTriadTriples H S (ε_S_req t ℓ) ≤ ε_S_req t ℓ * (n : ℝ) ^ 3 :=
    fun t ht => hReg3 t ℓ (m_req t ℓ) ht hℓ (hm_req t ℓ) (ε_S_req t ℓ) (hεS_pos t ℓ)
      (ε_p_req t ℓ) (hεp_pos t ℓ)
  let M_fn : ℕ → ℕ := fun t => if h : 0 < t then (hchoice t h).choose else 0
  let N_fn : ℕ → ℕ := fun t => if h : 0 < t then (hchoice t h).choose_spec.choose else 0
  let M_out := max (max t_max ℓ) ((Finset.Icc 1 t_max).sup M_fn)
  let N_out := max t_max ((Finset.Icc 1 t_max).sup N_fn)
  refine ⟨M_out, N_out, le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _), le_max_left _ _, ?_⟩
  intro n hn H P heq ht_le hℓ_eq
  have hmem : P.t ∈ Finset.Icc 1 t_max := Finset.mem_Icc.mpr ⟨P.ht, ht_le⟩
  have hM_le : M_fn P.t ≤ M_out := le_trans (Finset.le_sup (f := M_fn) hmem) (le_max_right _ _)
  have hN_le : N_fn P.t ≤ N_out := le_trans (Finset.le_sup (f := N_fn) hmem) (le_max_right _ _)
  have hspec := (hchoice P.t P.ht).choose_spec.choose_spec
  have hN' : (hchoice P.t P.ht).choose_spec.choose ≤ n := by
    have : N_fn P.t = (hchoice P.t P.ht).choose_spec.choose := dif_pos P.ht
    omega
  obtain ⟨S, R, m, hm, hsub, heqS, hSt, hSℓ, hbad, hirreg⟩ := hspec n hN' H P heq rfl hℓ_eq
  have hM' : (hchoice P.t P.ht).choose ≤ M_out := by
    have : M_fn P.t = (hchoice P.t P.ht).choose := dif_pos P.ht
    omega
  exact ⟨S, R, m, hm, hsub, heqS, le_trans hSt hM', le_trans hSℓ hM', hbad, hirreg⟩

private lemma inner_loop (hReg3 : Reg3Stmt)
    (ε_bad_P : ℝ) (hεbad : 0 < ε_bad_P)
    (ε_p_P : ℕ → ℝ) (hεpP : ∀ ℓ, 0 < ε_p_P ℓ)
    (δ2 : ℕ → ℝ) (hδ2 : ∀ ℓ, 0 < δ2 ℓ)
    (m_req : ℕ → ℕ → ℕ) (hm_req : ∀ t ℓ, 1 ≤ m_req t ℓ)
    (ε_S_req : ℕ → ℕ → ℝ) (hεS_pos : ∀ t ℓ, 0 < ε_S_req t ℓ)
    (hεS_le : ∀ t ℓ, ε_S_req t ℓ ≤ ε_bad_P)
    (ε_p_req : ℕ → ℕ → ℕ → ℝ) (hεp_pos : ∀ t ℓ L, 0 < ε_p_req t ℓ L)
    (hεp_union : ∀ (t ℓ L : ℕ), 0 < L → (L : ℝ) * ε_p_req t ℓ L ≤ ε_p_P ℓ)
    (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∀ (j t_max : ℕ), ∃ T_out L_out N_out : ℕ, t_max ≤ T_out ∧ ℓ ≤ L_out ∧ t_max ≤ N_out ∧
      ∀ (n : ℕ), N_out ≤ n → ∀ (H : Fin n → Fin n → Fin n → Bool) (P : Partition3 n),
        IsEquitable P → P.t ≤ t_max → P.ℓ = ℓ →
        ((badBipPairs P.vcol P.pcol (ε_p_P ℓ)).card : ℝ) ≤ ε_bad_P * (P.t : ℝ) ^ 2 →
        1 - energy2 P.vcol P.pcol ≤ (j : ℝ) * δ2 ℓ →
        ∃ (P' S : Partition3 n) (RP : Refines P' P) (R : Refines S P') (m : ℕ),
          P'.ℓ = ℓ ∧ IsEquitable P' ∧ P'.t ≤ T_out ∧
          ((badBipPairs P'.vcol P'.pcol (ε_p_P ℓ)).card : ℝ) ≤ ε_bad_P * (P'.t : ℝ) ^ 2 ∧
          m_req P'.t ℓ ≤ m ∧ IsSubdiv S P' R m ∧ IsEquitable S ∧
          S.t ≤ T_out ∧ S.ℓ ≤ L_out ∧
          ((badBipPairs S.vcol S.pcol (ε_p_req P'.t ℓ S.ℓ)).card : ℝ) ≤ ε_S_req P'.t ℓ * (S.t : ℝ) ^ 2 ∧
          irregTriadTriples H S (ε_S_req P'.t ℓ) ≤ ε_S_req P'.t ℓ * (n : ℝ) ^ 3 ∧
          energy2 S.vcol P'.pcol - energy2 P'.vcol P'.pcol ≤ δ2 ℓ := by
  intro j
  induction j with
  | zero =>
    intro t_max
    obtain ⟨M1, N1, htM1, hℓM1, htN1, hstep1⟩ :=
      reg3_uniform_t hReg3 m_req hm_req ε_S_req hεS_pos ε_p_req hεp_pos t_max ℓ hℓ
    refine ⟨M1, M1, N1, htM1, hℓM1, htN1, ?_⟩
    intro n hn H P heq ht_le hℓ_eq hbadP he2
    obtain ⟨S, R, m, hm, hsub, heqS, hSt, hSℓ, hbadS, hirregS⟩ := hstep1 n hn H P heq ht_le hℓ_eq
    have he2_S : energy2 S.vcol P.pcol ≤ 1 := energy2_le_one S.vcol P.pcol
    have he2_P : 1 ≤ energy2 P.vcol P.pcol := by simp at he2; linarith
    have hdiff : energy2 S.vcol P.pcol - energy2 P.vcol P.pcol ≤ δ2 ℓ := by
      have := hδ2 ℓ; linarith
    exact ⟨P, S, refines_refl P, R, m, hℓ_eq, heq, le_trans ht_le htM1, hbadP,
      hm, hsub, heqS, hSt, hSℓ, hbadS, hirregS, hdiff⟩
  | succ j ih =>
    intro t_max
    obtain ⟨M1, N1, htM1, hℓM1, htN1, hstep1⟩ :=
      reg3_uniform_t hReg3 m_req hm_req ε_S_req hεS_pos ε_p_req hεp_pos t_max ℓ hℓ
    obtain ⟨T2, L2, N2, hM1T2, hℓL2, hM1N2, hih⟩ := ih M1
    refine ⟨max M1 T2, max M1 L2, max N1 N2,
      le_trans htM1 (le_max_left _ _), le_trans hℓM1 (le_max_left _ _),
      le_trans htN1 (le_max_left _ _), ?_⟩
    intro n hn H P heq ht_le hℓ_eq hbadP he2
    have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨S, R, m, hm, hsub, heqS, hSt, hSℓ, hbadS, hirregS⟩ := hstep1 n hn1 H P heq ht_le hℓ_eq
    by_cases hgood : energy2 S.vcol P.pcol - energy2 P.vcol P.pcol ≤ δ2 ℓ
    · exact ⟨P, S, refines_refl P, R, m, hℓ_eq, heq,
        le_trans (le_trans ht_le htM1) (le_max_left _ _), hbadP,
        hm, hsub, heqS, le_trans hSt (le_max_left _ _), le_trans hSℓ (le_max_left _ _),
        hbadS, hirregS, hgood⟩
    · push_neg at hgood
      let P1 : Partition3 n := {
        t := S.t
        ht := S.ht
        ℓ := P.ℓ
        hℓ := P.hℓ
        vcol := S.vcol
        pcol := P.pcol
        pcol_symm := P.pcol_symm
      }
      let R1 : Refines P1 P := {
        vproj := R.vproj
        vproj_eq := R.vproj_eq
        pproj := fun _ _ α => α
        pproj_symm := fun _ _ _ => rfl
        pproj_eq := fun _ _ => rfl
      }
      have hbadP1 : ((badBipPairs P1.vcol P1.pcol (ε_p_P ℓ)).card : ℝ) ≤ ε_bad_P * (P1.t : ℝ) ^ 2 := by
        have hsub_bad : badBipPairs S.vcol P.pcol (ε_p_P ℓ) ⊆
            badBipPairs S.vcol S.pcol (ε_p_req P.t ℓ S.ℓ) :=
          badBipPairs_refines_subset R (le_of_lt (hεp_pos P.t ℓ S.ℓ))
            (hεp_union P.t ℓ S.ℓ S.hℓ)
        have hcard : ((badBipPairs S.vcol P.pcol (ε_p_P ℓ)).card : ℝ) ≤
            ((badBipPairs S.vcol S.pcol (ε_p_req P.t ℓ S.ℓ)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub_bad)
        have hεle : ε_S_req P.t ℓ * (S.t : ℝ) ^ 2 ≤ ε_bad_P * (S.t : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (hεS_le P.t ℓ) (sq_nonneg _)
        exact le_trans (le_trans hcard hbadS) hεle
      have he2_P1 : 1 - energy2 P1.vcol P1.pcol ≤ (j : ℝ) * δ2 ℓ := by
        change 1 - energy2 S.vcol P.pcol ≤ (j : ℝ) * δ2 ℓ
        push_cast at he2
        linarith
      obtain ⟨P', S', RP', R', m', hP'ℓ, heqP', hP't, hbadP', hm', hsub', heqS', hS't, hS'ℓ,
        hbadS', hirregS', hdiff'⟩ := hih n hn2 H P1 heqS hSt hℓ_eq hbadP1 he2_P1
      exact ⟨P', S', refines_trans RP' R1, R', m', hP'ℓ, heqP', le_trans hP't (le_max_right _ _),
        hbadP', hm', hsub', heqS', le_trans hS't (le_max_right _ _),
        le_trans hS'ℓ (le_max_right _ _), hbadS', hirregS', hdiff'⟩

private lemma inner_loop_uniform_l (hReg3 : Reg3Stmt)
    (ε_bad_P : ℝ) (hεbad : 0 < ε_bad_P)
    (ε_p_P : ℕ → ℝ) (hεpP : ∀ ℓ, 0 < ε_p_P ℓ)
    (δ2 : ℕ → ℝ) (hδ2 : ∀ ℓ, 0 < δ2 ℓ)
    (m_req : ℕ → ℕ → ℕ) (hm_req : ∀ t ℓ, 1 ≤ m_req t ℓ)
    (ε_S_req : ℕ → ℕ → ℝ) (hεS_pos : ∀ t ℓ, 0 < ε_S_req t ℓ)
    (hεS_le : ∀ t ℓ, ε_S_req t ℓ ≤ ε_bad_P)
    (ε_p_req : ℕ → ℕ → ℕ → ℝ) (hεp_pos : ∀ t ℓ L, 0 < ε_p_req t ℓ L)
    (hεp_union : ∀ (t ℓ L : ℕ), 0 < L → (L : ℝ) * ε_p_req t ℓ L ≤ ε_p_P ℓ)
    (t_max ℓ_max : ℕ) :
    ∃ T_out L_out N_out : ℕ, t_max ≤ T_out ∧ ℓ_max ≤ L_out ∧ t_max ≤ N_out ∧
      ∀ (n : ℕ), N_out ≤ n → ∀ (H : Fin n → Fin n → Fin n → Bool) (P : Partition3 n),
        IsEquitable P → P.t ≤ t_max → P.ℓ ≤ ℓ_max →
        ((badBipPairs P.vcol P.pcol (ε_p_P P.ℓ)).card : ℝ) ≤ ε_bad_P * (P.t : ℝ) ^ 2 →
        ∃ (P' S : Partition3 n) (RP : Refines P' P) (R : Refines S P') (m : ℕ),
          P'.ℓ = P.ℓ ∧ IsEquitable P' ∧ P'.t ≤ T_out ∧
          ((badBipPairs P'.vcol P'.pcol (ε_p_P P'.ℓ)).card : ℝ) ≤ ε_bad_P * (P'.t : ℝ) ^ 2 ∧
          m_req P'.t P'.ℓ ≤ m ∧ IsSubdiv S P' R m ∧ IsEquitable S ∧
          S.t ≤ T_out ∧ S.ℓ ≤ L_out ∧
          ((badBipPairs S.vcol S.pcol (ε_p_req P'.t P'.ℓ S.ℓ)).card : ℝ) ≤ ε_S_req P'.t P'.ℓ * (S.t : ℝ) ^ 2 ∧
          irregTriadTriples H S (ε_S_req P'.t P'.ℓ) ≤ ε_S_req P'.t P'.ℓ * (n : ℝ) ^ 3 ∧
          energy2 S.vcol P'.pcol - energy2 P'.vcol P'.pcol ≤ δ2 P'.ℓ := by
  have hchoice : ∀ ℓ : ℕ, 0 < ℓ →
      ∃ T_out L_out N_out : ℕ, t_max ≤ T_out ∧ ℓ ≤ L_out ∧ t_max ≤ N_out ∧
        ∀ (n : ℕ), N_out ≤ n → ∀ (H : Fin n → Fin n → Fin n → Bool) (P : Partition3 n),
          IsEquitable P → P.t ≤ t_max → P.ℓ = ℓ →
          ((badBipPairs P.vcol P.pcol (ε_p_P ℓ)).card : ℝ) ≤ ε_bad_P * (P.t : ℝ) ^ 2 →
          1 - energy2 P.vcol P.pcol ≤ ((⌈1 / δ2 ℓ⌉₊ : ℕ) : ℝ) * δ2 ℓ →
          ∃ (P' S : Partition3 n) (RP : Refines P' P) (R : Refines S P') (m : ℕ),
            P'.ℓ = ℓ ∧ IsEquitable P' ∧ P'.t ≤ T_out ∧
            ((badBipPairs P'.vcol P'.pcol (ε_p_P ℓ)).card : ℝ) ≤ ε_bad_P * (P'.t : ℝ) ^ 2 ∧
            m_req P'.t ℓ ≤ m ∧ IsSubdiv S P' R m ∧ IsEquitable S ∧
            S.t ≤ T_out ∧ S.ℓ ≤ L_out ∧
            ((badBipPairs S.vcol S.pcol (ε_p_req P'.t ℓ S.ℓ)).card : ℝ) ≤ ε_S_req P'.t ℓ * (S.t : ℝ) ^ 2 ∧
            irregTriadTriples H S (ε_S_req P'.t ℓ) ≤ ε_S_req P'.t ℓ * (n : ℝ) ^ 3 ∧
            energy2 S.vcol P'.pcol - energy2 P'.vcol P'.pcol ≤ δ2 ℓ :=
    fun ℓ hℓ => inner_loop hReg3 ε_bad_P hεbad ε_p_P hεpP δ2 hδ2 m_req hm_req
      ε_S_req hεS_pos hεS_le ε_p_req hεp_pos hεp_union ℓ hℓ ⌈1 / δ2 ℓ⌉₊ t_max
  let T_fn : ℕ → ℕ := fun ℓ => if h : 0 < ℓ then (hchoice ℓ h).choose else 0
  let L_fn : ℕ → ℕ := fun ℓ => if h : 0 < ℓ then (hchoice ℓ h).choose_spec.choose else 0
  let N_fn : ℕ → ℕ := fun ℓ => if h : 0 < ℓ then (hchoice ℓ h).choose_spec.choose_spec.choose else 0
  let T_out := max t_max ((Finset.Icc 1 ℓ_max).sup T_fn)
  let L_out := max ℓ_max ((Finset.Icc 1 ℓ_max).sup L_fn)
  let N_out := max t_max ((Finset.Icc 1 ℓ_max).sup N_fn)
  refine ⟨T_out, L_out, N_out, le_max_left _ _, le_max_left _ _, le_max_left _ _, ?_⟩
  intro n hn H P heq ht_le hℓ_le hbadP
  have hmem : P.ℓ ∈ Finset.Icc 1 ℓ_max := Finset.mem_Icc.mpr ⟨P.hℓ, hℓ_le⟩
  have hT_le : T_fn P.ℓ ≤ T_out := le_trans (Finset.le_sup (f := T_fn) hmem) (le_max_right _ _)
  have hL_le : L_fn P.ℓ ≤ L_out := le_trans (Finset.le_sup (f := L_fn) hmem) (le_max_right _ _)
  have hN_le : N_fn P.ℓ ≤ N_out := le_trans (Finset.le_sup (f := N_fn) hmem) (le_max_right _ _)
  have hspec := (hchoice P.ℓ P.hℓ).choose_spec.choose_spec.choose_spec.2.2.2
  have hN' : (hchoice P.ℓ P.hℓ).choose_spec.choose_spec.choose ≤ n := by
    have : N_fn P.ℓ = (hchoice P.ℓ P.hℓ).choose_spec.choose_spec.choose := dif_pos P.hℓ
    omega
  have he2_bnd : 1 - energy2 P.vcol P.pcol ≤ ((⌈1 / δ2 P.ℓ⌉₊ : ℕ) : ℝ) * δ2 P.ℓ := by
    have hnn := energy2_nonneg P.vcol P.pcol
    have hceil : 1 / δ2 P.ℓ ≤ (⌈1 / δ2 P.ℓ⌉₊ : ℝ) := Nat.le_ceil _
    have h1 : 1 ≤ (⌈1 / δ2 P.ℓ⌉₊ : ℝ) * δ2 P.ℓ :=
      (div_le_iff₀ (hδ2 P.ℓ)).mp hceil
    linarith
  obtain ⟨P', S, RP, R, m, hP'ℓ, heqP', hP't, hbadP', hm, hsub, heqS, hSt, hSℓ, hbadS, hirregS, hdiff⟩ :=
    hspec n hN' H P heq ht_le rfl hbadP he2_bnd
  have hT' : (hchoice P.ℓ P.hℓ).choose ≤ T_out := by
    have : T_fn P.ℓ = (hchoice P.ℓ P.hℓ).choose := dif_pos P.hℓ; omega
  have hL' : (hchoice P.ℓ P.hℓ).choose_spec.choose ≤ L_out := by
    have : L_fn P.ℓ = (hchoice P.ℓ P.hℓ).choose_spec.choose := dif_pos P.hℓ; omega
  refine ⟨P', S, RP, R, m, hP'ℓ, heqP', le_trans hP't hT', ?_, ?_, hsub, heqS,
    le_trans hSt hT', le_trans hSℓ hL', ?_, ?_, ?_⟩
  · rw [show ε_p_P P'.ℓ = ε_p_P P.ℓ from congrArg ε_p_P hP'ℓ]; exact hbadP'
  · rwa [hP'ℓ]
  · rwa [hP'ℓ]
  · rwa [hP'ℓ]
  · rw [show δ2 P'.ℓ = δ2 P.ℓ from congrArg δ2 hP'ℓ]; exact hdiff

private lemma outer_loop (hReg3 : Reg3Stmt)
    (ε_bad_P : ℝ) (hεbad : 0 < ε_bad_P)
    (ε_p_P : ℕ → ℝ) (hεpP : ∀ ℓ, 0 < ε_p_P ℓ)
    (δ2 : ℕ → ℝ) (hδ2 : ∀ ℓ, 0 < δ2 ℓ)
    (ζ1 : ℝ) (hζ1 : 0 < ζ1)
    (m_req : ℕ → ℕ → ℕ) (hm_req : ∀ t ℓ, 1 ≤ m_req t ℓ)
    (ε_S_req : ℕ → ℕ → ℝ) (hεS_pos : ∀ t ℓ, 0 < ε_S_req t ℓ)
    (hεS_le : ∀ t ℓ, ε_S_req t ℓ ≤ ε_bad_P)
    (ε_p_req : ℕ → ℕ → ℕ → ℝ) (hεp_pos : ∀ t ℓ L, 0 < ε_p_req t ℓ L)
    (hεp_union : ∀ (t ℓ L : ℕ), 0 < L → (L : ℝ) * ε_p_req t ℓ L ≤ ε_p_P ℓ)
    (hεp_next : ∀ t ℓ L, ε_p_req t ℓ L ≤ ε_p_P L) :
    ∀ (k t_max ℓ_max : ℕ), ∃ T_out L_out N_out : ℕ, t_max ≤ T_out ∧ ℓ_max ≤ L_out ∧ t_max ≤ N_out ∧
      ∀ (n : ℕ), N_out ≤ n → ∀ (H : Fin n → Fin n → Fin n → Bool) (Q : Partition3 n),
        IsEquitable Q → Q.t ≤ t_max → Q.ℓ ≤ ℓ_max →
        ((badBipPairs Q.vcol Q.pcol (ε_p_P Q.ℓ)).card : ℝ) ≤ ε_bad_P * (Q.t : ℝ) ^ 2 →
        1 - energy3 H Q ≤ (k : ℝ) * ζ1 →
        ∃ (P S : Partition3 n) (R : Refines S P) (m : ℕ),
          Q.t ≤ P.t ∧ IsEquitable P ∧ P.t ≤ T_out ∧ P.ℓ ≤ L_out ∧
          ((badBipPairs P.vcol P.pcol (ε_p_P P.ℓ)).card : ℝ) ≤ ε_bad_P * (P.t : ℝ) ^ 2 ∧
          m_req P.t P.ℓ ≤ m ∧ IsSubdiv S P R m ∧ IsEquitable S ∧
          S.t ≤ T_out ∧ S.ℓ ≤ L_out ∧
          ((badBipPairs S.vcol S.pcol (ε_p_req P.t P.ℓ S.ℓ)).card : ℝ) ≤ ε_S_req P.t P.ℓ * (S.t : ℝ) ^ 2 ∧
          irregTriadTriples H S (ε_S_req P.t P.ℓ) ≤ ε_S_req P.t P.ℓ * (n : ℝ) ^ 3 ∧
          energy2 S.vcol P.pcol - energy2 P.vcol P.pcol ≤ δ2 P.ℓ ∧
          energy3 H S - energy3 H P ≤ ζ1 := by
  intro k
  induction k with
  | zero =>
    intro t_max ℓ_max
    obtain ⟨T1, L1, N1, htT1, hℓL1, htN1, hinner⟩ :=
      inner_loop_uniform_l hReg3 ε_bad_P hεbad ε_p_P hεpP δ2 hδ2 m_req hm_req
        ε_S_req hεS_pos hεS_le ε_p_req hεp_pos hεp_union t_max ℓ_max
    refine ⟨T1, L1, N1, htT1, hℓL1, htN1, ?_⟩
    intro n hn H Q heqQ hQt hQℓ hbadQ he3Q
    obtain ⟨P, S, RP, R, m, hPℓ, heqP, hPt, hbadP, hm, hsub, heqS, hSt, hSℓ, hbadS, hirregS, hdiff2⟩ :=
      hinner n hn H Q heqQ hQt hQℓ hbadQ
    have hQt_le_P : Q.t ≤ P.t := refines_card_le RP heqQ (le_trans hQt (le_trans htN1 hn))
    have he3_mono : energy3 H Q ≤ energy3 H P := energy3_mono H RP
    have he3_S : energy3 H S ≤ 1 := energy3_le_one H S
    have he3_Q : 1 ≤ energy3 H Q := by simp at he3Q; linarith
    have hdiff3 : energy3 H S - energy3 H P ≤ ζ1 := by linarith
    exact ⟨P, S, R, m, hQt_le_P, heqP, hPt, by rw [hPℓ]; exact le_trans hQℓ hℓL1,
      hbadP, hm, hsub, heqS, hSt, hSℓ, hbadS, hirregS, hdiff2, hdiff3⟩
  | succ k ih =>
    intro t_max ℓ_max
    obtain ⟨T1, L1, N1, htT1, hℓL1, htN1, hinner⟩ :=
      inner_loop_uniform_l hReg3 ε_bad_P hεbad ε_p_P hεpP δ2 hδ2 m_req hm_req
        ε_S_req hεS_pos hεS_le ε_p_req hεp_pos hεp_union t_max ℓ_max
    obtain ⟨T2, L2, N2, hT1T2, hL1L2, hT1N2, hih⟩ := ih T1 L1
    refine ⟨max T1 T2, max L1 L2, max N1 N2,
      le_trans htT1 (le_max_left _ _), le_trans hℓL1 (le_max_left _ _),
      le_trans htN1 (le_max_left _ _), ?_⟩
    intro n hn H Q heqQ hQt hQℓ hbadQ he3Q
    have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨P, S, RP, R, m, hPℓ, heqP, hPt, hbadP, hm, hsub, heqS, hSt, hSℓ, hbadS, hirregS, hdiff2⟩ :=
      hinner n hn1 H Q heqQ hQt hQℓ hbadQ
    have hQt_le_P : Q.t ≤ P.t := refines_card_le RP heqQ (le_trans hQt (le_trans htN1 hn1))
    by_cases hgood : energy3 H S - energy3 H P ≤ ζ1
    · exact ⟨P, S, R, m, hQt_le_P, heqP, le_trans hPt (le_max_left _ _),
        le_trans (by rw [hPℓ]; exact le_trans hQℓ hℓL1) (le_max_left _ _),
        hbadP, hm, hsub, heqS, le_trans hSt (le_max_left _ _), le_trans hSℓ (le_max_left _ _),
        hbadS, hirregS, hdiff2, hgood⟩
    · push_neg at hgood
      have hbadS_next : ((badBipPairs S.vcol S.pcol (ε_p_P S.ℓ)).card : ℝ) ≤ ε_bad_P * (S.t : ℝ) ^ 2 := by
        have hsub_bad := badBipPairs_mono_eps S.vcol S.pcol (hεp_next P.t P.ℓ S.ℓ)
        have hcard : ((badBipPairs S.vcol S.pcol (ε_p_P S.ℓ)).card : ℝ) ≤
            ((badBipPairs S.vcol S.pcol (ε_p_req P.t P.ℓ S.ℓ)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub_bad)
        have hεle : ε_S_req P.t P.ℓ * (S.t : ℝ) ^ 2 ≤ ε_bad_P * (S.t : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (hεS_le P.t P.ℓ) (sq_nonneg _)
        exact le_trans (le_trans hcard hbadS) hεle
      have he3_S : 1 - energy3 H S ≤ (k : ℝ) * ζ1 := by
        have hmono := energy3_mono H RP
        push_cast at he3Q
        linarith
      obtain ⟨P', S', R', m', hSt_le_P', heqP', hP't, hP'ℓ, hbadP', hm', hsub', heqS', hS't, hS'ℓ,
        hbadS', hirregS', hdiff2', hdiff3'⟩ := hih n hn2 H S heqS hSt hSℓ hbadS_next he3_S
      have hQt_le_S : Q.t ≤ S.t := by
        have h1 : P.t ≤ S.t := by
          have hm1 : 1 ≤ m := le_trans (hm_req P.t P.ℓ) hm
          rw [hsub.1]
          exact Nat.le_mul_of_pos_right P.t hm1
        exact le_trans hQt_le_P h1
      exact ⟨P', S', R', m', le_trans hQt_le_S hSt_le_P', heqP', le_trans hP't (le_max_right _ _),
        le_trans hP'ℓ (le_max_right _ _), hbadP', hm', hsub', heqS',
        le_trans hS't (le_max_right _ _), le_trans hS'ℓ (le_max_right _ _),
        hbadS', hirregS', hdiff2', hdiff3'⟩

/- Section 4: Stage B - Weighted Finite-Product Averaging for Fine Pair Colors -/

private lemma prodWeight_marginal2 {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {w : ι → κ → ℝ} (hsum : ∀ e, ∑ b : κ, w e b = 1)
    {e1 e2 : ι} (h12 : e1 ≠ e2) (g : κ → κ → ℝ) :
    ∑ q : ι → κ, prodWeight w q * g (q e1) (q e2) =
      ∑ b1 : κ, ∑ b2 : κ, w e1 b1 * w e2 b2 * g b1 b2 := by
  have hind : ∀ (b1 b2 : κ),
      ∑ q : ι → κ, (if q e1 = b1 ∧ q e2 = b2 then prodWeight w q else 0) =
        w e1 b1 * w e2 b2 := by
    intro b1 b2
    let h : ι → κ → ℝ := fun e b =>
      if e = e1 then (if b = b1 then w e b else 0)
      else if e = e2 then (if b = b2 then w e b else 0)
      else w e b
    have hprod : ∀ q : ι → κ,
        (if q e1 = b1 ∧ q e2 = b2 then prodWeight w q else 0) = ∏ e : ι, h e (q e) := by
      intro q
      by_cases hq : q e1 = b1 ∧ q e2 = b2
      · rw [if_pos hq]
        unfold prodWeight
        refine Finset.prod_congr rfl fun e _ => ?_
        dsimp only [h]
        split_ifs with he1 he2 <;> simp_all
      · rw [if_neg hq]
        symm
        apply Finset.prod_eq_zero_iff.mpr
        by_cases h1 : q e1 = b1
        · have h2 : q e2 ≠ b2 := fun h2 => hq ⟨h1, h2⟩
          exact ⟨e2, Finset.mem_univ _, by simp [h, h12.symm, h2]⟩
        · exact ⟨e1, Finset.mem_univ _, by simp [h, h1]⟩
    simp_rw [hprod]
    rw [← Fintype.prod_sum h]
    have hfactor : ∀ e : ι, ∑ b : κ, h e b =
        if e = e1 then w e1 b1 else if e = e2 then w e2 b2 else 1 := by
      intro e
      dsimp only [h]
      by_cases he1 : e = e1
      · subst he1; simp
      · by_cases he2 : e = e2
        · subst he2; simp [he1]
        · simp [he1, he2, hsum e]
    simp_rw [hfactor]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e1)]
    simp only [↓reduceIte]
    have he2m : e2 ∈ Finset.univ.erase e1 := Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ he2m]
    simp only [h12.symm, ↓reduceIte]
    have hrest : ∏ e ∈ (Finset.univ.erase e1).erase e2,
        (if e = e1 then w e1 b1 else if e = e2 then w e2 b2 else 1) = 1 := by
      refine Finset.prod_eq_one fun e he => ?_
      have hne2 : e ≠ e2 := (Finset.mem_erase.mp he).1
      have hne1 : e ≠ e1 := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
      simp [hne1, hne2]
    rw [hrest, mul_one]
  have hsplit : ∀ q : ι → κ,
      prodWeight w q * g (q e1) (q e2) =
        ∑ b1 : κ, ∑ b2 : κ,
          (if q e1 = b1 ∧ q e2 = b2 then prodWeight w q else 0) * g b1 b2 := by
    intro q
    trans ∑ b1 : κ, ∑ b2 : κ,
        if q e1 = b1 then (if q e2 = b2 then prodWeight w q * g b1 b2 else 0) else 0
    · simp
    · refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
      by_cases h1 : q e1 = b1 <;> by_cases h2 : q e2 = b2 <;> simp [h1, h2]
  simp_rw [hsplit]
  calc ∑ q : ι → κ, ∑ b1 : κ, ∑ b2 : κ,
          (if q e1 = b1 ∧ q e2 = b2 then prodWeight w q else 0) * g b1 b2
      = ∑ b1 : κ, ∑ q : ι → κ, ∑ b2 : κ,
          (if q e1 = b1 ∧ q e2 = b2 then prodWeight w q else 0) * g b1 b2 := Finset.sum_comm
    _ = ∑ b1 : κ, ∑ b2 : κ, ∑ q : ι → κ,
          (if q e1 = b1 ∧ q e2 = b2 then prodWeight w q else 0) * g b1 b2 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b1 : κ, ∑ b2 : κ, w e1 b1 * w e2 b2 * g b1 b2 := by
        refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
        rw [← Finset.sum_mul, hind b1 b2]

private lemma uniform_avg2 {T m : ℕ} (hm : 0 < m) {a b : Fin T} (hab : a ≠ b)
    (g : Fin m → Fin m → ℝ) :
    (1 / (m : ℝ) ^ T) * ∑ x : Fin T → Fin m, g (x a) (x b) =
      (1 / (m : ℝ) ^ 2) * ∑ i : Fin m, ∑ j : Fin m, g i j := by
  let w : Fin T → Fin m → ℝ := fun _ _ => (1 : ℝ) / (m : ℝ)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  have hsum : ∀ e : Fin T, ∑ i : Fin m, w e i = 1 := fun _ => by
    simp [w, mul_inv_cancel₀ hm0]
  have hpw : ∀ x : Fin T → Fin m, prodWeight w x = 1 / (m : ℝ) ^ T := fun x => by
    unfold prodWeight
    simp [w, one_div, Finset.prod_const, inv_pow]
  have hm2 := prodWeight_marginal2 hsum hab g
  simp_rw [hpw, ← Finset.mul_sum] at hm2
  rw [hm2]
  simp only [w]
  calc ∑ i : Fin m, ∑ j : Fin m, (1 / (m : ℝ)) * (1 / (m : ℝ)) * g i j
      = ∑ i : Fin m, ∑ j : Fin m, (1 / (m : ℝ) ^ 2) * g i j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = (1 / (m : ℝ) ^ 2) * ∑ i : Fin m, ∑ j : Fin m, g i j := by
        simp only [← Finset.mul_sum]

private lemma uniform_avg3 {T m : ℕ} (hm : 0 < m) {a b c : Fin T}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (g : Fin m → Fin m → Fin m → ℝ) :
    (1 / (m : ℝ) ^ T) * ∑ x : Fin T → Fin m, g (x a) (x b) (x c) =
      (1 / (m : ℝ) ^ 3) * ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, g i j k := by
  let w : Fin T → Fin m → ℝ := fun _ _ => (1 : ℝ) / (m : ℝ)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  have hsum : ∀ e : Fin T, ∑ i : Fin m, w e i = 1 := fun _ => by
    simp [w, mul_inv_cancel₀ hm0]
  have hpw : ∀ x : Fin T → Fin m, prodWeight w x = 1 / (m : ℝ) ^ T := fun x => by
    unfold prodWeight
    simp [w, one_div, Finset.prod_const, inv_pow]
  have hm3 := prodWeight_marginal3 hsum hab hac hbc g
  simp_rw [hpw, ← Finset.mul_sum] at hm3
  rw [hm3]
  simp only [w]
  calc ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (1 / (m : ℝ)) * (1 / (m : ℝ)) * (1 / (m : ℝ)) * g i j k
      = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (1 / (m : ℝ) ^ 3) * g i j k := by
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
    _ = (1 / (m : ℝ) ^ 3) * ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, g i j k := by
        simp only [← Finset.mul_sum]

private abbrev OrdPair (t : ℕ) := { p : Fin t × Fin t // p.1 < p.2 }
private abbrev ChoiceIdx (t ℓ : ℕ) := OrdPair t × Option (Fin ℓ)

private def ordPair {t : ℕ} (u v : Fin t) (h : u ≠ v) : OrdPair t :=
  if hlt : u < v then ⟨(u, v), hlt⟩ else ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩

private lemma ordPair_symm {t : ℕ} (u v : Fin t) (h : u ≠ v) :
    ordPair u v h = ordPair v u h.symm := by
  unfold ordPair
  by_cases hlt : u < v
  · have hnot : ¬ (v < u) := not_lt.mpr (le_of_lt hlt)
    simp [hlt, hnot]
  · have hlt' : v < u := lt_of_le_of_ne (not_lt.mp hlt) h.symm
    simp [hlt, hlt']

private lemma ordPair_ne_of_ne {t : ℕ} {u v w : Fin t}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ordPair u v huv ≠ ordPair u w huw := by
  intro heq
  unfold ordPair at heq
  split_ifs at heq with h1 h2 h2 <;> simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq
  · exact hvw heq.2
  · exact huw heq.1
  · exact huw heq.2
  · exact hvw heq.1

private def pickColor {t ℓ L : ℕ} (hL : 0 < L)
    (q : ChoiceIdx t ℓ → Fin L) (u v : Fin t) (l : Option (Fin ℓ)) : Fin L :=
  if h : u ≠ v then q (ordPair u v h, l) else ⟨0, hL⟩

private lemma pickColor_symm {t ℓ L : ℕ} (hL : 0 < L)
    (q : ChoiceIdx t ℓ → Fin L) (u v : Fin t) (l : Option (Fin ℓ)) :
    pickColor hL q u v l = pickColor hL q v u l := by
  unfold pickColor
  by_cases h : u ≠ v
  · rw [dif_pos h, dif_pos h.symm, ordPair_symm u v h]
  · have h' : ¬ (v ≠ u) := fun hvu => h hvu.symm
    rw [dif_neg h, dif_neg h']

private def coordWeight {n : ℕ} {S P : Partition3 n} (R : Refines S P)
    (e : ChoiceIdx S.t P.ℓ) (β : Fin S.ℓ) : ℝ :=
  let u := e.1.val.1
  let v := e.1.val.2
  match e.2 with
  | none => bipDens (pairRel S β) (cluster S u) (cluster S v)
  | some α =>
    let D := bipDens (pairRel P α) (cluster S u) (cluster S v)
    if 0 < D then
      if R.pproj u v β = α then bipDens (pairRel S β) (cluster S u) (cluster S v) / D else 0
    else if β = ⟨0, S.hℓ⟩ then 1 else 0

private lemma coordWeight_nonneg {n : ℕ} {S P : Partition3 n} (R : Refines S P)
    (e : ChoiceIdx S.t P.ℓ) (β : Fin S.ℓ) : 0 ≤ coordWeight R e β := by
  rcases e with ⟨⟨⟨u, v⟩, _⟩, l⟩
  cases l with
  | none => exact bipDens_nonneg _ _ _
  | some α =>
    unfold coordWeight
    dsimp only
    split_ifs with hD hproj h0
    · exact div_nonneg (bipDens_nonneg _ _ _) (le_of_lt hD)
    · exact le_refl 0
    · exact zero_le_one
    · exact le_refl 0

private lemma coordWeight_sum_eq_one {n : ℕ} {S P : Partition3 n} (R : Refines S P)
    (heqS : IsEquitable S) (hn : S.t ≤ n) (e : ChoiceIdx S.t P.ℓ) :
    ∑ β : Fin S.ℓ, coordWeight R e β = 1 := by
  have hne : ∀ u : Fin S.t, (cluster S u).Nonempty := fun u => by
    have h1 : 1 ≤ n / S.t := (Nat.le_div_iff_mul_le S.ht).mpr (by simpa using hn)
    exact Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (le_trans h1 (heqS u).1))
  rcases e with ⟨⟨⟨u, v⟩, _⟩, l⟩
  cases l with
  | none =>
    exact sum_bipDens_colors S.pcol (cluster S u) (cluster S v) (hne u) (hne v)
  | some α =>
    unfold coordWeight
    dsimp only
    split_ifs with hD
    · rw [← Finset.sum_filter, ← Finset.sum_div]
      rw [← bipDens_refines_sum R u v α (Finset.Subset.refl _) (Finset.Subset.refl _)]
      exact div_self (ne_of_gt hD)
    · simp

private lemma coordWeight_ordPair_none {n : ℕ} {S P : Partition3 n} (R : Refines S P)
    {u v : Fin S.t} (huv : u ≠ v) (β : Fin S.ℓ) :
    coordWeight R (ordPair u v huv, none) β =
      bipDens (pairRel S β) (cluster S u) (cluster S v) := by
  unfold ordPair
  split_ifs with hlt
  · rfl
  · dsimp only [coordWeight]
    exact bipDens_symm (fun x y => by simp [pairRel, S.pcol_symm]) (cluster S v) (cluster S u)

private lemma coordWeight_ordPair_some {n : ℕ} {S P : Partition3 n} (R : Refines S P)
    {u v : Fin S.t} (huv : u ≠ v) (α : Fin P.ℓ) (β : Fin S.ℓ)
    (hD : 0 < bipDens (pairRel P α) (cluster S u) (cluster S v)) :
    coordWeight R (ordPair u v huv, some α) β =
      if R.pproj u v β = α then
        bipDens (pairRel S β) (cluster S u) (cluster S v) /
          bipDens (pairRel P α) (cluster S u) (cluster S v)
      else 0 := by
  have hDsym : bipDens (pairRel P α) (cluster S v) (cluster S u) =
      bipDens (pairRel P α) (cluster S u) (cluster S v) :=
    bipDens_symm (fun x y => by simp [pairRel, P.pcol_symm]) (cluster S v) (cluster S u)
  have hSsym : bipDens (pairRel S β) (cluster S v) (cluster S u) =
      bipDens (pairRel S β) (cluster S u) (cluster S v) :=
    bipDens_symm (fun x y => by simp [pairRel, S.pcol_symm]) (cluster S v) (cluster S u)
  unfold ordPair
  by_cases hlt : u < v
  · rw [dif_pos hlt]; dsimp only [coordWeight]; rw [if_pos hD]
  · rw [dif_neg hlt]; dsimp only [coordWeight]; rw [hDsym, if_pos hD, R.pproj_symm v u β, hSsym]

private lemma coordWeight_pos_pproj {n : ℕ} {S P : Partition3 n} (R : Refines S P)
    {u v : Fin S.t} (huv : u ≠ v) (α : Fin P.ℓ) (β : Fin S.ℓ)
    (hD : 0 < bipDens (pairRel P α) (cluster S u) (cluster S v))
    (hw : 0 < coordWeight R (ordPair u v huv, some α) β) :
    R.pproj u v β = α := by
  rw [coordWeight_ordPair_some R huv α β hD] at hw
  by_contra hne
  rw [if_neg hne] at hw
  exact lt_irrefl 0 hw

private def GoodPair {n : ℕ} {S P : Partition3 n} (R : Refines S P)
    (q : ChoiceIdx S.t P.ℓ → Fin S.ℓ) (dP_min dS_min ε_p : ℝ)
    (u v : Fin S.t) (α : Fin P.ℓ) : Prop :=
  R.vproj u ≠ R.vproj v ∧
  (u, v) ∉ badBipPairs S.vcol S.pcol ε_p ∧
  (v, u) ∉ badBipPairs S.vcol S.pcol ε_p ∧
  dP_min ≤ bipDens (pairRel P α) (cluster P (R.vproj u)) (cluster P (R.vproj v)) ∧
  bipDens (pairRel P α) (cluster P (R.vproj u)) (cluster P (R.vproj v)) ≤
    2 * bipDens (pairRel P α) (cluster S u) (cluster S v) ∧
  dS_min ≤ bipDens (pairRel S (pickColor S.hℓ q u v (some α))) (cluster S u) (cluster S v)

private lemma goodPair_symm {n : ℕ} {S P : Partition3 n} (R : Refines S P)
    (q : ChoiceIdx S.t P.ℓ → Fin S.ℓ) (dP_min dS_min ε_p : ℝ)
    (u v : Fin S.t) (α : Fin P.ℓ) :
    GoodPair R q dP_min dS_min ε_p u v α ↔ GoodPair R q dP_min dS_min ε_p v u α := by
  unfold GoodPair
  have hP1 : bipDens (pairRel P α) (cluster P (R.vproj u)) (cluster P (R.vproj v)) =
      bipDens (pairRel P α) (cluster P (R.vproj v)) (cluster P (R.vproj u)) :=
    bipDens_symm (fun x y => by simp [pairRel, P.pcol_symm]) _ _
  have hP2 : bipDens (pairRel P α) (cluster S u) (cluster S v) =
      bipDens (pairRel P α) (cluster S v) (cluster S u) :=
    bipDens_symm (fun x y => by simp [pairRel, P.pcol_symm]) _ _
  have hS : bipDens (pairRel S (pickColor S.hℓ q u v (some α))) (cluster S u) (cluster S v) =
      bipDens (pairRel S (pickColor S.hℓ q v u (some α))) (cluster S v) (cluster S u) := by
    rw [pickColor_symm]
    exact bipDens_symm (fun x y => by simp [pairRel, S.pcol_symm]) _ _
  rw [hP1, hP2, hS]
  tauto

private def subClOf {n : ℕ} {S P : Partition3 n} {R : Refines S P} {m : ℕ}
    (hsub : IsSubdiv S P R m) (a : Fin P.t) : Fin m ↪ Fin S.t :=
  let e := (Finset.equivFinOfCardEq (hsub.2 a)).symm
  ⟨fun i => (e i).val, fun i j hij => e.injective (Subtype.ext hij)⟩

private lemma subClOf_vproj {n : ℕ} {S P : Partition3 n} {R : Refines S P} {m : ℕ}
    (hsub : IsSubdiv S P R m) (a : Fin P.t) (i : Fin m) :
    R.vproj (subClOf hsub a i) = a := by
  have hmem := ((Finset.equivFinOfCardEq (hsub.2 a)).symm i).property
  exact (Finset.mem_filter.mp hmem).2

private lemma sum_subClOf_fiber {n : ℕ} {S P : Partition3 n} {R : Refines S P} {m : ℕ}
    (hsub : IsSubdiv S P R m) (a : Fin P.t) (f : Fin S.t → ℝ) :
    ∑ i : Fin m, f (subClOf hsub a i) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin S.t => R.vproj u = a), f u := by
  let e := (Finset.equivFinOfCardEq (hsub.2 a)).symm
  calc ∑ i : Fin m, f (subClOf hsub a i)
      = ∑ i : Fin m, f (e i).val := rfl
    _ = ∑ u : { u : Fin S.t // u ∈ Finset.univ.filter (fun u : Fin S.t => R.vproj u = a) }, f u.val :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ u ∈ Finset.univ.filter (fun u : Fin S.t => R.vproj u = a), f u :=
        Finset.sum_coe_sort _ _

private lemma sum_subClOf_univ {n : ℕ} {S P : Partition3 n} {R : Refines S P} {m : ℕ}
    (hsub : IsSubdiv S P R m) (f : Fin S.t → ℝ) :
    ∑ a : Fin P.t, ∑ i : Fin m, f (subClOf hsub a i) = ∑ u : Fin S.t, f u := by
  simp_rw [sum_subClOf_fiber hsub]
  exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := R.vproj) (fun _ _ => Finset.mem_univ _) f

private abbrev TriCountStmt : Prop :=
  ∀ {n : ℕ} (P12 P13 P23 : Fin n → Fin n → Bool) (U V W : Finset (Fin n)) (ε : ℝ),
    IsBipReg P12 U V ε → IsBipReg P13 U W ε → IsBipReg P23 V W ε → 0 ≤ ε →
    |triCount P12 P13 P23 U V W -
      bipDens P12 U V * bipDens P13 U W * bipDens P23 V W * U.card * V.card * W.card| ≤
      10 * ε * U.card * V.card * W.card

private def lossOf {n : ℕ} {S P : Partition3 n} {R : Refines S P} {m : ℕ}
    (hsub : IsSubdiv S P R m) (dP_min dS_min ε_p : ℝ)
    (q : ChoiceIdx S.t P.ℓ → Fin S.ℓ) (x : Fin P.t → Fin m) : ℝ :=
  (1 / (n : ℝ) ^ 2) *
    ∑ a : Fin P.t, ∑ b : Fin P.t, if a = b then 0 else
      ∑ α : Fin P.ℓ,
        if GoodPair R q dP_min dS_min ε_p (subClOf hsub a (x a)) (subClOf hsub b (x b)) α
        then 0 else bipSum (pairRel P α) (cluster P a) (cluster P b)

private def devOf {n : ℕ} {S P : Partition3 n} {R : Refines S P} {m : ℕ}
    (hsub : IsSubdiv S P R m) (H : Fin n → Fin n → Fin n → Bool)
    (dP_min dS_min ε_p ε_p_P : ℝ)
    (q : ChoiceIdx S.t P.ℓ → Fin S.ℓ) (x : Fin P.t → Fin m) : ℝ :=
  let badP := badBipPairs P.vcol P.pcol ε_p_P
  (1 / (n : ℝ) ^ 3) *
    ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
      if a = b ∨ a = c ∨ b = c ∨ (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP then 0
      else ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
        let ua := subClOf hsub a (x a)
        let ub := subClOf hsub b (x b)
        let uc := subClOf hsub c (x c)
        if GoodPair R q dP_min dS_min ε_p ua ub α1 ∧
           GoodPair R q dP_min dS_min ε_p ua uc α2 ∧
           GoodPair R q dP_min dS_min ε_p ub uc α3 then
          bipDens (pairRel P α1) (cluster P a) (cluster P b) *
          bipDens (pairRel P α2) (cluster P a) (cluster P c) *
          bipDens (pairRel P α3) (cluster P b) (cluster P c) *
          ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ) *
          |triDens H (pairRel S (pickColor S.hℓ q ua ub (some α1)))
             (pairRel S (pickColor S.hℓ q ua uc (some α2)))
             (pairRel S (pickColor S.hℓ q ub uc (some α3)))
             (cluster S ua) (cluster S ub) (cluster S uc) -
           triDens H (pairRel P α1) (pairRel P α2) (pairRel P α3)
             (cluster P a) (cluster P b) (cluster P c)|
        else 0

private def badFreePairs {n : ℕ} {S P : Partition3 n}
    (dS_min : ℝ) (q : ChoiceIdx S.t P.ℓ → Fin S.ℓ) : Finset (Fin S.t × Fin S.t) :=
  Finset.univ.filter (fun p : Fin S.t × Fin S.t =>
    p.1 ≠ p.2 ∧ bipDens (pairRel S (pickColor S.hℓ q p.1 p.2 none)) (cluster S p.1) (cluster S p.2) < dS_min)

private def badFineTriples {n : ℕ} {S P : Partition3 n} (R : Refines S P)
    (H : Fin n → Fin n → Fin n → Bool) (dP_min dS_min ε_p ε_S : ℝ)
    (q : ChoiceIdx S.t P.ℓ → Fin S.ℓ) : Finset (Fin S.t × Fin S.t × Fin S.t) :=
  let badS := badBipPairs S.vcol S.pcol ε_p
  Finset.univ.filter (fun t : Fin S.t × Fin S.t × Fin S.t =>
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    (t.1, t.2.1) ∉ badS ∧ (t.1, t.2.2) ∉ badS ∧ (t.2.1, t.2.2) ∉ badS ∧
    ∃ l1 l2 l3 : Option (Fin P.ℓ),
      (∀ α, l1 = some α → GoodPair R q dP_min dS_min ε_p t.1 t.2.1 α) ∧
      (∀ α, l2 = some α → GoodPair R q dP_min dS_min ε_p t.1 t.2.2 α) ∧
      (∀ α, l3 = some α → GoodPair R q dP_min dS_min ε_p t.2.1 t.2.2 α) ∧
      ¬ IsTriadReg H
        (pairRel S (pickColor S.hℓ q t.1 t.2.1 l1))
        (pairRel S (pickColor S.hℓ q t.1 t.2.2 l2))
        (pairRel S (pickColor S.hℓ q t.2.1 t.2.2 l3))
        (cluster S t.1) (cluster S t.2.1) (cluster S t.2.2) ε_S)

private lemma lossOf_nonneg {n : ℕ} {S P : Partition3 n} {R : Refines S P} {m : ℕ}
    (hsub : IsSubdiv S P R m) (dP_min dS_min ε_p : ℝ)
    (q : ChoiceIdx S.t P.ℓ → Fin S.ℓ) (x : Fin P.t → Fin m) :
    0 ≤ lossOf hsub dP_min dS_min ε_p q x := by
  unfold lossOf
  refine mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  split_ifs
  · exact le_refl 0
  · refine Finset.sum_nonneg fun α _ => ?_
    split_ifs
    · exact le_refl 0
    · exact bipSum_nonneg _ _ _

private lemma devOf_nonneg {n : ℕ} {S P : Partition3 n} {R : Refines S P} {m : ℕ}
    (hsub : IsSubdiv S P R m) (H : Fin n → Fin n → Fin n → Bool)
    (dP_min dS_min ε_p ε_p_P : ℝ)
    (q : ChoiceIdx S.t P.ℓ → Fin S.ℓ) (x : Fin P.t → Fin m) :
    0 ≤ devOf hsub H dP_min dS_min ε_p ε_p_P q x := by
  unfold devOf
  refine mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => ?_
  split_ifs
  · exact le_refl 0
  · refine Finset.sum_nonneg fun α1 _ => Finset.sum_nonneg fun α2 _ => Finset.sum_nonneg fun α3 _ => ?_
    dsimp only
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (bipDens_nonneg _ _ _) (bipDens_nonneg _ _ _)) (bipDens_nonneg _ _ _))
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (abs_nonneg _)
    · exact le_refl 0

set_option maxHeartbeats 800000 in
private lemma exp_F1_pt {n : ℕ} {S P : Partition3 n} {R : Refines S P} {m : ℕ}
    (hsub : IsSubdiv S P R m) (heqP : IsEquitable P) (heqS : IsEquitable S) (hS_le_n : S.t ≤ n)
    {dP_min dS_min ε_p : ℝ} (hdP : 0 < dP_min) (hdS : 0 < dS_min)
    (a b : Fin P.t) (hab : a ≠ b) (i j : Fin m) :
    let W := prodWeight (coordWeight R)
    let badS := badBipPairs S.vcol S.pcol ε_p
    let u := subClOf hsub a i
    let v := subClOf hsub b j
    ∑ q : ChoiceIdx S.t P.ℓ → Fin S.ℓ, W q *
      (∑ α : Fin P.ℓ, if GoodPair R q dP_min dS_min ε_p u v α
        then 0 else bipSum (pairRel P α) (cluster P a) (cluster P b)) ≤
    (if (u, v) ∈ badS ∨ (v, u) ∈ badS then ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) else 0) +
    (P.ℓ : ℝ) * dP_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) +
    (∑ α : Fin P.ℓ, 8 * (m : ℝ) ^ 2 * ((cluster S u).card : ℝ) * ((cluster S v).card : ℝ) *
      |bipDens (pairRel P α) (cluster S u) (cluster S v) -
       bipDens (pairRel P α) (cluster P a) (cluster P b)|) +
    2 * (P.ℓ : ℝ) * (S.ℓ : ℝ) * dS_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) := by
  intro W badS u v
  have hWsum : ∀ e : ChoiceIdx S.t P.ℓ, ∑ β : Fin S.ℓ, coordWeight R e β = 1 :=
    coordWeight_sum_eq_one R heqS hS_le_n
  have hWtotal : ∑ q : ChoiceIdx S.t P.ℓ → Fin S.ℓ, W q = 1 := prodWeight_sum_eq_one hWsum
  have hWnn : ∀ q, 0 ≤ W q := prodWeight_nonneg (coordWeight_nonneg R)
  have hvu_a : R.vproj u = a := subClOf_vproj hsub a i
  have hvu_b : R.vproj v = b := subClOf_vproj hsub b j
  have huv : u ≠ v := fun h => hab (by rw [← hvu_a, ← hvu_b, h])
  have hca : (0 : ℝ) ≤ ((cluster P a).card : ℝ) := Nat.cast_nonneg _
  have hcb : (0 : ℝ) ≤ ((cluster P b).card : ℝ) := Nat.cast_nonneg _
  have hcu : (0 : ℝ) ≤ ((cluster S u).card : ℝ) := Nat.cast_nonneg _
  have hcv : (0 : ℝ) ≤ ((cluster S v).card : ℝ) := Nat.cast_nonneg _
  have hPl : (0 : ℝ) ≤ (P.ℓ : ℝ) := Nat.cast_nonneg _
  have hSl : (0 : ℝ) ≤ (S.ℓ : ℝ) := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hcab : (0 : ℝ) ≤ ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) := mul_nonneg hca hcb
  have h8m2 : (0 : ℝ) ≤ 8 * (m : ℝ) ^ 2 * ((cluster S u).card : ℝ) * ((cluster S v).card : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hcu) hcv
  have hnn_dP : 0 ≤ dP_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) :=
    mul_nonneg (mul_nonneg (le_of_lt hdP) hca) hcb
  have hnn_dS1 : 0 ≤ 2 * dS_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hdS)) hca) hcb
  have hnn_dS : 0 ≤ 2 * (S.ℓ : ℝ) * dS_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hSl) (le_of_lt hdS)) hca) hcb
  by_cases hbad : (u, v) ∈ badS ∨ (v, u) ∈ badS
  · rw [if_pos hbad]
    have h1 : ∀ q, ∑ α : Fin P.ℓ, (if GoodPair R q dP_min dS_min ε_p u v α
        then 0 else bipSum (pairRel P α) (cluster P a) (cluster P b)) ≤
        ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) := fun q => by
      calc ∑ α : Fin P.ℓ, (if GoodPair R q dP_min dS_min ε_p u v α
              then 0 else bipSum (pairRel P α) (cluster P a) (cluster P b))
          ≤ ∑ α : Fin P.ℓ, bipSum (pairRel P α) (cluster P a) (cluster P b) :=
            Finset.sum_le_sum fun α _ => by split_ifs; exact bipSum_nonneg _ _ _; exact le_refl _
        _ = ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) :=
            sum_bipSum_colors P.pcol (cluster P a) (cluster P b)
    have h2 : ∑ q, W q * (∑ α : Fin P.ℓ, if GoodPair R q dP_min dS_min ε_p u v α
        then 0 else bipSum (pairRel P α) (cluster P a) (cluster P b)) ≤
        ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) := by
      calc _ ≤ ∑ q, W q * (((cluster P a).card : ℝ) * ((cluster P b).card : ℝ)) :=
            Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (h1 q) (hWnn q)
        _ = (∑ q, W q) * (((cluster P a).card : ℝ) * ((cluster P b).card : ℝ)) := (Finset.sum_mul ..).symm
        _ = ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) := by rw [hWtotal, one_mul]
    have hnn1 : 0 ≤ (P.ℓ : ℝ) * dP_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg hPl (le_of_lt hdP)) hca) hcb
    have hnn2 : 0 ≤ ∑ α : Fin P.ℓ, 8 * (m : ℝ) ^ 2 * ((cluster S u).card : ℝ) * ((cluster S v).card : ℝ) *
        |bipDens (pairRel P α) (cluster S u) (cluster S v) -
         bipDens (pairRel P α) (cluster P a) (cluster P b)| :=
      Finset.sum_nonneg fun _ _ => mul_nonneg h8m2 (abs_nonneg _)
    have hnn3 : 0 ≤ 2 * (P.ℓ : ℝ) * (S.ℓ : ℝ) * dS_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hPl) hSl) (le_of_lt hdS)) hca) hcb
    linarith
  · rw [if_neg hbad, zero_add]
    push_neg at hbad
    have hswap_α : ∑ q, W q * (∑ α : Fin P.ℓ, if GoodPair R q dP_min dS_min ε_p u v α
        then 0 else bipSum (pairRel P α) (cluster P a) (cluster P b)) =
      ∑ α : Fin P.ℓ, ∑ q, W q * (if GoodPair R q dP_min dS_min ε_p u v α
        then 0 else bipSum (pairRel P α) (cluster P a) (cluster P b)) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap_α]
    have hper_α : ∀ α : Fin P.ℓ,
        ∑ q, W q * (if GoodPair R q dP_min dS_min ε_p u v α
          then 0 else bipSum (pairRel P α) (cluster P a) (cluster P b)) ≤
        dP_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) +
        8 * (m : ℝ) ^ 2 * ((cluster S u).card : ℝ) * ((cluster S v).card : ℝ) *
          |bipDens (pairRel P α) (cluster S u) (cluster S v) -
           bipDens (pairRel P α) (cluster P a) (cluster P b)| +
        2 * (S.ℓ : ℝ) * dS_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) := by
      intro α
      have hnn_abs : 0 ≤ 8 * (m : ℝ) ^ 2 * ((cluster S u).card : ℝ) * ((cluster S v).card : ℝ) *
          |bipDens (pairRel P α) (cluster S u) (cluster S v) -
           bipDens (pairRel P α) (cluster P a) (cluster P b)| :=
        mul_nonneg h8m2 (abs_nonneg _)
      have hsum_eq : bipSum (pairRel P α) (cluster P a) (cluster P b) =
          bipDens (pairRel P α) (cluster P a) (cluster P b) *
            (((cluster P a).card : ℝ) * ((cluster P b).card : ℝ)) := by
        unfold bipDens
        by_cases hc : ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) = 0
        · rw [hc, mul_zero, bipSum_eq_zero_of_card_mul_zero _ _ _ hc]
        · exact (div_mul_cancel₀ _ hc).symm
      by_cases h1 : bipDens (pairRel P α) (cluster P a) (cluster P b) < dP_min
      · have hb : bipSum (pairRel P α) (cluster P a) (cluster P b) ≤
            dP_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) := by
          rw [hsum_eq, mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_of_lt h1) hcab
        have hq : ∑ q, W q * (if GoodPair R q dP_min dS_min ε_p u v α
            then 0 else bipSum (pairRel P α) (cluster P a) (cluster P b)) ≤
            bipSum (pairRel P α) (cluster P a) (cluster P b) := by
          calc _ ≤ ∑ q, W q * bipSum (pairRel P α) (cluster P a) (cluster P b) :=
                Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
                  (by split_ifs; exact bipSum_nonneg _ _ _; exact le_refl _) (hWnn q)
            _ = bipSum (pairRel P α) (cluster P a) (cluster P b) := by
                rw [← Finset.sum_mul, hWtotal, one_mul]
        linarith
      · push_neg at h1
        by_cases h2 : bipDens (pairRel P α) (cluster P a) (cluster P b) ≤
            2 * bipDens (pairRel P α) (cluster S u) (cluster S v)
        · have hDpos : 0 < bipDens (pairRel P α) (cluster S u) (cluster S v) := by linarith
          have hgood_iff : ∀ q, GoodPair R q dP_min dS_min ε_p u v α ↔
              dS_min ≤ bipDens (pairRel S (q (ordPair u v huv, some α))) (cluster S u) (cluster S v) := by
            intro q
            unfold GoodPair
            rw [hvu_a, hvu_b, pickColor, dif_pos huv]
            exact ⟨fun h => h.2.2.2.2.2, fun h => ⟨hab, hbad.1, hbad.2, h1, h2, h⟩⟩
          let g1 : Fin S.ℓ → ℝ := fun β =>
            if dS_min ≤ bipDens (pairRel S β) (cluster S u) (cluster S v)
            then 0 else bipSum (pairRel P α) (cluster P a) (cluster P b)
          have hrew_g : ∀ q, (if GoodPair R q dP_min dS_min ε_p u v α
              then 0 else bipSum (pairRel P α) (cluster P a) (cluster P b)) =
              g1 (q (ordPair u v huv, some α)) := fun q => by
            dsimp only [g1]; exact if_congr (hgood_iff q) rfl rfl
          simp_rw [hrew_g]
          have hm1 := prodWeight_marginal1 hWsum (ordPair u v huv, some α) g1
          change ∑ q, prodWeight (coordWeight R) q * g1 (q (ordPair u v huv, some α)) ≤ _
          rw [hm1]
          have hterm : ∀ β : Fin S.ℓ,
              coordWeight R (ordPair u v huv, some α) β * g1 β ≤
              2 * dS_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) := by
            intro β
            dsimp only [g1]
            rw [coordWeight_ordPair_some R huv α β hDpos]
            by_cases hds : dS_min ≤ bipDens (pairRel S β) (cluster S u) (cluster S v)
            · rw [if_pos hds, mul_zero]; exact hnn_dS1
            · rw [if_neg hds]
              push_neg at hds
              by_cases hpr : R.pproj u v β = α
              · rw [if_pos hpr, hsum_eq]
                have hdiv_le : bipDens (pairRel S β) (cluster S u) (cluster S v) /
                    bipDens (pairRel P α) (cluster S u) (cluster S v) *
                    bipDens (pairRel P α) (cluster P a) (cluster P b) ≤ 2 * dS_min := by
                  calc bipDens (pairRel S β) (cluster S u) (cluster S v) /
                          bipDens (pairRel P α) (cluster S u) (cluster S v) *
                          bipDens (pairRel P α) (cluster P a) (cluster P b)
                      ≤ bipDens (pairRel S β) (cluster S u) (cluster S v) /
                          bipDens (pairRel P α) (cluster S u) (cluster S v) *
                          (2 * bipDens (pairRel P α) (cluster S u) (cluster S v)) :=
                        mul_le_mul_of_nonneg_left h2 (div_nonneg (bipDens_nonneg _ _ _) (le_of_lt hDpos))
                    _ = 2 * bipDens (pairRel S β) (cluster S u) (cluster S v) := by
                        rw [mul_comm (2 : ℝ), ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hDpos), mul_comm]
                    _ ≤ 2 * dS_min := by linarith
                calc (bipDens (pairRel S β) (cluster S u) (cluster S v) /
                        bipDens (pairRel P α) (cluster S u) (cluster S v)) *
                      (bipDens (pairRel P α) (cluster P a) (cluster P b) *
                        (((cluster P a).card : ℝ) * ((cluster P b).card : ℝ)))
                    = (bipDens (pairRel S β) (cluster S u) (cluster S v) /
                        bipDens (pairRel P α) (cluster S u) (cluster S v) *
                        bipDens (pairRel P α) (cluster P a) (cluster P b)) *
                      (((cluster P a).card : ℝ) * ((cluster P b).card : ℝ)) := by ring
                  _ ≤ (2 * dS_min) * (((cluster P a).card : ℝ) * ((cluster P b).card : ℝ)) :=
                      mul_le_mul_of_nonneg_right hdiv_le hcab
                  _ = 2 * dS_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) := by ring
              · rw [if_neg hpr, zero_mul]; exact hnn_dS1
          have hsum_le : ∑ β : Fin S.ℓ, coordWeight R (ordPair u v huv, some α) β * g1 β ≤
              2 * (S.ℓ : ℝ) * dS_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) := by
            calc _ ≤ ∑ _β : Fin S.ℓ, (2 * dS_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ)) :=
                  Finset.sum_le_sum fun β _ => hterm β
              _ = (S.ℓ : ℝ) * (2 * dS_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ)) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              _ = 2 * (S.ℓ : ℝ) * dS_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) := by ring
          linarith
        · push_neg at h2
          have habs : bipDens (pairRel P α) (cluster P a) (cluster P b) ≤
              2 * |bipDens (pairRel P α) (cluster S u) (cluster S v) -
                   bipDens (pairRel P α) (cluster P a) (cluster P b)| := by
            have hsub_le : bipDens (pairRel P α) (cluster P a) (cluster P b) -
                bipDens (pairRel P α) (cluster S u) (cluster S v) ≤
                |bipDens (pairRel P α) (cluster S u) (cluster S v) -
                 bipDens (pairRel P α) (cluster P a) (cluster P b)| := by
              rw [abs_sub_comm]; exact le_abs_self _
            linarith
          have hra := equitable_subdiv_ratio heqP heqS hsub.1 hS_le_n a u
          have hrb := equitable_subdiv_ratio heqP heqS hsub.1 hS_le_n b v
          have hcard_mul : ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) ≤
              4 * (m : ℝ) ^ 2 * ((cluster S u).card : ℝ) * ((cluster S v).card : ℝ) := by
            have h1' := mul_le_mul hra hrb hcb (mul_nonneg (mul_nonneg (by norm_num) hm0) hcu)
            linarith
          have hbip_le : bipSum (pairRel P α) (cluster P a) (cluster P b) ≤
              8 * (m : ℝ) ^ 2 * ((cluster S u).card : ℝ) * ((cluster S v).card : ℝ) *
                |bipDens (pairRel P α) (cluster S u) (cluster S v) -
                 bipDens (pairRel P α) (cluster P a) (cluster P b)| := by
            rw [hsum_eq]
            have hmul := mul_le_mul habs hcard_mul hcab (mul_nonneg (by norm_num) (abs_nonneg _))
            linarith
          have hq : ∑ q, W q * (if GoodPair R q dP_min dS_min ε_p u v α
              then 0 else bipSum (pairRel P α) (cluster P a) (cluster P b)) ≤
              bipSum (pairRel P α) (cluster P a) (cluster P b) := by
            calc _ ≤ ∑ q, W q * bipSum (pairRel P α) (cluster P a) (cluster P b) :=
                  Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
                    (by split_ifs; exact bipSum_nonneg _ _ _; exact le_refl _) (hWnn q)
              _ = bipSum (pairRel P α) (cluster P a) (cluster P b) := by
                  rw [← Finset.sum_mul, hWtotal, one_mul]
          linarith
    calc ∑ α : Fin P.ℓ, ∑ q, W q * (if GoodPair R q dP_min dS_min ε_p u v α
            then 0 else bipSum (pairRel P α) (cluster P a) (cluster P b))
        ≤ ∑ α : Fin P.ℓ, (dP_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) +
            8 * (m : ℝ) ^ 2 * ((cluster S u).card : ℝ) * ((cluster S v).card : ℝ) *
              |bipDens (pairRel P α) (cluster S u) (cluster S v) -
               bipDens (pairRel P α) (cluster P a) (cluster P b)| +
            2 * (S.ℓ : ℝ) * dS_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ)) :=
          Finset.sum_le_sum fun α _ => hper_α α
      _ = (P.ℓ : ℝ) * dP_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) +
          (∑ α : Fin P.ℓ, 8 * (m : ℝ) ^ 2 * ((cluster S u).card : ℝ) * ((cluster S v).card : ℝ) *
            |bipDens (pairRel P α) (cluster S u) (cluster S v) -
             bipDens (pairRel P α) (cluster P a) (cluster P b)|) +
          2 * (P.ℓ : ℝ) * (S.ℓ : ℝ) * dS_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring

set_option maxHeartbeats 1600000 in
private lemma exp_F1_le {n : ℕ} {S P : Partition3 n} {R : Refines S P} {m : ℕ}
    (hsub : IsSubdiv S P R m) (hm : 0 < m)
    (heqP : IsEquitable P) (heqS : IsEquitable S) (hn : 2 * S.t ≤ n)
    {dP_min dS_min ε_p ε_S δ2 : ℝ} (hdP : 0 < dP_min) (hdS : 0 < dS_min)
    (hbadS : ((badBipPairs S.vcol S.pcol ε_p).card : ℝ) ≤ ε_S * (S.t : ℝ) ^ 2)
    (he2 : energy2 S.vcol P.pcol - energy2 P.vcol P.pcol ≤ δ2) :
    let W := prodWeight (coordWeight R)
    ∑ q : ChoiceIdx S.t P.ℓ → Fin S.ℓ,
      W q * ((1 / (m : ℝ) ^ P.t) * ∑ x : Fin P.t → Fin m, lossOf hsub dP_min dS_min ε_p q x) ≤
      32 * ε_S + (P.ℓ : ℝ) * dP_min + 8 * Real.sqrt ((P.ℓ : ℝ) * δ2) +
        2 * (P.ℓ : ℝ) * (S.ℓ : ℝ) * dS_min := by
  intro W
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le (by have := S.ht; omega) hn
    exact Nat.cast_pos.mpr this
  have hS_le_n : S.t ≤ n := by omega
  have hWsum : ∀ e : ChoiceIdx S.t P.ℓ, ∑ β : Fin S.ℓ, coordWeight R e β = 1 :=
    coordWeight_sum_eq_one R heqS hS_le_n
  have hWtotal : ∑ q : ChoiceIdx S.t P.ℓ → Fin S.ℓ, W q = 1 :=
    prodWeight_sum_eq_one hWsum
  have hWnn : ∀ q, 0 ≤ W q := prodWeight_nonneg (coordWeight_nonneg R)
  -- Step 1: swap sums and collapse x-average to (i, j) ∈ Fin m × Fin m
  have hrew_x : ∀ q,
      (1 / (m : ℝ) ^ P.t) * ∑ x : Fin P.t → Fin m, lossOf hsub dP_min dS_min ε_p q x =
      (1 / (n : ℝ) ^ 2) * (1 / (m : ℝ) ^ 2) *
        ∑ a : Fin P.t, ∑ b : Fin P.t, if a = b then 0 else
          ∑ i : Fin m, ∑ j : Fin m, ∑ α : Fin P.ℓ,
            if GoodPair R q dP_min dS_min ε_p (subClOf hsub a i) (subClOf hsub b j) α
            then 0 else bipSum (pairRel P α) (cluster P a) (cluster P b) := by
    intro q
    unfold lossOf
    rw [← Finset.mul_sum]
    have hswap : ∑ x : Fin P.t → Fin m, ∑ a : Fin P.t, ∑ b : Fin P.t,
        (if a = b then (0 : ℝ) else ∑ α : Fin P.ℓ,
          if GoodPair R q dP_min dS_min ε_p (subClOf hsub a (x a)) (subClOf hsub b (x b)) α
          then 0 else bipSum (pairRel P α) (cluster P a) (cluster P b)) =
      ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ x : Fin P.t → Fin m,
        (if a = b then (0 : ℝ) else ∑ α : Fin P.ℓ,
          if GoodPair R q dP_min dS_min ε_p (subClOf hsub a (x a)) (subClOf hsub b (x b)) α
          then 0 else bipSum (pairRel P α) (cluster P a) (cluster P b)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap, ← mul_assoc, mul_comm (1 / (m : ℝ) ^ P.t) (1 / (n : ℝ) ^ 2),
      mul_assoc, mul_assoc (1 / (n : ℝ) ^ 2)]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, ↓reduceIte]
      exact uniform_avg2 hm hab (fun i j => ∑ α : Fin P.ℓ,
        if GoodPair R q dP_min dS_min ε_p (subClOf hsub a i) (subClOf hsub b j) α
        then 0 else bipSum (pairRel P α) (cluster P a) (cluster P b))
  simp_rw [hrew_x]
  -- Swap q-expectation inside the sum over (a, b, i, j)
  have hswap_q :
      ∑ q : ChoiceIdx S.t P.ℓ → Fin S.ℓ,
        W q * ((1 / (n : ℝ) ^ 2) * (1 / (m : ℝ) ^ 2) *
          ∑ a : Fin P.t, ∑ b : Fin P.t, if a = b then 0 else
            ∑ i : Fin m, ∑ j : Fin m, ∑ α : Fin P.ℓ,
              if GoodPair R q dP_min dS_min ε_p (subClOf hsub a i) (subClOf hsub b j) α
              then 0 else bipSum (pairRel P α) (cluster P a) (cluster P b)) =
      (1 / (n : ℝ) ^ 2) * (1 / (m : ℝ) ^ 2) *
        ∑ a : Fin P.t, ∑ b : Fin P.t, if a = b then 0 else
          ∑ i : Fin m, ∑ j : Fin m,
            ∑ q : ChoiceIdx S.t P.ℓ → Fin S.ℓ, W q *
              ∑ α : Fin P.ℓ,
                if GoodPair R q dP_min dS_min ε_p (subClOf hsub a i) (subClOf hsub b j) α
                then 0 else bipSum (pairRel P α) (cluster P a) (cluster P b) := by
    have h1 : ∀ q, W q * ((1 / (n : ℝ) ^ 2) * (1 / (m : ℝ) ^ 2) *
        ∑ a : Fin P.t, ∑ b : Fin P.t, if a = b then 0 else
          ∑ i : Fin m, ∑ j : Fin m, ∑ α : Fin P.ℓ,
            if GoodPair R q dP_min dS_min ε_p (subClOf hsub a i) (subClOf hsub b j) α
            then 0 else bipSum (pairRel P α) (cluster P a) (cluster P b)) =
        (1 / (n : ℝ) ^ 2) * (1 / (m : ℝ) ^ 2) *
          ∑ a : Fin P.t, ∑ b : Fin P.t, if a = b then 0 else
            ∑ i : Fin m, ∑ j : Fin m, W q *
              ∑ α : Fin P.ℓ,
                if GoodPair R q dP_min dS_min ε_p (subClOf hsub a i) (subClOf hsub b j) α
                then 0 else bipSum (pairRel P α) (cluster P a) (cluster P b) := by
      intro q
      rw [← mul_assoc, mul_comm (W q), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · simp
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
    simp_rw [h1]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, ↓reduceIte]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hswap_q]
  -- Pointwise bound for each (a ≠ b, i, j)
  let badS := badBipPairs S.vcol S.pcol ε_p
  have hpt : ∀ (a b : Fin P.t), a ≠ b → ∀ (i j : Fin m),
      let u := subClOf hsub a i
      let v := subClOf hsub b j
      ∑ q : ChoiceIdx S.t P.ℓ → Fin S.ℓ, W q *
        (∑ α : Fin P.ℓ, if GoodPair R q dP_min dS_min ε_p u v α
          then 0 else bipSum (pairRel P α) (cluster P a) (cluster P b)) ≤
      (if (u, v) ∈ badS ∨ (v, u) ∈ badS then ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) else 0) +
      (P.ℓ : ℝ) * dP_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) +
      (∑ α : Fin P.ℓ, 8 * (m : ℝ) ^ 2 * ((cluster S u).card : ℝ) * ((cluster S v).card : ℝ) *
        |bipDens (pairRel P α) (cluster S u) (cluster S v) -
         bipDens (pairRel P α) (cluster P a) (cluster P b)|) +
      2 * (P.ℓ : ℝ) * (S.ℓ : ℝ) * dS_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) :=
    fun a b hab i j => exp_F1_pt hsub heqP heqS hS_le_n hdP hdS a b hab i j
  -- Now sum hpt over all a, b, i, j (dropping a ≠ b restriction by nonnegativity)
  have hterm1 : (1 / (n : ℝ) ^ 2) * (1 / (m : ℝ) ^ 2) *
      ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ i : Fin m, ∑ j : Fin m,
        (if (subClOf hsub a i, subClOf hsub b j) ∈ badS ∨
            (subClOf hsub b j, subClOf hsub a i) ∈ badS
         then ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) else 0) ≤ 32 * ε_S := by
    have hcard_bnd : ∀ (a b : Fin P.t) (i j : Fin m),
        ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) ≤
          16 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 / (S.t : ℝ) ^ 2 := by
      intro a b i j
      have hra := equitable_subdiv_ratio heqP heqS hsub.1 hS_le_n a (subClOf hsub a i)
      have hrb := equitable_subdiv_ratio heqP heqS hsub.1 hS_le_n b (subClOf hsub b j)
      have hSu := (equitable_cluster_bounds heqS hn (subClOf hsub a i)).2
      have hSv := (equitable_cluster_bounds heqS hn (subClOf hsub b j)).2
      have ha' : ((cluster P a).card : ℝ) ≤ 4 * (m : ℝ) * (n : ℝ) / (S.t : ℝ) := by
        calc ((cluster P a).card : ℝ) ≤ 2 * (m : ℝ) * ((cluster S (subClOf hsub a i)).card : ℝ) := hra
          _ ≤ 2 * (m : ℝ) * (2 * (n : ℝ) / (S.t : ℝ)) := mul_le_mul_of_nonneg_left hSu (by positivity)
          _ = 4 * (m : ℝ) * (n : ℝ) / (S.t : ℝ) := by ring
      have hb' : ((cluster P b).card : ℝ) ≤ 4 * (m : ℝ) * (n : ℝ) / (S.t : ℝ) := by
        calc ((cluster P b).card : ℝ) ≤ 2 * (m : ℝ) * ((cluster S (subClOf hsub b j)).card : ℝ) := hrb
          _ ≤ 2 * (m : ℝ) * (2 * (n : ℝ) / (S.t : ℝ)) := mul_le_mul_of_nonneg_left hSv (by positivity)
          _ = 4 * (m : ℝ) * (n : ℝ) / (S.t : ℝ) := by ring
      have hmul := mul_le_mul ha' hb' (Nat.cast_nonneg _) (by positivity)
      calc ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ)
          ≤ (4 * (m : ℝ) * (n : ℝ) / (S.t : ℝ)) * (4 * (m : ℝ) * (n : ℝ) / (S.t : ℝ)) := hmul
        _ = 16 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 / (S.t : ℝ) ^ 2 := by ring
    have hsum_le :
        ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ i : Fin m, ∑ j : Fin m,
          (if (subClOf hsub a i, subClOf hsub b j) ∈ badS ∨
              (subClOf hsub b j, subClOf hsub a i) ∈ badS
           then ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) else 0) ≤
        (16 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 / (S.t : ℝ) ^ 2) *
          ∑ u : Fin S.t, ∑ v : Fin S.t,
            ((if (u, v) ∈ badS then (1 : ℝ) else 0) + (if (v, u) ∈ badS then (1 : ℝ) else 0)) := by
      have h1 : ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ i : Fin m, ∑ j : Fin m,
            (if (subClOf hsub a i, subClOf hsub b j) ∈ badS ∨
                (subClOf hsub b j, subClOf hsub a i) ∈ badS
             then ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) else 0) ≤
          ∑ a : Fin P.t, ∑ i : Fin m, ∑ b : Fin P.t, ∑ j : Fin m,
            (16 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 / (S.t : ℝ) ^ 2) *
              ((if (subClOf hsub a i, subClOf hsub b j) ∈ badS then (1 : ℝ) else 0) +
               (if (subClOf hsub b j, subClOf hsub a i) ∈ badS then (1 : ℝ) else 0)) := by
        have hcomm : ∀ a : Fin P.t,
            ∑ b : Fin P.t, ∑ i : Fin m, ∑ j : Fin m,
              (if (subClOf hsub a i, subClOf hsub b j) ∈ badS ∨
                  (subClOf hsub b j, subClOf hsub a i) ∈ badS
               then ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) else 0) =
            ∑ i : Fin m, ∑ b : Fin P.t, ∑ j : Fin m,
              (if (subClOf hsub a i, subClOf hsub b j) ∈ badS ∨
                  (subClOf hsub b j, subClOf hsub a i) ∈ badS
               then ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) else 0) :=
          fun _ => Finset.sum_comm
        simp_rw [hcomm]
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun j _ => ?_
        by_cases h1 : (subClOf hsub a i, subClOf hsub b j) ∈ badS <;>
          by_cases h2 : (subClOf hsub b j, subClOf hsub a i) ∈ badS <;>
          simp only [h1, h2, or_true, true_or, or_self, ↓reduceIte]
        · linarith [hcard_bnd a b i j, show (0 : ℝ) ≤ 16 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 / (S.t : ℝ) ^ 2 by positivity]
        · linarith [hcard_bnd a b i j]
        · linarith [hcard_bnd a b i j]
        · simp
      refine le_trans h1 (le_of_eq ?_)
      simp_rw [← Finset.mul_sum]
      congr 1
      rw [sum_subClOf_univ hsub (fun u => ∑ b : Fin P.t, ∑ j : Fin m,
        ((if (u, subClOf hsub b j) ∈ badS then (1 : ℝ) else 0) +
         (if (subClOf hsub b j, u) ∈ badS then (1 : ℝ) else 0)))]
      refine Finset.sum_congr rfl fun u _ => sum_subClOf_univ hsub (fun v =>
        ((if (u, v) ∈ badS then (1 : ℝ) else 0) + (if (v, u) ∈ badS then (1 : ℝ) else 0)))
    have hbad_sum : ∑ u : Fin S.t, ∑ v : Fin S.t,
        ((if (u, v) ∈ badS then (1 : ℝ) else 0) + (if (v, u) ∈ badS then (1 : ℝ) else 0)) =
        2 * (badS.card : ℝ) := by
      simp_rw [Finset.sum_add_distrib]
      have h1 : (∑ u : Fin S.t, ∑ v : Fin S.t, if (u, v) ∈ badS then (1 : ℝ) else 0) = (badS.card : ℝ) := by
        rw [← Fintype.sum_prod_type (f := fun p : Fin S.t × Fin S.t => if p ∈ badS then (1 : ℝ) else 0),
          Finset.sum_ite_mem, Finset.univ_inter]
        simp
      have h2 : (∑ u : Fin S.t, ∑ v : Fin S.t, if (v, u) ∈ badS then (1 : ℝ) else 0) = (badS.card : ℝ) := by
        rw [Finset.sum_comm, h1]
      rw [h1, h2]; ring
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hSt_pos : (0 : ℝ) < (S.t : ℝ) := Nat.cast_pos.mpr S.ht
    calc (1 / (n : ℝ) ^ 2) * (1 / (m : ℝ) ^ 2) * _
        ≤ (1 / (n : ℝ) ^ 2) * (1 / (m : ℝ) ^ 2) *
            ((16 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 / (S.t : ℝ) ^ 2) * (2 * (badS.card : ℝ))) := by
          rw [← hbad_sum]
          exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 32 * (badS.card : ℝ) / (S.t : ℝ) ^ 2 := by
          field_simp [ne_of_gt hn_pos, ne_of_gt hm_pos, ne_of_gt hSt_pos] <;> ring
      _ ≤ 32 * (ε_S * (S.t : ℝ) ^ 2) / (S.t : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbadS (by norm_num)) (sq_nonneg _)
      _ = 32 * ε_S := by field_simp [ne_of_gt hSt_pos]
  have hsum_cardP : ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ _i : Fin m, ∑ _j : Fin m,
      ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) = (m : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ∑ a : Fin P.t, ∑ b : Fin P.t, (m : ℝ) * ((m : ℝ) * (((cluster P a).card : ℝ) * ((cluster P b).card : ℝ)))
        = (m : ℝ) ^ 2 * ((∑ a : Fin P.t, ((cluster P a).card : ℝ)) *
            (∑ b : Fin P.t, ((cluster P b).card : ℝ))) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = (m : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
          rw [show ∑ a : Fin P.t, ((cluster P a).card : ℝ) = (n : ℝ) from sum_vCluster_card_real P.vcol]
          ring
  have hterm3 : (1 / (n : ℝ) ^ 2) * (1 / (m : ℝ) ^ 2) *
      ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ i : Fin m, ∑ j : Fin m,
        ∑ α : Fin P.ℓ, 8 * (m : ℝ) ^ 2 * ((cluster S (subClOf hsub a i)).card : ℝ) *
          ((cluster S (subClOf hsub b j)).card : ℝ) *
          |bipDens (pairRel P α) (cluster S (subClOf hsub a i)) (cluster S (subClOf hsub b j)) -
           bipDens (pairRel P α) (cluster P a) (cluster P b)| ≤
      8 * Real.sqrt ((P.ℓ : ℝ) * δ2) := by
    have hreidx :
        ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ i : Fin m, ∑ j : Fin m,
          ∑ α : Fin P.ℓ, 8 * (m : ℝ) ^ 2 * ((cluster S (subClOf hsub a i)).card : ℝ) *
            ((cluster S (subClOf hsub b j)).card : ℝ) *
            |bipDens (pairRel P α) (cluster S (subClOf hsub a i)) (cluster S (subClOf hsub b j)) -
             bipDens (pairRel P α) (cluster P a) (cluster P b)| =
        8 * (m : ℝ) ^ 2 *
          ∑ p : Fin S.t × Fin S.t × Fin P.ℓ,
            (((cluster S p.1).card : ℝ) * ((cluster S p.2.1).card : ℝ)) *
            |bipDens (pairRel P p.2.2) (cluster S p.1) (cluster S p.2.1) -
             bipDens (pairRel P p.2.2) (cluster P (R.vproj p.1)) (cluster P (R.vproj p.2.1))| := by
      have h1 : ∀ a : Fin P.t,
          ∑ b : Fin P.t, ∑ i : Fin m, ∑ j : Fin m,
            ∑ α : Fin P.ℓ, 8 * (m : ℝ) ^ 2 * ((cluster S (subClOf hsub a i)).card : ℝ) *
              ((cluster S (subClOf hsub b j)).card : ℝ) *
              |bipDens (pairRel P α) (cluster S (subClOf hsub a i)) (cluster S (subClOf hsub b j)) -
               bipDens (pairRel P α) (cluster P a) (cluster P b)| =
          ∑ i : Fin m, ∑ b : Fin P.t, ∑ j : Fin m,
            ∑ α : Fin P.ℓ, 8 * (m : ℝ) ^ 2 * ((cluster S (subClOf hsub a i)).card : ℝ) *
              ((cluster S (subClOf hsub b j)).card : ℝ) *
              |bipDens (pairRel P α) (cluster S (subClOf hsub a i)) (cluster S (subClOf hsub b j)) -
               bipDens (pairRel P α) (cluster P (R.vproj (subClOf hsub a i)))
                 (cluster P (R.vproj (subClOf hsub b j)))| := by
        intro a
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun α _ => ?_
        rw [subClOf_vproj hsub a i, subClOf_vproj hsub b j]
      simp_rw [h1]
      rw [sum_subClOf_univ hsub (fun u => ∑ b : Fin P.t, ∑ j : Fin m, ∑ α : Fin P.ℓ,
        8 * (m : ℝ) ^ 2 * ((cluster S u).card : ℝ) * ((cluster S (subClOf hsub b j)).card : ℝ) *
          |bipDens (pairRel P α) (cluster S u) (cluster S (subClOf hsub b j)) -
           bipDens (pairRel P α) (cluster P (R.vproj u)) (cluster P (R.vproj (subClOf hsub b j)))|)]
      have h2 : ∀ u : Fin S.t,
          ∑ b : Fin P.t, ∑ j : Fin m, ∑ α : Fin P.ℓ,
            8 * (m : ℝ) ^ 2 * ((cluster S u).card : ℝ) * ((cluster S (subClOf hsub b j)).card : ℝ) *
              |bipDens (pairRel P α) (cluster S u) (cluster S (subClOf hsub b j)) -
               bipDens (pairRel P α) (cluster P (R.vproj u)) (cluster P (R.vproj (subClOf hsub b j)))| =
          ∑ v : Fin S.t, ∑ α : Fin P.ℓ,
            8 * (m : ℝ) ^ 2 * ((cluster S u).card : ℝ) * ((cluster S v).card : ℝ) *
              |bipDens (pairRel P α) (cluster S u) (cluster S v) -
               bipDens (pairRel P α) (cluster P (R.vproj u)) (cluster P (R.vproj v))| :=
        fun u => sum_subClOf_univ hsub (fun v => ∑ α : Fin P.ℓ,
          8 * (m : ℝ) ^ 2 * ((cluster S u).card : ℝ) * ((cluster S v).card : ℝ) *
            |bipDens (pairRel P α) (cluster S u) (cluster S v) -
             bipDens (pairRel P α) (cluster P (R.vproj u)) (cluster P (R.vproj v))|)
      simp_rw [h2, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun α _ => by ring
    rw [hreidx]
    have hcs := weighted_l1_le_sqrt (Finset.univ : Finset (Fin S.t × Fin S.t × Fin P.ℓ))
      (fun p => ((cluster S p.1).card : ℝ) * ((cluster S p.2.1).card : ℝ))
      (fun p => bipDens (pairRel P p.2.2) (cluster S p.1) (cluster S p.2.1) -
        bipDens (pairRel P p.2.2) (cluster P (R.vproj p.1)) (cluster P (R.vproj p.2.1)))
      (fun _ _ => by positivity)
    have hW_eval : ∑ p : Fin S.t × Fin S.t × Fin P.ℓ,
        ((cluster S p.1).card : ℝ) * ((cluster S p.2.1).card : ℝ) = (P.ℓ : ℝ) * (n : ℝ) ^ 2 := by
      simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc ∑ u : Fin S.t, ∑ v : Fin S.t, (P.ℓ : ℝ) * (((cluster S u).card : ℝ) * ((cluster S v).card : ℝ))
          = (P.ℓ : ℝ) * ((∑ u : Fin S.t, ((cluster S u).card : ℝ)) *
              (∑ v : Fin S.t, ((cluster S v).card : ℝ))) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = (P.ℓ : ℝ) * (n : ℝ) ^ 2 := by
            rw [show ∑ u : Fin S.t, ((cluster S u).card : ℝ) = (n : ℝ) from sum_vCluster_card_real S.vcol]
            ring
    have hvar : ∑ p : Fin S.t × Fin S.t × Fin P.ℓ,
        ((cluster S p.1).card : ℝ) * ((cluster S p.2.1).card : ℝ) *
        (bipDens (pairRel P p.2.2) (cluster S p.1) (cluster S p.2.1) -
         bipDens (pairRel P p.2.2) (cluster P (R.vproj p.1)) (cluster P (R.vproj p.2.1))) ^ 2 =
        (n : ℝ) ^ 2 * (energy2 S.vcol P.pcol - energy2 P.vcol P.pcol) := by
      have hv := energy2_sub_eq_variance P.vcol S.vcol R.vproj R.vproj_eq P.pcol
      rw [hv, mul_div_cancel₀ _ (ne_of_gt (sq_pos_of_pos hn_pos))]
      simp only [Fintype.sum_prod_type, cluster]
      rfl
    rw [hW_eval, hvar] at hcs
    have hcs' : Real.sqrt ((P.ℓ : ℝ) * (n : ℝ) ^ 2) *
        Real.sqrt ((n : ℝ) ^ 2 * (energy2 S.vcol P.pcol - energy2 P.vcol P.pcol)) ≤
        (n : ℝ) ^ 2 * Real.sqrt ((P.ℓ : ℝ) * δ2) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (le_of_lt hn_pos),
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hn_pos)]
      have hsq : Real.sqrt (P.ℓ : ℝ) * Real.sqrt (energy2 S.vcol P.pcol - energy2 P.vcol P.pcol) ≤
          Real.sqrt ((P.ℓ : ℝ) * δ2) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left he2 (Nat.cast_nonneg _))
      have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (n : ℝ))
      calc Real.sqrt (P.ℓ : ℝ) * (n : ℝ) * ((n : ℝ) * Real.sqrt (energy2 S.vcol P.pcol - energy2 P.vcol P.pcol))
          = (n : ℝ) ^ 2 * (Real.sqrt (P.ℓ : ℝ) * Real.sqrt (energy2 S.vcol P.pcol - energy2 P.vcol P.pcol)) := by ring
        _ ≤ (n : ℝ) ^ 2 * Real.sqrt ((P.ℓ : ℝ) * δ2) := hmul
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    calc (1 / (n : ℝ) ^ 2) * (1 / (m : ℝ) ^ 2) * (8 * (m : ℝ) ^ 2 * _)
        ≤ (1 / (n : ℝ) ^ 2) * (1 / (m : ℝ) ^ 2) * (8 * (m : ℝ) ^ 2 * ((n : ℝ) ^ 2 * Real.sqrt ((P.ℓ : ℝ) * δ2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_trans hcs hcs') (by positivity)) (by positivity)
      _ = 8 * Real.sqrt ((P.ℓ : ℝ) * δ2) := by
          field_simp [ne_of_gt hn_pos, ne_of_gt hm_pos]
  -- Combine all 4 terms
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmain_sum :
      ∑ a : Fin P.t, ∑ b : Fin P.t, (if a = b then (0 : ℝ) else
        ∑ i : Fin m, ∑ j : Fin m, ∑ q, W q * ∑ α : Fin P.ℓ,
          if GoodPair R q dP_min dS_min ε_p (subClOf hsub a i) (subClOf hsub b j) α
          then 0 else bipSum (pairRel P α) (cluster P a) (cluster P b)) ≤
      ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ i : Fin m, ∑ j : Fin m,
        ((if (subClOf hsub a i, subClOf hsub b j) ∈ badS ∨
             (subClOf hsub b j, subClOf hsub a i) ∈ badS
          then ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) else 0) +
         (P.ℓ : ℝ) * dP_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) +
         (∑ α : Fin P.ℓ, 8 * (m : ℝ) ^ 2 * ((cluster S (subClOf hsub a i)).card : ℝ) *
           ((cluster S (subClOf hsub b j)).card : ℝ) *
           |bipDens (pairRel P α) (cluster S (subClOf hsub a i)) (cluster S (subClOf hsub b j)) -
            bipDens (pairRel P α) (cluster P a) (cluster P b)|) +
         2 * (P.ℓ : ℝ) * (S.ℓ : ℝ) * dS_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ)) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    by_cases hab : a = b
    · rw [if_pos hab]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        add_nonneg (add_nonneg (add_nonneg (by split_ifs <;> positivity) (by positivity))
          (Finset.sum_nonneg fun _ _ => by positivity)) (by positivity)
    · rw [if_neg hab]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt a b hab i j
  calc (1 / (n : ℝ) ^ 2) * (1 / (m : ℝ) ^ 2) * _
      ≤ (1 / (n : ℝ) ^ 2) * (1 / (m : ℝ) ^ 2) * _ :=
        mul_le_mul_of_nonneg_left hmain_sum (by positivity)
    _ = ((1 / (n : ℝ) ^ 2) * (1 / (m : ℝ) ^ 2) *
          ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ i : Fin m, ∑ j : Fin m,
            if (subClOf hsub a i, subClOf hsub b j) ∈ badS ∨
               (subClOf hsub b j, subClOf hsub a i) ∈ badS
            then ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) else 0) +
        (P.ℓ : ℝ) * dP_min +
        ((1 / (n : ℝ) ^ 2) * (1 / (m : ℝ) ^ 2) *
          ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ i : Fin m, ∑ j : Fin m,
            ∑ α : Fin P.ℓ, 8 * (m : ℝ) ^ 2 * ((cluster S (subClOf hsub a i)).card : ℝ) *
              ((cluster S (subClOf hsub b j)).card : ℝ) *
              |bipDens (pairRel P α) (cluster S (subClOf hsub a i)) (cluster S (subClOf hsub b j)) -
               bipDens (pairRel P α) (cluster P a) (cluster P b)|) +
        2 * (P.ℓ : ℝ) * (S.ℓ : ℝ) * dS_min := by
          simp only [Finset.sum_add_distrib, mul_add]
          have h2eq : (1 / (n : ℝ) ^ 2) * (1 / (m : ℝ) ^ 2) *
              ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ _i : Fin m, ∑ _j : Fin m,
                (P.ℓ : ℝ) * dP_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) =
              (P.ℓ : ℝ) * dP_min := by
            have : ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ _i : Fin m, ∑ _j : Fin m,
                (P.ℓ : ℝ) * dP_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) =
                ((P.ℓ : ℝ) * dP_min) * ((m : ℝ) ^ 2 * (n : ℝ) ^ 2) := by
              rw [← hsum_cardP, Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ => by ring
            rw [this]; field_simp [ne_of_gt hn_pos, ne_of_gt hm_pos]
          have h4eq : (1 / (n : ℝ) ^ 2) * (1 / (m : ℝ) ^ 2) *
              ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ _i : Fin m, ∑ _j : Fin m,
                2 * (P.ℓ : ℝ) * (S.ℓ : ℝ) * dS_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) =
              2 * (P.ℓ : ℝ) * (S.ℓ : ℝ) * dS_min := by
            have : ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ _i : Fin m, ∑ _j : Fin m,
                2 * (P.ℓ : ℝ) * (S.ℓ : ℝ) * dS_min * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) =
                (2 * (P.ℓ : ℝ) * (S.ℓ : ℝ) * dS_min) * ((m : ℝ) ^ 2 * (n : ℝ) ^ 2) := by
              rw [← hsum_cardP, Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ => by ring
            rw [this]; field_simp [ne_of_gt hn_pos, ne_of_gt hm_pos]
          rw [h2eq, h4eq]
    _ ≤ 32 * ε_S + (P.ℓ : ℝ) * dP_min + 8 * Real.sqrt ((P.ℓ : ℝ) * δ2) +
          2 * (P.ℓ : ℝ) * (S.ℓ : ℝ) * dS_min := by linarith [hterm1, hterm3]

private lemma ordPair_three_distinct {t : ℕ} {u v w : Fin t}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ordPair u v huv ≠ ordPair u w huw ∧
    ordPair u v huv ≠ ordPair v w hvw ∧
    ordPair u w huw ≠ ordPair v w hvw := by
  refine ⟨ordPair_ne_of_ne huv huw hvw, ?_, ?_⟩
  · rw [ordPair_symm u v huv]
    exact ordPair_ne_of_ne huv.symm hvw huw
  · rw [ordPair_symm u w huw, ordPair_symm v w hvw]
    exact ordPair_ne_of_ne huw.symm hvw.symm huv

private lemma sum6_add {α1 α2 α3 β1 β2 β3 : Type*} [Fintype α1] [Fintype α2] [Fintype α3]
    [Fintype β1] [Fintype β2] [Fintype β3]
    (f g : α1 → α2 → α3 → β1 → β2 → β3 → ℝ) :
    (∑ a1, ∑ a2, ∑ a3, ∑ b1, ∑ b2, ∑ b3, (f a1 a2 a3 b1 b2 b3 + g a1 a2 a3 b1 b2 b3)) =
    (∑ a1, ∑ a2, ∑ a3, ∑ b1, ∑ b2, ∑ b3, f a1 a2 a3 b1 b2 b3) +
    (∑ a1, ∑ a2, ∑ a3, ∑ b1, ∑ b2, ∑ b3, g a1 a2 a3 b1 b2 b3) := by
  simp only [Finset.sum_add_distrib]

private lemma sum6_mul {α1 α2 α3 β1 β2 β3 : Type*} [Fintype α1] [Fintype α2] [Fintype α3]
    [Fintype β1] [Fintype β2] [Fintype β3]
    (c : ℝ) (f : α1 → α2 → α3 → β1 → β2 → β3 → ℝ) :
    (∑ a1, ∑ a2, ∑ a3, ∑ b1, ∑ b2, ∑ b3, c * f a1 a2 a3 b1 b2 b3) =
    c * ∑ a1, ∑ a2, ∑ a3, ∑ b1, ∑ b2, ∑ b3, f a1 a2 a3 b1 b2 b3 := by
  simp only [← Finset.mul_sum]

private lemma sum_sum6_mul {ι α1 α2 α3 β1 β2 β3 : Type*} [Fintype ι] [Fintype α1] [Fintype α2]
    [Fintype α3] [Fintype β1] [Fintype β2] [Fintype β3]
    (w : ι → ℝ) (f : ι → α1 → α2 → α3 → β1 → β2 → β3 → ℝ) :
    (∑ q, w q * ∑ a1, ∑ a2, ∑ a3, ∑ b1, ∑ b2, ∑ b3, f q a1 a2 a3 b1 b2 b3) =
    ∑ a1, ∑ a2, ∑ a3, ∑ b1, ∑ b2, ∑ b3, ∑ q, w q * f q a1 a2 a3 b1 b2 b3 := by
  rw [Finset.sum_congr rfl fun q _ => (sum6_mul (w q) (f q)).symm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

set_option maxHeartbeats 800000 in
private lemma exp_F2_pt (hTriCount : TriCountStmt)
    {n : ℕ} {S P : Partition3 n} {R : Refines S P} {m : ℕ}
    (hsub : IsSubdiv S P R m) (heqP : IsEquitable P) (heqS : IsEquitable S) (hS_le_n : S.t ≤ n)
    (H : Fin n → Fin n → Fin n → Bool)
    {dP_min dS_min ε_p : ℝ} (hdP : 0 < dP_min) (hdS : 0 < dS_min)
    (hεp_nn : 0 ≤ ε_p) (hεp_tri : 10 * ε_p ≤ dS_min ^ 3 / 2)
    (a b c : Fin P.t) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (i j k : Fin m) (α1 α2 α3 : Fin P.ℓ) :
    let ua := subClOf hsub a i
    let ub := subClOf hsub b j
    let uc := subClOf hsub c k
    ∑ q : ChoiceIdx S.t P.ℓ → Fin S.ℓ, prodWeight (coordWeight R) q *
      (if GoodPair R q dP_min dS_min ε_p ua ub α1 ∧
          GoodPair R q dP_min dS_min ε_p ua uc α2 ∧
          GoodPair R q dP_min dS_min ε_p ub uc α3 then
         bipDens (pairRel P α1) (cluster P a) (cluster P b) *
         bipDens (pairRel P α2) (cluster P a) (cluster P c) *
         bipDens (pairRel P α3) (cluster P b) (cluster P c) *
         ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ) *
         |triDens H (pairRel S (pickColor S.hℓ q ua ub (some α1)))
            (pairRel S (pickColor S.hℓ q ua uc (some α2)))
            (pairRel S (pickColor S.hℓ q ub uc (some α3)))
            (cluster S ua) (cluster S ub) (cluster S uc) -
          triDens H (pairRel P α1) (pairRel P α2) (pairRel P α3)
            (cluster P a) (cluster P b) (cluster P c)|
       else 0) ≤
    128 * (m : ℝ) ^ 3 *
      ∑ β1 : Fin S.ℓ, ∑ β2 : Fin S.ℓ, ∑ β3 : Fin S.ℓ,
        if R.pproj ua ub β1 = α1 ∧ R.pproj ua uc β2 = α2 ∧ R.pproj ub uc β3 = α3 then
          cellTriples S ua ub uc β1 β2 β3 *
            |triDens H (pairRel S β1) (pairRel S β2) (pairRel S β3)
               (cluster S ua) (cluster S ub) (cluster S uc) -
             triDens H (pairRel P α1) (pairRel P α2) (pairRel P α3)
               (cluster P a) (cluster P b) (cluster P c)|
        else 0 := by
  intro ua ub uc
  have hWsum : ∀ e : ChoiceIdx S.t P.ℓ, ∑ β : Fin S.ℓ, coordWeight R e β = 1 :=
    coordWeight_sum_eq_one R heqS hS_le_n
  let badS := badBipPairs S.vcol S.pcol ε_p
  have hva : R.vproj ua = a := subClOf_vproj hsub a i
  have hvb : R.vproj ub = b := subClOf_vproj hsub b j
  have hvc : R.vproj uc = c := subClOf_vproj hsub c k
  have huv : ua ≠ ub := fun h => hab (hva.symm.trans (h ▸ hvb))
  have huw : ua ≠ uc := fun h => hac (hva.symm.trans (h ▸ hvc))
  have hvw : ub ≠ uc := fun h => hbc (hvb.symm.trans (h ▸ hvc))
  by_cases hdet :
      (ua, ub) ∉ badS ∧ (ub, ua) ∉ badS ∧ (ua, uc) ∉ badS ∧ (uc, ua) ∉ badS ∧
      (ub, uc) ∉ badS ∧ (uc, ub) ∉ badS ∧
      dP_min ≤ bipDens (pairRel P α1) (cluster P a) (cluster P b) ∧
      dP_min ≤ bipDens (pairRel P α2) (cluster P a) (cluster P c) ∧
      dP_min ≤ bipDens (pairRel P α3) (cluster P b) (cluster P c) ∧
      bipDens (pairRel P α1) (cluster P a) (cluster P b) ≤ 2 * bipDens (pairRel P α1) (cluster S ua) (cluster S ub) ∧
      bipDens (pairRel P α2) (cluster P a) (cluster P c) ≤ 2 * bipDens (pairRel P α2) (cluster S ua) (cluster S uc) ∧
      bipDens (pairRel P α3) (cluster P b) (cluster P c) ≤ 2 * bipDens (pairRel P α3) (cluster S ub) (cluster S uc)
  · rcases hdet with ⟨hb1, hb1', hb2, hb2', hb3, hb3', hd1, hd2, hd3, h21, h22, h23⟩
    have hD1 : 0 < bipDens (pairRel P α1) (cluster S ua) (cluster S ub) := by linarith
    have hD2 : 0 < bipDens (pairRel P α2) (cluster S ua) (cluster S uc) := by linarith
    have hD3 : 0 < bipDens (pairRel P α3) (cluster S ub) (cluster S uc) := by linarith
    let e1 : ChoiceIdx S.t P.ℓ := (ordPair ua ub huv, some α1)
    let e2 : ChoiceIdx S.t P.ℓ := (ordPair ua uc huw, some α2)
    let e3 : ChoiceIdx S.t P.ℓ := (ordPair ub uc hvw, some α3)
    have ⟨hne12, hne13, hne23⟩ := ordPair_three_distinct huv huw hvw
    have he12 : e1 ≠ e2 := fun h => hne12 (congrArg Prod.fst h)
    have he13 : e1 ≠ e3 := fun h => hne13 (congrArg Prod.fst h)
    have he23 : e2 ≠ e3 := fun h => hne23 (congrArg Prod.fst h)
    let g3 : Fin S.ℓ → Fin S.ℓ → Fin S.ℓ → ℝ := fun β1 β2 β3 =>
      if dS_min ≤ bipDens (pairRel S β1) (cluster S ua) (cluster S ub) ∧
         dS_min ≤ bipDens (pairRel S β2) (cluster S ua) (cluster S uc) ∧
         dS_min ≤ bipDens (pairRel S β3) (cluster S ub) (cluster S uc) then
        bipDens (pairRel P α1) (cluster P a) (cluster P b) *
        bipDens (pairRel P α2) (cluster P a) (cluster P c) *
        bipDens (pairRel P α3) (cluster P b) (cluster P c) *
        ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ) *
        |triDens H (pairRel S β1) (pairRel S β2) (pairRel S β3)
           (cluster S ua) (cluster S ub) (cluster S uc) -
         triDens H (pairRel P α1) (pairRel P α2) (pairRel P α3)
           (cluster P a) (cluster P b) (cluster P c)|
      else 0
    have hrew_q : ∀ q : ChoiceIdx S.t P.ℓ → Fin S.ℓ,
        (if GoodPair R q dP_min dS_min ε_p ua ub α1 ∧
            GoodPair R q dP_min dS_min ε_p ua uc α2 ∧
            GoodPair R q dP_min dS_min ε_p ub uc α3 then
           bipDens (pairRel P α1) (cluster P a) (cluster P b) *
           bipDens (pairRel P α2) (cluster P a) (cluster P c) *
           bipDens (pairRel P α3) (cluster P b) (cluster P c) *
           ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ) *
           |triDens H (pairRel S (pickColor S.hℓ q ua ub (some α1)))
              (pairRel S (pickColor S.hℓ q ua uc (some α2)))
              (pairRel S (pickColor S.hℓ q ub uc (some α3)))
              (cluster S ua) (cluster S ub) (cluster S uc) -
            triDens H (pairRel P α1) (pairRel P α2) (pairRel P α3)
              (cluster P a) (cluster P b) (cluster P c)|
         else 0) = g3 (q e1) (q e2) (q e3) := by
      intro q
      have hgp1 : GoodPair R q dP_min dS_min ε_p ua ub α1 ↔
          dS_min ≤ bipDens (pairRel S (q e1)) (cluster S ua) (cluster S ub) := by
        unfold GoodPair; rw [hva, hvb, pickColor, dif_pos huv]
        exact ⟨fun h => h.2.2.2.2.2, fun h => ⟨hab, hb1, hb1', hd1, h21, h⟩⟩
      have hgp2 : GoodPair R q dP_min dS_min ε_p ua uc α2 ↔
          dS_min ≤ bipDens (pairRel S (q e2)) (cluster S ua) (cluster S uc) := by
        unfold GoodPair; rw [hva, hvc, pickColor, dif_pos huw]
        exact ⟨fun h => h.2.2.2.2.2, fun h => ⟨hac, hb2, hb2', hd2, h22, h⟩⟩
      have hgp3 : GoodPair R q dP_min dS_min ε_p ub uc α3 ↔
          dS_min ≤ bipDens (pairRel S (q e3)) (cluster S ub) (cluster S uc) := by
        unfold GoodPair; rw [hvb, hvc, pickColor, dif_pos hvw]
        exact ⟨fun h => h.2.2.2.2.2, fun h => ⟨hbc, hb3, hb3', hd3, h23, h⟩⟩
      dsimp only [g3]
      simp only [hgp1, hgp2, hgp3, pickColor, dif_pos huv, dif_pos huw, dif_pos hvw, e1, e2, e3]
    rw [Finset.sum_congr rfl fun q _ => congrArg (prodWeight (coordWeight R) q * ·) (hrew_q q)]
    rw [prodWeight_marginal3 hWsum he12 he13 he23 g3]
    dsimp only [g3]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun β1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun β2 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun β3 _ => ?_
    by_cases hds : dS_min ≤ bipDens (pairRel S β1) (cluster S ua) (cluster S ub) ∧
        dS_min ≤ bipDens (pairRel S β2) (cluster S ua) (cluster S uc) ∧
        dS_min ≤ bipDens (pairRel S β3) (cluster S ub) (cluster S uc)
    · rw [if_pos hds]
      rw [coordWeight_ordPair_some R huv α1 β1 hD1,
          coordWeight_ordPair_some R huw α2 β2 hD2,
          coordWeight_ordPair_some R hvw α3 β3 hD3]
      by_cases hpr : R.pproj ua ub β1 = α1 ∧ R.pproj ua uc β2 = α2 ∧ R.pproj ub uc β3 = α3
      · rw [if_pos hpr.1, if_pos hpr.2.1, if_pos hpr.2.2, if_pos hpr]
        have hreg1 : IsBipReg (pairRel S β1) (cluster S ua) (cluster S ub) ε_p := by
          dsimp only [badS] at hb1; rw [badBipPairs, Finset.mem_filter] at hb1
          simp only [Finset.mem_univ, true_and, not_exists, not_not] at hb1
          exact hb1 β1
        have hreg2 : IsBipReg (pairRel S β2) (cluster S ua) (cluster S uc) ε_p := by
          dsimp only [badS] at hb2; rw [badBipPairs, Finset.mem_filter] at hb2
          simp only [Finset.mem_univ, true_and, not_exists, not_not] at hb2
          exact hb2 β2
        have hreg3 : IsBipReg (pairRel S β3) (cluster S ub) (cluster S uc) ε_p := by
          dsimp only [badS] at hb3; rw [badBipPairs, Finset.mem_filter] at hb3
          simp only [Finset.mem_univ, true_and, not_exists, not_not] at hb3
          exact hb3 β3
        have htc := hTriCount (pairRel S β1) (pairRel S β2) (pairRel S β3)
          (cluster S ua) (cluster S ub) (cluster S uc) ε_p hreg1 hreg2 hreg3 hεp_nn
        have hprod_d : dS_min ^ 3 ≤ bipDens (pairRel S β1) (cluster S ua) (cluster S ub) *
            bipDens (pairRel S β2) (cluster S ua) (cluster S uc) *
            bipDens (pairRel S β3) (cluster S ub) (cluster S uc) := by
          have h12 : dS_min * dS_min ≤ bipDens (pairRel S β1) (cluster S ua) (cluster S ub) *
              bipDens (pairRel S β2) (cluster S ua) (cluster S uc) :=
            mul_le_mul hds.1 hds.2.1 (le_of_lt hdS) (bipDens_nonneg _ _ _)
          have h123 := mul_le_mul h12 hds.2.2 (le_of_lt hdS) (le_trans (by positivity) h12)
          linarith [show dS_min ^ 3 = dS_min * dS_min * dS_min by ring]
        have htc_lo : bipDens (pairRel S β1) (cluster S ua) (cluster S ub) *
            bipDens (pairRel S β2) (cluster S ua) (cluster S uc) *
            bipDens (pairRel S β3) (cluster S ub) (cluster S uc) *
            ((cluster S ua).card : ℝ) * ((cluster S ub).card : ℝ) * ((cluster S uc).card : ℝ) ≤
            2 * cellTriples S ua ub uc β1 β2 β3 := by
          have habs := (abs_le.mp htc).1
          have herr : 10 * ε_p * ((cluster S ua).card : ℝ) * ((cluster S ub).card : ℝ) * ((cluster S uc).card : ℝ) ≤
              (1 / 2) * (bipDens (pairRel S β1) (cluster S ua) (cluster S ub) *
                bipDens (pairRel S β2) (cluster S ua) (cluster S uc) *
                bipDens (pairRel S β3) (cluster S ub) (cluster S uc) *
                ((cluster S ua).card : ℝ) * ((cluster S ub).card : ℝ) * ((cluster S uc).card : ℝ)) := by
            have hle : 10 * ε_p ≤ (1 / 2) * (bipDens (pairRel S β1) (cluster S ua) (cluster S ub) *
                bipDens (pairRel S β2) (cluster S ua) (cluster S uc) *
                bipDens (pairRel S β3) (cluster S ub) (cluster S uc)) := by linarith
            have hmul := mul_le_mul_of_nonneg_right hle
              (show 0 ≤ ((cluster S ua).card : ℝ) * ((cluster S ub).card : ℝ) * ((cluster S uc).card : ℝ) by positivity)
            linarith
          unfold cellTriples
          linarith
        have hra := equitable_subdiv_ratio heqP heqS hsub.1 hS_le_n a ua
        have hrb := equitable_subdiv_ratio heqP heqS hsub.1 hS_le_n b ub
        have hrc := equitable_subdiv_ratio heqP heqS hsub.1 hS_le_n c uc
        have hcard3 : ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ) ≤
            8 * (m : ℝ) ^ 3 * ((cluster S ua).card : ℝ) * ((cluster S ub).card : ℝ) * ((cluster S uc).card : ℝ) := by
          have h12 := mul_le_mul hra hrb (Nat.cast_nonneg _) (by positivity)
          have h123 := mul_le_mul h12 hrc (Nat.cast_nonneg _) (by positivity)
          linarith
        have hrat :
            (bipDens (pairRel S β1) (cluster S ua) (cluster S ub) / bipDens (pairRel P α1) (cluster S ua) (cluster S ub)) *
            (bipDens (pairRel S β2) (cluster S ua) (cluster S uc) / bipDens (pairRel P α2) (cluster S ua) (cluster S uc)) *
            (bipDens (pairRel S β3) (cluster S ub) (cluster S uc) / bipDens (pairRel P α3) (cluster S ub) (cluster S uc)) *
            (bipDens (pairRel P α1) (cluster P a) (cluster P b) *
             bipDens (pairRel P α2) (cluster P a) (cluster P c) *
             bipDens (pairRel P α3) (cluster P b) (cluster P c)) ≤
            8 * (bipDens (pairRel S β1) (cluster S ua) (cluster S ub) *
              bipDens (pairRel S β2) (cluster S ua) (cluster S uc) *
              bipDens (pairRel S β3) (cluster S ub) (cluster S uc)) := by
          have h12 := mul_le_mul h21 h22 (bipDens_nonneg _ _ _) (by positivity)
          have h123 := mul_le_mul h12 h23 (bipDens_nonneg _ _ _) (by positivity)
          have hdiv_nn : 0 ≤ (bipDens (pairRel S β1) (cluster S ua) (cluster S ub) /
              bipDens (pairRel P α1) (cluster S ua) (cluster S ub)) *
            (bipDens (pairRel S β2) (cluster S ua) (cluster S uc) /
              bipDens (pairRel P α2) (cluster S ua) (cluster S uc)) *
            (bipDens (pairRel S β3) (cluster S ub) (cluster S uc) /
              bipDens (pairRel P α3) (cluster S ub) (cluster S uc)) := by
            exact mul_nonneg (mul_nonneg (div_nonneg (bipDens_nonneg _ _ _) (le_of_lt hD1))
              (div_nonneg (bipDens_nonneg _ _ _) (le_of_lt hD2)))
              (div_nonneg (bipDens_nonneg _ _ _) (le_of_lt hD3))
          calc _ ≤ _ * (2 * bipDens (pairRel P α1) (cluster S ua) (cluster S ub) *
                  (2 * bipDens (pairRel P α2) (cluster S ua) (cluster S uc)) *
                  (2 * bipDens (pairRel P α3) (cluster S ub) (cluster S uc))) :=
                mul_le_mul_of_nonneg_left h123 hdiv_nn
            _ = 8 * (bipDens (pairRel S β1) (cluster S ua) (cluster S ub) *
                  bipDens (pairRel S β2) (cluster S ua) (cluster S uc) *
                  bipDens (pairRel S β3) (cluster S ub) (cluster S uc)) := by
                field_simp [ne_of_gt hD1, ne_of_gt hD2, ne_of_gt hD3] <;> ring
        have hcomb :
            (bipDens (pairRel S β1) (cluster S ua) (cluster S ub) / bipDens (pairRel P α1) (cluster S ua) (cluster S ub)) *
            (bipDens (pairRel S β2) (cluster S ua) (cluster S uc) / bipDens (pairRel P α2) (cluster S ua) (cluster S uc)) *
            (bipDens (pairRel S β3) (cluster S ub) (cluster S uc) / bipDens (pairRel P α3) (cluster S ub) (cluster S uc)) *
            (bipDens (pairRel P α1) (cluster P a) (cluster P b) *
             bipDens (pairRel P α2) (cluster P a) (cluster P c) *
             bipDens (pairRel P α3) (cluster P b) (cluster P c) *
             ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ)) ≤
            128 * (m : ℝ) ^ 3 * cellTriples S ua ub uc β1 β2 β3 := by
          have hmul := mul_le_mul hrat hcard3 (by positivity)
            (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (bipDens_nonneg _ _ _) (bipDens_nonneg _ _ _)) (bipDens_nonneg _ _ _)))
          have hstep1 : 8 * (bipDens (pairRel S β1) (cluster S ua) (cluster S ub) *
              bipDens (pairRel S β2) (cluster S ua) (cluster S uc) *
              bipDens (pairRel S β3) (cluster S ub) (cluster S uc)) *
            (8 * (m : ℝ) ^ 3 * ((cluster S ua).card : ℝ) * ((cluster S ub).card : ℝ) * ((cluster S uc).card : ℝ)) ≤
            128 * (m : ℝ) ^ 3 * cellTriples S ua ub uc β1 β2 β3 := by
            have h1 := mul_le_mul_of_nonneg_left htc_lo (show 0 ≤ 64 * (m : ℝ) ^ 3 by positivity)
            linarith
          linarith
        have hfinal := mul_le_mul_of_nonneg_right hcomb
          (abs_nonneg (triDens H (pairRel S β1) (pairRel S β2) (pairRel S β3)
            (cluster S ua) (cluster S ub) (cluster S uc) -
            triDens H (pairRel P α1) (pairRel P α2) (pairRel P α3)
            (cluster P a) (cluster P b) (cluster P c)))
        linarith
      · rw [if_neg hpr, mul_zero]
        have hzero : (if R.pproj ua ub β1 = α1 then bipDens (pairRel S β1) (cluster S ua) (cluster S ub) /
            bipDens (pairRel P α1) (cluster S ua) (cluster S ub) else 0) *
          (if R.pproj ua uc β2 = α2 then bipDens (pairRel S β2) (cluster S ua) (cluster S uc) /
            bipDens (pairRel P α2) (cluster S ua) (cluster S uc) else 0) *
          (if R.pproj ub uc β3 = α3 then bipDens (pairRel S β3) (cluster S ub) (cluster S uc) /
            bipDens (pairRel P α3) (cluster S ub) (cluster S uc) else 0) = 0 := by
          by_cases h1 : R.pproj ua ub β1 = α1
          · by_cases h2 : R.pproj ua uc β2 = α2
            · have h3 : R.pproj ub uc β3 ≠ α3 := fun h3 => hpr ⟨h1, h2, h3⟩
              simp [h3]
            · simp [h2]
          · simp [h1]
        rw [hzero, zero_mul]
    · rw [if_neg hds, mul_zero]
      by_cases hpr : R.pproj ua ub β1 = α1 ∧ R.pproj ua uc β2 = α2 ∧ R.pproj ub uc β3 = α3
      · rw [if_pos hpr]
        exact mul_nonneg (by positivity) (mul_nonneg (triCount_nonneg _ _ _ _ _ _) (abs_nonneg _))
      · rw [if_neg hpr, mul_zero]
  · have hzero : ∀ q, ¬ (GoodPair R q dP_min dS_min ε_p ua ub α1 ∧
        GoodPair R q dP_min dS_min ε_p ua uc α2 ∧
        GoodPair R q dP_min dS_min ε_p ub uc α3) := by
      intro q hgood
      apply hdet
      rcases hgood with ⟨g1, g2, g3⟩
      unfold GoodPair at g1 g2 g3
      rw [hva, hvb] at g1; rw [hva, hvc] at g2; rw [hvb, hvc] at g3
      exact ⟨g1.2.1, g1.2.2.1, g2.2.1, g2.2.2.1, g3.2.1, g3.2.2.1,
        g1.2.2.2.1, g2.2.2.2.1, g3.2.2.2.1, g1.2.2.2.2.1, g2.2.2.2.2.1, g3.2.2.2.2.1⟩
    rw [Finset.sum_eq_zero fun q _ => by rw [if_neg (hzero q), mul_zero]]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_)
    split_ifs
    · exact mul_nonneg (triCount_nonneg _ _ _ _ _ _) (abs_nonneg _)
    · exact le_refl 0

set_option maxHeartbeats 1600000 in
private lemma exp_F2_le (hTriCount : TriCountStmt)
    {n : ℕ} {S P : Partition3 n} {R : Refines S P} {m : ℕ}
    (hsub : IsSubdiv S P R m) (hm : 0 < m)
    (heqP : IsEquitable P) (heqS : IsEquitable S) (hn : 2 * S.t ≤ n)
    (H : Fin n → Fin n → Fin n → Bool)
    {dP_min dS_min ε_p ε_p_P ζ1 : ℝ} (hdP : 0 < dP_min) (hdS : 0 < dS_min)
    (hεp_nn : 0 ≤ ε_p) (hεp_tri : 10 * ε_p ≤ dS_min ^ 3 / 2)
    (he3 : energy3 H S - energy3 H P ≤ ζ1) :
    let W := prodWeight (coordWeight R)
    ∑ q : ChoiceIdx S.t P.ℓ → Fin S.ℓ,
      W q * ((1 / (m : ℝ) ^ P.t) * ∑ x : Fin P.t → Fin m, devOf hsub H dP_min dS_min ε_p ε_p_P q x) ≤
      128 * Real.sqrt ζ1 := by
  intro W
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le (by have := S.ht; omega) hn
    exact Nat.cast_pos.mpr this
  have hS_le_n : S.t ≤ n := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hWsum : ∀ e : ChoiceIdx S.t P.ℓ, ∑ β : Fin S.ℓ, coordWeight R e β = 1 :=
    coordWeight_sum_eq_one R heqS hS_le_n
  let badP := badBipPairs P.vcol P.pcol ε_p_P
  let badS := badBipPairs S.vcol S.pcol ε_p
  -- Rewrite x-average using uniform_avg3
  have hrew_x : ∀ q,
      (1 / (m : ℝ) ^ P.t) * ∑ x : Fin P.t → Fin m, devOf hsub H dP_min dS_min ε_p ε_p_P q x =
      (1 / (n : ℝ) ^ 3) * (1 / (m : ℝ) ^ 3) *
        ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
          if a = b ∨ a = c ∨ b = c ∨ (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP then 0
          else ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
            ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
              let ua := subClOf hsub a i
              let ub := subClOf hsub b j
              let uc := subClOf hsub c k
              if GoodPair R q dP_min dS_min ε_p ua ub α1 ∧
                 GoodPair R q dP_min dS_min ε_p ua uc α2 ∧
                 GoodPair R q dP_min dS_min ε_p ub uc α3 then
                bipDens (pairRel P α1) (cluster P a) (cluster P b) *
                bipDens (pairRel P α2) (cluster P a) (cluster P c) *
                bipDens (pairRel P α3) (cluster P b) (cluster P c) *
                ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ) *
                |triDens H (pairRel S (pickColor S.hℓ q ua ub (some α1)))
                   (pairRel S (pickColor S.hℓ q ua uc (some α2)))
                   (pairRel S (pickColor S.hℓ q ub uc (some α3)))
                   (cluster S ua) (cluster S ub) (cluster S uc) -
                 triDens H (pairRel P α1) (pairRel P α2) (pairRel P α3)
                   (cluster P a) (cluster P b) (cluster P c)|
              else 0 := by
    intro q
    unfold devOf
    dsimp only [badP]
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (m : ℝ) ^ P.t) (1 / (n : ℝ) ^ 3),
      mul_assoc, mul_assoc (1 / (n : ℝ) ^ 3)]
    congr 1
    have hswap : ∑ x : Fin P.t → Fin m, ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
        (if a = b ∨ a = c ∨ b = c ∨ (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP then (0 : ℝ)
         else ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
          let ua := subClOf hsub a (x a)
          let ub := subClOf hsub b (x b)
          let uc := subClOf hsub c (x c)
          if GoodPair R q dP_min dS_min ε_p ua ub α1 ∧
             GoodPair R q dP_min dS_min ε_p ua uc α2 ∧
             GoodPair R q dP_min dS_min ε_p ub uc α3 then
            bipDens (pairRel P α1) (cluster P a) (cluster P b) *
            bipDens (pairRel P α2) (cluster P a) (cluster P c) *
            bipDens (pairRel P α3) (cluster P b) (cluster P c) *
            ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ) *
            |triDens H (pairRel S (pickColor S.hℓ q ua ub (some α1)))
               (pairRel S (pickColor S.hℓ q ua uc (some α2)))
               (pairRel S (pickColor S.hℓ q ub uc (some α3)))
               (cluster S ua) (cluster S ub) (cluster S uc) -
             triDens H (pairRel P α1) (pairRel P α2) (pairRel P α3)
               (cluster P a) (cluster P b) (cluster P c)|
          else 0) =
      ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t, ∑ x : Fin P.t → Fin m,
        (if a = b ∨ a = c ∨ b = c ∨ (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP then (0 : ℝ)
         else ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
          let ua := subClOf hsub a (x a)
          let ub := subClOf hsub b (x b)
          let uc := subClOf hsub c (x c)
          if GoodPair R q dP_min dS_min ε_p ua ub α1 ∧
             GoodPair R q dP_min dS_min ε_p ua uc α2 ∧
             GoodPair R q dP_min dS_min ε_p ub uc α3 then
            bipDens (pairRel P α1) (cluster P a) (cluster P b) *
            bipDens (pairRel P α2) (cluster P a) (cluster P c) *
            bipDens (pairRel P α3) (cluster P b) (cluster P c) *
            ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ) *
            |triDens H (pairRel S (pickColor S.hℓ q ua ub (some α1)))
               (pairRel S (pickColor S.hℓ q ua uc (some α2)))
               (pairRel S (pickColor S.hℓ q ub uc (some α3)))
               (cluster S ua) (cluster S ub) (cluster S uc) -
             triDens H (pairRel P α1) (pairRel P α2) (pairRel P α3)
               (cluster P a) (cluster P b) (cluster P c)|
          else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    dsimp only [badP] at hswap
    rw [hswap, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hskip : a = b ∨ a = c ∨ b = c ∨ (a, b) ∈ badBipPairs P.vcol P.pcol ε_p_P ∨
        (a, c) ∈ badBipPairs P.vcol P.pcol ε_p_P ∨ (b, c) ∈ badBipPairs P.vcol P.pcol ε_p_P
    · simp [hskip]
    · simp only [hskip, ↓reduceIte]
      push_neg at hskip
      exact uniform_avg3 hm hskip.1 hskip.2.1 hskip.2.2.1 (fun i j k =>
        ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
          let ua := subClOf hsub a i
          let ub := subClOf hsub b j
          let uc := subClOf hsub c k
          if GoodPair R q dP_min dS_min ε_p ua ub α1 ∧
             GoodPair R q dP_min dS_min ε_p ua uc α2 ∧
             GoodPair R q dP_min dS_min ε_p ub uc α3 then
            bipDens (pairRel P α1) (cluster P a) (cluster P b) *
            bipDens (pairRel P α2) (cluster P a) (cluster P c) *
            bipDens (pairRel P α3) (cluster P b) (cluster P c) *
            ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ) *
            |triDens H (pairRel S (pickColor S.hℓ q ua ub (some α1)))
               (pairRel S (pickColor S.hℓ q ua uc (some α2)))
               (pairRel S (pickColor S.hℓ q ub uc (some α3)))
               (cluster S ua) (cluster S ub) (cluster S uc) -
             triDens H (pairRel P α1) (pairRel P α2) (pairRel P α3)
               (cluster P a) (cluster P b) (cluster P c)|
          else 0)
  rw [Finset.sum_congr rfl fun q _ => congrArg (W q * ·) (hrew_x q)]
  -- Swap q-expectation inside the full outer sum and apply exp_F2_pt
  have houter_le :
      ∑ q : ChoiceIdx S.t P.ℓ → Fin S.ℓ, W q *
        ((1 / (n : ℝ) ^ 3) * (1 / (m : ℝ) ^ 3) *
          ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
            if a = b ∨ a = c ∨ b = c ∨ (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP then 0
            else ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
              ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
                let ua := subClOf hsub a i
                let ub := subClOf hsub b j
                let uc := subClOf hsub c k
                if GoodPair R q dP_min dS_min ε_p ua ub α1 ∧
                   GoodPair R q dP_min dS_min ε_p ua uc α2 ∧
                   GoodPair R q dP_min dS_min ε_p ub uc α3 then
                  bipDens (pairRel P α1) (cluster P a) (cluster P b) *
                  bipDens (pairRel P α2) (cluster P a) (cluster P c) *
                  bipDens (pairRel P α3) (cluster P b) (cluster P c) *
                  ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ) *
                  |triDens H (pairRel S (pickColor S.hℓ q ua ub (some α1)))
                     (pairRel S (pickColor S.hℓ q ua uc (some α2)))
                     (pairRel S (pickColor S.hℓ q ub uc (some α3)))
                     (cluster S ua) (cluster S ub) (cluster S uc) -
                   triDens H (pairRel P α1) (pairRel P α2) (pairRel P α3)
                     (cluster P a) (cluster P b) (cluster P c)|
                else 0) ≤
      (128 / (n : ℝ) ^ 3) *
        ∑ u : TriadIdx S.t S.ℓ,
          let v := cellProj R u
          cellTriples S u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 *
            |triDens H (pairRel S u.2.2.2.1) (pairRel S u.2.2.2.2.1) (pairRel S u.2.2.2.2.2)
               (cluster S u.1) (cluster S u.2.1) (cluster S u.2.2.1) -
             triDens H (pairRel P v.2.2.2.1) (pairRel P v.2.2.2.2.1) (pairRel P v.2.2.2.2.2)
               (cluster P v.1) (cluster P v.2.1) (cluster P v.2.2.1)| := by
    have hpull : ∀ q : ChoiceIdx S.t P.ℓ → Fin S.ℓ,
        W q * ((1 / (n : ℝ) ^ 3) * (1 / (m : ℝ) ^ 3) *
          ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
            if a = b ∨ a = c ∨ b = c ∨ (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP then 0
            else ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
              ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
                let ua := subClOf hsub a i
                let ub := subClOf hsub b j
                let uc := subClOf hsub c k
                if GoodPair R q dP_min dS_min ε_p ua ub α1 ∧
                   GoodPair R q dP_min dS_min ε_p ua uc α2 ∧
                   GoodPair R q dP_min dS_min ε_p ub uc α3 then
                  bipDens (pairRel P α1) (cluster P a) (cluster P b) *
                  bipDens (pairRel P α2) (cluster P a) (cluster P c) *
                  bipDens (pairRel P α3) (cluster P b) (cluster P c) *
                  ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ) *
                  |triDens H (pairRel S (pickColor S.hℓ q ua ub (some α1)))
                     (pairRel S (pickColor S.hℓ q ua uc (some α2)))
                     (pairRel S (pickColor S.hℓ q ub uc (some α3)))
                     (cluster S ua) (cluster S ub) (cluster S uc) -
                   triDens H (pairRel P α1) (pairRel P α2) (pairRel P α3)
                     (cluster P a) (cluster P b) (cluster P c)|
                else 0) =
        (1 / (n : ℝ) ^ 3) * (1 / (m : ℝ) ^ 3) *
          ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
            if a = b ∨ a = c ∨ b = c ∨ (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP then 0
            else ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
              ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
                let ua := subClOf hsub a i
                let ub := subClOf hsub b j
                let uc := subClOf hsub c k
                W q * (if GoodPair R q dP_min dS_min ε_p ua ub α1 ∧
                   GoodPair R q dP_min dS_min ε_p ua uc α2 ∧
                   GoodPair R q dP_min dS_min ε_p ub uc α3 then
                  bipDens (pairRel P α1) (cluster P a) (cluster P b) *
                  bipDens (pairRel P α2) (cluster P a) (cluster P c) *
                  bipDens (pairRel P α3) (cluster P b) (cluster P c) *
                  ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ) *
                  |triDens H (pairRel S (pickColor S.hℓ q ua ub (some α1)))
                     (pairRel S (pickColor S.hℓ q ua uc (some α2)))
                     (pairRel S (pickColor S.hℓ q ub uc (some α3)))
                     (cluster S ua) (cluster S ub) (cluster S uc) -
                   triDens H (pairRel P α1) (pairRel P α2) (pairRel P α3)
                     (cluster P a) (cluster P b) (cluster P c)|
                else 0) := by
      intro q
      rw [← mul_assoc, mul_comm (W q), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hskip : a = b ∨ a = c ∨ b = c ∨ (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP
      · rw [if_pos hskip, if_pos hskip, mul_zero]
      · rw [if_neg hskip, if_neg hskip]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α1 _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α2 _ => Finset.mul_sum ..
    rw [Finset.sum_congr rfl fun q _ => hpull q]
    rw [← Finset.mul_sum]
    -- Commute ∑ q inside ∑ a b c i j k α1 α2 α3
    have hcomm_all :
        ∑ q : ChoiceIdx S.t P.ℓ → Fin S.ℓ,
          ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
            (if a = b ∨ a = c ∨ b = c ∨ (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP then (0 : ℝ)
             else ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
               ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
                 let ua := subClOf hsub a i
                 let ub := subClOf hsub b j
                 let uc := subClOf hsub c k
                 W q * (if GoodPair R q dP_min dS_min ε_p ua ub α1 ∧
                    GoodPair R q dP_min dS_min ε_p ua uc α2 ∧
                    GoodPair R q dP_min dS_min ε_p ub uc α3 then
                   bipDens (pairRel P α1) (cluster P a) (cluster P b) *
                   bipDens (pairRel P α2) (cluster P a) (cluster P c) *
                   bipDens (pairRel P α3) (cluster P b) (cluster P c) *
                   ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ) *
                   |triDens H (pairRel S (pickColor S.hℓ q ua ub (some α1)))
                      (pairRel S (pickColor S.hℓ q ua uc (some α2)))
                      (pairRel S (pickColor S.hℓ q ub uc (some α3)))
                      (cluster S ua) (cluster S ub) (cluster S uc) -
                    triDens H (pairRel P α1) (pairRel P α2) (pairRel P α3)
                      (cluster P a) (cluster P b) (cluster P c)|
                 else 0)) =
        ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
          if a = b ∨ a = c ∨ b = c ∨ (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP then 0
          else ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
            ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
              ∑ q : ChoiceIdx S.t P.ℓ → Fin S.ℓ,
                let ua := subClOf hsub a i
                let ub := subClOf hsub b j
                let uc := subClOf hsub c k
                W q * (if GoodPair R q dP_min dS_min ε_p ua ub α1 ∧
                   GoodPair R q dP_min dS_min ε_p ua uc α2 ∧
                   GoodPair R q dP_min dS_min ε_p ub uc α3 then
                  bipDens (pairRel P α1) (cluster P a) (cluster P b) *
                  bipDens (pairRel P α2) (cluster P a) (cluster P c) *
                  bipDens (pairRel P α3) (cluster P b) (cluster P c) *
                  ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ) *
                  |triDens H (pairRel S (pickColor S.hℓ q ua ub (some α1)))
                     (pairRel S (pickColor S.hℓ q ua uc (some α2)))
                     (pairRel S (pickColor S.hℓ q ub uc (some α3)))
                     (cluster S ua) (cluster S ub) (cluster S uc) -
                   triDens H (pairRel P α1) (pairRel P α2) (pairRel P α3)
                     (cluster P a) (cluster P b) (cluster P c)|
                else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hskip : a = b ∨ a = c ∨ b = c ∨ (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP
      · simp only [hskip, ↓reduceIte, Finset.sum_const_zero]
      · simp only [hskip, ↓reduceIte]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α1 _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun α2 _ => Finset.sum_comm
    rw [hcomm_all]
    have hsum_le :
        ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
          (if a = b ∨ a = c ∨ b = c ∨ (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP then (0 : ℝ)
           else ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
             ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
               ∑ q : ChoiceIdx S.t P.ℓ → Fin S.ℓ,
                 let ua := subClOf hsub a i
                 let ub := subClOf hsub b j
                 let uc := subClOf hsub c k
                 W q * (if GoodPair R q dP_min dS_min ε_p ua ub α1 ∧
                    GoodPair R q dP_min dS_min ε_p ua uc α2 ∧
                    GoodPair R q dP_min dS_min ε_p ub uc α3 then
                   bipDens (pairRel P α1) (cluster P a) (cluster P b) *
                   bipDens (pairRel P α2) (cluster P a) (cluster P c) *
                   bipDens (pairRel P α3) (cluster P b) (cluster P c) *
                   ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ) *
                   |triDens H (pairRel S (pickColor S.hℓ q ua ub (some α1)))
                      (pairRel S (pickColor S.hℓ q ua uc (some α2)))
                      (pairRel S (pickColor S.hℓ q ub uc (some α3)))
                      (cluster S ua) (cluster S ub) (cluster S uc) -
                    triDens H (pairRel P α1) (pairRel P α2) (pairRel P α3)
                      (cluster P a) (cluster P b) (cluster P c)|
                 else 0)) ≤
        128 * (m : ℝ) ^ 3 *
          ∑ u : TriadIdx S.t S.ℓ,
            let v := cellProj R u
            cellTriples S u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 *
              |triDens H (pairRel S u.2.2.2.1) (pairRel S u.2.2.2.2.1) (pairRel S u.2.2.2.2.2)
                 (cluster S u.1) (cluster S u.2.1) (cluster S u.2.2.1) -
               triDens H (pairRel P v.2.2.2.1) (pairRel P v.2.2.2.2.1) (pairRel P v.2.2.2.2.2)
                 (cluster P v.1) (cluster P v.2.1) (cluster P v.2.2.1)| := by
      refine le_trans (b := ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
            ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
              ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
                128 * (m : ℝ) ^ 3 *
                  ∑ β1 : Fin S.ℓ, ∑ β2 : Fin S.ℓ, ∑ β3 : Fin S.ℓ,
                    if R.pproj (subClOf hsub a i) (subClOf hsub b j) β1 = α1 ∧
                       R.pproj (subClOf hsub a i) (subClOf hsub c k) β2 = α2 ∧
                       R.pproj (subClOf hsub b j) (subClOf hsub c k) β3 = α3 then
                      cellTriples S (subClOf hsub a i) (subClOf hsub b j) (subClOf hsub c k) β1 β2 β3 *
                        |triDens H (pairRel S β1) (pairRel S β2) (pairRel S β3)
                           (cluster S (subClOf hsub a i)) (cluster S (subClOf hsub b j))
                           (cluster S (subClOf hsub c k)) -
                         triDens H (pairRel P α1) (pairRel P α2) (pairRel P α3)
                           (cluster P a) (cluster P b) (cluster P c)|
                    else 0) ?_ (le_of_eq ?_)
      · refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
        by_cases hskip : a = b ∨ a = c ∨ b = c ∨ (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP
        · rw [if_pos hskip]
          refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_)
          split_ifs
          · exact mul_nonneg (triCount_nonneg _ _ _ _ _ _) (abs_nonneg _)
          · exact le_refl 0
        · rw [if_neg hskip]
          push Not at hskip
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
            Finset.sum_le_sum fun α1 _ => Finset.sum_le_sum fun α2 _ => Finset.sum_le_sum fun α3 _ =>
            exp_F2_pt hTriCount hsub heqP heqS hS_le_n H hdP hdS hεp_nn hεp_tri
              a b c hskip.1 hskip.2.1 hskip.2.2.1 i j k α1 α2 α3
      -- Collapse ∑ α1 α2 α3 over R.pproj = α and reindex (a, i), (b, j), (c, k)
      have hcollapse : ∀ (a b c : Fin P.t) (i j k : Fin m),
          let ua := subClOf hsub a i
          let ub := subClOf hsub b j
          let uc := subClOf hsub c k
          (∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
            128 * (m : ℝ) ^ 3 *
              ∑ β1 : Fin S.ℓ, ∑ β2 : Fin S.ℓ, ∑ β3 : Fin S.ℓ,
                if R.pproj ua ub β1 = α1 ∧ R.pproj ua uc β2 = α2 ∧ R.pproj ub uc β3 = α3 then
                  cellTriples S ua ub uc β1 β2 β3 *
                    |triDens H (pairRel S β1) (pairRel S β2) (pairRel S β3)
                       (cluster S ua) (cluster S ub) (cluster S uc) -
                     triDens H (pairRel P α1) (pairRel P α2) (pairRel P α3)
                       (cluster P a) (cluster P b) (cluster P c)|
                else 0) =
          128 * (m : ℝ) ^ 3 *
            ∑ β1 : Fin S.ℓ, ∑ β2 : Fin S.ℓ, ∑ β3 : Fin S.ℓ,
              cellTriples S ua ub uc β1 β2 β3 *
                |triDens H (pairRel S β1) (pairRel S β2) (pairRel S β3)
                   (cluster S ua) (cluster S ub) (cluster S uc) -
                 triDens H (pairRel P (R.pproj ua ub β1)) (pairRel P (R.pproj ua uc β2))
                   (pairRel P (R.pproj ub uc β3))
                   (cluster P (R.vproj ua)) (cluster P (R.vproj ub)) (cluster P (R.vproj uc))| := by
        intro a b c i j k ua ub uc
        rw [Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm]
        rw [Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm, ← Finset.mul_sum]
        congr 1
        rw [subClOf_vproj hsub a i, subClOf_vproj hsub b j, subClOf_vproj hsub c k]
        have hswap3 :
            (∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
              ∑ β1 : Fin S.ℓ, ∑ β2 : Fin S.ℓ, ∑ β3 : Fin S.ℓ,
                if R.pproj ua ub β1 = α1 ∧ R.pproj ua uc β2 = α2 ∧ R.pproj ub uc β3 = α3 then
                  cellTriples S ua ub uc β1 β2 β3 *
                    |triDens H (pairRel S β1) (pairRel S β2) (pairRel S β3)
                       (cluster S ua) (cluster S ub) (cluster S uc) -
                     triDens H (pairRel P α1) (pairRel P α2) (pairRel P α3)
                       (cluster P a) (cluster P b) (cluster P c)|
                else 0) =
            ∑ β1 : Fin S.ℓ, ∑ β2 : Fin S.ℓ, ∑ β3 : Fin S.ℓ,
              ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
                if R.pproj ua ub β1 = α1 then
                  (if R.pproj ua uc β2 = α2 then
                    (if R.pproj ub uc β3 = α3 then
                      cellTriples S ua ub uc β1 β2 β3 *
                        |triDens H (pairRel S β1) (pairRel S β2) (pairRel S β3)
                           (cluster S ua) (cluster S ub) (cluster S uc) -
                         triDens H (pairRel P α1) (pairRel P α2) (pairRel P α3)
                           (cluster P a) (cluster P b) (cluster P c)|
                     else 0)
                   else 0)
                else 0 := by
          trans ∑ α : Fin P.ℓ × Fin P.ℓ × Fin P.ℓ, ∑ β : Fin S.ℓ × Fin S.ℓ × Fin S.ℓ,
              if R.pproj ua ub β.1 = α.1 ∧ R.pproj ua uc β.2.1 = α.2.1 ∧ R.pproj ub uc β.2.2 = α.2.2 then
                cellTriples S ua ub uc β.1 β.2.1 β.2.2 *
                  |triDens H (pairRel S β.1) (pairRel S β.2.1) (pairRel S β.2.2)
                     (cluster S ua) (cluster S ub) (cluster S uc) -
                   triDens H (pairRel P α.1) (pairRel P α.2.1) (pairRel P α.2.2)
                     (cluster P a) (cluster P b) (cluster P c)|
              else 0
          · simp only [Fintype.sum_prod_type]
          · rw [Finset.sum_comm]
            simp only [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun β1 _ => Finset.sum_congr rfl fun β2 _ =>
              Finset.sum_congr rfl fun β3 _ => Finset.sum_congr rfl fun α1 _ =>
              Finset.sum_congr rfl fun α2 _ => Finset.sum_congr rfl fun α3 _ => ?_
            by_cases h1 : R.pproj ua ub β1 = α1 <;> by_cases h2 : R.pproj ua uc β2 = α2 <;>
              by_cases h3 : R.pproj ub uc β3 = α3 <;> simp [h1, h2, h3]
        rw [hswap3]
        refine Finset.sum_congr rfl fun β1 _ => Finset.sum_congr rfl fun β2 _ =>
          Finset.sum_congr rfl fun β3 _ => by
            rw [Finset.sum_eq_single (R.pproj ua ub β1)
              (fun _ _ h => by simp only [if_neg (Ne.symm h), Finset.sum_const_zero])
              (fun h => absurd (Finset.mem_univ _) h)]
            rw [Finset.sum_eq_single (R.pproj ua uc β2)
              (fun _ _ h => by simp only [↓reduceIte, if_neg (Ne.symm h), Finset.sum_const_zero])
              (fun h => absurd (Finset.mem_univ _) h)]
            rw [Finset.sum_eq_single (R.pproj ub uc β3)
              (fun _ _ h => by simp only [↓reduceIte, if_neg (Ne.symm h)])
              (fun h => absurd (Finset.mem_univ _) h)]
            simp only [↓reduceIte]
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
          hcollapse a b c i j k]
      rw [sum6_mul]
      congr 1
      rw [sum_triadIdx]
      -- Swap (a, b, c, i, j, k) to (a, i, b, j, c, k) and collapse via sum_subClOf_univ
      calc ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t, ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
              ∑ β1 : Fin S.ℓ, ∑ β2 : Fin S.ℓ, ∑ β3 : Fin S.ℓ,
                cellTriples S (subClOf hsub a i) (subClOf hsub b j) (subClOf hsub c k) β1 β2 β3 *
                  |triDens H (pairRel S β1) (pairRel S β2) (pairRel S β3)
                     (cluster S (subClOf hsub a i)) (cluster S (subClOf hsub b j))
                     (cluster S (subClOf hsub c k)) -
                   triDens H (pairRel P (R.pproj (subClOf hsub a i) (subClOf hsub b j) β1))
                     (pairRel P (R.pproj (subClOf hsub a i) (subClOf hsub c k) β2))
                     (pairRel P (R.pproj (subClOf hsub b j) (subClOf hsub c k) β3))
                     (cluster P (R.vproj (subClOf hsub a i)))
                     (cluster P (R.vproj (subClOf hsub b j)))
                     (cluster P (R.vproj (subClOf hsub c k)))|
          = ∑ a : Fin P.t, ∑ i : Fin m, ∑ b : Fin P.t, ∑ j : Fin m, ∑ c : Fin P.t, ∑ k : Fin m,
              ∑ β1 : Fin S.ℓ, ∑ β2 : Fin S.ℓ, ∑ β3 : Fin S.ℓ,
                cellTriples S (subClOf hsub a i) (subClOf hsub b j) (subClOf hsub c k) β1 β2 β3 *
                  |triDens H (pairRel S β1) (pairRel S β2) (pairRel S β3)
                     (cluster S (subClOf hsub a i)) (cluster S (subClOf hsub b j))
                     (cluster S (subClOf hsub c k)) -
                   triDens H (pairRel P (R.pproj (subClOf hsub a i) (subClOf hsub b j) β1))
                     (pairRel P (R.pproj (subClOf hsub a i) (subClOf hsub c k) β2))
                     (pairRel P (R.pproj (subClOf hsub b j) (subClOf hsub c k) β3))
                     (cluster P (R.vproj (subClOf hsub a i)))
                     (cluster P (R.vproj (subClOf hsub b j)))
                     (cluster P (R.vproj (subClOf hsub c k)))| := by
            refine Finset.sum_congr rfl fun a _ => ?_
            calc ∑ b : Fin P.t, ∑ c : Fin P.t, ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, _
                = ∑ b : Fin P.t, ∑ i : Fin m, ∑ c : Fin P.t, ∑ j : Fin m, ∑ k : Fin m, _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ i : Fin m, ∑ b : Fin P.t, ∑ c : Fin P.t, ∑ j : Fin m, ∑ k : Fin m, _ :=
                  Finset.sum_comm
              _ = ∑ i : Fin m, ∑ b : Fin P.t, ∑ j : Fin m, ∑ c : Fin P.t, ∑ k : Fin m, _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ ua : Fin S.t, ∑ ub : Fin S.t, ∑ uc : Fin S.t,
              ∑ β1 : Fin S.ℓ, ∑ β2 : Fin S.ℓ, ∑ β3 : Fin S.ℓ,
                cellTriples S ua ub uc β1 β2 β3 *
                  |triDens H (pairRel S β1) (pairRel S β2) (pairRel S β3)
                     (cluster S ua) (cluster S ub) (cluster S uc) -
                   triDens H (pairRel P (R.pproj ua ub β1)) (pairRel P (R.pproj ua uc β2))
                     (pairRel P (R.pproj ub uc β3))
                     (cluster P (R.vproj ua)) (cluster P (R.vproj ub)) (cluster P (R.vproj uc))| := by
            rw [sum_subClOf_univ hsub (fun ua => ∑ b : Fin P.t, ∑ j : Fin m, ∑ c : Fin P.t, ∑ k : Fin m,
              ∑ β1 : Fin S.ℓ, ∑ β2 : Fin S.ℓ, ∑ β3 : Fin S.ℓ,
                cellTriples S ua (subClOf hsub b j) (subClOf hsub c k) β1 β2 β3 *
                  |triDens H (pairRel S β1) (pairRel S β2) (pairRel S β3)
                     (cluster S ua) (cluster S (subClOf hsub b j)) (cluster S (subClOf hsub c k)) -
                   triDens H (pairRel P (R.pproj ua (subClOf hsub b j) β1))
                     (pairRel P (R.pproj ua (subClOf hsub c k) β2))
                     (pairRel P (R.pproj (subClOf hsub b j) (subClOf hsub c k) β3))
                     (cluster P (R.vproj ua)) (cluster P (R.vproj (subClOf hsub b j)))
                     (cluster P (R.vproj (subClOf hsub c k)))|)]
            refine Finset.sum_congr rfl fun ua _ => ?_
            rw [sum_subClOf_univ hsub (fun ub => ∑ c : Fin P.t, ∑ k : Fin m,
              ∑ β1 : Fin S.ℓ, ∑ β2 : Fin S.ℓ, ∑ β3 : Fin S.ℓ,
                cellTriples S ua ub (subClOf hsub c k) β1 β2 β3 *
                  |triDens H (pairRel S β1) (pairRel S β2) (pairRel S β3)
                     (cluster S ua) (cluster S ub) (cluster S (subClOf hsub c k)) -
                   triDens H (pairRel P (R.pproj ua ub β1))
                     (pairRel P (R.pproj ua (subClOf hsub c k) β2))
                     (pairRel P (R.pproj ub (subClOf hsub c k) β3))
                     (cluster P (R.vproj ua)) (cluster P (R.vproj ub))
                     (cluster P (R.vproj (subClOf hsub c k)))|)]
            exact Finset.sum_congr rfl fun ub _ => sum_subClOf_univ hsub (fun uc =>
              ∑ β1 : Fin S.ℓ, ∑ β2 : Fin S.ℓ, ∑ β3 : Fin S.ℓ,
                cellTriples S ua ub uc β1 β2 β3 *
                  |triDens H (pairRel S β1) (pairRel S β2) (pairRel S β3)
                     (cluster S ua) (cluster S ub) (cluster S uc) -
                   triDens H (pairRel P (R.pproj ua ub β1)) (pairRel P (R.pproj ua uc β2))
                     (pairRel P (R.pproj ub uc β3))
                     (cluster P (R.vproj ua)) (cluster P (R.vproj ub)) (cluster P (R.vproj uc))|)
        _ = _ := rfl
    calc (1 / (n : ℝ) ^ 3) * (1 / (m : ℝ) ^ 3) * _
        ≤ (1 / (n : ℝ) ^ 3) * (1 / (m : ℝ) ^ 3) * (128 * (m : ℝ) ^ 3 * _) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (128 / (n : ℝ) ^ 3) * _ := by
          field_simp [ne_of_gt hn_pos, ne_of_gt hm_pos]
  refine le_trans houter_le ?_
  have hcs := weighted_l1_le_sqrt (Finset.univ : Finset (TriadIdx S.t S.ℓ))
    (fun u => cellTriples S u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2)
    (fun u => let v := cellProj R u
      triDens H (pairRel S u.2.2.2.1) (pairRel S u.2.2.2.2.1) (pairRel S u.2.2.2.2.2)
        (cluster S u.1) (cluster S u.2.1) (cluster S u.2.2.1) -
      triDens H (pairRel P v.2.2.2.1) (pairRel P v.2.2.2.2.1) (pairRel P v.2.2.2.2.2)
        (cluster P v.1) (cluster P v.2.1) (cluster P v.2.2.1))
    (fun _ _ => triCount_nonneg _ _ _ _ _ _)
  have hW_eval : ∑ u : TriadIdx S.t S.ℓ,
      cellTriples S u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 = (n : ℝ) ^ 3 :=
    sum_cellTriples_eq_cube S
  have hvar : ∑ u : TriadIdx S.t S.ℓ,
      cellTriples S u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 *
        (let v := cellProj R u
         triDens H (pairRel S u.2.2.2.1) (pairRel S u.2.2.2.2.1) (pairRel S u.2.2.2.2.2)
           (cluster S u.1) (cluster S u.2.1) (cluster S u.2.2.1) -
         triDens H (pairRel P v.2.2.2.1) (pairRel P v.2.2.2.2.1) (pairRel P v.2.2.2.2.2)
           (cluster P v.1) (cluster P v.2.1) (cluster P v.2.2.1)) ^ 2 =
      (n : ℝ) ^ 3 * (energy3 H S - energy3 H P) := by
    have hv := energy3_sub_eq_variance H R
    rw [hv, mul_div_cancel₀ _ (ne_of_gt (pow_pos hn_pos 3))]
  rw [hW_eval, hvar] at hcs
  have hcs' : Real.sqrt ((n : ℝ) ^ 3) * Real.sqrt ((n : ℝ) ^ 3 * (energy3 H S - energy3 H P)) ≤
      (n : ℝ) ^ 3 * Real.sqrt ζ1 := by
    rw [Real.sqrt_mul (pow_nonneg (le_of_lt hn_pos) 3), ← mul_assoc,
        Real.mul_self_sqrt (pow_nonneg (le_of_lt hn_pos) 3)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he3) (pow_nonneg (le_of_lt hn_pos) 3)
  calc (128 / (n : ℝ) ^ 3) * _
      ≤ (128 / (n : ℝ) ^ 3) * ((n : ℝ) ^ 3 * Real.sqrt ζ1) :=
        mul_le_mul_of_nonneg_left (le_trans hcs hcs') (by positivity)
    _ = 128 * Real.sqrt ζ1 := by field_simp [ne_of_gt hn_pos]

set_option maxHeartbeats 800000 in
private lemma exp_F3_pt (hTriCount : TriCountStmt)
    {n : ℕ} {S P : Partition3 n} (R : Refines S P)
    (heqS : IsEquitable S) (hn : 2 * S.t ≤ n)
    (H : Fin n → Fin n → Fin n → Bool)
    {dP_min dS_min ε_p ε_S : ℝ} (hdP : 0 < dP_min) (hdP1 : dP_min ≤ 1)
    (hεp_nn : 0 ≤ ε_p)
    (l1 l2 l3 : Option (Fin P.ℓ)) (u v w : Fin S.t) :
    let badS := badBipPairs S.vcol S.pcol ε_p
    ∑ q : ChoiceIdx S.t P.ℓ → Fin S.ℓ, prodWeight (coordWeight R) q *
      (if u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ (u, v) ∉ badS ∧ (u, w) ∉ badS ∧ (v, w) ∉ badS ∧
          (∀ α, l1 = some α → GoodPair R q dP_min dS_min ε_p u v α) ∧
          (∀ α, l2 = some α → GoodPair R q dP_min dS_min ε_p u w α) ∧
          (∀ α, l3 = some α → GoodPair R q dP_min dS_min ε_p v w α) ∧
          ¬ IsTriadReg H
            (pairRel S (pickColor S.hℓ q u v l1))
            (pairRel S (pickColor S.hℓ q u w l2))
            (pairRel S (pickColor S.hℓ q v w l3))
            (cluster S u) (cluster S v) (cluster S w) ε_S
       then (1 : ℝ) else 0) ≤
    (2 / dP_min) ^ 3 * (8 * (S.t : ℝ) ^ 3 / (n : ℝ) ^ 3) *
      ∑ β1 : Fin S.ℓ, ∑ β2 : Fin S.ℓ, ∑ β3 : Fin S.ℓ,
        ((if IsTriadReg H (pairRel S β1) (pairRel S β2) (pairRel S β3)
            (cluster S u) (cluster S v) (cluster S w) ε_S
          then 0 else cellTriples S u v w β1 β2 β3) +
         10 * ε_p * ((cluster S u).card : ℝ) * ((cluster S v).card : ℝ) * ((cluster S w).card : ℝ)) := by
  intro badS
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le (by have := S.ht; omega) hn
    exact Nat.cast_pos.mpr this
  have hS_le_n : S.t ≤ n := by omega
  have hSt_pos : (0 : ℝ) < (S.t : ℝ) := Nat.cast_pos.mpr S.ht
  have hWsum : ∀ e : ChoiceIdx S.t P.ℓ, ∑ β : Fin S.ℓ, coordWeight R e β = 1 :=
    coordWeight_sum_eq_one R heqS hS_le_n
  by_cases hbase : u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ (u, v) ∉ badS ∧ (u, w) ∉ badS ∧ (v, w) ∉ badS ∧
      (∀ α, l1 = some α → dP_min / 2 ≤ bipDens (pairRel P α) (cluster S u) (cluster S v)) ∧
      (∀ α, l2 = some α → dP_min / 2 ≤ bipDens (pairRel P α) (cluster S u) (cluster S w)) ∧
      (∀ α, l3 = some α → dP_min / 2 ≤ bipDens (pairRel P α) (cluster S v) (cluster S w))
  · rcases hbase with ⟨huv, huw, hvw, hb1, hb2, hb3, hD1, hD2, hD3⟩
    let e1 : ChoiceIdx S.t P.ℓ := (ordPair u v huv, l1)
    let e2 : ChoiceIdx S.t P.ℓ := (ordPair u w huw, l2)
    let e3 : ChoiceIdx S.t P.ℓ := (ordPair v w hvw, l3)
    have ⟨hne12, hne13, hne23⟩ := ordPair_three_distinct huv huw hvw
    have he12 : e1 ≠ e2 := fun h => hne12 (congrArg Prod.fst h)
    have he13 : e1 ≠ e3 := fun h => hne13 (congrArg Prod.fst h)
    have he23 : e2 ≠ e3 := fun h => hne23 (congrArg Prod.fst h)
    have hle_ind : ∀ q,
        (if u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ (u, v) ∉ badS ∧ (u, w) ∉ badS ∧ (v, w) ∉ badS ∧
            (∀ α, l1 = some α → GoodPair R q dP_min dS_min ε_p u v α) ∧
            (∀ α, l2 = some α → GoodPair R q dP_min dS_min ε_p u w α) ∧
            (∀ α, l3 = some α → GoodPair R q dP_min dS_min ε_p v w α) ∧
            ¬ IsTriadReg H
              (pairRel S (pickColor S.hℓ q u v l1))
              (pairRel S (pickColor S.hℓ q u w l2))
              (pairRel S (pickColor S.hℓ q v w l3))
              (cluster S u) (cluster S v) (cluster S w) ε_S
         then (1 : ℝ) else 0) ≤
        (fun β1 β2 β3 => if IsTriadReg H (pairRel S β1) (pairRel S β2) (pairRel S β3)
            (cluster S u) (cluster S v) (cluster S w) ε_S then (0 : ℝ) else 1) (q e1) (q e2) (q e3) := by
      intro q
      simp only [pickColor, dif_pos huv, dif_pos huw, dif_pos hvw, e1, e2, e3]
      split_ifs with h1 h2
      · exfalso; exact h1.2.2.2.2.2.2.2.2.2 h2
      · exact le_refl 1
      · exact le_refl 0
      · exact zero_le_one
    refine le_trans (b := ∑ β1 : Fin S.ℓ, ∑ β2 : Fin S.ℓ, ∑ β3 : Fin S.ℓ,
        coordWeight R e1 β1 * coordWeight R e2 β2 * coordWeight R e3 β3 *
          (if IsTriadReg H (pairRel S β1) (pairRel S β2) (pairRel S β3)
              (cluster S u) (cluster S v) (cluster S w) ε_S then (0 : ℝ) else 1)) ?_ ?_
    · calc _ ≤ ∑ q, prodWeight (coordWeight R) q * (fun β1 β2 β3 =>
              if IsTriadReg H (pairRel S β1) (pairRel S β2) (pairRel S β3)
                  (cluster S u) (cluster S v) (cluster S w) ε_S then (0 : ℝ) else 1)
                (q e1) (q e2) (q e3) :=
            Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hle_ind q)
              (prodWeight_nonneg (coordWeight_nonneg R) q)
        _ = _ := prodWeight_marginal3 hWsum he12 he13 he23 (fun β1 β2 β3 =>
            if IsTriadReg H (pairRel S β1) (pairRel S β2) (pairRel S β3)
                (cluster S u) (cluster S v) (cluster S w) ε_S then (0 : ℝ) else 1)
    have hcw_le : ∀ (a b : Fin S.t) (hab : a ≠ b) (l : Option (Fin P.ℓ)) (β : Fin S.ℓ),
        (∀ α, l = some α → dP_min / 2 ≤ bipDens (pairRel P α) (cluster S a) (cluster S b)) →
        coordWeight R (ordPair a b hab, l) β ≤
          (2 / dP_min) * bipDens (pairRel S β) (cluster S a) (cluster S b) := by
      intro a b hab l β hDl
      cases l with
      | none =>
        rw [coordWeight_ordPair_none R hab β]
        have h1 : (1 : ℝ) ≤ 2 / dP_min := by rw [le_div_iff₀ hdP]; linarith
        calc bipDens (pairRel S β) (cluster S a) (cluster S b)
            = 1 * bipDens (pairRel S β) (cluster S a) (cluster S b) := (one_mul _).symm
          _ ≤ (2 / dP_min) * bipDens (pairRel S β) (cluster S a) (cluster S b) :=
              mul_le_mul_of_nonneg_right h1 (bipDens_nonneg _ _ _)
      | some α =>
        have hDpos : 0 < bipDens (pairRel P α) (cluster S a) (cluster S b) :=
          lt_of_lt_of_le (half_pos hdP) (hDl α rfl)
        rw [coordWeight_ordPair_some R hab α β hDpos]
        split_ifs
        · have hinv : 1 / bipDens (pairRel P α) (cluster S a) (cluster S b) ≤ 2 / dP_min := by
            rw [div_le_div_iff₀ hDpos hdP]; linarith [hDl α rfl]
          calc bipDens (pairRel S β) (cluster S a) (cluster S b) /
                  bipDens (pairRel P α) (cluster S a) (cluster S b)
              = (1 / bipDens (pairRel P α) (cluster S a) (cluster S b)) *
                  bipDens (pairRel S β) (cluster S a) (cluster S b) := by ring
            _ ≤ (2 / dP_min) * bipDens (pairRel S β) (cluster S a) (cluster S b) :=
                mul_le_mul_of_nonneg_right hinv (bipDens_nonneg _ _ _)
        · exact mul_nonneg (by positivity) (bipDens_nonneg _ _ _)
    have hUu := (equitable_cluster_bounds heqS hn u).1
    have hUv := (equitable_cluster_bounds heqS hn v).1
    have hUw := (equitable_cluster_bounds heqS hn w).1
    have hcard_lo : (n : ℝ) ^ 3 / (8 * (S.t : ℝ) ^ 3) ≤
        ((cluster S u).card : ℝ) * ((cluster S v).card : ℝ) * ((cluster S w).card : ℝ) := by
      have h12 := mul_le_mul hUu hUv (by positivity) (Nat.cast_nonneg _)
      have h123 := mul_le_mul h12 hUw (by positivity) (by positivity)
      have hpow : (n : ℝ) / (2 * (S.t : ℝ)) * ((n : ℝ) / (2 * (S.t : ℝ))) *
          ((n : ℝ) / (2 * (S.t : ℝ))) = (n : ℝ) ^ 3 / (8 * (S.t : ℝ) ^ 3) := by ring
      linarith
    have hinv_card : (1 : ℝ) ≤ (8 * (S.t : ℝ) ^ 3 / (n : ℝ) ^ 3) *
        (((cluster S u).card : ℝ) * ((cluster S v).card : ℝ) * ((cluster S w).card : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hcard_lo (show 0 ≤ 8 * (S.t : ℝ) ^ 3 / (n : ℝ) ^ 3 by positivity)
      have hsimp : (8 * (S.t : ℝ) ^ 3 / (n : ℝ) ^ 3) * ((n : ℝ) ^ 3 / (8 * (S.t : ℝ) ^ 3)) = 1 := by
        field_simp [ne_of_gt hn_pos, ne_of_gt hSt_pos]
      linarith
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun β1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun β2 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun β3 _ => ?_
    by_cases hreg : IsTriadReg H (pairRel S β1) (pairRel S β2) (pairRel S β3)
        (cluster S u) (cluster S v) (cluster S w) ε_S
    · rw [if_pos hreg, mul_zero, if_pos hreg, zero_add]
      positivity
    · rw [if_neg hreg, mul_one, if_neg hreg]
      have hcw1 := hcw_le u v huv l1 β1 hD1
      have hcw2 := hcw_le u w huw l2 β2 hD2
      have hcw3 := hcw_le v w hvw l3 β3 hD3
      have hcw123 : coordWeight R e1 β1 * coordWeight R e2 β2 * coordWeight R e3 β3 ≤
          (2 / dP_min) ^ 3 * (bipDens (pairRel S β1) (cluster S u) (cluster S v) *
            bipDens (pairRel S β2) (cluster S u) (cluster S w) *
            bipDens (pairRel S β3) (cluster S v) (cluster S w)) := by
        have h12 := mul_le_mul hcw1 hcw2 (coordWeight_nonneg R _ _)
          (mul_nonneg (by positivity) (bipDens_nonneg _ _ _))
        have h123 := mul_le_mul h12 hcw3 (coordWeight_nonneg R _ _)
          (mul_nonneg (mul_nonneg (by positivity) (bipDens_nonneg _ _ _))
            (mul_nonneg (by positivity) (bipDens_nonneg _ _ _)))
        have hr : (2 / dP_min) * bipDens (pairRel S β1) (cluster S u) (cluster S v) *
            ((2 / dP_min) * bipDens (pairRel S β2) (cluster S u) (cluster S w)) *
            ((2 / dP_min) * bipDens (pairRel S β3) (cluster S v) (cluster S w)) =
            (2 / dP_min) ^ 3 * (bipDens (pairRel S β1) (cluster S u) (cluster S v) *
              bipDens (pairRel S β2) (cluster S u) (cluster S w) *
              bipDens (pairRel S β3) (cluster S v) (cluster S w)) := by ring
        linarith
      have hbreg1 : IsBipReg (pairRel S β1) (cluster S u) (cluster S v) ε_p := by
        dsimp only [badS] at hb1; rw [badBipPairs, Finset.mem_filter] at hb1
        simp only [Finset.mem_univ, true_and, not_exists, not_not] at hb1
        exact hb1 β1
      have hbreg2 : IsBipReg (pairRel S β2) (cluster S u) (cluster S w) ε_p := by
        dsimp only [badS] at hb2; rw [badBipPairs, Finset.mem_filter] at hb2
        simp only [Finset.mem_univ, true_and, not_exists, not_not] at hb2
        exact hb2 β2
      have hbreg3 : IsBipReg (pairRel S β3) (cluster S v) (cluster S w) ε_p := by
        dsimp only [badS] at hb3; rw [badBipPairs, Finset.mem_filter] at hb3
        simp only [Finset.mem_univ, true_and, not_exists, not_not] at hb3
        exact hb3 β3
      have htc := hTriCount (pairRel S β1) (pairRel S β2) (pairRel S β3)
        (cluster S u) (cluster S v) (cluster S w) ε_p hbreg1 hbreg2 hbreg3 hεp_nn
      have htc_hi : bipDens (pairRel S β1) (cluster S u) (cluster S v) *
          bipDens (pairRel S β2) (cluster S u) (cluster S w) *
          bipDens (pairRel S β3) (cluster S v) (cluster S w) *
          ((cluster S u).card : ℝ) * ((cluster S v).card : ℝ) * ((cluster S w).card : ℝ) ≤
          cellTriples S u v w β1 β2 β3 +
          10 * ε_p * ((cluster S u).card : ℝ) * ((cluster S v).card : ℝ) * ((cluster S w).card : ℝ) := by
        have habs := (abs_le.mp htc).1
        unfold cellTriples; linarith
      have hd_nn : 0 ≤ bipDens (pairRel S β1) (cluster S u) (cluster S v) *
          bipDens (pairRel S β2) (cluster S u) (cluster S w) *
          bipDens (pairRel S β3) (cluster S v) (cluster S w) :=
        mul_nonneg (mul_nonneg (bipDens_nonneg _ _ _) (bipDens_nonneg _ _ _)) (bipDens_nonneg _ _ _)
      calc coordWeight R e1 β1 * coordWeight R e2 β2 * coordWeight R e3 β3
          ≤ (2 / dP_min) ^ 3 * (bipDens (pairRel S β1) (cluster S u) (cluster S v) *
              bipDens (pairRel S β2) (cluster S u) (cluster S w) *
              bipDens (pairRel S β3) (cluster S v) (cluster S w)) := hcw123
        _ ≤ (2 / dP_min) ^ 3 * ((bipDens (pairRel S β1) (cluster S u) (cluster S v) *
              bipDens (pairRel S β2) (cluster S u) (cluster S w) *
              bipDens (pairRel S β3) (cluster S v) (cluster S w)) *
              ((8 * (S.t : ℝ) ^ 3 / (n : ℝ) ^ 3) *
                (((cluster S u).card : ℝ) * ((cluster S v).card : ℝ) * ((cluster S w).card : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc _ = _ * 1 := (mul_one _).symm
              _ ≤ _ := mul_le_mul_of_nonneg_left hinv_card hd_nn
        _ = (2 / dP_min) ^ 3 * (8 * (S.t : ℝ) ^ 3 / (n : ℝ) ^ 3) *
              (bipDens (pairRel S β1) (cluster S u) (cluster S v) *
               bipDens (pairRel S β2) (cluster S u) (cluster S w) *
               bipDens (pairRel S β3) (cluster S v) (cluster S w) *
               ((cluster S u).card : ℝ) * ((cluster S v).card : ℝ) * ((cluster S w).card : ℝ)) := by ring
        _ ≤ (2 / dP_min) ^ 3 * (8 * (S.t : ℝ) ^ 3 / (n : ℝ) ^ 3) *
              (cellTriples S u v w β1 β2 β3 +
               10 * ε_p * ((cluster S u).card : ℝ) * ((cluster S v).card : ℝ) * ((cluster S w).card : ℝ)) :=
            mul_le_mul_of_nonneg_left htc_hi (by positivity)
  · have hzero : ∀ q, ¬ (u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ (u, v) ∉ badS ∧ (u, w) ∉ badS ∧ (v, w) ∉ badS ∧
          (∀ α, l1 = some α → GoodPair R q dP_min dS_min ε_p u v α) ∧
          (∀ α, l2 = some α → GoodPair R q dP_min dS_min ε_p u w α) ∧
          (∀ α, l3 = some α → GoodPair R q dP_min dS_min ε_p v w α) ∧
          ¬ IsTriadReg H
            (pairRel S (pickColor S.hℓ q u v l1))
            (pairRel S (pickColor S.hℓ q u w l2))
            (pairRel S (pickColor S.hℓ q v w l3))
            (cluster S u) (cluster S v) (cluster S w) ε_S) := by
      intro q hcond
      apply hbase
      rcases hcond with ⟨h1, h2, h3, h4, h5, h6, hg1, hg2, hg3, _⟩
      refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_, ?_⟩
      · intro α hα; have g := hg1 α hα; linarith [g.2.2.2.1, g.2.2.2.2.1]
      · intro α hα; have g := hg2 α hα; linarith [g.2.2.2.1, g.2.2.2.2.1]
      · intro α hα; have g := hg3 α hα; linarith [g.2.2.2.1, g.2.2.2.2.1]
    rw [Finset.sum_eq_zero fun q _ => by rw [if_neg (hzero q), mul_zero]]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      add_nonneg (by split_ifs; exact le_refl 0; exact triCount_nonneg _ _ _ _ _ _) (by positivity))

set_option maxHeartbeats 1600000 in
private lemma exp_F3_le (hTriCount : TriCountStmt)
    {n : ℕ} {S P : Partition3 n} (R : Refines S P)
    (heqS : IsEquitable S) (hn : 2 * S.t ≤ n)
    (H : Fin n → Fin n → Fin n → Bool) (R_ram : ℕ)
    {dP_min dS_min ε_p ε_S : ℝ} (hdP : 0 < dP_min) (hdP1 : dP_min ≤ 1)
    (hdS : 0 < dS_min) (hεp_nn : 0 ≤ ε_p)
    (hirreg : irregTriadTriples H S ε_S ≤ ε_S * (n : ℝ) ^ 3) :
    let W := prodWeight (coordWeight R)
    ∑ q : ChoiceIdx S.t P.ℓ → Fin S.ℓ,
      W q * (((badFreePairs dS_min q).card : ℝ) / (S.t : ℝ) ^ 2 * ((P.t * R_ram : ℕ) : ℝ) ^ 2 +
        ((badFineTriples R H dP_min dS_min ε_p ε_S q).card : ℝ) / (S.t : ℝ) ^ 3 * ((P.t * R_ram : ℕ) : ℝ) ^ 3) ≤
      ((P.t * R_ram : ℕ) : ℝ) ^ 2 * (S.ℓ : ℝ) * dS_min +
      8 * ((P.t * R_ram : ℕ) : ℝ) ^ 3 * ((P.ℓ + 1 : ℕ) : ℝ) ^ 3 * (2 / dP_min) ^ 3 *
        (ε_S + 10 * (S.ℓ : ℝ) ^ 3 * ε_p) := by
  intro W
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le (by have := S.ht; omega) hn
    exact Nat.cast_pos.mpr this
  have hS_le_n : S.t ≤ n := by omega
  have hSt_pos : (0 : ℝ) < (S.t : ℝ) := Nat.cast_pos.mpr S.ht
  have hWsum : ∀ e : ChoiceIdx S.t P.ℓ, ∑ β : Fin S.ℓ, coordWeight R e β = 1 :=
    coordWeight_sum_eq_one R heqS hS_le_n
  simp_rw [mul_add, Finset.sum_add_distrib]
  -- Part 1: badFreePairs
  have hpart1 : ∑ q : ChoiceIdx S.t P.ℓ → Fin S.ℓ,
      W q * (((badFreePairs dS_min q).card : ℝ) / (S.t : ℝ) ^ 2 * ((P.t * R_ram : ℕ) : ℝ) ^ 2) ≤
      ((P.t * R_ram : ℕ) : ℝ) ^ 2 * (S.ℓ : ℝ) * dS_min := by
    have hcard : ∀ q : ChoiceIdx S.t P.ℓ → Fin S.ℓ, ((badFreePairs dS_min q).card : ℝ) =
        ∑ u : Fin S.t, ∑ v : Fin S.t,
          if u ≠ v ∧ bipDens (pairRel S (pickColor S.hℓ q u v none)) (cluster S u) (cluster S v) < dS_min
          then (1 : ℝ) else 0 := by
      intro q
      unfold badFreePairs
      rw [Finset.card_filter]
      push_cast
      rw [Fintype.sum_prod_type]
    have hsum_q : ∑ q : ChoiceIdx S.t P.ℓ → Fin S.ℓ, W q * ((badFreePairs dS_min q).card : ℝ) ≤
        (S.t : ℝ) ^ 2 * (S.ℓ : ℝ) * dS_min := by
      simp_rw [hcard, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ u : Fin S.t, ∑ q, ∑ v : Fin S.t,
              W q * (if u ≠ v ∧ bipDens (pairRel S (pickColor S.hℓ q u v none)) (cluster S u) (cluster S v) < dS_min
                then (1 : ℝ) else 0)
          = ∑ u : Fin S.t, ∑ v : Fin S.t, ∑ q,
              W q * (if u ≠ v ∧ bipDens (pairRel S (pickColor S.hℓ q u v none)) (cluster S u) (cluster S v) < dS_min
                then (1 : ℝ) else 0) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ ≤ ∑ _u : Fin S.t, ∑ _v : Fin S.t, ((S.ℓ : ℝ) * dS_min) := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
            by_cases huv : u ≠ v
            · let g1 : Fin S.ℓ → ℝ := fun β =>
                if bipDens (pairRel S β) (cluster S u) (cluster S v) < dS_min then (1 : ℝ) else 0
              have hrew : ∀ q : ChoiceIdx S.t P.ℓ → Fin S.ℓ,
                  (if u ≠ v ∧ bipDens (pairRel S (pickColor S.hℓ q u v none)) (cluster S u) (cluster S v) < dS_min
                   then (1 : ℝ) else 0) = g1 (q (ordPair u v huv, none)) := by
                intro q; dsimp only [g1]; simp [huv, pickColor]
              simp_rw [hrew]
              change ∑ q, prodWeight (coordWeight R) q * g1 (q (ordPair u v huv, none)) ≤ _
              rw [prodWeight_marginal1 hWsum (ordPair u v huv, none) g1]
              dsimp only [g1]
              calc ∑ β : Fin S.ℓ, coordWeight R (ordPair u v huv, none) β *
                      (if bipDens (pairRel S β) (cluster S u) (cluster S v) < dS_min then (1 : ℝ) else 0)
                  ≤ ∑ _β : Fin S.ℓ, dS_min := by
                    refine Finset.sum_le_sum fun β _ => ?_
                    rw [coordWeight_ordPair_none R huv β]
                    split_ifs with hlt
                    · linarith
                    · rw [mul_zero]; linarith [bipDens_nonneg (pairRel S β) (cluster S u) (cluster S v)]
                _ = (S.ℓ : ℝ) * dS_min := by simp
            · have h0 : ∑ q, W q * (if u ≠ v ∧ bipDens (pairRel S (pickColor S.hℓ q u v none)) (cluster S u) (cluster S v) < dS_min
                  then (1 : ℝ) else 0) = 0 :=
                Finset.sum_eq_zero fun q _ => by simp [huv]
              rw [h0]
              exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt hdS)
        _ = (S.t : ℝ) ^ 2 * (S.ℓ : ℝ) * dS_min := by simp [pow_two, mul_assoc]
    have hfactor : ∑ q, W q * (((badFreePairs dS_min q).card : ℝ) / (S.t : ℝ) ^ 2 * ((P.t * R_ram : ℕ) : ℝ) ^ 2) =
        (∑ q, W q * ((badFreePairs dS_min q).card : ℝ)) / (S.t : ℝ) ^ 2 * ((P.t * R_ram : ℕ) : ℝ) ^ 2 := by
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hfactor]
    calc (∑ q, W q * ((badFreePairs dS_min q).card : ℝ)) / (S.t : ℝ) ^ 2 * ((P.t * R_ram : ℕ) : ℝ) ^ 2
        ≤ ((S.t : ℝ) ^ 2 * (S.ℓ : ℝ) * dS_min) / (S.t : ℝ) ^ 2 * ((P.t * R_ram : ℕ) : ℝ) ^ 2 := by
          gcongr
      _ = ((P.t * R_ram : ℕ) : ℝ) ^ 2 * (S.ℓ : ℝ) * dS_min := by
          field_simp [ne_of_gt hSt_pos]
  -- Part 2: badFineTriples
  let badS := badBipPairs S.vcol S.pcol ε_p
  have hpart2 : ∑ q : ChoiceIdx S.t P.ℓ → Fin S.ℓ,
      W q * (((badFineTriples R H dP_min dS_min ε_p ε_S q).card : ℝ) / (S.t : ℝ) ^ 3 * ((P.t * R_ram : ℕ) : ℝ) ^ 3) ≤
      8 * ((P.t * R_ram : ℕ) : ℝ) ^ 3 * ((P.ℓ + 1 : ℕ) : ℝ) ^ 3 * (2 / dP_min) ^ 3 *
        (ε_S + 10 * (S.ℓ : ℝ) ^ 3 * ε_p) := by
    have hcard_le : ∀ q, ((badFineTriples R H dP_min dS_min ε_p ε_S q).card : ℝ) ≤
        ∑ l1 : Option (Fin P.ℓ), ∑ l2 : Option (Fin P.ℓ), ∑ l3 : Option (Fin P.ℓ),
        ∑ u : Fin S.t, ∑ v : Fin S.t, ∑ w : Fin S.t,
          if u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ (u, v) ∉ badS ∧ (u, w) ∉ badS ∧ (v, w) ∉ badS ∧
             (∀ α, l1 = some α → GoodPair R q dP_min dS_min ε_p u v α) ∧
             (∀ α, l2 = some α → GoodPair R q dP_min dS_min ε_p u w α) ∧
             (∀ α, l3 = some α → GoodPair R q dP_min dS_min ε_p v w α) ∧
             ¬ IsTriadReg H
               (pairRel S (pickColor S.hℓ q u v l1))
               (pairRel S (pickColor S.hℓ q u w l2))
               (pairRel S (pickColor S.hℓ q v w l3))
               (cluster S u) (cluster S v) (cluster S w) ε_S
          then (1 : ℝ) else 0 := by
      intro q
      unfold badFineTriples
      rw [Finset.card_filter]
      push_cast
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hswap_l :
          (∑ l1 : Option (Fin P.ℓ), ∑ l2 : Option (Fin P.ℓ), ∑ l3 : Option (Fin P.ℓ),
           ∑ u : Fin S.t, ∑ v : Fin S.t, ∑ w : Fin S.t,
            (if u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ (u, v) ∉ badS ∧ (u, w) ∉ badS ∧ (v, w) ∉ badS ∧
                (∀ α, l1 = some α → GoodPair R q dP_min dS_min ε_p u v α) ∧
                (∀ α, l2 = some α → GoodPair R q dP_min dS_min ε_p u w α) ∧
                (∀ α, l3 = some α → GoodPair R q dP_min dS_min ε_p v w α) ∧
                ¬ IsTriadReg H
                  (pairRel S (pickColor S.hℓ q u v l1))
                  (pairRel S (pickColor S.hℓ q u w l2))
                  (pairRel S (pickColor S.hℓ q v w l3))
                  (cluster S u) (cluster S v) (cluster S w) ε_S
             then (1 : ℝ) else 0)) =
          ∑ u : Fin S.t, ∑ v : Fin S.t, ∑ w : Fin S.t,
          ∑ l1 : Option (Fin P.ℓ), ∑ l2 : Option (Fin P.ℓ), ∑ l3 : Option (Fin P.ℓ),
            if u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ (u, v) ∉ badS ∧ (u, w) ∉ badS ∧ (v, w) ∉ badS ∧
               (∀ α, l1 = some α → GoodPair R q dP_min dS_min ε_p u v α) ∧
               (∀ α, l2 = some α → GoodPair R q dP_min dS_min ε_p u w α) ∧
               (∀ α, l3 = some α → GoodPair R q dP_min dS_min ε_p v w α) ∧
               ¬ IsTriadReg H
                 (pairRel S (pickColor S.hℓ q u v l1))
                 (pairRel S (pickColor S.hℓ q u w l2))
                 (pairRel S (pickColor S.hℓ q v w l3))
                 (cluster S u) (cluster S v) (cluster S w) ε_S
            then (1 : ℝ) else 0 := by
        trans ∑ l : Option (Fin P.ℓ) × Option (Fin P.ℓ) × Option (Fin P.ℓ),
            ∑ t : Fin S.t × Fin S.t × Fin S.t,
              if t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
                 (t.1, t.2.1) ∉ badS ∧ (t.1, t.2.2) ∉ badS ∧ (t.2.1, t.2.2) ∉ badS ∧
                 (∀ α, l.1 = some α → GoodPair R q dP_min dS_min ε_p t.1 t.2.1 α) ∧
                 (∀ α, l.2.1 = some α → GoodPair R q dP_min dS_min ε_p t.1 t.2.2 α) ∧
                 (∀ α, l.2.2 = some α → GoodPair R q dP_min dS_min ε_p t.2.1 t.2.2 α) ∧
                 ¬ IsTriadReg H
                   (pairRel S (pickColor S.hℓ q t.1 t.2.1 l.1))
                   (pairRel S (pickColor S.hℓ q t.1 t.2.2 l.2.1))
                   (pairRel S (pickColor S.hℓ q t.2.1 t.2.2 l.2.2))
                   (cluster S t.1) (cluster S t.2.1) (cluster S t.2.2) ε_S
              then (1 : ℝ) else 0
        · simp only [Fintype.sum_prod_type]
        · rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]
      rw [hswap_l]
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => ?_
      split_ifs with hcond
      · rcases hcond with ⟨huv, huw, hvw, hb1, hb2, hb3, l1, l2, l3, hg1, hg2, hg3, hirr⟩
        have hmem : (1 : ℝ) ≤ ∑ l1' : Option (Fin P.ℓ), ∑ l2' : Option (Fin P.ℓ), ∑ l3' : Option (Fin P.ℓ),
            if u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ (u, v) ∉ badS ∧ (u, w) ∉ badS ∧ (v, w) ∉ badS ∧
               (∀ α, l1' = some α → GoodPair R q dP_min dS_min ε_p u v α) ∧
               (∀ α, l2' = some α → GoodPair R q dP_min dS_min ε_p u w α) ∧
               (∀ α, l3' = some α → GoodPair R q dP_min dS_min ε_p v w α) ∧
               ¬ IsTriadReg H
                 (pairRel S (pickColor S.hℓ q u v l1'))
                 (pairRel S (pickColor S.hℓ q u w l2'))
                 (pairRel S (pickColor S.hℓ q v w l3'))
                 (cluster S u) (cluster S v) (cluster S w) ε_S
            then (1 : ℝ) else 0 := by
          have h1 := Finset.single_le_sum (f := fun l1' : Option (Fin P.ℓ) =>
              ∑ l2' : Option (Fin P.ℓ), ∑ l3' : Option (Fin P.ℓ),
                if u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ (u, v) ∉ badS ∧ (u, w) ∉ badS ∧ (v, w) ∉ badS ∧
                   (∀ α, l1' = some α → GoodPair R q dP_min dS_min ε_p u v α) ∧
                   (∀ α, l2' = some α → GoodPair R q dP_min dS_min ε_p u w α) ∧
                   (∀ α, l3' = some α → GoodPair R q dP_min dS_min ε_p v w α) ∧
                   ¬ IsTriadReg H
                     (pairRel S (pickColor S.hℓ q u v l1'))
                     (pairRel S (pickColor S.hℓ q u w l2'))
                     (pairRel S (pickColor S.hℓ q v w l3'))
                     (cluster S u) (cluster S v) (cluster S w) ε_S
                then (1 : ℝ) else 0)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
            (Finset.mem_univ l1)
          have h2 := Finset.single_le_sum (f := fun l2' : Option (Fin P.ℓ) =>
              ∑ l3' : Option (Fin P.ℓ),
                if u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ (u, v) ∉ badS ∧ (u, w) ∉ badS ∧ (v, w) ∉ badS ∧
                   (∀ α, l1 = some α → GoodPair R q dP_min dS_min ε_p u v α) ∧
                   (∀ α, l2' = some α → GoodPair R q dP_min dS_min ε_p u w α) ∧
                   (∀ α, l3' = some α → GoodPair R q dP_min dS_min ε_p v w α) ∧
                   ¬ IsTriadReg H
                     (pairRel S (pickColor S.hℓ q u v l1))
                     (pairRel S (pickColor S.hℓ q u w l2'))
                     (pairRel S (pickColor S.hℓ q v w l3'))
                     (cluster S u) (cluster S v) (cluster S w) ε_S
                then (1 : ℝ) else 0)
            (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
            (Finset.mem_univ l2)
          have h3 := Finset.single_le_sum (f := fun l3' : Option (Fin P.ℓ) =>
              if u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ (u, v) ∉ badS ∧ (u, w) ∉ badS ∧ (v, w) ∉ badS ∧
                 (∀ α, l1 = some α → GoodPair R q dP_min dS_min ε_p u v α) ∧
                 (∀ α, l2 = some α → GoodPair R q dP_min dS_min ε_p u w α) ∧
                 (∀ α, l3' = some α → GoodPair R q dP_min dS_min ε_p v w α) ∧
                 ¬ IsTriadReg H
                   (pairRel S (pickColor S.hℓ q u v l1))
                   (pairRel S (pickColor S.hℓ q u w l2))
                   (pairRel S (pickColor S.hℓ q v w l3'))
                   (cluster S u) (cluster S v) (cluster S w) ε_S
              then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num)
            (Finset.mem_univ l3)
          have h3eq : (if u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ (u, v) ∉ badS ∧ (u, w) ∉ badS ∧ (v, w) ∉ badS ∧
                 (∀ α, l1 = some α → GoodPair R q dP_min dS_min ε_p u v α) ∧
                 (∀ α, l2 = some α → GoodPair R q dP_min dS_min ε_p u w α) ∧
                 (∀ α, l3 = some α → GoodPair R q dP_min dS_min ε_p v w α) ∧
                 ¬ IsTriadReg H
                   (pairRel S (pickColor S.hℓ q u v l1))
                   (pairRel S (pickColor S.hℓ q u w l2))
                   (pairRel S (pickColor S.hℓ q v w l3))
                   (cluster S u) (cluster S v) (cluster S w) ε_S
              then (1 : ℝ) else 0) = 1 :=
            if_pos ⟨huv, huw, hvw, hb1, hb2, hb3, hg1, hg2, hg3, hirr⟩
          linarith
        exact hmem
      · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    -- Sum exp_F3_pt over l1, l2, l3, u, v, w
    have hsum_triples : ∑ q : ChoiceIdx S.t P.ℓ → Fin S.ℓ,
        W q * ((badFineTriples R H dP_min dS_min ε_p ε_S q).card : ℝ) ≤
        ((P.ℓ + 1 : ℕ) : ℝ) ^ 3 * (2 / dP_min) ^ 3 * (8 * (S.t : ℝ) ^ 3) *
          (ε_S + 10 * (S.ℓ : ℝ) ^ 3 * ε_p) := by
      have h1 : ∑ q, W q * ((badFineTriples R H dP_min dS_min ε_p ε_S q).card : ℝ) ≤
          ∑ l1 : Option (Fin P.ℓ), ∑ l2 : Option (Fin P.ℓ), ∑ l3 : Option (Fin P.ℓ),
          ∑ u : Fin S.t, ∑ v : Fin S.t, ∑ w : Fin S.t,
          ∑ q, W q *
            (if u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ (u, v) ∉ badS ∧ (u, w) ∉ badS ∧ (v, w) ∉ badS ∧
                (∀ α, l1 = some α → GoodPair R q dP_min dS_min ε_p u v α) ∧
                (∀ α, l2 = some α → GoodPair R q dP_min dS_min ε_p u w α) ∧
                (∀ α, l3 = some α → GoodPair R q dP_min dS_min ε_p v w α) ∧
                ¬ IsTriadReg H
                  (pairRel S (pickColor S.hℓ q u v l1))
                  (pairRel S (pickColor S.hℓ q u w l2))
                  (pairRel S (pickColor S.hℓ q v w l3))
                  (cluster S u) (cluster S v) (cluster S w) ε_S
             then (1 : ℝ) else 0) := by
        refine le_trans (Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hcard_le q)
            (prodWeight_nonneg (coordWeight_nonneg R) q))
          (le_of_eq (sum_sum6_mul W _))
      have h2 : ∑ u : Fin S.t, ∑ v : Fin S.t, ∑ w : Fin S.t,
          ∑ β1 : Fin S.ℓ, ∑ β2 : Fin S.ℓ, ∑ β3 : Fin S.ℓ,
            ((if IsTriadReg H (pairRel S β1) (pairRel S β2) (pairRel S β3)
                (cluster S u) (cluster S v) (cluster S w) ε_S
              then 0 else cellTriples S u v w β1 β2 β3) +
             10 * ε_p * ((cluster S u).card : ℝ) * ((cluster S v).card : ℝ) * ((cluster S w).card : ℝ)) ≤
          (ε_S + 10 * (S.ℓ : ℝ) ^ 3 * ε_p) * (n : ℝ) ^ 3 := by
        rw [sum6_add]
        have ha : (∑ u : Fin S.t, ∑ v : Fin S.t, ∑ w : Fin S.t,
            ∑ β1 : Fin S.ℓ, ∑ β2 : Fin S.ℓ, ∑ β3 : Fin S.ℓ,
              if IsTriadReg H (pairRel S β1) (pairRel S β2) (pairRel S β3)
                (cluster S u) (cluster S v) (cluster S w) ε_S
              then 0 else cellTriples S u v w β1 β2 β3) ≤ ε_S * (n : ℝ) ^ 3 := hirreg
        have hb : (∑ u : Fin S.t, ∑ v : Fin S.t, ∑ w : Fin S.t,
            ∑ _β1 : Fin S.ℓ, ∑ _β2 : Fin S.ℓ, ∑ _β3 : Fin S.ℓ,
              10 * ε_p * ((cluster S u).card : ℝ) * ((cluster S v).card : ℝ) * ((cluster S w).card : ℝ)) =
            10 * (S.ℓ : ℝ) ^ 3 * ε_p * (n : ℝ) ^ 3 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          calc ∑ u : Fin S.t, ∑ v : Fin S.t, ∑ w : Fin S.t,
                  (S.ℓ : ℝ) * ((S.ℓ : ℝ) * ((S.ℓ : ℝ) *
                    (10 * ε_p * ((cluster S u).card : ℝ) * ((cluster S v).card : ℝ) * ((cluster S w).card : ℝ))))
              = (10 * (S.ℓ : ℝ) ^ 3 * ε_p) *
                  ((∑ u : Fin S.t, ((cluster S u).card : ℝ)) *
                   (∑ v : Fin S.t, ((cluster S v).card : ℝ)) *
                   (∑ w : Fin S.t, ((cluster S w).card : ℝ))) := by
                simp only [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => by ring
            _ = 10 * (S.ℓ : ℝ) ^ 3 * ε_p * (n : ℝ) ^ 3 := by
                rw [show ∑ u : Fin S.t, ((cluster S u).card : ℝ) = (n : ℝ) from sum_vCluster_card_real S.vcol]
                ring
        rw [hb]
        calc _ ≤ ε_S * (n : ℝ) ^ 3 + 10 * (S.ℓ : ℝ) ^ 3 * ε_p * (n : ℝ) ^ 3 := add_le_add ha (le_refl _)
          _ = (ε_S + 10 * (S.ℓ : ℝ) ^ 3 * ε_p) * (n : ℝ) ^ 3 := by ring
      calc _ ≤ ∑ l1 : Option (Fin P.ℓ), ∑ l2 : Option (Fin P.ℓ), ∑ l3 : Option (Fin P.ℓ),
              ∑ u : Fin S.t, ∑ v : Fin S.t, ∑ w : Fin S.t,
                (2 / dP_min) ^ 3 * (8 * (S.t : ℝ) ^ 3 / (n : ℝ) ^ 3) *
                  ∑ β1 : Fin S.ℓ, ∑ β2 : Fin S.ℓ, ∑ β3 : Fin S.ℓ,
                    ((if IsTriadReg H (pairRel S β1) (pairRel S β2) (pairRel S β3)
                        (cluster S u) (cluster S v) (cluster S w) ε_S
                      then 0 else cellTriples S u v w β1 β2 β3) +
                     10 * ε_p * ((cluster S u).card : ℝ) * ((cluster S v).card : ℝ) * ((cluster S w).card : ℝ)) :=
            le_trans h1 (Finset.sum_le_sum fun l1 _ => Finset.sum_le_sum fun l2 _ =>
              Finset.sum_le_sum fun l3 _ => Finset.sum_le_sum fun u _ =>
              Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ =>
              exp_F3_pt hTriCount R heqS hn H hdP hdP1 hεp_nn l1 l2 l3 u v w)
        _ ≤ ∑ _l1 : Option (Fin P.ℓ), ∑ _l2 : Option (Fin P.ℓ), ∑ _l3 : Option (Fin P.ℓ),
              ((2 / dP_min) ^ 3 * (8 * (S.t : ℝ) ^ 3 / (n : ℝ) ^ 3) *
                ((ε_S + 10 * (S.ℓ : ℝ) ^ 3 * ε_p) * (n : ℝ) ^ 3)) := by
            refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
            rw [Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm]
            rw [Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm, ← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((P.ℓ + 1 : ℕ) : ℝ) ^ 3 * (2 / dP_min) ^ 3 * (8 * (S.t : ℝ) ^ 3) *
              (ε_S + 10 * (S.ℓ : ℝ) ^ 3 * ε_p) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
            field_simp [ne_of_gt hn_pos, ne_of_gt hdP] <;> ring
    have hfactor : ∑ q, W q * (((badFineTriples R H dP_min dS_min ε_p ε_S q).card : ℝ) / (S.t : ℝ) ^ 3 * ((P.t * R_ram : ℕ) : ℝ) ^ 3) =
        (∑ q, W q * ((badFineTriples R H dP_min dS_min ε_p ε_S q).card : ℝ)) / (S.t : ℝ) ^ 3 * ((P.t * R_ram : ℕ) : ℝ) ^ 3 := by
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hfactor]
    calc (∑ q, W q * ((badFineTriples R H dP_min dS_min ε_p ε_S q).card : ℝ)) / (S.t : ℝ) ^ 3 * ((P.t * R_ram : ℕ) : ℝ) ^ 3
        ≤ (((P.ℓ + 1 : ℕ) : ℝ) ^ 3 * (2 / dP_min) ^ 3 * (8 * (S.t : ℝ) ^ 3) *
            (ε_S + 10 * (S.ℓ : ℝ) ^ 3 * ε_p)) / (S.t : ℝ) ^ 3 * ((P.t * R_ram : ℕ) : ℝ) ^ 3 := by
          gcongr
      _ = 8 * ((P.t * R_ram : ℕ) : ℝ) ^ 3 * ((P.ℓ + 1 : ℕ) : ℝ) ^ 3 * (2 / dP_min) ^ 3 *
            (ε_S + 10 * (S.ℓ : ℝ) ^ 3 * ε_p) := by
          field_simp [ne_of_gt hSt_pos, ne_of_gt hdP] <;> ring
  linarith

/- Section 5: Stage C - Supersaturation and Multipartite Ramsey -/

private abbrev RamseyStmt : Prop :=
  ∀ (T C : ℕ), 0 < C → ∃ R : ℕ, 4 ≤ R ∧ ∀ m ≥ R,
    ∀ (col3 : Fin T → Fin m → Fin m → Fin m → Fin C)
      (col21 : Fin T → Fin T → Fin m → Fin m → Fin m → Fin C)
      (col111 : Fin T → Fin T → Fin T → Fin m → Fin m → Fin m → Fin C)
      (col2 : Fin T → Fin T → Fin m → Fin m → Fin C),
    ∃ (s : Fin T → Fin 4 → Fin m) (c3 : Fin T → Fin C) (c21 : Fin T → Fin T → Fin C)
      (c111 : Fin T → Fin T → Fin T → Fin C) (c2 : Fin T → Fin T → Fin C),
      (∀ a, StrictMono (s a)) ∧
      (∀ a (i j k : Fin 4), i < j → j < k → col3 a (s a i) (s a j) (s a k) = c3 a) ∧
      (∀ a b, a ≠ b → ∀ (i j k : Fin 4), i < j → col21 a b (s a i) (s a j) (s b k) = c21 a b) ∧
      (∀ a b c, a ≠ b → a ≠ c → b ≠ c → ∀ (i j k : Fin 4),
        col111 a b c (s a i) (s b j) (s c k) = c111 a b c) ∧
      (∀ a b (i j : Fin 4), (a ≠ b ∨ i < j) → col2 a b (s a i) (s b j) = c2 a b)

private abbrev SupersatStmt : Prop :=
  ∀ (T R : ℕ), 1 ≤ R → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ m0 : ℕ, ∀ m ≥ m0,
    ∀ Hbad : Finset (Fin T → Fin m), ε * (m : ℝ) ^ T ≤ (Hbad.card : ℝ) →
      c * ((m.choose R : ℝ) ^ T) ≤
        (((Finset.univ : Finset (Fin T → Finset (Fin m))).filter
          (fun Y => (∀ a, (Y a).card = R) ∧
            ∀ f : Fin T → Fin m, (∀ a, f a ∈ Y a) → f ∈ Hbad)).card : ℝ)

private def ramseyColorCount (ℓ : ℕ) : ℕ :=
  max (max (Fintype.card (Fin 3)) (Fintype.card (Option (Fin ℓ) × Option (Fin ℓ) → Fin 3)))
      (max (Fintype.card (Option (Fin ℓ) × Option (Fin ℓ) × Option (Fin ℓ) → Fin 3))
           (Fintype.card (Fin ℓ → Bool)))

private lemma ramseyColorCount_pos (ℓ : ℕ) : 0 < ramseyColorCount ℓ := by
  unfold ramseyColorCount
  have h1 : 0 < Fintype.card (Fin 3) := by simp
  exact lt_of_lt_of_le h1 (le_trans (le_max_left _ _) (le_max_left _ _))

private lemma pair_bad_Y_bound {n : ℕ} {S P : Partition3 n} {R : Refines S P} {m R_ram : ℕ}
    (hsub : IsSubdiv S P R m) (hR4 : 4 ≤ R_ram) (hRm : R_ram ≤ m)
    (idxOf : Fin S.t → Fin m)
    (hpair_inj : ∀ u v : Fin S.t, (R.vproj u, idxOf u) = (R.vproj v, idxOf v) → u = v)
    (B : Finset (Fin S.t × Fin S.t)) :
    (((Finset.univ : Finset (Fin P.t → Finset (Fin m))).filter
      (fun Y => (∀ a, (Y a).card = R_ram) ∧
        ∃ p ∈ B, p.1 ≠ p.2 ∧ idxOf p.1 ∈ Y (R.vproj p.1) ∧ idxOf p.2 ∈ Y (R.vproj p.2))).card : ℝ) ≤
    (B.card : ℝ) / (S.t : ℝ) ^ 2 * ((P.t * R_ram : ℕ) : ℝ) ^ 2 * ((m.choose R_ram : ℝ) ^ P.t) := by
  have hm : 0 < m := lt_of_lt_of_le (by omega) hRm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hPt_pos : (0 : ℝ) < (P.t : ℝ) := Nat.cast_pos.mpr P.ht
  let S_Y := (Finset.univ : Finset (Fin P.t → Finset (Fin m))).filter
    (fun Y => (∀ a, (Y a).card = R_ram) ∧
      ∃ p ∈ B, p.1 ≠ p.2 ∧ idxOf p.1 ∈ Y (R.vproj p.1) ∧ idxOf p.2 ∈ Y (R.vproj p.2))
  let Fib (p : Fin S.t × Fin S.t) := (Finset.univ : Finset (Fin P.t → Finset (Fin m))).filter
    (fun Y => (∀ a, (Y a).card = R_ram) ∧ idxOf p.1 ∈ Y (R.vproj p.1) ∧ idxOf p.2 ∈ Y (R.vproj p.2))
  have hsub_u : S_Y ⊆ (B.filter (fun p => p.1 ≠ p.2)).biUnion Fib := by
    intro Y hY
    simp only [S_Y, Finset.mem_filter, Finset.mem_univ, true_and] at hY
    rcases hY with ⟨hcard, p, hpB, hpne, h1, h2⟩
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpB, hpne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard, h1, h2⟩⟩
  have hcard_le : (S_Y.card : ℝ) ≤ ∑ p ∈ B.filter (fun p => p.1 ≠ p.2), ((Fib p).card : ℝ) := by
    have hnat := le_trans (Finset.card_le_card hsub_u) Finset.card_biUnion_le
    exact_mod_cast hnat
  have hper_p : ∀ p ∈ B.filter (fun p => p.1 ≠ p.2),
      ((Fib p).card : ℝ) ≤ ((R_ram : ℝ) / (m : ℝ)) ^ 2 * ((m.choose R_ram : ℝ) ^ P.t) := by
    intro p hp
    have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    let A : Finset (Fin P.t × Fin m) := {(R.vproj p.1, idxOf p.1), (R.vproj p.2, idxOf p.2)}
    have hne_pair : (R.vproj p.1, idxOf p.1) ≠ (R.vproj p.2, idxOf p.2) :=
      fun h => hpne (hpair_inj p.1 p.2 h)
    have hAcard : A.card = 2 := by simp [A, Finset.card_insert_of_notMem, hne_pair]
    have hFeq : Fib p = (Finset.univ : Finset (Fin P.t → Finset (Fin m))).filter
        (fun Y => (∀ a, (Y a).card = R_ram) ∧ ∀ q ∈ A, q.2 ∈ Y q.1) := by
      ext Y; simp [Fib, A]
    rw [hFeq]
    have hb := card_Y_containing_finset hRm hm A (by omega)
    rwa [hAcard] at hb
  calc (S_Y.card : ℝ)
      ≤ ∑ p ∈ B.filter (fun p => p.1 ≠ p.2), ((Fib p).card : ℝ) := hcard_le
    _ ≤ ∑ _p ∈ B.filter (fun p => p.1 ≠ p.2), (((R_ram : ℝ) / (m : ℝ)) ^ 2 * ((m.choose R_ram : ℝ) ^ P.t)) :=
        Finset.sum_le_sum hper_p
    _ = ((B.filter (fun p => p.1 ≠ p.2)).card : ℝ) * (((R_ram : ℝ) / (m : ℝ)) ^ 2 * ((m.choose R_ram : ℝ) ^ P.t)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (B.card : ℝ) * (((R_ram : ℝ) / (m : ℝ)) ^ 2 * ((m.choose R_ram : ℝ) ^ P.t)) := by
        have hc : ((B.filter (fun p => p.1 ≠ p.2)).card : ℝ) ≤ (B.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
        exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (B.card : ℝ) / (S.t : ℝ) ^ 2 * ((P.t * R_ram : ℕ) : ℝ) ^ 2 * ((m.choose R_ram : ℝ) ^ P.t) := by
        have hSt_eq : (S.t : ℝ) = (P.t : ℝ) * (m : ℝ) := by exact_mod_cast hsub.1
        push_cast
        rw [hSt_eq]
        field_simp [ne_of_gt hm_pos, ne_of_gt hPt_pos]

private lemma triple_bad_Y_bound {n : ℕ} {S P : Partition3 n} {R : Refines S P} {m R_ram : ℕ}
    (hsub : IsSubdiv S P R m) (hR4 : 4 ≤ R_ram) (hRm : R_ram ≤ m)
    (idxOf : Fin S.t → Fin m)
    (hpair_inj : ∀ u v : Fin S.t, (R.vproj u, idxOf u) = (R.vproj v, idxOf v) → u = v)
    (B : Finset (Fin S.t × Fin S.t × Fin S.t)) :
    (((Finset.univ : Finset (Fin P.t → Finset (Fin m))).filter
      (fun Y => (∀ a, (Y a).card = R_ram) ∧
        ∃ t ∈ B, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
          idxOf t.1 ∈ Y (R.vproj t.1) ∧ idxOf t.2.1 ∈ Y (R.vproj t.2.1) ∧
          idxOf t.2.2 ∈ Y (R.vproj t.2.2))).card : ℝ) ≤
    (B.card : ℝ) / (S.t : ℝ) ^ 3 * ((P.t * R_ram : ℕ) : ℝ) ^ 3 * ((m.choose R_ram : ℝ) ^ P.t) := by
  have hm : 0 < m := lt_of_lt_of_le (by omega) hRm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hPt_pos : (0 : ℝ) < (P.t : ℝ) := Nat.cast_pos.mpr P.ht
  let S_Y := (Finset.univ : Finset (Fin P.t → Finset (Fin m))).filter
    (fun Y => (∀ a, (Y a).card = R_ram) ∧
      ∃ t ∈ B, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
        idxOf t.1 ∈ Y (R.vproj t.1) ∧ idxOf t.2.1 ∈ Y (R.vproj t.2.1) ∧
        idxOf t.2.2 ∈ Y (R.vproj t.2.2))
  let Fib (t : Fin S.t × Fin S.t × Fin S.t) := (Finset.univ : Finset (Fin P.t → Finset (Fin m))).filter
    (fun Y => (∀ a, (Y a).card = R_ram) ∧ idxOf t.1 ∈ Y (R.vproj t.1) ∧
      idxOf t.2.1 ∈ Y (R.vproj t.2.1) ∧ idxOf t.2.2 ∈ Y (R.vproj t.2.2))
  let B' := B.filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
  have hsub_u : S_Y ⊆ B'.biUnion Fib := by
    intro Y hY
    simp only [S_Y, Finset.mem_filter, Finset.mem_univ, true_and] at hY
    rcases hY with ⟨hcard, t, htB, h12, h13, h23, m1, m2, m3⟩
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨htB, h12, h13, h23⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard, m1, m2, m3⟩⟩
  have hcard_le : (S_Y.card : ℝ) ≤ ∑ t ∈ B', ((Fib t).card : ℝ) := by
    have hnat := le_trans (Finset.card_le_card hsub_u) Finset.card_biUnion_le
    exact_mod_cast hnat
  have hper_t : ∀ t ∈ B',
      ((Fib t).card : ℝ) ≤ ((R_ram : ℝ) / (m : ℝ)) ^ 3 * ((m.choose R_ram : ℝ) ^ P.t) := by
    intro t ht
    rcases (Finset.mem_filter.mp ht).2 with ⟨h12, h13, h23⟩
    let A : Finset (Fin P.t × Fin m) :=
      {(R.vproj t.1, idxOf t.1), (R.vproj t.2.1, idxOf t.2.1), (R.vproj t.2.2, idxOf t.2.2)}
    have hp12 : (R.vproj t.1, idxOf t.1) ≠ (R.vproj t.2.1, idxOf t.2.1) := fun h => h12 (hpair_inj _ _ h)
    have hp13 : (R.vproj t.1, idxOf t.1) ≠ (R.vproj t.2.2, idxOf t.2.2) := fun h => h13 (hpair_inj _ _ h)
    have hp23 : (R.vproj t.2.1, idxOf t.2.1) ≠ (R.vproj t.2.2, idxOf t.2.2) := fun h => h23 (hpair_inj _ _ h)
    have hAcard : A.card = 3 := by simp [A, Finset.card_insert_of_notMem, hp12, hp13, hp23]
    have hFeq : Fib t = (Finset.univ : Finset (Fin P.t → Finset (Fin m))).filter
        (fun Y => (∀ a, (Y a).card = R_ram) ∧ ∀ q ∈ A, q.2 ∈ Y q.1) := by
      ext Y; simp [Fib, A]
    rw [hFeq]
    have hb := card_Y_containing_finset hRm hm A (by omega)
    rwa [hAcard] at hb
  calc (S_Y.card : ℝ)
      ≤ ∑ t ∈ B', ((Fib t).card : ℝ) := hcard_le
    _ ≤ ∑ _t ∈ B', (((R_ram : ℝ) / (m : ℝ)) ^ 3 * ((m.choose R_ram : ℝ) ^ P.t)) :=
        Finset.sum_le_sum hper_t
    _ = (B'.card : ℝ) * (((R_ram : ℝ) / (m : ℝ)) ^ 3 * ((m.choose R_ram : ℝ) ^ P.t)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (B.card : ℝ) * (((R_ram : ℝ) / (m : ℝ)) ^ 3 * ((m.choose R_ram : ℝ) ^ P.t)) := by
        have hc : (B'.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
        exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (B.card : ℝ) / (S.t : ℝ) ^ 3 * ((P.t * R_ram : ℕ) : ℝ) ^ 3 * ((m.choose R_ram : ℝ) ^ P.t) := by
        have hSt_eq : (S.t : ℝ) = (P.t : ℝ) * (m : ℝ) := by exact_mod_cast hsub.1
        push_cast
        rw [hSt_eq]
        field_simp [ne_of_gt hm_pos, ne_of_gt hPt_pos]

private lemma exists_good_Y {n : ℕ} {S P : Partition3 n} {R : Refines S P} {m R_ram : ℕ}
    (hsub : IsSubdiv S P R m) (hR4 : 4 ≤ R_ram) (hRm : R_ram ≤ m)
    (H : Fin n → Fin n → Fin n → Bool)
    {dP_min dS_min ε_p ε_p_P ε_S c_sup A1 A2 : ℝ}
    (hc_sup : 0 < c_sup) (hA1 : 0 < A1) (hA2 : 0 < A2)
    (q0 : ChoiceIdx S.t P.ℓ → Fin S.ℓ)
    (hF1 : (1 / (m : ℝ) ^ P.t) * ∑ x : Fin P.t → Fin m, lossOf hsub dP_min dS_min ε_p q0 x < A1)
    (hF2 : (1 / (m : ℝ) ^ P.t) * ∑ x : Fin P.t → Fin m, devOf hsub H dP_min dS_min ε_p ε_p_P q0 x < A2)
    (hbadS_Y : ((badBipPairs S.vcol S.pcol ε_p).card : ℝ) / (S.t : ℝ) ^ 2 * ((P.t * R_ram : ℕ) : ℝ) ^ 2 < c_sup / 4)
    (hF3 : ((badFreePairs dS_min q0).card : ℝ) / (S.t : ℝ) ^ 2 * ((P.t * R_ram : ℕ) : ℝ) ^ 2 +
      ((badFineTriples R H dP_min dS_min ε_p ε_S q0).card : ℝ) / (S.t : ℝ) ^ 3 * ((P.t * R_ram : ℕ) : ℝ) ^ 3 <
      c_sup / 4)
    (hsup_m : ∀ Hgood : Finset (Fin P.t → Fin m),
      (1 / 2 : ℝ) * (m : ℝ) ^ P.t ≤ (Hgood.card : ℝ) →
      c_sup * ((m.choose R_ram : ℝ) ^ P.t) ≤
        (((Finset.univ : Finset (Fin P.t → Finset (Fin m))).filter
          (fun Y => (∀ a, (Y a).card = R_ram) ∧
            ∀ f : Fin P.t → Fin m, (∀ a, f a ∈ Y a) → f ∈ Hgood)).card : ℝ)) :
    ∃ Y0 : Fin P.t → Finset (Fin m),
      (∀ a, (Y0 a).card = R_ram) ∧
      (∀ f : Fin P.t → Fin m, (∀ a, f a ∈ Y0 a) →
        lossOf hsub dP_min dS_min ε_p q0 f ≤ 4 * A1 ∧
        devOf hsub H dP_min dS_min ε_p ε_p_P q0 f ≤ 4 * A2) ∧
      (∀ a b : Fin P.t, ∀ i ∈ Y0 a, ∀ j ∈ Y0 b,
        subClOf hsub a i ≠ subClOf hsub b j →
        (subClOf hsub a i, subClOf hsub b j) ∉ badBipPairs S.vcol S.pcol ε_p ∧
        (subClOf hsub a i, subClOf hsub b j) ∉ badFreePairs dS_min q0) ∧
      (∀ a b c : Fin P.t, ∀ i ∈ Y0 a, ∀ j ∈ Y0 b, ∀ k ∈ Y0 c,
        subClOf hsub a i ≠ subClOf hsub b j →
        subClOf hsub a i ≠ subClOf hsub c k →
        subClOf hsub b j ≠ subClOf hsub c k →
        (subClOf hsub a i, subClOf hsub b j, subClOf hsub c k) ∉
          badFineTriples R H dP_min dS_min ε_p ε_S q0) := by
  have hm : 0 < m := lt_of_lt_of_le (by omega) hRm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hSt_pos : (0 : ℝ) < (S.t : ℝ) := Nat.cast_pos.mpr S.ht
  have hchoose_pos : (0 : ℝ) < (m.choose R_ram : ℝ) ^ P.t := by
    have h1 : 0 < m.choose R_ram := Nat.choose_pos hRm
    positivity
  -- Step 1: Markov on Hgood
  let Hgood : Finset (Fin P.t → Fin m) :=
    Finset.univ.filter (fun x =>
      lossOf hsub dP_min dS_min ε_p q0 x ≤ 4 * A1 ∧
      devOf hsub H dP_min dS_min ε_p ε_p_P q0 x ≤ 4 * A2)
  have hHgood : (1 / 2 : ℝ) * (m : ℝ) ^ P.t ≤ (Hgood.card : ℝ) := by
    let B1 := (Finset.univ : Finset (Fin P.t → Fin m)).filter
      (fun x => 4 * A1 < lossOf hsub dP_min dS_min ε_p q0 x)
    let B2 := (Finset.univ : Finset (Fin P.t → Fin m)).filter
      (fun x => 4 * A2 < devOf hsub H dP_min dS_min ε_p ε_p_P q0 x)
    have hB1 : (B1.card : ℝ) < (1 / 4) * (m : ℝ) ^ P.t := by
      have hsum : (B1.card : ℝ) * (4 * A1) ≤ ∑ x : Fin P.t → Fin m, lossOf hsub dP_min dS_min ε_p q0 x := by
        calc (B1.card : ℝ) * (4 * A1)
            = ∑ _x ∈ B1, (4 * A1) := by simp
          _ ≤ ∑ x ∈ B1, lossOf hsub dP_min dS_min ε_p q0 x :=
              Finset.sum_le_sum fun x hx => le_of_lt (Finset.mem_filter.mp hx).2
          _ ≤ ∑ x : Fin P.t → Fin m, lossOf hsub dP_min dS_min ε_p q0 x :=
              Finset.sum_le_univ_sum_of_nonneg fun x => lossOf_nonneg hsub dP_min dS_min ε_p q0 x
      have hlt : ∑ x : Fin P.t → Fin m, lossOf hsub dP_min dS_min ε_p q0 x < A1 * (m : ℝ) ^ P.t := by
        have hmT : (0 : ℝ) < (m : ℝ) ^ P.t := by positivity
        have := mul_lt_mul_of_pos_right hF1 hmT
        field_simp [ne_of_gt hmT] at this
        linarith
      nlinarith
    have hB2 : (B2.card : ℝ) < (1 / 4) * (m : ℝ) ^ P.t := by
      have hsum : (B2.card : ℝ) * (4 * A2) ≤ ∑ x : Fin P.t → Fin m, devOf hsub H dP_min dS_min ε_p ε_p_P q0 x := by
        calc (B2.card : ℝ) * (4 * A2)
            = ∑ _x ∈ B2, (4 * A2) := by simp
          _ ≤ ∑ x ∈ B2, devOf hsub H dP_min dS_min ε_p ε_p_P q0 x :=
              Finset.sum_le_sum fun x hx => le_of_lt (Finset.mem_filter.mp hx).2
          _ ≤ ∑ x : Fin P.t → Fin m, devOf hsub H dP_min dS_min ε_p ε_p_P q0 x :=
              Finset.sum_le_univ_sum_of_nonneg fun x => devOf_nonneg hsub H dP_min dS_min ε_p ε_p_P q0 x
      have hlt : ∑ x : Fin P.t → Fin m, devOf hsub H dP_min dS_min ε_p ε_p_P q0 x < A2 * (m : ℝ) ^ P.t := by
        have hmT : (0 : ℝ) < (m : ℝ) ^ P.t := by positivity
        have := mul_lt_mul_of_pos_right hF2 hmT
        field_simp [ne_of_gt hmT] at this
        linarith
      nlinarith
    have huniv : (Finset.univ : Finset (Fin P.t → Fin m)) ⊆ Hgood ∪ (B1 ∪ B2) := by
      intro x _
      simp only [Finset.mem_union, Hgood, B1, B2, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : lossOf hsub dP_min dS_min ε_p q0 x ≤ 4 * A1
      · by_cases h2 : devOf hsub H dP_min dS_min ε_p ε_p_P q0 x ≤ 4 * A2
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inr (lt_of_not_ge h2))
      · exact Or.inr (Or.inl (lt_of_not_ge h1))
    have hcard : (m : ℝ) ^ P.t ≤ (Hgood.card : ℝ) + (B1.card : ℝ) + (B2.card : ℝ) := by
      have hnat : (Finset.univ : Finset (Fin P.t → Fin m)).card ≤ Hgood.card + B1.card + B2.card := by
        calc (Finset.univ : Finset (Fin P.t → Fin m)).card
            ≤ (Hgood ∪ (B1 ∪ B2)).card := Finset.card_le_card huniv
          _ ≤ Hgood.card + (B1 ∪ B2).card := Finset.card_union_le _ _
          _ ≤ Hgood.card + (B1.card + B2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ = Hgood.card + B1.card + B2.card := by omega
      have hu : ((Finset.univ : Finset (Fin P.t → Fin m)).card : ℝ) = (m : ℝ) ^ P.t := by
        simp [Fintype.card_pi]
      have hreal : ((Finset.univ : Finset (Fin P.t → Fin m)).card : ℝ) ≤
          (Hgood.card : ℝ) + (B1.card : ℝ) + (B2.card : ℝ) := by exact_mod_cast hnat
      linarith
    linarith
  -- Step 2: Supersaturation gives ≥ c_sup * (m choose R_ram)^T good Y's
  let GoodY := (Finset.univ : Finset (Fin P.t → Finset (Fin m))).filter
    (fun Y => (∀ a, (Y a).card = R_ram) ∧ ∀ f : Fin P.t → Fin m, (∀ a, f a ∈ Y a) → f ∈ Hgood)
  have hGoodY : c_sup * ((m.choose R_ram : ℝ) ^ P.t) ≤ (GoodY.card : ℝ) := hsup_m Hgood hHgood
  -- Inverse map from Fin S.t to Fin P.t × Fin m
  have hinv_ex : ∀ u : Fin S.t, ∃ i : Fin m, subClOf hsub (R.vproj u) i = u := by
    intro u
    let e := (Finset.equivFinOfCardEq (hsub.2 (R.vproj u)))
    have hmem : u ∈ Finset.univ.filter (fun v : Fin S.t => R.vproj v = R.vproj u) := by
      simp
    refine ⟨e ⟨u, hmem⟩, ?_⟩
    change ((e.symm (e ⟨u, hmem⟩) : { v : Fin S.t // v ∈ Finset.univ.filter (fun v : Fin S.t => R.vproj v = R.vproj u) }) : Fin S.t) = u
    rw [e.symm_apply_apply]
  let idxOf (u : Fin S.t) : Fin m := (hinv_ex u).choose
  have hidx_eq : ∀ u : Fin S.t, subClOf hsub (R.vproj u) (idxOf u) = u :=
    fun u => (hinv_ex u).choose_spec
  have hpair_eq : ∀ (a : Fin P.t) (i : Fin m),
      (R.vproj (subClOf hsub a i), idxOf (subClOf hsub a i)) = (a, i) := by
    intro a i
    have ha : R.vproj (subClOf hsub a i) = a := subClOf_vproj hsub a i
    have hi : idxOf (subClOf hsub a i) = i := by
      apply (subClOf hsub a).injective
      have h1 := hidx_eq (subClOf hsub a i)
      rw [ha] at h1
      exact h1
    exact Prod.ext ha hi
  have hpair_inj : ∀ u v : Fin S.t, (R.vproj u, idxOf u) = (R.vproj v, idxOf v) → u = v := by
    intro u v heq
    rw [← hidx_eq u, ← hidx_eq v]
    have h1 : R.vproj u = R.vproj v := congrArg Prod.fst heq
    have h2 : idxOf u = idxOf v := congrArg Prod.snd heq
    rw [h1, h2]
  -- Subtract the 3 bad Y families from GoodY
  let BadY1 := (Finset.univ : Finset (Fin P.t → Finset (Fin m))).filter
    (fun Y => (∀ a, (Y a).card = R_ram) ∧
      ∃ p ∈ badBipPairs S.vcol S.pcol ε_p, p.1 ≠ p.2 ∧
        idxOf p.1 ∈ Y (R.vproj p.1) ∧ idxOf p.2 ∈ Y (R.vproj p.2))
  let BadY2 := (Finset.univ : Finset (Fin P.t → Finset (Fin m))).filter
    (fun Y => (∀ a, (Y a).card = R_ram) ∧
      ∃ p ∈ badFreePairs dS_min q0, p.1 ≠ p.2 ∧
        idxOf p.1 ∈ Y (R.vproj p.1) ∧ idxOf p.2 ∈ Y (R.vproj p.2))
  let BadY3 := (Finset.univ : Finset (Fin P.t → Finset (Fin m))).filter
    (fun Y => (∀ a, (Y a).card = R_ram) ∧
      ∃ t ∈ badFineTriples R H dP_min dS_min ε_p ε_S q0,
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
        idxOf t.1 ∈ Y (R.vproj t.1) ∧ idxOf t.2.1 ∈ Y (R.vproj t.2.1) ∧
        idxOf t.2.2 ∈ Y (R.vproj t.2.2))
  have hb1 : (BadY1.card : ℝ) ≤
      ((badBipPairs S.vcol S.pcol ε_p).card : ℝ) / (S.t : ℝ) ^ 2 * ((P.t * R_ram : ℕ) : ℝ) ^ 2 * ((m.choose R_ram : ℝ) ^ P.t) :=
    pair_bad_Y_bound hsub hR4 hRm idxOf hpair_inj (badBipPairs S.vcol S.pcol ε_p)
  have hb2 : (BadY2.card : ℝ) ≤
      ((badFreePairs dS_min q0).card : ℝ) / (S.t : ℝ) ^ 2 * ((P.t * R_ram : ℕ) : ℝ) ^ 2 * ((m.choose R_ram : ℝ) ^ P.t) :=
    pair_bad_Y_bound hsub hR4 hRm idxOf hpair_inj (badFreePairs dS_min q0)
  have hb3 : (BadY3.card : ℝ) ≤
      ((badFineTriples R H dP_min dS_min ε_p ε_S q0).card : ℝ) / (S.t : ℝ) ^ 3 * ((P.t * R_ram : ℕ) : ℝ) ^ 3 * ((m.choose R_ram : ℝ) ^ P.t) :=
    triple_bad_Y_bound hsub hR4 hRm idxOf hpair_inj (badFineTriples R H dP_min dS_min ε_p ε_S q0)
  have hbad_lt : ((BadY1 ∪ (BadY2 ∪ BadY3)).card : ℝ) < (GoodY.card : ℝ) := by
    have hun : ((BadY1 ∪ (BadY2 ∪ BadY3)).card : ℝ) ≤
        (BadY1.card : ℝ) + (BadY2.card : ℝ) + (BadY3.card : ℝ) := by
      have hnat : (BadY1 ∪ (BadY2 ∪ BadY3)).card ≤ BadY1.card + BadY2.card + BadY3.card := by
        calc (BadY1 ∪ (BadY2 ∪ BadY3)).card
            ≤ BadY1.card + (BadY2 ∪ BadY3).card := Finset.card_union_le _ _
          _ ≤ BadY1.card + (BadY2.card + BadY3.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ = BadY1.card + BadY2.card + BadY3.card := by omega
      exact_mod_cast hnat
    have hlt_c : (((badBipPairs S.vcol S.pcol ε_p).card : ℝ) / (S.t : ℝ) ^ 2 * ((P.t * R_ram : ℕ) : ℝ) ^ 2 +
        ((badFreePairs dS_min q0).card : ℝ) / (S.t : ℝ) ^ 2 * ((P.t * R_ram : ℕ) : ℝ) ^ 2 +
        ((badFineTriples R H dP_min dS_min ε_p ε_S q0).card : ℝ) / (S.t : ℝ) ^ 3 * ((P.t * R_ram : ℕ) : ℝ) ^ 3) <
        c_sup := by linarith
    have hmul := mul_lt_mul_of_pos_right hlt_c hchoose_pos
    linarith
  have hne : (GoodY \ (BadY1 ∪ (BadY2 ∪ BadY3))).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub_bad : GoodY ⊆ BadY1 ∪ (BadY2 ∪ BadY3) := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle : (GoodY.card : ℝ) ≤ ((BadY1 ∪ (BadY2 ∪ BadY3)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub_bad)
    linarith
  rcases hne with ⟨Y0, hY0⟩
  rcases Finset.mem_sdiff.mp hY0 with ⟨hY0_good, hY0_notbad⟩
  simp only [GoodY, Finset.mem_filter, Finset.mem_univ, true_and] at hY0_good
  simp only [Finset.mem_union, not_or] at hY0_notbad
  refine ⟨Y0, hY0_good.1, ?_, ?_, ?_⟩
  · intro f hf
    have hmem := hY0_good.2 f hf
    exact (Finset.mem_filter.mp hmem).2
  · intro a b i hi j hj hne_uv
    have hpi : R.vproj (subClOf hsub a i) = a := subClOf_vproj hsub a i
    have hpj : R.vproj (subClOf hsub b j) = b := subClOf_vproj hsub b j
    have hii : idxOf (subClOf hsub a i) = i := congrArg Prod.snd (hpair_eq a i)
    have hjj : idxOf (subClOf hsub b j) = j := congrArg Prod.snd (hpair_eq b j)
    refine ⟨fun hmem => hY0_notbad.1 ?_, fun hmem => hY0_notbad.2.1 ?_⟩
    · simp only [BadY1, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hY0_good.1, (subClOf hsub a i, subClOf hsub b j), hmem, hne_uv,
        by rwa [hpi, hii], by rwa [hpj, hjj]⟩
    · simp only [BadY2, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hY0_good.1, (subClOf hsub a i, subClOf hsub b j), hmem, hne_uv,
        by rwa [hpi, hii], by rwa [hpj, hjj]⟩
  · intro a b c i hi j hj k hk h12 h13 h23 hmem
    have hpi : R.vproj (subClOf hsub a i) = a := subClOf_vproj hsub a i
    have hpj : R.vproj (subClOf hsub b j) = b := subClOf_vproj hsub b j
    have hpk : R.vproj (subClOf hsub c k) = c := subClOf_vproj hsub c k
    have hii : idxOf (subClOf hsub a i) = i := congrArg Prod.snd (hpair_eq a i)
    have hjj : idxOf (subClOf hsub b j) = j := congrArg Prod.snd (hpair_eq b j)
    have hkk : idxOf (subClOf hsub c k) = k := congrArg Prod.snd (hpair_eq c k)
    apply hY0_notbad.2.2
    simp only [BadY3, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hY0_good.1, (subClOf hsub a i, subClOf hsub b j, subClOf hsub c k), hmem,
      h12, h13, h23, by rwa [hpi, hii], by rwa [hpj, hjj], by rwa [hpk, hkk]⟩

/- Section 6: Stage D - Counting Bounds, Ramsey Extraction, and Construction of G -/

private abbrev K4CountStmt : Prop :=
  ∀ εt dm : ℝ, 0 < εt → 0 < dm → ∃ εp : ℝ, 0 < εp ∧
    ∀ {n : ℕ} (H : Fin 4 → Fin n → Fin n → Fin n → Bool)
      (P : Fin 4 → Fin 4 → Fin n → Fin n → Bool) (U : Fin 4 → Finset (Fin n)),
      (∀ i j : Fin 4, i < j → IsBipReg (P i j) (U i) (U j) εp ∧ dm ≤ bipDens (P i j) (U i) (U j)) →
      IsTriadReg (H 0) (P 0 1) (P 0 2) (P 1 2) (U 0) (U 1) (U 2) εt →
      IsTriadReg (H 1) (P 0 1) (P 0 3) (P 1 3) (U 0) (U 1) (U 3) εt →
      IsTriadReg (H 2) (P 0 2) (P 0 3) (P 2 3) (U 0) (U 2) (U 3) εt →
      IsTriadReg (H 3) (P 1 2) (P 1 3) (P 2 3) (U 1) (U 2) (U 3) εt →
      let dp := bipDens (P 0 1) (U 0) (U 1) * bipDens (P 0 2) (U 0) (U 2) *
        bipDens (P 0 3) (U 0) (U 3) * bipDens (P 1 2) (U 1) (U 2) *
        bipDens (P 1 3) (U 1) (U 3) * bipDens (P 2 3) (U 2) (U 3) *
        (U 0).card * (U 1).card * (U 2).card * (U 3).card
      |k4HyperCount (H 0) (H 1) (H 2) (H 3)
        (P 0 1) (P 0 2) (P 0 3) (P 1 2) (P 1 3) (P 2 3) (U 0) (U 1) (U 2) (U 3) -
       triDens (H 0) (P 0 1) (P 0 2) (P 1 2) (U 0) (U 1) (U 2) *
       triDens (H 1) (P 0 1) (P 0 3) (P 1 3) (U 0) (U 1) (U 3) *
       triDens (H 2) (P 0 2) (P 0 3) (P 2 3) (U 0) (U 2) (U 3) *
       triDens (H 3) (P 1 2) (P 1 3) (P 2 3) (U 1) (U 2) (U 3) * dp| ≤ 10 * εt * dp

private lemma cluster_disjoint {n : ℕ} (S : Partition3 n) {u v : Fin S.t} (huv : u ≠ v) :
    Disjoint (cluster S u) (cluster S v) := by
  rw [Finset.disjoint_left]
  intro x hxu hxv
  have h1 : S.vcol x = u := (Finset.mem_filter.mp hxu).2
  have h2 : S.vcol x = v := (Finset.mem_filter.mp hxv).2
  exact huv (h1.symm.trans h2)

private lemma triCount_pos_of_reg (hTriCount : TriCountStmt)
    {n : ℕ} {P12 P13 P23 : Fin n → Fin n → Bool} {U V W : Finset (Fin n)}
    {ε dmin : ℝ} (hε : 0 ≤ ε) (hd : 0 < dmin) (hεd : 10 * ε ≤ dmin ^ 3 / 2)
    (hU : U.Nonempty) (hV : V.Nonempty) (hW : W.Nonempty)
    (hr12 : IsBipReg P12 U V ε) (hr13 : IsBipReg P13 U W ε) (hr23 : IsBipReg P23 V W ε)
    (hd12 : dmin ≤ bipDens P12 U V) (hd13 : dmin ≤ bipDens P13 U W) (hd23 : dmin ≤ bipDens P23 V W) :
    0 < triCount P12 P13 P23 U V W := by
  have htc := (abs_le.mp (hTriCount P12 P13 P23 U V W ε hr12 hr13 hr23 hε)).1
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hV.card_pos
  have hWpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hW.card_pos
  have hprod : dmin ^ 3 ≤ bipDens P12 U V * bipDens P13 U W * bipDens P23 V W := by
    have h12 := mul_le_mul hd12 hd13 (le_of_lt hd) (bipDens_nonneg _ _ _)
    have h123 := mul_le_mul h12 hd23 (le_of_lt hd) (le_trans (by positivity) h12)
    linarith [show dmin ^ 3 = dmin * dmin * dmin by ring]
  have hpos_uvw : 0 < (U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ) := by positivity
  have hlo : (dmin ^ 3 / 2) * ((U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ)) ≤
      (bipDens P12 U V * bipDens P13 U W * bipDens P23 V W - 10 * ε) *
        ((U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hpos_uvw)
  have hpos : 0 < (dmin ^ 3 / 2) * ((U.card : ℝ) * (V.card : ℝ) * (W.card : ℝ)) := by positivity
  linarith

private lemma four_triad_density_bounds (hTriCount : TriCountStmt)
    {n : ℕ} {S : Partition3 n} (heqS : IsEquitable S) (hn : 2 * S.t ≤ n)
    {H : Finset (Finset (Fin n))} (hH_sub : H ⊆ Finset.univ.powersetCard 3)
    (hH_noK4 : ¬ H.ContainsCompleteHypergraph 3 4)
    {δ γ εt dm εp : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hεt : 0 < εt) (hdm : 0 < dm) (hεp : 0 < εp)
    (hH_fewE1 : ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
      (fun S4 => (H.hypergraphInduce S4).card = 1)).card : ℝ) ≤ δ * (n.choose 4 : ℝ))
    (hεp_tri : 10 * εp ≤ dm ^ 3 / 2)
    (hεt_bnd : 10 * εt ≤ γ ^ 4 / 10)
    (hδ_bnd : δ * (2 * (S.t : ℝ)) ^ 4 / dm ^ 6 ≤ γ ^ 4 / 10)
    (hK4 : ∀ (Hf : Fin 4 → Fin n → Fin n → Fin n → Bool)
      (P : Fin 4 → Fin 4 → Fin n → Fin n → Bool) (U : Fin 4 → Finset (Fin n)),
      (∀ i j : Fin 4, i < j → IsBipReg (P i j) (U i) (U j) εp ∧ dm ≤ bipDens (P i j) (U i) (U j)) →
      IsTriadReg (Hf 0) (P 0 1) (P 0 2) (P 1 2) (U 0) (U 1) (U 2) εt →
      IsTriadReg (Hf 1) (P 0 1) (P 0 3) (P 1 3) (U 0) (U 1) (U 3) εt →
      IsTriadReg (Hf 2) (P 0 2) (P 0 3) (P 2 3) (U 0) (U 2) (U 3) εt →
      IsTriadReg (Hf 3) (P 1 2) (P 1 3) (P 2 3) (U 1) (U 2) (U 3) εt →
      let dp := bipDens (P 0 1) (U 0) (U 1) * bipDens (P 0 2) (U 0) (U 2) *
        bipDens (P 0 3) (U 0) (U 3) * bipDens (P 1 2) (U 1) (U 2) *
        bipDens (P 1 3) (U 1) (U 3) * bipDens (P 2 3) (U 2) (U 3) *
        (U 0).card * (U 1).card * (U 2).card * (U 3).card
      |k4HyperCount (Hf 0) (Hf 1) (Hf 2) (Hf 3)
        (P 0 1) (P 0 2) (P 0 3) (P 1 2) (P 1 3) (P 2 3) (U 0) (U 1) (U 2) (U 3) -
       triDens (Hf 0) (P 0 1) (P 0 2) (P 1 2) (U 0) (U 1) (U 2) *
       triDens (Hf 1) (P 0 1) (P 0 3) (P 1 3) (U 0) (U 1) (U 3) *
       triDens (Hf 2) (P 0 2) (P 0 3) (P 2 3) (U 0) (U 2) (U 3) *
       triDens (Hf 3) (P 1 2) (P 1 3) (P 2 3) (U 1) (U 2) (U 3) * dp| ≤ 10 * εt * dp)
    (u : Fin 4 → Fin S.t) (hu_inj : Function.Injective u)
    (P : Fin 4 → Fin 4 → Fin n → Fin n → Bool)
    (hP : ∀ i j : Fin 4, i < j →
      IsBipReg (P i j) (cluster S (u i)) (cluster S (u j)) εp ∧
      dm ≤ bipDens (P i j) (cluster S (u i)) (cluster S (u j)))
    (ht0 : IsTriadReg (adjH H) (P 0 1) (P 0 2) (P 1 2) (cluster S (u 0)) (cluster S (u 1)) (cluster S (u 2)) εt)
    (ht1 : IsTriadReg (adjH H) (P 0 1) (P 0 3) (P 1 3) (cluster S (u 0)) (cluster S (u 1)) (cluster S (u 3)) εt)
    (ht2 : IsTriadReg (adjH H) (P 0 2) (P 0 3) (P 2 3) (cluster S (u 0)) (cluster S (u 2)) (cluster S (u 3)) εt)
    (ht3 : IsTriadReg (adjH H) (P 1 2) (P 1 3) (P 2 3) (cluster S (u 1)) (cluster S (u 2)) (cluster S (u 3)) εt) :
    let U (i : Fin 4) := cluster S (u i)
    let p0 := triDens (adjH H) (P 0 1) (P 0 2) (P 1 2) (U 0) (U 1) (U 2)
    let p1 := triDens (adjH H) (P 0 1) (P 0 3) (P 1 3) (U 0) (U 1) (U 3)
    let p2 := triDens (adjH H) (P 0 2) (P 0 3) (P 2 3) (U 0) (U 2) (U 3)
    let p3 := triDens (adjH H) (P 1 2) (P 1 3) (P 2 3) (U 1) (U 2) (U 3)
    p0 * p1 * p2 * p3 ≤ γ ^ 4 / 5 ∧
    p0 * (1 - p1) * (1 - p2) * (1 - p3) ≤ γ ^ 4 / 5 ∧
    (1 - p0) * p1 * (1 - p2) * (1 - p3) ≤ γ ^ 4 / 5 ∧
    (1 - p0) * (1 - p1) * p2 * (1 - p3) ≤ γ ^ 4 / 5 ∧
    (1 - p0) * (1 - p1) * (1 - p2) * p3 ≤ γ ^ 4 / 5 := by
  intro U p0 p1 p2 p3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le (by have := S.ht; omega) hn
    exact Nat.cast_pos.mpr this
  have hSt_pos : (0 : ℝ) < (S.t : ℝ) := Nat.cast_pos.mpr S.ht
  have hUne : ∀ i : Fin 4, (U i).Nonempty := fun i => by
    have hlo := (equitable_cluster_bounds heqS hn (u i)).1
    have hpos : (0 : ℝ) < ((U i).card : ℝ) := lt_of_lt_of_le (by positivity) hlo
    exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  have hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (U i) (U j) :=
    fun i j hij => cluster_disjoint S (fun h => hij (hu_inj h))
  have htc0 : triCount (P 0 1) (P 0 2) (P 1 2) (U 0) (U 1) (U 2) ≠ 0 :=
    ne_of_gt (triCount_pos_of_reg hTriCount (le_of_lt hεp) hdm hεp_tri (hUne 0) (hUne 1) (hUne 2)
      (hP 0 1 (by decide)).1 (hP 0 2 (by decide)).1 (hP 1 2 (by decide)).1
      (hP 0 1 (by decide)).2 (hP 0 2 (by decide)).2 (hP 1 2 (by decide)).2)
  have htc1 : triCount (P 0 1) (P 0 3) (P 1 3) (U 0) (U 1) (U 3) ≠ 0 :=
    ne_of_gt (triCount_pos_of_reg hTriCount (le_of_lt hεp) hdm hεp_tri (hUne 0) (hUne 1) (hUne 3)
      (hP 0 1 (by decide)).1 (hP 0 3 (by decide)).1 (hP 1 3 (by decide)).1
      (hP 0 1 (by decide)).2 (hP 0 3 (by decide)).2 (hP 1 3 (by decide)).2)
  have htc2 : triCount (P 0 2) (P 0 3) (P 2 3) (U 0) (U 2) (U 3) ≠ 0 :=
    ne_of_gt (triCount_pos_of_reg hTriCount (le_of_lt hεp) hdm hεp_tri (hUne 0) (hUne 2) (hUne 3)
      (hP 0 2 (by decide)).1 (hP 0 3 (by decide)).1 (hP 2 3 (by decide)).1
      (hP 0 2 (by decide)).2 (hP 0 3 (by decide)).2 (hP 2 3 (by decide)).2)
  have htc3 : triCount (P 1 2) (P 1 3) (P 2 3) (U 1) (U 2) (U 3) ≠ 0 :=
    ne_of_gt (triCount_pos_of_reg hTriCount (le_of_lt hεp) hdm hεp_tri (hUne 1) (hUne 2) (hUne 3)
      (hP 1 2 (by decide)).1 (hP 1 3 (by decide)).1 (hP 2 3 (by decide)).1
      (hP 1 2 (by decide)).2 (hP 1 3 (by decide)).2 (hP 2 3 (by decide)).2)
  let dp := bipDens (P 0 1) (U 0) (U 1) * bipDens (P 0 2) (U 0) (U 2) *
    bipDens (P 0 3) (U 0) (U 3) * bipDens (P 1 2) (U 1) (U 2) *
    bipDens (P 1 3) (U 1) (U 3) * bipDens (P 2 3) (U 2) (U 3) *
    (U 0).card * (U 1).card * (U 2).card * (U 3).card
  have hdp_lo : dm ^ 6 * ((n : ℝ) / (2 * (S.t : ℝ))) ^ 4 ≤ dp := by
    have hd6 : dm ^ 6 ≤ bipDens (P 0 1) (U 0) (U 1) * bipDens (P 0 2) (U 0) (U 2) *
        bipDens (P 0 3) (U 0) (U 3) * bipDens (P 1 2) (U 1) (U 2) *
        bipDens (P 1 3) (U 1) (U 3) * bipDens (P 2 3) (U 2) (U 3) := by
      have h1 := mul_le_mul (hP 0 1 (by decide)).2 (hP 0 2 (by decide)).2 (le_of_lt hdm) (bipDens_nonneg _ _ _)
      have h2 := mul_le_mul h1 (hP 0 3 (by decide)).2 (le_of_lt hdm) (le_trans (by positivity) h1)
      have h3 := mul_le_mul h2 (hP 1 2 (by decide)).2 (le_of_lt hdm) (le_trans (by positivity) h2)
      have h4 := mul_le_mul h3 (hP 1 3 (by decide)).2 (le_of_lt hdm) (le_trans (by positivity) h3)
      have h5 := mul_le_mul h4 (hP 2 3 (by decide)).2 (le_of_lt hdm) (le_trans (by positivity) h4)
      linarith [show dm ^ 6 = dm * dm * dm * dm * dm * dm by ring]
    have hc4 : ((n : ℝ) / (2 * (S.t : ℝ))) ^ 4 ≤
        ((U 0).card : ℝ) * ((U 1).card : ℝ) * ((U 2).card : ℝ) * ((U 3).card : ℝ) := by
      have h0 := (equitable_cluster_bounds heqS hn (u 0)).1
      have h1 := (equitable_cluster_bounds heqS hn (u 1)).1
      have h2 := (equitable_cluster_bounds heqS hn (u 2)).1
      have h3 := (equitable_cluster_bounds heqS hn (u 3)).1
      have ha := mul_le_mul h0 h1 (by positivity) (Nat.cast_nonneg _)
      have hb := mul_le_mul ha h2 (by positivity) (by positivity)
      have hc := mul_le_mul hb h3 (by positivity) (by positivity)
      have hr : (n : ℝ) / (2 * (S.t : ℝ)) * ((n : ℝ) / (2 * (S.t : ℝ))) *
          ((n : ℝ) / (2 * (S.t : ℝ))) * ((n : ℝ) / (2 * (S.t : ℝ))) =
          ((n : ℝ) / (2 * (S.t : ℝ))) ^ 4 := by ring
      linarith
    have hmul := mul_le_mul hd6 hc4 (by positivity) (le_trans (by positivity) hd6)
    dsimp only [dp]; linarith
  have hdp_pos : 0 < dp := lt_of_lt_of_le (by positivity) hdp_lo
  have hE1_ratio : δ * (n : ℝ) ^ 4 / dp ≤ γ ^ 4 / 10 := by
    have h1 : δ * (n : ℝ) ^ 4 / dp ≤ δ * (n : ℝ) ^ 4 / (dm ^ 6 * ((n : ℝ) / (2 * (S.t : ℝ))) ^ 4) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hdp_lo
    have h2 : δ * (n : ℝ) ^ 4 / (dm ^ 6 * ((n : ℝ) / (2 * (S.t : ℝ))) ^ 4) =
        δ * (2 * (S.t : ℝ)) ^ 4 / dm ^ 6 := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hSt_pos, ne_of_gt hdm]
    linarith
  -- K4 bound
  have hk4 : p0 * p1 * p2 * p3 ≤ γ ^ 4 / 5 := by
    have hcnt := hK4 (fun _ => adjH H) P U hP ht0 ht1 ht2 ht3
    have h0 : k4HyperCount (adjH H) (adjH H) (adjH H) (adjH H)
        (P 0 1) (P 0 2) (P 0 3) (P 1 2) (P 1 3) (P 2 3) (U 0) (U 1) (U 2) (U 3) = 0 :=
      k4HyperCount_K4_eq_zero hH_noK4 _ _ _ _ _ _
        (hdisj 0 1 (by decide)) (hdisj 0 2 (by decide)) (hdisj 0 3 (by decide))
        (hdisj 1 2 (by decide)) (hdisj 1 3 (by decide)) (hdisj 2 3 (by decide))
    have habs := (abs_le.mp hcnt).1
    rw [h0] at habs
    have hle : p0 * p1 * p2 * p3 * dp ≤ 10 * εt * dp := by dsimp only [p0, p1, p2, p3, dp] at *; linarith
    have hle' : p0 * p1 * p2 * p3 ≤ 10 * εt := le_of_mul_le_mul_right hle hdp_pos
    have hγnn : 0 ≤ γ ^ 4 := by positivity
    linarith
  -- Helper for any E1 configuration (b0, b1, b2, b3) with sum = 1
  have hE1_gen : ∀ (b0 b1 b2 b3 : Bool),
      (if b0 then 1 else 0) + (if b1 then 1 else 0) +
      (if b2 then 1 else 0) + (if b3 then 1 else 0) = 1 →
      (if b0 then p0 else 1 - p0) * (if b1 then p1 else 1 - p1) *
      (if b2 then p2 else 1 - p2) * (if b3 then p3 else 1 - p3) ≤ γ ^ 4 / 5 := by
    intro b0 b1 b2 b3 hsum1
    let fn (b : Bool) := if b then adjH H else neg3 (adjH H)
    let Hf : Fin 4 → Fin n → Fin n → Fin n → Bool := fun i =>
      match i with | 0 => fn b0 | 1 => fn b1 | 2 => fn b2 | 3 => fn b3
    have hr0 : IsTriadReg (Hf 0) (P 0 1) (P 0 2) (P 1 2) (U 0) (U 1) (U 2) εt := by
      cases b0 <;> [exact isTriadReg_neg3 (adjH H) _ _ _ _ _ _ htc0 ht0; exact ht0]
    have hr1 : IsTriadReg (Hf 1) (P 0 1) (P 0 3) (P 1 3) (U 0) (U 1) (U 3) εt := by
      cases b1 <;> [exact isTriadReg_neg3 (adjH H) _ _ _ _ _ _ htc1 ht1; exact ht1]
    have hr2 : IsTriadReg (Hf 2) (P 0 2) (P 0 3) (P 2 3) (U 0) (U 2) (U 3) εt := by
      cases b2 <;> [exact isTriadReg_neg3 (adjH H) _ _ _ _ _ _ htc2 ht2; exact ht2]
    have hr3 : IsTriadReg (Hf 3) (P 1 2) (P 1 3) (P 2 3) (U 1) (U 2) (U 3) εt := by
      cases b3 <;> [exact isTriadReg_neg3 (adjH H) _ _ _ _ _ _ htc3 ht3; exact ht3]
    have hcnt := hK4 Hf P U hP hr0 hr1 hr2 hr3
    have htd0 : triDens (Hf 0) (P 0 1) (P 0 2) (P 1 2) (U 0) (U 1) (U 2) = if b0 then p0 else 1 - p0 := by
      cases b0 <;> [exact triDens_neg3 (adjH H) _ _ _ _ _ _ htc0; rfl]
    have htd1 : triDens (Hf 1) (P 0 1) (P 0 3) (P 1 3) (U 0) (U 1) (U 3) = if b1 then p1 else 1 - p1 := by
      cases b1 <;> [exact triDens_neg3 (adjH H) _ _ _ _ _ _ htc1; rfl]
    have htd2 : triDens (Hf 2) (P 0 2) (P 0 3) (P 2 3) (U 0) (U 2) (U 3) = if b2 then p2 else 1 - p2 := by
      cases b2 <;> [exact triDens_neg3 (adjH H) _ _ _ _ _ _ htc2; rfl]
    have htd3 : triDens (Hf 3) (P 1 2) (P 1 3) (P 2 3) (U 1) (U 2) (U 3) = if b3 then p3 else 1 - p3 := by
      cases b3 <;> [exact triDens_neg3 (adjH H) _ _ _ _ _ _ htc3; rfl]
    have hub : k4HyperCount (Hf 0) (Hf 1) (Hf 2) (Hf 3)
        (P 0 1) (P 0 2) (P 0 3) (P 1 2) (P 1 3) (P 2 3) (U 0) (U 1) (U 2) (U 3) ≤ δ * (n : ℝ) ^ 4 := by
      have h1 := k4HyperCount_E1_le hH_sub b0 b1 b2 b3 hsum1 (P 0 1) (P 0 2) (P 0 3) (P 1 2) (P 1 3) (P 2 3)
        (hdisj 0 1 (by decide)) (hdisj 0 2 (by decide)) (hdisj 0 3 (by decide))
        (hdisj 1 2 (by decide)) (hdisj 1 3 (by decide)) (hdisj 2 3 (by decide))
      have h2 : δ * (n.choose 4 : ℝ) ≤ δ * (n : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left (choose4_le_pow4 n) (le_of_lt hδ)
      exact le_trans (le_trans h1 hH_fewE1) h2
    have habs := (abs_le.mp hcnt).1
    rw [htd0, htd1, htd2, htd3] at habs
    have hle : ((if b0 then p0 else 1 - p0) * (if b1 then p1 else 1 - p1) *
        (if b2 then p2 else 1 - p2) * (if b3 then p3 else 1 - p3)) * dp ≤
        10 * εt * dp + δ * (n : ℝ) ^ 4 := by dsimp only [dp] at *; linarith
    have hdiv := (le_div_iff₀ hdp_pos).mpr hle
    have hsplit : (10 * εt * dp + δ * (n : ℝ) ^ 4) / dp = 10 * εt + δ * (n : ℝ) ^ 4 / dp := by
      field_simp [ne_of_gt hdp_pos]
    rw [hsplit] at hdiv
    linarith
  exact ⟨hk4,
    by simpa using hE1_gen true false false false (by decide),
    by simpa using hE1_gen false true false false (by decide),
    by simpa using hE1_gen false false true false (by decide),
    by simpa using hE1_gen false false false true (by decide)⟩

private lemma orderEmbOfFin_3_eq {n : ℕ} {x y z : Fin n} (hxy : x < y) (hyz : y < z)
    (hc : ({x, y, z} : Finset (Fin n)).card = 3) :
    ({x, y, z} : Finset (Fin n)).orderEmbOfFin hc 0 = x ∧
    ({x, y, z} : Finset (Fin n)).orderEmbOfFin hc 1 = y ∧
    ({x, y, z} : Finset (Fin n)).orderEmbOfFin hc 2 = z := by
  let e := ({x, y, z} : Finset (Fin n)).orderEmbOfFin hc
  have h01 : e 0 < e 1 := e.strictMono (by decide)
  have h12 : e 1 < e 2 := e.strictMono (by decide)
  have hm0 : e 0 ∈ ({x, y, z} : Finset (Fin n)) := Finset.orderEmbOfFin_mem _ hc 0
  have hm1 : e 1 ∈ ({x, y, z} : Finset (Fin n)) := Finset.orderEmbOfFin_mem _ hc 1
  have hm2 : e 2 ∈ ({x, y, z} : Finset (Fin n)) := Finset.orderEmbOfFin_mem _ hc 2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
  have hxy' : x.val < y.val := hxy
  have hyz' : y.val < z.val := hyz
  have h01' : (e 0).val < (e 1).val := h01
  have h12' : (e 1).val < (e 2).val := h12
  rcases hm0 with h0 | h0 | h0 <;> rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2 <;>
    first
    | exact ⟨h0, h1, h2⟩
    | (exfalso
       have hv0 := congrArg Fin.val h0
       have hv1 := congrArg Fin.val h1
       have hv2 := congrArg Fin.val h2
       omega)

private def multIdx {α : Type*} [DecidableEq α] (a : Fin 4 → α) : Fin 4 → Fin 4
  | 0 => 0
  | 1 => if a 0 = a 1 then 1 else 0
  | 2 => if a 0 = a 2 ∧ a 1 = a 2 then 2 else if a 0 = a 2 ∨ a 1 = a 2 then 1 else 0
  | 3 =>
    if a 0 = a 3 ∧ a 1 = a 3 ∧ a 2 = a 3 then 3
    else if (a 0 = a 3 ∧ a 1 = a 3) ∨ (a 0 = a 3 ∧ a 2 = a 3) ∨ (a 1 = a 3 ∧ a 2 = a 3) then 2
    else if a 0 = a 3 ∨ a 1 = a 3 ∨ a 2 = a 3 then 1
    else 0

private lemma multIdx_lt {α : Type*} [DecidableEq α] (a : Fin 4 → α)
    (r t : Fin 4) (hrt : r < t) (hart : a r = a t) : multIdx a r < multIdx a t := by
  fin_cases r <;> fin_cases t <;> try exact absurd hrt (by decide)
  · change a 0 = a 1 at hart
    dsimp only [multIdx]; rw [if_pos hart]; decide
  · change a 0 = a 2 at hart
    dsimp only [multIdx]; split_ifs with h1 h2 <;> try decide
    exact absurd (Or.inl hart) h2
  · change a 0 = a 3 at hart
    dsimp only [multIdx]; split_ifs with h1 h2 h3 <;> try decide
    exact absurd (Or.inl hart) h3
  · change a 1 = a 2 at hart
    dsimp only [multIdx]
    by_cases h01 : a 0 = a 1
    · rw [if_pos h01, if_pos ⟨h01.trans hart, hart⟩]; decide
    · rw [if_neg h01]; split_ifs with h1 h2 <;> try decide
      exact absurd (Or.inr hart) h2
  · change a 1 = a 3 at hart
    dsimp only [multIdx]
    by_cases h01 : a 0 = a 1
    · rw [if_pos h01]; split_ifs with h1 h2 h3 <;> try decide
      all_goals exact absurd (Or.inl ⟨h01.trans hart, hart⟩) h2
    · rw [if_neg h01]; split_ifs with h1 h2 h3 <;> try decide
      exact absurd (Or.inr (Or.inl hart)) h3
  · change a 2 = a 3 at hart
    dsimp only [multIdx]
    by_cases h02 : a 0 = a 2 <;> by_cases h12 : a 1 = a 2
    · rw [if_pos ⟨h02, h12⟩, if_pos ⟨h02.trans hart, h12.trans hart, hart⟩]; decide
    · rw [if_neg (fun h => h12 h.2), if_pos (Or.inl h02)]
      split_ifs with h1 h2 h3 <;> try decide
      all_goals exact absurd (Or.inr (Or.inl ⟨h02.trans hart, hart⟩)) h2
    · rw [if_neg (fun h => h02 h.1), if_pos (Or.inr h12)]
      split_ifs with h1 h2 h3 <;> try decide
      all_goals exact absurd (Or.inr (Or.inr ⟨h12.trans hart, hart⟩)) h2
    · rw [if_neg (fun h => h02 h.1), if_neg (fun h => h.elim h02 h12)]
      split_ifs with h1 h2 h3 <;> try decide
      exact absurd (Or.inr (Or.inr hart)) h3

private lemma sum_cellTriples_diag_le {n : ℕ} {P : Partition3 n}
    (heqP : IsEquitable P) (hn_2P : 2 * P.t ≤ n) :
    ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
    ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
      (if a = b then cellTriples P a b c α1 α2 α3 else 0) ≤
    4 * (n : ℝ) ^ 3 / (P.t : ℝ) := by
  have h1 : ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
      ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
        (if a = b then cellTriples P a b c α1 α2 α3 else 0) =
      ∑ a : Fin P.t, ((cluster P a).card : ℝ) * ((cluster P a).card : ℝ) * (n : ℝ) := by
    have hrew : ∑ u : TriadIdx P.t P.ℓ,
        (if u.1 = u.2.1 then cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 else 0) =
        ∑ x : Fin n, ∑ y : Fin n, ∑ _z : Fin n, if P.vcol x = P.vcol y then (1 : ℝ) else 0 := by
      rw [← sum_cellWeightedSum_univ P]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [cellTriples_eq_weighted, cellWeightedSum_eq_univ, cellWeightedSum_eq_univ]
      by_cases heq : u.1 = u.2.1
      · rw [if_pos heq]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun z _ => ?_
        by_cases hmatch : (P.vcol x, P.vcol y, P.vcol z, P.pcol x y, P.pcol x z, P.pcol y z) = u
        · have hx : P.vcol x = u.1 := congrArg Prod.fst hmatch
          have hy : P.vcol y = u.2.1 := congrArg (fun q => q.2.1) hmatch
          rw [if_pos hmatch, if_pos hmatch, if_pos (by rw [hx, hy, heq])]
        · rw [if_neg hmatch, if_neg hmatch]
      · rw [if_neg heq]
        symm
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
          Finset.sum_eq_zero fun z _ => ?_
        by_cases hmatch : (P.vcol x, P.vcol y, P.vcol z, P.pcol x y, P.pcol x z, P.pcol y z) = u
        · have hx : P.vcol x = u.1 := congrArg Prod.fst hmatch
          have hy : P.vcol y = u.2.1 := congrArg (fun q => q.2.1) hmatch
          rw [if_pos hmatch, if_neg (fun h => heq (by rw [← hx, ← hy, h]))]
        · rw [if_neg hmatch]
    rw [← sum_triadIdx (f := fun u : TriadIdx P.t P.ℓ =>
      if u.1 = u.2.1 then cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 else 0), hrew]
    have hz : (∑ x : Fin n, ∑ y : Fin n, ∑ _z : Fin n, if P.vcol x = P.vcol y then (1 : ℝ) else 0) =
        (∑ x : Fin n, ∑ y : Fin n, if P.vcol x = P.vcol y then (1 : ℝ) else 0) * (n : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      rw [mul_comm]
    rw [hz, ← Finset.sum_mul]
    congr 1
    calc ∑ x : Fin n, ∑ y : Fin n, (if P.vcol x = P.vcol y then (1 : ℝ) else 0)
        = ∑ x : Fin n, ∑ y : Fin n, ∑ a : Fin P.t,
            if P.vcol x = a ∧ P.vcol y = a then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          trans ∑ a : Fin P.t, if P.vcol x = a then (if P.vcol y = a then (1 : ℝ) else 0) else 0
          · simp [eq_comm]
          · refine Finset.sum_congr rfl fun a _ => ?_
            by_cases h1 : P.vcol x = a <;> by_cases h2 : P.vcol y = a <;> simp [h1, h2]
      _ = ∑ a : Fin P.t, ∑ x : Fin n, ∑ y : Fin n,
            if P.vcol x = a ∧ P.vcol y = a then (1 : ℝ) else 0 := by
          calc _ = ∑ x : Fin n, ∑ a : Fin P.t, ∑ y : Fin n,
                    if P.vcol x = a ∧ P.vcol y = a then (1 : ℝ) else 0 :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
      _ = ∑ a : Fin P.t, ((cluster P a).card : ℝ) * ((cluster P a).card : ℝ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have hinner : ∀ x : Fin n, (∑ y : Fin n, if P.vcol x = a ∧ P.vcol y = a then (1 : ℝ) else 0) =
              if P.vcol x = a then ((cluster P a).card : ℝ) else 0 := by
            intro x
            by_cases hx : P.vcol x = a
            · simp only [hx, true_and, ↓reduceIte, cluster, vCluster]
              rw [← Finset.sum_filter]; simp
            · simp [hx]
          simp_rw [hinner, ← Finset.sum_filter]
          simp [cluster, vCluster]
  rw [h1]
  have hPt_pos : (0 : ℝ) < (P.t : ℝ) := Nat.cast_pos.mpr P.ht
  calc ∑ a : Fin P.t, ((cluster P a).card : ℝ) * ((cluster P a).card : ℝ) * (n : ℝ)
      ≤ ∑ _a : Fin P.t, (2 * (n : ℝ) / (P.t : ℝ)) * (2 * (n : ℝ) / (P.t : ℝ)) * (n : ℝ) := by
        refine Finset.sum_le_sum fun a _ => ?_
        have ha := (equitable_cluster_bounds heqP hn_2P a).2
        have hsq := mul_le_mul ha ha (Nat.cast_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)
    _ = (P.t : ℝ) * ((2 * (n : ℝ) / (P.t : ℝ)) * (2 * (n : ℝ) / (P.t : ℝ)) * (n : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = 4 * (n : ℝ) ^ 3 / (P.t : ℝ) := by field_simp [ne_of_gt hPt_pos] <;> ring

private lemma sum_cellTriples_pair_pred {n : ℕ} (P : Partition3 n)
    (Q : Fin P.t → Fin P.t → Fin P.ℓ → Prop) [∀ a b α, Decidable (Q a b α)] :
    ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
    ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
      (if Q a b α1 then cellTriples P a b c α1 α2 α3 else 0) =
    (∑ a : Fin P.t, ∑ b : Fin P.t, ∑ α1 : Fin P.ℓ,
      if Q a b α1 then bipSum (pairRel P α1) (cluster P a) (cluster P b) else 0) * (n : ℝ) := by
  have hrew : ∑ u : TriadIdx P.t P.ℓ,
      (if Q u.1 u.2.1 u.2.2.2.1 then cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 else 0) =
      ∑ x : Fin n, ∑ y : Fin n, ∑ _z : Fin n,
        if Q (P.vcol x) (P.vcol y) (P.pcol x y) then (1 : ℝ) else 0 := by
    rw [← sum_cellWeightedSum_univ P]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [cellTriples_eq_weighted, cellWeightedSum_eq_univ, cellWeightedSum_eq_univ]
    by_cases hQ : Q u.1 u.2.1 u.2.2.2.1
    · rw [if_pos hQ]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun z _ => ?_
      by_cases hm : (P.vcol x, P.vcol y, P.vcol z, P.pcol x y, P.pcol x z, P.pcol y z) = u
      · have hx : P.vcol x = u.1 := congrArg Prod.fst hm
        have hy : P.vcol y = u.2.1 := congrArg (fun q => q.2.1) hm
        have hxy : P.pcol x y = u.2.2.2.1 := congrArg (fun q => q.2.2.2.1) hm
        rw [if_pos hm, if_pos hm, if_pos (by rw [hx, hy, hxy]; exact hQ)]
      · rw [if_neg hm, if_neg hm]
    · rw [if_neg hQ]
      symm
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
        Finset.sum_eq_zero fun z _ => ?_
      by_cases hm : (P.vcol x, P.vcol y, P.vcol z, P.pcol x y, P.pcol x z, P.pcol y z) = u
      · have hx : P.vcol x = u.1 := congrArg Prod.fst hm
        have hy : P.vcol y = u.2.1 := congrArg (fun q => q.2.1) hm
        have hxy : P.pcol x y = u.2.2.2.1 := congrArg (fun q => q.2.2.2.1) hm
        rw [if_pos hm, if_neg (fun h => hQ (by rw [← hx, ← hy, ← hxy]; exact h))]
      · rw [if_neg hm]
  rw [← sum_triadIdx (f := fun u : TriadIdx P.t P.ℓ =>
    if Q u.1 u.2.1 u.2.2.2.1 then cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2 else 0), hrew]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [mul_comm]
  congr 1
  calc ∑ x : Fin n, ∑ y : Fin n, (if Q (P.vcol x) (P.vcol y) (P.pcol x y) then (1 : ℝ) else 0)
      = ∑ x : Fin n, ∑ y : Fin n, ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ α1 : Fin P.ℓ,
          if P.vcol x = a ∧ P.vcol y = b ∧ P.pcol x y = α1 ∧ Q a b α1 then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        trans ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ α1 : Fin P.ℓ,
            if P.vcol x = a then (if P.vcol y = b then (if P.pcol x y = α1 then
              (if Q a b α1 then (1 : ℝ) else 0) else 0) else 0) else 0
        · simp
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun α1 _ => ?_
          by_cases h1 : P.vcol x = a <;> by_cases h2 : P.vcol y = b <;>
            by_cases h3 : P.pcol x y = α1 <;> by_cases h4 : Q a b α1 <;> simp [h1, h2, h3, h4]
    _ = ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ α1 : Fin P.ℓ, ∑ x : Fin n, ∑ y : Fin n,
          if P.vcol x = a ∧ P.vcol y = b ∧ P.pcol x y = α1 ∧ Q a b α1 then (1 : ℝ) else 0 := by
        trans ∑ p : Fin n × Fin n, ∑ q : Fin P.t × Fin P.t × Fin P.ℓ,
            if P.vcol p.1 = q.1 ∧ P.vcol p.2 = q.2.1 ∧ P.pcol p.1 p.2 = q.2.2 ∧ Q q.1 q.2.1 q.2.2
            then (1 : ℝ) else 0
        · simp only [Fintype.sum_prod_type]
        · rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]
    _ = ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ α1 : Fin P.ℓ,
          if Q a b α1 then bipSum (pairRel P α1) (cluster P a) (cluster P b) else 0 := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun α1 _ => ?_
        by_cases hQ : Q a b α1
        · rw [if_pos hQ]
          unfold bipSum cluster vCluster pairRel boolToReal
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : P.vcol x = a
          · simp only [hx, ↓reduceIte, true_and]
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hy : P.vcol y = b
            · simp [hy, hQ]
            · simp [hy]
          · simp [hx]
        · rw [if_neg hQ]
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hQ]

private lemma sum_cellTriples_swap13 {n : ℕ} (P : Partition3 n)
    (Q : Fin P.t → Fin P.t → Fin P.ℓ → Prop) [∀ a b α, Decidable (Q a b α)] :
    ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
    ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
      (if Q a c α2 then cellTriples P a b c α1 α2 α3 else 0) =
    ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
    ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
      (if Q a b α1 then cellTriples P a b c α1 α2 α3 else 0) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α2 _ => Finset.sum_congr rfl fun α1 _ =>
    Finset.sum_congr rfl fun α3 _ => ?_
  split_ifs
  · exact triCount_swap23 (fun y z => by simp [pairRel, P.pcol_symm]) _ _ _
  · rfl

private lemma sum_cellTriples_swap23 {n : ℕ} (P : Partition3 n)
    (Q : Fin P.t → Fin P.t → Fin P.ℓ → Prop) [∀ a b α, Decidable (Q a b α)] :
    ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
    ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
      (if Q b c α3 then cellTriples P a b c α1 α2 α3 else 0) =
    ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
    ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
      (if Q a b α1 then cellTriples P a b c α1 α2 α3 else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  trans ∑ α3 : Fin P.ℓ, ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ,
      if Q b c α3 then cellTriples P a b c α1 α2 α3 else 0
  · calc _ = ∑ α1 : Fin P.ℓ, ∑ α3 : Fin P.ℓ, ∑ α2 : Fin P.ℓ,
              if Q b c α3 then cellTriples P a b c α1 α2 α3 else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  · refine Finset.sum_congr rfl fun α3 _ => Finset.sum_congr rfl fun α1 _ =>
      Finset.sum_congr rfl fun α2 _ => ?_
    split_ifs
    · unfold cellTriples
      rw [triCount_swap12 (fun x y => by simp [pairRel, P.pcol_symm]),
          triCount_swap23 (fun y z => by simp [pairRel, P.pcol_symm])]
    · rfl

private lemma finset3_perm132 {α : Type*} [DecidableEq α] (x y z : α) :
    ({x, y, z} : Finset α) = {x, z, y} := by
  ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset3_perm213 {α : Type*} [DecidableEq α] (x y z : α) :
    ({x, y, z} : Finset α) = {y, x, z} := by
  ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset3_perm231 {α : Type*} [DecidableEq α] (x y z : α) :
    ({x, y, z} : Finset α) = {y, z, x} := by
  ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset3_perm312 {α : Type*} [DecidableEq α] (x y z : α) :
    ({x, y, z} : Finset α) = {z, x, y} := by
  ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset3_perm321 {α : Type*} [DecidableEq α] (x y z : α) :
    ({x, y, z} : Finset α) = {z, y, x} := by
  ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

set_option maxHeartbeats 1600000 in
private lemma build_cleaned_hypergraph_edit
    (hTriCount : TriCountStmt)
    {n : ℕ} {P S : Partition3 n} {R : Refines S P} {m : ℕ}
    (hsub : IsSubdiv S P R m) (heqP : IsEquitable P) (hn_2P : 2 * P.t ≤ n) (hn10 : 10 ≤ n)
    (H G : Finset (Finset (Fin n)))
    (hH_sub : H ⊆ Finset.univ.powersetCard 3) (hG_sub : G ⊆ Finset.univ.powersetCard 3)
    {η' γ dP_min dS_min ε_p ε_p_P : ℝ}
    (hη' : 0 < η') (hγ_eq : γ = η' / 12) (hεpP : 0 < ε_p_P)
    (hT_min : 12 / (P.t : ℝ) ≤ η' / 50)
    (hbadP_bnd : ((badBipPairs P.vcol P.pcol ε_p_P).card : ℝ) ≤ (η' / 300) * (P.t : ℝ) ^ 2)
    (hεpP_bnd : 10 * (P.ℓ : ℝ) ^ 3 * ε_p_P ≤ η' / 100)
    (q0 : ChoiceIdx S.t P.ℓ → Fin S.ℓ)
    (x0 : Fin P.t → Fin m)
    (hx0_loss : lossOf hsub dP_min dS_min ε_p q0 x0 ≤ η' / 25)
    (hx0_dev : devOf hsub (adjH H) dP_min dS_min ε_p ε_p_P q0 x0 ≤ η' / 20)
    (hG_cross_good : ∀ (x y z : Fin n),
      P.vcol x ≠ P.vcol y → P.vcol x ≠ P.vcol z → P.vcol y ≠ P.vcol z →
      GoodPair R q0 dP_min dS_min ε_p (subClOf hsub (P.vcol x) (x0 (P.vcol x)))
        (subClOf hsub (P.vcol y) (x0 (P.vcol y))) (P.pcol x y) →
      GoodPair R q0 dP_min dS_min ε_p (subClOf hsub (P.vcol x) (x0 (P.vcol x)))
        (subClOf hsub (P.vcol z) (x0 (P.vcol z))) (P.pcol x z) →
      GoodPair R q0 dP_min dS_min ε_p (subClOf hsub (P.vcol y) (x0 (P.vcol y)))
        (subClOf hsub (P.vcol z) (x0 (P.vcol z))) (P.pcol y z) →
      let pS := triDens (adjH H)
        (pairRel S (pickColor S.hℓ q0 (subClOf hsub (P.vcol x) (x0 (P.vcol x)))
          (subClOf hsub (P.vcol y) (x0 (P.vcol y))) (some (P.pcol x y))))
        (pairRel S (pickColor S.hℓ q0 (subClOf hsub (P.vcol x) (x0 (P.vcol x)))
          (subClOf hsub (P.vcol z) (x0 (P.vcol z))) (some (P.pcol x z))))
        (pairRel S (pickColor S.hℓ q0 (subClOf hsub (P.vcol y) (x0 (P.vcol y)))
          (subClOf hsub (P.vcol z) (x0 (P.vcol z))) (some (P.pcol y z))))
        (cluster S (subClOf hsub (P.vcol x) (x0 (P.vcol x))))
        (cluster S (subClOf hsub (P.vcol y) (x0 (P.vcol y))))
        (cluster S (subClOf hsub (P.vcol z) (x0 (P.vcol z))))
      adjH G x y z =
        if round3 γ pS = 0 then false else if round3 γ pS = 1 then true else adjH H x y z) :
    (((H \ G).card : ℝ) + ((G \ H).card : ℝ)) ≤ η' * (n.choose 3 : ℝ) := by
  have hγ_pos : 0 < γ := by rw [hγ_eq]; positivity
  have hord_eq := symmDiff_card_eq_ordered hH_sub hG_sub
  have hchoose3 := six_mul_choose3_ge hn10
  let badP := badBipPairs P.vcol P.pcol ε_p_P
  let Ecell (u : TriadIdx P.t P.ℓ) : ℝ :=
    cellWeightedSum P (fun x y z =>
      if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ adjH H x y z ≠ adjH G x y z then (1 : ℝ) else 0) u
  have hord_bnd :
      (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ adjH H x y z ≠ adjH G x y z then (1 : ℝ) else 0) ≤
      (η' / 2) * (n : ℝ) ^ 3 := by
    have htot : (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
        if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ adjH H x y z ≠ adjH G x y z then (1 : ℝ) else 0) =
        ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
        ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ, Ecell (a, b, c, α1, α2, α3) := by
      rw [← sum_triadIdx Ecell, sum_cellWeightedSum_univ]
    rw [htot]
    -- Bound each cell into 4 buckets
    have hcell_le : ∀ (a b c : Fin P.t) (α1 α2 α3 : Fin P.ℓ),
        Ecell (a, b, c, α1, α2, α3) ≤
        (if a = b ∨ a = c ∨ b = c then cellTriples P a b c α1 α2 α3 else 0) +
        (if (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP then cellTriples P a b c α1 α2 α3 else 0) +
        (if a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
            (¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) α1 ∨
             ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) α2 ∨
             ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) α3)
         then cellTriples P a b c α1 α2 α3 else 0) +
        (if ¬ (a = b ∨ a = c ∨ b = c ∨ (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP) ∧
            GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) α1 ∧
            GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) α2 ∧
            GoodPair R q0 dP_min dS_min ε_p (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) α3
         then cellTriples P a b c α1 α2 α3 *
           (γ + |triDens (adjH H)
              (pairRel S (pickColor S.hℓ q0 (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) (some α1)))
              (pairRel S (pickColor S.hℓ q0 (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) (some α2)))
              (pairRel S (pickColor S.hℓ q0 (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) (some α3)))
              (cluster S (subClOf hsub a (x0 a))) (cluster S (subClOf hsub b (x0 b))) (cluster S (subClOf hsub c (x0 c))) -
             triDens (adjH H) (pairRel P α1) (pairRel P α2) (pairRel P α3)
              (cluster P a) (cluster P b) (cluster P c)|)
         else 0) := by
      intro a b c α1 α2 α3
      have hle_ct : Ecell (a, b, c, α1, α2, α3) ≤ cellTriples P a b c α1 α2 α3 := by
        unfold Ecell cellTriples cellWeightedSum triCount boolToReal
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
        dsimp only
        by_cases hrel : (pairRel P α1 x y && pairRel P α2 x z && pairRel P α3 y z) = true
        · rw [if_pos hrel, if_pos hrel]; split_ifs <;> norm_num
        · rw [if_neg hrel, if_neg hrel]
      have hnn_ct : 0 ≤ cellTriples P a b c α1 α2 α3 := triCount_nonneg _ _ _ _ _ _
      set t1 : ℝ := if a = b ∨ a = c ∨ b = c then cellTriples P a b c α1 α2 α3 else 0
      set t2 : ℝ := if (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP then cellTriples P a b c α1 α2 α3 else 0
      set t3 : ℝ := if a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
          (¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) α1 ∨
           ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) α2 ∨
           ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) α3)
        then cellTriples P a b c α1 α2 α3 else 0
      set pS := triDens (adjH H)
        (pairRel S (pickColor S.hℓ q0 (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) (some α1)))
        (pairRel S (pickColor S.hℓ q0 (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) (some α2)))
        (pairRel S (pickColor S.hℓ q0 (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) (some α3)))
        (cluster S (subClOf hsub a (x0 a))) (cluster S (subClOf hsub b (x0 b))) (cluster S (subClOf hsub c (x0 c)))
      set pP := triDens (adjH H) (pairRel P α1) (pairRel P α2) (pairRel P α3)
        (cluster P a) (cluster P b) (cluster P c)
      set t4 : ℝ := if ¬ (a = b ∨ a = c ∨ b = c ∨ (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP) ∧
          GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) α1 ∧
          GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) α2 ∧
          GoodPair R q0 dP_min dS_min ε_p (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) α3
        then cellTriples P a b c α1 α2 α3 * (γ + |pS - pP|) else 0
      have ht1_nn : 0 ≤ t1 := by dsimp only [t1]; split_ifs <;> linarith
      have ht2_nn : 0 ≤ t2 := by dsimp only [t2]; split_ifs <;> linarith
      have ht3_nn : 0 ≤ t3 := by dsimp only [t3]; split_ifs <;> linarith
      have ht4_nn : 0 ≤ t4 := by
        dsimp only [t4]; split_ifs
        · exact mul_nonneg hnn_ct (add_nonneg (le_of_lt hγ_pos) (abs_nonneg _))
        · exact le_refl 0
      by_cases hnc : a = b ∨ a = c ∨ b = c
      · have ht1_eq : t1 = cellTriples P a b c α1 α2 α3 := if_pos hnc
        linarith
      · push Not at hnc
        by_cases hbp : (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP
        · have ht2_eq : t2 = cellTriples P a b c α1 α2 α3 := if_pos hbp
          linarith
        · by_cases hgp : GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) α1 ∧
              GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) α2 ∧
              GoodPair R q0 dP_min dS_min ε_p (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) α3
          · have hcond4 : ¬ (a = b ∨ a = c ∨ b = c ∨ (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP) ∧
                GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) α1 ∧
                GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) α2 ∧
                GoodPair R q0 dP_min dS_min ε_p (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) α3 := by
              push Not at hbp
              exact ⟨by tauto, hgp.1, hgp.2.1, hgp.2.2⟩
            have ht4_eq : t4 = cellTriples P a b c α1 α2 α3 * (γ + |pS - pP|) := if_pos hcond4
            have hE_le : Ecell (a, b, c, α1, α2, α3) ≤
                cellTriples P a b c α1 α2 α3 * (γ + |pS - pP|) := by
              have hG_on_cell : ∀ x ∈ cluster P a, ∀ y ∈ cluster P b, ∀ z ∈ cluster P c,
                  (pairRel P α1 x y && pairRel P α2 x z && pairRel P α3 y z) = true →
                  adjH G x y z =
                    if round3 γ pS = 0 then false else if round3 γ pS = 1 then true else adjH H x y z := by
                intro x hx y hy z hz hrel
                have hxa : P.vcol x = a := (Finset.mem_filter.mp hx).2
                have hyb : P.vcol y = b := (Finset.mem_filter.mp hy).2
                have hzc : P.vcol z = c := (Finset.mem_filter.mp hz).2
                simp only [pairRel, Bool.and_eq_true, decide_eq_true_eq] at hrel
                have hcg := hG_cross_good x y z
                  (by rw [hxa, hyb]; exact hnc.1)
                  (by rw [hxa, hzc]; exact hnc.2.1)
                  (by rw [hyb, hzc]; exact hnc.2.2)
                  (by rw [hxa, hyb, hrel.1.1]; exact hgp.1)
                  (by rw [hxa, hzc, hrel.1.2]; exact hgp.2.1)
                  (by rw [hyb, hzc, hrel.2]; exact hgp.2.2)
                dsimp only at hcg
                rw [hxa, hyb, hzc, hrel.1.1, hrel.1.2, hrel.2] at hcg
                exact hcg
              by_cases hr0 : round3 γ pS = 0
              · have hpS_le : pS ≤ γ := by
                  by_contra hgt; push Not at hgt
                  unfold round3 at hr0
                  rw [if_neg (not_le.mpr hgt)] at hr0
                  split_ifs at hr0 <;> exact absurd hr0 (by decide)
                have hE_le_edges : Ecell (a, b, c, α1, α2, α3) ≤
                    triEdgeCount (adjH H) (pairRel P α1) (pairRel P α2) (pairRel P α3)
                      (cluster P a) (cluster P b) (cluster P c) := by
                  unfold Ecell cellWeightedSum triEdgeCount boolToReal
                  refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz => ?_
                  dsimp only
                  by_cases hrel : (pairRel P α1 x y && pairRel P α2 x z && pairRel P α3 y z) = true
                  · have hGval := hG_on_cell x hx y hy z hz hrel
                    rw [hr0] at hGval
                    simp only [↓reduceIte] at hGval
                    rw [if_pos hrel, hGval]
                    cases adjH H x y z <;> simp only [hrel, Bool.true_and, Bool.false_and,
                      Bool.false_eq_true, ne_eq, not_true_eq_false, and_false, ↓reduceIte, le_refl] <;>
                      (split_ifs <;> norm_num)
                  · have hrelf : (pairRel P α1 x y && pairRel P α2 x z && pairRel P α3 y z) = false :=
                      Bool.eq_false_iff.mpr hrel
                    rw [if_neg hrel]
                    cases adjH H x y z <;> simp only [Bool.true_and, Bool.false_and, hrelf,
                      Bool.false_eq_true, ↓reduceIte, le_refl]
                have hmul : cellTriples P a b c α1 α2 α3 * pP =
                    triEdgeCount (adjH H) (pairRel P α1) (pairRel P α2) (pairRel P α3)
                      (cluster P a) (cluster P b) (cluster P c) := by
                  by_cases hc0 : cellTriples P a b c α1 α2 α3 = 0
                  · rw [hc0, zero_mul]
                    exact (triEdgeCount_eq_zero_of_triCount_zero _ _ _ _ _ _ _ hc0).symm
                  · exact mul_div_cancel₀ _ hc0
                have hpP_le : pP ≤ γ + |pS - pP| := by
                  have : pP - pS ≤ |pS - pP| := by rw [abs_sub_comm]; exact le_abs_self _
                  linarith
                calc Ecell (a, b, c, α1, α2, α3)
                    ≤ cellTriples P a b c α1 α2 α3 * pP := by linarith
                  _ ≤ cellTriples P a b c α1 α2 α3 * (γ + |pS - pP|) :=
                      mul_le_mul_of_nonneg_left hpP_le hnn_ct
              · by_cases hr1 : round3 γ pS = 1
                · have hpS_ge : 1 - γ ≤ pS := by
                    by_contra hlt; push Not at hlt
                    unfold round3 at hr1
                    split_ifs at hr1 with h1' h2'
                    · exact absurd hr1 (by decide)
                    · linarith
                    · exact absurd hr1 (by decide)
                  have hE_le_nonedges : Ecell (a, b, c, α1, α2, α3) ≤
                      cellTriples P a b c α1 α2 α3 -
                      triEdgeCount (adjH H) (pairRel P α1) (pairRel P α2) (pairRel P α3)
                        (cluster P a) (cluster P b) (cluster P c) := by
                    have hsub_eq : cellTriples P a b c α1 α2 α3 -
                        triEdgeCount (adjH H) (pairRel P α1) (pairRel P α2) (pairRel P α3)
                          (cluster P a) (cluster P b) (cluster P c) =
                        triEdgeCount (neg3 (adjH H)) (pairRel P α1) (pairRel P α2) (pairRel P α3)
                          (cluster P a) (cluster P b) (cluster P c) := by
                      dsimp only [cellTriples]
                      linarith [triEdgeCount_neg3 (adjH H) (pairRel P α1) (pairRel P α2) (pairRel P α3)
                        (cluster P a) (cluster P b) (cluster P c)]
                    rw [hsub_eq]
                    unfold Ecell cellWeightedSum triEdgeCount neg3 boolToReal
                    refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz => ?_
                    dsimp only
                    by_cases hrel : (pairRel P α1 x y && pairRel P α2 x z && pairRel P α3 y z) = true
                    · have hGval := hG_on_cell x hx y hy z hz hrel
                      rw [if_neg hr0, if_pos hr1] at hGval
                      rw [if_pos hrel, hGval]
                      cases adjH H x y z <;> simp only [hrel, Bool.not_true, Bool.not_false,
                        Bool.true_and, Bool.false_and, Bool.false_eq_true, ne_eq,
                        not_true_eq_false, and_false, ↓reduceIte, le_refl] <;> (split_ifs <;> norm_num)
                    · have hrelf : (pairRel P α1 x y && pairRel P α2 x z && pairRel P α3 y z) = false :=
                        Bool.eq_false_iff.mpr hrel
                      rw [if_neg hrel]
                      cases adjH H x y z <;> simp only [Bool.not_true, Bool.not_false,
                        Bool.true_and, Bool.false_and, hrelf, Bool.false_eq_true, ↓reduceIte, le_refl]
                  have hmul : cellTriples P a b c α1 α2 α3 * (1 - pP) =
                      cellTriples P a b c α1 α2 α3 -
                      triEdgeCount (adjH H) (pairRel P α1) (pairRel P α2) (pairRel P α3)
                        (cluster P a) (cluster P b) (cluster P c) := by
                    by_cases hc0 : cellTriples P a b c α1 α2 α3 = 0
                    · rw [hc0, zero_mul, triEdgeCount_eq_zero_of_triCount_zero _ _ _ _ _ _ _ hc0, sub_zero]
                    · dsimp only [pP, triDens, cellTriples] at hc0 ⊢
                      rw [mul_sub, mul_one, mul_div_cancel₀ _ hc0]
                  have h1mpP_le : 1 - pP ≤ γ + |pS - pP| := by
                    have : pS - pP ≤ |pS - pP| := le_abs_self _
                    linarith
                  calc Ecell (a, b, c, α1, α2, α3)
                      ≤ cellTriples P a b c α1 α2 α3 * (1 - pP) := by linarith
                    _ ≤ cellTriples P a b c α1 α2 α3 * (γ + |pS - pP|) :=
                        mul_le_mul_of_nonneg_left h1mpP_le hnn_ct
                · have hE0 : Ecell (a, b, c, α1, α2, α3) = 0 := by
                    unfold Ecell cellWeightedSum
                    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => Finset.sum_eq_zero fun z hz => ?_
                    dsimp only
                    by_cases hrel : (pairRel P α1 x y && pairRel P α2 x z && pairRel P α3 y z) = true
                    · have hGval := hG_on_cell x hx y hy z hz hrel
                      rw [if_neg hr0, if_neg hr1] at hGval
                      rw [if_pos hrel, hGval]
                      simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]
                    · rw [if_neg hrel]
                  rw [hE0]
                  exact mul_nonneg hnn_ct (by linarith [abs_nonneg (pS - pP)])
            linarith
          · have hcond3 : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
                (¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) α1 ∨
                 ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) α2 ∨
                 ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) α3) := by
              tauto
            have ht3_eq : t3 = cellTriples P a b c α1 α2 α3 := if_pos hcond3
            linarith
    -- Bucket 1: non-crossing ≤ (12 / P.t) * n^3 ≤ (η' / 50) * n^3
    have hB1 : ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
        ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
          (if a = b ∨ a = c ∨ b = c then cellTriples P a b c α1 α2 α3 else 0) ≤
        (η' / 50) * (n : ℝ) ^ 3 := by
      have h12 := sum_cellTriples_diag_le heqP hn_2P
      have h13 : ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
          ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
            (if a = c then cellTriples P a b c α1 α2 α3 else 0) ≤ 4 * (n : ℝ) ^ 3 / (P.t : ℝ) := by
        rw [sum_cellTriples_swap13 P (fun a b _ => a = b)]; exact h12
      have h23 : ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
          ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
            (if b = c then cellTriples P a b c α1 α2 α3 else 0) ≤ 4 * (n : ℝ) ^ 3 / (P.t : ℝ) := by
        rw [sum_cellTriples_swap23 P (fun a b _ => a = b)]; exact h12
      have hsplit : ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
          ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
            (if a = b ∨ a = c ∨ b = c then cellTriples P a b c α1 α2 α3 else 0) ≤
          (∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t, ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
            if a = b then cellTriples P a b c α1 α2 α3 else 0) +
          (∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t, ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
            if a = c then cellTriples P a b c α1 α2 α3 else 0) +
          (∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t, ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
            if b = c then cellTriples P a b c α1 α2 α3 else 0) := by
        rw [← sum6_add, ← sum6_add]
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
          Finset.sum_le_sum fun α1 _ => Finset.sum_le_sum fun α2 _ => Finset.sum_le_sum fun α3 _ => ?_
        have hnn : 0 ≤ cellTriples P a b c α1 α2 α3 := triCount_nonneg _ _ _ _ _ _
        split_ifs <;> first | linarith | tauto
      have h12t : 12 * (n : ℝ) ^ 3 / (P.t : ℝ) ≤ (η' / 50) * (n : ℝ) ^ 3 := by
        have := mul_le_mul_of_nonneg_right hT_min (pow_nonneg (Nat.cast_nonneg n) 3)
        linarith [show 12 / (P.t : ℝ) * (n : ℝ) ^ 3 = 12 * (n : ℝ) ^ 3 / (P.t : ℝ) by ring]
      linarith [show 4 * (n : ℝ) ^ 3 / (P.t : ℝ) + 4 * (n : ℝ) ^ 3 / (P.t : ℝ) +
          4 * (n : ℝ) ^ 3 / (P.t : ℝ) = 12 * (n : ℝ) ^ 3 / (P.t : ℝ) by ring]
    -- Bucket 2: bad coarse pairs ≤ 12 * (η' / 300) * n^3 = (η' / 25) * n^3
    have hB2_single : ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
        ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
          (if (a, b) ∈ badP then cellTriples P a b c α1 α2 α3 else 0) ≤
        4 * (η' / 300) * (n : ℝ) ^ 3 := by
      rw [sum_cellTriples_pair_pred P (fun a b _ => (a, b) ∈ badP)]
      have h1 : ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ α1 : Fin P.ℓ,
          (if (a, b) ∈ badP then bipSum (pairRel P α1) (cluster P a) (cluster P b) else 0) =
          ∑ a : Fin P.t, ∑ b : Fin P.t, if (a, b) ∈ badP then ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases h : (a, b) ∈ badP
        · simp only [h, ↓reduceIte]; exact sum_bipSum_colors P.pcol (cluster P a) (cluster P b)
        · simp only [h, ↓reduceIte, Finset.sum_const_zero]
      rw [h1]
      have hPt_pos : (0 : ℝ) < (P.t : ℝ) := Nat.cast_pos.mpr P.ht
      have hle : ∑ a : Fin P.t, ∑ b : Fin P.t,
          (if (a, b) ∈ badP then ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) else 0) ≤
          (badP.card : ℝ) * (4 * (n : ℝ) ^ 2 / (P.t : ℝ) ^ 2) := by
        calc _ ≤ ∑ a : Fin P.t, ∑ b : Fin P.t,
                if (a, b) ∈ badP then (4 * (n : ℝ) ^ 2 / (P.t : ℝ) ^ 2) else 0 := by
              refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
              split_ifs
              · have ha := (equitable_cluster_bounds heqP hn_2P a).2
                have hb := (equitable_cluster_bounds heqP hn_2P b).2
                have hmul := mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity)
                linarith [show (2 * (n : ℝ) / (P.t : ℝ)) * (2 * (n : ℝ) / (P.t : ℝ)) =
                  4 * (n : ℝ) ^ 2 / (P.t : ℝ) ^ 2 by ring]
              · exact le_refl 0
          _ = (∑ p : Fin P.t × Fin P.t, if p ∈ badP then (1 : ℝ) else 0) * (4 * (n : ℝ) ^ 2 / (P.t : ℝ) ^ 2) := by
              rw [Fintype.sum_prod_type, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp only [one_mul, zero_mul]
          _ = (badP.card : ℝ) * (4 * (n : ℝ) ^ 2 / (P.t : ℝ) ^ 2) := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
              simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 : (badP.card : ℝ) * (4 * (n : ℝ) ^ 2 / (P.t : ℝ) ^ 2) ≤ 4 * (η' / 300) * (n : ℝ) ^ 2 := by
        calc _ ≤ ((η' / 300) * (P.t : ℝ) ^ 2) * (4 * (n : ℝ) ^ 2 / (P.t : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hbadP_bnd (by positivity)
          _ = 4 * (η' / 300) * (n : ℝ) ^ 2 := by field_simp [ne_of_gt hPt_pos] <;> ring
      calc _ ≤ (4 * (η' / 300) * (n : ℝ) ^ 2) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (le_trans hle h2) (Nat.cast_nonneg _)
        _ = 4 * (η' / 300) * (n : ℝ) ^ 3 := by ring
    have hB2 : ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
        ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
          (if (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP then cellTriples P a b c α1 α2 α3 else 0) ≤
        (η' / 25) * (n : ℝ) ^ 3 := by
      have h13 : ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
          ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
            (if (a, c) ∈ badP then cellTriples P a b c α1 α2 α3 else 0) ≤ 4 * (η' / 300) * (n : ℝ) ^ 3 := by
        rw [sum_cellTriples_swap13 P (fun a b _ => (a, b) ∈ badP)]; exact hB2_single
      have h23 : ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
          ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
            (if (b, c) ∈ badP then cellTriples P a b c α1 α2 α3 else 0) ≤ 4 * (η' / 300) * (n : ℝ) ^ 3 := by
        rw [sum_cellTriples_swap23 P (fun a b _ => (a, b) ∈ badP)]; exact hB2_single
      have hsplit : ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
          ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
            (if (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP then cellTriples P a b c α1 α2 α3 else 0) ≤
          (∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t, ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
            if (a, b) ∈ badP then cellTriples P a b c α1 α2 α3 else 0) +
          (∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t, ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
            if (a, c) ∈ badP then cellTriples P a b c α1 α2 α3 else 0) +
          (∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t, ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
            if (b, c) ∈ badP then cellTriples P a b c α1 α2 α3 else 0) := by
        rw [← sum6_add, ← sum6_add]
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
          Finset.sum_le_sum fun α1 _ => Finset.sum_le_sum fun α2 _ => Finset.sum_le_sum fun α3 _ => ?_
        have hnn : 0 ≤ cellTriples P a b c α1 α2 α3 := triCount_nonneg _ _ _ _ _ _
        by_cases h1 : (a, b) ∈ badP <;> by_cases h2 : (a, c) ∈ badP <;> by_cases h3 : (b, c) ∈ badP <;>
          simp only [h1, h2, h3, or_true, or_false, ↓reduceIte] <;> linarith
      linarith [show 4 * (η' / 300) * (n : ℝ) ^ 3 + 4 * (η' / 300) * (n : ℝ) ^ 3 +
          4 * (η' / 300) * (n : ℝ) ^ 3 = (η' / 25) * (n : ℝ) ^ 3 by ring]
    -- Bucket 3: redirected pairs ≤ 3 * lossOf(x0) * n^3 ≤ (3 * η' / 25) * n^3
    have hB3_single : ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
        ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
          (if a ≠ b ∧ ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) α1
           then cellTriples P a b c α1 α2 α3 else 0) ≤ (η' / 25) * (n : ℝ) ^ 3 := by
      rw [sum_cellTriples_pair_pred P (fun a b α1 =>
        a ≠ b ∧ ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) α1)]
      have hloss_eq : (∑ a : Fin P.t, ∑ b : Fin P.t, ∑ α1 : Fin P.ℓ,
          if a ≠ b ∧ ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) α1
          then bipSum (pairRel P α1) (cluster P a) (cluster P b) else 0) =
          (n : ℝ) ^ 2 * lossOf hsub dP_min dS_min ε_p q0 x0 := by
        unfold lossOf
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          have : 0 < n := by omega
          exact Nat.cast_pos.mpr this
        rw [← mul_assoc, mul_one_div_cancel (ne_of_gt (sq_pos_of_pos hn_pos)), one_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases hab : a = b
        · rw [if_pos hab]
          refine Finset.sum_eq_zero fun α1 _ => by rw [if_neg (fun h => h.1 hab)]
        · rw [if_neg hab]
          refine Finset.sum_congr rfl fun α1 _ => ?_
          by_cases hg : GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) α1
          · rw [if_neg (fun h => h.2 hg), if_pos hg]
          · rw [if_pos ⟨hab, hg⟩, if_neg hg]
      rw [hloss_eq]
      have hmul := mul_le_mul_of_nonneg_left hx0_loss (show 0 ≤ (n : ℝ) ^ 2 by positivity)
      have hmul3 := mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg n)
      linarith [show (n : ℝ) ^ 2 * (η' / 25) * (n : ℝ) = (η' / 25) * (n : ℝ) ^ 3 by ring]
    have hB3 : ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
        ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
          (if a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
              (¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) α1 ∨
               ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) α2 ∨
               ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) α3)
           then cellTriples P a b c α1 α2 α3 else 0) ≤ (3 * η' / 25) * (n : ℝ) ^ 3 := by
      have h13 : ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
          ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
            (if a ≠ c ∧ ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) α2
             then cellTriples P a b c α1 α2 α3 else 0) ≤ (η' / 25) * (n : ℝ) ^ 3 := by
        rw [sum_cellTriples_swap13 P (fun a b α =>
          a ≠ b ∧ ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) α)]
        exact hB3_single
      have h23 : ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
          ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
            (if b ≠ c ∧ ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) α3
             then cellTriples P a b c α1 α2 α3 else 0) ≤ (η' / 25) * (n : ℝ) ^ 3 := by
        rw [sum_cellTriples_swap23 P (fun a b α =>
          a ≠ b ∧ ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) α)]
        exact hB3_single
      have hsplit : ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
          ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
            (if a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
                (¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) α1 ∨
                 ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) α2 ∨
                 ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) α3)
             then cellTriples P a b c α1 α2 α3 else 0) ≤
          (∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t, ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
            if a ≠ b ∧ ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) α1
            then cellTriples P a b c α1 α2 α3 else 0) +
          (∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t, ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
            if a ≠ c ∧ ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) α2
            then cellTriples P a b c α1 α2 α3 else 0) +
          (∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t, ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
            if b ≠ c ∧ ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) α3
            then cellTriples P a b c α1 α2 α3 else 0) := by
        rw [← sum6_add, ← sum6_add]
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
          Finset.sum_le_sum fun α1 _ => Finset.sum_le_sum fun α2 _ => Finset.sum_le_sum fun α3 _ => ?_
        have hnn : 0 ≤ cellTriples P a b c α1 α2 α3 := triCount_nonneg _ _ _ _ _ _
        have hnn1 : 0 ≤ if a ≠ b ∧ ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) α1
            then cellTriples P a b c α1 α2 α3 else 0 := by split_ifs <;> linarith
        have hnn2 : 0 ≤ if a ≠ c ∧ ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) α2
            then cellTriples P a b c α1 α2 α3 else 0 := by split_ifs <;> linarith
        have hnn3 : 0 ≤ if b ≠ c ∧ ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) α3
            then cellTriples P a b c α1 α2 α3 else 0 := by split_ifs <;> linarith
        by_cases h0 : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
            (¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) α1 ∨
             ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) α2 ∨
             ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) α3)
        · rw [if_pos h0]
          rcases h0 with ⟨hab, hac, hbc, h1 | h2 | h3⟩
          · rw [if_pos (show a ≠ b ∧ ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) α1 from ⟨hab, h1⟩)]; linarith
          · rw [if_pos (show a ≠ c ∧ ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) α2 from ⟨hac, h2⟩)]; linarith
          · rw [if_pos (show b ≠ c ∧ ¬ GoodPair R q0 dP_min dS_min ε_p (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) α3 from ⟨hbc, h3⟩)]; linarith
        · rw [if_neg h0]; linarith
      linarith [show (η' / 25) * (n : ℝ) ^ 3 + (η' / 25) * (n : ℝ) ^ 3 +
          (η' / 25) * (n : ℝ) ^ 3 = (3 * η' / 25) * (n : ℝ) ^ 3 by ring]
    -- Bucket 4: good active crossing cells ≤ γ * n^3 + (η'/100) * n^3 + (η'/20) * n^3
    have hB4 : ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
        ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
          (if ¬ (a = b ∨ a = c ∨ b = c ∨ (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP) ∧
              GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) α1 ∧
              GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) α2 ∧
              GoodPair R q0 dP_min dS_min ε_p (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) α3
           then cellTriples P a b c α1 α2 α3 *
             (γ + |triDens (adjH H)
                (pairRel S (pickColor S.hℓ q0 (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) (some α1)))
                (pairRel S (pickColor S.hℓ q0 (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) (some α2)))
                (pairRel S (pickColor S.hℓ q0 (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) (some α3)))
                (cluster S (subClOf hsub a (x0 a))) (cluster S (subClOf hsub b (x0 b))) (cluster S (subClOf hsub c (x0 c))) -
               triDens (adjH H) (pairRel P α1) (pairRel P α2) (pairRel P α3)
                (cluster P a) (cluster P b) (cluster P c)|)
           else 0) ≤
        (γ + η' / 100 + η' / 20) * (n : ℝ) ^ 3 := by
      have hpt4 : ∀ (a b c : Fin P.t) (α1 α2 α3 : Fin P.ℓ),
          (if ¬ (a = b ∨ a = c ∨ b = c ∨ (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP) ∧
              GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) α1 ∧
              GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) α2 ∧
              GoodPair R q0 dP_min dS_min ε_p (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) α3
           then cellTriples P a b c α1 α2 α3 *
             (γ + |triDens (adjH H)
                (pairRel S (pickColor S.hℓ q0 (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) (some α1)))
                (pairRel S (pickColor S.hℓ q0 (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) (some α2)))
                (pairRel S (pickColor S.hℓ q0 (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) (some α3)))
                (cluster S (subClOf hsub a (x0 a))) (cluster S (subClOf hsub b (x0 b))) (cluster S (subClOf hsub c (x0 c))) -
               triDens (adjH H) (pairRel P α1) (pairRel P α2) (pairRel P α3)
                (cluster P a) (cluster P b) (cluster P c)|)
           else 0) ≤
          γ * cellTriples P a b c α1 α2 α3 +
          10 * ε_p_P * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ) +
          (if a = b ∨ a = c ∨ b = c ∨ (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP then 0
           else if GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) α1 ∧
              GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) α2 ∧
              GoodPair R q0 dP_min dS_min ε_p (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) α3 then
             bipDens (pairRel P α1) (cluster P a) (cluster P b) *
             bipDens (pairRel P α2) (cluster P a) (cluster P c) *
             bipDens (pairRel P α3) (cluster P b) (cluster P c) *
             ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ) *
             |triDens (adjH H)
                (pairRel S (pickColor S.hℓ q0 (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) (some α1)))
                (pairRel S (pickColor S.hℓ q0 (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) (some α2)))
                (pairRel S (pickColor S.hℓ q0 (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) (some α3)))
                (cluster S (subClOf hsub a (x0 a))) (cluster S (subClOf hsub b (x0 b))) (cluster S (subClOf hsub c (x0 c))) -
               triDens (adjH H) (pairRel P α1) (pairRel P α2) (pairRel P α3)
                (cluster P a) (cluster P b) (cluster P c)|
           else 0) := by
        intro a b c α1 α2 α3
        by_cases hcond : ¬ (a = b ∨ a = c ∨ b = c ∨ (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP) ∧
            GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) α1 ∧
            GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) α2 ∧
            GoodPair R q0 dP_min dS_min ε_p (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) α3
        · rw [if_pos hcond, if_neg hcond.1, if_pos ⟨hcond.2.1, hcond.2.2.1, hcond.2.2.2⟩]
          have hnb1 : (a, b) ∉ badP := fun h => hcond.1 (Or.inr (Or.inr (Or.inr (Or.inl h))))
          have hnb2 : (a, c) ∉ badP := fun h => hcond.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          have hnb3 : (b, c) ∉ badP := fun h => hcond.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
          have hr1 : IsBipReg (pairRel P α1) (cluster P a) (cluster P b) ε_p_P := by
            dsimp only [badP] at hnb1; rw [badBipPairs, Finset.mem_filter] at hnb1
            simp only [Finset.mem_univ, true_and, not_exists, not_not] at hnb1
            exact hnb1 α1
          have hr2 : IsBipReg (pairRel P α2) (cluster P a) (cluster P c) ε_p_P := by
            dsimp only [badP] at hnb2; rw [badBipPairs, Finset.mem_filter] at hnb2
            simp only [Finset.mem_univ, true_and, not_exists, not_not] at hnb2
            exact hnb2 α2
          have hr3 : IsBipReg (pairRel P α3) (cluster P b) (cluster P c) ε_p_P := by
            dsimp only [badP] at hnb3; rw [badBipPairs, Finset.mem_filter] at hnb3
            simp only [Finset.mem_univ, true_and, not_exists, not_not] at hnb3
            exact hnb3 α3
          have htc := (abs_le.mp (hTriCount (pairRel P α1) (pairRel P α2) (pairRel P α3)
            (cluster P a) (cluster P b) (cluster P c) ε_p_P hr1 hr2 hr3 (le_of_lt hεpP))).2
          set D_abs : ℝ := |triDens (adjH H)
              (pairRel S (pickColor S.hℓ q0 (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) (some α1)))
              (pairRel S (pickColor S.hℓ q0 (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) (some α2)))
              (pairRel S (pickColor S.hℓ q0 (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) (some α3)))
              (cluster S (subClOf hsub a (x0 a))) (cluster S (subClOf hsub b (x0 b))) (cluster S (subClOf hsub c (x0 c))) -
             triDens (adjH H) (pairRel P α1) (pairRel P α2) (pairRel P α3)
              (cluster P a) (cluster P b) (cluster P c)|
          have habs1 : D_abs ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [triDens_nonneg (adjH H)
                (pairRel S (pickColor S.hℓ q0 (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) (some α1)))
                (pairRel S (pickColor S.hℓ q0 (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) (some α2)))
                (pairRel S (pickColor S.hℓ q0 (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) (some α3)))
                (cluster S (subClOf hsub a (x0 a))) (cluster S (subClOf hsub b (x0 b))) (cluster S (subClOf hsub c (x0 c))),
              triDens_le_one (adjH H)
                (pairRel S (pickColor S.hℓ q0 (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) (some α1)))
                (pairRel S (pickColor S.hℓ q0 (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) (some α2)))
                (pairRel S (pickColor S.hℓ q0 (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) (some α3)))
                (cluster S (subClOf hsub a (x0 a))) (cluster S (subClOf hsub b (x0 b))) (cluster S (subClOf hsub c (x0 c))),
              triDens_nonneg (adjH H) (pairRel P α1) (pairRel P α2) (pairRel P α3)
                (cluster P a) (cluster P b) (cluster P c),
              triDens_le_one (adjH H) (pairRel P α1) (pairRel P α2) (pairRel P α3)
                (cluster P a) (cluster P b) (cluster P c)]
          have hct_hi : cellTriples P a b c α1 α2 α3 ≤
              bipDens (pairRel P α1) (cluster P a) (cluster P b) *
              bipDens (pairRel P α2) (cluster P a) (cluster P c) *
              bipDens (pairRel P α3) (cluster P b) (cluster P c) *
              ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ) +
              10 * ε_p_P * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ) := by
            unfold cellTriples; linarith
          have hmul_abs := mul_le_mul_of_nonneg_right hct_hi (show 0 ≤ D_abs from abs_nonneg _)
          have herr_le : 10 * ε_p_P * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ) *
              D_abs ≤
              10 * ε_p_P * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ) := by
            have hnn : 0 ≤ 10 * ε_p_P * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ) := by
              positivity
            nlinarith
          linarith
        · rw [if_neg hcond]
          refine add_nonneg (add_nonneg (mul_nonneg (le_of_lt hγ_pos) (triCount_nonneg _ _ _ _ _ _)) (by positivity)) ?_
          split_ifs
          · exact le_refl 0
          · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
              (bipDens_nonneg _ _ _) (bipDens_nonneg _ _ _)) (bipDens_nonneg _ _ _))
              (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (abs_nonneg _)
          · exact le_refl 0
      have hsum1 : ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
          ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
            γ * cellTriples P a b c α1 α2 α3 = γ * (n : ℝ) ^ 3 := by
        rw [sum6_mul]
        rw [← sum_triadIdx (f := fun u : TriadIdx P.t P.ℓ =>
          cellTriples P u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2), sum_cellTriples_eq_cube P]
      have hsum2 : ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
          ∑ _α1 : Fin P.ℓ, ∑ _α2 : Fin P.ℓ, ∑ _α3 : Fin P.ℓ,
            10 * ε_p_P * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ) ≤
          (η' / 100) * (n : ℝ) ^ 3 := by
        have heq : ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
            ∑ _α1 : Fin P.ℓ, ∑ _α2 : Fin P.ℓ, ∑ _α3 : Fin P.ℓ,
              10 * ε_p_P * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ) =
            10 * (P.ℓ : ℝ) ^ 3 * ε_p_P * (n : ℝ) ^ 3 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          calc ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
                  (P.ℓ : ℝ) * ((P.ℓ : ℝ) * ((P.ℓ : ℝ) *
                    (10 * ε_p_P * ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ))))
              = (10 * (P.ℓ : ℝ) ^ 3 * ε_p_P) *
                  ((∑ a : Fin P.t, ((cluster P a).card : ℝ)) *
                   (∑ b : Fin P.t, ((cluster P b).card : ℝ)) *
                   (∑ c : Fin P.t, ((cluster P c).card : ℝ))) := by
                simp only [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => by ring
            _ = 10 * (P.ℓ : ℝ) ^ 3 * ε_p_P * (n : ℝ) ^ 3 := by
                rw [show ∑ a : Fin P.t, ((cluster P a).card : ℝ) = (n : ℝ) from sum_vCluster_card_real P.vcol]
                ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right hεpP_bnd (pow_nonneg (Nat.cast_nonneg n) 3)
      have hsum3 : ∑ a : Fin P.t, ∑ b : Fin P.t, ∑ c : Fin P.t,
          ∑ α1 : Fin P.ℓ, ∑ α2 : Fin P.ℓ, ∑ α3 : Fin P.ℓ,
            (if a = b ∨ a = c ∨ b = c ∨ (a, b) ∈ badP ∨ (a, c) ∈ badP ∨ (b, c) ∈ badP then 0
             else if GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) α1 ∧
                GoodPair R q0 dP_min dS_min ε_p (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) α2 ∧
                GoodPair R q0 dP_min dS_min ε_p (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) α3 then
               bipDens (pairRel P α1) (cluster P a) (cluster P b) *
               bipDens (pairRel P α2) (cluster P a) (cluster P c) *
               bipDens (pairRel P α3) (cluster P b) (cluster P c) *
               ((cluster P a).card : ℝ) * ((cluster P b).card : ℝ) * ((cluster P c).card : ℝ) *
               |triDens (adjH H)
                  (pairRel S (pickColor S.hℓ q0 (subClOf hsub a (x0 a)) (subClOf hsub b (x0 b)) (some α1)))
                  (pairRel S (pickColor S.hℓ q0 (subClOf hsub a (x0 a)) (subClOf hsub c (x0 c)) (some α2)))
                  (pairRel S (pickColor S.hℓ q0 (subClOf hsub b (x0 b)) (subClOf hsub c (x0 c)) (some α3)))
                  (cluster S (subClOf hsub a (x0 a))) (cluster S (subClOf hsub b (x0 b))) (cluster S (subClOf hsub c (x0 c))) -
                 triDens (adjH H) (pairRel P α1) (pairRel P α2) (pairRel P α3)
                  (cluster P a) (cluster P b) (cluster P c)|
             else 0) ≤ (η' / 20) * (n : ℝ) ^ 3 := by
        calc _ = (n : ℝ) ^ 3 * devOf hsub (adjH H) dP_min dS_min ε_p ε_p_P q0 x0 := by
              unfold devOf
              dsimp only [badP]
              have hn_pos : (0 : ℝ) < (n : ℝ) := by
                have : 0 < n := by omega
                exact Nat.cast_pos.mpr this
              rw [← mul_assoc, mul_one_div_cancel (ne_of_gt (pow_pos hn_pos 3)), one_mul]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun c _ => ?_
              by_cases hskip : a = b ∨ a = c ∨ b = c ∨ (a, b) ∈ badBipPairs P.vcol P.pcol ε_p_P ∨
                  (a, c) ∈ badBipPairs P.vcol P.pcol ε_p_P ∨ (b, c) ∈ badBipPairs P.vcol P.pcol ε_p_P
              · simp only [hskip, ↓reduceIte, Finset.sum_const_zero]
              · simp only [hskip, ↓reduceIte]
          _ ≤ (η' / 20) * (n : ℝ) ^ 3 := by
              have hmul := mul_le_mul_of_nonneg_left hx0_dev (pow_nonneg (Nat.cast_nonneg n) 3)
              linarith
      have hle4 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
        Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
        Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) =>
        Finset.sum_le_sum fun α1 (_ : α1 ∈ Finset.univ) =>
        Finset.sum_le_sum fun α2 (_ : α2 ∈ Finset.univ) =>
        Finset.sum_le_sum fun α3 (_ : α3 ∈ Finset.univ) =>
        hpt4 a b c α1 α2 α3
      rw [sum6_add, sum6_add] at hle4
      linarith [show (γ + η' / 100 + η' / 20) * (n : ℝ) ^ 3 =
        γ * (n : ℝ) ^ 3 + (η' / 100) * (n : ℝ) ^ 3 + (η' / 20) * (n : ℝ) ^ 3 by ring]
    have hle_all := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
      Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) =>
      Finset.sum_le_sum fun α1 (_ : α1 ∈ Finset.univ) =>
      Finset.sum_le_sum fun α2 (_ : α2 ∈ Finset.univ) =>
      Finset.sum_le_sum fun α3 (_ : α3 ∈ Finset.univ) =>
      hcell_le a b c α1 α2 α3
    rw [sum6_add, sum6_add, sum6_add] at hle_all
    have hcoeff : (η' / 50 + η' / 25 + 3 * η' / 25 + (γ + η' / 100 + η' / 20)) * (n : ℝ) ^ 3 ≤
        (η' / 2) * (n : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (Nat.cast_nonneg n) 3)
    linarith [show (η' / 50 + η' / 25 + 3 * η' / 25 + (γ + η' / 100 + η' / 20)) * (n : ℝ) ^ 3 =
      (η' / 50) * (n : ℝ) ^ 3 + (η' / 25) * (n : ℝ) ^ 3 + (3 * η' / 25) * (n : ℝ) ^ 3 +
      (γ + η' / 100 + η' / 20) * (n : ℝ) ^ 3 by ring]
  have h6 : 6 * (((H \ G).card : ℝ) + ((G \ H).card : ℝ)) ≤ 6 * (η' * (n.choose 3 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hchoose3 (le_of_lt hη')
    linarith [show η' * ((n : ℝ) ^ 3 / 2) = (η' / 2) * (n : ℝ) ^ 3 by ring,
              show η' * (6 * (n.choose 3 : ℝ)) = 6 * (η' * (n.choose 3 : ℝ)) by ring]
  linarith

set_option maxHeartbeats 2400000 in
private lemma build_cleaned_hypergraph
    (hTriCount : TriCountStmt)
    {n : ℕ} {P S : Partition3 n} {R : Refines S P} {m R_ram : ℕ}
    (hsub : IsSubdiv S P R m) (hR4 : 4 ≤ R_ram) (hRm : R_ram ≤ m)
    (heqP : IsEquitable P) (heqS : IsEquitable S) (hn : 2 * S.t ≤ n) (hn10 : 10 ≤ n)
    (H : Finset (Finset (Fin n))) (hH_sub : H ⊆ Finset.univ.powersetCard 3)
    (hH_noK4 : ¬ H.ContainsCompleteHypergraph 3 4)
    {η' γ δ dP_min dS_min ε_p ε_p_P ε_S ε_t_cnt : ℝ}
    (hη' : 0 < η') (hγ_eq : γ = η' / 12) (hγ4 : γ ≤ 1 / 4)
    (hδ : 0 < δ) (hdS : 0 < dS_min) (hεp : 0 < ε_p) (hεpP : 0 < ε_p_P)
    (hεS : 0 < ε_S) (hεt : 0 < ε_t_cnt)
    (hεS_le_t : ε_S ≤ ε_t_cnt)
    (hT_min : 12 / (P.t : ℝ) ≤ η' / 50)
    (hbadP_bnd : ((badBipPairs P.vcol P.pcol ε_p_P).card : ℝ) ≤ (η' / 300) * (P.t : ℝ) ^ 2)
    (hεpP_bnd : 10 * (P.ℓ : ℝ) ^ 3 * ε_p_P ≤ η' / 100)
    (hεp_tri : 10 * ε_p ≤ dS_min ^ 3 / 2)
    (hεt_bnd : 10 * ε_t_cnt ≤ γ ^ 4 / 10)
    (hδ_bnd : δ * (2 * (S.t : ℝ)) ^ 4 / dS_min ^ 6 ≤ γ ^ 4 / 10)
    (hH_fewE1 : ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
      (fun S4 => (H.hypergraphInduce S4).card = 1)).card : ℝ) ≤ δ * (n.choose 4 : ℝ))
    (hK4 : ∀ (Hf : Fin 4 → Fin n → Fin n → Fin n → Bool)
      (Pf : Fin 4 → Fin 4 → Fin n → Fin n → Bool) (U : Fin 4 → Finset (Fin n)),
      (∀ i j : Fin 4, i < j → IsBipReg (Pf i j) (U i) (U j) ε_p ∧ dS_min ≤ bipDens (Pf i j) (U i) (U j)) →
      IsTriadReg (Hf 0) (Pf 0 1) (Pf 0 2) (Pf 1 2) (U 0) (U 1) (U 2) ε_t_cnt →
      IsTriadReg (Hf 1) (Pf 0 1) (Pf 0 3) (Pf 1 3) (U 0) (U 1) (U 3) ε_t_cnt →
      IsTriadReg (Hf 2) (Pf 0 2) (Pf 0 3) (Pf 2 3) (U 0) (U 2) (U 3) ε_t_cnt →
      IsTriadReg (Hf 3) (Pf 1 2) (Pf 1 3) (Pf 2 3) (U 1) (U 2) (U 3) ε_t_cnt →
      let dp := bipDens (Pf 0 1) (U 0) (U 1) * bipDens (Pf 0 2) (U 0) (U 2) *
        bipDens (Pf 0 3) (U 0) (U 3) * bipDens (Pf 1 2) (U 1) (U 2) *
        bipDens (Pf 1 3) (U 1) (U 3) * bipDens (Pf 2 3) (U 2) (U 3) *
        (U 0).card * (U 1).card * (U 2).card * (U 3).card
      |k4HyperCount (Hf 0) (Hf 1) (Hf 2) (Hf 3)
        (Pf 0 1) (Pf 0 2) (Pf 0 3) (Pf 1 2) (Pf 1 3) (Pf 2 3) (U 0) (U 1) (U 2) (U 3) -
       triDens (Hf 0) (Pf 0 1) (Pf 0 2) (Pf 1 2) (U 0) (U 1) (U 2) *
       triDens (Hf 1) (Pf 0 1) (Pf 0 3) (Pf 1 3) (U 0) (U 1) (U 3) *
       triDens (Hf 2) (Pf 0 2) (Pf 0 3) (Pf 2 3) (U 0) (U 2) (U 3) *
       triDens (Hf 3) (Pf 1 2) (Pf 1 3) (Pf 2 3) (U 1) (U 2) (U 3) * dp| ≤ 10 * ε_t_cnt * dp)
    (q0 : ChoiceIdx S.t P.ℓ → Fin S.ℓ)
    (Y0 : Fin P.t → Finset (Fin m))
    (hY0_card : ∀ a, (Y0 a).card = R_ram)
    (hY0_good : ∀ f : Fin P.t → Fin m, (∀ a, f a ∈ Y0 a) →
      lossOf hsub dP_min dS_min ε_p q0 f ≤ η' / 25 ∧
      devOf hsub (adjH H) dP_min dS_min ε_p ε_p_P q0 f ≤ η' / 20)
    (hY0_pair : ∀ a b : Fin P.t, ∀ i ∈ Y0 a, ∀ j ∈ Y0 b,
      subClOf hsub a i ≠ subClOf hsub b j →
      (subClOf hsub a i, subClOf hsub b j) ∉ badBipPairs S.vcol S.pcol ε_p ∧
      (subClOf hsub a i, subClOf hsub b j) ∉ badFreePairs dS_min q0)
    (hY0_tri : ∀ a b c : Fin P.t, ∀ i ∈ Y0 a, ∀ j ∈ Y0 b, ∀ k ∈ Y0 c,
      subClOf hsub a i ≠ subClOf hsub b j →
      subClOf hsub a i ≠ subClOf hsub c k →
      subClOf hsub b j ≠ subClOf hsub c k →
      (subClOf hsub a i, subClOf hsub b j, subClOf hsub c k) ∉
        badFineTriples R (adjH H) dP_min dS_min ε_p ε_S q0)
    (hRam_R : ∀ m' ≥ R_ram,
      ∀ (col3 : Fin P.t → Fin m' → Fin m' → Fin m' → Fin (ramseyColorCount P.ℓ))
        (col21 : Fin P.t → Fin P.t → Fin m' → Fin m' → Fin m' → Fin (ramseyColorCount P.ℓ))
        (col111 : Fin P.t → Fin P.t → Fin P.t → Fin m' → Fin m' → Fin m' → Fin (ramseyColorCount P.ℓ))
        (col2 : Fin P.t → Fin P.t → Fin m' → Fin m' → Fin (ramseyColorCount P.ℓ)),
      ∃ (s : Fin P.t → Fin 4 → Fin m') (c3 : Fin P.t → Fin (ramseyColorCount P.ℓ))
        (c21 : Fin P.t → Fin P.t → Fin (ramseyColorCount P.ℓ))
        (c111 : Fin P.t → Fin P.t → Fin P.t → Fin (ramseyColorCount P.ℓ))
        (c2 : Fin P.t → Fin P.t → Fin (ramseyColorCount P.ℓ)),
        (∀ a, StrictMono (s a)) ∧
        (∀ a (i j k : Fin 4), i < j → j < k → col3 a (s a i) (s a j) (s a k) = c3 a) ∧
        (∀ a b, a ≠ b → ∀ (i j k : Fin 4), i < j → col21 a b (s a i) (s a j) (s b k) = c21 a b) ∧
        (∀ a b c, a ≠ b → a ≠ c → b ≠ c → ∀ (i j k : Fin 4),
          col111 a b c (s a i) (s b j) (s c k) = c111 a b c) ∧
        (∀ a b (i j : Fin 4), (a ≠ b ∨ i < j) → col2 a b (s a i) (s b j) = c2 a b)) :
    ∃ G : Finset (Finset (Fin n)), G ⊆ Finset.univ.powersetCard 3 ∧
      ¬ G.ContainsCompleteHypergraph 3 4 ∧
      (∀ S4 : Finset (Fin n), S4.card = 4 → (G.hypergraphInduce S4).card ≠ 1) ∧
      (((H \ G).card : ℝ) + ((G \ H).card : ℝ)) ≤ η' * (n.choose 3 : ℝ) := by
  have hγ_pos : 0 < γ := by rw [hγ_eq]; positivity
  -- Step 1: Apply multipartite Ramsey on Y0
  let emb (a : Fin P.t) : Fin R_ram ↪o Fin m := (Y0 a).orderEmbOfFin (hY0_card a)
  let uOf (a : Fin P.t) (r : Fin R_ram) : Fin S.t := subClOf hsub a (emb a r)
  let C := ramseyColorCount P.ℓ
  have hC1 : Fintype.card (Fin 3) ≤ C :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : Fintype.card (Option (Fin P.ℓ) × Option (Fin P.ℓ) → Fin 3) ≤ C :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hC3 : Fintype.card (Option (Fin P.ℓ) × Option (Fin P.ℓ) × Option (Fin P.ℓ) → Fin 3) ≤ C :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hC4 : Fintype.card (Fin P.ℓ → Bool) ≤ C :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  let enc1 : Fin 3 → Fin C := fun x => (Fintype.equivFin _ x).castLE hC1
  let enc2 : (Option (Fin P.ℓ) × Option (Fin P.ℓ) → Fin 3) → Fin C :=
    fun x => (Fintype.equivFin _ x).castLE hC2
  let enc3 : (Option (Fin P.ℓ) × Option (Fin P.ℓ) × Option (Fin P.ℓ) → Fin 3) → Fin C :=
    fun x => (Fintype.equivFin _ x).castLE hC3
  let enc4 : (Fin P.ℓ → Bool) → Fin C := fun x => (Fintype.equivFin _ x).castLE hC4
  have henc1 : Function.Injective enc1 := fun _ _ h => (Fintype.equivFin _).injective (Fin.castLE_injective hC1 h)
  have henc2 : Function.Injective enc2 := fun _ _ h => (Fintype.equivFin _).injective (Fin.castLE_injective hC2 h)
  have henc3 : Function.Injective enc3 := fun _ _ h => (Fintype.equivFin _).injective (Fin.castLE_injective hC3 h)
  have henc4 : Function.Injective enc4 := fun _ _ h => (Fintype.equivFin _).injective (Fin.castLE_injective hC4 h)
  let col3_raw (a : Fin P.t) (i j k : Fin R_ram) : Fin 3 :=
    round3 γ (triDens (adjH H)
      (pairRel S (pickColor S.hℓ q0 (uOf a i) (uOf a j) none))
      (pairRel S (pickColor S.hℓ q0 (uOf a i) (uOf a k) none))
      (pairRel S (pickColor S.hℓ q0 (uOf a j) (uOf a k) none))
      (cluster S (uOf a i)) (cluster S (uOf a j)) (cluster S (uOf a k)))
  let col21_raw (a b : Fin P.t) (i j k : Fin R_ram) : Option (Fin P.ℓ) × Option (Fin P.ℓ) → Fin 3 :=
    fun p => round3 γ (triDens (adjH H)
      (pairRel S (pickColor S.hℓ q0 (uOf a i) (uOf a j) none))
      (pairRel S (pickColor S.hℓ q0 (uOf a i) (uOf b k) p.1))
      (pairRel S (pickColor S.hℓ q0 (uOf a j) (uOf b k) p.2))
      (cluster S (uOf a i)) (cluster S (uOf a j)) (cluster S (uOf b k)))
  let col111_raw (a b c : Fin P.t) (i j k : Fin R_ram) :
      Option (Fin P.ℓ) × Option (Fin P.ℓ) × Option (Fin P.ℓ) → Fin 3 :=
    fun p => round3 γ (triDens (adjH H)
      (pairRel S (pickColor S.hℓ q0 (uOf a i) (uOf b j) p.1))
      (pairRel S (pickColor S.hℓ q0 (uOf a i) (uOf c k) p.2.1))
      (pairRel S (pickColor S.hℓ q0 (uOf b j) (uOf c k) p.2.2))
      (cluster S (uOf a i)) (cluster S (uOf b j)) (cluster S (uOf c k)))
  let col2_raw (a b : Fin P.t) (i j : Fin R_ram) : Fin P.ℓ → Bool :=
    fun α => decide (GoodPair R q0 dP_min dS_min ε_p (uOf a i) (uOf b j) α)
  obtain ⟨s', c3, c21, c111, c2, hs'_mono, hc3, hc21, hc111, hc2⟩ :=
    hRam_R R_ram (le_refl R_ram)
      (fun a i j k => enc1 (col3_raw a i j k))
      (fun a b i j k => enc2 (col21_raw a b i j k))
      (fun a b c i j k => enc3 (col111_raw a b c i j k))
      (fun a b i j => enc4 (col2_raw a b i j))
  -- Homogeneity in raw color spaces
  have hhom3 : ∀ a (i j k : Fin 4), i < j → j < k →
      col3_raw a (s' a i) (s' a j) (s' a k) = col3_raw a (s' a 0) (s' a 1) (s' a 2) := by
    intro a i j k hij hjk
    exact henc1 ((hc3 a i j k hij hjk).trans (hc3 a 0 1 2 (by decide) (by decide)).symm)
  have hhom21 : ∀ a b, a ≠ b → ∀ (i j k : Fin 4), i < j →
      col21_raw a b (s' a i) (s' a j) (s' b k) = col21_raw a b (s' a 0) (s' a 1) (s' b 0) := by
    intro a b hab i j k hij
    exact henc2 ((hc21 a b hab i j k hij).trans (hc21 a b hab 0 1 0 (by decide)).symm)
  have hhom111 : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → ∀ (i j k : Fin 4),
      col111_raw a b c (s' a i) (s' b j) (s' c k) = col111_raw a b c (s' a 0) (s' b 0) (s' c 0) := by
    intro a b c hab hac hbc i j k
    exact henc3 ((hc111 a b c hab hac hbc i j k).trans (hc111 a b c hab hac hbc 0 0 0).symm)
  have hhom2 : ∀ a b, a ≠ b → ∀ (i j : Fin 4) (α : Fin P.ℓ),
      GoodPair R q0 dP_min dS_min ε_p (uOf a (s' a i)) (uOf b (s' b j)) α ↔
      GoodPair R q0 dP_min dS_min ε_p (uOf a (s' a 0)) (uOf b (s' b 0)) α := by
    intro a b hab i j α
    have h := congrFun (henc4 ((hc2 a b i j (Or.inl hab)).trans (hc2 a b 0 0 (Or.inl hab)).symm)) α
    simpa [col2_raw] using h
  -- Shorthands for representative fine clusters and effective labels
  let xRep (a : Fin P.t) (i : Fin 4) : Fin S.t := uOf a (s' a i)
  have hxRep_mem : ∀ a (i : Fin 4), emb a (s' a i) ∈ Y0 a :=
    fun a i => Finset.orderEmbOfFin_mem (Y0 a) (hY0_card a) (s' a i)
  have hxRep_vproj : ∀ a (i : Fin 4), R.vproj (xRep a i) = a :=
    fun a i => subClOf_vproj hsub a (emb a (s' a i))
  have hxRep_ne : ∀ a b (i j : Fin 4), (a ≠ b ∨ i ≠ j) → xRep a i ≠ xRep b j := by
    intro a b i j hne heq
    rcases hne with hab | hij
    · exact hab ((hxRep_vproj a i).symm.trans (heq ▸ hxRep_vproj b j))
    · by_cases hab : a = b
      · subst hab
        have h1 : emb a (s' a i) = emb a (s' a j) := (subClOf hsub a).injective heq
        have h2 : s' a i = s' a j := (emb a).injective h1
        exact hij ((hs'_mono a).injective h2)
      · exact hab ((hxRep_vproj a i).symm.trans (heq ▸ hxRep_vproj b j))
  let effLab (a b : Fin P.t) (α : Fin P.ℓ) : Option (Fin P.ℓ) :=
    if GoodPair R q0 dP_min dS_min ε_p (xRep a 0) (xRep b 0) α then some α else none
  have heffLab_symm : ∀ a b α, effLab a b α = effLab b a α := by
    intro a b α
    unfold effLab
    simp only [goodPair_symm R q0 dP_min dS_min ε_p (xRep a 0) (xRep b 0) α]
  -- Define keepTriple on any triple (x, y, z)
  let keepTriple (x y z : Fin n) : Bool :=
    let a := P.vcol x
    let b := P.vcol y
    let c := P.vcol z
    if a ≠ b ∧ a ≠ c ∧ b ≠ c then
      let r := col111_raw a b c (s' a 0) (s' b 0) (s' c 0)
        (effLab a b (P.pcol x y), effLab a c (P.pcol x z), effLab b c (P.pcol y z))
      if r = 0 then false else if r = 1 then true else adjH H x y z
    else if a = b ∧ a ≠ c then
      decide (col21_raw a c (s' a 0) (s' a 1) (s' c 0)
        (effLab a c (P.pcol x z), effLab a c (P.pcol y z)) = 1)
    else if a = c ∧ a ≠ b then
      decide (col21_raw a b (s' a 0) (s' a 1) (s' b 0)
        (effLab a b (P.pcol x y), effLab a b (P.pcol z y)) = 1)
    else if b = c ∧ a ≠ b then
      decide (col21_raw b a (s' b 0) (s' b 1) (s' a 0)
        (effLab b a (P.pcol y x), effLab b a (P.pcol z x)) = 1)
    else
      decide (col3_raw a (s' a 0) (s' a 1) (s' a 2) = 1)
  -- Define the cleaned hypergraph G
  let G : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun e =>
      if h : e.card = 3 then
        keepTriple (e.orderEmbOfFin h 0) (e.orderEmbOfFin h 1) (e.orderEmbOfFin h 2) = true
      else false)
  have hG_sub : G ⊆ Finset.univ.powersetCard 3 := Finset.filter_subset _ _
  have hG_mem_ord : ∀ {x y z : Fin n}, x < y → y < z →
      (({x, y, z} : Finset (Fin n)) ∈ G ↔ keepTriple x y z = true) := by
    intro x y z hxy hyz
    have hc : ({x, y, z} : Finset (Fin n)).card = 3 := by
      simp [Finset.card_insert_of_notMem, ne_of_lt hxy, ne_of_lt (lt_trans hxy hyz), ne_of_lt hyz]
    have hmem3 : ({x, y, z} : Finset (Fin n)) ∈ (Finset.univ : Finset (Fin n)).powersetCard 3 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩
    have ⟨h0, h1, h2⟩ := orderEmbOfFin_3_eq hxy hyz hc
    simp only [G, Finset.mem_filter, hmem3, true_and, dif_pos hc, h0, h1, h2]
  -- Step 2: Induced-freeness (no K4, no E1) via four_triad_density_bounds + four_density_dichotomy
  have hord4 : ∀ v0 v1 v2 v3 : Fin n, v0 < v1 → v1 < v2 → v2 < v3 →
      let cnt := (if ({v0, v1, v2} : Finset (Fin n)) ∈ G then 1 else 0) +
        (if ({v0, v1, v3} : Finset (Fin n)) ∈ G then 1 else 0) +
        (if ({v0, v2, v3} : Finset (Fin n)) ∈ G then 1 else 0) +
        (if ({v1, v2, v3} : Finset (Fin n)) ∈ G then 1 else 0)
      cnt ≠ 1 ∧ cnt ≠ 4 := by
    intro v0 v1 v2 v3 h01 h12 h23
    let v : Fin 4 → Fin n := fun r => match r with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3
    let a : Fin 4 → Fin P.t := fun r => P.vcol (v r)
    let idx : Fin 4 → Fin 4 := multIdx a
    have hidx_lt : ∀ r t : Fin 4, r < t → a r = a t → idx r < idx t :=
      fun r t hrt hart => multIdx_lt a r t hrt hart
    let u : Fin 4 → Fin S.t := fun r => xRep (a r) (idx r)
    have hu_inj : Function.Injective u := by
      intro r t heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · by_cases ha : a r = a t
        · exact hxRep_ne (a r) (a t) (idx r) (idx t) (Or.inr (ne_of_lt (hidx_lt r t hlt ha))) heq
        · exact hxRep_ne (a r) (a t) (idx r) (idx t) (Or.inl ha) heq
      · by_cases ha : a t = a r
        · exact hxRep_ne (a t) (a r) (idx t) (idx r) (Or.inr (ne_of_lt (hidx_lt t r hgt ha))) heq.symm
        · exact hxRep_ne (a t) (a r) (idx t) (idx r) (Or.inl ha) heq.symm
    let lab (r t : Fin 4) : Option (Fin P.ℓ) :=
      if a r = a t then none else effLab (a r) (a t) (P.pcol (v r) (v t))
    have hlab_good : ∀ r t : Fin 4, ∀ α, lab r t = some α →
        GoodPair R q0 dP_min dS_min ε_p (u r) (u t) α := by
      intro r t α hlab
      dsimp only [lab] at hlab
      by_cases ha : a r = a t
      · rw [if_pos ha] at hlab; cases hlab
      · rw [if_neg ha] at hlab
        unfold effLab at hlab
        by_cases hgp : GoodPair R q0 dP_min dS_min ε_p (xRep (a r) 0) (xRep (a t) 0) (P.pcol (v r) (v t))
        · rw [if_pos hgp] at hlab
          cases hlab
          exact (hhom2 (a r) (a t) ha (idx r) (idx t) _).mpr hgp
        · rw [if_neg hgp] at hlab
          cases hlab
    let Pf (r t : Fin 4) : Fin n → Fin n → Bool :=
      pairRel S (pickColor S.hℓ q0 (u r) (u t) (lab r t))
    have hPf_reg_dens : ∀ r t : Fin 4, r < t →
        IsBipReg (Pf r t) (cluster S (u r)) (cluster S (u t)) ε_p ∧
        dS_min ≤ bipDens (Pf r t) (cluster S (u r)) (cluster S (u t)) := by
      intro r t hrt
      have hurt : u r ≠ u t := fun h => ne_of_lt hrt (hu_inj h)
      have hpair := hY0_pair (a r) (a t) (emb (a r) (s' (a r) (idx r))) (hxRep_mem (a r) (idx r))
        (emb (a t) (s' (a t) (idx t))) (hxRep_mem (a t) (idx t)) hurt
      have hreg : IsBipReg (Pf r t) (cluster S (u r)) (cluster S (u t)) ε_p := by
        have hnb := hpair.1
        simp only [badBipPairs, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hnb
        exact hnb (pickColor S.hℓ q0 (u r) (u t) (lab r t))
      have hdens : dS_min ≤ bipDens (Pf r t) (cluster S (u r)) (cluster S (u t)) := by
        cases hlt : lab r t with
        | none =>
          have hnf := hpair.2
          simp only [badFreePairs, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hnf
          simpa [Pf, hlt] using hnf hurt
        | some α =>
          have hgp := hlab_good r t α hlt
          simpa [Pf, hlt] using hgp.2.2.2.2.2
      exact ⟨hreg, hdens⟩
    have hTri_reg : ∀ r s t : Fin 4, r < s → s < t →
        IsTriadReg (adjH H) (Pf r s) (Pf r t) (Pf s t)
          (cluster S (u r)) (cluster S (u s)) (cluster S (u t)) ε_t_cnt := by
      intro r s t hrs hst
      have hurs : u r ≠ u s := fun h => ne_of_lt hrs (hu_inj h)
      have hurt : u r ≠ u t := fun h => ne_of_lt (lt_trans hrs hst) (hu_inj h)
      have hust : u s ≠ u t := fun h => ne_of_lt hst (hu_inj h)
      have hnb1 := (hY0_pair (a r) (a s) _ (hxRep_mem (a r) (idx r)) _ (hxRep_mem (a s) (idx s)) hurs).1
      have hnb2 := (hY0_pair (a r) (a t) _ (hxRep_mem (a r) (idx r)) _ (hxRep_mem (a t) (idx t)) hurt).1
      have hnb3 := (hY0_pair (a s) (a t) _ (hxRep_mem (a s) (idx s)) _ (hxRep_mem (a t) (idx t)) hust).1
      have hnt := hY0_tri (a r) (a s) (a t)
        _ (hxRep_mem (a r) (idx r)) _ (hxRep_mem (a s) (idx s)) _ (hxRep_mem (a t) (idx t))
        hurs hurt hust
      have hregS : IsTriadReg (adjH H) (Pf r s) (Pf r t) (Pf s t)
          (cluster S (u r)) (cluster S (u s)) (cluster S (u t)) ε_S := by
        by_contra hnot
        apply hnt
        simp only [badFineTriples, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hurs, hurt, hust, hnb1, hnb2, hnb3, lab r s, lab r t, lab s t,
          hlab_good r s, hlab_good r t, hlab_good s t, hnot⟩
      exact isTriadReg_mono (le_of_lt hεS) hεS_le_t hregS
    -- Apply four_triad_density_bounds
    have ⟨hk4, he1, he2, he3, he4⟩ := four_triad_density_bounds hTriCount heqS hn hH_sub hH_noK4
      hδ hγ_pos hεt hdS hεp hH_fewE1 hεp_tri hεt_bnd hδ_bnd hK4 u hu_inj Pf hPf_reg_dens
      (hTri_reg 0 1 2 (by decide) (by decide))
      (hTri_reg 0 1 3 (by decide) (by decide))
      (hTri_reg 0 2 3 (by decide) (by decide))
      (hTri_reg 1 2 3 (by decide) (by decide))
    -- Match keepTriple on any r < s < t with round3 γ of fine triad density
    have hmatch : ∀ r s t : Fin 4, r < s → s < t →
        let p := triDens (adjH H) (Pf r s) (Pf r t) (Pf s t)
          (cluster S (u r)) (cluster S (u s)) (cluster S (u t))
        (round3 γ p = 0 → keepTriple (v r) (v s) (v t) = false) ∧
        (round3 γ p = 1 → keepTriple (v r) (v s) (v t) = true) := by
      intro r s t hrs hst p
      have hsym_S : ∀ β x y, pairRel S β x y = pairRel S β y x := fun β x y => by
        simp [pairRel, S.pcol_symm]
      have hsym_H12 : ∀ x y z, adjH H x y z = adjH H y x z := adjH_perm12 H
      have hsym_H23 : ∀ x y z, adjH H x y z = adjH H x z y := adjH_perm23 H
      dsimp only [keepTriple]
      change (round3 γ p = 0 → _) ∧ (round3 γ p = 1 → _)
      by_cases h1 : a r ≠ a s ∧ a r ≠ a t ∧ a s ≠ a t
      · rw [if_pos h1]
        have heq_r : col111_raw (a r) (a s) (a t) (s' (a r) 0) (s' (a s) 0) (s' (a t) 0)
            (effLab (a r) (a s) (P.pcol (v r) (v s)),
             effLab (a r) (a t) (P.pcol (v r) (v t)),
             effLab (a s) (a t) (P.pcol (v s) (v t))) = round3 γ p := by
          rw [← hhom111 (a r) (a s) (a t) h1.1 h1.2.1 h1.2.2 (idx r) (idx s) (idx t)]
          simp only [col111_raw, p, Pf, lab, h1.1, h1.2.1, h1.2.2, ↓reduceIte, u, xRep]
        rw [heq_r]
        exact ⟨fun h0 => by simp [h0], fun h1' => by simp [h1']⟩
      · rw [if_neg h1]
        by_cases h2 : a r = a s ∧ a r ≠ a t
        · rw [if_pos h2]
          have hlt_rs : idx r < idx s := hidx_lt r s hrs h2.1
          have heq_r : col21_raw (a r) (a t) (s' (a r) 0) (s' (a r) 1) (s' (a t) 0)
              (effLab (a r) (a t) (P.pcol (v r) (v t)),
               effLab (a r) (a t) (P.pcol (v s) (v t))) = round3 γ p := by
            rw [← hhom21 (a r) (a t) h2.2 (idx r) (idx s) (idx t) hlt_rs]
            have hst_ne : a s ≠ a t := by rw [← h2.1]; exact h2.2
            have hlab_rs : lab r s = none := by simp [lab, h2.1]
            have hlab_rt : lab r t = effLab (a r) (a t) (P.pcol (v r) (v t)) := by simp [lab, h2.2]
            have hlab_st : lab s t = effLab (a r) (a t) (P.pcol (v s) (v t)) := by
              simp [lab, ← h2.1, h2.2]
            simp only [col21_raw, p, Pf, hlab_rs, hlab_rt, hlab_st, u, xRep, ← h2.1]
          rw [heq_r]
          exact ⟨fun h0 => by simp [h0], fun h1' => by simp [h1']⟩
        · rw [if_neg h2]
          by_cases h3 : a r = a t ∧ a r ≠ a s
          · rw [if_pos h3]
            have hlt_rt : idx r < idx t := hidx_lt r t (lt_trans hrs hst) h3.1
            have heq_r : col21_raw (a r) (a s) (s' (a r) 0) (s' (a r) 1) (s' (a s) 0)
                (effLab (a r) (a s) (P.pcol (v r) (v s)),
                 effLab (a r) (a s) (P.pcol (v t) (v s))) = round3 γ p := by
              rw [← hhom21 (a r) (a s) h3.2 (idx r) (idx t) (idx s) hlt_rt]
              dsimp only [col21_raw, p]
              congr 1
              rw [triDens_swap23 hsym_H23 (hsym_S _)]
              have hlab_rs : lab r s = effLab (a r) (a s) (P.pcol (v r) (v s)) := by
                simp [lab, h3.2]
              have hlab_rt : lab r t = none := by simp [lab, h3.1]
              have hlab_st : lab s t = effLab (a r) (a s) (P.pcol (v t) (v s)) := by
                simp only [lab, ← h3.1, Ne.symm h3.2, ↓reduceIte, heffLab_symm, P.pcol_symm (v s) (v t)]
              simp only [Pf, hlab_rs, hlab_rt, hlab_st, u, xRep, ← h3.1,
                pickColor_symm S.hℓ q0 (uOf (a r) (s' (a r) (idx t))) (uOf (a s) (s' (a s) (idx s)))]
            rw [heq_r]
            exact ⟨fun h0 => by simp [h0], fun h1' => by simp [h1']⟩
          · rw [if_neg h3]
            by_cases h4 : a s = a t ∧ a r ≠ a s
            · rw [if_pos h4]
              have hlt_st : idx s < idx t := hidx_lt s t hst h4.1
              have heq_r : col21_raw (a s) (a r) (s' (a s) 0) (s' (a s) 1) (s' (a r) 0)
                  (effLab (a s) (a r) (P.pcol (v s) (v r)),
                   effLab (a s) (a r) (P.pcol (v t) (v r))) = round3 γ p := by
                rw [← hhom21 (a s) (a r) (Ne.symm h4.2) (idx s) (idx t) (idx r) hlt_st]
                dsimp only [col21_raw, p]
                congr 1
                rw [triDens_swap23 hsym_H23 (hsym_S _), triDens_swap12 hsym_H12 (hsym_S _)]
                have hlab_st : lab s t = none := by simp [lab, h4.1]
                have hlab_rs : lab r s = effLab (a s) (a r) (P.pcol (v s) (v r)) := by
                  simp only [lab, h4.2, ↓reduceIte, heffLab_symm, P.pcol_symm (v r) (v s)]
                have hlab_rt : lab r t = effLab (a s) (a r) (P.pcol (v t) (v r)) := by
                  simp only [lab, ← h4.1, h4.2, ↓reduceIte, heffLab_symm, P.pcol_symm (v r) (v t)]
                simp only [Pf, hlab_st, hlab_rs, hlab_rt, u, xRep, ← h4.1,
                  pickColor_symm S.hℓ q0 (uOf (a s) (s' (a s) (idx s))) (uOf (a r) (s' (a r) (idx r))),
                  pickColor_symm S.hℓ q0 (uOf (a s) (s' (a s) (idx t))) (uOf (a r) (s' (a r) (idx r)))]
              rw [heq_r]
              exact ⟨fun h0 => by simp [h0], fun h1' => by simp [h1']⟩
            · rw [if_neg h4]
              have heq_all : a r = a s ∧ a s = a t := by
                by_cases hrs' : a r = a s
                · by_cases hrt' : a r = a t
                  · exact ⟨hrs', hrs'.symm.trans hrt'⟩
                  · exact absurd ⟨hrs', hrt'⟩ h2
                · by_cases hrt' : a r = a t
                  · exact absurd ⟨hrt', hrs'⟩ h3
                  · by_cases hst' : a s = a t
                    · exact absurd ⟨hst', hrs'⟩ h4
                    · exact absurd ⟨hrs', hrt', hst'⟩ h1
              have hlt1 : idx r < idx s := hidx_lt r s hrs heq_all.1
              have hlt2 : idx s < idx t := hidx_lt s t hst heq_all.2
              have heq_r : col3_raw (a r) (s' (a r) 0) (s' (a r) 1) (s' (a r) 2) = round3 γ p := by
                rw [← hhom3 (a r) (idx r) (idx s) (idx t) hlt1 hlt2]
                have hlab_rs : lab r s = none := by simp [lab, heq_all.1]
                have hlab_rt : lab r t = none := by simp [lab, heq_all.1.trans heq_all.2]
                have hlab_st : lab s t = none := by simp [lab, heq_all.2]
                have hat : a t = a r := (heq_all.1.trans heq_all.2).symm
                simp only [col3_raw, p, Pf, hlab_rs, hlab_rt, hlab_st, u, xRep, ← heq_all.1, hat]
              rw [heq_r]
              exact ⟨fun h0 => by simp [h0], fun h1' => by simp [h1']⟩
    have hm0 := hmatch 0 1 2 (by decide) (by decide)
    have hm1 := hmatch 0 1 3 (by decide) (by decide)
    have hm2 := hmatch 0 2 3 (by decide) (by decide)
    have hm3 := hmatch 1 2 3 (by decide) (by decide)
    have hα_lt : γ ^ 4 / 5 < γ ^ 4 := by
      have : 0 < γ ^ 4 := by positivity
      linarith
    have hdich := four_density_dichotomy hγ_pos hγ4 hα_lt hk4 he1 he2 he3 he4
      (keepTriple v0 v1 v2) (keepTriple v0 v1 v3) (keepTriple v0 v2 v3) (keepTriple v1 v2 v3)
      hm0.1 hm0.2 hm1.1 hm1.2 hm2.1 hm2.2 hm3.1 hm3.2
    have hmem0 : ({v0, v1, v2} : Finset (Fin n)) ∈ G ↔ keepTriple v0 v1 v2 = true := hG_mem_ord h01 h12
    have hmem1 : ({v0, v1, v3} : Finset (Fin n)) ∈ G ↔ keepTriple v0 v1 v3 = true := hG_mem_ord h01 (lt_trans h12 h23)
    have hmem2 : ({v0, v2, v3} : Finset (Fin n)) ∈ G ↔ keepTriple v0 v2 v3 = true := hG_mem_ord (lt_trans h01 h12) h23
    have hmem3 : ({v1, v2, v3} : Finset (Fin n)) ∈ G ↔ keepTriple v1 v2 v3 = true := hG_mem_ord h12 h23
    simpa only [hmem0, hmem1, hmem2, hmem3] using hdich
  obtain ⟨hG_noK4, hG_noE1⟩ := not_K4_and_no_E1_of_ord4 hG_sub hord4
  -- Step 3: Edit distance bound
  have hedit : ((H \ G).card : ℝ) + ((G \ H).card : ℝ) ≤ η' * (n.choose 3 : ℝ) := by
    have hord_eq := symmDiff_card_eq_ordered hH_sub hG_sub
    have hchoose3 := six_mul_choose3_ge hn10
    -- Symmetry of keepTriple on crossing triples: adjH G x y z = keepTriple x y z
    have hG_cross : ∀ x y z : Fin n,
        P.vcol x ≠ P.vcol y → P.vcol x ≠ P.vcol z → P.vcol y ≠ P.vcol z →
        adjH G x y z = keepTriple x y z := by
      intro x y z hab hac hbc
      have hxy : x ≠ y := fun h => hab (congrArg P.vcol h)
      have hxz : x ≠ z := fun h => hac (congrArg P.vcol h)
      have hyz : y ≠ z := fun h => hbc (congrArg P.vcol h)
      have hsym_S : ∀ β u v, pairRel S β u v = pairRel S β v u := fun β u v => by
        simp [pairRel, S.pcol_symm]
      have hkt_12 : ∀ u v w : Fin n,
          P.vcol u ≠ P.vcol v → P.vcol u ≠ P.vcol w → P.vcol v ≠ P.vcol w →
          keepTriple u v w = keepTriple v u w := by
        intro u v w h1 h2 h3
        dsimp only [keepTriple]
        rw [if_pos (show P.vcol u ≠ P.vcol v ∧ P.vcol u ≠ P.vcol w ∧ P.vcol v ≠ P.vcol w from ⟨h1, h2, h3⟩),
            if_pos (show P.vcol v ≠ P.vcol u ∧ P.vcol v ≠ P.vcol w ∧ P.vcol u ≠ P.vcol w from ⟨h1.symm, h3, h2⟩),
            adjH_perm12 H u v w]
        have hr : col111_raw (P.vcol u) (P.vcol v) (P.vcol w) (s' (P.vcol u) 0) (s' (P.vcol v) 0) (s' (P.vcol w) 0)
            (effLab (P.vcol u) (P.vcol v) (P.pcol u v), effLab (P.vcol u) (P.vcol w) (P.pcol u w),
             effLab (P.vcol v) (P.vcol w) (P.pcol v w)) =
          col111_raw (P.vcol v) (P.vcol u) (P.vcol w) (s' (P.vcol v) 0) (s' (P.vcol u) 0) (s' (P.vcol w) 0)
            (effLab (P.vcol v) (P.vcol u) (P.pcol v u), effLab (P.vcol v) (P.vcol w) (P.pcol v w),
             effLab (P.vcol u) (P.vcol w) (P.pcol u w)) := by
          dsimp only [col111_raw]
          congr 1
          rw [triDens_swap12 (adjH_perm12 H) (hsym_S _), heffLab_symm, P.pcol_symm u v,
              pickColor_symm S.hℓ q0 (uOf (P.vcol u) (s' (P.vcol u) 0)) (uOf (P.vcol v) (s' (P.vcol v) 0))]
        rw [hr]
      have hkt_23 : ∀ u v w : Fin n,
          P.vcol u ≠ P.vcol v → P.vcol u ≠ P.vcol w → P.vcol v ≠ P.vcol w →
          keepTriple u v w = keepTriple u w v := by
        intro u v w h1 h2 h3
        dsimp only [keepTriple]
        rw [if_pos (show P.vcol u ≠ P.vcol v ∧ P.vcol u ≠ P.vcol w ∧ P.vcol v ≠ P.vcol w from ⟨h1, h2, h3⟩),
            if_pos (show P.vcol u ≠ P.vcol w ∧ P.vcol u ≠ P.vcol v ∧ P.vcol w ≠ P.vcol v from ⟨h2, h1, h3.symm⟩),
            adjH_perm23 H u v w]
        have hr : col111_raw (P.vcol u) (P.vcol v) (P.vcol w) (s' (P.vcol u) 0) (s' (P.vcol v) 0) (s' (P.vcol w) 0)
            (effLab (P.vcol u) (P.vcol v) (P.pcol u v), effLab (P.vcol u) (P.vcol w) (P.pcol u w),
             effLab (P.vcol v) (P.vcol w) (P.pcol v w)) =
          col111_raw (P.vcol u) (P.vcol w) (P.vcol v) (s' (P.vcol u) 0) (s' (P.vcol w) 0) (s' (P.vcol v) 0)
            (effLab (P.vcol u) (P.vcol w) (P.pcol u w), effLab (P.vcol u) (P.vcol v) (P.pcol u v),
             effLab (P.vcol w) (P.vcol v) (P.pcol w v)) := by
          dsimp only [col111_raw]
          congr 1
          rw [triDens_swap23 (adjH_perm23 H) (hsym_S _),
              heffLab_symm (P.vcol v) (P.vcol w) (P.pcol v w), P.pcol_symm v w,
              pickColor_symm S.hℓ q0 (uOf (P.vcol v) (s' (P.vcol v) 0)) (uOf (P.vcol w) (s' (P.vcol w) 0))]
        rw [hr]
      have hord_case : ∀ u v w : Fin n, u < v → v < w →
          ({x, y, z} : Finset (Fin n)) = {u, v, w} → keepTriple x y z = keepTriple u v w →
          adjH G x y z = keepTriple x y z := by
        intro u v w huv hvw hset hkt
        rw [hkt]
        apply Bool.eq_iff_iff.mpr
        simp only [adjH, decide_eq_true_eq, hset]
        exact ⟨fun h => (hG_mem_ord huv hvw).mp h.2.2.2,
          fun h => ⟨hxy, hxz, hyz, (hG_mem_ord huv hvw).mpr h⟩⟩
      rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
        rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
        rcases lt_or_gt_of_ne hyz with h3 | h3
      · exact hord_case x y z h1 h3 rfl rfl
      · exact hord_case x z y h2 h3 (finset3_perm132 x y z) (hkt_23 x y z hab hac hbc)
      · exfalso; exact lt_irrefl _ (lt_trans (lt_trans h1 h3) h2)
      · exact hord_case z x y h2 h1 (finset3_perm312 x y z)
          ((hkt_23 x y z hab hac hbc).trans (hkt_12 x z y hac hab hbc.symm))
      · exact hord_case y x z h1 h2 (finset3_perm213 x y z) (hkt_12 x y z hab hac hbc)
      · exfalso; exact lt_irrefl _ (lt_trans (lt_trans h2 h3) h1)
      · exact hord_case y z x h3 h2 (finset3_perm231 x y z)
          ((hkt_12 x y z hab hac hbc).trans (hkt_23 y x z hab.symm hbc hac))
      · exact hord_case z y x h3 h1 (finset3_perm321 x y z)
          (((hkt_12 x y z hab hac hbc).trans (hkt_23 y x z hab.symm hbc hac)).trans
            (hkt_12 y z x hbc hab.symm hac.symm))
    let x0 : Fin P.t → Fin m := fun a => emb a (s' a 0)
    have hx0_good := hY0_good x0 (fun a => hxRep_mem a 0)
    have hS_t_ge_P : P.t ≤ S.t := by
      have hm1 : 1 ≤ m := by omega
      rw [hsub.1]; exact Nat.le_mul_of_pos_right P.t hm1
    have hn_2P : 2 * P.t ≤ n := by omega
    have hG_cross_good : ∀ (x y z : Fin n),
        P.vcol x ≠ P.vcol y → P.vcol x ≠ P.vcol z → P.vcol y ≠ P.vcol z →
        GoodPair R q0 dP_min dS_min ε_p (subClOf hsub (P.vcol x) (x0 (P.vcol x)))
          (subClOf hsub (P.vcol y) (x0 (P.vcol y))) (P.pcol x y) →
        GoodPair R q0 dP_min dS_min ε_p (subClOf hsub (P.vcol x) (x0 (P.vcol x)))
          (subClOf hsub (P.vcol z) (x0 (P.vcol z))) (P.pcol x z) →
        GoodPair R q0 dP_min dS_min ε_p (subClOf hsub (P.vcol y) (x0 (P.vcol y)))
          (subClOf hsub (P.vcol z) (x0 (P.vcol z))) (P.pcol y z) →
        let pS := triDens (adjH H)
          (pairRel S (pickColor S.hℓ q0 (subClOf hsub (P.vcol x) (x0 (P.vcol x)))
            (subClOf hsub (P.vcol y) (x0 (P.vcol y))) (some (P.pcol x y))))
          (pairRel S (pickColor S.hℓ q0 (subClOf hsub (P.vcol x) (x0 (P.vcol x)))
            (subClOf hsub (P.vcol z) (x0 (P.vcol z))) (some (P.pcol x z))))
          (pairRel S (pickColor S.hℓ q0 (subClOf hsub (P.vcol y) (x0 (P.vcol y)))
            (subClOf hsub (P.vcol z) (x0 (P.vcol z))) (some (P.pcol y z))))
          (cluster S (subClOf hsub (P.vcol x) (x0 (P.vcol x))))
          (cluster S (subClOf hsub (P.vcol y) (x0 (P.vcol y))))
          (cluster S (subClOf hsub (P.vcol z) (x0 (P.vcol z))))
        adjH G x y z =
          if round3 γ pS = 0 then false else if round3 γ pS = 1 then true else adjH H x y z := by
      intro x y z hab hac hbc hg1 hg2 hg3
      rw [hG_cross x y z hab hac hbc]
      dsimp only [keepTriple, col111_raw, effLab, xRep, uOf, x0] at hg1 hg2 hg3 ⊢
      rw [if_pos (show P.vcol x ≠ P.vcol y ∧ P.vcol x ≠ P.vcol z ∧ P.vcol y ≠ P.vcol z from ⟨hab, hac, hbc⟩),
          if_pos hg1, if_pos hg2, if_pos hg3]
    exact build_cleaned_hypergraph_edit hTriCount hsub heqP hn_2P hn10 H G hH_sub hG_sub
      hη' hγ_eq hεpP hT_min hbadP_bnd hεpP_bnd q0 x0 hx0_good.1 hx0_good.2 hG_cross_good
  exact ⟨G, hG_sub, hG_noK4, hG_noE1, hedit⟩

private lemma prod_min_one_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) :
    0 < ∏ i ∈ s, min (f i) 1 ∧ ∀ i ∈ s, ∏ j ∈ s, min (f j) 1 ≤ f i := by
  have hpos : ∀ i ∈ s, 0 < min (f i) 1 := fun i hi => lt_min (hf i hi) zero_lt_one
  refine ⟨Finset.prod_pos hpos, fun i hi => ?_⟩
  rw [← Finset.mul_prod_erase s (fun j => min (f j) 1) hi]
  have hrest : ∏ j ∈ s.erase i, min (f j) 1 ≤ 1 :=
    Finset.prod_le_one (fun j hj => le_of_lt (hpos j (Finset.mem_of_mem_erase hj)))
      (fun j _ => min_le_right _ _)
  have hmi : 0 ≤ min (f i) 1 := le_of_lt (hpos i hi)
  calc min (f i) 1 * ∏ j ∈ s.erase i, min (f j) 1
      ≤ min (f i) 1 * 1 := mul_le_mul_of_nonneg_left hrest hmi
    _ = min (f i) 1 := mul_one _
    _ ≤ f i := min_le_left _ _

private lemma delta_bound_aux {γ dg ds s tm : ℝ}
    (hγ : 0 < γ) (hdg : 0 < dg) (hds : dg ≤ ds) (hs : 0 ≤ s) (hstm : s ≤ tm) (htm : 0 < tm) :
    ((γ ^ 4 / 10) * dg ^ 6 / (2 * tm) ^ 4) * (2 * s) ^ 4 / ds ^ 6 ≤ γ ^ 4 / 10 := by
  have hpow4 : (2 * s) ^ 4 ≤ (2 * tm) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have hpow6 : dg ^ 6 ≤ ds ^ 6 := pow_le_pow_left₀ (le_of_lt hdg) hds 6
  have hdg6 : 0 < dg ^ 6 := pow_pos hdg 6
  have htm4 : 0 < (2 * tm) ^ 4 := pow_pos (by linarith) 4
  have hbase_nn : 0 ≤ (γ ^ 4 / 10) * dg ^ 6 / (2 * tm) ^ 4 :=
    div_nonneg (mul_nonneg (div_nonneg (pow_nonneg (le_of_lt hγ) 4) (by norm_num)) (le_of_lt hdg6))
      (le_of_lt htm4)
  have hnum : ((γ ^ 4 / 10) * dg ^ 6 / (2 * tm) ^ 4) * (2 * s) ^ 4 ≤
      ((γ ^ 4 / 10) * dg ^ 6 / (2 * tm) ^ 4) * (2 * tm) ^ 4 :=
    mul_le_mul_of_nonneg_left hpow4 hbase_nn
  have hnum_nn : 0 ≤ ((γ ^ 4 / 10) * dg ^ 6 / (2 * tm) ^ 4) * (2 * s) ^ 4 :=
    mul_nonneg hbase_nn (pow_nonneg (by linarith) 4)
  calc ((γ ^ 4 / 10) * dg ^ 6 / (2 * tm) ^ 4) * (2 * s) ^ 4 / ds ^ 6
      ≤ ((γ ^ 4 / 10) * dg ^ 6 / (2 * tm) ^ 4) * (2 * s) ^ 4 / dg ^ 6 :=
        div_le_div_of_nonneg_left hnum_nn hdg6 hpow6
    _ ≤ ((γ ^ 4 / 10) * dg ^ 6 / (2 * tm) ^ 4) * (2 * tm) ^ 4 / dg ^ 6 :=
        div_le_div_of_nonneg_right hnum (le_of_lt hdg6)
    _ = γ ^ 4 / 10 := by
        rw [div_mul_cancel₀ _ (ne_of_gt htm4), mul_div_cancel_right₀ _ (ne_of_gt hdg6)]

set_option maxHeartbeats 1600000 in
private lemma main_from_hypotheses
    (hRamsey : RamseyStmt) (hSupersat : SupersatStmt)
    (hTriCount : TriCountStmt) (hK4Count : K4CountStmt) (hReg3 : Reg3Stmt) :
    OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1.H2 := by
  intro η hη
  let η' : ℝ := min η 1
  have hη' : 0 < η' := lt_min hη zero_lt_one
  have hη'_le1 : η' ≤ 1 := min_le_right _ _
  have hη'_le : η' ≤ η := min_le_left _ _
  let γ : ℝ := η' / 12
  have hγ_pos : 0 < γ := by positivity
  have hγ4 : γ ≤ 1 / 4 := by dsimp only [γ]; linarith
  let T_min : ℕ := max 4 ⌈600 / η'⌉₊
  have hT_min_pos : 0 < T_min := lt_of_lt_of_le (by decide) (le_max_left _ _)
  have hT_min_bnd : 12 / (T_min : ℝ) ≤ η' / 50 := by
    have h1 : 600 / η' ≤ (T_min : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
    have hTpos : (0 : ℝ) < (T_min : ℝ) := Nat.cast_pos.mpr hT_min_pos
    rw [div_le_div_iff₀ hTpos (by norm_num : (0 : ℝ) < 50)]
    have h2 : 600 ≤ (T_min : ℝ) * η' := (div_le_iff₀ hη').mp h1
    linarith
  let ε_t_cnt : ℝ := γ ^ 4 / 100
  have hεt_pos : 0 < ε_t_cnt := by positivity
  have hεt_bnd : 10 * ε_t_cnt ≤ γ ^ 4 / 10 := by dsimp only [ε_t_cnt]; linarith
  let ζ1 : ℝ := (η' / 128000) ^ 2
  have hζ1_pos : 0 < ζ1 := by positivity
  let ε_bad_P : ℝ := η' / 300
  have hεbadP_pos : 0 < ε_bad_P := by positivity
  let dP_min (ℓ : ℕ) : ℝ := η' / (4000 * max (ℓ : ℝ) 1)
  have hdP_pos : ∀ ℓ, 0 < dP_min ℓ := fun ℓ => by
    have : (0 : ℝ) < max (ℓ : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    positivity
  have hdP_le1 : ∀ ℓ, dP_min ℓ ≤ 1 := fun ℓ => by
    have h1 : (1 : ℝ) ≤ max (ℓ : ℝ) 1 := le_max_right _ _
    dsimp only [dP_min]
    rw [div_le_one (by linarith)]
    linarith
  let ε_p_P (ℓ : ℕ) : ℝ := η' / (1000 * (max (ℓ : ℝ) 1) ^ 3)
  have hεpP_pos : ∀ ℓ, 0 < ε_p_P ℓ := fun ℓ => by
    have : (0 : ℝ) < max (ℓ : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    positivity
  let δ2 (ℓ : ℕ) : ℝ := (η' / 32000) ^ 2 / max (ℓ : ℝ) 1
  have hδ2_pos : ∀ ℓ, 0 < δ2 ℓ := fun ℓ => by
    have : (0 : ℝ) < max (ℓ : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    positivity
  -- Functions of (t, ℓ) from H1
  let R_of (t ℓ : ℕ) : ℕ := (hRamsey t (ramseyColorCount ℓ) (ramseyColorCount_pos ℓ)).choose
  have hR_ge4 : ∀ t ℓ, 4 ≤ R_of t ℓ :=
    fun t ℓ => (hRamsey t (ramseyColorCount ℓ) (ramseyColorCount_pos ℓ)).choose_spec.1
  have hR_spec : ∀ t ℓ, ∀ m' ≥ R_of t ℓ,
      ∀ (col3 : Fin t → Fin m' → Fin m' → Fin m' → Fin (ramseyColorCount ℓ))
        (col21 : Fin t → Fin t → Fin m' → Fin m' → Fin m' → Fin (ramseyColorCount ℓ))
        (col111 : Fin t → Fin t → Fin t → Fin m' → Fin m' → Fin m' → Fin (ramseyColorCount ℓ))
        (col2 : Fin t → Fin t → Fin m' → Fin m' → Fin (ramseyColorCount ℓ)),
      ∃ (s : Fin t → Fin 4 → Fin m') (c3 : Fin t → Fin (ramseyColorCount ℓ))
        (c21 : Fin t → Fin t → Fin (ramseyColorCount ℓ))
        (c111 : Fin t → Fin t → Fin t → Fin (ramseyColorCount ℓ))
        (c2 : Fin t → Fin t → Fin (ramseyColorCount ℓ)),
        (∀ a, StrictMono (s a)) ∧
        (∀ a (i j k : Fin 4), i < j → j < k → col3 a (s a i) (s a j) (s a k) = c3 a) ∧
        (∀ a b, a ≠ b → ∀ (i j k : Fin 4), i < j → col21 a b (s a i) (s a j) (s b k) = c21 a b) ∧
        (∀ a b c, a ≠ b → a ≠ c → b ≠ c → ∀ (i j k : Fin 4),
          col111 a b c (s a i) (s b j) (s c k) = c111 a b c) ∧
        (∀ a b (i j : Fin 4), (a ≠ b ∨ i < j) → col2 a b (s a i) (s b j) = c2 a b) :=
    fun t ℓ => (hRamsey t (ramseyColorCount ℓ) (ramseyColorCount_pos ℓ)).choose_spec.2
  have hSup_ex : ∀ t ℓ, ∃ c : ℝ, 0 < c ∧ ∃ m0 : ℕ, ∀ m ≥ m0,
      ∀ Hbad : Finset (Fin t → Fin m), (1 / 2 : ℝ) * (m : ℝ) ^ t ≤ (Hbad.card : ℝ) →
        c * ((m.choose (R_of t ℓ) : ℝ) ^ t) ≤
          (((Finset.univ : Finset (Fin t → Finset (Fin m))).filter
            (fun Y => (∀ a, (Y a).card = R_of t ℓ) ∧
              ∀ f : Fin t → Fin m, (∀ a, f a ∈ Y a) → f ∈ Hbad)).card : ℝ) :=
    fun t ℓ => hSupersat t (R_of t ℓ) (by have := hR_ge4 t ℓ; omega) (1 / 2) (by norm_num)
  let c_sup (t ℓ : ℕ) : ℝ := (hSup_ex t ℓ).choose
  have hc_sup_pos : ∀ t ℓ, 0 < c_sup t ℓ := fun t ℓ => (hSup_ex t ℓ).choose_spec.1
  let m_sup (t ℓ : ℕ) : ℕ := (hSup_ex t ℓ).choose_spec.2.choose
  have hm_sup_spec : ∀ t ℓ, ∀ m ≥ m_sup t ℓ,
      ∀ Hbad : Finset (Fin t → Fin m), (1 / 2 : ℝ) * (m : ℝ) ^ t ≤ (Hbad.card : ℝ) →
        c_sup t ℓ * ((m.choose (R_of t ℓ) : ℝ) ^ t) ≤
          (((Finset.univ : Finset (Fin t → Finset (Fin m))).filter
            (fun Y => (∀ a, (Y a).card = R_of t ℓ) ∧
              ∀ f : Fin t → Fin m, (∀ a, f a ∈ Y a) → f ∈ Hbad)).card : ℝ) :=
    fun t ℓ => (hSup_ex t ℓ).choose_spec.2.choose_spec
  let m_req (t ℓ : ℕ) : ℕ := max (R_of t ℓ) (m_sup t ℓ)
  have hm_req_ge1 : ∀ t ℓ, 1 ≤ m_req t ℓ := fun t ℓ => by
    have := hR_ge4 t ℓ; exact le_trans (by omega) (le_max_left _ _)
  let denom (t ℓ : ℕ) : ℝ :=
    max 1 (((t * R_of t ℓ : ℕ) : ℝ) ^ 3 * ((ℓ + 1 : ℕ) : ℝ) ^ 3 * (2 / dP_min ℓ) ^ 3)
  have hdenom_pos : ∀ t ℓ, 0 < denom t ℓ := fun t ℓ => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let ε_S_req (t ℓ : ℕ) : ℝ :=
    min (min ε_t_cnt (η' / 128000)) (c_sup t ℓ / (1000 * denom t ℓ))
  have hεS_pos : ∀ t ℓ, 0 < ε_S_req t ℓ := fun t ℓ => by
    refine lt_min (lt_min hεt_pos (by positivity)) (div_pos (hc_sup_pos t ℓ) (by have := hdenom_pos t ℓ; positivity))
  have hεS_le_bad : ∀ t ℓ, ε_S_req t ℓ ≤ ε_bad_P := fun t ℓ => by
    have h1 : ε_S_req t ℓ ≤ η' / 128000 := le_trans (min_le_left _ _) (min_le_right _ _)
    dsimp only [ε_bad_P]; linarith
  -- Functions of (t, ℓ, L)
  let dS_min (t ℓ L : ℕ) : ℝ :=
    min (η' / (8000 * max (ℓ : ℝ) 1 * max (L : ℝ) 1))
        (c_sup t ℓ / (1000 * max 1 (((t * R_of t ℓ : ℕ) : ℝ) ^ 2) * max (L : ℝ) 1))
  have hdS_pos : ∀ t ℓ L, 0 < dS_min t ℓ L := fun t ℓ L => by
    have h1 : (0 : ℝ) < max (ℓ : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have h2 : (0 : ℝ) < max (L : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have h3 : (0 : ℝ) < max 1 (((t * R_of t ℓ : ℕ) : ℝ) ^ 2) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h4 := hc_sup_pos t ℓ
    exact lt_min (by positivity) (by positivity)
  let ε_p_cnt (t ℓ L : ℕ) : ℝ := (hK4Count ε_t_cnt (dS_min t ℓ L) hεt_pos (hdS_pos t ℓ L)).choose
  have hεpcnt_pos : ∀ t ℓ L, 0 < ε_p_cnt t ℓ L :=
    fun t ℓ L => (hK4Count ε_t_cnt (dS_min t ℓ L) hεt_pos (hdS_pos t ℓ L)).choose_spec.1
  let ε_p_req (t ℓ L : ℕ) : ℝ :=
    min (ε_p_cnt t ℓ L)
      (min ((dS_min t ℓ L) ^ 3 / 20)
        (min (ε_S_req t ℓ / (10 * (max (L : ℝ) 1) ^ 3))
          (min (ε_p_P ℓ / max (L : ℝ) 1) (ε_p_P L))))
  have hεp_pos : ∀ t ℓ L, 0 < ε_p_req t ℓ L := fun t ℓ L => by
    have hL : (0 : ℝ) < max (L : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have h1 := hεpcnt_pos t ℓ L
    have h2 := hdS_pos t ℓ L
    have h3 := hεS_pos t ℓ
    have h4 := hεpP_pos ℓ
    have h5 := hεpP_pos L
    exact lt_min h1 (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) h5)))
  have hεp_union : ∀ (t ℓ L : ℕ), 0 < L → (L : ℝ) * ε_p_req t ℓ L ≤ ε_p_P ℓ := fun t ℓ L hL => by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hmax : max (L : ℝ) 1 = (L : ℝ) := max_eq_left hL1
    have hle : ε_p_req t ℓ L ≤ ε_p_P ℓ / (L : ℝ) := by
      have h : ε_p_req t ℓ L ≤ ε_p_P ℓ / max (L : ℝ) 1 :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      rwa [hmax] at h
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    calc (L : ℝ) * ε_p_req t ℓ L ≤ (L : ℝ) * (ε_p_P ℓ / (L : ℝ)) :=
          mul_le_mul_of_nonneg_left hle (le_of_lt hLpos)
      _ = ε_p_P ℓ := mul_div_cancel₀ _ (ne_of_gt hLpos)
  have hεp_next : ∀ t ℓ L, ε_p_req t ℓ L ≤ ε_p_P L := fun t ℓ L =>
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  -- Run the 2-tier outer loop from k = ⌈1 / ζ1⌉₊
  obtain ⟨T_out, L_out, N_out, hT_out_ge, hL_out_ge, hN_out_ge, houter⟩ :=
    outer_loop hReg3 ε_bad_P hεbadP_pos ε_p_P hεpP_pos δ2 hδ2_pos ζ1 hζ1_pos
      m_req hm_req_ge1 ε_S_req hεS_pos hεS_le_bad ε_p_req hεp_pos hεp_union hεp_next
      ⌈1 / ζ1⌉₊ T_min 1
  -- Global lower bound on dS_min and choice of δ and N_fin
  let dom := (Finset.Icc 1 T_out) ×ˢ ((Finset.Icc 1 L_out) ×ˢ (Finset.Icc 1 L_out))
  let d_glob : ℝ := ∏ p ∈ dom, min (dS_min p.1 p.2.1 p.2.2) 1
  have ⟨hd_glob_pos, hd_glob_le⟩ := prod_min_one_le dom (fun p => dS_min p.1 p.2.1 p.2.2)
    (fun p _ => hdS_pos p.1 p.2.1 p.2.2)
  let δ : ℝ := (γ ^ 4 / 10) * d_glob ^ 6 / (2 * (max T_out 1 : ℝ)) ^ 4
  have hδ_pos : 0 < δ := by
    have hT1 : (0 : ℝ) < (max T_out 1 : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    exact div_pos (mul_pos (div_pos (pow_pos hγ_pos 4) (by norm_num)) (pow_pos hd_glob_pos 6))
      (pow_pos (by linarith) 4)
  refine ⟨δ, hδ_pos, Filter.eventually_atTop.mpr ⟨max N_out (max (2 * T_out) 10), ?_⟩⟩
  intro n hn H hH_sub hH_noK4 hH_fewE1
  have hn_out : N_out ≤ n := le_trans (le_max_left _ _) hn
  have hn_2Tout : 2 * T_out ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_10 : 10 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  -- Construct initial equitable partition Q0 with T_min clusters and 1 pair color
  let Q0 : Partition3 n := {
    t := T_min
    ht := hT_min_pos
    ℓ := 1
    hℓ := Nat.zero_lt_one
    vcol := fun x => ⟨x.val % T_min, Nat.mod_lt x.val hT_min_pos⟩
    pcol := fun _ _ => 0
    pcol_symm := fun _ _ => rfl
  }
  have heq_Q0 : IsEquitable Q0 := mod_partition_equitable n T_min hT_min_pos
  have hbad_Q0 : ((badBipPairs Q0.vcol Q0.pcol (ε_p_P Q0.ℓ)).card : ℝ) ≤ ε_bad_P * (Q0.t : ℝ) ^ 2 := by
    have hemp : badBipPairs Q0.vcol Q0.pcol (ε_p_P Q0.ℓ) = ∅ := by
      ext p
      simp only [badBipPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_exists, not_not]
      intro α
      have hα0 : α = 0 := Fin.eq_zero α
      subst hα0
      have hrel : (fun x y : Fin n => decide (Q0.pcol x y = 0)) = fun _ _ => true := by
        funext x y; rfl
      rw [hrel]
      exact isBipReg_const_true _ _ (hεpP_pos Q0.ℓ)
    rw [hemp]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  have he3_Q0 : 1 - energy3 (adjH H) Q0 ≤ ((⌈1 / ζ1⌉₊ : ℕ) : ℝ) * ζ1 := by
    have hnn := energy3_nonneg (adjH H) Q0
    have h1 : 1 ≤ (⌈1 / ζ1⌉₊ : ℝ) * ζ1 := (div_le_iff₀ hζ1_pos).mp (Nat.le_ceil _)
    linarith
  -- Stage A: obtain (P, S, R, m) from outer_loop
  obtain ⟨P, S, R, m, hPt_ge, heqP, hPt_le, hPℓ_le, hbadP, hm_req, hsub, heqS, hSt_le, hSℓ_le,
    hbadS, hirregS, he2_diff, he3_diff⟩ :=
    houter n hn_out (adjH H) Q0 heq_Q0 (le_refl T_min) (le_refl 1) hbad_Q0 he3_Q0
  have hn_2S : 2 * S.t ≤ n := by omega
  have hR4 : 4 ≤ R_of P.t P.ℓ := hR_ge4 P.t P.ℓ
  have hRm : R_of P.t P.ℓ ≤ m := le_trans (le_max_left _ _) hm_req
  have hm_sup : m_sup P.t P.ℓ ≤ m := le_trans (le_max_right _ _) hm_req
  have hm_pos : 0 < m := by omega
  -- Stage B: weighted averaging to pick deterministic good q0
  have hεp_tri : 10 * ε_p_req P.t P.ℓ S.ℓ ≤ (dS_min P.t P.ℓ S.ℓ) ^ 3 / 2 := by
    have h : ε_p_req P.t P.ℓ S.ℓ ≤ (dS_min P.t P.ℓ S.ℓ) ^ 3 / 20 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  let W := prodWeight (coordWeight R)
  have hWnn : ∀ q, 0 ≤ W q := prodWeight_nonneg (coordWeight_nonneg R)
  have hWsum : ∑ q : ChoiceIdx S.t P.ℓ → Fin S.ℓ, W q = 1 :=
    prodWeight_sum_eq_one (coordWeight_sum_eq_one R heqS (by omega))
  let F1 (q : ChoiceIdx S.t P.ℓ → Fin S.ℓ) : ℝ :=
    (1 / (m : ℝ) ^ P.t) * ∑ x : Fin P.t → Fin m, lossOf hsub (dP_min P.ℓ) (dS_min P.t P.ℓ S.ℓ) (ε_p_req P.t P.ℓ S.ℓ) q x
  let F2 (q : ChoiceIdx S.t P.ℓ → Fin S.ℓ) : ℝ :=
    (1 / (m : ℝ) ^ P.t) * ∑ x : Fin P.t → Fin m,
      devOf hsub (adjH H) (dP_min P.ℓ) (dS_min P.t P.ℓ S.ℓ) (ε_p_req P.t P.ℓ S.ℓ) (ε_p_P P.ℓ) q x
  let F3 (q : ChoiceIdx S.t P.ℓ → Fin S.ℓ) : ℝ :=
    ((badFreePairs (dS_min P.t P.ℓ S.ℓ) q).card : ℝ) / (S.t : ℝ) ^ 2 * ((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 2 +
    ((badFineTriples R (adjH H) (dP_min P.ℓ) (dS_min P.t P.ℓ S.ℓ) (ε_p_req P.t P.ℓ S.ℓ) (ε_S_req P.t P.ℓ) q).card : ℝ) /
      (S.t : ℝ) ^ 3 * ((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 3
  have hE1 : ∑ q, W q * F1 q ≤ η' / 400 := by
    have h1 := exp_F1_le hsub hm_pos heqP heqS hn_2S (hdP_pos P.ℓ) (hdS_pos P.t P.ℓ S.ℓ) hbadS he2_diff
    have ht1 : 32 * ε_S_req P.t P.ℓ ≤ η' / 4000 := by
      have h : ε_S_req P.t P.ℓ ≤ η' / 128000 := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
    have ht2 : (P.ℓ : ℝ) * dP_min P.ℓ ≤ η' / 4000 := by
      have hPℓ1 : (1 : ℝ) ≤ (P.ℓ : ℝ) := by exact_mod_cast P.hℓ
      have hmax : max (P.ℓ : ℝ) 1 = (P.ℓ : ℝ) := max_eq_left hPℓ1
      dsimp only [dP_min]; rw [hmax]
      have hpos : (0 : ℝ) < (P.ℓ : ℝ) := Nat.cast_pos.mpr P.hℓ
      field_simp [ne_of_gt hpos]; linarith
    have ht3 : 8 * Real.sqrt ((P.ℓ : ℝ) * δ2 P.ℓ) ≤ η' / 4000 := by
      have hPℓ1 : (1 : ℝ) ≤ (P.ℓ : ℝ) := by exact_mod_cast P.hℓ
      have hmax : max (P.ℓ : ℝ) 1 = (P.ℓ : ℝ) := max_eq_left hPℓ1
      have hpos : (0 : ℝ) < (P.ℓ : ℝ) := Nat.cast_pos.mpr P.hℓ
      have heq : (P.ℓ : ℝ) * δ2 P.ℓ = (η' / 32000) ^ 2 := by
        dsimp only [δ2]; rw [hmax]; field_simp [ne_of_gt hpos]
      rw [heq, Real.sqrt_sq (by positivity)]; linarith
    have ht4 : 2 * (P.ℓ : ℝ) * (S.ℓ : ℝ) * dS_min P.t P.ℓ S.ℓ ≤ η' / 4000 := by
      have hPℓ1 : (1 : ℝ) ≤ (P.ℓ : ℝ) := by exact_mod_cast P.hℓ
      have hSℓ1 : (1 : ℝ) ≤ (S.ℓ : ℝ) := by exact_mod_cast S.hℓ
      have hle : dS_min P.t P.ℓ S.ℓ ≤ η' / (8000 * (P.ℓ : ℝ) * (S.ℓ : ℝ)) := by
        have h : dS_min P.t P.ℓ S.ℓ ≤ η' / (8000 * max (P.ℓ : ℝ) 1 * max (S.ℓ : ℝ) 1) :=
          min_le_left _ _
        rwa [max_eq_left hPℓ1, max_eq_left hSℓ1] at h
      have hPpos : (0 : ℝ) < (P.ℓ : ℝ) := Nat.cast_pos.mpr P.hℓ
      have hSpos : (0 : ℝ) < (S.ℓ : ℝ) := Nat.cast_pos.mpr S.hℓ
      calc 2 * (P.ℓ : ℝ) * (S.ℓ : ℝ) * dS_min P.t P.ℓ S.ℓ
          ≤ 2 * (P.ℓ : ℝ) * (S.ℓ : ℝ) * (η' / (8000 * (P.ℓ : ℝ) * (S.ℓ : ℝ))) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = η' / 4000 := by field_simp [ne_of_gt hPpos, ne_of_gt hSpos] <;> ring
    linarith
  have hE2 : ∑ q, W q * F2 q ≤ η' / 320 := by
    have h2 := exp_F2_le hTriCount hsub hm_pos heqP heqS hn_2S (adjH H)
      (ε_p_P := ε_p_P P.ℓ)
      (hdP_pos P.ℓ) (hdS_pos P.t P.ℓ S.ℓ) (le_of_lt (hεp_pos P.t P.ℓ S.ℓ)) hεp_tri he3_diff
    have hsq : Real.sqrt ζ1 = η' / 128000 := Real.sqrt_sq (by positivity)
    rw [hsq] at h2
    linarith
  have hE3 : ∑ q, W q * F3 q ≤ c_sup P.t P.ℓ / 32 := by
    have h3 := exp_F3_le hTriCount R heqS hn_2S (adjH H) (R_of P.t P.ℓ)
      (hdP_pos P.ℓ) (hdP_le1 P.ℓ) (hdS_pos P.t P.ℓ S.ℓ) (le_of_lt (hεp_pos P.t P.ℓ S.ℓ)) hirregS
    have hSℓ1 : (1 : ℝ) ≤ (S.ℓ : ℝ) := by exact_mod_cast S.hℓ
    have hSpos : (0 : ℝ) < (S.ℓ : ℝ) := Nat.cast_pos.mpr S.hℓ
    have hterm1 : ((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 2 * (S.ℓ : ℝ) * dS_min P.t P.ℓ S.ℓ ≤ c_sup P.t P.ℓ / 1000 := by
      have hle : dS_min P.t P.ℓ S.ℓ ≤
          c_sup P.t P.ℓ / (1000 * max 1 (((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 2) * (S.ℓ : ℝ)) := by
        have h : dS_min P.t P.ℓ S.ℓ ≤
            c_sup P.t P.ℓ / (1000 * max 1 (((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 2) * max (S.ℓ : ℝ) 1) :=
          min_le_right _ _
        rwa [max_eq_left hSℓ1] at h
      have hmax_ge : ((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 2 ≤ max 1 (((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 2) :=
        le_max_right _ _
      have hmax_pos : (0 : ℝ) < max 1 (((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 2) :=
        lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      calc ((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 2 * (S.ℓ : ℝ) * dS_min P.t P.ℓ S.ℓ
          ≤ max 1 (((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 2) * (S.ℓ : ℝ) *
              (c_sup P.t P.ℓ / (1000 * max 1 (((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 2) * (S.ℓ : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hmax_ge (le_of_lt hSpos)) hle
              (le_of_lt (hdS_pos P.t P.ℓ S.ℓ)) (by positivity)
        _ = c_sup P.t P.ℓ / 1000 := by field_simp [ne_of_gt hmax_pos, ne_of_gt hSpos]
    have hεp_S : 10 * (S.ℓ : ℝ) ^ 3 * ε_p_req P.t P.ℓ S.ℓ ≤ ε_S_req P.t P.ℓ := by
      have hle : ε_p_req P.t P.ℓ S.ℓ ≤ ε_S_req P.t P.ℓ / (10 * (S.ℓ : ℝ) ^ 3) := by
        have h : ε_p_req P.t P.ℓ S.ℓ ≤ ε_S_req P.t P.ℓ / (10 * (max (S.ℓ : ℝ) 1) ^ 3) :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        rwa [max_eq_left hSℓ1] at h
      calc 10 * (S.ℓ : ℝ) ^ 3 * ε_p_req P.t P.ℓ S.ℓ
          ≤ 10 * (S.ℓ : ℝ) ^ 3 * (ε_S_req P.t P.ℓ / (10 * (S.ℓ : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = ε_S_req P.t P.ℓ := by field_simp [ne_of_gt hSpos]
    have hterm2 : 8 * ((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 3 * ((P.ℓ + 1 : ℕ) : ℝ) ^ 3 *
        (2 / dP_min P.ℓ) ^ 3 * (ε_S_req P.t P.ℓ + 10 * (S.ℓ : ℝ) ^ 3 * ε_p_req P.t P.ℓ S.ℓ) ≤
        16 * c_sup P.t P.ℓ / 1000 := by
      have hle : ε_S_req P.t P.ℓ ≤ c_sup P.t P.ℓ / (1000 * denom P.t P.ℓ) := min_le_right _ _
      have hden_ge : ((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 3 * ((P.ℓ + 1 : ℕ) : ℝ) ^ 3 *
          (2 / dP_min P.ℓ) ^ 3 ≤ denom P.t P.ℓ := le_max_right _ _
      have hden_pos := hdenom_pos P.t P.ℓ
      have h2ε : ε_S_req P.t P.ℓ + 10 * (S.ℓ : ℝ) ^ 3 * ε_p_req P.t P.ℓ S.ℓ ≤
          2 * (c_sup P.t P.ℓ / (1000 * denom P.t P.ℓ)) := by linarith
      calc 8 * ((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 3 * ((P.ℓ + 1 : ℕ) : ℝ) ^ 3 *
            (2 / dP_min P.ℓ) ^ 3 * (ε_S_req P.t P.ℓ + 10 * (S.ℓ : ℝ) ^ 3 * ε_p_req P.t P.ℓ S.ℓ)
          = 8 * (((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 3 * ((P.ℓ + 1 : ℕ) : ℝ) ^ 3 *
              (2 / dP_min P.ℓ) ^ 3) * (ε_S_req P.t P.ℓ + 10 * (S.ℓ : ℝ) ^ 3 * ε_p_req P.t P.ℓ S.ℓ) := by ring
        _ ≤ 8 * denom P.t P.ℓ * (2 * (c_sup P.t P.ℓ / (1000 * denom P.t P.ℓ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hden_ge (by norm_num)) h2ε
              (by have := hεS_pos P.t P.ℓ; have := hεp_pos P.t P.ℓ S.ℓ; positivity) (by positivity)
        _ = 16 * c_sup P.t P.ℓ / 1000 := by field_simp [ne_of_gt hden_pos] <;> ring
    have hcpos := hc_sup_pos P.t P.ℓ
    linarith
  obtain ⟨q0, _, hqF1, hqF2, hqF3⟩ := exists_good_of_three_expectations hWnn hWsum
    (fun q => mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => lossOf_nonneg _ _ _ _ _ _))
    (fun q => mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => devOf_nonneg _ _ _ _ _ _ _ _))
    (fun q => add_nonneg
      (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) 3))
        (pow_nonneg (Nat.cast_nonneg _) 3)))
    (div_pos hη' (by norm_num)) (div_pos hη' (by norm_num))
    (div_pos (hc_sup_pos P.t P.ℓ) (by norm_num)) hE1 hE2 hE3
  -- Stage C: obtain 100%-good Y0 via supersaturation
  have hbadS_Y : ((badBipPairs S.vcol S.pcol (ε_p_req P.t P.ℓ S.ℓ)).card : ℝ) / (S.t : ℝ) ^ 2 *
      ((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 2 < c_sup P.t P.ℓ / 4 := by
    have hSt_pos : (0 : ℝ) < (S.t : ℝ) := Nat.cast_pos.mpr S.ht
    have h1 : ((badBipPairs S.vcol S.pcol (ε_p_req P.t P.ℓ S.ℓ)).card : ℝ) / (S.t : ℝ) ^ 2 ≤ ε_S_req P.t P.ℓ := by
      rw [div_le_iff₀ (sq_pos_of_pos hSt_pos)]; exact hbadS
    have h2 : ε_S_req P.t P.ℓ ≤ c_sup P.t P.ℓ / (1000 * denom P.t P.ℓ) := min_le_right _ _
    have htr1 : (1 : ℝ) ≤ ((P.t * R_of P.t P.ℓ : ℕ) : ℝ) := by
      have : 1 ≤ P.t * R_of P.t P.ℓ := Nat.mul_pos P.ht (by omega)
      exact_mod_cast this
    have htr23 : ((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 2 ≤ ((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 3 := by
      calc ((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 2
          = ((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 2 * 1 := (mul_one _).symm
        _ ≤ ((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 2 * ((P.t * R_of P.t P.ℓ : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left htr1 (sq_nonneg _)
        _ = ((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 3 := by ring
    have hℓ1 : (1 : ℝ) ≤ ((P.ℓ + 1 : ℕ) : ℝ) ^ 3 := by
      have : 1 ≤ P.ℓ + 1 := by omega
      have h : (1 : ℝ) ≤ ((P.ℓ + 1 : ℕ) : ℝ) := by exact_mod_cast this
      exact one_le_pow₀ h
    have hd1 : (1 : ℝ) ≤ (2 / dP_min P.ℓ) ^ 3 := by
      have h : (1 : ℝ) ≤ 2 / dP_min P.ℓ := by rw [le_div_iff₀ (hdP_pos P.ℓ)]; linarith [hdP_le1 P.ℓ]
      exact one_le_pow₀ h
    have hden_ge : ((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 2 ≤ denom P.t P.ℓ := by
      have h12 : (1 : ℝ) ≤ ((P.ℓ + 1 : ℕ) : ℝ) ^ 3 * (2 / dP_min P.ℓ) ^ 3 := by nlinarith
      have hprod : ((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 3 ≤
          ((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 3 * ((P.ℓ + 1 : ℕ) : ℝ) ^ 3 * (2 / dP_min P.ℓ) ^ 3 := by
        calc ((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 3
            = ((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 3 * 1 := (mul_one _).symm
          _ ≤ ((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 3 * (((P.ℓ + 1 : ℕ) : ℝ) ^ 3 * (2 / dP_min P.ℓ) ^ 3) :=
              mul_le_mul_of_nonneg_left h12 (pow_nonneg (Nat.cast_nonneg _) 3)
          _ = ((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 3 * ((P.ℓ + 1 : ℕ) : ℝ) ^ 3 * (2 / dP_min P.ℓ) ^ 3 := by ring
      exact le_trans (le_trans htr23 hprod) (le_max_right _ _)
    have hden_pos := hdenom_pos P.t P.ℓ
    have hcpos := hc_sup_pos P.t P.ℓ
    calc ((badBipPairs S.vcol S.pcol (ε_p_req P.t P.ℓ S.ℓ)).card : ℝ) / (S.t : ℝ) ^ 2 *
            ((P.t * R_of P.t P.ℓ : ℕ) : ℝ) ^ 2
        ≤ (c_sup P.t P.ℓ / (1000 * denom P.t P.ℓ)) * denom P.t P.ℓ :=
          mul_le_mul (le_trans h1 h2) hden_ge (by positivity) (by positivity)
      _ = c_sup P.t P.ℓ / 1000 := by field_simp [ne_of_gt hden_pos]
      _ < c_sup P.t P.ℓ / 4 := by linarith
  have hF3_lt : F3 q0 < c_sup P.t P.ℓ / 4 := by
    have hcpos := hc_sup_pos P.t P.ℓ; linarith
  obtain ⟨Y0, hY0_card, hY0_good', hY0_pair, hY0_tri⟩ :=
    exists_good_Y hsub hR4 hRm (adjH H) (hc_sup_pos P.t P.ℓ)
      (mul_pos (by norm_num) (div_pos hη' (by norm_num)))
      (mul_pos (by norm_num) (div_pos hη' (by norm_num)))
      q0 hqF1 hqF2 hbadS_Y hF3_lt (hm_sup_spec P.t P.ℓ m hm_sup)
  have hY0_good : ∀ f : Fin P.t → Fin m, (∀ a, f a ∈ Y0 a) →
      lossOf hsub (dP_min P.ℓ) (dS_min P.t P.ℓ S.ℓ) (ε_p_req P.t P.ℓ S.ℓ) q0 f ≤ η' / 25 ∧
      devOf hsub (adjH H) (dP_min P.ℓ) (dS_min P.t P.ℓ S.ℓ) (ε_p_req P.t P.ℓ S.ℓ) (ε_p_P P.ℓ) q0 f ≤ η' / 20 := by
    intro f hf
    have ⟨h1, h2⟩ := hY0_good' f hf
    exact ⟨by linarith, by linarith⟩
  -- Stage D: build G and verify induced-freeness and edit distance
  have hT_P_bnd : 12 / (P.t : ℝ) ≤ η' / 50 := by
    have hle : (T_min : ℝ) ≤ (P.t : ℝ) := Nat.cast_le.mpr hPt_ge
    exact le_trans (div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr hT_min_pos) hle) hT_min_bnd
  have hεpP_bnd : 10 * (P.ℓ : ℝ) ^ 3 * ε_p_P P.ℓ ≤ η' / 100 := by
    have hPℓ1 : (1 : ℝ) ≤ (P.ℓ : ℝ) := by exact_mod_cast P.hℓ
    have hPpos : (0 : ℝ) < (P.ℓ : ℝ) := Nat.cast_pos.mpr P.hℓ
    dsimp only [ε_p_P]; rw [max_eq_left hPℓ1]
    field_simp [ne_of_gt hPpos]; linarith
  have hδ_bnd : δ * (2 * (S.t : ℝ)) ^ 4 / (dS_min P.t P.ℓ S.ℓ) ^ 6 ≤ γ ^ 4 / 10 := by
    have hmem : (P.t, P.ℓ, S.ℓ) ∈ dom := by
      simp only [dom, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨P.ht, hPt_le⟩, ⟨P.hℓ, hPℓ_le⟩, ⟨S.hℓ, hSℓ_le⟩⟩
    have hdle : d_glob ≤ dS_min P.t P.ℓ S.ℓ := hd_glob_le (P.t, P.ℓ, S.ℓ) hmem
    have hSt_le_max : (S.t : ℝ) ≤ (max T_out 1 : ℝ) := by
      have : S.t ≤ max T_out 1 := le_trans hSt_le (le_max_left _ _)
      exact_mod_cast this
    have hTmax_pos : (0 : ℝ) < (max T_out 1 : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    exact delta_bound_aux hγ_pos hd_glob_pos hdle (Nat.cast_nonneg S.t) hSt_le_max hTmax_pos
  have hεp_le_cnt : ε_p_req P.t P.ℓ S.ℓ ≤ ε_p_cnt P.t P.ℓ S.ℓ := min_le_left _ _
  have hK4_req : ∀ (Hf : Fin 4 → Fin n → Fin n → Fin n → Bool)
      (Pf : Fin 4 → Fin 4 → Fin n → Fin n → Bool) (U : Fin 4 → Finset (Fin n)),
      (∀ i j : Fin 4, i < j → IsBipReg (Pf i j) (U i) (U j) (ε_p_req P.t P.ℓ S.ℓ) ∧
        dS_min P.t P.ℓ S.ℓ ≤ bipDens (Pf i j) (U i) (U j)) →
      IsTriadReg (Hf 0) (Pf 0 1) (Pf 0 2) (Pf 1 2) (U 0) (U 1) (U 2) ε_t_cnt →
      IsTriadReg (Hf 1) (Pf 0 1) (Pf 0 3) (Pf 1 3) (U 0) (U 1) (U 3) ε_t_cnt →
      IsTriadReg (Hf 2) (Pf 0 2) (Pf 0 3) (Pf 2 3) (U 0) (U 2) (U 3) ε_t_cnt →
      IsTriadReg (Hf 3) (Pf 1 2) (Pf 1 3) (Pf 2 3) (U 1) (U 2) (U 3) ε_t_cnt →
      let dp := bipDens (Pf 0 1) (U 0) (U 1) * bipDens (Pf 0 2) (U 0) (U 2) *
        bipDens (Pf 0 3) (U 0) (U 3) * bipDens (Pf 1 2) (U 1) (U 2) *
        bipDens (Pf 1 3) (U 1) (U 3) * bipDens (Pf 2 3) (U 2) (U 3) *
        (U 0).card * (U 1).card * (U 2).card * (U 3).card
      |k4HyperCount (Hf 0) (Hf 1) (Hf 2) (Hf 3)
        (Pf 0 1) (Pf 0 2) (Pf 0 3) (Pf 1 2) (Pf 1 3) (Pf 2 3) (U 0) (U 1) (U 2) (U 3) -
       triDens (Hf 0) (Pf 0 1) (Pf 0 2) (Pf 1 2) (U 0) (U 1) (U 2) *
       triDens (Hf 1) (Pf 0 1) (Pf 0 3) (Pf 1 3) (U 0) (U 1) (U 3) *
       triDens (Hf 2) (Pf 0 2) (Pf 0 3) (Pf 2 3) (U 0) (U 2) (U 3) *
       triDens (Hf 3) (Pf 1 2) (Pf 1 3) (Pf 2 3) (U 1) (U 2) (U 3) * dp| ≤ 10 * ε_t_cnt * dp :=
    fun Hf Pf U hP hr0 hr1 hr2 hr3 =>
      (hK4Count ε_t_cnt (dS_min P.t P.ℓ S.ℓ) hεt_pos (hdS_pos P.t P.ℓ S.ℓ)).choose_spec.2
        Hf Pf U (fun i j hij => ⟨isBipReg_mono hεp_le_cnt (hP i j hij).1, (hP i j hij).2⟩)
        hr0 hr1 hr2 hr3
  obtain ⟨G, hG_sub, hG_noK4, hG_noE1, hG_edit⟩ :=
    build_cleaned_hypergraph hTriCount hsub hR4 hRm heqP heqS hn_2S hn_10
      H hH_sub hH_noK4 hη' rfl hγ4 hδ_pos (hdS_pos P.t P.ℓ S.ℓ)
      (hεp_pos P.t P.ℓ S.ℓ) (hεpP_pos P.ℓ) (hεS_pos P.t P.ℓ) hεt_pos
      (le_trans (min_le_left _ _) (min_le_left _ _))
      hT_P_bnd hbadP hεpP_bnd hεp_tri hεt_bnd hδ_bnd hH_fewE1 hK4_req
      q0 Y0 hY0_card hY0_good hY0_pair hY0_tri (hR_spec P.t P.ℓ)
  exact ⟨G, hG_sub, hG_noK4, hG_noE1,
    le_trans hG_edit (mul_le_mul_of_nonneg_right hη'_le (Nat.cast_nonneg _))⟩

/- Section 7: Public Hypotheses H1, H2, H3 and Main Theorem -/

def H1 : Prop :=
  (∀ (T C : ℕ), 0 < C → ∃ R : ℕ, 4 ≤ R ∧ ∀ m ≥ R,
    ∀ (col3 : Fin T → Fin m → Fin m → Fin m → Fin C)
      (col21 : Fin T → Fin T → Fin m → Fin m → Fin m → Fin C)
      (col111 : Fin T → Fin T → Fin T → Fin m → Fin m → Fin m → Fin C)
      (col2 : Fin T → Fin T → Fin m → Fin m → Fin C),
    ∃ (s : Fin T → Fin 4 → Fin m) (c3 : Fin T → Fin C) (c21 : Fin T → Fin T → Fin C)
      (c111 : Fin T → Fin T → Fin T → Fin C) (c2 : Fin T → Fin T → Fin C),
      (∀ a, StrictMono (s a)) ∧
      (∀ a (i j k : Fin 4), i < j → j < k → col3 a (s a i) (s a j) (s a k) = c3 a) ∧
      (∀ a b, a ≠ b → ∀ (i j k : Fin 4), i < j → col21 a b (s a i) (s a j) (s b k) = c21 a b) ∧
      (∀ a b c, a ≠ b → a ≠ c → b ≠ c → ∀ (i j k : Fin 4),
        col111 a b c (s a i) (s b j) (s c k) = c111 a b c) ∧
      (∀ a b (i j : Fin 4), (a ≠ b ∨ i < j) → col2 a b (s a i) (s b j) = c2 a b)) ∧
  (∀ (T R : ℕ), 1 ≤ R → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ m0 : ℕ, ∀ m ≥ m0,
    ∀ Hbad : Finset (Fin T → Fin m), ε * (m : ℝ) ^ T ≤ (Hbad.card : ℝ) →
      c * ((m.choose R : ℝ) ^ T) ≤
        (((Finset.univ : Finset (Fin T → Finset (Fin m))).filter
          (fun Y => (∀ a, (Y a).card = R) ∧
            ∀ f : Fin T → Fin m, (∀ a, f a ∈ Y a) → f ∈ Hbad)).card : ℝ))

def H2 : Prop :=
  let B n := Fin n → Fin n → Bool
  let G n := Fin n → Fin n → Fin n → Bool
  let S n := Finset (Fin n)
  let r (b : Bool) : ℝ := if b then 1 else 0
  let c {n} (A : S n) : ℝ := A.card
  let bd {n} (P : B n) (A C : S n) := (∑ a ∈ A, ∑ b ∈ C, r (P a b)) / (c A * c C)
  let br {n} (P : B n) (A C : S n) (ε : ℝ) := ∀ X ⊆ A, ∀ Y ⊆ C, ε * c A ≤ c X → ε * c C ≤ c Y → |bd P X Y - bd P A C| ≤ ε
  let tc {n} (P Q R : B n) (U V W : S n) := ∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W, r (P x y && Q x z && R y z)
  let td {n} (H : G n) (P Q R : B n) (U V W : S n) := (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W, r (H x y z && P x y && Q x z && R y z)) / tc P Q R U V W
  let tr {n} (H : G n) (P Q R : B n) (U V W : S n) (ε : ℝ) :=
    let f x y z := if P x y && Q x z && R y z then r (H x y z) - td H P Q R U V W else 0
    (∑ x ∈ U, ∑ x' ∈ U, ∑ y ∈ V, ∑ y' ∈ V, (∑ z ∈ W, f x y z * f x y' z * f x' y z * f x' y' z)^2) ≤
    ε^8 * (bd P U V * bd Q U W * bd R V W)^4 * c U^2 * c V^2 * c W^2
  (∀ {n} (P Q R : B n) (U V W : S n) (ε : ℝ), br P U V ε → br Q U W ε → br R V W ε → 0 ≤ ε →
    |tc P Q R U V W - bd P U V * bd Q U W * bd R V W * c U * c V * c W| ≤ 10 * ε * c U * c V * c W) ∧
  (∀ εt dm : ℝ, 0 < εt → 0 < dm → ∃ εp : ℝ, 0 < εp ∧
    ∀ {n} (H : Fin 4 → G n) (P : Fin 4 → Fin 4 → B n) (U : Fin 4 → S n),
      (∀ i j : Fin 4, i < j → br (P i j) (U i) (U j) εp ∧ dm ≤ bd (P i j) (U i) (U j)) →
      let q a i j k := td (H a) (P i j) (P i k) (P j k) (U i) (U j) (U k)
      let t a i j k := tr (H a) (P i j) (P i k) (P j k) (U i) (U j) (U k) εt
      t 0 0 1 2 → t 1 0 1 3 → t 2 0 2 3 → t 3 1 2 3 →
      let d i j := bd (P i j) (U i) (U j)
      let dp := d 0 1 * d 0 2 * d 0 3 * d 1 2 * d 1 3 * d 2 3 * c (U 0) * c (U 1) * c (U 2) * c (U 3)
      |(∑ x ∈ U 0, ∑ y ∈ U 1, ∑ z ∈ U 2, ∑ w ∈ U 3, r (H 0 x y z && H 1 x y w && H 2 x z w && H 3 y z w &&
        P 0 1 x y && P 0 2 x z && P 0 3 x w && P 1 2 y z && P 1 3 y w && P 2 3 z w)) -
       q 0 0 1 2 * q 1 0 1 3 * q 2 0 2 3 * q 3 1 2 3 * dp| ≤ 10 * εt * dp)

def H3 : Prop :=
  ∀ (t ℓ m0 : ℕ), 0 < t → 0 < ℓ → 1 ≤ m0 → ∀ εt : ℝ, 0 < εt → ∀ εp : ℕ → ℝ, (∀ k, 0 < εp k) →
  ∃ M N0 : ℕ, ∀ n ≥ N0,
  let B := Fin n → Fin n → Bool
  let S := Finset (Fin n)
  let r (b : Bool) : ℝ := if b then 1 else 0
  let c (A : S) : ℝ := A.card
  let cl {k} (v : Fin n → Fin k) a := Finset.univ.filter (v · = a)
  let eq {k} (v : Fin n → Fin k) := ∀ a, n / k ≤ (cl v a).card ∧ (cl v a).card ≤ n / k + 1
  let bd (P : B) (A C : S) := (∑ a ∈ A, ∑ b ∈ C, r (P a b)) / (c A * c C)
  let br (P : B) (A C : S) (ε : ℝ) := ∀ X ⊆ A, ∀ Y ⊆ C, ε * c A ≤ c X → ε * c C ≤ c Y → |bd P X Y - bd P A C| ≤ ε
  let tc (P Q R : B) (U V W : S) := ∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W, r (P x y && Q x z && R y z)
  let tr (H : Fin n → Fin n → Fin n → Bool) (P Q R : B) (U V W : S) (ε : ℝ) :=
    let p := (∑ x ∈ U, ∑ y ∈ V, ∑ z ∈ W, r (H x y z && P x y && Q x z && R y z)) / tc P Q R U V W
    let f x y z := if P x y && Q x z && R y z then r (H x y z) - p else 0
    (∑ x ∈ U, ∑ x' ∈ U, ∑ y ∈ V, ∑ y' ∈ V, (∑ z ∈ W, f x y z * f x y' z * f x' y z * f x' y' z)^2) ≤
    ε^8 * (bd P U V * bd Q U W * bd R V W)^4 * c U^2 * c V^2 * c W^2
  ∀ (H : Fin n → Fin n → Fin n → Bool) (v : Fin n → Fin t) (p : Fin n → Fin n → Fin ℓ),
    (∀ x y, p x y = p y x) → eq v →
    ∃ (m ℓ' : ℕ) (v' : Fin n → Fin (t * m)) (p' : Fin n → Fin n → Fin ℓ') (vp : Fin (t * m) → Fin t) (pp : Fin (t * m) → Fin (t * m) → Fin ℓ' → Fin ℓ),
      m0 ≤ m ∧ 0 < ℓ' ∧ t * m ≤ M ∧ ℓ' ≤ M ∧ (∀ x y, p' x y = p' y x) ∧ (∀ x, vp (v' x) = v x) ∧
      (∀ a b α, pp a b α = pp b a α) ∧ (∀ x y, pp (v' x) (v' y) (p' x y) = p x y) ∧
      (∀ a, (Finset.univ.filter (vp · = a)).card = m) ∧ eq v' ∧
      let e α x y := decide (p' x y = α)
      (∑ a, ∑ b, if ∀ α : Fin ℓ', br (e α) (cl v' a) (cl v' b) (εp ℓ') then (0:ℝ) else 1) ≤ εt * (t * m : ℝ)^2 ∧
      (∑ a, ∑ b, ∑ c, ∑ α : Fin ℓ', ∑ β : Fin ℓ', ∑ γ : Fin ℓ',
        if tr H (e α) (e β) (e γ) (cl v' a) (cl v' b) (cl v' c) εt then 0 else tc (e α) (e β) (e γ) (cl v' a) (cl v' b) (cl v' c)) ≤ εt * (n : ℝ)^3

theorem main : H1 → H2 → H3 → OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 h3
  have hRam : RamseyStmt := h1.1
  have hSup : SupersatStmt := h1.2
  have hTri : TriCountStmt := h2.1
  have hK4 : K4CountStmt := h2.2
  have hReg : Reg3Stmt := by
    intro t_in ℓ_in m_min ht_in hℓ_in hm_min ε_triad hε ε_pair hεp
    obtain ⟨M, N0, hspec⟩ := h3 t_in ℓ_in m_min ht_in hℓ_in hm_min ε_triad hε ε_pair hεp
    refine ⟨M, N0, fun n hn H P_in heq_in ht_eq hℓ_eq => ?_⟩
    subst ht_eq hℓ_eq
    obtain ⟨m, ℓ', v', p', vp, pp, hm, hℓ', htmM, hℓ'M, hp's, hvpeq, hpps, hppeq, hfib, heqv', hbad, hirreg⟩ :=
      hspec n hn H P_in.vcol P_in.pcol P_in.pcol_symm heq_in
    let S : Partition3 n := {
      t := P_in.t * m
      ht := Nat.mul_pos P_in.ht (lt_of_lt_of_le Nat.zero_lt_one (le_trans hm_min hm))
      ℓ := ℓ'
      hℓ := hℓ'
      vcol := v'
      pcol := p'
      pcol_symm := hp's
    }
    let R : Refines S P_in := {
      vproj := vp
      vproj_eq := hvpeq
      pproj := pp
      pproj_symm := hpps
      pproj_eq := hppeq
    }
    have hbad' : ((badBipPairs S.vcol S.pcol (ε_pair S.ℓ)).card : ℝ) ≤ ε_triad * (S.t : ℝ) ^ 2 := by
      have hcard : ((badBipPairs S.vcol S.pcol (ε_pair S.ℓ)).card : ℝ) =
          ∑ a : Fin (P_in.t * m), ∑ b : Fin (P_in.t * m),
            if ∀ α : Fin ℓ', IsBipReg (fun x y => decide (p' x y = α)) (vCluster v' a) (vCluster v' b) (ε_pair ℓ')
            then (0 : ℝ) else 1 := by
        unfold badBipPairs
        rw [Finset.card_filter]
        push_cast
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases h : ∀ α : Fin ℓ', IsBipReg (fun x y => decide (p' x y = α)) (vCluster v' a) (vCluster v' b) (ε_pair ℓ')
        · have hnot : ¬ ∃ α : Fin ℓ', ¬ IsBipReg (fun x y => decide (p' x y = α)) (vCluster v' a) (vCluster v' b) (ε_pair ℓ') := by
            push_neg; exact h
          simp [h, hnot, S]
        · have hex : ∃ α : Fin ℓ', ¬ IsBipReg (fun x y => decide (p' x y = α)) (vCluster v' a) (vCluster v' b) (ε_pair ℓ') := by
            push_neg at h; exact h
          simp [h, hex, S]
      rw [hcard, show (S.t : ℝ) = (P_in.t : ℝ) * (m : ℝ) from Nat.cast_mul P_in.t m]
      refine le_trans (le_of_eq ?_) hbad
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      exact if_congr Iff.rfl rfl rfl
    have hirreg' : irregTriadTriples H S ε_triad ≤ ε_triad * (n : ℝ) ^ 3 := by
      refine le_trans (le_of_eq ?_) hirreg
      unfold irregTriadTriples
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
      exact if_congr Iff.rfl rfl rfl
    exact ⟨S, R, m, hm, ⟨rfl, hfib⟩, heqv', htmM, hℓ'M, hbad', hirreg'⟩
  exact main_from_hypotheses hRam hSup hTri hK4 hReg

end

end OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H2_R1
