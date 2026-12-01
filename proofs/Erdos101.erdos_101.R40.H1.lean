import OMAReductions.R_Erdos101_erdos_101_R40
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R40.H1`
-/

open EuclideanGeometry

def erdos101MkR2 (x₀ y₀ : ℝ) : ℝ² :=
  WithLp.toLp 2 (fun i : Fin 2 => match i with | ⟨0, _⟩ => x₀ | _ => y₀)

lemma erdos101_r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    (funext fun i => match i with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1)

lemma erdos101_lineMap_coord (p₁ p₂ : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p₁ p₂ t) i = t * (p₂ i - p₁ i) + p₁ i := by
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  rfl

lemma erdos101_line_hyperplane {p₁ p₂ : ℝ²} (hne : p₁ ≠ p₂) :
    let a := p₁ 1 - p₂ 1
    let b := p₂ 0 - p₁ 0
    let c := p₁ 0 * p₂ 1 - p₂ 0 * p₁ 1
    0 < a ^ 2 + b ^ 2 ∧
      ∀ p : ℝ², p ∈ line[ℝ, p₁, p₂] ↔ a * p 0 + b * p 1 + c = 0 := by
  intro a b c
  have hpos : 0 < a ^ 2 + b ^ 2 := by
    by_contra hle
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have h0 : p₁ 0 = p₂ 0 := by dsimp [b] at hb0; linarith
    have h1 : p₁ 1 = p₂ 1 := by dsimp [a] at ha0; linarith
    exact hne (erdos101_r2_ext h0 h1)
  refine ⟨hpos, fun p => ?_⟩
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    rw [erdos101_lineMap_coord p₁ p₂ t 0, erdos101_lineMap_coord p₁ p₂ t 1]
    dsimp [a, b, c]
    ring
  · intro heq
    let D : ℝ := a ^ 2 + b ^ 2
    have hD_ne : D ≠ 0 := hpos.ne'
    let t : ℝ := (b * (p 0 - p₁ 0) - a * (p 1 - p₁ 1)) / D
    have hDt : D * t = b * (p 0 - p₁ 0) - a * (p 1 - p₁ 1) := mul_div_cancel₀ _ hD_ne
    refine ⟨t, erdos101_r2_ext ?_ ?_⟩
    · rw [erdos101_lineMap_coord p₁ p₂ t 0]
      apply mul_left_cancel₀ hD_ne
      have hdiff : D * (t * (p₂ 0 - p₁ 0) + p₁ 0 - p 0) = 0 := by
        calc
          D * (t * (p₂ 0 - p₁ 0) + p₁ 0 - p 0)
            = (D * t) * (p₂ 0 - p₁ 0) + D * (p₁ 0 - p 0) := by ring
          _ = (b * (p 0 - p₁ 0) - a * (p 1 - p₁ 1)) * (p₂ 0 - p₁ 0) +
                D * (p₁ 0 - p 0) := by rw [hDt]
          _ = -a * (a * p 0 + b * p 1 + c) := by dsimp [D, a, b, c]; ring
          _ = 0 := by rw [heq, mul_zero]
      linarith
    · rw [erdos101_lineMap_coord p₁ p₂ t 1]
      apply mul_left_cancel₀ hD_ne
      have hdiff : D * (t * (p₂ 1 - p₁ 1) + p₁ 1 - p 1) = 0 := by
        calc
          D * (t * (p₂ 1 - p₁ 1) + p₁ 1 - p 1)
            = (D * t) * (p₂ 1 - p₁ 1) + D * (p₁ 1 - p 1) := by ring
          _ = (b * (p 0 - p₁ 0) - a * (p 1 - p₁ 1)) * (p₂ 1 - p₁ 1) +
                D * (p₁ 1 - p 1) := by rw [hDt]
          _ = -b * (a * p 0 + b * p 1 + c) := by dsimp [D, a, b, c]; ring
          _ = 0 := by rw [heq, mul_zero]
      linarith

section Erdos101Aux
open Classical

noncomputable def erdos101Pair (L : AffineSubspace ℝ ℝ²) : ℝ² × ℝ² :=
  if h : ∃ p₁ p₂ : ℝ², p₁ ≠ p₂ ∧ line[ℝ, p₁, p₂] = L then
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else
    (0, 0)

end Erdos101Aux

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R40.H1 := by
  classical
  intro S B hB
  let aL : AffineSubspace ℝ ℝ² → ℝ :=
    fun L => (erdos101Pair L).1 1 - (erdos101Pair L).2 1
  let bL : AffineSubspace ℝ ℝ² → ℝ :=
    fun L => (erdos101Pair L).2 0 - (erdos101Pair L).1 0
  let cL : AffineSubspace ℝ ℝ² → ℝ :=
    fun L => (erdos101Pair L).1 0 * (erdos101Pair L).2 1 -
      (erdos101Pair L).2 0 * (erdos101Pair L).1 1
  have hrep : ∀ L ∈ B,
      0 < (aL L) ^ 2 + (bL L) ^ 2 ∧
      ∀ p : ℝ², p ∈ L ↔ aL L * p 0 + bL L * p 1 + cL L = 0 := by
    intro L hL
    obtain ⟨⟨p₁, _, p₂, _, hne, heq⟩, _⟩ := hB L hL
    have hex : ∃ q₁ q₂ : ℝ², q₁ ≠ q₂ ∧ line[ℝ, q₁, q₂] = L := ⟨p₁, p₂, hne, heq⟩
    have hpair : erdos101Pair L =
        (Classical.choose hex, Classical.choose (Classical.choose_spec hex)) :=
      dif_pos hex
    obtain ⟨hne_c, heq_c⟩ := Classical.choose_spec (Classical.choose_spec hex)
    have hhyp := erdos101_line_hyperplane hne_c
    rw [heq_c] at hhyp
    dsimp only [aL, bL, cL]
    rw [hpair]
    exact hhyp
  refine ⟨aL, bL, cL, hrep, ?_, ?_⟩
  · intro L₁ hL₁ L₂ hL₂ hne hdet0 p ⟨hp₁, hp₂⟩
    obtain ⟨hpos₁, hmem₁⟩ := hrep L₁ hL₁
    obtain ⟨hpos₂, hmem₂⟩ := hrep L₂ hL₂
    have hp1_eq : aL L₁ * p 0 + bL L₁ * p 1 + cL L₁ = 0 := (hmem₁ p).mp hp₁
    have hp2_eq : aL L₂ * p 0 + bL L₂ * p 1 + cL L₂ = 0 := (hmem₂ p).mp hp₂
    apply hne
    refine SetLike.ext fun q => ?_
    rw [hmem₁ q, hmem₂ q]
    have hid1 : ((aL L₂) ^ 2 + (bL L₂) ^ 2) * (aL L₁ * q 0 + bL L₁ * q 1 + cL L₁) =
        (aL L₁ * aL L₂ + bL L₁ * bL L₂) * (aL L₂ * q 0 + bL L₂ * q 1 + cL L₂) := by
      calc
        ((aL L₂) ^ 2 + (bL L₂) ^ 2) * (aL L₁ * q 0 + bL L₁ * q 1 + cL L₁)
          = (aL L₁ * aL L₂ + bL L₁ * bL L₂) * (aL L₂ * q 0 + bL L₂ * q 1 + cL L₂) +
              ((aL L₂) ^ 2 + (bL L₂) ^ 2) * (aL L₁ * p 0 + bL L₁ * p 1 + cL L₁) -
              (aL L₁ * aL L₂ + bL L₁ * bL L₂) * (aL L₂ * p 0 + bL L₂ * p 1 + cL L₂) +
              (bL L₂ * (q 0 - p 0) - aL L₂ * (q 1 - p 1)) *
                (aL L₁ * bL L₂ - aL L₂ * bL L₁) := by ring
        _ = (aL L₁ * aL L₂ + bL L₁ * bL L₂) * (aL L₂ * q 0 + bL L₂ * q 1 + cL L₂) := by
              rw [hp1_eq, hp2_eq, hdet0]; ring
    have hid2 : ((aL L₁) ^ 2 + (bL L₁) ^ 2) * (aL L₂ * q 0 + bL L₂ * q 1 + cL L₂) =
        (aL L₁ * aL L₂ + bL L₁ * bL L₂) * (aL L₁ * q 0 + bL L₁ * q 1 + cL L₁) := by
      calc
        ((aL L₁) ^ 2 + (bL L₁) ^ 2) * (aL L₂ * q 0 + bL L₂ * q 1 + cL L₂)
          = (aL L₁ * aL L₂ + bL L₁ * bL L₂) * (aL L₁ * q 0 + bL L₁ * q 1 + cL L₁) +
              ((aL L₁) ^ 2 + (bL L₁) ^ 2) * (aL L₂ * p 0 + bL L₂ * p 1 + cL L₂) -
              (aL L₁ * aL L₂ + bL L₁ * bL L₂) * (aL L₁ * p 0 + bL L₁ * p 1 + cL L₁) -
              (bL L₁ * (q 0 - p 0) - aL L₁ * (q 1 - p 1)) *
                (aL L₁ * bL L₂ - aL L₂ * bL L₁) := by ring
        _ = (aL L₁ * aL L₂ + bL L₁ * bL L₂) * (aL L₁ * q 0 + bL L₁ * q 1 + cL L₁) := by
              rw [hp1_eq, hp2_eq, hdet0]; ring
    constructor
    · intro hq1
      rw [hq1, mul_zero] at hid2
      exact mul_left_cancel₀ hpos₁.ne' (hid2.trans (mul_zero _).symm)
    · intro hq2
      rw [hq2, mul_zero] at hid1
      exact mul_left_cancel₀ hpos₂.ne' (hid1.trans (mul_zero _).symm)
  · intro L₁ hL₁ L₂ hL₂ hΔ
    obtain ⟨_, hmem₁⟩ := hrep L₁ hL₁
    obtain ⟨_, hmem₂⟩ := hrep L₂ hL₂
    let Δ : ℝ := aL L₁ * bL L₂ - aL L₂ * bL L₁
    let p : ℝ² := erdos101MkR2
      ((bL L₁ * cL L₂ - bL L₂ * cL L₁) / Δ)
      ((cL L₁ * aL L₂ - cL L₂ * aL L₁) / Δ)
    have hp0 : p 0 = (bL L₁ * cL L₂ - bL L₂ * cL L₁) / Δ := rfl
    have hp1 : p 1 = (cL L₁ * aL L₂ - cL L₂ * aL L₁) / Δ := rfl
    have hΔx : Δ * p 0 = bL L₁ * cL L₂ - bL L₂ * cL L₁ := by
      rw [hp0]; exact mul_div_cancel₀ _ hΔ
    have hΔy : Δ * p 1 = cL L₁ * aL L₂ - cL L₂ * aL L₁ := by
      rw [hp1]; exact mul_div_cancel₀ _ hΔ
    refine ⟨p, ?_, ?_, ?_, hΔx, hΔy, ?_⟩
    · rw [hmem₁ p]
      apply mul_left_cancel₀ hΔ
      calc
        Δ * (aL L₁ * p 0 + bL L₁ * p 1 + cL L₁)
          = aL L₁ * (Δ * p 0) + bL L₁ * (Δ * p 1) + Δ * cL L₁ := by ring
        _ = aL L₁ * (bL L₁ * cL L₂ - bL L₂ * cL L₁) +
              bL L₁ * (cL L₁ * aL L₂ - cL L₂ * aL L₁) +
              (aL L₁ * bL L₂ - aL L₂ * bL L₁) * cL L₁ := by rw [hΔx, hΔy]
        _ = Δ * 0 := by ring
    · rw [hmem₂ p]
      apply mul_left_cancel₀ hΔ
      calc
        Δ * (aL L₂ * p 0 + bL L₂ * p 1 + cL L₂)
          = aL L₂ * (Δ * p 0) + bL L₂ * (Δ * p 1) + Δ * cL L₂ := by ring
        _ = aL L₂ * (bL L₁ * cL L₂ - bL L₂ * cL L₁) +
              bL L₂ * (cL L₁ * aL L₂ - cL L₂ * aL L₁) +
              (aL L₁ * bL L₂ - aL L₂ * bL L₁) * cL L₂ := by rw [hΔx, hΔy]
        _ = Δ * 0 := by ring
    · intro q hq₁ hq₂
      have hq1_eq : aL L₁ * q 0 + bL L₁ * q 1 + cL L₁ = 0 := (hmem₁ q).mp hq₁
      have hq2_eq : aL L₂ * q 0 + bL L₂ * q 1 + cL L₂ = 0 := (hmem₂ q).mp hq₂
      refine erdos101_r2_ext ?_ ?_
      · apply mul_left_cancel₀ hΔ
        calc
          Δ * q 0
            = bL L₂ * (aL L₁ * q 0 + bL L₁ * q 1 + cL L₁) -
                bL L₁ * (aL L₂ * q 0 + bL L₂ * q 1 + cL L₂) +
                (bL L₁ * cL L₂ - bL L₂ * cL L₁) := by dsimp [Δ]; ring
          _ = bL L₁ * cL L₂ - bL L₂ * cL L₁ := by rw [hq1_eq, hq2_eq]; ring
          _ = Δ * p 0 := hΔx.symm
      · apply mul_left_cancel₀ hΔ
        calc
          Δ * q 1
            = aL L₁ * (aL L₂ * q 0 + bL L₂ * q 1 + cL L₂) -
                aL L₂ * (aL L₁ * q 0 + bL L₁ * q 1 + cL L₁) +
                (cL L₁ * aL L₂ - cL L₂ * aL L₁) := by dsimp [Δ]; ring
          _ = cL L₁ * aL L₂ - cL L₂ * aL L₁ := by rw [hq1_eq, hq2_eq]; ring
          _ = Δ * p 1 := hΔy.symm
    · intro L₃ hL₃
      obtain ⟨_, hmem₃⟩ := hrep L₃ hL₃
      rw [hmem₃ p]
      have hdet3 : Δ * (aL L₃ * p 0 + bL L₃ * p 1 + cL L₃) =
          aL L₁ * (bL L₂ * cL L₃ - bL L₃ * cL L₂) -
            bL L₁ * (aL L₂ * cL L₃ - aL L₃ * cL L₂) +
            cL L₁ * (aL L₂ * bL L₃ - aL L₃ * bL L₂) := by
        calc
          Δ * (aL L₃ * p 0 + bL L₃ * p 1 + cL L₃)
            = aL L₃ * (Δ * p 0) + bL L₃ * (Δ * p 1) + Δ * cL L₃ := by ring
          _ = aL L₃ * (bL L₁ * cL L₂ - bL L₂ * cL L₁) +
                bL L₃ * (cL L₁ * aL L₂ - cL L₂ * aL L₁) +
                (aL L₁ * bL L₂ - aL L₂ * bL L₁) * cL L₃ := by rw [hΔx, hΔy]
          _ = aL L₁ * (bL L₂ * cL L₃ - bL L₃ * cL L₂) -
                bL L₁ * (aL L₂ * cL L₃ - aL L₃ * cL L₂) +
                cL L₁ * (aL L₂ * bL L₃ - aL L₃ * bL L₂) := by ring
      rw [← hdet3]
      constructor
      · intro h0
        rw [h0, mul_zero]
      · intro h0
        exact mul_left_cancel₀ hΔ (h0.trans (mul_zero Δ).symm)
