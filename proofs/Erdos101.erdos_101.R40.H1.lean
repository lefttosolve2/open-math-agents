import OMAReductions.R_Erdos101_erdos_101_R40
import Mathlib

/-!
# Projective Line-Covector Duality, Parallel Disjointness, and Cramer-Cayley 3x3 Concurrency

For each line `L = affineSpan ℝ {p₁, p₂}` (`p₁ ≠ p₂`) in `B`, we assign the exact implicit
covector `(aL L, bL L, cL L) = (p₁ 1 - p₂ 1, p₂ 0 - p₁ 0, p₁ 0 * p₂ 1 - p₂ 0 * p₁ 1)`.
Then:
1. `0 < (aL L) ^ 2 + (bL L) ^ 2` and `p ∈ L ↔ aL L * p 0 + bL L * p 1 + cL L = 0`;
2. Distinct parallel lines (`aL L₁ * bL L₂ - aL L₂ * bL L₁ = 0`) are disjoint;
3. Non-parallel lines (`Δ = aL L₁ * bL L₂ - aL L₂ * bL L₁ ≠ 0`) meet at the unique Cramer
   point `p` with `Δ * p 0 = bL L₁ * cL L₂ - bL L₂ * cL L₁` and
   `Δ * p 1 = cL L₁ * aL L₂ - cL L₂ * aL L₁`, and `p ∈ L₃` holds iff the 3x3 Cayley
   determinant of `(L₁, L₂, L₃)` vanishes.
-/

open EuclideanGeometry
open scoped Classical

private lemma mem_affineSpan_pair_iff (p₁ p₂ p : ℝ²) :
    p ∈ affineSpan ℝ ({p₁, p₂} : Set ℝ²) ↔ ∃ t : ℝ, p = t • (p₂ - p₁) + p₁ := by
  constructor
  · intro hp
    let L : AffineSubspace ℝ ℝ² :=
      { carrier := {q | ∃ t : ℝ, q = t • (p₂ - p₁) + p₁}
        smul_vsub_vadd_mem' := fun c q₁ q₂ q₃ h₁ h₂ h₃ => by
          rcases h₁ with ⟨t₁, rfl⟩
          rcases h₂ with ⟨t₂, rfl⟩
          rcases h₃ with ⟨t₃, rfl⟩
          refine ⟨c * (t₁ - t₂) + t₃, ?_⟩
          simp only [vsub_eq_sub, vadd_eq_add]
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          ring }
    have hsub : affineSpan ℝ ({p₁, p₂} : Set ℝ²) ≤ L := by
      rw [affineSpan_le]
      rintro x (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    exact hsub hp
  · rintro ⟨t, rfl⟩
    have hp₁ : p₁ ∈ affineSpan ℝ ({p₁, p₂} : Set ℝ²) := subset_affineSpan ℝ _ (by simp)
    have hp₂ : p₂ ∈ affineSpan ℝ ({p₁, p₂} : Set ℝ²) := subset_affineSpan ℝ _ (by simp)
    simpa only [vsub_eq_sub, vadd_eq_add] using
      (affineSpan ℝ ({p₁, p₂} : Set ℝ²)).smul_vsub_vadd_mem t hp₂ hp₁ hp₁

private lemma line_covector_iff {p₁ p₂ : ℝ²} (hne : p₁ ≠ p₂) :
    let a : ℝ := p₁ 1 - p₂ 1
    let b : ℝ := p₂ 0 - p₁ 0
    let c : ℝ := p₁ 0 * p₂ 1 - p₂ 0 * p₁ 1
    0 < a ^ 2 + b ^ 2 ∧
    ∀ p : ℝ², p ∈ affineSpan ℝ ({p₁, p₂} : Set ℝ²) ↔ a * p 0 + b * p 1 + c = 0 := by
  intro a b c
  have hpos : 0 < a ^ 2 + b ^ 2 := by
    by_contra hle
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    apply hne
    ext i
    fin_cases i
    · exact (by dsimp only [b] at hb; linarith : p₁ 0 = p₂ 0)
    · exact (by dsimp only [a] at ha; linarith : p₁ 1 = p₂ 1)
  refine ⟨hpos, fun p => ?_⟩
  rw [mem_affineSpan_pair_iff]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [a, b, c, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  · intro heq
    by_cases hb0 : b ≠ 0
    · refine ⟨(p 0 - p₁ 0) / b, ?_⟩
      ext i
      fin_cases i
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        have h0 : (p 0 - p₁ 0) / b * (p₂ 0 - p₁ 0) + p₁ 0 = p 0 := by
          field_simp [hb0]
          dsimp only [b]
          ring
        exact h0.symm
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        have h1 : (p 0 - p₁ 0) / b * (p₂ 1 - p₁ 1) + p₁ 1 = p 1 := by
          field_simp [hb0]
          dsimp only [a, b, c] at heq ⊢
          linarith
        exact h1.symm
    · push Not at hb0
      have ha0 : a ≠ 0 := by
        intro ha
        rw [ha, hb0] at hpos
        norm_num at hpos
      refine ⟨(p₁ 1 - p 1) / a, ?_⟩
      ext i
      fin_cases i
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        have hx0 : p₂ 0 = p₁ 0 := by dsimp only [b] at hb0; linarith
        have hp0 : p 0 = p₁ 0 := by
          dsimp only [a, b, c] at heq
          have h1 : a * (p 0 - p₁ 0) = 0 := by
            rw [hx0] at heq
            dsimp only [a]
            linarith
          rcases mul_eq_zero.mp h1 with h | h
          · exact absurd h ha0
          · linarith
        have h0 : (p₁ 1 - p 1) / a * (p₂ 0 - p₁ 0) + p₁ 0 = p 0 := by
          rw [hx0, hp0]
          ring
        exact h0.symm
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        have h1 : (p₁ 1 - p 1) / a * (p₂ 1 - p₁ 1) + p₁ 1 = p 1 := by
          field_simp [ha0]
          dsimp only [a]
          ring
        exact h1.symm

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R40.H1 := by
  intro S B hB
  have hex_cov : ∀ L : AffineSubspace ℝ ℝ², L ∈ B →
      ∃ t : ℝ × ℝ × ℝ, 0 < t.1 ^ 2 + t.2.1 ^ 2 ∧
        ∀ p : ℝ², p ∈ L ↔ t.1 * p 0 + t.2.1 * p 1 + t.2.2 = 0 := by
    intro L hL
    have hmem := hB L hL
    obtain ⟨⟨p₁, _, p₂, _, hne, rfl⟩, _⟩ := hmem
    exact ⟨(p₁ 1 - p₂ 1, p₂ 0 - p₁ 0, p₁ 0 * p₂ 1 - p₂ 0 * p₁ 1), line_covector_iff hne⟩
  let f : AffineSubspace ℝ ℝ² → ℝ × ℝ × ℝ := fun L =>
    if hL : L ∈ B then Classical.choose (hex_cov L hL) else (0, 0, 0)
  let aL : AffineSubspace ℝ ℝ² → ℝ := fun L => (f L).1
  let bL : AffineSubspace ℝ ℝ² → ℝ := fun L => (f L).2.1
  let cL : AffineSubspace ℝ ℝ² → ℝ := fun L => (f L).2.2
  have hrep : ∀ L ∈ B, 0 < (aL L) ^ 2 + (bL L) ^ 2 ∧
      ∀ p : ℝ², p ∈ L ↔ aL L * p 0 + bL L * p 1 + cL L = 0 := by
    intro L hL
    have hspec := Classical.choose_spec (hex_cov L hL)
    simpa only [aL, bL, cL, f, dif_pos hL] using hspec
  refine ⟨aL, bL, cL, hrep, ?_, ?_⟩
  · -- Parallel disjointness
    intro L₁ hL₁ L₂ hL₂ hne hdet p ⟨hp₁, hp₂⟩
    obtain ⟨hpos₁, heq₁⟩ := hrep L₁ hL₁
    obtain ⟨hpos₂, heq₂⟩ := hrep L₂ hL₂
    have h1 := (heq₁ p).mp hp₁
    have h2 := (heq₂ p).mp hp₂
    apply hne
    ext q
    rw [heq₁ q, heq₂ q]
    by_cases ha₁ : aL L₁ ≠ 0
    · have ha₂ : aL L₂ ≠ 0 := by
        intro ha₂
        have hb₂ : bL L₂ = 0 := by
          have : aL L₁ * bL L₂ = 0 := by
            rw [ha₂, zero_mul, sub_zero] at hdet
            exact hdet
          exact (mul_eq_zero.mp this).resolve_left ha₁
        rw [ha₂, hb₂] at hpos₂
        norm_num at hpos₂
      have hid : aL L₁ * (aL L₂ * q 0 + bL L₂ * q 1 + cL L₂) =
          aL L₂ * (aL L₁ * q 0 + bL L₁ * q 1 + cL L₁) := by
        linear_combination (q 1 - p 1) * hdet + aL L₁ * h2 - aL L₂ * h1
      constructor
      · intro hq1
        rw [hq1, mul_zero] at hid
        exact (mul_eq_zero.mp hid).resolve_left ha₁
      · intro hq2
        rw [hq2, mul_zero] at hid
        exact (mul_eq_zero.mp hid.symm).resolve_left ha₂
    · push Not at ha₁
      have hb₁ : bL L₁ ≠ 0 := by
        intro hb₁
        rw [ha₁, hb₁] at hpos₁
        norm_num at hpos₁
      have hb₂ : bL L₂ ≠ 0 := by
        intro hb₂
        have ha₂ : aL L₂ = 0 := by
          have : aL L₂ * bL L₁ = 0 := by
            rw [ha₁, zero_mul, zero_sub, neg_eq_zero] at hdet
            exact hdet
          exact (mul_eq_zero.mp this).resolve_right hb₁
        rw [ha₂, hb₂] at hpos₂
        norm_num at hpos₂
      have hid : bL L₁ * (aL L₂ * q 0 + bL L₂ * q 1 + cL L₂) =
          bL L₂ * (aL L₁ * q 0 + bL L₁ * q 1 + cL L₁) := by
        linear_combination (p 0 - q 0) * hdet + bL L₁ * h2 - bL L₂ * h1
      constructor
      · intro hq1
        rw [hq1, mul_zero] at hid
        exact (mul_eq_zero.mp hid).resolve_left hb₁
      · intro hq2
        rw [hq2, mul_zero] at hid
        exact (mul_eq_zero.mp hid.symm).resolve_left hb₂
  · -- Cramer meet and 3x3 Cayley concurrency
    intro L₁ hL₁ L₂ hL₂ hΔ
    let Δ : ℝ := aL L₁ * bL L₂ - aL L₂ * bL L₁
    have hΔ' : Δ ≠ 0 := hΔ
    let px : ℝ := (bL L₁ * cL L₂ - bL L₂ * cL L₁) / Δ
    let py : ℝ := (cL L₁ * aL L₂ - cL L₂ * aL L₁) / Δ
    let p : ℝ² := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![px, py]
    have hp0 : p 0 = px := rfl
    have hp1 : p 1 = py := rfl
    have hΔx : Δ * p 0 = bL L₁ * cL L₂ - bL L₂ * cL L₁ := by
      rw [hp0]; dsimp only [px]; exact mul_div_cancel₀ _ hΔ'
    have hΔy : Δ * p 1 = cL L₁ * aL L₂ - cL L₂ * aL L₁ := by
      rw [hp1]; dsimp only [py]; exact mul_div_cancel₀ _ hΔ'
    have hpL₁ : p ∈ L₁ := by
      rw [(hrep L₁ hL₁).2 p]
      apply mul_left_cancel₀ hΔ'
      rw [mul_zero]
      linear_combination aL L₁ * hΔx + bL L₁ * hΔy
    have hpL₂ : p ∈ L₂ := by
      rw [(hrep L₂ hL₂).2 p]
      apply mul_left_cancel₀ hΔ'
      rw [mul_zero]
      linear_combination aL L₂ * hΔx + bL L₂ * hΔy
    refine ⟨p, hpL₁, hpL₂, ?_, hΔx, hΔy, ?_⟩
    · intro q hq₁ hq₂
      have h1 := ((hrep L₁ hL₁).2 q).mp hq₁
      have h2 := ((hrep L₂ hL₂).2 q).mp hq₂
      ext i
      fin_cases i
      · apply mul_left_cancel₀ hΔ'
        dsimp only [Fin.zero_eta, Fin.isValue]
        linear_combination bL L₂ * h1 - bL L₁ * h2 - hΔx
      · apply mul_left_cancel₀ hΔ'
        dsimp only [Fin.mk_one, Fin.isValue]
        linear_combination -aL L₂ * h1 + aL L₁ * h2 - hΔy
    · intro L₃ hL₃
      rw [(hrep L₃ hL₃).2 p]
      have hkey : Δ * (aL L₃ * p 0 + bL L₃ * p 1 + cL L₃) =
          aL L₁ * (bL L₂ * cL L₃ - bL L₃ * cL L₂) -
          bL L₁ * (aL L₂ * cL L₃ - aL L₃ * cL L₂) +
          cL L₁ * (aL L₂ * bL L₃ - aL L₃ * bL L₂) := by
        linear_combination aL L₃ * hΔx + bL L₃ * hΔy
      constructor
      · intro h
        rw [h, mul_zero] at hkey
        exact hkey.symm
      · intro h
        rw [h] at hkey
        exact (mul_eq_zero.mp hkey).resolve_left hΔ'
