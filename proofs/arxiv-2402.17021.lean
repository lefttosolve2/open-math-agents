import OMAStatements.S_arxiv_2402_17021
import Mathlib
theorem lem_2402 (q x y A B : ℝ) (hq : q < 1) (hx : 0 < x) (hy : 0 ≤ y) (hA : 0 < A)
    (hB0 : 0 < B) (hB1 : B < 1) :
    (OMA.S_arxiv_2402_17021.kappa 1 q x y = A ∧ OMA.S_arxiv_2402_17021.kappa (-1) q x y = -B) ↔
      (x = (1 - q) / ((1 - B) * (1 + A)) ∧ y = A * B * (1 - q) / ((1 - B) * (1 + A))) := by
  unfold OMA.S_arxiv_2402_17021.kappa
  simp only
  set s := 1 - q - x + y with hs
  have hD : 0 ≤ s ^ 2 + 4 * x * y := by positivity
  set R := Real.sqrt (s ^ 2 + 4 * x * y) with hR
  have hR2 : R ^ 2 = s ^ 2 + 4 * x * y := Real.sq_sqrt hD
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hden : 0 < (1 - B) * (1 + A) := by
    apply mul_pos <;> linarith
  have hx2 : (2 * x) ≠ 0 := by positivity
  constructor
  · rintro ⟨h1, h2⟩
    rw [div_eq_iff hx2] at h1 h2
    have hsv : s = x * (A - B) := by linear_combination (h1 + h2) / 2
    have hRv : R = x * (A + B) := by linear_combination (h1 - h2) / 2
    have hy' : y = x * A * B := by
      have : x * (4 * x * A * B - 4 * y) = 0 := by
        rw [hsv, hRv] at hR2
        linear_combination hR2
      have := (mul_eq_zero.1 this).resolve_left hx.ne'
      linarith
    have hxv : x * ((1 - B) * (1 + A)) = 1 - q := by
      rw [hs, hy'] at hsv
      linear_combination -hsv
    have hxe : x = (1 - q) / ((1 - B) * (1 + A)) := by
      rw [eq_div_iff hden.ne']; exact hxv
    refine ⟨hxe, ?_⟩
    rw [hy', hxe]; ring
  · rintro ⟨hxe, hye⟩
    have hxv : x * ((1 - B) * (1 + A)) = 1 - q := by
      rw [hxe, div_mul_cancel₀ _ hden.ne']
    have hyv : y = x * A * B := by
      rw [hye, hxe]; ring
    have hsv : s = x * (A - B) := by
      rw [hs, hyv]; linear_combination -hxv
    have hRv : R = x * (A + B) := by
      have hpos : 0 ≤ x * (A + B) := by positivity
      rw [hR, show s ^ 2 + 4 * x * y = (x * (A + B)) ^ 2 by rw [hsv, hyv]; ring]
      exact Real.sqrt_sq hpos
    rw [hRv, hsv]
    constructor
    · field_simp; ring
    · field_simp; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_17021.main := by
  intro q u v w r α β γ δ hq0 hq1 _ hw hr hα hβ hγ hδ
  have hpos : ∀ e : ℝ, 0 < q ^ e := fun e => Real.rpow_pos_of_pos hq0 e
  have hlt : ∀ e : ℝ, 0 < e → q ^ e < 1 := fun e he => Real.rpow_lt_one hq0.le hq1 he
  have e1 : q ^ (u + r) = q ^ u * q ^ r := Real.rpow_add hq0 u r
  have e2 : q ^ (v + w) = q ^ v * q ^ w := Real.rpow_add hq0 v w
  have L1 := lem_2402 q β δ (q ^ v) (q ^ w) hq1 hβ hδ (hpos v) (hpos w) (hlt w hw)
  have L2 := lem_2402 q α γ (q ^ u) (q ^ r) hq1 hα hγ (hpos u) (hpos r) (hlt r hr)
  rw [e1, e2]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨a1, a2⟩ := L1.1 ⟨h1, h2⟩
    obtain ⟨b1, b2⟩ := L2.1 ⟨h3, h4⟩
    exact ⟨b1, a1, b2, a2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨a1, a2⟩ := L1.2 ⟨h2, h4⟩
    obtain ⟨b1, b2⟩ := L2.2 ⟨h1, h3⟩
    exact ⟨a1, a2, b1, b2⟩
