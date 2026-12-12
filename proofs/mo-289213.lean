import OMAStatements.S_mo_289213
import Mathlib
open OMA.S_mo_289213

theorem OMA.S_mo_289213.fwd {K : Type*} [Field K] {d : K} (h2 : (2 : K) ≠ 0) (P : K × K × K)
    (z : QuadExt K d) (hz : z.im ≠ 0) (hP : ProjEq P (phiAff z)) :
    P.2.2 ≠ 0 ∧ ∃ y : K, y ≠ 0 ∧ discForm P = d * y ^ 2 := by
  obtain ⟨P1, P2, P3⟩ := P
  obtain ⟨x, y⟩ := z
  obtain ⟨c, hc, hE⟩ := hP
  simp only [phiAff, qNorm, qTrace, Prod.mk.injEq] at hE hz ⊢
  obtain ⟨hN, hT, h1⟩ := hE
  have h3 : P3 ≠ 0 := by intro h; rw [h, mul_zero] at h1; exact one_ne_zero h1
  refine ⟨h3, 2 * y * P3, mul_ne_zero (mul_ne_zero h2 hz) h3, ?_⟩
  · have e2 : P2 = 2 * x * P3 := by linear_combination P2 * h1 - P3 * hT
    have e1 : P1 = (x ^ 2 - d * y ^ 2) * P3 := by linear_combination P1 * h1 - P3 * hN
    simp only [discForm]
    rw [e1, e2]; ring

/-- Explicit computations in K(√d) represented as pairs: norm/trace separate Galois orbits,
the discriminant of the image is 4d·im², projective rescaling gives the square-class
characterisation; the secant and Möbius identities are polynomial identities. -/
theorem OMA.solution : type_of% @OMA.S_mo_289213.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ h2 d hd
    have hd0 : d ≠ 0 := fun h => hd 0 (by simp [h])
    refine ⟨fun z => ?_, fun z₁ z₂ => ?_, fun z => ?_, fun P hP => ?_⟩
    · obtain ⟨x, y⟩ := z; simp [phiAff, qConj, qNorm, qTrace]
    · obtain ⟨x1, y1⟩ := z₁
      obtain ⟨x2, y2⟩ := z₂
      simp only [phiAff, qNorm, qTrace, qConj, Prod.mk.injEq, QuadExt.mk.injEq, and_true]
      constructor
      · rintro ⟨hN, hT⟩
        have hx : x1 = x2 := mul_left_cancel₀ h2 hT
        subst hx
        have : d * ((y2 - y1) * (y2 + y1)) = 0 := by linear_combination hN
        rcases mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hd0) with h | h
        · left; exact ⟨rfl, by linear_combination h⟩
        · right; exact ⟨rfl, by linear_combination h⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨rfl, rfl⟩
        · exact ⟨by ring, rfl⟩
    · obtain ⟨x, y⟩ := z
      have hD : discForm (phiAff (⟨x, y⟩ : QuadExt K d)) = 4 * d * y ^ 2 := by
        simp only [discForm, phiAff, qNorm, qTrace]; ring
      refine ⟨hD, ?_⟩
      rw [hD]
      have h4 : (4 : K) ≠ 0 := by
        have : (4 : K) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2 h2
      simp [h4, hd0]
    · constructor
      · rintro ⟨z, hz, hPz⟩
        exact (OMA.S_mo_289213.fwd h2 P z hz hPz).2
      · rintro ⟨y, hy, hdisc⟩
        have h4 : (4 : K) ≠ 0 := by
          have : (4 : K) = 2 * 2 := by norm_num
          rw [this]; exact mul_ne_zero h2 h2
        obtain ⟨P1, P2, P3⟩ := P
        simp only at hP
        simp only [discForm] at hdisc
        refine ⟨⟨P2 / (2 * P3), y / (2 * P3)⟩, ?_, 1 / P3, by simp [hP], ?_⟩
        · simp only; exact div_ne_zero hy (mul_ne_zero h2 hP)
        · simp only [phiAff, qNorm, qTrace, Prod.mk.injEq]
          refine ⟨?_, by field_simp, by field_simp⟩
          linear_combination (norm := skip) (1 / (4 * P3 ^ 2)) * hdisc
          field_simp
          ring
  · intro K _ h2 d
    refine ⟨fun p q z => ?_, fun p q hpq => ?_, fun α β γ => ?_⟩
    · obtain ⟨x, y⟩ := z
      simp only [shuffledExpr, secantLine, phiAff, qAdd, qMul, qSub, qConj, qOfBase, qNorm,
        qTrace]
      constructor <;> ring
    · refine ⟨?_, ?_, fun α β γ e1 e2 => ?_⟩
      · simp only [secantLine, phiAff, qOfBase, qNorm, qTrace]; ring
      · simp only [secantLine, phiAff, qOfBase, qNorm, qTrace]; ring
      · simp only [phiAff, qOfBase, qNorm, qTrace] at e1 e2
        have hb : α * (p + q) + 2 * β = 0 := by
          have : (p - q) * (α * (p + q) + 2 * β) = 0 := by linear_combination e1 - e2
          exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hpq)
        refine ⟨α / 2, by field_simp, ?_, ?_⟩
        · linear_combination (norm := skip) (1 / 2 : K) * hb
          field_simp; ring
        · linear_combination (norm := skip) e1 - p * hb
          field_simp; ring
    · constructor
      · simp [phiHom, qOfBase, qNorm, qAdd, qMul, qConj]
      · intro hα z
        subst hα
        simp only [phiAff]; ring
  · intro K _ d a b c e
    refine ⟨fun u v => ?_, fun P => ?_⟩
    · obtain ⟨u1, u2⟩ := u
      obtain ⟨v1, v2⟩ := v
      simp only [phiHom, mobiusAct, pgl3Act, qNorm, qAdd, qMul, qConj, qSmul, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring⟩
    · obtain ⟨X, Y, Z⟩ := P
      simp only [discForm, pgl3Act]; ring
  · intro K _ h2 d₁ d₂ hd₁ hd₂ hsep P ⟨⟨z₁, hz₁, hP₁⟩, ⟨z₂, hz₂, hP₂⟩⟩
    obtain ⟨-, y₁, hy₁, e₁⟩ := OMA.S_mo_289213.fwd h2 P z₁ hz₁ hP₁
    obtain ⟨-, y₂, hy₂, e₂⟩ := OMA.S_mo_289213.fwd h2 P z₂ hz₂ hP₂
    have : d₁ * y₁ ^ 2 = d₂ * y₂ ^ 2 := e₁.symm.trans e₂
    apply hsep (y₁ / y₂)
    field_simp
    linear_combination this
  · refine ⟨fun s h => by nlinarith [sq_nonneg s], fun s h => by nlinarith [sq_nonneg s],
      by norm_num [discForm], ⟨⟨0, 1 / 2⟩, by norm_num, 1 / 2, by norm_num, ?_⟩, ?_⟩
    · simp only [phiAff, qNorm, qTrace, Prod.mk.injEq]; norm_num
    · rintro ⟨z, hz, hPz⟩
      obtain ⟨-, y, hy, hdisc⟩ := OMA.S_mo_289213.fwd (by norm_num) _ z hz hPz
      simp only [discForm] at hdisc
      have hq : (y / 2) ^ 2 = 2 := by linear_combination (1 / 4 : ℚ) * hdisc
      apply irrational_sqrt_two
      refine ⟨|y / 2|, ?_⟩
      have : ((y / 2 : ℚ) : ℝ) ^ 2 = 2 := by exact_mod_cast hq
      rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, this]
