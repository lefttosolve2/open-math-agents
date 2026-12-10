import OMAStatements.S_mo_263449
import Mathlib

open scoped InnerProductSpace

open Submodule in
theorem OMA.solution : type_of% @OMA.S_mo_263449.main := by
  intro H _ _ _ hb R hR η hsep
  intro p
  have hsep' : ∀ a ∈ R, a η = 0 → a = 0 := by
    intro a ha h0
    have h1 : (fun a : R => (a : H →L[ℂ] H) η) ⟨a, ha⟩ = (fun a : R => (a : H →L[ℂ] H) η) 0 := by
      simp [h0]
    have := hsep h1
    simpa using congrArg Subtype.val this
  have hη : η ≠ 0 := by
    intro h0
    obtain ⟨b⟩ := hb
    have h1 : (1 : H →L[ℂ] H) = 0 := hsep' 1 (one_mem R) (by simp [h0])
    have hb0 : ‖b 0‖ = 1 := b.orthonormal.1 0
    have : b 0 = 0 := by simpa using congrArg (fun f : H →L[ℂ] H => f (b 0)) h1
    rw [this] at hb0
    simp at hb0
  have hself : ∀ q : H →L[ℂ] H, IsStarProjection q → ∀ x y, ⟪q x, y⟫_ℂ = ⟪x, q y⟫_ℂ := by
    intro q hq x y
    exact hq.isSelfAdjoint.isSymmetric x y
  have hidem : ∀ q : H →L[ℂ] H, IsStarProjection q → ∀ x, q (q x) = q x := by
    intro q hq x
    have := hq.isIdempotentElem.eq
    simpa using congrArg (fun f : H →L[ℂ] H => f x) this
  have KL : ∀ q ∈ R, IsStarProjection q → q ≠ 0 →
      ∃ x, x ≠ 0 ∧ q x = x ∧ ⟪η, x⟫_ℂ = 0 := by
    intro q hqR hq hq0
    by_contra hcon
    push Not at hcon
    set w := q η with hw
    have hw0 : w ≠ 0 := fun h => hq0 (hsep' q hqR h)
    have hww : ⟪w, w⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hw0
    have hqw : q w = w := hidem q hq η
    have hin : ∀ y, ⟪η, q y⟫_ℂ = ⟪w, q y⟫_ℂ := by
      intro y
      rw [hw, hself q hq, hidem q hq]
    have hηw : ⟪η, w⟫_ℂ = ⟪w, w⟫_ℂ := by
      have := hin η
      rwa [← hw] at this
    have hform : ∀ y, q y = (⟪w, q y⟫_ℂ / ⟪w, w⟫_ℂ) • w := by
      intro y
      by_contra hne
      have h2 := hcon (q y - (⟪w, q y⟫_ℂ / ⟪w, w⟫_ℂ) • w) (sub_ne_zero.mpr hne)
        (by rw [map_sub, map_smul, hidem q hq, hqw])
      apply h2
      rw [inner_sub_right, inner_smul_right, hin, hηw]
      field_simp
      ring
    have key : ∀ c : H →L[ℂ] H, ∃ m : ℂ, ∀ z, (q * c * q) z = m • q z := by
      intro c
      obtain ⟨m, hm⟩ : ∃ m : ℂ, q (c w) = m • w := ⟨_, hform (c w)⟩
      refine ⟨m, fun z => ?_⟩
      obtain ⟨k, hk⟩ : ∃ k : ℂ, q z = k • w := ⟨_, hform z⟩
      simp only [ContinuousLinearMap.mul_apply]
      rw [hk, map_smul, map_smul, hm, smul_smul, smul_smul, mul_comm]
    obtain ⟨a, -, b, -, hnc⟩ := hR.1 q hqR hq hq0
    apply hnc
    obtain ⟨ma, hma⟩ := key a
    obtain ⟨mb, hmb⟩ := key b
    show q * a * q * (q * b * q) = q * b * q * (q * a * q)
    ext z
    rw [ContinuousLinearMap.mul_apply (q * a * q) (q * b * q) z,
      ContinuousLinearMap.mul_apply (q * b * q) (q * a * q) z, hmb z, map_smul, hma (q z),
      hma z, map_smul, hmb (q z), smul_smul, smul_smul, mul_comm]
  have hpr : ∀ x, x ∈ p.range ↔ ⟪η, x⟫_ℂ = 0 := by
    intro x
    simp only [p]
    rw [range_starProjection, mem_orthogonal_singleton_iff_inner_right]
  have hpx : ∀ x, ⟪η, x⟫_ℂ = 0 → p x = x := by
    intro x hx
    exact starProjection_eq_self_iff.mpr (mem_orthogonal_singleton_iff_inner_right.mpr hx)
  have hpη : p η = 0 := starProjection_orthogonalComplement_singleton_eq_zero η
  have hpP : IsStarProjection p := isStarProjection_starProjection
  have hrange : ∀ q : H →L[ℂ] H, IsStarProjection q → ∀ x, x ∈ q.range → q x = x := by
    intro q hq x hx
    obtain ⟨y, rfl⟩ := hx
    exact hidem q hq y
  refine ⟨hpP, ?_, ?_, ?_, ?_⟩
  · intro hpR
    have heR : 1 - p ∈ R := sub_mem (one_mem R) hpR
    have he0 : (1 : H →L[ℂ] H) - p ≠ 0 := by
      intro h0
      have := congrArg (fun f : H →L[ℂ] H => f η) h0
      simp [hpη] at this
      exact hη this
    obtain ⟨x, hx0, hex, hix⟩ := KL _ heR hpP.one_sub he0
    have : ((1 : H →L[ℂ] H) - p) x = 0 := by simp [hpx x hix]
    exact hx0 (hex ▸ this)
  · intro q hqR hq hle
    by_contra hq1
    have heR : 1 - q ∈ R := sub_mem (one_mem R) hqR
    have he0 : (1 : H →L[ℂ] H) - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    obtain ⟨x, hx0, hex, hix⟩ := KL _ heR hq.one_sub he0
    have hxq : q x = x := hrange q hq x (hle ((hpr x).mpr hix))
    have : ((1 : H →L[ℂ] H) - q) x = 0 := by simp [hxq]
    exact hx0 (hex ▸ this)
  · intro q hqR hq hq0
    obtain ⟨x, hx0, hqx, hix⟩ := KL q hqR hq hq0
    exact ⟨x, hx0, (hpr x).mpr hix, ⟨x, hqx⟩⟩
  · intro q hqR hq hq0 hq1 hcomm
    have h1 : p (q η) = 0 := by
      have := congrArg (fun f : H →L[ℂ] H => f η) hcomm.eq
      simp only [ContinuousLinearMap.mul_apply, hpη, map_zero] at this
      exact this
    obtain ⟨c, hform⟩ : ∃ c : ℂ, p (q η) = q η - c • η := by
      have e1 : p (q η) = q η - (ℂ ∙ η).starProjection (q η) :=
        starProjection_orthogonal_val (q η)
      rw [starProjection_singleton] at e1
      exact ⟨_, e1⟩
    have hqη : q η = c • η := by
      rw [h1] at hform
      exact (sub_eq_zero.mp hform.symm)
    have hcc : (c * c - c) • η = 0 := by
      have := hidem q hq η
      rw [hqη, map_smul, hqη, smul_smul] at this
      rw [sub_smul, this, sub_self]
    rcases smul_eq_zero.mp hcc with h | h
    · have : c = 0 ∨ c = 1 := by
        have : c * (c - 1) = 0 := by rw [mul_sub, mul_one]; exact h
        rcases mul_eq_zero.mp this with h' | h'
        · exact Or.inl h'
        · exact Or.inr (sub_eq_zero.mp h')
      rcases this with h0 | h0
      · apply hq0
        apply hsep' q hqR
        rw [hqη, h0, zero_smul]
      · apply hq1
        have : (1 - q) η = 0 := by
          simp [hqη, h0]
        exact (sub_eq_zero.mp (hsep' _ (sub_mem (one_mem R) hqR) this)).symm
    · exact hη h
