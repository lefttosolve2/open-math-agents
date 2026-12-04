import OMAStatements.S_mo_47644
import Mathlib

/-!
Part 1: with hom x y = conj x * y, the composition axiom at (1/2, 2, 2) and (2, 1/2, 2) gives
tensor 1 4 <= 1 and tensor 1 1 <= 4, while a = tensor unit a <= tensor 1 a since unit <= hom 1 1 = 1.
So 4 <= 1 <= 4, hence 4 = 1 by antisymmetry.
Part 2: the order where 0 is the bottom and everything else is incomparable, the tensor with
unit 1 that sends a pair of non-units to 0. rayHom x x = 1, and rayHom x y = 1 forces x = y by the
equality case of Cauchy-Schwarz, which gives the composition axiom.
-/

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_47644.main := by
  constructor
  · rintro ⟨C, hC1, hC2⟩
    have hin : ∀ (r : ℝ) (z : ℂ), ⟪(r : ℂ), z⟫_ℂ = r * z := by
      intro r z
      rw [RCLike.inner_apply', Complex.conj_ofReal]
    have T : ∀ (r s : ℝ) (w : ℂ),
        C.order.le (C.tensor ((r : ℂ) * s) ((s : ℂ) * w)) ((r : ℂ) * w) := by
      intro r s w
      have h := hC2 (r : ℂ) (s : ℂ) w
      simp only [hin] at h
      exact h
    have e0 : ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) = 1 := by norm_num
    have h1 : C.order.le C.unit 1 := by
      have h := hC1 ((1 : ℝ) : ℂ)
      simp only [hin] at h
      rw [e0] at h
      exact h
    have up : ∀ a : ℂ, C.order.le a (C.tensor 1 a) := by
      intro a
      have h := C.mono C.unit 1 a a h1 (C.order.le_refl a)
      rw [C.unit_left] at h
      exact h
    have A := T (1/2) 2 2
    have B := T 2 (1/2) 2
    have e1 : ((1/2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) = 1 := by norm_num
    have e2 : ((2 : ℝ) : ℂ) * 2 = 4 := by norm_num
    have e3 : ((1/2 : ℝ) : ℂ) * 2 = 1 := by norm_num
    have e4 : ((2 : ℝ) : ℂ) * ((1/2 : ℝ) : ℂ) = 1 := by norm_num
    rw [e1, e2, e3] at A
    rw [e4, e3, e2] at B
    have c1 := @le_trans ℂ C.order.toPreorder _ _ _ (up 4) A
    have c2 := @le_trans ℂ C.order.toPreorder _ _ _ (up 1) B
    have := @le_antisymm ℂ C.order _ _ c1 c2
    norm_num at this
  · classical
    refine ⟨⟨{ le := fun a b => a = b ∨ a = 0
               le_refl := fun a => Or.inl rfl
               le_trans := ?_
               le_antisymm := ?_ },
      fun a b => if a = 1 then b else if b = 1 then a else 0, 1, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rintro a b c (rfl | rfl) (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
    · intro a b h h'
      rcases h with h | h
      · exact h
      · rcases h' with h' | h'
        · exact h'.symm
        · exact h.trans h'.symm
    · intro a b c
      by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> by_cases hc : c = 1 <;> simp [ha, hb, hc]
    · intro a
      exact if_pos rfl
    · intro a
      by_cases ha : a = 1 <;> simp [ha]
    · intro a b c d hab hcd
      rcases hab with rfl | rfl <;> rcases hcd with rfl | rfl
      · exact Or.inl rfl
      · refine Or.inr ?_
        simp
      · refine Or.inr ?_
        simp
      · refine Or.inr ?_
        simp
    · intro H _ _ _
      have hnz : ∀ x : Projectivization ℂ H, ‖x.rep‖ ≠ 0 := fun x =>
        norm_ne_zero_iff.mpr x.rep_nonzero
      have hself : ∀ x : Projectivization ℂ H, OMA.S_mo_47644.rayHom x x = 1 := by
        intro x
        have hn : ‖⟪x.rep, x.rep⟫_ℂ‖ = ‖x.rep‖ * ‖x.rep‖ :=
          (norm_inner_eq_norm_iff (𝕜 := ℂ) x.rep_nonzero x.rep_nonzero).mpr
            ⟨1, one_ne_zero, (one_smul ℂ x.rep).symm⟩
        unfold OMA.S_mo_47644.rayHom
        rw [hn, div_self (mul_ne_zero (hnz x) (hnz x)), Complex.ofReal_one]
      have K : ∀ x y : Projectivization ℂ H, OMA.S_mo_47644.rayHom x y = 1 → x = y := by
        intro x y h
        unfold OMA.S_mo_47644.rayHom at h
        have h' : ‖⟪x.rep, y.rep⟫_ℂ‖ / (‖x.rep‖ * ‖y.rep‖) = 1 := by exact_mod_cast h
        rw [div_eq_one_iff_eq (mul_ne_zero (hnz x) (hnz y))] at h'
        obtain ⟨r, hr, hyr⟩ :=
          (norm_inner_eq_norm_iff (𝕜 := ℂ) x.rep_nonzero y.rep_nonzero).mp h'
        rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep y,
          Projectivization.mk_eq_mk_iff']
        exact ⟨r⁻¹, by rw [hyr, smul_smul, inv_mul_cancel₀ hr, one_smul]⟩
      constructor
      · intro x
        exact Or.inl (hself x).symm
      · intro x y z
        by_cases h1 : OMA.S_mo_47644.rayHom x y = 1
        · have := K x y h1
          subst this
          exact Or.inl (if_pos h1)
        · by_cases h2 : OMA.S_mo_47644.rayHom y z = 1
          · have := K y z h2
            subst this
            exact Or.inl ((if_neg h1).trans (if_pos h2))
          · exact Or.inr ((if_neg h1).trans (if_neg h2))
