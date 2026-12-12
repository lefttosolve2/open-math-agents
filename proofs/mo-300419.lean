import OMAStatements.S_mo_300419
import Mathlib
open OMA.S_mo_300419 Polynomial

/-- Direct linear algebra for the cotangent sequence, derivative of u·X^e evaluated at 0, and
integer casts into ZMod n for the tame residues. -/
theorem OMA.solution : type_of% @OMA.S_mo_300419.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K V_W V_Z _ _ _ gStar c
    refine ⟨fun x => by simp [cotangentBeta, cotangentAlpha], fun v => ⟨((0, v), 0), by
      simp [cotangentBeta]⟩, ?_⟩
    constructor
    · intro h hc
      subst hc
      have := h.1 (a₁ := (1, 0)) (a₂ := (0, 0)) (by simp [cotangentAlpha])
      simp at this
    · intro hc
      refine ⟨fun x y hxy => ?_, fun v => ⟨((0, v), 0), by simp [cotangentBeta]⟩, fun y => ?_⟩
      · obtain ⟨x1, x2⟩ := x
        obtain ⟨y1, y2⟩ := y
        simp only [cotangentAlpha, Prod.mk.injEq, neg_inj] at hxy
        obtain ⟨⟨h1, -⟩, h2⟩ := hxy
        refine Prod.ext ?_ h2
        exact mul_left_cancel₀ hc h1
      · obtain ⟨⟨a, v⟩, w⟩ := y
        simp only [cotangentBeta, cotangentAlpha]
        constructor
        · intro h
          refine ⟨(a / c, -w), ?_⟩
          simp only [Prod.mk.injEq, neg_neg, map_neg, and_true]
          refine ⟨by field_simp, neg_eq_of_add_eq_zero_left h⟩
        · rintro ⟨⟨x1, x2⟩, hx⟩
          simp only [Prod.mk.injEq] at hx
          obtain ⟨⟨-, rfl⟩, rfl⟩ := hx
          simp
  · intro K _ u hu
    have hd : ∀ e : ℕ, conormalDerivCoeff u e =
        (derivative u).eval 0 * 0 ^ e + u.eval 0 * ((e : K) * 0 ^ (e - 1)) := by
      intro e
      simp [conormalDerivCoeff, derivative_mul, derivative_X_pow, eval_mul, eval_pow]
    refine ⟨by rw [hd]; simp, fun e he => ?_, fun e he => ?_⟩
    · rw [hd]
      simp [zero_pow (by omega : e ≠ 0), zero_pow (by omega : e - 1 ≠ 0)]
    · constructor
      · intro h
        by_contra hne
        apply h; rw [hd]
        simp [zero_pow (by omega : e ≠ 0), zero_pow (by omega : e - 1 ≠ 0)]
      · rintro rfl; rw [hd]; simpa using hu
  · intro K _ u e he
    constructor
    · obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
      simp only [logDerivNumer, derivative_mul, derivative_X_pow]
      simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      simp only [map_add, map_natCast, C_1]
      ring
    · intro hu
      simp [logResidueAtZero, logDerivNumer]
      field_simp
  · intro n e m; simp [tameResidueMod]
  · intro n m; simp [tameResidueMod]
  · intro n e he
    simp only [tameResidueMod]
    rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]
  · intro n hn h
    simp only [tameResidueMod] at h
    rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    norm_num at h
    have := Int.le_of_dvd one_pos h
    omega
