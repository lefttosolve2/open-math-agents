import OMAStatements.S_mo_462984
import Mathlib

/-!
Part 1: the value of the section transport at `θ t p` is `P t p (σ p)` (generalize the cast
and its index, then substitute). The group law is checked at the points `θ (s + t) p`,
which cover `M`. Parts 2-4: product and chain rules for `HasDerivAt`, evaluated with
`P 0 = Q 0 = R 0 = 1` and `P_inv t * P t = 1`, and uniqueness of derivatives.
-/

open OMA.S_mo_462984 in
theorem OMA.solution : type_of% @OMA.S_mo_462984.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M E _ _ θ hθ0 hθadd hθinv P hP0 hPadd
    have h_i : ∀ t p (σ : ∀ p, E p), sectionTransport θ hθinv P t σ (θ t p) = P t p (σ p) := by
      intro t p σ
      have ha : θ (-t) (θ t p) = p := by rw [← hθadd, neg_add_cancel, hθ0]
      dsimp only [sectionTransport, LinearMap.coe_mk, AddHom.coe_mk]
      generalize hθinv t (θ t p) = h
      revert h
      rw [ha]
      intro h
      rfl
    have h_ii : ∀ s t, (sectionTransport θ hθinv P s).comp (sectionTransport θ hθinv P t) =
        sectionTransport θ hθinv P (s + t) := by
      intro s t
      apply LinearMap.ext
      intro σ
      funext q
      rw [← hθinv (s + t) q]
      generalize θ (-(s + t)) q = p
      rw [h_i (s + t) p σ, hPadd s t p (σ p)]
      generalize hθadd s t p = h
      revert h
      generalize θ (s + t) p = y
      intro h
      subst h
      show _ = P s (θ t p) (P t p (σ p))
      rw [LinearMap.comp_apply, h_i s (θ t p), h_i t p]
    have h_iii : sectionTransport θ hθinv P 0 = LinearMap.id := by
      apply LinearMap.ext
      intro σ
      funext q
      rw [← hθinv 0 q]
      generalize θ (-0) q = p
      rw [h_i 0 p σ, hP0 p (σ p), LinearMap.id_apply]
      generalize hθ0 p = h
      revert h
      generalize θ 0 p = y
      intro h
      subst h
      rfl
    refine ⟨h_i, h_ii, h_iii, fun t => ⟨?_, ?_⟩, fun t p σ => rfl⟩
    · rw [h_ii, neg_add_cancel, h_iii]
    · rw [h_ii, add_neg_cancel, h_iii]
  · intro 𝔸 _ _ P P_inv nablaX dP0 hP0 hPi0 hinv hdPi hdP
    have h1 : HasDerivAt (fun t => P_inv t * P t) (nablaX * P 0 + P_inv 0 * dP0) 0 :=
      hdPi.fun_mul hdP
    have h2 : HasDerivAt (fun t => P_inv t * P t) 0 0 := by
      have hf : (fun t => P_inv t * P t) = fun _ => (1 : 𝔸) := funext hinv
      rw [hf]
      exact hasDerivAt_const _ _
    have h3 := h1.unique h2
    rw [hP0, hPi0, mul_one, one_mul] at h3
    calc dP0 = (nablaX + dP0) - nablaX := by abel
      _ = -nablaX := by rw [h3, zero_sub]
  · intro 𝔸 _ _ P P_inv Q Q_inv nablaX nablaY hP0 hPi0 hQ0 hQi0 hinvP hdPi hdP hdQi hdQ
    refine ⟨fun t => P_inv t * nablaY * P t + -nablaY, fun t => ?_, ?_⟩
    · have hd := ((hdQi.const_mul (P_inv t)).mul_const (P t)).fun_mul hdQ
      refine hd.congr_deriv ?_
      rw [hQ0, hQi0, mul_one, mul_one, hinvP, one_mul]
    · have hd := ((hdPi.mul_const nablaY).fun_mul hdP).fun_add
        (hasDerivAt_const _ _ : HasDerivAt (fun _ : ℝ => -nablaY) 0 0)
      refine hd.congr_deriv ?_
      rw [hP0, hPi0]
      noncomm_ring
  · intro 𝔸 _ _ P P_inv Q Q_inv R nablaX nablaY nablaXY hP0 hPi0 hQ0 hQi0 hR0 hinvP hdPi hdP
      hdQi hdQ hdR
    refine ⟨fun t => -(t • nablaXY) + (P_inv t * nablaY * P t + -nablaY), fun t => ?_, ?_⟩
    · have hc := ((hdQi.const_mul (P_inv t)).mul_const (P t)).fun_mul hdQ
      have hR' : HasDerivAt R (-nablaXY) (t * 0) := by
        rw [mul_zero]
        exact hdR
      have hlin : HasDerivAt (fun s : ℝ => t * s) (t * 1) 0 := (hasDerivAt_id' (x := (0 : ℝ))).const_mul t
      have hRt : HasDerivAt (fun s => R (t * s)) ((t * 1) • -nablaXY) 0 := hR'.scomp 0 hlin
      have hd := hRt.fun_mul hc
      refine hd.congr_deriv ?_
      simp only [hQi0, hQ0, mul_one, hinvP, mul_zero, hR0, one_mul, smul_neg]
    · have hds := ((hdPi.mul_const nablaY).fun_mul hdP).fun_add
        (hasDerivAt_const _ _ : HasDerivAt (fun _ : ℝ => -nablaY) 0 0)
      have hd := (((hasDerivAt_id' (x := (0 : ℝ))).smul_const nablaXY).neg).fun_add hds
      refine hd.congr_deriv ?_
      rw [hP0, hPi0, one_smul]
      noncomm_ring
