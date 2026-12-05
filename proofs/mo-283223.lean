import OMAStatements.S_mo_283223
import Mathlib

/-!
The Koszul identity is a direct computation. The Ricci form of diag(a,b) is
-u2 v2 - (a/b) u1 v1, so p t = (1+2t, 1+2t) and q t = (1+t, 2+2t) are Ricci flows
(their metrics are affine in t). At time 0 they are ordered, at time 1 the
first coefficients are 3 > 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_283223.main := by
  have hric : ∀ (a b : ℝ) (u v : ℝ × ℝ),
      OMA.S_mo_283223.ric a b u v = -(u.2 * v.2) - (a / b) * (u.1 * v.1) := by
    intro a b u v
    simp only [OMA.S_mo_283223.ric, OMA.S_mo_283223.curv, OMA.S_mo_283223.conn,
      OMA.S_mo_283223.bracket, Prod.fst_sub, Prod.snd_sub]
    ring
  refine ⟨?_, fun t => (1 + 2 * t, 1 + 2 * t), fun t => (1 + t, 2 + 2 * t), ?_, ?_, ?_, ?_⟩
  · intro a b _ hb u v w
    simp only [OMA.S_mo_283223.metric, OMA.S_mo_283223.conn, OMA.S_mo_283223.bracket]
    linear_combination (-2 * u.1 * v.1 * w.2 * a) * (mul_inv_cancel₀ hb.ne')
  · intro t ht
    obtain ⟨ht0, _⟩ := ht
    have hpos : (0 : ℝ) < 1 + 2 * t := by linarith
    refine ⟨hpos, hpos, fun u v => ?_⟩
    show HasDerivAt (fun s : ℝ => (1 + 2 * s) * u.1 * v.1 + (1 + 2 * s) * u.2 * v.2)
      (-2 * OMA.S_mo_283223.ric (1 + 2 * t) (1 + 2 * t) u v) t
    rw [hric]
    have h := ((hasDerivAt_id' t).const_mul (2 * u.1 * v.1 + 2 * u.2 * v.2)).const_add
      (u.1 * v.1 + u.2 * v.2)
    have hf : (fun s : ℝ => (1 + 2 * s) * u.1 * v.1 + (1 + 2 * s) * u.2 * v.2) =
        fun x => u.1 * v.1 + u.2 * v.2 + (2 * u.1 * v.1 + 2 * u.2 * v.2) * x := by
      funext s
      ring
    rw [hf]
    exact h.congr_deriv (by rw [div_self hpos.ne']; ring)
  · intro t ht
    obtain ⟨ht0, _⟩ := ht
    have hpos : (0 : ℝ) < 1 + t := by linarith
    have hpos2 : (0 : ℝ) < 2 + 2 * t := by linarith
    refine ⟨hpos, hpos2, fun u v => ?_⟩
    show HasDerivAt (fun s : ℝ => (1 + s) * u.1 * v.1 + (2 + 2 * s) * u.2 * v.2)
      (-2 * OMA.S_mo_283223.ric (1 + t) (2 + 2 * t) u v) t
    rw [hric]
    have h := ((hasDerivAt_id' t).const_mul (u.1 * v.1 + 2 * u.2 * v.2)).const_add
      (u.1 * v.1 + 2 * u.2 * v.2)
    have hf : (fun s : ℝ => (1 + s) * u.1 * v.1 + (2 + 2 * s) * u.2 * v.2) =
        fun x => u.1 * v.1 + 2 * u.2 * v.2 + (u.1 * v.1 + 2 * u.2 * v.2) * x := by
      funext s
      ring
    have hd : (1 + t) / (2 + 2 * t) = 1 / 2 := by
      rw [div_eq_div_iff hpos2.ne' two_ne_zero]
      ring
    rw [hf]
    exact h.congr_deriv (by rw [hd]; ring)
  · intro u
    show (1 + 2 * 0 : ℝ) * u.1 * u.1 + (1 + 2 * 0) * u.2 * u.2 ≤
      (1 + 0) * u.1 * u.1 + (2 + 2 * 0) * u.2 * u.2
    nlinarith [mul_self_nonneg u.2]
  · intro h
    have h1 : (1 + 2 * 1 : ℝ) * 1 * 1 + (1 + 2 * 1) * 0 * 0 ≤
        (1 + 1) * 1 * 1 + (2 + 2 * 1) * 0 * 0 := h (1, 0)
    norm_num at h1
