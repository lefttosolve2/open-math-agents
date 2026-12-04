import OMAStatements.S_mo_485479
import Mathlib

/-!
For an edge with e := p u - p v ≠ 0 and d := δp u - δp v, the vectors e and J e form an orthogonal
basis and d = α • e + β • J e with β = cross e d / normSq e = rot p δp v u. Conversely such a
decomposition gives rot = ω on every edge. Since rot is symmetric in the two endpoints, equal rates
at each vertex propagate along walks, so by connectivity rot is the same number on every edge.
-/

theorem OMA.solution : type_of% @OMA.S_mo_485479.main := by
  intro V _ _ G _ p δp hconn hex hp
  have hN : ∀ v u, G.Adj v u → OMA.S_mo_485479.normSq (p u - p v) ≠ 0 := by
    intro v u h hz
    apply hp v u h
    unfold OMA.S_mo_485479.normSq at hz
    have ha : (p u - p v).1 ^ 2 = 0 := by
      linarith [sq_nonneg (p u - p v).1, sq_nonneg (p u - p v).2]
    have hb : (p u - p v).2 ^ 2 = 0 := by
      linarith [sq_nonneg (p u - p v).1, sq_nonneg (p u - p v).2]
    have he : p u - p v = 0 :=
      Prod.ext ((pow_eq_zero_iff two_ne_zero).mp ha) ((pow_eq_zero_iff two_ne_zero).mp hb)
    exact (sub_eq_zero.mp he).symm
  constructor
  · intro hloc
    obtain ⟨v0, u0, h0⟩ := hex
    have hsym : ∀ v u, OMA.S_mo_485479.rot p δp u v = OMA.S_mo_485479.rot p δp v u := by
      intro v u
      have h1 : OMA.S_mo_485479.cross (p v - p u) (δp v - δp u) =
          OMA.S_mo_485479.cross (p u - p v) (δp u - δp v) := by
        unfold OMA.S_mo_485479.cross
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      have h2 : OMA.S_mo_485479.normSq (p v - p u) = OMA.S_mo_485479.normSq (p u - p v) := by
        unfold OMA.S_mo_485479.normSq
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      unfold OMA.S_mo_485479.rot
      rw [h1, h2]
    have step : ∀ a b, G.Adj a b →
        (∀ u, G.Adj a u → OMA.S_mo_485479.rot p δp a u = OMA.S_mo_485479.rot p δp v0 u0) →
        (∀ u, G.Adj b u → OMA.S_mo_485479.rot p δp b u = OMA.S_mo_485479.rot p δp v0 u0) := by
      intro a b hab ha u hu
      rw [hloc b u a hu hab.symm, hsym a b, ha b hab]
    have walk : ∀ a b (q : G.Walk a b),
        (∀ u, G.Adj a u → OMA.S_mo_485479.rot p δp a u = OMA.S_mo_485479.rot p δp v0 u0) →
        (∀ u, G.Adj b u → OMA.S_mo_485479.rot p δp b u = OMA.S_mo_485479.rot p δp v0 u0) := by
      intro a b q
      induction q with
      | nil => exact id
      | cons h _ ih => exact fun ha => ih (step _ _ h ha)
    have hconst : ∀ v u, G.Adj v u →
        OMA.S_mo_485479.rot p δp v u = OMA.S_mo_485479.rot p δp v0 u0 := by
      intro v u h
      obtain ⟨q⟩ := hconn.preconnected v0 v
      exact walk v0 v q (fun u hu => hloc v0 u u0 hu h0) u h
    have hdecomp : ∀ e d : ℝ × ℝ, OMA.S_mo_485479.normSq e ≠ 0 →
        d = ((e.1 * d.1 + e.2 * d.2) / OMA.S_mo_485479.normSq e) • e +
          (OMA.S_mo_485479.cross e d / OMA.S_mo_485479.normSq e) • OMA.S_mo_485479.J e := by
      intro e d hNe
      unfold OMA.S_mo_485479.normSq at hNe
      unfold OMA.S_mo_485479.cross OMA.S_mo_485479.normSq OMA.S_mo_485479.J
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linear_combination (-d.1) * (mul_inv_cancel₀ hNe)
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linear_combination (-d.2) * (mul_inv_cancel₀ hNe)
    refine ⟨OMA.S_mo_485479.rot p δp v0 u0, fun v u => ((p u - p v).1 * (δp u - δp v).1 +
      (p u - p v).2 * (δp u - δp v).2) / OMA.S_mo_485479.normSq (p u - p v), fun v u h => ?_⟩
    rw [← hconst v u h]
    exact hdecomp _ _ (hN v u h)
  · rintro ⟨ω, α, hα⟩
    have hrot : ∀ v u, G.Adj v u → OMA.S_mo_485479.rot p δp v u = ω := by
      intro v u h
      have hNe := hN v u h
      unfold OMA.S_mo_485479.rot
      rw [hα v u h, div_eq_iff hNe]
      unfold OMA.S_mo_485479.cross OMA.S_mo_485479.normSq OMA.S_mo_485479.J
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    intro v u w hu hw
    rw [hrot v u hu, hrot v w hw]
