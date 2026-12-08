import OMAStatements.S_mo_368793

open OMA.S_mo_368793

namespace OMA.P_mo_368793
open Filter Topology

lemma axis_deriv_zero (f : P → ℂ) (L : P →L[ℂ] ℂ) (hL : HasFDerivAt f L 0)
    (hev : ∀ᶠ p in 𝓝 (0 : P), crossing p ↔ f p = 0) (w : P) (hw : w = (1, 0) ∨ w = (0, 1)) :
    L w = 0 := by
  have hc : Continuous (fun t : ℂ => t • w) := continuous_id.smul continuous_const
  have ht : Tendsto (fun t : ℂ => t • w) (𝓝 0) (𝓝 (0 : P)) := by
    have := hc.tendsto 0
    simpa using this
  have h1 : ∀ᶠ t in 𝓝 (0 : ℂ), f (t • w) = 0 := by
    filter_upwards [ht.eventually hev] with t ht
    apply ht.mp
    rcases hw with rfl | rfl <;> simp [crossing]
  have hd : HasDerivAt (fun t : ℂ => t • w) w 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const w
  have hd2 : HasDerivAt (fun t : ℂ => f (t • w)) (L w) 0 := by
    have hL' : HasFDerivAt f L ((fun t : ℂ => t • w) 0) := by simpa using hL
    exact hL'.comp_hasDerivAt (0 : ℂ) hd
  have hd3 : HasDerivAt (fun t : ℂ => f (t • w)) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq h1
  exact hd2.unique hd3

end OMA.P_mo_368793

theorem OMA.solution : type_of% @OMA.S_mo_368793.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p u v hp
    simp only [crossing, mul_eq_zero, not_or] at hp
    obtain ⟨h1, h2⟩ := hp
    simp only [omega]
    field_simp
  · intro u v
    exact analyticAt_const
  · intro p u
    simp [omega, mul_comm]
  · intro p u h
    have a := h (1, 0)
    have b := h (0, 1)
    simp [omega] at a b
    exact Prod.ext b a
  · rintro (h | ⟨f, L, _, hL, hne, hev⟩)
    · have := h.self_of_nhds
      exact this (by simp [crossing])
    · apply hne
      have e1 := OMA.P_mo_368793.axis_deriv_zero f L hL hev (1, 0) (Or.inl rfl)
      have e2 := OMA.P_mo_368793.axis_deriv_zero f L hL hev (0, 1) (Or.inr rfl)
      ext z
      · simpa using e1
      · simpa using e2
