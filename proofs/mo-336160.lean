import OMAStatements.S_mo_336160
import Mathlib

/-!
Everything is elementary arithmetic in the rationals. The charts and gluing maps are checked
by direct computation; a nonzero point of the cone has nonzero first or last coordinate;
two vectors cannot span the rational 3-space because a 3 x 3 determinant of three
combinations of two vectors vanishes identically; the last part is linear arithmetic.
-/

theorem OMA.solution : type_of% @OMA.S_mo_336160.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro u s
    show u * (u * s * s) = (u * s) * (u * s)
    ring
  · intro r w
    show r * r * w * w = (r * w) * (r * w)
    ring
  · intro u s hs
    have h : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
    have e1 : s⁻¹ * s⁻¹ * (u * s * s) = u := by
      linear_combination (u * s⁻¹ * s + u) * h
    have e2 : s⁻¹ * (u * s * s) = u * s := by
      linear_combination (u * s) * h
    constructor
    · show (s⁻¹ * s⁻¹ * (u * s * s), (s⁻¹)⁻¹) = (u, s)
      rw [e1, inv_inv]
    · show (s⁻¹ * s⁻¹ * (u * s * s), s⁻¹ * (u * s * s), u * s * s) = (u, u * s, u * s * s)
      rw [e1, e2]
  · intro r w hr
    have h : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
    have e3 : r * r * w * r⁻¹ * r⁻¹ = w := by
      linear_combination (w * r * r⁻¹ + w) * h
    have e4 : r * r * w * r⁻¹ = r * w := by
      linear_combination (r * w) * h
    constructor
    · show ((r⁻¹)⁻¹, r * r * w * r⁻¹ * r⁻¹) = (r, w)
      rw [inv_inv, e3]
    · show (r * r * w, r * r * w * r⁻¹, r * r * w * r⁻¹ * r⁻¹) = (r * r * w, r * w, w)
      have e5 : r * w * r⁻¹ = w := by
        linear_combination w * h
      rw [e4, e5]
  · intro p hp hne
    obtain ⟨x, y, z⟩ := p
    change x * z = y * y at hp
    by_cases hx : x = 0
    · have hy : y = 0 := mul_self_eq_zero.mp (by rw [← hp, hx, zero_mul])
      have hz : z ≠ 0 := by
        intro hz0
        apply hne
        rw [hx, hy, hz0]
      refine Or.inr ⟨hz, fun r w => ?_⟩
      show (r * r * w, r * w, w) = (x, y, z) ↔ r = y / z ∧ w = z
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨-, h2, h3⟩
        refine ⟨?_, h3⟩
        rw [eq_div_iff hz, ← h3]
        exact h2
      · rintro ⟨hr, hw⟩
        rw [hr, hw, hy, hx]
        simp
    · refine Or.inl ⟨hx, fun u s => ?_⟩
      show (u, u * s, u * s * s) = (x, y, z) ↔ u = x ∧ s = y / x
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, -⟩
        refine ⟨h1, ?_⟩
        rw [eq_div_iff hx, ← h2, h1]
        exact mul_comm s x
      · rintro ⟨hu, hs⟩
        have e : x * (y / x) = y := by
          rw [mul_comm, div_mul_eq_mul_div, mul_div_assoc, div_self hx, mul_one]
        rw [hu, hs]
        refine ⟨rfl, e, ?_⟩
        rw [e, mul_div_assoc', ← hp, mul_comm, mul_div_assoc, div_self hx, mul_one]
  · intro u s
    show (u, u * s, u * s * s) = (0, 0, 0) ↔ u = 0
    simp only [Prod.mk.injEq]
    constructor
    · exact fun h => h.1
    · intro h
      rw [h]
      simp
  · intro r w
    show (r * r * w, r * w, w) = (0, 0, 0) ↔ w = 0
    simp only [Prod.mk.injEq]
    constructor
    · exact fun h => h.2.2
    · intro h
      rw [h]
      simp
  · simp [OMA.S_mo_336160.chart0]
  · simp [OMA.S_mo_336160.chart0]
  · intro t ht u s h
    change (u, u * s, u * s * s) = (t, 0, 0) at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, -⟩ := h
    subst h1
    exact ⟨rfl, (mul_eq_zero.mp h2).resolve_left ht⟩
  · intro v
    simp [OMA.S_mo_336160.isTangent, OMA.S_mo_336160.coneGrad]
  · intro v1 v2
    by_contra hcon
    push Not at hcon
    obtain ⟨a1, b1, h1⟩ := hcon (1, 0, 0)
    obtain ⟨a2, b2, h2⟩ := hcon (0, 1, 0)
    obtain ⟨a3, b3, h3⟩ := hcon (0, 0, 1)
    simp only [Prod.mk.injEq] at h1 h2 h3
    obtain ⟨g11, g12, g13⟩ := h1
    obtain ⟨g21, g22, g23⟩ := h2
    obtain ⟨g31, g32, g33⟩ := h3
    have key :
        (a1 * v1.1 + b1 * v2.1) *
            ((a2 * v1.2.1 + b2 * v2.2.1) * (a3 * v1.2.2 + b3 * v2.2.2) -
              (a2 * v1.2.2 + b2 * v2.2.2) * (a3 * v1.2.1 + b3 * v2.2.1)) -
          (a1 * v1.2.1 + b1 * v2.2.1) *
            ((a2 * v1.1 + b2 * v2.1) * (a3 * v1.2.2 + b3 * v2.2.2) -
              (a2 * v1.2.2 + b2 * v2.2.2) * (a3 * v1.1 + b3 * v2.1)) +
          (a1 * v1.2.2 + b1 * v2.2.2) *
            ((a2 * v1.1 + b2 * v2.1) * (a3 * v1.2.1 + b3 * v2.2.1) -
              (a2 * v1.2.1 + b2 * v2.2.1) * (a3 * v1.1 + b3 * v2.1)) = 0 := by
      ring
    rw [g11, g12, g13, g21, g22, g23, g31, g32, g33] at key
    norm_num at key
  · intro p hp hne
    obtain ⟨x, y, z⟩ := p
    change x * z = y * y at hp
    by_cases hx : x = 0
    · by_cases hz : z = 0
      · exfalso
        apply hne
        have hy : y = 0 := mul_self_eq_zero.mp (by rw [← hp, hx, zero_mul])
        rw [hx, hy, hz]
      · refine ⟨(1, 0, 0), ?_⟩
        show ¬ (z * 1 + -(2 * y) * 0 + x * 0 = 0)
        intro h
        apply hz
        linear_combination h
    · refine ⟨(0, 0, 1), ?_⟩
      show ¬ (z * 0 + -(2 * y) * 0 + x * 1 = 0)
      intro h
      apply hx
      linear_combination h
  · intro dX r df dimW edimW dimY edimY h1 h2 h3 h4
    omega
