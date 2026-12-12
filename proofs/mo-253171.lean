import OMAStatements.S_mo_253171

namespace OMA.P_mo_253171

open OMA.S_mo_253171

/-! ### Part 1: Explicit bijective local trivializations for both `S²`-bundle structures -/

private theorem flag_trivializations :
    (∀ s t y1 y2 : Int, onFlag (triv1 s t y1 y2).1 (triv1 s t y1 y2).2) ∧
    (∀ s t : Int, ∀ y : Pt3,
      onFlag ⟨1, s, t⟩ y ↔ (⟨1, s, t⟩, y) = triv1 s t y.x1 y.x2) ∧
    (∀ u v x1 x2 : Int, onFlag (triv2 u v x1 x2).1 (triv2 u v x1 x2).2) ∧
    (∀ u v : Int, ∀ x : Pt3,
      onFlag x ⟨1, u, v⟩ ↔ (x, ⟨1, u, v⟩) = triv2 u v x.x1 x.x2) := by
  refine ⟨fun s t y1 y2 => ?_, fun s t ⟨y0, y1, y2⟩ => ?_,
    fun u v x1 x2 => ?_, fun u v ⟨x0, x1, x2⟩ => ?_⟩
  · unfold onFlag triv1
    dsimp only
    omega
  · unfold onFlag triv1
    dsimp only
    constructor
    · intro h
      have hy0 : y0 = -(s * y1 + t * y2) := by omega
      rw [hy0]
    · intro h
      have hy0 : y0 = -(s * y1 + t * y2) := congrArg (fun p => p.2.x0) h
      omega
  · unfold onFlag triv2
    dsimp only
    have h1 : x1 * u = u * x1 := Int.mul_comm x1 u
    have h2 : x2 * v = v * x2 := Int.mul_comm x2 v
    omega
  · unfold onFlag triv2
    dsimp only
    have h1 : x1 * u = u * x1 := Int.mul_comm x1 u
    have h2 : x2 * v = v * x2 := Int.mul_comm x2 v
    constructor
    · intro h
      have hx0 : x0 = -(u * x1 + v * x2) := by omega
      rw [hx0]
    · intro h
      have hx0 : x0 = -(u * x1 + v * x2) := congrArg (fun p => p.1.x0) h
      omega

/-! ### Part 2: Linear independence of `a = π₁*H` and `b = π₂*H` -/

private theorem h2_generators_indep :
    (cup3 classA classA classA = 0 ∧ cup3 classB classB classB = 0 ∧
     cup3 classA classA classB = 1 ∧ cup3 classA classB classB = 1) ∧
    (∀ p q : Int,
      cup3 ⟨p, q⟩ classA classA = 0 →
      cup3 ⟨p, q⟩ classB classB = 0 →
      p = 0 ∧ q = 0) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun p q ha hb => ?_⟩
  unfold cup3 classA at ha
  unfold cup3 classB at hb
  dsimp only at ha hb
  omega

/-! ### Part 3: No nonzero square-zero class in `H²(F; ℤ)` -/

private theorem no_nonzero_square_zero :
    (∀ u : H2Flag,
      cup3 u u classA = u.q * (2 * u.p + u.q) ∧
      cup3 u u classB = u.p * (u.p + 2 * u.q)) ∧
    (∀ u : H2Flag,
      (cup3 u u classA = 0 ∧ cup3 u u classB = 0) ↔ (u.p = 0 ∧ u.q = 0)) := by
  have hform : ∀ u : H2Flag,
      cup3 u u classA = u.q * (2 * u.p + u.q) ∧
      cup3 u u classB = u.p * (u.p + 2 * u.q) := by
    intro ⟨p, q⟩
    unfold cup3 classA classB
    dsimp only
    constructor
    · rw [Int.mul_add]
      have h1 : q * (2 * p) = 2 * (p * q) := by
        rw [← Int.mul_assoc, Int.mul_comm q 2, Int.mul_assoc, Int.mul_comm q p]
      have h2 : q * p = p * q := Int.mul_comm q p
      simp only [Int.mul_zero, Int.mul_one, Int.zero_add, Int.add_zero]
      rw [h1, h2]
      omega
    · rw [Int.mul_add]
      have h1 : p * (2 * q) = 2 * (p * q) := by
        rw [← Int.mul_assoc, Int.mul_comm p 2, Int.mul_assoc]
      have h2 : q * p = p * q := Int.mul_comm q p
      simp only [Int.mul_zero, Int.mul_one, Int.add_zero]
      rw [h1, h2]
      omega
  refine ⟨hform, fun ⟨p, q⟩ => ?_⟩
  have ⟨ha, hb⟩ := hform ⟨p, q⟩
  dsimp only at ha hb ⊢
  rw [ha, hb]
  constructor
  · rintro ⟨h1, h2⟩
    cases Int.mul_eq_zero.mp h1 with
    | inl hq0 =>
      rw [hq0] at h2
      have hp2 : p * p = 0 := by
        simp only [Int.mul_zero, Int.add_zero] at h2
        exact h2
      cases Int.mul_eq_zero.mp hp2 with
      | inl hp0 => exact ⟨hp0, hq0⟩
      | inr hp0 => exact ⟨hp0, hq0⟩
    | inr hlin =>
      have hq : q = -(2 * p) := by omega
      rw [hq] at h2
      have hsub : p + 2 * -(2 * p) = -(3 * p) := by omega
      rw [hsub, Int.mul_neg] at h2
      have h3p : p * (3 * p) = 0 := by omega
      cases Int.mul_eq_zero.mp h3p with
      | inl hp0 => exact ⟨hp0, by omega⟩
      | inr h3p0 =>
        have hp0 : p = 0 := by omega
        exact ⟨hp0, by omega⟩
  · rintro ⟨hp0, hq0⟩
    rw [hp0, hq0]
    exact ⟨rfl, rfl⟩

end OMA.P_mo_253171

open OMA.S_mo_253171 OMA.P_mo_253171 in
theorem OMA.solution : type_of% @OMA.S_mo_253171.main :=
  ⟨flag_trivializations,
   h2_generators_indep,
   no_nonzero_square_zero⟩
