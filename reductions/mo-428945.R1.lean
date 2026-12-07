import OMAStatements.S_mo_428945

namespace OMA.R_mo_428945_R1

open OMA.S_mo_428945

/-- A finite inversive-coordinate certificate for each requested degree. The
positive coordinate b is the bend. Taking b = 1 imposes unit radii. The pair
tests are bilinear, so a proposed graph can be checked without distances. -/
def H1 : Prop := by
  classical
  exact ∀ k : ℕ, (k = 11 ∨ (6 ≤ k ∧ k ≤ 8)) →
    ∃ (n : ℕ) (x : Fin n → Space) (b w : Fin n → ℝ), 0 < n ∧
      (∀ i, 0 < b i) ∧ (k ≠ 11 → ∀ i, b i = 1) ∧
      (∀ i, b i * w i = ‖x i‖ ^ 2 - 1) ∧
      (∀ i j, i ≠ j → 2 ≤ b i * w j + b j * w i - 2 * (inner ℝ (x i) (x j))) ∧
      ∀ i, (Finset.univ.filter (fun j => i ≠ j ∧
        b i * w j + b j * w i - 2 * (inner ℝ (x i) (x j)) = 2)).card = k

/-- The signed separation of two Euclidean balls recovered from their
inversive coordinates; both non-overlap and exact tangency use this identity. -/
def H2 : Prop :=
  ∀ (x y : Space) (b d w v : ℝ), 0 < b → 0 < d →
    b * w = ‖x‖ ^ 2 - 1 → d * v = ‖y‖ ^ 2 - 1 →
    b * d * (dist (b⁻¹ • x) (d⁻¹ • y) ^ 2 - (b⁻¹ + d⁻¹) ^ 2) =
      b * v + d * w - 2 * (inner ℝ x y) - 2

theorem main : H1 → H2 → type_of% @OMA.S_mo_428945.main := by
  classical
  intro cert identity
  have realize (k : ℕ) (hk : k = 11 ∨ (6 ≤ k ∧ k ≤ 8)) :
      ∃ (n : ℕ) (c : Fin n → Space) (r : Fin n → ℝ), 0 < n ∧
        RegularPacking c r k ∧ (k ≠ 11 → ∀ i, r i = 1) := by
    obtain ⟨n,x,b,w,hn,hb,hunit,hself,hsep,hdeg⟩ := cert k hk
    let c := fun i => (b i)⁻¹ • x i
    let r := fun i => (b i)⁻¹
    have hr (i : Fin n) : 0 < r i := inv_pos.mpr (hb i)
    have eqn (i j : Fin n) :
        (b i * b j) * (dist (c i) (c j) ^ 2 - (r i + r j) ^ 2) =
          b i * w j + b j * w i - 2 * (inner ℝ (x i) (x j)) - 2 :=
      identity _ _ _ _ _ _ (hb i) (hb j) (hself i) (hself j)
    refine ⟨n,c,r,hn,⟨hr,?_,?_⟩,?_⟩
    · intro i j hij
      have hprod : 0 ≤ (b i * b j) * (dist (c i) (c j) ^ 2 - (r i + r j) ^ 2) := by
        rw [eqn]
        exact sub_nonneg.mpr (hsep i j hij)
      exact (sq_le_sq₀ (add_pos (hr i) (hr j)).le dist_nonneg).mp
        (sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod (mul_pos (hb i) (hb j))))
    · intro i
      rw [← hdeg i]
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro j _
      refine and_congr_right fun _ => ?_
      constructor
      · intro h
        have e := eqn i j
        rw [h, sub_self, mul_zero] at e
        linarith
      · intro h
        have e := eqn i j
        rw [h, sub_self] at e
        have sqeq := (mul_eq_zero.mp e).resolve_left (mul_pos (hb i) (hb j)).ne'
        have hab := (sq_eq_sq_iff_abs_eq_abs _ _).mp (sub_eq_zero.mp sqeq)
        rwa [abs_of_nonneg dist_nonneg, abs_of_pos (add_pos (hr i) (hr j))] at hab
    · intro h i
      simp [r, hunit h i]
  constructor
  · obtain ⟨n,c,r,h,p,_⟩ := realize 11 (Or.inl rfl)
    exact ⟨n,c,r,h,p⟩
  · intro k h6 h8
    obtain ⟨n,c,r,h,p,u⟩ := realize k (Or.inr ⟨h6,h8⟩)
    have hru : r = fun _ => 1 := funext (u (by omega))
    exact ⟨n,c,h,hru ▸ p⟩

end OMA.R_mo_428945_R1
