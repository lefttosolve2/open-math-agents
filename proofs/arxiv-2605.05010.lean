import OMAStatements.S_arxiv_2605_05010

namespace OMA.P_arxiv_2605_05010

open OMA.S_arxiv_2605_05010

theorem solution :
    firstIntegral (fun x y ↦ (x ^ 2 + y ^ 2) / (1 + 2 * x * y))
      (fun x y ↦ -y + x ^ 3 - x * y ^ 2) (fun x y ↦ x + x ^ 2 * y - y ^ 3)
      (fun x y ↦ 1 + 2 * x * y ≠ 0) ∧
    firstIntegral (fun x y ↦ (x ^ 2 + y ^ 2) ^ 2 / (1 + 4 * x * y))
      (fun x y ↦ -y + x ^ 3 - 3 * x * y ^ 2) (fun x y ↦ x + 3 * x ^ 2 * y - y ^ 3)
      (fun x y ↦ 1 + 4 * x * y ≠ 0) ∧
    firstIntegral (fun x y ↦ (x ^ 2 + y ^ 2 - 4 * x ^ 4 + 4 * x ^ 6) / (-1 + 3 * x ^ 2) ^ 3)
      (fun x y ↦ -y + 3 * x ^ 2 * y) (fun x y ↦ x - 2 * x ^ 3 + 9 * x * y ^ 2)
      (fun x _ ↦ -1 + 3 * x ^ 2 ≠ 0) ∧
    firstIntegral (fun x y ↦ (x ^ 2 + y ^ 2 + 4 * x ^ 4 + 4 * x ^ 6) / (1 + 3 * x ^ 2) ^ 3)
      (fun x y ↦ -y - 3 * x ^ 2 * y) (fun x y ↦ x + 2 * x ^ 3 - 9 * x * y ^ 2)
      (fun _ _ ↦ True) ∧
    ∀ (A B C D ω : ℝ), 0 < D → 0 < ω →
      firstIntegral (fun x y ↦ 4 * (D * x + A * y) ^ 2 + 8 * D * (C * x - B * y) + y ^ 2 * ω ^ 2)
        (fun x y ↦ -A * x - (4 * A ^ 2 + ω ^ 2) / (4 * D) * y + B)
        (fun x y ↦ D * x + A * y + C) (fun _ _ ↦ True) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y t hdom hx hy
    have hnum := (hx.pow 2).add (hy.pow 2)
    have hden := (hasDerivAt_const t (1 : ℝ)).add ((hx.const_mul 2).mul hy)
    refine (hnum.div hden hdom).congr_deriv ?_
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
    rw [div_eq_zero_iff]
    left
    simp only [Nat.reduceSub, Nat.cast_ofNat]
    ring
  · intro x y t hdom hx hy
    have hnum := ((hx.pow 2).add (hy.pow 2)).pow 2
    have hden := (hasDerivAt_const t (1 : ℝ)).add ((hx.const_mul 4).mul hy)
    refine (hnum.div hden hdom).congr_deriv ?_
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
    rw [div_eq_zero_iff]
    left
    simp only [Nat.reduceSub, Nat.cast_ofNat]
    ring
  · intro x y t hdom hx hy
    have hnum := (((hx.pow 2).add (hy.pow 2)).sub ((hx.pow 4).const_mul 4)).add
      ((hx.pow 6).const_mul 4)
    have hden := ((hasDerivAt_const t (-1 : ℝ)).add ((hx.pow 2).const_mul 3)).pow 3
    have hden0 : (-1 + 3 * x t ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 hdom
    refine (hnum.div hden hden0).congr_deriv ?_
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
    rw [div_eq_zero_iff]
    left
    simp only [Nat.reduceSub, Nat.cast_ofNat]
    ring
  · intro x y t _ hx hy
    have hnum := (((hx.pow 2).add (hy.pow 2)).add ((hx.pow 4).const_mul 4)).add
      ((hx.pow 6).const_mul 4)
    have hden := ((hasDerivAt_const t (1 : ℝ)).add ((hx.pow 2).const_mul 3)).pow 3
    have hden0 : (1 + 3 * x t ^ 2) ^ 3 ≠ 0 := by positivity
    refine (hnum.div hden hden0).congr_deriv ?_
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
    rw [div_eq_zero_iff]
    left
    simp only [Nat.reduceSub, Nat.cast_ofNat]
    ring
  · intro A B C D ω hD _ x y t _ hx hy
    have h1 := (((hx.const_mul D).add (hy.const_mul A)).pow 2).const_mul 4
    have h2 := ((hx.const_mul C).sub (hy.const_mul B)).const_mul (8 * D)
    have h3 := (hy.pow 2).mul_const (ω ^ 2)
    have hD0 : D ≠ 0 := hD.ne'
    refine ((h1.add h2).add h3).congr_deriv ?_
    dsimp only [Pi.add_apply, Pi.sub_apply]
    field_simp [hD0]
    ring

end OMA.P_arxiv_2605_05010

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_05010.main := OMA.P_arxiv_2605_05010.solution
