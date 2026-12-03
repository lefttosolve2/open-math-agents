import OMAStatements.S_arxiv_2605_05010

namespace OMA.S_arxiv_2605_05010

private lemma hasDerivAt_zero_of_eq {f : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt f d t) (hd : d = 0) :
    HasDerivAt f 0 t := hd ▸ h

private lemma w_main :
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
    have hden := ((hx.const_mul 2).mul hy).const_add (1 : ℝ)
    have hdiv := hnum.div hden hdom
    refine hasDerivAt_zero_of_eq hdiv ?_
    rw [div_eq_zero_iff]
    left
    dsimp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply]
    ring
  · intro x y t hdom hx hy
    have hnum := ((hx.pow 2).add (hy.pow 2)).pow 2
    have hden := ((hx.const_mul 4).mul hy).const_add (1 : ℝ)
    have hdiv := hnum.div hden hdom
    refine hasDerivAt_zero_of_eq hdiv ?_
    rw [div_eq_zero_iff]
    left
    dsimp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply]
    ring
  · intro x y t hdom hx hy
    have hnum := (((hx.pow 2).add (hy.pow 2)).sub ((hx.pow 4).const_mul 4)).add
      ((hx.pow 6).const_mul 4)
    have hden := (((hx.pow 2).const_mul 3).const_add (-1 : ℝ)).pow 3
    have hdom3 : (-1 + 3 * x t ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 hdom
    have hdiv := hnum.div hden hdom3
    refine hasDerivAt_zero_of_eq hdiv ?_
    rw [div_eq_zero_iff]
    left
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
    ring
  · intro x y t _ hx hy
    have hnum := (((hx.pow 2).add (hy.pow 2)).add ((hx.pow 4).const_mul 4)).add
      ((hx.pow 6).const_mul 4)
    have hden := (((hx.pow 2).const_mul 3).const_add (1 : ℝ)).pow 3
    have hdom0 : 1 + 3 * x t ^ 2 ≠ 0 := by nlinarith [sq_nonneg (x t)]
    have hdom3 : (1 + 3 * x t ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 hdom0
    have hdiv := hnum.div hden hdom3
    refine hasDerivAt_zero_of_eq hdiv ?_
    rw [div_eq_zero_iff]
    left
    dsimp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply]
    ring
  · intro A B C D ω hD _ x y t _ hx hy
    have h1 := (((hx.const_mul D).add (hy.const_mul A)).pow 2).const_mul 4
    have h2 := ((hx.const_mul C).sub (hy.const_mul B)).const_mul (8 * D)
    have h3 := (hy.pow 2).mul_const (ω ^ 2)
    have hsum := (h1.add h2).add h3
    refine hasDerivAt_zero_of_eq hsum ?_
    have hDne : D ≠ 0 := ne_of_gt hD
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
    field_simp [hDne]
    ring

end OMA.S_arxiv_2605_05010

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_05010.main := OMA.S_arxiv_2605_05010.w_main
