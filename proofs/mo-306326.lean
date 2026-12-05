import OMAStatements.S_mo_306326
import Mathlib

open OMA.S_mo_306326 MvPolynomial

private noncomputable def Q : Poly := X 0 ^ 2 + X 1 ^ 2 - X 2 ^ 2 - X 2 ^ 2
private def center : Point := ![1,0,0]
private noncomputable def arc (t : ℝ) : Point := ![Real.cos t, Real.sin t, 0]

private lemma dQ0 : pderiv 0 Q = 2 * X 0 := by
  simp [Q, pderiv_pow, pderiv_X]
private lemma dQ1 : pderiv 1 Q = 2 * X 1 := by
  simp [Q, pderiv_pow, pderiv_X]
private lemma dQ2 : pderiv 2 Q = -(2 * X 2) - 2 * X 2 := by
  simp [Q, pderiv_pow, pderiv_X]

private lemma hQ : Harmonic Q 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have e := congrArg (eval center) h
    norm_num [Q, center] at e
    ring_nf at e
    simp_all
  · have h (i : Fin 3) : (X i ^ 2 : Poly).IsHomogeneous 2 := (isHomogeneous_X ℝ i).pow 2
    exact (((h 0).add (h 1)).sub (h 2)).sub (h 2)
  · rw [Fin.sum_univ_three, dQ0, dQ1, dQ2]
    have hd (i : Fin 3) : pderiv i (2 : Poly) = 0 := by rw [show (2 : Poly) = 1 + 1 by ring, map_add]; simp
    simp [pderiv_mul, pderiv_X, hd]

private lemma inDisk {t : ℝ} (ht : t ∈ Set.Ioo 0 (1/4 : ℝ)) : arc t ∈ critDisk Q 2 center := by
  have hp : t ≤ Real.pi := by linarith [ht.2, Real.pi_gt_three]
  refine ⟨?_, ?_, 2, ?_⟩
  · simp [dot, arc, Fin.sum_univ_three]; nlinarith [Real.sin_sq_add_cos_sq t]
  · simp [dot, center, arc, Fin.sum_univ_three, Real.arccos_cos ht.1.le hp]; linarith [ht.2]
  · intro i
    fin_cases i <;> simp [dQ0, dQ1, dQ2, arc]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306326.main) := by
  rintro ⟨N,h⟩
  have hc : dot center center = 1 := by simp [dot, center, Fin.sum_univ_three]
  have hf := (h 2 (by decide) Q hQ center hc).1
  have hi : Set.InjOn arc (Set.Ioo 0 (1/4 : ℝ)) := by
    intro a ha b hb hab
    exact Real.strictAntiOn_cos.injOn
      ⟨ha.1.le, by linarith [ha.2, Real.pi_gt_three]⟩
      ⟨hb.1.le, by linarith [hb.2, Real.pi_gt_three]⟩
      (congrFun hab 0)
  apply (Set.Ioo_infinite (by norm_num : (0:ℝ) < 1/4)).image hi
  apply hf.subset
  rintro _ ⟨t, ht, rfl⟩
  exact inDisk ht
