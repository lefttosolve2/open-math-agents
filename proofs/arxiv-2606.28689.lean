import OMAStatements.S_arxiv_2606_28689

open OMA.S_arxiv_2606_28689 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_28689.main := by
  intro n _ T hsym hnull
  set e0 : Fin (n + 1) → ℝ := Fin.cons 1 0 with he0
  set S : (Fin n → ℝ) → Fin (n + 1) → ℝ := fun w => Fin.cons 0 w with hSdef
  have hcons : ∀ (a : ℝ) (w : Fin n → ℝ), (Fin.cons a w : Fin (n + 1) → ℝ) = a • e0 + S w := by
    intro a w; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [e0, S]
  have hS_add : ∀ w v, S (w + v) = S w + S v := by
    intro w v; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [S]
  have hS_neg : ∀ w, S (-w) = - S w := by
    intro w; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [S]
  have hS_zero : S 0 = 0 := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [S]
  set t := T e0 e0 with ht
  have key : ∀ w : Fin n → ℝ, T e0 (S w) = 0 ∧ T (S w) (S w) = -t * ∑ i, w i * w i := by
    intro w
    by_cases hw : ∑ i, w i * w i = 0
    · have hw0 : w = 0 := by
        ext i
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (w i))).1 hw i
          (Finset.mem_univ i)
        simpa using mul_self_eq_zero.1 this
      subst hw0
      simp [hS_zero]
    · have hnn : 0 ≤ ∑ i, w i * w i := Finset.sum_nonneg (fun i _ => mul_self_nonneg (w i))
      set r := Real.sqrt (∑ i, w i * w i) with hr
      have hrpos : 0 < r := Real.sqrt_pos.2 (lt_of_le_of_ne hnn (Ne.symm hw))
      have hr2 : r * r = ∑ i, w i * w i := Real.mul_self_sqrt hnn
      have h1 := hnull (Fin.cons r w) (by simpa using hrpos)
        (by simp only [mink, Fin.cons_zero, Fin.cons_succ]; linarith)
      have h2 := hnull (Fin.cons r (-w)) (by simpa using hrpos)
        (by simp only [mink, Fin.cons_zero, Fin.cons_succ, Pi.neg_apply, neg_mul_neg]; linarith)
      rw [hcons] at h1 h2
      rw [hS_neg] at h2
      have hs := hsym (S w) e0
      simp only [map_add, map_smul, map_neg, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.neg_apply, smul_eq_mul, hs] at h1 h2
      have hA : r * T e0 (S w) = 0 := by linarith
      refine ⟨(mul_eq_zero.1 hA).resolve_left hrpos.ne', ?_⟩
      linear_combination (h1 + h2) / 2 - t * hr2
  have polar : ∀ w v : Fin n → ℝ, T (S w) (S v) = -t * ∑ i, w i * v i := by
    intro w v
    have h := (key (w + v)).2
    rw [hS_add] at h
    simp only [map_add, LinearMap.add_apply] at h
    have hexp : ∑ i, (w + v) i * (w + v) i =
        ∑ i, w i * w i + 2 * ∑ i, w i * v i + ∑ i, v i * v i := by
      simp only [Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_); ring
    rw [hexp, (key w).2, (key v).2, hsym (S v) (S w)] at h
    linear_combination h / 2
  refine ⟨-t, fun x y => ?_⟩
  have hx : x = x 0 • e0 + S (Fin.tail x) := by rw [← hcons]; exact (Fin.cons_self_tail x).symm
  have hy : y = y 0 • e0 + S (Fin.tail y) := by rw [← hcons]; exact (Fin.cons_self_tail y).symm
  have hm : mink n x y = -(x 0 * y 0) + ∑ i, Fin.tail x i * Fin.tail y i := rfl
  rw [hm]
  conv_lhs => rw [hx, hy]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hsym (S _) e0, (key _).1, (key _).1, polar]
  ring
