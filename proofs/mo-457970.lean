import OMAStatements.S_mo_457970

namespace OMA.Sol_mo_457970

open scoped BigOperators
open OMA.S_mo_457970

private lemma jacobi (ω v : ℝ) :
    jacobiMode ω v 0 = 0 ∧
    jacobiMode ω v 1 = v ∧
    (∀ t : ℝ,
      HasDerivAt (jacobiMode ω v) (jacobiModeDeriv ω v t) t ∧
      HasDerivAt (jacobiModeDeriv ω v) (ω ^ 2 * jacobiMode ω v t) t) ∧
    jacobiModeDeriv ω v 1 = hessKernel ω * v := by
  by_cases hω : ω = 0
  · subst ω
    refine ⟨by simp [jacobiMode], by simp [jacobiMode], fun t => ⟨?_, ?_⟩,
      by simp [jacobiModeDeriv, hessKernel]⟩
    · rw [show jacobiMode 0 v = (fun s => s * v) by
        funext s
        simp [jacobiMode]]
      simpa [jacobiModeDeriv] using (hasDerivAt_id t).mul_const v
    · rw [show jacobiModeDeriv 0 v = (fun _ => v) by
        funext s
        simp [jacobiModeDeriv]]
      simpa using hasDerivAt_const t v
  · have hs : Real.sinh ω ≠ 0 := Real.sinh_ne_zero.mpr hω
    refine ⟨by simp [jacobiMode, hω], by simp [jacobiMode, hω, hs], ?_,
      by simp [jacobiModeDeriv, hessKernel, hω]⟩
    intro t
    have ht : HasDerivAt (fun s : ℝ => ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have h₁ := (((Real.hasDerivAt_sinh (ω * t)).comp t ht).div_const
      (Real.sinh ω)).mul_const v
    have h₂ := ((((Real.hasDerivAt_cosh (ω * t)).comp t ht).const_mul ω).div_const
      (Real.sinh ω)).mul_const v
    have hJ : jacobiMode ω v = (fun s => Real.sinh (ω * s) / Real.sinh ω * v) := by
      funext s
      simp [jacobiMode, hω]
    have hD : jacobiModeDeriv ω v = (fun s => ω * Real.cosh (ω * s) / Real.sinh ω * v) := by
      funext s
      simp [jacobiModeDeriv, hω]
    rw [hJ, hD]
    constructor
    · simpa only [Function.comp_def, mul_comm (Real.cosh (ω * t)) ω] using h₁
    · have he : ω ^ 2 * (Real.sinh (ω * t) / Real.sinh ω * v) =
          ω * (Real.sinh (ω * t) * ω) / Real.sinh ω * v := by ring
      rw [he]
      exact h₂

private lemma kernel_neg (u : ℝ) : hessKernel (-u) = hessKernel u := by
  by_cases hu : u = 0
  · simp [hu]
  · simp [hessKernel, hu, Real.cosh_neg, Real.sinh_neg]

private lemma kernel_pos {u : ℝ} (hu : 0 < u) :
    1 < hessKernel u ∧ hessKernel u ≤ 1 + u := by
  have hs : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  rw [hessKernel, if_neg hu.ne', one_lt_div hs, div_le_iff₀ hs]
  constructor
  · have hm : StrictMonoOn (fun x : ℝ => x * Real.cosh x - Real.sinh x) (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn ?_
      intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      have hd : HasDerivAt (fun y : ℝ => y * Real.cosh y - Real.sinh y)
          (x * Real.sinh x) x := by
        have he : x * Real.sinh x = 1 * Real.cosh x + x * Real.sinh x - Real.cosh x := by
          ring
        rw [he]
        exact ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
      rw [hd.deriv]
      exact mul_pos hx (Real.sinh_pos_iff.mpr hx)
    have h := hm (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hu.le) hu
    simpa only [zero_mul, Real.sinh_zero, sub_zero, sub_pos] using h
  · have he : u * Real.exp (-u) ≤ Real.sinh u := by
      apply (mul_le_mul_iff_right₀ (Real.exp_pos u)).mp
      have hl : Real.exp u * (u * Real.exp (-u)) = u := calc
        _ = u * (Real.exp u * Real.exp (-u)) := by ring
        _ = u := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      have hr : Real.exp u * Real.sinh u = (Real.exp (2 * u) - 1) / 2 := by
        rw [Real.sinh_eq, ← mul_div_assoc, mul_sub, ← Real.exp_add, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, ← two_mul]
      rw [hl, hr]
      linarith [Real.add_one_le_exp (2 * u)]
    have hc : u * (Real.cosh u - Real.sinh u) = u * Real.exp (-u) := by
      rw [Real.cosh_sub_sinh]
    nlinarith only [he, hc]

private lemma kernel (u : ℝ) :
    hessKernel (-u) = hessKernel u ∧
    1 ≤ hessKernel u ∧
    (hessKernel u = 1 ↔ u = 0) ∧
    hessKernel u ≤ 1 + |u| := by
  refine ⟨kernel_neg u, ?_⟩
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · obtain ⟨hl, hh⟩ := kernel_pos (neg_pos.mpr hu)
    rw [kernel_neg] at hl hh
    exact ⟨hl.le, iff_of_false hl.ne' hu.ne, by rwa [abs_of_neg hu]⟩
  · simp [hessKernel]
  · obtain ⟨hl, hh⟩ := kernel_pos hu
    exact ⟨hl.le, iff_of_false hl.ne' hu.ne', by rwa [abs_of_pos hu]⟩

private lemma quad (n d : ℕ) (hn : 0 < n)
    (lam : Fin n → Fin d → ℝ) (V : Fin n → Fin d → Fin d → ℝ) (normSq Dmax : ℝ)
    (hV : ∀ i : Fin n, ∑ j : Fin d, ∑ k : Fin d, (V i j k) ^ 2 = normSq)
    (hD : ∀ i j k, |lam i j - lam i k| / 2 ≤ Dmax) (_ : 0 ≤ Dmax) :
    2 * normSq ≤ karcherHessQuad lam V ∧
    karcherHessQuad lam V ≤ 2 * (1 + Dmax) * normSq ∧
    ((∀ i j k, lam i j = lam i k) → karcherHessQuad lam V = 2 * normSq) := by
  let Q : Fin n → ℝ := fun i => ∑ j : Fin d, ∑ k : Fin d,
    hessKernel ((lam i j - lam i k) / 2) * (V i j k) ^ 2
  have hc : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne'
  have hm : 0 ≤ 2 / (n : ℝ) := by positivity
  have hl (i : Fin n) : normSq ≤ Q i := by
    rw [← hV i]
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro k _
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (kernel ((lam i j - lam i k) / 2)).2.1
        (sq_nonneg (V i j k))
  have hu (i : Fin n) : Q i ≤ (1 + Dmax) * normSq := by
    rw [← hV i]
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro k _
    have hb := (kernel ((lam i j - lam i k) / 2)).2.2.2
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hb
    exact mul_le_mul_of_nonneg_right (hb.trans (add_le_add_right (hD i j k) 1))
      (sq_nonneg (V i j k))
  have havg (a : ℝ) : (2 / (n : ℝ)) * (∑ _ : Fin n, a) = 2 * a := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  change _ ≤ (2 / (n : ℝ)) * (∑ i, Q i) ∧
    (2 / (n : ℝ)) * (∑ i, Q i) ≤ _ ∧ (_ → (2 / (n : ℝ)) * (∑ i, Q i) = _)
  refine ⟨?_, ?_, ?_⟩
  · rw [← havg normSq]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hl i) hm
  · rw [mul_assoc, ← havg ((1 + Dmax) * normSq)]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hu i) hm
  · intro hflat
    have hq (i : Fin n) : Q i = normSq := by
      rw [← hV i]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [hflat i j k]
      simp [hessKernel]
    simp_rw [hq]
    exact havg normSq

private lemma scalar (n : ℕ) (hn : 0 < n) (A : Fin n → ℝ) (hA : ∀ i, 0 < A i)
    (x v : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => karcher1D A (x * Real.exp (t * (v / x))))
      ((2 / (n : ℝ)) * (∑ i : Fin n, Real.log (x / A i)) * (v / x)) 0 ∧
    HasDerivAt (fun t : ℝ =>
        (2 / (n : ℝ)) * (∑ i : Fin n, Real.log (x * Real.exp (t * (v / x)) / A i)) * (v / x))
      (2 * (v / x) ^ 2) 0 ∧
    ((∑ i : Fin n, Real.log (x / A i) = 0) ↔
      x = Real.exp ((1 / (n : ℝ)) * ∑ i : Fin n, Real.log (A i))) := by
  let c := v / x
  have hc : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne'
  have hlog (i : Fin n) : Real.log (x / A i) = Real.log x - Real.log (A i) :=
    Real.log_div hx.ne' (hA i).ne'
  have hp (i : Fin n) (t : ℝ) :
      Real.log (x * Real.exp (t * c) / A i) = Real.log (x / A i) + t * c := by
    rw [Real.log_div (mul_ne_zero hx.ne' (Real.exp_pos _).ne') (hA i).ne',
      Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp, hlog]
    ring
  have hq (i : Fin n) (t : ℝ) :
      Real.log (A i / (x * Real.exp (t * c))) = -(Real.log (x / A i) + t * c) := by
    rw [Real.log_div (hA i).ne' (mul_ne_zero hx.ne' (Real.exp_pos _).ne'),
      Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp, hlog]
    ring
  have hd : HasDerivAt (fun t : ℝ => t * c) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
  have ha (i : Fin n) : HasDerivAt (fun t : ℝ => Real.log (x / A i) + t * c) c 0 :=
    hd.const_add _
  have hb (i : Fin n) :
      HasDerivAt (fun t : ℝ => (Real.log (x / A i) + t * c) ^ 2)
        (2 * Real.log (x / A i) * c) 0 := by
    have he : 2 * Real.log (x / A i) * c =
        (2 : ℕ) * (Real.log (x / A i) + (0 : ℝ) * c) ^ (2 - 1) * c := by simp
    rw [he]
    exact (ha i).pow 2
  refine ⟨?_, ?_, ?_⟩
  · change HasDerivAt (fun t : ℝ => karcher1D A (x * Real.exp (t * c)))
      ((2 / (n : ℝ)) * (∑ i : Fin n, Real.log (x / A i)) * c) 0
    simp only [karcher1D, hq, neg_sq]
    have he : (2 / (n : ℝ)) * (∑ i : Fin n, Real.log (x / A i)) * c =
        (1 / (n : ℝ)) * (∑ i : Fin n, 2 * Real.log (x / A i) * c) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [he]
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hb i).const_mul (1 / (n : ℝ))
  · change HasDerivAt (fun t : ℝ =>
        (2 / (n : ℝ)) * (∑ i : Fin n, Real.log (x * Real.exp (t * c) / A i)) * c)
      (2 * c ^ 2) 0
    simp only [hp]
    have he : 2 * c ^ 2 = (2 / (n : ℝ)) * (∑ _ : Fin n, c) * c := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [he]
    exact ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ha i).const_mul
      (2 / (n : ℝ))).mul_const c
  · simp only [hlog, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, sub_eq_zero]
    constructor
    · intro h
      rw [← Real.exp_log hx]
      congr 1
      rw [← h]
      field_simp
    · intro h
      have h' := congrArg Real.log h
      rw [Real.log_exp] at h'
      rw [h']
      field_simp

end OMA.Sol_mo_457970

theorem OMA.solution : type_of% @OMA.S_mo_457970.main :=
  ⟨OMA.Sol_mo_457970.jacobi, OMA.Sol_mo_457970.kernel, OMA.Sol_mo_457970.quad,
    OMA.Sol_mo_457970.scalar⟩
