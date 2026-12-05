import OMAStatements.S_mo_495576
import Mathlib

open Set Filter Finset OMA.S_mo_495576
open scoped Topology

private noncomputable def dyadic (n : ℕ) : ℝ := (1 / 2) ^ n
private def points : Set ℝ := insert 0 (range dyadic)

private theorem seq_pos (n : ℕ) : 0 < dyadic n := by unfold dyadic; positivity

private theorem seq_limit : Tendsto dyadic atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)

private theorem points_closed : IsClosed points :=
  seq_limit.isCompact_insert_range.isClosed

private theorem mem_seq (n : ℕ) : dyadic n ∈ points := mem_insert_of_mem _ (mem_range_self n)

private theorem sep_of_lt {i j : ℕ} (h : i < j) : dyadic j ≤ dyadic i / 2 := by
  calc
    dyadic j ≤ dyadic (i + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    _ = dyadic i / 2 := by unfold dyadic; rw [pow_succ]; ring

private theorem point_bound {x y : ℝ} (hx : x ∈ points) (hy : y ∈ points) (hne : x ≠ y) :
    |x| ≤ 2 * |x - y| := by
  rcases hx with rfl | ⟨i, rfl⟩
  · simp
  rcases hy with rfl | ⟨j, rfl⟩
  · simp only [sub_zero]
    linarith [abs_nonneg (dyadic i)]
  have hij : i ≠ j := fun h => hne (congrArg dyadic h)
  rw [abs_of_pos (seq_pos i)]
  rcases lt_or_gt_of_ne hij with h | h
  · have hs := sep_of_lt h
    rw [abs_of_nonneg (by linarith [seq_pos i])]
    linarith
  · have hs := sep_of_lt h
    rw [abs_of_nonpos (by linarith [seq_pos j])]
    linarith [seq_pos i]

private noncomputable def data : Jet ℝ :=
  fun k x => if k = 1 then x • ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ else 0

private theorem d0 (x : ℝ) (v : Fin 0 → ℝ) : data 0 x v = 0 := by simp [data]
private theorem d1 (x : ℝ) (v : Fin 1 → ℝ) : data 1 x v = x * v 0 := by simp [data]

private theorem data_compatible : TaylorCompatible data 1 points := by
  intro K hK k hk ε hε
  refine ⟨ε / 2, by positivity, ?_⟩
  intro x hx y hy hne hd v hv
  have hcases : k = 0 ∨ k = 1 := by omega
  rcases hcases with rfl | rfl
  · simp only [Nat.sub_zero, Nat.reduceAdd, sum_range_succ, sum_range_zero, zero_add,
      d0, d1, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one,
      zero_sub, abs_neg, pow_one, Real.dist_eq] at *
    have he : Fin.append v (fun _ : Fin 1 => y - x) 0 = y - x := by rfl
    rw [he, abs_mul, abs_sub_comm y x]
    exact mul_le_mul_of_nonneg_right (by linarith [point_bound hx.1 hy.1 hne]) (abs_nonneg _)
  · simp only [Nat.sub_self, zero_add, sum_range_one, Nat.add_zero, d1, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_zero, mul_one, Real.dist_eq] at *
    have he : Fin.append v (fun _ : Fin 0 => y - x) 0 = v 0 := by rfl
    rw [he, ← sub_mul, abs_mul, abs_sub_comm y x]
    have hv0 : |v 0| ≤ 1 := by simpa only [Real.norm_eq_abs] using hv 0
    nlinarith [mul_le_mul_of_nonneg_left hv0 (abs_nonneg (x - y)), abs_nonneg (x - y)]

private theorem impossible (g : ℝ → ℝ) (hg : ContDiff ℝ ⊤ g)
    (hg0 : EqOn g 0 points) (hg1 : EqOn (deriv g) id points) : False := by
  have h0 : g 0 = 0 := hg0 (mem_insert _ _)
  have h1 : deriv g 0 = 0 := hg1 (mem_insert _ _)
  have hD : DifferentiableAt ℝ (deriv g) 0 :=
    (ContDiff.deriv' (n := (1 : WithTop ℕ∞)) (hg.of_le (by simp))).differentiable (by norm_num) 0
  have hlimit {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) (hu0 : ∀ n, u n ≠ 0) :
      Tendsto (fun n => (deriv g (u n) - deriv g 0) / u n) atTop
        (𝓝 (deriv (deriv g) 0)) := by
    have hwithin : Tendsto u atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall hu0⟩
    simpa [Function.comp_def, slope_def_field] using hD.hasDerivAt.tendsto_slope.comp hwithin
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (deriv (deriv g) 0)) := by
    convert hlimit seq_limit (fun n => (seq_pos n).ne') using 1
    funext n
    have hsn : deriv g (dyadic n) = dyadic n := hg1 (mem_seq n)
    rw [h1, hsn, sub_zero, div_self (seq_pos n).ne']
  have hr (n : ℕ) : ∃ x, x ∈ Ioo 0 (dyadic n) ∧ deriv g x = 0 :=
    exists_deriv_eq_zero (seq_pos n) hg.continuous.continuousOn (by rw [h0]; exact (hg0 (mem_seq n)).symm)
  choose u hu hzero using hr
  have hu' : Tendsto u atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds seq_limit
      (fun n => (hu n).1.le) (fun n => (hu n).2.le)
  have hzero' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (deriv (deriv g) 0)) := by
    simpa only [h1, hzero, sub_zero, zero_div] using hlimit hu' (fun n => (hu n).1.ne')
  have he : (0 : ℝ) = 1 :=
    (tendsto_nhds_unique tendsto_const_nhds hzero').trans
      (tendsto_nhds_unique hone tendsto_const_nhds)
  exact zero_ne_one he

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495576.main) := by
  intro h
  have hs (k : ℕ) : ContDiff ℝ ⊤ (data k) := by
    by_cases hk : k = 1
    · change ContDiff ℝ ⊤ (fun x : ℝ =>
        if k = 1 then x • ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ else 0)
      simp only [hk, if_true]
      fun_prop
    · change ContDiff ℝ ⊤ (fun x : ℝ =>
        if k = 1 then x • ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ else 0)
      simp only [hk, if_false]
      fun_prop
  have hsym (k : ℕ) (hk : k ≤ 1) (x : ℝ) (_ : x ∈ points)
      (σ : Equiv.Perm (Fin k)) (v : Fin k → ℝ) : data k x (v ∘ σ) = data k x v := by
    have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl
    · simp only [d0]
    · simp only [d1, Function.comp_apply]
      rw [show σ 0 = 0 from Subsingleton.elim _ _]
  obtain ⟨g, hg, he⟩ := h ℝ 1 points data points_closed hsym
    (fun k _ _ _ => ⟨univ, isOpen_univ, trivial, data k, (hs k).contDiffOn, fun _ _ => rfl⟩)
    data_compatible
  apply impossible g hg
  · intro x hx
    have hh := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => ℝ) ℝ =>
      M (fun i => i.elim0)) (he 0 (by decide) hx)
    simpa only [iteratedFDeriv_zero_apply, d0, Pi.zero_apply] using hh
  · intro x hx
    have hh := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => ℝ) ℝ =>
      M (fun _ => 1)) (he 1 (by decide) hx)
    simpa only [iteratedFDeriv_one_apply, d1, mul_one, id_eq, ← fderiv_apply_one_eq_deriv] using hh
