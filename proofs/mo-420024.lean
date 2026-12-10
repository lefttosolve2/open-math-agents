import OMAStatements.S_mo_420024

open OMA.S_mo_420024
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_420024.main := by
  classical
  intro N γ hγ φ x hx hφ
  let E := EuclideanSpace ℝ (Fin N)
  let r : ℝ := (N - 1 : ℝ) / (γ + 1) - N + 1
  let q : E → ℝ := fun y => ‖y‖ ^ 2
  let w : E → ℝ := fun y => q y ^ (r / 2)
  let b : E → ℝ := fun y => q y ^ (r / 2 - 1)
  let c (i : Fin N) : E → ℝ := fun y => y i
  let d (i j : Fin N) : ℝ := if i = j then 1 else 0
  let C (i j : Fin N) : E → ℝ := fun y => w y * d i j + γ * (b y * (c i y * c j y))
  have hq : 0 < q x := by dsimp [q]; positivity
  have hdq : HasFDerivAt q (2 • innerSL ℝ x) x := hasStrictFDerivAt_norm_sq x |>.hasFDerivAt
  have hw : ∀ y : E, w y = ‖y‖ ^ r := by
    intro y
    dsimp [w, q]
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg y)]
    congr 1
    ring
  have hb : ∀ y : E, y ≠ 0 → b y = w y / q y := by
    intro y hy
    dsimp [b, w]
    exact Real.rpow_sub_one (by dsimp [q]; positivity) _
  have hdx : ∀ i j, pd j (c i) x = d i j := by
    intro i j
    change fderiv ℝ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => ℝ) i) x _ = _
    rw [ContinuousLinearMap.fderiv]
    simp [d, PiLp.single_apply, eq_comm]
  have hc : ∀ i, DifferentiableAt ℝ (c i) x := fun i =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => ℝ) i : E →L[ℝ] ℝ).differentiableAt
  have hww := hdq.rpow_const (p := r / 2) (Or.inl hq.ne')
  have hbb := hdq.rpow_const (p := r / 2 - 1) (Or.inl hq.ne')
  have hwd : DifferentiableAt ℝ w x := hww.differentiableAt
  have hbd : DifferentiableAt ℝ b x := hbb.differentiableAt
  have hpw : ∀ j, pd j w x = r * b x * x j := by
    intro j
    unfold pd w
    rw [hww.fderiv]
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_right, b]
    ring
  have hpb : ∀ j, pd j b x = (r - 2) * (b x / q x) * x j := by
    intro j
    unfold pd b
    rw [hbb.fderiv]
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_right, b, Real.rpow_sub_one hq.ne']
    ring
  have hpd : ∀ i, DifferentiableAt ℝ (pd i φ) x := by
    intro i
    exact (hφ.fderiv_right (m := 1) (by norm_num) |>.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have pmul (j : Fin N) (f g : E → ℝ) (hf : DifferentiableAt ℝ f x)
      (hg : DifferentiableAt ℝ g x) :
      pd j (fun y => f y * g y) x = f x * pd j g x + g x * pd j f x := by
    unfold pd
    rw [fderiv_fun_mul hf hg]
    simp
  have padd (j : Fin N) (f g : E → ℝ) (hf : DifferentiableAt ℝ f x)
      (hg : DifferentiableAt ℝ g x) :
      pd j (fun y => f y + g y) x = pd j f x + pd j g x := by
    unfold pd
    rw [fderiv_fun_add hf hg]
    simp
  have psum (j : Fin N) (f : Fin N → E → ℝ) (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
      pd j (fun y => ∑ i, f i y) x = ∑ i, pd j (f i) x := by
    unfold pd
    rw [fderiv_fun_sum (fun i _ => hf i)]
    simp
  have pconst (j : Fin N) (a : ℝ) : pd j (fun _ : E => a) x = 0 := by
    unfold pd
    rw [fderiv_const_apply]
    rfl
  have hC : ∀ i j, DifferentiableAt ℝ (C i j) x := by
    intro i j
    exact (hwd.mul (differentiableAt_const (d i j))).add
      ((differentiableAt_const γ).mul (hbd.mul ((hc i).mul (hc j))))
  have hCp : ∀ i j, pd j (C i j) x =
      r * b x * x j * d i j +
      γ * (b x * (x i + x j * d i j) + x i * x j * ((r - 2) * (b x / q x) * x j)) := by
    intro i j
    unfold C
    rw [padd j (fun y => w y * d i j) (fun y => γ * (b y * (c i y * c j y)))
      (hwd.mul (differentiableAt_const (d i j)))
      ((differentiableAt_const γ).mul (hbd.mul ((hc i).mul (hc j))))]
    rw [pmul j w (fun _ => d i j) hwd (differentiableAt_const (d i j)),
      pmul j (fun _ => γ) (fun y => b y * (c i y * c j y))
        (differentiableAt_const γ) (hbd.mul ((hc i).mul (hc j))),
      pmul j b (fun y => c i y * c j y) hbd ((hc i).mul (hc j)),
      pmul j (c i) (c j) (hc i) (hc j)]
    rw [pconst, pconst, hpw, hpb, hdx, hdx]
    simp [d, c] <;> ring
  have hrel : r + γ * (r + N - 1) = 0 := by
    dsimp [r]
    have h : γ + 1 ≠ 0 := by intro hh; apply hγ; linarith
    field_simp
    ring
  have hsum (i : Fin N) : ∑ j, pd j (C i j) x = 0 := by
    simp_rw [hCp]
    have hδ : ∑ j : Fin N, x j * d i j = x i := by
      simp [d, mul_ite]
    have hnorm : ∑ j : Fin N, x j ^ 2 = q x :=
      (EuclideanSpace.real_norm_sq_eq x).symm
    calc
      _ = (r * b x) * (∑ j : Fin N, x j * d i j) +
        γ * (b x * ((∑ _j : Fin N, x i) + ∑ j : Fin N, x j * d i j) +
          (x i * ((r - 2) * (b x / q x))) * ∑ j : Fin N, x j ^ 2) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = 0 := by
        rw [hδ, hnorm]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc
          _ = b x * x i * (r + γ * (r + N - 1)) := by
            field_simp [hq.ne']
            ring
          _ = 0 := by rw [hrel, mul_zero]
  have hCeq (i j : Fin N) (y : E) : C i j y =
      w y * (d i j + γ * (y i * y j / q y)) := by
    by_cases hy : y = 0
    · subst y
      simp [C, c, q]
    · simp only [C, c, hb _ hy]
      ring
  have hflux (j : Fin N) :
      (fun y : E => ‖y‖ ^ r * ∑ i, ((if i = j then 1 else 0) +
        γ * (y i * y j / ‖y‖ ^ 2)) * pd i φ y) =
      (fun y : E => ∑ i, C i j y * pd i φ y) := by
    funext y
    rw [← hw, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hCeq]
    simp only [d, q, mul_assoc]
  change ‖x‖ ^ r * _ = _
  rw [← hw]
  symm
  calc
    _ = ∑ j, ∑ i, (C i j x * pd j (pd i φ) x + pd i φ x * pd j (C i j) x) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hflux, psum j (fun i y => C i j y * pd i φ y) (fun i => (hC i j).mul (hpd i))]
      apply Finset.sum_congr rfl
      intro i _
      exact pmul j _ _ (hC i j) (hpd i)
    _ = ∑ i, ∑ j, (C i j x * pd j (pd i φ) x + pd i φ x * pd j (C i j) x) :=
      Finset.sum_comm
    _ = ∑ i, ∑ j, C i j x * pd j (pd i φ) x := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero]
    _ = ∑ j, ∑ i, C i j x * pd j (pd i φ) x := Finset.sum_comm
    _ = _ := by
      simp only [hCeq, d, q, mul_assoc, ← Finset.mul_sum]
      congr 1
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, ← Finset.mul_sum]
      simp [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
