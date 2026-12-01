import OMAStatements.S_mo_511424

namespace OMA.Mo511424

noncomputable def root (j : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / 12)

theorem root_pow (j : ℕ) :
    root j = (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 12)) ^ j := by
  rw [← Complex.exp_nat_mul]
  unfold root
  congr 1
  ring

theorem root_norm (j : ℕ) : ‖root j‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / 12 =
      (((2 * Real.pi * (j : ℝ) / 12 : ℝ) : ℂ)) * Complex.I := by
    push_cast
    ring
  rw [root, h, Complex.norm_exp_ofReal_mul_I]

theorem root_square (j k : ℕ) : root (j + 3 * k) = root j * Complex.I ^ k := by
  unfold root
  have h :
      2 * (Real.pi : ℂ) * Complex.I * ((j + 3 * k : ℕ) : ℂ) / 12 =
        2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / 12 +
          (k : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]

theorem root_separation :
    ∃ d : ℝ, 0 < d ∧ ∀ i j : Fin 12, i ≠ j → d ≤ ‖root i - root j‖ := by
  classical
  have hinj : Function.Injective (fun i : Fin 12 => root i) := by
    intro i j h
    change root (i : ℕ) = root (j : ℕ) at h
    rw [root_pow, root_pow] at h
    exact Fin.ext ((Complex.isPrimitiveRoot_exp 12 (by decide)).pow_inj i.isLt j.isLt h)
  let s := (Finset.univ : Finset (Fin 12 × Fin 12)).filter (fun q => q.1 ≠ q.2)
  have hs : s.Nonempty := ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image s (fun q => ‖root q.1 - root q.2‖) hs
  have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
  refine ⟨_, norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hne (hinj h))), ?_⟩
  intro i j hij
  exact hmin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)

theorem circle_identity (t : ℝ) (v : ℂ) (h : ‖v - (t : ℂ)‖ = |t|) :
    ‖v‖ ^ 2 = 2 * t * v.re := by
  have hs := congrArg (fun x : ℝ => x ^ 2) h
  change ‖v - (t : ℂ)‖ ^ 2 = |t| ^ 2 at hs
  rw [sq_abs, Complex.sq_norm, Complex.normSq_apply] at hs
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    sub_zero] at hs
  rw [Complex.sq_norm, Complex.normSq_apply]
  linarith only [hs]

theorem clean_residue (a b : ℕ) :
    ∃ j : ℕ, j < 3 ∧ j ≠ a % 3 ∧ j ≠ b % 3 := by
  by_contra! h
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  omega

theorem strip_excludes_square (z a : ℂ) (W : ℝ) (hW : 0 < W) (ha : ‖a‖ = W)
    (h : ∀ k : Fin 4, 0 ≤ (z + a * Complex.I ^ (k : ℕ)).re ∧
      (z + a * Complex.I ^ (k : ℕ)).re ≤ W / 2) : False := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq, neg_one_mul]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num [Complex.add_re, Complex.mul_I_re, Complex.I_sq, hI3] at h0 h1 h2 h3
  have hr : |a.re| ≤ W / 4 := abs_le.mpr ⟨by linarith [h0.1, h2.2],
    by linarith [h0.2, h2.1]⟩
  have hi : |a.im| ≤ W / 4 := abs_le.mpr ⟨by linarith [h1.2, h3.1],
    by linarith [h1.1, h3.2]⟩
  have hab := Complex.norm_le_abs_re_add_abs_im a
  linarith

end OMA.Mo511424

open OMA.Mo511424

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511424.main) := by
  intro all
  obtain ⟨d, hd, hsep⟩ := root_separation
  let B : ℝ := 4 / d
  have hB : 0 < B := div_pos (by norm_num) hd
  let M : ℝ := 8 + 8 * B
  have hM : 1 < M := by dsimp [M]; linarith
  let t (i : Fin 12) : ℝ := if i = 0 then 1 else if i = 1 then -1 else M + (i.val : ℝ)
  have ht0 : t 0 = 1 := by simp [t]
  have ht1 : t 1 = -1 := by norm_num [t]
  have ht (i : Fin 12) (hi : 2 ≤ i.val) : t i = M + (i.val : ℝ) := by
    have h0 : i ≠ 0 := by
      intro h
      subst i
      norm_num at hi
    have h1 : i ≠ 1 := by
      intro h
      subst i
      norm_num at hi
    simp [t, h0, h1]
  have htbig (i : Fin 12) (hi : 2 ≤ i.val) : M ≤ t i := by
    rw [ht i hi]
    exact le_add_of_nonneg_right (by positivity)
  have hcases (i : Fin 12) : i = 0 ∨ i = 1 ∨ 2 ≤ i.val := by
    have h0 : i.val = 0 → i = 0 := fun h => Fin.ext h
    have h1 : i.val = 1 → i = 1 := fun h => Fin.ext h
    omega
  have htne (i : Fin 12) : t i ≠ 0 := by
    rcases hcases i with rfl | rfl | hi
    · norm_num [ht0]
    · norm_num [ht1]
    · have := htbig i hi
      linarith
  have htin : Function.Injective t := by
    intro i j hij
    rcases hcases i with rfl | rfl | hi <;> rcases hcases j with rfl | rfl | hj
    · rfl
    · norm_num [ht0, ht1] at hij
    · have hb := htbig j hj
      rw [← hij, ht0] at hb
      linarith
    · norm_num [ht0, ht1] at hij
    · rfl
    · have hb := htbig j hj
      rw [← hij, ht1] at hb
      linarith
    · have hb := htbig i hi
      rw [hij, ht0] at hb
      linarith
    · have hb := htbig i hi
      rw [hij, ht1] at hb
      linarith
    · rw [ht i hi, ht j hj, add_right_inj] at hij
      exact Fin.ext (by exact_mod_cast hij)
  obtain ⟨z, w, hw, σ, hσ⟩ :=
    all 12 (by decide) (fun i => (t i : ℂ)) (fun i => |t i|) 0
      (fun i => abs_pos.mpr (htne i))
      (fun i j hij => Or.inl (fun h => hij (htin (Complex.ofReal_injective h))))
      (by intro i; simp [Complex.dist_eq])
  let v (i : Fin 12) : ℂ := z + w * root (σ i)
  have hc (i : Fin 12) : ‖v i - (t i : ℂ)‖ = |t i| := by
    simpa [v, root, Complex.dist_eq] using hσ i
  have hcircle (i : Fin 12) : ‖v i‖ ^ 2 = 2 * t i * (v i).re :=
    circle_identity (t i) (v i) (hc i)
  have hvnorm (i : Fin 12) : ‖v i‖ ≤ 2 * |t i| := by
    calc
      ‖v i‖ = ‖(v i - (t i : ℂ)) + (t i : ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖v i - (t i : ℂ)‖ + ‖(t i : ℂ)‖ := norm_add_le _ _
      _ = 2 * |t i| := by rw [hc, Complex.norm_real, Real.norm_eq_abs]; ring
  have hwB : ‖w‖ ≤ B := by
    apply (le_div_iff₀ hd).2
    calc
      ‖w‖ * d ≤ ‖w * (root (σ 0) - root (σ 1))‖ := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hsep (σ 0) (σ 1) (σ.injective.ne (by decide))) (norm_nonneg _)
      _ = ‖v 0 - v 1‖ := by congr 1; dsimp [v]; ring
      _ ≤ ‖v 0‖ + ‖v 1‖ := norm_sub_le _ _
      _ ≤ 4 := by
        have h0 := hvnorm 0
        have h1 := hvnorm 1
        norm_num [ht0, ht1] at h0 h1
        linarith
  have hW : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hrad (i : Fin 12) : ‖w * root (σ i)‖ = ‖w‖ := by
    rw [norm_mul, root_norm, mul_one]
  have hre (i : Fin 12) : |(w * root (σ i)).re| ≤ ‖w‖ := by
    rw [← hrad i]
    exact Complex.abs_re_le_norm _
  have hz : z.re ≤ ‖w‖ := by
    have h1 := hcircle 1
    rw [ht1] at h1
    have hneg : (v 1).re ≤ 0 := by nlinarith only [h1, sq_nonneg ‖v 1‖]
    change (z + w * root (σ 1)).re ≤ 0 at hneg
    rw [Complex.add_re] at hneg
    linarith only [hneg, (abs_le.mp (hre 1)).1]
  have hv0sq : ‖v 0‖ ^ 2 ≤ 4 * ‖w‖ := by
    rw [hcircle 0, ht0]
    change 2 * 1 * (z + w * root (σ 0)).re ≤ _
    rw [Complex.add_re]
    linarith only [hz, (abs_le.mp (hre 0)).2]
  have hstrip (i : Fin 12) (hi : 2 ≤ i.val) :
      0 ≤ (v i).re ∧ (v i).re ≤ ‖w‖ / 2 := by
    have hbound : ‖v i‖ ≤ ‖v 0‖ + 2 * ‖w‖ := by
      calc
        ‖v i‖ = ‖v 0 + (w * root (σ i) - w * root (σ 0))‖ := by
          congr 1
          dsimp [v]
          ring
        _ ≤ ‖v 0‖ + ‖w * root (σ i) - w * root (σ 0)‖ := norm_add_le _ _
        _ ≤ ‖v 0‖ + 2 * ‖w‖ := by linarith only [norm_sub_le (w * root (σ i)) (w * root (σ 0)), hrad i, hrad 0]
    have hprod := mul_nonneg (norm_nonneg w) (sub_nonneg.mpr hwB)
    have hsq : ‖v i‖ ^ 2 ≤ M * ‖w‖ := by
      have hx := mul_nonneg (sub_nonneg.mpr hbound)
        (add_nonneg (norm_nonneg (v i)) (add_nonneg (norm_nonneg (v 0)) (by positivity : 0 ≤ 2 * ‖w‖)))
      dsimp [M]
      nlinarith only [hx, hv0sq, hprod, sq_nonneg (‖v 0‖ - 2 * ‖w‖)]
    have htpos : 0 < t i := lt_of_lt_of_le (by linarith : 0 < M) (htbig i hi)
    have hr : 0 ≤ (v i).re := by
      have hh : 0 ≤ (2 * t i) * (v i).re := by rw [← hcircle]; positivity
      exact nonneg_of_mul_nonneg_right hh (by positivity)
    refine ⟨hr, ?_⟩
    have hh : M * (2 * (v i).re) ≤ M * ‖w‖ := calc
      _ ≤ t i * (2 * (v i).re) := mul_le_mul_of_nonneg_right (htbig i hi) (by positivity)
      _ = ‖v i‖ ^ 2 := by rw [hcircle]; ring
      _ ≤ _ := hsq
    have hle := le_of_mul_le_mul_left hh (by linarith : 0 < M)
    linarith only [hle]
  obtain ⟨j, hj, hj0, hj1⟩ := clean_residue (σ 0).val (σ 1).val
  let k (m : Fin 4) : Fin 12 := ⟨j + 3 * m.val, by omega⟩
  have hclean (m : Fin 4) : 2 ≤ (σ.symm (k m)).val := by
    have hk : (k m).val % 3 = j := by
      change (j + 3 * m.val) % 3 = j
      omega
    rcases hcases (σ.symm (k m)) with h0 | h1 | hb
    · have h := congrArg (fun a : Fin 12 => (σ a).val % 3) h0
      simp only [Equiv.apply_symm_apply, hk] at h
      exact (hj0 h).elim
    · have h := congrArg (fun a : Fin 12 => (σ a).val % 3) h1
      simp only [Equiv.apply_symm_apply, hk] at h
      exact (hj1 h).elim
    · exact hb
  apply strip_excludes_square z (w * root j) ‖w‖ hW
  · rw [norm_mul, root_norm, mul_one]
  · intro m
    have hm := hstrip (σ.symm (k m)) (hclean m)
    have hv : v (σ.symm (k m)) = z + w * root j * Complex.I ^ (m : ℕ) := by
      simp only [v, Equiv.apply_symm_apply]
      change z + w * root (j + 3 * m.val) = _
      rw [root_square, mul_assoc]
    rwa [hv] at hm
