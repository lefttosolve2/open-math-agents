import OMAStatements.S_mo_375301

namespace LidskiiCounterexample

open Filter
open scoped Topology lp

noncomputable section

private abbrev I := ℕ ⊕ ℕ
private abbrev H := ℓ²(I, ℂ)

-- The logarithmic weights telescope across the two children of each index.
private def w (n : ℕ) : ℝ := Real.log (((n : ℝ) + 2) / (n + 1))

private lemma w_nonneg (n : ℕ) : 0 ≤ w n := by
  apply Real.log_nonneg
  exact (one_le_div (by positivity)).2 (by linarith)

private lemma w_le (n : ℕ) : w n ≤ 1 / ((n : ℝ) + 1) := by
  apply (Real.log_le_sub_one_of_pos (by positivity : 0 < ((n : ℝ) + 2) / (n + 1))).trans
  apply le_of_eq
  field_simp
  ring

private lemma w_children (n : ℕ) : w (2*n+1) + w (2*n+2) = w n := by
  unfold w
  push_cast
  rw [← Real.log_mul (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

private lemma w_sq : Summable (fun n => w n ^ 2) := by
  have h := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)^2) 1).2
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply h.of_nonneg_of_le (fun n => sq_nonneg _)
  intro n
  calc
    w n ^ 2 ≤ (1 / ((n : ℝ) + 1))^2 := pow_le_pow_left₀ (w_nonneg n) (w_le n) 2
    _ = _ := by simp

private def idx : I → ℕ := Sum.elim id id

private def envelope : ℓ²(I, ℝ) :=
  ⟨fun i => w (idx i), by
    apply memℓp_gen
    have hs : Summable (fun i : I => w (idx i) ^ 2) := Summable.sum _ w_sq w_sq
    simpa [Real.norm_eq_abs, abs_of_nonneg (w_nonneg _)] using hs⟩

-- The nth block sends (u,v) to (wₙ(u-v), wₙ(u-v)).
private def coord (x : H) (i : I) : ℂ :=
  (w (idx i) : ℂ) * (x (.inl (idx i)) - x (.inr (idx i)))

private lemma coord_bound (x : H) (i : I) :
    ‖coord x i‖ ≤ ‖(((2 * ‖x‖) • envelope : ℓ²(I, ℝ)) i)‖ := by
  change ‖(w (idx i) : ℂ) * _‖ ≤ ‖(2 * ‖x‖) * w (idx i)‖
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (w_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (w_nonneg _)), mul_comm]
  apply mul_le_mul_of_nonneg_right _ (w_nonneg _)
  exact (norm_sub_le ..).trans (by
    have h₁ := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) x (.inl (idx i))
    have h₂ := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) x (.inr (idx i))
    linarith)

private def blockLinear : H →ₗ[ℂ] H where
  toFun x := ⟨coord x, (lp.memℓp ((2 * ‖x‖) • envelope)).mono' (coord_bound x)⟩
  map_add' x y := by
    apply lp.ext
    funext i
    change (w (idx i) : ℂ) * ((x _ + y _) - (x _ + y _)) = coord x i + coord y i
    unfold coord
    ring
  map_smul' c x := by
    apply lp.ext
    funext i
    change (w (idx i) : ℂ) * (c * x _ - c * x _) = c * coord x i
    unfold coord
    ring

private def op : H →L[ℂ] H :=
  blockLinear.mkContinuous (2 * ‖envelope‖) fun x => calc
    ‖blockLinear x‖ ≤ ‖(2 * ‖x‖) • envelope‖ :=
      lp.norm_mono (by norm_num) (coord_bound x)
    _ = (2 * ‖envelope‖) * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      ring

private lemma op_apply (x : H) (i : I) : op x i = coord x i := rfl

private lemma square_zero (x : H) : op (op x) = 0 := by
  apply lp.ext
  funext i
  simp [op_apply, coord, idx]

private lemma eigen_zero {μ : ℂ} (h : Module.End.HasEigenvalue op.toLinearMap μ) : μ = 0 := by
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  have he : op x = μ • x := hx.apply_eq_smul
  have hz := square_zero x
  rw [he, map_smul, he, smul_smul, smul_eq_zero] at hz
  exact mul_self_eq_zero.mp (hz.resolve_right hx.2)

private def basis : HilbertBasis I ℂ H := .ofRepr (.refl ℂ H)

private lemma basis_eq (i : I) : basis i = lp.single 2 i (1 : ℂ) := by
  exact (basis.repr_symm_single i).symm

private def pair (n : ℕ) : H :=
  lp.single 2 (.inl n) (w n : ℂ) + lp.single 2 (.inr n) (w n : ℂ)

private lemma op_inl (n : ℕ) : op (basis (.inl n)) = pair n := by
  apply lp.ext
  funext i
  rcases i with (k | k) <;> by_cases h : k = n <;>
    simp [op_apply, coord, basis_eq, idx, pair, lp.single_apply, h, Ne.symm, eq_comm]

private lemma op_inr (n : ℕ) : op (basis (.inr n)) = -pair n := by
  apply lp.ext
  funext i
  rcases i with (k | k) <;> by_cases h : k = n <;>
    simp [op_apply, coord, basis_eq, idx, pair, lp.single_apply, h, Ne.symm, eq_comm]

private lemma pair_bound (n : ℕ) : ‖pair n‖ ≤ 2 * w n := by
  apply (norm_add_le ..).trans
  simp [lp.norm_single, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (w_nonneg n),
    two_mul]

private lemma hs : Summable (fun i : I => ‖op (basis i)‖ ^ 2) := by
  have h : Summable (fun n => (2 * w n)^2) := by
    simpa only [mul_pow] using w_sq.mul_left (2^2)
  have h' : Summable (fun n => ‖pair n‖ ^ 2) :=
    h.of_nonneg_of_le (fun _ => sq_nonneg _) fun n =>
      pow_le_pow_left₀ (norm_nonneg _) (pair_bound n) 2
  apply Summable.sum
  · simpa [Function.comp_def, op_inl] using h'
  · simpa [Function.comp_def, op_inr] using h'

-- After the initial positive term, enumerate two children and then their negative parent.
private def order : ℕ → I
  | 0 => .inl 0
  | k+1 => if k % 3 = 2 then .inr (k / 3)
      else .inl (2 * (k / 3) + k % 3 + 1)

private def position : I → ℕ
  | .inl 0 => 0
  | .inl (n+1) => 3 * (n / 2) + n % 2 + 1
  | .inr n => 3 * n + 3

private def enumeration : ℕ ≃ I where
  toFun := order
  invFun := position
  left_inv := by
    rintro (_ | k)
    · rfl
    · simp only [order]
      split <;> simp only [position] <;> omega
  right_inv := by
    rintro ((_ | n) | n)
    · rfl
    · simp only [position, order]
      split
      · omega
      · congr 1
        omega
    · change order (3*n+2+1) = _
      simp only [order]
      split
      · congr 1
        omega
      · omega

private def reordered : HilbertBasis ℕ ℂ H :=
  HilbertBasis.mk (basis.orthonormal.comp enumeration enumeration.injective) (by
    rw [enumeration.surjective.range_comp, basis.dense_span])

private lemma reordered_apply (n : ℕ) : reordered n = basis (order n) := by
  simp [reordered, Function.comp_def, enumeration]

private def diagonal : I → ℝ := Sum.elim w (-w)

private lemma diagonal_eq (i : I) : inner ℂ (basis i) (op (basis i)) = (diagonal i : ℂ) := by
  rcases i with n | n
  · rw [op_inl, basis_eq, lp.inner_single_left]
    simp [pair, lp.single_apply, diagonal]
  · rw [op_inr, basis_eq, lp.inner_single_left]
    simp [pair, lp.single_apply, diagonal]

private def prefixSum (N : ℕ) := ∑ k ∈ Finset.range N, diagonal (order k)

private lemma prefix_succ (N : ℕ) : prefixSum (N+1) = prefixSum N + diagonal (order N) :=
  Finset.sum_range_succ _ _

private lemma left_child (n : ℕ) : diagonal (order (3*n+1)) = w (2*n+1) := by
  simp [order, diagonal, Nat.mul_comm 3 n]

private lemma right_child (n : ℕ) : diagonal (order (3*n+2)) = w (2*n+2) := by
  change diagonal (order ((3*n+1)+1)) = _
  have h₁ : (3*n+1)%3 = 1 := by omega
  have h₂ : (3*n+1)/3 = n := by omega
  simp [order, diagonal, h₁, h₂, Nat.add_assoc]

private lemma parent_term (n : ℕ) : diagonal (order (3*n+3)) = -w n := by
  change diagonal (order ((3*n+2)+1)) = _
  have h₁ : (3*n+2)%3 = 2 := by omega
  have h₂ : (3*n+2)/3 = n := by omega
  simp [order, diagonal, h₁, h₂]

private lemma completed (n : ℕ) : prefixSum (3*n+1) = w 0 := by
  induction n with
  | zero => simp [prefixSum, diagonal, order]
  | succ n ih =>
    change prefixSum (((3*n+1+1)+1)+1) = _
    rw [prefix_succ, prefix_succ (3*n+1+1), prefix_succ (3*n+1),
      ih, left_child, right_child, parent_term]
    linarith [w_children n]

private lemma trace_limit : Tendsto prefixSum atTop (𝓝 (w 0)) := by
  have hw : Tendsto w atTop (𝓝 0) :=
    squeeze_zero w_nonneg w_le tendsto_one_div_add_atTop_nhds_zero_nat
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hw ε hε
  refine ⟨3*K+1, fun m hm => ?_⟩
  let k := (m-1)/3
  have hk : K ≤ k := by dsimp [k]; omega
  have hsmall := hK k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (w_nonneg _)] at hsmall
  have cases_m : m = 3*k+1 ∨ m = 3*k+2 ∨ m = 3*k+3 := by dsimp [k]; omega
  rcases cases_m with he | he | he
  · rw [he, completed, dist_self]
    exact hε
  · rw [he, prefix_succ (3*k+1), completed, left_child, Real.dist_eq,
      add_sub_cancel_left, abs_of_nonneg (w_nonneg _)]
    linarith [w_children k, w_nonneg (2*k+2)]
  · rw [he, prefix_succ (3*k+2), prefix_succ (3*k+1), completed, left_child,
      right_child, add_assoc, w_children, Real.dist_eq, add_sub_cancel_left,
      abs_of_nonneg (w_nonneg _)]
    exact hsmall

private lemma disprove : ¬ (type_of% @OMA.S_mo_375301.main) := by
  intro claim
  have hhs : Summable (fun n => ‖op (reordered n)‖ ^ 2) := by
    simpa [reordered_apply, Function.comp_def, enumeration] using
      hs.comp_injective enumeration.injective
  have ht : Tendsto (fun N => ∑ n ∈ Finset.range N, inner ℂ (reordered n) (op (reordered n)))
      atTop (𝓝 (w 0 : ℂ)) := by
    simpa [prefixSum, reordered_apply, diagonal_eq, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto (w 0)).comp trace_limit
  obtain ⟨a, ha, _, hsum⟩ := claim H op reordered (w 0 : ℂ) hhs ht
  have hz (n : ℕ) : a n = 0 := (ha n).elim id eigen_zero
  simp only [hz, Finset.sum_const_zero] at hsum
  have hz' : (w 0 : ℂ) = 0 := tendsto_nhds_unique hsum tendsto_const_nhds
  have hpos : 0 < w 0 := by
    apply Real.log_pos
    norm_num
  exact hpos.ne' (Complex.ofReal_eq_zero.mp hz')

end

end LidskiiCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_375301.main) :=
  LidskiiCounterexample.disprove
