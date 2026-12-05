import OMAReductions.R_OpenQuantumProblem35_ame_11_3_open_R1

/-!
For a trace-one reduced density matrix on a subsystem of dimension D,
its purity minus 1/D is the sum of the squared distances of its entries
from those of the maximally mixed matrix. Equality therefore determines
every entry, including off-diagonal entries.
-/

open OpenQuantumProblem35

private def joinConfig {n m d : ℕ} (hm : m ≤ n) :
    Config m d × Config (n - m) d ≃ Config n d where
  toFun p := combineFirst m hm p.1 p.2
  invFun x := (x ∘ leftIndex hm, x ∘ rightIndex hm)
  left_inv p :=
    Prod.ext (funext (combineFirst_leftIndex hm p.1 p.2))
      (funext (combineFirst_rightIndex hm p.1 p.2))
  right_inv x := by
    funext j
    simp only [combineFirst, Function.comp_apply]
    split_ifs with hj
    · rfl
    · congr 1
      apply Fin.ext
      change m + (j.val - m) = j.val
      omega

private theorem trace_real {n d m : ℕ} (hm : m ≤ n) (ψ : StateVector n d)
    (hψ : IsNormalized ψ) :
    (∑ x : Config m d, (reducedDensityFirst m hm ψ x x).re) = 1 := by
  rw [isNormalized_iff_norm_sq_eq_one, EuclideanSpace.norm_sq_eq] at hψ
  calc
    _ = ∑ x : Config m d, ∑ z : Config (n-m) d,
        ‖ψ (combineFirst m hm x z)‖ ^ 2 := by
          simp only [reducedDensityFirst, Complex.re_sum, Complex.star_def,
            Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    _ = ∑ t : Config m d × Config (n-m) d,
        ‖ψ (combineFirst m hm t.1 t.2)‖ ^ 2 :=
          (Fintype.sum_prod_type (fun t : Config m d × Config (n-m) d =>
            ‖ψ (combineFirst m hm t.1 t.2)‖ ^ 2)).symm
    _ = ∑ x : Config n d, ‖ψ x‖ ^ 2 :=
          (joinConfig (d := d) hm).sum_comp (fun x => ‖ψ x‖ ^ 2)
    _ = 1 := hψ

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_11_3_open_R1.H2 := by
  classical
  intro n d m hd hm ψ hψ
  let ρ := reducedDensityFirst m hm ψ
  let D : ℝ := (d : ℝ) ^ m
  let c : ℝ := D⁻¹
  have hD : 0 < D := pow_pos (by exact_mod_cast (show 0 < d by omega)) _
  have hDc : D * c = 1 := mul_inv_cancel₀ hD.ne'
  have hcard : (Fintype.card (Config m d) : ℝ) = D := by simp [D]
  have htr : (∑ x : Config m d, (ρ x x).re) = 1 := trace_real hm ψ hψ
  let err (x y : Config m d) : ℝ :=
    ‖ρ x y - (if x = y then (c : ℂ) else 0)‖ ^ 2
  have herr (x y : Config m d) :
      err x y = ‖ρ x y‖ ^ 2 + (if y = x then c^2 - 2*c*(ρ x x).re else 0) := by
    by_cases h : x = y
    · subst y
      simp only [err, if_true, Complex.sq_norm, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      ring
    · simp [err, h, Ne.symm h]
  have hidentity :
      (∑ x : Config m d, ∑ y : Config m d, err x y) =
        (∑ x : Config m d, ∑ y : Config m d, ‖ρ x y‖ ^ 2) - c := by
    simp_rw [herr, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, htr, hcard]
    nlinarith [congrArg (fun t : ℝ => t*c) hDc]
  have nonneg (x y : Config m d) : 0 ≤ err x y := sq_nonneg _
  have row (x : Config m d) : 0 ≤ ∑ y, err x y := Finset.sum_nonneg fun y _ => nonneg x y
  have total : 0 ≤ ∑ x, ∑ y, err x y := Finset.sum_nonneg fun x _ => row x
  change c ≤ _ ∧ (_ ≤ c → _)
  constructor
  · linarith only [hidentity, total]
  · intro hup
    have hzero : (∑ x, ∑ y, err x y) = 0 := by
      change (∑ x, ∑ y, ‖ρ x y‖ ^ 2) ≤ c at hup
      linarith only [hidentity, total, hup]
    change ρ = maximallyMixed m d
    ext x y : 1
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => row x)).mp hzero x (Finset.mem_univ x)
    have hentry := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => nonneg x y)).mp hrow y (Finset.mem_univ y)
    have heq : ρ x y = (if x = y then (c : ℂ) else 0) := by
      exact sub_eq_zero.mp (norm_eq_zero.mp ((sq_eq_zero_iff).mp hentry))
    rw [heq, maximallyMixed_apply]
    simp [c, D]
