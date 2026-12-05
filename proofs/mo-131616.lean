import OMAStatements.S_mo_131616
import Mathlib

-- Scalar coercivity bound: a exp(2t) - b t dominates b |t| up to a constant.
theorem mo131616_scalar (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    b * |t| - b ^ 2 / (2 * a) ≤ a * Real.exp (2 * t) - b * t := by
  have hC : 0 ≤ b ^ 2 / (2 * a) := by positivity
  rcases le_total t 0 with ht | ht
  · rw [abs_of_nonpos ht]
    have : 0 ≤ a * Real.exp (2 * t) := by positivity
    linarith
  · rw [abs_of_nonneg ht]
    have h1 : 1 + 2 * t + (2 * t) ^ 2 / 2 ≤ Real.exp (2 * t) :=
      Real.quadratic_le_exp_of_nonneg (by linarith)
    have h2 : a * (1 + 2 * t + (2 * t) ^ 2 / 2) ≤ a * Real.exp (2 * t) :=
      mul_le_mul_of_nonneg_left h1 ha.le
    have h3 : 2 * b * t - 2 * a * t ^ 2 ≤ b ^ 2 / (2 * a) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * a)]
      nlinarith [sq_nonneg (2 * a * t - b)]
    have h4 : 0 ≤ a * t := mul_nonneg ha.le ht
    nlinarith

-- Lower bound for the energy by a sum of coercive one-variable terms.
theorem mo131616_lower {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (hA : ∀ i j, 0 < A i j) (hb : ∀ i, 0 < b i) (z : Fin n → ℝ) :
    ∑ i, (b i * |z i| - b i ^ 2 / (2 * (A i i / 2))) ≤ OMA.S_mo_131616.energy A b z := by
  unfold OMA.S_mo_131616.energy
  have h1 : ∀ i, A i i * Real.exp (2 * z i) ≤ ∑ j, A i j * Real.exp (z i + z j) := by
    intro i
    have h := Finset.single_le_sum (f := fun j => A i j * Real.exp (z i + z j))
      (s := Finset.univ)
      (fun j _ => (mul_pos (hA i j) (Real.exp_pos _)).le) (Finset.mem_univ i)
    have e : A i i * Real.exp (2 * z i) = A i i * Real.exp (z i + z i) := by
      rw [two_mul]
    rw [e]
    exact h
  have h2 : ∑ i, A i i * Real.exp (2 * z i) ≤ ∑ i, ∑ j, A i j * Real.exp (z i + z j) :=
    Finset.sum_le_sum (fun i _ => h1 i)
  have h3 : ∑ i, (b i * |z i| - b i ^ 2 / (2 * (A i i / 2)))
      ≤ ∑ i, (A i i / 2 * Real.exp (2 * z i) - b i * z i) :=
    Finset.sum_le_sum (fun i _ =>
      mo131616_scalar (A i i / 2) (b i) (z i) (half_pos (hA i i)) (hb i))
  have h4 : ∑ i, (A i i / 2 * Real.exp (2 * z i) - b i * z i)
      = (∑ i, A i i * Real.exp (2 * z i)) / 2 - ∑ i, b i * z i := by
    rw [Finset.sum_sub_distrib, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith

-- Derivative of the energy along the line y + t d at t = 0.
theorem mo131616_deriv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b y d : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => OMA.S_mo_131616.energy A b (fun i => y i + t * d i))
      ((∑ i, ∑ j, A i j * Real.exp (y i + y j) * (d i + d j)) / 2 - ∑ i, b i * d i) 0 := by
  unfold OMA.S_mo_131616.energy
  have hlin : ∀ i, HasDerivAt (fun t : ℝ => y i + t * d i) (d i) 0 := by
    intro i
    exact (hasDerivAt_mul_const (d i)).const_add (y i)
  have h1 : ∀ i j, HasDerivAt
      (fun t : ℝ => A i j * Real.exp ((y i + t * d i) + (y j + t * d j)))
      (A i j * Real.exp (y i + y j) * (d i + d j)) 0 := by
    intro i j
    have h := (((hlin i).add (hlin j)).exp).const_mul (A i j)
    have h' : HasDerivAt
        (fun t : ℝ => A i j * Real.exp ((y i + t * d i) + (y j + t * d j)))
        (A i j * (Real.exp ((y i + 0 * d i) + (y j + 0 * d j)) * (d i + d j))) 0 := h
    refine h'.congr_deriv ?_
    simp only [zero_mul, add_zero]
    ring
  have h2 : HasDerivAt
      (fun t : ℝ => ∑ i, ∑ j, A i j * Real.exp ((y i + t * d i) + (y j + t * d j)))
      (∑ i, ∑ j, A i j * Real.exp (y i + y j) * (d i + d j)) 0 :=
    HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j _ => h1 i j))
  have h3 : HasDerivAt (fun t : ℝ => ∑ i, b i * (y i + t * d i)) (∑ i, b i * d i) 0 :=
    HasDerivAt.fun_sum (fun i _ => (hlin i).const_mul (b i))
  exact (h2.div_const 2).sub h3

theorem OMA.solution : type_of% @OMA.S_mo_131616.main := by
  intro n A b hA hsym hb
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ∑ i, b i ^ 2 / (2 * (A i i / 2)) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    apply Finset.sum_nonneg
    intro i _
    have h1 := hA i i
    have h2 := hb i
    positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |OMA.S_mo_131616.energy A b 0| + C := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    positivity
  have hK : IsCompact (Set.pi Set.univ (fun i : Fin n => Set.Icc (-(M / b i)) (M / b i))) :=
    isCompact_univ_pi (fun i => isCompact_Icc)
  have h0K : (0 : Fin n → ℝ) ∈ Set.pi Set.univ (fun i : Fin n => Set.Icc (-(M / b i)) (M / b i)) := by
    intro i _
    have : 0 ≤ M / b i := div_nonneg hM0 (hb i).le
    simp only [Pi.zero_apply, Set.mem_Icc]
    constructor <;> linarith
  have hcont : Continuous (OMA.S_mo_131616.energy A b) := by
    unfold OMA.S_mo_131616.energy
    fun_prop
  obtain ⟨y, hyK, hy⟩ := hK.exists_isMinOn ⟨0, h0K⟩ hcont.continuousOn
  have hmin : ∀ z, OMA.S_mo_131616.energy A b y ≤ OMA.S_mo_131616.energy A b z := by
    intro z
    by_cases hz : z ∈ Set.pi Set.univ (fun i : Fin n => Set.Icc (-(M / b i)) (M / b i))
    · exact isMinOn_iff.mp hy z hz
    · have hz' : ∃ k, M / b k < |z k| := by
        by_contra hcon
        apply hz
        intro i _
        exact abs_le.mp (not_lt.mp (fun h => hcon ⟨i, h⟩))
      obtain ⟨k, hk⟩ := hz'
      have h1 : M < b k * |z k| := by
        rw [div_lt_iff₀ (hb k)] at hk
        linarith
      have h2 := mo131616_lower A b hA hb z
      have h3 : b k * |z k| - C ≤ ∑ i, (b i * |z i| - b i ^ 2 / (2 * (A i i / 2))) := by
        rw [Finset.sum_sub_distrib, ← hC]
        have h6 : b k * |z k| ≤ ∑ i, b i * |z i| :=
          Finset.single_le_sum (f := fun i => b i * |z i|) (s := Finset.univ)
            (fun i _ => mul_nonneg (hb i).le (abs_nonneg _)) (Finset.mem_univ k)
        linarith
      have h4 : OMA.S_mo_131616.energy A b y ≤ OMA.S_mo_131616.energy A b 0 :=
        isMinOn_iff.mp hy 0 h0K
      have h5 := le_abs_self (OMA.S_mo_131616.energy A b 0)
      linarith
  refine ⟨y, hmin, ?_⟩
  intro k
  obtain ⟨d, hd⟩ : ∃ d : Fin n → ℝ, ∀ i, d i = if i = k then 1 else 0 := ⟨_, fun _ => rfl⟩
  have hder := mo131616_deriv A b y d
  have hloc : IsLocalMin
      (fun t : ℝ => OMA.S_mo_131616.energy A b (fun i => y i + t * d i)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have e : (fun i => y i + (0 : ℝ) * d i) = y := by
      funext i
      simp
    show OMA.S_mo_131616.energy A b (fun i => y i + (0 : ℝ) * d i)
      ≤ OMA.S_mo_131616.energy A b (fun i => y i + t * d i)
    rw [e]
    exact hmin _
  have hzero := hloc.hasDerivAt_eq_zero hder
  have e1 : ∑ i, b i * d i = b k := by
    simp [hd]
  have e3 : ∑ i, ∑ j, A i j * Real.exp (y i + y j) * d i
      = ∑ j, A k j * Real.exp (y k) * Real.exp (y j) := by
    rw [Finset.sum_eq_single k]
    · apply Finset.sum_congr rfl
      intro j _
      rw [hd k, if_pos rfl, Real.exp_add]
      ring
    · intro i _ hik
      apply Finset.sum_eq_zero
      intro j _
      rw [hd i, if_neg hik]
      ring
    · intro h
      exact absurd (Finset.mem_univ k) h
  have e4 : ∑ i, ∑ j, A i j * Real.exp (y i + y j) * d j
      = ∑ j, A k j * Real.exp (y k) * Real.exp (y j) := by
    simp only [hd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym j k, Real.exp_add]
    ring
  have e2 : ∑ i, ∑ j, A i j * Real.exp (y i + y j) * (d i + d j)
      = 2 * ∑ j, A k j * Real.exp (y k) * Real.exp (y j) := by
    simp only [mul_add, Finset.sum_add_distrib, e3, e4]
    ring
  rw [e1, e2] at hzero
  linarith
