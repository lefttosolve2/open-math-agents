import OMAStatements.S_mo_131616
open OMA.S_mo_131616
namespace OMAAux_S_mo_131616
open Filter
theorem main_aux :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ),
      (∀ i j, 0 < A i j) → (∀ i j, A i j = A j i) → (∀ i, 0 < b i) →
      ∃ y : Fin n → ℝ, (∀ z, energy A b y ≤ energy A b z) ∧
        ∀ i, (∑ j, A i j * Real.exp (y i) * Real.exp (y j)) = b i  := by
  intro n A b hA hsym hb
  have hcont : Continuous (OMA.S_mo_131616.energy A b) := by
    unfold OMA.S_mo_131616.energy
    fun_prop
  set g : Fin n → ℝ → ℝ := fun i t => A i i / 2 * Real.exp (2 * t) - b i * t with hg
  have hlower : ∀ y : Fin n → ℝ, ∑ i, g i (y i) ≤ OMA.S_mo_131616.energy A b y := by
    intro y
    unfold OMA.S_mo_131616.energy
    have h1 : ∑ i, A i i * Real.exp (2 * y i) ≤ ∑ i, ∑ j, A i j * Real.exp (y i + y j) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [two_mul]
      exact Finset.single_le_sum (f := fun j => A i j * Real.exp (y i + y j))
        (fun j _ => (mul_pos (hA i j) (Real.exp_pos _)).le) (Finset.mem_univ i)
    have h2 : ∑ i, g i (y i) = (∑ i, A i i * Real.exp (2 * y i)) / 2 - ∑ i, b i * y i := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [hg]; ring
    rw [h2]
    linarith
  have hco : ∀ (i : Fin n) (M : ℝ), ∃ R : ℝ, ∀ t : ℝ, R < |t| → M < g i t := by
    intro i M
    have ha : 0 < A i i := hA i i
    have hbi := hb i
    refine ⟨max (|M| / b i) (max ((|M| + b i * b i / A i i + 1) / b i + 2 * b i / A i i) 0), fun t ht => ?_⟩
    have h1 : |M| / b i < |t| := lt_of_le_of_lt (le_max_left _ _) ht
    have h2 : (|M| + b i * b i / A i i + 1) / b i + 2 * b i / A i i < |t| :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) ht
    have hM : M ≤ |M| := le_abs_self M
    simp only [hg]
    rcases le_or_gt t 0 with htn | htp
    · rw [abs_of_nonpos htn, div_lt_iff₀ hbi] at h1
      have := mul_pos (half_pos ha) (Real.exp_pos (2 * t))
      nlinarith
    · rw [abs_of_pos htp] at h2
      have he : 1 + 2 * t + (2 * t) ^ 2 / 2 ≤ Real.exp (2 * t) :=
        Real.quadratic_le_exp_of_nonneg (by linarith)
      have h3 : A i i / 2 * (1 + 2 * t + (2 * t) ^ 2 / 2) ≤ A i i / 2 * Real.exp (2 * t) :=
        mul_le_mul_of_nonneg_left he (half_pos ha).le
      have hq : 2 * b i / A i i < t := by
        have : 0 ≤ (|M| + b i * b i / A i i + 1) / b i := by
          have : 0 ≤ b i * b i / A i i := div_nonneg (mul_nonneg hbi.le hbi.le) ha.le
          exact div_nonneg (by positivity) hbi.le
        linarith
      have hq2 : 2 * b i < t * A i i := by rwa [div_lt_iff₀ ha] at hq
      have hr : (|M| + b i * b i / A i i + 1) / b i < t := by
        have : 0 ≤ 2 * b i / A i i := div_nonneg (by linarith) ha.le
        linarith
      have hr2 : |M| + b i * b i / A i i + 1 < t * b i := by rwa [div_lt_iff₀ hbi] at hr
      have hbb : 0 ≤ b i * b i / A i i := div_nonneg (mul_nonneg hbi.le hbi.le) ha.le
      have h4 : 2 * b i * t ≤ A i i * t ^ 2 := by nlinarith
      nlinarith
  have hmin : ∀ (i : Fin n), ∃ m : ℝ, ∀ t, m ≤ g i t := by
    intro i
    have hc : Continuous (g i) := by
      simp only [hg]
      fun_prop
    obtain ⟨R, hR⟩ := hco i (g i 0)
    have hev : ∀ᶠ t in cocompact ℝ, g i 0 ≤ g i t := by
      have : ∀ᶠ t : ℝ in cocompact ℝ, R < |t| := by
        have h := tendsto_norm_cocompact_atTop (E := ℝ)
        exact (h.eventually_gt_atTop R).mono fun t ht => by simpa [Real.norm_eq_abs] using ht
      exact this.mono fun t ht => (hR t ht).le
    obtain ⟨t0, ht0⟩ := hc.exists_forall_le' 0 hev
    exact ⟨g i t0, ht0⟩
  choose lo hlo using hmin
  have hev : ∀ᶠ y in cocompact (Fin n → ℝ), OMA.S_mo_131616.energy A b 0 ≤ OMA.S_mo_131616.energy A b y := by
    set E0 := OMA.S_mo_131616.energy A b 0 with hE0
    choose R hR using fun i => hco i (E0 - ∑ j ∈ Finset.univ.erase i, lo j)
    set Rmax : ℝ := ∑ i, |R i| with hRmax
    have : ∀ᶠ y : Fin n → ℝ in cocompact (Fin n → ℝ), Rmax < ‖y‖ :=
      (tendsto_norm_cocompact_atTop (E := Fin n → ℝ)).eventually_gt_atTop Rmax
    refine this.mono fun y hy => ?_
    have hR0 : 0 ≤ Rmax := Finset.sum_nonneg fun i _ => abs_nonneg _
    have : ∃ i, Rmax < |y i| := by
      by_contra hcon
      have : ‖y‖ ≤ Rmax := (pi_norm_le_iff_of_nonneg hR0).2 fun i => by
        rw [Real.norm_eq_abs]
        exact not_lt.1 fun h => hcon ⟨i, h⟩
      linarith
    obtain ⟨i, hi⟩ := this
    have hRi : R i < |y i| := by
      refine lt_of_le_of_lt ((le_abs_self _).trans ?_) hi
      exact Finset.single_le_sum (f := fun j => |R j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h1 := hR i (y i) hRi
    have h2 : ∑ j ∈ Finset.univ.erase i, lo j ≤ ∑ j ∈ Finset.univ.erase i, g j (y j) :=
      Finset.sum_le_sum fun j _ => hlo j (y j)
    have h3 := Finset.add_sum_erase Finset.univ (fun j => g j (y j)) (Finset.mem_univ i)
    have h4 := hlower y
    linarith
  obtain ⟨y, hy⟩ := hcont.exists_forall_le' 0 hev
  refine ⟨y, hy, fun k => ?_⟩
  set φ : ℝ → ℝ := fun t => OMA.S_mo_131616.energy A b (Function.update y k t) with hφ
  have hmin' : IsLocalMin φ (y k) := by
    refine Filter.Eventually.of_forall fun t => ?_
    simp only [hφ, Function.update_eq_self]
    exact hy _
  have hcoord : ∀ i : Fin n, HasDerivAt (fun t => Function.update y k t i) (if i = k then 1 else 0) (y k) := by
    intro i
    by_cases h : i = k
    · subst h
      simp only [Function.update_self, if_true]
      exact hasDerivAt_id (y i)
    · simp only [Function.update_of_ne h, if_neg h]
      exact hasDerivAt_const _ _
  have hder : HasDerivAt φ ((∑ i, ∑ j, A i j * (Real.exp (y i + y j)
      * ((if i = k then 1 else 0) + (if j = k then 1 else 0)))) / 2
      - ∑ i, b i * (if i = k then 1 else 0)) (y k) := by
    simp only [hφ]
    unfold OMA.S_mo_131616.energy
    refine ((HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_).div_const 2).sub
      (HasDerivAt.fun_sum fun i _ => (hcoord i).const_mul (b i))
    have h := ((hcoord i).add (hcoord j)).exp.const_mul (A i j)
    simpa [Function.update_eq_self] using h
  have h0 := hmin'.hasDerivAt_eq_zero hder
  have e1 : (∑ i, ∑ j, A i j * (Real.exp (y i + y j)
      * ((if i = k then (1 : ℝ) else 0) + (if j = k then 1 else 0))))
      = 2 * ∑ j, A k j * Real.exp (y k) * Real.exp (y j) := by
    have a1 : (∑ i, ∑ j, A i j * Real.exp (y i + y j) * (if i = k then (1 : ℝ) else 0))
        = ∑ j, A k j * Real.exp (y k + y j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [mul_ite]
    have a2 : (∑ i, ∑ j, A i j * Real.exp (y i + y j) * (if j = k then (1 : ℝ) else 0))
        = ∑ j, A k j * Real.exp (y k + y j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_ite, hsym i k, add_comm (y i)]
    have a3 : ∀ i j : Fin n, A i j * (Real.exp (y i + y j)
        * ((if i = k then (1 : ℝ) else 0) + (if j = k then 1 else 0)))
        = A i j * Real.exp (y i + y j) * (if i = k then (1 : ℝ) else 0)
          + A i j * Real.exp (y i + y j) * (if j = k then (1 : ℝ) else 0) := fun i j => by ring
    simp only [a3, Finset.sum_add_distrib]
    rw [a1, a2, two_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ => by rw [Real.exp_add, mul_assoc]
  have e2 : (∑ i, b i * (if i = k then (1 : ℝ) else 0)) = b k := by
    simp [mul_ite]
  rw [e1, e2] at h0
  linarith
end OMAAux_S_mo_131616

theorem OMA.solution : type_of% @OMA.S_mo_131616.main := by exact @OMAAux_S_mo_131616.main_aux
