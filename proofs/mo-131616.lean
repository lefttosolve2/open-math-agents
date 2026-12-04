import OMAStatements.S_mo_131616

-- Problem: how to solve this multivariate quadratic equation?
-- Upstream: formal-conjectures statements/mo-131616.lean:0 (declaration OMA.S_mo_131616.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Coercivity: dropping the positive off-diagonal terms, `E(y) ≥ Σᵢ gᵢ(yᵢ)` with
`gᵢ(t) = (Aᵢᵢ/2) e^{2t} - bᵢ t ≥ -bᵢ²/(2Aᵢᵢ)`, and each `gᵢ → ∞` along `cocompact ℝ`
(`≥ -bᵢ t` at `-∞`, `≥ eᵗ((Aᵢᵢ/2)eᵗ - bᵢ)` at `+∞`). Hence `E → ∞` along
`cocompact (Fin n → ℝ) = coprodᵢ cocompact`, and the continuous `E` has a global minimizer.
At the minimizer, `t ↦ E(y + t eᵢ)` has a local minimum at `0`; its derivative there is
`Σⱼ Aᵢⱼ e^{yᵢ+yⱼ} - bᵢ` (using the symmetry of `A`), which must vanish.
-/

namespace OMA.MO131616
open OMA.S_mo_131616 Filter Topology

lemma g_tendsto (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t : ℝ => a * Real.exp (t + t) - b * t) (cocompact ℝ) atTop := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  constructor
  · have h1 : Tendsto (fun t : ℝ => b * -t) atBot atTop :=
      tendsto_neg_atBot_atTop.const_mul_atTop hb
    refine tendsto_atTop_mono (fun t => ?_) h1
    have := Real.exp_pos (t + t)
    nlinarith
  · have h2 : Tendsto (fun t : ℝ => a * Real.exp t + -b) atTop atTop :=
      tendsto_atTop_add_const_right _ (-b) (Real.tendsto_exp_atTop.const_mul_atTop ha)
    have h3 : Tendsto (fun t : ℝ => Real.exp t * (a * Real.exp t + -b)) atTop atTop :=
      Real.tendsto_exp_atTop.atTop_mul_atTop₀ h2
    refine tendsto_atTop_mono (fun t => ?_) h3
    have he : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    rw [Real.exp_add]
    nlinarith

lemma g_lower (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    -(b^2 / (4*a)) ≤ a * Real.exp (t + t) - b * t := by
  have he : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  rw [Real.exp_add]
  have hu := Real.exp_pos t
  have key : 0 ≤ a * (Real.exp t - b/(2*a))^2 := by positivity
  have e : a * (Real.exp t - b/(2*a))^2 =
      a * (Real.exp t * Real.exp t) - b * Real.exp t + b^2/(4*a) := by
    field_simp; ring
  nlinarith

lemma E_ge_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b y : Fin n → ℝ)
    (hA : ∀ i j, 0 < A i j) :
    ∑ i, (A i i / 2 * Real.exp (y i + y i) - b i * y i) ≤ energy A b y := by
  unfold energy
  have h1 : ∑ i, A i i * Real.exp (y i + y i) ≤ ∑ i, ∑ j, A i j * Real.exp (y i + y j) := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum (f := fun j => A i j * Real.exp (y i + y j))
      (fun j _ => (mul_pos (hA i j) (Real.exp_pos _)).le) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib]
  have h2 : ∑ i, A i i / 2 * Real.exp (y i + y i) = (∑ i, A i i * Real.exp (y i + y i)) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2]
  linarith

lemma E_ge_coord {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b y : Fin n → ℝ)
    (hA : ∀ i j, 0 < A i j) (hb : ∀ i, 0 < b i) (k : Fin n) :
    (A k k / 2 * Real.exp (y k + y k) - b k * y k) +
      ∑ i ∈ Finset.univ.erase k, -(b i ^ 2 / (4 * (A i i / 2))) ≤ energy A b y := by
  refine le_trans ?_ (E_ge_diag A b y hA)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  gcongr with i _
  exact g_lower _ _ _ (by linarith [hA i i]) (hb i)

lemma E_tendsto {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (hA : ∀ i j, 0 < A i j) (hb : ∀ i, 0 < b i) :
    Tendsto (energy A b) (cocompact (Fin n → ℝ)) atTop := by
  rw [← Filter.coprodᵢ_cocompact]
  simp only [Filter.coprodᵢ, tendsto_iSup]
  intro k
  have hg := g_tendsto (A k k / 2) (b k) (by linarith [hA k k]) (hb k)
  have hc : Tendsto (fun y : Fin n → ℝ => A k k / 2 * Real.exp (y k + y k) - b k * y k)
      (comap (Function.eval k) (cocompact ℝ)) atTop := hg.comp tendsto_comap
  have h2 : Tendsto (fun y : Fin n → ℝ => (A k k / 2 * Real.exp (y k + y k) - b k * y k) +
      ∑ i ∈ Finset.univ.erase k, -(b i ^ 2 / (4 * (A i i / 2))))
      (comap (Function.eval k) (cocompact ℝ)) atTop :=
    tendsto_atTop_add_const_right _ _ hc
  exact tendsto_atTop_mono (fun y => E_ge_coord A b y hA hb k) h2

lemma energy_continuous {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Continuous (energy A b) := by
  unfold energy
  fun_prop

lemma stationary {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b y : Fin n → ℝ)
    (hmin : ∀ z, energy A b y ≤ energy A b z) (hsym : ∀ i j, A i j = A j i) (i : Fin n) :
    ∑ j, A i j * Real.exp (y i) * Real.exp (y j) = b i := by
  set e : Fin n → ℝ := Pi.single i 1 with he
  set φ : ℝ → ℝ := fun t => (∑ k, ∑ l, A k l * Real.exp ((y k + y l) + t * (e k + e l))) / 2 -
      ∑ k, b k * (y k + t * e k) with hφdef
  have hφ : ∀ t : ℝ, energy A b (y + t • e) = φ t := by
    intro t
    simp only [energy, hφdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : ∀ k l, A k l * Real.exp (y k + t * e k + (y l + t * e l)) =
        A k l * Real.exp ((y k + y l) + t * (e k + e l)) := by
      intro k l; congr 2; ring
    simp only [h1]
  have hd : HasDerivAt φ
      ((∑ k, ∑ l, A k l * (Real.exp (y k + y l) * (e k + e l))) / 2 - ∑ k, b k * e k) 0 := by
    have h1 : ∀ k l, HasDerivAt (fun t : ℝ => A k l * Real.exp ((y k + y l) + t * (e k + e l)))
        (A k l * (Real.exp (y k + y l) * (e k + e l))) 0 := by
      intro k l
      have h0 : HasDerivAt (fun t : ℝ => (y k + y l) + t * (e k + e l)) (e k + e l) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const (e k + e l)).const_add (y k + y l)
      have h4 := (h0.exp).const_mul (A k l)
      simpa using h4
    have h2 : HasDerivAt (fun t : ℝ => ∑ k, ∑ l, A k l * Real.exp ((y k + y l) + t * (e k + e l)))
        (∑ k, ∑ l, A k l * (Real.exp (y k + y l) * (e k + e l))) 0 := by
      apply HasDerivAt.fun_sum
      intro k _
      apply HasDerivAt.fun_sum
      intro l _
      exact h1 k l
    have h3 : HasDerivAt (fun t : ℝ => ∑ k, b k * (y k + t * e k)) (∑ k, b k * e k) 0 := by
      apply HasDerivAt.fun_sum
      intro k _
      have h0 : HasDerivAt (fun t : ℝ => y k + t * e k) (e k) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const (e k)).const_add (y k)
      simpa using h0.const_mul (b k)
    exact (h2.div_const 2).sub h3
  have hloc : IsLocalMin φ 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    rw [← hφ t, ← hφ 0, zero_smul, add_zero]
    exact hmin _
  have hD := hloc.hasDerivAt_eq_zero hd
  have hb : ∑ k, b k * e k = b i := by simp [he, Pi.single_apply]
  have hsplit : ∀ k l, A k l * (Real.exp (y k + y l) * (e k + e l)) =
      (A k l * Real.exp (y k + y l)) * e k + (A k l * Real.exp (y k + y l)) * e l := by
    intro k l; ring
  have hS1 : ∑ k, ∑ l, (A k l * Real.exp (y k + y l)) * e k = ∑ l, A i l * Real.exp (y i + y l) := by
    simp_rw [← Finset.sum_mul]
    simp [he, Pi.single_apply]
  have hS2 : ∑ k, ∑ l, (A k l * Real.exp (y k + y l)) * e l = ∑ l, A i l * Real.exp (y i + y l) := by
    have : ∀ k, ∑ l, (A k l * Real.exp (y k + y l)) * e l = A k i * Real.exp (y k + y i) := by
      intro k
      simp [he, Pi.single_apply]
    simp_rw [this]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hsym l i, add_comm (y l)]
  simp_rw [hsplit, Finset.sum_add_distrib] at hD
  rw [hS1, hS2, hb] at hD
  have : ∑ j, A i j * Real.exp (y i) * Real.exp (y j) = ∑ l, A i l * Real.exp (y i + y l) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Real.exp_add]; ring
  rw [this]
  linarith

theorem solution_main' : type_of% @OMA.S_mo_131616.main := by
  intro n A b hA hsym hb
  obtain ⟨y, hy⟩ := (energy_continuous A b).exists_forall_le (E_tendsto A b hA hb)
  exact ⟨y, hy, fun i => stationary A b y hy hsym i⟩

end OMA.MO131616

theorem OMA.solution : type_of% @OMA.S_mo_131616.main := OMA.MO131616.solution_main'
