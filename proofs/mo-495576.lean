import OMAStatements.S_mo_495576
open Set Filter
open scoped Topology
namespace OMA.Whitney495576
noncomputable def d (n : ℕ) : ℝ := (1/2)^n
lemma d_pos (n : ℕ) : 0 < d n := by unfold d; positivity
lemma d_ne (n : ℕ) : d n ≠ 0 := (d_pos n).ne'
lemma d_tendsto : Tendsto d atTop (𝓝 0) := by
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
def A : Set ℝ := insert 0 (range d)
lemma A_closed : IsClosed A := d_tendsto.isCompact_insert_range.isClosed
lemma separation {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    |x| ≤ 2*|x-y| := by
  rcases hx with rfl | ⟨n, rfl⟩
  · simp
  rcases hy with rfl | ⟨m, rfl⟩
  · simpa using (mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) (abs_nonneg (d n)))
  rcases lt_trichotomy n m with hnm | rfl | hmn
  · have h : d m ≤ d n / 2 := by
      have hp := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) ≤ 1) (by omega : n+1 ≤ m)
      simpa [d, pow_succ, div_eq_mul_inv] using hp
    rw [abs_of_pos (d_pos n), abs_of_nonneg (by linarith [d_pos n] : 0 ≤ d n-d m)]
    linarith
  · exact (hne rfl).elim
  · have h : d n ≤ d m / 2 := by
      have hp := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) ≤ 1) (by omega : m+1 ≤ n)
      simpa [d, pow_succ, div_eq_mul_inv] using hp
    rw [abs_of_pos (d_pos n), abs_of_nonpos (by linarith [d_pos m] : d n-d m ≤ 0)]
    linarith [d_pos n]
lemma no_extension (g : ℝ → ℝ) (hg : ContDiff ℝ ⊤ g)
    (hg0 : g 0 = 0) (hgd0 : deriv g 0 = 0)
    (hgz : ∀ n : ℕ, g (d n) = 0) (hgd : ∀ n : ℕ, deriv g (d n) = d n) : False := by
  have hdg : Differentiable ℝ g := hg.differentiable (by simp)
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by simp)
  have hd2 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 :=
    (hg2.differentiable_deriv_two 0).hasDerivAt
  have hdn : Tendsto d atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨d_tendsto, Filter.Eventually.of_forall fun n => ?_⟩
    simpa using d_ne n
  have ht1 := hd2.tendsto_slope.comp hdn
  have ht1' : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 (deriv (deriv g) 0)) := by
    simpa [Function.comp_def, slope_def_field, hgd0, hgd, d_ne] using ht1
  have hD1 : deriv (deriv g) 0 = 1 := tendsto_nhds_unique ht1' tendsto_const_nhds
  have hrolle : ∀ n : ℕ, ∃ z ∈ Ioo 0 (d n), deriv g z = 0 := by
    intro n
    obtain ⟨z, hz, hdz⟩ := exists_deriv_eq_slope g (d_pos n)
      hg.continuous.continuousOn hdg.differentiableOn
    refine ⟨z, hz, ?_⟩
    simpa [hgz, hg0] using hdz
  choose z hz hdz using hrolle
  have hzlim : Tendsto z atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds d_tendsto
      (fun n => (hz n).1.le) (fun n => (hz n).2.le)
  have hzn : Tendsto z atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hzlim, Filter.Eventually.of_forall fun n => ?_⟩
    simpa using (hz n).1.ne'
  have ht0 := hd2.tendsto_slope.comp hzn
  have ht0' : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 (deriv (deriv g) 0)) := by
    simpa [Function.comp_def, slope_def_field, hgd0, hdz] using ht0
  have hD0 : deriv (deriv g) 0 = 0 := tendsto_nhds_unique ht0' tendsto_const_nhds
  linarith
open Finset

abbrev Jet (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (k : ℕ) → E → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ

/-- Write the Taylor conditions in terms of the multilinear derivatives.
Testing on unit vectors in each slot gives their operator-norm version. -/
def TaylorCompatible {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Jet E) (m : ℕ) (A : Set E) : Prop :=
  ∀ K : Set E, IsCompact K → ∀ k ≤ m, ∀ ε : ℝ, 0 < ε →
    ∃ δ > 0, ∀ x ∈ A ∩ K, ∀ y ∈ A ∩ K, x ≠ y → dist x y < δ →
      ∀ v : Fin k → E, (∀ i, ‖v i‖ ≤ 1) →
      |J k y v - ∑ j ∈ range (m - k + 1),
        J (k + j) x (Fin.append v (fun _ : Fin j => y - x)) / (j.factorial : ℝ)| ≤
        ε * dist x y ^ (m - k)

noncomputable def J : Jet ℝ := fun k x =>
  if k=0 then 0 else x • ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℝ
lemma J0 (x : ℝ) (v : Fin 0 → ℝ) : J 0 x v = 0 := by simp [J]
lemma J1 (x : ℝ) (v : Fin 1 → ℝ) : J 1 x v = x*v 0 := by
  simp [J, List.ofFn_succ]
lemma symmetric : ∀ k ≤ 1, ∀ x ∈ A, ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → ℝ),
    J k x (v ∘ σ) = J k x v := by
  intro k hk x hx σ v
  interval_cases k
  · simp [J]
  · have hs : σ = Equiv.refl (Fin 1) := Subsingleton.elim _ _
    simp [hs]
lemma J_smooth (k : ℕ) : ContDiff ℝ ⊤ (J k) := by
  change ContDiff ℝ ⊤ (fun x : ℝ => if k=0 then
    (0 : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) ℝ) else
      x • ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℝ)
  by_cases hk : k=0
  · simp only [hk, if_pos]
    exact contDiff_const
  · simp only [hk, if_false]
    exact contDiff_id.smul contDiff_const
lemma local_smooth : ∀ k ≤ 1, ∀ x ∈ A, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
    ∃ h : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) ℝ,
      ContDiffOn ℝ ⊤ h U ∧ EqOn h (J k) (A ∩ U) := by
  intro k hk x hx
  exact ⟨univ, isOpen_univ, mem_univ x, J k, (J_smooth k).contDiffOn, fun _ _ => rfl⟩
lemma compatible : TaylorCompatible J 1 A := by
  intro K hK k hk ε hε
  refine ⟨ε/4, by positivity, ?_⟩
  intro x hx y hy hne hdist v hv
  have hsep : |x| ≤ 2*dist x y := by
    simpa only [Real.dist_eq] using separation hx.1 hy.1 hne
  have hxε : |x| ≤ ε := by linarith
  have hdε : dist x y ≤ ε := by linarith
  interval_cases k
  · have hm : |x| *dist x y ≤ ε*dist x y :=
      mul_le_mul_of_nonneg_right hxε dist_nonneg
    have happ : (Fin.append v (fun _ : Fin 1 => y-x)) (0 : Fin 1) = y-x := by rfl
    simpa [J, List.ofFn_succ, Finset.sum_range_succ, abs_mul, Real.dist_eq,
      abs_sub_comm, happ] using hm
  · have hv0 : |v 0| ≤ 1 := by simpa only [Real.norm_eq_abs] using hv 0
    have hm : |(y-x)*v 0| ≤ ε := by
      calc
        _ = dist x y * |v 0| := by rw [abs_mul, Real.dist_eq, abs_sub_comm]
        _ ≤ dist x y := mul_le_of_le_one_right dist_nonneg hv0
        _ ≤ ε := hdε
    simpa [J, List.ofFn_succ, Finset.sum_range_succ, ← sub_mul] using hm
lemma obstruction : ¬ (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (m : ℕ) (A : Set E) (J : Jet E),
    IsClosed A →
    (∀ k ≤ m, ∀ x ∈ A, ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → E),
      J k x (v ∘ σ) = J k x v) →
    (∀ k ≤ m, ∀ x ∈ A, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ h : E → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ,
        ContDiffOn ℝ ⊤ h U ∧ EqOn h (J k) (A ∩ U)) →
    TaylorCompatible J m A →
    ∃ g : E → ℝ, ContDiff ℝ ⊤ g ∧
      ∀ k ≤ m, EqOn (iteratedFDeriv ℝ k g) (J k) A) := by
  intro h
  obtain ⟨g, hg, hj⟩ := h ℝ 1 A J A_closed symmetric local_smooth compatible
  have hgv : ∀ x ∈ A, g x = 0 := by
    intro x hx
    have he := congrArg (fun M => M (fun _ : Fin 0 => (0:ℝ))) (hj 0 (by omega) hx)
    simpa only [iteratedFDeriv_zero_apply, J0] using he
  have hgd : ∀ x ∈ A, deriv g x = x := by
    intro x hx
    have he := congrArg (fun M => M (fun _ : Fin 1 => (1:ℝ))) (hj 1 (by omega) hx)
    simpa only [iteratedFDeriv_one_apply, J1, mul_one, deriv] using he
  have hzero : (0:ℝ) ∈ A := Or.inl rfl
  exact no_extension g hg (hgv 0 hzero) (hgd 0 hzero)
    (fun n => hgv (d n) (Or.inr ⟨n,rfl⟩))
    (fun n => hgd (d n) (Or.inr ⟨n,rfl⟩))
end OMA.Whitney495576

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495576.main) := by
  exact OMA.Whitney495576.obstruction
