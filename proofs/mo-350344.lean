import OMAStatements.S_mo_350344
open OMA.S_mo_350344
namespace MixedLimit
open Set Filter Topology BoundedContinuousFunction
noncomputable def lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → E →ₗ[ℝ] ℝ) (hu : ∀ i x, ‖u i x‖ ≤ ‖x‖) : E →ₗ[ℝ] Seq where
  toFun x := ofNormedAddCommGroupDiscrete (fun i => u i x) ‖x‖ (fun i => hu i x)
  map_add' x y := by ext i; exact (u i).map_add _ _
  map_smul' c x := by ext i; exact (u i).map_smul _ _

theorem weight_apply (x : Seq) (i : ℕ) : weight x i = x i/((i:ℝ)+1) := rfl

theorem weight_injective : Function.Injective weight := by
  intro x y h; ext i
  have h' := congrArg (fun a : Seq => a i) h
  simpa [weight_apply,div_left_inj' (show (i:ℝ)+1≠0 by positivity)] using h'

theorem weight_bound (x : Seq) : ‖weight x‖ ≤ ‖x‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro i; rw [weight_apply,norm_div]
  exact (div_le_self (norm_nonneg _) (by rw [Real.norm_of_nonneg (show 0 ≤ (i:ℝ)+1 by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) i])).trans (norm_coe_le_norm x i)

theorem cube_image : weight '' {x : Seq | ‖x‖ ≤ 1} =
    {y : Seq | ∀ i : ℕ, ‖y i‖ ≤ 1/((i:ℝ)+1)} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩ i
    rw [weight_apply,norm_div,Real.norm_of_nonneg (show 0 ≤ (i:ℝ)+1 by positivity)]
    exact div_le_div_of_nonneg_right ((norm_coe_le_norm x i).trans hx) (by positivity)
  · intro hy
    have h : ∀ i : ℕ, ‖y i*((i:ℝ)+1)‖ ≤ 1 := by
      intro i; rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ (i:ℝ)+1 by positivity)]
      exact (le_div_iff₀ (by positivity)).mp (hy i)
    let x := ofNormedAddCommGroupDiscrete (fun i : ℕ => y i*((i:ℝ)+1)) 1 h
    refine ⟨x,(BoundedContinuousFunction.norm_le (by norm_num)).mpr h,?_⟩
    ext i; rw [weight_apply]; change y i*((i:ℝ)+1)/((i:ℝ)+1)=y i; field_simp

theorem cube_closed : IsClosed (weight '' {x : Seq | ‖x‖ ≤ 1}) := by
  rw [cube_image]
  rw [show {y : Seq | ∀ i : ℕ, ‖y i‖ ≤ 1/((i:ℝ)+1)} = ⋂ i : ℕ, {y : Seq | ‖y i‖ ≤ 1/((i:ℝ)+1)} by ext; simp]
  exact isClosed_iInter fun i => isClosed_le (continuous_eval_const i).norm continuous_const

theorem ball_test {S : Type*} [TopologicalSpace S] (f : S → Seq)
    (hb : ∀ z, ‖f z‖ ≤ 1) :
    Continuous (fun z => weight (f z)) ↔ ∀ i : ℕ, Continuous (fun z => f z i) := by
  constructor
  · intro hw i
    have hc : Continuous (fun z => weight (f z) i) := (continuous_eval_const i).comp hw
    convert hc.mul_const ((i:ℝ)+1) using 1
    ext z; rw [weight_apply]; field_simp
  · intro hc
    apply continuous_iff_continuousAt.mpr
    intro z
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := exists_nat_gt (4/ε)
    have H : ∀ᶠ z' in 𝓝 z, ∀ i : Fin N, dist (f z' i.val) (f z i.val) < ε/2 :=
      eventually_all.mpr fun i => Metric.tendsto_nhds.mp (hc i.val).continuousAt _ (by positivity)
    filter_upwards [H] with z' hz'
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
    intro i
    rw [weight_apply,weight_apply,Real.dist_eq,← sub_div,abs_div,abs_of_pos (show 0 < (i:ℝ)+1 by positivity)]
    by_cases hi : i<N
    · have hp := hz' ⟨i,hi⟩
      exact (div_le_self (abs_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) i])).trans (by simpa [Real.dist_eq] using hp.le)
    · have hsize : 4 < (i:ℝ)*ε := by
        have h' := (div_lt_iff₀ hε).mp hN
        have hle : (N:ℝ) ≤ i := by exact_mod_cast Nat.le_of_not_gt hi
        nlinarith [mul_le_mul_of_nonneg_right hle hε.le]
      have h₁ : |f z' i| ≤ 1 := (norm_coe_le_norm (f z') i).trans (hb _)
      have h₂ : |f z i| ≤ 1 := (norm_coe_le_norm (f z) i).trans (hb _)
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [abs_sub (f z' i) (f z i)]

theorem universal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : (n : ℕ) → E →ₗ[ℝ] Stage n)
    (hp : ∀ n x, ‖p n x‖ ≤ ‖x‖)
    (hc : ∀ n m (h : n ≤ m) x, OMA.S_mo_350344.restrict h (p m x) = p n x) :
    ∃! F : E →ₗ[ℝ] Seq, (∀ x, ‖F x‖ ≤ ‖x‖) ∧ ∀ n x, OMA.S_mo_350344.segment n (F x) = p n x := by
  let u (i : ℕ) : E →ₗ[ℝ] ℝ := (LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (i+1) => ℝ) (Fin.last i)).comp (p (i+1))
  have hu (i : ℕ) (x : E) : ‖u i x‖ ≤ ‖x‖ := (norm_le_pi_norm (p (i+1) x) (Fin.last i)).trans (hp _ _)
  refine ⟨lift u hu,⟨fun x => (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr (fun i => hu i x),?_⟩,?_⟩
  · intro n x; ext i
    exact (congrFun (hc (i.val+1) n i.isLt x) (Fin.last i.val)).symm
  · rintro F ⟨_,hF⟩
    ext x i
    exact congrFun (hF (i+1) x) (Fin.last i)

noncomputable def extend (n : ℕ) (a : Stage n) (s : ℝ) : Seq :=
  ofNormedAddCommGroupDiscrete (fun i => if h : i<n then a ⟨i,h⟩ else s) (max ‖a‖ ‖s‖) (by
    intro i; split_ifs with hi
    · exact (norm_le_pi_norm _ _).trans (le_max_left _ _)
    · exact le_max_right _ _)

theorem stages_onto (n m : ℕ) (h : n ≤ m) (a : Stage n) (ha : ‖a‖ ≤ 1) :
    ∃ b : Stage m, ‖b‖ ≤ 1 ∧ OMA.S_mo_350344.restrict h b=a := by
  let b : Stage m := fun i => if hi : i.val<n then a ⟨i.val,hi⟩ else 0
  refine ⟨b,(pi_norm_le_iff_of_nonneg (by norm_num)).mpr ?_,?_⟩
  · intro i; dsimp [b]; split_ifs
    · exact (norm_le_pi_norm _ _).trans ha
    · simp
  · ext i; simp [OMA.S_mo_350344.restrict,b,i.isLt]

theorem outside_onto (n : ℕ) : OMA.S_mo_350344.segment n '' outside = univ := by
  apply eq_univ_of_forall
  intro a
  refine ⟨extend n a ((n:ℝ)+1),⟨n,?_⟩,?_⟩
  · simp [extend,abs_of_pos (show 0 < (n:ℝ)+1 by positivity)]
  · ext i; simp [OMA.S_mo_350344.segment,extend,i.isLt]

theorem outside_not_dense : ¬@Dense Seq topo outside := by
  let O := weight ⁻¹' Metric.ball (0:Seq) 1
  have hO : @IsOpen Seq topo O := ⟨_,Metric.isOpen_ball,rfl⟩
  have hz : (0:Seq) ∈ O := by simp [O]
  intro hd
  obtain ⟨x,⟨i,hi⟩,hx⟩ := @Dense.exists_mem_open Seq topo outside hd O hO ⟨_,hz⟩
  have hnorm : ‖weight x‖ < 1 := by simpa [O,Metric.mem_ball] using hx
  have hlt := (norm_coe_le_norm (weight x) i).trans_lt hnorm
  rw [weight_apply,norm_div,Real.norm_eq_abs,Real.norm_of_nonneg (show 0 ≤ (i:ℝ)+1 by positivity),div_lt_one (by positivity)] at hlt
  linarith

theorem stage_short (n : ℕ) (x : Seq) : ‖OMA.S_mo_350344.segment n x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_coe_le_norm x i.val

theorem bonding_short {n m : ℕ} (h : n ≤ m) (a : Stage m) :
    ‖OMA.S_mo_350344.restrict h a‖ ≤ ‖a‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm a (Fin.castLE h i)

theorem product_approx (x : Seq) : ∃ u : ℕ → Seq, (∀ n, u n ∈ outside) ∧
    ∀ i, ∀ᶠ n in atTop, u n i = x i := by
  choose u hu he using fun n => (show OMA.S_mo_350344.segment n x ∈ OMA.S_mo_350344.segment n '' outside from
    outside_onto n ▸ mem_univ _)
  refine ⟨u,hu,fun i => ?_⟩
  filter_upwards [eventually_ge_atTop (i+1)] with n hn
  exact congrFun (he n) ⟨i,hn⟩

/-- In this limit a uniform budget on the norm of the finite-stage approximants
suffices. The budget may depend on the point to be approximated. -/
theorem bounded_approx (U : Set Seq)
    (h : ∀ x : Seq, ∃ C : ℝ, ∀ n, OMA.S_mo_350344.segment n x ∈
      closure (OMA.S_mo_350344.segment n '' (U ∩ {y : Seq | ‖y‖ ≤ C}))) : @Dense Seq topo U := by
  intro x
  apply closure_induced.mpr
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨C,hC⟩ := h x
  obtain ⟨N,hN⟩ := exists_nat_gt ((‖x‖+C)/(ε/2))
  obtain ⟨_,⟨y,⟨hy,hyC⟩,rfl⟩,hxy⟩ := Metric.mem_closure_iff.mp (hC N) (ε/2) (by positivity)
  refine ⟨_,⟨y,hy,rfl⟩,lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
  intro i
  rw [weight_apply,weight_apply,Real.dist_eq,← sub_div,abs_div,
      abs_of_pos (show 0 < (i:ℝ)+1 by positivity)]
  by_cases hi : i<N
  · have hcoord := norm_le_pi_norm (OMA.S_mo_350344.segment N x - OMA.S_mo_350344.segment N y) (⟨i,hi⟩ : Fin N)
    have hd : |x i-y i| ≤ ε/2 := hcoord.trans (by simpa [dist_eq_norm] using hxy.le)
    exact (div_le_self (abs_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) i])).trans hd
  · have hsize := (div_lt_iff₀ (by positivity : 0 < ε/2)).mp hN
    have hle : (N:ℝ) ≤ i := by exact_mod_cast Nat.le_of_not_gt hi
    have h₁ : |x i| ≤ ‖x‖ := norm_coe_le_norm x i
    have h₂ : |y i| ≤ C := (norm_coe_le_norm y i).trans hyC
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [abs_sub (x i) (y i),mul_le_mul_of_nonneg_right hle (show 0 ≤ ε/2 by positivity)]

end MixedLimit

open MixedLimit in
theorem OMA.solution : type_of% @OMA.S_mo_350344.main :=
  ⟨weight_injective, weight_bound, cube_closed.isComplete, fun _ _ => ball_test,
    stage_short, @bonding_short, fun _ _ _ => universal, stages_onto, outside_onto,
    outside_not_dense, product_approx, bounded_approx⟩
