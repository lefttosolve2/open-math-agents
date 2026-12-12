import OMAStatements.S_mo_372522
import Mathlib
-- Credit: @pankajarm

noncomputable section
open MeasureTheory Module Matrix
open scoped Kronecker

namespace OMA.X177W3B
open OMA.S_mo_372522

variable {G : Type} [Group G]

/-- pick a finite subfamily of a set with the same span, in a finite-dim ambient span -/
theorem fin_sub {V : Type} [AddCommGroup V] [Module ℂ V] (s : Set V)
    [FiniteDimensional ℂ (Submodule.span ℂ s)] :
    ∃ b ⊆ s, b.Finite ∧ Submodule.span ℂ b = Submodule.span ℂ s := by
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent ℂ s
  refine ⟨b, hbs, ?_, hspan⟩
  let D := Submodule.span ℂ s
  let v : b → D := fun y => ⟨y.1, Submodule.subset_span (hbs y.2)⟩
  have hv : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp D.subtype
    exact hli
  have : Finite b := hv.finite
  exact Set.toFinite b

theorem grid_exists (f : G → ℂ) [FiniteDimensional ℂ (space f)] :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (x : I → G) (h : J → G),
      grid f x h := by
  have hle : Submodule.span ℂ (Set.range (diffRow f)) ≤ space f := le_sup_left
  haveI : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (diffRow f))) :=
    Submodule.finiteDimensional_of_le hle
  obtain ⟨b, hbs, hbf, hbspan⟩ := fin_sub (Set.range (diffRow f))
  -- points
  have htop : Submodule.span ℂ (Set.range (point f)) = ⊤ := by
    set Φ := Submodule.span ℂ (Set.range (point f))
    have hco : Φ.dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_dualCoannihilator] at hv
      rw [Submodule.mem_bot]
      apply Subtype.ext
      funext g
      exact hv (point f g) (Submodule.subset_span ⟨g, rfl⟩)
    have := Subspace.dualCoannihilator_dualAnnihilator_eq (W := Φ)
    rw [← this, hco, Submodule.dualAnnihilator_bot]
  haveI : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (point f))) := by
    infer_instance
  obtain ⟨c, hcs, hcf, hcspan⟩ := fin_sub (Set.range (point f))
  haveI : Fintype b := hbf.fintype
  haveI : Fintype c := hcf.fintype
  let h : b → G := fun y => Classical.choose (hbs y.2)
  let x : c → G := fun y => Classical.choose (hcs y.2)
  have hh : diffRow f ∘ h = Subtype.val := by
    funext y; exact Classical.choose_spec (hbs y.2)
  have hx : point f ∘ x = Subtype.val := by
    funext y; exact Classical.choose_spec (hcs y.2)
  refine ⟨c, b, inferInstance, inferInstance, x, h, ?_, ?_⟩
  · rw [hh, Subtype.range_coe, hbspan]
  · rw [hx, Subtype.range_coe, hcspan, htop]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

theorem integ (μ : Measure G) [IsFiniteMeasure μ] {v : G → ℂ} (hv : Continuous v) :
    Integrable v μ :=
  hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace v)

theorem right_inv (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (g : G) :
    μ.map (· * g) = μ := by
  haveI : IsProbabilityMeasure (μ.map (· * g)) :=
    Measure.isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- the continuous functions as a submodule -/
def contSub : Submodule ℂ (G → ℂ) where
  carrier := {v | Continuous v}
  add_mem' := fun ha hb => Continuous.add ha hb
  zero_mem' := continuous_const
  smul_mem' := fun c _ hv => continuous_const.mul hv

theorem space_cont (f : G → ℂ) (hf : Continuous f) : space f ≤ contSub := by
  apply sup_le
  · rw [Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    show Continuous (diffRow f h)
    unfold diffRow
    exact (hf.comp (continuous_mul_const h)).sub hf
  · rw [Submodule.span_le]
    intro v hv
    rw [Set.mem_singleton_iff] at hv
    subst hv
    exact continuous_const

theorem weights_exist (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (f : G → ℂ) (hf : Continuous f) [FiniteDimensional ℂ (space f)]
    {I J : Type} [Fintype I] [Fintype J] (x : I → G) (h : J → G) (hg : grid f x h) :
    ∃ w, weights f x h w := by
  have hc : ∀ v : space f, Continuous (v : G → ℂ) := fun v => space_cont f hf v.2
  let L : Dual ℂ (space f) :=
    { toFun := fun v => ∫ g, (v : G → ℂ) g ∂μ
      map_add' := fun a b => by
        simp only [Submodule.coe_add, Pi.add_apply]
        exact integral_add (integ μ (hc a)) (integ μ (hc b))
      map_smul' := fun c a => by
        simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
        exact integral_smul c _ }
  have hL : L ∈ Submodule.span ℂ (Set.range (point f ∘ x)) := by
    rw [hg.2]; trivial
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hL
  have key : ∀ v : space f, ∑ a, w a * (v : G → ℂ) (x a) = ∫ g, (v : G → ℂ) g ∂μ := by
    intro v
    have := congrArg (fun φ : Dual ℂ (space f) => φ v) hw
    simpa [point, L] using this
  refine ⟨w, ?_, ?_⟩
  · have h1 : (1 : G → ℂ) ∈ space f :=
      Submodule.mem_sup_right (Submodule.subset_span rfl)
    have := key ⟨1, h1⟩
    simpa using this
  · intro j
    have hd : diffRow f (h j) ∈ space f :=
      Submodule.mem_sup_left (Submodule.subset_span ⟨h j, rfl⟩)
    have := key ⟨_, hd⟩
    simp only [diffRow] at this
    rw [this]
    have i1 : Integrable (fun g => f (g * h j)) μ := integ μ (hf.comp (continuous_mul_const _))
    rw [integral_sub i1 (integ μ hf)]
    have : ∫ g, f (g * h j) ∂μ = ∫ g, f g ∂μ := by
      have hm := right_inv μ (h j)
      conv_rhs => rw [← hm]
      rw [integral_map (measurable_mul_const (h j)).aemeasurable
        hf.aestronglyMeasurable]
    rw [this, sub_self]

theorem weights_integral (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (f : G → ℂ) (hf : Continuous f)
    {I J : Type} [Fintype I] [Fintype J] (x : I → G) (h : J → G) (hg : grid f x h)
    (w : I → ℂ) (hw : weights f x h w) :
    (∫ g, f g ∂μ) = ∑ a, w a * f (x a) := by
  let L : (G → ℂ) →ₗ[ℂ] ℂ := ∑ a, w a • LinearMap.proj (x a)
  have hLapp : ∀ v : G → ℂ, L v = ∑ a, w a * v (x a) := by
    intro v; simp [L]
  have hker : Submodule.span ℂ (Set.range (diffRow f)) ≤ LinearMap.ker L := by
    rw [← hg.1, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    show L (diffRow f (h j)) = 0
    rw [hLapp]
    simpa [diffRow] using hw.2 j
  have hpt : ∀ k : G, ∑ a, w a * (f (x a * k) - f (x a)) = 0 := by
    intro k
    have := hker (Submodule.subset_span ⟨k, rfl⟩)
    rw [LinearMap.mem_ker, hLapp] at this
    simpa [diffRow] using this
  have hint : ∫ k, ∑ a, w a * (f (x a * k) - f (x a)) ∂μ = 0 := by
    simp [hpt]
  have hi : ∀ a ∈ Finset.univ, Integrable (fun k => w a * (f (x a * k) - f (x a))) μ :=
    fun a _ => integ μ
      (continuous_const.mul ((hf.comp (continuous_const_mul (x a))).sub continuous_const))
  rw [integral_finsetSum _ hi] at hint
  have hea : ∀ a, ∫ k, w a * (f (x a * k) - f (x a)) ∂μ = w a * ((∫ g, f g ∂μ) - f (x a)) := by
    intro a
    have i2 : Integrable (fun k => f (x a * k)) μ := integ μ (hf.comp (continuous_const_mul _))
    rw [integral_const_mul, integral_sub i2 (integrable_const _), integral_const,
      integral_mul_left_eq_self (fun g => f g) (x a)]
    simp
  simp only [hea] at hint
  have hs := hw.1
  have : ∑ a, w a * ((∫ g, f g ∂μ) - f (x a)) =
      (∑ a, w a) * (∫ g, f g ∂μ) - ∑ a, w a * f (x a) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => by ring)
  rw [this, hs, one_mul, sub_eq_zero] at hint
  exact hint


section FD

variable {H : Type} [Group H]

/-- right translation as an algebra map -/
def T (h : H) : (H → ℂ) →ₐ[ℂ] (H → ℂ) where
  toFun v := fun g => v (g * h)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem T_apply (h : H) (v : H → ℂ) (g : H) : T h v g = v (g * h) := rfl

/-- coefficient functions -/
def coefSet {d : ℕ} (U : H →* Matrix (Fin d) (Fin d) ℂ) : Set (H → ℂ) :=
  insert 1 (Set.range (fun p : Fin d × Fin d => fun g => U g p.1 p.2) ∪
    Set.range (fun p : Fin d × Fin d => fun g => star (U g p.1 p.2)))

def Msub {d : ℕ} (U : H →* Matrix (Fin d) (Fin d) ℂ) : Submodule ℂ (H → ℂ) :=
  Submodule.span ℂ (coefSet U)

theorem coefSet_finite {d : ℕ} (U : H →* Matrix (Fin d) (Fin d) ℂ) : (coefSet U).Finite :=
  ((Set.finite_range _).union (Set.finite_range _)).insert 1

theorem c_mem {d : ℕ} (U : H →* Matrix (Fin d) (Fin d) ℂ) (a b : Fin d) :
    (fun g => U g a b) ∈ Msub U :=
  Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨(a, b), rfl⟩))

theorem cs_mem {d : ℕ} (U : H →* Matrix (Fin d) (Fin d) ℂ) (a b : Fin d) :
    (fun g => star (U g a b)) ∈ Msub U :=
  Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inr ⟨(a, b), rfl⟩))

theorem one_mem_M {d : ℕ} (U : H →* Matrix (Fin d) (Fin d) ℂ) : (1 : H → ℂ) ∈ Msub U :=
  Submodule.subset_span (Set.mem_insert _ _)

theorem M_inv {d : ℕ} (U : H →* Matrix (Fin d) (Fin d) ℂ) (h : H) :
    (Msub U).map (T h).toLinearMap ≤ Msub U := by
  rw [Msub, Submodule.map_span_le]
  intro v hv
  rcases hv with rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [AlgHom.toLinearMap_apply, map_one]; exact one_mem_M U
  · have : (T h).toLinearMap (fun g => U g p.1 p.2) =
        ∑ c, U h c p.2 • (fun g => U g p.1 c) := by
      funext g
      simp [T_apply, Matrix.mul_apply, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ (fun c _ => Submodule.smul_mem _ _ (c_mem U _ _))
  · have : (T h).toLinearMap (fun g => star (U g p.1 p.2)) =
        ∑ c, star (U h c p.2) • (fun g => star (U g p.1 c)) := by
      funext g
      simp [T_apply, Matrix.mul_apply, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ (fun c _ => Submodule.smul_mem _ _ (cs_mem U _ _))

theorem pow_mono' {P Q : Submodule ℂ (H → ℂ)} (hPQ : P ≤ Q) : ∀ n : ℕ, P ^ n ≤ Q ^ n
  | 0 => le_rfl
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact mul_le_mul' (pow_mono' hPQ n) hPQ

theorem pow_inv {d : ℕ} (U : H →* Matrix (Fin d) (Fin d) ℂ) (h : H) (N : ℕ) :
    ((Msub U) ^ N).map (T h).toLinearMap ≤ (Msub U) ^ N := by
  rw [Submodule.map_pow]
  exact pow_mono' (M_inv U h) N

theorem prod_mem_pow {ι : Type} (P : Submodule ℂ (H → ℂ)) (φ : ι → H → ℂ) :
    ∀ s : Finset ι, (∀ k ∈ s, φ k ∈ P) → (∏ k ∈ s, φ k) ∈ P ^ s.card := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert a s ha ih =>
    intro hs
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact Submodule.mul_mem_mul (hs a (Finset.mem_insert_self _ _))
      (ih (fun k hk => hs k (Finset.mem_insert_of_mem hk)))

theorem factor_eq {d : ℕ} (U : H →* Matrix (Fin d) (Fin d) ℂ)
    (X : Matrix (Idx d) (Idx d) ℂ) (p q : Idx d) :
    (fun g => ((U g ⊗ₖ (U g).map star) * X * ((U g)ᴴ ⊗ₖ (U g)ᵀ)) p q) =
      ∑ s : Idx d, ∑ r : Idx d, X r s • ((fun g => U g p.1 r.1) * (fun g => star (U g p.2 r.2)) *
        ((fun g => star (U g q.1 s.1)) * (fun g => U g q.2 s.2))) := by
  funext g
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.map_apply,
    Matrix.conjTranspose_apply, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply,
    Pi.mul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun r _ => ?_))
  ring

theorem factor_mem {d : ℕ} (U : H →* Matrix (Fin d) (Fin d) ℂ)
    (X : Matrix (Idx d) (Idx d) ℂ) (p q : Idx d) :
    (fun g => ((U g ⊗ₖ (U g).map star) * X * ((U g)ᴴ ⊗ₖ (U g)ᵀ)) p q) ∈ (Msub U) ^ 4 := by
  rw [factor_eq]
  refine Submodule.sum_mem _ (fun s _ => Submodule.sum_mem _ (fun r _ => ?_))
  refine Submodule.smul_mem _ _ ?_
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]
  exact Submodule.mul_mem_mul (Submodule.mul_mem_mul (c_mem U _ _) (cs_mem U _ _))
    (Submodule.mul_mem_mul (cs_mem U _ _) (c_mem U _ _))

theorem f_eq {d n : ℕ} (U : H →* Matrix (Fin d) (Fin d) ℂ)
    (X : Matrix (Idx d) (Idx d) ℂ) (i j : Fin n → Idx d) :
    (fun g => entry X i j (U g)) =
      ∏ k, (fun g => ((U g ⊗ₖ (U g).map star) * X * ((U g)ᴴ ⊗ₖ (U g)ᵀ)) (i k) (j k)) := by
  funext g
  rw [Finset.prod_apply]
  rfl

theorem f_mem {d n : ℕ} (U : H →* Matrix (Fin d) (Fin d) ℂ)
    (X : Matrix (Idx d) (Idx d) ℂ) (i j : Fin n → Idx d) :
    (fun g => entry X i j (U g)) ∈ (Msub U) ^ (4 * n) := by
  rw [f_eq, pow_mul]
  have := prod_mem_pow ((Msub U) ^ 4)
    (fun k => (fun g => ((U g ⊗ₖ (U g).map star) * X * ((U g)ᴴ ⊗ₖ (U g)ᵀ)) (i k) (j k)))
    Finset.univ (fun k _ => factor_mem U X _ _)
  simpa using this

theorem space_le {d n : ℕ} (U : H →* Matrix (Fin d) (Fin d) ℂ)
    (X : Matrix (Idx d) (Idx d) ℂ) (i j : Fin n → Idx d) :
    space (fun g => entry X i j (U g)) ≤ (Msub U) ^ (4 * n) := by
  apply sup_le
  · rw [Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    have hd : diffRow (fun g => entry X i j (U g)) h =
        (T h) (fun g => entry X i j (U g)) - (fun g => entry X i j (U g)) := rfl
    rw [SetLike.mem_coe, hd]
    refine Submodule.sub_mem _ ?_ (f_mem U X i j)
    exact pow_inv U h _ (Submodule.mem_map_of_mem (f_mem U X i j))
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    have := Submodule.pow_mem_pow (Msub U) (one_mem_M U) (4 * n)
    simpa using this

theorem space_fd {d n : ℕ} (U : H →* Matrix (Fin d) (Fin d) ℂ)
    (X : Matrix (Idx d) (Idx d) ℂ) (i j : Fin n → Idx d) :
    FiniteDimensional ℂ (space (fun g => entry X i j (U g))) := by
  have hfg : ((Msub U) ^ (4 * n)).FG :=
    Submodule.FG.pow (Submodule.fg_def.mpr ⟨_, coefSet_finite U, rfl⟩) _
  haveI : FiniteDimensional ℂ ↥((Msub U) ^ (4 * n)) := Module.Finite.iff_fg.mpr hfg
  exact Submodule.finiteDimensional_of_le (space_le U X i j)

end FD

theorem f_cont {G : Type} [Group G] [TopologicalSpace G] {d n : ℕ}
    (U : G →* Matrix (Fin d) (Fin d) ℂ) (hU : Continuous U)
    (X : Matrix (Idx d) (Idx d) ℂ) (i j : Fin n → Idx d) :
    Continuous (fun g => entry X i j (U g)) := by
  have hc : ∀ a b : Fin d, Continuous (fun g => U g a b) :=
    fun a b => (continuous_apply b).comp ((continuous_apply a).comp hU)
  show Continuous (fun g => ∏ k,
    ((U g ⊗ₖ (U g).map star) * X * ((U g)ᴴ ⊗ₖ (U g)ᵀ)) (i k) (j k))
  refine continuous_finsetProd _ (fun k _ => ?_)
  have hpt : (fun g => ((U g ⊗ₖ (U g).map star) * X * ((U g)ᴴ ⊗ₖ (U g)ᵀ)) (i k) (j k)) =
      fun g => ∑ s : Idx d, ∑ r : Idx d, X r s * (U g (i k).1 r.1 * star (U g (i k).2 r.2) *
        (star (U g (j k).1 s.1) * U g (j k).2 s.2)) := by
    funext g
    have := congrFun (factor_eq U X (i k) (j k)) g
    rw [this]
    simp [Finset.sum_apply]
  rw [hpt]
  refine continuous_finset_sum _ (fun s _ => continuous_finset_sum _ (fun r _ => ?_))
  exact continuous_const.mul (((hc _ _).mul (hc _ _).star).mul ((hc _ _).star.mul (hc _ _)))

theorem all : type_of% @OMA.S_mo_372522.main := by
  intro G _ _ _ _ _ _ _ μ _ _ d n U hU X i j
  have hf := f_cont U hU X i j
  haveI := space_fd U X i j
  refine ⟨grid_exists _, ?_⟩
  intro I J _ _ x h hg
  exact ⟨weights_exist μ _ hf x h hg, fun w hw => weights_integral μ _ hf x h hg w hw⟩

end OMA.X177W3B

theorem OMA.solution : type_of% @OMA.S_mo_372522.main := OMA.X177W3B.all
