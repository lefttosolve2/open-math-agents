import OMAStatements.S_mo_98449

-- Problem: Strictly singular operators and their adjoints
-- Credit: @apullin

open OMA.S_mo_98449 Topology Filter

namespace OMA.Mo98449Proof

section

variable {𝕜 V W : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W]

/-- The transpose of an injective pairing from a finite-dimensional space is
surjective, and its kernel has the original range as its annihilator. -/
theorem transposePairing [FiniteDimensional 𝕜 V] (A : V →ₗ[𝕜] Module.Dual 𝕜 W)
    (hA : Function.Injective A) : Function.Surjective A.flip ∧
    A.flip.ker.dualAnnihilator = A.range := by
  constructor
  · apply (LinearMap.flip_injective_iff₂ (K := 𝕜) (B := A.flip)).mp
    simpa only [LinearMap.flip_flip] using hA
  · rw [LinearMap.dualAnnihilator_ker_eq_range_flip (K := 𝕜), LinearMap.flip_flip]

end

/-- Choose a sequence when each finite prefix permits a next term. -/
theorem chooseFromPrefixes {A : Type*} (good : (n : ℕ) → (Fin n → A) → A → Prop)
    (hex : ∀ (n : ℕ) (p : Fin n → A), ∃ q, good n p q) :
    ∃ u : ℕ → A, ∀ n, good n (fun i => u i) (u n) := by
  classical
  choose step hstep using hex
  let u : ℕ → A := Nat.strongRec fun n prev => step n (fun i => prev i i.isLt)
  refine ⟨u, fun n => ?_⟩
  have hu : u n = step n (fun i => u i) :=
    Nat.strongRec_eq (fun n prev => step n (fun i => prev i i.isLt)) n
  rw [hu]
  exact hstep n (fun i => u i)

section

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- On a finite family of dual vectors from a space on which the adjoint is bounded
below, evaluation at any `y` can be represented by evaluation at `T x`, with a
bound on `x` independent of the number of constraints. -/
theorem finiteInterpolate (T : X →L[𝕜] Y) (Z : Submodule 𝕜 (StrongDual 𝕜 Y))
    {c : ℝ} (hc : 0 < c)
    (hbound : ∀ z : Z, c * ‖(z : StrongDual 𝕜 Y)‖ ≤ ‖banachAdjoint T z‖)
    (F : Submodule 𝕜 (StrongDual 𝕜 Y)) [FiniteDimensional 𝕜 F] (hF : F ≤ Z) (y : Y) :
    ∃ x : X, ‖x‖ ≤ (2 / c) * ‖y‖ ∧
      ∀ f : F, (f : StrongDual 𝕜 Y) (T x) = (f : StrongDual 𝕜 Y) y := by
  classical
  by_cases hy : y = 0
  · subst y
    exact ⟨0, by simp, by simp⟩
  let inc : F →L[𝕜] StrongDual 𝕜 Y := F.subtypeL
  let A : F →L[𝕜] StrongDual 𝕜 X := (banachAdjoint T).comp inc
  let A₀ : F →ₗ[𝕜] Module.Dual 𝕜 X := (ContinuousLinearMap.coeLM 𝕜).comp A.toLinearMap
  let B : X →ₗ[𝕜] Module.Dual 𝕜 F := A₀.flip
  have hA : ∀ f : F, c * ‖f‖ ≤ ‖A f‖ := fun f => hbound ⟨f, hF f.property⟩
  have hAi : Function.Injective A₀ := by
    intro f g hfg
    have hz : A (f - g) = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      have h : A f x = A g x := LinearMap.congr_fun hfg x
      rw [A.map_sub f g]
      change A f x - A g x = 0
      exact sub_eq_zero.mpr h
    have h := hA (f - g)
    rw [hz, norm_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h hc))
  have hBA : Function.Surjective B ∧ B.ker.dualAnnihilator = A₀.range :=
    transposePairing (𝕜 := 𝕜) (V := F) (W := X) A₀ hAi
  let K : Submodule 𝕜 X := LinearMap.ker B
  have hK : (K : Set X) = ⋂ f : F, ((A f).ker : Set X) := by
    ext x
    simp only [Set.mem_iInter]
    change B x = 0 ↔ ∀ f : F, A f x = 0
    constructor
    · exact fun hx f => LinearMap.congr_fun hx f
    · intro h
      ext f
      exact h f
  let : IsClosed (K : Set X) := by
    rw [hK]
    exact isClosed_iInter fun f => (A f).isClosed_ker
  let v : Module.Dual 𝕜 F :=
    ((NormedSpace.inclusionInDoubleDual 𝕜 Y y).comp inc).toLinearMap
  obtain ⟨x₀, hx₀⟩ := hBA.1 v
  have hquot : ‖K.mkQ x₀‖ ≤ ‖y‖ / c := by
    apply NormedSpace.norm_le_dual_bound (𝕜 := 𝕜) _ (by positivity)
    intro g
    have hg : g.toLinearMap.comp K.mkQ ∈ (LinearMap.ker B).dualAnnihilator := by
      refine (Submodule.mem_dualAnnihilator _).mpr fun x hx => ?_
      change g (K.mkQ x) = 0
      rw [show K.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero K).mpr hx, map_zero]
    rw [hBA.2] at hg
    obtain ⟨f, hf⟩ := hg
    have hgf (x : X) : A f x = g (K.mkQ x) := LinearMap.congr_fun hf x
    have hAg : ‖A f‖ ≤ ‖g‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      rw [hgf]
      exact (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (Submodule.Quotient.norm_mk_le K x) (norm_nonneg _))
    have hfbound : ‖f‖ ≤ ‖g‖ / c := by
      apply (le_div_iff₀ hc).mpr
      simpa only [mul_comm] using (hA f).trans hAg
    calc
      ‖g (K.mkQ x₀)‖ = ‖inc f y‖ := by
        rw [← hgf]
        exact congrArg norm (LinearMap.congr_fun hx₀ f)
      _ ≤ ‖f‖ * ‖y‖ := (inc f).le_opNorm y
      _ ≤ (‖y‖ / c) * ‖g‖ := by
        calc
          _ ≤ (‖g‖ / c) * ‖y‖ := mul_le_mul_of_nonneg_right hfbound (norm_nonneg _)
          _ = _ := by ring
  obtain ⟨x, hx, hnorm⟩ := Submodule.Quotient.norm_mk_lt (K.mkQ x₀)
    (ε := ‖y‖ / c) (div_pos (norm_pos_iff.mpr hy) hc)
  refine ⟨x, hnorm.le.trans ?_, fun f => ?_⟩
  · calc
      ‖K.mkQ x₀‖ + ‖y‖ / c ≤ ‖y‖ / c + ‖y‖ / c := add_le_add hquot le_rfl
      _ = (2 / c) * ‖y‖ := by ring
  · have hdiff : x - x₀ ∈ K := (Submodule.Quotient.eq K).mp hx
    have hb : B x = B x₀ := by
      have hzero := LinearMap.mem_ker.mp hdiff
      rwa [map_sub, sub_eq_zero] at hzero
    exact LinearMap.congr_fun (hb.trans hx₀) f

/-- A uniformly bounded lift which leaves at most half the error suffices for
surjectivity from a complete domain. -/
theorem surjectiveOfApproximation [CompleteSpace X] (S : X →L[𝕜] Y)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y : Y, ∃ x : X, ‖y - S x‖ ≤ (1 / 2 : ℝ) * ‖y‖ ∧ ‖x‖ ≤ C * ‖y‖) :
    Function.Surjective S := by
  classical
  intro y
  choose g hg using h
  let a : ℕ → Y := Nat.rec y (fun _ v => v - S (g v))
  have ha (n : ℕ) : a (n + 1) = a n - S (g (a n)) := rfl
  have ha0 : a 0 = y := rfl
  have hnorm (n : ℕ) : ‖a n‖ ≤ (1 / 2 : ℝ) ^ n * ‖y‖ := by
    induction n with
    | zero => simp [ha0]
    | succ n ih =>
      rw [ha, pow_succ', mul_assoc]
      exact (hg (a n)).1.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  let b (n : ℕ) := g (a n)
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) := summable_geometric_two
  have hb : Summable b := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hgeom.mul_left (C * ‖y‖))
    calc
      ‖b n‖ ≤ C * ‖a n‖ := (hg (a n)).2
      _ ≤ C * ((1 / 2 : ℝ) ^ n * ‖y‖) := mul_le_mul_of_nonneg_left (hnorm n) hC
      _ = _ := by ring
  have hsum (n : ℕ) : S (∑ i ∈ Finset.range n, b i) = y - a n := by
    induction n with
    | zero => simp [ha0]
    | succ n ih => rw [Finset.sum_range_succ, map_add, ih, ha, sub_sub_eq_add_sub]; abel
  have hzero : Filter.Tendsto a Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hnorm
      (by simpa using hgeom.tendsto_atTop_zero.mul_const ‖y‖)
  have hlim : Filter.Tendsto (fun n => y - a n) Filter.atTop (𝓝 y) := by
    have hy : Filter.Tendsto (fun _ : ℕ => y) Filter.atTop (𝓝 y) := tendsto_const_nhds
    simpa only [sub_zero] using hy.sub hzero
  refine ⟨∑' n, b n, tendsto_nhds_unique ?_ hlim⟩
  have hcomp := (S.continuous.tendsto (∑' n, b n)).comp hb.hasSum.tendsto_sum_nat
  change Tendsto (fun n => S (∑ i ∈ Finset.range n, b i)) atTop _ at hcomp
  simpa only [hsum] using hcomp

end

section

variable {𝕜 V W : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W]

/-- Finitely many linear conditions on an infinite-dimensional space still leave
a solution outside any prescribed finite-dimensional subspace. -/
theorem existsKerNotMem [FiniteDimensional 𝕜 W] (L : V →ₗ[𝕜] W)
    {ι : Type*} [Finite ι] (f : ι → V) (hV : ¬ FiniteDimensional 𝕜 V) :
    ∃ z : V, z ∈ L.ker ∧ z ∉ Submodule.span 𝕜 (Set.range f) := by
  classical
  by_contra! h
  let F := Submodule.span 𝕜 (Set.range f)
  let : FiniteDimensional 𝕜 F := Module.Finite.span_of_finite 𝕜 (Set.finite_range _)
  let i : L.ker →ₗ[𝕜] F := Submodule.inclusion h
  let : FiniteDimensional 𝕜 L.ker :=
    Module.Finite.of_injective i (Submodule.inclusion_injective h)
  let : FiniteDimensional 𝕜 (V ⧸ L.ker) :=
    Module.Finite.of_injective L.quotKerEquivRange.toLinearMap L.quotKerEquivRange.injective
  exact hV (Module.Finite.of_submodule_quotient L.ker)

theorem independentPrefixes (f : ℕ → V)
    (hf : ∀ n, f n ∉ Submodule.span 𝕜 (Set.range fun i : Fin n => f i)) :
    ∀ n, LinearIndependent 𝕜 (fun i : Fin n => f i) := by
  intro n
  induction n with
  | zero => exact linearIndependent_empty_type
  | succ n ih =>
    have heq : Fin.snoc (α := fun _ => V) (fun i : Fin n => f i) (f n) =
        (fun i : Fin (n + 1) => f i) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last, Fin.val_last]
      · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
    rw [← heq]
    exact ih.finSnoc (hf n)

end

section

variable {𝕜 V X Y : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup Y] [Module 𝕜 Y]

structure DiagonalStep (ev : V →ₗ[𝕜] Module.Dual 𝕜 Y)
    (T : X → Y) (d : ℕ → Y) (bounded : ℕ → X → Prop)
    (n : ℕ) (p : Fin n → V × X) (q : V × X) : Prop where
  outside : q.1 ∉ Submodule.span 𝕜 (Set.range fun i => (p i).1)
  bound : bounded n q.2
  old : ∀ i : Fin n, ev (p i).1 (T q.2) = ev (p i).1 (d n)
  new : ∀ i : Fin n, ev q.1 (T (p i).2) = ev q.1 (d i)
  self : ev q.1 (T q.2) = ev q.1 (d n)

theorem existsDiagonalStep (ev : V →ₗ[𝕜] Module.Dual 𝕜 Y)
    (T : X → Y) (d : ℕ → Y) (bounded : ℕ → X → Prop) (hV : ¬ FiniteDimensional 𝕜 V)
    (n : ℕ) (p : Fin n → V × X)
    (lift : ∃ x : X, bounded n x ∧ ∀ i : Fin n, ev (p i).1 (T x) = ev (p i).1 (d n)) :
    ∃ q, DiagonalStep ev T d bounded n p q := by
  obtain ⟨x, hx, hmatch⟩ := lift
  let err (i : Fin (n + 1)) : Y :=
    Fin.snoc (α := fun _ => Y) (fun j : Fin n => T (p j).2 - d j) (T x - d n) i
  let L : V →ₗ[𝕜] (Fin (n + 1) → 𝕜) :=
    LinearMap.pi fun i => (Module.Dual.eval 𝕜 Y (err i)).comp ev
  obtain ⟨z, hz, hfresh⟩ := existsKerNotMem L (fun i : Fin n => (p i).1) hV
  have hz' (i : Fin (n + 1)) : ev z (err i) = 0 :=
    congrFun (LinearMap.mem_ker.mp hz) i
  refine ⟨(z, x), hfresh, hx, hmatch, fun i => ?_, ?_⟩
  · simpa only [err, Fin.snoc_castSucc, map_sub, sub_eq_zero] using hz' i.castSucc
  · simpa only [err, Fin.snoc_last, map_sub, sub_eq_zero] using hz' (Fin.last n)

/-- The algebraic diagonal step needs only finite interpolation and linear
dependence of evaluations on the functionals. -/
theorem interpolateOnSequence (ev : V →ₗ[𝕜] Module.Dual 𝕜 Y)
    (T : X → Y) (d : ℕ → Y) (bounded : ℕ → X → Prop)
    (hV : ¬ FiniteDimensional 𝕜 V)
    (lift : ∀ (n : ℕ) (f : Fin n → V), ∃ x : X,
      bounded n x ∧ ∀ i : Fin n, ev (f i) (T x) = ev (f i) (d n)) :
    ∃ f : ℕ → V, ∃ x : ℕ → X,
      (∀ n, LinearIndependent 𝕜 (fun i : Fin n => f i)) ∧
      (∀ n, bounded n (x n)) ∧ ∀ i j, ev (f i) (T (x j)) = ev (f i) (d j) := by
  obtain ⟨p, hgood⟩ := chooseFromPrefixes (DiagonalStep ev T d bounded)
    (fun n s => existsDiagonalStep ev T d bounded hV n s (lift n (fun i => (s i).1)))
  let f : ℕ → V := fun n => (p n).1
  let x : ℕ → X := fun n => (p n).2
  have hf : ∀ n, LinearIndependent 𝕜 (fun i : Fin n => f i) :=
    independentPrefixes (𝕜 := 𝕜) f (fun n => (hgood n).outside)
  refine ⟨f, x, hf, fun n => (hgood n).bound, ?_⟩
  intro i j
  rcases lt_trichotomy i j with hij | hij | hji
  · exact (hgood j).old ⟨i, hij⟩
  · subst j
    exact (hgood i).self
  · exact (hgood i).new ⟨j, hji⟩

end

section

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Diagonal interpolation, based on Acuaviva and Acuaviva, arXiv:2607.17388,
Lemma 7.6. A new lift matches the old functionals; a new functional kills all
the discrepancies of the lifts chosen so far. -/
theorem diagonalInterpolate (T : X →L[𝕜] Y) (Z : Submodule 𝕜 (StrongDual 𝕜 Y))
    (hZ : ¬ FiniteDimensional 𝕜 Z) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ z : Z, c * ‖(z : StrongDual 𝕜 Y)‖ ≤ ‖banachAdjoint T z‖)
    (d : ℕ → Y) :
    ∃ f : ℕ → Z, ∃ x : ℕ → X,
      (∀ n, LinearIndependent 𝕜 (fun i : Fin n => f i)) ∧
      (∀ n, ‖x n‖ ≤ (2 / c) * ‖d n‖) ∧
      ∀ i j, (f i : StrongDual 𝕜 Y) (T (x j)) = (f i : StrongDual 𝕜 Y) (d j) := by
  let ev : Z →ₗ[𝕜] Module.Dual 𝕜 Y := (ContinuousLinearMap.coeLM 𝕜).comp Z.subtype
  refine interpolateOnSequence (𝕜 := 𝕜) (V := Z) ev (fun x : X => T x) d
    (fun n x => ‖x‖ ≤ (2 / c) * ‖d n‖) hZ ?_
  intro n p
  let F : Submodule 𝕜 (StrongDual 𝕜 Y) :=
    Submodule.span 𝕜 (Set.range fun i => (p i : StrongDual 𝕜 Y))
  let : FiniteDimensional 𝕜 F := Module.Finite.span_of_finite 𝕜 (Set.finite_range _)
  have hF : F ≤ Z := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (p i).property)
  obtain ⟨x, hx, hmatch⟩ := finiteInterpolate T Z hc hbound F hF (d n)
  exact ⟨x, hx, fun i => hmatch ⟨p i, Submodule.subset_span (Set.mem_range_self i)⟩⟩

/-- An independent family of functionals that factors through a quotient forces
the quotient to be infinite dimensional. -/
theorem infiniteQuotient (Z : Submodule 𝕜 (StrongDual 𝕜 Y)) (f : ℕ → Z)
    (hf : ∀ n, LinearIndependent 𝕜 (fun i : Fin n => f i)) (K : Submodule 𝕜 Y)
    (hK : ∀ n, K ≤ (f n : StrongDual 𝕜 Y).ker) : ¬ FiniteDimensional 𝕜 (Y ⧸ K) := by
  intro hfd
  let L : Z →ₗ[𝕜] Module.Dual 𝕜 Y := (ContinuousLinearMap.coeLM 𝕜).comp Z.subtype
  have hL : Function.Injective L := by
    intro a b hab
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    exact LinearMap.congr_fun hab
  let g (n : ℕ) : Module.Dual 𝕜 (Y ⧸ K) := K.liftQ (f n : StrongDual 𝕜 Y).toLinearMap (hK n)
  have hgi (n : ℕ) : LinearIndependent 𝕜 (fun i : Fin n => g i) := by
    apply LinearIndependent.of_comp K.mkQ.dualMap
    change LinearIndependent 𝕜 (fun i : Fin n => L (f i))
    exact LinearIndependent.map_injOn (hf n) L hL.injOn
  let m := Module.finrank 𝕜 (Module.Dual 𝕜 (Y ⧸ K))
  have h := (hgi (m + 1)).fintype_card_le_finrank
  have : m + 1 ≤ m := by simpa only [Fintype.card_fin] using h
  omega

/-- Bounded lifts for a dense sequence suffice for surjectivity onto the quotient. -/
theorem quotientSurjectiveOfDenseLifts [CompleteSpace X] (T : X →L[𝕜] Y)
    (K : Submodule 𝕜 Y) (hK : IsClosed (K : Set Y))
    (d : ℕ → Y) (hd : DenseRange d) (x : ℕ → X) {C : ℝ} (hC : 0 ≤ C)
    (hn : ∀ n, ‖x n‖ ≤ C * ‖d n‖) (hm : ∀ n, K.mkQ (T (x n)) = K.mkQ (d n)) :
    Function.Surjective (fun v => K.mkQ (T v)) := by
  let : IsClosed (K : Set Y) := hK
  let S : X →L[𝕜] (Y ⧸ K) := K.mkQL.comp T
  change Function.Surjective S
  apply surjectiveOfApproximation S (C := 3 * C) (by positivity)
  intro u
  by_cases hu : u = 0
  · subst u
    exact ⟨0, by simp⟩
  have hup : 0 < ‖u‖ := norm_pos_iff.mpr hu
  obtain ⟨y, hy, hnorm⟩ := Submodule.Quotient.norm_mk_lt u hup
  obtain ⟨n, hdist⟩ := hd.exists_dist_lt y (ε := ‖u‖ / 2) (by positivity)
  rw [dist_eq_norm] at hdist
  refine ⟨x n, ?_, ?_⟩
  · change ‖u - K.mkQ (T (x n))‖ ≤ _
    rw [hm n]
    nth_rw 1 [← hy]
    change ‖K.mkQ y - K.mkQ (d n)‖ ≤ (1 / 2 : ℝ) * ‖u‖
    rw [← map_sub]
    exact (Submodule.Quotient.norm_mk_le K _).trans (by linarith)
  · have hd' : ‖d n‖ ≤ ‖y‖ + ‖y - d n‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le y (y - d n)
    calc
      ‖x n‖ ≤ C * ‖d n‖ := hn n
      _ ≤ C * (3 * ‖u‖) := mul_le_mul_of_nonneg_left (by linarith) hC
      _ = _ := by ring

end

end OMA.Mo98449Proof

open OMA.Mo98449Proof

/-- The diagonal interpolation argument of Acuaviva and Acuaviva, arXiv:2607.17388,
Section 7, gives bounded lifts of a dense sequence in an infinite-dimensional
quotient of the codomain. Completeness then gives surjectivity onto that quotient. -/
theorem OMA.solution : type_of% @OMA.S_mo_98449.main := by
  classical
  intro 𝕜 _ X Y _ _ _ _ _ _ _ _ _ _ T hT Z _ hZ hb
  obtain ⟨c, hc, hbound⟩ := hb
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq Y
  obtain ⟨f, x, hf, hx, hmatch⟩ := diagonalInterpolate T Z hZ hc hbound d
  let K : Submodule 𝕜 Y := ⨅ n : ℕ, (f n : StrongDual 𝕜 Y).ker
  have hK (n : ℕ) : K ≤ (f n : StrongDual 𝕜 Y).ker := iInf_le _ n
  have hclosed : IsClosed (K : Set Y) := by
    change IsClosed ((⨅ n : ℕ, (f n : StrongDual 𝕜 Y).ker : Submodule 𝕜 Y) : Set Y)
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun n => (f n : StrongDual 𝕜 Y).isClosed_ker
  have hlift (n : ℕ) : K.mkQ (T (x n)) = K.mkQ (d n) := by
    apply (Submodule.Quotient.eq K).mpr
    change (T (x n) - d n) ∈ ⨅ i : ℕ, (f i : StrongDual 𝕜 Y).ker
    rw [Submodule.mem_iInf]
    intro i
    change (f i : StrongDual 𝕜 Y) (T (x n) - d n) = 0
    rw [map_sub, hmatch i n, sub_self]
  exact hT K hclosed (infiniteQuotient Z f hf K hK)
    (quotientSurjectiveOfDenseLifts T K hclosed d hd x (by positivity) hx hlift)
