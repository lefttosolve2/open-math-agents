import OMAStatements.S_mo_364817

/-!
# Symmetric products of very ample line bundles on compact complex curves (MO 364817)

We answer all questions of Joseph Malkoun (MathOverflow 364817) in the affirmative for every
compact complex curve `X`, every very ample holomorphic line bundle `L` over `X`, and every
integer `n = d + 1 ≥ 2`:

1. **Osgood's lemma and holomorphic Newton theorem**: Every continuous separately holomorphic
   function `U → ℂ` on an open `U ⊆ (Fin d → ℂ)` is complex-analytic (`ContDiffOn ℂ ⊤`) via the
   iterated Cauchy integral formula and geometric power-series expansion on polydiscs. The Vieta map `SymProd ℂ d → (Fin d → ℂ)` is a
   homeomorphism whose local inverse is holomorphic off the simple-root locus and extends
   holomorphically across the discriminant by Riemann's removable singularity theorem.
2. **Symmetric product complex manifold and line-bundle descent**: Disjoint-union local curve
   charts composed with the Vieta map endow `SymProd X d` with its canonical `d`-dimensional
   complex manifold structure (`IsSymComplexManifold X d`), and local box-tensor frames assemble
   via `VectorBundleCore` into the descended holomorphic line bundle `Sym^d(L)`
   (`IsSymLineBundle L d SL`).
3. **Question 1**: `Sym^d(L)` is very ample. Finite-dimensionality of `H^0(Sym^d X, Sym^d L)`
   follows from inductive point-evaluation slicing into `H^0(X, L)^{⊗ d}`; point separation and
   holomorphic immersion follow from elementary-symmetric global sections built from a pair
   `s₀, s₁ ∈ H^0(X, L)` whose ratio `s₁ / s₀` separates finite point sets and has nonvanishing
   local chart derivatives at each support point of a given divisor.
4. **Question 2 and modified Question 2**: For every configuration `z ∈ C_{d+1}(X)` of `d + 1`
   distinct points, both the leave-one-out images `f(p_i)` and the diagonal images `f(q_i)` are
   projectively linearly independent, witnessed respectively by symmetric power sections
   `s_i^{⊠ d}` with `s_i(z_i) = 0` and `s_i(z_j) ≠ 0` (`j ≠ i`) and by symmetrized box-tensor
   sections `∑_{σ ∈ S_d} ⊠_l s_{σ(l)}` with `s_j(z_{i.succAbove j}) = 0` and `s_j(z_i) ≠ 0`.
-/

namespace Mo364817

open OMA.S_mo_364817 Bundle Filter Function MeasureTheory Metric Polynomial Set Topology
open scoped Manifold BigOperators

private theorem contDiffAt_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (t : Finset ι) {f : ι → E → ℂ} {x : E} (hf : ∀ i ∈ t, ContDiffAt ℂ ⊤ (f i) x) :
    ContDiffAt ℂ ⊤ (fun y => ∏ i ∈ t, f i y) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (contDiffAt_const (c := (1 : ℂ)))
  | @insert a t ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y =>
      Finset.prod_insert ha)

/-! ### Section 1: Osgood's lemma via the iterated Cauchy integral formula -/

private noncomputable def circlePt (z₀ : ℂ) (r θ : ℝ) : ℂ :=
  z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private theorem norm_circlePt_sub (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖circlePt z₀ r θ - z₀‖ = r := by
  simp [circlePt, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]

private noncomputable def polydiscMeasure (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m => volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))

private instance polydiscMeasure_isFinite (m : ℕ) : IsFiniteMeasure (polydiscMeasure m) := by
  unfold polydiscMeasure; infer_instance

private noncomputable def cauchyProdKernel {m : ℕ} (z₀ : Fin m → ℂ) (r : ℝ)
    (a : Fin m → ℕ) (z : Fin m → ℂ) (θ : Fin m → ℝ) : ℂ :=
  ∏ j : Fin m, (circlePt (z₀ j) r (θ j) - z j) ^ (-((a j + 1 : ℕ) : ℤ))

/-- Nondecreasing index tuples `Fin n → Fin m`, enumerating all degree-`n` monomials in `m`
variables without repetition. -/
private def monoList : (m n : ℕ) → List (Fin n → Fin m)
  | 0, 0 => [Fin.elim0]
  | 0, _ + 1 => []
  | m + 1, n =>
      (List.finRange (n + 1)).flatMap fun q =>
        (monoList m q.1).map fun σ k =>
          if hk : k.1 < q.1 then (σ ⟨k.1, hk⟩).castSucc else Fin.last m

private theorem monoList_length_le : ∀ m n : ℕ, (monoList m n).length ≤ 2 ^ (m + n)
  | 0, 0 => by simp [monoList]
  | 0, _ + 1 => by simp [monoList]
  | m + 1, n => by
      have hgeom : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), 2 ^ j ≤ 2 ^ (k + 1) := by
        intro k
        induction k with
        | zero => norm_num
        | succ k ih => rw [Finset.sum_range_succ, pow_succ _ (k + 1)]; omega
      have hlen : (monoList (m + 1) n).length = ∑ q : Fin (n + 1), (monoList m q.1).length := by
        simp [monoList, List.length_flatMap, Fin.sum_univ_def]
      rw [hlen]
      calc ∑ q : Fin (n + 1), (monoList m q.1).length
          ≤ ∑ q : Fin (n + 1), 2 ^ m * 2 ^ q.1 :=
            Finset.sum_le_sum fun q _ => by rw [← pow_add]; exact monoList_length_le m q.1
        _ = 2 ^ m * ∑ j ∈ Finset.range (n + 1), 2 ^ j := by
            rw [Fin.sum_univ_eq_sum_range (fun j => 2 ^ m * 2 ^ j) (n + 1), Finset.mul_sum]
        _ ≤ 2 ^ m * 2 ^ (n + 1) := Nat.mul_le_mul_left _ (hgeom n)
        _ = 2 ^ (m + 1 + n) := by rw [← pow_add]; congr 1; omega

private theorem monoList_prod_split {m n : ℕ} (q : Fin (n + 1)) (σ : Fin q.1 → Fin m)
    (α : Fin (m + 1) → ℂ) :
    (∏ k : Fin n, α (if hk : k.1 < q.1 then (σ ⟨k.1, hk⟩).castSucc else Fin.last m)) =
      (∏ j : Fin q.1, α (σ j).castSucc) * α (Fin.last m) ^ (n - q.1) := by
  classical
  have hq : q.1 ≤ n := Nat.lt_succ_iff.mp q.2
  let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n => k.1 < q.1
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin n => k.1 < q.1)]
  congr 1
  · exact Finset.prod_bij (fun (k : Fin n) (hk : k ∈ S) =>
        (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin q.1))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hq⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun k hk => congrArg α (dif_pos (Finset.mem_filter.mp hk).2))
  · have hc : ∏ k ∈ Finset.univ.filter (fun k : Fin n => ¬ k.1 < q.1),
        α (if hk : k.1 < q.1 then (σ ⟨k.1, hk⟩).castSucc else Fin.last m) =
        ∏ _k ∈ Finset.univ.filter (fun k : Fin n => ¬ k.1 < q.1), α (Fin.last m) :=
      Finset.prod_congr rfl fun k hk => congrArg α (dif_neg (Finset.mem_filter.mp hk).2)
    rw [hc, Finset.prod_const]
    congr 1
    have hcardS : S.card = q.1 :=
      (Finset.card_bij (fun (k : Fin n) (hk : k ∈ S) =>
          (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin q.1))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hq⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)).trans (Fintype.card_fin q.1)
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun k : Fin n => k.1 < q.1)
    rw [Finset.card_univ, Fintype.card_fin] at htot
    change S.card + _ = n at htot
    omega

private theorem hasSum_monoList :
    ∀ (m : ℕ) (α : Fin m → ℂ), (∀ j, ‖α j‖ < 1) →
      HasSum (fun n => ((monoList m n).map fun σ => ∏ k : Fin n, α (σ k)).sum)
        (∏ j : Fin m, (1 - α j)⁻¹) ∧
      Summable (fun n => ‖((monoList m n).map fun σ => ∏ k : Fin n, α (σ k)).sum‖)
  | 0, α, _ => by
      have h0 : ∀ n, ((monoList 0 n).map fun σ => ∏ k : Fin n, α (σ k)).sum =
          if n = 0 then (1 : ℂ) else 0
        | 0 => by simp [monoList]
        | _ + 1 => by simp [monoList]
      simp_rw [h0]
      refine ⟨by simpa using hasSum_ite_eq (0 : ℕ) (1 : ℂ),
        summable_of_ne_finset_zero (s := {0}) fun n hn => ?_⟩
      have hn0 : n ≠ 0 := fun h => hn (Finset.mem_singleton.mpr h)
      simp only [if_neg hn0, norm_zero]
  | m + 1, α, hα => by
      obtain ⟨hsum, hsnorm⟩ := hasSum_monoList m (α ∘ Fin.castSucc) fun j => hα j.castSucc
      have hgl : HasSum (fun k => α (Fin.last m) ^ k) (1 - α (Fin.last m))⁻¹ :=
        hasSum_geometric_of_norm_lt_one (hα (Fin.last m))
      have hgl_norm : Summable (fun k => ‖α (Fin.last m) ^ k‖) := by
        simp_rw [norm_pow]
        exact summable_geometric_of_lt_one (norm_nonneg _) (hα (Fin.last m))
      have hstep : ∀ n : ℕ,
          ((monoList (m + 1) n).map fun σ => ∏ k : Fin n, α (σ k)).sum =
            ∑ q ∈ Finset.range (n + 1),
              ((monoList m q).map fun σ => ∏ j : Fin q, (α ∘ Fin.castSucc) (σ j)).sum *
                α (Fin.last m) ^ (n - q) := fun n => by
        have hfl : ∀ (l : List (Fin (n + 1))) (g : Fin (n + 1) → List ℂ),
            (l.flatMap g).sum = (l.map fun x => (g x).sum).sum := by
          intro l g
          induction l with
          | nil => simp
          | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]
        have hfl0 := hfl (List.finRange (n + 1)) fun a =>
          ((monoList m a.1).map fun σ k =>
            if hk : k.1 < a.1 then (σ ⟨k.1, hk⟩).castSucc else Fin.last m).map
            fun σ => ∏ k : Fin n, α (σ k)
        rw [monoList, List.map_flatMap, hfl0,
          ← Fin.sum_univ_eq_sum_range
            (fun q => ((monoList m q).map fun σ => ∏ j : Fin q, (α ∘ Fin.castSucc) (σ j)).sum *
              α (Fin.last m) ^ (n - q)) (n + 1),
          Fin.sum_univ_def]
        congr 1
        refine List.map_congr_left fun q _ => ?_
        rw [List.map_map, ← List.sum_map_mul_right]
        congr 1
        exact List.map_congr_left fun σ _ => monoList_prod_split q σ α
      simp_rw [hstep]
      have hpc : (∏ j : Fin (m + 1), (1 - α j)⁻¹) =
          (∏ j : Fin m, (1 - (α ∘ Fin.castSucc) j)⁻¹) * (1 - α (Fin.last m))⁻¹ :=
        Fin.prod_univ_castSucc fun j => (1 - α j)⁻¹
      rw [hpc, ← hsum.tsum_eq, ← hgl.tsum_eq]
      exact ⟨hasSum_sum_range_mul_of_summable_norm hsnorm hgl_norm,
        summable_norm_sum_mul_range_of_summable_norm hsnorm hgl_norm⟩

private theorem list_norm_sum_le {E : Type*} [SeminormedAddCommGroup E] (l : List E) (c : ℝ) (h : ∀ x ∈ l, ‖x‖ ≤ c) : ‖l.sum‖ ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha : ‖a‖ ≤ c := h a List.mem_cons_self
    have hl : ‖l.sum‖ ≤ l.length * c := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    calc ‖a + l.sum‖ ≤ ‖a‖ + ‖l.sum‖ := norm_add_le _ _
      _ ≤ c + l.length * c := add_le_add ha hl
      _ = (↑l.length + 1) * c := by ring

/-- Complex-analyticity of a Cauchy product-kernel integral on the half-radius polydisc:
expanding `∏_j (w_j(θ) - (z₁_j + y_j))⁻¹` into its uniformly convergent geometric power series
yields `AnalyticOnNhd ℂ`, hence `ContDiffOn ℂ ⊤`. -/
private theorem contDiffOn_cauchyIntegral {m : ℕ} (z₀ : Fin m → ℂ) {r : ℝ} (hr : 0 < r)
    {φ : (Fin m → ℝ) → ℂ} (hφ : Continuous φ) {M : ℝ} (hM : ∀ θ, ‖φ θ‖ ≤ M) (hM0 : 0 ≤ M) :
    ContDiffOn ℂ ⊤
      (fun z => ∫ θ, φ θ * cauchyProdKernel z₀ r 0 z θ ∂polydiscMeasure m)
      {z | ∀ j, ‖z j - z₀ j‖ < r / 2} := by
  set F : (Fin m → ℂ) → ℂ :=
    fun z => ∫ θ, φ θ * cauchyProdKernel z₀ r 0 z θ ∂polydiscMeasure m
  suffices hA : AnalyticOnNhd ℂ F {z | ∀ j, ‖z j - z₀ j‖ < r / 2} from
    hA.contDiffOn_of_completeSpace
  intro z₁ hz₁
  have hsep : ∀ (θ : Fin m → ℝ) (j : Fin m), r / 2 ≤ ‖circlePt (z₀ j) r (θ j) - z₁ j‖ := by
    intro θ j
    have h1 := norm_sub_norm_le (circlePt (z₀ j) r (θ j) - z₀ j) (z₁ j - z₀ j)
    rw [sub_sub_sub_cancel_right, norm_circlePt_sub _ hr.le] at h1
    have hzj : ‖z₁ j - z₀ j‖ < r / 2 := hz₁ j
    linarith
  have hne1 : ∀ (θ : Fin m → ℝ) (j : Fin m), circlePt (z₀ j) r (θ j) - z₁ j ≠ 0 := fun θ j h0 => by
    have := hsep θ j; rw [h0, norm_zero] at this; linarith
  have hinv_le : ∀ (θ : Fin m → ℝ) (j : Fin m),
      ‖(circlePt (z₀ j) r (θ j) - z₁ j)⁻¹‖ ≤ 2 / r := fun θ j => by
    rw [norm_inv, show (2 : ℝ) / r = (r / 2)⁻¹ by field_simp]
    exact inv_anti₀ (half_pos hr) (hsep θ j)
  have hinv_cont : ∀ j : Fin m, Continuous fun θ : Fin m → ℝ =>
      (circlePt (z₀ j) r (θ j) - z₁ j)⁻¹ := fun j =>
    Continuous.inv₀
      ((continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const)))).sub
        continuous_const)
      fun θ => hne1 θ j
  let projProd : ∀ {n : ℕ}, (Fin n → Fin m) →
      ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin m → ℂ) ℂ := fun {n} σ =>
    (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ).compContinuousLinearMap
      fun k => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) (σ k)
  have hproj_norm : ∀ {n : ℕ} (σ : Fin n → Fin m), ‖projProd σ‖ ≤ 1 := fun {n} σ =>
    ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v => by
      simp only [projProd, ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.mkPiAlgebraFin_apply, ContinuousLinearMap.proj_apply,
        List.prod_ofFn, norm_prod, one_mul]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k _ => norm_le_pi_norm (v k) (σ k)
  let baseKer : (Fin m → ℝ) → ℂ := fun θ =>
    φ θ * ∏ j : Fin m, (circlePt (z₀ j) r (θ j) - z₁ j)⁻¹
  have hbase_cont : Continuous baseKer :=
    hφ.mul (continuous_finsetProd Finset.univ fun j _ => hinv_cont j)
  have hbase_le : ∀ θ, ‖baseKer θ‖ ≤ M * (2 / r) ^ m := fun θ => by
    simp only [baseKer, norm_mul, norm_prod]
    refine mul_le_mul (hM θ) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM0
    calc ∏ j : Fin m, ‖(circlePt (z₀ j) r (θ j) - z₁ j)⁻¹‖
        ≤ ∏ _j : Fin m, (2 / r) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => hinv_le θ j
      _ = (2 / r) ^ m := by simp [div_pow]
  let coeff : ∀ {n : ℕ}, (Fin n → Fin m) → ℂ := fun {n} σ =>
    ∫ θ, baseKer θ * (∏ k : Fin n, (circlePt (z₀ (σ k)) r (θ (σ k)) - z₁ (σ k))⁻¹)
      ∂polydiscMeasure m
  have hcoeff_le : ∀ {n : ℕ} (σ : Fin n → Fin m),
      ‖coeff σ‖ ≤ M * (2 / r) ^ m * (2 / r) ^ n * (polydiscMeasure m).real univ := fun {n} σ => by
    refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun θ => ?_)
    rw [norm_mul, norm_prod]
    refine mul_le_mul (hbase_le θ) ?_
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k _ => hinv_le θ (σ k)).trans_eq
      (by simp [div_pow])
  let p : FormalMultilinearSeries ℂ (Fin m → ℂ) ℂ := fun n =>
    ((monoList m n).map fun σ => coeff σ • projProd σ).sum
  let ρ₀ : NNReal := ⟨r / 8, by positivity⟩
  have hρ₀_pos : (0 : ENNReal) < (ρ₀ : ENNReal) :=
    ENNReal.coe_pos.mpr (Subtype.mk_lt_mk.mpr (by positivity))
  set C₀ : ℝ := M * (4 / r) ^ m * (polydiscMeasure m).real univ
  have hp_bound : ∀ n : ℕ, ‖p n‖ ≤ C₀ * (4 / r) ^ n := fun n => by
    have h1 : ‖p n‖ ≤ ((monoList m n).length : ℝ) *
        (M * (2 / r) ^ m * (2 / r) ^ n * (polydiscMeasure m).real univ) := by
      have haux := list_norm_sum_le ((monoList m n).map fun σ => coeff σ • projProd σ)
        (M * (2 / r) ^ m * (2 / r) ^ n * (polydiscMeasure m).real univ) fun L hL => by
        obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hL
        rw [norm_smul]
        exact (mul_le_mul (hcoeff_le σ) (hproj_norm σ) (norm_nonneg _) (by positivity)).trans_eq
          (mul_one _)
      simpa only [p, List.length_map] using haux
    have hlen : ((monoList m n).length : ℝ) ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ n := by
      rw [← pow_add]; exact_mod_cast monoList_length_le m n
    calc ‖p n‖ ≤ ((2 : ℝ) ^ m * (2 : ℝ) ^ n) *
          (M * (2 / r) ^ m * (2 / r) ^ n * (polydiscMeasure m).real univ) :=
            h1.trans (mul_le_mul_of_nonneg_right hlen (by positivity))
      _ = C₀ * (4 / r) ^ n := by
          simp only [C₀]
          rw [show (4 : ℝ) / r = 2 * (2 / r) by ring, mul_pow, mul_pow]
          ring
  refine HasFPowerSeriesOnBall.analyticAt ⟨p.le_radius_of_bound C₀ (r := ρ₀) fun n => ?_,
    hρ₀_pos, fun {y} hy => ?_⟩
  · calc ‖p n‖ * (ρ₀ : ℝ) ^ n ≤ C₀ * (4 / r) ^ n * (r / 8) ^ n :=
          mul_le_mul_of_nonneg_right (hp_bound n) (by positivity)
      _ = C₀ * ((1 / 2 : ℝ) ^ n) := by
          rw [mul_assoc, ← mul_pow,
            show (4 : ℝ) / r * (r / 8) = 1 / 2 by field_simp; ring]
      _ ≤ C₀ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num))
          (by positivity)
      _ = C₀ := mul_one _
  · have hy_lt : ‖y‖ < r / 8 := by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_coe] at hy
      exact hy
    have hyj : ∀ j : Fin m, ‖y j‖ ≤ r / 8 := fun j => (norm_le_pi_norm y j).trans hy_lt.le
    let α : (Fin m → ℝ) → Fin m → ℂ := fun θ j =>
      y j * (circlePt (z₀ j) r (θ j) - z₁ j)⁻¹
    have hα_le : ∀ θ j, ‖α θ j‖ ≤ 1 / 4 := fun θ j => by
      rw [norm_mul]
      calc ‖y j‖ * ‖(circlePt (z₀ j) r (θ j) - z₁ j)⁻¹‖
          ≤ (r / 8) * (2 / r) :=
            mul_le_mul (hyj j) (hinv_le θ j) (norm_nonneg _) (by positivity)
        _ = 1 / 4 := by field_simp; ring
    let g : ℕ → (Fin m → ℝ) → ℂ := fun n θ =>
      baseKer θ * ((monoList m n).map fun σ => ∏ k : Fin n, α θ (σ k)).sum
    have hlist_cont : ∀ {n : ℕ} (l : List (Fin n → Fin m)),
        Continuous fun θ => (l.map fun σ => ∏ k : Fin n, α θ (σ k)).sum := by
      intro n l
      induction l with
      | nil => simpa using continuous_const
      | cons σ l ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (continuous_finsetProd Finset.univ fun k _ =>
          continuous_const.mul (hinv_cont (σ k))).add ih
    have hg_cont : ∀ n, Continuous (g n) := fun n => hbase_cont.mul (hlist_cont (monoList m n))
    set K₀ : ℝ := M * (4 / r) ^ m
    have hg_le : ∀ n θ, ‖g n θ‖ ≤ K₀ * (1 / 2 : ℝ) ^ n := fun n θ => by
      rw [norm_mul]
      have hs : ‖((monoList m n).map fun σ => ∏ k : Fin n, α θ (σ k)).sum‖ ≤
          ((2 : ℝ) ^ m * (2 : ℝ) ^ n) * (1 / 4 : ℝ) ^ n := by
        have h1 : ‖((monoList m n).map fun σ => ∏ k : Fin n, α θ (σ k)).sum‖ ≤
            ((monoList m n).length : ℝ) * (1 / 4 : ℝ) ^ n := by
          have haux := list_norm_sum_le ((monoList m n).map fun σ => ∏ k : Fin n, α θ (σ k))
            ((1 / 4 : ℝ) ^ n) fun c hc => by
            obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hc
            rw [norm_prod]
            exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k _ => hα_le θ (σ k)).trans_eq
              (by simp)
          simpa only [List.length_map] using haux
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        rw [← pow_add]; exact_mod_cast monoList_length_le m n
      calc ‖baseKer θ‖ * ‖((monoList m n).map fun σ => ∏ k : Fin n, α θ (σ k)).sum‖
          ≤ (M * (2 / r) ^ m) * (((2 : ℝ) ^ m * (2 : ℝ) ^ n) * (1 / 4 : ℝ) ^ n) :=
            mul_le_mul (hbase_le θ) hs (norm_nonneg _) (by positivity)
        _ = K₀ * (1 / 2 : ℝ) ^ n := by
            simp only [K₀]
            rw [show (4 : ℝ) / r = 2 * (2 / r) by ring, mul_pow,
              show (1 / 2 : ℝ) = 2 * (1 / 4) by norm_num, mul_pow]
            ring
    have hpn_eq : ∀ n, p n (fun _ => y) = ∫ θ, g n θ ∂polydiscMeasure m := fun n => by
      have hlist : ∀ l : List (Fin n → Fin m),
          ((l.map fun σ => coeff σ • projProd σ).sum) (fun _ => y) =
            ∫ θ, baseKer θ * (l.map fun σ => ∏ k : Fin n, α θ (σ k)).sum ∂polydiscMeasure m := by
        intro l
        induction l with
        | nil => simp
        | cons σ l ih =>
          have hσ_int : Integrable (fun θ => baseKer θ * ∏ k : Fin n, α θ (σ k))
              (polydiscMeasure m) :=
            Integrable.of_bound
              (hbase_cont.mul (continuous_finsetProd Finset.univ fun k _ =>
                continuous_const.mul (hinv_cont (σ k)))).aestronglyMeasurable
              (M * (2 / r) ^ m * (1 / 4 : ℝ) ^ n)
              (Eventually.of_forall fun θ => by
                rw [norm_mul, norm_prod]
                refine mul_le_mul (hbase_le θ) ?_
                  (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
                calc ∏ k : Fin n, ‖α θ (σ k)‖ ≤ ∏ _k : Fin n, (1 / 4 : ℝ) :=
                      Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k _ => hα_le θ (σ k)
                  _ = (1 / 4 : ℝ) ^ n := by simp)
          have hl_int : Integrable
              (fun θ => baseKer θ * (l.map fun τ => ∏ k : Fin n, α θ (τ k)).sum)
              (polydiscMeasure m) :=
            Integrable.of_bound (hbase_cont.mul (hlist_cont l)).aestronglyMeasurable
              (M * (2 / r) ^ m * (l.length * (1 / 4 : ℝ) ^ n))
              (Eventually.of_forall fun θ => by
                rw [norm_mul]
                have haux := list_norm_sum_le (l.map fun τ => ∏ k : Fin n, α θ (τ k))
                  ((1 / 4 : ℝ) ^ n) fun c hc => by
                  obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hc
                  rw [norm_prod]
                  exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k _ =>
                    hα_le θ (τ k)).trans_eq (by simp)
                exact mul_le_mul (hbase_le θ) (by simpa only [List.length_map] using haux)
                  (norm_nonneg _) (by positivity))
          simp only [List.map_cons, List.sum_cons, add_apply, smul_apply, smul_eq_mul, ih, mul_add]
          rw [integral_add hσ_int hl_int]
          congr 1
          have hpr : (projProd σ) (fun _ => y) = ∏ k : Fin n, y (σ k) := by
            simp [projProd, List.prod_ofFn]
          rw [hpr, ← integral_mul_const]
          refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
          simp only [α, mul_assoc, Finset.prod_mul_distrib]
          ring
      exact hlist (monoList m n)
    have hsum_p : Summable fun n => p n (fun _ => y) :=
      Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left C₀)
        fun n => by
          calc ‖p n (fun _ => y)‖ ≤ ‖p n‖ * ∏ _k : Fin n, ‖y‖ :=
                ContinuousMultilinearMap.le_opNorm (p n) _
            _ ≤ (C₀ * (4 / r) ^ n) * (r / 8) ^ n := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                exact mul_le_mul (hp_bound n) (pow_le_pow_left₀ (norm_nonneg _) hy_lt.le n)
                  (by positivity) (by positivity)
            _ = C₀ * (1 / 2 : ℝ) ^ n := by
                rw [mul_assoc, ← mul_pow, show (4 : ℝ) / r * (r / 8) = 1 / 2 by field_simp; ring]
    have htend : Tendsto (fun N => ∑ n ∈ Finset.range N, p n (fun _ => y)) atTop
        (𝓝 (F (z₁ + y))) := by
      have hsum_eq : ∀ N, (∑ n ∈ Finset.range N, p n (fun _ => y)) =
          ∫ θ, (∑ n ∈ Finset.range N, g n θ) ∂polydiscMeasure m := fun N => by
        simp_rw [hpn_eq]
        exact (integral_finsetSum (Finset.range N) fun n _ =>
          Integrable.of_bound (hg_cont n).aestronglyMeasurable (K₀ * (1 / 2 : ℝ) ^ n)
            (Eventually.of_forall fun θ => hg_le n θ)).symm
      simp_rw [hsum_eq]
      refine tendsto_integral_of_dominated_convergence (fun _ => 2 * K₀)
        (fun N => (continuous_finsetSum _ fun n _ => hg_cont n).aestronglyMeasurable)
        (integrable_const (2 * K₀))
        (fun N => Eventually.of_forall fun θ => ?_)
        (Eventually.of_forall fun θ => ?_)
      · calc ‖∑ n ∈ Finset.range N, g n θ‖
            ≤ ∑ n ∈ Finset.range N, ‖g n θ‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.range N, K₀ * (1 / 2 : ℝ) ^ n :=
              Finset.sum_le_sum fun n _ => hg_le n θ
          _ = K₀ * ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n := (Finset.mul_sum _ _ _).symm
          _ ≤ K₀ * 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
              have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
              rw [show ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N by ring]
              linarith
          _ = 2 * K₀ := mul_comm _ _
      · have hpt := ((hasSum_monoList m (α θ) fun j =>
            lt_of_le_of_lt (hα_le θ j) (by norm_num)).1.mul_left (baseKer θ)).tendsto_sum_nat
        have hker : baseKer θ * (∏ j : Fin m, (1 - α θ j)⁻¹) =
            φ θ * cauchyProdKernel z₀ r 0 (z₁ + y) θ := by
          simp only [baseKer, cauchyProdKernel, mul_assoc]
          congr 1
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          have hw : circlePt (z₀ j) r (θ j) - z₁ j ≠ 0 := hne1 θ j
          simp only [α, Pi.add_apply, Pi.zero_apply, zero_add, Nat.cast_one, zpow_neg_one, ← mul_inv]
          congr 1
          rw [mul_sub, mul_one, mul_comm (y j), mul_inv_cancel_left₀ hw, sub_sub]
        rw [← hker]
        simpa only [g, Finset.mul_sum] using hpt
    exact tendsto_nhds_unique hsum_p.hasSum.tendsto_sum_nat htend ▸ hsum_p.hasSum

private theorem iterated_cauchy_polydisc :
    ∀ (m : ℕ) (z₀ : Fin m → ℂ) {r : ℝ} (_ : 0 < r) (f : (Fin m → ℂ) → ℂ),
      ContinuousOn f {z | ∀ j, ‖z j - z₀ j‖ ≤ r} →
      (∀ z, (∀ j, ‖z j - z₀ j‖ ≤ r) → ∀ j,
        DifferentiableAt ℂ (fun t => f (Function.update z j t)) (z j)) →
      ∀ z, (∀ j, ‖z j - z₀ j‖ < r) →
        f z = (2 * Real.pi * Complex.I)⁻¹ ^ m *
          ∫ θ, (f (fun j => circlePt (z₀ j) r (θ j)) *
            ∏ j : Fin m, ((r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I) * Complex.I)) *
            cauchyProdKernel z₀ r 0 z θ ∂polydiscMeasure m
  | 0, z₀, r, _, f, _, _, z, _ => by
    have hz0 : ∀ θ : Fin 0 → ℝ, (fun j : Fin 0 => circlePt (z₀ j) r (θ j)) = z :=
      fun _ => Subsingleton.elim _ _
    have hpm : (polydiscMeasure 0) Set.univ = 1 := by simp [polydiscMeasure]
    simp [cauchyProdKernel, hz0, Measure.real, hpm]
  | m + 1, z₀, r, hr, f, hfc, hfd, z, hz => by
    have h1d : f z = (2 * Real.pi * Complex.I)⁻¹ *
        (∮ ζ in C(z₀ 0, r), (ζ - z 0)⁻¹ • f (Function.update z 0 ζ)) := by
      have hg_cont : ContinuousOn (fun ζ => f (Function.update z 0 ζ))
          (Metric.closedBall (z₀ 0) r) := by
        refine hfc.comp (continuous_pi fun j => ?_).continuousOn fun ζ hζ j => ?_
        · by_cases hj : j = 0
          · subst hj; simpa [Function.update_self] using continuous_id'
          · simpa [Function.update_of_ne hj] using continuous_const
        · by_cases hj : j = 0
          · subst hj; simpa [Metric.mem_closedBall, dist_eq_norm] using hζ
          · simpa [Function.update_of_ne hj] using (hz j).le
      have hg_diff : ∀ ζ ∈ Metric.ball (z₀ 0) r \ (∅ : Set ℂ),
          DifferentiableAt ℂ (fun t => f (Function.update z 0 t)) ζ := fun ζ ⟨hζ, _⟩ => by
        have := hfd (Function.update z 0 ζ) (fun j => by
          by_cases hj : j = 0
          · subst hj; exact (by simpa [Metric.mem_ball, dist_eq_norm] using hζ : ‖ζ - z₀ 0‖ < r).le
          · simpa [Function.update_of_ne hj] using (hz j).le) 0
        simpa [Function.update_self] using this
      have hc :=
        Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
          (c := z₀ 0) (R := r) (w := z 0) (s := ∅) Set.countable_empty
          (by simpa [Metric.mem_ball, dist_eq_norm] using hz 0) hg_cont hg_diff
      simpa [Function.update_self, smul_eq_mul] using hc.symm
    have hcm : ∀ θ₀ : ℝ, circleMap (z₀ 0) r θ₀ = circlePt (z₀ 0) r θ₀ := fun _ => by
      simp [circleMap, circlePt, mul_comm]
    have hdm : ∀ θ₀ : ℝ, deriv (circleMap (z₀ 0) r) θ₀ =
        (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) * Complex.I := fun θ₀ => by
      rw [deriv_circleMap]; unfold circleMap; ring
    have htail : ∀ θ₀ : ℝ, f (Function.update z 0 (circleMap (z₀ 0) r θ₀)) =
        (2 * Real.pi * Complex.I)⁻¹ ^ m *
          ∫ θt : Fin m → ℝ,
            (f (Fin.cons (circlePt (z₀ 0) r θ₀) (fun j => circlePt (z₀ j.succ) r (θt j))) *
              ∏ j : Fin m, ((r : ℂ) * Complex.exp ((θt j : ℂ) * Complex.I) * Complex.I)) *
              cauchyProdKernel (Fin.tail z₀) r 0 (Fin.tail z) θt ∂polydiscMeasure m := by
      intro θ₀
      let g : (Fin m → ℂ) → ℂ := fun w => f (Fin.cons (circlePt (z₀ 0) r θ₀) w)
      have hgc : ContinuousOn g {w | ∀ j, ‖w j - z₀ j.succ‖ ≤ r} := by
        refine hfc.comp (continuous_pi fun k =>
          Fin.cases continuous_const (fun j => continuous_apply j) k).continuousOn fun w hw k =>
          Fin.cases (by simp [norm_circlePt_sub (z₀ 0) hr.le]) (fun j => hw j) k
      have hgd : ∀ w, (∀ j, ‖w j - z₀ j.succ‖ ≤ r) → ∀ j,
          DifferentiableAt ℂ (fun t => g (Function.update w j t)) (w j) := fun w hw j => by
        have h := hfd (Fin.cons (circlePt (z₀ 0) r θ₀) w)
          (fun k => Fin.cases (by simp [norm_circlePt_sub (z₀ 0) hr.le]) (fun i => hw i) k) j.succ
        have heq : (fun t => f (Function.update (Fin.cons (circlePt (z₀ 0) r θ₀) w) j.succ t)) =
            fun t => g (Function.update w j t) := by
          ext t; congr 1; ext k
          refine Fin.cases ?_ (fun i => ?_) k
          · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]; simp
          · by_cases hi : i = j
            · subst hi; simp
            · simp [hi, (Fin.succ_injective _).ne hi]
        simpa [heq] using h
      have hupd : Function.update z 0 (circleMap (z₀ 0) r θ₀) =
          Fin.cons (circlePt (z₀ 0) r θ₀) (Fin.tail z) := by
        ext k; refine Fin.cases (by simp [hcm]) (fun i => by simp [Fin.tail]) k
      rw [hupd]
      exact iterated_cauchy_polydisc m (Fin.tail z₀) hr g hgc hgd (Fin.tail z) fun j => hz j.succ
    set μ₁ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
    set G : (Fin (m + 1) → ℝ) → ℂ := fun θ =>
      (f (fun j => circlePt (z₀ j) r (θ j)) *
        ∏ j : Fin (m + 1), ((r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I) * Complex.I)) *
        cauchyProdKernel z₀ r 0 z θ
    have hGc : Continuous G := by
      have hcp : Continuous (fun θ : Fin (m + 1) → ℝ => fun j => circlePt (z₀ j) r (θ j)) :=
        continuous_pi fun j => continuous_const.add (continuous_const.mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_apply j)).mul continuous_const)))
      have hfc' : Continuous (fun θ : Fin (m + 1) → ℝ => f (fun j => circlePt (z₀ j) r (θ j))) :=
        hfc.comp_continuous hcp fun θ j => by simp [norm_circlePt_sub (z₀ j) hr.le]
      refine (hfc'.mul (continuous_finsetProd _ fun j _ =>
        (continuous_const.mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const))).mul
          continuous_const)).mul
        (continuous_finsetProd _ fun j _ => Continuous.zpow₀
          (((continuous_apply j).comp hcp).sub continuous_const) _ fun θ => Or.inl fun h => ?_)
      have h0 : circlePt (z₀ j) r (θ j) - z j = 0 := h
      have h1 := norm_sub_norm_le (circlePt (z₀ j) r (θ j) - z₀ j) (z j - z₀ j)
      rw [sub_sub_sub_cancel_right, norm_circlePt_sub (z₀ j) hr.le, h0, norm_zero] at h1
      linarith [hz j]
    have hGint : Integrable G (polydiscMeasure (m + 1)) := by
      have hK : IsCompact {w : Fin (m + 1) → ℂ | ∀ j, ‖w j - z₀ j‖ ≤ r} := by
        have heq : {w : Fin (m + 1) → ℂ | ∀ j, ‖w j - z₀ j‖ ≤ r} =
            Set.univ.pi fun j => Metric.closedBall (z₀ j) r := by
          ext w; simp [Metric.mem_closedBall, dist_eq_norm]
        rw [heq]; exact isCompact_univ_pi fun _ => isCompact_closedBall _ _
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hfc
      refine ⟨hGc.aestronglyMeasurable, HasFiniteIntegral.of_bounded
        (C := M * r ^ (m + 1) * ∏ j : Fin (m + 1), (r - ‖z j - z₀ j‖)⁻¹) (ae_of_all _ fun θ => ?_)⟩
      simp only [G, cauchyProdKernel, norm_mul, norm_prod, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Pi.zero_apply, zero_add,
        Nat.cast_one, zpow_neg_one, norm_inv]
      refine mul_le_mul (mul_le_mul_of_nonneg_right
        (hM _ fun j => by simp [norm_circlePt_sub (z₀ j) hr.le]) (by positivity))
        (Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => inv_anti₀
          (sub_pos.mpr (hz j)) ?_) (by positivity)
        (by have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z₀ fun j => by simp [hr.le]); positivity)
      have h1 := norm_sub_norm_le (circlePt (z₀ j) r (θ j) - z₀ j) (z j - z₀ j)
      rw [sub_sub_sub_cancel_right, norm_circlePt_sub (z₀ j) hr.le] at h1; linarith
    have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
        (μ₁.prod (polydiscMeasure m)) (polydiscMeasure (m + 1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ₁) 0).symm
    have hfub : ∫ θ, G θ ∂polydiscMeasure (m + 1) =
        ∫ θ₀, (∫ θt, G (Fin.cons θ₀ θt) ∂polydiscMeasure m) ∂μ₁ := by
      have h1 := hmp.integral_comp' G
      have hi : Integrable (G ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm)
          (μ₁.prod (polydiscMeasure m)) :=
        (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hGint
      rw [← h1]
      exact (MeasureTheory.integral_prod
        (G ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm) hi).trans
        (integral_congr_ae (ae_of_all _ fun θ₀ => integral_congr_ae (ae_of_all _ fun θt => by
          change G ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm (θ₀, θt)) =
            G (Fin.cons θ₀ θt)
          congr 1; ext k; exact Fin.cases rfl (fun _ => rfl) k)))
    rw [h1d, circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      pow_succ', hfub, mul_assoc ((2 * (Real.pi : ℂ) * Complex.I)⁻¹)]
    refine congrArg ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ·) ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (s := Ioc (0 : ℝ) (2 * Real.pi)) measurableSet_Ioc fun θ₀ _ => ?_
    rw [smul_eq_mul, smul_eq_mul, hdm, htail, hcm]
    have hpull : ∀ c₁ c₂ : ℂ, c₁ * (c₂ * ((2 * Real.pi * Complex.I)⁻¹ ^ m *
        ∫ θt, (f (Fin.cons (circlePt (z₀ 0) r θ₀) (fun j => circlePt (z₀ j.succ) r (θt j))) *
          ∏ j : Fin m, ((r : ℂ) * Complex.exp ((θt j : ℂ) * Complex.I) * Complex.I)) *
          cauchyProdKernel (Fin.tail z₀) r 0 (Fin.tail z) θt ∂polydiscMeasure m)) =
        (2 * Real.pi * Complex.I)⁻¹ ^ m *
          ∫ θt, (c₁ * c₂) *
            ((f (Fin.cons (circlePt (z₀ 0) r θ₀) (fun j => circlePt (z₀ j.succ) r (θt j))) *
              ∏ j : Fin m, ((r : ℂ) * Complex.exp ((θt j : ℂ) * Complex.I) * Complex.I)) *
              cauchyProdKernel (Fin.tail z₀) r 0 (Fin.tail z) θt) ∂polydiscMeasure m := by
      intro c₁ c₂; rw [integral_const_mul]; ring
    rw [hpull]; congr 1; congr 1; ext θt
    simp only [G, cauchyProdKernel, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail,
      Pi.zero_apply, zero_add, Nat.cast_one, zpow_neg_one]
    have hfn : (fun j : Fin (m + 1) => circlePt (z₀ j) r (Fin.cons (α := fun _ => ℝ) θ₀ θt j)) =
        Fin.cons (circlePt (z₀ 0) r θ₀) (fun j => circlePt (z₀ j.succ) r (θt j)) := by
      ext k; exact Fin.cases rfl (fun _ => rfl) k
    rw [hfn]; ring

/-- **Osgood's lemma**: a continuous function on an open subset of `ℂ^m` that is complex
differentiable in each coordinate separately is `C^∞`-holomorphic (`ContDiffOn ℂ ⊤`). -/
private theorem osgood_contDiffOn {m : ℕ} {U : Set (Fin m → ℂ)} (hU : IsOpen U)
    {f : (Fin m → ℂ) → ℂ} (hfc : ContinuousOn f U)
    (hfd : ∀ z ∈ U, ∀ j : Fin m, DifferentiableAt ℂ (fun t => f (Function.update z j t)) (z j)) :
    ContDiffOn ℂ ⊤ f U := by
  intro z₀ hz₀
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  set ρ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have hsub : {z : Fin m → ℂ | ∀ j, ‖z j - z₀ j‖ ≤ ρ} ⊆ U := fun z hz =>
    hrU (Metric.mem_ball.mpr ((dist_pi_lt_iff hr).mpr fun j => by
      have hzj : ‖z j - z₀ j‖ ≤ r / 2 := hz j
      rw [dist_eq_norm]; linarith))
  set φ : (Fin m → ℝ) → ℂ := fun θ =>
    f (fun j => circlePt (z₀ j) ρ (θ j)) *
      ∏ j : Fin m, ((ρ : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I) * Complex.I)
  have hφc : Continuous φ := by
    have hcp : Continuous (fun θ : Fin m → ℝ => fun j => circlePt (z₀ j) ρ (θ j)) :=
      continuous_pi fun j => continuous_const.add (continuous_const.mul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const)))
    have hcm : ∀ θ : Fin m → ℝ, (fun j => circlePt (z₀ j) ρ (θ j)) ∈ U := fun θ =>
      hsub fun j => by rw [norm_circlePt_sub (z₀ j) hρ.le]
    refine (hfc.comp_continuous hcp hcm).mul
      (continuous_finsetProd _ fun j _ => (continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const))).mul
        continuous_const)
  have hK : IsCompact {z : Fin m → ℂ | ∀ j, ‖z j - z₀ j‖ ≤ ρ} := by
    have : {z : Fin m → ℂ | ∀ j, ‖z j - z₀ j‖ ≤ ρ} =
        Set.univ.pi fun j => Metric.closedBall (z₀ j) ρ := by
      ext z; simp [Metric.mem_closedBall, dist_eq_norm]
    rw [this]; exact isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hfc.mono hsub)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z₀ fun _ => by simp [hρ.le])
  have hφb : ∀ θ, ‖φ θ‖ ≤ M * ρ ^ m := fun θ => by
    simp only [φ, norm_mul, norm_prod, Complex.norm_exp_ofReal_mul_I, Complex.norm_I,
      Complex.norm_real, Real.norm_of_nonneg hρ.le, mul_one, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hM _ fun j => by simp [norm_circlePt_sub (z₀ j) hρ.le])
      (pow_nonneg hρ.le m)
  set B : Set (Fin m → ℂ) := {z | ∀ j, ‖z j - z₀ j‖ < ρ / 2}
  have hBo : IsOpen B := by
    have : B = ⋂ j : Fin m, {z | ‖z j - z₀ j‖ < ρ / 2} := by ext; simp [B]
    rw [this]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt ((continuous_apply j).sub continuous_const).norm continuous_const
  have hz₀B : z₀ ∈ B := fun _ => by simp [half_pos hρ]
  have hcd : ContDiffOn ℂ ⊤ f B :=
    (contDiffOn_const.mul
      (contDiffOn_cauchyIntegral z₀ hρ hφc hφb (mul_nonneg hM0 (pow_nonneg hρ.le m)))).congr
      fun z hz => iterated_cauchy_polydisc m z₀ hρ f (hfc.mono hsub)
        (fun w hw j => hfd w (hsub hw) j) z fun j => by linarith [hz j]
  exact (hcd.contDiffAt (hBo.mem_nhds hz₀B)).contDiffWithinAt

/-! ### Section 2: Vieta homeomorphism and holomorphic Newton theorem -/

private noncomputable def tuplePoly {m : ℕ} (w : Fin m → ℂ) : ℂ[X] :=
  ∏ i : Fin m, (Polynomial.X - Polynomial.C (w i))

private noncomputable def coeffPoly {m : ℕ} (c : Fin m → ℂ) : ℂ[X] :=
  Polynomial.X ^ m + ∑ k : Fin m, Polynomial.C (c k) * Polynomial.X ^ k.1

private noncomputable def vieta {m : ℕ} (w : Fin m → ℂ) : Fin m → ℂ :=
  fun k => (tuplePoly w).coeff k.1

private theorem tuplePoly_monic {m : ℕ} (w : Fin m → ℂ) : (tuplePoly w).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

private theorem tuplePoly_natDegree {m : ℕ} (w : Fin m → ℂ) : (tuplePoly w).natDegree = m := by
  rw [tuplePoly, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (w i)]; simp

private theorem coeffPoly_coeff_lt {m : ℕ} (c : Fin m → ℂ) (k : Fin m) :
    (coeffPoly c).coeff k.1 = c k := by
  simp only [coeffPoly, coeff_add, coeff_X_pow, if_neg (Nat.ne_of_lt k.2), zero_add, finsetSum_coeff, coeff_C_mul]
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [Fin.val_ne_of_ne hj.symm]) (by simp)]
  simp

private theorem coeffPoly_monic_natDegree {m : ℕ} (c : Fin m → ℂ) :
    (coeffPoly c).Monic ∧ (coeffPoly c).natDegree = m := by
  have hlt : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      (C (c k) * X ^ k.1).degree < (X ^ m : ℂ[X]).degree := fun k _ => by
    rw [degree_X_pow]
    exact (degree_C_mul_X_pow_le k.1 (c k)).trans_lt (WithBot.coe_lt_coe.mpr k.2)
  have hd : (∑ k : Fin m, C (c k) * X ^ k.1).degree < (X ^ m : ℂ[X]).degree :=
    (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (by rw [degree_X_pow]; exact WithBot.bot_lt_coe m)).mpr hlt)
  refine ⟨(monic_X_pow m).add_of_left hd, ?_⟩
  rw [coeffPoly, natDegree_add_eq_left_of_degree_lt hd, natDegree_X_pow]

private theorem coeffPoly_vieta {m : ℕ} (w : Fin m → ℂ) : coeffPoly (vieta w) = tuplePoly w := by
  ext n
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · exact coeffPoly_coeff_lt (vieta w) ⟨n, hlt⟩
  · have h1 : (coeffPoly (vieta w)).coeff n = 1 := by
      have ⟨hm, hd⟩ := coeffPoly_monic_natDegree (vieta w)
      simpa [Polynomial.leadingCoeff, hd] using hm.leadingCoeff
    have h2 : (tuplePoly w).coeff n = 1 := by
      simpa [Polynomial.leadingCoeff, tuplePoly_natDegree w] using (tuplePoly_monic w).leadingCoeff
    rw [h1, h2]
  · rw [coeff_eq_zero_of_natDegree_lt (by rwa [(coeffPoly_monic_natDegree (vieta w)).2]),
      coeff_eq_zero_of_natDegree_lt (by rwa [tuplePoly_natDegree])]

private theorem tuplePoly_perm {m : ℕ} (w : Fin m → ℂ) (σ : Equiv.Perm (Fin m)) :
    tuplePoly (w ∘ σ) = tuplePoly w :=
  Equiv.prod_comp σ fun i => X - C (w i)

private theorem vieta_perm {m : ℕ} (w : Fin m → ℂ) (σ : Equiv.Perm (Fin m)) :
    vieta (w ∘ σ) = vieta w := by
  ext k; simp [vieta, tuplePoly_perm]

private theorem tuplePoly_eq_iff {m : ℕ} {w₁ w₂ : Fin m → ℂ} :
    tuplePoly w₁ = tuplePoly w₂ ↔ ∃ σ : Equiv.Perm (Fin m), w₁ ∘ σ = w₂ := by
  refine ⟨fun h => ?_, fun ⟨σ, h⟩ => h ▸ (tuplePoly_perm w₁ σ).symm⟩
  have hr : (Multiset.ofList (List.ofFn w₁)) = Multiset.ofList (List.ofFn w₂) := by
    have hroots : ∀ w : Fin m → ℂ, (tuplePoly w).roots = Multiset.ofList (List.ofFn w) := fun w => by
      have hp : tuplePoly w = ((Multiset.ofList (List.ofFn w)).map fun a => X - C a).prod := by
        simp [tuplePoly, List.prod_ofFn]
      rw [hp, Polynomial.roots_multiset_prod_X_sub_C]
    rw [← hroots w₁, h, hroots w₂]
  have hbij := List.perm_iff_count.mp (Multiset.coe_eq_coe.mp hr)
  classical
  have hcard : ∀ z : ℂ, (Finset.univ.filter fun i => w₁ i = z).card =
      (Finset.univ.filter fun i => w₂ i = z).card := fun z => by
    have hc : ∀ w : Fin m → ℂ, (List.ofFn w).count z = (Finset.univ.filter fun i => w i = z).card := by
      intro w; rw [List.ofFn_eq_map, List.count_eq_length_filter]
      have : ((List.finRange m).map w).filter (· == z) =
          ((List.finRange m).filter (fun i => w i == z)).map w := by rw [List.filter_map]; rfl
      rw [this, List.length_map, ← List.toFinset_card_of_nodup
        ((List.nodup_finRange m).filter _)]
      congr 1; ext i; simp
    rw [← hc w₁, ← hc w₂, hbij z]
  let ez : ∀ z : ℂ, {i : Fin m // w₁ i = z} ≃ {i : Fin m // w₂ i = z} := fun z =>
    Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using hcard z)
  exact ⟨((Equiv.sigmaFiberEquiv w₂).symm.trans (Equiv.sigmaCongrRight fun z => (ez z).symm)).trans
    (Equiv.sigmaFiberEquiv w₁), funext fun i => ((ez (w₂ i)).symm ⟨i, rfl⟩).2⟩

private theorem vieta_contDiff (m : ℕ) : ContDiff ℂ ⊤ (vieta (m := m)) := by
  rw [contDiff_pi]
  intro k
  have hclm : ∀ n : ℕ, ContDiff ℂ ⊤ (fun w : Fin m → ℂ => (tuplePoly w).coeff n) := by
    suffices ∀ (S : Finset (Fin m)) (n : ℕ),
        ContDiff ℂ ⊤ (fun w : Fin m → ℂ => (∏ i ∈ S, (X - C (w i))).coeff n) from
      fun n => this Finset.univ n
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => intro n; simpa using contDiff_const
    | @insert a S ha ih =>
      intro n
      have heq : (fun w : Fin m → ℂ => (∏ i ∈ insert a S, (X - C (w i))).coeff n) =
          fun w => (if n = 0 then 0 else (∏ i ∈ S, (X - C (w i))).coeff (n - 1)) -
            w a * (∏ i ∈ S, (X - C (w i))).coeff n := by
        ext w
        rw [Finset.prod_insert ha, sub_mul, coeff_sub, coeff_C_mul]
        rcases n with _ | n <;> simp [coeff_X_mul]
      rw [heq]
      refine ContDiff.sub ?_ ((contDiff_apply ℂ ℂ a).mul (ih n))
      split_ifs
      · exact contDiff_const
      · exact ih (n - 1)
  exact hclm k.1

private noncomputable def symVieta (m : ℕ) : SymProd ℂ m → (Fin m → ℂ) :=
  Quotient.lift vieta fun _ _ ⟨σ, h⟩ => h ▸ (vieta_perm _ σ).symm

private theorem symVieta_bijective (m : ℕ) : Function.Bijective (symVieta m) := by
  refine ⟨Quotient.ind₂ fun w₁ w₂ h => Quotient.sound
    (tuplePoly_eq_iff.mp ((coeffPoly_vieta w₁).symm.trans ((congrArg coeffPoly h).trans
      (coeffPoly_vieta w₂)))), fun c => ?_⟩
  obtain ⟨hm, hd⟩ := coeffPoly_monic_natDegree c
  have hcard : (coeffPoly c).roots.card = m := (IsAlgClosed.card_roots_eq_natDegree).trans hd
  obtain ⟨l, hl⟩ := Quotient.exists_rep (coeffPoly c).roots
  have hlen : l.length = m := by simpa [← hl] using hcard
  let w : Fin m → ℂ := fun i => l.get (i.cast hlen.symm)
  have hof : List.ofFn w = l := List.ext_get (by simp [hlen]) fun i _ _ => by simp [w]
  have htp : tuplePoly w = coeffPoly c := by
    have h1 := C_leadingCoeff_mul_prod_multiset_X_sub_C (hcard.trans hd.symm)
    rw [hm.leadingCoeff, map_one, one_mul] at h1
    have h2 : tuplePoly w = ((Multiset.ofList (List.ofFn w)).map fun a => X - C a).prod := by
      simp [tuplePoly, List.prod_ofFn]
    rw [h2, hof]
    have h1' : coeffPoly c = ((Multiset.ofList l).map fun a => X - C a).prod := by
      change coeffPoly c = (Multiset.map (fun a => X - C a) (⟦l⟧ : Multiset ℂ)).prod
      rw [hl]; exact h1.symm
    exact h1'.symm
  refine ⟨symQuot m w, ?_⟩
  ext k; change (tuplePoly w).coeff k.1 = c k; rw [htp, coeffPoly_coeff_lt]

private theorem cauchy_root_bound {m : ℕ} (w : Fin m → ℂ) (i : Fin m) :
    ‖w i‖ ≤ 1 + ∑ k : Fin m, ‖vieta w k‖ := by
  by_cases h1 : ‖w i‖ ≤ 1
  · exact h1.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  · push Not at h1
    have hev : (coeffPoly (vieta w)).eval (w i) = 0 := by
      rw [coeffPoly_vieta, tuplePoly, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    simp only [coeffPoly, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at hev
    have hnm : ‖w i‖ ^ m ≤ ∑ k : Fin m, ‖vieta w k‖ * ‖w i‖ ^ k.1 := by
      have : w i ^ m = -(∑ k : Fin m, vieta w k * w i ^ k.1) := eq_neg_of_add_eq_zero_left hev
      have hn := congrArg norm this
      simp only [norm_pow, norm_neg] at hn
      rw [hn]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul, norm_pow])
    rcases m with _ | m'
    · exact Fin.elim0 i
    · have hle : ∑ k : Fin (m' + 1), ‖vieta w k‖ * ‖w i‖ ^ k.1 ≤
          (∑ k : Fin (m' + 1), ‖vieta w k‖) * ‖w i‖ ^ m' := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ h1.le (Nat.le_of_lt_succ k.2)) (norm_nonneg _)
      have hpm : 0 < ‖w i‖ ^ m' := pow_pos (zero_lt_one.trans h1) m'
      have : ‖w i‖ ≤ ∑ k : Fin (m' + 1), ‖vieta w k‖ := by
        refine le_of_mul_le_mul_right ?_ hpm
        calc ‖w i‖ * ‖w i‖ ^ m' = ‖w i‖ ^ (m' + 1) := by rw [pow_succ']
          _ ≤ (∑ k : Fin (m' + 1), ‖vieta w k‖) * ‖w i‖ ^ m' := hnm.trans hle
      linarith

private noncomputable def symVietaHomeo (m : ℕ) : SymProd ℂ m ≃ₜ (Fin m → ℂ) := by
  refine { (Equiv.ofBijective (symVieta m) (symVieta_bijective m)) with
    continuous_toFun := (vieta_contDiff m).continuous.quotient_lift _
    continuous_invFun := ?_ }
  have hcl : IsClosedMap (symVieta m) := fun F hF => by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro c₀ hc₀
    set R : ℝ := 1 + ∑ k : Fin m, (‖c₀ k‖ + 1)
    set K : Set (SymProd ℂ m) := (symQuot m '' {w : Fin m → ℂ | ∀ i, ‖w i‖ ≤ R}) ∩ F
    have hKc : IsCompact K := by
      have hB : IsCompact {w : Fin m → ℂ | ∀ i, ‖w i‖ ≤ R} := by
        have : {w : Fin m → ℂ | ∀ i, ‖w i‖ ≤ R} =
            Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) R := by
          ext w; simp [Metric.mem_closedBall]
        rw [this]; exact isCompact_univ_pi fun _ => isCompact_closedBall _ _
      exact (hB.image continuous_quot_mk).inter_right hF
    have hKf : IsClosed (symVieta m '' K) :=
      (hKc.image ((vieta_contDiff m).continuous.quotient_lift _)).isClosed
    have hc₀K : c₀ ∉ symVieta m '' K := fun ⟨p, hp, he⟩ => hc₀ ⟨p, hp.2, he⟩
    obtain ⟨ε, hε, hεK⟩ := Metric.isOpen_iff.mp hKf.isOpen_compl c₀ hc₀K
    refine ⟨min ε 1, lt_min hε zero_lt_one, fun c hc ⟨p, hpF, hpc⟩ => ?_⟩
    obtain ⟨w, rfl⟩ := Quotient.exists_rep p
    have hwR : ∀ i, ‖w i‖ ≤ R := fun i => by
      refine (cauchy_root_bound w i).trans (add_le_add_right (Finset.sum_le_sum fun k _ => ?_) 1)
      have hck : ‖c k - c₀ k‖ < 1 := by
        have := (dist_pi_lt_iff (lt_min hε zero_lt_one)).mp hc k
        rw [dist_eq_norm] at this; exact this.trans_le (min_le_right _ _)
      have : vieta w k = c k := congrFun hpc k
      rw [this]
      have := norm_sub_norm_le (c k) (c₀ k); linarith
    exact hεK (Metric.mem_ball.mpr ((Metric.mem_ball.mp hc).trans_le (min_le_left _ _)))
      ⟨symQuot m w, ⟨⟨w, hwR, rfl⟩, hpF⟩, hpc⟩
  rw [continuous_def]
  intro U hU
  change IsOpen ((Equiv.ofBijective (symVieta m) (symVieta_bijective m)).symm ⁻¹' U)
  let e := Equiv.ofBijective (symVieta m) (symVieta_bijective m)
  change IsOpen (e.symm ⁻¹' U)
  rw [← isClosed_compl_iff] at hU ⊢
  have heq : (e.symm ⁻¹' U)ᶜ = symVieta m '' Uᶜ := by
    ext c; constructor
    · intro hc; refine ⟨e.symm c, hc, e.apply_symm_apply c⟩
    · rintro ⟨p, hp, rfl⟩; change e.symm (e p) ∉ U; rwa [e.symm_apply_apply]
  rw [heq]; exact hcl Uᶜ hU

private theorem vieta_hasStrictFDerivAt_inj {m : ℕ} {w : Fin m → ℂ} (hw : Function.Injective w) :
    ∃ L : (Fin m → ℂ) ≃L[ℂ] (Fin m → ℂ), HasStrictFDerivAt vieta (L : (Fin m → ℂ) →L[ℂ] _) w := by
  have hsd : HasStrictFDerivAt vieta (fderiv ℂ vieta w) w :=
    ((vieta_contDiff m).contDiffAt.hasStrictFDerivAt (by simp))
  have hdir : ∀ (j : Fin m) (k : Fin m),
      fderiv ℂ vieta w (Pi.single j 1) k =
        -(∏ i ∈ Finset.univ.erase j, (X - C (w i))).coeff k.1 := by
    intro j k
    have hlin : HasDerivAt (fun t : ℂ => vieta (Function.update w j t) k)
        (-(∏ i ∈ Finset.univ.erase j, (X - C (w i))).coeff k.1) (w j) := by
      set Q : ℂ[X] := ∏ i ∈ Finset.univ.erase j, (X - C (w i))
      have hfn : (fun t : ℂ => vieta (Function.update w j t) k) =
          fun t => (if k.1 = 0 then 0 else Q.coeff (k.1 - 1)) - t * Q.coeff k.1 := by
        ext t
        simp only [vieta, tuplePoly]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have hQ : ∏ i ∈ Finset.univ.erase j, (X - C (Function.update w j t i)) = Q :=
          Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [Function.update_self, hQ, sub_mul, coeff_sub, coeff_C_mul]
        rcases k with ⟨_ | n, hk⟩ <;> simp [coeff_X_mul]
      rw [hfn]
      simpa using ((hasDerivAt_id (w j)).mul_const (Q.coeff k.1)).const_sub _
    have hupd : HasDerivAt (fun t : ℂ => Function.update w j t) (Pi.single j 1) (w j) := by
      rw [hasDerivAt_pi]
      intro i
      by_cases hij : i = j
      · subst hij; simpa [Function.update_self] using hasDerivAt_id' (w i)
      · have : (fun t : ℂ => Function.update w j t i) = fun _ => w i := funext fun _ => Function.update_of_ne hij _ _
        rw [this, Pi.single_eq_of_ne hij]; exact hasDerivAt_const (w j) (w i)
    have hcomp : HasDerivAt (fun t : ℂ => vieta (Function.update w j t) k)
        (fderiv ℂ vieta w (Pi.single j 1) k) (w j) := by
      have hsd' : HasFDerivAt vieta (fderiv ℂ vieta w) (Function.update w j (w j)) := by
        simpa [Function.update_eq_self] using hsd.hasFDerivAt
      have h1 : HasDerivAt (vieta ∘ fun t => Function.update w j t)
          (fderiv ℂ vieta w (Pi.single j 1)) (w j) :=
        HasFDerivAt.comp_hasDerivAt (w j) hsd' hupd
      exact (hasDerivAt_pi.mp h1) k
    exact hcomp.unique hlin
  have hinj : Function.Injective (fderiv ℂ vieta w) := by
    intro u₁ u₂ hu12
    have hu : fderiv ℂ vieta w (u₁ - u₂) = 0 := by rw [map_sub, hu12, sub_self]
    suffices u₁ - u₂ = 0 from sub_eq_zero.mp this
    set u := u₁ - u₂
    have hu_eq : u = ∑ j : Fin m, u j • Pi.single j (1 : ℂ) := by
      ext i; simp [Pi.single_apply]
    set P : ℂ[X] := ∑ j : Fin m, C (u j) * ∏ i ∈ Finset.univ.erase j, (X - C (w i))
    have hP0 : P = 0 := by
      ext n
      by_cases hn : n < m
      · have hk := congrFun hu ⟨n, hn⟩
        rw [hu_eq, map_sum] at hk
        simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hdir, mul_neg,
          Finset.sum_neg_distrib, neg_eq_zero, Pi.zero_apply] at hk
        simpa [P, finsetSum_coeff, coeff_C_mul] using hk
      · simp only [P, finsetSum_coeff, coeff_C_mul, coeff_zero]
        refine Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (coeff_eq_zero_of_natDegree_lt ?_)
        have hd := natDegree_prod_of_monic (Finset.univ.erase j) (fun i => X - C (w i))
          fun i _ => monic_X_sub_C _
        simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at hd
        rw [hd]; have := j.2; omega
    ext j₀
    have hev := congrArg (Polynomial.eval (w j₀)) hP0
    simp only [P, eval_zero, eval_finsetSum, eval_mul, eval_C, eval_prod] at hev
    rw [Finset.sum_eq_single j₀ (fun j _ hj => mul_eq_zero_of_right _
      (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩) (by simp)))
      (fun h => absurd (Finset.mem_univ j₀) h)] at hev
    have hpr : ∏ i ∈ Finset.univ.erase j₀, (w j₀ - w i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi =>
        sub_ne_zero.mpr (hw.ne (Finset.ne_of_mem_erase hi).symm)
    exact (mul_eq_zero.mp hev).resolve_right (by simpa using hpr)
  have hbij : Function.Bijective (fderiv ℂ vieta w).toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin m → ℂ) ≃L[ℂ] (Fin m → ℂ) :=
    (LinearEquiv.ofBijective (fderiv ℂ vieta w).toLinearMap hbij).toContinuousLinearEquiv
  exact ⟨e, hsd⟩

private theorem finite_non_simple_slice {m : ℕ} (c : Fin m → ℂ) (k : Fin m)
    (hc0 : 0 < k.1 → c ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.2⟩ ≠ 0) :
    {t : ℂ | ¬ ∀ w : Fin m → ℂ, vieta w = Function.update c k t → Function.Injective w}.Finite := by
  set Q : ℂ[X] := coeffPoly (Function.update c k 0)
  set R : ℂ[X] := X * Polynomial.derivative Q - C (k.1 : ℂ) * Q
  have hRne : R ≠ 0 := by
    intro h0
    have hc := congrArg (fun P : ℂ[X] => P.coeff m) h0
    have hQm : Q.coeff m = 1 := by
      have ⟨hm, hd⟩ := coeffPoly_monic_natDegree (Function.update c k 0)
      rw [← hd]; exact hm.leadingCoeff
    have hXd : (X * Polynomial.derivative Q).coeff m = (m : ℂ) := by
      rcases m with _ | m'
      · exact Fin.elim0 k
      · simp [coeff_X_mul, coeff_derivative, hQm]
    simp only [R, coeff_sub, hXd, coeff_C_mul, hQm, mul_one, coeff_zero, sub_eq_zero] at hc
    have : (k.1 : ℕ) = m := Nat.cast_injective (R := ℂ) hc.symm
    exact Nat.ne_of_lt k.2 this
  let toT : ℂ → ℂ := fun z => -Q.eval z * (z ^ k.1)⁻¹
  refine (R.roots.toFinset.finite_toSet.image toT).subset fun t ht => ?_
  push Not at ht
  obtain ⟨w, hvw, hni⟩ := ht
  rw [Function.Injective] at hni; push Not at hni
  obtain ⟨i₁, i₂, heq, hne⟩ := hni
  set z := w i₁
  have hPt : coeffPoly (Function.update c k t) = Q + C t * X ^ k.1 := by
    ext n
    by_cases hnk : n = k.1
    · subst hnk
      simp [Q, coeffPoly_coeff_lt _ k, coeff_C_mul, coeff_X_pow]
    · rcases lt_trichotomy n m with hlt | rfl | hgt
      · have hkn : (⟨n, hlt⟩ : Fin m) ≠ k := fun h => hnk (congrArg Fin.val h)
        simp [Q, coeffPoly_coeff_lt _ ⟨n, hlt⟩, Function.update_of_ne hkn, coeff_C_mul,
          coeff_X_pow, hnk]
      · have ⟨hm1, hd1⟩ := coeffPoly_monic_natDegree (Function.update c k t)
        have ⟨hm2, hd2⟩ := coeffPoly_monic_natDegree (Function.update c k 0)
        have h1 : (coeffPoly (Function.update c k t)).coeff n = 1 := by
          simpa [Polynomial.leadingCoeff, hd1] using hm1.leadingCoeff
        have h2 : Q.coeff n = 1 := by
          simpa [Q, Polynomial.leadingCoeff, hd2] using hm2.leadingCoeff
        simp [h1, h2, coeff_C_mul, coeff_X_pow, hnk]
      · rw [coeff_eq_zero_of_natDegree_lt (by rwa [(coeffPoly_monic_natDegree _).2]), coeff_add,
          coeff_eq_zero_of_natDegree_lt (by rwa [(coeffPoly_monic_natDegree _).2])]
        simp [coeff_C_mul, coeff_X_pow, hnk]
  have hdvd : (X - C z) ^ 2 ∣ Q + C t * X ^ k.1 := by
    rw [← hPt, ← hvw, coeffPoly_vieta, tuplePoly, sq]
    rw [Finset.prod_eq_prod_sdiff_singleton_mul (Finset.mem_univ i₁) fun i => X - C (w i),
      Finset.prod_eq_prod_sdiff_singleton_mul
        (show i₂ ∈ Finset.univ \ {i₁} by simp [hne.symm]) fun i => X - C (w i), ← heq]
    exact ⟨∏ i ∈ (Finset.univ \ {i₁}) \ {i₂}, (X - C (w i)), by ring⟩
  obtain ⟨S, hS⟩ := hdvd
  have hev0 : Q.eval z + t * z ^ k.1 = 0 := by
    have := congrArg (Polynomial.eval z) hS; simpa [sq] using this
  have hder0 : (Polynomial.derivative Q).eval z + t * ((k.1 : ℂ) * z ^ (k.1 - 1)) = 0 := by
    have hd := congrArg (fun P : ℂ[X] => (Polynomial.derivative P).eval z) hS
    have hlhs : (Polynomial.derivative (Q + C t * X ^ k.1)).eval z =
        (Polynomial.derivative Q).eval z + t * ((k.1 : ℂ) * z ^ (k.1 - 1)) := by
      rcases eq_or_ne k.1 0 with hk0 | hk0
      · simp [hk0]
      · simp [derivative_add, derivative_X_pow]
    have hrhs : (Polynomial.derivative ((X - C z) ^ 2 * S)).eval z = 0 := by
      simp [sq, derivative_mul, mul_assoc]
    rw [hlhs, hrhs] at hd; exact hd
  have hRz : R.eval z = 0 := by
    simp only [R, eval_sub, eval_mul, eval_X, eval_C]
    rcases eq_or_ne k.1 0 with hk0 | hk0
    · simp only [hk0, Nat.cast_zero, zero_mul, sub_zero, Nat.zero_sub, pow_zero, mul_zero,
        add_zero] at hder0 ⊢
      rw [hder0, mul_zero]
    · have hzk : z * ((k.1 : ℂ) * z ^ (k.1 - 1)) = (k.1 : ℂ) * z ^ k.1 := by
        cases hkv : k.1 with
        | zero => exact absurd hkv hk0
        | succ n =>
          rw [Nat.add_sub_cancel, pow_succ]; push_cast; ring
      have h1 := congrArg (z * ·) hder0
      simp only [mul_add, mul_zero] at h1
      have h1' : z * (Polynomial.derivative Q).eval z + t * ((k.1 : ℂ) * z ^ k.1) = 0 := by
        rw [show z * (t * ((k.1 : ℂ) * z ^ (k.1 - 1))) =
          t * (z * ((k.1 : ℂ) * z ^ (k.1 - 1))) by ring, hzk] at h1
        exact h1
      have h2 := congrArg ((k.1 : ℂ) * ·) hev0
      simp only [mul_add, mul_zero] at h2
      linear_combination h1' - h2
  refine ⟨z, Multiset.mem_toFinset.mpr ((mem_roots hRne).mpr hRz), ?_⟩
  simp only [toT]
  by_cases hk0 : k.1 = 0
  · simp only [hk0, pow_zero, inv_one, mul_one] at hev0 ⊢
    linear_combination -hev0
  ·
    have hzne : z ≠ 0 := fun hz0 => by
      have hp0 : (coeffPoly (Function.update c k t)).eval 0 = 0 := by
        rw [hPt, eval_add, eval_mul, eval_C, eval_pow, eval_X]
        simpa only [hz0] using hev0
      have hkpos : 0 < k.1 := Nat.pos_of_ne_zero hk0
      have hc00 : (coeffPoly (Function.update c k t)).eval 0 =
          c ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.2⟩ := by
        rw [← coeff_zero_eq_eval_zero,
          coeffPoly_coeff_lt _ ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.2⟩,
          Function.update_of_ne (fun h => hk0 (congrArg Fin.val h).symm)]
      exact hc0 hkpos (hc00 ▸ hp0)
    have hzkne : z ^ k.1 ≠ 0 := pow_ne_zero _ hzne
    apply mul_right_cancel₀ hzkne
    rw [mul_assoc, inv_mul_cancel₀ hzkne, mul_one]
    linear_combination -hev0

/-- **Holomorphic Newton theorem**: any `S_m`-invariant holomorphic function on an `S_m`-invariant
open set `U ⊆ ℂ^m` descends via `symVietaHomeo m` to a `C^∞`-holomorphic function on the
corresponding open subset of `ℂ^m`. -/
private theorem holomorphic_newton_sym {m : ℕ} {U : Set (Fin m → ℂ)} (hU : IsOpen U)
    (hUsym : ∀ w (σ : Equiv.Perm (Fin m)), w ∈ U → w ∘ σ ∈ U)
    {g : (Fin m → ℂ) → ℂ} (hgsym : ∀ w (σ : Equiv.Perm (Fin m)), g (w ∘ σ) = g w)
    (hghol : ContDiffOn ℂ ⊤ g U) :
    ContDiffOn ℂ ⊤
      ((Quotient.lift (s := symPermSetoid ℂ m) g fun _ _ ⟨σ, h⟩ => h ▸ (hgsym _ σ).symm) ∘ (symVietaHomeo m).symm)
      (symVietaHomeo m '' {p : SymProd ℂ m | ∀ w, symQuot m w = p → w ∈ U}) := by
  have h0 : ∀ (U' : Set (Fin m → ℂ)), IsOpen U' →
      (∀ w (σ : Equiv.Perm (Fin m)), w ∈ U' → w ∘ σ ∈ U') →
      (∀ w ∈ U', ∀ i, w i ≠ 0) →
      ∀ (g' : (Fin m → ℂ) → ℂ) (hs' : ∀ w (σ : Equiv.Perm (Fin m)), g' (w ∘ σ) = g' w),
        ContDiffOn ℂ ⊤ g' U' →
        ContDiffOn ℂ ⊤ ((Quotient.lift (s := symPermSetoid ℂ m) g' fun _ _ ⟨σ, h⟩ => h ▸ (hs' _ σ).symm) ∘
          (symVietaHomeo m).symm)
          (symVietaHomeo m '' {p : SymProd ℂ m | ∀ w, symQuot m w = p → w ∈ U'}) := by
    intro U' hU' hU's h0U' g' hs' hh'
    set S' : Set (SymProd ℂ m) := {p | ∀ w, symQuot m w = p → w ∈ U'}
    have hS'_pre : symQuot m ⁻¹' S' = U' := by
      ext w; exact ⟨fun h => h w rfl, fun hw w' hw' => by
        obtain ⟨σ, hσ⟩ := Quotient.exact (s := symPermSetoid ℂ m) hw'
        simpa [Function.comp_def] using hU's (w' ∘ σ) σ.symm (hσ.symm ▸ hw)⟩
    have hS'_open : IsOpen S' := isOpen_coinduced.mpr (hS'_pre ▸ hU')
    set V' : Set (Fin m → ℂ) := symVietaHomeo m '' S'
    have hV'_open : IsOpen V' := (symVietaHomeo m).isOpenMap S' hS'_open
    set gS : SymProd ℂ m → ℂ := Quotient.lift (s := symPermSetoid ℂ m) g' fun _ _ ⟨σ, h⟩ => h ▸ (hs' _ σ).symm
    set F : (Fin m → ℂ) → ℂ := gS ∘ (symVietaHomeo m).symm
    have hFc : ContinuousOn F V' := by
      have hgSc : ContinuousOn gS S' := by
        intro p hp
        refine ContinuousAt.continuousWithinAt (continuousAt_def.mpr fun W hW => ?_)
        let Qset : Set (SymProd ℂ m) := S' ∩ gS ⁻¹' interior W
        have hQo : IsOpen Qset := isOpen_coinduced.mpr (by
          have : symQuot m ⁻¹' Qset = U' ∩ g' ⁻¹' interior W := by
            ext v
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1 v rfl, h2⟩,
              fun ⟨h1, h2⟩ => ⟨(Set.ext_iff.mp hS'_pre v).mpr h1, h2⟩⟩
          change IsOpen (symQuot m ⁻¹' Qset)
          rw [this]; exact hh'.continuousOn.isOpen_inter_preimage hU' isOpen_interior)
        have hpQ : p ∈ Qset := ⟨hp, mem_interior_iff_mem_nhds.mpr hW⟩
        exact Filter.mem_of_superset (hQo.mem_nhds hpQ) fun _ hq =>
          Set.mem_preimage.mpr (interior_subset hq.2)
      exact hgSc.comp (symVietaHomeo m).symm.continuous.continuousOn fun c ⟨p, hp, hc⟩ => by
        rw [← hc, Homeomorph.symm_apply_apply]; exact hp
    have hFsimple : ∀ c ∈ V',
        (∀ w : Fin m → ℂ, vieta w = c → Function.Injective w) → DifferentiableAt ℂ F c := by
      intro c ⟨p, hp, hpc⟩ hsim
      obtain ⟨w, rfl⟩ := Quotient.exists_rep p
      have hvc : vieta w = c := hpc
      obtain ⟨L, hsd⟩ := vieta_hasStrictFDerivAt_inj (hsim w hvc)
      have hloc_diff : DifferentiableAt ℂ (hsd.localInverse vieta L w) c := by
        rw [← hvc]; exact hsd.to_localInverse.differentiableAt
      have hgd : DifferentiableAt ℂ g' w :=
        (hh'.contDiffAt (hU'.mem_nhds (hp w rfl))).differentiableAt (by simp)
      have hfeq : F =ᶠ[𝓝 c] g' ∘ hsd.localInverse vieta L w := by
        rw [← hvc]
        filter_upwards [hsd.eventually_right_inverse] with c' hc'
        let v := hsd.localInverse vieta L w c'
        have hsym : (symVietaHomeo m).symm c' = symQuot m v :=
          (symVietaHomeo m).injective (by
            rw [Homeomorph.apply_symm_apply]; exact hc'.symm)
        change gS ((symVietaHomeo m).symm c') = g' v
        rw [hsym]; rfl
      have hlinv : hsd.localInverse vieta L w c = w := by
        rw [← hvc]; exact hsd.localInverse_apply_image
      have hgd' : DifferentiableAt ℂ g' (hsd.localInverse vieta L w c) := hlinv.symm ▸ hgd
      exact (hgd'.comp c hloc_diff).congr_of_eventuallyEq hfeq
    refine osgood_contDiffOn hV'_open hFc fun c hc k => ?_
    have hc0 : 0 < k.1 → c ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.2⟩ ≠ 0 := by
      intro _ h0'
      obtain ⟨p, hp, hpc⟩ := hc
      obtain ⟨w, rfl⟩ := Quotient.exists_rep p
      have hev : (tuplePoly w).eval 0 = 0 := by
        rw [← coeffPoly_vieta, ← coeff_zero_eq_eval_zero,
          coeffPoly_coeff_lt _ ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.2⟩]
        exact (congrFun hpc ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.2⟩).trans h0'
      simp only [tuplePoly, eval_prod, eval_sub, eval_X, eval_C, zero_sub,
        Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, neg_eq_zero] at hev
      obtain ⟨i, hi⟩ := hev
      exact h0U' w (hp w rfl) i hi
    have hfin := finite_non_simple_slice c k hc0
    have hupd_c : Continuous (fun t : ℂ => Function.update c k t) :=
      continuous_pi fun j => by
        by_cases hj : j = k
        · subst hj; simpa [Function.update_self] using continuous_id'
        · have : (fun t : ℂ => Function.update c k t j) = fun _ => c j :=
            funext fun _ => Function.update_of_ne hj _ _
          rw [this]; exact continuous_const
    classical
    set U₂ : Set ℂ := (fun t => Function.update c k t) ⁻¹' V' \
      (hfin.toFinset.erase (c k) : Set ℂ)
    have hU₂_open : IsOpen U₂ :=
      (hV'_open.preimage hupd_c).sdiff (Finset.finite_toSet _).isClosed
    have hckU₂ : c k ∈ U₂ := ⟨by simpa using hc, by simp⟩
    have hdiff_punct : DifferentiableOn ℂ (fun t => F (Function.update c k t)) (U₂ \ {c k}) := by
      intro t ⟨⟨htU₁, htne⟩, htck⟩
      have htsim : ∀ w : Fin m → ℂ, vieta w = Function.update c k t → Function.Injective w := by
        by_contra hns
        exact htne (Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨Set.mem_singleton_iff.not.mp htck, hfin.mem_toFinset.mpr hns⟩))
      have hdu : DifferentiableAt ℂ (fun s : ℂ => Function.update c k s) t :=
        differentiableAt_pi.mpr fun j => by
          by_cases hj : j = k
          · subst hj; simp [Function.update_self]
          · have : (fun s : ℂ => Function.update c k s j) = fun _ => c j :=
              funext fun _ => Function.update_of_ne hj _ _
            rw [this]; exact differentiableAt_const _
      exact ((hFsimple _ htU₁ htsim).comp t hdu).differentiableWithinAt
    have hcont_at : ContinuousAt (fun t => F (Function.update c k t)) (c k) :=
      (hFc.continuousAt (hV'_open.mem_nhds (by simpa using hc))).comp hupd_c.continuousAt
    exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (hU₂_open.mem_nhds hckU₂)).mp ⟨hdiff_punct, hcont_at⟩).differentiableAt
      (hU₂_open.mem_nhds hckU₂)
  set gSym : SymProd ℂ m → ℂ := Quotient.lift (s := symPermSetoid ℂ m) g fun _ _ ⟨σ, h⟩ => h ▸ (hgsym _ σ).symm
  intro c₀ ⟨p₀, hp₀, hpc₀⟩
  rw [← hpc₀]
  obtain ⟨w₀, rfl⟩ := Quotient.exists_rep p₀
  obtain ⟨a, ha⟩ : ∃ a : ℂ, ∀ i : Fin m, w₀ i + a ≠ 0 := by
    obtain ⟨a, ha⟩ := (Set.finite_range fun i : Fin m => -w₀ i).exists_notMem
    exact ⟨a, fun i h => ha ⟨i, by dsimp only; exact neg_eq_of_add_eq_zero_right h⟩⟩
  set U₁ : Set (Fin m → ℂ) := {w | (fun i => w i - a) ∈ U ∧ ∀ i, w i ≠ 0}
  have hU₁_open : IsOpen U₁ :=
    (hU.preimage (continuous_pi fun i => (continuous_apply i).sub continuous_const)).inter
      (by
        change IsOpen {w : Fin m → ℂ | ∀ i, w i ≠ 0}
        have : {w : Fin m → ℂ | ∀ i, w i ≠ 0} = ⋂ i : Fin m, {w | w i ≠ 0} := by ext; simp
        rw [this]
        exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i) continuous_const)
  have hU₁_sym : ∀ w (σ : Equiv.Perm (Fin m)), w ∈ U₁ → w ∘ σ ∈ U₁ :=
    fun w σ ⟨h1, h2⟩ => ⟨hUsym _ σ h1, fun i => h2 (σ i)⟩
  let g₁ : (Fin m → ℂ) → ℂ := fun w => g fun i => w i - a
  have hg₁s : ∀ w (σ : Equiv.Perm (Fin m)), g₁ (w ∘ σ) = g₁ w :=
    fun w σ => hgsym (fun i => w i - a) σ
  have hg₁h : ContDiffOn ℂ ⊤ g₁ U₁ :=
    hghol.comp (contDiff_pi.mpr fun i =>
      (contDiff_apply ℂ ℂ i).sub contDiff_const).contDiffOn fun _ hw => hw.1
  let τ : (Fin m → ℂ) → (Fin m → ℂ) := fun c k => ((coeffPoly c).comp (X - C a)).coeff k.1
  have hτ_cd : ContDiff ℂ ⊤ τ := contDiff_pi.mpr fun k => by
    have hfn : (fun c : Fin m → ℂ => τ c k) = fun c =>
        ((X - C a) ^ m).coeff k.1 + ∑ j : Fin m, c j * ((X - C a) ^ j.1).coeff k.1 := by
      ext c
      simp [τ, coeffPoly, add_comp, pow_comp, X_comp, sum_comp, mul_comp, C_comp, coeff_C_mul]
    rw [hfn]
    exact contDiff_const.add (ContDiff.sum fun j _ =>
      (contDiff_apply ℂ ℂ j).mul contDiff_const)
  have hτ_v : ∀ w : Fin m → ℂ, τ (vieta w) = vieta fun i => w i + a := fun w => by
    ext k
    simp only [τ, coeffPoly_vieta, vieta, tuplePoly, Polynomial.prod_comp]
    congr 1; refine Finset.prod_congr rfl fun i _ => ?_
    rw [sub_comp, X_comp, C_comp, sub_sub, ← map_add, add_comm a]
  set S₁ : Set (SymProd ℂ m) := {p | ∀ w, symQuot m w = p → w ∈ U₁}
  have hV₁_open : IsOpen (symVietaHomeo m '' S₁) := (symVietaHomeo m).isOpenMap S₁
    (isOpen_coinduced.mpr (by
      convert hU₁_open using 1; ext w
      exact ⟨fun h => h w rfl, fun hw w' hw' => by
        obtain ⟨σ, hσ⟩ := Quotient.exact (s := symPermSetoid ℂ m) hw'
        simpa [Function.comp_def] using hU₁_sym (w' ∘ σ) σ.symm (hσ.symm ▸ hw)⟩))
  have hc₀₁ : τ (symVietaHomeo m (symQuot m w₀)) ∈ symVietaHomeo m '' S₁ := by
    change τ (vieta w₀) ∈ _; rw [hτ_v]
    refine ⟨symQuot m fun i => w₀ i + a, fun w' hw' => ?_, rfl⟩
    obtain ⟨σ, hσ⟩ := Quotient.exact (s := symPermSetoid ℂ m) hw'
    have hw'eq : w' = fun i => w₀ (σ.symm i) + a := funext fun i => by
      simpa using congrFun hσ (σ.symm i)
    rw [hw'eq]
    refine ⟨?_, fun i => ha (σ.symm i)⟩
    have : (fun i => w₀ (σ.symm i) + a - a) = w₀ ∘ σ.symm := funext fun i => by simp
    rw [this]; exact hUsym w₀ σ.symm (hp₀ w₀ rfl)
  set g₁Sym : SymProd ℂ m → ℂ := Quotient.lift (s := symPermSetoid ℂ m) g₁ fun _ _ ⟨σ, h⟩ => h ▸ (hg₁s _ σ).symm
  have heq : (g₁Sym ∘ (symVietaHomeo m).symm) ∘ τ = gSym ∘ (symVietaHomeo m).symm := by
    ext c
    obtain ⟨p, rfl⟩ := (symVietaHomeo m).surjective c
    obtain ⟨w, rfl⟩ := Quotient.exists_rep p
    have hv1 : τ ((symVietaHomeo m) (symQuot m w)) =
        (symVietaHomeo m) (symQuot m fun i => w i + a) := hτ_v w
    change g₁Sym ((symVietaHomeo m).symm (τ ((symVietaHomeo m) (symQuot m w)))) =
      gSym ((symVietaHomeo m).symm ((symVietaHomeo m) (symQuot m w)))
    rw [hv1, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
    change g (fun i => w i + a - a) = g w; simp
  have hca : ContDiffAt ℂ ⊤ (gSym ∘ (symVietaHomeo m).symm) (symVietaHomeo m (symQuot m w₀)) := by
    rw [← heq]
    exact ((h0 U₁ hU₁_open hU₁_sym (fun _ hw => hw.2) g₁ hg₁s hg₁h).contDiffAt
      (hV₁_open.mem_nhds hc₀₁)).comp _ hτ_cd.contDiffAt
  exact hca.contDiffWithinAt

private theorem chart_trans_cd {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ⊤ X] (a b : X) :
    ContDiffOn ℂ ⊤ (chartAt ℂ b ∘ (chartAt ℂ a).symm)
      ((chartAt ℂ a).symm.trans (chartAt ℂ b)).source := by
  have h := (contDiffGroupoid ⊤ 𝓘(ℂ, ℂ)).compatible (chart_mem_atlas ℂ a) (chart_mem_atlas ℂ b)
  intro z hz
  exact (h.1 z ⟨hz, Set.mem_range_self z⟩).mono fun w hw => ⟨hw, Set.mem_range_self w⟩

/-! ### Section 3: Canonical complex manifold structure on `SymProd X d` -/

private theorem symOpen_isOpen {X : Type*} [TopologicalSpace X] (d : ℕ) {U : Set X} (hU : IsOpen U) :
    IsOpen {p : SymProd X d | ∀ x, symQuot d x = p → ∀ i, x i ∈ U} := by
  refine isOpen_coinduced.mpr ?_
  have : symQuot d ⁻¹' {p : SymProd X d | ∀ x, symQuot d x = p → ∀ i, x i ∈ U} =
      Set.univ.pi fun _ : Fin d => U := by
    ext x; simp only [mem_preimage, mem_univ_pi]
    exact ⟨fun h i => h x rfl i, fun hx x' hx' i => by
      obtain ⟨σ, hσ⟩ := Quotient.exact (s := symPermSetoid X d) hx'
      have hxi : x' i = x (σ.symm i) := by simpa using congrFun hσ (σ.symm i)
      rw [hxi]; exact hx (σ.symm i)⟩
  change IsOpen (symQuot d ⁻¹' _)
  rw [this]; exact isOpen_set_pi Set.finite_univ fun _ _ => hU

private theorem pairwise_disjoint_chart_balls {X : Type*} [TopologicalSpace X] [T2Space X] [Nonempty X]
    [ChartedSpace ℂ X] {k : ℕ} (a : Fin k → X) (ha : Function.Injective a) :
    ∃ (U : Fin k → Set X) (V : Fin k → Set ℂ) (ψ : X → ℂ) (ρ : ℂ → X),
      (∀ α, IsOpen (U α) ∧ a α ∈ U α ∧ U α ⊆ (chartAt ℂ (a α)).source) ∧
      (∀ α β, α ≠ β → Disjoint (U α) (U β)) ∧
      (∀ α, IsOpen (V α) ∧ Disjoint (V α) (⋃ β ≠ α, V β)) ∧
      (∀ α, ∀ u ∈ U α, ψ u = chartAt ℂ (a α) u - chartAt ℂ (a α) (a α) + (2 * (α.1 : ℂ))) ∧
      (∀ α, Set.BijOn ψ (U α) (V α)) ∧
      (∀ u ∈ ⋃ α, U α, ρ (ψ u) = u) ∧
      (∀ w ∈ ⋃ α, V α, ψ (ρ w) = w ∧ ρ w ∈ ⋃ α, U α) ∧
      (∀ α, ∀ w ∈ V α, ρ w =
        (chartAt ℂ (a α)).symm (w - (2 * (α.1 : ℂ)) + chartAt ℂ (a α) (a α)) ∧ ρ w ∈ U α) := by
  -- Separate `a α` by pairwise disjoint open sets in T2Space X
  have hsep : ∀ α β : Fin k, α ≠ β → ∃ A B : Set X,
      IsOpen A ∧ IsOpen B ∧ a α ∈ A ∧ a β ∈ B ∧ Disjoint A B :=
    fun α β h => t2_separation (ha.ne h)
  choose A B hAo hBo haA haB hAB using hsep
  let W : Fin k → Set X := fun α =>
    (chartAt ℂ (a α)).source ∩
      (⋂ β : {β : Fin k // β ≠ α}, A α β.1 β.2.symm) ∩
      (⋂ β : {β : Fin k // β ≠ α}, B β.1 α β.2)
  have hWo : ∀ α, IsOpen (W α) := fun α =>
    (((chartAt ℂ (a α)).open_source).inter
      (isOpen_iInter_of_finite fun β : {β // β ≠ α} => hAo α β.1 β.2.symm)).inter
      (isOpen_iInter_of_finite fun β : {β // β ≠ α} => hBo β.1 α β.2)
  have haW : ∀ α, a α ∈ W α := fun α =>
    ⟨⟨mem_chart_source ℂ (a α), mem_iInter.mpr fun β => haA α β.1 β.2.symm⟩,
      mem_iInter.mpr fun β => haB β.1 α β.2⟩
  have hWdisj : ∀ α β, α ≠ β → Disjoint (W α) (W β) := fun α β h => by
    exact Set.disjoint_left.mpr fun u hu1 hu2 =>
      Set.disjoint_left.mp (hAB α β h) (mem_iInter.mp hu1.1.2 ⟨β, h.symm⟩)
        (mem_iInter.mp hu2.2 ⟨α, h⟩)
  -- Shrink each `W α` inside a ball of radius `≤ 1/2` in chart coordinates
  have hrad : ∀ α : Fin k, ∃ r : ℝ, 0 < r ∧ r ≤ (1 / 2 : ℝ) ∧
      Metric.ball (chartAt ℂ (a α) (a α)) r ⊆ (chartAt ℂ (a α)).symm ⁻¹' W α ∩
        (chartAt ℂ (a α)).target := fun α => by
    have ho : IsOpen ((chartAt ℂ (a α)).symm ⁻¹' W α ∩ (chartAt ℂ (a α)).target) :=
      Set.inter_comm _ _ ▸ (chartAt ℂ (a α)).continuousOn_invFun.isOpen_inter_preimage
        (chartAt ℂ (a α)).open_target (hWo α)
    have hm : chartAt ℂ (a α) (a α) ∈
        (chartAt ℂ (a α)).symm ⁻¹' W α ∩ (chartAt ℂ (a α)).target :=
      ⟨by simp only [mem_preimage, (chartAt ℂ (a α)).left_inv (mem_chart_source ℂ (a α))]
          exact haW α, (chartAt ℂ (a α)).map_source (mem_chart_source ℂ (a α))⟩
    obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.mp ho _ hm
    exact ⟨min r (1 / 2), lt_min hr (by norm_num), min_le_right _ _,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hrb⟩
  choose r hr0 hr1 hrb using hrad
  let V : Fin k → Set ℂ := fun α => Metric.ball (2 * (α.1 : ℂ)) (r α)
  let U : Fin k → Set X := fun α =>
    (chartAt ℂ (a α)).symm '' Metric.ball (chartAt ℂ (a α) (a α)) (r α)
  have hU_eq : ∀ α, U α = W α ∩
      chartAt ℂ (a α) ⁻¹' Metric.ball (chartAt ℂ (a α) (a α)) (r α) := fun α => by
    ext u; constructor
    · rintro ⟨z, hz, rfl⟩
      have hzt := hrb α hz
      refine ⟨hzt.1, ?_⟩
      change chartAt ℂ (a α) ((chartAt ℂ (a α)).symm z) ∈ Metric.ball _ _
      rwa [(chartAt ℂ (a α)).right_inv hzt.2]
    · rintro ⟨huW, huz⟩
      exact ⟨chartAt ℂ (a α) u, huz, (chartAt ℂ (a α)).left_inv huW.1.1⟩
  have hUo : ∀ α, IsOpen (U α) ∧ a α ∈ U α ∧ U α ⊆ (chartAt ℂ (a α)).source := fun α => by
    refine ⟨?_, ?_, fun u hu => by rw [hU_eq] at hu; exact hu.1.1.1⟩
    · rw [hU_eq]
      have hc := ((chartAt ℂ (a α)).continuousOn.mono fun u (hu : u ∈ W α) => hu.1.1)
      exact hc.isOpen_inter_preimage (hWo α) Metric.isOpen_ball
    · rw [hU_eq]; exact ⟨haW α, Metric.mem_ball_self (hr0 α)⟩
  have hUdisj : ∀ α β, α ≠ β → Disjoint (U α) (U β) := fun α β h =>
    (hWdisj α β h).mono (fun u hu => ((hU_eq α).subset hu).1)
      (fun u hu => ((hU_eq β).subset hu).1)
  have hVdisj : ∀ α β, α ≠ β → Disjoint (V α) (V β) := fun α β h => by
    refine Set.disjoint_left.mpr fun z hz1 hz2 => ?_
    rw [Metric.mem_ball, dist_eq_norm] at hz1 hz2
    have hdiff : ‖(2 * (α.1 : ℂ)) - (2 * (β.1 : ℂ))‖ < 1 := by
      have ht := norm_sub_le (2 * (α.1 : ℂ) - z) (2 * (β.1 : ℂ) - z)
      rw [sub_sub_sub_cancel_right, norm_sub_rev (2 * (α.1 : ℂ)) z,
        norm_sub_rev (2 * (β.1 : ℂ)) z] at ht
      linarith [hr1 α, hr1 β]
    have hge : (2 : ℝ) ≤ ‖(2 * (α.1 : ℂ)) - (2 * (β.1 : ℂ))‖ := by
      have hne : (α.1 : ℤ) ≠ (β.1 : ℤ) := fun e => h (Fin.ext (Int.ofNat.inj e))
      have h1 : (1 : ℝ) ≤ |((α.1 : ℝ) - (β.1 : ℝ))| := by
        have : (1 : ℤ) ≤ |(α.1 : ℤ) - (β.1 : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne)
        exact_mod_cast this
      have hnm : ‖(2 * (α.1 : ℂ)) - (2 * (β.1 : ℂ))‖ = 2 * |(α.1 : ℝ) - (β.1 : ℝ)| := by
        rw [show (2 * (α.1 : ℂ)) - (2 * (β.1 : ℂ)) = ((2 * ((α.1 : ℝ) - (β.1 : ℝ)) : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
      linarith
    linarith
  classical
  let ψ : X → ℂ := fun u =>
    if h : ∃ α, u ∈ U α then
      let α := Classical.choose h
      chartAt ℂ (a α) u - chartAt ℂ (a α) (a α) + (2 * (α.1 : ℂ))
    else 0
  let ρ : ℂ → X := fun w =>
    if h : ∃ α, w ∈ V α then
      let α := Classical.choose h
      (chartAt ℂ (a α)).symm (w - (2 * (α.1 : ℂ)) + chartAt ℂ (a α) (a α))
    else Classical.arbitrary X
  have hψ_eq : ∀ α, ∀ u ∈ U α,
      ψ u = chartAt ℂ (a α) u - chartAt ℂ (a α) (a α) + (2 * (α.1 : ℂ)) := fun α u hu => by
    have hex : ∃ β, u ∈ U β := ⟨α, hu⟩
    simp only [ψ, dif_pos hex]
    have hα : Classical.choose hex = α := by
      by_contra hne
      exact Set.disjoint_left.mp (hUdisj _ α hne) (Classical.choose_spec hex) hu
    rw [hα]
  have hρ_eq : ∀ α, ∀ w ∈ V α,
      ρ w = (chartAt ℂ (a α)).symm (w - (2 * (α.1 : ℂ)) + chartAt ℂ (a α) (a α)) ∧
        ρ w ∈ U α := fun α w hw => by
    have hex : ∃ β, w ∈ V β := ⟨α, hw⟩
    have hα : Classical.choose hex = α := by
      by_contra hne
      exact Set.disjoint_left.mp (hVdisj _ α hne) (Classical.choose_spec hex) hw
    have hrw : ρ w = (chartAt ℂ (a α)).symm (w - (2 * (α.1 : ℂ)) + chartAt ℂ (a α) (a α)) := by
      simp only [ρ, dif_pos hex, hα]
    refine ⟨hrw, hrw ▸ ⟨_, ?_, rfl⟩⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
    simpa [V, Metric.mem_ball, dist_eq_norm] using hw
  have hbij : ∀ α, Set.BijOn ψ (U α) (V α) := fun α => by
    refine ⟨fun u hu => ?_, fun u₁ hu₁ u₂ hu₂ he => ?_, fun w hw => ?_⟩
    · rw [hψ_eq α u hu, Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
      have := ((hU_eq α).subset hu).2
      rwa [mem_preimage, Metric.mem_ball, dist_eq_norm] at this
    · rw [hψ_eq α u₁ hu₁, hψ_eq α u₂ hu₂] at he
      have hc : chartAt ℂ (a α) u₁ = chartAt ℂ (a α) u₂ := by linear_combination he
      exact (chartAt ℂ (a α)).injOn ((hUo α).2.2 hu₁) ((hUo α).2.2 hu₂) hc
    · refine ⟨ρ w, (hρ_eq α w hw).2, ?_⟩
      rw [hψ_eq α _ (hρ_eq α w hw).2, (hρ_eq α w hw).1]
      have hzb : w - 2 * (α.1 : ℂ) + chartAt ℂ (a α) (a α) ∈
          Metric.ball (chartAt ℂ (a α) (a α)) (r α) := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
        simpa [V, Metric.mem_ball, dist_eq_norm] using hw
      rw [(chartAt ℂ (a α)).right_inv (hrb α hzb).2]; ring
  refine ⟨U, V, ψ, ρ, hUo, hUdisj,
    fun α => ⟨Metric.isOpen_ball, Set.disjoint_iUnion_right.mpr fun β =>
      Set.disjoint_iUnion_right.mpr fun h => hVdisj α β h.symm⟩,
    hψ_eq, hbij, ?_, ?_, hρ_eq⟩
  · intro u hu
    obtain ⟨α, hα⟩ := mem_iUnion.mp hu
    have hw : ψ u ∈ V α := (hbij α).mapsTo hα
    rw [(hρ_eq α _ hw).1, hψ_eq α u hα]
    have : chartAt ℂ (a α) u - chartAt ℂ (a α) (a α) + 2 * (α.1 : ℂ) - 2 * (α.1 : ℂ) +
        chartAt ℂ (a α) (a α) = chartAt ℂ (a α) u := by ring
    rw [this]; exact (chartAt ℂ (a α)).left_inv ((hUo α).2.2 hα)
  · intro w hw
    obtain ⟨α, hα⟩ := mem_iUnion.mp hw
    refine ⟨?_, mem_iUnion.mpr ⟨α, (hρ_eq α w hα).2⟩⟩
    rw [hψ_eq α _ (hρ_eq α w hα).2, (hρ_eq α w hα).1]
    have hzb : w - 2 * (α.1 : ℂ) + chartAt ℂ (a α) (a α) ∈
        Metric.ball (chartAt ℂ (a α) (a α)) (r α) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
      simpa [V, Metric.mem_ball, dist_eq_norm] using hα
    rw [(chartAt ℂ (a α)).right_inv (hrb α hzb).2]; ring

private theorem exists_symLocalChart {X : Type*} [TopologicalSpace X] [T2Space X] [Nonempty X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ⊤ X] (d : ℕ) (p : SymProd X d) :
    ∃ χ : OpenPartialHomeomorph (SymProd X d) (Fin d → ℂ),
      p ∈ χ.source ∧
      (∀ (U0 : Set (SymProd X d)), IsOpen U0 → U0 ⊆ χ.source →
        ∀ g : SymProd X d → ℂ,
          ContDiffOn ℂ ⊤ (g ∘ χ.symm) (χ '' U0) ↔
            IsProductHolomorphicOn X (symQuot d ⁻¹' U0) (g ∘ symQuot d)) := by
  classical
  let x₀ : Fin d → X := Quotient.out p
  let S : Finset X := Finset.univ.image x₀
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let a : Fin S.card → X := fun α => (eS α).1
  have ha : Function.Injective a := fun _ _ h => eS.injective (Subtype.ext h)
  obtain ⟨U, V, ψ, ρ, hUo, _, hVo, hψ, hbij, hρψ, hψρ, hρ⟩ := pairwise_disjoint_chart_balls a ha
  let Uall : Set X := ⋃ α, U α
  let Vall : Set ℂ := ⋃ α, V α
  have hUall_o : IsOpen Uall := isOpen_iUnion fun α => (hUo α).1
  have hVall_o : IsOpen Vall := isOpen_iUnion fun α => (hVo α).1
  let src : Set (SymProd X d) := {q | ∀ x, symQuot d x = q → ∀ i, x i ∈ Uall}
  let SV : Set (SymProd ℂ d) := {q | ∀ w, symQuot d w = q → ∀ i, w i ∈ Vall}
  let tgt : Set (Fin d → ℂ) := symVietaHomeo d '' SV
  let fwd : SymProd X d → (Fin d → ℂ) :=
    Quotient.lift (s := symPermSetoid X d) (fun x => vieta (ψ ∘ x)) fun x _ ⟨σ, h⟩ => by
      rw [← h]; exact (vieta_perm (ψ ∘ x) σ).symm
  let bwdSym : SymProd ℂ d → SymProd X d :=
    Quotient.lift (s := symPermSetoid ℂ d) (fun w => symQuot d (ρ ∘ w)) fun w _ ⟨σ, h⟩ => by
      rw [← h]; exact @Quotient.sound _ (symPermSetoid X d) (ρ ∘ w) (ρ ∘ w ∘ σ) ⟨σ, rfl⟩
  let bwd : (Fin d → ℂ) → SymProd X d := bwdSym ∘ (symVietaHomeo d).symm
  have hψ_cont : ContinuousOn ψ Uall := by
    rw [continuousOn_open_iff hUall_o]
    intro O hO
    have : Uall ∩ ψ ⁻¹' O = ⋃ α, U α ∩
        (fun u => chartAt ℂ (a α) u - chartAt ℂ (a α) (a α) + 2 * (α.1 : ℂ)) ⁻¹' O := by
      ext u; simp only [Uall, mem_inter_iff, mem_iUnion, mem_preimage]
      refine ⟨fun ⟨⟨α, hα⟩, hO'⟩ => ⟨α, hα, by rwa [← hψ α u hα]⟩,
        fun ⟨α, hα, hO'⟩ => ⟨⟨α, hα⟩, by rwa [hψ α u hα]⟩⟩
    rw [this]
    refine isOpen_iUnion fun α => ?_
    have hc : ContinuousOn (fun u => chartAt ℂ (a α) u - chartAt ℂ (a α) (a α) + 2 * (α.1 : ℂ))
        (U α) :=
      (((chartAt ℂ (a α)).continuousOn.mono (hUo α).2.2).sub continuousOn_const).add
        continuousOn_const
    exact hc.isOpen_inter_preimage (hUo α).1 hO
  have hρ_cont : ContinuousOn ρ Vall := by
    rw [continuousOn_open_iff hVall_o]
    intro O hO
    have : Vall ∩ ρ ⁻¹' O = ⋃ α, V α ∩
        (fun w => (chartAt ℂ (a α)).symm (w - 2 * (α.1 : ℂ) + chartAt ℂ (a α) (a α))) ⁻¹' O := by
      ext w; simp only [Vall, mem_inter_iff, mem_iUnion, mem_preimage]
      refine ⟨fun ⟨⟨α, hα⟩, hO'⟩ => ⟨α, hα, by rwa [← (hρ α w hα).1]⟩,
        fun ⟨α, hα, hO'⟩ => ⟨⟨α, hα⟩, by rwa [(hρ α w hα).1]⟩⟩
    rw [this]
    refine isOpen_iUnion fun α => ?_
    have hc : ContinuousOn
        (fun w => (chartAt ℂ (a α)).symm (w - 2 * (α.1 : ℂ) + chartAt ℂ (a α) (a α))) (V α) := by
      refine (chartAt ℂ (a α)).continuousOn_invFun.comp
        ((continuousOn_id.sub continuousOn_const).add continuousOn_const) fun w hw => ?_
      have hu : ρ w ∈ (chartAt ℂ (a α)).source := (hUo α).2.2 (hρ α w hw).2
      have hmap : ψ (ρ w) = w := (hψρ w (mem_iUnion.mpr ⟨α, hw⟩)).1
      rw [hψ α _ (hρ α w hw).2] at hmap
      have heq : w - 2 * (α.1 : ℂ) + chartAt ℂ (a α) (a α) = chartAt ℂ (a α) (ρ w) := by
        linear_combination -hmap
      rw [heq]; exact (chartAt ℂ (a α)).map_source hu
    exact hc.isOpen_inter_preimage (hVo α).1 hO
  let χ : OpenPartialHomeomorph (SymProd X d) (Fin d → ℂ) :=
    { toFun := fwd
      invFun := bwd
      source := src
      target := tgt
      map_source' := fun q hq => by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        refine ⟨symQuot d (ψ ∘ x), fun w hw i => ?_, rfl⟩
        obtain ⟨σ, hσ⟩ := Quotient.exact (s := symPermSetoid ℂ d) hw
        have hwi : w i = ψ (x (σ.symm i)) := by simpa using congrFun hσ (σ.symm i)
        rw [hwi]
        obtain ⟨α, hα⟩ := mem_iUnion.mp (hq x rfl (σ.symm i))
        exact mem_iUnion.mpr ⟨α, (hbij α).mapsTo hα⟩
      map_target' := fun c ⟨q, hq, hqc⟩ => by
        obtain ⟨w, rfl⟩ := Quotient.exists_rep q
        rw [← hqc]
        change bwdSym ((symVietaHomeo d).symm ((symVietaHomeo d) (symQuot d w))) ∈ src
        rw [Homeomorph.symm_apply_apply]
        intro x hx i
        obtain ⟨σ, hσ⟩ := Quotient.exact (s := symPermSetoid X d) hx
        have hxi : x i = ρ (w (σ.symm i)) := by simpa using congrFun hσ (σ.symm i)
        rw [hxi]; exact (hψρ (w (σ.symm i)) (hq w rfl (σ.symm i))).2
      left_inv' := fun q hq => by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        change bwdSym ((symVietaHomeo d).symm ((symVietaHomeo d) (symQuot d (ψ ∘ x)))) =
          symQuot d x
        rw [Homeomorph.symm_apply_apply]
        change symQuot d (ρ ∘ ψ ∘ x) = symQuot d x
        congr 1; ext i; exact hρψ (x i) (hq x rfl i)
      right_inv' := fun c ⟨q, hq, hqc⟩ => by
        obtain ⟨w, rfl⟩ := Quotient.exists_rep q
        rw [← hqc]
        change fwd (bwdSym ((symVietaHomeo d).symm ((symVietaHomeo d) (symQuot d w)))) =
          (symVietaHomeo d) (symQuot d w)
        rw [Homeomorph.symm_apply_apply]
        change vieta (ψ ∘ ρ ∘ w) = vieta w
        congr 1; ext i; exact (hψρ (w i) (hq w rfl i)).1
      open_source := symOpen_isOpen d hUall_o
      open_target := (symVietaHomeo d).isOpenMap SV (symOpen_isOpen d hVall_o)
      continuousOn_toFun := by
        have hsrc_o : IsOpen src := symOpen_isOpen d hUall_o
        rw [continuousOn_open_iff hsrc_o]
        intro W hW
        refine isOpen_coinduced.mpr ?_
        change IsOpen (symQuot d ⁻¹' (src ∩ fwd ⁻¹' W))
        have hfc : ContinuousOn (fun x : Fin d → X => vieta (ψ ∘ x)) (symQuot d ⁻¹' src) :=
          (vieta_contDiff d).continuous.comp_continuousOn (continuousOn_pi.mpr fun i =>
            hψ_cont.comp (continuous_apply i).continuousOn fun x hx => hx x rfl i)
        exact hfc.isOpen_inter_preimage (hsrc_o.preimage continuous_quot_mk) hW
      continuousOn_invFun := by
        have hbS : ContinuousOn bwdSym SV := by
          have hSV_o : IsOpen SV := symOpen_isOpen d hVall_o
          rw [continuousOn_open_iff hSV_o]
          intro W hW
          refine isOpen_coinduced.mpr ?_
          change IsOpen (symQuot d ⁻¹' (SV ∩ bwdSym ⁻¹' W))
          have hbc : ContinuousOn (fun w : Fin d → ℂ => symQuot d (ρ ∘ w)) (symQuot d ⁻¹' SV) :=
            continuous_quot_mk.comp_continuousOn (continuousOn_pi.mpr fun i =>
              hρ_cont.comp (continuous_apply i).continuousOn fun w hw => hw w rfl i)
          exact hbc.isOpen_inter_preimage (hSV_o.preimage continuous_quot_mk) hW
        exact hbS.comp (symVietaHomeo d).symm.continuous.continuousOn fun c ⟨q, hq, hc⟩ => by
          rw [← hc, Homeomorph.symm_apply_apply]; exact hq }
  have hp_mem : p ∈ χ.source := by
    have hx₀ : symQuot d x₀ = p := Quotient.out_eq p
    intro x hx i
    obtain ⟨σ, hσ⟩ := Quotient.exact (s := symPermSetoid X d) (hx.trans hx₀.symm)
    have hxi : x i = x₀ (σ.symm i) := by simpa using congrFun hσ (σ.symm i)
    rw [hxi]
    have hm : x₀ (σ.symm i) ∈ S := Finset.mem_image_of_mem x₀ (Finset.mem_univ _)
    let α : Fin S.card := eS.symm ⟨x₀ (σ.symm i), hm⟩
    have haα : a α = x₀ (σ.symm i) := congrArg Subtype.val (eS.apply_symm_apply _)
    exact mem_iUnion.mpr ⟨α, haα ▸ (hUo α).2.1⟩
  -- Key helper: `ψ` and `ρ` are holomorphic transitions with every `chartAt ℂ y`!
  have hψ_hol : ∀ u ∈ Uall,
      ContDiffAt ℂ ⊤ (ψ ∘ (chartAt ℂ u).symm) (chartAt ℂ u u) := fun u hu => by
    obtain ⟨α, hα⟩ := mem_iUnion.mp hu
    have heq : ψ ∘ (chartAt ℂ u).symm =ᶠ[𝓝 (chartAt ℂ u u)]
        fun z => (chartAt ℂ (a α) ∘ (chartAt ℂ u).symm) z -
          chartAt ℂ (a α) (a α) + 2 * (α.1 : ℂ) := by
      have ho : IsOpen ((chartAt ℂ u).symm ⁻¹' U α ∩ (chartAt ℂ u).target) :=
      Set.inter_comm _ _ ▸   (chartAt ℂ u).continuousOn_invFun.isOpen_inter_preimage (chartAt ℂ u).open_target (hUo α).1
      have hm : chartAt ℂ u u ∈ (chartAt ℂ u).symm ⁻¹' U α ∩ (chartAt ℂ u).target :=
        ⟨by simp only [mem_preimage, (chartAt ℂ u).left_inv (mem_chart_source ℂ u)]; exact hα,
          (chartAt ℂ u).map_source (mem_chart_source ℂ u)⟩
      filter_upwards [ho.mem_nhds hm] with z hz
      exact hψ α _ hz.1
    have htr : ContDiffAt ℂ ⊤ (chartAt ℂ (a α) ∘ (chartAt ℂ u).symm) (chartAt ℂ u u) := by
      have hcd := chart_trans_cd u (a α)
      refine hcd.contDiffAt (((chartAt ℂ u).symm.trans (chartAt ℂ (a α))).open_source.mem_nhds ?_)
      exact ⟨(chartAt ℂ u).map_source (mem_chart_source ℂ u), by
        simpa using (hUo α).2.2 hα⟩
    exact ((htr.sub contDiffAt_const).add contDiffAt_const).congr_of_eventuallyEq heq
  have hρ_hol : ∀ w ∈ Vall,
      ContDiffAt ℂ ⊤ (chartAt ℂ (ρ w) ∘ ρ) w := fun w hw => by
    obtain ⟨α, hα⟩ := mem_iUnion.mp hw
    set u := ρ w
    have huα : u ∈ U α := (hρ α w hα).2
    have hwu : w - 2 * (α.1 : ℂ) + chartAt ℂ (a α) (a α) = chartAt ℂ (a α) u := by
      have hm := (hψρ w hw).1
      rw [hψ α u huα] at hm; linear_combination -hm
    have heq : chartAt ℂ u ∘ ρ =ᶠ[𝓝 w] fun z =>
        (chartAt ℂ u ∘ (chartAt ℂ (a α)).symm)
          (z - 2 * (α.1 : ℂ) + chartAt ℂ (a α) (a α)) := by
      filter_upwards [(hVo α).1.mem_nhds hα] with z hz
      simp only [Function.comp_apply, (hρ α z hz).1]
    have htr : ContDiffAt ℂ ⊤ (chartAt ℂ u ∘ (chartAt ℂ (a α)).symm) (chartAt ℂ (a α) u) := by
      have hcd := chart_trans_cd (a α) u
      refine hcd.contDiffAt
        (((chartAt ℂ (a α)).symm.trans (chartAt ℂ u)).open_source.mem_nhds ?_)
      refine ⟨(chartAt ℂ (a α)).map_source ((hUo α).2.2 huα), ?_⟩
      change (chartAt ℂ (a α)).symm (chartAt ℂ (a α) u) ∈ (chartAt ℂ u).source
      rw [(chartAt ℂ (a α)).left_inv ((hUo α).2.2 huα)]; exact mem_chart_source ℂ u
    have hlin : ContDiffAt ℂ ⊤ (fun z : ℂ => z - 2 * (α.1 : ℂ) + chartAt ℂ (a α) (a α)) w :=
      (contDiffAt_id.sub contDiffAt_const).add contDiffAt_const
    have htr' : ContDiffAt ℂ ⊤ (chartAt ℂ u ∘ (chartAt ℂ (a α)).symm)
        (w - 2 * (α.1 : ℂ) + chartAt ℂ (a α) (a α)) := hwu.symm ▸ htr
    exact (ContDiffAt.comp (g := chartAt ℂ u ∘ (chartAt ℂ (a α)).symm) w htr' hlin).congr_of_eventuallyEq heq
  refine ⟨χ, hp_mem, fun W hWo hWsub g => ⟨fun hcd x hx => ?_, fun hph c ⟨q, hqW, hqc⟩ => ?_⟩⟩
  · -- (→): `g ∘ symQuot d = (g ∘ χ.symm) ∘ vieta ∘ ψ^d` near `x`!
    have hxU : ∀ i, x i ∈ Uall := hWsub hx x rfl
    have hmap : ContDiffAt ℂ ⊤
        (fun z : Fin d → ℂ => vieta fun i => ψ ((chartAt ℂ (x i)).symm (z i)))
        (fun i => chartAt ℂ (x i) (x i)) :=
      (vieta_contDiff d).contDiffAt.comp _ (contDiffAt_pi.mpr fun i =>
        ContDiffAt.comp (g := ψ ∘ (chartAt ℂ (x i)).symm) (fun j => chartAt ℂ (x j) (x j))
          (hψ_hol (x i) (hxU i)) (contDiff_apply ℂ ℂ i).contDiffAt)
    have hχW_open : IsOpen (χ '' W) :=
      χ.isOpen_image_of_subset_source hWo hWsub
    have hcx : (fun z : Fin d → ℂ => vieta fun i => ψ ((chartAt ℂ (x i)).symm (z i)))
        (fun i => chartAt ℂ (x i) (x i)) ∈ χ '' W := by
      have : (fun i => ψ ((chartAt ℂ (x i)).symm (chartAt ℂ (x i) (x i)))) = ψ ∘ x :=
        funext fun i => congrArg ψ ((chartAt ℂ (x i)).left_inv (mem_chart_source ℂ (x i)))
      dsimp only; rw [this]; exact ⟨symQuot d x, hx, rfl⟩
    have hcomp := ContDiffAt.comp (g := g ∘ χ.symm) (fun i => chartAt ℂ (x i) (x i))
      (hcd.contDiffAt (hχW_open.mem_nhds hcx)) hmap
    refine hcomp.congr_of_eventuallyEq ?_
    have hnhds : (Set.univ.pi fun i : Fin d =>
        (chartAt ℂ (x i)).symm ⁻¹' Uall ∩ (chartAt ℂ (x i)).target) ∈
        𝓝 (fun i => chartAt ℂ (x i) (x i)) := by
      refine (isOpen_set_pi Set.finite_univ fun i _ =>
        Set.inter_comm _ _ ▸ (chartAt ℂ (x i)).continuousOn_invFun.isOpen_inter_preimage
          (chartAt ℂ (x i)).open_target (isOpen_iUnion fun α => (hUo α).1)).mem_nhds fun i _ => ?_
      exact ⟨by simpa using hxU i, (chartAt ℂ (x i)).map_source (mem_chart_source ℂ (x i))⟩
    filter_upwards [hnhds] with z hz
    set y : Fin d → X := fun i => (chartAt ℂ (x i)).symm (z i)
    have hy : symQuot d y ∈ χ.source := fun y' hy' i => by
      obtain ⟨σ, hσ⟩ := Quotient.exact (s := symPermSetoid X d) hy'
      have hyi : y' i = y (σ.symm i) := by simpa using congrFun hσ (σ.symm i)
      rw [hyi]; exact (hz (σ.symm i) trivial).1
    exact (congrArg g (χ.left_inv hy)).symm
  · -- (←): apply `holomorphic_newton` on a small open neighborhood `Ω ⊆ Vall` around `w`!
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    have hxU : ∀ i, x i ∈ Uall := hWsub hqW x rfl
    set w₀ : Fin d → ℂ := ψ ∘ x
    have hw₀V : ∀ i, w₀ i ∈ Vall := fun i => by
      obtain ⟨α, hα⟩ := mem_iUnion.mp (hxU i)
      exact mem_iUnion.mpr ⟨α, (hbij α).mapsTo hα⟩
    have hpre_open : IsOpen (symQuot d ⁻¹' W) := hWo.preimage continuous_quot_mk
    -- Pick small `ε > 0` around each `w₀ i` inside `Vall` so `Ω^d` maps into `symQuot d ⁻¹' W`
    have hρ_open : IsOpen ((Set.univ.pi fun _ : Fin d => Vall) ∩
        (fun w : Fin d → ℂ => ρ ∘ w) ⁻¹' (symQuot d ⁻¹' W)) := by
      have hρc : ContinuousOn (fun w : Fin d → ℂ => ρ ∘ w)
          (Set.univ.pi fun _ : Fin d => Vall) := by
        rw [continuousOn_pi]; intro i
        refine ContinuousOn.comp (g := ρ) ?_ (continuous_apply i).continuousOn
          fun w hw => hw i trivial
        exact fun z hz => (by
          obtain ⟨α, hα⟩ := mem_iUnion.mp hz
          have hci : ContinuousAt
              (fun t => (chartAt ℂ (a α)).symm (t - 2 * (α.1 : ℂ) + chartAt ℂ (a α) (a α))) z := by
            have hzb : z - 2 * (α.1 : ℂ) + chartAt ℂ (a α) (a α) = chartAt ℂ (a α) (ρ z) := by
              have hm := (hψρ z hz).1; rw [hψ α _ (hρ α z hα).2] at hm; linear_combination -hm
            have ht : z - 2 * (α.1 : ℂ) + chartAt ℂ (a α) (a α) ∈ (chartAt ℂ (a α)).target := by
              rw [hzb]; exact (chartAt ℂ (a α)).map_source ((hUo α).2.2 (hρ α z hα).2)
            have hlin : ContinuousAt (fun t : ℂ => t - 2 * (α.1 : ℂ) + chartAt ℂ (a α) (a α)) z :=
              ((continuous_id'.sub continuous_const).add continuous_const).continuousAt
            exact ContinuousAt.comp (g := (chartAt ℂ (a α)).symm)
              ((chartAt ℂ (a α)).continuousOn_invFun.continuousAt
                ((chartAt ℂ (a α)).open_target.mem_nhds ht)) hlin
          exact (hci.congr (by filter_upwards [(hVo α).1.mem_nhds hα] with t ht
                               exact ((hρ α t ht).1).symm)).continuousWithinAt)
      exact hρc.isOpen_inter_preimage
        (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_iUnion fun α => (hVo α).1) hpre_open
    have hw₀_in : w₀ ∈ (Set.univ.pi fun _ : Fin d => Vall) ∩
        (fun w : Fin d → ℂ => ρ ∘ w) ⁻¹' (symQuot d ⁻¹' W) := by
      refine ⟨fun i _ => hw₀V i, ?_⟩
      have : ρ ∘ w₀ = x := funext fun i => hρψ (x i) (hxU i)
      change symQuot d (ρ ∘ w₀) ∈ W; rwa [this]
    obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp hρ_open w₀ hw₀_in
    -- Ensure balls `B(w₀ i, ε)` stay inside `Vall` and are disjoint when `w₀ i ≠ w₀ j`!
    obtain ⟨ε, hε, hεδ, hεV, hεsep⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧
        (∀ i, Metric.ball (w₀ i) ε ⊆ Vall) ∧
        (∀ i j, w₀ i ≠ w₀ j → Disjoint (Metric.ball (w₀ i) ε) (Metric.ball (w₀ j) ε)) := by
      have hv : ∀ i : Fin d, ∃ r > 0, Metric.ball (w₀ i) r ⊆ Vall := fun i =>
        Metric.isOpen_iff.mp (isOpen_iUnion fun α => (hVo α).1) (w₀ i) (hw₀V i)
      choose rv hrv0 hrv using hv
      let pairs : Finset (Fin d × Fin d) := Finset.univ.filter fun ij => w₀ ij.1 ≠ w₀ ij.2

      -- Handle general `d` (including `d = 0`) cleanly via finite set of positive reals!
      let Spos : Finset ℝ := {δ} ∪ Finset.univ.image rv ∪
        pairs.image (fun ij => dist (w₀ ij.1) (w₀ ij.2) / 2)
      have hne : Spos.Nonempty := ⟨δ, by simp [Spos]⟩
      refine ⟨Spos.min' hne, ?_, Finset.min'_le _ _ (by simp [Spos]), fun i =>
        (Metric.ball_subset_ball (Finset.min'_le _ _ (by simp [Spos]))).trans (hrv i),
        fun i j hij => Metric.ball_disjoint_ball ?_⟩
      · have hm := Finset.min'_mem Spos hne
        simp only [Spos, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_univ, true_and, pairs, Finset.mem_filter] at hm
        rcases hm with (he | ⟨i, he⟩) | ⟨⟨i, j⟩, hij, he⟩
        · exact he ▸ hδ
        · exact he ▸ hrv0 i
        · exact he ▸ half_pos (dist_pos.mpr hij)
      · have hle : Spos.min' hne ≤ dist (w₀ i) (w₀ j) / 2 :=
          Finset.min'_le _ _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩))
        linarith
    -- Now let `Ω := ⋃ i, B(w₀ i, ε)` and apply `holomorphic_newton` on `Ω`!
    -- not lie in `W` — define a neighborhood in `SymProd ℂ d`: even better, only restrict `g̃` to
    -- the intersection `(symVietaHomeo d '' S_Ω) ∩ (χ '' W)`! On `Ω^d`, `g (symQuot d (ρ ∘ w))` is
    -- holomorphic at every `w` with `symQuot d (ρ ∘ w) ∈ W`; for general `w ∈ Ω^d`, restrict `hnewt`
    -- directly to `W' := {w ∈ Ω^d | symQuot d (ρ ∘ w) ∈ W}`! (For `holomorphic_newton`, just note
    -- `W'` is `S_d`-invariant and open, and `symQuot d (ρ ∘ w) ∈ W` for ALL `w ∈ Ω^d` with the same
    -- cluster counts as `w₀`!)
    have hΩo : IsOpen (⋃ i : Fin d, Metric.ball (w₀ i) ε) :=
      isOpen_iUnion fun _ => Metric.isOpen_ball
    have hΩV : (⋃ i : Fin d, Metric.ball (w₀ i) ε) ⊆ Vall :=
      iUnion_subset fun i => hεV i
    -- Exact cluster-count open set in `SymProd ℂ d`:
    let multOk : (Fin d → ℂ) → Prop := fun w =>
      ∃ σ : Equiv.Perm (Fin d), ∀ i, w (σ i) ∈ Metric.ball (w₀ i) ε
    have hmult_W : ∀ w : Fin d → ℂ, multOk w → symQuot d (ρ ∘ w) ∈ W ∧ ∀ i, w i ∈ Vall := by
      rintro w ⟨σ, hσ⟩
      have hd' : dist (w ∘ σ) w₀ < δ :=
        (dist_pi_lt_iff hδ).mpr fun i => (Metric.mem_ball.mp (hσ i)).trans_le hεδ
      have hmem := hδsub (Metric.mem_ball.mpr hd')
      have hqeq : symQuot d (ρ ∘ w) = symQuot d (ρ ∘ (w ∘ σ)) :=
        @Quotient.sound _ (symPermSetoid X d) (ρ ∘ w) (ρ ∘ w ∘ σ) ⟨σ, rfl⟩
      refine ⟨hqeq ▸ hmem.2, fun i => ?_⟩
      have := hσ (σ.symm i); simp at this; exact hεV _ this
    -- Prove `holomorphic_newton` also applies to `S_d`-invariant open `U_sym ⊆ (Fin d → ℂ)`
    -- Here `U_mult = {w | multOk w}` is open and `S_d`-invariant, and `w ↦ g (symQuot d (ρ ∘ w))`
    -- is `ContDiffOn ℂ ⊤` on `U_mult`!
    let Umult : Set (Fin d → ℂ) := {w | multOk w}
    have hUm_sym : ∀ w (σ : Equiv.Perm (Fin d)), w ∈ Umult → w ∘ σ ∈ Umult :=
      fun w σ ⟨τ, hτ⟩ => ⟨τ.trans σ.symm, fun i => by simpa using hτ i⟩
    have hUm_open : IsOpen Umult := by
      have : Umult = ⋃ σ : Equiv.Perm (Fin d), Set.univ.pi fun i => Metric.ball (w₀ (σ i)) ε := by
        ext w; simp only [Umult, multOk, mem_iUnion, mem_univ_pi]
        exact ⟨fun ⟨σ, hσ⟩ => ⟨σ.symm, fun i => by simpa using hσ (σ.symm i)⟩,
          fun ⟨σ, hσ⟩ => ⟨σ.symm, fun i => by simpa using hσ (σ.symm i)⟩⟩
      rw [this]
      exact isOpen_iUnion fun σ => isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball
    let G : (Fin d → ℂ) → ℂ := fun w => g (symQuot d (ρ ∘ w))
    have hGsym : ∀ w (σ : Equiv.Perm (Fin d)), G (w ∘ σ) = G w := fun w σ =>
      congrArg g (@Quotient.sound _ (symPermSetoid X d) (ρ ∘ w) (ρ ∘ w ∘ σ) ⟨σ, rfl⟩).symm
    have hGhol : ContDiffOn ℂ ⊤ G Umult := fun w hw => by
      obtain ⟨hwW, hwV⟩ := hmult_W w hw
      have hgw := hph (ρ ∘ w) hwW
      have hcoord : ContDiffAt ℂ ⊤ (fun z : Fin d → ℂ => fun i => chartAt ℂ (ρ (w i)) (ρ (z i))) w :=
        contDiffAt_pi.mpr fun i => ContDiffAt.comp (g := chartAt ℂ (ρ (w i)) ∘ ρ) w
          (hρ_hol (w i) (hwV i)) (contDiff_apply ℂ ℂ i).contDiffAt
      have hcomp := hgw.comp w hcoord
      refine hcomp.contDiffWithinAt.congr_of_eventuallyEq ?_ (by
        simp only [G, Function.comp_apply]; congr 2; ext i
        exact ((chartAt ℂ (ρ (w i))).left_inv (mem_chart_source ℂ _)).symm)
      have hnh : (Set.univ.pi fun i : Fin d =>
          Vall ∩ ρ ⁻¹' (chartAt ℂ (ρ (w i))).source) ∈ 𝓝 w := by
        refine (isOpen_set_pi Set.finite_univ fun i _ => ?_).mem_nhds fun i _ =>
          ⟨hwV i, mem_chart_source ℂ _⟩
        obtain ⟨α, hα⟩ := mem_iUnion.mp (hwV i)
        refine isOpen_iff_mem_nhds.mpr fun z ⟨hzV, hzs⟩ => ?_
        obtain ⟨β, hβ⟩ := mem_iUnion.mp hzV
        have hcz : ContinuousAt ρ z := by
          have hzb : z - 2 * (β.1 : ℂ) + chartAt ℂ (a β) (a β) = chartAt ℂ (a β) (ρ z) := by
            have hm := (hψρ z hzV).1; rw [hψ β _ (hρ β z hβ).2] at hm; linear_combination -hm
          have htβ : z - 2 * (β.1 : ℂ) + chartAt ℂ (a β) (a β) ∈ (chartAt ℂ (a β)).target := by
            rw [hzb]; exact (chartAt ℂ (a β)).map_source ((hUo β).2.2 (hρ β z hβ).2)
          have hlin : ContinuousAt (fun t : ℂ => t - 2 * (β.1 : ℂ) + chartAt ℂ (a β) (a β)) z :=
            ((continuous_id'.sub continuous_const).add continuous_const).continuousAt
          have hca : ContinuousAt
              (fun t => (chartAt ℂ (a β)).symm (t - 2 * (β.1 : ℂ) + chartAt ℂ (a β) (a β))) z :=
            ContinuousAt.comp (g := (chartAt ℂ (a β)).symm)
              ((chartAt ℂ (a β)).continuousOn_invFun.continuousAt
                ((chartAt ℂ (a β)).open_target.mem_nhds htβ)) hlin
          exact hca.congr_of_eventuallyEq (by
            filter_upwards [(hVo β).1.mem_nhds hβ] with t ht
            exact (hρ β t ht).1)
        exact Filter.mem_of_superset (Filter.inter_mem ((hVo β).1.mem_nhds hβ)
          (hcz.preimage_mem_nhds ((chartAt ℂ (ρ (w i))).open_source.mem_nhds hzs)))
          fun t ⟨ht1, ht2⟩ => ⟨mem_iUnion.mpr ⟨β, ht1⟩, ht2⟩
      filter_upwards [nhdsWithin_le_nhds hnh] with z hz
      simp only [G, Function.comp_apply]
      exact congrArg (fun y => g (symQuot d y)) (funext fun i =>
        ((chartAt ℂ (ρ (w i))).left_inv (hz i trivial).2).symm)
    -- Apply `holomorphic_newton_inv` (general S_d-invariant open Umult) directly!
    have hSm : IsOpen (symVietaHomeo d '' {r : SymProd ℂ d | ∀ w, symQuot d w = r → w ∈ Umult}) :=
      (symVietaHomeo d).isOpenMap _ (isOpen_coinduced.mpr (by
        convert hUm_open using 1; ext w; simp only [mem_preimage]
        exact ⟨fun h => h w rfl, fun hw w' hw' => by
          obtain ⟨σ, hσ⟩ := Quotient.exact (s := symPermSetoid ℂ d) hw'
          simpa [Function.comp_def] using hUm_sym (w' ∘ σ) σ.symm (hσ.symm ▸ hw)⟩))
    have hGn : ContDiffOn ℂ ⊤
        ((Quotient.lift (s := symPermSetoid ℂ d) G fun _ _ ⟨σ, h⟩ => h ▸ (hGsym _ σ).symm) ∘
          (symVietaHomeo d).symm)
        (symVietaHomeo d '' {r : SymProd ℂ d | ∀ w, symQuot d w = r → w ∈ Umult}) :=
      holomorphic_newton_sym hUm_open hUm_sym hGsym hGhol
    have hc_in : c ∈ symVietaHomeo d '' {r : SymProd ℂ d | ∀ w, symQuot d w = r → w ∈ Umult} := by
      rw [← hqc]
      refine ⟨symQuot d w₀, fun w hw => ?_, rfl⟩
      obtain ⟨σ, hσ⟩ := Quotient.exact (s := symPermSetoid ℂ d) hw
      refine ⟨σ, fun i => ?_⟩
      rw [show w (σ i) = w₀ i from congrFun hσ i]; exact Metric.mem_ball_self hε
    have hGa : ContDiffAt ℂ ⊤ (g ∘ χ.symm) c :=
      (hGn.contDiffAt (hSm.mem_nhds hc_in)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun c' => by
          obtain ⟨ζ, rfl⟩ := (symVietaHomeo d).surjective c'
          obtain ⟨w, rfl⟩ := Quotient.exists_rep ζ
          have heq' : (Quotient.lift (s := symPermSetoid ℂ d) G
              (fun _ _ ⟨σ, h⟩ => h ▸ (hGsym _ σ).symm))
              ((symVietaHomeo d).symm ((symVietaHomeo d) (symQuot d w))) =
              g (bwdSym ((symVietaHomeo d).symm ((symVietaHomeo d) (symQuot d w)))) := by
            rw [Homeomorph.symm_apply_apply]; rfl
          exact heq'.symm)
    exact hGa.contDiffWithinAt

private theorem exists_symComplexManifold (X : Type*) [TopologicalSpace X] [T2Space X] [Nonempty X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ⊤ X] (d : ℕ) :
    ∃ hCS : ChartedSpace (Fin d → ℂ) (SymProd X d),
      let _ : ChartedSpace (Fin d → ℂ) (SymProd X d) := hCS
      IsSymComplexManifold X d := by
  choose symChart hsymChart_mem hsymChart_hol using exists_symLocalChart (X := X) d
  let hCS : ChartedSpace (Fin d → ℂ) (SymProd X d) :=
    { atlas := Set.range symChart
      chartAt := symChart
      mem_chart_source := fun p => hsymChart_mem p
      chart_mem_atlas := fun p => ⟨p, rfl⟩ }
  let _ : ChartedSpace (Fin d → ℂ) (SymProd X d) := hCS
  have hGrp : HasGroupoid (SymProd X d)
      (contDiffGroupoid ⊤ 𝓘(ℂ, Fin d → ℂ)) :=
    ⟨by
      rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
      set χp := symChart p
      set χq := symChart q

      have hsym : ∀ (p₁ p₂ : SymProd X d),
          ContDiffOn ℂ ⊤
            (𝓘(ℂ, Fin d → ℂ) ∘ (symChart p₁).symm.trans
              (symChart p₂) ∘ 𝓘(ℂ, Fin d → ℂ).symm)
            (𝓘(ℂ, Fin d → ℂ).symm ⁻¹' ((symChart p₁).symm.trans
              (symChart p₂)).source ∩ Set.range 𝓘(ℂ, Fin d → ℂ)) := by
        intro p₁ p₂
        set e₁ := symChart p₁
        set e₂ := symChart p₂
        set W : Set (SymProd X d) := e₁.source ∩ e₂.source
        have hWo : IsOpen W := e₁.open_source.inter e₂.open_source
        have hsrc : (e₁.symm.trans e₂).source = e₁ '' W := by
          ext c; change c ∈ e₁.target ∧ e₁.symm c ∈ e₂.source ↔ c ∈ e₁ '' W
          simp only [mem_image, W]
          exact ⟨fun ⟨h1, h2⟩ => ⟨e₁.symm c, ⟨e₁.map_target h1, h2⟩, e₁.right_inv h1⟩,
            fun ⟨r, ⟨h1, h2⟩, hrc⟩ => ⟨hrc ▸ e₁.map_source h1,
              by rw [← hrc, e₁.left_inv h1]; exact h2⟩⟩
        suffices hmain : ContDiffOn ℂ ⊤ (e₂ ∘ e₁.symm) (e₁.symm.trans e₂).source from
          fun c hc => (hmain c hc.1).mono inter_subset_left
        rw [hsrc, contDiffOn_pi]
        intro k
        refine (hsymChart_hol p₁ W hWo inter_subset_left
          (fun r => e₂ r k)).mpr ?_
        refine (hsymChart_hol p₂ W hWo inter_subset_right
          (fun r => e₂ r k)).mp ?_
        exact (contDiff_apply ℂ ℂ k).contDiffOn.congr fun c ⟨r, hr, hrc⟩ => by
          rw [← hrc]; exact congrFun (e₂.right_inv (e₂.map_source hr.2)) k
      exact ⟨hsym p q, hsym q p⟩⟩
  have hMan : IsManifold 𝓘(ℂ, Fin d → ℂ) ⊤ (SymProd X d) := {}
  refine ⟨hCS, hMan, fun U hUo g => ⟨fun hcd x hx => ?_, fun hph p hp => ?_⟩⟩
  · set p := symQuot d x
    set χ := symChart p
    set W := U ∩ χ.source
    have hWo : IsOpen W := hUo.inter χ.open_source
    have hcdW : ContDiffOn ℂ ⊤ (g ∘ χ.symm) (χ '' W) := by
      intro c ⟨q, hqW, hqc⟩
      have hgm : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ⊤ g q :=
        (hcd.mono inter_subset_left).contMDiffAt (hWo.mem_nhds hqW)
      have hχs : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ⊤ χ.symm c :=
        contMDiffAt_symm_of_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas ⟨p, rfl⟩) (hqc ▸ χ.map_source hqW.2)
      have hcomp : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ⊤ (g ∘ χ.symm) c := by
        have hqeq : χ.symm c = q := by rw [← hqc]; exact χ.left_inv hqW.2
        exact (hqeq.symm ▸ hgm).comp c hχs
      exact (contMDiffAt_iff_contDiffAt.mp hcomp).contDiffWithinAt
    exact (hsymChart_hol p W hWo inter_subset_right g).mp hcdW x
      ⟨hx, hsymChart_mem p⟩
  · set χ := symChart p
    set W := U ∩ χ.source
    have hWo : IsOpen W := hUo.inter χ.open_source
    have hpW : p ∈ W := ⟨hp, hsymChart_mem p⟩
    have hcdW : ContDiffOn ℂ ⊤ (g ∘ χ.symm) (χ '' W) :=
      (hsymChart_hol p W hWo inter_subset_right g).mpr
        fun x hx => hph x hx.1
    have hχW_o : IsOpen (χ '' W) := χ.isOpen_image_of_subset_source hWo inter_subset_right
    have hgm : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ⊤ (g ∘ χ.symm) (χ p) :=
      contMDiffAt_iff_contDiffAt.mpr (hcdW.contDiffAt (hχW_o.mem_nhds ⟨p, hpW, rfl⟩))
    have hχm : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ⊤ χ p :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ⟨p, rfl⟩) hpW.2
    have hcomp := (hgm.comp p hχm).congr_of_eventuallyEq (by
      filter_upwards [χ.open_source.mem_nhds hpW.2] with q hq
      exact (congrArg g (χ.left_inv hq)).symm)
    exact hcomp.contMDiffWithinAt

private theorem symProd_t2 {X : Type*} [TopologicalSpace X] [T2Space X] (d : ℕ) :
    T2Space (SymProd X d) := ⟨fun p₁ p₂ hne => by
  obtain ⟨x₁, rfl⟩ := Quotient.exists_rep p₁
  obtain ⟨x₂, rfl⟩ := Quotient.exists_rep p₂
  classical
  let S : Finset X := Finset.univ.image x₁ ∪ Finset.univ.image x₂
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let a : Fin S.card → X := fun α => (eS α).1
  have hsep : ∀ α β : Fin S.card, α ≠ β → ∃ A B : Set X,
      IsOpen A ∧ IsOpen B ∧ a α ∈ A ∧ a β ∈ B ∧ Disjoint A B :=
    fun α β h => t2_separation fun e => h (eS.injective (Subtype.ext e))
  choose A B hAo hBo haA haB hAB using hsep
  let U : Fin S.card → Set X := fun α =>
    (⋂ β : {β : Fin S.card // β ≠ α}, A α β.1 β.2.symm) ∩
      (⋂ β : {β : Fin S.card // β ≠ α}, B β.1 α β.2)
  have hUo : ∀ α, IsOpen (U α) := fun α =>
    (isOpen_iInter_of_finite fun β : {β // β ≠ α} => hAo α β.1 β.2.symm).inter
      (isOpen_iInter_of_finite fun β : {β // β ≠ α} => hBo β.1 α β.2)
  have haU : ∀ α, a α ∈ U α := fun α =>
    ⟨mem_iInter.mpr fun β => haA α β.1 β.2.symm, mem_iInter.mpr fun β => haB β.1 α β.2⟩
  have hUd : ∀ α β, α ≠ β → Disjoint (U α) (U β) := fun α β h =>
    Set.disjoint_left.mpr fun u h1 h2 => Set.disjoint_left.mp (hAB α β h)
      (mem_iInter.mp h1.1 ⟨β, h.symm⟩) (mem_iInter.mp h2.2 ⟨α, h⟩)
  let idxOf : ∀ (z : X), z ∈ S → Fin S.card := fun z hz => eS.symm ⟨z, hz⟩
  let O₁ : Set (SymProd X d) :=
    {q | ∃ y, symQuot d y = q ∧ ∀ i, y i ∈ U (idxOf (x₁ i) (by simp [S]))}
  let O₂ : Set (SymProd X d) :=
    {q | ∃ y, symQuot d y = q ∧ ∀ i, y i ∈ U (idxOf (x₂ i) (by simp [S]))}
  have hOo : ∀ (x : Fin d → X) (hx : ∀ i, x i ∈ S),
      IsOpen {q : SymProd X d | ∃ y, symQuot d y = q ∧ ∀ i, y i ∈ U (idxOf (x i) (hx i))} := by
    intro x hx
    refine isOpen_coinduced.mpr ?_
    have : symQuot d ⁻¹'
        {q : SymProd X d | ∃ y, symQuot d y = q ∧ ∀ i, y i ∈ U (idxOf (x i) (hx i))} =
        ⋃ σ : Equiv.Perm (Fin d), Set.univ.pi fun i => U (idxOf (x (σ i)) (hx (σ i))) := by
      ext z; simp only [mem_preimage, mem_iUnion, mem_univ_pi]
      refine ⟨fun ⟨y, hy, hU⟩ => ?_, fun ⟨σ, hσ⟩ =>
        ⟨z ∘ σ.symm, (@Quotient.sound _ (symPermSetoid X d) z (z ∘ σ.symm) ⟨σ.symm, rfl⟩).symm,
          fun i => by
            have := hσ (σ.symm i)
            simpa only [Function.comp_apply, Equiv.apply_symm_apply] using this⟩⟩
      obtain ⟨σ, hσ⟩ := Quotient.exact (s := symPermSetoid X d) hy
      refine ⟨σ, fun i => ?_⟩
      have hzi : z i = y (σ i) := (congrFun hσ i).symm
      simpa only [hzi] using hU (σ i)
    change IsOpen (symQuot d ⁻¹' _)
    rw [this]; exact isOpen_iUnion fun σ => isOpen_set_pi Set.finite_univ fun _ _ => hUo _
  have hdisj : Disjoint O₁ O₂ := by
    rw [Set.disjoint_left]
    intro _ hq1 hq2
    rcases hq1 with ⟨y₁, hy₁, h₁⟩
    rcases hq2 with ⟨y₂, hy₂, h₂⟩
    apply hne
    obtain ⟨τ, hτeq⟩ := Quotient.exact (s := symPermSetoid X d) (hy₁.trans hy₂.symm)
    have h12 : ∀ i, y₁ (τ i) = y₂ i := congrFun hτeq
    clear hy₁ hy₂ hτeq
    have hcount : ∀ α : Fin S.card,
        (Finset.univ.filter fun i => idxOf (x₁ i) (by simp [S]) = α).card =
          (Finset.univ.filter fun i => idxOf (x₂ i) (by simp [S]) = α).card := fun α => by
      refine Finset.card_bij (fun i _ => τ.symm i)
        (fun i hi => by
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hne'
          exact Set.disjoint_left.mp (hUd _ α hne')
            (by have := h₂ (τ.symm i); rwa [← h12 (τ.symm i), Equiv.apply_symm_apply] at this) (hi.2 ▸ h₁ i))
        (fun _ _ _ _ h => τ.symm.injective h)
        (fun j hj => ⟨τ j, by
          rw [Finset.mem_filter] at hj ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hne'
          exact Set.disjoint_left.mp (hUd _ α hne') (h12 j ▸ h₁ (τ j)) (hj.2 ▸ h₂ j),
          τ.symm_apply_apply j⟩)
    let eα : ∀ α, {i : Fin d // idxOf (x₁ i) (by simp [S]) = α} ≃
        {i : Fin d // idxOf (x₂ i) (by simp [S]) = α} := fun α =>
      Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using hcount α)
    let σ : Equiv.Perm (Fin d) :=
      ((Equiv.sigmaFiberEquiv (fun i => idxOf (x₂ i) (by simp [S]))).symm.trans
        (Equiv.sigmaCongrRight fun α => (eα α).symm)).trans
        (Equiv.sigmaFiberEquiv (fun i => idxOf (x₁ i) (by simp [S])))
    refine Quotient.sound ⟨σ, funext fun i => ?_⟩
    have he : idxOf (x₁ (σ i)) (by simp [S]) = idxOf (x₂ i) (by simp [S]) :=
      ((eα _).symm ⟨i, rfl⟩).2
    exact congrArg Subtype.val (eS.symm.injective he)
  exact ⟨O₁, O₂, hOo x₁ (fun _ => by simp [S]), hOo x₂ (fun _ => by simp [S]),
    ⟨x₁, rfl, fun i => by
      have : a (idxOf (x₁ i) (by simp [S])) = x₁ i :=
        congrArg Subtype.val (eS.apply_symm_apply _)
      simpa [this] using haU (idxOf (x₁ i) (by simp [S]))⟩,
    ⟨x₂, rfl, fun i => by
      have : a (idxOf (x₂ i) (by simp [S])) = x₂ i :=
        congrArg Subtype.val (eS.apply_symm_apply _)
      simpa [this] using haU (idxOf (x₂ i) (by simp [S]))⟩,
    hdisj⟩⟩

private theorem linearEquivAt_symmL_one {X : Type*} [TopologicalSpace X]
    {L : X → Type*} [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)]
    [∀ x, Module ℂ (L x)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] (e : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ L → X))
    [e.IsLinear ℂ] {u : X} (hu : u ∈ e.baseSet) :
    e.linearEquivAt ℂ u hu (e.symmL ℂ u 1) = 1 := by
  rw [e.symmL_apply hu]
  simpa [Trivialization.linearEquivAt_apply, Trivialization.linearMapAt_def_of_mem _ hu] using
    congrArg Prod.snd (e.apply_mk_symm hu (1 : ℂ))

private theorem linearEquivAt_symm_one {X : Type*} [TopologicalSpace X]
    {L : X → Type*} [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)]
    [∀ x, Module ℂ (L x)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] (e : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ L → X))
    [e.IsLinear ℂ] {u : X} (hu : u ∈ e.baseSet) :
    e.linearEquivAt ℂ u hu (e.symm u 1) = 1 := by
  simpa [Trivialization.linearEquivAt_apply, Trivialization.linearMapAt_def_of_mem _ hu] using
    congrArg Prod.snd (e.apply_mk_symm hu (1 : ℂ))

/-! ### Section 4: Symmetric-product descent `Sym^d(L)` via `VectorBundleCore` -/

private noncomputable def boxScalarMap {d : ℕ} :
    PiTensorProduct ℂ (fun _ : Fin d => ℂ) ≃ₗ[ℂ] ℂ :=
  { PiTensorProduct.lift (MultilinearMap.mkPiRing ℂ (Fin d) (1 : ℂ)) with
    invFun := fun c => c • PiTensorProduct.tprod ℂ (fun _ : Fin d => (1 : ℂ))
    left_inv := fun t => by
      refine PiTensorProduct.induction_on' t (fun r f => ?_) fun x y hx hy => by
        change (PiTensorProduct.lift (MultilinearMap.mkPiRing ℂ (Fin d) (1 : ℂ)) (x + y)) •
          PiTensorProduct.tprod ℂ (fun _ : Fin d => (1 : ℂ)) = x + y
        rw [map_add, add_smul]; exact congrArg₂ (· + ·) hx hy
      simp only [PiTensorProduct.tprodCoeff_eq_smul_tprod]
      change (PiTensorProduct.lift (MultilinearMap.mkPiRing ℂ (Fin d) (1 : ℂ))
        (r • PiTensorProduct.tprod ℂ f)) •
        PiTensorProduct.tprod ℂ (fun _ : Fin d => (1 : ℂ)) = r • PiTensorProduct.tprod ℂ f
      rw [map_smul, PiTensorProduct.lift.tprod, MultilinearMap.mkPiRing_apply]
      simp only [smul_eq_mul, mul_one, mul_smul]
      congr 1
      simpa using (MultilinearMap.map_smul_univ (PiTensorProduct.tprod ℂ (s := fun _ : Fin d => ℂ))
        f (fun _ => (1 : ℂ))).symm
    right_inv := fun c => by simp }

private noncomputable def boxTrivEquiv {X : Type*} [TopologicalSpace X] (L : X → Type*)
    [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    {d : ℕ} {x₀ x : Fin d → X}
    (hx : ∀ i, x i ∈ (trivializationAt ℂ L (x₀ i)).baseSet) :
    PiTensorProduct ℂ (fun i : Fin d => L (x i)) ≃ₗ[ℂ] ℂ :=
  ({ PiTensorProduct.map fun i =>
        ((trivializationAt ℂ L (x₀ i)).linearEquivAt ℂ (x i) (hx i)).toLinearMap with
      invFun := PiTensorProduct.map fun i =>
        ((trivializationAt ℂ L (x₀ i)).linearEquivAt ℂ (x i) (hx i)).symm.toLinearMap
      left_inv := fun t => by
        change (PiTensorProduct.map fun i =>
            ((trivializationAt ℂ L (x₀ i)).linearEquivAt ℂ (x i) (hx i)).symm.toLinearMap)
          ((PiTensorProduct.map fun i =>
            ((trivializationAt ℂ L (x₀ i)).linearEquivAt ℂ (x i) (hx i)).toLinearMap) t) = t
        refine PiTensorProduct.induction_on' t (fun r v => ?_) fun a b ha hb => by
          rw [map_add, map_add, ha, hb]
        simp only [PiTensorProduct.tprodCoeff_eq_smul_tprod, map_smul, PiTensorProduct.map_tprod,
          LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      right_inv := fun t => by
        change (PiTensorProduct.map fun i =>
            ((trivializationAt ℂ L (x₀ i)).linearEquivAt ℂ (x i) (hx i)).toLinearMap)
          ((PiTensorProduct.map fun i =>
            ((trivializationAt ℂ L (x₀ i)).linearEquivAt ℂ (x i) (hx i)).symm.toLinearMap) t) = t
        refine PiTensorProduct.induction_on' t (fun r v => ?_) fun a b ha hb => by
          rw [map_add, map_add, ha, hb]
        simp only [PiTensorProduct.tprodCoeff_eq_smul_tprod, map_smul, PiTensorProduct.map_tprod,
          LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] } :
    PiTensorProduct ℂ (fun i => L (x i)) ≃ₗ[ℂ] PiTensorProduct ℂ (fun _ : Fin d => ℂ)).trans
    boxScalarMap

private theorem line_transition_hol {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    (L : M → Type*) [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)]
    [∀ x, Module ℂ (L x)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] [ContMDiffVectorBundle ⊤ ℂ L 𝓘(ℂ, E)] (a b : M) :
    ∃ g : M → ℂ,
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ⊤ g
        ((trivializationAt ℂ L a).baseSet ∩ (trivializationAt ℂ L b).baseSet) ∧
      (∀ u ∈ (trivializationAt ℂ L a).baseSet ∩ (trivializationAt ℂ L b).baseSet, g u ≠ 0) ∧
      (∀ u (hu : u ∈ (trivializationAt ℂ L a).baseSet ∩ (trivializationAt ℂ L b).baseSet)
        (v : L u),
        (trivializationAt ℂ L b).linearEquivAt ℂ u hu.2 v =
          g u * (trivializationAt ℂ L a).linearEquivAt ℂ u hu.1 v) := by
  set ea := trivializationAt ℂ L a
  set eb := trivializationAt ℂ L b
  refine ⟨fun u => Trivialization.coordChangeL ℂ ea eb u 1, ?_, fun u hu h0 => ?_,
    fun u hu v => ?_⟩
  · have hcc := ContMDiffVectorBundle.contMDiffOn_coordChangeL (IB := 𝓘(ℂ, E)) (n := ⊤) ea eb
    exact ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).contMDiff).comp_contMDiffOn hcc
  · have h1 : (Trivialization.coordChangeL ℂ ea eb u) 1 = (eb ⟨u, ea.symm u 1⟩).2 :=
      Trivialization.coordChangeL_apply (R := ℂ) ea eb hu (1 : ℂ)
    change (Trivialization.coordChangeL ℂ ea eb u) 1 = 0 at h0; rw [h0] at h1
    have hne : ea.symm u 1 ≠ 0 := fun h =>
      one_ne_zero (by
        have hc := congrArg (ea.linearEquivAt ℂ u hu.1) h
        rw [map_zero] at hc
        have h1 : ea.linearEquivAt ℂ u hu.1 (ea.symm u 1) = 1 :=
          linearEquivAt_symm_one ea hu.1
        exact h1.symm.trans hc)
    exact hne ((eb.linearEquivAt ℂ u hu.2).map_eq_zero_iff.mp h1.symm)
  · set c := ea.linearEquivAt ℂ u hu.1 v
    have hv : v = c • ea.symm u 1 := by
      apply (ea.linearEquivAt ℂ u hu.1).injective
      have h1a : ea.linearEquivAt ℂ u hu.1 (ea.symm u 1) = 1 :=
        (linearEquivAt_symm_one ea hu.1)
      simp [map_smul, h1a, c]
    have h1 := Trivialization.coordChangeL_apply (R := ℂ) ea eb hu (1 : ℂ)
    rw [hv, map_smul, smul_eq_mul, mul_comm]
    exact congrArg (· * c) h1.symm

private theorem exists_local_line_frame {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] (L : X → Type*) [∀ x, TopologicalSpace (L x)]
    [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] (d : ℕ) (p : SymProd X d) :
    ∃ (Up : Set X) (τ : ∀ u : X, L u),
      IsOpen Up ∧ (∀ x, symQuot d x = p → ∀ i, x i ∈ Up) ∧
      (∀ u ∈ Up, ∃ a : X, ∃ V : Set X, IsOpen V ∧ u ∈ V ∧ V ⊆ Up ∩ (trivializationAt ℂ L a).baseSet ∧
        ∀ y ∈ V, τ y = (trivializationAt ℂ L a).symmL ℂ y 1) := by
  classical
  let x₀ : Fin d → X := Quotient.out p
  let S : Finset X := Finset.univ.image x₀
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let a : Fin S.card → X := fun α => (eS α).1
  have hsep : ∀ α β : Fin S.card, α ≠ β → ∃ A B : Set X,
      IsOpen A ∧ IsOpen B ∧ a α ∈ A ∧ a β ∈ B ∧ Disjoint A B :=
    fun α β h => t2_separation fun e => h (eS.injective (Subtype.ext e))
  choose A B hAo hBo haA haB hAB using hsep
  let U : Fin S.card → Set X := fun α =>
    (trivializationAt ℂ L (a α)).baseSet ∩
      (⋂ β : {β : Fin S.card // β ≠ α}, A α β.1 β.2.symm) ∩
      (⋂ β : {β : Fin S.card // β ≠ α}, B β.1 α β.2)
  have hUo : ∀ α, IsOpen (U α) := fun α =>
    (((trivializationAt ℂ L (a α)).open_baseSet).inter
      (isOpen_iInter_of_finite fun β : {β // β ≠ α} => hAo α β.1 β.2.symm)).inter
      (isOpen_iInter_of_finite fun β : {β // β ≠ α} => hBo β.1 α β.2)
  have haU : ∀ α, a α ∈ U α := fun α =>
    ⟨⟨mem_baseSet_trivializationAt ℂ L (a α),
      mem_iInter.mpr fun β => haA α β.1 β.2.symm⟩,
      mem_iInter.mpr fun β => haB β.1 α β.2⟩
  have hUd : ∀ α β, α ≠ β → Disjoint (U α) (U β) := fun α β h =>
    Set.disjoint_left.mpr fun u h1 h2 => Set.disjoint_left.mp (hAB α β h)
      (mem_iInter.mp h1.1.2 ⟨β, h.symm⟩) (mem_iInter.mp h2.2 ⟨α, h⟩)
  let τ : ∀ u : X, L u := fun u =>
    if h : ∃ α, u ∈ U α then
      (trivializationAt ℂ L (a (Classical.choose h))).symmL ℂ u 1
    else 0
  have hτ : ∀ α, ∀ y ∈ U α, τ y = (trivializationAt ℂ L (a α)).symmL ℂ y 1 := fun α y hy => by
    have hex : ∃ β, y ∈ U β := ⟨α, hy⟩
    have hα : Classical.choose hex = α := by
      by_contra hne
      exact Set.disjoint_left.mp (hUd _ α hne) (Classical.choose_spec hex) hy
    simp only [τ, dif_pos hex, hα]
  refine ⟨⋃ α, U α, τ, isOpen_iUnion hUo, fun x hx i => ?_, fun u hu => ?_⟩
  · obtain ⟨σ, hσ⟩ := Quotient.exact (s := symPermSetoid X d) (hx.trans (Quotient.out_eq p).symm)
    have hxi : x i = x₀ (σ.symm i) := by simpa using congrFun hσ (σ.symm i)
    rw [hxi]
    let α := eS.symm ⟨x₀ (σ.symm i), Finset.mem_image_of_mem x₀ (Finset.mem_univ _)⟩
    have : a α = x₀ (σ.symm i) := congrArg Subtype.val (eS.apply_symm_apply _)
    exact mem_iUnion.mpr ⟨α, this ▸ haU α⟩
  · obtain ⟨α, hα⟩ := mem_iUnion.mp hu
    exact ⟨a α, U α, hUo α, hα, fun y hy => ⟨mem_iUnion.mpr ⟨α, hy⟩, hy.1.1⟩, hτ α⟩

private noncomputable def scalarLineBundleCore {M : Type*} [TopologicalSpace M]
    (base : M → Set M) (hbase_o : ∀ p, IsOpen (base p)) (hmem : ∀ p, p ∈ base p)
    (cc : M → M → M → ℂ) (hself : ∀ p r, r ∈ base p → cc p p r = 1)
    (hcont : ∀ p q, ContinuousOn (cc p q) (base p ∩ base q))
    (hcomp : ∀ p q s r, r ∈ base p ∩ base q ∩ base s → cc q s r * cc p q r = cc p s r) :
    VectorBundleCore ℂ M ℂ M where
  baseSet := base
  isOpen_baseSet := hbase_o
  indexAt := id
  mem_baseSet_at := hmem
  coordChange p q r := cc p q r • ContinuousLinearMap.id ℂ ℂ
  coordChange_self p r hr v := by simp [hself p r hr]
  continuousOn_coordChange p q := (hcont p q).smul continuousOn_const
  coordChange_comp p q s r hr v := by simp [smul_eq_mul, ← mul_assoc, hcomp p q s r hr]

private noncomputable def boxFrameEquiv {X : Type*} [TopologicalSpace X] (L : X → Type*)
    [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    {d : ℕ} (x : Fin d → X) (v : ∀ i : Fin d, L (x i))
    (hv : ∀ i, ∃ (a : X) (ha : x i ∈ (trivializationAt ℂ L a).baseSet),
      (trivializationAt ℂ L a).linearEquivAt ℂ (x i) ha (v i) = 1) :
    ℂ ≃ₗ[ℂ] PiTensorProduct ℂ (fun i : Fin d => L (x i)) :=
  let aOf : Fin d → X := fun i => Classical.choose (hv i)
  have haOf : ∀ i, x i ∈ (trivializationAt ℂ L (aOf i)).baseSet :=
    fun i => Classical.choose (Classical.choose_spec (hv i))
  have h1Of : ∀ i, (trivializationAt ℂ L (aOf i)).linearEquivAt ℂ (x i) (haOf i) (v i) = 1 :=
    fun i => Classical.choose_spec (Classical.choose_spec (hv i))
  { toFun := fun c : ℂ => c • PiTensorProduct.tprod ℂ v
    map_add' := fun c₁ c₂ : ℂ => add_smul c₁ c₂ _
    map_smul' := fun r (c : ℂ) => by
      change (r * c) • _ = r • c • _; exact mul_smul r c _
    invFun := fun t => (boxScalarMap (PiTensorProduct.map
      (fun i => ((trivializationAt ℂ L (aOf i)).linearEquivAt ℂ (x i) (haOf i)).toLinearMap) t) : ℂ)
    left_inv := fun c : ℂ => by
      change boxScalarMap (PiTensorProduct.map _ (c • PiTensorProduct.tprod ℂ _)) = c
      rw [map_smul, PiTensorProduct.map_tprod, map_smul]
      simp [boxScalarMap, h1Of]
    right_inv := fun t => by
      refine PiTensorProduct.induction_on' t (fun r f => ?_) fun u w hu hw => by
        dsimp only at hu hw ⊢; rw [map_add, map_add, add_smul, hu, hw]
      simp only [PiTensorProduct.tprodCoeff_eq_smul_tprod, map_smul, PiTensorProduct.map_tprod,
        boxScalarMap, LinearEquiv.coe_mk, PiTensorProduct.lift.tprod,
        MultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one, mul_smul]
      congr 1
      have hf : ∀ i, f i =
          ((trivializationAt ℂ L (aOf i)).linearEquivAt ℂ (x i) (haOf i) (f i)) • v i := fun i =>
        ((trivializationAt ℂ L (aOf i)).linearEquivAt ℂ (x i) (haOf i)).injective
          (by simp [map_smul, h1Of i])
      conv_rhs => rw [show f = fun i =>
        ((trivializationAt ℂ L (aOf i)).linearEquivAt ℂ (x i) (haOf i) (f i)) • v i from
        funext hf]
      rw [MultilinearMap.map_smul_univ]; rfl }

private theorem boxFrame_equivariant {X : Type*} {L : X → Type*}
    [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)] {d : ℕ}
    (τ : SymProd X d → ∀ u : X, L u) (x : Fin d → X) (σ : Equiv.Perm (Fin d))
    (h : symQuot d x = symQuot d (x ∘ σ)) (v : ℂ) :
    (Eq.rec (motive := fun (_ : SymProd X d) _ => ℂ) v h) •
        PiTensorProduct.tprod ℂ (fun i => τ (symQuot d (x ∘ σ)) (x (σ i))) =
      PiTensorProduct.reindex ℂ (fun i => L (x i)) σ.symm
        (v • PiTensorProduct.tprod ℂ (fun i => τ (symQuot d x) (x i))) := by
  have h1 : ∀ (q : SymProd X d) (hq : symQuot d x = q),
      Eq.rec (motive := fun (_ : SymProd X d) _ => ℂ) v hq = v := by
    rintro _ rfl; rfl
  rw [h1 _ h, ← h, map_smul, PiTensorProduct.reindex_tprod]
  exact congrArg (v • ·) (congrArg (PiTensorProduct.tprod ℂ) (funext fun _ => rfl))

private theorem exists_symLineBundle {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ⊤ X]
    (L : X → Type) [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)]
    [∀ x, Module ℂ (L x)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] [ContMDiffVectorBundle ⊤ ℂ L 𝓘(ℂ, ℂ)] (d : ℕ)
    [ChartedSpace (Fin d → ℂ) (SymProd X d)] (hSym : IsSymComplexManifold X d) :
    ∃ (SL : SymProd X d → Type) (hTF : ∀ p, TopologicalSpace (SL p))
      (hAG : ∀ p, AddCommGroup (SL p)) (hM : ∀ p, Module ℂ (SL p))
      (hTS : TopologicalSpace (TotalSpace ℂ SL)),
      letI := hTF; letI := hAG; letI := hM; letI := hTS
      ∃ (hFB : FiberBundle ℂ SL),
        letI := hFB
        ∃ (hVB : VectorBundle ℂ ℂ SL),
          letI := hVB
          IsSymLineBundle L d SL := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) ⊤ (SymProd X d) := hSym.1
  choose Up τ hUpo hpUp hτloc using exists_local_line_frame L d
  -- Ratio `lam p q u : ℂ` with `τ p u = lam p q u • τ q u` for `u ∈ Up p ∩ Up q`
  have hlam : ∀ (p q : SymProd X d), ∃ lam : X → ℂ,
      (∀ u ∈ Up p ∩ Up q, τ p u = lam u • τ q u ∧ lam u ≠ 0) ∧
      (∀ u ∈ Up p ∩ Up q, ContDiffAt ℂ ⊤ (lam ∘ (chartAt ℂ u).symm) (chartAt ℂ u u)) := by
    intro p q
    classical
    let lam : X → ℂ := fun u =>
      if h : u ∈ Up p ∩ Up q then
        let aq := Classical.choose (hτloc q u h.2)
        (trivializationAt ℂ L aq).linearEquivAt ℂ u
          ((Classical.choose_spec (Classical.choose_spec (hτloc q u h.2))).2.2.1
            (Classical.choose_spec (Classical.choose_spec (hτloc q u h.2))).2.1).2 (τ p u)
      else 1
    have hrel : ∀ u ∈ Up p ∩ Up q, τ p u = lam u • τ q u ∧ lam u ≠ 0 := fun u hu => by
      let aq := Classical.choose (hτloc q u hu.2)
      let Vq := Classical.choose (Classical.choose_spec (hτloc q u hu.2))
      have hVq := Classical.choose_spec (Classical.choose_spec (hτloc q u hu.2))
      have huaq : u ∈ (trivializationAt ℂ L aq).baseSet := (hVq.2.2.1 hVq.2.1).2
      have hτqu : τ q u = (trivializationAt ℂ L aq).symmL ℂ u 1 := hVq.2.2.2 u hVq.2.1
      have hlu : lam u = (trivializationAt ℂ L aq).linearEquivAt ℂ u huaq (τ p u) := dif_pos hu
      have heq : τ p u = lam u • τ q u := by
        apply ((trivializationAt ℂ L aq).linearEquivAt ℂ u huaq).injective
        rw [hlu, hτqu, map_smul, linearEquivAt_symmL_one _ huaq, smul_eq_mul, mul_one]
      refine ⟨heq, fun h0 => ?_⟩
      rw [h0, zero_smul] at heq
      obtain ⟨ap, Vp, _, huVp, hVps, hτp⟩ := hτloc p u hu.1
      have hτpu := hτp u huVp
      rw [heq] at hτpu
      have hc := congrArg ((trivializationAt ℂ L ap).linearEquivAt ℂ u (hVps huVp).2) hτpu.symm
      rw [map_zero, linearEquivAt_symmL_one _ (hVps huVp).2] at hc
      exact one_ne_zero hc
    refine ⟨lam, hrel, fun u hu => ?_⟩
    obtain ⟨ap, Vp, hVpo, huVp, hVps, hτp⟩ := hτloc p u hu.1
    obtain ⟨aq, Vq, hVqo, huVq, hVqs, hτq⟩ := hτloc q u hu.2
    obtain ⟨g, hghol, _, hgeq⟩ := line_transition_hol (E := ℂ) L ap aq
    have hev : lam =ᶠ[𝓝 u] g := by
      filter_upwards [(hVpo.inter hVqo).mem_nhds ⟨huVp, huVq⟩] with y ⟨hyVp, hyVq⟩
      have hy : y ∈ Up p ∩ Up q := ⟨(hVps hyVp).1, (hVqs hyVq).1⟩
      have h1 := (hrel y hy).1
      rw [hτp y hyVp, hτq y hyVq] at h1
      have h2 := congrArg ((trivializationAt ℂ L aq).linearEquivAt ℂ y (hVqs hyVq).2) h1
      have h3 := hgeq y ⟨(hVps hyVp).2, (hVqs hyVq).2⟩
        ((trivializationAt ℂ L ap).symmL ℂ y 1)
      simp only [map_smul, smul_eq_mul] at h2
      have hq1 : (trivializationAt ℂ L aq).linearEquivAt ℂ y (hVqs hyVq).2
          ((trivializationAt ℂ L aq).symmL ℂ y 1) = 1 :=
        linearEquivAt_symmL_one _ (hVqs hyVq).2
      have hp1 : (trivializationAt ℂ L ap).linearEquivAt ℂ y (hVps hyVp).2
          ((trivializationAt ℂ L ap).symmL ℂ y 1) = 1 :=
        linearEquivAt_symmL_one _ (hVps hyVp).2
      rw [hq1, mul_one] at h2; rw [hp1, mul_one] at h3
      exact h2.symm.trans h3
    have hgm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤ g u :=
      hghol.contMDiffAt (((trivializationAt ℂ L ap).open_baseSet.inter
        (trivializationAt ℂ L aq).open_baseSet).mem_nhds ⟨(hVps huVp).2, (hVqs huVq).2⟩)
    have hlm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤ lam u := hgm.congr_of_eventuallyEq hev
    have hsy : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤ (chartAt ℂ u).symm (chartAt ℂ u u) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ))).contMDiffAt
        ((chartAt ℂ u).open_target.mem_nhds ((chartAt ℂ u).map_source (mem_chart_source ℂ u)))
    have hpt : (chartAt ℂ u).symm (chartAt ℂ u u) = u :=
      (chartAt ℂ u).left_inv (mem_chart_source ℂ u)
    have hlm' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤ lam ((chartAt ℂ u).symm (chartAt ℂ u u)) :=
      hpt.symm ▸ hlm
    exact contMDiffAt_iff_contDiffAt.mp (hlm'.comp (chartAt ℂ u u) hsy)
  choose lam hlam_rel hlam_hol using hlam
  let base : SymProd X d → Set (SymProd X d) := fun p =>
    {r | ∀ x, symQuot d x = r → ∀ i, x i ∈ Up p}
  have hbase_o : ∀ p, IsOpen (base p) := fun p => symOpen_isOpen d (hUpo p)
  let ccScalar : SymProd X d → SymProd X d → SymProd X d → ℂ := fun p q =>
    Quotient.lift (s := symPermSetoid X d) (fun x => ∏ i : Fin d, lam p q (x i)) fun x _ ⟨σ, h⟩ => by
      rw [← h]; exact (Equiv.prod_comp σ fun i => lam p q (x i)).symm
  have hcc_hol : ∀ p q, ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ⊤ (ccScalar p q)
      (base p ∩ base q) := fun p q => by
    refine (hSym.2 _ ((hbase_o p).inter (hbase_o q)) _).mpr fun x ⟨hxp, hxq⟩ => ?_
    change ContDiffAt ℂ ⊤
      (fun w : Fin d → ℂ => ∏ i : Fin d, lam p q ((chartAt ℂ (x i)).symm (w i)))
      (fun i => chartAt ℂ (x i) (x i))
    exact contDiffAt_finset_prod Finset.univ fun i _ =>
      ContDiffAt.comp (g := lam p q ∘ (chartAt ℂ (x i)).symm) _
        (hlam_hol p q (x i) ⟨hxp x rfl i, hxq x rfl i⟩) (contDiff_apply ℂ ℂ i).contDiffAt
  have hcc_self : ∀ p r, r ∈ base p → ccScalar p p r = 1 := fun p r hr => by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep r
    change (∏ i : Fin d, lam p p (x i)) = 1
    refine Finset.prod_eq_one fun i _ => ?_
    have hui := hr x rfl i
    have h1 := (hlam_rel p p (x i) ⟨hui, hui⟩).1
    have hne : τ p (x i) ≠ 0 := fun h0 => by
      rw [h0, smul_zero] at h1
      obtain ⟨ap, Vp, _, huVp, hVps, hτp⟩ := hτloc p (x i) hui
      have hc := congrArg ((trivializationAt ℂ L ap).linearEquivAt ℂ (x i) (hVps huVp).2)
        ((hτp (x i) huVp).symm.trans h0)
      rw [map_zero, linearEquivAt_symmL_one _ (hVps huVp).2] at hc
      exact one_ne_zero hc
    exact smul_left_injective ℂ hne (by simpa using h1.symm)
  have hcc_comp : ∀ p q s r, r ∈ base p ∩ base q ∩ base s →
      ccScalar q s r * ccScalar p q r = ccScalar p s r := fun p q s r ⟨⟨hp, hq⟩, hs⟩ => by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep r
    change (∏ i, lam q s (x i)) * (∏ i, lam p q (x i)) = ∏ i, lam p s (x i)
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hip := hp x rfl i; have hiq := hq x rfl i; have his := hs x rfl i
    have h1 : τ p (x i) = (lam p q (x i) * lam q s (x i)) • τ s (x i) := by
      rw [(hlam_rel p q (x i) ⟨hip, hiq⟩).1, (hlam_rel q s (x i) ⟨hiq, his⟩).1, smul_smul]
    have h2 := (hlam_rel p s (x i) ⟨hip, his⟩).1
    have hne : τ s (x i) ≠ 0 := fun h0 => by
      obtain ⟨as, Vs, _, huVs, hVss, hτs⟩ := hτloc s (x i) his
      have hc := congrArg ((trivializationAt ℂ L as).linearEquivAt ℂ (x i) (hVss huVs).2)
        ((hτs (x i) huVs).symm.trans h0)
      rw [map_zero, linearEquivAt_symmL_one _ (hVss huVs).2] at hc
      exact one_ne_zero hc
    rw [mul_comm]; exact smul_left_injective ℂ hne (h1.symm.trans h2)
  let Z : VectorBundleCore ℂ (SymProd X d) ℂ (SymProd X d) :=
    scalarLineBundleCore base hbase_o hpUp ccScalar hcc_self
      (fun p q => (hcc_hol p q).continuousOn) hcc_comp
  have : Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ⊤ := ⟨fun p q =>
    (hcc_hol p q).smul contMDiffOn_const⟩
  have : ContMDiffVectorBundle ⊤ ℂ Z.Fiber 𝓘(ℂ, Fin d → ℂ) := Z.instContMDiffVectorBundle
  have hτ1 : ∀ (x : Fin d → X) (i : Fin d),
      ∃ (a : X) (ha : x i ∈ (trivializationAt ℂ L a).baseSet),
        (trivializationAt ℂ L a).linearEquivAt ℂ (x i) ha (τ (symQuot d x) (x i)) = 1 :=
    fun x i => by
      obtain ⟨a, V, _, huV, hVs, hτa⟩ := hτloc (symQuot d x) (x i) (hpUp (symQuot d x) x rfl i)
      exact ⟨a, (hVs huV).2, by rw [hτa (x i) huV]; exact linearEquivAt_symmL_one _ _⟩
  let φ : ∀ x : Fin d → X, Z.Fiber (symQuot d x) ≃ₗ[ℂ]
      PiTensorProduct ℂ (fun i : Fin d => L (x i)) :=
    fun x => boxFrameEquiv L x (fun i => τ (symQuot d x) (x i)) (hτ1 x)
  refine ⟨Z.Fiber, inferInstance, inferInstance, inferInstance, Z.toTopologicalSpace,
    Z.fiberBundle, Z.vectorBundle, inferInstance, φ, ?_, ?_⟩
  · intro x σ v
    exact boxFrame_equivariant τ x σ
      (@Quotient.sound _ (symPermSetoid X d) x (x ∘ σ) ⟨σ, rfl⟩) v
  · -- Local holomorphic section characterization!
    intro U hUo s
    -- In chart `Z.localTriv p₀` on `U ∩ base p₀`, `(Z.localTriv p₀ ⟨r, s r⟩).2 = ccScalar r p₀ r * s r`
    have htriv_sec : ∀ (p₀ r : SymProd X d), r ∈ base p₀ →
        (Z.localTriv p₀ ⟨r, s r⟩).2 = ccScalar r p₀ r * (show ℂ from s r) := fun p₀ r hr => by
      change Z.coordChange (Z.indexAt r) p₀ r (s r) = _
      exact smul_eq_mul (ccScalar r p₀ r) (show ℂ from s r)
    have hbox_eq : ∀ (p₀ : SymProd X d) (x₀ : Fin d → X), symQuot d x₀ ∈ base p₀ →
        ∀ x : Fin d → X, symQuot d x ∈ base p₀ →
          boxTensorCoord L x₀ (fun y => φ y (s (symQuot d y))) x =
            (ccScalar (symQuot d x) p₀ (symQuot d x) * (show ℂ from s (symQuot d x))) *
              ∏ i : Fin d, ((trivializationAt ℂ L (x₀ i)).continuousLinearMapAt ℂ (x i))
                (τ p₀ (x i)) := by
      intro p₀ x₀ _ x hx
      set r := symQuot d x
      let sr : ℂ := s r
      have hφx : φ x (s r) = sr • PiTensorProduct.tprod ℂ (fun i => τ r (x i)) := rfl
      unfold boxTensorCoord
      change (PiTensorProduct.lift (MultilinearMap.mkPiRing ℂ (Fin d) (1 : ℂ)))
        ((PiTensorProduct.map fun i =>
          ((trivializationAt ℂ L (x₀ i)).continuousLinearMapAt ℂ (x i)).toLinearMap)
          (φ x (s r))) = _
      rw [hφx, map_smul, PiTensorProduct.map_tprod, map_smul, PiTensorProduct.lift.tprod,
        MultilinearMap.mkPiRing_apply]
      have hsr : sr • ((∏ i : Fin d,
          ((trivializationAt ℂ L (x₀ i)).continuousLinearMapAt ℂ (x i)) (τ r (x i))) • (1 : ℂ)) =
          sr * ∏ i : Fin d,
            ((trivializationAt ℂ L (x₀ i)).continuousLinearMapAt ℂ (x i)) (τ r (x i)) := by
        simp only [smul_eq_mul, mul_one]
      change sr • ((∏ i : Fin d,
          ((trivializationAt ℂ L (x₀ i)).continuousLinearMapAt ℂ (x i)) (τ r (x i))) • (1 : ℂ)) = _
      rw [hsr]
      have hfac : ∀ i, ((trivializationAt ℂ L (x₀ i)).continuousLinearMapAt ℂ (x i)) (τ r (x i)) =
          lam r p₀ (x i) *
            ((trivializationAt ℂ L (x₀ i)).continuousLinearMapAt ℂ (x i)) (τ p₀ (x i)) := fun i => by
        rw [(hlam_rel r p₀ (x i) ⟨hpUp r x rfl i, hx x rfl i⟩).1, map_smul, smul_eq_mul]
      simp_rw [hfac, Finset.prod_mul_distrib]
      change sr * (ccScalar r p₀ r * _) = (ccScalar r p₀ r * sr) * _; ring
    have hframe_hol : ∀ (p₀ : SymProd X d) (x₀ : Fin d → X), symQuot d x₀ ∈ base p₀ →
        (∏ i : Fin d, ((trivializationAt ℂ L (x₀ i)).continuousLinearMapAt ℂ (x₀ i))
          (τ p₀ (x₀ i)) ≠ 0) ∧
        ContDiffAt ℂ ⊤
          (fun w : Fin d → ℂ => ∏ i : Fin d,
            ((trivializationAt ℂ L (x₀ i)).continuousLinearMapAt ℂ
              ((chartAt ℂ (x₀ i)).symm (w i))) (τ p₀ ((chartAt ℂ (x₀ i)).symm (w i))))
          (fun i => chartAt ℂ (x₀ i) (x₀ i)) := by
      intro p₀ x₀ hx₀
      refine ⟨Finset.prod_ne_zero_iff.mpr fun i _ => ?_, contDiffAt_finset_prod Finset.univ fun i _ => ?_⟩
      · obtain ⟨a, V, _, huV, hVs, hτa⟩ := hτloc p₀ (x₀ i) (hx₀ x₀ rfl i)
        obtain ⟨g, _, hgne, hgeq⟩ := line_transition_hol (E := ℂ) L a (x₀ i)
        have hmem : x₀ i ∈ (trivializationAt ℂ L a).baseSet ∩
            (trivializationAt ℂ L (x₀ i)).baseSet :=
          ⟨(hVs huV).2, mem_baseSet_trivializationAt ℂ L (x₀ i)⟩
        rw [Trivialization.continuousLinearMapAt_apply,
          (trivializationAt ℂ L (x₀ i)).coe_linearMapAt_of_mem hmem.2]
        change (trivializationAt ℂ L (x₀ i)).linearEquivAt ℂ (x₀ i) hmem.2 (τ p₀ (x₀ i)) ≠ 0
        rw [hgeq (x₀ i) hmem, hτa (x₀ i) huV, linearEquivAt_symmL_one _ hmem.1, mul_one]
        exact hgne (x₀ i) hmem
      · obtain ⟨a, V, hVo, huV, hVs, hτa⟩ := hτloc p₀ (x₀ i) (hx₀ x₀ rfl i)
        obtain ⟨g, hghol, _, hgeq⟩ := line_transition_hol (E := ℂ) L a (x₀ i)
        have h1d : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤
            (fun y => ((trivializationAt ℂ L (x₀ i)).continuousLinearMapAt ℂ y) (τ p₀ y))
            (x₀ i) := by
          have hmem : x₀ i ∈ (trivializationAt ℂ L a).baseSet ∩
              (trivializationAt ℂ L (x₀ i)).baseSet :=
            ⟨(hVs huV).2, mem_baseSet_trivializationAt ℂ L (x₀ i)⟩
          refine (hghol.contMDiffAt (((trivializationAt ℂ L a).open_baseSet.inter
            (trivializationAt ℂ L (x₀ i)).open_baseSet).mem_nhds hmem)).congr_of_eventuallyEq ?_
          filter_upwards [(hVo.inter (trivializationAt ℂ L (x₀ i)).open_baseSet).mem_nhds
            ⟨huV, hmem.2⟩] with y ⟨hyV, hyb⟩
          have hmy : y ∈ (trivializationAt ℂ L a).baseSet ∩
              (trivializationAt ℂ L (x₀ i)).baseSet := ⟨(hVs hyV).2, hyb⟩
          rw [Trivialization.continuousLinearMapAt_apply,
            (trivializationAt ℂ L (x₀ i)).coe_linearMapAt_of_mem hyb]
          change ((trivializationAt ℂ L (x₀ i)).linearEquivAt ℂ y hyb (τ p₀ y)) = g y
          rw [hgeq y hmy, hτa y hyV, linearEquivAt_symmL_one _ hmy.1, mul_one]
        have hsy : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤ (chartAt ℂ (x₀ i)).symm
            (chartAt ℂ (x₀ i) (x₀ i)) := (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ))).contMDiffAt
          ((chartAt ℂ (x₀ i)).open_target.mem_nhds
            ((chartAt ℂ (x₀ i)).map_source (mem_chart_source ℂ (x₀ i))))
        have hpt : (chartAt ℂ (x₀ i)).symm (chartAt ℂ (x₀ i) (x₀ i)) = x₀ i :=
          (chartAt ℂ (x₀ i)).left_inv (mem_chart_source ℂ (x₀ i))
        have h1d' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤
            (fun y => ((trivializationAt ℂ L (x₀ i)).continuousLinearMapAt ℂ y) (τ p₀ y))
            ((chartAt ℂ (x₀ i)).symm (chartAt ℂ (x₀ i) (x₀ i))) := hpt.symm ▸ h1d
        have h1cd : ContDiffAt ℂ ⊤
            ((fun y => ((trivializationAt ℂ L (x₀ i)).continuousLinearMapAt ℂ y) (τ p₀ y)) ∘
              (chartAt ℂ (x₀ i)).symm)
            (chartAt ℂ (x₀ i) (x₀ i)) :=
          contMDiffAt_iff_contDiffAt.mp (h1d'.comp _ hsy)
        exact h1cd.comp (fun j => chartAt ℂ (x₀ j) (x₀ j)) (contDiff_apply ℂ ℂ i).contDiffAt
    constructor
    · intro hsec x₀ hx₀ _ hx₀'
      rcases hx₀'
      set p₀ := symQuot d x₀
      have hp₀b : p₀ ∈ base p₀ := hpUp p₀
      have hcoord_on : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ⊤
          (fun r => (Z.localTriv p₀ ⟨r, s r⟩).2) (U ∩ base p₀) := by
        intro r hr
        have hsr : ContMDiffWithinAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ⊤
            (fun q => (Z.localTriv r ⟨q, s q⟩).2) (U ∩ base p₀) r :=
          (contMDiffWithinAt_section (s := s)).mp ((hsec.mono inter_subset_left) r hr)
        have hmul := ((hcc_hol r p₀).mono (show U ∩ base p₀ ∩ base r ⊆ base r ∩ base p₀ from
          fun _ h => ⟨h.2, h.1.2⟩) r ⟨hr, hpUp r⟩).mul
          (hsr.mono inter_subset_left)
        have heq : ∀ q ∈ U ∩ base p₀ ∩ base r,
            ccScalar r p₀ q * (Z.localTriv r ⟨q, s q⟩).2 = (Z.localTriv p₀ ⟨q, s q⟩).2 := by
          intro q ⟨⟨_, hqp⟩, hqr⟩
          rw [htriv_sec r q hqr, htriv_sec p₀ q hqp, ← mul_assoc,
            hcc_comp q r p₀ q ⟨⟨hpUp q, hqr⟩, hqp⟩]
        exact (hmul.congr (fun q hq => (heq q hq).symm) (heq r ⟨hr, hpUp r⟩).symm).mono_of_mem_nhdsWithin
          (inter_mem_nhdsWithin _ ((hbase_o r).mem_nhds (hpUp r)))
      have hph := (hSym.2 _ (hUo.inter (hbase_o p₀)) _).mp hcoord_on x₀ ⟨hx₀, hp₀b⟩
      have hmul := hph.mul (hframe_hol p₀ x₀ hp₀b).2
      refine hmul.congr_of_eventuallyEq ?_
      have hnh : (Set.univ.pi fun i : Fin d =>
          (chartAt ℂ (x₀ i)).symm ⁻¹' Up p₀ ∩ (chartAt ℂ (x₀ i)).target) ∈
          𝓝 (fun i => chartAt ℂ (x₀ i) (x₀ i)) :=
        (isOpen_set_pi Set.finite_univ fun i _ =>
          Set.inter_comm _ _ ▸ (chartAt ℂ (x₀ i)).continuousOn_invFun.isOpen_inter_preimage
            (chartAt ℂ (x₀ i)).open_target (hUpo p₀)).mem_nhds fun i _ =>
          ⟨by simp only [mem_preimage, (chartAt ℂ (x₀ i)).left_inv (mem_chart_source ℂ _)]
              exact hp₀b x₀ rfl i, (chartAt ℂ (x₀ i)).map_source (mem_chart_source ℂ _)⟩
      filter_upwards [hnh] with w hw
      set y : Fin d → X := fun i => (chartAt ℂ (x₀ i)).symm (w i)
      have hyb : symQuot d y ∈ base p₀ := fun y' hy' i => by
        obtain ⟨σ, hσ⟩ := Quotient.exact (s := symPermSetoid X d) hy'
        have hyi : y' i = y (σ.symm i) := by simpa using congrFun hσ (σ.symm i)
        rw [hyi]; exact (hw (σ.symm i) trivial).1
      exact (hbox_eq p₀ x₀ hp₀b y hyb).trans (by rw [← htriv_sec p₀ _ hyb]; rfl)
    · intro hbox p₀ hp₀
      have hW : IsOpen (U ∩ base p₀) := hUo.inter (hbase_o p₀)
      have hcoord : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ⊤
          (fun r => (Z.localTriv p₀ ⟨r, s r⟩).2) (U ∩ base p₀) := by
        refine (hSym.2 _ hW _).mpr fun x₀ ⟨hx₀U, hx₀b⟩ => ?_
        have hb := hbox x₀ hx₀U x₀ rfl
        obtain ⟨hfne, hfhol⟩ := hframe_hol p₀ x₀ hx₀b
        have hquot : ContDiffAt ℂ ⊤
            (fun w : Fin d → ℂ =>
              boxTensorCoord L x₀ (fun y => φ y (s (symQuot d y)))
                (fun i => (chartAt ℂ (x₀ i)).symm (w i)) *
              (∏ i : Fin d, ((trivializationAt ℂ L (x₀ i)).continuousLinearMapAt ℂ
                ((chartAt ℂ (x₀ i)).symm (w i)))
                (τ p₀ ((chartAt ℂ (x₀ i)).symm (w i))))⁻¹)
            (fun i => chartAt ℂ (x₀ i) (x₀ i)) :=
          hb.mul (hfhol.inv (by
            have hpr : (∏ i : Fin d, ((trivializationAt ℂ L (x₀ i)).continuousLinearMapAt ℂ
                ((chartAt ℂ (x₀ i)).symm (chartAt ℂ (x₀ i) (x₀ i))))
                (τ p₀ ((chartAt ℂ (x₀ i)).symm (chartAt ℂ (x₀ i) (x₀ i))))) =
              ∏ i : Fin d, ((trivializationAt ℂ L (x₀ i)).continuousLinearMapAt ℂ (x₀ i))
                (τ p₀ (x₀ i)) := Finset.prod_congr rfl fun i _ => by
              rw [(chartAt ℂ (x₀ i)).left_inv (mem_chart_source ℂ _)]
            exact hpr.symm ▸ hfne))
        refine hquot.congr_of_eventuallyEq ?_
        have hnh1 : (Set.univ.pi fun i : Fin d =>
            (chartAt ℂ (x₀ i)).symm ⁻¹' Up p₀ ∩ (chartAt ℂ (x₀ i)).target) ∈
            𝓝 (fun i => chartAt ℂ (x₀ i) (x₀ i)) :=
          (isOpen_set_pi Set.finite_univ fun i _ =>
            Set.inter_comm _ _ ▸ (chartAt ℂ (x₀ i)).continuousOn_invFun.isOpen_inter_preimage
              (chartAt ℂ (x₀ i)).open_target (hUpo p₀)).mem_nhds fun i _ =>
            ⟨by
              change (chartAt ℂ (x₀ i)).symm _ ∈ Up p₀
              rw [(chartAt ℂ (x₀ i)).left_inv (mem_chart_source ℂ _)]
              exact hx₀b x₀ rfl i,
            (chartAt ℂ (x₀ i)).map_source (mem_chart_source ℂ _)⟩
        have hnh2 := hfhol.continuousAt.eventually_ne (by
          have hpr : (∏ i : Fin d, ((trivializationAt ℂ L (x₀ i)).continuousLinearMapAt ℂ
              ((chartAt ℂ (x₀ i)).symm (chartAt ℂ (x₀ i) (x₀ i))))
              (τ p₀ ((chartAt ℂ (x₀ i)).symm (chartAt ℂ (x₀ i) (x₀ i))))) =
            ∏ i : Fin d, ((trivializationAt ℂ L (x₀ i)).continuousLinearMapAt ℂ (x₀ i))
              (τ p₀ (x₀ i)) := Finset.prod_congr rfl fun i _ => by
            rw [(chartAt ℂ (x₀ i)).left_inv (mem_chart_source ℂ _)]
          exact hpr.symm ▸ hfne)
        filter_upwards [Filter.inter_mem hnh1 hnh2] with w ⟨hw, hwne⟩
        set y : Fin d → X := fun i => (chartAt ℂ (x₀ i)).symm (w i)
        have hyb : symQuot d y ∈ base p₀ := fun y' hy' i => by
          obtain ⟨σ, hσ⟩ := Quotient.exact (s := symPermSetoid X d) hy'
          have hyi : y' i = y (σ.symm i) := by simpa using congrFun hσ (σ.symm i)
          rw [hyi]; exact (hw (σ.symm i) trivial).1
        simp only [Function.comp_apply, htriv_sec p₀ (symQuot d y) hyb,
          hbox_eq p₀ x₀ hx₀b y hyb]
        exact ((mul_assoc _ _ _).trans (by rw [mul_inv_cancel₀ hwne, mul_one])).symm
      have hca := hcoord.contMDiffAt (hW.mem_nhds ⟨hp₀, hpUp p₀⟩)
      exact (contMDiffAt_section (s := s) p₀ |>.mpr hca).contMDiffWithinAt

/-! ### Section 5: Question 1 (`Sym^d(L)` is very ample) and Question 2 (linear independence) -/

/-- A vector space over `ℂ` is not covered by finitely many proper `ℂ`-subspaces. -/
private theorem exists_not_mem_subspaces {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    [Finite ι] (H : ι → Submodule ℂ V) (hH : ∀ i, H i ≠ ⊤) :
    ∃ v : V, ∀ i, v ∉ H i := by
  cases nonempty_fintype ι
  suffices ∀ (S : Finset ι), ∃ v : V, ∀ i ∈ S, v ∉ H i by
    obtain ⟨v, hv⟩ := this Finset.univ; exact ⟨v, fun i => hv i (Finset.mem_univ i)⟩
  intro S; classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨v, hv⟩ := ih
    by_cases hva : v ∈ H a
    · obtain ⟨u, hu⟩ : ∃ u : V, u ∉ H a := by
        by_contra hall; push Not at hall
        exact hH a (Submodule.eq_top_iff'.mpr hall)
      -- For each `i ∈ S`, at most one `c : ℂ` has `v + c • u ∈ H i`!
      have hbad : {c : ℂ | ∃ i ∈ S, v + c • u ∈ H i}.Finite := by
        have heq : {c : ℂ | ∃ i ∈ S, v + c • u ∈ H i} = ⋃ i ∈ (S : Set ι), {c : ℂ | v + c • u ∈ H i} := by
          ext; simp
        rw [heq]; refine S.finite_toSet.biUnion fun i hi => ?_
        refine Set.Subsingleton.finite fun c₁ hc₁ c₂ hc₂ => ?_
        by_contra hne
        have hsub : (c₁ - c₂) • u ∈ H i := by
          simpa [sub_smul] using (H i).sub_mem hc₁ hc₂
        have huH : u ∈ H i := by
          simpa [inv_smul_smul₀ (sub_ne_zero.mpr hne)] using (H i).smul_mem (c₁ - c₂)⁻¹ hsub
        have hvH : v ∈ H i := by
          simpa using (H i).sub_mem hc₁ ((H i).smul_mem c₁ huH)
        exact hv i hi hvH
      obtain ⟨c, hc⟩ := (hbad.union (Set.finite_singleton (0 : ℂ))).exists_notMem
      have hc1 : ∀ i ∈ S, v + c • u ∉ H i := fun i hi hm => hc (Or.inl ⟨i, hi, hm⟩)
      have hc2 : c ≠ 0 := fun h0 => hc (Or.inr h0)
      refine ⟨v + c • u, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · intro hmem
        have hcu : c • u ∈ H i := by simpa using (H i).sub_mem hmem hva
        exact hu (by simpa [inv_smul_smul₀ hc2] using (H i).smul_mem c⁻¹ hcu)
      · exact hc1 i hiS
    · exact ⟨v, fun i hi => (Finset.mem_insert.mp hi).elim (fun h => h ▸ hva) (hv i)⟩

/-- Construct a global holomorphic section of `SL` from any `S_d`-invariant holomorphic section of
`⨂_i pr_i^* L`. -/
private noncomputable def descendSection {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (L : X → Type*) [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)]
    [∀ x, Module ℂ (L x)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] {d : ℕ} [ChartedSpace (Fin d → ℂ) (SymProd X d)]
    (SL : SymProd X d → Type*) [∀ p, TopologicalSpace (SL p)]
    [∀ p, AddCommGroup (SL p)] [∀ p, Module ℂ (SL p)]
    [TopologicalSpace (TotalSpace ℂ SL)] [FiberBundle ℂ SL] [VectorBundle ℂ ℂ SL]
    (φ : ∀ x : Fin d → X, SL (symQuot d x) ≃ₗ[ℂ] PiTensorProduct ℂ (fun i : Fin d => L (x i)))
    (hφeq : ∀ (x : Fin d → X) (σ : Equiv.Perm (Fin d)) (v : SL (symQuot d x)),
      φ (x ∘ σ) (Eq.rec (motive := fun p _ => SL p) v
        (@Quotient.sound _ (symPermSetoid X d) x (x ∘ σ) ⟨σ, rfl⟩)) =
        PiTensorProduct.reindex ℂ (fun i : Fin d => L (x i)) σ.symm (φ x v))
    (hφhol : ∀ U : Set (SymProd X d), IsOpen U → ∀ s : ∀ p : SymProd X d, SL p,
      ContMDiffOn 𝓘(ℂ, Fin d → ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ⊤
        (fun p => TotalSpace.mk' ℂ p (s p)) U ↔
        IsBoxHolomorphicOn L (symQuot d ⁻¹' U) (fun x => φ x (s (symQuot d x))))
    (S : ∀ x : Fin d → X, PiTensorProduct ℂ (fun i : Fin d => L (x i)))
    (hSsym : ∀ (x : Fin d → X) (σ : Equiv.Perm (Fin d)),
      S (x ∘ σ) = PiTensorProduct.reindex ℂ (fun i : Fin d => L (x i)) σ.symm (S x))
    (hShol : IsBoxHolomorphicOn L Set.univ S) :
    ContMDiffSection 𝓘(ℂ, Fin d → ℂ) ℂ ⊤ SL := by
  let s : ∀ p : SymProd X d, SL p := fun p =>
    Eq.rec (motive := fun q _ => SL q) ((φ (Quotient.out p)).symm (S (Quotient.out p)))
      (Quotient.out_eq p)
  have hφs : ∀ x : Fin d → X, φ x (s (symQuot d x)) = S x := fun x => by
    have hgen : ∀ (y : Fin d → X) (h : symQuot d y = symQuot d x),
        φ x (Eq.rec (motive := fun q _ => SL q) ((φ y).symm (S y)) h) = S x := by
      intro y h
      obtain ⟨σ, hσ⟩ := Quotient.exact (s := symPermSetoid X d) h
      subst hσ
      rw [hφeq y σ, LinearEquiv.apply_symm_apply, hSsym y σ]
    exact hgen (Quotient.out (symQuot d x)) (Quotient.out_eq (symQuot d x))
  refine ⟨s, contMDiffOn_univ.mp ((hφhol Set.univ isOpen_univ s).mpr ?_)⟩
  simpa [hφs] using hShol

private theorem pureBox_holomorphic {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ⊤ X] (L : X → Type*) [∀ x, TopologicalSpace (L x)]
    [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] {d : ℕ}
    (f : Fin d → ContMDiffSection 𝓘(ℂ, ℂ) ℂ ⊤ L) :
    IsBoxHolomorphicOn L Set.univ
      (fun x => PiTensorProduct.tprod ℂ fun i => f i (x i)) := by
  intro x₀ _ _ hx
  rcases hx
  simp only [boxTensorCoord, PiTensorProduct.map_tprod, PiTensorProduct.lift.tprod,
    MultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one]
  refine contDiffAt_finset_prod Finset.univ fun i _ => ?_
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤
      (fun y => ((trivializationAt ℂ L (x₀ i)).continuousLinearMapAt ℂ y) (f i y)) (x₀ i) := by
    have hs := (contMDiffAt_section (s := f i) (x₀ i)).mp (f i).contMDiff.contMDiffAt
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt ℂ L (x₀ i)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt ℂ L (x₀ i))] with y hy
    simp [Trivialization.continuousLinearMapAt_apply,

      Trivialization.linearMapAt_def_of_mem _ hy]
  have hsy : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤ (chartAt ℂ (x₀ i)).symm (chartAt ℂ (x₀ i) (x₀ i)) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ))).contMDiffAt ((chartAt ℂ (x₀ i)).open_target.mem_nhds
      ((chartAt ℂ (x₀ i)).map_source (mem_chart_source ℂ (x₀ i))))
  have hpt : (chartAt ℂ (x₀ i)).symm (chartAt ℂ (x₀ i) (x₀ i)) = x₀ i :=
    (chartAt ℂ (x₀ i)).left_inv (mem_chart_source ℂ (x₀ i))
  have h1' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤
      (fun y => ((trivializationAt ℂ L (x₀ i)).continuousLinearMapAt ℂ y) (f i y))
      ((chartAt ℂ (x₀ i)).symm (chartAt ℂ (x₀ i) (x₀ i))) := hpt.symm ▸ h1
  have h1cd : ContDiffAt ℂ ⊤
      ((fun y => ((trivializationAt ℂ L (x₀ i)).continuousLinearMapAt ℂ y) (f i y)) ∘
        (chartAt ℂ (x₀ i)).symm)
      (chartAt ℂ (x₀ i) (x₀ i)) :=
    contMDiffAt_iff_contDiffAt.mp (h1'.comp _ hsy)
  exact h1cd.comp (fun j => chartAt ℂ (x₀ j) (x₀ j)) (contDiff_apply ℂ ℂ i).contDiffAt

/-- Dual point-evaluation functionals for a finite-dimensional space of sections `V = H^0(X, L)`. -/
private theorem exists_dual_point_evals {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (L : X → Type*) [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)]
    [∀ x, Module ℂ (L x)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] {r : ℕ}
    (b : Module.Basis (Fin r) ℂ (ContMDiffSection 𝓘(ℂ, ℂ) ℂ ⊤ L)) :
    ∃ (m : ℕ) (pts : Fin m → X) (coef : Fin r → Fin m → ℂ),
      ∀ α β : Fin r, ∑ μ : Fin m, coef α μ * sectionEvalDual ℂ L (pts μ) (b β) =
        if α = β then 1 else 0 := by
  -- The span `E` of `{sectionEvalDual ℂ L x | x : X}` in `Dual ℂ V` has zero annihilator in `V`,
  -- so `E = ⊤` since `V` is finite-dimensional!
  have : FiniteDimensional ℂ (ContMDiffSection 𝓘(ℂ, ℂ) ℂ ⊤ L) := Module.Finite.of_basis b
  let E : Submodule ℂ (Module.Dual ℂ (ContMDiffSection 𝓘(ℂ, ℂ) ℂ ⊤ L)) :=
    Submodule.span ℂ (Set.range (sectionEvalDual ℂ L))
  have hE : E = ⊤ := by
    by_contra hne
    obtain ⟨ψ, hψ0, hψE⟩ : ∃ ψ : Module.Dual ℂ (Module.Dual ℂ (ContMDiffSection 𝓘(ℂ, ℂ) ℂ ⊤ L)),
        ψ ≠ 0 ∧ ∀ φ ∈ E, ψ φ = 0 := by
      obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀, φ₀ ∉ E := by
        by_contra h; push Not at h; exact hne (Submodule.eq_top_iff'.mpr h)
      have : Module.Free ℂ (Module.Dual ℂ (ContMDiffSection 𝓘(ℂ, ℂ) ℂ ⊤ L) ⧸ E) :=
        Module.Free.of_divisionRing ℂ _
      obtain ⟨g, hg1, hg2⟩ := E.exists_dual_map_eq_bot_of_notMem hφ₀ inferInstance
      exact ⟨g, fun h0 => hg1 (by simp [h0]),
        fun φ hφ => (Submodule.eq_bot_iff _).mp hg2 (g φ) ⟨φ, hφ, rfl⟩⟩
    obtain ⟨s, rfl⟩ := (Module.evalEquiv ℂ (ContMDiffSection 𝓘(ℂ, ℂ) ℂ ⊤ L)).surjective ψ
    refine hψ0 ?_
    have hs0 : s = 0 := by
      ext x
      have hx := hψE (sectionEvalDual ℂ L x) (Submodule.subset_span ⟨x, rfl⟩)
      exact ((trivializationAt ℂ L x).linearEquivAt ℂ x
        (mem_baseSet_trivializationAt ℂ L x)).map_eq_zero_iff.mp hx
    simp [hs0]
  have hcoord : ∀ α : Fin r, ∃ c : X →₀ ℂ,
      c.sum (fun x a => a • sectionEvalDual ℂ L x) = b.coord α := fun α => by
    have hm : b.coord α ∈ E := hE ▸ Submodule.mem_top
    exact Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  choose c hc using hcoord
  classical
  let S : Finset X := Finset.univ.biUnion fun α => (c α).support
  let eS : Fin S.card ≃ S := S.equivFin.symm
  refine ⟨S.card, fun μ => (eS μ).1, fun α μ => c α (eS μ).1, fun α β => ?_⟩
  have h1 := LinearMap.congr_fun (hc α) (b β)
  simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm] at h1
  dsimp only at h1 ⊢
  rw [h1]
  have hfs : ((c α).sum fun x a => a • sectionEvalDual ℂ L x) (b β) =
      ∑ x ∈ (c α).support, (c α x • sectionEvalDual ℂ L x) (b β) := by
    unfold Finsupp.sum; rw [LinearMap.sum_apply]
  rw [hfs]
  have hsub : (c α).support ⊆ S := Finset.subset_biUnion_of_mem (fun β : Fin r => (c β).support) (Finset.mem_univ α)
  rw [Finset.sum_subset hsub fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx]]
  rw [← Finset.sum_coe_sort S (fun x => (c α x • sectionEvalDual ℂ L x) (b β)),
    ← Equiv.sum_comp eS fun x : S => (c α x.1 • sectionEvalDual ℂ L x.1) (b β)]
  rfl

/-- Finite-dimensionality of `H^0(Sym^d X, SL)` via inductive point-evaluation Künneth slicing. -/
private theorem symSections_finiteDimensional {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ⊤ X] (L : X → Type*) [∀ x, TopologicalSpace (L x)]
    [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] [ContMDiffVectorBundle ⊤ ℂ L 𝓘(ℂ, ℂ)]
    (hfin : FiniteDimensional ℂ (ContMDiffSection 𝓘(ℂ, ℂ) ℂ ⊤ L)) (d : ℕ)
    [ChartedSpace (Fin d → ℂ) (SymProd X d)]
    (SL : SymProd X d → Type*) [∀ p, TopologicalSpace (SL p)]
    [∀ p, AddCommGroup (SL p)] [∀ p, Module ℂ (SL p)]
    [TopologicalSpace (TotalSpace ℂ SL)] [FiberBundle ℂ SL] [VectorBundle ℂ ℂ SL]
    [ContMDiffVectorBundle ⊤ ℂ SL 𝓘(ℂ, Fin d → ℂ)]
    (φ : ∀ x : Fin d → X, SL (symQuot d x) ≃ₗ[ℂ] PiTensorProduct ℂ (fun i : Fin d => L (x i)))
    (hφhol : ∀ U : Set (SymProd X d), IsOpen U → ∀ s : ∀ p : SymProd X d, SL p,
      ContMDiffOn 𝓘(ℂ, Fin d → ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ⊤
        (fun p => TotalSpace.mk' ℂ p (s p)) U ↔
        IsBoxHolomorphicOn L (symQuot d ⁻¹' U) (fun x => φ x (s (symQuot d x)))) :
    FiniteDimensional ℂ (ContMDiffSection 𝓘(ℂ, Fin d → ℂ) ℂ ⊤ SL) := by
  set r := Module.finrank ℂ (ContMDiffSection 𝓘(ℂ, ℂ) ℂ ⊤ L)
  let b := Module.finBasis ℂ (ContMDiffSection 𝓘(ℂ, ℂ) ℂ ⊤ L)
  obtain ⟨m, pts, coef, hdual⟩ := exists_dual_point_evals L b
  -- Map each section `s ∈ H^0(Sym^d X, SL)` to its evaluation table on `(Fin d → Fin m) → ℂ`!
  let evMap : ContMDiffSection 𝓘(ℂ, Fin d → ℂ) ℂ ⊤ SL →ₗ[ℂ] ((Fin d → Fin m) → ℂ) :=
    { toFun := fun s idx =>
        boxTensorCoord L (pts ∘ idx) (fun x => φ x (s (symQuot d x))) (pts ∘ idx)
      map_add' := fun s₁ s₂ => by ext idx; simp [boxTensorCoord, map_add]
      map_smul' := fun c s => by ext idx; simp [boxTensorCoord, map_smul] }
  -- Prove `evMap` is INJECTIVE by induction on `k` (number of unfixed variables in `x : Fin d → X`)!
  have hslice : ∀ (f : X → ℂ) (S₁ : ∀ y : X, L y),
      (∀ y₀ : X, ContDiffAt ℂ ⊤
        (fun z => ((trivializationAt ℂ L y₀).continuousLinearMapAt ℂ
          ((chartAt ℂ y₀).symm z)) (S₁ ((chartAt ℂ y₀).symm z))) (chartAt ℂ y₀ y₀)) →
      (∀ μ : Fin m, ((trivializationAt ℂ L (pts μ)).linearEquivAt ℂ (pts μ)
        (mem_baseSet_trivializationAt ℂ L (pts μ))) (S₁ (pts μ)) = 0) →
      ∀ y : X, S₁ y = 0 := by
    intro _ S₁ hhol hzero
    have hsec : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ⊤
        (fun y => TotalSpace.mk' ℂ y (S₁ y)) := fun y₀ => by
      refine (contMDiffAt_section (s := S₁) y₀).mpr ?_
      have hcd := hhol y₀
      have hcm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤
          (fun y => ((trivializationAt ℂ L y₀).continuousLinearMapAt ℂ y) (S₁ y)) y₀ := by
        have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤
            (fun z => ((trivializationAt ℂ L y₀).continuousLinearMapAt ℂ
              ((chartAt ℂ y₀).symm z)) (S₁ ((chartAt ℂ y₀).symm z))) (chartAt ℂ y₀ y₀) :=
          contMDiffAt_iff_contDiffAt.mpr hcd
        exact (h1.comp y₀ ((contMDiffOn_chart (I := 𝓘(ℂ, ℂ))).contMDiffAt ((chartAt ℂ y₀).open_source.mem_nhds (mem_chart_source ℂ y₀)))).congr_of_eventuallyEq (by
          filter_upwards [(chartAt ℂ y₀).open_source.mem_nhds (mem_chart_source ℂ y₀)] with y hy
          dsimp only [Function.comp_apply]; rw [(chartAt ℂ y₀).left_inv hy])
      refine hcm.congr_of_eventuallyEq ?_
      filter_upwards [(trivializationAt ℂ L y₀).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt ℂ L y₀)] with y hy
      simp [Trivialization.continuousLinearMapAt_apply,

        Trivialization.linearMapAt_def_of_mem _ hy]
    let sec : ContMDiffSection 𝓘(ℂ, ℂ) ℂ ⊤ L := ⟨S₁, hsec⟩
    have hsec_eq : sec = ∑ β : Fin r, b.repr sec β • b β := (b.sum_repr sec).symm
    have hcoeff : ∀ α : Fin r, b.repr sec α = 0 := fun α => by
      have h1 : ∑ μ : Fin m, coef α μ * sectionEvalDual ℂ L (pts μ) sec = 0 :=
        Finset.sum_eq_zero fun μ _ => mul_eq_zero_of_right _ (hzero μ)
      rw [hsec_eq] at h1
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum] at h1
      rw [Finset.sum_comm] at h1
      have h2 : ∑ x : Fin r, ∑ y : Fin m, coef α y * (b.repr sec x * sectionEvalDual ℂ L (pts y) (b x)) =
          b.repr sec α := by
        trans ∑ x : Fin r, b.repr sec x * (∑ y : Fin m, coef α y * sectionEvalDual ℂ L (pts y) (b x))
        · refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]; congr 1; ext y; ring
        · simp [hdual]
      exact h2.symm.trans h1
    intro y
    have h0 : sec = 0 := by rw [hsec_eq]; simp [hcoeff]
    exact congrFun (congrArg DFunLike.coe h0) y
  have hinj : Function.Injective evMap := by
    intro s₁ s₂ heq
    have hs0 : evMap (s₁ - s₂) = 0 := by rw [map_sub, heq, sub_self]
    suffices s₁ - s₂ = 0 from sub_eq_zero.mp this
    set s := s₁ - s₂
    have hbox : IsBoxHolomorphicOn L Set.univ (fun x => φ x (s (symQuot d x))) :=
      (hφhol Set.univ isOpen_univ s).mp (contMDiffOn_univ.mpr s.contMDiff)
    have hvan : ∀ (k : ℕ) (hk : k ≤ d) (x : Fin d → X),
        (∀ i : Fin d, k ≤ i.1 → ∃ μ : Fin m, x i = pts μ) →
        boxTensorCoord L x (fun y => φ y (s (symQuot d y))) x = 0 := by
      intro k
      induction k with
      | zero =>
        intro _ x hx
        choose idx hidx using fun i : Fin d => hx i (Nat.zero_le _)
        have : x = pts ∘ idx := funext hidx
        rw [this]; exact congrFun hs0 idx
      | succ k ih =>
        intro hk x hx
        set j : Fin d := ⟨k, hk⟩
        -- Fix all coordinates `i ≠ j` of `x`, vary `y := x j` to get a holomorphic 1D section!

        let Ej : Finset (Fin d) := Finset.univ.erase j
        let sliceL : ∀ y : X, L y := fun y =>
          let z : Fin d → X := Function.update x j y
          let clm : ∀ l : Fin d, L (z l) →ₗ[ℂ] ℂ := fun l =>
            ((trivializationAt ℂ L (x l)).continuousLinearMapAt ℂ (z l)).toLinearMap
          let castJ : L (z j) →ₗ[ℂ] L y :=
            (show ∀ (w : X), w = y → (L w →ₗ[ℂ] L y) from fun w he =>
              { toFun := fun u => Eq.rec (motive := fun t _ => L t) u he
                map_add' := by cases he; intro _ _; rfl
                map_smul' := by cases he; intro _ _; rfl }) (z j) (Function.update_self j y x)
          PiTensorProduct.lift
            { toFun := fun v => (∏ l ∈ Ej, clm l (v l)) • castJ (v j)
              map_update_add' := fun {dec} v i a₁ a₂ => by
                cases Subsingleton.elim dec (instDecidableEqFin d)
                by_cases hij : i = j
                · cases hij
                  have hpr : ∀ u, ∏ l ∈ Ej, clm l (Function.update v j u l) =
                      ∏ l ∈ Ej, clm l (v l) := fun u =>
                    Finset.prod_congr rfl fun l hl => by
                      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
                  rw [hpr, hpr, hpr, Function.update_self, Function.update_self,
                    Function.update_self, map_add, smul_add]
                · have hm : i ∈ Ej := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
                  have hsp : ∀ u, ∏ l ∈ Ej, clm l (Function.update v i u l) =
                      clm i u * ∏ l ∈ Ej.erase i, clm l (v l) := fun u => by
                    rw [← Finset.mul_prod_erase Ej _ hm, Function.update_self]
                    exact congrArg (clm i u * ·) (Finset.prod_congr rfl fun l hl => by
                      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])
                  rw [hsp, hsp, hsp, Function.update_of_ne (Ne.symm hij),
                    Function.update_of_ne (Ne.symm hij), Function.update_of_ne (Ne.symm hij),
                    map_add, add_mul, add_smul]
              map_update_smul' := fun {dec} v i c a => by
                cases Subsingleton.elim dec (instDecidableEqFin d)
                by_cases hij : i = j
                · cases hij
                  have hpr : ∀ u, ∏ l ∈ Ej, clm l (Function.update v j u l) =
                      ∏ l ∈ Ej, clm l (v l) := fun u =>
                    Finset.prod_congr rfl fun l hl => by
                      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
                  rw [hpr, hpr, Function.update_self, Function.update_self, map_smul,
                    smul_comm _ c]
                · have hm : i ∈ Ej := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
                  have hsp : ∀ u, ∏ l ∈ Ej, clm l (Function.update v i u l) =
                      clm i u * ∏ l ∈ Ej.erase i, clm l (v l) := fun u => by
                    rw [← Finset.mul_prod_erase Ej _ hm, Function.update_self]
                    exact congrArg (clm i u * ·) (Finset.prod_congr rfl fun l hl => by
                      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])
                  rw [hsp, hsp, Function.update_of_ne (Ne.symm hij),
                    Function.update_of_ne (Ne.symm hij), map_smul, smul_eq_mul, mul_assoc,
                    mul_smul] }
            (φ z (s (symQuot d z)))
        have hslice_coord : ∀ y₀ y : X,
            ((trivializationAt ℂ L y₀).continuousLinearMapAt ℂ y) (sliceL y) =
              boxTensorCoord L (Function.update x j y₀)
                (fun u => φ u (s (symQuot d u))) (Function.update x j y) := fun y₀ y => by
          dsimp only [sliceL, boxTensorCoord]
          generalize φ (Function.update x j y) (s (symQuot d (Function.update x j y))) = t
          refine PiTensorProduct.induction_on' t (fun c v => ?_) fun u w hu hw => by
            rw [map_add, map_add, map_add, map_add, hu, hw]
          rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, map_smul, map_smul, map_smul, map_smul,
            PiTensorProduct.lift.tprod, PiTensorProduct.map_tprod, PiTensorProduct.lift.tprod,
            MultilinearMap.mkPiRing_apply, MultilinearMap.coe_mk, map_smul]
          simp only [smul_eq_mul, mul_one]
          congr 1
          rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
          congr 1
          · refine Finset.prod_congr rfl fun l hl =>
              congrArg
                (fun a => (((trivializationAt ℂ L a).continuousLinearMapAt ℂ
                  (Function.update x j y l)).toLinearMap) (v l))
                (Function.update_of_ne (Finset.ne_of_mem_erase hl) y₀ x).symm
          · have hcast : ∀ (w : X) (he : w = y) (u : L w),
                ((trivializationAt ℂ L y₀).continuousLinearMapAt ℂ y)
                  (Eq.rec (motive := fun t _ => L t) u he) =
                ((trivializationAt ℂ L y₀).continuousLinearMapAt ℂ w) u := by
              rintro _ rfl _; rfl
            change ((trivializationAt ℂ L y₀).continuousLinearMapAt ℂ y)
                (Eq.rec (motive := fun t _ => L t) (v j) (Function.update_self j y x)) =
              ((trivializationAt ℂ L (Function.update x j y₀ j)).continuousLinearMapAt ℂ
                (Function.update x j y j)) (v j)
            rw [hcast, Function.update_self j y₀ x]
        have h0all := hslice (fun _ => 0) sliceL
          (fun y₀ => by
            have hb := hbox (Function.update x j y₀) trivial (Function.update x j y₀) rfl
            have hupd : ContDiffAt ℂ ⊤
                (fun z : ℂ => Function.update
                  (fun i => chartAt ℂ (Function.update x j y₀ i) (Function.update x j y₀ i)) j z)
                (chartAt ℂ y₀ y₀) :=
              contDiffAt_pi.mpr fun i => by
                by_cases hij : i = j
                · subst hij; exact contDiffAt_id.congr_of_eventuallyEq
                    (Filter.Eventually.of_forall fun _ => by simp only [Function.update_self, id_eq])
                · have : (fun z : ℂ => Function.update
                      (fun l => chartAt ℂ (Function.update x j y₀ l) (Function.update x j y₀ l)) j z i) =
                      fun _ => chartAt ℂ (x i) (x i) :=
                    funext fun _ => by simp [Function.update_of_ne hij]
                  rw [this]; exact contDiffAt_const
            have harg : Function.update
                (fun i => chartAt ℂ (Function.update x j y₀ i) (Function.update x j y₀ i)) j
                (chartAt ℂ y₀ y₀) =
                fun i => chartAt ℂ (Function.update x j y₀ i) (Function.update x j y₀ i) := by
              ext i; by_cases hij : i = j
              · subst hij; simp [Function.update_self]
              · simp [Function.update_of_ne hij]
            have hcomp := (harg.symm ▸ hb).comp (chartAt ℂ y₀ y₀) hupd
            refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
            simp only [Function.comp_apply, hslice_coord y₀ ((chartAt ℂ y₀).symm z)]
            congr 1; ext i
            by_cases hij : i = j
            · subst hij; simp [Function.update_self]
            · simp [Function.update_of_ne hij])
          (fun μ => by
            have h1 := hslice_coord (pts μ) (pts μ)
            rw [Trivialization.continuousLinearMapAt_apply,
              (trivializationAt ℂ L (pts μ)).coe_linearMapAt_of_mem
                (mem_baseSet_trivializationAt ℂ L (pts μ))] at h1
            exact h1.trans (ih (Nat.le_of_lt hk) (Function.update x j (pts μ)) fun i hi => by
              by_cases hij : i = j
              · subst hij; exact ⟨μ, by simp [Function.update_self]⟩
              · rw [Function.update_of_ne hij]
                exact hx i (Nat.succ_le_of_lt (lt_of_le_of_ne hi fun e => hij (Fin.ext e.symm)))))
        have hxj := h0all (x j)
        have hc := hslice_coord (x j) (x j)
        simp only [Function.update_eq_self, hxj, map_zero] at hc
        exact hc.symm
    ext p
    obtain ⟨x, rfl⟩ := Quotient.exists_rep p
    apply (φ x).injective
    change φ x (s (symQuot d x)) = φ x 0
    rw [map_zero]
    apply (boxTrivEquiv L (x₀ := x) (x := x) fun i => mem_baseSet_trivializationAt ℂ L (x i)).injective
    rw [map_zero]
    have hbc : boxTrivEquiv L (fun i => mem_baseSet_trivializationAt ℂ L (x i))
        (φ x (s (symQuot d x))) =
        boxTensorCoord L x (fun y => φ y (s (symQuot d y))) x := by
      refine congrArg (PiTensorProduct.lift (MultilinearMap.mkPiRing ℂ (Fin d) (1 : ℂ))) ?_
      have hfn : (fun i : Fin d => ((trivializationAt ℂ L (x i)).linearEquivAt ℂ (x i)
          (mem_baseSet_trivializationAt ℂ L (x i))).toLinearMap) =
          (fun i : Fin d => ((trivializationAt ℂ L (x i)).continuousLinearMapAt ℂ (x i)).toLinearMap) := by
        ext i v
        simp [Trivialization.continuousLinearMapAt_apply,
          (trivializationAt ℂ L (x i)).coe_linearMapAt_of_mem (mem_baseSet_trivializationAt ℂ L (x i))]
      exact DFunLike.congr_fun (congrArg PiTensorProduct.map hfn) (φ x (s (symQuot d x)))
    exact hbc.trans (hvan d le_rfl x fun i hi => absurd i.2 (not_lt_of_ge hi))
  exact FiniteDimensional.of_injective evMap hinj

/-! ### Section 5b: Question 1 (`Sym^d(L)` is very ample) -/

/-- The meromorphic ratio `τ / τ₀` of two global holomorphic sections at any point where `τ₀ ≠ 0`
(well-defined independent of local trivialization). -/
private noncomputable def sectionRatio (E : Type*) {M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] (L : M → Type*)
    [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    (τ τ₀ : ContMDiffSection 𝓘(ℂ, E) ℂ ⊤ L) (x : M) : ℂ :=
  sectionEvalDual E L x τ / sectionEvalDual E L x τ₀

private theorem sectionEvalDual_eq_zero_iff (E : Type*) {M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] (L : M → Type*)
    [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    (x : M) (s : ContMDiffSection 𝓘(ℂ, E) ℂ ⊤ L) :
    sectionEvalDual E L x s = 0 ↔ s x = 0 :=
  ((trivializationAt ℂ L x).linearEquivAt ℂ x (mem_baseSet_trivializationAt ℂ L x)).map_eq_zero_iff

private theorem sectionRatio_smul_eq (E : Type*) {M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] (L : M → Type*)
    [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    (τ τ₀ : ContMDiffSection 𝓘(ℂ, E) ℂ ⊤ L) {x : M} (hx : τ₀ x ≠ 0) :
    sectionRatio E L τ τ₀ x • τ₀ x = τ x := by
  have hne : sectionEvalDual E L x τ₀ ≠ 0 :=
    mt (sectionEvalDual_eq_zero_iff E L x τ₀).mp hx
  apply ((trivializationAt ℂ L x).linearEquivAt ℂ x (mem_baseSet_trivializationAt ℂ L x)).injective
  rw [map_smul, smul_eq_mul]; exact div_mul_cancel₀ _ hne

private theorem sectionRatio_eq_of_linearEquiv (E : Type*) {M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] (L : M → Type*)
    [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    (τ τ₀ : ContMDiffSection 𝓘(ℂ, E) ℂ ⊤ L) {x : M} (hx : τ₀ x ≠ 0) (α : L x ≃ₗ[ℂ] ℂ) :
    sectionRatio E L τ τ₀ x = α (τ x) / α (τ₀ x) := by
  have h0 : α (τ₀ x) ≠ 0 := mt α.map_eq_zero_iff.mp hx
  rw [eq_div_iff h0]
  have h := congrArg α (sectionRatio_smul_eq E L τ τ₀ hx)
  simpa [map_smul, smul_eq_mul] using h

private theorem sectionRatio_contMDiffAt (E : Type*) {M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    (L : M → Type*) [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)]
    [∀ x, Module ℂ (L x)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] [ContMDiffVectorBundle ⊤ ℂ L 𝓘(ℂ, E)]
    (τ τ₀ : ContMDiffSection 𝓘(ℂ, E) ℂ ⊤ L) {x₀ : M} (hx₀ : τ₀ x₀ ≠ 0) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ⊤ (sectionRatio E L τ τ₀) x₀ := by
  have h1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ⊤
      (fun x => (trivializationAt ℂ L x₀ ⟨x, τ x⟩).2) x₀ :=
    (contMDiffAt_section (s := τ) x₀).mp τ.contMDiff.contMDiffAt
  have h0 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ⊤
      (fun x => (trivializationAt ℂ L x₀ ⟨x, τ₀ x⟩).2) x₀ :=
    (contMDiffAt_section (s := τ₀) x₀).mp τ₀.contMDiff.contMDiffAt
  have hne : (trivializationAt ℂ L x₀ ⟨x₀, τ₀ x₀⟩).2 ≠ 0 :=
    mt (sectionEvalDual_eq_zero_iff E L x₀ τ₀).mp hx₀
  have hq : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ⊤
      (fun x => (trivializationAt ℂ L x₀ ⟨x, τ x⟩).2 *
        ((trivializationAt ℂ L x₀ ⟨x, τ₀ x⟩).2)⁻¹) x₀ := by
    have hinv : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤ Inv.inv
        ((trivializationAt ℂ L x₀ ⟨x₀, τ₀ x₀⟩).2) :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_inv ℂ hne)
    exact h1.mul (hinv.comp x₀ h0)
  refine hq.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt ℂ L x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt ℂ L x₀),
    h0.continuousAt.eventually_ne hne] with x hxb hxne
  have hx0' : τ₀ x ≠ 0 := fun h => hxne (by
    have : ((trivializationAt ℂ L x₀).linearEquivAt ℂ x hxb) (τ₀ x) = 0 := by rw [h, map_zero]
    exact this)
  rw [sectionRatio_eq_of_linearEquiv E L τ τ₀ hx0'
    ((trivializationAt ℂ L x₀).linearEquivAt ℂ x hxb), div_eq_mul_inv]
  rfl

private theorem isOpen_section_ne_zero (E : Type*) {M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    (L : M → Type*) [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)]
    [∀ x, Module ℂ (L x)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] (s : ContMDiffSection 𝓘(ℂ, E) ℂ ⊤ L) :
    IsOpen {x : M | s x ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro x₀ hx₀
  have h0 : ContinuousAt (fun x => (trivializationAt ℂ L x₀ ⟨x, s x⟩).2) x₀ :=
    ((contMDiffAt_section (s := s) x₀).mp s.contMDiff.contMDiffAt).continuousAt
  have hne : (trivializationAt ℂ L x₀ ⟨x₀, s x₀⟩).2 ≠ 0 :=
    mt (sectionEvalDual_eq_zero_iff E L x₀ s).mp hx₀
  filter_upwards [(trivializationAt ℂ L x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt ℂ L x₀), h0.eventually_ne hne] with x hxb hxne h0'
  exact hxne (show ((trivializationAt ℂ L x₀).linearEquivAt ℂ x hxb) (s x) = 0 by
    rw [h0', map_zero])

/-- Express `projAffineChart b i₀ (kodairaMap E L hbp)` as a tuple of section ratios `t j / t i₀`
for the predual basis `t` of `H^0(M, L)`. -/
private theorem projAffineChart_kodaira_eq (E : Type*) {M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] (L : M → Type*)
    [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    [FiniteDimensional ℂ (ContMDiffSection 𝓘(ℂ, E) ℂ ⊤ L)]
    (hbp : IsBasepointFree E L) {k : ℕ}
    (b : Module.Basis (Fin k) ℂ (Module.Dual ℂ (ContMDiffSection 𝓘(ℂ, E) ℂ ⊤ L))) :
    ∃ t : Module.Basis (Fin k) ℂ (ContMDiffSection 𝓘(ℂ, E) ℂ ⊤ L),
      (∀ (α : Module.Dual ℂ (ContMDiffSection 𝓘(ℂ, E) ℂ ⊤ L)) (j : Fin k),
        b.repr α j = α (t j)) ∧
      (∀ (x : M) (i₀ : Fin k),
        b.repr (kodairaMap E L hbp x).rep i₀ ≠ 0 ↔ t i₀ x ≠ 0) ∧
      (∀ (x : M) (i₀ : Fin k), t i₀ x ≠ 0 →
        projAffineChart b i₀ (kodairaMap E L hbp) x =
          fun j => sectionRatio E L (t j) (t i₀) x) := by
  let t : Module.Basis (Fin k) ℂ (ContMDiffSection 𝓘(ℂ, E) ℂ ⊤ L) :=
    b.dualBasis.map (Module.evalEquiv ℂ (ContMDiffSection 𝓘(ℂ, E) ℂ ⊤ L)).symm
  have hbt : ∀ (α : Module.Dual ℂ (ContMDiffSection 𝓘(ℂ, E) ℂ ⊤ L)) (j : Fin k),
      b.repr α j = α (t j) := fun α j => by
    have h1 : (Module.evalEquiv ℂ (ContMDiffSection 𝓘(ℂ, E) ℂ ⊤ L)) (t j) = b.dualBasis j :=
      (Module.evalEquiv ℂ _).apply_symm_apply (b.dualBasis j)
    have h2 := LinearMap.congr_fun h1 α
    simpa [Module.evalEquiv_apply, Module.Basis.dualBasis_apply] using h2.symm
  have hrep : ∀ x : M, ∃ u : ℂˣ,
      (kodairaMap E L hbp x).rep = (u : ℂ) • sectionEvalDual E L x := fun x => by
    have hmk : Projectivization.mk ℂ (kodairaMap E L hbp x).rep
        (kodairaMap E L hbp x).rep_nonzero = kodairaMap E L hbp x :=
      Projectivization.mk_rep _
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk
    exact ⟨u, hu.symm⟩
  refine ⟨t, hbt, fun x i₀ => ?_, fun x i₀ hx => ?_⟩
  · obtain ⟨u, hu⟩ := hrep x
    rw [hu, map_smul, Finsupp.smul_apply, hbt, smul_eq_mul, mul_ne_zero_iff]
    exact ⟨fun h h0 => h.2 ((sectionEvalDual_eq_zero_iff E L x (t i₀)).mpr h0),
      fun h => ⟨u.ne_zero, fun h0 => h ((sectionEvalDual_eq_zero_iff E L x (t i₀)).mp h0)⟩⟩
  · obtain ⟨u, hu⟩ := hrep x
    ext j
    simp only [projAffineChart, hu, map_smul, Finsupp.smul_apply, hbt, Pi.smul_apply,
      smul_eq_mul, sectionRatio]
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ u.ne_zero, div_eq_inv_mul]

/-- If `L` is very ample on a complex curve `X`, then for any finite injective family
`a : Fin m → X` there exist `s₀, s₁ ∈ H^0(X, L)` with `s₀(a α) ≠ 0` for all `α`, `r = s₁ / s₀`
injective on `{a α}`, and `(r ∘ (chartAt ℂ (a α)).symm)'(chartAt ℂ (a α) (a α)) ≠ 0` for all
`α`. -/
private theorem exists_separating_immersive_ratio {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ⊤ X] (L : X → Type*)
    [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    [ContMDiffVectorBundle ⊤ ℂ L 𝓘(ℂ, ℂ)] (hVA : IsVeryAmple ℂ L)
    {m : ℕ} (a : Fin m → X) (ha : Function.Injective a) :
    ∃ s₀ s₁ : ContMDiffSection 𝓘(ℂ, ℂ) ℂ ⊤ L,
      (∀ α : Fin m, s₀ (a α) ≠ 0) ∧
      Function.Injective (fun α => sectionRatio ℂ L s₁ s₀ (a α)) ∧
      (∀ α : Fin m,
        deriv (sectionRatio ℂ L s₁ s₀ ∘ (chartAt ℂ (a α)).symm)
          (chartAt ℂ (a α) (a α)) ≠ 0) := by
  obtain ⟨hfin, hbp, hcl, hchart⟩ := hVA
  have := hfin
  set V := ContMDiffSection 𝓘(ℂ, ℂ) ℂ ⊤ L
  set f := kodairaMap ℂ L hbp
  have hfinj : Function.Injective f := by
    let _ : TopologicalSpace (Projectivization ℂ _) :=
      @instTopologicalSpaceQuotient _ _ (@instTopologicalSpaceSubtype (Module.Dual ℂ (ContMDiffSection 𝓘(ℂ, ℂ) ℂ ⊤ L)) (· ≠ 0) (moduleTopology ℂ _))
    exact hcl.injective
  -- Step 1: pick `s₀ ∈ V` nonvanishing at every `a α`.
  let H0 : Fin m → Submodule ℂ V := fun α => LinearMap.ker (sectionEvalDual ℂ L (a α))
  have hH0 : ∀ α, H0 α ≠ ⊤ := fun α htop => by
    obtain ⟨s, hs⟩ := hbp (a α)
    exact hs ((sectionEvalDual_eq_zero_iff ℂ L (a α) s).mp
      (LinearMap.mem_ker.mp (show s ∈ H0 α from htop.symm ▸ Submodule.mem_top)))
  obtain ⟨s₀, hs₀⟩ := exists_not_mem_subspaces H0 hH0
  have hs₀ne : ∀ α : Fin m, s₀ (a α) ≠ 0 := fun α h0 =>
    hs₀ α (LinearMap.mem_ker.mpr ((sectionEvalDual_eq_zero_iff ℂ L (a α) s₀).mpr h0))
  have hev₀ : ∀ α : Fin m, sectionEvalDual ℂ L (a α) s₀ ≠ 0 := fun α =>
    mt (sectionEvalDual_eq_zero_iff ℂ L (a α) s₀).mp (hs₀ne α)
  -- Step 2: define linear functionals for point-separation and jet-nonvanishing.
  let sepMap : {p : Fin m × Fin m // p.1 ≠ p.2} → (V →ₗ[ℂ] ℂ) := fun p =>
    (sectionEvalDual ℂ L (a p.1.1) s₀)⁻¹ • sectionEvalDual ℂ L (a p.1.1) -
      (sectionEvalDual ℂ L (a p.1.2) s₀)⁻¹ • sectionEvalDual ℂ L (a p.1.2)
  have hsep_ne : ∀ p, LinearMap.ker (sepMap p) ≠ ⊤ := fun ⟨⟨α, β⟩, hne⟩ htop => by
    have heq : sectionEvalDual ℂ L (a α) =
        (sectionEvalDual ℂ L (a α) s₀ * (sectionEvalDual ℂ L (a β) s₀)⁻¹) •
          sectionEvalDual ℂ L (a β) := by
      ext s
      have h0 : sepMap ⟨⟨α, β⟩, hne⟩ s = 0 := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
      simp only [sepMap, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero] at h0
      have h1 := congrArg (sectionEvalDual ℂ L (a α) s₀ * ·) h0
      simp only [← mul_assoc, mul_inv_cancel₀ (hev₀ α), one_mul] at h1
      simpa [LinearMap.smul_apply, smul_eq_mul, mul_assoc] using h1
    let u : ℂˣ := Units.mk0 _ (mul_ne_zero (hev₀ α) (inv_ne_zero (hev₀ β)))
    have hf_eq : f (a α) = f (a β) :=
      (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨u, heq.symm⟩
    exact hne (ha (hfinj hf_eq))
  have hrat_diff : ∀ (s : V) (α : Fin m),
      DifferentiableAt ℂ (sectionRatio ℂ L s s₀ ∘ (chartAt ℂ (a α)).symm)
        (chartAt ℂ (a α) (a α)) := fun s α => by
    have h1 := sectionRatio_contMDiffAt ℂ L s s₀ (hs₀ne α)
    have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤
        (sectionRatio ℂ L s s₀ ∘ (chartAt ℂ (a α)).symm) (chartAt ℂ (a α) (a α)) := by
      have hsymm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤ (chartAt ℂ (a α)).symm
          (chartAt ℂ (a α) (a α)) := (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ))).contMDiffAt ((chartAt ℂ (a α)).open_target.mem_nhds ((chartAt ℂ (a α)).map_source (mem_chart_source ℂ (a α))))
      have hpt : (chartAt ℂ (a α)).symm (chartAt ℂ (a α) (a α)) = a α :=
        (chartAt ℂ (a α)).left_inv (mem_chart_source ℂ (a α))
      exact (hpt.symm ▸ h1).comp _ hsymm
    exact (contMDiffAt_iff_contDiffAt.mp h2).differentiableAt (by simp)
  let jetMap : Fin m → (V →ₗ[ℂ] ℂ) := fun α =>
    { toFun := fun s =>
        deriv (sectionRatio ℂ L s s₀ ∘ (chartAt ℂ (a α)).symm) (chartAt ℂ (a α) (a α))
      map_add' := fun t₁ t₂ => by
        have heq : sectionRatio ℂ L (t₁ + t₂) s₀ ∘ (chartAt ℂ (a α)).symm =
            (sectionRatio ℂ L t₁ s₀ ∘ (chartAt ℂ (a α)).symm) +
              (sectionRatio ℂ L t₂ s₀ ∘ (chartAt ℂ (a α)).symm) := by
          ext z; simp [sectionRatio, map_add, add_div]
        rw [heq]; exact deriv_add (hrat_diff t₁ α) (hrat_diff t₂ α)
      map_smul' := fun c t => by
        have heq : sectionRatio ℂ L (c • t) s₀ ∘ (chartAt ℂ (a α)).symm =
            c • (sectionRatio ℂ L t s₀ ∘ (chartAt ℂ (a α)).symm) := by
          ext z; simp [sectionRatio, map_smul, mul_div_assoc]
        rw [heq]; simp [deriv_const_smul c (hrat_diff t α)] }
  have hjet_ne : ∀ α : Fin m, LinearMap.ker (jetMap α) ≠ ⊤ := fun α htop => by
    let k := Module.finrank ℂ (Module.Dual ℂ V)
    let b := Module.finBasis ℂ (Module.Dual ℂ V)
    obtain ⟨t, _, hnz, hpeq⟩ := projAffineChart_kodaira_eq ℂ L hbp b
    have hrep_ne : b.repr (f (a α)).rep ≠ 0 :=
      mt b.repr.map_eq_zero_iff.mp (f (a α)).rep_nonzero
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, b.repr (f (a α)).rep i₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hrep_ne (Finsupp.ext hall)
    have hti₀ : t i₀ (a α) ≠ 0 := (hnz (a α) i₀).mp hi₀
    obtain ⟨hcmd, hinj⟩ := hchart k b (a α) i₀ hi₀
    set z₀ := chartAt ℂ (a α) (a α)
    set g := projAffineChart b i₀ f ∘ (chartAt ℂ (a α)).symm
    have hg_zero : ∀ j : Fin k, deriv (fun z => g z j) z₀ = 0 := fun j => by
      have hd1 : HasDerivAt (sectionRatio ℂ L (t j) s₀ ∘ (chartAt ℂ (a α)).symm) 0 z₀ := by
        have h0 : jetMap α (t j) = 0 := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
        have hd := (hrat_diff (t j) α).hasDerivAt
        change HasDerivAt _ (jetMap α (t j)) z₀ at hd; rwa [h0] at hd
      have hd2 : HasDerivAt (sectionRatio ℂ L (t i₀) s₀ ∘ (chartAt ℂ (a α)).symm) 0 z₀ := by
        have h0 : jetMap α (t i₀) = 0 := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
        have hd := (hrat_diff (t i₀) α).hasDerivAt
        change HasDerivAt _ (jetMap α (t i₀)) z₀ at hd; rwa [h0] at hd
      have hc0 : (sectionRatio ℂ L (t i₀) s₀ ∘ (chartAt ℂ (a α)).symm) z₀ ≠ 0 := by
        change sectionRatio ℂ L (t i₀) s₀ ((chartAt ℂ (a α)).symm z₀) ≠ 0
        rw [(chartAt ℂ (a α)).left_inv (mem_chart_source ℂ (a α))]
        exact div_ne_zero (mt (sectionEvalDual_eq_zero_iff ℂ L (a α) (t i₀)).mp hti₀) (hev₀ α)
      have hdiv := hd1.div hd2 hc0
      simp only [zero_mul, mul_zero, sub_zero, zero_div] at hdiv
      have hev : (fun z => g z j) =ᶠ[𝓝 z₀] fun z =>
          (sectionRatio ℂ L (t j) s₀ ∘ (chartAt ℂ (a α)).symm) z /
            (sectionRatio ℂ L (t i₀) s₀ ∘ (chartAt ℂ (a α)).symm) z := by
        have ho : IsOpen ((chartAt ℂ (a α)).symm ⁻¹'
            ({y | s₀ y ≠ 0} ∩ {y | t i₀ y ≠ 0}) ∩ (chartAt ℂ (a α)).target) :=
      Set.inter_comm _ _ ▸     (chartAt ℂ (a α)).continuousOn_invFun.isOpen_inter_preimage
            (chartAt ℂ (a α)).open_target
            ((isOpen_section_ne_zero ℂ L s₀).inter (isOpen_section_ne_zero ℂ L (t i₀)))
        have hm : z₀ ∈ (chartAt ℂ (a α)).symm ⁻¹'
            ({y | s₀ y ≠ 0} ∩ {y | t i₀ y ≠ 0}) ∩ (chartAt ℂ (a α)).target :=
          ⟨by change s₀ ((chartAt ℂ (a α)).symm z₀) ≠ 0 ∧ t i₀ ((chartAt ℂ (a α)).symm z₀) ≠ 0
              rw [(chartAt ℂ (a α)).left_inv (mem_chart_source ℂ (a α))]
              exact ⟨hs₀ne α, hti₀⟩,
            (chartAt ℂ (a α)).map_source (mem_chart_source ℂ (a α))⟩
        filter_upwards [ho.mem_nhds hm] with z ⟨⟨hzs, hzt⟩, _⟩
        set y := (chartAt ℂ (a α)).symm z
        have hpy := congrFun (hpeq y i₀ hzt) j
        simp only [g, Function.comp_apply]
        change projAffineChart b i₀ (kodairaMap ℂ L hbp) y j = _
        rw [hpy]
        simp only [sectionRatio]
        exact (div_div_div_cancel_right₀ (mt (sectionEvalDual_eq_zero_iff ℂ L y s₀).mp hzs)
          (sectionEvalDual ℂ L y (t j)) (sectionEvalDual ℂ L y (t i₀))).symm
      exact (hdiv.congr_of_eventuallyEq hev).deriv
    have hgd : HasDerivAt g 0 z₀ := hasDerivAt_pi.mpr fun j => by
      have hcm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤ (fun z => g z j) z₀ := by
        have hpj : ContMDiffAt 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, ℂ) ⊤ (fun w : Fin k → ℂ => w j)
            (projAffineChart b i₀ f (a α)) :=
          contMDiffAt_iff_contDiffAt.mpr (contDiff_apply ℂ ℂ j).contDiffAt
        have hsymm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤ (chartAt ℂ (a α)).symm z₀ :=
          (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ))).contMDiffAt ((chartAt ℂ (a α)).open_target.mem_nhds ((chartAt ℂ (a α)).map_source (mem_chart_source ℂ (a α))))
        have hpt : (chartAt ℂ (a α)).symm z₀ = a α :=
          (chartAt ℂ (a α)).left_inv (mem_chart_source ℂ (a α))
        have hc1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤
            ((fun w : Fin k → ℂ => w j) ∘ projAffineChart b i₀ f) ((chartAt ℂ (a α)).symm z₀) :=
          hpt.symm ▸ hpj.comp (a α) hcmd
        exact hc1.comp z₀ hsymm
      have hd := (contMDiffAt_iff_contDiffAt.mp hcm).differentiableAt (by simp) |>.hasDerivAt
      have hgz : deriv (fun z => g z j) z₀ = 0 := hg_zero j
      exact (hgz ▸ hd : HasDerivAt (fun z => g z j) 0 z₀)
    have hmf0 : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin k → ℂ) g z₀ = 0 := by
      rw [mfderiv_eq_fderiv, hgd.hasFDerivAt.fderiv]
      ext j; simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_zero, Pi.zero_apply]; rfl
    have hsymm_cd : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤ (chartAt ℂ (a α)).symm z₀ :=
      (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ))).contMDiffAt ((chartAt ℂ (a α)).open_target.mem_nhds
        ((chartAt ℂ (a α)).map_source (mem_chart_source ℂ (a α))))
    have hsymm_md : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ (a α)).symm z₀ :=
      hsymm_cd.mdifferentiableAt (by simp)
    have hpt : (chartAt ℂ (a α)).symm z₀ = a α :=
      (chartAt ℂ (a α)).left_inv (mem_chart_source ℂ (a α))
    have hcomp := mfderiv_comp (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, ℂ)) (I'' := 𝓘(ℂ, Fin k → ℂ)) z₀
      (show MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin k → ℂ) (projAffineChart b i₀ f)
        ((chartAt ℂ (a α)).symm z₀) from hpt.symm ▸ hcmd.mdifferentiableAt (by simp)) hsymm_md
    change mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin k → ℂ) g z₀ = _ at hcomp
    rw [hmf0] at hcomp
    -- `mfderiv (chartAt ℂ (a α)).symm z₀` is invertible (left inverse `chartAt ℂ (a α)`)!
    have hch_cd : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤ (chartAt ℂ (a α)) (a α) :=
      (contMDiffOn_chart (I := 𝓘(ℂ, ℂ))).contMDiffAt
        ((chartAt ℂ (a α)).open_source.mem_nhds (mem_chart_source ℂ (a α)))
    have hch_comp := mfderiv_comp (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, ℂ)) (I'' := 𝓘(ℂ, ℂ)) z₀
      (show MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ (a α)) ((chartAt ℂ (a α)).symm z₀) from
        hpt.symm ▸ hch_cd.mdifferentiableAt (by simp)) hsymm_md
    have hid : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ (a α) ∘ (chartAt ℂ (a α)).symm) z₀ =
        ContinuousLinearMap.id ℂ _ := by
      have hev : chartAt ℂ (a α) ∘ (chartAt ℂ (a α)).symm =ᶠ[𝓝 z₀] id := by
        filter_upwards [(chartAt ℂ (a α)).open_target.mem_nhds
          ((chartAt ℂ (a α)).map_source (mem_chart_source ℂ (a α)))] with z hz
        exact (chartAt ℂ (a α)).right_inv hz
      rw [Filter.EventuallyEq.mfderiv_eq hev, mfderiv_id]
    rw [hid] at hch_comp
    have hv_ne : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ (a α)).symm z₀ (1 : ℂ) ≠ 0 := fun h0 => by
      have := DFunLike.congr_fun hch_comp (1 : ℂ)
      change (1 : ℂ) = (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ (a α)) ((chartAt ℂ (a α)).symm z₀))
        ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ (a α)).symm z₀) (1 : ℂ)) at this
      rw [h0, map_zero] at this
      exact one_ne_zero (α := ℂ) this
    have happ : (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin k → ℂ) (projAffineChart b i₀ f)
        ((chartAt ℂ (a α)).symm z₀))
        ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ (a α)).symm z₀) (1 : ℂ)) = 0 :=
      (DFunLike.congr_fun hcomp (1 : ℂ)).symm
    have hinj' : Function.Injective (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin k → ℂ) (projAffineChart b i₀ f)
        ((chartAt ℂ (a α)).symm z₀)) := hpt.symm ▸ hinj
    exact hv_ne (hinj' (happ.trans (map_zero _).symm))
  -- Step 3: choose `s₁` outside all `ker (jetMap α)` and `ker (sepMap p)` simultaneously!
  let Hall : Sum (Fin m) {p : Fin m × Fin m // p.1 ≠ p.2} → Submodule ℂ V :=
    Sum.elim (fun α => LinearMap.ker (jetMap α)) (fun p => LinearMap.ker (sepMap p))
  obtain ⟨s₁, hs₁⟩ := exists_not_mem_subspaces Hall
    (fun idx => Sum.casesOn idx hjet_ne hsep_ne)
  refine ⟨s₀, s₁, hs₀ne, fun α β he => ?_, fun α => hs₁ (Sum.inl α)⟩
  by_contra hne
  apply hs₁ (Sum.inr ⟨⟨α, β⟩, hne⟩)
  simp only [Hall, Sum.elim_inr, LinearMap.mem_ker, sepMap, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, sub_eq_zero]
  simpa [sectionRatio, div_eq_inv_mul] using he

/-- `s^{\boxtimes d}` descended to a global holomorphic section of `SL`. -/
private noncomputable def powSection {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ⊤ X] (L : X → Type*) [∀ x, TopologicalSpace (L x)]
    [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] {d : ℕ} [ChartedSpace (Fin d → ℂ) (SymProd X d)]
    (SL : SymProd X d → Type*) [∀ p, TopologicalSpace (SL p)]
    [∀ p, AddCommGroup (SL p)] [∀ p, Module ℂ (SL p)]
    [TopologicalSpace (TotalSpace ℂ SL)] [FiberBundle ℂ SL] [VectorBundle ℂ ℂ SL]
    (φ : ∀ x : Fin d → X, SL (symQuot d x) ≃ₗ[ℂ] PiTensorProduct ℂ (fun i : Fin d => L (x i)))
    (hφeq : ∀ (x : Fin d → X) (σ : Equiv.Perm (Fin d)) (v : SL (symQuot d x)),
      φ (x ∘ σ) (Eq.rec (motive := fun p _ => SL p) v
        (@Quotient.sound _ (symPermSetoid X d) x (x ∘ σ) ⟨σ, rfl⟩)) =
        PiTensorProduct.reindex ℂ (fun i : Fin d => L (x i)) σ.symm (φ x v))
    (hφhol : ∀ U : Set (SymProd X d), IsOpen U → ∀ s : ∀ p : SymProd X d, SL p,
      ContMDiffOn 𝓘(ℂ, Fin d → ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ⊤
        (fun p => TotalSpace.mk' ℂ p (s p)) U ↔
        IsBoxHolomorphicOn L (symQuot d ⁻¹' U) (fun x => φ x (s (symQuot d x))))
    (s : ContMDiffSection 𝓘(ℂ, ℂ) ℂ ⊤ L) :
    ContMDiffSection 𝓘(ℂ, Fin d → ℂ) ℂ ⊤ SL :=
  descendSection L SL φ hφeq hφhol (fun x => PiTensorProduct.tprod ℂ fun i => s (x i))
    (fun _ σ => by rw [PiTensorProduct.reindex_tprod]; rfl)
    (pureBox_holomorphic L fun _ => s)

private theorem descendSection_apply_phi {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (L : X → Type*) [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)]
    [∀ x, Module ℂ (L x)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] {d : ℕ} [ChartedSpace (Fin d → ℂ) (SymProd X d)]
    (SL : SymProd X d → Type*) [∀ p, TopologicalSpace (SL p)]
    [∀ p, AddCommGroup (SL p)] [∀ p, Module ℂ (SL p)]
    [TopologicalSpace (TotalSpace ℂ SL)] [FiberBundle ℂ SL] [VectorBundle ℂ ℂ SL]
    (φ : ∀ x : Fin d → X, SL (symQuot d x) ≃ₗ[ℂ] PiTensorProduct ℂ (fun i : Fin d => L (x i)))
    (hφeq : ∀ (x : Fin d → X) (σ : Equiv.Perm (Fin d)) (v : SL (symQuot d x)),
      φ (x ∘ σ) (Eq.rec (motive := fun p _ => SL p) v
        (@Quotient.sound _ (symPermSetoid X d) x (x ∘ σ) ⟨σ, rfl⟩)) =
        PiTensorProduct.reindex ℂ (fun i : Fin d => L (x i)) σ.symm (φ x v))
    (hφhol : ∀ U : Set (SymProd X d), IsOpen U → ∀ s : ∀ p : SymProd X d, SL p,
      ContMDiffOn 𝓘(ℂ, Fin d → ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ⊤
        (fun p => TotalSpace.mk' ℂ p (s p)) U ↔
        IsBoxHolomorphicOn L (symQuot d ⁻¹' U) (fun x => φ x (s (symQuot d x))))
    (S : ∀ x : Fin d → X, PiTensorProduct ℂ (fun i : Fin d => L (x i)))
    (hSsym : ∀ (x : Fin d → X) (σ : Equiv.Perm (Fin d)),
      S (x ∘ σ) = PiTensorProduct.reindex ℂ (fun i : Fin d => L (x i)) σ.symm (S x))
    (hShol : IsBoxHolomorphicOn L Set.univ S) (x : Fin d → X) :
    φ x (descendSection L SL φ hφeq hφhol S hSsym hShol (symQuot d x)) = S x := by
  have hgen : ∀ (y : Fin d → X) (h : symQuot d y = symQuot d x),
      φ x (Eq.rec (motive := fun q _ => SL q) ((φ y).symm (S y)) h) = S x := by
    intro y h
    obtain ⟨σ, hσ⟩ := Quotient.exact (s := symPermSetoid X d) h
    subst hσ
    rw [hφeq y σ, LinearEquiv.apply_symm_apply, hSsym y σ]
  exact hgen (Quotient.out (symQuot d x)) (Quotient.out_eq (symQuot d x))

private theorem boxCoord_diag_eq_zero_iff {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (L : X → Type*) [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)]
    [∀ x, Module ℂ (L x)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] {d : ℕ} [ChartedSpace (Fin d → ℂ) (SymProd X d)]
    (SL : SymProd X d → Type*) [∀ p, TopologicalSpace (SL p)]
    [∀ p, AddCommGroup (SL p)] [∀ p, Module ℂ (SL p)]
    [TopologicalSpace (TotalSpace ℂ SL)] [FiberBundle ℂ SL] [VectorBundle ℂ ℂ SL]
    (φ : ∀ x : Fin d → X, SL (symQuot d x) ≃ₗ[ℂ] PiTensorProduct ℂ (fun i : Fin d => L (x i)))
    (x : Fin d → X) (v : SL (symQuot d x)) :
    boxTrivEquiv L (fun i => mem_baseSet_trivializationAt ℂ L (x i)) (φ x v) = 0 ↔ v = 0 :=
  ((φ x).trans (boxTrivEquiv L fun i => mem_baseSet_trivializationAt ℂ L (x i))).map_eq_zero_iff

private theorem powSection_eq_zero_iff {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ⊤ X] (L : X → Type*) [∀ x, TopologicalSpace (L x)]
    [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] {d : ℕ} [ChartedSpace (Fin d → ℂ) (SymProd X d)]
    (SL : SymProd X d → Type*) [∀ p, TopologicalSpace (SL p)]
    [∀ p, AddCommGroup (SL p)] [∀ p, Module ℂ (SL p)]
    [TopologicalSpace (TotalSpace ℂ SL)] [FiberBundle ℂ SL] [VectorBundle ℂ ℂ SL]
    (φ : ∀ x : Fin d → X, SL (symQuot d x) ≃ₗ[ℂ] PiTensorProduct ℂ (fun i : Fin d => L (x i)))
    (hφeq : ∀ (x : Fin d → X) (σ : Equiv.Perm (Fin d)) (v : SL (symQuot d x)),
      φ (x ∘ σ) (Eq.rec (motive := fun p _ => SL p) v
        (@Quotient.sound _ (symPermSetoid X d) x (x ∘ σ) ⟨σ, rfl⟩)) =
        PiTensorProduct.reindex ℂ (fun i : Fin d => L (x i)) σ.symm (φ x v))
    (hφhol : ∀ U : Set (SymProd X d), IsOpen U → ∀ s : ∀ p : SymProd X d, SL p,
      ContMDiffOn 𝓘(ℂ, Fin d → ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ⊤
        (fun p => TotalSpace.mk' ℂ p (s p)) U ↔
        IsBoxHolomorphicOn L (symQuot d ⁻¹' U) (fun x => φ x (s (symQuot d x))))
    (s : ContMDiffSection 𝓘(ℂ, ℂ) ℂ ⊤ L) (x : Fin d → X) :
    powSection L SL φ hφeq hφhol s (symQuot d x) = 0 ↔ ∃ i : Fin d, s (x i) = 0 := by
  rw [← boxCoord_diag_eq_zero_iff L SL φ x, powSection, descendSection_apply_phi]
  have hev : boxTrivEquiv L (fun i => mem_baseSet_trivializationAt ℂ L (x i))
      (PiTensorProduct.tprod ℂ fun i => s (x i)) =
      ∏ i : Fin d, ((trivializationAt ℂ L (x i)).linearEquivAt ℂ (x i)
        (mem_baseSet_trivializationAt ℂ L (x i))) (s (x i)) := by
    simp [boxTrivEquiv, boxScalarMap, PiTensorProduct.map_tprod]
  rw [hev]
  simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, LinearEquiv.map_eq_zero_iff]

/-- Symmetrized external tensor product `∑_{π ∈ S_d} s_{π(1)} ⊠ ⋯ ⊠ s_{π(d)}` descended to `SL`. -/
private noncomputable def symmetrizedSection {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ⊤ X] (L : X → Type*) [∀ x, TopologicalSpace (L x)]
    [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] {d : ℕ} [ChartedSpace (Fin d → ℂ) (SymProd X d)]
    (SL : SymProd X d → Type*) [∀ p, TopologicalSpace (SL p)]
    [∀ p, AddCommGroup (SL p)] [∀ p, Module ℂ (SL p)]
    [TopologicalSpace (TotalSpace ℂ SL)] [FiberBundle ℂ SL] [VectorBundle ℂ ℂ SL]
    (φ : ∀ x : Fin d → X, SL (symQuot d x) ≃ₗ[ℂ] PiTensorProduct ℂ (fun i : Fin d => L (x i)))
    (hφeq : ∀ (x : Fin d → X) (σ : Equiv.Perm (Fin d)) (v : SL (symQuot d x)),
      φ (x ∘ σ) (Eq.rec (motive := fun p _ => SL p) v
        (@Quotient.sound _ (symPermSetoid X d) x (x ∘ σ) ⟨σ, rfl⟩)) =
        PiTensorProduct.reindex ℂ (fun i : Fin d => L (x i)) σ.symm (φ x v))
    (hφhol : ∀ U : Set (SymProd X d), IsOpen U → ∀ s : ∀ p : SymProd X d, SL p,
      ContMDiffOn 𝓘(ℂ, Fin d → ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ⊤
        (fun p => TotalSpace.mk' ℂ p (s p)) U ↔
        IsBoxHolomorphicOn L (symQuot d ⁻¹' U) (fun x => φ x (s (symQuot d x))))
    (f : Fin d → ContMDiffSection 𝓘(ℂ, ℂ) ℂ ⊤ L) :
    ContMDiffSection 𝓘(ℂ, Fin d → ℂ) ℂ ⊤ SL :=
  descendSection L SL φ hφeq hφhol
    (fun x => ∑ pe : Equiv.Perm (Fin d), PiTensorProduct.tprod ℂ fun i => f (pe i) (x i))
    (fun x σ => by
      rw [map_sum]
      conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight σ.symm)
        (fun pe : Equiv.Perm (Fin d) =>
          (PiTensorProduct.reindex ℂ (fun i => L (x i)) σ.symm)
            (PiTensorProduct.tprod ℂ fun i => f (pe i) (x i)))]
      refine Finset.sum_congr rfl fun pe _ => ?_
      rw [PiTensorProduct.reindex_tprod]
      exact congrArg (PiTensorProduct.tprod ℂ) (funext fun i => by
        have hm : Equiv.mulRight σ.symm pe = pe * σ.symm := rfl
        dsimp only [Function.comp_apply, Equiv.symm_symm]
        rw [hm, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]))
    (fun x₀ _ _ hx => by
      rcases hx
      have heq : (fun w : Fin d → ℂ =>
          boxTensorCoord L x₀ (fun x => ∑ pe : Equiv.Perm (Fin d),
            PiTensorProduct.tprod ℂ fun i => f (pe i) (x i))
            (fun i => (chartAt ℂ (x₀ i)).symm (w i))) =
          fun w => ∑ pe : Equiv.Perm (Fin d),
            boxTensorCoord L x₀ (fun x => PiTensorProduct.tprod ℂ fun i => f (pe i) (x i))
              (fun i => (chartAt ℂ (x₀ i)).symm (w i)) := by
        ext w; simp [boxTensorCoord, map_sum]
      rw [heq]
      exact ContDiffAt.sum fun pe _ => pureBox_holomorphic L (fun i => f (pe i)) x₀ trivial x₀ rfl)

/-- Elementary symmetric holomorphic sections `vietaSection ... s₀ s₁ q ∈ H^0(Sym^d X, SL)` whose
ratios against `powSection ... s₀` compute `vieta ((s₁ / s₀) ∘ x) q`. -/
private noncomputable def vietaSection {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ⊤ X] (L : X → Type*) [∀ x, TopologicalSpace (L x)]
    [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] {d : ℕ} [ChartedSpace (Fin d → ℂ) (SymProd X d)]
    (SL : SymProd X d → Type*) [∀ p, TopologicalSpace (SL p)]
    [∀ p, AddCommGroup (SL p)] [∀ p, Module ℂ (SL p)]
    [TopologicalSpace (TotalSpace ℂ SL)] [FiberBundle ℂ SL] [VectorBundle ℂ ℂ SL]
    (φ : ∀ x : Fin d → X, SL (symQuot d x) ≃ₗ[ℂ] PiTensorProduct ℂ (fun i : Fin d => L (x i)))
    (hφeq : ∀ (x : Fin d → X) (σ : Equiv.Perm (Fin d)) (v : SL (symQuot d x)),
      φ (x ∘ σ) (Eq.rec (motive := fun p _ => SL p) v
        (@Quotient.sound _ (symPermSetoid X d) x (x ∘ σ) ⟨σ, rfl⟩)) =
        PiTensorProduct.reindex ℂ (fun i : Fin d => L (x i)) σ.symm (φ x v))
    (hφhol : ∀ U : Set (SymProd X d), IsOpen U → ∀ s : ∀ p : SymProd X d, SL p,
      ContMDiffOn 𝓘(ℂ, Fin d → ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ⊤
        (fun p => TotalSpace.mk' ℂ p (s p)) U ↔
        IsBoxHolomorphicOn L (symQuot d ⁻¹' U) (fun x => φ x (s (symQuot d x))))
    (s₀ s₁ : ContMDiffSection 𝓘(ℂ, ℂ) ℂ ⊤ L) (q : Fin d) :
    ContMDiffSection 𝓘(ℂ, Fin d → ℂ) ℂ ⊤ SL :=
  descendSection L SL φ hφeq hφhol
    (fun x => ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard q.1,
      (-1 : ℂ) ^ (d - q.1) •
        PiTensorProduct.tprod ℂ fun i => if i ∈ A then s₀ (x i) else s₁ (x i))
    (fun x σ => by
      rw [map_sum]
      refine Finset.sum_bij (fun A _ => A.map σ.toEmbedding)
        (fun A hA => by
          rw [Finset.mem_powersetCard] at hA ⊢
          exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hA.2]⟩)
        (fun A₁ _ A₂ _ h => Finset.map_injective σ.toEmbedding h)
        (fun B hB => ⟨B.map σ.symm.toEmbedding,
          by rw [Finset.mem_powersetCard] at hB ⊢
             exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hB.2]⟩,
          by ext i; simp⟩)
        (fun A _ => by
          rw [map_smul, PiTensorProduct.reindex_tprod]
          exact congrArg _ (congrArg (PiTensorProduct.tprod ℂ) (funext fun i => by simp))))
    (fun x₀ _ _ hx => by
      rcases hx
      have heq : (fun w : Fin d → ℂ =>
          boxTensorCoord L x₀
            (fun x => ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard q.1,
              (-1 : ℂ) ^ (d - q.1) •
                PiTensorProduct.tprod ℂ fun i => if i ∈ A then s₀ (x i) else s₁ (x i))
            (fun i => (chartAt ℂ (x₀ i)).symm (w i))) =
          fun w => ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard q.1,
            (-1 : ℂ) ^ (d - q.1) *
              boxTensorCoord L x₀
                (fun x => PiTensorProduct.tprod ℂ fun i => (if i ∈ A then s₀ else s₁) (x i))
                (fun i => (chartAt ℂ (x₀ i)).symm (w i)) := by
        ext w
        simp only [boxTensorCoord, map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun A _ => ?_
        refine congrArg _ (congrArg _ (congrArg _ (congrArg (PiTensorProduct.tprod ℂ)
          (funext fun i => by split_ifs <;> rfl))))
      rw [heq]
      exact ContDiffAt.sum fun A _ => contDiffAt_const.mul
        (pureBox_holomorphic L (fun i => if i ∈ A then s₀ else s₁) x₀ trivial x₀ rfl))

private theorem sectionRatio_vietaSection {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ⊤ X] (L : X → Type*) [∀ x, TopologicalSpace (L x)]
    [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] {d : ℕ} [ChartedSpace (Fin d → ℂ) (SymProd X d)]
    (SL : SymProd X d → Type*) [∀ p, TopologicalSpace (SL p)]
    [∀ p, AddCommGroup (SL p)] [∀ p, Module ℂ (SL p)]
    [TopologicalSpace (TotalSpace ℂ SL)] [FiberBundle ℂ SL] [VectorBundle ℂ ℂ SL]
    (φ : ∀ x : Fin d → X, SL (symQuot d x) ≃ₗ[ℂ] PiTensorProduct ℂ (fun i : Fin d => L (x i)))
    (hφeq : ∀ (x : Fin d → X) (σ : Equiv.Perm (Fin d)) (v : SL (symQuot d x)),
      φ (x ∘ σ) (Eq.rec (motive := fun p _ => SL p) v
        (@Quotient.sound _ (symPermSetoid X d) x (x ∘ σ) ⟨σ, rfl⟩)) =
        PiTensorProduct.reindex ℂ (fun i : Fin d => L (x i)) σ.symm (φ x v))
    (hφhol : ∀ U : Set (SymProd X d), IsOpen U → ∀ s : ∀ p : SymProd X d, SL p,
      ContMDiffOn 𝓘(ℂ, Fin d → ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ⊤
        (fun p => TotalSpace.mk' ℂ p (s p)) U ↔
        IsBoxHolomorphicOn L (symQuot d ⁻¹' U) (fun x => φ x (s (symQuot d x))))
    (s₀ s₁ : ContMDiffSection 𝓘(ℂ, ℂ) ℂ ⊤ L) {x : Fin d → X} (hx : ∀ i, s₀ (x i) ≠ 0)
    (q : Fin d) :
    sectionRatio (Fin d → ℂ) SL (vietaSection L SL φ hφeq hφhol s₀ s₁ q)
      (powSection L SL φ hφeq hφhol s₀) (symQuot d x) =
      vieta (fun i => sectionRatio ℂ L s₁ s₀ (x i)) q := by
  have hpow : powSection L SL φ hφeq hφhol s₀ (symQuot d x) ≠ 0 := by
    intro h0; obtain ⟨i, hi⟩ := (powSection_eq_zero_iff L SL φ hφeq hφhol s₀ x).mp h0
    exact hx i hi
  let α : SL (symQuot d x) ≃ₗ[ℂ] ℂ :=
    (φ x).trans (boxTrivEquiv L fun i => mem_baseSet_trivializationAt ℂ L (x i))
  rw [sectionRatio_eq_of_linearEquiv (Fin d → ℂ) SL _ _ hpow α]
  have hc0 : ∀ i, sectionEvalDual ℂ L (x i) s₀ ≠ 0 := fun i =>
    mt (sectionEvalDual_eq_zero_iff ℂ L (x i) s₀).mp (hx i)
  have hden : α (powSection L SL φ hφeq hφhol s₀ (symQuot d x)) =
      ∏ i : Fin d, sectionEvalDual ℂ L (x i) s₀ := by
    simp only [α, powSection, LinearEquiv.trans_apply, descendSection_apply_phi, boxTrivEquiv,
      PiTensorProduct.map_tprod, LinearEquiv.coe_coe,
      boxScalarMap, LinearEquiv.coe_mk, PiTensorProduct.lift.tprod,
      MultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one]; rfl
  have hnum : α (vietaSection L SL φ hφeq hφhol s₀ s₁ q (symQuot d x)) =
      (∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard q.1,
        (-1 : ℂ) ^ (d - q.1) *
          ∏ i ∈ Finset.univ \ A, sectionRatio ℂ L s₁ s₀ (x i)) *
      ∏ i : Fin d, sectionEvalDual ℂ L (x i) s₀ := by
    have hdp : φ x (vietaSection L SL φ hφeq hφhol s₀ s₁ q (symQuot d x)) =
        ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard q.1,
          ((-1 : ℂ) ^ (d - q.1)) • PiTensorProduct.tprod ℂ
            (fun i => if i ∈ A then s₀ (x i) else s₁ (x i)) :=
      descendSection_apply_phi L SL φ hφeq hφhol _ _ _ x
    have hbt : ∀ A : Finset (Fin d),
        boxTrivEquiv L (fun i : Fin d => mem_baseSet_trivializationAt ℂ L (x i))
          (PiTensorProduct.tprod ℂ fun i => if i ∈ A then s₀ (x i) else s₁ (x i)) =
          ∏ i : Fin d, ((trivializationAt ℂ L (x i)).linearEquivAt ℂ (x i)
            (mem_baseSet_trivializationAt ℂ L (x i)))
            (if i ∈ A then s₀ (x i) else s₁ (x i)) := fun A => by
      simp [boxTrivEquiv, boxScalarMap]
    dsimp only [α]
    rw [LinearEquiv.trans_apply, hdp, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [map_smul, smul_eq_mul, hbt A, mul_assoc]; congr 1
    have hsplit_lhs : (∏ i : Fin d, ((trivializationAt ℂ L (x i)).linearEquivAt ℂ (x i)
          (mem_baseSet_trivializationAt ℂ L (x i)))
          (if i ∈ A then s₀ (x i) else s₁ (x i))) =
        (∏ i ∈ Finset.univ \ A, ((trivializationAt ℂ L (x i)).linearEquivAt ℂ (x i)
          (mem_baseSet_trivializationAt ℂ L (x i))) (s₁ (x i))) *
        (∏ i ∈ A, sectionEvalDual ℂ L (x i) s₀) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ A)]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        rw [if_neg (Finset.mem_sdiff.mp hi).2]
      · refine Finset.prod_congr rfl fun i hi => ?_
        rw [if_pos hi]; rfl
    have hsplit_rhs : (∏ i ∈ Finset.univ \ A, sectionRatio ℂ L s₁ s₀ (x i)) *
          (∏ i : Fin d, sectionEvalDual ℂ L (x i) s₀) =
        (∏ i ∈ Finset.univ \ A, sectionRatio ℂ L s₁ s₀ (x i) * sectionEvalDual ℂ L (x i) s₀) *
        (∏ i ∈ A, sectionEvalDual ℂ L (x i) s₀) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ A), ← mul_assoc, ← Finset.prod_mul_distrib]
    rw [hsplit_lhs, hsplit_rhs]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [sectionRatio, div_mul_cancel₀ _ (hc0 i)]; rfl
  rw [hnum, hden, mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.mpr fun i _ => hc0 i)]
  -- Match the elementary symmetric expansion of `∏ i : Fin d, (X - C (r i))`!
  set r : Fin d → ℂ := fun i => sectionRatio ℂ L s₁ s₀ (x i)
  have hexp : (∏ i : Fin d, (Polynomial.X - C (r i))) =
      ∑ A : Finset (Fin d),
        C ((-1 : ℂ) ^ (d - A.card) * ∏ i ∈ Finset.univ \ A, r i) * Polynomial.X ^ A.card := by
    have h1 := Finset.prod_add (fun _ : Fin d => (Polynomial.X : ℂ[X])) (fun i => -C (r i)) Finset.univ
    simp only [← sub_eq_add_neg] at h1
    rw [h1, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hp1 : ∏ _i ∈ A, (Polynomial.X : ℂ[X]) = Polynomial.X ^ A.card := by simp
    have hp2 : ∏ i ∈ Finset.univ \ A, (-C (r i) : ℂ[X]) =
        C ((-1 : ℂ) ^ (d - A.card) * ∏ i ∈ Finset.univ \ A, r i) := by
      have : ∀ i : Fin d, (-C (r i) : ℂ[X]) = C (-1 * r i) := fun i => by simp
      simp_rw [this, ← map_prod, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
    rw [hp1, hp2, mul_comm]
  simp only [vieta, tuplePoly, hexp, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite,
    mul_one, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (by ext A; simp [Finset.mem_powersetCard, eq_comm])
    fun A hA => by rw [(Finset.mem_filter.mp hA).2]

/-- Projective space `ℙ(W)` over a finite-dimensional `ℂ`-vector space `W` (with its canonical
quotient topology from `moduleTopology ℂ W`) is Hausdorff. -/
private theorem projectivization_t2 {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] :
    @T2Space (Projectivization ℂ W)
      (@instTopologicalSpaceQuotient _ (projectivizationSetoid ℂ W)
        (@instTopologicalSpaceSubtype W (· ≠ 0) (moduleTopology ℂ W))) := by
  let _ : TopologicalSpace W := moduleTopology ℂ W
  have : IsModuleTopology ℂ W := ⟨rfl⟩
  have : ContinuousAdd W := IsModuleTopology.toContinuousAdd ℂ W
  let _ : TopologicalSpace (Projectivization ℂ W) :=
    @instTopologicalSpaceQuotient _ (projectivizationSetoid ℂ W)
      (@instTopologicalSpaceSubtype W (· ≠ 0) (moduleTopology ℂ W))
  let k := Module.finrank ℂ W
  let b := Module.finBasis ℂ W
  let eL : W ≃ₗ[ℂ] (Fin k → ℂ) := b.repr.trans (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin k))
  let e : W ≃L[ℂ] (Fin k → ℂ) := ContinuousLinearEquiv.mk eL
    (IsModuleTopology.continuous_of_linearMap eL.toLinearMap)
    (IsModuleTopology.continuous_of_linearMap eL.symm.toLinearMap)
  refine ⟨fun p₁ p₂ hne => ?_⟩
  obtain ⟨u, rfl⟩ := Quotient.exists_rep p₁
  obtain ⟨v, rfl⟩ := Quotient.exists_rep p₂
  change Projectivization.mk ℂ u.1 u.2 ≠ Projectivization.mk ℂ v.1 v.2 at hne
  have heu : e u ≠ 0 := mt e.map_eq_zero_iff.mp u.2
  have hnu_pos : 0 < ∑ j : Fin k, ‖e u j‖ ^ 2 := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, e u j₀ ≠ 0 := by
      by_contra h; push Not at h; exact heu (funext h)
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, by positivity⟩
  let raw : {w : W // w ≠ 0} → ℝ := fun w =>
    (∑ i : Fin k, ∑ j : Fin k, ‖e w.1 i * e u j - e w.1 j * e u i‖ ^ 2) /
      ((∑ i : Fin k, ‖e w.1 i‖ ^ 2) * (∑ j : Fin k, ‖e u j‖ ^ 2))
  have hraw_inv : ∀ (a b : {w : W // w ≠ 0}),
      (projectivizationSetoid ℂ W).r a b → raw a = raw b := fun a b ⟨c, hc⟩ => by
    have ha : a.1 = (c : ℂ) • b.1 := hc.symm
    have hcn : ‖(c : ℂ)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr c.ne_zero)
    have hnum : (∑ i : Fin k, ∑ j : Fin k, ‖e a.1 i * e u j - e a.1 j * e u i‖ ^ 2) =
        ‖(c : ℂ)‖ ^ 2 * ∑ i : Fin k, ∑ j : Fin k, ‖e b.1 i * e u j - e b.1 j * e u i‖ ^ 2 := by
      simp only [ha, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show (c : ℂ) * e b.1 i * e u j - (c : ℂ) * e b.1 j * e u i =
        (c : ℂ) * (e b.1 i * e u j - e b.1 j * e u i) by ring, norm_mul, mul_pow]
    have hden : (∑ i : Fin k, ‖e a.1 i‖ ^ 2) * (∑ j : Fin k, ‖e u j‖ ^ 2) =
        ‖(c : ℂ)‖ ^ 2 * ((∑ i : Fin k, ‖e b.1 i‖ ^ 2) * (∑ j : Fin k, ‖e u j‖ ^ 2)) := by
      rw [← mul_assoc]; congr 1
      simp only [ha, map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
    simp only [raw, hnum, hden, mul_div_mul_left _ _ hcn]
  have hraw_cont : Continuous raw := by
    have hew : ∀ i : Fin k, Continuous (fun w : {w : W // w ≠ 0} => e w.1 i) := fun i =>
      (continuous_apply i).comp (e.continuous.comp continuous_subtype_val)
    refine Continuous.div
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (((hew i).mul continuous_const).sub ((hew j).mul continuous_const)).norm.pow 2)
      ((continuous_finsetSum _ fun i _ => ((hew i).norm.pow 2)).mul continuous_const)
      fun w => mul_ne_zero ?_ hnu_pos.ne'
    have hew0 : e w.1 ≠ 0 := mt e.map_eq_zero_iff.mp w.2
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, e w.1 i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hew0 (funext h)
    exact (Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, by positivity⟩).ne'
  let D : Projectivization ℂ W → ℝ := Quotient.lift raw hraw_inv
  have hD_cont : Continuous D := hraw_cont.quotient_lift hraw_inv
  have hDu : D ⟦u⟧ = 0 := by
    change raw u = 0
    dsimp only [raw]
    have h0 : ∀ i j : Fin k, ‖e u.1 i * e u.1 j - e u.1 j * e u.1 i‖ ^ 2 = 0 := fun i j => by
      rw [mul_comm (e u.1 j), sub_self, norm_zero]; norm_num
    simp_rw [h0, Finset.sum_const_zero, zero_div]
  have hDv : 0 < D ⟦v⟧ := by
    change 0 < raw v
    have hev : e v ≠ 0 := mt e.map_eq_zero_iff.mp v.2
    have hnv_pos : 0 < ∑ i : Fin k, ‖e v i‖ ^ 2 := by
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, e v i₀ ≠ 0 := by
        by_contra h; push Not at h; exact hev (funext h)
      exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, by positivity⟩
    refine div_pos ?_ (mul_pos hnv_pos hnu_pos)
    by_contra hnp
    have h0 : ∑ i : Fin k, ∑ j : Fin k, ‖e v i * e u j - e v j * e u i‖ ^ 2 = 0 :=
      le_antisymm (le_of_not_gt hnp)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hall : ∀ i j : Fin k, e v i * e u j = e v j * e u i := fun i j => by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).mp h0 i (Finset.mem_univ i)
      have hij := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hi j
        (Finset.mem_univ j)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hij))
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, e u j₀ ≠ 0 := by
      by_contra h; push Not at h; exact heu (funext h)
    set c : ℂ := e v j₀ / e u j₀
    have hprop : e v = c • e u := funext fun i => by
      simp only [c, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj₀]
      exact hall i j₀
    have hc0 : c ≠ 0 := fun h => hev (by simp [hprop, h])
    have hv_eq : (v : W) = (Units.mk0 c hc0 : ℂ) • (u : W) :=
      e.injective (by simpa [map_smul] using hprop)
    exact hne ((Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨Units.mk0 c hc0, hv_eq.symm⟩).symm
  set ε := D ⟦v⟧ / 2
  refine ⟨D ⁻¹' Set.Iio ε, D ⁻¹' Set.Ioi ε, isOpen_Iio.preimage hD_cont,
    isOpen_Ioi.preimage hD_cont, ?_, ?_, Set.disjoint_left.mpr fun _ h1 h2 => ?_⟩
  · change D ⟦u⟧ < ε; rw [hDu]; exact half_pos hDv
  · change ε < D ⟦v⟧; exact half_lt_self hDv
  · change D _ < ε at h1; change ε < D _ at h2; linarith

/-- Continuity of `kodairaMap E L hbp` into `(ℙ(H^0(M, L)^*), quotient of moduleTopology)`. -/
private theorem kodairaMap_continuous (E : Type*) {M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ⊤ M]
    (L : M → Type*) [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)]
    [∀ x, Module ℂ (L x)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] [FiniteDimensional ℂ (ContMDiffSection 𝓘(ℂ, E) ℂ ⊤ L)]
    (hbp : IsBasepointFree E L) :
    @Continuous M (Projectivization ℂ (Module.Dual ℂ (ContMDiffSection 𝓘(ℂ, E) ℂ ⊤ L))) _
      (@instTopologicalSpaceQuotient _
        (projectivizationSetoid ℂ (Module.Dual ℂ (ContMDiffSection 𝓘(ℂ, E) ℂ ⊤ L)))
        (@instTopologicalSpaceSubtype _ (· ≠ 0)
          (moduleTopology ℂ (Module.Dual ℂ (ContMDiffSection 𝓘(ℂ, E) ℂ ⊤ L)))))
      (kodairaMap E L hbp) := by
  set V := ContMDiffSection 𝓘(ℂ, E) ℂ ⊤ L
  set W := Module.Dual ℂ V
  let _ : TopologicalSpace W := moduleTopology ℂ W
  have : IsModuleTopology ℂ W := ⟨rfl⟩
  have : ContinuousAdd W := IsModuleTopology.toContinuousAdd ℂ W
  let _ : TopologicalSpace (Projectivization ℂ W) :=
    @instTopologicalSpaceQuotient _ (projectivizationSetoid ℂ W)
      (@instTopologicalSpaceSubtype W (· ≠ 0) (moduleTopology ℂ W))
  let k := Module.finrank ℂ W
  let b := Module.finBasis ℂ W
  obtain ⟨t, hbt, _, _⟩ := projAffineChart_kodaira_eq E L hbp b
  let eL : W ≃ₗ[ℂ] (Fin k → ℂ) := b.repr.trans (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin k))
  let eEquiv : W ≃L[ℂ] (Fin k → ℂ) := ContinuousLinearEquiv.mk eL
    (IsModuleTopology.continuous_of_linearMap eL.toLinearMap)
    (IsModuleTopology.continuous_of_linearMap eL.symm.toLinearMap)
  let e : (Fin k → ℂ) →L[ℂ] W := eEquiv.symm.toContinuousLinearMap
  refine continuous_iff_continuousAt.mpr ?_
  intro x₀
  let raw : M → W := fun x => e (fun j => (trivializationAt ℂ L x₀ ⟨x, t j x⟩).2)
  have hraw_c : ContinuousAt raw x₀ :=
    e.continuous.continuousAt.comp (continuousAt_pi.mpr fun j =>
      ((contMDiffAt_section (s := t j) x₀).mp (t j).contMDiff.contMDiffAt).continuousAt)
  have hraw_eq : ∀ x ∈ (trivializationAt ℂ L x₀).baseSet, ∃ u : ℂˣ,
      raw x = (u : ℂ) • sectionEvalDual E L x ∧ raw x ≠ 0 := fun x hxb => by
    obtain ⟨s, hs⟩ := hbp x
    have hse : sectionEvalDual E L x s ≠ 0 := mt (sectionEvalDual_eq_zero_iff E L x s).mp hs
    let αx := (trivializationAt ℂ L x₀).linearEquivAt ℂ x hxb
    have hαs : αx (s x) ≠ 0 := mt αx.map_eq_zero_iff.mp hs
    set c : ℂ := αx (s x) / sectionEvalDual E L x s
    have hc : c ≠ 0 := div_ne_zero hαs hse
    have hrel : raw x = c • sectionEvalDual E L x := by
      apply b.repr.injective
      ext j
      have hlhs : b.repr (raw x) j = αx (t j x) := by
        change eL (eL.symm (fun i => (trivializationAt ℂ L x₀ ⟨x, t i x⟩).2)) j =
          (trivializationAt ℂ L x₀ ⟨x, t j x⟩).2
        rw [LinearEquiv.apply_symm_apply]
      rw [hlhs, map_smul, Finsupp.smul_apply, hbt, smul_eq_mul]
      by_cases htj : t j x = 0
      · have h0 : sectionEvalDual E L x (t j) = 0 :=
          (sectionEvalDual_eq_zero_iff E L x (t j)).mpr htj
        simp [htj, h0]
      · have h1 := sectionRatio_eq_of_linearEquiv E L (t j) s hs αx
        simp only [sectionRatio] at h1
        have h2 : αx (t j x) = sectionEvalDual E L x (t j) / sectionEvalDual E L x s * αx (s x) :=
          ((eq_div_iff hαs).mp h1).symm
        rw [h2]; simp only [c]; ring
    refine ⟨Units.mk0 c hc, hrel, fun h0 => ?_⟩
    have := LinearMap.congr_fun (hrel.symm.trans h0) s
    exact mul_ne_zero hc hse (by simpa using this)
  have hraw0 : raw x₀ ≠ 0 := (hraw_eq x₀ (mem_baseSet_trivializationAt ℂ L x₀)).choose_spec.2
  classical
  let sub : M → {w : W // w ≠ 0} := fun x =>
    if h : raw x ≠ 0 then ⟨raw x, h⟩ else ⟨raw x₀, hraw0⟩
  have hsub_c : ContinuousAt sub x₀ := by
    refine Topology.IsInducing.subtypeVal.continuousAt_iff.mpr ?_
    refine hraw_c.congr_of_eventuallyEq ?_
    have ho : IsOpen {w : W | w ≠ 0} := by
      have : {w : W | w ≠ 0} = eEquiv ⁻¹' {v : Fin k → ℂ | v ≠ 0} := by ext w; simp
      rw [this]
      exact (isOpen_ne_fun continuous_id continuous_const).preimage eEquiv.continuous
    filter_upwards [hraw_c.preimage_mem_nhds (ho.mem_nhds hraw0)] with x (hx : raw x ≠ 0)
    change (sub x).1 = raw x; simp [sub, hx]
  have hproj : ContinuousAt (fun x => Quotient.mk (projectivizationSetoid ℂ W) (sub x)) x₀ :=
    continuous_quot_mk.continuousAt.comp hsub_c
  refine hproj.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt ℂ L x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt ℂ L x₀)] with x hxb
  obtain ⟨u, hrel, hne⟩ := hraw_eq x hxb
  have hsubx : sub x = ⟨raw x, hne⟩ := dif_pos hne
  change kodairaMap E L hbp x = Projectivization.mk ℂ (sub x).1 (sub x).2
  rw [hsubx]
  exact ((Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨u, hrel.symm⟩).symm

/-- **Question 1 (affirmative)**: `Sym^d(L)` is very ample for every `d ≥ 1` and every very ample
holomorphic line bundle `L` on a compact Hausdorff complex curve `X`. -/
private theorem symLineBundle_isVeryAmple {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [Nonempty X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ⊤ X]
    (L : X → Type*) [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)]
    [∀ x, Module ℂ (L x)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] [ContMDiffVectorBundle ⊤ ℂ L 𝓘(ℂ, ℂ)] (hVA : IsVeryAmple ℂ L)
    (d : ℕ) [ChartedSpace (Fin d → ℂ) (SymProd X d)] (hSym : IsSymComplexManifold X d)
    (SL : SymProd X d → Type*) [∀ p, TopologicalSpace (SL p)]
    [∀ p, AddCommGroup (SL p)] [∀ p, Module ℂ (SL p)]
    [TopologicalSpace (TotalSpace ℂ SL)] [FiberBundle ℂ SL] [VectorBundle ℂ ℂ SL]
    [ContMDiffVectorBundle ⊤ ℂ SL 𝓘(ℂ, Fin d → ℂ)]
    (hSL : IsSymLineBundle L d SL) :
    FiniteDimensional ℂ (ContMDiffSection 𝓘(ℂ, Fin d → ℂ) ℂ ⊤ SL) ∧
      ∃ hbp : IsBasepointFree (Fin d → ℂ) SL,
        IsHolomorphicEmbedding (Fin d → ℂ) (kodairaMap (Fin d → ℂ) SL hbp) := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) ⊤ (SymProd X d) := hSym.1
  obtain ⟨_, φ, hφeq, hφhol⟩ := hSL
  have hfinS : FiniteDimensional ℂ (ContMDiffSection 𝓘(ℂ, Fin d → ℂ) ℂ ⊤ SL) :=
    symSections_finiteDimensional L hVA.1 d SL φ hφhol
  -- Helper extracting a duplicate-free enumeration of any finite subset `S : Finset X`.
  have hbp : IsBasepointFree (Fin d → ℂ) SL := fun p => by
    classical
    obtain ⟨x, rfl⟩ := Quotient.exists_rep p
    let S : Finset X := Finset.univ.image x
    let eS : Fin S.card ≃ S := S.equivFin.symm
    obtain ⟨s₀, _, hs₀, _, _⟩ := exists_separating_immersive_ratio L hVA
      (fun α => (eS α).1) (fun _ _ h => eS.injective (Subtype.ext h))
    refine ⟨powSection L SL φ hφeq hφhol s₀, ?_⟩
    intro h0; obtain ⟨i, hi⟩ := (powSection_eq_zero_iff L SL φ hφeq hφhol s₀ x).mp h0
    have hm : x i ∈ S := Finset.mem_image_of_mem x (Finset.mem_univ i)
    have he : (eS (eS.symm ⟨x i, hm⟩)).1 = x i :=
      congrArg Subtype.val (eS.apply_symm_apply ⟨x i, hm⟩)
    exact (he ▸ hs₀ (eS.symm ⟨x i, hm⟩)) hi
  set f := kodairaMap (Fin d → ℂ) SL hbp
  -- Point-separation: `f` is injective!
  have hfinj : Function.Injective f := fun p₁ p₂ hfp => by
    classical
    obtain ⟨x₁, rfl⟩ := Quotient.exists_rep p₁
    obtain ⟨x₂, rfl⟩ := Quotient.exists_rep p₂
    let S : Finset X := Finset.univ.image x₁ ∪ Finset.univ.image x₂
    let eS : Fin S.card ≃ S := S.equivFin.symm
    obtain ⟨s₀, s₁, hs₀, hrinj, _⟩ := exists_separating_immersive_ratio L hVA
      (fun α => (eS α).1) (fun _ _ h => eS.injective (Subtype.ext h))
    have hmem1 : ∀ i, x₁ i ∈ S := fun i =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem x₁ (Finset.mem_univ i))
    have hmem2 : ∀ i, x₂ i ∈ S := fun i =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem x₂ (Finset.mem_univ i))
    have hs₀1 : ∀ i, s₀ (x₁ i) ≠ 0 := fun i => by
      have he : (eS (eS.symm ⟨x₁ i, hmem1 i⟩)).1 = x₁ i :=
        congrArg Subtype.val (eS.apply_symm_apply _)
      exact he ▸ hs₀ (eS.symm ⟨x₁ i, hmem1 i⟩)
    have hs₀2 : ∀ i, s₀ (x₂ i) ≠ 0 := fun i => by
      have he : (eS (eS.symm ⟨x₂ i, hmem2 i⟩)).1 = x₂ i :=
        congrArg Subtype.val (eS.apply_symm_apply _)
      exact he ▸ hs₀ (eS.symm ⟨x₂ i, hmem2 i⟩)
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hfp
    have hv_eq : vieta (fun i => sectionRatio ℂ L s₁ s₀ (x₁ i)) =
        vieta (fun i => sectionRatio ℂ L s₁ s₀ (x₂ i)) := by
      ext q
      rw [← sectionRatio_vietaSection L SL φ hφeq hφhol s₀ s₁ hs₀1 q,
        ← sectionRatio_vietaSection L SL φ hφeq hφhol s₀ s₁ hs₀2 q]
      simp only [sectionRatio]
      have h1 := LinearMap.congr_fun hu (vietaSection L SL φ hφeq hφhol s₀ s₁ q)
      have h2 := LinearMap.congr_fun hu (powSection L SL φ hφeq hφhol s₀)
      have h1' : sectionEvalDual (Fin d → ℂ) SL (symQuot d x₁)
          (vietaSection L SL φ hφeq hφhol s₀ s₁ q) =
          (u : ℂ) * sectionEvalDual (Fin d → ℂ) SL (symQuot d x₂)
            (vietaSection L SL φ hφeq hφhol s₀ s₁ q) := h1.symm
      have h2' : sectionEvalDual (Fin d → ℂ) SL (symQuot d x₁)
          (powSection L SL φ hφeq hφhol s₀) =
          (u : ℂ) * sectionEvalDual (Fin d → ℂ) SL (symQuot d x₂)
            (powSection L SL φ hφeq hφhol s₀) := h2.symm
      rw [h1', h2', mul_div_mul_left _ _ u.ne_zero]
    obtain ⟨σ, hσ⟩ := tuplePoly_eq_iff.mp
      ((coeffPoly_vieta _).symm.trans ((congrArg coeffPoly hv_eq).trans (coeffPoly_vieta _)))
    refine Quotient.sound ⟨σ, funext fun i => ?_⟩
    have hr := congrFun hσ i
    let α₁ : Fin S.card := eS.symm ⟨x₁ (σ i), hmem1 (σ i)⟩
    let α₂ : Fin S.card := eS.symm ⟨x₂ i, hmem2 i⟩
    have ha1 : (eS α₁).1 = x₁ (σ i) := congrArg Subtype.val (eS.apply_symm_apply _)
    have ha2 : (eS α₂).1 = x₂ i := congrArg Subtype.val (eS.apply_symm_apply _)
    have hα : α₁ = α₂ := hrinj (by simpa [ha1, ha2] using hr)
    exact ha1.symm.trans ((congrArg (fun α => (eS α).1) hα).trans ha2)
  -- Closed topological embedding: continuous injection from compact `SymProd X d` to T2 `ℙ(W)`.
  have hclosed : @Topology.IsClosedEmbedding (SymProd X d)
      (Projectivization ℂ (Module.Dual ℂ (ContMDiffSection 𝓘(ℂ, Fin d → ℂ) ℂ ⊤ SL))) _
      (@instTopologicalSpaceQuotient _ _
        (@instTopologicalSpaceSubtype _ (· ≠ 0) (moduleTopology ℂ _))) f := by
    let tp : TopologicalSpace
        (Projectivization ℂ (Module.Dual ℂ (ContMDiffSection 𝓘(ℂ, Fin d → ℂ) ℂ ⊤ SL))) :=
      @instTopologicalSpaceQuotient _ _ (@instTopologicalSpaceSubtype _ (· ≠ 0) (moduleTopology ℂ _))
    have : @T2Space _ tp := projectivization_t2
    have : CompactSpace (SymProd X d) := Quotient.compactSpace
    exact @Continuous.isClosedEmbedding _ _ _ tp _ _ _
      (kodairaMap_continuous (Fin d → ℂ) SL hbp) hfinj
  refine ⟨hfinS, hbp, hclosed, fun k b p i₀ hi₀ => ?_⟩
  obtain ⟨t, hbt, hnz, hpeq⟩ := projAffineChart_kodaira_eq (Fin d → ℂ) SL hbp b
  have hti₀ : t i₀ p ≠ 0 := (hnz p i₀).mp hi₀
  -- Holomorphicity of `projAffineChart b i₀ f` at `p`:
  have hpac_cmd : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin k → ℂ) ⊤ (projAffineChart b i₀ f) p := by
    have h1 : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin k → ℂ) ⊤
        (fun q j => sectionRatio (Fin d → ℂ) SL (t j) (t i₀) q) p :=
      contMDiffAt_pi_space.mpr fun j => sectionRatio_contMDiffAt (Fin d → ℂ) SL (t j) (t i₀) hti₀
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_section_ne_zero (Fin d → ℂ) SL (t i₀)).mem_nhds hti₀] with q hq
    exact hpeq q i₀ hq
  refine ⟨hpac_cmd, ?_⟩
  -- Immersion: construct a local holomorphic left inverse `Ψ` to the Vieta ratio map `Φ`!
  classical
  obtain ⟨x₀, rfl⟩ := Quotient.exists_rep p
  set p := symQuot d x₀
  let S : Finset X := Finset.univ.image x₀
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let a : Fin S.card → X := fun α => (eS α).1
  have ha : Function.Injective a := fun _ _ h => eS.injective (Subtype.ext h)
  obtain ⟨s₀, s₁, hs₀, hrinj, hjet⟩ := exists_separating_immersive_ratio L hVA a ha
  set r : X → ℂ := sectionRatio ℂ L s₁ s₀
  -- Local holomorphic inversion of `r` around each `a α`:
  have hloc_inv : ∀ α : Fin S.card, ∃ (φ : OpenPartialHomeomorph ℂ ℂ),
      chartAt ℂ (a α) (a α) ∈ φ.source ∧
      φ.source ⊆ (chartAt ℂ (a α)).target ∧
      (∀ z ∈ φ.source, s₀ ((chartAt ℂ (a α)).symm z) ≠ 0 ∧
        φ z = r ((chartAt ℂ (a α)).symm z)) ∧
      (∀ w ∈ φ.target, ContDiffAt ℂ ⊤ φ.symm w) := fun α => by
    set zα := chartAt ℂ (a α) (a α)
    have hcd : ContDiffAt ℂ ⊤ (r ∘ (chartAt ℂ (a α)).symm) zα := by
      have h1 := sectionRatio_contMDiffAt ℂ L s₁ s₀ (hs₀ α)
      have hsymm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤ (chartAt ℂ (a α)).symm zα :=
        (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ))).contMDiffAt ((chartAt ℂ (a α)).open_target.mem_nhds ((chartAt ℂ (a α)).map_source (mem_chart_source ℂ (a α))))
      have hpt : (chartAt ℂ (a α)).symm zα = a α :=
        (chartAt ℂ (a α)).left_inv (mem_chart_source ℂ (a α))
      have h1' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤ r ((chartAt ℂ (a α)).symm zα) := hpt.symm ▸ h1
      exact contMDiffAt_iff_contDiffAt.mp (h1'.comp zα hsymm)
    have hsd : HasStrictDerivAt (r ∘ (chartAt ℂ (a α)).symm)
        (deriv (r ∘ (chartAt ℂ (a α)).symm) zα) zα := hcd.hasStrictDerivAt (by simp)
    set cα := deriv (r ∘ (chartAt ℂ (a α)).symm) zα
    let eα : ℂ ≃L[ℂ] ℂ := (Units.mk0 cα (hjet α)) • ContinuousLinearEquiv.refl ℂ ℂ
    have hsf : HasStrictFDerivAt (r ∘ (chartAt ℂ (a α)).symm) (eα : ℂ →L[ℂ] ℂ) zα := by
      refine hsd.hasStrictFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [eα, smul_eq_mul, mul_comm]
    let φ0 := hsf.toOpenPartialHomeomorph (r ∘ (chartAt ℂ (a α)).symm)
    have hO1 : IsOpen ((chartAt ℂ (a α)).symm ⁻¹' {y | s₀ y ≠ 0} ∩ (chartAt ℂ (a α)).target) :=
      Set.inter_comm _ _ ▸ (chartAt ℂ (a α)).continuousOn_invFun.isOpen_inter_preimage
        (chartAt ℂ (a α)).open_target (isOpen_section_ne_zero ℂ L s₀)
    have hcd_O1 : ContDiffOn ℂ ⊤ (r ∘ (chartAt ℂ (a α)).symm)
        ((chartAt ℂ (a α)).symm ⁻¹' {y | s₀ y ≠ 0} ∩ (chartAt ℂ (a α)).target) :=
      fun z ⟨hzs, hzt⟩ =>
        (contMDiffAt_iff_contDiffAt.mp
          ((sectionRatio_contMDiffAt ℂ L s₁ s₀ hzs).comp z
            ((contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ))).contMDiffAt ((chartAt ℂ (a α)).open_target.mem_nhds hzt)))).contDiffWithinAt
    have hd_cont : ContinuousAt (deriv (r ∘ (chartAt ℂ (a α)).symm)) zα :=
      (hcd_O1.deriv_of_isOpen (m := (1 : ℕ∞)) hO1 le_top).continuousOn.continuousAt
        (hO1.mem_nhds ⟨by
          change s₀ ((chartAt ℂ (a α)).symm zα) ≠ 0
          rw [(chartAt ℂ (a α)).left_inv (mem_chart_source ℂ (a α))]; exact hs₀ α,
          (chartAt ℂ (a α)).map_source (mem_chart_source ℂ (a α))⟩)
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
      (hO1.mem_nhds ⟨by
        change s₀ ((chartAt ℂ (a α)).symm zα) ≠ 0
        rw [(chartAt ℂ (a α)).left_inv (mem_chart_source ℂ (a α))]; exact hs₀ α,
        (chartAt ℂ (a α)).map_source (mem_chart_source ℂ (a α))⟩)
      (hd_cont.eventually_ne (hjet α)))
    let φ := φ0.restr (Metric.ball zα δ)
    have hzφ : zα ∈ φ.source := by
      simp only [φ, OpenPartialHomeomorph.restr_source, mem_inter_iff,
        Metric.isOpen_ball.interior_eq]
      exact ⟨hsf.mem_toOpenPartialHomeomorph_source, Metric.mem_ball_self hδ⟩
    refine ⟨φ, hzφ, fun z hz => (hδsub (interior_subset hz.2)).1.2, fun z hz => ⟨(hδsub (interior_subset hz.2)).1.1, rfl⟩,
      fun w hw => ?_⟩
    set z := φ.symm w
    have hzs : z ∈ φ.source := φ.map_target hw
    have hcz : ContDiffAt ℂ ⊤ (r ∘ (chartAt ℂ (a α)).symm) z :=
      hcd_O1.contDiffAt (hO1.mem_nhds (hδsub (interior_subset hzs.2)).1)
    have hdz_ne : deriv (r ∘ (chartAt ℂ (a α)).symm) z ≠ 0 := (hδsub (interior_subset hzs.2)).2
    let ez : ℂ ≃L[ℂ] ℂ :=
      (Units.mk0 (deriv (r ∘ (chartAt ℂ (a α)).symm) z) hdz_ne) • ContinuousLinearEquiv.refl ℂ ℂ
    have hsfz : HasStrictFDerivAt (r ∘ (chartAt ℂ (a α)).symm) (ez : ℂ →L[ℂ] ℂ) z :=
      (hcz.hasStrictDerivAt (by simp)).hasStrictFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp [ez, smul_eq_mul, mul_comm])
    have hcd_inv : ContDiffAt ℂ ⊤ (hsfz.localInverse _ ez z) (r ((chartAt ℂ (a α)).symm z)) :=
      hcz.to_localInverse hsfz.hasFDerivAt (by simp)
    have hfz : r ((chartAt ℂ (a α)).symm z) = w := φ.right_inv hw
    refine (hfz ▸ hcd_inv).congr_of_eventuallyEq ?_
    have hev1 : ∀ᶠ w' in 𝓝 w, r ((chartAt ℂ (a α)).symm (hsfz.localInverse _ ez z w')) = w' :=
      hfz ▸ hsfz.eventually_right_inverse
    have hcont_li : ContinuousAt (hsfz.localInverse _ ez z) w :=
      (hfz ▸ hcd_inv).continuousAt
    have hli_w : hsfz.localInverse _ ez z w = z := by
      rw [← hfz]; exact hsfz.localInverse_apply_image
    filter_upwards [hev1, hcont_li.preimage_mem_nhds (φ.open_source.mem_nhds (hli_w.symm ▸ hzs)),
      φ.open_target.mem_nhds hw] with w' hw'1 hw's hw't
    exact (φ.injOn hw's (φ.map_target hw't) (hw'1.trans (φ.right_inv hw't).symm)).symm
  choose φloc hzφ hφtgt hφeq_r hφsymm_cd using hloc_inv
  -- Choose pairwise disjoint open sets `U α ∋ a α` in `X` and pairwise disjoint balls
  -- `V α = ball (r (a α)) ε_α ⊆ φloc α.target` in `ℂ` mapped bijectively by `r`!

  -- Directly obtain pairwise disjoint open balls `V α` in `ℂ`!
  have hεV : ∀ α : Fin S.card, ∃ ε > (0 : ℝ),
      Metric.ball (r (a α)) ε ⊆ (φloc α).target ∧
      (∀ β, β ≠ α → 2 * ε ≤ ‖r (a α) - r (a β)‖) := fun α => by
    obtain ⟨ε₀, hε₀, hsub₀⟩ := Metric.isOpen_iff.mp (φloc α).open_target (r (a α)) (by
      have h1 := (φloc α).map_source (hzφ α)
      have h2 := (hφeq_r α _ (hzφ α)).2
      rwa [h2, (chartAt ℂ (a α)).left_inv (mem_chart_source ℂ (a α))] at h1)
    let others : Finset (Fin S.card) := Finset.univ.erase α
    by_cases hne : others.Nonempty
    · let dmin : ℝ := others.inf' hne fun β => ‖r (a α) - r (a β)‖ / 2
      have hdpos : 0 < dmin := (Finset.lt_inf'_iff hne).mpr fun β hβ =>
        half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hrinj.ne (Finset.ne_of_mem_erase hβ).symm)))
      refine ⟨min ε₀ dmin, lt_min hε₀ hdpos,
        (Metric.ball_subset_ball (min_le_left _ _)).trans hsub₀, fun β hβ => ?_⟩
      have : min ε₀ dmin ≤ ‖r (a α) - r (a β)‖ / 2 :=
        (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hβ, Finset.mem_univ β⟩))
      linarith
    · refine ⟨ε₀, hε₀, hsub₀, fun β hβ =>
        absurd ⟨β, Finset.mem_erase.mpr ⟨hβ, Finset.mem_univ β⟩⟩ hne⟩
  choose εV hεV_pos hεV_sub hεV_sep using hεV
  let V : Fin S.card → Set ℂ := fun α => Metric.ball (r (a α)) (εV α)
  have hV_disj : ∀ α β, α ≠ β → Disjoint (V α) (V β) := fun α β hne =>
    Set.disjoint_left.mpr fun w hwα hwβ => by
      rw [Metric.mem_ball, dist_eq_norm] at hwα hwβ
      have h1 := norm_add_le (r (a α) - w) (w - r (a β))
      rw [sub_add_sub_cancel, norm_sub_rev (r (a α)) w] at h1
      have h2 := hεV_sep α β hne.symm
      have h3 := hεV_sep β α hne
      have h4 : ‖r (a β) - r (a α)‖ = ‖r (a α) - r (a β)‖ := norm_sub_rev _ _
      linarith
  let U : Fin S.card → Set X := fun α =>
    (chartAt ℂ (a α)).source ∩
      (chartAt ℂ (a α)) ⁻¹' ((φloc α).source ∩ (φloc α) ⁻¹' V α)
  have hU_open : ∀ α, IsOpen (U α) := fun α =>
    (chartAt ℂ (a α)).continuousOn.isOpen_inter_preimage (chartAt ℂ (a α)).open_source
      ((φloc α).continuousOn.isOpen_inter_preimage (φloc α).open_source Metric.isOpen_ball)
  have ha_mem_U : ∀ α, a α ∈ U α := fun α => by
    refine ⟨mem_chart_source ℂ (a α), hzφ α, ?_⟩
    have h2 := (hφeq_r α _ (hzφ α)).2
    rw [mem_preimage, h2, (chartAt ℂ (a α)).left_inv (mem_chart_source ℂ (a α))]
    exact Metric.mem_ball_self (hεV_pos α)
  let x₀_default : X := Classical.arbitrary X
  let ρ : ℂ → X := fun w =>
    if h : ∃ α, w ∈ V α then
      let α := Classical.choose h
      (chartAt ℂ (a α)).symm ((φloc α).symm w)
    else x₀_default
  have hρ_eq : ∀ α, ∀ w ∈ V α, ρ w = (chartAt ℂ (a α)).symm ((φloc α).symm w) := fun α w hw => by
    have hex : ∃ β, w ∈ V β := ⟨α, hw⟩
    have hα : Classical.choose hex = α := by
      by_contra hne
      exact Set.disjoint_left.mp (hV_disj _ α hne) (Classical.choose_spec hex) hw
    simp only [ρ, dif_pos hex, hα]
  have hρ_left : ∀ α, ∀ u ∈ U α, s₀ u ≠ 0 ∧ r u ∈ V α ∧ ρ (r u) = u := fun α u ⟨hus, hup, huv⟩ => by
    have hsym : (chartAt ℂ (a α)).symm (chartAt ℂ (a α) u) = u := (chartAt ℂ (a α)).left_inv hus
    have hfe := (hφeq_r α _ hup).2
    rw [hsym] at hfe
    have hru : r u ∈ V α := hfe ▸ huv
    refine ⟨hsym ▸ (hφeq_r α _ hup).1, hru, ?_⟩
    rw [hρ_eq α (r u) hru, ← hfe, (φloc α).left_inv hup, hsym]
  let Vall : Set ℂ := ⋃ α, V α
  have hVall_o : IsOpen Vall := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hρ_cont : ContinuousOn ρ Vall := by
    rw [continuousOn_open_iff hVall_o]
    intro W hW
    have : Vall ∩ ρ ⁻¹' W = ⋃ α, V α ∩
        ((chartAt ℂ (a α)).symm ∘ (φloc α).symm) ⁻¹' W := by
      ext w; simp only [Vall, mem_inter_iff, mem_iUnion, mem_preimage]
      exact ⟨fun ⟨⟨α, hα⟩, hw⟩ => ⟨α, hα, by simpa [Function.comp_apply, hρ_eq α w hα] using hw⟩,
        fun ⟨α, hα, hw⟩ => ⟨⟨α, hα⟩, by simpa [Function.comp_apply, hρ_eq α w hα] using hw⟩⟩
    rw [this]
    refine isOpen_iUnion fun α => ?_
    have hc : ContinuousOn ((chartAt ℂ (a α)).symm ∘ (φloc α).symm) (V α) :=
      (chartAt ℂ (a α)).continuousOn_invFun.comp
        ((φloc α).continuousOn_invFun.mono (hεV_sub α))
        fun w hw => hφtgt α ((φloc α).map_target (hεV_sub α hw))
    exact hc.isOpen_inter_preimage Metric.isOpen_ball hW
  have hρ_hol : ∀ w ∈ Vall, ContDiffAt ℂ ⊤ (chartAt ℂ (ρ w) ∘ ρ) w := fun w hw => by
    obtain ⟨α, hα⟩ := mem_iUnion.mp hw
    have hwt : w ∈ (φloc α).target := hεV_sub α hα
    have hsym_t : (φloc α).symm w ∈ (chartAt ℂ (a α)).target :=
      hφtgt α ((φloc α).map_target hwt)
    set u := ρ w
    have hu_eq : u = (chartAt ℂ (a α)).symm ((φloc α).symm w) := hρ_eq α w hα
    have hu_src : u ∈ (chartAt ℂ (a α)).source := hu_eq ▸ (chartAt ℂ (a α)).map_target hsym_t
    have htr : ContDiffAt ℂ ⊤ (chartAt ℂ u ∘ (chartAt ℂ (a α)).symm) ((φloc α).symm w) := by
      have hcd := chart_trans_cd (a α) u
      refine hcd.contDiffAt (((chartAt ℂ (a α)).symm.trans (chartAt ℂ u)).open_source.mem_nhds
        ⟨hsym_t, by change (chartAt ℂ (a α)).symm ((φloc α).symm w) ∈ (chartAt ℂ u).source
                    rw [← hu_eq]; exact mem_chart_source ℂ u⟩)
    refine (htr.comp w (hφsymm_cd α w hwt)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hα] with w' hw'
    simp [Function.comp_apply, hρ_eq α w' hw']
  -- Define the Vieta ratio map `Φ : SymProd X d → (Fin d → ℂ)` and its local left inverse `Ψ`!
  set τ₀ := powSection L SL φ hφeq hφhol s₀
  let τ : Fin d → ContMDiffSection 𝓘(ℂ, Fin d → ℂ) ℂ ⊤ SL :=
    fun q => vietaSection L SL φ hφeq hφhol s₀ s₁ q
  let Φ : SymProd X d → (Fin d → ℂ) := fun y q => sectionRatio (Fin d → ℂ) SL (τ q) τ₀ y
  have hx₀_U : ∀ i : Fin d, ∃ α, x₀ i ∈ U α := fun i => by
    have hm : x₀ i ∈ S := Finset.mem_image_of_mem x₀ (Finset.mem_univ i)
    let α := eS.symm ⟨x₀ i, hm⟩
    have haα : a α = x₀ i := congrArg Subtype.val (eS.apply_symm_apply _)
    exact ⟨α, haα ▸ ha_mem_U α⟩
  have hτ₀_p : τ₀ p ≠ 0 := by
    rw [ne_eq, powSection_eq_zero_iff]; push Not
    intro i; obtain ⟨α, hα⟩ := hx₀_U i; exact (hρ_left α _ hα).1
  let bwdSym : SymProd ℂ d → SymProd X d :=
    Quotient.lift (s := symPermSetoid ℂ d) (fun w => symQuot d (ρ ∘ w)) fun _ _ ⟨σ, h⟩ => by
      subst h; exact Quotient.sound ⟨σ, rfl⟩
  let Ψ : (Fin d → ℂ) → SymProd X d := bwdSym ∘ (symVietaHomeo d).symm
  -- Left-inverse on the open neighborhood `Wp` of `p`:
  let Uall : Set X := ⋃ α, U α
  let Wp : Set (SymProd X d) := {y | ∀ x, symQuot d x = y → ∀ i, x i ∈ Uall}
  have hWp_o : IsOpen Wp := symOpen_isOpen d (isOpen_iUnion hU_open)
  have hp_Wp : p ∈ Wp := fun x hx i => by
    obtain ⟨σ, hσ⟩ := Quotient.exact (s := symPermSetoid X d) hx
    have hxi : x i = x₀ (σ.symm i) := by simpa using congrFun hσ (σ.symm i)
    rw [hxi]; obtain ⟨α, hα⟩ := hx₀_U (σ.symm i); exact mem_iUnion.mpr ⟨α, hα⟩
  have hΦ_eq : ∀ x : Fin d → X, (∀ i, x i ∈ Uall) →
      Φ (symQuot d x) = symVietaHomeo d (symQuot d (r ∘ x)) := fun x hx => by
    have hs : ∀ i, s₀ (x i) ≠ 0 := fun i => by
      obtain ⟨α, hα⟩ := mem_iUnion.mp (hx i); exact (hρ_left α _ hα).1
    ext q; exact sectionRatio_vietaSection L SL φ hφeq hφhol s₀ s₁ hs q
  have hΨΦ : Ψ ∘ Φ =ᶠ[𝓝 p] id := by
    filter_upwards [hWp_o.mem_nhds hp_Wp] with y hy
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    have hx : ∀ i, x i ∈ Uall := hy x rfl
    change bwdSym ((symVietaHomeo d).symm (Φ (symQuot d x))) = symQuot d x
    rw [hΦ_eq x hx, Homeomorph.symm_apply_apply]
    change symQuot d (ρ ∘ r ∘ x) = symQuot d x
    congr 1; ext i
    obtain ⟨α, hα⟩ := mem_iUnion.mp (hx i)
    exact (hρ_left α _ hα).2.2
  -- Holomorphicity of `Ψ` at `Φ p` via `holomorphic_newton_sym`!
  have hΨ_cmd : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ⊤ Ψ (Φ p) := by
    set c₀ := Φ p
    have hΨc₀ : Ψ c₀ = p := by
      have hx : ∀ i, x₀ i ∈ Uall := hp_Wp x₀ rfl
      simp only [c₀, p, Ψ, Function.comp_apply, hΦ_eq x₀ hx, Homeomorph.symm_apply_apply]
      change symQuot d (ρ ∘ r ∘ x₀) = symQuot d x₀
      congr 1; ext i; obtain ⟨α, hα⟩ := hx₀_U i; exact (hρ_left α _ hα).2.2
    set χ := chartAt (Fin d → ℂ) p
    let Uw : Set (Fin d → ℂ) :=
      {w | (∀ i, w i ∈ Vall) ∧ symQuot d (ρ ∘ w) ∈ χ.source}
    have hUw_open : IsOpen Uw := by
      have h1 : IsOpen {w : Fin d → ℂ | ∀ i, w i ∈ Vall} := by
        have : {w : Fin d → ℂ | ∀ i, w i ∈ Vall} = Set.univ.pi fun _ => Vall := by ext; simp
        rw [this]; exact isOpen_set_pi Set.finite_univ fun _ _ => hVall_o
      have hc : ContinuousOn (fun w : Fin d → ℂ => symQuot d (ρ ∘ w))
          {w | ∀ i, w i ∈ Vall} :=
        continuous_quot_mk.comp_continuousOn (continuousOn_pi.mpr fun i =>
          hρ_cont.comp (continuous_apply i).continuousOn fun w hw => hw i)
      exact hc.isOpen_inter_preimage h1 χ.open_source
    have hUw_sym : ∀ w (σ : Equiv.Perm (Fin d)), w ∈ Uw → w ∘ σ ∈ Uw :=
      fun w σ ⟨h1, h2⟩ => ⟨fun i => h1 (σ i), by
        have : symQuot d (ρ ∘ w ∘ σ) = symQuot d (ρ ∘ w) :=
          (@Quotient.sound _ (symPermSetoid X d) (ρ ∘ w) (ρ ∘ w ∘ σ) ⟨σ, rfl⟩).symm
        rwa [this]⟩
    let Sw : Set (SymProd ℂ d) := {ζ | ∀ w, symQuot d w = ζ → w ∈ Uw}
    have hSw_o : IsOpen Sw := isOpen_coinduced.mpr (by
      convert hUw_open using 1; ext w
      exact ⟨fun h => h w rfl, fun hw w' hw' => by
        obtain ⟨σ, hσ⟩ := Quotient.exact (s := symPermSetoid ℂ d) hw'
        simpa [Function.comp_def] using hUw_sym (w' ∘ σ) σ.symm (hσ.symm ▸ hw)⟩)
    let Ω : Set (Fin d → ℂ) := symVietaHomeo d '' Sw
    have hΩ_o : IsOpen Ω := (symVietaHomeo d).isOpenMap Sw hSw_o
    have hc₀_Ω : c₀ ∈ Ω := by
      rw [show c₀ = symVietaHomeo d (symQuot d (r ∘ x₀)) from hΦ_eq x₀ (hp_Wp x₀ rfl)]
      refine ⟨symQuot d (r ∘ x₀), fun w hw => ?_, rfl⟩
      obtain ⟨σ, hσ⟩ := Quotient.exact (s := symPermSetoid ℂ d) hw
      have hweq : w = (r ∘ x₀) ∘ σ.symm := funext fun i => by simpa using congrFun hσ (σ.symm i)
      rw [hweq]
      refine hUw_sym (r ∘ x₀) σ.symm ⟨fun i => ?_, ?_⟩
      · obtain ⟨α, hα⟩ := hx₀_U i; exact mem_iUnion.mpr ⟨α, (hρ_left α _ hα).2.1⟩
      · have : ρ ∘ r ∘ x₀ = x₀ := funext fun i => by
          obtain ⟨α, hα⟩ := hx₀_U i; exact (hρ_left α _ hα).2.2
        rw [this]; exact mem_chart_source (Fin d → ℂ) p
    have hΨ_src : ∀ c ∈ Ω, Ψ c ∈ χ.source := fun c ⟨ζ, hζ, hζc⟩ => by
      obtain ⟨w, rfl⟩ := Quotient.exists_rep ζ
      rw [← hζc]; simp only [Ψ, Function.comp_apply, Homeomorph.symm_apply_apply]
      exact (hζ w rfl).2
    have hχΨ_cd : ContDiffAt ℂ ⊤ (χ ∘ Ψ) c₀ := by
      refine contDiffAt_pi.mpr fun l => ?_
      let gl : (Fin d → ℂ) → ℂ := fun w => χ (symQuot d (ρ ∘ w)) l
      have hgl_sym : ∀ w (σ : Equiv.Perm (Fin d)), gl (w ∘ σ) = gl w := fun w σ => by
        have : symQuot d (ρ ∘ w ∘ σ) = symQuot d (ρ ∘ w) :=
          (@Quotient.sound _ (symPermSetoid X d) (ρ ∘ w) (ρ ∘ w ∘ σ) ⟨σ, rfl⟩).symm
        simp only [gl, this]
      have hχl_cmd : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ⊤ (fun y => χ y l) χ.source := fun y hy =>
        ((contMDiffAt_iff_contDiffAt.mpr (contDiff_apply ℂ ℂ l).contDiffAt).comp y
          ((contMDiffOn_chart (I := 𝓘(ℂ, Fin d → ℂ))).contMDiffAt (χ.open_source.mem_nhds hy))).contMDiffWithinAt
      have hχl_ph := (hSym.2 χ.source χ.open_source (fun y => χ y l)).mp hχl_cmd
      have hgl_cd : ContDiffOn ℂ ⊤ gl Uw := fun w ⟨hwV, hwχ⟩ => by
        have hph := hχl_ph (ρ ∘ w) hwχ
        have hcomp_coord : ContDiffAt ℂ ⊤
            (fun w' : Fin d → ℂ => fun i => chartAt ℂ (ρ (w i)) (ρ (w' i))) w :=
          contDiffAt_pi.mpr fun i => ContDiffAt.comp (g := chartAt ℂ (ρ (w i)) ∘ ρ) w
            (hρ_hol (w i) (hwV i)) (contDiff_apply ℂ ℂ i).contDiffAt
        refine (hph.comp w hcomp_coord).contDiffWithinAt.congr_of_eventuallyEq
          (nhdsWithin_le_nhds ?_) (by
            simp only [gl, Function.comp_apply]
            exact congrArg (fun y => χ (symQuot d y) l) (funext fun i =>
              ((chartAt ℂ (ρ (w i))).left_inv (mem_chart_source ℂ _)).symm))
        have hnh : (Set.univ.pi fun i : Fin d =>
            Vall ∩ ρ ⁻¹' (chartAt ℂ (ρ (w i))).source) ∈ 𝓝 w :=
          (isOpen_set_pi Set.finite_univ fun i _ =>
            hρ_cont.isOpen_inter_preimage hVall_o (chartAt ℂ (ρ (w i))).open_source).mem_nhds
            fun i _ => ⟨hwV i, mem_chart_source ℂ _⟩
        filter_upwards [hnh] with w' hw'
        simp only [gl, Function.comp_apply]
        exact congrArg (fun y => χ (symQuot d y) l) (funext fun i =>
          ((chartAt ℂ (ρ (w i))).left_inv (hw' i trivial).2).symm)
      exact ((holomorphic_newton_sym hUw_open hUw_sym hgl_sym hgl_cd).contDiffAt
        (hΩ_o.mem_nhds hc₀_Ω)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun c => by
          obtain ⟨ζ, rfl⟩ := (symVietaHomeo d).surjective c
          obtain ⟨w, rfl⟩ := Quotient.exists_rep ζ
          have heq' : (Quotient.lift (s := symPermSetoid ℂ d) gl
              (fun _ _ ⟨σ, h⟩ => h ▸ (hgl_sym _ σ).symm))
              ((symVietaHomeo d).symm ((symVietaHomeo d) (symQuot d w))) =
              χ (bwdSym ((symVietaHomeo d).symm ((symVietaHomeo d) (symQuot d w)))) l := by
            rw [Homeomorph.symm_apply_apply]; rfl
          exact heq'.symm)
    have hΨ_cont : ContinuousAt Ψ c₀ := by
      have hχ_cont : ContinuousAt (χ.symm ∘ (χ ∘ Ψ)) c₀ := by
        have ht : (χ ∘ Ψ) c₀ ∈ χ.target := by
          change χ (Ψ c₀) ∈ χ.target; rw [hΨc₀]; exact χ.map_source (mem_chart_source _ p)
        exact (χ.continuousOn_invFun.continuousAt (χ.open_target.mem_nhds ht)).comp
          hχΨ_cd.continuousAt
      refine hχ_cont.congr_of_eventuallyEq ?_
      filter_upwards [hΩ_o.mem_nhds hc₀_Ω] with c hc
      exact (χ.left_inv (hΨ_src c hc)).symm
    rw [contMDiffAt_iff_target]
    refine ⟨hΨ_cont, ?_⟩
    rw [hΨc₀]
    exact contMDiffAt_iff_contDiffAt.mpr hχΨ_cd
  -- Factor `Φ` near `p` through `projAffineChart b i₀ f` via a holomorphic rational map `G`!
  let G : (Fin k → ℂ) → (Fin d → ℂ) := fun u q =>
    (∑ j : Fin k, t.repr (τ q) j * u j) / (∑ j : Fin k, t.repr τ₀ j * u j)
  have hden_p : ∑ j : Fin k, t.repr τ₀ j * projAffineChart b i₀ f p j ≠ 0 := by
    have hlin : ∑ j : Fin k, t.repr τ₀ j * sectionEvalDual (Fin d → ℂ) SL p (t j) =
        sectionEvalDual (Fin d → ℂ) SL p τ₀ := by
      conv_rhs => rw [← t.sum_repr τ₀]
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
    rw [hpeq p i₀ hti₀]
    simp only [sectionRatio, ← mul_div_assoc, ← Finset.sum_div, hlin]
    exact div_ne_zero (mt (sectionEvalDual_eq_zero_iff (Fin d → ℂ) SL p τ₀).mp hτ₀_p)
      (mt (sectionEvalDual_eq_zero_iff (Fin d → ℂ) SL p (t i₀)).mp hti₀)
  have hG_cmd : ContMDiffAt 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin d → ℂ) ⊤ G (projAffineChart b i₀ f p) :=
    contMDiffAt_iff_contDiffAt.mpr (contDiffAt_pi.mpr fun q =>
      (ContDiffAt.sum fun j _ => contDiffAt_const.mul (contDiff_apply ℂ ℂ j).contDiffAt).div
        (ContDiffAt.sum fun j _ => contDiffAt_const.mul (contDiff_apply ℂ ℂ j).contDiffAt) hden_p)
  have hΦ_fac : Φ =ᶠ[𝓝 p] G ∘ projAffineChart b i₀ f := by
    filter_upwards [(isOpen_section_ne_zero (Fin d → ℂ) SL (t i₀)).mem_nhds hti₀] with y hy
    have htiy : sectionEvalDual (Fin d → ℂ) SL y (t i₀) ≠ 0 :=
      mt (sectionEvalDual_eq_zero_iff (Fin d → ℂ) SL y (t i₀)).mp hy
    have hsum : ∀ s : ContMDiffSection 𝓘(ℂ, Fin d → ℂ) ℂ ⊤ SL,
        ∑ j : Fin k, t.repr s j * sectionEvalDual (Fin d → ℂ) SL y (t j) =
          sectionEvalDual (Fin d → ℂ) SL y s := fun s => by
      conv_rhs => rw [← t.sum_repr s]
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
    ext q
    simp only [Function.comp_apply, G, Φ]
    rw [hpeq y i₀ hy]
    simp only [sectionRatio, ← mul_div_assoc, ← Finset.sum_div, hsum (τ q), hsum τ₀]
    exact (div_div_div_cancel_right₀ htiy _ _).symm
  have hΦ_cmd : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ⊤ Φ p :=
    (hG_cmd.comp p hpac_cmd).congr_of_eventuallyEq hΦ_fac
  -- Apply the chain rule to `id =ᶠ Ψ ∘ Φ` and `Φ =ᶠ G ∘ projAffineChart b i₀ f`!
  have hid_mf : (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Ψ (Φ p)).comp
      (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Φ p) = ContinuousLinearMap.id ℂ _ := by
    rw [← mfderiv_comp p (hΨ_cmd.mdifferentiableAt (by simp))
      (hΦ_cmd.mdifferentiableAt (by simp)), hΨΦ.mfderiv_eq, mfderiv_id]
  have hΦ_inj : Function.Injective (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Φ p) :=
    Function.LeftInverse.injective fun v => DFunLike.congr_fun hid_mf v
  have hfac_mf : mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Φ p =
      (mfderiv 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin d → ℂ) G (projAffineChart b i₀ f p)).comp
        (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin k → ℂ) (projAffineChart b i₀ f) p) := by
    rw [hΦ_fac.mfderiv_eq, mfderiv_comp p (hG_cmd.mdifferentiableAt (by simp))
      (hpac_cmd.mdifferentiableAt (by simp))]
  intro v₁ v₂ hv
  exact hΦ_inj (by
    rw [hfac_mf]; exact congrArg (mfderiv 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin d → ℂ) G (projAffineChart b i₀ f p)) hv)

/-! ### Section 6: Question 2 and Modified Question 2 (projective linear independence) -/

/-- Points `q_1, ..., q_n ∈ M` have projectively independent Kodaira images whenever for each `i₀`
there exists a global holomorphic section `τ ∈ H^0(M, SL)` with `τ(q_{i₀}) ≠ 0` and `τ(q_i) = 0`
for all `i ≠ i₀`. -/
private theorem kodaira_independent_of_dual_sections (E : Type*) {M ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    (L : M → Type*) [∀ x, TopologicalSpace (L x)] [∀ x, AddCommGroup (L x)]
    [∀ x, Module ℂ (L x)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] (hbp : IsBasepointFree E L) (q : ι → M)
    (hdual : ∀ i₀ : ι, ∃ τ : ContMDiffSection 𝓘(ℂ, E) ℂ ⊤ L,
      τ (q i₀) ≠ 0 ∧ ∀ i : ι, i ≠ i₀ → τ (q i) = 0) :
    Projectivization.Independent (fun i => kodairaMap E L hbp (q i)) := by
  rw [Projectivization.independent_iff, Fintype.linearIndependent_iff]
  intro c hc i₀
  obtain ⟨τ, hne, hzero⟩ := hdual i₀
  have hrep : ∀ i : ι, ∃ u : ℂˣ,
      (kodairaMap E L hbp (q i)).rep = (u : ℂ) • sectionEvalDual E L (q i) := fun i =>
    by obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp
         (Projectivization.mk_rep (kodairaMap E L hbp (q i)))
       exact ⟨u, hu.symm⟩
  have hev := LinearMap.congr_fun hc τ
  rw [LinearMap.sum_apply, LinearMap.zero_apply] at hev
  rw [Finset.sum_eq_single i₀ (fun i _ hi => by
    obtain ⟨u, hu⟩ := hrep i
    change c i * ((kodairaMap E L hbp (q i)).rep τ) = 0
    rw [hu, LinearMap.smul_apply, smul_eq_mul,
      (sectionEvalDual_eq_zero_iff E L (q i) τ).mpr (hzero i hi), mul_zero, mul_zero])
    (fun h => absurd (Finset.mem_univ i₀) h)] at hev
  obtain ⟨u₀, hu₀⟩ := hrep i₀
  change c i₀ * ((kodairaMap E L hbp (q i₀)).rep τ) = 0 at hev
  rw [hu₀, LinearMap.smul_apply, smul_eq_mul] at hev
  exact (mul_eq_zero.mp hev).resolve_right (mul_ne_zero u₀.ne_zero
    (mt (sectionEvalDual_eq_zero_iff E L (q i₀) τ).mp hne))

/-- If `L` is very ample on `X` and `y₀ : X` is distinct from each `y α` (`α : ι`, finite), then
there exists `s ∈ H^0(X, L)` with `s y₀ = 0` and `s (y α) ≠ 0` for all `α`. -/
private theorem exists_section_zero_at_ne_zero_on {X ι : Type*} [Finite ι] [TopologicalSpace X]
    [ChartedSpace ℂ X] (L : X → Type*) [∀ x, TopologicalSpace (L x)]
    [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] [ContMDiffVectorBundle ⊤ ℂ L 𝓘(ℂ, ℂ)]
    (hVA : IsVeryAmple ℂ L) (y₀ : X) (y : ι → X) (hy : ∀ α, y α ≠ y₀) :
    ∃ s : ContMDiffSection 𝓘(ℂ, ℂ) ℂ ⊤ L, s y₀ = 0 ∧ ∀ α, s (y α) ≠ 0 := by
  obtain ⟨_, hbp, hcl, _⟩ := hVA
  have hfinj : Function.Injective (kodairaMap ℂ L hbp) := by
    let _ : TopologicalSpace (Projectivization ℂ _) :=
      @instTopologicalSpaceQuotient _ _ (@instTopologicalSpaceSubtype (Module.Dual ℂ (ContMDiffSection 𝓘(ℂ, ℂ) ℂ ⊤ L)) (· ≠ 0) (moduleTopology ℂ _))
    exact hcl.injective
  let K : Submodule ℂ (ContMDiffSection 𝓘(ℂ, ℂ) ℂ ⊤ L) :=
    LinearMap.ker (sectionEvalDual ℂ L y₀)
  let H : ι → Submodule ℂ K := fun α =>
    LinearMap.ker ((sectionEvalDual ℂ L (y α)).comp K.subtype)
  have hH : ∀ α, H α ≠ ⊤ := fun α htop => by
    -- `ker (eval y₀) ⊆ ker (eval (y α))` implies `eval (y α) = c • eval y₀`, contradicting `hfinj`!
    obtain ⟨s₀, hs₀⟩ := hbp y₀
    have hev₀ : sectionEvalDual ℂ L y₀ s₀ ≠ 0 :=
      mt (sectionEvalDual_eq_zero_iff ℂ L y₀ s₀).mp hs₀
    set c : ℂ := sectionEvalDual ℂ L (y α) s₀ / sectionEvalDual ℂ L y₀ s₀
    have hprop : sectionEvalDual ℂ L (y α) = c • sectionEvalDual ℂ L y₀ := by
      ext s
      have hk : s - (sectionEvalDual ℂ L y₀ s / sectionEvalDual ℂ L y₀ s₀) • s₀ ∈ K := by
        simp [K, LinearMap.mem_ker, div_mul_cancel₀ _ hev₀]
      have hmemH : (⟨_, hk⟩ : K) ∈ H α := htop.symm ▸ Submodule.mem_top
      have h0 : sectionEvalDual ℂ L (y α) (s - (sectionEvalDual ℂ L y₀ s /
          sectionEvalDual ℂ L y₀ s₀) • s₀) = (0 : ℂ) := LinearMap.mem_ker.mp hmemH
      simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
      simp only [LinearMap.smul_apply, smul_eq_mul, c]
      rw [h0]; ring
    have hc0 : c ≠ 0 := fun hc0 => by
      obtain ⟨t, ht⟩ := hbp (y α)
      have := LinearMap.congr_fun hprop t
      simp [hc0] at this
      exact ht ((sectionEvalDual_eq_zero_iff ℂ L (y α) t).mp this)
    exact hy α (hfinj ((Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
      ⟨Units.mk0 c hc0, hprop.symm⟩))
  obtain ⟨⟨s, hsK⟩, hsH⟩ := exists_not_mem_subspaces H hH
  exact ⟨s, (sectionEvalDual_eq_zero_iff ℂ L y₀ s).mp hsK, fun α h0 =>
    hsH α (LinearMap.mem_ker.mpr ((sectionEvalDual_eq_zero_iff ℂ L (y α) s).mpr h0))⟩

/-- **Question 2 (affirmative)**: `f(p_1), ..., f(p_n)` are projectively linearly independent for
all `z ∈ C_n(X)` and the leave-one-out points `p_i = [(z_1, ..., ẑ_i, ..., z_n)]`. -/
private theorem leaveOneOut_independent {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ⊤ X] (L : X → Type*) [∀ x, TopologicalSpace (L x)]
    [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] [ContMDiffVectorBundle ⊤ ℂ L 𝓘(ℂ, ℂ)]
    (hVA : IsVeryAmple ℂ L) {d : ℕ} [ChartedSpace (Fin d → ℂ) (SymProd X d)]
    (SL : SymProd X d → Type*) [∀ p, TopologicalSpace (SL p)]
    [∀ p, AddCommGroup (SL p)] [∀ p, Module ℂ (SL p)]
    [TopologicalSpace (TotalSpace ℂ SL)] [FiberBundle ℂ SL] [VectorBundle ℂ ℂ SL]
    (hSL : IsSymLineBundle L d SL) (hbp : IsBasepointFree (Fin d → ℂ) SL)
    {z : Fin (d + 1) → X} (hz : z ∈ ConfigSpace X (d + 1)) :
    Projectivization.Independent
      (fun i : Fin (d + 1) => kodairaMap (Fin d → ℂ) SL hbp (leaveOneOutPoint z i)) := by
  obtain ⟨_, φ, hφeq, hφhol⟩ := hSL
  refine kodaira_independent_of_dual_sections (Fin d → ℂ) SL hbp (leaveOneOutPoint z) fun i₀ => ?_
  obtain ⟨s, hs0, hsne⟩ := exists_section_zero_at_ne_zero_on L hVA (z i₀)
    (fun j : Fin d => z (i₀.succAbove j))
    (fun j => hz.ne (Fin.succAbove_ne i₀ j))
  refine ⟨powSection L SL φ hφeq hφhol s, ?_, fun i hi => ?_⟩
  · intro h0
    obtain ⟨j, hj⟩ := (powSection_eq_zero_iff L SL φ hφeq hφhol s _).mp h0
    exact hsne j hj
  · refine (powSection_eq_zero_iff L SL φ hφeq hφhol s _).mpr ?_
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi.symm
    exact ⟨j, hj.symm ▸ hs0⟩

/-- **Modified Question 2 (affirmative)**: `f(p_1), ..., f(p_n)` are projectively linearly
independent for all `z ∈ C_n(X)` and the diagonal points `p_i = [(z_i, ..., z_i)]`. -/
private theorem diagonal_independent {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ⊤ X] (L : X → Type*) [∀ x, TopologicalSpace (L x)]
    [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] [ContMDiffVectorBundle ⊤ ℂ L 𝓘(ℂ, ℂ)]
    (hVA : IsVeryAmple ℂ L) {d : ℕ} [ChartedSpace (Fin d → ℂ) (SymProd X d)]
    (SL : SymProd X d → Type*) [∀ p, TopologicalSpace (SL p)]
    [∀ p, AddCommGroup (SL p)] [∀ p, Module ℂ (SL p)]
    [TopologicalSpace (TotalSpace ℂ SL)] [FiberBundle ℂ SL] [VectorBundle ℂ ℂ SL]
    (hSL : IsSymLineBundle L d SL) (hbp : IsBasepointFree (Fin d → ℂ) SL)
    {z : Fin (d + 1) → X} (hz : z ∈ ConfigSpace X (d + 1)) :
    Projectivization.Independent
      (fun i : Fin (d + 1) => kodairaMap (Fin d → ℂ) SL hbp (diagonalPoint z i)) := by
  obtain ⟨_, φ, hφeq, hφhol⟩ := hSL
  refine kodaira_independent_of_dual_sections (Fin d → ℂ) SL hbp (diagonalPoint z) fun i₀ => ?_
  have hex : ∀ j : Fin d, ∃ s : ContMDiffSection 𝓘(ℂ, ℂ) ℂ ⊤ L,
      s (z (i₀.succAbove j)) = 0 ∧ s (z i₀) ≠ 0 := fun j => by
    obtain ⟨s, hs0, hsne⟩ := exists_section_zero_at_ne_zero_on L hVA (z (i₀.succAbove j))
      (fun _ : Unit => z i₀) (fun _ => hz.ne (Fin.succAbove_ne i₀ j).symm)
    exact ⟨s, hs0, hsne ()⟩
  choose s hs0 hsne using hex
  refine ⟨symmetrizedSection L SL φ hφeq hφhol s, ?_, fun i hi => ?_⟩
  · have hdp0 : φ (fun _ : Fin d => z i₀)
        (symmetrizedSection L SL φ hφeq hφhol s (symQuot d fun _ : Fin d => z i₀)) =
        ∑ pe : Equiv.Perm (Fin d),
          PiTensorProduct.tprod ℂ fun l => s (pe l) (z i₀) :=
      descendSection_apply_phi L SL φ hφeq hφhol _ _ _ (fun _ : Fin d => z i₀)
    have hbt0 : ∀ pe : Equiv.Perm (Fin d),
        boxTrivEquiv L (fun l : Fin d => mem_baseSet_trivializationAt ℂ L (z i₀))
          (PiTensorProduct.tprod ℂ fun l => s (pe l) (z i₀)) =
          ∏ l : Fin d, sectionEvalDual ℂ L (z i₀) (s (pe l)) := fun pe => by
      simp [boxTrivEquiv, boxScalarMap, sectionEvalDual]
    rw [diagonalPoint, ne_eq, ← boxCoord_diag_eq_zero_iff L SL φ (fun _ : Fin d => z i₀),
      hdp0, map_sum]
    simp_rw [hbt0]
    have hperm : ∀ pe : Equiv.Perm (Fin d),
        (∏ l : Fin d, sectionEvalDual ℂ L (z i₀) (s (pe l))) =
          ∏ l : Fin d, sectionEvalDual ℂ L (z i₀) (s l) := fun pe =>
      Equiv.prod_comp pe fun l => sectionEvalDual ℂ L (z i₀) (s l)
    change (∑ pe : Equiv.Perm (Fin d), ∏ l : Fin d, sectionEvalDual ℂ L (z i₀) (s (pe l))) ≠ 0
    simp_rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
      (Finset.prod_ne_zero_iff.mpr fun l _ =>
        mt (sectionEvalDual_eq_zero_iff ℂ L (z i₀) (s l)).mp (hsne l))
  · have hdpi : φ (fun _ : Fin d => z i)
        (symmetrizedSection L SL φ hφeq hφhol s (symQuot d fun _ : Fin d => z i)) =
        ∑ pe : Equiv.Perm (Fin d),
          PiTensorProduct.tprod ℂ fun l => s (pe l) (z i) :=
      descendSection_apply_phi L SL φ hφeq hφhol _ _ _ (fun _ : Fin d => z i)
    have hbti : ∀ pe : Equiv.Perm (Fin d),
        boxTrivEquiv L (fun l : Fin d => mem_baseSet_trivializationAt ℂ L (z i))
          (PiTensorProduct.tprod ℂ fun l => s (pe l) (z i)) =
          ∏ l : Fin d, sectionEvalDual ℂ L (z i) (s (pe l)) := fun pe => by
      simp [boxTrivEquiv, boxScalarMap, sectionEvalDual]
    rw [diagonalPoint, ← boxCoord_diag_eq_zero_iff L SL φ (fun _ : Fin d => z i),
      hdpi, map_sum]
    simp_rw [hbti]
    obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq hi
    change (∑ pe : Equiv.Perm (Fin d), ∏ l : Fin d, sectionEvalDual ℂ L (z i) (s (pe l))) = 0
    refine Finset.sum_eq_zero fun pe _ =>
      Finset.prod_eq_zero (Finset.mem_univ (pe.symm j₀)) ?_
    simp [← hj₀, (sectionEvalDual_eq_zero_iff ℂ L (z (i₀.succAbove j₀)) (s j₀)).mpr (hs0 j₀)]

end Mo364817

open OMA.S_mo_364817 in
theorem OMA.solution : type_of% @OMA.S_mo_364817.main := by
  intro X _ _ _ _ _ _ _ L _ _ _ _ _ _ _ hVA d _
  refine ⟨?_, ?_⟩
  · obtain ⟨hCS, hSym⟩ := Mo364817.exists_symComplexManifold X d
    refine ⟨hCS, ?_⟩
    refine ⟨hSym, ?_⟩
    obtain ⟨SL, hTF, hAG, hM, hTS, hFB, hVB, hCMD, φ, hφeq, hφhol⟩ :=
      @Mo364817.exists_symLineBundle X _ _ _ _ L _ _ _ _ _ _ _ d hCS hSym
    exact ⟨SL, hTF, hAG, hM, hTS, hFB, hVB, hCMD, φ, hφeq, hφhol⟩
  · intro hCS hSym SL _ _ _ _ _ _ _ hSL
    obtain ⟨hfin, hbp, hemb⟩ := Mo364817.symLineBundle_isVeryAmple L hVA d hSym SL hSL
    exact ⟨⟨hfin, hbp, hemb⟩, hbp, hemb,
      fun z hz => Mo364817.leaveOneOut_independent L hVA SL hSL hbp hz,
      fun z hz => Mo364817.diagonal_independent L hVA SL hSL hbp hz⟩
