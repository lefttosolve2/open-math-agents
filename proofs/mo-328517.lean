import OMAStatements.S_mo_328517

/-!
# Disproof of `mo-328517`: Separating vector on an SOT-dense `*-subalgebra`

Let `I := ULift.{u} ℝ` and `H := lp (fun _ : I => ℂ) 2` (a complex Hilbert space in `Type u`).
- `M : VonNeumannAlgebra H` is the algebra of bounded diagonal operators
  `{T : H →L[ℂ] H | ∃ a : I → ℂ, ∀ f i, T f i = a i * f i}`.
  It equals its own commutant (`Set.centralizer M = M`), hence is a von Neumann algebra.
- `U : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)` is the subalgebra of diagonal operators with
  continuous bounded symbol `f : ℝ → ℂ`.
- `U` is SOT-dense in `M`: given `A ∈ M` (with symbol `a`, `‖a i‖ ≤ ‖A‖`), a finite subset
  `G ⊆ H`, and `ε > 0`, choose a finite `F ⊆ I` capturing all but `η` of the `ℓ²` mass of each
  `v ∈ G`, and construct a continuous bounded symbol `f` with `‖f‖_∞ ≤ ‖A‖` agreeing with `a` on
  `F` via disjoint piecewise-linear tents around the points of `F`.
- `U` has a separating vector `x₀ ∈ H` supported on the countable dense set `ℚ ⊆ ℝ` with
  `x₀ (ULift.up q) = (1/2)^(Encodable.encode q) > 0`: if `M_f x₀ = 0`, then `f = 0` on `ℚ`,
  hence `f = 0` everywhere by continuity.
- `M` has no separating vector: every `y ∈ H` has countable support, whereas `I = ULift ℝ` is
  uncountable, so some `i₀ : I` satisfies `y i₀ = 0`, and the nonzero rank-1 diagonal projection
  `P_{i₀} ∈ M` annihilates `y`.
-/

namespace OMA.Mo328517Disproof

open Set OMA.S_mo_328517
open scoped Classical

universe u

private abbrev Idx : Type u := ULift.{u} ℝ
private abbrev Hilb : Type u := lp (fun _ : Idx.{u} => ℂ) 2

private lemma two_toReal : ((2 : ENNReal).toReal) = (2 : ℝ) := by norm_num

private lemma memℓp_of_bounded_mul (a : Idx.{u} → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ i, ‖a i‖ ≤ C) (f : Hilb.{u}) :
    Memℓp (fun i => a i * f i) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hf := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp f.2
  simp only [two_toReal, Real.rpow_two] at hf ⊢
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) (hf.mul_left (C ^ 2))
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (ha i) 2) (sq_nonneg _)

private lemma norm_diag_le (a : Idx.{u} → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ i, ‖a i‖ ≤ C) (f : Hilb.{u}) :
    ‖(⟨fun i => a i * f i, memℓp_of_bounded_mul a C hC ha f⟩ : Hilb.{u})‖ ≤ C * ‖f‖ := by
  have h1 : ‖(⟨fun i => a i * f i, memℓp_of_bounded_mul a C hC ha f⟩ : Hilb.{u})‖ ^ 2 ≤
      (C * ‖f‖) ^ 2 := by
    have hL : ‖(⟨fun i => a i * f i, memℓp_of_bounded_mul a C hC ha f⟩ : Hilb.{u})‖ ^ 2 =
        ∑' i, ‖a i * f i‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        (⟨fun i => a i * f i, memℓp_of_bounded_mul a C hC ha f⟩ : Hilb.{u})
      simpa [two_toReal] using h
    have hR : ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) f
      simpa [two_toReal] using h
    rw [hL, mul_pow, hR, ← tsum_mul_left]
    have hsum1 : Summable (fun i => ‖a i * f i‖ ^ 2) := by
      have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp
        (memℓp_of_bounded_mul a C hC ha f)
      simpa [two_toReal] using h
    have hsum2 : Summable (fun i => C ^ 2 * ‖f i‖ ^ 2) := by
      have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp f.2
      exact (by simpa [two_toReal] using h : Summable (fun i => ‖f i‖ ^ 2)).mul_left (C ^ 2)
    refine hsum1.tsum_le_tsum (fun i => ?_) hsum2
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (ha i) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (⟨fun i => a i * f i, memℓp_of_bounded_mul a C hC ha f⟩ : Hilb.{u}),
    mul_nonneg hC (norm_nonneg f)]

private noncomputable def diagOp (a : Idx.{u} → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ i, ‖a i‖ ≤ C) : Hilb.{u} →L[ℂ] Hilb.{u} :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun i => a i * f i, memℓp_of_bounded_mul a C hC ha f⟩
      map_add' := fun f g => by ext i; change a i * (f i + g i) = a i * f i + a i * g i; ring
      map_smul' := fun c f => by ext i; change a i * (c * f i) = c * (a i * f i); ring }
    C (norm_diag_le a C hC ha)

private lemma diagOp_apply (a : Idx.{u} → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ i, ‖a i‖ ≤ C) (f : Hilb.{u}) (i : Idx.{u}) :
    diagOp a C hC ha f i = a i * f i := rfl

private noncomputable def projOp (i₀ : Idx.{u}) : Hilb.{u} →L[ℂ] Hilb.{u} :=
  diagOp (fun i => if i = i₀ then 1 else 0) 1 (by norm_num) (fun i => by
    split_ifs <;> simp)

private lemma projOp_apply (i₀ : Idx.{u}) (f : Hilb.{u}) (i : Idx.{u}) :
    projOp i₀ f i = (if i = i₀ then 1 else 0) * f i := rfl

private lemma projOp_eq_smul_single (i₀ : Idx.{u}) (f : Hilb.{u}) :
    projOp i₀ f = f i₀ • lp.single 2 i₀ (1 : ℂ) := by
  ext i
  rw [projOp_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply]
  by_cases h : i = i₀
  · subst h; simp
  · simp [h]

private def diagSet : Set (Hilb.{u} →L[ℂ] Hilb.{u}) :=
  {T | ∃ a : Idx.{u} → ℂ, ∀ (f : Hilb.{u}) (i : Idx.{u}), T f i = a i * f i}

private lemma projOp_mem_diagSet (i₀ : Idx.{u}) : projOp i₀ ∈ diagSet.{u} :=
  ⟨fun i => if i = i₀ then 1 else 0, fun f i => rfl⟩

private lemma centralizer_diagSet : Set.centralizer diagSet.{u} = diagSet.{u} := by
  ext T
  constructor
  · intro hT
    refine ⟨fun i => T (lp.single 2 i 1) i, fun f i => ?_⟩
    have hcomm := hT (projOp i) (projOp_mem_diagSet i)
    have h1 : (projOp i * T) f = (T * projOp i) f := by rw [hcomm]
    have h2 : projOp i (T f) i = T (projOp i f) i := congr_arg (fun v : Hilb.{u} => v i) h1
    rw [projOp_apply, if_pos rfl, one_mul, projOp_eq_smul_single, map_smul, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, mul_comm] at h2
    exact h2
  · rintro ⟨a, ha⟩ S ⟨b, hb⟩
    ext f i
    change S (T f) i = T (S f) i
    rw [hb, ha, ha, hb]
    ring

private lemma star_mem_diagSet {T : Hilb.{u} →L[ℂ] Hilb.{u}}
    {a : Idx.{u} → ℂ} (ha : ∀ (f : Hilb.{u}) (i : Idx.{u}), T f i = a i * f i) :
    ∀ (f : Hilb.{u}) (i : Idx.{u}), (star T) f i = star (a i) * f i := by
  intro f i
  have hsingle : T (lp.single 2 i (1 : ℂ)) = lp.single 2 i (a i) := by
    ext j
    rw [ha, lp.single_apply, lp.single_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have hadj : inner ℂ (lp.single 2 i (1 : ℂ)) ((star T) f) =
      inner ℂ (T (lp.single 2 i (1 : ℂ))) f := by
    change inner ℂ (lp.single 2 i (1 : ℂ)) (ContinuousLinearMap.adjoint T f) =
      inner ℂ (T (lp.single 2 i (1 : ℂ))) f
    exact (ContinuousLinearMap.adjoint_inner_right T (lp.single 2 i (1 : ℂ)) f)
  rw [hsingle, lp.inner_single_left, lp.inner_single_left] at hadj
  simpa [Complex.inner, mul_comm] using hadj

private noncomputable def diagVN : VonNeumannAlgebra Hilb.{u} where
  carrier := diagSet.{u}
  mul_mem' := by
    rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨fun i => a i * b i, fun f i => by
      change _ = _
      rw [ContinuousLinearMap.mul_apply, ha, hb]; ring⟩
  one_mem' := ⟨fun _ => 1, fun f i => by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨fun i => a i + b i, fun f i => by
      simp [ha, hb, add_mul]⟩
  zero_mem' := ⟨fun _ => 0, fun f i => by simp⟩
  algebraMap_mem' := fun c => ⟨fun _ => c, fun f i => by simp⟩
  star_mem' := by
    rintro T ⟨a, ha⟩
    exact ⟨fun i => star (a i), star_mem_diagSet ha⟩
  centralizer_centralizer' := by
    rw [centralizer_diagSet, centralizer_diagSet]

private noncomputable def contSubalg : NonUnitalStarSubalgebra ℂ (Hilb.{u} →L[ℂ] Hilb.{u}) where
  carrier := {T | ∃ f : ℝ → ℂ, Continuous f ∧ ∀ (v : Hilb.{u}) (i : Idx.{u}), T v i = f i.down * v i}
  mul_mem' := by
    rintro _ _ ⟨f, hf, hT1⟩ ⟨g, hg, hT2⟩
    exact ⟨fun t => f t * g t, hf.mul hg, fun v i => by
      rw [ContinuousLinearMap.mul_apply, hT1, hT2]; ring⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, hT1⟩ ⟨g, hg, hT2⟩
    exact ⟨fun t => f t + g t, hf.add hg, fun v i => by
      simp [hT1, hT2, add_mul]⟩
  zero_mem' := ⟨fun _ => 0, continuous_const, fun v i => by simp⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, hT⟩
    exact ⟨fun t => c * f t, continuous_const.mul hf, fun v i => by
      simp [hT, mul_assoc]⟩
  star_mem' := by
    rintro T ⟨f, hf, hT⟩
    exact ⟨fun t => star (f t), continuous_star.comp hf, star_mem_diagSet hT⟩

private lemma contSubalg_subset :
    (contSubalg.{u} : Set (Hilb.{u} →L[ℂ] Hilb.{u})) ⊆ diagVN.{u} := by
  rintro T ⟨f, _, hT⟩
  exact ⟨fun i => f i.down, hT⟩

private lemma symbol_norm_le {T : Hilb.{u} →L[ℂ] Hilb.{u}} {a : Idx.{u} → ℂ}
    (ha : ∀ (v : Hilb.{u}) (i : Idx.{u}), T v i = a i * v i) (i : Idx.{u}) :
    ‖a i‖ ≤ ‖T‖ := by
  let v : Hilb.{u} := lp.single 2 i (1 : ℂ)
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) v
      simp only [two_toReal, Real.rpow_two] at h
      rw [h, tsum_eq_single i]
      · simp [v, lp.single_apply]
      · intro j hj
        simp [v, lp.single_apply, hj]
    nlinarith [norm_nonneg v]
  have h1 : ‖a i‖ ^ 2 ≤ ‖T v‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (T v)
    simp only [two_toReal, Real.rpow_two] at h
    rw [h]
    have hsum : Summable (fun j : Idx.{u} => ‖(T v) j‖ ^ 2) := by
      have hs := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp (T v).2
      simpa [two_toReal] using hs
    have hle : ‖(T v) i‖ ^ 2 ≤ ∑' j : Idx.{u}, ‖(T v) j‖ ^ 2 :=
      hsum.le_tsum i (fun j _ => sq_nonneg _)
    have hcoord : (T v) i = a i := by
      rw [ha, show v i = 1 by simp [v, lp.single_apply], mul_one]
    rwa [hcoord] at hle
  have h2 : ‖T v‖ ≤ ‖T‖ := by
    have hle := T.le_opNorm v
    rwa [hv_norm, mul_one] at hle
  nlinarith [norm_nonneg (a i), norm_nonneg (T v), norm_nonneg T]

private lemma exists_sep_delta (S : Finset ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * δ ≤ |x - y| := by
  by_cases h : S.offDiag.Nonempty
  · let m := S.offDiag.inf' h (fun p => |p.1 - p.2|)
    have hm : 0 < m := by
      rw [Finset.lt_inf'_iff]
      intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      exact abs_pos.mpr (sub_ne_zero.mpr hne)
    refine ⟨m / 2, by linarith, fun x hx y hy hxy => ?_⟩
    have hle : m ≤ |x - y| :=
      Finset.inf'_le (f := fun p : ℝ × ℝ => |p.1 - p.2|) (b := (x, y))
        (Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩)
    linarith
  · refine ⟨1, by norm_num, fun x hx y hy hxy => ?_⟩
    exfalso
    exact h ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩⟩

private lemma exists_cont_interp (a : Idx.{u} → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ i, ‖a i‖ ≤ C) (F : Finset Idx.{u}) :
    ∃ f : ℝ → ℂ, Continuous f ∧ (∀ t, ‖f t‖ ≤ C) ∧ (∀ i ∈ F, f i.down = a i) := by
  let S : Finset ℝ := F.image ULift.down
  obtain ⟨δ, hδ, hsep⟩ := exists_sep_delta S
  let tent : ℝ → ℝ → ℝ := fun x t => max 0 (1 - |t - x| / δ)
  let f : ℝ → ℂ := fun t => ∑ x ∈ S, a (ULift.up x) * (tent x t : ℂ)
  refine ⟨f, ?_, ?_, ?_⟩
  · refine continuous_finset_sum S fun x _ => ?_
    refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
    exact continuous_const.max (continuous_const.sub
      (((continuous_id.sub continuous_const).abs).div_const δ))
  · intro t
    by_cases hex : ∃ x ∈ S, |t - x| < δ
    · obtain ⟨x₀, hx₀S, hlt₀⟩ := hex
      have hsum : f t = a (ULift.up x₀) * (tent x₀ t : ℂ) := by
        refine Finset.sum_eq_single x₀ (fun y hyS hyne => ?_) (fun hnot => absurd hx₀S hnot)
        have hdist : 2 * δ ≤ |x₀ - y| := hsep x₀ hx₀S y hyS (Ne.symm hyne)
        have htri : |x₀ - y| ≤ |t - x₀| + |t - y| := by
          have : x₀ - y = (t - y) - (t - x₀) := by ring
          rw [this]
          calc |(t - y) - (t - x₀)| ≤ |t - y| + |t - x₀| := abs_sub _ _
            _ = |t - x₀| + |t - y| := add_comm _ _
        have hge : δ ≤ |t - y| := by linarith
        have hdiv : 1 ≤ |t - y| / δ := (one_le_div hδ).mpr hge
        have htent0 : tent y t = 0 := max_eq_left (by linarith)
        simp [htent0]
      rw [hsum, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have ht0 : 0 ≤ tent x₀ t := le_max_left _ _
      have ht1 : tent x₀ t ≤ 1 := by
        apply max_le (by norm_num)
        have : 0 ≤ |t - x₀| / δ := div_nonneg (abs_nonneg _) (le_of_lt hδ)
        linarith
      rw [abs_of_nonneg ht0]
      calc ‖a (ULift.up x₀)‖ * tent x₀ t ≤ C * 1 :=
            mul_le_mul (ha _) ht1 ht0 hC
        _ = C := mul_one C
    · push Not at hex
      have hzero : f t = 0 := by
        refine Finset.sum_eq_zero fun y hyS => ?_
        have hge : δ ≤ |t - y| := hex y hyS
        have hdiv : 1 ≤ |t - y| / δ := (one_le_div hδ).mpr hge
        have htent0 : tent y t = 0 := max_eq_left (by linarith)
        simp [htent0]
      rw [hzero, norm_zero]
      exact hC
  · intro i hiF
    have hiS : i.down ∈ S := Finset.mem_image_of_mem ULift.down hiF
    have hsum : f i.down = a (ULift.up i.down) * (tent i.down i.down : ℂ) := by
      refine Finset.sum_eq_single i.down (fun y hyS hyne => ?_) (fun hnot => absurd hiS hnot)
      have hdist : 2 * δ ≤ |i.down - y| := hsep i.down hiS y hyS (Ne.symm hyne)
      have hdiv : 1 ≤ |i.down - y| / δ := (one_le_div hδ).mpr (by linarith)
      have htent0 : tent y i.down = 0 := max_eq_left (by linarith)
      simp [htent0]
    rw [hsum]
    have htent1 : tent i.down i.down = 1 := by
      simp [tent]
    simp [htent1]

private lemma sot_dense :
    ∀ A ∈ diagVN.{u}, (fun x : Hilb.{u} => A x) ∈
      closure ((fun T : Hilb.{u} →L[ℂ] Hilb.{u} => fun x => T x) '' contSubalg.{u}) := by
  rintro A ⟨a, ha⟩
  rw [mem_closure_iff_nhds]
  intro W hW
  rw [nhds_pi, Filter.mem_pi] at hW
  obtain ⟨G, hG_fin, t, ht_nhds, hGt_sub⟩ := hW
  have hε : ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ G, Metric.ball (A v) ε ⊆ t v := by
    have hball : ∀ v : G, ∃ ε : ℝ, 0 < ε ∧ Metric.ball (A v.1) ε ⊆ t v.1 := fun v =>
      Metric.mem_nhds_iff.mp (ht_nhds v.1)
    choose εfun hεpos hεsub using hball
    letI : Fintype G := hG_fin.fintype
    by_cases hne : G.Nonempty
    · have hne' : (Finset.univ : Finset G).Nonempty := by
        obtain ⟨v, hv⟩ := hne
        exact ⟨⟨v, hv⟩, Finset.mem_univ _⟩
      refine ⟨(Finset.univ : Finset G).inf' hne' εfun, ?_, ?_⟩
      · rw [Finset.lt_inf'_iff]
        intro v _; exact hεpos v
      · intro v hv
        refine Set.Subset.trans (Metric.ball_subset_ball ?_) (hεsub ⟨v, hv⟩)
        exact Finset.inf'_le εfun (Finset.mem_univ ⟨v, hv⟩)
    · refine ⟨1, by norm_num, fun v hv => absurd ⟨v, hv⟩ hne⟩
  obtain ⟨ε, hεpos, hεsub⟩ := hε
  let C : ℝ := ‖A‖
  have hC : 0 ≤ C := norm_nonneg A
  have ha_bd : ∀ i, ‖a i‖ ≤ C := symbol_norm_le ha
  let η : ℝ := ε ^ 2 / (4 * C ^ 2 + 1)
  have hηpos : 0 < η := by positivity
  have hfin_tail : ∀ v : G, ∃ Fv : Finset Idx.{u},
      (∑' i : Idx.{u}, ‖v.1 i‖ ^ 2) - ∑ i ∈ Fv, ‖v.1 i‖ ^ 2 < η := by
    intro v
    have hsum : Summable (fun i : Idx.{u} => ‖v.1 i‖ ^ 2) := by
      have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp v.1.2
      simpa [two_toReal] using h
    have hmem := (Metric.tendsto_atTop.mp hsum.hasSum) η hηpos
    obtain ⟨Fv, hFv⟩ := hmem
    refine ⟨Fv, ?_⟩
    have hdist := hFv Fv le_rfl
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  choose Ffun hFfun using hfin_tail
  letI : Fintype G := hG_fin.fintype
  let F : Finset Idx.{u} := Finset.univ.biUnion Ffun
  obtain ⟨f, hf_cont, hf_bd, hf_eq⟩ := exists_cont_interp a C hC ha_bd F
  let T : Hilb.{u} →L[ℂ] Hilb.{u} := diagOp (fun i => f i.down) C hC (fun i => hf_bd i.down)
  have hT_mem : T ∈ contSubalg.{u} := ⟨f, hf_cont, fun v i => rfl⟩
  refine ⟨fun v => T v, ?_, ⟨T, hT_mem, rfl⟩⟩
  refine hGt_sub fun v hvG => hεsub v hvG ?_
  rw [Metric.mem_ball, dist_eq_norm]
  have hsq : ‖T v - A v‖ ^ 2 < ε ^ 2 := by
    have hnorm : ‖T v - A v‖ ^ 2 = ∑' i : Idx.{u}, ‖(T v - A v) i‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (T v - A v)
      simpa [two_toReal] using h
    rw [hnorm]
    have hsum_v : Summable (fun i : Idx.{u} => ‖v i‖ ^ 2) := by
      have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp v.2
      simpa [two_toReal] using h
    have hsum_diff : Summable (fun i : Idx.{u} => ‖(T v - A v) i‖ ^ 2) := by
      have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp (T v - A v).2
      simpa [two_toReal] using h
    let tailv : Idx.{u} → ℝ := fun i => if i ∈ F then 0 else ‖v i‖ ^ 2
    have hsum_tailv : Summable tailv := by
      refine Summable.of_nonneg_of_le (fun i => by dsimp [tailv]; split_ifs <;> positivity)
        (fun i => by dsimp [tailv]; split_ifs <;> [exact sq_nonneg _; exact le_rfl]) hsum_v
    have hle_pt : ∀ i : Idx.{u}, ‖(T v - A v) i‖ ^ 2 ≤ (2 * C) ^ 2 * tailv i := by
      intro i
      have hcoord : (T v - A v) i = (f i.down - a i) * v i := by
        simp [T, diagOp_apply, ha, sub_mul]
      rw [hcoord]
      by_cases hi : i ∈ F
      · simp [tailv, hi, hf_eq i hi]
      · simp only [tailv, if_neg hi, norm_mul, mul_pow]
        have hdiff_le : ‖f i.down - a i‖ ≤ 2 * C := by
          calc ‖f i.down - a i‖ ≤ ‖f i.down‖ + ‖a i‖ := norm_sub_le _ _
            _ ≤ C + C := add_le_add (hf_bd i.down) (ha_bd i)
            _ = 2 * C := by ring
        have hsq_le : ‖f i.down - a i‖ ^ 2 ≤ (2 * C) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hdiff_le 2
        nlinarith [sq_nonneg ‖v i‖]
    have htsum_tail : (∑' i : Idx.{u}, tailv i) = (∑' i : Idx.{u}, ‖v i‖ ^ 2) - ∑ i ∈ F, ‖v i‖ ^ 2 := by
      have hadd : ∀ i, tailv i + (if i ∈ F then ‖v i‖ ^ 2 else 0) = ‖v i‖ ^ 2 := by
        intro i; dsimp [tailv]; split_ifs <;> ring
      have hsum_fin : Summable (fun i : Idx.{u} => if i ∈ F then ‖v i‖ ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := F) (fun i hi => if_neg hi)
      have h1 : (∑' i, tailv i) + (∑' i, if i ∈ F then ‖v i‖ ^ 2 else 0) = ∑' i, ‖v i‖ ^ 2 := by
        rw [← hsum_tailv.tsum_add hsum_fin]
        exact tsum_congr hadd
      have h2 : (∑' i : Idx.{u}, if i ∈ F then ‖v i‖ ^ 2 else 0) = ∑ i ∈ F, ‖v i‖ ^ 2 := by
        rw [tsum_eq_sum (s := F) (fun i hi => if_neg hi)]
        exact Finset.sum_congr rfl fun i hi => if_pos hi
      linarith
    have hF_sub : Ffun ⟨v, hvG⟩ ⊆ F := Finset.subset_biUnion_of_mem Ffun (Finset.mem_univ _)
    have hsum_mono : ∑ i ∈ Ffun ⟨v, hvG⟩, ‖v i‖ ^ 2 ≤ ∑ i ∈ F, ‖v i‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hF_sub (fun _ _ _ => sq_nonneg _)
    have htail_lt : (∑' i : Idx.{u}, tailv i) < η := by
      rw [htsum_tail]
      linarith [hFfun ⟨v, hvG⟩]
    calc (∑' i : Idx.{u}, ‖(T v - A v) i‖ ^ 2)
        ≤ ∑' i : Idx.{u}, (2 * C) ^ 2 * tailv i :=
          hsum_diff.tsum_le_tsum hle_pt (hsum_tailv.mul_left _)
      _ = (2 * C) ^ 2 * ∑' i : Idx.{u}, tailv i := tsum_mul_left
      _ ≤ (4 * C ^ 2) * η := by
          have : (2 * C) ^ 2 = 4 * C ^ 2 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (le_of_lt htail_lt) (by positivity)
      _ < ε ^ 2 := by
          dsimp [η]
          have hden : 0 < 4 * C ^ 2 + 1 := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hden]
          nlinarith [sq_pos_of_pos hεpos]
  nlinarith [norm_nonneg (T v - A v), hεpos]

private noncomputable def sepFun : Idx.{u} → ℂ := fun i =>
  if h : ∃ q : ℚ, (q : ℝ) = i.down then
    ((1 / 2 : ℝ) ^ (Encodable.encode (Classical.choose h)) : ℂ)
  else 0

private lemma sepFun_rat (q : ℚ) :
    sepFun.{u} (ULift.up.{u} (q : ℝ)) = ((1 / 2 : ℝ) ^ (Encodable.encode q) : ℂ) := by
  unfold sepFun
  have h : ∃ r : ℚ, (r : ℝ) = (ULift.up.{u} (q : ℝ)).down := ⟨q, rfl⟩
  rw [dif_pos h]
  have heq : Classical.choose h = q := Rat.cast_injective (Classical.choose_spec h)
  rw [heq]

private lemma sepFun_memℓp : Memℓp sepFun.{u} 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [two_toReal, Real.rpow_two]
  have hgeom : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ n) ^ 2) := by
    have : (fun n : ℕ => ((1 / 2 : ℝ) ^ n) ^ 2) = fun n => (1 / 4 : ℝ) ^ n := by
      ext n; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hcomp : Summable (fun q : ℚ => ((1 / 2 : ℝ) ^ (Encodable.encode q)) ^ 2) :=
    hgeom.comp_injective Encodable.encode_injective
  have hinj : Function.Injective (fun q : ℚ => (ULift.up.{u} (q : ℝ) : Idx.{u})) :=
    fun q1 q2 h => Rat.cast_injective (congr_arg ULift.down h)
  rw [← Function.Injective.summable_iff hinj (fun i hi => by
    have hnot : ¬ ∃ q : ℚ, (q : ℝ) = i.down := by
      rintro ⟨q, hq⟩
      exact hi ⟨q, ULift.ext _ _ hq⟩
    have h0 : sepFun.{u} i = 0 := by unfold sepFun; rw [dif_neg hnot]
    simp [h0])]
  refine hcomp.congr fun q => ?_
  simp only [Function.comp_apply]
  rw [sepFun_rat.{u}]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (Encodable.encode q) := by positivity
  simp [Complex.norm_real, abs_of_nonneg hnn]

private noncomputable def sepVec : Hilb.{u} := ⟨sepFun.{u}, sepFun_memℓp⟩

private lemma sepVec_separates :
    Separates (contSubalg.{u} : Set (Hilb.{u} →L[ℂ] Hilb.{u})) sepVec.{u} := by
  rintro T ⟨f, hf_cont, hT⟩ hTx
  have hf_rat : ∀ q : ℚ, f (q : ℝ) = 0 := by
    intro q
    have hcoord : T sepVec.{u} (ULift.up.{u} (q : ℝ)) = 0 := by
      rw [hTx]; rfl
    rw [hT] at hcoord
    change f (q : ℝ) * sepFun.{u} (ULift.up.{u} (q : ℝ)) = 0 at hcoord
    rw [sepFun_rat.{u}] at hcoord
    have hne : ((1 / 2 : ℝ) ^ (Encodable.encode q) : ℂ) ≠ 0 := by
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (Encodable.encode q) := by positivity
      exact_mod_cast hpos.ne'
    exact (mul_eq_zero.mp hcoord).resolve_right hne
  have hf_zero : f = fun _ => 0 := by
    exact Rat.denseRange_cast.equalizer hf_cont continuous_const (funext hf_rat)
  ext v i
  rw [hT, hf_zero]
  simp

private lemma no_sep_diagVN :
    ¬ ∃ y : Hilb.{u}, Separates (diagVN.{u} : Set (Hilb.{u} →L[ℂ] Hilb.{u})) y := by
  rintro ⟨y, hy⟩
  have hsum : Summable (fun i : Idx.{u} => ‖y i‖ ^ 2) := by
    have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp y.2
    simpa [two_toReal] using h
  have hcnt : {i : Idx.{u} | ‖y i‖ ^ 2 ≠ 0}.Countable :=
    hsum.countable_support
  have hnot_univ : {i : Idx.{u} | ‖y i‖ ^ 2 ≠ 0} ≠ Set.univ := by
    intro huniv
    rw [huniv] at hcnt
    have hcntI : Countable Idx.{u} := Set.countable_univ_iff.mp hcnt
    have hcntR : Countable ℝ := Function.Injective.countable (f := ULift.up.{u}) ULift.up_injective
    exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hcntR)
  have hex : ∃ i₀ : Idx.{u}, y i₀ = 0 := by
    by_contra hall
    push Not at hall
    apply hnot_univ
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hall i))
  obtain ⟨i₀, hi₀⟩ := hex
  have hPy : projOp i₀ y = 0 := by
    ext i
    rw [projOp_apply]
    by_cases h : i = i₀
    · subst h; simp [hi₀]
    · simp [h]
  have hP0 : projOp i₀ = 0 := hy (projOp i₀) (projOp_mem_diagSet i₀) hPy
  have h1 : projOp i₀ (lp.single 2 i₀ (1 : ℂ)) i₀ = 0 := by
    rw [hP0]; rfl
  rw [projOp_apply, if_pos rfl, one_mul, lp.single_apply, Pi.single_eq_same] at h1
  exact one_ne_zero h1

end OMA.Mo328517Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328517.main) := by
  intro h
  exact OMA.Mo328517Disproof.no_sep_diagVN
    (h OMA.Mo328517Disproof.Hilb OMA.Mo328517Disproof.diagVN OMA.Mo328517Disproof.contSubalg
      OMA.Mo328517Disproof.contSubalg_subset OMA.Mo328517Disproof.sot_dense
      ⟨OMA.Mo328517Disproof.sepVec, OMA.Mo328517Disproof.sepVec_separates⟩)
