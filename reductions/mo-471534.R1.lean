import OMAStatements.S_mo_471534

-- Credit: @KHudali17 (claude-code, claude-opus-5-5)

/-! Very weak solutions for `div(a grad u) = d_k d_l f` from the first-order theory.
Solve `div(a grad w) = d_k(-f)` in `W^{1,p}`, put `H_i = sum_j (d_l a_ij) d_j w` (in `L^r`,
`1/r = 1/p + 1/n`, and `r > 1` exactly because `p > n/(n-1)`), solve `div(a grad z) = div(-H)`
in `W^{1,r}`, so `z` is in `L^p` by Sobolev, and take `u = z - d_l w`. The commutation
`int d_l w * d_j(a_ij d_i phi) = int d_j w * d_l(a_ij d_i phi)` and the integration by parts
for `z` use the density statement `H2`. `H1` is the background first-order solvability. -/

namespace OMA.R_mo_471534_R1
open OMA.S_mo_471534 MeasureTheory Filter Topology
open scoped BigOperators ENNReal

/-- Background W^{1,q} solvability (VMO / W^{1,n} coefficients, all 1 < q < oo) together with
the Sobolev embedding of the solution. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (a : Fin n → Fin n → Space n → ℝ), IsBoundedSobolev a →
    UniformlyElliptic a → ∀ q : ℝ, 1 < q → ∀ F : Fin n → Space n → ℝ,
      (∀ i, MemLp (F i) (ENNReal.ofReal q) (volume.restrict (unitBall n : Set (Space n)))) →
      ∃ (w : Space n → ℝ) (G : Fin n → Space n → ℝ),
        MemLp w (ENNReal.ofReal q) (volume.restrict (unitBall n : Set (Space n))) ∧
        (q < n → MemLp w (ENNReal.ofReal ((n : ℝ) * q / ((n : ℝ) - q)))
          (volume.restrict (unitBall n : Set (Space n)))) ∧
        (∀ j, MemLp (G j) (ENNReal.ofReal q) (volume.restrict (unitBall n : Set (Space n)))) ∧
        (∀ j (φ : TestFunction (unitBall n) ℝ ⊤),
          (∫ x in (unitBall n : Set (Space n)), G j x * φ x) =
            -∫ x in (unitBall n : Set (Space n)), w x * coordinateDerivative j φ x) ∧
        ∀ ψ : TestFunction (unitBall n) ℝ ⊤,
          (∑ i, ∑ j, ∫ x in (unitBall n : Set (Space n)),
            a i j x * G j x * coordinateDerivative i ψ x) =
            ∑ i, ∫ x in (unitBall n : Set (Space n)), F i x * coordinateDerivative i ψ x

/-- Density: a bounded W^{1,n} function times a test function is approximated by test
functions, in L^t (any finite t) and with first derivatives in L^s (s at most n). -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (b : Space n → ℝ) (β : Fin n → Space n → ℝ),
    MemLp b ⊤ (volume.restrict (unitBall n : Set (Space n))) → IsSobolevGradient b β →
    ∀ (ψ : TestFunction (unitBall n) ℝ ⊤) (s t : ℝ), 1 ≤ s → s ≤ n → 1 ≤ t →
      ∃ φ : ℕ → TestFunction (unitBall n) ℝ ⊤,
        Tendsto (fun m => eLpNorm (fun x => φ m x - b x * ψ x) (ENNReal.ofReal t)
          (volume.restrict (unitBall n : Set (Space n)))) atTop (𝓝 0) ∧
        ∀ j, Tendsto (fun m => eLpNorm (fun x => coordinateDerivative j (φ m) x -
          (β j x * ψ x + b x * coordinateDerivative j ψ x)) (ENNReal.ofReal s)
          (volume.restrict (unitBall n : Set (Space n)))) atTop (𝓝 0)

theorem dtest_spec {n : ℕ} (j : Fin n) (φ : TestFunction (unitBall n) ℝ ⊤) :
    ∃ ψ : TestFunction (unitBall n) ℝ ⊤, ∀ x, ψ x = coordinateDerivative j φ x := by
  refine ⟨⟨fun x => coordinateDerivative j φ x, ?_, ?_, ?_⟩, fun x => rfl⟩
  · unfold coordinateDerivative
    exact (φ.contDiff.fderiv_right le_rfl).clm_apply contDiff_const
  · exact φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) _
  · exact (tsupport_fderiv_apply_subset ℝ _).trans φ.tsupport_subset

theorem dsymm {n : ℕ} (i j : Fin n) (φ : TestFunction (unitBall n) ℝ ⊤) (x : Space n) :
    coordinateDerivative i (coordinateDerivative j φ) x =
      coordinateDerivative j (coordinateDerivative i φ) x := by
  have hd : ∀ v : Space n, (fun y => fderiv ℝ φ y v) = fun y => (fderiv ℝ φ y) v := fun v => rfl
  have hdiff : Differentiable ℝ (fderiv ℝ φ) :=
    (φ.contDiff.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable one_ne_zero
  have key : ∀ v w : Space n, fderiv ℝ (fun y => fderiv ℝ φ y v) x w = fderiv ℝ (fderiv ℝ φ) x w v :=
    fun v w => by
      rw [fderiv_clm_apply (hdiff x) (differentiableAt_const v)]
      simp
  unfold coordinateDerivative
  rw [key, key]
  exact ((φ.contDiff.contDiffAt (x := x)).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)) _ _

theorem finite_ball (n : ℕ) : IsFiniteMeasure (volume.restrict (unitBall n : Set (Space n))) := by
  refine ⟨?_⟩
  simp only [Measure.restrict_apply_univ]
  exact measure_ball_lt_top


theorem pair_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α} {P Q : ℝ≥0∞}
    [ENNReal.HolderConjugate P Q]
    {V h : α → ℝ} {hk : ℕ → α → ℝ} (hV : MemLp V P μ) (hh : MemLp h Q μ)
    (hhk : ∀ k, MemLp (hk k) Q μ)
    (hconv : Tendsto (fun k => eLpNorm (fun x => hk k x - h x) Q μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, V x * hk k x ∂μ) atTop (𝓝 (∫ x, V x * h x ∂μ)) := by
  refine tendsto_integral_of_L1' (fun x => V x * h x) (hV.1.mul hh.1)
    (Eventually.of_forall fun k => hV.integrable_mul (hhk k)) ?_
  have hb : ∀ k, eLpNorm ((fun x => V x * hk k x) - fun x => V x * h x) 1 μ ≤
      eLpNorm V P μ * eLpNorm (fun x => hk k x - h x) Q μ := by
    intro k
    have he : ((fun x => V x * hk k x) - fun x => V x * h x) =
        fun x => V x * (hk k x - h x) := by
      funext x; simp only [Pi.sub_apply]; ring
    rw [he]
    have := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := P) (q := Q) (r := 1) hV.1
      ((hhk k).1.sub hh.1) (fun a b : ℝ => a * b) 1
      (Eventually.of_forall fun x => by simp [nnnorm_mul])
    simp only [one_mul, ENNReal.coe_one] at this
    exact this
  have hlim : Tendsto (fun k => eLpNorm V P μ * eLpNorm (fun x => hk k x - h x) Q μ)
      atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul hconv (Or.inr hV.eLpNorm_ne_top)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k => zero_le) hb


theorem dmemLp {n : ℕ} (i : Fin n) (φ : TestFunction (unitBall n) ℝ ⊤) (μ : Measure (Space n)) :
    MemLp (coordinateDerivative i φ) ⊤ μ := by
  obtain ⟨ψ, hψ⟩ := dtest_spec i φ
  have : (ψ : Space n → ℝ) = coordinateDerivative i φ := funext hψ
  rw [← this]; exact ψ.memLp_top

theorem ddmemLp {n : ℕ} (i m : Fin n) (φ : TestFunction (unitBall n) ℝ ⊤)
    (μ : Measure (Space n)) :
    MemLp (coordinateDerivative m (coordinateDerivative i φ)) ⊤ μ := by
  obtain ⟨ψ, hψ⟩ := dtest_spec i φ
  have : (ψ : Space n → ℝ) = coordinateDerivative i φ := funext hψ
  rw [← this]; exact dmemLp m ψ μ

theorem curl_free {n : ℕ} {w : Space n → ℝ} {G : Fin n → Space n → ℝ}
    (hG : ∀ j (φ : TestFunction (unitBall n) ℝ ⊤),
      (∫ x in (unitBall n : Set (Space n)), G j x * φ x) =
        -∫ x in (unitBall n : Set (Space n)), w x * coordinateDerivative j φ x)
    (l j : Fin n) (χ : TestFunction (unitBall n) ℝ ⊤) :
    (∫ x in (unitBall n : Set (Space n)), G l x * coordinateDerivative j χ x) =
      ∫ x in (unitBall n : Set (Space n)), G j x * coordinateDerivative l χ x := by
  obtain ⟨ψ1, h1⟩ := dtest_spec j χ
  obtain ⟨ψ2, h2⟩ := dtest_spec l χ
  have e1 : (ψ1 : Space n → ℝ) = coordinateDerivative j χ := funext h1
  have e2 : (ψ2 : Space n → ℝ) = coordinateDerivative l χ := funext h2
  have a1 := hG l ψ1
  have a2 := hG j ψ2
  rw [e1] at a1
  rw [e2] at a2
  rw [a1, a2]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [dsymm]

theorem exps {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : (n : ℝ) / ((n : ℝ) - 1) < p) :
    1 < p ∧ p / (p - 1) ≤ n ∧ 1 < (n : ℝ) * p / (n + p) ∧ (n : ℝ) * p / (n + p) < n ∧
      (n : ℝ) * ((n : ℝ) * p / (n + p)) / ((n : ℝ) - (n : ℝ) * p / (n + p)) = p ∧
      Real.HolderTriple n p ((n : ℝ) * p / (n + p)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hkey : (n : ℝ) < p * ((n : ℝ) - 1) := by
    rwa [div_lt_iff₀ hn1] at hp
  have hp1 : 1 < p := by nlinarith
  have hp0 : 0 < p := by linarith
  have hnp : (0 : ℝ) < n + p := by linarith
  refine ⟨hp1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by linarith)]; nlinarith
  · rw [lt_div_iff₀ hnp]; nlinarith
  · rw [div_lt_iff₀ hnp]; nlinarith
  · have : (n : ℝ) - (n : ℝ) * p / (n + p) = (n : ℝ) * n / (n + p) := by
      field_simp; ring
    rw [this]; field_simp
  · refine ⟨?_, by linarith, hp0⟩
    field_simp; ring

theorem main : H1 → H2 → type_of% @OMA.S_mo_471534.main := by
  intro h1 h2 n hn a ha hell k l p hp f hf
  have := finite_ball n
  obtain ⟨hp1, hp'n, hr1, hrn, hsob, htrip⟩ := exps hn hp
  set r : ℝ := (n : ℝ) * p / (n + p) with hr_def
  set p' : ℝ := p / (p - 1) with hp'_def
  set r' : ℝ := r / (r - 1) with hr'_def
  have hpc : Real.HolderConjugate p p' := Real.HolderConjugate.conjExponent hp1
  have hrc : Real.HolderConjugate r r' := Real.HolderConjugate.conjExponent hr1
  have : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal p') := hpc.ennrealOfReal
  have : ENNReal.HolderConjugate (ENNReal.ofReal r) (ENNReal.ofReal r') := hrc.ennrealOfReal
  have : ENNReal.HolderTriple (n : ℝ≥0∞) (ENNReal.ofReal p) (ENNReal.ofReal r) := by
    have := htrip.ennrealOfReal
    rwa [ENNReal.ofReal_natCast] at this
  have hp'1 : 1 ≤ p' := hpc.symm.lt.le
  have hr'1 : 1 ≤ r' := hrc.symm.lt.le
  have hp'le : ENNReal.ofReal p' ≤ (n : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hp'n
  set μ := volume.restrict (unitBall n : Set (Space n)) with hμ
  set g : Fin n → Fin n → Fin n → Space n → ℝ := fun i j => Classical.choose (ha i j).2.2
    with hg_def
  have hg : ∀ i j, IsSobolevGradient (a i j) (g i j) := fun i j =>
    Classical.choose_spec (ha i j).2.2
  -- first solve for w
  obtain ⟨w, G, -, -, hGm, hGw, hweq⟩ := h1 n hn a ha hell p hp1
    (fun i => if i = k then (fun x => -f x) else 0) (by
      intro i; split_ifs
      · exact hf.neg
      · exact MemLp.zero)
  set H : Fin n → Space n → ℝ := fun i x => ∑ j, g i j l x * G j x with hH_def
  have hHm : ∀ i, MemLp (H i) (ENNReal.ofReal r) μ := by
    intro i
    refine memLp_finsetSum _ (fun j _ => ?_)
    exact (hGm j).mul' ((hg i j l).1)
  obtain ⟨z, Z, -, hzp, hZm, hZz, hzeq⟩ := h1 n hn a ha hell r hr1
    (fun i x => -H i x) (fun i => (hHm i).neg)
  have hz : MemLp z (ENNReal.ofReal p) μ := by
    have := hzp hrn; rwa [hsob] at this
  refine ⟨fun x => z x - G l x, ?_, ?_⟩
  · intro K _ hKB
    exact (hz.sub (hGm l)).mono_measure (Measure.restrict_mono hKB le_rfl)
  intro φ
  have hd : ∀ i, MemLp (coordinateDerivative i φ) ⊤ μ := fun i => dmemLp i φ μ
  have hdd : ∀ i m, MemLp (coordinateDerivative m (coordinateDerivative i φ)) ⊤ μ :=
    fun i m => ddmemLp i m φ μ
  have htop : ∀ {F : Space n → ℝ} (q : ℝ≥0∞), MemLp F ⊤ μ → MemLp F q μ :=
    fun q hF => hF.mono_exponent le_top
  have hD1 : ∀ i j m, MemLp (fun x => g i j m x * coordinateDerivative i φ x)
      (ENNReal.ofReal p') μ := fun i j m =>
    ((hd i).mul' (r := (n : ℝ≥0∞)) ((hg i j m).1)).mono_exponent hp'le
  have hD2 : ∀ i j m, MemLp (fun x => a i j x * coordinateDerivative m
      (coordinateDerivative i φ) x) (ENNReal.ofReal p') μ := fun i j m =>
    htop _ ((hdd i m).mul' (r := ⊤) (ha i j).1)
  have hDm : ∀ i j m, MemLp (fun x => g i j m x * coordinateDerivative i φ x +
      a i j x * coordinateDerivative m (coordinateDerivative i φ) x) (ENNReal.ofReal p') μ :=
    fun i j m => (hD1 i j m).add (hD2 i j m)
  have key : ∀ i j,
      ((∫ x in (unitBall n : Set (Space n)), z x * (g i j j x * coordinateDerivative i φ x +
        a i j x * coordinateDerivative j (coordinateDerivative i φ) x)) =
        -∫ x in (unitBall n : Set (Space n)), Z j x * (a i j x * coordinateDerivative i φ x)) ∧
      ((∫ x in (unitBall n : Set (Space n)), G l x * (g i j j x * coordinateDerivative i φ x +
        a i j x * coordinateDerivative j (coordinateDerivative i φ) x)) =
        ∫ x in (unitBall n : Set (Space n)), G j x * (g i j l x * coordinateDerivative i φ x +
          a i j x * coordinateDerivative l (coordinateDerivative i φ) x)) := by
    intro i j
    obtain ⟨ψ, hψ⟩ := dtest_spec i φ
    have eψ : (ψ : Space n → ℝ) = coordinateDerivative i φ := funext hψ
    obtain ⟨φs, hφ1, hφ2⟩ := h2 n hn (a i j) (g i j) (ha i j).1 (hg i j) ψ p' r' hp'1 hp'n hr'1
    rw [eψ] at hφ1 hφ2
    have hφd : ∀ m k, MemLp (coordinateDerivative m (φs k)) (ENNReal.ofReal p') μ :=
      fun m k => htop _ (dmemLp m (φs k) μ)
    constructor
    · have t1 := pair_tendsto hz (hDm i j j) (hφd j) (hφ2 j)
      have t2 := pair_tendsto (hZm j) (htop (ENNReal.ofReal r')
        ((hd i).mul' (r := ⊤) (ha i j).1)) (fun k => htop _ (φs k).memLp_top) hφ1
      have e : ∀ k, (∫ x in (unitBall n : Set (Space n)), z x * coordinateDerivative j (φs k) x)
          = -∫ x in (unitBall n : Set (Space n)), Z j x * φs k x := fun k => by
        rw [hZz j (φs k), neg_neg]
      exact tendsto_nhds_unique t1 (t2.neg.congr fun k => (e k).symm)
    · have t1 := pair_tendsto (hGm l) (hDm i j j) (hφd j) (hφ2 j)
      have t2 := pair_tendsto (hGm j) (hDm i j l) (hφd l) (hφ2 l)
      exact tendsto_nhds_unique t1 (t2.congr fun k => (curl_free hGw l j (φs k)).symm)
  -- splitting the left side
  have hI : ∀ {V W : Space n → ℝ}, MemLp V (ENNReal.ofReal p) μ →
      MemLp W (ENNReal.ofReal p') μ → Integrable (fun x => V x * W x) μ :=
    fun hV hW => hV.integrable_mul hW
  have hadj : ∀ x, adjoint a ha φ x = ∑ i, ∑ j, (g i j j x * coordinateDerivative i φ x +
      a i j x * coordinateDerivative j (coordinateDerivative i φ) x) := fun x => rfl
  have step1 : (∫ x in (unitBall n : Set (Space n)), (z x - G l x) * adjoint a ha φ x) =
      ∑ i, ∑ j, ((∫ x in (unitBall n : Set (Space n)), z x * (g i j j x *
        coordinateDerivative i φ x + a i j x * coordinateDerivative j
        (coordinateDerivative i φ) x)) - ∫ x in (unitBall n : Set (Space n)), G l x *
        (g i j j x * coordinateDerivative i φ x + a i j x * coordinateDerivative j
        (coordinateDerivative i φ) x)) := by
    have hpt : ∀ x, (z x - G l x) * adjoint a ha φ x = ∑ i, ∑ j,
        (z x * (g i j j x * coordinateDerivative i φ x + a i j x * coordinateDerivative j
        (coordinateDerivative i φ) x) - G l x * (g i j j x * coordinateDerivative i φ x +
        a i j x * coordinateDerivative j (coordinateDerivative i φ) x)) := by
      intro x
      rw [hadj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [hpt]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        exact integral_sub (hI hz (hDm i j j)) (hI (hGm l) (hDm i j j))
      · intro j _; exact (hI hz (hDm i j j)).sub (hI (hGm l) (hDm i j j))
    · intro i _
      exact integrable_finsetSum _ fun j _ => (hI hz (hDm i j j)).sub (hI (hGm l) (hDm i j j))
  have split : ∀ i j, (∫ x in (unitBall n : Set (Space n)), G j x *
      (g i j l x * coordinateDerivative i φ x + a i j x * coordinateDerivative l
        (coordinateDerivative i φ) x)) =
      (∫ x in (unitBall n : Set (Space n)), G j x * (g i j l x * coordinateDerivative i φ x)) +
      ∫ x in (unitBall n : Set (Space n)), a i j x * G j x *
        coordinateDerivative i (coordinateDerivative l φ) x := by
    intro i j
    rw [show (∫ x in (unitBall n : Set (Space n)), a i j x * G j x *
        coordinateDerivative i (coordinateDerivative l φ) x) =
        ∫ x in (unitBall n : Set (Space n)), G j x * (a i j x * coordinateDerivative l
          (coordinateDerivative i φ) x) from
      integral_congr_ae (Eventually.of_forall fun x => by simp only; rw [dsymm]; ring)]
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans
      (integral_add (hI (hGm j) (hD1 i j l)) (hI (hGm j) (hD2 i j l)))
    ring
  have E1 : ∀ i j, (∫ x in (unitBall n : Set (Space n)), Z j x *
      (a i j x * coordinateDerivative i φ x)) =
      ∫ x in (unitBall n : Set (Space n)), a i j x * Z j x * coordinateDerivative i φ x := by
    intro i j
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only; ring
  have E3 : (∑ i, ∫ x in (unitBall n : Set (Space n)), -H i x * coordinateDerivative i φ x) =
      -∑ i, ∑ j, ∫ x in (unitBall n : Set (Space n)), G j x *
        (g i j l x * coordinateDerivative i φ x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs := integral_finsetSum (μ := μ) Finset.univ fun j _ => hI (hGm j) (hD1 i j l)
    rw [← hs, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hH_def, Finset.sum_mul, neg_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  obtain ⟨ψl, hψl⟩ := dtest_spec l φ
  have eψl : (ψl : Space n → ℝ) = coordinateDerivative l φ := funext hψl
  have E4 : (∑ i, ∫ x in (unitBall n : Set (Space n)),
      (if i = k then (fun x => -f x) else 0) x * coordinateDerivative i (coordinateDerivative l φ) x) =
      -∫ x in (unitBall n : Set (Space n)), f x * coordinateDerivative k (coordinateDerivative l φ) x := by
    rw [Finset.sum_eq_single k]
    · simp only [if_true]; rw [← integral_neg]; simp only [neg_mul]
    · intro i _ hik; simp [hik]
    · intro h; exact absurd (Finset.mem_univ k) h
  have zeq := hzeq φ
  have weq := hweq ψl
  rw [eψl] at weq
  rw [E3] at zeq
  rw [E4] at weq
  simp_rw [← E1] at zeq
  show (∫ x in (unitBall n : Set (Space n)), (z x - G l x) * adjoint a ha φ x) = _
  rw [step1]
  simp_rw [fun i j => (key i j).1, fun i j => (key i j).2, split]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib] at zeq ⊢
  linarith

end OMA.R_mo_471534_R1

example : OMA.R_mo_471534_R1.H1 → OMA.R_mo_471534_R1.H2 →
    type_of% @_root_.OMA.S_mo_471534.main := OMA.R_mo_471534_R1.main
