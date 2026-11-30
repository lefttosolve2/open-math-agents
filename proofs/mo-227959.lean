import OMAStatements.S_mo_227959

namespace OMA.S_mo_227959

open scoped BigOperators Matrix Topology
open Filter Set


private theorem partial_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f h : Coordinates → E} {p : Coordinates} (i : Fin 2) (he : f =ᶠ[𝓝 p] h) :
    partialDeriv i f p = partialDeriv i h p := by
  unfold partialDeriv
  rw [he.fderiv_eq]

private theorem partial_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ι → Coordinates → E} {p : Coordinates} (i : Fin 2)
    (hf : ∀ j, DifferentiableAt ℝ (f j) p) :
    partialDeriv i (fun q => ∑ j, f j q) p = ∑ j, partialDeriv i (f j) p := by
  unfold partialDeriv
  rw [(HasFDerivAt.fun_sum fun j _ => (hf j).hasFDerivAt).fderiv]
  simp

private theorem partial_mul {f h : Coordinates → ℝ} {p : Coordinates} (i : Fin 2)
    (hf : DifferentiableAt ℝ f p) (hh : DifferentiableAt ℝ h p) :
    partialDeriv i (fun q => f q * h q) p = partialDeriv i f p * h p + f p * partialDeriv i h p := by
  unfold partialDeriv
  rw [(hf.hasFDerivAt.fun_mul hh.hasFDerivAt).fderiv]
  simp [mul_comm, add_comm]

private theorem partial_dot {f h : Coordinates → Ambient} {p : Coordinates} (i : Fin 2)
    (hf : DifferentiableAt ℝ f p) (hh : DifferentiableAt ℝ h p) :
    partialDeriv i (fun q => f q ⬝ᵥ h q) p = (partialDeriv i f p) ⬝ᵥ h p + f p ⬝ᵥ (partialDeriv i h p) := by
  have hf' (j : Fin 3) : DifferentiableAt ℝ (fun q => f q j) p := by fun_prop
  have hh' (j : Fin 3) : DifferentiableAt ℝ (fun q => h q j) p := by fun_prop
  have he (f : Coordinates → Ambient) (hf : DifferentiableAt ℝ f p) (j : Fin 3) :
      partialDeriv i (fun q => f q j) p = partialDeriv i f p j := by
    let e : Ambient →L[ℝ] ℝ := ContinuousLinearMap.proj j
    exact congrArg (fun L : Coordinates →L[ℝ] ℝ => L (Pi.single i 1))
      (e.hasFDerivAt.comp p hf.hasFDerivAt).fderiv
  simp only [dotProduct]
  rw [partial_sum (f := fun j q => f q j * h q j) i (fun j => (hf' j).mul (hh' j))]
  simp_rw [partial_mul i (hf' _) (hh' _), he f hf, he h hh, Finset.sum_add_distrib]

private theorem smooth_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set Coordinates} {f : Coordinates → E} {m n : WithTop ℕ∞}
    (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) (hm : m + 1 ≤ n) (i : Fin 2) :
    ContDiffOn ℝ m (partialDeriv i f) U :=
  (hf.fderiv_of_isOpen hU hm).clm_apply contDiffOn_const

private theorem partial_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Coordinates → E} {p : Coordinates} (hf : ContDiffAt ℝ 2 f p) (i j : Fin 2) :
    partialDeriv i (partialDeriv j f) p = partialDeriv j (partialDeriv i f) p := by
  have h (i j : Fin 2) : partialDeriv i (partialDeriv j f) p =
      fderiv ℝ (fderiv ℝ f) p (Pi.single i 1) (Pi.single j 1) := by
    have hd := hf.fderiv_right (m := 1) (by norm_num)
    have hd' := hd.differentiableAt (by norm_num)
    unfold partialDeriv
    rw [(hd'.hasFDerivAt.clm_apply
      (hasFDerivAt_const (Pi.single j 1 : Coordinates) p)).fderiv]
    simp
  rw [h, h]
  exact hf.isSymmSndFDerivAt (by simp) _ _

private theorem smooth_dot {U : Set Coordinates} {n : WithTop ℕ∞}
    {f h : Coordinates → Ambient} (hf : ContDiffOn ℝ n f U) (hh : ContDiffOn ℝ n h U) :
    ContDiffOn ℝ n (fun p => f p ⬝ᵥ h p) U := by
  simp only [dotProduct, Fin.sum_univ_three]
  have hf' (j : Fin 3) := contDiffOn_pi.mp hf j
  have hh' (j : Fin 3) := contDiffOn_pi.mp hh j
  exact (((hf' 0).mul (hh' 0)).add ((hf' 1).mul (hh' 1))).add ((hf' 2).mul (hh' 2))

private theorem smooth_cross {U : Set Coordinates} {n : WithTop ℕ∞}
    {f h : Coordinates → Ambient} (hf : ContDiffOn ℝ n f U) (hh : ContDiffOn ℝ n h U) :
    ContDiffOn ℝ n (fun p => crossProduct (f p) (h p)) U := by
  have hf' (j : Fin 3) := contDiffOn_pi.mp hf j
  have hh' (j : Fin 3) := contDiffOn_pi.mp hh j
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact ((hf' 1).mul (hh' 2)).sub ((hf' 2).mul (hh' 1))
  · exact ((hf' 2).mul (hh' 0)).sub ((hf' 0).mul (hh' 2))
  · exact ((hf' 0).mul (hh' 1)).sub ((hf' 1).mul (hh' 0))

private theorem cross_sq (a b : Ambient) :
    crossProduct a b ⬝ᵥ crossProduct a b =
      (a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) * (b ⬝ᵥ a) := by
  simp [dotProduct, Fin.sum_univ_three, crossProduct]
  ring

private theorem dot_self_pos {a : Ambient} (ha : a ≠ 0) : 0 < a ⬝ᵥ a := by
  apply lt_of_le_of_ne
  · exact Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)
  · intro he
    apply ha
    funext i
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_self_nonneg (a j))).mp he.symm i (Finset.mem_univ i))

private theorem frame_identity (a b v : Ambient) :
    let w := crossProduct a b
    (w ⬝ᵥ w) • v =
      ((b ⬝ᵥ b) * (v ⬝ᵥ a) - (a ⬝ᵥ b) * (v ⬝ᵥ b)) • a +
      ((a ⬝ᵥ a) * (v ⬝ᵥ b) - (b ⬝ᵥ a) * (v ⬝ᵥ a)) • b +
      (v ⬝ᵥ w) • w := by
  ext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, crossProduct] <;> ring

private theorem metric_sym (X : Coordinates → Ambient) (p : Coordinates) (i j : Fin 2) :
    metric X p i j = metric X p j i := dotProduct_comm _ _

private theorem inverse_sym (X : Coordinates → Ambient) (p : Coordinates) (i j : Fin 2) :
    inverseMetric X p i j = inverseMetric X p j i := by
  fin_cases i <;> fin_cases j <;>
    simp [inverseMetric, metric_sym X p 0 1]

private theorem inverse_mul_metric (X : Coordinates → Ambient) (p : Coordinates)
    (hp : (metric X p).det ≠ 0) (i j : Fin 2) :
    ∑ k, inverseMetric X p i k * metric X p k j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, inverseMetric] <;> field_simp <;>
    simp [Matrix.det_fin_two] <;> ring

private theorem metric_mul_inverse (X : Coordinates → Ambient) (p : Coordinates)
    (hp : (metric X p).det ≠ 0) (i j : Fin 2) :
    ∑ k, metric X p i k * inverseMetric X p k j = if i = j then 1 else 0 := by
  simpa only [← metric_sym X p i, ← inverse_sym X p j, mul_comm (metric X p _ _),
    eq_comm (a := j)] using inverse_mul_metric X p hp j i

private theorem normal_perp (X : Coordinates → Ambient) (p : Coordinates) (i : Fin 2) :
    tangent X i p ⬝ᵥ gaussMap X p = 0 := by
  fin_cases i <;> simp [gaussMap, dotProduct_smul, dot_self_cross, dot_cross_self]

private theorem normal_unit (X : Coordinates → Ambient) (p : Coordinates)
    (hp : crossProduct (tangent X 0 p) (tangent X 1 p) ≠ 0) :
    gaussMap X p ⬝ᵥ gaussMap X p = 1 := by
  have h := dot_self_pos hp
  have hs := Real.sq_sqrt h.le
  simp only [gaussMap, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  field_simp [ne_of_gt (Real.sqrt_pos.2 h)]
  nlinarith

private theorem metric_det_pos (X : Coordinates → Ambient) (p : Coordinates)
    (hp : crossProduct (tangent X 0 p) (tangent X 1 p) ≠ 0) :
    0 < (metric X p).det := by
  simpa only [Matrix.det_fin_two, metric, ← cross_sq] using dot_self_pos hp

private theorem frame_ext (X : Coordinates → Ambient) (p : Coordinates)
    (hp : crossProduct (tangent X 0 p) (tangent X 1 p) ≠ 0)
    {u v : Ambient} (ht : ∀ i, u ⬝ᵥ tangent X i p = v ⬝ᵥ tangent X i p)
    (hn : u ⬝ᵥ gaussMap X p = v ⬝ᵥ gaussMap X p) : u = v := by
  have hw := dot_self_pos hp
  simp only [gaussMap, dotProduct_smul, smul_eq_mul] at hn
  have he := mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.2 hw).ne') hn
  apply (isUnit_iff_ne_zero.mpr hw.ne').smul_left_cancel.mp
  rw [frame_identity _ _ u, frame_identity _ _ v, ht 0, ht 1, he]

private theorem frame_decompose (X : Coordinates → Ambient) (p : Coordinates)
    (hp : crossProduct (tangent X 0 p) (tangent X 1 p) ≠ 0) (v : Ambient) :
    v = (∑ i, (∑ j, inverseMetric X p i j * (v ⬝ᵥ tangent X j p)) • tangent X i p) +
      (v ⬝ᵥ gaussMap X p) • gaussMap X p := by
  apply frame_ext X p hp
  · intro k
    simp only [add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_comm (gaussMap X p) (tangent X k p), normal_perp, mul_zero, add_zero]
    change _ = ∑ i, (∑ j, inverseMetric X p i j * (v ⬝ᵥ tangent X j p)) * metric X p i k
    simp_rw [show ∀ i, metric X p i k = metric X p k i from fun i => metric_sym X p i k]
    simp_rw [mul_comm _ (metric X p k _), Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, metric_mul_inverse X p (metric_det_pos X p hp).ne',
      ite_mul, one_mul, zero_mul]
    simp
  · simp [add_dotProduct, smul_dotProduct, normal_perp, normal_unit X p hp]

private theorem contract_metric (G g : Fin 2 → Fin 2 → ℝ)
    (hinv : ∀ i k, ∑ j, G i j * g k j = if i = k then 1 else 0)
    (a : Fin 2 → ℝ) (i : Fin 2) :
    ∑ j, G i j * (∑ k, a k * g k j) = a i := by
  simp_rw [Finset.mul_sum, mul_left_comm (G i _)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hinv, mul_ite, mul_one, mul_zero]
  simp

end OMA.S_mo_227959

open OMA.S_mo_227959 Filter Set
open scoped BigOperators Matrix Topology

-- The tangential projection is the surface case of the tension-field identity
-- of Ruh and Vilms, The tension field of the Gauss map (1970).
theorem OMA.solution : type_of% @OMA.S_mo_227959.main := by
  intro U hU X hX hreg p hp
  let T := tangent X
  let N := gaussMap X
  let g := metric X
  let G := inverseMetric X
  let B : Coordinates → Matrix (Fin 2) (Fin 2) ℝ := secondFundamentalForm X
  let C := christoffel X
  let H := meanCurvature X
  let K := gaussianCurvature X
  let A (q : Coordinates) : Matrix (Fin 2) (Fin 2) ℝ :=
    fun i k => ∑ j, G q k j * B q i j
  have hT (i : Fin 2) : ContDiffOn ℝ 2 (T i) U :=
    smooth_partial hU hX (by norm_num) i
  have hTT (i j : Fin 2) : ContDiffOn ℝ 1 (partialDeriv i (T j)) U :=
    smooth_partial hU (hT j) (by norm_num) i
  have hN : ContDiffOn ℝ 2 N U := by
    let w q := crossProduct (T 0 q) (T 1 q)
    have hw : ContDiffOn ℝ 2 w U := smooth_cross (hT 0) (hT 1)
    have hs := (smooth_dot hw hw).sqrt (fun q hq => (dot_self_pos (hreg q hq)).ne')
    exact (hs.inv fun q hq => (Real.sqrt_pos.2 (dot_self_pos (hreg q hq))).ne').smul hw
  have hN' (i : Fin 2) : ContDiffOn ℝ 1 (partialDeriv i N) U :=
    smooth_partial hU hN (by norm_num) i
  have hg (i j : Fin 2) : ContDiffOn ℝ 2 (fun q => g q i j) U :=
    smooth_dot (hT i) (hT j)
  have hG (i j : Fin 2) : ContDiffOn ℝ 2 (fun q => G q i j) U := by
    have hd : ContDiffOn ℝ 2 (fun q => (g q).det) U := by
      simp only [Matrix.det_fin_two]
      exact ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
    have hdne q hq := (metric_det_pos X q (hreg q hq)).ne'
    fin_cases i <;> fin_cases j
    · exact (hg 1 1).div hd hdne
    · exact (hg 0 1).neg.div hd hdne
    · exact (hg 1 0).neg.div hd hdne
    · exact (hg 0 0).div hd hdne
  have hB (i j : Fin 2) : ContDiffOn ℝ 1 (fun q => B q i j) U :=
    smooth_dot (hTT i j) (hN.of_le (by norm_num))
  have diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : Coordinates → E} {n : WithTop ℕ∞} (hf : ContDiffOn ℝ n f U)
      (hn : n ≠ 0) {q} (hq : q ∈ U) : DifferentiableAt ℝ f q :=
    (hf.contDiffAt (hU.mem_nhds hq)).differentiableAt hn
  have dA (i k : Fin 2) :
      DifferentiableAt ℝ (fun q => A q i k) p := by
    simp only [A, Fin.sum_univ_two]
    exact ((diff (hG k 0) (by norm_num) hp).mul (diff (hB i 0) (by norm_num) hp)).add
      ((diff (hG k 1) (by norm_num) hp).mul (diff (hB i 1) (by norm_num) hp))
  have near {E : Type} {f f' : Coordinates → E}
      (he : ∀ q ∈ U, f q = f' q) : f =ᶠ[𝓝 p] f' :=
    Filter.Eventually.mono (hU.mem_nhds hp) he
  have hXX {q : Coordinates} (hq : q ∈ U) (i j : Fin 2) :
      partialDeriv i (T j) q = partialDeriv j (T i) q :=
    partial_comm ((hX.contDiffAt (hU.mem_nhds hq)).of_le (by norm_num)) i j
  have hBsym {q : Coordinates} (hq : q ∈ U) (i j : Fin 2) :
      B q i j = B q j i :=
    congrArg (fun v => v ⬝ᵥ N q) (hXX hq i j)
  have hCsym (i j k : Fin 2) : C p i j k = C p j i k := by
    show (∑ l, G p k l * (partialDeriv i (T j) p ⬝ᵥ T l p)) =
      ∑ l, G p k l * (partialDeriv j (T i) p ⬝ᵥ T l p)
    rw [hXX hp i j]
  have hinv (i k : Fin 2) :
      ∑ j, G p i j * g p k j = if i = k then 1 else 0 := by
    simp only [show ∀ j, g p k j = g p j k from fun j => metric_sym X p k j]
    exact inverse_mul_metric X p (metric_det_pos X p (hreg p hp)).ne' i k
  have contract (a : Fin 2 → ℝ) (i : Fin 2) :
      ∑ j, G p i j * (∑ k, a k * g p k j) = a i :=
    contract_metric _ _ hinv a i

  have horth {q : Coordinates} (hq : q ∈ U) (i j : Fin 2) :
      partialDeriv i N q ⬝ᵥ T j q = -B q i j := by
    have hn : (fun r => N r ⬝ᵥ T j r) =ᶠ[𝓝 q] (fun _ => (0 : ℝ)) :=
      Filter.Eventually.mono (hU.mem_nhds hq) fun r _ =>
        (dotProduct_comm _ _).trans (normal_perp X r j)
    have h := partial_congr i hn
    rw [partial_dot i (diff hN (by norm_num) hq) (diff (hT j) (by norm_num) hq)] at h
    simp only [partialDeriv, fderiv_const_apply, ContinuousLinearMap.zero_apply] at h ⊢
    rw [dotProduct_comm (N q) _] at h
    exact eq_neg_of_add_eq_zero_left h
  have hunit {q : Coordinates} (hq : q ∈ U) (i : Fin 2) :
      partialDeriv i N q ⬝ᵥ N q = 0 := by
    have hn : (fun r => N r ⬝ᵥ N r) =ᶠ[𝓝 q] (fun _ => (1 : ℝ)) :=
      Filter.Eventually.mono (hU.mem_nhds hq) fun r hr => normal_unit X r (hreg r hr)
    have h := partial_congr i hn
    rw [partial_dot i (diff hN (by norm_num) hq) (diff hN (by norm_num) hq)] at h
    simp only [partialDeriv, fderiv_const_apply, ContinuousLinearMap.zero_apply] at h ⊢
    rw [dotProduct_comm (N q) _] at h
    linarith
  have weingarten {q : Coordinates} (hq : q ∈ U) (i : Fin 2) :
      partialDeriv i N q = -(∑ k, A q i k • T k q) := by
    have h := frame_decompose X q (hreg q hq) (partialDeriv i N q)
    change _ = (∑ k, (∑ j, G q k j * (partialDeriv i N q ⬝ᵥ T j q)) • T k q) +
      (partialDeriv i N q ⬝ᵥ N q) • N q at h
    simp only [horth hq, hunit hq, mul_neg, zero_smul, add_zero] at h
    simp_rw [Finset.sum_neg_distrib, neg_smul] at h
    simpa only [A, Finset.sum_neg_distrib] using h
  have hBg {q : Coordinates} (hq : q ∈ U) (i j : Fin 2) :
      B q i j = ∑ k, A q i k * g q k j := by
    have h := congrArg (fun v => v ⬝ᵥ T j q) (weingarten hq i)
    simp only [neg_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, horth hq] at h
    exact neg_inj.mp h
  have gauss (i j : Fin 2) :
      partialDeriv i (T j) p = (∑ k, C p i j k • T k p) + B p i j • N p :=
    frame_decompose X p (hreg p hp) (partialDeriv i (T j) p)

  have hXN (i j a : Fin 2) :
      partialDeriv i (T j) p ⬝ᵥ partialDeriv a N p =
        -(∑ k, C p i j k * B p a k) := by
    rw [gauss i j]
    simp only [add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_comm (N p) _, hunit hp, mul_zero, add_zero]
    simp_rw [show ∀ k, T k p ⬝ᵥ partialDeriv a N p = -B p a k from
      fun k => (dotProduct_comm _ _).trans (horth hp a k),
      mul_neg, Finset.sum_neg_distrib]

  have dg (a k j : Fin 2) :
      partialDeriv a (fun q => g q k j) p =
        ∑ l, (C p a k l * g p l j + C p a j l * g p k l) := by
    change partialDeriv a (fun q => T k q ⬝ᵥ T j q) p = _
    rw [partial_dot a (diff (hT k) (by norm_num) hp) (diff (hT j) (by norm_num) hp),
      gauss a k, gauss a j]
    simp only [add_dotProduct, dotProduct_add, sum_dotProduct, dotProduct_sum,
      smul_dotProduct, dotProduct_smul, smul_eq_mul,
      show T j p ⬝ᵥ N p = 0 from normal_perp X p j,
      show T k p ⬝ᵥ N p = 0 from normal_perp X p k,
      dotProduct_comm (N p) (T j p), mul_zero, add_zero, Finset.sum_add_distrib]
    rfl

  have dB (a i j : Fin 2) :
      partialDeriv a (fun q => B q i j) p =
        ∑ k, (partialDeriv a (fun q => A q i k) p * g p k j +
          A p i k * partialDeriv a (fun q => g q k j) p) := by
    rw [partial_congr a (near fun q hq => hBg hq i j)]
    rw [partial_sum (f := fun k q => A q i k * g q k j) a
      (fun k => (dA i k).mul (diff (hg k j) (by norm_num) hp))]
    simp_rw [partial_mul a (dA i _) (diff (hg _ j) (by norm_num) hp)]

  -- Commuting the third derivatives of X gives the coordinate Codazzi identity.
  have codazzi (i j a : Fin 2) :
      partialDeriv i (fun q => B q j a) p =
        partialDeriv a (fun q => B q i j) p +
          (partialDeriv j (T a) p ⬝ᵥ partialDeriv i N p) -
          (partialDeriv i (T j) p ⬝ᵥ partialDeriv a N p) := by
    change partialDeriv i (fun q => partialDeriv j (T a) q ⬝ᵥ N q) p =
      partialDeriv a (fun q => partialDeriv i (T j) q ⬝ᵥ N q) p + _ - _
    rw [partial_dot i (diff (hTT j a) (by norm_num) hp) (diff hN (by norm_num) hp),
      partial_dot a (diff (hTT i j) (by norm_num) hp) (diff hN (by norm_num) hp),
      partial_congr i (near fun _ hq => hXX hq j a),
      partial_comm ((hT j).contDiffAt (hU.mem_nhds hp)) i a]
    ring

  have dorth (i j a : Fin 2) :
      (partialDeriv i (partialDeriv j N) p ⬝ᵥ T a p) +
        (partialDeriv j N p ⬝ᵥ partialDeriv i (T a) p) =
        -partialDeriv i (fun q => B q j a) p := by
    have h := partial_congr i (near fun _ hq => horth hq j a)
    rw [partial_dot i (diff (hN' j) (by norm_num) hp) (diff (hT a) (by norm_num) hp)] at h
    change _ = partialDeriv i (-(fun q => B q j a)) p at h
    unfold partialDeriv at h ⊢
    simpa only [fderiv_neg, ContinuousLinearMap.neg_apply] using h

  have dH (a : Fin 2) :
      2 * partialDeriv a H p = ∑ i, partialDeriv a (fun q => A q i i) p := by
    have h (q : Coordinates) : 2 * H q = ∑ i, A q i i := by
      change 2 * ((∑ i, A q i i) / 2) = _
      ring
    have ds : DifferentiableAt ℝ (fun q => ∑ i, A q i i) p := by
      simp only [Fin.sum_univ_two]
      exact (dA 0 0).add (dA 1 1)
    have dh : DifferentiableAt ℝ H p := by
      have he : H = fun q => (∑ i, A q i i) / 2 := rfl
      simp only [he, div_eq_mul_inv]
      exact ds.mul (differentiableAt_const _)
    have he := partial_congr (p := p) a (Filter.Eventually.of_forall h)
    rw [partial_mul a (differentiableAt_const _) dh, partial_sum a (fun i => dA i i)] at he
    simp only [partialDeriv, fderiv_const_apply, ContinuousLinearMap.zero_apply, zero_mul, zero_add] at he ⊢
    exact he

  let L := laplaceBeltrami X N p
  let V := ∑ i, ∑ j, (G p i j * partialDeriv i H p) • T j p
  have laplace_dot (v : Ambient) :
      L ⬝ᵥ v = ∑ i, ∑ j, G p i j *
        ((partialDeriv i (partialDeriv j N) p ⬝ᵥ v) -
          ∑ k, C p i j k * (partialDeriv k N p ⬝ᵥ v)) := by
    simp only [L, laplaceBeltrami, sum_dotProduct, smul_dotProduct, sub_dotProduct, smul_eq_mul]
    rfl

  have tangent_integrand (a i j : Fin 2) :
      (partialDeriv i (partialDeriv j N) p ⬝ᵥ T a p) -
          (∑ k, C p i j k * (partialDeriv k N p ⬝ᵥ T a p)) =
        -(∑ k, (partialDeriv a (fun q => A q i k) p +
          (∑ l, A p i l * C p a l k) - (∑ l, C p a i l * A p l k)) * g p k j) := by
    calc
      _ = -partialDeriv a (fun q => B q i j) p +
          (∑ k, C p a j k * B p i k) + (∑ k, C p a i k * B p j k) := by
        have he := dorth i j a
        rw [dotProduct_comm (partialDeriv j N p), codazzi i j a, hXN i a j,
          hXN j a i, hXN i j a] at he
        simp only [hCsym i a, hCsym j a] at he
        simp_rw [horth hp, show ∀ k, B p k a = B p a k from fun k => hBsym hp k a,
          mul_neg, Finset.sum_neg_distrib]
        linarith only [he]
      _ = _ := by
        rw [dB a i j]
        simp_rw [dg a]
        have hleft k := hBg hp i k
        have hright (k : Fin 2) : B p j k = ∑ l, A p k l * g p l j :=
          (hBsym hp j k).trans (hBg hp k j)
        simp only [hleft, hright, Fin.sum_univ_two]
        ring

  -- Contraction gives the derivative of the trace because the commutator has trace zero.
  have tangent_projection (a : Fin 2) : L ⬝ᵥ T a p = -2 * partialDeriv a H p := by
    rw [laplace_dot]
    simp_rw [tangent_integrand a, mul_neg, Finset.sum_neg_distrib]
    have he (i : Fin 2) := contract (fun k => partialDeriv a (fun q => A q i k) p +
      (∑ l, A p i l * C p a l k) - (∑ l, C p a i l * A p l k)) i
    simp_rw [he]
    rw [show -2 * partialDeriv a H p = -(∑ i, partialDeriv a (fun q => A q i i) p) by
      rw [neg_mul, dH]]
    simp only [Fin.sum_univ_two]
    ring

  have gradient_projection (a : Fin 2) : V ⬝ᵥ T a p = partialDeriv a H p := by
    simp only [V, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    change (∑ i, ∑ j, (G p i j * partialDeriv i H p) * g p j a) = _
    simp_rw [show ∀ j, g p j a = g p a j from fun j => metric_sym X p j a,
      mul_comm (G p _ _) (partialDeriv _ H p), mul_assoc, ← Finset.mul_sum, hinv,
      mul_ite, mul_one, mul_zero]
    simp

  have detA : (A p).det = K p := by
    have hmat : B p = A p * g p := by
      ext i j
      exact hBg hp i j
    have hdet := congrArg Matrix.det hmat
    rw [Matrix.det_mul] at hdet
    change _ = (B p).det / (g p).det
    rw [hdet, mul_div_cancel_right₀ _ (metric_det_pos X p (hreg p hp)).ne']

  have dunit (i j : Fin 2) :
      partialDeriv i (partialDeriv j N) p ⬝ᵥ N p =
        -(partialDeriv i N p ⬝ᵥ partialDeriv j N p) := by
    have h := partial_congr i (near fun _ hq => hunit hq j)
    rw [partial_dot i (diff (hN' j) (by norm_num) hp) (diff hN (by norm_num) hp)] at h
    simp only [partialDeriv, fderiv_const_apply, ContinuousLinearMap.zero_apply] at h ⊢
    rw [dotProduct_comm (fderiv ℝ N p (Pi.single j 1)) _] at h
    exact eq_neg_of_add_eq_zero_left h

  have normal_integrand (i j : Fin 2) :
      partialDeriv i N p ⬝ᵥ partialDeriv j N p =
        ∑ l, (∑ k, A p i k * A p k l) * g p l j := by
    have hright (k : Fin 2) : T k p ⬝ᵥ partialDeriv j N p =
        -(∑ l, A p k l * g p l j) := by
      rw [dotProduct_comm, horth hp, hBsym hp j k, hBg hp]
    rw [weingarten hp i, neg_dotProduct, sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul, hright, Fin.sum_univ_two]
    ring

  have normal_projection : L ⬝ᵥ N p = -(2 * (2 * H p ^ 2 - K p)) := by
    rw [laplace_dot]
    simp only [hunit hp, mul_zero, Finset.sum_const_zero, sub_zero]
    simp_rw [dunit, mul_neg, Finset.sum_neg_distrib, normal_integrand]
    have he (i : Fin 2) := contract (fun l => ∑ k, A p i k * A p k l) i
    simp_rw [he]
    rw [← detA, Matrix.det_fin_two]
    change -(∑ i, ∑ k, A p i k * A p k i) =
      -(2 * (2 * ((∑ i, A p i i) / 2) ^ 2 -
        (A p 0 0 * A p 1 1 - A p 0 1 * A p 1 0)))
    simp only [Fin.sum_univ_two]
    ring

  change L = (-2 : ℝ) • V - (2 * (2 * H p ^ 2 - K p)) • N p
  apply frame_ext X p (hreg p hp)
  · intro a
    change L ⬝ᵥ T a p =
      ((-2 : ℝ) • V - (2 * (2 * H p ^ 2 - K p)) • N p) ⬝ᵥ T a p
    simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, tangent_projection,
      gradient_projection, dotProduct_comm (N p) (T a p),
      show T a p ⬝ᵥ N p = 0 from normal_perp X p a, mul_zero, sub_zero]
  · change L ⬝ᵥ N p =
      ((-2 : ℝ) • V - (2 * (2 * H p ^ 2 - K p)) • N p) ⬝ᵥ N p
    simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, normal_projection,
      show N p ⬝ᵥ N p = 1 from normal_unit X p (hreg p hp), mul_one]
    have hv : V ⬝ᵥ N p = 0 := by
      simp only [V, sum_dotProduct, smul_dotProduct, smul_eq_mul,
        show ∀ j, T j p ⬝ᵥ N p = 0 from normal_perp X p, mul_zero, Finset.sum_const_zero]
    rw [hv, mul_zero, zero_sub]
