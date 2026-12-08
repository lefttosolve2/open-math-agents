import OMAStatements.S_mo_495492

open Matrix MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator Topology ENNReal
namespace Work
noncomputable section
abbrev γ := gaussianReal 0 1
abbrev rows (n : ℕ) := Measure.pi (fun _ : Fin n => γ)
abbrev law (d n : ℕ) := Measure.pi (fun _ : Fin d => rows n)
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Rect (d n : ℕ) := Matrix (Fin d) (Fin n) ℝ
abbrev Sample (d n : ℕ) := Fin d → Fin n → ℝ
instance {d n : ℕ} : MeasurableSpace (Rect d n) := borel _
instance {d n : ℕ} : BorelSpace (Rect d n) := ⟨rfl⟩
instance γOpen : γ.IsOpenPosMeasure := by
  constructor
  intro U hU hUne h
  exact hU.measure_ne_zero (μ := volume) hUne (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:NNReal) ≠ 0) h)

def emb {n d : ℕ} (f : Fin n ↪ Fin d) : Rect d n := of (fun i j => if f j = i then 1 else 0)
lemma emb_mul {n d : ℕ} (f : Fin n ↪ Fin d) {k : ℕ} (A : Rect d k) :
    (emb f)ᵀ * A = A.submatrix f id := by
  ext i j
  simp [Matrix.mul_apply, emb, ite_mul]
lemma emb_iso {n d : ℕ} (f : Fin n ↪ Fin d) : (emb f)ᵀ * emb f = 1 := by
  rw [emb_mul]
  ext i j
  simp [emb, Matrix.one_apply, eq_comm]

def combine {n d : ℕ} (S : Sq d) (X : Rect d n) (H : Sq n) : Sq d :=
  let P := X * H * Xᵀ
  let B := (n : ℝ) • (X * (H * H) * Xᵀ)
  P * S * B * S * P
def valM {n d : ℕ} (S : Sq d) (G : Rect d n) : Sq d :=
  let X := S * G
  combine S X (Xᵀ * X)⁻¹
lemma covEq {n d : ℕ} (S : Sq d) (hs : CFC.sqrt (S^2) = S) : OMA.S_mo_495492.expectedNorm (n := n) (S^2) = ∫⁻ G : Sample d n, ENNReal.ofReal ‖valM S (of G)‖ ∂law d n := by
  unfold OMA.S_mo_495492.expectedNorm
  simp only [hs, law, rows, γ, valM, combine]
lemma contC {n d : ℕ} : Continuous (fun p : Sq d × Rect d n × Sq n => ENNReal.ofReal ‖combine p.1 p.2.1 p.2.2‖) := by
  apply ENNReal.continuous_ofReal.comp
  unfold combine; fun_prop
lemma measInv {n : ℕ} : Measurable (fun A : Sq n => A⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
lemma contInv {n : ℕ} (A : Sq n) (h : A.det ≠ 0) : ContinuousAt (fun B : Sq n => B⁻¹) A := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (continuous_id.matrix_det.continuousAt.inv₀ h).smul continuous_id.matrix_adjugate.continuousAt
lemma measV {n d : ℕ} (S : Sq d) : Measurable (fun G : Sample d n => ENNReal.ofReal ‖valM S (of G)‖) := by
  let X := fun G : Sample d n => S * of G
  have hX : Continuous X := Continuous.matrix_mul (A := fun _ => S) (B := fun G => of G) continuous_const continuous_id
  let K := fun G => (X G)ᵀ * X G
  have hK : Continuous K := hX.matrix_transpose.matrix_mul hX
  let Q := fun G => (S, X G, (K G)⁻¹)
  have hQ : Measurable Q := measurable_const.prodMk (hX.measurable.prodMk (measInv.comp hK.measurable))
  have hh := (contC (d := d) (n := n)).measurable.comp hQ
  simpa only [Function.comp_def, Q, X, K, valM] using hh
lemma contV {n d : ℕ} (G : Rect d n) (S : Sq d) (h : ((S * G)ᵀ * (S * G)).det ≠ 0) : ContinuousAt (fun T => ENNReal.ofReal ‖valM T G‖) S := by
  let X := fun T : Sq d => T * G
  have hX : Continuous X := Continuous.matrix_mul (A := id) (B := fun _ => G) continuous_id continuous_const
  let K := fun T => (X T)ᵀ * X T
  have hK : Continuous K := hX.matrix_transpose.matrix_mul hX
  let Q := fun T => (T, X T, (K T)⁻¹)
  have hInv : ContinuousAt (fun T => (K T)⁻¹) S := (contInv (K S) h).comp hK.continuousAt
  have hQ : ContinuousAt Q S := continuousAt_id.prodMk (hX.continuousAt.prodMk hInv)
  have hh := (contC (d := d) (n := n)).continuousAt (x := Q S) |>.comp hQ
  simpa only [Function.comp_def, Q, X, K, valM] using hh

lemma gram {n d : ℕ} (f : Fin n ↪ Fin d) (G : Rect d n) :
    let X := emb f * (emb f)ᵀ * G
    let A := G.submatrix f id
    Xᵀ * X = Aᵀ * A := by
  dsimp only
  rw [Matrix.mul_assoc, emb_mul, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (emb f)ᵀ, emb_iso, Matrix.one_mul]
lemma limitM {n d : ℕ} (f : Fin n ↪ Fin d) (G : Rect d n) :
    let E := emb f
    let A := G.submatrix f id
    IsUnit A.det → valM (E * Eᵀ) G = (n : ℝ) • (E * A⁻¹.transpose * A⁻¹ * Eᵀ) := by
  dsimp only
  intro h
  let E := emb f
  let A := G.submatrix f id
  have hE : Eᵀ * E = 1 := emb_iso f
  have hX : E * Eᵀ * G = E * A := by rw [Matrix.mul_assoc, emb_mul]
  have hA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ h
  have ht : A⁻¹.transpose * Aᵀ = 1 := by rw [← Matrix.transpose_mul, hA, Matrix.transpose_one]
  have hH : ((E * Eᵀ * G)ᵀ * (E * Eᵀ * G))⁻¹ = A⁻¹ * A⁻¹.transpose := by rw [gram, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  unfold valM combine
  change _ = (n : ℝ) • (E * A⁻¹.transpose * A⁻¹ * Eᵀ)
  simp only [show emb f = E from rfl, hH]
  simp only [hX, Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc A A⁻¹, hA, Matrix.one_mul, ← Matrix.mul_assoc A⁻¹.transpose Aᵀ, ht, ← Matrix.mul_assoc Eᵀ E, hE]
lemma entry {d : ℕ} (A : Sq d) (i j : Fin d) : ‖A i j‖ ≤ ‖A‖ := by
  have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm (PiLp.single 2 j 1)
  change ‖toLp 2 (A *ᵥ (Pi.single j 1))‖ ≤ ‖A‖ * ‖(PiLp.single 2 j 1 : EuclideanSpace ℝ (Fin d))‖ at h
  simpa [Matrix.mulVec_single_one] using (PiLp.norm_apply_le (toLp 2 (A *ᵥ Pi.single j 1)) i).trans h
lemma entryBound {n d : ℕ} (f : Fin n ↪ Fin d) (A : Sq n) (i : Fin n) :
    (A i i)^2 ≤ ‖(n : ℝ) • (emb f * Aᵀ * A * (emb f)ᵀ)‖ := by
  let D := (n : ℝ) • (emb f * Aᵀ * A * (emb f)ᵀ)
  have h := entry D (f i) (f i)
  have he : D (f i) (f i) = (n : ℝ) * ∑ j, (A j i)^2 := by
    simp [D, Matrix.mul_assoc, Matrix.mul_apply, emb, ite_mul, mul_ite, pow_two]
  rw [Real.norm_eq_abs, he] at h
  have hs := Finset.single_le_sum (f := fun j : Fin n => (A j i)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by have := i.isLt; omega)
  exact (hs.trans (le_mul_of_one_le_left (by positivity) hn)).trans ((le_abs_self _).trans h)

lemma pole (a : ℝ) : (∫⁻ x, ENNReal.ofReal ((x-a)⁻¹ ^ 2) ∂γ) = ⊤ := by
  let L := ∫⁻ x, ENNReal.ofReal ((x-a)⁻¹ ^ 2) ∂γ
  change L = ⊤
  by_contra h
  obtain ⟨y,hy,hmin⟩ := isCompact_Icc.exists_isMinOn (f := gaussianPDFReal 0 1) (nonempty_Icc.mpr (show a ≤ a+1 by linarith)) (by unfold gaussianPDFReal; fun_prop)
  let c := gaussianPDFReal 0 1 y
  have hc : 0 < c := gaussianPDFReal_pos _ _ _ (by norm_num)
  let t := min 1 (c / (L.toReal + 1))
  have ht : 0 < t := lt_min zero_lt_one (div_pos hc (by positivity))
  have ht1 : t ≤ 1 := min_le_left ..
  have htL := (le_div_iff₀ (by positivity : 0 < L.toReal + 1)).mp (show t ≤ c / (L.toReal + 1) from min_le_right ..)
  have hh : ENNReal.ofReal (c / t) ≤ L := calc
    _ = ENNReal.ofReal (1 / t^2) * (ENNReal.ofReal c * volume (Ioc a (a+t))) := by
      rw [Real.volume_Ioc, add_sub_cancel_left, ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
    _ ≤ ENNReal.ofReal (1 / t^2) * γ (Ioc a (a+t)) := by
      gcongr
      rw [gaussianReal_apply _ (by norm_num), ← setLIntegral_const]
      apply setLIntegral_mono' measurableSet_Ioc
      intro x hx
      apply ENNReal.ofReal_le_ofReal
      exact hmin ⟨hx.1.le, hx.2.trans (by linarith)⟩
    _ ≤ L := by
      rw [← setLIntegral_const]
      refine le_trans ?_ (setLIntegral_le_lintegral (Ioc a (a+t)) _)
      apply setLIntegral_mono' measurableSet_Ioc
      intro x hx
      apply ENNReal.ofReal_le_ofReal
      have hpos : 0 < x-a := sub_pos.mpr hx.1
      rw [inv_pow, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hpos.le (by linarith [hx.2]) 2)
  have hh' := (ENNReal.ofReal_le_iff_le_toReal h).mp hh
  have := (div_le_iff₀ ht).mp hh'
  nlinarith
lemma resamp {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α] [Inhabited α] (μ : Measure α) [IsProbabilityMeasure μ] (i : ι) (F : (ι → α) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F x ∂Measure.pi (fun _ => μ)) = ∫⁻ x, ∫⁻ t, F (Function.update x i t) ∂μ ∂Measure.pi (fun _ => μ) := by
  let ν := fun _ : ι => μ
  let K := fun x : ι → α => ∫⁻ t, F (Function.update x i t) ∂μ
  have hK : Measurable K := by simpa [lmarginal_singleton] using hF.lmarginal ν (s := {i})
  change (∫⁻ x, F x ∂Measure.pi ν) = ∫⁻ x, K x ∂Measure.pi ν
  rw [lintegral_eq_lmarginal_univ (μ := ν) (fun _ => default), lintegral_eq_lmarginal_univ (μ := ν) (f := K) (fun _ => default), lmarginal_erase' F hF (Finset.mem_univ i), lmarginal_erase' K hK (Finset.mem_univ i)]
  congr 2
  funext x
  simp [K, Function.update_idem, ν]
lemma rowInv {n : ℕ} (A : Sq n) (i : Fin n) (y : Fin n → ℝ) (hc : A.adjugate i i ≠ 0) :
    ∃ a : ℝ, ∀ t : ℝ, (A.updateRow i (Function.update y i t))⁻¹ i i = (t-a)⁻¹ := by
  let c := A.adjugate i i
  let b := ∑ j ∈ Finset.univ.erase i, y j * A.adjugate j i
  refine ⟨-b/c, fun t => ?_⟩
  let M := A.updateRow i (Function.update y i t)
  have hco (j : Fin n) : M.adjugate j i = A.adjugate j i := by
    rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
    congr 1
    ext k l
    by_cases hk : k = i
    · subst k; simp
    · simp [M, Matrix.updateRow_ne hk]
  have hd : M.det = t*c + b := by
    have h := congrArg (fun B : Sq n => B i i) M.mul_adjugate
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hco] at h
    rw [← h, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [M, Matrix.updateRow_self, Function.update_self]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  change M⁻¹ i i = _
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, hd, hco]
  have hcn : c ≠ 0 := hc
  change (t*c+b)⁻¹ * c = _
  rw [show t - -b/c = (t*c+b)/c by field_simp; ring, inv_div]
  ring
lemma blow {d n : ℕ} (f : Fin n ↪ Fin d) (i : Fin n) :
    (∫⁻ G : Sample d n, ENNReal.ofReal (((of G).submatrix f id)⁻¹ i i ^ 2) ∂law d n) = ∞ := by
  let A := fun G : Sample d n => (of G).submatrix f id
  have hA : Continuous A := continuous_id.matrix_submatrix _ _
  let F := fun G => ENNReal.ofReal ((A G)⁻¹ i i ^ 2)
  have evalc : Continuous (fun B : Sq n => B i i) := continuous_id.matrix_elem i i
  have hF : Measurable F := ENNReal.continuous_ofReal.measurable.comp (((evalc.measurable.comp (measInv.comp hA.measurable))).pow_const 2)
  let U := {G | (A G).adjugate i i ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun (evalc.comp hA.matrix_adjugate) continuous_const
  have hu : (emb f : Sample d n) ∈ U := by
    have he : A (emb f) = 1 := by ext j k; change (if f k = f j then (1:ℝ) else 0) = _; simp [Matrix.one_apply, eq_comm]
    change (A (emb f)).adjugate i i ≠ 0
    simp [he]
  haveI : (rows n).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure _
  haveI : (law d n).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure _
  have hp := hU.measure_ne_zero (μ := law d n) ⟨_, hu⟩
  change (∫⁻ G, F G ∂law d n) = ∞
  rw [resamp (rows n) (f i) F hF]
  apply top_unique
  calc ∞ = ∫⁻ _ in U, (∞ : ℝ≥0∞) ∂law d n := by simp [hp]
       _ ≤ ∫⁻ G in U, ∫⁻ y, F (Function.update G (f i) y) ∂rows n ∂law d n := by
         apply setLIntegral_mono' hU.measurableSet
         intro G hG
         let K := fun y => F (Function.update G (f i) y)
         have hK : Measurable K := hF.comp (by fun_prop)
         change ∞ ≤ ∫⁻ y, K y ∂rows n
         rw [resamp γ i K hK]
         have hinner (y : Fin n → ℝ) : (∫⁻ t, K (Function.update y i t) ∂γ) = ∞ := by
           obtain ⟨a, ha⟩ := rowInv (A G) i y hG
           rw [← pole a]
           apply lintegral_congr
           intro t
           have hrow (z : Fin n → ℝ) : A (Function.update G (f i) z) = (A G).updateRow i z := by
             ext j k
             change Function.update G (f i) z (f j) k = _
             by_cases hj : j = i
             · subst j; simp [Matrix.updateRow_self]
             · rw [Function.update_of_ne (f.injective.ne hj), Matrix.updateRow_ne hj]; rfl
           simp [K, F, hrow, ha]
         simp [hinner]
       _ ≤ _ := setLIntegral_le_lintegral _ _

lemma posS {n d : ℕ} (E : Rect d n) (k : ℕ) : (E * Eᵀ + (1 / ((k:ℝ) + 1)) • (1 : Sq d)).PosDef := by
  apply Matrix.PosDef.posSemidef_add
  · exact Matrix.posSemidef_self_mul_conjTranspose E
  · exact Matrix.PosDef.one.smul (by positivity)
lemma covS {d : ℕ} (S : Sq d) (hS : S.PosDef) : (S ^ 2).PosDef ∧ CFC.sqrt (S^2) = S := by
  refine ⟨?_, CFC.sqrt_sq _ hS.posSemidef.nonneg⟩
  simpa only [hS.isHermitian.eq, pow_two] using Matrix.PosDef.conjTranspose_mul_self S (Matrix.mulVec_injective_of_isUnit hS.isUnit)
lemma finish {d n : ℕ} (f : Fin n ↪ Fin d) (i : Fin n) (b : ℝ≥0∞) (hb : b < ⊤) :
    ∃ C : Sq d, C.PosDef ∧ b < OMA.S_mo_495492.expectedNorm (n := n) C := by
  let P := emb f * (emb f)ᵀ
  let S := fun k : ℕ => P + (1 / ((k:ℝ) + 1)) • (1 : Sq d)
  have hS : Tendsto S atTop (𝓝 P) := by
    have ht : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [S] using (tendsto_const_nhds (x := P) |>.add (ht.smul_const (1 : Sq d)))
  let F := fun k (G : Sample d n) => ENNReal.ofReal ‖valM (S k) (of G)‖
  have hlim : ∀ G : Sample d n, ENNReal.ofReal (((of G).submatrix f id)⁻¹ i i ^ 2) ≤ liminf (fun k => F k G) atTop := by
    intro G
    let A := (of G).submatrix f id
    by_cases h : IsUnit A.det
    · have hh : ((P * of G)ᵀ * (P * of G)).det ≠ 0 := by rw [gram f (of G), Matrix.det_mul, Matrix.det_transpose]; exact mul_ne_zero h.ne_zero h.ne_zero
      have ht : Tendsto (fun k => F k G) atTop (𝓝 (ENNReal.ofReal ‖valM P (of G)‖)) := (contV _ _ hh).tendsto.comp hS
      rw [ht.liminf_eq, limitM f (of G) h]
      exact ENNReal.ofReal_le_ofReal (entryBound f A⁻¹ i)
    · change ENNReal.ofReal (A⁻¹ i i ^ 2) ≤ _
      simp [Matrix.nonsing_inv_apply_not_isUnit _ h]
  have hh : (∫⁻ G, liminf (fun k => F k G) atTop ∂law d n) ≤ liminf (fun k => ∫⁻ G, F k G ∂law d n) atTop := lintegral_liminf_le (fun k => measV (S k))
  by_contra hn
  push_neg at hn
  have hbound (k : ℕ) : (∫⁻ G, F k G ∂law d n) ≤ b := by
    obtain ⟨hc, hs⟩ := covS (S k) (posS (emb f) k)
    have h := hn ((S k)^2) hc
    rw [covEq (S k) hs] at h
    exact h
  have hle := (lintegral_mono (μ := law d n) hlim).trans hh
  rw [blow f i] at hle
  exact hb.not_ge (hle.trans (liminf_le_of_frequently_le' (Frequently.of_forall hbound)))
end
end Work

theorem OMA.solution : type_of% @OMA.S_mo_495492.main := by
  intro n d hn hd b hb
  exact Work.finish ⟨Fin.castLE hd.le, Fin.castLE_injective _⟩ ⟨0, hn⟩ b hb