import OMAStatements.S_mo_327215
import Mathlib

noncomputable section

namespace MO327215Analytic

open scoped Manifold ContDiff Topology
open Set Filter Function OMA.S_mo_327215

/-! ### 1. Connectedness and linear embedding of `ℂˣ` and `(ℂ × ℂ)ˣ` -/

lemma fst_ne_zero_of_unit (g : (ℂ × ℂ)ˣ) : g.1.1 ≠ 0 := by
  intro h
  have h1 : g.1.1 * g.2.1 = 1 := congr_arg Prod.fst g.val_inv
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

lemma snd_ne_zero_of_unit (g : (ℂ × ℂ)ˣ) : g.1.2 ≠ 0 := by
  intro h
  have h2 : g.1.2 * g.2.2 = 1 := congr_arg Prod.snd g.val_inv
  rw [h, zero_mul] at h2
  exact zero_ne_one h2

lemma connectedSpace_units_complex : ConnectedSpace ℂˣ := by
  have hpc : IsPathConnected (univ : Set ℂˣ) := by
    refine ⟨1, mem_univ _, fun z _ => ?_⟩
    let w : ℂ := Complex.log (z : ℂ)
    have hw : Complex.exp w = (z : ℂ) := Complex.exp_log z.ne_zero
    let f : ℝ → ℂˣ := fun t =>
      Units.mk0 (Complex.exp ((t : ℂ) * w)) (Complex.exp_ne_zero _)
    have hf : Continuous f := by
      rw [Units.continuous_iff]
      refine ⟨?_, ?_⟩
      · change Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * w))
        fun_prop
      · change Continuous (fun t : ℝ => (Complex.exp ((t : ℂ) * w))⁻¹)
        exact Continuous.inv₀ (by fun_prop) fun t => Complex.exp_ne_zero _
    refine ⟨⟨⟨fun t => f t, hf.comp continuous_subtype_val⟩, ?_, ?_⟩, fun _ => mem_univ _⟩
    · apply Units.ext; simp [f]
    · apply Units.ext; simp [f, hw]
  exact { toPreconnectedSpace := ⟨hpc.isConnected.isPreconnected⟩, toNonempty := ⟨1⟩ }

def unitsProdHomeo : (ℂ × ℂ)ˣ ≃ₜ ℂˣ × ℂˣ where
  toFun g := (Units.mk0 g.1.1 (fst_ne_zero_of_unit g), Units.mk0 g.1.2 (snd_ne_zero_of_unit g))
  invFun p := ⟨(p.1.1, p.2.1), (p.1.2, p.2.2),
    Prod.ext p.1.val_inv p.2.val_inv, Prod.ext p.1.inv_val p.2.inv_val⟩
  left_inv g := by
    apply Units.ext
    ext <;> rfl
  right_inv p := by
    ext <;> rfl
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · rw [Units.continuous_iff]
      refine ⟨continuous_fst.comp Units.continuous_val, ?_⟩
      change Continuous (fun g : (ℂ × ℂ)ˣ => g.1.1⁻¹)
      exact (continuous_fst.comp Units.continuous_val).inv₀ fst_ne_zero_of_unit
    · rw [Units.continuous_iff]
      refine ⟨continuous_snd.comp Units.continuous_val, ?_⟩
      change Continuous (fun g : (ℂ × ℂ)ˣ => g.1.2⁻¹)
      exact (continuous_snd.comp Units.continuous_val).inv₀ snd_ne_zero_of_unit
  continuous_invFun := by
    rw [Units.continuous_iff]
    refine ⟨(Units.continuous_val.comp continuous_fst).prodMk
        (Units.continuous_val.comp continuous_snd),
      (Units.continuous_coe_inv.comp continuous_fst).prodMk
        (Units.continuous_coe_inv.comp continuous_snd)⟩

lemma connectedSpace_units_prod : ConnectedSpace (ℂ × ℂ)ˣ := by
  have : ConnectedSpace ℂˣ := connectedSpace_units_complex
  have hconn : IsConnected (univ : Set (ℂˣ × ℂˣ)) := isConnected_univ
  have himg : IsConnected (unitsProdHomeo.symm '' (univ : Set (ℂˣ × ℂˣ))) :=
    hconn.image _ unitsProdHomeo.symm.continuous.continuousOn
  have hsurj : unitsProdHomeo.symm '' (univ : Set (ℂˣ × ℂˣ)) = univ := by
    ext x; simp only [mem_image, mem_univ, true_and, iff_true]
    exact ⟨unitsProdHomeo x, unitsProdHomeo.left_inv x⟩
  rw [hsurj] at himg
  exact { toPreconnectedSpace := ⟨himg.isPreconnected⟩, toNonempty := ⟨1⟩ }

def unitsProdLinearRep : (ℂ × ℂ)ˣ →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  toFun g :=
    ⟨Matrix.diagonal ![g.1.1, g.1.2], Matrix.diagonal ![g.2.1, g.2.2],
      by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.diagonal, fst_ne_zero_of_unit g, snd_ne_zero_of_unit g],
      by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.diagonal, fst_ne_zero_of_unit g, snd_ne_zero_of_unit g]⟩
  map_one' := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  map_mul' g h := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, Matrix.mul_apply]

lemma unitsProdLinearRep_inj : Injective unitsProdLinearRep := by
  intro g h hgh
  have hm := congr_arg Units.val hgh
  apply Units.ext
  apply Prod.ext
  · have := congr_fun (congr_fun hm 0) 0; simpa [unitsProdLinearRep, Matrix.diagonal] using this
  · have := congr_fun (congr_fun hm 1) 1; simpa [unitsProdLinearRep, Matrix.diagonal] using this

lemma unitsProdLinearRep_cont : Continuous unitsProdLinearRep := by
  rw [Units.continuous_iff]
  refine ⟨continuous_pi fun i => continuous_pi fun j => ?_,
    continuous_pi fun i => continuous_pi fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;>
      dsimp [unitsProdLinearRep, Matrix.diagonal]
    · exact continuous_fst.comp Units.continuous_val
    · exact continuous_const
    · exact continuous_const
    · exact continuous_snd.comp Units.continuous_val
  · fin_cases i <;> fin_cases j <;>
      dsimp [unitsProdLinearRep, Matrix.diagonal]
    · exact continuous_fst.comp Units.continuous_coe_inv
    · exact continuous_const
    · exact continuous_const
    · exact continuous_snd.comp Units.continuous_coe_inv

lemma dense_units_complex_ne_one : Dense ({τ : ℂˣ | τ ≠ 1} : Set ℂˣ) := by
  rw [dense_iff_closure_eq, eq_univ_iff_forall]
  intro z
  by_cases hz : z ≠ 1
  · exact subset_closure hz
  · push Not at hz
    subst hz
    rw [mem_closure_iff_nhds]
    intro U hU
    have hcont : Continuous
        (fun t : ℝ => Units.mk0 (Complex.exp (t : ℂ)) (Complex.exp_ne_zero _)) := by
      rw [Units.continuous_iff]
      refine ⟨?_, ?_⟩
      · change Continuous (fun t : ℝ => Complex.exp (t : ℂ)); fun_prop
      · change Continuous (fun t : ℝ => (Complex.exp (t : ℂ))⁻¹)
        exact Continuous.inv₀ (by fun_prop) fun t => Complex.exp_ne_zero _
    have h0 : Units.mk0 (Complex.exp ((0 : ℝ) : ℂ)) (Complex.exp_ne_zero _) = (1 : ℂˣ) := by
      apply Units.ext; simp
    have hpre :
        (fun t : ℝ => Units.mk0 (Complex.exp (t : ℂ)) (Complex.exp_ne_zero _)) ⁻¹' U ∈
          𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by rwa [h0])
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
    refine ⟨Units.mk0 (Complex.exp ((ε / 2 : ℝ) : ℂ)) (Complex.exp_ne_zero _), ?_, ?_⟩
    · apply hball
      change dist (ε / 2) 0 < ε
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    · intro heq
      have hval : Complex.exp ((ε / 2 : ℝ) : ℂ) = 1 := congr_arg Units.val heq
      have hre : Real.exp (ε / 2) = 1 := by
        have := congr_arg Complex.re hval
        rw [Complex.exp_ofReal_re, Complex.one_re] at this
        exact this
      have h0' : ε / 2 = 0 := Real.exp_strictMono.injective (by simpa using hre)
      linarith

/-! ### 2. Complex projective space `CP n` -/

abbrev NZ (n : ℕ) : Type := {v : Fin n → ℂ // v ≠ 0}

def projSetoid (n : ℕ) : Setoid (NZ n) where
  r v w := ∃ c : ℂˣ, c.1 • v.1 = w.1
  iseqv := ⟨fun v => ⟨1, one_smul _ _⟩,
    fun ⟨c, h⟩ => ⟨c⁻¹, by rw [← h, ← mul_smul, Units.inv_mul, one_smul]⟩,
    fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₂ * c₁, by rw [Units.val_mul, mul_smul, h₁, h₂]⟩⟩

abbrev CP (n : ℕ) : Type := Quotient (projSetoid n)

def mkCP {n : ℕ} (v : Fin n → ℂ) (hv : v ≠ 0) : CP n :=
  Quotient.mk (projSetoid n) ⟨v, hv⟩

lemma mkCP_eq_iff {n : ℕ} {v w : Fin n → ℂ} {hv : v ≠ 0} {hw : w ≠ 0} :
    mkCP v hv = mkCP w hw ↔ ∃ c : ℂˣ, c.1 • v = w :=
  Quotient.eq (r := projSetoid n)

lemma isOpenQuotientMap_mk (n : ℕ) :
    IsOpenQuotientMap (Quotient.mk (projSetoid n)) := by
  refine ⟨Quotient.mk_surjective, continuous_quot_mk, ?_⟩
  intro U hU
  rw [isOpen_coinduced]
  have hpre : Quotient.mk (projSetoid n) ⁻¹' (Quotient.mk (projSetoid n) '' U) =
      ⋃ c : ℂˣ, (fun v : NZ n => (⟨c.1 • v.1, smul_ne_zero c.ne_zero v.2⟩ : NZ n)) ⁻¹' U := by
    ext v
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨w, hwU, hvw⟩
      obtain ⟨c, hc⟩ := (Quotient.eq (r := projSetoid n)).mp hvw
      refine ⟨c⁻¹, ?_⟩
      change (⟨(c⁻¹).1 • v.1, _⟩ : NZ n) ∈ U
      have hsub : (⟨(c⁻¹).1 • v.1, smul_ne_zero c⁻¹.ne_zero v.2⟩ : NZ n) = w := by
        apply Subtype.ext
        change (c⁻¹).1 • v.1 = w.1
        rw [← hc, ← mul_smul, Units.inv_mul, one_smul]
      rw [hsub]
      exact hwU
    · rintro ⟨c, hcU⟩
      exact ⟨⟨c.1 • v.1, smul_ne_zero c.ne_zero v.2⟩, hcU,
        (Quotient.eq (r := projSetoid n)).mpr ⟨c⁻¹, by rw [← mul_smul, Units.inv_mul, one_smul]⟩⟩
  change IsOpen (Quotient.mk (projSetoid n) ⁻¹' (Quotient.mk (projSetoid n) '' U))
  rw [hpre]
  refine isOpen_iUnion fun c => hU.preimage ?_
  have hc : Continuous (fun v : NZ n => c.1 • v.1) := by fun_prop
  exact hc.subtype_mk _

instance compactSpace_CP (n : ℕ) : CompactSpace (CP n) := by
  let S : Set (Fin n → ℂ) := Metric.sphere 0 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let f : S → CP n := fun v => mkCP v.1 (by
    intro h0
    have h1 : ‖v.1‖ = 1 := by rw [← dist_zero_right]; exact v.2
    rw [h0, norm_zero] at h1
    norm_num at h1)
  have hf : Continuous f :=
    continuous_quot_mk.comp (continuous_subtype_val.subtype_mk _)
  have hsurj : Surjective f := by
    intro q
    induction q using Quotient.inductionOn with
    | h v =>
      have hnpos : (0 : ℝ) < ‖v.1‖ := norm_pos_iff.mpr v.2
      have hnne : (‖v.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnpos)
      let w : Fin n → ℂ := ((‖v.1‖ : ℂ)⁻¹) • v.1
      have hw : w ∈ S := by
        change dist w 0 = 1
        rw [dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hnpos), inv_mul_cancel₀ (ne_of_gt hnpos)]
      refine ⟨⟨w, hw⟩, ?_⟩
      exact mkCP_eq_iff.mpr ⟨Units.mk0 (‖v.1‖ : ℂ) hnne, by
        simp only [Units.val_mk0, w, smul_smul, mul_inv_cancel₀ hnne, one_smul]⟩
  rw [← isCompact_univ_iff, ← hsurj.range_eq]
  exact isCompact_range hf

def sqNorm {n : ℕ} (v : NZ n) : ℝ := ∑ i : Fin n, ‖v.1 i‖ ^ 2

lemma sqNorm_pos {n : ℕ} (v : NZ n) : 0 < sqNorm v := by
  have hex : ∃ i, v.1 i ≠ 0 := by
    by_contra h
    push Not at h
    exact v.2 (funext h)
  obtain ⟨i, hi⟩ := hex
  have hterm : 0 < ‖v.1 i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (fun j _ => sq_nonneg ‖v.1 j‖) (Finset.mem_univ i))

lemma sqNorm_ne_zero_complex {n : ℕ} (v : NZ n) : (sqNorm v : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (sqNorm_pos v))

def projMatRaw {n : ℕ} (v : NZ n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => v.1 i * star (v.1 j) / (sqNorm v : ℂ)

lemma projMatRaw_eq_of_rel {n : ℕ} {v w : NZ n} (h : (projSetoid n).r v w) :
    projMatRaw v = projMatRaw w := by
  obtain ⟨c, hc⟩ := h
  ext i j
  simp only [projMatRaw, ← hc, Pi.smul_apply, smul_eq_mul, star_mul']
  have hsq : sqNorm w = ‖c.1‖ ^ 2 * sqNorm v := by
    simp only [sqNorm, ← hc, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  have hcs : c.1 * star c.1 = (‖c.1‖ ^ 2 : ℂ) := by
    change c.1 * (starRingEnd ℂ) c.1 = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hcn : (‖c.1‖ ^ 2 : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr c.ne_zero)
  have hsqC : (sqNorm w : ℂ) = (‖c.1‖ ^ 2 : ℂ) * (sqNorm v : ℂ) := by
    exact_mod_cast hsq
  rw [hsqC]
  have hnum : c.1 * v.1 i * (star c.1 * star (v.1 j)) =
      (‖c.1‖ ^ 2 : ℂ) * (v.1 i * star (v.1 j)) := by
    calc c.1 * v.1 i * (star c.1 * star (v.1 j))
        = (c.1 * star c.1) * (v.1 i * star (v.1 j)) := by ring
      _ = (‖c.1‖ ^ 2 : ℂ) * (v.1 i * star (v.1 j)) := by rw [hcs]
  rw [hnum, mul_div_mul_left _ _ hcn]

def projMat (n : ℕ) : CP n → Matrix (Fin n) (Fin n) ℂ :=
  Quotient.lift projMatRaw (fun _ _ h => projMatRaw_eq_of_rel h)

lemma continuous_projMat (n : ℕ) : Continuous (projMat n) := by
  refine continuous_quot_lift _ ?_
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hsq : Continuous (fun v : NZ n => (sqNorm v : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun k _ =>
        ((continuous_apply k).comp continuous_subtype_val).norm.pow 2)
  exact (((continuous_apply i).comp continuous_subtype_val).mul
    (continuous_star.comp ((continuous_apply j).comp continuous_subtype_val))).div
    hsq sqNorm_ne_zero_complex

lemma injective_projMat (n : ℕ) : Injective (projMat n) := by
  intro p q hpq
  induction p using Quotient.inductionOn with
  | h v =>
    induction q using Quotient.inductionOn with
    | h w =>
      have hraw : projMatRaw v = projMatRaw w := hpq
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, v.1 i₀ ≠ 0 := by
        by_contra h; push Not at h; exact v.2 (funext h)
      have hdiag : projMatRaw v i₀ i₀ = projMatRaw w i₀ i₀ := congr_fun (congr_fun hraw i₀) i₀
      have hv0 : projMatRaw v i₀ i₀ ≠ 0 := by
        simp only [projMatRaw]
        exact div_ne_zero (mul_ne_zero hi₀ (star_ne_zero.mpr hi₀)) (sqNorm_ne_zero_complex v)
      have hw0 : w.1 i₀ ≠ 0 := by
        intro h0
        rw [hdiag] at hv0
        simp [projMatRaw, h0] at hv0
      let α : ℂ := star (v.1 i₀) / (sqNorm v : ℂ)
      let β : ℂ := star (w.1 i₀) / (sqNorm w : ℂ)
      have hα : α ≠ 0 := div_ne_zero (star_ne_zero.mpr hi₀) (sqNorm_ne_zero_complex v)
      have hβ : β ≠ 0 := div_ne_zero (star_ne_zero.mpr hw0) (sqNorm_ne_zero_complex w)
      refine (Quotient.eq (r := projSetoid n)).mpr ⟨Units.mk0 (α / β) (div_ne_zero hα hβ), ?_⟩
      ext i
      have hi := congr_fun (congr_fun hraw i) i₀
      simp only [projMatRaw] at hi
      have hi' : v.1 i * α = w.1 i * β := by
        simpa [α, β, mul_div_assoc] using hi
      simp only [Pi.smul_apply, smul_eq_mul, Units.val_mk0]
      rw [div_mul_eq_mul_div, mul_comm α, hi', mul_div_cancel_right₀ _ hβ]

instance t2Space_CP (n : ℕ) : T2Space (CP n) :=
  T2Space.of_injective_continuous (injective_projMat n) (continuous_projMat n)

/-! ### 3. The blowup `X_C = Bl_{[0:0:1]}(CP2)` -/

abbrev CP2 : Type := CP 3
abbrev CP1 : Type := CP 2

def relRaw (v : NZ 3) (w : NZ 2) : Prop := v.1 0 * w.1 1 = v.1 1 * w.1 0

lemma relRaw_iff_of_rel {v v' : NZ 3} {w w' : NZ 2}
    (hv : (projSetoid 3).r v v') (hw : (projSetoid 2).r w w') :
    relRaw v w ↔ relRaw v' w' := by
  obtain ⟨c, hc⟩ := hv
  obtain ⟨d, hd⟩ := hw
  simp only [relRaw, ← hc, ← hd, Pi.smul_apply, smul_eq_mul]
  constructor
  · intro h
    calc c.1 * v.1 0 * (d.1 * w.1 1) = (c.1 * d.1) * (v.1 0 * w.1 1) := by ring
      _ = (c.1 * d.1) * (v.1 1 * w.1 0) := by rw [h]
      _ = c.1 * v.1 1 * (d.1 * w.1 0) := by ring
  · intro h
    have hcd : c.1 * d.1 ≠ 0 := mul_ne_zero c.ne_zero d.ne_zero
    apply mul_left_cancel₀ hcd
    calc (c.1 * d.1) * (v.1 0 * w.1 1) = c.1 * v.1 0 * (d.1 * w.1 1) := by ring
      _ = c.1 * v.1 1 * (d.1 * w.1 0) := h
      _ = (c.1 * d.1) * (v.1 1 * w.1 0) := by ring

def rel : CP2 → CP1 → Prop :=
  Quotient.lift₂ relRaw fun _ _ _ _ hv hw => propext (relRaw_iff_of_rel hv hw)

lemma isClosed_rel : IsClosed {pq : CP2 × CP1 | rel pq.1 pq.2} := by
  have hqm : IsOpenQuotientMap
      (Prod.map (Quotient.mk (projSetoid 3)) (Quotient.mk (projSetoid 2))) :=
    (isOpenQuotientMap_mk 3).prodMap (isOpenQuotientMap_mk 2)
  rw [← hqm.isQuotientMap.isClosed_preimage]
  have hpre : Prod.map (Quotient.mk (projSetoid 3)) (Quotient.mk (projSetoid 2)) ⁻¹'
      {pq : CP2 × CP1 | rel pq.1 pq.2} =
      {p : NZ 3 × NZ 2 | p.1.1 0 * p.2.1 1 - p.1.1 1 * p.2.1 0 = 0} := by
    ext ⟨v, w⟩
    simp [rel, relRaw, sub_eq_zero]
  rw [hpre]
  have hc : Continuous (fun p : NZ 3 × NZ 2 => p.1.1 0 * p.2.1 1 - p.1.1 1 * p.2.1 0) :=
    (((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd))).sub
    (((continuous_apply 1).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)))
  exact isClosed_eq hc continuous_const

def X_C : Type := {pq : CP2 × CP1 // rel pq.1 pq.2}

instance : TopologicalSpace X_C :=
  inferInstanceAs (TopologicalSpace {pq : CP2 × CP1 // rel pq.1 pq.2})
instance : T2Space X_C := inferInstanceAs (T2Space {pq : CP2 × CP1 // rel pq.1 pq.2})

instance : CompactSpace X_C :=
  isCompact_iff_compactSpace.mp isClosed_rel.isCompact

def piC (q : X_C) : CP2 := q.1.1

lemma continuous_piC : Continuous piC := continuous_fst.comp continuous_subtype_val

def p0 : CP2 := mkCP ![0, 0, 1] (by intro h; have := congr_fun h 2; simp at this)

def e1Pt : X_C :=
  ⟨(p0, mkCP ![1, 0] (by intro h; have := congr_fun h 0; simp at this)), by
    simp [p0, mkCP, rel, relRaw]⟩

def e2Pt : X_C :=
  ⟨(p0, mkCP ![0, 1] (by intro h; have := congr_fun h 1; simp at this)), by
    simp [p0, mkCP, rel, relRaw]⟩

lemma e1Pt_ne_e2Pt : e1Pt ≠ e2Pt := by
  intro h
  have hq : e1Pt.1.2 = e2Pt.1.2 := congr_arg (fun z : X_C => z.1.2) h
  obtain ⟨c, hc⟩ := mkCP_eq_iff.mp hq
  have h0 := congr_fun hc 0
  simp at h0

lemma piC_injective_away {q₁ q₂ : X_C} (h1 : piC q₁ ≠ p0) (heq : piC q₁ = piC q₂) : q₁ = q₂ := by
  apply Subtype.ext
  apply Prod.ext heq
  rcases q₁ with ⟨⟨p₁, r₁⟩, hr₁⟩
  rcases q₂ with ⟨⟨p₂, r₂⟩, hr₂⟩
  dsimp [piC] at h1 heq
  subst heq
  induction p₁ using Quotient.inductionOn with
  | h v =>
    induction r₁ using Quotient.inductionOn with
    | h w₁ =>
      induction r₂ using Quotient.inductionOn with
      | h w₂ =>
        change relRaw v w₁ at hr₁
        change relRaw v w₂ at hr₂
        unfold relRaw at hr₁ hr₂
        have hv01 : v.1 0 ≠ 0 ∨ v.1 1 ≠ 0 := by
          by_contra h
          push Not at h
          have hv2 : v.1 2 ≠ 0 := by
            intro h2; apply v.2; ext i; fin_cases i <;> simp [h.1, h.2, h2]
          apply h1
          exact (Quotient.eq (r := projSetoid 3)).mpr ⟨Units.mk0 (v.1 2)⁻¹ (inv_ne_zero hv2), by
            ext i; fin_cases i <;> simp [h.1, h.2, inv_mul_cancel₀ hv2]⟩
        rcases hv01 with hv0 | hv1
        · have hw10 : w₁.1 0 ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hr₁
            have hw11 : w₁.1 1 = 0 := (mul_eq_zero.mp hr₁).resolve_left hv0
            exact w₁.2 (funext fun i => by fin_cases i <;> assumption)
          have hw20 : w₂.1 0 ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hr₂
            have hw21 : w₂.1 1 = 0 := (mul_eq_zero.mp hr₂).resolve_left hv0
            exact w₂.2 (funext fun i => by fin_cases i <;> assumption)
          refine (Quotient.eq (r := projSetoid 2)).mpr
            ⟨Units.mk0 (w₂.1 0 / w₁.1 0) (div_ne_zero hw20 hw10), ?_⟩
          ext i; fin_cases i
          · simp [div_mul_cancel₀ _ hw10]
          · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, Units.val_mk0]
            apply mul_left_cancel₀ hv0
            calc v.1 0 * (w₂.1 0 / w₁.1 0 * w₁.1 1)
                = (w₂.1 0 / w₁.1 0) * (v.1 0 * w₁.1 1) := by ring
              _ = (w₂.1 0 / w₁.1 0) * (v.1 1 * w₁.1 0) := by rw [hr₁]
              _ = v.1 1 * w₂.1 0 := by field_simp [hw10]
              _ = v.1 0 * w₂.1 1 := hr₂.symm
        · have hw11 : w₁.1 1 ≠ 0 := by
            intro h1'; rw [h1', mul_zero] at hr₁
            have hw10 : w₁.1 0 = 0 := (mul_eq_zero.mp hr₁.symm).resolve_left hv1
            exact w₁.2 (funext fun i => by fin_cases i <;> assumption)
          have hw21 : w₂.1 1 ≠ 0 := by
            intro h1'; rw [h1', mul_zero] at hr₂
            have hw20 : w₂.1 0 = 0 := (mul_eq_zero.mp hr₂.symm).resolve_left hv1
            exact w₂.2 (funext fun i => by fin_cases i <;> assumption)
          refine (Quotient.eq (r := projSetoid 2)).mpr
            ⟨Units.mk0 (w₂.1 1 / w₁.1 1) (div_ne_zero hw21 hw11), ?_⟩
          ext i; fin_cases i
          · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, Units.val_mk0]
            apply mul_left_cancel₀ hv1
            calc v.1 1 * (w₂.1 1 / w₁.1 1 * w₁.1 0)
                = (w₂.1 1 / w₁.1 1) * (v.1 1 * w₁.1 0) := by ring
              _ = (w₂.1 1 / w₁.1 1) * (v.1 0 * w₁.1 1) := by rw [← hr₁]
              _ = v.1 0 * w₂.1 1 := by field_simp [hw11]
              _ = v.1 1 * w₂.1 0 := hr₂
          · simp [div_mul_cancel₀ _ hw11]

/-! ### 4. Coordinate functions and 4 holomorphic charts on `X_C` -/

def nzCoord {n : ℕ} (k : Fin n) : CP n → Prop :=
  Quotient.lift (fun v : NZ n => v.1 k ≠ 0) fun v w ⟨c, hc⟩ => by
    simp [← hc, c.ne_zero]

lemma isOpen_nzCoord {n : ℕ} (k : Fin n) : IsOpen {p : CP n | nzCoord k p} := by
  rw [← (isOpenQuotientMap_mk n).isQuotientMap.isOpen_preimage]
  change IsOpen {v : NZ n | v.1 k ≠ 0}
  exact isOpen_ne_fun ((continuous_apply k).comp continuous_subtype_val) continuous_const

def ratioCoord {n : ℕ} (i j : Fin n) : CP n → ℂ :=
  Quotient.lift (fun v : NZ n => v.1 i / v.1 j) fun v w ⟨c, hc⟩ => by
    simp only [← hc, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ c.ne_zero]

lemma continuousOn_ratioCoord {n : ℕ} (i j : Fin n) :
    ContinuousOn (ratioCoord i j) {p : CP n | nzCoord j p} := by
  rw [continuousOn_open_iff (isOpen_nzCoord j)]
  intro V hV
  rw [← (isOpenQuotientMap_mk n).isQuotientMap.isOpen_preimage]
  have hpre : Quotient.mk (projSetoid n) ⁻¹' ({p : CP n | nzCoord j p} ∩ ratioCoord i j ⁻¹' V) =
      {v : NZ n | v.1 j ≠ 0} ∩ (fun v : NZ n => v.1 i / v.1 j) ⁻¹' V := by
    ext v; rfl
  rw [hpre]
  have hopen : IsOpen {v : NZ n | v.1 j ≠ 0} :=
    isOpen_ne_fun ((continuous_apply j).comp continuous_subtype_val) continuous_const
  have hcont : ContinuousOn (fun v : NZ n => v.1 i / v.1 j) {v : NZ n | v.1 j ≠ 0} :=
    ((continuous_apply i).comp continuous_subtype_val).continuousOn.div
      ((continuous_apply j).comp continuous_subtype_val).continuousOn fun v hv => hv
  exact (continuousOn_open_iff hopen).mp hcont V hV

def chart0Inv (p : ℂ × ℂ) : X_C :=
  ⟨(mkCP ![1, p.1, p.2] (by intro h; have := congr_fun h 0; simp at this),
    mkCP ![1, p.1] (by intro h; have := congr_fun h 0; simp at this)), by
    simp [mkCP, rel, relRaw]⟩

def chart0 : OpenPartialHomeomorph X_C (ℂ × ℂ) where
  toFun q := (ratioCoord 1 0 q.1.1, ratioCoord 2 0 q.1.1)
  invFun := chart0Inv
  source := {q : X_C | nzCoord 0 q.1.1}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := one_ne_zero
  left_inv' q hq := by
    rcases q with ⟨⟨p₁, r₁⟩, hr⟩
    induction p₁ using Quotient.inductionOn with
    | h v =>
      induction r₁ using Quotient.inductionOn with
      | h w =>
        change v.1 0 ≠ 0 at hq
        change relRaw v w at hr
        unfold relRaw at hr
        have hw0 : w.1 0 ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hr
          have hw1 : w.1 1 = 0 := (mul_eq_zero.mp hr).resolve_left hq
          exact w.2 (funext fun i => by fin_cases i <;> assumption)
        apply Subtype.ext; apply Prod.ext
        · exact (Quotient.eq (r := projSetoid 3)).mpr ⟨Units.mk0 (v.1 0) hq, by
            ext i; fin_cases i <;> simp [ratioCoord, mul_div_cancel₀ _ hq]⟩
        · exact (Quotient.eq (r := projSetoid 2)).mpr ⟨Units.mk0 (w.1 0) hw0, by
            ext i; fin_cases i
            · simp
            · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, Units.val_mk0,
                Matrix.cons_val_one, ratioCoord]
              change w.1 0 * (v.1 1 / v.1 0) = w.1 1
              apply mul_left_cancel₀ hq
              calc v.1 0 * (w.1 0 * (v.1 1 / v.1 0)) = v.1 1 * w.1 0 := by field_simp [hq]
                _ = v.1 0 * w.1 1 := hr.symm⟩
  right_inv' p _ := by
    ext <;> simp [chart0Inv, mkCP, ratioCoord]
  open_source := (isOpen_nzCoord 0).preimage continuous_piC
  open_target := isOpen_univ
  continuousOn_toFun :=
    ((continuousOn_ratioCoord 1 0).comp continuous_piC.continuousOn (fun _ h => h)).prodMk
      ((continuousOn_ratioCoord 2 0).comp continuous_piC.continuousOn (fun _ h => h))
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk ?_ ?_
    · refine continuous_quot_mk.comp (Continuous.subtype_mk ?_ _)
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_fst
      · exact continuous_snd
    · refine continuous_quot_mk.comp (Continuous.subtype_mk ?_ _)
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_fst

def chart1Inv (p : ℂ × ℂ) : X_C :=
  ⟨(mkCP ![p.1, 1, p.2] (by intro h; have := congr_fun h 1; simp at this),
    mkCP ![p.1, 1] (by intro h; have := congr_fun h 1; simp at this)), by
    simp [mkCP, rel, relRaw]⟩

def chart1 : OpenPartialHomeomorph X_C (ℂ × ℂ) where
  toFun q := (ratioCoord 0 1 q.1.1, ratioCoord 2 1 q.1.1)
  invFun := chart1Inv
  source := {q : X_C | nzCoord 1 q.1.1}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := one_ne_zero
  left_inv' q hq := by
    rcases q with ⟨⟨p₁, r₁⟩, hr⟩
    induction p₁ using Quotient.inductionOn with
    | h v =>
      induction r₁ using Quotient.inductionOn with
      | h w =>
        change v.1 1 ≠ 0 at hq
        change relRaw v w at hr
        unfold relRaw at hr
        have hw1 : w.1 1 ≠ 0 := by
          intro h1; rw [h1, mul_zero] at hr
          have hw0 : w.1 0 = 0 := (mul_eq_zero.mp hr.symm).resolve_left hq
          exact w.2 (funext fun i => by fin_cases i <;> assumption)
        apply Subtype.ext; apply Prod.ext
        · exact (Quotient.eq (r := projSetoid 3)).mpr ⟨Units.mk0 (v.1 1) hq, by
            ext i; fin_cases i <;> simp [ratioCoord, mul_div_cancel₀ _ hq]⟩
        · exact (Quotient.eq (r := projSetoid 2)).mpr ⟨Units.mk0 (w.1 1) hw1, by
            ext i; fin_cases i
            · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, Units.val_mk0,
                Matrix.cons_val_zero, ratioCoord]
              change w.1 1 * (v.1 0 / v.1 1) = w.1 0
              apply mul_left_cancel₀ hq
              calc v.1 1 * (w.1 1 * (v.1 0 / v.1 1)) = v.1 0 * w.1 1 := by field_simp [hq]
                _ = v.1 1 * w.1 0 := hr
            · simp⟩
  right_inv' p _ := by
    ext <;> simp [chart1Inv, mkCP, ratioCoord]
  open_source := (isOpen_nzCoord 1).preimage continuous_piC
  open_target := isOpen_univ
  continuousOn_toFun :=
    ((continuousOn_ratioCoord 0 1).comp continuous_piC.continuousOn (fun _ h => h)).prodMk
      ((continuousOn_ratioCoord 2 1).comp continuous_piC.continuousOn (fun _ h => h))
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk ?_ ?_
    · refine continuous_quot_mk.comp (Continuous.subtype_mk ?_ _)
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_fst
      · exact continuous_const
      · exact continuous_snd
    · refine continuous_quot_mk.comp (Continuous.subtype_mk ?_ _)
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_fst
      · exact continuous_const

def chart2Inv (p : ℂ × ℂ) : X_C :=
  ⟨(mkCP ![p.1, p.1 * p.2, 1] (by intro h; have := congr_fun h 2; simp at this),
    mkCP ![1, p.2] (by intro h; have := congr_fun h 0; simp at this)), by
    simp [mkCP, rel, relRaw]⟩

def chart2 : OpenPartialHomeomorph X_C (ℂ × ℂ) where
  toFun q := (ratioCoord 0 2 q.1.1, ratioCoord 1 0 q.1.2)
  invFun := chart2Inv
  source := {q : X_C | nzCoord 2 q.1.1 ∧ nzCoord 0 q.1.2}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := ⟨one_ne_zero, one_ne_zero⟩
  left_inv' q hq := by
    rcases q with ⟨⟨p₁, r₁⟩, hr⟩
    induction p₁ using Quotient.inductionOn with
    | h v =>
      induction r₁ using Quotient.inductionOn with
      | h w =>
        rcases hq with ⟨hv2, hw0⟩
        change v.1 2 ≠ 0 at hv2
        change w.1 0 ≠ 0 at hw0
        change relRaw v w at hr
        unfold relRaw at hr
        apply Subtype.ext; apply Prod.ext
        · exact (Quotient.eq (r := projSetoid 3)).mpr ⟨Units.mk0 (v.1 2) hv2, by
            ext i; fin_cases i
            · simp [ratioCoord, mul_div_cancel₀ _ hv2]
            · change v.1 2 * (v.1 0 / v.1 2 * (w.1 1 / w.1 0)) = v.1 1
              apply mul_left_cancel₀ hw0
              calc w.1 0 * (v.1 2 * (v.1 0 / v.1 2 * (w.1 1 / w.1 0)))
                  = v.1 0 * w.1 1 := by field_simp [hv2, hw0]
                _ = v.1 1 * w.1 0 := hr
                _ = w.1 0 * v.1 1 := by ring
            · simp⟩
        · exact (Quotient.eq (r := projSetoid 2)).mpr ⟨Units.mk0 (w.1 0) hw0, by
            ext i; fin_cases i <;> simp [ratioCoord, mul_div_cancel₀ _ hw0]⟩
  right_inv' p _ := by
    ext <;> simp [chart2Inv, mkCP, ratioCoord]
  open_source := ((isOpen_nzCoord 2).preimage continuous_piC).inter
    ((isOpen_nzCoord 0).preimage (continuous_snd.comp continuous_subtype_val))
  open_target := isOpen_univ
  continuousOn_toFun :=
    ((continuousOn_ratioCoord 0 2).comp continuous_piC.continuousOn (fun _ h => h.1)).prodMk
      ((continuousOn_ratioCoord 1 0).comp (continuous_snd.comp continuous_subtype_val).continuousOn
        (fun _ h => h.2))
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk ?_ ?_
    · refine continuous_quot_mk.comp (Continuous.subtype_mk ?_ _)
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_fst
      · exact continuous_fst.mul continuous_snd
      · exact continuous_const
    · refine continuous_quot_mk.comp (Continuous.subtype_mk ?_ _)
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_snd

def chart3Inv (p : ℂ × ℂ) : X_C :=
  ⟨(mkCP ![p.1 * p.2, p.1, 1] (by intro h; have := congr_fun h 2; simp at this),
    mkCP ![p.2, 1] (by intro h; have := congr_fun h 1; simp at this)), by
    simp [mkCP, rel, relRaw]⟩

def chart3 : OpenPartialHomeomorph X_C (ℂ × ℂ) where
  toFun q := (ratioCoord 1 2 q.1.1, ratioCoord 0 1 q.1.2)
  invFun := chart3Inv
  source := {q : X_C | nzCoord 2 q.1.1 ∧ nzCoord 1 q.1.2}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := ⟨one_ne_zero, one_ne_zero⟩
  left_inv' q hq := by
    rcases q with ⟨⟨p₁, r₁⟩, hr⟩
    induction p₁ using Quotient.inductionOn with
    | h v =>
      induction r₁ using Quotient.inductionOn with
      | h w =>
        rcases hq with ⟨hv2, hw1⟩
        change v.1 2 ≠ 0 at hv2
        change w.1 1 ≠ 0 at hw1
        change relRaw v w at hr
        unfold relRaw at hr
        apply Subtype.ext; apply Prod.ext
        · exact (Quotient.eq (r := projSetoid 3)).mpr ⟨Units.mk0 (v.1 2) hv2, by
            ext i; fin_cases i
            · change v.1 2 * (v.1 1 / v.1 2 * (w.1 0 / w.1 1)) = v.1 0
              apply mul_left_cancel₀ hw1
              calc w.1 1 * (v.1 2 * (v.1 1 / v.1 2 * (w.1 0 / w.1 1)))
                  = v.1 1 * w.1 0 := by field_simp [hv2, hw1]
                _ = v.1 0 * w.1 1 := hr.symm
                _ = w.1 1 * v.1 0 := by ring
            · simp [ratioCoord, mul_div_cancel₀ _ hv2]
            · simp⟩
        · exact (Quotient.eq (r := projSetoid 2)).mpr ⟨Units.mk0 (w.1 1) hw1, by
            ext i; fin_cases i <;> simp [ratioCoord, mul_div_cancel₀ _ hw1]⟩
  right_inv' p _ := by
    ext <;> simp [chart3Inv, mkCP, ratioCoord]
  open_source := ((isOpen_nzCoord 2).preimage continuous_piC).inter
    ((isOpen_nzCoord 1).preimage (continuous_snd.comp continuous_subtype_val))
  open_target := isOpen_univ
  continuousOn_toFun :=
    ((continuousOn_ratioCoord 1 2).comp continuous_piC.continuousOn (fun _ h => h.1)).prodMk
      ((continuousOn_ratioCoord 0 1).comp (continuous_snd.comp continuous_subtype_val).continuousOn
        (fun _ h => h.2))
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk ?_ ?_
    · refine continuous_quot_mk.comp (Continuous.subtype_mk ?_ _)
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_fst.mul continuous_snd
      · exact continuous_fst
      · exact continuous_const
    · refine continuous_quot_mk.comp (Continuous.subtype_mk ?_ _)
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_snd
      · exact continuous_const

lemma mem_charts_cover (q : X_C) :
    q ∈ chart0.source ∨ q ∈ chart1.source ∨ q ∈ chart2.source ∨ q ∈ chart3.source := by
  rcases q with ⟨⟨p₁, r₁⟩, _⟩
  induction p₁ using Quotient.inductionOn with
  | h v =>
    induction r₁ using Quotient.inductionOn with
    | h w =>
      by_cases hv0 : v.1 0 ≠ 0
      · exact Or.inl hv0
      · by_cases hv1 : v.1 1 ≠ 0
        · exact Or.inr (Or.inl hv1)
        · push Not at hv0 hv1
          have hv2 : v.1 2 ≠ 0 := by
            intro hv2; apply v.2; ext i; fin_cases i <;> assumption
          by_cases hw0 : w.1 0 ≠ 0
          · exact Or.inr (Or.inr (Or.inl ⟨hv2, hw0⟩))
          · push Not at hw0
            have hw1 : w.1 1 ≠ 0 := by
              intro hw1; apply w.2; ext i; fin_cases i <;> assumption
            exact Or.inr (Or.inr (Or.inr ⟨hv2, hw1⟩))

lemma connectedSpace_X_C : ConnectedSpace X_C := by
  have hc0 : IsConnected chart0.source := by
    have : chart0.source = chart0.invFun '' univ := by
      ext q; constructor
      · intro hq; exact ⟨chart0 q, mem_univ _, chart0.left_inv hq⟩
      · rintro ⟨p, _, rfl⟩; exact chart0.map_target (mem_univ p)
    rw [this]; exact isConnected_univ.image _ chart0.continuousOn_invFun
  have hc1 : IsConnected chart1.source := by
    have : chart1.source = chart1.invFun '' univ := by
      ext q; constructor
      · intro hq; exact ⟨chart1 q, mem_univ _, chart1.left_inv hq⟩
      · rintro ⟨p, _, rfl⟩; exact chart1.map_target (mem_univ p)
    rw [this]; exact isConnected_univ.image _ chart1.continuousOn_invFun
  have hc2 : IsConnected chart2.source := by
    have : chart2.source = chart2.invFun '' univ := by
      ext q; constructor
      · intro hq; exact ⟨chart2 q, mem_univ _, chart2.left_inv hq⟩
      · rintro ⟨p, _, rfl⟩; exact chart2.map_target (mem_univ p)
    rw [this]; exact isConnected_univ.image _ chart2.continuousOn_invFun
  have hc3 : IsConnected chart3.source := by
    have : chart3.source = chart3.invFun '' univ := by
      ext q; constructor
      · intro hq; exact ⟨chart3 q, mem_univ _, chart3.left_inv hq⟩
      · rintro ⟨p, _, rfl⟩; exact chart3.map_target (mem_univ p)
    rw [this]; exact isConnected_univ.image _ chart3.continuousOn_invFun
  let q0 : X_C := chart0Inv (1, 1)
  have hq0_0 : q0 ∈ chart0.source := one_ne_zero
  have hq0_1 : q0 ∈ chart1.source := one_ne_zero
  have hq0_2 : q0 ∈ chart2.source := ⟨one_ne_zero, one_ne_zero⟩
  have hq0_3 : q0 ∈ chart3.source := ⟨one_ne_zero, one_ne_zero⟩
  have huniv : (univ : Set X_C) =
      ((chart0.source ∪ chart1.source) ∪ chart2.source) ∪ chart3.source := by
    ext q; simp only [mem_univ, mem_union, true_iff]
    rcases mem_charts_cover q with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have h01 := hc0.isPreconnected.union q0 hq0_0 hq0_1 hc1.isPreconnected
  have h012 := h01.union q0 (Or.inl hq0_0) hq0_2 hc2.isPreconnected
  have hpc : IsPreconnected (univ : Set X_C) := by
    rw [huniv]
    exact h012.union q0 (Or.inl (Or.inl hq0_0)) hq0_3 hc3.isPreconnected
  exact { toPreconnectedSpace := ⟨hpc⟩, toNonempty := ⟨e1Pt⟩ }

open Classical in
instance chartedSpace_X_C : ChartedSpace (ℂ × ℂ) X_C where
  atlas := {chart0, chart1, chart2, chart3}
  chartAt q :=
    if q ∈ chart0.source then chart0
    else if q ∈ chart1.source then chart1
    else if q ∈ chart2.source then chart2
    else chart3
  mem_chart_source q := by
    split_ifs with h0 h1 h2
    · exact h0
    · exact h1
    · exact h2
    · rcases mem_charts_cover q with h | h | h | h
      · exact (h0 h).elim
      · exact (h1 h).elim
      · exact (h2 h).elim
      · exact h
  chart_mem_atlas q := by
    split_ifs <;> simp

lemma trans_mem_groupoid_aux {e e' : OpenPartialHomeomorph X_C (ℂ × ℂ)}
    (h1 : ∀ p ∈ (e.symm.trans e').source, ContDiffAt ℂ ∞ (fun q => e' (e.symm q)) p)
    (h2 : ∀ p ∈ (e'.symm.trans e).source, ContDiffAt ℂ ∞ (fun q => e (e'.symm q)) p) :
    e.symm.trans e' ∈ contDiffGroupoid ∞ 𝓘(ℂ, ℂ × ℂ) := by
  refine ⟨?_, ?_⟩
  · exact fun p hp => (h1 p hp.1).contDiffWithinAt
  · exact fun p hp => (h2 p hp.1).contDiffWithinAt

lemma trans_0_1_cd : ∀ p ∈ (chart0.symm.trans chart1).source,
    ContDiffAt ℂ ∞ (fun q => chart1 (chart0.symm q)) p := by
  intro p hp
  have hp1 : p.1 ≠ 0 := by simpa [chart0, chart1, chart0Inv, mkCP, nzCoord] using hp.2
  have heq : (fun q => chart1 (chart0.symm q)) = fun q => (1 / q.1, q.2 / q.1) := by
    funext q; rfl
  rw [heq]
  exact (contDiffAt_const.div contDiffAt_fst hp1).prodMk (contDiffAt_snd.div contDiffAt_fst hp1)

lemma trans_1_0_cd : ∀ p ∈ (chart1.symm.trans chart0).source,
    ContDiffAt ℂ ∞ (fun q => chart0 (chart1.symm q)) p := by
  intro p hp
  have hp1 : p.1 ≠ 0 := by simpa [chart0, chart1, chart1Inv, mkCP, nzCoord] using hp.2
  have heq : (fun q => chart0 (chart1.symm q)) = fun q => (1 / q.1, q.2 / q.1) := by
    funext q; rfl
  rw [heq]
  exact (contDiffAt_const.div contDiffAt_fst hp1).prodMk (contDiffAt_snd.div contDiffAt_fst hp1)

lemma trans_0_2_cd : ∀ p ∈ (chart0.symm.trans chart2).source,
    ContDiffAt ℂ ∞ (fun q => chart2 (chart0.symm q)) p := by
  intro p hp
  have hp2 : p.2 ≠ 0 := by
    have := hp.2; simpa [chart0, chart2, chart0Inv, mkCP, nzCoord] using this
  have heq : (fun q => chart2 (chart0.symm q)) = fun q => (1 / q.2, q.1 / 1) := by
    funext q; rfl
  rw [heq]
  exact (contDiffAt_const.div contDiffAt_snd hp2).prodMk
    (contDiffAt_fst.div contDiffAt_const one_ne_zero)

lemma trans_2_0_cd : ∀ p ∈ (chart2.symm.trans chart0).source,
    ContDiffAt ℂ ∞ (fun q => chart0 (chart2.symm q)) p := by
  intro p hp
  have hp1 : p.1 ≠ 0 := by simpa [chart0, chart2, chart2Inv, mkCP, nzCoord] using hp.2
  have heq : (fun q => chart0 (chart2.symm q)) = fun q => (q.1 * q.2 / q.1, 1 / q.1) := by
    funext q; rfl
  rw [heq]
  exact ((contDiffAt_fst.mul contDiffAt_snd).div contDiffAt_fst hp1).prodMk
    (contDiffAt_const.div contDiffAt_fst hp1)

lemma trans_0_3_cd : ∀ p ∈ (chart0.symm.trans chart3).source,
    ContDiffAt ℂ ∞ (fun q => chart3 (chart0.symm q)) p := by
  intro p hp
  have hp12 : p.2 ≠ 0 ∧ p.1 ≠ 0 := by
    simpa [chart0, chart3, chart0Inv, mkCP, nzCoord] using hp.2
  have heq : (fun q => chart3 (chart0.symm q)) = fun q => (q.1 / q.2, 1 / q.1) := by
    funext q; rfl
  rw [heq]
  exact (contDiffAt_fst.div contDiffAt_snd hp12.1).prodMk
    (contDiffAt_const.div contDiffAt_fst hp12.2)

lemma trans_3_0_cd : ∀ p ∈ (chart3.symm.trans chart0).source,
    ContDiffAt ℂ ∞ (fun q => chart0 (chart3.symm q)) p := by
  intro p hp
  have hp12 : p.1 * p.2 ≠ 0 := by simpa [chart0, chart3, chart3Inv, mkCP, nzCoord] using hp.2
  have heq : (fun q => chart0 (chart3.symm q)) =
      fun q => (q.1 / (q.1 * q.2), 1 / (q.1 * q.2)) := by
    funext q; rfl
  rw [heq]
  exact (contDiffAt_fst.div (contDiffAt_fst.mul contDiffAt_snd) hp12).prodMk
    (contDiffAt_const.div (contDiffAt_fst.mul contDiffAt_snd) hp12)

lemma trans_1_2_cd : ∀ p ∈ (chart1.symm.trans chart2).source,
    ContDiffAt ℂ ∞ (fun q => chart2 (chart1.symm q)) p := by
  intro p hp
  have hp12 : p.2 ≠ 0 ∧ p.1 ≠ 0 := by
    simpa [chart1, chart2, chart1Inv, mkCP, nzCoord] using hp.2
  have heq : (fun q => chart2 (chart1.symm q)) = fun q => (q.1 / q.2, 1 / q.1) := by
    funext q; rfl
  rw [heq]
  exact (contDiffAt_fst.div contDiffAt_snd hp12.1).prodMk
    (contDiffAt_const.div contDiffAt_fst hp12.2)

lemma trans_2_1_cd : ∀ p ∈ (chart2.symm.trans chart1).source,
    ContDiffAt ℂ ∞ (fun q => chart1 (chart2.symm q)) p := by
  intro p hp
  have hp12 : p.1 * p.2 ≠ 0 := by simpa [chart1, chart2, chart2Inv, mkCP, nzCoord] using hp.2
  have heq : (fun q => chart1 (chart2.symm q)) =
      fun q => (q.1 / (q.1 * q.2), 1 / (q.1 * q.2)) := by
    funext q; rfl
  rw [heq]
  exact (contDiffAt_fst.div (contDiffAt_fst.mul contDiffAt_snd) hp12).prodMk
    (contDiffAt_const.div (contDiffAt_fst.mul contDiffAt_snd) hp12)

lemma trans_1_3_cd : ∀ p ∈ (chart1.symm.trans chart3).source,
    ContDiffAt ℂ ∞ (fun q => chart3 (chart1.symm q)) p := by
  intro p hp
  have hp2 : p.2 ≠ 0 := by
    have := hp.2; simpa [chart1, chart3, chart1Inv, mkCP, nzCoord] using this
  have heq : (fun q => chart3 (chart1.symm q)) = fun q => (1 / q.2, q.1 / 1) := by
    funext q; rfl
  rw [heq]
  exact (contDiffAt_const.div contDiffAt_snd hp2).prodMk
    (contDiffAt_fst.div contDiffAt_const one_ne_zero)

lemma trans_3_1_cd : ∀ p ∈ (chart3.symm.trans chart1).source,
    ContDiffAt ℂ ∞ (fun q => chart1 (chart3.symm q)) p := by
  intro p hp
  have hp1 : p.1 ≠ 0 := by simpa [chart1, chart3, chart3Inv, mkCP, nzCoord] using hp.2
  have heq : (fun q => chart1 (chart3.symm q)) = fun q => (q.1 * q.2 / q.1, 1 / q.1) := by
    funext q; rfl
  rw [heq]
  exact ((contDiffAt_fst.mul contDiffAt_snd).div contDiffAt_fst hp1).prodMk
    (contDiffAt_const.div contDiffAt_fst hp1)

lemma trans_2_3_cd : ∀ p ∈ (chart2.symm.trans chart3).source,
    ContDiffAt ℂ ∞ (fun q => chart3 (chart2.symm q)) p := by
  intro p hp
  have hp2 : p.2 ≠ 0 := by
    have := hp.2; simpa [chart2, chart3, chart2Inv, mkCP, nzCoord] using this
  have heq : (fun q => chart3 (chart2.symm q)) = fun q => (q.1 * q.2 / 1, 1 / q.2) := by
    funext q; rfl
  rw [heq]
  exact ((contDiffAt_fst.mul contDiffAt_snd).div contDiffAt_const one_ne_zero).prodMk
    (contDiffAt_const.div contDiffAt_snd hp2)

lemma trans_3_2_cd : ∀ p ∈ (chart3.symm.trans chart2).source,
    ContDiffAt ℂ ∞ (fun q => chart2 (chart3.symm q)) p := by
  intro p hp
  have hp2 : p.2 ≠ 0 := by
    have := hp.2; simpa [chart2, chart3, chart3Inv, mkCP, nzCoord] using this
  have heq : (fun q => chart2 (chart3.symm q)) = fun q => (q.1 * q.2 / 1, 1 / q.2) := by
    funext q; rfl
  rw [heq]
  exact ((contDiffAt_fst.mul contDiffAt_snd).div contDiffAt_const one_ne_zero).prodMk
    (contDiffAt_const.div contDiffAt_snd hp2)

lemma trans_self_mem_groupoid (e : OpenPartialHomeomorph X_C (ℂ × ℂ)) (ht : e.target = univ) :
    e.symm.trans e ∈ contDiffGroupoid ∞ 𝓘(ℂ, ℂ × ℂ) := by
  have heq : (fun q => e (e.symm q)) = id :=
    funext fun q => e.right_inv (by rw [ht]; exact mem_univ q)
  exact trans_mem_groupoid_aux (by rw [heq]; exact fun p _ => contDiffAt_id)
    (by rw [heq]; exact fun p _ => contDiffAt_id)

instance hasGroupoid_X_C : HasGroupoid X_C (contDiffGroupoid ∞ 𝓘(ℂ, ℂ × ℂ)) := by
  refine ⟨fun {e e'} he he' => ?_⟩
  change e ∈ ({chart0, chart1, chart2, chart3} : Set _) at he
  change e' ∈ ({chart0, chart1, chart2, chart3} : Set _) at he'
  rcases he with rfl | rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl | rfl
  · exact trans_self_mem_groupoid chart0 rfl
  · exact trans_mem_groupoid_aux trans_0_1_cd trans_1_0_cd
  · exact trans_mem_groupoid_aux trans_0_2_cd trans_2_0_cd
  · exact trans_mem_groupoid_aux trans_0_3_cd trans_3_0_cd
  · exact trans_mem_groupoid_aux trans_1_0_cd trans_0_1_cd
  · exact trans_self_mem_groupoid chart1 rfl
  · exact trans_mem_groupoid_aux trans_1_2_cd trans_2_1_cd
  · exact trans_mem_groupoid_aux trans_1_3_cd trans_3_1_cd
  · exact trans_mem_groupoid_aux trans_2_0_cd trans_0_2_cd
  · exact trans_mem_groupoid_aux trans_2_1_cd trans_1_2_cd
  · exact trans_self_mem_groupoid chart2 rfl
  · exact trans_mem_groupoid_aux trans_2_3_cd trans_3_2_cd
  · exact trans_mem_groupoid_aux trans_3_0_cd trans_0_3_cd
  · exact trans_mem_groupoid_aux trans_3_1_cd trans_1_3_cd
  · exact trans_mem_groupoid_aux trans_3_2_cd trans_2_3_cd
  · exact trans_self_mem_groupoid chart3 rfl

instance isManifold_X_C : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X_C := ⟨⟩

/-! ### 5. Holomorphic actions on `CP2` and induced bimeromorphic actions on `X_C` -/

def actCP2Vec (g : (ℂ × ℂ)ˣ) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![g.1.1 * (v 0 + v 2) - v 2, g.1.2 * (v 1 + v 2) - v 2, v 2]

lemma actCP2Vec_ne_zero (g : (ℂ × ℂ)ˣ) {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    actCP2Vec g v ≠ 0 := by
  intro h
  have h2 : v 2 = 0 := by have := congr_fun h 2; simpa [actCP2Vec] using this
  have h0 : v 0 = 0 := by
    have := congr_fun h 0
    simp only [actCP2Vec, h2, add_zero, sub_zero, Matrix.cons_val_zero, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left (fst_ne_zero_of_unit g)
  have h1 : v 1 = 0 := by
    have := congr_fun h 1
    simp only [actCP2Vec, h2, add_zero, sub_zero, Matrix.cons_val_one, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left (snd_ne_zero_of_unit g)
  exact hv (funext fun i => by fin_cases i <;> assumption)

def actCP2 (g : (ℂ × ℂ)ˣ) : CP2 → CP2 :=
  Quotient.lift (fun v : NZ 3 => mkCP (actCP2Vec g v.1) (actCP2Vec_ne_zero g v.2))
    fun v w ⟨c, hc⟩ => by
      refine mkCP_eq_iff.mpr ⟨c, ?_⟩
      ext i; fin_cases i <;> simp [actCP2Vec, ← hc] <;> ring

lemma actCP2_one (p : CP2) : actCP2 1 p = p := by
  induction p using Quotient.inductionOn with
  | h v =>
    refine (Quotient.eq (r := projSetoid 3)).mpr ⟨1, ?_⟩
    ext i; fin_cases i <;> simp [actCP2Vec]

lemma actCP2_mul (g h : (ℂ × ℂ)ˣ) (p : CP2) :
    actCP2 (g * h) p = actCP2 g (actCP2 h p) := by
  induction p using Quotient.inductionOn with
  | h v =>
    refine (Quotient.eq (r := projSetoid 3)).mpr ⟨1, ?_⟩
    ext i; fin_cases i <;> simp [actCP2Vec] <;> ring

lemma continuous_actCP2 : Continuous (fun p : (ℂ × ℂ)ˣ × CP2 => actCP2 p.1 p.2) := by
  have hqm : IsOpenQuotientMap (Prod.map (id : (ℂ × ℂ)ˣ → (ℂ × ℂ)ˣ) (Quotient.mk (projSetoid 3))) :=
    IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_mk 3)
  refine (hqm.isQuotientMap.continuous_iff (g := fun p : (ℂ × ℂ)ˣ × CP2 => actCP2 p.1 p.2)).mpr ?_
  refine continuous_quot_mk.comp (Continuous.subtype_mk ?_ _)
  have hc0 : Continuous (fun p : (ℂ × ℂ)ˣ × NZ 3 => p.2.1 0) :=
    (continuous_apply (0 : Fin 3)).comp (continuous_subtype_val.comp continuous_snd)
  have hc1 : Continuous (fun p : (ℂ × ℂ)ˣ × NZ 3 => p.2.1 1) :=
    (continuous_apply (1 : Fin 3)).comp (continuous_subtype_val.comp continuous_snd)
  have hc2 : Continuous (fun p : (ℂ × ℂ)ˣ × NZ 3 => p.2.1 2) :=
    (continuous_apply (2 : Fin 3)).comp (continuous_subtype_val.comp continuous_snd)
  refine continuous_pi fun i => ?_
  fin_cases i
  · change Continuous (fun p : (ℂ × ℂ)ˣ × NZ 3 => p.1.1.1 * (p.2.1 0 + p.2.1 2) - p.2.1 2)
    exact ((continuous_fst.comp (Units.continuous_val.comp continuous_fst)).mul
      (hc0.add hc2)).sub hc2
  · change Continuous (fun p : (ℂ × ℂ)ˣ × NZ 3 => p.1.1.2 * (p.2.1 1 + p.2.1 2) - p.2.1 2)
    exact ((continuous_snd.comp (Units.continuous_val.comp continuous_fst)).mul
      (hc1.add hc2)).sub hc2
  · exact hc2

open Classical in
def liftCP2 (p : CP2) : X_C :=
  if nzCoord 0 p then chart0Inv (ratioCoord 1 0 p, ratioCoord 2 0 p)
  else if nzCoord 1 p then chart1Inv (ratioCoord 0 1 p, ratioCoord 2 1 p)
  else e1Pt

lemma piC_liftCP2 {p : CP2} (hp : p ≠ p0) : piC (liftCP2 p) = p := by
  induction p using Quotient.inductionOn with
  | h v =>
    unfold liftCP2
    split_ifs with h0 h1
    · change v.1 0 ≠ 0 at h0
      exact (Quotient.eq (r := projSetoid 3)).mpr ⟨Units.mk0 (v.1 0) h0, by
        ext i; fin_cases i <;> simp [ratioCoord, mul_div_cancel₀ _ h0]⟩
    · change v.1 1 ≠ 0 at h1
      exact (Quotient.eq (r := projSetoid 3)).mpr ⟨Units.mk0 (v.1 1) h1, by
        ext i; fin_cases i <;> simp [ratioCoord, mul_div_cancel₀ _ h1]⟩
    · exfalso
      have hv0 : v.1 0 = 0 := by simpa [nzCoord] using h0
      have hv1 : v.1 1 = 0 := by simpa [nzCoord] using h1
      have hv2 : v.1 2 ≠ 0 := by
        intro hv2; apply v.2; ext i; fin_cases i <;> assumption
      apply hp
      exact (Quotient.eq (r := projSetoid 3)).mpr ⟨Units.mk0 (v.1 2)⁻¹ (inv_ne_zero hv2), by
        ext i; fin_cases i <;> simp [hv0, hv1, inv_mul_cancel₀ hv2]⟩

lemma liftCP2_piC {q : X_C} (hq : piC q ≠ p0) : liftCP2 (piC q) = q :=
  piC_injective_away (by rwa [piC_liftCP2 hq]) (piC_liftCP2 hq)

def actXC2 (p : (ℂ × ℂ)ˣ × X_C) : X_C := liftCP2 (actCP2 p.1 (piC p.2))

def domXC2 : Set ((ℂ × ℂ)ˣ × X_C) :=
  {p | piC p.2 ≠ p0 ∧ actCP2 p.1 (piC p.2) ≠ p0}

lemma isOpen_domXC2 : IsOpen domXC2 :=
  (isOpen_ne_fun (continuous_piC.comp continuous_snd) continuous_const).inter
    (isOpen_ne_fun
      (continuous_actCP2.comp (continuous_fst.prodMk (continuous_piC.comp continuous_snd)))
      continuous_const)

lemma dense_chart0_inter_chart1_away :
    Dense ({q : X_C | piC q ≠ p0} : Set X_C) := by
  rw [dense_iff_closure_eq, eq_univ_iff_forall]
  intro q
  by_cases hq : piC q ≠ p0
  · exact subset_closure hq
  · push Not at hq
    -- q lies in chart2.source ∪ chart3.source
    rcases mem_charts_cover q with h0 | h1 | h2 | h3
    · exfalso; change nzCoord 0 (piC q) at h0; rw [hq] at h0; simp [p0, mkCP, nzCoord] at h0
    · exfalso; change nzCoord 1 (piC q) at h1; rw [hq] at h1; simp [p0, mkCP, nzCoord] at h1
    · rw [mem_closure_iff_nhds]
      intro U hU
      have hq' : chart2Inv (chart2 q) = q := chart2.left_inv h2
      have hcont : Continuous (fun s : ℂ => chart2Inv (s, (chart2 q).2)) :=
        (chart2.continuousOn_invFun.comp_continuous (continuous_id.prodMk continuous_const)
          fun _ => mem_univ _)
      have h0 : chart2Inv (0, (chart2 q).2) = q := by
        have hfst : (chart2 q).1 = 0 := by
          change ratioCoord 0 2 (piC q) = 0
          rw [hq]; simp [p0, mkCP, ratioCoord]
        rw [← hfst]; exact hq'
      have hpre : (fun s : ℂ => chart2Inv (s, (chart2 q).2)) ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
        hcont.continuousAt.preimage_mem_nhds (by rwa [h0])
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
      refine ⟨chart2Inv ((ε / 2 : ℝ), (chart2 q).2), ?_, ?_⟩
      · apply hball
        change dist ((ε / 2 : ℝ) : ℂ) 0 < ε
        rw [Complex.dist_eq, sub_zero, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt (half_pos hε))]
        exact half_lt_self hε
      · intro hp
        have hnz : nzCoord 0 (piC (chart2Inv ((ε / 2 : ℝ), (chart2 q).2))) := by
          change ((ε / 2 : ℝ) : ℂ) ≠ 0
          exact Complex.ofReal_ne_zero.mpr (ne_of_gt (half_pos hε))
        rw [hp] at hnz
        simp [p0, mkCP, nzCoord] at hnz
    · rw [mem_closure_iff_nhds]
      intro U hU
      have hq' : chart3Inv (chart3 q) = q := chart3.left_inv h3
      have hcont : Continuous (fun s : ℂ => chart3Inv (s, (chart3 q).2)) :=
        (chart3.continuousOn_invFun.comp_continuous (continuous_id.prodMk continuous_const)
          fun _ => mem_univ _)
      have h0 : chart3Inv (0, (chart3 q).2) = q := by
        have hfst : (chart3 q).1 = 0 := by
          change ratioCoord 1 2 (piC q) = 0
          rw [hq]; simp [p0, mkCP, ratioCoord]
        rw [← hfst]; exact hq'
      have hpre : (fun s : ℂ => chart3Inv (s, (chart3 q).2)) ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
        hcont.continuousAt.preimage_mem_nhds (by rwa [h0])
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
      refine ⟨chart3Inv ((ε / 2 : ℝ), (chart3 q).2), ?_, ?_⟩
      · apply hball
        change dist ((ε / 2 : ℝ) : ℂ) 0 < ε
        rw [Complex.dist_eq, sub_zero, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt (half_pos hε))]
        exact half_lt_self hε
      · intro hp
        have hnz : nzCoord 1 (piC (chart3Inv ((ε / 2 : ℝ), (chart3 q).2))) := by
          change ((ε / 2 : ℝ) : ℂ) ≠ 0
          exact Complex.ofReal_ne_zero.mpr (ne_of_gt (half_pos hε))
        rw [hp] at hnz
        simp [p0, mkCP, nzCoord] at hnz

lemma dense_compl_singleton_X_C (q₀ : X_C) : Dense ({q₀}ᶜ : Set X_C) := by
  rw [dense_iff_closure_eq, eq_univ_iff_forall]
  intro q
  by_cases h : q ≠ q₀
  · exact subset_closure h
  · push Not at h
    rcases h with rfl
    rw [mem_closure_iff_nhds]
    intro U hU
    let e := chartAt (ℂ × ℂ) q
    have hq : q ∈ e.source := mem_chart_source _ q
    have hcont : Continuous (fun s : ℂ => e.symm ((e q).1 + s, (e q).2)) := by
      have hopen : e.target = univ := by
        have hm : e ∈ ({chart0, chart1, chart2, chart3} : Set _) := chart_mem_atlas _ q
        rcases hm with h | h | h | h <;> rw [h] <;> rfl
      refine e.continuousOn_invFun.comp_continuous
        ((continuous_const.add continuous_id).prodMk continuous_const) fun _ => ?_
      rw [hopen]; exact mem_univ _
    have h0 : e.symm ((e q).1 + 0, (e q).2) = q := by
      simp [e.left_inv hq]
    have hpre : (fun s : ℂ => e.symm ((e q).1 + s, (e q).2)) ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
      hcont.continuousAt.preimage_mem_nhds (by rwa [h0])
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
    refine ⟨e.symm ((e q).1 + ((ε / 2 : ℝ) : ℂ), (e q).2), ?_, ?_⟩
    · apply hball
      change dist ((ε / 2 : ℝ) : ℂ) 0 < ε
      rw [Complex.dist_eq, sub_zero, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt (half_pos hε))]
      exact half_lt_self hε
    · intro heq
      have hopen : e.target = univ := by
        have hm : e ∈ ({chart0, chart1, chart2, chart3} : Set _) := chart_mem_atlas _ q
        rcases hm with h | h | h | h <;> rw [h] <;> rfl
      have h1 := congr_arg e heq
      rw [e.right_inv (by rw [hopen]; exact mem_univ _)] at h1
      have h2 := congr_arg Prod.fst h1
      simp only [add_eq_left] at h2
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (half_pos hε)) h2

lemma dense_piC_ne (r : CP2) : Dense ({q : X_C | piC q ≠ r} : Set X_C) := by
  by_cases hr : r = p0
  · rcases hr with rfl; exact dense_chart0_inter_chart1_away
  · have heq : ({q : X_C | piC q ≠ r} : Set X_C) = {liftCP2 r}ᶜ := by
      ext q
      simp only [mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
      constructor
      · intro h hq; rcases hq with rfl; exact h (piC_liftCP2 hr)
      · intro h hq; apply h
        have hqp0 : piC q ≠ p0 := by rw [hq]; exact hr
        exact piC_injective_away hqp0 (hq.trans (piC_liftCP2 hr).symm)
    rw [heq]
    exact dense_compl_singleton_X_C (liftCP2 r)

lemma dense_act_ne_p0_fiber (g : (ℂ × ℂ)ˣ) :
    Dense ({q : X_C | actCP2 g (piC q) ≠ p0} : Set X_C) := by
  have heq : ({q : X_C | actCP2 g (piC q) ≠ p0} : Set X_C) =
      {q : X_C | piC q ≠ actCP2 g⁻¹ p0} := by
    ext q
    simp only [mem_ofPred_eq, ne_eq, not_iff_not]
    constructor
    · intro h; rw [← h, ← actCP2_mul, inv_mul_cancel, actCP2_one]
    · intro h; rw [h, ← actCP2_mul, mul_inv_cancel, actCP2_one]
  rw [heq]
  exact dense_piC_ne (actCP2 g⁻¹ p0)

lemma dense_of_fiber_dense {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {S : Set (A × B)} (h : ∀ a : A, Dense {b : B | (a, b) ∈ S}) : Dense S := by
  rw [dense_iff_inter_open]
  intro U hU ⟨⟨a, b⟩, hab⟩
  have hUb : IsOpen {b' : B | (a, b') ∈ U} :=
    hU.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨b', hb'U, hb'S⟩ := (dense_iff_inter_open.mp (h a)) _ hUb ⟨b, hab⟩
  exact ⟨(a, b'), hb'U, hb'S⟩

lemma dense_inter_open {A : Type*} [TopologicalSpace A] {s t : Set A}
    (hs : IsOpen s) (hds : Dense s) (hdt : Dense t) : Dense (s ∩ t) := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨x, hxU, hxs⟩ := (dense_iff_inter_open.mp hds) U hU hUne
  obtain ⟨y, ⟨hyU, hys⟩, hyt⟩ := (dense_iff_inter_open.mp hdt) (U ∩ s) (hU.inter hs) ⟨x, hxU, hxs⟩
  exact ⟨y, hyU, hys, hyt⟩

lemma continuous_actCP2_piC {A : Type*} [TopologicalSpace A]
    {f : A → (ℂ × ℂ)ˣ} {g : A → X_C} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => actCP2 (f a) (piC (g a))) :=
  continuous_actCP2.comp (hf.prodMk (continuous_piC.comp hg))

open Classical in
lemma chartAt_q0 : chartAt (ℂ × ℂ) (chart0Inv (0, 0)) = chart0 := by
  have h0 : chart0Inv (0, 0) ∈ chart0.source := one_ne_zero
  change (if chart0Inv (0, 0) ∈ chart0.source then chart0 else _) = chart0
  rw [if_pos h0]

open Classical in
lemma chartAt_q1 : chartAt (ℂ × ℂ) (chart1Inv (0, 0)) = chart1 := by
  have h0 : chart1Inv (0, 0) ∉ chart0.source := fun h => h rfl
  have h1 : chart1Inv (0, 0) ∈ chart1.source := one_ne_zero
  change (if chart1Inv (0, 0) ∈ chart0.source then chart0
    else if chart1Inv (0, 0) ∈ chart1.source then chart1 else _) = chart1
  rw [if_neg h0, if_pos h1]

lemma continuous_chart0Inv : Continuous chart0Inv :=
  continuousOn_univ.mp chart0.continuousOn_invFun

lemma continuous_chart1Inv : Continuous chart1Inv :=
  continuousOn_univ.mp chart1.continuousOn_invFun

lemma mem_chart0_or_chart1_of_piC_ne_p0 {q : X_C} (hq : piC q ≠ p0) :
    q ∈ chart0.source ∨ q ∈ chart1.source := by
  by_contra h
  push Not at h
  rcases q with ⟨⟨p₁, r₁⟩, _⟩
  induction p₁ using Quotient.inductionOn with
  | h v =>
    have h0' : ¬ (v.1 0 ≠ 0) := h.1
    have h1' : ¬ (v.1 1 ≠ 0) := h.2
    push Not at h0' h1'
    have hv2 : v.1 2 ≠ 0 := by intro hv2; apply v.2; ext i; fin_cases i <;> assumption
    apply hq
    exact (Quotient.eq (r := projSetoid 3)).mpr ⟨Units.mk0 (v.1 2)⁻¹ (inv_ne_zero hv2), by
      ext i; fin_cases i
      · simp [h0']
      · simp [h1']
      · simp [inv_mul_cancel₀ hv2]⟩

lemma contMDiffOn_actXC2 :
    ContMDiffOn (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ × ℂ)) 𝓘(ℂ, ℂ × ℂ) ∞ actXC2 domXC2 := by
  intro ⟨g₀, q₀⟩ hmem
  rcases hmem with ⟨hq₀, hact₀⟩
  have hin : q₀ ∈ chart0.source ∨ q₀ ∈ chart1.source := mem_chart0_or_chart1_of_piC_ne_p0 hq₀
  have hpi₀ : piC (actXC2 (g₀, q₀)) = actCP2 g₀ (piC q₀) := piC_liftCP2 hact₀
  have hout : actXC2 (g₀, q₀) ∈ chart0.source ∨ actXC2 (g₀, q₀) ∈ chart1.source :=
    mem_chart0_or_chart1_of_piC_ne_p0 (by rwa [hpi₀])
  suffices ContMDiffAt (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ × ℂ)) 𝓘(ℂ, ℂ × ℂ) ∞ actXC2 (g₀, q₀) from
    this.contMDiffWithinAt
  have hcont_at : ContinuousAt actXC2 (g₀, q₀) := by
    have hact_cont : Continuous (fun p : (ℂ × ℂ)ˣ × X_C => actCP2 p.1 (piC p.2)) :=
      continuous_actCP2_piC continuous_fst continuous_snd
    rcases hout with h0 | h1
    · have hopen : IsOpen {p : (ℂ × ℂ)ˣ × X_C | nzCoord 0 (actCP2 p.1 (piC p.2))} :=
        (isOpen_nzCoord 0).preimage hact_cont
      have hmem0 : nzCoord 0 (actCP2 g₀ (piC q₀)) := by
        rw [← hpi₀]; exact h0
      have hev : actXC2 =ᶠ[𝓝 (g₀, q₀)]
          fun p => chart0Inv (ratioCoord 1 0 (actCP2 p.1 (piC p.2)),
            ratioCoord 2 0 (actCP2 p.1 (piC p.2))) := by
        filter_upwards [hopen.mem_nhds hmem0] with p hp
        simp [actXC2, liftCP2, hp]
      rw [continuousAt_congr hev]
      have hc1 : ContinuousAt
          (fun p : (ℂ × ℂ)ˣ × X_C => ratioCoord 1 0 (actCP2 p.1 (piC p.2))) (g₀, q₀) :=
        ContinuousAt.comp (g := ratioCoord 1 0)
          (f := fun p : (ℂ × ℂ)ˣ × X_C => actCP2 p.1 (piC p.2))
          ((continuousOn_ratioCoord 1 0).continuousAt ((isOpen_nzCoord 0).mem_nhds hmem0))
          hact_cont.continuousAt
      have hc2 : ContinuousAt
          (fun p : (ℂ × ℂ)ˣ × X_C => ratioCoord 2 0 (actCP2 p.1 (piC p.2))) (g₀, q₀) :=
        ContinuousAt.comp (g := ratioCoord 2 0)
          (f := fun p : (ℂ × ℂ)ˣ × X_C => actCP2 p.1 (piC p.2))
          ((continuousOn_ratioCoord 2 0).continuousAt ((isOpen_nzCoord 0).mem_nhds hmem0))
          hact_cont.continuousAt
      exact continuous_chart0Inv.continuousAt.comp (hc1.prodMk hc2)
    · have hopen : IsOpen {p : (ℂ × ℂ)ˣ × X_C | nzCoord 1 (actCP2 p.1 (piC p.2))} :=
        (isOpen_nzCoord 1).preimage hact_cont
      have hmem1 : nzCoord 1 (actCP2 g₀ (piC q₀)) := by
        rw [← hpi₀]; exact h1
      have hev : actXC2 =ᶠ[𝓝 (g₀, q₀)]
          fun p => chart1Inv (ratioCoord 0 1 (actCP2 p.1 (piC p.2)),
            ratioCoord 2 1 (actCP2 p.1 (piC p.2))) := by
        filter_upwards [hopen.mem_nhds hmem1] with p hp
        have hpi : piC (actXC2 p) = actCP2 p.1 (piC p.2) := by
          apply piC_liftCP2
          intro h0; rw [h0] at hp; simp [p0, mkCP, nzCoord] at hp
        have hsrc : actXC2 p ∈ chart1.source := by
          change nzCoord 1 (piC (actXC2 p)); rw [hpi]; exact hp
        have hleft : chart1Inv (chart1 (actXC2 p)) = actXC2 p := chart1.left_inv hsrc
        have hch : chart1 (actXC2 p) = (ratioCoord 0 1 (actCP2 p.1 (piC p.2)),
            ratioCoord 2 1 (actCP2 p.1 (piC p.2))) := by
          change (ratioCoord 0 1 (piC (actXC2 p)), ratioCoord 2 1 (piC (actXC2 p))) = _
          rw [hpi]
        rw [← hch, hleft]
      rw [continuousAt_congr hev]
      have hc1 : ContinuousAt
          (fun p : (ℂ × ℂ)ˣ × X_C => ratioCoord 0 1 (actCP2 p.1 (piC p.2))) (g₀, q₀) :=
        ContinuousAt.comp (g := ratioCoord 0 1)
          (f := fun p : (ℂ × ℂ)ˣ × X_C => actCP2 p.1 (piC p.2))
          ((continuousOn_ratioCoord 0 1).continuousAt ((isOpen_nzCoord 1).mem_nhds hmem1))
          hact_cont.continuousAt
      have hc2 : ContinuousAt
          (fun p : (ℂ × ℂ)ˣ × X_C => ratioCoord 2 1 (actCP2 p.1 (piC p.2))) (g₀, q₀) :=
        ContinuousAt.comp (g := ratioCoord 2 1)
          (f := fun p : (ℂ × ℂ)ˣ × X_C => actCP2 p.1 (piC p.2))
          ((continuousOn_ratioCoord 2 1).continuousAt ((isOpen_nzCoord 1).mem_nhds hmem1))
          hact_cont.continuousAt
      exact continuous_chart1Inv.continuousAt.comp (hc1.prodMk hc2)
  rcases hin with hin0 | hin1 <;> rcases hout with hout0 | hout1
  · rw [contMDiffAt_iff_of_mem_source
      (x := (g₀, chart0Inv (0, 0))) (y := chart0Inv (0, 0))
      (by simp [chartAt_q0, hin0])
      (by simp [chartAt_q0, hout0])]
    refine ⟨hcont_at, ?_⟩
    have hden : g₀.1.1 * (1 + (chart0 q₀).2) - (chart0 q₀).2 ≠ 0 := by
      have hq' : chart0Inv (chart0 q₀) = q₀ := chart0.left_inv hin0
      have hnz : nzCoord 0 (actCP2 g₀ (piC (chart0Inv (chart0 q₀)))) := by
        rw [hq', ← hpi₀]; exact hout0
      exact hnz
    let F : (ℂ × ℂ) × (ℂ × ℂ) → ℂ × ℂ := fun p =>
      ((p.1.2 * (p.2.1 + p.2.2) - p.2.2) / (p.1.1 * (1 + p.2.2) - p.2.2),
        p.2.2 / (p.1.1 * (1 + p.2.2) - p.2.2))
    have hF : ContDiffAt ℂ ∞ F (g₀.1, chart0 q₀) := by
      dsimp only [F]; fun_prop (disch := exact hden)
    have hev : (chart0 ∘ actXC2 ∘ ((chartAt (ℂ × ℂ) g₀).prod chart0).symm) =ᶠ[𝓝 (g₀.1, chart0 q₀)]
        F := by
      have hopen1 : IsOpen {p : (ℂ × ℂ) × (ℂ × ℂ) | p.1 ∈ (chartAt (ℂ × ℂ) g₀).target ∧
          p.1.1 * (1 + p.2.2) - p.2.2 ≠ 0} :=
        ((chartAt (ℂ × ℂ) g₀).open_target.preimage continuous_fst).inter
          (isOpen_ne_fun (((continuous_fst.comp continuous_fst).mul
            (continuous_const.add (continuous_snd.comp continuous_snd))).sub
            (continuous_snd.comp continuous_snd)) continuous_const)
      have hmem1 : (g₀.1, chart0 q₀) ∈ {p : (ℂ × ℂ) × (ℂ × ℂ) | p.1 ∈ (chartAt (ℂ × ℂ) g₀).target ∧
          p.1.1 * (1 + p.2.2) - p.2.2 ≠ 0} :=
        ⟨(chartAt (ℂ × ℂ) g₀).map_source (mem_chart_source _ g₀), hden⟩
      filter_upwards [hopen1.mem_nhds hmem1] with p hp
      have hgs : (((chartAt (ℂ × ℂ) g₀).symm p.1 : (ℂ × ℂ)ˣ) : ℂ × ℂ) = p.1 :=
        (chartAt (ℂ × ℂ) g₀).right_inv hp.1
      have hnz : nzCoord 0 (actCP2 ((chartAt (ℂ × ℂ) g₀).symm p.1) (piC (chart0Inv p.2))) := by
        change (((chartAt (ℂ × ℂ) g₀).symm p.1 : (ℂ × ℂ)ˣ) : ℂ × ℂ).1 * (1 + p.2.2) - p.2.2 ≠ 0
        rw [hgs]; exact hp.2
      have hpi : piC (actXC2 ((chartAt (ℂ × ℂ) g₀).symm p.1, chart0Inv p.2)) =
          actCP2 ((chartAt (ℂ × ℂ) g₀).symm p.1) (piC (chart0Inv p.2)) := by
        apply piC_liftCP2
        intro h0; rw [h0] at hnz; simp [p0, mkCP, nzCoord] at hnz
      change (ratioCoord 1 0 (piC (actXC2 ((chartAt (ℂ × ℂ) g₀).symm p.1, chart0Inv p.2))),
        ratioCoord 2 0 (piC (actXC2 ((chartAt (ℂ × ℂ) g₀).symm p.1, chart0Inv p.2)))) = F p
      rw [hpi]
      change (((((chartAt (ℂ × ℂ) g₀).symm p.1 : (ℂ × ℂ)ˣ) : ℂ × ℂ).2 * (p.2.1 + p.2.2) - p.2.2) /
          ((((chartAt (ℂ × ℂ) g₀).symm p.1 : (ℂ × ℂ)ˣ) : ℂ × ℂ).1 * (1 + p.2.2) - p.2.2),
        p.2.2 / ((((chartAt (ℂ × ℂ) g₀).symm p.1 : (ℂ × ℂ)ˣ) : ℂ × ℂ).1 * (1 + p.2.2) -
          p.2.2)) = F p
      rw [hgs]
    have hcd : ContDiffAt ℂ ∞ (extChartAt 𝓘(ℂ, ℂ × ℂ) (chart0Inv (0, 0)) ∘ actXC2 ∘
        (extChartAt (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ × ℂ)) (g₀, chart0Inv (0, 0))).symm)
        (extChartAt (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ × ℂ)) (g₀, chart0Inv (0, 0)) (g₀, q₀)) := by
      have hpt : extChartAt (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ × ℂ)) (g₀, chart0Inv (0, 0)) (g₀, q₀) =
          (g₀.1, chart0 q₀) := by
        simp [extChartAt, chartAt_q0]
      rw [hpt]
      have hfun : (extChartAt 𝓘(ℂ, ℂ × ℂ) (chart0Inv (0, 0)) ∘ actXC2 ∘
          (extChartAt (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ × ℂ)) (g₀, chart0Inv (0, 0))).symm) =
          (chart0 ∘ actXC2 ∘ ((chartAt (ℂ × ℂ) g₀).prod chart0).symm) := by
        funext p
        change (chartAt (ℂ × ℂ) (chart0Inv (0, 0)))
          (actXC2 ((chartAt (ℂ × ℂ) g₀).symm p.1, (chartAt (ℂ × ℂ) (chart0Inv (0, 0))).symm p.2)) =
          chart0 (actXC2 ((chartAt (ℂ × ℂ) g₀).symm p.1, chart0.symm p.2))
        rw [chartAt_q0]
      rw [hfun]
      exact hF.congr_of_eventuallyEq hev
    exact hcd.contDiffWithinAt
  · rw [contMDiffAt_iff_of_mem_source
      (x := (g₀, chart0Inv (0, 0))) (y := chart1Inv (0, 0))
      (by simp [chartAt_q0, hin0])
      (by simp [chartAt_q1, hout1])]
    refine ⟨hcont_at, ?_⟩
    have hden : g₀.1.2 * ((chart0 q₀).1 + (chart0 q₀).2) - (chart0 q₀).2 ≠ 0 := by
      have hq' : chart0Inv (chart0 q₀) = q₀ := chart0.left_inv hin0
      have hnz : nzCoord 1 (actCP2 g₀ (piC (chart0Inv (chart0 q₀)))) := by
        rw [hq', ← hpi₀]; exact hout1
      exact hnz
    let F : (ℂ × ℂ) × (ℂ × ℂ) → ℂ × ℂ := fun p =>
      ((p.1.1 * (1 + p.2.2) - p.2.2) / (p.1.2 * (p.2.1 + p.2.2) - p.2.2),
        p.2.2 / (p.1.2 * (p.2.1 + p.2.2) - p.2.2))
    have hF : ContDiffAt ℂ ∞ F (g₀.1, chart0 q₀) := by
      dsimp only [F]; fun_prop (disch := exact hden)
    have hev : (chart1 ∘ actXC2 ∘ ((chartAt (ℂ × ℂ) g₀).prod chart0).symm) =ᶠ[𝓝 (g₀.1, chart0 q₀)]
        F := by
      have hopen1 : IsOpen {p : (ℂ × ℂ) × (ℂ × ℂ) | p.1 ∈ (chartAt (ℂ × ℂ) g₀).target ∧
          p.1.2 * (p.2.1 + p.2.2) - p.2.2 ≠ 0} :=
        ((chartAt (ℂ × ℂ) g₀).open_target.preimage continuous_fst).inter
          (isOpen_ne_fun (((continuous_snd.comp continuous_fst).mul
            ((continuous_fst.comp continuous_snd).add (continuous_snd.comp continuous_snd))).sub
            (continuous_snd.comp continuous_snd)) continuous_const)
      have hmem1 : (g₀.1, chart0 q₀) ∈ {p : (ℂ × ℂ) × (ℂ × ℂ) | p.1 ∈ (chartAt (ℂ × ℂ) g₀).target ∧
          p.1.2 * (p.2.1 + p.2.2) - p.2.2 ≠ 0} :=
        ⟨(chartAt (ℂ × ℂ) g₀).map_source (mem_chart_source _ g₀), hden⟩
      filter_upwards [hopen1.mem_nhds hmem1] with p hp
      have hgs : (((chartAt (ℂ × ℂ) g₀).symm p.1 : (ℂ × ℂ)ˣ) : ℂ × ℂ) = p.1 :=
        (chartAt (ℂ × ℂ) g₀).right_inv hp.1
      have hnz : nzCoord 1 (actCP2 ((chartAt (ℂ × ℂ) g₀).symm p.1) (piC (chart0Inv p.2))) := by
        change (((chartAt (ℂ × ℂ) g₀).symm p.1 : (ℂ × ℂ)ˣ) : ℂ × ℂ).2 * (p.2.1 + p.2.2) - p.2.2 ≠ 0
        rw [hgs]; exact hp.2
      have hpi : piC (actXC2 ((chartAt (ℂ × ℂ) g₀).symm p.1, chart0Inv p.2)) =
          actCP2 ((chartAt (ℂ × ℂ) g₀).symm p.1) (piC (chart0Inv p.2)) := by
        apply piC_liftCP2
        intro h0; rw [h0] at hnz; simp [p0, mkCP, nzCoord] at hnz
      change (ratioCoord 0 1 (piC (actXC2 ((chartAt (ℂ × ℂ) g₀).symm p.1, chart0Inv p.2))),
        ratioCoord 2 1 (piC (actXC2 ((chartAt (ℂ × ℂ) g₀).symm p.1, chart0Inv p.2)))) = F p
      rw [hpi]
      change (((((chartAt (ℂ × ℂ) g₀).symm p.1 : (ℂ × ℂ)ˣ) : ℂ × ℂ).1 * (1 + p.2.2) - p.2.2) /
          ((((chartAt (ℂ × ℂ) g₀).symm p.1 : (ℂ × ℂ)ˣ) : ℂ × ℂ).2 * (p.2.1 + p.2.2) - p.2.2),
        p.2.2 / ((((chartAt (ℂ × ℂ) g₀).symm p.1 : (ℂ × ℂ)ˣ) : ℂ × ℂ).2 * (p.2.1 + p.2.2) -
          p.2.2)) = F p
      rw [hgs]
    have hcd : ContDiffAt ℂ ∞ (extChartAt 𝓘(ℂ, ℂ × ℂ) (chart1Inv (0, 0)) ∘ actXC2 ∘
        (extChartAt (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ × ℂ)) (g₀, chart0Inv (0, 0))).symm)
        (extChartAt (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ × ℂ)) (g₀, chart0Inv (0, 0)) (g₀, q₀)) := by
      have hpt : extChartAt (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ × ℂ)) (g₀, chart0Inv (0, 0)) (g₀, q₀) =
          (g₀.1, chart0 q₀) := by
        simp [extChartAt, chartAt_q0]
      rw [hpt]
      have hfun : (extChartAt 𝓘(ℂ, ℂ × ℂ) (chart1Inv (0, 0)) ∘ actXC2 ∘
          (extChartAt (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ × ℂ)) (g₀, chart0Inv (0, 0))).symm) =
          (chart1 ∘ actXC2 ∘ ((chartAt (ℂ × ℂ) g₀).prod chart0).symm) := by
        funext p
        change (chartAt (ℂ × ℂ) (chart1Inv (0, 0)))
          (actXC2 ((chartAt (ℂ × ℂ) g₀).symm p.1, (chartAt (ℂ × ℂ) (chart0Inv (0, 0))).symm p.2)) =
          chart1 (actXC2 ((chartAt (ℂ × ℂ) g₀).symm p.1, chart0.symm p.2))
        rw [chartAt_q0, chartAt_q1]
      rw [hfun]
      exact hF.congr_of_eventuallyEq hev
    exact hcd.contDiffWithinAt
  · rw [contMDiffAt_iff_of_mem_source
      (x := (g₀, chart1Inv (0, 0))) (y := chart0Inv (0, 0))
      (by simp [chartAt_q1, hin1])
      (by simp [chartAt_q0, hout0])]
    refine ⟨hcont_at, ?_⟩
    have hden : g₀.1.1 * ((chart1 q₀).1 + (chart1 q₀).2) - (chart1 q₀).2 ≠ 0 := by
      have hq' : chart1Inv (chart1 q₀) = q₀ := chart1.left_inv hin1
      have hnz : nzCoord 0 (actCP2 g₀ (piC (chart1Inv (chart1 q₀)))) := by
        rw [hq', ← hpi₀]; exact hout0
      exact hnz
    let F : (ℂ × ℂ) × (ℂ × ℂ) → ℂ × ℂ := fun p =>
      ((p.1.2 * (1 + p.2.2) - p.2.2) / (p.1.1 * (p.2.1 + p.2.2) - p.2.2),
        p.2.2 / (p.1.1 * (p.2.1 + p.2.2) - p.2.2))
    have hF : ContDiffAt ℂ ∞ F (g₀.1, chart1 q₀) := by
      dsimp only [F]; fun_prop (disch := exact hden)
    have hev : (chart0 ∘ actXC2 ∘ ((chartAt (ℂ × ℂ) g₀).prod chart1).symm) =ᶠ[𝓝 (g₀.1, chart1 q₀)]
        F := by
      have hopen1 : IsOpen {p : (ℂ × ℂ) × (ℂ × ℂ) | p.1 ∈ (chartAt (ℂ × ℂ) g₀).target ∧
          p.1.1 * (p.2.1 + p.2.2) - p.2.2 ≠ 0} :=
        ((chartAt (ℂ × ℂ) g₀).open_target.preimage continuous_fst).inter
          (isOpen_ne_fun (((continuous_fst.comp continuous_fst).mul
            ((continuous_fst.comp continuous_snd).add (continuous_snd.comp continuous_snd))).sub
            (continuous_snd.comp continuous_snd)) continuous_const)
      have hmem1 : (g₀.1, chart1 q₀) ∈ {p : (ℂ × ℂ) × (ℂ × ℂ) | p.1 ∈ (chartAt (ℂ × ℂ) g₀).target ∧
          p.1.1 * (p.2.1 + p.2.2) - p.2.2 ≠ 0} :=
        ⟨(chartAt (ℂ × ℂ) g₀).map_source (mem_chart_source _ g₀), hden⟩
      filter_upwards [hopen1.mem_nhds hmem1] with p hp
      have hgs : (((chartAt (ℂ × ℂ) g₀).symm p.1 : (ℂ × ℂ)ˣ) : ℂ × ℂ) = p.1 :=
        (chartAt (ℂ × ℂ) g₀).right_inv hp.1
      have hnz : nzCoord 0 (actCP2 ((chartAt (ℂ × ℂ) g₀).symm p.1) (piC (chart1Inv p.2))) := by
        change (((chartAt (ℂ × ℂ) g₀).symm p.1 : (ℂ × ℂ)ˣ) : ℂ × ℂ).1 * (p.2.1 + p.2.2) - p.2.2 ≠ 0
        rw [hgs]; exact hp.2
      have hpi : piC (actXC2 ((chartAt (ℂ × ℂ) g₀).symm p.1, chart1Inv p.2)) =
          actCP2 ((chartAt (ℂ × ℂ) g₀).symm p.1) (piC (chart1Inv p.2)) := by
        apply piC_liftCP2
        intro h0; rw [h0] at hnz; simp [p0, mkCP, nzCoord] at hnz
      change (ratioCoord 1 0 (piC (actXC2 ((chartAt (ℂ × ℂ) g₀).symm p.1, chart1Inv p.2))),
        ratioCoord 2 0 (piC (actXC2 ((chartAt (ℂ × ℂ) g₀).symm p.1, chart1Inv p.2)))) = F p
      rw [hpi]
      change (((((chartAt (ℂ × ℂ) g₀).symm p.1 : (ℂ × ℂ)ˣ) : ℂ × ℂ).2 * (1 + p.2.2) - p.2.2) /
          ((((chartAt (ℂ × ℂ) g₀).symm p.1 : (ℂ × ℂ)ˣ) : ℂ × ℂ).1 * (p.2.1 + p.2.2) - p.2.2),
        p.2.2 / ((((chartAt (ℂ × ℂ) g₀).symm p.1 : (ℂ × ℂ)ˣ) : ℂ × ℂ).1 * (p.2.1 + p.2.2) -
          p.2.2)) = F p
      rw [hgs]
    have hcd : ContDiffAt ℂ ∞ (extChartAt 𝓘(ℂ, ℂ × ℂ) (chart0Inv (0, 0)) ∘ actXC2 ∘
        (extChartAt (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ × ℂ)) (g₀, chart1Inv (0, 0))).symm)
        (extChartAt (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ × ℂ)) (g₀, chart1Inv (0, 0)) (g₀, q₀)) := by
      have hpt : extChartAt (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ × ℂ)) (g₀, chart1Inv (0, 0)) (g₀, q₀) =
          (g₀.1, chart1 q₀) := by
        simp [extChartAt, chartAt_q1]
      rw [hpt]
      have hfun : (extChartAt 𝓘(ℂ, ℂ × ℂ) (chart0Inv (0, 0)) ∘ actXC2 ∘
          (extChartAt (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ × ℂ)) (g₀, chart1Inv (0, 0))).symm) =
          (chart0 ∘ actXC2 ∘ ((chartAt (ℂ × ℂ) g₀).prod chart1).symm) := by
        funext p
        change (chartAt (ℂ × ℂ) (chart0Inv (0, 0)))
          (actXC2 ((chartAt (ℂ × ℂ) g₀).symm p.1, (chartAt (ℂ × ℂ) (chart1Inv (0, 0))).symm p.2)) =
          chart0 (actXC2 ((chartAt (ℂ × ℂ) g₀).symm p.1, chart1.symm p.2))
        rw [chartAt_q0, chartAt_q1]
      rw [hfun]
      exact hF.congr_of_eventuallyEq hev
    exact hcd.contDiffWithinAt
  · rw [contMDiffAt_iff_of_mem_source
      (x := (g₀, chart1Inv (0, 0))) (y := chart1Inv (0, 0))
      (by simp [chartAt_q1, hin1])
      (by simp [chartAt_q1, hout1])]
    refine ⟨hcont_at, ?_⟩
    have hden : g₀.1.2 * (1 + (chart1 q₀).2) - (chart1 q₀).2 ≠ 0 := by
      have hq' : chart1Inv (chart1 q₀) = q₀ := chart1.left_inv hin1
      have hnz : nzCoord 1 (actCP2 g₀ (piC (chart1Inv (chart1 q₀)))) := by
        rw [hq', ← hpi₀]; exact hout1
      exact hnz
    let F : (ℂ × ℂ) × (ℂ × ℂ) → ℂ × ℂ := fun p =>
      ((p.1.1 * (p.2.1 + p.2.2) - p.2.2) / (p.1.2 * (1 + p.2.2) - p.2.2),
        p.2.2 / (p.1.2 * (1 + p.2.2) - p.2.2))
    have hF : ContDiffAt ℂ ∞ F (g₀.1, chart1 q₀) := by
      dsimp only [F]; fun_prop (disch := exact hden)
    have hev : (chart1 ∘ actXC2 ∘ ((chartAt (ℂ × ℂ) g₀).prod chart1).symm) =ᶠ[𝓝 (g₀.1, chart1 q₀)]
        F := by
      have hopen1 : IsOpen {p : (ℂ × ℂ) × (ℂ × ℂ) | p.1 ∈ (chartAt (ℂ × ℂ) g₀).target ∧
          p.1.2 * (1 + p.2.2) - p.2.2 ≠ 0} :=
        ((chartAt (ℂ × ℂ) g₀).open_target.preimage continuous_fst).inter
          (isOpen_ne_fun (((continuous_snd.comp continuous_fst).mul
            (continuous_const.add (continuous_snd.comp continuous_snd))).sub
            (continuous_snd.comp continuous_snd)) continuous_const)
      have hmem1 : (g₀.1, chart1 q₀) ∈ {p : (ℂ × ℂ) × (ℂ × ℂ) | p.1 ∈ (chartAt (ℂ × ℂ) g₀).target ∧
          p.1.2 * (1 + p.2.2) - p.2.2 ≠ 0} :=
        ⟨(chartAt (ℂ × ℂ) g₀).map_source (mem_chart_source _ g₀), hden⟩
      filter_upwards [hopen1.mem_nhds hmem1] with p hp
      have hgs : (((chartAt (ℂ × ℂ) g₀).symm p.1 : (ℂ × ℂ)ˣ) : ℂ × ℂ) = p.1 :=
        (chartAt (ℂ × ℂ) g₀).right_inv hp.1
      have hnz : nzCoord 1 (actCP2 ((chartAt (ℂ × ℂ) g₀).symm p.1) (piC (chart1Inv p.2))) := by
        change (((chartAt (ℂ × ℂ) g₀).symm p.1 : (ℂ × ℂ)ˣ) : ℂ × ℂ).2 * (1 + p.2.2) - p.2.2 ≠ 0
        rw [hgs]; exact hp.2
      have hpi : piC (actXC2 ((chartAt (ℂ × ℂ) g₀).symm p.1, chart1Inv p.2)) =
          actCP2 ((chartAt (ℂ × ℂ) g₀).symm p.1) (piC (chart1Inv p.2)) := by
        apply piC_liftCP2
        intro h0; rw [h0] at hnz; simp [p0, mkCP, nzCoord] at hnz
      change (ratioCoord 0 1 (piC (actXC2 ((chartAt (ℂ × ℂ) g₀).symm p.1, chart1Inv p.2))),
        ratioCoord 2 1 (piC (actXC2 ((chartAt (ℂ × ℂ) g₀).symm p.1, chart1Inv p.2)))) = F p
      rw [hpi]
      change (((((chartAt (ℂ × ℂ) g₀).symm p.1 : (ℂ × ℂ)ˣ) : ℂ × ℂ).1 * (p.2.1 + p.2.2) - p.2.2) /
          ((((chartAt (ℂ × ℂ) g₀).symm p.1 : (ℂ × ℂ)ˣ) : ℂ × ℂ).2 * (1 + p.2.2) - p.2.2),
        p.2.2 / ((((chartAt (ℂ × ℂ) g₀).symm p.1 : (ℂ × ℂ)ˣ) : ℂ × ℂ).2 * (1 + p.2.2) -
          p.2.2)) = F p
      rw [hgs]
    have hcd : ContDiffAt ℂ ∞ (extChartAt 𝓘(ℂ, ℂ × ℂ) (chart1Inv (0, 0)) ∘ actXC2 ∘
        (extChartAt (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ × ℂ)) (g₀, chart1Inv (0, 0))).symm)
        (extChartAt (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ × ℂ)) (g₀, chart1Inv (0, 0)) (g₀, q₀)) := by
      have hpt : extChartAt (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ × ℂ)) (g₀, chart1Inv (0, 0)) (g₀, q₀) =
          (g₀.1, chart1 q₀) := by
        simp [extChartAt, chartAt_q1]
      rw [hpt]
      have hfun : (extChartAt 𝓘(ℂ, ℂ × ℂ) (chart1Inv (0, 0)) ∘ actXC2 ∘
          (extChartAt (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ × ℂ)) (g₀, chart1Inv (0, 0))).symm) =
          (chart1 ∘ actXC2 ∘ ((chartAt (ℂ × ℂ) g₀).prod chart1).symm) := by
        funext p
        change (chartAt (ℂ × ℂ) (chart1Inv (0, 0)))
          (actXC2 ((chartAt (ℂ × ℂ) g₀).symm p.1, (chartAt (ℂ × ℂ) (chart1Inv (0, 0))).symm p.2)) =
          chart1 (actXC2 ((chartAt (ℂ × ℂ) g₀).symm p.1, chart1.symm p.2))
        rw [chartAt_q1]
      rw [hfun]
      exact hF.congr_of_eventuallyEq hev
    exact hcd.contDiffWithinAt

def bimerAction2 :
    AnalyticBimeromorphicAction (E := ℂ × ℂ) (G := (ℂ × ℂ)ˣ) (FX := ℂ × ℂ) (X := X_C) where
  domain := domXC2
  isOpen_domain := isOpen_domXC2
  dense_domain := dense_of_fiber_dense fun g =>
    dense_inter_open (isOpen_ne_fun continuous_piC continuous_const)
      dense_chart0_inter_chart1_away (dense_act_ne_p0_fiber g)
  act := actXC2
  contMDiffOn_act := contMDiffOn_actXC2
  idDom := {q | piC q ≠ p0}
  isOpen_idDom := isOpen_ne_fun continuous_piC continuous_const
  dense_idDom := dense_chart0_inter_chart1_away
  idDom_subset q hq := ⟨hq, by rwa [actCP2_one]⟩
  one_act q hq := by simp [actXC2, actCP2_one, liftCP2_piC hq]
  assocDom := {p | piC p.2.2 ≠ p0 ∧ actCP2 p.2.1 (piC p.2.2) ≠ p0 ∧
    actCP2 (p.1 * p.2.1) (piC p.2.2) ≠ p0}
  isOpen_assocDom :=
    (isOpen_ne_fun (continuous_piC.comp (continuous_snd.comp continuous_snd))
      continuous_const).inter
      ((isOpen_ne_fun (continuous_actCP2_piC (continuous_fst.comp continuous_snd)
        (continuous_snd.comp continuous_snd)) continuous_const).inter
      (isOpen_ne_fun (continuous_actCP2_piC
        (continuous_fst.mul (continuous_fst.comp continuous_snd))
        (continuous_snd.comp continuous_snd)) continuous_const))
  dense_assocDom := by
    refine dense_of_fiber_dense fun g₁ => dense_of_fiber_dense fun g₂ => ?_
    have h23 := dense_inter_open
      (isOpen_ne_fun (continuous_actCP2_piC continuous_const continuous_id) continuous_const)
      (dense_act_ne_p0_fiber g₂) (dense_act_ne_p0_fiber (g₁ * g₂))
    exact dense_inter_open (isOpen_ne_fun continuous_piC continuous_const)
      dense_chart0_inter_chart1_away h23
  assoc_mem_lhs _ hp := ⟨hp.1, hp.2.2⟩
  assoc_mem_mid _ hp := ⟨hp.1, hp.2.1⟩
  assoc_mem_rhs p hp := ⟨by simpa [actXC2, piC_liftCP2 hp.2.1] using hp.2.1,
    by simpa [actXC2, piC_liftCP2 hp.2.1, ← actCP2_mul] using hp.2.2⟩
  mul_act p hp := by
    simp [actXC2, piC_liftCP2 hp.2.1, actCP2_mul]
  invDomain := {p | piC p.2 ≠ p0 ∧ actCP2 p.1⁻¹ (piC p.2) ≠ p0}
  isOpen_invDomain :=
    (isOpen_ne_fun (continuous_piC.comp continuous_snd) continuous_const).inter
      (isOpen_ne_fun (continuous_actCP2_piC (continuous_inv.comp continuous_fst)
        continuous_snd) continuous_const)
  dense_invDomain := dense_of_fiber_dense fun g =>
    dense_inter_open (isOpen_ne_fun continuous_piC continuous_const)
      dense_chart0_inter_chart1_away (dense_act_ne_p0_fiber g⁻¹)
  shear_mapsTo p hp := ⟨by simpa [actXC2, piC_liftCP2 hp.2] using hp.2,
    by simpa [actXC2, piC_liftCP2 hp.2, ← actCP2_mul, inv_mul_cancel, actCP2_one] using hp.1⟩
  inv_mapsTo p hp := ⟨by simpa [actXC2, piC_liftCP2 hp.2] using hp.2,
    by simpa [actXC2, piC_liftCP2 hp.2, ← actCP2_mul, mul_inv_cancel, actCP2_one] using hp.1⟩
  shear_leftInv p hp := by
    simp [actXC2, piC_liftCP2 hp.2, ← actCP2_mul, inv_mul_cancel, actCP2_one, liftCP2_piC hp.1]
  shear_rightInv p hp := by
    simp [actXC2, piC_liftCP2 hp.2, ← actCP2_mul, mul_inv_cancel, actCP2_one, liftCP2_piC hp.1]

def embed1 : ℂˣ →* (ℂ × ℂ)ˣ where
  toFun s := unitsProdHomeo.symm (s, 1)
  map_one' := by apply Units.ext; rfl
  map_mul' _ _ := by apply Units.ext; ext <;> simp [unitsProdHomeo]

lemma contMDiff_embed1 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ embed1 := by
  intro s₀
  rw [contMDiffAt_iff_of_mem_source
    (x := s₀) (y := embed1 s₀)
    (mem_chart_source _ s₀) (mem_chart_source _ (embed1 s₀))]
  refine ⟨(unitsProdHomeo.symm.continuous.comp
    (continuous_id.prodMk continuous_const)).continuousAt, ?_⟩
  have hpt : extChartAt 𝓘(ℂ, ℂ) s₀ s₀ = (s₀ : ℂ) := by
    simp [extChartAt]
  have hfun : (extChartAt 𝓘(ℂ, ℂ × ℂ) (embed1 s₀) ∘ embed1 ∘ (extChartAt 𝓘(ℂ, ℂ) s₀).symm) =
      (chartAt (ℂ × ℂ) (embed1 s₀) ∘ embed1 ∘ (chartAt ℂ s₀).symm) := by
    funext z; rfl
  rw [hpt, hfun]
  have hev : (chartAt (ℂ × ℂ) (embed1 s₀) ∘ embed1 ∘ (chartAt ℂ s₀).symm) =ᶠ[𝓝 (s₀ : ℂ)]
      fun z : ℂ => (z, (1 : ℂ)) := by
    filter_upwards [(chartAt ℂ s₀).open_target.mem_nhds
      ((chartAt ℂ s₀).map_source (mem_chart_source _ s₀))] with z hz
    have hzs : (((chartAt ℂ s₀).symm z : ℂˣ) : ℂ) = z := (chartAt ℂ s₀).right_inv hz
    change (((embed1 ((chartAt ℂ s₀).symm z)) : (ℂ × ℂ)ˣ) : ℂ × ℂ) = (z, 1)
    exact Prod.ext hzs rfl
  exact ((contDiffAt_id.prodMk contDiffAt_const).congr_of_eventuallyEq hev).contDiffWithinAt

def bimerAction1 :
    AnalyticBimeromorphicAction (E := ℂ) (G := ℂˣ) (FX := ℂ × ℂ) (X := X_C) where
  domain := {p | (embed1 p.1, p.2) ∈ domXC2}
  isOpen_domain :=
    isOpen_domXC2.preimage ((contMDiff_embed1.continuous.comp continuous_fst).prodMk continuous_snd)
  dense_domain := dense_of_fiber_dense fun s =>
    dense_inter_open (isOpen_ne_fun continuous_piC continuous_const)
      dense_chart0_inter_chart1_away (dense_act_ne_p0_fiber (embed1 s))
  act p := actXC2 (embed1 p.1, p.2)
  contMDiffOn_act :=
    contMDiffOn_actXC2.comp ((contMDiff_embed1.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      fun _ hp => hp
  idDom := {q | piC q ≠ p0}
  isOpen_idDom := isOpen_ne_fun continuous_piC continuous_const
  dense_idDom := dense_chart0_inter_chart1_away
  idDom_subset q hq :=
    ⟨hq, by change actCP2 (embed1 1) (piC q) ≠ p0; rw [map_one, actCP2_one]; exact hq⟩
  one_act q hq := by simp [actXC2, map_one, actCP2_one, liftCP2_piC hq]
  assocDom := {p | piC p.2.2 ≠ p0 ∧ actCP2 (embed1 p.2.1) (piC p.2.2) ≠ p0 ∧
    actCP2 (embed1 (p.1 * p.2.1)) (piC p.2.2) ≠ p0}
  isOpen_assocDom := by
    have he := contMDiff_embed1.continuous
    exact (isOpen_ne_fun (continuous_piC.comp (continuous_snd.comp continuous_snd))
      continuous_const).inter
      ((isOpen_ne_fun (continuous_actCP2_piC (he.comp (continuous_fst.comp continuous_snd))
        (continuous_snd.comp continuous_snd)) continuous_const).inter
      (isOpen_ne_fun (continuous_actCP2_piC
        (he.comp (continuous_fst.mul (continuous_fst.comp continuous_snd)))
        (continuous_snd.comp continuous_snd)) continuous_const))
  dense_assocDom := by
    refine dense_of_fiber_dense fun s₁ => dense_of_fiber_dense fun s₂ => ?_
    have h23 := dense_inter_open
      (isOpen_ne_fun (continuous_actCP2_piC continuous_const continuous_id) continuous_const)
      (dense_act_ne_p0_fiber (embed1 s₂)) (dense_act_ne_p0_fiber (embed1 (s₁ * s₂)))
    exact dense_inter_open (isOpen_ne_fun continuous_piC continuous_const)
      dense_chart0_inter_chart1_away h23
  assoc_mem_lhs _ hp := ⟨hp.1, hp.2.2⟩
  assoc_mem_mid _ hp := ⟨hp.1, hp.2.1⟩
  assoc_mem_rhs p hp := ⟨by simpa [actXC2, piC_liftCP2 hp.2.1] using hp.2.1,
    by simpa [actXC2, piC_liftCP2 hp.2.1, ← actCP2_mul, ← map_mul] using hp.2.2⟩
  mul_act p hp := by simp [actXC2, piC_liftCP2 hp.2.1, map_mul, actCP2_mul]
  invDomain := {p | piC p.2 ≠ p0 ∧ actCP2 (embed1 p.1)⁻¹ (piC p.2) ≠ p0}
  isOpen_invDomain := by
    have he := contMDiff_embed1.continuous
    exact (isOpen_ne_fun (continuous_piC.comp continuous_snd) continuous_const).inter
      (isOpen_ne_fun (continuous_actCP2_piC (continuous_inv.comp (he.comp continuous_fst))
        continuous_snd) continuous_const)
  dense_invDomain := dense_of_fiber_dense fun s =>
    dense_inter_open (isOpen_ne_fun continuous_piC continuous_const)
      dense_chart0_inter_chart1_away (dense_act_ne_p0_fiber (embed1 s)⁻¹)
  shear_mapsTo p hp := ⟨by simpa [actXC2, piC_liftCP2 hp.2] using hp.2,
    by simpa [actXC2, piC_liftCP2 hp.2, ← actCP2_mul, inv_mul_cancel, actCP2_one] using hp.1⟩
  inv_mapsTo p hp := ⟨by simpa [actXC2, map_inv, piC_liftCP2 hp.2] using hp.2,
    by simpa [actXC2, map_inv, piC_liftCP2 hp.2, ← actCP2_mul, mul_inv_cancel,
      actCP2_one] using hp.1⟩
  shear_leftInv p hp := by
    simp [actXC2, map_inv, piC_liftCP2 hp.2, ← actCP2_mul, inv_mul_cancel, actCP2_one,
      liftCP2_piC hp.1]
  shear_rightInv p hp := by
    simp [actXC2, map_inv, piC_liftCP2 hp.2, ← actCP2_mul, mul_inv_cancel, actCP2_one,
      liftCP2_piC hp.1]

/-! ### 6. Disproofs of `AnalyticGeneral` and `AnalyticGmCompact` -/

theorem not_AnalyticGeneral : ¬ AnalyticGeneral := by
  intro hgen
  have : ConnectedSpace (ℂ × ℂ)ˣ := connectedSpace_units_prod
  have : ConnectedSpace X_C := connectedSpace_X_C
  obtain ⟨FY, Y, _, _, _, _, _, _, _, _, _, hactY, ⟨φ⟩⟩ :=
    hgen (ℂ × ℂ) (ℂ × ℂ)ˣ ⟨2, unitsProdLinearRep, unitsProdLinearRep_inj, unitsProdLinearRep_cont⟩
      (ℂ × ℂ) X_C bimerAction2
  let f : Y → CP2 := piC ∘ φ.toFun
  have hf_cont : Continuous f := continuous_piC.comp φ.contMDiff_toFun.continuous
  have hactY_cont : Continuous (fun p : (ℂ × ℂ)ˣ × Y => p.1 • p.2) := hactY.continuous
  have hf_equiv : ∀ (g : (ℂ × ℂ)ˣ) (y : Y), f (g • y) = actCP2 g (f y) := by
    have hfun : (fun p : (ℂ × ℂ)ˣ × Y => f (p.1 • p.2)) =
        (fun p : (ℂ × ℂ)ˣ × Y => actCP2 p.1 (f p.2)) := by
      refine Continuous.ext_on φ.dense_equivDom (hf_cont.comp hactY_cont)
        (continuous_actCP2.comp (continuous_fst.prodMk (hf_cont.comp continuous_snd))) ?_
      intro p hp
      have hdom := φ.equivDom_mapsTo p hp
      have heq := φ.equivariant p hp
      change piC (φ.toFun (p.1 • p.2)) = actCP2 p.1 (piC (φ.toFun p.2))
      rw [heq]
      exact piC_liftCP2 hdom.2
    intro g y
    exact congr_fun hfun (g, y)
  -- Open orbit O = {q ∈ X_C | z ≠ 0, x + z ≠ 0, y + z ≠ 0}
  let O : Set X_C := {q | nzCoord 2 (piC q) ∧
    ratioCoord 0 2 (piC q) + 1 ≠ 0 ∧ ratioCoord 1 2 (piC q) + 1 ≠ 0}
  have hO_open : IsOpen O := by
    have hopen2 : IsOpen {q : X_C | nzCoord 2 (piC q)} :=
      (isOpen_nzCoord 2).preimage continuous_piC
    have hc0 : ContinuousOn (fun q : X_C => ratioCoord 0 2 (piC q) + 1)
        {q : X_C | nzCoord 2 (piC q)} :=
      ((continuousOn_ratioCoord 0 2).comp continuous_piC.continuousOn (fun _ h => h)).add
        continuousOn_const
    have hc1 : ContinuousOn (fun q : X_C => ratioCoord 1 2 (piC q) + 1)
        {q : X_C | nzCoord 2 (piC q)} :=
      ((continuousOn_ratioCoord 1 2).comp continuous_piC.continuousOn (fun _ h => h)).add
        continuousOn_const
    have h1 := (continuousOn_open_iff hopen2).mp hc0 ({0}ᶜ) isOpen_compl_singleton
    have h2 := (continuousOn_open_iff hopen2).mp hc1 ({0}ᶜ) isOpen_compl_singleton
    convert h1.inter h2 using 1
    ext q; simp [O]; tauto
  have hO_ne : O.Nonempty := ⟨e1Pt, ⟨one_ne_zero, by change (0 : ℂ) / 1 + 1 ≠ 0; norm_num,
    by change (0 : ℂ) / 1 + 1 ≠ 0; norm_num⟩⟩
  obtain ⟨x₀, hx₀O, hx₀T⟩ := (dense_iff_inter_open.mp φ.dense_tgt) O hO_open hO_ne
  let y₀ : Y := φ.invFun x₀
  have hφy₀ : φ.toFun y₀ = x₀ := φ.rightInvOn x₀ hx₀T
  let a : ℂ := ratioCoord 0 2 (piC x₀)
  let b : ℂ := ratioCoord 1 2 (piC x₀)
  have ha0 : a + 1 ≠ 0 := hx₀O.2.1
  have hb0 : b + 1 ≠ 0 := hx₀O.2.2
  have hfy₀ : f y₀ = mkCP ![a, b, 1] (by intro h; have := congr_fun h 2; simp at this) := by
    change piC (φ.toFun y₀) = _
    rw [hφy₀]
    rcases x₀ with ⟨⟨p₁, r₁⟩, _⟩
    induction p₁ using Quotient.inductionOn with
    | h v =>
      have hv2 : v.1 2 ≠ 0 := hx₀O.1
      exact (Quotient.eq (r := projSetoid 3)).mpr ⟨Units.mk0 (v.1 2)⁻¹ (inv_ne_zero hv2), by
        ext i; fin_cases i <;> simp [a, b, piC, ratioCoord, div_eq_inv_mul, inv_mul_cancel₀ hv2]⟩
  let uA : ℂˣ := Units.mk0 (a + 1) ha0
  let uB : ℂˣ := Units.mk0 (b + 1) hb0
  let g₀ : (ℂ × ℂ)ˣ := unitsProdHomeo.symm (uA⁻¹, uB⁻¹)
  let lam1 : ℂˣ → (ℂ × ℂ)ˣ := fun τ => unitsProdHomeo.symm (τ * uA⁻¹, uB⁻¹)
  let lam2 : ℂˣ → (ℂ × ℂ)ˣ := fun τ => unitsProdHomeo.symm (uA⁻¹, τ * uB⁻¹)
  have hlam1_cont : Continuous lam1 :=
    unitsProdHomeo.symm.continuous.comp
      ((continuous_id.mul continuous_const).prodMk continuous_const)
  have hlam2_cont : Continuous lam2 :=
    unitsProdHomeo.symm.continuous.comp
      (continuous_const.prodMk (continuous_id.mul continuous_const))
  let gam1 : ℂˣ → X_C := fun τ => φ.toFun (lam1 τ • y₀)
  let gam2 : ℂˣ → X_C := fun τ => φ.toFun (lam2 τ • y₀)
  let til1 : ℂˣ → X_C := fun τ => chart2Inv (τ.1 - 1, 0)
  let til2 : ℂˣ → X_C := fun τ => chart3Inv (τ.1 - 1, 0)
  have hgam1_cont : Continuous gam1 :=
    φ.contMDiff_toFun.continuous.comp (hactY_cont.comp (hlam1_cont.prodMk continuous_const))
  have hgam2_cont : Continuous gam2 :=
    φ.contMDiff_toFun.continuous.comp (hactY_cont.comp (hlam2_cont.prodMk continuous_const))
  have htil1_cont : Continuous til1 :=
    chart2.continuousOn_invFun.comp_continuous
      ((Units.continuous_val.sub continuous_const).prodMk continuous_const) fun _ => mem_univ _
  have htil2_cont : Continuous til2 :=
    chart3.continuousOn_invFun.comp_continuous
      ((Units.continuous_val.sub continuous_const).prodMk continuous_const) fun _ => mem_univ _
  have heq1 : gam1 = til1 := by
    refine Continuous.ext_on dense_units_complex_ne_one hgam1_cont htil1_cont ?_
    intro τ hτ
    have hτ1 : (τ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hτ (Units.ext h))
    have hpi_g : piC (gam1 τ) = piC (til1 τ) := by
      change f (lam1 τ • y₀) = piC (til1 τ)
      rw [hf_equiv, hfy₀]
      refine mkCP_eq_iff.mpr ⟨1, ?_⟩
      ext i; fin_cases i
      · simp [lam1, unitsProdHomeo, uA, actCP2Vec, mul_assoc, inv_mul_cancel₀ ha0]
      · simp [lam1, unitsProdHomeo, uB, actCP2Vec, inv_mul_cancel₀ hb0]
      · simp [lam1, unitsProdHomeo, actCP2Vec]
    have hne_p0 : piC (til1 τ) ≠ p0 := by
      intro h0
      have hnz : nzCoord 0 (piC (til1 τ)) := hτ1
      rw [h0] at hnz; simp [p0, mkCP, nzCoord] at hnz
    exact piC_injective_away (by rwa [hpi_g]) hpi_g
  have heq2 : gam2 = til2 := by
    refine Continuous.ext_on dense_units_complex_ne_one hgam2_cont htil2_cont ?_
    intro τ hτ
    have hτ1 : (τ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hτ (Units.ext h))
    have hpi_g : piC (gam2 τ) = piC (til2 τ) := by
      change f (lam2 τ • y₀) = piC (til2 τ)
      rw [hf_equiv, hfy₀]
      refine mkCP_eq_iff.mpr ⟨1, ?_⟩
      ext i; fin_cases i
      · simp [lam2, unitsProdHomeo, uA, actCP2Vec, inv_mul_cancel₀ ha0]
      · simp [lam2, unitsProdHomeo, uB, actCP2Vec, mul_assoc, inv_mul_cancel₀ hb0]
      · simp [lam2, unitsProdHomeo, actCP2Vec]
    have hne_p0 : piC (til2 τ) ≠ p0 := by
      intro h0
      have hnz : nzCoord 1 (piC (til2 τ)) := hτ1
      rw [h0] at hnz; simp [p0, mkCP, nzCoord] at hnz
    exact piC_injective_away (by rwa [hpi_g]) hpi_g
  have h1 : til1 1 = e1Pt := by
    apply Subtype.ext; apply Prod.ext
    · exact mkCP_eq_iff.mpr ⟨1, by ext i; fin_cases i <;> simp⟩
    · exact mkCP_eq_iff.mpr ⟨1, by ext i; fin_cases i <;> simp⟩
  have h2 : til2 1 = e2Pt := by
    apply Subtype.ext; apply Prod.ext
    · exact mkCP_eq_iff.mpr ⟨1, by ext i; fin_cases i <;> simp⟩
    · exact mkCP_eq_iff.mpr ⟨1, by ext i; fin_cases i <;> simp⟩
  have hsame : gam1 1 = gam2 1 := by
    simp [gam1, gam2, lam1, lam2]
  rw [heq1, heq2, h1, h2] at hsame
  exact e1Pt_ne_e2Pt hsame

theorem not_AnalyticGmCompact : ¬ AnalyticGmCompact := by
  intro hgm
  have : ConnectedSpace X_C := connectedSpace_X_C
  obtain ⟨FY, Y, _, _, _, _, _, _, _, _, _, _, hactY, ⟨φ⟩⟩ := hgm (ℂ × ℂ) X_C bimerAction1
  let f : Y → CP2 := piC ∘ φ.toFun
  have hf_cont : Continuous f := continuous_piC.comp φ.contMDiff_toFun.continuous
  have hactY_cont : Continuous (fun p : ℂˣ × Y => p.1 • p.2) := hactY.continuous
  have hf_equiv : ∀ (s : ℂˣ) (y : Y), f (s • y) = actCP2 (embed1 s) (f y) := by
    have hfun : (fun p : ℂˣ × Y => f (p.1 • p.2)) =
        (fun p : ℂˣ × Y => actCP2 (embed1 p.1) (f p.2)) := by
      refine Continuous.ext_on φ.dense_equivDom (hf_cont.comp hactY_cont)
        (continuous_actCP2.comp ((contMDiff_embed1.continuous.comp continuous_fst).prodMk
          (hf_cont.comp continuous_snd))) ?_
      intro p hp
      have hdom := φ.equivDom_mapsTo p hp
      have heq := φ.equivariant p hp
      change piC (φ.toFun (p.1 • p.2)) = actCP2 (embed1 p.1) (piC (φ.toFun p.2))
      rw [heq]
      exact piC_liftCP2 hdom.2
    intro s y
    exact congr_fun hfun (s, y)
  have hsurj : Surjective φ.toFun := by
    have hclosed : IsClosed (range φ.toFun) :=
      (isCompact_range φ.contMDiff_toFun.continuous).isClosed
    have hsub : φ.tgt ⊆ range φ.toFun := fun x hx => ⟨φ.invFun x, φ.rightInvOn x hx⟩
    have hdense : Dense (range φ.toFun) := φ.dense_tgt.mono hsub
    have huniv : range φ.toFun = univ := by
      rw [← hclosed.closure_eq, hdense.closure_eq]
    intro x
    have hx : x ∈ range φ.toFun := by rw [huniv]; exact mem_univ x
    exact hx
  obtain ⟨y₂, hy₂⟩ := hsurj e2Pt
  let gam : ℂˣ → X_C := fun τ => φ.toFun (τ • y₂)
  let til1 : ℂˣ → X_C := fun τ => chart2Inv (τ.1 - 1, 0)
  have hgam_cont : Continuous gam :=
    φ.contMDiff_toFun.continuous.comp (hactY_cont.comp (continuous_id.prodMk continuous_const))
  have htil1_cont : Continuous til1 :=
    chart2.continuousOn_invFun.comp_continuous
      ((Units.continuous_val.sub continuous_const).prodMk continuous_const) fun _ => mem_univ _
  have heq : gam = til1 := by
    refine Continuous.ext_on dense_units_complex_ne_one hgam_cont htil1_cont ?_
    intro τ hτ
    have hτ1 : (τ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hτ (Units.ext h))
    have hpi_g : piC (gam τ) = piC (til1 τ) := by
      change f (τ • y₂) = piC (til1 τ)
      rw [hf_equiv]
      have hfy₂ : f y₂ = p0 := by change piC (φ.toFun y₂) = p0; rw [hy₂]; rfl
      rw [hfy₂]
      refine mkCP_eq_iff.mpr ⟨1, ?_⟩
      ext i; fin_cases i <;> simp [embed1, unitsProdHomeo, actCP2Vec]
    have hne_p0 : piC (til1 τ) ≠ p0 := by
      intro h0
      have hnz : nzCoord 0 (piC (til1 τ)) := hτ1
      rw [h0] at hnz; simp [p0, mkCP, nzCoord] at hnz
    exact piC_injective_away (by rwa [hpi_g]) hpi_g
  have h1 : til1 1 = e1Pt := by
    apply Subtype.ext; apply Prod.ext
    · exact mkCP_eq_iff.mpr ⟨1, by ext i; fin_cases i <;> simp⟩
    · exact mkCP_eq_iff.mpr ⟨1, by ext i; fin_cases i <;> simp⟩
  have hgam1 : gam 1 = e2Pt := by simp [gam, one_smul, hy₂]
  have : e2Pt = e1Pt := by rw [← hgam1, heq, h1]
  exact e1Pt_ne_e2Pt this.symm

end MO327215Analytic

namespace MO327215Alg

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Limits
open AlgebraicGeometry OMA.S_mo_327215

/-! ### 1. Base scheme `S₀ = Spec ℂ` and group schemes `Gm`, `Gm2` -/

abbrev B1 : Type := LaurentPolynomial ℂ
abbrev B2 : Type := AddMonoidAlgebra ℂ (ℤ × ℤ)

abbrev Gm2 : Over S₀ := (Spec (.of B2)).asOver S₀

lemma finiteType_B1 : Algebra.FiniteType ℂ B1 := by
  refine ⟨⟨{LaurentPolynomial.T 1, LaurentPolynomial.T (-1)}, ?_⟩⟩
  rw [eq_top_iff]
  intro p _
  clear ‹p ∈ ⊤›
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => exact Subalgebra.add_mem _ hp hq
  | C_mul_T n a =>
    have hT : ∀ m : ℤ, LaurentPolynomial.T (R := ℂ) m ∈
        Algebra.adjoin ℂ ({LaurentPolynomial.T 1, LaurentPolynomial.T (-1)} : Set B1) := by
      intro m
      induction m using Int.induction_on with
      | zero => rw [LaurentPolynomial.T_zero]; exact Subalgebra.one_mem _
      | succ k ih =>
        rw [LaurentPolynomial.T_add]
        exact Subalgebra.mul_mem _ ih (Algebra.subset_adjoin (by simp))
      | pred k ih =>
        rw [sub_eq_add_neg, LaurentPolynomial.T_add]
        exact Subalgebra.mul_mem _ ih (Algebra.subset_adjoin (by simp))
    simpa [Algebra.smul_def] using Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) (hT n)

def b2Single (m n : ℤ) : B2 := AddMonoidAlgebra.single (m, n) (1 : ℂ)

lemma b2Single_mul (m₁ n₁ m₂ n₂ : ℤ) :
    b2Single m₁ n₁ * b2Single m₂ n₂ = b2Single (m₁ + m₂) (n₁ + n₂) := by
  simp [b2Single, AddMonoidAlgebra.single_mul_single]

lemma b2Single_zero : b2Single 0 0 = 1 := rfl

lemma finiteType_B2 : Algebra.FiniteType ℂ B2 := by
  let gens : Finset B2 := {b2Single 1 0, b2Single (-1) 0, b2Single 0 1, b2Single 0 (-1)}
  refine ⟨⟨gens, ?_⟩⟩
  rw [eq_top_iff]
  intro p _
  have h1 : ∀ m : ℤ, b2Single m 0 ∈ Algebra.adjoin ℂ (gens : Set B2) := by
    intro m
    induction m using Int.induction_on with
    | zero => exact Subalgebra.one_mem _
    | succ k ih =>
      have : b2Single ((k : ℤ) + 1) 0 = b2Single k 0 * b2Single 1 0 := by
        rw [b2Single_mul, add_zero]
      rw [this]
      exact Subalgebra.mul_mem _ ih (Algebra.subset_adjoin (by simp [gens]))
    | pred k ih =>
      have : b2Single (-(k : ℤ) - 1) 0 = b2Single (-k) 0 * b2Single (-1) 0 := by
        rw [b2Single_mul, add_zero, sub_eq_add_neg]
      rw [this]
      exact Subalgebra.mul_mem _ ih (Algebra.subset_adjoin (by simp [gens]))
  have h2 : ∀ n : ℤ, b2Single 0 n ∈ Algebra.adjoin ℂ (gens : Set B2) := by
    intro n
    induction n using Int.induction_on with
    | zero => exact Subalgebra.one_mem _
    | succ k ih =>
      have : b2Single 0 ((k : ℤ) + 1) = b2Single 0 k * b2Single 0 1 := by
        rw [b2Single_mul, zero_add]
      rw [this]
      exact Subalgebra.mul_mem _ ih (Algebra.subset_adjoin (by simp [gens]))
    | pred k ih =>
      have : b2Single 0 (-(k : ℤ) - 1) = b2Single 0 (-k) * b2Single 0 (-1) := by
        rw [b2Single_mul, zero_add, sub_eq_add_neg]
      rw [this]
      exact Subalgebra.mul_mem _ ih (Algebra.subset_adjoin (by simp [gens]))
  have hmn : ∀ mn : ℤ × ℤ, b2Single mn.1 mn.2 ∈ Algebra.adjoin ℂ (gens : Set B2) := by
    rintro ⟨m, n⟩
    have : b2Single m n = b2Single m 0 * b2Single 0 n := by
      rw [b2Single_mul, add_zero, zero_add]
    rw [this]
    exact Subalgebra.mul_mem _ (h1 m) (h2 n)
  clear ‹p ∈ ⊤›
  induction p using AddMonoidAlgebra.induction_on with
  | of mn =>
    simpa [b2Single] using hmn mn
  | add f g hf hg => exact Subalgebra.add_mem _ hf hg
  | smul r f hf => exact Subalgebra.smul_mem _ hf r

instance instFT_B1 : Algebra.FiniteType ℂ B1 := finiteType_B1
instance instFT_B2 : Algebra.FiniteType ℂ B2 := finiteType_B2

instance instIsAffine_Gm : IsAffine Gm.left :=
  show IsAffine (Spec (.of B1)) from inferInstance
instance instIsAffine_Gm2 : IsAffine Gm2.left :=
  show IsAffine (Spec (.of B2)) from inferInstance
instance instIsIntegral_Gm : IsIntegral Gm.left :=
  show IsIntegral (Spec (.of B1)) from inferInstance
instance instIsIntegral_Gm2 : IsIntegral Gm2.left :=
  show IsIntegral (Spec (.of B2)) from inferInstance
instance instLFT_Gm : LocallyOfFiniteType Gm.hom :=
  show LocallyOfFiniteType (Spec (.of B1) ↘ S₀) from inferInstance
instance instLFT_Gm2 : LocallyOfFiniteType Gm2.hom :=
  show LocallyOfFiniteType (Spec (.of B2) ↘ S₀) from inferInstance

/-! ### 2. Projective plane `P2 = Proj ℂ[x, y, z]` and integral/proper properties -/

abbrev P3 (R : Type) [CommRing R] : Type := MvPolynomial (Fin 3) R
abbrev PGr (R : Type) [CommRing R] : ℕ → Submodule R (P3 R) :=
  MvPolynomial.homogeneousSubmodule (Fin 3) R

instance instGradedAlgebra_PGr (R : Type) [CommRing R] : GradedAlgebra (PGr R) :=
  MvPolynomial.gradedAlgebra

def isoP0 (R : Type) [CommRing R] : R ≃+* PGr R 0 where
  toFun r := ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ r⟩
  invFun p := MvPolynomial.constantCoeff p.1
  left_inv r := by simp
  right_inv p := by
    apply Subtype.ext
    ext m
    by_cases hm : m = 0
    · subst hm
      change MvPolynomial.coeff 0 (MvPolynomial.C (MvPolynomial.constantCoeff p.1)) =
        MvPolynomial.coeff 0 p.1
      rw [MvPolynomial.coeff_zero_C, congr_fun MvPolynomial.constantCoeff_eq p.1]
    · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
      have hdeg : Finsupp.degree m ≠ 0 := by
        intro h0
        apply hm
        ext i
        by_cases hi : i ∈ m.support
        · exact (Finset.sum_eq_zero_iff.mp h0) i hi
        · exact Finsupp.notMem_support_iff.mp hi
      exact (p.2.coeff_eq_zero hdeg).symm
  map_mul' _ _ := by apply Subtype.ext; simp
  map_add' _ _ := by apply Subtype.ext; simp

abbrev P2 : Scheme.{0} := Proj (PGr ℂ)

instance instOver_P2 : P2.Over S₀ where
  hom := Proj.toSpecZero (PGr ℂ) ≫ Spec.map (CommRingCat.ofHom (isoP0 ℂ).toRingHom)

lemma finiteType_P3_over_P0 : Algebra.FiniteType (PGr ℂ 0) (P3 ℂ) := by
  let gens : Finset (P3 ℂ) := {MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2}
  refine ⟨⟨gens, ?_⟩⟩
  rw [eq_top_iff]
  intro p _
  clear ‹p ∈ ⊤›
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hmem : MvPolynomial.C a = algebraMap (PGr ℂ 0) (P3 ℂ) (isoP0 ℂ a) := rfl
    rw [hmem]
    exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq => exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    have hi : MvPolynomial.X i ∈ Algebra.adjoin (PGr ℂ 0) (gens : Set (P3 ℂ)) :=
      Algebra.subset_adjoin (by fin_cases i <;> simp [gens])
    exact Subalgebra.mul_mem _ hp hi

instance instFT_P3_P0 : Algebra.FiniteType (PGr ℂ 0) (P3 ℂ) := finiteType_P3_over_P0

lemma isIso_spec_map_ringEquiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) :
    IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) :=
  ⟨Spec.map (CommRingCat.ofHom e.symm.toRingHom),
    by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have h : e.toRingHom.comp e.symm.toRingHom = RingHom.id S := by ext x; simp
      rw [h]; simp,
    by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have h : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by ext x; simp
      rw [h]; simp⟩

instance instIsProper_P2 : IsProper (P2 ↘ S₀) := by
  change IsProper (Proj.toSpecZero (PGr ℂ) ≫ Spec.map (CommRingCat.ofHom (isoP0 ℂ).toRingHom))
  have : IsIso (Spec.map (CommRingCat.ofHom (isoP0 ℂ).toRingHom)) :=
    isIso_spec_map_ringEquiv (isoP0 ℂ)
  infer_instance

lemma isIntegral_Proj_of_domain {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜]
    (hnt : ∃ d > 0, ∃ f : A, f ∈ 𝒜 d ∧ f ≠ 0) :
    IsIntegral (Proj 𝒜) := by
  have hred : IsReduced (Proj 𝒜) := by
    have hcov : ∀ i : (Proj.affineOpenCover 𝒜).openCover.I₀,
        IsReduced ((Proj.affineOpenCover 𝒜).openCover.X i) := by
      intro i
      let f : A := (i : (d : ℕ+) × 𝒜 d).2.1
      change IsReduced (Spec (.of (HomogeneousLocalization.Away 𝒜 f)))
      have : _root_.IsReduced (HomogeneousLocalization.Away 𝒜 f) := by
        refine ⟨fun x hx => ?_⟩
        obtain ⟨n, hn⟩ := hx
        obtain ⟨⟨d, ⟨a, ha⟩, ⟨b, hb⟩, ⟨m, hm⟩⟩, rfl⟩ := HomogeneousLocalization.mk_surjective x
        let s : Submonoid.powers f := ⟨b, ⟨m, hm⟩⟩
        have hval : (HomogeneousLocalization.val (HomogeneousLocalization.mk
            ⟨d, ⟨a, ha⟩, ⟨b, hb⟩, s.2⟩ : HomogeneousLocalization.Away 𝒜 f)) ^ n = 0 := by
          rw [← HomogeneousLocalization.val_pow, hn, HomogeneousLocalization.val_zero]
        have hloc : (Localization.mk a s : Localization.Away f) ^ n = 0 := by
          simpa [HomogeneousLocalization.val_mk] using hval
        have hmkpow : ∀ k : ℕ, (Localization.mk a s : Localization.Away f) ^ k =
            Localization.mk (a ^ k) (s ^ k) := by
          intro k
          induction k with
          | zero => simp [Localization.mk_one]
          | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, Localization.mk_mul]
        rw [hmkpow n, ← Localization.mk_zero (1 : Submonoid.powers f),
          Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hloc
        obtain ⟨⟨_, k, rfl⟩, hk⟩ := hloc
        simp only [OneMemClass.coe_one, _root_.one_mul, mul_zero] at hk
        rcases mul_eq_zero.mp hk with h1 | h2
        · have hsub := HomogeneousLocalization.subsingleton 𝒜
            (x := Submonoid.powers f) ⟨k, h1⟩
          exact Subsingleton.elim _ _
        · have ha0 : a = 0 := eq_zero_of_pow_eq_zero h2
          subst ha0
          apply HomogeneousLocalization.val_injective
          rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_zero]
          exact Localization.mk_zero _
      infer_instance
    exact @IsReduced.of_openCover (Proj 𝒜) (Proj.affineOpenCover 𝒜).openCover hcov
  have hirr : IrreducibleSpace (Proj 𝒜) := by
    obtain ⟨d, hd, f, hf, hf0⟩ := hnt
    let genPt : ProjectiveSpectrum 𝒜 :=
      { asHomogeneousIdeal := ⊥
        isPrime := Ideal.isPrime_bot
        not_irrelevant_le := fun hle => by
          have hmem : f ∈ HomogeneousIdeal.irrelevant 𝒜 := by
            rw [HomogeneousIdeal.mem_irrelevant_iff]
            exact DirectSum.decompose_of_mem_ne 𝒜 hf (ne_of_gt hd)
          exact hf0 (hle hmem) }
    have hdense : Dense ({genPt} : Set (Proj 𝒜)) := by
      rw [dense_iff_inter_open]
      intro U hU ⟨x, hx⟩
      obtain ⟨_, ⟨r, rfl⟩, hrx, hrU⟩ :=
        (ProjectiveSpectrum.isTopologicalBasis_basic_opens 𝒜).isOpen_iff.mp hU x hx
      have hr0 : r ≠ 0 := by
        intro h0; subst h0; exact hrx (Ideal.zero_mem _)
      refine ⟨genPt, hrU ?_, Set.mem_singleton genPt⟩
      exact hr0
    have hi : IsIrreducible (Set.univ : Set (Proj 𝒜)) := by
      rw [← hdense.closure_eq]
      exact isIrreducible_singleton.closure
    exact { toPreirreducibleSpace := ⟨hi.isPreirreducible⟩, toNonempty := ⟨genPt⟩ }
  exact isIntegral_of_irreducibleSpace_of_isReduced (Proj 𝒜)

instance instIsIntegral_P2 : IsIntegral P2 :=
  isIntegral_Proj_of_domain (PGr ℂ) ⟨1, one_pos, MvPolynomial.X 0,
    MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3), MvPolynomial.X_ne_zero 0⟩

/-! ### 3. The blowup `X = Proj 𝒮 ⊂ ℙ⁴` (`Bl_{[0:0:1]}(P2)`) -/

abbrev A4 : Type := MvPolynomial (Fin 4) ℂ
abbrev w4 : Fin 4 → ℕ := ![1, 1, 0, 0]
abbrev 𝒲 : ℕ → Submodule ℂ A4 := MvPolynomial.weightedHomogeneousSubmodule ℂ w4

def a4 : A4 := MvPolynomial.X 0
def z4 : A4 := MvPolynomial.X 1
def u4 : A4 := MvPolynomial.X 2
def v4 : A4 := MvPolynomial.X 3

def T0 : A4 := a4 * u4 ^ 2
def T1 : A4 := a4 * u4 * v4
def T2 : A4 := a4 * v4 ^ 2
def T3 : A4 := z4 * u4
def T4 : A4 := z4 * v4

lemma T0_hom : T0 ∈ 𝒲 1 := by
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
  have ha : MvPolynomial.IsWeightedHomogeneous w4 a4 1 :=
    MvPolynomial.isWeightedHomogeneous_X ℂ w4 0
  have hu : MvPolynomial.IsWeightedHomogeneous w4 u4 0 :=
    MvPolynomial.isWeightedHomogeneous_X ℂ w4 2
  simpa [T0] using ha.mul (hu.pow 2)

lemma T1_hom : T1 ∈ 𝒲 1 := by
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
  have ha : MvPolynomial.IsWeightedHomogeneous w4 a4 1 :=
    MvPolynomial.isWeightedHomogeneous_X ℂ w4 0
  have hu : MvPolynomial.IsWeightedHomogeneous w4 u4 0 :=
    MvPolynomial.isWeightedHomogeneous_X ℂ w4 2
  have hv : MvPolynomial.IsWeightedHomogeneous w4 v4 0 :=
    MvPolynomial.isWeightedHomogeneous_X ℂ w4 3
  simpa [T1] using (ha.mul hu).mul hv

lemma T2_hom : T2 ∈ 𝒲 1 := by
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
  have ha : MvPolynomial.IsWeightedHomogeneous w4 a4 1 :=
    MvPolynomial.isWeightedHomogeneous_X ℂ w4 0
  have hv : MvPolynomial.IsWeightedHomogeneous w4 v4 0 :=
    MvPolynomial.isWeightedHomogeneous_X ℂ w4 3
  simpa [T2] using ha.mul (hv.pow 2)

lemma T3_hom : T3 ∈ 𝒲 1 := by
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
  have hz : MvPolynomial.IsWeightedHomogeneous w4 z4 1 :=
    MvPolynomial.isWeightedHomogeneous_X ℂ w4 1
  have hu : MvPolynomial.IsWeightedHomogeneous w4 u4 0 :=
    MvPolynomial.isWeightedHomogeneous_X ℂ w4 2
  simpa [T3] using hz.mul hu

lemma T4_hom : T4 ∈ 𝒲 1 := by
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
  have hz : MvPolynomial.IsWeightedHomogeneous w4 z4 1 :=
    MvPolynomial.isWeightedHomogeneous_X ℂ w4 1
  have hv : MvPolynomial.IsWeightedHomogeneous w4 v4 0 :=
    MvPolynomial.isWeightedHomogeneous_X ℂ w4 3
  simpa [T4] using hz.mul hv

def SSub : Subalgebra ℂ A4 :=
  Algebra.adjoin ℂ ({T0, T1, T2, T3, T4} : Set A4)

def mWeight (m : Fin 4 →₀ ℕ) : ℕ := Finsupp.weight w4 m

lemma comp_mul_eq_sum (d : ℕ) (p q : A4) :
    MvPolynomial.weightedHomogeneousComponent w4 d (p * q) =
      ∑ i ∈ Finset.range (d + 1),
        MvPolynomial.weightedHomogeneousComponent w4 i p *
          MvPolynomial.weightedHomogeneousComponent w4 (d - i) q := by
  ext m
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_mul]
  by_cases hm : Finsupp.weight w4 m = d
  · rw [if_pos hm]
    have hsum : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal m,
        (∑ i ∈ Finset.range (d + 1),
          MvPolynomial.coeff x.1 (MvPolynomial.weightedHomogeneousComponent w4 i p) *
            MvPolynomial.coeff x.2 (MvPolynomial.weightedHomogeneousComponent w4 (d - i) q)) =
        MvPolynomial.coeff x.1 p * MvPolynomial.coeff x.2 q := by
      intro x hx
      have hwx : Finsupp.weight w4 x.1 + Finsupp.weight w4 x.2 = d := by
        rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hx, hm]
      have hle : Finsupp.weight w4 x.1 ≤ d := by omega
      rw [Finset.sum_eq_single (Finsupp.weight w4 x.1)]
      · have hsub : d - Finsupp.weight w4 x.1 = Finsupp.weight w4 x.2 := by omega
        simp [MvPolynomial.coeff_weightedHomogeneousComponent, hsub]
      · intro i _ hi
        simp [MvPolynomial.coeff_weightedHomogeneousComponent, Ne.symm hi]
      · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl hsum).symm
  · rw [if_neg hm]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [MvPolynomial.coeff_weightedHomogeneousComponent]
    by_cases h1 : Finsupp.weight w4 x.1 = i
    · by_cases h2 : Finsupp.weight w4 x.2 = d - i
      · exfalso
        apply hm
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx, map_add, h1, h2]
        omega
      · simp [h2]
    · simp [h1]

lemma comp_mem_SSub (s : SSub) (d : ℕ) :
    MvPolynomial.weightedHomogeneousComponent w4 d s.1 ∈ SSub := by
  have hs := s.2
  revert d
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hs
  · intro x hx d
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have hhom : x ∈ 𝒲 1 := by
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact T0_hom
      · exact T1_hom
      · exact T2_hom
      · exact T3_hom
      · exact T4_hom
    by_cases hd : d = 1
    · subst hd
      rw [MvPolynomial.weightedHomogeneousComponent_eq_self hhom]
      exact Algebra.subset_adjoin (by simpa using hx)
    · have hwh : MvPolynomial.IsWeightedHomogeneous w4 x 1 :=
        (MvPolynomial.mem_weightedHomogeneousSubmodule ℂ w4 1 x).mp hhom
      rw [hwh.weightedHomogeneousComponent_ne d hd]
      exact Subalgebra.zero_mem _
  · intro c d
    change MvPolynomial.weightedHomogeneousComponent w4 d (MvPolynomial.C c) ∈ SSub
    by_cases hd : d = 0
    · subst hd
      have h0 : MvPolynomial.C c ∈ 𝒲 0 := by
        rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
        exact MvPolynomial.isWeightedHomogeneous_C w4 c
      rw [MvPolynomial.weightedHomogeneousComponent_eq_self h0]
      exact Subalgebra.algebraMap_mem _ c
    · have h0 : MvPolynomial.IsWeightedHomogeneous w4 (MvPolynomial.C c) 0 :=
        MvPolynomial.isWeightedHomogeneous_C w4 c
      rw [h0.weightedHomogeneousComponent_ne d hd]
      exact Subalgebra.zero_mem _
  · intro p q _ _ hp hq d
    rw [map_add]
    exact Subalgebra.add_mem _ (hp d) (hq d)
  · intro p q _ _ hp hq d
    rw [comp_mul_eq_sum]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hp i) (hq (d - i))

lemma comp_zero_mem_range_C (s : SSub) :
    ∃ c : ℂ, MvPolynomial.weightedHomogeneousComponent w4 0 s.1 = MvPolynomial.C c := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ s.2
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have hhom : MvPolynomial.IsWeightedHomogeneous w4 x 1 := by
      rw [← MvPolynomial.mem_weightedHomogeneousSubmodule]
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact T0_hom
      · exact T1_hom
      · exact T2_hom
      · exact T3_hom
      · exact T4_hom
    exact ⟨0, by rw [hhom.weightedHomogeneousComponent_ne 0 (by decide), map_zero]⟩
  · intro c
    change ∃ c' : ℂ, MvPolynomial.weightedHomogeneousComponent w4 0 (MvPolynomial.C c) =
      MvPolynomial.C c'
    have h0 : MvPolynomial.C c ∈ 𝒲 0 := by
      rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
      exact MvPolynomial.isWeightedHomogeneous_C w4 c
    exact ⟨c, MvPolynomial.weightedHomogeneousComponent_eq_self h0⟩
  · intro p q _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    exact ⟨c₁ + c₂, by rw [map_add, h₁, h₂, map_add]⟩
  · intro p q _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    refine ⟨c₁ * c₂, ?_⟩
    rw [comp_mul_eq_sum, Finset.sum_range_one, Nat.sub_zero, h₁, h₂, map_mul]

def 𝒮 (d : ℕ) : Submodule ℂ SSub :=
  (𝒲 d).comap SSub.val.toLinearMap

instance instGradedMonoid_𝒮 : SetLike.GradedMonoid 𝒮 where
  one_mem := by
    change (1 : A4) ∈ 𝒲 0
    rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
    exact MvPolynomial.isWeightedHomogeneous_one ℂ w4
  mul_mem i j x y hx hy := by
    have hx' : MvPolynomial.IsWeightedHomogeneous w4 x.1 i := hx
    have hy' : MvPolynomial.IsWeightedHomogeneous w4 y.1 j := hy
    exact hx'.mul hy'

def sDecompFun (s : SSub) : DirectSum ℕ (fun d => 𝒮 d) :=
  DFinsupp.mk (s.1.support.image (Finsupp.weight w4)) fun d =>
    ⟨⟨MvPolynomial.weightedHomogeneousComponent w4 d.1 s.1, comp_mem_SSub s d.1⟩,
      MvPolynomial.weightedHomogeneousComponent_mem w4 s.1 d.1⟩

lemma sDecompFun_apply_val (s : SSub) (d : ℕ) :
    ((sDecompFun s d).1 : A4) = MvPolynomial.weightedHomogeneousComponent w4 d s.1 := by
  simp only [sDecompFun, DFinsupp.mk_apply]
  split_ifs with hd
  · rfl
  · symm
    ext m
    change MvPolynomial.coeff m (MvPolynomial.weightedHomogeneousComponent w4 d s.1) =
      MvPolynomial.coeff m 0
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_zero]
    split_ifs with hm
    · by_contra hne
      exact hd (Finset.mem_image.mpr ⟨m, MvPolynomial.mem_support_iff.mpr hne, hm⟩)
    · rfl

instance instDecomp_𝒮 : DirectSum.Decomposition 𝒮 where
  decompose' := sDecompFun
  left_inv s := by
    apply Subtype.ext
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
    change (DFinsupp.sum (sDecompFun s) fun d x => (x.1 : SSub)).1 = s.1
    rw [DFinsupp.sum, AddSubmonoidClass.coe_finsetSum]
    have hsup : (sDecompFun s).support ⊆ s.1.support.image (Finsupp.weight w4) :=
      DFinsupp.support_mk_subset
    rw [Finset.sum_subset hsup]
    · have hsum : (∑ d ∈ s.1.support.image (Finsupp.weight w4),
          MvPolynomial.weightedHomogeneousComponent w4 d s.1) = s.1 := by
        ext m
        rw [MvPolynomial.coeff_sum]
        by_cases hm : m ∈ s.1.support
        · rw [Finset.sum_eq_single (Finsupp.weight w4 m)]
          · simp [MvPolynomial.coeff_weightedHomogeneousComponent]
          · intro d _ hd
            simp [MvPolynomial.coeff_weightedHomogeneousComponent, Ne.symm hd]
          · intro hmem
            exact (hmem (Finset.mem_image_of_mem _ hm)).elim
        · have h0 : MvPolynomial.coeff m s.1 = 0 := by
            simpa [MvPolynomial.mem_support_iff] using hm
          rw [h0]
          refine Finset.sum_eq_zero fun d _ => ?_
          simp [MvPolynomial.coeff_weightedHomogeneousComponent, h0]
      refine (Finset.sum_congr rfl fun d _ => sDecompFun_apply_val s d).trans hsum
    · intro d _ hd
      have h0 : sDecompFun s d = 0 := DFinsupp.notMem_support_iff.mp hd
      simp [h0]
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero =>
      refine DFinsupp.ext fun d => Subtype.ext (Subtype.ext ?_)
      rw [map_zero, sDecompFun_apply_val]
      simp
    | of i y =>
      refine DFinsupp.ext fun d => Subtype.ext (Subtype.ext ?_)
      rw [DirectSum.coeAddMonoidHom_of, sDecompFun_apply_val]
      by_cases hd : d = i
      · subst hd
        rw [DirectSum.of_eq_same]
        exact MvPolynomial.weightedHomogeneousComponent_eq_self y.2
      · rw [DirectSum.of_eq_of_ne (β := fun k => 𝒮 k) i d y hd]
        exact ((MvPolynomial.mem_weightedHomogeneousSubmodule ℂ w4 i y.1.1).mp
          y.2).weightedHomogeneousComponent_ne
          d hd
    | add x y hx hy =>
      have hlin : ∀ a b : SSub, sDecompFun (a + b) = sDecompFun a + sDecompFun b := by
        intro a b
        refine DFinsupp.ext fun d => Subtype.ext (Subtype.ext ?_)
        rw [sDecompFun_apply_val]
        change MvPolynomial.weightedHomogeneousComponent w4 d (a.1 + b.1) =
          ((sDecompFun a d).1 : A4) + ((sDecompFun b d).1 : A4)
        rw [sDecompFun_apply_val, sDecompFun_apply_val, map_add]
      rw [map_add, hlin, hx, hy]

instance instGradedAlgebra_𝒮 : GradedAlgebra 𝒮 := {}

def isoS0 : ℂ ≃+* 𝒮 0 where
  toFun c := ⟨⟨algebraMap ℂ A4 c, Subalgebra.algebraMap_mem SSub c⟩, by
    change MvPolynomial.C c ∈ 𝒲 0
    rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
    exact MvPolynomial.isWeightedHomogeneous_C w4 c⟩
  invFun s := MvPolynomial.constantCoeff s.1.1
  left_inv c := by
    change MvPolynomial.constantCoeff (MvPolynomial.C c) = c
    simp
  right_inv s := by
    apply Subtype.ext; apply Subtype.ext
    obtain ⟨c, hc⟩ := comp_zero_mem_range_C s.1
    have hself : MvPolynomial.weightedHomogeneousComponent w4 0 s.1.1 = s.1.1 :=
      MvPolynomial.weightedHomogeneousComponent_eq_self s.2
    rw [hself] at hc
    change MvPolynomial.C (MvPolynomial.constantCoeff s.1.1) = s.1.1
    rw [hc, MvPolynomial.constantCoeff_C]
  map_mul' _ _ := by apply Subtype.ext; apply Subtype.ext; exact map_mul _ _ _
  map_add' _ _ := by apply Subtype.ext; apply Subtype.ext; exact map_add _ _ _

def t0 : SSub := ⟨T0, Algebra.subset_adjoin (by simp)⟩
def t1 : SSub := ⟨T1, Algebra.subset_adjoin (by simp)⟩
def t2 : SSub := ⟨T2, Algebra.subset_adjoin (by simp)⟩
def t3 : SSub := ⟨T3, Algebra.subset_adjoin (by simp)⟩
def t4 : SSub := ⟨T4, Algebra.subset_adjoin (by simp)⟩

lemma finiteType_SSub_over_S0 : Algebra.FiniteType (𝒮 0) SSub := by
  let gens : Finset SSub := {t0, t1, t2, t3, t4}
  refine ⟨⟨gens, ?_⟩⟩
  rw [eq_top_iff]
  intro s _
  have hsC : s ∈ Algebra.adjoin ℂ (gens : Set SSub) := by
    have hmap : SSub.val '' (Algebra.adjoin ℂ (gens : Set SSub) : Set SSub) = (SSub : Set A4) := by
      have h1 : (Algebra.adjoin ℂ (gens : Set SSub)).map SSub.val =
          Algebra.adjoin ℂ (SSub.val '' (gens : Set SSub)) := AlgHom.map_adjoin SSub.val _
      have h2 : SSub.val '' (gens : Set SSub) = {T0, T1, T2, T3, T4} := by
        ext x; simp [gens, t0, t1, t2, t3, t4, eq_comm]
      rw [h2] at h1
      change (((Algebra.adjoin ℂ (gens : Set SSub)).map SSub.val : Subalgebra ℂ A4) : Set A4) = _
      rw [h1]; rfl
    have hmem : s.1 ∈ SSub.val '' (Algebra.adjoin ℂ (gens : Set SSub) : Set SSub) := by
      rw [hmap]; exact s.2
    obtain ⟨s', hs', hss⟩ := hmem
    have : s' = s := Subtype.ext hss
    rwa [← this]
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hsC
  · intro x hx; exact Algebra.subset_adjoin hx
  · intro c
    have h : algebraMap ℂ SSub c = algebraMap (𝒮 0) SSub (isoS0 c) := rfl
    rw [h]
    exact Subalgebra.algebraMap_mem _ _
  · intro x y _ _ hx hy; exact Subalgebra.add_mem _ hx hy
  · intro x y _ _ hx hy; exact Subalgebra.mul_mem _ hx hy

instance instFT_SSub_S0 : Algebra.FiniteType (𝒮 0) SSub := finiteType_SSub_over_S0

abbrev X : Scheme.{0} := Proj 𝒮

def isoS0Hom : CommRingCat.of ℂ ⟶ CommRingCat.of (𝒮 0) :=
  CommRingCat.ofHom
    { toFun := isoS0
      map_one' := isoS0.map_one
      map_mul' := isoS0.map_mul
      map_zero' := isoS0.map_zero
      map_add' := isoS0.map_add }

def isoS0Inv : CommRingCat.of (𝒮 0) ⟶ CommRingCat.of ℂ :=
  CommRingCat.ofHom
    { toFun := isoS0.symm
      map_one' := isoS0.symm.map_one
      map_mul' := isoS0.symm.map_mul
      map_zero' := isoS0.symm.map_zero
      map_add' := isoS0.symm.map_add }

lemma isoS0Hom_isIso : IsIso (Spec.map isoS0Hom) := by
  refine ⟨Spec.map isoS0Inv, ?_, ?_⟩
  · rw [← Spec.map_comp]
    have h : isoS0Inv ≫ isoS0Hom = 𝟙 (CommRingCat.of (𝒮 0)) := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact isoS0.apply_symm_apply x
    rw [h]; exact Spec.map_id _
  · rw [← Spec.map_comp]
    have h : isoS0Hom ≫ isoS0Inv = 𝟙 (CommRingCat.of ℂ) := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact isoS0.symm_apply_apply x
    rw [h]; exact Spec.map_id _

instance instOver_X : X.Over S₀ where
  hom := Proj.toSpecZero 𝒮 ≫ Spec.map isoS0Hom

instance instIsProper_X : IsProper (X ↘ S₀) := by
  change IsProper (Proj.toSpecZero 𝒮 ≫ Spec.map isoS0Hom)
  have : IsIso (Spec.map isoS0Hom) := isoS0Hom_isIso
  infer_instance

lemma t0_ne_zero : t0 ≠ 0 := by
  intro h
  have h1 : T0 = 0 := congr_arg Subtype.val h
  have h2 : MvPolynomial.aeval (fun _ : Fin 4 => (1 : ℂ)) T0 = 0 := by rw [h1, map_zero]
  simp [T0, a4, u4] at h2

instance instIsIntegral_X : IsIntegral X :=
  isIntegral_Proj_of_domain 𝒮 ⟨1, one_pos, t0, T0_hom, t0_ne_zero⟩

/-! ### 4. The blowdown morphism `piX : X ⟶ P2`, its iso `U_X ≅ U_P`, and points `e1 ≠ e2` -/

def tGen : Fin 5 → SSub := ![t0, t1, t2, t3, t4]

lemma tGen_mem (i : Fin 5) : tGen i ∈ 𝒮 1 := by
  fin_cases i
  · exact T0_hom
  · exact T1_hom
  · exact T2_hom
  · exact T3_hom
  · exact T4_hom

lemma tGen_ne_zero (i : Fin 5) : tGen i ≠ 0 := by
  intro h
  have h1 : (tGen i).1 = 0 := congr_arg Subtype.val h
  have h2 : MvPolynomial.aeval (fun _ : Fin 4 => (1 : ℂ)) (tGen i).1 = 0 := by rw [h1, map_zero]
  fin_cases i <;> simp [tGen, t0, t1, t2, t3, t4, T0, T1, T2, T3, T4, a4, z4, u4, v4] at h2

lemma irrelevant_𝒮_le_span_tGen :
    (HomogeneousIdeal.irrelevant 𝒮).toIdeal ≤ Ideal.span (Set.range tGen) := by
  intro s hs
  have hdeg0 : MvPolynomial.weightedHomogeneousComponent w4 0 s.1 = 0 := by
    have h0 : GradedRing.proj 𝒮 0 s = 0 := (HomogeneousIdeal.mem_irrelevant_iff 𝒮 s).mp hs
    have h1 : (sDecompFun s 0).1 = 0 := h0
    have hv := congr_arg Subtype.val h1
    rw [sDecompFun_apply_val] at hv
    exact hv
  have hsp : ∀ x : SSub, ∃ c : ℂ, x - algebraMap ℂ SSub c ∈ Ideal.span (Set.range tGen) := by
    intro x
    have hxC : x ∈ Algebra.adjoin ℂ ({t0, t1, t2, t3, t4} : Set SSub) := by
      have hmap : SSub.val '' (Algebra.adjoin ℂ ({t0, t1, t2, t3, t4} : Set SSub) : Set SSub) =
          (SSub : Set A4) := by
        have h1 : (Algebra.adjoin ℂ ({t0, t1, t2, t3, t4} : Set SSub)).map SSub.val =
            Algebra.adjoin ℂ (SSub.val '' ({t0, t1, t2, t3, t4} : Set SSub)) :=
          AlgHom.map_adjoin SSub.val _
        have h2 : SSub.val '' ({t0, t1, t2, t3, t4} : Set SSub) = {T0, T1, T2, T3, T4} := by
          ext y; simp [t0, t1, t2, t3, t4, eq_comm]
        rw [h2] at h1
        change (((Algebra.adjoin ℂ ({t0, t1, t2, t3,
          t4} : Set SSub)).map SSub.val : Subalgebra ℂ A4) : Set A4) = _
        rw [h1]; rfl
      obtain ⟨x', hx', hxx⟩ : x.1 ∈ SSub.val '' (Algebra.adjoin ℂ ({t0, t1, t2, t3,
        t4} : Set SSub) : Set SSub) := by
        rw [hmap]; exact x.2
      rwa [show x' = x from Subtype.ext hxx] at hx'
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hxC
    · intro y hy
      refine ⟨0, ?_⟩
      rw [map_zero, sub_zero]
      apply Ideal.subset_span
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    · intro c
      exact ⟨c, by rw [sub_self]; exact Ideal.zero_mem _⟩
    · intro p q _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
      refine ⟨c₁ + c₂, ?_⟩
      have heq : (p + q) - algebraMap ℂ SSub (c₁ + c₂) =
          (p - algebraMap ℂ SSub c₁) + (q - algebraMap ℂ SSub c₂) := by
        rw [map_add]; ring
      rw [heq]
      exact Ideal.add_mem _ h₁ h₂
    · intro p q _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
      refine ⟨c₁ * c₂, ?_⟩
      have heq : p * q - algebraMap ℂ SSub (c₁ * c₂) =
          (p - algebraMap ℂ SSub c₁) * q + algebraMap ℂ SSub c₁ * (q - algebraMap ℂ SSub c₂) := by
        rw [map_mul]; ring
      rw [heq]
      exact Ideal.add_mem _ (Ideal.mul_mem_right q _ h₁) (Ideal.mul_mem_left _ _ h₂)
  obtain ⟨c, hc⟩ := hsp s
  have hspan0 : ∀ y ∈ Ideal.span (Set.range tGen),
      MvPolynomial.weightedHomogeneousComponent w4 0 y.1 = 0 := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i, rfl⟩
      exact ((MvPolynomial.mem_weightedHomogeneousSubmodule ℂ w4 1 _).mp (tGen_mem
        i)).weightedHomogeneousComponent_ne 0 (by decide)
    · simp
    · intro a b _ _ ha hb
      change MvPolynomial.weightedHomogeneousComponent w4 0 (a.1 + b.1) = 0
      rw [map_add, ha, hb, add_zero]
    · intro r a _ ha
      change MvPolynomial.weightedHomogeneousComponent w4 0 (r.1 * a.1) = 0
      rw [comp_mul_eq_sum, Finset.sum_range_one, Nat.sub_zero, ha, mul_zero]
  have hc0 : c = 0 := by
    have h1 := hspan0 _ hc
    change MvPolynomial.weightedHomogeneousComponent w4 0 (s.1 - MvPolynomial.C c) = 0 at h1
    rw [map_sub, hdeg0, zero_sub, neg_eq_zero] at h1
    have h2 : MvPolynomial.weightedHomogeneousComponent w4 0 (MvPolynomial.C c) =
      MvPolynomial.C c :=
      MvPolynomial.weightedHomogeneousComponent_eq_self
        ((MvPolynomial.mem_weightedHomogeneousSubmodule ℂ w4 0 _).mpr
          (MvPolynomial.isWeightedHomogeneous_C w4 c))
    rw [h2] at h1
    have := congr_arg MvPolynomial.constantCoeff h1
    simpa using this
  subst hc0
  simpa using hc

def covX : X.AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan 𝒮 tGen tGen_mem (fun _ => one_pos)
    irrelevant_𝒮_le_span_tGen

def phiURing : P3 ℂ →+* SSub := (MvPolynomial.aeval ![t0, t1, t3]).toRingHom
def phiVRing : P3 ℂ →+* SSub := (MvPolynomial.aeval ![t1, t2, t4]).toRingHom

lemma phiURing_val_hom {d : ℕ} {p : P3 ℂ} (hp : p ∈ PGr ℂ d) :
    (phiURing p).1 = u4 ^ d * MvPolynomial.aeval ![a4 * u4, a4 * v4, z4] p := by
  have h1 : SSub.val.comp (MvPolynomial.aeval ![t0, t1, t3]) =
      MvPolynomial.aeval ![T0, T1, T3] := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;> simp [t0, t1, t3]
  change (SSub.val.comp (MvPolynomial.aeval ![t0, t1, t3])) p = _
  rw [h1]
  have hp' : p.IsHomogeneous d := hp
  rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i : Fin 3, m i = d := by
    have hne : MvPolynomial.coeff m p ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hd : Finsupp.degree m = d := by
      by_contra h; exact hne (hp'.coeff_eq_zero h)
    change ∑ i ∈ m.support, m i = d at hd
    rw [← hd]
    exact (Finset.sum_subset (Finset.subset_univ _)
      (fun i _ hi => Finsupp.notMem_support_iff.mp hi)).symm
  simp only [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [Fin.sum_univ_three] at hdeg
  rw [← hdeg]
  simp only [T0, T1, T3, pow_add, mul_pow]
  ring

lemma phiVRing_val_hom {d : ℕ} {p : P3 ℂ} (hp : p ∈ PGr ℂ d) :
    (phiVRing p).1 = v4 ^ d * MvPolynomial.aeval ![a4 * u4, a4 * v4, z4] p := by
  have h1 : SSub.val.comp (MvPolynomial.aeval ![t1, t2, t4]) =
      MvPolynomial.aeval ![T1, T2, T4] := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;> simp [t1, t2, t4]
  change (SSub.val.comp (MvPolynomial.aeval ![t1, t2, t4])) p = _
  rw [h1]
  have hp' : p.IsHomogeneous d := hp
  rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i : Fin 3, m i = d := by
    have hne : MvPolynomial.coeff m p ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hd : Finsupp.degree m = d := by
      by_contra h; exact hne (hp'.coeff_eq_zero h)
    change ∑ i ∈ m.support, m i = d at hd
    rw [← hd]
    exact (Finset.sum_subset (Finset.subset_univ _)
      (fun i _ hi => Finsupp.notMem_support_iff.mp hi)).symm
  simp only [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [Fin.sum_univ_three] at hdeg
  rw [← hdeg]
  simp only [T1, T2, T4, pow_add, mul_pow]
  ring

lemma aeval_base_hom {d : ℕ} {p : P3 ℂ} (hp : p ∈ PGr ℂ d) :
    MvPolynomial.aeval ![a4 * u4, a4 * v4, z4] p ∈ 𝒲 d := by
  have hp' : p.IsHomogeneous d := hp
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hdeg : ∑ i : Fin 3, m i = d := by
    have hne : MvPolynomial.coeff m p ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hd : Finsupp.degree m = d := by
      by_contra h; exact hne (hp'.coeff_eq_zero h)
    change ∑ i ∈ m.support, m i = d at hd
    rw [← hd]
    exact (Finset.sum_subset (Finset.subset_univ _)
      (fun i _ hi => Finsupp.notMem_support_iff.mp hi)).symm
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
  simp only [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [Fin.sum_univ_three] at hdeg
  have ha : MvPolynomial.IsWeightedHomogeneous w4 a4 1 :=
    MvPolynomial.isWeightedHomogeneous_X ℂ w4 0
  have hz : MvPolynomial.IsWeightedHomogeneous w4 z4 1 :=
    MvPolynomial.isWeightedHomogeneous_X ℂ w4 1
  have hu : MvPolynomial.IsWeightedHomogeneous w4 u4 0 :=
    MvPolynomial.isWeightedHomogeneous_X ℂ w4 2
  have hv : MvPolynomial.IsWeightedHomogeneous w4 v4 0 :=
    MvPolynomial.isWeightedHomogeneous_X ℂ w4 3
  have h0 : MvPolynomial.IsWeightedHomogeneous w4 ((a4 * u4) ^ m 0) (m 0) := by
    simpa using (ha.mul hu).pow (m 0)
  have h1 : MvPolynomial.IsWeightedHomogeneous w4 ((a4 * v4) ^ m 1) (m 1) := by
    simpa using (ha.mul hv).pow (m 1)
  have h2 : MvPolynomial.IsWeightedHomogeneous w4 (z4 ^ m 2) (m 2) := by
    simpa using hz.pow (m 2)
  have hprod := (h0.mul h1).mul h2
  rw [hdeg] at hprod
  simpa using (MvPolynomial.isWeightedHomogeneous_C w4 _).mul hprod

def phiU : PGr ℂ →+*ᵍ 𝒮 where
  __ := phiURing
  map_mem {d} {p} hp := by
    change (phiURing p).1 ∈ 𝒲 d
    rw [phiURing_val_hom hp, MvPolynomial.mem_weightedHomogeneousSubmodule]
    have hu : MvPolynomial.IsWeightedHomogeneous w4 (u4 ^ d) 0 := by
      simpa [u4] using (MvPolynomial.isWeightedHomogeneous_X ℂ w4 2).pow d
    have hb : MvPolynomial.IsWeightedHomogeneous w4 (MvPolynomial.aeval ![a4 * u4, a4 * v4,
      z4] p) d :=
      (MvPolynomial.mem_weightedHomogeneousSubmodule ℂ w4 d _).mp (aeval_base_hom hp)
    simpa using hu.mul hb

def phiV : PGr ℂ →+*ᵍ 𝒮 where
  __ := phiVRing
  map_mem {d} {p} hp := by
    change (phiVRing p).1 ∈ 𝒲 d
    rw [phiVRing_val_hom hp, MvPolynomial.mem_weightedHomogeneousSubmodule]
    have hv : MvPolynomial.IsWeightedHomogeneous w4 (v4 ^ d) 0 := by
      simpa [v4] using (MvPolynomial.isWeightedHomogeneous_X ℂ w4 3).pow d
    have hb : MvPolynomial.IsWeightedHomogeneous w4 (MvPolynomial.aeval ![a4 * u4, a4 * v4,
      z4] p) d :=
      (MvPolynomial.mem_weightedHomogeneousSubmodule ℂ w4 d _).mp (aeval_base_hom hp)
    simpa using hv.mul hb

lemma u4_ne_zero : u4 ≠ 0 := MvPolynomial.X_ne_zero 2
lemma v4_ne_zero : v4 ≠ 0 := MvPolynomial.X_ne_zero 3
lemma a4_ne_zero : a4 ≠ 0 := MvPolynomial.X_ne_zero 0
lemma z4_ne_zero : z4 ≠ 0 := MvPolynomial.X_ne_zero 1

lemma algMapA4_ne_zero {x : A4} (hx : x ≠ 0) : algebraMap A4 (FractionRing A4) x ≠ 0 := by
  simpa only [map_zero] using (IsFractionRing.injective A4 (FractionRing A4)).ne_iff.mpr hx

def awayValRingHom (f : SSub) : HomogeneousLocalization.Away 𝒮 f →+* Localization.Away f where
  toFun := HomogeneousLocalization.val
  map_one' := HomogeneousLocalization.val_one
  map_mul' := HomogeneousLocalization.val_mul
  map_zero' := HomogeneousLocalization.val_zero
  map_add' := HomogeneousLocalization.val_add

def awayToFracA4 (f : SSub) (hf : f ≠ 0) :
    HomogeneousLocalization.Away 𝒮 f →+* FractionRing A4 :=
  (IsLocalization.lift (M := Submonoid.powers f)
    (g := (algebraMap A4 (FractionRing A4)).comp SSub.val.toRingHom)
    (fun ⟨_, k, hk⟩ => by
      subst hk
      rw [RingHom.comp_apply, isUnit_iff_ne_zero]
      exact algMapA4_ne_zero (fun h0 => pow_ne_zero k hf (Subtype.ext h0)))).comp
    (awayValRingHom f)

lemma awayToFracA4_mk (f : SSub) (hf : f ≠ 0) {d : ℕ} (a b : SSub)
    (ha : a ∈ 𝒮 d) (hb : b ∈ 𝒮 d) (hb_mem : b ∈ Submonoid.powers f) :
    awayToFracA4 f hf (HomogeneousLocalization.mk ⟨d, ⟨a, ha⟩, ⟨b, hb⟩, hb_mem⟩) =
      algebraMap A4 (FractionRing A4) a.1 / algebraMap A4 (FractionRing A4) b.1 := by
  have hb0 : algebraMap A4 (FractionRing A4) b.1 ≠ 0 := by
    obtain ⟨m, rfl⟩ := hb_mem
    exact algMapA4_ne_zero (fun h0 => pow_ne_zero m hf (Subtype.ext h0))
  change IsLocalization.lift _ (HomogeneousLocalization.val (HomogeneousLocalization.mk _)) = _
  rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  change algebraMap A4 (FractionRing A4) a.1 =
    algebraMap A4 (FractionRing A4) b.1 *
      (algebraMap A4 (FractionRing A4) a.1 / algebraMap A4 (FractionRing A4) b.1)
  exact (mul_div_cancel₀ _ hb0).symm

lemma awayToFracA4_awayMk (f : SSub) (hf : f ≠ 0) {d : ℕ} (hf_mem : f ∈ 𝒮 d)
    (n : ℕ) (a : SSub) (ha : a ∈ 𝒮 (n • d)) :
    awayToFracA4 f hf (HomogeneousLocalization.Away.mk 𝒮 hf_mem n a ha) =
      algebraMap A4 (FractionRing A4) a.1 / algebraMap A4 (FractionRing A4) (f ^ n).1 :=
  awayToFracA4_mk f hf a (f ^ n) ha (SetLike.pow_mem_graded n hf_mem) (⟨n,
    rfl⟩ : f ^ n ∈ Submonoid.powers f)

lemma awayToFracA4_injective (f : SSub) (hf : f ≠ 0) :
    Function.Injective (awayToFracA4 f hf) := by
  intro x y hxy
  apply HomogeneousLocalization.val_injective
  obtain ⟨⟨d₁, ⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩, ⟨m₁, hm₁⟩⟩, rfl⟩ := HomogeneousLocalization.mk_surjective x
  obtain ⟨⟨d₂, ⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩, ⟨m₂, hm₂⟩⟩, rfl⟩ := HomogeneousLocalization.mk_surjective y
  change f ^ m₁ = b₁ at hm₁
  change f ^ m₂ = b₂ at hm₂
  rw [awayToFracA4_mk f hf a₁ b₁ ha₁ hb₁ ⟨m₁, hm₁⟩,
    awayToFracA4_mk f hf a₂ b₂ ha₂ hb₂ ⟨m₂, hm₂⟩] at hxy
  have hb1 : algebraMap A4 (FractionRing A4) b₁.1 ≠ 0 := by
    have : b₁ ≠ 0 := by rw [← hm₁]; exact pow_ne_zero m₁ hf
    exact algMapA4_ne_zero (fun h => this (Subtype.ext h))
  have hb2 : algebraMap A4 (FractionRing A4) b₂.1 ≠ 0 := by
    have : b₂ ≠ 0 := by rw [← hm₂]; exact pow_ne_zero m₂ hf
    exact algMapA4_ne_zero (fun h => this (Subtype.ext h))
  have hcross : algebraMap A4 (FractionRing A4) (a₁.1 * b₂.1) =
      algebraMap A4 (FractionRing A4) (a₂.1 * b₁.1) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hb1 hb2).mp hxy
  have hcrossA : a₁ * b₂ = a₂ * b₁ :=
    Subtype.ext (IsFractionRing.injective A4 (FractionRing A4) hcross)
  simp only [HomogeneousLocalization.val_mk]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simpa [mul_comm] using hcrossA⟩

lemma awayToFracA4_awayMap (f : SSub) (hf : f ≠ 0) {d : ℕ} {g : SSub} (hg : g ∈ 𝒮 d)
    {x : SSub} (hx : x = f * g) (hx0 : x ≠ 0) (z : HomogeneousLocalization.Away 𝒮 f) :
    awayToFracA4 x hx0 (HomogeneousLocalization.awayMap 𝒮 hg hx z) = awayToFracA4 f hf z := by
  obtain ⟨⟨dz, ⟨a, ha⟩, ⟨b, hb⟩, ⟨m, hm⟩⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
  change f ^ m = b at hm
  subst hm
  have hfg : g ≠ 0 := fun h0 => hx0 (by rw [hx, h0, mul_zero])
  rw [awayToFracA4_mk f hf a (f ^ m) ha hb (⟨m, rfl⟩ : f ^ m ∈ Submonoid.powers f)]
  have h2 : awayToFracA4 x hx0 (HomogeneousLocalization.awayMap 𝒮 hg hx
      (HomogeneousLocalization.mk ⟨dz, ⟨a, ha⟩, ⟨f ^ m, hb⟩, (⟨m,
        rfl⟩ : f ^ m ∈ Submonoid.powers f)⟩)) =
      algebraMap A4 (FractionRing A4) (a * g ^ m).1 / algebraMap A4 (FractionRing A4) (f ^ m *
        g ^ m).1 := by
    have hbg : algebraMap A4 (FractionRing A4) (f ^ m * g ^ m).1 ≠ 0 :=
      algMapA4_ne_zero (fun h => mul_ne_zero (pow_ne_zero m hf) (pow_ne_zero m hfg) (Subtype.ext h))
    have hden : x ^ m = f ^ m * g ^ m := by rw [hx, mul_pow]
    change IsLocalization.lift _ (HomogeneousLocalization.val _) = _
    rw [HomogeneousLocalization.val_awayMap_mk, Localization.mk_eq_mk',
      IsLocalization.lift_mk'_spec]
    change algebraMap A4 (FractionRing A4) (a * g ^ m).1 =
      algebraMap A4 (FractionRing A4) (x ^ m).1 *
        (algebraMap A4 (FractionRing A4) (a * g ^ m).1 / algebraMap A4 (FractionRing A4) (f ^ m *
          g ^ m).1)
    rw [hden]
    exact (mul_div_cancel₀ _ hbg).symm
  rw [h2]
  have hgm : algebraMap A4 (FractionRing A4) (g ^ m).1 ≠ 0 :=
    algMapA4_ne_zero (fun h => pow_ne_zero m hfg (Subtype.ext h))
  simp only [Subalgebra.coe_mul, map_mul]
  exact mul_div_mul_right _ _ hgm

lemma awayToFracA4_map_phiU_mk {s : P3 ℂ} {d : ℕ} (hs : s ∈ PGr ℂ d) (hfs : phiU s ≠ 0)
    (n : ℕ) (a : P3 ℂ) (ha : a ∈ PGr ℂ (n • d)) :
    awayToFracA4 (phiU s) hfs
      (HomogeneousLocalization.Away.map phiU s (HomogeneousLocalization.Away.mk (PGr ℂ) hs n a
        ha)) =
    algebraMap A4 (FractionRing A4) (MvPolynomial.aeval ![a4 * u4, a4 * v4, z4] a) /
      algebraMap A4 (FractionRing A4) (MvPolynomial.aeval ![a4 * u4, a4 * v4, z4] s) ^ n := by
  rw [HomogeneousLocalization.Away.map_mk,
    awayToFracA4_awayMk (phiU s) hfs (phiU.map_mem hs) n (phiU a) (phiU.map_mem ha)]
  have ha' : a ∈ PGr ℂ (n * d) := by simpa [smul_eq_mul] using ha
  have h1 : (phiU a).1 = u4 ^ (n * d) * MvPolynomial.aeval ![a4 * u4, a4 * v4, z4] a :=
    phiURing_val_hom ha'
  have h2 : (phiU s ^ n).1 = u4 ^ (n * d) * (MvPolynomial.aeval ![a4 * u4, a4 * v4, z4] s) ^ n := by
    rw [Subalgebra.coe_pow]
    change (phiURing s).1 ^ n = _
    rw [phiURing_val_hom hs, mul_pow, ← pow_mul, mul_comm d n]
  rw [h1, h2, map_mul, map_mul, map_pow, map_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (algMapA4_ne_zero u4_ne_zero))

lemma awayToFracA4_map_phiV_mk {s : P3 ℂ} {d : ℕ} (hs : s ∈ PGr ℂ d) (hfs : phiV s ≠ 0)
    (n : ℕ) (a : P3 ℂ) (ha : a ∈ PGr ℂ (n • d)) :
    awayToFracA4 (phiV s) hfs
      (HomogeneousLocalization.Away.map phiV s (HomogeneousLocalization.Away.mk (PGr ℂ) hs n a
        ha)) =
    algebraMap A4 (FractionRing A4) (MvPolynomial.aeval ![a4 * u4, a4 * v4, z4] a) /
      algebraMap A4 (FractionRing A4) (MvPolynomial.aeval ![a4 * u4, a4 * v4, z4] s) ^ n := by
  rw [HomogeneousLocalization.Away.map_mk,
    awayToFracA4_awayMk (phiV s) hfs (phiV.map_mem hs) n (phiV a) (phiV.map_mem ha)]
  have ha' : a ∈ PGr ℂ (n * d) := by simpa [smul_eq_mul] using ha
  have h1 : (phiV a).1 = v4 ^ (n * d) * MvPolynomial.aeval ![a4 * u4, a4 * v4, z4] a :=
    phiVRing_val_hom ha'
  have h2 : (phiV s ^ n).1 = v4 ^ (n * d) * (MvPolynomial.aeval ![a4 * u4, a4 * v4, z4] s) ^ n := by
    rw [Subalgebra.coe_pow]
    change (phiVRing s).1 ^ n = _
    rw [phiVRing_val_hom hs, mul_pow, ← pow_mul, mul_comm d n]
  rw [h1, h2, map_mul, map_mul, map_pow, map_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (algMapA4_ne_zero v4_ne_zero))

-- The 5 chart maps of piX : X ⟶ P2
def piChartTarget : Fin 5 → P3 ℂ :=
  ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 2]

lemma piChartTarget_mem (i : Fin 5) : piChartTarget i ∈ PGr ℂ 1 := by
  fin_cases i <;> exact MvPolynomial.isHomogeneous_X ℂ _

def piChartPhi (i : Fin 5) : PGr ℂ →+*ᵍ 𝒮 :=
  match i with
  | 0 => phiU
  | 1 => phiU
  | 2 => phiV
  | 3 => phiU
  | 4 => phiV

lemma piChartPhi_target (i : Fin 5) : piChartPhi i (piChartTarget i) = tGen i := by
  fin_cases i <;> apply Subtype.ext <;> simp [piChartPhi, piChartTarget, phiU, phiV, phiURing,
    phiVRing, tGen]

def awayCast {f g : SSub} (h : f = g) :
    HomogeneousLocalization.Away 𝒮 f ≃+* HomogeneousLocalization.Away 𝒮 g :=
  h ▸ RingEquiv.refl _

lemma awayToFracA4_awayCast {f g : SSub} (h : f = g) (hf : f ≠ 0) (hg : g ≠ 0)
    (z : HomogeneousLocalization.Away 𝒮 f) :
    awayToFracA4 g hg ((awayCast h).toRingHom z) = awayToFracA4 f hf z := by
  subst h; rfl

def piChartRing (i : Fin 5) :
    HomogeneousLocalization.Away (PGr ℂ) (piChartTarget i) →+*
      HomogeneousLocalization.Away 𝒮 (tGen i) :=
  (awayCast (piChartPhi_target i)).toRingHom.comp
    (HomogeneousLocalization.Away.map (piChartPhi i) (piChartTarget i))

def piChartHom (i : Fin 5) : Spec (.of (HomogeneousLocalization.Away 𝒮 (tGen i))) ⟶ P2 :=
  Spec.map (CommRingCat.ofHom (piChartRing i)) ≫
    Proj.awayι (PGr ℂ) (piChartTarget i) (piChartTarget_mem i) one_pos

lemma piChartHom_over (i : Fin 5) :
    piChartHom i ≫ (P2 ↘ S₀) = Proj.awayι 𝒮 (tGen i) (tGen_mem i) one_pos ≫ (X ↘ S₀) := by
  change (Spec.map (CommRingCat.ofHom (piChartRing i)) ≫
      Proj.awayι (PGr ℂ) (piChartTarget i) (piChartTarget_mem i) one_pos) ≫
      (Proj.toSpecZero (PGr ℂ) ≫ Spec.map (CommRingCat.ofHom (isoP0 ℂ).toRingHom)) =
    Proj.awayι 𝒮 (tGen i) (tGen_mem i) one_pos ≫
      (Proj.toSpecZero 𝒮 ≫ Spec.map isoS0Hom)
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  apply awayToFracA4_injective (tGen i) (tGen_ne_zero i)
  change awayToFracA4 (tGen i) (tGen_ne_zero i)
      ((awayCast (piChartPhi_target i)).toRingHom
        (HomogeneousLocalization.Away.map (piChartPhi i) (piChartTarget i)
          (HomogeneousLocalization.fromZeroRingHom (PGr ℂ) (Submonoid.powers (piChartTarget i))
            ((isoP0 ℂ).toRingHom c)))) =
    awayToFracA4 (tGen i) (tGen_ne_zero i)
      (HomogeneousLocalization.fromZeroRingHom 𝒮 (Submonoid.powers (tGen i)) (isoS0 c))
  rw [awayToFracA4_awayCast (piChartPhi_target i)
    (by rw [piChartPhi_target i]; exact tGen_ne_zero i) (tGen_ne_zero i)]
  have hP0 : MvPolynomial.C c ∈ PGr ℂ (0 • 1) := by
    rw [zero_smul]
    exact MvPolynomial.isHomogeneous_C (Fin 3) c
  have h1 : HomogeneousLocalization.fromZeroRingHom (PGr ℂ) (Submonoid.powers (piChartTarget i))
      ((isoP0 ℂ).toRingHom c) =
      HomogeneousLocalization.Away.mk (PGr ℂ) (piChartTarget_mem i) 0 (MvPolynomial.C c) hP0 := by
    apply HomogeneousLocalization.val_injective
    change (HomogeneousLocalization.mk _).val = _
    rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.Away.val_mk]
    simp [isoP0]
  have hc0 : (⟨algebraMap ℂ A4 c, Subalgebra.algebraMap_mem SSub c⟩ : SSub) ∈ 𝒮 (0 • 1) := by
    rw [zero_smul]
    change MvPolynomial.C c ∈ 𝒲 0
    rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
    exact MvPolynomial.isWeightedHomogeneous_C w4 c
  have h2 : HomogeneousLocalization.fromZeroRingHom 𝒮 (Submonoid.powers (tGen i)) (isoS0 c) =
      HomogeneousLocalization.Away.mk 𝒮 (tGen_mem i) 0
        ⟨algebraMap ℂ A4 c, Subalgebra.algebraMap_mem SSub c⟩ hc0 := by
    apply HomogeneousLocalization.val_injective
    change (HomogeneousLocalization.mk _).val = _
    rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.Away.val_mk]
    simp [isoS0]
  rw [h1, h2]
  have hrhs : awayToFracA4 (tGen i) (tGen_ne_zero i)
      (HomogeneousLocalization.Away.mk 𝒮 (tGen_mem i) 0
        ⟨algebraMap ℂ A4 c, Subalgebra.algebraMap_mem SSub c⟩ hc0) =
      algebraMap A4 (FractionRing A4) (MvPolynomial.C c) := by
    rw [awayToFracA4_awayMk (tGen i) (tGen_ne_zero i) (tGen_mem i) 0 _ hc0]
    simp
  rw [hrhs]
  fin_cases i
  · exact (awayToFracA4_map_phiU_mk (piChartTarget_mem 0)
      (by rw [show phiU (piChartTarget 0) = tGen 0 from piChartPhi_target 0]; exact tGen_ne_zero 0)
      0 (MvPolynomial.C c) hP0).trans (by simp)
  · exact (awayToFracA4_map_phiU_mk (piChartTarget_mem 1)
      (by rw [show phiU (piChartTarget 1) = tGen 1 from piChartPhi_target 1]; exact tGen_ne_zero 1)
      0 (MvPolynomial.C c) hP0).trans (by simp)
  · exact (awayToFracA4_map_phiV_mk (piChartTarget_mem 2)
      (by rw [show phiV (piChartTarget 2) = tGen 2 from piChartPhi_target 2]; exact tGen_ne_zero 2)
      0 (MvPolynomial.C c) hP0).trans (by simp)
  · exact (awayToFracA4_map_phiU_mk (piChartTarget_mem 3)
      (by rw [show phiU (piChartTarget 3) = tGen 3 from piChartPhi_target 3]; exact tGen_ne_zero 3)
      0 (MvPolynomial.C c) hP0).trans (by simp)
  · exact (awayToFracA4_map_phiV_mk (piChartTarget_mem 4)
      (by rw [show phiV (piChartTarget 4) = tGen 4 from piChartPhi_target 4]; exact tGen_ne_zero 4)
      0 (MvPolynomial.C c) hP0).trans (by simp)

lemma t0_mem : t0 ∈ 𝒮 1 := T0_hom
lemma t1_mem : t1 ∈ 𝒮 1 := T1_hom
lemma t2_mem : t2 ∈ 𝒮 1 := T2_hom
lemma t3_mem : t3 ∈ 𝒮 1 := T3_hom
lemma t4_mem : t4 ∈ 𝒮 1 := T4_hom

def tAll : SSub := t0 * t1 * t2 * t3 * t4
def xyzP3 : P3 ℂ := MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2

lemma tAll_mem : tAll ∈ 𝒮 5 := by
  have h01 : t0 * t1 ∈ 𝒮 (1 + 1) := SetLike.mul_mem_graded t0_mem t1_mem
  have h012 : t0 * t1 * t2 ∈ 𝒮 (1 + 1 + 1) := SetLike.mul_mem_graded h01 t2_mem
  have h0123 : t0 * t1 * t2 * t3 ∈ 𝒮 (1 + 1 + 1 + 1) := SetLike.mul_mem_graded h012 t3_mem
  exact SetLike.mul_mem_graded h0123 t4_mem

lemma tAll_ne_zero : tAll ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
  · exact tGen_ne_zero 0
  · exact tGen_ne_zero 1
  · exact tGen_ne_zero 2
  · exact tGen_ne_zero 3
  · exact tGen_ne_zero 4

lemma xyzP3_mem : xyzP3 ∈ PGr ℂ 3 := by
  exact ((MvPolynomial.isHomogeneous_X ℂ 0).mul (MvPolynomial.isHomogeneous_X ℂ 1)).mul
    (MvPolynomial.isHomogeneous_X ℂ 2)

lemma tGen_mul_dvd_tAll (i j : Fin 5) :
    ∃ (d : ℕ) (r : SSub), r ∈ 𝒮 d ∧ tAll * tAll = (tGen i * tGen j) * r := by
  have h1 : ∀ k : Fin 5, ∃ r : SSub, r ∈ 𝒮 4 ∧ tAll = tGen k * r := by
    intro k
    fin_cases k
    · refine ⟨t1 * t2 * t3 * t4, ?_, by simp [tAll, tGen]; ring⟩
      exact SetLike.mul_mem_graded (SetLike.mul_mem_graded (SetLike.mul_mem_graded t1_mem t2_mem)
        t3_mem) t4_mem
    · refine ⟨t0 * t2 * t3 * t4, ?_, by simp [tAll, tGen]; ring⟩
      exact SetLike.mul_mem_graded (SetLike.mul_mem_graded (SetLike.mul_mem_graded t0_mem t2_mem)
        t3_mem) t4_mem
    · refine ⟨t0 * t1 * t3 * t4, ?_, by simp [tAll, tGen]; ring⟩
      exact SetLike.mul_mem_graded (SetLike.mul_mem_graded (SetLike.mul_mem_graded t0_mem t1_mem)
        t3_mem) t4_mem
    · refine ⟨t0 * t1 * t2 * t4, ?_, by simp [tAll, tGen]; ring⟩
      exact SetLike.mul_mem_graded (SetLike.mul_mem_graded (SetLike.mul_mem_graded t0_mem t1_mem)
        t2_mem) t4_mem
    · refine ⟨t0 * t1 * t2 * t3, ?_, by simp [tAll, tGen]; ring⟩
      exact SetLike.mul_mem_graded (SetLike.mul_mem_graded (SetLike.mul_mem_graded t0_mem t1_mem)
        t2_mem) t3_mem
  obtain ⟨ri, hri, hi⟩ := h1 i
  obtain ⟨rj, hrj, hj⟩ := h1 j
  refine ⟨8, ri * rj, SetLike.mul_mem_graded hri hrj, ?_⟩
  calc tAll * tAll = (tGen i * ri) * (tGen j * rj) := by rw [← hi, ← hj]
    _ = tGen i * tGen j * (ri * rj) := by ring

lemma piChartTarget_dvd_xyzP3 (i : Fin 5) :
    ∃ r : P3 ℂ, r ∈ PGr ℂ 2 ∧ xyzP3 = piChartTarget i * r := by
  fin_cases i
  · exact ⟨MvPolynomial.X 1 * MvPolynomial.X 2,
      (MvPolynomial.isHomogeneous_X ℂ 1).mul (MvPolynomial.isHomogeneous_X ℂ 2),
      by simp [xyzP3, piChartTarget]; ring⟩
  · exact ⟨MvPolynomial.X 0 * MvPolynomial.X 2,
      (MvPolynomial.isHomogeneous_X ℂ 0).mul (MvPolynomial.isHomogeneous_X ℂ 2),
      by simp [xyzP3, piChartTarget]; ring⟩
  · exact ⟨MvPolynomial.X 0 * MvPolynomial.X 2,
      (MvPolynomial.isHomogeneous_X ℂ 0).mul (MvPolynomial.isHomogeneous_X ℂ 2),
      by simp [xyzP3, piChartTarget]; ring⟩
  · exact ⟨MvPolynomial.X 0 * MvPolynomial.X 1,
      (MvPolynomial.isHomogeneous_X ℂ 0).mul (MvPolynomial.isHomogeneous_X ℂ 1),
      by simp [xyzP3, piChartTarget]; ring⟩
  · exact ⟨MvPolynomial.X 0 * MvPolynomial.X 1,
      (MvPolynomial.isHomogeneous_X ℂ 0).mul (MvPolynomial.isHomogeneous_X ℂ 1),
      by simp [xyzP3, piChartTarget]; ring⟩

lemma phiU_xyz_dvd_tAll2 :
    ∃ r : SSub, r ∈ 𝒮 7 ∧ tAll * tAll = phiU xyzP3 * r := by
  have hphi : phiU xyzP3 = t0 * t1 * t3 := by
    apply Subtype.ext
    simp [phiU, phiURing, xyzP3]
  refine ⟨t2 * t4 * tAll, ?_, ?_⟩
  · exact SetLike.mul_mem_graded (SetLike.mul_mem_graded t2_mem t4_mem) tAll_mem
  · rw [hphi]; simp only [tAll]; ring

lemma phiV_xyz_dvd_tAll2 :
    ∃ r : SSub, r ∈ 𝒮 7 ∧ tAll * tAll = phiV xyzP3 * r := by
  have hphi : phiV xyzP3 = t1 * t2 * t4 := by
    apply Subtype.ext
    simp [phiV, phiVRing, xyzP3]
  refine ⟨t0 * t3 * tAll, ?_, ?_⟩
  · exact SetLike.mul_mem_graded (SetLike.mul_mem_graded t0_mem t3_mem) tAll_mem
  · rw [hphi]; simp only [tAll]; ring

def commonAllRing :
    HomogeneousLocalization.Away (PGr ℂ) xyzP3 →+*
      HomogeneousLocalization.Away 𝒮 (tAll * tAll) :=
  (HomogeneousLocalization.awayMap 𝒮 phiU_xyz_dvd_tAll2.choose_spec.1
    phiU_xyz_dvd_tAll2.choose_spec.2).comp
    (HomogeneousLocalization.Away.map phiU xyzP3)

def commonAllHom : Spec (.of (HomogeneousLocalization.Away 𝒮 (tAll * tAll))) ⟶ P2 :=
  Spec.map (CommRingCat.ofHom commonAllRing) ≫
    Proj.awayι (PGr ℂ) xyzP3 xyzP3_mem (by decide)

lemma piChartHom_comp_tAll (i : Fin 5) {d : ℕ} {r : SSub} (hr : r ∈ 𝒮 d)
    (heq : tAll * tAll = tGen i * r) :
    Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒮 hr heq)) ≫ piChartHom i =
      commonAllHom := by
  obtain ⟨rP, hrP, hxyz⟩ := piChartTarget_dvd_xyzP3 i
  have hawayP : Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap (PGr ℂ) hrP hxyz)) ≫
      Proj.awayι (PGr ℂ) (piChartTarget i) (piChartTarget_mem i) one_pos =
      Proj.awayι (PGr ℂ) xyzP3 xyzP3_mem (by decide) :=
    Proj.SpecMap_awayMap_awayι (PGr ℂ) (piChartTarget_mem i) one_pos hrP hxyz
  have hphi_dvd : ∃ rS : SSub, rS ∈ 𝒮 7 ∧ tAll * tAll = piChartPhi i xyzP3 * rS := by
    fin_cases i
    · exact phiU_xyz_dvd_tAll2
    · exact phiU_xyz_dvd_tAll2
    · exact phiV_xyz_dvd_tAll2
    · exact phiU_xyz_dvd_tAll2
    · exact phiV_xyz_dvd_tAll2
  obtain ⟨rS, hrS, heqS⟩ := hphi_dvd
  let rhsRing : HomogeneousLocalization.Away (PGr ℂ) xyzP3 →+*
      HomogeneousLocalization.Away 𝒮 (tAll * tAll) :=
    (HomogeneousLocalization.awayMap 𝒮 hrS heqS).comp
      (HomogeneousLocalization.Away.map (piChartPhi i) xyzP3)
  have hcomm : rhsRing.comp (HomogeneousLocalization.awayMap (PGr ℂ) hrP hxyz) =
      (HomogeneousLocalization.awayMap 𝒮 hr heq).comp (piChartRing i) := by
    refine RingHom.ext fun z => ?_
    apply awayToFracA4_injective (tAll * tAll) (mul_ne_zero tAll_ne_zero tAll_ne_zero)
    obtain ⟨m, a, ha, rfl⟩ :=
      HomogeneousLocalization.Away.mk_surjective (PGr ℂ) (piChartTarget_mem i) z
    simp only [RingHom.comp_apply, rhsRing, piChartRing]
    rw [awayToFracA4_awayMap (piChartPhi i xyzP3)
        (fun h0 => mul_ne_zero tAll_ne_zero tAll_ne_zero (by rw [heqS, h0, zero_mul])) hrS heqS,
      awayToFracA4_awayMap (tGen i) (tGen_ne_zero i) hr heq,
      awayToFracA4_awayCast (piChartPhi_target i)
        (by rw [piChartPhi_target i]; exact tGen_ne_zero i) (tGen_ne_zero i)]
    have hmk : HomogeneousLocalization.awayMap (PGr ℂ) hrP hxyz
        (HomogeneousLocalization.Away.mk (PGr ℂ) (piChartTarget_mem i) m a ha) =
        HomogeneousLocalization.Away.mk (PGr ℂ) xyzP3_mem m (a * rP ^ m)
          (by
            have h1 := SetLike.mul_mem_graded ha (SetLike.pow_mem_graded m hrP)
            convert h1 using 2; simp [smul_eq_mul]; ring) := by
      apply HomogeneousLocalization.val_injective
      simp [HomogeneousLocalization.Away.val_mk, hxyz, mul_pow]
    rw [hmk]
    have hfrac : ∀ (f : PGr ℂ →+*ᵍ 𝒮), (f = phiU ∨ f = phiV) →
        ∀ (s : P3 ℂ) (ds : ℕ) (hs : s ∈ PGr ℂ ds) (hfs : f s ≠ 0) (n : ℕ) (b : P3 ℂ)
          (hb : b ∈ PGr ℂ (n • ds)),
        awayToFracA4 (f s) hfs
          (HomogeneousLocalization.Away.map f s (HomogeneousLocalization.Away.mk (PGr ℂ) hs n b
            hb)) =
        algebraMap A4 (FractionRing A4) (MvPolynomial.aeval ![a4 * u4, a4 * v4, z4] b) /
          algebraMap A4 (FractionRing A4) (MvPolynomial.aeval ![a4 * u4, a4 * v4, z4] s) ^ n := by
      intro f hf s ds hs hfs n b hb
      rcases hf with rfl | rfl
      · exact awayToFracA4_map_phiU_mk hs hfs n b hb
      · exact awayToFracA4_map_phiV_mk hs hfs n b hb
    have hfi : piChartPhi i = phiU ∨ piChartPhi i = phiV := by
      fin_cases i <;> simp [piChartPhi]
    rw [hfrac _ hfi xyzP3 3 xyzP3_mem _ m (a * rP ^ m) _,
      hfrac _ hfi (piChartTarget i) 1 (piChartTarget_mem i) _ m a ha]
    have hrP0 : algebraMap A4 (FractionRing A4) (MvPolynomial.aeval ![a4 * u4, a4 * v4,
      z4] rP) ^ m ≠ 0 := by
      intro h0
      have hxyz0 : algebraMap A4 (FractionRing A4) (MvPolynomial.aeval ![a4 * u4, a4 * v4,
        z4] xyzP3) ^ m = 0 := by
        rw [hxyz, map_mul, map_mul, mul_pow, h0, mul_zero]
      have hne : MvPolynomial.aeval ![a4 * u4, a4 * v4, z4] xyzP3 ≠ 0 := by
        simp only [xyzP3, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero a4_ne_zero u4_ne_zero)
          (mul_ne_zero a4_ne_zero v4_ne_zero)) z4_ne_zero
      exact pow_ne_zero m (algMapA4_ne_zero hne) hxyz0
    simp only [map_mul, map_pow, hxyz, mul_pow]
    exact mul_div_mul_right _ _ hrP0
  have heqCommon : rhsRing = commonAllRing := by
    refine RingHom.ext fun z => ?_
    apply awayToFracA4_injective (tAll * tAll) (mul_ne_zero tAll_ne_zero tAll_ne_zero)
    obtain ⟨m, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (PGr ℂ) xyzP3_mem z
    simp only [rhsRing, commonAllRing, RingHom.comp_apply]
    have hphiU_ne : phiU xyzP3 ≠ 0 := fun h0 => by
      obtain ⟨rU, _, hrU⟩ := phiU_xyz_dvd_tAll2
      exact mul_ne_zero tAll_ne_zero tAll_ne_zero (by rw [hrU, h0, zero_mul])
    have hphiI_ne : piChartPhi i xyzP3 ≠ 0 := fun h0 =>
      mul_ne_zero tAll_ne_zero tAll_ne_zero (by rw [heqS, h0, zero_mul])
    rw [awayToFracA4_awayMap (piChartPhi i xyzP3) hphiI_ne hrS heqS,
      awayToFracA4_awayMap (phiU xyzP3) hphiU_ne
        phiU_xyz_dvd_tAll2.choose_spec.1 phiU_xyz_dvd_tAll2.choose_spec.2]
    have hphiV_ne : phiV xyzP3 ≠ 0 := fun h0 => by
      obtain ⟨rV, _, hrV⟩ := phiV_xyz_dvd_tAll2
      exact mul_ne_zero tAll_ne_zero tAll_ne_zero (by rw [hrV, h0, zero_mul])
    fin_cases i
    · rfl
    · rfl
    · change awayToFracA4 (phiV xyzP3) hphiV_ne
          (HomogeneousLocalization.Away.map phiV xyzP3
            (HomogeneousLocalization.Away.mk (PGr ℂ) xyzP3_mem m a ha)) =
        awayToFracA4 (phiU xyzP3) hphiU_ne
          (HomogeneousLocalization.Away.map phiU xyzP3
            (HomogeneousLocalization.Away.mk (PGr ℂ) xyzP3_mem m a ha))
      rw [awayToFracA4_map_phiV_mk xyzP3_mem hphiV_ne m a ha,
        awayToFracA4_map_phiU_mk xyzP3_mem hphiU_ne m a ha]
    · rfl
    · change awayToFracA4 (phiV xyzP3) hphiV_ne
          (HomogeneousLocalization.Away.map phiV xyzP3
            (HomogeneousLocalization.Away.mk (PGr ℂ) xyzP3_mem m a ha)) =
        awayToFracA4 (phiU xyzP3) hphiU_ne
          (HomogeneousLocalization.Away.map phiU xyzP3
            (HomogeneousLocalization.Away.mk (PGr ℂ) xyzP3_mem m a ha))
      rw [awayToFracA4_map_phiV_mk xyzP3_mem hphiV_ne m a ha,
        awayToFracA4_map_phiU_mk xyzP3_mem hphiU_ne m a ha]
  change Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒮 hr heq)) ≫
      (Spec.map (CommRingCat.ofHom (piChartRing i)) ≫
        Proj.awayι (PGr ℂ) (piChartTarget i) (piChartTarget_mem i) one_pos) =
    Spec.map (CommRingCat.ofHom commonAllRing) ≫
      Proj.awayι (PGr ℂ) xyzP3 xyzP3_mem (by decide)
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hcomm,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hawayP, heqCommon]

lemma isDominant_Spec_map_of_injective {R S : Type} [CommRing R] [CommRing S] [IsDomain R]
  [IsDomain S]
    (φ : R →+* S) (hφ : Function.Injective φ) :
    IsDominant (Spec.map (CommRingCat.ofHom φ)) := by
  rw [isDominant_iff, DenseRange, dense_iff_inter_open]
  intro U hU ⟨x, hx⟩
  obtain ⟨_, ⟨r, rfl⟩, hrx, hrU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hU x hx
  have hr0 : r ≠ 0 := by
    intro h0; subst h0; exact hrx (zero_mem _)
  let botS : PrimeSpectrum S := ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨Spec.map (CommRingCat.ofHom φ) botS, hrU ?_, ⟨botS, rfl⟩⟩
  change r ∉ Ideal.comap φ ⊥
  rw [Ideal.mem_comap, Ideal.mem_bot]
  exact fun h0 => hr0 (hφ (by simpa using h0))

lemma piChartHom_glue_compat (i j : Fin 5) :
    pullback.fst (Proj.awayι 𝒮 (tGen i) (tGen_mem i) one_pos)
        (Proj.awayι 𝒮 (tGen j) (tGen_mem j) one_pos) ≫ piChartHom i =
      pullback.snd (Proj.awayι 𝒮 (tGen i) (tGen_mem i) one_pos)
        (Proj.awayι 𝒮 (tGen j) (tGen_mem j) one_pos) ≫ piChartHom j := by
  let fi := Proj.awayι 𝒮 (tGen i) (tGen_mem i) one_pos
  let fj := Proj.awayι 𝒮 (tGen j) (tGen_mem j) one_pos
  let W := pullback fi fj
  have hred : IsReduced W :=
    isReduced_of_isOpenImmersion (pullback.fst fi fj ≫ fi)
  have hover : (pullback.fst fi fj ≫ piChartHom i) ≫ (P2 ↘ S₀) =
      (pullback.snd fi fj ≫ piChartHom j) ≫ (P2 ↘ S₀) := by
    rw [Category.assoc, piChartHom_over, Category.assoc, piChartHom_over,
      ← Category.assoc, pullback.condition, Category.assoc]
  obtain ⟨d, r, hr, htr⟩ := tGen_mul_dvd_tAll i j
  let e := Proj.pullbackAwayιIso 𝒮 (tGen_mem i) one_pos (tGen_mem j) one_pos rfl
  let jAll : Spec (.of (HomogeneousLocalization.Away 𝒮 (tAll * tAll))) ⟶ W :=
    Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒮 hr htr)) ≫ e.inv
  have hdom : IsDominant jAll := by
    have : IsDomain (HomogeneousLocalization.Away 𝒮 (tGen i * tGen j)) :=
      (awayToFracA4_injective _ (mul_ne_zero (tGen_ne_zero i) (tGen_ne_zero j))).isDomain _
    have : IsDomain (HomogeneousLocalization.Away 𝒮 (tAll * tAll)) :=
      (awayToFracA4_injective _ (mul_ne_zero tAll_ne_zero tAll_ne_zero)).isDomain _
    have hinj : Function.Injective (HomogeneousLocalization.awayMap 𝒮 hr htr) := by
      intro x y hxy
      apply awayToFracA4_injective (tGen i * tGen j) (mul_ne_zero (tGen_ne_zero i) (tGen_ne_zero j))
      rw [← awayToFracA4_awayMap _ _ hr htr (mul_ne_zero tAll_ne_zero tAll_ne_zero) x,
        ← awayToFracA4_awayMap _ _ hr htr (mul_ne_zero tAll_ne_zero tAll_ne_zero) y, hxy]
    have : IsDominant (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒮 hr htr))) :=
      isDominant_Spec_map_of_injective _ hinj
    infer_instance
  refine ext_of_isDominant_of_isSeparated (P2 ↘ S₀) hover jAll ?_
  have hfst : jAll ≫ pullback.fst fi fj =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒮
        (SetLike.mul_mem_graded (tGen_mem j) hr) (by rw [htr]; ring))) := by
    dsimp only [jAll, e, fi, fj]
    rw [Category.assoc, Proj.pullbackAwayιIso_inv_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    refine RingHom.ext fun z => ?_
    apply awayToFracA4_injective (tAll * tAll) (mul_ne_zero tAll_ne_zero tAll_ne_zero)
    simp only [RingHom.comp_apply]
    rw [awayToFracA4_awayMap (tGen i *
      tGen j) (mul_ne_zero (tGen_ne_zero i) (tGen_ne_zero j)) hr htr,
      awayToFracA4_awayMap (tGen i) (tGen_ne_zero i) (tGen_mem j) rfl,
      awayToFracA4_awayMap (tGen i) (tGen_ne_zero i) (SetLike.mul_mem_graded (tGen_mem j) hr) _]
  have hsnd : jAll ≫ pullback.snd fi fj =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒮
        (SetLike.mul_mem_graded (tGen_mem i) hr) (by rw [htr]; ring))) := by
    dsimp only [jAll, e, fi, fj]
    rw [Category.assoc, Proj.pullbackAwayιIso_inv_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    refine RingHom.ext fun z => ?_
    apply awayToFracA4_injective (tAll * tAll) (mul_ne_zero tAll_ne_zero tAll_ne_zero)
    simp only [RingHom.comp_apply]
    rw [awayToFracA4_awayMap (tGen i *
      tGen j) (mul_ne_zero (tGen_ne_zero i) (tGen_ne_zero j)) hr htr,
      awayToFracA4_awayMap (tGen j) (tGen_ne_zero j) (tGen_mem i) (mul_comm _ _),
      awayToFracA4_awayMap (tGen j) (tGen_ne_zero j) (SetLike.mul_mem_graded (tGen_mem i) hr) _]
  rw [← Category.assoc, hfst, piChartHom_comp_tAll i,
    ← Category.assoc, hsnd, piChartHom_comp_tAll j]

def piX : X ⟶ P2 :=
  covX.openCover.glueMorphisms (fun i : covX.openCover.I₀ => piChartHom i)
    (fun i j => piChartHom_glue_compat i j)

lemma covX_comp_piX (i : Fin 5) :
    Proj.awayι 𝒮 (tGen i) (tGen_mem i) one_pos ≫ piX = piChartHom i :=
  covX.openCover.ι_glueMorphisms (fun k : covX.openCover.I₀ => piChartHom k)
    (fun k l => piChartHom_glue_compat k l) i

lemma piX_over : piX ≫ (P2 ↘ S₀) = X ↘ S₀ := by
  refine covX.openCover.hom_ext _ _ fun i => ?_
  let k : Fin 5 := i
  change Proj.awayι 𝒮 (tGen k) (tGen_mem k) one_pos ≫ piX ≫ (P2 ↘ S₀) =
    Proj.awayι 𝒮 (tGen k) (tGen_mem k) one_pos ≫ (X ↘ S₀)
  rw [← Category.assoc, covX_comp_piX k, piChartHom_over k]

/-! ### 4b. Isomorphism `U_X ≅ U_P` and distinct points `e1Pt ≠ e2Pt` over `p0Pt` -/

lemma dense_of_nonempty_open {Z : Scheme.{0}} [IrreducibleSpace Z] (U : Z.Opens)
    (hne : (U : Set Z).Nonempty) : Dense (U : Set Z) := by
  rw [dense_iff_inter_open]
  intro V hV hVne
  simpa using (IrreducibleSpace.isIrreducible_univ Z).isPreirreducible V U hV U.isOpen
    (by simpa using hVne) (by simpa using hne)

lemma x0_mem : (MvPolynomial.X 0 : P3 ℂ) ∈ PGr ℂ 1 := MvPolynomial.isHomogeneous_X ℂ 0
lemma x1_mem : (MvPolynomial.X 1 : P3 ℂ) ∈ PGr ℂ 1 := MvPolynomial.isHomogeneous_X ℂ 1
lemma x2_mem : (MvPolynomial.X 2 : P3 ℂ) ∈ PGr ℂ 1 := MvPolynomial.isHomogeneous_X ℂ 2

def awayValRingHomP3 (f : P3 ℂ) :
    HomogeneousLocalization.Away (PGr ℂ) f →+* Localization.Away f where
  toFun := HomogeneousLocalization.val
  map_one' := HomogeneousLocalization.val_one
  map_mul' := HomogeneousLocalization.val_mul
  map_zero' := HomogeneousLocalization.val_zero
  map_add' := HomogeneousLocalization.val_add

def U_P : P2.Opens :=
  Proj.basicOpen (PGr ℂ) (MvPolynomial.X 0) ⊔ Proj.basicOpen (PGr ℂ) (MvPolynomial.X 1)

def U_X : X.Opens :=
  Proj.basicOpen 𝒮 t0 ⊔ Proj.basicOpen 𝒮 t2

lemma nonempty_basicOpen_X0 : (Proj.basicOpen (PGr ℂ) (MvPolynomial.X 0) : Set P2).Nonempty := by
  have hdom : IsDomain (HomogeneousLocalization.Away (PGr ℂ) (MvPolynomial.X (0 : Fin 3))) := by
    have hle : Submonoid.powers (MvPolynomial.X (0 : Fin 3) : P3 ℂ) ≤ nonZeroDivisors (P3 ℂ) := by
      rintro _ ⟨k, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k (MvPolynomial.X_ne_zero 0))
    have : IsDomain (Localization.Away (MvPolynomial.X (0 : Fin 3) : P3 ℂ)) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away _) hle
    exact (HomogeneousLocalization.val_injective (𝒜 := PGr ℂ)
      (x := Submonoid.powers (MvPolynomial.X 0))).isDomain (awayValRingHomP3 (MvPolynomial.X 0))
  let pt : PrimeSpectrum (HomogeneousLocalization.Away (PGr ℂ) (MvPolynomial.X 0)) :=
    ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨(Proj.awayι (PGr ℂ) (MvPolynomial.X 0) x0_mem one_pos).base pt, ?_⟩
  rw [← Proj.opensRange_awayι (PGr ℂ) (MvPolynomial.X 0) x0_mem one_pos]
  exact ⟨pt, rfl⟩

lemma nonempty_basicOpen_t0 : (Proj.basicOpen 𝒮 t0 : Set X).Nonempty := by
  have : IsDomain (HomogeneousLocalization.Away 𝒮 t0) :=
    (awayToFracA4_injective t0 (tGen_ne_zero 0)).isDomain _
  let pt : PrimeSpectrum (HomogeneousLocalization.Away 𝒮 t0) := ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨(Proj.awayι 𝒮 t0 t0_mem one_pos).base pt, ?_⟩
  rw [← Proj.opensRange_awayι 𝒮 t0 t0_mem one_pos]
  exact ⟨pt, rfl⟩

lemma dense_U_P : Dense (U_P : Set P2) :=
  dense_of_nonempty_open U_P (nonempty_basicOpen_X0.mono (by
    intro x hx; exact Or.inl hx))

lemma dense_U_X : Dense (U_X : Set X) :=
  dense_of_nonempty_open U_X (nonempty_basicOpen_t0.mono (by
    intro x hx; exact Or.inl hx))

-- Helper for comparing `PrimeSpectrum.basicOpen` of elements in `Away 𝒮 (tGen i)`
lemma awayElem_eq {i : Fin 5} (x y : HomogeneousLocalization.Away 𝒮 (tGen i))
    (h : awayToFracA4 (tGen i) (tGen_ne_zero i) x = awayToFracA4 (tGen i) (tGen_ne_zero i) y) :
    x = y :=
  awayToFracA4_injective (tGen i) (tGen_ne_zero i) h

lemma awayToFracA4_isLocElem_𝒮 (i : Fin 5) {g : SSub} (hg : g ∈ 𝒮 1) :
    awayToFracA4 (tGen i) (tGen_ne_zero i)
      (HomogeneousLocalization.Away.isLocalizationElem (tGen_mem i) hg) =
    algebraMap A4 (FractionRing A4) g.1 / algebraMap A4 (FractionRing A4) (tGen i).1 := by
  rw [HomogeneousLocalization.Away.isLocalizationElem,
    awayToFracA4_awayMk (tGen i) (tGen_ne_zero i) (tGen_mem i) 1]
  simp [pow_one]

lemma awayToFracA4_piChartRing_isLocElem (i : Fin 5) (k : Fin 3) :
    awayToFracA4 (tGen i) (tGen_ne_zero i)
      (piChartRing i (HomogeneousLocalization.Away.isLocalizationElem (piChartTarget_mem i)
        (MvPolynomial.isHomogeneous_X ℂ k))) =
    algebraMap A4 (FractionRing A4)
        (MvPolynomial.aeval ![a4 * u4, a4 * v4, z4] (MvPolynomial.X k : P3 ℂ)) /
      algebraMap A4 (FractionRing A4)
        (MvPolynomial.aeval ![a4 * u4, a4 * v4, z4] (piChartTarget i)) := by
  simp only [piChartRing, RingHom.comp_apply, HomogeneousLocalization.Away.isLocalizationElem]
  rw [awayToFracA4_awayCast (piChartPhi_target i)
    (by rw [piChartPhi_target i]; exact tGen_ne_zero i) (tGen_ne_zero i)]
  have hpow : (MvPolynomial.X k : P3 ℂ) ^ 1 ∈ PGr ℂ (1 • 1) := by
    rw [pow_one, one_smul]; exact MvPolynomial.isHomogeneous_X ℂ k
  fin_cases i
  · exact (awayToFracA4_map_phiU_mk (piChartTarget_mem 0)
      (by rw [show phiU (piChartTarget 0) = tGen 0 from piChartPhi_target 0]; exact tGen_ne_zero 0)
      1 ((MvPolynomial.X k) ^ 1) hpow).trans (by simp [pow_one])
  · exact (awayToFracA4_map_phiU_mk (piChartTarget_mem 1)
      (by rw [show phiU (piChartTarget 1) = tGen 1 from piChartPhi_target 1]; exact tGen_ne_zero 1)
      1 ((MvPolynomial.X k) ^ 1) hpow).trans (by simp [pow_one])
  · exact (awayToFracA4_map_phiV_mk (piChartTarget_mem 2)
      (by rw [show phiV (piChartTarget 2) = tGen 2 from piChartPhi_target 2]; exact tGen_ne_zero 2)
      1 ((MvPolynomial.X k) ^ 1) hpow).trans (by simp [pow_one])
  · exact (awayToFracA4_map_phiU_mk (piChartTarget_mem 3)
      (by rw [show phiU (piChartTarget 3) = tGen 3 from piChartPhi_target 3]; exact tGen_ne_zero 3)
      1 ((MvPolynomial.X k) ^ 1) hpow).trans (by simp [pow_one])
  · exact (awayToFracA4_map_phiV_mk (piChartTarget_mem 4)
      (by rw [show phiV (piChartTarget 4) = tGen 4 from piChartPhi_target 4]; exact tGen_ne_zero 4)
      1 ((MvPolynomial.X k) ^ 1) hpow).trans (by simp [pow_one])

lemma piX_preimage_basicOpen_X0 :
    piX ⁻¹ᵁ Proj.basicOpen (PGr ℂ) (MvPolynomial.X 0) = Proj.basicOpen 𝒮 t0 := by
  have hchart : ∀ i : Fin 5,
      Proj.awayι 𝒮 (tGen i) (tGen_mem i) one_pos ⁻¹ᵁ
          (piX ⁻¹ᵁ Proj.basicOpen (PGr ℂ) (MvPolynomial.X 0)) =
        Proj.awayι 𝒮 (tGen i) (tGen_mem i) one_pos ⁻¹ᵁ Proj.basicOpen 𝒮 t0 := by
    intro i
    change (Proj.awayι 𝒮 (tGen i) (tGen_mem i) one_pos ≫ piX) ⁻¹ᵁ
        Proj.basicOpen (PGr ℂ) (MvPolynomial.X 0) = _
    rw [covX_comp_piX i, piChartHom]
    change Spec.map (CommRingCat.ofHom (piChartRing i)) ⁻¹ᵁ
        (Proj.awayι (PGr ℂ) (piChartTarget i) (piChartTarget_mem i) one_pos ⁻¹ᵁ
          Proj.basicOpen (PGr ℂ) (MvPolynomial.X 0)) = _
    rw [Proj.awayι_preimage_basicOpen (PGr ℂ) (piChartTarget_mem i) one_pos x0_mem one_pos,
      Proj.awayι_preimage_basicOpen 𝒮 (tGen_mem i) one_pos t0_mem one_pos]
    change PrimeSpectrum.basicOpen (piChartRing i
        (HomogeneousLocalization.Away.isLocalizationElem (piChartTarget_mem i)
          (MvPolynomial.isHomogeneous_X ℂ 0))) =
      PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem (tGen_mem i) t0_mem)
    set lhs := piChartRing i (HomogeneousLocalization.Away.isLocalizationElem
      (piChartTarget_mem i) (MvPolynomial.isHomogeneous_X ℂ 0))
    set rhs := HomogeneousLocalization.Away.isLocalizationElem (tGen_mem i) t0_mem
    have hlhs : awayToFracA4 (tGen i) (tGen_ne_zero i) lhs =
        algebraMap A4 (FractionRing A4) (a4 * u4) /
          algebraMap A4 (FractionRing A4)
            (MvPolynomial.aeval ![a4 * u4, a4 * v4, z4] (piChartTarget i)) := by
      simpa [lhs] using awayToFracA4_piChartRing_isLocElem i 0
    have hrhs : awayToFracA4 (tGen i) (tGen_ne_zero i) rhs =
        algebraMap A4 (FractionRing A4) T0 / algebraMap A4 (FractionRing A4) (tGen i).1 :=
      awayToFracA4_isLocElem_𝒮 i t0_mem
    have ha0 : algebraMap A4 (FractionRing A4) a4 ≠ 0 := algMapA4_ne_zero a4_ne_zero
    have hu0 : algebraMap A4 (FractionRing A4) u4 ≠ 0 := algMapA4_ne_zero u4_ne_zero
    have hv0 : algebraMap A4 (FractionRing A4) v4 ≠ 0 := algMapA4_ne_zero v4_ne_zero
    have hz0 : algebraMap A4 (FractionRing A4) z4 ≠ 0 := algMapA4_ne_zero z4_ne_zero
    revert lhs rhs hlhs hrhs
    match i with
    | 0 =>
      intro lhs rhs hlhs hrhs
      have heq : lhs = rhs := awayElem_eq (i := 0) _ _ (by
        rw [hlhs, hrhs]; simp [piChartTarget, tGen, t0, T0]; field_simp)
      rw [heq]
    | 1 =>
      intro lhs rhs hlhs hrhs
      have h1 : lhs * HomogeneousLocalization.Away.isLocalizationElem (tGen_mem 1) t2_mem = 1 :=
        awayElem_eq (i := 1) _ _ (by
          rw [map_mul, map_one, hlhs, awayToFracA4_isLocElem_𝒮 1 t2_mem]
          simp [piChartTarget, tGen, t1, t2, T1, T2]; field_simp)
      have h2 : rhs * HomogeneousLocalization.Away.isLocalizationElem (tGen_mem 1) t2_mem = 1 :=
        awayElem_eq (i := 1) _ _ (by
          rw [map_mul, map_one, hrhs, awayToFracA4_isLocElem_𝒮 1 t2_mem]
          simp [tGen, t0, t1, t2, T0, T1, T2]; field_simp)
      ext p
      constructor <;> intro _ hp
      · exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal
          (h2 ▸ p.asIdeal.mul_mem_right _ hp) isUnit_one)
      · exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal
          (h1 ▸ p.asIdeal.mul_mem_right _ hp) isUnit_one)
    | 2 =>
      intro lhs rhs hlhs hrhs
      have hsq : lhs ^ 2 = rhs := awayElem_eq (i := 2) _ _ (by
        rw [map_pow, hlhs, hrhs]; simp [piChartTarget, tGen, t0, t2, T0, T2]; field_simp)
      rw [← hsq, PrimeSpectrum.basicOpen_pow _ _ (by decide)]
    | 3 =>
      intro lhs rhs hlhs hrhs
      have heq : lhs = rhs := awayElem_eq (i := 3) _ _ (by
        rw [hlhs, hrhs]; simp [piChartTarget, tGen, t0, t3, T0, T3]; field_simp)
      rw [heq]
    | 4 =>
      intro lhs rhs hlhs hrhs
      let r3 := HomogeneousLocalization.Away.isLocalizationElem (tGen_mem 4) t3_mem
      let r2 := HomogeneousLocalization.Away.isLocalizationElem (tGen_mem 4) t2_mem
      have hsq : lhs ^ 2 = rhs * r2 := awayElem_eq (i := 4) _ _ (by
        rw [map_pow, map_mul, hlhs, hrhs, awayToFracA4_isLocElem_𝒮 4 t2_mem]
        simp [piChartTarget, tGen, t0, t2, t4, T0, T2, T4]; field_simp)
      have hmul : rhs = lhs * r3 := awayElem_eq (i := 4) _ _ (by
        rw [map_mul, hlhs, hrhs, awayToFracA4_isLocElem_𝒮 4 t3_mem]
        simp [piChartTarget, tGen, t0, t3, t4, T0, T3, T4]; field_simp)
      ext p
      constructor
      · intro h hp
        apply h
        have hmem : lhs ^ 2 ∈ p.asIdeal := by rw [hsq]; exact p.asIdeal.mul_mem_right r2 hp
        exact p.isPrime.mem_of_pow_mem 2 hmem
      · intro h hp
        apply h
        rw [hmul]; exact p.asIdeal.mul_mem_right r3 hp
  ext x
  obtain ⟨i, y, rfl⟩ := covX.openCover.exists_eq x
  let k : Fin 5 := i
  exact (congr_arg (fun U => y ∈ U) (hchart k)).to_iff

lemma piX_preimage_basicOpen_X1 :
    piX ⁻¹ᵁ Proj.basicOpen (PGr ℂ) (MvPolynomial.X 1) = Proj.basicOpen 𝒮 t2 := by
  have hchart : ∀ i : Fin 5,
      Proj.awayι 𝒮 (tGen i) (tGen_mem i) one_pos ⁻¹ᵁ
          (piX ⁻¹ᵁ Proj.basicOpen (PGr ℂ) (MvPolynomial.X 1)) =
        Proj.awayι 𝒮 (tGen i) (tGen_mem i) one_pos ⁻¹ᵁ Proj.basicOpen 𝒮 t2 := by
    intro i
    change (Proj.awayι 𝒮 (tGen i) (tGen_mem i) one_pos ≫ piX) ⁻¹ᵁ
        Proj.basicOpen (PGr ℂ) (MvPolynomial.X 1) = _
    rw [covX_comp_piX i, piChartHom]
    change Spec.map (CommRingCat.ofHom (piChartRing i)) ⁻¹ᵁ
        (Proj.awayι (PGr ℂ) (piChartTarget i) (piChartTarget_mem i) one_pos ⁻¹ᵁ
          Proj.basicOpen (PGr ℂ) (MvPolynomial.X 1)) = _
    rw [Proj.awayι_preimage_basicOpen (PGr ℂ) (piChartTarget_mem i) one_pos x1_mem one_pos,
      Proj.awayι_preimage_basicOpen 𝒮 (tGen_mem i) one_pos t2_mem one_pos]
    change PrimeSpectrum.basicOpen (piChartRing i
        (HomogeneousLocalization.Away.isLocalizationElem (piChartTarget_mem i)
          (MvPolynomial.isHomogeneous_X ℂ 1))) =
      PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem (tGen_mem i) t2_mem)
    set lhs := piChartRing i (HomogeneousLocalization.Away.isLocalizationElem
      (piChartTarget_mem i) (MvPolynomial.isHomogeneous_X ℂ 1))
    set rhs := HomogeneousLocalization.Away.isLocalizationElem (tGen_mem i) t2_mem
    have hlhs : awayToFracA4 (tGen i) (tGen_ne_zero i) lhs =
        algebraMap A4 (FractionRing A4) (a4 * v4) /
          algebraMap A4 (FractionRing A4)
            (MvPolynomial.aeval ![a4 * u4, a4 * v4, z4] (piChartTarget i)) := by
      simpa [lhs] using awayToFracA4_piChartRing_isLocElem i 1
    have hrhs : awayToFracA4 (tGen i) (tGen_ne_zero i) rhs =
        algebraMap A4 (FractionRing A4) T2 / algebraMap A4 (FractionRing A4) (tGen i).1 :=
      awayToFracA4_isLocElem_𝒮 i t2_mem
    have ha0 : algebraMap A4 (FractionRing A4) a4 ≠ 0 := algMapA4_ne_zero a4_ne_zero
    have hu0 : algebraMap A4 (FractionRing A4) u4 ≠ 0 := algMapA4_ne_zero u4_ne_zero
    have hv0 : algebraMap A4 (FractionRing A4) v4 ≠ 0 := algMapA4_ne_zero v4_ne_zero
    have hz0 : algebraMap A4 (FractionRing A4) z4 ≠ 0 := algMapA4_ne_zero z4_ne_zero
    revert lhs rhs hlhs hrhs
    match i with
    | 0 =>
      intro lhs rhs hlhs hrhs
      have hsq : lhs ^ 2 = rhs := awayElem_eq (i := 0) _ _ (by
        rw [map_pow, hlhs, hrhs]; simp [piChartTarget, tGen, t0, t2, T0, T2]; field_simp)
      rw [← hsq, PrimeSpectrum.basicOpen_pow _ _ (by decide)]
    | 1 =>
      intro lhs rhs hlhs hrhs
      have h1 : lhs = 1 := awayElem_eq (i := 1) _ _ (by
        rw [map_one, hlhs]; simp only [piChartTarget, Matrix.cons_val_one, Matrix.cons_val_zero,
          MvPolynomial.aeval_X, map_mul]
        exact div_self (mul_ne_zero ha0 hv0))
      have h2 : rhs * HomogeneousLocalization.Away.isLocalizationElem (tGen_mem 1) t0_mem = 1 :=
        awayElem_eq (i := 1) _ _ (by
          rw [map_mul, map_one, hrhs, awayToFracA4_isLocElem_𝒮 1 t0_mem]
          simp [tGen, t0, t1, t2, T0, T1, T2]; field_simp)
      ext p
      constructor <;> intro _ hp
      · exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal
          (h2 ▸ p.asIdeal.mul_mem_right _ hp) isUnit_one)
      · exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal (h1 ▸ hp) isUnit_one)
    | 2 =>
      intro lhs rhs hlhs hrhs
      have heq : lhs = rhs := awayElem_eq (i := 2) _ _ (by
        rw [hlhs, hrhs]; simp [piChartTarget, tGen, t2, T2]; field_simp)
      rw [heq]
    | 3 =>
      intro lhs rhs hlhs hrhs
      let r4 := HomogeneousLocalization.Away.isLocalizationElem (tGen_mem 3) t4_mem
      let r0 := HomogeneousLocalization.Away.isLocalizationElem (tGen_mem 3) t0_mem
      have hsq : lhs ^ 2 = rhs * r0 := awayElem_eq (i := 3) _ _ (by
        rw [map_pow, map_mul, hlhs, hrhs, awayToFracA4_isLocElem_𝒮 3 t0_mem]
        simp [piChartTarget, tGen, t0, t2, t3, T0, T2, T3]; field_simp)
      have hmul : rhs = lhs * r4 := awayElem_eq (i := 3) _ _ (by
        rw [map_mul, hlhs, hrhs, awayToFracA4_isLocElem_𝒮 3 t4_mem]
        simp [piChartTarget, tGen, t2, t3, t4, T2, T3, T4]; field_simp)
      ext p
      constructor
      · intro h hp
        apply h
        have hmem : lhs ^ 2 ∈ p.asIdeal := by rw [hsq]; exact p.asIdeal.mul_mem_right r0 hp
        exact p.isPrime.mem_of_pow_mem 2 hmem
      · intro h hp
        apply h
        rw [hmul]; exact p.asIdeal.mul_mem_right r4 hp
    | 4 =>
      intro lhs rhs hlhs hrhs
      have heq : lhs = rhs := awayElem_eq (i := 4) _ _ (by
        rw [hlhs, hrhs]; simp [piChartTarget, tGen, t2, t4, T2, T4]; field_simp)
      rw [heq]
  ext x
  obtain ⟨i, y, rfl⟩ := covX.openCover.exists_eq x
  let k : Fin 5 := i
  exact (congr_arg (fun U => y ∈ U) (hchart k)).to_iff

lemma piX_preimage_U_P : piX ⁻¹ᵁ U_P = U_X := by
  ext x
  change x ∈ piX ⁻¹ᵁ Proj.basicOpen (PGr ℂ) (MvPolynomial.X 0) ∨
      x ∈ piX ⁻¹ᵁ Proj.basicOpen (PGr ℂ) (MvPolynomial.X 1) ↔
    x ∈ Proj.basicOpen 𝒮 t0 ∨ x ∈ Proj.basicOpen 𝒮 t2
  rw [piX_preimage_basicOpen_X0, piX_preimage_basicOpen_X1]

-- Helper: any homogeneous element `s ∈ 𝒮 n` is represented by a homogeneous `q ∈ MvPolynomial
-- (Fin 5) ℂ`
lemma exists_hom_poly_SSub {n : ℕ} {s : SSub} (hs : s ∈ 𝒮 n) :
    ∃ q : MvPolynomial (Fin 5) ℂ, q.IsHomogeneous n ∧
      MvPolynomial.aeval ![t0, t1, t2, t3, t4] q = s := by
  have hrange : s ∈ (MvPolynomial.aeval (R := ℂ) ![t0, t1, t2, t3, t4]).range := by
    have hmap : SSub.val '' (Algebra.adjoin ℂ ({t0, t1, t2, t3, t4} : Set SSub) : Set SSub) =
        (SSub : Set A4) := by
      have h1 : (Algebra.adjoin ℂ ({t0, t1, t2, t3, t4} : Set SSub)).map SSub.val =
          Algebra.adjoin ℂ (SSub.val '' ({t0, t1, t2, t3, t4} : Set SSub)) :=
        AlgHom.map_adjoin SSub.val _
      have h2 : SSub.val '' ({t0, t1, t2, t3, t4} : Set SSub) = {T0, T1, T2, T3, T4} := by
        ext x; simp [t0, t1, t2, t3, t4, eq_comm]
      rw [h2] at h1
      change (((Algebra.adjoin ℂ ({t0, t1, t2, t3, t4} : Set SSub)).map SSub.val :
        Subalgebra ℂ A4) : Set A4) = _
      rw [h1]; rfl
    obtain ⟨s', hs', hss⟩ : s.1 ∈ SSub.val ''
        (Algebra.adjoin ℂ ({t0, t1, t2, t3, t4} : Set SSub) : Set SSub) := by
      rw [hmap]; exact s.2
    have hsC : s ∈ Algebra.adjoin ℂ ({t0, t1, t2, t3, t4} : Set SSub) := by
      rwa [show s' = s from Subtype.ext hss] at hs'
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hsC
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact ⟨MvPolynomial.X 0, by simp⟩
      · exact ⟨MvPolynomial.X 1, by simp⟩
      · exact ⟨MvPolynomial.X 2, by simp⟩
      · exact ⟨MvPolynomial.X 3, by simp⟩
      · exact ⟨MvPolynomial.X 4, by simp⟩
    · intro c; exact ⟨MvPolynomial.C c, by simp⟩
    · intro x y _ _ ⟨qx, hqx⟩ ⟨qy, hqy⟩
      exact ⟨qx + qy, by rw [map_add]; exact congr_arg₂ (· + ·) hqx hqy⟩
    · intro x y _ _ ⟨qx, hqx⟩ ⟨qy, hqy⟩
      exact ⟨qx * qy, by rw [map_mul]; exact congr_arg₂ (· * ·) hqx hqy⟩
  obtain ⟨q, hq⟩ := hrange
  refine ⟨MvPolynomial.homogeneousComponent n q,
    MvPolynomial.homogeneousComponent_isHomogeneous n q, ?_⟩
  have hcomp_mem : ∀ k : ℕ, (MvPolynomial.aeval ![t0, t1, t2, t3, t4]
      (MvPolynomial.homogeneousComponent k q)).1 ∈ 𝒲 k := by
    intro k
    have hk := MvPolynomial.homogeneousComponent_isHomogeneous k q
    rw [(MvPolynomial.homogeneousComponent k q).as_sum, map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hdeg : ∑ i : Fin 5, m i = k := by
      have hne : MvPolynomial.coeff m (MvPolynomial.homogeneousComponent k q) ≠ 0 :=
        MvPolynomial.mem_support_iff.mp hm
      have hd : Finsupp.degree m = k := by by_contra h; exact hne (hk.coeff_eq_zero h)
      change ∑ i ∈ m.support, m i = k at hd
      rw [← hd]
      exact (Finset.sum_subset (Finset.subset_univ _)
        (fun i _ hi => Finsupp.notMem_support_iff.mp hi)).symm
    have h1 : (MvPolynomial.aeval ![t0, t1, t2, t3, t4]
        (MvPolynomial.monomial m (MvPolynomial.coeff m (MvPolynomial.homogeneousComponent k
          q)))).1 =
        MvPolynomial.C (MvPolynomial.coeff m (MvPolynomial.homogeneousComponent k q)) *
          (T0 ^ m 0 * T1 ^ m 1 * T2 ^ m 2 * T3 ^ m 3 * T4 ^ m 4) := by
      simp only [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp [t0, t1, t2, t3, t4, Algebra.algebraMap_eq_smul_one, MvPolynomial.C_eq_smul_one]
    rw [h1, MvPolynomial.mem_weightedHomogeneousSubmodule]
    have hT0 : MvPolynomial.IsWeightedHomogeneous w4 (T0 ^ m 0) (m 0) := by
      simpa using ((MvPolynomial.mem_weightedHomogeneousSubmodule ℂ w4 1 T0).mp T0_hom).pow (m 0)
    have hT1 : MvPolynomial.IsWeightedHomogeneous w4 (T1 ^ m 1) (m 1) := by
      simpa using ((MvPolynomial.mem_weightedHomogeneousSubmodule ℂ w4 1 T1).mp T1_hom).pow (m 1)
    have hT2 : MvPolynomial.IsWeightedHomogeneous w4 (T2 ^ m 2) (m 2) := by
      simpa using ((MvPolynomial.mem_weightedHomogeneousSubmodule ℂ w4 1 T2).mp T2_hom).pow (m 2)
    have hT3 : MvPolynomial.IsWeightedHomogeneous w4 (T3 ^ m 3) (m 3) := by
      simpa using ((MvPolynomial.mem_weightedHomogeneousSubmodule ℂ w4 1 T3).mp T3_hom).pow (m 3)
    have hT4 : MvPolynomial.IsWeightedHomogeneous w4 (T4 ^ m 4) (m 4) := by
      simpa using ((MvPolynomial.mem_weightedHomogeneousSubmodule ℂ w4 1 T4).mp T4_hom).pow (m 4)
    have hprod := (((hT0.mul hT1).mul hT2).mul hT3).mul hT4
    rw [Fin.sum_univ_five] at hdeg
    have hsum_eq : m 0 + m 1 + m 2 + m 3 + m 4 = k := by linarith
    rw [hsum_eq] at hprod
    simpa using (MvPolynomial.isWeightedHomogeneous_C w4 _).mul hprod
  apply Subtype.ext
  have hsum : q = ∑ k ∈ Finset.range (q.totalDegree + 1), MvPolynomial.homogeneousComponent k q :=
    (MvPolynomial.sum_homogeneousComponent q).symm
  have hs_eq : MvPolynomial.weightedHomogeneousComponent w4 n s.1 = s.1 :=
    MvPolynomial.weightedHomogeneousComponent_eq_self hs
  rw [← hs_eq, ← hq]
  conv_rhs => rw [hsum]
  rw [map_sum, AddSubmonoidClass.coe_finsetSum, map_sum]
  by_cases hn : n ∈ Finset.range (q.totalDegree + 1)
  · rw [Finset.sum_eq_single n]
    · exact (MvPolynomial.weightedHomogeneousComponent_eq_self (hcomp_mem n)).symm
    · intro k _ hkn
      exact ((MvPolynomial.mem_weightedHomogeneousSubmodule ℂ w4 k _).mp
        (hcomp_mem k)).weightedHomogeneousComponent_ne n (Ne.symm hkn)
    · intro h; exact (h hn).elim
  · have hq0 : MvPolynomial.homogeneousComponent n q = 0 :=
      MvPolynomial.homogeneousComponent_eq_zero n q (by
        simp only [Finset.mem_range, not_lt] at hn; omega)
    rw [hq0, map_zero, ZeroMemClass.coe_zero]
    symm
    refine Finset.sum_eq_zero fun k hk => ?_
    exact ((MvPolynomial.mem_weightedHomogeneousSubmodule ℂ w4 k _).mp
      (hcomp_mem k)).weightedHomogeneousComponent_ne n (fun h => hn (h ▸ hk))

lemma injective_piChartRing_0 : Function.Injective (piChartRing 0) := by
  let x0 : P3 ℂ := piChartTarget 0
  let sx0 : Submonoid.powers x0 := ⟨x0, ⟨1, pow_one x0⟩⟩
  let y0x0 : Localization.Away x0 := Localization.mk (MvPolynomial.X 1) sx0
  let ev0 : A4 →ₐ[ℂ] Localization.Away x0 :=
    MvPolynomial.aeval ![algebraMap (P3 ℂ) _ x0, algebraMap (P3 ℂ) _ (MvPolynomial.X 2), 1, y0x0]
  have hev0_t0 : ev0 (tGen 0).1 = algebraMap (P3 ℂ) _ x0 := by
    simp [ev0, tGen, t0, T0, a4, u4]
  have hlift_u : ∀ y : Submonoid.powers (tGen 0),
      IsUnit (ev0.toRingHom.comp SSub.val.toRingHom y) := by
    rintro ⟨y, k, hk⟩
    change tGen 0 ^ k = y at hk
    subst hk
    change IsUnit (ev0 (tGen 0 ^ k).1)
    rw [Subalgebra.coe_pow, map_pow, hev0_t0]
    exact (IsLocalization.map_units (Localization.Away x0) sx0).pow k
  let leftInv0 : HomogeneousLocalization.Away 𝒮 (tGen 0) →+* Localization.Away x0 :=
    (IsLocalization.lift hlift_u).comp (awayValRingHom (tGen 0))
  have hcomp : ∀ z : HomogeneousLocalization.Away (PGr ℂ) (piChartTarget 0),
      leftInv0 (piChartRing 0 z) = z.val := by
    intro z
    obtain ⟨n, p, hp, rfl⟩ :=
      HomogeneousLocalization.Away.mk_surjective (PGr ℂ) (piChartTarget_mem 0) z
    have hval : piChartRing 0 (HomogeneousLocalization.Away.mk (PGr ℂ) (piChartTarget_mem 0) n p
      hp) =
        HomogeneousLocalization.Away.mk 𝒮 (tGen_mem 0) n (phiU p) (phiU.map_mem hp) := by
      apply awayElem_eq (i := 0)
      simp only [piChartRing, RingHom.comp_apply]
      rw [awayToFracA4_awayCast (piChartPhi_target 0)
        (by rw [piChartPhi_target 0]; exact tGen_ne_zero 0) (tGen_ne_zero 0)]
      exact (awayToFracA4_map_phiU_mk (piChartTarget_mem 0)
        (by rw [show phiU (piChartTarget 0) =
          tGen 0 from piChartPhi_target 0]; exact tGen_ne_zero 0)
        n p hp).trans (by
        rw [awayToFracA4_awayMk (tGen 0) (tGen_ne_zero 0) (tGen_mem 0) n (phiU p) (phiU.map_mem hp)]
        have hp' : p ∈ PGr ℂ n := by simpa [smul_eq_mul] using hp
        have h1 : (phiU p).1 = u4 ^ n * MvPolynomial.aeval ![a4 * u4, a4 * v4, z4] p :=
          phiURing_val_hom hp'
        have h2 : (tGen 0 ^ n).1 = u4 ^ n * (a4 * u4) ^ n := by
          rw [Subalgebra.coe_pow]; simp [tGen, t0, T0]; ring
        rw [h1, h2, map_mul, map_mul, map_pow, map_pow]
        symm
        simpa [piChartTarget] using mul_div_mul_left _ _ (pow_ne_zero n (algMapA4_ne_zero
          u4_ne_zero)))
    rw [hval]
    simp only [leftInv0, awayValRingHom, RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, HomogeneousLocalization.Away.val_mk]
    let st0n : Submonoid.powers (tGen 0) := ⟨tGen 0 ^ n, ⟨n, rfl⟩⟩
    let sx0n : Submonoid.powers x0 := ⟨x0 ^ n, ⟨n, rfl⟩⟩
    change IsLocalization.lift hlift_u (Localization.mk (phiU p) st0n) = Localization.mk p sx0n
    rw [Localization.mk_eq_mk', Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
    have hev_base : ev0.comp (MvPolynomial.aeval ![a4 * u4, a4 * v4, z4]) =
        IsScalarTower.toAlgHom ℂ (P3 ℂ) (Localization.Away x0) := by
      apply MvPolynomial.algHom_ext
      intro j
      match j with
      | 0 =>
        rw [AlgHom.comp_apply, MvPolynomial.aeval_X, IsScalarTower.coe_toAlgHom']
        change ev0 (a4 * u4) = algebraMap (P3 ℂ) (Localization.Away x0) x0
        rw [map_mul]
        have ha : ev0 a4 = algebraMap (P3 ℂ) (Localization.Away x0) x0 := by simp [ev0, a4]
        have hu : ev0 u4 = 1 := by simp [ev0, u4]
        rw [ha, hu, _root_.mul_one]
      | 1 =>
        rw [AlgHom.comp_apply, MvPolynomial.aeval_X, IsScalarTower.coe_toAlgHom']
        change ev0 (a4 * v4) = algebraMap (P3 ℂ) (Localization.Away x0) (MvPolynomial.X 1)
        rw [map_mul]
        have ha : ev0 a4 = algebraMap (P3 ℂ) (Localization.Away x0) x0 := by simp [ev0, a4]
        have hv : ev0 v4 = y0x0 := by simp [ev0, v4]
        rw [ha, hv]
        dsimp only [y0x0]
        rw [Localization.mk_eq_mk']
        exact IsLocalization.mk'_spec' (Localization.Away x0) (MvPolynomial.X 1) sx0
      | 2 =>
        rw [AlgHom.comp_apply, MvPolynomial.aeval_X, IsScalarTower.coe_toAlgHom']
        simp [ev0, z4]
    have hev_phi : ev0 (phiU p).1 = algebraMap (P3 ℂ) (Localization.Away x0) p := by
      have hp' : p ∈ PGr ℂ n := by simpa [smul_eq_mul] using hp
      rw [show (phiU p).1 = (phiURing p).1 from rfl, phiURing_val_hom hp', map_mul, map_pow]
      have hu1 : ev0 u4 = 1 := by simp [ev0, u4]
      rw [hu1, one_pow, _root_.one_mul]
      exact AlgHom.congr_fun hev_base p
    have hev_den : ev0 (tGen 0 ^ n).1 = algebraMap (P3 ℂ) (Localization.Away x0) (x0 ^ n) := by
      rw [Subalgebra.coe_pow, map_pow, hev0_t0, map_pow]
    change ev0 (phiU p).1 = ev0 (tGen 0 ^ n).1 *
      IsLocalization.mk' (Localization.Away x0) p sx0n
    rw [hev_phi, hev_den]
    exact (IsLocalization.mk'_spec' (Localization.Away x0) p sx0n).symm
  intro z₁ z₂ h
  apply HomogeneousLocalization.val_injective
  rw [← hcomp z₁, ← hcomp z₂, h]

lemma surjective_piChartRing_0 : Function.Surjective (piChartRing 0) := by
  intro z
  obtain ⟨n, s, hs, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒮 (tGen_mem 0) z
  have hs' : s ∈ 𝒮 n := by simpa [smul_eq_mul] using hs
  obtain ⟨q, hq, hqs⟩ := exists_hom_poly_SSub hs'
  let w1 := HomogeneousLocalization.Away.isLocalizationElem (tGen_mem 0) t1_mem
  let w2 := HomogeneousLocalization.Away.isLocalizationElem (tGen_mem 0) t2_mem
  let w3 := HomogeneousLocalization.Away.isLocalizationElem (tGen_mem 0) t3_mem
  let w4e := HomogeneousLocalization.Away.isLocalizationElem (tGen_mem 0) t4_mem
  have hw1 : w1 ∈ (piChartRing 0).range := by
    refine ⟨HomogeneousLocalization.Away.isLocalizationElem (piChartTarget_mem 0) x1_mem,
      awayElem_eq (i := 0) _ _ ?_⟩
    rw [awayToFracA4_piChartRing_isLocElem 0 1, awayToFracA4_isLocElem_𝒮 0 t1_mem]
    have ha0 := algMapA4_ne_zero a4_ne_zero
    have hu0 := algMapA4_ne_zero u4_ne_zero
    simp [piChartTarget, tGen, t0, t1, T0, T1]; field_simp
  have hw2 : w2 ∈ (piChartRing 0).range := by
    have heq : w2 = w1 ^ 2 := awayElem_eq (i := 0) _ _ (by
      rw [map_pow, awayToFracA4_isLocElem_𝒮 0 t2_mem, awayToFracA4_isLocElem_𝒮 0 t1_mem]
      have ha0 := algMapA4_ne_zero a4_ne_zero
      have hu0 := algMapA4_ne_zero u4_ne_zero
      simp [tGen, t0, t1, t2, T0, T1, T2]; field_simp)
    rw [heq]; exact pow_mem hw1 2
  have hw3 : w3 ∈ (piChartRing 0).range := by
    refine ⟨HomogeneousLocalization.Away.isLocalizationElem (piChartTarget_mem 0) x2_mem,
      awayElem_eq (i := 0) _ _ ?_⟩
    rw [awayToFracA4_piChartRing_isLocElem 0 2, awayToFracA4_isLocElem_𝒮 0 t3_mem]
    have ha0 := algMapA4_ne_zero a4_ne_zero
    have hu0 := algMapA4_ne_zero u4_ne_zero
    simp [piChartTarget, tGen, t0, t3, T0, T3]; field_simp
  have hw4 : w4e ∈ (piChartRing 0).range := by
    have heq : w4e = w3 * w1 := awayElem_eq (i := 0) _ _ (by
      rw [map_mul, awayToFracA4_isLocElem_𝒮 0 t4_mem, awayToFracA4_isLocElem_𝒮 0 t3_mem,
        awayToFracA4_isLocElem_𝒮 0 t1_mem]
      have ha0 := algMapA4_ne_zero a4_ne_zero
      have hu0 := algMapA4_ne_zero u4_ne_zero
      simp [tGen, t0, t1, t3, t4, T0, T1, T3, T4]; field_simp)
    rw [heq]; exact mul_mem hw3 hw1
  let cHom : ℂ →+* HomogeneousLocalization.Away 𝒮 (tGen 0) :=
    (HomogeneousLocalization.fromZeroRingHom 𝒮 (Submonoid.powers (tGen 0))).comp isoS0Hom.hom
  have hc_mem : ∀ c : ℂ, cHom c ∈ (piChartRing 0).range := by
    intro c
    refine ⟨HomogeneousLocalization.fromZeroRingHom (PGr ℂ)
      (Submonoid.powers (piChartTarget 0)) ((isoP0 ℂ).toRingHom c), ?_⟩
    apply awayElem_eq (i := 0)
    have hP0 : MvPolynomial.C c ∈ PGr ℂ (0 • 1) := by
      rw [zero_smul]; exact MvPolynomial.isHomogeneous_C (Fin 3) c
    have hc0 : (⟨algebraMap ℂ A4 c, Subalgebra.algebraMap_mem SSub c⟩ : SSub) ∈ 𝒮 (0 • 1) := by
      rw [zero_smul]; change MvPolynomial.C c ∈ 𝒲 0
      rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
      exact MvPolynomial.isWeightedHomogeneous_C w4 c
    have h1 : HomogeneousLocalization.fromZeroRingHom (PGr ℂ) (Submonoid.powers (piChartTarget 0))
        ((isoP0 ℂ).toRingHom c) =
        HomogeneousLocalization.Away.mk (PGr ℂ) (piChartTarget_mem 0) 0 (MvPolynomial.C c) hP0 := by
      apply HomogeneousLocalization.val_injective
      change (HomogeneousLocalization.mk _).val = _
      rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.Away.val_mk]; rfl
    have h2 : cHom c = HomogeneousLocalization.Away.mk 𝒮 (tGen_mem 0) 0
        ⟨algebraMap ℂ A4 c, Subalgebra.algebraMap_mem SSub c⟩ hc0 := by
      apply HomogeneousLocalization.val_injective
      change (HomogeneousLocalization.mk _).val = _
      rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.Away.val_mk]; rfl
    rw [h1, h2, awayToFracA4_awayMk (tGen 0) (tGen_ne_zero 0) (tGen_mem 0) 0 _ hc0]
    simp only [piChartRing, RingHom.comp_apply]
    rw [awayToFracA4_awayCast (piChartPhi_target 0)
      (by rw [piChartPhi_target 0]; exact tGen_ne_zero 0) (tGen_ne_zero 0)]
    exact (awayToFracA4_map_phiU_mk (piChartTarget_mem 0)
      (by rw [show phiU (piChartTarget 0) = tGen 0 from piChartPhi_target 0]; exact tGen_ne_zero 0)
      0 (MvPolynomial.C c) hP0).trans (by simp)
  have hrepr : HomogeneousLocalization.Away.mk 𝒮 (tGen_mem 0) n s hs =
      MvPolynomial.eval₂Hom cHom ![1, w1, w2, w3, w4e] q := by
    apply awayElem_eq (i := 0)
    rw [awayToFracA4_awayMk (tGen 0) (tGen_ne_zero 0) (tGen_mem 0) n s hs, ← hqs, q.as_sum,
      map_sum, map_sum]
    rw [show (∑ x ∈ q.support, (MvPolynomial.aeval ![t0, t1, t2, t3, t4])
          (MvPolynomial.monomial x (MvPolynomial.coeff x q)) : SSub).1 =
        ∑ x ∈ q.support, ((MvPolynomial.aeval ![t0, t1, t2, t3, t4])
          (MvPolynomial.monomial x (MvPolynomial.coeff x q))).1 from
        map_sum SSub.val (fun x => (MvPolynomial.aeval ![t0, t1, t2, t3, t4])
          (MvPolynomial.monomial x (MvPolynomial.coeff x q))) q.support]
    rw [map_sum, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hdeg : ∑ j : Fin 5, m j = n := by
      have hne : MvPolynomial.coeff m q ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      have hd : Finsupp.degree m = n := by by_contra h; exact hne (hq.coeff_eq_zero h)
      change ∑ j ∈ m.support, m j = n at hd
      rw [← hd]
      exact (Finset.sum_subset (Finset.subset_univ _)
        (fun j _ hj => Finsupp.notMem_support_iff.mp hj)).symm
    have hcval : awayToFracA4 (tGen 0) (tGen_ne_zero 0) (cHom (MvPolynomial.coeff m q)) =
        algebraMap A4 (FractionRing A4) (MvPolynomial.C (MvPolynomial.coeff m q)) := by
      have hc0 : (⟨algebraMap ℂ A4 (MvPolynomial.coeff m q),
          Subalgebra.algebraMap_mem SSub _⟩ : SSub) ∈ 𝒮 (0 • 1) := by
        rw [zero_smul]; change MvPolynomial.C _ ∈ 𝒲 0
        rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
        exact MvPolynomial.isWeightedHomogeneous_C w4 _
      have h2 : cHom (MvPolynomial.coeff m q) = HomogeneousLocalization.Away.mk 𝒮 (tGen_mem 0) 0
          ⟨algebraMap ℂ A4 (MvPolynomial.coeff m q), Subalgebra.algebraMap_mem SSub _⟩ hc0 := by
        apply HomogeneousLocalization.val_injective
        change (HomogeneousLocalization.mk _).val = _
        rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.Away.val_mk]; rfl
      rw [h2, awayToFracA4_awayMk (tGen 0) (tGen_ne_zero 0) (tGen_mem 0) 0 _ hc0]; simp
    simp only [MvPolynomial.aeval_monomial, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_five,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_mul, map_pow, map_one,
      one_pow, _root_.one_mul]
    rw [hcval, awayToFracA4_isLocElem_𝒮 0 t1_mem, awayToFracA4_isLocElem_𝒮 0 t2_mem,
      awayToFracA4_isLocElem_𝒮 0 t3_mem, awayToFracA4_isLocElem_𝒮 0 t4_mem]
    rw [Fin.sum_univ_five] at hdeg
    have ht0_ne : algebraMap A4 (FractionRing A4) T0 ≠ 0 :=
      algMapA4_ne_zero (fun h0 => tGen_ne_zero 0 (Subtype.ext h0))
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, t0, t1, t2, t3, t4]
    rw [show (tGen 0).1 = T0 from rfl]
    rw [show ((algebraMap ℂ SSub) (MvPolynomial.coeff m q)).1 =
      MvPolynomial.C (MvPolynomial.coeff m q) from rfl, ← hdeg]
    simp only [map_mul, map_pow, pow_add, div_pow]
    field_simp
  rw [hrepr]
  change MvPolynomial.eval₂Hom cHom ![1, w1, w2, w3, w4e] q ∈ (piChartRing 0).range
  clear hq hqs hrepr
  induction q using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.eval₂Hom_C]; exact hc_mem c
  | add p₁ p₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | mul_X p j hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    rw [MvPolynomial.eval₂Hom_X']
    fin_cases j
    · exact ⟨1, map_one _⟩
    · exact hw1
    · exact hw2
    · exact hw3
    · exact hw4

lemma bijective_piChartRing_0 : Function.Bijective (piChartRing 0) :=
  ⟨injective_piChartRing_0, surjective_piChartRing_0⟩

lemma injective_piChartRing_2 : Function.Injective (piChartRing 2) := by
  let x1 : P3 ℂ := piChartTarget 2
  let sx1 : Submonoid.powers x1 := ⟨x1, ⟨1, pow_one x1⟩⟩
  let x0x1 : Localization.Away x1 := Localization.mk (MvPolynomial.X 0) sx1
  let ev2 : A4 →ₐ[ℂ] Localization.Away x1 :=
    MvPolynomial.aeval ![algebraMap (P3 ℂ) _ x1, algebraMap (P3 ℂ) _ (MvPolynomial.X 2), x0x1, 1]
  have hev2_t2 : ev2 (tGen 2).1 = algebraMap (P3 ℂ) _ x1 := by
    simp [ev2, tGen, t2, T2, a4, v4]
  have hlift_u : ∀ y : Submonoid.powers (tGen 2),
      IsUnit (ev2.toRingHom.comp SSub.val.toRingHom y) := by
    rintro ⟨y, k, hk⟩
    change tGen 2 ^ k = y at hk
    subst hk
    change IsUnit (ev2 (tGen 2 ^ k).1)
    rw [Subalgebra.coe_pow, map_pow, hev2_t2]
    exact (IsLocalization.map_units (Localization.Away x1) sx1).pow k
  let leftInv2 : HomogeneousLocalization.Away 𝒮 (tGen 2) →+* Localization.Away x1 :=
    (IsLocalization.lift hlift_u).comp (awayValRingHom (tGen 2))
  have hcomp : ∀ z : HomogeneousLocalization.Away (PGr ℂ) (piChartTarget 2),
      leftInv2 (piChartRing 2 z) = z.val := by
    intro z
    obtain ⟨n, p, hp, rfl⟩ :=
      HomogeneousLocalization.Away.mk_surjective (PGr ℂ) (piChartTarget_mem 2) z
    have hval : piChartRing 2 (HomogeneousLocalization.Away.mk (PGr ℂ) (piChartTarget_mem 2) n p
      hp) =
        HomogeneousLocalization.Away.mk 𝒮 (tGen_mem 2) n (phiV p) (phiV.map_mem hp) := by
      apply awayElem_eq (i := 2)
      simp only [piChartRing, RingHom.comp_apply]
      rw [awayToFracA4_awayCast (piChartPhi_target 2)
        (by rw [piChartPhi_target 2]; exact tGen_ne_zero 2) (tGen_ne_zero 2)]
      exact (awayToFracA4_map_phiV_mk (piChartTarget_mem 2)
        (by rw [show phiV (piChartTarget 2) =
          tGen 2 from piChartPhi_target 2]; exact tGen_ne_zero 2)
        n p hp).trans (by
        rw [awayToFracA4_awayMk (tGen 2) (tGen_ne_zero 2) (tGen_mem 2) n (phiV p) (phiV.map_mem hp)]
        have hp' : p ∈ PGr ℂ n := by simpa [smul_eq_mul] using hp
        have h1 : (phiV p).1 = v4 ^ n * MvPolynomial.aeval ![a4 * u4, a4 * v4, z4] p :=
          phiVRing_val_hom hp'
        have h2 : (tGen 2 ^ n).1 = v4 ^ n * (a4 * v4) ^ n := by
          rw [Subalgebra.coe_pow]; simp [tGen, t2, T2]; ring
        rw [h1, h2, map_mul, map_mul, map_pow, map_pow]
        symm
        simpa [piChartTarget] using mul_div_mul_left _ _ (pow_ne_zero n (algMapA4_ne_zero
          v4_ne_zero)))
    rw [hval]
    simp only [leftInv2, awayValRingHom, RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, HomogeneousLocalization.Away.val_mk]
    let st2n : Submonoid.powers (tGen 2) := ⟨tGen 2 ^ n, ⟨n, rfl⟩⟩
    let sx1n : Submonoid.powers x1 := ⟨x1 ^ n, ⟨n, rfl⟩⟩
    change IsLocalization.lift hlift_u (Localization.mk (phiV p) st2n) = Localization.mk p sx1n
    rw [Localization.mk_eq_mk', Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
    have hev_base : ev2.comp (MvPolynomial.aeval ![a4 * u4, a4 * v4, z4]) =
        IsScalarTower.toAlgHom ℂ (P3 ℂ) (Localization.Away x1) := by
      apply MvPolynomial.algHom_ext
      intro j
      match j with
      | 0 =>
        rw [AlgHom.comp_apply, MvPolynomial.aeval_X, IsScalarTower.coe_toAlgHom']
        change ev2 (a4 * u4) = algebraMap (P3 ℂ) (Localization.Away x1) (MvPolynomial.X 0)
        rw [map_mul]
        have ha : ev2 a4 = algebraMap (P3 ℂ) (Localization.Away x1) x1 := by simp [ev2, a4]
        have hu : ev2 u4 = x0x1 := by simp [ev2, u4]
        rw [ha, hu]
        dsimp only [x0x1]
        rw [Localization.mk_eq_mk']
        exact IsLocalization.mk'_spec' (Localization.Away x1) (MvPolynomial.X 0) sx1
      | 1 =>
        rw [AlgHom.comp_apply, MvPolynomial.aeval_X, IsScalarTower.coe_toAlgHom']
        change ev2 (a4 * v4) = algebraMap (P3 ℂ) (Localization.Away x1) x1
        rw [map_mul]
        have ha : ev2 a4 = algebraMap (P3 ℂ) (Localization.Away x1) x1 := by simp [ev2, a4]
        have hv : ev2 v4 = 1 := by simp [ev2, v4]
        rw [ha, hv, _root_.mul_one]
      | 2 =>
        rw [AlgHom.comp_apply, MvPolynomial.aeval_X, IsScalarTower.coe_toAlgHom']
        simp [ev2, z4]
    have hev_phi : ev2 (phiV p).1 = algebraMap (P3 ℂ) (Localization.Away x1) p := by
      have hp' : p ∈ PGr ℂ n := by simpa [smul_eq_mul] using hp
      rw [show (phiV p).1 = (phiVRing p).1 from rfl, phiVRing_val_hom hp', map_mul, map_pow]
      have hv1 : ev2 v4 = 1 := by simp [ev2, v4]
      rw [hv1, one_pow, _root_.one_mul]
      exact AlgHom.congr_fun hev_base p
    have hev_den : ev2 (tGen 2 ^ n).1 = algebraMap (P3 ℂ) (Localization.Away x1) (x1 ^ n) := by
      rw [Subalgebra.coe_pow, map_pow, hev2_t2, map_pow]
    change ev2 (phiV p).1 = ev2 (tGen 2 ^ n).1 *
      IsLocalization.mk' (Localization.Away x1) p sx1n
    rw [hev_phi, hev_den]
    exact (IsLocalization.mk'_spec' (Localization.Away x1) p sx1n).symm
  intro z₁ z₂ h
  apply HomogeneousLocalization.val_injective
  rw [← hcomp z₁, ← hcomp z₂, h]

lemma surjective_piChartRing_2 : Function.Surjective (piChartRing 2) := by
  intro z
  obtain ⟨n, s, hs, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒮 (tGen_mem 2) z
  have hs' : s ∈ 𝒮 n := by simpa [smul_eq_mul] using hs
  obtain ⟨q, hq, hqs⟩ := exists_hom_poly_SSub hs'
  let w0 := HomogeneousLocalization.Away.isLocalizationElem (tGen_mem 2) t0_mem
  let w1 := HomogeneousLocalization.Away.isLocalizationElem (tGen_mem 2) t1_mem
  let w3 := HomogeneousLocalization.Away.isLocalizationElem (tGen_mem 2) t3_mem
  let w4e := HomogeneousLocalization.Away.isLocalizationElem (tGen_mem 2) t4_mem
  have hw1 : w1 ∈ (piChartRing 2).range := by
    refine ⟨HomogeneousLocalization.Away.isLocalizationElem (piChartTarget_mem 2) x0_mem,
      awayElem_eq (i := 2) _ _ ?_⟩
    rw [awayToFracA4_piChartRing_isLocElem 2 0, awayToFracA4_isLocElem_𝒮 2 t1_mem]
    have ha0 := algMapA4_ne_zero a4_ne_zero
    have hv0 := algMapA4_ne_zero v4_ne_zero
    simp [piChartTarget, tGen, t1, t2, T1, T2]; field_simp
  have hw0 : w0 ∈ (piChartRing 2).range := by
    have heq : w0 = w1 ^ 2 := awayElem_eq (i := 2) _ _ (by
      rw [map_pow, awayToFracA4_isLocElem_𝒮 2 t0_mem, awayToFracA4_isLocElem_𝒮 2 t1_mem]
      have ha0 := algMapA4_ne_zero a4_ne_zero
      have hv0 := algMapA4_ne_zero v4_ne_zero
      simp [tGen, t0, t1, t2, T0, T1, T2]; field_simp)
    rw [heq]; exact pow_mem hw1 2
  have hw4 : w4e ∈ (piChartRing 2).range := by
    refine ⟨HomogeneousLocalization.Away.isLocalizationElem (piChartTarget_mem 2) x2_mem,
      awayElem_eq (i := 2) _ _ ?_⟩
    rw [awayToFracA4_piChartRing_isLocElem 2 2, awayToFracA4_isLocElem_𝒮 2 t4_mem]
    have ha0 := algMapA4_ne_zero a4_ne_zero
    have hv0 := algMapA4_ne_zero v4_ne_zero
    simp [piChartTarget, tGen, t2, t4, T2, T4]; field_simp
  have hw3 : w3 ∈ (piChartRing 2).range := by
    have heq : w3 = w4e * w1 := awayElem_eq (i := 2) _ _ (by
      rw [map_mul, awayToFracA4_isLocElem_𝒮 2 t3_mem, awayToFracA4_isLocElem_𝒮 2 t4_mem,
        awayToFracA4_isLocElem_𝒮 2 t1_mem]
      have ha0 := algMapA4_ne_zero a4_ne_zero
      have hv0 := algMapA4_ne_zero v4_ne_zero
      simp [tGen, t1, t2, t3, t4, T1, T2, T3, T4]; field_simp)
    rw [heq]; exact mul_mem hw4 hw1
  let cHom : ℂ →+* HomogeneousLocalization.Away 𝒮 (tGen 2) :=
    (HomogeneousLocalization.fromZeroRingHom 𝒮 (Submonoid.powers (tGen 2))).comp isoS0Hom.hom
  have hc_mem : ∀ c : ℂ, cHom c ∈ (piChartRing 2).range := by
    intro c
    refine ⟨HomogeneousLocalization.fromZeroRingHom (PGr ℂ)
      (Submonoid.powers (piChartTarget 2)) ((isoP0 ℂ).toRingHom c), ?_⟩
    apply awayElem_eq (i := 2)
    have hP0 : MvPolynomial.C c ∈ PGr ℂ (0 • 1) := by
      rw [zero_smul]; exact MvPolynomial.isHomogeneous_C (Fin 3) c
    have hc0 : (⟨algebraMap ℂ A4 c, Subalgebra.algebraMap_mem SSub c⟩ : SSub) ∈ 𝒮 (0 • 1) := by
      rw [zero_smul]; change MvPolynomial.C c ∈ 𝒲 0
      rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
      exact MvPolynomial.isWeightedHomogeneous_C w4 c
    have h1 : HomogeneousLocalization.fromZeroRingHom (PGr ℂ) (Submonoid.powers (piChartTarget 2))
        ((isoP0 ℂ).toRingHom c) =
        HomogeneousLocalization.Away.mk (PGr ℂ) (piChartTarget_mem 2) 0 (MvPolynomial.C c) hP0 := by
      apply HomogeneousLocalization.val_injective
      change (HomogeneousLocalization.mk _).val = _
      rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.Away.val_mk]; rfl
    have h2 : cHom c = HomogeneousLocalization.Away.mk 𝒮 (tGen_mem 2) 0
        ⟨algebraMap ℂ A4 c, Subalgebra.algebraMap_mem SSub c⟩ hc0 := by
      apply HomogeneousLocalization.val_injective
      change (HomogeneousLocalization.mk _).val = _
      rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.Away.val_mk]; rfl
    rw [h1, h2, awayToFracA4_awayMk (tGen 2) (tGen_ne_zero 2) (tGen_mem 2) 0 _ hc0]
    simp only [piChartRing, RingHom.comp_apply]
    rw [awayToFracA4_awayCast (piChartPhi_target 2)
      (by rw [piChartPhi_target 2]; exact tGen_ne_zero 2) (tGen_ne_zero 2)]
    exact (awayToFracA4_map_phiV_mk (piChartTarget_mem 2)
      (by rw [show phiV (piChartTarget 2) = tGen 2 from piChartPhi_target 2]; exact tGen_ne_zero 2)
      0 (MvPolynomial.C c) hP0).trans (by simp)
  have hrepr : HomogeneousLocalization.Away.mk 𝒮 (tGen_mem 2) n s hs =
      MvPolynomial.eval₂Hom cHom ![w0, w1, 1, w3, w4e] q := by
    apply awayElem_eq (i := 2)
    rw [awayToFracA4_awayMk (tGen 2) (tGen_ne_zero 2) (tGen_mem 2) n s hs, ← hqs, q.as_sum,
      map_sum, map_sum]
    rw [show (∑ x ∈ q.support, (MvPolynomial.aeval ![t0, t1, t2, t3, t4])
          (MvPolynomial.monomial x (MvPolynomial.coeff x q)) : SSub).1 =
        ∑ x ∈ q.support, ((MvPolynomial.aeval ![t0, t1, t2, t3, t4])
          (MvPolynomial.monomial x (MvPolynomial.coeff x q))).1 from
        map_sum SSub.val (fun x => (MvPolynomial.aeval ![t0, t1, t2, t3, t4])
          (MvPolynomial.monomial x (MvPolynomial.coeff x q))) q.support]
    rw [map_sum, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hdeg : ∑ j : Fin 5, m j = n := by
      have hne : MvPolynomial.coeff m q ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      have hd : Finsupp.degree m = n := by by_contra h; exact hne (hq.coeff_eq_zero h)
      change ∑ j ∈ m.support, m j = n at hd
      rw [← hd]
      exact (Finset.sum_subset (Finset.subset_univ _)
        (fun j _ hj => Finsupp.notMem_support_iff.mp hj)).symm
    have hcval : awayToFracA4 (tGen 2) (tGen_ne_zero 2) (cHom (MvPolynomial.coeff m q)) =
        algebraMap A4 (FractionRing A4) (MvPolynomial.C (MvPolynomial.coeff m q)) := by
      have hc0 : (⟨algebraMap ℂ A4 (MvPolynomial.coeff m q),
          Subalgebra.algebraMap_mem SSub _⟩ : SSub) ∈ 𝒮 (0 • 1) := by
        rw [zero_smul]; change MvPolynomial.C _ ∈ 𝒲 0
        rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
        exact MvPolynomial.isWeightedHomogeneous_C w4 _
      have h2 : cHom (MvPolynomial.coeff m q) = HomogeneousLocalization.Away.mk 𝒮 (tGen_mem 2) 0
          ⟨algebraMap ℂ A4 (MvPolynomial.coeff m q), Subalgebra.algebraMap_mem SSub _⟩ hc0 := by
        apply HomogeneousLocalization.val_injective
        change (HomogeneousLocalization.mk _).val = _
        rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.Away.val_mk]; rfl
      rw [h2, awayToFracA4_awayMk (tGen 2) (tGen_ne_zero 2) (tGen_mem 2) 0 _ hc0]; simp
    simp only [MvPolynomial.aeval_monomial, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_five,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_mul, map_pow, map_one,
      one_pow, _root_.mul_one]
    rw [hcval, awayToFracA4_isLocElem_𝒮 2 t0_mem, awayToFracA4_isLocElem_𝒮 2 t1_mem,
      awayToFracA4_isLocElem_𝒮 2 t3_mem, awayToFracA4_isLocElem_𝒮 2 t4_mem]
    rw [Fin.sum_univ_five] at hdeg
    have ht2_ne : algebraMap A4 (FractionRing A4) T2 ≠ 0 :=
      algMapA4_ne_zero (fun h0 => tGen_ne_zero 2 (Subtype.ext h0))
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, t0, t1, t2, t3, t4]
    rw [show (tGen 2).1 = T2 from rfl]
    rw [show ((algebraMap ℂ SSub) (MvPolynomial.coeff m q)).1 =
      MvPolynomial.C (MvPolynomial.coeff m q) from rfl, ← hdeg]
    simp only [map_mul, map_pow, pow_add, div_pow]
    field_simp
  rw [hrepr]
  change MvPolynomial.eval₂Hom cHom ![w0, w1, 1, w3, w4e] q ∈ (piChartRing 2).range
  clear hq hqs hrepr
  induction q using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.eval₂Hom_C]; exact hc_mem c
  | add p₁ p₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | mul_X p j hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    rw [MvPolynomial.eval₂Hom_X']
    fin_cases j
    · exact hw0
    · exact hw1
    · exact ⟨1, map_one _⟩
    · exact hw3
    · exact hw4

lemma bijective_piChartRing_2 : Function.Bijective (piChartRing 2) :=
  ⟨injective_piChartRing_2, surjective_piChartRing_2⟩

def piRestr : U_X.toScheme ⟶ U_P.toScheme :=
  piX.resLE U_P U_X (le_of_eq piX_preimage_U_P.symm)

lemma piRestr_comp_ι : piRestr ≫ U_P.ι = U_X.ι ≫ piX := by
  simp [piRestr]

instance instIsIso_piRestr : IsIso piRestr := by
  rw [← MorphismProperty.isomorphisms.iff]
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms Scheme) fun x => ?_
  have hx : x.1 ∈ Proj.basicOpen (PGr ℂ) (MvPolynomial.X 0) ∨
      x.1 ∈ Proj.basicOpen (PGr ℂ) (MvPolynomial.X 1) := x.2
  rcases hx with hx0 | hx1
  · let V : U_P.toScheme.Opens := U_P.ι ⁻¹ᵁ Proj.basicOpen (PGr ℂ) (MvPolynomial.X 0)
    refine ⟨V, hx0, ?_⟩
    rw [MorphismProperty.isomorphisms.iff]
    have hpre : piRestr ⁻¹ᵁ V = U_X.ι ⁻¹ᵁ Proj.basicOpen 𝒮 t0 := by
      dsimp only [V]
      change (piRestr ≫ U_P.ι) ⁻¹ᵁ Proj.basicOpen (PGr ℂ) (MvPolynomial.X 0) = _
      rw [piRestr_comp_ι]
      change U_X.ι ⁻¹ᵁ (piX ⁻¹ᵁ Proj.basicOpen (PGr ℂ) (MvPolynomial.X 0)) = _
      rw [piX_preimage_basicOpen_X0]
    let eV : V.toScheme ≅ (Proj.basicOpen (PGr ℂ) (piChartTarget 0)).toScheme :=
      IsOpenImmersion.isoOfRangeEq (V.ι ≫ U_P.ι) (Proj.basicOpen (PGr ℂ) (piChartTarget 0)).ι
        (by
          ext y
          simp only [Set.mem_range, Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply, V]
          constructor
          · rintro ⟨⟨⟨a, _⟩, ha0⟩, rfl⟩; exact ⟨⟨a, ha0⟩, rfl⟩
          · rintro ⟨⟨a, ha0⟩, rfl⟩; exact ⟨⟨⟨a, Or.inl ha0⟩, ha0⟩, rfl⟩)
    let eW : (piRestr ⁻¹ᵁ V).toScheme ≅ (Proj.basicOpen 𝒮 (tGen 0)).toScheme :=
      IsOpenImmersion.isoOfRangeEq ((piRestr ⁻¹ᵁ V).ι ≫ U_X.ι) (Proj.basicOpen 𝒮 (tGen 0)).ι
        (by
          ext y
          simp only [Set.mem_range, Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply]
          constructor
          · rintro ⟨⟨⟨a, haU⟩, haV⟩, rfl⟩
            have ha0 : a ∈ Proj.basicOpen 𝒮 (tGen 0) := by
              have hmem : (⟨a, haU⟩ : U_X.toScheme) ∈ U_X.ι ⁻¹ᵁ Proj.basicOpen 𝒮 t0 :=
                hpre ▸ haV
              exact hmem
            exact ⟨⟨a, ha0⟩, rfl⟩
          · rintro ⟨⟨a, ha0⟩, rfl⟩
            have haV : (⟨a, Or.inl ha0⟩ : U_X.toScheme) ∈ piRestr ⁻¹ᵁ V := by
              rw [hpre]; exact ha0
            exact ⟨⟨⟨a, Or.inl ha0⟩, haV⟩, rfl⟩)
    let eSpecX : (Proj.basicOpen 𝒮 (tGen 0)).toScheme ≅
        Spec (.of (HomogeneousLocalization.Away 𝒮 (tGen 0))) :=
      Proj.basicOpenIsoSpec 𝒮 (tGen 0) (tGen_mem 0) one_pos
    let eSpecP : (Proj.basicOpen (PGr ℂ) (piChartTarget 0)).toScheme ≅
        Spec (.of (HomogeneousLocalization.Away (PGr ℂ) (piChartTarget 0))) :=
      Proj.basicOpenIsoSpec (PGr ℂ) (piChartTarget 0) (piChartTarget_mem 0) one_pos
    have hfac : piRestr ∣_ V = eW.hom ≫ eSpecX.hom ≫
        Spec.map (CommRingCat.ofHom (piChartRing 0)) ≫ eSpecP.inv ≫ eV.inv := by
      rw [← cancel_mono (V.ι ≫ U_P.ι)]
      have h1 : (piRestr ∣_ V) ≫ V.ι ≫ U_P.ι = (piRestr ⁻¹ᵁ V).ι ≫ U_X.ι ≫ piX := by
        rw [← Category.assoc, ← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.resLE_comp_ι,
          Category.assoc, piRestr_comp_ι]
      have h2 : eV.inv ≫ V.ι ≫ U_P.ι = (Proj.basicOpen (PGr ℂ) (piChartTarget 0)).ι := by
        rw [Iso.inv_comp_eq]; exact (IsOpenImmersion.isoOfRangeEq_hom_fac ..).symm
      have h3 : eW.hom ≫ (Proj.basicOpen 𝒮 (tGen 0)).ι = (piRestr ⁻¹ᵁ V).ι ≫ U_X.ι :=
        IsOpenImmersion.isoOfRangeEq_hom_fac ..
      rw [h1, Category.assoc, Category.assoc, Category.assoc, Category.assoc, h2,
        Proj.basicOpenIsoSpec_inv_ι]
      have h4 : eSpecX.hom ≫ Spec.map (CommRingCat.ofHom (piChartRing 0)) ≫
          Proj.awayι (PGr ℂ) (piChartTarget 0) (piChartTarget_mem 0) one_pos =
          (Proj.basicOpen 𝒮 (tGen 0)).ι ≫ piX := by
        rw [← Iso.eq_inv_comp, ← Category.assoc, Proj.basicOpenIsoSpec_inv_ι]
        exact (covX_comp_piX 0).symm
      rw [h4, ← Category.assoc, ← Category.assoc, h3]
    rw [hfac]
    have : IsIso (Spec.map (CommRingCat.ofHom (piChartRing 0))) :=
      isIso_SpecMap_iff.mpr bijective_piChartRing_0
    infer_instance
  · let V : U_P.toScheme.Opens := U_P.ι ⁻¹ᵁ Proj.basicOpen (PGr ℂ) (MvPolynomial.X 1)
    refine ⟨V, hx1, ?_⟩
    rw [MorphismProperty.isomorphisms.iff]
    have hpre : piRestr ⁻¹ᵁ V = U_X.ι ⁻¹ᵁ Proj.basicOpen 𝒮 t2 := by
      dsimp only [V]
      change (piRestr ≫ U_P.ι) ⁻¹ᵁ Proj.basicOpen (PGr ℂ) (MvPolynomial.X 1) = _
      rw [piRestr_comp_ι]
      change U_X.ι ⁻¹ᵁ (piX ⁻¹ᵁ Proj.basicOpen (PGr ℂ) (MvPolynomial.X 1)) = _
      rw [piX_preimage_basicOpen_X1]
    let eV : V.toScheme ≅ (Proj.basicOpen (PGr ℂ) (piChartTarget 2)).toScheme :=
      IsOpenImmersion.isoOfRangeEq (V.ι ≫ U_P.ι) (Proj.basicOpen (PGr ℂ) (piChartTarget 2)).ι
        (by
          ext y
          simp only [Set.mem_range, Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply, V]
          constructor
          · rintro ⟨⟨⟨a, _⟩, ha1⟩, rfl⟩; exact ⟨⟨a, ha1⟩, rfl⟩
          · rintro ⟨⟨a, ha1⟩, rfl⟩; exact ⟨⟨⟨a, Or.inr ha1⟩, ha1⟩, rfl⟩)
    let eW : (piRestr ⁻¹ᵁ V).toScheme ≅ (Proj.basicOpen 𝒮 (tGen 2)).toScheme :=
      IsOpenImmersion.isoOfRangeEq ((piRestr ⁻¹ᵁ V).ι ≫ U_X.ι) (Proj.basicOpen 𝒮 (tGen 2)).ι
        (by
          ext y
          simp only [Set.mem_range, Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply]
          constructor
          · rintro ⟨⟨⟨a, haU⟩, haV⟩, rfl⟩
            have ha2 : a ∈ Proj.basicOpen 𝒮 (tGen 2) := by
              have hmem : (⟨a, haU⟩ : U_X.toScheme) ∈ U_X.ι ⁻¹ᵁ Proj.basicOpen 𝒮 t2 :=
                hpre ▸ haV
              exact hmem
            exact ⟨⟨a, ha2⟩, rfl⟩
          · rintro ⟨⟨a, ha2⟩, rfl⟩
            have haV : (⟨a, Or.inr ha2⟩ : U_X.toScheme) ∈ piRestr ⁻¹ᵁ V := by
              rw [hpre]; exact ha2
            exact ⟨⟨⟨a, Or.inr ha2⟩, haV⟩, rfl⟩)
    let eSpecX : (Proj.basicOpen 𝒮 (tGen 2)).toScheme ≅
        Spec (.of (HomogeneousLocalization.Away 𝒮 (tGen 2))) :=
      Proj.basicOpenIsoSpec 𝒮 (tGen 2) (tGen_mem 2) one_pos
    let eSpecP : (Proj.basicOpen (PGr ℂ) (piChartTarget 2)).toScheme ≅
        Spec (.of (HomogeneousLocalization.Away (PGr ℂ) (piChartTarget 2))) :=
      Proj.basicOpenIsoSpec (PGr ℂ) (piChartTarget 2) (piChartTarget_mem 2) one_pos
    have hfac : piRestr ∣_ V = eW.hom ≫ eSpecX.hom ≫
        Spec.map (CommRingCat.ofHom (piChartRing 2)) ≫ eSpecP.inv ≫ eV.inv := by
      rw [← cancel_mono (V.ι ≫ U_P.ι)]
      have h1 : (piRestr ∣_ V) ≫ V.ι ≫ U_P.ι = (piRestr ⁻¹ᵁ V).ι ≫ U_X.ι ≫ piX := by
        rw [← Category.assoc, ← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.resLE_comp_ι,
          Category.assoc, piRestr_comp_ι]
      have h2 : eV.inv ≫ V.ι ≫ U_P.ι = (Proj.basicOpen (PGr ℂ) (piChartTarget 2)).ι := by
        rw [Iso.inv_comp_eq]; exact (IsOpenImmersion.isoOfRangeEq_hom_fac ..).symm
      have h3 : eW.hom ≫ (Proj.basicOpen 𝒮 (tGen 2)).ι = (piRestr ⁻¹ᵁ V).ι ≫ U_X.ι :=
        IsOpenImmersion.isoOfRangeEq_hom_fac ..
      rw [h1, Category.assoc, Category.assoc, Category.assoc, Category.assoc, h2,
        Proj.basicOpenIsoSpec_inv_ι]
      have h4 : eSpecX.hom ≫ Spec.map (CommRingCat.ofHom (piChartRing 2)) ≫
          Proj.awayι (PGr ℂ) (piChartTarget 2) (piChartTarget_mem 2) one_pos =
          (Proj.basicOpen 𝒮 (tGen 2)).ι ≫ piX := by
        rw [← Iso.eq_inv_comp, ← Category.assoc, Proj.basicOpenIsoSpec_inv_ι]
        exact (covX_comp_piX 2).symm
      rw [h4, ← Category.assoc, ← Category.assoc, h3]
    rw [hfac]
    have : IsIso (Spec.map (CommRingCat.ofHom (piChartRing 2))) :=
      isIso_SpecMap_iff.mpr bijective_piChartRing_2
    infer_instance

def piIso : U_X.toScheme ≅ U_P.toScheme := asIso piRestr

lemma piIso_hom_comp : piIso.hom ≫ U_P.ι = U_X.ι ≫ piX := piRestr_comp_ι

lemma piIso_inv_comp_piX : piIso.inv ≫ U_X.ι ≫ piX = U_P.ι := by
  rw [← piIso_hom_comp, Iso.inv_hom_id_assoc]

-- Explicit ℂ-points `p0Pt : S₀ ⟶ P2`, `e1Pt : S₀ ⟶ X`, `e2Pt : S₀ ⟶ X`
def p0Ring : HomogeneousLocalization.Away (PGr ℂ) (piChartTarget 3) →+* ℂ :=
  (IsLocalization.lift (M := Submonoid.powers (piChartTarget 3))
    (g := (MvPolynomial.aeval ![0, 0, (1 : ℂ)]).toRingHom)
    (fun ⟨y, k, hk⟩ => by
      change (piChartTarget 3) ^ k = y at hk
      subst hk; simp [piChartTarget])).comp
    (awayValRingHomP3 (piChartTarget 3))

def e1Ring : HomogeneousLocalization.Away 𝒮 (tGen 3) →+* ℂ :=
  (IsLocalization.lift (M := Submonoid.powers (tGen 3))
    (g := (MvPolynomial.aeval ![0, 1, 1, (0 : ℂ)]).toRingHom.comp SSub.val.toRingHom)
    (fun ⟨y, k, hk⟩ => by
      change tGen 3 ^ k = y at hk
      subst hk
      change IsUnit (MvPolynomial.aeval ![0, 1, 1, (0 : ℂ)] (tGen 3 ^ k).1)
      rw [Subalgebra.coe_pow]
      simp [tGen, t3, T3, z4, u4])).comp
    (awayValRingHom (tGen 3))

def e2Ring : HomogeneousLocalization.Away 𝒮 (tGen 4) →+* ℂ :=
  (IsLocalization.lift (M := Submonoid.powers (tGen 4))
    (g := (MvPolynomial.aeval ![0, 1, 0, (1 : ℂ)]).toRingHom.comp SSub.val.toRingHom)
    (fun ⟨y, k, hk⟩ => by
      change tGen 4 ^ k = y at hk
      subst hk
      change IsUnit (MvPolynomial.aeval ![0, 1, 0, (1 : ℂ)] (tGen 4 ^ k).1)
      rw [Subalgebra.coe_pow]
      simp [tGen, t4, T4, z4, v4])).comp
    (awayValRingHom (tGen 4))

def p0Pt : S₀ ⟶ P2 :=
  Spec.map (CommRingCat.ofHom p0Ring) ≫
    Proj.awayι (PGr ℂ) (piChartTarget 3) (piChartTarget_mem 3) one_pos

def e1Pt : S₀ ⟶ X :=
  Spec.map (CommRingCat.ofHom e1Ring) ≫ Proj.awayι 𝒮 (tGen 3) (tGen_mem 3) one_pos

def e2Pt : S₀ ⟶ X :=
  Spec.map (CommRingCat.ofHom e2Ring) ≫ Proj.awayι 𝒮 (tGen 4) (tGen_mem 4) one_pos

lemma p0Ring_mk (n : ℕ) (p : P3 ℂ) (hp : p ∈ PGr ℂ (n • 1)) :
    p0Ring (HomogeneousLocalization.Away.mk (PGr ℂ) (piChartTarget_mem 3) n p hp) =
      MvPolynomial.aeval ![0, 0, (1 : ℂ)] p := by
  simp only [p0Ring, awayValRingHomP3, RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, HomogeneousLocalization.Away.val_mk]
  rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  simp [piChartTarget]

lemma e1Ring_mk (n : ℕ) (s : SSub) (hs : s ∈ 𝒮 (n • 1)) :
    e1Ring (HomogeneousLocalization.Away.mk 𝒮 (tGen_mem 3) n s hs) =
      MvPolynomial.aeval ![0, 1, 1, (0 : ℂ)] s.1 := by
  simp only [e1Ring, awayValRingHom, RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, HomogeneousLocalization.Away.val_mk]
  rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  simp [tGen, t3, T3, z4, u4]

lemma e2Ring_mk (n : ℕ) (s : SSub) (hs : s ∈ 𝒮 (n • 1)) :
    e2Ring (HomogeneousLocalization.Away.mk 𝒮 (tGen_mem 4) n s hs) =
      MvPolynomial.aeval ![0, 1, 0, (1 : ℂ)] s.1 := by
  simp only [e2Ring, awayValRingHom, RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, HomogeneousLocalization.Away.val_mk]
  rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  simp [tGen, t4, T4, z4, v4]

lemma e1Pt_comp_piX : e1Pt ≫ piX = p0Pt := by
  dsimp only [e1Pt, p0Pt]
  rw [Category.assoc, covX_comp_piX 3]
  dsimp only [piChartHom]
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hring : e1Ring.comp (piChartRing 3) = p0Ring := by
    refine RingHom.ext fun z => ?_
    obtain ⟨n, p, hp, rfl⟩ :=
      HomogeneousLocalization.Away.mk_surjective (PGr ℂ) (piChartTarget_mem 3) z
    rw [RingHom.comp_apply, p0Ring_mk]
    have hval : piChartRing 3 (HomogeneousLocalization.Away.mk (PGr ℂ) (piChartTarget_mem 3) n p
      hp) =
        HomogeneousLocalization.Away.mk 𝒮 (tGen_mem 3) n (phiU p) (phiU.map_mem hp) := by
      apply awayElem_eq (i := 3)
      simp only [piChartRing, RingHom.comp_apply]
      rw [awayToFracA4_awayCast (piChartPhi_target 3)
        (by rw [piChartPhi_target 3]; exact tGen_ne_zero 3) (tGen_ne_zero 3)]
      exact (awayToFracA4_map_phiU_mk (piChartTarget_mem 3)
        (by rw [show phiU (piChartTarget 3) =
          tGen 3 from piChartPhi_target 3]; exact tGen_ne_zero 3)
        n p hp).trans (by
        rw [awayToFracA4_awayMk (tGen 3) (tGen_ne_zero 3) (tGen_mem 3) n (phiU p) (phiU.map_mem hp)]
        have hp' : p ∈ PGr ℂ n := by simpa [smul_eq_mul] using hp
        have h1 : (phiU p).1 = u4 ^ n * MvPolynomial.aeval ![a4 * u4, a4 * v4, z4] p :=
          phiURing_val_hom hp'
        have h2 : (tGen 3 ^ n).1 = u4 ^ n * z4 ^ n := by
          rw [Subalgebra.coe_pow]; simp [tGen, t3, T3]; ring
        rw [h1, h2, map_mul, map_mul, map_pow, map_pow]
        symm
        simpa [piChartTarget] using mul_div_mul_left _ _ (pow_ne_zero n (algMapA4_ne_zero
          u4_ne_zero)))
    rw [hval, e1Ring_mk]
    have hp' : p ∈ PGr ℂ n := by simpa [smul_eq_mul] using hp
    rw [show (phiU p).1 = (phiURing p).1 from rfl, phiURing_val_hom hp', map_mul, map_pow]
    have hu : MvPolynomial.aeval ![0, 1, 1, (0 : ℂ)] u4 = 1 := by simp [u4]
    rw [hu, one_pow, _root_.one_mul]
    have hcomp : (MvPolynomial.aeval ![0, 1, 1, (0 : ℂ)]).comp (MvPolynomial.aeval ![a4 * u4,
      a4 * v4, z4]) =
        MvPolynomial.aeval ![0, 0, (1 : ℂ)] := by
      apply MvPolynomial.algHom_ext; intro j; fin_cases j <;> simp [a4, z4, u4, v4]
    exact AlgHom.congr_fun hcomp p
  rw [hring]

def p0Ring4 : HomogeneousLocalization.Away (PGr ℂ) (piChartTarget 4) →+* ℂ :=
  (IsLocalization.lift (M := Submonoid.powers (piChartTarget 4))
    (g := (MvPolynomial.aeval ![0, 0, (1 : ℂ)]).toRingHom)
    (fun ⟨y, k, hk⟩ => by
      change (piChartTarget 4) ^ k = y at hk
      subst hk; simp [piChartTarget])).comp
    (awayValRingHomP3 (piChartTarget 4))

lemma p0Ring4_mk (n : ℕ) (p : P3 ℂ) (hp : p ∈ PGr ℂ (n • 1)) :
    p0Ring4 (HomogeneousLocalization.Away.mk (PGr ℂ) (piChartTarget_mem 4) n p hp) =
      MvPolynomial.aeval ![0, 0, (1 : ℂ)] p := by
  simp only [p0Ring4, awayValRingHomP3, RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, HomogeneousLocalization.Away.val_mk]
  rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  simp [piChartTarget]

lemma e2Pt_comp_piX : e2Pt ≫ piX = p0Pt := by
  dsimp only [e2Pt, p0Pt]
  rw [Category.assoc, covX_comp_piX 4]
  dsimp only [piChartHom]
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hring : e2Ring.comp (piChartRing 4) = p0Ring4 := by
    refine RingHom.ext fun z => ?_
    obtain ⟨n, p, hp, rfl⟩ :=
      HomogeneousLocalization.Away.mk_surjective (PGr ℂ) (piChartTarget_mem 4) z
    rw [RingHom.comp_apply, p0Ring4_mk]
    have hval : piChartRing 4 (HomogeneousLocalization.Away.mk (PGr ℂ) (piChartTarget_mem 4) n p
      hp) =
        HomogeneousLocalization.Away.mk 𝒮 (tGen_mem 4) n (phiV p) (phiV.map_mem hp) := by
      apply awayElem_eq (i := 4)
      simp only [piChartRing, RingHom.comp_apply]
      rw [awayToFracA4_awayCast (piChartPhi_target 4)
        (by rw [piChartPhi_target 4]; exact tGen_ne_zero 4) (tGen_ne_zero 4)]
      exact (awayToFracA4_map_phiV_mk (piChartTarget_mem 4)
        (by rw [show phiV (piChartTarget 4) =
          tGen 4 from piChartPhi_target 4]; exact tGen_ne_zero 4)
        n p hp).trans (by
        rw [awayToFracA4_awayMk (tGen 4) (tGen_ne_zero 4) (tGen_mem 4) n (phiV p) (phiV.map_mem hp)]
        have hp' : p ∈ PGr ℂ n := by simpa [smul_eq_mul] using hp
        have h1 : (phiV p).1 = v4 ^ n * MvPolynomial.aeval ![a4 * u4, a4 * v4, z4] p :=
          phiVRing_val_hom hp'
        have h2 : (tGen 4 ^ n).1 = v4 ^ n * z4 ^ n := by
          rw [Subalgebra.coe_pow]; simp [tGen, t4, T4]; ring
        rw [h1, h2, map_mul, map_mul, map_pow, map_pow]
        symm
        simpa [piChartTarget] using mul_div_mul_left _ _ (pow_ne_zero n (algMapA4_ne_zero
          v4_ne_zero)))
    rw [hval, e2Ring_mk]
    have hp' : p ∈ PGr ℂ n := by simpa [smul_eq_mul] using hp
    rw [show (phiV p).1 = (phiVRing p).1 from rfl, phiVRing_val_hom hp', map_mul, map_pow]
    have hv : MvPolynomial.aeval ![0, 1, 0, (1 : ℂ)] v4 = 1 := by simp [v4]
    rw [hv, one_pow, _root_.one_mul]
    have hcomp : (MvPolynomial.aeval ![0, 1, 0, (1 : ℂ)]).comp (MvPolynomial.aeval ![a4 * u4,
      a4 * v4, z4]) =
        MvPolynomial.aeval ![0, 0, (1 : ℂ)] := by
      apply MvPolynomial.algHom_ext; intro j; fin_cases j <;> simp [a4, z4, u4, v4]
    exact AlgHom.congr_fun hcomp p
  rw [hring]
  rfl

lemma p0Pt_over : p0Pt ≫ (P2 ↘ S₀) = 𝟙 S₀ := by
  change (Spec.map (CommRingCat.ofHom p0Ring) ≫
      Proj.awayι (PGr ℂ) (piChartTarget 3) (piChartTarget_mem 3) one_pos) ≫
      (Proj.toSpecZero (PGr ℂ) ≫ Spec.map (CommRingCat.ofHom (isoP0 ℂ).toRingHom)) = 𝟙 S₀
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  have h : p0Ring.comp ((HomogeneousLocalization.fromZeroRingHom (PGr ℂ)
      (Submonoid.powers (piChartTarget 3))).comp (isoP0 ℂ).toRingHom) = RingHom.id ℂ := by
    refine RingHom.ext fun c => ?_
    have hP0 : MvPolynomial.C c ∈ PGr ℂ (0 • 1) := by
      rw [zero_smul]; exact MvPolynomial.isHomogeneous_C (Fin 3) c
    have h1 : HomogeneousLocalization.fromZeroRingHom (PGr ℂ)
        (Submonoid.powers (piChartTarget 3)) ((isoP0 ℂ).toRingHom c) =
        HomogeneousLocalization.Away.mk (PGr ℂ) (piChartTarget_mem 3) 0 (MvPolynomial.C c) hP0 := by
      apply HomogeneousLocalization.val_injective
      change (HomogeneousLocalization.mk _).val = _
      rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.Away.val_mk]; rfl
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [h1, p0Ring_mk]; simp
  rw [h]; exact Spec.map_id _

lemma e1Pt_over : e1Pt ≫ (X ↘ S₀) = 𝟙 S₀ := by
  rw [← piX_over, ← Category.assoc, e1Pt_comp_piX, p0Pt_over]

lemma e2Pt_over : e2Pt ≫ (X ↘ S₀) = 𝟙 S₀ := by
  rw [← piX_over, ← Category.assoc, e2Pt_comp_piX, p0Pt_over]

lemma e1Pt_ne_e2Pt : e1Pt.base default ≠ e2Pt.base default := by
  intro heq
  have hmem1 : e1Pt.base default ∈ Proj.basicOpen 𝒮 (tGen 3) := by
    rw [← Proj.opensRange_awayι 𝒮 (tGen 3) (tGen_mem 3) one_pos]
    exact ⟨(Spec.map (CommRingCat.ofHom e1Ring)).base default, rfl⟩
  rw [heq] at hmem1
  have hmem2 : (Spec.map (CommRingCat.ofHom e2Ring)).base default ∈
      Proj.awayι 𝒮 (tGen 4) (tGen_mem 4) one_pos ⁻¹ᵁ Proj.basicOpen 𝒮 (tGen 3) := hmem1
  rw [Proj.awayι_preimage_basicOpen 𝒮 (tGen_mem 4) one_pos (tGen_mem 3) one_pos] at hmem2
  let pt0 : PrimeSpectrum ℂ := (default : Spec (.of ℂ))
  have hmem3 : PrimeSpectrum.comap e2Ring pt0 ∈
      PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem (tGen_mem 4)
        (tGen_mem 3)) :=
    hmem2
  rw [PrimeSpectrum.mem_basicOpen] at hmem3
  have hne : e2Ring (HomogeneousLocalization.Away.isLocalizationElem (tGen_mem 4) (tGen_mem 3)) ≠
    0 := by
    intro h0
    apply hmem3
    change e2Ring (HomogeneousLocalization.Away.isLocalizationElem (tGen_mem 4) (tGen_mem 3)) ∈
      pt0.asIdeal
    rw [h0]
    exact zero_mem _
  apply hne
  rw [HomogeneousLocalization.Away.isLocalizationElem, e2Ring_mk]
  simp [tGen, t3, T3, z4, u4]

/-! ### 5. Base change of `ℙ²`, regular `Gm2` and `Gm` actions on `ℙ²`, and shear isomorphisms -/

lemma xk_mem (R : Type) [CommRing R] (k : Fin 3) : (MvPolynomial.X k : P3 R) ∈ PGr R 1 :=
  MvPolynomial.isHomogeneous_X R k

lemma gradedRingHom_PGr_ext {R S : Type} [CommRing R] [CommRing S] {f g : PGr R →+*ᵍ PGr S}
    (hC : ∀ r : R, f (MvPolynomial.C r) = g (MvPolynomial.C r))
    (hX : ∀ j : Fin 3, f (MvPolynomial.X j) = g (MvPolynomial.X j)) : f = g := by
  apply GradedRingHom.ext
  intro p
  have hr : f.toRingHom = g.toRingHom := MvPolynomial.ringHom_ext' (RingHom.ext hC) hX
  exact RingHom.congr_fun hr p

lemma projMap_congr {A B : Type} [CommRing A] [CommRing B]
    {f g : PGr A →+*ᵍ PGr B} (hfg : f = g)
    (hf : HomogeneousIdeal.irrelevant (PGr B) ≤ (HomogeneousIdeal.irrelevant (PGr A)).map f)
    (hg : HomogeneousIdeal.irrelevant (PGr B) ≤ (HomogeneousIdeal.irrelevant (PGr A)).map g) :
    Proj.map f hf = Proj.map g hg := by
  subst hfg; rfl

def mapPGr {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : PGr R →+*ᵍ PGr S where
  toRingHom := MvPolynomial.map f
  map_mem hp := MvPolynomial.IsHomogeneous.map hp f

lemma mapPGr_apply {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : P3 R) :
    (mapPGr f) p = MvPolynomial.map f p := rfl

lemma mapPGr_X {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (k : Fin 3) :
    (mapPGr f) (MvPolynomial.X k) = MvPolynomial.X k :=
  MvPolynomial.map_X f k

def linearPGrHom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (v : Fin 3 → P3 S) (hv : ∀ j, v j ∈ PGr S 1) : PGr R →+*ᵍ PGr S where
  toRingHom := MvPolynomial.eval₂Hom (MvPolynomial.C.comp f) v
  map_mem {d} {p} hp := by
    change MvPolynomial.eval₂Hom (MvPolynomial.C.comp f) v p ∈ PGr S d
    rw [p.as_sum, map_sum]
    refine Submodule.sum_mem (PGr S d) fun m hm => ?_
    have hdeg : ∑ j : Fin 3, m j = d := by
      have hne : MvPolynomial.coeff m p ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      have hd : Finsupp.degree m = d := by by_contra h; exact hne (hp.coeff_eq_zero h)
      change ∑ j ∈ m.support, m j = d at hd
      rw [← hd]
      exact (Finset.sum_subset (Finset.subset_univ _)
        (fun j _ hj => Finsupp.notMem_support_iff.mp hj)).symm
    have hmon : MvPolynomial.monomial m (MvPolynomial.coeff m p) =
        MvPolynomial.C (MvPolynomial.coeff m p) *
          (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_three]
    rw [hmon, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X',
      RingHom.comp_apply]
    rw [Fin.sum_univ_three] at hdeg
    have h0 : (v 0 ^ m 0).IsHomogeneous (m 0) := by simpa [_root_.one_mul] using (hv 0).pow (m 0)
    have h1 : (v 1 ^ m 1).IsHomogeneous (m 1) := by simpa [_root_.one_mul] using (hv 1).pow (m 1)
    have h2 : (v 2 ^ m 2).IsHomogeneous (m 2) := by simpa [_root_.one_mul] using (hv 2).pow (m 2)
    have h012 : (v 0 ^ m 0 * v 1 ^ m 1 * v 2 ^ m 2).IsHomogeneous d := by
      rw [← hdeg]; exact (h0.mul h1).mul h2
    exact h012.C_mul (f (MvPolynomial.coeff m p))

lemma mem_irrelevant_of_mem_PGr {R : Type} [CommRing R] {i : ℕ} (hi : 0 < i) {p : P3 R}
    (hp : p ∈ PGr R i) : p ∈ (HomogeneousIdeal.irrelevant (PGr R)).toIdeal :=
  (HomogeneousIdeal.toIdeal_irrelevant_le (PGr R)).mp le_rfl i hi hp

lemma mem_irrelevant_map_of_gradedHom {R S : Type} [CommRing R] [CommRing S]
    (g : PGr R →+*ᵍ PGr S) {p : P3 R} (hp : p ∈ (HomogeneousIdeal.irrelevant (PGr R)).toIdeal) :
    g p ∈ (HomogeneousIdeal.irrelevant (PGr S)).toIdeal := by
  have h : (HomogeneousIdeal.irrelevant (PGr R)).toIdeal ≤
      (HomogeneousIdeal.irrelevant (PGr S)).toIdeal.comap g.toRingHom :=
    (HomogeneousIdeal.toIdeal_irrelevant_le (PGr R)).mpr fun i hi _ hx =>
      mem_irrelevant_of_mem_PGr hi (g.map_mem hx)
  exact h hp

lemma linearPGrHom_C {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (v : Fin 3 → P3 S) (hv : ∀ j, v j ∈ PGr S 1) (r : R) :
    linearPGrHom f v hv (MvPolynomial.C r) = MvPolynomial.C (f r) := by
  change MvPolynomial.eval₂Hom (MvPolynomial.C.comp f) v (MvPolynomial.C r) = _
  simp

lemma linearPGrHom_X {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (v : Fin 3 → P3 S) (hv : ∀ j, v j ∈ PGr S 1) (j : Fin 3) :
    linearPGrHom f v hv (MvPolynomial.X j) = v j := by
  change MvPolynomial.eval₂Hom (MvPolynomial.C.comp f) v (MvPolynomial.X j) = _
  simp

lemma irrelevant_PGr_le_span (R : Type) [CommRing R] :
    (HomogeneousIdeal.irrelevant (PGr R)).toIdeal ≤
      Ideal.span (Set.range (fun k : Fin 3 => (MvPolynomial.X k : P3 R))) := by
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro i hi p hp
  rw [p.as_sum]
  refine Ideal.sum_mem _ fun m hm => ?_
  have hne : MvPolynomial.coeff m p ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hd : Finsupp.degree m = i := by by_contra h; exact hne (hp.coeff_eq_zero h)
  have hsum : ∑ j : Fin 3, m j = i := by
    change ∑ j ∈ m.support, m j = i at hd
    rw [← hd]
    exact (Finset.sum_subset (Finset.subset_univ _)
      (fun j _ hj => Finsupp.notMem_support_iff.mp hj)).symm
  have hex : ∃ j : Fin 3, 0 < m j := by
    by_contra h
    push Not at h
    have hz : ∑ j : Fin 3, m j = 0 := Finset.sum_eq_zero fun j _ => Nat.le_zero.mp (h j)
    omega
  obtain ⟨j, hj⟩ := hex
  have hm_eq : m = Finsupp.single j 1 + (m - Finsupp.single j 1) := by
    ext k
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hkj
    · subst hkj; omega
    · omega
  have hfac : MvPolynomial.monomial m (MvPolynomial.coeff m p) =
      MvPolynomial.X j *
        MvPolynomial.monomial (m - Finsupp.single j 1) (MvPolynomial.coeff m p) := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, _root_.one_mul, ← hm_eq]
  rw [hfac]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)

lemma irrelevant_PGr_le_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    HomogeneousIdeal.irrelevant (PGr S) ≤
      (HomogeneousIdeal.irrelevant (PGr R)).map (mapPGr f) := by
  change (HomogeneousIdeal.irrelevant (PGr S)).toIdeal ≤
    Ideal.map (mapPGr f).toRingHom (HomogeneousIdeal.irrelevant (PGr R)).toIdeal
  refine (irrelevant_PGr_le_span S).trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨k, rfl⟩
  have hmem : (MvPolynomial.X k : P3 R) ∈ (HomogeneousIdeal.irrelevant (PGr R)).toIdeal :=
    mem_irrelevant_of_mem_PGr one_pos (xk_mem R k)
  simpa [mapPGr] using Ideal.mem_map_of_mem (mapPGr f).toRingHom hmem

def covPGr (R : Type) [CommRing R] : (Proj (PGr R)).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (PGr R)
    (fun k : Fin 3 => MvPolynomial.X k)
    (fun k => xk_mem R k)
    (fun _ => one_pos)
    (irrelevant_PGr_le_span R)

def projToSpec (R : Type) [CommRing R] : Proj (PGr R) ⟶ Spec (.of R) :=
  Proj.toSpecZero (PGr R) ≫ Spec.map (CommRingCat.ofHom (isoP0 R).toRingHom)

lemma projMap_comp_projToSpec {R S : Type} [CommRing R] [CommRing S]
    (g : PGr R →+*ᵍ PGr S) (hg : HomogeneousIdeal.irrelevant (PGr S) ≤
      (HomogeneousIdeal.irrelevant (PGr R)).map g)
    (f : R →+* S) (hC : ∀ r : R, g (MvPolynomial.C r) = MvPolynomial.C (f r)) :
    Proj.map g hg ≫ projToSpec R = projToSpec S ≫ Spec.map (CommRingCat.ofHom f) := by
  refine (Proj.mapAffineOpenCover g hg).openCover.hom_ext _ _ fun s0 => ?_
  obtain ⟨d, ⟨x, hx⟩⟩ := s0
  have hd : 0 < (d : ℕ) := d.2
  change Proj.awayι (PGr S) (g x) (g.map_mem hx) hd ≫ Proj.map g hg ≫ projToSpec R =
    Proj.awayι (PGr S) (g x) (g.map_mem hx) hd ≫ projToSpec S ≫ Spec.map (CommRingCat.ofHom f)
  dsimp only [projToSpec]
  rw [Proj.awayι_comp_map_assoc g hg hd x hx,
    Proj.awayι_toSpecZero_assoc, Category.assoc (Proj.toSpecZero (PGr S)),
    Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine RingHom.ext fun r => ?_
  simp only [RingHom.comp_apply]
  have hR0 : MvPolynomial.C r ∈ PGr R (0 • d) := by
    rw [zero_smul]; exact MvPolynomial.isHomogeneous_C (Fin 3) r
  have hS0 : MvPolynomial.C (f r) ∈ PGr S (0 • d) := by
    rw [zero_smul]; exact MvPolynomial.isHomogeneous_C (Fin 3) (f r)
  have h1 : HomogeneousLocalization.fromZeroRingHom (PGr R) (Submonoid.powers x)
      ((isoP0 R).toRingHom r) =
      HomogeneousLocalization.Away.mk (PGr R) hx 0 (MvPolynomial.C r) hR0 := by
    apply HomogeneousLocalization.val_injective
    change (HomogeneousLocalization.mk _).val = _
    rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.Away.val_mk]; rfl
  have h2 : HomogeneousLocalization.fromZeroRingHom (PGr S) (Submonoid.powers (g x))
      ((isoP0 S).toRingHom (f r)) =
      HomogeneousLocalization.Away.mk (PGr S) (g.map_mem hx) 0 (MvPolynomial.C (f r)) hS0 := by
    apply HomogeneousLocalization.val_injective
    change (HomogeneousLocalization.mk _).val = _
    rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.Away.val_mk]; rfl
  rw [h1, h2, HomogeneousLocalization.Away.map_mk]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk]
  simp only [hC r]
  rfl

def awayValRingHomP3Gen (R : Type) [CommRing R] (s : P3 R) :
    HomogeneousLocalization.Away (PGr R) s →+* Localization.Away s where
  toFun := HomogeneousLocalization.val
  map_one' := HomogeneousLocalization.val_one
  map_mul' := HomogeneousLocalization.val_mul
  map_zero' := HomogeneousLocalization.val_zero
  map_add' := HomogeneousLocalization.val_add

def dehomogVec (R : Type) [CommRing R] (k : Fin 3) : Fin 3 → MvPolynomial (Fin 2) R :=
  match k with
  | 0 => ![1, MvPolynomial.X 0, MvPolynomial.X 1]
  | 1 => ![MvPolynomial.X 0, 1, MvPolynomial.X 1]
  | 2 => ![MvPolynomial.X 0, MvPolynomial.X 1, 1]

def homogRatVec (R : Type) [CommRing R] (k : Fin 3) :
    Fin 2 → HomogeneousLocalization.Away (PGr R) (MvPolynomial.X k) :=
  match k with
  | 0 => ![HomogeneousLocalization.Away.isLocalizationElem (xk_mem R 0) (xk_mem R 1),
          HomogeneousLocalization.Away.isLocalizationElem (xk_mem R 0) (xk_mem R 2)]
  | 1 => ![HomogeneousLocalization.Away.isLocalizationElem (xk_mem R 1) (xk_mem R 0),
          HomogeneousLocalization.Away.isLocalizationElem (xk_mem R 1) (xk_mem R 2)]
  | 2 => ![HomogeneousLocalization.Away.isLocalizationElem (xk_mem R 2) (xk_mem R 0),
          HomogeneousLocalization.Away.isLocalizationElem (xk_mem R 2) (xk_mem R 1)]

def awayToMvPoly (R : Type) [CommRing R] (k : Fin 3) :
    HomogeneousLocalization.Away (PGr R) (MvPolynomial.X k) →+* MvPolynomial (Fin 2) R :=
  (IsLocalization.lift (M := Submonoid.powers (MvPolynomial.X k : P3 R))
    (g := MvPolynomial.eval₂Hom MvPolynomial.C (dehomogVec R k))
    (fun ⟨y, n, hn⟩ => by
      change (MvPolynomial.X k : P3 R) ^ n = y at hn
      subst hn
      rw [map_pow, MvPolynomial.eval₂Hom_X']
      have hk : dehomogVec R k k = 1 := by fin_cases k <;> rfl
      rw [hk, one_pow]
      exact isUnit_one)).comp (awayValRingHomP3Gen R (MvPolynomial.X k))

lemma awayToMvPoly_mk (R : Type) [CommRing R] (k : Fin 3) (n : ℕ) (p : P3 R)
    (hp : p ∈ PGr R (n • 1)) :
    awayToMvPoly R k (HomogeneousLocalization.Away.mk (PGr R) (xk_mem R k) n p hp) =
      MvPolynomial.eval₂Hom MvPolynomial.C (dehomogVec R k) p := by
  simp only [awayToMvPoly, awayValRingHomP3Gen, RingHom.comp_apply, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, HomogeneousLocalization.Away.val_mk]
  rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  have hk : dehomogVec R k k = 1 := by fin_cases k <;> rfl
  simp [hk]

def mvPolyToAway (R : Type) [CommRing R] (k : Fin 3) :
    MvPolynomial (Fin 2) R →+* HomogeneousLocalization.Away (PGr R) (MvPolynomial.X k) :=
  MvPolynomial.eval₂Hom
    ((HomogeneousLocalization.fromZeroRingHom (PGr R)
      (Submonoid.powers (MvPolynomial.X k))).comp (isoP0 R).toRingHom)
    (homogRatVec R k)

lemma awayToMvPoly_comp_mvPolyToAway (R : Type) [CommRing R] (k : Fin 3) :
    (awayToMvPoly R k).comp (mvPolyToAway R k) = RingHom.id (MvPolynomial (Fin 2) R) := by
  apply MvPolynomial.ringHom_ext'
  · refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply, mvPolyToAway, MvPolynomial.eval₂Hom_C]
    have h0 : MvPolynomial.C r ∈ PGr R (0 • 1) := by
      rw [zero_smul]; exact MvPolynomial.isHomogeneous_C (Fin 3) r
    have hmk : HomogeneousLocalization.fromZeroRingHom (PGr R)
        (Submonoid.powers (MvPolynomial.X k)) ((isoP0 R).toRingHom r) =
        HomogeneousLocalization.Away.mk (PGr R) (xk_mem R k) 0 (MvPolynomial.C r) h0 := by
      apply HomogeneousLocalization.val_injective
      change (HomogeneousLocalization.mk _).val = _
      rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.Away.val_mk]; rfl
    rw [hmk, awayToMvPoly_mk, MvPolynomial.eval₂Hom_C]
  · intro j
    simp only [RingHom.comp_apply, RingHom.id_apply, mvPolyToAway, MvPolynomial.eval₂Hom_X']
    fin_cases k <;> fin_cases j <;>
      simp [homogRatVec, HomogeneousLocalization.Away.isLocalizationElem,
        awayToMvPoly_mk, dehomogVec]

lemma mvPolyToAway_comp_awayToMvPoly (R : Type) [CommRing R] (k : Fin 3) :
    (mvPolyToAway R k).comp (awayToMvPoly R k) =
      RingHom.id (HomogeneousLocalization.Away (PGr R) (MvPolynomial.X k)) := by
  refine RingHom.ext fun z => ?_
  obtain ⟨n, p, hp, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (PGr R) (xk_mem R k) z
  rw [RingHom.comp_apply, RingHom.id_apply, awayToMvPoly_mk]
  apply HomogeneousLocalization.val_injective
  let xk : P3 R := MvPolynomial.X k
  let sxkn : Submonoid.powers xk := ⟨xk ^ n, ⟨n, rfl⟩⟩
  have hu : IsUnit (algebraMap (P3 R) (Localization.Away xk) (xk ^ n)) :=
    IsLocalization.map_units (Localization.Away xk) sxkn
  apply hu.mul_right_inj.mp
  change algebraMap (P3 R) (Localization.Away xk) (xk ^ n) *
      awayValRingHomP3Gen R xk (mvPolyToAway R k
        (MvPolynomial.eval₂Hom MvPolynomial.C (dehomogVec R k) p)) =
    algebraMap (P3 R) (Localization.Away xk) (xk ^ n) * Localization.mk p sxkn
  rw [Localization.mk_eq_mk', IsLocalization.mk'_spec' (Localization.Away xk) p sxkn]
  rw [p.as_sum, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hp' : p.IsHomogeneous n := by simpa [smul_eq_mul] using hp
  have hdeg : ∑ j : Fin 3, m j = n := by
    have hne : MvPolynomial.coeff m p ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hd : Finsupp.degree m = n := by by_contra h; exact hne (hp'.coeff_eq_zero h)
    change ∑ j ∈ m.support, m j = n at hd
    rw [← hd]
    exact (Finset.sum_subset (Finset.subset_univ _)
      (fun j _ hj => Finsupp.notMem_support_iff.mp hj)).symm
  rw [Fin.sum_univ_three] at hdeg
  have hval_c : ∀ r : R, awayValRingHomP3Gen R xk
      ((HomogeneousLocalization.fromZeroRingHom (PGr R) (Submonoid.powers xk))
        ((isoP0 R).toRingHom r)) = algebraMap (P3 R) (Localization.Away xk) (MvPolynomial.C r) := by
    intro r
    change (HomogeneousLocalization.mk _).val = _
    rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
    exact IsLocalization.mk'_one (Localization.Away xk) (MvPolynomial.C r)
  have hval_rat : ∀ j : Fin 3,
      algebraMap (P3 R) (Localization.Away xk) xk *
        awayValRingHomP3Gen R xk
          (HomogeneousLocalization.Away.isLocalizationElem (xk_mem R k) (xk_mem R j)) =
      algebraMap (P3 R) (Localization.Away xk) (MvPolynomial.X j) := by
    intro j
    rw [HomogeneousLocalization.Away.isLocalizationElem]
    simp only [awayValRingHomP3Gen, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk']
    have h1 : (⟨xk ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers xk) = ⟨xk, ⟨1, pow_one xk⟩⟩ :=
      Subtype.ext (pow_one xk)
    rw [pow_one, h1]
    exact IsLocalization.mk'_spec' (Localization.Away xk) (MvPolynomial.X j)
      (⟨xk, ⟨1, pow_one xk⟩⟩ : Submonoid.powers xk)
  have hpow_rat : ∀ (j : Fin 3) (e : ℕ),
      algebraMap (P3 R) (Localization.Away xk) (xk ^ e) *
        (awayValRingHomP3Gen R xk
          (HomogeneousLocalization.Away.isLocalizationElem (xk_mem R k) (xk_mem R j))) ^ e =
      algebraMap (P3 R) (Localization.Away xk) (MvPolynomial.X j ^ e) := by
    intro j e
    rw [map_pow, ← mul_pow, hval_rat j, ← map_pow]
  have hmon : MvPolynomial.monomial m (MvPolynomial.coeff m p) =
      MvPolynomial.C (MvPolynomial.coeff m p) *
        (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three]
  rw [hmon, ← hdeg]
  fin_cases k <;>
    simp only [dehomogVec, mvPolyToAway, homogRatVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, map_mul, map_pow, one_pow, _root_.one_mul, _root_.mul_one,
      MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.comp_apply, pow_add]
  all_goals rw [hval_c]
  · calc
      algebraMap (P3 R) (Localization.Away xk) xk ^ m 0 *
          algebraMap (P3 R) (Localization.Away xk) xk ^ m 1 *
          algebraMap (P3 R) (Localization.Away xk) xk ^ m 2 *
          (algebraMap (P3 R) (Localization.Away xk) (MvPolynomial.C (MvPolynomial.coeff m p)) *
            (awayValRingHomP3Gen R xk
              (HomogeneousLocalization.Away.isLocalizationElem (xk_mem R 0) (xk_mem R 1)) ^ m 1 *
              awayValRingHomP3Gen R xk
                (HomogeneousLocalization.Away.isLocalizationElem (xk_mem R 0) (xk_mem R 2)) ^ m 2))
        = algebraMap (P3 R) (Localization.Away xk) (MvPolynomial.C (MvPolynomial.coeff m p)) *
            (algebraMap (P3 R) (Localization.Away xk) xk ^ m 0 *
              (algebraMap (P3 R) (Localization.Away xk) (xk ^ m 1) *
                awayValRingHomP3Gen R xk
                  (HomogeneousLocalization.Away.isLocalizationElem (xk_mem R 0) (xk_mem R 1)) ^ m
                    1) *
              (algebraMap (P3 R) (Localization.Away xk) (xk ^ m 2) *
                awayValRingHomP3Gen R xk
                  (HomogeneousLocalization.Away.isLocalizationElem (xk_mem R 0) (xk_mem R 2)) ^ m
                    2)) := by
          rw [map_pow, map_pow]; ring
      _ = algebraMap (P3 R) (Localization.Away xk) (MvPolynomial.C (MvPolynomial.coeff m p)) *
            (algebraMap (P3 R) (Localization.Away xk) (MvPolynomial.X 0) ^ m 0 *
              algebraMap (P3 R) (Localization.Away xk) (MvPolynomial.X 1) ^ m 1 *
              algebraMap (P3 R) (Localization.Away xk) (MvPolynomial.X 2) ^ m 2) := by
          rw [hpow_rat 1 (m 1), hpow_rat 2 (m 2), map_pow, map_pow]; rfl
  · calc
      algebraMap (P3 R) (Localization.Away xk) xk ^ m 0 *
          algebraMap (P3 R) (Localization.Away xk) xk ^ m 1 *
          algebraMap (P3 R) (Localization.Away xk) xk ^ m 2 *
          (algebraMap (P3 R) (Localization.Away xk) (MvPolynomial.C (MvPolynomial.coeff m p)) *
            (awayValRingHomP3Gen R xk
              (HomogeneousLocalization.Away.isLocalizationElem (xk_mem R 1) (xk_mem R 0)) ^ m 0 *
              awayValRingHomP3Gen R xk
                (HomogeneousLocalization.Away.isLocalizationElem (xk_mem R 1) (xk_mem R 2)) ^ m 2))
        = algebraMap (P3 R) (Localization.Away xk) (MvPolynomial.C (MvPolynomial.coeff m p)) *
            ((algebraMap (P3 R) (Localization.Away xk) (xk ^ m 0) *
                awayValRingHomP3Gen R xk
                  (HomogeneousLocalization.Away.isLocalizationElem (xk_mem R 1) (xk_mem R 0)) ^ m
                    0) *
              algebraMap (P3 R) (Localization.Away xk) xk ^ m 1 *
              (algebraMap (P3 R) (Localization.Away xk) (xk ^ m 2) *
                awayValRingHomP3Gen R xk
                  (HomogeneousLocalization.Away.isLocalizationElem (xk_mem R 1) (xk_mem R 2)) ^ m
                    2)) := by
          rw [map_pow, map_pow]; ring
      _ = algebraMap (P3 R) (Localization.Away xk) (MvPolynomial.C (MvPolynomial.coeff m p)) *
            (algebraMap (P3 R) (Localization.Away xk) (MvPolynomial.X 0) ^ m 0 *
              algebraMap (P3 R) (Localization.Away xk) (MvPolynomial.X 1) ^ m 1 *
              algebraMap (P3 R) (Localization.Away xk) (MvPolynomial.X 2) ^ m 2) := by
          rw [hpow_rat 0 (m 0), hpow_rat 2 (m 2), map_pow, map_pow]; rfl
  · calc
      algebraMap (P3 R) (Localization.Away xk) xk ^ m 0 *
          algebraMap (P3 R) (Localization.Away xk) xk ^ m 1 *
          algebraMap (P3 R) (Localization.Away xk) xk ^ m 2 *
          (algebraMap (P3 R) (Localization.Away xk) (MvPolynomial.C (MvPolynomial.coeff m p)) *
            (awayValRingHomP3Gen R xk
              (HomogeneousLocalization.Away.isLocalizationElem (xk_mem R 2) (xk_mem R 0)) ^ m 0 *
              awayValRingHomP3Gen R xk
                (HomogeneousLocalization.Away.isLocalizationElem (xk_mem R 2) (xk_mem R 1)) ^ m 1))
        = algebraMap (P3 R) (Localization.Away xk) (MvPolynomial.C (MvPolynomial.coeff m p)) *
            ((algebraMap (P3 R) (Localization.Away xk) (xk ^ m 0) *
                awayValRingHomP3Gen R xk
                  (HomogeneousLocalization.Away.isLocalizationElem (xk_mem R 2) (xk_mem R 0)) ^ m
                    0) *
              (algebraMap (P3 R) (Localization.Away xk) (xk ^ m 1) *
                awayValRingHomP3Gen R xk
                  (HomogeneousLocalization.Away.isLocalizationElem (xk_mem R 2) (xk_mem R 1)) ^ m
                    1) *
              algebraMap (P3 R) (Localization.Away xk) xk ^ m 2) := by
          rw [map_pow, map_pow]; ring
      _ = algebraMap (P3 R) (Localization.Away xk) (MvPolynomial.C (MvPolynomial.coeff m p)) *
            (algebraMap (P3 R) (Localization.Away xk) (MvPolynomial.X 0) ^ m 0 *
              algebraMap (P3 R) (Localization.Away xk) (MvPolynomial.X 1) ^ m 1 *
              algebraMap (P3 R) (Localization.Away xk) (MvPolynomial.X 2) ^ m 2) := by
          rw [hpow_rat 0 (m 0), hpow_rat 1 (m 1), map_pow, map_pow]; rfl

def awayEquivMvPoly (R : Type) [CommRing R] (k : Fin 3) :
    HomogeneousLocalization.Away (PGr R) (MvPolynomial.X k) ≃+* MvPolynomial (Fin 2) R where
  toFun := awayToMvPoly R k
  invFun := mvPolyToAway R k
  left_inv := RingHom.congr_fun (mvPolyToAway_comp_awayToMvPoly R k)
  right_inv := RingHom.congr_fun (awayToMvPoly_comp_mvPolyToAway R k)
  map_mul' := map_mul (awayToMvPoly R k)
  map_add' := map_add (awayToMvPoly R k)

def awayCastPGr {R : Type} [CommRing R] {x y : P3 R} (h : x = y) :
    HomogeneousLocalization.Away (PGr R) x →+* HomogeneousLocalization.Away (PGr R) y := by
  subst h; exact RingHom.id _

lemma awayCastPGr_mk {R : Type} [CommRing R] {x y : P3 R} (hx : x ∈ PGr R 1) (hy : y ∈ PGr R 1)
    (h : x = y) (n : ℕ) (p : P3 R) (hp : p ∈ PGr R (n • 1)) :
    awayCastPGr h (HomogeneousLocalization.Away.mk (PGr R) hx n p hp) =
      HomogeneousLocalization.Away.mk (PGr R) hy n p hp := by
  subst h; rfl

lemma awayι_comp_map_cast {R S : Type} [CommRing R] [CommRing S] (g : PGr R →+*ᵍ PGr S)
    (hg : HomogeneousIdeal.irrelevant (PGr S) ≤ (HomogeneousIdeal.irrelevant (PGr R)).map g)
    {x : P3 R} {y : P3 S} (hx : x ∈ PGr R 1) (hy : y ∈ PGr S 1) (hxy : g x = y) :
    Proj.awayι (PGr S) y hy one_pos ≫ Proj.map g hg =
      Spec.map (CommRingCat.ofHom ((awayCastPGr hxy).comp (HomogeneousLocalization.Away.map g x))) ≫
        Proj.awayι (PGr R) x hx one_pos := by
  subst hxy
  simpa [awayCastPGr] using Proj.awayι_comp_map g hg one_pos x hx

def awayMapPGr {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (k : Fin 3) :
    HomogeneousLocalization.Away (PGr R) (MvPolynomial.X k) →+*
      HomogeneousLocalization.Away (PGr S) (MvPolynomial.X k) :=
  (awayCastPGr (mapPGr_X f k)).comp
    (HomogeneousLocalization.Away.map (mapPGr f) (MvPolynomial.X k))

lemma awayι_comp_map_mapPGr {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (k : Fin 3) :
    Proj.awayι (PGr S) (MvPolynomial.X k) (xk_mem S k) one_pos ≫
      Proj.map (mapPGr f) (irrelevant_PGr_le_map f) =
    Spec.map (CommRingCat.ofHom (awayMapPGr f k)) ≫
      Proj.awayι (PGr R) (MvPolynomial.X k) (xk_mem R k) one_pos :=
  awayι_comp_map_cast (mapPGr f) (irrelevant_PGr_le_map f) (xk_mem R k) (xk_mem S k)
    (mapPGr_X f k)

lemma awayToMvPoly_awayMapPGr {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (k : Fin 3)
    (z : HomogeneousLocalization.Away (PGr R) (MvPolynomial.X k)) :
    awayToMvPoly S k (awayMapPGr f k z) = MvPolynomial.map f (awayToMvPoly R k z) := by
  obtain ⟨n, p, hp, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (PGr R) (xk_mem R k) z
  have hmk : awayMapPGr f k
      (HomogeneousLocalization.Away.mk (PGr R) (xk_mem R k) n p hp) =
      HomogeneousLocalization.Away.mk (PGr S) (xk_mem S k) n
        ((mapPGr f) p) ((mapPGr f).map_mem hp) := by
    dsimp only [awayMapPGr]
    rw [RingHom.comp_apply, HomogeneousLocalization.Away.map_mk,
      awayCastPGr_mk ((mapPGr f).map_mem (xk_mem R k)) (xk_mem S k) (mapPGr_X f k)]
  rw [hmk, awayToMvPoly_mk, awayToMvPoly_mk]
  have heq : (MvPolynomial.eval₂Hom MvPolynomial.C (dehomogVec S k)).comp (MvPolynomial.map f) =
      (MvPolynomial.map f).comp (MvPolynomial.eval₂Hom MvPolynomial.C (dehomogVec R k)) := by
    apply MvPolynomial.ringHom_ext'
    · refine RingHom.ext fun r => ?_
      simp [MvPolynomial.map_C]
    · intro j
      fin_cases k <;> fin_cases j <;> simp [dehomogVec]
  exact RingHom.congr_fun heq p

instance instAlgebraAwayPGr (R : Type) [CommRing R] [Algebra ℂ R] (k : Fin 3) :
    Algebra ℂ (HomogeneousLocalization.Away (PGr R) (MvPolynomial.X k)) :=
  RingHom.toAlgebra ((HomogeneousLocalization.fromZeroRingHom (PGr R)
    (Submonoid.powers (MvPolynomial.X k))).comp ((isoP0 R).toRingHom.comp (algebraMap ℂ R)))

lemma awayι_P2_over (k : Fin 3) :
    Proj.awayι (PGr ℂ) (MvPolynomial.X k) (xk_mem ℂ k) one_pos ≫
      (P2 ↘ S₀) =
    Spec.map (CommRingCat.ofHom (algebraMap ℂ
      (HomogeneousLocalization.Away (PGr ℂ) (MvPolynomial.X k)))) := by
  change Proj.awayι (PGr ℂ) (MvPolynomial.X k) (xk_mem ℂ k) one_pos ≫
    (Proj.toSpecZero (PGr ℂ) ≫ Spec.map (CommRingCat.ofHom (isoP0 ℂ).toRingHom)) = _
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

def tensorToAwayAlg (R : Type) [CommRing R] [Algebra ℂ R] (k : Fin 3) :
    TensorProduct ℂ R (HomogeneousLocalization.Away (PGr ℂ) (MvPolynomial.X k)) →ₐ[ℂ]
      HomogeneousLocalization.Away (PGr R) (MvPolynomial.X k) :=
  Algebra.TensorProduct.lift
    { toRingHom := (HomogeneousLocalization.fromZeroRingHom (PGr R)
        (Submonoid.powers (MvPolynomial.X k))).comp (isoP0 R).toRingHom
      commutes' := fun _ => rfl }
    { toRingHom := awayMapPGr (algebraMap ℂ R) k
      commutes' := fun c => by
        change awayMapPGr (algebraMap ℂ R) k
          ((HomogeneousLocalization.fromZeroRingHom (PGr ℂ)
            (Submonoid.powers (MvPolynomial.X k))) ((isoP0 ℂ).toRingHom c)) =
          (HomogeneousLocalization.fromZeroRingHom (PGr R)
            (Submonoid.powers (MvPolynomial.X k))) ((isoP0 R).toRingHom (algebraMap ℂ R c))
        apply (awayEquivMvPoly R k).injective
        change awayToMvPoly R k _ = awayToMvPoly R k _
        rw [awayToMvPoly_awayMapPGr]
        have h1 : awayToMvPoly ℂ k ((HomogeneousLocalization.fromZeroRingHom (PGr ℂ)
            (Submonoid.powers (MvPolynomial.X k))) ((isoP0 ℂ).toRingHom c)) =
            MvPolynomial.C c := by
          have hc := RingHom.congr_fun (awayToMvPoly_comp_mvPolyToAway ℂ k) (MvPolynomial.C c)
          simpa [mvPolyToAway] using hc
        have h2 : awayToMvPoly R k ((HomogeneousLocalization.fromZeroRingHom (PGr R)
            (Submonoid.powers (MvPolynomial.X k))) ((isoP0 R).toRingHom (algebraMap ℂ R c))) =
            MvPolynomial.C (algebraMap ℂ R c) := by
          have hc := RingHom.congr_fun (awayToMvPoly_comp_mvPolyToAway R k)
            (MvPolynomial.C (algebraMap ℂ R c))
          simpa [mvPolyToAway] using hc
        rw [h1, h2, MvPolynomial.map_C] }
    (fun _ _ => Commute.all _ _)

lemma bijective_tensorToAway (R : Type) [CommRing R] [Algebra ℂ R] (k : Fin 3) :
    Function.Bijective (tensorToAwayAlg R k).toRingHom := by
  let invR : HomogeneousLocalization.Away (PGr R) (MvPolynomial.X k) →+*
      TensorProduct ℂ R (HomogeneousLocalization.Away (PGr ℂ) (MvPolynomial.X k)) :=
    (MvPolynomial.eval₂Hom Algebra.TensorProduct.includeLeftRingHom
      (fun j => (1 : R) ⊗ₜ[ℂ] homogRatVec ℂ k j)).comp (awayToMvPoly R k)
  have hright : (tensorToAwayAlg R k).toRingHom.comp invR = RingHom.id _ := by
    have hev : (tensorToAwayAlg R k).toRingHom.comp
        (MvPolynomial.eval₂Hom Algebra.TensorProduct.includeLeftRingHom
          (fun j => (1 : R) ⊗ₜ[ℂ] homogRatVec ℂ k j)) = mvPolyToAway R k := by
      apply MvPolynomial.ringHom_ext'
      · refine RingHom.ext fun r => ?_
        simp [tensorToAwayAlg, mvPolyToAway]
      · intro j
        simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, tensorToAwayAlg, Algebra.TensorProduct.lift_tmul, map_one,
          _root_.one_mul, AlgHom.coe_mk, mvPolyToAway]
        apply (awayEquivMvPoly R k).injective
        change awayToMvPoly R k (awayMapPGr (algebraMap ℂ R) k (homogRatVec ℂ k j)) =
          awayToMvPoly R k (homogRatVec R k j)
        rw [awayToMvPoly_awayMapPGr]
        have hC : awayToMvPoly ℂ k (homogRatVec ℂ k j) = MvPolynomial.X j := by
          have hc := RingHom.congr_fun (awayToMvPoly_comp_mvPolyToAway ℂ k) (MvPolynomial.X j)
          simpa [mvPolyToAway] using hc
        have hR : awayToMvPoly R k (homogRatVec R k j) = MvPolynomial.X j := by
          have hc := RingHom.congr_fun (awayToMvPoly_comp_mvPolyToAway R k) (MvPolynomial.X j)
          simpa [mvPolyToAway] using hc
        rw [hC, hR, MvPolynomial.map_X]
    dsimp only [invR]
    rw [← RingHom.comp_assoc, hev]
    exact mvPolyToAway_comp_awayToMvPoly R k
  have hleft : invR.comp (tensorToAwayAlg R k).toRingHom = RingHom.id _ := by
    let invAlg : HomogeneousLocalization.Away (PGr R) (MvPolynomial.X k) →ₐ[ℂ]
        TensorProduct ℂ R (HomogeneousLocalization.Away (PGr ℂ) (MvPolynomial.X k)) :=
      { toRingHom := invR
        commutes' := fun c => by
          change invR ((HomogeneousLocalization.fromZeroRingHom (PGr R)
            (Submonoid.powers (MvPolynomial.X k))) ((isoP0 R).toRingHom (algebraMap ℂ R c))) =
            algebraMap ℂ _ c
          have hR : awayToMvPoly R k ((HomogeneousLocalization.fromZeroRingHom (PGr R)
              (Submonoid.powers (MvPolynomial.X k))) ((isoP0 R).toRingHom (algebraMap ℂ R c))) =
              MvPolynomial.C (algebraMap ℂ R c) := by
            have hc := RingHom.congr_fun (awayToMvPoly_comp_mvPolyToAway R k)
              (MvPolynomial.C (algebraMap ℂ R c))
            simpa [mvPolyToAway] using hc
          simp only [invR, RingHom.comp_apply, hR, MvPolynomial.eval₂Hom_C,
            Algebra.TensorProduct.includeLeftRingHom_apply]
          rfl }
    have halg : invAlg.comp (tensorToAwayAlg R k) = AlgHom.id ℂ _ := by
      apply Algebra.TensorProduct.ext'
      intro r z
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      have h1 : tensorToAwayAlg R k (r ⊗ₜ[ℂ] z) =
          (HomogeneousLocalization.fromZeroRingHom (PGr R) (Submonoid.powers (MvPolynomial.X k))
            ((isoP0 R).toRingHom r)) * awayMapPGr (algebraMap ℂ R) k z := by
        simp [tensorToAwayAlg]
      rw [h1, map_mul]
      have hleft_r : invAlg (HomogeneousLocalization.fromZeroRingHom (PGr R)
          (Submonoid.powers (MvPolynomial.X k)) ((isoP0 R).toRingHom r)) = r ⊗ₜ[ℂ] 1 := by
        have hR : awayToMvPoly R k ((HomogeneousLocalization.fromZeroRingHom (PGr R)
            (Submonoid.powers (MvPolynomial.X k))) ((isoP0 R).toRingHom r)) = MvPolynomial.C r := by
          have hc := RingHom.congr_fun (awayToMvPoly_comp_mvPolyToAway R k) (MvPolynomial.C r)
          simpa [mvPolyToAway] using hc
        change MvPolynomial.eval₂Hom _ _ (awayToMvPoly R k _) = _
        rw [hR, MvPolynomial.eval₂Hom_C]
        rfl
      have hright_z : invAlg (awayMapPGr (algebraMap ℂ R) k z) = (1 : R) ⊗ₜ[ℂ] z := by
        change MvPolynomial.eval₂Hom _ _ (awayToMvPoly R k (awayMapPGr (algebraMap ℂ R) k z)) = _
        rw [awayToMvPoly_awayMapPGr]
        have hcomp : (MvPolynomial.eval₂Hom Algebra.TensorProduct.includeLeftRingHom
            (fun j => (1 : R) ⊗ₜ[ℂ] homogRatVec ℂ k j)).comp (MvPolynomial.map (algebraMap ℂ R)) =
            (Algebra.TensorProduct.includeRight (R := ℂ) (A := R)
              (B := HomogeneousLocalization.Away (PGr ℂ) (MvPolynomial.X k))).toRingHom.comp
              (mvPolyToAway ℂ k) := by
          apply MvPolynomial.ringHom_ext'
          · refine RingHom.ext fun c => ?_
            simp only [RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C,
              Algebra.TensorProduct.includeLeftRingHom_apply, mvPolyToAway,
              AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
            have hc1 : (algebraMap ℂ R c) ⊗ₜ[ℂ]
                (1 : HomogeneousLocalization.Away (PGr ℂ) (MvPolynomial.X k)) =
                (1 : R) ⊗ₜ[ℂ] (algebraMap ℂ _ c) := by
              rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
                TensorProduct.smul_tmul]
            exact hc1
          · intro j
            simp [mvPolyToAway]
        rw [← RingHom.comp_apply, hcomp, RingHom.comp_apply]
        have hz := RingHom.congr_fun (mvPolyToAway_comp_awayToMvPoly ℂ k) z
        simp only [RingHom.comp_apply, RingHom.id_apply] at hz
        rw [hz]
        rfl
      rw [hleft_r, hright_z, Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
    exact congr_arg AlgHom.toRingHom halg
  exact ⟨fun x y h => by
      have hx := RingHom.congr_fun hleft x
      have hy := RingHom.congr_fun hleft y
      simp only [RingHom.comp_apply, RingHom.id_apply] at hx hy
      rw [← hx, ← hy, h],
    fun y => ⟨invR y, RingHom.congr_fun hright y⟩⟩

def projToPullback (R : Type) [CommRing R] [Algebra ℂ R] :
    Proj (PGr R) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) (P2 ↘ S₀) :=
  pullback.lift
    (projToSpec R)
    (Proj.map (mapPGr (algebraMap ℂ R)) (irrelevant_PGr_le_map (algebraMap ℂ R)))
    (projMap_comp_projToSpec (mapPGr (algebraMap ℂ R)) (irrelevant_PGr_le_map _)
      (algebraMap ℂ R) (fun r => MvPolynomial.map_C (algebraMap ℂ R) r)).symm

lemma projToPullback_fst (R : Type) [CommRing R] [Algebra ℂ R] :
    projToPullback R ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) (P2 ↘ S₀) =
      projToSpec R :=
  pullback.lift_fst _ _ _

lemma projToPullback_snd (R : Type) [CommRing R] [Algebra ℂ R] :
    projToPullback R ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) (P2 ↘ S₀) =
      Proj.map (mapPGr (algebraMap ℂ R)) (irrelevant_PGr_le_map (algebraMap ℂ R)) :=
  pullback.lift_snd _ _ _

instance instIsIso_projToPullback (R : Type) [CommRing R] [Algebra ℂ R] :
    IsIso (projToPullback R) := by
  rw [← MorphismProperty.isomorphisms.iff]
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms Scheme)
  intro z
  let Z := pullback (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) (P2 ↘ S₀)
  let p : P2 := (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) (P2 ↘ S₀)).base z
  obtain ⟨k0, y, hy⟩ := (covPGr ℂ).openCover.exists_eq p
  let k : Fin 3 := k0
  have hp : p ∈ Proj.basicOpen (PGr ℂ) (MvPolynomial.X k) := by
    rw [← Proj.opensRange_awayι (PGr ℂ) (MvPolynomial.X k) (xk_mem ℂ k) one_pos]
    exact ⟨y, hy⟩
  let V : Z.Opens :=
    pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) (P2 ↘ S₀) ⁻¹ᵁ
      Proj.basicOpen (PGr ℂ) (MvPolynomial.X k)
  refine ⟨V, hp, ?_⟩
  rw [MorphismProperty.isomorphisms.iff]
  let pbIso := pullbackSpecIso ℂ R (HomogeneousLocalization.Away (PGr ℂ) (MvPolynomial.X k))
  let awayC := Proj.awayι (PGr ℂ) (MvPolynomial.X k) (xk_mem ℂ k) one_pos
  let awayR := Proj.awayι (PGr R) (MvPolynomial.X k) (xk_mem R k) one_pos
  have hpre : projToPullback R ⁻¹ᵁ V = Proj.basicOpen (PGr R) (MvPolynomial.X k) := by
    dsimp only [V]
    change (projToPullback R ≫ pullback.snd _ _) ⁻¹ᵁ Proj.basicOpen (PGr ℂ) (MvPolynomial.X k) = _
    rw [projToPullback_snd, Proj.map_preimage_basicOpen]
    change Proj.basicOpen (PGr R) (MvPolynomial.map (algebraMap ℂ R) (MvPolynomial.X k)) = _
    rw [MvPolynomial.map_X]
  let eW : (projToPullback R ⁻¹ᵁ V).toScheme ≅
      Spec (.of (HomogeneousLocalization.Away (PGr R) (MvPolynomial.X k))) :=
    (Scheme.isoOfEq (Proj (PGr R)) hpre) ≪≫
      Proj.basicOpenIsoSpec (PGr R) (MvPolynomial.X k) (xk_mem R k) one_pos
  have heW_inv : eW.inv ≫ (projToPullback R ⁻¹ᵁ V).ι = awayR := by
    dsimp only [eW]
    rw [Iso.trans_inv, Category.assoc, Scheme.isoOfEq_inv_ι, Proj.basicOpenIsoSpec_inv_ι]
  let gV : Spec (.of (TensorProduct ℂ R (HomogeneousLocalization.Away (PGr ℂ) (MvPolynomial.X
    k)))) ⟶ Z :=
    pullback.lift
      (pbIso.inv ≫ pullback.fst _ _)
      (pbIso.inv ≫ pullback.snd _ _ ≫ awayC)
      (by
        dsimp only [awayC]
        rw [Category.assoc, Category.assoc, Category.assoc, awayι_P2_over k]
        exact congrArg (pbIso.inv ≫ ·) pullback.condition)
  have hgV_fst : gV ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) (P2 ↘ S₀) =
      pbIso.inv ≫ pullback.fst _ _ := pullback.lift_fst _ _ _
  have hgV_snd : gV ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) (P2 ↘ S₀) =
      pbIso.inv ≫ pullback.snd _ _ ≫ awayC := pullback.lift_snd _ _ _
  have hgV_range : Set.range gV ⊆ Set.range V.ι := by
    rw [V.range_ι]
    rintro _ ⟨w, rfl⟩
    change (gV ≫ pullback.snd _ _).base w ∈ Proj.basicOpen (PGr ℂ) (MvPolynomial.X k)
    rw [hgV_snd, ← Proj.opensRange_awayι (PGr ℂ) (MvPolynomial.X k) (xk_mem ℂ k) one_pos]
    exact ⟨(pbIso.inv ≫ pullback.snd _ _).base w, rfl⟩
  let eV_inv : Spec (.of (TensorProduct ℂ R (HomogeneousLocalization.Away (PGr ℂ) (MvPolynomial.X
    k)))) ⟶
      V.toScheme :=
    IsOpenImmersion.lift V.ι gV hgV_range
  have hqV_range : Set.range (V.ι ≫
    pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) (P2 ↘ S₀)) ⊆
      Set.range awayC := by
    rintro _ ⟨w, rfl⟩
    have hw : (V.ι ≫ pullback.snd _ _).base w ∈ Proj.basicOpen (PGr ℂ) (MvPolynomial.X k) := w.2
    rw [← Proj.opensRange_awayι (PGr ℂ) (MvPolynomial.X k) (xk_mem ℂ k) one_pos] at hw
    exact hw
  let qV : V.toScheme ⟶ Spec (.of (HomogeneousLocalization.Away (PGr ℂ) (MvPolynomial.X k))) :=
    IsOpenImmersion.lift awayC (V.ι ≫ pullback.snd _ _) hqV_range
  have hqV_fac : qV ≫ awayC = V.ι ≫ pullback.snd _ _ := IsOpenImmersion.lift_fac _ _ _
  have hqV_cond : (V.ι ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) (P2 ↘ S₀)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) =
      qV ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ
        (HomogeneousLocalization.Away (PGr ℂ) (MvPolynomial.X k)))) := by
    rw [← awayι_P2_over k, ← Category.assoc]
    change _ = (qV ≫ awayC) ≫ (P2 ↘ S₀)
    rw [hqV_fac, Category.assoc, Category.assoc]
    exact congrArg (V.ι ≫ ·) pullback.condition
  let eV_pb : V.toScheme ⟶
      pullback (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ
          (HomogeneousLocalization.Away (PGr ℂ) (MvPolynomial.X k))))) :=
    pullback.lift (V.ι ≫ pullback.fst _ _) qV hqV_cond
  let eV_hom : V.toScheme ⟶
      Spec (.of (TensorProduct ℂ R (HomogeneousLocalization.Away (PGr ℂ) (MvPolynomial.X k)))) :=
    eV_pb ≫ pbIso.hom
  have heV_hom_inv : eV_hom ≫ eV_inv = 𝟙 V.toScheme := by
    rw [← cancel_mono V.ι, Category.assoc, IsOpenImmersion.lift_fac, Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, hgV_fst]
      dsimp only [eV_hom]
      rw [Category.assoc, Iso.hom_inv_id_assoc]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, hgV_snd]
      dsimp only [eV_hom]
      rw [Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_snd_assoc]
      exact hqV_fac
  have heV_inv_hom : eV_inv ≫ eV_hom =
      𝟙 (Spec (.of (TensorProduct ℂ R (HomogeneousLocalization.Away (PGr ℂ) (MvPolynomial.X
        k))))) := by
    rw [← cancel_mono pbIso.inv, Category.id_comp]
    dsimp only [eV_hom]
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, IsOpenImmersion.lift_fac, hgV_fst]
    · rw [Category.assoc, pullback.lift_snd, ← cancel_mono awayC, Category.assoc, hqV_fac,
        ← Category.assoc, IsOpenImmersion.lift_fac, hgV_snd, Category.assoc]
  have : IsIso eV_hom := ⟨eV_inv, heV_hom_inv, heV_inv_hom⟩
  have : IsIso eV_inv := ⟨eV_hom, heV_inv_hom, heV_hom_inv⟩
  let eV : V.toScheme ≅
      Spec (.of (TensorProduct ℂ R (HomogeneousLocalization.Away (PGr ℂ) (MvPolynomial.X k)))) :=
    ⟨eV_hom, eV_inv, heV_hom_inv, heV_inv_hom⟩
  have hfac : projToPullback R ∣_ V =
      eW.hom ≫ Spec.map (CommRingCat.ofHom (tensorToAwayAlg R k).toRingHom) ≫ eV.inv := by
    rw [← Iso.inv_comp_eq, ← cancel_mono eV_hom, Category.assoc, Category.assoc]
    have hinv_hom : eV.inv ≫ eV_hom =
        𝟙 (Spec (.of (TensorProduct ℂ R (HomogeneousLocalization.Away (PGr ℂ) (MvPolynomial.X
          k))))) :=
      heV_inv_hom
    rw [hinv_hom, Category.comp_id, ← cancel_mono pbIso.inv, Category.assoc, Category.assoc]
    have hcomp_pb : eV_hom ≫ pbIso.inv = eV_pb := by
      dsimp only [eV_hom]; rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hcomp_pb]
    apply pullback.hom_ext
    · dsimp only [eV_pb]
      rw [Category.assoc eW.inv, Category.assoc (projToPullback R ∣_ V), pullback.lift_fst,
        ← Category.assoc (projToPullback R ∣_ V),
        ← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.resLE_comp_ι,
        Category.assoc (projToPullback R ⁻¹ᵁ V).ι,
        ← Category.assoc eW.inv, heW_inv, projToPullback_fst, Category.assoc,
        pullbackSpecIso_inv_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      dsimp only [awayR, projToSpec]
      rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      refine RingHom.ext fun r => ?_
      simp [tensorToAwayAlg]
    · dsimp only [eV_pb]
      rw [Category.assoc eW.inv, Category.assoc (projToPullback R ∣_ V), pullback.lift_snd,
        ← cancel_mono awayC, Category.assoc eW.inv, Category.assoc (projToPullback R ∣_ V),
        hqV_fac, ← Category.assoc (projToPullback R ∣_ V),
        ← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.resLE_comp_ι,
        Category.assoc (projToPullback R ⁻¹ᵁ V).ι,
        ← Category.assoc eW.inv, heW_inv, projToPullback_snd, Category.assoc, Category.assoc,
        pullbackSpecIso_inv_snd_assoc, ← Category.assoc, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      dsimp only [awayR, awayC]
      rw [awayι_comp_map_mapPGr]
      congr 1
      congr 2
      refine RingHom.ext fun w => ?_
      simp [tensorToAwayAlg]
  rw [hfac]
  have : IsIso (Spec.map (CommRingCat.ofHom (tensorToAwayAlg R k).toRingHom)) :=
    isIso_SpecMap_iff.mpr (bijective_tensorToAway R k)
  infer_instance

def projBaseChange (R : Type) [CommRing R] [Algebra ℂ R] :
    Proj (PGr R) ≅ ((Spec (.of R)).asOver S₀ ⊗ P2.asOver S₀).left :=
  @asIso _ _ _ _ (projToPullback R) (instIsIso_projToPullback R)

lemma projBaseChange_hom_fst (R : Type) [CommRing R] [Algebra ℂ R] :
    (projBaseChange R).hom ≫ (fst ((Spec (.of R)).asOver S₀) (P2.asOver S₀)).left =
      projToSpec R :=
  projToPullback_fst R

lemma projBaseChange_hom_snd (R : Type) [CommRing R] [Algebra ℂ R] :
    (projBaseChange R).hom ≫ (snd ((Spec (.of R)).asOver S₀) (P2.asOver S₀)).left =
      Proj.map (mapPGr (algebraMap ℂ R)) (irrelevant_PGr_le_map (algebraMap ℂ R)) :=
  projToPullback_snd R

lemma projBaseChange_naturality {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (g : R →ₐ[ℂ] S) :
    Proj.map (mapPGr g.toRingHom) (irrelevant_PGr_le_map g.toRingHom) ≫ (projBaseChange R).hom =
      (projBaseChange S).hom ≫
        (((Spec.map (CommRingCat.ofHom g.toRingHom)).asOver S₀) ▷ P2.asOver S₀).left := by
  apply pullback.hom_ext
  · have h1 : (Proj.map (mapPGr g.toRingHom) (irrelevant_PGr_le_map g.toRingHom) ≫
        (projBaseChange R).hom) ≫ pullback.fst ((Spec (.of R)).asOver S₀).hom (P2.asOver S₀).hom =
        Proj.map (mapPGr g.toRingHom) (irrelevant_PGr_le_map g.toRingHom) ≫ projToSpec R := by
      rw [Category.assoc]; exact congrArg (_ ≫ ·) (projBaseChange_hom_fst R)
    have h2 : ((projBaseChange S).hom ≫
        (((Spec.map (CommRingCat.ofHom g.toRingHom)).asOver S₀) ▷ P2.asOver S₀).left) ≫
          pullback.fst ((Spec (.of R)).asOver S₀).hom (P2.asOver S₀).hom =
        projToSpec S ≫ Spec.map (CommRingCat.ofHom g.toRingHom) := by
      rw [Category.assoc, Over.whiskerRight_left_fst, ← Category.assoc]
      exact congrArg (· ≫ _) (projBaseChange_hom_fst S)
    exact h1.trans ((projMap_comp_projToSpec (mapPGr g.toRingHom) (irrelevant_PGr_le_map
      g.toRingHom)
      g.toRingHom (fun r => MvPolynomial.map_C g.toRingHom r)).trans h2.symm)
  · have h1 : (Proj.map (mapPGr g.toRingHom) (irrelevant_PGr_le_map g.toRingHom) ≫
        (projBaseChange R).hom) ≫ pullback.snd ((Spec (.of R)).asOver S₀).hom (P2.asOver S₀).hom =
        Proj.map (mapPGr g.toRingHom) (irrelevant_PGr_le_map g.toRingHom) ≫
          Proj.map (mapPGr (algebraMap ℂ R)) (irrelevant_PGr_le_map (algebraMap ℂ R)) := by
      rw [Category.assoc]; exact congrArg (_ ≫ ·) (projBaseChange_hom_snd R)
    have h2 : ((projBaseChange S).hom ≫
        (((Spec.map (CommRingCat.ofHom g.toRingHom)).asOver S₀) ▷ P2.asOver S₀).left) ≫
          pullback.snd ((Spec (.of R)).asOver S₀).hom (P2.asOver S₀).hom =
        Proj.map (mapPGr (algebraMap ℂ S)) (irrelevant_PGr_le_map (algebraMap ℂ S)) := by
      rw [Category.assoc, Over.whiskerRight_left_snd]
      exact projBaseChange_hom_snd S
    have heq : (mapPGr g.toRingHom).comp (mapPGr (algebraMap ℂ R)) = mapPGr (algebraMap ℂ S) := by
      apply gradedRingHom_PGr_ext
      · intro c
        change MvPolynomial.map g.toRingHom (MvPolynomial.map (algebraMap ℂ R) (MvPolynomial.C c)) =
          MvPolynomial.map (algebraMap ℂ S) (MvPolynomial.C c)
        rw [MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_C]
        exact congrArg MvPolynomial.C (g.commutes c)
      · intro j; simp [mapPGr_apply]
    have h3 : Proj.map (mapPGr g.toRingHom) (irrelevant_PGr_le_map g.toRingHom) ≫
        Proj.map (mapPGr (algebraMap ℂ R)) (irrelevant_PGr_le_map (algebraMap ℂ R)) =
        Proj.map (mapPGr (algebraMap ℂ S)) (irrelevant_PGr_le_map (algebraMap ℂ S)) := by
      rw [← Proj.map_comp]; exact projMap_congr heq _ _
    exact h1.trans (h3.trans h2.symm)

def unitIsoS0 : (Spec (.of ℂ)).asOver S₀ ≅ 𝟙_ (Over S₀) :=
  Over.isoMk (Iso.refl S₀) (by
    change 𝟙 S₀ ≫ 𝟙 S₀ = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))
    rw [Category.comp_id]
    exact (Spec.map_id _).symm)

lemma projBaseChange_ℂ_leftUnitor :
    (projBaseChange ℂ).hom ≫ (unitIsoS0.hom ▷ P2.asOver S₀).left ≫
      (λ_ (P2.asOver S₀)).hom.left = 𝟙 P2 := by
  rw [Over.leftUnitor_hom_left, Over.whiskerRight_left_snd]
  change (projBaseChange ℂ).hom ≫ (snd ((Spec (.of ℂ)).asOver S₀) (P2.asOver S₀)).left = 𝟙 P2
  rw [projBaseChange_hom_snd]
  have hid : mapPGr (algebraMap ℂ ℂ) = GradedRingHom.id (PGr ℂ) := by
    apply gradedRingHom_PGr_ext
    · intro c; simp [mapPGr]
    · intro j; simp [mapPGr]
  exact (projMap_congr hid _ (by simp)).trans Proj.map_id

-- Regular action of `Gm2` on `P2` via `s*(x+z) - z`, `t*(y+z) - z`, `z`
abbrev s2 : B2 := b2Single 1 0
abbrev s2Inv : B2 := b2Single (-1) 0
abbrev t2B : B2 := b2Single 0 1
abbrev t2BInv : B2 := b2Single 0 (-1)

lemma s2_mul_inv : s2 * s2Inv = 1 := by simp [s2, s2Inv, b2Single_mul, b2Single_zero]
lemma s2Inv_mul : s2Inv * s2 = 1 := by simp [s2, s2Inv, b2Single_mul, b2Single_zero]
lemma t2B_mul_inv : t2B * t2BInv = 1 := by simp [t2B, t2BInv, b2Single_mul, b2Single_zero]
lemma t2BInv_mul : t2BInv * t2B = 1 := by simp [t2B, t2BInv, b2Single_mul, b2Single_zero]

lemma hom1_linear_PGr {R : Type} [CommRing R] (c : R) (k : Fin 3) :
    (MvPolynomial.C c * (MvPolynomial.X k + MvPolynomial.X 2) - MvPolynomial.X 2 : P3 R) ∈
      PGr R 1 := by
  have h1 : (MvPolynomial.X k + MvPolynomial.X 2 : P3 R).IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X R k).add (MvPolynomial.isHomogeneous_X R 2)
  exact (h1.C_mul c).sub (MvPolynomial.isHomogeneous_X R 2)

def actVecB2 : Fin 3 → P3 B2 :=
  ![MvPolynomial.C s2 * (MvPolynomial.X 0 + MvPolynomial.X 2) - MvPolynomial.X 2,
    MvPolynomial.C t2B * (MvPolynomial.X 1 + MvPolynomial.X 2) - MvPolynomial.X 2,
    MvPolynomial.X 2]

def actVecB2Inv : Fin 3 → P3 B2 :=
  ![MvPolynomial.C s2Inv * (MvPolynomial.X 0 + MvPolynomial.X 2) - MvPolynomial.X 2,
    MvPolynomial.C t2BInv * (MvPolynomial.X 1 + MvPolynomial.X 2) - MvPolynomial.X 2,
    MvPolynomial.X 2]

lemma actVecB2_hom (j : Fin 3) : actVecB2 j ∈ PGr B2 1 := by
  fin_cases j
  · exact hom1_linear_PGr s2 0
  · exact hom1_linear_PGr t2B 1
  · exact MvPolynomial.isHomogeneous_X B2 2

lemma actVecB2Inv_hom (j : Fin 3) : actVecB2Inv j ∈ PGr B2 1 := by
  fin_cases j
  · exact hom1_linear_PGr s2Inv 0
  · exact hom1_linear_PGr t2BInv 1
  · exact MvPolynomial.isHomogeneous_X B2 2

def actGraded : PGr ℂ →+*ᵍ PGr B2 :=
  linearPGrHom (algebraMap ℂ B2) actVecB2 actVecB2_hom

def shearGraded : PGr B2 →+*ᵍ PGr B2 :=
  linearPGrHom (RingHom.id B2) actVecB2 actVecB2_hom

def shearGradedInv : PGr B2 →+*ᵍ PGr B2 :=
  linearPGrHom (RingHom.id B2) actVecB2Inv actVecB2Inv_hom

lemma shearGradedInv_comp_shearGraded :
    shearGradedInv.comp shearGraded = GradedRingHom.id (PGr B2) := by
  apply gradedRingHom_PGr_ext
  · intro b
    simp [shearGraded, shearGradedInv, linearPGrHom_C]
  · intro j
    match j with
    | 0 =>
      simp only [GradedRingHom.comp_apply, GradedRingHom.id_apply, shearGraded, shearGradedInv,
        linearPGrHom_X, actVecB2, actVecB2Inv, Matrix.cons_val_zero, Matrix.cons_val,
        map_sub, map_mul, map_add, linearPGrHom_C, RingHom.id_apply]
      rw [sub_add_cancel, ← _root_.mul_assoc, ← map_mul, s2_mul_inv, map_one,
        _root_.one_mul, add_sub_cancel_right]
    | 1 =>
      simp only [GradedRingHom.comp_apply, GradedRingHom.id_apply, shearGraded, shearGradedInv,
        linearPGrHom_X, actVecB2, actVecB2Inv, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.cons_val, map_sub, map_mul, map_add, linearPGrHom_C, RingHom.id_apply]
      rw [sub_add_cancel, ← _root_.mul_assoc, ← map_mul, t2B_mul_inv, map_one,
        _root_.one_mul, add_sub_cancel_right]
    | 2 =>
      simp [shearGraded, shearGradedInv, linearPGrHom_X, actVecB2, actVecB2Inv]

lemma shearGraded_comp_shearGradedInv :
    shearGraded.comp shearGradedInv = GradedRingHom.id (PGr B2) := by
  apply gradedRingHom_PGr_ext
  · intro b
    simp [shearGraded, shearGradedInv, linearPGrHom_C]
  · intro j
    match j with
    | 0 =>
      simp only [GradedRingHom.comp_apply, GradedRingHom.id_apply, shearGraded, shearGradedInv,
        linearPGrHom_X, actVecB2, actVecB2Inv, Matrix.cons_val_zero, Matrix.cons_val,
        map_sub, map_mul, map_add, linearPGrHom_C, RingHom.id_apply]
      rw [sub_add_cancel, ← _root_.mul_assoc, ← map_mul, s2Inv_mul, map_one,
        _root_.one_mul, add_sub_cancel_right]
    | 1 =>
      simp only [GradedRingHom.comp_apply, GradedRingHom.id_apply, shearGraded, shearGradedInv,
        linearPGrHom_X, actVecB2, actVecB2Inv, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.cons_val, map_sub, map_mul, map_add, linearPGrHom_C, RingHom.id_apply]
      rw [sub_add_cancel, ← _root_.mul_assoc, ← map_mul, t2BInv_mul, map_one,
        _root_.one_mul, add_sub_cancel_right]
    | 2 =>
      simp [shearGraded, shearGradedInv, linearPGrHom_X, actVecB2, actVecB2Inv]

lemma irrelevant_le_map_actGraded :
    HomogeneousIdeal.irrelevant (PGr B2) ≤
      (HomogeneousIdeal.irrelevant (PGr ℂ)).map actGraded := by
  change (HomogeneousIdeal.irrelevant (PGr B2)).toIdeal ≤
    Ideal.map actGraded.toRingHom (HomogeneousIdeal.irrelevant (PGr ℂ)).toIdeal
  refine (irrelevant_PGr_le_span B2).trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨k, rfl⟩
  have hmem : ∀ j : Fin 3,
      actGraded (MvPolynomial.X j) ∈
        Ideal.map actGraded.toRingHom (HomogeneousIdeal.irrelevant (PGr ℂ)).toIdeal := fun j =>
    Ideal.mem_map_of_mem _ (mem_irrelevant_of_mem_PGr one_pos (xk_mem ℂ j))
  fin_cases k
  · have h0 : (MvPolynomial.X 0 : P3 B2) =
        MvPolynomial.C s2Inv * (actGraded (MvPolynomial.X 0) + actGraded (MvPolynomial.X 2)) -
          actGraded (MvPolynomial.X 2) := by
      simp only [actGraded, linearPGrHom_X, actVecB2, Matrix.cons_val_zero, Matrix.cons_val]
      have : (MvPolynomial.C s2 * (MvPolynomial.X 0 + MvPolynomial.X 2) - MvPolynomial.X 2 +
          MvPolynomial.X 2 : P3 B2) =
          MvPolynomial.C s2 * (MvPolynomial.X 0 + MvPolynomial.X 2) := by
        ring
      rw [this, ← _root_.mul_assoc, ← map_mul, s2Inv_mul, map_one]; ring
    change (MvPolynomial.X 0 : P3 B2) ∈ _
    rw [h0]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.add_mem _ (hmem 0) (hmem 2))) (hmem 2)
  · have h1 : (MvPolynomial.X 1 : P3 B2) =
        MvPolynomial.C t2BInv * (actGraded (MvPolynomial.X 1) + actGraded (MvPolynomial.X 2)) -
          actGraded (MvPolynomial.X 2) := by
      simp only [actGraded, linearPGrHom_X, actVecB2, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.cons_val]
      have : (MvPolynomial.C t2B * (MvPolynomial.X 1 + MvPolynomial.X 2) - MvPolynomial.X 2 +
          MvPolynomial.X 2 : P3 B2) =
          MvPolynomial.C t2B * (MvPolynomial.X 1 + MvPolynomial.X 2) := by
        ring
      rw [this, ← _root_.mul_assoc, ← map_mul, t2BInv_mul, map_one]; ring
    change (MvPolynomial.X 1 : P3 B2) ∈ _
    rw [h1]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.add_mem _ (hmem 1) (hmem 2))) (hmem 2)
  · have h2 : (MvPolynomial.X 2 : P3 B2) = actGraded (MvPolynomial.X 2) := by
      simp [actGraded, linearPGrHom_X, actVecB2]
    change (MvPolynomial.X 2 : P3 B2) ∈ _
    rw [h2]; exact hmem 2

lemma irrelevant_le_map_shearGraded :
    HomogeneousIdeal.irrelevant (PGr B2) ≤
      (HomogeneousIdeal.irrelevant (PGr B2)).map shearGraded := by
  change (HomogeneousIdeal.irrelevant (PGr B2)).toIdeal ≤
    Ideal.map shearGraded.toRingHom (HomogeneousIdeal.irrelevant (PGr B2)).toIdeal
  intro p hp
  have h1 : p = shearGraded (shearGradedInv p) :=
    (congrArg (fun φ : PGr B2 →+*ᵍ PGr B2 => φ p) shearGraded_comp_shearGradedInv).symm
  rw [h1]
  exact Ideal.mem_map_of_mem _ (mem_irrelevant_map_of_gradedHom shearGradedInv hp)

lemma irrelevant_le_map_shearGradedInv :
    HomogeneousIdeal.irrelevant (PGr B2) ≤
      (HomogeneousIdeal.irrelevant (PGr B2)).map shearGradedInv := by
  change (HomogeneousIdeal.irrelevant (PGr B2)).toIdeal ≤
    Ideal.map shearGradedInv.toRingHom (HomogeneousIdeal.irrelevant (PGr B2)).toIdeal
  intro p hp
  have h1 : p = shearGradedInv (shearGraded p) :=
    (congrArg (fun φ : PGr B2 →+*ᵍ PGr B2 => φ p) shearGradedInv_comp_shearGraded).symm
  rw [h1]
  exact Ideal.mem_map_of_mem _ (mem_irrelevant_map_of_gradedHom shearGraded hp)

def actP2_left : (Gm2 ⊗ P2.asOver S₀).left ⟶ P2 :=
  (projBaseChange B2).inv ≫ Proj.map actGraded irrelevant_le_map_actGraded

lemma actP2_left_over : actP2_left ≫ (P2 ↘ S₀) = (Gm2 ⊗ P2.asOver S₀).hom := by
  dsimp only [actP2_left]
  rw [Category.assoc]
  have h := projMap_comp_projToSpec actGraded irrelevant_le_map_actGraded (algebraMap ℂ B2)
    (fun r => linearPGrHom_C _ _ _ r)
  change (projBaseChange B2).inv ≫ (Proj.map actGraded _ ≫ projToSpec ℂ) = _
  rw [h, ← Category.assoc, ← projBaseChange_hom_fst B2]
  change ((projBaseChange B2).inv ≫ (projBaseChange B2).hom ≫
      (fst Gm2 (P2.asOver S₀)).left) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B2)) = _
  rw [Iso.inv_hom_id_assoc]
  rfl

def actP2 : Gm2 ⊗ P2.asOver S₀ ⟶ P2.asOver S₀ :=
  Over.homMk actP2_left actP2_left_over

lemma actP2_one : (η[Gm2] ▷ P2.asOver S₀) ≫ actP2 = (λ_ (P2.asOver S₀)).hom := by
  ext : 1
  have hL : (projBaseChange ℂ).hom ≫ (unitIsoS0.hom ▷ P2.asOver S₀).left ≫
      ((η[Gm2] ▷ P2.asOver S₀) ≫ actP2).left = 𝟙 P2 := by
    let ε : B2 →ₐ[ℂ] ℂ := Bialgebra.counitAlgHom ℂ B2
    have hη : unitIsoS0.hom ≫ η[Gm2] = (Spec.map (CommRingCat.ofHom ε.toRingHom)).asOver S₀ := by
      ext : 1
      change 𝟙 S₀ ≫ η[Gm2].left = Spec.map (CommRingCat.ofHom ε.toRingHom)
      rw [Category.id_comp]
      exact one_spec_asOver_spec_left
    have hnat := projBaseChange_naturality ε
    change (projBaseChange ℂ).hom ≫ (unitIsoS0.hom ▷ P2.asOver S₀).left ≫
      ((η[Gm2] ▷ P2.asOver S₀).left ≫
        ((projBaseChange B2).inv ≫ Proj.map actGraded irrelevant_le_map_actGraded)) = 𝟙 P2
    rw [← Category.assoc ((unitIsoS0.hom ▷ P2.asOver S₀).left),
      show (unitIsoS0.hom ▷ P2.asOver S₀).left ≫ (η[Gm2] ▷ P2.asOver S₀).left =
          ((unitIsoS0.hom ≫ η[Gm2]) ▷ P2.asOver S₀).left by
        rw [comp_whiskerRight]; rfl,
      hη, ← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id_assoc, ← Proj.map_comp]
    have hid : (mapPGr ε.toRingHom).comp actGraded = GradedRingHom.id (PGr ℂ) := by
      apply gradedRingHom_PGr_ext
      · intro c
        change MvPolynomial.map ε.toRingHom (actGraded (MvPolynomial.C c)) = MvPolynomial.C c
        rw [actGraded, linearPGrHom_C, MvPolynomial.map_C]
        change MvPolynomial.C (ε (algebraMap ℂ B2 c)) = MvPolynomial.C c
        rw [ε.commutes]
        rfl
      · intro j
        have hs : ε s2 = 1 := by
          simp [ε, s2, b2Single, Bialgebra.counitAlgHom_apply]
        have ht : ε t2B = 1 := by
          simp [ε, t2B, b2Single, Bialgebra.counitAlgHom_apply]
        match j with
        | 0 => simp [mapPGr_apply, actGraded, linearPGrHom_X, actVecB2, hs]
        | 1 => simp [mapPGr_apply, actGraded, linearPGrHom_X, actVecB2, ht]
        | 2 => simp [mapPGr_apply, actGraded, linearPGrHom_X, actVecB2]
    exact (projMap_congr hid _ (by simp)).trans Proj.map_id
  have hIso : IsIso ((projBaseChange ℂ).hom ≫ (unitIsoS0.hom ▷ P2.asOver S₀).left) := by
    have : IsIso (unitIsoS0.hom ▷ P2.asOver S₀).left :=
      show IsIso ((Over.forget S₀).map (whiskerRightIso unitIsoS0 (P2.asOver S₀)).hom) from
        inferInstance
    infer_instance
  rw [← cancel_epi ((projBaseChange ℂ).hom ≫ (unitIsoS0.hom ▷ P2.asOver S₀).left),
    Category.assoc, Category.assoc, hL, projBaseChange_ℂ_leftUnitor]

lemma actP2_mul :
    (μ[Gm2] ▷ P2.asOver S₀) ≫ actP2 =
      (α_ Gm2 Gm2 (P2.asOver S₀)).hom ≫ (Gm2 ◁ actP2) ≫ actP2 := by
  ext : 1
  let B22 := TensorProduct ℂ B2 B2
  let pb22 := pullbackSpecIso ℂ B2 B2
  let pb22Over : (Gm2 ⊗ Gm2) ≅ (Spec (.of B22)).asOver S₀ :=
    Over.isoMk pb22 (by
      change pb22.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B22)) =
        pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B2))
      rw [← Iso.eq_inv_comp, ← Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp])
  let e22 : Proj (PGr B22) ≅ ((Gm2 ⊗ Gm2) ⊗ P2.asOver S₀).left :=
    (projBaseChange B22) ≪≫
      ⟨(pb22Over.inv ▷ P2.asOver S₀).left, (pb22Over.hom ▷ P2.asOver S₀).left,
        by change ((pb22Over.inv ▷ P2.asOver S₀) ≫ (pb22Over.hom ▷ P2.asOver S₀)).left = _
           rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]; rfl,
        by change ((pb22Over.hom ▷ P2.asOver S₀) ≫ (pb22Over.inv ▷ P2.asOver S₀)).left = _
           rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]; rfl⟩
  rw [← cancel_epi e22.hom]
  let Δ : B2 →ₐ[ℂ] B22 := Bialgebra.comulAlgHom ℂ B2
  have hLHS : e22.hom ≫ ((μ[Gm2] ▷ P2.asOver S₀) ≫ actP2).left =
      Proj.map ((mapPGr Δ.toRingHom).comp actGraded)
        (HomogeneousIdeal.irrelevant_le_map_comp irrelevant_le_map_actGraded
          (irrelevant_PGr_le_map Δ.toRingHom)) := by
    have hμ : (pb22Over.inv ≫ μ[Gm2]) = (Spec.map (CommRingCat.ofHom Δ.toRingHom)).asOver S₀ := by
      ext : 1
      change pb22.inv ≫ (pb22.hom ≫ Spec.map (CommRingCat.ofHom Δ.toRingHom)) =
        Spec.map (CommRingCat.ofHom Δ.toRingHom)
      rw [Iso.inv_hom_id_assoc]
    have h1 : e22.hom ≫ (μ[Gm2] ▷ P2.asOver S₀).left =
        (projBaseChange B22).hom ≫
          (((Spec.map (CommRingCat.ofHom Δ.toRingHom)).asOver S₀) ▷ P2.asOver S₀).left := by
      dsimp only [e22]
      rw [Iso.trans_hom, Category.assoc]
      change (projBaseChange B22).hom ≫
          ((pb22Over.inv ▷ P2.asOver S₀) ≫ (μ[Gm2] ▷ P2.asOver S₀)).left = _
      rw [← comp_whiskerRight, hμ]
    change e22.hom ≫ (μ[Gm2] ▷ P2.asOver S₀).left ≫
        ((projBaseChange B2).inv ≫ Proj.map actGraded irrelevant_le_map_actGraded) = _
    rw [← Category.assoc, h1, ← projBaseChange_naturality Δ, Category.assoc, Iso.hom_inv_id_assoc,
      Proj.map_comp]
  let incL : B2 →ₐ[ℂ] B22 := Algebra.TensorProduct.includeLeft
  let incR : B2 →ₐ[ℂ] B22 := Algebra.TensorProduct.includeRight
  let step1Vec : Fin 3 → P3 B22 :=
    ![MvPolynomial.C (incR s2) * (MvPolynomial.X 0 + MvPolynomial.X 2) - MvPolynomial.X 2,
      MvPolynomial.C (incR t2B) * (MvPolynomial.X 1 + MvPolynomial.X 2) - MvPolynomial.X 2,
      MvPolynomial.X 2]
  have hstep1Vec : ∀ j, step1Vec j ∈ PGr B22 1 := by
    intro j; fin_cases j
    · exact hom1_linear_PGr (incR s2) 0
    · exact hom1_linear_PGr (incR t2B) 1
    · exact xk_mem B22 2
  let step1Graded : PGr B2 →+*ᵍ PGr B22 := linearPGrHom incL.toRingHom step1Vec hstep1Vec
  have hstep1_irrel : HomogeneousIdeal.irrelevant (PGr B22) ≤
      (HomogeneousIdeal.irrelevant (PGr B2)).map step1Graded := by
    change (HomogeneousIdeal.irrelevant (PGr B22)).toIdeal ≤
      Ideal.map step1Graded.toRingHom (HomogeneousIdeal.irrelevant (PGr B2)).toIdeal
    refine (irrelevant_PGr_le_span B22).trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩
    have hmem : ∀ j : Fin 3,
        step1Graded (MvPolynomial.X j) ∈
          Ideal.map step1Graded.toRingHom (HomogeneousIdeal.irrelevant (PGr B2)).toIdeal := fun j =>
      Ideal.mem_map_of_mem _ (mem_irrelevant_of_mem_PGr one_pos (xk_mem B2 j))
    match k with
    | 0 =>
      have h0 : (MvPolynomial.X 0 : P3 B22) =
          MvPolynomial.C (incR s2Inv) *
            (step1Graded (MvPolynomial.X 0) + step1Graded (MvPolynomial.X 2)) -
            step1Graded (MvPolynomial.X 2) := by
        simp only [step1Graded, linearPGrHom_X, step1Vec, Matrix.cons_val_zero, Matrix.cons_val]
        have : (MvPolynomial.C (incR s2) * (MvPolynomial.X 0 + MvPolynomial.X 2) -
            MvPolynomial.X 2 + MvPolynomial.X 2 : P3 B22) =
            MvPolynomial.C (incR s2) * (MvPolynomial.X 0 + MvPolynomial.X 2) := by ring
        rw [this, ← _root_.mul_assoc, ← map_mul, ← map_mul, s2Inv_mul, map_one, map_one]; ring
      change (MvPolynomial.X 0 : P3 B22) ∈ _
      rw [h0]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.add_mem _ (hmem 0) (hmem 2))) (hmem 2)
    | 1 =>
      have h1 : (MvPolynomial.X 1 : P3 B22) =
          MvPolynomial.C (incR t2BInv) *
            (step1Graded (MvPolynomial.X 1) + step1Graded (MvPolynomial.X 2)) -
            step1Graded (MvPolynomial.X 2) := by
        simp only [step1Graded, linearPGrHom_X, step1Vec, Matrix.cons_val_one, Matrix.cons_val_zero,
          Matrix.cons_val]
        have : (MvPolynomial.C (incR t2B) * (MvPolynomial.X 1 + MvPolynomial.X 2) -
            MvPolynomial.X 2 + MvPolynomial.X 2 : P3 B22) =
            MvPolynomial.C (incR t2B) * (MvPolynomial.X 1 + MvPolynomial.X 2) := by ring
        rw [this, ← _root_.mul_assoc, ← map_mul, ← map_mul, t2BInv_mul, map_one, map_one]; ring
      change (MvPolynomial.X 1 : P3 B22) ∈ _
      rw [h1]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.add_mem _ (hmem 1) (hmem 2))) (hmem 2)
    | 2 =>
      have h2 : (MvPolynomial.X 2 : P3 B22) = step1Graded (MvPolynomial.X 2) := by
        simp [step1Graded, linearPGrHom_X, step1Vec]
      change (MvPolynomial.X 2 : P3 B22) ∈ _
      rw [h2]; exact hmem 2
  have hstep1_geom :
      Proj.map step1Graded hstep1_irrel ≫ (projBaseChange B2).hom =
        e22.hom ≫ ((α_ Gm2 Gm2 (P2.asOver S₀)).hom ≫ (Gm2 ◁ actP2)).left := by
    apply pullback.hom_ext
    · have hL : (Proj.map step1Graded hstep1_irrel ≫ (projBaseChange B2).hom) ≫
          pullback.fst ((Spec (.of B2)).asOver S₀).hom (P2.asOver S₀).hom =
          projToSpec B22 ≫ Spec.map (CommRingCat.ofHom incL.toRingHom) := by
        rw [Category.assoc]
        exact (congrArg (_ ≫ ·) (projBaseChange_hom_fst B2)).trans
          (projMap_comp_projToSpec step1Graded hstep1_irrel incL.toRingHom
            (fun b => linearPGrHom_C _ _ _ b))
      have hR : (e22.hom ≫ ((α_ Gm2 Gm2 (P2.asOver S₀)).hom ≫ (Gm2 ◁ actP2)).left) ≫
          pullback.fst ((Spec (.of B2)).asOver S₀).hom (P2.asOver S₀).hom =
          projToSpec B22 ≫ Spec.map (CommRingCat.ofHom incL.toRingHom) := by
        have hR1 : (e22.hom ≫ ((α_ Gm2 Gm2 (P2.asOver S₀)).hom ≫ (Gm2 ◁ actP2)).left) ≫
            pullback.fst Gm2.hom (P2.asOver S₀).hom =
            ((projBaseChange B22).hom ≫ pullback.fst _ _) ≫
              (pb22Over.inv.left ≫ pullback.fst Gm2.hom Gm2.hom) := by
          dsimp only [e22, Iso.trans_hom]
          rw [Over.comp_left, Category.assoc, Category.assoc, Category.assoc,
            Category.assoc, Over.whiskerLeft_left_fst,
            show (α_ Gm2 Gm2 (P2.asOver S₀)).hom.left ≫
              pullback.fst Gm2.hom (Gm2 ⊗ P2.asOver S₀).hom =
              pullback.fst _ _ ≫ pullback.fst _ _ from
              Over.associator_hom_left_fst Gm2 Gm2 (P2.asOver S₀),
            Over.whiskerRight_left_fst_assoc]
        have hR2 : ((projBaseChange B22).hom ≫ pullback.fst _ _) ≫
            (pb22Over.inv.left ≫ pullback.fst Gm2.hom Gm2.hom) =
            projToSpec B22 ≫ (pb22.inv ≫ pullback.fst _ _) :=
          congrArg (· ≫ (pb22.inv ≫ pullback.fst _ _)) (projBaseChange_hom_fst B22)
        have hR3 : projToSpec B22 ≫ (pb22.inv ≫ pullback.fst _ _) =
            projToSpec B22 ≫ Spec.map (CommRingCat.ofHom incL.toRingHom) :=
          congrArg (projToSpec B22 ≫ ·) (pullbackSpecIso_inv_fst ℂ B2 B2)
        exact hR1.trans (hR2.trans hR3)
      exact hL.trans hR.symm
    · have hL : (Proj.map step1Graded hstep1_irrel ≫ (projBaseChange B2).hom) ≫
          pullback.snd ((Spec (.of B2)).asOver S₀).hom (P2.asOver S₀).hom =
          Proj.map (step1Graded.comp (mapPGr (algebraMap ℂ B2)))
            (HomogeneousIdeal.irrelevant_le_map_comp (irrelevant_PGr_le_map (algebraMap ℂ B2))
              hstep1_irrel) := by
        rw [Category.assoc]
        exact (congrArg (_ ≫ ·) (projBaseChange_hom_snd B2)).trans (Proj.map_comp _ _ _ _).symm
      have hcomp_s : step1Graded.comp (mapPGr (algebraMap ℂ B2)) =
          (mapPGr incR.toRingHom).comp actGraded := by
        apply gradedRingHom_PGr_ext
        · intro c
          change step1Graded (MvPolynomial.map (algebraMap ℂ B2) (MvPolynomial.C c)) =
            MvPolynomial.map incR.toRingHom (actGraded (MvPolynomial.C c))
          dsimp only [step1Graded]
          rw [MvPolynomial.map_C, actGraded, linearPGrHom_C, linearPGrHom_C, MvPolynomial.map_C]
          change MvPolynomial.C (incL (algebraMap ℂ B2 c)) =
            MvPolynomial.C (incR (algebraMap ℂ B2 c))
          rw [incL.commutes, incR.commutes]
        · intro j
          match j with
          | 0 => simp [step1Graded, actGraded, mapPGr_apply, linearPGrHom_X, step1Vec, actVecB2]
          | 1 => simp [step1Graded, actGraded, mapPGr_apply, linearPGrHom_X, step1Vec, actVecB2]
          | 2 => simp [step1Graded, actGraded, mapPGr_apply, linearPGrHom_X, step1Vec, actVecB2]
      have hsnd_lhs : Proj.map (step1Graded.comp (mapPGr (algebraMap ℂ B2)))
          (HomogeneousIdeal.irrelevant_le_map_comp (irrelevant_PGr_le_map (algebraMap ℂ B2))
            hstep1_irrel) =
          Proj.map (mapPGr incR.toRingHom) (irrelevant_PGr_le_map incR.toRingHom) ≫
            Proj.map actGraded irrelevant_le_map_actGraded := by
        rw [← Proj.map_comp]
        exact projMap_congr hcomp_s _ _
      have hR : (e22.hom ≫ ((α_ Gm2 Gm2 (P2.asOver S₀)).hom ≫ (Gm2 ◁ actP2)).left) ≫
          pullback.snd ((Spec (.of B2)).asOver S₀).hom (P2.asOver S₀).hom =
          Proj.map (mapPGr incR.toRingHom) (irrelevant_PGr_le_map incR.toRingHom) ≫
            Proj.map actGraded irrelevant_le_map_actGraded := by
        have hsnd_eq : (pb22Over.inv ▷ P2.asOver S₀).left ≫
            ((α_ Gm2 Gm2 (P2.asOver S₀)).hom.left ≫ pullback.snd Gm2.hom (Gm2 ⊗ P2.asOver S₀).hom) =
            (((Spec.map (CommRingCat.ofHom incR.toRingHom)).asOver S₀) ▷ P2.asOver S₀).left := by
          apply pullback.hom_ext
          · rw [Category.assoc, Category.assoc,
              show (α_ Gm2 Gm2 (P2.asOver S₀)).hom.left ≫
                pullback.snd Gm2.hom (Gm2 ⊗ P2.asOver S₀).hom ≫ pullback.fst _ _ =
                pullback.fst _ _ ≫ pullback.snd _ _ from
                Over.associator_hom_left_snd_fst Gm2 Gm2 (P2.asOver S₀),
              Over.whiskerRight_left_fst_assoc, Over.whiskerRight_left_fst]
            change (pullback.fst _ _ ≫ pb22.inv) ≫ pullback.snd _ _ = _
            rw [Category.assoc, pullbackSpecIso_inv_snd]
            rfl
          · rw [Category.assoc, Category.assoc,
              show (α_ Gm2 Gm2 (P2.asOver S₀)).hom.left ≫
                pullback.snd Gm2.hom (Gm2 ⊗ P2.asOver S₀).hom ≫ pullback.snd _ _ =
                pullback.snd _ _ from
                Over.associator_hom_left_snd_snd Gm2 Gm2 (P2.asOver S₀),
              Over.whiskerRight_left_snd, Over.whiskerRight_left_snd]
        have hR1 : (e22.hom ≫ ((α_ Gm2 Gm2 (P2.asOver S₀)).hom ≫ (Gm2 ◁ actP2)).left) ≫
            pullback.snd Gm2.hom (P2.asOver S₀).hom =
            ((projBaseChange B22).hom ≫
              (((Spec.map (CommRingCat.ofHom incR.toRingHom)).asOver S₀) ▷ P2.asOver S₀).left) ≫
                actP2.left := by
          dsimp only [e22, Iso.trans_hom]
          rw [Over.comp_left, Category.assoc, Category.assoc, Category.assoc,
            Category.assoc, Over.whiskerLeft_left_snd,
            ← Category.assoc ((α_ Gm2 Gm2 (P2.asOver S₀)).hom.left),
            ← Category.assoc ((pb22Over.inv ▷ P2.asOver S₀).left),
            hsnd_eq, ← Category.assoc ((projBaseChange B22).hom)]
        have hR2 : ((projBaseChange B22).hom ≫
            (((Spec.map (CommRingCat.ofHom incR.toRingHom)).asOver S₀) ▷ P2.asOver S₀).left) ≫
              ((projBaseChange B2).inv ≫ Proj.map actGraded irrelevant_le_map_actGraded) =
            Proj.map (mapPGr incR.toRingHom) (irrelevant_PGr_le_map incR.toRingHom) ≫
              Proj.map actGraded irrelevant_le_map_actGraded := by
          rw [← projBaseChange_naturality incR, Category.assoc, Iso.hom_inv_id_assoc]
        exact hR1.trans hR2
      exact hL.trans (hsnd_lhs.trans hR.symm)
  have hRHS : e22.hom ≫ ((α_ Gm2 Gm2 (P2.asOver S₀)).hom ≫ (Gm2 ◁ actP2) ≫ actP2).left =
      Proj.map (step1Graded.comp actGraded)
        (HomogeneousIdeal.irrelevant_le_map_comp irrelevant_le_map_actGraded hstep1_irrel) := by
    change e22.hom ≫ ((α_ Gm2 Gm2 (P2.asOver S₀)).hom ≫ (Gm2 ◁ actP2)).left ≫
        ((projBaseChange B2).inv ≫ Proj.map actGraded irrelevant_le_map_actGraded) = _
    rw [← Category.assoc, ← hstep1_geom, Category.assoc, Iso.hom_inv_id_assoc, Proj.map_comp]
  rw [hLHS, hRHS]
  have hfinal : (mapPGr Δ.toRingHom).comp actGraded = step1Graded.comp actGraded := by
    apply gradedRingHom_PGr_ext
    · intro c
      change MvPolynomial.map Δ.toRingHom (actGraded (MvPolynomial.C c)) =
        step1Graded (actGraded (MvPolynomial.C c))
      dsimp only [step1Graded]
      rw [actGraded, linearPGrHom_C, MvPolynomial.map_C, linearPGrHom_C]
      change MvPolynomial.C (Δ (algebraMap ℂ B2 c)) = MvPolynomial.C (incL (algebraMap ℂ B2 c))
      rw [Δ.commutes, incL.commutes]
    · intro j
      have hΔs : Δ s2 = incL s2 * incR s2 := by
        dsimp only [Δ, incL, incR, s2, b2Single]
        rw [Bialgebra.comulAlgHom_apply, AddMonoidAlgebra.comul_single,
          Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
        rfl
      have hΔt : Δ t2B = incL t2B * incR t2B := by
        dsimp only [Δ, incL, incR, t2B, b2Single]
        rw [Bialgebra.comulAlgHom_apply, AddMonoidAlgebra.comul_single,
          Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
        rfl
      match j with
      | 0 =>
        simp only [GradedRingHom.comp_apply, mapPGr_apply, actGraded, step1Graded, linearPGrHom_X,
          actVecB2, step1Vec, Matrix.cons_val_zero, Matrix.cons_val, map_sub, map_mul, map_add,
          linearPGrHom_C, MvPolynomial.map_C, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, hΔs]
        ring
      | 1 =>
        simp only [GradedRingHom.comp_apply, mapPGr_apply, actGraded, step1Graded, linearPGrHom_X,
          actVecB2, step1Vec, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
          map_sub, map_mul, map_add, linearPGrHom_C, MvPolynomial.map_C, MvPolynomial.map_X,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hΔt]
        ring
      | 2 =>
        simp [mapPGr_apply, actGraded, step1Graded, linearPGrHom_X, actVecB2, step1Vec]
  exact projMap_congr hfinal _ _

def rP2 : RegularAction Gm2 P2 where
  act := actP2
  one_act := actP2_one
  mul_act := actP2_mul

def shearP2 : (Gm2 ⊗ P2.asOver S₀).left ≅ (Gm2 ⊗ P2.asOver S₀).left where
  hom := (projBaseChange B2).inv ≫ Proj.map shearGraded irrelevant_le_map_shearGraded ≫
    (projBaseChange B2).hom
  inv := (projBaseChange B2).inv ≫ Proj.map shearGradedInv irrelevant_le_map_shearGradedInv ≫
    (projBaseChange B2).hom
  hom_inv_id := by
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc (Proj.map _ _),
      ← Proj.map_comp]
    have hid : Proj.map (shearGraded.comp shearGradedInv)
        (HomogeneousIdeal.irrelevant_le_map_comp irrelevant_le_map_shearGradedInv
          irrelevant_le_map_shearGraded) = 𝟙 (Proj (PGr B2)) :=
      (projMap_congr shearGraded_comp_shearGradedInv _ (by simp)).trans Proj.map_id
    rw [hid, Category.id_comp, Iso.inv_hom_id]
  inv_hom_id := by
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc (Proj.map _ _),
      ← Proj.map_comp]
    have hid : Proj.map (shearGradedInv.comp shearGraded)
        (HomogeneousIdeal.irrelevant_le_map_comp irrelevant_le_map_shearGraded
          irrelevant_le_map_shearGradedInv) = 𝟙 (Proj (PGr B2)) :=
      (projMap_congr shearGradedInv_comp_shearGraded _ (by simp)).trans Proj.map_id
    rw [hid, Category.id_comp, Iso.inv_hom_id]

lemma shearP2_hom_fst :
    shearP2.hom ≫ (fst Gm2 (P2.asOver S₀)).left = (fst Gm2 (P2.asOver S₀)).left := by
  dsimp only [shearP2]
  rw [Category.assoc, Category.assoc, projBaseChange_hom_fst]
  have h : Proj.map shearGraded irrelevant_le_map_shearGraded ≫ projToSpec B2 = projToSpec B2 := by
    have h0 := projMap_comp_projToSpec shearGraded irrelevant_le_map_shearGraded (RingHom.id B2)
      (fun b => linearPGrHom_C _ _ _ b)
    rw [show Spec.map (CommRingCat.ofHom (RingHom.id B2)) = 𝟙 (Spec (.of B2)) from Spec.map_id _,
      Category.comp_id] at h0
    exact h0
  have h1 : (projBaseChange B2).inv ≫ Proj.map shearGraded irrelevant_le_map_shearGraded ≫
      projToSpec B2 = (projBaseChange B2).inv ≫ projToSpec B2 := congrArg _ h
  have hp : projToSpec B2 = (projBaseChange B2).hom ≫ (fst Gm2 (P2.asOver S₀)).left :=
    (projBaseChange_hom_fst B2).symm
  have h2 : (projBaseChange B2).inv ≫ projToSpec B2 = (fst Gm2 (P2.asOver S₀)).left :=
    (congrArg ((projBaseChange B2).inv ≫ ·) hp).trans (Iso.inv_hom_id_assoc _ _)
  exact h1.trans h2

lemma shearP2_hom_snd :
    shearP2.hom ≫ (snd Gm2 (P2.asOver S₀)).left = rP2.act.left := by
  dsimp only [shearP2, rP2, actP2, actP2_left]
  rw [Category.assoc, Category.assoc, projBaseChange_hom_snd]
  change (projBaseChange B2).inv ≫
    (Proj.map shearGraded irrelevant_le_map_shearGraded ≫
      Proj.map (mapPGr (algebraMap ℂ B2)) (irrelevant_PGr_le_map (algebraMap ℂ B2))) = _
  rw [← Proj.map_comp]
  have heq : shearGraded.comp (mapPGr (algebraMap ℂ B2)) = actGraded := by
    apply gradedRingHom_PGr_ext
    · intro c
      change shearGraded (MvPolynomial.map (algebraMap ℂ B2) (MvPolynomial.C c)) =
        actGraded (MvPolynomial.C c)
      rw [MvPolynomial.map_C, shearGraded, actGraded, linearPGrHom_C, linearPGrHom_C]
      rfl
    · intro j
      match j with
      | 0 => simp [shearGraded, actGraded, mapPGr_apply, linearPGrHom_X, actVecB2]
      | 1 => simp [shearGraded, actGraded, mapPGr_apply, linearPGrHom_X, actVecB2]
      | 2 => simp [shearGraded, actGraded, mapPGr_apply, linearPGrHom_X, actVecB2]
  congr 1
  exact projMap_congr heq _ _

-- Embedding `Gm ⟶ Gm2` (`s ↦ (s, 1)`) and restricted regular `Gm`-action on `P2`
def embedB2toB1 : B2 →ₐc[ℂ] B1 :=
  AddMonoidAlgebra.mapDomainBialgHom ℂ (AddMonoidHom.fst ℤ ℤ)

def embedScheme : Gm ⟶ Gm2 :=
  (Spec.map (CommRingCat.ofHom embedB2toB1.toAlgHom.toRingHom)).asOver S₀

lemma one_comp_embedScheme : η[Gm] ≫ embedScheme = η[Gm2] := by
  ext : 1
  change Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom ℂ B1).toRingHom) ≫
      Spec.map (CommRingCat.ofHom embedB2toB1.toAlgHom.toRingHom) =
    Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom ℂ B2).toRingHom)
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  have halg : (Bialgebra.counitAlgHom ℂ B1).comp embedB2toB1.toAlgHom =
      Bialgebra.counitAlgHom ℂ B2 := by
    apply AddMonoidAlgebra.algHom_ext
    · intro mn
      simp [embedB2toB1, Bialgebra.counitAlgHom_apply]
    · refine AlgHom.ext fun c => ?_; simp
  exact congr_arg AlgHom.toRingHom halg

lemma mul_comp_embedScheme : μ[Gm] ≫ embedScheme = (embedScheme ⊗ₘ embedScheme) ≫ μ[Gm2] := by
  ext : 1
  let pb1 := pullbackSpecIso ℂ B1 B1
  let pb2 := pullbackSpecIso ℂ B2 B2
  let f12 : pullback (Spec.map (CommRingCat.ofHom (algebraMap ℂ B1)))
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ B1))) ⟶
      pullback (Spec.map (CommRingCat.ofHom (algebraMap ℂ B2)))
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ B2))) :=
    (embedScheme ⊗ₘ embedScheme).left
  change (pb1.hom ≫ Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom ℂ B1).toRingHom)) ≫
      Spec.map (CommRingCat.ofHom embedB2toB1.toAlgHom.toRingHom) =
    f12 ≫ (pb2.hom ≫ Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom ℂ B2).toRingHom))
  have hten : f12 ≫ pb2.hom =
      pb1.hom ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.map embedB2toB1.toAlgHom embedB2toB1.toAlgHom).toRingHom) := by
    rw [← cancel_mono pb2.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      ← cancel_epi pb1.inv, Category.assoc, Iso.inv_hom_id_assoc]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc]
      have hfst : f12 ≫ pullback.fst _ _ =
          pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom embedB2toB1.toAlgHom.toRingHom) :=
        Over.tensorHom_left_fst _ _ embedScheme embedScheme
      rw [hfst, pullbackSpecIso_inv_fst_assoc, pullbackSpecIso_inv_fst,
        ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2; refine RingHom.ext fun b => ?_; simp
    · rw [Category.assoc, Category.assoc]
      have hsnd : f12 ≫ pullback.snd _ _ =
          pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom embedB2toB1.toAlgHom.toRingHom) :=
        Over.tensorHom_left_snd _ _ embedScheme embedScheme
      rw [hsnd, pullbackSpecIso_inv_snd_assoc, pullbackSpecIso_inv_snd,
        ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2; refine RingHom.ext fun b => ?_; simp
  rw [← Category.assoc f12, hten, Category.assoc, Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 1; congr 2
  have halg : (Bialgebra.comulAlgHom ℂ B1).comp embedB2toB1.toAlgHom =
      (Algebra.TensorProduct.map embedB2toB1.toAlgHom embedB2toB1.toAlgHom).comp
        (Bialgebra.comulAlgHom ℂ B2) := by
    apply AddMonoidAlgebra.algHom_ext
    · intro mn
      simp [embedB2toB1, Bialgebra.comulAlgHom_apply]
    · refine AlgHom.ext fun c => ?_; simp
  exact congr_arg AlgHom.toRingHom halg

def rP2_1 : RegularAction Gm P2 where
  act := (embedScheme ▷ P2.asOver S₀) ≫ rP2.act
  one_act := by
    rw [← Category.assoc, ← comp_whiskerRight, one_comp_embedScheme, rP2.one_act]
  mul_act := by
    rw [← Category.assoc, ← comp_whiskerRight, mul_comp_embedScheme, comp_whiskerRight,
      Category.assoc, rP2.mul_act]
    simp only [← Category.assoc]
    congr 1
    have hassoc : ((embedScheme ⊗ₘ embedScheme) ▷ P2.asOver S₀) ≫
        (α_ Gm2 Gm2 (P2.asOver S₀)).hom =
        (α_ Gm Gm (P2.asOver S₀)).hom ≫ (embedScheme ⊗ₘ (embedScheme ▷ P2.asOver S₀)) := by
      simpa using associator_naturality embedScheme embedScheme (𝟙 (P2.asOver S₀))
    rw [hassoc, Category.assoc, tensorHom_def', Category.assoc, ← whisker_exchange,
      ← whiskerLeft_comp_assoc, ← Category.assoc]

def actVecB1 : Fin 3 → P3 B1 :=
  ![MvPolynomial.C (LaurentPolynomial.T 1) * (MvPolynomial.X 0 + MvPolynomial.X 2) -
      MvPolynomial.X 2,
    MvPolynomial.X 1,
    MvPolynomial.X 2]

def actVecB1Inv : Fin 3 → P3 B1 :=
  ![MvPolynomial.C (LaurentPolynomial.T (-1)) * (MvPolynomial.X 0 + MvPolynomial.X 2) -
      MvPolynomial.X 2,
    MvPolynomial.X 1,
    MvPolynomial.X 2]

lemma actVecB1_hom (j : Fin 3) : actVecB1 j ∈ PGr B1 1 := by
  fin_cases j
  · exact hom1_linear_PGr (LaurentPolynomial.T 1) 0
  · exact xk_mem B1 1
  · exact xk_mem B1 2

lemma actVecB1Inv_hom (j : Fin 3) : actVecB1Inv j ∈ PGr B1 1 := by
  fin_cases j
  · exact hom1_linear_PGr (LaurentPolynomial.T (-1)) 0
  · exact xk_mem B1 1
  · exact xk_mem B1 2

def shearGraded1 : PGr B1 →+*ᵍ PGr B1 :=
  linearPGrHom (RingHom.id B1) actVecB1 actVecB1_hom

def shearGraded1Inv : PGr B1 →+*ᵍ PGr B1 :=
  linearPGrHom (RingHom.id B1) actVecB1Inv actVecB1Inv_hom

lemma T1_mul_Tneg1 : (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) : B1) = 1 := by
  rw [← LaurentPolynomial.T_add]; simp

lemma Tneg1_mul_T1 : (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 : B1) = 1 := by
  rw [← LaurentPolynomial.T_add]; simp

lemma shearGraded1Inv_comp_shearGraded1 :
    shearGraded1Inv.comp shearGraded1 = GradedRingHom.id (PGr B1) := by
  apply gradedRingHom_PGr_ext
  · intro b; simp [shearGraded1, shearGraded1Inv, linearPGrHom_C]
  · intro j
    match j with
    | 0 =>
      simp only [GradedRingHom.comp_apply, GradedRingHom.id_apply, shearGraded1, shearGraded1Inv,
        linearPGrHom_X, actVecB1, actVecB1Inv, Matrix.cons_val_zero, Matrix.cons_val,
        map_sub, map_mul, map_add, linearPGrHom_C, RingHom.id_apply]
      rw [sub_add_cancel, ← _root_.mul_assoc, ← map_mul, T1_mul_Tneg1, map_one,
        _root_.one_mul, add_sub_cancel_right]
    | 1 => simp [shearGraded1, shearGraded1Inv, linearPGrHom_X, actVecB1, actVecB1Inv]
    | 2 => simp [shearGraded1, shearGraded1Inv, linearPGrHom_X, actVecB1, actVecB1Inv]

lemma shearGraded1_comp_shearGraded1Inv :
    shearGraded1.comp shearGraded1Inv = GradedRingHom.id (PGr B1) := by
  apply gradedRingHom_PGr_ext
  · intro b; simp [shearGraded1, shearGraded1Inv, linearPGrHom_C]
  · intro j
    match j with
    | 0 =>
      simp only [GradedRingHom.comp_apply, GradedRingHom.id_apply, shearGraded1, shearGraded1Inv,
        linearPGrHom_X, actVecB1, actVecB1Inv, Matrix.cons_val_zero, Matrix.cons_val,
        map_sub, map_mul, map_add, linearPGrHom_C, RingHom.id_apply]
      rw [sub_add_cancel, ← _root_.mul_assoc, ← map_mul, Tneg1_mul_T1, map_one,
        _root_.one_mul, add_sub_cancel_right]
    | 1 => simp [shearGraded1, shearGraded1Inv, linearPGrHom_X, actVecB1, actVecB1Inv]
    | 2 => simp [shearGraded1, shearGraded1Inv, linearPGrHom_X, actVecB1, actVecB1Inv]

lemma irrelevant_le_map_shearGraded1 :
    HomogeneousIdeal.irrelevant (PGr B1) ≤
      (HomogeneousIdeal.irrelevant (PGr B1)).map shearGraded1 := by
  change (HomogeneousIdeal.irrelevant (PGr B1)).toIdeal ≤
    Ideal.map shearGraded1.toRingHom (HomogeneousIdeal.irrelevant (PGr B1)).toIdeal
  intro p hp
  have h1 : p = shearGraded1 (shearGraded1Inv p) :=
    (congrArg (fun φ : PGr B1 →+*ᵍ PGr B1 => φ p) shearGraded1_comp_shearGraded1Inv).symm
  rw [h1]
  exact Ideal.mem_map_of_mem _ (mem_irrelevant_map_of_gradedHom shearGraded1Inv hp)

lemma irrelevant_le_map_shearGraded1Inv :
    HomogeneousIdeal.irrelevant (PGr B1) ≤
      (HomogeneousIdeal.irrelevant (PGr B1)).map shearGraded1Inv := by
  change (HomogeneousIdeal.irrelevant (PGr B1)).toIdeal ≤
    Ideal.map shearGraded1Inv.toRingHom (HomogeneousIdeal.irrelevant (PGr B1)).toIdeal
  intro p hp
  have h1 : p = shearGraded1Inv (shearGraded1 p) :=
    (congrArg (fun φ : PGr B1 →+*ᵍ PGr B1 => φ p) shearGraded1Inv_comp_shearGraded1).symm
  rw [h1]
  exact Ideal.mem_map_of_mem _ (mem_irrelevant_map_of_gradedHom shearGraded1 hp)

def shearP2_1 : (Gm ⊗ P2.asOver S₀).left ≅ (Gm ⊗ P2.asOver S₀).left where
  hom := (projBaseChange B1).inv ≫ Proj.map shearGraded1 irrelevant_le_map_shearGraded1 ≫
    (projBaseChange B1).hom
  inv := (projBaseChange B1).inv ≫ Proj.map shearGraded1Inv irrelevant_le_map_shearGraded1Inv ≫
    (projBaseChange B1).hom
  hom_inv_id := by
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc (Proj.map _ _),
      ← Proj.map_comp]
    have hid : Proj.map (shearGraded1.comp shearGraded1Inv)
        (HomogeneousIdeal.irrelevant_le_map_comp irrelevant_le_map_shearGraded1Inv
          irrelevant_le_map_shearGraded1) = 𝟙 (Proj (PGr B1)) :=
      (projMap_congr shearGraded1_comp_shearGraded1Inv _ (by simp)).trans Proj.map_id
    rw [hid, Category.id_comp, Iso.inv_hom_id]
  inv_hom_id := by
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc (Proj.map _ _),
      ← Proj.map_comp]
    have hid : Proj.map (shearGraded1Inv.comp shearGraded1)
        (HomogeneousIdeal.irrelevant_le_map_comp irrelevant_le_map_shearGraded1
          irrelevant_le_map_shearGraded1Inv) = 𝟙 (Proj (PGr B1)) :=
      (projMap_congr shearGraded1Inv_comp_shearGraded1 _ (by simp)).trans Proj.map_id
    rw [hid, Category.id_comp, Iso.inv_hom_id]

lemma shearP2_1_hom_fst :
    shearP2_1.hom ≫ (fst Gm (P2.asOver S₀)).left = (fst Gm (P2.asOver S₀)).left := by
  dsimp only [shearP2_1]
  rw [Category.assoc, Category.assoc, projBaseChange_hom_fst]
  have h : Proj.map shearGraded1 irrelevant_le_map_shearGraded1 ≫ projToSpec B1 =
      projToSpec B1 := by
    have h0 := projMap_comp_projToSpec shearGraded1 irrelevant_le_map_shearGraded1 (RingHom.id B1)
      (fun b => linearPGrHom_C _ _ _ b)
    rw [show Spec.map (CommRingCat.ofHom (RingHom.id B1)) = 𝟙 (Spec (.of B1)) from Spec.map_id _,
      Category.comp_id] at h0
    exact h0
  have h1 : (projBaseChange B1).inv ≫ Proj.map shearGraded1 irrelevant_le_map_shearGraded1 ≫
      projToSpec B1 = (projBaseChange B1).inv ≫ projToSpec B1 := congrArg _ h
  have hp : projToSpec B1 = (projBaseChange B1).hom ≫ (fst Gm (P2.asOver S₀)).left :=
    (projBaseChange_hom_fst B1).symm
  have h2 : (projBaseChange B1).inv ≫ projToSpec B1 = (fst Gm (P2.asOver S₀)).left :=
    (congrArg ((projBaseChange B1).inv ≫ ·) hp).trans (Iso.inv_hom_id_assoc _ _)
  exact h1.trans h2

lemma shearP2_1_hom_snd :
    shearP2_1.hom ≫ (snd Gm (P2.asOver S₀)).left = rP2_1.act.left := by
  dsimp only [shearP2_1, rP2_1, rP2, actP2, actP2_left]
  rw [Category.assoc, Category.assoc, projBaseChange_hom_snd]
  change (projBaseChange B1).inv ≫
    (Proj.map shearGraded1 irrelevant_le_map_shearGraded1 ≫
      Proj.map (mapPGr (algebraMap ℂ B1)) (irrelevant_PGr_le_map (algebraMap ℂ B1))) =
    ((embedScheme ▷ P2.asOver S₀).left ≫ (projBaseChange B2).inv) ≫
      Proj.map actGraded irrelevant_le_map_actGraded
  rw [← Proj.map_comp]
  have hnat := projBaseChange_naturality embedB2toB1.toAlgHom
  have h2 : (embedScheme ▷ P2.asOver S₀).left ≫ (projBaseChange B2).inv =
      (projBaseChange B1).inv ≫
        Proj.map (mapPGr embedB2toB1.toAlgHom.toRingHom)
          (irrelevant_PGr_le_map embedB2toB1.toAlgHom.toRingHom) := by
    rw [Iso.comp_inv_eq, Category.assoc, hnat, Iso.inv_hom_id_assoc]
    rfl
  rw [h2, Category.assoc, ← Proj.map_comp]
  congr 1
  have heq : shearGraded1.comp (mapPGr (algebraMap ℂ B1)) =
      (mapPGr embedB2toB1.toAlgHom.toRingHom).comp actGraded := by
    apply gradedRingHom_PGr_ext
    · intro c
      change shearGraded1 (MvPolynomial.map (algebraMap ℂ B1) (MvPolynomial.C c)) =
        MvPolynomial.map embedB2toB1.toAlgHom.toRingHom (actGraded (MvPolynomial.C c))
      rw [MvPolynomial.map_C, shearGraded1, actGraded, linearPGrHom_C, linearPGrHom_C,
        MvPolynomial.map_C]
      exact congrArg MvPolynomial.C (embedB2toB1.toAlgHom.commutes c).symm
    · intro j
      have hs : embedB2toB1 s2 = LaurentPolynomial.T 1 :=
        AddMonoidAlgebra.mapDomainBialgHom_single (AddMonoidHom.fst ℤ ℤ) (1, 0) (1 : ℂ)
      have ht : embedB2toB1 t2B = 1 := by
        simp [embedB2toB1, t2B, b2Single]
      match j with
      | 0 => simp [shearGraded1, mapPGr_apply, actGraded, linearPGrHom_X, actVecB1, actVecB2, hs]
      | 1 => simp [shearGraded1, mapPGr_apply, actGraded, linearPGrHom_X, actVecB1, actVecB2, ht]
      | 2 => simp [shearGraded1, mapPGr_apply, actGraded, linearPGrHom_X, actVecB1, actVecB2]
  exact projMap_congr heq _ _

/-! ## Section 6: Integrality of fiber products with `Gm` / `Gm2` and birational actions on `X` -/

lemma isDomain_tensor_B1 (R : Type) [CommRing R] [Algebra ℂ R] [IsDomain R] :
    IsDomain (TensorProduct ℂ B1 R) := by
  let e : TensorProduct ℂ B1 R ≃+* AddMonoidAlgebra R ℤ :=
    (Algebra.TensorProduct.comm ℂ B1 R).toRingEquiv.trans
      (AddMonoidAlgebra.scalarTensorEquiv ℂ R (M := ℤ)).toRingEquiv
  exact MulEquiv.isDomain (AddMonoidAlgebra R ℤ) e.toMulEquiv

lemma isDomain_tensor_B2 (R : Type) [CommRing R] [Algebra ℂ R] [IsDomain R] :
    IsDomain (TensorProduct ℂ B2 R) := by
  let e : TensorProduct ℂ B2 R ≃+* AddMonoidAlgebra R (ℤ × ℤ) :=
    (Algebra.TensorProduct.comm ℂ B2 R).toRingEquiv.trans
      (AddMonoidAlgebra.scalarTensorEquiv ℂ R (M := ℤ × ℤ)).toRingEquiv
  exact MulEquiv.isDomain (AddMonoidAlgebra R (ℤ × ℤ)) e.toMulEquiv

lemma isIntegral_pullback_of_tensor_domain (B : Type) [CommRing B] [Algebra ℂ B]
    (hDom : ∀ (R : Type) [CommRing R] [Algebra ℂ R] [IsDomain R], IsDomain (TensorProduct ℂ B R))
    (Z : Scheme.{0}) [Z.Over S₀] [IsIntegral Z] :
    IsIntegral (((Spec (.of B)).asOver S₀ ⊗ Z.asOver S₀).left) := by
  let P : Scheme.{0} := pullback (Spec.map (CommRingCat.ofHom (algebraMap ℂ B))) (Z ↘ S₀)
  let pSnd : P ⟶ Z := pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap ℂ B))) (Z ↘ S₀)
  let pFst : P ⟶ Spec (.of B) :=
    pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap ℂ B))) (Z ↘ S₀)
  -- Step 1: Every affine open immersion `eW : Spec R ⟶ Z` with `Nonempty (Spec R)` pulls back to
  -- an integral open subscheme `V` of `P`.
  have hchart : ∀ (R : Type) [CommRing R] (eW : Spec (.of R) ⟶ Z) [IsOpenImmersion eW]
      [Nonempty (Spec (.of R))], IsIntegral (pSnd ⁻¹ᵁ eW.opensRange).toScheme := by
    intro R _ eW _ _
    have hIntR : IsIntegral (Spec (.of R)) := isIntegral_of_isOpenImmersion eW
    have hDomR : IsDomain R := (affine_isIntegral_iff (.of R)).mp hIntR
    let rHom : ℂ →+* R := (Spec.preimage (eW ≫ (Z ↘ S₀))).hom
    let _ : Algebra ℂ R := rHom.toAlgebra
    have hrSpec : Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) = eW ≫ (Z ↘ S₀) :=
      Spec.map_preimage (eW ≫ (Z ↘ S₀))
    have : IsDomain (TensorProduct ℂ B R) := hDom R
    let V : P.Opens := pSnd ⁻¹ᵁ eW.opensRange
    let pbIso := pullbackSpecIso ℂ B R
    let gV : Spec (.of (TensorProduct ℂ B R)) ⟶ P :=
      pullback.lift
        (pbIso.inv ≫ pullback.fst _ _)
        (pbIso.inv ≫ pullback.snd _ _ ≫ eW)
        (by
          rw [Category.assoc, Category.assoc, Category.assoc, ← hrSpec]
          exact congrArg (pbIso.inv ≫ ·) pullback.condition)
    have hgV_fst : gV ≫ pFst = pbIso.inv ≫ pullback.fst _ _ := pullback.lift_fst _ _ _
    have hgV_snd : gV ≫ pSnd = pbIso.inv ≫ pullback.snd _ _ ≫ eW := pullback.lift_snd _ _ _
    have hgV_range : Set.range gV ⊆ Set.range V.ι := by
      rw [V.range_ι]
      rintro _ ⟨w, rfl⟩
      change (gV ≫ pSnd).base w ∈ eW.opensRange
      rw [hgV_snd]
      exact ⟨(pbIso.inv ≫ pullback.snd _ _).base w, rfl⟩
    let eV_inv : Spec (.of (TensorProduct ℂ B R)) ⟶ V.toScheme :=
      IsOpenImmersion.lift V.ι gV hgV_range
    have hqV_range : Set.range (V.ι ≫ pSnd) ⊆ Set.range eW := by
      rintro _ ⟨w, rfl⟩
      exact w.2
    let qV : V.toScheme ⟶ Spec (.of R) := IsOpenImmersion.lift eW (V.ι ≫ pSnd) hqV_range
    have hqV_fac : qV ≫ eW = V.ι ≫ pSnd := IsOpenImmersion.lift_fac _ _ _
    have hqV_cond : (V.ι ≫ pFst) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) =
        qV ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) := by
      rw [hrSpec, ← Category.assoc, hqV_fac, Category.assoc, Category.assoc]
      exact congrArg (V.ι ≫ ·) pullback.condition
    let eV_pb : V.toScheme ⟶
        pullback (Spec.map (CommRingCat.ofHom (algebraMap ℂ B)))
          (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) :=
      pullback.lift (V.ι ≫ pFst) qV hqV_cond
    let eV_hom : V.toScheme ⟶ Spec (.of (TensorProduct ℂ B R)) := eV_pb ≫ pbIso.hom
    have heV_hom_inv : eV_hom ≫ eV_inv = 𝟙 V.toScheme := by
      rw [← cancel_mono V.ι, Category.assoc, IsOpenImmersion.lift_fac, Category.id_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, hgV_fst]
        dsimp only [eV_hom]
        rw [Category.assoc, Iso.hom_inv_id_assoc]
        exact pullback.lift_fst _ _ _
      · rw [Category.assoc, hgV_snd]
        dsimp only [eV_hom]
        rw [Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_snd_assoc]
        exact hqV_fac
    have heV_inv_hom : eV_inv ≫ eV_hom = 𝟙 (Spec (.of (TensorProduct ℂ B R))) := by
      rw [← cancel_mono pbIso.inv, Category.id_comp]
      dsimp only [eV_hom]
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, IsOpenImmersion.lift_fac, hgV_fst]
      · rw [Category.assoc, pullback.lift_snd, ← cancel_mono eW, Category.assoc, hqV_fac,
          ← Category.assoc, IsOpenImmersion.lift_fac, hgV_snd, Category.assoc]
    have : IsIso eV_inv := ⟨eV_hom, heV_inv_hom, heV_hom_inv⟩
    have : IsIntegral (Spec (.of (TensorProduct ℂ B R))) :=
      (affine_isIntegral_iff (.of (TensorProduct ℂ B R))).mpr inferInstance
    exact IsIntegral.of_isIso eV_inv
  -- Step 2: `pSnd : P ⟶ Z` is surjective on points (via residue fields).
  have hsurj : Function.Surjective pSnd.base := by
    intro z
    let K : Type := Z.residueField z
    let kPt : Spec (.of K) ⟶ Z := Z.fromSpecResidueField z
    let rK : ℂ →+* K := (Spec.preimage (kPt ≫ (Z ↘ S₀))).hom
    let _ : Algebra ℂ K := rK.toAlgebra
    have hrK : Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) = kPt ≫ (Z ↘ S₀) :=
      Spec.map_preimage (kPt ≫ (Z ↘ S₀))
    have : IsDomain (TensorProduct ℂ B K) := hDom K
    let pbK := pullbackSpecIso ℂ B K
    let mK : Spec (.of (TensorProduct ℂ B K)) ⟶ P :=
      pullback.lift
        (pbK.inv ≫ pullback.fst _ _)
        (pbK.inv ≫ pullback.snd _ _ ≫ kPt)
        (by
          rw [Category.assoc, Category.assoc, Category.assoc, ← hrK]
          exact congrArg (pbK.inv ≫ ·) pullback.condition)
    have : Nonempty (Spec (.of (TensorProduct ℂ B K))) :=
      ((affine_isIntegral_iff (.of (TensorProduct ℂ B K))).mpr inferInstance).nonempty
    let q : Spec (.of (TensorProduct ℂ B K)) := Classical.arbitrary _
    refine ⟨mK.base q, ?_⟩
    change (mK ≫ pSnd).base q = z
    have hmsnd : mK ≫ pSnd = pbK.inv ≫ pullback.snd _ _ ≫ kPt := pullback.lift_snd _ _ _
    rw [hmsnd]
    exact Z.fromSpecResidueField_apply z ((pbK.inv ≫ pullback.snd _ _).base q)
  -- Step 3: For each `z : Z`, obtain an affine chart covering `z` whose pullback `V_z` is integral.
  have hcover : ∀ z : Z, ∃ (U : Z.Opens), z ∈ U ∧ IsIntegral (pSnd ⁻¹ᵁ U).toScheme := by
    intro z
    have hz : z ∈ (⨆ i, (Z.affineCover.f i).opensRange : Z.Opens) := by
      rw [Z.affineCover.iSup_opensRange]; trivial
    rw [TopologicalSpace.Opens.mem_iSup] at hz
    obtain ⟨i, hi⟩ := hz
    let W := Z.affineCover.X i
    let fW := Z.affineCover.f i
    let R : Type := Γ(W, ⊤)
    let eW : Spec (.of R) ⟶ Z := W.isoSpec.inv ≫ fW
    have : IsOpenImmersion eW := inferInstance
    obtain ⟨w, hw⟩ := hi
    have : Nonempty (Spec (.of R)) := ⟨W.isoSpec.hom.base w⟩
    have hrange : eW.opensRange = fW.opensRange := by
      ext x
      constructor
      · rintro ⟨s, rfl⟩; exact ⟨W.isoSpec.inv.base s, rfl⟩
      · rintro ⟨w', rfl⟩
        refine ⟨W.isoSpec.hom.base w', ?_⟩
        change (W.isoSpec.hom ≫ W.isoSpec.inv ≫ fW).base w' = fW.base w'
        rw [Iso.hom_inv_id_assoc]
    refine ⟨eW.opensRange, ?_, hchart R eW⟩
    rw [hrange]; exact ⟨w, hw⟩
  -- Step 4: `P` is reduced (every stalk sits inside an integral open subscheme).
  have : ∀ p : P, _root_.IsReduced (P.presheaf.stalk p) := fun p => by
    obtain ⟨U, hU, hInt⟩ := hcover (pSnd.base p)
    let V : P.Opens := pSnd ⁻¹ᵁ U
    have hpV : p ∈ V := hU
    have : IsReduced V.toScheme := inferInstance
    let pV : V.toScheme := ⟨p, hpV⟩
    have : _root_.IsReduced (V.toScheme.presheaf.stalk pV) := inferInstance
    exact isReduced_of_injective (V.ι.stalkMap pV).hom
      (asIso (V.ι.stalkMap pV)).commRingCatIsoToRingEquiv.injective
  have : IsReduced P := isReduced_of_isReduced_stalk P
  -- Step 5: `P` is irreducible.
  have : Nonempty P := by
    obtain ⟨z⟩ := (inferInstance : Nonempty Z)
    obtain ⟨p, _⟩ := hsurj z
    exact ⟨p⟩
  have : PreirreducibleSpace P := by
    refine ⟨fun A B_set hA hB ⟨a, _, ha⟩ ⟨b, _, hb⟩ => ?_⟩
    obtain ⟨U₁, hU₁, hInt₁⟩ := hcover (pSnd.base a)
    obtain ⟨U₂, hU₂, hInt₂⟩ := hcover (pSnd.base b)
    have hU₁₂ : ((U₁ : Set Z) ∩ (U₂ : Set Z)).Nonempty :=
      nonempty_preirreducible_inter U₁.isOpen U₂.isOpen ⟨pSnd.base a, hU₁⟩ ⟨pSnd.base b, hU₂⟩
    obtain ⟨z₃, hz₃₁, hz₃₂⟩ := hU₁₂
    obtain ⟨c, hc⟩ := hsurj z₃
    let V₁ : P.Opens := pSnd ⁻¹ᵁ U₁
    let V₂ : P.Opens := pSnd ⁻¹ᵁ U₂
    have hIrr₁ : IsPreirreducible (V₁ : Set P) := by
      have hsub : Set.range V₁.ι.base = (V₁ : Set P) := V₁.range_ι
      rw [← hsub, ← Set.image_univ]
      exact (PreirreducibleSpace.isPreirreducible_univ (X := V₁.toScheme)).image V₁.ι.base
        V₁.ι.continuous.continuousOn
    have hIrr₂ : IsPreirreducible (V₂ : Set P) := by
      have hsub : Set.range V₂.ι.base = (V₂ : Set P) := V₂.range_ι
      rw [← hsub, ← Set.image_univ]
      exact (PreirreducibleSpace.isPreirreducible_univ (X := V₂.toScheme)).image V₂.ι.base
        V₂.ι.continuous.continuousOn
    have hc₁ : c ∈ (V₁ : Set P) := by change pSnd.base c ∈ U₁; rw [hc]; exact hz₃₁
    have hc₂ : c ∈ (V₂ : Set P) := by change pSnd.base c ∈ U₂; rw [hc]; exact hz₃₂
    obtain ⟨d, hd₁, hdA, hd₂⟩ := hIrr₁ A (V₂ : Set P) hA V₂.isOpen ⟨a, hU₁, ha⟩ ⟨c, hc₁, hc₂⟩
    obtain ⟨e, _, heA, heB⟩ := hIrr₂ A B_set hA hB ⟨d, hd₂, hdA⟩ ⟨b, hU₂, hb⟩
    exact ⟨e, trivial, heA, heB⟩
  have : IrreducibleSpace P := ⟨inferInstance⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced P

lemma isIntegral_pullback_B1 (Z : Scheme.{0}) [Z.Over S₀] [IsIntegral Z] :
    IsIntegral (Gm ⊗ Z.asOver S₀).left :=
  isIntegral_pullback_of_tensor_domain B1 isDomain_tensor_B1 Z

lemma isIntegral_pullback_B2 (Z : Scheme.{0}) [Z.Over S₀] [IsIntegral Z] :
    IsIntegral (Gm2 ⊗ Z.asOver S₀).left :=
  isIntegral_pullback_of_tensor_domain B2 isDomain_tensor_B2 Z

def piXOver : X.asOver S₀ ⟶ P2.asOver S₀ :=
  Over.homMk piX piX_over

lemma piXOver_left : piXOver.left = piX := rfl

lemma lift_factor_U_X_eq {W : Scheme.{0}} {f g : W ⟶ X}
    (hf : Set.range f ⊆ (U_X : Set X)) (hg : Set.range g ⊆ (U_X : Set X))
    (hpi : f ≫ piX = g ≫ piX) : f = g := by
  have hf' : Set.range f ⊆ Set.range U_X.ι := by rw [U_X.range_ι]; exact hf
  have hg' : Set.range g ⊆ Set.range U_X.ι := by rw [U_X.range_ι]; exact hg
  let f' : W ⟶ U_X.toScheme := IsOpenImmersion.lift U_X.ι f hf'
  let g' : W ⟶ U_X.toScheme := IsOpenImmersion.lift U_X.ι g hg'
  have h1 : f' ≫ piIso.hom ≫ U_P.ι = g' ≫ piIso.hom ≫ U_P.ι := by
    rw [piIso_hom_comp, ← Category.assoc, IsOpenImmersion.lift_fac,
      ← Category.assoc, IsOpenImmersion.lift_fac, hpi]
  have h2 : f' = g' := by
    rw [← cancel_mono piIso.hom, ← cancel_mono U_P.ι, Category.assoc, Category.assoc]
    exact h1
  rw [← IsOpenImmersion.lift_fac U_X.ι f hf', ← IsOpenImmersion.lift_fac U_X.ι g hg']
  exact congrArg (· ≫ U_X.ι) h2

def mkPairX (G : Over S₀) {W : Scheme.{0}} (a : W ⟶ G.left) (b : W ⟶ X)
    (h : a ≫ G.hom = b ≫ (X ↘ S₀)) : W ⟶ (G ⊗ X.asOver S₀).left :=
  pullback.lift a b h

lemma mkPairX_fst (G : Over S₀) {W : Scheme.{0}} (a : W ⟶ G.left) (b : W ⟶ X)
    (h : a ≫ G.hom = b ≫ (X ↘ S₀)) :
    mkPairX G a b h ≫ (fst G (X.asOver S₀)).left = a :=
  pullback.lift_fst a b h

lemma mkPairX_snd (G : Over S₀) {W : Scheme.{0}} (a : W ⟶ G.left) (b : W ⟶ X)
    (h : a ≫ G.hom = b ≫ (X ↘ S₀)) :
    mkPairX G a b h ≫ (snd G (X.asOver S₀)).left = b :=
  pullback.lift_snd a b h

def mkPairP2 (G : Over S₀) {W : Scheme.{0}} (a : W ⟶ G.left) (b : W ⟶ P2)
    (h : a ≫ G.hom = b ≫ (P2 ↘ S₀)) : W ⟶ (G ⊗ P2.asOver S₀).left :=
  pullback.lift a b h

lemma mkPairP2_fst (G : Over S₀) {W : Scheme.{0}} (a : W ⟶ G.left) (b : W ⟶ P2)
    (h : a ≫ G.hom = b ≫ (P2 ↘ S₀)) :
    mkPairP2 G a b h ≫ (fst G (P2.asOver S₀)).left = a :=
  pullback.lift_fst a b h

lemma mkPairP2_snd (G : Over S₀) {W : Scheme.{0}} (a : W ⟶ G.left) (b : W ⟶ P2)
    (h : a ≫ G.hom = b ≫ (P2 ↘ S₀)) :
    mkPairP2 G a b h ≫ (snd G (P2.asOver S₀)).left = b :=
  pullback.lift_snd a b h

lemma mkPairX_comp_whiskerLeft_piX (G : Over S₀) {W : Scheme.{0}} (a : W ⟶ G.left) (b : W ⟶ X)
    (h : a ≫ G.hom = b ≫ (X ↘ S₀)) :
    mkPairX G a b h ≫ (G ◁ piXOver).left =
      mkPairP2 G a (b ≫ piX) (by rw [Category.assoc, piX_over]; exact h) := by
  apply pullback.hom_ext
  · have h1 : (mkPairX G a b h ≫ (G ◁ piXOver).left) ≫ (fst G (P2.asOver S₀)).left = a := by
      rw [Category.assoc, Over.fst_left, Over.whiskerLeft_left_fst]
      exact mkPairX_fst G a b h
    exact h1.trans (mkPairP2_fst G a (b ≫ piX) _).symm
  · have h1 : (mkPairX G a b h ≫ (G ◁ piXOver).left) ≫ (snd G (P2.asOver S₀)).left =
        (mkPairX G a b h ≫ (snd G (X.asOver S₀)).left) ≫ piXOver.left := by
      rw [Category.assoc, Over.snd_left, Over.whiskerLeft_left_snd, ← Category.assoc]
      rfl
    have h2 : (mkPairX G a b h ≫ (snd G (X.asOver S₀)).left) ≫ piXOver.left = b ≫ piX :=
      congrArg (· ≫ piX) (mkPairX_snd G a b h)
    exact (h1.trans h2).trans (mkPairP2_snd G a (b ≫ piX) _).symm

def birationalActionOfRegularP2 (G : Over S₀) [GrpObj G]
    [IsIntegral (G ⊗ X.asOver S₀).left]
    [IsIntegral (G ⊗ (G ⊗ X.asOver S₀)).left]
    (rP : RegularAction G P2)
    (shearP : (G ⊗ P2.asOver S₀).left ≅ (G ⊗ P2.asOver S₀).left)
    (hshear_fst : shearP.hom ≫ (fst G (P2.asOver S₀)).left = (fst G (P2.asOver S₀)).left)
    (hshear_snd : shearP.hom ≫ (snd G (P2.asOver S₀)).left = rP.act.left) :
    BirationalAction G X := by
  let pFstX : (G ⊗ X.asOver S₀).left ⟶ G.left := (fst G (X.asOver S₀)).left
  let pSndX : (G ⊗ X.asOver S₀).left ⟶ X := (snd G (X.asOver S₀)).left
  let actOnP : (G ⊗ X.asOver S₀).left ⟶ P2 := (G ◁ piXOver).left ≫ rP.act.left
  let dom : ((G ⊗ X.asOver S₀).left).Opens := (pSndX ⁻¹ᵁ U_X) ⊓ (actOnP ⁻¹ᵁ U_P)
  let j1 : X.asOver S₀ ⟶ G ⊗ X.asOver S₀ := (λ_ (X.asOver S₀)).inv ≫ (η[G] ▷ X.asOver S₀)
  have hj1_snd : j1.left ≫ pSndX = 𝟙 X := by
    have h : j1 ≫ snd G (X.asOver S₀) = 𝟙 (X.asOver S₀) := by dsimp only [j1]; simp
    exact congrArg Over.Hom.left h
  have hj1_actOnP : j1.left ≫ actOnP = piX := by
    have h1 : j1 ≫ (G ◁ piXOver) ≫ rP.act = piXOver := by
      dsimp only [j1]
      rw [Category.assoc, ← whisker_exchange_assoc, rP.one_act, leftUnitor_naturality,
        Iso.inv_hom_id_assoc]
    exact congrArg Over.Hom.left h1
  have hUX_ne : (U_X : Set X).Nonempty := by
    obtain ⟨x, hx⟩ := nonempty_basicOpen_t0
    exact ⟨x, Or.inl hx⟩
  have hj1_mem_dom : ∀ x ∈ U_X, j1.left.base x ∈ dom := by
    intro x hx
    refine ⟨?_, ?_⟩
    · change (j1.left ≫ pSndX).base x ∈ U_X
      rw [hj1_snd]; exact hx
    · change (j1.left ≫ actOnP).base x ∈ U_P
      rw [hj1_actOnP]
      have hx' : x ∈ piX ⁻¹ᵁ U_P := by rw [piX_preimage_U_P]; exact hx
      exact hx'
  have hdense_dom : Dense (dom : Set (G ⊗ X.asOver S₀).left) := by
    obtain ⟨x₀, hx₀⟩ := hUX_ne
    exact dense_of_nonempty_open dom ⟨j1.left.base x₀, hj1_mem_dom x₀ hx₀⟩
  have hdom_range_UP : Set.range (dom.ι ≫ actOnP) ⊆ Set.range U_P.ι := by
    rw [U_P.range_ι]
    rintro _ ⟨w, rfl⟩
    exact w.2.2
  let actHom : dom.toScheme ⟶ X :=
    IsOpenImmersion.lift U_P.ι (dom.ι ≫ actOnP) hdom_range_UP ≫ piIso.inv ≫ U_X.ι
  have hactHom_piX : actHom ≫ piX = dom.ι ≫ actOnP := by
    dsimp only [actHom]
    rw [Category.assoc, Category.assoc, piIso_inv_comp_piX, IsOpenImmersion.lift_fac]
  have hactHom_range_UX : Set.range actHom ⊆ (U_X : Set X) := by
    rw [← U_X.range_ι]
    rintro _ ⟨w, rfl⟩
    exact ⟨(IsOpenImmersion.lift U_P.ι (dom.ι ≫ actOnP) hdom_range_UP ≫ piIso.inv).base w, rfl⟩
  have hact_over : actHom ≫ (X ↘ S₀) = dom.ι ≫ (G ⊗ X.asOver S₀).hom := by
    rw [← piX_over, ← Category.assoc, hactHom_piX, Category.assoc]
    have hactOnP_over : actOnP ≫ (P2 ↘ S₀) = (G ⊗ X.asOver S₀).hom :=
      Over.w ((G ◁ piXOver) ≫ rP.act)
    exact congrArg (dom.ι ≫ ·) hactOnP_over
  -- Identity lift on `U_X`
  have hidLift_range : Set.range (U_X.ι ≫ j1.left) ⊆ Set.range dom.ι := by
    rw [dom.range_ι]
    rintro _ ⟨w, rfl⟩
    exact hj1_mem_dom w.1 w.2
  let idLift : U_X.toScheme ⟶ dom.toScheme :=
    IsOpenImmersion.lift dom.ι (U_X.ι ≫ j1.left) hidLift_range
  have hone_act : idLift ≫ actHom = U_X.ι := by
    apply lift_factor_U_X_eq
    · rintro _ ⟨w, rfl⟩; exact hactHom_range_UX ⟨idLift.base w, rfl⟩
    · rw [U_X.range_ι]
    · have h1 : (U_X.ι ≫ j1.left) ≫ actOnP = U_X.ι ≫ piX :=
        (Category.assoc _ _ _).trans (congrArg (U_X.ι ≫ ·) hj1_actOnP)
      rw [Category.assoc, hactHom_piX, ← Category.assoc, IsOpenImmersion.lift_fac]
      exact h1
  -- Associativity domain and lifts
  let lhsMap : (G ⊗ (G ⊗ X.asOver S₀)).left ⟶ (G ⊗ X.asOver S₀).left :=
    ((α_ G G (X.asOver S₀)).inv ≫ (μ[G] ▷ X.asOver S₀)).left
  let midMap : (G ⊗ (G ⊗ X.asOver S₀)).left ⟶ (G ⊗ X.asOver S₀).left :=
    (snd G (G ⊗ X.asOver S₀)).left
  let assocDom : ((G ⊗ (G ⊗ X.asOver S₀)).left).Opens :=
    (lhsMap ⁻¹ᵁ dom) ⊓ (midMap ⁻¹ᵁ dom)
  have hdense_assocDom : Dense (assocDom : Set (G ⊗ (G ⊗ X.asOver S₀)).left) := by
    obtain ⟨x₀, hx₀⟩ := hUX_ne
    let j2 : G ⊗ X.asOver S₀ ⟶ G ⊗ (G ⊗ X.asOver S₀) :=
      (λ_ (G ⊗ X.asOver S₀)).inv ≫ (η[G] ▷ (G ⊗ X.asOver S₀))
    let j3 : X.asOver S₀ ⟶ G ⊗ (G ⊗ X.asOver S₀) := j1 ≫ j2
    have hj3_mid : j3.left ≫ midMap = j1.left := by
      have h2 : j2 ≫ snd G (G ⊗ X.asOver S₀) = 𝟙 (G ⊗ X.asOver S₀) := by
        apply Over.OverMorphism.ext
        dsimp only [j2]
        rw [Over.comp_left, Over.comp_left, Category.assoc, Over.snd_left,
          Over.whiskerRight_left_snd]
        exact Over.leftUnitor_inv_left_snd (G ⊗ X.asOver S₀)
      have h : j3 ≫ snd G (G ⊗ X.asOver S₀) = j1 := by
        dsimp only [j3]; rw [Category.assoc, h2, Category.comp_id]
      exact congrArg Over.Hom.left h
    have hj3_lhs : j3.left ≫ lhsMap = j1.left := by
      have h1 : j3 ≫ (α_ G G (X.asOver S₀)).inv ≫ (μ[G] ▷ X.asOver S₀) = j1 := by
        apply CartesianMonoidalCategory.hom_ext
        · have hpair : j3 ≫ (α_ G G (X.asOver S₀)).inv ≫ fst (G ⊗ G) (X.asOver S₀) =
              toUnit (X.asOver S₀) ≫ η[G] ≫ (λ_ G).inv ≫ (η[G] ▷ G) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [j3, j2, j1]
          rw [Category.assoc j3, Category.assoc ((α_ G G (X.asOver S₀)).inv), whiskerRight_fst,
            ← Category.assoc ((α_ G G (X.asOver S₀)).inv), ← Category.assoc j3, hpair,
            Category.assoc, Category.assoc, Category.assoc, MonObj.one_mul G, Iso.inv_hom_id,
            Category.comp_id]
          simp [j1]
        · simp [j3, j2, j1]
      exact congrArg Over.Hom.left h1
    refine dense_of_nonempty_open assocDom ⟨j3.left.base x₀, ?_, ?_⟩
    · change (j3.left ≫ lhsMap).base x₀ ∈ dom
      rw [hj3_lhs]; exact hj1_mem_dom x₀ hx₀
    · change (j3.left ≫ midMap).base x₀ ∈ dom
      rw [hj3_mid]; exact hj1_mem_dom x₀ hx₀
  have hLhs_range : Set.range (assocDom.ι ≫ lhsMap) ⊆ Set.range dom.ι := by
    rw [dom.range_ι]; rintro _ ⟨w, rfl⟩; exact w.2.1
  have hMid_range : Set.range (assocDom.ι ≫ midMap) ⊆ Set.range dom.ι := by
    rw [dom.range_ι]; rintro _ ⟨w, rfl⟩; exact w.2.2
  let assocLiftLhs : assocDom.toScheme ⟶ dom.toScheme :=
    IsOpenImmersion.lift dom.ι (assocDom.ι ≫ lhsMap) hLhs_range
  let assocLiftMid : assocDom.toScheme ⟶ dom.toScheme :=
    IsOpenImmersion.lift dom.ι (assocDom.ι ≫ midMap) hMid_range
  have hrhs_cond : (assocDom.ι ≫ (fst G (G ⊗ X.asOver S₀)).left) ≫ G.hom =
      (assocLiftMid ≫ actHom) ≫ (X ↘ S₀) := by
    rw [Category.assoc assocLiftMid, hact_over, ← Category.assoc, IsOpenImmersion.lift_fac,
      Category.assoc, Category.assoc]
    exact congrArg (assocDom.ι ≫ ·) pullback.condition
  let rhsPair : assocDom.toScheme ⟶ (G ⊗ X.asOver S₀).left :=
    mkPairX G (assocDom.ι ≫ (fst G (G ⊗ X.asOver S₀)).left) (assocLiftMid ≫ actHom) hrhs_cond
  have hrhs_actOnP : rhsPair ≫ actOnP = assocLiftLhs ≫ dom.ι ≫ actOnP := by
    have h1 : rhsPair ≫ (G ◁ piXOver).left =
        assocDom.ι ≫ (G ◁ ((G ◁ piXOver) ≫ rP.act)).left := by
      rw [mkPairX_comp_whiskerLeft_piX]
      apply pullback.hom_ext
      · have hL : mkPairP2 G (assocDom.ι ≫ (fst G (G ⊗ X.asOver S₀)).left)
            ((assocLiftMid ≫ actHom) ≫ piX)
            (by rw [Category.assoc (assocLiftMid ≫ actHom), piX_over]; exact hrhs_cond) ≫
            (fst G (P2.asOver S₀)).left =
            assocDom.ι ≫ (fst G (G ⊗ X.asOver S₀)).left := mkPairP2_fst G _ _ _
        have hR : (assocDom.ι ≫ (G ◁ ((G ◁ piXOver) ≫ rP.act)).left) ≫
            (fst G (P2.asOver S₀)).left = assocDom.ι ≫ (fst G (G ⊗ X.asOver S₀)).left := by
          rw [Category.assoc, Over.fst_left, Over.whiskerLeft_left_fst]; rfl
        exact hL.trans hR.symm
      · have hL : mkPairP2 G (assocDom.ι ≫ (fst G (G ⊗ X.asOver S₀)).left)
            ((assocLiftMid ≫ actHom) ≫ piX)
            (by rw [Category.assoc (assocLiftMid ≫ actHom), piX_over]; exact hrhs_cond) ≫
            (snd G (P2.asOver S₀)).left =
            (assocLiftMid ≫ actHom) ≫ piX := mkPairP2_snd G _ _ _
        have hL2 : (assocLiftMid ≫ actHom) ≫ piX = assocDom.ι ≫ midMap ≫ actOnP := by
          rw [Category.assoc, hactHom_piX, ← Category.assoc, IsOpenImmersion.lift_fac,
            Category.assoc]
        have hR : (assocDom.ι ≫ (G ◁ ((G ◁ piXOver) ≫ rP.act)).left) ≫
            (snd G (P2.asOver S₀)).left = assocDom.ι ≫ midMap ≫ actOnP := by
          rw [Category.assoc, Over.snd_left, Over.whiskerLeft_left_snd]; rfl
        exact (hL.trans hL2).trans hR.symm
    have hstep1 : rhsPair ≫ actOnP = (rhsPair ≫ (G ◁ piXOver).left) ≫ rP.act.left :=
      (Category.assoc _ _ _).symm
    have hstep2 : assocLiftLhs ≫ dom.ι ≫ actOnP =
        assocDom.ι ≫ (lhsMap ≫ (G ◁ piXOver).left) ≫ rP.act.left := by
      rw [← Category.assoc assocLiftLhs, IsOpenImmersion.lift_fac, Category.assoc]
      exact congrArg (assocDom.ι ≫ ·) (Category.assoc _ _ _).symm
    have hmul : (G ◁ ((G ◁ piXOver) ≫ rP.act)) ≫ rP.act =
        (α_ G G (X.asOver S₀)).inv ≫ (μ[G] ▷ X.asOver S₀) ≫ (G ◁ piXOver) ≫ rP.act := by
      rw [← whisker_exchange_assoc, rP.mul_act, ← Category.assoc, ← Category.assoc,
        ← associator_inv_naturality_right, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
        whiskerLeft_comp_assoc]
    have hmulL : (G ◁ ((G ◁ piXOver) ≫ rP.act)).left ≫ rP.act.left =
        (lhsMap ≫ (G ◁ piXOver).left) ≫ rP.act.left := by
      simpa [lhsMap, Category.assoc] using congrArg Over.Hom.left hmul
    rw [hstep1, h1, Category.assoc, hmulL, ← hstep2]
  have hRhs_range : Set.range rhsPair ⊆ Set.range dom.ι := by
    rw [dom.range_ι]
    rintro _ ⟨w, rfl⟩
    refine ⟨?_, ?_⟩
    · change (rhsPair ≫ pSndX).base w ∈ U_X
      have h : rhsPair ≫ pSndX = assocLiftMid ≫ actHom := mkPairX_snd G _ _ _
      rw [h]
      exact hactHom_range_UX ⟨assocLiftMid.base w, rfl⟩
    · change (rhsPair ≫ actOnP).base w ∈ U_P
      rw [hrhs_actOnP]
      exact (assocLiftLhs.base w).2.2
  let assocLiftRhs : assocDom.toScheme ⟶ dom.toScheme :=
    IsOpenImmersion.lift dom.ι rhsPair hRhs_range
  have hmul_act : assocLiftLhs ≫ actHom = assocLiftRhs ≫ actHom := by
    apply lift_factor_U_X_eq
    · rintro _ ⟨w, rfl⟩; exact hactHom_range_UX ⟨assocLiftLhs.base w, rfl⟩
    · rintro _ ⟨w, rfl⟩; exact hactHom_range_UX ⟨assocLiftRhs.base w, rfl⟩
    · rw [Category.assoc, hactHom_piX, Category.assoc, hactHom_piX,
        ← Category.assoc assocLiftRhs, IsOpenImmersion.lift_fac, hrhs_actOnP]
  -- Shear partial isomorphism
  have hshearInv_fst : shearP.inv ≫ (fst G (P2.asOver S₀)).left = (fst G (P2.asOver S₀)).left := by
    rw [← cancel_epi shearP.hom, Iso.hom_inv_id_assoc, hshear_fst]
  let invActOnP : (G ⊗ X.asOver S₀).left ⟶ P2 :=
    (G ◁ piXOver).left ≫ shearP.inv ≫ (snd G (P2.asOver S₀)).left
  let tgt : ((G ⊗ X.asOver S₀).left).Opens := (pSndX ⁻¹ᵁ U_X) ⊓ (invActOnP ⁻¹ᵁ U_P)
  have hdense_tgt : Dense (tgt : Set (G ⊗ X.asOver S₀).left) := by
    obtain ⟨x₀, hx₀⟩ := hUX_ne
    have hj1_fix : (j1.left ≫ (G ◁ piXOver).left) ≫ shearP.hom =
        j1.left ≫ (G ◁ piXOver).left := by
      apply pullback.hom_ext
      · rw [Category.assoc, show shearP.hom ≫ pullback.fst _ _ = pullback.fst _ _ from hshear_fst]
      · have hL : ((j1.left ≫ (G ◁ piXOver).left) ≫ shearP.hom) ≫
            (snd G (P2.asOver S₀)).left = piX := by
          rw [Category.assoc, hshear_snd, Category.assoc]
          exact hj1_actOnP
        have hR : (j1.left ≫ (G ◁ piXOver).left) ≫ (snd G (P2.asOver S₀)).left = piX := by
          rw [Category.assoc, Over.snd_left, Over.whiskerLeft_left_snd, ← Category.assoc]
          exact (congrArg (· ≫ piX) hj1_snd).trans (Category.id_comp piX)
        exact hL.trans hR.symm
    have hj1_inv : (j1.left ≫ (G ◁ piXOver).left) ≫ shearP.inv =
        j1.left ≫ (G ◁ piXOver).left := by
      rw [← cancel_mono shearP.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, hj1_fix]
    refine dense_of_nonempty_open tgt ⟨j1.left.base x₀, ?_, ?_⟩
    · change (j1.left ≫ pSndX).base x₀ ∈ U_X
      rw [hj1_snd]; exact hx₀
    · change (j1.left ≫ invActOnP).base x₀ ∈ U_P
      have heq : j1.left ≫ invActOnP = piX := by
        have h1 : j1.left ≫ invActOnP =
            ((j1.left ≫ (G ◁ piXOver).left) ≫ shearP.inv) ≫ (snd G (P2.asOver S₀)).left := by
          dsimp only [invActOnP]; simp only [Category.assoc]; rfl
        rw [h1, hj1_inv, Category.assoc, Over.snd_left, Over.whiskerLeft_left_snd,
          ← Category.assoc]
        exact (congrArg (· ≫ piX) hj1_snd).trans (Category.id_comp piX)
      rw [heq]
      have hx' : x₀ ∈ piX ⁻¹ᵁ U_P := by rw [piX_preimage_U_P]; exact hx₀
      exact hx'
  have hsH_cond : (dom.ι ≫ pFstX) ≫ G.hom = actHom ≫ (X ↘ S₀) := by
    rw [hact_over]
    rfl
  let sH : dom.toScheme ⟶ (G ⊗ X.asOver S₀).left := mkPairX G (dom.ι ≫ pFstX) actHom hsH_cond
  have hsH_pi : sH ≫ (G ◁ piXOver).left = dom.ι ≫ (G ◁ piXOver).left ≫ shearP.hom := by
    rw [mkPairX_comp_whiskerLeft_piX]
    apply pullback.hom_ext
    · have hL : mkPairP2 G (dom.ι ≫ pFstX) (actHom ≫ piX)
          (by rw [Category.assoc actHom, piX_over]; exact hsH_cond) ≫
          (fst G (P2.asOver S₀)).left = dom.ι ≫ pFstX :=
        mkPairP2_fst G _ _ _
      have hR : (dom.ι ≫ (G ◁ piXOver).left ≫ shearP.hom) ≫ (fst G (P2.asOver S₀)).left =
          dom.ι ≫ pFstX := by
        rw [Category.assoc, Category.assoc, hshear_fst, Over.fst_left, Over.whiskerLeft_left_fst]
        rfl
      exact hL.trans hR.symm
    · have hL : mkPairP2 G (dom.ι ≫ pFstX) (actHom ≫ piX)
          (by rw [Category.assoc actHom, piX_over]; exact hsH_cond) ≫
          (snd G (P2.asOver S₀)).left = dom.ι ≫ actOnP :=
        (mkPairP2_snd G _ _ _).trans hactHom_piX
      have hR : (dom.ι ≫ (G ◁ piXOver).left ≫ shearP.hom) ≫ (snd G (P2.asOver S₀)).left =
          dom.ι ≫ actOnP :=
        (Category.assoc dom.ι ((G ◁ piXOver).left ≫ shearP.hom)
          (snd G (P2.asOver S₀)).left).trans
          (congrArg (dom.ι ≫ ·)
            ((Category.assoc (G ◁ piXOver).left shearP.hom (snd G (P2.asOver S₀)).left).trans
              (congrArg ((G ◁ piXOver).left ≫ ·) hshear_snd)))
      exact hL.trans hR.symm
  have hsH_invAct : sH ≫ invActOnP = dom.ι ≫ pSndX ≫ piX := by
    have h1 : sH ≫ invActOnP =
        (sH ≫ (G ◁ piXOver).left) ≫ shearP.inv ≫ (snd G (P2.asOver S₀)).left :=
      (Category.assoc _ _ _).symm
    rw [h1, hsH_pi, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      Over.snd_left, Over.whiskerLeft_left_snd]
    rfl
  have hsH_range : Set.range sH ⊆ Set.range tgt.ι := by
    rw [tgt.range_ι]
    rintro _ ⟨w, rfl⟩
    refine ⟨?_, ?_⟩
    · change (sH ≫ pSndX).base w ∈ U_X
      have h : sH ≫ pSndX = actHom := mkPairX_snd G _ _ _
      rw [h]
      exact hactHom_range_UX ⟨w, rfl⟩
    · change (sH ≫ invActOnP).base w ∈ U_P
      rw [hsH_invAct]
      have hw : (dom.ι ≫ pSndX).base w ∈ U_X := w.2.1
      rw [← piX_preimage_U_P] at hw
      exact hw
  let shearHom : dom.toScheme ⟶ tgt.toScheme := IsOpenImmersion.lift tgt.ι sH hsH_range
  have htgt_range_UP : Set.range (tgt.ι ≫ invActOnP) ⊆ Set.range U_P.ι := by
    rw [U_P.range_ι]; rintro _ ⟨w, rfl⟩; exact w.2.2
  let invActHom : tgt.toScheme ⟶ X :=
    IsOpenImmersion.lift U_P.ι (tgt.ι ≫ invActOnP) htgt_range_UP ≫ piIso.inv ≫ U_X.ι
  have hinvActHom_piX : invActHom ≫ piX = tgt.ι ≫ invActOnP := by
    dsimp only [invActHom]
    rw [Category.assoc, Category.assoc, piIso_inv_comp_piX, IsOpenImmersion.lift_fac]
  have hinvActHom_range_UX : Set.range invActHom ⊆ (U_X : Set X) := by
    rw [← U_X.range_ι]
    rintro _ ⟨w, rfl⟩
    exact ⟨(IsOpenImmersion.lift U_P.ι (tgt.ι ≫ invActOnP) htgt_range_UP ≫ piIso.inv).base w, rfl⟩
  have hsI_cond : (tgt.ι ≫ pFstX) ≫ G.hom = invActHom ≫ (X ↘ S₀) := by
    rw [← piX_over, ← Category.assoc, hinvActHom_piX]
    have h1 : invActOnP ≫ (P2 ↘ S₀) = pFstX ≫ G.hom := by
      let pSndP : (G ⊗ P2.asOver S₀).left ⟶ P2 := (snd G (P2.asOver S₀)).left
      have hcond : pSndP ≫ (P2 ↘ S₀) = (fst G (P2.asOver S₀)).left ≫ G.hom :=
        pullback.condition.symm
      have ha : invActOnP ≫ (P2 ↘ S₀) =
          (G ◁ piXOver).left ≫ shearP.inv ≫ pSndP ≫ (P2 ↘ S₀) :=
        (Category.assoc (G ◁ piXOver).left (shearP.inv ≫ pSndP) (P2 ↘ S₀)).trans
          (congrArg ((G ◁ piXOver).left ≫ ·) (Category.assoc shearP.inv pSndP (P2 ↘ S₀)))
      rw [ha, hcond, ← Category.assoc shearP.inv, hshearInv_fst, Over.fst_left,
        Over.whiskerLeft_left_fst_assoc]
      rfl
    rw [Category.assoc, Category.assoc, h1]
  let sI : tgt.toScheme ⟶ (G ⊗ X.asOver S₀).left := mkPairX G (tgt.ι ≫ pFstX) invActHom hsI_cond
  have hsI_pi : sI ≫ (G ◁ piXOver).left = tgt.ι ≫ (G ◁ piXOver).left ≫ shearP.inv := by
    rw [mkPairX_comp_whiskerLeft_piX]
    apply pullback.hom_ext
    · have hL : mkPairP2 G (tgt.ι ≫ pFstX) (invActHom ≫ piX)
          (by rw [Category.assoc invActHom, piX_over]; exact hsI_cond) ≫
          (fst G (P2.asOver S₀)).left = tgt.ι ≫ pFstX :=
        mkPairP2_fst G _ _ _
      have hR : (tgt.ι ≫ (G ◁ piXOver).left ≫ shearP.inv) ≫ (fst G (P2.asOver S₀)).left =
          tgt.ι ≫ pFstX := by
        rw [Category.assoc, Category.assoc, hshearInv_fst, Over.fst_left, Over.whiskerLeft_left_fst]
        rfl
      exact hL.trans hR.symm
    · have hL : mkPairP2 G (tgt.ι ≫ pFstX) (invActHom ≫ piX)
          (by rw [Category.assoc invActHom, piX_over]; exact hsI_cond) ≫
          (snd G (P2.asOver S₀)).left = tgt.ι ≫ invActOnP :=
        (mkPairP2_snd G _ _ _).trans hinvActHom_piX
      have hR : (tgt.ι ≫ (G ◁ piXOver).left ≫ shearP.inv) ≫ (snd G (P2.asOver S₀)).left =
          tgt.ι ≫ invActOnP :=
        (Category.assoc tgt.ι ((G ◁ piXOver).left ≫ shearP.inv)
          (snd G (P2.asOver S₀)).left).trans
          (congrArg (tgt.ι ≫ ·)
            (Category.assoc (G ◁ piXOver).left shearP.inv (snd G (P2.asOver S₀)).left))
      exact hL.trans hR.symm
  have hsI_actOnP : sI ≫ actOnP = tgt.ι ≫ pSndX ≫ piX := by
    have h1 : sI ≫ actOnP = (sI ≫ (G ◁ piXOver).left) ≫ rP.act.left :=
      (Category.assoc _ _ _).symm
    rw [h1, hsI_pi, Category.assoc, Category.assoc, ← hshear_snd,
      Iso.inv_hom_id_assoc, Over.snd_left, Over.whiskerLeft_left_snd]
    rfl
  have hsI_range : Set.range sI ⊆ Set.range dom.ι := by
    rw [dom.range_ι]
    rintro _ ⟨w, rfl⟩
    refine ⟨?_, ?_⟩
    · change (sI ≫ pSndX).base w ∈ U_X
      have h : sI ≫ pSndX = invActHom := mkPairX_snd G _ _ _
      rw [h]
      exact hinvActHom_range_UX ⟨w, rfl⟩
    · change (sI ≫ actOnP).base w ∈ U_P
      rw [hsI_actOnP]
      have hw : (tgt.ι ≫ pSndX).base w ∈ U_X := w.2.1
      rw [← piX_preimage_U_P] at hw
      exact hw
  let shearInv : tgt.toScheme ⟶ dom.toScheme := IsOpenImmersion.lift dom.ι sI hsI_range
  have hshear_hom_inv : shearHom ≫ shearInv = 𝟙 dom.toScheme := by
    rw [← cancel_mono dom.ι, Category.assoc, IsOpenImmersion.lift_fac, Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, show sI ≫ pullback.fst _ _ = tgt.ι ≫ pFstX from mkPairX_fst G _ _ _,
        ← Category.assoc, IsOpenImmersion.lift_fac]
      exact mkPairX_fst G _ _ _
    · rw [Category.assoc, show sI ≫ pullback.snd _ _ = invActHom from mkPairX_snd G _ _ _]
      apply lift_factor_U_X_eq
      · rintro _ ⟨w, rfl⟩; exact hinvActHom_range_UX ⟨shearHom.base w, rfl⟩
      · rintro _ ⟨w, rfl⟩; exact w.2.1
      · have hL : (shearHom ≫ invActHom) ≫ piX = (shearHom ≫ tgt.ι) ≫ invActOnP := by
          rw [Category.assoc, hinvActHom_piX, ← Category.assoc]
        have hM : (shearHom ≫ tgt.ι) ≫ invActOnP = dom.ι ≫ pSndX ≫ piX := by
          rw [IsOpenImmersion.lift_fac, hsH_invAct]
        exact (hL.trans hM).trans (show dom.ι ≫ pSndX ≫ piX =
          (dom.ι ≫ pullback.snd G.hom (X.asOver S₀).hom) ≫ piX from (Category.assoc _ _ _).symm)
  have hshear_inv_hom : shearInv ≫ shearHom = 𝟙 tgt.toScheme := by
    rw [← cancel_mono tgt.ι, Category.assoc, IsOpenImmersion.lift_fac, Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, show sH ≫ pullback.fst _ _ = dom.ι ≫ pFstX from mkPairX_fst G _ _ _,
        ← Category.assoc, IsOpenImmersion.lift_fac]
      exact mkPairX_fst G _ _ _
    · rw [Category.assoc, show sH ≫ pullback.snd _ _ = actHom from mkPairX_snd G _ _ _]
      apply lift_factor_U_X_eq
      · rintro _ ⟨w, rfl⟩; exact hactHom_range_UX ⟨shearInv.base w, rfl⟩
      · rintro _ ⟨w, rfl⟩; exact w.2.1
      · have hL : (shearInv ≫ actHom) ≫ piX = (shearInv ≫ dom.ι) ≫ actOnP := by
          rw [Category.assoc, hactHom_piX, ← Category.assoc]
        have hM : (shearInv ≫ dom.ι) ≫ actOnP = tgt.ι ≫ pSndX ≫ piX := by
          rw [IsOpenImmersion.lift_fac, hsI_actOnP]
        exact (hL.trans hM).trans (show tgt.ι ≫ pSndX ≫ piX =
          (tgt.ι ≫ pullback.snd G.hom (X.asOver S₀).hom) ≫ piX from (Category.assoc _ _ _).symm)
  exact
    { act := ⟨dom, hdense_dom, actHom⟩
      act_over := hact_over
      idDom := U_X
      dense_idDom := dense_U_X
      idLift := idLift
      idLift_spec := IsOpenImmersion.lift_fac _ _ _
      one_act := hone_act
      assocDom := assocDom
      dense_assocDom := hdense_assocDom
      assocLiftLhs := assocLiftLhs
      assocLiftLhs_spec := IsOpenImmersion.lift_fac _ _ _
      assocLiftMid := assocLiftMid
      assocLiftMid_spec := IsOpenImmersion.lift_fac _ _ _
      assocLiftRhs := assocLiftRhs
      assocLiftRhs_fst := by
        rw [← Category.assoc, IsOpenImmersion.lift_fac]; exact mkPairX_fst G _ _ _
      assocLiftRhs_snd := by
        rw [← Category.assoc, IsOpenImmersion.lift_fac]; exact mkPairX_snd G _ _ _
      mul_act := hmul_act
      shear :=
        ⟨dom, hdense_dom, tgt, hdense_tgt, ⟨shearHom, shearInv, hshear_hom_inv, hshear_inv_hom⟩⟩
      shear_source := rfl
      shear_fst := by
        dsimp only; rw [← Category.assoc, IsOpenImmersion.lift_fac]; exact mkPairX_fst G _ _ _
      shear_snd := by
        dsimp only
        rw [Scheme.isoOfEq_rfl, Iso.refl_hom, Category.id_comp,
          ← Category.assoc, IsOpenImmersion.lift_fac]
        exact mkPairX_snd G _ _ _ }

lemma birationalActionOfRegularP2_act_comp_piX (G : Over S₀) [GrpObj G]
    [IsIntegral (G ⊗ X.asOver S₀).left]
    [IsIntegral (G ⊗ (G ⊗ X.asOver S₀)).left]
    (rP : RegularAction G P2)
    (shearP : (G ⊗ P2.asOver S₀).left ≅ (G ⊗ P2.asOver S₀).left)
    (hshear_fst : shearP.hom ≫ (fst G (P2.asOver S₀)).left = (fst G (P2.asOver S₀)).left)
    (hshear_snd : shearP.hom ≫ (snd G (P2.asOver S₀)).left = rP.act.left) :
    let bX := birationalActionOfRegularP2 G rP shearP hshear_fst hshear_snd
    bX.act.hom ≫ piX = bX.act.domain.ι ≫ (G ◁ piXOver).left ≫ rP.act.left := by
  intro bX
  dsimp only [bX, birationalActionOfRegularP2]
  rw [Category.assoc, Category.assoc, piIso_inv_comp_piX, IsOpenImmersion.lift_fac]
  rfl

instance instIsIntegral_Gm2_X : IsIntegral (Gm2 ⊗ X.asOver S₀).left :=
  isIntegral_pullback_B2 X

instance instIsIntegral_Gm2_Gm2_X : IsIntegral (Gm2 ⊗ (Gm2 ⊗ X.asOver S₀)).left := by
  let Z : Scheme.{0} := (Gm2 ⊗ X.asOver S₀).left
  let _ : Z.Over S₀ := ⟨(Gm2 ⊗ X.asOver S₀).hom⟩
  exact isIntegral_pullback_B2 Z

instance instIsIntegral_Gm_X : IsIntegral (Gm ⊗ X.asOver S₀).left :=
  isIntegral_pullback_B1 X

instance instIsIntegral_Gm_Gm_X : IsIntegral (Gm ⊗ (Gm ⊗ X.asOver S₀)).left := by
  let Z : Scheme.{0} := (Gm ⊗ X.asOver S₀).left
  let _ : Z.Over S₀ := ⟨(Gm ⊗ X.asOver S₀).hom⟩
  exact isIntegral_pullback_B1 Z

def bX2 : BirationalAction Gm2 X :=
  birationalActionOfRegularP2 Gm2 rP2 shearP2 shearP2_hom_fst shearP2_hom_snd

def bX1 : BirationalAction Gm X :=
  birationalActionOfRegularP2 Gm rP2_1 shearP2_1 shearP2_1_hom_fst shearP2_1_hom_snd

/-! ## Section 7: Global equivariance, curve lifts, and refutations -/

lemma global_equivariance (G : Over S₀) [GrpObj G]
    [IsIntegral (G ⊗ X.asOver S₀).left]
    [IsIntegral (G ⊗ (G ⊗ X.asOver S₀)).left]
    (rP : RegularAction G P2)
    (shearP : (G ⊗ P2.asOver S₀).left ≅ (G ⊗ P2.asOver S₀).left)
    (hshear_fst : shearP.hom ≫ (fst G (P2.asOver S₀)).left = (fst G (P2.asOver S₀)).left)
    (hshear_snd : shearP.hom ≫ (snd G (P2.asOver S₀)).left = rP.act.left)
    {Y : Scheme.{0}} [Y.Over S₀] [IsReduced (G ⊗ Y.asOver S₀).left]
    (rY : RegularAction G Y)
    (φ : EquivariantBirationalMorphism G rY
      (birationalActionOfRegularP2 G rP shearP hshear_fst hshear_snd)) :
    rY.act.left ≫ φ.hom.left ≫ piXOver.left =
      (G ◁ (φ.hom ≫ piXOver)).left ≫ rP.act.left := by
  have : IsDominant φ.equivDom.ι := AlgebraicGeometry.Opens.isDominant_ι φ.dense_equivDom
  have : IsSeparated (P2.asOver S₀).hom := instIsProper_P2.toIsSeparated
  apply ext_of_isDominant_of_isSeparated (P2.asOver S₀).hom _ φ.equivDom.ι
  · let bX := birationalActionOfRegularP2 G rP shearP hshear_fst hshear_snd
    have hstep1 : φ.equivDom.ι ≫ rY.act.left ≫ φ.hom.left ≫ piXOver.left =
        (φ.equivDom.ι ≫ rY.act.left ≫ φ.hom.left) ≫ piXOver.left := by
      simp only [Category.assoc]
    have hstep2 : (φ.equivDom.ι ≫ rY.act.left ≫ φ.hom.left) ≫ piXOver.left =
        (φ.equivLift ≫ bX.act.hom) ≫ piXOver.left :=
      congrArg (· ≫ piXOver.left) φ.equivariant
    have hstep3 : (φ.equivLift ≫ bX.act.hom) ≫ piXOver.left =
        (φ.equivLift ≫ bX.act.domain.ι) ≫ (G ◁ piXOver).left ≫ rP.act.left :=
      (Category.assoc _ _ _).trans ((congrArg (φ.equivLift ≫ ·)
        (birationalActionOfRegularP2_act_comp_piX G rP shearP hshear_fst hshear_snd)).trans
        (Category.assoc _ _ _).symm)
    have hstep4 : (φ.equivLift ≫ bX.act.domain.ι) ≫ (G ◁ piXOver).left ≫ rP.act.left =
        φ.equivDom.ι ≫ (G ◁ (φ.hom ≫ piXOver)).left ≫ rP.act.left := by
      rw [φ.equivLift_spec, Category.assoc, ← Category.assoc ((G ◁ φ.hom).left),
        ← Over.comp_left, ← whiskerLeft_comp]
    exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))
  · have hL : (rY.act.left ≫ φ.hom.left ≫ piXOver.left) ≫ (P2.asOver S₀).hom =
        (G ⊗ Y.asOver S₀).hom :=
      Over.w (rY.act ≫ φ.hom ≫ piXOver)
    have hR : ((G ◁ (φ.hom ≫ piXOver)).left ≫ rP.act.left) ≫ (P2.asOver S₀).hom =
        (G ⊗ Y.asOver S₀).hom :=
      Over.w ((G ◁ (φ.hom ≫ piXOver)) ≫ rP.act)
    exact hL.trans hR.symm

def affRingP2 (R : Type) [CommRing R] [Algebra ℂ R] (u v : R) :
    HomogeneousLocalization.Away (PGr ℂ) (MvPolynomial.X 2) →+* R :=
  (MvPolynomial.eval₂Hom (algebraMap ℂ R) ![u, v]).comp (awayToMvPoly ℂ 2)

lemma affRingP2_mk (R : Type) [CommRing R] [Algebra ℂ R] (u v : R) (n : ℕ) (p : P3 ℂ)
    (hp : p ∈ PGr ℂ (n • 1)) :
    affRingP2 R u v (HomogeneousLocalization.Away.mk (PGr ℂ) (xk_mem ℂ 2) n p hp) =
      MvPolynomial.eval₂Hom (algebraMap ℂ R) ![u, v, 1] p := by
  rw [affRingP2, RingHom.comp_apply, awayToMvPoly_mk]
  have hcomp : (MvPolynomial.eval₂Hom (algebraMap ℂ R) ![u, v]).comp
      (MvPolynomial.eval₂Hom MvPolynomial.C (dehomogVec ℂ 2)) =
      MvPolynomial.eval₂Hom (algebraMap ℂ R) ![u, v, 1] := by
    apply MvPolynomial.ringHom_ext'
    · refine RingHom.ext fun c => ?_; simp
    · intro j
      match j with
      | 0 => simp [dehomogVec]
      | 1 => simp [dehomogVec]
      | 2 => simp [dehomogVec]
  exact RingHom.congr_fun hcomp p

def affPtP2 (R : Type) [CommRing R] [Algebra ℂ R] (u v : R) : Spec (.of R) ⟶ P2 :=
  Spec.map (CommRingCat.ofHom (affRingP2 R u v)) ≫
    Proj.awayι (PGr ℂ) (MvPolynomial.X 2) (xk_mem ℂ 2) one_pos

lemma affPtP2_over (R : Type) [CommRing R] [Algebra ℂ R] (u v : R) :
    affPtP2 R u v ≫ (P2 ↘ S₀) = Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) := by
  dsimp only [affPtP2]
  rw [Category.assoc, awayι_P2_over 2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine RingHom.ext fun c => ?_
  have h0 : MvPolynomial.C c ∈ PGr ℂ (0 • 1) := by
    rw [zero_smul]; exact MvPolynomial.isHomogeneous_C (Fin 3) c
  have hmk : algebraMap ℂ (HomogeneousLocalization.Away (PGr ℂ) (MvPolynomial.X 2)) c =
      HomogeneousLocalization.Away.mk (PGr ℂ) (xk_mem ℂ 2) 0 (MvPolynomial.C c) h0 := by
    apply HomogeneousLocalization.val_injective
    change (HomogeneousLocalization.mk _).val = _
    rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.Away.val_mk]; rfl
  rw [RingHom.comp_apply, hmk, affRingP2_mk, MvPolynomial.eval₂Hom_C]

lemma affPtP2_comp_map {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (g : R →ₐ[ℂ] S) (u v : R) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ affPtP2 R u v = affPtP2 S (g u) (g v) := by
  dsimp only [affPtP2]
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1; congr 2
  refine RingHom.ext fun z => ?_
  obtain ⟨n, p, hp, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (PGr ℂ) (xk_mem ℂ 2) z
  rw [RingHom.comp_apply, affRingP2_mk, affRingP2_mk]
  have hcomp : g.toRingHom.comp (MvPolynomial.eval₂Hom (algebraMap ℂ R) ![u, v, 1]) =
      MvPolynomial.eval₂Hom (algebraMap ℂ S) ![g u, g v, 1] := by
    apply MvPolynomial.ringHom_ext'
    · refine RingHom.ext fun c => ?_
      simp
    · intro j
      match j with
      | 0 => simp
      | 1 => simp
      | 2 => simp
  exact RingHom.congr_fun hcomp p

lemma affPtP2_zero_zero : affPtP2 ℂ 0 0 = p0Pt := by
  dsimp only [affPtP2, p0Pt]
  have hring : affRingP2 ℂ 0 0 = p0Ring := by
    refine RingHom.ext fun z => ?_
    obtain ⟨n, p, hp, rfl⟩ :=
      HomogeneousLocalization.Away.mk_surjective (PGr ℂ) (piChartTarget_mem 3) z
    exact (affRingP2_mk ℂ 0 0 n p hp).trans (p0Ring_mk n p hp).symm
  rw [hring]
  rfl

lemma mem_basicOpen_X0_affPtP2 (R : Type) [CommRing R] [Algebra ℂ R] (u v : R)
    (p : PrimeSpectrum R) :
    (affPtP2 R u v).base p ∈ Proj.basicOpen (PGr ℂ) (MvPolynomial.X 0) ↔ u ∉ p.asIdeal := by
  change (Spec.map (CommRingCat.ofHom (affRingP2 R u v))).base p ∈
    Proj.awayι (PGr ℂ) (MvPolynomial.X 2) (xk_mem ℂ 2) one_pos ⁻¹ᵁ
      Proj.basicOpen (PGr ℂ) (MvPolynomial.X 0) ↔ _
  rw [Proj.awayι_preimage_basicOpen (𝒜 := PGr ℂ) (f_deg := xk_mem ℂ 2) (hm := one_pos)
    (g_deg := xk_mem ℂ 0) (hm' := one_pos)]
  change affRingP2 R u v (HomogeneousLocalization.Away.isLocalizationElem (xk_mem ℂ 2)
    (xk_mem ℂ 0)) ∉ p.asIdeal ↔ u ∉ p.asIdeal
  rw [HomogeneousLocalization.Away.isLocalizationElem, affRingP2_mk]
  simp

lemma mem_basicOpen_X1_affPtP2 (R : Type) [CommRing R] [Algebra ℂ R] (u v : R)
    (p : PrimeSpectrum R) :
    (affPtP2 R u v).base p ∈ Proj.basicOpen (PGr ℂ) (MvPolynomial.X 1) ↔ v ∉ p.asIdeal := by
  change (Spec.map (CommRingCat.ofHom (affRingP2 R u v))).base p ∈
    Proj.awayι (PGr ℂ) (MvPolynomial.X 2) (xk_mem ℂ 2) one_pos ⁻¹ᵁ
      Proj.basicOpen (PGr ℂ) (MvPolynomial.X 1) ↔ _
  rw [Proj.awayι_preimage_basicOpen (𝒜 := PGr ℂ) (f_deg := xk_mem ℂ 2) (hm := one_pos)
    (g_deg := xk_mem ℂ 1) (hm' := one_pos)]
  change affRingP2 R u v (HomogeneousLocalization.Away.isLocalizationElem (xk_mem ℂ 2)
    (xk_mem ℂ 1)) ∉ p.asIdeal ↔ v ∉ p.asIdeal
  rw [HomogeneousLocalization.Away.isLocalizationElem, affRingP2_mk]
  simp

def affRingP2R (R : Type) [CommRing R] (u v : R) :
    HomogeneousLocalization.Away (PGr R) (MvPolynomial.X 2) →+* R :=
  (MvPolynomial.eval₂Hom (RingHom.id R) ![u, v]).comp (awayToMvPoly R 2)

lemma affRingP2R_mk (R : Type) [CommRing R] (u v : R) (n : ℕ) (p : P3 R)
    (hp : p ∈ PGr R (n • 1)) :
    affRingP2R R u v (HomogeneousLocalization.Away.mk (PGr R) (xk_mem R 2) n p hp) =
      MvPolynomial.eval₂Hom (RingHom.id R) ![u, v, 1] p := by
  rw [affRingP2R, RingHom.comp_apply, awayToMvPoly_mk]
  have hcomp : (MvPolynomial.eval₂Hom (RingHom.id R) ![u, v]).comp
      (MvPolynomial.eval₂Hom MvPolynomial.C (dehomogVec R 2)) =
      MvPolynomial.eval₂Hom (RingHom.id R) ![u, v, 1] := by
    apply MvPolynomial.ringHom_ext'
    · refine RingHom.ext fun r => ?_; simp
    · intro j
      match j with
      | 0 => simp [dehomogVec]
      | 1 => simp [dehomogVec]
      | 2 => simp [dehomogVec]
  exact RingHom.congr_fun hcomp p

lemma actP2_on_affine_point (R : Type) [CommRing R] [Algebra ℂ R]
    (g : B2 →ₐ[ℂ] R) (a b : ℂ) :
    mkPairP2 Gm2
      (Spec.map (CommRingCat.ofHom g.toRingHom))
      (affPtP2 R (algebraMap ℂ R a) (algebraMap ℂ R b))
      (by
        change Spec.map (CommRingCat.ofHom g.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ B2)) =
          affPtP2 R (algebraMap ℂ R a) (algebraMap ℂ R b) ≫ (P2 ↘ S₀)
        rw [affPtP2_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2
        refine RingHom.ext fun c => ?_
        exact g.commutes c) ≫ rP2.act.left =
    affPtP2 R
      (g s2 * algebraMap ℂ R (a + 1) - 1)
      (g t2B * algebraMap ℂ R (b + 1) - 1) := by
  have hcond : Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Gm2.hom =
      affPtP2 R (algebraMap ℂ R a) (algebraMap ℂ R b) ≫ (P2 ↘ S₀) := by
    change Spec.map (CommRingCat.ofHom g.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ B2)) =
      affPtP2 R (algebraMap ℂ R a) (algebraMap ℂ R b) ≫ (P2 ↘ S₀)
    rw [affPtP2_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    refine RingHom.ext fun c => ?_
    exact g.commutes c
  let qR : Spec (.of R) ⟶ Proj (PGr R) :=
    Spec.map (CommRingCat.ofHom (affRingP2R R (algebraMap ℂ R a) (algebraMap ℂ R b))) ≫
      Proj.awayι (PGr R) (MvPolynomial.X 2) (xk_mem R 2) one_pos
  have hqR_lift : qR ≫ (projBaseChange R).hom ≫
      (((Spec.map (CommRingCat.ofHom g.toRingHom)).asOver S₀) ▷ P2.asOver S₀).left =
      mkPairP2 Gm2
        (Spec.map (CommRingCat.ofHom g.toRingHom))
        (affPtP2 R (algebraMap ℂ R a) (algebraMap ℂ R b))
        hcond := by
    apply pullback.hom_ext
    · have hR : mkPairP2 Gm2 (Spec.map (CommRingCat.ofHom g.toRingHom))
          (affPtP2 R (algebraMap ℂ R a) (algebraMap ℂ R b)) hcond ≫
          pullback.fst Gm2.hom (P2.asOver S₀).hom = Spec.map (CommRingCat.ofHom g.toRingHom) :=
        mkPairP2_fst Gm2 _ _ hcond
      have hL : (qR ≫ (projBaseChange R).hom ≫
          (((Spec.map (CommRingCat.ofHom g.toRingHom)).asOver S₀) ▷ P2.asOver S₀).left) ≫
          pullback.fst Gm2.hom (P2.asOver S₀).hom = Spec.map (CommRingCat.ofHom g.toRingHom) := by
        rw [Category.assoc qR, Category.assoc (projBaseChange R).hom, Over.whiskerRight_left_fst]
        have hfst : (projBaseChange R).hom ≫ pullback.fst _ _ = projToSpec R :=
          projBaseChange_hom_fst R
        have hq_spec : qR ≫ projToSpec R = 𝟙 (Spec (.of R)) := by
          dsimp only [qR, projToSpec]
          rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp,
            ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
          rw [← Spec.map_id (.of R)]
          congr 2
          refine RingHom.ext fun r => ?_
          have h0 : MvPolynomial.C r ∈ PGr R (0 • 1) := by
            rw [zero_smul]; exact MvPolynomial.isHomogeneous_C (Fin 3) r
          have hmk : HomogeneousLocalization.fromZeroRingHom (PGr R)
              (Submonoid.powers (MvPolynomial.X 2)) ((isoP0 R).toRingHom r) =
              HomogeneousLocalization.Away.mk (PGr R) (xk_mem R 2) 0 (MvPolynomial.C r) h0 := by
            apply HomogeneousLocalization.val_injective
            change (HomogeneousLocalization.mk _).val = _
            rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.Away.val_mk]; rfl
          simp only [RingHom.comp_apply, RingHom.id_apply]
          rw [hmk, affRingP2R_mk, MvPolynomial.eval₂Hom_C, RingHom.id_apply]
        have h1 : qR ≫ (projBaseChange R).hom ≫
            pullback.fst ((Spec (.of R)).asOver S₀).hom (P2.asOver S₀).hom ≫
              Spec.map (CommRingCat.ofHom g.toRingHom) =
            (qR ≫ projToSpec R) ≫ Spec.map (CommRingCat.ofHom g.toRingHom) :=
          (congrArg (qR ≫ ·)
            ((Category.assoc (projBaseChange R).hom
              (pullback.fst ((Spec (.of R)).asOver S₀).hom (P2.asOver S₀).hom)
              (Spec.map (CommRingCat.ofHom g.toRingHom) :
                ((Spec (.of R)).asOver S₀).left ⟶ Gm2.left)).symm.trans
              (congrArg (· ≫ Spec.map (CommRingCat.ofHom g.toRingHom)) hfst))).trans
            (Category.assoc qR (projToSpec R) _).symm
        exact h1.trans (by rw [hq_spec, Category.id_comp])
      exact hL.trans hR.symm
    · have hR : mkPairP2 Gm2 (Spec.map (CommRingCat.ofHom g.toRingHom))
          (affPtP2 R (algebraMap ℂ R a) (algebraMap ℂ R b)) hcond ≫
          pullback.snd Gm2.hom (P2.asOver S₀).hom =
          affPtP2 R (algebraMap ℂ R a) (algebraMap ℂ R b) :=
        mkPairP2_snd Gm2 _ _ hcond
      have hL : (qR ≫ (projBaseChange R).hom ≫
          (((Spec.map (CommRingCat.ofHom g.toRingHom)).asOver S₀) ▷ P2.asOver S₀).left) ≫
          pullback.snd Gm2.hom (P2.asOver S₀).hom =
          affPtP2 R (algebraMap ℂ R a) (algebraMap ℂ R b) := by
        rw [Category.assoc qR, Category.assoc (projBaseChange R).hom, Over.whiskerRight_left_snd]
        have hsnd : (projBaseChange R).hom ≫ pullback.snd _ _ =
            Proj.map (mapPGr (algebraMap ℂ R)) (irrelevant_PGr_le_map (algebraMap ℂ R)) :=
          projBaseChange_hom_snd R
        have h1 : qR ≫ (projBaseChange R).hom ≫
            pullback.snd ((Spec (.of R)).asOver S₀).hom (P2.asOver S₀).hom =
            qR ≫ Proj.map (mapPGr (algebraMap ℂ R)) (irrelevant_PGr_le_map (algebraMap ℂ R)) :=
          congrArg (qR ≫ ·) hsnd
        refine h1.trans ?_
        dsimp only [qR, affPtP2]
        rw [Category.assoc, awayι_comp_map_mapPGr, ← Category.assoc, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp]
        congr 1; congr 2
        refine RingHom.ext fun z => ?_
        obtain ⟨n, p, hp, rfl⟩ :=
          HomogeneousLocalization.Away.mk_surjective (PGr ℂ) (xk_mem ℂ 2) z
        rw [RingHom.comp_apply, affRingP2_mk, awayMapPGr, RingHom.comp_apply,
          HomogeneousLocalization.Away.map_mk, awayCastPGr_mk _ (xk_mem R 2), affRingP2R_mk]
        have hcomp : (MvPolynomial.eval₂Hom (RingHom.id R)
            ![algebraMap ℂ R a, algebraMap ℂ R b, 1]).comp (MvPolynomial.map (algebraMap ℂ R)) =
            MvPolynomial.eval₂Hom (algebraMap ℂ R) ![algebraMap ℂ R a, algebraMap ℂ R b, 1] := by
          apply MvPolynomial.ringHom_ext'
          · refine RingHom.ext fun c => ?_; simp
          · intro j; simp
        exact RingHom.congr_fun hcomp p
      exact hL.trans hR.symm
  rw [← hqR_lift, Category.assoc qR, ← projBaseChange_naturality g]
  change qR ≫ (Proj.map (mapPGr g.toRingHom) (irrelevant_PGr_le_map g.toRingHom) ≫
    (projBaseChange B2).hom) ≫ ((projBaseChange B2).inv ≫
      Proj.map actGraded irrelevant_le_map_actGraded) = _
  rw [Category.assoc (Proj.map (mapPGr g.toRingHom) (irrelevant_PGr_le_map g.toRingHom)),
    Iso.hom_inv_id_assoc, ← Proj.map_comp]
  let gAct : PGr ℂ →+*ᵍ PGr R := (mapPGr g.toRingHom).comp actGraded
  have hgAct_X2 : gAct (MvPolynomial.X 2) = MvPolynomial.X 2 := by
    simp [gAct, mapPGr_apply, actGraded, linearPGrHom_X, actVecB2]
  dsimp only [qR, affPtP2]
  rw [Category.assoc, awayι_comp_map_cast gAct _ (xk_mem ℂ 2) (xk_mem R 2) hgAct_X2,
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1; congr 2
  refine RingHom.ext fun z => ?_
  obtain ⟨n, p, hp, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (PGr ℂ) (xk_mem ℂ 2) z
  rw [RingHom.comp_apply, RingHom.comp_apply, HomogeneousLocalization.Away.map_mk,
    awayCastPGr_mk _ (xk_mem R 2), affRingP2R_mk, affRingP2_mk]
  have hcomp : (MvPolynomial.eval₂Hom (RingHom.id R)
      ![algebraMap ℂ R a, algebraMap ℂ R b, 1]).comp gAct.toRingHom =
      MvPolynomial.eval₂Hom (algebraMap ℂ R)
        ![g s2 * algebraMap ℂ R (a + 1) - 1, g t2B * algebraMap ℂ R (b + 1) - 1, 1] := by
    apply MvPolynomial.ringHom_ext'
    · refine RingHom.ext fun c => ?_
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      change MvPolynomial.eval₂Hom (RingHom.id R) ![algebraMap ℂ R a, algebraMap ℂ R b, 1]
          (MvPolynomial.map g.toRingHom (actGraded (MvPolynomial.C c))) = algebraMap ℂ R c
      rw [actGraded, linearPGrHom_C, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C,
        RingHom.id_apply]
      exact g.commutes c
    · intro j
      match j with
      | 0 =>
        simp [gAct, mapPGr_apply, actGraded, linearPGrHom_X, actVecB2]
      | 1 =>
        simp [gAct, mapPGr_apply, actGraded, linearPGrHom_X, actVecB2]
      | 2 =>
        simp [gAct, mapPGr_apply, actGraded, linearPGrHom_X, actVecB2]
  exact RingHom.congr_fun hcomp p

-- Explicit curve lifts `til1, til2 : Gm.left ⟶ X`
def til1Ring : HomogeneousLocalization.Away 𝒮 (tGen 3) →+* B1 :=
  (IsLocalization.lift (M := Submonoid.powers (tGen 3))
    (g := (MvPolynomial.aeval ![LaurentPolynomial.T 1 - 1, 1, 1, (0 : B1)]).toRingHom.comp
      SSub.val.toRingHom)
    (fun ⟨y, k, hk⟩ => by
      change tGen 3 ^ k = y at hk
      subst hk
      change IsUnit (MvPolynomial.aeval ![LaurentPolynomial.T 1 - 1, 1, 1, (0 : B1)] (tGen 3 ^ k).1)
      rw [Subalgebra.coe_pow]
      simp [tGen, t3, T3, z4, u4])).comp
    (awayValRingHom (tGen 3))

def til2Ring : HomogeneousLocalization.Away 𝒮 (tGen 4) →+* B1 :=
  (IsLocalization.lift (M := Submonoid.powers (tGen 4))
    (g := (MvPolynomial.aeval ![LaurentPolynomial.T 1 - 1, 1, 0, (1 : B1)]).toRingHom.comp
      SSub.val.toRingHom)
    (fun ⟨y, k, hk⟩ => by
      change tGen 4 ^ k = y at hk
      subst hk
      change IsUnit (MvPolynomial.aeval ![LaurentPolynomial.T 1 - 1, 1, 0, (1 : B1)] (tGen 4 ^ k).1)
      rw [Subalgebra.coe_pow]
      simp [tGen, t4, T4, z4, v4])).comp
    (awayValRingHom (tGen 4))

def til1 : Spec (.of B1) ⟶ X :=
  Spec.map (CommRingCat.ofHom til1Ring) ≫ Proj.awayι 𝒮 (tGen 3) (tGen_mem 3) one_pos

def til2 : Spec (.of B1) ⟶ X :=
  Spec.map (CommRingCat.ofHom til2Ring) ≫ Proj.awayι 𝒮 (tGen 4) (tGen_mem 4) one_pos

lemma til1Ring_mk (n : ℕ) (s : SSub) (hs : s ∈ 𝒮 (n • 1)) :
    til1Ring (HomogeneousLocalization.Away.mk 𝒮 (tGen_mem 3) n s hs) =
      MvPolynomial.aeval ![LaurentPolynomial.T 1 - 1, 1, 1, (0 : B1)] s.1 := by
  simp only [til1Ring, awayValRingHom, RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, HomogeneousLocalization.Away.val_mk]
  rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  simp [tGen, t3, T3, z4, u4]

lemma til2Ring_mk (n : ℕ) (s : SSub) (hs : s ∈ 𝒮 (n • 1)) :
    til2Ring (HomogeneousLocalization.Away.mk 𝒮 (tGen_mem 4) n s hs) =
      MvPolynomial.aeval ![LaurentPolynomial.T 1 - 1, 1, 0, (1 : B1)] s.1 := by
  simp only [til2Ring, awayValRingHom, RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, HomogeneousLocalization.Away.val_mk]
  rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  simp [tGen, t4, T4, z4, v4]

lemma til1_comp_piX : til1 ≫ piX = affPtP2 B1 (LaurentPolynomial.T 1 - 1) 0 := by
  dsimp only [til1, affPtP2]
  rw [Category.assoc, covX_comp_piX 3]
  dsimp only [piChartHom]
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hring : til1Ring.comp (piChartRing 3) = affRingP2 B1 (LaurentPolynomial.T 1 - 1) 0 := by
    refine RingHom.ext fun z => ?_
    obtain ⟨n, p, hp, rfl⟩ :=
      HomogeneousLocalization.Away.mk_surjective (PGr ℂ) (piChartTarget_mem 3) z
    rw [RingHom.comp_apply]
    have hval : piChartRing 3 (HomogeneousLocalization.Away.mk (PGr ℂ) (piChartTarget_mem 3) n p
      hp) =
        HomogeneousLocalization.Away.mk 𝒮 (tGen_mem 3) n (phiU p) (phiU.map_mem hp) := by
      apply awayElem_eq (i := 3)
      simp only [piChartRing, RingHom.comp_apply]
      rw [awayToFracA4_awayCast (piChartPhi_target 3)
        (by rw [piChartPhi_target 3]; exact tGen_ne_zero 3) (tGen_ne_zero 3)]
      exact (awayToFracA4_map_phiU_mk (piChartTarget_mem 3)
        (by rw [show phiU (piChartTarget 3) =
          tGen 3 from piChartPhi_target 3]; exact tGen_ne_zero 3)
        n p hp).trans (by
        rw [awayToFracA4_awayMk (tGen 3) (tGen_ne_zero 3) (tGen_mem 3) n (phiU p) (phiU.map_mem hp)]
        have hp' : p ∈ PGr ℂ n := by simpa [smul_eq_mul] using hp
        have h1 : (phiU p).1 = u4 ^ n * MvPolynomial.aeval ![a4 * u4, a4 * v4, z4] p :=
          phiURing_val_hom hp'
        have h2 : (tGen 3 ^ n).1 = u4 ^ n * z4 ^ n := by
          rw [Subalgebra.coe_pow]; simp [tGen, t3, T3]; ring
        rw [h1, h2, map_mul, map_mul, map_pow, map_pow]
        symm
        simpa [piChartTarget] using mul_div_mul_left _ _ (pow_ne_zero n (algMapA4_ne_zero
          u4_ne_zero)))
    rw [hval, til1Ring_mk]
    have haff : affRingP2 B1 (LaurentPolynomial.T 1 - 1) 0
        (HomogeneousLocalization.Away.mk (PGr ℂ) (piChartTarget_mem 3) n p hp) =
        MvPolynomial.eval₂Hom (algebraMap ℂ B1) ![LaurentPolynomial.T 1 - 1, 0, 1] p :=
      affRingP2_mk B1 (LaurentPolynomial.T 1 - 1) 0 n p hp
    refine Eq.trans ?_ haff.symm
    have hp' : p ∈ PGr ℂ n := by simpa [smul_eq_mul] using hp
    rw [show (phiU p).1 = (phiURing p).1 from rfl, phiURing_val_hom hp', map_mul, map_pow]
    have hu : MvPolynomial.aeval ![LaurentPolynomial.T 1 - 1, 1, 1, (0 : B1)] u4 = 1 := by
      simp [u4]
    rw [hu, one_pow, _root_.one_mul]
    have hcomp : (MvPolynomial.aeval ![LaurentPolynomial.T 1 - 1, 1, 1, (0 : B1)]).comp
        (MvPolynomial.aeval ![a4 * u4, a4 * v4, z4]) =
        MvPolynomial.aeval ![LaurentPolynomial.T 1 - 1, 0, (1 : B1)] := by
      apply MvPolynomial.algHom_ext; intro j
      match j with
      | 0 => simp [a4, z4, u4, v4]
      | 1 => simp [a4, z4, u4, v4]
      | 2 => simp [a4, z4, u4, v4]
    exact AlgHom.congr_fun hcomp p
  rw [hring]
  rfl

lemma til2_comp_piX : til2 ≫ piX = affPtP2 B1 0 (LaurentPolynomial.T 1 - 1) := by
  dsimp only [til2, affPtP2]
  rw [Category.assoc, covX_comp_piX 4]
  dsimp only [piChartHom]
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hring : til2Ring.comp (piChartRing 4) = affRingP2 B1 0 (LaurentPolynomial.T 1 - 1) := by
    refine RingHom.ext fun z => ?_
    obtain ⟨n, p, hp, rfl⟩ :=
      HomogeneousLocalization.Away.mk_surjective (PGr ℂ) (piChartTarget_mem 4) z
    rw [RingHom.comp_apply]
    have hval : piChartRing 4 (HomogeneousLocalization.Away.mk (PGr ℂ) (piChartTarget_mem 4) n p
      hp) =
        HomogeneousLocalization.Away.mk 𝒮 (tGen_mem 4) n (phiV p) (phiV.map_mem hp) := by
      apply awayElem_eq (i := 4)
      simp only [piChartRing, RingHom.comp_apply]
      rw [awayToFracA4_awayCast (piChartPhi_target 4)
        (by rw [piChartPhi_target 4]; exact tGen_ne_zero 4) (tGen_ne_zero 4)]
      exact (awayToFracA4_map_phiV_mk (piChartTarget_mem 4)
        (by rw [show phiV (piChartTarget 4) =
          tGen 4 from piChartPhi_target 4]; exact tGen_ne_zero 4)
        n p hp).trans (by
        rw [awayToFracA4_awayMk (tGen 4) (tGen_ne_zero 4) (tGen_mem 4) n (phiV p) (phiV.map_mem hp)]
        have hp' : p ∈ PGr ℂ n := by simpa [smul_eq_mul] using hp
        have h1 : (phiV p).1 = v4 ^ n * MvPolynomial.aeval ![a4 * u4, a4 * v4, z4] p :=
          phiVRing_val_hom hp'
        have h2 : (tGen 4 ^ n).1 = v4 ^ n * z4 ^ n := by
          rw [Subalgebra.coe_pow]; simp [tGen, t4, T4]; ring
        rw [h1, h2, map_mul, map_mul, map_pow, map_pow]
        symm
        simpa [piChartTarget] using mul_div_mul_left _ _ (pow_ne_zero n (algMapA4_ne_zero
          v4_ne_zero)))
    rw [hval, til2Ring_mk]
    have haff : affRingP2 B1 0 (LaurentPolynomial.T 1 - 1)
        (HomogeneousLocalization.Away.mk (PGr ℂ) (piChartTarget_mem 4) n p hp) =
        MvPolynomial.eval₂Hom (algebraMap ℂ B1) ![0, LaurentPolynomial.T 1 - 1, 1] p :=
      affRingP2_mk B1 0 (LaurentPolynomial.T 1 - 1) n p hp
    refine Eq.trans ?_ haff.symm
    have hp' : p ∈ PGr ℂ n := by simpa [smul_eq_mul] using hp
    rw [show (phiV p).1 = (phiVRing p).1 from rfl, phiVRing_val_hom hp', map_mul, map_pow]
    have hv : MvPolynomial.aeval ![LaurentPolynomial.T 1 - 1, 1, 0, (1 : B1)] v4 = 1 := by
      simp [v4]
    rw [hv, one_pow, _root_.one_mul]
    have hcomp : (MvPolynomial.aeval ![LaurentPolynomial.T 1 - 1, 1, 0, (1 : B1)]).comp
        (MvPolynomial.aeval ![a4 * u4, a4 * v4, z4]) =
        MvPolynomial.aeval ![0, LaurentPolynomial.T 1 - 1, (1 : B1)] := by
      apply MvPolynomial.algHom_ext; intro j
      match j with
      | 0 => simp [a4, z4, u4, v4]
      | 1 => simp [a4, z4, u4, v4]
      | 2 => simp [a4, z4, u4, v4]
    exact AlgHom.congr_fun hcomp p
  rw [hring]
  rfl

lemma til1_over : til1 ≫ (X ↘ S₀) = Spec.map (CommRingCat.ofHom (algebraMap ℂ B1)) := by
  rw [← piX_over, ← Category.assoc, til1_comp_piX, affPtP2_over]

lemma til2_over : til2 ≫ (X ↘ S₀) = Spec.map (CommRingCat.ofHom (algebraMap ℂ B1)) := by
  rw [← piX_over, ← Category.assoc, til2_comp_piX, affPtP2_over]

lemma counit_T (k : ℤ) : Bialgebra.counitAlgHom ℂ B1 (LaurentPolynomial.T k) = 1 := by
  change Bialgebra.counitAlgHom ℂ B1 (AddMonoidAlgebra.single k (1 : ℂ)) = 1
  simp [Bialgebra.counitAlgHom_apply]

lemma one_comp_til1 : η[Gm].left ≫ til1 = e1Pt := by
  dsimp only [til1, e1Pt]
  change Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom ℂ B1).toRingHom) ≫
    (Spec.map (CommRingCat.ofHom til1Ring) ≫ Proj.awayι 𝒮 (tGen 3) (tGen_mem 3) one_pos) = _
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1; congr 2
  refine RingHom.ext fun z => ?_
  obtain ⟨n, s, hs, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective 𝒮 (tGen_mem 3) z
  rw [RingHom.comp_apply, til1Ring_mk, e1Ring_mk]
  have hcomp : (Bialgebra.counitAlgHom ℂ B1).comp
      (MvPolynomial.aeval ![LaurentPolynomial.T 1 - 1, 1, 1, (0 : B1)]) =
      MvPolynomial.aeval ![0, 1, 1, (0 : ℂ)] := by
    apply MvPolynomial.algHom_ext; intro j
    match j with
    | 0 =>
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Matrix.cons_val_zero, map_sub, map_one,
        counit_T, sub_self]
    | 1 => simp
    | 2 => simp
    | 3 => simp
  exact AlgHom.congr_fun hcomp s.1

lemma one_comp_til2 : η[Gm].left ≫ til2 = e2Pt := by
  dsimp only [til2, e2Pt]
  change Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom ℂ B1).toRingHom) ≫
    (Spec.map (CommRingCat.ofHom til2Ring) ≫ Proj.awayι 𝒮 (tGen 4) (tGen_mem 4) one_pos) = _
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1; congr 2
  refine RingHom.ext fun z => ?_
  obtain ⟨n, s, hs, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective 𝒮 (tGen_mem 4) z
  rw [RingHom.comp_apply, til2Ring_mk, e2Ring_mk]
  have hcomp : (Bialgebra.counitAlgHom ℂ B1).comp
      (MvPolynomial.aeval ![LaurentPolynomial.T 1 - 1, 1, 0, (1 : B1)]) =
      MvPolynomial.aeval ![0, 1, 0, (1 : ℂ)] := by
    apply MvPolynomial.algHom_ext; intro j
    match j with
    | 0 =>
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Matrix.cons_val_zero, map_sub, map_one,
        counit_T, sub_self]
    | 1 => simp
    | 2 => simp
    | 3 => simp
  exact AlgHom.congr_fun hcomp s.1

lemma eq_of_comp_piX_eq_of_dense_in_U_P {W : Scheme.{0}} [IsReduced W]
    {f₁ f₂ : W ⟶ X} (hf_over : f₁ ≫ (X ↘ S₀) = f₂ ≫ (X ↘ S₀))
    (hf_pi : f₁ ≫ piX = f₂ ≫ piX)
    (O : W.Opens) (hO_dense : Dense (O : Set W))
    (hO_range : Set.range (O.ι ≫ f₁ ≫ piX) ⊆ (U_P : Set P2)) :
    f₁ = f₂ := by
  have : IsDominant O.ι := AlgebraicGeometry.Opens.isDominant_ι hO_dense
  apply ext_of_isDominant_of_isSeparated (X ↘ S₀) hf_over O.ι
  apply lift_factor_U_X_eq
  · rintro _ ⟨w, rfl⟩
    have hp : (O.ι ≫ f₁ ≫ piX).base w ∈ U_P := hO_range ⟨w, rfl⟩
    have hx : (O.ι ≫ f₁).base w ∈ piX ⁻¹ᵁ U_P := hp
    rw [piX_preimage_U_P] at hx
    exact hx
  · rintro _ ⟨w, rfl⟩
    have hp : (O.ι ≫ f₁ ≫ piX).base w ∈ U_P := hO_range ⟨w, rfl⟩
    rw [hf_pi] at hp
    have hx : (O.ι ≫ f₂).base w ∈ piX ⁻¹ᵁ U_P := hp
    rw [piX_preimage_U_P] at hx
    exact hx
  · rw [Category.assoc, Category.assoc, hf_pi]

lemma T1_sub_one_ne_zero : (LaurentPolynomial.T 1 - 1 : B1) ≠ 0 := by
  intro h
  have hc : (LaurentPolynomial.T 1 - LaurentPolynomial.T 0 : B1).coeff 1 = 0 := by
    have h0 : LaurentPolynomial.T 1 - LaurentPolynomial.T 0 = (0 : B1) := h
    rw [h0]; rfl
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, LaurentPolynomial.T_apply,
    LaurentPolynomial.T_apply] at hc
  norm_num at hc

def b2ToAlgHom {R : Type} [CommRing R] [Algebra ℂ R] (u v : Rˣ) : B2 →ₐ[ℂ] R :=
  AddMonoidAlgebra.lift ℂ R (ℤ × ℤ)
    { toFun := fun mn =>
        ((u ^ (Multiplicative.toAdd mn).1 * v ^ (Multiplicative.toAdd mn).2 : Rˣ) : R)
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, Units.val_mul]
        ring }

lemma b2ToAlgHom_s2 {R : Type} [CommRing R] [Algebra ℂ R] (u v : Rˣ) :
    b2ToAlgHom u v s2 = (u : R) := by
  simp [b2ToAlgHom, s2, b2Single, AddMonoidAlgebra.lift_apply]

lemma b2ToAlgHom_t2B {R : Type} [CommRing R] [Algebra ℂ R] (u v : Rˣ) :
    b2ToAlgHom u v t2B = (v : R) := by
  simp [b2ToAlgHom, t2B, b2Single, AddMonoidAlgebra.lift_apply]

lemma counit_comp_lam_eq (u v : B1ˣ) :
    let uT1 : B1ˣ := ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), T1_mul_Tneg1, Tneg1_mul_T1⟩
    (η[Gm].left : S₀ ⟶ Spec (.of B1)) ≫
        (Spec.map (CommRingCat.ofHom (b2ToAlgHom (u * uT1) v).toRingHom) :
          Spec (.of B1) ⟶ Gm2.left) =
      (η[Gm].left : S₀ ⟶ Spec (.of B1)) ≫
        (Spec.map (CommRingCat.ofHom (b2ToAlgHom u (v * uT1)).toRingHom) :
          Spec (.of B1) ⟶ Gm2.left) := by
  intro uT1
  change Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom ℂ B1).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (b2ToAlgHom (u * uT1) v).toRingHom) =
    Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom ℂ B1).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (b2ToAlgHom u (v * uT1)).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  have halg : (Bialgebra.counitAlgHom ℂ B1).comp (b2ToAlgHom (u * uT1) v) =
      (Bialgebra.counitAlgHom ℂ B1).comp (b2ToAlgHom u (v * uT1)) := by
    apply AddMonoidAlgebra.algHom_ext
    · intro mn
      have hcT : ∀ k : ℤ, Bialgebra.counitAlgHom ℂ B1 ((uT1 ^ k : B1ˣ) : B1) = 1 := by
        intro k
        have h1 : ((uT1 ^ k : B1ˣ) : B1) = LaurentPolynomial.T k := by
          induction k using Int.induction_on with
          | zero => rfl
          | succ n ih =>
            rw [zpow_add_one, Units.val_mul, ih, ← LaurentPolynomial.T_add]
          | pred n ih =>
            rw [zpow_sub_one, Units.val_mul, ih]
            change LaurentPolynomial.T (-↑n) * LaurentPolynomial.T (-1) = _
            rw [← LaurentPolynomial.T_add]
            congr 1
        rw [h1]
        exact counit_T k
      simp only [AlgHom.comp_apply, b2ToAlgHom, AddMonoidAlgebra.lift_apply,
        AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index, zero_smul, one_smul,
        MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, mul_zpow, Units.val_mul, map_mul, hcT,
        _root_.mul_one]
    · refine AlgHom.ext fun c => ?_
      simp [b2ToAlgHom, AddMonoidAlgebra.lift_apply, AddMonoidAlgebra.coeff_single]
  exact congrArg (fun f : B2 →ₐ[ℂ] ℂ => Spec.map (CommRingCat.ofHom f.toRingHom)) halg

theorem not_AlgGeneral : ¬ AlgGeneral := by
  intro hAlg
  obtain ⟨Y, _, _, _, _, _, rY, ⟨φ⟩⟩ := hAlg Gm2 X bX2
  have : IsIntegral (Gm2 ⊗ Y.asOver S₀).left := isIntegral_pullback_B2 Y
  -- Step 1: Find `(a, b) ∈ ℂ²` with `a ≠ 0, a+1 ≠ 0, b+1 ≠ 0` such that `affPtP2 ℂ a b` lifts
  -- through `piIso` into `φ.birat.target ⊓ U_X`.
  let W : X.Opens :=
    φ.birat.target ⊓ U_X ⊓ (piX ⁻¹ᵁ Proj.basicOpen (PGr ℂ) (MvPolynomial.X 2))
  have hW_ne : (W : Set X).Nonempty := by
    have h1 : (φ.birat.target : Set X).Nonempty := φ.birat.dense_target.nonempty
    have h2 : (U_X : Set X).Nonempty := dense_U_X.nonempty
    have h3 : (piX ⁻¹ᵁ Proj.basicOpen (PGr ℂ) (MvPolynomial.X 2) : Set X).Nonempty := by
      refine ⟨e1Pt.base default, ?_⟩
      change (e1Pt ≫ piX).base default ∈ Proj.basicOpen (PGr ℂ) (piChartTarget 3)
      rw [e1Pt_comp_piX, ← Proj.opensRange_awayι (PGr ℂ) (piChartTarget 3)
        (piChartTarget_mem 3) one_pos]
      exact ⟨(Spec.map (CommRingCat.ofHom p0Ring)).base default, rfl⟩
    have h12 : ((φ.birat.target ⊓ U_X : X.Opens) : Set X).Nonempty :=
      nonempty_preirreducible_inter φ.birat.target.isOpen U_X.isOpen h1 h2
    exact nonempty_preirreducible_inter (φ.birat.target ⊓ U_X).isOpen
      (piX ⁻¹ᵁ Proj.basicOpen (PGr ℂ) (MvPolynomial.X 2)).isOpen h12 h3
  let f_mv : Spec (.of (MvPolynomial (Fin 2) ℂ)) ⟶ P2 :=
    Spec.map (CommRingCat.ofHom (awayToMvPoly ℂ 2)) ≫
      Proj.awayι (PGr ℂ) (MvPolynomial.X 2) (xk_mem ℂ 2) one_pos
  have : IsIso (Spec.map (CommRingCat.ofHom (awayToMvPoly ℂ 2))) :=
    isIso_spec_map_ringEquiv (awayEquivMvPoly ℂ 2)
  let V_P : P2.Opens := U_P.ι ''ᵁ ((piIso.inv ≫ U_X.ι) ⁻¹ᵁ W)
  let O_mv : (Spec (.of (MvPolynomial (Fin 2) ℂ))).Opens := f_mv ⁻¹ᵁ V_P
  have hOmv_ne : (O_mv : Set (Spec (.of (MvPolynomial (Fin 2) ℂ)))).Nonempty := by
    obtain ⟨w, hw⟩ := hW_ne
    have hwU : w ∈ U_X := hw.1.2
    let pU : U_P.toScheme := piIso.hom.base ⟨w, hwU⟩
    have hpU_eq : U_P.ι.base pU = piX.base w := by
      change (piIso.hom ≫ U_P.ι).base ⟨w, hwU⟩ = (U_X.ι ≫ piX).base ⟨w, hwU⟩
      rw [piIso_hom_comp]
    have hpU_D2 : U_P.ι.base pU ∈ Proj.basicOpen (PGr ℂ) (MvPolynomial.X 2) := by
      rw [hpU_eq]; exact hw.2
    rw [← Proj.opensRange_awayι (PGr ℂ) (MvPolynomial.X 2) (xk_mem ℂ 2) one_pos] at hpU_D2
    obtain ⟨r, hr⟩ := hpU_D2
    let q : Spec (.of (MvPolynomial (Fin 2) ℂ)) :=
      (inv (Spec.map (CommRingCat.ofHom (awayToMvPoly ℂ 2)))).base r
    have hfq : f_mv.base q = U_P.ι.base pU := by
      dsimp only [f_mv, q]
      change (inv (Spec.map (CommRingCat.ofHom (awayToMvPoly ℂ 2))) ≫
        Spec.map (CommRingCat.ofHom (awayToMvPoly ℂ 2)) ≫
          Proj.awayι (PGr ℂ) (MvPolynomial.X 2) (xk_mem ℂ 2) one_pos).base r = U_P.ι.base pU
      rw [IsIso.inv_hom_id_assoc]
      exact hr
    refine ⟨q, ?_⟩
    change f_mv.base q ∈ V_P
    rw [hfq]
    refine ⟨pU, ?_, rfl⟩
    change (piIso.hom ≫ piIso.inv ≫ U_X.ι).base ⟨w, hwU⟩ ∈ W
    rw [Iso.hom_inv_id_assoc]
    exact hw
  obtain ⟨q0, hq0⟩ := hOmv_ne
  let q0p : PrimeSpectrum (MvPolynomial (Fin 2) ℂ) := q0
  let S_mv : Set (PrimeSpectrum (MvPolynomial (Fin 2) ℂ)) := O_mv.carrier
  have hOmv_eq : S_mv = ⋃ (P : MvPolynomial (Fin 2) ℂ)
      (_ : (PrimeSpectrum.basicOpen P : Set (PrimeSpectrum (MvPolynomial (Fin 2) ℂ))) ⊆ S_mv),
      (PrimeSpectrum.basicOpen P : Set (PrimeSpectrum (MvPolynomial (Fin 2) ℂ))) :=
    PrimeSpectrum.eq_biUnion_of_isOpen O_mv.isOpen
  have hq0' : q0p ∈ ⋃ (P : MvPolynomial (Fin 2) ℂ)
      (_ : (PrimeSpectrum.basicOpen P : Set (PrimeSpectrum (MvPolynomial (Fin 2) ℂ))) ⊆ S_mv),
      (PrimeSpectrum.basicOpen P : Set (PrimeSpectrum (MvPolynomial (Fin 2) ℂ))) := by
    rw [← hOmv_eq]; exact hq0
  rw [Set.mem_iUnion] at hq0'
  obtain ⟨P, hP⟩ := hq0'
  rw [Set.mem_iUnion] at hP
  obtain ⟨hP_sub, hq0P⟩ := hP
  have hP_ne : P ≠ 0 := by
    intro h0
    have hq0P' : q0p ∈ PrimeSpectrum.basicOpen P := hq0P
    rw [PrimeSpectrum.mem_basicOpen, h0] at hq0P'
    exact hq0P' q0p.asIdeal.zero_mem
  let Q : MvPolynomial (Fin 2) ℂ :=
    P * MvPolynomial.X 0 * (MvPolynomial.X 0 + 1) * (MvPolynomial.X 1 + 1)
  have hQ_ne : Q ≠ 0 := by
    have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ≠ 0 := MvPolynomial.X_ne_zero 0
    have hX01 : (MvPolynomial.X 0 + 1 : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
      intro h
      have hev := congrArg (MvPolynomial.eval ![0, (0 : ℂ)]) h
      simp at hev
    have hX11 : (MvPolynomial.X 1 + 1 : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
      intro h
      have hev := congrArg (MvPolynomial.eval ![0, (0 : ℂ)]) h
      simp at hev
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hP_ne hX0) hX01) hX11
  have hex : ∃ v : Fin 2 → ℂ, MvPolynomial.eval v Q ≠ 0 := by
    by_contra h
    push Not at h
    exact hQ_ne (MvPolynomial.funext fun v => by rw [h v, map_zero])
  obtain ⟨v, hv⟩ := hex
  let a : ℂ := v 0
  let b : ℂ := v 1
  have hv_eq : v = ![a, b] := by
    funext i; fin_cases i <;> rfl
  rw [hv_eq] at hv
  simp only [Q, map_mul, map_add, map_one, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hv
  have hPa : MvPolynomial.eval ![a, b] P ≠ 0 := fun h0 => hv (by simp [h0])
  have ha1 : a + 1 ≠ 0 := fun h0 => hv (by simp [h0])
  have hb1 : b + 1 ≠ 0 := fun h0 => hv (by simp [h0])
  -- Construct `y₀ : S₀ ⟶ Y` with `y₀ ≫ φ.hom.left ≫ piX = affPtP2 ℂ a b`.
  let ptC : PrimeSpectrum ℂ := (default : Spec (.of ℂ))
  let qab : PrimeSpectrum (MvPolynomial (Fin 2) ℂ) :=
    (Spec.map (CommRingCat.ofHom (MvPolynomial.eval ![a, b]))).base ptC
  have hqab_P : qab ∈ PrimeSpectrum.basicOpen P := by
    rw [PrimeSpectrum.mem_basicOpen]
    change MvPolynomial.eval ![a, b] P ∉ ptC.asIdeal
    rw [Ideal.eq_bot_of_prime ptC.asIdeal]
    exact hPa
  have hqab_O : f_mv.base qab ∈ V_P := hP_sub hqab_P
  have hfmv_ab : f_mv.base qab = (affPtP2 ℂ a b).base default := by
    change (Spec.map (CommRingCat.ofHom (MvPolynomial.eval ![a, b])) ≫ f_mv).base ptC = _
    dsimp only [f_mv, affPtP2]
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  rw [hfmv_ab] at hqab_O
  obtain ⟨pU_ab, hpU_ab_W, hpU_ab_eq⟩ := hqab_O
  have hab_in_UP : Set.range (affPtP2 ℂ a b) ⊆ Set.range U_P.ι := by
    rintro _ ⟨s, rfl⟩
    rw [Subsingleton.elim s default, ← hpU_ab_eq]
    exact ⟨pU_ab, rfl⟩
  let p_U : S₀ ⟶ U_P.toScheme := IsOpenImmersion.lift U_P.ι (affPtP2 ℂ a b) hab_in_UP
  let x_U : S₀ ⟶ X := p_U ≫ piIso.inv ≫ U_X.ι
  have hxU_piX : x_U ≫ piX = affPtP2 ℂ a b := by
    dsimp only [x_U]
    rw [Category.assoc, Category.assoc, piIso_inv_comp_piX, IsOpenImmersion.lift_fac]
  have hxU_in_tgt : Set.range x_U ⊆ Set.range φ.birat.target.ι := by
    rw [φ.birat.target.range_ι]
    rintro _ ⟨s, rfl⟩
    rw [Subsingleton.elim s default]
    have hp_eq : p_U.base default = pU_ab := by
      apply U_P.ι.isOpenEmbedding.injective
      change (p_U ≫ U_P.ι).base default = U_P.ι.base pU_ab
      rw [IsOpenImmersion.lift_fac]
      exact hpU_ab_eq.symm
    change (piIso.inv ≫ U_X.ι).base (p_U.base default) ∈ φ.birat.target
    rw [hp_eq]
    exact hpU_ab_W.1.1
  let x_t : S₀ ⟶ φ.birat.target.toScheme :=
    IsOpenImmersion.lift φ.birat.target.ι x_U hxU_in_tgt
  let φHom : Y ⟶ X := φ.hom.left
  let actY : (Gm2 ⊗ Y.asOver S₀).left ⟶ Y := rY.act.left
  let y₀ : S₀ ⟶ Y := x_t ≫ φ.birat.iso.inv ≫ φ.birat.source.ι
  have hy0_phi : y₀ ≫ φHom = x_U := by
    dsimp only [y₀]
    rw [Category.assoc, Category.assoc,
      ← show φ.birat.iso.hom ≫ φ.birat.target.ι = φ.birat.source.ι ≫ φHom from φ.birat_eq,
      Iso.inv_hom_id_assoc, IsOpenImmersion.lift_fac]
  have hy0_piX : y₀ ≫ φHom ≫ piX = affPtP2 ℂ a b := by
    rw [← Category.assoc, hy0_phi, hxU_piX]
  have hy0_over : y₀ ≫ (Y ↘ S₀) = 𝟙 S₀ := by
    rw [← show φHom ≫ (X ↘ S₀) = Y ↘ S₀ from φ.hom.w, ← Category.assoc, hy0_phi,
      ← piX_over, ← Category.assoc, hxU_piX, affPtP2_over]
    exact Spec.map_id (.of ℂ)
  -- Step 2: Orbit morphism `α : Gm2.left ⟶ X` and two 1-parameter subgroups `lam1, lam2`.
  let orbitY : Gm2.left ⟶ (Gm2 ⊗ Y.asOver S₀).left :=
    pullback.lift (𝟙 Gm2.left) (Gm2.hom ≫ y₀)
      ((Category.id_comp Gm2.hom).trans
        ((Category.assoc Gm2.hom y₀ (Y ↘ S₀)).trans
          ((congrArg (Gm2.hom ≫ ·) hy0_over).trans (Category.comp_id Gm2.hom))).symm)
  let α : Gm2.left ⟶ X := orbitY ≫ actY ≫ φHom
  have hα_over : α ≫ (X ↘ S₀) = Gm2.hom := by
    dsimp only [α]
    rw [Category.assoc, Category.assoc, show φHom ≫ (X ↘ S₀) = Y ↘ S₀ from φ.hom.w,
      show actY ≫ (Y ↘ S₀) = (Gm2 ⊗ Y.asOver S₀).hom from rY.act.w]
    change (orbitY ≫ pullback.fst _ _) ≫ Gm2.hom = Gm2.hom
    rw [pullback.lift_fst, Category.id_comp]
  let uT1 : B1ˣ := ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), T1_mul_Tneg1, Tneg1_mul_T1⟩
  let uC : ∀ c : ℂ, c ≠ 0 → B1ˣ := fun c hc =>
    ⟨algebraMap ℂ B1 c, algebraMap ℂ B1 c⁻¹,
      by rw [← map_mul, mul_inv_cancel₀ hc, map_one],
      by rw [← map_mul, inv_mul_cancel₀ hc, map_one]⟩
  let lam1Alg : B2 →ₐ[ℂ] B1 := b2ToAlgHom (uC (a + 1)⁻¹ (inv_ne_zero ha1) * uT1)
    (uC (b + 1)⁻¹ (inv_ne_zero hb1))
  let lam2Alg : B2 →ₐ[ℂ] B1 := b2ToAlgHom (uC (a + 1)⁻¹ (inv_ne_zero ha1))
    (uC (b + 1)⁻¹ (inv_ne_zero hb1) * uT1)
  let lam1 : Spec (.of B1) ⟶ Gm2.left := Spec.map (CommRingCat.ofHom lam1Alg.toRingHom)
  let lam2 : Spec (.of B1) ⟶ Gm2.left := Spec.map (CommRingCat.ofHom lam2Alg.toRingHom)
  have hlam_eq_one : (η[Gm].left : S₀ ⟶ Spec (.of B1)) ≫ lam1 =
      (η[Gm].left : S₀ ⟶ Spec (.of B1)) ≫ lam2 :=
    counit_comp_lam_eq (uC (a + 1)⁻¹ (inv_ne_zero ha1)) (uC (b + 1)⁻¹ (inv_ne_zero hb1))
  have hlam_alpha_piX : ∀ (g : B2 →ₐ[ℂ] B1),
      (Spec.map (CommRingCat.ofHom g.toRingHom) : Spec (.of B1) ⟶ Gm2.left) ≫ α ≫ piX =
        affPtP2 B1 (g s2 * algebraMap ℂ B1 (a + 1) - 1)
          (g t2B * algebraMap ℂ B1 (b + 1) - 1) := by
    intro g
    let gSpec : Spec (.of B1) ⟶ Gm2.left := Spec.map (CommRingCat.ofHom g.toRingHom)
    let actP2L : (Gm2 ⊗ P2.asOver S₀).left ⟶ P2 := rP2.act.left
    have hge : actY ≫ φHom ≫ piX = (Gm2 ◁ (φ.hom ≫ piXOver)).left ≫ actP2L :=
      global_equivariance Gm2 rP2 shearP2 shearP2_hom_fst shearP2_hom_snd rY φ
    have h1 : gSpec ≫ α ≫ piX =
        (gSpec ≫ orbitY ≫ (Gm2 ◁ (φ.hom ≫ piXOver)).left) ≫ actP2L :=
      (congrArg (gSpec ≫ ·) ((Category.assoc orbitY (actY ≫ φHom) piX).trans
        ((congrArg (orbitY ≫ ·) (Category.assoc actY φHom piX)).trans
          (congrArg (orbitY ≫ ·) hge)))).trans
        ((Category.assoc gSpec (orbitY ≫ (Gm2 ◁ (φ.hom ≫ piXOver)).left) actP2L).trans
          (congrArg (gSpec ≫ ·)
            (Category.assoc orbitY (Gm2 ◁ (φ.hom ≫ piXOver)).left actP2L))).symm
    have hcondg : Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Gm2.hom =
        affPtP2 B1 (algebraMap ℂ B1 a) (algebraMap ℂ B1 b) ≫ (P2 ↘ S₀) := by
      change Spec.map (CommRingCat.ofHom g.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ B2)) =
        affPtP2 B1 (algebraMap ℂ B1 a) (algebraMap ℂ B1 b) ≫ (P2 ↘ S₀)
      rw [affPtP2_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2; refine RingHom.ext fun c => ?_; exact g.commutes c
    have hcomp : gSpec ≫ orbitY ≫ (Gm2 ◁ (φ.hom ≫ piXOver)).left =
        mkPairP2 Gm2
          (Spec.map (CommRingCat.ofHom g.toRingHom))
          (affPtP2 B1 (algebraMap ℂ B1 a) (algebraMap ℂ B1 b))
          hcondg := by
      apply pullback.hom_ext
      · have hR : mkPairP2 Gm2 (Spec.map (CommRingCat.ofHom g.toRingHom))
            (affPtP2 B1 (algebraMap ℂ B1 a) (algebraMap ℂ B1 b)) hcondg ≫
            pullback.fst Gm2.hom (P2.asOver S₀).hom = Spec.map (CommRingCat.ofHom g.toRingHom) :=
          mkPairP2_fst Gm2 _ _ hcondg
        have hL : (gSpec ≫ orbitY ≫ (Gm2 ◁ (φ.hom ≫ piXOver)).left) ≫
            pullback.fst Gm2.hom (P2.asOver S₀).hom = Spec.map (CommRingCat.ofHom g.toRingHom) := by
          rw [Category.assoc, Category.assoc, Over.whiskerLeft_left_fst, pullback.lift_fst,
            Category.comp_id]
        exact hL.trans hR.symm
      · have hR : mkPairP2 Gm2 (Spec.map (CommRingCat.ofHom g.toRingHom))
            (affPtP2 B1 (algebraMap ℂ B1 a) (algebraMap ℂ B1 b)) hcondg ≫
            pullback.snd Gm2.hom (P2.asOver S₀).hom =
            affPtP2 B1 (algebraMap ℂ B1 a) (algebraMap ℂ B1 b) :=
          mkPairP2_snd Gm2 _ _ hcondg
        have hL : (gSpec ≫ orbitY ≫ (Gm2 ◁ (φ.hom ≫ piXOver)).left) ≫
            pullback.snd Gm2.hom (P2.asOver S₀).hom =
            affPtP2 B1 (algebraMap ℂ B1 a) (algebraMap ℂ B1 b) := by
          rw [Category.assoc, Category.assoc, Over.whiskerLeft_left_snd, pullback.lift_snd_assoc]
          change gSpec ≫ Gm2.hom ≫ y₀ ≫ φHom ≫ piX = _
          rw [hy0_piX, ← Category.assoc]
          have hgo : gSpec ≫ Gm2.hom =
              Spec.map (CommRingCat.ofHom (algebraMap ℂ B1)) := by
            change Spec.map (CommRingCat.ofHom g.toRingHom) ≫
              Spec.map (CommRingCat.ofHom (algebraMap ℂ B2)) = _
            rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
            congr 2; refine RingHom.ext fun c => ?_; exact g.commutes c
          rw [hgo]
          simpa using affPtP2_comp_map (Algebra.ofId ℂ B1) a b
        exact hL.trans hR.symm
    change gSpec ≫ α ≫ piX = _
    rw [h1, hcomp]
    exact actP2_on_affine_point B1 g a b
  have hlam1_piX : lam1 ≫ α ≫ piX = til1 ≫ piX := by
    refine (hlam_alpha_piX lam1Alg).trans (Eq.trans ?_ til1_comp_piX.symm)
    have hs : lam1Alg s2 * algebraMap ℂ B1 (a + 1) - 1 = LaurentPolynomial.T 1 - 1 := by
      rw [b2ToAlgHom_s2]
      change (algebraMap ℂ B1 (a + 1)⁻¹ * LaurentPolynomial.T 1) * algebraMap ℂ B1 (a + 1) - 1 = _
      rw [_root_.mul_comm (algebraMap ℂ B1 (a + 1)⁻¹), _root_.mul_assoc, ← map_mul,
        inv_mul_cancel₀ ha1, map_one, _root_.mul_one]
    have ht : lam1Alg t2B * algebraMap ℂ B1 (b + 1) - 1 = 0 := by
      rw [b2ToAlgHom_t2B]
      change algebraMap ℂ B1 (b + 1)⁻¹ * algebraMap ℂ B1 (b + 1) - 1 = _
      rw [← map_mul, inv_mul_cancel₀ hb1, map_one, sub_self]
    rw [hs, ht]
  have hlam2_piX : lam2 ≫ α ≫ piX = til2 ≫ piX := by
    refine (hlam_alpha_piX lam2Alg).trans (Eq.trans ?_ til2_comp_piX.symm)
    have hs : lam2Alg s2 * algebraMap ℂ B1 (a + 1) - 1 = 0 := by
      rw [b2ToAlgHom_s2]
      change algebraMap ℂ B1 (a + 1)⁻¹ * algebraMap ℂ B1 (a + 1) - 1 = _
      rw [← map_mul, inv_mul_cancel₀ ha1, map_one, sub_self]
    have ht : lam2Alg t2B * algebraMap ℂ B1 (b + 1) - 1 = LaurentPolynomial.T 1 - 1 := by
      rw [b2ToAlgHom_t2B]
      change (algebraMap ℂ B1 (b + 1)⁻¹ * LaurentPolynomial.T 1) * algebraMap ℂ B1 (b + 1) - 1 = _
      rw [_root_.mul_comm (algebraMap ℂ B1 (b + 1)⁻¹), _root_.mul_assoc, ← map_mul,
        inv_mul_cancel₀ hb1, map_one, _root_.mul_one]
    rw [hs, ht]
  -- Step 3: Dense open `D(T - 1) ⊆ Gm` maps into `U_P`, so `lam1 ≫ α = til1` and `lam2 ≫ α = til2`.
  let O1 : (Spec (.of B1)).Opens := PrimeSpectrum.basicOpen (LaurentPolynomial.T 1 - 1 : B1)
  have hO1_dense : Dense (O1 : Set (Spec (.of B1))) := by
    apply dense_of_nonempty_open O1
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    have hbot : PrimeSpectrum.basicOpen (LaurentPolynomial.T 1 - 1 : B1) = ⊥ :=
      TopologicalSpace.Opens.ext hemp
    rw [PrimeSpectrum.basicOpen_eq_bot_iff] at hbot
    exact T1_sub_one_ne_zero (hbot.eq_zero)
  have hlam1_over : (lam1 ≫ α) ≫ (X ↘ S₀) = til1 ≫ (X ↘ S₀) := by
    rw [Category.assoc, hα_over, til1_over]
    change Spec.map (CommRingCat.ofHom lam1Alg.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ B2)) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; refine RingHom.ext fun c => ?_; exact lam1Alg.commutes c
  have hlam2_over : (lam2 ≫ α) ≫ (X ↘ S₀) = til2 ≫ (X ↘ S₀) := by
    rw [Category.assoc, hα_over, til2_over]
    change Spec.map (CommRingCat.ofHom lam2Alg.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ B2)) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; refine RingHom.ext fun c => ?_; exact lam2Alg.commutes c
  have hlam1_eq : lam1 ≫ α = til1 := by
    apply eq_of_comp_piX_eq_of_dense_in_U_P hlam1_over
      (by rw [Category.assoc, hlam1_piX]) O1 hO1_dense
    rintro _ ⟨w, rfl⟩
    change (lam1 ≫ α ≫ piX).base (O1.ι.base w) ∈ U_P
    rw [hlam1_piX, til1_comp_piX]
    exact Or.inl
      ((mem_basicOpen_X0_affPtP2 B1 _ 0 w.1).mpr ((PrimeSpectrum.mem_basicOpen _ _).mp w.2))
  have hlam2_eq : lam2 ≫ α = til2 := by
    apply eq_of_comp_piX_eq_of_dense_in_U_P hlam2_over
      (by rw [Category.assoc, hlam2_piX]) O1 hO1_dense
    rintro _ ⟨w, rfl⟩
    change (lam2 ≫ α ≫ piX).base (O1.ι.base w) ∈ U_P
    rw [hlam2_piX, til2_comp_piX]
    exact Or.inr
      ((mem_basicOpen_X1_affPtP2 B1 0 _ w.1).mpr ((PrimeSpectrum.mem_basicOpen _ _).mp w.2))
  -- Step 4: Evaluate at identity `η[Gm]` to obtain `e1Pt = e2Pt`, contradiction!
  have heq : e1Pt = e2Pt :=
    one_comp_til1.symm.trans
      ((congrArg ((η[Gm].left : S₀ ⟶ Spec (.of B1)) ≫ ·) hlam1_eq.symm).trans
        ((Category.assoc (η[Gm].left : S₀ ⟶ Spec (.of B1)) lam1 α).symm.trans
          ((congrArg (· ≫ α) hlam_eq_one).trans
            ((Category.assoc (η[Gm].left : S₀ ⟶ Spec (.of B1)) lam2 α).trans
              ((congrArg ((η[Gm].left : S₀ ⟶ Spec (.of B1)) ≫ ·) hlam2_eq).trans
                one_comp_til2)))))
  exact e1Pt_ne_e2Pt (congrArg (fun f : S₀ ⟶ X => f.base default) heq)

lemma htK_ne_zero (K : Type) [Field K] [Algebra ℂ K] :
    ((LaurentPolynomial.T 1 - 1 : B1) ⊗ₜ[ℂ] (1 : K)) ≠ 0 := by
  intro h0
  let e := (Algebra.TensorProduct.comm ℂ B1 K).toRingEquiv.trans
    (AddMonoidAlgebra.scalarTensorEquiv ℂ K (M := ℤ)).toRingEquiv
  have hval : e ((LaurentPolynomial.T 1 - 1 : B1) ⊗ₜ[ℂ] (1 : K)) =
      AddMonoidAlgebra.single (1 : ℤ) (1 : K) -
        AddMonoidAlgebra.single (0 : ℤ) (1 : K) := by
    have h1 : ((LaurentPolynomial.T 1 - 1 : B1) ⊗ₜ[ℂ] (1 : K)) =
        (AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ) -
          AddMonoidAlgebra.single (0 : ℤ) (1 : ℂ)) ⊗ₜ[ℂ] (1 : K) := rfl
    rw [h1, TensorProduct.sub_tmul, map_sub]
    change AddMonoidAlgebra.scalarTensorEquiv ℂ K
          ((1 : K) ⊗ₜ[ℂ] AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ)) -
        AddMonoidAlgebra.scalarTensorEquiv ℂ K
          ((1 : K) ⊗ₜ[ℂ] AddMonoidAlgebra.single (0 : ℤ) (1 : ℂ)) = _
    rw [AddMonoidAlgebra.scalarTensorEquiv_tmul, AddMonoidAlgebra.scalarTensorEquiv_tmul,
      _root_.one_smul, _root_.one_smul,
      AddMonoidAlgebra.mapAlgHom_single, AddMonoidAlgebra.mapAlgHom_single, map_one]
  have he0 : AddMonoidAlgebra.single (1 : ℤ) (1 : K) -
      AddMonoidAlgebra.single (0 : ℤ) (1 : K) = 0 := by
    rw [← hval, h0, map_zero]
  have hc := congrArg (fun p : AddMonoidAlgebra K ℤ => p.coeff 1) he0
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : ℤ) ≠ 0), sub_zero] at hc
  change (1 : K) = 0 at hc
  exact one_ne_zero hc

lemma not_AlgGmComplete_from_residue (K : Type) [Field K] [Algebra ℂ K]
    (Y : Scheme.{0}) [Y.Over S₀] [IsIntegral Y]
    (rY : RegularAction Gm Y) (φ : EquivariantBirationalMorphism Gm rY bX1)
    (kPt : Spec (.of K) ⟶ Y)
    (hrK : Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) = kPt ≫ (Y ↘ S₀))
    (hkPt_phi : kPt ≫ (φ.hom.left : Y ⟶ X) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) ≫ e2Pt) : False := by
  have : IsIntegral (Gm ⊗ Y.asOver S₀).left := isIntegral_pullback_B1 Y
  let _ : (Spec (.of K)).Over S₀ := ⟨kPt ≫ (Y ↘ S₀)⟩
  let Gm_K : Scheme.{0} := (Gm ⊗ (Spec (.of K)).asOver S₀).left
  have : IsIntegral (Spec (.of K)) := (affine_isIntegral_iff (.of K)).mpr inferInstance
  have : IsIntegral Gm_K := isIntegral_pullback_B1 (Spec (.of K))
  let kOver : (Spec (.of K)).asOver S₀ ⟶ Y.asOver S₀ := Over.homMk kPt rfl
  let kWhisk : Gm_K ⟶ (Gm ⊗ Y.asOver S₀).left := (Gm ◁ kOver).left
  let actY : (Gm ⊗ Y.asOver S₀).left ⟶ Y := rY.act.left
  let φHom : Y ⟶ X := φ.hom.left
  let gam : Gm_K ⟶ X := kWhisk ≫ actY ≫ φHom
  let til1Gm : Gm.left ⟶ X := til1
  let til1_K : Gm_K ⟶ X := (fst Gm ((Spec (.of K)).asOver S₀)).left ≫ til1Gm
  let pbK := pullbackSpecIso ℂ B1 K
  have hpbK_hom : ((Spec (.of K)).asOver S₀).hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) := hrK.symm
  let eBK : Spec (.of (TensorProduct ℂ B1 K)) ≅ Gm_K :=
    pbK.symm ≪≫ pullback.congrHom rfl hpbK_hom.symm
  have heBK_fst : eBK.hom ≫ (fst Gm ((Spec (.of K)).asOver S₀)).left =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : B1 →ₐ[ℂ]
        TensorProduct ℂ B1 K).toRingHom) :=
    ((Category.assoc _ _ _).trans (congrArg (pbK.inv ≫ ·)
      ((pullback.lift_fst _ _ _).trans (Category.comp_id _)))).trans
      (pullbackSpecIso_inv_fst ℂ B1 K)
  have heBK_snd : eBK.hom ≫ (snd Gm ((Spec (.of K)).asOver S₀)).left =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : K →ₐ[ℂ]
        TensorProduct ℂ B1 K).toRingHom) :=
    ((Category.assoc _ _ _).trans (congrArg (pbK.inv ≫ ·)
      ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))).trans
      (pullbackSpecIso_inv_snd ℂ B1 K)
  let tK : TensorProduct ℂ B1 K := (LaurentPolynomial.T 1 - 1 : B1) ⊗ₜ[ℂ] (1 : K)
  have heBK_til1_piX : eBK.hom ≫ til1_K ≫ piX = affPtP2 (TensorProduct ℂ B1 K) tK 0 := by
    have h1 : eBK.hom ≫ til1_K ≫ piX =
        (eBK.hom ≫ (fst Gm ((Spec (.of K)).asOver S₀)).left) ≫ (til1Gm ≫ piX) := by
      dsimp only [til1_K]; simp only [Category.assoc]
    have h2 : (eBK.hom ≫ (fst Gm ((Spec (.of K)).asOver S₀)).left) ≫ (til1Gm ≫ piX) =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : B1 →ₐ[ℂ]
          TensorProduct ℂ B1 K).toRingHom) ≫ (til1 ≫ piX) :=
      congrArg (· ≫ (til1 ≫ piX)) heBK_fst
    refine (h1.trans h2).trans ?_
    rw [til1_comp_piX, affPtP2_comp_map]
    simp [tK]
  have hgam_piX : gam ≫ piX = til1_K ≫ piX := by
    rw [← cancel_epi eBK.hom]
    refine Eq.trans ?_ heBK_til1_piX.symm
    have hge := global_equivariance Gm rP2_1 shearP2_1 shearP2_1_hom_fst shearP2_1_hom_snd rY φ
    have hstep1 : eBK.hom ≫ gam ≫ piX =
        eBK.hom ≫ (Gm ◁ kOver).left ≫ (rY.act.left ≫ φ.hom.left ≫ piXOver.left) := by
      dsimp only [gam, kWhisk, actY, φHom]; simp only [Category.assoc]; rfl
    have hstep2 : eBK.hom ≫ (Gm ◁ kOver).left ≫ (rY.act.left ≫ φ.hom.left ≫ piXOver.left) =
        (eBK.hom ≫ (Gm ◁ (kOver ≫ φ.hom ≫ piXOver)).left ≫
          (embedScheme ▷ P2.asOver S₀).left) ≫ rP2.act.left := by
      rw [hge, ← Category.assoc ((Gm ◁ kOver).left), ← Over.comp_left, ← whiskerLeft_comp]
      change eBK.hom ≫ (Gm ◁ (kOver ≫ φ.hom ≫ piXOver)).left ≫
        ((embedScheme ▷ P2.asOver S₀).left ≫ rP2.act.left) = _
      simp only [Category.assoc]
    let gK : B2 →ₐ[ℂ] TensorProduct ℂ B1 K :=
      (Algebra.TensorProduct.includeLeft : B1 →ₐ[ℂ] TensorProduct ℂ B1 K).comp
        embedB2toB1.toAlgHom
    have hcondK : Spec.map (CommRingCat.ofHom gK.toRingHom) ≫ Gm2.hom =
        affPtP2 (TensorProduct ℂ B1 K) (algebraMap ℂ _ 0) (algebraMap ℂ _ 0) ≫ (P2 ↘ S₀) := by
      change Spec.map (CommRingCat.ofHom gK.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ B2)) =
        affPtP2 (TensorProduct ℂ B1 K) (algebraMap ℂ _ 0) (algebraMap ℂ _ 0) ≫ (P2 ↘ S₀)
      rw [affPtP2_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2; refine RingHom.ext fun c => ?_; exact gK.commutes c
    have hcomp : eBK.hom ≫ (Gm ◁ (kOver ≫ φ.hom ≫ piXOver)).left ≫
        (embedScheme ▷ P2.asOver S₀).left =
        mkPairP2 Gm2
          (Spec.map (CommRingCat.ofHom gK.toRingHom))
          (affPtP2 (TensorProduct ℂ B1 K) (algebraMap ℂ _ 0) (algebraMap ℂ _ 0))
          hcondK := by
      apply pullback.hom_ext
      · have hR : mkPairP2 Gm2 (Spec.map (CommRingCat.ofHom gK.toRingHom)) _ hcondK ≫
            pullback.fst Gm2.hom (P2.asOver S₀).hom = Spec.map (CommRingCat.ofHom gK.toRingHom) :=
          mkPairP2_fst Gm2 _ _ hcondK
        have hL : (eBK.hom ≫ (Gm ◁ (kOver ≫ φ.hom ≫ piXOver)).left ≫
            (embedScheme ▷ P2.asOver S₀).left) ≫ pullback.fst Gm2.hom (P2.asOver S₀).hom =
            Spec.map (CommRingCat.ofHom gK.toRingHom) := by
          rw [Category.assoc, Category.assoc, Over.whiskerRight_left_fst,
            Over.whiskerLeft_left_fst_assoc]
          change (eBK.hom ≫ (fst Gm ((Spec (.of K)).asOver S₀)).left) ≫ embedScheme.left = _
          rw [heBK_fst]
          change Spec.map _ ≫ Spec.map (CommRingCat.ofHom embedB2toB1.toAlgHom.toRingHom) = _
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
          rfl
        exact hL.trans hR.symm
      · have hR : mkPairP2 Gm2 (Spec.map (CommRingCat.ofHom gK.toRingHom)) _ hcondK ≫
            pullback.snd Gm2.hom (P2.asOver S₀).hom =
            affPtP2 (TensorProduct ℂ B1 K) (algebraMap ℂ _ 0) (algebraMap ℂ _ 0) :=
          mkPairP2_snd Gm2 _ _ hcondK
        have hL : (eBK.hom ≫ (Gm ◁ (kOver ≫ φ.hom ≫ piXOver)).left ≫
            (embedScheme ▷ P2.asOver S₀).left) ≫ pullback.snd Gm2.hom (P2.asOver S₀).hom =
            affPtP2 (TensorProduct ℂ B1 K) (algebraMap ℂ _ 0) (algebraMap ℂ _ 0) := by
          rw [Category.assoc, Category.assoc, Over.whiskerRight_left_snd,
            Over.whiskerLeft_left_snd]
          change (eBK.hom ≫ (snd Gm ((Spec (.of K)).asOver S₀)).left) ≫
            kPt ≫ φHom ≫ piX = _
          have hkp : kPt ≫ φHom ≫ piX =
              Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) ≫ (e2Pt ≫ piX) :=
            ((Category.assoc kPt φHom piX).symm.trans (congrArg (· ≫ piX) hkPt_phi)).trans
              (Category.assoc _ e2Pt piX)
          have hstep : (eBK.hom ≫ (snd Gm ((Spec (.of K)).asOver S₀)).left) ≫
              kPt ≫ φHom ≫ piX =
              Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : K →ₐ[ℂ]
                TensorProduct ℂ B1 K).toRingHom) ≫
                Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) ≫ (e2Pt ≫ piX) :=
            (congrArg (· ≫ (kPt ≫ φHom ≫ piX)) heBK_snd).trans (congrArg (_ ≫ ·) hkp)
          refine hstep.trans ?_
          rw [e2Pt_comp_piX, ← affPtP2_zero_zero, ← Category.assoc,
            ← Spec.map_comp, ← CommRingCat.ofHom_comp]
          have hcomp_c : (Algebra.TensorProduct.includeRight : K →ₐ[ℂ]
              TensorProduct ℂ B1 K).toRingHom.comp (algebraMap ℂ K) =
              algebraMap ℂ (TensorProduct ℂ B1 K) := by
            refine RingHom.ext fun c => ?_
            exact (Algebra.TensorProduct.includeRight : K →ₐ[ℂ] TensorProduct ℂ B1 K).commutes c
          rw [hcomp_c]
          simpa using affPtP2_comp_map (Algebra.ofId ℂ (TensorProduct ℂ B1 K)) 0 0
        exact hL.trans hR.symm
    refine (hstep1.trans hstep2).trans ?_
    rw [hcomp, actP2_on_affine_point (TensorProduct ℂ B1 K) gK 0 0]
    have hs : gK s2 * algebraMap ℂ (TensorProduct ℂ B1 K) (0 + 1) - 1 = tK := by
      have hemb : embedB2toB1.toAlgHom s2 = LaurentPolynomial.T 1 :=
        AddMonoidAlgebra.mapDomainBialgHom_single (AddMonoidHom.fst ℤ ℤ) (1, 0) (1 : ℂ)
      simp only [gK, AlgHom.comp_apply, hemb, zero_add, map_one, _root_.mul_one,
        Algebra.TensorProduct.includeLeft_apply, tK, TensorProduct.sub_tmul]
      rw [Algebra.TensorProduct.one_def]
    have ht : gK t2B * algebraMap ℂ (TensorProduct ℂ B1 K) (0 + 1) - 1 = 0 := by
      have hemb : embedB2toB1.toAlgHom t2B = 1 := by simp [embedB2toB1, t2B, b2Single]
      simp only [gK, AlgHom.comp_apply, hemb, zero_add, map_one, _root_.mul_one, sub_self]
    rw [hs, ht]
  have hgam_over : gam ≫ (X ↘ S₀) = til1_K ≫ (X ↘ S₀) := by
    have hL : gam ≫ (X ↘ S₀) = (Gm ⊗ (Spec (.of K)).asOver S₀).hom :=
      Over.w ((Gm ◁ kOver) ≫ rY.act ≫ φ.hom)
    have hR : til1_K ≫ (X ↘ S₀) = (Gm ⊗ (Spec (.of K)).asOver S₀).hom := by
      have h1 : til1_K ≫ (X ↘ S₀) =
          (fst Gm ((Spec (.of K)).asOver S₀)).left ≫ (til1Gm ≫ (X ↘ S₀)) :=
        Category.assoc _ _ _
      have h2 : til1Gm ≫ (X ↘ S₀) = Gm.hom := til1_over
      exact h1.trans ((congrArg ((fst Gm ((Spec (.of K)).asOver S₀)).left ≫ ·) h2).trans rfl)
    exact hL.trans hR.symm
  let OK : Gm_K.Opens := eBK.inv ⁻¹ᵁ PrimeSpectrum.basicOpen tK
  have hOK_dense : Dense (OK : Set Gm_K) := by
    apply dense_of_nonempty_open OK
    have : IsDomain (TensorProduct ℂ B1 K) := isDomain_tensor_B1 K
    have hne :
        (PrimeSpectrum.basicOpen tK : Set (PrimeSpectrum (TensorProduct ℂ B1 K))).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      have hbot : PrimeSpectrum.basicOpen tK = ⊥ := TopologicalSpace.Opens.ext hemp
      rw [PrimeSpectrum.basicOpen_eq_bot_iff] at hbot
      exact htK_ne_zero K hbot.eq_zero
    obtain ⟨q, hq⟩ := hne
    refine ⟨eBK.hom.base q, ?_⟩
    change (eBK.hom ≫ eBK.inv).base q ∈ PrimeSpectrum.basicOpen tK
    rw [Iso.hom_inv_id]; exact hq
  have hgam_eq : gam = til1_K := by
    apply eq_of_comp_piX_eq_of_dense_in_U_P hgam_over hgam_piX OK hOK_dense
    rintro _ ⟨w, rfl⟩
    change (OK.ι ≫ (gam ≫ piX)).base w ∈ U_P
    rw [hgam_piX]
    let q : PrimeSpectrum (TensorProduct ℂ B1 K) := eBK.inv.base w.1
    have hq : tK ∉ q.asIdeal := (PrimeSpectrum.mem_basicOpen _ _).mp w.2
    have hw_eq : w.1 = eBK.hom.base q := by
      change w.1 = (eBK.inv ≫ eBK.hom).base w.1
      rw [Iso.inv_hom_id]; rfl
    change (til1_K ≫ piX).base w.1 ∈ U_P
    rw [hw_eq]
    change (eBK.hom ≫ til1_K ≫ piX).base q ∈ U_P
    rw [heBK_til1_piX]
    exact Or.inl ((mem_basicOpen_X0_affPtP2 (TensorProduct ℂ B1 K) tK 0 q).mpr hq)
  -- Precompose with `σ₁ = (1, id_K) : Spec K ⟶ Gm_K` to get `e2Pt = e1Pt`.
  let σ₁ : (Spec (.of K)).asOver S₀ ⟶ Gm ⊗ (Spec (.of K)).asOver S₀ :=
    (λ_ ((Spec (.of K)).asOver S₀)).inv ≫ (η[Gm] ▷ (Spec (.of K)).asOver S₀)
  let s1 : Spec (.of K) ⟶ Gm_K := σ₁.left
  have hσ_gam : s1 ≫ gam = Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) ≫ e2Pt := by
    have h1 : σ₁ ≫ (Gm ◁ kOver) ≫ rY.act = kOver := by
      dsimp only [σ₁]
      rw [Category.assoc, ← whisker_exchange_assoc, rY.one_act, leftUnitor_naturality,
        Iso.inv_hom_id_assoc]
    have h1L : s1 ≫ kWhisk ≫ actY = kPt := by
      have h' := congrArg Over.Hom.left h1
      rw [Over.comp_left, Over.comp_left] at h'
      exact h'
    exact ((Category.assoc s1 (kWhisk ≫ actY) φHom).trans
      (congrArg (s1 ≫ ·) (Category.assoc kWhisk actY φHom))).symm.trans
      ((congrArg (· ≫ φHom) h1L).trans hkPt_phi)
  have hσ_til1 : s1 ≫ til1_K = Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) ≫ e1Pt := by
    have h1 : σ₁.left ≫ (fst Gm ((Spec (.of K)).asOver S₀)).left =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) ≫ η[Gm].left := by
      dsimp only [σ₁]
      rw [Over.comp_left, Category.assoc, Over.fst_left, Over.whiskerRight_left_fst,
        ← Category.assoc,
        show (λ_ ((Spec (.of K)).asOver S₀)).inv.left ≫
          pullback.fst (𝟙_ (Over S₀)).hom ((Spec (.of K)).asOver S₀).hom =
          ((Spec (.of K)).asOver S₀).hom from Over.leftUnitor_inv_left_fst _]
      exact congrArg (· ≫ η[Gm].left) hrK.symm
    have h2 : s1 ≫ til1_K =
        (σ₁.left ≫ (fst Gm ((Spec (.of K)).asOver S₀)).left) ≫ til1Gm :=
      (Category.assoc _ _ _).symm
    have h3 : (Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) ≫ η[Gm].left) ≫ til1Gm =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) ≫ e1Pt :=
      (Category.assoc _ _ _).trans
        (congrArg (Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) ≫ ·) one_comp_til1)
    exact h2.trans ((congrArg (· ≫ til1Gm) h1).trans h3)
  have heq : Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) ≫ e2Pt =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) ≫ e1Pt := by
    rw [← hσ_gam, hgam_eq, hσ_til1]
  have hpt := congrArg (fun f : Spec (.of K) ⟶ X => f.base default) heq
  change e2Pt.base ((Spec.map (CommRingCat.ofHom (algebraMap ℂ K))).base default) =
    e1Pt.base ((Spec.map (CommRingCat.ofHom (algebraMap ℂ K))).base default) at hpt
  rw [Subsingleton.elim ((Spec.map (CommRingCat.ofHom (algebraMap ℂ K))).base default) default]
    at hpt
  exact e1Pt_ne_e2Pt hpt.symm

theorem not_AlgGmComplete : ¬ AlgGmComplete := by
  intro hAlg
  obtain ⟨Y, _, _, hProp, rY, ⟨φ⟩⟩ := hAlg X bX1
  -- Step 1: `φ.hom.left` is surjective (`UniversallyClosed` + `IsDominant`), so pick `y₂ ↦ e2Pt`.
  have hUC_comp : UniversallyClosed (φ.hom.left ≫ (X.asOver S₀).hom) := by
    rw [show φ.hom.left ≫ (X.asOver S₀).hom = Y ↘ S₀ from φ.hom.w]
    exact hProp.toUniversallyClosed
  have : UniversallyClosed φ.hom.left :=
    @UniversallyClosed.of_comp_of_isSeparated _ _ _ φ.hom.left (X.asOver S₀).hom
      hUC_comp instIsProper_X.toIsSeparated
  have : IsDominant φ.hom.left := by
    rw [isDominant_iff, DenseRange]
    have hsub : (φ.birat.target : Set X) ⊆ Set.range φ.hom.left := by
      rintro x hx
      let y : Y := φ.birat.source.ι.base (φ.birat.iso.inv.base ⟨x, hx⟩)
      refine ⟨y, ?_⟩
      have hcomp : φ.birat.iso.inv ≫ φ.birat.source.ι ≫ φ.hom.left = φ.birat.target.ι :=
        (congrArg (φ.birat.iso.inv ≫ ·) φ.birat_eq.symm).trans (Iso.inv_hom_id_assoc _ _)
      exact congrArg (fun f : φ.birat.target.toScheme ⟶ X => f.base ⟨x, hx⟩) hcomp
    exact φ.birat.dense_target.mono hsub
  have : Surjective φ.hom.left :=
    surjective_of_isDominant_of_isClosed_range φ.hom.left φ.hom.left.isClosedMap.isClosed_range
  obtain ⟨y₂_over, hy₂⟩ := Surjective.surj (f := φ.hom.left) (e2Pt.base default)
  let y₂ : Y := y₂_over
  -- Step 2: Residue field `K = κ(y₂)` and `kPt ≫ φ.hom.left = (kPt ≫ (Y ↘ S₀)) ≫ e2Pt`.
  let K : Type := Y.residueField y₂
  let _ : Field K := inferInstanceAs (Field (Y.residueField y₂))
  let kPt : Spec (.of K) ⟶ Y := Y.fromSpecResidueField y₂
  let rK : ℂ →+* K := (Spec.preimage (kPt ≫ (Y ↘ S₀))).hom
  let _ : Algebra ℂ K := rK.toAlgebra
  have hrK : Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) = kPt ≫ (Y ↘ S₀) :=
    Spec.map_preimage (kPt ≫ (Y ↘ S₀))
  have hkPt_phi : kPt ≫ (φ.hom.left : Y ⟶ X) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) ≫ e2Pt := by
    let away4 := Proj.awayι 𝒮 (tGen 4) (tGen_mem 4) one_pos
    have hrange : Set.range (kPt ≫ (φ.hom.left : Y ⟶ X)) ⊆ Set.range away4 := by
      rintro _ ⟨s, rfl⟩
      change φ.hom.left.base (kPt.base s) ∈ Set.range away4
      rw [Y.fromSpecResidueField_apply y₂ s, hy₂]
      exact ⟨(Spec.map (CommRingCat.ofHom e2Ring)).base default, rfl⟩
    let ψ : Spec (.of K) ⟶ Spec (.of (HomogeneousLocalization.Away 𝒮 (tGen 4))) :=
      IsOpenImmersion.lift away4 (kPt ≫ (φ.hom.left : Y ⟶ X)) hrange
    have hψ_fac : ψ ≫ away4 = kPt ≫ (φ.hom.left : Y ⟶ X) := IsOpenImmersion.lift_fac _ _ _
    let rψ : HomogeneousLocalization.Away 𝒮 (tGen 4) →+* K := (Spec.preimage ψ).hom
    have hrψ : Spec.map (CommRingCat.ofHom rψ) = ψ := Spec.map_preimage ψ
    let cHom : ℂ →+* HomogeneousLocalization.Away 𝒮 (tGen 4) :=
      (HomogeneousLocalization.fromZeroRingHom 𝒮 (Submonoid.powers (tGen 4))).comp isoS0Hom.hom
    have haway4_over : away4 ≫ (X ↘ S₀) = Spec.map (CommRingCat.ofHom cHom) := by
      dsimp only [away4, cHom]
      change Proj.awayι 𝒮 (tGen 4) (tGen_mem 4) one_pos ≫
        (Proj.toSpecZero 𝒮 ≫ Spec.map isoS0Hom) = _
      rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
      rfl
    have hrψ_c : rψ.comp cHom = rK := by
      have hs : Spec.map (CommRingCat.ofHom (rψ.comp cHom)) = Spec.map (CommRingCat.ofHom rK) := by
        rw [CommRingCat.ofHom_comp, Spec.map_comp, hrψ, ← haway4_over, ← Category.assoc, hψ_fac]
        have hcomp : (kPt ≫ (φ.hom.left : Y ⟶ X)) ≫ (X ↘ S₀) = kPt ≫ (Y ↘ S₀) :=
          (Category.assoc kPt (φ.hom.left : Y ⟶ X) (X ↘ S₀)).trans (congrArg (kPt ≫ ·) φ.hom.w)
        exact hcomp.trans hrK.symm
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective hs)
    have he2_c : e2Ring.comp cHom = RingHom.id ℂ := by
      have hs : Spec.map (CommRingCat.ofHom (e2Ring.comp cHom)) = 𝟙 S₀ := by
        rw [CommRingCat.ofHom_comp, Spec.map_comp, ← haway4_over, ← Category.assoc]
        exact e2Pt_over
      rw [← Spec.map_id (.of ℂ)] at hs
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective hs)
    let ptK : PrimeSpectrum K := (default : Spec (.of K))
    let ptC : PrimeSpectrum ℂ := (default : Spec (.of ℂ))
    have hcomap_eq : PrimeSpectrum.comap rψ ptK = PrimeSpectrum.comap e2Ring ptC := by
      apply away4.isOpenEmbedding.injective
      have hL : away4.base (PrimeSpectrum.comap rψ ptK) =
          (Spec.map (CommRingCat.ofHom rψ) ≫ away4).base ptK := rfl
      have hR : away4.base (PrimeSpectrum.comap e2Ring ptC) = e2Pt.base default := rfl
      rw [hL, hR, hrψ, hψ_fac]
      change φ.hom.left.base (kPt.base ptK) = e2Pt.base default
      rw [Y.fromSpecResidueField_apply y₂ ptK, hy₂]
    have hker : ∀ z : HomogeneousLocalization.Away 𝒮 (tGen 4), rψ z = 0 ↔ e2Ring z = 0 := by
      intro z
      have h1 : z ∈ (PrimeSpectrum.comap rψ ptK).asIdeal ↔
          z ∈ (PrimeSpectrum.comap e2Ring ptC).asIdeal := by rw [hcomap_eq]
      change rψ z ∈ ptK.asIdeal ↔ e2Ring z ∈ ptC.asIdeal at h1
      rw [Ideal.eq_bot_of_prime ptK.asIdeal, Ideal.eq_bot_of_prime ptC.asIdeal] at h1
      exact h1
    have hrψ_eq : rψ = rK.comp e2Ring := by
      refine RingHom.ext fun z => ?_
      have hsub : z = (z - cHom (e2Ring z)) + cHom (e2Ring z) :=
        (sub_add_cancel z (cHom (e2Ring z))).symm
      have hz0 : e2Ring (z - cHom (e2Ring z)) = 0 := by
        have hadd : e2Ring z = e2Ring (z - cHom (e2Ring z)) + e2Ring (cHom (e2Ring z)) :=
          (congrArg e2Ring hsub).trans (e2Ring.map_add _ _)
        have hc : e2Ring (cHom (e2Ring z)) = e2Ring z := by
          rw [← RingHom.comp_apply, he2_c, RingHom.id_apply]
        rw [hc] at hadd
        exact add_right_cancel (hadd.symm.trans (zero_add _).symm)
      have hr0 : rψ (z - cHom (e2Ring z)) = 0 := (hker _).mpr hz0
      have haddR : rψ z = rψ (z - cHom (e2Ring z)) + rψ (cHom (e2Ring z)) :=
        (congrArg rψ hsub).trans (rψ.map_add _ _)
      rw [hr0, zero_add, ← RingHom.comp_apply, hrψ_c] at haddR
      exact haddR
    rw [← hψ_fac, ← hrψ, hrψ_eq, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    rfl
  exact not_AlgGmComplete_from_residue K Y rY φ kPt hrK hkPt_phi

end MO327215Alg

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327215.main) := by
  rintro (h | h | h | h)
  · exact MO327215Alg.not_AlgGeneral h
  · exact MO327215Alg.not_AlgGmComplete h
  · exact MO327215Analytic.not_AnalyticGeneral h
  · exact MO327215Analytic.not_AnalyticGmCompact h
