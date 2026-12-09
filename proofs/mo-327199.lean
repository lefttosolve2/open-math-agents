import OMAStatements.S_mo_327199
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric

open scoped Manifold ContDiff Matrix

namespace Mo327199

lemma sym2BundleAut_ext {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {g h : OMA.S_mo_327199.Sym2BundleAut d M}
    (hb : g.base = h.base) (ha : g.act = h.act) (hi : g.invAct = h.invAct) : g = h := by
  cases g; cases h; cases hb; cases ha; cases hi; rfl

/-! ### Part 1A: Smooth 0-dimensional and 1-dimensional Lie group models -/

/-- A trivial (zero-dimensional) smooth Lie group modeled on `EuclideanSpace ℝ (Fin 0)`. -/
def ZeroLieGroup : Type := EuclideanSpace ℝ (Fin 0)

noncomputable instance instTopZeroLieGroup : TopologicalSpace ZeroLieGroup :=
  inferInstanceAs (TopologicalSpace (EuclideanSpace ℝ (Fin 0)))

instance instT2ZeroLieGroup : T2Space ZeroLieGroup :=
  inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin 0)))

instance instSecondCountableZeroLieGroup : SecondCountableTopology ZeroLieGroup :=
  inferInstanceAs (SecondCountableTopology (EuclideanSpace ℝ (Fin 0)))

noncomputable instance instChartedZeroLieGroup :
    ChartedSpace (EuclideanSpace ℝ (Fin 0)) ZeroLieGroup :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0)))

instance instIsManifoldZeroLieGroup : IsManifold (𝓡 0) ∞ ZeroLieGroup :=
  inferInstanceAs (IsManifold (𝓡 0) ∞ (EuclideanSpace ℝ (Fin 0)))

instance instSubsingletonZeroLieGroup : Subsingleton ZeroLieGroup :=
  inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))

noncomputable instance instGroupZeroLieGroup : Group ZeroLieGroup where
  one := (0 : EuclideanSpace ℝ (Fin 0))
  mul _ _ := (0 : EuclideanSpace ℝ (Fin 0))
  inv _ := (0 : EuclideanSpace ℝ (Fin 0))
  mul_assoc _ _ _ := Subsingleton.elim _ _
  one_mul _ := Subsingleton.elim _ _
  mul_one _ := Subsingleton.elim _ _
  inv_mul_cancel _ := Subsingleton.elim _ _

instance instLieGroupZeroLieGroup : LieGroup (𝓡 0) ∞ ZeroLieGroup where
  contMDiff_mul := contMDiff_const
  contMDiff_inv := contMDiff_const

/-- Every subsingleton topological group is topologically isomorphic to `ZeroLieGroup`. -/
noncomputable def subsingletonToZeroLieGroup (G : Type) [Group G] [TopologicalSpace G]
    [Subsingleton G] : G ≃ₜ* ZeroLieGroup where
  toFun _ := 1
  invFun _ := 1
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_mul' _ _ := (mul_one 1).symm
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- The 1-dimensional smooth Lie group `ℝˣ` realized as the open subset `{v ∈ ℝ^1 | v 0 ≠ 0}`. -/
def OneLieOpen : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{v : EuclideanSpace ℝ (Fin 1) | v 0 ≠ 0},
    isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous⟩

abbrev OneLieGroup : Type := OneLieOpen

noncomputable instance instGroupOneLieGroup : Group OneLieGroup where
  one := ⟨WithLp.equiv 2 (Fin 1 → ℝ) |>.symm (fun _ => 1), one_ne_zero⟩
  mul a b := ⟨WithLp.equiv 2 (Fin 1 → ℝ) |>.symm (fun _ => a.1 0 * b.1 0), mul_ne_zero a.2 b.2⟩
  inv a := ⟨WithLp.equiv 2 (Fin 1 → ℝ) |>.symm (fun _ => (a.1 0)⁻¹), inv_ne_zero a.2⟩
  mul_assoc a b c := Subtype.ext (by ext i; fin_cases i; exact mul_assoc (a.1 0) (b.1 0) (c.1 0))
  one_mul a := Subtype.ext (by ext i; fin_cases i; exact one_mul (a.1 0))
  mul_one a := Subtype.ext (by ext i; fin_cases i; exact mul_one (a.1 0))
  inv_mul_cancel a := Subtype.ext (by ext i; fin_cases i; exact inv_mul_cancel₀ a.2)

lemma contMDiff_oneLieGroup_val :
    ContMDiff (𝓡 1) (𝓡 1) ∞ (Subtype.val : OneLieGroup → EuclideanSpace ℝ (Fin 1)) :=
  contMDiff_subtype_val

lemma isManifold_oneLieGroup : IsManifold (𝓡 1) ∞ OneLieGroup :=
  inferInstance

lemma lieGroup_oneLieGroup : LieGroup (𝓡 1) ∞ OneLieGroup where
  contMDiff_mul := by
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    let emb1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ)
    have hf1 : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
        (fun q : OneLieGroup × OneLieGroup => q.1.1 0) :=
      p0.contDiff.contMDiff.comp (contMDiff_subtype_val.comp contMDiff_fst)
    have hf2 : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
        (fun q : OneLieGroup × OneLieGroup => q.2.1 0) :=
      p0.contDiff.contMDiff.comp (contMDiff_subtype_val.comp contMDiff_snd)
    have hmul : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
        (fun q : OneLieGroup × OneLieGroup => q.1.1 0 * q.2.1 0) :=
      contDiff_mul.contMDiff.comp (hf1.prodMk_space hf2)
    have hval : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞
        (fun q : OneLieGroup × OneLieGroup => emb1 (q.1.1 0 * q.2.1 0)) :=
      emb1.contDiff.contMDiff.comp hmul
    exact (ContMDiff.subtypeVal_comp_iff OneLieOpen (fun q : OneLieGroup × OneLieGroup => q.1 * q.2)).mp hval
  contMDiff_inv := by
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    let emb1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ)
    have hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun a : OneLieGroup => a.1 0) :=
      p0.contDiff.contMDiff.comp contMDiff_subtype_val
    have hinv : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun a : OneLieGroup => (a.1 0)⁻¹) :=
      fun a => (contDiffAt_inv ℝ a.2).contMDiffAt.comp a (hf a)
    have hval : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun a : OneLieGroup => emb1 (a.1 0)⁻¹) :=
      emb1.contDiff.contMDiff.comp hinv
    exact (ContMDiff.subtypeVal_comp_iff OneLieOpen (fun a : OneLieGroup => a⁻¹)).mp hval

/-- Topological group isomorphism `ℝˣ ≃ₜ* OneLieGroup`. -/
noncomputable def realUnitsToOneLieGroup : ℝˣ ≃ₜ* OneLieGroup where
  toFun u := ⟨(WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => (u : ℝ)), Units.ne_zero u⟩
  invFun a := Units.mk0 (a.1 0) a.2
  left_inv u := Units.ext rfl
  right_inv a := Subtype.ext (by ext i; fin_cases i; rfl)
  map_mul' _ _ := Subtype.ext (by ext i; fin_cases i; rfl)
  continuous_toFun :=
    Continuous.subtype_mk
      ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
        (continuous_pi fun _ => Units.continuous_val)) _
  continuous_invFun := by
    have hc : Continuous (fun a : OneLieGroup => a.1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_subtype_val
    refine Units.isInducing_embedProduct.continuous_iff.mpr ?_
    refine Continuous.prodMk hc ?_
    have hinv : Continuous (fun a : OneLieGroup => (a.1 0)⁻¹) :=
      continuous_iff_continuousAt.mpr fun a => hc.continuousAt.inv₀ a.2
    exact MulOpposite.continuous_op.comp hinv

/-! ### Part 1B: Smooth matrix determinant and inverse on `GL_d(ℝ)` -/

lemma contDiffOn_matrix_det {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → Matrix (Fin d) (Fin d) ℝ} {s : Set E}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) s) :
    ContDiffOn ℝ ∞ (fun y => (G y).det) s := by
  have hsum : (fun y => (G y).det) = fun y =>
      ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, G y (σ i) i := by
    ext y; simp [Matrix.det_apply, Units.smul_def]
  rw [hsum]
  exact ContDiffOn.sum fun σ _ =>
    contDiffOn_const.mul (by
      have hpr : ∀ t : Finset (Fin d), ContDiffOn ℝ ∞ (fun x => ∏ i ∈ t, G x (σ i) i) s := by
        intro t; classical induction t using Finset.induction_on with
        | empty => simpa using contDiffOn_const
        | insert a t hat ih =>
          simpa only [Finset.prod_insert hat] using (hG (σ a) a).mul ih
      exact hpr Finset.univ)

lemma contDiffOn_matrix_inv_entry {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → Matrix (Fin d) (Fin d) ℝ} {s : Set E}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) s)
    (hdet : ∀ y ∈ s, (G y).det ≠ 0) (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun y => (G y)⁻¹ i j) s := by
  have hadj : ContDiffOn ℝ ∞ (fun y => (G y).adjugate i j) s := by
    have hfn : (fun y => (G y).adjugate i j) =
        fun y => (Matrix.updateRow (G y) j (Pi.single i 1)).det := by
      ext y; exact Matrix.adjugate_apply (G y) i j
    rw [hfn]
    refine contDiffOn_matrix_det fun p q => ?_
    by_cases hp : p = j
    · subst hp; simpa [Matrix.updateRow_self] using contDiffOn_const
    · simpa [Matrix.updateRow_ne hp] using hG p q
  have hinv_det : ContDiffOn ℝ ∞ (fun y => ((G y).det)⁻¹) s :=
    (contDiffOn_matrix_det hG).inv hdet
  refine (hinv_det.mul hadj).congr fun y hy => ?_
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']

/-! ### Part 1C: Elementary symmetric-matrix homothety theorem -/

/-- The local conformal Christoffel coefficient for `exp(2 * (y_a - y0_a)) • A`. -/
noncomputable def confGamma {d : ℕ} (A Ainv : Matrix (Fin d) (Fin d) ℝ)
    (a i j l : Fin d) : ℝ :=
  (if i = a then if l = j then 1 else 0 else 0) +
    (if j = a then if l = i then 1 else 0 else 0) -
    Ainv l a * A i j

/-- If `B` is symmetric and satisfies the conformal metric-compatibility identity against
`A = P * P` (with `P` symmetric, `P * Q = Q * P = 1`, `Q` symmetric), then `B = c • A`. -/
lemma symm_eq_smul_sq {d : ℕ} (hd : 1 ≤ d)
    {P Q B : Matrix (Fin d) (Fin d) ℝ}
    (_hPs : P.IsSymm) (hQs : Q.IsSymm) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hBs : B.IsSymm)
    (hcompat : ∀ a i j k : Fin d,
      2 * (if i = a then B j k else 0) =
        (∑ l : Fin d, confGamma (P * P) (Q * Q) a i j l * B l k) +
        (∑ l : Fin d, confGamma (P * P) (Q * Q) a i k l * B j l)) :
    ∃ c : ℝ, B = c • (P * P) := by
  -- Simplified identity after cancelling `2 * δ_{ia} B_{jk}`:
  have hred : ∀ a i j k : Fin d,
      (if j = a then B i k else 0) + (if k = a then B i j else 0) =
        (P * P) i j * (B * (Q * Q)) k a + (P * P) i k * (B * (Q * Q)) j a := by
    intro a i j k
    have hc := hcompat a i j k
    have hs1 : ∑ l : Fin d, confGamma (P * P) (Q * Q) a i j l * B l k =
        (if i = a then B j k else 0) + (if j = a then B i k else 0) -
          (P * P) i j * (B * (Q * Q)) k a := by
      simp only [confGamma, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have t1 : (∑ l : Fin d, (if i = a then if l = j then (1 : ℝ) else 0 else 0) * B l k) =
          if i = a then B j k else 0 := by
        by_cases h : i = a <;> simp [h]
      have t2 : (∑ l : Fin d, (if j = a then if l = i then (1 : ℝ) else 0 else 0) * B l k) =
          if j = a then B i k else 0 := by
        by_cases h : j = a <;> simp [h]
      have t3 : (∑ l : Fin d, (Q * Q) l a * (P * P) i j * B l k) =
          (P * P) i j * (B * (Q * Q)) k a := by
        change _ = (P * P) i j * ∑ l : Fin d, B k l * (Q * Q) l a
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hBs.apply l k]; ring
      rw [t1, t2, t3]
    have hs2 : ∑ l : Fin d, confGamma (P * P) (Q * Q) a i k l * B j l =
        (if i = a then B j k else 0) + (if k = a then B i j else 0) -
          (P * P) i k * (B * (Q * Q)) j a := by
      simp only [confGamma, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have t1 : (∑ l : Fin d, (if i = a then if l = k then (1 : ℝ) else 0 else 0) * B j l) =
          if i = a then B j k else 0 := by
        by_cases h : i = a <;> simp [h]
      have t2 : (∑ l : Fin d, (if k = a then if l = i then (1 : ℝ) else 0 else 0) * B j l) =
          if k = a then B i j else 0 := by
        by_cases h : k = a
        · subst h; simp [hBs.apply j i]
        · simp [h]
      have t3 : (∑ l : Fin d, (Q * Q) l a * (P * P) i k * B j l) =
          (P * P) i k * (B * (Q * Q)) j a := by
        change _ = (P * P) i k * ∑ l : Fin d, B j l * (Q * Q) l a
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [t1, t2, t3]
    rw [hs1, hs2] at hc
    linarith
  -- Conjugate into `B' = Q * B * Q`!
  let B' : Matrix (Fin d) (Fin d) ℝ := Q * B * Q
  have hB's : B'.IsSymm := by
    change (Q * B * Q)ᵀ = Q * B * Q
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hQs.eq, hBs.eq, Matrix.mul_assoc]
  have hB'_id : ∀ s p q r : Fin d,
      (if q = s then B' p r else 0) + (if r = s then B' p q else 0) =
        (if p = q then B' r s else 0) + (if p = r then B' q s else 0) := by
    intro s p q r
    have hsum : (∑ a, P a s * ∑ i, Q p i * ∑ j, Q q j * ∑ k, Q r k *
          ((if j = a then B i k else 0) + (if k = a then B i j else 0))) =
        ∑ a, P a s * ∑ i, Q p i * ∑ j, Q q j * ∑ k, Q r k *
          ((P * P) i j * (B * (Q * Q)) k a + (P * P) i k * (B * (Q * Q)) j a) := by
      simp only [hred]
    have q_entry : ∀ u v : Fin d, ∑ x : Fin d, Q u x * P x v = if u = v then 1 else 0 :=
      fun u v => by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hQP u) v
    have lhs : (∑ a, P a s * ∑ i, Q p i * ∑ j, Q q j * ∑ k, Q r k *
        ((if j = a then B i k else 0) + (if k = a then B i j else 0))) =
        (if q = s then B' p r else 0) + (if r = s then B' p q else 0) := by
      have b'_apply : ∀ u v : Fin d, B' u v = ∑ i, Q u i * ∑ k, B i k * Q v k := by
        intro u v
        simp only [B', Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
        rw [hQs.apply i v]; ring
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · have : ∀ a, (P a s * ∑ i, Q p i * ∑ j, Q q j * ∑ k, Q r k * if j = a then B i k else 0) =
            (Q q a * P a s) * B' p r := fun a => by
          rw [b'_apply p r]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single a
            (fun j _ hja => Finset.sum_eq_zero fun k _ => by simp [hja])
            (fun ha => (ha (Finset.mem_univ a)).elim)]
          exact Finset.sum_congr rfl fun k _ => by simp only [↓reduceIte]; ring
        simp only [this, ← Finset.sum_mul, q_entry q s, ite_mul, one_mul, zero_mul]
      · have : ∀ a, (P a s * ∑ i, Q p i * ∑ j, Q q j * ∑ k, Q r k * if k = a then B i j else 0) =
            (Q r a * P a s) * B' p q := fun a => by
          rw [b'_apply p q]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single a
            (fun k _ hka => by simp [hka]) (fun ha => (ha (Finset.mem_univ a)).elim)]
          simp only [↓reduceIte]; ring
        simp only [this, ← Finset.sum_mul, q_entry r s, ite_mul, one_mul, zero_mul]
    have qppq : ∀ u v : Fin d, (Q * (P * P) * Q) u v = if u = v then 1 else 0 := fun u v => by
      have : Q * (P * P) * Q = 1 := by
        calc Q * (P * P) * Q = (Q * P) * (P * Q) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hQP, hPQ, mul_one]
      rw [this, Matrix.one_apply]
    have qbqqp : ∀ u v : Fin d, (Q * (B * (Q * Q)) * P) u v = B' u v := fun u v => by
      have : Q * (B * (Q * Q)) * P = B' := by
        calc Q * (B * (Q * Q)) * P = Q * B * Q * (Q * P) := by simp only [Matrix.mul_assoc]
          _ = B' := by rw [hQP, Matrix.mul_one]
      rw [this]
    have m3 : ∀ (X : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d),
        (Q * X * Q) u v = ∑ i, ∑ j, Q u i * Q v j * X i j := fun X u v => by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hQs.apply v j]; ring
    have m3p : ∀ (X : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d),
        (Q * X * P) u v = ∑ k, ∑ a, Q u k * P a v * X k a := fun X u v => by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
    have rhs : (∑ a, P a s * ∑ i, Q p i * ∑ j, Q q j * ∑ k, Q r k *
        ((P * P) i j * (B * (Q * Q)) k a + (P * P) i k * (B * (Q * Q)) j a)) =
        (if p = q then B' r s else 0) + (if p = r then B' q s else 0) := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [show (if p = q then B' r s else 0) =
            (Q * (P * P) * Q) p q * (Q * (B * (Q * Q)) * P) r s by
            rw [qppq, qbqqp, ite_mul, one_mul, zero_mul],
          m3, m3p, Finset.sum_mul]
        simp only [Finset.mul_sum]
        calc (∑ a, ∑ i, ∑ j, ∑ k,
                P a s * (Q p i * (Q q j * (Q r k * ((P * P) i j * (B * (Q * Q)) k a)))))
            = ∑ i, ∑ j, ∑ k, ∑ a,
                P a s * (Q p i * (Q q j * (Q r k * ((P * P) i j * (B * (Q * Q)) k a)))) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ i, ∑ k, ∑ a, ∑ j,
                (Q p i * Q q j * (P * P) i j) * (Q r k * P a s * (B * (Q * Q)) k a) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
          _ = _ := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
                Finset.sum_congr rfl fun a _ => (Finset.sum_mul ..).symm
      · rw [show (if p = r then B' q s else 0) =
            (Q * (P * P) * Q) p r * (Q * (B * (Q * Q)) * P) q s by
            rw [qppq, qbqqp, ite_mul, one_mul, zero_mul],
          m3, m3p, Finset.sum_mul]
        simp only [Finset.mul_sum]
        calc (∑ a, ∑ i, ∑ j, ∑ k,
                P a s * (Q p i * (Q q j * (Q r k * ((P * P) i k * (B * (Q * Q)) j a)))))
            = ∑ i, ∑ j, ∑ a, ∑ k,
                (Q p i * Q r k * (P * P) i k) * (Q q j * P a s * (B * (Q * Q)) j a) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun k _ => by ring
          _ = _ := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun a _ => (Finset.sum_mul ..).symm
    exact (lhs.symm.trans hsum).trans rhs
  let i0 : Fin d := ⟨0, hd⟩
  refine ⟨B' i0 i0, ?_⟩
  have hB'_eq : B' = B' i0 i0 • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext p s
    by_cases hps : p = s
    · subst hps
      have h1 := hB'_id p i0 p p
      by_cases hip : i0 = p
      · subst hip; simp
      · have h3 := hB'_id i0 p i0 p
        have hpi : p ≠ i0 := Ne.symm hip
        simp only [↓reduceIte, if_neg hpi, add_zero, zero_add] at h3
        simpa using h3
    · have h1 := hB'_id s p s s
      simp only [↓reduceIte, if_neg hps, add_zero] at h1
      have : B' p s = 0 := by linarith
      simp [Matrix.one_apply_ne hps, this]
  calc B = (P * Q) * B * (Q * P) := by rw [hPQ, hQP, Matrix.one_mul, Matrix.mul_one]
    _ = P * B' * P := by simp only [B', Matrix.mul_assoc]
    _ = B' i0 i0 • (P * P) := by
        rw [hB'_eq]; simp

/-- Full symmetric-matrix rigidity: any linear operator `L` on `d × d` matrices (`d ≥ 1`) mapping
symmetric matrices to symmetric matrices and satisfying the conformal Levi-Civita compatibility
identity on every `A = P * P` (for invertible symmetric `P`) acts as a single scalar `c • S` on all
symmetric matrices `S`. -/
lemma sym_linear_eq_smul {d : ℕ} (hd : 1 ≤ d)
    (L : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ)
    (hsym : ∀ S : Matrix (Fin d) (Fin d) ℝ, S.IsSymm → (L S).IsSymm)
    (hcompat : ∀ (P Q : Matrix (Fin d) (Fin d) ℝ),
      P.IsSymm → Q.IsSymm → P * Q = 1 → Q * P = 1 →
      ∀ a i j k : Fin d,
        2 * (if i = a then L (P * P) j k else 0) =
          (∑ l : Fin d, confGamma (P * P) (Q * Q) a i j l * L (P * P) l k) +
          (∑ l : Fin d, confGamma (P * P) (Q * Q) a i k l * L (P * P) j l)) :
    ∃ c : ℝ, ∀ S : Matrix (Fin d) (Fin d) ℝ, S.IsSymm → L S = c • S := by
  have hsq : ∀ (P Q : Matrix (Fin d) (Fin d) ℝ),
      P.IsSymm → Q.IsSymm → P * Q = 1 → Q * P = 1 → ∃ c : ℝ, L (P * P) = c • (P * P) :=
    fun P Q hP hQ hPQ hQP =>
      symm_eq_smul_sq hd hP hQ hPQ hQP (hsym (P * P) (by
        change (P * P)ᵀ = P * P; rw [Matrix.transpose_mul, hP.eq]))
        (hcompat P Q hP hQ hPQ hQP)
  obtain ⟨c0, hc0⟩ := hsq 1 1 Matrix.isSymm_one Matrix.isSymm_one (mul_one 1) (mul_one 1)
  rw [mul_one] at hc0
  refine ⟨c0, ?_⟩
  rcases eq_or_lt_of_le hd with hd1 | hd2
  · -- Case `d = 1`: every `1 × 1` matrix is a scalar multiple of `1`.
    intro S _
    have hS : S = S ⟨0, hd⟩ ⟨0, hd⟩ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j
      have hi : i = ⟨0, hd⟩ := Fin.ext (by omega)
      have hj : j = ⟨0, hd⟩ := Fin.ext (by omega)
      subst hi; subst hj; simp
    rw [hS, map_smul, hc0, smul_comm]
  · -- Case `d ≥ 2`: rank-1 perturbations `P = 1 + t • vecMulVec u u` for `t = 1, 2`.
    have hrank1 : ∀ u : Fin d → ℝ, L (Matrix.vecMulVec u u) = c0 • Matrix.vecMulVec u u := by
      intro u
      let U : Matrix (Fin d) (Fin d) ℝ := Matrix.vecMulVec u u
      let nu : ℝ := ∑ i : Fin d, u i * u i
      have hnu_nn : 0 ≤ nu := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
      have hUs : U.IsSymm := by ext i j; simp [U, Matrix.vecMulVec_apply, mul_comm]
      have hUU : U * U = nu • U := by
        ext i j
        simp only [U, nu, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
      have hstep : ∀ t : ℝ, 0 < t → ∃ ct : ℝ,
          L (1 + (2 * t + t ^ 2 * nu) • U) = ct • (1 + (2 * t + t ^ 2 * nu) • U) := by
        intro t ht
        have hden : 0 < 1 + t * nu := by nlinarith
        let s : ℝ := t / (1 + t * nu)
        let P : Matrix (Fin d) (Fin d) ℝ := 1 + t • U
        let Q : Matrix (Fin d) (Fin d) ℝ := 1 - s • U
        have hPs : P.IsSymm := Matrix.isSymm_one.add (hUs.smul t)
        have hQs : Q.IsSymm := Matrix.isSymm_one.sub (hUs.smul s)
        have hts : t - s - t * s * nu = 0 := by
          dsimp only [s]; field_simp [hden.ne']; ring
        have hPQ : P * Q = 1 := by
          dsimp only [P, Q]
          rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul, hUU, smul_smul]
          ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          have : (t - s - t * s * nu) * U i j = 0 := by rw [hts, zero_mul]
          linarith
        have hQP : Q * P = 1 := by
          dsimp only [P, Q]
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul, hUU, smul_smul]
          ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          have : (t - s - t * s * nu) * U i j = 0 := by rw [hts, zero_mul]
          linarith
        have hPP : P * P = 1 + (2 * t + t ^ 2 * nu) • U := by
          dsimp only [P]
          rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul, hUU, smul_smul]
          ext i j
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        obtain ⟨ct, hct⟩ := hsq P Q hPs hQs hPQ hQP
        rw [hPP] at hct
        exact ⟨ct, hct⟩
      by_cases hu : ∀ i : Fin d, u i = 0
      · have hU0 : U = 0 := by ext i j; simp [U, Matrix.vecMulVec_apply, hu i]
        change L U = c0 • U; rw [hU0, map_zero, smul_zero]
      · push Not at hu
        obtain ⟨i0, hi0⟩ := hu
        let j0 : Fin d := if i0.1 = 0 then ⟨1, hd2⟩ else ⟨0, hd⟩
        have hij : i0 ≠ j0 := by
          intro heq
          have hv := congrArg Fin.val heq
          by_cases h0 : i0.1 = 0 <;> simp [j0, h0] at hv
        let a1 : ℝ := 2 * 1 + 1 ^ 2 * nu
        let a2 : ℝ := 2 * 2 + 2 ^ 2 * nu
        have ha1 : 0 < a1 := by dsimp only [a1]; linarith
        have ha2 : 0 < a2 := by dsimp only [a2]; linarith
        have hda : a1 ≠ a2 := by dsimp only [a1, a2]; linarith
        obtain ⟨c1, hc1⟩ := hstep 1 one_pos
        obtain ⟨c2, hc2⟩ := hstep 2 two_pos
        change L (1 + a1 • U) = c1 • (1 + a1 • U) at hc1
        change L (1 + a2 • U) = c2 • (1 + a2 • U) at hc2
        rw [map_add, map_smul, hc0, smul_add, smul_smul] at hc1 hc2
        have helim : ∀ p q : Fin d,
            (a2 * (c1 - c0) - a1 * (c2 - c0)) * (1 : Matrix (Fin d) (Fin d) ℝ) p q +
              a1 * a2 * (c1 - c2) * U p q = 0 := by
          intro p q
          have e1 := congrFun (congrFun hc1 p) q
          have e2 := congrFun (congrFun hc2 p) q
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2
          nlinarith
        have hc12 : c1 = c2 := by
          by_cases huj : u j0 = 0
          · have ej := helim j0 j0
            simp only [Matrix.one_apply_eq, U, Matrix.vecMulVec_apply, huj, mul_zero, add_zero,
              mul_one] at ej
            have ei := helim i0 i0
            simp only [Matrix.one_apply_eq, U, Matrix.vecMulVec_apply, mul_one, ej, zero_add] at ei
            have hnz : a1 * a2 * (u i0 * u i0) ≠ 0 :=
              mul_ne_zero (mul_ne_zero ha1.ne' ha2.ne') (mul_self_ne_zero.mpr hi0)
            have : c1 - c2 = 0 := by
              apply mul_right_cancel₀ hnz; linarith
            linarith
          · have eij := helim i0 j0
            simp only [Matrix.one_apply_ne hij, U, Matrix.vecMulVec_apply, mul_zero, zero_add] at eij
            have hnz : a1 * a2 * (u i0 * u j0) ≠ 0 :=
              mul_ne_zero (mul_ne_zero ha1.ne' ha2.ne') (mul_ne_zero hi0 huj)
            have : c1 - c2 = 0 := by apply mul_right_cancel₀ hnz; linarith
            linarith
        subst hc12
        have hc10 : c1 = c0 := by
          have ei := helim i0 i0
          simp only [sub_self, mul_zero, zero_mul, add_zero, Matrix.one_apply_eq, mul_one] at ei
          have : (a2 - a1) * (c1 - c0) = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · exact absurd (by linarith : a1 = a2) hda
          · linarith
        subst hc10
        ext p q
        have epq := congrFun (congrFun hc1 p) q
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at epq ⊢
        apply mul_left_cancel₀ ha1.ne'
        linarith
    -- Polarization of arbitrary symmetric `S` into `vecMulVec` terms!
    intro S hS
    let e : Fin d → Fin d → ℝ := fun i => Pi.single i 1
    have hdiag : ∀ i : Fin d, L (Matrix.vecMulVec (e i) (e i)) =
        c0 • Matrix.vecMulVec (e i) (e i) := fun i => hrank1 (e i)
    have hpair : ∀ i j : Fin d,
        L (Matrix.vecMulVec (e i) (e j) + Matrix.vecMulVec (e j) (e i)) =
          c0 • (Matrix.vecMulVec (e i) (e j) + Matrix.vecMulVec (e j) (e i)) := by
      intro i j
      have hdecomp : Matrix.vecMulVec (e i) (e j) + Matrix.vecMulVec (e j) (e i) =
          Matrix.vecMulVec (e i + e j) (e i + e j) -
            Matrix.vecMulVec (e i) (e i) - Matrix.vecMulVec (e j) (e j) := by
        ext p q; simp [Matrix.vecMulVec_apply]; ring
      rw [hdecomp, map_sub, map_sub, hrank1, hdiag, hdiag, smul_sub, smul_sub]
    have hS_decomp : (2 : ℝ) • S =
        ∑ i : Fin d, ∑ j : Fin d,
          S i j • (Matrix.vecMulVec (e i) (e j) + Matrix.vecMulVec (e j) (e i)) := by
      ext p q
      simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
        e, Pi.single_apply, smul_eq_mul]
      have s1 : (∑ i : Fin d, ∑ j : Fin d,
          S i j * ((if p = i then (1 : ℝ) else 0) * if q = j then 1 else 0)) = S p q := by
        simp [mul_ite]
      have s2 : (∑ i : Fin d, ∑ j : Fin d,
          S i j * ((if p = j then (1 : ℝ) else 0) * if q = i then 1 else 0)) = S q p := by
        simp [mul_ite]
      simp only [mul_add, Finset.sum_add_distrib, s1, s2]
      rw [hS.apply q p]; ring
    have h2 : (2 : ℝ) • L S = (2 : ℝ) • (c0 • S) := by
      rw [← map_smul, hS_decomp, map_sum]
      simp only [map_sum, map_smul, hpair, smul_comm _ c0, ← Finset.smul_sum]
      rw [← hS_decomp, smul_comm]
    exact smul_right_injective _ (two_ne_zero' ℝ) h2

abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

noncomputable def eucBasis (d : ℕ) (i : Fin d) : Euc d :=
  EuclideanSpace.single i (1 : ℝ)

/-- Coerce a tangent vector of the model space `Euc d` to `Euc d`. -/
abbrev toEuc {d : ℕ} {y : Euc d} (v : TangentSpace (𝓡 d) y) : Euc d := v

lemma euc_eq_sum_basis {d : ℕ} (v : Euc d) :
    v = ∑ i : Fin d, v i • eucBasis d i := by
  ext j; simp [eucBasis, Pi.single_apply]

/-! ### Part 2A: Chart bumps and local coordinate vector fields -/

lemma sigmaCompact_of_secondCountable (d : ℕ) (M : Type) [TopologicalSpace M]
    [SecondCountableTopology M] [ChartedSpace (Euc d) M] :
    SigmaCompactSpace M := by
  have _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc d) M
  infer_instance

/-- A local chart ball package around `p ∈ V` (`V` open) with two nested cutoff functions:
`chi` equals `1` on `e.symm '' ball (e p) r` and vanishes outside `e.symm '' ball (e p) (2*r)`,
while `psi` equals `1` on `e.symm '' ball (e p) (2*r)` and vanishes outside
`e.symm '' ball (e p) (3*r) ⊆ V ∩ e.source`. -/
structure ChartBall (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Euc d) M] [IsManifold (𝓡 d) ∞ M] (p : M) where
  r : ℝ
  hr : 0 < r
  sub_target : Metric.closedBall (chartAt (Euc d) p p) (3 * r) ⊆ (chartAt (Euc d) p).target
  sub_source : (chartAt (Euc d) p).symm '' Metric.closedBall (chartAt (Euc d) p p) (3 * r) ⊆
    (chartAt (Euc d) p).source
  chi : ContMDiffMap (𝓡 d) 𝓘(ℝ, ℝ) M ℝ ∞
  chi_bounds : ∀ x, 0 ≤ chi x ∧ chi x ≤ 1
  chi_one : ∀ x ∈ (chartAt (Euc d) p).symm '' Metric.ball (chartAt (Euc d) p p) r, chi x = 1
  chi_zero : ∀ x, x ∉ (chartAt (Euc d) p).symm '' Metric.ball (chartAt (Euc d) p p) (2 * r) →
    chi x = 0

namespace ChartBall

variable {d : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (Euc d) M] [IsManifold (𝓡 d) ∞ M] {p : M}

def e (_B : ChartBall d M p) : OpenPartialHomeomorph M (Euc d) :=
  chartAt (Euc d) p

def ball1 (B : ChartBall d M p) : Set (Euc d) :=
  Metric.ball (B.e p) B.r

def ball2 (B : ChartBall d M p) : Set (Euc d) :=
  Metric.ball (B.e p) (2 * B.r)

def ball3 (B : ChartBall d M p) : Set (Euc d) :=
  Metric.ball (B.e p) (3 * B.r)

def U1 (B : ChartBall d M p) : Set M :=
  B.e.symm '' B.ball1

def U2 (B : ChartBall d M p) : Set M :=
  B.e.symm '' B.ball2

def U3 (B : ChartBall d M p) : Set M :=
  B.e.symm '' B.ball3

lemma ball1_sub_target (B : ChartBall d M p) : B.ball1 ⊆ B.e.target := fun _ hy =>
  B.sub_target (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [B.hr]) hy))

lemma ball2_sub_target (B : ChartBall d M p) : B.ball2 ⊆ B.e.target := fun _ hy =>
  B.sub_target (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [B.hr]) hy))

lemma ball3_sub_target (B : ChartBall d M p) : B.ball3 ⊆ B.e.target := fun _ hy =>
  B.sub_target (Metric.ball_subset_closedBall hy)

lemma U1_sub_U2 (B : ChartBall d M p) : B.U1 ⊆ B.U2 :=
  Set.image_mono (Metric.ball_subset_ball (by linarith [B.hr]))

lemma U2_sub_U3 (B : ChartBall d M p) : B.U2 ⊆ B.U3 :=
  Set.image_mono (Metric.ball_subset_ball (by linarith [B.hr]))

lemma U3_sub_source (B : ChartBall d M p) : B.U3 ⊆ B.e.source :=
  (Set.image_mono Metric.ball_subset_closedBall).trans B.sub_source

lemma U2_sub_source (B : ChartBall d M p) : B.U2 ⊆ B.e.source :=
  B.U2_sub_U3.trans B.U3_sub_source

lemma U1_sub_source (B : ChartBall d M p) : B.U1 ⊆ B.e.source :=
  B.U1_sub_U2.trans B.U2_sub_source

lemma isOpen_U1 (B : ChartBall d M p) : IsOpen B.U1 := by
  have heq : B.U1 = B.e.source ∩ B.e ⁻¹' B.ball1 := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨B.e.map_target (B.ball1_sub_target hy),
        by simpa [B.e.right_inv (B.ball1_sub_target hy)] using hy⟩
    · rintro ⟨hx, hxb⟩
      exact ⟨B.e x, hxb, B.e.left_inv hx⟩
  rw [heq]
  exact B.e.continuousOn.isOpen_inter_preimage B.e.open_source Metric.isOpen_ball

lemma isOpen_U2 (B : ChartBall d M p) : IsOpen B.U2 := by
  have heq : B.U2 = B.e.source ∩ B.e ⁻¹' B.ball2 := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨B.e.map_target (B.ball2_sub_target hy),
        by simpa [B.e.right_inv (B.ball2_sub_target hy)] using hy⟩
    · rintro ⟨hx, hxb⟩
      exact ⟨B.e x, hxb, B.e.left_inv hx⟩
  rw [heq]
  exact B.e.continuousOn.isOpen_inter_preimage B.e.open_source Metric.isOpen_ball

lemma isOpen_U3 (B : ChartBall d M p) : IsOpen B.U3 := by
  have heq : B.U3 = B.e.source ∩ B.e ⁻¹' B.ball3 := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨B.e.map_target (B.ball3_sub_target hy),
        by simpa [B.e.right_inv (B.ball3_sub_target hy)] using hy⟩
    · rintro ⟨hx, hxb⟩
      exact ⟨B.e x, hxb, B.e.left_inv hx⟩
  rw [heq]
  exact B.e.continuousOn.isOpen_inter_preimage B.e.open_source Metric.isOpen_ball

lemma center_mem_U1 (B : ChartBall d M p) : p ∈ B.U1 :=
  ⟨B.e p, Metric.mem_ball_self B.hr, B.e.left_inv (mem_chart_source (Euc d) p)⟩

lemma symm_mem_U1 (B : ChartBall d M p) {y : Euc d} (hy : y ∈ B.ball1) : B.e.symm y ∈ B.U1 :=
  ⟨y, hy, rfl⟩

lemma map_mem_ball1 (B : ChartBall d M p) {x : M} (hx : x ∈ B.U1) : B.e x ∈ B.ball1 := by
  rcases hx with ⟨y, hy, rfl⟩
  rwa [B.e.right_inv (B.ball1_sub_target hy)]

lemma chi_zero_on_compl_closure (B : ChartBall d M p) :
    ∀ x ∈ (B.e.symm '' Metric.closedBall (B.e p) (2 * B.r))ᶜ, B.chi x = 0 :=
  fun x hx => B.chi_zero x fun h => hx (Set.image_mono Metric.ball_subset_closedBall h)

lemma isOpen_compl_cball2 [T2Space M] (B : ChartBall d M p) :
    IsOpen (B.e.symm '' Metric.closedBall (B.e p) (2 * B.r))ᶜ :=
  ((isCompact_closedBall (B.e p) (2 * B.r)).image_of_continuousOn
    (B.e.continuousOn_symm.mono
      ((Metric.closedBall_subset_closedBall (by linarith [B.hr])).trans B.sub_target))).isClosed.isOpen_compl

lemma cball2_sub_U3 (B : ChartBall d M p) :
    B.e.symm '' Metric.closedBall (B.e p) (2 * B.r) ⊆ B.U3 :=
  Set.image_mono (Metric.closedBall_subset_ball (by linarith [B.hr]))

/-- Existence of a `ChartBall` around any `p ∈ V` (`V` open) with `U3 ⊆ V`. -/
lemma exists_sub [T2Space M] [SecondCountableTopology M] (p : M) {V : Set M} (hV : IsOpen V) (hp : p ∈ V) :
    ∃ B : ChartBall d M p, B.U3 ⊆ V := by
  have _ : SigmaCompactSpace M := sigmaCompact_of_secondCountable d M
  let e := chartAt (Euc d) p
  have hW : IsOpen (e.target ∩ e.symm ⁻¹' (V ∩ e.source)) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target (hV.inter e.open_source)
  have hpW : e p ∈ e.target ∩ e.symm ⁻¹' (V ∩ e.source) :=
    ⟨mem_chart_target (Euc d) p, by
      simp only [Set.mem_preimage, e.left_inv (mem_chart_source (Euc d) p)]
      exact ⟨hp, mem_chart_source (Euc d) p⟩⟩
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp hW (e p) hpW
  let r : ℝ := R / 4
  have hr : 0 < r := by dsimp only [r]; linarith
  have hc3 : Metric.closedBall (e p) (3 * r) ⊆ e.target ∩ e.symm ⁻¹' (V ∩ e.source) :=
    (Metric.closedBall_subset_ball (by dsimp only [r]; linarith)).trans hRsub
  have hsub_t : Metric.closedBall (e p) (3 * r) ⊆ e.target := fun _ hy => (hc3 hy).1
  have hsub_s : e.symm '' Metric.closedBall (e p) (3 * r) ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩; exact (hc3 hy).2.2
  have hsub_V : e.symm '' Metric.closedBall (e p) (3 * r) ⊆ V := by
    rintro _ ⟨y, hy, rfl⟩; exact (hc3 hy).2.1
  let U2 : Set M := e.symm '' Metric.ball (e p) (2 * r)
  have hU2_open : IsOpen U2 := by
    have heq : U2 = e.source ∩ e ⁻¹' Metric.ball (e p) (2 * r) := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyt : y ∈ e.target :=
          hsub_t (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hy))
        exact ⟨e.map_target hyt, by simpa [e.right_inv hyt] using hy⟩
      · rintro ⟨hx, hxb⟩; exact ⟨e x, hxb, e.left_inv hx⟩
    rw [heq]; exact e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  let K1 : Set M := e.symm '' Metric.closedBall (e p) r
  have hK1_closed : IsClosed K1 :=
    ((isCompact_closedBall (e p) r).image_of_continuousOn
      (e.continuousOn_symm.mono
        ((Metric.closedBall_subset_closedBall (by linarith)).trans hsub_t))).isClosed
  have hK1_sub : K1 ⊆ U2 := Set.image_mono (Metric.closedBall_subset_ball (by linarith))
  have hdisj : Disjoint U2ᶜ K1 := Set.disjoint_left.mpr fun _ hx hxk => hx (hK1_sub hxk)
  obtain ⟨chi, h0, h1, hIcc⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed (𝓡 d) (n := (⊤ : ℕ∞))
      hU2_open.isClosed_compl hK1_closed hdisj
  refine ⟨{
    r := r
    hr := hr
    sub_target := hsub_t
    sub_source := hsub_s
    chi := chi
    chi_bounds := fun x => hIcc x
    chi_one := fun x hx => h1 (Set.image_mono Metric.ball_subset_closedBall hx)
    chi_zero := fun x hx => h0 hx }, ?_⟩
  exact (Set.image_mono Metric.ball_subset_closedBall).trans hsub_V

/-- Smoothness of `B.e` on `B.e.source` and `B.e.symm` on `B.e.target`. -/
lemma contMDiffOn_e (B : ChartBall d M p) :
    ContMDiffOn (𝓡 d) (𝓡 d) ∞ B.e B.e.source :=
  contMDiffOn_chart

lemma contMDiffOn_e_symm (B : ChartBall d M p) :
    ContMDiffOn (𝓡 d) (𝓡 d) ∞ B.e.symm B.e.target :=
  contMDiffOn_chart_symm

lemma contMDiffAt_e (B : ChartBall d M p) {x : M} (hx : x ∈ B.e.source) :
    ContMDiffAt (𝓡 d) (𝓡 d) ∞ B.e x :=
  B.contMDiffOn_e.contMDiffAt (B.e.open_source.mem_nhds hx)

lemma contMDiffAt_e_symm (B : ChartBall d M p) {y : Euc d} (hy : y ∈ B.e.target) :
    ContMDiffAt (𝓡 d) (𝓡 d) ∞ B.e.symm y :=
  B.contMDiffOn_e_symm.contMDiffAt (B.e.open_target.mem_nhds hy)

/-- Gluing a function supported in `closedBall 2r` that is smooth on `B.e.source`. -/
lemma contMDiff_of_support_cball2 {N : Type*} [TopologicalSpace N]
    {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
    [ChartedSpace HN N] [T2Space M] (B : ChartBall d M p) {f : M → N} {z0 : N}
    (hon : ContMDiffOn (𝓡 d) IN ∞ f B.U3)
    (hzero : ∀ x ∈ (B.e.symm '' Metric.closedBall (B.e p) (2 * B.r))ᶜ, f x = z0) :
    ContMDiff (𝓡 d) IN ∞ f := by
  intro x
  by_cases hx : x ∈ B.U3
  · exact hon.contMDiffAt (B.isOpen_U3.mem_nhds hx)
  · have hxc : x ∈ (B.e.symm '' Metric.closedBall (B.e p) (2 * B.r))ᶜ :=
      fun h => hx (B.cball2_sub_U3 h)
    exact contMDiffAt_const (c := z0).congr_of_eventuallyEq
      (Filter.eventually_of_mem (B.isOpen_compl_cball2.mem_nhds hxc) hzero)

/-- Extend a smooth function `g : Euc d → ℝ` to a global smooth function `B.chi * (g ∘ B.e)`. -/
noncomputable def bumpFun [T2Space M] (B : ChartBall d M p) (g : Euc d → ℝ)
    (hg : ContDiffOn ℝ ∞ g B.ball3) : ContMDiffMap (𝓡 d) 𝓘(ℝ, ℝ) M ℝ ∞ :=
  ⟨fun x => B.chi x * g (B.e x),
    B.contMDiff_of_support_cball2 (z0 := 0)
      (B.chi.contMDiff.contMDiffOn.mul
        (hg.contMDiffOn.comp (B.contMDiffOn_e.mono B.U3_sub_source) fun x hx => by
          rcases hx with ⟨y, hy, rfl⟩
          change B.e (B.e.symm y) ∈ B.ball3; rwa [B.e.right_inv (B.ball3_sub_target hy)]))
      (fun x hx => by simp [B.chi_zero_on_compl_closure x hx])⟩

lemma bumpFun_eq_on_U1 [T2Space M] (B : ChartBall d M p) (g : Euc d → ℝ)
    (hg : ContDiffOn ℝ ∞ g B.ball3) {x : M} (hx : x ∈ B.U1) :
    B.bumpFun g hg x = g (B.e x) := by
  simp [bumpFun, B.chi_one x hx]

/-- Mutual inverses `mfderiv B.e x` and `mfderiv B.e.symm (B.e x)` for `x ∈ B.e.source`. -/
lemma mfderiv_e_symm_comp_apply (B : ChartBall d M p) {x : M} (hx : x ∈ B.e.source)
    (u : TangentSpace (𝓡 d) x) :
    (mfderiv (𝓡 d) (𝓡 d) B.e.symm (B.e x) (mfderiv (𝓡 d) (𝓡 d) B.e x u) :
      TangentSpace (𝓡 d) x) = u := by
  have hcomp := mfderiv_comp x ((B.contMDiffAt_e_symm (B.e.map_source hx)).mdifferentiableAt (by simp))
    ((B.contMDiffAt_e hx).mdifferentiableAt (by simp))
  have hev : B.e.symm ∘ B.e =ᶠ[nhds x] id :=
    Filter.eventually_of_mem (B.e.open_source.mem_nhds hx) fun z hz => B.e.left_inv hz
  have h1 := congrArg (fun L => (L u : TangentSpace (𝓡 d) x)) hcomp
  have h2 := congrArg (fun L => (L u : TangentSpace (𝓡 d) x))
    (hev.mfderiv_eq.trans (mfderiv_id (I := 𝓡 d)))
  exact h1.symm.trans h2

lemma mfderiv_e_comp_symm_apply (B : ChartBall d M p) {y : Euc d} (hy : y ∈ B.e.target)
    (v : Euc d) :
    toEuc (mfderiv (𝓡 d) (𝓡 d) B.e (B.e.symm y) (mfderiv (𝓡 d) (𝓡 d) B.e.symm y v)) = v := by
  have hcomp := mfderiv_comp y ((B.contMDiffAt_e (B.e.map_target hy)).mdifferentiableAt (by simp))
    ((B.contMDiffAt_e_symm hy).mdifferentiableAt (by simp))
  have hev : B.e ∘ B.e.symm =ᶠ[nhds y] id :=
    Filter.eventually_of_mem (B.e.open_target.mem_nhds hy) fun z hz => B.e.right_inv hz
  have h1 := congrArg (fun L => toEuc (L v)) hcomp
  have h2 := congrArg (fun L => toEuc (L v)) (hev.mfderiv_eq.trans (mfderiv_id (I := 𝓡 d)))
  exact h1.symm.trans h2

/-- Pull back a smooth vector-valued map `w : M → Euc d` on `B.U3` to a global smooth vector field
`x ↦ B.chi x • mfderiv B.e.symm (B.e x) (w x)`. -/
lemma contMDiffOn_pullback_vec (B : ChartBall d M p) {s : Set M} (hs : s ⊆ B.U3)
    {w : M → Euc d} (hw : ContMDiffOn (𝓡 d) (𝓡 d) ∞ w s) :
    ContMDiffOn (𝓡 d) (𝓡 d).tangent ∞
      (fun x : M => Bundle.TotalSpace.mk' (E := TangentSpace (𝓡 d) (M := M)) (Euc d) x
        (mfderiv (𝓡 d) (𝓡 d) B.e.symm (B.e x) (w x))) s := by
  have he : ContMDiffOn (𝓡 d) (𝓡 d) ∞ B.e s :=
    B.contMDiffOn_e.mono (hs.trans B.U3_sub_source)
  have hmap : ∀ x ∈ s, B.e x ∈ B.e.target :=
    fun x hx => B.e.map_source (B.U3_sub_source (hs hx))
  have hsec : ContMDiffOn (𝓡 d) (𝓡 d).tangent ∞
      (fun x : M => Bundle.TotalSpace.mk' (E := TangentSpace (𝓡 d) (M := Euc d)) (Euc d)
        (B.e x) (w x)) s := fun x hx =>
    Bundle.contMDiffWithinAt_totalSpace.mpr ⟨he x hx, by
      simpa using hw x hx⟩
  have htg := B.contMDiffOn_e_symm.contMDiffOn_tangentMapWithin (show ∞ + 1 ≤ ∞ by simp)
    B.e.open_target.uniqueMDiffOn
  refine (htg.comp hsec (fun x hx => hmap x hx)).congr fun x hx => ?_
  have hyt : B.e x ∈ B.e.target := hmap x hx
  have hleft : B.e.symm (B.e x) = x := B.e.left_inv (B.U3_sub_source (hs hx))
  have htw : tangentMapWithin (𝓡 d) (𝓡 d) B.e.symm B.e.target
        (Bundle.TotalSpace.mk' (E := TangentSpace (𝓡 d) (M := Euc d)) (Euc d) (B.e x) (w x)) =
      tangentMap (𝓡 d) (𝓡 d) B.e.symm
        (Bundle.TotalSpace.mk' (E := TangentSpace (𝓡 d) (M := Euc d)) (Euc d) (B.e x) (w x)) :=
    tangentMapWithin_eq_tangentMap (B.e.open_target.uniqueMDiffOn (B.e x) hyt)
      ((B.contMDiffAt_e_symm hyt).mdifferentiableAt (by simp))
  dsimp only [Function.comp_apply]; rw [htw]
  exact Bundle.TotalSpace.ext hleft.symm HEq.rfl

/-- Smoothness of the coordinate components `x ↦ toEuc (mfderiv B.e x (X x))` of a smooth vector
field `X` on `B.U3`. -/
lemma contMDiffOn_vecCoords (B : ChartBall d M p)
    (X : ContMDiffSection (𝓡 d) (Euc d) ∞ (TangentSpace (𝓡 d) (M := M))) :
    ContMDiffOn (𝓡 d) (𝓡 d) ∞ (fun x => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (X x))) B.U3 := by
  have htg := B.contMDiffOn_e.contMDiffOn_tangentMapWithin (show ∞ + 1 ≤ ∞ by simp) B.e.open_source.uniqueMDiffOn
  have hcomp := htg.comp (X.contMDiff.contMDiffOn (s := B.U3)) fun x hx => B.U3_sub_source hx
  intro x hx
  have htot := (Bundle.contMDiffWithinAt_totalSpace.mp (hcomp x hx)).2
  refine htot.congr (fun z hz => ?_) ?_
  · have hze : z ∈ B.e.source := B.U3_sub_source hz
    have htw : tangentMapWithin (𝓡 d) (𝓡 d) B.e B.e.source
          (Bundle.TotalSpace.mk' (E := TangentSpace (𝓡 d) (M := M)) (Euc d) z (X z)) =
        tangentMap (𝓡 d) (𝓡 d) B.e
          (Bundle.TotalSpace.mk' (E := TangentSpace (𝓡 d) (M := M)) (Euc d) z (X z)) :=
      tangentMapWithin_eq_tangentMap (B.e.open_source.uniqueMDiffOn z hze)
        ((B.contMDiffAt_e hze).mdifferentiableAt (by simp))
    dsimp only [Function.comp_apply]; rw [htw]
    simp [tangentMap]
  · have hxe : x ∈ B.e.source := B.U3_sub_source hx
    have htw : tangentMapWithin (𝓡 d) (𝓡 d) B.e B.e.source
          (Bundle.TotalSpace.mk' (E := TangentSpace (𝓡 d) (M := M)) (Euc d) x (X x)) =
        tangentMap (𝓡 d) (𝓡 d) B.e
          (Bundle.TotalSpace.mk' (E := TangentSpace (𝓡 d) (M := M)) (Euc d) x (X x)) :=
      tangentMapWithin_eq_tangentMap (B.e.open_source.uniqueMDiffOn x hxe)
        ((B.contMDiffAt_e hxe).mdifferentiableAt (by simp))
    dsimp only [Function.comp_apply]; rw [htw]
    simp [tangentMap]

/-- Pure coordinate basis vector `∂_i|_x ∈ T_x M`. -/
noncomputable def partialAt (B : ChartBall d M p) (i : Fin d) (x : M) :
    TangentSpace (𝓡 d) x :=
  mfderiv (𝓡 d) (𝓡 d) B.e.symm (B.e x) (eucBasis d i)

/-- Global bumped coordinate vector field `B.chi • ∂_i` associated to `i : Fin d`. -/
noncomputable def coordField [T2Space M] (B : ChartBall d M p) (i : Fin d) :
    ContMDiffSection (𝓡 d) (Euc d) ∞ (TangentSpace (𝓡 d) (M := M)) :=
  ⟨fun x => B.chi x • (mfderiv (𝓡 d) (𝓡 d) B.e.symm (B.e x) (eucBasis d i) :
      TangentSpace (𝓡 d) x), by
    have hon : ContMDiffOn (𝓡 d) (𝓡 d).tangent ∞
        (fun x => Bundle.TotalSpace.mk' (E := TangentSpace (𝓡 d) (M := M)) (Euc d) x
          (B.chi x • (mfderiv (𝓡 d) (𝓡 d) B.e.symm (B.e x) (eucBasis d i) :
            TangentSpace (𝓡 d) x))) B.U3 :=
      B.chi.contMDiff.contMDiffOn.smul_section
        (B.contMDiffOn_pullback_vec Set.Subset.rfl contMDiffOn_const)
    intro x
    by_cases hx : x ∈ B.U3
    · exact hon.contMDiffAt (B.isOpen_U3.mem_nhds hx)
    · have hxc : x ∈ (B.e.symm '' Metric.closedBall (B.e p) (2 * B.r))ᶜ :=
        fun h => hx (B.cball2_sub_U3 h)
      have h0sec : ContMDiffAt (𝓡 d) (𝓡 d).tangent ∞
          (fun z : M => Bundle.TotalSpace.mk' (Euc d) z (0 : TangentSpace (𝓡 d) z)) x :=
        (0 : ContMDiffSection (𝓡 d) (Euc d) ∞ (TangentSpace (𝓡 d) (M := M))).contMDiff x
      refine h0sec.congr_of_eventuallyEq
        (Filter.eventually_of_mem (B.isOpen_compl_cball2.mem_nhds hxc) fun z hz => ?_)
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      change B.chi z • (B.partialAt i z) = (0 : TangentSpace (𝓡 d) z)
      rw [B.chi_zero_on_compl_closure z hz, zero_smul]⟩

lemma coordField_eq_on_U1 [T2Space M] (B : ChartBall d M p) (i : Fin d) {x : M} (hx : x ∈ B.U1) :
    B.coordField i x = B.partialAt i x := by
  change B.chi x • B.partialAt i x = B.partialAt i x
  rw [B.chi_one x hx, one_smul]

/-- Expansion of any tangent vector `u ∈ T_x M` (`x ∈ B.e.source`) in the basis `partialAt`. -/
lemma tangent_eq_sum_partialAt (B : ChartBall d M p) {x : M} (hx : x ∈ B.e.source)
    (u : TangentSpace (𝓡 d) x) :
    u = ∑ i : Fin d, toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x u) i • B.partialAt i x := by
  have hid := B.mfderiv_e_symm_comp_apply hx u
  have hsum : toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x u) =
      ∑ i : Fin d, toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x u) i • eucBasis d i :=
    euc_eq_sum_basis (toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x u))
  let L : Euc d →L[ℝ] TangentSpace (𝓡 d) (B.e.symm (B.e x)) :=
    mfderiv (𝓡 d) (𝓡 d) B.e.symm (B.e x)
  have hL : (L (toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x u)) : TangentSpace (𝓡 d) x) =
      ∑ i : Fin d, toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x u) i • B.partialAt i x := by
    have h1 : L (toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x u)) =
        ∑ i : Fin d, toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x u) i • L (eucBasis d i) := by
      conv_lhs => rw [hsum]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul L _ _
    exact h1
  exact hid.symm.trans hL

/-- Directional derivative in chart coordinates: for `x ∈ B.e.source` and `g : M → ℝ`,
`mfderiv g x u = fderiv ℝ (g ∘ B.e.symm) (B.e x) (mfderiv B.e x u)`. -/
lemma mfderiv_real_eq_fderiv (B : ChartBall d M p) {g : M → ℝ} {x : M}
    (hx : x ∈ B.e.source) (hg : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ) g x)
    (u : TangentSpace (𝓡 d) x) :
    mfderiv (𝓡 d) 𝓘(ℝ, ℝ) g x u =
      fderiv ℝ (g ∘ B.e.symm) (B.e x) (toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x u)) := by
  have hy : B.e x ∈ B.e.target := B.e.map_source hx
  have hleft : B.e.symm (B.e x) = x := B.e.left_inv hx
  have hg' : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ) g (B.e.symm (B.e x)) := by rwa [hleft]
  have hgc : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ) (g ∘ B.e.symm) (B.e x) :=
    MDifferentiableAt.comp (B.e x) hg' ((B.contMDiffAt_e_symm hy).mdifferentiableAt (by simp))
  have hcomp : mfderiv (𝓡 d) 𝓘(ℝ, ℝ) ((g ∘ B.e.symm) ∘ B.e) x =
      (mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (g ∘ B.e.symm) (B.e x)).comp (mfderiv (𝓡 d) (𝓡 d) B.e x) :=
    mfderiv_comp x hgc ((B.contMDiffAt_e hx).mdifferentiableAt (by simp))
  have hev : (g ∘ B.e.symm) ∘ B.e =ᶠ[nhds x] g :=
    Filter.eventually_of_mem (B.e.open_source.mem_nhds hx) fun z hz => by
      simp [Function.comp, B.e.left_inv hz]
  rw [hev.mfderiv_eq] at hcomp
  have happ := congrArg (fun L => (L u : ℝ)) hcomp.symm
  refine happ.symm.trans ?_
  change (mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (g ∘ B.e.symm) (B.e x) _ : ℝ) = _
  rw [mfderiv_eq_fderiv]; rfl

lemma toEuc_mfderiv_add (B : ChartBall d M p) (x : M) (u v : TangentSpace (𝓡 d) x) :
    toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (u + v)) =
      toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x u) + toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x v) :=
  map_add (mfderiv (𝓡 d) (𝓡 d) B.e x) u v

lemma toEuc_mfderiv_smul (B : ChartBall d M p) (x : M) (c : ℝ) (u : TangentSpace (𝓡 d) x) :
    toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (c • u)) =
      c • toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x u) :=
  map_smul (mfderiv (𝓡 d) (𝓡 d) B.e x) c u

lemma mfderiv_e_partialAt (B : ChartBall d M p) (i : Fin d) {x : M} (hx : x ∈ B.e.source) :
    toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (B.partialAt i x)) = eucBasis d i := by
  have hy : B.e x ∈ B.e.target := B.e.map_source hx
  have hleft : B.e.symm (B.e x) = x := B.e.left_inv hx
  have h := B.mfderiv_e_comp_symm_apply hy (eucBasis d i)
  change toEuc (mfderiv (𝓡 d) (𝓡 d) B.e (B.e.symm (B.e x)) (B.partialAt i x)) = _ at h
  rwa [hleft] at h

end ChartBall

/-! ### Part 2B: Global Riemannian gluing and global Levi-Civita connection (existence & unique) -/

section ManifoldLCC

open OMA.S_mo_327199

variable {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (Euc d) M] [IsManifold (𝓡 d) ∞ M]

omit [T2Space M] [SecondCountableTopology M] in
lemma smulField_apply (f : SmoothFun d M) (X : VectorField d M) (x : M) :
    smulField d f X x = f x • X x := rfl

/-- Local chart pullback of a symmetric `d × d` matrix `A` on `B`, weighted by a smooth function
`w : M → ℝ` vanishing outside `B.e.symm '' closedBall (B.e p) (2 * B.r)`. -/
noncomputable def chartPullbackFiber {p : M} (B : ChartBall d M p)
    (A : Matrix (Fin d) (Fin d) ℝ) (hAs : A.IsSymm) (x : M) : Sym2Fiber d M x :=
  ⟨{ toFun := fun u =>
       { toFun := fun v =>
           let ξ : Euc d := toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x u)
           let η : Euc d := toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x v)
           ∑ i : Fin d, ∑ j : Fin d, A i j * ξ i * η j
         map_add' := fun v₁ v₂ => by
           simp only [B.toEuc_mfderiv_add, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
         map_smul' := fun c v => by
           simp only [B.toEuc_mfderiv_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
             Finset.mul_sum]
           exact Finset.sum_congr rfl fun i _ =>
             Finset.sum_congr rfl fun j _ => by ring }
     map_add' := fun u₁ u₂ => LinearMap.ext fun v => by
       simp only [B.toEuc_mfderiv_add, PiLp.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
         LinearMap.add_apply, ← Finset.sum_add_distrib]
       exact Finset.sum_congr rfl fun i _ =>
         Finset.sum_congr rfl fun j _ => by ring
     map_smul' := fun c u => LinearMap.ext fun v => by
       simp only [B.toEuc_mfderiv_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
         LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Finset.mul_sum]
       exact Finset.sum_congr rfl fun i _ =>
         Finset.sum_congr rfl fun j _ => by ring },
   fun u v => by
     dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
     rw [Finset.sum_comm]
     refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
     rw [hAs.apply j i]; ring⟩

omit [T2Space M] [SecondCountableTopology M] in
lemma chartPullbackFiber_partialAt {p : M} (B : ChartBall d M p)
    (A : Matrix (Fin d) (Fin d) ℝ) (hAs : A.IsSymm)
    {x : M} (hx : x ∈ B.e.source) (i j : Fin d) :
    (chartPullbackFiber B A hAs x).1 (B.partialAt i x) (B.partialAt j x) = A i j := by
  change ∑ a : Fin d, ∑ b : Fin d, A a b *
      (toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (B.partialAt i x))) a *
      (toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (B.partialAt j x))) b = A i j
  rw [B.mfderiv_e_partialAt i hx, B.mfderiv_e_partialAt j hx]
  simp only [eucBasis, PiLp.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i
    (fun a _ hai => Finset.sum_eq_zero fun b _ => by simp [hai])
    (fun hi => (hi (Finset.mem_univ i)).elim)]
  rw [Finset.sum_eq_single j
    (fun b _ hbj => by simp [hbj])
    (fun hj => (hj (Finset.mem_univ j)).elim)]
  simp

omit [T2Space M] [SecondCountableTopology M] in
lemma chartPullbackFiber_pos {p : M} (B : ChartBall d M p)
    {P Q : Matrix (Fin d) (Fin d) ℝ} (hPs : P.IsSymm) (hQP : Q * P = 1)
    {x : M} (hx : x ∈ B.e.source) {u : TangentSpace (𝓡 d) x} (hu : u ≠ 0) :
    0 < (chartPullbackFiber B (P * P)
      (by change (P * P)ᵀ = P * P; rw [Matrix.transpose_mul, hPs.eq]) x).1 u u := by
  let ξ : Euc d := toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x u)
  have hξ : ξ ≠ 0 := by
    intro h0
    have hid := B.mfderiv_e_symm_comp_apply hx u
    have hL0 : (mfderiv (𝓡 d) (𝓡 d) B.e.symm (B.e x) (0 : TangentSpace (𝓡 d) (B.e x)) :
        TangentSpace (𝓡 d) x) = 0 :=
      map_zero (mfderiv (𝓡 d) (𝓡 d) B.e.symm (B.e x))
    have hξ' : mfderiv (𝓡 d) (𝓡 d) B.e x u = 0 := h0
    exact hu (hid.symm.trans (by rw [hξ']; exact hL0))
  let w : Fin d → ℝ := fun k => ∑ i : Fin d, P k i * ξ i
  have hsum : (chartPullbackFiber B (P * P)
      (by change (P * P)ᵀ = P * P; rw [Matrix.transpose_mul, hPs.eq]) x).1 u u =
      ∑ k : Fin d, w k * w k := by
    change (∑ i, ∑ j, (P * P) i j * ξ i * ξ j) = ∑ k, w k * w k
    simp only [Matrix.mul_apply]
    have lhs_eq : (∑ i, ∑ j, (∑ k, P i k * P k j) * ξ i * ξ j) =
        ∑ k, ∑ i, ∑ j, P k i * ξ i * (P k j * ξ j) := by
      calc (∑ i, ∑ j, (∑ k, P i k * P k j) * ξ i * ξ j)
          = ∑ i, ∑ k, ∑ j, P k i * ξ i * (P k j * ξ j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hPs.apply k i]; ring
        _ = _ := Finset.sum_comm
    rw [lhs_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [w, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
  rw [hsum]
  have hw_ne : ∃ k : Fin d, w k ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hξ
    ext i
    have h1 : ∑ k : Fin d, Q i k * w k = ξ i := by
      simp only [w, Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ j : Fin d, (∑ k : Fin d, Q i k * (P k j * ξ j)) = (Q * P) i j * ξ j :=
        fun j => by simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
      simp only [this, hQP, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← h1]
    simp [hall]
  obtain ⟨k0, hk0⟩ := hw_ne
  exact Finset.sum_pos' (fun k _ => mul_self_nonneg (w k))
    ⟨k0, Finset.mem_univ k0, mul_self_pos.mpr hk0⟩

omit [T2Space M] [SecondCountableTopology M] in
lemma contMDiffOn_chartPullback_eval {p : M} (B : ChartBall d M p)
    (A : Matrix (Fin d) (Fin d) ℝ) (hAs : A.IsSymm)
    (X Y : VectorField d M) :
    ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞
      (fun x => (chartPullbackFiber B A hAs x).1 (X x) (Y x)) B.U3 := by
  have hX := B.contMDiffOn_vecCoords X
  have hY := B.contMDiffOn_vecCoords Y
  have hcoord : ∀ (Z : VectorField d M),
      ContMDiffOn (𝓡 d) (𝓡 d) ∞ (fun x => mfderiv (𝓡 d) (𝓡 d) B.e x (Z x)) B.U3 →
      ∀ i : Fin d, ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞
        (fun x => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (Z x)) i) B.U3 :=
    fun Z hZ i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp_contMDiffOn hZ
  change ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞
    (fun x => ∑ i : Fin d, ∑ j : Fin d, A i j *
      toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (X x)) i *
      toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (Y x)) j) B.U3
  have hsum : ∀ (s : Finset (Fin d)) (g : Fin d → M → ℝ),
      (∀ a ∈ s, ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞ (g a) B.U3) →
      ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞ (fun x => ∑ a ∈ s, g a x) B.U3 := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simpa using contMDiffOn_const
    | insert a s has ih =>
      simp only [Finset.sum_insert has]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))
  have hmul : ∀ {f₁ f₂ : M → ℝ},
      ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞ f₁ B.U3 → ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞ f₂ B.U3 →
      ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞ (fun x => f₁ x * f₂ x) B.U3 :=
    fun h1 h2 => contDiff_mul.contMDiff.comp_contMDiffOn (h1.prodMk_space h2)
  exact hsum Finset.univ _ fun i _ =>
    hsum Finset.univ _ fun j _ =>
      hmul (hmul contMDiffOn_const (hcoord X hX i)) (hcoord Y hY j)

omit [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡 d) ∞ M] in
/-- Helper: smoothness of a sum / product of `ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞` functions. -/
lemma contMDiff_real_mul {f g : M → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ g) :
    ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (fun x => f x * g x) :=
  contDiff_mul.contMDiff.comp (hf.prodMk_space hg)

omit [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡 d) ∞ M] in
lemma contMDiffOn_real_mul {f g : M → ℝ} {s : Set M}
    (hf : ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞ f s) (hg : ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞ g s) :
    ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞ (fun x => f x * g x) s :=
  contDiff_mul.contMDiff.comp_contMDiffOn (hf.prodMk_space hg)

/-- Global smooth strictly positive-definite (Riemannian) metric on every Hausdorff
second-countable smooth `d`-manifold `M`. -/
lemma exists_riemannian_metric :
    ∃ g : Sym2Section d M,
      (∀ (x : M) (u : TangentSpace (𝓡 d) x), 0 ≤ (g.val x).1 u u) ∧
      (∀ (x : M) (u : TangentSpace (𝓡 d) x), u ≠ 0 → 0 < (g.val x).1 u u) := by
  have _ : SigmaCompactSpace M := sigmaCompact_of_secondCountable d M
  have hB : ∀ p : M, ∃ B : ChartBall d M p, B.U3 ⊆ Set.univ :=
    fun p => ChartBall.exists_sub (d := d) (M := M) p isOpen_univ (Set.mem_univ p)
  choose B _ using hB
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 d)
    isClosed_univ (fun p : M => (B p).U1) (fun p => (B p).isOpen_U1)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, (B x).center_mem_U1⟩)
  let loc : ∀ p x : M, Sym2Fiber d M x :=
    fun p x => chartPullbackFiber (B p) 1 Matrix.isSymm_one x
  have hfin : ∀ x : M, (Function.support fun p => ρ p x).Finite := fun x => by
    obtain ⟨V, hVx, hVf⟩ := ρ.locallyFinite x
    exact hVf.subset fun p hp => ⟨x, hp, mem_of_mem_nhds hVx⟩
  let gval : ∀ x : M, Sym2Fiber d M x := fun x => ∑ᶠ p : M, ρ p x • loc p x
  have hgval_apply : ∀ (x : M) (u v : TangentSpace (𝓡 d) x),
      (gval x).1 u v = ∑ᶠ p : M, ρ p x * (loc p x).1 u v := by
    intro x u v
    have hsf : (Function.support fun p : M => ρ p x • loc p x).Finite :=
      (hfin x).subset fun p hp => fun h0 => hp (by simp [h0])
    have hsf2 : (Function.support fun p : M => ρ p x * (loc p x).1 u v).Finite :=
      (hfin x).subset fun p hp => fun h0 => hp (by simp [h0])
    have hgs : gval x = ∑ p ∈ hsf.toFinset, ρ p x • loc p x := finsum_eq_sum _ hsf
    rw [hgs, finsum_eq_sum _ hsf2]
    have hsub : hsf.toFinset ⊆ (hfin x).toFinset :=
      fun p hp => (hfin x).mem_toFinset.mpr fun h0 => (hsf.mem_toFinset.mp hp) (by simp [h0])
    have hsub2 : hsf2.toFinset ⊆ (hfin x).toFinset :=
      fun p hp => (hfin x).mem_toFinset.mpr fun h0 => (hsf2.mem_toFinset.mp hp) (by simp [h0])
    rw [Finset.sum_subset hsub (fun p _ hp => by
          by_contra hne; exact hp (hsf.mem_toFinset.mpr hne)),
        Finset.sum_subset hsub2 (fun p _ hp => by
          by_contra hne; exact hp (hsf2.mem_toFinset.mpr hne))]
    have heval : ∀ t : Finset M,
        ((∑ p ∈ t, ρ p x • loc p x : Sym2Fiber d M x).1 u v) =
          ∑ p ∈ t, ρ p x * (loc p x).1 u v := by
      intro t; classical induction t using Finset.induction_on with
      | empty => rfl
      | insert a t hat ih =>
        rw [Finset.sum_insert hat, Finset.sum_insert hat]
        change ρ a x * (loc a x).1 u v + (∑ p ∈ t, ρ p x • loc p x).1 u v = _
        rw [ih]
    exact heval _
  have hsmooth : ∀ X Y : VectorField d M,
      ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (fun x => (gval x).1 (X x) (Y x)) := by
    intro X Y x0
    have hterm : ∀ p : M, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞
        (fun x => ρ p x * (loc p x).1 (X x) (Y x)) := by
      intro p x
      by_cases hx : x ∈ (B p).U3
      · exact (contMDiffOn_real_mul (ρ p).contMDiff.contMDiffOn
          (contMDiffOn_chartPullback_eval (B p) 1 Matrix.isSymm_one X Y)).contMDiffAt
          ((B p).isOpen_U3.mem_nhds hx)
      · have hnot : x ∉ tsupport (ρ p) :=
          fun hts => hx ((B p).U2_sub_U3 ((B p).U1_sub_U2 (hρ_sub p hts)))
        exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isClosed_tsupport (ρ p) |>.isOpen_compl.mem_nhds hnot)
            fun z hz => by
              have hz0 : ρ p z = 0 := by
                by_contra hne; exact hz (subset_tsupport (ρ p) hne)
              simp [hz0])
    obtain ⟨V, hVx0, hVf⟩ := ρ.locallyFinite x0
    have hsum_at : ContMDiffAt (𝓡 d) 𝓘(ℝ, ℝ) ∞
        (fun x => ∑ p ∈ hVf.toFinset, ρ p x * (loc p x).1 (X x) (Y x)) x0 := by
      have : ∀ t : Finset M, ContMDiffAt (𝓡 d) 𝓘(ℝ, ℝ) ∞
          (fun x => ∑ p ∈ t, ρ p x * (loc p x).1 (X x) (Y x)) x0 := by
        intro t; classical induction t using Finset.induction_on with
        | empty => simpa using contMDiffAt_const
        | insert a t hat ih =>
          simp only [Finset.sum_insert hat]; exact (hterm a x0).add ih
      exact this hVf.toFinset
    refine hsum_at.congr_of_eventuallyEq (Filter.eventually_of_mem hVx0 fun x hxV => ?_)
    dsimp only
    rw [hgval_apply]
    refine finsum_eq_sum_of_support_subset _ fun p hp => hVf.mem_toFinset.mpr ?_
    exact ⟨x, fun h0 => hp (by simp [h0]), hxV⟩
  refine ⟨⟨gval, hsmooth⟩, fun x u => ?_, fun x u hu => ?_⟩
  · rw [hgval_apply]
    have hsf : (Function.support fun p : M => ρ p x * (loc p x).1 u u).Finite :=
      (hfin x).subset fun p hp h0 => hp (by simp [h0])
    rw [finsum_eq_sum _ hsf]
    refine Finset.sum_nonneg fun p _ => ?_
    by_cases hp0 : ρ p x = 0
    · simp [hp0]
    · have hxU1 : x ∈ (B p).U1 := hρ_sub p (subset_tsupport (ρ p) hp0)
      refine mul_nonneg (ρ.nonneg p x) ?_
      by_cases hu0 : u = 0
      · subst hu0; simp
      · have hpos := chartPullbackFiber_pos (B p) Matrix.isSymm_one (mul_one 1)
          ((B p).U1_sub_source hxU1) hu0
        simp only [mul_one] at hpos
        exact hpos.le
  · rw [hgval_apply]
    have hsf : (Function.support fun p : M => ρ p x * (loc p x).1 u u).Finite :=
      (hfin x).subset fun p hp h0 => hp (by simp [h0])
    have hsum1 : ∑ᶠ p : M, ρ p x = 1 := ρ.sum_eq_one (Set.mem_univ x)
    obtain ⟨p0, hp0_ne⟩ : ∃ p0 : M, ρ p0 x ≠ 0 := by
      by_contra hall; push Not at hall; simp [hall] at hsum1
    have hp0_pos : 0 < ρ p0 x := lt_of_le_of_ne (ρ.nonneg p0 x) (Ne.symm hp0_ne)
    have hxU1 : x ∈ (B p0).U1 := hρ_sub p0 (subset_tsupport (ρ p0) hp0_ne)
    have hloc_pos : 0 < (loc p0 x).1 u u := by
      have hpos := chartPullbackFiber_pos (B p0) Matrix.isSymm_one (mul_one 1)
        ((B p0).U1_sub_source hxU1) hu
      simpa only [mul_one] using hpos
    have hterm_pos : 0 < ρ p0 x * (loc p0 x).1 u u := mul_pos hp0_pos hloc_pos
    rw [finsum_eq_sum _ hsf]
    refine Finset.sum_pos' (fun p _ => ?_)
      ⟨p0, hsf.mem_toFinset.mpr hterm_pos.ne', hterm_pos⟩
    by_cases hp : ρ p x = 0
    · simp [hp]
    · have hpos := chartPullbackFiber_pos (B p) Matrix.isSymm_one (mul_one 1)
        ((B p).U1_sub_source (hρ_sub p (subset_tsupport (ρ p) hp))) hu
      simp only [mul_one] at hpos
      exact mul_nonneg (ρ.nonneg p x) hpos.le

omit [T2Space M] [SecondCountableTopology M] in
lemma isNondegenerate_of_pos {g : Sym2Section d M}
    (hpos : ∀ (x : M) (u : TangentSpace (𝓡 d) x), u ≠ 0 → 0 < (g.val x).1 u u) :
    IsNondegenerate d g :=
  fun x u h0 => by
    by_contra hu
    exact (hpos x u hu).ne' (h0 u)

/-- Single-ball glued Riemannian metric: agrees with `exp(2 * f(B.e x)) • chartPullback B (P*P)`
on `B.U1` and is globally smooth and non-degenerate on all of `M`. -/
noncomputable def glueConformalMetric {p : M} (gBg : Sym2Section d M) (B : ChartBall d M p)
    (P : Matrix (Fin d) (Fin d) ℝ) (hPs : P.IsSymm) (f : Euc d → ℝ) (hf : ContDiff ℝ ∞ f) :
    Sym2Section d M :=
  let hAs : (P * P).IsSymm := by change (P * P)ᵀ = P * P; rw [Matrix.transpose_mul, hPs.eq]
  { val := fun x =>
      (1 - B.chi x) • gBg.val x +
        (B.chi x * Real.exp (2 * f (B.e x))) • chartPullbackFiber B (P * P) hAs x
    smooth_eval := fun X Y => by
      have h1 : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞
          (fun x => (1 - B.chi x) * (gBg.val x).1 (X x) (Y x)) :=
        contMDiff_real_mul (contMDiff_const.sub B.chi.contMDiff) (gBg.smooth_eval X Y)
      have hexp : ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞ (fun x => Real.exp (2 * f (B.e x))) B.U3 :=
        (Real.contDiff_exp.comp (contDiff_const.mul hf)).contMDiff.comp_contMDiffOn
          (B.contMDiffOn_e.mono B.U3_sub_source)
      have h2 : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞
          (fun x => B.chi x * Real.exp (2 * f (B.e x)) *
            (chartPullbackFiber B (P * P) hAs x).1 (X x) (Y x)) :=
        B.contMDiff_of_support_cball2 (z0 := 0)
          (contMDiffOn_real_mul (contMDiffOn_real_mul B.chi.contMDiff.contMDiffOn hexp)
            (contMDiffOn_chartPullback_eval B (P * P) hAs X Y))
          (fun x hx => by simp [B.chi_zero_on_compl_closure x hx])
      exact h1.add h2 }

omit [SecondCountableTopology M] in
lemma glueConformalMetric_nondeg {p : M} {gBg : Sym2Section d M}
    (hgBg : ∀ (x : M) (u : TangentSpace (𝓡 d) x), u ≠ 0 → 0 < (gBg.val x).1 u u)
    (B : ChartBall d M p) {P Q : Matrix (Fin d) (Fin d) ℝ}
    (hPs : P.IsSymm) (hQP : Q * P = 1) (f : Euc d → ℝ) (hf : ContDiff ℝ ∞ f) :
    IsNondegenerate d (glueConformalMetric gBg B P hPs f hf) := by
  refine isNondegenerate_of_pos fun x u hu => ?_
  have hb := B.chi_bounds x
  change 0 < (1 - B.chi x) * (gBg.val x).1 u u +
    (B.chi x * Real.exp (2 * f (B.e x))) * (chartPullbackFiber B (P * P) _ x).1 u u
  by_cases hc0 : B.chi x = 0
  · simp [hc0, hgBg x u hu]
  · have hxU2 : x ∈ B.U2 := by
      by_contra hnot; exact hc0 (B.chi_zero x hnot)
    have hc_pos : 0 < B.chi x := lt_of_le_of_ne hb.1 (Ne.symm hc0)
    have h1_nn : 0 ≤ (1 - B.chi x) * (gBg.val x).1 u u :=
      mul_nonneg (by linarith [hb.2]) (hgBg x u hu).le
    have h2_pos : 0 < (B.chi x * Real.exp (2 * f (B.e x))) *
        (chartPullbackFiber B (P * P) _ x).1 u u :=
      mul_pos (mul_pos hc_pos (Real.exp_pos _))
        (chartPullbackFiber_pos B hPs hQP (B.U2_sub_source hxU2) hu)
    linarith

omit [SecondCountableTopology M] in
lemma glueConformalMetric_on_U1 {p : M} (gBg : Sym2Section d M) (B : ChartBall d M p)
    (P : Matrix (Fin d) (Fin d) ℝ) (hPs : P.IsSymm) (f : Euc d → ℝ) (hf : ContDiff ℝ ∞ f)
    {x : M} (hx : x ∈ B.U1) :
    (glueConformalMetric gBg B P hPs f hf).val x =
      Real.exp (2 * f (B.e x)) • chartPullbackFiber B (P * P)
        (by change (P * P)ᵀ = P * P; rw [Matrix.transpose_mul, hPs.eq]) x := by
  apply Subtype.ext; ext u v
  change (1 - B.chi x) * _ + (B.chi x * Real.exp (2 * f (B.e x))) * _ =
    Real.exp (2 * f (B.e x)) * _
  rw [B.chi_one x hx]; ring

/-- Disjoint two-ball glued Riemannian metric: equals `exp(2 * f(Bp.e x)) • pullback_{Bp}(1)` on
`Bp.U1` and `pullback_{Bq}(1)` on `Bq.U1` when `Disjoint Bp.U3 Bq.U3`. -/
noncomputable def glueTwoBallMetric {p q : M} (gBg : Sym2Section d M)
    (Bp : ChartBall d M p) (Bq : ChartBall d M q)
    (f : Euc d → ℝ) (hf : ContDiff ℝ ∞ f) : Sym2Section d M where
  val x :=
    (1 - Bp.chi x - Bq.chi x) • gBg.val x +
      (Bp.chi x * Real.exp (2 * f (Bp.e x))) •
        chartPullbackFiber Bp 1 Matrix.isSymm_one x +
      Bq.chi x • chartPullbackFiber Bq 1 Matrix.isSymm_one x
  smooth_eval X Y := by
    have h1 : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞
        (fun x => (1 - Bp.chi x - Bq.chi x) * (gBg.val x).1 (X x) (Y x)) :=
      contMDiff_real_mul
        ((contMDiff_const.sub Bp.chi.contMDiff).sub Bq.chi.contMDiff) (gBg.smooth_eval X Y)
    have hexp : ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞ (fun x => Real.exp (2 * f (Bp.e x))) Bp.U3 :=
      (Real.contDiff_exp.comp (contDiff_const.mul hf)).contMDiff.comp_contMDiffOn
        (Bp.contMDiffOn_e.mono Bp.U3_sub_source)
    have h2 : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞
        (fun x => Bp.chi x * Real.exp (2 * f (Bp.e x)) *
          (chartPullbackFiber Bp 1 Matrix.isSymm_one x).1 (X x) (Y x)) :=
      Bp.contMDiff_of_support_cball2 (z0 := 0)
        (contMDiffOn_real_mul (contMDiffOn_real_mul Bp.chi.contMDiff.contMDiffOn hexp)
          (contMDiffOn_chartPullback_eval Bp 1 Matrix.isSymm_one X Y))
        (fun x hx => by simp [Bp.chi_zero_on_compl_closure x hx])
    have h3 : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞
        (fun x => Bq.chi x *
          (chartPullbackFiber Bq 1 Matrix.isSymm_one x).1 (X x) (Y x)) :=
      Bq.contMDiff_of_support_cball2 (z0 := 0)
        (contMDiffOn_real_mul Bq.chi.contMDiff.contMDiffOn
          (contMDiffOn_chartPullback_eval Bq 1 Matrix.isSymm_one X Y))
        (fun x hx => by simp [Bq.chi_zero_on_compl_closure x hx])
    exact (h1.add h2).add h3

omit [SecondCountableTopology M] in
lemma glueTwoBallMetric_nondeg {p q : M} {gBg : Sym2Section d M}
    (hgBg : ∀ (x : M) (u : TangentSpace (𝓡 d) x), u ≠ 0 → 0 < (gBg.val x).1 u u)
    (Bp : ChartBall d M p) (Bq : ChartBall d M q) (hdisj : Disjoint Bp.U3 Bq.U3)
    (f : Euc d → ℝ) (hf : ContDiff ℝ ∞ f) :
    IsNondegenerate d (glueTwoBallMetric gBg Bp Bq f hf) := by
  refine isNondegenerate_of_pos fun x u hu => ?_
  change 0 < (1 - Bp.chi x - Bq.chi x) * (gBg.val x).1 u u +
    (Bp.chi x * Real.exp (2 * f (Bp.e x))) *
      (chartPullbackFiber Bp 1 Matrix.isSymm_one x).1 u u +
    Bq.chi x * (chartPullbackFiber Bq 1 Matrix.isSymm_one x).1 u u
  have hbp := Bp.chi_bounds x
  have hbq := Bq.chi_bounds x
  by_cases hcp : Bp.chi x = 0
  · by_cases hcq : Bq.chi x = 0
    · simp [hcp, hcq, hgBg x u hu]
    · have hxUq : x ∈ Bq.U2 := by by_contra h; exact hcq (Bq.chi_zero x h)
      have hpos := chartPullbackFiber_pos Bq Matrix.isSymm_one (mul_one 1)
        (Bq.U2_sub_source hxUq) hu
      simp only [mul_one] at hpos
      have h1 : 0 ≤ (1 - Bq.chi x) * (gBg.val x).1 u u :=
        mul_nonneg (by linarith [hbq.2]) (hgBg x u hu).le
      have h3 : 0 < Bq.chi x * (chartPullbackFiber Bq 1 Matrix.isSymm_one x).1 u u :=
        mul_pos (lt_of_le_of_ne hbq.1 (Ne.symm hcq)) hpos
      simp only [hcp, sub_zero, zero_mul, add_zero]; linarith
  · have hxUp : x ∈ Bp.U2 := by by_contra h; exact hcp (Bp.chi_zero x h)
    have hcq : Bq.chi x = 0 := Bq.chi_zero x fun hxUq =>
      Set.disjoint_left.mp hdisj (Bp.U2_sub_U3 hxUp) (Bq.U2_sub_U3 hxUq)
    have hpos := chartPullbackFiber_pos Bp Matrix.isSymm_one (mul_one 1)
      (Bp.U2_sub_source hxUp) hu
    simp only [mul_one] at hpos
    have h1 : 0 ≤ (1 - Bp.chi x) * (gBg.val x).1 u u :=
      mul_nonneg (by linarith [hbp.2]) (hgBg x u hu).le
    have h2 : 0 < (Bp.chi x * Real.exp (2 * f (Bp.e x))) *
        (chartPullbackFiber Bp 1 Matrix.isSymm_one x).1 u u :=
      mul_pos (mul_pos (lt_of_le_of_ne hbp.1 (Ne.symm hcp)) (Real.exp_pos _)) hpos
    simp only [hcq, sub_zero, zero_mul, add_zero]; linarith

/-! ### Global existence and uniqueness of the Levi-Civita connection -/

omit [T2Space M] [SecondCountableTopology M] in
/-- Directional derivative respects addition/subtraction of vector fields and smooth functions. -/
lemma dirDeriv_sub (X Y : VectorField d M) (f : M → ℝ) (x : M) :
    dirDeriv d (X - Y) f x = dirDeriv d X f x - dirDeriv d Y f x :=
  map_sub (mfderiv (𝓡 d) 𝓘(ℝ, ℝ) f x) (X x) (Y x)

omit [T2Space M] [SecondCountableTopology M] in
lemma dirDeriv_smulField (g : SmoothFun d M) (X : VectorField d M) (f : M → ℝ) (x : M) :
    dirDeriv d (smulField d g X) f x = g x * dirDeriv d X f x :=
  map_smul (mfderiv (𝓡 d) 𝓘(ℝ, ℝ) f x) (g x) (X x)

/-- Smoothness of `dirDeriv d X f` when `X` is a smooth vector field and `f` is smooth. -/
lemma contMDiff_dirDeriv (X : VectorField d M) (f : SmoothFun d M) :
    ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (dirDeriv d X f) := by
  intro x0
  obtain ⟨B, _⟩ := ChartBall.exists_sub (d := d) (M := M) x0 isOpen_univ (Set.mem_univ x0)
  have hX := B.contMDiffOn_vecCoords X
  have hf_chart : ContDiffOn ℝ ∞ (f ∘ B.e.symm) B.ball1 :=
    (f.contMDiff.comp_contMDiffOn (B.contMDiffOn_e_symm.mono B.ball1_sub_target)).contDiffOn
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ (f ∘ B.e.symm)) B.ball1 :=
    hf_chart.fderiv_of_isOpen Metric.isOpen_ball (show ∞ + 1 ≤ ∞ by simp)
  have hdf_m : ContMDiffOn (𝓡 d) 𝓘(ℝ, Euc d →L[ℝ] ℝ) ∞
      (fun x => fderiv ℝ (f ∘ B.e.symm) (B.e x)) B.U1 :=
    hdf.contMDiffOn.comp (B.contMDiffOn_e.mono B.U1_sub_source) fun _ hx => B.map_mem_ball1 hx
  have happ : ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞
      (fun x => fderiv ℝ (f ∘ B.e.symm) (B.e x) (mfderiv (𝓡 d) (𝓡 d) B.e x (X x))) B.U1 :=
    isBoundedBilinearMap_apply.contDiff.contMDiff.comp_contMDiffOn
      (hdf_m.prodMk_space (hX.mono (B.U1_sub_U2.trans B.U2_sub_U3)))
  refine (happ.contMDiffAt (B.isOpen_U1.mem_nhds B.center_mem_U1)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (B.isOpen_U1.mem_nhds B.center_mem_U1) fun x hx => ?_)
  exact B.mfderiv_real_eq_fderiv (B.U1_sub_source hx) ((f.contMDiff x).mdifferentiableAt (by simp)) (X x)

omit [T2Space M] [SecondCountableTopology M] in
/-- Characterization of `[X, Y]` via a torsion-free connection. -/
lemma lieBracket_deriv_char (conn : AffineConnection d M) (htf : IsTorsionFree d conn)
    (X Y : VectorField d M) :
    let Z := conn.nabla X Y - conn.nabla Y X
    ∀ (f : SmoothFun d M) (x : M),
      dirDeriv d Z f x = dirDeriv d X (dirDeriv d Y f) x - dirDeriv d Y (dirDeriv d X f) x :=
  fun f x => htf X Y f x

/-- Smooth functions separate tangent vectors at every point `x ∈ M`. -/
lemma tangent_eq_of_dirDeriv_eq {Z₁ Z₂ : VectorField d M} {x : M}
    (h : ∀ f : SmoothFun d M, dirDeriv d Z₁ f x = dirDeriv d Z₂ f x) :
    Z₁ x = Z₂ x := by
  obtain ⟨B, _⟩ := ChartBall.exists_sub (d := d) (M := M) x isOpen_univ (Set.mem_univ x)
  have hxe : x ∈ B.e.source := B.U1_sub_source B.center_mem_U1
  have hcoord : ∀ i : Fin d,
      toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (Z₁ x)) i =
        toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (Z₂ x)) i := by
    intro i
    let proj : Euc d →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    let f : SmoothFun d M := B.bumpFun proj proj.contDiff.contDiffOn
    have hev : f ∘ B.e.symm =ᶠ[nhds (B.e x)] proj :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self B.hr))
        fun y hy => by
          simp only [Function.comp, f, B.bumpFun_eq_on_U1 _ _ (B.symm_mem_U1 hy),
            B.e.right_inv (B.ball1_sub_target hy)]
    have hfd : fderiv ℝ (f ∘ B.e.symm) (B.e x) = proj :=
      hev.fderiv_eq.trans proj.fderiv
    have eval_k : ∀ Z : VectorField d M,
        dirDeriv d Z f x = toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (Z x)) i := fun Z => by
      dsimp only [dirDeriv]
      rw [B.mfderiv_real_eq_fderiv hxe ((f.contMDiff x).mdifferentiableAt (by simp)) (Z x), hfd]
      rfl
    rw [← eval_k Z₁, ← eval_k Z₂, h f]
  rw [B.tangent_eq_sum_partialAt hxe (Z₁ x), B.tangent_eq_sum_partialAt hxe (Z₂ x)]
  exact Finset.sum_congr rfl fun i _ => by rw [hcoord i]

/-- Every tangent vector `v ∈ T_x M` extends to a global smooth vector field `Z` with `Z x = v`. -/
lemma exists_vectorField_eq (x : M) (v : TangentSpace (𝓡 d) x) :
    ∃ Z : VectorField d M, Z x = v := by
  obtain ⟨B, _⟩ := ChartBall.exists_sub (d := d) (M := M) x isOpen_univ (Set.mem_univ x)
  have hxe : x ∈ B.e.source := B.U1_sub_source B.center_mem_U1
  let ξ : Euc d := toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x v)
  refine ⟨∑ i : Fin d, ξ i • B.coordField i, ?_⟩
  have heval : ∀ s : Finset (Fin d),
      (∑ i ∈ s, ξ i • B.coordField i : VectorField d M) x =
        ∑ i ∈ s, ξ i • B.coordField i x := by
    intro s; induction s using Finset.induction_on with
    | empty => rfl
    | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has]
      change ξ a • B.coordField a x + (∑ i ∈ s, ξ i • B.coordField i : VectorField d M) x = _
      rw [ih]
  rw [heval]
  simp only [B.coordField_eq_on_U1 _ B.center_mem_U1]
  exact (B.tangent_eq_sum_partialAt hxe v).symm

/-- Uniqueness of the Levi-Civita connection (Koszul's formula) on any pseudo-Riemannian
manifold `(M, m)`. -/
lemma leviCivita_unique {m : Sym2Section d M} (hm : IsNondegenerate d m)
    {conn₁ conn₂ : AffineConnection d M}
    (h1 : IsLeviCivita d m conn₁) (h2 : IsLeviCivita d m conn₂)
    (X Y : VectorField d M) : conn₁.nabla X Y = conn₂.nabla X Y := by
  ext x
  have hbr : ∀ A B : VectorField d M,
      (conn₁.nabla A B - conn₁.nabla B A) x = (conn₂.nabla A B - conn₂.nabla B A) x :=
    fun A B => tangent_eq_of_dirDeriv_eq fun f => (h1.1 A B f x).trans (h2.1 A B f x).symm
  have hkoszul : ∀ (c : AffineConnection d M), IsLeviCivita d m c → ∀ Z : VectorField d M,
      2 * (m.val x).1 (c.nabla X Y x) (Z x) =
        dirDeriv d X (fun y => (m.val y).1 (Y y) (Z y)) x +
        dirDeriv d Y (fun y => (m.val y).1 (Z y) (X y)) x -
        dirDeriv d Z (fun y => (m.val y).1 (X y) (Y y)) x +
        (m.val x).1 ((c.nabla X Y - c.nabla Y X) x) (Z x) -
        (m.val x).1 ((c.nabla Y Z - c.nabla Z Y) x) (X x) +
        (m.val x).1 ((c.nabla Z X - c.nabla X Z) x) (Y x) := by
    intro c hc Z
    have e1 := hc.2 X Y Z x
    have e2 := hc.2 Y Z X x
    have e3 := hc.2 Z X Y x
    have sym : ∀ u v : TangentSpace (𝓡 d) x, (m.val x).1 u v = (m.val x).1 v u := (m.val x).2
    have sub_apply : ∀ A B : VectorField d M, (A - B) x = A x - B x := fun _ _ => rfl
    simp only [sub_apply, map_sub, LinearMap.sub_apply]
    rw [e1, e2, e3]
    have s1 := sym (Z x) (c.nabla Y X x)
    have s2 := sym (c.nabla Z X x) (Y x)
    have s3 := sym (c.nabla Z Y x) (X x)
    have s4 := sym (c.nabla Y Z x) (X x)
    have s5 := sym (c.nabla X Z x) (Y x)
    linarith
  have hdiff : conn₁.nabla X Y x - conn₂.nabla X Y x = 0 := by
    refine hm x _ fun v => ?_
    obtain ⟨Z, rfl⟩ := exists_vectorField_eq x v
    have k1 := hkoszul conn₁ h1 Z
    have k2 := hkoszul conn₂ h2 Z
    rw [hbr X Y, hbr Y Z, hbr Z X] at k1
    rw [map_sub, LinearMap.sub_apply]
    linarith
  exact sub_eq_zero.mp hdiff

/-- Local chart metric matrix `G_{ij}(y) = m(e.symm y)(∂_i, ∂_j)` on `B.ball1`. -/
noncomputable def chartMetricMat {p : M} (B : ChartBall d M p) (m : Sym2Section d M)
    (y : Euc d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => (m.val (B.e.symm y)).1 (B.coordField i (B.e.symm y)) (B.coordField j (B.e.symm y))

omit [SecondCountableTopology M] in
lemma chartMetricMat_symm {p : M} (B : ChartBall d M p) (m : Sym2Section d M) (y : Euc d) :
    (chartMetricMat B m y).IsSymm := by
  ext i j; exact (m.val (B.e.symm y)).2 _ _

omit [SecondCountableTopology M] in
lemma chartMetricMat_smooth {p : M} (B : ChartBall d M p) (m : Sym2Section d M) (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun y => chartMetricMat B m y i j) B.ball1 :=
  ((m.smooth_eval (B.coordField i) (B.coordField j)).comp_contMDiffOn
    (B.contMDiffOn_e_symm.mono B.ball1_sub_target)).contDiffOn

omit [SecondCountableTopology M] in
lemma chartMetricMat_eval {p : M} (B : ChartBall d M p) (m : Sym2Section d M)
    {x : M} (hx : x ∈ B.U1) (u v : TangentSpace (𝓡 d) x) :
    (m.val x).1 u v =
      ∑ i : Fin d, ∑ j : Fin d,
        chartMetricMat B m (B.e x) i j *
          toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x u) i *
          toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x v) j := by
  have hxe : x ∈ B.e.source := B.U1_sub_source hx
  have hleft : B.e.symm (B.e x) = x := B.e.left_inv hxe
  have hG : ∀ i j : Fin d,
      chartMetricMat B m (B.e x) i j = (m.val x).1 (B.partialAt i x) (B.partialAt j x) := by
    intro i j
    dsimp only [chartMetricMat]
    rw [hleft, B.coordField_eq_on_U1 i hx, B.coordField_eq_on_U1 j hx]
  conv_lhs => rw [B.tangent_eq_sum_partialAt hxe u, B.tangent_eq_sum_partialAt hxe v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hG,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [SecondCountableTopology M] in
lemma chartMetricMat_det_ne_zero {p : M} (B : ChartBall d M p) {m : Sym2Section d M}
    (hm : IsNondegenerate d m) {y : Euc d} (hy : y ∈ B.ball1) :
    (chartMetricMat B m y).det ≠ 0 := by
  have hinj : Function.Injective (Matrix.mulVecLin (chartMetricMat B m y)) := by
    intro w₁ w₂ hw
    let w := w₁ - w₂
    have hw0 : chartMetricMat B m y *ᵥ w = 0 := by
      have : Matrix.mulVecLin (chartMetricMat B m y) w = 0 := by
        simp [w, map_sub, hw]
      exact this
    let x := B.e.symm y
    have hxU1 : x ∈ B.U1 := B.symm_mem_U1 hy
    have hxe : x ∈ B.e.source := B.U1_sub_source hxU1
    have hright : B.e x = y := B.e.right_inv (B.ball1_sub_target hy)
    let u : TangentSpace (𝓡 d) x := ∑ i : Fin d, w i • B.partialAt i x
    have hmu : ∀ k : Fin d, toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x u) k = w k := fun k => by
      have : toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x u) = ∑ i : Fin d, w i • eucBasis d i := by
        have hm1 : mfderiv (𝓡 d) (𝓡 d) B.e x u =
            ∑ i : Fin d, w i • mfderiv (𝓡 d) (𝓡 d) B.e x (B.partialAt i x) := by
          simp only [u, map_sum, map_smul]
        exact (congrArg toEuc hm1).trans
          (Finset.sum_congr rfl fun i _ => congrArg (w i • ·) (B.mfderiv_e_partialAt i hxe))
      rw [this]; simp [eucBasis, Pi.single_apply]
    have hu0 : u = 0 := hm x u fun v => by
      rw [chartMetricMat_eval B m hxU1 u v]
      have hsub : ∀ i j : Fin d,
          chartMetricMat B m (B.e x) i j * toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x u) i *
              toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x v) j =
            chartMetricMat B m y i j * w i * toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x v) j :=
        fun i j => by rw [hright]; exact congrArg (fun t => chartMetricMat B m y i j * t * _) (hmu i)
      simp only [hsub]
      have hsw : ∀ j : Fin d, (∑ i : Fin d, chartMetricMat B m y i j * w i) = 0 := fun j => by
        have := congrFun hw0 j
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
        rw [← this]
        exact Finset.sum_congr rfl fun i _ => by
          rw [(chartMetricMat_symm B m y).apply j i]
      calc (∑ i, ∑ j, chartMetricMat B m y i j * w i * toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x v) j)
          = ∑ j, (∑ i, chartMetricMat B m y i j * w i) *
              toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x v) j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm
        _ = 0 := by simp [hsw]
    have hw_zero : w = 0 := by
      ext k
      have hk := hmu k
      rw [hu0] at hk
      have h0 : toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x 0) = 0 :=
        map_zero (mfderiv (𝓡 d) (𝓡 d) B.e x)
      rw [h0] at hk; exact hk.symm
    exact sub_eq_zero.mp hw_zero
  rcases Matrix.mulVec_injective_iff_isUnit.mp hinj with ⟨u, hu⟩
  intro hdet0
  have h1 : (u.val * u.inv).det = 1 := by rw [u.val_inv, Matrix.det_one]
  rw [Matrix.det_mul, hu, hdet0, zero_mul] at h1
  exact zero_ne_one h1

/-- Local Christoffel symbols `Γ^k_{ij}(y)` of `m` on `B.ball1`. -/
noncomputable def chartChristoffel {p : M} (B : ChartBall d M p) (m : Sym2Section d M)
    (y : Euc d) (i j k : Fin d) : ℝ :=
  let G := chartMetricMat B m
  let dG : Fin d → Fin d → Fin d → ℝ :=
    fun a b c => fderiv ℝ (fun z => G z b c) y (eucBasis d a)
  (2 : ℝ)⁻¹ * ∑ l : Fin d, (G y)⁻¹ k l * (dG i j l + dG j i l - dG l i j)

omit [SecondCountableTopology M] in
lemma chartChristoffel_symm {p : M} (B : ChartBall d M p) (m : Sym2Section d M)
    (y : Euc d) (i j k : Fin d) :
    chartChristoffel B m y i j k = chartChristoffel B m y j i k := by
  have hsym : ∀ b c : Fin d, (fun z => chartMetricMat B m z b c) =
      (fun z => chartMetricMat B m z c b) :=
    fun b c => funext fun z => (chartMetricMat_symm B m z).apply c b
  simp only [chartChristoffel]
  congr 1; refine Finset.sum_congr rfl fun l _ => ?_
  rw [hsym i j]; ring

omit [SecondCountableTopology M] in
lemma chartChristoffel_metric {p : M} (B : ChartBall d M p) {m : Sym2Section d M}
    (hm : IsNondegenerate d m) {y : Euc d} (hy : y ∈ B.ball1) (i j k : Fin d) :
    (∑ l : Fin d, chartChristoffel B m y i j l * chartMetricMat B m y l k) +
      (∑ l : Fin d, chartChristoffel B m y i k l * chartMetricMat B m y j l) =
      fderiv ℝ (fun z => chartMetricMat B m z j k) y (eucBasis d i) := by
  let G := chartMetricMat B m
  let dG : Fin d → Fin d → Fin d → ℝ :=
    fun a b c => fderiv ℝ (fun z => G z b c) y (eucBasis d a)
  have hdG_sym : ∀ a b c : Fin d, dG a b c = dG a c b := fun a b c => by
    have : (fun z => G z b c) = (fun z => G z c b) :=
      funext fun z => (chartMetricMat_symm B m z).apply c b
    simp only [dG, this]
  have hdet : IsUnit (G y).det := isUnit_iff_ne_zero.mpr (chartMetricMat_det_ne_zero B hm hy)
  have hmul_inv : G y * (G y)⁻¹ = 1 := Matrix.mul_nonsing_inv (G y) hdet
  have hcontract : ∀ a b c : Fin d,
      (∑ l : Fin d, chartChristoffel B m y a b l * G y l c) =
        (2 : ℝ)⁻¹ * (dG a b c + dG b a c - dG c a b) := by
    intro a b c
    change (∑ l : Fin d, ((2 : ℝ)⁻¹ * ∑ q : Fin d,
        (G y)⁻¹ l q * (dG a b q + dG b a q - dG q a b)) * G y l c) = _
    have hpull : (∑ l : Fin d, ((2 : ℝ)⁻¹ * ∑ q : Fin d,
          (G y)⁻¹ l q * (dG a b q + dG b a q - dG q a b)) * G y l c) =
        (2 : ℝ)⁻¹ * ∑ q : Fin d, ∑ l : Fin d,
          (G y)⁻¹ l q * (dG a b q + dG b a q - dG q a b) * G y l c := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [hpull]; congr 1
    have : ∀ q : Fin d, (∑ l : Fin d, (G y)⁻¹ l q * (dG a b q + dG b a q - dG q a b) * G y l c) =
        (G y * (G y)⁻¹) c q * (dG a b q + dG b a q - dG q a b) := fun q => by
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hgl : G y l c = G y c l := (chartMetricMat_symm B m y).apply c l
      rw [hgl]; ring
    simp only [this, hmul_inv, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h2 : (∑ l : Fin d, chartChristoffel B m y i k l * G y j l) =
      (∑ l : Fin d, chartChristoffel B m y i k l * G y l j) :=
    Finset.sum_congr rfl fun l _ => by dsimp only [G]; rw [(chartMetricMat_symm B m y).apply l j]
  change (∑ l, chartChristoffel B m y i j l * G y l k) +
    (∑ l, chartChristoffel B m y i k l * G y j l) = dG i j k
  rw [h2, hcontract i j k, hcontract i k j, hdG_sym i k j, hdG_sym k i j, hdG_sym j i k]
  ring

omit [SecondCountableTopology M] in
lemma chartChristoffel_smooth {p : M} (B : ChartBall d M p) {m : Sym2Section d M}
    (hm : IsNondegenerate d m) (i j k : Fin d) :
    ContDiffOn ℝ ∞ (fun y => chartChristoffel B m y i j k) B.ball1 := by
  have hdG : ∀ a b c : Fin d, ContDiffOn ℝ ∞
      (fun y => fderiv ℝ (fun z => chartMetricMat B m z b c) y (eucBasis d a)) B.ball1 := by
    intro a b c
    have hf : ContDiffOn ℝ ∞ (fderiv ℝ (fun z => chartMetricMat B m z b c)) B.ball1 :=
      (chartMetricMat_smooth B m b c).fderiv_of_isOpen Metric.isOpen_ball (show ∞ + 1 ≤ ∞ by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ (eucBasis d a)).contDiff.comp_contDiffOn hf
  have hinv : ∀ l : Fin d, ContDiffOn ℝ ∞ (fun y => (chartMetricMat B m y)⁻¹ k l) B.ball1 :=
    fun l => contDiffOn_matrix_inv_entry (chartMetricMat_smooth B m)
      (fun _ hy => chartMetricMat_det_ne_zero B hm hy) k l
  exact contDiffOn_const.mul (ContDiffOn.sum fun l _ =>
    (hinv l).mul (((hdG i j l).add (hdG j i l)).sub (hdG l i j)))

/-- Local covariant derivative `(∇^B_X Y)(x)` on `B.U1`. -/
noncomputable def chartLocNabla {p : M} (B : ChartBall d M p) (m : Sym2Section d M)
    (X Y : VectorField d M) (x : M) : TangentSpace (𝓡 d) x :=
  let ξ : Euc d := toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (X x))
  let η : M → Euc d := fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y z))
  let w : Euc d := (WithLp.equiv 2 (Fin d → ℝ)).symm fun k =>
    dirDeriv d X (fun z => (η z) k) x +
      ∑ i : Fin d, ∑ j : Fin d, ξ i * (η x) j * chartChristoffel B m (B.e x) i j k
  mfderiv (𝓡 d) (𝓡 d) B.e.symm (B.e x) w

omit [SecondCountableTopology M] in
lemma chartLocNabla_smooth {p : M} (B : ChartBall d M p) {m : Sym2Section d M}
    (hm : IsNondegenerate d m) (X Y : VectorField d M) :
    ContMDiffOn (𝓡 d) (𝓡 d).tangent ∞
      (fun x => Bundle.TotalSpace.mk' (Euc d) x (chartLocNabla B m X Y x)) B.U1 := by
  have hX : ContMDiffOn (𝓡 d) (𝓡 d) ∞ (fun x => mfderiv (𝓡 d) (𝓡 d) B.e x (X x)) B.U1 :=
    (B.contMDiffOn_vecCoords X).mono (B.U1_sub_U2.trans B.U2_sub_U3)
  have hY : ContMDiffOn (𝓡 d) (𝓡 d) ∞ (fun x => mfderiv (𝓡 d) (𝓡 d) B.e x (Y x)) B.U1 :=
    (B.contMDiffOn_vecCoords Y).mono (B.U1_sub_U2.trans B.U2_sub_U3)
  let η : M → Euc d := fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y z))
  have hsum : ∀ (s : Finset (Fin d)) (g : Fin d → M → ℝ),
      (∀ a ∈ s, ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞ (g a) B.U1) →
      ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞ (fun x => ∑ a ∈ s, g a x) B.U1 := by
    intro s g hg; induction s using Finset.induction_on with
    | empty => simpa using contMDiffOn_const
    | insert a s has ih =>
      simp only [Finset.sum_insert has]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))
  have hw_coord : ∀ k : Fin d, ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞
      (fun x => dirDeriv d X (fun z => (η z) k) x +
        ∑ i : Fin d, ∑ j : Fin d,
          toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (X x)) i * (η x) j *
            chartChristoffel B m (B.e x) i j k) B.U1 := by
    intro k
    have hηk_chart : ContDiffOn ℝ ∞ ((fun z => (η z) k) ∘ B.e.symm) B.ball1 :=
      (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contMDiff.comp_contMDiffOn hY).comp
        (B.contMDiffOn_e_symm.mono B.ball1_sub_target)
        (fun _ hy => B.symm_mem_U1 hy)).contDiffOn
    have hdη : ContMDiffOn (𝓡 d) 𝓘(ℝ, Euc d →L[ℝ] ℝ) ∞
        (fun x => fderiv ℝ ((fun z => (η z) k) ∘ B.e.symm) (B.e x)) B.U1 :=
      (hηk_chart.fderiv_of_isOpen Metric.isOpen_ball (show ∞ + 1 ≤ ∞ by simp)).contMDiffOn.comp
        (B.contMDiffOn_e.mono B.U1_sub_source) (fun _ hx => B.map_mem_ball1 hx)
    have hdir : ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞ (fun x => dirDeriv d X (fun z => (η z) k) x) B.U1 := by
      refine (isBoundedBilinearMap_apply.contDiff.contMDiff.comp_contMDiffOn
        (hdη.prodMk_space hX)).congr fun x hx => ?_
      have hdiff : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ) (fun z => (η z) k) x :=
        ((((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contMDiff.comp_contMDiffOn hY).contMDiffAt
          (B.isOpen_U1.mem_nhds hx)).mdifferentiableAt (by simp))
      exact B.mfderiv_real_eq_fderiv (B.U1_sub_source hx) hdiff (X x)
    have hchr : ∀ i j : Fin d,
        ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞ (fun x => chartChristoffel B m (B.e x) i j k) B.U1 :=
      fun i j => (chartChristoffel_smooth B hm i j k).contMDiffOn.comp
        (B.contMDiffOn_e.mono B.U1_sub_source) (fun _ hx => B.map_mem_ball1 hx)
    refine hdir.add (hsum Finset.univ _ fun i _ => hsum Finset.univ _ fun j _ => ?_)
    exact contMDiffOn_real_mul
      (contMDiffOn_real_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp_contMDiffOn hX)
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contMDiff.comp_contMDiffOn hY))
      (hchr i j)
  let mkCoord : Fin d → ℝ →L[ℝ] Euc d :=
    fun k => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (eucBasis d k)
  have hw_sum : ∀ (s : Finset (Fin d)) (g : Fin d → M → Euc d),
      (∀ k ∈ s, ContMDiffOn (𝓡 d) (𝓡 d) ∞ (g k) B.U1) →
      ContMDiffOn (𝓡 d) (𝓡 d) ∞ (fun x => ∑ k ∈ s, g k x) B.U1 := by
    intro s g hg; induction s using Finset.induction_on with
    | empty => simpa using contMDiffOn_const
    | insert a s has ih =>
      simp only [Finset.sum_insert has]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun b hb => hg b (Finset.mem_insert_of_mem hb))
  have hw : ContMDiffOn (𝓡 d) (𝓡 d) ∞
      (fun x => (WithLp.equiv 2 (Fin d → ℝ)).symm fun k =>
        dirDeriv d X (fun z => (η z) k) x +
          ∑ i : Fin d, ∑ j : Fin d,
            toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (X x)) i * (η x) j *
              chartChristoffel B m (B.e x) i j k) B.U1 := by
    refine (hw_sum Finset.univ (fun k x => mkCoord k (dirDeriv d X (fun z => (η z) k) x +
        ∑ i : Fin d, ∑ j : Fin d,
          toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (X x)) i * (η x) j *
            chartChristoffel B m (B.e x) i j k))
      fun k _ => (mkCoord k).contDiff.contMDiff.comp_contMDiffOn (hw_coord k)).congr fun x _ => ?_
    ext j; simp [mkCoord, eucBasis, Pi.single_apply]
  exact B.contMDiffOn_pullback_vec (B.U1_sub_U2.trans B.U2_sub_U3) hw

omit [SecondCountableTopology M] in
lemma mfderiv_e_chartLocNabla {p : M} (B : ChartBall d M p) (m : Sym2Section d M)
    (X Y : VectorField d M) {x : M} (hx : x ∈ B.U1) (k : Fin d) :
    toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (chartLocNabla B m X Y x)) k =
      dirDeriv d X (fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y z)) k) x +
        ∑ i : Fin d, ∑ j : Fin d,
          toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (X x)) i *
          toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (Y x)) j *
          chartChristoffel B m (B.e x) i j k := by
  have hxe : x ∈ B.e.source := B.U1_sub_source hx
  have hy : B.e x ∈ B.e.target := B.e.map_source hxe
  have hleft : B.e.symm (B.e x) = x := B.e.left_inv hxe
  have happ := congrArg (fun v : Euc d => v k) (B.mfderiv_e_comp_symm_apply hy
    ((WithLp.equiv 2 (Fin d → ℝ)).symm fun k =>
      dirDeriv d X (fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y z)) k) x +
        ∑ i, ∑ j, toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (X x)) i *
          toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (Y x)) j *
          chartChristoffel B m (B.e x) i j k))
  change toEuc (mfderiv (𝓡 d) (𝓡 d) B.e (B.e.symm (B.e x)) (chartLocNabla B m X Y x)) k = _ at happ
  rwa [hleft] at happ

omit [SecondCountableTopology M] in
lemma chartLocNabla_algebraic {p : M} (B : ChartBall d M p) (m : Sym2Section d M)
    {x : M} (hx : x ∈ B.U1) :
    (∀ X₁ X₂ Y, chartLocNabla B m (X₁ + X₂) Y x =
      chartLocNabla B m X₁ Y x + chartLocNabla B m X₂ Y x) ∧
    (∀ (f : SmoothFun d M) X Y, chartLocNabla B m (smulField d f X) Y x =
      f x • chartLocNabla B m X Y x) ∧
    (∀ X Y₁ Y₂, chartLocNabla B m X (Y₁ + Y₂) x =
      chartLocNabla B m X Y₁ x + chartLocNabla B m X Y₂ x) ∧
    (∀ X (f : SmoothFun d M) Y, chartLocNabla B m X (smulField d f Y) x =
      dirDeriv d X f x • Y x + f x • chartLocNabla B m X Y x) := by
  have hxe : x ∈ B.e.source := B.U1_sub_source hx
  have vec_diff : ∀ (Y : VectorField d M) (k : Fin d),
      MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ)
        (fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y z)) k) x := fun Y k =>
    ((((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contMDiff.comp_contMDiffOn
      (B.contMDiffOn_vecCoords Y)).contMDiffAt
      (B.isOpen_U3.mem_nhds (B.U2_sub_U3 (B.U1_sub_U2 hx)))).mdifferentiableAt (by simp))
  have eq_of_coords : ∀ u v : TangentSpace (𝓡 d) x,
      (∀ k : Fin d, toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x u) k =
        toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x v) k) → u = v := fun u v hc => by
    rw [B.tangent_eq_sum_partialAt hxe u, B.tangent_eq_sum_partialAt hxe v]
    exact Finset.sum_congr rfl fun k _ => by rw [hc k]
  refine ⟨fun X₁ X₂ Y => eq_of_coords _ _ fun k => ?_,
          fun f X Y => eq_of_coords _ _ fun k => ?_,
          fun X Y₁ Y₂ => eq_of_coords _ _ fun k => ?_,
          fun X f Y => eq_of_coords _ _ fun k => ?_⟩
  · have hadd : (X₁ + X₂) x = X₁ x + X₂ x := rfl
    have hdd : dirDeriv d (X₁ + X₂) (fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y z)) k) x =
        dirDeriv d X₁ (fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y z)) k) x +
        dirDeriv d X₂ (fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y z)) k) x :=
      map_add (mfderiv (𝓡 d) 𝓘(ℝ, ℝ) _ x) (X₁ x) (X₂ x)
    rw [B.toEuc_mfderiv_add, PiLp.add_apply, mfderiv_e_chartLocNabla B m _ _ hx k,
      mfderiv_e_chartLocNabla B m _ _ hx k, mfderiv_e_chartLocNabla B m _ _ hx k,
      hdd, hadd, B.toEuc_mfderiv_add, add_add_add_comm]
    congr 1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by
        simp only [PiLp.add_apply]; ring
  · have hsm : smulField d f X x = f x • X x := rfl
    rw [B.toEuc_mfderiv_smul, PiLp.smul_apply, smul_eq_mul,
      mfderiv_e_chartLocNabla B m _ _ hx k, mfderiv_e_chartLocNabla B m _ _ hx k,
      dirDeriv_smulField, hsm, B.toEuc_mfderiv_smul, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [PiLp.smul_apply, smul_eq_mul]; ring
  · have hfn : ∀ k, (fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z ((Y₁ + Y₂) z)) k) =
        (fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y₁ z)) k +
          toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y₂ z)) k) := fun k => funext fun z => by
      change toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y₁ z + Y₂ z)) k = _
      rw [B.toEuc_mfderiv_add, PiLp.add_apply]
    have hadd_d : dirDeriv d X (fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z ((Y₁ + Y₂) z)) k) x =
        dirDeriv d X (fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y₁ z)) k) x +
        dirDeriv d X (fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y₂ z)) k) x := by
      have g1 := vec_diff Y₁ k; have g2 := vec_diff Y₂ k
      have g12 : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ)
          (fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y₁ z)) k +
            toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y₂ z)) k) x :=
        ((((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contMDiff.comp_contMDiffOn
            (B.contMDiffOn_vecCoords Y₁)).contMDiffAt
            (B.isOpen_U3.mem_nhds (B.U2_sub_U3 (B.U1_sub_U2 hx)))).add
          (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contMDiff.comp_contMDiffOn
            (B.contMDiffOn_vecCoords Y₂)).contMDiffAt
            (B.isOpen_U3.mem_nhds (B.U2_sub_U3 (B.U1_sub_U2 hx))))).mdifferentiableAt (by simp)
      rw [hfn k]
      rw [show dirDeriv d X _ x = _ from B.mfderiv_real_eq_fderiv hxe g12 (X x),
        show dirDeriv d X _ x = _ from B.mfderiv_real_eq_fderiv hxe g1 (X x),
        show dirDeriv d X _ x = _ from B.mfderiv_real_eq_fderiv hxe g2 (X x)]
      have hy : B.e x ∈ B.e.target := B.e.map_source hxe
      have hleft : B.e.symm (B.e x) = x := B.e.left_inv hxe
      have d1 : DifferentiableAt ℝ
          ((fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y₁ z)) k) ∘ B.e.symm) (B.e x) :=
        ((hleft.symm ▸ g1).comp (B.e x) ((B.contMDiffAt_e_symm hy).mdifferentiableAt (by simp))).differentiableAt
      have d2 : DifferentiableAt ℝ
          ((fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y₂ z)) k) ∘ B.e.symm) (B.e x) :=
        ((hleft.symm ▸ g2).comp (B.e x) ((B.contMDiffAt_e_symm hy).mdifferentiableAt (by simp))).differentiableAt
      change fderiv ℝ (((fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y₁ z)) k) ∘ B.e.symm) +
        ((fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y₂ z)) k) ∘ B.e.symm)) (B.e x) _ = _
      rw [(d1.hasFDerivAt.add d2.hasFDerivAt).fderiv, add_apply]
    have hYx : (Y₁ + Y₂) x = Y₁ x + Y₂ x := rfl
    rw [B.toEuc_mfderiv_add, PiLp.add_apply, mfderiv_e_chartLocNabla B m _ _ hx k,
      mfderiv_e_chartLocNabla B m _ _ hx k, mfderiv_e_chartLocNabla B m _ _ hx k,
      hadd_d, hYx, B.toEuc_mfderiv_add, add_add_add_comm]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [PiLp.add_apply]; ring
  · have hfn : (fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (smulField d f Y z)) k) =
        (fun z => f z * toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y z)) k) := funext fun z => by
      change toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (f z • Y z)) k = _
      rw [B.toEuc_mfderiv_smul, PiLp.smul_apply, smul_eq_mul]
    have hy : B.e x ∈ B.e.target := B.e.map_source hxe
    have hleft : B.e.symm (B.e x) = x := B.e.left_inv hxe
    have df : DifferentiableAt ℝ (f ∘ B.e.symm) (B.e x) :=
      ((hleft.symm ▸ ((f.contMDiff x).mdifferentiableAt (by simp))).comp (B.e x)
        ((B.contMDiffAt_e_symm hy).mdifferentiableAt (by simp))).differentiableAt
    have dg : DifferentiableAt ℝ
        ((fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y z)) k) ∘ B.e.symm) (B.e x) :=
      ((hleft.symm ▸ vec_diff Y k).comp (B.e x)
        ((B.contMDiffAt_e_symm hy).mdifferentiableAt (by simp))).differentiableAt
    have hmul_md : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ)
        (fun z => f z * toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y z)) k) x :=
      ((contMDiffOn_real_mul f.contMDiff.contMDiffOn
        ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contMDiff.comp_contMDiffOn
          (B.contMDiffOn_vecCoords Y)) |>.contMDiffAt
        (B.isOpen_U3.mem_nhds (B.U2_sub_U3 (B.U1_sub_U2 hx)))).mdifferentiableAt (by simp))
    have hmul_d : dirDeriv d X
        (fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (smulField d f Y z)) k) x =
        dirDeriv d X f x * toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (Y x)) k +
        f x * dirDeriv d X (fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y z)) k) x := by
      rw [hfn]
      rw [show dirDeriv d X _ x = _ from B.mfderiv_real_eq_fderiv hxe hmul_md (X x),
        show dirDeriv d X f x = _ from
          B.mfderiv_real_eq_fderiv hxe ((f.contMDiff x).mdifferentiableAt (by simp)) (X x),
        show dirDeriv d X _ x = _ from B.mfderiv_real_eq_fderiv hxe (vec_diff Y k) (X x)]
      change fderiv ℝ ((f ∘ B.e.symm) *
        ((fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y z)) k) ∘ B.e.symm)) (B.e x) _ = _
      rw [(df.hasFDerivAt.mul dg.hasFDerivAt).fderiv]
      simp only [add_apply, smul_apply, Function.comp_apply, smul_eq_mul]
      rw [hleft]; ring
    have hsmY : smulField d f Y x = f x • Y x := rfl
    rw [mfderiv_e_chartLocNabla B m X (smulField d f Y) hx k,
      B.toEuc_mfderiv_add, PiLp.add_apply, B.toEuc_mfderiv_smul, B.toEuc_mfderiv_smul,
      PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      mfderiv_e_chartLocNabla B m X Y hx k,
      hmul_d, hsmY, B.toEuc_mfderiv_smul, mul_add, add_assoc]
    congr 1; congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [PiLp.smul_apply, smul_eq_mul]; ring

lemma chartLocNabla_torsionFree {p : M} (B : ChartBall d M p) (m : Sym2Section d M)
    {x : M} (hx : x ∈ B.U1) (X Y : VectorField d M) (f : SmoothFun d M) :
    mfderiv (𝓡 d) 𝓘(ℝ, ℝ) f x (chartLocNabla B m X Y x - chartLocNabla B m Y X x) =
      dirDeriv d X (dirDeriv d Y f) x - dirDeriv d Y (dirDeriv d X f) x := by
  have hxe : x ∈ B.e.source := B.U1_sub_source hx
  have hyb : B.e x ∈ B.ball1 := B.map_mem_ball1 hx
  have hleft : B.e.symm (B.e x) = x := B.e.left_inv hxe
  let F : Euc d → ℝ := f ∘ B.e.symm
  let ξ : Euc d → Euc d := fun y => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e (B.e.symm y) (X (B.e.symm y)))
  let η : Euc d → Euc d := fun y => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e (B.e.symm y) (Y (B.e.symm y)))
  have hF : ContDiffOn ℝ ∞ F B.ball1 :=
    (f.contMDiff.comp_contMDiffOn (B.contMDiffOn_e_symm.mono B.ball1_sub_target)).contDiffOn
  have hξ : ContDiffOn ℝ ∞ ξ B.ball1 :=
    (B.contMDiffOn_vecCoords X |>.comp (B.contMDiffOn_e_symm.mono B.ball1_sub_target)
      fun _ hy => B.U2_sub_U3 (B.U1_sub_U2 (B.symm_mem_U1 hy))).contDiffOn
  have hη : ContDiffOn ℝ ∞ η B.ball1 :=
    (B.contMDiffOn_vecCoords Y |>.comp (B.contMDiffOn_e_symm.mono B.ball1_sub_target)
      fun _ hy => B.U2_sub_U3 (B.U1_sub_U2 (B.symm_mem_U1 hy))).contDiffOn
  -- Symmetric second derivative of `F` at `B.e x`:
  have hF_at : ContDiffAt ℝ ∞ F (B.e x) := hF.contDiffAt (Metric.isOpen_ball.mem_nhds hyb)
  have hsym2 : fderiv ℝ (fderiv ℝ F) (B.e x) (ξ (B.e x)) (η (B.e x)) =
      fderiv ℝ (fderiv ℝ F) (B.e x) (η (B.e x)) (ξ (B.e x)) :=
    (hF_at.of_le (by norm_cast : (2 : ℕ∞ω) ≤ ∞)).isSymmSndFDerivAt (by simp)
      (ξ (B.e x)) (η (B.e x))
  have hsecond : ∀ (A Bv : VectorField d M) (α β : Euc d → Euc d),
      (α = fun y => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e (B.e.symm y) (A (B.e.symm y)))) →
      (β = fun y => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e (B.e.symm y) (Bv (B.e.symm y)))) →
      ContDiffOn ℝ ∞ β B.ball1 →
      dirDeriv d A (dirDeriv d Bv f) x =
        fderiv ℝ (fderiv ℝ F) (B.e x) (α (B.e x)) (β (B.e x)) +
        fderiv ℝ F (B.e x) (fderiv ℝ β (B.e x) (α (B.e x))) := by
    intro A Bv α β hα hβ hβs
    rw [show dirDeriv d A (dirDeriv d Bv f) x = _ from
      B.mfderiv_real_eq_fderiv hxe (((contMDiff_dirDeriv Bv f) x).mdifferentiableAt (by simp)) (A x)]
    have hev : (dirDeriv d Bv f) ∘ B.e.symm =ᶠ[nhds (B.e x)]
        fun y => (fderiv ℝ F y) (β y) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hyb) fun y hy => by
        simp only [Function.comp, dirDeriv]
        rw [B.mfderiv_real_eq_fderiv (B.U1_sub_source (B.symm_mem_U1 hy))
          ((f.contMDiff _).mdifferentiableAt (by simp)), hβ,
          B.e.right_inv (B.ball1_sub_target hy)]; rfl
    have hd1 : DifferentiableAt ℝ (fderiv ℝ F) (B.e x) :=
      ((hF.fderiv_of_isOpen Metric.isOpen_ball (show ∞ + 1 ≤ ∞ by simp)).contDiffAt
        (Metric.isOpen_ball.mem_nhds hyb)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ β (B.e x) :=
      (hβs.contDiffAt (Metric.isOpen_ball.mem_nhds hyb)).differentiableAt (by simp)
    have hfb := (isBoundedBilinearMap_apply.hasFDerivAt (fderiv ℝ F (B.e x), β (B.e x))).comp
      (B.e x) (hd1.hasFDerivAt.prodMk hd2.hasFDerivAt)
    have hαx : toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (A x)) = α (B.e x) := by rw [hα]; dsimp only; rw [hleft]
    have hfb' : HasFDerivAt (fun y => (fderiv ℝ F y) (β y)) _ (B.e x) := hfb
    rw [hev.fderiv_eq, hfb'.fderiv, hαx]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      IsBoundedBilinearMap.deriv]
    exact add_comm _ _
  rw [hsecond X Y ξ η rfl rfl hη, hsecond Y X η ξ rfl rfl hξ, hsym2]
  have hrhs : (fderiv ℝ (fderiv ℝ F) (B.e x) (η (B.e x)) (ξ (B.e x)) +
        fderiv ℝ F (B.e x) (fderiv ℝ η (B.e x) (ξ (B.e x)))) -
      (fderiv ℝ (fderiv ℝ F) (B.e x) (η (B.e x)) (ξ (B.e x)) +
        fderiv ℝ F (B.e x) (fderiv ℝ ξ (B.e x) (η (B.e x)))) =
      fderiv ℝ F (B.e x)
        (fderiv ℝ η (B.e x) (ξ (B.e x)) - fderiv ℝ ξ (B.e x) (η (B.e x))) := by
    rw [map_sub]; ring
  rw [hrhs, B.mfderiv_real_eq_fderiv hxe ((f.contMDiff x).mdifferentiableAt (by simp))]
  congr 1
  ext k
  have hsub_e : toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x
        (chartLocNabla B m X Y x - chartLocNabla B m Y X x)) =
      toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (chartLocNabla B m X Y x)) -
      toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (chartLocNabla B m Y X x)) :=
    map_sub (mfderiv (𝓡 d) (𝓡 d) B.e x) _ _
  rw [hsub_e, PiLp.sub_apply, mfderiv_e_chartLocNabla B m X Y hx k,
    mfderiv_e_chartLocNabla B m Y X hx k]
  have hchr_eq : (∑ i : Fin d, ∑ j : Fin d,
        toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (X x)) i *
        toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (Y x)) j *
        chartChristoffel B m (B.e x) i j k) =
      (∑ i : Fin d, ∑ j : Fin d,
        toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (Y x)) i *
        toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (X x)) j *
        chartChristoffel B m (B.e x) i j k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [chartChristoffel_symm B m (B.e x) i j k]; ring
  have hcoord_d : ∀ (A Bv : VectorField d M) (α β : Euc d → Euc d),
      (α = fun y => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e (B.e.symm y) (A (B.e.symm y)))) →
      (β = fun y => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e (B.e.symm y) (Bv (B.e.symm y)))) →
      ContDiffOn ℝ ∞ β B.ball1 →
      dirDeriv d A (fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Bv z)) k) x =
        (fderiv ℝ β (B.e x) (α (B.e x)) : Euc d) k := by
    intro A Bv α β hα hβ hβs
    let pk : Euc d →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
    have hmd : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ)
        (fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Bv z)) k) x :=
      (((pk.contDiff.contMDiff.comp_contMDiffOn (B.contMDiffOn_vecCoords Bv)).contMDiffAt
        (B.isOpen_U3.mem_nhds (B.U2_sub_U3 (B.U1_sub_U2 hx)))).mdifferentiableAt (by simp))
    dsimp only [dirDeriv]
    rw [B.mfderiv_real_eq_fderiv hxe hmd]
    have hdβ : DifferentiableAt ℝ β (B.e x) :=
      (hβs.contDiffAt (Metric.isOpen_ball.mem_nhds hyb)).differentiableAt (by simp)
    have hcomp : ((fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Bv z)) k) ∘ B.e.symm) =
        pk ∘ β := funext fun y => by simp [hβ, pk]
    have hαx : toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (A x)) = α (B.e x) := by rw [hα]; dsimp only; rw [hleft]
    rw [hcomp, (pk.hasFDerivAt.comp (B.e x) hdβ.hasFDerivAt).fderiv, hαx]
    rfl
  rw [hchr_eq, hcoord_d X Y ξ η rfl rfl hη, hcoord_d Y X η ξ rfl rfl hξ, PiLp.sub_apply]
  ring

omit [SecondCountableTopology M] in
lemma chartLocNabla_metricCompat {p : M} (B : ChartBall d M p) {m : Sym2Section d M}
    (hm : IsNondegenerate d m) {x : M} (hx : x ∈ B.U1) (X Y Z : VectorField d M) :
    dirDeriv d X (fun z => (m.val z).1 (Y z) (Z z)) x =
      (m.val x).1 (chartLocNabla B m X Y x) (Z x) +
      (m.val x).1 (Y x) (chartLocNabla B m X Z x) := by
  have hxe : x ∈ B.e.source := B.U1_sub_source hx
  have hyb : B.e x ∈ B.ball1 := B.map_mem_ball1 hx
  have hleft : B.e.symm (B.e x) = x := B.e.left_inv hxe
  let G := chartMetricMat B m
  let ξ0 : Euc d := toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (X x))
  let η : Euc d → Euc d := fun y => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e (B.e.symm y) (Y (B.e.symm y)))
  let ζ : Euc d → Euc d := fun y => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e (B.e.symm y) (Z (B.e.symm y)))
  have hη : ContDiffOn ℝ ∞ η B.ball1 :=
    (B.contMDiffOn_vecCoords Y |>.comp (B.contMDiffOn_e_symm.mono B.ball1_sub_target)
      fun _ hy => B.U2_sub_U3 (B.U1_sub_U2 (B.symm_mem_U1 hy))).contDiffOn
  have hζ : ContDiffOn ℝ ∞ ζ B.ball1 :=
    (B.contMDiffOn_vecCoords Z |>.comp (B.contMDiffOn_e_symm.mono B.ball1_sub_target)
      fun _ hy => B.U2_sub_U3 (B.U1_sub_U2 (B.symm_mem_U1 hy))).contDiffOn
  have dη : ∀ j : Fin d, DifferentiableAt ℝ (fun y => (η y) j) (B.e x) := fun j =>
    (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hη).contDiffAt
      (Metric.isOpen_ball.mem_nhds hyb)).differentiableAt (by simp)
  have dζ : ∀ k : Fin d, DifferentiableAt ℝ (fun y => (ζ y) k) (B.e x) := fun k =>
    (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn hζ).contDiffAt
      (Metric.isOpen_ball.mem_nhds hyb)).differentiableAt (by simp)
  have dG : ∀ j k : Fin d, DifferentiableAt ℝ (fun y => G y j k) (B.e x) := fun j k =>
    ((chartMetricMat_smooth B m j k).contDiffAt
      (Metric.isOpen_ball.mem_nhds hyb)).differentiableAt (by simp)
  have hdir_η : ∀ j : Fin d,
      dirDeriv d X (fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y z)) j) x =
        fderiv ℝ (fun y => (η y) j) (B.e x) ξ0 := fun j => by
    have hmd : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ)
        (fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Y z)) j) x :=
      ((((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contMDiff.comp_contMDiffOn
        (B.contMDiffOn_vecCoords Y)).contMDiffAt
        (B.isOpen_U3.mem_nhds (B.U2_sub_U3 (B.U1_sub_U2 hx)))).mdifferentiableAt (by simp))
    exact B.mfderiv_real_eq_fderiv hxe hmd (X x)
  have hdir_ζ : ∀ k : Fin d,
      dirDeriv d X (fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Z z)) k) x =
        fderiv ℝ (fun y => (ζ y) k) (B.e x) ξ0 := fun k => by
    have hmd : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ)
        (fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (Z z)) k) x :=
      ((((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contMDiff.comp_contMDiffOn
        (B.contMDiffOn_vecCoords Z)).contMDiffAt
        (B.isOpen_U3.mem_nhds (B.U2_sub_U3 (B.U1_sub_U2 hx)))).mdifferentiableAt (by simp))
    exact B.mfderiv_real_eq_fderiv hxe hmd (X x)
  -- Differentiate `∑ j k, G y j k * η y j * ζ y k` at `B.e x` in direction `ξ0`:
  have hev : (fun z => (m.val z).1 (Y z) (Z z)) ∘ B.e.symm =ᶠ[nhds (B.e x)]
      fun y => ∑ j : Fin d, ∑ k : Fin d, G y j k * (η y) j * (ζ y) k :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hyb) fun y hy => by
      dsimp only [Function.comp]
      rw [chartMetricMat_eval B m (B.symm_mem_U1 hy)]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      dsimp only [G, η, ζ]; rw [B.e.right_inv (B.ball1_sub_target hy)]
  have hprod_deriv : HasFDerivAt
      (fun y => ∑ j : Fin d, ∑ k : Fin d, G y j k * (η y) j * (ζ y) k)
      (∑ j : Fin d, ∑ k : Fin d,
        (((η (B.e x)) j * (ζ (B.e x)) k) • fderiv ℝ (fun y => G y j k) (B.e x) +
          (G (B.e x) j k * (ζ (B.e x)) k) • fderiv ℝ (fun y => (η y) j) (B.e x) +
          (G (B.e x) j k * (η (B.e x)) j) • fderiv ℝ (fun y => (ζ y) k) (B.e x))) (B.e x) := by
    refine HasFDerivAt.fun_sum fun j _ => HasFDerivAt.fun_sum fun k _ => ?_
    refine (((dG j k).hasFDerivAt.mul (dη j).hasFDerivAt).mul
      (dζ k).hasFDerivAt).congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  dsimp only [dirDeriv]
  rw [B.mfderiv_real_eq_fderiv hxe (((m.smooth_eval Y Z) x).mdifferentiableAt (by simp)),
    hev.fderiv_eq, hprod_deriv.fderiv]
  simp only [sum_apply, add_apply,
    smul_apply, smul_eq_mul]
  -- Expand `fderiv G ξ0 = ∑ i, ξ0 i * ∂_i G` and substitute `chartChristoffel_metric`!
  have hdG_expand : ∀ j k : Fin d,
      fderiv ℝ (fun y => G y j k) (B.e x) ξ0 =
        ∑ i : Fin d, ξ0 i *
          ((∑ l, chartChristoffel B m (B.e x) i j l * G (B.e x) l k) +
           (∑ l, chartChristoffel B m (B.e x) i k l * G (B.e x) j l)) := fun j k => by
    conv_lhs => rw [euc_eq_sum_basis ξ0]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, ← chartChristoffel_metric B hm hyb i j k]
  have hηx : ∀ j, toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (Y x)) j = (η (B.e x)) j :=
    fun j => by dsimp only [η]; rw [hleft]
  have hζx : ∀ k, toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (Z x)) k = (ζ (B.e x)) k :=
    fun k => by dsimp only [ζ]; rw [hleft]
  rw [chartMetricMat_eval B m hx (chartLocNabla B m X Y x) (Z x),
    chartMetricMat_eval B m hx (Y x) (chartLocNabla B m X Z x)]
  have hdG_rw : ∀ j k : Fin d,
      (fderiv ℝ (fun y => G y j k) (B.e x)) (toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (X x))) =
        ∑ i : Fin d, ξ0 i *
          ((∑ l, chartChristoffel B m (B.e x) i j l * G (B.e x) l k) +
           (∑ l, chartChristoffel B m (B.e x) i k l * G (B.e x) j l)) := hdG_expand
  have hξ_rw : ∀ i : Fin d, toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x (X x)) i = ξ0 i := fun _ => rfl
  simp only [mfderiv_e_chartLocNabla B m _ _ hx, hdir_η, hdir_ζ, hηx, hζx, hdG_rw, hξ_rw,
    show chartMetricMat B m = G from rfl]
  change (∑ j, ∑ k,
      (η (B.e x) j * ζ (B.e x) k *
        ∑ i, ξ0 i * ((∑ l, chartChristoffel B m (B.e x) i j l * G (B.e x) l k) +
          (∑ l, chartChristoffel B m (B.e x) i k l * G (B.e x) j l)) +
       G (B.e x) j k * ζ (B.e x) k * fderiv ℝ (fun y => η y j) (B.e x) ξ0 +
       G (B.e x) j k * η (B.e x) j * fderiv ℝ (fun y => ζ y k) (B.e x) ξ0)) =
    (∑ l, ∑ k, G (B.e x) l k *
        (fderiv ℝ (fun y => η y l) (B.e x) ξ0 +
          ∑ i, ∑ j, ξ0 i * η (B.e x) j * chartChristoffel B m (B.e x) i j l) * ζ (B.e x) k) +
    (∑ j, ∑ l, G (B.e x) j l * η (B.e x) j *
        (fderiv ℝ (fun y => ζ y l) (B.e x) ξ0 +
          ∑ i, ∑ k, ξ0 i * ζ (B.e x) k * chartChristoffel B m (B.e x) i k l))
  simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  have eq1 : (∑ j, ∑ k, ∑ i, ∑ l,
      η (B.e x) j * ζ (B.e x) k * (ξ0 i * (chartChristoffel B m (B.e x) i j l * G (B.e x) l k))) =
      ∑ l, ∑ k, ∑ i, ∑ j,
        G (B.e x) l k * (ξ0 i * η (B.e x) j * chartChristoffel B m (B.e x) i j l) *
          ζ (B.e x) k := by
    calc _ = ∑ j, ∑ l, ∑ k, ∑ i,
            η (B.e x) j * ζ (B.e x) k *
              (ξ0 i * (chartChristoffel B m (B.e x) i j l * G (B.e x) l k)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ l, ∑ k, ∑ i, ∑ j,
            η (B.e x) j * ζ (B.e x) k *
              (ξ0 i * (chartChristoffel B m (B.e x) i j l * G (B.e x) l k)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have eq2 : (∑ j, ∑ k, ∑ i, ∑ l,
      η (B.e x) j * ζ (B.e x) k * (ξ0 i * (chartChristoffel B m (B.e x) i k l * G (B.e x) j l))) =
      ∑ j, ∑ l, ∑ i, ∑ k,
        G (B.e x) j l * η (B.e x) j *
          (ξ0 i * ζ (B.e x) k * chartChristoffel B m (B.e x) i k l) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    calc _ = ∑ l, ∑ i, ∑ k,
            η (B.e x) j * ζ (B.e x) k *
              (ξ0 i * (chartChristoffel B m (B.e x) i k l * G (B.e x) j l)) := by
          conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun k _ => by ring
  have eq3 : (∑ j, ∑ k, G (B.e x) j k * ζ (B.e x) k * fderiv ℝ (fun y => η y j) (B.e x) ξ0) =
      ∑ j, ∑ k, G (B.e x) j k * fderiv ℝ (fun y => η y j) (B.e x) ξ0 * ζ (B.e x) k :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [eq1, eq2, eq3]
  ring

/-- Fundamental theorem of pseudo-Riemannian geometry: every smooth non-degenerate symmetric
`2`-tensor `m` on `M` admits a global Levi-Civita connection `conn`. -/
lemma exists_leviCivita (m : Sym2Section d M) (hm : IsNondegenerate d m) :
    ∃ conn : AffineConnection d M, IsLeviCivita d m conn := by
  have _ : SigmaCompactSpace M := sigmaCompact_of_secondCountable d M
  choose B _ using fun p : M => ChartBall.exists_sub (d := d) (M := M) p isOpen_univ (Set.mem_univ p)
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 d)
    isClosed_univ (fun p : M => (B p).U1) (fun p => (B p).isOpen_U1)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, (B x).center_mem_U1⟩)
  have hfin : ∀ x : M, (Function.support fun p => ρ p x).Finite := fun x => by
    obtain ⟨V, hVx, hVf⟩ := ρ.locallyFinite x
    exact hVf.subset fun p hp => ⟨x, hp, mem_of_mem_nhds hVx⟩
  have hmem : ∀ p x : M, ρ p x ≠ 0 → x ∈ (B p).U1 :=
    fun p x hp => hρ_sub p (subset_tsupport (ρ p) hp)
  have hnab_smooth : ∀ X Y : VectorField d M,
      ContMDiff (𝓡 d) (𝓡 d).tangent ∞
        (fun x => Bundle.TotalSpace.mk' (Euc d) x
          (∑ᶠ p : M, ρ p x • chartLocNabla (B p) m X Y x)) := by
    intro X Y x0
    have hterm : ∀ p : M, ContMDiff (𝓡 d) (𝓡 d).tangent ∞
        (fun x => Bundle.TotalSpace.mk' (Euc d) x
          (ρ p x • chartLocNabla (B p) m X Y x)) := by
      intro p x
      by_cases hx : x ∈ (B p).U1
      · exact ((ρ p).contMDiff.contMDiffOn.smul_section
          (chartLocNabla_smooth (B p) hm X Y)).contMDiffAt ((B p).isOpen_U1.mem_nhds hx)
      · have hnot : x ∉ tsupport (ρ p) := fun hts => hx (hρ_sub p hts)
        exact ((0 : VectorField d M).contMDiff x).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isClosed_tsupport (ρ p) |>.isOpen_compl.mem_nhds hnot)
            fun z hz => by
              have hz0 : ρ p z = 0 := by by_contra hne; exact hz (subset_tsupport (ρ p) hne)
              simp [hz0])
    obtain ⟨V, hVx0, hVf⟩ := ρ.locallyFinite x0
    let secSum : Finset M → VectorField d M := fun t =>
      ∑ p ∈ t, (⟨fun x => ρ p x • chartLocNabla (B p) m X Y x, hterm p⟩ : VectorField d M)
    have heval : ∀ (t : Finset M) (x : M),
        secSum t x = ∑ p ∈ t, ρ p x • chartLocNabla (B p) m X Y x := by
      intro t x; classical induction t using Finset.induction_on with
      | empty => rfl
      | insert a t hat ih =>
        simp only [secSum, Finset.sum_insert hat]
        change ρ a x • _ + secSum t x = _; rw [ih]
    refine ((secSum hVf.toFinset).contMDiff x0).congr_of_eventuallyEq
      (Filter.eventually_of_mem hVx0 fun x hxV => ?_)
    ext
    · rfl
    · refine heq_of_eq ?_
      change (∑ᶠ p, ρ p x • chartLocNabla (B p) m X Y x) = secSum hVf.toFinset x
      rw [heval]
      refine finsum_eq_sum_of_support_subset _ fun p hp => hVf.mem_toFinset.mpr ?_
      exact ⟨x, fun h0 => hp (by simp [h0]), hxV⟩
  have sum_eq : ∀ (x : M) (F : M → TangentSpace (𝓡 d) x),
      ∑ᶠ p : M, ρ p x • F p = ∑ p ∈ (hfin x).toFinset, ρ p x • F p := fun x F =>
    finsum_eq_sum_of_support_subset _ fun p hp =>
      (hfin x).mem_toFinset.mpr fun h0 => hp (by simp [h0])
  have sum_one : ∀ x : M, ∑ p ∈ (hfin x).toFinset, ρ p x = 1 := fun x => by
    rw [← finsum_eq_sum_of_support_subset _ fun p hp => (hfin x).mem_toFinset.mpr hp]
    exact ρ.sum_eq_one (Set.mem_univ x)
  have on_supp : ∀ (x : M) {p : M}, p ∈ (hfin x).toFinset → x ∈ (B p).U1 :=
    fun x {p} hp => hmem p x ((hfin x).mem_toFinset.mp hp)
  let conn : AffineConnection d M :=
    { nabla := fun X Y => ⟨fun x => ∑ᶠ p, ρ p x • chartLocNabla (B p) m X Y x, hnab_smooth X Y⟩
      add_left := fun X₁ X₂ Y => by
        ext x
        change (∑ᶠ p, ρ p x • chartLocNabla (B p) m _ _ x) =
          (∑ᶠ p, ρ p x • chartLocNabla (B p) m _ _ x) + (∑ᶠ p, ρ p x • chartLocNabla (B p) m _ _ x)
        rw [sum_eq, sum_eq, sum_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(chartLocNabla_algebraic (B p) m (on_supp x hp)).1, smul_add]
      smul_left := fun f X Y => by
        ext x
        change (∑ᶠ p, ρ p x • chartLocNabla (B p) m _ _ x) =
          f x • (∑ᶠ p, ρ p x • chartLocNabla (B p) m _ _ x)
        rw [sum_eq, sum_eq, Finset.smul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(chartLocNabla_algebraic (B p) m (on_supp x hp)).2.1, smul_comm]
      add_right := fun X Y₁ Y₂ => by
        ext x
        change (∑ᶠ p, ρ p x • chartLocNabla (B p) m _ _ x) =
          (∑ᶠ p, ρ p x • chartLocNabla (B p) m _ _ x) + (∑ᶠ p, ρ p x • chartLocNabla (B p) m _ _ x)
        rw [sum_eq, sum_eq, sum_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(chartLocNabla_algebraic (B p) m (on_supp x hp)).2.2.1, smul_add]
      leibniz := fun X f Y x => by
        change ∑ᶠ p, _ = dirDeriv d X f x • Y x + f x • ∑ᶠ p, _
        rw [sum_eq, sum_eq, Finset.smul_sum]
        have : ∀ p ∈ (hfin x).toFinset,
            ρ p x • chartLocNabla (B p) m X (smulField d f Y) x =
              (ρ p x * dirDeriv d X f x) • Y x +
                f x • (ρ p x • chartLocNabla (B p) m X Y x) := fun p hp => by
          rw [(chartLocNabla_algebraic (B p) m (on_supp x hp)).2.2.2,
            smul_add, smul_smul, smul_comm]
        rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_smul,
          ← Finset.sum_mul, sum_one x, one_mul] }
  refine ⟨conn, fun X Y f x => ?_, fun X Y Z x => ?_⟩
  · let evalF : TangentSpace (𝓡 d) x → ℝ := fun v => mfderiv (𝓡 d) 𝓘(ℝ, ℝ) f x v
    have harg : (conn.nabla X Y - conn.nabla Y X) x =
        ∑ p ∈ (hfin x).toFinset,
          ρ p x • (chartLocNabla (B p) m X Y x - chartLocNabla (B p) m Y X x) := by
      have hsub : (conn.nabla X Y - conn.nabla Y X) x =
          conn.nabla X Y x - conn.nabla Y X x := rfl
      rw [hsub]
      change (∑ᶠ p, ρ p x • chartLocNabla (B p) m X Y x) -
        (∑ᶠ p, ρ p x • chartLocNabla (B p) m Y X x) = _
      rw [sum_eq, sum_eq, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => (smul_sub ..).symm
    have hsum_d : evalF ((conn.nabla X Y - conn.nabla Y X) x) =
        ∑ p ∈ (hfin x).toFinset,
          ρ p x * evalF (chartLocNabla (B p) m X Y x - chartLocNabla (B p) m Y X x) := by
      rw [harg]
      have hs : ∀ t : Finset M,
          evalF (∑ p ∈ t, ρ p x • (chartLocNabla (B p) m X Y x - chartLocNabla (B p) m Y X x)) =
            ∑ p ∈ t, ρ p x *
              evalF (chartLocNabla (B p) m X Y x - chartLocNabla (B p) m Y X x) := by
        intro t; classical induction t using Finset.induction_on with
        | empty => exact map_zero (mfderiv (𝓡 d) 𝓘(ℝ, ℝ) f x)
        | insert a t hat ih =>
          rw [Finset.sum_insert hat, Finset.sum_insert hat]
          have h1 : evalF (ρ a x • (chartLocNabla (B a) m X Y x - chartLocNabla (B a) m Y X x) +
              ∑ p ∈ t, ρ p x • (chartLocNabla (B p) m X Y x - chartLocNabla (B p) m Y X x)) =
            ρ a x * evalF (chartLocNabla (B a) m X Y x - chartLocNabla (B a) m Y X x) +
              evalF (∑ p ∈ t, ρ p x • (chartLocNabla (B p) m X Y x - chartLocNabla (B p) m Y X x)) :=
            (map_add (mfderiv (𝓡 d) 𝓘(ℝ, ℝ) f x) _ _).trans
              (congrArg (· + _) (map_smul (mfderiv (𝓡 d) 𝓘(ℝ, ℝ) f x) _ _))
          exact h1.trans (congrArg _ ih)
      exact hs _
    change evalF ((conn.nabla X Y - conn.nabla Y X) x) = _
    rw [hsum_d]
    have hpt : ∀ p ∈ (hfin x).toFinset,
        ρ p x * evalF (chartLocNabla (B p) m X Y x - chartLocNabla (B p) m Y X x) =
          ρ p x * (dirDeriv d X (dirDeriv d Y f) x - dirDeriv d Y (dirDeriv d X f) x) :=
      fun p hp => congrArg (ρ p x * ·)
        (chartLocNabla_torsionFree (B p) m (on_supp x hp) X Y f)
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, sum_one x, one_mul]
  · change _ = (m.val x).1 (∑ᶠ p, _) (Z x) + (m.val x).1 (Y x) (∑ᶠ p, _)
    rw [sum_eq, sum_eq, map_sum, LinearMap.sum_apply, map_sum, ← Finset.sum_add_distrib]
    have : ∀ p ∈ (hfin x).toFinset,
        (m.val x).1 (ρ p x • chartLocNabla (B p) m X Y x) (Z x) +
            (m.val x).1 (Y x) (ρ p x • chartLocNabla (B p) m X Z x) =
          ρ p x * dirDeriv d X (fun y => (m.val y).1 (Y y) (Z y)) x := fun p hp => by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_add,
        ← chartLocNabla_metricCompat (B p) hm (on_supp x hp) X Y Z]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, sum_one x, one_mul]

/-- Local agreement: EVERY global Levi-Civita connection `conn` of `m` satisfies
`conn.nabla (B.coordField i) (B.coordField j) x = ∑ l, chartChristoffel B m (B.e x) i j l • ∂_l x`
for all `x ∈ B.U1`! -/
lemma leviCivita_coordField {p : M} (B : ChartBall d M p) {m : Sym2Section d M}
    (hm : IsNondegenerate d m) {conn : AffineConnection d M} (hc : IsLeviCivita d m conn)
    {x : M} (hx : x ∈ B.U1) (i j : Fin d) :
    conn.nabla (B.coordField i) (B.coordField j) x =
      ∑ l : Fin d, chartChristoffel B m (B.e x) i j l • B.partialAt l x := by
  -- Show both sides have the same pairing with every `Z x` via Koszul, i.e., match
  -- `chartLocNabla B m (B.coordField i) (B.coordField j) x`!
  have hxe : x ∈ B.e.source := B.U1_sub_source hx
  have hloc_eq : chartLocNabla B m (B.coordField i) (B.coordField j) x =
      ∑ l : Fin d, chartChristoffel B m (B.e x) i j l • B.partialAt l x := by
    rw [B.tangent_eq_sum_partialAt hxe (chartLocNabla B m (B.coordField i) (B.coordField j) x)]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    rw [mfderiv_e_chartLocNabla B m _ _ hx l]
    have hdir0 : dirDeriv d (B.coordField i)
        (fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (B.coordField j z)) l) x = 0 := by
      have hev : (fun z => toEuc (mfderiv (𝓡 d) (𝓡 d) B.e z (B.coordField j z)) l) =ᶠ[nhds x]
          fun _ => (eucBasis d j) l :=
        Filter.eventually_of_mem (B.isOpen_U1.mem_nhds hx) fun z hz => by
          dsimp only
          rw [B.coordField_eq_on_U1 j hz, B.mfderiv_e_partialAt j (B.U1_sub_source hz)]
      dsimp only [dirDeriv]
      rw [hev.mfderiv_eq, mfderiv_const]; rfl
    rw [hdir0, zero_add, B.coordField_eq_on_U1 i hx, B.coordField_eq_on_U1 j hx,
      B.mfderiv_e_partialAt i hxe, B.mfderiv_e_partialAt j hxe]
    simp only [eucBasis, PiLp.single_apply, mul_ite, mul_one, mul_zero, ite_mul,
      zero_mul]
    rw [Finset.sum_eq_single i
      (fun a _ hai => Finset.sum_eq_zero fun b _ => by simp [hai])
      (fun hi => (hi (Finset.mem_univ i)).elim),
      Finset.sum_eq_single j (fun b _ hbj => by simp [hbj])
      (fun hj => (hj (Finset.mem_univ j)).elim)]
    simp
  rw [← hloc_eq]
  refine sub_eq_zero.mp (hm x _ fun v => ?_)
  obtain ⟨Z, rfl⟩ := exists_vectorField_eq x v
  let X := B.coordField i; let Y := B.coordField j
  have hbr : ∀ A Bv : VectorField d M,
      (conn.nabla A Bv - conn.nabla Bv A) x =
        chartLocNabla B m A Bv x - chartLocNabla B m Bv A x := fun A Bv => by
    obtain ⟨B', _⟩ := ChartBall.exists_sub (d := d) (M := M) x isOpen_univ (Set.mem_univ x)
    have hxe' : x ∈ B'.e.source := B'.U1_sub_source B'.center_mem_U1
    have hsame : ∀ f : SmoothFun d M,
        mfderiv (𝓡 d) 𝓘(ℝ, ℝ) f x ((conn.nabla A Bv - conn.nabla Bv A) x) =
          mfderiv (𝓡 d) 𝓘(ℝ, ℝ) f x (chartLocNabla B m A Bv x - chartLocNabla B m Bv A x) :=
      fun f => (hc.1 A Bv f x).trans (chartLocNabla_torsionFree B m hx A Bv f).symm
    have hcoord : ∀ k : Fin d,
        toEuc (mfderiv (𝓡 d) (𝓡 d) B'.e x ((conn.nabla A Bv - conn.nabla Bv A) x)) k =
          toEuc (mfderiv (𝓡 d) (𝓡 d) B'.e x
            (chartLocNabla B m A Bv x - chartLocNabla B m Bv A x)) k := fun k => by
      let pk : Euc d →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
      let f : SmoothFun d M := B'.bumpFun pk pk.contDiff.contDiffOn
      have hev : f ∘ B'.e.symm =ᶠ[nhds (B'.e x)] pk :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self B'.hr))
          fun y hy => by
            simp [Function.comp, f, B'.bumpFun_eq_on_U1 _ _ (B'.symm_mem_U1 hy),
              B'.e.right_inv (B'.ball1_sub_target hy)]
      have hfd : fderiv ℝ (f ∘ B'.e.symm) (B'.e x) = pk := hev.fderiv_eq.trans pk.fderiv
      have ev : ∀ w : TangentSpace (𝓡 d) x,
          mfderiv (𝓡 d) 𝓘(ℝ, ℝ) f x w = toEuc (mfderiv (𝓡 d) (𝓡 d) B'.e x w) k := fun w => by
        rw [B'.mfderiv_real_eq_fderiv hxe' ((f.contMDiff x).mdifferentiableAt (by simp)) w, hfd]; rfl
      rw [← ev, ← ev, hsame f]
    rw [B'.tangent_eq_sum_partialAt hxe' ((conn.nabla A Bv - conn.nabla Bv A) x),
      B'.tangent_eq_sum_partialAt hxe' (chartLocNabla B m A Bv x - chartLocNabla B m Bv A x)]
    exact Finset.sum_congr rfl fun k _ => by rw [hcoord k]
  have sym := (m.val x).2
  have e1 := hc.2 X Y Z x; have e2 := hc.2 Y Z X x; have e3 := hc.2 Z X Y x
  have l1 := chartLocNabla_metricCompat B hm hx X Y Z
  have l2 := chartLocNabla_metricCompat B hm hx Y Z X
  have l3 := chartLocNabla_metricCompat B hm hx Z X Y
  have b1 := congrArg (fun w => (m.val x).1 w (Z x)) (hbr X Y)
  have b2 := congrArg (fun w => (m.val x).1 w (X x)) (hbr Y Z)
  have b3 := congrArg (fun w => (m.val x).1 w (Y x)) (hbr Z X)
  have sub_at : ∀ A Bv : VectorField d M, (A - Bv) x = A x - Bv x := fun _ _ => rfl
  simp only [sub_at, map_sub, LinearMap.sub_apply] at b1 b2 b3 ⊢
  have s1 := sym (Z x) (conn.nabla Y X x); have s2 := sym (Z x) (chartLocNabla B m Y X x)
  have s3 := sym (X x) (conn.nabla Z Y x); have s4 := sym (X x) (chartLocNabla B m Z Y x)
  have s5 := sym (conn.nabla Z X x) (Y x); have s6 := sym (chartLocNabla B m Z X x) (Y x)
  have s7 := sym (conn.nabla X Z x) (Y x); have s8 := sym (chartLocNabla B m X Z x) (Y x)
  have s9 := sym (conn.nabla Y Z x) (X x); have s10 := sym (chartLocNabla B m Y Z x) (X x)
  linarith

end ManifoldLCC

/-! ### Part 3: Exact classification of `LeavesLCCInvariant` and `theorem OMA.solution` -/

section Classification

open OMA.S_mo_327199

variable {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ConnectedSpace M] [ChartedSpace (Euc d) M] [IsManifold (𝓡 d) ∞ M]

/-- Constant scalar homothety `m ↦ c • m` (`c : ℝˣ`) as a smooth vector bundle automorphism of
`Sym^2(T^* M)`. -/
noncomputable def scaleSection (c : ℝ) (m : Sym2Section d M) : Sym2Section d M where
  val x := c • m.val x
  smooth_eval X Y := contMDiff_real_mul contMDiff_const (m.smooth_eval X Y)

noncomputable def scaleAut (c : ℝˣ) : Sym2BundleAut d M where
  base := Diffeomorph.refl (𝓡 d) M ∞
  act := scaleSection (c : ℝ)
  invAct := scaleSection ((c⁻¹ : ℝˣ) : ℝ)
  left_inv m := by
    cases m with
    | mk val hsm =>
      simp only [scaleSection]
      congr; funext x; rw [smul_smul, Units.inv_mul, one_smul]
  right_inv m := by
    cases m with
    | mk val hsm =>
      simp only [scaleSection]
      congr; funext x; rw [smul_smul, Units.mul_inv, one_smul]
  fiberwise x :=
    ⟨{ toFun := fun b => (c : ℝ) • b
       map_add' := fun a b => smul_add (c : ℝ) a b
       map_smul' := fun r b => by dsimp only [RingHom.id_apply]; exact smul_comm (c : ℝ) r b
       invFun := fun b => ((c⁻¹ : ℝˣ) : ℝ) • b
       left_inv := fun b =>
         (mul_smul ((c⁻¹ : ℝˣ) : ℝ) (c : ℝ) b).symm.trans (by rw [Units.inv_mul, one_smul])
       right_inv := fun b =>
         (mul_smul (c : ℝ) ((c⁻¹ : ℝˣ) : ℝ) b).symm.trans (by rw [Units.mul_inv, one_smul]) },
     fun _ => rfl⟩

omit [ConnectedSpace M] in
/-- Every nonzero constant rescaling `scaleAut c` leaves the Levi-Civita connection invariant. -/
lemma leavesLCC_scaleAut (c : ℝˣ) : LeavesLCCInvariant d (scaleAut (d := d) (M := M) c) := by
  intro m hm
  have hc0 : (c : ℝ) ≠ 0 := Units.ne_zero c
  refine ⟨fun x u h0 => hm x u fun v => (mul_eq_zero.mp (h0 v)).resolve_left hc0,
    fun conn₁ conn₂ h1 h2 => ?_⟩
  have h2m : IsLeviCivita d m conn₂ := by
    refine ⟨h2.1, fun X Y Z x => ?_⟩
    have hmc := h2.2 X Y Z x
    have hcd : dirDeriv d X (fun y => (c : ℝ) * (m.val y).1 (Y y) (Z y)) x =
        (c : ℝ) * dirDeriv d X (fun y => (m.val y).1 (Y y) (Z y)) x := by
      obtain ⟨B, _⟩ := ChartBall.exists_sub (d := d) (M := M) x isOpen_univ (Set.mem_univ x)
      have hxe : x ∈ B.e.source := B.U1_sub_source B.center_mem_U1
      have hmd : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ) (fun y => (m.val y).1 (Y y) (Z y)) x :=
        (((m.smooth_eval Y Z) x).mdifferentiableAt (by simp))
      have hmdc : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ)
          (fun y => (c : ℝ) * (m.val y).1 (Y y) (Z y)) x :=
        (((contMDiff_real_mul contMDiff_const (m.smooth_eval Y Z)) x).mdifferentiableAt (by simp))
      have hdf : DifferentiableAt ℝ
          ((fun y => (m.val y).1 (Y y) (Z y)) ∘ B.e.symm) (B.e x) :=
        (((B.e.left_inv hxe).symm ▸ hmd).comp (B.e x)
          ((B.contMDiffAt_e_symm (B.e.map_source hxe)).mdifferentiableAt (by simp))).differentiableAt
      dsimp only [dirDeriv]
      rw [B.mfderiv_real_eq_fderiv hxe hmdc, B.mfderiv_real_eq_fderiv hxe hmd]
      change fderiv ℝ (fun z => (c : ℝ) * ((fun y => (m.val y).1 (Y y) (Z y)) ∘ B.e.symm) z)
        (B.e x) _ = _
      rw [fderiv_const_mul hdf, smul_apply, smul_eq_mul]
    change dirDeriv d X (fun y => (c : ℝ) * (m.val y).1 (Y y) (Z y)) x =
      (c : ℝ) * (m.val x).1 (conn₂.nabla X Y x) (Z x) +
      (c : ℝ) * (m.val x).1 (Y x) (conn₂.nabla X Z x) at hmc
    rw [hcd, ← mul_add] at hmc
    exact mul_left_cancel₀ hc0 hmc
  exact leviCivita_unique hm h1 h2m

omit [ConnectedSpace M] in
/-- Parallel coordinate transport: if `h` leaves the LCC invariant, `m` is non-degenerate, and
`x ∈ B.U1`, then the chart components of `h.act m` satisfy metric compatibility with
`chartChristoffel B m`. -/
lemma act_metricCompat_chart {p : M} (B : ChartBall d M p)
    {h : Sym2BundleAut d M} (hh : LeavesLCCInvariant d h)
    {m : Sym2Section d M} (hm : IsNondegenerate d m)
    {y : Euc d} (hy : y ∈ B.ball1) (i j k : Fin d) :
    fderiv ℝ (fun z => chartMetricMat B (h.act m) z j k) y (eucBasis d i) =
      (∑ l : Fin d, chartChristoffel B m y i j l * chartMetricMat B (h.act m) y l k) +
      (∑ l : Fin d, chartChristoffel B m y i k l * chartMetricMat B (h.act m) y j l) := by
  obtain ⟨conn₁, hc₁⟩ := exists_leviCivita m hm
  have hhm : IsNondegenerate d (h.act m) := (hh m hm).1
  obtain ⟨conn₂, hc₂⟩ := exists_leviCivita (h.act m) hhm
  have heq : ∀ X Y, conn₁.nabla X Y = conn₂.nabla X Y := (hh m hm).2 conn₁ conn₂ hc₁ hc₂
  let x := B.e.symm y
  have hx : x ∈ B.U1 := B.symm_mem_U1 hy
  have hxe : x ∈ B.e.source := B.U1_sub_source hx
  have hright : B.e x = y := B.e.right_inv (B.ball1_sub_target hy)
  have hmc := hc₂.2 (B.coordField i) (B.coordField j) (B.coordField k) x
  rw [← heq, ← heq, leviCivita_coordField B hm hc₁ hx i j,
    leviCivita_coordField B hm hc₁ hx i k] at hmc
  have hlhs : dirDeriv d (B.coordField i)
      (fun z => ((h.act m).val z).1 (B.coordField j z) (B.coordField k z)) x =
      fderiv ℝ (fun z => chartMetricMat B (h.act m) z j k) y (eucBasis d i) := by
    dsimp only [dirDeriv]
    rw [B.mfderiv_real_eq_fderiv hxe
      ((((h.act m).smooth_eval (B.coordField j) (B.coordField k)) x).mdifferentiableAt (by simp)),
      B.coordField_eq_on_U1 i hx, B.mfderiv_e_partialAt i hxe, hright]
    rfl
  rw [hlhs] at hmc
  rw [hmc, B.coordField_eq_on_U1 j hx, B.coordField_eq_on_U1 k hx]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hmat : ∀ a b : Fin d,
      ((h.act m).val x).1 (B.partialAt a x) (B.partialAt b x) =
        chartMetricMat B (h.act m) y a b := fun a b => by
    simp only [chartMetricMat, x, B.coordField_eq_on_U1 _ hx]
  simp only [hmat, hright]

omit [SecondCountableTopology M] [ConnectedSpace M] in
/-- Flat metric Christoffel vanishing: if `m` agrees with `chartPullbackFiber B A hAs` on `B.U1`
(constant `A`), then `chartChristoffel B m y i j k = 0` for all `y ∈ B.ball1`. -/
lemma chartChristoffel_const_eq_zero {p : M} (B : ChartBall d M p)
    {m : Sym2Section d M} {A : Matrix (Fin d) (Fin d) ℝ} {hAs : A.IsSymm}
    (hon : ∀ x ∈ B.U1, m.val x = chartPullbackFiber B A hAs x)
    {y : Euc d} (hy : y ∈ B.ball1) (i j k : Fin d) :
    chartChristoffel B m y i j k = 0 := by
  have hd0 : ∀ a b c : Fin d,
      fderiv ℝ (fun z => chartMetricMat B m z b c) y (eucBasis d a) = 0 := fun a b c => by
    have hev : (fun z => chartMetricMat B m z b c) =ᶠ[nhds y] fun _ => A b c :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz => by
        have hxz : B.e.symm z ∈ B.U1 := B.symm_mem_U1 hz
        simp only [chartMetricMat, hon _ hxz, B.coordField_eq_on_U1 _ hxz,
          chartPullbackFiber_partialAt B A hAs (B.U1_sub_source hxz)]
    rw [hev.fderiv_eq, fderiv_const_apply (A b c), zero_apply]
  simp [chartChristoffel, hd0]

omit [SecondCountableTopology M] [ConnectedSpace M] in
/-- Conformal linear metric Christoffel evaluation: if `m` equals
`exp(2 * (B.e x a - y0 a)) • pullback_B(P * P)` on `B.U1` (with `P * Q = Q * P = 1`, `P` symm),
then at `y0 = B.e p`, `chartChristoffel B m y0 i j l = confGamma (P * P) (Q * Q) a i j l`. -/
lemma chartChristoffel_conformal_linear {p : M} (B : ChartBall d M p)
    {m : Sym2Section d M} {P Q : Matrix (Fin d) (Fin d) ℝ}
    (hPs : P.IsSymm) (hPQ : P * Q = 1) (hQP : Q * P = 1) (a : Fin d)
    (hon : ∀ x ∈ B.U1, m.val x = Real.exp (2 * ((B.e x) a - (B.e p) a)) •
      chartPullbackFiber B (P * P)
        (by change (P * P)ᵀ = P * P; rw [Matrix.transpose_mul, hPs.eq]) x)
    (i j l : Fin d) :
    chartChristoffel B m (B.e p) i j l = confGamma (P * P) (Q * Q) a i j l := by
  let y0 := B.e p
  have hy0 : y0 ∈ B.ball1 := Metric.mem_ball_self B.hr
  let A := P * P
  have hG_on : ∀ z ∈ B.ball1, ∀ b c : Fin d,
      chartMetricMat B m z b c = Real.exp (2 * (z a - y0 a)) * A b c := fun z hz b c => by
    have hxz : B.e.symm z ∈ B.U1 := B.symm_mem_U1 hz
    rw [chartMetricMat, hon _ hxz, B.coordField_eq_on_U1 _ hxz, B.coordField_eq_on_U1 _ hxz,
      B.e.right_inv (B.ball1_sub_target hz)]
    exact congrArg (Real.exp (2 * (z a - y0 a)) * ·)
      (chartPullbackFiber_partialAt B A _ (B.U1_sub_source hxz) b c)
  have hG0 : chartMetricMat B m y0 = A := by
    ext b c; simp [hG_on y0 hy0 b c]
  have hAinv : A⁻¹ = Q * Q := by
    have hmul : A * (Q * Q) = 1 := by
      calc (P * P) * (Q * Q) = P * (P * Q) * Q := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hPQ, Matrix.mul_one, hPQ]
    have hmul2 : (Q * Q) * A = 1 := by
      calc (Q * Q) * (P * P) = Q * (Q * P) * P := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hQP, Matrix.mul_one, hQP]
    exact Matrix.inv_eq_left_inv hmul2
  have hdG : ∀ r b c : Fin d,
      fderiv ℝ (fun z => chartMetricMat B m z b c) y0 (eucBasis d r) =
        2 * (if r = a then (1 : ℝ) else 0) * A b c := fun r b c => by
    have hev : (fun z => chartMetricMat B m z b c) =ᶠ[nhds y0]
        fun z => Real.exp (2 * (z a - y0 a)) * A b c :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy0) fun z hz => hG_on z hz b c
    let pa : Euc d →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) a
    have hlin : HasFDerivAt (fun z : Euc d => 2 * (pa z - y0 a)) ((2 : ℝ) • pa) y0 := by
      exact (pa.hasFDerivAt.sub_const (y0 a)).const_mul (2 : ℝ)
    have hexp : HasFDerivAt (fun z : Euc d => Real.exp (2 * (pa z - y0 a)) * A b c)
        (A b c • (Real.exp (2 * (pa y0 - y0 a)) • ((2 : ℝ) • pa))) y0 :=
      hlin.exp.mul_const (A b c)
    rw [hev.fderiv_eq, show (fun z : Euc d => Real.exp (2 * (z a - y0 a)) * A b c) =
      (fun z : Euc d => Real.exp (2 * (pa z - y0 a)) * A b c) from rfl, hexp.fderiv]
    have hpa : pa (eucBasis d r) = if r = a then 1 else 0 := by
      change (eucBasis d r) a = _; simp [eucBasis, eq_comm]
    have hpy0 : pa y0 = y0 a := rfl
    simp only [hpy0, sub_self, mul_zero, Real.exp_zero, one_smul, smul_apply, hpa, smul_eq_mul]
    ring
  change (2 : ℝ)⁻¹ * ∑ q : Fin d, (chartMetricMat B m y0)⁻¹ l q *
      (fderiv ℝ (fun z => chartMetricMat B m z j q) y0 (eucBasis d i) +
       fderiv ℝ (fun z => chartMetricMat B m z i q) y0 (eucBasis d j) -
       fderiv ℝ (fun z => chartMetricMat B m z i j) y0 (eucBasis d q)) =
    confGamma A (Q * Q) a i j l
  have hinv_eq : (chartMetricMat B m y0)⁻¹ = Q * Q := by rw [hG0, hAinv]
  simp only [hinv_eq, hdG, confGamma]
  have h1 : (∑ q : Fin d, (Q * Q) l q * (2 * (if i = a then (1 : ℝ) else 0) * A j q)) =
      2 * (if i = a then if l = j then 1 else 0 else 0) := by
    have hQA : (Q * Q) * A = 1 := by
      calc (Q * Q) * (P * P) = Q * (Q * P) * P := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hQP, Matrix.mul_one, hQP]
    have hsymA : ∀ q, A j q = A q j := fun q => by
      have : A.IsSymm := by change (P * P)ᵀ = P * P; rw [Matrix.transpose_mul, hPs.eq]
      exact this.apply q j
    by_cases hia : i = a
    · subst hia
      simp only [↓reduceIte, mul_one]
      have hq : (∑ q : Fin d, (Q * Q) l q * (2 * A j q)) = 2 * ((Q * Q) * A) l j := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by rw [hsymA q]; ring
      rw [hq, hQA, Matrix.one_apply]
    · simp [hia]
  have h2 : (∑ q : Fin d, (Q * Q) l q * (2 * (if j = a then (1 : ℝ) else 0) * A i q)) =
      2 * (if j = a then if l = i then 1 else 0 else 0) := by
    have hQA : (Q * Q) * A = 1 := by
      calc (Q * Q) * (P * P) = Q * (Q * P) * P := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hQP, Matrix.mul_one, hQP]
    have hsymA : ∀ q, A i q = A q i := fun q => by
      have : A.IsSymm := by change (P * P)ᵀ = P * P; rw [Matrix.transpose_mul, hPs.eq]
      exact this.apply q i
    by_cases hja : j = a
    · subst hja
      simp only [↓reduceIte, mul_one]
      have hq : (∑ q : Fin d, (Q * Q) l q * (2 * A i q)) = 2 * ((Q * Q) * A) l i := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by rw [hsymA q]; ring
      rw [hq, hQA, Matrix.one_apply]
    · simp [hja]
  have h3 : (∑ q : Fin d, (Q * Q) l q * (2 * (if q = a then (1 : ℝ) else 0) * A i j)) =
      2 * ((Q * Q) l a * A i j) := by
    rw [Finset.sum_eq_single a (fun q _ hqa => by simp [hqa])
      (fun ha => (ha (Finset.mem_univ a)).elim)]
    simp; ring
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1, h2, h3]; ring

omit [ConnectedSpace M] in
/-- Step 4a (`d ≥ 1`): Every LCC-invariant bundle automorphism `h` covers the identity
diffeomorphism (`h.base = Diffeomorph.refl`). -/
lemma base_eq_id_of_leavesLCC (hd : 1 ≤ d) {h : Sym2BundleAut d M}
    (hh : LeavesLCCInvariant d h) (p : M) : h.base p = p := by
  by_contra hne
  let q := h.base p
  have hpq : p ≠ q := Ne.symm hne
  obtain ⟨Vp, Vq, hVp, hVq, hpVp, hqVq, hdisjV⟩ := t2_separation hpq
  obtain ⟨Bp, hBpV⟩ := ChartBall.exists_sub (d := d) (M := M) p hVp hpVp
  have hpre_open : IsOpen (Vq ∩ h.base.symm ⁻¹' Bp.U1) :=
    hVq.inter (h.base.symm.continuous.isOpen_preimage _ Bp.isOpen_U1)
  have hq_pre : q ∈ Vq ∩ h.base.symm ⁻¹' Bp.U1 :=
    ⟨hqVq, by simp [q, Bp.center_mem_U1]⟩
  obtain ⟨Bq, hBqV⟩ := ChartBall.exists_sub (d := d) (M := M) q hpre_open hq_pre
  have hdisj : Disjoint Bp.U3 Bq.U3 := Set.disjoint_left.mpr fun x hxp hxq =>
    Set.disjoint_left.mp hdisjV (hBpV hxp) (hBqV hxq).1
  have hmap_qp : ∀ y ∈ Bq.U1, h.base.symm y ∈ Bp.U1 :=
    fun y hy => (hBqV (Bq.U2_sub_U3 (Bq.U1_sub_U2 hy))).2
  obtain ⟨gBg, _, hgBg⟩ := exists_riemannian_metric (d := d) (M := M)
  let i0 : Fin d := ⟨0, hd⟩
  let f0 : Euc d → ℝ := fun _ => 0
  let f1 : Euc d → ℝ := fun w => w i0
  have hf1 : ContDiff ℝ ∞ f1 := (EuclideanSpace.proj (𝕜 := ℝ) i0).contDiff
  let m0 := glueTwoBallMetric gBg Bp Bq f0 contDiff_const
  let m1 := glueTwoBallMetric gBg Bp Bq f1 hf1
  have hm0 : IsNondegenerate d m0 :=
    glueTwoBallMetric_nondeg hgBg Bp Bq hdisj f0 contDiff_const
  have hm1 : IsNondegenerate d m1 :=
    glueTwoBallMetric_nondeg hgBg Bp Bq hdisj f1 hf1
  have hon_q : ∀ m ∈ ({m0, m1} : Set (Sym2Section d M)), ∀ y ∈ Bq.U1,
      m.val y = chartPullbackFiber Bq 1 Matrix.isSymm_one y := by
    intro m hm y hy
    have hcp : Bp.chi y = 0 := Bp.chi_zero y fun hyUp =>
      Set.disjoint_left.mp hdisj (Bp.U2_sub_U3 hyUp) (Bq.U2_sub_U3 (Bq.U1_sub_U2 hy))
    have hcq : Bq.chi y = 1 := Bq.chi_one y hy
    rcases hm with rfl | rfl <;>
      (apply Subtype.ext; ext u v
       change (1 - Bp.chi y - Bq.chi y) * _ + (Bp.chi y * _) * _ + Bq.chi y * _ = _
       rw [hcp, hcq]; ring)
  -- On `Bq.U1`, `(h.act m1).val y = exp(2 * (Bp.e (h.base.symm y)) i0) • (h.act m0).val y`!
  have hact_rel : ∀ z ∈ Bq.ball1, ∀ j k : Fin d,
      chartMetricMat Bq (h.act m1) z j k =
        Real.exp (2 * (Bp.e (h.base.symm (Bq.e.symm z))) i0) *
          chartMetricMat Bq (h.act m0) z j k := by
    intro z hz j k
    let y := Bq.e.symm z
    let x := h.base.symm y
    have hxUp : x ∈ Bp.U1 := hmap_qp y (Bq.symm_mem_U1 hz)
    have hcp : Bp.chi x = 1 := Bp.chi_one x hxUp
    have hcq : Bq.chi x = 0 := Bq.chi_zero x fun hxUq =>
      Set.disjoint_left.mp hdisj (Bp.U2_sub_U3 (Bp.U1_sub_U2 hxUp)) (Bq.U2_sub_U3 hxUq)
    have hm10 : m1.val x = Real.exp (2 * (Bp.e x) i0) • m0.val x := by
      apply Subtype.ext; ext u v
      change ((1 - Bp.chi x - Bq.chi x) * _ + (Bp.chi x * Real.exp (2 * f1 (Bp.e x))) * _ +
        Bq.chi x * _) = Real.exp (2 * (Bp.e x) i0) *
        ((1 - Bp.chi x - Bq.chi x) * _ + (Bp.chi x * Real.exp (2 * f0 (Bp.e x))) * _ +
          Bq.chi x * _)
      simp only [hcp, hcq, f0, f1, mul_zero, Real.exp_zero]; ring
    obtain ⟨ex, hex⟩ := h.fiberwise x
    have hbx : h.base x = y := h.base.right_inv y
    have hval : (h.act m1).val y = Real.exp (2 * (Bp.e x) i0) • (h.act m0).val y := by
      rw [← hbx, hex m1, hm10, map_smul, hex m0]
    simp only [chartMetricMat]
    change ((h.act m1).val y).1 _ _ = _
    rw [hval]; rfl
  -- Both `chartMetricMat Bq (h.act m0)` and `chartMetricMat Bq (h.act m1)` have zero `fderiv` at
  -- `z0 = Bq.e q`!
  let z0 := Bq.e q
  have hz0 : z0 ∈ Bq.ball1 := Metric.mem_ball_self Bq.hr
  have hd_m0 : ∀ i j k : Fin d,
      fderiv ℝ (fun z => chartMetricMat Bq (h.act m0) z j k) z0 (eucBasis d i) = 0 := by
    intro i j k
    rw [act_metricCompat_chart Bq hh hm0 hz0 i j k]
    simp [chartChristoffel_const_eq_zero Bq (hon_q m0 (by simp)) hz0]
  have hd_m1 : ∀ i j k : Fin d,
      fderiv ℝ (fun z => chartMetricMat Bq (h.act m1) z j k) z0 (eucBasis d i) = 0 := by
    intro i j k
    rw [act_metricCompat_chart Bq hh hm1 hz0 i j k]
    simp [chartChristoffel_const_eq_zero Bq (hon_q m1 (by simp)) hz0]
  -- Pick `k0` with `chartMetricMat Bq (h.act m0) z0 i0 k0 ≠ 0` (by non-degeneracy of `h.act m0`!):
  have hnz_entry : ∃ k0 : Fin d, chartMetricMat Bq (h.act m0) z0 i0 k0 ≠ 0 := by
    by_contra hall; push Not at hall
    have hdet0 : (chartMetricMat Bq (h.act m0) z0).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero i0 fun k => hall k
    exact chartMetricMat_det_ne_zero Bq (hh m0 hm0).1 hz0 hdet0
  obtain ⟨k0, hk0⟩ := hnz_entry
  let ψ : Euc d → Euc d := fun z => Bp.e (h.base.symm (Bq.e.symm z))
  have hψ_smooth : ContDiffAt ℝ ∞ ψ z0 := by
    have h1 : ContMDiffAt (𝓡 d) (𝓡 d) ∞ Bq.e.symm z0 :=
      Bq.contMDiffAt_e_symm (Bq.ball1_sub_target hz0)
    have h2 : ContMDiffAt (𝓡 d) (𝓡 d) ∞ h.base.symm (Bq.e.symm z0) :=
      h.base.symm.contMDiff (Bq.e.symm z0)
    have h3 : ContMDiffAt (𝓡 d) (𝓡 d) ∞ Bp.e (h.base.symm (Bq.e.symm z0)) :=
      Bp.contMDiffAt_e (Bp.U1_sub_source (hmap_qp _ (Bq.symm_mem_U1 hz0)))
    exact ((h3.comp z0 (h2.comp z0 h1))).contDiffAt
  have hexp_d : DifferentiableAt ℝ (fun z => Real.exp (2 * (ψ z) i0)) z0 := by
    have hpi : ContDiffAt ℝ ∞ (fun z => (ψ z) i0) z0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i0).contDiff.contDiffAt.comp z0 hψ_smooth
    exact (Real.contDiff_exp.contDiffAt.comp z0
      (contDiffAt_const.mul hpi)).differentiableAt (by simp)
  have hd_ψ0 : fderiv ℝ (fun z => (ψ z) i0) z0 = 0 := by
    ext v
    rw [euc_eq_sum_basis v, map_sum]
    simp only [map_smul, zero_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => mul_eq_zero.mpr (Or.inr ?_)
    have hev : (fun z => chartMetricMat Bq (h.act m1) z i0 k0) =ᶠ[nhds z0]
        fun z => Real.exp (2 * (ψ z) i0) * chartMetricMat Bq (h.act m0) z i0 k0 :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz0) fun z hz => hact_rel z hz i0 k0
    have hdm0 : DifferentiableAt ℝ (fun z => chartMetricMat Bq (h.act m0) z i0 k0) z0 :=
      ((chartMetricMat_smooth Bq (h.act m0) i0 k0).contDiffAt
        (Metric.isOpen_ball.mem_nhds hz0)).differentiableAt (by simp)
    have h0 := hd_m1 i i0 k0
    rw [hev.fderiv_eq,
      show (fun z => Real.exp (2 * (ψ z) i0) * chartMetricMat Bq (h.act m0) z i0 k0) =
        (fun z => Real.exp (2 * (ψ z) i0)) * (fun z => chartMetricMat Bq (h.act m0) z i0 k0)
        from rfl,
      (hexp_d.hasFDerivAt.mul hdm0.hasFDerivAt).fderiv] at h0
    simp only [add_apply, smul_apply, smul_eq_mul,
      hd_m0 i i0 k0, mul_zero, zero_add] at h0
    have hd_exp : fderiv ℝ (fun z => Real.exp (2 * (ψ z) i0)) z0 (eucBasis d i) = 0 :=
      (mul_eq_zero.mp h0).resolve_left hk0
    have hpi_d : DifferentiableAt ℝ (fun z => (ψ z) i0) z0 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i0).contDiff.contDiffAt.comp z0 hψ_smooth).differentiableAt
        (by simp)
    have hce : HasFDerivAt (fun z => Real.exp (2 * (ψ z) i0)) _ z0 :=
      (hpi_d.hasFDerivAt.const_mul (2 : ℝ)).exp
    rw [hce.fderiv, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul] at hd_exp
    have hne_exp : Real.exp (2 * (ψ z0) i0) ≠ 0 := (Real.exp_pos _).ne'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hd_exp).resolve_left hne_exp)).resolve_left two_ne_zero
  -- Contradict invertibility of `ψ` via `φ w = Bq.e (h.base (Bp.e.symm w))` at `w0 = Bp.e p`!
  let w0 := Bp.e p
  let φ : Euc d → Euc d := fun w => Bq.e (h.base (Bp.e.symm w))
  have hφw0 : φ w0 = z0 := by
    simp [φ, w0, z0, q, Bp.e.left_inv (mem_chart_source (Euc d) p)]
  have hφ_diff : DifferentiableAt ℝ φ w0 := by
    have h1 : ContMDiffAt (𝓡 d) (𝓡 d) ∞ Bp.e.symm w0 :=
      Bp.contMDiffAt_e_symm (mem_chart_target (Euc d) p)
    have h2 : ContMDiffAt (𝓡 d) (𝓡 d) ∞ h.base (Bp.e.symm w0) := h.base.contMDiff _
    have h3 : ContMDiffAt (𝓡 d) (𝓡 d) ∞ Bq.e (h.base (Bp.e.symm w0)) := by
      have : h.base (Bp.e.symm w0) = q := by
        simp [w0, q, Bp.e.left_inv (mem_chart_source (Euc d) p)]
      rw [this]; exact Bq.contMDiffAt_e (mem_chart_source (Euc d) q)
    exact (h3.comp w0 (h2.comp w0 h1)).contDiffAt.differentiableAt (by simp)
  have hcomp_ev : ((fun z => (ψ z) i0) ∘ φ) =ᶠ[nhds w0] fun w : Euc d => w i0 := by
    have hopen : IsOpen (Bp.e.target ∩ (h.base ∘ Bp.e.symm) ⁻¹' Bq.e.source) :=
      (h.base.continuous.comp_continuousOn Bp.e.continuousOn_symm).isOpen_inter_preimage
        Bp.e.open_target Bq.e.open_source
    have hw0_mem : w0 ∈ Bp.e.target ∩ (h.base ∘ Bp.e.symm) ⁻¹' Bq.e.source :=
      ⟨mem_chart_target (Euc d) p, by
        change h.base (Bp.e.symm w0) ∈ Bq.e.source
        rw [show Bp.e.symm w0 = p from Bp.e.left_inv (mem_chart_source (Euc d) p)]
        exact mem_chart_source (Euc d) q⟩
    refine Filter.eventually_of_mem (hopen.mem_nhds hw0_mem) fun w ⟨hwt, hwb⟩ => ?_
    dsimp only [Function.comp, ψ, φ]
    have hwb' : h.base (Bp.e.symm w) ∈ Bq.e.source := hwb
    rw [Bq.e.left_inv hwb', h.base.symm_apply_apply, Bp.e.right_inv hwt]
  have hpi_d : DifferentiableAt ℝ (fun z => (ψ z) i0) (φ w0) := by
    rw [hφw0]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i0).contDiff.contDiffAt.comp z0
      hψ_smooth).differentiableAt (by simp)
  have hchain : fderiv ℝ ((fun z => (ψ z) i0) ∘ φ) w0 =
      (fderiv ℝ (fun z => (ψ z) i0) (φ w0)).comp (fderiv ℝ φ w0) :=
    fderiv_comp w0 hpi_d hφ_diff
  rw [hcomp_ev.fderiv_eq, hφw0, hd_ψ0, ContinuousLinearMap.zero_comp] at hchain
  have h10 := congrArg (fun L : Euc d →L[ℝ] ℝ => L (eucBasis d i0)) hchain
  have hl : fderiv ℝ (fun w : Euc d => w i0) w0 (eucBasis d i0) = 1 := by
    change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) i0) w0 (eucBasis d i0) = 1
    rw [(EuclideanSpace.proj (𝕜 := ℝ) i0).fderiv]
    simp [eucBasis]
  rw [hl, zero_apply] at h10
  exact one_ne_zero h10

/-- Complete classification (`d ≥ 1`): every `h : Sym2BundleAut d M` with `LeavesLCCInvariant d h`
is `scaleAut c` for a unique unit `c : ℝˣ`! -/
lemma eq_scaleAut_of_leavesLCC (hd : 1 ≤ d) {h : Sym2BundleAut d M}
    (hh : LeavesLCCInvariant d h) : ∃ c : ℝˣ, h = scaleAut c := by
  have hbase : h.base = Diffeomorph.refl (𝓡 d) M ∞ :=
    Diffeomorph.ext (base_eq_id_of_leavesLCC hd hh)
  have hfib : ∀ x : M, ∃ e : Sym2Fiber d M x ≃ₗ[ℝ] Sym2Fiber d M x,
      ∀ m : Sym2Section d M, (h.act m).val x = e (m.val x) := fun x => by
    obtain ⟨e, he⟩ := h.fiberwise x
    have hbx : h.base x = x := base_eq_id_of_leavesLCC hd hh x
    refine ⟨hbx ▸ e, fun m => ?_⟩
    exact Eq.rec (motive := fun z (hz : h.base x = z) =>
      (h.act m).val z = (hz ▸ e) (m.val x)) (he m) hbx
  choose ef hef using hfib
  obtain ⟨gBg, _, hgBg⟩ := exists_riemannian_metric (d := d) (M := M)
  -- Local homothety on every chart ball `B.U1`!
  have hlocal : ∀ p : M, ∃ (U : Set M) (c : ℝ),
      IsOpen U ∧ p ∈ U ∧ c ≠ 0 ∧
      ∀ x ∈ U, ∀ b : Sym2Fiber d M x, ef x b = c • b := by
    intro p
    obtain ⟨B, _⟩ := ChartBall.exists_sub (d := d) (M := M) p isOpen_univ (Set.mem_univ p)
    -- Convert `Sym2Fiber d M x` (`x ∈ B.U1`) to/from symmetric `d × d` matrices:
    let toMat : ∀ x : M, Sym2Fiber d M x →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ := fun x =>
      { toFun := fun b i j => b.1 (B.partialAt i x) (B.partialAt j x)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let symPart : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
      { toFun := fun S => (2 : ℝ)⁻¹ • (S + Sᵀ)
        map_add' := fun S₁ S₂ => by rw [Matrix.transpose_add]; ext i j; simp; ring
        map_smul' := fun r S => by
          rw [Matrix.transpose_smul]; ext i j; simp [smul_eq_mul]; ring }
    have symPart_isSymm : ∀ S, (symPart S).IsSymm := fun S => by
      ext i j; simp [symPart, Matrix.transpose_apply, add_comm]
    have symPart_of_symm : ∀ {S : Matrix (Fin d) (Fin d) ℝ}, S.IsSymm → symPart S = S :=
      fun {S} hS => by
        ext i j; simp only [symPart, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply,
          Matrix.add_apply, Matrix.transpose_apply, hS.apply j i, smul_eq_mul]; ring
    let fromMat : ∀ x : M, Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Sym2Fiber d M x := fun x =>
      { toFun := fun S => chartPullbackFiber B (symPart S) (symPart_isSymm S) x
        map_add' := fun S₁ S₂ => by
          apply Subtype.ext; ext u v
          change (∑ i, ∑ j, symPart (S₁ + S₂) i j * _ * _) =
            (∑ i, ∑ j, symPart S₁ i j * _ * _) + (∑ i, ∑ j, symPart S₂ i j * _ * _)
          simp only [map_add, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r S => by
          apply Subtype.ext; ext u v
          change (∑ i, ∑ j, symPart (r • S) i j * _ * _) =
            r * (∑ i, ∑ j, symPart S i j * _ * _)
          simp only [map_smul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }
    have fromMat_toMat : ∀ {x : M}, x ∈ B.U1 → ∀ b : Sym2Fiber d M x,
        fromMat x (toMat x b) = b := fun {x} hx b => by
      have hxe : x ∈ B.e.source := B.U1_sub_source hx
      have hsym : (toMat x b).IsSymm := by ext i j; exact b.2 _ _
      apply Subtype.ext; ext u v
      change (∑ i, ∑ j, symPart (toMat x b) i j *
        toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x u) i *
        toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x v) j) = b.1 u v
      rw [symPart_of_symm hsym]
      conv_rhs => rw [B.tangent_eq_sum_partialAt hxe u, B.tangent_eq_sum_partialAt hxe v]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        change b.1 (B.partialAt j x) (B.partialAt i x) * _ * _ = _; rw [b.2]; ring
    let H : Euc d → (Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ) :=
      fun y => (toMat (B.e.symm y)).comp ((ef (B.e.symm y)).toLinearMap.comp (fromMat (B.e.symm y)))
    have H_symm : ∀ y S, (H y S).IsSymm := fun y S => by
      ext i j; exact (ef (B.e.symm y) (fromMat (B.e.symm y) S)).2 _ _
    have hact_mat : ∀ {P : Matrix (Fin d) (Fin d) ℝ} (hPs : P.IsSymm)
        (f : Euc d → ℝ) (hf : ContDiff ℝ ∞ f) {y : Euc d} (hy : y ∈ B.ball1),
        chartMetricMat B (h.act (glueConformalMetric gBg B P hPs f hf)) y =
          Real.exp (2 * f y) • H y (P * P) := by
      intro P hPs f hf y hy
      have hxz : B.e.symm y ∈ B.U1 := B.symm_mem_U1 hy
      have hPPs : (P * P).IsSymm := by change (P * P)ᵀ = P * P; rw [Matrix.transpose_mul, hPs.eq]
      have hfm : fromMat (B.e.symm y) (P * P) = chartPullbackFiber B (P * P) hPPs (B.e.symm y) := by
        apply Subtype.ext; ext u v
        change (∑ i, ∑ j, symPart (P * P) i j * _ * _) = (∑ i, ∑ j, (P * P) i j * _ * _)
        rw [symPart_of_symm hPPs]
      ext j k
      simp only [chartMetricMat, B.coordField_eq_on_U1 _ hxz, hef,
        glueConformalMetric_on_U1 gBg B P hPs f hf hxz,
        B.e.right_inv (B.ball1_sub_target hy), map_smul, ← hfm]
      rfl
    -- Step 4b: For every invertible symmetric `P` (with `P * Q = Q * P = 1`), `y ↦ H y (P * P)` is
    -- constant on the convex ball `B.ball1`!
    have H_const_sq : ∀ {P Q : Matrix (Fin d) (Fin d) ℝ},
        P.IsSymm → Q * P = 1 → ∀ y ∈ B.ball1, H y (P * P) = H (B.e p) (P * P) := by
      intro P Q hPs hQP y hy
      let m := glueConformalMetric gBg B P hPs (fun _ => 0) contDiff_const
      have hm : IsNondegenerate d m :=
        glueConformalMetric_nondeg hgBg B hPs hQP (fun _ => 0) contDiff_const
      have hon : ∀ x ∈ B.U1, m.val x = chartPullbackFiber B (P * P)
          (by change (P * P)ᵀ = P * P; rw [Matrix.transpose_mul, hPs.eq]) x := fun x hx => by
        simpa using glueConformalMetric_on_U1 gBg B P hPs (fun _ => 0) contDiff_const hx
      have hG_eq : ∀ z ∈ B.ball1, ∀ j k, chartMetricMat B (h.act m) z j k = H z (P * P) j k := by
        intro z hz j k
        have := congrFun (congrFun (hact_mat hPs (fun _ => 0) contDiff_const hz) j) k
        simpa [m] using this
      ext j k
      have hdiff : DifferentiableOn ℝ (fun z => chartMetricMat B (h.act m) z j k) B.ball1 :=
        (chartMetricMat_smooth B (h.act m) j k).differentiableOn (by simp)
      have hfd0 : ∀ z ∈ B.ball1,
          fderivWithin ℝ (fun w => chartMetricMat B (h.act m) w j k) B.ball1 z = 0 := by
        intro z hz
        have hfeq : fderivWithin ℝ (fun w => chartMetricMat B (h.act m) w j k) B.ball1 z =
            fderiv ℝ (fun w => chartMetricMat B (h.act m) w j k) z :=
          fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hz)
            (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hz))
        rw [hfeq]
        ext v; rw [euc_eq_sum_basis v, map_sum]
        simp only [map_smul, zero_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun i _ => mul_eq_zero.mpr (Or.inr ?_)
        rw [act_metricCompat_chart B hh hm hz i j k]
        simp [chartChristoffel_const_eq_zero B hon hz]
      have hcst := (convex_ball (B.e p) B.r).is_const_of_fderivWithin_eq_zero hdiff hfd0
        hy (Metric.mem_ball_self B.hr)
      rwa [hG_eq y hy j k, hG_eq (B.e p) (Metric.mem_ball_self B.hr) j k] at hcst
    -- Step 4c: Apply `sym_linear_eq_smul` to `L = H (B.e p)` via conformal linear metrics!
    let y0 := B.e p
    have hy0 : y0 ∈ B.ball1 := Metric.mem_ball_self B.hr
    obtain ⟨cp, hcp⟩ := sym_linear_eq_smul hd (H y0) (fun S _ => H_symm y0 S)
      (fun P Q hPs hQs hPQ hQP a i j k => by
        let fa : Euc d → ℝ := fun z => z a - y0 a
        have hfa : ContDiff ℝ ∞ fa :=
          (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.sub contDiff_const
        let m := glueConformalMetric gBg B P hPs fa hfa
        have hm : IsNondegenerate d m := glueConformalMetric_nondeg hgBg B hPs hQP fa hfa
        have hon := fun x (hx : x ∈ B.U1) => glueConformalMetric_on_U1 gBg B P hPs fa hfa hx
        have hmc := act_metricCompat_chart B hh hm hy0 i j k
        have hchr : ∀ r s l, chartChristoffel B m y0 r s l =
            confGamma (P * P) (Q * Q) a r s l :=
          chartChristoffel_conformal_linear B hPs hPQ hQP a hon
        have hG0 : chartMetricMat B (h.act m) y0 = H y0 (P * P) := by
          simpa [m, fa] using hact_mat hPs fa hfa hy0
        have hev : (fun z => chartMetricMat B (h.act m) z j k) =ᶠ[nhds y0]
            fun z => Real.exp (2 * (z a - y0 a)) * H y0 (P * P) j k :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy0) fun z hz => by
            have := congrFun (congrFun (hact_mat hPs fa hfa hz) j) k
            simpa [m, fa, H_const_sq hPs hQP z hz] using this
        let pa : Euc d →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) a
        have hlin : HasFDerivAt (fun z : Euc d => 2 * (pa z - y0 a)) ((2 : ℝ) • pa) y0 := by
          exact (pa.hasFDerivAt.sub_const (y0 a)).const_mul (2 : ℝ)
        have hexp : HasFDerivAt
            (fun z : Euc d => Real.exp (2 * (pa z - y0 a)) * H y0 (P * P) j k)
            (H y0 (P * P) j k • (Real.exp (2 * (pa y0 - y0 a)) • ((2 : ℝ) • pa))) y0 :=
          hlin.exp.mul_const (H y0 (P * P) j k)
        have hlhs : fderiv ℝ (fun z => chartMetricMat B (h.act m) z j k) y0 (eucBasis d i) =
            2 * (if i = a then H y0 (P * P) j k else 0) := by
          rw [hev.fderiv_eq,
            show (fun z : Euc d => Real.exp (2 * (z a - y0 a)) * H y0 (P * P) j k) =
              (fun z : Euc d => Real.exp (2 * (pa z - y0 a)) * H y0 (P * P) j k) from rfl,
            hexp.fderiv]
          have hpa : pa (eucBasis d i) = if i = a then 1 else 0 := by
            change (eucBasis d i) a = _; simp [eucBasis, eq_comm]
          have hpy0 : pa y0 = y0 a := rfl
          simp only [hpy0, sub_self, mul_zero, Real.exp_zero, one_smul, smul_apply, hpa,
            smul_eq_mul]
          by_cases hia : i = a
          · subst hia; simp only [↓reduceIte, mul_one]; ring
          · simp only [if_neg hia, mul_zero]
        rw [hlhs, hG0] at hmc
        simpa only [hchr] using hmc)
    -- Deduce `H y S = cp • S` for all `y ∈ B.ball1` and all symmetric `S`!
    have H_all : ∀ y ∈ B.ball1, ∀ S : Matrix (Fin d) (Fin d) ℝ, S.IsSymm → H y S = cp • S := by
      intro y hy
      have h1 : H y 1 = cp • 1 := by
        have := H_const_sq Matrix.isSymm_one (mul_one 1) y hy
        rw [mul_one] at this; exact this.trans (hcp 1 Matrix.isSymm_one)
      have hr1 : ∀ u : Fin d → ℝ, H y (Matrix.vecMulVec u u) = cp • Matrix.vecMulVec u u := by
        intro u
        let U := Matrix.vecMulVec u u
        let nu : ℝ := ∑ i : Fin d, u i * u i
        have hnu : 0 ≤ nu := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
        have hUs : U.IsSymm := by ext i j; simp [U, Matrix.vecMulVec_apply, mul_comm]
        have hUU : U * U = nu • U := by
          ext i j
          simp only [U, nu, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
            smul_eq_mul]
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
        let P : Matrix (Fin d) (Fin d) ℝ := 1 + U
        let s : ℝ := (1 + nu)⁻¹
        let Q : Matrix (Fin d) (Fin d) ℝ := 1 - s • U
        have hden : (1 + nu) ≠ 0 := by linarith
        have hQP : Q * P = 1 := by
          dsimp only [P, Q]
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
            Matrix.smul_mul, hUU, smul_smul]
          ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          have : (1 - s - s * nu) * U i j = 0 := by
            have : 1 - s - s * nu = 0 := by dsimp only [s]; field_simp [hden]; ring
            rw [this, zero_mul]
          linarith
        have hPP : P * P = 1 + (2 + nu) • U := by
          dsimp only [P]
          rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hUU]
          ext i j
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        have hcst := H_const_sq (Matrix.isSymm_one.add hUs) hQP y hy
        rw [hcp (P * P) (by rw [hPP]; exact Matrix.isSymm_one.add (hUs.smul _)), hPP,
          map_add, map_smul, h1, smul_add, smul_comm cp (2 + nu)] at hcst
        exact smul_right_injective _ (by linarith : (2 + nu) ≠ 0) (add_left_cancel hcst)
      intro S hS
      let ev : Fin d → Fin d → ℝ := fun i => Pi.single i 1
      have hpair : ∀ i j : Fin d,
          H y (Matrix.vecMulVec (ev i) (ev j) + Matrix.vecMulVec (ev j) (ev i)) =
            cp • (Matrix.vecMulVec (ev i) (ev j) + Matrix.vecMulVec (ev j) (ev i)) := by
        intro i j
        have hd2 : Matrix.vecMulVec (ev i) (ev j) + Matrix.vecMulVec (ev j) (ev i) =
            Matrix.vecMulVec (ev i + ev j) (ev i + ev j) -
              Matrix.vecMulVec (ev i) (ev i) - Matrix.vecMulVec (ev j) (ev j) := by
          ext a b; simp [Matrix.vecMulVec_apply]; ring
        rw [hd2, map_sub, map_sub, hr1, hr1, hr1, smul_sub, smul_sub]
      have hSd : (2 : ℝ) • S = ∑ i : Fin d, ∑ j : Fin d,
          S i j • (Matrix.vecMulVec (ev i) (ev j) + Matrix.vecMulVec (ev j) (ev i)) := by
        ext a b
        simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
          ev, Pi.single_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
        have s1 : (∑ i, ∑ j, S i j * ((if a = i then (1 : ℝ) else 0) * if b = j then 1 else 0)) =
            S a b := by simp [mul_ite]
        have s2 : (∑ i, ∑ j, S i j * ((if a = j then (1 : ℝ) else 0) * if b = i then 1 else 0)) =
            S b a := by simp [mul_ite]
        rw [s1, s2, hS.apply b a]; ring
      have h2eq : (2 : ℝ) • H y S = (2 : ℝ) • (cp • S) := by
        rw [← map_smul, hSd, map_sum]
        simp only [map_sum, map_smul, hpair, smul_comm _ cp, ← Finset.smul_sum]
        rw [← hSd, smul_comm]
      exact (smul_right_injective (Matrix (Fin d) (Fin d) ℝ) (two_ne_zero' ℝ)) h2eq
    have hcp_ne : cp ≠ 0 := by
      intro h0
      let i0 : Fin d := ⟨0, hd⟩
      have h10 := congrFun (congrFun (H_all y0 hy0 1 Matrix.isSymm_one) i0) i0
      rw [h0, zero_smul, Matrix.zero_apply] at h10
      have hinj : (ef (B.e.symm y0)) (fromMat (B.e.symm y0) 1) = 0 := by
        have hzero : toMat (B.e.symm y0) (ef (B.e.symm y0) (fromMat (B.e.symm y0) 1)) = 0 := by
          have := H_all y0 hy0 1 Matrix.isSymm_one; rwa [h0, zero_smul] at this
        have := congrArg (fromMat (B.e.symm y0)) hzero
        rwa [fromMat_toMat (B.symm_mem_U1 hy0), map_zero] at this
      have hfm0 : fromMat (B.e.symm y0) 1 = 0 := (ef (B.e.symm y0)).injective
        (hinj.trans (ef (B.e.symm y0)).map_zero.symm)
      have htm := congrFun (congrFun (congrArg (toMat (B.e.symm y0)) hfm0) i0) i0
      have hval1 : toMat (B.e.symm y0) (fromMat (B.e.symm y0) 1) i0 i0 = 1 := by
        change (chartPullbackFiber B (symPart 1) (symPart_isSymm 1) (B.e.symm y0)).1 _ _ = 1
        rw [chartPullbackFiber_partialAt B (symPart 1) (symPart_isSymm 1) (B.U1_sub_source (B.symm_mem_U1 hy0)),
          symPart_of_symm Matrix.isSymm_one, Matrix.one_apply_eq]
      rw [hval1] at htm
      exact one_ne_zero htm
    refine ⟨B.U1, cp, B.isOpen_U1, B.center_mem_U1, hcp_ne, fun x hx b => ?_⟩
    have hy : B.e x ∈ B.ball1 := B.map_mem_ball1 hx
    have hleft : B.e.symm (B.e x) = x := B.e.left_inv (B.U1_sub_source hx)
    have hsym : (toMat x b).IsSymm := by ext i j; exact b.2 _ _
    have hmat : toMat x (ef x b) = cp • toMat x b := by
      have hH := H_all (B.e x) hy (toMat x b) hsym
      change toMat (B.e.symm (B.e x))
        (ef (B.e.symm (B.e x)) (fromMat (B.e.symm (B.e x)) (toMat x b))) = _ at hH
      have : toMat x (ef x (fromMat x (toMat x b))) = cp • toMat x b := by
        rwa [hleft] at hH
      rwa [fromMat_toMat hx b] at this
    have := congrArg (fromMat x) hmat
    rwa [fromMat_toMat hx, map_smul, fromMat_toMat hx] at this
  -- Step 4d: Global constancy of the nonzero scalar `c(x)` by connectedness of `M`!
  choose U cfn hU_open hpU hcfn_ne hcfn_eq using hlocal
  -- Witness nonzero fiber element at every `x : M` (since `d ≥ 1` and `gBg` is positive-definite!):
  have hfib_nz : ∀ x : M, ∃ b : Sym2Fiber d M x, b ≠ 0 := fun x => by
    obtain ⟨B, _⟩ := ChartBall.exists_sub (d := d) (M := M) x isOpen_univ (Set.mem_univ x)
    let i0 : Fin d := ⟨0, hd⟩
    have hxe : x ∈ B.e.source := B.U1_sub_source B.center_mem_U1
    have hv_ne : B.partialAt i0 x ≠ 0 := fun h0 => by
      have h1 := B.mfderiv_e_partialAt i0 hxe
      rw [h0, show toEuc (mfderiv (𝓡 d) (𝓡 d) B.e x 0) = 0 from
        map_zero (mfderiv (𝓡 d) (𝓡 d) B.e x)] at h1
      have h2 := congrArg (fun w : Euc d => w i0) h1
      simp [eucBasis] at h2
    refine ⟨gBg.val x, fun h0 => ?_⟩
    have hpos := hgBg x (B.partialAt i0 x) hv_ne
    have : (gBg.val x).1 (B.partialAt i0 x) (B.partialAt i0 x) = 0 := by rw [h0]; rfl
    exact hpos.ne' this
  have hloc_const : IsLocallyConstant cfn := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    refine Filter.eventually_of_mem ((hU_open p).mem_nhds (hpU p)) fun q hq => ?_
    obtain ⟨b, hb⟩ := hfib_nz q
    have e1 : ef q b = cfn p • b := hcfn_eq p q hq b
    have e2 : ef q b = cfn q • b := hcfn_eq q q (hpU q) b
    have hsub : (cfn q - cfn p) • b = 0 := by rw [sub_smul, ← e1, ← e2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hb)
  obtain ⟨p0⟩ := (inferInstance : Nonempty M)
  let c0 : ℝˣ := Units.mk0 (cfn p0) (hcfn_ne p0)
  have hcfn_const : ∀ x : M, cfn x = (c0 : ℝ) :=
    fun x => hloc_const.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial
  have hact_eq : h.act = (scaleAut c0).act := by
    funext m
    have hval : (h.act m).val = (scaleSection (c0 : ℝ) m).val := by
      funext x
      rw [hef x m, hcfn_eq x x (hpU x), hcfn_const x]; rfl
    rcases h1 : h.act m with ⟨v1, s1⟩
    rcases h2 : (scaleAut c0).act m with ⟨v2, s2⟩
    have hv : v1 = v2 := by
      have e1 : (h.act m).val = v1 := by rw [h1]
      have e2 : ((scaleAut c0).act m).val = v2 := by rw [h2]
      exact e1.symm.trans (hval.trans e2)
    subst hv; rfl
  have hinv_eq : h.invAct = (scaleAut c0).invAct := by
    funext m
    calc h.invAct m = h.invAct ((scaleAut c0).act ((scaleAut c0).invAct m)) := by
          rw [(scaleAut c0).right_inv]
      _ = h.invAct (h.act ((scaleAut c0).invAct m)) := by rw [hact_eq]
      _ = (scaleAut c0).invAct m := h.left_inv _
  exact ⟨c0, sym2BundleAut_ext hbase hact_eq hinv_eq⟩

/-- Group homomorphism `scaleAutHom : ℝˣ →* Sym2BundleAut d M`. -/
noncomputable def scaleAutHom : ℝˣ →* Sym2BundleAut d M where
  toFun := scaleAut
  map_one' := sym2BundleAut_ext (Diffeomorph.ext fun _ => rfl)
    (funext fun m => by
      cases m; dsimp only [scaleAut, scaleSection, id]
      congr; funext x; exact one_smul ℝ _)
    (funext fun m => by
      cases m; dsimp only [scaleAut, scaleSection, id]
      congr; funext x; rw [inv_one, Units.val_one, one_smul])
  map_mul' a b := sym2BundleAut_ext (Diffeomorph.ext fun _ => rfl)
    (funext fun m => by
      rcases m with ⟨v, hv⟩
      change scaleSection ((a * b : ℝˣ) : ℝ) ⟨v, hv⟩ =
        scaleSection (a : ℝ) (scaleSection (b : ℝ) ⟨v, hv⟩)
      dsimp only [scaleSection]; congr; funext x; rw [Units.val_mul, mul_smul])
    (funext fun m => by
      rcases m with ⟨v, hv⟩
      change scaleSection (((a * b)⁻¹ : ℝˣ) : ℝ) ⟨v, hv⟩ =
        scaleSection ((b⁻¹ : ℝˣ) : ℝ) (scaleSection ((a⁻¹ : ℝˣ) : ℝ) ⟨v, hv⟩)
      dsimp only [scaleSection]; congr; funext x; rw [mul_inv_rev, Units.val_mul, mul_smul])

/-- For `d ≥ 1`, the unique maximal LCC-invariant subgroup `G` is topologically isomorphic as a
group to `ℝˣ` (and hence to the `1`-dimensional smooth Lie group `OneLieGroup`). -/
lemma finDim_of_pos (hd : 1 ≤ d) (G : Subgroup (Sym2BundleAut d M))
    (hG : Maximal (fun K : Subgroup (Sym2BundleAut d M) =>
      ∀ h ∈ K, LeavesLCCInvariant d h) G) :
    IsFiniteDimensionalLieGroup G := by
  let K0 : Subgroup (Sym2BundleAut d M) := (scaleAutHom (d := d) (M := M)).range
  have hK0_lcc : ∀ h ∈ K0, LeavesLCCInvariant d h := by
    rintro _ ⟨c, rfl⟩; exact leavesLCC_scaleAut c
  have hG_le : G ≤ K0 := fun h hhG => by
    obtain ⟨c, rfl⟩ := eq_scaleAut_of_leavesLCC hd (hG.1 h hhG)
    exact ⟨c, rfl⟩
  have hK0_le : K0 ≤ G := hG.2 hK0_lcc hG_le
  have hGK : G = K0 := le_antisymm hG_le hK0_le
  -- Pick witness `(gBg, p0, v0)` with `(gBg.val p0).1 v0 v0 > 0`!
  obtain ⟨gBg, _, hgBg⟩ := exists_riemannian_metric (d := d) (M := M)
  obtain ⟨p0⟩ := (inferInstance : Nonempty M)
  obtain ⟨B0, _⟩ := ChartBall.exists_sub (d := d) (M := M) p0 isOpen_univ (Set.mem_univ p0)
  let v0 : TangentSpace (𝓡 d) p0 := B0.partialAt ⟨0, hd⟩ p0
  have hv0_ne : v0 ≠ 0 := fun h0 => by
    have h1 := B0.mfderiv_e_partialAt ⟨0, hd⟩ (B0.U1_sub_source B0.center_mem_U1)
    change toEuc (mfderiv (𝓡 d) (𝓡 d) B0.e p0 v0) = _ at h1
    rw [h0, show toEuc (mfderiv (𝓡 d) (𝓡 d) B0.e p0 0) = 0 from
      map_zero (mfderiv (𝓡 d) (𝓡 d) B0.e p0)] at h1
    have h2 := congrArg (fun w : Euc d => w ⟨0, hd⟩) h1
    simp [eucBasis] at h2
  let α0 : ℝ := (gBg.val p0).1 v0 v0
  have hα0 : α0 ≠ 0 := (hgBg p0 v0 hv0_ne).ne'
  have hinj : Function.Injective (scaleAutHom (d := d) (M := M)) := fun a b hab => by
    have hev := congrArg
      (fun h : Sym2BundleAut d M => ((h.act gBg).val p0).1 v0 v0) hab
    change (a : ℝ) * α0 = (b : ℝ) * α0 at hev
    exact Units.ext (mul_right_cancel₀ hα0 hev)
  let toG : ℝˣ → G := fun c => ⟨scaleAutHom c, hK0_le ⟨c, rfl⟩⟩
  have hsurj : ∀ g : G, ∃ c : ℝˣ, toG c = g := fun g => by
    obtain ⟨c, hc⟩ := hG_le g.2
    exact ⟨c, Subtype.ext hc⟩
  have htoG_cont : Continuous toG := by
    refine Continuous.subtype_mk (continuous_induced_rng.mpr ?_) _
    refine continuous_pi fun m => continuous_pi fun x =>
      continuous_pi fun u => continuous_pi fun v => ?_
    have hc1 : Continuous (fun c : ℝˣ => (c : ℝ) * (m.val x).1 u v) :=
      Units.continuous_val.mul continuous_const
    have hc2 : Continuous (fun c : ℝˣ => ((c⁻¹ : ℝˣ) : ℝ) * (m.val x).1 u v) :=
      (Units.continuous_val.comp continuous_inv).mul continuous_const
    exact hc1.prodMk hc2
  let invG : G → ℝˣ := fun g => Classical.choose (hsurj g)
  have hleft : Function.LeftInverse invG toG := fun c =>
    hinj (congrArg Subtype.val (Classical.choose_spec (hsurj (toG c))))
  have hright : Function.RightInverse invG toG := fun g => Classical.choose_spec (hsurj g)
  have hinvG_cont : Continuous invG := by
    have heval : Continuous (fun h : Sym2BundleAut d M =>
        (((h.act gBg).val p0).1 v0 v0, ((h.invAct gBg).val p0).1 v0 v0)) := by
      have hid : Continuous (fun (h : Sym2BundleAut d M) (m : Sym2Section d M) (x : M)
          (u v : TangentSpace (𝓡 d) x) =>
            (((h.act m).val x).1 u v, ((h.invAct m).val x).1 u v)) :=
        continuous_induced_dom
      have h1 := (continuous_apply gBg).comp hid
      have h2 := (continuous_apply p0).comp h1
      have h3 := (continuous_apply v0).comp h2
      exact (continuous_apply v0).comp h3
    have hevG : Continuous (fun g : G =>
        (((g.1.act gBg).val p0).1 v0 v0 * α0⁻¹, ((g.1.invAct gBg).val p0).1 v0 v0 * α0⁻¹)) :=
      ((heval.fst.comp continuous_subtype_val).mul continuous_const).prodMk
        ((heval.snd.comp continuous_subtype_val).mul continuous_const)
    refine Units.isInducing_embedProduct.continuous_iff.mpr ?_
    have hfn : (Units.embedProduct ℝ ∘ invG) = fun g : G =>
        (((g.1.act gBg).val p0).1 v0 v0 * α0⁻¹,
         MulOpposite.op (((g.1.invAct gBg).val p0).1 v0 v0 * α0⁻¹)) := by
      funext g
      have hspec : g.1 = scaleAut (invG g) := (congrArg Subtype.val (hright g)).symm
      ext
      · change ((invG g : ℝˣ) : ℝ) = ((g.1.act gBg).val p0).1 v0 v0 * α0⁻¹
        rw [hspec]; change _ = ((invG g : ℝ) * α0) * α0⁻¹
        rw [mul_assoc, mul_inv_cancel₀ hα0, mul_one]
      · apply MulOpposite.unop_injective
        change (((invG g)⁻¹ : ℝˣ) : ℝ) = ((g.1.invAct gBg).val p0).1 v0 v0 * α0⁻¹
        rw [hspec]; change _ = ((((invG g)⁻¹ : ℝˣ) : ℝ) * α0) * α0⁻¹
        rw [mul_assoc, mul_inv_cancel₀ hα0, mul_one]
    rw [hfn]
    exact hevG.fst.prodMk (MulOpposite.continuous_op.comp hevG.snd)
  let equivUnits : G ≃ₜ* ℝˣ :=
    { toFun := invG
      invFun := toG
      left_inv := hright
      right_inv := hleft
      map_mul' := fun g₁ g₂ => hinj (by
        have h1 : (toG (invG (g₁ * g₂))).1 = g₁.1 * g₂.1 := congrArg Subtype.val (hright (g₁ * g₂))
        have h2 : (toG (invG g₁ * invG g₂)).1 = g₁.1 * g₂.1 := by
          change scaleAutHom (invG g₁ * invG g₂) = _
          rw [map_mul]
          exact congrArg₂ (· * ·) (congrArg Subtype.val (hright g₁))
            (congrArg Subtype.val (hright g₂))
        exact h1.trans h2.symm)
      continuous_toFun := hinvG_cont
      continuous_invFun := htoG_cont }
  refine ⟨1, OneLieGroup, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, isManifold_oneLieGroup, lieGroup_oneLieGroup,
    ⟨equivUnits.trans realUnitsToOneLieGroup⟩⟩

end Classification

section DimZero

open OMA.S_mo_327199

/-- Case `d = 0`: a connected Hausdorff `0`-manifold is a single point, so `Sym2BundleAut 0 M` and
every subgroup `G` are trivial (`0`-dimensional smooth Lie groups). -/
lemma finDim_of_zero {M : Type} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [ChartedSpace (Euc 0) M] [IsManifold (𝓡 0) ∞ M]
    (G : Subgroup (Sym2BundleAut 0 M)) :
    IsFiniteDimensionalLieGroup G := by
  have hsubM : Subsingleton M := ⟨fun x y => by
    have hopen : IsOpen ({x} : Set M) := by
      let e := chartAt (Euc 0) x
      have heq : ({x} : Set M) = e.source := by
        ext z; constructor
        · rintro rfl; exact mem_chart_source (Euc 0) _
        · intro hz
          have hez : e z = e x := Subsingleton.elim _ _
          have := congrArg e.symm hez
          rwa [e.left_inv hz, e.left_inv (mem_chart_source (Euc 0) x)] at this
      rw [heq]; exact e.open_source
    have hclopen : IsClopen ({x} : Set M) := ⟨isClosed_singleton, hopen⟩
    have huniv : ({x} : Set M) = Set.univ :=
      (isClopen_iff.mp hclopen).resolve_left (Set.singleton_nonempty x).ne_empty
    have hy : y ∈ ({x} : Set M) := huniv.symm ▸ Set.mem_univ y
    exact hy.symm⟩
  have hsubSec : Subsingleton (Sym2Section 0 M) := ⟨fun m₁ m₂ => by
    have hval : m₁.val = m₂.val := funext fun x => Subtype.ext (LinearMap.ext fun u =>
      LinearMap.ext fun v => by
        have hu : u = 0 := (inferInstance : Subsingleton (Euc 0)).elim u 0
        rw [hu, map_zero]; exact (LinearMap.zero_apply v).trans (by rw [map_zero]; rfl))
    cases m₁; cases m₂; cases hval; rfl⟩
  have hsubAut : Subsingleton (Sym2BundleAut 0 M) := ⟨fun a b =>
    sym2BundleAut_ext (Diffeomorph.ext fun _ => hsubM.elim _ _)
      (funext fun _ => hsubSec.elim _ _)
      (funext fun _ => hsubSec.elim _ _)⟩
  have _ : Subsingleton G := ⟨fun a b => Subtype.ext (hsubAut.elim a.1 b.1)⟩
  exact ⟨0, ZeroLieGroup, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, instIsManifoldZeroLieGroup, instLieGroupZeroLieGroup,
    ⟨subsingletonToZeroLieGroup G⟩⟩

end DimZero

end Mo327199

/-- Affirmative solution to MathOverflow 327199: on every connected smooth finite-dimensional
manifold `M` without boundary, the unique maximal subgroup `G` of smooth vector bundle
automorphisms of `Sym^2(T^* M)` whose action on the smooth non-degenerate sections leaves the
Levi-Civita connection invariant is finite dimensional (trivial of dimension `0` when
`dim M = 0`, and consisting of nonzero constant scalar homotheties isomorphic to `R^x` of
dimension `1` when `dim M >= 1`). -/
theorem OMA.solution : type_of% @OMA.S_mo_327199.main := by
  intro d M _ _ _ _ _ _ G hG
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Mo327199.finDim_of_zero G
  · exact Mo327199.finDim_of_pos hd G hG
