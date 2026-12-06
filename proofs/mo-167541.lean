import OMAStatements.S_mo_167541

open scoped unitInterval

namespace OMA.S_mo_167541

private theorem noCircleContraction (H : C(I × Circle, Circle))
    (h₀ : ∀ z, H (0, z) = z) (h₁ : ∀ z, H (1, z) = H (1, 1)) : False := by
  let e : C(I, ℝ) := ⟨fun s => (s : ℝ) * (2 * Real.pi), by fun_prop⟩
  let F : C(I × I, Circle) :=
    ⟨fun ts => H (ts.1, Circle.exp (e ts.2)), by fun_prop⟩
  have hF : ∀ s, F (0, s) = Circle.exp (e s) := fun s => h₀ _
  let L := Circle.isCoveringMap_exp.liftHomotopy F e hF
  have lifts (t s : I) : Circle.exp (L (t, s)) = F (t, s) :=
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts F e hF) (t, s)
  have lzero (s : I) : L (0, s) = e s :=
    Circle.isCoveringMap_exp.liftHomotopy_zero F e hF s
  have ends (t : I) : F (t, 1) = F (t, 0) := by
    change H (t, Circle.exp ((1 : ℝ) * (2 * Real.pi))) =
      H (t, Circle.exp ((0 : ℝ) * (2 * Real.pi)))
    simp
  have heq : (fun t : I => L (t, 1)) = fun t : I => L (t, 0) + 2 * Real.pi := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq (a := (0 : I))
    · fun_prop
    · fun_prop
    · funext t
      change Circle.exp (L (t, 1)) = Circle.exp (L (t, 0) + 2 * Real.pi)
      rw [Circle.exp_add_two_pi, lifts, lifts, ends]
    · rw [lzero, lzero]
      change (1 : ℝ) * (2 * Real.pi) = 0 * (2 * Real.pi) + 2 * Real.pi
      ring
  have he : L (1, 1) = L (1, 0) := by
    apply Circle.isCoveringMap_exp.const_of_comp (g := fun s : I => L (1, s))
    · fun_prop
    · intro a b
      rw [lifts, lifts]
      exact (h₁ _).trans (h₁ _).symm
  have hp := congr_fun heq (1 : I)
  linarith [Real.pi_pos]


noncomputable section

theorem continuous_tube : Continuous tube := by
  unfold tube
  fun_prop

def pt (t : I) (z : Circle) : X := ⟨tube (t, z), ⟨(t,z), rfl⟩⟩

private theorem pt_cap (z : Circle) :
    pt 0 z = pt 0 1 ∧ pt 1 z = pt 1 1 := by
  constructor <;> apply Subtype.ext <;> simp [pt, tube]

instance : ConnectedSpace X := isConnected_iff_connectedSpace.mp (isConnected_range continuous_tube)
instance : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_range continuous_tube)

def diagP : Mat := !![1, 0; 0, 0]

def projMatrix (x : X) : Mat :=
  !![(x.val.1 : ℂ), x.val.2; star x.val.2, 1 - (x.val.1 : ℂ)]

def bott : C(X, Mat) :=
  ⟨projMatrix, by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [projMatrix] <;> fun_prop⟩

private theorem tube_norm (x : X) :
    Complex.normSq x.val.2 = x.val.1 * (1 - x.val.1) := by
  rcases x with ⟨x, ⟨⟨t,z⟩, rfl⟩⟩
  change Complex.normSq ((Real.sqrt ((t : ℝ) * (1 - (t : ℝ))) : ℂ) * (z : ℂ)) = _
  rw [Complex.normSq_mul, Circle.normSq_coe, mul_one, Complex.normSq_ofReal,
    Real.mul_self_sqrt (mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2))]
  rfl

private theorem bott_proj : IsStarProjection bott := by
  rw [isStarProjection_iff']
  constructor
  · ext x i j
    have h : x.val.2 * star x.val.2 = (x.val.1 : ℂ) * (1 - (x.val.1 : ℂ)) := by
      rw [Complex.star_def, Complex.mul_conj, tube_norm]
      push_cast
      ring
    have h' : star x.val.2 * x.val.2 = (x.val.1 : ℂ) * (1 - (x.val.1 : ℂ)) := by
      rw [mul_comm, h]
    change x.val.2 * (starRingEnd ℂ) x.val.2 = _ at h
    change (starRingEnd ℂ) x.val.2 * x.val.2 = _ at h'
    fin_cases i <;> fin_cases j <;>
      simp [bott, projMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | rw [h]; ring | rw [h']; ring | ring
  · ext x i j
    fin_cases i <;> fin_cases j <;>
      simp [bott, projMatrix]

private theorem diagP_proj : IsStarProjection diagP := by
  rw [isStarProjection_iff']
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [diagP, Matrix.mul_apply, Fin.sum_univ_two]

private theorem firstColumn (U : Mat) (x : X) (hU : projMatrix x = U * diagP * star U) :
    Complex.normSq (U 0 0) = x.val.1 ∧
    Complex.normSq (U 1 0) = 1 - x.val.1 ∧
    U 0 0 * star (U 1 0) = x.val.2 := by
  have h00 := congrArg (fun m : Mat => m 0 0) hU
  have h11 := congrArg (fun m : Mat => m 1 1) hU
  have h01 := congrArg (fun m : Mat => m 0 1) hU
  simp [projMatrix, diagP, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] at h00 h11 h01
  refine ⟨?_, ?_, h01.symm⟩
  · change (x.val.1 : ℂ) = U 0 0 * (star (U 0 0)) at h00
    rw [Complex.star_def, Complex.mul_conj] at h00
    exact_mod_cast h00.symm
  · change 1 - (x.val.1 : ℂ) = U 1 0 * (star (U 1 0)) at h11
    rw [Complex.star_def, Complex.mul_conj] at h11
    exact_mod_cast h11.symm

private def upper (s : I) : I := ⟨(1 + (s : ℝ)) / 2, by
  constructor <;> linarith [s.2.1, s.2.2]⟩

private def lower (s : I) : I := ⟨(1 - (s : ℝ)) / 2, by
  constructor <;> linarith [s.2.1, s.2.2]⟩

private theorem continuous_pt : Continuous (fun tz : I × Circle => pt tz.1 tz.2) :=
  continuous_tube.subtype_mk _

private theorem noContinuousDiagonalization (U : C(X, Mat))
    (hU : bott = U * ContinuousMap.const X diagP * star U) : False := by
  have hcol (x : X) := firstColumn (U x) x
    (congrArg (fun v : C(X, Mat) => v x) hU)
  let a (sz : I × Circle) := U (pt (upper sz.1) sz.2) 0 0
  let b (sz : I × Circle) := U (pt (lower sz.1) sz.2) 1 0
  have ca : Continuous a := by
    have ht : Continuous upper := by unfold upper; fun_prop
    exact (U.continuous.comp (continuous_pt.comp
      ((ht.comp continuous_fst).prodMk continuous_snd))).matrix_elem _ _
  have cb : Continuous b := by
    have ht : Continuous lower := by unfold lower; fun_prop
    exact (U.continuous.comp (continuous_pt.comp
      ((ht.comp continuous_fst).prodMk continuous_snd))).matrix_elem _ _
  have ha (sz : I × Circle) : Complex.normSq (a sz) = (1 + (sz.1 : ℝ)) / 2 :=
    (hcol _).1
  have hb (sz : I × Circle) : Complex.normSq (b sz) = (1 + (sz.1 : ℝ)) / 2 := by
    rw [(hcol (pt (lower sz.1) sz.2)).2.1]
    change 1 - (1 - (sz.1 : ℝ)) / 2 = _
    ring
  have hpos (sz : I × Circle) : 0 < (1 + (sz.1 : ℝ)) / 2 := by
    linarith [sz.1.2.1]
  have bne (sz : I × Circle) : b sz ≠ 0 := by
    intro h
    have := (hb sz).symm.trans (by rw [h, Complex.normSq_zero])
    linarith [hpos sz]
  have hmem (sz : I × Circle) : a sz / b sz ∈ Submonoid.unitSphere ℂ := by
    apply mem_sphere_zero_iff_norm.mpr
    have h : Complex.normSq (a sz / b sz) = 1 := by
      rw [Complex.normSq_div, ha, hb, div_self (ne_of_gt (hpos sz))]
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (a sz / b sz)]
  let H : C(I × Circle, Circle) :=
    ⟨fun sz => ⟨a sz / b sz, hmem sz⟩, (ca.div cb bne).subtype_mk hmem⟩
  apply noCircleContraction H
  · intro z
    apply Circle.ext
    change a (0,z) / b (0,z) = (z : ℂ)
    apply (div_eq_iff (bne (0,z))).2
    have hup : upper (0 : I) = lower (0 : I) := by
      apply Subtype.ext
      norm_num [upper, lower]
    have hcol0 := (hcol (pt (upper 0) z)).2.2
    change a (0,z) * star (U (pt (upper 0) z) 1 0) =
      (Real.sqrt ((upper 0 : ℝ) * (1 - (upper 0 : ℝ))) : ℂ) * (z : ℂ) at hcol0
    have hs : Real.sqrt ((upper 0 : ℝ) * (1 - (upper 0 : ℝ))) = 1/2 := by
      apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : 0 < (1/2 : ℝ))).2
      norm_num [upper]
    rw [hs, hup] at hcol0
    change a (0,z) * star (b (0,z)) = _ at hcol0
    have hbb : b (0,z) * star (b (0,z)) = ((1/2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, hb]
      norm_num
    apply mul_right_cancel₀ (show star (b (0,z)) ≠ 0 from star_ne_zero.mpr (bne _))
    rw [hcol0, mul_assoc, hbb, mul_comm]
  · intro z
    apply Circle.ext
    change a (1,z) / b (1,z) = a (1,1) / b (1,1)
    have hu : upper (1 : I) = 1 := by apply Subtype.ext; norm_num [upper]
    have hl : lower (1 : I) = 0 := by apply Subtype.ext; norm_num [lower]
    simp only [a, b, hu, hl, (pt_cap z).1, (pt_cap z).2]


private theorem conjRefl {R : Type*} [Monoid R] [StarMul R] (p : R) : ConjEq p p :=
  ⟨1, by simp⟩

private theorem conjSymm {R : Type*} [Monoid R] [StarMul R] {p q : R}
    (h : ConjEq p q) : ConjEq q p := by
  rcases h with ⟨u, rfl⟩
  refine ⟨star u, ?_⟩
  simp only [Unitary.coe_star, star_star]
  calc
    p = (star (u : R) * u) * p * (star (u : R) * u) := by simp
    _ = _ := by simp only [mul_assoc]

private theorem conjTrans {R : Type*} [Monoid R] [StarMul R] {p q r : R}
    (hpq : ConjEq p q) (hqr : ConjEq q r) : ConjEq p r := by
  rcases hpq with ⟨u, rfl⟩
  rcases hqr with ⟨v, rfl⟩
  refine ⟨v*u, ?_⟩
  simp [mul_assoc, star_mul]

private theorem scalarClasses : AtMostClasses C(X, ℂ) 2 := by
  refine ⟨![0, 1], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · intro p hp
    have vals (x : X) : p x = 0 ∨ p x = 1 := by
      have h := congrArg (fun f : C(X, ℂ) => f x) hp.isIdempotentElem.eq
      change p x * p x = p x at h
      have h' : p x * (p x - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
      exact (mul_eq_zero.mp h').imp id sub_eq_zero.mp
    let D : Set ℂ := {0, 1}
    have hf : D.Finite := by simp [D]
    have hr : Set.range p ⊆ D := by
      rintro _ ⟨x,rfl⟩
      simpa [D] using vals x
    have hsub := (isConnected_range p.continuous).isPreconnected.isDiscrete_iff_subsingleton.mp
      ((hf.isDiscrete).mono hr)
    let x₀ := pt 0 1
    have hc (x : X) : p x = p x₀ := hsub ⟨x,rfl⟩ ⟨x₀,rfl⟩
    rcases vals x₀ with h | h
    · have : p = 0 := ContinuousMap.ext fun x => (hc x).trans h
      subst p
      exact ⟨0, conjRefl 0⟩
    · have : p = 1 := ContinuousMap.ext fun x => (hc x).trans h
      subst p
      exact ⟨1, conjRefl 1⟩

private def swapMat : Mat := !![0, 1; 1, 0]

private theorem swapUnitary : swapMat ∈ unitary Mat := by
  rw [Unitary.mem_iff]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [swapMat, Matrix.mul_apply, Fin.sum_univ_two]

private theorem matrixClasses : AtMostClasses Mat 3 := by
  refine ⟨![0, diagP, 1], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [diagP_proj]
  · intro p hp
    classical
    have hh : p.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr hp.isSelfAdjoint
    let d : Fin 2 → ℂ := RCLike.ofReal ∘ hh.eigenvalues
    let U := hh.eigenvectorUnitary
    let aut := Unitary.conjStarAlgAut ℂ Mat U
    have spec : p = aut (Matrix.diagonal d) := hh.spectral_theorem
    have hd : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d := by
      apply aut.injective
      change aut (Matrix.diagonal d * Matrix.diagonal d) = aut (Matrix.diagonal d)
      rw [map_mul]
      change aut (Matrix.diagonal d) * aut (Matrix.diagonal d) = aut (Matrix.diagonal d)
      rw [← spec, hp.isIdempotentElem.eq]
    have bits (i : Fin 2) : d i = 0 ∨ d i = 1 := by
      rw [Matrix.diagonal_mul_diagonal] at hd
      have h := congrArg (fun A : Mat => A i i) hd
      simp only [Matrix.diagonal_apply_eq] at h
      have h' : d i * (d i - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
      exact (mul_eq_zero.mp h').imp id sub_eq_zero.mp
    have hc : ConjEq (Matrix.diagonal d) p := ⟨U, spec⟩
    rcases bits 0 with h₀ | h₀ <;> rcases bits 1 with h₁ | h₁
    · refine ⟨0, ?_⟩
      have : Matrix.diagonal d = 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, h₀, h₁]
      rwa [this] at hc
    · refine ⟨1, conjTrans ⟨⟨swapMat, swapUnitary⟩, ?_⟩ hc⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [swapMat, diagP, Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_two, h₀, h₁]
    · refine ⟨1, ?_⟩
      have : Matrix.diagonal d = diagP := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, diagP, h₀, h₁]
      rwa [this] at hc
    · refine ⟨2, ?_⟩
      have : Matrix.diagonal d = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, h₀, h₁]
      rwa [this] at hc

private def four : Fin 4 → C(X, Mat) := ![0, ContinuousMap.const X diagP, 1, bott]

private theorem fourProj (i : Fin 4) : IsStarProjection (four i) := by
  fin_cases i
  · simp [four]
  · rw [isStarProjection_iff']
    exact ⟨ContinuousMap.ext fun _ => diagP_proj.isIdempotentElem.eq,
      ContinuousMap.ext fun _ => diagP_proj.isSelfAdjoint⟩
  · simp [four]
  · simpa [four] using bott_proj

private theorem traceConj {p q : C(X, Mat)} (h : ConjEq p q) (x : X) :
    Matrix.trace (q x) = Matrix.trace (p x) := by
  rcases h with ⟨u, rfl⟩
  have hu := congrArg (fun f : C(X, Mat) => f x) (Unitary.coe_star_mul_self u)
  change star ((u : C(X, Mat)) x) * (u : C(X, Mat)) x = 1 at hu
  simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply]
  rw [Matrix.trace_mul_comm, ← mul_assoc, hu, one_mul]

private def traceLabel : Fin 4 → ℂ := ![0, 1, 2, 1]

private theorem traceFour (i : Fin 4) (x : X) :
    Matrix.trace (four i x) = traceLabel i := by
  fin_cases i <;> simp [four, traceLabel, diagP, Matrix.trace_fin_two, bott, projMatrix]

set_option maxHeartbeats 800000 in
private theorem fourNe (i j : Fin 4) (h : ConjEq (four i) (four j)) : i = j := by
  have ht := traceConj h (pt 0 1)
  rw [traceFour, traceFour] at ht
  fin_cases i <;> fin_cases j <;> norm_num [traceLabel] at ht <;> try rfl
  · obtain ⟨u, hu⟩ := h
    exact False.elim (noContinuousDiagonalization _ hu)
  · obtain ⟨u, hu⟩ := conjSymm h
    exact False.elim (noContinuousDiagonalization _ hu)

private theorem tensorClasses : ¬ AtMostClasses C(X, Mat) 3 := by
  rintro ⟨reps, -, h⟩
  classical
  choose f hf using fun i => h (four i) (fourProj i)
  have hinj : Function.Injective f := by
    intro i j hij
    apply fourNe
    exact conjTrans (conjSymm (hf i)) (hij ▸ hf j)
  have := Fintype.card_le_of_injective f hinj
  simp at this

theorem solveConcrete : Nonempty X ∧ CompactSpace X ∧ ConnectedSpace X ∧
    AtMostClasses C(X, ℂ) 2 ∧ AtMostClasses Mat 3 ∧ ¬ AtMostClasses C(X, Mat) 3 :=
  ⟨⟨pt 0 1⟩, inferInstance, inferInstance, scalarClasses, matrixClasses, tensorClasses⟩

end
end OMA.S_mo_167541

theorem OMA.solution : type_of% @OMA.S_mo_167541.main :=
  OMA.S_mo_167541.solveConcrete
