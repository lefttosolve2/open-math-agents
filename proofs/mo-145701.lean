import OMAStatements.S_mo_145701
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic

open Filter Matrix Set Topology
open scoped unitInterval

namespace RingUnitsRotation

noncomputable section

abbrev period : ℝ := 2 * Real.pi
abbrev Loop := AddCircle period

def periodicRing : Subring (ℝ → ℝ) where
  carrier := {f | AnalyticOnNhd ℝ f univ ∧ Function.Periodic f period}
  zero_mem' := ⟨analyticOnNhd_const, fun _ => rfl⟩
  one_mem' := ⟨analyticOnNhd_const, fun _ => rfl⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, fun x =>
    congrArg₂ (fun a b : ℝ => a + b) (hf.2 x) (hg.2 x)⟩
  neg_mem' hf := ⟨hf.1.neg, fun x => congrArg (fun a : ℝ => -a) (hf.2 x)⟩
  mul_mem' hf hg := ⟨hf.1.mul hg.1, fun x =>
    congrArg₂ (fun a b : ℝ => a * b) (hf.2 x) (hg.2 x)⟩

abbrev R := ↥periodicRing

def atReal (x : ℝ) : R →+* ℝ where
  toFun f := f.val x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem continuous_function (f : R) : Continuous f.val :=
  continuousOn_univ.mp f.property.1.continuousOn

instance domain : IsDomain R := by
  let hnd : NoZeroDivisors R := ⟨fun {f g} h => by
    by_cases hf : f = 0
    · exact Or.inl hf
    · right
      have ⟨x, hx⟩ : ∃ x, f.val x ≠ 0 := by
        by_contra! hn
        exact hf (Subtype.ext (funext hn))
      have hne : ∀ᶠ y in 𝓝 x, f.val y ≠ 0 :=
        (isOpen_ne.preimage (continuous_function f)).mem_nhds hx
      have hzero : g.val =ᶠ[𝓝 x] 0 := by
        filter_upwards [hne] with y hy
        have hm : f.val y * g.val y = 0 := congrArg (atReal y) h
        exact (mul_eq_zero.mp hm).resolve_left hy
      exact Subtype.ext (funext fun y =>
        g.property.1.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          isPreconnected_univ (mem_univ x) hzero (mem_univ y))⟩
  let _ := hnd
  exact NoZeroDivisors.to_isDomain R

theorem isUnit_nonvanishing (f : R) (hf : ∀ x, f.val x ≠ 0) : IsUnit f := by
  let fi : R := ⟨fun x => (f.val x)⁻¹, f.property.1.inv (fun x _ => hf x),
    fun x => congrArg (fun a : ℝ => a⁻¹) (f.property.2 x)⟩
  exact ⟨⟨f, fi, Subtype.ext (funext fun x => mul_inv_cancel₀ (hf x)),
    Subtype.ext (funext fun x => inv_mul_cancel₀ (hf x))⟩, rfl⟩

def constant (r : ℝ) : R :=
  ⟨fun _ => r, analyticOnNhd_const, fun _ => rfl⟩

theorem unit_generated : Subring.closure (range fun u : Rˣ => (u : R)) = ⊤ := by
  apply top_unique
  intro f _
  have bdd : BddAbove (range f.val) := by
    rw [← f.property.2.image_Icc (by positivity : 0 < period) 0]
    exact (isCompact_Icc.image (continuous_function f)).bddAbove
  obtain ⟨b, hb⟩ := bdd
  let c := max b 0 + 1
  have hc : 0 < c := by dsimp [c]; linarith [le_max_right b (0 : ℝ)]
  have hf : IsUnit (f - constant c) := isUnit_nonvanishing _ (fun x => by
    change f.val x - c ≠ 0
    have := hb (mem_range_self x)
    dsimp [c]
    linarith [le_max_left b (0 : ℝ)])
  have hC : IsUnit (constant c) := isUnit_nonvanishing _ (fun _ => hc.ne')
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hC
  have h1 := Subring.subset_closure (s := range fun u : Rˣ => (u : R)) ⟨u, hu⟩
  have h2 := Subring.subset_closure (s := range fun u : Rˣ => (u : R)) ⟨v, hv⟩
  simpa only [sub_add_cancel] using add_mem h1 h2

def atLoop : Loop → R →+* ℝ :=
  Function.Periodic.lift (f := atReal) (fun x => by
    ext f
    exact f.property.2 x)

theorem atLoop_ofReal (x : ℝ) (f : R) :
    atLoop (x : Loop) f = f.val x := rfl

def matrixLoop (g : GL (Fin 2) R) (x : Loop) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (atLoop x) g

theorem matrixLoop_continuous (g : GL (Fin 2) R) : Continuous (matrixLoop g) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  refine Units.continuous_iff.mpr ⟨continuous_matrix fun i j => ?_,
    continuous_matrix fun i j => ?_⟩
  · exact continuous_function (g i j)
  · exact continuous_function (g⁻¹ i j)

def trivialLoops : Subgroup (GL (Fin 2) R) where
  carrier := {g | ∃ (c : GL (Fin 2) ℝ) (H : C(I × Loop, GL (Fin 2) ℝ)),
    (∀ x, H (0, x) = c) ∧ ∀ x, H (1, x) = matrixLoop g x}
  one_mem' := ⟨1, ContinuousMap.const _ 1, fun _ => rfl, fun x => by simp [matrixLoop]⟩
  mul_mem' := by
    rintro g g' ⟨c, H, h0, h1⟩ ⟨c', H', h0', h1'⟩
    exact ⟨c * c', H * H', fun x => by simp [h0, h0'],
      fun x => by simp [h1, h1', matrixLoop]⟩
  inv_mem' := by
    rintro g ⟨c, H, h0, h1⟩
    exact ⟨c⁻¹, H⁻¹, fun x => by simp [h0], fun x => by simp [h1, matrixLoop]⟩

theorem integer_trivial (g : GL (Fin 2) ℤ) :
    GeneralLinearGroup.map (Int.castRingHom R) g ∈ trivialLoops := by
  let c := GeneralLinearGroup.map (Int.castRingHom ℝ) g
  refine ⟨c, ContinuousMap.const _ c, fun _ => rfl, fun x => ?_⟩
  change c = matrixLoop (GeneralLinearGroup.map (Int.castRingHom R) g) x
  apply GeneralLinearGroup.ext
  simp [c, matrixLoop, GeneralLinearGroup.map_apply]

def diagonalGL (d : Fin 2 → ℝˣ) : GL (Fin 2) ℝ :=
  ⟨Matrix.diagonal (fun i => (d i : ℝ)), Matrix.diagonal (fun i => (↑((d i)⁻¹) : ℝ)),
    by simp [Matrix.diagonal_mul_diagonal], by simp [Matrix.diagonal_mul_diagonal]⟩

theorem diagonalGL_continuous : Continuous diagonalGL := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · change Continuous (fun d : Fin 2 → ℝˣ => Matrix.diagonal (fun i => (d i : ℝ)))
    apply continuous_matrix
    intro i j
    by_cases h : i = j <;> simpa [Matrix.diagonal, h] using
      (show Continuous (fun d : Fin 2 → ℝˣ => if i = j then (d i : ℝ) else 0) by
        split_ifs <;> fun_prop)
  · change Continuous (fun d : Fin 2 → ℝˣ =>
      Matrix.diagonal (fun i => (↑((d i)⁻¹) : ℝ)))
    apply continuous_matrix
    intro i j
    by_cases h : i = j <;> simpa [Matrix.diagonal, h] using
      (show Continuous (fun d : Fin 2 → ℝˣ => if i = j then (↑((d i)⁻¹) : ℝ) else 0) by
        split_ifs <;> fun_prop)

theorem choice_sign {f : Loop → ℝ} (hf : Continuous f) (hn : ∀ x, f x ≠ 0) :
    (∀ x, 0 < f x) ∨ (∀ x, f x < 0) := by
  have hi := (isPreconnected_range hf).ordConnected
  rcases lt_or_gt_of_ne (hn 0) with h | h
  · right
    intro x
    by_contra! hx
    obtain ⟨y, hy⟩ := hi.out (mem_range_self 0) (mem_range_self x) ⟨h.le, hx⟩
    exact hn y hy
  · left
    intro x
    by_contra! hx
    obtain ⟨y, hy⟩ := hi.out (mem_range_self x) (mem_range_self 0) ⟨hx, h.le⟩
    exact hn y hy

theorem diagonal_trivial (g : GL (Fin 2) R) (hg : ∀ i j, i ≠ j → g i j = 0) :
    g ∈ trivialLoops := by
  let a (x : Loop) (i : Fin 2) := matrixLoop g x i i
  have ha (i : Fin 2) : Continuous (fun x => a x i) :=
    (continuous_apply i).comp (GeneralLinearGroup.continuous_apply _ (matrixLoop_continuous g) i)
  have off (x : Loop) (i j : Fin 2) (h : i ≠ j) : matrixLoop g x i j = 0 := by
    simp [matrixLoop, GeneralLinearGroup.map_apply, hg i j h]
  have ne (x : Loop) (i : Fin 2) : a x i ≠ 0 := by
    have nd := (matrixLoop g x).det_ne_zero
    rw [Matrix.det_fin_two, off x 0 1 (by decide), zero_mul, sub_zero] at nd
    fin_cases i
    · exact (mul_ne_zero_iff.mp nd).1
    · exact (mul_ne_zero_iff.mp nd).2
  let b (p : I × Loop) (i : Fin 2) :=
    (1 - (p.1 : ℝ)) * a 0 i + (p.1 : ℝ) * a p.2 i
  have hb (i : Fin 2) : Continuous (fun p => b p i) := by
    unfold b
    fun_prop
  have bn (p : I × Loop) (i : Fin 2) : b p i ≠ 0 := by
    have h0 := p.1.2.1
    have h1 := p.1.2.2
    have hs := choice_sign (ha i) (fun x => ne x i)
    change (1 - (p.1 : ℝ)) * a 0 i + (p.1 : ℝ) * a p.2 i ≠ 0
    rcases hs with hs | hs
    · have x := hs 0
      have y := hs p.2
      rcases eq_or_lt_of_le h0 with hh | hh
      · rw [← hh]
        simpa using x.ne'
      · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h1) x.le)
          (mul_pos hh y)).ne'
    · have x := hs 0
      have y := hs p.2
      rcases eq_or_lt_of_le h0 with hh | hh
      · rw [← hh]
        simpa using x.ne
      · exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr h1) x.le) (mul_neg_of_pos_of_neg hh y)).ne
  let d (p : I × Loop) (i : Fin 2) := Units.mk0 (b p i) (bn p i)
  have hd : Continuous d := by
    apply continuous_pi
    intro i
    apply Units.isEmbedding_val₀.isInducing.continuous_iff.mpr
    exact hb i
  let H : C(I × Loop, GL (Fin 2) ℝ) :=
    ⟨fun p => diagonalGL (d p), diagonalGL_continuous.comp hd⟩
  refine ⟨diagonalGL (fun i => Units.mk0 (a 0 i) (ne 0 i)), H, ?_, ?_⟩
  · intro x
    apply GeneralLinearGroup.ext
    intro i j
    simp [H, d, diagonalGL, b]
  · intro x
    apply GeneralLinearGroup.ext
    intro i j
    by_cases h : i = j
    · subst j
      simp [H, d, diagonalGL, b, a]
    · simp [H, d, diagonalGL, h, off x i j h]

def cosine : R := ⟨Real.cos, Real.analyticOnNhd_cos, Real.cos_periodic⟩

def sine : R := ⟨Real.sin, Real.analyticOnNhd_sin, Real.sin_periodic⟩

def rotationMatrix : Matrix (Fin 2) (Fin 2) R := !![cosine, -sine; sine, cosine]

theorem rotation_det : rotationMatrix.det = 1 := by
  rw [Matrix.det_fin_two]
  change cosine * cosine - (-sine) * sine = 1
  apply Subtype.ext
  funext x
  change Real.cos x * Real.cos x - (-Real.sin x) * Real.sin x = 1
  nlinarith [Real.sin_sq_add_cos_sq x]

def rotation : GL (Fin 2) R :=
  GeneralLinearGroup.mk'' rotationMatrix (rotation_det.symm ▸ isUnit_one)

def firstColumn (g : GL (Fin 2) ℝ) : ℂ :=
  (g 0 0 : ℂ) + (g 1 0 : ℂ) * Complex.I

theorem firstColumn_nonzero (g : GL (Fin 2) ℝ) : firstColumn g ≠ 0 := by
  intro h
  have h0 : g 0 0 = 0 := by simpa [firstColumn, Complex.mul_re] using congrArg Complex.re h
  have h1 : g 1 0 = 0 := by simpa [firstColumn, Complex.mul_im] using congrArg Complex.im h
  exact g.det_ne_zero (by simp [Matrix.det_fin_two, h0, h1])

def normalizedColumn (g : GL (Fin 2) ℝ) : Circle :=
  ⟨firstColumn g / (‖firstColumn g‖ : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (firstColumn_nonzero g))]⟩

theorem firstColumn_continuous : Continuous firstColumn := by
  unfold firstColumn
  fun_prop

theorem normalizedColumn_continuous : Continuous normalizedColumn := by
  refine (firstColumn_continuous.div
    (Complex.continuous_ofReal.comp firstColumn_continuous.norm)
    (fun g => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (firstColumn_nonzero g)))).subtype_mk
      (fun g => (normalizedColumn g).property)

theorem normalized_rotation (x : ℝ) :
    normalizedColumn (matrixLoop rotation (x : Loop)) = Circle.exp x := by
  have hcol : firstColumn (matrixLoop rotation (x : Loop)) = (Circle.exp x : ℂ) := by
    simp [firstColumn, matrixLoop, GeneralLinearGroup.map_apply, rotation, rotationMatrix,
      atLoop_ofReal, cosine, sine, Circle.coe_exp, Complex.exp_mul_I]
  apply Subtype.ext
  change firstColumn (matrixLoop rotation (x : Loop)) /
    (‖firstColumn (matrixLoop rotation (x : Loop))‖ : ℂ) = (Circle.exp x : ℂ)
  rw [hcol, Circle.norm_coe, Complex.ofReal_one, div_one]

theorem rotation_not_trivial : rotation ∉ trivialLoops := by
  rintro ⟨c, H, h0, h1⟩
  let F : C(I × Loop, Circle) := ⟨fun p => normalizedColumn (H p),
    normalizedColumn_continuous.comp H.continuous⟩
  let start : C(Loop, ℝ) := ContinuousMap.const _ (Complex.arg (normalizedColumn c))
  have hf0 (p : Loop) : F (0, p) = Circle.exp (start p) := by
    change normalizedColumn (H (0,p)) = Circle.exp (Complex.arg (normalizedColumn c))
    rw [h0, Circle.exp_arg]
  let L := Circle.isCoveringMap_exp.liftHomotopy F start hf0
  let angle (x : ℝ) : ℝ := L (1, (x : Loop)) - x
  have hangle : Continuous angle :=
    (L.continuous.comp (continuous_const.prodMk (AddCircle.continuous_mk' period))).sub
      continuous_id
  have hzero (x : ℝ) : Circle.exp (angle x) = 1 := by
    have hl := congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts F start hf0)
      ((1 : I), (x : Loop))
    change Circle.exp (L (1, (x : Loop))) = normalizedColumn (H (1, (x : Loop))) at hl
    rw [h1, normalized_rotation] at hl
    simp [angle, hl]
  have he := Circle.isCoveringMap_exp.const_of_comp hangle
    (fun x y => (hzero x).trans (hzero y).symm) period 0
  change L (1, (period : Loop)) - period = L (1, ((0 : ℝ) : Loop)) - 0 at he
  rw [AddCircle.coe_period, AddCircle.coe_zero] at he
  exact (show 0 < period by positivity).ne' (by linarith)

end

end RingUnitsRotation

theorem OMA.solution : type_of% @OMA.S_mo_145701.main := by
  open RingUnitsRotation in
  intro hyp
  have h := hyp R unit_generated 2
  have hs : Subgroup.closure (OMA.S_mo_145701.generators R 2) ≤ trivialLoops := by
    rw [Subgroup.closure_le]
    intro g hg
    rcases hg with ⟨z, rfl⟩ | hd
    · exact integer_trivial z
    · exact diagonal_trivial g hd
  rw [h] at hs
  exact rotation_not_trivial (hs (by trivial))
