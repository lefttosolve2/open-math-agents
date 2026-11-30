import OMAStatements.S_mo_269868

/- Ali Taghavi, MathOverflow 269868. Lean statement contributed by parker-spec.
Counterexample using Fourier inversion of compactly supported directional derivatives. -/
open SchwartzMap LineDeriv Filter Set
open scoped ENat FourierTransform Topology
namespace OMA.S_mo_269868
noncomputable section
private abbrev e (i : Fin 2) : Plane := EuclideanSpace.single i 1
private abbrev A : Set SPlane := {f | f 0 = 0 ∧ f (e 1) = 0}
private lemma alg : IsM1Subalgebra A := by
  refine ⟨by simp [A], ?_, ?_, ?_⟩
  · rintro f ⟨hf,hf'⟩ g ⟨hg,hg'⟩; simp [A,hf,hf',hg,hg']
  · rintro c f ⟨hf,hf'⟩; simp [A,hf,hf']
  · rintro f ⟨hf,hf'⟩ g hg; simp [A,m1,hf,hf']
private lemma bad : ¬ SeparatesCompacts A := by
  intro h
  let K : Fin 2 → Set Plane := ![{0}, {e 1}]
  have hn : (0 : Plane) ≠ e 1 := by
    intro hh
    have := congrArg (fun x : Plane => x 1) hh
    simp [e] at this
  obtain ⟨f, hf, hdis⟩ := h 2 K (by intro i; fin_cases i <;> exact isCompact_singleton) (by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [K])
  have hd := hdis (show (0:Fin 2) ≠ 1 by decide)
  exact Set.disjoint_left.1 hd ⟨0,by simp [K],hf.1⟩ ⟨e 1,by simp [K],hf.2⟩
private lemma deriv_mem (f : SPlane) : ∂_{e 0} f ∈ (𝓕 : SPlane → SPlane) '' A := by
  refine ⟨𝓕⁻ (∂_{e 0} f), ?_, by simp⟩
  rw [SchwartzMap.fourierInv_lineDerivOp_eq]
  have hg : (inner ℝ · (e 0)).HasTemperateGrowth := by fun_prop
  change _ = 0 ∧ _ = 0
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg]
  simp [EuclideanSpace.inner_single_right,e]
private noncomputable def z : Plane →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj 0) + Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj 1)
private lemma z_inj : Function.Injective z := by
  intro x y h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  ext i
  fin_cases i
  · simpa [z,Complex.mul_re] using hr
  · simpa [z,Complex.mul_im] using hi
private lemma polyder (x : Plane) : lineDeriv ℝ (fun y => z y ^ 2 / 2) x (e 0) = z x := by
  rw [lineDeriv]
  have hlin : HasDerivAt (fun t : ℝ => z (x + t • e 0)) 1 0 := by
    simp only [map_add,map_smul]
    have he : z (e 0) = 1 := by simp [z,e]
    rw [he]
    simpa using (hasDerivAt_id (0:ℝ)).smul_const (1:ℂ) |>.const_add (z x)
  convert ((hlin.pow 2).div_const 2).deriv using 1 <;> simp
private lemma good : SeparatesCompacts ((𝓕 : SPlane → SPlane) '' A) := by
  intro n K hK hd
  obtain ⟨r,hr,hU⟩ := (isCompact_iUnion hK).isBounded.subset_ball_lt 0 (0:Plane)
  let b : ContDiffBump (0:Plane) := ⟨r,r+1,hr,by linarith⟩
  let p := fun y : Plane => z y ^ 2 / 2
  let g := fun y : Plane => b y • p y
  have hs : HasCompactSupport g := b.hasCompactSupport.smul_right
  have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) g := by
    exact b.contDiff.smul (show ContDiff ℝ _ p by dsimp [p]; fun_prop)
  let f : SPlane := hs.toSchwartzMap hc
  refine ⟨∂_{e 0} f, deriv_mem f, ?_⟩
  have hh (i) (x) (hx : x ∈ K i) : (∂_{e 0} f) x = z x := by
    have heq : ⇑f =ᶠ[𝓝 x] p := by
      filter_upwards [b.eventuallyEq_one_of_mem_ball (hU (mem_iUnion_of_mem i hx))] with y hy
      change b y • p y = p y
      rw [show b y = 1 from hy,one_smul]
    rw [lineDerivOp_apply, heq.lineDeriv_eq,polyder]
  intro i j hij
  apply Set.disjoint_left.2
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  rw [hh i x hx,hh j y hy] at he
  exact Set.disjoint_left.1 (hd hij) hx (z_inj he ▸ hy)
private theorem refutation : ¬ (type_of% @OMA.S_mo_269868.main) := fun h =>
  bad ((h.1 A alg).2 good)
end
end OMA.S_mo_269868

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269868.main) := OMA.S_mo_269868.refutation
