import OMAStatements.S_mo_269868

open OMA.S_mo_269868 SchwartzMap Set Filter
open scoped FourierTransform Manifold ContDiff

namespace OMA.S_mo_269868

noncomputable def direction : Plane := EuclideanSpace.single (1 : Fin 2) 1
noncomputable def otherPoint : Plane := EuclideanSpace.single (0 : Fin 2) 1

def vanishAlgebra : Set SPlane := {f | ∀ x : Plane, inner ℝ x direction = 0 → f x = 0}

lemma vanishAlgebra_alg : IsM1Subalgebra vanishAlgebra := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simp
  · intro f hf g hg x hx
    simp [hf x hx, hg x hx]
  · intro c f hf x hx
    simp [hf x hx]
  · intro f hf g hg x hx
    simp [m1, hf x hx, hg x hx]

lemma vanishAlgebra_not_separating : ¬SeparatesCompacts vanishAlgebra := by
  intro h
  let p : Fin 2 → Plane := fun i => if i = 0 then 0 else otherPoint
  have hp : otherPoint ≠ 0 := by
    intro he
    have hh := congrArg (fun x : Plane => x (0 : Fin 2)) he
    simp [otherPoint, PiLp.single_apply] at hh
  have hinj : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [p]
  let K : Fin 2 → Set Plane := fun i => {p i}
  obtain ⟨f, hf, hs⟩ := h 2 K (fun _ => isCompact_singleton) (by
    intro i j hij
    simpa [K] using fun he : p i = p j => hij (hinj he))
  have h0 : f (0 : Plane) = 0 := hf 0 (by simp)
  have h1 : f otherPoint = 0 := hf otherPoint (by
    rw [direction, EuclideanSpace.inner_single_right]
    simp [otherPoint])
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  exact Set.disjoint_left.mp (hs h01)
    (show (0 : ℂ) ∈ f '' K 0 from ⟨0, by simp [K, p], h0⟩)
    (show (0 : ℂ) ∈ f '' K 1 from ⟨otherPoint, by simp [K, p], h1⟩)

lemma lineDeriv_mem_image (f : SPlane) :
    LineDeriv.lineDerivOp direction f ∈ (𝓕 : SPlane → SPlane) '' vanishAlgebra := by
  let g : SPlane := LineDeriv.lineDerivOp direction f
  refine ⟨𝓕⁻ g, ?_, FourierInvPair.fourier_fourierInv_eq g⟩
  intro x hx
  change (𝓕⁻ g) x = 0
  rw [show g = LineDeriv.lineDerivOp direction f from rfl, fourierInv_lineDerivOp_eq]
  have ht : Function.HasTemperateGrowth (fun y : Plane => inner ℝ y direction) := by
    exact (((innerSL ℝ).flip direction) : Plane →L[ℝ] ℝ).hasTemperateGrowth
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply ht, hx, zero_smul, smul_zero]

lemma lineDeriv_cutoff (K L : Set Plane) (hK : IsCompact K) (hL : IsClosed L)
    (hd : Disjoint K L) :
    ∃ f : SPlane, (∀ x ∈ K, LineDeriv.lineDerivOp direction f x = 1) ∧
      (∀ x ∈ L, LineDeriv.lineDerivOp direction f x = 0) := by
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.exists_pos_norm_le
  let U : Set Plane := Metric.ball 0 (R + 1)
  have hKU : K ⊆ U := by
    intro x hx
    apply Metric.mem_ball.mpr
    rw [dist_zero_right]
    linarith [hKR x hx]
  have hU : IsOpen U := Metric.isOpen_ball
  obtain ⟨u, huz, huo, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, Plane) (n := ⊤) (hL.union hU.isClosed_compl) hK.isClosed
    (Set.disjoint_union_left.mpr ⟨hd.symm, Set.disjoint_left.mpr fun x hx hy => hx (hKU hy)⟩)
  let l : Plane →L[ℝ] ℂ := Complex.ofRealCLM.comp ((innerSL ℝ).flip direction)
  have hl : l direction = 1 := by
    change (↑(inner ℝ direction direction) : ℂ) = 1
    simp [direction, EuclideanSpace.inner_single_right]
  let P : Plane → ℂ := fun x => (u x : ℂ) * l x
  have hPu : Function.support P ⊆ U := by
    intro x hx
    by_contra hn
    have hz := (eventually_nhdsSet_iff_forall.mp huz x (Or.inr hn)).self_of_nhds
    exact hx (by simp [P, hz])
  have hPc : HasCompactSupport P := by
    apply (isCompact_closedBall (0 : Plane) (R + 1)).of_isClosed_subset isClosed_closure
    exact closure_minimal (hPu.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  have hPs : ContDiff ℝ ∞ P := by
    have hu : ContDiff ℝ ∞ (u : Plane → ℝ) := u.contMDiff.contDiff
    exact (Complex.ofRealCLM.contDiff.comp hu).mul l.contDiff
  let f : SPlane := hPc.toSchwartzMap hPs
  refine ⟨f, ?_, ?_⟩
  · intro x hx
    have he : (f : Plane → ℂ) =ᶠ[nhds x] l := by
      filter_upwards [eventually_nhdsSet_iff_forall.mp huo x hx] with y hy
      change P y = l y
      simp [P, hy]
    rw [lineDerivOp_apply_eq_fderiv, he.fderiv_eq, l.fderiv, hl]
  · intro x hx
    have he : (f : Plane → ℂ) =ᶠ[nhds x] Function.const Plane (0 : ℂ) := by
      filter_upwards [eventually_nhdsSet_iff_forall.mp huz x (Or.inl hx)] with y hy
      change P y = 0
      simp [P, hy]
    simp [lineDerivOp_apply_eq_fderiv, he.fderiv_eq]

lemma image_separating : SeparatesCompacts ((𝓕 : SPlane → SPlane) '' vanishAlgebra) := by
  classical
  intro n K hK hd
  let L (i : Fin n) : Set Plane := ⋃ j : {j : Fin n // j ≠ i}, K j.1
  have hL (i : Fin n) : IsClosed (L i) := isClosed_iUnion_of_finite fun j => (hK j.1).isClosed
  have hKL (i : Fin n) : Disjoint (K i) (L i) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    exact Set.disjoint_left.mp (hd j.property) hj hx
  choose f hf hz using fun i => lineDeriv_cutoff (K i) (L i) (hK i) (hL i) (hKL i)
  let G : SPlane := ∑ i : Fin n, (i.val : ℂ) • f i
  let D : SPlane →L[ℂ] SPlane := LineDeriv.lineDerivOpCLM ℂ SPlane direction
  refine ⟨LineDeriv.lineDerivOp direction G, lineDeriv_mem_image G, ?_⟩
  have ev (i : Fin n) (x : Plane) (hx : x ∈ K i) :
      LineDeriv.lineDerivOp direction G x = (i.val : ℂ) := by
    change (D G) x = _
    simp only [G, map_sum, map_smul, SchwartzMap.sum_apply, smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [show D (f i) x = 1 from hf i x hx, mul_one]
    · intro j hj hji
      have hmem : x ∈ L j := Set.mem_iUnion.mpr ⟨⟨i, Ne.symm hji⟩, hx⟩
      rw [show D (f j) x = 0 from hz j x hmem, mul_zero]
    · simp
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  rw [ev i x hx, ev j y hy] at he
  exact hij (Fin.ext (Nat.cast_inj.mp he.symm))

end OMA.S_mo_269868

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269868.main) := by
  intro h
  exact vanishAlgebra_not_separating ((h.1 vanishAlgebra vanishAlgebra_alg).mpr image_separating)
