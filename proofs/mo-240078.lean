import OMAStatements.S_mo_240078
import Mathlib

open OMA.S_mo_240078 Matrix Set Filter Topology
open scoped Matrix unitInterval

namespace OMA.Mo240078
noncomputable section

private abbrev Disk := Metric.closedBall (0 : ℂ) 1
private abbrev DR := C(Disk, ℝ)

private def bdry (z : Circle) : Disk := ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using (Circle.norm_coe z).le⟩
private lemma cont_bdry : Continuous bdry := continuous_subtype_val.subtype_mk _

private def restr : DR →+* C(Circle, ℝ) where
  toFun f := f.comp ⟨bdry, cont_bdry⟩
  map_zero' := rfl; map_one' := rfl; map_add' _ _ := rfl; map_mul' _ _ := rfl

private abbrev elem (ι R : Type) [Fintype ι] [DecidableEq ι] [CommRing R] : Submonoid (Matrix ι ι R) :=
  Submonoid.closure {A | ∃ (i j : ι) (c : R), i ≠ j ∧ A = transvection i j c}

private lemma tv_mem {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] {i j : ι} (h : i ≠ j) (c : R) :
    transvection i j c ∈ elem ι R := Submonoid.subset_closure ⟨i, j, c, h, rfl⟩

private lemma map_tv {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S] (f : R →+* S) (i j : ι) (c : R) :
    f.mapMatrix (transvection i j c) = transvection i j (f c) := by
  rw [transvection, map_add, map_one, transvection]; congr 1; ext a b
  by_cases ha : i = a <;> by_cases hb : j = b <;> simp [Matrix.single, ha, hb]

private lemma quot_not_ge : ¬ IsGE (DR ⧸ RingHom.ker restr) := by
  let J := RingHom.ker restr; let q := Ideal.Quotient.mk J
  let reP : DR := ⟨fun z => (z : ℂ).re, Complex.continuous_re.comp continuous_subtype_val⟩
  let imP : DR := ⟨fun z => (z : ℂ).im, Complex.continuous_im.comp continuous_subtype_val⟩
  let M : Matrix (Fin 2) (Fin 2) DR := !![reP, -imP; imP, reP]
  have hdet : (q.mapMatrix M).det = 1 := by
    rw [← RingHom.map_det, ← map_one q]; apply Ideal.Quotient.eq.2; change restr (M.det - 1) = 0; ext z
    simp only [map_sub, map_one, ContinuousMap.sub_apply, ContinuousMap.one_apply, ContinuousMap.zero_apply, det_fin_two, M, map_mul, ContinuousMap.mul_apply]
    have hz := Complex.sq_norm (z : ℂ); rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at hz
    change (z : ℂ).re * (z : ℂ).re - -(z : ℂ).im * (z : ℂ).im - 1 = 0; nlinarith
  have lift {B : Matrix (Fin 2) (Fin 2) (DR ⧸ J)} (hB : B ∈ elem (Fin 2) (DR ⧸ J)) :
      ∃ A : Matrix (Fin 2) (Fin 2) DR, A.det = 1 ∧ q.mapMatrix A = B := by
    induction hB using Submonoid.closure_induction with
    | mem _ h => obtain ⟨i, j, c, hij, rfl⟩ := h; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c; exact ⟨_, det_transvection_of_ne _ _ hij _, map_tv q _ _ _⟩
    | one => exact ⟨1, det_one, map_one _⟩
    | mul _ _ _ _ ih1 ih2 => obtain ⟨A, hA, rfl⟩ := ih1; obtain ⟨D, hD, rfl⟩ := ih2; exact ⟨A * D, by simp [det_mul, hA, hD], map_mul _ _ _⟩
  intro h; obtain ⟨A, hA, hAM⟩ := lift (h 2 (by decide) ⟨q.mapMatrix M, hdet⟩)
  have he (i j : Fin 2) (z : Circle) : A i j (bdry z) = M i j (bdry z) :=
    sub_eq_zero.1 (congrArg (fun u : C(Circle, ℝ) => u z) (RingHom.mem_ker.1 (Ideal.Quotient.eq.1 (congrFun (congrFun hAM i) j))))
  let v : C(Disk, ℂ) := ⟨fun x => (A 0 0 x : ℂ) + (A 1 0 x : ℂ) * Complex.I, by fun_prop⟩
  have hv (x : Disk) : v x ≠ 0 := fun hx => by
    have hr := congrArg Complex.re hx; have hi := congrArg Complex.im hx
    simp [v, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] at hr hi
    have hd := congrArg (fun u : DR => u x) hA; simp [det_fin_two, hr, hi] at hd
  have hnorm (x : Disk) : (‖v x‖ : ℂ)⁻¹ * v x ∈ Submonoid.unitSphere ℂ := by
    change (‖v x‖ : ℂ)⁻¹ * v x ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv x))]
  let f : C(Disk, Circle) := ⟨fun x => ⟨_, hnorm x⟩,
    ((Complex.continuous_ofReal.comp v.continuous.norm).inv₀ fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hv x))).mul v.continuous |>.subtype_mk hnorm⟩
  have hf z : f (bdry z) = z := by
    have hvz : v (bdry z) = z := by change (A 0 0 (bdry z) : ℂ) + (A 1 0 (bdry z) : ℂ) * Complex.I = _; rw [he, he]; exact Complex.re_add_im (z : ℂ)
    apply Subtype.ext; change (‖v (bdry z)‖ : ℂ)⁻¹ * v (bdry z) = z; rw [hvz, Circle.norm_coe]; simp
  let : ContractibleSpace Disk := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let : LocallyPathConnectedSpace Disk := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  obtain ⟨g, ⟨hg0, hg⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f (bdry 1) 0 (by simp [hf])
  have heq : (fun t : ℝ => g (bdry (Circle.exp t))) = id :=
    Circle.isCoveringMap_exp.eq_of_comp_eq (g.continuous.comp (cont_bdry.comp Circle.exp.continuous)) continuous_id
      (funext fun t => (congrFun hg _).trans (hf _)) 0 (by simpa using hg0)
  have h2 := congrFun heq (2 * Real.pi); simp [hg0] at h2

section Elem
variable {ι κ R : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [CommRing R]

private lemma elem_det {A : Matrix ι ι R} (h : A ∈ elem ι R) : A.det = 1 := by
  induction h using Submonoid.closure_induction with
  | mem _ h => obtain ⟨_, _, _, hij, rfl⟩ := h; exact det_transvection_of_ne _ _ hij _
  | one => exact det_one
  | mul _ _ _ _ ih1 ih2 => simp [det_mul, ih1, ih2]

private lemma elem_reindex (e : ι ≃ κ) {A : Matrix ι ι R} (h : A ∈ elem ι R) : reindexAlgEquiv R R e A ∈ elem κ R := by
  induction h using Submonoid.closure_induction with
  | mem _ h => obtain ⟨i, j, c, hij, rfl⟩ := h; rw [← TransvectionStruct.toMatrix_mk i j hij c, ← TransvectionStruct.toMatrix_reindexEquiv]; exact tv_mem (fun h => hij (e.injective h)) c
  | one => simpa only [map_one] using (elem κ R).one_mem
  | mul _ _ _ _ ih1 ih2 => rw [map_mul]; exact (elem κ R).mul_mem ih1 ih2

private lemma elem_block {A : Matrix ι ι R} (h : A ∈ elem ι R) : fromBlocks A (0 : Matrix ι κ R) 0 1 ∈ elem (ι ⊕ κ) R := by
  induction h using Submonoid.closure_induction with
  | mem _ h => obtain ⟨i, j, c, hij, rfl⟩ := h; rw [← TransvectionStruct.toMatrix_mk i j hij c, ← TransvectionStruct.toMatrix_sumInl]; exact tv_mem (fun h => hij (Sum.inl.inj h)) c
  | one => rw [fromBlocks_one]; exact (elem _ _).one_mem
  | mul _ _ _ _ ih1 ih2 => simpa [fromBlocks_multiply] using (elem _ _).mul_mem ih1 ih2

private lemma elem_tr {A : Matrix ι ι R} (h : A ∈ elem ι R) : Aᵀ ∈ elem ι R := by
  induction h using Submonoid.closure_induction with
  | mem _ h => obtain ⟨_, _, c, hij, rfl⟩ := h; simpa [transvection, transpose_single] using tv_mem hij.symm c
  | one => simp
  | mul _ _ _ _ ih1 ih2 => rw [transpose_mul]; exact (elem _ _).mul_mem ih2 ih1

private lemma elem_up (B : Matrix ι κ R) : fromBlocks 1 B 0 1 ∈ elem (ι ⊕ κ) R := by
  let U X : Matrix (ι ⊕ κ) (ι ⊕ κ) R := fromBlocks 1 X 0 1
  have hadd X Y : U (X + Y) = U X * U Y := by simp [U, fromBlocks_multiply, add_comm]
  have hs i j c : U (Matrix.single i j c) ∈ elem (ι ⊕ κ) R := by
    rw [show U (Matrix.single i j c) = transvection (Sum.inl i) (Sum.inr j) c by
      ext (a | a) (b | b) <;> simp [U, transvection, Matrix.single, one_apply]]
    exact tv_mem (by simp) c
  change U B ∈ elem (ι ⊕ κ) R; rw [matrix_eq_sum_single B, ← Finset.sum_product']
  generalize (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset κ) = s
  induction s using Finset.induction_on with
  | empty => simp [U, fromBlocks_one]
  | insert _ _ hp ih => rw [Finset.sum_insert hp, hadd]; exact (elem _ _).mul_mem (hs _ _ _) ih

private lemma elem_lo (C : Matrix κ ι R) : fromBlocks 1 0 C 1 ∈ elem (ι ⊕ κ) R := by
  simpa [fromBlocks_transpose] using elem_tr (elem_up Cᵀ)

private lemma elem_diag (d : ι → R) (hd : (diagonal d).det = 1) : diagonal d ∈ elem ι R := by
  classical
  have pair {i j : ι} (h : i ≠ j) (u v : R) (huv : u * v = 1) : diagonal (fun k => if k = i then u else if k = j then v else 1) ∈ elem ι R := by
    have he : diagonal (fun k => if k = i then u else if k = j then v else 1) =
        transvection i j (u - 1) * transvection j i 1 * transvection i j (v - 1) * transvection j i (-u) := by
      have ap (A : Matrix ι ι R) a b k l c : (A * transvection k l c) a b = A a b + if b = l then c * A a k else 0 := by
        by_cases hl : b = l
        · subst b; simp
        · simp [mul_transvection_apply_of_ne _ _ _ _ hl, hl]
      ext a b; simp only [ap]; simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Matrix.diagonal_apply]; grind
    rw [he]; exact (elem _ _).mul_mem ((elem _ _).mul_mem ((elem _ _).mul_mem (tv_mem h _) (tv_mem h.symm _)) (tv_mem h _)) (tv_mem h.symm _)
  by_cases hι : Nonempty ι
  · obtain ⟨j⟩ := hι; rw [det_diagonal] at hd
    let v i := ∏ k ∈ Finset.univ.erase i, d k
    have hv i : d i * v i = 1 := by change d i * ∏ k ∈ Finset.univ.erase i, d k = 1; rwa [Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
    let g i k := if k = i then d i else if k = j then v i else 1; let s := Finset.univ.erase j
    have hj : ∏ i ∈ s, v i = d j := by
      have hp : (∏ i ∈ s, d i) * ∏ i ∈ s, v i = 1 := by rw [← Finset.prod_mul_distrib]; simp [hv]
      calc ∏ i ∈ s, v i = (d j * v j) * ∏ i ∈ s, v i := by rw [hv, one_mul]
        _ = d j := by rw [mul_assoc, show v j = ∏ i ∈ s, d i from rfl, hp, mul_one]
    have he : ∏ i ∈ s, g i = d := funext fun k => by
      rw [Finset.prod_apply]
      by_cases hk : k = j
      · subst k; rw [← hj]; exact Finset.prod_congr rfl fun i hi => by simp [g, (Finset.ne_of_mem_erase hi).symm]
      · rw [Finset.prod_eq_single k (fun i _ hi => by simp [g, hi.symm, hk]) (by simp [s, hk])]; simp [g]
    rw [← he]; change (∏ i ∈ s, g i) ∈ (elem ι R).comap (diagonalRingHom ι R).toMonoidHom
    exact Submonoid.prod_mem _ fun i hi => pair (Finset.ne_of_mem_erase hi) _ _ (hv i)
  · have : IsEmpty ι := not_nonempty_iff.1 hι; convert (elem ι R).one_mem; ext i; exact isEmptyElim i

end Elem

section LDU
variable {ι κ R : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [NormedCommRing R]

private def HasLDU (M : Matrix ι ι R) : Prop :=
  ∃ (L : Matrix ι ι R) (d : ι → R) (U : Matrix ι ι R), L ∈ elem ι R ∧ U ∈ elem ι R ∧ M = L * diagonal d * U

private lemma HasLDU.reindex (e : ι ≃ κ) {M : Matrix ι ι R} (h : HasLDU M) : HasLDU (reindexAlgEquiv R R e M) := by
  obtain ⟨L, d, U, hL, hU, rfl⟩ := h
  exact ⟨_, d ∘ e.symm, _, elem_reindex e hL, elem_reindex e hU, by rw [map_mul, map_mul]; congr 2; exact submatrix_diagonal_equiv d e.symm⟩

variable [HasSummableGeomSeries R]

private lemma ev_ldu_sum (ih : ∀ᶠ M : Matrix ι ι R in 𝓝 1, HasLDU M) : ∀ᶠ M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R in 𝓝 1, HasLDU M := by
  let Mat := Matrix (ι ⊕ Unit) (ι ⊕ Unit) R
  let piv (M : Mat) := M (.inr ()) (.inr ())
  let Dinv (M : Mat) : Matrix Unit Unit R := diagonal fun _ => Ring.inverse (piv M)
  let sch (M : Mat) := M.toBlocks₁₁ - M.toBlocks₁₂ * Dinv M * M.toBlocks₂₁
  have hp : Continuous piv := continuous_id.matrix_elem _ _
  have hp1 : piv 1 = 1 := one_apply_eq _
  have hInv : ContinuousAt (fun M => Ring.inverse (piv M)) (1 : Mat) :=
    (by simpa only [hp1, Units.val_one] using NormedRing.inverse_continuousAt (1 : Rˣ) : ContinuousAt Ring.inverse (piv 1)).comp hp.continuousAt
  have hS : Tendsto sch (𝓝 1) (𝓝 1) := by
    have hexp (M : Mat) i j : sch M i j = M (.inl i) (.inl j) - M (.inl i) (.inr ()) * Ring.inverse (piv M) * M (.inr ()) (.inl j) := by
      simp [sch, Dinv, mul_apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁]
    have hc : ContinuousAt sch (1 : Mat) := continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => by
      simp only [hexp]
      have h (a b : ι ⊕ Unit) : ContinuousAt (fun M : Mat => M a b) 1 := (continuous_id.matrix_elem a b).continuousAt
      exact (h _ _).sub (((h _ _).mul hInv).mul (h _ _))
    have he : sch 1 = 1 := by
      ext i j; rw [hexp, show (1 : Mat) (.inl i) (.inr ()) = 0 from one_apply_ne (by simp), zero_mul, zero_mul, sub_zero]
      simp only [one_apply (n := ι ⊕ Unit), one_apply (n := ι), Sum.inl.injEq]
    simpa only [ContinuousAt, he] using hc
  have hu : ∀ᶠ M : Mat in 𝓝 (1 : Mat), IsUnit (piv M) := (hp.continuousAt (x := 1)) (by simpa only [hp1, Units.val_one] using Units.nhds (1 : Rˣ))
  filter_upwards [hu, hS.eventually ih] with M hM hSM
  obtain ⟨L, d, U, hL, hU, hEq⟩ := hSM
  have hdiag : M.toBlocks₂₂ = diagonal (fun _ : Unit => piv M) := by ext ⟨⟩ ⟨⟩; simp [toBlocks₂₂, piv]
  let invD : Invertible M.toBlocks₂₂ := invertibleOfLeftInverse _ (Dinv M) (by rw [hdiag]; simp [Dinv, diagonal_mul_diagonal, Ring.inverse_mul_cancel _ hM])
  let T : Mat := fromBlocks 1 (M.toBlocks₁₂ * Dinv M) 0 1; let V : Mat := fromBlocks 1 0 (Dinv M * M.toBlocks₂₁) 1
  have hTV : M = T * fromBlocks (sch M) 0 0 M.toBlocks₂₂ * V :=
    (fromBlocks_toBlocks M).symm.trans (letI := invD; fromBlocks_eq_of_invertible₂₂ M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂)
  refine ⟨T * fromBlocks L 0 0 1, Sum.elim d (fun _ => piv M), fromBlocks U 0 0 1 * V,
    (elem _ _).mul_mem (elem_up _) (elem_block hL), (elem _ _).mul_mem (elem_block hU) (elem_lo _), ?_⟩
  calc M = T * fromBlocks (sch M) 0 0 M.toBlocks₂₂ * V := hTV
    _ = T * (fromBlocks L 0 0 1 * fromBlocks (diagonal d) 0 0 M.toBlocks₂₂ * fromBlocks U 0 0 1) * V := by
      rw [hEq, show fromBlocks (L * diagonal d * U) 0 0 M.toBlocks₂₂ = fromBlocks L 0 0 1 * fromBlocks (diagonal d) 0 0 M.toBlocks₂₂ * fromBlocks U 0 0 1 by simp [fromBlocks_multiply]]
    _ = _ := by rw [hdiag, fromBlocks_diagonal]; simp only [_root_.mul_assoc]

private lemma ev_ldu (n : ℕ) : ∀ᶠ M : Matrix (Fin n) (Fin n) R in 𝓝 1, HasLDU M := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => ⟨1, fun _ => 1, 1, (elem _ _).one_mem, (elem _ _).one_mem, Subsingleton.elim _ _⟩
  | succ n ih =>
    let e : Fin (n + 1) ≃ Fin n ⊕ Unit := Fintype.equivOfCardEq (by simp)
    let f := reindexAlgEquiv R R e
    have hf : Continuous (f : Matrix (Fin (n + 1)) (Fin (n + 1)) R → Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) :=
      continuous_matrix fun i j => continuous_id.matrix_elem (e.symm i) (e.symm j)
    filter_upwards [(hf.tendsto' _ _ (map_one f)).eventually (ev_ldu_sum ih)] with M hM
    simpa [f] using hM.reindex e.symm

end LDU

private lemma disk_ge : IsGE DR := by
  intro n _ A
  have elem_inv {B : Matrix (Fin n) (Fin n) DR} (hB : B ∈ elem (Fin n) DR) :
      ((⟨B, elem_det hB⟩⁻¹ : Matrix.SpecialLinearGroup (Fin n) DR) : Matrix (Fin n) (Fin n) DR) ∈ elem (Fin n) DR := by
    induction hB using Submonoid.closure_induction with
    | mem _ h => obtain ⟨i, j, c, hij, rfl⟩ := h; change ((Matrix.SpecialLinearGroup.transvection hij c)⁻¹).1 ∈ _; rw [Matrix.SpecialLinearGroup.transvection_inv]; exact tv_mem hij _
    | one => change (1⁻¹ : Matrix.SpecialLinearGroup (Fin n) DR).1 ∈ _; rw [inv_one]; exact (elem _ _).one_mem
    | mul X Y hX hY ihX ihY =>
      let SX : Matrix.SpecialLinearGroup (Fin n) DR := ⟨X, elem_det hX⟩; let SY : Matrix.SpecialLinearGroup (Fin n) DR := ⟨Y, elem_det hY⟩
      change (SX * SY)⁻¹.1 ∈ _; rw [_root_.mul_inv_rev]; exact (elem _ _).mul_mem ihY ihX
  let E : Subgroup (Matrix.SpecialLinearGroup (Fin n) DR) :=
    { carrier := {B | (B : Matrix (Fin n) (Fin n) DR) ∈ elem (Fin n) DR}, one_mem' := (elem _ _).one_mem,
      mul_mem' := (elem _ _).mul_mem, inv_mem' := fun {B} hB => elem_inv hB }
  have hopen : IsOpen (E : Set (Matrix.SpecialLinearGroup (Fin n) DR)) := E.isOpen_of_mem_nhds (g := 1) <| by
    filter_upwards [continuous_subtype_val.continuousAt.eventually (ev_ldu (R := DR) n)] with B hB
    obtain ⟨L, d, U, hL, hU, hEq⟩ := hB
    have hd : (Matrix.diagonal d).det = 1 := by have h := B.2; rw [hEq, det_mul, det_mul, elem_det hL, elem_det hU, one_mul, mul_one] at h; exact h
    change B.1 ∈ elem _ _; rw [hEq]; exact (elem _ _).mul_mem ((elem _ _).mul_mem hL (elem_diag d hd)) hU
  let rad (t : I) (x : Disk) : Disk := ⟨(t : ℝ) • (x : ℂ), by
    have hx : ‖(x : ℂ)‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using x.2
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg t.2.1]; exact mul_le_one₀ t.2.2 (norm_nonneg _) hx⟩
  have hcr : Continuous (Function.uncurry rad) := ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  let pb (t : I) : DR →+* DR :=
    { toFun := fun f => f.comp ⟨rad t, hcr.comp (continuous_const.prodMk continuous_id)⟩
      map_zero' := rfl, map_one' := rfl, map_add' := fun _ _ => rfl, map_mul' := fun _ _ => rfl }
  let P (t : I) := Matrix.SpecialLinearGroup.map (pb t) A
  have hP : Continuous P := by
    refine (continuous_matrix fun i j => ?_).subtype_mk _
    exact ContinuousMap.continuous_of_continuous_uncurry _ ((A.1 i j).continuous.comp hcr)
  let org : Disk := ⟨0, by simp⟩
  let A0 := Matrix.SpecialLinearGroup.map (ContinuousMap.evalAlgHom ℝ ℝ org).toRingHom A
  have hA0 : (A0 : Matrix (Fin n) (Fin n) ℝ) ∈ elem (Fin n) ℝ := by
    apply diagonal_transvection_induction (fun B => B ∈ elem (Fin n) ℝ)
    · exact fun d hd => elem_diag d (hd.trans A0.2)
    · exact fun T => tv_mem T.hij T.c
    · exact fun _ _ => (elem _ _).mul_mem
  have emap {B : Matrix (Fin n) (Fin n) ℝ} (hB : B ∈ elem (Fin n) ℝ) : (ContinuousMap.C : ℝ →+* DR).mapMatrix B ∈ elem (Fin n) DR := by
    induction hB using Submonoid.closure_induction with
    | mem _ h => obtain ⟨_, _, _, hij, rfl⟩ := h; rw [map_tv]; exact tv_mem hij _
    | one => rw [map_one]; exact (elem _ _).one_mem
    | mul _ _ _ _ ih1 ih2 => rw [map_mul]; exact (elem _ _).mul_mem ih1 ih2
  have h0 : P 0 ∈ E := by
    change (P 0).1 ∈ elem _ _
    rw [show (P 0).1 = (ContinuousMap.C : ℝ →+* DR).mapMatrix A0.1 by
      ext i j x; change (A.1 i j) (rad 0 x) = (A.1 i j) org; congr 1; exact Subtype.ext (zero_smul ℝ (x : ℂ))]
    exact emap hA0
  have h1 : P 1 = A := Subtype.ext <| by ext i j x; change (A.1 i j) (rad 1 x) = (A.1 i j) x; congr 1; exact Subtype.ext (one_smul ℝ (x : ℂ))
  have hall := (show IsClopen (P ⁻¹' (E : Set _)) from ⟨(E.isClosed_of_isOpen hopen).preimage hP, hopen.preimage hP⟩).eq_univ ⟨0, h0⟩
  exact h1 ▸ (show (1 : I) ∈ P ⁻¹' (E : Set _) by rw [hall]; trivial)

end
end OMA.Mo240078

theorem OMA.solution : type_of% @OMA.S_mo_240078.main :=
  ⟨_, inferInstance, _, OMA.Mo240078.disk_ge, OMA.Mo240078.quot_not_ge⟩
