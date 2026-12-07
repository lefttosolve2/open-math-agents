import OMAStatements.S_mo_67112
import Mathlib

open Quaternion Metric

namespace OMA.P_mo_67112

/-- unit quaternions -/
abbrev S3 : Type := sphere (0 : ℍ[ℝ]) 1

/-- i -/
noncomputable def qI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
/-- j -/
noncomputable def qJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
/-- k -/
noncomputable def qK : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- helper lemma -/
lemma qI_re : qI.re = 0 := rfl
/-- helper lemma -/
lemma qI_imI : qI.imI = 1 := rfl
/-- helper lemma -/
lemma qI_imJ : qI.imJ = 0 := rfl
/-- helper lemma -/
lemma qI_imK : qI.imK = 0 := rfl
/-- helper lemma -/
lemma qJ_re : qJ.re = 0 := rfl
/-- helper lemma -/
lemma qJ_imI : qJ.imI = 0 := rfl
/-- helper lemma -/
lemma qJ_imJ : qJ.imJ = 1 := rfl
/-- helper lemma -/
lemma qJ_imK : qJ.imK = 0 := rfl
/-- helper lemma -/
lemma qK_re : qK.re = 0 := rfl
/-- helper lemma -/
lemma qK_imI : qK.imI = 0 := rfl
/-- helper lemma -/
lemma qK_imJ : qK.imJ = 0 := rfl
/-- helper lemma -/
lemma qK_imK : qK.imK = 1 := rfl

/-- the twisting map -/
noncomputable def psiH (z : ℂ) (q : ℍ[ℝ]) : ℍ[ℝ] :=
    (q.re : ℍ[ℝ]) + q.imI • qI
      + (z.re * q.imJ - z.im * q.imK) • qJ
      + (z.re * q.imK + z.im * q.imJ) • qK

/-- helper lemma -/
lemma psiH_re (z : ℂ) (q : ℍ[ℝ]) : (psiH z q).re = q.re := by simp [psiH, qI_re, qI_imI, qI_imJ, qI_imK, qJ_re, qJ_imI, qJ_imJ, qJ_imK, qK_re, qK_imI, qK_imJ, qK_imK]
/-- helper lemma -/
lemma psiH_imI (z : ℂ) (q : ℍ[ℝ]) : (psiH z q).imI = q.imI := by simp [psiH, qI_re, qI_imI, qI_imJ, qI_imK, qJ_re, qJ_imI, qJ_imJ, qJ_imK, qK_re, qK_imI, qK_imJ, qK_imK]
/-- helper lemma -/
lemma psiH_imJ (z : ℂ) (q : ℍ[ℝ]) :
    (psiH z q).imJ = z.re * q.imJ - z.im * q.imK := by simp [psiH, qI_re, qI_imI, qI_imJ, qI_imK, qJ_re, qJ_imI, qJ_imJ, qJ_imK, qK_re, qK_imI, qK_imJ, qK_imK]
/-- helper lemma -/
lemma psiH_imK (z : ℂ) (q : ℍ[ℝ]) :
    (psiH z q).imK = z.re * q.imK + z.im * q.imJ := by simp [psiH, qI_re, qI_imI, qI_imJ, qI_imK, qJ_re, qJ_imI, qJ_imJ, qJ_imK, qK_re, qK_imI, qK_imJ, qK_imK]

/-- helper lemma -/
lemma circ (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply] at this
  linear_combination this

/-- helper lemma -/
lemma psiH_mul (z : Circle) (p q : ℍ[ℝ]) : psiH z (p * q) = psiH z p * psiH z q := by
  have hz := circ z
  ext <;> simp only [psiH_re, psiH_imI, psiH_imJ, psiH_imK, re_mul, imI_mul, imJ_mul, imK_mul] <;>
    first
    | linear_combination (p.imJ * q.imJ + p.imK * q.imK) * hz
    | linear_combination (-(p.imJ * q.imK - p.imK * q.imJ)) * hz
    | ring

/-- helper lemma -/
lemma psiH_normSq (z : Circle) (q : ℍ[ℝ]) : normSq (psiH z q) = normSq q := by
  have hz := circ z
  rw [normSq_def', normSq_def']
  simp only [psiH_re, psiH_imI, psiH_imJ, psiH_imK]
  linear_combination (q.imJ ^ 2 + q.imK ^ 2) * hz

/-- helper lemma -/
lemma psiH_norm (z : Circle) (q : ℍ[ℝ]) : ‖psiH z q‖ = ‖q‖ := by
  have h := psiH_normSq z q
  rw [normSq_eq_norm_mul_self, normSq_eq_norm_mul_self] at h
  exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).mp h

/-- helper lemma -/
lemma psiH_comp (z w : ℂ) (q : ℍ[ℝ]) : psiH z (psiH w q) = psiH (z * w) q := by
  ext <;> simp [psiH_re, psiH_imI, psiH_imJ, psiH_imK] <;> ring

/-- helper lemma -/
lemma psiH_one (q : ℍ[ℝ]) : psiH 1 q = q := by
  ext <;> simp [psiH_re, psiH_imI, psiH_imJ, psiH_imK]

/-- helper lemma -/
lemma circ_cont : Continuous (fun z : Circle => (z : ℂ)) := by
  first
  | exact continuous_subtype_val


/-- helper lemma -/
lemma psiH_cont : Continuous (fun p : Circle × S3 => psiH (p.1 : ℂ) (p.2 : ℍ[ℝ])) := by
  simp only [psiH]
  have h1 : Continuous (fun p : Circle × S3 => (p.1 : ℂ)) :=
    circ_cont.comp continuous_fst
  have h2 : Continuous (fun p : Circle × S3 => (p.2 : ℍ[ℝ])) :=
    continuous_subtype_val.comp continuous_snd
  have hre := Complex.continuous_re.comp h1
  have him := Complex.continuous_im.comp h1
  have a := continuous_re.comp h2
  have b := continuous_imI.comp h2
  have c := continuous_imJ.comp h2
  have d := continuous_imK.comp h2
  exact (((Quaternion.continuous_coe.comp a).add (b.smul continuous_const)).add
    (((hre.mul c).sub (him.mul d)).smul continuous_const)).add
    (((hre.mul d).add (him.mul c)).smul continuous_const)

/-- psi as a map of the sphere -/
noncomputable def psiS (z : Circle) (q : S3) : S3 :=
  ⟨psiH z q, by simp [psiH_norm]⟩

/-- psi as an automorphism -/
noncomputable def psi (z : Circle) : S3 ≃* S3 where
  toFun := psiS z
  invFun := psiS z⁻¹
  left_inv q := by
    apply Subtype.ext
    simp only [psiS, psiH_comp, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, psiH_one]
  right_inv q := by
    apply Subtype.ext
    simp only [psiS, psiH_comp, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, psiH_one]
  map_mul' p q := Subtype.ext (psiH_mul z p q)

/-- the action -/
noncomputable def phi : Circle →* MulAut S3 where
  toFun := psi
  map_one' := by
    refine MulEquiv.ext fun q => Subtype.ext ?_
    simp [psi, psiS, psiH_one]
  map_mul' z w := by
    refine MulEquiv.ext fun q => Subtype.ext ?_
    simp [psi, psiS, psiH_comp]

/-- the twisted group -/
abbrev G2 : Type := S3 ⋊[phi] Circle

noncomputable instance : TopologicalSpace G2 :=
  TopologicalSpace.induced (SemidirectProduct.equivProd) inferInstance

/-- homeomorphism -/
noncomputable def hom : G2 ≃ₜ S3 × Circle :=
  SemidirectProduct.equivProd.toHomeomorphOfIsInducing ⟨rfl⟩

/-- helper lemma -/
lemma phi_cont : Continuous (fun p : Circle × S3 => phi p.1 p.2) :=
  Continuous.subtype_mk psiH_cont _

instance : IsTopologicalGroup G2 where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    have hl : Continuous (fun x : G2 => x.left) :=
      continuous_fst.comp (continuous_induced_dom (f := SemidirectProduct.equivProd))
    have hr : Continuous (fun x : G2 => x.right) :=
      continuous_snd.comp (continuous_induced_dom (f := SemidirectProduct.equivProd))
    show Continuous (fun p : G2 × G2 => ((p.1 * p.2).left, (p.1 * p.2).right))
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right]
    refine Continuous.prodMk ?_ ?_
    · exact (hl.comp continuous_fst).mul
        (phi_cont.comp ((hr.comp continuous_fst).prodMk (hl.comp continuous_snd)))
    · exact (hr.comp continuous_fst).mul (hr.comp continuous_snd)
  continuous_inv := by
    apply continuous_induced_rng.mpr
    have hl : Continuous (fun x : G2 => x.left) :=
      continuous_fst.comp (continuous_induced_dom (f := SemidirectProduct.equivProd))
    have hr : Continuous (fun x : G2 => x.right) :=
      continuous_snd.comp (continuous_induced_dom (f := SemidirectProduct.equivProd))
    show Continuous (fun p : G2 => (p⁻¹.left, p⁻¹.right))
    simp only [SemidirectProduct.inv_left, SemidirectProduct.inv_right]
    exact (phi_cont.comp (hr.inv.prodMk hl.inv)).prodMk hr.inv

instance : ConnectedSpace S3 := by
  have := isConnected_sphere (E := ℍ[ℝ]) (by rw [Quaternion.rank_eq_four]; norm_num) 0
    (r := 1) zero_le_one
  exact isConnected_iff_connectedSpace.mp this

instance : CompactSpace G2 := hom.symm.compactSpace
instance : ConnectedSpace G2 := hom.symm.surjective.connectedSpace hom.symm.continuous
instance : T2Space G2 := hom.isEmbedding.t2Space

example : CompactSpace S3 := inferInstance
example : IsTopologicalGroup S3 := inferInstance
example : ConnectedSpace Circle := inferInstance


/-- helper lemma -/
lemma S3_sq (q : S3) (h : q * q = 1) : (q : ℍ[ℝ]) = 1 ∨ (q : ℍ[ℝ]) = -1 := by
  have h1 : (q : ℍ[ℝ]) * q = 1 := congrArg Subtype.val h
  have h2 : ((q : ℍ[ℝ]) - 1) * ((q : ℍ[ℝ]) + 1) = 0 := by
    rw [sub_mul, mul_add, mul_add, h1]; noncomm_ring
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left; exact sub_eq_zero.mp h3
  · right; exact eq_neg_of_add_eq_zero_left h3

/-- helper lemma -/
lemma C_sq (z : Circle) (h : z * z = 1) : (z : ℂ) = 1 ∨ (z : ℂ) = -1 := by
  have h1 : (z : ℂ) * z = 1 := by rw [← Circle.coe_mul, h, Circle.coe_one]
  have h2 : ((z : ℂ) - 1) * ((z : ℂ) + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left; exact sub_eq_zero.mp h3
  · right; exact eq_neg_of_add_eq_zero_left h3

/-- helper lemma -/
lemma finite_inv : {x : S3 × Circle | x * x = 1}.Finite := by
  have hA : ((Subtype.val : S3 → ℍ[ℝ]) ⁻¹' {1, -1}).Finite :=
    Set.Finite.preimage Subtype.val_injective.injOn (Set.toFinite _)
  have hB : (((↑) : Circle → ℂ) ⁻¹' {1, -1}).Finite :=
    Set.Finite.preimage Circle.coe_injective.injOn (Set.toFinite _)
  refine (hA.prod hB).subset ?_
  intro x hx
  have hx' : x.1 * x.1 = 1 ∧ x.2 * x.2 = 1 := Prod.mk_inj.mp hx
  exact ⟨S3_sq _ hx'.1, C_sq _ hx'.2⟩

/-- the special elements -/
noncomputable def tH (θ : ℝ) : ℍ[ℝ] := Real.cos θ • qJ + Real.sin θ • qK

/-- helper lemma -/
lemma tH_norm (θ : ℝ) : ‖tH θ‖ = 1 := by
  have h : normSq (tH θ) = 1 := by
    rw [normSq_def']
    simp [tH, qI_re, qI_imI, qI_imJ, qI_imK, qJ_re, qJ_imI, qJ_imJ, qJ_imK, qK_re, qK_imI, qK_imJ, qK_imK]
  rw [normSq_eq_norm_mul_self] at h
  have := norm_nonneg (tH θ)
  nlinarith

/-- the special elements of G2 -/
noncomputable def gS (θ : ℝ) : G2 := ⟨⟨tH θ, by simp [tH_norm]⟩, -1⟩

/-- helper lemma -/
lemma gS_sq (θ : ℝ) : gS θ * gS θ = 1 := by
  apply SemidirectProduct.ext
  · apply Subtype.ext
    show tH θ * psiH ((-1 : Circle) : ℂ) (tH θ) = 1
    ext <;> simp [tH, qI_re, qI_imI, qI_imJ, qI_imK, qJ_re, qJ_imI, qJ_imJ, qJ_imK, qK_re, qK_imI, qK_imJ, qK_imK, psiH_re, psiH_imI, psiH_imJ, psiH_imK, re_mul, imI_mul, imJ_mul, imK_mul] <;>
      first
      | linear_combination Real.cos_sq_add_sin_sq θ
      | linear_combination -(Real.cos_sq_add_sin_sq θ)
      | ring
  · show (-1 : Circle) * (-1) = 1
    rw [neg_mul_neg, one_mul]

/-- helper lemma -/
lemma infinite_inv : {x : G2 | x * x = 1}.Infinite := by
  have hI : (Set.Icc (0 : ℝ) Real.pi).Infinite := Set.Icc_infinite Real.pi_pos
  have hinj : Set.InjOn gS (Set.Icc 0 Real.pi) := by
    intro a ha b hb hab
    apply Real.injOn_cos ha hb
    have := congrArg (fun x : G2 => ((x.left : ℍ[ℝ])).imJ) hab
    simpa [gS, tH, qI_re, qI_imI, qI_imJ, qI_imK, qJ_re, qJ_imI, qJ_imJ, qJ_imK, qK_re, qK_imI, qK_imJ, qK_imK] using this
  refine (hI.image hinj).mono ?_
  rintro _ ⟨θ, -, rfl⟩
  exact gS_sq θ

/-- helper lemma -/
theorem disproof' : ¬ (∀ (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [ConnectedSpace G] [T2Space G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [ConnectedSpace H] [T2Space H],
    Nonempty (G ≃ₜ H) → Nonempty (G ≃* H)) := by
  intro h
  obtain ⟨f⟩ := h G2 (S3 × Circle) ⟨hom⟩
  apply infinite_inv
  refine Set.Finite.of_finite_image (finite_inv.subset ?_) f.injective.injOn
  rintro _ ⟨x, hx, rfl⟩
  show f x * f x = 1
  rw [← map_mul, show x * x = 1 from hx, map_one]

end OMA.P_mo_67112

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_67112.main) := OMA.P_mo_67112.disproof'
