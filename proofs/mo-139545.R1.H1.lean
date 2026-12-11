import OMAReductions.R_mo_139545_R1

namespace OMA.P_mo_139545_R1_H1

open OMA.S_mo_139545 OMA.R_mo_139545_R1

private abbrev FG2 : Type := FreeGroup (Fin 2)

private lemma unitary_norm_le_one {B : Type} [CStarAlgebra B] (u : unitary B) :
    ‖(u : B)‖ ≤ 1 := by
  have h1 : ‖(u : B)‖ * ‖(u : B)‖ ≤ ‖star (u : B) * (u : B)‖ := CStarRing.norm_mul_self_le _
  have h2 : star (u : B) * (u : B) = 1 := u.prop.1
  rw [h2] at h1
  have h3 : ‖(1 : B)‖ ≤ 1 := by
    have h1s : ‖(1 : B)‖ * ‖(1 : B)‖ ≤ ‖star (1 : B) * (1 : B)‖ := CStarRing.norm_mul_self_le 1
    simp only [star_one, mul_one] at h1s
    nlinarith [norm_nonneg (1 : B)]
  nlinarith [norm_nonneg (u : B)]

private def GroupAlg : Type := MonoidAlgebra ℂ FG2

private noncomputable instance : Ring GroupAlg :=
  inferInstanceAs (Ring (MonoidAlgebra ℂ FG2))

private noncomputable instance : Algebra ℂ GroupAlg :=
  inferInstanceAs (Algebra ℂ (MonoidAlgebra ℂ FG2))

private noncomputable def gaSingle (g : FG2) (c : ℂ) : GroupAlg :=
  MonoidAlgebra.single g c

private noncomputable def gaCoeff (x : GroupAlg) : FG2 →₀ ℂ :=
  MonoidAlgebra.coeff (x : MonoidAlgebra ℂ FG2)

private noncomputable def gaStar (x : GroupAlg) : GroupAlg :=
  (gaCoeff x).sum (fun g c => gaSingle g⁻¹ (star c))

private lemma gaStar_single (g : FG2) (c : ℂ) :
    gaStar (gaSingle g c) = gaSingle g⁻¹ (star c) := by
  unfold gaStar gaCoeff gaSingle
  rw [MonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by rw [star_zero]; exact MonoidAlgebra.single_zero (R := ℂ) g⁻¹)

private lemma gaStar_add (x y : GroupAlg) : gaStar (x + y) = gaStar x + gaStar y := by
  have hcoeff : gaCoeff (x + y) = gaCoeff x + gaCoeff y :=
    MonoidAlgebra.coeff_add (x : MonoidAlgebra ℂ FG2) (y : MonoidAlgebra ℂ FG2)
  unfold gaStar
  rw [hcoeff]
  exact Finsupp.sum_add_index' (fun g => by rw [star_zero]; exact MonoidAlgebra.single_zero (R := ℂ) g⁻¹)
    (fun g c₁ c₂ => by rw [star_add]; exact MonoidAlgebra.single_add g⁻¹ (star c₁) (star c₂))

private lemma gaStar_zero : gaStar 0 = 0 := by
  unfold gaStar gaCoeff
  change (MonoidAlgebra.coeff (0 : MonoidAlgebra ℂ FG2)).sum _ = 0
  rw [MonoidAlgebra.coeff_zero]
  exact Finsupp.sum_zero_index

private lemma ga_induction {P : GroupAlg → Prop}
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsingle : ∀ g c, P (gaSingle g c)) (x : GroupAlg) : P x :=
  MonoidAlgebra.induction_linear (motive := P) (x : MonoidAlgebra ℂ FG2) h0 hadd hsingle

private lemma ga_smul_single (c : ℂ) (g : FG2) (d : ℂ) :
    c • gaSingle g d = gaSingle g (c * d) := by
  change c • MonoidAlgebra.single g d = MonoidAlgebra.single g (c * d)
  rw [MonoidAlgebra.smul_single, smul_eq_mul]

private lemma gaStar_smul (c : ℂ) (x : GroupAlg) : gaStar (c • x) = star c • gaStar x := by
  refine ga_induction (P := fun x => gaStar (c • x) = star c • gaStar x)
    (by rw [smul_zero, gaStar_zero, smul_zero])
    (fun a b ha hb => ?_) (fun g d => ?_) x
  · rw [smul_add, gaStar_add, ha, hb, gaStar_add, smul_add]
  · rw [ga_smul_single, gaStar_single, gaStar_single, ga_smul_single, star_mul']

private lemma gaSingle_mul (g h : FG2) (c d : ℂ) :
    gaSingle g c * gaSingle h d = gaSingle (g * h) (c * d) :=
  MonoidAlgebra.single_mul_single g h c d

private lemma gaStar_mul (x y : GroupAlg) : gaStar (x * y) = gaStar y * gaStar x := by
  refine ga_induction (P := fun x => gaStar (x * y) = gaStar y * gaStar x)
    (by rw [zero_mul, gaStar_zero, mul_zero])
    (fun a b ha hb => ?_) (fun g c => ?_) x
  · rw [add_mul, gaStar_add, ha, hb, gaStar_add, mul_add]
  · refine ga_induction (P := fun y => gaStar (gaSingle g c * y) = gaStar y * gaStar (gaSingle g c))
      (by rw [mul_zero, gaStar_zero, zero_mul])
      (fun a b ha hb => ?_) (fun h d => ?_) y
    · rw [mul_add, gaStar_add, ha, hb, gaStar_add, add_mul]
    · rw [gaSingle_mul, gaStar_single, gaStar_single, gaStar_single, gaSingle_mul,
        mul_inv_rev, star_mul]

private lemma gaStar_involutive : Function.Involutive gaStar := by
  intro x
  refine ga_induction (P := fun x => gaStar (gaStar x) = x)
    (by rw [gaStar_zero, gaStar_zero])
    (fun a b ha hb => ?_) (fun g c => ?_) x
  · rw [gaStar_add, gaStar_add, ha, hb]
  · rw [gaStar_single, gaStar_single, inv_inv, star_star]

private noncomputable instance : StarRing GroupAlg where
  star := gaStar
  star_involutive := gaStar_involutive
  star_mul := gaStar_mul
  star_add := gaStar_add

private noncomputable instance : StarModule ℂ GroupAlg where
  star_smul := gaStar_smul

private noncomputable def repHom (B : Type) [CStarAlgebra B] (v : FG2 →* unitary B) :
    GroupAlg →ₐ[ℂ] B :=
  MonoidAlgebra.lift ℂ B FG2 ((unitary B).subtype.comp v)

private lemma repHom_single (B : Type) [CStarAlgebra B] (v : FG2 →* unitary B)
    (g : FG2) (c : ℂ) : repHom B v (gaSingle g c) = c • (v g : B) := by
  change MonoidAlgebra.lift ℂ B FG2 ((unitary B).subtype.comp v) (MonoidAlgebra.single g c) = _
  rw [MonoidAlgebra.lift_single]
  rfl

private lemma repHom_star (B : Type) [CStarAlgebra B] (v : FG2 →* unitary B) (x : GroupAlg) :
    repHom B v (star x) = star (repHom B v x) := by
  refine ga_induction (P := fun x => repHom B v (star x) = star (repHom B v x))
    (by simp) (fun a b ha hb => ?_) (fun g c => ?_) x
  · rw [star_add, map_add, map_add, star_add, ha, hb]
  · change repHom B v (gaStar (gaSingle g c)) = star (repHom B v (gaSingle g c))
    rw [gaStar_single, repHom_single, repHom_single, star_smul]
    congr 1
    change (v g⁻¹ : B) = star (v g : B)
    rw [map_inv, ← Unitary.star_eq_inv]
    rfl

private lemma repHom_norm_le_l1 (B : Type) [CStarAlgebra B] (v : FG2 →* unitary B)
    (x : GroupAlg) : ‖repHom B v x‖ ≤ ∑ g ∈ (gaCoeff x).support, ‖gaCoeff x g‖ := by
  have hx : x = ∑ g ∈ (gaCoeff x).support, gaSingle g (gaCoeff x g) :=
    (MonoidAlgebra.sum_coeff_single (x : MonoidAlgebra ℂ FG2)).symm
  conv_lhs => rw [hx]
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun g _ => ?_
  rw [repHom_single]
  calc ‖gaCoeff x g • (v g : B)‖
      ≤ ‖gaCoeff x g‖ * ‖(v g : B)‖ := norm_smul_le _ _
    _ ≤ ‖gaCoeff x g‖ * 1 :=
        mul_le_mul_of_nonneg_left (unitary_norm_le_one (v g)) (norm_nonneg _)
    _ = ‖gaCoeff x g‖ := mul_one _

private def repNormSet (x : GroupAlg) : Set ℝ :=
  { r : ℝ | ∃ (B : Type) (_ : CStarAlgebra B) (v : FG2 →* unitary B), r = ‖repHom B v x‖ }

private lemma repNormSet_nonempty (x : GroupAlg) : (repNormSet x).Nonempty :=
  ⟨‖repHom ℂ (1 : FG2 →* unitary ℂ) x‖, ℂ, inferInstance, 1, rfl⟩

private lemma repNormSet_bddAbove (x : GroupAlg) : BddAbove (repNormSet x) := by
  refine ⟨∑ g ∈ (gaCoeff x).support, ‖gaCoeff x g‖, ?_⟩
  rintro r ⟨B, _, v, rfl⟩
  exact repHom_norm_le_l1 B v x

private noncomputable def cstarSeminorm (x : GroupAlg) : ℝ :=
  sSup (repNormSet x)

private lemma repHom_norm_le (B : Type) [CStarAlgebra B] (v : FG2 →* unitary B) (x : GroupAlg) :
    ‖repHom B v x‖ ≤ cstarSeminorm x :=
  le_csSup (repNormSet_bddAbove x) ⟨B, inferInstance, v, rfl⟩

private lemma cstarSeminorm_le {x : GroupAlg} {r : ℝ}
    (h : ∀ (B : Type) [CStarAlgebra B] (v : FG2 →* unitary B), ‖repHom B v x‖ ≤ r) :
    cstarSeminorm x ≤ r :=
  csSup_le (repNormSet_nonempty x) (by rintro _ ⟨B, _, v, rfl⟩; exact h B v)

private lemma cstarSeminorm_nonneg (x : GroupAlg) : 0 ≤ cstarSeminorm x :=
  (norm_nonneg _).trans (repHom_norm_le ℂ 1 x)

private lemma cstarSeminorm_zero : cstarSeminorm 0 = 0 :=
  le_antisymm (cstarSeminorm_le fun B _ v => by simp) (cstarSeminorm_nonneg 0)

private lemma cstarSeminorm_add (x y : GroupAlg) :
    cstarSeminorm (x + y) ≤ cstarSeminorm x + cstarSeminorm y :=
  cstarSeminorm_le fun B _ v => by
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (repHom_norm_le B v x) (repHom_norm_le B v y))

private lemma cstarSeminorm_neg (x : GroupAlg) : cstarSeminorm (-x) = cstarSeminorm x := by
  apply le_antisymm
  · refine cstarSeminorm_le fun B _ v => ?_
    rw [map_neg, norm_neg]
    exact repHom_norm_le B v x
  · refine cstarSeminorm_le fun B _ v => ?_
    have h := repHom_norm_le B v (-x)
    rwa [map_neg, norm_neg] at h

private lemma cstarSeminorm_mul (x y : GroupAlg) :
    cstarSeminorm (x * y) ≤ cstarSeminorm x * cstarSeminorm y :=
  cstarSeminorm_le fun B _ v => by
    rw [map_mul]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (repHom_norm_le B v x) (repHom_norm_le B v y)
        (norm_nonneg _) (cstarSeminorm_nonneg x))

private lemma cstarSeminorm_smul (c : ℂ) (x : GroupAlg) :
    cstarSeminorm (c • x) ≤ ‖c‖ * cstarSeminorm x :=
  cstarSeminorm_le fun B _ v => by
    rw [map_smul]
    exact (norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_left (repHom_norm_le B v x) (norm_nonneg c))

private lemma cstarSeminorm_star (x : GroupAlg) : cstarSeminorm (star x) = cstarSeminorm x := by
  apply le_antisymm
  · refine cstarSeminorm_le fun B _ v => ?_
    rw [repHom_star, norm_star]
    exact repHom_norm_le B v x
  · refine cstarSeminorm_le fun B _ v => ?_
    have h := repHom_norm_le B v (star x)
    rwa [repHom_star, norm_star] at h

private lemma cstarSeminorm_mul_self (x : GroupAlg) :
    cstarSeminorm x * cstarSeminorm x ≤ cstarSeminorm (star x * x) := by
  have hle : cstarSeminorm x ≤ Real.sqrt (cstarSeminorm (star x * x)) := by
    refine cstarSeminorm_le fun B _ v => ?_
    have h1 : ‖repHom B v x‖ * ‖repHom B v x‖ ≤ ‖star (repHom B v x) * repHom B v x‖ :=
      CStarRing.norm_mul_self_le _
    rw [← repHom_star, ← map_mul] at h1
    have h2 : ‖repHom B v x‖ ^ 2 ≤ cstarSeminorm (star x * x) := by
      rw [sq]
      exact h1.trans (repHom_norm_le B v (star x * x))
    exact Real.le_sqrt_of_sq_le h2
  have hsq : cstarSeminorm x * cstarSeminorm x ≤
      Real.sqrt (cstarSeminorm (star x * x)) * Real.sqrt (cstarSeminorm (star x * x)) :=
    mul_le_mul hle hle (cstarSeminorm_nonneg x) (Real.sqrt_nonneg _)
  rwa [Real.mul_self_sqrt (cstarSeminorm_nonneg (star x * x))] at hsq

private noncomputable instance : SeminormedRing GroupAlg :=
  { (inferInstance : Ring GroupAlg) with
    norm := cstarSeminorm
    dist := fun x y => cstarSeminorm (x - y)
    dist_self := fun x => by simp [cstarSeminorm_zero]
    dist_comm := fun x y => by
      have : x - y = -(y - x) := by abel
      rw [this, cstarSeminorm_neg]
    dist_triangle := fun x y z => by
      have : x - z = (x - y) + (y - z) := by abel
      rw [this]
      exact cstarSeminorm_add _ _
    dist_eq := fun x y => by
      have : x - y = -(-x + y) := by abel
      rw [this, cstarSeminorm_neg]
    norm_mul_le := cstarSeminorm_mul }

private noncomputable instance : NormedAlgebra ℂ GroupAlg where
  norm_smul_le := cstarSeminorm_smul

private abbrev FullCStar : Type := UniformSpace.Completion GroupAlg

private lemma ga_star_isometry : Isometry (star : GroupAlg → GroupAlg) := by
  intro x y
  rw [edist_dist, edist_dist]
  congr 1
  change cstarSeminorm (star x - star y) = cstarSeminorm (x - y)
  rw [← star_sub, cstarSeminorm_star]

private lemma ga_star_uc : UniformContinuous (star : GroupAlg → GroupAlg) :=
  ga_star_isometry.uniformContinuous

private noncomputable instance : NormedRing FullCStar :=
  { (inferInstance : NormedAddCommGroup FullCStar), (inferInstance : Ring FullCStar) with
    dist_eq := fun x y => by
      rw [dist_eq_norm]
      have : x - y = -(-x + y) := by abel
      rw [this, norm_neg]
    norm_mul_le := fun a b => by
      refine UniformSpace.Completion.induction_on₂ a b
        (isClosed_le (continuous_norm.comp continuous_mul)
          ((continuous_norm.comp continuous_fst).mul (continuous_norm.comp continuous_snd))) ?_
      intro x y
      rw [← UniformSpace.Completion.coe_mul, UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
      exact norm_mul_le x y }

private noncomputable instance : NormedAlgebra ℂ FullCStar :=
  { (inferInstance : Algebra ℂ FullCStar) with
    norm_smul_le := fun c x => norm_smul_le c x }

private noncomputable def fcStar : FullCStar → FullCStar :=
  UniformSpace.Completion.map (star : GroupAlg → GroupAlg)

private lemma fcStar_coe (x : GroupAlg) : fcStar (x : FullCStar) = ((star x : GroupAlg) : FullCStar) :=
  UniformSpace.Completion.map_coe ga_star_uc x

private lemma continuous_fcStar : Continuous fcStar :=
  UniformSpace.Completion.continuous_map

private noncomputable instance : StarRing FullCStar where
  star := fcStar
  star_involutive := fun a => by
    refine UniformSpace.Completion.induction_on a
      (isClosed_eq (continuous_fcStar.comp continuous_fcStar) continuous_id) ?_
    intro x
    rw [fcStar_coe, fcStar_coe, star_star]
  star_mul := fun a b => by
    refine UniformSpace.Completion.induction_on₂ a b
      (isClosed_eq (continuous_fcStar.comp continuous_mul)
        ((continuous_fcStar.comp continuous_snd).mul (continuous_fcStar.comp continuous_fst))) ?_
    intro x y
    rw [← UniformSpace.Completion.coe_mul, fcStar_coe, fcStar_coe, fcStar_coe,
      ← UniformSpace.Completion.coe_mul, star_mul]
  star_add := fun a b => by
    refine UniformSpace.Completion.induction_on₂ a b
      (isClosed_eq (continuous_fcStar.comp continuous_add)
        ((continuous_fcStar.comp continuous_fst).add (continuous_fcStar.comp continuous_snd))) ?_
    intro x y
    rw [← UniformSpace.Completion.coe_add, fcStar_coe, fcStar_coe, fcStar_coe,
      ← UniformSpace.Completion.coe_add, star_add]

private noncomputable instance : StarModule ℂ FullCStar where
  star_smul := fun c a => by
    refine UniformSpace.Completion.induction_on a
      (isClosed_eq (continuous_fcStar.comp (continuous_const_smul c))
        (continuous_const_smul (star c) |>.comp continuous_fcStar)) ?_
    intro x
    change fcStar (c • (x : FullCStar)) = star c • fcStar (x : FullCStar)
    rw [← UniformSpace.Completion.coe_smul, fcStar_coe, fcStar_coe,
      ← UniformSpace.Completion.coe_smul, star_smul]

private noncomputable instance : CStarRing FullCStar where
  norm_mul_self_le := fun a => by
    refine UniformSpace.Completion.induction_on a
      (isClosed_le (continuous_norm.mul continuous_norm)
        (continuous_norm.comp (continuous_fcStar.mul continuous_id))) ?_
    intro x
    change ‖(x : FullCStar)‖ * ‖(x : FullCStar)‖ ≤ ‖fcStar (x : FullCStar) * (x : FullCStar)‖
    rw [fcStar_coe, ← UniformSpace.Completion.coe_mul, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe]
    exact cstarSeminorm_mul_self x

private noncomputable instance : CStarAlgebra FullCStar where

private noncomputable def canonU : FG2 →* unitary FullCStar where
  toFun g := ⟨(gaSingle g 1 : FullCStar), by
    constructor
    · change fcStar (gaSingle g 1 : FullCStar) * (gaSingle g 1 : FullCStar) = 1
      rw [fcStar_coe, ← UniformSpace.Completion.coe_mul, ← UniformSpace.Completion.coe_one]
      congr 1
      change gaStar (gaSingle g 1) * gaSingle g 1 = 1
      rw [gaStar_single, star_one, gaSingle_mul, inv_mul_cancel, mul_one]
      rfl
    · change (gaSingle g 1 : FullCStar) * fcStar (gaSingle g 1 : FullCStar) = 1
      rw [fcStar_coe, ← UniformSpace.Completion.coe_mul, ← UniformSpace.Completion.coe_one]
      congr 1
      change gaSingle g 1 * gaStar (gaSingle g 1) = 1
      rw [gaStar_single, star_one, gaSingle_mul, mul_inv_cancel, mul_one]
      rfl⟩
  map_one' := by
    ext
    change ((gaSingle 1 1 : GroupAlg) : FullCStar) = 1
    rw [← UniformSpace.Completion.coe_one]
    rfl
  map_mul' g h := by
    ext
    change ((gaSingle (g * h) 1 : GroupAlg) : FullCStar) =
      ((gaSingle g 1 : GroupAlg) : FullCStar) * ((gaSingle h 1 : GroupAlg) : FullCStar)
    rw [← UniformSpace.Completion.coe_mul, gaSingle_mul, mul_one]

private lemma canonU_dense :
    Dense (StarAlgebra.adjoin ℂ (Set.range fun g => (canonU g : FullCStar)) : Set FullCStar) := by
  refine UniformSpace.Completion.denseRange_coe.mono ?_
  rintro _ ⟨x, rfl⟩
  change (x : FullCStar) ∈ StarAlgebra.adjoin ℂ (Set.range fun g => (canonU g : FullCStar))
  refine ga_induction
    (P := fun x => (x : FullCStar) ∈ StarAlgebra.adjoin ℂ (Set.range fun g => (canonU g : FullCStar)))
    ?_ (fun a b ha hb => ?_) (fun g c => ?_) x
  · rw [UniformSpace.Completion.coe_zero]
    exact zero_mem _
  · rw [UniformSpace.Completion.coe_add]
    exact add_mem ha hb
  · have hsmul : gaSingle g c = c • gaSingle g 1 := by
      rw [ga_smul_single, mul_one]
    rw [hsmul, UniformSpace.Completion.coe_smul]
    exact SMulMemClass.smul_mem c (StarAlgebra.subset_adjoin ℂ _ ⟨g, rfl⟩)

private lemma repHom_uc (B : Type) [CStarAlgebra B] (v : FG2 →* unitary B) :
    UniformContinuous (repHom B v) := by
  refine LipschitzWith.uniformContinuous (K := 1) ?_
  intro x y
  rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [dist_eq_norm, ← map_sub]
  exact repHom_norm_le B v (x - y)

private noncomputable def extendRep (B : Type) [CStarAlgebra B] (v : FG2 →* unitary B) :
    FullCStar →⋆ₐ[ℂ] B :=
  let f : FullCStar → B := UniformSpace.Completion.extension (repHom B v)
  have hf_cont : Continuous f := UniformSpace.Completion.continuous_extension
  have hf_coe : ∀ x : GroupAlg, f (x : FullCStar) = repHom B v x :=
    UniformSpace.Completion.extension_coe (repHom_uc B v)
  { toFun := f
    map_one' := by
      rw [← UniformSpace.Completion.coe_one, hf_coe, map_one]
    map_mul' := fun a b => by
      refine UniformSpace.Completion.induction_on₂ a b
        (isClosed_eq (hf_cont.comp continuous_mul)
          ((hf_cont.comp continuous_fst).mul (hf_cont.comp continuous_snd))) ?_
      intro x y
      rw [← UniformSpace.Completion.coe_mul, hf_coe, hf_coe, hf_coe, map_mul]
    map_zero' := by
      rw [← UniformSpace.Completion.coe_zero, hf_coe, map_zero]
    map_add' := fun a b => by
      refine UniformSpace.Completion.induction_on₂ a b
        (isClosed_eq (hf_cont.comp continuous_add)
          ((hf_cont.comp continuous_fst).add (hf_cont.comp continuous_snd))) ?_
      intro x y
      rw [← UniformSpace.Completion.coe_add, hf_coe, hf_coe, hf_coe, map_add]
    commutes' := fun c => by
      change f (algebraMap ℂ FullCStar c) = algebraMap ℂ B c
      have h1 : algebraMap ℂ FullCStar c = ((algebraMap ℂ GroupAlg c : GroupAlg) : FullCStar) := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          UniformSpace.Completion.coe_smul, UniformSpace.Completion.coe_one]
      rw [h1, hf_coe, AlgHom.commutes]
    map_star' := fun a => by
      refine UniformSpace.Completion.induction_on a
        (isClosed_eq (hf_cont.comp continuous_fcStar) (continuous_star.comp hf_cont)) ?_
      intro x
      change f (fcStar (x : FullCStar)) = star (f (x : FullCStar))
      rw [fcStar_coe, hf_coe, hf_coe, repHom_star] }

theorem main : H1 := by
  refine ⟨FullCStar, inferInstance, canonU, canonU_dense, fun B _ v => ⟨extendRep B v, fun g => ?_⟩⟩
  change UniformSpace.Completion.extension (repHom B v) ((gaSingle g 1 : GroupAlg) : FullCStar) = (v g : B)
  rw [UniformSpace.Completion.extension_coe (repHom_uc B v), repHom_single, one_smul]

end OMA.P_mo_139545_R1_H1

theorem OMA.solution : OMA.R_mo_139545_R1.H1 := OMA.P_mo_139545_R1_H1.main
