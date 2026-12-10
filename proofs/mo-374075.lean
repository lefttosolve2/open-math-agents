import OMAStatements.S_mo_374075
import Mathlib

-- Problem: mo-374075
-- Upstream: https://mathoverflow.net/questions/374075
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_374075

open scoped Matrix.Norms.L2Operator
open OMA.S_mo_374075

def Similar {A : Type*} [Ring A] (p q : A) : Prop :=
  ∃ u : Aˣ, (u : A) * q = p * u

theorem Similar.symm {A : Type*} [Ring A] {p q : A} (h : Similar p q) :
    Similar q p := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u⁻¹, ?_⟩
  have h' := congrArg (fun x : A => (↑u⁻¹ : A) * x * (↑u⁻¹ : A)) hu
  simpa [mul_assoc] using h'.symm

theorem Similar.trans {A : Type*} [Ring A] {p q r : A}
    (h : Similar p q) (h' : Similar q r) : Similar p r := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨w, hw⟩ := h'
  exact ⟨u*w, by simp only [Units.val_mul]; rw [mul_assoc, hw, ← mul_assoc, hu, mul_assoc]⟩

theorem Similar.map {A B : Type*} [Ring A] [Ring B] {p q : A}
    (h : Similar p q) (f : A →+* B) : Similar (f p) (f q) := by
  obtain ⟨u, hu⟩ := h
  exact ⟨Units.map f.toMonoidHom u, by simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_coe, map_mul] using congrArg f hu⟩

theorem Similar.trace_eq {A : Type*} [CStarAlgebra A] {p q : A}
    (h : Similar p q) (τ : A →L[ℂ] ℂ) (ht : IsNormalizedTrace τ) : τ p = τ q := by
  obtain ⟨u, hu⟩ := h
  have h' : p = (u : A) * q * ↑u⁻¹ := by
    rw [hu, mul_assoc, Units.mul_inv, mul_one]
  rw [h', ht.2.2, ← mul_assoc, Units.inv_mul, one_mul]

theorem closeSimilar {A : Type*} [CStarAlgebra A] {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (h : ‖p-q‖ < 1/2) :
    Similar p q := by
  let w := p*q + (1-p)*(1-q)
  have hp' := hp.isIdempotentElem.eq
  have hq' := hq.isIdempotentElem.eq
  have hw : w*q = p*w := by
    dsimp [w]
    rw [add_mul, mul_add, mul_assoc p q q, hq', mul_assoc (1-p), hq.one_sub_mul_self,
      mul_zero, add_zero, ← mul_assoc p p q, hp', ← mul_assoc p (1-p),
      hp.mul_one_sub_self, zero_mul, add_zero]
  have wd : w - 1 = (p-q)*q - (p-q)*(1-q) := by
    dsimp [w]
    rw [sub_mul (p) q q, hq', sub_mul p q (1-q), hq.mul_one_sub_self]
    noncomm_ring
  have hnorm : ‖w-1‖ < 1 := by
    rw [wd]
    calc
      _ ≤ ‖(p-q)*q‖ + ‖(p-q)*(1-q)‖ := norm_sub_le _ _
      _ ≤ ‖p-q‖ * ‖q‖ + ‖p-q‖ * ‖1-q‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖p-q‖*1 + ‖p-q‖*1 := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hq.norm_le q) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hq.one_sub.norm_le _) (norm_nonneg _))
      _ < 1 := by linarith
  have hunit : IsUnit w := by
    have hw' : ‖1-w‖ < 1 := by rwa [norm_sub_rev]
    exact ⟨Units.oneSub (1-w) hw', by simp⟩
  obtain ⟨u, hu⟩ := hunit
  exact ⟨u, by simpa only [hu] using hw⟩


noncomputable def roundFn (t : ℝ) : ℝ := max 0 (min 1 (2*t-1/2))

theorem roundFn_cont : Continuous roundFn := by
  unfold roundFn
  fun_prop

theorem roundProjection {A : Type*} [CStarAlgebra A] {b : A}
    (hb : IsSelfAdjoint b) (hd : ‖b*b-b‖ < 1/8) :
    IsStarProjection (cfc roundFn b) ∧ ‖cfc roundFn b - b‖ < 1/4 := by
  classical
  have hd' : ‖cfc (fun t : ℝ => t*t-t) b‖ < 1/8 := by
    rwa [cfc_sub (fun t : ℝ => t*t) (fun t => t) b (by fun_prop) (by fun_prop),
      cfc_mul (fun t : ℝ => t) (fun t => t) b (by fun_prop) (by fun_prop), cfc_id' ℝ b hb]
  have hh := (norm_cfc_lt_iff (fun t : ℝ => t*t-t) b (by norm_num) (by fun_prop) hb).mp hd'
  have hround : ∀ t ∈ spectrum ℝ b, (roundFn t = 0 ∨ roundFn t = 1) ∧
      ‖roundFn t - t‖ < 1/4 := by
    intro t ht
    have ht' := hh t ht
    rw [Real.norm_eq_abs, show t*t-t = t*(t-1) by ring, abs_mul] at ht'
    by_cases h : t < 1/2
    · have h1 : 1/2 ≤ |t-1| := by
        rw [abs_of_nonpos (by linarith : t-1 ≤ 0)]
        linarith
      have h2 : |t| < 1/4 := by
        nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg t)]
      have hz : roundFn t = 0 := by
        unfold roundFn
        exact max_eq_left ((min_le_right _ _).trans (by linarith [(abs_lt.mp h2).2]))
      rw [hz]
      exact ⟨Or.inl rfl, by simpa only [zero_sub, norm_neg, Real.norm_eq_abs] using h2⟩
    · have h1 : 1/2 ≤ |t| := by
        rw [abs_of_nonneg (by linarith : 0 ≤ t)]
        linarith
      have h2 : |t-1| < 1/4 := by
        nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (t-1))]
      have ho : roundFn t = 1 := by
        unfold roundFn
        rw [min_eq_left (show 1 ≤ 2*t-1/2 by linarith [(abs_lt.mp h2).1])]
        norm_num
      rw [ho]
      exact ⟨Or.inr rfl, by simpa only [Real.norm_eq_abs, abs_sub_comm 1 t] using h2⟩
  constructor
  · refine ⟨?_, cfc_predicate roundFn b⟩
    change cfc roundFn b * cfc roundFn b = cfc roundFn b
    rw [← cfc_mul roundFn roundFn b roundFn_cont.continuousOn roundFn_cont.continuousOn]
    apply cfc_congr
    intro t ht
    change roundFn t * roundFn t = roundFn t
    rcases (hround t ht).1 with h | h <;> rw [h] <;> norm_num
  · have hn := norm_cfc_lt (a := b) (f := fun t => roundFn t-t)
      (show 0 < (1/4 : ℝ) by norm_num) (fun t ht => (hround t ht).2)
    rwa [cfc_sub roundFn (fun t => t) b roundFn_cont.continuousOn
      continuous_id.continuousOn, cfc_id' ℝ b hb] at hn

theorem defect {A : Type*} [CStarAlgebra A] {p b : A}
    (hp : IsStarProjection p) (h : ‖b-p‖ < 1/32) : ‖b*b-b‖ < 1/8 := by
  have h1 : ‖b‖ ≤ ‖b-p‖ + 1 := by
    calc
      ‖b‖ = ‖(b-p)+p‖ := by rw [sub_add_cancel]
      _ ≤ ‖b-p‖ + ‖p‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right (hp.norm_le p) _
  have hb : b*b-b = (b-p)*b + p*(b-p) - (b-p) := by
    rw [sub_mul, mul_sub, hp.isIdempotentElem.eq]
    noncomm_ring
  rw [hb]
  calc
    _ ≤ ‖(b-p)*b + p*(b-p)‖ + ‖b-p‖ := norm_sub_le _ _
    _ ≤ ‖(b-p)*b‖ + ‖p*(b-p)‖ + ‖b-p‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖b-p‖*‖b‖ + ‖p‖*‖b-p‖ + ‖b-p‖ :=
      add_le_add (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) le_rfl
    _ ≤ ‖b-p‖*(‖b-p‖+1) + 1*‖b-p‖ + ‖b-p‖ :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg (b-p)))
        (mul_le_mul_of_nonneg_right (hp.norm_le p) (norm_nonneg (b-p)))) le_rfl
    _ < 1/8 := by
      nlinarith [norm_nonneg (b-p), mul_nonneg (norm_nonneg (b-p))
        (show 0 ≤ 1/32 - ‖b-p‖ by linarith)]


theorem approximation {A : Type*} [CStarAlgebra A] {B : Type*} [CStarAlgebra B]
    (φ : B →⋆ₐ[ℂ] A) (hφ : Function.Injective φ) {p : A} (hp : IsStarProjection p)
    (x : B) (hx : ‖φ x-p‖ < 1/32) :
    ∃ r : B, IsStarProjection r ∧ Similar p (φ r) := by
  let b : B := (1/2 : ℝ) • (x + star x)
  have hb : IsSelfAdjoint b := (IsSelfAdjoint.all (1/2 : ℝ)).smul
    (IsSelfAdjoint.add_star_self x)
  have hφb : φ b = (1/2 : ℝ) • (φ x + star (φ x)) := by
    dsimp [b]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, map_add, map_star,
      ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
  have hbclose : ‖φ b-p‖ < 1/32 := by
    rw [hφb, show (1/2 : ℝ) • (φ x + star (φ x)) - p =
        (1/2 : ℝ) • ((φ x-p) + star (φ x-p)) by
      rw [star_sub, hp.isSelfAdjoint.star_eq, smul_add, smul_add]
      module]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
    have hn := norm_add_le (φ x-p) (star (φ x-p))
    rw [norm_star] at hn
    linarith
  obtain ⟨hr, hclose⟩ := roundProjection (hb.map φ) (defect hp hbclose)
  let r := cfc roundFn b
  have hmap : φ r = cfc roundFn (φ b) := by
    exact StarAlgHomClass.map_cfc φ roundFn b roundFn_cont.continuousOn
      (NonUnitalStarAlgHom.isometry φ hφ).continuous hb (hb.map φ)
  have hr' : IsStarProjection r := by
    refine ⟨?_, cfc_predicate roundFn b⟩
    change r*r = r
    apply hφ
    rw [map_mul, hmap, hr.isIdempotentElem.eq]
  refine ⟨r, hr', closeSimilar hp (hr'.map φ) ?_⟩
  rw [norm_sub_rev, hmap]
  calc
    _ = ‖(cfc roundFn (φ b) - φ b) + (φ b-p)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖cfc roundFn (φ b)-φ b‖ + ‖φ b-p‖ := norm_add_le _ _
    _ < 1/2 := by linarith


theorem polarSimilar {A : Type*} [CStarAlgebra A] {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (h : Similar p q) :
    ∃ v : A, v * star v * v = v ∧ v * star v = p ∧ star v * v = q := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  obtain ⟨u, hu⟩ := h
  let a : A := star (u : A) * u
  have ha : 0 ≤ a := star_mul_self_nonneg _
  have hau : IsUnit a := u.isUnit.star.mul u.isUnit
  have hu' : q * star (u : A) = star (u : A) * p := by
    simpa only [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]
      using congrArg star hu
  have haq : Commute a q := by
    change (star (u : A) * u)*q = q*(star (u : A)*u)
    rw [mul_assoc, hu, ← mul_assoc, ← hu', mul_assoc]
  obtain ⟨s, hs⟩ := (CFC.isUnit_sqrt_iff a ha).mpr hau
  have hsq : (s : A)*(s : A) = a := by
    rw [hs, CFC.sqrt_mul_sqrt_self a ha]
  have hsstar : star (s : A) = (s : A) := by
    rw [hs]
    exact (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg a)).star_eq
  have hscomm : Commute (s : A) q := by
    rw [hs, CFC.sqrt_eq_cfc]
    exact haq.cfc_nnreal _
  have hiscomm := hscomm.units_inv_left
  have hisstar : star (↑s⁻¹ : A) = ↑s⁻¹ := by
    have hh : star s = s := Units.ext hsstar
    rw [← Units.coe_star_inv, hh]
  let t : Aˣ := u*s⁻¹
  have hts : (t : A) * q = p * t := by
    dsimp [t]
    rw [mul_assoc, hiscomm.eq, ← mul_assoc, hu, mul_assoc]
  have htunit : star (t : A) * t = 1 := by
    dsimp [t]
    rw [star_mul, hisstar, mul_assoc, ← mul_assoc (star (u : A))]
    change (↑s⁻¹ : A) * (a * ↑s⁻¹) = 1
    rw [← hsq, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, Units.mul_inv]
  have htunit' : (t : A) * star (t : A) = 1 := by
    have h' := congrArg (fun x : A => x * ↑t⁻¹) htunit
    have h'' : star (t : A) = ↑t⁻¹ := by simpa [mul_assoc] using h'
    rw [h'', Units.mul_inv]
  let v := (t : A)*q
  have hvq : star v*v = q := by
    dsimp [v]
    rw [star_mul, hq.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (star (t : A)),
      htunit, one_mul, hq.isIdempotentElem.eq]
  have hvp : v*star v = p := by
    dsimp [v]
    rw [star_mul, hq.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc q,
      hq.isIdempotentElem.eq, ← mul_assoc, hts, mul_assoc, htunit', mul_one]
  refine ⟨v, ?_, hvp, hvq⟩
  rw [mul_assoc, hvq]
  dsimp [v]
  rw [mul_assoc, hq.isIdempotentElem.eq]


theorem diagonal_trace {A : Type*} [CStarAlgebra A] {n : Type*} [Fintype n]
    [DecidableEq n] (φ : Matrix n n ℂ →⋆ₐ[ℂ] A)
    (τ : A →L[ℂ] ℂ) (ht : IsNormalizedTrace τ) (i₀ : n) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ f : n → ℂ,
      τ (φ (Matrix.diagonal f)) = (∑ i, f i)*c := by
  classical
  let c := τ (φ (Matrix.single i₀ i₀ 1))
  have hc : ∀ i : n, τ (φ (Matrix.single i i 1)) = c := by
    intro i
    have hh := ht.2.2 (φ (Matrix.single i i₀ 1)) (φ (Matrix.single i₀ i 1))
    simpa only [← map_mul, Matrix.single_mul_single_same, mul_one] using hh
  have hdiag (f : n → ℂ) : τ (φ (Matrix.diagonal f)) = (∑ i, f i)*c := by
    rw [← Matrix.sum_single_eq_diagonal, map_sum, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← show f i • Matrix.single i i (1 : ℂ) = Matrix.single i i (f i) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, map_smul, hc, smul_eq_mul]
  have hne : c ≠ 0 := by
    intro hz
    have hh := hdiag (fun _ => 1)
    rw [hz, mul_zero, Matrix.diagonal_one, map_one, ht.1] at hh
    exact one_ne_zero hh
  exact ⟨c, hne, hdiag⟩

theorem sortedEqual {n : ℕ} {f g : Fin n → ℝ} (hf : Antitone f) (hg : Antitone g)
    (hf' : ∀ i, f i = 0 ∨ f i = 1) (hg' : ∀ i, g i = 0 ∨ g i = 1)
    (h : ∑ i, f i = ∑ i, g i) : f = g := by
  have aux {a b : Fin n → ℝ} (ha : Antitone a) (hb : Antitone b)
      (ha' : ∀ i, a i = 0 ∨ a i = 1) (hb' : ∀ i, b i = 0 ∨ b i = 1)
      (hs : ∑ i, a i = ∑ i, b i) : ∀ i, a i ≤ b i := by
    intro i
    by_contra! hi
    have hai : a i = 1 := by rcases ha' i with hh | hh <;> rcases hb' i with hk | hk <;> linarith
    have hbi : b i = 0 := by rcases ha' i with hh | hh <;> rcases hb' i with hk | hk <;> linarith
    have hab : ∀ j, b j ≤ a j := by
      intro j
      rcases le_total j i with hji | hij
      · have hd := ha hji
        rcases hb' j with hh | hh <;> linarith
      · have hd := hb hij
        rcases ha' j with hh | hh <;> linarith
    have hlt := Finset.sum_lt_sum (fun j _ => hab j) ⟨i, Finset.mem_univ _, hi⟩
    linarith
  exact funext fun i => le_antisymm (aux hf hg hf' hg' h i) (aux hg hf hg' hf' h.symm i)


theorem matrixDiagonalSimilar {n : Type*} [Fintype n] [DecidableEq n]
    {p : Matrix n n ℂ} (hp : p.IsHermitian) :
    Similar p (Matrix.diagonal fun i => (hp.eigenvalues i : ℂ)) := by
  refine ⟨Unitary.toUnits hp.eigenvectorUnitary, ?_⟩
  rw [Unitary.val_toUnits_apply]
  conv_rhs =>
    arg 1
    rw [hp.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [mul_assoc, Unitary.coe_star_mul_self, mul_one]
  rfl

theorem eigenZeroOne {n : Type*} [Fintype n] [DecidableEq n]
    {p : Matrix n n ℂ} (hp : IsStarProjection p) (hh : p.IsHermitian) :
    ∀ i, hh.eigenvalues₀ i = 0 ∨ hh.eigenvalues₀ i = 1 := by
  intro i
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hm := hh.eigenvalues_mem_spectrum_real (e i)
  have hs := (isStarProjection_iff_spectrum_subset_and_isSelfAdjoint.mp hp).1 hm
  simpa [Matrix.IsHermitian.eigenvalues, e] using hs

theorem matrixSimilar {A : Type*} [CStarAlgebra A] {n : Type*} [Fintype n]
    [DecidableEq n] (i₀ : n) (φ : Matrix n n ℂ →⋆ₐ[ℂ] A)
    (τ : A →L[ℂ] ℂ) (ht : IsNormalizedTrace τ)
    {p q : Matrix n n ℂ} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : τ (φ p) = τ (φ q)) : Similar (φ p) (φ q) := by
  have hp' : p.IsHermitian := hp.isSelfAdjoint.star_eq
  have hq' : q.IsHermitian := hq.isSelfAdjoint.star_eq
  have hps := (matrixDiagonalSimilar hp').map φ.toAlgHom.toRingHom
  have hqs := (matrixDiagonalSimilar hq').map φ.toAlgHom.toRingHom
  change Similar (φ p) (φ (Matrix.diagonal fun i => (hp'.eigenvalues i : ℂ))) at hps
  change Similar (φ q) (φ (Matrix.diagonal fun i => (hq'.eigenvalues i : ℂ))) at hqs
  obtain ⟨c, hc, hdiag⟩ := diagonal_trace φ τ ht i₀
  have htr := (hps.trace_eq τ ht).symm.trans (h.trans (hqs.trace_eq τ ht))
  rw [hdiag, hdiag] at htr
  have hsum := mul_right_cancel₀ hc htr
  have hsum' : (∑ i, hp'.eigenvalues i) = ∑ i, hq'.eigenvalues i := by
    apply Complex.ofReal_inj.mp
    simpa only [Complex.ofReal_sum] using hsum
  have hh : hp'.eigenvalues₀ = hq'.eigenvalues₀ := by
    apply sortedEqual hp'.eigenvalues₀_antitone hq'.eigenvalues₀_antitone
      (eigenZeroOne hp hp') (eigenZeroOne hq hq')
    simpa only [Matrix.IsHermitian.eigenvalues, Equiv.sum_comp] using hsum'
  have he : hp'.eigenvalues = hq'.eigenvalues := by
    unfold Matrix.IsHermitian.eigenvalues
    rw [hh]
  rw [he] at hps
  exact hps.trans hqs.symm

end OMA.Aux_mo_374075

open scoped Matrix.Norms.L2Operator in
open OMA.Aux_mo_374075 OMA.S_mo_374075 in
theorem OMA.solution : type_of% @OMA.S_mo_374075.main := by
  classical
  intro A _ hA τ ht _ p q hp hq htq
  obtain ⟨B, hmono, hMat, hdense⟩ := hA
  obtain ⟨x, hx, hxp⟩ := hdense.exists_dist_lt p (show 0 < (1/32 : ℝ) by norm_num)
  obtain ⟨y, hy, hyq⟩ := hdense.exists_dist_lt q (show 0 < (1/32 : ℝ) by norm_num)
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
  let k := max m n
  have hxk : x ∈ B k := hmono (le_max_left m n) hm
  have hyk : y ∈ B k := hmono (le_max_right m n) hn
  obtain ⟨e⟩ := hMat k
  let φ : Matrix (Fin (2^k)) (Fin (2^k)) ℂ →⋆ₐ[ℂ] A :=
    (B k).subtype.comp e.toStarAlgHom
  have hf : Function.Injective φ := Subtype.val_injective.comp e.injective
  let x' := e.symm ⟨x, hxk⟩
  let y' := e.symm ⟨y, hyk⟩
  have hfx : φ x' = x := by simp [φ, x']
  have hfy : φ y' = y := by simp [φ, y']
  rw [dist_comm, dist_eq_norm, ← hfx] at hxp
  rw [dist_comm, dist_eq_norm, ← hfy] at hyq
  obtain ⟨r, hr, hpr⟩ := approximation φ hf hp x' hxp
  obtain ⟨s, hs, hqs⟩ := approximation φ hf hq y' hyq
  have hrs : τ (φ r) = τ (φ s) := (hpr.trace_eq τ ht).symm.trans (htq.trans (hqs.trace_eq τ ht))
  have hsim := matrixSimilar (⟨0, by positivity⟩ : Fin (2^k)) φ τ ht hr hs hrs
  exact polarSimilar hp hq (hpr.trans (hsim.trans hqs.symm))
