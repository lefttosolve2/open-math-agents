import OMAStatements.S_mo_390834

open Matrix OMA.S_mo_390834
open scoped ComplexOrder

namespace Mo390834

theorem J_mul_J (p q : ℕ) : OMA.S_mo_390834.J p q * OMA.S_mo_390834.J p q = 1 := by
  simp [OMA.S_mo_390834.J, fromBlocks_multiply]

theorem unitary_conj (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A ∈ unitaryGroup (Fin n) ℂ) :
    Aᴴ * A = 1 := by
  rw [← star_eq_conjTranspose]
  exact mem_unitaryGroup_iff'.mp hA

theorem unitary_of (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : Aᴴ * A = 1) :
    A ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  exact hA

theorem unitary_compact (n : ℕ) :
    IsCompact (unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  have hcl : IsClosed (unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
    have : (unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) =
        {A | Aᴴ * A = 1} := by
      ext A
      exact ⟨fun h => unitary_conj n A h, fun h => unitary_of n A h⟩
    rw [this]
    exact isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id)
      continuous_const
  have hbig : IsCompact (Set.univ.pi fun _ : Fin n =>
      Set.univ.pi fun _ : Fin n => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hbig.of_isClosed_subset hcl ?_
  intro A hA
  simp only [Set.mem_pi, Set.mem_univ, true_implies, mem_closedBall_zero_iff]
  intro i j
  exact entry_norm_bound_of_unitary hA i j

theorem K_sub_U (p q : ℕ) : KPQ p q ⊆ UPQ p q := by
  rintro g ⟨A, hA, D, hD, rfl⟩
  have hA' := unitary_conj p A hA
  have hD' := unitary_conj q D hD
  simp [UPQ, OMA.S_mo_390834.J, fromBlocks_conjTranspose, fromBlocks_multiply, hA', hD']

theorem K_compact (p q : ℕ) : IsCompact (KPQ p q) := by
  have h : KPQ p q = (fun x : Matrix (Fin p) (Fin p) ℂ × Matrix (Fin q) (Fin q) ℂ =>
      (fromBlocks x.1 0 0 x.2 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)) ''
      ((unitaryGroup (Fin p) ℂ : Set _) ×ˢ (unitaryGroup (Fin q) ℂ : Set _)) := by
    ext g
    constructor
    · rintro ⟨A, hA, D, hD, rfl⟩
      exact ⟨(A, D), ⟨hA, hD⟩, rfl⟩
    · rintro ⟨⟨A, D⟩, ⟨hA, hD⟩, rfl⟩
      exact ⟨A, hA, D, hD, rfl⟩
  rw [h]
  exact ((unitary_compact p).prod (unitary_compact q)).image
    (Continuous.matrix_fromBlocks continuous_fst continuous_const continuous_const continuous_snd)

theorem pow_mulVec_eig {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (v : ι → ℂ)
    (r : ℂ) (h : M *ᵥ v = r • v) (n : ℕ) : (M ^ n) *ᵥ v = r ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

/-- A unitary element of `U(p,q)` is block diagonal with unitary blocks. -/
theorem mem_K_of_unitary (p q : ℕ) (g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)
    (hg : g ∈ UPQ p q) (hu : gᴴ * g = 1) : g ∈ KPQ p q := by
  have hu' : g * gᴴ = 1 := mul_eq_one_comm.mp hu
  have hcomm : OMA.S_mo_390834.J p q * g = g * OMA.S_mo_390834.J p q := by
    have h1 : g * (gᴴ * OMA.S_mo_390834.J p q * g) = g * OMA.S_mo_390834.J p q := by rw [hg]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu', Matrix.one_mul] at h1
    exact h1
  rw [← fromBlocks_toBlocks g] at hcomm hu ⊢
  simp only [OMA.S_mo_390834.J, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg] at hcomm
  obtain ⟨_, hB, hC, _⟩ := fromBlocks_inj.mp hcomm
  have hB0 : g.toBlocks₁₂ = 0 := by
    ext i j
    have h' := congrFun (congrFun hB i) j
    simp only [Matrix.neg_apply, Matrix.zero_apply] at h' ⊢
    linear_combination (1 / 2 : ℂ) * h'
  have hC0 : g.toBlocks₂₁ = 0 := by
    ext i j
    have h' := congrFun (congrFun hC i) j
    simp only [Matrix.neg_apply, Matrix.zero_apply] at h' ⊢
    linear_combination (-1 / 2 : ℂ) * h'
  rw [hB0, hC0] at hu ⊢
  simp only [fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_zero,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at hu
  rw [← fromBlocks_one] at hu
  obtain ⟨hA1, _, _, hD1⟩ := fromBlocks_inj.mp hu
  exact ⟨_, unitary_of p _ hA1, _, unitary_of q _ hD1, rfl⟩

theorem maximal (p q : ℕ) (H : Subgroup (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ˣ)
    (hK : KPQ p q ⊆ Units.val '' (H : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ˣ))
    (hU : Units.val '' (H : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ˣ) ⊆ UPQ p q)
    (hc : IsCompact (Units.val '' (H : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ˣ))) :
    Units.val '' (H : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ˣ) ⊆ KPQ p q := by
  rintro g ⟨u, hu, rfl⟩
  have hgU : u.valᴴ * OMA.S_mo_390834.J p q * u.val = OMA.S_mo_390834.J p q :=
    hU ⟨u, hu, rfl⟩
  have hJK : OMA.S_mo_390834.J p q ∈ KPQ p q := by
    refine ⟨1, one_mem _, -1, ?_, rfl⟩
    rw [mem_unitaryGroup_iff]
    simp
  obtain ⟨j, hj, hjJ⟩ := hK hJK
  have h1 : u.valᴴ * OMA.S_mo_390834.J p q = OMA.S_mo_390834.J p q * (u⁻¹).val := by
    calc u.valᴴ * OMA.S_mo_390834.J p q
        = u.valᴴ * OMA.S_mo_390834.J p q * (u.val * (u⁻¹).val) := by
          rw [Units.mul_inv, Matrix.mul_one]
      _ = (u.valᴴ * OMA.S_mo_390834.J p q * u.val) * (u⁻¹).val := by
          simp only [Matrix.mul_assoc]
      _ = OMA.S_mo_390834.J p q * (u⁻¹).val := by rw [hgU]
  have h2 : OMA.S_mo_390834.J p q * (u⁻¹).val * OMA.S_mo_390834.J p q = u.valᴴ := by
    rw [← h1, Matrix.mul_assoc, J_mul_J, Matrix.mul_one]
  set w := j * u⁻¹ * j * u with hwdef
  have hw : w ∈ H := H.mul_mem (H.mul_mem (H.mul_mem hj (H.inv_mem hu)) hj) hu
  have hwval : w.val = u.valᴴ * u.val := by
    rw [hwdef, Units.val_mul, Units.val_mul, Units.val_mul, hjJ, h2]
  set P := u.valᴴ * u.val with hPdef
  have hP1 : P = 1 := by
    by_contra hP
    have hQ : (P - 1).IsHermitian := (isHermitian_conjTranspose_mul_self _).sub isHermitian_one
    have hQ0 : P - 1 ≠ 0 := sub_ne_zero.mpr hP
    obtain ⟨v, t, ht, hv, hQv⟩ := hQ.exists_eigenvector_of_ne_zero hQ0
    set lam : ℝ := 1 + t with hlam
    have hPv : P *ᵥ v = (lam : ℂ) • v := by
      rw [sub_mulVec, one_mulVec, sub_eq_iff_eq_add] at hQv
      rw [hQv, hlam, Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul,
        ← Complex.coe_smul, add_comm]
    set c := star v ⬝ᵥ v with hcdef
    have hc0 : 0 < c := dotProduct_star_self_pos_iff.mpr hv
    have hlam0 : 0 ≤ lam := by
      have hpos := (posSemidef_conjTranspose_mul_self u.val).dotProduct_mulVec_nonneg v
      rw [← hPdef, hPv, dotProduct_smul, smul_eq_mul] at hpos
      rw [Complex.lt_def] at hc0
      rw [Complex.le_def] at hpos
      simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hc0 hpos
      obtain ⟨hcre, _⟩ := hc0
      obtain ⟨hp1, _⟩ := hpos
      by_contra hneg
      push Not at hneg
      have : lam * c.re < 0 := mul_neg_of_neg_of_pos hneg hcre
      linarith
    have hf : Continuous (fun M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ =>
        star v ⬝ᵥ (M *ᵥ v)) :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
    have hcn : 0 < ‖c‖ := norm_pos_iff.mpr (ne_of_gt hc0)
    -- inverse
    set Pi := (w⁻¹).val with hPidef
    have hPiP : Pi * P = 1 := by
      rw [hPidef, ← hwval, Units.inv_mul]
    have hlamne : lam ≠ 0 := by
      intro h0
      apply hv
      have : P *ᵥ v = 0 := by rw [hPv, h0]; simp
      calc v = (Pi * P) *ᵥ v := by rw [hPiP, one_mulVec]
        _ = Pi *ᵥ (P *ᵥ v) := by rw [mulVec_mulVec]
        _ = 0 := by rw [this, mulVec_zero]
    have hPiv : Pi *ᵥ v = ((lam : ℂ)⁻¹) • v := by
      have hlc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlamne
      have e1 : v = (lam : ℂ) • (Pi *ᵥ v) := by
        calc v = (Pi * P) *ᵥ v := by rw [hPiP, one_mulVec]
          _ = Pi *ᵥ (P *ᵥ v) := by rw [mulVec_mulVec]
          _ = (lam : ℂ) • (Pi *ᵥ v) := by rw [hPv, mulVec_smul]
      rw [e1, smul_smul, inv_mul_cancel₀ hlc, one_smul]
      rw [← e1]
    have bound1 : ∀ n : ℕ, lam ^ n * ‖c‖ ≤ C := by
      intro n
      have hmem : P ^ n ∈ Units.val '' (H : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ˣ) :=
        ⟨w ^ n, H.pow_mem hw n, by rw [Units.val_pow_eq_pow_val, hwval]⟩
      have := hC _ hmem
      rw [pow_mulVec_eig P v _ hPv n, dotProduct_smul, smul_eq_mul, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hlam0] at this
      exact this
    have bound2 : ∀ n : ℕ, lam⁻¹ ^ n * ‖c‖ ≤ C := by
      intro n
      have hmem : Pi ^ n ∈ Units.val '' (H : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ˣ) :=
        ⟨w⁻¹ ^ n, H.pow_mem (H.inv_mem hw) n, by rw [Units.val_pow_eq_pow_val]⟩
      have := hC _ hmem
      rw [pow_mulVec_eig Pi v _ hPiv n, dotProduct_smul, smul_eq_mul, norm_mul, norm_pow,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg hlam0] at this
      exact this
    have hle1 : lam ≤ 1 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖c‖) hgt
      have := bound1 n
      rw [div_lt_iff₀ hcn] at hn
      linarith
    have hge1 : 1 ≤ lam := by
      by_contra hlt
      push Not at hlt
      have hlampos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlamne)
      have hgt : 1 < lam⁻¹ := one_lt_inv₀ hlampos |>.mpr hlt
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖c‖) hgt
      have := bound2 n
      rw [div_lt_iff₀ hcn] at hn
      linarith
    apply ht
    linarith
  exact mem_K_of_unitary p q _ (hU ⟨u, hu, rfl⟩) hP1

/-- The boost with parameters `c, s` (`c ^ 2 - s ^ 2 = 1`, both real) in the plane spanned by the
first basis vectors of the two blocks. -/
noncomputable def boost (p q : ℕ) (i0 : Fin p) (j0 : Fin q) (c s : ℂ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  fromBlocks (1 + single i0 i0 (c - 1)) (single i0 j0 s) (single j0 i0 s)
    (1 + single j0 j0 (c - 1))

theorem boost_mem (p q : ℕ) (i0 : Fin p) (j0 : Fin q) (c s : ℂ) (hc : star c = c)
    (hs : star s = s) (hcs : c ^ 2 - s ^ 2 = 1) : boost p q i0 j0 c s ∈ UPQ p q := by
  have hgH : (boost p q i0 j0 c s)ᴴ = boost p q i0 j0 c s := by
    simp [boost, fromBlocks_conjTranspose, hc, hs]
  show (boost p q i0 j0 c s)ᴴ * OMA.S_mo_390834.J p q * boost p q i0 j0 c s = OMA.S_mo_390834.J p q
  rw [hgH]
  simp only [boost, OMA.S_mo_390834.J, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero,
    add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, single_mul_single_same]
  rw [fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, single_apply, one_apply]
    split_ifs <;> first | ring1 | linear_combination hcs
  · ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, single_apply, Matrix.zero_apply]
    split_ifs <;> ring1
  · ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, single_apply, Matrix.zero_apply]
    split_ifs <;> ring1
  · ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, single_apply, one_apply]
    split_ifs <;> first | ring1 | linear_combination (-1 : ℂ) * hcs

theorem U_not_compact (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) : ¬ IsCompact (UPQ p q) := by
  intro hcpt
  set i0 : Fin p := ⟨0, hp⟩
  set j0 : Fin q := ⟨0, hq⟩
  have hf : Continuous (fun M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ =>
      M (Sum.inl i0) (Sum.inl i0)) := continuous_id.matrix_elem _ _
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hf.continuousOn
  set t : ℝ := 2 * |C| + 2
  have hcs : ((Real.cosh t : ℝ) : ℂ) ^ 2 - ((Real.sinh t : ℝ) : ℂ) ^ 2 = 1 := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) (Real.cosh_sq_sub_sinh_sq t)
    simp only [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one] at h
    exact h
  have hmem := boost_mem p q i0 j0 (Real.cosh t : ℂ) (Real.sinh t : ℂ)
    (by rw [Complex.star_def]; exact Complex.conj_ofReal _)
    (by rw [Complex.star_def]; exact Complex.conj_ofReal _) hcs
  have hb := hC _ hmem
  simp only [boost, fromBlocks_apply₁₁, Matrix.add_apply, one_apply_eq, single_apply_same,
    add_sub_cancel, Complex.norm_real, Real.norm_eq_abs] at hb
  have h1 := Real.add_one_le_exp t
  have h2 := Real.exp_pos (-t)
  have hcosh : Real.cosh t = (Real.exp t + Real.exp (-t)) / 2 := Real.cosh_eq t
  have habs : |Real.cosh t| = Real.cosh t := abs_of_pos (Real.cosh_pos t)
  rw [habs] at hb
  have hC' : C ≤ |C| := le_abs_self C
  have ht : t = 2 * |C| + 2 := rfl
  linarith

end Mo390834

open Mo390834

theorem OMA.solution : type_of% @OMA.S_mo_390834.main := by
  intro p q
  refine ⟨K_sub_U p q, K_compact p q, ?_, ?_⟩
  · intro H hK hU hc
    exact Set.Subset.antisymm (maximal p q H hK hU hc) hK
  · intro hp hq
    exact U_not_compact p q hp hq
