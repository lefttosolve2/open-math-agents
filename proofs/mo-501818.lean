import OMAStatements.S_mo_501818
import Mathlib

/-!
Twisted bimodule isomorphisms are right multiplications by a unit, which gives the inner
automorphism criterion; the inner automorphisms form a normal subgroup acting trivially on the
center. Matrices commuting with all matrix units are scalar. The Morita maps are inverse to
each other by the multiplication rules of matrix units, using that scalar matrices act on both
sides in the same way.
-/

open OMA.S_mo_501818 in
theorem OMA.solution : type_of% @OMA.S_mo_501818.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _
    have P1 : ∀ α β : A ≃+* A, twistedBimoduleIso α β ↔ isInnerAut (α.symm.trans β) := by
      intro α β
      constructor
      · rintro ⟨f, hl, hr⟩
        have hf : ∀ x, f x = x * f 1 := fun x => by rw [← hl, mul_one]
        obtain ⟨w, hw⟩ := f.surjective 1
        have hwv : w * f 1 = 1 := by rw [← hf, hw]
        have hvw : f 1 * w = 1 := by
          apply f.injective
          rw [hf (f 1 * w), mul_assoc, hwv, mul_one]
        refine ⟨⟨f 1, w, hvw, hwv⟩, fun a => ?_⟩
        have h := hr 1 (α.symm a)
        rw [RingEquiv.apply_symm_apply, one_mul, hf a] at h
        show β (α.symm a) = w * a * f 1
        rw [mul_assoc, h, ← mul_assoc, hwv, one_mul]
      · rintro ⟨u, hu⟩
        let g : A ≃+ A :=
          { toFun := fun x => x * (u : A)
            invFun := fun x => x * ((u⁻¹ : Aˣ) : A)
            left_inv := fun x => Units.mul_inv_cancel_right x u
            right_inv := fun x => Units.inv_mul_cancel_right x u
            map_add' := fun x y => add_mul x y (u : A) }
        refine ⟨g, fun a x => mul_assoc a x (u : A), fun x b => ?_⟩
        have h := hu (α b)
        rw [RingEquiv.trans_apply, RingEquiv.symm_apply_apply] at h
        show x * α b * u = x * u * β b
        rw [h]
        simp [mul_assoc]
    have P2 : ∀ α : A ≃+* A, twistedBimoduleIso (RingEquiv.refl A) α ↔ isInnerAut α :=
      fun α => (P1 _ α).trans ⟨fun ⟨u, hu⟩ => ⟨u, hu⟩, fun ⟨u, hu⟩ => ⟨u, hu⟩⟩
    have I1 : isInnerAut (RingEquiv.refl A) := ⟨1, fun a => by simp⟩
    have I2 : ∀ α β : A ≃+* A, isInnerAut α → isInnerAut β → isInnerAut (α.trans β) := by
      rintro α β ⟨u, hu⟩ ⟨v, hv⟩
      refine ⟨u * v, fun a => ?_⟩
      rw [RingEquiv.trans_apply, hu, hv]
      simp only [mul_inv_rev, Units.val_mul, mul_assoc]
    have I3 : ∀ α : A ≃+* A, isInnerAut α → isInnerAut α.symm := by
      rintro α ⟨u, hu⟩
      refine ⟨u⁻¹, fun a => α.injective ?_⟩
      rw [RingEquiv.apply_symm_apply, hu, inv_inv]
      simp [mul_assoc]
    have I4 : ∀ α γ : A ≃+* A, isInnerAut γ → isInnerAut ((α.symm.trans γ).trans α) := by
      rintro α γ ⟨u, hu⟩
      refine ⟨Units.map α.toMonoidHom u, fun a => ?_⟩
      rw [RingEquiv.trans_apply, RingEquiv.trans_apply, hu, map_mul, map_mul,
        RingEquiv.apply_symm_apply]
      rfl
    have C1 : ∀ (α : A ≃+* A) (z : A), (∀ a : A, z * a = a * z) →
        ∀ a : A, α z * a = a * α z := by
      intro α z hz a
      rw [← α.apply_symm_apply a, ← map_mul, hz, map_mul]
    have C2 : ∀ (γ : A ≃+* A), isInnerAut γ →
        ∀ z : A, (∀ a : A, z * a = a * z) → γ z = z := by
      rintro γ ⟨u, hu⟩ z hz
      rw [hu, mul_assoc, hz, ← mul_assoc, Units.inv_mul, one_mul]
    exact ⟨P1, P2, ⟨I1, I2, I3, I4⟩, C1, C2⟩
  · intro R _ n hn A
    constructor
    · intro hA
      obtain ⟨r, hr⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr
        fun i j => (hA (Matrix.single i j 1)).symm
      have hr' : A = r • (1 : Matrix (Fin n) (Fin n) R) := by
        rw [← hr, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
      refine ⟨r, hr', fun c hc => ?_⟩
      have h := congrFun (congrFun (hc.symm.trans hr') ⟨0, by omega⟩) ⟨0, by omega⟩
      simpa using h
    · rintro ⟨c, hc, -⟩ B
      rw [hc, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  · intro R M _ _ n _ _ _ hc
    have hcomm : ∀ (B C : Matrix (Fin n) (Fin n) R) (y : M),
        MulOpposite.op C • (B • y) = B • (MulOpposite.op C • y) :=
      fun B C y => (smul_comm B (MulOpposite.op C) y).symm
    have opop : ∀ (B C : Matrix (Fin n) (Fin n) R) (y : M),
        MulOpposite.op B • (MulOpposite.op C • y) = MulOpposite.op (C * B) • y := by
      intro B C y
      rw [← mul_smul, ← MulOpposite.op_mul]
    have scal : ∀ (c : R) (B : Matrix (Fin n) (Fin n) R) (y : M),
        (c • B) • y = (c • (1 : Matrix (Fin n) (Fin n) R)) • (B • y) := by
      intro c B y
      rw [← mul_smul, smul_one_mul]
    have scalop : ∀ (c : R) (B : Matrix (Fin n) (Fin n) R) (y : M),
        MulOpposite.op (c • B) • y = (c • (1 : Matrix (Fin n) (Fin n) R)) • (MulOpposite.op B • y) := by
      intro c B y
      rw [← smul_one_mul c B, MulOpposite.op_mul, mul_smul, ← hc]
      exact hcomm _ _ _
    have hsing : ∀ (p q : Fin n) (c : R), Matrix.single p q c = c • Matrix.single p q (1 : R) := by
      intro p q c
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    have hAE : ∀ (A : Matrix (Fin n) (Fin n) R) (p q : Fin n),
        A * Matrix.single p q (1 : R) = ∑ i, A i p • Matrix.single i q (1 : R) := by
      intro A p q
      ext a b
      by_cases hb : q = b <;> simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply, hb]
    have hEA : ∀ (A : Matrix (Fin n) (Fin n) R) (p q : Fin n),
        Matrix.single p q (1 : R) * A = ∑ j, A q j • Matrix.single p j (1 : R) := by
      intro A p q
      ext a b
      by_cases hp : p = a <;> simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply, hp]
    have reord : ∀ g : Fin n → Fin n → Fin n → M,
        ∑ p, ∑ q, ∑ i, g i q p = ∑ i, ∑ j, ∑ k, g i j k := by
      intro g
      calc ∑ p, ∑ q, ∑ i, g i q p = ∑ p, ∑ i, ∑ q, g i q p :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ i, ∑ p, ∑ q, g i q p := Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ k, g i j k := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    have key : ∀ (x : M) (i j p q : Fin n),
        Matrix.single p q (1 : R) • moritaExtract (R := R) x i j =
          MulOpposite.op (Matrix.single p q (1 : R)) • moritaExtract (R := R) x i j := by
      intro x i j p q
      simp only [moritaExtract, Finset.smul_sum]
      have hL : ∑ k : Fin n, Matrix.single p q (1 : R) • (Matrix.single k i (1 : R) •
          (MulOpposite.op (Matrix.single j k (1 : R)) • x)) =
          Matrix.single p i (1 : R) • (MulOpposite.op (Matrix.single j q (1 : R)) • x) := by
        rw [Finset.sum_eq_single q]
        · rw [← mul_smul, Matrix.single_mul_single_same, mul_one]
        · intro k _ hk
          rw [← mul_smul, Matrix.single_mul_single_of_ne (h := Ne.symm hk), zero_smul]
        · intro h
          exact absurd (Finset.mem_univ q) h
      have hR : ∑ k : Fin n, MulOpposite.op (Matrix.single p q (1 : R)) • (Matrix.single k i (1 : R) •
          (MulOpposite.op (Matrix.single j k (1 : R)) • x)) =
          Matrix.single p i (1 : R) • (MulOpposite.op (Matrix.single j q (1 : R)) • x) := by
        rw [Finset.sum_eq_single p]
        · rw [hcomm, opop, Matrix.single_mul_single_same, mul_one]
        · intro k _ hk
          rw [hcomm, opop, Matrix.single_mul_single_of_ne (h := hk), MulOpposite.op_zero,
            zero_smul, smul_zero]
        · intro h
          exact absurd (Finset.mem_univ p) h
      rw [hL, hR]
    refine ⟨fun x i j A => ?_, fun x => ?_, fun Y hY => ?_⟩
    · rw [Matrix.matrix_eq_sum_single A]
      simp only [Finset.op_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [hsing, scal, scalop, key]
    · simp only [moritaBuild, moritaExtract, Finset.smul_sum]
      have hx : ∀ i j : Fin n, ∑ k : Fin n, Matrix.single i j (1 : R) • (Matrix.single k i (1 : R) •
          (MulOpposite.op (Matrix.single j k (1 : R)) • x)) =
          Matrix.single i i (1 : R) • (MulOpposite.op (Matrix.single j j (1 : R)) • x) := by
        intro i j
        rw [Finset.sum_eq_single j]
        · rw [← mul_smul, Matrix.single_mul_single_same, mul_one]
        · intro k _ hk
          rw [← mul_smul, Matrix.single_mul_single_of_ne (h := Ne.symm hk), zero_smul]
        · intro h
          exact absurd (Finset.mem_univ j) h
      simp only [hx, ← Finset.smul_sum, ← Finset.sum_smul, ← Finset.op_sum, Matrix.sum_single_one,
        MulOpposite.op_one, one_smul]
    · have tt : ∀ (B C D : Matrix (Fin n) (Fin n) R) (p q : Fin n),
          B • (MulOpposite.op C • (D • Y p q)) = (B * D * C) • Y p q := by
        intro B C D p q
        rw [hcomm, ← hY]
        simp only [← mul_smul, mul_assoc]
      refine ⟨Matrix.ext fun i j => ?_, fun A => ?_, fun A => ?_⟩
      · simp only [moritaExtract, moritaBuild, Finset.smul_sum, tt]
        have u : ∀ k : Fin n, ∑ p : Fin n, ∑ q : Fin n, (Matrix.single k i (1 : R) * Matrix.single p q (1 : R) *
            Matrix.single j k (1 : R)) • Y p q = Matrix.single k k (1 : R) • Y i j := by
          intro k
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one, mul_one]
            · intro q _ hq
              rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne (h := hq),
                zero_smul]
            · intro h
              exact absurd (Finset.mem_univ j) h
          · intro p _ hp
            exact Finset.sum_eq_zero fun q _ => by
              rw [Matrix.single_mul_single_of_ne (h := Ne.symm hp), zero_mul, zero_smul]
          · intro h
            exact absurd (Finset.mem_univ i) h
        simp only [u, ← Finset.sum_smul, Matrix.sum_single_one, one_smul]
      · simp only [moritaBuild, Finset.smul_sum, ← mul_smul, hAE, Finset.sum_smul, mul_smul_one]
        exact reord (fun i j k => (A i k • Matrix.single i j (1 : R)) • Y k j)
      · conv_lhs => simp only [moritaBuild, Finset.smul_sum, hcomm, ← hY, ← mul_smul, hEA,
          Finset.sum_smul]
        conv_rhs => simp only [moritaBuild, Finset.smul_sum, ← mul_smul, mul_smul_one]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
