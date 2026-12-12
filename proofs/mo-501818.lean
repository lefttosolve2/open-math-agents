import OMAStatements.S_mo_501818
import Mathlib

open OMA.S_mo_501818

theorem OMA.p1a {A : Type*} [Ring A] (α β : A ≃+* A) :
    twistedBimoduleIso α β ↔ isInnerAut (α.symm.trans β) := by
  constructor
  · rintro ⟨f, hl, hr⟩
    set v := f 1 with hv
    have hf : ∀ x, f x = x * v := fun x => by rw [hv, ← hl, mul_one]
    obtain ⟨w, hw⟩ := f.surjective 1
    rw [hf] at hw
    have hvw : v * w = 1 := by
      apply f.injective
      rw [hf, hf, one_mul, mul_assoc, hw, mul_one]
    have hcomm : ∀ b, α b * v = v * β b := fun b => by
      have := hr 1 b
      rw [one_mul, hf, hf, one_mul] at this
      exact this
    refine ⟨⟨v, w, hvw, hw⟩, fun c => ?_⟩
    simp only [RingEquiv.trans_apply, Units.inv_mk, Units.val_mk]
    have := hcomm (α.symm c)
    rw [RingEquiv.apply_symm_apply] at this
    rw [mul_assoc, this, ← mul_assoc, hw, one_mul]
  · rintro ⟨u, hu⟩
    let f : A ≃+ A :=
      { toFun := fun x => x * u, invFun := fun x => x * ↑u⁻¹,
        left_inv := fun x => by simp [mul_assoc], right_inv := fun x => by simp [mul_assoc],
        map_add' := fun x y => by simp [add_mul] }
    refine ⟨f, fun a x => by simp [f, mul_assoc], fun x b => ?_⟩
    have := hu (α b)
    simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply] at this
    simp only [f, AddEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [this]
    simp [mul_assoc]

theorem OMA.p1c {A : Type*} [Ring A] :
   (isInnerAut (RingEquiv.refl A) ∧
       (∀ α β : A ≃+* A, isInnerAut α → isInnerAut β → isInnerAut (α.trans β)) ∧
       (∀ α : A ≃+* A, isInnerAut α → isInnerAut α.symm) ∧
       (∀ α γ : A ≃+* A, isInnerAut γ → isInnerAut ((α.symm.trans γ).trans α))) := by
  refine ⟨⟨1, fun a => by simp⟩, ?_, ?_, ?_⟩
  · rintro α β ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u * v, fun a => ?_⟩
    simp only [RingEquiv.trans_apply, hu, hv, mul_inv_rev, Units.val_mul, mul_assoc]
  · rintro α ⟨u, hu⟩
    refine ⟨u⁻¹, fun a => ?_⟩
    apply α.injective
    rw [RingEquiv.apply_symm_apply, hu]
    simp [mul_assoc]
  · rintro α γ ⟨w, hw⟩
    refine ⟨Units.map α.toMonoidHom w, fun a => ?_⟩
    simp only [RingEquiv.trans_apply, hw, map_mul, RingEquiv.apply_symm_apply]
    simp [Units.coe_map]

theorem OMA.p1 {A : Type*} [Ring A] :
      (∀ α β : A ≃+* A,
        twistedBimoduleIso α β ↔ isInnerAut (α.symm.trans β)) ∧
      (∀ α : A ≃+* A,
        twistedBimoduleIso (RingEquiv.refl A) α ↔ isInnerAut α) ∧
      (isInnerAut (RingEquiv.refl A) ∧
       (∀ α β : A ≃+* A, isInnerAut α → isInnerAut β → isInnerAut (α.trans β)) ∧
       (∀ α : A ≃+* A, isInnerAut α → isInnerAut α.symm) ∧
       (∀ α γ : A ≃+* A, isInnerAut γ → isInnerAut ((α.symm.trans γ).trans α))) ∧
      (∀ (α : A ≃+* A) (z : A),
        (∀ a : A, z * a = a * z) → ∀ a : A, α z * a = a * α z) ∧
      (∀ (γ : A ≃+* A), isInnerAut γ →
        ∀ z : A, (∀ a : A, z * a = a * z) → γ z = z) := by
  refine ⟨OMA.p1a, fun α => ?_, OMA.p1c, ?_, ?_⟩
  · rw [OMA.p1a]
    rfl
  · intro α z hz a
    have h1 : α z * a = α (z * α.symm a) := by rw [map_mul, RingEquiv.apply_symm_apply]
    have h2 : a * α z = α (α.symm a * z) := by rw [map_mul, RingEquiv.apply_symm_apply]
    rw [h1, h2, hz]
  · rintro γ ⟨u, hu⟩ z hz
    rw [hu, mul_assoc, hz]
    simp [← mul_assoc]

theorem OMA.p2 {R : Type*} [CommRing R] (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    (∀ B : Matrix (Fin n) (Fin n) R, A * B = B * A) ↔
      ∃! c : R, A = c • (1 : Matrix (Fin n) (Fin n) R) := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single (M := A) (fun i j _ => (h _).symm)
    refine ⟨c, ?_, ?_⟩
    · rw [← hc]; simp [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
    · intro c' hc'
      have h1 := congrFun (congrFun hc' ⟨0, hn⟩) ⟨0, hn⟩
      have h2 := congrFun (congrFun hc ⟨0, hn⟩) ⟨0, hn⟩
      simp at h1 h2
      rw [← h1, h2]
  · rintro ⟨c, rfl, -⟩ B
    simp

section M3
variable {R M : Type*} [CommRing R] [AddCommGroup M] {n : ℕ}
    [Module (Matrix (Fin n) (Fin n) R) M]
    [Module (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ M]
    [SMulCommClass (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ M]

theorem OMA.EE (i j k l : Fin n) :
    Matrix.single i j (1 : R) * Matrix.single k l (1 : R) =
      if j = k then Matrix.single i l (1 : R) else 0 := by
  split_ifs with h
  · subst h; simp [Matrix.single_mul_single_same]
  · rw [Matrix.single_mul_single_of_ne]; exact h

theorem OMA.decompL (A : Matrix (Fin n) (Fin n) R) :
    A = ∑ a : Fin n, ∑ b : Fin n, (A a b • (1 : Matrix (Fin n) (Fin n) R)) * Matrix.single a b (1 : R) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp [Matrix.smul_single]

theorem OMA.decompR (A : Matrix (Fin n) (Fin n) R) :
    A = ∑ a : Fin n, ∑ b : Fin n, Matrix.single a b (1 : R) * (A a b • (1 : Matrix (Fin n) (Fin n) R)) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp [Matrix.smul_single]

theorem OMA.sumE : ∑ i : Fin n, Matrix.single i i (1 : R) = 1 := by
  exact Matrix.sum_single_one

theorem OMA.leftDecomp (A : Matrix (Fin n) (Fin n) R) (y : M) :
    A • y = ∑ a : Fin n, ∑ b : Fin n,
      (A a b • (1 : Matrix (Fin n) (Fin n) R)) • (Matrix.single a b (1 : R) • y) := by
  conv_lhs => rw [OMA.decompL A]
  simp only [Finset.sum_smul, mul_smul]

theorem OMA.rightDecomp (A : Matrix (Fin n) (Fin n) R) (y : M) :
    MulOpposite.op A • y = ∑ a : Fin n, ∑ b : Fin n,
      MulOpposite.op (A a b • (1 : Matrix (Fin n) (Fin n) R)) •
        (MulOpposite.op (Matrix.single a b (1 : R)) • y) := by
  conv_lhs => rw [OMA.decompR A]
  simp only [Finset.op_sum, Finset.sum_smul, MulOpposite.op_mul, mul_smul]

theorem OMA.transfer
    (h : ∀ (c : R) (m : M), (c • (1 : Matrix (Fin n) (Fin n) R)) • m =
          MulOpposite.op (c • (1 : Matrix (Fin n) (Fin n) R)) • m)
    (y : M) (hy : ∀ a b : Fin n, Matrix.single a b (1 : R) • y =
      MulOpposite.op (Matrix.single a b (1 : R)) • y)
    (A : Matrix (Fin n) (Fin n) R) : A • y = MulOpposite.op A • y := by
  rw [OMA.leftDecomp, OMA.rightDecomp]
  simp only [hy, h]

theorem OMA.extractKey (x : M) (i j a b : Fin n) :
    Matrix.single a b (1 : R) • moritaExtract (R := R) x i j =
      MulOpposite.op (Matrix.single a b (1 : R)) • moritaExtract (R := R) x i j := by
  unfold moritaExtract
  have hL : ∀ k : Fin n, Matrix.single a b (1 : R) • (Matrix.single k i (1 : R) •
      (MulOpposite.op (Matrix.single j k (1 : R)) • x)) =
      if b = k then Matrix.single a i (1 : R) • (MulOpposite.op (Matrix.single j b (1 : R)) • x)
      else 0 := by
    intro k
    rw [← mul_smul, OMA.EE]
    split_ifs with hk
    · subst hk; rfl
    · simp
  have hR : ∀ k : Fin n, MulOpposite.op (Matrix.single a b (1 : R)) • (Matrix.single k i (1 : R) •
      (MulOpposite.op (Matrix.single j k (1 : R)) • x)) =
      if k = a then Matrix.single a i (1 : R) • (MulOpposite.op (Matrix.single j b (1 : R)) • x)
      else 0 := by
    intro k
    rw [← smul_comm, ← mul_smul (MulOpposite.op _) (MulOpposite.op _), ← MulOpposite.op_mul, OMA.EE]
    split_ifs with hk
    · subst hk; rfl
    · simp
  simp only [Finset.smul_sum, hL, hR, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem OMA.buildExtract (x : M) :
    moritaBuild (R := R) (moritaExtract (R := R) (n := n) x) = x := by
  unfold moritaBuild moritaExtract
  have hk : ∀ i j k : Fin n, Matrix.single i j (1 : R) • (Matrix.single k i (1 : R) •
      (MulOpposite.op (Matrix.single j k (1 : R)) • x)) =
      if j = k then Matrix.single i i (1 : R) • (MulOpposite.op (Matrix.single j j (1 : R)) • x)
      else 0 := by
    intro i j k
    rw [← mul_smul, OMA.EE]
    split_ifs with hk
    · subst hk; rfl
    · simp
  simp only [Finset.smul_sum, hk, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [← Finset.smul_sum, ← Finset.sum_smul, ← Finset.op_sum, OMA.sumE,
    MulOpposite.op_one, one_smul]

theorem OMA.mulE (A : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    A * Matrix.single a b (1 : R) = ∑ i : Fin n, A i a • Matrix.single i b (1 : R) := by
  ext x y
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply, ite_and]

theorem OMA.Emul (A : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    Matrix.single a b (1 : R) * A = ∑ j : Fin n, A b j • Matrix.single a j (1 : R) := by
  ext x y
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply, ite_and]

theorem OMA.extractBuild (Y : Matrix (Fin n) (Fin n) M)
    (hY : ∀ (i j : Fin n) (A : Matrix (Fin n) (Fin n) R), A • Y i j = MulOpposite.op A • Y i j) :
    moritaExtract (R := R) (moritaBuild (R := R) Y) = Y := by
  funext i j
  unfold moritaExtract moritaBuild
  have hk : ∀ k a b : Fin n, Matrix.single k i (1 : R) •
      (MulOpposite.op (Matrix.single j k (1 : R)) • (Matrix.single a b (1 : R) • Y a b)) =
      if b = j then (if a = i then Matrix.single k k (1 : R) • Y a b else 0) else 0 := by
    intro k a b
    rw [← smul_comm (Matrix.single a b (1 : R)) (MulOpposite.op _), ← hY, ← mul_smul, ← mul_smul, OMA.EE]
    by_cases h1 : i = a
    · subst h1
      rw [if_pos rfl, OMA.EE]
      by_cases h2 : b = j
      · subst h2; simp
      · simp [h2]
    · rw [if_neg h1]
      simp [Ne.symm h1]
  simp only [Finset.smul_sum, hk, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.sum_smul, OMA.sumE, one_smul]

theorem OMA.leftBuild (Y : Matrix (Fin n) (Fin n) M) (A : Matrix (Fin n) (Fin n) R) :
    A • moritaBuild (R := R) Y =
      moritaBuild (R := R) (fun i j =>
        ∑ k : Fin n, (A i k • (1 : Matrix (Fin n) (Fin n) R)) • Y k j) := by
  unfold moritaBuild
  simp only [Finset.smul_sum, ← mul_smul, OMA.mulE, Finset.sum_smul, Matrix.mul_smul, mul_one]
  calc _ = ∑ a : Fin n, ∑ i : Fin n, ∑ b : Fin n,
        (A i a • Matrix.single i b (1 : R)) • Y a b :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem OMA.rightBuild (Y : Matrix (Fin n) (Fin n) M)
    (hY : ∀ (i j : Fin n) (A : Matrix (Fin n) (Fin n) R), A • Y i j = MulOpposite.op A • Y i j)
    (A : Matrix (Fin n) (Fin n) R) :
    MulOpposite.op A • moritaBuild (R := R) Y =
      moritaBuild (R := R) (fun i j =>
        ∑ k : Fin n, (A k j • (1 : Matrix (Fin n) (Fin n) R)) • Y i k) := by
  unfold moritaBuild
  simp only [Finset.smul_sum, ← smul_comm _ (MulOpposite.op A), ← hY, ← mul_smul, OMA.Emul,
    Finset.sum_smul, Matrix.mul_smul, mul_one]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

end M3

theorem OMA.solution : type_of% @OMA.S_mo_501818.main := by
  refine ⟨fun {A} _ => OMA.p1, fun {R} _ n hn A => OMA.p2 n hn A, ?_⟩
  intro R M _ _ n _ _ _ h
  refine ⟨fun x i j A => OMA.transfer h _ (fun a b => OMA.extractKey x i j a b) A,
    OMA.buildExtract, fun Y hY => ⟨OMA.extractBuild Y hY, OMA.leftBuild Y, OMA.rightBuild Y hY⟩⟩
