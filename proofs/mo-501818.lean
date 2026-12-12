import OMAStatements.S_mo_501818
import Mathlib

-- Problem: mo-501818
-- Upstream: https://mathoverflow.net/questions/501818
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_501818
open OMA.S_mo_501818 Matrix MulOpposite

variable {A : Type*} [Ring A]

lemma twist (α β : A ≃+* A) :
    twistedBimoduleIso α β ↔ isInnerAut (α.symm.trans β) := by
  constructor
  · rintro ⟨f, hl, hr⟩
    have e (x : A) : f x = x * f 1 := by simpa using hl x 1
    obtain ⟨v, hv⟩ := f.surjective 1
    have h : v * f 1 = 1 := (e v).symm.trans hv
    have g : f 1 * v = 1 := by
      apply f.injective
      rw [e (f 1 * v), mul_assoc, h, mul_one]
    refine ⟨⟨f 1, v, g, h⟩, fun a => ?_⟩
    change β (α.symm a) = v * a * f 1
    have eq := hr 1 (α.symm a)
    rw [α.apply_symm_apply, one_mul, e a] at eq
    rw [mul_assoc, eq, ← mul_assoc, h, one_mul]
  · rintro ⟨u, hu⟩
    refine ⟨{ toFun := fun x => x * (u : A)
              invFun := fun x => x * (↑u⁻¹ : A)
              left_inv := by intro x; simp [mul_assoc]
              right_inv := by intro x; simp [mul_assoc]
              map_add' := fun x y => add_mul x y _ }, fun a x => mul_assoc _ _ _, ?_⟩
    intro x b
    change x * α b * (u : A) = x * (u : A) * β b
    have h := hu (α b)
    rw [RingEquiv.trans_apply, α.symm_apply_apply] at h
    rw [h]
    simp [mul_assoc]

lemma groupPart :
    (isInnerAut (RingEquiv.refl A) ∧
     (∀ α β : A ≃+* A, isInnerAut α → isInnerAut β → isInnerAut (α.trans β)) ∧
     (∀ α : A ≃+* A, isInnerAut α → isInnerAut α.symm) ∧
     (∀ α γ : A ≃+* A, isInnerAut γ → isInnerAut ((α.symm.trans γ).trans α))) := by
  refine ⟨⟨1, by simp⟩, ?_, ?_, ?_⟩
  · rintro α β ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u * v, by intro a; simp [hv, hu, mul_assoc]⟩
  · rintro α ⟨u, hu⟩
    refine ⟨u⁻¹, fun a => ?_⟩
    apply α.injective
    rw [α.apply_symm_apply, hu]
    simp [mul_assoc]
  · rintro α γ ⟨u, hu⟩
    refine ⟨Units.map α.toRingHom.toMonoidHom u, fun a => ?_⟩
    simp [hu]

variable {R M : Type*} [CommRing R] [AddCommGroup M] {n : ℕ}

abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

lemma center (hn : 1 ≤ n) (B : Mat n R) :
    (∀ C : Mat n R, B * C = C * B) ↔ ∃! c : R, B = c • (1 : Mat n R) := by
  constructor
  · intro h
    obtain ⟨c, rfl⟩ := (mem_range_scalar_iff_commute_single' (M := B)).mpr
      (fun i j => (h _).symm)
    refine ⟨c, ?_, ?_⟩
    · ext i j
      by_cases e : i = j <;> simp [scalar_apply, one_apply, e]
    · intro d hd
      let i : Fin n := ⟨0, hn⟩
      simpa [scalar_apply] using (congrArg (fun X : Mat n R => X i i) hd).symm
  · rintro ⟨c, rfl, _⟩ C
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]

lemma col (B : Mat n R) (i j : Fin n) :
    B * single i j 1 = ∑ k, single k j (B k i) := by
  ext a b
  by_cases h : b = j
  · subst b
    simp [mul_single_apply_same, Matrix.sum_apply, single_apply]
  · simp [mul_single_apply_of_ne _ _ _ _ _ h, Matrix.sum_apply, Ne.symm h]

lemma rowProd (B : Mat n R) (i j : Fin n) :
    single i j 1 * B = ∑ k, single i k (B j k) := by
  ext a b
  by_cases h : a = i
  · subst a
    simp [single_mul_apply_same, Matrix.sum_apply, single_apply]
  · simp [single_mul_apply_of_ne _ _ _ _ _ h, Matrix.sum_apply, Ne.symm h]

lemma opSum (f : Fin n → Mat n R) :
    op (∑ i, f i) = ∑ i, op (f i) :=
  map_sum (opAddEquiv : Mat n R ≃+ _) f _

variable [Module (Mat n R) M] [Module (Mat n R)ᵐᵒᵖ M]
  [SMulCommClass (Mat n R) (Mat n R)ᵐᵒᵖ M]

lemma extractCentral
    (hc : ∀ (c : R) (m : M), (c • (1 : Mat n R)) • m = op (c • (1 : Mat n R)) • m)
    (x : M) (i j : Fin n) (B : Mat n R) :
    B • moritaExtract (R := R) x i j = op B • moritaExtract (R := R) x i j := by
  unfold moritaExtract
  simp only [Finset.smul_sum, ← mul_smul, col, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← smul_comm (single k i (1 : R)), ← mul_smul, ← op_mul, rowProd, opSum,
    Finset.sum_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have e : single k i (B k l) = single k i (1 : R) * (B k l • (1 : Mat n R)) := by
    simp [smul_single]
  rw [e, mul_smul, hc, ← mul_smul, ← op_mul]
  simp [smul_single]

lemma prodUnit (i j k l : Fin n) :
    single i j (1 : R) * single k l (1 : R) =
      if j = k then single i l (1 : R) else 0 := by
  split
  · subst k
    simp [single_mul_single_same]
  · rename_i h
    exact single_mul_single_of_ne _ _ _ _ h _

omit [SMulCommClass (Mat n R) (Mat n R)ᵐᵒᵖ M] in
lemma buildExtract (x : M) :
    moritaBuild (R := R) (moritaExtract (R := R) (n := n) x) = x := by
  unfold moritaBuild moritaExtract
  simp only [Finset.smul_sum, ← mul_smul, prodUnit, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [← Finset.smul_sum, ← Finset.sum_smul, ← opSum, sum_single_one, op_one, one_smul]

variable (Y : Mat n M)
  (hy : ∀ (i j : Fin n) (B : Mat n R), B • Y i j = op B • Y i j)

include hy in
lemma moveRight (B C : Mat n R) (i j : Fin n) :
    op B • C • Y i j = (C * B) • Y i j := by
  rw [← smul_comm C, ← hy, mul_smul]

include hy in
lemma extractBuild : moritaExtract (R := R) (moritaBuild (R := R) Y) = Y := by
  ext i j
  unfold moritaExtract moritaBuild
  simp only [Finset.smul_sum, moveRight Y hy, ← mul_smul, prodUnit, 
    ite_smul, zero_smul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.sum_smul, sum_single_one, one_smul]

omit [Module (Mat n R)ᵐᵒᵖ M] [SMulCommClass (Mat n R) (Mat n R)ᵐᵒᵖ M] in
lemma leftAction (B : Mat n R) :
    B • moritaBuild (R := R) Y =
      moritaBuild (R := R) (fun i j => ∑ k : Fin n, (B i k • (1 : Mat n R)) • Y k j) := by
  unfold moritaBuild
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => single i j (1 : R) •
    ∑ k : Fin n, (B i k • (1 : Mat n R)) • Y k j)]
  simp only [Finset.smul_sum, ← mul_smul, col, Finset.sum_smul, Matrix.mul_smul,
    smul_single, smul_eq_mul, mul_one]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

include hy in
lemma rightAction (B : Mat n R) :
    op B • moritaBuild (R := R) Y =
      moritaBuild (R := R) (fun i j => ∑ k : Fin n, (B k j • (1 : Mat n R)) • Y i k) := by
  unfold moritaBuild
  simp only [Finset.smul_sum, moveRight Y hy, rowProd, Finset.sum_smul, ← mul_smul,
    Matrix.mul_smul, smul_single, smul_eq_mul, mul_one]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end OMA.Aux_mo_501818

open OMA.Aux_mo_501818

theorem OMA.solution : type_of% @OMA.S_mo_501818.main := by
  refine ⟨?_, fun _ hn => center hn, ?_⟩
  · intro A inst
    refine ⟨twist, fun α => twist (RingEquiv.refl A) α, groupPart, ?_, ?_⟩
    · intro α z hz a
      obtain ⟨b, rfl⟩ := α.surjective a
      rw [← map_mul, hz, map_mul]
    · rintro γ ⟨u, hu⟩ z hz
      rw [hu, mul_assoc, hz]
      simp
  · intro R M _ _ n _ _ _ hc
    exact ⟨extractCentral hc, buildExtract, fun Y hy =>
      ⟨extractBuild Y hy, leftAction Y, rightAction Y hy⟩⟩
