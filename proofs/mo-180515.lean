import OMAStatements.S_mo_180515
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_180515

namespace OMA.X169w7B

universe u

section Dual

variable {R : Type u} [CommRing R] {n : ℕ}

theorem dm_mul (A V B W : Matrix (Fin n) (Fin n) R) :
    dualMatrix A V * dualMatrix B W = dualMatrix (A * B) (A * W + V * B) := by
  ext i j
  · simp [dualMatrix, Matrix.mul_apply, TrivSqZeroExt.fst_sum]
  · simp [dualMatrix, Matrix.mul_apply, TrivSqZeroExt.snd_sum, Finset.sum_add_distrib,
      Matrix.add_apply, mul_comm]

theorem dm_one : dualMatrix (1 : Matrix (Fin n) (Fin n) R) 0 = 1 := by
  ext i j
  · simp [dualMatrix, Matrix.one_apply, apply_ite TrivSqZeroExt.fst]
  · simp [dualMatrix, Matrix.one_apply, apply_ite TrivSqZeroExt.snd]

theorem dm_eta (M : Matrix (Fin n) (Fin n) (DualNumber R)) :
    dualMatrix (dualFst M) (dualSnd M) = M := by
  ext i j <;> simp [dualMatrix, dualFst, dualSnd]

theorem fst_dm (A V : Matrix (Fin n) (Fin n) R) : dualFst (dualMatrix A V) = A := by
  ext i j; simp [dualMatrix, dualFst]

theorem snd_dm (A V : Matrix (Fin n) (Fin n) R) : dualSnd (dualMatrix A V) = V := by
  ext i j; simp [dualMatrix, dualSnd]

theorem dm_one_mul (X Y : Matrix (Fin n) (Fin n) R) :
    dualMatrix 1 X * dualMatrix 1 Y = dualMatrix 1 (X + Y) := by
  rw [dm_mul]; congr 1 <;> simp [add_comm]

theorem dm_act (X A : Matrix (Fin n) (Fin n) R) :
    dualMatrix 1 X * dualMatrix A 0 = dualMatrix A (X * A) := by
  rw [dm_mul]; congr 1 <;> simp

theorem dm_inv (X : Matrix (Fin n) (Fin n) R) :
    dualMatrix 1 X * dualMatrix 1 (-X) = 1 := by
  rw [dm_one_mul, add_neg_cancel, dm_one]

theorem dm_inv' (X : Matrix (Fin n) (Fin n) R) :
    dualMatrix 1 (-X) * dualMatrix 1 X = 1 := by
  rw [dm_one_mul, neg_add_cancel, dm_one]

theorem orbit_iff (G_D : Subgroup (Matrix (Fin n) (Fin n) (DualNumber R))ˣ)
    (A V : Matrix (Fin n) (Fin n) R) :
    V ∈ orbitTangentSet G_D A ↔ ∃ X ∈ lieTangentSet G_D, X * A = V := by
  constructor
  · rintro ⟨g, hg, h1, h2⟩
    have hgeq : (g : Matrix (Fin n) (Fin n) (DualNumber R)) = dualMatrix 1 (dualSnd
        (g : Matrix (Fin n) (Fin n) (DualNumber R))) := by
      have := dm_eta (g : Matrix (Fin n) (Fin n) (DualNumber R))
      rw [h1] at this
      exact this.symm
    refine ⟨_, ⟨g, hg, hgeq⟩, ?_⟩
    rw [hgeq, dm_act] at h2
    have := congrArg dualSnd h2
    rwa [snd_dm, snd_dm] at this
  · rintro ⟨X, ⟨g, hg, hgX⟩, rfl⟩
    exact ⟨g, hg, by rw [hgX, fst_dm], by rw [hgX, dm_act]⟩

def lieSub (k : Type u) [CommRing k] [Algebra k R]
    (G_D : Subgroup (Matrix (Fin n) (Fin n) (DualNumber R))ˣ)
    (hG : IsDualFunctorial k G_D) : Submodule k (Matrix (Fin n) (Fin n) R) where
  carrier := lieTangentSet G_D
  add_mem' := by
    rintro X Y ⟨g, hg, hgX⟩ ⟨h, hh, hhY⟩
    refine ⟨g * h, G_D.mul_mem hg hh, ?_⟩
    rw [Units.val_mul, hgX, hhY, dm_one_mul]
  zero_mem' := ⟨1, G_D.one_mem, by rw [Units.val_one, dm_one]⟩
  smul_mem' := by
    rintro c X ⟨g, hg, hgX⟩
    obtain ⟨h, hh, hh'⟩ := hG c g hg
    refine ⟨h, hh, ?_⟩
    rw [hh', scaleDual, hgX, fst_dm, snd_dm]

def mulRightA (k : Type u) [CommRing k] [Algebra k R] (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R →ₗ[k] Matrix (Fin n) (Fin n) R where
  toFun X := X * A
  map_add' X Y := Matrix.add_mul X Y A
  map_smul' c X := Matrix.smul_mul c X A

end Dual

section Jet

variable {R : Type u} [CommRing R] [IsLocalRing R] {n : ℕ}

theorem flat_iff (V : Matrix (Fin n) (Fin n) R) :
    V ∈ flatMatrixKernel n ↔
      ∀ i j (p : ℕ), V i j ∈ IsLocalRing.maximalIdeal R ^ (p + 1) := by
  simp only [flatMatrixKernel, Set.mem_ofPred_eq]
  constructor
  · intro h i j p
    have := congrArg (fun M => M i j) (h p)
    simpa [jetMatrix, Ideal.Quotient.eq_zero_iff_mem] using this
  · intro h p
    ext i j
    simpa [jetMatrix, Ideal.Quotient.eq_zero_iff_mem] using h i j p

theorem part4 (hn : 0 < n) :
    (flatMatrixKernel (R := R) n = {0} ↔
      ∀ r : R, (∀ p : ℕ, r ∈ IsLocalRing.maximalIdeal R ^ (p + 1)) → r = 0) := by
  constructor
  · intro h r hr
    have hm : (Matrix.of (fun _ _ => r) : Matrix (Fin n) (Fin n) R) ∈ flatMatrixKernel n :=
      (flat_iff _).2 (fun i j p => by simpa using hr p)
    rw [h, Set.mem_singleton_iff] at hm
    have := congrArg (fun M => M ⟨0, hn⟩ ⟨0, hn⟩) hm
    simpa using this
  · intro h
    ext V
    rw [flat_iff, Set.mem_singleton_iff]
    constructor
    · intro hV
      ext i j
      exact h _ (hV i j)
    · rintro rfl i j p
      simp

end Jet

section Example

variable (k : Type u) [Field k]

abbrev HK := HahnSeries ℚ k

noncomputable abbrev VR : ValuationSubring (HK k) :=
  (HahnSeries.addVal ℚ k).toValuation.valuationSubring

theorem mem_VR (x : HK k) : x ∈ VR k ↔ 0 ≤ x.orderTop := by
  rw [Valuation.mem_valuationSubring_iff, AddValuation.toValuation_apply,
    HahnSeries.addVal_apply]
  show _ ≤ Multiplicative.ofAdd (OrderDual.toDual 0) ↔ _
  rw [Multiplicative.ofAdd_le, OrderDual.toDual_le_toDual]

theorem single_mem (q : ℚ) (hq : 0 ≤ q) (c : k) : HahnSeries.single q c ∈ VR k := by
  rw [mem_VR]
  exact le_trans (by exact_mod_cast hq) HahnSeries.orderTop_single_le

noncomputable def toVR : k →+* VR k :=
  (HahnSeries.C (Γ := ℚ) (R := k)).codRestrict (VR k)
    (fun c => by rw [HahnSeries.C_apply]; exact single_mem k 0 le_rfl c)

theorem single_pos_nonunit (q : ℚ) (hq : 0 < q) :
    (⟨HahnSeries.single q 1, single_mem k q hq.le 1⟩ : VR k) ∈
      IsLocalRing.maximalIdeal (VR k) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  have h1 : ((u * u⁻¹ : (VR k)ˣ) : VR k) = 1 := by simp
  rw [Units.val_mul, hu] at h1
  have h2 := congrArg (fun x : VR k => (x : HK k)) h1
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at h2
  have h3 : (HahnSeries.single q (1 : k) : HK k) * HahnSeries.single (-q) 1 = 1 := by
    rw [HahnSeries.single_mul_single, one_mul, add_neg_cancel]; rfl
  have hne : (HahnSeries.single q (1 : k) : HK k) ≠ 0 := by
    rw [Ne, HahnSeries.single_eq_zero_iff]; exact one_ne_zero
  have h4 : ((u⁻¹ : (VR k)ˣ) : HK k) = HahnSeries.single (-q) 1 :=
    mul_left_cancel₀ hne (h2.trans h3.symm)
  have h5 := ((u⁻¹ : (VR k)ˣ) : VR k).2
  rw [h4, mem_VR, HahnSeries.orderTop_single one_ne_zero] at h5
  have : (0 : ℚ) ≤ -q := by exact_mod_cast h5
  linarith

theorem exists_flat : ∃ w : VR k, w ≠ 0 ∧
    (∀ p : ℕ, w ∈ IsLocalRing.maximalIdeal (VR k) ^ (p + 1)) ∧ IsUnit (1 + w) := by
  let r : VR k := ⟨HahnSeries.single 1 1, single_mem k 1 zero_le_one 1⟩
  have hr : ∀ p : ℕ, r ∈ IsLocalRing.maximalIdeal (VR k) ^ (p + 1) := by
    intro p
    have hq : (0 : ℚ) < 1 / ((p : ℚ) + 1) := by positivity
    have hs := single_pos_nonunit k _ hq
    have : r = (⟨HahnSeries.single (1 / ((p : ℚ) + 1)) 1, single_mem k _ hq.le 1⟩ : VR k)
        ^ (p + 1) := by
      apply Subtype.ext
      simp only [r, SubmonoidClass.coe_pow, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
      congr 1
      push_cast
      field_simp
    rw [this]
    exact Ideal.pow_mem_pow hs (p + 1)
  have hr0 : r ≠ 0 := by
    intro h
    have := congrArg (fun x : VR k => (x : HK k)) h
    simp only [r, ZeroMemClass.coe_zero] at this
    rw [HahnSeries.single_eq_zero_iff] at this
    exact one_ne_zero this
  refine ⟨-r, neg_ne_zero.mpr hr0, fun p => neg_mem (hr p), ?_⟩
  rw [← sub_eq_add_neg]
  apply IsLocalRing.isUnit_one_sub_self_of_mem_nonunits
  have := hr 0
  rw [zero_add, pow_one] at this
  exact this

end Example

theorem part5 (k : Type u) [Field k] (n : ℕ) (hn : 0 < n) :
      ∃ (R : Type u) (_ : CommRing R) (_ : IsLocalRing R) (_ : Algebra k R)
        (A : Matrix (Fin n) (Fin n) R) (g : (Matrix (Fin n) (Fin n) R)ˣ)
        (V : Matrix (Fin n) (Fin n) R),
        V ∈ orbitTangentSet (⊤ : Subgroup (Matrix (Fin n) (Fin n) (DualNumber R))ˣ) A ∧
        V ≠ 0 ∧
        V ∈ flatMatrixKernel (R := R) n ∧
        (g : Matrix (Fin n) (Fin n) R) * A ≠ A ∧
        ∀ p : ℕ, jetMatrix p ((g : Matrix (Fin n) (Fin n) R) * A) = jetMatrix p A := by
  obtain ⟨w, hw0, hw, hu⟩ := exists_flat k
  let i0 : Fin n := ⟨0, hn⟩
  let V : Matrix (Fin n) (Fin n) (VR k) := Matrix.single i0 i0 w
  let M : Matrix (Fin n) (Fin n) (VR k) := Matrix.diagonal (Function.update 1 i0 (1 + w))
  have hM : M = 1 + V := by
    refine Matrix.ext fun i j => ?_
    simp only [M, V, Matrix.diagonal_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply, Function.update_apply, Pi.one_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = i0
      · subst hi; simp
      · simp [hi, Ne.symm hi]
    · simp only [hij, if_false, zero_add]
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact hij rfl
  have hMu : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal,
      Finset.prod_update_of_mem (Finset.mem_univ _)]
    simpa using hu
  have hVflat : V ∈ flatMatrixKernel (R := VR k) n := by
    rw [flat_iff]
    intro i j p
    simp only [V, Matrix.single_apply]
    split_ifs
    · exact hw p
    · exact Ideal.zero_mem _
  let gD : (Matrix (Fin n) (Fin n) (DualNumber (VR k)))ˣ :=
    ⟨dualMatrix 1 V, dualMatrix 1 (-V), dm_inv V, dm_inv' V⟩
  refine ⟨VR k, inferInstance, inferInstance, (toVR k).toAlgebra, 1, hMu.unit, V,
    ?_, ?_, hVflat, ?_, ?_⟩
  · exact (orbit_iff _ _ _).2 ⟨V, ⟨gD, Subgroup.mem_top _, rfl⟩, by simp⟩
  · intro h
    have := congrArg (fun N => N i0 i0) h
    simp [V] at this
    exact hw0 this
  · rw [IsUnit.unit_spec, mul_one, hM]
    intro h
    have h' : V = 0 := by
      have := congrArg (fun N => N - 1) h
      simpa using this
    have := congrArg (fun N => N i0 i0) h'
    simp [V] at this
    exact hw0 this
  · intro p
    rw [IsUnit.unit_spec, mul_one, hM, map_add]
    have : jetMatrix p V = 0 := hVflat p
    rw [this, add_zero]

theorem sol : ∀ (k : Type u) [Field k] [CharZero k],
    (∀ (R : Type u) [CommRing R] [IsLocalRing R] [Algebra k R] (n : ℕ)
        (X Y A : Matrix (Fin n) (Fin n) R),
      dualMatrix 1 X * dualMatrix 1 (-X) = 1 ∧
      dualMatrix 1 (-X) * dualMatrix 1 X = 1 ∧
      dualMatrix 1 X * dualMatrix 1 Y = dualMatrix 1 (X + Y) ∧
      dualMatrix 1 X * dualMatrix A 0 = dualMatrix A (X * A)) ∧
    (∀ (R : Type u) [CommRing R] [IsLocalRing R] [Algebra k R] (n : ℕ)
        (G_D : Subgroup (Matrix (Fin n) (Fin n) (DualNumber R))ˣ)
        (_hG : IsDualFunctorial k G_D) (A : Matrix (Fin n) (Fin n) R),
      ∃ (L T : Submodule k (Matrix (Fin n) (Fin n) R)),
        (L : Set (Matrix (Fin n) (Fin n) R)) = lieTangentSet G_D ∧
        (T : Set (Matrix (Fin n) (Fin n) R)) = orbitTangentSet G_D A ∧
        ∀ V : Matrix (Fin n) (Fin n) R, V ∈ T ↔ ∃ X ∈ L, V = X * A) ∧
    (∀ (R : Type u) [CommRing R] [IsLocalRing R] [Algebra k R] (n : ℕ)
        (G_D : Subgroup (Matrix (Fin n) (Fin n) (DualNumber R))ˣ)
        (A V : Matrix (Fin n) (Fin n) R),
      V ∈ orbitTangentSet G_D A →
        ∀ p : ℕ,
          (∃ X ∈ lieTangentSet G_D, jetMatrix p V = jetMatrix p X * jetMatrix p A) ∧
          (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (p + 1)))).mapMatrix
            (jetMatrix (p + 1) V) = jetMatrix p V) ∧
    (∀ (R : Type u) [CommRing R] [IsLocalRing R] [Algebra k R] (n : ℕ),
      0 < n →
        (flatMatrixKernel (R := R) n = {0} ↔
          ∀ r : R, (∀ p : ℕ, r ∈ IsLocalRing.maximalIdeal R ^ (p + 1)) → r = 0)) ∧
    (∀ n : ℕ, 0 < n →
      ∃ (R : Type u) (_ : CommRing R) (_ : IsLocalRing R) (_ : Algebra k R)
        (A : Matrix (Fin n) (Fin n) R) (g : (Matrix (Fin n) (Fin n) R)ˣ)
        (V : Matrix (Fin n) (Fin n) R),
        V ∈ orbitTangentSet (⊤ : Subgroup (Matrix (Fin n) (Fin n) (DualNumber R))ˣ) A ∧
        V ≠ 0 ∧
        V ∈ flatMatrixKernel (R := R) n ∧
        (g : Matrix (Fin n) (Fin n) R) * A ≠ A ∧
        ∀ p : ℕ, jetMatrix p ((g : Matrix (Fin n) (Fin n) R) * A) = jetMatrix p A) := by
  intro k _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ _ _ n X Y A
    exact ⟨dm_inv X, dm_inv' X, dm_one_mul X Y, dm_act X A⟩
  · intro R _ _ _ n G_D hG A
    refine ⟨lieSub k G_D hG, (lieSub k G_D hG).map (mulRightA k A), rfl, ?_, ?_⟩
    · ext V
      rw [Submodule.map_coe, orbit_iff]
      rfl
    · intro V
      rw [Submodule.mem_map]
      constructor
      · rintro ⟨X, hX, rfl⟩; exact ⟨X, hX, rfl⟩
      · rintro ⟨X, hX, rfl⟩; exact ⟨X, hX, rfl⟩
  · intro R _ _ _ n G_D A V hV p
    obtain ⟨X, hX, rfl⟩ := (orbit_iff _ _ _).1 hV
    refine ⟨⟨X, hX, map_mul _ _ _⟩, ?_⟩
    refine Matrix.ext fun i j => ?_
    simp only [jetMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Ideal.Quotient.factor_mk]
  · intro R _ _ _ n hn
    exact part4 hn
  · intro n hn
    exact part5 k n hn

end OMA.X169w7B

theorem OMA.solution : type_of% @OMA.S_mo_180515.main := OMA.X169w7B.sol
