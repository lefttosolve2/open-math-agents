import OMAStatements.S_mo_501818
import Mathlib

namespace OMA.P_mo_501818

open Matrix MulOpposite

section
variable {R M : Type*} [CommRing R] [AddCommGroup M] {n : ℕ}
  [Module (Matrix (Fin n) (Fin n) R) M] [Module (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ M]
  [SMulCommClass (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ M]

theorem ss (a b k i : Fin n) : (single a b (1 : R)) * single k i 1 =
    if b = k then single a i 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · simp [h]

theorem decomp (A : Matrix (Fin n) (Fin n) R) :
    A = ∑ a, ∑ b, (A a b • (1 : Matrix (Fin n) (Fin n) R)) * single a b 1 := by
  conv_lhs => rw [matrix_eq_sum_single A]
  simp

theorem central_of_single
    (hc : ∀ (c : R) (m : M), (c • (1 : Matrix (Fin n) (Fin n) R)) • m =
      op (c • (1 : Matrix (Fin n) (Fin n) R)) • m)
    (y : M) (h : ∀ a b : Fin n, single a b (1 : R) • y = op (single a b (1 : R)) • y)
    (A : Matrix (Fin n) (Fin n) R) : A • y = op A • y := by
  rw [decomp A]
  simp only [Finset.sum_smul, Finset.op_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_smul, op_mul, mul_smul, ← hc, h a b, smul_comm]

theorem mulE (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    A * single i j (1 : R) = ∑ a, single a j (A a i) := by
  ext x y
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply]
  by_cases hj : j = y <;> simp [hj]

theorem Emul (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    single i j (1 : R) * A = ∑ b, single i b (A j b) := by
  ext x y
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply]
  by_cases hi : i = x <;> simp [hi]

end

def rmul {A : Type*} [Ring A] (u : Aˣ) : A ≃+ A where
  toFun x := x * u
  invFun x := x * ((u⁻¹ : Aˣ) : A)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_add' x y := add_mul x y _

theorem rmul_apply {A : Type*} [Ring A] (u : Aˣ) (x : A) : rmul u x = x * u := rfl

end OMA.P_mo_501818

open OMA.P_mo_501818 in
/-- Twisted-bimodule isomorphisms are right multiplications by units; the matrix center is
the scalars; the Morita maps are checked on matrix units using `E_ab * E_cd = δ_bc E_ad`. -/
theorem OMA.solution : type_of% @OMA.S_mo_501818.main := by
  open OMA.S_mo_501818 Matrix MulOpposite in
  refine ⟨?_, ?_, ?_⟩
  · intro A _
    have key : ∀ α β : A ≃+* A, twistedBimoduleIso α β ↔ isInnerAut (α.symm.trans β) := by
      intro α β
      constructor
      · rintro ⟨f, hl, hr⟩
        have hf : ∀ x, f x = x * f 1 := fun x => by simpa using hl x 1
        obtain ⟨w, hw⟩ := f.surjective 1
        rw [hf] at hw
        have huw : f 1 * w = 1 := by
          apply f.injective
          rw [hf (f 1 * w), mul_assoc, hw, mul_one]
        refine ⟨⟨f 1, w, huw, hw⟩, fun a => ?_⟩
        have := hr 1 (α.symm a)
        rw [one_mul, RingEquiv.apply_symm_apply, hf] at this
        simp only [RingEquiv.trans_apply, Units.inv_mk]
        rw [mul_assoc, this, ← mul_assoc, hw, one_mul]
      · rintro ⟨u, hu⟩
        refine ⟨rmul u, ?_, ?_⟩
        · intro a x; simp [rmul_apply, mul_assoc]
        · intro x b
          have := hu (α b)
          simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply] at this
          simp only [rmul_apply, this, mul_assoc, Units.mul_inv_cancel_left]
    refine ⟨key, fun α => by simpa [isInnerAut] using key (RingEquiv.refl A) α, ⟨?_, ?_, ?_, ?_⟩,
      ?_, ?_⟩
    · exact ⟨1, fun a => by simp⟩
    · rintro α β ⟨u, hu⟩ ⟨v, hv⟩
      refine ⟨u * v, fun a => ?_⟩
      simp only [RingEquiv.trans_apply, hu, hv, _root_.mul_inv_rev, Units.val_mul, mul_assoc]
    · rintro α ⟨u, hu⟩
      refine ⟨u⁻¹, fun a => ?_⟩
      have h1 : α (u * a * ↑u⁻¹) = a := by rw [hu]; simp [mul_assoc]
      rw [inv_inv]
      exact α.symm_apply_eq.2 h1.symm
    · rintro α γ ⟨u, hu⟩
      refine ⟨Units.map α.toMonoidHom u, fun a => ?_⟩
      simp only [RingEquiv.trans_apply, hu, map_mul, RingEquiv.apply_symm_apply, Units.coe_map,
        Units.coe_map_inv]
      rfl
    · intro α z hz a
      rw [← α.apply_symm_apply a, ← map_mul, ← map_mul, hz]
    · rintro γ ⟨u, hu⟩ z hz
      rw [hu, mul_assoc, hz, ← mul_assoc, Units.inv_mul, one_mul]
  · intro R _ n hn A
    constructor
    · intro h
      obtain ⟨r, hr⟩ := mem_range_scalar_iff_commute_single'.2 (fun i j => (h _).symm)
      have hA : A = r • (1 : Matrix (Fin n) (Fin n) R) := by
        rw [← hr, scalar_apply, smul_one_eq_diagonal]
      refine ⟨r, hA, ?_⟩
      intro c hcA
      have := congr_fun (congr_fun (hcA.symm.trans hA) ⟨0, hn⟩) ⟨0, hn⟩
      simpa using this
    · rintro ⟨c, rfl, -⟩ B
      rw [smul_one_mul, mul_smul_one]
  · intro R M _ _ n _ _ _ hc
    have cent := central_of_single hc
    refine ⟨?_, ?_, ?_⟩
    · intro x i j A
      apply cent
      intro a b
      unfold moritaExtract
      rw [Finset.smul_sum, Finset.smul_sum]
      have L : ∀ k, single a b (1 : R) • (single k i (1 : R) • (op (single j k (1 : R)) • x)) =
          if b = k then single a i (1 : R) • (op (single j b (1 : R)) • x) else 0 := by
        intro k
        rw [← mul_smul, ss]
        split_ifs with h
        · subst h; rfl
        · simp
      have Rr : ∀ k, op (single a b (1 : R)) • (single k i (1 : R) • (op (single j k (1 : R)) • x)) =
          if k = a then single a i (1 : R) • (op (single j b (1 : R)) • x) else 0 := by
        intro k
        rw [← smul_comm, ← mul_smul, ← op_mul, ss]
        split_ifs with h
        · subst h; rfl
        · simp
      simp only [L, Rr, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · intro x
      unfold moritaBuild moritaExtract
      have T : ∀ i j k : Fin n, single i j (1 : R) • (single k i (1 : R) • (op (single j k (1 : R)) • x))
          = if j = k then single i i (1 : R) • (op (single j j (1 : R)) • x) else 0 := by
        intro i j k
        rw [← mul_smul, ss]
        split_ifs with h
        · subst h; rfl
        · simp
      have T2 : ∀ i : Fin n, ∑ j : Fin n, single i i (1 : R) • (op (single j j (1 : R)) • x) =
          single i i (1 : R) • x := by
        intro i
        rw [← Finset.smul_sum, ← Finset.sum_smul, ← Finset.op_sum, sum_single_one, op_one, one_smul]
      simp only [Finset.smul_sum, T, Finset.sum_ite_eq, Finset.mem_univ, if_true, T2]
      rw [← Finset.sum_smul, sum_single_one, one_smul]
    · intro Y hY
      refine ⟨?_, ?_, ?_⟩
      · funext i j
        unfold moritaBuild moritaExtract
        have T : ∀ k a b : Fin n, single k i (1 : R) • (op (single j k (1 : R)) •
            (single a b (1 : R) • Y a b)) =
            if a = i then (if b = j then single k k (1 : R) • Y i j else 0) else 0 := by
          intro k a b
          rw [← smul_comm (single a b (1 : R)), ← hY a b, ← mul_smul, ← mul_smul, ss k i a b]
          by_cases ha : i = a
          · subst ha
            rw [if_pos rfl, ss k b j k]
            by_cases hb : b = j
            · subst hb; simp
            · simp [hb, Ne.symm hb]
          · simp [ha, Ne.symm ha]
        simp only [Finset.smul_sum, T]
        simp
        rw [← Finset.sum_smul, sum_single_one, one_smul]
      · intro A
        unfold moritaBuild
        simp only [Finset.smul_sum, ← mul_smul, mulE, Finset.sum_smul, mul_smul_one, smul_single,
          smul_eq_mul, mul_one]
        refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
        refine Finset.sum_comm.trans ?_
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · intro A
        unfold moritaBuild
        have hs : ∀ i j : Fin n, op A • (single i j (1 : R) • Y i j) =
            (single i j (1 : R) * A) • Y i j := by
          intro i j
          rw [← smul_comm, ← hY, mul_smul]
        simp only [Finset.smul_sum, hs, ← mul_smul, Emul, Finset.sum_smul, mul_smul_one,
          smul_single, smul_eq_mul, mul_one]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
