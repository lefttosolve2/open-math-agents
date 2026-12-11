import OMAStatements.S_mo_278875
import Mathlib.Tactic

namespace OMA.P_mo_278875

open Matrix

lemma main_disproof : ¬ (type_of% @OMA.S_mo_278875.main) := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases h 2 2 2 (by norm_num) (by norm_num) (fun _ => by norm_num) with ⟨f, _, hord, _⟩
  let a0 : OMA.S_mo_278875.Axes 2 := ⟨Finset.univ, by decide⟩
  have h4 : orderOf (f a0) = 4 := by
    simpa using hord a0
  set K := GaloisField 2 2
  have hchar2 : ∀ c : K, c + c = 0 := by
    intro c
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    calc c + c = (2 : K) * c := by ring
      _ = 0 * c := by rw [h2]
      _ = 0 := zero_mul c
  have hneg : ∀ c : K, -c = c := fun c => (eq_neg_of_add_eq_zero_left (hchar2 c)).symm
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (f a0)
  have hpow4 : (f a0) ^ 4 = 1 := by
    rw [← h4]
    exact pow_orderOf_eq_one (f a0)
  rw [← hA, ← QuotientGroup.mk_pow] at hpow4
  have hmem : A ^ 4 ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K) :=
    (QuotientGroup.eq_one_iff (A ^ 4)).mp hpow4
  set M : Matrix (Fin 2) (Fin 2) K := A.1
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have := A.prop
    rw [Matrix.det_fin_two] at this
    exact this
  have hdet' : M 0 0 * M 1 1 + M 0 1 * M 1 0 = 1 := by
    rw [← hneg (M 0 1 * M 1 0), ← sub_eq_add_neg]
    exact hdet
  set t : K := M 0 0 + M 1 1
  have hCH : M * M = t • M + 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply, Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, t]
    · calc M 0 0 * M 0 0 + M 0 1 * M 1 0
          = (M 0 0 + M 1 1) * M 0 0 + (M 0 0 * M 1 1 + M 0 1 * M 1 0) - (M 0 0 * M 1 1 + M 0 0 * M 1 1) := by ring
        _ = (M 0 0 + M 1 1) * M 0 0 + 1 - 0 := by rw [hdet', hchar2]
        _ = (M 0 0 + M 1 1) * M 0 0 + 1 := by ring
    · ring
    · ring
    · calc M 1 0 * M 0 1 + M 1 1 * M 1 1
          = (M 0 0 + M 1 1) * M 1 1 + (M 0 0 * M 1 1 + M 0 1 * M 1 0) - (M 0 0 * M 1 1 + M 0 0 * M 1 1) := by ring
        _ = (M 0 0 + M 1 1) * M 1 1 + 1 - 0 := by rw [hdet', hchar2]
        _ = (M 0 0 + M 1 1) * M 1 1 + 1 := by ring
  have hM4_eq : M * M * (M * M) = (t ^ 2) • (M * M) + 1 := by
    calc M * M * (M * M)
        = (t • M + 1) * (t • M + 1) := by rw [hCH]
      _ = (t ^ 2) • (M * M) + (t • M + t • M) + 1 := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
            one_mul, mul_one, sq]
          abel
      _ = (t ^ 2) • (M * M) + 1 := by
          have hz : t • M + t • M = 0 := by
            ext i j; simp [hchar2]
          rw [hz, add_zero]
  let e01 : Matrix.SpecialLinearGroup (Fin 2) K :=
    ⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two]; simp⟩
  let e10 : Matrix.SpecialLinearGroup (Fin 2) K :=
    ⟨!![1, 0; 1, 1], by rw [Matrix.det_fin_two]; simp⟩
  set N : Matrix (Fin 2) (Fin 2) K := (A ^ 4).1
  have hcomm01 : N * e01.1 = e01.1 * N := by
    have := (Subgroup.mem_center_iff.mp hmem e01).symm
    exact congrArg Subtype.val this
  have hcomm10 : N * e10.1 = e10.1 * N := by
    have := (Subgroup.mem_center_iff.mp hmem e10).symm
    exact congrArg Subtype.val this
  have hN_eq : N = M * M * (M * M) := by
    have h4A : A ^ 4 = A * A * (A * A) := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    change (A ^ 4).1 = A.1 * A.1 * (A.1 * A.1)
    rw [h4A]
    rfl
  have hN10 : N 1 0 = 0 := by
    have h00 := congrFun (congrFun hcomm01 0) 0
    simp [e01, Matrix.mul_apply, Fin.sum_univ_two] at h00
    exact h00
  have hN01 : N 0 1 = 0 := by
    have h00 := congrFun (congrFun hcomm10 0) 0
    simp [e10, Matrix.mul_apply, Fin.sum_univ_two] at h00
    exact h00
  have hNdiag : N 0 0 = N 1 1 := by
    have h01 := congrFun (congrFun hcomm01 0) 1
    simp [e01, Matrix.mul_apply, Fin.sum_univ_two] at h01
    linear_combination h01
  have hNdet : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 1 := by
    have := (A ^ 4).prop
    rw [Matrix.det_fin_two] at this
    exact this
  have hN00_sq : N 0 0 * N 0 0 = 1 := by
    rw [hN01, hN10, mul_zero, sub_zero, ← hNdiag] at hNdet
    exact hNdet
  have hN00 : N 0 0 = 1 := by
    have hsq : (N 0 0 - 1) ^ 2 = 0 := by
      calc (N 0 0 - 1) ^ 2 = N 0 0 * N 0 0 + 1 - (N 0 0 + N 0 0) := by ring
        _ = 1 + 1 - 0 := by rw [hN00_sq, hchar2 (N 0 0)]
        _ = 0 := by rw [hchar2, sub_zero]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
  have hN1 : N = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hN00, ← hNdiag, hN01, hN10]
  have ht2M2 : (t ^ 2) • (M * M) = 0 := by
    have h1 : (t ^ 2) • (M * M) + 1 = 1 := by rw [← hM4_eq, ← hN_eq, hN1]
    have h2 := congrArg (· - 1) h1
    simp only [add_sub_cancel_right, sub_self] at h2
    exact h2
  have ht0 : t = 0 := by
    by_contra ht
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    have hM2_zero : M * M = 0 := by
      have := congrArg ((t ^ 2)⁻¹ • ·) ht2M2
      simpa [smul_smul, inv_mul_cancel₀ ht2] using this
    have hdet0 : (M * M).det = 0 := by rw [hM2_zero, Matrix.det_zero]
    rw [Matrix.det_mul, A.prop, mul_one] at hdet0
    exact one_ne_zero hdet0
  have hM2_one : M * M = 1 := by
    rw [hCH, ht0, zero_smul, zero_add]
  have hA2 : A ^ 2 = 1 := by
    apply Subtype.ext
    simpa [sq, SpecialLinearGroup.coe_mul] using hM2_one
  have hf2 : (f a0) ^ 2 = 1 := by
    rw [← hA, ← QuotientGroup.mk_pow, hA2, QuotientGroup.mk_one]
  have hdvd : orderOf (f a0) ∣ 2 := orderOf_dvd_of_pow_eq_one hf2
  rw [h4] at hdvd
  norm_num at hdvd

end OMA.P_mo_278875

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278875.main) :=
  OMA.P_mo_278875.main_disproof
