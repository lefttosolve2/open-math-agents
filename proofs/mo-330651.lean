import OMAStatements.S_mo_330651
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_330651.Pf
open OMA.S_mo_330651

variable {K : Type}

theorem add_zero' (R : CommRingData K) (a : K) : R.add a R.zero = a := by
  rw [R.add_comm]; exact R.zero_add a

theorem mul_one' (R : CommRingData K) (a : K) : R.mul a R.one = a := by
  rw [R.mul_comm]; exact R.one_mul a

theorem right_distrib' (R : CommRingData K) (a b c : K) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem mul_zero' (R : CommRingData K) (a : K) : R.mul a R.zero = R.zero := by
  have h : R.mul a R.zero = R.add (R.mul a R.zero) (R.mul a R.zero) := by
    rw [← R.left_distrib, R.zero_add]
  calc R.mul a R.zero
      = R.add (R.mul a R.zero) (R.add (R.mul a R.zero) (R.neg (R.mul a R.zero))) := by
        rw [R.add_neg, add_zero']
    _ = R.add (R.add (R.mul a R.zero) (R.mul a R.zero)) (R.neg (R.mul a R.zero)) :=
        (R.add_assoc _ _ _).symm
    _ = R.add (R.mul a R.zero) (R.neg (R.mul a R.zero)) := by rw [← h]
    _ = R.zero := R.add_neg _

abbrev toCommRing (R : CommRingData K) : CommRing K where
  add := R.add
  zero := R.zero
  neg := R.neg
  mul := R.mul
  one := R.one
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := add_zero' R
  add_comm := R.add_comm
  neg_add_cancel a := by
    show R.add (R.neg a) a = R.zero
    rw [R.add_comm]; exact R.add_neg a
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := mul_one' R
  zero_mul a := by
    show R.mul R.zero a = R.zero
    rw [R.mul_comm]; exact mul_zero' R a
  mul_zero := mul_zero' R
  left_distrib := R.left_distrib
  right_distrib := right_distrib' R
  mul_comm := R.mul_comm
  sub a b := R.add a (R.neg b)
  sub_eq_add_neg _ _ := rfl
  nsmul := @nsmulRec K ⟨R.zero⟩ ⟨R.add⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := @zsmulRec K ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec K ⟨R.zero⟩ ⟨R.add⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

def Compat [CommRing K] (R : CommRingData K) : Prop :=
  R.zero = 0 ∧ R.one = 1 ∧ (∀ a b, R.add a b = a + b) ∧ (∀ a b, R.mul a b = a * b) ∧
    (∀ a, R.neg a = -a)

theorem compat_self (R : CommRingData K) : @Compat K (toCommRing R) R := by
  let _ := toCommRing R
  exact ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

section
variable [CommRing K] {R : CommRingData K}

theorem rsub_eq (h : Compat R) (a b : K) : rsub R a b = a - b := by
  unfold rsub; rw [h.2.2.1, h.2.2.2.2, sub_eq_add_neg]

theorem natK_eq (h : Compat R) (n : Nat) : natK R n = (n : K) := by
  induction n with
  | zero => simp [natK, h.1]
  | succ m ih => simp [natK, ih, h.2.2.1, h.2.1]

theorem rsum_eq (h : Compat R) : ∀ {d : Nat} (f : Fin d → K), rsum R f = ∑ i, f i
  | 0, f => by simp [rsum, h.1]
  | d + 1, f => by
    rw [rsum, h.2.2.1, rsum_eq h, Fin.sum_univ_castSucc]

theorem kdelta_eq (h : Compat R) {d : Nat} (i j : Fin d) :
    kdelta R i j = if i = j then 1 else 0 := by
  unfold kdelta; rw [h.1, h.2.1]

theorem dot_eq (h : Compat R) {d : Nat} (x y : Fin d → K) :
    dot R x y = ∑ i, x i * y i := by
  unfold dot; rw [rsum_eq h]; simp only [h.2.2.2.1]

theorem sigma_eq (h : Compat R) {d : Nat} (x : Fin d → K) (i j : Fin d) :
    sigma R x i j = (if i = j then 1 else 0) - x i * x j := by
  unfold sigma; rw [rsub_eq h, kdelta_eq h, h.2.2.2.1]

end

end OMA.S_mo_330651.Pf

namespace OMA.S_mo_330651.Pf
section core
variable {K : Type} [CommRing K] {d : Nat}

theorem L1 (x : Fin d → K) (j : Fin d) :
    ∑ i, ((if i = j then 1 else 0) - x i * x j) * x i = (1 - ∑ i, x i * x i) * x j := by
  have : ∀ i, ((if i = j then (1:K) else 0) - x i * x j) * x i =
      (if i = j then x j else 0) - (x i * x i) * x j := by
    intro i; split_ifs with h <;> simp [h] <;> ring
  simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    ← Finset.sum_mul]
  ring

theorem L1' (x : Fin d → K) (i : Fin d) :
    ∑ j, ((if i = j then 1 else 0) - x i * x j) * x j = (1 - ∑ i, x i * x i) * x i := by
  rw [← L1 x i]; refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h), mul_comm (x i)]

theorem L4 (x v : Fin d → K) (i : Fin d) :
    ∑ j, ((if i = j then 1 else 0) - x i * x j) * v j = v i - x i * ∑ j, x j * v j := by
  have : ∀ j, ((if i = j then (1:K) else 0) - x i * x j) * v j =
      (if i = j then v i else 0) - x i * (x j * v j) := by
    intro j; split_ifs with h <;> simp [h] <;> ring
  simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    ← Finset.mul_sum]

theorem L3 (x : Fin d → K) (i j : Fin d) :
    ∑ k, ((if i = k then 1 else 0) - x i * x k) * ((if k = j then 1 else 0) - x k * x j) =
      ((if i = j then 1 else 0) - x i * x j) + ((∑ i, x i * x i) - 1) * (x i * x j) := by
  have : ∀ k, ((if i = k then (1:K) else 0) - x i * x k) * ((if k = j then 1 else 0) - x k * x j) =
      (if i = k then ((if k = j then 1 else 0) - x k * x j) else 0)
        - x i * ((if k = j then x k else 0)) + (x i * x j) * (x k * x k) := by
    intro k; split_ifs <;> ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum]
  ring

theorem L5 (x : Fin d → K) :
    ∑ i, ((if i = i then (1:K) else 0) - x i * x i) = (d : K) - ∑ i, x i * x i := by
  simp [Finset.sum_sub_distrib]

theorem L2 (x : Fin d → K) :
    ∑ i, ∑ j, ((if i = j then 1 else 0) - x i * x j) * ((if i = j then 1 else 0) - x i * x j) =
      (d : K) - 2 * (∑ i, x i * x i) + (∑ i, x i * x i) * (∑ i, x i * x i) := by
  have : ∀ i j, ((if i = j then (1:K) else 0) - x i * x j) *
      ((if i = j then 1 else 0) - x i * x j) =
      (if i = j then 1 - 2 * (x i * x i) else 0) + (x i * x i) * (x j * x j) := by
    intro i j; split_ifs with h <;> simp [h] <;> ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib]
  simp

theorem L6 (x : Fin d → K) (i : Fin d) :
    ∑ j, ∑ k, ((if k = j then 1 else 0) - x k * x j) *
      -((if i = k then 1 else 0) * x j + (if j = k then 1 else 0) * x i) =
      (2 * (∑ i, x i * x i) - d - 1) * x i := by
  have : ∀ j k, ((if k = j then (1:K) else 0) - x k * x j) *
      -((if i = k then 1 else 0) * x j + (if j = k then 1 else 0) * x i) =
      -((if i = k then ((if i = j then 1 else 0) - x i * x j) * x j else 0) +
        (if j = k then ((if j = j then 1 else 0) - x j * x j) * x i else 0)) := by
    intro j k; split_ifs <;> simp_all <;> ring
  simp only [this, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [L1']
  rw [← Finset.sum_mul]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  ring

end core
end OMA.S_mo_330651.Pf

namespace OMA.S_mo_330651.Pf
section std
variable {K : Type} [CommRing K] {d : Nat}

theorem ito_std (half : K) (h2 : half * 2 = 1) (x : Fin d → K) :
    ∑ i, 2 * x i * -(half * (↑d - 1) * x i) +
        ∑ i, ∑ j, ((if i = j then 1 else 0) - x i * x j) * ((if i = j then 1 else 0) - x i * x j) =
      (1 - ∑ i, x i * x i) * (↑d - ∑ i, x i * x i) := by
  have : ∑ i, 2 * x i * -(half * (↑d - 1) * x i) =
      -(half * 2) * (↑d - 1) * ∑ i, x i * x i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this, L2, h2]; ring

theorem a1_std (x : Fin d → K) (j : Fin d) :
    ∑ i, 2 * x i * ((if i = j then 1 else 0) - x i * x j) = 2 * (1 - ∑ i, x i * x i) * x j := by
  have : ∑ i, 2 * x i * ((if i = j then 1 else 0) - x i * x j) =
      2 * ∑ i, ((if i = j then 1 else 0) - x i * x j) * x i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this, L1]; ring

theorem csq_std (x : Fin d → K) :
    ∑ j, (∑ i, ((if i = j then 1 else 0) - x i * x j) * x i) *
      ∑ i, ((if i = j then 1 else 0) - x i * x j) * x i =
      (1 - ∑ i, x i * x i) * (1 - ∑ i, x i * x i) * ∑ i, x i * x i := by
  simp only [L1]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem strat_std (half : K) (h2 : half * 2 = 1) (x : Fin d → K) (i : Fin d) :
    -(half * (↑d - 1) * x i) -
            half *
              ∑ j,
                ∑ k,
                  ((if k = j then 1 else 0) - x k * x j) *
                    -((if i = k then 1 else 0) * x j + (if j = k then 1 else 0) * x i) =
          (1 - ∑ i, x i * x i) * x i := by
  rw [L6]; linear_combination ((1 - ∑ i, x i * x i) * x i) * h2

theorem dotsig_std (x : Fin d → K) (j : Fin d) :
    ∑ i, x i * ((if i = j then 1 else 0) - x i * x j) = (1 - ∑ i, x i * x i) * x j := by
  rw [← L1]; exact Finset.sum_congr rfl fun _ _ => by ring

end std

end OMA.S_mo_330651.Pf

open OMA.S_mo_330651 OMA.S_mo_330651.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_330651.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K R half d x h2
    letI := toCommRing R
    have hc := compat_self R
    intro r
    simp only [r, itoGenNormSq, stratContr, stratDrift, itoDrift, dsigma, rsum_eq hc, dot_eq hc,
      sigma_eq hc, kdelta_eq hc, rsub_eq hc, natK_eq hc, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
      hc.2.2.2.2, Nat.cast_ofNat] at h2 ⊢
    refine ⟨fun j => a1_std x j, L2 x, ito_std half h2 x, ?_, fun hr => ⟨?_, fun j => ?_⟩⟩
    · rw [ito_std half h2 x, csq_std]; ring
    · rw [ito_std half h2 x, hr]; ring
    · rw [a1_std, hr]; ring
  · intro K R half d x h2
    letI := toCommRing R
    have hc := compat_self R
    intro r
    simp only [r, itoGenNormSq, stratContr, stratDrift, itoDrift, dsigma, rsum_eq hc, dot_eq hc,
      sigma_eq hc, kdelta_eq hc, rsub_eq hc, natK_eq hc, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
      hc.2.2.2.2, Nat.cast_ofNat] at h2 ⊢
    have hd : ∑ i, x i * (-(half * (↑d - 1) * x i) -
            half * ∑ j, ∑ k, ((if k = j then 1 else 0) - x k * x j) *
                    -((if i = k then 1 else 0) * x j + (if j = k then 1 else 0) * x i)) =
        (1 - ∑ i, x i * x i) * ∑ i, x i * x i := by
      simp only [strat_std half h2 x]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    refine ⟨fun i => L6 x i, fun i => strat_std half h2 x i, hd, fun j => dotsig_std x j,
      fun hr => ⟨?_, fun j => ?_⟩⟩
    · rw [hd, hr]; ring
    · rw [dotsig_std, hr]; ring
  · intro K R d x
    letI := toCommRing R
    have hc := compat_self R
    intro r
    simp only [r, itoGenNormSq, stratContr, stratDrift, itoDrift, dsigma, rsum_eq hc, dot_eq hc,
      sigma_eq hc, kdelta_eq hc, rsub_eq hc, natK_eq hc, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
      hc.2.2.2.2, Nat.cast_ofNat]
    refine ⟨fun i j => ?_, fun i j => L3 x i j, fun i => L1' x i, fun v hv i => ?_, by simpa using L5 x⟩
    · by_cases h : i = j
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h), mul_comm]
    · rw [L4, hv, mul_zero, sub_zero]
  · intro K R half h2 h1
    letI := toCommRing R
    have hc := compat_self R
    intro e1 z0
    simp only [e1, z0, itoGenNormSq, stratContr, stratDrift, itoDrift, dsigma, rsum_eq hc,
      dot_eq hc, sigma_eq hc, kdelta_eq hc, rsub_eq hc, natK_eq hc, hc.1, hc.2.1, hc.2.2.1,
      hc.2.2.2.1, hc.2.2.2.2, Nat.cast_ofNat] at h2 h1 ⊢
    have h20 : (2 : K) ≠ 0 := fun h => h1 (by rw [← h2, h, mul_zero])
    simp [Fin.sum_univ_two, Fin.forall_fin_two]
    exact ⟨by linear_combination (-1 : K) * h2, by ring, by ring, h20⟩
