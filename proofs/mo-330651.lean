-- Upstream: statements/mo-330651.lean (declaration OMA.S_mo_330651.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_330651
import Mathlib

namespace OMA.P330651
open Finset

section
variable {K : Type} [CommRing K] {d : ℕ} (x : Fin d → K)

def sg (i j : Fin d) : K := (if i = j then 1 else 0) - x i * x j

theorem sg_symm (i j : Fin d) : sg x i j = sg x j i := by
  unfold sg
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), mul_comm]

theorem sgA (i : Fin d) (v : Fin d → K) :
    ∑ j, sg x i j * v j = v i - x i * ∑ j, x j * v j := by
  simp only [sg, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq, mem_univ,
    if_true, mul_sum, mul_assoc]

theorem sgB (j : Fin d) (v : Fin d → K) :
    ∑ i, v i * sg x i j = v j - (∑ i, v i * x i) * x j := by
  simp only [sg, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ,
    if_true, sum_mul, mul_assoc]

theorem sgC : ∑ i, sg x i i = (d : K) - ∑ i, x i * x i := by
  simp [sg, sum_sub_distrib]

theorem sgD (i : Fin d) :
    ∑ j, sg x i j * sg x i j = sg x i i - x i * (x i - (∑ k, x k * x k) * x i) := by
  rw [sgA]
  congr 2
  rw [show (∑ j, x j * sg x i j) = ∑ j, x j * sg x j i from
    sum_congr rfl (fun j _ => by rw [sg_symm])]
  exact sgB x i x

theorem sgE : ∑ i, ∑ j, sg x i j * sg x i j =
    (d : K) - 2 * (∑ k, x k * x k) + (∑ k, x k * x k) * (∑ k, x k * x k) := by
  simp only [sgD, sum_sub_distrib, sgC]
  have : ∑ i, x i * (x i - (∑ k, x k * x k) * x i) =
      (1 - ∑ k, x k * x k) * ∑ k, x k * x k := by
    rw [mul_sum]; exact sum_congr rfl (fun i _ => by ring)
  rw [this]; ring

end
end OMA.P330651

namespace OMA.P330651
open Finset OMA.S_mo_330651

section
variable {K : Type} [CommRing K] {d : ℕ} (x : Fin d → K)

theorem sgB' (j : Fin d) : ∑ i, sg x i j * x i = x j - (∑ i, x i * x i) * x j := by
  rw [← sgB]; exact sum_congr rfl (fun i _ => mul_comm _ _)

theorem itoG (half : K) (hh : half * 2 = 1) :
    ∑ i, 2 * x i * -(half * ((d : K) - 1) * x i) + ∑ i, ∑ j, sg x i j * sg x i j =
      (1 - ∑ i, x i * x i) * ((d : K) - ∑ i, x i * x i) := by
  rw [sgE]
  have : ∑ i, 2 * x i * -(half * ((d : K) - 1) * x i) =
      -(half * 2) * ((d : K) - 1) * ∑ i, x i * x i := by
    rw [mul_sum]; exact sum_congr rfl (fun i _ => by ring)
  rw [this]
  linear_combination (-((d : K) - 1) * ∑ i, x i * x i) * hh

theorem sqS : ∑ j, (x j - (∑ i, x i * x i) * x j) * (x j - (∑ i, x i * x i) * x j) =
    (1 - ∑ i, x i * x i) * (1 - ∑ i, x i * x i) * ∑ i, x i * x i := by
  rw [mul_sum]; exact sum_congr rfl (fun i _ => by ring)

theorem contrF (i j : Fin d) :
    ∑ k, sg x k j * -((if i = k then 1 else 0) * x j + (if j = k then 1 else 0) * x i) =
      -(sg x i j * x j + sg x j j * x i) := by
  simp only [mul_neg, mul_add, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    sum_neg_distrib, sum_add_distrib, sum_ite_eq, mem_univ, if_true]

theorem contrG (i : Fin d) :
    ∑ j, ∑ k, sg x k j * -((if i = k then 1 else 0) * x j + (if j = k then 1 else 0) * x i) =
      (2 * (∑ k, x k * x k) - d - 1) * x i := by
  simp only [contrF, sum_neg_distrib, sum_add_distrib, sgA, ← sum_mul, sgC]
  ring

end

theorem add_zero' {K : Type} (R : CommRingData K) (a : K) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]
theorem mul_one' {K : Type} (R : CommRingData K) (a : K) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]
theorem rdist {K : Type} (R : CommRingData K) (a b c : K) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
theorem negc {K : Type} (R : CommRingData K) (a : K) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]
theorem mul_zero' {K : Type} (R : CommRingData K) (a : K) : R.mul a R.zero = R.zero := by
  have h := R.left_distrib a R.zero R.zero
  rw [R.zero_add] at h
  have h2 := congrArg (fun t => R.add t (R.neg (R.mul a R.zero))) h
  simp only [R.add_neg, R.add_assoc, add_zero'] at h2
  exact h2.symm
theorem zero_mul' {K : Type} (R : CommRingData K) (a : K) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, mul_zero']

def inst {K : Type} (R : CommRingData K) : CommRing K where
  add := R.add
  zero := R.zero
  neg := R.neg
  mul := R.mul
  one := R.one
  sub := fun a b => R.add a (R.neg b)
  natCast := natK R
  natCast_zero := rfl
  natCast_succ := fun _ => rfl
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := add_zero' R
  add_comm := R.add_comm
  neg_add_cancel := negc R
  sub_eq_add_neg := fun _ _ => rfl
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := mul_one' R
  mul_comm := R.mul_comm
  left_distrib := R.left_distrib
  right_distrib := rdist R
  zero_mul := zero_mul' R
  mul_zero := mul_zero' R
  nsmul := fun n a => @nsmulRec K ⟨R.zero⟩ ⟨R.add⟩ n a
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := fun z a => @zsmulRec K ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (fun n a => @nsmulRec K ⟨R.zero⟩ ⟨R.add⟩ n a) z a
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  intCast := fun z => match z with
    | Int.ofNat n => natK R n
    | Int.negSucc n => R.neg (natK R (n + 1))
  intCast_ofNat := fun _ => rfl
  intCast_negSucc := fun _ => rfl

theorem rsum_eq {K : Type} (R : CommRingData K) {d : ℕ} (f : Fin d → K) :
    rsum R f = @Finset.sum (Fin d) K (inst R).toAddCommMonoid univ f := by
  induction d with
  | zero => rfl
  | succ n ih =>
    rw [@Fin.sum_univ_castSucc K (inst R).toAddCommMonoid, ← ih]; rfl

end OMA.P330651

open OMA.S_mo_330651 OMA.P330651 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_330651.main := by
  refine ⟨fun K R => ?_, fun K R => ?_, fun K R => ?_, fun K R => ?_⟩ <;>
  let _ : CommRing K := inst R <;>
  have hs : ∀ {d : ℕ} (f : Fin d → K), rsum R f = ∑ i, f i := fun f => rsum_eq R f <;>
  have ha : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl <;>
  have hm : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl <;>
  have hn : ∀ a : K, R.neg a = -a := fun _ => rfl <;>
  have hb : ∀ a b : K, rsub R a b = a - b := fun _ _ => rfl <;>
  have hk : ∀ n : ℕ, natK R n = (n : K) := fun _ => rfl <;>
  have h1 : R.one = (1 : K) := rfl <;>
  have h0 : R.zero = (0 : K) := rfl <;>
  have hd : ∀ {d : ℕ} (i j : Fin d), kdelta R i j = if i = j then 1 else 0 := fun _ _ => rfl <;>
  have hσ : ∀ {d : ℕ} (x : Fin d → K) (i j : Fin d), sigma R x i j = sg x i j :=
    fun _ _ _ => rfl
  · intro half d x hh
    simp only [itoGenNormSq, itoDrift, dot, hσ, hs, ha, hm, hn, hb, hk, h1, h0,
      Nat.cast_ofNat] at hh ⊢
    have hG := itoG x half hh
    refine ⟨fun j => ?_, sgE x, hG, ?_, fun hr => ⟨?_, fun j => ?_⟩⟩
    · simp only [mul_assoc, ← mul_sum, sgB]; ring
    · simp only [sgB', sqS]
      rw [hG]; ring
    · rw [hG, hr]; ring
    · simp only [mul_assoc, ← mul_sum, sgB, hr]; ring
  · intro half d x hh
    simp only [stratDrift, stratContr, itoDrift, dsigma, dot, hσ, hs, ha, hm, hn, hb, hk, h1,
      h0, hd, Nat.cast_ofNat] at hh ⊢
    have hD : ∀ i, -(half * ((d : K) - 1) * x i) - half * ∑ j, ∑ k, sg x k j *
        -((if i = k then 1 else 0) * x j + (if j = k then 1 else 0) * x i) =
        (1 - ∑ i, x i * x i) * x i := by
      intro i; rw [contrG]
      linear_combination (-(∑ k, x k * x k - 1) * x i) * hh
    have hT : ∑ i, x i * ((1 - ∑ i, x i * x i) * x i) =
        (1 - ∑ i, x i * x i) * ∑ i, x i * x i := by
      rw [mul_sum]; exact sum_congr rfl (fun i _ => by ring)
    refine ⟨fun i => contrG x i, hD, ?_, fun j => ?_, fun hr => ⟨?_, fun j => ?_⟩⟩
    · simp only [hD, hT]
    · rw [sgB]; ring
    · simp only [hD, hr, sub_self, zero_mul, mul_zero, sum_const_zero]
    · rw [sgB, hr]; ring
  · intro d x
    simp only [dot, hσ, hs, ha, hm, hb, hk, h1, h0]
    refine ⟨fun i j => sg_symm x i j, fun i j => ?_, fun i => ?_, fun v hv i => ?_, sgC x⟩
    · rw [sgA, sgB]; simp only [sg]; ring
    · rw [sgA]; ring
    · rw [sgA, hv]; ring
  · intro half hh hne
    dsimp only
    simp only [itoGenNormSq, stratDrift, stratContr, itoDrift, dsigma, dot, hσ, hs, ha, hm,
      hn, hb, hk, h1, h0, hd, Nat.cast_ofNat] at hh hne ⊢
    have he := itoG (fun i : Fin 2 => if (i : ℕ) = 0 then (1:K) else 0) half hh
    have h2 : (2:K) ≠ 0 := fun h => hne (by linear_combination -hh + half * h)
    simp only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, sg] at he ⊢
    norm_num at he ⊢
    exact ⟨he, h2⟩
