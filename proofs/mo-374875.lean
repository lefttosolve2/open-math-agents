import OMAStatements.S_mo_374875
import Mathlib

-- Credit: @pankajarm

namespace OMA.X374875

open OMA.S_mo_374875

instance instRingAR (A : AssocRing) : Ring A.R where
  add := A.add
  zero := A.zero
  neg := A.neg
  mul := A.mul
  one := A.one
  sub a b := A.add a (A.neg b)
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero a := by show A.add a A.zero = a; rw [A.add_comm]; exact A.zero_add a
  add_comm := A.add_comm
  neg_add_cancel a := by show A.add (A.neg a) a = A.zero; rw [A.add_comm]; exact A.add_neg a
  mul_assoc := A.mul_assoc
  one_mul := A.one_mul
  mul_one := A.mul_one
  left_distrib := A.left_distrib
  right_distrib := A.right_distrib
  nsmul n x := rNatMul A n x
  zsmul z x := match z with
    | Int.ofNat n => rNatMul A n x
    | Int.negSucc n => A.neg (rNatMul A (n + 1) x)
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl
  zsmul_zero' := by intros; rfl
  zsmul_succ' := by intros; rfl
  zsmul_neg' := by intros; rfl
  zero_mul a := by
    show A.mul A.zero a = A.zero
    have h := A.right_distrib A.zero A.zero a
    rw [A.zero_add] at h
    have h2 := congrArg (fun x => A.add x (A.neg (A.mul A.zero a))) h
    simp only [A.add_neg, A.add_assoc] at h2
    rw [A.add_comm (A.mul A.zero a) A.zero, A.zero_add] at h2
    exact h2.symm
  mul_zero a := by
    show A.mul a A.zero = A.zero
    have h := A.left_distrib a A.zero A.zero
    rw [A.zero_add] at h
    have h2 := congrArg (fun x => A.add x (A.neg (A.mul a A.zero))) h
    simp only [A.add_neg, A.add_assoc] at h2
    rw [A.add_comm (A.mul a A.zero) A.zero, A.zero_add] at h2
    exact h2.symm


theorem add_eq (A : AssocRing) (a b : A.R) : A.add a b = a + b := rfl
theorem mul_eq (A : AssocRing) (a b : A.R) : A.mul a b = a * b := rfl
theorem zero_eq (A : AssocRing) : A.zero = 0 := rfl
theorem one_eq (A : AssocRing) : A.one = 1 := rfl
theorem sub_eq' (A : AssocRing) (a b : A.R) : rSub A a b = a - b := rfl

theorem natMul_eq (A : AssocRing) (n : ℕ) (x : A.R) : rNatMul A n x = (n : A.R) * x := by
  induction n with
  | zero => simp [rNatMul, zero_eq]
  | succ n ih => rw [rNatMul, ih, add_eq, Nat.cast_succ, add_mul, one_mul]

theorem finSum_eq (A : AssocRing) (r : ℕ) (f : Fin r → A.R) : rFinSum A r f = ∑ i, f i := by
  induction r with
  | zero => simp [rFinSum, zero_eq]
  | succ r ih => rw [rFinSum, ih, add_eq, Fin.sum_univ_castSucc]; rfl

theorem finIntSum_eq (r : ℕ) (f : Fin r → ℤ) : finIntSum r f = ∑ i, f i := by
  induction r with
  | zero => simp [finIntSum]
  | succ r ih => rw [finIntSum, ih, Fin.sum_univ_castSucc]; rfl

theorem finNatSum_eq (r : ℕ) (f : Fin r → ℕ) : finNatSum r f = ∑ i, f i := by
  induction r with
  | zero => simp [finNatSum]
  | succ r ih => rw [finNatSum, ih, Fin.sum_univ_castSucc]; rfl

theorem part2 : Part2 := by
  intro A m n e hsum hminor
  simp only [finSum_eq, natMul_eq, mul_eq, sub_eq', zero_eq, one_eq, mul_one] at *
  have key : ∀ a b : Fin (m + 1), e a b * e b a =
      e b b * e a a + e a a - (if b = a then e b a else 0) := by
    intro a b
    have := hminor a b b a
    simp only [if_true] at this
    rw [sub_eq_iff_eq_add'] at this
    rw [this]; abel
  simp only [key, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hsum,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Finset.mul_sum, nsmul_eq_mul]
  rw [sub_eq_iff_eq_add]
  norm_cast
  ring_nf

theorem part3 : Part3 := by
  intro A n e00 e01 e10 e11 hc hcomm hs
  simp only [natMul_eq, mul_eq, sub_eq', add_eq, one_eq, mul_one] at *
  have h00 : e00 = (n : A.R) - e11 := by rw [← hs]; abel
  have hef : e01 * e10 = e10 * e01 + e00 - e11 := by
    have := hcomm
    rw [sub_eq_iff_eq_add'] at this
    rw [this]; abel
  rw [hef, h00]
  have hN : e11 * (n : A.R) = (n : A.R) * e11 := (Nat.cast_commute n e11).symm
  push_cast
  simp only [mul_add, add_mul, mul_sub, sub_mul, hN]
  noncomm_ring

theorem part4 : Part4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro r x ξ i j k l
    simp only [symMat]; ring
  · intro r x ξ a b
    simp only [symMat, finIntSum_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  · intro r x ξ h a b
    have := (finIntSum_eq r _).symm ▸ h
    simp only [symMat, finIntSum_eq] at *
    calc ∑ p, x a * ξ p * (x p * ξ b) = (∑ p, x p * ξ p) * (x a * ξ b) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => by ring
      _ = 0 := by rw [h, zero_mul]


def shift {r : ℕ} (α : Fin r → ℕ) (v : Fin r → ℤ) : Fin r → ℕ := fun p => (α p + v p).toNat

def vec {r : ℕ} (i j : Fin r) : Fin r → ℤ := fun p => (if p = j then 1 else 0) - (if p = i then 1 else 0)

theorem vec_apply {r : ℕ} (i j p : Fin r) :
    vec i j p = (if p = j then 1 else 0) - (if p = i then 1 else 0) := rfl

theorem shift_zero {r : ℕ} (α : Fin r → ℕ) : shift α 0 = α := by
  funext p; simp [shift]

theorem eo {r : ℕ} (i j : Fin r) (f : (Fin r → ℕ) → ℤ) (α : Fin r → ℕ) :
    eulerOp i j f α = if α i = 0 then 0 else
      ((α j : ℤ) + 1 - (if j = i then 1 else 0)) * f (shift α (vec i j)) := by
  unfold eulerOp
  split_ifs with h h2
  · rfl
  · congr 1
    · subst h2; simp [decAt]; omega
    · congr 1; funext p; simp only [shift, vec, incAt, decAt]
      split_ifs <;> subst_vars <;> omega
  · congr 1
    · simp [decAt, h2]
    · congr 1; funext p; simp only [shift, vec, incAt, decAt]
      split_ifs <;> subst_vars <;> omega

theorem eo0 {r : ℕ} (i j : Fin r) (f : (Fin r → ℕ) → ℤ) (α : Fin r → ℕ) :
    eulerOp i j f α = if (α i : ℤ) + (0 : Fin r → ℤ) i = 0 then 0 else
      ((α j : ℤ) + (0 : Fin r → ℤ) j + 1 - (if j = i then 1 else 0)) *
        f (shift α ((0 : Fin r → ℤ) + vec i j)) := by
  rw [eo]; simp

theorem valid {r : ℕ} (α : Fin r → ℕ) (i j : Fin r) (h : α i ≠ 0) :
    ∀ p, 0 ≤ (α p : ℤ) + vec i j p := by
  intro p; simp only [vec]; split_ifs <;> subst_vars <;> omega

theorem eo_shift {r : ℕ} (i j : Fin r) (f : (Fin r → ℕ) → ℤ) (α : Fin r → ℕ) (v : Fin r → ℤ)
    (hv : ∀ p, 0 ≤ (α p : ℤ) + v p) :
    eulerOp i j f (shift α v) = if (α i : ℤ) + v i = 0 then 0 else
      ((α j : ℤ) + v j + 1 - (if j = i then 1 else 0)) * f (shift α (v + vec i j)) := by
  rw [eo]
  have e1 : shift α v i = 0 ↔ (α i : ℤ) + v i = 0 := by
    simp only [shift]; have := hv i; omega
  have e2 : ((shift α v j : ℕ) : ℤ) = (α j : ℤ) + v j := by
    simp only [shift]; exact Int.toNat_of_nonneg (hv j)
  have e3 : shift (shift α v) (vec i j) = shift α (v + vec i j) := by
    funext p; simp only [shift, Pi.add_apply]
    rw [Int.toNat_of_nonneg (hv p), add_assoc]
  simp only [e1, e2, e3]

theorem vec_trans {r : ℕ} (a b d : Fin r) : vec a b + vec b d = vec a d := by
  funext p; simp only [vec, Pi.add_apply]; ring

theorem vec_trans' {r : ℕ} (a b d : Fin r) : vec b d + vec a b = vec a d := by
  rw [add_comm, vec_trans]

theorem vec_self {r : ℕ} (a : Fin r) : vec a a = 0 := by
  funext p; simp [vec]

theorem vec_swap {r : ℕ} (i j k l : Fin r) : vec k i + vec l j = vec l i + vec k j := by
  funext p; simp only [vec, Pi.add_apply]; ring

theorem cz1 (n : ℕ) : ((n : ℤ) + 1 = 0) ↔ False := iff_false_intro (by omega)
theorem cz2 (n : ℕ) : ((n : ℤ) + -1 = 0) ↔ n = 1 := by constructor <;> intro h <;> omega
theorem cz3 (n : ℕ) : ((n : ℤ) - 1 = 0) ↔ n = 1 := by constructor <;> intro h <;> omega
theorem cz4 (n : ℕ) : ((n : ℤ) + 2 = 0) ↔ False := iff_false_intro (by omega)
theorem cz5 (n : ℕ) : ((n : ℤ) + 1 + 1 = 0) ↔ False := iff_false_intro (by omega)
theorem cz6 (n : ℕ) : (0 = (n : ℤ) + 1) ↔ False := iff_false_intro (by omega)
theorem cz7 (n : ℕ) : (0 = (n : ℤ) + -1) ↔ n = 1 := by constructor <;> intro h <;> omega
theorem cz8 (n : ℕ) : (0 = (n : ℤ) - 1) ↔ n = 1 := by constructor <;> intro h <;> omega
theorem cz9 (n : ℕ) : (0 = (n : ℤ) + 2) ↔ False := iff_false_intro (by omega)
theorem cz10 (n : ℕ) : (0 = (n : ℤ) + 1 + 1) ↔ False := iff_false_intro (by omega)

theorem p1a (r : ℕ) (a b c d : Fin r) (f : (Fin r → ℕ) → ℤ) (α : Fin r → ℕ) :
    eulerOp a b (eulerOp c d f) α - eulerOp c d (eulerOp a b f) α =
      (if b = c then eulerOp a d f α else 0) - (if a = d then eulerOp c b f α else 0) := by
  rw [eo a b (eulerOp c d f), eo c d (eulerOp a b f)]
  by_cases ha : α a = 0 <;> by_cases hc : α c = 0
  · simp [eo, ha, hc]
  · rw [eo_shift _ _ _ _ _ (valid α c d hc)]
    simp only [ha, hc, if_true, if_false, eo, Nat.cast_zero, zero_add]
    by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases had : a = d <;>
      by_cases hbc : b = c <;> by_cases hbd : b = d <;> by_cases hcd : c = d <;> subst_vars <;>
      simp_all [vec_apply, vec_self, vec_trans, vec_trans', eq_comm, cz1, cz2, cz3, cz4, cz5, cz6, cz7, cz8, cz9, cz10] <;>
      (try split_ifs) <;> (try simp_all [cz1, cz2, cz3, cz4, cz5, cz6, cz7, cz8, cz9, cz10]) <;> (try ring_nf)
  · rw [eo_shift _ _ _ _ _ (valid α a b ha)]
    simp only [ha, hc, if_true, if_false, eo, Nat.cast_zero, zero_add]
    by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases had : a = d <;>
      by_cases hbc : b = c <;> by_cases hbd : b = d <;> by_cases hcd : c = d <;> subst_vars <;>
      simp_all [vec_apply, vec_self, vec_trans, vec_trans', eq_comm, cz1, cz2, cz3, cz4, cz5, cz6, cz7, cz8, cz9, cz10] <;>
      (try split_ifs) <;> (try simp_all [cz1, cz2, cz3, cz4, cz5, cz6, cz7, cz8, cz9, cz10]) <;> (try ring_nf)
  · rw [eo_shift _ _ _ _ _ (valid α a b ha), eo_shift _ _ _ _ _ (valid α c d hc),
      add_comm (vec c d) (vec a b)]
    simp only [ha, hc, if_true, if_false, eo, Nat.cast_zero, zero_add]
    by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases had : a = d <;>
      by_cases hbc : b = c <;> by_cases hbd : b = d <;> by_cases hcd : c = d <;> subst_vars <;>
      simp_all [vec_apply, vec_self, vec_trans, vec_trans', eq_comm, cz1, cz2, cz3, cz4, cz5, cz6, cz7, cz8, cz9, cz10] <;>
      (try split_ifs) <;> (try simp_all [cz1, cz2, cz3, cz4, cz5, cz6, cz7, cz8, cz9, cz10]) <;> (try ring_nf)

theorem p1b (r : ℕ) (i j k l : Fin r) (f : (Fin r → ℕ) → ℤ) (α : Fin r → ℕ) :
    eulerOp k i (eulerOp l j f) α - eulerOp l i (eulerOp k j f) α -
      (if i = l then eulerOp k j f α else 0) + (if i = k then eulerOp l j f α else 0) = 0 := by
  rw [eo k i (eulerOp l j f), eo l i (eulerOp k j f)]
  by_cases ha : α k = 0 <;> by_cases hc : α l = 0
  · simp [eo, ha, hc]
  · rw [eo_shift _ _ _ _ _ (valid α l i hc)]
    simp only [ha, hc, if_true, if_false, eo, Nat.cast_zero, zero_add]
    by_cases hab : i = j <;> by_cases hac : i = k <;> by_cases had : i = l <;>
      by_cases hbc : j = k <;> by_cases hbd : j = l <;> by_cases hcd : k = l <;> subst_vars <;>
      simp_all [vec_apply, vec_self, vec_trans, vec_trans', eq_comm, cz1, cz2, cz3, cz4, cz5, cz6, cz7, cz8, cz9, cz10] <;>
      (try split_ifs) <;> (try simp_all [cz1, cz2, cz3, cz4, cz5, cz6, cz7, cz8, cz9, cz10]) <;> (try ring_nf)
  · rw [eo_shift _ _ _ _ _ (valid α k i ha)]
    simp only [ha, hc, if_true, if_false, eo, Nat.cast_zero, zero_add]
    by_cases hab : i = j <;> by_cases hac : i = k <;> by_cases had : i = l <;>
      by_cases hbc : j = k <;> by_cases hbd : j = l <;> by_cases hcd : k = l <;> subst_vars <;>
      simp_all [vec_apply, vec_self, vec_trans, vec_trans', eq_comm, cz1, cz2, cz3, cz4, cz5, cz6, cz7, cz8, cz9, cz10] <;>
      (try split_ifs) <;> (try simp_all [cz1, cz2, cz3, cz4, cz5, cz6, cz7, cz8, cz9, cz10]) <;> (try ring_nf)
  · rw [eo_shift _ _ _ _ _ (valid α k i ha), eo_shift _ _ _ _ _ (valid α l i hc), vec_swap i j k l]
    simp only [ha, hc, if_true, if_false, eo, Nat.cast_zero, zero_add]
    by_cases hab : i = j <;> by_cases hac : i = k <;> by_cases had : i = l <;>
      by_cases hbc : j = k <;> by_cases hbd : j = l <;> by_cases hcd : k = l <;> subst_vars <;>
      simp_all [vec_apply, vec_self, vec_trans, vec_trans', eq_comm, cz1, cz2, cz3, cz4, cz5, cz6, cz7, cz8, cz9, cz10] <;>
      (try split_ifs) <;> (try simp_all [cz1, cz2, cz3, cz4, cz5, cz6, cz7, cz8, cz9, cz10]) <;> (try ring_nf)

theorem p1c (r : ℕ) (f : (Fin r → ℕ) → ℤ) (α : Fin r → ℕ) :
    finIntSum r (fun p => eulerOp p p f α) = (finNatSum r α : Int) * f α := by
  rw [finIntSum_eq, finNatSum_eq]
  have h : ∀ p, eulerOp p p f α = (α p : ℤ) * f α := by
    intro p
    rw [eo, vec_self, shift_zero]
    simp only [if_true]
    split_ifs with h
    · rw [h]; simp
    · simp
  simp only [h, ← Finset.sum_mul]
  push_cast
  rfl

theorem sum_shift {r : ℕ} (α : Fin r → ℕ) (i j : Fin r) (h : α i ≠ 0) :
    finNatSum r (shift α (vec i j)) = finNatSum r α := by
  rw [finNatSum_eq, finNatSum_eq]
  have e : ∀ p, ((shift α (vec i j) p : ℕ) : ℤ) = (α p : ℤ) + vec i j p := by
    intro p; simp only [shift]; exact Int.toNat_of_nonneg (valid α i j h p)
  have : ((∑ p, shift α (vec i j) p : ℕ) : ℤ) = ((∑ p, α p : ℕ) : ℤ) := by
    push_cast
    simp only [e, Finset.sum_add_distrib, vec_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, sub_self, add_zero]
  exact_mod_cast this

theorem p1d (r n : ℕ) (i j : Fin r) (f : (Fin r → ℕ) → ℤ) (hf : IsHomogDeg r n f) :
    IsHomogDeg r n (eulerOp i j f) := by
  intro α hα
  rw [eo]
  by_cases h : α i = 0
  · rw [if_pos h]
  · rw [if_neg h, hf _ (by rw [sum_shift α i j h]; exact hα), mul_zero]

theorem part1 : Part1 :=
  ⟨p1a, p1b, p1c, p1d⟩

end OMA.X374875

theorem OMA.solution : type_of% @OMA.S_mo_374875.main :=
  ⟨OMA.X374875.part1, OMA.X374875.part2, OMA.X374875.part3, OMA.X374875.part4⟩
