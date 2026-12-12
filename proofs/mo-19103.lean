import OMAStatements.S_mo_19103
import Mathlib

-- Problem: mo-19103
-- Upstream: https://mathoverflow.net/questions/19103
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Finset OMA.S_mo_19103
namespace OMA.Aux_mo_19103

variable {m : ℕ} {R : Type*} [CommRing R] (v φ : Fin m → R)
  (ω : Finset (Fin m) → R) (S : Finset (Fin m))

def flipAt (S : Finset (Fin m)) (i : Fin m) :=
  if i ∈ S then S.erase i else insert i S

lemma mem_flip (i j : Fin m) :
    j ∈ flipAt S i ↔ if j = i then j ∉ S else j ∈ S := by
  by_cases h : j = i <;> by_cases k : i ∈ S <;> simp [flipAt, h, k]

lemma twice (i : Fin m) : flipAt (flipAt S i) i = S := by
  ext j
  by_cases h : j = i <;> simp [mem_flip, h]

lemma commute (i j : Fin m) : flipAt (flipAt S i) j = flipAt (flipAt S j) i := by
  ext k
  by_cases h : k = i <;> by_cases g : k = j <;> simp only [mem_flip, h, g] <;> grind

def coef (S : Finset (Fin m)) (i : Fin m) :=
  (-1 : R) ^ (S.filter (· < i)).card * (if i ∈ S then v i else φ i)

lemma changeCoef {i j : Fin m} (h : i ≠ j) :
    coef v φ (flipAt S i) j =
      if i < j then -coef v φ S j else coef v φ S j := by
  unfold coef
  simp only [mem_flip, if_neg h.symm]
  by_cases k : i < j
  · rw [if_pos k]
    by_cases g : i ∈ S
    · have a := card_erase_add_one (show i ∈ S.filter (· < j) from mem_filter.mpr ⟨g,k⟩)
      simp only [flipAt, if_pos g, filter_erase]
      conv_rhs => rw [← a, pow_succ]
      ring
    · have a : i ∉ S.filter (· < j) := by simp [g]
      by_cases l : j ∈ S <;> simp [l, flipAt, g, filter_insert, k, card_insert_of_notMem a, pow_succ]
  · by_cases g : i ∈ S <;> simp [flipAt, g, filter_insert, filter_erase, k]

lemma expandOp : koszulOp v φ ω S = ∑ i, coef v φ S i * ω (flipAt S i) := by
  rw [← sum_add_sum_compl S]
  unfold koszulOp extWedge extContract
  congr 1
  · exact sum_congr rfl fun i hi => by simp [coef, flipAt, hi]
  · exact sum_congr (show univ \ S = Sᶜ by rfl) fun i hi => by
      have h := (mem_sdiff.mp hi).2
      simp [coef, flipAt, h]

lemma diagCoef (i : Fin m) : coef v φ S i * coef v φ (flipAt S i) i = φ i * v i := by
  have b : (-1 : R) ^ (S.filter (· < i)).card * (-1 : R) ^ (S.filter (· < i)).card = 1 := by
    rw [← mul_pow]
    simp
  by_cases g : i ∈ S <;>
    simp [coef, flipAt, g, filter_insert, filter_erase] <;>
    rw [mul_mul_mul_comm, b, one_mul]
  exact mul_comm _ _

lemma cancel (f : Fin m → Fin m → R) (h : ∀ i j, i ≠ j → f i j + f j i = 0) :
    ∑ i, ∑ j, f i j = ∑ i, f i i := by
  let F := fun p : Fin m × Fin m => f p.1 p.2
  change (∑ i, ∑ j, F (i,j)) = _
  rw [← Fintype.sum_prod_type, ← sum_filter_add_sum_filter_not univ (fun p => p.1 = p.2)]
  have z : ∑ p ∈ (univ : Finset (Fin m × Fin m)) with ¬ p.1 = p.2, F p = 0 := by
    apply sum_involution (fun p _ => p.swap)
    · exact fun p hp => h _ _ (mem_filter.mp hp).2
    · intro p hp _ he
      exact (mem_filter.mp hp).2 (congrArg Prod.snd he)
    · exact fun _ _ => rfl
    · intro p hp
      exact mem_filter.mpr ⟨mem_univ _, Ne.symm (mem_filter.mp hp).2⟩
  rw [z, add_zero, sum_filter, Fintype.sum_prod_type]
  simp [F]

lemma square : koszulOp v φ (koszulOp v φ ω) S = (∑ i, φ i * v i) * ω S := by
  simp only [expandOp, mul_sum]
  rw [cancel, sum_mul]
  · apply sum_congr rfl
    intro i _
    rw [twice, ← mul_assoc, diagCoef]
  · intro i j h
    rw [changeCoef v φ S h, changeCoef v φ S h.symm, commute S i j]
    rcases lt_or_gt_of_ne h with k | k
    · rw [if_pos k, if_neg (not_lt.mpr k.le)]
      ring
    · rw [if_neg (not_lt.mpr k.le), if_pos k]
      ring

lemma parity (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hne : a ≠ b)
    (h : ∀ T : Finset (Fin m), T.card % 2 = a → ω T = 0) (ht : S.card % 2 = b) :
    koszulOp v φ ω S = 0 := by
  rw [expandOp]
  apply sum_eq_zero
  intro i _
  apply mul_eq_zero_of_right
  apply h
  by_cases g : i ∈ S
  · rw [flipAt, if_pos g]
    have := card_erase_add_one g
    omega
  · rw [flipAt, if_neg g, card_insert_of_notMem g]
    omega

end OMA.Aux_mo_19103

open OMA.Aux_mo_19103

theorem OMA.solution : type_of% @OMA.S_mo_19103.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ r F a b hab hba n
    have hc (X : Matrix (Fin r) (Fin r) R) : (b * X * a) ^ n = b * X ^ n * a := by
      induction n with
      | zero => simp [hba]
      | succ n ih =>
        rw [pow_succ, ih, pow_succ]
        simp only [mul_assoc, ← mul_assoc a b, hab, one_mul]
    refine ⟨hc F, sub_eq_zero.mpr ?_⟩
    rw [show -(b * F * a) = b * (-F) * a by simp, hc, Matrix.trace_mul_comm,
      ← mul_assoc, hab, one_mul]
  · intro R _ r
    refine ⟨?_, ?_, ?_⟩
    · intro P S Q T
      simp [superTrace, blockMul, Matrix.trace_mul_comm P Q, Matrix.trace_mul_comm S T]
    · intro Q A P B
      simp [superTrace, blockMul, Matrix.trace_mul_comm P A, Matrix.trace_mul_comm B Q]
    · intro a b
      refine ⟨by simp [blockMul], ?_⟩
      rintro (_ | n) hn
      · omega
      simp only [superTrace]
      rw [pow_succ, ← mul_assoc, mul_pow_mul, Matrix.trace_mul_comm, ← mul_assoc,
        ← pow_succ', sub_self]
  · intro R _ m v φ ω
    refine ⟨?_, ?_, square v φ ω, ?_, ?_⟩
    · intro S
      have e : koszulOp v (0 : Fin m → R) ω = extWedge v ω := by
        funext T
        simp [koszulOp, extContract]
      simpa [e, koszulOp, extContract] using square v (0 : Fin m → R) ω S
    · intro S
      have e : koszulOp (0 : Fin m → R) φ ω = extContract φ ω := by
        funext T
        simp [koszulOp, extWedge]
      simpa [e, koszulOp, extWedge] using square (0 : Fin m → R) φ ω S
    · exact fun h S => parity v φ ω S 1 0 (by decide) (by decide) (by decide) h
    · exact fun h S => parity v φ ω S 0 1 (by decide) (by decide) (by decide) h
  · intro R _ m u
    have e : koszulCh u = ∏ i, (1 - u i) := by
      simp only [sub_eq_add_neg, prod_one_add, powerset_univ, koszulCh]
      apply sum_congr rfl
      intro S _
      simp [prod_neg]
    refine ⟨e, ?_⟩
    intro x t h
    simp only [e, h, prod_mul_distrib]
