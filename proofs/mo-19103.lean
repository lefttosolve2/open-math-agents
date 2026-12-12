import OMAStatements.S_mo_19103
import Mathlib
-- Credit: @pankajarm

open Finset

namespace OMA.X19103

variable {R : Type*} [CommRing R]

theorem conj_pow {r : ℕ} (F a ai : Matrix (Fin r) (Fin r) R) (h1 : a * ai = 1) (h2 : ai * a = 1) (n : ℕ) :
    (ai * F * a) ^ n = ai * F ^ n * a := by
  induction n with
  | zero => simp [h2]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc ai * F ^ k * a * (ai * F * a) = ai * F ^ k * (a * ai) * F * a := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem neg_pow_cancel (e1 e2 : ℕ) (h : e1 + 1 = e2 ∨ e2 + 1 = e1) :
    (-1 : R) ^ e1 + (-1) ^ e2 = 0 := by
  rcases h with h | h
  · subst h; rw [pow_succ]; ring
  · subst h; rw [pow_succ]; ring

theorem card_erase_lt {m : ℕ} (S : Finset (Fin m)) (i j : Fin m) (hi : i ∈ S) :
    ((S.erase i).filter (· < j)).card + (if i < j then 1 else 0) = (S.filter (· < j)).card := by
  rw [Finset.filter_erase]
  split_ifs with h
  · rw [Finset.card_erase_of_mem (by simp [hi, h])]
    have : 0 < (S.filter (· < j)).card := Finset.card_pos.mpr ⟨i, by simp [hi, h]⟩
    omega
  · rw [Finset.erase_eq_of_notMem (by simp [h])]; simp

theorem card_insert_lt {m : ℕ} (S : Finset (Fin m)) (i j : Fin m) (hi : i ∉ S) :
    ((insert i S).filter (· < j)).card = (S.filter (· < j)).card + (if i < j then 1 else 0) := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hi])]
  · simp

theorem card_erase_self {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    ((S.erase i).filter (· < i)).card = (S.filter (· < i)).card := by
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)]

theorem card_insert_self {m : ℕ} (S : Finset (Fin m)) (i : Fin m) (hi : i ∉ S) :
    ((insert i S).filter (· < i)).card = (S.filter (· < i)).card := by
  have := card_insert_lt S i i hi; simpa using this

theorem sum_erase_ite {ι : Type*} [DecidableEq ι] (S : Finset ι) (i : ι) (g : ι → R) :
    ∑ j ∈ S.erase i, g j = ∑ j ∈ S, if j = i then 0 else g j := by
  rw [← Finset.filter_ne', Finset.sum_filter]
  exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp_all)

theorem wedge_sq {m : ℕ} (v : Fin m → R) (ω : Finset (Fin m) → R) (S : Finset (Fin m)) :
    OMA.S_mo_19103.extWedge v (OMA.S_mo_19103.extWedge v ω) S = 0 := by
  unfold OMA.S_mo_19103.extWedge
  set f : Fin m × Fin m → R := fun x => if x.1 = x.2 then 0 else
    (-1 : R) ^ ((S.filter (· < x.1)).card + ((S.erase x.1).filter (· < x.2)).card) *
      (v x.1 * v x.2 * ω ((S.erase x.1).erase x.2)) with hf
  have h1 : ∀ i ∈ S, (-1 : R) ^ (S.filter (· < i)).card * v i *
      ∑ j ∈ S.erase i, (-1 : R) ^ ((S.erase i).filter (· < j)).card * v j * ω ((S.erase i).erase j)
      = ∑ j ∈ S, f (i, j) := by
    intro i _
    rw [Finset.mul_sum, sum_erase_ite]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hf]
    by_cases hji : j = i
    · simp [hji]
    · rw [if_neg hji, if_neg (Ne.symm hji), pow_add]; ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_product']
  refine Finset.sum_involution (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_product] at hx
    obtain ⟨a, b⟩ := x
    simp only [hf]
    by_cases hab : a = b
    · simp [hab]
    rw [if_neg hab, if_neg (Ne.symm hab), Finset.erase_right_comm (a := a)]
    have e1 := card_erase_lt S a b hx.1
    have e2 := card_erase_lt S b a hx.2
    have hc := neg_pow_cancel (R := R) ((S.filter (· < a)).card + ((S.erase a).filter (· < b)).card)
      ((S.filter (· < b)).card + ((S.erase b).filter (· < a)).card) (by
        rcases lt_or_gt_of_ne hab with h | h
        · simp [h, not_lt.mpr h.le] at e1 e2; omega
        · simp [h, not_lt.mpr h.le] at e1 e2; omega)
    linear_combination (v a * v b * ω ((S.erase b).erase a)) * hc
  · intro x _ hx
    obtain ⟨a, b⟩ := x
    intro h
    simp only [Prod.mk.injEq] at h
    simp [hf, h.1] at hx
  · intro x hx; simp only [Finset.mem_product] at hx ⊢; exact ⟨hx.2, hx.1⟩
  · intro x _; rfl

theorem contract_sq {m : ℕ} (φ : Fin m → R) (ω : Finset (Fin m) → R) (S : Finset (Fin m)) :
    OMA.S_mo_19103.extContract φ (OMA.S_mo_19103.extContract φ ω) S = 0 := by
  unfold OMA.S_mo_19103.extContract
  set U := (Finset.univ : Finset (Fin m)) \ S with hU
  set f : Fin m × Fin m → R := fun x => if x.1 = x.2 then 0 else
    (-1 : R) ^ ((S.filter (· < x.1)).card + ((insert x.1 S).filter (· < x.2)).card) *
      (φ x.1 * φ x.2 * ω (insert x.2 (insert x.1 S))) with hf
  have h1 : ∀ i ∈ U, (-1 : R) ^ (S.filter (· < i)).card * φ i *
      ∑ j ∈ Finset.univ \ insert i S, (-1 : R) ^ ((insert i S).filter (· < j)).card * φ j *
        ω (insert j (insert i S))
      = ∑ j ∈ U, f (i, j) := by
    intro i _
    rw [Finset.mul_sum, Finset.sdiff_insert, sum_erase_ite]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hf]
    by_cases hji : j = i
    · simp [hji]
    · rw [if_neg hji, if_neg (Ne.symm hji), pow_add]; ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_product']
  refine Finset.sum_involution (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_product] at hx
    obtain ⟨a, b⟩ := x
    simp only [hf]
    by_cases hab : a = b
    · simp [hab]
    rw [if_neg hab, if_neg (Ne.symm hab), Finset.insert_comm b a]
    have ha : a ∉ S := (Finset.mem_sdiff.mp hx.1).2
    have hb : b ∉ S := (Finset.mem_sdiff.mp hx.2).2
    have e1 := card_insert_lt S a b ha
    have e2 := card_insert_lt S b a hb
    have hc := neg_pow_cancel (R := R) ((S.filter (· < a)).card + ((insert a S).filter (· < b)).card)
      ((S.filter (· < b)).card + ((insert b S).filter (· < a)).card) (by
        rcases lt_or_gt_of_ne hab with h | h
        · simp [h, not_lt.mpr h.le] at e1 e2; omega
        · simp [h, not_lt.mpr h.le] at e1 e2; omega)
    linear_combination (φ a * φ b * ω (insert a (insert b S))) * hc
  · intro x _ hx
    obtain ⟨a, b⟩ := x
    intro h
    simp only [Prod.mk.injEq] at h
    simp [hf, h.1] at hx
  · intro x hx; simp only [Finset.mem_product] at hx ⊢; exact ⟨hx.2, hx.1⟩
  · intro x _; rfl


theorem wedge_add {m : ℕ} (v : Fin m → R) (ω₁ ω₂ : Finset (Fin m) → R) (S : Finset (Fin m)) :
    OMA.S_mo_19103.extWedge v (ω₁ + ω₂) S =
      OMA.S_mo_19103.extWedge v ω₁ S + OMA.S_mo_19103.extWedge v ω₂ S := by
  unfold OMA.S_mo_19103.extWedge
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.add_apply]; ring)

theorem contract_add {m : ℕ} (φ : Fin m → R) (ω₁ ω₂ : Finset (Fin m) → R) (S : Finset (Fin m)) :
    OMA.S_mo_19103.extContract φ (ω₁ + ω₂) S =
      OMA.S_mo_19103.extContract φ ω₁ S + OMA.S_mo_19103.extContract φ ω₂ S := by
  unfold OMA.S_mo_19103.extContract
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.add_apply]; ring)

theorem cliff {m : ℕ} (v φ : Fin m → R) (ω : Finset (Fin m) → R) (S : Finset (Fin m)) :
    OMA.S_mo_19103.extWedge v (OMA.S_mo_19103.extContract φ ω) S +
      OMA.S_mo_19103.extContract φ (OMA.S_mo_19103.extWedge v ω) S =
      (∑ i : Fin m, φ i * v i) * ω S := by
  unfold OMA.S_mo_19103.extWedge OMA.S_mo_19103.extContract
  set U := (Finset.univ : Finset (Fin m)) \ S with hU
  have hA : ∀ i ∈ S, (-1 : R) ^ (S.filter (· < i)).card * v i *
      ∑ j ∈ Finset.univ \ S.erase i, (-1 : R) ^ ((S.erase i).filter (· < j)).card * φ j *
        ω (insert j (S.erase i))
      = φ i * v i * ω S + ∑ j ∈ U, (-1 : R) ^ (S.filter (· < i)).card * v i *
        ((-1 : R) ^ ((S.erase i).filter (· < j)).card * φ j * ω (insert j (S.erase i))) := by
    intro i hi
    rw [Finset.sdiff_erase (Finset.mem_univ i), Finset.sum_insert (by simp [hi]), mul_add, Finset.mul_sum,
      card_erase_self, Finset.insert_erase hi]
    congr 1
    have : ((-1 : R) ^ (S.filter (· < i)).card) * (-1) ^ (S.filter (· < i)).card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    linear_combination (φ i * v i * ω S) * this
  have hB : ∀ j ∈ U, (-1 : R) ^ (S.filter (· < j)).card * φ j *
      ∑ i ∈ insert j S, (-1 : R) ^ ((insert j S).filter (· < i)).card * v i *
        ω ((insert j S).erase i)
      = φ j * v j * ω S + ∑ i ∈ S, (-1 : R) ^ (S.filter (· < j)).card * φ j *
        ((-1 : R) ^ ((insert j S).filter (· < i)).card * v i * ω ((insert j S).erase i)) := by
    intro j hj
    have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
    rw [Finset.sum_insert hjS, mul_add, Finset.mul_sum, card_insert_self S j hjS,
      Finset.erase_insert hjS]
    congr 1
    have : ((-1 : R) ^ (S.filter (· < j)).card) * (-1) ^ (S.filter (· < j)).card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    linear_combination (φ j * v j * ω S) * this
  rw [Finset.sum_congr rfl hA, Finset.sum_congr rfl hB, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_comm (s := U) (t := S)]
  have hoff : ∑ i ∈ S, ∑ j ∈ U, (-1 : R) ^ (S.filter (· < i)).card * v i *
        ((-1 : R) ^ ((S.erase i).filter (· < j)).card * φ j * ω (insert j (S.erase i))) +
      ∑ i ∈ S, ∑ j ∈ U, (-1 : R) ^ (S.filter (· < j)).card * φ j *
        ((-1 : R) ^ ((insert j S).filter (· < i)).card * v i * ω ((insert j S).erase i)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
    have hij : i ≠ j := fun h => hjS (h ▸ hi)
    rw [Finset.erase_insert_of_ne (Ne.symm hij)]
    have e1 := card_erase_lt S i j hi
    have e2 := card_insert_lt S j i hjS
    have hc := neg_pow_cancel (R := R) ((S.filter (· < i)).card + ((S.erase i).filter (· < j)).card)
      ((S.filter (· < j)).card + ((insert j S).filter (· < i)).card) (by
        rcases lt_or_gt_of_ne hij with h | h
        · simp [h, not_lt.mpr h.le] at e1 e2; omega
        · simp [h, not_lt.mpr h.le] at e1 e2; omega)
    rw [pow_add, pow_add] at hc
    linear_combination (v i * φ j * ω (insert j (S.erase i))) * hc
  have hdiag : ∑ i ∈ S, φ i * v i * ω S + ∑ j ∈ U, φ j * v j * ω S =
      (∑ i : Fin m, φ i * v i) * ω S := by
    rw [Finset.sum_mul, add_comm, hU, Finset.sum_sdiff (Finset.subset_univ S)]
  linear_combination hoff + hdiag

theorem parity {m : ℕ} (v φ : Fin m → R) (ω : Finset (Fin m) → R) (e : ℕ)
    (hω : ∀ T : Finset (Fin m), T.card % 2 = e → ω T = 0) (T : Finset (Fin m))
    (hT : (T.card + 1) % 2 = e) : OMA.S_mo_19103.koszulOp v φ ω T = 0 := by
  unfold OMA.S_mo_19103.koszulOp OMA.S_mo_19103.extWedge OMA.S_mo_19103.extContract
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
  · intro i hi
    have hiT : i ∉ T := (Finset.mem_sdiff.mp hi).2
    rw [hω _ (by rw [Finset.card_insert_of_notMem hiT]; exact hT), mul_zero]
  · intro i hi
    have := Finset.card_erase_of_mem hi
    have hp : 0 < T.card := Finset.card_pos.mpr ⟨i, hi⟩
    rw [hω _ (by rw [this]; omega), mul_zero]

theorem ch_eq {m : ℕ} (u : Fin m → R) : OMA.S_mo_19103.koszulCh u = ∏ i : Fin m, (1 - u i) := by
  unfold OMA.S_mo_19103.koszulCh
  have : ∀ i : Fin m, (1 - u i) = (-u i) + 1 := fun i => by ring
  simp only [this]
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg]

end OMA.X19103

theorem OMA.solution : type_of% @OMA.S_mo_19103.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ r F a ai h1 h2 n
    refine ⟨OMA.X19103.conj_pow F a ai h1 h2 n, ?_⟩
    have : -(ai * F * a) = ai * (-F) * a := by simp
    rw [this, OMA.X19103.conj_pow (-F) a ai h1 h2 n, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1,
      Matrix.one_mul, sub_self]
  · intro R _ r
    refine ⟨?_, ?_, ?_⟩
    · intro P₁ S₁ P₂ S₂
      simp only [OMA.S_mo_19103.superTrace, OMA.S_mo_19103.blockMul, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add]
      rw [Matrix.trace_mul_comm P₁, Matrix.trace_mul_comm S₁]; ring
    · intro Q₁ R₁ Q₂ R₂
      simp only [OMA.S_mo_19103.superTrace, OMA.S_mo_19103.blockMul, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add]
      rw [Matrix.trace_mul_comm Q₂, Matrix.trace_mul_comm R₂]; ring
    · intro a b
      refine ⟨?_, ?_⟩
      · simp [OMA.S_mo_19103.blockMul]
      · intro n hn
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        have hp : ∀ k : ℕ, (b * a) ^ (k + 1) = b * (a * b) ^ k * a := by
          intro k
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]
        simp only [OMA.S_mo_19103.superTrace]
        rw [hp, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ', sub_self]
  · intro R _ m v φ ω
    refine ⟨OMA.X19103.wedge_sq v ω, OMA.X19103.contract_sq φ ω, ?_, ?_, ?_⟩
    · intro S
      have e1 : OMA.S_mo_19103.koszulOp v φ ω =
          OMA.S_mo_19103.extWedge v ω + OMA.S_mo_19103.extContract φ ω := rfl
      show OMA.S_mo_19103.extWedge v (OMA.S_mo_19103.koszulOp v φ ω) S +
        OMA.S_mo_19103.extContract φ (OMA.S_mo_19103.koszulOp v φ ω) S = _
      rw [e1, OMA.X19103.wedge_add, OMA.X19103.contract_add, OMA.X19103.wedge_sq,
        OMA.X19103.contract_sq, ← OMA.X19103.cliff v φ ω S]
      ring
    · intro h T hT
      exact OMA.X19103.parity v φ ω 1 h T (by omega)
    · intro h T hT
      exact OMA.X19103.parity v φ ω 0 h T (by omega)
  · intro R _ m u
    refine ⟨OMA.X19103.ch_eq u, fun x t h => ?_⟩
    rw [OMA.X19103.ch_eq, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => h i)
