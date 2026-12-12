import OMAStatements.S_mo_71029
import Mathlib.Tactic.Ring

open OMA.S_mo_71029 AddMonoidAlgebra

private lemma dX_zero {K : Type*} [Field K] :
    dX (0 : AddMonoidAlgebra K (ℚ × ℚ)) = 0 := by
  simp only [dX, coeff_zero, Finsupp.sum_zero_index]

private lemma dY_zero {K : Type*} [Field K] :
    dY (0 : AddMonoidAlgebra K (ℚ × ℚ)) = 0 := by
  simp only [dY, coeff_zero, Finsupp.sum_zero_index]

private lemma dX_add {K : Type*} [Field K] (F G : AddMonoidAlgebra K (ℚ × ℚ)) :
    dX (F + G) = dX F + dX G := by
  simp only [dX, coeff_add]
  refine Finsupp.sum_add_index' ?_ ?_
  · intro e; simp only [mul_zero, single_zero]
  · intro e c₁ c₂; simp only [mul_add, single_add]

private lemma dY_add {K : Type*} [Field K] (F G : AddMonoidAlgebra K (ℚ × ℚ)) :
    dY (F + G) = dY F + dY G := by
  simp only [dY, coeff_add]
  refine Finsupp.sum_add_index' ?_ ?_
  · intro e; simp only [mul_zero, single_zero]
  · intro e c₁ c₂; simp only [mul_add, single_add]

private lemma dX_neg {K : Type*} [Field K] (F : AddMonoidAlgebra K (ℚ × ℚ)) :
    dX (-F) = -dX F := by
  apply eq_neg_of_add_eq_zero_left
  rw [← dX_add, neg_add_cancel, dX_zero]

private lemma dY_neg {K : Type*} [Field K] (F : AddMonoidAlgebra K (ℚ × ℚ)) :
    dY (-F) = -dY F := by
  apply eq_neg_of_add_eq_zero_left
  rw [← dY_add, neg_add_cancel, dY_zero]

private lemma dX_sub {K : Type*} [Field K] (F G : AddMonoidAlgebra K (ℚ × ℚ)) :
    dX (F - G) = dX F - dX G := by
  rw [sub_eq_add_neg, dX_add, dX_neg, ← sub_eq_add_neg]

private lemma dY_sub {K : Type*} [Field K] (F G : AddMonoidAlgebra K (ℚ × ℚ)) :
    dY (F - G) = dY F - dY G := by
  rw [sub_eq_add_neg, dY_add, dY_neg, ← sub_eq_add_neg]

private lemma dX_single {K : Type*} [Field K] (e : ℚ × ℚ) (c : K) :
    dX (single e c) = single (e.1 - 1, e.2) ((e.1 : K) * c) := by
  simp only [dX, coeff_single]
  refine Finsupp.sum_single_index ?_
  simp only [mul_zero, single_zero]

private lemma dY_single {K : Type*} [Field K] (e : ℚ × ℚ) (c : K) :
    dY (single e c) = single (e.1, e.2 - 1) ((e.2 : K) * c) := by
  simp only [dY, coeff_single]
  refine Finsupp.sum_single_index ?_
  simp only [mul_zero, single_zero]

private lemma dX_smul {K : Type*} [Field K] (a : K) (F : AddMonoidAlgebra K (ℚ × ℚ)) :
    dX (a • F) = a • dX F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp only [smul_zero, dX_zero]
  | add F₁ F₂ h₁ h₂ => simp only [smul_add, dX_add, h₁, h₂]
  | single e c =>
    rw [smul_single, dX_single, dX_single, smul_single]
    congr 1
    simp only [smul_eq_mul]
    ring

private lemma dY_smul {K : Type*} [Field K] (a : K) (F : AddMonoidAlgebra K (ℚ × ℚ)) :
    dY (a • F) = a • dY F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp only [smul_zero, dY_zero]
  | add F₁ F₂ h₁ h₂ => simp only [smul_add, dY_add, h₁, h₂]
  | single e c =>
    rw [smul_single, dY_single, dY_single, smul_single]
    congr 1
    simp only [smul_eq_mul]
    ring

private lemma dX_mul {K : Type*} [Field K] [CharZero K]
    (F G : AddMonoidAlgebra K (ℚ × ℚ)) :
    dX (F * G) = dX F * G + F * dX G := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp only [zero_mul, dX_zero, add_zero]
  | add F₁ F₂ h₁ h₂ =>
    rw [add_mul, dX_add, h₁, h₂, dX_add, add_mul, add_mul]
    ring
  | single e₁ c₁ =>
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => simp only [mul_zero, dX_zero, add_zero]
    | add G₁ G₂ h₁ h₂ =>
      rw [mul_add, dX_add, h₁, h₂, dX_add, mul_add, mul_add]
      ring
    | single e₂ c₂ =>
      rw [single_mul_single, dX_single, dX_single, dX_single, single_mul_single, single_mul_single]
      have he1 : (e₁.1 - 1, e₁.2) + e₂ = ((e₁ + e₂).1 - 1, (e₁ + e₂).2) := by
        apply Prod.ext; · dsimp; ring
        · rfl
      have he2 : e₁ + (e₂.1 - 1, e₂.2) = ((e₁ + e₂).1 - 1, (e₁ + e₂).2) := by
        apply Prod.ext; · dsimp; ring
        · rfl
      rw [he1, he2, ← single_add]
      congr 1
      simp only [Prod.fst_add, Rat.cast_add]
      ring

private lemma dY_mul {K : Type*} [Field K] [CharZero K]
    (F G : AddMonoidAlgebra K (ℚ × ℚ)) :
    dY (F * G) = dY F * G + F * dY G := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp only [zero_mul, dY_zero, add_zero]
  | add F₁ F₂ h₁ h₂ =>
    rw [add_mul, dY_add, h₁, h₂, dY_add, add_mul, add_mul]
    ring
  | single e₁ c₁ =>
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => simp only [mul_zero, dY_zero, add_zero]
    | add G₁ G₂ h₁ h₂ =>
      rw [mul_add, dY_add, h₁, h₂, dY_add, mul_add, mul_add]
      ring
    | single e₂ c₂ =>
      rw [single_mul_single, dY_single, dY_single, dY_single, single_mul_single, single_mul_single]
      have he1 : (e₁.1, e₁.2 - 1) + e₂ = ((e₁ + e₂).1, (e₁ + e₂).2 - 1) := by
        apply Prod.ext; · rfl
        · dsimp; ring
      have he2 : e₁ + (e₂.1, e₂.2 - 1) = ((e₁ + e₂).1, (e₁ + e₂).2 - 1) := by
        apply Prod.ext; · rfl
        · dsimp; ring
      rw [he1, he2, ← single_add]
      congr 1
      simp only [Prod.snd_add, Rat.cast_add]
      ring

private lemma dX_dY_comm {K : Type*} [Field K] (F : AddMonoidAlgebra K (ℚ × ℚ)) :
    dX (dY F) = dY (dX F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp only [dX_zero, dY_zero]
  | add F₁ F₂ h₁ h₂ => simp only [dX_add, dY_add, h₁, h₂]
  | single e c =>
    rw [dY_single, dX_single, dX_single, dY_single]
    congr 1
    ring

private lemma dX_res_zero {K : Type*} [Field K] (F : AddMonoidAlgebra K (ℚ × ℚ)) :
    (dX F).coeff (-1, -1) = 0 := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp only [dX_zero, coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  | add F₁ F₂ h₁ h₂ =>
    simp only [dX_add, coeff_add, Finsupp.coe_add, Pi.add_apply, h₁, h₂, add_zero]
  | single e c =>
    rw [dX_single, coeff_single, Finsupp.single_apply]
    split_ifs with h
    · have h1 : e.1 - 1 = -1 := congrArg Prod.fst h
      have he1 : e.1 = 0 := by
        calc e.1 = (e.1 - 1) + 1 := by ring
          _ = -1 + 1 := by rw [h1]
          _ = 0 := by ring
      simp only [he1, Rat.cast_zero, zero_mul]
    · rfl

private lemma dY_res_zero {K : Type*} [Field K] (F : AddMonoidAlgebra K (ℚ × ℚ)) :
    (dY F).coeff (-1, -1) = 0 := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp only [dY_zero, coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  | add F₁ F₂ h₁ h₂ =>
    simp only [dY_add, coeff_add, Finsupp.coe_add, Pi.add_apply, h₁, h₂, add_zero]
  | single e c =>
    rw [dY_single, coeff_single, Finsupp.single_apply]
    split_ifs with h
    · have h2 : e.2 - 1 = -1 := congrArg Prod.snd h
      have he2 : e.2 = 0 := by
        calc e.2 = (e.2 - 1) + 1 := by ring
          _ = -1 + 1 := by rw [h2]
          _ = 0 := by ring
      simp only [he2, Rat.cast_zero, zero_mul]
    · rfl

private lemma dX_pow {K : Type*} [Field K] [CharZero K]
    (H : AddMonoidAlgebra K (ℚ × ℚ)) (n : ℕ) :
    dX (H ^ (n + 1)) = ((n + 1 : ℕ) : K) • (H ^ n * dX H) := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, pow_one, pow_zero, one_mul, Nat.cast_one, one_smul]
  | succ k ih =>
    rw [pow_succ, dX_mul, ih]
    have hsmul : ((k + 1 : ℕ) : K) • (H ^ k * dX H) * H =
        ((k + 1 : ℕ) : K) • (H ^ (k + 1) * dX H) := by
      rw [smul_mul_assoc]
      congr 1
      rw [pow_succ]
      ring
    rw [hsmul]
    have hcast : ((k + 1 + 1 : ℕ) : K) = ((k + 1 : ℕ) : K) + 1 := by push_cast; ring
    rw [hcast, add_smul, one_smul]

private lemma dY_pow {K : Type*} [Field K] [CharZero K]
    (H : AddMonoidAlgebra K (ℚ × ℚ)) (n : ℕ) :
    dY (H ^ (n + 1)) = ((n + 1 : ℕ) : K) • (H ^ n * dY H) := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, pow_one, pow_zero, one_mul, Nat.cast_one, one_smul]
  | succ k ih =>
    rw [pow_succ, dY_mul, ih]
    have hsmul : ((k + 1 : ℕ) : K) • (H ^ k * dY H) * H =
        ((k + 1 : ℕ) : K) • (H ^ (k + 1) * dY H) := by
      rw [smul_mul_assoc]
      congr 1
      rw [pow_succ]
      ring
    rw [hsmul]
    have hcast : ((k + 1 + 1 : ℕ) : K) = ((k + 1 : ℕ) : K) + 1 := by push_cast; ring
    rw [hcast, add_smul, one_smul]

private lemma jac_single_diag_zero {K : Type*} [Field K] [CharZero K]
    (p : ℚ) (c : K) (G : AddMonoidAlgebra K (ℚ × ℚ)) :
    (jac (single (p, p) c) G).coeff (0, 0) = 0 := by
  induction G using AddMonoidAlgebra.induction_linear with
  | zero =>
    simp only [jac, dX_zero, dY_zero, mul_zero, sub_self, coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  | add G₁ G₂ h₁ h₂ =>
    have hjac : jac (single (p, p) c) (G₁ + G₂) =
        jac (single (p, p) c) G₁ + jac (single (p, p) c) G₂ := by
      simp only [jac, dX_add, dY_add, mul_add]
      ring
    rw [hjac, coeff_add, Finsupp.coe_add, Pi.add_apply, h₁, h₂, add_zero]
  | single e d =>
    simp only [jac, dX_single, dY_single, single_mul_single]
    have he1 : (p - 1, p) + (e.1, e.2 - 1) = (p + e.1 - 1, p + e.2 - 1) := by
      apply Prod.ext <;> dsimp <;> ring
    have he2 : (p, p - 1) + (e.1 - 1, e.2) = (p + e.1 - 1, p + e.2 - 1) := by
      apply Prod.ext <;> dsimp <;> ring
    rw [he1, he2, coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_single, coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · have h1 : p + e.1 - 1 = 0 := congrArg Prod.fst h
      have h2 : p + e.2 - 1 = 0 := congrArg Prod.snd h
      have heq : e.1 = e.2 := by
        calc e.1 = (p + e.1 - 1) - (p + e.2 - 1) + e.2 := by ring
          _ = 0 - 0 + e.2 := by rw [h1, h2]
          _ = e.2 := by ring
      rw [heq]
      ring
    · rw [sub_self]

theorem OMA.solution : type_of% @OMA.S_mo_71029.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ F G c
    have hdiv : jac F G = dX (F * dY G) - dY (F * dX G) := by
      rw [dX_mul, dY_mul, dX_dY_comm]
      simp only [jac]
      ring
    have hres : (jac F G).coeff (-1, -1) = 0 := by
      rw [hdiv, coeff_sub, Finsupp.coe_sub, Pi.sub_apply, dX_res_zero, dY_res_zero, sub_self]
    have hshift : jac (F - single (0, 0) c) G = jac F G := by
      simp only [jac, dX_sub, dY_sub, dX_single, dY_single, Rat.cast_zero, zero_mul, single_zero,
        sub_zero]
    refine ⟨dX_mul F G, dY_mul F G, dX_dY_comm F, dX_res_zero F, dY_res_zero F, hdiv, hres,
      ?_, hshift⟩
    simp only [jac]
    ring
  · intro K _ _ F G P Q hjac hdX hdY
    have hdiv : P * jac F G = dX (Q * dY G) - dY (Q * dX G) := by
      rw [dX_mul, dY_mul, hdX, hdY, dX_dY_comm]
      simp only [jac]
      ring
    refine ⟨hdiv, ?_⟩
    have hP : P = dX (Q * dY G) - dY (Q * dX G) := by
      rw [← hdiv, hjac, mul_one]
    rw [hP, coeff_sub, Finsupp.coe_sub, Pi.sub_apply, dX_res_zero, dY_res_zero, sub_self]
  · intro K _ _ F G hjac c n
    set H := F - single (0, 0) c
    have hjacH : jac H G = 1 := by
      simp only [H, jac, dX_sub, dY_sub, dX_single, dY_single, Rat.cast_zero, zero_mul,
        single_zero, sub_zero]
      exact hjac
    have hn_ne : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    set Q := (((n + 1 : ℕ) : K)⁻¹) • H ^ (n + 1)
    have hdXQ : dX Q = H ^ n * dX H := by
      simp only [Q, dX_smul, dX_pow, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]
    have hdYQ : dY Q = H ^ n * dY H := by
      simp only [Q, dY_smul, dY_pow, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]
    have hdiv : H ^ n * jac H G = dX (Q * dY G) - dY (Q * dX G) := by
      rw [dX_mul, dY_mul, hdXQ, hdYQ, dX_dY_comm]
      simp only [jac]
      ring
    have hP : H ^ n = dX (Q * dY G) - dY (Q * dX G) := by
      rw [← hdiv, hjacH, mul_one]
    rw [hP, coeff_sub, Finsupp.coe_sub, Pi.sub_apply, dX_res_zero, dY_res_zero, sub_self]
  · intro K _ _ p q c hc hne0
    constructor
    · constructor
      · rintro ⟨G, hG⟩ hpq
        subst hpq
        have h0 := jac_single_diag_zero p c G
        rw [hG] at h0
        have h1 : (1 : AddMonoidAlgebra K (ℚ × ℚ)).coeff (0, 0) = 1 := by
          rw [AddMonoidAlgebra.one_def, coeff_single]
          change (Finsupp.single ((0 : ℚ), (0 : ℚ)) (1 : K)) (0, 0) = 1
          exact Finsupp.single_eq_same
        rw [h1] at h0
        exact one_ne_zero h0
      · intro hpq
        have hpqK : ((p : K) - (q : K)) ≠ 0 := by
          intro h0
          apply hpq
          have : ((p - q : ℚ) : K) = 0 := by rw [Rat.cast_sub]; exact h0
          exact sub_eq_zero.mp (Rat.cast_eq_zero.mp this)
        let d : K := (c * ((p : K) - (q : K)))⁻¹
        refine ⟨single (1 - p, 1 - q) d, ?_⟩
        simp only [jac, dX_single, dY_single, single_mul_single]
        have he1 : (p - 1, q) + (1 - p, 1 - q - 1) = (0, 0) := by
          apply Prod.ext <;> dsimp <;> ring
        have he2 : (p, q - 1) + (1 - p - 1, 1 - q) = (0, 0) := by
          apply Prod.ext <;> dsimp <;> ring
        rw [he1, he2, ← single_sub, AddMonoidAlgebra.one_def]
        congr 1
        simp only [Rat.cast_sub, Rat.cast_one]
        have hcd : (p : K) * c * ((1 - (q : K)) * d) - (q : K) * c * ((1 - (p : K)) * d) =
            (c * ((p : K) - (q : K))) * d := by ring
        rw [hcd]
        exact mul_inv_cancel₀ (mul_ne_zero hc hpqK)
    · constructor
      · intro hpq a ha
        have h1 : a * p = -1 := congrArg Prod.fst ha
        have h2 : a * q = -1 := congrArg Prod.snd ha
        have ha0 : a ≠ 0 := by
          intro h0; rw [h0, zero_mul] at h1; norm_num at h1
        exact hpq (mul_left_cancel₀ ha0 (h1.trans h2.symm))
      · intro hall hpq
        subst hpq
        have hp0 : p ≠ 0 := fun h0 => hne0 (by simp [h0])
        refine hall (-p⁻¹) ?_
        ext
        · simp [neg_mul, inv_mul_cancel₀ hp0]
        · simp [neg_mul, inv_mul_cancel₀ hp0]
