import OMAStatements.S_mo_71029
import Mathlib

namespace OMA.P_mo_71029

open OMA.S_mo_71029 AddMonoidAlgebra

variable {K : Type*} [Field K]

theorem dX_single (e : ℚ × ℚ) (a : K) :
    dX (single e a) = single (e.1 - 1, e.2) ((e.1 : K) * a) := by
  unfold dX
  rw [coeff_single, Finsupp.sum_single_index]
  simp

theorem dY_single (e : ℚ × ℚ) (a : K) :
    dY (single e a) = single (e.1, e.2 - 1) ((e.2 : K) * a) := by
  unfold dY
  rw [coeff_single, Finsupp.sum_single_index]
  simp

theorem dX_add (F G : AddMonoidAlgebra K (ℚ × ℚ)) : dX (F + G) = dX F + dX G := by
  unfold dX
  rw [coeff_add, Finsupp.sum_add_index']
  · intro e; simp
  · intro e a b; rw [mul_add, single_add]

theorem dY_add (F G : AddMonoidAlgebra K (ℚ × ℚ)) : dY (F + G) = dY F + dY G := by
  unfold dY
  rw [coeff_add, Finsupp.sum_add_index']
  · intro e; simp
  · intro e a b; rw [mul_add, single_add]

theorem dX_zero : dX (0 : AddMonoidAlgebra K (ℚ × ℚ)) = 0 := by
  unfold dX; simp

theorem dY_zero : dY (0 : AddMonoidAlgebra K (ℚ × ℚ)) = 0 := by
  unfold dY; simp

noncomputable def dXh : AddMonoidAlgebra K (ℚ × ℚ) →+ AddMonoidAlgebra K (ℚ × ℚ) :=
  ⟨⟨dX, dX_zero⟩, dX_add⟩

noncomputable def dYh : AddMonoidAlgebra K (ℚ × ℚ) →+ AddMonoidAlgebra K (ℚ × ℚ) :=
  ⟨⟨dY, dY_zero⟩, dY_add⟩

theorem dX_neg (F : AddMonoidAlgebra K (ℚ × ℚ)) : dX (-F) = -dX F := map_neg (dXh (K := K)) F
theorem dY_neg (F : AddMonoidAlgebra K (ℚ × ℚ)) : dY (-F) = -dY F := map_neg (dYh (K := K)) F
theorem dX_sub (F G : AddMonoidAlgebra K (ℚ × ℚ)) : dX (F - G) = dX F - dX G :=
  map_sub (dXh (K := K)) F G
theorem dY_sub (F G : AddMonoidAlgebra K (ℚ × ℚ)) : dY (F - G) = dY F - dY G :=
  map_sub (dYh (K := K)) F G

theorem dX_mul [CharZero K] (F G : AddMonoidAlgebra K (ℚ × ℚ)) : dX (F * G) = dX F * G + F * dX G := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [dX_zero]
  | add x y hx hy => rw [add_mul, dX_add, dX_add, hx, hy, add_mul, add_mul]; ring
  | single e a =>
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => simp [dX_zero]
    | add x y hx hy => rw [mul_add, dX_add, dX_add, hx, hy, mul_add, mul_add]; ring
    | single f b =>
      simp only [single_mul_single, dX_single, Prod.fst_add, Prod.snd_add]
      have h1 : ((e.1 - 1, e.2) + f : ℚ × ℚ) = (e.1 + f.1 - 1, e.2 + f.2) := by
        ext <;> simp <;> ring
      have h2 : (e + (f.1 - 1, f.2) : ℚ × ℚ) = (e.1 + f.1 - 1, e.2 + f.2) := by
        ext <;> simp <;> ring
      rw [h1, h2, ← single_add]
      congr 1
      push_cast; ring

theorem dY_mul [CharZero K] (F G : AddMonoidAlgebra K (ℚ × ℚ)) : dY (F * G) = dY F * G + F * dY G := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [dY_zero]
  | add x y hx hy => rw [add_mul, dY_add, dY_add, hx, hy, add_mul, add_mul]; ring
  | single e a =>
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => simp [dY_zero]
    | add x y hx hy => rw [mul_add, dY_add, dY_add, hx, hy, mul_add, mul_add]; ring
    | single f b =>
      simp only [single_mul_single, dY_single, Prod.fst_add, Prod.snd_add]
      have h1 : ((e.1, e.2 - 1) + f : ℚ × ℚ) = (e.1 + f.1, e.2 + f.2 - 1) := by
        ext <;> simp <;> ring
      have h2 : (e + (f.1, f.2 - 1) : ℚ × ℚ) = (e.1 + f.1, e.2 + f.2 - 1) := by
        ext <;> simp <;> ring
      rw [h1, h2, ← single_add]
      congr 1
      push_cast; ring

theorem dXdY (F : AddMonoidAlgebra K (ℚ × ℚ)) : dX (dY F) = dY (dX F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [dX_zero, dY_zero]
  | add x y hx hy => rw [dY_add, dX_add, dX_add, dY_add, hx, hy]
  | single e a =>
    simp only [dX_single, dY_single]
    congr 1; ring

theorem dX_coeff (F : AddMonoidAlgebra K (ℚ × ℚ)) (u : ℚ × ℚ) :
    (dX F).coeff u = ((u.1 + 1 : ℚ) : K) * F.coeff (u.1 + 1, u.2) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [dX_zero]
  | add x y hx hy => rw [dX_add, coeff_add, coeff_add, Finsupp.add_apply, Finsupp.add_apply,
      hx, hy, mul_add]
  | single e a =>
    rw [dX_single, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : e = (u.1 + 1, u.2)
    · subst h; simp
    · rw [if_neg h, if_neg, mul_zero]
      intro h'
      apply h
      rw [← h']; ext <;> simp

theorem dY_coeff (F : AddMonoidAlgebra K (ℚ × ℚ)) (u : ℚ × ℚ) :
    (dY F).coeff u = ((u.2 + 1 : ℚ) : K) * F.coeff (u.1, u.2 + 1) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [dY_zero]
  | add x y hx hy => rw [dY_add, coeff_add, coeff_add, Finsupp.add_apply, Finsupp.add_apply,
      hx, hy, mul_add]
  | single e a =>
    rw [dY_single, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : e = (u.1, u.2 + 1)
    · subst h; simp
    · rw [if_neg h, if_neg, mul_zero]
      intro h'
      apply h
      rw [← h']; ext <;> simp

theorem dX_res (F : AddMonoidAlgebra K (ℚ × ℚ)) : (dX F).coeff (-1, -1) = 0 := by
  rw [dX_coeff]; simp

theorem dY_res (F : AddMonoidAlgebra K (ℚ × ℚ)) : (dY F).coeff (-1, -1) = 0 := by
  rw [dY_coeff]; simp

theorem dX_C_mul [CharZero K] (r : K) (X : AddMonoidAlgebra K (ℚ × ℚ)) :
    dX (single 0 r * X) = single 0 r * dX X := by
  rw [dX_mul, dX_single]; simp

theorem dY_C_mul [CharZero K] (r : K) (X : AddMonoidAlgebra K (ℚ × ℚ)) :
    dY (single 0 r * X) = single 0 r * dY X := by
  rw [dY_mul, dY_single]; simp

theorem dX_pow [CharZero K] (H : AddMonoidAlgebra K (ℚ × ℚ)) (m : ℕ) :
    dX (H ^ (m + 1)) = ((m + 1 : ℕ) : AddMonoidAlgebra K (ℚ × ℚ)) * H ^ m * dX H := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, dX_mul, ih]
    push_cast
    ring

theorem dY_pow [CharZero K] (H : AddMonoidAlgebra K (ℚ × ℚ)) (m : ℕ) :
    dY (H ^ (m + 1)) = ((m + 1 : ℕ) : AddMonoidAlgebra K (ℚ × ℚ)) * H ^ m * dY H := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, dY_mul, ih]
    push_cast
    ring

theorem inv_cast [CharZero K] (m : ℕ) :
    single 0 ((m + 1 : K)⁻¹) * ((m + 1 : ℕ) : AddMonoidAlgebra K (ℚ × ℚ)) = 1 := by
  rw [natCast_def, single_mul_single, one_def]
  congr 1
  · simp
  · push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero m)

theorem part2 [CharZero K] (F G P Q : AddMonoidAlgebra K (ℚ × ℚ)) :
    jac F G = 1 → dX Q = P * dX F → dY Q = P * dY F →
    P * jac F G = dX (Q * dY G) - dY (Q * dX G) ∧ P.coeff (-1, -1) = 0 := by
  intro hJ hX hY
  have h : P * jac F G = dX (Q * dY G) - dY (Q * dX G) := by
    rw [dX_mul, dY_mul, dXdY, hX, hY]; unfold jac; ring
  refine ⟨h, ?_⟩
  have hP : P = dX (Q * dY G) - dY (Q * dX G) := by rw [← h, hJ, mul_one]
  rw [hP, coeff_sub, Finsupp.sub_apply, dX_res, dY_res, sub_zero]

end OMA.P_mo_71029

open OMA.P_mo_71029 in
/-- `dX`, `dY` are commuting derivations whose images have zero residue coefficient; the
Jacobian is a divergence, which gives the residue obstruction, and monomials are handled by
direct coefficient computation. -/
theorem OMA.solution : type_of% @OMA.S_mo_71029.main := by
  open OMA.S_mo_71029 AddMonoidAlgebra in
  refine ⟨?_, fun F G P Q => part2 F G P Q, ?_, ?_⟩
  · intro K _ _ F G c
    have hdiv : jac F G = dX (F * dY G) - dY (F * dX G) := by
      unfold jac; rw [dX_mul, dY_mul, dXdY]; ring
    refine ⟨dX_mul F G, dY_mul F G, dXdY F, dX_res F, dY_res F, hdiv, ?_, by unfold jac; ring, ?_⟩
    · rw [hdiv, coeff_sub, Finsupp.sub_apply, dX_res, dY_res, sub_zero]
    · unfold jac
      rw [dX_sub, dY_sub, dX_single, dY_single]
      simp
  · intro K _ _ F G hJ c n
    set H := F - single 0 c with hH
    have hHX : dX H = dX F := by rw [hH, dX_sub, dX_single]; simp
    have hHY : dY H = dY F := by rw [hH, dY_sub, dY_single]; simp
    refine (part2 F G (H ^ n) (single (0 : ℚ × ℚ) ((n + 1 : K)⁻¹) * H ^ (n + 1)) hJ ?_ ?_).2
    · rw [dX_C_mul, dX_pow, ← mul_assoc, ← mul_assoc, inv_cast, one_mul, hHX]
    · rw [dY_C_mul, dY_pow, ← mul_assoc, ← mul_assoc, inv_cast, one_mul, hHY]
  · intro K _ _ p q c hc hpq
    constructor
    · constructor
      · rintro ⟨G, hG⟩ hpq'
        subst hpq'
        have := congrArg (fun H => H.coeff ((0 : ℚ × ℚ))) hG
        unfold jac at this
        rw [coeff_sub, Finsupp.sub_apply, dX_single, dY_single, coeff_single_mul_apply,
          coeff_single_mul_apply, dY_coeff, dX_coeff] at this
        simp only [Prod.fst_neg, Prod.snd_neg, add_zero, neg_sub] at this
        ring_nf at this
        rw [one_def, coeff_single, Finsupp.single_eq_same] at this
        exact zero_ne_one this
      · intro hpq'
        have hpq2 : ((p : K) - q) ≠ 0 := by
          rw [sub_ne_zero]; exact_mod_cast hpq'
        refine ⟨single (1 - p, 1 - q) ((c * (p - q))⁻¹), ?_⟩
        have key : ∀ (i1 i2 : ℚ × ℚ) (a b : K), i1 = 0 → i2 = 0 → a - b = 1 →
            single i1 a - single i2 b = (1 : AddMonoidAlgebra K (ℚ × ℚ)) := by
          rintro _ _ a b rfl rfl h; rw [← single_sub, h, one_def]
        unfold jac
        rw [dX_single, dY_single, dX_single, dY_single, single_mul_single, single_mul_single]
        apply key
        · ext <;> simp
        · ext <;> simp
        · push_cast
          field_simp
          ring
    · constructor
      · intro hpq' a h
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        have ha : a ≠ 0 := by rintro rfl; simp at h1
        exact hpq' (mul_left_cancel₀ ha (h1.trans h2.symm))
      · intro h hpq'
        subst hpq'
        have hp : p ≠ 0 := by rintro rfl; exact hpq rfl
        apply h (-1 / p)
        simp only [Prod.mk.injEq]
        constructor <;> field_simp
