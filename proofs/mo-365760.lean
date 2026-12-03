import OMAStatements.S_mo_365760
import Mathlib

-- Credit: @Oceanswave

open OMA.S_mo_365760

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private def act (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  ((M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * v.1 + (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * v.2,
   (M : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * v.1 + (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * v.2)

private lemma act_one (v : ℤ × ℤ) : act 1 v = v := by
  rcases v with ⟨x, y⟩
  simp [act]

private lemma act_mul (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ) (v : ℤ × ℤ) :
    act (M * N) v = act M (act N v) := by
  ext <;> simp only [act, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

private def letter (c : Fin 2 × Bool) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  cond c.2 (![A, B] c.1) (![A, B] c.1)⁻¹

private def Good (c : Fin 2 × Bool) (v : ℤ × ℤ) : Prop :=
  if c.1 = 0 then
    if c.2 then (0 < v.2 ∧ v.2 < v.1) ∨ (v.1 < v.2 ∧ v.2 < 0)
    else (0 < v.2 ∧ v.1 < -v.2) ∨ (-v.2 < v.1 ∧ v.2 < 0)
  else
    if c.2 then (0 < v.1 ∧ v.1 < v.2) ∨ (v.2 < v.1 ∧ v.1 < 0)
    else (0 < v.1 ∧ v.2 < -v.1) ∨ (-v.1 < v.2 ∧ v.1 < 0)

private lemma coe_A : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 2; 0, 1] := rfl
private lemma coe_B : (B : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 2, 1] := rfl

private lemma act_letter_0_true (x y : ℤ) : act (letter (0, true)) (x, y) = (x + 2 * y, y) := by
  refine Prod.ext ?_ ?_ <;> simp [act, letter, coe_A]

private lemma act_letter_0_false (x y : ℤ) : act (letter (0, false)) (x, y) = (x - 2 * y, y) := by
  have h : ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, -2; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_inv, coe_A, Matrix.adjugate_fin_two_of]
  refine Prod.ext ?_ ?_ <;> (simp [act, letter, h]; try ring)

private lemma act_letter_1_true (x y : ℤ) : act (letter (1, true)) (x, y) = (x, 2 * x + y) := by
  refine Prod.ext ?_ ?_ <;> simp [act, letter, coe_B]

private lemma act_letter_1_false (x y : ℤ) : act (letter (1, false)) (x, y) = (x, -2 * x + y) := by
  have h : ((B⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, 0; -2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_inv, coe_B, Matrix.adjugate_fin_two_of]
  refine Prod.ext ?_ ?_ <;> (simp [act, letter, h]; try ring)

private lemma good_step (a b : Fin 2 × Bool) (hab : a.1 = b.1 → a.2 = b.2) (v : ℤ × ℤ)
    (hv : Good b v) : Good a (act (letter a) v) := by
  rcases a with ⟨i, ba⟩
  rcases b with ⟨j, bb⟩
  rcases v with ⟨x, y⟩
  rcases fin2_eq_zero_or_one i with rfl | rfl <;> cases ba <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl <;> cases bb
  · rw [Good, if_pos rfl, if_neg (by decide)] at hv
    rw [act_letter_0_false, Good, if_pos rfl, if_neg (by decide)]; dsimp only at hv ⊢; omega
  · exact absurd (hab rfl) (by decide)
  · rw [Good, if_neg (by decide), if_neg (by decide)] at hv
    rw [act_letter_0_false, Good, if_pos rfl, if_neg (by decide)]; dsimp only at hv ⊢; omega
  · rw [Good, if_neg (by decide), if_pos rfl] at hv
    rw [act_letter_0_false, Good, if_pos rfl, if_neg (by decide)]; dsimp only at hv ⊢; omega
  · exact absurd (hab rfl) (by decide)
  · rw [Good, if_pos rfl, if_pos rfl] at hv
    rw [act_letter_0_true, Good, if_pos rfl, if_pos rfl]; dsimp only at hv ⊢; omega
  · rw [Good, if_neg (by decide), if_neg (by decide)] at hv
    rw [act_letter_0_true, Good, if_pos rfl, if_pos rfl]; dsimp only at hv ⊢; omega
  · rw [Good, if_neg (by decide), if_pos rfl] at hv
    rw [act_letter_0_true, Good, if_pos rfl, if_pos rfl]; dsimp only at hv ⊢; omega
  · rw [Good, if_pos rfl, if_neg (by decide)] at hv
    rw [act_letter_1_false, Good, if_neg (by decide), if_neg (by decide)]; dsimp only at hv ⊢; omega
  · rw [Good, if_pos rfl, if_pos rfl] at hv
    rw [act_letter_1_false, Good, if_neg (by decide), if_neg (by decide)]; dsimp only at hv ⊢; omega
  · rw [Good, if_neg (by decide), if_neg (by decide)] at hv
    rw [act_letter_1_false, Good, if_neg (by decide), if_neg (by decide)]; dsimp only at hv ⊢; omega
  · exact absurd (hab rfl) (by decide)
  · rw [Good, if_pos rfl, if_neg (by decide)] at hv
    rw [act_letter_1_true, Good, if_neg (by decide), if_pos rfl]; dsimp only at hv ⊢; omega
  · rw [Good, if_pos rfl, if_pos rfl] at hv
    rw [act_letter_1_true, Good, if_neg (by decide), if_pos rfl]; dsimp only at hv ⊢; omega
  · exact absurd (hab rfl) (by decide)
  · rw [Good, if_neg (by decide), if_pos rfl] at hv
    rw [act_letter_1_true, Good, if_neg (by decide), if_pos rfl]; dsimp only at hv ⊢; omega

private lemma eval_good : ∀ (a : Fin 2 × Bool) (t : List (Fin 2 × Bool)),
    FreeGroup.IsReduced (a :: t) →
    ∃ v₀ : ℤ × ℤ, (v₀.1 = 0 ∨ v₀.2 = 0) ∧
      Good a (act (((a :: t).map letter).prod) v₀)
  | a, [], _ => by
    rcases a with ⟨i, b⟩
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> cases b
    · refine ⟨(0, 1), Or.inl rfl, ?_⟩
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        act_letter_0_false, Good, if_pos rfl, if_neg (by decide)]
      dsimp only
      omega
    · refine ⟨(0, 1), Or.inl rfl, ?_⟩
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        act_letter_0_true, Good, if_pos rfl, if_pos rfl]
      dsimp only
      omega
    · refine ⟨(1, 0), Or.inr rfl, ?_⟩
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        act_letter_1_false, Good, if_neg (by decide), if_neg (by decide)]
      dsimp only
      omega
    · refine ⟨(1, 0), Or.inr rfl, ?_⟩
      rw [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        act_letter_1_true, Good, if_neg (by decide), if_pos rfl]
      dsimp only
      omega
  | a, b :: t, hred => by
    obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp hred
    obtain ⟨v₀, hv₀, hgood⟩ := eval_good b t ht
    refine ⟨v₀, hv₀, ?_⟩
    rw [List.map_cons, List.prod_cons, act_mul]
    exact good_step a b hab _ hgood

private lemma good_ne_axis (a : Fin 2 × Bool) (v : ℤ × ℤ) (h : Good a v) :
    ¬ (v.1 = 0 ∨ v.2 = 0) := by
  rcases a with ⟨i, b⟩
  rcases v with ⟨x, y⟩
  rcases fin2_eq_zero_or_one i with rfl | rfl <;> cases b
  · rw [Good, if_pos rfl, if_neg (by decide)] at h; dsimp only at h ⊢; omega
  · rw [Good, if_pos rfl, if_pos rfl] at h; dsimp only at h ⊢; omega
  · rw [Good, if_neg (by decide), if_neg (by decide)] at h; dsimp only at h ⊢; omega
  · rw [Good, if_neg (by decide), if_pos rfl] at h; dsimp only at h ⊢; omega

theorem OMA.solution : type_of% @OMA.S_mo_365760.main := by
  intro x y hxy
  have h1 : FreeGroup.lift ![A, B] (x⁻¹ * y) = 1 := by
    rw [map_mul, map_inv, hxy, inv_mul_cancel]
  suffices htriv : x⁻¹ * y = 1 from inv_mul_eq_one.mp htriv
  rw [← FreeGroup.toWord_eq_nil_iff]
  cases hw : (x⁻¹ * y).toWord with
  | nil => rfl
  | cons a t =>
    exfalso
    have hred : FreeGroup.IsReduced (a :: t) := by
      rw [← hw]
      exact FreeGroup.isReduced_toWord
    obtain ⟨v₀, hv₀, hgood⟩ := eval_good a t hred
    have heval : ((a :: t).map letter).prod = 1 := by
      calc ((a :: t).map letter).prod
          = FreeGroup.lift ![A, B] (FreeGroup.mk (a :: t)) := FreeGroup.lift_mk.symm
        _ = FreeGroup.lift ![A, B] (FreeGroup.mk (x⁻¹ * y).toWord) := by rw [hw]
        _ = FreeGroup.lift ![A, B] (x⁻¹ * y) := by rw [FreeGroup.mk_toWord]
        _ = 1 := h1
    rw [heval, act_one] at hgood
    exact good_ne_axis a v₀ hgood hv₀
