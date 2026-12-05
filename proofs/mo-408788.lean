import OMAStatements.S_mo_408788

open OMA.S_mo_408788
open scoped BigOperators

lemma mo408788_nat_model (P : OperadData) (b : P.Op 2) (u : P.Op 0) :
    P.Models ℕ (· + ·) 0 b u := by
  refine ⟨fun n _ x => ∑ i : Fin n, x i, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp
  · intro n σ o x
    exact (Equiv.sum_comp σ x).symm
  · intro n k m e o p x
    change (∑ j : Fin k, x j) = ∑ i : Fin n, ∑ j : Fin (m i), x (e ⟨i, j⟩)
    calc
      (∑ j : Fin k, x j) = ∑ q : Σ i : Fin n, Fin (m i), x (e q) :=
        (Equiv.sum_comp e x).symm
      _ = _ := Fintype.sum_sigma' (fun i j => x (e ⟨i, j⟩))
  · intro x
    exact Fin.sum_univ_two x
  · intro x
    simp

lemma mo408788_eval_subst (Op : ℕ → Type) (V W A : Type) (t : Term Op V)
    (s : V → Term Op W) (a : ∀ n, Op n → (Fin n → A) → A) (x : W → A) :
    (t.subst s).eval a x = t.eval a (fun v => (s v).eval a x) := by
  induction t with
  | var v => rfl
  | app n o t ih =>
      simp only [Term.subst, Term.eval, ih]

@[simp] lemma mo408788_eval_var {M : Type} [Monoid M] (i : M → M)
    {n : ℕ} (x : Fin n → M) (v : Fin n) :
    (Term.var v : GTerm n).eval (groupAction i) x = x v := rfl

@[simp] lemma mo408788_eval_one {M : Type} [Monoid M] (i : M → M)
    {n : ℕ} (x : Fin n → M) :
    (gOne : GTerm n).eval (groupAction i) x = 1 := rfl

@[simp] lemma mo408788_eval_inv {M : Type} [Monoid M] (i : M → M)
    {n : ℕ} (x : Fin n → M) (t : GTerm n) :
    (gInv t).eval (groupAction i) x = i (t.eval (groupAction i) x) := rfl

@[simp] lemma mo408788_eval_mul {M : Type} [Monoid M] (i : M → M)
    {n : ℕ} (x : Fin n → M) (t s : GTerm n) :
    (gMul t s).eval (groupAction i) x =
      t.eval (groupAction i) x * s.eval (groupAction i) x := rfl

lemma mo408788_satisfies {M : Type} [Monoid M] (i : M → M) :
    groupPresentation.Satisfies (groupAction i) ↔
      (∀ x, i x * x = 1) ∧ (∀ x, x * i x = 1) := by
  constructor
  · intro h
    constructor
    · intro x
      have h' := h 1 GEqn.leftInv (fun _ => x)
      simpa [groupPresentation] using h'
    · intro x
      have h' := h 1 GEqn.rightInv (fun _ => x)
      simpa [groupPresentation] using h'
  · rintro ⟨hl, hr⟩ n e x
    cases e <;> simp [groupPresentation, mul_assoc, hl, hr]

lemma mo408788_inverse_eq {M : Type} [Monoid M] {x y z : M}
    (hy : y * x = 1) (hz : x * z = 1) : y = z := by
  calc
    y = y * 1 := (mul_one y).symm
    _ = y * (x * z) := by rw [hz]
    _ = (y * x) * z := (mul_assoc y x z).symm
    _ = z := by rw [hy, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_408788.main := by
  refine ⟨?_, ?_, mo408788_eval_subst, ?_, ?_⟩
  · intro P b u _
    exact mo408788_nat_model P b u
  · rintro ⟨i, hi⟩
    have h := hi 1
    omega
  · intro M _
    constructor
    · intro h
      classical
      let u : M → Mˣ := fun x => Classical.choose (h x)
      have hu (x : M) : (u x : M) = x := Classical.choose_spec (h x)
      let i : M → M := fun x => ↑((u x)⁻¹)
      have hl (x : M) : i x * x = 1 := by
        have h' : (↑((u x)⁻¹) : M) * (u x : M) = 1 := by simp
        simpa only [hu] using h'
      have hr (x : M) : x * i x = 1 := by
        have h' : (u x : M) * (↑((u x)⁻¹) : M) = 1 := by simp
        simpa only [hu] using h'
      refine ⟨i, (mo408788_satisfies i).2 ⟨hl, hr⟩, ?_⟩
      intro j hj
      funext x
      exact mo408788_inverse_eq (((mo408788_satisfies j).1 hj).1 x) (hr x)
    · rintro ⟨i, hi, _⟩ x
      obtain ⟨hl, hr⟩ := (mo408788_satisfies i).1 hi
      exact ⟨⟨x, i x, hr x, hl x⟩, rfl⟩
  · intro M N _ _ f i j hi hj x
    apply mo408788_inverse_eq (x := f x) ?_ (((mo408788_satisfies j).1 hj).2 (f x))
    simpa only [map_mul, map_one] using congrArg f (((mo408788_satisfies i).1 hi).1 x)
