import OMAStatements.S_mo_223452

open OMA.S_mo_223452

namespace Rich223452

variable {ι : Type}

theorem poly_expr : ∀ f : (ι → ℕ) → ℤ, IsPoly f →
    ∃ e : Expr ι, ∀ v : ι → ℕ, e.eval (fun i => (v i : ℝ)) = (f v : ℝ) := by
  intro f hf
  induction hf with
  | proj i => exact ⟨.var i, fun v => rfl⟩
  | const n => exact ⟨.int n, fun v => rfl⟩
  | sub _ _ ih1 ih2 =>
    obtain ⟨e1, h1⟩ := ih1
    obtain ⟨e2, h2⟩ := ih2
    refine ⟨.add e1 (.mul (.int (-1)) e2), fun v => ?_⟩
    simp only [Expr.eval, h1, h2]
    push_cast
    ring
  | mul _ _ ih1 ih2 =>
    obtain ⟨e1, h1⟩ := ih1
    obtain ⟨e2, h2⟩ := ih2
    refine ⟨.mul e1 e2, fun v => ?_⟩
    simp only [Expr.eval, h1, h2]
    push_cast
    ring

def exprVars [DecidableEq ι] : Expr ι → Finset ι
  | .var i => {i}
  | .int _ => ∅
  | .pi => ∅
  | .add a b => exprVars a ∪ exprVars b
  | .mul a b => exprVars a ∪ exprVars b
  | .sin a => exprVars a
  | .abs a => exprVars a

theorem eval_congr [DecidableEq ι] (e : Expr ι) (w w' : ι → ℝ)
    (h : ∀ i ∈ exprVars e, w i = w' i) : e.eval w = e.eval w' := by
  induction e with
  | var i => exact h i (by simp [exprVars])
  | int n => rfl
  | pi => rfl
  | add a b iha ihb =>
    simp only [Expr.eval]
    rw [iha (fun i hi => h i (by simp [exprVars, hi])), ihb (fun i hi => h i (by simp [exprVars, hi]))]
  | mul a b iha ihb =>
    simp only [Expr.eval]
    rw [iha (fun i hi => h i (by simp [exprVars, hi])), ihb (fun i hi => h i (by simp [exprVars, hi]))]
  | sin a iha =>
    simp only [Expr.eval]
    rw [iha (fun i hi => h i (by simpa [exprVars] using hi))]
  | abs a iha =>
    simp only [Expr.eval]
    rw [iha (fun i hi => h i (by simpa [exprVars] using hi))]

def pen (i : ι) : Expr ι :=
  .add (.mul (.sin (.mul .pi (.var i))) (.sin (.mul .pi (.var i))))
    (.mul (.add (.abs (.var i)) (.mul (.int (-1)) (.var i)))
      (.add (.abs (.var i)) (.mul (.int (-1)) (.var i))))

def penSum : List ι → Expr ι
  | [] => .int 0
  | i :: L => .add (pen i) (penSum L)

noncomputable def penVal (w : ι → ℝ) (i : ι) : ℝ :=
  Real.sin (Real.pi * w i) * Real.sin (Real.pi * w i) + (|w i| + (-1) * w i) * (|w i| + (-1) * w i)

theorem pen_eval (w : ι → ℝ) (i : ι) : (pen i).eval w = penVal w i := by
  simp [pen, penVal, Expr.eval]

theorem penSum_eval (w : ι → ℝ) (L : List ι) :
    (penSum L).eval w = (L.map (penVal w)).sum := by
  induction L with
  | nil => simp [penSum, Expr.eval]
  | cons i L ih => simp [penSum, Expr.eval, pen_eval, ih]

theorem penVal_nonneg (w : ι → ℝ) (i : ι) : 0 ≤ penVal w i := by
  unfold penVal
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem sum_zero (w : ι → ℝ) (L : List ι) (h : (L.map (penVal w)).sum = 0) :
    ∀ i ∈ L, penVal w i = 0 := by
  induction L with
  | nil => simp
  | cons j L ih =>
    simp only [List.map_cons, List.sum_cons] at h
    have h1 := penVal_nonneg w j
    have h2 : 0 ≤ (L.map (penVal w)).sum :=
      List.sum_nonneg (fun x hx => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
        exact penVal_nonneg w k)
    have h3 : penVal w j = 0 := by linarith
    have h4 : (L.map (penVal w)).sum = 0 := by linarith
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h3
    · exact ih h4 i hi

theorem pen_zero (w : ι → ℝ) (i : ι) (h : penVal w i = 0) : ∃ m : ℕ, w i = (m : ℝ) := by
  unfold penVal at h
  have hs : Real.sin (Real.pi * w i) * Real.sin (Real.pi * w i) = 0 := by
    nlinarith [mul_self_nonneg (Real.sin (Real.pi * w i)),
      mul_self_nonneg (|w i| + (-1) * w i)]
  have ha : (|w i| + (-1) * w i) * (|w i| + (-1) * w i) = 0 := by
    nlinarith [mul_self_nonneg (Real.sin (Real.pi * w i)),
      mul_self_nonneg (|w i| + (-1) * w i)]
  have hs' : Real.sin (Real.pi * w i) = 0 := mul_self_eq_zero.mp hs
  have ha' : |w i| + (-1) * w i = 0 := mul_self_eq_zero.mp ha
  have hnn : 0 ≤ w i := by
    have := abs_nonneg (w i)
    linarith
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs'
  have hw : w i = (n : ℝ) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    apply mul_left_cancel₀ hpi
    rw [← hn]; ring
  have hn0 : 0 ≤ n := by
    have : (0 : ℝ) ≤ (n : ℝ) := hw ▸ hnn
    exact_mod_cast this
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
  exact ⟨m, by simpa using hw⟩

theorem total_eval (e : Expr ι) (L : List ι) (w : ι → ℝ) :
    (Expr.add (.mul e e) (penSum L)).eval w = e.eval w * e.eval w + (L.map (penVal w)).sum := by
  simp [Expr.eval, penSum_eval]

end Rich223452

theorem OMA.solution : type_of% @OMA.S_mo_223452.main := by
  classical
  intro α S hS
  obtain ⟨β, p, hp⟩ := hS
  obtain ⟨e, he⟩ := Rich223452.poly_expr (ι := α ⊕ β) p.1 p.2
  refine ⟨β, Expr.add (.mul e e) (Rich223452.penSum (Rich223452.exprVars e).toList), fun v => ?_⟩
  rw [hp]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun b => (t b : ℝ), ?_⟩
    have hw : (Sum.elim (fun a => (v a : ℝ)) (fun b => (t b : ℝ))) =
        fun i => (((Sum.elim v t) i : ℕ) : ℝ) := by
      funext i
      cases i <;> rfl
    rw [Rich223452.total_eval, hw, he]
    have h0 : (p (Sum.elim v t) : ℝ) = 0 := by exact_mod_cast ht
    have hz : ((Rich223452.exprVars e).toList.map
        (Rich223452.penVal (fun i => (((Sum.elim v t) i : ℕ) : ℝ)))).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
      unfold Rich223452.penVal
      simp only [Nat.abs_cast]
      rw [mul_comm Real.pi, Real.sin_nat_mul_pi]
      simp
    have hpp : (p.1 (Sum.elim v t) : ℝ) = 0 := h0
    rw [hpp, hz]; simp
  · rintro ⟨x, hx⟩
    rw [Rich223452.total_eval] at hx
    set w : α ⊕ β → ℝ := Sum.elim (fun a => (v a : ℝ)) x with hwdef
    have hsq : 0 ≤ e.eval w * e.eval w := mul_self_nonneg _
    have hsum : 0 ≤ ((Rich223452.exprVars e).toList.map (Rich223452.penVal w)).sum :=
      List.sum_nonneg (fun y hy => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
        exact Rich223452.penVal_nonneg w k)
    have h1 : e.eval w * e.eval w = 0 := by linarith
    have h2 : ((Rich223452.exprVars e).toList.map (Rich223452.penVal w)).sum = 0 := by linarith
    have he0 : e.eval w = 0 := mul_self_eq_zero.mp h1
    have hz := Rich223452.sum_zero w _ h2
    refine ⟨fun b => if h : (Sum.inr b : α ⊕ β) ∈ Rich223452.exprVars e then
      (Rich223452.pen_zero w _ (hz _ (by simpa using h))).choose else 0, ?_⟩
    have hagree : ∀ i ∈ Rich223452.exprVars e, w i = (((Sum.elim v (fun b =>
        if h : (Sum.inr b : α ⊕ β) ∈ Rich223452.exprVars e then
          (Rich223452.pen_zero w _ (hz _ (by simpa using h))).choose else 0)) i : ℕ) : ℝ) := by
      intro i hi
      cases i with
      | inl a => rfl
      | inr b =>
        simp only [Sum.elim_inr, dif_pos hi]
        exact (Rich223452.pen_zero w _ (hz _ (by simpa using hi))).choose_spec
    have := he (Sum.elim v (fun b =>
        if h : (Sum.inr b : α ⊕ β) ∈ Rich223452.exprVars e then
          (Rich223452.pen_zero w _ (hz _ (by simpa using h))).choose else 0))
    rw [← Rich223452.eval_congr e w _ hagree, he0] at this
    exact_mod_cast this.symm
