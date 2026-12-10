import OMAStatements.S_mo_239441

/-
Crux. For every field k, every natural number n, every list L of pencil charts over k,
and every list D of natural numbers matching L in length, suppose each first generator
on L has the certificate given by its corresponding d in D. For d = 0 its constant
coefficient is nonzero. For d > 0 it has a nonzero linear coefficient in one variable
and a nonzero coefficient of the d-th power of the other variable. If L resolves in n
fixed-point blow-ups, then n is at most the sum of D.
-/

open MvPolynomial OMA.S_mo_239441

universe u v w

namespace OMA.ToricPencil

variable {k : Type u} [Field k]

private theorem coeff_map_monomial {σ : Type v} {τ : Type w}
    (p : MvPolynomial σ k) (φ : MvPolynomial σ k →+ MvPolynomial τ k)
    (E : (σ →₀ ℕ) → (τ →₀ ℕ))
    (hφ : ∀ s c, φ (monomial s c) = monomial (E s) c)
    (s : σ →₀ ℕ) (t : τ →₀ ℕ)
    (h : ∀ q ∈ p.support, E q = t ↔ q = s) :
    coeff t (φ p) = coeff s p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, coeff_sum, hφ, coeff_monomial]
  exact Finset.sum_congr rfl fun q hq => by simp only [h q hq]

private noncomputable def ex (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private theorem ex_zero (a b : ℕ) : ex a b 0 = a := by simp [ex]

private theorem ex_one (a b : ℕ) : ex a b 1 = b := by simp [ex]

private theorem ex_zero_zero : ex 0 0 = 0 := by simp [ex]

private theorem ex_eta (s : Fin 2 →₀ ℕ) : ex (s 0) (s 1) = s := by
  ext i
  fin_cases i <;> simp [ex_zero, ex_one]

private theorem ex_eq {a b c d : ℕ} : ex a b = ex c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa only [ex_zero, ex_one] using congrArg (fun s : Fin 2 →₀ ℕ => s 0) h,
      by simpa only [ex_zero, ex_one] using congrArg (fun s : Fin 2 →₀ ℕ => s 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem coeff_first_pullback (p : ChartPolynomial k) (a b : ℕ) :
    coeff (ex (a + b) b) (eval₂ C ![X 0, X 0 * X 1] p) = coeff (ex a b) p := by
  change coeff _ (eval₂Hom C ![X 0, X 0 * X 1] p) = _
  refine coeff_map_monomial p (eval₂Hom C ![X 0, X 0 * X 1]).toAddMonoidHom
    (fun s => ex (s 0 + s 1) (s 1)) ?_ _ _ ?_
  · intro s c
    change eval₂Hom C ![X 0, X 0 * X 1] (monomial s c) = _
    rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, ← mul_assoc,
      X_pow_eq_monomial, C, monomial_mul, ex]
    simp [C_mul_monomial, add_assoc]
  · intro s _
    calc
      _ ↔ s 0 = a ∧ s 1 = b := ex_eq.trans (by omega)
      _ ↔ _ := by rw [← ex_eq, ex_eta]

private theorem coeff_second_pullback (p : ChartPolynomial k) (a b : ℕ) :
    coeff (ex a (a + b)) (eval₂ C ![X 0 * X 1, X 1] p) = coeff (ex a b) p := by
  change coeff _ (eval₂Hom C ![X 0 * X 1, X 1] p) = _
  refine coeff_map_monomial p (eval₂Hom C ![X 0 * X 1, X 1]).toAddMonoidHom
    (fun s => ex (s 0) (s 0 + s 1)) ?_ _ _ ?_
  · intro s c
    change eval₂Hom C ![X 0 * X 1, X 1] (monomial s c) = _
    rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, mul_assoc,
      X_pow_eq_monomial, C, monomial_mul, ex]
    simp [C_mul_monomial, add_assoc]
  · intro s _
    calc
      _ ↔ s 0 = a ∧ s 1 = b := ex_eq.trans (by omega)
      _ ↔ _ := by rw [← ex_eq, ex_eta]

private theorem coeff_X_shift (p : ChartPolynomial k) (i : Fin 2) (s : Fin 2 →₀ ℕ) :
    coeff (Finsupp.single i 1 + s) (X i * p) = coeff s p := by
  rw [X, coeff_monomial_mul]
  simp

private theorem shift_first (a b : ℕ) :
    Finsupp.single 0 1 + ex a b = ex (a + 1) b := by
  ext i
  fin_cases i <;> simp [ex_zero, ex_one, Nat.add_comm]

private theorem shift_second (a b : ℕ) :
    Finsupp.single 1 1 + ex a b = ex a (b + 1) := by
  ext i
  fin_cases i <;> simp [ex_zero, ex_one, Nat.add_comm]

private theorem coeff_first {p q : ChartPolynomial k}
    (h : X 0 * q = eval₂ C ![X 0, X 0 * X 1] p)
    (a b c : ℕ) (hc : c + 1 = a + b) :
    coeff (ex c b) q = coeff (ex a b) p := by
  rw [← coeff_X_shift q 0 (ex c b), shift_first, hc, h, coeff_first_pullback]

private theorem coeff_second {p q : ChartPolynomial k}
    (h : X 1 * q = eval₂ C ![X 0 * X 1, X 1] p)
    (a b c : ℕ) (hc : c + 1 = a + b) :
    coeff (ex a c) q = coeff (ex a b) p := by
  rw [← coeff_X_shift q 1 (ex a c), shift_second, hc, h, coeff_second_pullback]

-- A nonzero linear term determines the only child chart which can remain a base chart.
private inductive ChartBudget (chart : PencilChart k) : ℕ → Prop
  | constant (h : coeff 0 chart.1 ≠ 0) : ChartBudget chart 0
  | tangentX {d : ℕ} (h₁ : coeff (ex 1 0) chart.1 ≠ 0)
      (h₂ : coeff (ex 0 (d + 1)) chart.1 ≠ 0) : ChartBudget chart (d + 1)
  | tangentY {d : ℕ} (h₁ : coeff (ex 0 1) chart.1 ≠ 0)
      (h₂ : coeff (ex (d + 1) 0) chart.1 ≠ 0) : ChartBudget chart (d + 1)

private theorem chart_budget_blowup {chart first second : PencilChart k}
    {d : ℕ} (hd : ChartBudget chart d) (hb : IsBasePoint chart 0)
    (h : IsBlowupChartPair chart first second) :
    ∃ a b, ChartBudget first a ∧ ChartBudget second b ∧ a + b + 1 = d := by
  rcases h with ⟨hf, _, hs, _⟩
  cases hd with
  | constant hc =>
    exact (hc (by simpa only [eval_zero, constantCoeff_eq] using hb.1)).elim
  | @tangentX d hx hy =>
    have hf₀ : coeff (ex 0 0) first.1 ≠ 0 :=
      (coeff_first hf 1 0 0 (by omega)).trans_ne hx
    have hs₁ : coeff (ex 1 0) second.1 ≠ 0 :=
      (coeff_second hs 1 0 0 (by omega)).trans_ne hx
    have hs₂ : coeff (ex 0 d) second.1 ≠ 0 :=
      (coeff_second hs 0 (d + 1) d (by omega)).trans_ne hy
    refine ⟨0, d, .constant (by simpa only [ex_zero_zero] using hf₀), ?_, by omega⟩
    cases d with
    | zero => exact .constant (by simpa only [ex_zero_zero] using hs₂)
    | succ d => exact .tangentX hs₁ hs₂
  | @tangentY d hy hx =>
    have hs₀ : coeff (ex 0 0) second.1 ≠ 0 :=
      (coeff_second hs 0 1 0 (by omega)).trans_ne hy
    have hf₁ : coeff (ex 0 1) first.1 ≠ 0 :=
      (coeff_first hf 0 1 0 (by omega)).trans_ne hy
    have hf₂ : coeff (ex d 0) first.1 ≠ 0 :=
      (coeff_first hf (d + 1) 0 d (by omega)).trans_ne hx
    refine ⟨d, 0, ?_, .constant (by simpa only [ex_zero_zero] using hs₀), by omega⟩
    cases d with
    | zero => exact .constant (by simpa only [ex_zero_zero] using hf₂)
    | succ d => exact .tangentY hf₁ hf₂

private theorem split_budgets {before after : List (PencilChart k)} {ds : List ℕ}
    (h : List.Forall₂ ChartBudget (before ++ after) ds) :
    ∃ bs as, ds = bs ++ as ∧ List.Forall₂ ChartBudget before bs ∧
      List.Forall₂ ChartBudget after as := by
  induction before generalizing ds with
  | nil => exact ⟨[], ds, rfl, .nil, h⟩
  | cons chart before ih =>
    cases h with
    | @cons _ d _ ds hd hrest =>
      obtain ⟨bs, as, rfl, hbs, has⟩ := ih hrest
      exact ⟨d :: bs, as, rfl, .cons hd hbs, has⟩

private theorem resolution_le_budget {n : ℕ} {charts : List (PencilChart k)}
    (h : ResolvesAtFixedPoints n charts) {ds : List ℕ}
    (hds : List.Forall₂ ChartBudget charts ds) : n ≤ ds.sum := by
  induction h generalizing ds with
  | done => exact Nat.zero_le _
  | @blowup n before after chart first second hbase hpair _ ih =>
    obtain ⟨bs, tail, rfl, hbs, htail⟩ := split_budgets hds
    cases htail with
    | @cons _ d _ as hd has =>
      obtain ⟨a, b, ha, hb, hab⟩ := chart_budget_blowup hd hbase hpair
      have hbound := ih (List.rel_append hbs (.cons ha (.cons hb has)))
      simp only [List.sum_append, List.sum_cons] at hbound ⊢
      omega

private theorem cycle_prod {A : Type*} [CommMonoid A] (v : Fin 3 → A) (i : Fin 3) :
    ∏ j, v j = v i * v (i + 1) * v (i + 2) := by
  rw [Fin.prod_univ_three]
  fin_cases i
  · rfl
  · change v 0 * v 1 * v 2 = v 1 * v 2 * v 0
    ac_rfl
  · change v 0 * v 1 * v 2 = v 2 * v 0 * v 1
    ac_rfl

private theorem cycle_sum (s : Fin 3 →₀ ℕ) (i : Fin 3) :
    s.sum (fun _ n => n) = s i + s (i + 1) + s (i + 2) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
  fin_cases i
  · rfl
  · change s 0 + s 1 + s 2 = s 1 + s 2 + s 0
    omega
  · change s 0 + s 1 + s 2 = s 2 + s 0 + s 1
    omega

private theorem cycle_cases : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide
private theorem next_ne : ∀ i : Fin 3, i + 1 ≠ i := by decide
private theorem last_ne : ∀ i : Fin 3, i + 2 ≠ i := by decide
private theorem last_ne_next : ∀ i : Fin 3, i + 2 ≠ i + 1 := by decide

private theorem cycle_ext {s t : Fin 3 →₀ ℕ} {i : Fin 3}
    (h₀ : s i = t i) (h₁ : s (i + 1) = t (i + 1)) (h₂ : s (i + 2) = t (i + 2)) :
    s = t := by
  ext j
  rcases cycle_cases i j with rfl | rfl | rfl
  · exact h₀
  · exact h₁
  · exact h₂

private theorem support_degree {f : CubicPolynomial k} {d : ℕ}
    (hf : f.IsHomogeneous d) {s : Fin 3 →₀ ℕ} (hs : s ∈ f.support) (i : Fin 3) :
    s i + s (i + 1) + s (i + 2) = d := by
  rw [← cycle_sum]
  change s.degree = d
  by_contra h
  exact (mem_support_iff.mp hs) (hf.coeff_eq_zero h)

private theorem coeff_dehomogenize_at {f : CubicPolynomial k} {d : ℕ}
    (hf : f.IsHomogeneous d) (i : Fin 3) (s : Fin 3 →₀ ℕ)
    (hd : s i + s (i + 1) + s (i + 2) = d) :
    coeff (ex (s (i + 1)) (s (i + 2))) (dehomogenize i f) = coeff s f := by
  let v : Fin 3 → ChartPolynomial k :=
    fun j => if j = i then 1 else if j = i + 1 then X 0 else X 1
  change coeff _ (eval₂Hom C v f) = _
  refine coeff_map_monomial f (eval₂Hom C v).toAddMonoidHom
    (fun q => ex (q (i + 1)) (q (i + 2))) ?_ _ _ ?_
  · intro q c
    change eval₂Hom C v (monomial q c) = _
    rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), cycle_prod _ i]
    simp [v, X_pow_eq_monomial, monomial_mul,
      C_mul_monomial, ex]
  · intro q hq
    rw [ex_eq]
    constructor
    · rintro ⟨h₁, h₂⟩
      have hqdeg := support_degree hf hq i
      exact cycle_ext (by omega) h₁ h₂
    · rintro rfl
      exact ⟨rfl, rfl⟩

private def vertex (i : Fin 3) (j : Fin 3) : k := if j = i then 1 else 0

private theorem vertex_ne_zero (i : Fin 3) : (vertex i : Fin 3 → k) ≠ 0 := by
  intro h
  have hi := congrArg (fun p : Fin 3 → k => p i) h
  simp [vertex] at hi

private theorem eval_vertex_monomial (i : Fin 3) (s : Fin 3 →₀ ℕ) (c : k) :
    eval (vertex i) (monomial s c) =
      if s (i + 1) = 0 ∧ s (i + 2) = 0 then c else 0 := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), cycle_prod _ i]
  by_cases h₁ : s (i + 1) = 0 <;> by_cases h₂ : s (i + 2) = 0
    <;> simp [vertex, h₁, h₂, zero_pow]

private theorem eval_vertex_homogeneous {f : CubicPolynomial k} {d : ℕ}
    (hf : f.IsHomogeneous d) (i : Fin 3) :
    eval (vertex i) f = coeff (Finsupp.single i d) f := by
  classical
  conv_lhs => rw [f.as_sum]
  simp only [map_sum, eval_vertex_monomial]
  rw [Finset.sum_eq_single (Finsupp.single i d)]
  · simp
  · intro s hs hne
    have h : ¬ (s (i + 1) = 0 ∧ s (i + 2) = 0) := by
      rintro ⟨h₁, h₂⟩
      have hdeg := support_degree hf hs i
      apply hne
      apply cycle_ext (i := i)
      · simpa using (show s i = d by omega)
      · simpa [Finsupp.single_apply, next_ne] using h₁
      · simpa [Finsupp.single_apply, last_ne] using h₂
    simp [h]
  · intro hs
    rw [notMem_support_iff] at hs
    simp [hs]

private theorem coeff_pderiv_shift (f : CubicPolynomial k) (j : Fin 3) (s : Fin 3 →₀ ℕ) :
    coeff s (pderiv j f) =
      coeff (Finsupp.single j 1 + s) f * (((Finsupp.single j 1 + s : Fin 3 →₀ ℕ) j : ℕ) : k) := by
  induction f using MvPolynomial.induction_on' with
  | monomial t c =>
    rw [pderiv_monomial, coeff_monomial, coeff_monomial]
    by_cases ht : t = Finsupp.single j 1 + s
    · subst t
      simp
    · by_cases hz : t j = 0
      · simp [hz, ht]
      · have ht' : t - Finsupp.single j 1 ≠ s := by
          intro he
          apply ht
          have hle : Finsupp.single j 1 ≤ t := Finsupp.single_le_iff.mpr (by omega)
          rw [add_comm, ← he, tsub_add_cancel_of_le hle]
        simp [ht, ht']
  | add p q hp hq =>
    simp only [map_add, coeff_add, hp, hq, add_mul]

private theorem chart_constant_eq {f : CubicPolynomial k} (hf : f.IsHomogeneous 3)
    (i : Fin 3) : coeff 0 (dehomogenize i f) = eval (vertex i) f := by
  rw [eval_vertex_homogeneous hf]
  simpa [Finsupp.single_apply, next_ne, last_ne, ex_zero_zero] using
    coeff_dehomogenize_at hf i (Finsupp.single i 3)
      (by simp)

private theorem chart_linear {f : CubicPolynomial k} (hf : SmoothCubic f) (i : Fin 3)
    (h₀ : coeff 0 (dehomogenize i f) = 0) :
    coeff (ex 1 0) (dehomogenize i f) ≠ 0 ∨ coeff (ex 0 1) (dehomogenize i f) ≠ 0 := by
  rw [chart_constant_eq hf.1 i] at h₀
  obtain ⟨j, hj⟩ := hf.2.2 (vertex i) (vertex_ne_zero i) h₀
  rw [eval_vertex_homogeneous (hf.1.pderiv (i := j)), coeff_pderiv_shift] at hj
  have hn : coeff (Finsupp.single j 1 + Finsupp.single i 2) f ≠ 0 :=
    fun h => hj (by simp [h])
  rcases cycle_cases i j with rfl | rfl | rfl
  · rw [eval_vertex_homogeneous hf.1] at h₀
    exact (hn (by simpa [← Finsupp.single_add] using h₀)).elim
  · left
    simpa [Finsupp.single_apply, next_ne, last_ne, last_ne_next, Ne.symm] using
      (coeff_dehomogenize_at hf.1 i
        (Finsupp.single (i + 1) 1 + Finsupp.single i 2)
        (by simp)).trans_ne hn
  · right
    simpa [Finsupp.single_apply, next_ne, last_ne, last_ne_next, Ne.symm] using
      (coeff_dehomogenize_at hf.1 i
        (Finsupp.single (i + 2) 1 + Finsupp.single i 2)
        (by simp)).trans_ne hn

private theorem axis_support {f : CubicPolynomial k} (hf : SmoothCubic f) (j : Fin 3) :
    ∃ s ∈ f.support, s j = 0 := by
  classical
  by_contra! h
  have hdiv : X j ∣ f := by
    conv_rhs => rw [f.as_sum]
    apply Finset.dvd_sum
    intro s hs
    have hle : Finsupp.single j 1 ≤ s := Finsupp.single_le_iff.mpr (by
      have := h s hs
      omega)
    refine ⟨monomial (s - Finsupp.single j 1) (coeff s f), ?_⟩
    rw [X, monomial_mul, add_comm, tsub_add_cancel_of_le hle, one_mul]
  obtain ⟨q, hq⟩ := hdiv
  have hqu : IsUnit q := (hf.2.1.isUnit_or_isUnit hq).resolve_left (by
    intro hx
    have := (isUnit_iff_totalDegree_of_isReduced.mp hx).2
    rw [totalDegree_X] at this
    contradiction)
  have hd := hf.1.totalDegree hf.2.1.ne_zero
  have hq₀ := (isUnit_iff_totalDegree_of_isReduced.mp hqu).2
  rw [hq, totalDegree_mul_of_isDomain (X_ne_zero j) hqu.ne_zero, totalDegree_X, hq₀] at hd
  contradiction

-- If every vertex lies on the cubic, no pure cube occurs in its support.
private theorem axis_bound {f : CubicPolynomial k} (hf : f.IsHomogeneous 3)
    {s : Fin 3 →₀ ℕ} (hs : s ∈ f.support) (i : Fin 3)
    (hall : ∀ j, coeff 0 (dehomogenize j f) = 0) : s i ≤ 2 := by
  have hdeg := support_degree hf hs i
  by_contra! hn
  have hEq : s = Finsupp.single i 3 := by
    apply cycle_ext (i := i)
    · simpa using (show s i = 3 by omega)
    · simpa [Finsupp.single_apply, next_ne] using (show s (i + 1) = 0 by omega)
    · simpa [Finsupp.single_apply, last_ne] using (show s (i + 2) = 0 by omega)
  have hzero := hall i
  rw [chart_constant_eq hf, eval_vertex_homogeneous hf, ← hEq] at hzero
  exact (mem_support_iff.mp hs) hzero

private theorem initial_budget {f g : CubicPolynomial k} (hf : SmoothCubic f) (i : Fin 3) :
    ∃ d, ChartBudget (dehomogenize i f, dehomogenize i g) d ∧ d ≤ 3 ∧
      (coeff 0 (dehomogenize i f) ≠ 0 → d = 0) ∧
      ((∀ j, coeff 0 (dehomogenize j f) = 0) → d ≤ 2) := by
  by_cases h₀ : coeff 0 (dehomogenize i f) = 0
  · rcases chart_linear hf i h₀ with hx | hy
    · obtain ⟨s, hs, hsx⟩ := axis_support hf (i + 1)
      have hdeg := support_degree hf.1 hs i
      have hterm := (coeff_dehomogenize_at hf.1 i s hdeg).trans_ne (mem_support_iff.mp hs)
      rw [hsx] at hterm
      cases hsy : s (i + 2) with
      | zero =>
        rw [hsy, ex_zero_zero] at hterm
        contradiction
      | succ a =>
        rw [hsy] at hterm
        exact ⟨a + 1, .tangentX hx hterm, by omega, fun hn => (hn h₀).elim,
          fun hall => hsy ▸ axis_bound hf.1 hs (i + 2) hall⟩
    · obtain ⟨s, hs, hsy⟩ := axis_support hf (i + 2)
      have hdeg := support_degree hf.1 hs i
      have hterm := (coeff_dehomogenize_at hf.1 i s hdeg).trans_ne (mem_support_iff.mp hs)
      rw [hsy] at hterm
      cases hsx : s (i + 1) with
      | zero =>
        rw [hsx, ex_zero_zero] at hterm
        contradiction
      | succ a =>
        rw [hsx] at hterm
        exact ⟨a + 1, .tangentY hy hterm, by omega, fun hn => (hn h₀).elim,
          fun hall => hsx ▸ axis_bound hf.1 hs (i + 1) hall⟩
  · exact ⟨0, .constant h₀, by omega, fun _ => rfl, fun _ => by omega⟩

-- One chart costs zero if its vertex is off the cubic. Otherwise each chart costs at most two.
private theorem cubic_chart_budgets {f g : CubicPolynomial k} (hf : SmoothCubic f) :
    ∃ ds : List ℕ, List.Forall₂ ChartBudget
      (List.ofFn fun i => (dehomogenize i f, dehomogenize i g)) ds ∧ ds.sum ≤ 6 := by
  classical
  choose d hcert h3 hzero h2 using fun i : Fin 3 => initial_budget (g := g) hf i
  refine ⟨List.ofFn d, ?_, ?_⟩
  · simp only [List.ofFn_succ, List.ofFn_zero]
    exact .cons (hcert 0) (.cons (hcert 1) (.cons (hcert 2) .nil))
  · rw [List.sum_ofFn, Fin.sum_univ_three]
    by_cases hall : ∀ j, coeff 0 (dehomogenize j f) = 0
    · have h₀ := h2 0 hall
      have h₁ := h2 1 hall
      have h₂ := h2 2 hall
      omega
    · obtain ⟨i, hi⟩ := not_forall.mp hall
      have hz := hzero i hi
      have h₀ := h3 0
      have h₁ := h3 1
      have h₂ := h3 2
      fin_cases i
      · change d 0 = 0 at hz
        omega
      · change d 1 = 0 at hz
        omega
      · change d 2 = 0 at hz
        omega

end OMA.ToricPencil

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239441.main) := by
  rintro ⟨k, hk, _, f, g, hf, _, _, h⟩
  let _ : Field k := hk
  obtain ⟨ds, hds, hsum⟩ := OMA.ToricPencil.cubic_chart_budgets (g := g) hf
  have hbound := OMA.ToricPencil.resolution_le_budget h hds
  omega
