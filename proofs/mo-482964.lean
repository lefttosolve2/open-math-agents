import OMAStatements.S_mo_482964

/-!
Proof of the Sibson Rényi mutual information optimization guarantees:
1. Reparametrization `s = 1 / α` expresses `logObjective` in terms of `sibson`.
2. On `(0, 1)`, the derivative of `s ↦ log ∑_y (∑_x p_x W_{xy}^{1/s})^s` is a convex
   combination of `-KL(q_y ‖ p)` terms, hence lies in `[-log(1/m), 0]`, giving the
   Lipschitz bound `L` on `[0, 1 - η]`.
3. Continuity on `[0, 1 - η]` (with `0 ≤ log ∑_y (∑_x p_x W_{xy}^{1/s})^s ≤ log M` and
   the linear lower bound `s log m + log M`) yields a minimizer `s₀ ∈ [0, 1 - η]`, while
   beyond `1 - η` the `-log(1 - s)/2` term forces the objective above `log M = value 0`.
4. Continuity/Lipschitzness near `0` gives near-minimizers in `(0, 1)`, and grid rounding
   on `[0, 1 - η]` gives the `L / N` error bound.
-/

namespace OMA.P_mo_482964

open scoped BigOperators

private noncomputable def maxRow {A B : Type*} [Fintype A] [Nonempty A]
    (W : A → B → ℝ) (y : B) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x => W x y)

private noncomputable def uTerm {A B : Type*} [Fintype A]
    (p : A → ℝ) (W : A → B → ℝ) (y : B) (s : ℝ) : ℝ :=
  (∑ x : A, p x * (W x y) ^ s⁻¹) ^ s

private noncomputable def ZFun {A B : Type*} [Fintype A] [Fintype B]
    (p : A → ℝ) (W : A → B → ℝ) (s : ℝ) : ℝ :=
  ∑ y : B, uTerm p W y s

private noncomputable def FFun {A B : Type*} [Fintype A] [Fintype B]
    (p : A → ℝ) (W : A → B → ℝ) (s : ℝ) : ℝ :=
  Real.log (ZFun p W s)

private lemma maxRow_nonneg {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    {W : A → B → ℝ} (hW : ∀ x, OMA.S_mo_482964.IsPMF (W x)) (y : B) :
    0 ≤ maxRow W y := by
  let x₀ : A := Classical.arbitrary A
  exact le_trans ((hW x₀).1 y) (Finset.le_sup' (fun x => W x y) (Finset.mem_univ x₀))

private lemma le_maxRow {A B : Type*} [Fintype A] [Nonempty A]
    (W : A → B → ℝ) (x : A) (y : B) : W x y ≤ maxRow W y :=
  Finset.le_sup' (fun a => W a y) (Finset.mem_univ x)

private lemma m_le_one {A : Type*} [Fintype A] [Nonempty A]
    {p : A → ℝ} {m : ℝ} (hp : OMA.S_mo_482964.IsPMF p) (hpm : ∀ x, m ≤ p x) :
    m ≤ 1 := by
  let x₀ : A := Classical.arbitrary A
  calc
    m ≤ p x₀ := hpm x₀
    _ ≤ ∑ x : A, p x := Finset.single_le_sum (fun x _ => hp.1 x) (Finset.mem_univ x₀)
    _ = 1 := hp.2

private lemma one_le_infinityBound {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    {W : A → B → ℝ} (hW : ∀ x, OMA.S_mo_482964.IsPMF (W x)) :
    1 ≤ OMA.S_mo_482964.infinityBound W := by
  let x₀ : A := Classical.arbitrary A
  calc
    1 = ∑ y : B, W x₀ y := (hW x₀).2.symm
    _ ≤ ∑ y : B, Finset.univ.sup' Finset.univ_nonempty (fun x => W x y) :=
      Finset.sum_le_sum (fun y _ => Finset.le_sup' (fun x => W x y) (Finset.mem_univ x₀))
    _ = OMA.S_mo_482964.infinityBound W := rfl

private lemma uTerm_nonneg {A B : Type*} [Fintype A] [Fintype B]
    {p : A → ℝ} {W : A → B → ℝ} (hp : OMA.S_mo_482964.IsPMF p)
    (hW : ∀ x, OMA.S_mo_482964.IsPMF (W x)) (y : B) (s : ℝ) :
    0 ≤ uTerm p W y s := by
  apply Real.rpow_nonneg
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hp.1 x) (Real.rpow_nonneg ((hW x).1 y) _))

private lemma uTerm_le_maxRow {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    {p : A → ℝ} {W : A → B → ℝ} (hp : OMA.S_mo_482964.IsPMF p)
    (hW : ∀ x, OMA.S_mo_482964.IsPMF (W x)) {s : ℝ} (hs : 0 < s) (y : B) :
    uTerm p W y s ≤ maxRow W y := by
  have hsum : ∑ x : A, p x * (W x y) ^ s⁻¹ ≤ (maxRow W y) ^ s⁻¹ := by
    calc
      ∑ x : A, p x * (W x y) ^ s⁻¹
          ≤ ∑ x : A, p x * (maxRow W y) ^ s⁻¹ := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (hp.1 x)
        exact Real.rpow_le_rpow ((hW x).1 y) (le_maxRow W x y) (inv_pos.mpr hs).le
      _ = (∑ x : A, p x) * (maxRow W y) ^ s⁻¹ := (Finset.sum_mul _ _ _).symm
      _ = (maxRow W y) ^ s⁻¹ := by rw [hp.2, one_mul]
  calc
    uTerm p W y s = (∑ x : A, p x * (W x y) ^ s⁻¹) ^ s := rfl
    _ ≤ ((maxRow W y) ^ s⁻¹) ^ s :=
      Real.rpow_le_rpow
        (Finset.sum_nonneg (fun x _ => mul_nonneg (hp.1 x) (Real.rpow_nonneg ((hW x).1 y) _)))
        hsum hs.le
    _ = maxRow W y := by
      rw [← Real.rpow_mul (maxRow_nonneg hW y), inv_mul_cancel₀ hs.ne', Real.rpow_one]

private lemma m_rpow_mul_maxRow_le_uTerm {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    {p : A → ℝ} {W : A → B → ℝ} {m s : ℝ} (hp : OMA.S_mo_482964.IsPMF p)
    (hW : ∀ x, OMA.S_mo_482964.IsPMF (W x)) (hm0 : 0 < m) (hpm : ∀ x, m ≤ p x)
    (hs : 0 < s) (y : B) :
    m ^ s * maxRow W y ≤ uTerm p W y s := by
  obtain ⟨x₀, _, hx₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x : A => W x y)
  have hx₀' : maxRow W y = W x₀ y := hx₀
  have h1 : m * (maxRow W y) ^ s⁻¹ ≤ ∑ x : A, p x * (W x y) ^ s⁻¹ := by
    calc
      m * (maxRow W y) ^ s⁻¹
          ≤ p x₀ * (W x₀ y) ^ s⁻¹ := by
        rw [hx₀']
        exact mul_le_mul_of_nonneg_right (hpm x₀) (Real.rpow_nonneg ((hW x₀).1 y) _)
      _ ≤ ∑ x : A, p x * (W x y) ^ s⁻¹ :=
        Finset.single_le_sum
          (fun x _ => mul_nonneg (hp.1 x) (Real.rpow_nonneg ((hW x).1 y) _))
          (Finset.mem_univ x₀)
  calc
    m ^ s * maxRow W y
        = m ^ s * ((maxRow W y) ^ s⁻¹) ^ s := by
      rw [← Real.rpow_mul (maxRow_nonneg hW y), inv_mul_cancel₀ hs.ne', Real.rpow_one]
    _ = (m * (maxRow W y) ^ s⁻¹) ^ s :=
      (Real.mul_rpow hm0.le (Real.rpow_nonneg (maxRow_nonneg hW y) _)).symm
    _ ≤ (∑ x : A, p x * (W x y) ^ s⁻¹) ^ s :=
      Real.rpow_le_rpow
        (mul_nonneg hm0.le (Real.rpow_nonneg (maxRow_nonneg hW y) _)) h1 hs.le

private lemma avg_le_uTerm {A B : Type*} [Fintype A] [Fintype B]
    {p : A → ℝ} {W : A → B → ℝ} {m s : ℝ} (hp : OMA.S_mo_482964.IsPMF p)
    (hW : ∀ x, OMA.S_mo_482964.IsPMF (W x)) (hm0 : 0 < m) (hpm : ∀ x, m ≤ p x)
    (hs0 : 0 < s) (hs1 : s < 1) (y : B) :
    ∑ x : A, p x * W x y ≤ uTerm p W y s := by
  let q₁ : ℝ := 1 / s
  let q₂ : ℝ := 1 / (1 - s)
  have hq₁ : 1 < q₁ := by
    dsimp [q₁]
    rw [one_lt_div hs0]
    exact hs1
  have hq_sum : q₁⁻¹ + q₂⁻¹ = 1 := by
    dsimp [q₁, q₂]
    field_simp
    ring
  have hq : q₁.HolderConjugate q₂ := Real.holderConjugate_iff.mpr ⟨hq₁, hq_sum⟩
  have hHolder := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset A)
    (f := fun x => p x ^ s * W x y) (g := fun x => p x ^ (1 - s)) hq
    (fun x _ => mul_nonneg (Real.rpow_nonneg (hp.1 x) _) ((hW x).1 y))
    (fun x _ => Real.rpow_nonneg (hp.1 x) _)
  have h_lhs : ∑ x : A, (p x ^ s * W x y) * p x ^ (1 - s) = ∑ x : A, p x * W x y := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hpx : 0 < p x := lt_of_lt_of_le hm0 (hpm x)
    calc
      (p x ^ s * W x y) * p x ^ (1 - s)
          = (p x ^ s * p x ^ (1 - s)) * W x y := by ring
      _ = p x ^ (s + (1 - s)) * W x y := by rw [← Real.rpow_add hpx]
      _ = p x * W x y := by rw [add_sub_cancel, Real.rpow_one]
  have h_f_pow : ∑ x : A, (p x ^ s * W x y) ^ q₁ = ∑ x : A, p x * (W x y) ^ s⁻¹ := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Real.mul_rpow (Real.rpow_nonneg (hp.1 x) _) ((hW x).1 y),
      ← Real.rpow_mul (hp.1 x)]
    have hsq : s * q₁ = 1 := by
      dsimp [q₁]
      field_simp
    have hq₁_eq : q₁ = s⁻¹ := by
      dsimp [q₁]
      ring
    rw [hsq, Real.rpow_one, hq₁_eq]
  have h_g_pow : ∑ x : A, (p x ^ (1 - s)) ^ q₂ = 1 := by
    have h_eq : ∑ x : A, (p x ^ (1 - s)) ^ q₂ = ∑ x : A, p x := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Real.rpow_mul (hp.1 x)]
      have hsq : (1 - s) * q₂ = 1 := by
        dsimp [q₂]
        field_simp [(sub_pos.mpr hs1).ne']
      rw [hsq, Real.rpow_one]
    rw [h_eq, hp.2]
  have h1q₁ : 1 / q₁ = s := by
    dsimp [q₁]
    field_simp [hs0.ne']
  rw [h_lhs, h_f_pow, h_g_pow, Real.one_rpow, mul_one, h1q₁] at hHolder
  exact hHolder

private lemma ZFun_bounds {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    {p : A → ℝ} {W : A → B → ℝ} {m s : ℝ} (hp : OMA.S_mo_482964.IsPMF p)
    (hW : ∀ x, OMA.S_mo_482964.IsPMF (W x)) (hm0 : 0 < m) (hpm : ∀ x, m ≤ p x)
    (hs0 : 0 < s) (hs1 : s < 1) :
    1 ≤ ZFun p W s ∧ ZFun p W s ≤ OMA.S_mo_482964.infinityBound W ∧
      m ^ s * OMA.S_mo_482964.infinityBound W ≤ ZFun p W s := by
  refine ⟨?_, ?_, ?_⟩
  · calc
      1 = ∑ x : A, p x * 1 := by simp [hp.2]
      _ = ∑ x : A, p x * (∑ y : B, W x y) := by simp [(hW _).2]
      _ = ∑ x : A, ∑ y : B, p x * W x y := by simp [Finset.mul_sum]
      _ = ∑ y : B, ∑ x : A, p x * W x y := Finset.sum_comm
      _ ≤ ∑ y : B, uTerm p W y s :=
        Finset.sum_le_sum (fun y _ => avg_le_uTerm hp hW hm0 hpm hs0 hs1 y)
  · calc
      ZFun p W s = ∑ y : B, uTerm p W y s := rfl
      _ ≤ ∑ y : B, maxRow W y :=
        Finset.sum_le_sum (fun y _ => uTerm_le_maxRow hp hW hs0 y)
      _ = OMA.S_mo_482964.infinityBound W := rfl
  · calc
      m ^ s * OMA.S_mo_482964.infinityBound W
          = ∑ y : B, m ^ s * maxRow W y := by
        simp [OMA.S_mo_482964.infinityBound, maxRow, Finset.mul_sum]
      _ ≤ ∑ y : B, uTerm p W y s :=
        Finset.sum_le_sum (fun y _ => m_rpow_mul_maxRow_le_uTerm hp hW hm0 hpm hs0 y)

private lemma FFun_bounds {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    {p : A → ℝ} {W : A → B → ℝ} {m s : ℝ} (hp : OMA.S_mo_482964.IsPMF p)
    (hW : ∀ x, OMA.S_mo_482964.IsPMF (W x)) (hm0 : 0 < m) (hpm : ∀ x, m ≤ p x)
    (hs0 : 0 < s) (hs1 : s < 1) :
    0 ≤ FFun p W s ∧
      FFun p W s ≤ Real.log (OMA.S_mo_482964.infinityBound W) ∧
      s * Real.log m + Real.log (OMA.S_mo_482964.infinityBound W) ≤ FFun p W s := by
  obtain ⟨h1, h2, h3⟩ := ZFun_bounds hp hW hm0 hpm hs0 hs1
  have hZpos : 0 < ZFun p W s := lt_of_lt_of_le one_pos h1
  have hMpos : 0 < OMA.S_mo_482964.infinityBound W :=
    lt_of_lt_of_le one_pos (one_le_infinityBound hW)
  refine ⟨?_, ?_, ?_⟩
  · exact Real.log_nonneg h1
  · exact Real.log_le_log hZpos h2
  · calc
      s * Real.log m + Real.log (OMA.S_mo_482964.infinityBound W)
          = Real.log (m ^ s) + Real.log (OMA.S_mo_482964.infinityBound W) := by
        rw [Real.log_rpow hm0]
      _ = Real.log (m ^ s * OMA.S_mo_482964.infinityBound W) :=
        (Real.log_mul (Real.rpow_pos_of_pos hm0 s).ne' hMpos.ne').symm
      _ ≤ Real.log (ZFun p W s) :=
        Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hm0 s) hMpos) h3

private lemma hasDerivAt_uTerm {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    {p : A → ℝ} {W : A → B → ℝ} {m s : ℝ} (hp : OMA.S_mo_482964.IsPMF p)
    (hW : ∀ x, OMA.S_mo_482964.IsPMF (W x)) (hm0 : 0 < m) (hpm : ∀ x, m ≤ p x)
    (hs0 : 0 < s) (y : B) :
    ∃ u' : ℝ, HasDerivAt (uTerm p W y) u' s ∧
      -Real.log (1 / m) * uTerm p W y s ≤ u' ∧ u' ≤ 0 := by
  by_cases hy : maxRow W y = 0
  · refine ⟨0, ?_, ?_, le_rfl⟩
    · have hev : uTerm p W y =ᶠ[nhds s] fun _ => (0 : ℝ) := by
        refine Filter.eventually_of_mem (Ioi_mem_nhds hs0) (fun t ht => ?_)
        have hW0 : ∀ x : A, W x y = 0 := fun x =>
          le_antisymm (hy ▸ le_maxRow W x y) ((hW x).1 y)
        have hsum0 : ∑ x : A, p x * (W x y) ^ t⁻¹ = 0 := by
          apply Finset.sum_eq_zero
          intro x _
          rw [hW0 x, Real.zero_rpow (inv_pos.mpr ht).ne', mul_zero]
        dsimp [uTerm]
        rw [hsum0, Real.zero_rpow ht.ne']
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    · have hu0 : uTerm p W y s = 0 := by
        have hW0 : ∀ x : A, W x y = 0 := fun x =>
          le_antisymm (hy ▸ le_maxRow W x y) ((hW x).1 y)
        have hsum0 : ∑ x : A, p x * (W x y) ^ s⁻¹ = 0 := by
          apply Finset.sum_eq_zero
          intro x _
          rw [hW0 x, Real.zero_rpow (inv_pos.mpr hs0).ne', mul_zero]
        dsimp [uTerm]
        rw [hsum0, Real.zero_rpow hs0.ne']
      rw [hu0, mul_zero]
  · have hy_pos : 0 < maxRow W y := lt_of_le_of_ne (maxRow_nonneg hW y) (Ne.symm hy)
    let Ay : Finset A := Finset.univ.filter (fun x => 0 < W x y)
    have hAy_ne : Ay.Nonempty := by
      obtain ⟨x₀, _, hx₀⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x : A => W x y)
      refine ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, ?_⟩⟩
      rw [← hx₀]
      exact hy_pos
    let Sy : ℝ → ℝ := fun t => ∑ x ∈ Ay, p x * (W x y) ^ t⁻¹
    have hSy_pos : ∀ t, 0 < Sy t := by
      intro t
      refine Finset.sum_pos (fun x hx => ?_) hAy_ne
      have hWxy : 0 < W x y := (Finset.mem_filter.mp hx).2
      exact mul_pos (lt_of_lt_of_le hm0 (hpm x)) (Real.rpow_pos_of_pos hWxy _)
    have hSy_eq : ∀ {t : ℝ}, 0 < t → ∑ x : A, p x * (W x y) ^ t⁻¹ = Sy t := by
      intro t ht
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hx => ?_)
      have hWxy0 : W x y = 0 := by
        by_contra hne
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x,
          lt_of_le_of_ne ((hW x).1 y) (Ne.symm hne)⟩)
      rw [hWxy0, Real.zero_rpow (inv_pos.mpr ht).ne', mul_zero]
    let termDeriv : A → ℝ := fun x => p x * (Real.log (W x y) * (-(s ^ 2)⁻¹) * (W x y) ^ s⁻¹)
    have hterm_deriv : ∀ x ∈ Ay,
        HasDerivAt (fun t => p x * (W x y) ^ t⁻¹) (termDeriv x) s := by
      intro x hx
      have hWxy : 0 < W x y := (Finset.mem_filter.mp hx).2
      exact ((hasDerivAt_inv hs0.ne').const_rpow hWxy).const_mul (p x)
    let Sy' : ℝ := ∑ x ∈ Ay, termDeriv x
    have hSy_deriv : HasDerivAt Sy Sy' s := HasDerivAt.fun_sum hterm_deriv
    have hlogSy_deriv : HasDerivAt (fun t => t * Real.log (Sy t))
        (1 * Real.log (Sy s) + s * (Sy' / Sy s)) s :=
      (hasDerivAt_id s).mul (hSy_deriv.log (hSy_pos s).ne')
    let g' : ℝ := Real.log (Sy s) + s * (Sy' / Sy s)
    have hexp_deriv : HasDerivAt (fun t => Real.exp (t * Real.log (Sy t)))
        (Real.exp (s * Real.log (Sy s)) * g') s := by
      simpa [g', mul_comm] using hlogSy_deriv.exp
    have hev : uTerm p W y =ᶠ[nhds s] fun t => Real.exp (t * Real.log (Sy t)) := by
      refine Filter.eventually_of_mem (Ioi_mem_nhds hs0) (fun t ht => ?_)
      dsimp [uTerm]
      rw [hSy_eq ht, Real.rpow_def_of_pos (hSy_pos t), mul_comm]
    have hu_eq : uTerm p W y s = Real.exp (s * Real.log (Sy s)) := by
      dsimp [uTerm]
      rw [hSy_eq hs0, Real.rpow_def_of_pos (hSy_pos s), mul_comm]
    have hu_deriv : HasDerivAt (uTerm p W y) (uTerm p W y s * g') s := by
      rw [hu_eq]
      exact hexp_deriv.congr_of_eventuallyEq hev
    let q : A → ℝ := fun x => p x * (W x y) ^ s⁻¹ / Sy s
    have hq_pos : ∀ x ∈ Ay, 0 < q x := by
      intro x hx
      have hWxy : 0 < W x y := (Finset.mem_filter.mp hx).2
      exact div_pos (mul_pos (lt_of_lt_of_le hm0 (hpm x)) (Real.rpow_pos_of_pos hWxy _))
        (hSy_pos s)
    have hq_sum : ∑ x ∈ Ay, q x = 1 := by
      dsimp [q]
      rw [← Finset.sum_div]
      exact div_self (hSy_pos s).ne'
    have hq_le_one : ∀ x ∈ Ay, q x ≤ 1 := fun x hx => by
      rw [← hq_sum]
      exact Finset.single_le_sum (fun a ha => (hq_pos a ha).le) hx
    have hg'_eq : g' = ∑ x ∈ Ay, q x * Real.log (p x / q x) := by
      have h_term_eq : ∀ x ∈ Ay,
          q x * Real.log (p x / q x) =
            q x * Real.log (Sy s) + s * termDeriv x / Sy s := by
        intro x hx
        have hWxy : 0 < W x y := (Finset.mem_filter.mp hx).2
        have hpx : 0 < p x := lt_of_lt_of_le hm0 (hpm x)
        have h_pq : p x / q x = Sy s / (W x y) ^ s⁻¹ := by
          dsimp [q]
          field_simp [hpx.ne', (hSy_pos s).ne', (Real.rpow_pos_of_pos hWxy s⁻¹).ne']
        rw [h_pq, Real.log_div (hSy_pos s).ne' (Real.rpow_pos_of_pos hWxy s⁻¹).ne',
          Real.log_rpow hWxy]
        dsimp [q, termDeriv]
        field_simp [hs0.ne', (hSy_pos s).ne']
        ring
      symm
      calc
        ∑ x ∈ Ay, q x * Real.log (p x / q x)
            = ∑ x ∈ Ay, (q x * Real.log (Sy s) + s * termDeriv x / Sy s) :=
          Finset.sum_congr rfl h_term_eq
        _ = (∑ x ∈ Ay, q x * Real.log (Sy s)) + ∑ x ∈ Ay, s * termDeriv x / Sy s :=
          Finset.sum_add_distrib
        _ = (∑ x ∈ Ay, q x) * Real.log (Sy s) + s * ((∑ x ∈ Ay, termDeriv x) / Sy s) := by
          simp only [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum, mul_div_assoc]
        _ = Real.log (Sy s) + s * (Sy' / Sy s) := by rw [hq_sum, one_mul]
    refine ⟨uTerm p W y s * g', hu_deriv, ?_, ?_⟩
    · have hg'_ge : -Real.log (1 / m) ≤ g' := by
        rw [hg'_eq]
        calc
          -Real.log (1 / m) = (∑ x ∈ Ay, q x) * (-Real.log (1 / m)) := by
            rw [hq_sum, one_mul]
          _ = ∑ x ∈ Ay, q x * (-Real.log (1 / m)) := Finset.sum_mul _ _ _
          _ ≤ ∑ x ∈ Ay, q x * Real.log (p x / q x) := by
            refine Finset.sum_le_sum (fun x hx => ?_)
            refine mul_le_mul_of_nonneg_left ?_ (hq_pos x hx).le
            have hpx : 0 < p x := lt_of_lt_of_le hm0 (hpm x)
            rw [Real.log_div hpx.ne' (hq_pos x hx).ne', Real.log_div one_ne_zero hm0.ne',
              Real.log_one, zero_sub, neg_neg]
            have hlog_p : Real.log m ≤ Real.log (p x) := Real.log_le_log hm0 (hpm x)
            have hlog_q : Real.log (q x) ≤ 0 := Real.log_nonpos (hq_pos x hx).le (hq_le_one x hx)
            linarith
      rw [mul_comm (-Real.log (1 / m))]
      exact mul_le_mul_of_nonneg_left hg'_ge (uTerm_nonneg hp hW y s)
    · have hg'_le : g' ≤ 0 := by
        rw [hg'_eq]
        calc
          ∑ x ∈ Ay, q x * Real.log (p x / q x)
              ≤ ∑ x ∈ Ay, q x * (p x / q x - 1) := by
            refine Finset.sum_le_sum (fun x hx => ?_)
            refine mul_le_mul_of_nonneg_left ?_ (hq_pos x hx).le
            exact Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hm0 (hpm x)) (hq_pos x hx))
          _ = ∑ x ∈ Ay, (p x - q x) := by
            refine Finset.sum_congr rfl (fun x hx => ?_)
            field_simp [(hq_pos x hx).ne']
          _ = (∑ x ∈ Ay, p x) - ∑ x ∈ Ay, q x := by rw [Finset.sum_sub_distrib]
          _ ≤ (∑ x : A, p x) - 1 := by
            rw [hq_sum]
            exact sub_le_sub_right
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ay)
                (fun x _ _ => hp.1 x)) 1
          _ = 0 := by rw [hp.2, sub_self]
      exact mul_nonpos_of_nonneg_of_nonpos (uTerm_nonneg hp hW y s) hg'_le

private lemma hasDerivAt_FFun {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    {p : A → ℝ} {W : A → B → ℝ} {m s : ℝ} (hp : OMA.S_mo_482964.IsPMF p)
    (hW : ∀ x, OMA.S_mo_482964.IsPMF (W x)) (hm0 : 0 < m) (hpm : ∀ x, m ≤ p x)
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ F' : ℝ, HasDerivAt (FFun p W) F' s ∧ |F'| ≤ Real.log (1 / m) := by
  choose u' hu'_deriv hu'_ge hu'_le using
    fun y : B => hasDerivAt_uTerm hp hW hm0 hpm hs0 y
  have hZ_deriv : HasDerivAt (ZFun p W) (∑ y : B, u' y) s :=
    HasDerivAt.fun_sum (fun y _ => hu'_deriv y)
  obtain ⟨hZ_ge_one, _, _⟩ := ZFun_bounds hp hW hm0 hpm hs0 hs1
  have hZ_pos : 0 < ZFun p W s := lt_of_lt_of_le one_pos hZ_ge_one
  have hF_deriv : HasDerivAt (FFun p W) ((∑ y : B, u' y) / ZFun p W s) s :=
    hZ_deriv.log hZ_pos.ne'
  have h_sum_le : ∑ y : B, u' y ≤ 0 :=
    Finset.sum_nonpos (fun y _ => hu'_le y)
  have h_sum_ge : -Real.log (1 / m) * ZFun p W s ≤ ∑ y : B, u' y := by
    calc
      -Real.log (1 / m) * ZFun p W s
          = ∑ y : B, -Real.log (1 / m) * uTerm p W y s := by
        simp [ZFun, Finset.mul_sum]
      _ ≤ ∑ y : B, u' y := Finset.sum_le_sum (fun y _ => hu'_ge y)
  have hlogm_nonneg : 0 ≤ Real.log (1 / m) := by
    apply Real.log_nonneg
    rw [one_le_div hm0]
    exact m_le_one hp hpm
  refine ⟨(∑ y : B, u' y) / ZFun p W s, hF_deriv, ?_⟩
  rw [abs_le]
  refine ⟨?_, (div_nonpos_of_nonpos_of_nonneg h_sum_le hZ_pos.le).trans hlogm_nonneg⟩
  rw [le_div_iff₀ hZ_pos]
  exact h_sum_ge

private lemma hasDerivAt_logObjective {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    {p : A → ℝ} {W : A → B → ℝ} {m s : ℝ} (hp : OMA.S_mo_482964.IsPMF p)
    (hW : ∀ x, OMA.S_mo_482964.IsPMF (W x)) (hm0 : 0 < m) (hpm : ∀ x, m ≤ p x)
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ v' : ℝ, HasDerivAt (OMA.S_mo_482964.logObjective p W) v' s ∧
      |v'| ≤ (2 * (1 - s))⁻¹ + Real.log (1 / m) / (1 - s) +
        Real.log (OMA.S_mo_482964.infinityBound W) / (1 - s) ^ 2 := by
  obtain ⟨F', hF_deriv, hF'_abs⟩ := hasDerivAt_FFun hp hW hm0 hpm hs0 hs1
  obtain ⟨hF_nonneg, hF_le, _⟩ := FFun_bounds hp hW hm0 hpm hs0 hs1
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs1
  have h1s_deriv : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by
    rw [show (-1 : ℝ) = 0 - 1 by norm_num]
    exact (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
  have hdiv_deriv : HasDerivAt (fun t : ℝ => FFun p W t / (1 - t))
      ((F' * (1 - s) - FFun p W s * (-1)) / (1 - s) ^ 2) s :=
    hF_deriv.div h1s_deriv h1s_pos.ne'
  have hlog_deriv : HasDerivAt (fun t : ℝ => Real.log (1 - t) / 2)
      (((-1) / (1 - s)) / 2) s :=
    (h1s_deriv.log h1s_pos.ne').div_const 2
  have hsub_deriv := hdiv_deriv.sub hlog_deriv
  have hev : OMA.S_mo_482964.logObjective p W =ᶠ[nhds s]
      fun t => FFun p W t / (1 - t) - Real.log (1 - t) / 2 := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds hs0 hs1) (fun t ht => ?_)
    dsimp [OMA.S_mo_482964.logObjective, FFun, ZFun, uTerm]
    rw [if_neg ht.1.ne']
  refine ⟨_, hsub_deriv.congr_of_eventuallyEq hev, ?_⟩
  have hv'_eq : (F' * (1 - s) - FFun p W s * (-1)) / (1 - s) ^ 2 - ((-1) / (1 - s)) / 2 =
      1 / (2 * (1 - s)) + F' / (1 - s) + FFun p W s / (1 - s) ^ 2 := by
    field_simp [h1s_pos.ne']
    ring
  rw [hv'_eq]
  calc
    |1 / (2 * (1 - s)) + F' / (1 - s) + FFun p W s / (1 - s) ^ 2|
        ≤ |1 / (2 * (1 - s)) + F' / (1 - s)| + |FFun p W s / (1 - s) ^ 2| := abs_add_le _ _
    _ ≤ (|1 / (2 * (1 - s))| + |F' / (1 - s)|) + |FFun p W s / (1 - s) ^ 2| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ = (2 * (1 - s))⁻¹ + |F'| / (1 - s) + FFun p W s / (1 - s) ^ 2 := by
      rw [abs_of_pos (div_pos one_pos (mul_pos two_pos h1s_pos)), one_div,
        abs_div, abs_of_pos h1s_pos, abs_div, abs_of_nonneg hF_nonneg,
        abs_of_pos (sq_pos_of_pos h1s_pos)]
    _ ≤ (2 * (1 - s))⁻¹ + Real.log (1 / m) / (1 - s) +
          Real.log (OMA.S_mo_482964.infinityBound W) / (1 - s) ^ 2 := by
      refine add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right hF'_abs h1s_pos.le))
        (div_le_div_of_nonneg_right hF_le (sq_nonneg _))

private lemma continuousOn_logObjective {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    {p : A → ℝ} {W : A → B → ℝ} {m : ℝ} (hp : OMA.S_mo_482964.IsPMF p)
    (hW : ∀ x, OMA.S_mo_482964.IsPMF (W x)) (hm0 : 0 < m) (hpm : ∀ x, m ≤ p x) :
    let η := (2 * OMA.S_mo_482964.infinityBound W ^ 2)⁻¹
    ContinuousOn (OMA.S_mo_482964.logObjective p W) (Set.Icc 0 (1 - η)) := by
  intro η s hs
  have hM1 : 1 ≤ OMA.S_mo_482964.infinityBound W := one_le_infinityBound hW
  have hη_pos : 0 < η := by
    dsimp [η]
    positivity
  by_cases hs0 : s = 0
  · subst hs0
    let M := OMA.S_mo_482964.infinityBound W
    let aux : ℝ → ℝ := fun t => if t = 0 then Real.log M else FFun p W t
    have haux_lim : Filter.Tendsto aux (nhdsWithin 0 (Set.Icc 0 (1 - η))) (nhds (Real.log M)) := by
      have hlin : Filter.Tendsto (fun t : ℝ => t * Real.log m + Real.log M)
          (nhdsWithin 0 (Set.Icc 0 (1 - η))) (nhds (Real.log M)) := by
        have hlin0 : Filter.Tendsto (fun t : ℝ => t * Real.log m + Real.log M)
            (nhdsWithin 0 (Set.Icc 0 (1 - η))) (nhds (0 * Real.log m + Real.log M)) :=
          ((continuous_id.mul continuous_const).add continuous_const).continuousWithinAt
        simpa using hlin0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlin tendsto_const_nhds ?_ ?_
      · refine Filter.eventually_of_mem self_mem_nhdsWithin (fun t ht => ?_)
        by_cases ht0 : t = 0
        · simp [aux, ht0]
        · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have ht_lt1 : t < 1 := lt_of_le_of_lt ht.2 (sub_lt_self 1 hη_pos)
          dsimp [aux]
          rw [if_neg ht0]
          exact (FFun_bounds hp hW hm0 hpm ht_pos ht_lt1).2.2
      · refine Filter.eventually_of_mem self_mem_nhdsWithin (fun t ht => ?_)
        by_cases ht0 : t = 0
        · simp [aux, ht0]
        · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have ht_lt1 : t < 1 := lt_of_le_of_lt ht.2 (sub_lt_self 1 hη_pos)
          dsimp [aux]
          rw [if_neg ht0]
          exact (FFun_bounds hp hW hm0 hpm ht_pos ht_lt1).2.1
    have h1t_lim : Filter.Tendsto (fun t : ℝ => 1 - t)
        (nhdsWithin 0 (Set.Icc 0 (1 - η))) (nhds (1 - 0)) :=
      (continuous_const.sub continuous_id).continuousWithinAt
    have hdiv_lim : Filter.Tendsto (fun t : ℝ => aux t / (1 - t))
        (nhdsWithin 0 (Set.Icc 0 (1 - η))) (nhds (Real.log M / (1 - 0))) :=
      haux_lim.div h1t_lim (by norm_num)
    have hlog_lim : Filter.Tendsto (fun t : ℝ => Real.log (1 - t) / 2)
        (nhdsWithin 0 (Set.Icc 0 (1 - η))) (nhds (Real.log (1 - 0) / 2)) :=
      ((Real.continuousAt_log (by norm_num)).comp_continuousWithinAt h1t_lim).div_const 2
    have htot := hdiv_lim.sub hlog_lim
    have heq : (fun t : ℝ => aux t / (1 - t) - Real.log (1 - t) / 2) =
        OMA.S_mo_482964.logObjective p W := by
      ext t
      by_cases ht0 : t = 0
      · simp [aux, ht0, OMA.S_mo_482964.logObjective, M]
      · simp [aux, ht0, OMA.S_mo_482964.logObjective, FFun, ZFun, uTerm]
    rw [heq] at htot
    simpa [ContinuousWithinAt, OMA.S_mo_482964.logObjective, M] using htot
  · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    have hs_lt1 : s < 1 := lt_of_le_of_lt hs.2 (sub_lt_self 1 hη_pos)
    obtain ⟨_, hderiv, _⟩ := hasDerivAt_logObjective hp hW hm0 hpm hs_pos hs_lt1
    exact hderiv.continuousAt.continuousWithinAt

end OMA.P_mo_482964

theorem OMA.solution : type_of% @OMA.S_mo_482964.main := by
  intro A B _ _ _ p W m hp hW hm0 hpm
  dsimp only
  set limitBound := OMA.S_mo_482964.infinityBound W
  set η := (2 * limitBound ^ 2)⁻¹
  set L := (2 * η)⁻¹ + Real.log (1 / m) / η + Real.log limitBound / η ^ 2
  set value := OMA.S_mo_482964.logObjective p W
  have hm1 : m ≤ 1 := OMA.P_mo_482964.m_le_one hp hpm
  have hM1 : 1 ≤ limitBound := OMA.P_mo_482964.one_le_infinityBound hW
  have hM_pos : 0 < limitBound := lt_of_lt_of_le one_pos hM1
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_le : η ≤ 1 / 2 := by
    dsimp [η]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  have h1η_pos : 0 < 1 - η := by linarith
  have h1η_lt1 : 1 - η < 1 := sub_lt_self 1 hη_pos
  have hlogm_nonneg : 0 ≤ Real.log (1 / m) := by
    apply Real.log_nonneg
    rw [one_le_div hm0]
    exact hm1
  have hlogM_nonneg : 0 ≤ Real.log limitBound := Real.log_nonneg hM1
  have hL_pos : 0 < L := by
    dsimp [L]
    have h1 : 0 < (2 * η)⁻¹ := by positivity
    have h2 : 0 ≤ Real.log (1 / m) / η := div_nonneg hlogm_nonneg hη_pos.le
    have h3 : 0 ≤ Real.log limitBound / η ^ 2 := div_nonneg hlogM_nonneg (sq_nonneg _)
    linarith
  have hPart1 : ∀ alpha : ℝ, 1 < alpha →
      value alpha⁻¹ = Real.log (Real.sqrt (alpha / (alpha - 1)) * Real.exp (OMA.S_mo_482964.sibson p W alpha)) := by
    intro alpha halpha
    have ha0 : 0 < alpha := lt_trans zero_lt_one halpha
    have ha1 : 0 < alpha - 1 := sub_pos.mpr halpha
    have hinv_ne : alpha⁻¹ ≠ 0 := inv_ne_zero ha0.ne'
    have h1_inv : 1 - alpha⁻¹ = (alpha - 1) / alpha := by
      field_simp [ha0.ne']
    dsimp [value, OMA.S_mo_482964.logObjective, OMA.S_mo_482964.sibson]
    rw [if_neg hinv_ne, inv_inv,
      Real.log_mul (Real.sqrt_pos.mpr (div_pos ha0 ha1)).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_sqrt (div_pos ha0 ha1).le,
      Real.log_div ha0.ne' ha1.ne']
    have hlog_inv : Real.log (1 - alpha⁻¹) = Real.log (alpha - 1) - Real.log alpha := by
      rw [h1_inv, Real.log_div ha1.ne' ha0.ne']
    rw [hlog_inv, h1_inv]
    field_simp [ha0.ne', ha1.ne']
    ring
  have hCont : ContinuousOn value (Set.Icc 0 (1 - η)) :=
    OMA.P_mo_482964.continuousOn_logObjective hp hW hm0 hpm
  have hLip : ∀ s t : ℝ, s ∈ Set.Icc 0 (1 - η) → t ∈ Set.Icc 0 (1 - η) →
      |value s - value t| ≤ L * |s - t| := by
    have hLip_lt : ∀ a b : ℝ, a ∈ Set.Icc 0 (1 - η) → b ∈ Set.Icc 0 (1 - η) → a < b →
        |value b - value a| ≤ L * (b - a) := by
      intro a b ha hb hab
      have hcont_ab : ContinuousOn value (Set.Icc a b) :=
        hCont.mono (fun x hx => ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩)
      have hderiv_ab : ∀ c ∈ Set.Ioo a b, ∃ v' : ℝ, HasDerivAt value v' c ∧ |v'| ≤ L := by
        intro c hc
        have hc0 : 0 < c := lt_of_le_of_lt ha.1 hc.1
        have hc1η : c < 1 - η := lt_of_lt_of_le hc.2 hb.2
        have hc1 : c < 1 := lt_trans hc1η h1η_lt1
        obtain ⟨v', hv'_deriv, hv'_bound⟩ :=
          OMA.P_mo_482964.hasDerivAt_logObjective hp hW hm0 hpm hc0 hc1
        have h1c_ge : η ≤ 1 - c := by linarith
        refine ⟨v', hv'_deriv, hv'_bound.trans ?_⟩
        dsimp [L]
        have h1 : (2 * (1 - c))⁻¹ ≤ (2 * η)⁻¹ := by
          rw [inv_le_inv₀ (by positivity) (by positivity)]
          linarith
        have h2 : Real.log (1 / m) / (1 - c) ≤ Real.log (1 / m) / η :=
          div_le_div_of_nonneg_left hlogm_nonneg hη_pos h1c_ge
        have h3 : Real.log limitBound / (1 - c) ^ 2 ≤ Real.log limitBound / η ^ 2 :=
          div_le_div_of_nonneg_left hlogM_nonneg (sq_pos_of_pos hη_pos)
            (pow_le_pow_left₀ hη_pos.le h1c_ge 2)
        linarith
      choose f' hf'_deriv hf'_bound using fun (c : Set.Ioo a b) => hderiv_ab c.1 c.2
      let g' : ℝ → ℝ := fun c => if hc : c ∈ Set.Ioo a b then f' ⟨c, hc⟩ else 0
      have hg'_deriv : ∀ c ∈ Set.Ioo a b, HasDerivAt value (g' c) c := fun c hc => by
        dsimp [g']
        rw [dif_pos hc]
        exact hf'_deriv ⟨c, hc⟩
      obtain ⟨c, hc_mem, hc_slope⟩ := exists_hasDerivAt_eq_slope value g' hab hcont_ab hg'_deriv
      have hg'c : |g' c| ≤ L := by
        dsimp [g']
        rw [dif_pos hc_mem]
        exact hf'_bound ⟨c, hc_mem⟩
      have hba : 0 < b - a := sub_pos.mpr hab
      calc
        |value b - value a| = |g' c * (b - a)| := by
          rw [hc_slope, div_mul_cancel₀ _ hba.ne']
        _ = |g' c| * (b - a) := by rw [abs_mul, abs_of_pos hba]
        _ ≤ L * (b - a) := mul_le_mul_of_nonneg_right hg'c hba.le
    intro s t hs ht
    rcases lt_trichotomy s t with hst | rfl | hts
    · rw [abs_sub_comm (value s) (value t), abs_sub_comm s t, abs_of_pos (sub_pos.mpr hst)]
      exact hLip_lt s t hs ht hst
    · simp
    · rw [abs_of_pos (sub_pos.mpr hts)]
      exact hLip_lt t s ht hs hts
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), le_rfl, h1η_pos.le⟩ hCont
  have hs₀_le : ∀ s ∈ Set.Icc (0 : ℝ) (1 - η), value s₀ ≤ value s := fun s hs => hs₀_min hs
  have hs₀_Ioo : ∀ s ∈ Set.Ioo (0 : ℝ) 1, value s₀ ≤ value s := by
    intro s hs
    by_cases hs1η : s ≤ 1 - η
    · exact hs₀_le s ⟨hs.1.le, hs1η⟩
    · have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
      have h1s_lt : 1 - s < η := by linarith
      have hlog_1s : Real.log (1 - s) ≤ -2 * Real.log limitBound := by
        have h1 : Real.log (1 - s) ≤ Real.log η := Real.log_le_log h1s_pos h1s_lt.le
        have h2 : Real.log η = -(Real.log 2 + 2 * Real.log limitBound) := by
          dsimp [η]
          rw [Real.log_inv, Real.log_mul two_ne_zero (pow_ne_zero 2 hM_pos.ne'), Real.log_pow]
          push_cast
          ring
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        linarith
      have hF_nonneg := (OMA.P_mo_482964.FFun_bounds hp hW hm0 hpm hs.1 hs.2).1
      have hdiv_nonneg : 0 ≤ OMA.P_mo_482964.FFun p W s / (1 - s) :=
        div_nonneg hF_nonneg h1s_pos.le
      have hval0 : value 0 = Real.log limitBound := by
        simp [value, OMA.S_mo_482964.logObjective, limitBound]
      have hvals : value s = OMA.P_mo_482964.FFun p W s / (1 - s) - Real.log (1 - s) / 2 := by
        dsimp [value, OMA.S_mo_482964.logObjective, OMA.P_mo_482964.FFun,
          OMA.P_mo_482964.ZFun, OMA.P_mo_482964.uTerm]
        rw [if_neg hs.1.ne']
      have h0_ge : value s₀ ≤ value 0 := hs₀_le 0 ⟨le_rfl, h1η_pos.le⟩
      linarith
  have hs₀_approx : ∀ ε : ℝ, 0 < ε → ∃ s ∈ Set.Ioo (0 : ℝ) 1, value s ≤ value s₀ + ε := by
    intro ε hε
    by_cases hs₀0 : 0 < s₀
    · exact ⟨s₀, ⟨hs₀0, lt_of_le_of_lt hs₀_mem.2 h1η_lt1⟩, by linarith⟩
    · have hs₀_eq0 : s₀ = 0 := le_antisymm (not_lt.mp hs₀0) hs₀_mem.1
      let s := min ((1 - η) / 2) (ε / L)
      have hs_pos : 0 < s := lt_min (half_pos h1η_pos) (div_pos hε hL_pos)
      have hs_le1η : s ≤ 1 - η := le_trans (min_le_left _ _) (by linarith)
      have hs_lt1 : s < 1 := lt_of_le_of_lt hs_le1η h1η_lt1
      have hLip_s := hLip s 0 ⟨hs_pos.le, hs_le1η⟩ ⟨le_rfl, h1η_pos.le⟩
      have hLs : L * s ≤ ε := by
        calc
          L * s ≤ L * (ε / L) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL_pos.le
          _ = ε := mul_div_cancel₀ _ hL_pos.ne'
      refine ⟨s, ⟨hs_pos, hs_lt1⟩, ?_⟩
      rw [sub_zero, abs_of_pos hs_pos] at hLip_s
      have h_sub : value s - value 0 ≤ L * s := (le_abs_self _).trans hLip_s
      rw [hs₀_eq0]
      linarith
  have hGrid : ∀ N : ℕ, 0 < N → ∃ j : Fin (N + 1),
      value ((j.val : ℝ) * (1 - η) / (N : ℝ)) ≤ value s₀ + L / (N : ℝ) := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let k : ℕ := Nat.floor ((N : ℝ) * s₀ / (1 - η))
    have hk_le_N : k ≤ N := by
      apply Nat.floor_le_of_le
      rw [div_le_iff₀ h1η_pos]
      exact mul_le_mul_of_nonneg_left hs₀_mem.2 hN_pos.le
    let j : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk_le_N⟩
    let g : ℝ := (j.val : ℝ) * (1 - η) / (N : ℝ)
    have hg_mem : g ∈ Set.Icc (0 : ℝ) (1 - η) := by
      refine ⟨by dsimp [g]; positivity, ?_⟩
      dsimp [g, j]
      rw [div_le_iff₀ hN_pos]
      have hk_real : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk_le_N
      nlinarith
    have hg_le_s₀ : g ≤ s₀ := by
      dsimp [g, j, k]
      have hk_floor : (k : ℝ) ≤ (N : ℝ) * s₀ / (1 - η) :=
        Nat.floor_le (div_nonneg (mul_nonneg hN_pos.le hs₀_mem.1) h1η_pos.le)
      calc
        (k : ℝ) * (1 - η) / (N : ℝ)
            ≤ ((N : ℝ) * s₀ / (1 - η)) * (1 - η) / (N : ℝ) := by
          refine div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hk_floor h1η_pos.le) hN_pos.le
        _ = s₀ := by field_simp [hN_pos.ne', h1η_pos.ne']
    have hs₀_sub_g : s₀ - g ≤ 1 / (N : ℝ) := by
      have hk_lt : (N : ℝ) * s₀ / (1 - η) < (k : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hs₀_lt : s₀ < g + (1 - η) / (N : ℝ) := by
        dsimp [g, j]
        calc
          s₀ = ((N : ℝ) * s₀ / (1 - η)) * (1 - η) / (N : ℝ) := by
            field_simp [hN_pos.ne', h1η_pos.ne']
          _ < ((k : ℝ) + 1) * (1 - η) / (N : ℝ) := by
            refine div_lt_div_of_pos_right
              (mul_lt_mul_of_pos_right hk_lt h1η_pos) hN_pos
          _ = (k : ℝ) * (1 - η) / (N : ℝ) + (1 - η) / (N : ℝ) := by ring
      have h1η_le1 : 1 - η ≤ 1 := by linarith
      have hdiv_le : (1 - η) / (N : ℝ) ≤ 1 / (N : ℝ) :=
        div_le_div_of_nonneg_right h1η_le1 hN_pos.le
      linarith
    have hLip_g := hLip g s₀ hg_mem hs₀_mem
    have h_abs_gs : |g - s₀| = s₀ - g := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hg_le_s₀)]
    rw [h_abs_gs] at hLip_g
    refine ⟨j, ?_⟩
    have h_sub : value g - value s₀ ≤ L * (s₀ - g) := (le_abs_self _).trans hLip_g
    have hL_bound : L * (s₀ - g) ≤ L / (N : ℝ) := by
      calc
        L * (s₀ - g) ≤ L * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hs₀_sub_g hL_pos.le
        _ = L / (N : ℝ) := by ring
    change value g ≤ value s₀ + L / (N : ℝ)
    linarith
  exact ⟨hPart1, hLip, s₀, hs₀_mem, hs₀_le, hs₀_Ioo, hs₀_approx, hGrid⟩
