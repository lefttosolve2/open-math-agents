import OMAStatements.S_mo_204322

/-! ## Proof Implementation -/

namespace MO204322Proof

open OMA.S_mo_204322
open Manifold MeasureTheory Filter Set Topology ContinuousAlternatingMap
open scoped Manifold BigOperators Interval

/-! ### Part 1: Euclidean Differential Form Calculus & Parametric Integrals -/

section WedgeLemmas

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma wedgeCALM_apply {p q : ℕ} (α : V [⋀^Fin p]→L[ℝ] ℝ) (β : V [⋀^Fin q]→L[ℝ] ℝ)
    (v : Fin (p + q) → V) :
    wedgeCALM α β v =
      (Nat.factorial p * Nat.factorial q : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin (p + q)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (α (fun i => v (σ (finSumFinEquiv (Sum.inl i)))) *
              β (fun j => v (σ (finSumFinEquiv (Sum.inr j))))) := by
  change (((Nat.factorial p * Nat.factorial q : ℝ)⁻¹) •
      (MultilinearMap.alternatization (mulTensorMLM α β))) v = _
  rw [AlternatingMap.smul_apply, MultilinearMap.alternatization_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

lemma wedgeCALM_compCLM {p q : ℕ} (α : W [⋀^Fin p]→L[ℝ] ℝ) (β : W [⋀^Fin q]→L[ℝ] ℝ)
    (L : V →L[ℝ] W) :
    (wedgeCALM α β).compContinuousLinearMap L =
      wedgeCALM (α.compContinuousLinearMap L) (β.compContinuousLinearMap L) := by
  ext v
  simp only [compContinuousLinearMap_apply, wedgeCALM_apply]
  rfl

lemma wedgeCALM_1_1 (α β : V [⋀^Fin 1]→L[ℝ] ℝ) (v : Fin 2 → V) :
    wedgeCALM α β v =
      α (fun _ => v 0) * β (fun _ => v 1) - α (fun _ => v 1) * β (fun _ => v 0) := by
  rw [wedgeCALM_apply]
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    decide
  rw [hcard, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
  have h1 : (Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)) : ℤ) = 1 := by decide
  have h2 : (Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) = -1 := by decide
  simp only [h1, h2, Nat.factorial_one, Nat.cast_one, mul_one, inv_one, one_mul,
    Int.cast_one, Int.cast_neg, neg_mul, Equiv.Perm.coe_one, id_eq]
  have hi : finSumFinEquiv (m := 1) (n := 1) (Sum.inl (0 : Fin 1)) = (0 : Fin 2) := by decide
  have hj : finSumFinEquiv (m := 1) (n := 1) (Sum.inr (0 : Fin 1)) = (1 : Fin 2) := by decide
  have ha0 : (fun i : Fin 1 => v (finSumFinEquiv (m := 1) (n := 1) (Sum.inl i))) =
      fun _ => v 0 := by
    ext i; fin_cases i; exact congrArg v hi
  have hb1 : (fun j : Fin 1 => v (finSumFinEquiv (m := 1) (n := 1) (Sum.inr j))) =
      fun _ => v 1 := by
    ext j; fin_cases j; exact congrArg v hj
  have ha1 : (fun i : Fin 1 => v (Equiv.swap (0 : Fin 2) 1
      (finSumFinEquiv (m := 1) (n := 1) (Sum.inl i)))) = fun _ => v 1 := by
    ext i; fin_cases i; simp [hi]
  have hb0 : (fun j : Fin 1 => v (Equiv.swap (0 : Fin 2) 1
      (finSumFinEquiv (m := 1) (n := 1) (Sum.inr j)))) = fun _ => v 0 := by
    ext j; fin_cases j; simp [hj]
  rw [ha0, hb1, ha1, hb0]
  ring

lemma alt2_swap (β : V [⋀^Fin 2]→L[ℝ] ℝ) (a b : V) :
    β ![b, a] = -β ![a, b] := by
  have h := β.map_swap (v := ![a, b]) (i := (0 : Fin 2)) (j := 1) (by decide)
  have hfn : ![a, b] ∘ Equiv.swap (0 : Fin 2) 1 = ![b, a] := by
    ext i; fin_cases i <;> rfl
  rw [hfn] at h
  exact h

lemma wedgeCALM_1_2 (α : V [⋀^Fin 1]→L[ℝ] ℝ) (β : V [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 3 → V) :
    wedgeCALM α β v =
      α (fun _ => v 0) * β ![v 1, v 2] -
        α (fun _ => v 1) * β ![v 0, v 2] +
        α (fun _ => v 2) * β ![v 0, v 1] := by
  rw [wedgeCALM_apply]
  let s1 : Equiv.Perm (Fin 3) := 1
  let s2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let s3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s4 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let s5 : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
  let s6 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {s1, s2, s3, s4, s5, s6} := by
    decide
  rw [huniv,
    Finset.sum_insert (by decide : s1 ∉ ({s2, s3, s4, s5, s6} : Finset _)),
    Finset.sum_insert (by decide : s2 ∉ ({s3, s4, s5, s6} : Finset _)),
    Finset.sum_insert (by decide : s3 ∉ ({s4, s5, s6} : Finset _)),
    Finset.sum_insert (by decide : s4 ∉ ({s5, s6} : Finset _)),
    Finset.sum_insert (by decide : s5 ∉ ({s6} : Finset _)),
    Finset.sum_singleton]
  have hs1 : (Equiv.Perm.sign s1 : ℤ) = 1 := by decide
  have hs2 : (Equiv.Perm.sign s2 : ℤ) = -1 := by decide
  have hs3 : (Equiv.Perm.sign s3 : ℤ) = -1 := by decide
  have hs4 : (Equiv.Perm.sign s4 : ℤ) = 1 := by decide
  have hs5 : (Equiv.Perm.sign s5 : ℤ) = 1 := by decide
  have hs6 : (Equiv.Perm.sign s6 : ℤ) = -1 := by decide
  have h1a : (fun i : Fin 1 => v (s1 (finSumFinEquiv (m := 1) (n := 2) (Sum.inl i)))) =
      fun _ => v 0 := by ext i; fin_cases i; rfl
  have h1b : (fun j : Fin 2 => v (s1 (finSumFinEquiv (m := 1) (n := 2) (Sum.inr j)))) =
      ![v 1, v 2] := by ext j; fin_cases j <;> rfl
  have h2a : (fun i : Fin 1 => v (s2 (finSumFinEquiv (m := 1) (n := 2) (Sum.inl i)))) =
      fun _ => v 0 := by ext i; fin_cases i; rfl
  have h2b : (fun j : Fin 2 => v (s2 (finSumFinEquiv (m := 1) (n := 2) (Sum.inr j)))) =
      ![v 2, v 1] := by ext j; fin_cases j <;> rfl
  have h3a : (fun i : Fin 1 => v (s3 (finSumFinEquiv (m := 1) (n := 2) (Sum.inl i)))) =
      fun _ => v 1 := by ext i; fin_cases i; rfl
  have h3b : (fun j : Fin 2 => v (s3 (finSumFinEquiv (m := 1) (n := 2) (Sum.inr j)))) =
      ![v 0, v 2] := by ext j; fin_cases j <;> rfl
  have h4a : (fun i : Fin 1 => v (s4 (finSumFinEquiv (m := 1) (n := 2) (Sum.inl i)))) =
      fun _ => v 1 := by ext i; fin_cases i; rfl
  have h4b : (fun j : Fin 2 => v (s4 (finSumFinEquiv (m := 1) (n := 2) (Sum.inr j)))) =
      ![v 2, v 0] := by ext j; fin_cases j <;> rfl
  have h5a : (fun i : Fin 1 => v (s5 (finSumFinEquiv (m := 1) (n := 2) (Sum.inl i)))) =
      fun _ => v 2 := by ext i; fin_cases i; rfl
  have h5b : (fun j : Fin 2 => v (s5 (finSumFinEquiv (m := 1) (n := 2) (Sum.inr j)))) =
      ![v 0, v 1] := by ext j; fin_cases j <;> rfl
  have h6a : (fun i : Fin 1 => v (s6 (finSumFinEquiv (m := 1) (n := 2) (Sum.inl i)))) =
      fun _ => v 2 := by ext i; fin_cases i; rfl
  have h6b : (fun j : Fin 2 => v (s6 (finSumFinEquiv (m := 1) (n := 2) (Sum.inr j)))) =
      ![v 1, v 0] := by ext j; fin_cases j <;> rfl
  rw [hs1, hs2, hs3, hs4, hs5, hs6, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, h5a, h5b, h6a, h6b,
    alt2_swap β (v 1) (v 2), alt2_swap β (v 0) (v 2), alt2_swap β (v 0) (v 1)]
  norm_num
  ring

lemma wedgeCALM_2_1 (α : V [⋀^Fin 2]→L[ℝ] ℝ) (β : V [⋀^Fin 1]→L[ℝ] ℝ) (v : Fin 3 → V) :
    wedgeCALM α β v =
      α ![v 0, v 1] * β (fun _ => v 2) -
        α ![v 0, v 2] * β (fun _ => v 1) +
        α ![v 1, v 2] * β (fun _ => v 0) := by
  rw [wedgeCALM_apply]
  let s1 : Equiv.Perm (Fin 3) := 1
  let s2 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s3 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let s4 : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
  let s5 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let s6 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {s1, s2, s3, s4, s5, s6} := by
    decide
  rw [huniv,
    Finset.sum_insert (by decide : s1 ∉ ({s2, s3, s4, s5, s6} : Finset _)),
    Finset.sum_insert (by decide : s2 ∉ ({s3, s4, s5, s6} : Finset _)),
    Finset.sum_insert (by decide : s3 ∉ ({s4, s5, s6} : Finset _)),
    Finset.sum_insert (by decide : s4 ∉ ({s5, s6} : Finset _)),
    Finset.sum_insert (by decide : s5 ∉ ({s6} : Finset _)),
    Finset.sum_singleton]
  have hs1 : (Equiv.Perm.sign s1 : ℤ) = 1 := by decide
  have hs2 : (Equiv.Perm.sign s2 : ℤ) = -1 := by decide
  have hs3 : (Equiv.Perm.sign s3 : ℤ) = -1 := by decide
  have hs4 : (Equiv.Perm.sign s4 : ℤ) = 1 := by decide
  have hs5 : (Equiv.Perm.sign s5 : ℤ) = 1 := by decide
  have hs6 : (Equiv.Perm.sign s6 : ℤ) = -1 := by decide
  have h1a : (fun i : Fin 2 => v (s1 (finSumFinEquiv (m := 2) (n := 1) (Sum.inl i)))) =
      ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  have h1b : (fun j : Fin 1 => v (s1 (finSumFinEquiv (m := 2) (n := 1) (Sum.inr j)))) =
      fun _ => v 2 := by ext j; fin_cases j; rfl
  have h2a : (fun i : Fin 2 => v (s2 (finSumFinEquiv (m := 2) (n := 1) (Sum.inl i)))) =
      ![v 1, v 0] := by ext i; fin_cases i <;> rfl
  have h2b : (fun j : Fin 1 => v (s2 (finSumFinEquiv (m := 2) (n := 1) (Sum.inr j)))) =
      fun _ => v 2 := by ext j; fin_cases j; rfl
  have h3a : (fun i : Fin 2 => v (s3 (finSumFinEquiv (m := 2) (n := 1) (Sum.inl i)))) =
      ![v 0, v 2] := by ext i; fin_cases i <;> rfl
  have h3b : (fun j : Fin 1 => v (s3 (finSumFinEquiv (m := 2) (n := 1) (Sum.inr j)))) =
      fun _ => v 1 := by ext j; fin_cases j; rfl
  have h4a : (fun i : Fin 2 => v (s4 (finSumFinEquiv (m := 2) (n := 1) (Sum.inl i)))) =
      ![v 2, v 0] := by ext i; fin_cases i <;> rfl
  have h4b : (fun j : Fin 1 => v (s4 (finSumFinEquiv (m := 2) (n := 1) (Sum.inr j)))) =
      fun _ => v 1 := by ext j; fin_cases j; rfl
  have h5a : (fun i : Fin 2 => v (s5 (finSumFinEquiv (m := 2) (n := 1) (Sum.inl i)))) =
      ![v 1, v 2] := by ext i; fin_cases i <;> rfl
  have h5b : (fun j : Fin 1 => v (s5 (finSumFinEquiv (m := 2) (n := 1) (Sum.inr j)))) =
      fun _ => v 0 := by ext j; fin_cases j; rfl
  have h6a : (fun i : Fin 2 => v (s6 (finSumFinEquiv (m := 2) (n := 1) (Sum.inl i)))) =
      ![v 2, v 1] := by ext i; fin_cases i <;> rfl
  have h6b : (fun j : Fin 1 => v (s6 (finSumFinEquiv (m := 2) (n := 1) (Sum.inr j)))) =
      fun _ => v 0 := by ext j; fin_cases j; rfl
  rw [hs1, hs2, hs3, hs4, hs5, hs6, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, h5a, h5b, h6a, h6b,
    alt2_swap α (v 0) (v 1), alt2_swap α (v 0) (v 2), alt2_swap α (v 1) (v 2)]
  norm_num
  ring

lemma wedgeCALM_bilin_bound {p q : ℕ} (α : V [⋀^Fin p]→L[ℝ] ℝ) (β : V [⋀^Fin q]→L[ℝ] ℝ) :
    ‖wedgeCALM α β‖ ≤
      ((Nat.factorial (p + q) : ℝ) / ((Nat.factorial p * Nat.factorial q : ℝ))) * ‖α‖ * ‖β‖ := by
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [wedgeCALM_apply, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (by positivity))]
  have hsum : |∑ σ : Equiv.Perm (Fin (p + q)),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (α (fun i => v (σ (finSumFinEquiv (Sum.inl i)))) *
          β (fun j => v (σ (finSumFinEquiv (Sum.inr j)))))| ≤
      ∑ _σ : Equiv.Perm (Fin (p + q)), ‖α‖ * ‖β‖ * ∏ k : Fin (p + q), ‖v k‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [abs_mul, hsign, one_mul, abs_mul]
    have ha : |α (fun i => v (σ (finSumFinEquiv (Sum.inl i))))| ≤
        ‖α‖ * ∏ i : Fin p, ‖v (σ (finSumFinEquiv (Sum.inl i)))‖ :=
      α.le_opNorm _
    have hb : |β (fun j => v (σ (finSumFinEquiv (Sum.inr j))))| ≤
        ‖β‖ * ∏ j : Fin q, ‖v (σ (finSumFinEquiv (Sum.inr j)))‖ :=
      β.le_opNorm _
    have hprod : (∏ i : Fin p, ‖v (σ (finSumFinEquiv (Sum.inl i)))‖) *
        (∏ j : Fin q, ‖v (σ (finSumFinEquiv (Sum.inr j)))‖) =
        ∏ k : Fin (p + q), ‖v k‖ := by
      have h0 : ∏ x : Fin p ⊕ Fin q, ‖v (σ (finSumFinEquiv x))‖ =
          (∏ i : Fin p, ‖v (σ (finSumFinEquiv (Sum.inl i)))‖) *
            (∏ j : Fin q, ‖v (σ (finSumFinEquiv (Sum.inr j)))‖) :=
        Fintype.prod_sum_type (fun x : Fin p ⊕ Fin q => ‖v (σ (finSumFinEquiv x))‖)
      rw [← h0]
      have h1 : ∏ x : Fin p ⊕ Fin q, ‖v (σ (finSumFinEquiv x))‖ =
          ∏ k : Fin (p + q), ‖v (σ k)‖ :=
        Fintype.prod_equiv finSumFinEquiv _ _ (fun _ => rfl)
      rw [h1]
      exact Fintype.prod_equiv σ _ _ (fun _ => rfl)
    calc |α _| * |β _|
        ≤ (‖α‖ * ∏ i, ‖v (σ (finSumFinEquiv (Sum.inl i)))‖) *
            (‖β‖ * ∏ j, ‖v (σ (finSumFinEquiv (Sum.inr j)))‖) :=
          mul_le_mul ha hb (abs_nonneg _) (by positivity)
      _ = ‖α‖ * ‖β‖ * ((∏ i, ‖v (σ (finSumFinEquiv (Sum.inl i)))‖) *
            (∏ j, ‖v (σ (finSumFinEquiv (Sum.inr j)))‖)) := by ring
      _ = ‖α‖ * ‖β‖ * ∏ k, ‖v k‖ := by rw [hprod]
  calc (Nat.factorial p * Nat.factorial q : ℝ)⁻¹ * |∑ σ, _|
      ≤ (Nat.factorial p * Nat.factorial q : ℝ)⁻¹ *
          (∑ _σ : Equiv.Perm (Fin (p + q)), ‖α‖ * ‖β‖ * ∏ k, ‖v k‖) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (by positivity))
    _ = ((Nat.factorial (p + q) : ℝ) / (Nat.factorial p * Nat.factorial q : ℝ)) *
          ‖α‖ * ‖β‖ * ∏ k, ‖v k‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]
        ring

lemma isBoundedBilinearMap_wedgeCALM (p q : ℕ) :
    IsBoundedBilinearMap ℝ
      (fun x : (V [⋀^Fin p]→L[ℝ] ℝ) × (V [⋀^Fin q]→L[ℝ] ℝ) => wedgeCALM x.1 x.2) where
  add_left α₁ α₂ β := by
    ext v
    simp only [wedgeCALM_apply, ContinuousAlternatingMap.add_apply, add_mul, mul_add,
      Finset.sum_add_distrib]
  smul_left c α β := by
    ext v
    simp only [wedgeCALM_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by ring
  add_right α β₁ β₂ := by
    ext v
    simp only [wedgeCALM_apply, ContinuousAlternatingMap.add_apply, mul_add,
      Finset.sum_add_distrib]
  smul_right c α β := by
    ext v
    simp only [wedgeCALM_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by ring
  bound := ⟨(Nat.factorial (p + q) : ℝ) / (Nat.factorial p * Nat.factorial q : ℝ),
    div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))),
    fun α β => wedgeCALM_bilin_bound α β⟩

lemma contDiff_bilin_comp {H A B C : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {f : A × B → C} (hf : IsBoundedBilinearMap ℝ f)
    {g : H → A} {h : H → B}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => f (g x, h x)) :=
  (hf.contDiff.of_le le_top).comp (hg.prodMk hh)

lemma hasFDerivAt_bilin_comp {H A B C : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {f : A × B → C} (hf : IsBoundedBilinearMap ℝ f)
    {g : H → A} {g' : H →L[ℝ] A} {h : H → B} {h' : H →L[ℝ] B} {x : H}
    (hg : HasFDerivAt g g' x) (hh : HasFDerivAt h h' x) :
    HasFDerivAt (fun y => f (g y, h y)) ((hf.deriv (g x, h x)).comp (g'.prod h')) x :=
  (hf.hasFDerivAt (g x, h x)).comp x (hg.prodMk hh)

lemma contDiff_wedgeCALM {d p q : ℕ}
    {α : Euc d → (Euc d) [⋀^Fin p]→L[ℝ] ℝ}
    {β : Euc d → (Euc d) [⋀^Fin q]→L[ℝ] ℝ}
    (hα : ContDiff ℝ (⊤ : ℕ∞) α) (hβ : ContDiff ℝ (⊤ : ℕ∞) β) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => wedgeCALM (α x) (β x)) :=
  contDiff_bilin_comp (isBoundedBilinearMap_wedgeCALM (V := Euc d) p q) hα hβ

end WedgeLemmas

section ParametricIntegralLemmas

lemma fderiv_intervalIntegral_01 {H E : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : H → ℝ → E}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F)) (x₀ : H) :
    HasFDerivAt (fun x => ∫ t in (0 : ℝ)..1, F x t)
      (∫ t in (0 : ℝ)..1, fderiv ℝ (fun y => F y t) x₀) x₀ := by
  have hF_diff : ∀ x t, HasFDerivAt (fun y => F y t) (fderiv ℝ (fun y => F y t) x) x := fun x t =>
    ((hF.comp ((contDiff_id (𝕜 := ℝ) (E := H)).prodMk
      (contDiff_const (𝕜 := ℝ) (E := H) (c := t)))).differentiable (by simp) x).hasFDerivAt
  have hF'_eq : ∀ x t, fderiv ℝ (fun y => F y t) x =
      (fderiv ℝ (Function.uncurry F) (x, t)).comp (ContinuousLinearMap.inl ℝ H ℝ) := by
    intro x t
    have h1 : HasFDerivAt (fun y : H => (y, t)) (ContinuousLinearMap.inl ℝ H ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have h2 : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (x, t)) (x, t) :=
      (hF.differentiable (by simp) (x, t)).hasFDerivAt
    exact (h2.comp x h1).fderiv
  have hF'_cont : Continuous (fun p : H × ℝ => fderiv ℝ (fun y => F y p.2) p.1) := by
    have h1 : Continuous (fun p : H × ℝ => fderiv ℝ (Function.uncurry F) p) :=
      hF.continuous_fderiv (by simp)
    have h2 : Continuous (fun L : (H × ℝ) →L[ℝ] E => L.comp (ContinuousLinearMap.inl ℝ H ℝ)) :=
      ((ContinuousLinearMap.compL ℝ H (H × ℝ) E).flip (ContinuousLinearMap.inl ℝ H ℝ)).continuous
    refine (h2.comp h1).congr fun p => (hF'_eq p.1 p.2).symm
  have hK : IsCompact (Metric.closedBall x₀ 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x₀ 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF'_cont.continuousOn
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (μ := volume) (E := E) (H := H) (F := F) (F' := fun x t => fderiv ℝ (fun y => F y t) x)
    (a := (0 : ℝ)) (b := 1) (s := Metric.closedBall x₀ 1) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds x₀ zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun x => ?_
    exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  · exact (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun t ht x hx => ?_
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact ⟨ht.1.le, ht.2⟩
    exact hC (x, t) ⟨hx, ht'⟩
  · exact continuous_const.intervalIntegrable 0 1
  · exact Eventually.of_forall fun t _ x _ => hF_diff x t

lemma contDiff_intervalIntegral_01 {H E : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (n : ℕ) :
    ∀ {F : H → ℝ → E}, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) →
      ContDiff ℝ (n : WithTop ℕ∞) (fun x => ∫ t in (0 : ℝ)..1, F x t) := by
  induction n generalizing E with
  | zero =>
    intro F hF
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x =>
      (fderiv_intervalIntegral_01 hF x).continuousAt
  | succ n ih =>
    intro F hF
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_fderiv]
    refine ⟨fun x => (fderiv_intervalIntegral_01 hF x).differentiableAt, by simp, ?_⟩
    have hfeq : fderiv ℝ (fun x => ∫ t in (0 : ℝ)..1, F x t) =
        fun x => ∫ t in (0 : ℝ)..1, fderiv ℝ (fun y => F y t) x :=
      funext fun x => (fderiv_intervalIntegral_01 hF x).fderiv
    rw [hfeq]
    refine ih (E := H →L[ℝ] E) ?_
    have hF'_eq : Function.uncurry (fun x t => fderiv ℝ (fun y => F y t) x) =
        fun p : H × ℝ =>
          (fderiv ℝ (Function.uncurry F) p).comp (ContinuousLinearMap.inl ℝ H ℝ) := by
      funext ⟨x, t⟩
      have h1 : HasFDerivAt (fun y : H => (y, t)) (ContinuousLinearMap.inl ℝ H ℝ) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
      have h2 : HasFDerivAt (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (x, t)) (x, t) :=
        (hF.differentiable (by simp) (x, t)).hasFDerivAt
      exact (h2.comp x h1).fderiv
    rw [hF'_eq]
    let hL : ((H × ℝ) →L[ℝ] E) →L[ℝ] (H →L[ℝ] E) :=
      (ContinuousLinearMap.compL ℝ H (H × ℝ) E).flip (ContinuousLinearMap.inl ℝ H ℝ)
    have hfd_smooth : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (Function.uncurry F)) :=
      hF.fderiv_right (by norm_cast)
    exact (hL.contDiff.of_le le_top).comp hfd_smooth

lemma contDiff_infty_intervalIntegral_01 {H E : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : H → ℝ → E} (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∫ t in (0 : ℝ)..1, F x t) :=
  contDiff_infty.mpr fun n => contDiff_intervalIntegral_01 n hF

lemma clm_fderiv_intervalIntegral_01 {H E F : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : (H →L[ℝ] E) →L[ℝ] F) {G : H → ℝ → E}
    (hG : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry G)) (x : H) :
    L (fderiv ℝ (fun y => ∫ t in (0 : ℝ)..1, G y t) x) =
      ∫ t in (0 : ℝ)..1, L (fderiv ℝ (fun y => G y t) x) := by
  rw [(fderiv_intervalIntegral_01 hG x).fderiv]
  have hint : IntervalIntegrable (fun t => fderiv ℝ (fun y => G y t) x) volume 0 1 := by
    have h1 : Continuous (fun p : H × ℝ => fderiv ℝ (Function.uncurry G) p) :=
      hG.continuous_fderiv (by simp)
    let hL : ((H × ℝ) →L[ℝ] E) →L[ℝ] (H →L[ℝ] E) :=
      (ContinuousLinearMap.compL ℝ H (H × ℝ) E).flip (ContinuousLinearMap.inl ℝ H ℝ)
    have hcont : Continuous (fun t : ℝ => fderiv ℝ (fun y => G y t) x) := by
      refine (hL.continuous.comp (h1.comp ((continuous_const (y := x)).prodMk continuous_id))).congr
        fun t => ?_
      have ha : HasFDerivAt (fun y : H => (y, t)) (ContinuousLinearMap.inl ℝ H ℝ) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
      have hb : HasFDerivAt (Function.uncurry G) (fderiv ℝ (Function.uncurry G) (x, t)) (x, t) :=
        (hG.differentiable (by simp) (x, t)).hasFDerivAt
      dsimp only [Function.comp_apply, id_eq, hL, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply]
      exact (hb.comp x ha).fderiv.symm
    exact hcont.intervalIntegrable 0 1
  exact (L.intervalIntegral_comp_comm hint).symm

lemma extDeriv_intervalIntegral_01 {d k : ℕ}
    {F : Euc d → ℝ → (Euc d) [⋀^Fin k]→L[ℝ] ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F)) (x : Euc d) :
    extDeriv (fun y => ∫ t in (0 : ℝ)..1, F y t) x =
      ∫ t in (0 : ℝ)..1, extDeriv (fun y => F y t) x :=
  clm_fderiv_intervalIntegral_01 (alternatizeUncurryFinCLM ℝ (Euc d) ℝ (n := k)) hF x

lemma intervalIntegral_periodic_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : Continuous g) (hper : ∀ t, g (t + 1) = g t) (c : ℝ) :
    (∫ t in (0 : ℝ)..1, g (t + c)) = ∫ t in (0 : ℝ)..1, g t := by
  have hint : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable a b
  have h1 : (∫ t in (0 : ℝ)..1, g (t + c)) = ∫ t in c..(1 + c), g t := by
    simp [intervalIntegral.integral_comp_add_right]
  have h2 : (∫ t in (1 : ℝ)..(1 + c), g t) = ∫ t in (0 : ℝ)..c, g t := by
    have := intervalIntegral.integral_comp_add_right g (1 : ℝ) (a := (0 : ℝ)) (b := c)
    simp only [zero_add, add_comm c 1] at this
    rw [← this]
    exact intervalIntegral.integral_congr fun t _ => hper t
  rw [h1]
  have ha := intervalIntegral.integral_add_adjacent_intervals (hint 0 c) (hint c (1 + c))
  have hb := intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 (1 + c))
  rw [h2] at hb
  have hc : (∫ t in (0 : ℝ)..c, g t) + (∫ t in c..(1 + c), g t) =
      (∫ t in (0 : ℝ)..1, g t) + (∫ t in (0 : ℝ)..c, g t) := ha.trans hb.symm
  rw [add_comm (∫ t in (0 : ℝ)..1, g t)] at hc
  exact add_left_cancel hc

end ParametricIntegralLemmas

section CartanAndHomotopy

lemma isBoundedLinearMap_curryLeft {d k : ℕ} (v : Euc d) :
    IsBoundedLinearMap ℝ (fun ω : (Euc d) [⋀^Fin (k + 1)]→L[ℝ] ℝ => ω.curryLeft v) where
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bound := ⟨‖v‖ + 1, by positivity, fun ω => by
    have h1 : ‖ω.curryLeft v‖ ≤ ‖ω.curryLeft‖ * ‖v‖ := ω.curryLeft.le_opNorm v
    rw [ContinuousAlternatingMap.norm_curryLeft] at h1
    nlinarith [norm_nonneg ω]⟩

lemma cartan_const_vector {d k : ℕ}
    {Ω : Euc d → (Euc d) [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hΩ : ContDiff ℝ (⊤ : ℕ∞) Ω) (v : Euc d) (p : Euc d) :
    extDeriv (fun x => (Ω x).curryLeft v) p + (extDeriv Ω p).curryLeft v =
      fderiv ℝ Ω p v := by
  have hdΩ : DifferentiableAt ℝ Ω p := (hΩ.differentiable (by simp) p)
  have hcurr_diff : DifferentiableAt ℝ (fun x => (Ω x).curryLeft v) p :=
    ((isBoundedLinearMap_curryLeft (d := d) (k := k) v).hasFDerivAt.comp p
      hdΩ.hasFDerivAt).differentiableAt
  ext w
  rw [ContinuousAlternatingMap.add_apply, curryLeft_apply_apply,
    extDeriv_apply hcurr_diff, extDeriv_apply hdΩ]
  rw [Fin.sum_univ_succ (f := fun i : Fin (k + 2) =>
    (-1 : ℤ) ^ (i : ℕ) • fderiv ℝ (fun x => Ω x (i.removeNth (Matrix.vecCons v w))) p
      (Matrix.vecCons v w i))]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ', neg_one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  have h0 : Fin.removeNth (0 : Fin (k + 2)) (Matrix.vecCons v w) = w := by
    ext i; rfl
  have hsucc : ∀ i : Fin (k + 1),
      Fin.removeNth i.succ (Matrix.vecCons v w) = Matrix.vecCons v (i.removeNth w) := by
    intro i; ext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [Fin.removeNth, Fin.succAbove, Fin.castSucc_succ, Fin.succ_lt_succ_iff,
        Matrix.cons_val_succ]
      split_ifs <;> rfl
  simp only [h0, hsucc, curryLeft_apply_apply]
  have hfd : fderiv ℝ (fun x => Ω x w) p v = (fderiv ℝ Ω p v) w :=
    fderiv_continuousAlternatingMap_apply_const_apply hdΩ w v
  rw [hfd, add_left_comm, ← Finset.sum_add_distrib]
  simp

lemma avgCoord_homotopy {d k : ℕ}
    {Ω : Euc d → (Euc d) [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hΩ : ContDiff ℝ (⊤ : ℕ∞) Ω) (hclosed : extDeriv Ω = 0)
    (v : Euc d) (hper : ∀ p, Ω (p + v) = Ω p) :
    let A : Euc d → (Euc d) [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
      fun p => ∫ t in (0 : ℝ)..1, Ω (p + t • v)
    let H : Euc d → (Euc d) [⋀^Fin k]→L[ℝ] ℝ :=
      fun p => ∫ t in (0 : ℝ)..1, (1 - t) • (Ω (p + t • v)).curryLeft v
    ContDiff ℝ (⊤ : ℕ∞) A ∧
      ContDiff ℝ (⊤ : ℕ∞) H ∧
      extDeriv H = A - Ω ∧
      (∀ (p : Euc d) (s : ℝ), A (p + s • v) = A p) := by
  intro A H
  have hΩ_pt : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun (x : Euc d) (t : ℝ) => Ω (x + t • v)) :=
    hΩ.comp ((contDiff_fst (𝕜 := ℝ) (E := Euc d) (F := ℝ)).add
      ((contDiff_snd (𝕜 := ℝ) (E := Euc d) (F := ℝ)).smul (contDiff_const (c := v))))
  have hA_smooth : ContDiff ℝ (⊤ : ℕ∞) A :=
    contDiff_infty_intervalIntegral_01 hΩ_pt
  have hH_pt : ContDiff ℝ (⊤ : ℕ∞)
      (Function.uncurry fun (x : Euc d) (t : ℝ) => (1 - t) • (Ω (x + t • v)).curryLeft v) :=
    ((contDiff_const (c := (1 : ℝ))).sub (contDiff_snd (𝕜 := ℝ) (E := Euc d) (F := ℝ))).smul
      (((isBoundedLinearMap_curryLeft (d := d) (k := k) v).contDiff.of_le le_top).comp hΩ_pt)
  have hH_smooth : ContDiff ℝ (⊤ : ℕ∞) H :=
    contDiff_infty_intervalIntegral_01 hH_pt
  have hdH : extDeriv H = A - Ω := by
    funext p
    rw [extDeriv_intervalIntegral_01 hH_pt p]
    have hstep : ∀ t : ℝ,
        extDeriv (fun y => (1 - t) • (Ω (y + t • v)).curryLeft v) p =
          (1 - t) • fderiv ℝ Ω (p + t • v) v := by
      intro t
      refine (extDeriv_fun_smul (1 - t) (fun y => (Ω (y + t • v)).curryLeft v)).trans ?_
      congr 1
      have hΩt : ContDiff ℝ (⊤ : ℕ∞) (fun y => Ω (y + t • v)) :=
        hΩ.comp (contDiff_id.add contDiff_const)
      have hcart := cartan_const_vector hΩt v p
      have hdΩt : extDeriv (fun y => Ω (y + t • v)) p = 0 := by
        have h1 : fderiv ℝ (fun y => Ω (y + t • v)) p = fderiv ℝ Ω (p + t • v) := by
          have ha : HasFDerivAt (fun y => y + t • v) (ContinuousLinearMap.id ℝ (Euc d)) p :=
            (hasFDerivAt_id p).add_const (t • v)
          have hb : HasFDerivAt Ω (fderiv ℝ Ω (p + t • v)) (p + t • v) :=
            (hΩ.differentiable (by simp) (p + t • v)).hasFDerivAt
          simpa [Function.comp_def] using (hb.comp p ha).fderiv
        change ContinuousAlternatingMap.alternatizeUncurryFin
          (fderiv ℝ (fun y => Ω (y + t • v)) p) = 0
        rw [h1]
        exact congrFun hclosed (p + t • v)
      rw [hdΩt, curryLeft_zero, zero_apply, add_zero] at hcart
      rw [hcart]
      have ha : HasFDerivAt (fun y => y + t • v) (ContinuousLinearMap.id ℝ (Euc d)) p :=
        (hasFDerivAt_id p).add_const (t • v)
      have hb : HasFDerivAt Ω (fderiv ℝ Ω (p + t • v)) (p + t • v) :=
        (hΩ.differentiable (by simp) (p + t • v)).hasFDerivAt
      simpa [Function.comp_def] using congrArg (fun M => M v) (hb.comp p ha).fderiv
    simp_rw [hstep]
    let φ : ℝ → (Euc d) [⋀^Fin (k + 1)]→L[ℝ] ℝ := fun t => (1 - t) • Ω (p + t • v)
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
        (-Ω (p + t • v) + (1 - t) • fderiv ℝ Ω (p + t • v) v) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
      have h2 : HasDerivAt (fun s : ℝ => p + s • v) v t := by
        simpa using (hasDerivAt_const t p).fun_add ((hasDerivAt_id' t).smul_const v)
      have h3 : HasDerivAt (fun s : ℝ => Ω (p + s • v)) (fderiv ℝ Ω (p + t • v) v) t :=
        ((hΩ.differentiable (by simp) (p + t • v)).hasFDerivAt).comp_hasDerivAt t h2
      simpa [φ, neg_one_smul, add_comm] using h1.fun_smul h3
    have hcont1 : Continuous (fun t : ℝ => Ω (p + t • v)) :=
      hΩ.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hcont2 : Continuous (fun t : ℝ => (1 - t) • fderiv ℝ Ω (p + t • v) v) := by
      have hc : Continuous (fun t : ℝ => fderiv ℝ Ω (p + t • v)) :=
        (hΩ.continuous_fderiv (by simp)).comp
          (continuous_const.add (continuous_id.smul continuous_const))
      exact (continuous_const.sub continuous_id).smul
        (((ContinuousLinearMap.apply ℝ _ v).continuous).comp hc)
    have hneg : Continuous (fun t : ℝ => -Ω (p + t • v)) := hcont1.neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := φ) (f' := fun t => -Ω (p + t • v) + (1 - t) • fderiv ℝ Ω (p + t • v) v)
      (a := (0 : ℝ)) (b := 1)
      (fun t _ => hφ_deriv t)
      ((hneg.add hcont2).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_add (hneg.intervalIntegrable 0 1)
      (hcont2.intervalIntegrable 0 1), intervalIntegral.integral_neg] at hftc
    have hφ1 : φ 1 = 0 := by simp [φ]
    have hφ0 : φ 0 = Ω p := by simp [φ]
    rw [hφ1, hφ0, zero_sub] at hftc
    change (∫ t in (0 : ℝ)..1, (1 - t) • fderiv ℝ Ω (p + t • v) v) = A p - Ω p
    have hres := eq_sub_of_add_eq' hftc
    simpa [A, sub_neg_eq_add, sub_eq_add_neg, add_comm] using hres
  have hindep : ∀ (p : Euc d) (s : ℝ), A (p + s • v) = A p := by
    intro p s
    have hg : Continuous (fun t : ℝ => Ω (p + t • v)) :=
      hΩ.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hper' : ∀ t : ℝ, Ω (p + (t + 1) • v) = Ω (p + t • v) := by
      intro t
      rw [add_smul, one_smul, ← add_assoc, hper]
    have hshift := intervalIntegral_periodic_shift hg hper' s
    have hcongr : (fun t : ℝ => Ω (p + s • v + t • v)) = fun t : ℝ => Ω (p + (t + s) • v) := by
      funext t
      rw [add_smul, add_assoc, add_comm (t • v) (s • v), ← add_assoc]
    change (∫ t in (0 : ℝ)..1, Ω (p + s • v + t • v)) = ∫ t in (0 : ℝ)..1, Ω (p + t • v)
    rw [hcongr, hshift]
  exact ⟨hA_smooth, hH_smooth, hdH, hindep⟩

lemma isBoundedBilinearMap_eval1 (d : ℕ) :
    IsBoundedBilinearMap ℝ
      (fun x : ((Euc d) [⋀^Fin 1]→L[ℝ] ℝ) × Euc d => x.1 (fun _ => x.2)) where
  add_left _ _ _ := rfl
  smul_left _ _ _ := rfl
  add_right α v₁ v₂ := by
    have h := α.map_update_add (fun _ : Fin 1 => v₁) (0 : Fin 1) v₁ v₂
    have h0 : Function.update (fun _ : Fin 1 => v₁) 0 (v₁ + v₂) = fun _ => v₁ + v₂ := by
      ext i; fin_cases i; simp
    have h1 : Function.update (fun _ : Fin 1 => v₁) 0 v₁ = fun _ => v₁ := by
      ext i; fin_cases i; simp
    have h2 : Function.update (fun _ : Fin 1 => v₁) 0 v₂ = fun _ => v₂ := by
      ext i; fin_cases i; simp
    rwa [h0, h1, h2] at h
  smul_right c α v := by
    have h := α.map_update_smul (fun _ : Fin 1 => v) (0 : Fin 1) c v
    have h0 : Function.update (fun _ : Fin 1 => v) 0 (c • v) = fun _ => c • v := by
      ext i; fin_cases i; simp
    have h1 : Function.update (fun _ : Fin 1 => v) 0 v = fun _ => v := by
      ext i; fin_cases i; simp
    rw [h0, h1] at h
    simpa [smul_eq_mul] using h
  bound := ⟨1, zero_lt_one, fun α v => by simpa using α.le_opNorm (fun _ : Fin 1 => v)⟩

lemma poincare_one_form {d : ℕ}
    {α : Euc d → (Euc d) [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : ContDiff ℝ (⊤ : ℕ∞) α) (hclosed : extDeriv α = 0) :
    let F : Euc d → ℝ := fun p => ∫ t in (0 : ℝ)..1, α (t • p) (fun _ => p)
    ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ p v, fderiv ℝ F p v = α p (fun _ => v) := by
  intro F
  have hpt : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun (y : Euc d) (t : ℝ) =>
      α (t • y) (fun _ => y)) := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Euc d × ℝ => α (q.2 • q.1)) :=
      hα.comp ((contDiff_snd (𝕜 := ℝ) (E := Euc d) (F := ℝ)).smul
        (contDiff_fst (𝕜 := ℝ) (E := Euc d) (F := ℝ)))
    exact ((isBoundedBilinearMap_eval1 d).contDiff.of_le le_top).comp (h1.prodMk contDiff_fst)
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_infty_intervalIntegral_01 hpt
  have hF_deriv : ∀ p v, fderiv ℝ F p v = α p (fun _ => v) := by
    intro p v
    have hfd := clm_fderiv_intervalIntegral_01
      (ContinuousLinearMap.apply ℝ ℝ v) hpt p
    change (ContinuousLinearMap.apply ℝ ℝ v) (fderiv ℝ F p) = _
    rw [hfd]
    have hterm : ∀ t : ℝ, (ContinuousLinearMap.apply ℝ ℝ v)
        (fderiv ℝ (fun y => α (t • y) (fun _ => y)) p) =
        α (t • p) (fun _ => v) + t * (fderiv ℝ α (t • p) p) (fun _ => v) := by
      intro t
      have hα_t : HasFDerivAt (fun y : Euc d => α (t • y))
          ((fderiv ℝ α (t • p)).comp (t • ContinuousLinearMap.id ℝ (Euc d))) p :=
        ((hα.differentiable (by simp) (t • p)).hasFDerivAt).comp p
          ((hasFDerivAt_id p).const_smul t)
      have hcomp := hasFDerivAt_bilin_comp (isBoundedBilinearMap_eval1 d)
        hα_t (hasFDerivAt_id p)
      have hval := congrArg (fun M => M v) hcomp.fderiv
      dsimp only [id_eq] at hval
      change fderiv ℝ (fun y => α (t • y) (fun _ => y)) p v = _
      rw [hval]
      simp only [IsBoundedBilinearMap.deriv_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, _root_.smul_apply,
        ContinuousLinearMap.id_apply, map_smul, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul]
      have h0 : extDeriv α (t • p) ![v, p] = 0 := by
        rw [congrFun hclosed (t • p)]; rfl
      rw [extDeriv_apply (hα.differentiable (by simp) (t • p))] at h0
      rw [Fin.sum_univ_two] at h0
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
        neg_smul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
      have hr0 : Fin.removeNth (0 : Fin 2) ![v, p] = fun _ => p := by
        ext i; fin_cases i; rfl
      have hr1 : Fin.removeNth (1 : Fin 2) ![v, p] = fun _ => v := by
        ext i; fin_cases i; rfl
      rw [hr0, hr1] at h0
      have hfd1 := fderiv_continuousAlternatingMap_apply_const_apply
          (hα.differentiable (by simp) (t • p)) (fun _ : Fin 1 => p) v
      have hfd2 := fderiv_continuousAlternatingMap_apply_const_apply
          (hα.differentiable (by simp) (t • p)) (fun _ : Fin 1 => v) p
      rw [hfd1, hfd2] at h0
      have hsymm : (fderiv ℝ α (t • p) v) (fun _ => p) = (fderiv ℝ α (t • p) p) (fun _ => v) :=
        eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
      rw [hsymm, add_comm]
    simp_rw [hterm]
    let φ : ℝ → ℝ := fun t => t * α (t • p) (fun _ => v)
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
        (α (t • p) (fun _ => v) + t * (fderiv ℝ α (t • p) p) (fun _ => v)) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => s • p) p t := by
        simpa using (hasDerivAt_id t).smul_const p
      have h2 : HasDerivAt (fun s : ℝ => α (s • p)) (fderiv ℝ α (t • p) p) t :=
        ((hα.differentiable (by simp) (t • p)).hasFDerivAt).comp_hasDerivAt t h1
      have h3 : HasDerivAt (fun s : ℝ => α (s • p) (fun _ => v))
          ((fderiv ℝ α (t • p) p) (fun _ => v)) t := by
        have hb := ((isBoundedBilinearMap_eval1 d).hasFDerivAt (α (t • p), v)).comp_hasDerivAt t
          (h2.prodMk (hasDerivAt_const t v))
        have hzero : α (t • p) (fun _ : Fin 1 => (0 : Euc d)) = 0 :=
          (α (t • p)).map_coord_zero (0 : Fin 1) rfl
        have hb' : HasDerivAt (fun s : ℝ => α (s • p) (fun _ => v))
            (α (t • p) (fun _ => 0) + (fderiv ℝ α (t • p) p) (fun _ => v)) t := hb
        rwa [hzero, zero_add] at hb'
      have hmul := (hasDerivAt_id' t).fun_mul h3
      simpa [φ, one_mul] using hmul
    have hcont : Continuous (fun t : ℝ =>
        α (t • p) (fun _ => v) + t * (fderiv ℝ α (t • p) p) (fun _ => v)) := by
      have hc1 : Continuous (fun t : ℝ => α (t • p)) :=
        hα.continuous.comp (continuous_id.smul continuous_const)
      have hc2 : Continuous (fun t : ℝ => fderiv ℝ α (t • p) p) :=
        ((ContinuousLinearMap.apply ℝ _ p).continuous).comp
          ((hα.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const))
      have heval : Continuous (fun ω : (Euc d) [⋀^Fin 1]→L[ℝ] ℝ => ω (fun _ => v)) :=
        (isBoundedBilinearMap_eval1 d).continuous.comp (continuous_id.prodMk continuous_const)
      exact (heval.comp hc1).add (continuous_id.mul (heval.comp hc2))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := φ)
      (a := (0 : ℝ)) (b := 1) (fun t _ => hφ_deriv t) (hcont.intervalIntegrable 0 1)
    simpa [φ] using hftc
  exact ⟨hF_smooth, hF_deriv⟩

end CartanAndHomotopy

/-! ### Part 2: Smooth Quotient Manifolds by Discrete Lattice Actions -/

section SmoothLatticeQuotient

def cube (d : ℕ) (p₀ : Euc d) : Set (Euc d) :=
  {p : Euc d | ∀ i : Fin d, |p i - p₀ i| < (1 / 4 : ℝ)}

lemma isOpen_cube (d : ℕ) (p₀ : Euc d) : IsOpen (cube d p₀) := by
  have heq : cube d p₀ = ⋂ i : Fin d, (fun p : Euc d => |p i - p₀ i|) ⁻¹' Set.Iio (1 / 4 : ℝ) := by
    ext p; simp [cube]
  rw [heq]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Iio.preimage
      (((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).sub continuous_const).abs)

lemma self_mem_cube (d : ℕ) (p₀ : Euc d) : p₀ ∈ cube d p₀ := by
  intro i; norm_num

structure SmoothLatticeAction (G : Type) (d : ℕ) [Group G] [MulAction G (Euc d)] : Prop where
  smooth_smul : ∀ g : G, ContDiff ℝ (⊤ : ℕ∞) (fun p : Euc d => g • p)
  sep : ∀ (p₀ : Euc d) (g : G) (p₁ : Euc d), p₁ ∈ cube d p₀ → g • p₁ ∈ cube d p₀ → g = 1
  prop_disc : ProperlyDiscontinuousSMul G (Euc d)
  compact_fund : ∃ K : Set (Euc d), IsCompact K ∧ ∀ p : Euc d, ∃ g : G, g • p ∈ K

variable {G : Type} {d : ℕ} [Group G] [MulAction G (Euc d)]

abbrev LatticeQuot (G : Type) (d : ℕ) [Group G] [MulAction G (Euc d)] :=
  MulAction.orbitRel.Quotient G (Euc d)

abbrev lqMk (p : Euc d) : LatticeQuot G d :=
  Quotient.mk (MulAction.orbitRel G (Euc d)) p

lemma lqMk_smul (g : G) (p : Euc d) : (lqMk (G := G) (g • p)) = lqMk p :=
  Quotient.sound ⟨g, rfl⟩

lemma lqMk_eq_iff (p₁ p₂ : Euc d) :
    (lqMk (G := G) p₁) = lqMk p₂ ↔ ∃ g : G, g • p₂ = p₁ := by
  constructor
  · intro h
    exact Quotient.exact h
  · rintro ⟨g, rfl⟩
    exact lqMk_smul g p₂

lemma continuousConstSMul_of_lattice (hG : SmoothLatticeAction G d) :
    ContinuousConstSMul G (Euc d) :=
  ⟨fun g => (hG.smooth_smul g).continuous⟩

lemma isOpenMap_lqMk (hG : SmoothLatticeAction G d) :
    IsOpenMap (lqMk (G := G) (d := d)) := by
  intro U hU
  rw [isOpen_coinduced]
  have heq : lqMk (G := G) ⁻¹' (lqMk '' U) = ⋃ g : G, (fun p : Euc d => g • p) ⁻¹' U := by
    ext p
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, lqMk_eq_iff]
    constructor
    · rintro ⟨u, hu, g, rfl⟩
      exact ⟨g, hu⟩
    · rintro ⟨g, hg⟩
      exact ⟨g • p, hg, g, rfl⟩
  change IsOpen (lqMk (G := G) ⁻¹' (lqMk '' U))
  rw [heq]
  exact isOpen_iUnion fun g => hU.preimage (hG.smooth_smul g).continuous

lemma compactSpace_of_lattice (hG : SmoothLatticeAction G d) :
    CompactSpace (LatticeQuot G d) := by
  obtain ⟨K, hK, hcov⟩ := hG.compact_fund
  rw [← isCompact_univ_iff]
  have huniv : lqMk (G := G) '' K = Set.univ := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    induction x using Quotient.inductionOn with | _ p =>
    obtain ⟨g, hg⟩ := hcov p
    exact ⟨g • p, hg, lqMk_smul g p⟩
  rw [← huniv]
  exact hK.image continuous_quot_mk

lemma connectedSpace_of_lattice : ConnectedSpace (LatticeQuot G d) where
  isPreconnected_univ := by
    have hsurj : Function.Surjective (lqMk (G := G) (d := d)) := Quotient.mk_surjective
    rw [← Set.image_univ_of_surjective hsurj]
    exact isPreconnected_univ.image _ continuous_quot_mk.continuousOn
  toNonempty := ⟨lqMk 0⟩

lemma t2Space_of_lattice (hG : SmoothLatticeAction G d) :
    T2Space (LatticeQuot G d) := by
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  have _ : ContinuousConstSMul G (Euc d) := continuousConstSMul_of_lattice hG
  have _ : ProperSMul G (Euc d) := properlyDiscontinuousSMul_iff_properSMul.mp hG.prop_disc
  exact t2Space_quotient_mulAction_of_properSMul

lemma lqMk_injOn_cube (hG : SmoothLatticeAction G d) (p₀ : Euc d) :
    Set.InjOn (lqMk (G := G)) (cube d p₀) := by
  intro p₁ hp₁ p₂ hp₂ heq
  obtain ⟨g, rfl⟩ := (lqMk_eq_iff p₁ p₂).mp heq
  have hg : g = 1 := hG.sep p₀ g p₂ hp₂ hp₁
  simp [hg]

open scoped Classical in
noncomputable def chartOf (hG : SmoothLatticeAction G d) (p₀ : Euc d) :
    OpenPartialHomeomorph (LatticeQuot G d) (Euc d) where
  toFun x := if hx : ∃ p ∈ cube d p₀, lqMk p = x then hx.choose else 0
  invFun := lqMk
  source := lqMk '' cube d p₀
  target := cube d p₀
  map_source' := by
    intro x hx
    have hx' : ∃ p ∈ cube d p₀, lqMk (G := G) p = x := hx
    change (if h : ∃ p ∈ cube d p₀, lqMk p = x then h.choose else 0) ∈ cube d p₀
    rw [dif_pos hx']
    exact hx'.choose_spec.1
  map_target' := fun y hy => ⟨y, hy, rfl⟩
  left_inv' := by
    intro x hx
    have hx' : ∃ p ∈ cube d p₀, lqMk (G := G) p = x := hx
    change lqMk (if h : ∃ p ∈ cube d p₀, lqMk p = x then h.choose else 0) = x
    rw [dif_pos hx']
    exact hx'.choose_spec.2
  right_inv' := by
    intro y hy
    have hx : ∃ p ∈ cube d p₀, lqMk p = lqMk (G := G) y := ⟨y, hy, rfl⟩
    simp only [dif_pos hx]
    exact lqMk_injOn_cube hG p₀ hx.choose_spec.1 hy hx.choose_spec.2
  open_source := isOpenMap_lqMk hG _ (isOpen_cube d p₀)
  open_target := isOpen_cube d p₀
  continuousOn_invFun := continuous_quot_mk.continuousOn
  continuousOn_toFun := by
    rw [continuousOn_open_iff (isOpenMap_lqMk hG _ (isOpen_cube d p₀))]
    intro W hW
    have heq : (lqMk (G := G) '' cube d p₀) ∩
        ((fun x => if hx : ∃ p ∈ cube d p₀, lqMk p = x then hx.choose else 0) ⁻¹' W) =
        lqMk '' (cube d p₀ ∩ W) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨hx, hW'⟩
        simp only [dif_pos hx] at hW'
        exact ⟨hx.choose, ⟨hx.choose_spec.1, hW'⟩, hx.choose_spec.2⟩
      · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
        have hx : ∃ q ∈ cube d p₀, lqMk q = lqMk (G := G) p := ⟨p, hp1, rfl⟩
        refine ⟨hx, ?_⟩
        simp only [dif_pos hx]
        have hch : hx.choose = p :=
          lqMk_injOn_cube hG p₀ hx.choose_spec.1 hp1 hx.choose_spec.2
        rwa [hch]
    rw [heq]
    exact isOpenMap_lqMk hG _ ((isOpen_cube d p₀).inter hW)

lemma chartOf_symm_eq (hG : SmoothLatticeAction G d) (p₀ : Euc d) :
    ((chartOf hG p₀).symm : Euc d → LatticeQuot G d) = lqMk := rfl

lemma chartOf_apply_lqMk (hG : SmoothLatticeAction G d) (p₀ : Euc d)
    {y : Euc d} (hy : y ∈ cube d p₀) :
    chartOf hG p₀ (lqMk y) = y :=
  (chartOf hG p₀).right_inv hy

lemma chartOf_trans_eventuallyEq (hG : SmoothLatticeAction G d) (p₁ p₂ : Euc d)
    {y : Euc d} (hy : y ∈ ((chartOf hG p₁).symm.trans (chartOf hG p₂)).source) :
    ∃ g : G, ∀ᶠ z in 𝓝 y, chartOf hG p₂ (lqMk z) = g • z := by
  have hy2 : lqMk (G := G) y ∈ (chartOf hG p₂).source := hy.2
  obtain ⟨y₂, hy₂, heq⟩ := hy2
  obtain ⟨g, hg⟩ := (lqMk_eq_iff y₂ y).mp heq
  refine ⟨g, ?_⟩
  have hopen : IsOpen ((fun z : Euc d => g • z) ⁻¹' cube d p₂) :=
    (isOpen_cube d p₂).preimage (hG.smooth_smul g).continuous
  have hmem : y ∈ (fun z : Euc d => g • z) ⁻¹' cube d p₂ := by
    show g • y ∈ cube d p₂
    rwa [hg]
  filter_upwards [hopen.mem_nhds hmem] with z hz
  rw [← lqMk_smul g z, chartOf_apply_lqMk hG p₂ hz]

noncomputable def chartedSpaceOf (hG : SmoothLatticeAction G d) :
    ChartedSpace (Euc d) (LatticeQuot G d) where
  atlas := Set.range (chartOf hG)
  chartAt x := chartOf hG (Quotient.out x)
  mem_chart_source x := ⟨Quotient.out x, self_mem_cube d _, Quotient.out_eq x⟩
  chart_mem_atlas x := ⟨Quotient.out x, rfl⟩

lemma isManifoldOf (hG : SmoothLatticeAction G d) :
    letI := chartedSpaceOf hG
    IsManifold (𝓡 d) (⊤ : ℕ∞) (LatticeQuot G d) := by
  let _ := chartedSpaceOf hG
  have _ : HasGroupoid (LatticeQuot G d) (contDiffGroupoid (⊤ : ℕ∞) (𝓡 d)) := ⟨by
    intro e₁ e₂ he₁ he₂
    obtain ⟨p₁, rfl⟩ := he₁
    obtain ⟨p₂, rfl⟩ := he₂
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · rw [contDiffPregroupoid]
      simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
        Function.id_comp, Set.preimage_id_eq, Set.range_id, Set.inter_univ, id_eq]
      intro y hy
      obtain ⟨g, hfg⟩ := chartOf_trans_eventuallyEq hG p₁ p₂ hy
      exact ((hG.smooth_smul g).contDiffAt.congr_of_eventuallyEq hfg).contDiffWithinAt
    · rw [contDiffPregroupoid]
      simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
        Function.id_comp, Set.preimage_id_eq, Set.range_id, Set.inter_univ, id_eq]
      intro y hy
      have hy' : y ∈ ((chartOf hG p₂).symm.trans (chartOf hG p₁)).source := hy
      obtain ⟨g, hfg⟩ := chartOf_trans_eventuallyEq hG p₂ p₁ hy'
      exact ((hG.smooth_smul g).contDiffAt.congr_of_eventuallyEq hfg).contDiffWithinAt⟩
  exact ⟨⟩

lemma contMDiff_lqMk (hG : SmoothLatticeAction G d) :
    letI := chartedSpaceOf hG
    ContMDiff (𝓡 d) (𝓡 d) (⊤ : ℕ∞) (lqMk (G := G) (d := d)) := by
  let _ := chartedSpaceOf hG
  intro y
  rw [contMDiffAt_iff]
  refine ⟨continuous_quot_mk.continuousAt, ?_⟩
  simp only [extChartAt_model_space_eq_id, modelWithCornersSelf_coe, Set.range_id]
  have hy : y ∈ ((chartOf hG y).symm.trans (chartAt (Euc d) (lqMk (G := G) y))).source := by
    refine ⟨self_mem_cube d y, ?_⟩
    exact mem_chart_source (Euc d) (lqMk (G := G) y)
  obtain ⟨g, hfg⟩ := chartOf_trans_eventuallyEq hG y (Quotient.out (lqMk (G := G) y)) hy
  have hfg' : (fun z : Euc d => chartAt (Euc d) (lqMk (G := G) y) (lqMk z)) =ᶠ[𝓝 y]
      (fun z : Euc d => g • z) := hfg
  exact ((hG.smooth_smul g).contDiffAt.congr_of_eventuallyEq hfg').contDiffWithinAt

lemma mfderiv_lqMk_eq (hG : SmoothLatticeAction G d) (y : Euc d) :
    letI := chartedSpaceOf hG
    ∃ g : G, g • y = Quotient.out (lqMk (G := G) y) ∧
      mfderiv (𝓡 d) (𝓡 d) (lqMk (G := G)) y = fderiv ℝ (fun z : Euc d => g • z) y := by
  let _ := chartedSpaceOf hG
  have heq : lqMk (G := G) (Quotient.out (lqMk (G := G) y)) = lqMk y := Quotient.out_eq _
  obtain ⟨g, hg⟩ := (lqMk_eq_iff _ y).mp heq
  refine ⟨g, hg, ?_⟩
  have hmd : MDifferentiableAt (𝓡 d) (𝓡 d) (lqMk (G := G)) y :=
    (contMDiff_lqMk hG y).mdifferentiableAt (by simp)
  rw [hmd.mfderiv]
  have hopen : IsOpen ((fun z : Euc d => g • z) ⁻¹' cube d (Quotient.out (lqMk (G := G) y))) :=
    (isOpen_cube d _).preimage (hG.smooth_smul g).continuous
  have hmem : y ∈ (fun z : Euc d => g • z) ⁻¹' cube d (Quotient.out (lqMk (G := G) y)) := by
    show g • y ∈ cube d (Quotient.out (lqMk (G := G) y))
    rw [hg]
    exact self_mem_cube d _
  have hfeq : writtenInExtChartAt (𝓡 d) (𝓡 d) y (lqMk (G := G)) =ᶠ[𝓝 y]
      (fun z : Euc d => g • z) := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    change chartOf hG (Quotient.out (lqMk (G := G) y)) (lqMk z) = g • z
    rw [← lqMk_smul g z, chartOf_apply_lqMk hG _ hz]
  rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
    modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  exact hfeq.fderiv_eq

lemma mfderiv_lqMk_out (hG : SmoothLatticeAction G d) (x : LatticeQuot G d) :
    letI := chartedSpaceOf hG
    mfderiv (𝓡 d) (𝓡 d) (lqMk (G := G)) (Quotient.out x) =
      ContinuousLinearMap.id ℝ (Euc d) := by
  let _ := chartedSpaceOf hG
  obtain ⟨g, hg, hmf⟩ := mfderiv_lqMk_eq hG (Quotient.out x)
  have hout : lqMk (G := G) (Quotient.out x) = x := Quotient.out_eq x
  rw [hout] at hg
  have hg1 : g = 1 := hG.sep (Quotient.out x) g (Quotient.out x)
    (self_mem_cube d _) (by rw [hg]; exact self_mem_cube d _)
  rw [hmf, hg1]
  simp only [one_smul]
  exact fderiv_id

lemma chartRep_chartOf_eq (hG : SmoothLatticeAction G d) (p₀ : Euc d) {k : ℕ}
    (ω : RawForm d (LatticeQuot G d) k) :
    letI := chartedSpaceOf hG
    chartRep (chartOf hG p₀) ω = pullbackForm (dM := d) (dN := d) (lqMk (G := G)) ω := rfl

lemma isSmoothForm_lq_iff (hG : SmoothLatticeAction G d) {k : ℕ}
    (ω : RawForm d (LatticeQuot G d) k) :
    letI := chartedSpaceOf hG
    IsSmoothForm ω ↔ ContDiff ℝ (⊤ : ℕ∞) (pullbackForm (dM := d) (dN := d) (lqMk (G := G)) ω) := by
  let _ := chartedSpaceOf hG
  constructor
  · intro h
    rw [contDiff_iff_contDiffAt]
    intro y
    have h1 := h (chartOf hG y) ⟨y, rfl⟩
    rw [chartRep_chartOf_eq hG y ω] at h1
    exact h1.contDiffAt ((isOpen_cube d y).mem_nhds (self_mem_cube d y))
  · intro h e he
    obtain ⟨p₀, rfl⟩ := he
    rw [chartRep_chartOf_eq hG p₀ ω]
    exact h.contDiffOn

def IsLatticeInvForm (G : Type) {d k : ℕ} [Group G] [MulAction G (Euc d)]
    (α : Euc d → (Euc d) [⋀^Fin k]→L[ℝ] ℝ) : Prop :=
  ∀ (g : G) (y : Euc d),
    (α (g • y)).compContinuousLinearMap (fderiv ℝ (fun z : Euc d => g • z) y) = α y

lemma pullbackForm_lqMk_inv (hG : SmoothLatticeAction G d) {k : ℕ}
    (ω : RawForm d (LatticeQuot G d) k) :
    letI := chartedSpaceOf hG
    IsLatticeInvForm G (pullbackForm (dM := d) (dN := d) (lqMk (G := G)) ω) := by
  let _ := chartedSpaceOf hG
  intro g y
  have hcomp : (lqMk (G := G) ∘ fun z : Euc d => g • z) = lqMk (G := G) :=
    funext fun z => lqMk_smul g z
  have h1 : MDifferentiableAt (𝓡 d) (𝓡 d) (lqMk (G := G)) (g • y) :=
    (contMDiff_lqMk hG (g • y)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 d) (𝓡 d) (fun z : Euc d => g • z) y :=
    ((hG.smooth_smul g).contMDiff.mdifferentiable (by simp)) y
  have hchain : (mfderiv (𝓡 d) (𝓡 d) (lqMk (G := G)) (g • y)).comp
      (fderiv ℝ (fun z : Euc d => g • z) y) = mfderiv (𝓡 d) (𝓡 d) (lqMk (G := G)) y := by
    have hm := mfderiv_comp y h1 h2
    rw [hcomp, mfderiv_eq_fderiv] at hm
    exact hm.symm
  ext v
  change (ω (lqMk (g • y))) (fun i =>
      (mfderiv (𝓡 d) (𝓡 d) (lqMk (G := G)) (g • y)) ((fderiv ℝ (fun z : Euc d => g • z) y) (v i))) =
    (ω (lqMk y)) (fun i => (mfderiv (𝓡 d) (𝓡 d) (lqMk (G := G)) y) (v i))
  rw [lqMk_smul]
  congr 1
  funext i
  exact congrArg (fun M => M (v i)) hchain

noncomputable def descForm {k : ℕ} (α : Euc d → (Euc d) [⋀^Fin k]→L[ℝ] ℝ) :
    RawForm d (LatticeQuot G d) k :=
  fun x => α (Quotient.out x)

lemma pullbackForm_descForm (hG : SmoothLatticeAction G d) {k : ℕ}
    {α : Euc d → (Euc d) [⋀^Fin k]→L[ℝ] ℝ} (hinv : IsLatticeInvForm G α) :
    letI := chartedSpaceOf hG
    pullbackForm (dM := d) (dN := d) (lqMk (G := G)) (descForm (G := G) α) = α := by
  let _ := chartedSpaceOf hG
  funext y
  obtain ⟨g, hg, hmf⟩ := mfderiv_lqMk_eq hG y
  simp only [pullbackForm, descForm, hmf, ← hg]
  exact hinv g y

lemma descForm_pullbackForm (hG : SmoothLatticeAction G d) {k : ℕ}
    (ω : RawForm d (LatticeQuot G d) k) :
    letI := chartedSpaceOf hG
    descForm (G := G) (pullbackForm (dM := d) (dN := d) (lqMk (G := G)) ω) = ω := by
  let _ := chartedSpaceOf hG
  funext x
  ext v
  simp only [descForm, pullbackForm, mfderiv_lqMk_out hG x, Quotient.out_eq x,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

lemma pullbackForm_lqMk_dForm (hG : SmoothLatticeAction G d) {k : ℕ}
    (ω : RawForm d (LatticeQuot G d) k) :
    letI := chartedSpaceOf hG
    IsSmoothForm ω →
      pullbackForm (dM := d) (dN := d) (lqMk (G := G)) (dForm ω) =
        extDeriv (pullbackForm (dM := d) (dN := d) (lqMk (G := G)) ω) := by
  let _ := chartedSpaceOf hG
  intro hω
  have hα : ContDiff ℝ (⊤ : ℕ∞) (pullbackForm (dM := d) (dN := d) (lqMk (G := G)) ω) :=
    (isSmoothForm_lq_iff hG ω).mp hω
  funext y
  obtain ⟨g, hg, hmf⟩ := mfderiv_lqMk_eq hG y
  simp only [pullbackForm, dForm, hmf]
  change (extDerivWithin (chartRep (chartOf hG (Quotient.out (lqMk (G := G) y))) ω)
      (cube d (Quotient.out (lqMk (G := G) y)))
      (chartOf hG (Quotient.out (lqMk (G := G) y)) (lqMk y))).compContinuousLinearMap
      (fderiv ℝ (fun z : Euc d => g • z) y) = _
  rw [chartRep_chartOf_eq hG _ ω, ← hg, ← lqMk_smul g y,
    chartOf_apply_lqMk hG _ (self_mem_cube d _),
    extDerivWithin, fderivWithin_of_isOpen (isOpen_cube d _) (self_mem_cube d _)]
  change (extDeriv (pullbackForm (dM := d) (dN := d) (lqMk (G := G)) ω)
      (g • y)).compContinuousLinearMap (fderiv ℝ (fun z : Euc d => g • z) y) = _
  have hpb := extDeriv_pullback (ω := pullbackForm (dM := d) (dN := d) (lqMk (G := G)) ω)
    (f := fun z : Euc d => g • z) (x := y)
    (hα.differentiable (by simp) (g • y))
    (hG.smooth_smul g).contDiffAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  rw [← hpb]
  have hinv_fn : (fun z : Euc d =>
      (pullbackForm (dM := d) (dN := d) (lqMk (G := G)) ω (g • z)).compContinuousLinearMap
        (fderiv ℝ (fun w : Euc d => g • w) z)) =
      pullbackForm (dM := d) (dN := d) (lqMk (G := G)) ω :=
    funext fun z => pullbackForm_lqMk_inv hG ω g z
  rw [hinv_fn]

lemma pullbackForm_lqMk_wedgeForm (hG : SmoothLatticeAction G d) {p q : ℕ}
    (ω₁ : RawForm d (LatticeQuot G d) p) (ω₂ : RawForm d (LatticeQuot G d) q) :
    letI := chartedSpaceOf hG
    pullbackForm (dM := d) (dN := d) (lqMk (G := G)) (wedgeForm ω₁ ω₂) =
      fun y => wedgeCALM (pullbackForm (dM := d) (dN := d) (lqMk (G := G)) ω₁ y)
        (pullbackForm (dM := d) (dN := d) (lqMk (G := G)) ω₂ y) := by
  let _ := chartedSpaceOf hG
  funext y
  let L : Euc d →L[ℝ] Euc d := mfderiv (𝓡 d) (𝓡 d) (lqMk (G := G)) y
  exact wedgeCALM_compCLM (ω₁ (lqMk y)) (ω₂ (lqMk y)) L

end SmoothLatticeQuotient

/-! ### Part 3: The 4D/5D Nilmanifolds `Nil4`, `Nil5`, and Principal `Circle`-Bundle -/

section ConcreteNilmanifolds

structure Γ4 where
  m0 : ℤ
  m1 : ℤ
  m2 : ℤ
  m3 : ℤ
  deriving DecidableEq

def Γ4.one : Γ4 := ⟨0, 0, 0, 0⟩

def Γ4.mul (a b : Γ4) : Γ4 :=
  ⟨a.m0 + b.m0, a.m1 + b.m1, a.m2 + b.m2, a.m3 + b.m3 + a.m0 * b.m1⟩

def Γ4.inv (a : Γ4) : Γ4 :=
  ⟨-a.m0, -a.m1, -a.m2, -a.m3 + a.m0 * a.m1⟩

lemma Γ4.mul_assoc_aux (a b c : Γ4) : Γ4.mul (Γ4.mul a b) c = Γ4.mul a (Γ4.mul b c) := by
  cases a; cases b; cases c
  simp only [Γ4.mul, Γ4.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

lemma Γ4.one_mul_aux (a : Γ4) : Γ4.mul Γ4.one a = a := by
  cases a; simp only [Γ4.mul, Γ4.one, Γ4.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

lemma Γ4.mul_one_aux (a : Γ4) : Γ4.mul a Γ4.one = a := by
  cases a; simp only [Γ4.mul, Γ4.one, Γ4.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

lemma Γ4.inv_mul_aux (a : Γ4) : Γ4.mul (Γ4.inv a) a = Γ4.one := by
  cases a; simp only [Γ4.mul, Γ4.inv, Γ4.one, Γ4.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

instance : Group Γ4 where
  one := Γ4.one
  mul := Γ4.mul
  inv := Γ4.inv
  mul_assoc := Γ4.mul_assoc_aux
  one_mul := Γ4.one_mul_aux
  mul_one := Γ4.mul_one_aux
  inv_mul_cancel := Γ4.inv_mul_aux

noncomputable def vec4 (a0 a1 a2 a3 : ℝ) : Euc 4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![a0, a1, a2, a3]

@[simp] lemma vec4_0 (a0 a1 a2 a3 : ℝ) : vec4 a0 a1 a2 a3 0 = a0 := rfl
@[simp] lemma vec4_1 (a0 a1 a2 a3 : ℝ) : vec4 a0 a1 a2 a3 1 = a1 := rfl
@[simp] lemma vec4_2 (a0 a1 a2 a3 : ℝ) : vec4 a0 a1 a2 a3 2 = a2 := rfl
@[simp] lemma vec4_3 (a0 a1 a2 a3 : ℝ) : vec4 a0 a1 a2 a3 3 = a3 := rfl

noncomputable def linΓ4 (g : Γ4) : Euc 4 →L[ℝ] Euc 4 :=
  (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 4 =>
      match i with
      | 0 => EuclideanSpace.proj (0 : Fin 4)
      | 1 => EuclideanSpace.proj (1 : Fin 4)
      | 2 => EuclideanSpace.proj (2 : Fin 4)
      | 3 => EuclideanSpace.proj (3 : Fin 4) + (g.m0 : ℝ) • EuclideanSpace.proj (1 : Fin 4))

@[simp] lemma linΓ4_apply_0 (g : Γ4) (p : Euc 4) : linΓ4 g p 0 = p 0 := rfl
@[simp] lemma linΓ4_apply_1 (g : Γ4) (p : Euc 4) : linΓ4 g p 1 = p 1 := rfl
@[simp] lemma linΓ4_apply_2 (g : Γ4) (p : Euc 4) : linΓ4 g p 2 = p 2 := rfl
@[simp] lemma linΓ4_apply_3 (g : Γ4) (p : Euc 4) :
    linΓ4 g p 3 = p 3 + (g.m0 : ℝ) * p 1 := by
  simp [linΓ4]

noncomputable def constΓ4 (g : Γ4) : Euc 4 :=
  vec4 g.m0 g.m1 g.m2 g.m3

noncomputable instance : MulAction Γ4 (Euc 4) where
  smul g p := linΓ4 g p + constΓ4 g
  one_smul p := by
    ext i; fin_cases i
    · change p 0 + ((0 : ℤ) : ℝ) = p 0; simp
    · change p 1 + ((0 : ℤ) : ℝ) = p 1; simp
    · change p 2 + ((0 : ℤ) : ℝ) = p 2; simp
    · change (p 3 + ((0 : ℤ) : ℝ) * p 1) + ((0 : ℤ) : ℝ) = p 3; simp
  mul_smul a b p := by
    ext i; fin_cases i
    · change p 0 + ((a.m0 + b.m0 : ℤ) : ℝ) = (p 0 + (b.m0 : ℝ)) + (a.m0 : ℝ)
      push_cast; ring
    · change p 1 + ((a.m1 + b.m1 : ℤ) : ℝ) = (p 1 + (b.m1 : ℝ)) + (a.m1 : ℝ)
      push_cast; ring
    · change p 2 + ((a.m2 + b.m2 : ℤ) : ℝ) = (p 2 + (b.m2 : ℝ)) + (a.m2 : ℝ)
      push_cast; ring
    · change (p 3 + ((a.m0 + b.m0 : ℤ) : ℝ) * p 1) + ((a.m3 + b.m3 + a.m0 * b.m1 : ℤ) : ℝ) =
        ((p 3 + (b.m0 : ℝ) * p 1 + (b.m3 : ℝ)) + (a.m0 : ℝ) * (p 1 + (b.m1 : ℝ))) + (a.m3 : ℝ)
      push_cast; ring

lemma fderiv_smul_Γ4 (g : Γ4) (y : Euc 4) :
    fderiv ℝ (fun p : Euc 4 => g • p) y = linΓ4 g :=
  ((linΓ4 g).hasFDerivAt.add_const (constΓ4 g)).fderiv

lemma int_eq_zero_of_abs_lt_half {m : ℤ} (h : |(m : ℝ)| < (1 / 2 : ℝ)) : m = 0 := by
  have h1 : |(m : ℝ)| < (1 : ℝ) := by linarith
  have h2 : |m| < 1 := by exact_mod_cast h1
  rw [abs_lt] at h2
  omega

lemma hΓ4 : SmoothLatticeAction Γ4 4 where
  smooth_smul g := (linΓ4 g).contDiff.add contDiff_const
  sep p₀ g p₁ hp₁ hgp₁ := by
    have hd : ∀ i : Fin 4, |(g • p₁) i - p₁ i| < (1 / 2 : ℝ) := fun i => by
      have h1 := hp₁ i
      have h2 := hgp₁ i
      have htri : |(g • p₁) i - p₁ i| ≤ |(g • p₁) i - p₀ i| + |p₁ i - p₀ i| := by
        simpa [sub_sub_sub_cancel_right, abs_sub_comm (p₁ i) (p₀ i)] using
          abs_sub_le ((g • p₁) i) (p₀ i) (p₁ i)
      linarith
    have hm0 : g.m0 = 0 := int_eq_zero_of_abs_lt_half (by
      have := hd 0; simpa [HSMul.hSMul, SMul.smul, constΓ4] using this)
    have hm1 : g.m1 = 0 := int_eq_zero_of_abs_lt_half (by
      have := hd 1; simpa [HSMul.hSMul, SMul.smul, constΓ4] using this)
    have hm2 : g.m2 = 0 := int_eq_zero_of_abs_lt_half (by
      have := hd 2; simpa [HSMul.hSMul, SMul.smul, constΓ4] using this)
    have hm3 : g.m3 = 0 := int_eq_zero_of_abs_lt_half (by
      have := hd 3; simpa [HSMul.hSMul, SMul.smul, constΓ4, hm0] using this)
    cases g
    change Γ4.mk _ _ _ _ = Γ4.mk 0 0 0 0
    rw [Γ4.mk.injEq]
    exact ⟨hm0, hm1, hm2, hm3⟩
  prop_disc := by
    refine ⟨fun {K L} hK hL => ?_⟩
    obtain ⟨R, hR⟩ := (hK.union hL).isBounded.subset_closedBall (0 : Euc 4)
    let M : ℤ := ⌈max R 0⌉ + 1
    let M3 : ℤ := 2 * M + 2 * M * M + 1
    have hM_ge : ∀ p ∈ K ∪ L, ∀ i : Fin 4, |p i| ≤ (M : ℝ) := by
      intro p hp i
      have hnorm : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hp
      have hcoord : |p i| ≤ ‖p‖ := PiLp.norm_apply_le p i
      have hRle : R ≤ (M : ℝ) := by
        have h1 : R ≤ max R 0 := le_max_left R 0
        have h2 : max R 0 ≤ (⌈max R 0⌉ : ℝ) := Int.le_ceil _
        have h3 : (M : ℝ) = (⌈max R 0⌉ : ℝ) + 1 := by simp [M]
        linarith
      linarith
    have hsub : {g : Γ4 | ((g • ·) '' K ∩ L).Nonempty} ⊆
        ((Finset.Icc (-2 * M) (2 * M) ×ˢ Finset.Icc (-2 * M) (2 * M) ×ˢ
          Finset.Icc (-2 * M) (2 * M) ×ˢ Finset.Icc (-M3) M3).image
          (fun t : ℤ × ℤ × ℤ × ℤ => (⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩ : Γ4)) : Set Γ4) := by
      intro g ⟨q, ⟨p, hpK, hpq⟩, hqL⟩
      dsimp only at hpq
      subst hpq
      have hp := hM_ge p (Or.inl hpK)
      have hq := hM_ge (g • p) (Or.inr hqL)
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := by
        have : (0 : ℝ) ≤ (⌈max R 0⌉ : ℝ) := by exact_mod_cast Int.ceil_nonneg (le_max_right R 0)
        have h3 : (M : ℝ) = (⌈max R 0⌉ : ℝ) + 1 := by simp [M]
        linarith
      have hb0 : |(g.m0 : ℝ)| ≤ 2 * (M : ℝ) := by
        have h1 := hp 0; have h2 := hq 0
        have h3 : (g • p) 0 = p 0 + (g.m0 : ℝ) := rfl
        rw [h3] at h2; rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
      have hb1 : |(g.m1 : ℝ)| ≤ 2 * (M : ℝ) := by
        have h1 := hp 1; have h2 := hq 1
        have h3 : (g • p) 1 = p 1 + (g.m1 : ℝ) := rfl
        rw [h3] at h2; rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
      have hb2 : |(g.m2 : ℝ)| ≤ 2 * (M : ℝ) := by
        have h1 := hp 2; have h2 := hq 2
        have h3 : (g • p) 2 = p 2 + (g.m2 : ℝ) := rfl
        rw [h3] at h2; rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
      have hb3 : |(g.m3 : ℝ)| ≤ (M3 : ℝ) := by
        have h1 := hp 3; have h2 := hq 3; have hp1 := hp 1
        have h3 : (g • p) 3 = p 3 + (g.m0 : ℝ) * p 1 + (g.m3 : ℝ) := by
          change (p 3 + (g.m0 : ℝ) * p 1) + (g.m3 : ℝ) = _; rfl
        rw [h3] at h2
        have hmul : |(g.m0 : ℝ) * p 1| ≤ 2 * (M : ℝ) * (M : ℝ) := by
          rw [abs_mul]
          nlinarith [abs_nonneg (g.m0 : ℝ), abs_nonneg (p 1)]
        have hM3 : (M3 : ℝ) = 2 * (M : ℝ) + 2 * (M : ℝ) * (M : ℝ) + 1 := by
          simp [M3]
        rw [abs_le] at h1 h2 hmul ⊢
        constructor <;> linarith
      have mem2 : ∀ m : ℤ, |(m : ℝ)| ≤ 2 * (M : ℝ) → m ∈ Finset.Icc (-2 * M) (2 * M) := by
        intro m hm
        rw [Finset.mem_Icc]
        have := abs_le.mp hm
        exact ⟨by exact_mod_cast (by push_cast; linarith : ((-2 * M : ℤ) : ℝ) ≤ (m : ℝ)),
          by exact_mod_cast (by push_cast; linarith : (m : ℝ) ≤ ((2 * M : ℤ) : ℝ))⟩
      have hi3 : g.m3 ∈ Finset.Icc (-M3) M3 := by
        rw [Finset.mem_Icc]
        have := abs_le.mp hb3
        exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨(g.m0, g.m1, g.m2, g.m3), Finset.mem_product.mpr ⟨mem2 _ hb0, Finset.mem_product.mpr
          ⟨mem2 _ hb1, Finset.mem_product.mpr ⟨mem2 _ hb2, hi3⟩⟩⟩, by cases g; rfl⟩)
    exact (Finset.finite_toSet _).subset hsub
  compact_fund := by
    let K : Set (Euc 4) := (WithLp.equiv 2 (Fin 4 → ℝ)).symm ''
      Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (0 : ℝ) 1)
    refine ⟨K, ?_, ?_⟩
    · exact (isCompact_univ_pi fun _ => isCompact_Icc).image
        (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv.continuous
    · intro p
      let m0 : ℤ := -⌊p 0⌋
      let m1 : ℤ := -⌊p 1⌋
      let m2 : ℤ := -⌊p 2⌋
      let m3 : ℤ := -⌊p 3 + (m0 : ℝ) * p 1⌋
      refine ⟨⟨m0, m1, m2, m3⟩,
        ⟨(WithLp.equiv 2 (Fin 4 → ℝ)) ((⟨m0, m1, m2, m3⟩ : Γ4) • p), ?_, rfl⟩⟩
      intro i _
      fin_cases i
      · change 0 ≤ p 0 + (m0 : ℝ) ∧ p 0 + (m0 : ℝ) ≤ 1
        simp only [m0, Int.cast_neg, ← sub_eq_add_neg]
        exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      · change 0 ≤ p 1 + (m1 : ℝ) ∧ p 1 + (m1 : ℝ) ≤ 1
        simp only [m1, Int.cast_neg, ← sub_eq_add_neg]
        exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      · change 0 ≤ p 2 + (m2 : ℝ) ∧ p 2 + (m2 : ℝ) ≤ 1
        simp only [m2, Int.cast_neg, ← sub_eq_add_neg]
        exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      · change 0 ≤ (p 3 + (m0 : ℝ) * p 1) + (m3 : ℝ) ∧ (p 3 + (m0 : ℝ) * p 1) + (m3 : ℝ) ≤ 1
        simp only [m3, Int.cast_neg, ← sub_eq_add_neg]
        exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

abbrev Nil4 := LatticeQuot Γ4 4

noncomputable instance instChartedSpaceNil4 : ChartedSpace (Euc 4) Nil4 := chartedSpaceOf hΓ4
instance instIsManifoldNil4 : IsManifold (𝓡 4) (⊤ : ℕ∞) Nil4 := isManifoldOf hΓ4
instance instCompactSpaceNil4 : CompactSpace Nil4 := compactSpace_of_lattice hΓ4
instance instConnectedSpaceNil4 : ConnectedSpace Nil4 := connectedSpace_of_lattice
instance instT2SpaceNil4 : T2Space Nil4 := t2Space_of_lattice hΓ4

noncomputable abbrev q4 : Euc 4 → Nil4 := lqMk (G := Γ4) (d := 4)

structure Γ5 where
  m0 : ℤ
  m1 : ℤ
  m2 : ℤ
  m3 : ℤ
  m4 : ℤ
  deriving DecidableEq

def Γ5.one : Γ5 := ⟨0, 0, 0, 0, 0⟩

def Γ5.mul (a b : Γ5) : Γ5 :=
  ⟨a.m0 + b.m0, a.m1 + b.m1, a.m2 + b.m2,
    a.m3 + b.m3 + a.m0 * b.m1, a.m4 + b.m4 + a.m1 * b.m2⟩

def Γ5.inv (a : Γ5) : Γ5 :=
  ⟨-a.m0, -a.m1, -a.m2, -a.m3 + a.m0 * a.m1, -a.m4 + a.m1 * a.m2⟩

lemma Γ5.mul_assoc_aux (a b c : Γ5) : Γ5.mul (Γ5.mul a b) c = Γ5.mul a (Γ5.mul b c) := by
  cases a; cases b; cases c
  simp only [Γ5.mul, Γ5.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

lemma Γ5.one_mul_aux (a : Γ5) : Γ5.mul Γ5.one a = a := by
  cases a; simp only [Γ5.mul, Γ5.one, Γ5.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

lemma Γ5.mul_one_aux (a : Γ5) : Γ5.mul a Γ5.one = a := by
  cases a; simp only [Γ5.mul, Γ5.one, Γ5.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

lemma Γ5.inv_mul_aux (a : Γ5) : Γ5.mul (Γ5.inv a) a = Γ5.one := by
  cases a; simp only [Γ5.mul, Γ5.inv, Γ5.one, Γ5.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

instance : Group Γ5 where
  one := Γ5.one
  mul := Γ5.mul
  inv := Γ5.inv
  mul_assoc := Γ5.mul_assoc_aux
  one_mul := Γ5.one_mul_aux
  mul_one := Γ5.mul_one_aux
  inv_mul_cancel := Γ5.inv_mul_aux

noncomputable def vec5 (a0 a1 a2 a3 a4 : ℝ) : Euc 5 :=
  (WithLp.equiv 2 (Fin 5 → ℝ)).symm ![a0, a1, a2, a3, a4]

@[simp] lemma vec5_0 (a0 a1 a2 a3 a4 : ℝ) : vec5 a0 a1 a2 a3 a4 0 = a0 := rfl
@[simp] lemma vec5_1 (a0 a1 a2 a3 a4 : ℝ) : vec5 a0 a1 a2 a3 a4 1 = a1 := rfl
@[simp] lemma vec5_2 (a0 a1 a2 a3 a4 : ℝ) : vec5 a0 a1 a2 a3 a4 2 = a2 := rfl
@[simp] lemma vec5_3 (a0 a1 a2 a3 a4 : ℝ) : vec5 a0 a1 a2 a3 a4 3 = a3 := rfl
@[simp] lemma vec5_4 (a0 a1 a2 a3 a4 : ℝ) : vec5 a0 a1 a2 a3 a4 4 = a4 := rfl

noncomputable def linΓ5 (g : Γ5) : Euc 5 →L[ℝ] Euc 5 :=
  (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 5 =>
      match i with
      | 0 => EuclideanSpace.proj (0 : Fin 5)
      | 1 => EuclideanSpace.proj (1 : Fin 5)
      | 2 => EuclideanSpace.proj (2 : Fin 5)
      | 3 => EuclideanSpace.proj (3 : Fin 5) + (g.m0 : ℝ) • EuclideanSpace.proj (1 : Fin 5)
      | 4 => EuclideanSpace.proj (4 : Fin 5) + (g.m1 : ℝ) • EuclideanSpace.proj (2 : Fin 5))

@[simp] lemma linΓ5_apply_0 (g : Γ5) (p : Euc 5) : linΓ5 g p 0 = p 0 := rfl
@[simp] lemma linΓ5_apply_1 (g : Γ5) (p : Euc 5) : linΓ5 g p 1 = p 1 := rfl
@[simp] lemma linΓ5_apply_2 (g : Γ5) (p : Euc 5) : linΓ5 g p 2 = p 2 := rfl
@[simp] lemma linΓ5_apply_3 (g : Γ5) (p : Euc 5) :
    linΓ5 g p 3 = p 3 + (g.m0 : ℝ) * p 1 := by
  simp [linΓ5]
@[simp] lemma linΓ5_apply_4 (g : Γ5) (p : Euc 5) :
    linΓ5 g p 4 = p 4 + (g.m1 : ℝ) * p 2 := by
  simp [linΓ5]

noncomputable def constΓ5 (g : Γ5) : Euc 5 :=
  vec5 g.m0 g.m1 g.m2 g.m3 g.m4

noncomputable instance : MulAction Γ5 (Euc 5) where
  smul g p := linΓ5 g p + constΓ5 g
  one_smul p := by
    ext i; fin_cases i
    · change p 0 + ((0 : ℤ) : ℝ) = p 0; simp
    · change p 1 + ((0 : ℤ) : ℝ) = p 1; simp
    · change p 2 + ((0 : ℤ) : ℝ) = p 2; simp
    · change (p 3 + ((0 : ℤ) : ℝ) * p 1) + ((0 : ℤ) : ℝ) = p 3; simp
    · change (p 4 + ((0 : ℤ) : ℝ) * p 2) + ((0 : ℤ) : ℝ) = p 4; simp
  mul_smul a b p := by
    ext i; fin_cases i
    · change p 0 + ((a.m0 + b.m0 : ℤ) : ℝ) = (p 0 + (b.m0 : ℝ)) + (a.m0 : ℝ)
      push_cast; ring
    · change p 1 + ((a.m1 + b.m1 : ℤ) : ℝ) = (p 1 + (b.m1 : ℝ)) + (a.m1 : ℝ)
      push_cast; ring
    · change p 2 + ((a.m2 + b.m2 : ℤ) : ℝ) = (p 2 + (b.m2 : ℝ)) + (a.m2 : ℝ)
      push_cast; ring
    · change (p 3 + ((a.m0 + b.m0 : ℤ) : ℝ) * p 1) + ((a.m3 + b.m3 + a.m0 * b.m1 : ℤ) : ℝ) =
        ((p 3 + (b.m0 : ℝ) * p 1 + (b.m3 : ℝ)) + (a.m0 : ℝ) * (p 1 + (b.m1 : ℝ))) + (a.m3 : ℝ)
      push_cast; ring
    · change (p 4 + ((a.m1 + b.m1 : ℤ) : ℝ) * p 2) + ((a.m4 + b.m4 + a.m1 * b.m2 : ℤ) : ℝ) =
        ((p 4 + (b.m1 : ℝ) * p 2 + (b.m4 : ℝ)) + (a.m1 : ℝ) * (p 2 + (b.m2 : ℝ))) + (a.m4 : ℝ)
      push_cast; ring

lemma fderiv_smul_Γ5 (g : Γ5) (y : Euc 5) :
    fderiv ℝ (fun p : Euc 5 => g • p) y = linΓ5 g :=
  ((linΓ5 g).hasFDerivAt.add_const (constΓ5 g)).fderiv

lemma hΓ5 : SmoothLatticeAction Γ5 5 where
  smooth_smul g := (linΓ5 g).contDiff.add contDiff_const
  sep p₀ g p₁ hp₁ hgp₁ := by
    have hd : ∀ i : Fin 5, |(g • p₁) i - p₁ i| < (1 / 2 : ℝ) := fun i => by
      have h1 := hp₁ i; have h2 := hgp₁ i
      have htri : |(g • p₁) i - p₁ i| ≤ |(g • p₁) i - p₀ i| + |p₁ i - p₀ i| := by
        simpa [sub_sub_sub_cancel_right, abs_sub_comm (p₁ i) (p₀ i)] using
          abs_sub_le ((g • p₁) i) (p₀ i) (p₁ i)
      linarith
    have hm0 : g.m0 = 0 := int_eq_zero_of_abs_lt_half (by
      have := hd 0; simpa [HSMul.hSMul, SMul.smul, constΓ5] using this)
    have hm1 : g.m1 = 0 := int_eq_zero_of_abs_lt_half (by
      have := hd 1; simpa [HSMul.hSMul, SMul.smul, constΓ5] using this)
    have hm2 : g.m2 = 0 := int_eq_zero_of_abs_lt_half (by
      have := hd 2; simpa [HSMul.hSMul, SMul.smul, constΓ5] using this)
    have hm3 : g.m3 = 0 := int_eq_zero_of_abs_lt_half (by
      have := hd 3; simpa [HSMul.hSMul, SMul.smul, constΓ5, hm0] using this)
    have hm4 : g.m4 = 0 := int_eq_zero_of_abs_lt_half (by
      have := hd 4; simpa [HSMul.hSMul, SMul.smul, constΓ5, hm1] using this)
    cases g
    change Γ5.mk _ _ _ _ _ = Γ5.mk 0 0 0 0 0
    rw [Γ5.mk.injEq]
    exact ⟨hm0, hm1, hm2, hm3, hm4⟩
  prop_disc := by
    refine ⟨fun {K L} hK hL => ?_⟩
    obtain ⟨R, hR⟩ := (hK.union hL).isBounded.subset_closedBall (0 : Euc 5)
    let M : ℤ := ⌈max R 0⌉ + 1
    let M3 : ℤ := 2 * M + 2 * M * M + 1
    have hM_ge : ∀ p ∈ K ∪ L, ∀ i : Fin 5, |p i| ≤ (M : ℝ) := by
      intro p hp i
      have hnorm : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hp
      have hcoord : |p i| ≤ ‖p‖ := PiLp.norm_apply_le p i
      have hRle : R ≤ (M : ℝ) := by
        have h1 : R ≤ max R 0 := le_max_left R 0
        have h2 : max R 0 ≤ (⌈max R 0⌉ : ℝ) := Int.le_ceil _
        have h3 : (M : ℝ) = (⌈max R 0⌉ : ℝ) + 1 := by simp [M]
        linarith
      linarith
    have hsub : {g : Γ5 | ((g • ·) '' K ∩ L).Nonempty} ⊆
        ((Finset.Icc (-2 * M) (2 * M) ×ˢ Finset.Icc (-2 * M) (2 * M) ×ˢ
          Finset.Icc (-2 * M) (2 * M) ×ˢ Finset.Icc (-M3) M3 ×ˢ Finset.Icc (-M3) M3).image
          (fun t : ℤ × ℤ × ℤ × ℤ × ℤ =>
            (⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩ : Γ5)) : Set Γ5) := by
      intro g ⟨q, ⟨p, hpK, hpq⟩, hqL⟩
      dsimp only at hpq
      subst hpq
      have hp := hM_ge p (Or.inl hpK)
      have hq := hM_ge (g • p) (Or.inr hqL)
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := by
        have : (0 : ℝ) ≤ (⌈max R 0⌉ : ℝ) := by exact_mod_cast Int.ceil_nonneg (le_max_right R 0)
        have h3 : (M : ℝ) = (⌈max R 0⌉ : ℝ) + 1 := by simp [M]
        linarith
      have hb0 : |(g.m0 : ℝ)| ≤ 2 * (M : ℝ) := by
        have h1 := hp 0; have h2 := hq 0
        have h3 : (g • p) 0 = p 0 + (g.m0 : ℝ) := rfl
        rw [h3] at h2; rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
      have hb1 : |(g.m1 : ℝ)| ≤ 2 * (M : ℝ) := by
        have h1 := hp 1; have h2 := hq 1
        have h3 : (g • p) 1 = p 1 + (g.m1 : ℝ) := rfl
        rw [h3] at h2; rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
      have hb2 : |(g.m2 : ℝ)| ≤ 2 * (M : ℝ) := by
        have h1 := hp 2; have h2 := hq 2
        have h3 : (g • p) 2 = p 2 + (g.m2 : ℝ) := rfl
        rw [h3] at h2; rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
      have hb3 : |(g.m3 : ℝ)| ≤ (M3 : ℝ) := by
        have h1 := hp 3; have h2 := hq 3; have hp1 := hp 1
        have h3 : (g • p) 3 = p 3 + (g.m0 : ℝ) * p 1 + (g.m3 : ℝ) := by
          change (p 3 + (g.m0 : ℝ) * p 1) + (g.m3 : ℝ) = _; rfl
        rw [h3] at h2
        have hmul : |(g.m0 : ℝ) * p 1| ≤ 2 * (M : ℝ) * (M : ℝ) := by
          rw [abs_mul]; nlinarith [abs_nonneg (g.m0 : ℝ), abs_nonneg (p 1)]
        have hM3 : (M3 : ℝ) = 2 * (M : ℝ) + 2 * (M : ℝ) * (M : ℝ) + 1 := by
          simp [M3]
        rw [abs_le] at h1 h2 hmul ⊢; constructor <;> linarith
      have hb4 : |(g.m4 : ℝ)| ≤ (M3 : ℝ) := by
        have h1 := hp 4; have h2 := hq 4; have hp2 := hp 2
        have h3 : (g • p) 4 = p 4 + (g.m1 : ℝ) * p 2 + (g.m4 : ℝ) := by
          change (p 4 + (g.m1 : ℝ) * p 2) + (g.m4 : ℝ) = _; rfl
        rw [h3] at h2
        have hmul : |(g.m1 : ℝ) * p 2| ≤ 2 * (M : ℝ) * (M : ℝ) := by
          rw [abs_mul]; nlinarith [abs_nonneg (g.m1 : ℝ), abs_nonneg (p 2)]
        have hM3 : (M3 : ℝ) = 2 * (M : ℝ) + 2 * (M : ℝ) * (M : ℝ) + 1 := by
          simp [M3]
        rw [abs_le] at h1 h2 hmul ⊢; constructor <;> linarith
      have mem2 : ∀ m : ℤ, |(m : ℝ)| ≤ 2 * (M : ℝ) → m ∈ Finset.Icc (-2 * M) (2 * M) := by
        intro m hm
        rw [Finset.mem_Icc]
        have := abs_le.mp hm
        exact ⟨by exact_mod_cast (by push_cast; linarith : ((-2 * M : ℤ) : ℝ) ≤ (m : ℝ)),
          by exact_mod_cast (by push_cast; linarith : (m : ℝ) ≤ ((2 * M : ℤ) : ℝ))⟩
      have mem3 : ∀ m : ℤ, |(m : ℝ)| ≤ (M3 : ℝ) → m ∈ Finset.Icc (-M3) M3 := by
        intro m hm
        rw [Finset.mem_Icc]
        have := abs_le.mp hm
        exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨(g.m0, g.m1, g.m2, g.m3, g.m4), Finset.mem_product.mpr ⟨mem2 _ hb0,
          Finset.mem_product.mpr ⟨mem2 _ hb1, Finset.mem_product.mpr ⟨mem2 _ hb2,
            Finset.mem_product.mpr ⟨mem3 _ hb3, mem3 _ hb4⟩⟩⟩⟩, by cases g; rfl⟩)
    exact (Finset.finite_toSet _).subset hsub
  compact_fund := by
    let K : Set (Euc 5) := (WithLp.equiv 2 (Fin 5 → ℝ)).symm ''
      Set.pi Set.univ (fun _ : Fin 5 => Set.Icc (0 : ℝ) 1)
    refine ⟨K, ?_, ?_⟩
    · exact (isCompact_univ_pi fun _ => isCompact_Icc).image
        (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv.continuous
    · intro p
      let m0 : ℤ := -⌊p 0⌋
      let m1 : ℤ := -⌊p 1⌋
      let m2 : ℤ := -⌊p 2⌋
      let m3 : ℤ := -⌊p 3 + (m0 : ℝ) * p 1⌋
      let m4 : ℤ := -⌊p 4 + (m1 : ℝ) * p 2⌋
      refine ⟨⟨m0, m1, m2, m3, m4⟩,
        ⟨(WithLp.equiv 2 (Fin 5 → ℝ)) ((⟨m0, m1, m2, m3, m4⟩ : Γ5) • p), ?_, rfl⟩⟩
      intro i _
      fin_cases i
      · change 0 ≤ p 0 + (m0 : ℝ) ∧ p 0 + (m0 : ℝ) ≤ 1
        simp only [m0, Int.cast_neg, ← sub_eq_add_neg]
        exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      · change 0 ≤ p 1 + (m1 : ℝ) ∧ p 1 + (m1 : ℝ) ≤ 1
        simp only [m1, Int.cast_neg, ← sub_eq_add_neg]
        exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      · change 0 ≤ p 2 + (m2 : ℝ) ∧ p 2 + (m2 : ℝ) ≤ 1
        simp only [m2, Int.cast_neg, ← sub_eq_add_neg]
        exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      · change 0 ≤ (p 3 + (m0 : ℝ) * p 1) + (m3 : ℝ) ∧ (p 3 + (m0 : ℝ) * p 1) + (m3 : ℝ) ≤ 1
        simp only [m3, Int.cast_neg, ← sub_eq_add_neg]
        exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      · change 0 ≤ (p 4 + (m1 : ℝ) * p 2) + (m4 : ℝ) ∧ (p 4 + (m1 : ℝ) * p 2) + (m4 : ℝ) ≤ 1
        simp only [m4, Int.cast_neg, ← sub_eq_add_neg]
        exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

abbrev Nil5 := LatticeQuot Γ5 5

noncomputable instance instChartedSpaceNil5 : ChartedSpace (Euc 5) Nil5 := chartedSpaceOf hΓ5
instance instIsManifoldNil5 : IsManifold (𝓡 5) (⊤ : ℕ∞) Nil5 := isManifoldOf hΓ5
instance instCompactSpaceNil5 : CompactSpace Nil5 := compactSpace_of_lattice hΓ5
instance instConnectedSpaceNil5 : ConnectedSpace Nil5 := connectedSpace_of_lattice
instance instT2SpaceNil5 : T2Space Nil5 := t2Space_of_lattice hΓ5

noncomputable abbrev q5 : Euc 5 → Nil5 := lqMk (G := Γ5) (d := 5)

noncomputable def proj54 : Euc 5 →L[ℝ] Euc 4 :=
  (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 4 => EuclideanSpace.proj i.castSucc)

@[simp] lemma proj54_apply (p : Euc 5) (i : Fin 4) : proj54 p i = p i.castSucc := rfl

noncomputable def embed45 : Euc 4 →L[ℝ] Euc 5 :=
  (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 5 =>
      match i with
      | 0 => EuclideanSpace.proj (0 : Fin 4)
      | 1 => EuclideanSpace.proj (1 : Fin 4)
      | 2 => EuclideanSpace.proj (2 : Fin 4)
      | 3 => EuclideanSpace.proj (3 : Fin 4)
      | 4 => 0)

@[simp] lemma proj54_embed45 (p : Euc 4) : proj54 (embed45 p) = p := by
  ext i; fin_cases i <;> rfl

@[simp] lemma embed45_apply_4 (p : Euc 4) : embed45 p 4 = 0 := rfl

def Γ5to4 (g : Γ5) : Γ4 := ⟨g.m0, g.m1, g.m2, g.m3⟩

lemma proj54_smul (g : Γ5) (p : Euc 5) : proj54 (g • p) = Γ5to4 g • proj54 p := by
  ext i; fin_cases i
  · rfl
  · rfl
  · rfl
  · simp [proj54, Γ5to4, HSMul.hSMul, SMul.smul, constΓ4, constΓ5]

noncomputable def π54 : Nil5 → Nil4 :=
  Quotient.lift (fun p : Euc 5 => q4 (proj54 p)) fun p₁ p₂ h => by
    obtain ⟨g, rfl⟩ := h
    dsimp only
    rw [proj54_smul]
    exact lqMk_smul (G := Γ4) _ _

@[simp] lemma π54_q5 (p : Euc 5) : π54 (q5 p) = q4 (proj54 p) := rfl

lemma contMDiff_π54 : ContMDiff (𝓡 5) (𝓡 4) (⊤ : ℕ∞) π54 := by
  intro x
  let p₀ := Quotient.out x
  have hx : x ∈ (chartOf hΓ5 p₀).source := mem_chart_source (Euc 5) x
  have hcomp : ContMDiffAt (𝓡 5) (𝓡 4) (⊤ : ℕ∞) (q4 ∘ proj54 ∘ chartOf hΓ5 p₀) x := by
    have h1 : ContMDiffAt (𝓡 5) (𝓡 5) (⊤ : ℕ∞) (chartOf hΓ5 p₀) x :=
      contMDiffAt_of_mem_maximalAtlas (I := 𝓡 5)
        (StructureGroupoid.subset_maximalAtlas _ ⟨p₀, rfl⟩) hx
    have h2 : ContMDiffAt (𝓡 5) (𝓡 4) (⊤ : ℕ∞) (q4 ∘ proj54) (chartOf hΓ5 p₀ x) :=
      (contMDiff_lqMk hΓ4 _).comp _ ((proj54.contDiff (n := (⊤ : ℕ∞))).contMDiff.contMDiffAt)
    exact h2.comp x h1
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(chartOf hΓ5 p₀).open_source.mem_nhds hx] with y hy
  have hly : q5 (chartOf hΓ5 p₀ y) = y := (chartOf hΓ5 p₀).left_inv hy
  change π54 y = q4 (proj54 (chartOf hΓ5 p₀ y))
  conv_lhs => rw [← hly, π54_q5]

lemma pullbackForm_q5_π54 {k : ℕ} (α : RawForm 4 Nil4 k) :
    pullbackForm (dM := 5) (dN := 5) q5 (pullbackForm (dM := 5) (dN := 4) π54 α) =
      fun y =>
        (pullbackForm (dM := 4) (dN := 4) q4 α (proj54 y)).compContinuousLinearMap proj54 := by
  funext y
  have h1 : MDifferentiableAt (𝓡 5) (𝓡 4) π54 (q5 y) :=
    (contMDiff_π54 (q5 y)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 5) (𝓡 5) q5 y :=
    (contMDiff_lqMk hΓ5 y).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt (𝓡 4) (𝓡 4) q4 (proj54 y) :=
    (contMDiff_lqMk hΓ4 (proj54 y)).mdifferentiableAt (by simp)
  have h4 : MDifferentiableAt (𝓡 5) (𝓡 4) proj54 y :=
    ((proj54.contDiff (n := (⊤ : ℕ∞))).contMDiff.mdifferentiable (by simp)) y
  have hchain : ∀ w : Euc 5,
      (mfderiv (𝓡 5) (𝓡 4) π54 (q5 y)) ((mfderiv (𝓡 5) (𝓡 5) q5 y) w) =
        (mfderiv (𝓡 4) (𝓡 4) q4 (proj54 y)) (proj54 w) := by
    intro w
    have ha := mfderiv_comp y h1 h2
    have hb := mfderiv_comp y h3 h4
    have heq : (π54 ∘ q5) = (q4 ∘ proj54) := funext π54_q5
    rw [heq] at ha
    have hcomp := congrArg (fun M => M w) (ha.symm.trans hb)
    change ((mfderiv (𝓡 5) (𝓡 4) π54 (q5 y)) ((mfderiv (𝓡 5) (𝓡 5) q5 y) w) : Euc 4) =
      ((mfderiv (𝓡 4) (𝓡 4) q4 (proj54 y)) ((mfderiv (𝓡 5) (𝓡 4) proj54 y) w) : Euc 4) at hcomp
    rw [mfderiv_eq_fderiv, proj54.fderiv] at hcomp
    exact hcomp
  ext v
  change (α (π54 (q5 y))) (fun i =>
      (mfderiv (𝓡 5) (𝓡 4) π54 (q5 y)) ((mfderiv (𝓡 5) (𝓡 5) q5 y) (v i))) =
    (α (q4 (proj54 y))) (fun i => (mfderiv (𝓡 4) (𝓡 4) q4 (proj54 y)) (proj54 (v i)))
  rw [π54_q5]
  congr 1
  funext i
  exact hchain (v i)

noncomputable def e4_5 : Euc 5 := EuclideanSpace.single (4 : Fin 5) 1

lemma smul_add_e4_5 (g : Γ5) (p : Euc 5) (t : ℝ) :
    g • (p + t • e4_5) = g • p + t • e4_5 := by
  ext i; fin_cases i
  · change (p 0 + t * 0) + (g.m0 : ℝ) = (p 0 + (g.m0 : ℝ)) + t * 0; ring
  · change (p 1 + t * 0) + (g.m1 : ℝ) = (p 1 + (g.m1 : ℝ)) + t * 0; ring
  · change (p 2 + t * 0) + (g.m2 : ℝ) = (p 2 + (g.m2 : ℝ)) + t * 0; ring
  · change ((p 3 + t * 0) + (g.m0 : ℝ) * (p 1 + t * 0)) + (g.m3 : ℝ) =
      ((p 3 + (g.m0 : ℝ) * p 1) + (g.m3 : ℝ)) + t * 0; ring
  · change ((p 4 + t * 1) + (g.m1 : ℝ) * (p 2 + t * 0)) + (g.m4 : ℝ) =
      ((p 4 + (g.m1 : ℝ) * p 2) + (g.m4 : ℝ)) + t * 1; ring

lemma q5_add_int_e4_5 (p : Euc 5) (n : ℤ) :
    q5 (p + (n : ℝ) • e4_5) = q5 p := by
  have heq : p + (n : ℝ) • e4_5 = (⟨0, 0, 0, 0, n⟩ : Γ5) • p := by
    ext i; fin_cases i
    · change p 0 + (n : ℝ) * 0 = p 0 + ((0 : ℤ) : ℝ); simp
    · change p 1 + (n : ℝ) * 0 = p 1 + ((0 : ℤ) : ℝ); simp
    · change p 2 + (n : ℝ) * 0 = p 2 + ((0 : ℤ) : ℝ); simp
    · change p 3 + (n : ℝ) * 0 = (p 3 + ((0 : ℤ) : ℝ) * p 1) + ((0 : ℤ) : ℝ); simp
    · change p 4 + (n : ℝ) * 1 = (p 4 + ((0 : ℤ) : ℝ) * p 2) + (n : ℝ); simp
  rw [heq]
  exact lqMk_smul (G := Γ5) _ _

lemma circleExp_2pi_eq_iff (t₁ t₂ : ℝ) :
    Circle.exp (2 * Real.pi * t₁) = Circle.exp (2 * Real.pi * t₂) ↔ ∃ n : ℤ, t₁ = t₂ + n := by
  have hcoe : (Circle.exp (2 * Real.pi * t₁) = Circle.exp (2 * Real.pi * t₂)) ↔
      ((Circle.exp (2 * Real.pi * t₁) : ℂ) = (Circle.exp (2 * Real.pi * t₂) : ℂ)) :=
    ⟨congrArg Subtype.val, Subtype.ext⟩
  rw [hcoe, Circle.coe_exp, Circle.coe_exp, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 : ((2 * Real.pi * t₁ : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * t₂ + n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast at hn ⊢; linear_combination hn
    have h2 : ((2 * Real.pi * t₁ : ℝ) : ℂ) = ((2 * Real.pi * t₂ + n * (2 * Real.pi) : ℝ) : ℂ) :=
      mul_right_cancel₀ Complex.I_ne_zero h1
    have h3 : 2 * Real.pi * t₁ = 2 * Real.pi * t₂ + n * (2 * Real.pi) :=
      Complex.ofReal_injective h2
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    nlinarith
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    ring

noncomputable def circleAngle (ζ : Circle) : ℝ :=
  Complex.arg (ζ : ℂ) / (2 * Real.pi)

lemma circleExp_2pi_angle (ζ : Circle) :
    Circle.exp (2 * Real.pi * circleAngle ζ) = ζ := by
  ext
  rw [Circle.coe_exp]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hmul : 2 * Real.pi * circleAngle ζ = Complex.arg (ζ : ℂ) := by
    simp [circleAngle, mul_div_cancel₀ _ hpi]
  rw [hmul]
  have hnorm : ‖(ζ : ℂ)‖ = 1 := Circle.norm_coe ζ
  simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I (ζ : ℂ)

noncomputable def act5 (ζ : Circle) : Nil5 → Nil5 :=
  Quotient.lift (fun p : Euc 5 => q5 (p + circleAngle ζ • e4_5)) fun p₁ p₂ h => by
    obtain ⟨g, rfl⟩ := h
    dsimp only
    rw [← smul_add_e4_5]
    exact lqMk_smul (G := Γ5) _ _

lemma act5_exp_q5 (t : ℝ) (p : Euc 5) :
    act5 (Circle.exp (2 * Real.pi * t)) (q5 p) = q5 (p + t • e4_5) := by
  change q5 (p + circleAngle (Circle.exp (2 * Real.pi * t)) • e4_5) = q5 (p + t • e4_5)
  have h := (circleExp_2pi_eq_iff (circleAngle (Circle.exp (2 * Real.pi * t))) t).mp
    (circleExp_2pi_angle _)
  obtain ⟨n, hn⟩ := h
  rw [hn, add_smul, ← add_assoc, q5_add_int_e4_5]

lemma act5_one (x : Nil5) : act5 1 x = x := by
  induction x using Quotient.inductionOn with | _ p =>
  have h1 : (1 : Circle) = Circle.exp (2 * Real.pi * 0) := by simp
  rw [h1, act5_exp_q5, zero_smul, add_zero]

lemma act5_mul (z₁ z₂ : Circle) (x : Nil5) : act5 (z₁ * z₂) x = act5 z₁ (act5 z₂ x) := by
  induction x using Quotient.inductionOn with | _ p =>
  rw [← circleExp_2pi_angle z₁, ← circleExp_2pi_angle z₂]
  have hmul : Circle.exp (2 * Real.pi * circleAngle z₁) *
      Circle.exp (2 * Real.pi * circleAngle z₂) =
      Circle.exp (2 * Real.pi * (circleAngle z₁ + circleAngle z₂)) := by
    rw [← Circle.exp_add]; congr 1; ring
  rw [hmul, act5_exp_q5, act5_exp_q5, act5_exp_q5, add_smul, add_assoc,
    add_comm (circleAngle z₁ • e4_5) (circleAngle z₂ • e4_5), ← add_assoc]

lemma π54_act5 (z : Circle) (x : Nil5) : π54 (act5 z x) = π54 x := by
  induction x using Quotient.inductionOn with | _ p =>
  rw [← circleExp_2pi_angle z, act5_exp_q5, π54_q5, π54_q5]
  congr 1
  ext i; fin_cases i <;> simp [proj54, e4_5]

noncomputable def argLocal (ζ₀ ζ : Circle) : ℝ :=
  (Complex.log ((ζ₀⁻¹ * ζ : Circle) : ℂ)).im / (2 * Real.pi)

lemma circleExp_2pi_argLocal (ζ₀ ζ : Circle) :
    Circle.exp (2 * Real.pi * argLocal ζ₀ ζ) = ζ₀⁻¹ * ζ := by
  ext
  rw [Circle.coe_exp]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hmul : 2 * Real.pi * argLocal ζ₀ ζ = (Complex.log ((ζ₀⁻¹ * ζ : Circle) : ℂ)).im := by
    simp [argLocal, mul_div_cancel₀ _ hpi]
  rw [hmul]
  have hne : ((ζ₀⁻¹ * ζ : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hre : (Complex.log ((ζ₀⁻¹ * ζ : Circle) : ℂ)).re = 0 := by
    rw [Complex.log_re, Circle.norm_coe, Real.log_one]
  have hlog : Complex.log ((ζ₀⁻¹ * ζ : Circle) : ℂ) =
      ((Complex.log ((ζ₀⁻¹ * ζ : Circle) : ℂ)).im : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [hre]; simp
    · simp
  rw [← hlog, Complex.exp_log hne]

lemma contMDiffAt_argLocal (ζ₀ : Circle) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (argLocal ζ₀) ζ₀ := by
  have _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
  have hmul : ContMDiff (𝓡 1) (𝓡 1) (⊤ : ℕ∞) (fun ζ : Circle => ζ₀⁻¹ * ζ) :=
    (contMDiff_mul (I := 𝓡 1) (n := (⊤ : ℕ∞))).comp (contMDiff_const.prodMk contMDiff_id)
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (fun ζ : Circle => (ζ : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  have h1 : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (fun ζ : Circle => ((ζ₀⁻¹ * ζ : Circle) : ℂ)) ζ₀ :=
    (hcoe.comp hmul).contMDiffAt
  have hlog_c : ContDiffAt ℂ (⊤ : ℕ∞) Complex.log (1 : ℂ) :=
    Complex.contDiffAt_log (by simp [Complex.slitPlane])
  have hlog_r : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) Complex.log
      ((fun ζ : Circle => ((ζ₀⁻¹ * ζ : Circle) : ℂ)) ζ₀) := by
    dsimp only
    rw [inv_mul_cancel, Circle.coe_one]
    exact (hlog_c.restrict_scalars ℝ).contMDiffAt
  have him : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (fun z : ℂ => z.im / (2 * Real.pi)) := by
    have hL : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => ((2 * Real.pi)⁻¹ • Complex.imCLM) z) :=
      (((2 * Real.pi)⁻¹ • Complex.imCLM).contDiff (n := (⊤ : ℕ∞)))
    have heq : (fun z : ℂ => ((2 * Real.pi)⁻¹ • Complex.imCLM) z) =
        fun z : ℂ => z.im / (2 * Real.pi) := by
      funext z; simp [div_eq_inv_mul]
    rw [heq] at hL
    exact hL.contMDiff
  exact him.contMDiffAt.comp ζ₀ (hlog_r.comp ζ₀ h1)

lemma contMDiff_act5 :
    ContMDiff ((𝓡 1).prod (𝓡 5)) (𝓡 5) (⊤ : ℕ∞) (fun p : Circle × Nil5 => act5 p.1 p.2) := by
  intro ⟨ζ₀, x₀⟩
  let p₀ := Quotient.out x₀
  have hx₀ : x₀ ∈ (chartOf hΓ5 p₀).source := mem_chart_source (Euc 5) x₀
  have hopen_z : IsOpen {ζ : Circle | ((ζ₀⁻¹ * ζ : Circle) : ℂ) ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage
      (continuous_subtype_val.comp (continuous_const.mul continuous_id))
  have hmem_z : ζ₀ ∈ {ζ : Circle | ((ζ₀⁻¹ * ζ : Circle) : ℂ) ∈ Complex.slitPlane} := by
    change ((ζ₀⁻¹ * ζ₀ : Circle) : ℂ) ∈ Complex.slitPlane
    rw [inv_mul_cancel, Circle.coe_one]
    simp [Complex.slitPlane]
  have hloc : ContMDiffAt ((𝓡 1).prod (𝓡 5)) (𝓡 5) (⊤ : ℕ∞)
      (fun p : Circle × Nil5 =>
        q5 (chartOf hΓ5 p₀ p.2 + (circleAngle ζ₀ + argLocal ζ₀ p.1) • e4_5)) (ζ₀, x₀) := by
    have h1 : ContMDiffAt ((𝓡 1).prod (𝓡 5)) (𝓡 5) (⊤ : ℕ∞)
        (fun p : Circle × Nil5 => chartOf hΓ5 p₀ p.2) (ζ₀, x₀) :=
      (contMDiffAt_of_mem_maximalAtlas (I := 𝓡 5)
        (StructureGroupoid.subset_maximalAtlas (contDiffGroupoid (⊤ : ℕ∞) (𝓡 5))
          (⟨p₀, rfl⟩ : chartOf hΓ5 p₀ ∈ atlas (Euc 5) Nil5)) hx₀).comp
        (ζ₀, x₀) contMDiffAt_snd
    have h2 : ContMDiffAt ((𝓡 1).prod (𝓡 5)) 𝓘(ℝ, ℝ) (⊤ : ℕ∞)
        (fun p : Circle × Nil5 => circleAngle ζ₀ + argLocal ζ₀ p.1) (ζ₀, x₀) :=
      contMDiffAt_const.add ((contMDiffAt_argLocal ζ₀).comp (ζ₀, x₀) contMDiffAt_fst)
    have h3 : ContMDiffAt ((𝓡 1).prod (𝓡 5)) (𝓡 5) (⊤ : ℕ∞)
        (fun p : Circle × Nil5 =>
          chartOf hΓ5 p₀ p.2 + (circleAngle ζ₀ + argLocal ζ₀ p.1) • e4_5) (ζ₀, x₀) :=
      h1.add (h2.smul contMDiffAt_const)
    exact (contMDiff_lqMk hΓ5 _).comp (ζ₀, x₀) h3
  refine hloc.congr_of_eventuallyEq ?_
  filter_upwards [(hopen_z.prod (chartOf hΓ5 p₀).open_source).mem_nhds ⟨hmem_z, hx₀⟩]
    with ⟨ζ, x⟩ ⟨_, hx⟩
  have hzx : ζ = Circle.exp (2 * Real.pi * (circleAngle ζ₀ + argLocal ζ₀ ζ)) := by
    calc ζ = ζ₀ * (ζ₀⁻¹ * ζ) := by group
      _ = Circle.exp (2 * Real.pi * circleAngle ζ₀) *
            Circle.exp (2 * Real.pi * argLocal ζ₀ ζ) := by
          rw [circleExp_2pi_angle ζ₀, circleExp_2pi_argLocal ζ₀ ζ]
      _ = Circle.exp (2 * Real.pi * (circleAngle ζ₀ + argLocal ζ₀ ζ)) := by
          rw [← Circle.exp_add]; congr 1; ring
  have hlx : q5 (chartOf hΓ5 p₀ x) = x := (chartOf hΓ5 p₀).left_inv hx
  change act5 ζ x = q5 (chartOf hΓ5 p₀ x + (circleAngle ζ₀ + argLocal ζ₀ ζ) • e4_5)
  conv_lhs => rw [← hlx, hzx, act5_exp_q5]

lemma exists_lift5_in_cube (p₀ : Euc 4) {x : Nil5}
    (hx : x ∈ π54 ⁻¹' (chartOf hΓ4 p₀).source) :
    ∃ p : Euc 5, proj54 p ∈ cube 4 p₀ ∧ q5 p = x := by
  let p₁ := Quotient.out x
  have h1 : q4 (proj54 p₁) ∈ (chartOf hΓ4 p₀).source := by
    simpa [p₁, ← π54_q5, Quotient.out_eq x] using hx
  obtain ⟨r, hr, heq⟩ := h1
  obtain ⟨g₄, hg₄⟩ := (lqMk_eq_iff r (proj54 p₁)).mp heq
  let g₅ : Γ5 := ⟨g₄.m0, g₄.m1, g₄.m2, g₄.m3, 0⟩
  refine ⟨g₅ • p₁, ?_, ?_⟩
  · rw [proj54_smul]
    change g₄ • proj54 p₁ ∈ cube 4 p₀
    rwa [hg₄]
  · exact (lqMk_smul (G := Γ5) g₅ p₁).trans (Quotient.out_eq x)

lemma lift5_unique_exp (p₀ : Euc 4) {p₁ p₂ : Euc 5}
    (h1 : proj54 p₁ ∈ cube 4 p₀) (h2 : proj54 p₂ ∈ cube 4 p₀) (hq : q5 p₁ = q5 p₂) :
    Circle.exp (2 * Real.pi * p₁ 4) = Circle.exp (2 * Real.pi * p₂ 4) := by
  obtain ⟨g, hg⟩ := (lqMk_eq_iff p₁ p₂).mp hq
  have hg4 : Γ5to4 g = 1 := by
    apply hΓ4.sep p₀ (Γ5to4 g) (proj54 p₂) h2
    rw [← proj54_smul, hg]
    exact h1
  have hm1 : g.m1 = 0 := congrArg Γ4.m1 hg4
  have hp4 : p₁ 4 = p₂ 4 + (g.m4 : ℝ) := by
    rw [← hg]
    change (p₂ 4 + (g.m1 : ℝ) * p₂ 2) + (g.m4 : ℝ) = p₂ 4 + (g.m4 : ℝ)
    simp [hm1]
  exact (circleExp_2pi_eq_iff (p₁ 4) (p₂ 4)).mpr ⟨g.m4, hp4⟩

open scoped Classical in
noncomputable def trivCoord (p₀ : Euc 4) (x : Nil5) : Circle :=
  if hx : x ∈ π54 ⁻¹' (chartOf hΓ4 p₀).source then
    Circle.exp (2 * Real.pi * (exists_lift5_in_cube p₀ hx).choose 4)
  else 1

lemma trivCoord_eq (p₀ : Euc 4) {p : Euc 5} (hp : proj54 p ∈ cube 4 p₀) :
    trivCoord p₀ (q5 p) = Circle.exp (2 * Real.pi * p 4) := by
  have hx : q5 p ∈ π54 ⁻¹' (chartOf hΓ4 p₀).source := ⟨proj54 p, hp, rfl⟩
  unfold trivCoord
  rw [dif_pos hx]
  exact lift5_unique_exp p₀ (exists_lift5_in_cube p₀ hx).choose_spec.1 hp
    (exists_lift5_in_cube p₀ hx).choose_spec.2

noncomputable def localTrivNil5 (p₀ : Euc 4) :
    OpenPartialHomeomorph Nil5 (Nil4 × Circle) where
  toFun x := (π54 x, trivCoord p₀ x)
  invFun p := act5 p.2 (q5 (embed45 (chartOf hΓ4 p₀ p.1)))
  source := π54 ⁻¹' (chartOf hΓ4 p₀).source
  target := (chartOf hΓ4 p₀).source ×ˢ Set.univ
  map_source' := fun _ hx => ⟨hx, Set.mem_univ _⟩
  map_target' := by
    rintro ⟨b, ζ⟩ ⟨hb, _⟩
    have hl : q4 (chartOf hΓ4 p₀ b) = b := (chartOf hΓ4 p₀).left_inv hb
    change π54 (act5 ζ (q5 (embed45 (chartOf hΓ4 p₀ b)))) ∈ (chartOf hΓ4 p₀).source
    rw [π54_act5, π54_q5, proj54_embed45, hl]
    exact hb
  left_inv' := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := exists_lift5_in_cube p₀ hx
    change act5 (trivCoord p₀ (q5 p)) (q5 (embed45 (chartOf hΓ4 p₀ (π54 (q5 p))))) = q5 p
    rw [trivCoord_eq p₀ hp, π54_q5, chartOf_apply_lqMk hΓ4 p₀ hp, act5_exp_q5]
    have hpeq : embed45 (proj54 p) + p 4 • e4_5 = p := by
      ext i; fin_cases i <;> simp [embed45, proj54, e4_5]
    rw [hpeq]
  right_inv' := by
    rintro ⟨b, ζ⟩ ⟨hb, _⟩
    have hl : q4 (chartOf hΓ4 p₀ b) = b := (chartOf hΓ4 p₀).left_inv hb
    let p' := embed45 (chartOf hΓ4 p₀ b) + circleAngle ζ • e4_5
    have hp'1 : proj54 p' ∈ cube 4 p₀ := by
      have : proj54 p' = chartOf hΓ4 p₀ b := by
        ext i; fin_cases i <;> simp [p', embed45, proj54, e4_5]
      rw [this]
      exact (chartOf hΓ4 p₀).map_source hb
    have hp'2 : act5 ζ (q5 (embed45 (chartOf hΓ4 p₀ b))) = q5 p' := by
      conv_lhs => rw [← circleExp_2pi_angle ζ, act5_exp_q5]
    change (π54 (act5 ζ (q5 (embed45 (chartOf hΓ4 p₀ b)))),
      trivCoord p₀ (act5 ζ (q5 (embed45 (chartOf hΓ4 p₀ b))))) = (b, ζ)
    rw [hp'2, trivCoord_eq p₀ hp'1]
    apply Prod.ext
    · rw [← hp'2, π54_act5, π54_q5, proj54_embed45, hl]
    · have hp'4 : p' 4 = circleAngle ζ := by simp [p', embed45, e4_5]
      rw [hp'4, circleExp_2pi_angle]
  open_source := (chartOf hΓ4 p₀).open_source.preimage contMDiff_π54.continuous
  open_target := (chartOf hΓ4 p₀).open_source.prod isOpen_univ
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_continuousAt.mpr fun ⟨x, hx⟩ => ?_
    obtain ⟨p, hp1, rfl⟩ := exists_lift5_in_cube p₀ hx
    have hopenV : IsOpen (cube 5 p ∩ proj54 ⁻¹' cube 4 p₀) :=
      (isOpen_cube 5 p).inter ((isOpen_cube 4 p₀).preimage proj54.continuous)
    have hmemV : p ∈ cube 5 p ∩ proj54 ⁻¹' cube 4 p₀ := ⟨self_mem_cube 5 p, hp1⟩
    have hopenU : IsOpen (q5 '' (cube 5 p ∩ proj54 ⁻¹' cube 4 p₀)) :=
      isOpenMap_lqMk hΓ5 _ hopenV
    have hmemU : q5 p ∈ q5 '' (cube 5 p ∩ proj54 ⁻¹' cube 4 p₀) := ⟨p, hmemV, rfl⟩
    have hcont : ContinuousAt
        (fun y : Nil5 => (π54 y, Circle.exp (2 * Real.pi * (chartOf hΓ5 p y) 4))) (q5 p) := by
      refine contMDiff_π54.continuous.continuousAt.prodMk ?_
      have hc1 : ContinuousAt (chartOf hΓ5 p) (q5 p) :=
        ((chartOf hΓ5 p).continuousOn_toFun.continuousAt
          ((chartOf hΓ5 p).open_source.mem_nhds ⟨p, self_mem_cube 5 p, rfl⟩))
      have hc2 : Continuous (fun q : Euc 5 => Circle.exp (2 * Real.pi * q 4)) :=
        (contMDiff_circleExp (m := 0)).continuous.comp
          (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) (4 : Fin 5)))
      exact hc2.continuousAt.comp hc1
    have hcongr :
        (fun y : π54 ⁻¹' (chartOf hΓ4 p₀).source => (π54 y, trivCoord p₀ y)) =ᶠ[𝓝 ⟨q5 p, hx⟩]
        (fun y : π54 ⁻¹' (chartOf hΓ4 p₀).source =>
          (π54 y, Circle.exp (2 * Real.pi * (chartOf hΓ5 p y) 4))) := by
      have hnhds : Subtype.val ⁻¹' (q5 '' (cube 5 p ∩ proj54 ⁻¹' cube 4 p₀)) ∈
          𝓝 (⟨q5 p, hx⟩ : π54 ⁻¹' (chartOf hΓ4 p₀).source) :=
        (hopenU.preimage continuous_subtype_val).mem_nhds hmemU
      filter_upwards [hnhds] with ⟨y, hy⟩ ⟨r, ⟨hr1, hr2⟩, hry⟩
      dsimp only at hry
      subst hry
      rw [trivCoord_eq p₀ hr2, chartOf_apply_lqMk hΓ5 p hr1]
    have hsub : ContinuousAt (Subtype.val : π54 ⁻¹' (chartOf hΓ4 p₀).source → Nil5) ⟨q5 p, hx⟩ :=
      continuous_subtype_val.continuousAt
    have hcomp : ContinuousAt
        (fun y : π54 ⁻¹' (chartOf hΓ4 p₀).source =>
          (π54 y, Circle.exp (2 * Real.pi * (chartOf hΓ5 p y) 4))) ⟨q5 p, hx⟩ :=
      ContinuousAt.comp (f := Subtype.val) hcont hsub
    exact hcomp.congr hcongr.symm
  continuousOn_invFun := by
    have h1 : ContinuousOn (fun p : Nil4 × Circle => (p.2, q5 (embed45 (chartOf hΓ4 p₀ p.1))))
        ((chartOf hΓ4 p₀).source ×ˢ Set.univ) :=
      continuous_snd.continuousOn.prodMk
        (continuous_quot_mk.comp embed45.continuous |>.comp_continuousOn
          ((chartOf hΓ4 p₀).continuousOn_toFun.comp continuous_fst.continuousOn
            (fun _ hp => hp.1)))
    exact contMDiff_act5.continuous.comp_continuousOn h1

lemma isPrincipalCircleBundle_Nil5 :
    IsPrincipalCircleBundle 4 5 π54 act5 where
  smooth_proj := contMDiff_π54
  smooth_act := contMDiff_act5
  act_one := act5_one
  act_mul := act5_mul
  proj_act := π54_act5
  local_triv b := by
    let p₀ := Quotient.out b
    refine ⟨(chartOf hΓ4 p₀).source, localTrivNil5 p₀,
      (chartOf hΓ4 p₀).open_source, mem_chart_source (Euc 4) b, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro _ _; rfl
    · intro z x hx
      obtain ⟨p, hp, rfl⟩ := exists_lift5_in_cube p₀ hx
      let p' := p + circleAngle z • e4_5
      have hp' : proj54 p' ∈ cube 4 p₀ := by
        have : proj54 p' = proj54 p := by ext i; fin_cases i <;> simp [p', proj54, e4_5]
        rwa [this]
      have hact : act5 z (q5 p) = q5 p' := by
        conv_lhs => rw [← circleExp_2pi_angle z, act5_exp_q5]
      change (π54 (act5 z (q5 p)), trivCoord p₀ (act5 z (q5 p))) =
        (π54 (q5 p), z * trivCoord p₀ (q5 p))
      rw [π54_act5, hact, trivCoord_eq p₀ hp', trivCoord_eq p₀ hp]
      congr 1
      have hp'4 : p' 4 = p 4 + circleAngle z := by simp [p', e4_5]
      rw [hp'4, mul_add, Circle.exp_add, mul_comm, circleExp_2pi_angle]
    · intro x hx
      obtain ⟨p, hp1, rfl⟩ := exists_lift5_in_cube p₀ hx
      have hopenV : IsOpen (cube 5 p ∩ proj54 ⁻¹' cube 4 p₀) :=
        (isOpen_cube 5 p).inter ((isOpen_cube 4 p₀).preimage proj54.continuous)
      have hmemV : p ∈ cube 5 p ∩ proj54 ⁻¹' cube 4 p₀ := ⟨self_mem_cube 5 p, hp1⟩
      have hopenU : IsOpen (q5 '' (cube 5 p ∩ proj54 ⁻¹' cube 4 p₀)) :=
        isOpenMap_lqMk hΓ5 _ hopenV
      have hmemU : q5 p ∈ q5 '' (cube 5 p ∩ proj54 ⁻¹' cube 4 p₀) := ⟨p, hmemV, rfl⟩
      have hloc : ContMDiffAt (𝓡 5) ((𝓡 4).prod (𝓡 1)) (⊤ : ℕ∞)
          (fun y : Nil5 => (π54 y, Circle.exp (2 * Real.pi * (chartOf hΓ5 p y) 4))) (q5 p) := by
        refine (contMDiff_π54 (q5 p)).prodMk ?_
        have hch : ContMDiffAt (𝓡 5) (𝓡 5) (⊤ : ℕ∞) (chartOf hΓ5 p) (q5 p) :=
          contMDiffAt_of_mem_maximalAtlas (I := 𝓡 5)
            (StructureGroupoid.subset_maximalAtlas _ ⟨p, rfl⟩)
            ⟨p, self_mem_cube 5 p, rfl⟩
        have hp4 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Euc 5 => q 4) :=
          (EuclideanSpace.proj (4 : Fin 5) : Euc 5 →L[ℝ] ℝ).contDiff (n := (⊤ : ℕ∞))
        have hcoord : ContMDiff (𝓡 5) 𝓘(ℝ, ℝ) (⊤ : ℕ∞)
            (fun q : Euc 5 => 2 * Real.pi * q 4) :=
          ((contDiff_const (c := 2 * Real.pi)).mul hp4).contMDiff
        exact ((contMDiff_circleExp.of_le le_top).comp hcoord).contMDiffAt.comp (q5 p) hch
      refine (hloc.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hopenU.mem_nhds hmemU] with y ⟨r, ⟨hr1, hr2⟩, hry⟩
      subst hry
      change (π54 (q5 r), trivCoord p₀ (q5 r)) = _
      rw [trivCoord_eq p₀ hr2, chartOf_apply_lqMk hΓ5 p hr1]
    · rintro ⟨b', ζ⟩ ⟨hb', _⟩
      have hch : ContMDiffAt (𝓡 4) (𝓡 4) (⊤ : ℕ∞) (chartOf hΓ4 p₀) b' :=
        contMDiffAt_of_mem_maximalAtlas (I := 𝓡 4)
          (StructureGroupoid.subset_maximalAtlas _ ⟨p₀, rfl⟩) hb'
      have h1 : ContMDiffAt ((𝓡 4).prod (𝓡 1)) (𝓡 5) (⊤ : ℕ∞)
          (fun p : Nil4 × Circle => q5 (embed45 (chartOf hΓ4 p₀ p.1))) (b', ζ) :=
        ((contMDiff_lqMk hΓ5).comp ((embed45.contDiff (n := (⊤ : ℕ∞))).contMDiff)).contMDiffAt.comp
          (b', ζ) (hch.comp (b', ζ) contMDiffAt_fst)
      have h2 : ContMDiffAt ((𝓡 4).prod (𝓡 1)) ((𝓡 1).prod (𝓡 5)) (⊤ : ℕ∞)
          (fun p : Nil4 × Circle => (p.2, q5 (embed45 (chartOf hΓ4 p₀ p.1)))) (b', ζ) :=
        contMDiffAt_snd.prodMk h1
      exact ((contMDiff_act5 _).comp (b', ζ) h2).contMDiffWithinAt

/-! ### Explicit Connection `θ5` and Euler Form `ω4` -/

noncomputable def coord1 (d : ℕ) (i : Fin d) : (Euc d) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Euc d) ℝ (0 : Fin 1) (EuclideanSpace.proj i)

@[simp] lemma coord1_apply {d : ℕ} (i : Fin d) (v : Fin 1 → Euc d) :
    coord1 d i v = v 0 i := rfl

noncomputable def dx4 : Euc 4 → (Euc 4) [⋀^Fin 1]→L[ℝ] ℝ := fun _ => coord1 4 0
noncomputable def dy4 : Euc 4 → (Euc 4) [⋀^Fin 1]→L[ℝ] ℝ := fun _ => coord1 4 1
noncomputable def du4 : Euc 4 → (Euc 4) [⋀^Fin 1]→L[ℝ] ℝ := fun _ => coord1 4 2
noncomputable def α3_4 : Euc 4 → (Euc 4) [⋀^Fin 1]→L[ℝ] ℝ :=
  fun p => coord1 4 3 - p 0 • coord1 4 1

noncomputable def ω4_eucl : Euc 4 → (Euc 4) [⋀^Fin 2]→L[ℝ] ℝ :=
  fun p => wedgeCALM (dy4 p) (du4 p)

noncomputable def ω4 : RawForm 4 Nil4 2 := descForm (G := Γ4) ω4_eucl

noncomputable def α0_5 : Euc 5 → (Euc 5) [⋀^Fin 1]→L[ℝ] ℝ := fun _ => coord1 5 0
noncomputable def α1_5 : Euc 5 → (Euc 5) [⋀^Fin 1]→L[ℝ] ℝ := fun _ => coord1 5 1
noncomputable def α2_5 : Euc 5 → (Euc 5) [⋀^Fin 1]→L[ℝ] ℝ := fun _ => coord1 5 2
noncomputable def α3_5 : Euc 5 → (Euc 5) [⋀^Fin 1]→L[ℝ] ℝ :=
  fun p => coord1 5 3 - p 0 • coord1 5 1
noncomputable def α4_5 : Euc 5 → (Euc 5) [⋀^Fin 1]→L[ℝ] ℝ :=
  fun p => coord1 5 4 - p 1 • coord1 5 2

noncomputable def θ5 : RawForm 5 Nil5 1 := descForm (G := Γ5) α4_5

lemma isInv_ω4_eucl : IsLatticeInvForm Γ4 ω4_eucl := by
  intro g y; ext v
  simp only [ω4_eucl, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    wedgeCALM_1_1, dy4, du4, coord1_apply, fderiv_smul_Γ4, Function.comp_apply,
    linΓ4_apply_1, linΓ4_apply_2]

lemma isClosed_ω4 : IsClosedForm ω4 := by
  have hpb : pullbackForm (dM := 4) (dN := 4) q4 ω4 = ω4_eucl :=
    pullbackForm_descForm hΓ4 isInv_ω4_eucl
  have hsm : IsSmoothForm ω4 := by
    rw [isSmoothForm_lq_iff hΓ4, hpb]
    exact contDiff_const (c := wedgeCALM (coord1 4 1) (coord1 4 2))
  refine ⟨hsm, ?_⟩
  rw [← descForm_pullbackForm hΓ4 (dForm ω4), pullbackForm_lqMk_dForm hΓ4 ω4 hsm, hpb]
  have hd : extDeriv ω4_eucl = 0 := by
    funext p
    change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ ω4_eucl p) = 0
    have h0 : fderiv ℝ ω4_eucl p = 0 :=
      fderiv_const_apply (c := wedgeCALM (coord1 4 1) (coord1 4 2))
    rw [h0]
    ext v
    simp [alternatizeUncurryFin_apply]
  rw [hd]; rfl

lemma isInv_α4_5 : IsLatticeInvForm Γ5 α4_5 := by
  intro g y; ext v
  simp only [α4_5, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
    coord1_apply, fderiv_smul_Γ5, Function.comp_apply, linΓ5_apply_4, linΓ5_apply_2,
    smul_eq_mul]
  change (v 0 4 + (g.m1 : ℝ) * v 0 2) - (y 1 + (g.m1 : ℝ)) * v 0 2 = v 0 4 - y 1 * v 0 2
  ring

lemma contDiff_α4_5 : ContDiff ℝ (⊤ : ℕ∞) α4_5 := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Euc 5 => p 1) :=
    (EuclideanSpace.proj (1 : Fin 5) : Euc 5 →L[ℝ] ℝ).contDiff (n := (⊤ : ℕ∞))
  exact (contDiff_const (c := coord1 5 4)).sub (h1.smul (contDiff_const (c := coord1 5 2)))

lemma extDeriv_α4_5 : extDeriv α4_5 = -fun p => wedgeCALM (α1_5 p) (α2_5 p) := by
  funext p; ext v
  rw [extDeriv_apply (contDiff_α4_5.differentiable (by simp) p), Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Pi.neg_apply, ContinuousAlternatingMap.neg_apply, wedgeCALM_1_1, α1_5, α2_5, coord1_apply]
  have hf : ∀ w : Euc 5, fderiv ℝ (fun x : Euc 5 => α4_5 x (fun _ => w)) p =
      -(w 2) • (EuclideanSpace.proj (1 : Fin 5) : Euc 5 →L[ℝ] ℝ) := by
    intro w
    have heq : (fun x : Euc 5 => α4_5 x (fun _ => w)) =
        fun x : Euc 5 =>
          w 4 + (-(w 2)) • ((EuclideanSpace.proj (1 : Fin 5) : Euc 5 →L[ℝ] ℝ) x) := by
      funext x
      change w 4 - x 1 * w 2 = w 4 + (-(w 2)) * x 1
      ring
    rw [heq]
    have hp1 : HasFDerivAt (EuclideanSpace.proj (1 : Fin 5) : Euc 5 →L[ℝ] ℝ)
        (EuclideanSpace.proj (1 : Fin 5) : Euc 5 →L[ℝ] ℝ) p :=
      ContinuousLinearMap.hasFDerivAt _
    exact ((hp1.const_smul (-(w 2))).const_add (w 4)).fderiv
  have hr0 : Fin.removeNth (0 : Fin 2) v = fun _ => v 1 := by ext i; fin_cases i; rfl
  have hr1 : Fin.removeNth (1 : Fin 2) v = fun _ => v 0 := by ext i; fin_cases i; rfl
  rw [hr0, hr1, hf (v 1), hf (v 0)]
  change (-(v 1 2) * v 0 1) + -(-(v 0 2) * v 1 1) = -(v 0 1 * v 1 2 - v 1 1 * v 0 2)
  ring

lemma verticalVec_act5 (x : Nil5) : verticalVec act5 x = e4_5 := by
  unfold verticalVec
  let f : ℝ → Nil5 := fun t => act5 (Circle.exp (2 * Real.pi * t)) x
  have hf_eq : f = fun t : ℝ => q5 (Quotient.out x + t • e4_5) := by
    funext t
    change act5 (Circle.exp (2 * Real.pi * t)) x = q5 (Quotient.out x + t • e4_5)
    conv_lhs => rw [← Quotient.out_eq x]
    exact act5_exp_q5 t (Quotient.out x)
  have hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 5) (⊤ : ℕ∞) f := by
    rw [hf_eq]
    have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Quotient.out x + t • e4_5) :=
      (contDiff_const (c := Quotient.out x)).add
        ((contDiff_id (𝕜 := ℝ) (E := ℝ)).smul (contDiff_const (c := e4_5)))
    exact (contMDiff_lqMk hΓ5).comp hlin.contMDiff
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 5) f 0 := (hsm 0).mdifferentiableAt (by simp)
  rw [hmd.mfderiv]
  have hfeq : writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡 5) 0 f =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => Quotient.out x + t • e4_5) := by
    have hopen : IsOpen (Set.Ioo (-1 / 4 : ℝ) (1 / 4)) := isOpen_Ioo
    have hmem : (0 : ℝ) ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4) := by norm_num
    filter_upwards [hopen.mem_nhds hmem] with t ht
    have hf0 : f 0 = x := by simp [f, act5_one]
    have hcube : Quotient.out x + t • e4_5 ∈ cube 5 (Quotient.out x) := by
      intro i; fin_cases i
      · change |Quotient.out x 0 + t * 0 - Quotient.out x 0| < 1 / 4; norm_num
      · change |Quotient.out x 1 + t * 0 - Quotient.out x 1| < 1 / 4; norm_num
      · change |Quotient.out x 2 + t * 0 - Quotient.out x 2| < 1 / 4; norm_num
      · change |Quotient.out x 3 + t * 0 - Quotient.out x 3| < 1 / 4; norm_num
      · change |Quotient.out x 4 + t * 1 - Quotient.out x 4| < 1 / 4
        have : Quotient.out x 4 + t * 1 - Quotient.out x 4 = t := by ring
        rw [this, abs_lt]; exact ⟨by linarith [ht.1], ht.2⟩
    change chartAt (Euc 5) (f 0) (f t) = Quotient.out x + t • e4_5
    rw [hf0]
    have hx_eq : f t = q5 (Quotient.out x + t • e4_5) := congrFun hf_eq t
    rw [hx_eq]
    exact chartOf_apply_lqMk hΓ5 _ hcube
  rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
    modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, hfeq.fderiv_eq]
  have hd : HasFDerivAt (fun t : ℝ => Quotient.out x + t • e4_5)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e4_5) (0 : ℝ) :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const e4_5).const_add (Quotient.out x)
  rw [hd.fderiv]
  change (1 : ℝ) • e4_5 = e4_5
  exact one_smul ℝ e4_5

lemma isConnectionForm_θ5 : IsConnectionForm act5 θ5 := by
  have hpb : pullbackForm (dM := 5) (dN := 5) q5 θ5 = α4_5 :=
    pullbackForm_descForm hΓ5 isInv_α4_5
  refine ⟨?_, ?_, ?_⟩
  · rw [isSmoothForm_lq_iff hΓ5, hpb]
    exact contDiff_α4_5
  · intro z
    have hpb_eq : pullbackForm (dM := 5) (dN := 5) q5
        (pullbackForm (dM := 5) (dN := 5) (act5 z) θ5) =
        pullbackForm (dM := 5) (dN := 5) q5 θ5 := by
      funext y
      have h1 : MDifferentiableAt (𝓡 5) (𝓡 5) (act5 z) (q5 y) :=
        ((contMDiff_act5.comp (contMDiff_const.prodMk contMDiff_id)) (q5 y)).mdifferentiableAt
          (by simp)
      have h2 : MDifferentiableAt (𝓡 5) (𝓡 5) q5 y :=
        (contMDiff_lqMk hΓ5 y).mdifferentiableAt (by simp)
      have h3 : MDifferentiableAt (𝓡 5) (𝓡 5) q5 (y + circleAngle z • e4_5) :=
        (contMDiff_lqMk hΓ5 _).mdifferentiableAt (by simp)
      have h4 : MDifferentiableAt (𝓡 5) (𝓡 5) (fun p : Euc 5 => p + circleAngle z • e4_5) y :=
        (((contDiff_id (𝕜 := ℝ) (E := Euc 5)).add
          (contDiff_const (c := circleAngle z • e4_5)) :
            ContDiff ℝ (⊤ : ℕ∞) _).contMDiff.mdifferentiable (by simp)) y
      have heq_fn : (act5 z ∘ q5) = (q5 ∘ fun p : Euc 5 => p + circleAngle z • e4_5) := by
        funext p
        change act5 z (q5 p) = q5 (p + circleAngle z • e4_5)
        conv_lhs => rw [← circleExp_2pi_angle z, act5_exp_q5]
      have hchain : ∀ w : Euc 5,
          ((mfderiv (𝓡 5) (𝓡 5) (act5 z) (q5 y)) ((mfderiv (𝓡 5) (𝓡 5) q5 y) w) : Euc 5) =
            ((mfderiv (𝓡 5) (𝓡 5) q5 (y + circleAngle z • e4_5)) w : Euc 5) := by
        intro w
        have ha := mfderiv_comp y h1 h2
        have hb := mfderiv_comp y h3 h4
        rw [heq_fn] at ha
        have hfd : fderiv ℝ (fun p : Euc 5 => p + circleAngle z • e4_5) y =
            ContinuousLinearMap.id ℝ (Euc 5) :=
          ((hasFDerivAt_id y).add_const _).fderiv
        have hcomp := congrArg (fun M => M w) (ha.symm.trans hb)
        change ((mfderiv (𝓡 5) (𝓡 5) (act5 z) (q5 y)) ((mfderiv (𝓡 5) (𝓡 5) q5 y) w) : Euc 5) =
          ((mfderiv (𝓡 5) (𝓡 5) q5 (y + circleAngle z • e4_5))
            ((mfderiv (𝓡 5) (𝓡 5) (fun p : Euc 5 => p + circleAngle z • e4_5) y) w) : Euc 5)
          at hcomp
        rw [mfderiv_eq_fderiv, hfd] at hcomp
        exact hcomp
      have hact_y : act5 z (q5 y) = q5 (y + circleAngle z • e4_5) := congrFun heq_fn y
      have hstep : pullbackForm (dM := 5) (dN := 5) q5
          (pullbackForm (dM := 5) (dN := 5) (act5 z) θ5) y =
          pullbackForm (dM := 5) (dN := 5) q5 θ5 (y + circleAngle z • e4_5) := by
        ext v
        change (θ5 (act5 z (q5 y))) (fun i =>
            (mfderiv (𝓡 5) (𝓡 5) (act5 z) (q5 y)) ((mfderiv (𝓡 5) (𝓡 5) q5 y) (v i))) =
          (θ5 (q5 (y + circleAngle z • e4_5))) (fun i =>
            (mfderiv (𝓡 5) (𝓡 5) q5 (y + circleAngle z • e4_5)) (v i))
        rw [hact_y]
        congr 1; funext i
        exact hchain (v i)
      rw [hstep, hpb]
      ext v
      change v 0 4 - (y 1 + circleAngle z * 0) * v 0 2 = v 0 4 - y 1 * v 0 2
      ring
    rw [← descForm_pullbackForm hΓ5 (pullbackForm (dM := 5) (dN := 5) (act5 z) θ5),
      hpb_eq, descForm_pullbackForm hΓ5 θ5]
  · intro x
    rw [verticalVec_act5 x]
    change α4_5 (Quotient.out x) (fun _ => e4_5) = 1
    change (1 : ℝ) - (Quotient.out x) 1 * 0 = 1
    ring

lemma pullback_π54_ω4_eq_neg_dForm_θ5 :
    pullbackForm (dM := 5) (dN := 4) π54 ω4 = -dForm θ5 := by
  rw [← descForm_pullbackForm hΓ5 (pullbackForm (dM := 5) (dN := 4) π54 ω4),
    ← descForm_pullbackForm hΓ5 (-dForm θ5)]
  congr 1
  have hsmθ : IsSmoothForm θ5 := isConnectionForm_θ5.1
  have hpbθ : pullbackForm (dM := 5) (dN := 5) q5 θ5 = α4_5 :=
    pullbackForm_descForm hΓ5 isInv_α4_5
  have hpbω : pullbackForm (dM := 4) (dN := 4) q4 ω4 = ω4_eucl :=
    pullbackForm_descForm hΓ4 isInv_ω4_eucl
  have hneg : pullbackForm (dM := 5) (dN := 5) q5 (-dForm θ5) =
      -pullbackForm (dM := 5) (dN := 5) q5 (dForm θ5) := by
    funext y; ext v; rfl
  rw [pullbackForm_q5_π54 ω4, hpbω, hneg, pullbackForm_lqMk_dForm hΓ5 θ5 hsmθ, hpbθ,
    extDeriv_α4_5, neg_neg]
  funext y; ext v
  simp [ω4_eucl, wedgeCALM_1_1, dy4, du4, α1_5, α2_5, proj54]

end ConcreteNilmanifolds

/-! ### Part 4A: De Rham Linearity Helpers & `Nil5` Lower Bound (`rank ≥ 4`) -/

section DeRhamHelpers

lemma rawToFun_injective {d : ℕ} {M : Type} {k : ℕ} :
    Function.Injective (rawToFun (d := d) (M := M) (k := k)) := by
  intro ω₁ ω₂ h
  funext x; ext v
  exact congrFun (congrFun h x) v

lemma rawToFun_zero {d : ℕ} {M : Type} {k : ℕ} :
    rawToFun (0 : RawForm d M k) = 0 := rfl

lemma rawToFun_add {d : ℕ} {M : Type} {k : ℕ} (ω₁ ω₂ : RawForm d M k) :
    rawToFun (ω₁ + ω₂) = rawToFun ω₁ + rawToFun ω₂ := rfl

lemma rawToFun_smul {d : ℕ} {M : Type} {k : ℕ} (c : ℝ) (ω : RawForm d M k) :
    rawToFun (c • ω) = c • rawToFun ω := rfl

lemma isSmoothForm_zero {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] {k : ℕ} : IsSmoothForm (0 : RawForm d M k) := by
  intro e _
  have h : chartRep e (0 : RawForm d M k) = fun _ => 0 := by
    funext y; ext v; rfl
  rw [h]
  exact contDiffOn_const

lemma isSmoothForm_add {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] {k : ℕ} {ω₁ ω₂ : RawForm d M k}
    (h₁ : IsSmoothForm ω₁) (h₂ : IsSmoothForm ω₂) : IsSmoothForm (ω₁ + ω₂) := by
  intro e he
  have h : chartRep e (ω₁ + ω₂) = fun y => chartRep e ω₁ y + chartRep e ω₂ y := by
    funext y; ext v; rfl
  rw [h]
  exact (h₁ e he).add (h₂ e he)

lemma isSmoothForm_smul {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] {k : ℕ} (c : ℝ) {ω : RawForm d M k}
    (h : IsSmoothForm ω) : IsSmoothForm (c • ω) := by
  intro e he
  have heq : chartRep e (c • ω) = fun y => c • chartRep e ω y := by
    funext y; ext v; rfl
  rw [heq]
  exact (contDiffOn_const (c := c)).smul (h e he)

lemma dForm_zero {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] {k : ℕ} : dForm (0 : RawForm d M k) = 0 := by
  funext x
  unfold dForm
  have h : chartRep (chartAt (Euc d) x) (0 : RawForm d M k) = fun _ => 0 := by
    funext y; ext v; rfl
  rw [h, extDerivWithin, fderivWithin_const_apply]
  ext v; simp [alternatizeUncurryFin_apply]

lemma dForm_add {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] {k : ℕ} {ω₁ ω₂ : RawForm d M k}
    (h₁ : IsSmoothForm ω₁) (h₂ : IsSmoothForm ω₂) :
    dForm (ω₁ + ω₂) = dForm ω₁ + dForm ω₂ := by
  funext x
  unfold dForm
  let e := chartAt (Euc d) x
  have he : e ∈ atlas (Euc d) M := chart_mem_atlas (Euc d) x
  have hmem : e x ∈ e.target := e.map_source (mem_chart_source (Euc d) x)
  have huniq : UniqueDiffWithinAt ℝ e.target (e x) := e.open_target.uniqueDiffWithinAt hmem
  have hd₁ : DifferentiableWithinAt ℝ (chartRep e ω₁) e.target (e x) :=
    (h₁ e he).differentiableOn (by simp) _ hmem
  have hd₂ : DifferentiableWithinAt ℝ (chartRep e ω₂) e.target (e x) :=
    (h₂ e he).differentiableOn (by simp) _ hmem
  have heq : chartRep e (ω₁ + ω₂) = chartRep e ω₁ + chartRep e ω₂ := by
    funext y; ext v; rfl
  rw [heq]
  exact extDerivWithin_add huniq hd₁ hd₂

lemma dForm_smul {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] {k : ℕ} (c : ℝ) (ω : RawForm d M k) :
    dForm (c • ω) = c • dForm ω := by
  funext x
  unfold dForm
  let e := chartAt (Euc d) x
  have hmem : e x ∈ e.target := e.map_source (mem_chart_source (Euc d) x)
  have huniq : UniqueDiffWithinAt ℝ e.target (e x) := e.open_target.uniqueDiffWithinAt hmem
  have heq : chartRep e (c • ω) = c • chartRep e ω := by
    funext y; ext v; rfl
  rw [heq]
  exact extDerivWithin_smul c (chartRep e ω) huniq

lemma isClosedForm_zero {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] {k : ℕ} : IsClosedForm (0 : RawForm d M k) :=
  ⟨isSmoothForm_zero, dForm_zero⟩

lemma isClosedForm_add {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] {k : ℕ} {ω₁ ω₂ : RawForm d M k}
    (h₁ : IsClosedForm ω₁) (h₂ : IsClosedForm ω₂) : IsClosedForm (ω₁ + ω₂) :=
  ⟨isSmoothForm_add h₁.1 h₂.1, by rw [dForm_add h₁.1 h₂.1, h₁.2, h₂.2, add_zero]⟩

lemma isClosedForm_smul {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] {k : ℕ} (c : ℝ) {ω : RawForm d M k}
    (h : IsClosedForm ω) : IsClosedForm (c • ω) :=
  ⟨isSmoothForm_smul c h.1, by rw [dForm_smul c ω, h.2, smul_zero]⟩

lemma mem_closedSubmodule_iff {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] [IsManifold (𝓡 d) (⊤ : ℕ∞) M] {k : ℕ}
    (f : M → (Fin k → Euc d) → ℝ) :
    f ∈ ClosedSubmodule d M k ↔ ∃ ω : RawForm d M k, IsClosedForm ω ∧ f = rawToFun ω := by
  constructor
  · intro hf
    refine Submodule.span_induction
      (p := fun g _ => ∃ ω : RawForm d M k, IsClosedForm ω ∧ g = rawToFun ω)
      (fun g hg => hg)
      ⟨0, isClosedForm_zero, rfl⟩
      (by rintro _ _ _ _ ⟨ω₁, h₁, rfl⟩ ⟨ω₂, h₂, rfl⟩
          exact ⟨ω₁ + ω₂, isClosedForm_add h₁ h₂, rfl⟩)
      (by rintro c _ _ ⟨ω, hω, rfl⟩
          exact ⟨c • ω, isClosedForm_smul c hω, rfl⟩)
      hf
  · exact fun h => Submodule.subset_span h

lemma mem_exactSubmodule_succ_iff {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] [IsManifold (𝓡 d) (⊤ : ℕ∞) M] {k : ℕ}
    (x : ClosedSubmodule d M (k + 1)) :
    x ∈ ExactSubmodule d M (k + 1) ↔
      ∃ η : RawForm d M k, IsSmoothForm η ∧ x.val = rawToFun (dForm η) := by
  constructor
  · intro hx
    have hmem : x.val ∈ Submodule.span ℝ
        {f | ∃ ω : RawForm d M (k + 1), IsExactForm ω ∧ f = rawToFun ω} := hx
    refine Submodule.span_induction
      (p := fun g _ => ∃ η : RawForm d M k, IsSmoothForm η ∧ g = rawToFun (dForm η))
      (by rintro g ⟨ω, ⟨η, hη, rfl⟩, rfl⟩; exact ⟨η, hη, rfl⟩)
      ⟨0, isSmoothForm_zero, by rw [dForm_zero]; rfl⟩
      (by rintro _ _ _ _ ⟨η₁, h₁, rfl⟩ ⟨η₂, h₂, rfl⟩
          exact ⟨η₁ + η₂, isSmoothForm_add h₁ h₂, by rw [dForm_add h₁ h₂]; rfl⟩)
      (by rintro c _ _ ⟨η, hη, rfl⟩
          exact ⟨c • η, isSmoothForm_smul c hη, by rw [dForm_smul c η]; rfl⟩)
      hmem
  · rintro ⟨η, hη, heq⟩
    exact Submodule.subset_span ⟨dForm η, ⟨η, hη, rfl⟩, heq⟩

lemma drMk_surjective {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] [IsManifold (𝓡 d) (⊤ : ℕ∞) M] {k : ℕ}
    (q : DeRham d M k) :
    ∃ (ω : RawForm d M k) (hω : IsClosedForm ω), q = drMk ω hω := by
  induction q using Submodule.Quotient.induction_on with | _ x =>
  obtain ⟨ω, hω, hx⟩ := (mem_closedSubmodule_iff x.val).mp x.2
  refine ⟨ω, hω, ?_⟩
  unfold drMk
  congr 1
  exact Subtype.ext hx

lemma cokerE_surjective {dB : ℕ} {B : Type} [TopologicalSpace B]
    [ChartedSpace (Euc dB) B] [IsManifold (𝓡 dB) (⊤ : ℕ∞) B]
    (ω : RawForm dB B 2) (k : ℕ) (c : CokerE ω k) :
    ∃ (η : RawForm dB B k) (hη : IsClosedForm η),
      Submodule.Quotient.mk (drMk η hη) = c := by
  induction c using Submodule.Quotient.induction_on with | _ q =>
  obtain ⟨η, hη, rfl⟩ := drMk_surjective q
  exact ⟨η, hη, rfl⟩

lemma drMk_eq_smul_of_sub_exact {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] [IsManifold (𝓡 d) (⊤ : ℕ∞) M] {k : ℕ}
    {ω₁ ω₂ : RawForm d M (k + 1)} (h₁ : IsClosedForm ω₁) (h₂ : IsClosedForm ω₂)
    (c : ℝ) (η : RawForm d M k) (hη : IsSmoothForm η)
    (heq : ω₁ - c • ω₂ = dForm η) :
    drMk ω₁ h₁ = c • drMk ω₂ h₂ := by
  unfold drMk
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  rw [mem_exactSubmodule_succ_iff]
  refine ⟨η, hη, ?_⟩
  change rawToFun ω₁ - c • rawToFun ω₂ = rawToFun (dForm η)
  rw [← heq]
  rfl

end DeRhamHelpers

section Nil5LowerBound

noncomputable def X0_5 : Euc 5 → Euc 5 := fun _ => vec5 1 0 0 0 0
noncomputable def X1_5 : Euc 5 → Euc 5 := fun p => vec5 0 1 0 (p 0) 0
noncomputable def X2_5 : Euc 5 → Euc 5 := fun p => vec5 0 0 1 0 (p 1)
noncomputable def X3_5 : Euc 5 → Euc 5 := fun _ => vec5 0 0 0 1 0
noncomputable def X4_5 : Euc 5 → Euc 5 := fun _ => vec5 0 0 0 0 1

noncomputable def Xvf5 : Fin 5 → Euc 5 → Euc 5
  | 0 => X0_5
  | 1 => X1_5
  | 2 => X2_5
  | 3 => X3_5
  | 4 => X4_5

lemma contDiff_Xvf5 (j : Fin 5) : ContDiff ℝ (⊤ : ℕ∞) (Xvf5 j) := by
  fin_cases j
  · exact contDiff_const
  · have heq : X1_5 = fun p : Euc 5 => vec5 0 1 0 0 0 +
        (EuclideanSpace.proj (0 : Fin 5) : Euc 5 →L[ℝ] ℝ) p • vec5 0 0 0 1 0 := by
      funext p; ext i; fin_cases i <;> simp [X1_5, vec5]
    change ContDiff ℝ (⊤ : ℕ∞) X1_5
    rw [heq]
    exact contDiff_const.add (((EuclideanSpace.proj (0 : Fin 5) : Euc 5 →L[ℝ] ℝ).contDiff
      (n := (⊤ : ℕ∞))).smul contDiff_const)
  · have heq : X2_5 = fun p : Euc 5 => vec5 0 0 1 0 0 +
        (EuclideanSpace.proj (1 : Fin 5) : Euc 5 →L[ℝ] ℝ) p • vec5 0 0 0 0 1 := by
      funext p; ext i; fin_cases i <;> simp [X2_5, vec5]
    change ContDiff ℝ (⊤ : ℕ∞) X2_5
    rw [heq]
    exact contDiff_const.add (((EuclideanSpace.proj (1 : Fin 5) : Euc 5 →L[ℝ] ℝ).contDiff
      (n := (⊤ : ℕ∞))).smul contDiff_const)
  · exact contDiff_const
  · exact contDiff_const

lemma fderiv_X1_5 (p v : Euc 5) : fderiv ℝ X1_5 p v = vec5 0 0 0 (v 0) 0 := by
  have heq : X1_5 = fun q : Euc 5 => vec5 0 1 0 0 0 +
      (ContinuousLinearMap.smulRight (EuclideanSpace.proj (0 : Fin 5) : Euc 5 →L[ℝ] ℝ)
        (vec5 0 0 0 1 0)) q := by
    funext q; ext i; fin_cases i <;> simp [X1_5, vec5]
  rw [heq, (((ContinuousLinearMap.smulRight (EuclideanSpace.proj (0 : Fin 5) : Euc 5 →L[ℝ] ℝ)
    (vec5 0 0 0 1 0)).hasFDerivAt).const_add _).fderiv]
  ext i; fin_cases i <;> simp [vec5]

lemma fderiv_X2_5 (p v : Euc 5) : fderiv ℝ X2_5 p v = vec5 0 0 0 0 (v 1) := by
  have heq : X2_5 = fun q : Euc 5 => vec5 0 0 1 0 0 +
      (ContinuousLinearMap.smulRight (EuclideanSpace.proj (1 : Fin 5) : Euc 5 →L[ℝ] ℝ)
        (vec5 0 0 0 0 1)) q := by
    funext q; ext i; fin_cases i <;> simp [X2_5, vec5]
  rw [heq, (((ContinuousLinearMap.smulRight (EuclideanSpace.proj (1 : Fin 5) : Euc 5 →L[ℝ] ℝ)
    (vec5 0 0 0 0 1)).hasFDerivAt).const_add _).fderiv]
  ext i; fin_cases i <;> simp [vec5]

lemma fderiv_X0_5 (p : Euc 5) : fderiv ℝ X0_5 p = 0 := fderiv_const_apply (c := vec5 1 0 0 0 0)
lemma fderiv_X3_5 (p : Euc 5) : fderiv ℝ X3_5 p = 0 := fderiv_const_apply (c := vec5 0 0 0 1 0)
lemma fderiv_X4_5 (p : Euc 5) : fderiv ℝ X4_5 p = 0 := fderiv_const_apply (c := vec5 0 0 0 0 1)

lemma lieBracket_X0_X1 (p : Euc 5) : VectorField.lieBracket ℝ X0_5 X1_5 p = X3_5 p := by
  rw [VectorField.lieBracket, fderiv_X1_5, fderiv_X0_5]
  ext i; fin_cases i <;> simp [X0_5, X3_5, vec5]

lemma lieBracket_X1_X2 (p : Euc 5) : VectorField.lieBracket ℝ X1_5 X2_5 p = X4_5 p := by
  rw [VectorField.lieBracket, fderiv_X2_5, fderiv_X1_5]
  ext i; fin_cases i <;> simp [X1_5, X2_5, X4_5, vec5]

lemma lieBracket_X0_X2 (p : Euc 5) : VectorField.lieBracket ℝ X0_5 X2_5 p = 0 := by
  rw [VectorField.lieBracket, fderiv_X2_5, fderiv_X0_5]
  ext i; fin_cases i <;> simp [X0_5, vec5]

lemma lieBracket_X0_X3 (p : Euc 5) : VectorField.lieBracket ℝ X0_5 X3_5 p = 0 := by
  rw [VectorField.lieBracket, fderiv_X3_5, fderiv_X0_5]; simp

lemma lieBracket_X0_X4 (p : Euc 5) : VectorField.lieBracket ℝ X0_5 X4_5 p = 0 := by
  rw [VectorField.lieBracket, fderiv_X4_5, fderiv_X0_5]; simp

lemma lieBracket_X1_X3 (p : Euc 5) : VectorField.lieBracket ℝ X1_5 X3_5 p = 0 := by
  rw [VectorField.lieBracket, fderiv_X3_5, fderiv_X1_5]
  ext i; fin_cases i <;> simp [X3_5, vec5]

lemma lieBracket_X1_X4 (p : Euc 5) : VectorField.lieBracket ℝ X1_5 X4_5 p = 0 := by
  rw [VectorField.lieBracket, fderiv_X4_5, fderiv_X1_5]
  ext i; fin_cases i <;> simp [X4_5, vec5]

lemma lieBracket_X2_X3 (p : Euc 5) : VectorField.lieBracket ℝ X2_5 X3_5 p = 0 := by
  rw [VectorField.lieBracket, fderiv_X3_5, fderiv_X2_5]
  ext i; fin_cases i <;> simp [X3_5, vec5]

lemma lieBracket_X2_X4 (p : Euc 5) : VectorField.lieBracket ℝ X2_5 X4_5 p = 0 := by
  rw [VectorField.lieBracket, fderiv_X4_5, fderiv_X2_5]
  ext i; fin_cases i <;> simp [X4_5, vec5]

lemma linΓ5_Xvf5 (j : Fin 5) (g : Γ5) (p : Euc 5) :
    linΓ5 g (Xvf5 j p) = Xvf5 j (g • p) := by
  fin_cases j <;> (ext i; fin_cases i <;>
    (simp [Xvf5, X0_5, X1_5, X2_5, X3_5, X4_5, HSMul.hSMul, SMul.smul, constΓ5, vec5]; try ring))

noncomputable def avg5 (f : Euc 5 → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
    ∫ z in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, f (vec5 x y u z w)

lemma contDiff_vec5 :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
      vec5 t.1.1.1.1 t.1.1.1.2 t.1.1.2 t.1.2 t.2) := by
  let hL : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) →L[ℝ] Euc 5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 5 =>
        match i with
        | 0 => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.fst ℝ _ ℝ).comp
            ((ContinuousLinearMap.fst ℝ _ ℝ).comp (ContinuousLinearMap.fst ℝ _ ℝ)))
        | 1 => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.fst ℝ _ ℝ).comp
            ((ContinuousLinearMap.fst ℝ _ ℝ).comp (ContinuousLinearMap.fst ℝ _ ℝ)))
        | 2 => (ContinuousLinearMap.snd ℝ _ ℝ).comp
            ((ContinuousLinearMap.fst ℝ _ ℝ).comp (ContinuousLinearMap.fst ℝ _ ℝ))
        | 3 => (ContinuousLinearMap.snd ℝ _ ℝ).comp (ContinuousLinearMap.fst ℝ _ ℝ)
        | 4 => ContinuousLinearMap.snd ℝ _ ℝ)
  have heq : (fun t : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
      vec5 t.1.1.1.1 t.1.1.1.2 t.1.1.2 t.1.2 t.2) = hL := by
    funext ⟨⟨⟨⟨x, y⟩, u⟩, z⟩, w⟩; ext i; fin_cases i <;> simp [vec5, hL]
  rw [heq]
  exact hL.contDiff (n := (⊤ : ℕ∞))

lemma contDiff_vec5_args {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f0 f1 f2 f3 f4 : E → ℝ} (h0 : ContDiff ℝ (⊤ : ℕ∞) f0) (h1 : ContDiff ℝ (⊤ : ℕ∞) f1)
    (h2 : ContDiff ℝ (⊤ : ℕ∞) f2) (h3 : ContDiff ℝ (⊤ : ℕ∞) f3) (h4 : ContDiff ℝ (⊤ : ℕ∞) f4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => vec5 (f0 p) (f1 p) (f2 p) (f3 p) (f4 p)) :=
  contDiff_vec5.comp ((((h0.prodMk h1).prodMk h2).prodMk h3).prodMk h4)

lemma avg5_const (c : ℝ) : avg5 (fun _ => c) = c := by
  simp [avg5]

lemma avg5_add {f g : Euc 5 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    avg5 (fun p => f p + g p) = avg5 f + avg5 g := by
  have hfw := contDiff_infty_intervalIntegral_01 (H := ((ℝ × ℝ) × ℝ) × ℝ)
    (F := fun p w => f (vec5 p.1.1.1 p.1.1.2 p.1.2 p.2 w)) (hf.comp contDiff_vec5)
  have hgw := contDiff_infty_intervalIntegral_01 (H := ((ℝ × ℝ) × ℝ) × ℝ)
    (F := fun p w => g (vec5 p.1.1.1 p.1.1.2 p.1.2 p.2 w)) (hg.comp contDiff_vec5)
  have hfz := contDiff_infty_intervalIntegral_01 (H := (ℝ × ℝ) × ℝ)
    (F := fun p z => ∫ w in (0 : ℝ)..1, f (vec5 p.1.1 p.1.2 p.2 z w)) hfw
  have hgz := contDiff_infty_intervalIntegral_01 (H := (ℝ × ℝ) × ℝ)
    (F := fun p z => ∫ w in (0 : ℝ)..1, g (vec5 p.1.1 p.1.2 p.2 z w)) hgw
  have hfu := contDiff_infty_intervalIntegral_01 (H := ℝ × ℝ)
    (F := fun p u => ∫ z in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, f (vec5 p.1 p.2 u z w)) hfz
  have hgu := contDiff_infty_intervalIntegral_01 (H := ℝ × ℝ)
    (F := fun p u => ∫ z in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, g (vec5 p.1 p.2 u z w)) hgz
  have hfy := contDiff_infty_intervalIntegral_01 (H := ℝ)
    (F := fun x y => ∫ u in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1,
      f (vec5 x y u z w)) hfu
  have hgy := contDiff_infty_intervalIntegral_01 (H := ℝ)
    (F := fun x y => ∫ u in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1,
      g (vec5 x y u z w)) hgu
  unfold avg5
  have s1 : ∀ x y u z, (∫ w in (0 : ℝ)..1, (f (vec5 x y u z w) + g (vec5 x y u z w))) =
      (∫ w in (0 : ℝ)..1, f (vec5 x y u z w)) + ∫ w in (0 : ℝ)..1, g (vec5 x y u z w) := by
    intro x y u z
    have hv : Continuous (fun w : ℝ => vec5 x y u z w) :=
      (contDiff_vec5_args contDiff_const contDiff_const contDiff_const
        contDiff_const contDiff_id).continuous
    exact intervalIntegral.integral_add
      ((hf.continuous.comp hv).intervalIntegrable 0 1)
      ((hg.continuous.comp hv).intervalIntegrable 0 1)
  have s2 : ∀ x y u, (∫ z in (0 : ℝ)..1, ((∫ w in (0 : ℝ)..1, f (vec5 x y u z w)) +
        ∫ w in (0 : ℝ)..1, g (vec5 x y u z w))) =
      (∫ z in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, f (vec5 x y u z w)) +
        ∫ z in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, g (vec5 x y u z w) := by
    intro x y u
    have hc1 : Continuous (fun z : ℝ => ∫ w in (0 : ℝ)..1, f (vec5 x y u z w)) :=
      hfw.continuous.comp ((continuous_const (y := ((x, y), u))).prodMk continuous_id)
    have hc2 : Continuous (fun z : ℝ => ∫ w in (0 : ℝ)..1, g (vec5 x y u z w)) :=
      hgw.continuous.comp ((continuous_const (y := ((x, y), u))).prodMk continuous_id)
    exact intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)
  have s3 : ∀ x y, (∫ u in (0 : ℝ)..1, ((∫ z in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, f (vec5 x y u z w)) +
        ∫ z in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, g (vec5 x y u z w))) =
      (∫ u in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, f (vec5 x y u z w)) +
        ∫ u in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, g (vec5 x y u z w) := by
    intro x y
    have hc1 : Continuous (fun u : ℝ => ∫ z in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, f (vec5 x y u z w)) :=
      hfz.continuous.comp ((continuous_const (y := (x, y))).prodMk continuous_id)
    have hc2 : Continuous (fun u : ℝ => ∫ z in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, g (vec5 x y u z w)) :=
      hgz.continuous.comp ((continuous_const (y := (x, y))).prodMk continuous_id)
    exact intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)
  have s4 : ∀ x, (∫ y in (0 : ℝ)..1, ((∫ u in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1,
        f (vec5 x y u z w)) +
        ∫ u in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1, g (vec5 x y u z w))) =
      (∫ y in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1,
        f (vec5 x y u z w)) +
        ∫ y in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1,
          g (vec5 x y u z w) := by
    intro x
    have hc1 : Continuous (fun y : ℝ => ∫ u in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1,
        f (vec5 x y u z w)) :=
      hfu.continuous.comp ((continuous_const (y := x)).prodMk continuous_id)
    have hc2 : Continuous (fun y : ℝ => ∫ u in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1,
        g (vec5 x y u z w)) :=
      hgu.continuous.comp ((continuous_const (y := x)).prodMk continuous_id)
    exact intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)
  simp_rw [s1, s2, s3, s4]
  exact intervalIntegral.integral_add
    (hfy.continuous.intervalIntegrable 0 1) (hgy.continuous.intervalIntegrable 0 1)

lemma avg5_smul (c : ℝ) (f : Euc 5 → ℝ) :
    avg5 (fun p => c * f p) = c * avg5 f := by
  simp [avg5, intervalIntegral.integral_const_mul]

lemma integral_deriv_01_of_eq {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (heq : g 1 = g 0) :
    ∫ t in (0 : ℝ)..1, deriv g t = 0 := by
  rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => hg.differentiable (by simp) t)
    ((hg.continuous_deriv (by simp)).intervalIntegrable 0 1), heq, sub_self]

lemma deriv_intervalIntegral_01 {G : ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry G)) (s : ℝ) :
    deriv (fun s' => ∫ t in (0 : ℝ)..1, G s' t) s =
      ∫ t in (0 : ℝ)..1, deriv (fun s' => G s' t) s := by
  have h := clm_fderiv_intervalIntegral_01 (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) hG s
  simpa [fderiv_apply_one_eq_deriv] using h

lemma avg5_partial_w_eq_zero {f : Euc 5 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hinv : ∀ (g : Γ5) (p : Euc 5), f (g • p) = f p) :
    avg5 (fun p => fderiv ℝ f p (vec5 0 0 0 0 1)) = 0 := by
  have hinner : ∀ x y u z,
      (∫ w in (0 : ℝ)..1, fderiv ℝ f (vec5 x y u z w) (vec5 0 0 0 0 1)) = 0 := by
    intro x y u z
    let g : ℝ → ℝ := fun w => f (vec5 x y u z w)
    have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
      hf.comp (contDiff_vec5_args contDiff_const contDiff_const contDiff_const
        contDiff_const contDiff_id)
    have hderiv : ∀ w, deriv g w = fderiv ℝ f (vec5 x y u z w) (vec5 0 0 0 0 1) := by
      intro w
      have h1 : HasDerivAt (fun w' : ℝ => vec5 x y u z w') (vec5 0 0 0 0 1) w := by
        have hlin : (fun w' : ℝ => vec5 x y u z w') =
            fun w' => vec5 x y u z 0 + w' • vec5 0 0 0 0 1 := by
          funext w'; ext i; fin_cases i <;> simp [vec5]
        rw [hlin]
        simpa using (hasDerivAt_const w (vec5 x y u z 0)).fun_add
          ((hasDerivAt_id' w).smul_const (vec5 0 0 0 0 1))
      exact (((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt w h1).deriv
    have hper : g 1 = g 0 := by
      have h1 : vec5 x y u z 1 = (⟨0, 0, 0, 0, 1⟩ : Γ5) • vec5 x y u z 0 := by
        ext i; fin_cases i <;> simp [HSMul.hSMul, SMul.smul, constΓ5, vec5]
      change f (vec5 x y u z 1) = f (vec5 x y u z 0)
      rw [h1, hinv]
    simp_rw [← hderiv]
    exact integral_deriv_01_of_eq hg hper
  simp [avg5, hinner]

lemma avg5_partial_z_eq_zero {f : Euc 5 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hinv : ∀ (g : Γ5) (p : Euc 5), f (g • p) = f p) :
    avg5 (fun p => fderiv ℝ f p (vec5 0 0 0 1 0)) = 0 := by
  have hinner : ∀ x y u, (∫ z in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1,
      fderiv ℝ f (vec5 x y u z w) (vec5 0 0 0 1 0)) = 0 := by
    intro x y u
    let G : ℝ → ℝ → ℝ := fun z w => f (vec5 x y u z w)
    have hG : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry G) :=
      hf.comp (contDiff_vec5_args contDiff_const contDiff_const contDiff_const
        contDiff_fst contDiff_snd)
    have hderiv : ∀ z w,
        deriv (fun z' => G z' w) z = fderiv ℝ f (vec5 x y u z w) (vec5 0 0 0 1 0) := by
      intro z w
      have h1 : HasDerivAt (fun z' : ℝ => vec5 x y u z' w) (vec5 0 0 0 1 0) z := by
        have hlin : (fun z' : ℝ => vec5 x y u z' w) =
            fun z' => vec5 x y u 0 w + z' • vec5 0 0 0 1 0 := by
          funext z'; ext i; fin_cases i <;> simp [vec5]
        rw [hlin]
        simpa using (hasDerivAt_const z (vec5 x y u 0 w)).fun_add
          ((hasDerivAt_id' z).smul_const (vec5 0 0 0 1 0))
      exact (((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt z h1).deriv
    have hstep : ∀ z, (∫ w in (0 : ℝ)..1, fderiv ℝ f (vec5 x y u z w) (vec5 0 0 0 1 0)) =
        deriv (fun z' => ∫ w in (0 : ℝ)..1, G z' w) z := by
      intro z
      simp_rw [← hderiv]
      exact (deriv_intervalIntegral_01 hG z).symm
    simp_rw [hstep]
    refine integral_deriv_01_of_eq (contDiff_infty_intervalIntegral_01 hG) ?_
    refine intervalIntegral.integral_congr fun w _ => ?_
    have h1 : vec5 x y u 1 w = (⟨0, 0, 0, 1, 0⟩ : Γ5) • vec5 x y u 0 w := by
      ext i; fin_cases i <;> simp [HSMul.hSMul, SMul.smul, constΓ5, vec5]
    change f (vec5 x y u 1 w) = f (vec5 x y u 0 w)
    rw [h1, hinv]
  simp [avg5, hinner]

lemma avg5_partial_u_eq_zero {f : Euc 5 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hinv : ∀ (g : Γ5) (p : Euc 5), f (g • p) = f p) :
    avg5 (fun p => fderiv ℝ f p (vec5 0 0 1 0 0)) = 0 := by
  have hinner : ∀ x y, (∫ u in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1,
      fderiv ℝ f (vec5 x y u z w) (vec5 0 0 1 0 0)) = 0 := by
    intro x y
    let G0 : (ℝ × ℝ) → ℝ → ℝ := fun p w => f (vec5 x y p.1 p.2 w)
    have hG0 : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry G0) :=
      hf.comp (contDiff_vec5_args contDiff_const contDiff_const
        (contDiff_fst.comp contDiff_fst) (contDiff_snd.comp contDiff_fst) contDiff_snd)
    let Gw : ℝ → ℝ → ℝ := fun u z => ∫ w in (0 : ℝ)..1, f (vec5 x y u z w)
    have hGw : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Gw) :=
      contDiff_infty_intervalIntegral_01 hG0
    have hstep1 : ∀ u z, (∫ w in (0 : ℝ)..1, fderiv ℝ f (vec5 x y u z w) (vec5 0 0 1 0 0)) =
        deriv (fun u' => Gw u' z) u := by
      intro u z
      let Gz : ℝ → ℝ → ℝ := fun u' w => f (vec5 x y u' z w)
      have hGz : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Gz) :=
        hf.comp (contDiff_vec5_args contDiff_const contDiff_const contDiff_fst
          contDiff_const contDiff_snd)
      have hd : ∀ w,
          deriv (fun u' => Gz u' w) u = fderiv ℝ f (vec5 x y u z w) (vec5 0 0 1 0 0) := by
        intro w
        have h1 : HasDerivAt (fun u' : ℝ => vec5 x y u' z w) (vec5 0 0 1 0 0) u := by
          have hlin : (fun u' : ℝ => vec5 x y u' z w) =
              fun u' => vec5 x y 0 z w + u' • vec5 0 0 1 0 0 := by
            funext u'; ext i; fin_cases i <;> simp [vec5]
          rw [hlin]
          simpa using (hasDerivAt_const u (vec5 x y 0 z w)).fun_add
            ((hasDerivAt_id' u).smul_const (vec5 0 0 1 0 0))
        exact (((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt u h1).deriv
      simp_rw [← hd]
      exact (deriv_intervalIntegral_01 hGz u).symm
    have hstep2 : ∀ u, (∫ z in (0 : ℝ)..1, deriv (fun u' => Gw u' z) u) =
        deriv (fun u' => ∫ z in (0 : ℝ)..1, Gw u' z) u := fun u =>
      (deriv_intervalIntegral_01 hGw u).symm
    simp_rw [hstep1, hstep2]
    refine integral_deriv_01_of_eq (contDiff_infty_intervalIntegral_01 hGw) ?_
    refine intervalIntegral.integral_congr fun z _ => intervalIntegral.integral_congr fun w _ => ?_
    have h1 : vec5 x y 1 z w = (⟨0, 0, 1, 0, 0⟩ : Γ5) • vec5 x y 0 z w := by
      ext i; fin_cases i <;> simp [HSMul.hSMul, SMul.smul, constΓ5, vec5]
    change f (vec5 x y 1 z w) = f (vec5 x y 0 z w)
    rw [h1, hinv]
  simp [avg5, hinner]

lemma avg5_partial_y_eq_zero {f : Euc 5 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hinv : ∀ (g : Γ5) (p : Euc 5), f (g • p) = f p) :
    avg5 (fun p => fderiv ℝ f p (vec5 0 1 0 0 0)) = 0 := by
  have hinner : ∀ x, (∫ y in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1,
      fderiv ℝ f (vec5 x y u z w) (vec5 0 1 0 0 0)) = 0 := by
    intro x
    let G0 : ((ℝ × ℝ) × ℝ) → ℝ → ℝ := fun p w => f (vec5 x p.1.1 p.1.2 p.2 w)
    have hG0 : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry G0) :=
      hf.comp (contDiff_vec5.comp
        ((((contDiff_const.prodMk (contDiff_fst.comp (contDiff_fst.comp contDiff_fst))).prodMk
          (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))).prodMk
          (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd))
    let Gw : (ℝ × ℝ) → ℝ → ℝ := fun p z => ∫ w in (0 : ℝ)..1, f (vec5 x p.1 p.2 z w)
    have hGw : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Gw) :=
      contDiff_infty_intervalIntegral_01 hG0
    let Gwz : ℝ → ℝ → ℝ := fun y u => ∫ z in (0 : ℝ)..1, Gw (y, u) z
    have hGwz : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Gwz) :=
      contDiff_infty_intervalIntegral_01 hGw
    have hstep1 : ∀ y u z, (∫ w in (0 : ℝ)..1, fderiv ℝ f (vec5 x y u z w) (vec5 0 1 0 0 0)) =
        deriv (fun y' => Gw (y', u) z) y := by
      intro y u z
      let Gy : ℝ → ℝ → ℝ := fun y' w => f (vec5 x y' u z w)
      have hGy : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Gy) :=
        hf.comp (contDiff_vec5.comp
          ((((contDiff_const.prodMk contDiff_fst).prodMk contDiff_const).prodMk
            contDiff_const).prodMk contDiff_snd))
      have hd : ∀ w,
          deriv (fun y' => Gy y' w) y = fderiv ℝ f (vec5 x y u z w) (vec5 0 1 0 0 0) := by
        intro w
        have h1 : HasDerivAt (fun y' : ℝ => vec5 x y' u z w) (vec5 0 1 0 0 0) y := by
          have hlin : (fun y' : ℝ => vec5 x y' u z w) =
              fun y' => vec5 x 0 u z w + y' • vec5 0 1 0 0 0 := by
            funext y'; ext i; fin_cases i <;> simp [vec5]
          rw [hlin]
          simpa using (hasDerivAt_const y (vec5 x 0 u z w)).fun_add
            ((hasDerivAt_id' y).smul_const (vec5 0 1 0 0 0))
        exact (((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt y h1).deriv
      simp_rw [← hd]
      exact (deriv_intervalIntegral_01 hGy y).symm
    have hstep2 : ∀ y u, (∫ z in (0 : ℝ)..1, deriv (fun y' => Gw (y', u) z) y) =
        deriv (fun y' => Gwz y' u) y := by
      intro y u
      let Gu : ℝ → ℝ → ℝ := fun y' z => Gw (y', u) z
      have hGu : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Gu) :=
        hGw.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
      exact (deriv_intervalIntegral_01 hGu y).symm
    have hstep3 : ∀ y, (∫ u in (0 : ℝ)..1, deriv (fun y' => Gwz y' u) y) =
        deriv (fun y' => ∫ u in (0 : ℝ)..1, Gwz y' u) y := fun y =>
      (deriv_intervalIntegral_01 hGwz y).symm
    simp_rw [hstep1, hstep2, hstep3]
    refine integral_deriv_01_of_eq (contDiff_infty_intervalIntegral_01 hGwz) ?_
    refine intervalIntegral.integral_congr fun u _ => intervalIntegral.integral_congr fun z _ => ?_
    have hshift_eq : ∀ w, f (vec5 x 1 u z w) = f (vec5 x 0 u z (w + (-u))) := by
      intro w
      have h1 : vec5 x 1 u z w = (⟨0, 1, 0, 0, 0⟩ : Γ5) • vec5 x 0 u z (w + (-u)) := by
        ext i; fin_cases i <;> (simp [HSMul.hSMul, SMul.smul, constΓ5, vec5]; try ring)
      rw [h1, hinv]
    change (∫ w in (0 : ℝ)..1, f (vec5 x 1 u z w)) = ∫ w in (0 : ℝ)..1, f (vec5 x 0 u z w)
    simp_rw [hshift_eq]
    refine intervalIntegral_periodic_shift
      (hf.continuous.comp
        (contDiff_vec5_args contDiff_const contDiff_const contDiff_const
          contDiff_const contDiff_id).continuous)
      (fun w => ?_) (-u)
    have h1 : vec5 x 0 u z (w + 1) = (⟨0, 0, 0, 0, 1⟩ : Γ5) • vec5 x 0 u z w := by
      ext i; fin_cases i <;> simp [HSMul.hSMul, SMul.smul, constΓ5, vec5]
    change f (vec5 x 0 u z (w + 1)) = f (vec5 x 0 u z w)
    rw [h1, hinv]
  simp [avg5, hinner]

lemma avg5_partial_x_eq_zero {f : Euc 5 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hinv : ∀ (g : Γ5) (p : Euc 5), f (g • p) = f p) :
    avg5 (fun p => fderiv ℝ f p (vec5 1 0 0 0 0)) = 0 := by
  let Gw : (((ℝ × ℝ) × ℝ) × ℝ) → ℝ :=
    fun p => ∫ w in (0 : ℝ)..1, f (vec5 p.1.1.1 p.1.1.2 p.1.2 p.2 w)
  have hGw : ContDiff ℝ (⊤ : ℕ∞) Gw :=
    contDiff_infty_intervalIntegral_01 (hf.comp contDiff_vec5)
  let Gwz : ((ℝ × ℝ) × ℝ) → ℝ := fun p => ∫ z in (0 : ℝ)..1, Gw (p, z)
  have hGwz : ContDiff ℝ (⊤ : ℕ∞) Gwz := contDiff_infty_intervalIntegral_01 hGw
  let Gwzu : (ℝ × ℝ) → ℝ := fun p => ∫ u in (0 : ℝ)..1, Gwz (p, u)
  have hGwzu : ContDiff ℝ (⊤ : ℕ∞) Gwzu := contDiff_infty_intervalIntegral_01 hGwz
  let Gwzuy : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..1, Gwzu (x, y)
  have hGwzuy : ContDiff ℝ (⊤ : ℕ∞) Gwzuy := contDiff_infty_intervalIntegral_01 hGwzu
  have hstep1 : ∀ x y u z, (∫ w in (0 : ℝ)..1, fderiv ℝ f (vec5 x y u z w) (vec5 1 0 0 0 0)) =
      deriv (fun x' => Gw (((x', y), u), z)) x := by
    intro x y u z
    let Gx : ℝ → ℝ → ℝ := fun x' w => f (vec5 x' y u z w)
    have hGx : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Gx) :=
      hf.comp (contDiff_vec5.comp
        ((((contDiff_fst.prodMk contDiff_const).prodMk contDiff_const).prodMk
          contDiff_const).prodMk contDiff_snd))
    have hd : ∀ w, deriv (fun x' => Gx x' w) x = fderiv ℝ f (vec5 x y u z w) (vec5 1 0 0 0 0) := by
      intro w
      have h1 : HasDerivAt (fun x' : ℝ => vec5 x' y u z w) (vec5 1 0 0 0 0) x := by
        have hlin : (fun x' : ℝ => vec5 x' y u z w) =
            fun x' => vec5 0 y u z w + x' • vec5 1 0 0 0 0 := by
          funext x'; ext i; fin_cases i <;> simp [vec5]
        rw [hlin]
        simpa using (hasDerivAt_const x (vec5 0 y u z w)).fun_add
          ((hasDerivAt_id' x).smul_const (vec5 1 0 0 0 0))
      exact (((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt x h1).deriv
    simp_rw [← hd]
    exact (deriv_intervalIntegral_01 hGx x).symm
  have hstep2 : ∀ x y u, (∫ z in (0 : ℝ)..1, deriv (fun x' => Gw (((x', y), u), z)) x) =
      deriv (fun x' => Gwz ((x', y), u)) x := by
    intro x y u
    let Gx : ℝ → ℝ → ℝ := fun x' z => Gw (((x', y), u), z)
    have hGx : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Gx) :=
      hGw.comp (((contDiff_fst.prodMk contDiff_const).prodMk contDiff_const).prodMk contDiff_snd)
    exact (deriv_intervalIntegral_01 hGx x).symm
  have hstep3 : ∀ x y, (∫ u in (0 : ℝ)..1, deriv (fun x' => Gwz ((x', y), u)) x) =
      deriv (fun x' => Gwzu (x', y)) x := by
    intro x y
    let Gx : ℝ → ℝ → ℝ := fun x' u => Gwz ((x', y), u)
    have hGx : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Gx) :=
      hGwz.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
    exact (deriv_intervalIntegral_01 hGx x).symm
  have hstep4 : ∀ x, (∫ y in (0 : ℝ)..1, deriv (fun x' => Gwzu (x', y)) x) = deriv Gwzuy x :=
    fun x => (deriv_intervalIntegral_01 (G := fun x' y => Gwzu (x', y)) hGwzu x).symm
  unfold avg5
  simp_rw [hstep1, hstep2, hstep3, hstep4]
  refine integral_deriv_01_of_eq hGwzuy ?_
  refine intervalIntegral.integral_congr fun y _ => intervalIntegral.integral_congr fun u _ => ?_
  have hshift_eq : ∀ z, Gw (((1, y), u), z) = Gw (((0, y), u), z + (-y)) := by
    intro z
    refine intervalIntegral.integral_congr fun w _ => ?_
    have h1 : vec5 1 y u z w = (⟨1, 0, 0, 0, 0⟩ : Γ5) • vec5 0 y u (z + (-y)) w := by
      ext i; fin_cases i <;> (simp [HSMul.hSMul, SMul.smul, constΓ5, vec5]; try ring)
    change f (vec5 1 y u z w) = f (vec5 0 y u (z + (-y)) w)
    rw [h1, hinv]
  change (∫ z in (0 : ℝ)..1, Gw (((1, y), u), z)) = ∫ z in (0 : ℝ)..1, Gw (((0, y), u), z)
  simp_rw [hshift_eq]
  refine intervalIntegral_periodic_shift
    (hGw.continuous.comp (continuous_const.prodMk continuous_id)) (fun z => ?_) (-y)
  refine intervalIntegral.integral_congr fun w _ => ?_
  have h1 : vec5 0 y u (z + 1) w = (⟨0, 0, 0, 1, 0⟩ : Γ5) • vec5 0 y u z w := by
    ext i; fin_cases i <;> simp [HSMul.hSMul, SMul.smul, constΓ5, vec5]
  change f (vec5 0 y u (z + 1) w) = f (vec5 0 y u z w)
  rw [h1, hinv]

lemma avg5_fderiv_Xvf5_eq_zero (j : Fin 5) {f : Euc 5 → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hinv : ∀ (g : Γ5) (p : Euc 5), f (g • p) = f p) :
    avg5 (fun p => fderiv ℝ f p (Xvf5 j p)) = 0 := by
  fin_cases j
  · exact avg5_partial_x_eq_zero hf hinv
  · have hsplit : (fun p : Euc 5 => fderiv ℝ f p (X1_5 p)) =
        fun p => fderiv ℝ f p (vec5 0 1 0 0 0) + p 0 * fderiv ℝ f p (vec5 0 0 0 1 0) := by
      funext p
      have hX : X1_5 p = vec5 0 1 0 0 0 + p 0 • vec5 0 0 0 1 0 := by
        ext i; fin_cases i <;> simp [X1_5, vec5]
      rw [hX, map_add, map_smul, smul_eq_mul]
    have hsm1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Euc 5 => fderiv ℝ f p (vec5 0 1 0 0 0)) :=
      ((ContinuousLinearMap.apply ℝ ℝ (vec5 0 1 0 0 0)).contDiff (n := (⊤ : ℕ∞))).comp
        (hf.fderiv_right (by norm_cast))
    have hsm2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Euc 5 => p 0 * fderiv ℝ f p (vec5 0 0 0 1 0)) :=
      ((EuclideanSpace.proj (0 : Fin 5) : Euc 5 →L[ℝ] ℝ).contDiff (n := (⊤ : ℕ∞))).mul
        (((ContinuousLinearMap.apply ℝ ℝ (vec5 0 0 0 1 0)).contDiff (n := (⊤ : ℕ∞))).comp
          (hf.fderiv_right (by norm_cast)))
    change avg5 (fun p => fderiv ℝ f p (X1_5 p)) = 0
    rw [hsplit, avg5_add hsm1 hsm2,
      avg5_partial_y_eq_zero hf hinv, zero_add]
    have hinner : ∀ x y u, (∫ z in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1,
        x * fderiv ℝ f (vec5 x y u z w) (vec5 0 0 0 1 0)) = 0 := by
      intro x y u
      simp_rw [intervalIntegral.integral_const_mul]
      have hz := avg5_partial_z_eq_zero hf hinv
      -- Directly compute the z-integral via FTC for fixed x, y, u
      let G : ℝ → ℝ → ℝ := fun z w => f (vec5 x y u z w)
      have hG : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry G) :=
        hf.comp (contDiff_vec5_args contDiff_const contDiff_const contDiff_const
          contDiff_fst contDiff_snd)
      have hd : ∀ z w,
          deriv (fun z' => G z' w) z = fderiv ℝ f (vec5 x y u z w) (vec5 0 0 0 1 0) := by
        intro z w
        have h1 : HasDerivAt (fun z' : ℝ => vec5 x y u z' w) (vec5 0 0 0 1 0) z := by
          have hlin : (fun z' : ℝ => vec5 x y u z' w) =
              fun z' => vec5 x y u 0 w + z' • vec5 0 0 0 1 0 := by
            funext z'; ext i; fin_cases i <;> simp [vec5]
          rw [hlin]
          simpa using (hasDerivAt_const z (vec5 x y u 0 w)).fun_add
            ((hasDerivAt_id' z).smul_const (vec5 0 0 0 1 0))
        exact (((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt z h1).deriv
      have hstep : ∀ z, (∫ w in (0 : ℝ)..1, fderiv ℝ f (vec5 x y u z w) (vec5 0 0 0 1 0)) =
          deriv (fun z' => ∫ w in (0 : ℝ)..1, G z' w) z := by
        intro z; simp_rw [← hd]; exact (deriv_intervalIntegral_01 hG z).symm
      simp_rw [hstep]
      have h0 : (∫ z in (0 : ℝ)..1, deriv (fun z' => ∫ w in (0 : ℝ)..1, G z' w) z) = 0 := by
        refine integral_deriv_01_of_eq (contDiff_infty_intervalIntegral_01 hG) ?_
        refine intervalIntegral.integral_congr fun w _ => ?_
        have h1 : vec5 x y u 1 w = (⟨0, 0, 0, 1, 0⟩ : Γ5) • vec5 x y u 0 w := by
          ext i; fin_cases i <;> simp [HSMul.hSMul, SMul.smul, constΓ5, vec5]
        change f (vec5 x y u 1 w) = f (vec5 x y u 0 w); rw [h1, hinv]
      rw [h0, mul_zero]
    simp only [avg5, vec5_0, hinner, intervalIntegral.integral_zero]
  · have hsplit : (fun p : Euc 5 => fderiv ℝ f p (X2_5 p)) =
        fun p => fderiv ℝ f p (vec5 0 0 1 0 0) + p 1 * fderiv ℝ f p (vec5 0 0 0 0 1) := by
      funext p
      have hX : X2_5 p = vec5 0 0 1 0 0 + p 1 • vec5 0 0 0 0 1 := by
        ext i; fin_cases i <;> simp [X2_5, vec5]
      rw [hX, map_add, map_smul, smul_eq_mul]
    have hsm1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Euc 5 => fderiv ℝ f p (vec5 0 0 1 0 0)) :=
      ((ContinuousLinearMap.apply ℝ ℝ (vec5 0 0 1 0 0)).contDiff (n := (⊤ : ℕ∞))).comp
        (hf.fderiv_right (by norm_cast))
    have hsm2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Euc 5 => p 1 * fderiv ℝ f p (vec5 0 0 0 0 1)) :=
      ((EuclideanSpace.proj (1 : Fin 5) : Euc 5 →L[ℝ] ℝ).contDiff (n := (⊤ : ℕ∞))).mul
        (((ContinuousLinearMap.apply ℝ ℝ (vec5 0 0 0 0 1)).contDiff (n := (⊤ : ℕ∞))).comp
          (hf.fderiv_right (by norm_cast)))
    change avg5 (fun p => fderiv ℝ f p (X2_5 p)) = 0
    rw [hsplit, avg5_add hsm1 hsm2,
      avg5_partial_u_eq_zero hf hinv, zero_add]
    have hinner : ∀ x y u z, (∫ w in (0 : ℝ)..1,
        y * fderiv ℝ f (vec5 x y u z w) (vec5 0 0 0 0 1)) = 0 := by
      intro x y u z
      rw [intervalIntegral.integral_const_mul]
      let g : ℝ → ℝ := fun w => f (vec5 x y u z w)
      have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
        hf.comp (contDiff_vec5_args contDiff_const contDiff_const contDiff_const
          contDiff_const contDiff_id)
      have hd : ∀ w, deriv g w = fderiv ℝ f (vec5 x y u z w) (vec5 0 0 0 0 1) := by
        intro w
        have h1 : HasDerivAt (fun w' : ℝ => vec5 x y u z w') (vec5 0 0 0 0 1) w := by
          have hlin : (fun w' : ℝ => vec5 x y u z w') =
              fun w' => vec5 x y u z 0 + w' • vec5 0 0 0 0 1 := by
            funext w'; ext i; fin_cases i <;> simp [vec5]
          rw [hlin]
          simpa using (hasDerivAt_const w (vec5 x y u z 0)).fun_add
            ((hasDerivAt_id' w).smul_const (vec5 0 0 0 0 1))
        exact (((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt w h1).deriv
      have hper : g 1 = g 0 := by
        have h1 : vec5 x y u z 1 = (⟨0, 0, 0, 0, 1⟩ : Γ5) • vec5 x y u z 0 := by
          ext i; fin_cases i <;> simp [HSMul.hSMul, SMul.smul, constΓ5, vec5]
        change f (vec5 x y u z 1) = f (vec5 x y u z 0); rw [h1, hinv]
      simp_rw [← hd]
      rw [integral_deriv_01_of_eq hg hper, mul_zero]
    simp only [avg5, vec5_1, hinner, intervalIntegral.integral_zero]
  · exact avg5_partial_z_eq_zero hf hinv
  · exact avg5_partial_w_eq_zero hf hinv

lemma contDiff_eval2_Xvf5 {β : Euc 5 → (Euc 5) [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : ContDiff ℝ (⊤ : ℕ∞) β) (a b : Fin 5) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Euc 5 => β p ![Xvf5 a p, Xvf5 b p]) := by
  have hB1 : IsBoundedBilinearMap ℝ
      (fun x : ((Euc 5) [⋀^Fin 2]→L[ℝ] ℝ) × Euc 5 => x.1.curryLeft x.2) :=
    { add_left := fun _ _ _ => rfl
      smul_left := fun _ _ _ => rfl
      add_right := fun f v₁ v₂ => map_add f.curryLeft v₁ v₂
      smul_right := fun c f v => map_smul f.curryLeft c v
      bound := ⟨1, zero_lt_one, fun f v => by
        have := f.curryLeft.le_opNorm v
        rw [ContinuousAlternatingMap.norm_curryLeft] at this
        simpa using this⟩ }
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Euc 5 => (β p).curryLeft (Xvf5 a p)) :=
    contDiff_bilin_comp hB1 hβ (contDiff_Xvf5 a)
  have h2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : Euc 5 => ((β p).curryLeft (Xvf5 a p)) (fun _ => Xvf5 b p)) :=
    contDiff_bilin_comp (isBoundedBilinearMap_eval1 5) h1 (contDiff_Xvf5 b)
  have heq : (fun p : Euc 5 => ((β p).curryLeft (Xvf5 a p)) (fun _ => Xvf5 b p)) =
      fun p => β p ![Xvf5 a p, Xvf5 b p] := by
    funext p
    change β p (Matrix.vecCons (Xvf5 a p) (fun _ => Xvf5 b p)) = β p ![Xvf5 a p, Xvf5 b p]
    congr 1; ext i; fin_cases i <;> rfl
  rwa [heq] at h2

lemma contDiff_eval3_Xvf5 {α : Euc 5 → (Euc 5) [⋀^Fin 3]→L[ℝ] ℝ}
    (hα : ContDiff ℝ (⊤ : ℕ∞) α) (a b c : Fin 5) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Euc 5 => α p ![Xvf5 a p, Xvf5 b p, Xvf5 c p]) := by
  have hB2 : IsBoundedBilinearMap ℝ
      (fun x : ((Euc 5) [⋀^Fin 3]→L[ℝ] ℝ) × Euc 5 => x.1.curryLeft x.2) :=
    { add_left := fun _ _ _ => rfl
      smul_left := fun _ _ _ => rfl
      add_right := fun f v₁ v₂ => map_add f.curryLeft v₁ v₂
      smul_right := fun c f v => map_smul f.curryLeft c v
      bound := ⟨1, zero_lt_one, fun f v => by
        have := f.curryLeft.le_opNorm v
        rw [ContinuousAlternatingMap.norm_curryLeft] at this
        simpa using this⟩ }
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Euc 5 => (α p).curryLeft (Xvf5 a p)) :=
    contDiff_bilin_comp hB2 hα (contDiff_Xvf5 a)
  have h2 := contDiff_eval2_Xvf5 h1 b c
  have heq : (fun p : Euc 5 => ((α p).curryLeft (Xvf5 a p)) ![Xvf5 b p, Xvf5 c p]) =
      fun p => α p ![Xvf5 a p, Xvf5 b p, Xvf5 c p] := rfl
  rwa [heq] at h2

lemma inv_eval2_Xvf5 {β : Euc 5 → (Euc 5) [⋀^Fin 2]→L[ℝ] ℝ}
    (hinv : IsLatticeInvForm Γ5 β) (a b : Fin 5) (g : Γ5) (p : Euc 5) :
    β (g • p) ![Xvf5 a (g • p), Xvf5 b (g • p)] = β p ![Xvf5 a p, Xvf5 b p] := by
  have h := congrArg (fun M => M ![Xvf5 a p, Xvf5 b p]) (hinv g p)
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, fderiv_smul_Γ5] at h
  have hvec : (⇑(linΓ5 g) ∘ ![Xvf5 a p, Xvf5 b p]) = ![Xvf5 a (g • p), Xvf5 b (g • p)] := by
    ext i; fin_cases i <;> simp [linΓ5_Xvf5]
  rwa [hvec] at h

lemma avg5_extDeriv_Xvf5 {β : Euc 5 → (Euc 5) [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : ContDiff ℝ (⊤ : ℕ∞) β) (hinv : IsLatticeInvForm Γ5 β) (a b c : Fin 5) :
    avg5 (fun p => extDeriv β p ![Xvf5 a p, Xvf5 b p, Xvf5 c p]) =
      -avg5 (fun p => β p ![VectorField.lieBracket ℝ (Xvf5 a) (Xvf5 b) p, Xvf5 c p]) +
        avg5 (fun p => β p ![VectorField.lieBracket ℝ (Xvf5 a) (Xvf5 c) p, Xvf5 b p]) -
        avg5 (fun p => β p ![VectorField.lieBracket ℝ (Xvf5 b) (Xvf5 c) p, Xvf5 a p]) := by
  let V : Fin 3 → Euc 5 → Euc 5 := ![Xvf5 a, Xvf5 b, Xvf5 c]
  have hV_diff : ∀ i : Fin 3, ∀ p : Euc 5, DifferentiableAt ℝ (V i) p := fun i p => by
    fin_cases i <;> exact (contDiff_Xvf5 _).differentiable (by simp) p
  have hstep : ∀ p : Euc 5,
      extDeriv β p ![Xvf5 a p, Xvf5 b p, Xvf5 c p] =
        (fderiv ℝ (fun x => β x ![Xvf5 b x, Xvf5 c x]) p (Xvf5 a p) +
          (-fderiv ℝ (fun x => β x ![Xvf5 a x, Xvf5 c x]) p (Xvf5 b p) +
            fderiv ℝ (fun x => β x ![Xvf5 a x, Xvf5 b x]) p (Xvf5 c p))) +
        (-β p ![VectorField.lieBracket ℝ (Xvf5 a) (Xvf5 b) p, Xvf5 c p] +
          (β p ![VectorField.lieBracket ℝ (Xvf5 a) (Xvf5 c) p, Xvf5 b p] +
            -β p ![VectorField.lieBracket ℝ (Xvf5 b) (Xvf5 c) p, Xvf5 a p])) := by
    intro p
    have hv := extDeriv_apply_vectorField (ω := β) (V := V) (x := p)
      (hβ.differentiable (by simp) p) (fun i => hV_diff i p)
    have hVeq : (fun i : Fin 3 => V i p) = ![Xvf5 a p, Xvf5 b p, Xvf5 c p] := by
      ext i; fin_cases i <;> rfl
    rw [hVeq] at hv
    rw [hv, Fin.sum_univ_three, Fin.sum_univ_two]
    have hI0 : (Finset.Ici (0 : Fin 2)) = {0, 1} := by decide
    have hI1 : (Finset.Ici (1 : Fin 2)) = {1} := by decide
    simp only [hI0, hI1, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Finset.sum_singleton,
      Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      Fin.val_two, even_two, Even.neg_pow, one_pow, V]
    have hr0 : ∀ x, Fin.removeNth (0 : Fin 3)
        (fun i => (![Xvf5 a, Xvf5 b, Xvf5 c] : Fin 3 → Euc 5 → Euc 5) i x) =
        ![Xvf5 b x, Xvf5 c x] := fun x => by ext i; fin_cases i <;> rfl
    have hr1 : ∀ x, Fin.removeNth (1 : Fin 3)
        (fun i => (![Xvf5 a, Xvf5 b, Xvf5 c] : Fin 3 → Euc 5 → Euc 5) i x) =
        ![Xvf5 a x, Xvf5 c x] := fun x => by ext i; fin_cases i <;> rfl
    have hr2 : ∀ x, Fin.removeNth (2 : Fin 3)
        (fun i => (![Xvf5 a, Xvf5 b, Xvf5 c] : Fin 3 → Euc 5 → Euc 5) i x) =
        ![Xvf5 a x, Xvf5 b x] := fun x => by ext i; fin_cases i <;> rfl
    have hbr00 : Matrix.vecCons (VectorField.lieBracket ℝ (Xvf5 a) (Xvf5 b) p)
        (Fin.removeNth (0 : Fin 2) (Fin.removeNth (0 : Fin 3) ![Xvf5 a p, Xvf5 b p, Xvf5 c p])) =
        ![VectorField.lieBracket ℝ (Xvf5 a) (Xvf5 b) p, Xvf5 c p] := by ext i; fin_cases i <;> rfl
    have hbr01 : Matrix.vecCons (VectorField.lieBracket ℝ (Xvf5 a) (Xvf5 c) p)
        (Fin.removeNth (1 : Fin 2) (Fin.removeNth (0 : Fin 3) ![Xvf5 a p, Xvf5 b p, Xvf5 c p])) =
        ![VectorField.lieBracket ℝ (Xvf5 a) (Xvf5 c) p, Xvf5 b p] := by ext i; fin_cases i <;> rfl
    have hbr11 : Matrix.vecCons (VectorField.lieBracket ℝ (Xvf5 b) (Xvf5 c) p)
        (Fin.removeNth (1 : Fin 2) (Fin.removeNth (1 : Fin 3) ![Xvf5 a p, Xvf5 b p, Xvf5 c p])) =
        ![VectorField.lieBracket ℝ (Xvf5 b) (Xvf5 c) p, Xvf5 a p] := by ext i; fin_cases i <;> rfl
    simp_rw [hr0, hr1, hr2]
    simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hbr00, hbr01, hbr11]
    ring
  have hsm_fd : ∀ i j k : Fin 5,
      ContDiff ℝ (⊤ : ℕ∞)
        (fun p : Euc 5 => fderiv ℝ (fun x => β x ![Xvf5 j x, Xvf5 k x]) p (Xvf5 i p)) := by
    intro i j k
    exact contDiff_bilin_comp isBoundedBilinearMap_apply
      ((contDiff_eval2_Xvf5 hβ j k).fderiv_right (by norm_cast)) (contDiff_Xvf5 i)
  have hsm_br : ∀ i j k : Fin 5,
      ContDiff ℝ (⊤ : ℕ∞)
        (fun p : Euc 5 => β p ![VectorField.lieBracket ℝ (Xvf5 i) (Xvf5 j) p, Xvf5 k p]) := by
    intro i j k
    have hbr_sm : ContDiff ℝ (⊤ : ℕ∞) (VectorField.lieBracket ℝ (Xvf5 i) (Xvf5 j)) :=
      (contDiff_bilin_comp isBoundedBilinearMap_apply
        ((contDiff_Xvf5 j).fderiv_right (by norm_cast)) (contDiff_Xvf5 i)).sub
        (contDiff_bilin_comp isBoundedBilinearMap_apply
          ((contDiff_Xvf5 i).fderiv_right (by norm_cast)) (contDiff_Xvf5 j))
    have hB1 : IsBoundedBilinearMap ℝ
        (fun x : ((Euc 5) [⋀^Fin 2]→L[ℝ] ℝ) × Euc 5 => x.1.curryLeft x.2) :=
      { add_left := fun _ _ _ => rfl
        smul_left := fun _ _ _ => rfl
        add_right := fun f v₁ v₂ => map_add f.curryLeft v₁ v₂
        smul_right := fun c f v => map_smul f.curryLeft c v
        bound := ⟨1, zero_lt_one, fun f v => by
          have := f.curryLeft.le_opNorm v
          rw [ContinuousAlternatingMap.norm_curryLeft] at this; simpa using this⟩ }
    have h1 := contDiff_bilin_comp hB1 hβ hbr_sm
    have h2 := contDiff_bilin_comp (isBoundedBilinearMap_eval1 5) h1 (contDiff_Xvf5 k)
    have heq : (fun p : Euc 5 => ((β p).curryLeft (VectorField.lieBracket ℝ (Xvf5 i) (Xvf5 j) p))
        (fun _ => Xvf5 k p)) =
        fun p => β p ![VectorField.lieBracket ℝ (Xvf5 i) (Xvf5 j) p, Xvf5 k p] := by
      funext p
      change β p (Matrix.vecCons _ (fun _ => Xvf5 k p)) = _
      congr 1; ext m; fin_cases m <;> rfl
    rwa [heq] at h2
  have hneg_avg : ∀ {h : Euc 5 → ℝ}, avg5 (fun p => -h p) = -avg5 h := fun {h} => by
    have := avg5_smul (-1) h; simpa using this
  simp_rw [hstep]
  rw [avg5_add ((hsm_fd a b c).add ((hsm_fd b a c).neg.add (hsm_fd c a b)))
      ((hsm_br a b c).neg.add ((hsm_br a c b).add (hsm_br b c a).neg)),
    avg5_add (hsm_fd a b c) ((hsm_fd b a c).neg.add (hsm_fd c a b)),
    avg5_add (hsm_fd b a c).neg (hsm_fd c a b),
    avg5_add (hsm_br a b c).neg ((hsm_br a c b).add (hsm_br b c a).neg),
    avg5_add (hsm_br a c b) (hsm_br b c a).neg,
    hneg_avg, hneg_avg, hneg_avg,
    avg5_fderiv_Xvf5_eq_zero a (contDiff_eval2_Xvf5 hβ b c) (inv_eval2_Xvf5 hinv b c),
    avg5_fderiv_Xvf5_eq_zero b (contDiff_eval2_Xvf5 hβ a c) (inv_eval2_Xvf5 hinv a c),
    avg5_fderiv_Xvf5_eq_zero c (contDiff_eval2_Xvf5 hβ a b) (inv_eval2_Xvf5 hinv a b)]
  ring

noncomputable def F5_eucl (m : Fin 4) (α : Euc 5 → (Euc 5) [⋀^Fin 3]→L[ℝ] ℝ) : ℝ :=
  match m with
  | 0 => avg5 (fun p => α p ![X0_5 p, X1_5 p, X3_5 p])
  | 1 => avg5 (fun p => α p ![X0_5 p, X2_5 p, X3_5 p])
  | 2 => avg5 (fun p => α p ![X0_5 p, X1_5 p, X4_5 p]) +
      avg5 (fun p => α p ![X1_5 p, X2_5 p, X3_5 p])
  | 3 => avg5 (fun p => α p ![X0_5 p, X2_5 p, X4_5 p])

noncomputable def F5 (m : Fin 4) (Ω : RawForm 5 Nil5 3) : ℝ :=
  F5_eucl m (pullbackForm (dM := 5) (dN := 5) q5 Ω)

lemma F5_eucl_extDeriv_eq_zero (m : Fin 4) {β : Euc 5 → (Euc 5) [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : ContDiff ℝ (⊤ : ℕ∞) β) (hinv : IsLatticeInvForm Γ5 β) :
    F5_eucl m (extDeriv β) = 0 := by
  fin_cases m
  · change avg5 (fun p => extDeriv β p ![Xvf5 0 p, Xvf5 1 p, Xvf5 3 p]) = 0
    rw [avg5_extDeriv_Xvf5 hβ hinv 0 1 3]
    have h1 : ∀ p, β p ![VectorField.lieBracket ℝ (Xvf5 0) (Xvf5 1) p, Xvf5 3 p] = 0 := fun p => by
      change β p ![VectorField.lieBracket ℝ X0_5 X1_5 p, X3_5 p] = 0
      rw [lieBracket_X0_X1]
      exact (β p).map_eq_zero_of_eq _ (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl (by decide)
    have h2 : ∀ p, β p ![VectorField.lieBracket ℝ (Xvf5 0) (Xvf5 3) p, Xvf5 1 p] = 0 := fun p => by
      change β p ![VectorField.lieBracket ℝ X0_5 X3_5 p, X1_5 p] = 0
      rw [lieBracket_X0_X3]
      exact (β p).map_coord_zero (0 : Fin 2) rfl
    have h3 : ∀ p, β p ![VectorField.lieBracket ℝ (Xvf5 1) (Xvf5 3) p, Xvf5 0 p] = 0 := fun p => by
      change β p ![VectorField.lieBracket ℝ X1_5 X3_5 p, X0_5 p] = 0
      rw [lieBracket_X1_X3]
      exact (β p).map_coord_zero (0 : Fin 2) rfl
    simp [h1, h2, h3, avg5_const]
  · change avg5 (fun p => extDeriv β p ![Xvf5 0 p, Xvf5 2 p, Xvf5 3 p]) = 0
    rw [avg5_extDeriv_Xvf5 hβ hinv 0 2 3]
    have h1 : ∀ p, β p ![VectorField.lieBracket ℝ (Xvf5 0) (Xvf5 2) p, Xvf5 3 p] = 0 := fun p => by
      change β p ![VectorField.lieBracket ℝ X0_5 X2_5 p, X3_5 p] = 0
      rw [lieBracket_X0_X2]; exact (β p).map_coord_zero (0 : Fin 2) rfl
    have h2 : ∀ p, β p ![VectorField.lieBracket ℝ (Xvf5 0) (Xvf5 3) p, Xvf5 2 p] = 0 := fun p => by
      change β p ![VectorField.lieBracket ℝ X0_5 X3_5 p, X2_5 p] = 0
      rw [lieBracket_X0_X3]; exact (β p).map_coord_zero (0 : Fin 2) rfl
    have h3 : ∀ p, β p ![VectorField.lieBracket ℝ (Xvf5 2) (Xvf5 3) p, Xvf5 0 p] = 0 := fun p => by
      change β p ![VectorField.lieBracket ℝ X2_5 X3_5 p, X0_5 p] = 0
      rw [lieBracket_X2_X3]; exact (β p).map_coord_zero (0 : Fin 2) rfl
    simp [h1, h2, h3, avg5_const]
  · change avg5 (fun p => extDeriv β p ![Xvf5 0 p, Xvf5 1 p, Xvf5 4 p]) +
      avg5 (fun p => extDeriv β p ![Xvf5 1 p, Xvf5 2 p, Xvf5 3 p]) = 0
    rw [avg5_extDeriv_Xvf5 hβ hinv 0 1 4, avg5_extDeriv_Xvf5 hβ hinv 1 2 3]
    have ha1 : ∀ p, β p ![VectorField.lieBracket ℝ (Xvf5 0) (Xvf5 1) p, Xvf5 4 p] =
        β p ![X3_5 p, X4_5 p] := fun p => by
      change β p ![VectorField.lieBracket ℝ X0_5 X1_5 p, X4_5 p] = _; rw [lieBracket_X0_X1]
    have ha2 : ∀ p, β p ![VectorField.lieBracket ℝ (Xvf5 0) (Xvf5 4) p, Xvf5 1 p] = 0 := fun p => by
      change β p ![VectorField.lieBracket ℝ X0_5 X4_5 p, X1_5 p] = 0
      rw [lieBracket_X0_X4]; exact (β p).map_coord_zero (0 : Fin 2) rfl
    have ha3 : ∀ p, β p ![VectorField.lieBracket ℝ (Xvf5 1) (Xvf5 4) p, Xvf5 0 p] = 0 := fun p => by
      change β p ![VectorField.lieBracket ℝ X1_5 X4_5 p, X0_5 p] = 0
      rw [lieBracket_X1_X4]; exact (β p).map_coord_zero (0 : Fin 2) rfl
    have hb1 : ∀ p, β p ![VectorField.lieBracket ℝ (Xvf5 1) (Xvf5 2) p, Xvf5 3 p] =
        -β p ![X3_5 p, X4_5 p] := fun p => by
      change β p ![VectorField.lieBracket ℝ X1_5 X2_5 p, X3_5 p] = _
      rw [lieBracket_X1_X2, alt2_swap]
    have hb2 : ∀ p, β p ![VectorField.lieBracket ℝ (Xvf5 1) (Xvf5 3) p, Xvf5 2 p] = 0 := fun p => by
      change β p ![VectorField.lieBracket ℝ X1_5 X3_5 p, X2_5 p] = 0
      rw [lieBracket_X1_X3]; exact (β p).map_coord_zero (0 : Fin 2) rfl
    have hb3 : ∀ p, β p ![VectorField.lieBracket ℝ (Xvf5 2) (Xvf5 3) p, Xvf5 1 p] = 0 := fun p => by
      change β p ![VectorField.lieBracket ℝ X2_5 X3_5 p, X1_5 p] = 0
      rw [lieBracket_X2_X3]; exact (β p).map_coord_zero (0 : Fin 2) rfl
    have hneg : avg5 (fun p => -β p ![X3_5 p, X4_5 p]) =
        -avg5 (fun p => β p ![X3_5 p, X4_5 p]) := by
      have := avg5_smul (-1) (fun p => β p ![X3_5 p, X4_5 p]); simpa using this
    simp only [ha1, ha2, ha3, hb1, hb2, hb3, hneg, avg5_const]
    ring
  · change avg5 (fun p => extDeriv β p ![Xvf5 0 p, Xvf5 2 p, Xvf5 4 p]) = 0
    rw [avg5_extDeriv_Xvf5 hβ hinv 0 2 4]
    have h1 : ∀ p, β p ![VectorField.lieBracket ℝ (Xvf5 0) (Xvf5 2) p, Xvf5 4 p] = 0 := fun p => by
      change β p ![VectorField.lieBracket ℝ X0_5 X2_5 p, X4_5 p] = 0
      rw [lieBracket_X0_X2]; exact (β p).map_coord_zero (0 : Fin 2) rfl
    have h2 : ∀ p, β p ![VectorField.lieBracket ℝ (Xvf5 0) (Xvf5 4) p, Xvf5 2 p] = 0 := fun p => by
      change β p ![VectorField.lieBracket ℝ X0_5 X4_5 p, X2_5 p] = 0
      rw [lieBracket_X0_X4]; exact (β p).map_coord_zero (0 : Fin 2) rfl
    have h3 : ∀ p, β p ![VectorField.lieBracket ℝ (Xvf5 2) (Xvf5 4) p, Xvf5 0 p] = 0 := fun p => by
      change β p ![VectorField.lieBracket ℝ X2_5 X4_5 p, X0_5 p] = 0
      rw [lieBracket_X2_X4]; exact (β p).map_coord_zero (0 : Fin 2) rfl
    simp [h1, h2, h3, avg5_const]

lemma F5_dForm_eq_zero (m : Fin 4) {η : RawForm 5 Nil5 2} (hη : IsSmoothForm η) :
    F5 m (dForm η) = 0 := by
  unfold F5
  rw [pullbackForm_lqMk_dForm hΓ5 η hη]
  exact F5_eucl_extDeriv_eq_zero m ((isSmoothForm_lq_iff hΓ5 η).mp hη)
    (pullbackForm_lqMk_inv hΓ5 η)

lemma F5_add (m : Fin 4) {ω₁ ω₂ : RawForm 5 Nil5 3}
    (h₁ : IsSmoothForm ω₁) (h₂ : IsSmoothForm ω₂) :
    F5 m (ω₁ + ω₂) = F5 m ω₁ + F5 m ω₂ := by
  have hc1 := (isSmoothForm_lq_iff hΓ5 ω₁).mp h₁
  have hc2 := (isSmoothForm_lq_iff hΓ5 ω₂).mp h₂
  have hpb : pullbackForm (dM := 5) (dN := 5) q5 (ω₁ + ω₂) =
      fun y => pullbackForm (dM := 5) (dN := 5) q5 ω₁ y +
        pullbackForm (dM := 5) (dN := 5) q5 ω₂ y := by funext y; ext v; rfl
  unfold F5
  rw [hpb]
  fin_cases m
  · dsimp only [F5_eucl]
    simp only [ContinuousAlternatingMap.add_apply]
    exact avg5_add (contDiff_eval3_Xvf5 hc1 0 1 3) (contDiff_eval3_Xvf5 hc2 0 1 3)
  · dsimp only [F5_eucl]
    simp only [ContinuousAlternatingMap.add_apply]
    exact avg5_add (contDiff_eval3_Xvf5 hc1 0 2 3) (contDiff_eval3_Xvf5 hc2 0 2 3)
  · dsimp only [F5_eucl]
    simp only [ContinuousAlternatingMap.add_apply]
    have h1 := avg5_add (contDiff_eval3_Xvf5 hc1 0 1 4) (contDiff_eval3_Xvf5 hc2 0 1 4)
    have h2 := avg5_add (contDiff_eval3_Xvf5 hc1 1 2 3) (contDiff_eval3_Xvf5 hc2 1 2 3)
    dsimp only [Xvf5] at h1 h2
    rw [h1, h2]
    ring
  · dsimp only [F5_eucl]
    simp only [ContinuousAlternatingMap.add_apply]
    exact avg5_add (contDiff_eval3_Xvf5 hc1 0 2 4) (contDiff_eval3_Xvf5 hc2 0 2 4)

lemma F5_smul (m : Fin 4) (c : ℝ) (ω : RawForm 5 Nil5 3) :
    F5 m (c • ω) = c * F5 m ω := by
  have hpb : pullbackForm (dM := 5) (dN := 5) q5 (c • ω) =
      fun y => c • pullbackForm (dM := 5) (dN := 5) q5 ω y := by funext y; ext v; rfl
  unfold F5
  rw [hpb]
  fin_cases m
  · dsimp only [F5_eucl]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    exact avg5_smul c _
  · dsimp only [F5_eucl]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    exact avg5_smul c _
  · dsimp only [F5_eucl]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [avg5_smul c _, avg5_smul c _]; ring
  · dsimp only [F5_eucl]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    exact avg5_smul c _

noncomputable def F5_closed : ClosedSubmodule 5 Nil5 3 →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x m := F5 m ((mem_closedSubmodule_iff x.val).mp x.2).choose
  map_add' x y := by
    funext m
    let ωx := ((mem_closedSubmodule_iff x.val).mp x.2).choose
    have hωx := ((mem_closedSubmodule_iff x.val).mp x.2).choose_spec
    let ωy := ((mem_closedSubmodule_iff y.val).mp y.2).choose
    have hωy := ((mem_closedSubmodule_iff y.val).mp y.2).choose_spec
    let ωxy := ((mem_closedSubmodule_iff (x + y).val).mp (x + y).2).choose
    have hωxy := ((mem_closedSubmodule_iff (x + y).val).mp (x + y).2).choose_spec
    have heq : ωxy = ωx + ωy := rawToFun_injective (by
      rw [← hωxy.2, Submodule.coe_add, hωx.2, hωy.2]; rfl)
    change F5 m ωxy = F5 m ωx + F5 m ωy
    rw [heq, F5_add m hωx.1.1 hωy.1.1]
  map_smul' c x := by
    funext m
    let ωx := ((mem_closedSubmodule_iff x.val).mp x.2).choose
    have hωx := ((mem_closedSubmodule_iff x.val).mp x.2).choose_spec
    let ωcx := ((mem_closedSubmodule_iff (c • x).val).mp (c • x).2).choose
    have hωcx := ((mem_closedSubmodule_iff (c • x).val).mp (c • x).2).choose_spec
    have heq : ωcx = c • ωx := rawToFun_injective (by
      rw [← hωcx.2, Submodule.coe_smul_of_tower, hωx.2]; rfl)
    change F5 m ωcx = c * F5 m ωx
    rw [heq, F5_smul m c ωx]

noncomputable def F5_dr : DeRham 5 Nil5 3 →ₗ[ℝ] (Fin 4 → ℝ) :=
  Submodule.liftQ (ExactSubmodule 5 Nil5 3) F5_closed (by
    intro x hx
    rw [LinearMap.mem_ker]
    funext m
    obtain ⟨η, hη, hx_eq⟩ := (mem_exactSubmodule_succ_iff x).mp hx
    let ωx := ((mem_closedSubmodule_iff x.val).mp x.2).choose
    have hωx := ((mem_closedSubmodule_iff x.val).mp x.2).choose_spec
    have heq : ωx = dForm η := rawToFun_injective (hωx.2.symm.trans hx_eq)
    change F5 m ωx = 0
    rw [heq, F5_dForm_eq_zero m hη])

lemma F5_dr_mk (Ω : RawForm 5 Nil5 3) (hΩ : IsClosedForm Ω) (m : Fin 4) :
    F5_dr (drMk Ω hΩ) m = F5 m Ω := by
  have hmem : rawToFun Ω ∈ ClosedSubmodule 5 Nil5 3 := Submodule.subset_span ⟨Ω, hΩ, rfl⟩
  change F5 m ((mem_closedSubmodule_iff (rawToFun Ω)).mp hmem).choose = F5 m Ω
  have heq : ((mem_closedSubmodule_iff (rawToFun Ω)).mp hmem).choose = Ω :=
    rawToFun_injective (((mem_closedSubmodule_iff (rawToFun Ω)).mp hmem).choose_spec.2.symm)
  rw [heq]

/-! ### Explicit Closed Forms `a4` on `Nil4` and `Ω5 0..3` on `Nil5` -/

noncomputable def a4 : RawForm 4 Nil4 1 := descForm (G := Γ4) dx4

lemma isInv_dx4 : IsLatticeInvForm Γ4 dx4 := by
  intro g y; ext v
  simp [dx4, ContinuousAlternatingMap.compContinuousLinearMap_apply, fderiv_smul_Γ4]

lemma isClosed_a4 : IsClosedForm a4 := by
  have hpb : pullbackForm (dM := 4) (dN := 4) q4 a4 = dx4 :=
    pullbackForm_descForm hΓ4 isInv_dx4
  have hsm : IsSmoothForm a4 := by
    rw [isSmoothForm_lq_iff hΓ4, hpb]
    exact contDiff_const (c := coord1 4 0)
  refine ⟨hsm, ?_⟩
  rw [← descForm_pullbackForm hΓ4 (dForm a4), pullbackForm_lqMk_dForm hΓ4 a4 hsm, hpb]
  have hd : extDeriv dx4 = 0 := by
    funext p
    change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (fun _ => coord1 4 0) p) = 0
    rw [fderiv_const_apply (c := coord1 4 0)]
    ext v; simp [alternatizeUncurryFin_apply]
  rw [hd]; rfl

lemma pullback_q5_π54_a4 :
    pullbackForm (dM := 5) (dN := 5) q5 (pullbackForm (dM := 5) (dN := 4) π54 a4) = α0_5 := by
  rw [pullbackForm_q5_π54 a4]
  unfold a4
  rw [pullbackForm_descForm hΓ4 isInv_dx4]
  funext y; ext v
  simp [dx4, α0_5, proj54]

lemma isInv_α0_5 : IsLatticeInvForm Γ5 α0_5 := by
  intro g y; ext v; simp [α0_5, fderiv_smul_Γ5]
lemma isInv_α1_5 : IsLatticeInvForm Γ5 α1_5 := by
  intro g y; ext v; simp [α1_5, fderiv_smul_Γ5]
lemma isInv_α2_5 : IsLatticeInvForm Γ5 α2_5 := by
  intro g y; ext v; simp [α2_5, fderiv_smul_Γ5]
lemma isInv_α3_5 : IsLatticeInvForm Γ5 α3_5 := by
  intro g y; ext v
  simp only [α3_5, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
    coord1_apply, fderiv_smul_Γ5, Function.comp_apply, linΓ5_apply_3, linΓ5_apply_1, smul_eq_mul]
  change (v 0 3 + (g.m0 : ℝ) * v 0 1) - (y 0 + (g.m0 : ℝ)) * v 0 1 = v 0 3 - y 0 * v 0 1
  ring

lemma contDiff_α3_5 : ContDiff ℝ (⊤ : ℕ∞) α3_5 := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Euc 5 => p 0) :=
    (EuclideanSpace.proj (0 : Fin 5) : Euc 5 →L[ℝ] ℝ).contDiff (n := (⊤ : ℕ∞))
  exact (contDiff_const (c := coord1 5 3)).sub (h0.smul (contDiff_const (c := coord1 5 1)))

noncomputable def Ω5_eucl : Fin 4 → Euc 5 → (Euc 5) [⋀^Fin 2]→L[ℝ] ℝ
  | 0 => fun p => wedgeCALM (α1_5 p) (α3_5 p)
  | 1 => fun p => wedgeCALM (α0_5 p) (α4_5 p) - wedgeCALM (α2_5 p) (α3_5 p)
  | 2 => fun p => wedgeCALM (α1_5 p) (α4_5 p)
  | 3 => fun p => wedgeCALM (α2_5 p) (α4_5 p)

noncomputable def Ω5 (j : Fin 4) : RawForm 5 Nil5 2 := descForm (G := Γ5) (Ω5_eucl j)

lemma isInv_Ω5_eucl (j : Fin 4) : IsLatticeInvForm Γ5 (Ω5_eucl j) := by
  intro g y
  fin_cases j
  · dsimp only [Ω5_eucl]; rw [wedgeCALM_compCLM, isInv_α1_5, isInv_α3_5]
  · dsimp only [Ω5_eucl]
    ext v
    change (wedgeCALM (α0_5 (g • y)) (α4_5 (g • y))).compContinuousLinearMap
        (fderiv ℝ (fun z : Euc 5 => g • z) y) v -
      (wedgeCALM (α2_5 (g • y)) (α3_5 (g • y))).compContinuousLinearMap
        (fderiv ℝ (fun z : Euc 5 => g • z) y) v = _
    rw [wedgeCALM_compCLM, wedgeCALM_compCLM, isInv_α0_5, isInv_α4_5, isInv_α2_5, isInv_α3_5]; rfl
  · dsimp only [Ω5_eucl]; rw [wedgeCALM_compCLM, isInv_α1_5, isInv_α4_5]
  · dsimp only [Ω5_eucl]; rw [wedgeCALM_compCLM, isInv_α2_5, isInv_α4_5]

lemma contDiff_Ω5_eucl (j : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (Ω5_eucl j) := by
  fin_cases j
  · exact contDiff_wedgeCALM (contDiff_const (c := coord1 5 1)) contDiff_α3_5
  · exact (contDiff_wedgeCALM (contDiff_const (c := coord1 5 0)) contDiff_α4_5).sub
      (contDiff_wedgeCALM (contDiff_const (c := coord1 5 2)) contDiff_α3_5)
  · exact contDiff_wedgeCALM (contDiff_const (c := coord1 5 1)) contDiff_α4_5
  · exact contDiff_wedgeCALM (contDiff_const (c := coord1 5 2)) contDiff_α4_5

lemma Ω5_eucl_0_const : Ω5_eucl 0 = fun _ => wedgeCALM (coord1 5 1) (coord1 5 3) := by
  funext p; ext v
  simp only [Ω5_eucl, wedgeCALM_1_1, α1_5, α3_5, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, coord1_apply, smul_eq_mul]
  ring

lemma Ω5_eucl_3_const : Ω5_eucl 3 = fun _ => wedgeCALM (coord1 5 2) (coord1 5 4) := by
  funext p; ext v
  simp only [Ω5_eucl, wedgeCALM_1_1, α2_5, α4_5, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, coord1_apply, smul_eq_mul]
  ring

lemma Ω5_eucl_2_const : Ω5_eucl 2 = fun p => wedgeCALM (coord1 5 1) (coord1 5 4) -
    p 1 • wedgeCALM (coord1 5 1) (coord1 5 2) := by
  funext p; ext v
  simp only [Ω5_eucl, wedgeCALM_1_1, α1_5, α4_5, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, coord1_apply, smul_eq_mul]
  ring

lemma Ω5_eucl_1_expand : Ω5_eucl 1 = fun p =>
    (wedgeCALM (coord1 5 0) (coord1 5 4) - wedgeCALM (coord1 5 2) (coord1 5 3)) +
      (p 0 • wedgeCALM (coord1 5 2) (coord1 5 1) - p 1 • wedgeCALM (coord1 5 0) (coord1 5 2)) := by
  funext p; ext v
  simp only [Ω5_eucl, wedgeCALM_1_1, α0_5, α4_5, α2_5, α3_5,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, coord1_apply, smul_eq_mul]
  ring

lemma extDeriv_coord_smul_const {d k : ℕ} (i : Fin d) (C : (Euc d) [⋀^Fin k]→L[ℝ] ℝ) (p : Euc d)
    (v : Fin (k + 1) → Euc d) :
    extDeriv (fun x : Euc d => x i • C) p v =
      ∑ r : Fin (k + 1), (-1 : ℤ) ^ (r : ℕ) • (v r i * C (r.removeNth v)) := by
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun x : Euc d => x i • C) :=
    ((EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).contDiff (n := (⊤ : ℕ∞))).smul contDiff_const
  rw [extDeriv_apply (hsm.differentiable (by simp) p)]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  have heq : (fun x : Euc d => (x i • C) (r.removeNth v)) =
      C (r.removeNth v) • ⇑(EuclideanSpace.proj i : Euc d →L[ℝ] ℝ) := by
    funext x; simp [smul_eq_mul, mul_comm]
  rw [heq]
  have hp : HasFDerivAt (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ)
      (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ) p := ContinuousLinearMap.hasFDerivAt _
  rw [(hp.const_smul (C (r.removeNth v))).fderiv]
  change C (r.removeNth v) * v r i = v r i * C (r.removeNth v)
  ring

lemma contDiff_fun_smul {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ} {g : E → F}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => f x • g x) := hf.smul hg

lemma contDiff_const_smul {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) {g : E → F}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => c • g x) := (contDiff_const (c := c)).smul hg

lemma extDeriv_const {d k : ℕ} (C : (Euc d) [⋀^Fin k]→L[ℝ] ℝ) (p : Euc d) :
    extDeriv (fun _ : Euc d => C) p = 0 := by
  change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (fun _ : Euc d => C) p) = 0
  rw [fderiv_const_apply]; ext v; simp [alternatizeUncurryFin_apply]

lemma extDeriv_fun_add {d k : ℕ} {ω₁ ω₂ : Euc d → (Euc d) [⋀^Fin k]→L[ℝ] ℝ} {p : Euc d}
    (h₁ : DifferentiableAt ℝ ω₁ p) (h₂ : DifferentiableAt ℝ ω₂ p) :
    extDeriv (fun x => ω₁ x + ω₂ x) p = extDeriv ω₁ p + extDeriv ω₂ p :=
  extDeriv_add h₁ h₂

lemma extDeriv_fun_const_smul {d k : ℕ} (c : ℝ) (ω : Euc d → (Euc d) [⋀^Fin k]→L[ℝ] ℝ) :
    extDeriv (fun x => c • ω x) = fun x => c • extDeriv ω x :=
  funext fun _ => extDeriv_fun_smul c ω

lemma extDeriv_fun_sub {d k : ℕ} {ω₁ ω₂ : Euc d → (Euc d) [⋀^Fin k]→L[ℝ] ℝ} {p : Euc d}
    (h₁ : DifferentiableAt ℝ ω₁ p) (h₂ : DifferentiableAt ℝ ω₂ p) :
    extDeriv (fun x => ω₁ x - ω₂ x) p = extDeriv ω₁ p - extDeriv ω₂ p := by
  have heq : (fun x => ω₁ x - ω₂ x) = fun x => ω₁ x + (-1 : ℝ) • ω₂ x := by
    funext x; rw [sub_eq_add_neg, ← neg_one_smul ℝ (ω₂ x)]
  have h2' : DifferentiableAt ℝ (fun x => (-1 : ℝ) • ω₂ x) p := h₂.const_smul (-1 : ℝ)
  rw [heq, extDeriv_fun_add h₁ h2', extDeriv_fun_const_smul (-1 : ℝ)]
  dsimp only
  rw [neg_one_smul ℝ (extDeriv ω₂ p), ← sub_eq_add_neg]

lemma extDeriv_Ω5_eucl (j : Fin 4) : extDeriv (Ω5_eucl j) = 0 := by
  fin_cases j
  · change extDeriv (Ω5_eucl 0) = 0; rw [Ω5_eucl_0_const]; funext p
    exact extDeriv_const _ p
  · change extDeriv (Ω5_eucl 1) = 0; rw [Ω5_eucl_1_expand]; funext p; ext v
    have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Euc 5 =>
        wedgeCALM (coord1 5 0) (coord1 5 4) - wedgeCALM (coord1 5 2) (coord1 5 3)) := contDiff_const
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Euc 5 =>
        x 0 • wedgeCALM (coord1 5 2) (coord1 5 1)) :=
      contDiff_fun_smul
        ((EuclideanSpace.proj (0 : Fin 5) : Euc 5 →L[ℝ] ℝ).contDiff (n := (⊤ : ℕ∞)))
        (contDiff_const (c := wedgeCALM (coord1 5 2) (coord1 5 1)))
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Euc 5 =>
        x 1 • wedgeCALM (coord1 5 0) (coord1 5 2)) :=
      contDiff_fun_smul
        ((EuclideanSpace.proj (1 : Fin 5) : Euc 5 →L[ℝ] ℝ).contDiff (n := (⊤ : ℕ∞)))
        (contDiff_const (c := wedgeCALM (coord1 5 0) (coord1 5 2)))
    rw [extDeriv_fun_add (h0.differentiable (by simp) p) ((h1.sub h2).differentiable (by simp) p),
      extDeriv_fun_sub (h1.differentiable (by simp) p) (h2.differentiable (by simp) p),
      extDeriv_const, zero_add]
    have hz0 : (0 : Euc 5 → (Euc 5) [⋀^Fin 3]→L[ℝ] ℝ) p v = 0 := rfl
    rw [ContinuousAlternatingMap.sub_apply, extDeriv_coord_smul_const, extDeriv_coord_smul_const,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      Fin.val_two, even_two, Even.neg_pow, one_pow, wedgeCALM_1_1, coord1_apply, hz0]
    have hr0 : Fin.removeNth (0 : Fin 3) v = ![v 1, v 2] := by ext i; fin_cases i <;> rfl
    have hr1 : Fin.removeNth (1 : Fin 3) v = ![v 0, v 2] := by ext i; fin_cases i <;> rfl
    have hr2 : Fin.removeNth (2 : Fin 3) v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hr0, hr1, hr2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · change extDeriv (Ω5_eucl 2) = 0; rw [Ω5_eucl_2_const]; funext p; ext v
    have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Euc 5 =>
        wedgeCALM (coord1 5 1) (coord1 5 4)) := contDiff_const
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Euc 5 =>
        x 1 • wedgeCALM (coord1 5 1) (coord1 5 2)) :=
      contDiff_fun_smul
        ((EuclideanSpace.proj (1 : Fin 5) : Euc 5 →L[ℝ] ℝ).contDiff (n := (⊤ : ℕ∞)))
        (contDiff_const (c := wedgeCALM (coord1 5 1) (coord1 5 2)))
    rw [extDeriv_fun_sub (h0.differentiable (by simp) p) (h1.differentiable (by simp) p),
      extDeriv_const, zero_sub]
    have hz0 : (0 : Euc 5 → (Euc 5) [⋀^Fin 3]→L[ℝ] ℝ) p v = 0 := rfl
    rw [ContinuousAlternatingMap.neg_apply, extDeriv_coord_smul_const, Fin.sum_univ_three]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      Fin.val_two, even_two, Even.neg_pow, one_pow, wedgeCALM_1_1, coord1_apply, hz0]
    have hr0 : Fin.removeNth (0 : Fin 3) v = ![v 1, v 2] := by ext i; fin_cases i <;> rfl
    have hr1 : Fin.removeNth (1 : Fin 3) v = ![v 0, v 2] := by ext i; fin_cases i <;> rfl
    have hr2 : Fin.removeNth (2 : Fin 3) v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hr0, hr1, hr2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · change extDeriv (Ω5_eucl 3) = 0; rw [Ω5_eucl_3_const]; funext p
    exact extDeriv_const _ p

lemma isClosed_Ω5 (j : Fin 4) : IsClosedForm (Ω5 j) := by
  have hpb : pullbackForm (dM := 5) (dN := 5) q5 (Ω5 j) = Ω5_eucl j :=
    pullbackForm_descForm hΓ5 (isInv_Ω5_eucl j)
  have hsm : IsSmoothForm (Ω5 j) := by
    rw [isSmoothForm_lq_iff hΓ5, hpb]; exact contDiff_Ω5_eucl j
  refine ⟨hsm, ?_⟩
  rw [← descForm_pullbackForm hΓ5 (dForm (Ω5 j)), pullbackForm_lqMk_dForm hΓ5 (Ω5 j) hsm, hpb,
    extDeriv_Ω5_eucl j]; rfl

lemma isClosed_a4_wedge_Ω5 (j : Fin 4) :
    IsClosedForm (wedgeForm (pullbackForm (dM := 5) (dN := 4) π54 a4) (Ω5 j)) := by
  let W := wedgeForm (pullbackForm (dM := 5) (dN := 4) π54 a4) (Ω5 j)
  have hpb : pullbackForm (dM := 5) (dN := 5) q5 W =
      fun p => wedgeCALM (α0_5 p) (Ω5_eucl j p) := by
    rw [pullbackForm_lqMk_wedgeForm hΓ5, pullback_q5_π54_a4]
    unfold Ω5
    rw [pullbackForm_descForm hΓ5 (isInv_Ω5_eucl j)]
  have hsm : IsSmoothForm W := by
    rw [isSmoothForm_lq_iff hΓ5, hpb]
    exact contDiff_wedgeCALM (contDiff_const (c := coord1 5 0)) (contDiff_Ω5_eucl j)
  refine ⟨hsm, ?_⟩
  rw [← descForm_pullbackForm hΓ5 (dForm W), pullbackForm_lqMk_dForm hΓ5 W hsm, hpb]
  have hd : extDeriv (fun p => wedgeCALM (α0_5 p) (Ω5_eucl j p)) = 0 := by
    fin_cases j
    · change extDeriv (fun p => wedgeCALM (α0_5 p) (Ω5_eucl 0 p)) = 0
      have hc : (fun p => wedgeCALM (α0_5 p) (Ω5_eucl 0 p)) =
          fun _ => wedgeCALM (coord1 5 0) (wedgeCALM (coord1 5 1) (coord1 5 3)) := by
        rw [Ω5_eucl_0_const]; rfl
      rw [hc]; funext p; exact extDeriv_const _ p
    · change extDeriv (fun p => wedgeCALM (α0_5 p) (Ω5_eucl 1 p)) = 0
      have hexp : (fun p => wedgeCALM (α0_5 p) (Ω5_eucl 1 p)) =
          (fun _ => -wedgeCALM (coord1 5 0) (wedgeCALM (coord1 5 2) (coord1 5 3))) +
            (fun p => p 0 • wedgeCALM (coord1 5 0) (wedgeCALM (coord1 5 2) (coord1 5 1))) := by
        funext p; ext v
        rw [Ω5_eucl_1_expand]
        simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply,
          ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply,
          ContinuousAlternatingMap.sub_apply, wedgeCALM_1_2, wedgeCALM_1_1, α0_5, coord1_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hexp]; funext p; ext v
      have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Euc 5 =>
          -wedgeCALM (coord1 5 0) (wedgeCALM (coord1 5 2) (coord1 5 3))) := contDiff_const
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Euc 5 =>
          x 0 • wedgeCALM (coord1 5 0) (wedgeCALM (coord1 5 2) (coord1 5 1))) :=
        contDiff_fun_smul
          ((EuclideanSpace.proj (0 : Fin 5) : Euc 5 →L[ℝ] ℝ).contDiff (n := (⊤ : ℕ∞)))
          (contDiff_const (c := wedgeCALM (coord1 5 0) (wedgeCALM (coord1 5 2) (coord1 5 1))))
      rw [extDeriv_add (h0.differentiable (by simp) p) (h1.differentiable (by simp) p),
        extDeriv_const, zero_add, extDeriv_coord_smul_const, Fin.sum_univ_four]
      have h3val : ((3 : Fin 4) : ℕ) = 3 := rfl
      have h3pow : (-1 : ℤ) ^ (3 : ℕ) = -1 := by decide
      have hz0 : (0 : Euc 5 → (Euc 5) [⋀^Fin 4]→L[ℝ] ℝ) p v = 0 := rfl
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
        Fin.val_two, even_two, Even.neg_pow, one_pow, h3val, h3pow,
        wedgeCALM_1_2, wedgeCALM_1_1, coord1_apply, hz0]
      have hr0 : Fin.removeNth (0 : Fin 4) v = ![v 1, v 2, v 3] := by ext i; fin_cases i <;> rfl
      have hr1 : Fin.removeNth (1 : Fin 4) v = ![v 0, v 2, v 3] := by ext i; fin_cases i <;> rfl
      have hr2 : Fin.removeNth (2 : Fin 4) v = ![v 0, v 1, v 3] := by ext i; fin_cases i <;> rfl
      have hr3 : Fin.removeNth (3 : Fin 4) v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
      rw [hr0, hr1, hr2, hr3]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    · change extDeriv (fun p => wedgeCALM (α0_5 p) (Ω5_eucl 2 p)) = 0
      have hexp : (fun p => wedgeCALM (α0_5 p) (Ω5_eucl 2 p)) =
          fun p => wedgeCALM (coord1 5 0) (wedgeCALM (coord1 5 1) (coord1 5 4)) -
            p 1 • wedgeCALM (coord1 5 0) (wedgeCALM (coord1 5 1) (coord1 5 2)) := by
        funext p; ext v
        rw [Ω5_eucl_2_const]
        simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
          wedgeCALM_1_2, wedgeCALM_1_1, α0_5, coord1_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hexp]; funext p; ext v
      have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Euc 5 =>
          wedgeCALM (coord1 5 0) (wedgeCALM (coord1 5 1) (coord1 5 4))) := contDiff_const
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Euc 5 =>
          x 1 • wedgeCALM (coord1 5 0) (wedgeCALM (coord1 5 1) (coord1 5 2))) :=
        contDiff_fun_smul
          ((EuclideanSpace.proj (1 : Fin 5) : Euc 5 →L[ℝ] ℝ).contDiff (n := (⊤ : ℕ∞)))
          (contDiff_const (c := wedgeCALM (coord1 5 0) (wedgeCALM (coord1 5 1) (coord1 5 2))))
      rw [extDeriv_fun_sub (h0.differentiable (by simp) p) (h1.differentiable (by simp) p),
        extDeriv_const, zero_sub,
        ContinuousAlternatingMap.neg_apply, extDeriv_coord_smul_const, Fin.sum_univ_four]
      have h3val : ((3 : Fin 4) : ℕ) = 3 := rfl
      have h3pow : (-1 : ℤ) ^ (3 : ℕ) = -1 := by decide
      have hz0 : (0 : Euc 5 → (Euc 5) [⋀^Fin 4]→L[ℝ] ℝ) p v = 0 := rfl
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
        Fin.val_two, even_two, Even.neg_pow, one_pow, h3val, h3pow,
        wedgeCALM_1_2, wedgeCALM_1_1, coord1_apply, hz0]
      have hr0 : Fin.removeNth (0 : Fin 4) v = ![v 1, v 2, v 3] := by ext i; fin_cases i <;> rfl
      have hr1 : Fin.removeNth (1 : Fin 4) v = ![v 0, v 2, v 3] := by ext i; fin_cases i <;> rfl
      have hr2 : Fin.removeNth (2 : Fin 4) v = ![v 0, v 1, v 3] := by ext i; fin_cases i <;> rfl
      have hr3 : Fin.removeNth (3 : Fin 4) v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
      rw [hr0, hr1, hr2, hr3]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    · change extDeriv (fun p => wedgeCALM (α0_5 p) (Ω5_eucl 3 p)) = 0
      have hc : (fun p => wedgeCALM (α0_5 p) (Ω5_eucl 3 p)) =
          fun _ => wedgeCALM (coord1 5 0) (wedgeCALM (coord1 5 2) (coord1 5 4)) := by
        rw [Ω5_eucl_3_const]; rfl
      rw [hc]; funext p; exact extDeriv_const _ p
  rw [hd]; rfl

lemma F5_dr_a4_Ω5 (j m : Fin 4) :
    F5_dr (drMk (wedgeForm (pullbackForm (dM := 5) (dN := 4) π54 a4) (Ω5 j))
      (isClosed_a4_wedge_Ω5 j)) m =
      if m = j then (if j = 1 then -1 else 1) else 0 := by
  rw [F5_dr_mk]
  unfold F5
  rw [pullbackForm_lqMk_wedgeForm hΓ5, pullback_q5_π54_a4]
  unfold Ω5
  rw [pullbackForm_descForm hΓ5 (isInv_Ω5_eucl j)]
  fin_cases j <;> fin_cases m <;>
    simp only [F5_eucl, Ω5_eucl, wedgeCALM_1_2, wedgeCALM_1_1, α0_5, α1_5, α2_5, α3_5, α4_5,
      X0_5, X1_5, X2_5, X3_5, X4_5, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, coord1_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] <;>
    (norm_num; simp [avg5_const])

end Nil5LowerBound

/-! ### Part 4B: `Nil4` Upper Bound (`dim(dx ∧ H¹) ≤ 1`, `dim(dx ∧ H²) ≤ 1`) -/

section Nil4UpperBound

noncomputable def e0_4 : Euc 4 := vec4 1 0 0 0
noncomputable def e1_4 : Euc 4 := vec4 0 1 0 0
noncomputable def e2_4 : Euc 4 := vec4 0 0 1 0
noncomputable def e3_4 : Euc 4 := vec4 0 0 0 1

lemma contDiff_vec4 :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ((ℝ × ℝ) × ℝ) × ℝ => vec4 t.1.1.1 t.1.1.2 t.1.2 t.2) := by
  let hL : (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] Euc 4 :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 4 =>
        match i with
        | 0 => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            ((ContinuousLinearMap.fst ℝ _ ℝ).comp (ContinuousLinearMap.fst ℝ _ ℝ))
        | 1 => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            ((ContinuousLinearMap.fst ℝ _ ℝ).comp (ContinuousLinearMap.fst ℝ _ ℝ))
        | 2 => (ContinuousLinearMap.snd ℝ _ ℝ).comp (ContinuousLinearMap.fst ℝ _ ℝ)
        | 3 => ContinuousLinearMap.snd ℝ _ ℝ)
  have heq : (fun t : ((ℝ × ℝ) × ℝ) × ℝ => vec4 t.1.1.1 t.1.1.2 t.1.2 t.2) = hL := by
    funext ⟨⟨⟨x, y⟩, u⟩, z⟩; ext i; fin_cases i <;> simp [vec4, hL]
  rw [heq]
  exact hL.contDiff (n := (⊤ : ℕ∞))

lemma contDiff_vec4_args {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f0 f1 f2 f3 : E → ℝ} (h0 : ContDiff ℝ (⊤ : ℕ∞) f0) (h1 : ContDiff ℝ (⊤ : ℕ∞) f1)
    (h2 : ContDiff ℝ (⊤ : ℕ∞) f2) (h3 : ContDiff ℝ (⊤ : ℕ∞) f3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => vec4 (f0 p) (f1 p) (f2 p) (f3 p)) :=
  contDiff_vec4.comp (((h0.prodMk h1).prodMk h2).prodMk h3)

lemma isInv_dy4 : IsLatticeInvForm Γ4 dy4 := by
  intro g y; ext v; simp [dy4, fderiv_smul_Γ4]

lemma isInv_du4 : IsLatticeInvForm Γ4 du4 := by
  intro g y; ext v; simp [du4, fderiv_smul_Γ4]

lemma isInv_α3_4 : IsLatticeInvForm Γ4 α3_4 := by
  intro g y; ext v
  simp only [α3_4, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
    coord1_apply, fderiv_smul_Γ4, Function.comp_apply, linΓ4_apply_3, linΓ4_apply_1, smul_eq_mul]
  change (v 0 3 + (g.m0 : ℝ) * v 0 1) - (y 0 + (g.m0 : ℝ)) * v 0 1 = v 0 3 - y 0 * v 0 1
  ring

lemma contDiff_α3_4 : ContDiff ℝ (⊤ : ℕ∞) α3_4 := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Euc 4 => p 0) :=
    (EuclideanSpace.proj (0 : Fin 4) : Euc 4 →L[ℝ] ℝ).contDiff (n := (⊤ : ℕ∞))
  exact (contDiff_const (c := coord1 4 3)).sub (h0.smul (contDiff_const (c := coord1 4 1)))

lemma extDeriv_α3_4 : extDeriv α3_4 = -fun p => wedgeCALM (dx4 p) (dy4 p) := by
  funext p; ext v
  rw [extDeriv_apply (contDiff_α3_4.differentiable (by simp) p), Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Pi.neg_apply, ContinuousAlternatingMap.neg_apply, wedgeCALM_1_1, dx4, dy4, coord1_apply]
  have hf : ∀ w : Euc 4, fderiv ℝ (fun x : Euc 4 => α3_4 x (fun _ => w)) p =
      -(w 1) • (EuclideanSpace.proj (0 : Fin 4) : Euc 4 →L[ℝ] ℝ) := by
    intro w
    have heq : (fun x : Euc 4 => α3_4 x (fun _ => w)) =
        fun x : Euc 4 =>
          w 3 + (-(w 1)) • ((EuclideanSpace.proj (0 : Fin 4) : Euc 4 →L[ℝ] ℝ) x) := by
      funext x; change w 3 - x 0 * w 1 = w 3 + (-(w 1)) * x 0; ring
    rw [heq]
    have hp0 : HasFDerivAt (EuclideanSpace.proj (0 : Fin 4) : Euc 4 →L[ℝ] ℝ)
        (EuclideanSpace.proj (0 : Fin 4) : Euc 4 →L[ℝ] ℝ) p := ContinuousLinearMap.hasFDerivAt _
    exact ((hp0.const_smul (-(w 1))).const_add (w 3)).fderiv
  have hr0 : Fin.removeNth (0 : Fin 2) v = fun _ => v 1 := by ext i; fin_cases i; rfl
  have hr1 : Fin.removeNth (1 : Fin 2) v = fun _ => v 0 := by ext i; fin_cases i; rfl
  rw [hr0, hr1, hf (v 1), hf (v 0)]
  change (-(v 1 1) * v 0 0) + -(-(v 0 1) * v 1 0) = -(v 0 0 * v 1 1 - v 1 0 * v 0 1)
  ring

noncomputable def b4_2 : RawForm 4 Nil4 2 :=
  descForm (G := Γ4) (fun p => wedgeCALM (dx4 p) (du4 p))

lemma isInv_b4_2_eucl : IsLatticeInvForm Γ4 (fun p => wedgeCALM (dx4 p) (du4 p)) := by
  intro g y; rw [wedgeCALM_compCLM, isInv_dx4, isInv_du4]

lemma isClosed_b4_2 : IsClosedForm b4_2 := by
  have hpb : pullbackForm (dM := 4) (dN := 4) q4 b4_2 = fun p => wedgeCALM (dx4 p) (du4 p) :=
    pullbackForm_descForm hΓ4 isInv_b4_2_eucl
  have hsm : IsSmoothForm b4_2 := by
    rw [isSmoothForm_lq_iff hΓ4, hpb]
    exact contDiff_const (c := wedgeCALM (coord1 4 0) (coord1 4 2))
  refine ⟨hsm, ?_⟩
  rw [← descForm_pullbackForm hΓ4 (dForm b4_2), pullbackForm_lqMk_dForm hΓ4 b4_2 hsm, hpb]
  have hd : extDeriv (fun p : Euc 4 => wedgeCALM (dx4 p) (du4 p)) = 0 := by
    funext p
    change ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (fun _ : Euc 4 => wedgeCALM (coord1 4 0) (coord1 4 2)) p) = 0
    rw [fderiv_const_apply]; ext v; simp [alternatizeUncurryFin_apply]
  rw [hd]; rfl

noncomputable def b4_3 : RawForm 4 Nil4 3 :=
  descForm (G := Γ4) (fun p => wedgeCALM (dx4 p) (wedgeCALM (dy4 p) (α3_4 p)))

lemma isInv_b4_3_eucl :
    IsLatticeInvForm Γ4 (fun p => wedgeCALM (dx4 p) (wedgeCALM (dy4 p) (α3_4 p))) := by
  intro g y
  rw [wedgeCALM_compCLM, wedgeCALM_compCLM, isInv_dx4, isInv_dy4, isInv_α3_4]

lemma b4_3_eucl_const :
    (fun p : Euc 4 => wedgeCALM (dx4 p) (wedgeCALM (dy4 p) (α3_4 p))) =
      fun _ => wedgeCALM (coord1 4 0) (wedgeCALM (coord1 4 1) (coord1 4 3)) := by
  funext p; ext v
  simp only [wedgeCALM_1_2, wedgeCALM_1_1, dx4, dy4, α3_4, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, coord1_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma isClosed_b4_3 : IsClosedForm b4_3 := by
  have hpb : pullbackForm (dM := 4) (dN := 4) q4 b4_3 =
      fun p => wedgeCALM (dx4 p) (wedgeCALM (dy4 p) (α3_4 p)) :=
    pullbackForm_descForm hΓ4 isInv_b4_3_eucl
  have hsm : IsSmoothForm b4_3 := by
    rw [isSmoothForm_lq_iff hΓ4, hpb, b4_3_eucl_const]
    exact contDiff_const
  refine ⟨hsm, ?_⟩
  rw [← descForm_pullbackForm hΓ4 (dForm b4_3), pullbackForm_lqMk_dForm hΓ4 b4_3 hsm, hpb,
    b4_3_eucl_const]
  have hd : extDeriv (fun _ : Euc 4 =>
      wedgeCALM (coord1 4 0) (wedgeCALM (coord1 4 1) (coord1 4 3))) = 0 := by
    funext p
    change ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (fun _ : Euc 4 =>
        wedgeCALM (coord1 4 0) (wedgeCALM (coord1 4 1) (coord1 4 3))) p) = 0
    rw [fderiv_const_apply]; ext v; simp [alternatizeUncurryFin_apply]
  rw [hd]; rfl

lemma extDeriv_wedge_dx4_1 {η : Euc 4 → (Euc 4) [⋀^Fin 1]→L[ℝ] ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) :
    extDeriv (fun p => wedgeCALM (dx4 p) (η p)) = -fun p => wedgeCALM (dx4 p) (extDeriv η p) := by
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun p => wedgeCALM (dx4 p) (η p)) :=
    contDiff_wedgeCALM (contDiff_const (c := coord1 4 0)) hη
  have hdiff_ev : ∀ (w : Euc 4) (p : Euc 4),
      DifferentiableAt ℝ (fun x : Euc 4 => η x (fun _ => w)) p := fun w p =>
    ((contDiff_bilin_comp (isBoundedBilinearMap_eval1 4) hη
      (contDiff_const (c := w))).differentiable (by simp) p)
  have hfd_w : ∀ (p w0 w1 u : Euc 4),
      fderiv ℝ (fun x : Euc 4 => wedgeCALM (dx4 x) (η x) ![w0, w1]) p u =
        w0 0 * fderiv ℝ (fun x => η x (fun _ => w1)) p u -
          w1 0 * fderiv ℝ (fun x => η x (fun _ => w0)) p u := by
    intro p w0 w1 u
    have heq : (fun x : Euc 4 => wedgeCALM (dx4 x) (η x) ![w0, w1]) =
        (w0 0 • fun x => η x (fun _ => w1)) - (w1 0 • fun x => η x (fun _ => w0)) := by
      funext x
      simp only [Pi.sub_apply, Pi.smul_apply, wedgeCALM_1_1, dx4, coord1_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    rw [heq]
    have h1 := ((hdiff_ev w1 p).hasFDerivAt.const_smul (w0 0)).sub
      ((hdiff_ev w0 p).hasFDerivAt.const_smul (w1 0))
    rw [h1.fderiv]
    simp [smul_eq_mul]
  funext p; ext v
  rw [extDeriv_apply (hsm.differentiable (by simp) p), Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Fin.val_two, even_two, Even.neg_pow, one_pow, Pi.neg_apply,
    ContinuousAlternatingMap.neg_apply, wedgeCALM_1_2]
  have hr0 : Fin.removeNth (0 : Fin 3) v = ![v 1, v 2] := by ext i; fin_cases i <;> rfl
  have hr1 : Fin.removeNth (1 : Fin 3) v = ![v 0, v 2] := by ext i; fin_cases i <;> rfl
  have hr2 : Fin.removeNth (2 : Fin 3) v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hr0, hr1, hr2, hfd_w, hfd_w, hfd_w]
  have hex : ∀ w0 w1 : Euc 4, extDeriv η p ![w0, w1] =
      fderiv ℝ (fun x => η x (fun _ => w1)) p w0 -
        fderiv ℝ (fun x => η x (fun _ => w0)) p w1 := by
    intro w0 w1
    rw [extDeriv_apply (hη.differentiable (by simp) p), Fin.sum_univ_two]
    have ha : Fin.removeNth (0 : Fin 2) ![w0, w1] = fun _ => w1 := by ext i; fin_cases i; rfl
    have hb : Fin.removeNth (1 : Fin 2) ![w0, w1] = fun _ => w0 := by ext i; fin_cases i; rfl
    simp [ha, hb, sub_eq_add_neg]
  rw [hex, hex, hex]
  simp only [dx4, coord1_apply]
  ring

lemma isClosed_wedge_a4_1 (η : RawForm 4 Nil4 1) (hη : IsClosedForm η) :
    IsClosedForm (wedgeForm a4 η) := by
  have hα : ContDiff ℝ (⊤ : ℕ∞) (pullbackForm (dM := 4) (dN := 4) q4 η) :=
    (isSmoothForm_lq_iff hΓ4 η).mp hη.1
  have hcl : extDeriv (pullbackForm (dM := 4) (dN := 4) q4 η) = 0 := by
    rw [← pullbackForm_lqMk_dForm hΓ4 η hη.1, hη.2]; funext y; ext v; rfl
  have hpb : pullbackForm (dM := 4) (dN := 4) q4 (wedgeForm a4 η) =
      fun p => wedgeCALM (dx4 p) (pullbackForm (dM := 4) (dN := 4) q4 η p) := by
    rw [pullbackForm_lqMk_wedgeForm hΓ4]
    unfold a4
    rw [pullbackForm_descForm hΓ4 isInv_dx4]
  have hsm : IsSmoothForm (wedgeForm a4 η) := by
    rw [isSmoothForm_lq_iff hΓ4, hpb]
    exact contDiff_wedgeCALM (contDiff_const (c := coord1 4 0)) hα
  refine ⟨hsm, ?_⟩
  rw [← descForm_pullbackForm hΓ4 (dForm (wedgeForm a4 η)),
    pullbackForm_lqMk_dForm hΓ4 _ hsm, hpb, extDeriv_wedge_dx4_1 hα, hcl]
  have hz : (-fun p : Euc 4 =>
      wedgeCALM (dx4 p) ((0 : Euc 4 → (Euc 4) [⋀^Fin 2]→L[ℝ] ℝ) p)) = 0 := by
    funext p; ext v; simp [wedgeCALM_1_2]
  rw [hz]; rfl

lemma isClosed_wedge_a4_2 (η : RawForm 4 Nil4 2) (hη : IsClosedForm η) :
    IsClosedForm (wedgeForm a4 η) := by
  let α := pullbackForm (dM := 4) (dN := 4) q4 η
  have hα : ContDiff ℝ (⊤ : ℕ∞) α := (isSmoothForm_lq_iff hΓ4 η).mp hη.1
  have hcl : extDeriv α = 0 := by
    rw [← pullbackForm_lqMk_dForm hΓ4 η hη.1, hη.2]; funext y; ext v; rfl
  have hpb : pullbackForm (dM := 4) (dN := 4) q4 (wedgeForm a4 η) =
      fun p => wedgeCALM (dx4 p) (α p) := by
    rw [pullbackForm_lqMk_wedgeForm hΓ4]
    unfold a4
    rw [pullbackForm_descForm hΓ4 isInv_dx4]
  have hsm : IsSmoothForm (wedgeForm a4 η) := by
    rw [isSmoothForm_lq_iff hΓ4, hpb]
    exact contDiff_wedgeCALM (contDiff_const (c := coord1 4 0)) hα
  refine ⟨hsm, ?_⟩
  rw [← descForm_pullbackForm hΓ4 (dForm (wedgeForm a4 η)),
    pullbackForm_lqMk_dForm hΓ4 _ hsm, hpb]
  have hdiff_ev2 : ∀ (w0 w1 p : Euc 4),
      DifferentiableAt ℝ (fun x : Euc 4 => α x ![w0, w1]) p := fun w0 w1 p => by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Euc 4 => (α x).curryLeft w0) :=
      ((isBoundedLinearMap_curryLeft (d := 4) (k := 1) w0).contDiff.of_le le_top).comp hα
    have h2 := contDiff_bilin_comp (isBoundedBilinearMap_eval1 4) h1 (contDiff_const (c := w1))
    have heq : (fun x : Euc 4 => ((α x).curryLeft w0) (fun _ => w1)) = fun x => α x ![w0, w1] := by
      funext x; change α x (Matrix.vecCons w0 (fun _ => w1)) = _
      congr 1; ext i; fin_cases i <;> rfl
    rw [heq] at h2
    exact h2.differentiable (by simp) p
  have hfd_w : ∀ (p w0 w1 w2 u : Euc 4),
      fderiv ℝ (fun x : Euc 4 => wedgeCALM (dx4 x) (α x) ![w0, w1, w2]) p u =
        w0 0 * fderiv ℝ (fun x => α x ![w1, w2]) p u -
          w1 0 * fderiv ℝ (fun x => α x ![w0, w2]) p u +
          w2 0 * fderiv ℝ (fun x => α x ![w0, w1]) p u := by
    intro p w0 w1 w2 u
    have heq : (fun x : Euc 4 => wedgeCALM (dx4 x) (α x) ![w0, w1, w2]) =
        ((w0 0 • fun x => α x ![w1, w2]) - (w1 0 • fun x => α x ![w0, w2])) +
          (w2 0 • fun x => α x ![w0, w1]) := by
      funext x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, wedgeCALM_1_2, dx4, coord1_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
    rw [heq]
    have h1 := (((hdiff_ev2 w1 w2 p).hasFDerivAt.const_smul (w0 0)).sub
      ((hdiff_ev2 w0 w2 p).hasFDerivAt.const_smul (w1 0))).add
      ((hdiff_ev2 w0 w1 p).hasFDerivAt.const_smul (w2 0))
    rw [h1.fderiv]
    simp [smul_eq_mul]
  have hd : extDeriv (fun p => wedgeCALM (dx4 p) (α p)) = 0 := by
    funext p; ext v
    have hsm' : ContDiff ℝ (⊤ : ℕ∞) (fun p => wedgeCALM (dx4 p) (α p)) :=
      contDiff_wedgeCALM (contDiff_const (c := coord1 4 0)) hα
    rw [extDeriv_apply (hsm'.differentiable (by simp) p), Fin.sum_univ_four]
    have h3val : ((3 : Fin 4) : ℕ) = 3 := rfl
    have h3pow : (-1 : ℤ) ^ (3 : ℕ) = -1 := by decide
    have hz0 : (0 : Euc 4 → (Euc 4) [⋀^Fin 4]→L[ℝ] ℝ) p v = 0 := rfl
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      Fin.val_two, even_two, Even.neg_pow, one_pow, h3val, h3pow, hz0]
    have hr0 : Fin.removeNth (0 : Fin 4) v = ![v 1, v 2, v 3] := by ext i; fin_cases i <;> rfl
    have hr1 : Fin.removeNth (1 : Fin 4) v = ![v 0, v 2, v 3] := by ext i; fin_cases i <;> rfl
    have hr2 : Fin.removeNth (2 : Fin 4) v = ![v 0, v 1, v 3] := by ext i; fin_cases i <;> rfl
    have hr3 : Fin.removeNth (3 : Fin 4) v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    rw [hr0, hr1, hr2, hr3, hfd_w, hfd_w, hfd_w, hfd_w]
    have hcl_ev : ∀ w0 w1 w2 : Euc 4,
        fderiv ℝ (fun x => α x ![w1, w2]) p w0 - fderiv ℝ (fun x => α x ![w0, w2]) p w1 +
          fderiv ℝ (fun x => α x ![w0, w1]) p w2 = 0 := by
      intro w0 w1 w2
      have h0 : extDeriv α p ![w0, w1, w2] = 0 := by rw [congrFun hcl p]; rfl
      rw [extDeriv_apply (hα.differentiable (by simp) p), Fin.sum_univ_three] at h0
      have ha : Fin.removeNth (0 : Fin 3) ![w0, w1, w2] = ![w1, w2] := by ext i; fin_cases i <;> rfl
      have hb : Fin.removeNth (1 : Fin 3) ![w0, w1, w2] = ![w0, w2] := by ext i; fin_cases i <;> rfl
      have hc : Fin.removeNth (2 : Fin 3) ![w0, w1, w2] = ![w0, w1] := by ext i; fin_cases i <;> rfl
      simp only [ha, hb, hc, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
        Fin.val_two, even_two, Even.neg_pow, one_pow, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0
      linarith
    have h0 := hcl_ev (v 1) (v 2) (v 3)
    have h1 := hcl_ev (v 0) (v 2) (v 3)
    have h2 := hcl_ev (v 0) (v 1) (v 3)
    have h3 := hcl_ev (v 0) (v 1) (v 2)
    linear_combination -v 0 0 * h0 + v 1 0 * h1 - v 2 0 * h2 + v 3 0 * h3
  rw [hd]; rfl

lemma const_of_fderiv_eq_zero {d : ℕ} {f : Euc d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hd : ∀ p, fderiv ℝ f p = 0) (p : Euc d) :
    f p = f 0 := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (s • p)) 0 t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => s • p) p t := by
      simpa using (hasDerivAt_id t).smul_const p
    have h2 := ((hf.differentiable (by simp) (t • p)).hasFDerivAt).comp_hasDerivAt t h1
    rwa [hd (t • p), zero_apply] at h2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => f (s • p))
    (a := (0 : ℝ)) (b := 1) (fun t _ => hderiv t) (continuous_const.intervalIntegrable 0 1)
  simp only [intervalIntegral.integral_zero, one_smul, zero_smul] at hftc
  linarith

lemma Γ4_zpow_0 (n : ℤ) : ((⟨1, 0, 0, 0⟩ : Γ4) ^ n) = ⟨n, 0, 0, 0⟩ := by
  refine Int.induction_on n (by rfl) (fun k ih => ?_) (fun k ih => ?_)
  · rw [zpow_add_one, ih]; change Γ4.mul _ _ = _; simp [Γ4.mul]
  · rw [zpow_sub_one, ih]; change Γ4.mul _ (Γ4.inv _) = _; simp [Γ4.mul, Γ4.inv]; omega

lemma Γ4_zpow_1 (n : ℤ) : ((⟨0, 1, 0, 0⟩ : Γ4) ^ n) = ⟨0, n, 0, 0⟩ := by
  refine Int.induction_on n (by rfl) (fun k ih => ?_) (fun k ih => ?_)
  · rw [zpow_add_one, ih]; change Γ4.mul _ _ = _; simp [Γ4.mul]
  · rw [zpow_sub_one, ih]; change Γ4.mul _ (Γ4.inv _) = _; simp [Γ4.mul, Γ4.inv]; omega

lemma Γ4_zpow_2 (n : ℤ) : ((⟨0, 0, 1, 0⟩ : Γ4) ^ n) = ⟨0, 0, n, 0⟩ := by
  refine Int.induction_on n (by rfl) (fun k ih => ?_) (fun k ih => ?_)
  · rw [zpow_add_one, ih]; change Γ4.mul _ _ = _; simp [Γ4.mul]
  · rw [zpow_sub_one, ih]; change Γ4.mul _ (Γ4.inv _) = _; simp [Γ4.mul, Γ4.inv]; omega

lemma Γ4_zpow_3 (n : ℤ) : ((⟨0, 0, 0, 1⟩ : Γ4) ^ n) = ⟨0, 0, 0, n⟩ := by
  refine Int.induction_on n (by rfl) (fun k ih => ?_) (fun k ih => ?_)
  · rw [zpow_add_one, ih]; change Γ4.mul _ _ = _; simp [Γ4.mul]
  · rw [zpow_sub_one, ih]; change Γ4.mul _ (Γ4.inv _) = _; simp [Γ4.mul, Γ4.inv]; omega

lemma Γ4_hom_eq (φ : Γ4 → ℝ) (hadd : ∀ a b : Γ4, φ (a * b) = φ a + φ b) (g : Γ4) :
    φ g = (g.m0 : ℝ) * φ ⟨1, 0, 0, 0⟩ + (g.m1 : ℝ) * φ ⟨0, 1, 0, 0⟩ +
      (g.m2 : ℝ) * φ ⟨0, 0, 1, 0⟩ := by
  have h1 : φ 1 = 0 := by have := hadd 1 1; rw [mul_one] at this; linarith
  have hinv : ∀ a : Γ4, φ a⁻¹ = -φ a := fun a => by
    have := hadd a⁻¹ a; rw [inv_mul_cancel, h1] at this; linarith
  have hpow : ∀ (a : Γ4) (n : ℤ), φ (a ^ n) = (n : ℝ) * φ a := fun a n => by
    refine Int.induction_on n (by simp [h1]) (fun k ih => ?_) (fun k ih => ?_)
    · rw [zpow_add_one, hadd, ih]; push_cast; ring
    · rw [zpow_sub_one, hadd, ih, hinv]; push_cast; ring
  have hcomm : (⟨1, 0, 0, 0⟩ : Γ4) * ⟨0, 1, 0, 0⟩ =
      (⟨0, 1, 0, 0⟩ : Γ4) * ⟨1, 0, 0, 0⟩ * ⟨0, 0, 0, 1⟩ := by
    change Γ4.mul _ _ = Γ4.mul (Γ4.mul _ _) _; simp [Γ4.mul]
  have h3 : φ ⟨0, 0, 0, 1⟩ = 0 := by
    have h := congrArg φ hcomm
    rw [hadd, hadd, hadd] at h
    linarith
  have hfac : g = ((⟨1, 0, 0, 0⟩ : Γ4) ^ g.m0) * ((⟨0, 1, 0, 0⟩ : Γ4) ^ g.m1) *
      ((⟨0, 0, 1, 0⟩ : Γ4) ^ g.m2) * ((⟨0, 0, 0, 1⟩ : Γ4) ^ (g.m3 - g.m0 * g.m1)) := by
    rw [Γ4_zpow_0, Γ4_zpow_1, Γ4_zpow_2, Γ4_zpow_3]
    cases g; change _ = Γ4.mul (Γ4.mul (Γ4.mul _ _) _) _
    simp only [Γ4.mul, Γ4.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  conv_lhs => rw [hfac]
  rw [hadd, hadd, hadd, hpow, hpow, hpow, hpow, h3]
  ring

lemma nil4_closed_1form_decomp {α : Euc 4 → (Euc 4) [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : ContDiff ℝ (⊤ : ℕ∞) α) (hclosed : extDeriv α = 0) (hinv : IsLatticeInvForm Γ4 α) :
    ∃ (c0 c1 c2 : ℝ) (f : Euc 4 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ (g : Γ4) (p : Euc 4), f (g • p) = f p) ∧
      (∀ (p v : Euc 4), α p (fun _ => v) = c0 * v 0 + c1 * v 1 + c2 * v 2 + fderiv ℝ f p v) := by
  let F : Euc 4 → ℝ := fun p => ∫ t in (0 : ℝ)..1, α (t • p) (fun _ => p)
  obtain ⟨hF, hFd⟩ := poincare_one_form hα hclosed
  have hshift : ∀ (g : Γ4) (p : Euc 4), F (g • p) - F p = F (g • 0) - F 0 := by
    intro g p
    have hg_sm : ContDiff ℝ (⊤ : ℕ∞) (fun q : Euc 4 => F (g • q) - F q) :=
      (hF.comp (hΓ4.smooth_smul g)).sub hF
    have hgd : ∀ q : Euc 4, fderiv ℝ (fun r : Euc 4 => F (g • r) - F r) q = 0 := by
      intro q
      have ha : HasFDerivAt (fun r : Euc 4 => g • r) (linΓ4 g) q :=
        (linΓ4 g).hasFDerivAt.add_const (constΓ4 g)
      have hb : HasFDerivAt F (fderiv ℝ F (g • q)) (g • q) :=
        (hF.differentiable (by simp) (g • q)).hasFDerivAt
      have hc : HasFDerivAt F (fderiv ℝ F q) q :=
        (hF.differentiable (by simp) q).hasFDerivAt
      change fderiv ℝ ((F ∘ fun r : Euc 4 => g • r) - F) q = 0
      rw [((hb.comp q ha).sub hc).fderiv]
      ext v
      simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, zero_apply]
      rw [hFd (g • q) (linΓ4 g v), hFd q v]
      have hi := congrArg (fun M => M (fun _ => v)) (hinv g q)
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, fderiv_smul_Γ4] at hi
      have hvec : (⇑(linΓ4 g) ∘ fun _ : Fin 1 => v) = fun _ => linΓ4 g v := rfl
      rw [hvec] at hi
      linarith
    exact const_of_fderiv_eq_zero hg_sm hgd p
  let φ : Γ4 → ℝ := fun g => F (g • 0) - F 0
  have hadd : ∀ a b : Γ4, φ (a * b) = φ a + φ b := fun a b => by
    have h1 := hshift a (b • 0)
    change F ((a * b) • 0) - F 0 = (F (a • 0) - F 0) + (F (b • 0) - F 0)
    rw [mul_smul]
    linarith
  let c0 := φ ⟨1, 0, 0, 0⟩
  let c1 := φ ⟨0, 1, 0, 0⟩
  let c2 := φ ⟨0, 0, 1, 0⟩
  let f : Euc 4 → ℝ := fun p => F p - c0 * p 0 - c1 * p 1 - c2 * p 2
  have hf_sm : ContDiff ℝ (⊤ : ℕ∞) f :=
    ((hF.sub (contDiff_const.mul ((EuclideanSpace.proj (0 : Fin 4) : Euc 4 →L[ℝ] ℝ).contDiff
      (n := (⊤ : ℕ∞))))).sub (contDiff_const.mul ((EuclideanSpace.proj (1 : Fin 4) :
      Euc 4 →L[ℝ] ℝ).contDiff (n := (⊤ : ℕ∞))))).sub
      (contDiff_const.mul ((EuclideanSpace.proj (2 : Fin 4) : Euc 4 →L[ℝ] ℝ).contDiff
        (n := (⊤ : ℕ∞))))
  have hf_inv : ∀ (g : Γ4) (p : Euc 4), f (g • p) = f p := by
    intro g p
    have hs := hshift g p
    have hφ := Γ4_hom_eq φ hadd g
    have h0 : (g • p) 0 = p 0 + (g.m0 : ℝ) := rfl
    have h1 : (g • p) 1 = p 1 + (g.m1 : ℝ) := rfl
    have h2 : (g • p) 2 = p 2 + (g.m2 : ℝ) := rfl
    dsimp only [f]
    rw [h0, h1, h2]
    change F (g • p) - c0 * (p 0 + g.m0) - c1 * (p 1 + g.m1) - c2 * (p 2 + g.m2) =
      F p - c0 * p 0 - c1 * p 1 - c2 * p 2
    linarith
  have hf_deriv : ∀ (p v : Euc 4),
      α p (fun _ => v) = c0 * v 0 + c1 * v 1 + c2 * v 2 + fderiv ℝ f p v := by
    intro p v
    have h0 : HasFDerivAt (fun q : Euc 4 => c0 * q 0)
        (c0 • (EuclideanSpace.proj (0 : Fin 4) : Euc 4 →L[ℝ] ℝ)) p :=
      (EuclideanSpace.proj (0 : Fin 4) : Euc 4 →L[ℝ] ℝ).hasFDerivAt.const_smul c0
    have h1 : HasFDerivAt (fun q : Euc 4 => c1 * q 1)
        (c1 • (EuclideanSpace.proj (1 : Fin 4) : Euc 4 →L[ℝ] ℝ)) p :=
      (EuclideanSpace.proj (1 : Fin 4) : Euc 4 →L[ℝ] ℝ).hasFDerivAt.const_smul c1
    have h2 : HasFDerivAt (fun q : Euc 4 => c2 * q 2)
        (c2 • (EuclideanSpace.proj (2 : Fin 4) : Euc 4 →L[ℝ] ℝ)) p :=
      (EuclideanSpace.proj (2 : Fin 4) : Euc 4 →L[ℝ] ℝ).hasFDerivAt.const_smul c2
    have hdF : HasFDerivAt F (fderiv ℝ F p) p := (hF.differentiable (by simp) p).hasFDerivAt
    have hfd_f : fderiv ℝ f p =
        fderiv ℝ F p - c0 • (EuclideanSpace.proj (0 : Fin 4) : Euc 4 →L[ℝ] ℝ) -
          c1 • (EuclideanSpace.proj (1 : Fin 4) : Euc 4 →L[ℝ] ℝ) -
          c2 • (EuclideanSpace.proj (2 : Fin 4) : Euc 4 →L[ℝ] ℝ) :=
      (((hdF.sub h0).sub h1).sub h2).fderiv
    rw [hfd_f]
    have hFdv : fderiv ℝ F p v = α p (fun _ => v) := hFd p v
    have hp0 : (EuclideanSpace.proj (0 : Fin 4) : Euc 4 →L[ℝ] ℝ) v = v 0 := rfl
    have hp1 : (EuclideanSpace.proj (1 : Fin 4) : Euc 4 →L[ℝ] ℝ) v = v 1 := rfl
    have hp2 : (EuclideanSpace.proj (2 : Fin 4) : Euc 4 →L[ℝ] ℝ) v = v 2 := rfl
    simp only [_root_.sub_apply, _root_.smul_apply, hp0, hp1, hp2, smul_eq_mul, hFdv]
    ring
  exact ⟨c0, c1, c2, f, hf_sm, hf_inv, hf_deriv⟩

lemma nil4_H1_dx_wedge (η : RawForm 4 Nil4 1) (hη : IsClosedForm η) :
    ∃ r : ℝ, drMk (wedgeForm a4 η) (isClosed_wedge_a4_1 η hη) = r • drMk b4_2 isClosed_b4_2 := by
  let α := pullbackForm (dM := 4) (dN := 4) q4 η
  have hα : ContDiff ℝ (⊤ : ℕ∞) α := (isSmoothForm_lq_iff hΓ4 η).mp hη.1
  have hcl : extDeriv α = 0 := by
    rw [← pullbackForm_lqMk_dForm hΓ4 η hη.1, hη.2]; funext y; ext v; rfl
  obtain ⟨c0, c1, c2, f, hf_sm, hf_inv, hf_d⟩ :=
    nil4_closed_1form_decomp hα hcl (pullbackForm_lqMk_inv hΓ4 η)
  let ψ_eucl : Euc 4 → (Euc 4) [⋀^Fin 1]→L[ℝ] ℝ := fun p => (-c1) • α3_4 p - f p • dx4 p
  have hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ_eucl :=
    (contDiff_const_smul (-c1) contDiff_α3_4).sub
      (contDiff_fun_smul hf_sm (contDiff_const (c := coord1 4 0)))
  have hψ_inv : IsLatticeInvForm Γ4 ψ_eucl := by
    intro g y; ext v
    have h1 := congrArg (fun M => M v) (isInv_α3_4 g y)
    have h2 := congrArg (fun M => M v) (isInv_dx4 g y)
    simp only [ψ_eucl, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
      hf_inv g y] at h1 h2 ⊢
    rw [h1, h2]
  have hψ_ext : extDeriv ψ_eucl =
      fun p => wedgeCALM (dx4 p) (α p) - c2 • wedgeCALM (dx4 p) (du4 p) := by
    funext p; ext v
    have hA : ContDiff ℝ (⊤ : ℕ∞) (fun q : Euc 4 => (-c1) • α3_4 q) :=
      contDiff_const_smul (-c1) contDiff_α3_4
    have hB : ContDiff ℝ (⊤ : ℕ∞) (fun q : Euc 4 => f q • dx4 q) :=
      contDiff_fun_smul hf_sm (contDiff_const (c := coord1 4 0))
    change extDeriv (fun q => (-c1) • α3_4 q - f q • dx4 q) p v = _
    rw [extDeriv_fun_sub (hA.differentiable (by simp) p) (hB.differentiable (by simp) p),
      extDeriv_fun_const_smul (-c1)]
    have hfd_fdx : extDeriv (fun q : Euc 4 => f q • dx4 q) p v =
        fderiv ℝ f p (v 0) * v 1 0 - fderiv ℝ f p (v 1) * v 0 0 := by
      rw [extDeriv_apply (hB.differentiable (by simp) p), Fin.sum_univ_two]
      have hr0 : Fin.removeNth (0 : Fin 2) v = fun _ => v 1 := by ext i; fin_cases i; rfl
      have hr1 : Fin.removeNth (1 : Fin 2) v = fun _ => v 0 := by ext i; fin_cases i; rfl
      rw [hr0, hr1]
      have hfmul : ∀ w : Euc 4, fderiv ℝ (fun q : Euc 4 => (f q • dx4 q) (fun _ => w)) p =
          (w 0) • fderiv ℝ f p := fun w => by
        have h' : (fun q : Euc 4 => (f q • dx4 q) (fun _ => w)) = (w 0) • f := by
          funext q; simp [dx4, smul_eq_mul, mul_comm]
        rw [h']
        exact ((hf_sm.differentiable (by simp) p).hasFDerivAt.const_smul (w 0)).fderiv
      rw [hfmul (v 1), hfmul (v 0)]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
        _root_.smul_apply, smul_eq_mul]
      ring
    rw [ContinuousAlternatingMap.sub_apply, hfd_fdx]
    simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
      extDeriv_α3_4, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
      wedgeCALM_1_1, dx4, dy4, du4, coord1_apply, smul_eq_mul, hf_d p (v 0), hf_d p (v 1)]
    ring
  let ψ : RawForm 4 Nil4 1 := descForm (G := Γ4) ψ_eucl
  have hψ_pb : pullbackForm (dM := 4) (dN := 4) q4 ψ = ψ_eucl := pullbackForm_descForm hΓ4 hψ_inv
  have hψ_smooth : IsSmoothForm ψ := by rw [isSmoothForm_lq_iff hΓ4, hψ_pb]; exact hψ_sm
  refine ⟨c2, drMk_eq_smul_of_sub_exact (isClosed_wedge_a4_1 η hη) isClosed_b4_2 c2 ψ hψ_smooth ?_⟩
  rw [← descForm_pullbackForm hΓ4 (wedgeForm a4 η - c2 • b4_2),
    ← descForm_pullbackForm hΓ4 (dForm ψ)]
  congr 1
  rw [pullbackForm_lqMk_dForm hΓ4 ψ hψ_smooth, hψ_pb, hψ_ext]
  have hsub : pullbackForm (dM := 4) (dN := 4) q4 (wedgeForm a4 η - c2 • b4_2) =
      fun p => pullbackForm (dM := 4) (dN := 4) q4 (wedgeForm a4 η) p -
        c2 • pullbackForm (dM := 4) (dN := 4) q4 b4_2 p := by funext p; ext v; rfl
  rw [hsub, pullbackForm_lqMk_wedgeForm hΓ4]
  unfold a4 b4_2
  rw [pullbackForm_descForm hΓ4 isInv_dx4, pullbackForm_descForm hΓ4 isInv_b4_2_eucl]

/-! #### Part 4B.2: `Nil4` Degree-2 Upper Bound -/

noncomputable def avg3 (h : Euc 4 → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, h (vec4 x y u 0)

lemma avg3_const (c : ℝ) : avg3 (fun _ => c) = c := by simp [avg3]

lemma avg3_add {f g : Euc 4 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    avg3 (fun p => f p + g p) = avg3 f + avg3 g := by
  have hfu := contDiff_infty_intervalIntegral_01 (H := ℝ × ℝ)
    (F := fun p u => f (vec4 p.1 p.2 u 0))
    (hf.comp (contDiff_vec4_args (contDiff_fst.comp contDiff_fst) (contDiff_snd.comp contDiff_fst)
      contDiff_snd contDiff_const))
  have hgu := contDiff_infty_intervalIntegral_01 (H := ℝ × ℝ)
    (F := fun p u => g (vec4 p.1 p.2 u 0))
    (hg.comp (contDiff_vec4_args (contDiff_fst.comp contDiff_fst) (contDiff_snd.comp contDiff_fst)
      contDiff_snd contDiff_const))
  have hfy := contDiff_infty_intervalIntegral_01 (H := ℝ)
    (F := fun x y => ∫ u in (0 : ℝ)..1, f (vec4 x y u 0)) hfu
  have hgy := contDiff_infty_intervalIntegral_01 (H := ℝ)
    (F := fun x y => ∫ u in (0 : ℝ)..1, g (vec4 x y u 0)) hgu
  unfold avg3
  have s1 : ∀ x y, (∫ u in (0 : ℝ)..1, (f (vec4 x y u 0) + g (vec4 x y u 0))) =
      (∫ u in (0 : ℝ)..1, f (vec4 x y u 0)) + ∫ u in (0 : ℝ)..1, g (vec4 x y u 0) := by
    intro x y
    have hv : Continuous (fun u : ℝ => vec4 x y u 0) :=
      (contDiff_vec4_args contDiff_const contDiff_const contDiff_id contDiff_const).continuous
    exact intervalIntegral.integral_add ((hf.continuous.comp hv).intervalIntegrable 0 1)
      ((hg.continuous.comp hv).intervalIntegrable 0 1)
  have s2 : ∀ x, (∫ y in (0 : ℝ)..1, ((∫ u in (0 : ℝ)..1, f (vec4 x y u 0)) +
        ∫ u in (0 : ℝ)..1, g (vec4 x y u 0))) =
      (∫ y in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, f (vec4 x y u 0)) +
        ∫ y in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, g (vec4 x y u 0) := by
    intro x
    have hc1 : Continuous (fun y : ℝ => ∫ u in (0 : ℝ)..1, f (vec4 x y u 0)) :=
      hfu.continuous.comp ((continuous_const (y := x)).prodMk continuous_id)
    have hc2 : Continuous (fun y : ℝ => ∫ u in (0 : ℝ)..1, g (vec4 x y u 0)) :=
      hgu.continuous.comp ((continuous_const (y := x)).prodMk continuous_id)
    exact intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)
  simp_rw [s1, s2]
  exact intervalIntegral.integral_add
    (hfy.continuous.intervalIntegrable 0 1) (hgy.continuous.intervalIntegrable 0 1)

lemma avg3_neg (f : Euc 4 → ℝ) : avg3 (fun p => -f p) = -avg3 f := by
  simp [avg3, intervalIntegral.integral_neg]

lemma avg3_partial_u_eq_zero {h : Euc 4 → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hper : ∀ p, h (p + e2_4) = h p) :
    avg3 (fun p => fderiv ℝ h p e2_4) = 0 := by
  have hinner : ∀ x y, (∫ u in (0 : ℝ)..1, fderiv ℝ h (vec4 x y u 0) e2_4) = 0 := by
    intro x y
    let g : ℝ → ℝ := fun u => h (vec4 x y u 0)
    have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
      hh.comp (contDiff_vec4_args contDiff_const contDiff_const contDiff_id contDiff_const)
    have hd : ∀ u, deriv g u = fderiv ℝ h (vec4 x y u 0) e2_4 := fun u => by
      have h1 : HasDerivAt (fun u' : ℝ => vec4 x y u' 0) e2_4 u := by
        have hlin : (fun u' : ℝ => vec4 x y u' 0) = fun u' => vec4 x y 0 0 + u' • e2_4 := by
          funext u'; ext i; fin_cases i <;> simp [vec4, e2_4]
        rw [hlin]
        simpa using (hasDerivAt_const u (vec4 x y 0 0)).fun_add ((hasDerivAt_id' u).smul_const e2_4)
      exact (((hh.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt u h1).deriv
    have h1 : vec4 x y 1 0 = vec4 x y 0 0 + e2_4 := by ext i; fin_cases i <;> simp [vec4, e2_4]
    simp_rw [← hd]
    exact integral_deriv_01_of_eq hg (by change h (vec4 x y 1 0) = h (vec4 x y 0 0); rw [h1, hper])
  simp [avg3, hinner]

lemma avg3_partial_y_eq_zero {h : Euc 4 → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hper : ∀ p, h (p + e1_4) = h p) :
    avg3 (fun p => fderiv ℝ h p e1_4) = 0 := by
  have hinner : ∀ x,
      (∫ y in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, fderiv ℝ h (vec4 x y u 0) e1_4) = 0 := by
    intro x
    let G : ℝ → ℝ → ℝ := fun y u => h (vec4 x y u 0)
    have hG : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry G) :=
      hh.comp (contDiff_vec4_args contDiff_const contDiff_fst contDiff_snd contDiff_const)
    have hd : ∀ y u, deriv (fun y' => G y' u) y = fderiv ℝ h (vec4 x y u 0) e1_4 := fun y u => by
      have h1 : HasDerivAt (fun y' : ℝ => vec4 x y' u 0) e1_4 y := by
        have hlin : (fun y' : ℝ => vec4 x y' u 0) = fun y' => vec4 x 0 u 0 + y' • e1_4 := by
          funext y'; ext i; fin_cases i <;> simp [vec4, e1_4]
        rw [hlin]
        simpa using (hasDerivAt_const y (vec4 x 0 u 0)).fun_add ((hasDerivAt_id' y).smul_const e1_4)
      exact (((hh.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt y h1).deriv
    have hstep : ∀ y, (∫ u in (0 : ℝ)..1, fderiv ℝ h (vec4 x y u 0) e1_4) =
        deriv (fun y' => ∫ u in (0 : ℝ)..1, G y' u) y := fun y => by
      simp_rw [← hd]; exact (deriv_intervalIntegral_01 hG y).symm
    simp_rw [hstep]
    refine integral_deriv_01_of_eq (contDiff_infty_intervalIntegral_01 hG) ?_
    refine intervalIntegral.integral_congr fun u _ => ?_
    have h1 : vec4 x 1 u 0 = vec4 x 0 u 0 + e1_4 := by ext i; fin_cases i <;> simp [vec4, e1_4]
    change h (vec4 x 1 u 0) = h (vec4 x 0 u 0); rw [h1, hper]
  simp [avg3, hinner]

lemma avg3_partial_x_eq_zero {h : Euc 4 → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hper : ∀ p, h (p + e0_4) = h p) :
    avg3 (fun p => fderiv ℝ h p e0_4) = 0 := by
  let Gu : (ℝ × ℝ) → ℝ := fun p => ∫ u in (0 : ℝ)..1, h (vec4 p.1 p.2 u 0)
  have hGu : ContDiff ℝ (⊤ : ℕ∞) Gu :=
    contDiff_infty_intervalIntegral_01 (H := ℝ × ℝ)
      (F := fun p u => h (vec4 p.1 p.2 u 0))
      (hh.comp (contDiff_vec4_args (contDiff_fst.comp contDiff_fst)
        (contDiff_snd.comp contDiff_fst) contDiff_snd contDiff_const))
  let Guy : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..1, Gu (x, y)
  have hGuy : ContDiff ℝ (⊤ : ℕ∞) Guy := contDiff_infty_intervalIntegral_01 hGu
  have hstep1 : ∀ x y, (∫ u in (0 : ℝ)..1, fderiv ℝ h (vec4 x y u 0) e0_4) =
      deriv (fun x' => Gu (x', y)) x := by
    intro x y
    let Gx : ℝ → ℝ → ℝ := fun x' u => h (vec4 x' y u 0)
    have hGx : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Gx) :=
      hh.comp (contDiff_vec4_args contDiff_fst contDiff_const contDiff_snd contDiff_const)
    have hd : ∀ u, deriv (fun x' => Gx x' u) x = fderiv ℝ h (vec4 x y u 0) e0_4 := fun u => by
      have h1 : HasDerivAt (fun x' : ℝ => vec4 x' y u 0) e0_4 x := by
        have hlin : (fun x' : ℝ => vec4 x' y u 0) = fun x' => vec4 0 y u 0 + x' • e0_4 := by
          funext x'; ext i; fin_cases i <;> simp [vec4, e0_4]
        rw [hlin]
        simpa using (hasDerivAt_const x (vec4 0 y u 0)).fun_add ((hasDerivAt_id' x).smul_const e0_4)
      exact (((hh.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt x h1).deriv
    simp_rw [← hd]; exact (deriv_intervalIntegral_01 hGx x).symm
  have hstep2 : ∀ x, (∫ y in (0 : ℝ)..1, deriv (fun x' => Gu (x', y)) x) = deriv Guy x :=
    fun x => (deriv_intervalIntegral_01 (G := fun x' y => Gu (x', y)) hGu x).symm
  unfold avg3
  simp_rw [hstep1, hstep2]
  refine integral_deriv_01_of_eq hGuy ?_
  refine intervalIntegral.integral_congr fun y _ => intervalIntegral.integral_congr fun u _ => ?_
  have h1 : vec4 1 y u 0 = vec4 0 y u 0 + e0_4 := by ext i; fin_cases i <;> simp [vec4, e0_4]
  change h (vec4 1 y u 0) = h (vec4 0 y u 0); rw [h1, hper]

def IsHorizPerForm {k : ℕ} (Ω : Euc 4 → (Euc 4) [⋀^Fin (k + 1)]→L[ℝ] ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) Ω ∧
    (∀ (p : Euc 4) (s : ℝ), Ω (p + s • e3_4) = Ω p) ∧
    (∀ p, (Ω p).curryLeft e3_4 = 0) ∧
    (∀ p, Ω (p + e0_4) = Ω p) ∧
    (∀ p, Ω (p + e1_4) = Ω p) ∧
    (∀ p, Ω (p + e2_4) = Ω p)

lemma periodic_zsmul {E : Type} {f : Euc 4 → E} {v : Euc 4}
    (hper : ∀ p, f (p + v) = f p) (n : ℤ) (p : Euc 4) :
    f (p + (n : ℝ) • v) = f p := by
  refine Int.induction_on n (by simp) (fun k ih => ?_) (fun k ih => ?_)
  · push_cast at ih ⊢; rw [add_smul, one_smul, ← add_assoc, hper, ih]
  · have hstep : p + ((-↑k - 1 : ℤ) : ℝ) • v + v = p + ((-↑k : ℤ) : ℝ) • v := by
      push_cast; rw [sub_smul, one_smul]; abel
    rw [← hper (p + ((-↑k - 1 : ℤ) : ℝ) • v), hstep, ih]

lemma isInv_of_isHorizPerForm_1 {η : Euc 4 → (Euc 4) [⋀^Fin 1]→L[ℝ] ℝ}
    (hη : IsHorizPerForm η) : IsLatticeInvForm Γ4 η := by
  obtain ⟨_, hz, hcurr, hp0, hp1, hp2⟩ := hη
  intro g y
  have hgy : g • y = y + (g.m0 : ℝ) • e0_4 + (g.m1 : ℝ) • e1_4 + (g.m2 : ℝ) • e2_4 +
      ((g.m0 : ℝ) * y 1 + (g.m3 : ℝ)) • e3_4 := by
    ext i; fin_cases i
    · change y 0 + (g.m0 : ℝ) = _; simp [e0_4, e1_4, e2_4, e3_4]
    · change y 1 + (g.m1 : ℝ) = _; simp [e0_4, e1_4, e2_4, e3_4]
    · change y 2 + (g.m2 : ℝ) = _; simp [e0_4, e1_4, e2_4, e3_4]
    · change (y 3 + (g.m0 : ℝ) * y 1) + (g.m3 : ℝ) = _
      simp [e0_4, e1_4, e2_4, e3_4]; ring
  have hη_eq : η (g • y) = η y := by
    rw [hgy, hz, periodic_zsmul hp2, periodic_zsmul hp1, periodic_zsmul hp0]
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, fderiv_smul_Γ4, hη_eq]
  have hlin : linΓ4 g (v 0) = v 0 + ((g.m0 : ℝ) * v 0 1) • e3_4 := by
    ext i; fin_cases i <;> simp [e3_4]
  have hv_eq : (⇑(linΓ4 g) ∘ v) = fun _ => v 0 + ((g.m0 : ℝ) * v 0 1) • e3_4 := by
    funext i; fin_cases i; exact hlin
  rw [hv_eq]
  have hadd := (isBoundedBilinearMap_eval1 4).add_right (η y) (v 0) (((g.m0 : ℝ) * v 0 1) • e3_4)
  have hsm := (isBoundedBilinearMap_eval1 4).smul_right ((g.m0 : ℝ) * v 0 1) (η y) e3_4
  have h0 : η y (fun _ => e3_4) = 0 := by
    have h := congrArg (fun M => M Fin.elim0) (hcurr y)
    have hvec : Matrix.vecCons e3_4 (Fin.elim0 : Fin 0 → Euc 4) = fun _ => e3_4 := by
      funext i; fin_cases i; rfl
    simpa [curryLeft_apply_apply, hvec] using h
  have hv0 : (fun _ : Fin 1 => v 0) = v := by funext i; fin_cases i; rfl
  change η y (fun _ => v 0 + ((g.m0 : ℝ) * v 0 1) • e3_4) = η y v
  dsimp only at hadd hsm
  rw [hadd, hsm, h0, smul_zero, add_zero, hv0]

lemma horizPer_step {Ω : Euc 4 → (Euc 4) [⋀^Fin 2]→L[ℝ] ℝ}
    (hΩ : IsHorizPerForm Ω) (hclosed : extDeriv Ω = 0) (v : Euc 4) (hper : ∀ p, Ω (p + v) = Ω p) :
    let A : Euc 4 → (Euc 4) [⋀^Fin 2]→L[ℝ] ℝ := fun p => ∫ t in (0 : ℝ)..1, Ω (p + t • v)
    let H : Euc 4 → (Euc 4) [⋀^Fin 1]→L[ℝ] ℝ :=
      fun p => ∫ t in (0 : ℝ)..1, (1 - t) • (Ω (p + t • v)).curryLeft v
    IsHorizPerForm A ∧ extDeriv A = 0 ∧ IsHorizPerForm H ∧ extDeriv H = A - Ω ∧
      (∀ (p : Euc 4) (s : ℝ), A (p + s • v) = A p) ∧
      (∀ (w : Euc 4), (∀ (p : Euc 4) (s : ℝ), Ω (p + s • w) = Ω p) →
        ∀ (p : Euc 4) (s : ℝ), A (p + s • w) = A p) := by
  intro A H
  obtain ⟨hΩ_sm, hΩ_z, hΩ_curr, hΩ_0, hΩ_1, hΩ_2⟩ := hΩ
  obtain ⟨hA_sm, hH_sm, hdH, hA_v⟩ := avgCoord_homotopy hΩ_sm hclosed v hper
  have hΩ_pt : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun (x : Euc 4) (t : ℝ) => Ω (x + t • v)) :=
    hΩ_sm.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))
  have hdA : extDeriv A = 0 := by
    funext p
    rw [extDeriv_intervalIntegral_01 hΩ_pt p]
    have h0 : ∀ t : ℝ, extDeriv (fun y => Ω (y + t • v)) p = 0 := fun t => by
      have ha : HasFDerivAt (fun y : Euc 4 => y + t • v) (ContinuousLinearMap.id ℝ (Euc 4)) p :=
        (hasFDerivAt_id p).add_const (t • v)
      have hb : HasFDerivAt Ω (fderiv ℝ Ω (p + t • v)) (p + t • v) :=
        (hΩ_sm.differentiable (by simp) (p + t • v)).hasFDerivAt
      have hfd : fderiv ℝ (fun y => Ω (y + t • v)) p = fderiv ℝ Ω (p + t • v) := by
        simpa [Function.comp_def] using (hb.comp p ha).fderiv
      change ContinuousAlternatingMap.alternatizeUncurryFin
        (fderiv ℝ (fun y => Ω (y + t • v)) p) = 0
      rw [hfd]; exact congrFun hclosed (p + t • v)
    simp [h0]
  have hA_curr : ∀ p, (A p).curryLeft e3_4 = 0 := fun p => by
    let L : ((Euc 4) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ((Euc 4) [⋀^Fin 1]→L[ℝ] ℝ) :=
      (isBoundedLinearMap_curryLeft (d := 4) (k := 1) e3_4).toContinuousLinearMap
    have hint : IntervalIntegrable (fun t : ℝ => Ω (p + t • v)) volume 0 1 :=
      (hΩ_sm.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable 0 1
    change L (∫ t in (0 : ℝ)..1, Ω (p + t • v)) = 0
    rw [← L.intervalIntegral_comp_comm hint]
    have h0 : ∀ t : ℝ, L (Ω (p + t • v)) = 0 := fun t => hΩ_curr (p + t • v)
    simp [h0]
  have hH_curr : ∀ p, (H p).curryLeft e3_4 = 0 := fun p => by
    let L : ((Euc 4) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ((Euc 4) [⋀^Fin 0]→L[ℝ] ℝ) :=
      (isBoundedLinearMap_curryLeft (d := 4) (k := 0) e3_4).toContinuousLinearMap
    have hint : IntervalIntegrable
        (fun t : ℝ => (1 - t) • (Ω (p + t • v)).curryLeft v) volume 0 1 := by
      have hc : Continuous (fun t : ℝ => (1 - t) • (Ω (p + t • v)).curryLeft v) :=
        (continuous_const.sub continuous_id).smul
          ((isBoundedLinearMap_curryLeft (d := 4) (k := 1) v).continuous.comp
            (hΩ_sm.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))))
      exact hc.intervalIntegrable 0 1
    change L (∫ t in (0 : ℝ)..1, (1 - t) • (Ω (p + t • v)).curryLeft v) = 0
    rw [← L.intervalIntegral_comp_comm hint]
    have h0 : ∀ t : ℝ, L ((Ω (p + t • v)).curryLeft v) = 0 := fun t => by
      ext u
      have hu : Matrix.vecCons v (Matrix.vecCons e3_4 u) = ![v, e3_4] := by
        funext i; fin_cases i <;> rfl
      change Ω (p + t • v) (Matrix.vecCons v (Matrix.vecCons e3_4 u)) = 0
      rw [hu, alt2_swap]
      have hz := congrArg (fun M => M (fun _ => v)) (hΩ_curr (p + t • v))
      have hvec : Matrix.vecCons e3_4 (fun _ : Fin 1 => v) = ![e3_4, v] := by
        funext i; fin_cases i <;> rfl
      rw [curryLeft_apply_apply, hvec] at hz
      change Ω (p + t • v) ![e3_4, v] = 0 at hz
      change -(Ω (p + t • v) ![e3_4, v]) = 0
      rw [hz, neg_zero]
    simp [map_smul, h0]
  have hshiftA : ∀ (w : Euc 4), (∀ p, Ω (p + w) = Ω p) → ∀ p, A (p + w) = A p := fun w hw p => by
    dsimp only [A]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [add_right_comm, hw]
  have hshiftH : ∀ (w : Euc 4), (∀ p, Ω (p + w) = Ω p) → ∀ p, H (p + w) = H p := fun w hw p => by
    dsimp only [H]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [add_right_comm, hw]
  refine ⟨⟨hA_sm, fun p s => hshiftA (s • e3_4) (fun q => hΩ_z q s) p, hA_curr,
      hshiftA e0_4 hΩ_0, hshiftA e1_4 hΩ_1, hshiftA e2_4 hΩ_2⟩,
    hdA,
    ⟨hH_sm, fun p s => hshiftH (s • e3_4) (fun q => hΩ_z q s) p, hH_curr,
      hshiftH e0_4 hΩ_0, hshiftH e1_4 hΩ_1, hshiftH e2_4 hΩ_2⟩,
    hdH, hA_v, fun w hw p s => hshiftA (s • w) (fun q => hw q s) p⟩

lemma alt2_add_left (C : (Euc 4) [⋀^Fin 2]→L[ℝ] ℝ) (a b c : Euc 4) :
    C ![a + b, c] = C ![a, c] + C ![b, c] := by
  have h := C.map_update_add ![a, c] (0 : Fin 2) a b
  have h0 : Function.update ![a, c] 0 (a + b) = ![a + b, c] := by ext i; fin_cases i <;> rfl
  have h1 : Function.update ![a, c] 0 a = ![a, c] := by ext i; fin_cases i <;> rfl
  have h2 : Function.update ![a, c] 0 b = ![b, c] := by ext i; fin_cases i <;> rfl
  rwa [h0, h1, h2] at h

lemma alt2_smul_left (C : (Euc 4) [⋀^Fin 2]→L[ℝ] ℝ) (r : ℝ) (a c : Euc 4) :
    C ![r • a, c] = r * C ![a, c] := by
  have h := C.map_update_smul ![a, c] (0 : Fin 2) r a
  have h0 : Function.update ![a, c] 0 (r • a) = ![r • a, c] := by ext i; fin_cases i <;> rfl
  have h1 : Function.update ![a, c] 0 a = ![a, c] := by ext i; fin_cases i <;> rfl
  rw [h0, h1] at h; simpa [smul_eq_mul] using h

lemma alt2_add_right (C : (Euc 4) [⋀^Fin 2]→L[ℝ] ℝ) (a b c : Euc 4) :
    C ![a, b + c] = C ![a, b] + C ![a, c] := by
  rw [alt2_swap C (b + c) a, alt2_add_left, alt2_swap C b a, alt2_swap C c a]; ring

lemma alt2_smul_right (C : (Euc 4) [⋀^Fin 2]→L[ℝ] ℝ) (r : ℝ) (a c : Euc 4) :
    C ![a, r • c] = r * C ![a, c] := by
  rw [alt2_swap, alt2_smul_left, alt2_swap]; ring

lemma alt2_comp_linΓ4_eq (C : (Euc 4) [⋀^Fin 2]→L[ℝ] ℝ) (hz : C.curryLeft e3_4 = 0) (g : Γ4) :
    C.compContinuousLinearMap (linΓ4 g) = C := by
  have h3l : ∀ w : Euc 4, C ![e3_4, w] = 0 := fun w => by
    have h := congrArg (fun M => M (fun _ => w)) hz
    have hvec : Matrix.vecCons e3_4 (fun _ : Fin 1 => w) = ![e3_4, w] := by
      funext i; fin_cases i <;> rfl
    simpa [curryLeft_apply_apply, hvec] using h
  have h3r : ∀ w : Euc 4, C ![w, e3_4] = 0 := fun w => by
    rw [alt2_swap C e3_4 w, h3l, neg_zero]
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hv_eq : ⇑(linΓ4 g) ∘ v = ![v 0 + ((g.m0 : ℝ) * v 0 1) • e3_4,
      v 1 + ((g.m0 : ℝ) * v 1 1) • e3_4] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e3_4]
  have hv_eq2 : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv_eq, alt2_add_left, alt2_add_right, alt2_add_right,
    alt2_smul_left, alt2_smul_right, alt2_smul_right, h3l, h3r, h3r]
  simp only [mul_zero, add_zero]
  rw [← hv_eq2]

lemma const_horiz_2form_expand (C : (Euc 4) [⋀^Fin 2]→L[ℝ] ℝ) (hz : C.curryLeft e3_4 = 0) :
    C = C ![e0_4, e1_4] • wedgeCALM (coord1 4 0) (coord1 4 1) +
        C ![e0_4, e2_4] • wedgeCALM (coord1 4 0) (coord1 4 2) +
        C ![e1_4, e2_4] • wedgeCALM (coord1 4 1) (coord1 4 2) := by
  ext v
  have hv_eq : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  have hexp : ∀ w : Euc 4, w = w 0 • e0_4 + (w 1 • e1_4 + (w 2 • e2_4 + w 3 • e3_4)) := fun w => by
    ext i; fin_cases i <;> simp [e0_4, e1_4, e2_4, e3_4]
  have hdiag : ∀ w : Euc 4, C ![w, w] = 0 := fun w =>
    C.map_eq_zero_of_eq _ (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl (by decide)
  have h3l : ∀ w : Euc 4, C ![e3_4, w] = 0 := fun w => by
    have h := congrArg (fun M => M (fun _ => w)) hz
    have hvec : Matrix.vecCons e3_4 (fun _ : Fin 1 => w) = ![e3_4, w] := by
      ext i; fin_cases i <;> rfl
    simpa [curryLeft_apply_apply, hvec] using h
  have h3r : ∀ w : Euc 4, C ![w, e3_4] = 0 := fun w => by rw [alt2_swap, h3l, neg_zero]
  conv_lhs => rw [hv_eq, hexp (v 0), hexp (v 1)]
  simp only [alt2_add_left, alt2_add_right, alt2_smul_left, alt2_smul_right,
    hdiag, h3l, h3r, alt2_swap C e1_4 e0_4, alt2_swap C e2_4 e0_4, alt2_swap C e2_4 e1_4,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    wedgeCALM_1_1, coord1_apply, smul_eq_mul]
  ring

lemma extDeriv_du4_α3_4 :
    extDeriv (fun p => wedgeCALM (du4 p) (α3_4 p)) =
      fun p => wedgeCALM (dx4 p) (wedgeCALM (dy4 p) (du4 p)) := by
  have hexp : (fun p : Euc 4 => wedgeCALM (du4 p) (α3_4 p)) =
      fun p => wedgeCALM (coord1 4 2) (coord1 4 3) -
        p 0 • wedgeCALM (coord1 4 2) (coord1 4 1) := by
    funext p; ext v
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
      wedgeCALM_1_1, du4, α3_4, coord1_apply, smul_eq_mul]
    ring
  rw [hexp]; funext p; ext v
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Euc 4 => wedgeCALM (coord1 4 2) (coord1 4 3)) :=
    contDiff_const
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Euc 4 =>
      x 0 • wedgeCALM (coord1 4 2) (coord1 4 1)) :=
    contDiff_fun_smul
      ((EuclideanSpace.proj (0 : Fin 4) : Euc 4 →L[ℝ] ℝ).contDiff (n := (⊤ : ℕ∞)))
      (contDiff_const (c := wedgeCALM (coord1 4 2) (coord1 4 1)))
  rw [extDeriv_fun_sub (h0.differentiable (by simp) p) (h1.differentiable (by simp) p),
    extDeriv_const, zero_sub, ContinuousAlternatingMap.neg_apply, extDeriv_coord_smul_const,
    Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Fin.val_two, even_two, Even.neg_pow, one_pow, wedgeCALM_1_2, wedgeCALM_1_1,
    dx4, dy4, du4, coord1_apply]
  have hr0 : Fin.removeNth (0 : Fin 3) v = ![v 1, v 2] := by ext i; fin_cases i <;> rfl
  have hr1 : Fin.removeNth (1 : Fin 3) v = ![v 0, v 2] := by ext i; fin_cases i <;> rfl
  have hr2 : Fin.removeNth (2 : Fin 3) v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hr0, hr1, hr2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma extDeriv_dx4_α3_4 : extDeriv (fun p => wedgeCALM (dx4 p) (α3_4 p)) = 0 := by
  have hexp : (fun p : Euc 4 => wedgeCALM (dx4 p) (α3_4 p)) =
      fun p => wedgeCALM (coord1 4 0) (coord1 4 3) -
        p 0 • wedgeCALM (coord1 4 0) (coord1 4 1) := by
    funext p; ext v
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
      wedgeCALM_1_1, dx4, α3_4, coord1_apply, smul_eq_mul]
    ring
  rw [hexp]; funext p; ext v
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Euc 4 => wedgeCALM (coord1 4 0) (coord1 4 3)) :=
    contDiff_const
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Euc 4 =>
      x 0 • wedgeCALM (coord1 4 0) (coord1 4 1)) :=
    contDiff_fun_smul
      ((EuclideanSpace.proj (0 : Fin 4) : Euc 4 →L[ℝ] ℝ).contDiff (n := (⊤ : ℕ∞)))
      (contDiff_const (c := wedgeCALM (coord1 4 0) (coord1 4 1)))
  rw [extDeriv_fun_sub (h0.differentiable (by simp) p) (h1.differentiable (by simp) p),
    extDeriv_const, zero_sub, ContinuousAlternatingMap.neg_apply, extDeriv_coord_smul_const,
    Fin.sum_univ_three]
  have hz0 : (0 : Euc 4 → (Euc 4) [⋀^Fin 3]→L[ℝ] ℝ) p v = 0 := rfl
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Fin.val_two, even_two, Even.neg_pow, one_pow, wedgeCALM_1_1, coord1_apply, hz0]
  have hr0 : Fin.removeNth (0 : Fin 3) v = ![v 1, v 2] := by ext i; fin_cases i <;> rfl
  have hr1 : Fin.removeNth (1 : Fin 3) v = ![v 0, v 2] := by ext i; fin_cases i <;> rfl
  have hr2 : Fin.removeNth (2 : Fin 3) v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hr0, hr1, hr2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma extDeriv_dy4_α3_4 : extDeriv (fun p => wedgeCALM (dy4 p) (α3_4 p)) = 0 := by
  have hc : (fun p : Euc 4 => wedgeCALM (dy4 p) (α3_4 p)) =
      fun _ => wedgeCALM (coord1 4 1) (coord1 4 3) := by
    funext p; ext v
    simp only [wedgeCALM_1_1, dy4, α3_4, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, coord1_apply, smul_eq_mul]
    ring
  rw [hc]; funext p
  change ContinuousAlternatingMap.alternatizeUncurryFin
    (fderiv ℝ (fun _ : Euc 4 => wedgeCALM (coord1 4 1) (coord1 4 3)) p) = 0
  rw [fderiv_const_apply]; ext v; simp [alternatizeUncurryFin_apply]

lemma extDeriv_f_smul_α3_4 {f : Euc 4 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : Euc 4)
    (v : Fin 2 → Euc 4) :
    extDeriv (fun x => f x • α3_4 x) p v =
      (fderiv ℝ f p (v 0) * α3_4 p (fun _ => v 1) - fderiv ℝ f p (v 1) * α3_4 p (fun _ => v 0)) -
        f p * wedgeCALM (dx4 p) (dy4 p) v := by
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun x : Euc 4 => f x • α3_4 x) := hf.smul contDiff_α3_4
  rw [extDeriv_apply (hsm.differentiable (by simp) p), Fin.sum_univ_two]
  have hr0 : Fin.removeNth (0 : Fin 2) v = fun _ => v 1 := by ext i; fin_cases i; rfl
  have hr1 : Fin.removeNth (1 : Fin 2) v = fun _ => v 0 := by ext i; fin_cases i; rfl
  rw [hr0, hr1]
  have hterm : ∀ w u : Euc 4, fderiv ℝ (fun x : Euc 4 => (f x • α3_4 x) (fun _ => w)) p u =
      fderiv ℝ f p u * (w 3 - p 0 * w 1) - f p * (u 0 * w 1) := by
    intro w u
    have heq : (fun x : Euc 4 => (f x • α3_4 x) (fun _ => w)) =
        fun x => f x * (w 3 - (EuclideanSpace.proj (0 : Fin 4) : Euc 4 →L[ℝ] ℝ) x * w 1) := by
      funext x; rfl
    rw [heq]
    have h1 : HasFDerivAt f (fderiv ℝ f p) p := (hf.differentiable (by simp) p).hasFDerivAt
    have h2 : HasFDerivAt (fun x : Euc 4 => w 3 - x 0 * w 1)
        (-(w 1) • (EuclideanSpace.proj (0 : Fin 4) : Euc 4 →L[ℝ] ℝ)) p := by
      have hp0 : HasFDerivAt (EuclideanSpace.proj (0 : Fin 4) : Euc 4 →L[ℝ] ℝ)
          (EuclideanSpace.proj (0 : Fin 4) : Euc 4 →L[ℝ] ℝ) p := ContinuousLinearMap.hasFDerivAt _
      have heq' : (fun x : Euc 4 => w 3 - x 0 * w 1) =
          fun x => w 3 + (-(w 1)) • ((EuclideanSpace.proj (0 : Fin 4) : Euc 4 →L[ℝ] ℝ) x) := by
        funext x; simp [smul_eq_mul]; ring
      rw [heq']
      exact (hp0.const_smul (-(w 1))).const_add (w 3)
    have hfd : fderiv ℝ
        (fun x : Euc 4 =>
          f x * (w 3 - (EuclideanSpace.proj (0 : Fin 4) : Euc 4 →L[ℝ] ℝ) x * w 1)) p =
        f p • (-(w 1) • (EuclideanSpace.proj (0 : Fin 4) : Euc 4 →L[ℝ] ℝ)) +
          (w 3 - p 0 * w 1) • fderiv ℝ f p := (h1.mul h2).fderiv
    rw [hfd]
    have hp0u : (EuclideanSpace.proj (0 : Fin 4) : Euc 4 →L[ℝ] ℝ) u = u 0 := rfl
    simp only [_root_.add_apply, _root_.smul_apply, hp0u, smul_eq_mul]
    ring
  rw [hterm (v 1) (v 0), hterm (v 0) (v 1)]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    wedgeCALM_1_1, dx4, dy4, α3_4, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, coord1_apply, smul_eq_mul]
  ring

lemma avg3_extDeriv_eq_zero {Ω : Euc 4 → (Euc 4) [⋀^Fin 2]→L[ℝ] ℝ} (hΩ : IsHorizPerForm Ω) :
    avg3 (fun p => extDeriv Ω p ![e0_4, e1_4, e2_4]) = 0 := by
  obtain ⟨hΩ_sm, _, _, hΩ_0, hΩ_1, hΩ_2⟩ := hΩ
  have hsplit : (fun p : Euc 4 => extDeriv Ω p ![e0_4, e1_4, e2_4]) = fun p =>
      fderiv ℝ (fun x => Ω x ![e1_4, e2_4]) p e0_4 +
        (-fderiv ℝ (fun x => Ω x ![e0_4, e2_4]) p e1_4 +
          fderiv ℝ (fun x => Ω x ![e0_4, e1_4]) p e2_4) := by
    funext p
    rw [extDeriv_apply (hΩ_sm.differentiable (by simp) p), Fin.sum_univ_three]
    have hr0 : Fin.removeNth (0 : Fin 3) ![e0_4, e1_4, e2_4] = ![e1_4, e2_4] := by
      ext i; fin_cases i <;> rfl
    have hr1 : Fin.removeNth (1 : Fin 3) ![e0_4, e1_4, e2_4] = ![e0_4, e2_4] := by
      ext i; fin_cases i <;> rfl
    have hr2 : Fin.removeNth (2 : Fin 3) ![e0_4, e1_4, e2_4] = ![e0_4, e1_4] := by
      ext i; fin_cases i <;> rfl
    simp only [hr0, hr1, hr2, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      Fin.val_two, even_two, Even.neg_pow, one_pow, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hsm_ev : ∀ w0 w1 : Euc 4, ContDiff ℝ (⊤ : ℕ∞) (fun x : Euc 4 => Ω x ![w0, w1]) := by
    intro w0 w1
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Euc 4 => (Ω x).curryLeft w0) :=
      ((isBoundedLinearMap_curryLeft (d := 4) (k := 1) w0).contDiff.of_le le_top).comp hΩ_sm
    have h2 := contDiff_bilin_comp (isBoundedBilinearMap_eval1 4) h1 (contDiff_const (c := w1))
    dsimp only at h2
    have heq : (fun x : Euc 4 => ((Ω x).curryLeft w0) (fun _ => w1)) = fun x => Ω x ![w0, w1] := by
      funext x; change Ω x (Matrix.vecCons w0 (fun _ => w1)) = _
      congr 1; ext i; fin_cases i <;> rfl
    rwa [heq] at h2
  have hsm_d : ∀ w0 w1 u : Euc 4,
      ContDiff ℝ (⊤ : ℕ∞) (fun p : Euc 4 => fderiv ℝ (fun x => Ω x ![w0, w1]) p u) := fun w0 w1 u =>
    ((ContinuousLinearMap.apply ℝ ℝ u).contDiff (n := (⊤ : ℕ∞))).comp
      ((hsm_ev w0 w1).fderiv_right (by norm_cast))
  have hd0 := hsm_d e1_4 e2_4 e0_4
  have hd1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Euc 4 => -fderiv ℝ (fun x => Ω x ![e0_4, e2_4]) p e1_4) :=
    (hsm_d e0_4 e2_4 e1_4).neg
  have hd2 := hsm_d e0_4 e1_4 e2_4
  have hd12 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Euc 4 =>
      -fderiv ℝ (fun x => Ω x ![e0_4, e2_4]) p e1_4 +
        fderiv ℝ (fun x => Ω x ![e0_4, e1_4]) p e2_4) := hd1.add hd2
  rw [hsplit, avg3_add hd0 hd12, avg3_add hd1 hd2, avg3_neg,
    avg3_partial_x_eq_zero (hsm_ev e1_4 e2_4) (fun p => by rw [hΩ_0 p]),
    avg3_partial_y_eq_zero (hsm_ev e0_4 e2_4) (fun p => by rw [hΩ_1 p]),
    avg3_partial_u_eq_zero (hsm_ev e0_4 e1_4) (fun p => by rw [hΩ_2 p])]
  ring

lemma horizPer_reduce_const {Ω : Euc 4 → (Euc 4) [⋀^Fin 2]→L[ℝ] ℝ}
    (hΩ : IsHorizPerForm Ω) (hclosed : extDeriv Ω = 0) :
    ∃ (C : (Euc 4) [⋀^Fin 2]→L[ℝ] ℝ) (H : Euc 4 → (Euc 4) [⋀^Fin 1]→L[ℝ] ℝ),
      C.curryLeft e3_4 = 0 ∧ ContDiff ℝ (⊤ : ℕ∞) H ∧ IsLatticeInvForm Γ4 H ∧
        ∀ p, Ω p = C - extDeriv H p := by
  let β1 : Euc 4 → (Euc 4) [⋀^Fin 2]→L[ℝ] ℝ := fun p => ∫ t in (0 : ℝ)..1, Ω (p + t • e0_4)
  let H0 : Euc 4 → (Euc 4) [⋀^Fin 1]→L[ℝ] ℝ :=
    fun p => ∫ t in (0 : ℝ)..1, (1 - t) • (Ω (p + t • e0_4)).curryLeft e0_4
  obtain ⟨hβ1_h, hβ1_cl, hH0_h, hdH0, hβ1_0, _⟩ := horizPer_step hΩ hclosed e0_4 hΩ.2.2.2.1
  let β2 : Euc 4 → (Euc 4) [⋀^Fin 2]→L[ℝ] ℝ := fun p => ∫ t in (0 : ℝ)..1, β1 (p + t • e1_4)
  let H1 : Euc 4 → (Euc 4) [⋀^Fin 1]→L[ℝ] ℝ :=
    fun p => ∫ t in (0 : ℝ)..1, (1 - t) • (β1 (p + t • e1_4)).curryLeft e1_4
  obtain ⟨hβ2_h, hβ2_cl, hH1_h, hdH1, hβ2_1, hβ2_keep⟩ :=
    horizPer_step hβ1_h hβ1_cl e1_4 hβ1_h.2.2.2.2.1
  have hβ2_0 : ∀ (p : Euc 4) (s : ℝ), β2 (p + s • e0_4) = β2 p := hβ2_keep e0_4 hβ1_0
  let β3 : Euc 4 → (Euc 4) [⋀^Fin 2]→L[ℝ] ℝ := fun p => ∫ t in (0 : ℝ)..1, β2 (p + t • e2_4)
  let H2 : Euc 4 → (Euc 4) [⋀^Fin 1]→L[ℝ] ℝ :=
    fun p => ∫ t in (0 : ℝ)..1, (1 - t) • (β2 (p + t • e2_4)).curryLeft e2_4
  obtain ⟨hβ3_h, _, hH2_h, hdH2, hβ3_2, hβ3_keep⟩ :=
    horizPer_step hβ2_h hβ2_cl e2_4 hβ2_h.2.2.2.2.2
  have hβ3_0 : ∀ (p : Euc 4) (s : ℝ), β3 (p + s • e0_4) = β3 p := hβ3_keep e0_4 hβ2_0
  have hβ3_1 : ∀ (p : Euc 4) (s : ℝ), β3 (p + s • e1_4) = β3 p := hβ3_keep e1_4 hβ2_1
  have hβ3_const : ∀ p : Euc 4, β3 p = β3 0 := fun p => by
    have hp : p = (0 : Euc 4) + p 0 • e0_4 + p 1 • e1_4 + p 2 • e2_4 + p 3 • e3_4 := by
      ext i; fin_cases i <;> simp [e0_4, e1_4, e2_4, e3_4]
    have hβ3_z : ∀ (q : Euc 4) (s : ℝ), β3 (q + s • e3_4) = β3 q := hβ3_h.2.1
    have hβ3_2' : ∀ (q : Euc 4) (s : ℝ), β3 (q + s • e2_4) = β3 q := hβ3_2
    conv_lhs => rw [hp]
    rw [hβ3_z, hβ3_2', hβ3_1, hβ3_0]
  let H : Euc 4 → (Euc 4) [⋀^Fin 1]→L[ℝ] ℝ := fun p => H0 p + H1 p + H2 p
  have hH_sm : ContDiff ℝ (⊤ : ℕ∞) H := (hH0_h.1.add hH1_h.1).add hH2_h.1
  have hH_inv : IsLatticeInvForm Γ4 H := by
    intro g y; ext v
    have i0 := congrArg (fun M => M v) (isInv_of_isHorizPerForm_1 hH0_h g y)
    have i1 := congrArg (fun M => M v) (isInv_of_isHorizPerForm_1 hH1_h g y)
    have i2 := congrArg (fun M => M v) (isInv_of_isHorizPerForm_1 hH2_h g y)
    simp only [H, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.add_apply] at i0 i1 i2 ⊢
    rw [i0, i1, i2]
  refine ⟨β3 0, H, hβ3_h.2.2.1 0, hH_sm, hH_inv, fun p => ?_⟩
  have hdH : extDeriv H p = extDeriv H0 p + extDeriv H1 p + extDeriv H2 p := by
    change extDeriv (fun x => H0 x + H1 x + H2 x) p = _
    rw [extDeriv_fun_add ((hH0_h.1.add hH1_h.1).differentiable (by simp) p)
        (hH2_h.1.differentiable (by simp) p),
      extDeriv_fun_add (hH0_h.1.differentiable (by simp) p) (hH1_h.1.differentiable (by simp) p)]
  have h0p : extDeriv H0 p = β1 p - Ω p := congrFun hdH0 p
  have h1p : extDeriv H1 p = β2 p - β1 p := congrFun hdH1 p
  have h2p : extDeriv H2 p = β3 p - β2 p := congrFun hdH2 p
  ext v
  have ha := congrArg (fun M => M v) hdH
  have h0v := congrArg (fun M => M v) h0p
  have h1v := congrArg (fun M => M v) h1p
  have h2v := congrArg (fun M => M v) h2p
  have h3v := congrArg (fun M => M v) (hβ3_const p)
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply]
    at ha h0v h1v h2v h3v ⊢
  linarith

lemma nil4_H2_avg_z {α : Euc 4 → (Euc 4) [⋀^Fin 2]→L[ℝ] ℝ}
    (hα : ContDiff ℝ (⊤ : ℕ∞) α) (hcl : extDeriv α = 0) (hα_inv : IsLatticeInvForm Γ4 α) :
    ∃ (A_z : Euc 4 → (Euc 4) [⋀^Fin 2]→L[ℝ] ℝ) (H_z : Euc 4 → (Euc 4) [⋀^Fin 1]→L[ℝ] ℝ),
      ContDiff ℝ (⊤ : ℕ∞) A_z ∧ extDeriv A_z = 0 ∧ IsLatticeInvForm Γ4 A_z ∧
      (∀ (p : Euc 4) (s : ℝ), A_z (p + s • e3_4) = A_z p) ∧
      ContDiff ℝ (⊤ : ℕ∞) H_z ∧ IsLatticeInvForm Γ4 H_z ∧ extDeriv H_z = A_z - α := by
  have hα_per_z : ∀ p, α (p + e3_4) = α p := fun p => by
    have h := hα_inv ⟨0, 0, 0, 1⟩ p
    have hg : (⟨0, 0, 0, 1⟩ : Γ4) • p = p + e3_4 := by
      ext i; fin_cases i <;> simp [HSMul.hSMul, SMul.smul, constΓ4, e3_4]
    have hlin : fderiv ℝ (fun z : Euc 4 => (⟨0, 0, 0, 1⟩ : Γ4) • z) p =
        ContinuousLinearMap.id ℝ (Euc 4) := by
      rw [fderiv_smul_Γ4]; ext q i; fin_cases i <;> simp [linΓ4]
    rw [hg, hlin] at h
    ext v; exact congrArg (fun M => M v) h
  let A_z : Euc 4 → (Euc 4) [⋀^Fin 2]→L[ℝ] ℝ := fun p => ∫ t in (0 : ℝ)..1, α (p + t • e3_4)
  let H_z : Euc 4 → (Euc 4) [⋀^Fin 1]→L[ℝ] ℝ :=
    fun p => ∫ t in (0 : ℝ)..1, (1 - t) • (α (p + t • e3_4)).curryLeft e3_4
  obtain ⟨hAz_sm, hHz_sm, hdHz, hAz_indep⟩ := avgCoord_homotopy hα hcl e3_4 hα_per_z
  have hAz_cl : extDeriv A_z = 0 := by
    have hpt : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun (x : Euc 4) (t : ℝ) => α (x + t • e3_4)) :=
      hα.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))
    funext p
    rw [extDeriv_intervalIntegral_01 hpt p]
    have h0 : ∀ t : ℝ, extDeriv (fun y => α (y + t • e3_4)) p = 0 := fun t => by
      have ha : HasFDerivAt (fun y : Euc 4 => y + t • e3_4) (ContinuousLinearMap.id ℝ (Euc 4)) p :=
        (hasFDerivAt_id p).add_const (t • e3_4)
      have hb : HasFDerivAt α (fderiv ℝ α (p + t • e3_4)) (p + t • e3_4) :=
        (hα.differentiable (by simp) (p + t • e3_4)).hasFDerivAt
      have hfd : fderiv ℝ (fun y => α (y + t • e3_4)) p = fderiv ℝ α (p + t • e3_4) := by
        simpa [Function.comp_def] using (hb.comp p ha).fderiv
      change ContinuousAlternatingMap.alternatizeUncurryFin
        (fderiv ℝ (fun y => α (y + t • e3_4)) p) = 0
      rw [hfd]; exact congrFun hcl (p + t • e3_4)
    simp [h0]
  have hsmul_e3 : ∀ (g : Γ4) (p : Euc 4) (t : ℝ), g • (p + t • e3_4) = g • p + t • e3_4 := by
    intro g p t; ext i; fin_cases i
    · change (p 0 + t * 0) + (g.m0 : ℝ) = (p 0 + (g.m0 : ℝ)) + t * 0; ring
    · change (p 1 + t * 0) + (g.m1 : ℝ) = (p 1 + (g.m1 : ℝ)) + t * 0; ring
    · change (p 2 + t * 0) + (g.m2 : ℝ) = (p 2 + (g.m2 : ℝ)) + t * 0; ring
    · change ((p 3 + t * 1) + (g.m0 : ℝ) * (p 1 + t * 0)) + (g.m3 : ℝ) =
        ((p 3 + (g.m0 : ℝ) * p 1) + (g.m3 : ℝ)) + t * 1; ring
  have hlin_e3 : ∀ g : Γ4, linΓ4 g e3_4 = e3_4 := fun g => by ext i; fin_cases i <;> simp [e3_4]
  have hAz_inv : IsLatticeInvForm Γ4 A_z := by
    intro g y
    rw [fderiv_smul_Γ4]
    have hBL : IsBoundedLinearMap ℝ
        (fun ω : (Euc 4) [⋀^Fin 2]→L[ℝ] ℝ => ω.compContinuousLinearMap (linΓ4 g)) :=
      { map_add := fun _ _ => rfl
        map_smul := fun _ _ => rfl
        bound := ⟨‖linΓ4 g‖ ^ 2 + 1, by positivity, fun ω => by
          have := ω.norm_compContinuousLinearMap_le (linΓ4 g)
          rw [Fintype.card_fin] at this
          nlinarith [norm_nonneg ω]⟩ }
    let L := hBL.toContinuousLinearMap
    have hint : IntervalIntegrable (fun t : ℝ => α (g • y + t • e3_4)) volume 0 1 :=
      (hα.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable 0 1
    change L (∫ t in (0 : ℝ)..1, α (g • y + t • e3_4)) = ∫ t in (0 : ℝ)..1, α (y + t • e3_4)
    rw [← L.intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun t _ => ?_
    change (α (g • y + t • e3_4)).compContinuousLinearMap (linΓ4 g) = α (y + t • e3_4)
    rw [← hsmul_e3, ← fderiv_smul_Γ4 g (y + t • e3_4)]
    exact hα_inv g (y + t • e3_4)
  have hHz_inv : IsLatticeInvForm Γ4 H_z := by
    intro g y
    rw [fderiv_smul_Γ4]
    have hBL : IsBoundedLinearMap ℝ
        (fun ω : (Euc 4) [⋀^Fin 1]→L[ℝ] ℝ => ω.compContinuousLinearMap (linΓ4 g)) :=
      { map_add := fun _ _ => rfl
        map_smul := fun _ _ => rfl
        bound := ⟨‖linΓ4 g‖ + 1, by positivity, fun ω => by
          have := ω.norm_compContinuousLinearMap_le (linΓ4 g)
          rw [Fintype.card_fin, pow_one] at this
          nlinarith [norm_nonneg ω]⟩ }
    let L := hBL.toContinuousLinearMap
    have hint : IntervalIntegrable
        (fun t : ℝ => (1 - t) • (α (g • y + t • e3_4)).curryLeft e3_4) volume 0 1 := by
      have hc : Continuous (fun t : ℝ => (1 - t) • (α (g • y + t • e3_4)).curryLeft e3_4) :=
        (continuous_const.sub continuous_id).smul
          ((isBoundedLinearMap_curryLeft (d := 4) (k := 1) e3_4).continuous.comp
            (hα.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))))
      exact hc.intervalIntegrable 0 1
    change L (∫ t in (0 : ℝ)..1, (1 - t) • (α (g • y + t • e3_4)).curryLeft e3_4) =
      ∫ t in (0 : ℝ)..1, (1 - t) • (α (y + t • e3_4)).curryLeft e3_4
    rw [← L.intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ext v
    change (1 - t) * α (g • y + t • e3_4) (Matrix.vecCons e3_4 (⇑(linΓ4 g) ∘ v)) =
      (1 - t) * α (y + t • e3_4) (Matrix.vecCons e3_4 v)
    congr 1
    have hvec : Matrix.vecCons e3_4 (⇑(linΓ4 g) ∘ v) = ⇑(linΓ4 g) ∘ Matrix.vecCons e3_4 v := by
      ext i; fin_cases i
      · simp [hlin_e3]
      · rfl
    rw [hvec, ← hsmul_e3]
    have hi := congrArg (fun M => M (Matrix.vecCons e3_4 v)) (hα_inv g (y + t • e3_4))
    rwa [ContinuousAlternatingMap.compContinuousLinearMap_apply, fderiv_smul_Γ4] at hi
  exact ⟨A_z, H_z, hAz_sm, hAz_cl, hAz_inv, hAz_indep, hHz_sm, hHz_inv, hdHz⟩

lemma nil4_H2_horiz_decomp {A_z : Euc 4 → (Euc 4) [⋀^Fin 2]→L[ℝ] ℝ}
    (hAz_sm : ContDiff ℝ (⊤ : ℕ∞) A_z) (hAz_cl : extDeriv A_z = 0)
    (hAz_inv : IsLatticeInvForm Γ4 A_z)
    (hAz_indep : ∀ (p : Euc 4) (s : ℝ), A_z (p + s • e3_4) = A_z p) :
    ∃ (c0 c1 : ℝ) (f : Euc 4 → ℝ) (β' : Euc 4 → (Euc 4) [⋀^Fin 2]→L[ℝ] ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ (g : Γ4) (p : Euc 4), f (g • p) = f p) ∧
      IsHorizPerForm β' ∧ extDeriv β' = 0 ∧
      ∀ p : Euc 4, A_z p + extDeriv (fun x => f x • α3_4 x) p =
        β' p - c0 • wedgeCALM (dx4 p) (α3_4 p) - c1 • wedgeCALM (dy4 p) (α3_4 p) := by
  have hlin_e3 : ∀ g : Γ4, linΓ4 g e3_4 = e3_4 := fun g => by ext i; fin_cases i <;> simp [e3_4]
  let γ : Euc 4 → (Euc 4) [⋀^Fin 1]→L[ℝ] ℝ := fun p => (A_z p).curryLeft e3_4
  have hγ_sm : ContDiff ℝ (⊤ : ℕ∞) γ :=
    ((isBoundedLinearMap_curryLeft (d := 4) (k := 1) e3_4).contDiff.of_le le_top).comp hAz_sm
  have hγ_cl : extDeriv γ = 0 := by
    funext p
    have hcart := cartan_const_vector hAz_sm e3_4 p
    have hcl_p : extDeriv A_z p = 0 := by rw [hAz_cl]; rfl
    rw [hcl_p, curryLeft_zero, zero_apply, add_zero] at hcart
    have hfd0 : fderiv ℝ A_z p e3_4 = 0 := by
      have h1 : HasDerivAt (fun s : ℝ => p + s • e3_4) e3_4 (0 : ℝ) := by
        simpa using (hasDerivAt_const (0 : ℝ) p).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const e3_4)
      have hAz_d : HasFDerivAt A_z (fderiv ℝ A_z (p + (0 : ℝ) • e3_4)) (p + (0 : ℝ) • e3_4) :=
        (hAz_sm.differentiable (by simp) _).hasFDerivAt
      have h2 := hAz_d.comp_hasDerivAt (0 : ℝ) h1
      simp only [zero_smul, add_zero] at h2
      have hconst : (fun s : ℝ => A_z (p + s • e3_4)) = fun _ => A_z p :=
        funext fun s => hAz_indep p s
      change HasDerivAt (fun s : ℝ => A_z (p + s • e3_4)) (fderiv ℝ A_z p e3_4) 0 at h2
      rw [hconst] at h2
      exact h2.unique (hasDerivAt_const (0 : ℝ) (A_z p))
    exact hcart.trans hfd0
  have hγ_inv : IsLatticeInvForm Γ4 γ := by
    intro g y; ext v
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, fderiv_smul_Γ4]
    change A_z (g • y) (Matrix.vecCons e3_4 (⇑(linΓ4 g) ∘ v)) = A_z y (Matrix.vecCons e3_4 v)
    have hvec : Matrix.vecCons e3_4 (⇑(linΓ4 g) ∘ v) = ⇑(linΓ4 g) ∘ Matrix.vecCons e3_4 v := by
      ext i; fin_cases i
      · simp [hlin_e3]
      · rfl
    rw [hvec]
    have hi := congrArg (fun M => M (Matrix.vecCons e3_4 v)) (hAz_inv g y)
    rwa [ContinuousAlternatingMap.compContinuousLinearMap_apply, fderiv_smul_Γ4] at hi
  obtain ⟨c0, c1, c2, f, hf_sm, hf_inv, hf_d⟩ := nil4_closed_1form_decomp hγ_sm hγ_cl hγ_inv
  have hf_indep_z : ∀ (p : Euc 4) (s : ℝ), f (p + s • e3_4) = f p := by
    intro p s
    have hderiv : ∀ t : ℝ, HasDerivAt (fun r : ℝ => f (p + r • e3_4)) 0 t := fun t => by
      have h1 : HasDerivAt (fun r : ℝ => p + r • e3_4) e3_4 t := by
        simpa using (hasDerivAt_const t p).fun_add ((hasDerivAt_id' t).smul_const e3_4)
      have h2 := ((hf_sm.differentiable (by simp) (p + t • e3_4)).hasFDerivAt).comp_hasDerivAt t h1
      have hfd0 : fderiv ℝ f (p + t • e3_4) e3_4 = 0 := by
        have hγ0 : γ (p + t • e3_4) (fun _ => e3_4) = 0 :=
          (A_z (p + t • e3_4)).map_eq_zero_of_eq _ (i := (0 : Fin 2)) (j := (1 : Fin 2))
            rfl (by decide)
        have hd := hf_d (p + t • e3_4) e3_4
        have he0 : e3_4 0 = 0 := rfl
        have he1 : e3_4 1 = 0 := rfl
        have he2 : e3_4 2 = 0 := rfl
        rw [he0, he1, he2] at hd
        linarith
      rwa [hfd0] at h2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r : ℝ => f (p + r • e3_4))
      (a := (0 : ℝ)) (b := s) (fun t _ => hderiv t) (continuous_const.intervalIntegrable 0 s)
    simp only [intervalIntegral.integral_zero, zero_smul, add_zero] at hftc
    linarith
  let β' : Euc 4 → (Euc 4) [⋀^Fin 2]→L[ℝ] ℝ :=
    fun p => A_z p + wedgeCALM (γ p) (α3_4 p) - f p • wedgeCALM (dx4 p) (dy4 p)
  have hβ'_sm : ContDiff ℝ (⊤ : ℕ∞) β' :=
    (hAz_sm.add (contDiff_wedgeCALM hγ_sm contDiff_α3_4)).sub
      (contDiff_fun_smul hf_sm (contDiff_const (c := wedgeCALM (coord1 4 0) (coord1 4 1))))
  have hβ'_eq : (fun p => A_z p + extDeriv (fun x => f x • α3_4 x) p) =
      fun p => β' p - c0 • wedgeCALM (dx4 p) (α3_4 p) - c1 • wedgeCALM (dy4 p) (α3_4 p) -
        c2 • wedgeCALM (du4 p) (α3_4 p) := by
    funext p; ext v
    simp only [β', ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, extDeriv_f_smul_α3_4 hf_sm, wedgeCALM_1_1,
      dx4, dy4, du4, coord1_apply, smul_eq_mul, hf_d p (v 0), hf_d p (v 1)]
    ring
  have hsm_dxα : ContDiff ℝ (⊤ : ℕ∞) (fun p => wedgeCALM (dx4 p) (α3_4 p)) :=
    contDiff_wedgeCALM (contDiff_const (c := coord1 4 0)) contDiff_α3_4
  have hsm_dyα : ContDiff ℝ (⊤ : ℕ∞) (fun p => wedgeCALM (dy4 p) (α3_4 p)) :=
    contDiff_wedgeCALM (contDiff_const (c := coord1 4 1)) contDiff_α3_4
  have hsm_duα : ContDiff ℝ (⊤ : ℕ∞) (fun p => wedgeCALM (du4 p) (α3_4 p)) :=
    contDiff_wedgeCALM (contDiff_const (c := coord1 4 2)) contDiff_α3_4
  have hβ'_ext : extDeriv β' = fun p => c2 • wedgeCALM (dx4 p) (wedgeCALM (dy4 p) (du4 p)) := by
    have hsm_fα : ContDiff ℝ (⊤ : ℕ∞) (fun x : Euc 4 => f x • α3_4 x) :=
      contDiff_fun_smul hf_sm contDiff_α3_4
    have hdd : extDeriv (extDeriv (fun x : Euc 4 => f x • α3_4 x)) = 0 := by
      funext p
      exact extDeriv_extDeriv_apply hsm_fα.contDiffAt
        (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
    have hsm_dfα : ContDiff ℝ (⊤ : ℕ∞) (extDeriv (fun x : Euc 4 => f x • α3_4 x)) := by
      have heq : extDeriv (fun x : Euc 4 => f x • α3_4 x) =
          fun p => β' p - c0 • wedgeCALM (dx4 p) (α3_4 p) - c1 • wedgeCALM (dy4 p) (α3_4 p) -
            c2 • wedgeCALM (du4 p) (α3_4 p) - A_z p := by
        funext p; exact eq_sub_of_add_eq' (congrFun hβ'_eq p)
      rw [heq]
      exact (((hβ'_sm.sub (contDiff_const_smul c0 hsm_dxα)).sub
        (contDiff_const_smul c1 hsm_dyα)).sub
        (contDiff_const_smul c2 hsm_duα)).sub hAz_sm
    have hlhs : extDeriv (fun p => A_z p + extDeriv (fun x => f x • α3_4 x) p) = 0 := by
      funext p
      rw [extDeriv_fun_add (hAz_sm.differentiable (by simp) p) (hsm_dfα.differentiable (by simp) p),
        congrFun hAz_cl p, congrFun hdd p]
      exact add_zero (0 : (Euc 4) [⋀^Fin 3]→L[ℝ] ℝ)
    have hsm0 : ContDiff ℝ (⊤ : ℕ∞) (fun p => c0 • wedgeCALM (dx4 p) (α3_4 p)) :=
      contDiff_const_smul c0 hsm_dxα
    have hsm1 : ContDiff ℝ (⊤ : ℕ∞) (fun p => c1 • wedgeCALM (dy4 p) (α3_4 p)) :=
      contDiff_const_smul c1 hsm_dyα
    have hsm2 : ContDiff ℝ (⊤ : ℕ∞) (fun p => c2 • wedgeCALM (du4 p) (α3_4 p)) :=
      contDiff_const_smul c2 hsm_duα
    funext p
    have h0 := congrFun (hβ'_eq ▸ hlhs) p
    rw [extDeriv_fun_sub (((hβ'_sm.sub hsm0).sub hsm1).differentiable (by simp) p)
        (hsm2.differentiable (by simp) p),
      extDeriv_fun_sub ((hβ'_sm.sub hsm0).differentiable (by simp) p)
        (hsm1.differentiable (by simp) p),
      extDeriv_fun_sub (hβ'_sm.differentiable (by simp) p) (hsm0.differentiable (by simp) p),
      extDeriv_fun_const_smul c0, extDeriv_fun_const_smul c1, extDeriv_fun_const_smul c2,
      extDeriv_dx4_α3_4, extDeriv_dy4_α3_4, extDeriv_du4_α3_4] at h0
    simp only [Pi.zero_apply, smul_zero, sub_zero] at h0
    exact eq_of_sub_eq_zero h0
  have hβ'_curr : ∀ p, (β' p).curryLeft e3_4 = 0 := fun p => by
    ext v
    have hvec : Matrix.vecCons e3_4 v = ![e3_4, v 0] := by funext i; fin_cases i <;> rfl
    rw [curryLeft_apply_apply, hvec]
    change A_z p ![e3_4, v 0] + wedgeCALM (γ p) (α3_4 p) ![e3_4, v 0] -
      f p * wedgeCALM (dx4 p) (dy4 p) ![e3_4, v 0] = 0
    have hγ0 : γ p (fun _ => e3_4) = 0 :=
      (A_z p).map_eq_zero_of_eq _ (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl (by decide)
    have hγv : γ p (fun _ => v 0) = A_z p ![e3_4, v 0] := by
      change A_z p (Matrix.vecCons e3_4 (fun _ => v 0)) = _; congr 1; funext i; fin_cases i <;> rfl
    simp only [wedgeCALM_1_1, Matrix.cons_val_zero, Matrix.cons_val_one, hγ0, hγv]
    simp only [α3_4, dx4, dy4, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, coord1_apply, e3_4, vec4_0, vec4_1, vec4_3, smul_eq_mul]
    ring
  have hβ'_inv : IsLatticeInvForm Γ4 β' := by
    intro g y; ext v
    have h1 := congrArg (fun M => M v) (hAz_inv g y)
    have h2 : (wedgeCALM (γ (g • y)) (α3_4 (g • y))).compContinuousLinearMap
        (fderiv ℝ (fun z : Euc 4 => g • z) y) v = wedgeCALM (γ y) (α3_4 y) v := by
      rw [wedgeCALM_compCLM, hγ_inv, isInv_α3_4]
    have h3 : (wedgeCALM (dx4 (g • y)) (dy4 (g • y))).compContinuousLinearMap
        (fderiv ℝ (fun z : Euc 4 => g • z) y) v = wedgeCALM (dx4 y) (dy4 y) v := by
      rw [wedgeCALM_compCLM, isInv_dx4, isInv_dy4]
    simp only [β', ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, hf_inv g y] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
  have hβ'_z : ∀ (p : Euc 4) (s : ℝ), β' (p + s • e3_4) = β' p := fun p s => by
    have hAz_z : A_z (p + s • e3_4) = A_z p := hAz_indep p s
    have hγ_z : γ (p + s • e3_4) = γ p := by
      change (A_z (p + s • e3_4)).curryLeft e3_4 = (A_z p).curryLeft e3_4
      rw [hAz_z]
    have hα3_z : α3_4 (p + s • e3_4) = α3_4 p := by
      ext v; simp [α3_4, e3_4]
    dsimp only [β']
    rw [hAz_z, hγ_z, hα3_z, hf_indep_z p s]
    rfl
  have hβ'_per : ∀ (g : Γ4) (p : Euc 4),
      β' (p + (g.m0 : ℝ) • e0_4 + (g.m1 : ℝ) • e1_4 + (g.m2 : ℝ) • e2_4) = β' p := by
    intro g p
    have hgy : g • p = (p + (g.m0 : ℝ) • e0_4 + (g.m1 : ℝ) • e1_4 + (g.m2 : ℝ) • e2_4) +
        ((g.m0 : ℝ) * p 1 + (g.m3 : ℝ)) • e3_4 := by
      ext i; fin_cases i
      · change p 0 + (g.m0 : ℝ) = _; simp [e0_4, e1_4, e2_4, e3_4]
      · change p 1 + (g.m1 : ℝ) = _; simp [e0_4, e1_4, e2_4, e3_4]
      · change p 2 + (g.m2 : ℝ) = _; simp [e0_4, e1_4, e2_4, e3_4]
      · change (p 3 + (g.m0 : ℝ) * p 1) + (g.m3 : ℝ) = _; simp [e0_4, e1_4, e2_4, e3_4]; ring
    have h1 : β' (g • p) = β' (p + (g.m0 : ℝ) • e0_4 + (g.m1 : ℝ) • e1_4 + (g.m2 : ℝ) • e2_4) := by
      rw [hgy, hβ'_z]
    rw [← h1]
    have h2 := hβ'_inv g p
    rw [fderiv_smul_Γ4, alt2_comp_linΓ4_eq (β' (g • p)) (hβ'_curr (g • p)) g] at h2
    exact h2
  have hβ'_horiz : IsHorizPerForm β' :=
    ⟨hβ'_sm, hβ'_z, hβ'_curr,
      fun p => by simpa using hβ'_per ⟨1, 0, 0, 0⟩ p,
      fun p => by simpa using hβ'_per ⟨0, 1, 0, 0⟩ p,
      fun p => by simpa using hβ'_per ⟨0, 0, 1, 0⟩ p⟩
  have hc2 : c2 = 0 := by
    have h1 := avg3_extDeriv_eq_zero hβ'_horiz
    have h2 : (fun p : Euc 4 => extDeriv β' p ![e0_4, e1_4, e2_4]) = fun _ => c2 := by
      funext p
      rw [hβ'_ext]
      simp [wedgeCALM_1_2, wedgeCALM_1_1, dx4, dy4, du4, e0_4, e1_4, e2_4]
    rw [h2, avg3_const] at h1
    exact h1
  have hβ'_cl : extDeriv β' = 0 := by rw [hβ'_ext, hc2]; funext p; exact zero_smul ℝ _
  refine ⟨c0, c1, f, β', hf_sm, hf_inv, hβ'_horiz, hβ'_cl, fun p => ?_⟩
  have h := congrFun hβ'_eq p
  rwa [hc2, zero_smul, sub_zero] at h

lemma nil4_H2_dx_wedge (η : RawForm 4 Nil4 2) (hη : IsClosedForm η) :
    ∃ r : ℝ, drMk (wedgeForm a4 η) (isClosed_wedge_a4_2 η hη) = r • drMk b4_3 isClosed_b4_3 := by
  let α := pullbackForm (dM := 4) (dN := 4) q4 η
  have hα : ContDiff ℝ (⊤ : ℕ∞) α := (isSmoothForm_lq_iff hΓ4 η).mp hη.1
  have hcl : extDeriv α = 0 := by
    rw [← pullbackForm_lqMk_dForm hΓ4 η hη.1, hη.2]; funext y; ext v; rfl
  obtain ⟨A_z, H_z, hAz_sm, hAz_cl, hAz_inv, hAz_indep, hHz_sm, hHz_inv, hdHz⟩ :=
    nil4_H2_avg_z hα hcl (pullbackForm_lqMk_inv hΓ4 η)
  obtain ⟨c0, c1, f, β', hf_sm, hf_inv, hβ'_horiz, hβ'_cl, hβ'_eq⟩ :=
    nil4_H2_horiz_decomp hAz_sm hAz_cl hAz_inv hAz_indep
  obtain ⟨C, H_red, hC_curr, hHred_sm, hHred_inv, hβ'_red⟩ :=
    horizPer_reduce_const hβ'_horiz hβ'_cl
  have hC_exp := const_horiz_2form_expand C hC_curr
  have hsm_duα : ContDiff ℝ (⊤ : ℕ∞) (fun p => wedgeCALM (du4 p) (α3_4 p)) :=
    contDiff_wedgeCALM (contDiff_const (c := coord1 4 2)) contDiff_α3_4
  let C12 : ℝ := C ![e1_4, e2_4]
  let η_tot : Euc 4 → (Euc 4) [⋀^Fin 1]→L[ℝ] ℝ :=
    fun p => H_z p + f p • α3_4 p + H_red p
  have hη_tot_sm : ContDiff ℝ (⊤ : ℕ∞) η_tot :=
    (hHz_sm.add (contDiff_fun_smul hf_sm contDiff_α3_4)).add hHred_sm
  have hη_tot_inv : IsLatticeInvForm Γ4 η_tot := by
    intro g y; ext v
    have hi0 := congrArg (fun M => M v) (hHz_inv g y)
    have hi1 := congrArg (fun M => M v) (isInv_α3_4 g y)
    have hi2 := congrArg (fun M => M v) (hHred_inv g y)
    simp only [η_tot, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      hf_inv g y] at hi0 hi1 hi2 ⊢
    rw [hi0, hi1, hi2]
  have hα_decomp : ∀ p : Euc 4,
      α p = C - c0 • wedgeCALM (dx4 p) (α3_4 p) - c1 • wedgeCALM (dy4 p) (α3_4 p) -
        extDeriv η_tot p := by
    intro p
    have hd_tot : extDeriv η_tot p =
        extDeriv H_z p + extDeriv (fun x => f x • α3_4 x) p + extDeriv H_red p := by
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x => f x • α3_4 x) := contDiff_fun_smul hf_sm contDiff_α3_4
      change extDeriv (fun x => H_z x + f x • α3_4 x + H_red x) p = _
      rw [extDeriv_fun_add ((hHz_sm.add h1).differentiable (by simp) p)
          (hHred_sm.differentiable (by simp) p),
        extDeriv_fun_add (hHz_sm.differentiable (by simp) p) (h1.differentiable (by simp) p)]
    have hHz_p : extDeriv H_z p = A_z p - α p := congrFun hdHz p
    ext v
    have ha := congrArg (fun M => M v) hd_tot
    have hb := congrArg (fun M => M v) (hβ'_eq p)
    have hc := congrArg (fun M => M v) hHz_p
    have hd := congrArg (fun M => M v) (hβ'_red p)
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul] at ha hb hc hd ⊢
    linarith only [ha, hb, hc, hd]
  let Ψ_eucl : Euc 4 → (Euc 4) [⋀^Fin 2]→L[ℝ] ℝ :=
    fun p => C12 • wedgeCALM (du4 p) (α3_4 p) + wedgeCALM (dx4 p) (η_tot p)
  have hΨ_sm : ContDiff ℝ (⊤ : ℕ∞) Ψ_eucl :=
    (contDiff_const_smul C12 hsm_duα).add
      (contDiff_wedgeCALM (contDiff_const (c := coord1 4 0)) hη_tot_sm)
  have hΨ_inv : IsLatticeInvForm Γ4 Ψ_eucl := by
    intro g y; ext v
    have h1 : (wedgeCALM (du4 (g • y)) (α3_4 (g • y))).compContinuousLinearMap
        (fderiv ℝ (fun z : Euc 4 => g • z) y) v = wedgeCALM (du4 y) (α3_4 y) v := by
      rw [wedgeCALM_compCLM, isInv_du4, isInv_α3_4]
    have h2 : (wedgeCALM (dx4 (g • y)) (η_tot (g • y))).compContinuousLinearMap
        (fderiv ℝ (fun z : Euc 4 => g • z) y) v = wedgeCALM (dx4 y) (η_tot y) v := by
      rw [wedgeCALM_compCLM, isInv_dx4, hη_tot_inv]
    simp only [Ψ_eucl, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply] at h1 h2 ⊢
    rw [h1, h2]
  have hΨ_ext : extDeriv Ψ_eucl = fun p =>
      wedgeCALM (dx4 p) (α p) - (-c1) • wedgeCALM (dx4 p) (wedgeCALM (dy4 p) (α3_4 p)) := by
    have hA : ContDiff ℝ (⊤ : ℕ∞) (fun p => C12 • wedgeCALM (du4 p) (α3_4 p)) :=
      contDiff_const_smul C12 hsm_duα
    have hB : ContDiff ℝ (⊤ : ℕ∞) (fun p => wedgeCALM (dx4 p) (η_tot p)) :=
      contDiff_wedgeCALM (contDiff_const (c := coord1 4 0)) hη_tot_sm
    funext p; ext v
    change extDeriv (fun q => C12 • wedgeCALM (du4 q) (α3_4 q) +
      wedgeCALM (dx4 q) (η_tot q)) p v = _
    rw [extDeriv_fun_add (hA.differentiable (by simp) p) (hB.differentiable (by simp) p),
      extDeriv_fun_const_smul C12, extDeriv_du4_α3_4, extDeriv_wedge_dx4_1 hη_tot_sm,
      hα_decomp p, hC_exp]
    simp only [Pi.neg_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.neg_apply, wedgeCALM_1_2, wedgeCALM_1_1,
      Matrix.cons_val_zero, Matrix.cons_val_one, dx4, dy4, du4, coord1_apply, smul_eq_mul, C12]
    ring
  let Ψ : RawForm 4 Nil4 2 := descForm (G := Γ4) Ψ_eucl
  have hΨ_pb : pullbackForm (dM := 4) (dN := 4) q4 Ψ = Ψ_eucl := pullbackForm_descForm hΓ4 hΨ_inv
  have hΨ_smooth : IsSmoothForm Ψ := by rw [isSmoothForm_lq_iff hΓ4, hΨ_pb]; exact hΨ_sm
  refine ⟨-c1,
    drMk_eq_smul_of_sub_exact (isClosed_wedge_a4_2 η hη) isClosed_b4_3 (-c1) Ψ hΨ_smooth ?_⟩
  rw [← descForm_pullbackForm hΓ4 (wedgeForm a4 η - (-c1) • b4_3),
    ← descForm_pullbackForm hΓ4 (dForm Ψ)]
  congr 1
  rw [pullbackForm_lqMk_dForm hΓ4 Ψ hΨ_smooth, hΨ_pb, hΨ_ext]
  have hsub : pullbackForm (dM := 4) (dN := 4) q4 (wedgeForm a4 η - (-c1) • b4_3) =
      fun p => pullbackForm (dM := 4) (dN := 4) q4 (wedgeForm a4 η) p -
        (-c1) • pullbackForm (dM := 4) (dN := 4) q4 b4_3 p := by funext p; ext v; rfl
  rw [hsub, pullbackForm_lqMk_wedgeForm hΓ4]
  unfold a4 b4_3
  rw [pullbackForm_descForm hΓ4 isInv_dx4, pullbackForm_descForm hΓ4 isInv_b4_3_eucl]

end Nil4UpperBound

/-! ### Part 4C: Linear-Algebraic Knockout (`4 > 2`) -/

section DisproofMain

lemma exists_nonzero_ker_fin4_to_prod (r s : Fin 4 → ℝ) :
    ∃ c : Fin 4 → ℝ, c ≠ 0 ∧ (∑ j : Fin 4, c j * r j = 0) ∧ (∑ j : Fin 4, c j * s j = 0) := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun c => (∑ j : Fin 4, c j * r j, ∑ j : Fin 4, c j * s j)
      map_add' := fun a b => by
        apply Prod.ext <;> simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun t a => by
        apply Prod.ext <;> simp [mul_assoc, Finset.mul_sum] }
  have hlt : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ (Fin 4 → ℝ) := by
    simp [Module.finrank_prod]
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle : Module.finrank ℝ (Fin 4 → ℝ) ≤ Module.finrank ℝ (ℝ × ℝ) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hLc : L c = 0 := LinearMap.mem_ker.mp hc_mem
  exact ⟨c, hc_ne, congrArg Prod.fst hLc, congrArg Prod.snd hLc⟩

lemma disproof_aux :
    ¬ (∀ (dB dE : ℕ) (B E : Type)
      [TopologicalSpace B] [CompactSpace B] [ConnectedSpace B] [T2Space B]
      [ChartedSpace (Euc dB) B] [IsManifold (𝓡 dB) (⊤ : ℕ∞) B]
      [TopologicalSpace E] [CompactSpace E] [ConnectedSpace E] [T2Space E]
      [ChartedSpace (Euc dE) E] [IsManifold (𝓡 dE) (⊤ : ℕ∞) E]
      (π : E → B) (act : Circle → E → E)
      (θ : RawForm dE E 1) (ω : RawForm dB B 2),
      IsPrincipalCircleBundle dB dE π act →
      IsConnectionForm act θ →
      IsClosedForm ω →
      pullbackForm π ω = -dForm θ →
      ∃ Φ : ∀ k : ℕ, DeRham dE E k ≃ₗ[ℝ] CokerE ω k × KerEShift ω k,
        (∀ (p q : ℕ) (a : RawForm dB B p), IsClosedForm a →
            ∀ (x : RawForm dE E q) (hx : IsClosedForm x)
              (hax : IsClosedForm (wedgeForm (pullbackForm π a) x))
              (ηc : RawForm dB B q) (hηc : IsClosedForm ηc)
              (haηc : IsClosedForm (wedgeForm a ηc)),
          Submodule.Quotient.mk (drMk ηc hηc) = (Φ q (drMk x hx)).1 →
          (Φ (p + q) (drMk (wedgeForm (pullbackForm π a) x) hax)).1 =
            Submodule.Quotient.mk (drMk (wedgeForm a ηc) haηc)) ∧
        (∀ (p q : ℕ) (a : RawForm dB B p), IsClosedForm a →
            ∀ (x : RawForm dE E (q + 1)) (hx : IsClosedForm x)
              (hax : IsClosedForm (wedgeForm (pullbackForm π a) x))
              (ηk : RawForm dB B q) (hηk : IsClosedForm ηk)
              (haηk : IsClosedForm (wedgeForm a ηk)),
          ((Φ (q + 1) (drMk x hx)).2 : KerE ω q).val = drMk ηk hηk →
          ((Φ (p + (q + 1)) (drMk (wedgeForm (pullbackForm π a) x) hax)).2 :
            KerE ω (p + q)).val = drMk (wedgeForm a ηk) haηk) ∧
        (∀ (p : ℕ) (a : RawForm dB B (p + 1)), IsClosedForm a →
            ∀ (x : RawForm dE E 0), IsClosedForm x →
              ∀ (hax : IsClosedForm (wedgeForm (pullbackForm π a) x)),
          ((Φ ((p + 1) + 0) (drMk (wedgeForm (pullbackForm π a) x) hax)).2 :
            KerE ω p).val = 0)) := by
  intro H
  obtain ⟨Φ, hΦ_coker, hΦ_ker, _⟩ :=
    H 4 5 Nil4 Nil5 π54 act5 θ5 ω4
      isPrincipalCircleBundle_Nil5 isConnectionForm_θ5 isClosed_ω4
      pullback_π54_ω4_eq_neg_dForm_θ5
  let u : Fin 4 → DeRham 5 Nil5 3 := fun j =>
    drMk (wedgeForm (pullbackForm (dM := 5) (dN := 4) π54 a4) (Ω5 j)) (isClosed_a4_wedge_Ω5 j)
  let c3 : CokerE ω4 3 := Submodule.Quotient.mk (drMk b4_3 isClosed_b4_3)
  let k2 : DeRham 4 Nil4 2 := drMk b4_2 isClosed_b4_2
  have h1 : ∀ j : Fin 4, ∃ r : ℝ, (Φ 3 (u j)).1 = r • c3 := by
    intro j
    obtain ⟨ηc, hηc, hηc_eq⟩ := cokerE_surjective ω4 2 (Φ 2 (drMk (Ω5 j) (isClosed_Ω5 j))).1
    obtain ⟨r, hr⟩ := nil4_H2_dx_wedge ηc hηc
    have hstep := hΦ_coker 1 2 a4 isClosed_a4 (Ω5 j) (isClosed_Ω5 j)
      (isClosed_a4_wedge_Ω5 j) ηc hηc (isClosed_wedge_a4_2 ηc hηc) hηc_eq
    refine ⟨r, ?_⟩
    change (Φ (1 + 2) (u j)).1 = r • c3
    rw [hstep, hr, Submodule.Quotient.mk_smul]
  have h2 : ∀ j : Fin 4, ∃ s : ℝ, ((Φ 3 (u j)).2 : KerE ω4 2).val = s • k2 := by
    intro j
    obtain ⟨ηk, hηk, hηk_eq⟩ :=
      drMk_surjective ((Φ 2 (drMk (Ω5 j) (isClosed_Ω5 j))).2 : KerE ω4 1).val
    obtain ⟨s, hs⟩ := nil4_H1_dx_wedge ηk hηk
    have hstep := hΦ_ker 1 1 a4 isClosed_a4 (Ω5 j) (isClosed_Ω5 j)
      (isClosed_a4_wedge_Ω5 j) ηk hηk (isClosed_wedge_a4_1 ηk hηk) hηk_eq
    refine ⟨s, ?_⟩
    change ((Φ (1 + (1 + 1)) (u j)).2 : KerE ω4 (1 + 1)).val = s • k2
    rw [hstep, hs]
  choose r hr using h1
  choose s hs using h2
  obtain ⟨c, hc_ne, hcr, hcs⟩ := exists_nonzero_ker_fin4_to_prod r s
  let U : DeRham 5 Nil5 3 := ∑ j : Fin 4, c j • u j
  have hΦU : Φ 3 U = 0 := by
    have hsum : Φ 3 U = ∑ j : Fin 4, c j • Φ 3 (u j) := by
      simp [U, _root_.map_sum, map_smul]
    apply Prod.ext
    · rw [hsum, Prod.fst_sum]
      have hfst : ∀ j : Fin 4, (c j • Φ 3 (u j)).1 = (c j * r j) • c3 := fun j => by
        rw [Prod.smul_fst, hr j, smul_smul]
      simp_rw [hfst, ← Finset.sum_smul, hcr, zero_smul]
      rfl
    · apply Subtype.ext
      change ((Φ 3 U).2 : KerE ω4 2).val = (0 : DeRham 4 Nil4 2)
      rw [hsum, Prod.snd_sum]
      change (∑ j : Fin 4, (c j • (Φ 3 (u j)).2 : KerE ω4 2)).val = 0
      rw [AddSubmonoidClass.coe_finsetSum]
      have hsnd : ∀ j : Fin 4,
          ((c j • (Φ 3 (u j)).2 : KerE ω4 2)).val = (c j * s j) • k2 := fun j => by
        rw [SetLike.val_smul, hs j, smul_smul]
      simp_rw [hsnd, ← Finset.sum_smul, hcs, zero_smul]
  have hU0 : U = 0 := (Φ 3).injective (hΦU.trans (_root_.map_zero (Φ 3)).symm)
  apply hc_ne
  funext m
  have hF0 : F5_dr U m = 0 := by rw [hU0, _root_.map_zero]; rfl
  have hFsum : F5_dr U m = ∑ j : Fin 4, c j * F5_dr (u j) m := by
    dsimp only [U]
    rw [_root_.map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [hFsum] at hF0
  have hdiag : (∑ j : Fin 4, c j * F5_dr (u j) m) =
      c m * (if m = 1 then (-1 : ℝ) else 1) := by
    have hterm : ∀ j : Fin 4, c j * F5_dr (u j) m =
        if j = m then c m * (if m = 1 then (-1 : ℝ) else 1) else 0 := fun j => by
      rw [F5_dr_a4_Ω5 j m]
      by_cases hjm : j = m
      · subst hjm; simp
      · have hmj : m ≠ j := Ne.symm hjm
        simp [hjm, hmj]
    simp_rw [hterm, Finset.sum_ite_eq']
    simp
  rw [hdiag] at hF0
  change c m = 0
  by_cases hm : m = 1
  · subst hm; simp only [↓reduceIte] at hF0; linarith
  · simp only [hm, ↓reduceIte, mul_one] at hF0; exact hF0

end DisproofMain

end MO204322Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204322.main) :=
  MO204322Proof.disproof_aux
