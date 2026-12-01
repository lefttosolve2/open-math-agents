import OMAStatements.S_mo_218543

/-!
An exact finite arithmetic algorithm. The size of the grid is determined by
integer polynomial coefficients obtained from a determinant. The algorithm tests
only integer signs and finite permutations once it has computed that size.

The grid bound is proved by maximizing a product of squared constraints on a
closed sign region in the unit cube. A small perturbation gives polynomial
critical-point equations. A finite matrix turns those equations into a uniform
polynomial constraint on the reciprocal of each positive maximum. The bound on
its roots supplies a mesh fine enough to preserve all the strict signs.
-/

open scoped BigOperators NNReal

namespace Mo218543Grid

abbrev Exponents (k : ℕ) := Fin k → ℕ
abbrev Terms (k : ℕ) := List (ℤ × Exponents k)

def degree {k : ℕ} (a : Exponents k) : ℕ := ∑ i, a i

def monomialValue {k : ℕ} (x : Fin k → ℝ) (a : Exponents k) : ℝ :=
  ∏ i, x i ^ a i

def termValue {k : ℕ} (x : Fin k → ℝ) (term : ℤ × Exponents k) : ℝ :=
  (term.1 : ℝ) * monomialValue x term.2

def value {k : ℕ} (terms : Terms k) (x : Fin k → ℝ) : ℝ :=
  (terms.map (termValue x)).sum

def mulTerms {k : ℕ} (p q : Terms k) : Terms k :=
  p.flatMap fun (c,a) => q.map fun (d,b) => (c * d, a + b)

def basisPower {k : ℕ} (i : Fin k) (d : ℕ) : Exponents k :=
  fun j => if j = i then d else 0

def derivativeTerms {k : ℕ} (terms : Terms k) (i : Fin k) : Terms k :=
  ((terms.filter fun a => 0 < a.2 i).map fun (c, a) => (c * (a i : ℤ), a - basisPower i 1))

def reducible {k : ℕ} (d : ℕ) (a : Exponents k) : Option (Fin k) :=
  (List.finRange k).find? fun i => decide (d ≤ a i)

theorem degree_add {k : ℕ} (a b : Exponents k) :
    degree (a + b) = degree a + degree b := by
  simp [degree, Pi.add_apply, Finset.sum_add_distrib]

theorem degree_basisPower {k : ℕ} (i : Fin k) (d : ℕ) :
    degree (basisPower i d) = d := by
  simp [degree, basisPower]

theorem sub_add_basisPower {k : ℕ} {a : Exponents k} {i : Fin k} {d : ℕ}
    (hi : d ≤ a i) : (a - basisPower i d) + basisPower i d = a := by
  funext j
  by_cases h : j = i
  · subst j
    simp [basisPower, Pi.add_apply, Pi.sub_apply, Nat.sub_add_cancel hi]
  · simp [basisPower, Pi.add_apply, Pi.sub_apply, h]

theorem degree_sub_basisPower {k : ℕ} {a : Exponents k} {i : Fin k} {d : ℕ}
    (hi : d ≤ a i) : degree (a - basisPower i d) + d = degree a := by
  calc
    _ = degree (a - basisPower i d) + degree (basisPower i d) := by rw [degree_basisPower]
    _ = degree ((a - basisPower i d) + basisPower i d) := (degree_add _ _).symm
    _ = degree a := congrArg degree (sub_add_basisPower hi)

theorem monomialValue_add {k : ℕ} (x : Fin k → ℝ) (a b : Exponents k) :
    monomialValue x (a + b) = monomialValue x a * monomialValue x b := by
  simp [monomialValue, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem monomialValue_basisPower {k : ℕ} (x : Fin k → ℝ) (i : Fin k) (d : ℕ) :
    monomialValue x (basisPower i d) = x i ^ d := by
  simp [monomialValue, basisPower, apply_ite]

theorem reducible_some {k : ℕ} {d : ℕ} {a : Exponents k} {i : Fin k}
    (h : reducible d a = some i) : d ≤ a i := by
  simpa using List.find?_some h

theorem reducible_none {k : ℕ} {d : ℕ} {a : Exponents k}
    (h : reducible d a = none) : ∀ i, a i < d := by
  rw [reducible, List.find?_eq_none] at h
  intro i
  simpa using h i (List.mem_finRange i)

abbrev RowIndex (k bound : ℕ) := {a : Fin k → Fin (bound + 1) // ∑ i, (a i).val ≤ bound}

def exponents {k bound : ℕ} (a : RowIndex k bound) : Exponents k := fun i => (a.val i).val

theorem exponents_injective {k bound : ℕ} :
    Function.Injective (exponents (k := k) (bound := bound)) := by
  intro a b h
  apply Subtype.ext
  funext i
  exact Fin.ext (congrFun h i)

def rowOf {k bound : ℕ} (a : Exponents k) (ha : degree a ≤ bound) : RowIndex k bound :=
  ⟨fun i => ⟨a i, Nat.lt_succ_of_le
    ((Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ha)⟩, ha⟩

theorem exponents_rowOf {k bound : ℕ} (a : Exponents k) (ha : degree a ≤ bound) :
    exponents (rowOf a ha) = a := rfl

def coefficient {k : ℕ} (p : Terms k) (a : Exponents k) : ℤ :=
  (p.map fun (c,b) => if b = a then c else 0).sum

theorem value_eq_sum {k bound : ℕ} (p : Terms k) (x : Fin k → ℝ)
    (h : ∀ t ∈ p, degree t.2 ≤ bound) :
    value p x = ∑ b : RowIndex k bound, (coefficient p (exponents b) : ℝ) *
      monomialValue x (exponents b) := by
  induction p with
  | nil => simp [value, coefficient]
  | cons term p ih =>
    rcases term with ⟨c, a⟩
    let b := rowOf a (h _ List.mem_cons_self)
    have he : ∀ j : RowIndex k bound, a = exponents j ↔ b = j :=
      fun j => ⟨fun hj => exponents_injective (show exponents b = exponents j from hj),
        fun hj => congrArg exponents hj⟩
    simp only [value, List.map_cons, List.sum_cons, coefficient, Int.cast_add,
      add_mul, Finset.sum_add_distrib] at *
    rw [ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
    congr 1
    simp [he, apply_ite, termValue, b, exponents_rowOf]

def shift {k : ℕ} (a : Exponents k) (p : Terms k) : Terms k :=
  p.map fun (c,b) => (c, a + b)

theorem value_shift {k : ℕ} (a : Exponents k) (p : Terms k) (x : Fin k → ℝ) :
    value (shift a p) x = monomialValue x a * value p x := by
  induction p with
  | nil => simp [value, shift]
  | cons term p ih =>
    rcases term with ⟨c,b⟩
    simp only [shift, List.map_cons, value, List.sum_cons, termValue] at *
    rw [ih, monomialValue_add]
    ring

open Polynomial

noncomputable def constant₂ : ℤ →+* Polynomial (Polynomial ℤ) :=
  C.comp C

noncomputable def eval₂At (z y : ℝ) : Polynomial (Polynomial ℤ) →+* ℝ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom ℝ) y) z

noncomputable def criticalMatrix {k : ℕ} (p : Terms k) (d : ℕ) :
    Matrix (RowIndex k (k * d + d)) (RowIndex k (k * d + d)) (Polynomial (Polynomial ℤ)) :=
  fun a b => (if a = b then 1 else 0) -
    match reducible d (exponents a) with
    | none => C X * constant₂ (coefficient (shift (exponents a) p) (exponents b))
    | some i => X * constant₂ (coefficient (shift (exponents a - basisPower i d)
        (derivativeTerms p i)) (exponents b))

noncomputable def criticalPolynomial {k : ℕ} (p : Terms k) (d : ℕ) : Polynomial (Polynomial ℤ) :=
  (criticalMatrix p d).det

theorem eval₂At_constant (z y : ℝ) (m : ℤ) : eval₂At z y (constant₂ m) = (m : ℝ) := by
  simp [eval₂At, constant₂]

theorem criticalMatrix_zero {k : ℕ} (p : Terms k) (d : ℕ) :
    (criticalMatrix p d).map (eval₂At 0 0) = 1 := by
  ext a b
  simp only [Matrix.map_apply, criticalMatrix, map_sub, Matrix.one_apply]
  cases reducible d (exponents a) <;> simp [eval₂At, apply_ite]

theorem criticalPolynomial_ne_zero {k : ℕ} (p : Terms k) (d : ℕ) :
    criticalPolynomial p d ≠ 0 := by
  intro h
  have he := congrArg (eval₂At 0 0) h
  rw [criticalPolynomial, RingHom.map_det] at he
  change ((criticalMatrix p d).map (eval₂At 0 0)).det = _ at he
  rw [criticalMatrix_zero, Matrix.det_one, map_zero] at he
  exact one_ne_zero he

theorem degree_le_of_irreducible {k : ℕ} {d : ℕ} {a : Exponents k}
    (h : reducible d a = none) : degree a ≤ k * d := by
  have b := reducible_none h
  unfold degree
  calc
    (∑ i, a i) ≤ ∑ _ : Fin k, d := Finset.sum_le_sum fun i _ => (b i).le
    _ = k * d := by simp

theorem eval₂At_X (z y : ℝ) : eval₂At z y X = z := by simp [eval₂At]

theorem eval₂At_C_X (z y : ℝ) : eval₂At z y (C X) = y := by simp [eval₂At]

theorem criticalPolynomial_zero_of_critical {k : ℕ} (p : Terms k) (d : ℕ)
    (bound : ∀ t ∈ p, degree t.2 ≤ d)
    (gradBound : ∀ i t, t ∈ derivativeTerms p i → degree t.2 ≤ d)
    (x : Fin k → ℝ) (z : ℝ) (hvalue : value p x ≠ 0)
    (critical : ∀ i, x i ^ d = z * value (derivativeTerms p i) x) :
    eval₂At z (value p x)⁻¹ (criticalPolynomial p d) = 0 := by
  rw [criticalPolynomial, RingHom.map_det]
  let v : RowIndex k (k * d + d) → ℝ := fun a => monomialValue x (exponents a)
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v, ?_, ?_⟩
  · intro hv
    have hz := congrFun hv (rowOf (0 : Exponents k) (by simp [degree]))
    simp [v, exponents_rowOf, monomialValue] at hz
  · ext a
    change (∑ b, eval₂At z (value p x)⁻¹ (criticalMatrix p d a b) * v b) = 0
    simp only [criticalMatrix, map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [show (∑ b, eval₂At z (value p x)⁻¹ (if a = b then 1 else 0) * v b) = v a by
      simp [apply_ite]]
    cases hred : reducible d (exponents a) with
    | none =>
      simp only [map_mul, eval₂At_C_X, eval₂At_constant, mul_assoc,
        ← Finset.mul_sum]
      have hv := value_eq_sum (bound := k * d + d) (shift (exponents a) p) x (by
        simp only [shift, List.mem_map]
        rintro _ ⟨⟨c,b⟩, hb, rfl⟩
        rw [degree_add]
        exact Nat.add_le_add (degree_le_of_irreducible hred) (bound _ hb))
      change v a - (value p x)⁻¹ * (∑ b, _ * monomialValue x (exponents b)) = 0
      rw [← hv, value_shift]
      change monomialValue x (exponents a) -
        (value p x)⁻¹ * (monomialValue x (exponents a) * value p x) = 0
      field_simp
      ring
    | some i =>
      simp only [map_mul, eval₂At_X, eval₂At_constant, mul_assoc, ← Finset.mul_sum]
      have hdeg : degree (exponents a) ≤ k * d + d := a.property
      have hi := reducible_some hred
      have hs := degree_sub_basisPower hi
      have hv := value_eq_sum (bound := k * d + d)
        (shift (exponents a - basisPower i d) (derivativeTerms p i)) x (by
          simp only [shift, List.mem_map]
          rintro _ ⟨⟨c,b⟩, hb, rfl⟩
          rw [degree_add]
          have := gradBound i _ hb
          omega)
      change v a - z * (∑ b, _ * monomialValue x (exponents b)) = 0
      rw [← hv, value_shift, ← mul_left_comm, ← critical, ← monomialValue_basisPower,
        ← monomialValue_add, sub_add_basisPower hi]
      exact sub_self _

theorem derivativeTerms_degree {k : ℕ} (p : Terms k) (d : ℕ)
    (hp : ∀ t ∈ p, degree t.2 ≤ d) (i : Fin k) (t : ℤ × Exponents k)
    (ht : t ∈ derivativeTerms p i) : degree t.2 ≤ d := by
  unfold derivativeTerms at ht
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at ht
  obtain ⟨⟨c,a⟩, ⟨ha, hi⟩, rfl⟩ := ht
  have hsum := degree_sub_basisPower (show 1 ≤ a i from hi)
  have hpa : degree a ≤ d := hp _ ha
  change degree (a - basisPower i 1) ≤ d
  omega

theorem monomialValue_update {k : ℕ} (a : Exponents k) (x : Fin k → ℝ)
    (i : Fin k) (t : ℝ) :
    monomialValue (Function.update x i t) a =
      t ^ a i * ∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, x j ^ a j := by
  unfold monomialValue
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem powSum_update {k : ℕ} (x : Fin k → ℝ) (i : Fin k) (d : ℕ) (t : ℝ) :
    (∑ j, (Function.update x i t j) ^ d) =
      (∑ j ∈ (Finset.univ : Finset (Fin k)).erase i, x j ^ d) + t ^ d := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem hasDerivAt_value_update {k : ℕ} (p : Terms k) (x : Fin k → ℝ) (i : Fin k) :
    HasDerivAt (fun t => value p (Function.update x i t))
      (value (derivativeTerms p i) x) (x i) := by
  induction p with
  | nil => simpa [Pi.add_def, value, derivativeTerms] using (hasDerivAt_const (x i) (0 : ℝ))
  | cons term p ih =>
    obtain ⟨c,a⟩ := term
    have hmain : HasDerivAt (fun t => termValue (Function.update x i t) (c,a))
        ((c : ℝ) * ((a i : ℝ) * x i ^ (a i - 1) *
          ∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, x j ^ a j)) (x i) := by
      simpa only [termValue, monomialValue_update] using
        (((hasDerivAt_pow (a i) (x i)).mul_const
          (∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, x j ^ a j)).const_mul (c : ℝ))
    by_cases hi : 0 < a i
    · have hm : monomialValue x (a - basisPower i 1) =
          x i ^ (a i - 1) * ∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, x j ^ a j := by
        have h := monomialValue_update (a - basisPower i 1) x i (x i)
        rw [Function.update_eq_self] at h
        rw [h]
        simp only [Pi.sub_apply, basisPower]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        simp [Finset.ne_of_mem_erase hj]
      simpa [Pi.add_def, value, derivativeTerms, hi, termValue, hm, mul_assoc] using hmain.add ih
    · have ha : a i = 0 := Nat.eq_zero_of_not_pos hi
      simpa [Pi.add_def, value, derivativeTerms, hi, termValue, ha] using hmain.add ih

noncomputable def perturbed {k : ℕ} (p : Terms k) (d : ℕ) (ε : ℝ) (x : Fin k → ℝ) : ℝ :=
  value p x - ε / (d + 1 : ℝ) * ∑ i, x i ^ (d + 1)

theorem hasDerivAt_perturbed_update {k : ℕ} (p : Terms k) (d : ℕ) (ε : ℝ)
    (x : Fin k → ℝ) (i : Fin k) :
    HasDerivAt (fun t => perturbed p d ε (Function.update x i t))
      (value (derivativeTerms p i) x - ε * x i ^ d) (x i) := by
  have hsum : HasDerivAt (fun t => ∑ j, (Function.update x i t j) ^ (d + 1))
      ((d + 1 : ℝ) * x i ^ d) (x i) := by
    simpa only [powSum_update, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.add_def, zero_add] using
      (hasDerivAt_const (x i) (∑ j ∈ (Finset.univ : Finset (Fin k)).erase i,
        x j ^ (d + 1))).add (hasDerivAt_pow (d + 1) (x i))
  have hd : (d + 1 : ℝ) ≠ 0 := by positivity
  have heq : ε / (d + 1 : ℝ) * ((d + 1 : ℝ) * x i ^ d) = ε * x i ^ d := by
    field_simp
  simpa only [perturbed, Pi.sub_def, heq] using
    (hasDerivAt_value_update p x i).sub (hsum.const_mul (ε / (d + 1 : ℝ)))

theorem critical_of_local_max {k : ℕ} (p : Terms k) (d : ℕ) {ε : ℝ}
    (hε : ε ≠ 0) (x : Fin k → ℝ) (h : IsLocalMax (perturbed p d ε) x) (i : Fin k) :
    x i ^ d = ε⁻¹ * value (derivativeTerms p i) x := by
  have hc : Continuous (fun t : ℝ => Function.update x i t) :=
    (continuous_update (A := fun _ : Fin k => ℝ) i).comp
      (continuous_const.prodMk continuous_id : Continuous (fun t : ℝ => (x,t)))
  have hl : IsLocalMax (fun t => perturbed p d ε (Function.update x i t)) (x i) := by
    have hx : Function.update x i (x i) = x := Function.update_eq_self i x
    exact (show IsLocalMax (perturbed p d ε) (Function.update x i (x i)) by rw [hx]; exact h).comp_continuous
      hc.continuousAt
  have hz := hl.deriv_eq_zero
  rw [(hasDerivAt_perturbed_update p d ε x i).deriv] at hz
  field_simp
  linarith

open Filter Topology

theorem continuous_eval₂At (p : Polynomial (Polynomial ℤ)) :
    Continuous (fun x : ℝ × ℝ => eval₂At x.1 x.2 p) := by
  change Continuous (fun x : ℝ × ℝ =>
    Polynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℝ) x.2) x.1 p)
  simp_rw [Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    (show Continuous (fun x : ℝ × ℝ =>
      (Polynomial.eval₂RingHom (Int.castRingHom ℝ) x.2) (p.coeff i)) from by
        change Continuous (fun x : ℝ × ℝ => Polynomial.eval₂ (Int.castRingHom ℝ) x.2 (p.coeff i))
        rw [show (fun x : ℝ × ℝ => Polynomial.eval₂ (Int.castRingHom ℝ) x.2 (p.coeff i)) =
          fun x : ℝ × ℝ => (Polynomial.map (Int.castRingHom ℝ) (p.coeff i)).eval x.2 by
            funext x
            exact Polynomial.eval₂_eq_eval_map _]
        exact (Polynomial.continuous _).comp continuous_snd).mul (continuous_fst.pow i)

theorem leadingCoeff_isRoot_of_eventually_eval₂At_inv_zero
    (p : Polynomial (Polynomial ℤ)) {ε y : ℕ → ℝ} {v : ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 v))
    (hroot : ∀ᶠ j in atTop, ε j ≠ 0 ∧ eval₂At (ε j)⁻¹ (y j) p = 0) :
    Polynomial.eval₂ (Int.castRingHom ℝ) v p.leadingCoeff = 0 := by
  have hz : ∀ᶠ j in atTop, eval₂At (ε j) (y j) p.reverse = 0 := by
    filter_upwards [hroot] with j hj
    let : Invertible ((ε j)⁻¹) := invertibleOfNonzero (inv_ne_zero hj.1)
    have h := (Polynomial.eval₂_reverse_eq_zero_iff
      (Polynomial.eval₂RingHom (Int.castRingHom ℝ) (y j)) ((ε j)⁻¹) p).mpr hj.2
    simpa [eval₂At, invOf_eq_inv] using h
  have ht := (continuous_eval₂At p.reverse).continuousAt.tendsto.comp
    (hε.prodMk_nhds hy)
  have hconst : Tendsto (fun j => eval₂At (ε j) (y j) p.reverse) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hz)
  have h := tendsto_nhds_unique ht hconst
  simpa [eval₂At, Polynomial.coeff_zero_reverse] using h

theorem continuous_value {k : ℕ} (p : Terms k) : Continuous (value p) := by
  induction p with
  | nil => exact continuous_const
  | cons t p ih =>
    exact (continuous_const.mul (continuous_finsetProd _ fun i _ =>
      (continuous_apply i).pow (t.2 i))).add ih

theorem continuous_perturbed {k : ℕ} (p : Terms k) (d : ℕ) (ε : ℝ) :
    Continuous (perturbed p d ε) :=
  (continuous_value p).sub (continuous_const.mul
    (continuous_finsetSum _ fun i _ => (continuous_apply i).pow (d + 1)))

theorem perturbation_error {k : ℕ} (p : Terms k) (d : ℕ) (ε : ℝ) (x : Fin k → ℝ)
    (hx : ∀ i, |x i| ≤ 1) :
    |perturbed p d ε x - value p x| ≤ |ε| * (k : ℝ) := by
  unfold perturbed
  rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul, abs_div,
    abs_of_nonneg (show 0 ≤ (d + 1 : ℝ) by positivity)]
  have hb : |∑ i, x i ^ (d + 1)| ≤ (k : ℝ) := by
    calc
      _ ≤ ∑ i, |x i ^ (d + 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        simpa only [abs_pow, one_pow] using pow_le_pow_left₀ (abs_nonneg (x i)) (hx i) (d + 1)
      _ = k := by simp
  refine mul_le_mul ?_ hb (abs_nonneg _) (abs_nonneg _)
  exact div_le_self (abs_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) d])

theorem exists_critical_maximum {k : ℕ} (p : Terms k) (d : ℕ)
    (bound : ∀ t ∈ p, degree t.2 ≤ d)
    (S U : Set (Fin k → ℝ)) (hS : IsCompact S) (hU : IsOpen U) (hUS : U ⊆ S)
    (hunit : ∀ x ∈ S, ∀ i, |x i| ≤ 1)
    (hboundary : ∀ x ∈ S, x ∉ U → value p x = 0)
    (positive : ∃ x ∈ S, 0 < value p x) :
    ∃ x ∈ U, 0 < value p x ∧
      Polynomial.eval₂ (Int.castRingHom ℝ) (value p x)⁻¹
        (criticalPolynomial p d).leadingCoeff = 0 := by
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hεpos (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hε : Tendsto ε atTop (𝓝 0) := by
    have hn : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact hn.const_div_atTop 1
  obtain ⟨x₀, hx₀, hp⟩ := positive
  obtain ⟨x, hx, hmax⟩ := hS.exists_isMaxOn ⟨x₀, hx₀⟩ (continuous_value p).continuousOn
  have hpos : 0 < value p x := hp.trans_le (hmax hx₀)
  have hxU : x ∈ U := by
    by_contra hn
    exact (hpos.ne' (hboundary x hx hn))
  refine ⟨x, hxU, hpos, ?_⟩
  have htmp (j : ℕ) := hS.exists_isMaxOn ⟨x₀, hx₀⟩ (continuous_perturbed p d (ε j)).continuousOn
  choose z hz hzmax using htmp
  have herr (j : ℕ) : value p x - 2 * |ε j| * (k : ℝ) ≤ value p (z j) := by
    have hx' := (abs_le.mp (perturbation_error p d (ε j) x (hunit _ hx))).1
    have hz' := (abs_le.mp (perturbation_error p d (ε j) (z j) (hunit _ (hz j)))).2
    have hc := hzmax j hx
    change perturbed p d (ε j) x ≤ perturbed p d (ε j) (z j) at hc
    linarith only [hx', hz', hc]
  have hval : Tendsto (fun j => value p (z j)) atTop (𝓝 (value p x)) := by
    have hlo : Tendsto (fun j => value p x - 2 * |ε j| * (k : ℝ)) atTop (𝓝 (value p x)) := by
      simpa using tendsto_const_nhds.sub ((tendsto_const_nhds.mul hε.abs).mul tendsto_const_nhds)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds herr
      (fun j => hmax (hz j))
  have hroot : ∀ᶠ j in atTop, ε j ≠ 0 ∧
      eval₂At (ε j)⁻¹ (value p (z j))⁻¹ (criticalPolynomial p d) = 0 := by
    filter_upwards [(tendsto_order.mp hval).1 0 hpos] with j hj
    refine ⟨(hεpos j).ne', criticalPolynomial_zero_of_critical p d bound
      (derivativeTerms_degree p d bound) (z j) (ε j)⁻¹ hj.ne' ?_⟩
    have hzu : z j ∈ U := by
      by_contra hnot
      exact hj.ne' (hboundary _ (hz j) hnot)
    have hl : IsLocalMax (perturbed p d (ε j)) (z j) := by
      filter_upwards [Filter.mem_of_superset (hU.mem_nhds hzu) hUS] with y hy
      exact hzmax j hy
    exact critical_of_local_max p d (hεpos j).ne' (z j) hl
  exact leadingCoeff_isRoot_of_eventually_eval₂At_inv_zero (criticalPolynomial p d) hε
    (hval.inv₀ hpos.ne') hroot

noncomputable def rootBound (p : Polynomial ℤ) : ℕ :=
  (Finset.range p.natDegree).sup (fun i => (p.coeff i).natAbs) + 1

theorem rootBound_pos (p : Polynomial ℤ) : 0 < rootBound p := Nat.succ_pos _

theorem abs_root_lt_rootBound (p : Polynomial ℤ) (hp : p ≠ 0) {x : ℝ}
    (hx : Polynomial.eval₂ (Int.castRingHom ℝ) x p = 0) :
    |x| < (rootBound p : ℝ) := by
  let f := Int.castRingHom ℝ
  let rp := p.map f
  have hfinj : Function.Injective f := Int.cast_injective
  have hrp : rp ≠ 0 := (Polynomial.map_ne_zero_iff hfinj).mpr hp
  have hroot : rp.IsRoot x := by
    rw [Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map]
    exact hx
  have hbound := Polynomial.IsRoot.norm_lt_cauchyBound hrp hroot
  let C : ℕ := (Finset.range p.natDegree).sup (fun i => (p.coeff i).natAbs)
  have hdeg : rp.natDegree = p.natDegree := Polynomial.natDegree_map_eq_of_injective hfinj _
  have hrat : 1 ≤ ‖rp.leadingCoeff‖₊ := by
    rw [Polynomial.leadingCoeff_map_of_injective hfinj]
    have ha := Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
    change 1 ≤ Real.nnabs (p.leadingCoeff : ℝ)
    rw [← Real.cast_natAbs_eq_nnabs_cast]
    exact_mod_cast (Nat.succ_le_of_lt ha)
  have hsup : (Finset.range rp.natDegree).sup (fun i => ‖rp.coeff i‖₊) ≤ (C : ℝ≥0) := by
    apply Finset.sup_le
    intro i hi
    rw [hdeg] at hi
    have h := Finset.le_sup (f := fun i => (p.coeff i).natAbs) hi
    have hcoeff : rp.coeff i = (p.coeff i : ℝ) := Polynomial.coeff_map f _
    rw [hcoeff]
    change Real.nnabs (p.coeff i : ℝ) ≤ _
    rw [← Real.cast_natAbs_eq_nnabs_cast]
    exact_mod_cast h
  have hC : rp.cauchyBound ≤ (rootBound p : ℝ≥0) := by
    unfold rootBound Polynomial.cauchyBound
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left ((div_le_self (by simp) hrat).trans hsup) _
  have hh := NNReal.coe_lt_coe.mpr (hbound.trans_le hC)
  simpa [Real.norm_eq_abs] using hh

def lipschitzBound {k : ℕ} (p : Terms k) : ℕ :=
  (p.map fun (c,a) => c.natAbs * degree a).sum

theorem abs_prod_le_one {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, |x i| ≤ 1) : |∏ i ∈ s, x i| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun i _ => abs_nonneg _) hx

theorem abs_mul_sub_mul_le {a b c d : ℝ} (ha : |a| ≤ 1) (hd : |d| ≤ 1) :
    |a * b - c * d| ≤ |b - d| + |a - c| := by
  calc
    _ = |a * (b - d) + (a - c) * d| := by congr 1; ring
    _ ≤ |a * (b - d)| + |(a - c) * d| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha)
        (mul_le_of_le_one_right (abs_nonneg _) hd)

theorem abs_pow_sub_pow_le {x y δ : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hxy : |x-y| ≤ δ) (r : ℕ) : |x^r - y^r| ≤ (r : ℝ) * δ := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow : |x ^ r| ≤ 1 := by
      simpa only [abs_pow, one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx r
    rw [pow_succ, pow_succ, Nat.cast_succ]
    exact (abs_mul_sub_mul_le hpow hy).trans (by linarith only [hxy, ih])

theorem monomialValue_lipschitz {k : ℕ} (x y : Fin k → ℝ) (a : Exponents k) (δ : ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) (hxy : ∀ i, |x i-y i| ≤ δ) :
    |monomialValue x a - monomialValue y a| ≤ (degree a : ℝ) * δ := by
  have h (s : Finset (Fin k)) :
      |(∏ i ∈ s, x i ^ a i) - ∏ i ∈ s, y i ^ a i| ≤ (∑ i ∈ s, (a i : ℝ)) * δ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
      have hxi : |x i ^ a i| ≤ 1 := by
        simpa only [abs_pow, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hx i) (a i)
      have hys := abs_prod_le_one s (fun j => y j ^ a j) (fun j _ => by
        simpa only [abs_pow, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hy j) (a j))
      exact (abs_mul_sub_mul_le hxi hys).trans (by
        linarith only [ih, abs_pow_sub_pow_le (hx i) (hy i) (hxy i) (a i)])
  simpa [monomialValue, degree] using h Finset.univ

theorem value_lipschitz {k : ℕ} (p : Terms k) (x y : Fin k → ℝ) (δ : ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) (hxy : ∀ i, |x i-y i| ≤ δ) :
    |value p x - value p y| ≤ (lipschitzBound p : ℝ) * δ := by
  induction p with
  | nil => simp [value, lipschitzBound]
  | cons t p ih =>
    obtain ⟨c,a⟩ := t
    simp only [value, lipschitzBound, List.map_cons, List.sum_cons, termValue,
      Nat.cast_add, Nat.cast_mul] at *
    have he : (c : ℝ) * monomialValue x a + (List.map (termValue x) p).sum -
        ((c : ℝ) * monomialValue y a + (List.map (termValue y) p).sum) =
        (c : ℝ) * (monomialValue x a - monomialValue y a) +
          ((List.map (termValue x) p).sum - (List.map (termValue y) p).sum) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hab : |(c : ℝ)| = (c.natAbs : ℝ) := by simp [← Int.cast_abs, ← Nat.cast_natAbs]
    rw [hab, add_mul, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (monomialValue_lipschitz x y a δ hx hy hxy)
      (Nat.cast_nonneg _)) ih

def oneTerms {k : ℕ} : Terms k := [(1,0)]

theorem value_oneTerms {k : ℕ} (x : Fin k → ℝ) : value oneTerms x = 1 := by
  simp [oneTerms, value, termValue, monomialValue]

theorem value_mulTerms {k : ℕ} (p q : Terms k) (x : Fin k → ℝ) :
    value (mulTerms p q) x = value p x * value q x := by
  have h (c : ℤ) (a : Exponents k) :
      value (q.map fun (e,b) => (c * e, a + b)) x =
        termValue x (c,a) * value q x := by
    induction q with
    | nil => simp [value]
    | cons t q ih =>
      obtain ⟨e,b⟩ := t
      simp only [value, List.map_cons, List.sum_cons, termValue,
        Int.cast_mul, monomialValue_add] at *
      rw [ih]
      ring
  induction p with
  | nil => simp [mulTerms, value]
  | cons t p ih =>
    obtain ⟨c,a⟩ := t
    simp only [mulTerms, List.flatMap_cons, value, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at *
    rw [ih]
    change value (q.map fun (e,b) => (c * e, a + b)) x + _ = _
    change value _ x + value p x * value q x = (termValue x (c,a) + value p x) * value q x
    have he : value (q.map fun (e,b) => (c * e, a + b)) x = termValue x (c,a) * value q x := h c a
    rw [he, add_mul]

def productTerms {k : ℕ} (ps : List (Terms k)) : Terms k :=
  ps.foldr mulTerms oneTerms

theorem value_productTerms {k : ℕ} (ps : List (Terms k)) (x : Fin k → ℝ) :
    value (productTerms ps) x = (ps.map fun p => value p x).prod := by
  induction ps with
  | nil => simp [productTerms, value_oneTerms]
  | cons p ps ih =>
    simp [productTerms, value_mulTerms, show value (ps.foldr mulTerms oneTerms) x = _ from ih]

theorem degree_term_le_lipschitzBound {k : ℕ} (p : Terms k) (c : ℤ) (a : Exponents k)
    (hc : c ≠ 0) (h : (c,a) ∈ p) : degree a ≤ lipschitzBound p := by
  have hsum : c.natAbs * degree a ≤ lipschitzBound p :=
    List.le_sum_of_mem (List.mem_map_of_mem h)
  have hone : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc
  calc
    _ = 1 * degree a := (one_mul _).symm
    _ ≤ c.natAbs * degree a := Nat.mul_le_mul_right _ hone
    _ ≤ _ := hsum

def cleanTerms {k : ℕ} (p : Terms k) : Terms k := p.filter (fun t => t.1 ≠ 0)

theorem value_cleanTerms {k : ℕ} (p : Terms k) (x : Fin k → ℝ) :
    value (cleanTerms p) x = value p x := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨c,a⟩ := t
    by_cases h : c = 0
    · subst c
      simpa [cleanTerms, value, termValue] using ih
    · simp [cleanTerms, value, h] at ih ⊢
      rw [ih]
abbrev GridPoint (k q : ℕ) := Fin k → Fin (2 * q + 1)

noncomputable def decode {k q : ℕ} (u : GridPoint k q) : Fin k → ℝ :=
  fun i => ((u i : ℕ) : ℝ) / q - 1

theorem decode_bound {k q : ℕ} (hq : 0 < q) (u : GridPoint k q) (i : Fin k) :
    |decode u i| ≤ 1 := by
  unfold decode
  have hu : (u i).val ≤ 2 * q := by omega
  have hu' : ((u i).val : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hu
  have hd : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [div_nonneg (Nat.cast_nonneg (u i).val) hd.le]
  · linarith only [(div_le_iff₀ hd).mpr hu']

noncomputable def gridRound {k : ℕ} (q : ℕ) (x : Fin k → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    GridPoint k q := fun i =>
  ⟨⌊(x i + 1) * (q : ℝ)⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (by
    have hi := (abs_le.mp (hx i)).2
    push_cast
    nlinarith only [hi, Nat.cast_nonneg (α := ℝ) q]))⟩

theorem gridRound_error {k q : ℕ} (hq : 0 < q) (x : Fin k → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (i : Fin k) :
    |x i - decode (gridRound q x hx) i| ≤ (q : ℝ)⁻¹ := by
  let t : ℝ := (x i + 1) * (q : ℝ)
  have hd : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have ht : 0 ≤ t := mul_nonneg (by linarith [(abs_le.mp (hx i)).1]) hd.le
  have hi := Nat.floor_le ht
  have hj := Nat.lt_floor_add_one t
  change |x i - (((⌊t⌋₊ : ℕ) : ℝ) / (q : ℝ) - 1)| ≤ (q : ℝ)⁻¹
  have hlow : ((⌊t⌋₊ : ℕ) : ℝ) / q ≤ x i + 1 := (div_le_iff₀ hd).mpr hi
  rw [abs_of_nonneg (by linarith only [hlow]), ← one_div, le_div_iff₀ hd]
  have he : ((⌊t⌋₊ : ℕ) : ℝ) / q * q = ⌊t⌋₊ := div_mul_cancel₀ _ hd.ne'
  nlinarith only [hj, he]

def faces {k : ℕ} (i : Fin k) (c : ℤ) : Terms k := [(1, 0), (c, basisPower i 1)]

theorem value_faces {k : ℕ} (i : Fin k) (c : ℤ) (x : Fin k → ℝ) :
    value (faces i c) x = 1 + (c : ℝ) * x i := by
  simp only [faces, value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    termValue, monomialValue_basisPower, pow_one, add_zero]
  simp [monomialValue]

def augmentedFactors {k : ℕ} (fs : List (Terms k)) : List (Terms k) :=
  fs ++ (List.finRange k).flatMap (fun i => [faces i 1, faces i (-1)])

def chamberPolynomial {k : ℕ} (fs : List (Terms k)) : Terms k :=
  cleanTerms (productTerms ((augmentedFactors fs).map (fun f => mulTerms f f)))

theorem value_chamberPolynomial {k : ℕ} (fs : List (Terms k)) (x : Fin k → ℝ) :
    value (chamberPolynomial fs) x = ((augmentedFactors fs).map fun f => value f x ^ 2).prod := by
  simp [chamberPolynomial, value_cleanTerms, value_productTerms, value_mulTerms, pow_two,
    List.map_map, Function.comp_def]

theorem value_chamberPolynomial_zero {k : ℕ} (fs : List (Terms k)) (x : Fin k → ℝ)
    {f : Terms k} (hf : f ∈ augmentedFactors fs) (hfx : value f x = 0) :
    value (chamberPolynomial fs) x = 0 := by
  rw [value_chamberPolynomial]
  exact List.prod_eq_zero (List.mem_map.mpr ⟨f, hf, by simp [hfx]⟩)

theorem chamberPolynomial_bound {k : ℕ} (fs : List (Terms k))
    {t : ℤ × Exponents k} (h : t ∈ chamberPolynomial fs) :
    degree t.2 ≤ lipschitzBound (chamberPolynomial fs) := by
  obtain ⟨c,a⟩ := t
  have hc : c ≠ 0 := by
    simpa [chamberPolynomial, cleanTerms, List.mem_filter] using (List.mem_filter.mp h).2
  exact degree_term_le_lipschitzBound _ _ _ hc h

noncomputable def chamberDenominator {k : ℕ} (fs : List (Terms k)) : ℕ :=
  let p := chamberPolynomial fs
  let d := lipschitzBound p
  d * rootBound (criticalPolynomial p d).leadingCoeff + 1

theorem chamberDenominator_pos {k : ℕ} (fs : List (Terms k)) : 0 < chamberDenominator fs :=
  Nat.succ_pos _

theorem exists_sign_preserving_grid_point {k : ℕ} (fs : List (Terms k))
    (w : Fin k → ℝ) (hw : ∀ i, |w i| < 1)
    (hfs : ∀ f ∈ fs, value f w ≠ 0) :
    ∃ a : GridPoint k (chamberDenominator fs),
      ∀ f ∈ fs, 0 < value f w * value f (decode a) := by
  let p := chamberPolynomial fs
  let d := lipschitzBound p
  let U : Set (Fin k → ℝ) := {x | (∀ i, |x i| < 1) ∧ ∀ f ∈ fs, 0 < value f w * value f x}
  let S : Set (Fin k → ℝ) := {x | (∀ i, |x i| ≤ 1) ∧ ∀ f ∈ fs, 0 ≤ value f w * value f x}
  classical
  have hSU : U ⊆ S := fun _ hx => ⟨fun i => (hx.1 i).le, fun f hf => (hx.2 f hf).le⟩
  have hS : IsCompact S := by
    have he : S = Set.Icc (fun _ => -1) (fun _ => 1) ∩
        ⋂ f ∈ fs.toFinset, {x | 0 ≤ value f w * value f x} := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, Pi.le_def,
        Set.mem_iInter, List.mem_toFinset, abs_le, forall_and]
    rw [he]
    exact isCompact_Icc.inter_right (isClosed_iInter fun f => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_const.mul (continuous_value f)))
  have hU : IsOpen U := by
    have he : U = (⋂ i, {x : Fin k → ℝ | |x i| < 1}) ∩
        ⋂ f ∈ fs.toFinset, {x | 0 < value f w * value f x} := by
      ext x
      simp [U]
    rw [he]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).abs continuous_const).inter
      (isOpen_biInter_finset fun f _ =>
        isOpen_lt continuous_const (continuous_const.mul (continuous_value f)))
  have hzero (x : Fin k → ℝ) (hx : x ∈ S) (hn : x ∉ U) : value p x = 0 := by
    change ¬ ((∀ i, |x i| < 1) ∧ ∀ f ∈ fs, 0 < value f w * value f x) at hn
    push Not at hn
    by_cases hlt : ∀ i, |x i| < 1
    · obtain ⟨f, hf, hg⟩ := hn hlt
      have he := le_antisymm hg (hx.2 f hf)
      exact value_chamberPolynomial_zero fs x (List.mem_append_left _ hf)
        ((mul_eq_zero.mp he).resolve_left (hfs _ hf))
    · push Not at hlt
      obtain ⟨i, hi⟩ := hlt
      have he := le_antisymm (hx.1 i) hi
      rcases (abs_eq (show 0 ≤ (1 : ℝ) by norm_num)).mp he with hp | hm
      · apply value_chamberPolynomial_zero fs x (f := faces i (-1))
        · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩)
        · simp [value_faces, hp]
      · apply value_chamberPolynomial_zero fs x (f := faces i 1)
        · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩)
        · simp [value_faces, hm]
  have hpos : 0 < value p w := by
    rw [value_chamberPolynomial]
    apply List.prod_pos
    intro a ha
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
    apply sq_pos_of_ne_zero
    rcases List.mem_append.mp hf with h | h
    · exact hfs _ h
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
      have hwi := abs_lt.mp (hw i)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> rw [value_faces] <;> push_cast <;> linarith
  have hwU : w ∈ U := ⟨hw, fun f hf => mul_self_pos.mpr (hfs _ hf)⟩
  obtain ⟨x, hx, hxpos, hxroot⟩ := exists_critical_maximum p d (fun _ ht => chamberPolynomial_bound fs ht)
    S U hS hU hSU (fun _ h => h.1) hzero ⟨w, hSU hwU, hpos⟩
  let q := chamberDenominator fs
  have hq : 0 < q := chamberDenominator_pos fs
  let a := gridRound q x (hSU hx).1
  refine ⟨a, fun f hf => ?_⟩
  let P := (criticalPolynomial p d).leadingCoeff
  let H := rootBound P
  have hH : 0 < (H : ℝ) := Nat.cast_pos.mpr (rootBound_pos _)
  have hqr : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hHq : (d : ℝ) * H < q := by
    change (d : ℝ) * H < ((d * H + 1 : ℕ) : ℝ)
    push_cast
    linarith
  have hroot : (value p x)⁻¹ < (H : ℝ) := by
    have h := abs_root_lt_rootBound P (Polynomial.leadingCoeff_ne_zero.mpr
      (criticalPolynomial_ne_zero p d)) hxroot
    rwa [abs_of_pos (inv_pos.mpr hxpos)] at h
  have hsmall : (d : ℝ) * (q : ℝ)⁻¹ < value p x := by
    have h₁ : (d : ℝ) / q < (H : ℝ)⁻¹ := by
      rw [← one_div, div_lt_div_iff₀ hqr hH]
      simpa using hHq
    have h₂ : (H : ℝ)⁻¹ < value p x := by
      simpa using (inv_lt_inv₀ hH (inv_pos.mpr hxpos)).mpr hroot
    simpa [div_eq_mul_inv] using h₁.trans h₂
  let path : ℝ → Fin k → ℝ := fun t i => (1 - t) * x i + t * decode a i
  have hpath (t : ℝ) (ht : t ∈ Set.Icc 0 1) : 0 < value p (path t) := by
    have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hb (i : Fin k) : |path t i| ≤ 1 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ht', abs_of_nonneg ht.1]
      have h₁ := mul_le_mul_of_nonneg_left ((hSU hx).1 i) ht'
      have h₂ := mul_le_mul_of_nonneg_left (decode_bound hq a i) ht.1
      linarith
    have hd (i : Fin k) : |x i - path t i| ≤ (q : ℝ)⁻¹ := by
      rw [show x i - path t i = t * (x i - decode a i) by dsimp [path]; ring, abs_mul,
        abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_left (gridRound_error hq x _ i) ht.1).trans
        (mul_le_of_le_one_left (inv_nonneg.mpr hqr.le) ht.2)
    have h := (abs_le.mp (value_lipschitz p x (path t) (q : ℝ)⁻¹ (hSU hx).1 hb hd)).2
    change value p x - value p (path t) ≤ (d : ℝ) * (q : ℝ)⁻¹ at h
    linarith
  by_contra hn
  let g : ℝ → ℝ := fun t => value f w * value f (path t)
  have hg : Continuous g := continuous_const.mul ((continuous_value f).comp
    (continuous_pi fun i => (continuous_const.sub continuous_id).mul continuous_const
      |>.add (continuous_id.mul continuous_const)))
  have hg0 : 0 < g 0 := by simpa [g, path] using hx.2 f hf
  have hg1 : g 1 ≤ 0 := by simpa [g, path] using le_of_not_gt hn
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
    hg.continuousOn (show (0 : ℝ) ∈ Set.Icc (g 1) (g 0) from ⟨hg1, hg0.le⟩)
  exact (hpath t ht).ne' (value_chamberPolynomial_zero fs _ (List.mem_append_left _ hf)
    ((mul_eq_zero.mp hz).resolve_left (hfs _ hf)))

end Mo218543Grid

open OMA.S_mo_218543

namespace Mo218543Answer

open Filter Topology Mo218543Grid

abbrev Aux (n : ℕ) := Fin n → Fin 2
abbrev Coord (n : ℕ) := (Fin n ⊕ Aux n) × Fin 2
def dim (n : ℕ) : ℕ := (n + 2 ^ n) * 2

def auxEquiv (n : ℕ) : Aux n ≃ Fin (2 ^ n) :=
  finPiFinEquiv.trans (finCongr (by simp))

def coordEquiv (n : ℕ) : Coord n ≃ Fin (dim n) :=
  (Equiv.prodCongr ((Equiv.sumCongr (.refl _) (auxEquiv n)).trans finSumFinEquiv)
    (.refl _)).trans finProdFinEquiv

def mkSlope {n : ℕ} (i : Fin n) : Fin (dim n) := coordEquiv n (Sum.inl i, 0)
def mkIntercept {n : ℕ} (i : Fin n) : Fin (dim n) := coordEquiv n (Sum.inl i, 1)
def mkX {n : ℕ} (s : Aux n) : Fin (dim n) := coordEquiv n (Sum.inr s, 0)
def mkY {n : ℕ} (s : Aux n) : Fin (dim n) := coordEquiv n (Sum.inr s, 1)

def bits {n : ℕ} (s : Finset (Fin n)) : Aux n := fun i => if i ∈ s then 1 else 0

def asFinset {n : ℕ} (s : Aux n) : Finset (Fin n) := Finset.univ.filter (fun i => s i = 1)

theorem asFinset_bits {n : ℕ} (s : Finset (Fin n)) : asFinset (bits s) = s := by
  ext i
  by_cases h : i ∈ s <;> simp [asFinset, bits, h]

def slopeCheck {n : ℕ} (i j : Fin n) : Terms (dim n) :=
  [(1, basisPower (mkSlope i) 1), (-1, basisPower (mkSlope j) 1)]

def cellCheck {n : ℕ} (i : Fin n) (s : Aux n) : Terms (dim n) :=
  [(1, basisPower (mkSlope i) 1 + basisPower (mkX s) 1),
   (1, basisPower (mkIntercept i) 1), (-1, basisPower (mkY s) 1)]

def constraints (n : ℕ) : List (Terms (dim n)) :=
  ((List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => i < j).map (slopeCheck i)) ++
  ((List.finRange n).map (fun i => [(1, basisPower (mkSlope i) 1)]) ++
    ((List.finRange n).flatMap fun i =>
      (List.finRange (2 ^ n)).map fun s => cellCheck i ((auxEquiv n).symm s)))

theorem value_linear {k : ℕ} (i : Fin k) (w : Fin k → ℝ) :
    value [(1,basisPower i 1)] w = w i := by
  simp [value, termValue, monomialValue_basisPower]

theorem value_slopeCheck {n : ℕ} (i j : Fin n) (w : Fin (dim n) → ℝ) :
    value (slopeCheck i j) w = w (mkSlope i) - w (mkSlope j) := by
  simp [slopeCheck, value, termValue, monomialValue_basisPower, sub_eq_add_neg]

theorem value_cellCheck {n : ℕ} (i : Fin n) (s : Aux n) (w : Fin (dim n) → ℝ) :
    value (cellCheck i s) w =
      w (mkSlope i) * w (mkX s) + w (mkIntercept i) - w (mkY s) := by
  simp [cellCheck, value, termValue, monomialValue_basisPower, monomialValue_add, sub_eq_add_neg, add_assoc]

theorem slopeCheck_mem {n : ℕ} {i j : Fin n} (h : i < j) :
    slopeCheck i j ∈ constraints n := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  exact ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, by simpa using h, rfl⟩⟩

theorem linear_mem {n : ℕ} (i : Fin n) :
    [(1,basisPower (mkSlope i) 1)] ∈ constraints n := by
  apply List.mem_append_right
  apply List.mem_append_left
  exact List.mem_map_of_mem (List.mem_finRange i)

theorem cellCheck_mem {n : ℕ} (i : Fin n) (s : Aux n) : cellCheck i s ∈ constraints n := by
  apply List.mem_append_right
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_map.mpr ⟨auxEquiv n s, List.mem_finRange _, by simp⟩⟩

noncomputable def q (n : ℕ) : ℕ := chamberDenominator (constraints n)

def scaledCoordinate {n q : ℕ} (u : GridPoint (dim n) q) (i : Fin (dim n)) : ℤ :=
  ((u i).val : ℤ) - (q : ℤ)

def validGrid {n q : ℕ} (u : GridPoint (dim n) q) : Prop :=
  (∀ i j : Fin n, i < j → scaledCoordinate u (mkSlope i) ≠ scaledCoordinate u (mkSlope j)) ∧
    (∃ i : Fin n, scaledCoordinate u (mkSlope i) < 0) ∧
    (∃ i : Fin n, 0 < scaledCoordinate u (mkSlope i))

instance {n q : ℕ} (u : GridPoint (dim n) q) : Decidable (validGrid u) := by
  unfold validGrid
  infer_instance

def gap {n q : ℕ} (u : GridPoint (dim n) q) (i : Fin n) (s : Aux n) : ℤ :=
  scaledCoordinate u (mkSlope i) * scaledCoordinate u (mkX s) +
    (q : ℤ) * (scaledCoordinate u (mkIntercept i) - scaledCoordinate u (mkY s))

def hasSignPattern {n q : ℕ} (u : GridPoint (dim n) q) (s : Aux n) : Prop :=
  ∀ i : Fin n, if s i = 1 then 0 < gap u i s else gap u i s < 0

instance {n q : ℕ} (u : GridPoint (dim n) q) (s : Aux n) :
    Decidable (hasSignPattern u s) := by
  unfold hasSignPattern
  infer_instance

def gridPath {n q : ℕ} (u : GridPoint (dim n) q) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ k : Fin (n + 1), hasSignPattern u (bits ((Finset.univ.filter fun j : Fin n => j.val < k.val).map
    p.toEmbedding))

instance {n q : ℕ} (u : GridPoint (dim n) q) (p : Equiv.Perm (Fin n)) :
    Decidable (gridPath u p) := by
  unfold gridPath
  infer_instance

def countGrid {n q : ℕ} (u : GridPoint (dim n) q) : ℕ :=
  (Finset.univ.filter (gridPath u)).card

noncomputable def exactMaximum (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (GridPoint (dim n) (q n))).filter validGrid).sup countGrid

noncomputable def gridArrangement {n bound : ℕ} (u : GridPoint (dim n) bound) : Arrangement n :=
  ⟨fun i => decode u (mkSlope i), fun i => decode u (mkIntercept i)⟩

theorem decode_eq {n bound : ℕ} (u : GridPoint (dim n) bound) (h : 0 < bound)
    (i : Fin (dim n)) :
    decode u i = (scaledCoordinate u i : ℝ) / (bound : ℝ) := by
  have hb : (bound : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt h)
  simp only [decode, scaledCoordinate, Int.cast_sub, Int.cast_natCast, sub_div,
    div_self hb]

theorem admissible_grid_iff {n bound : ℕ} (u : GridPoint (dim n) bound) (h : 0 < bound) :
    Admissible (gridArrangement u) ↔ validGrid u := by
  have hb : 0 < (bound : ℝ) := Nat.cast_pos.mpr h
  simp only [Admissible, gridArrangement, validGrid, decode_eq u h]
  constructor
  · rintro ⟨hinj, ⟨i, hi⟩, ⟨j, hj⟩⟩
    refine ⟨fun a b hab he => hab.ne (hinj ?_), ⟨i, ?_⟩, ⟨j, ?_⟩⟩
    · exact congrArg (fun z : ℤ => (z : ℝ) / bound) he
    · exact_mod_cast (show (scaledCoordinate u (mkSlope i) : ℝ) < 0 by simpa [div_neg_iff, hb, not_lt_of_ge hb.le] using hi)
    · exact_mod_cast (div_pos_iff_of_pos_right hb).mp hj
  · rintro ⟨hd, ⟨i, hi⟩, ⟨j, hj⟩⟩
    refine ⟨fun a b he => ?_, ⟨i, ?_⟩, ⟨j, ?_⟩⟩
    · have he' : scaledCoordinate u (mkSlope a) = scaledCoordinate u (mkSlope b) := by
        exact_mod_cast (div_left_inj' hb.ne').mp he
      rcases lt_trichotomy a b with hab | hab | hab
      · exact (hd a b hab he').elim
      · exact hab
      · exact (hd b a hab he'.symm).elim
    · exact div_neg_of_neg_of_pos (by exact_mod_cast hi) hb
    · exact (div_pos_iff_of_pos_right hb).mpr (by exact_mod_cast hj)

theorem gap_eq {n bound : ℕ} (u : GridPoint (dim n) bound) (h : 0 < bound)
    (i : Fin n) (s : Aux n) :
    (gap u i s : ℝ) = (bound : ℝ)^2 * value (cellCheck i s) (decode u) := by
  have hb : (bound : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt h)
  rw [value_cellCheck]
  simp only [decode_eq u h, gap, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sub]
  field_simp
  ring

theorem pattern_iff {n bound : ℕ} (u : GridPoint (dim n) bound) (h : 0 < bound)
    (s : Aux n) :
    hasSignPattern u s ↔
      ∀ i : Fin n, if s i = 1 then 0 < value (cellCheck i s) (decode u)
        else value (cellCheck i s) (decode u) < 0 := by
  have hb : 0 < (bound : ℝ)^2 := pow_pos (Nat.cast_pos.mpr h) _
  apply forall_congr'
  intro i
  by_cases hi : s i = 1
  · simp only [hi, if_true]
    rw [← Int.cast_pos (R := ℝ), gap_eq u h, mul_pos_iff_of_pos_left hb]
  · simp only [hi, if_false]
    rw [← Int.cast_lt_zero (R := ℝ), gap_eq u h, mul_neg_iff]
    simp [hb, not_lt_of_ge hb.le]

theorem isCell_of_pattern {n bound : ℕ} (u : GridPoint (dim n) bound)
    (h : 0 < bound) (s : Finset (Fin n)) (hs : hasSignPattern u (bits s)) :
    IsCell (gridArrangement u) s := by
  rw [pattern_iff u h] at hs
  refine ⟨decode u (mkX (bits s)), decode u (mkY (bits s)), ?_, ?_⟩
  · intro i hi
    have hsign := hs i
    simp only [bits, hi, if_true] at hsign
    rw [value_cellCheck] at hsign
    exact sub_pos.mp hsign
  · intro i hi
    have hsign := hs i
    simp only [bits, hi, if_false] at hsign
    have hzero : (0 : Fin 2) ≠ 1 := by decide
    simp only [hzero, if_false] at hsign
    rw [value_cellCheck] at hsign
    exact sub_neg.mp hsign

theorem grid_count_le {n bound : ℕ} (u : GridPoint (dim n) bound) (h : 0 < bound) :
    countGrid u ≤ sinkWeight (gridArrangement u) := by
  classical
  unfold countGrid sinkWeight
  apply Finset.card_le_card
  intro p hp
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, fun k => ?_⟩
  exact isCell_of_pattern u h _ ((Finset.mem_filter.mp hp).2 k)

theorem exists_point_off_lines {n : ℕ} (A : Arrangement n) :
    ∃ x y : ℝ, ∀ i, height A i x < y := by
  classical
  let ys := (Finset.univ : Finset (Fin n)).image (fun i => height A i 0)
  obtain ⟨y, hy⟩ := ys.bddAbove
  exact ⟨0, y + 1, fun i => lt_of_le_of_lt
    (hy (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)) (by linarith)⟩

theorem constraints_sample_nonzero {n : ℕ} (A : Arrangement n) (hA : Admissible A)
    (hslope : ∀ i, A.slope i ≠ 0) :
    ∃ u : GridPoint (dim n) (q n), validGrid u ∧ sinkWeight A ≤ countGrid u := by
  classical
  have hwitness (s : Aux n) :
      ∃ x y : ℝ, (∀ i, height A i x ≠ y) ∧
        (IsCell A (asFinset s) →
          ∀ i, if s i = 1 then y < height A i x else height A i x < y) := by
    by_cases hs : IsCell A (asFinset s)
    · obtain ⟨x,y,h₁,h₂⟩ := hs
      have hp (i : Fin n) : if s i = 1 then y < height A i x else height A i x < y := by
        by_cases hi : s i = 1
        · simpa [hi] using h₁ i (by simp [asFinset, hi])
        · simpa [hi] using h₂ i (by simp [asFinset, hi])
      refine ⟨x,y, fun i => ?_, fun _ => hp⟩
      specialize hp i
      split at hp
      · exact hp.ne'
      · exact hp.ne
    · obtain ⟨x,y,h⟩ := exists_point_off_lines A
      exact ⟨x,y,fun i => (h i).ne, fun h' => (hs h').elim⟩
  choose wx wy wne wsign using hwitness
  let data : Coord n → ℝ := fun (a,b) =>
    match a with
    | Sum.inl i => if b = 0 then A.slope i else A.intercept i
    | Sum.inr s => if b = 0 then wx s else wy s
  let raw : Fin (dim n) → ℝ := data ∘ (coordEquiv n).symm
  have hraw : ∃ R : ℝ, 1 ≤ R ∧ ∀ i, |raw i| < R := by
    let vals := (Finset.univ : Finset (Fin (dim n))).image (fun i => |raw i|)
    obtain ⟨B,hB⟩ := vals.bddAbove
    refine ⟨max B 0 + 1, by linarith [le_max_right B (0 : ℝ)], fun i => ?_⟩
    have h := hB (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    linarith [le_max_left B (0 : ℝ)]
  obtain ⟨R,hR,hsmall⟩ := hraw
  have hpos : 0 < R := by linarith
  let w : Fin (dim n) → ℝ := fun i =>
    raw i / (if ((coordEquiv n).symm i).2 = 0 then R else R ^ 2)
  have hw : ∀ i, |w i| < 1 := by
    intro i
    have h := hsmall i
    have hRR : R ≤ R^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hR) hpos.le]
    dsimp [w]
    split
    · rw [abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
      simpa using h
    · have hr := pow_pos hpos 2
      rw [abs_div, abs_of_pos hr, div_lt_iff₀ hr]
      simpa using h.trans_le hRR
  have hm (i : Fin n) : w (mkSlope i) = A.slope i / R := by
    simp [w, raw, data, mkSlope]
  have hb (i : Fin n) : w (mkIntercept i) = A.intercept i / R^2 := by
    simp [w, raw, data, mkIntercept]
  have hx (s : Aux n) : w (mkX s) = wx s / R := by
    simp [w, raw, data, mkX]
  have hy (s : Aux n) : w (mkY s) = wy s / R^2 := by
    simp [w, raw, data, mkY]
  have hcell (i : Fin n) (s : Aux n) :
      value (cellCheck i s) w = (height A i (wx s) - wy s) / R^2 := by
    rw [value_cellCheck, hm, hb, hx, hy, height]
    field_simp
  have hf0 : ∀ f ∈ constraints n, value f w ≠ 0 := by
    intro f hf
    simp only [constraints, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hf
    rcases hf with ⟨i, _, j, ⟨_, hij⟩, rfl⟩ | ⟨i, _, rfl⟩ | ⟨i, _, s, _, rfl⟩
    · rw [value_slopeCheck, hm, hm, ← sub_div]
      exact div_ne_zero (sub_ne_zero.mpr (fun h => hij.ne (hA.1 h))) hpos.ne'
    · rw [value_linear, hm]
      exact div_ne_zero (hslope i) hpos.ne'
    · rw [hcell]
      exact div_ne_zero (sub_ne_zero.mpr (wne _ _)) (pow_ne_zero _ hpos.ne')
  obtain ⟨u, huz⟩ := exists_sign_preserving_grid_point (constraints n) w hw hf0
  have hq : 0 < q n := chamberDenominator_pos _
  refine ⟨u, (admissible_grid_iff u hq).mp ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i j he
      by_contra hneq
      have horder : i < j ∨ j < i := lt_or_gt_of_ne hneq
      rcases horder with h | h
      · have ht := huz _ (slopeCheck_mem h)
        simp only [value_slopeCheck] at ht
        change decode u (mkSlope i) = decode u (mkSlope j) at he
        rw [he, sub_self, mul_zero] at ht
        exact (lt_irrefl _ ht)
      · have ht := huz _ (slopeCheck_mem h)
        simp only [value_slopeCheck] at ht
        change decode u (mkSlope i) = decode u (mkSlope j) at he
        rw [he, sub_self, mul_zero] at ht
        exact (lt_irrefl _ ht)
    · obtain ⟨i,hi⟩ := hA.2.1
      have hs := huz _ (linear_mem i)
      rw [value_linear, value_linear, hm, mul_pos_iff] at hs
      exact ⟨i, (hs.resolve_left (fun h => (div_neg_of_neg_of_pos hi hpos).not_gt h.1)).2⟩
    · obtain ⟨i,hi⟩ := hA.2.2
      have hs := huz _ (linear_mem i)
      rw [value_linear, value_linear, hm, mul_pos_iff] at hs
      exact ⟨i, (hs.resolve_right (fun h => (div_pos hi hpos).not_gt h.1)).2⟩
  · unfold countGrid sinkWeight
    apply Finset.card_le_card
    intro p hp
    have hmem (k : Fin (n + 1)) : IsCell A (pathPrefix p k.val) :=
      (Finset.mem_filter.mp hp).2 k
    have hpaths : ∀ k : Fin (n + 1), hasSignPattern u (bits (pathPrefix p k.val)) := by
      intro k
      let s := bits (pathPrefix p k.val)
      have hs : IsCell A (asFinset s) := by
        simpa [s, asFinset_bits] using hmem k
      change hasSignPattern u s
      rw [pattern_iff u hq]
      intro i
      have h := huz _ (cellCheck_mem i s)
      rw [hcell, mul_pos_iff] at h
      have hw := wsign s hs i
      by_cases hi : s i = 1
      · simp only [hi, if_true] at hw ⊢
        exact (h.resolve_right (fun h' =>
          (div_pos (sub_pos.mpr hw) (pow_pos hpos _)).not_gt h'.1)).2
      · simp only [hi, if_false] at hw ⊢
        exact (h.resolve_left (fun h' =>
          (div_neg_of_neg_of_pos (sub_neg.mpr hw) (pow_pos hpos _)).not_gt h'.1)).2
    exact (@Finset.mem_filter _ (gridPath u) (fun p => instDecidableGridPath u p) _ p).mpr
      ⟨Finset.mem_univ p, hpaths⟩

noncomputable def shifted {n : ℕ} (A : Arrangement n) (c : ℝ) : Arrangement n :=
  ⟨fun i => A.slope i - c, A.intercept⟩

theorem height_shifted {n : ℕ} (A : Arrangement n) (c : ℝ) (i : Fin n) (x : ℝ) :
    height (shifted A c) i x = height A i x - c * x := by
  unfold height shifted
  ring

theorem isCell_shifted {n : ℕ} (A : Arrangement n) (c : ℝ) (s : Finset (Fin n)) :
    IsCell (shifted A c) s ↔ IsCell A s := by
  simp only [IsCell, height_shifted]
  constructor
  · rintro ⟨x,y,h₁,h₂⟩
    exact ⟨x, y + c * x, fun i hi => by linarith only [h₁ i hi],
      fun i hi => by linarith only [h₂ i hi]⟩
  · rintro ⟨x,y,h₁,h₂⟩
    exact ⟨x, y - c * x, fun i hi => sub_lt_sub_right (h₁ i hi) _,
      fun i hi => sub_lt_sub_right (h₂ i hi) _⟩

theorem weight_shifted {n : ℕ} (A : Arrangement n) (c : ℝ) :
    sinkWeight (shifted A c) = sinkWeight A := by
  classical
  unfold sinkWeight
  congr 1
  ext p
  simp_rw [Finset.mem_filter, isCell_shifted]

theorem constraints_sample {n : ℕ} (A : Arrangement n) (hA : Admissible A) :
    ∃ u : GridPoint (dim n) (q n), validGrid u ∧ sinkWeight A ≤ countGrid u := by
  obtain ⟨i, hi⟩ := hA.2.1
  obtain ⟨j, hj⟩ := hA.2.2
  have hrat : ∃ c : ℝ, A.slope i < c ∧ c < A.slope j ∧ ∀ k, A.slope k ≠ c := by
    have hinf : (Set.Ioo (A.slope i) (A.slope j)).Infinite :=
      Set.Ioo_infinite (hi.trans hj)
    have hfin : (Set.range A.slope).Finite := Set.finite_range _
    obtain ⟨c, hc, hnot⟩ := (hinf.sdiff hfin).nonempty
    exact ⟨c, hc.1, hc.2, fun k h => hnot ⟨k, h⟩⟩
  obtain ⟨c, hci, hcj, hc⟩ := hrat
  have hadm : Admissible (shifted A c) :=
    ⟨fun _ _ h => hA.1 (sub_left_inj.mp h), ⟨i, sub_neg.mpr hci⟩, ⟨j, sub_pos.mpr hcj⟩⟩
  rw [← weight_shifted A c]
  exact constraints_sample_nonzero _ hadm (fun k => sub_ne_zero.mpr (hc k))

theorem admissible_exists (n : ℕ) (hn : 2 ≤ n) : ∃ A : Arrangement n, Admissible A := by
  refine ⟨⟨fun i => (i.val : ℝ) - 1 / 2, fun _ => 0⟩, ?_⟩
  refine ⟨?_, ⟨⟨0, by omega⟩, by norm_num⟩, ⟨⟨1, by omega⟩, by norm_num⟩⟩
  intro a b h
  apply Fin.ext
  exact_mod_cast sub_left_inj.mp h

theorem exactMaximum_spec (n : ℕ) (hn : 2 ≤ n) : IsMaximum n (exactMaximum n) := by
  classical
  have hq : 0 < q n := chamberDenominator_pos _
  let valid : Finset (GridPoint (dim n) (q n)) := Finset.univ.filter validGrid
  have mem_valid (u : GridPoint (dim n) (q n)) : u ∈ valid ↔ validGrid u := by
    exact (@Finset.mem_filter _ validGrid (fun u => instDecidableValidGrid u) _ u).trans (by simp)
  have hupper (A : Arrangement n) (hA : Admissible A) : sinkWeight A ≤ exactMaximum n := by
    obtain ⟨u, hu, hcount⟩ := constraints_sample A hA
    exact hcount.trans (Finset.le_sup (f := countGrid) ((mem_valid u).mpr hu))
  refine ⟨hupper, ?_⟩
  obtain ⟨A, hA⟩ := admissible_exists n hn
  obtain ⟨u, hu, _⟩ := constraints_sample A hA
  obtain ⟨v, hv, heq⟩ := Finset.exists_mem_eq_sup valid ⟨u, (mem_valid u).mpr hu⟩ countGrid
  have hva := (admissible_grid_iff v hq).mpr ((mem_valid v).mp hv)
  refine ⟨gridArrangement v, hva, le_antisymm (hupper _ hva) ?_⟩
  exact heq.le.trans (grid_count_le v hq)

end Mo218543Answer

theorem OMA.solution : type_of% @OMA.S_mo_218543.main := by
  exact ⟨Mo218543Answer.exactMaximum, Mo218543Answer.exactMaximum_spec⟩
