import OMAStatements.S_mo_335398
namespace OMA.X_mo_335398
open OMA.S_mo_335398 Finset PowerSeries

variable {K : Type*} [Field K] [CharZero K]

theorem hs (q : ℕ → K) : HasSubst (schurLog q) :=
  HasSubst.of_constantCoeff_zero' (by simp [schurLog, ← coeff_zero_eq_constantCoeff_apply])

theorem coeff0 (q : ℕ → K) : coeff 0 (oneRow q) = 1 := by
  unfold oneRow
  rw [coeff_subst' (hs q)]
  rw [finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [coeff_zero_eq_constantCoeff_apply, map_pow]
    have : constantCoeff (schurLog q) = 0 := by
      simp [schurLog, ← coeff_zero_eq_constantCoeff_apply]
    rw [this, zero_pow hd, smul_zero]

theorem newton (q : ℕ → K) (m : ℕ) :
    coeff (m + 1) (oneRow q) * (m + 1) =
      ∑ j ∈ range (m + 1), q (j + 1) * coeff (m - j) (oneRow q) := by
  have hd := derivative_subst (f := exp K) (hs q)
  rw [derivative_exp] at hd
  have := congrArg (coeff m) hd
  unfold oneRow
  rw [coeff_derivative] at this
  rw [this, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    coeff i ((exp K).subst (schurLog q)) * coeff j (d⁄dX K (schurLog q)))]
  rw [← Finset.sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [coeff_derivative]
  simp only [schurLog, coeff_mk]
  have h1 : m.succ - 1 - j = m - j := by omega
  have h2 : m - (m - j) = j := by omega
  rw [h1, h2]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
  have : ((j + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  push_cast at this ⊢
  field_simp

theorem coeff0_exp_subst (a : PowerSeries K) (ha : constantCoeff a = 0) :
    coeff 0 ((exp K).subst a) = 1 := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' ha)]
  rw [finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, ha, zero_pow hd, smul_zero]

theorem coeff_wave (q W : ℕ → K) (h : K) (n : ℕ) :
    coeff n (wave q W h) = W n * h⁻¹ ^ n * coeff n (oneRow q) := by
  simp [wave, coeff_mk]

theorem raise_iter (W : ℕ → K) (hW : ∀ n, W n ≠ 0) (f : PowerSeries K) :
    ∀ k n, coeff (n + k) ((raise W)^[k] f) = W (n + k) / W n * coeff n f := by
  intro k
  induction k with
  | zero => intro n; simp [div_self (hW n)]
  | succ k ih =>
    intro n
    rw [Function.iterate_succ_apply', show n + (k + 1) = (n + k) + 1 by ring]
    simp only [raise, coeff_mk]
    rw [ih]
    field_simp [hW (n + k), hW n]

theorem main_identity (q W : ℕ → K) (h : K) (hh : h ≠ 0) (hW : ∀ n, W n ≠ 0) :
    hEuler h (wave q W h) = raisedSum q W h (wave q W h) := by
  ext n
  rcases n with _ | m
  · simp [hEuler, raisedSum, coeff_mk]
  · rw [hEuler, coeff_C_mul, coeff_succ_X_mul, coeff_derivative, coeff_wave]
    simp only [raisedSum, coeff_mk]
    have hterm : ∀ j ∈ range (m + 1), (h * h⁻¹ ^ (j + 1)) * q (j + 1) *
        coeff (m + 1) ((raise W)^[j + 1] (wave q W h)) =
        (h * W (m + 1) * h⁻¹ ^ (m + 1)) * (q (j + 1) * coeff (m - j) (oneRow q)) := by
      intro j hj
      rw [mem_range] at hj
      have := raise_iter W hW (wave q W h) (j + 1) (m - j)
      rw [show m - j + (j + 1) = m + 1 by omega] at this
      rw [this, coeff_wave]
      have hpow : h⁻¹ ^ (m + 1) = h⁻¹ ^ (j + 1) * h⁻¹ ^ (m - j) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      field_simp [hW (m - j)]
    rw [sum_congr rfl hterm, ← mul_sum, ← newton]
    ring

end OMA.X_mo_335398

open OMA.X_mo_335398 OMA.S_mo_335398 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_335398.main := by
  have hinj := IsFractionRing.injective (PowerSeries ℂ) FormalField
  have hvar0 : hvar ≠ 0 := by
    unfold hvar
    exact (map_ne_zero_iff _ hinj).mpr X_ne_zero
  refine ⟨?_, ?_, ?_, hvar0, ?_⟩
  · have hsl : schurLog (fun j : ℕ => if j = 1 then (1 : ℚ) else 0) = X := by
      ext n
      rcases n with _ | _ | n <;> simp [schurLog, coeff_X]
    ext n
    rw [coeff_wave]
    unfold oneRow
    rw [hsl, X_subst]
    simp
  · intro h
    have := congrArg (coeff 1) h
    simp [hEuler, coeff_derivative, coeff_exp] at this
  · intro p f h
    have hn := newton (fun j : ℕ => if j = 2 then (1 : ℚ) else 0) 1
    have h0 := coeff0 (fun j : ℕ => if j = 2 then (1 : ℚ) else 0)
    simp [h0] at hn
    have := congrArg (coeff (1 + 1)) h
    rw [hEuler, coeff_C_mul, coeff_succ_X_mul, coeff_derivative, coeff_succ_X_mul,
      show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul] at this
    simp only [f, p, coeff_wave, h0] at this
    norm_num at this hn
    linarith
  · intro q w
    simp only
    apply main_identity _ _ _ hvar0
    intro d
    unfold diagonal
    refine (map_ne_zero_iff _ hinj).mpr ?_
    intro h0
    have := coeff0_exp_subst (potential w d) (by
      simp [potential, ← coeff_zero_eq_constantCoeff_apply])
    rw [h0] at this
    simp at this
