import OMAStatements.S_mo_369125

/-!
mo-369125 (pending statement, scalar case): averaging over all index tuples factorises,
`E[f_n] = q ^ n` with `q = E[(1 - a x²)²] = 1 - 2 a E[x²] + a² E[x⁴] ≥ 0`. A sequence `q ^ n` with `q ≥ 0`
converges exactly when `q ≤ 1`, and `q ≤ 1` is `a² E[x⁴] ≤ 2 a E[x²]`, i.e. `a ≤ 2 E[x²] / E[x⁴]`.
-/

namespace Prod369125

open Filter

/-- `E[f_n] = (E[(1 - a x²)²]) ^ n`. -/
theorem expectedF_eq (m : ℕ) (x : Fin m → ℝ) (a : ℝ) (n : ℕ) :
    OMA.S_mo_369125.expectedF m x a n = ((∑ i, (1 - a * x i ^ 2) ^ 2) / m) ^ n := by
  unfold OMA.S_mo_369125.expectedF
  have h1 : ∀ t : Fin n → Fin m, (∏ j, (1 - a * x (t j) ^ 2)) ^ 2 =
      ∏ j, (1 - a * x (t j) ^ 2) ^ 2 := fun t => by rw [Finset.prod_pow]
  simp_rw [h1]
  rw [div_pow, Finset.sum_pow' Finset.univ (fun i => (1 - a * x i ^ 2) ^ 2) n,
    Fintype.piFinset_univ]

/-- `E[(1 - a x²)²] = 1 - 2 a E[x²] + a² E[x⁴]`. -/
theorem mean_sq_eq (m : ℕ) (hm : 0 < m) (x : Fin m → ℝ) (a : ℝ) :
    (∑ i, (1 - a * x i ^ 2) ^ 2) / m =
      1 - 2 * a * OMA.S_mo_369125.moment m x 2 + a ^ 2 * OMA.S_mo_369125.moment m x 4 := by
  unfold OMA.S_mo_369125.moment
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h : ∀ i, (1 - a * x i ^ 2) ^ 2 = 1 - 2 * a * x i ^ 2 + a ^ 2 * x i ^ 4 := fun i => by ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  field_simp

end Prod369125

open Filter Prod369125 in
theorem OMA.solution : type_of% @OMA.S_mo_369125.main := by
  intro m x hx a ha
  obtain ⟨i0, hi0⟩ := hx
  have hm : 0 < m := Fin.pos i0
  set q : ℝ := (∑ i, (1 - a * x i ^ 2) ^ 2) / (m : ℝ) with hq
  have hq0 : 0 ≤ q := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hF : OMA.S_mo_369125.expectedF m x a = fun n => q ^ n := funext (expectedF_eq m x a)
  have hm4 : 0 < OMA.S_mo_369125.moment m x 4 := by
    unfold OMA.S_mo_369125.moment
    apply div_pos _ (by exact_mod_cast hm)
    have : 0 < x i0 ^ 4 := by positivity
    calc (0 : ℝ) < x i0 ^ 4 := this
      _ ≤ ∑ i, x i ^ 4 := Finset.single_le_sum (f := fun i => x i ^ 4)
          (fun i _ => by positivity) (Finset.mem_univ i0)
  have hqm := mean_sq_eq m hm x a
  rw [← hq] at hqm
  have hkey : q ≤ 1 ↔ a ≤ 2 * OMA.S_mo_369125.moment m x 2 / OMA.S_mo_369125.moment m x 4 := by
    rw [hqm, le_div_iff₀ hm4]
    constructor
    · intro h
      have h2 : a * (a * OMA.S_mo_369125.moment m x 4) ≤ a * (2 * OMA.S_mo_369125.moment m x 2) := by
        nlinarith
      exact le_of_mul_le_mul_left h2 ha
    · intro h
      nlinarith
  rw [hF, ← hkey]
  constructor
  · rintro ⟨L, hL⟩
    by_contra h
    push Not at h
    exact not_tendsto_atTop_of_tendsto_nhds hL (tendsto_pow_atTop_atTop_of_one_lt h)
  · intro h
    rcases h.lt_or_eq with h | h
    · exact ⟨0, tendsto_pow_atTop_nhds_zero_of_lt_one hq0 h⟩
    · refine ⟨1, ?_⟩
      simp only [h, one_pow]
      exact tendsto_const_nhds
