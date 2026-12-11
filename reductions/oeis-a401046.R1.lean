import OMAStatements.S_oeis_a401046

namespace OMA.R_oeis_a401046_R1

open Polynomial

private noncomputable def quadratic (c : ℤ) : ℤ[X] := C 2 * X ^ 2 + C c

private theorem quadratic_degree_lt (c : ℤ) :
    (C c).degree < (C (2 : ℤ) * X ^ 2).degree := by
  rw [degree_C_mul_X_pow _ (by norm_num)]
  exact degree_C_le.trans_lt (by decide)

private theorem quadratic_degree (c : ℤ) : (quadratic c).degree = (2 : ℕ) := by
  rw [quadratic, degree_add_eq_left_of_degree_lt (quadratic_degree_lt c),
    degree_C_mul_X_pow _ (by norm_num)]

private theorem quadratic_leading (c : ℤ) : (quadratic c).leadingCoeff = 2 := by
  rw [quadratic, leadingCoeff_add_of_degree_lt' (quadratic_degree_lt c),
    leadingCoeff_C_mul_X_pow]

private theorem quadratic_irreducible (c : ℤ) (hc : c = -3 ∨ c = 3) :
    Irreducible (quadratic c) := by
  have h3 : (3 : ℤ) ∣ c := by rcases hc with rfl | rfl <;> decide
  have h9 : ¬ (3 : ℤ) ^ 2 ∣ c := by rcases hc with rfl | rfl <;> decide
  have hprime : (Ideal.span ({3} : Set ℤ)).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (3 : ℤ) ≠ 0)).2
      (Int.prime_iff_natAbs_prime.2 (by decide))
  apply irreducible_of_eisenstein_criterion hprime
  · rw [quadratic_leading, Ideal.mem_span_singleton]
    decide
  · intro j hj
    have hj' : j < 2 := by simpa [quadratic_degree] using hj
    rw [Ideal.mem_span_singleton]
    interval_cases j
    · simpa [quadratic, coeff_C_mul_X_pow, coeff_C] using h3
    · norm_num only [quadratic, coeff_add, coeff_C_mul_X_pow, coeff_C, Nat.reduceEqDiff,
        if_false, zero_add, dvd_zero]
  · rw [quadratic_degree]
    decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simpa [quadratic, coeff_C_mul_X_pow, coeff_C] using h9
  · rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro d hd
    have hd₂ : d ∣ (2 : ℤ) := by
      simpa only [quadratic, coeff_add, coeff_C_mul_X_pow, coeff_C, if_pos rfl, if_true,
        show (2 : ℕ) ≠ 0 by decide, if_false, add_zero] using
        (C_dvd_iff_dvd_coeff d (quadratic c)).mp hd 2
    have hd₀ : d ∣ c := by
      simpa [quadratic, coeff_C_mul_X_pow, coeff_C] using
        (C_dvd_iff_dvd_coeff d (quadratic c)).mp hd 0
    have hd₃ : d ∣ (3 : ℤ) := by
      rcases hc with rfl | rfl
      · simpa using hd₀
      · exact hd₀
    exact isUnit_iff_dvd_one.mpr (by simpa using dvd_sub hd₃ hd₂)

private theorem pair_admissible (q : ℕ) (hq : q.Prime) :
    ∃ m : ℕ, m < q ∧
      ¬ (q : ℤ) ∣ (quadratic (-3)).eval (m : ℤ) * (quadratic 3).eval (m : ℤ) := by
  by_cases h : q = 3
  · subst q
    refine ⟨1, by decide, ?_⟩
    norm_num [quadratic]
  · refine ⟨0, hq.pos, ?_⟩
    intro hd
    have hd' : (q : ℤ) ∣ (9 : ℤ) := by simpa [quadratic] using hd
    have hd₉ : q ∣ 9 := by exact_mod_cast hd'
    have hd₃ : q ∣ 3 := (hq.dvd_mul.mp (show q ∣ 3 * 3 from hd₉)).elim id id
    exact h ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hd₃)

private theorem eval_pair (m : ℕ) (hm : 2 ≤ m) :
    ((quadratic (-3)).eval (m : ℤ)).natAbs = 2 * m ^ 2 - 3 ∧
    ((quadratic 3).eval (m : ℤ)).natAbs = 2 * m ^ 2 + 3 := by
  have h : 3 ≤ 2 * m ^ 2 := by
    have hm₂ := Nat.pow_le_pow_left hm 2
    omega
  have h₁ : (quadratic (-3)).eval (m : ℤ) = ((2 * m ^ 2 - 3 : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h]
    simp [quadratic, sub_eq_add_neg]
  have h₂ : (quadratic 3).eval (m : ℤ) = ((2 * m ^ 2 + 3 : ℕ) : ℤ) := by
    push_cast
    simp [quadratic]
  exact ⟨by rw [h₁, Int.natAbs_natCast], by rw [h₂, Int.natAbs_natCast]⟩

private theorem square_iff (n : ℕ) :
    (∃ k p : ℕ, n = k ^ 2 ∧ n = p + (p + 6) ∧ p.Prime ∧ (p + 6).Prime) ↔
      ∃ m : ℕ, 2 ≤ m ∧ n = (2 * m) ^ 2 ∧
        ((quadratic (-3)).eval (m : ℤ)).natAbs.Prime ∧
        ((quadratic 3).eval (m : ℤ)).natAbs.Prime := by
  constructor
  · rintro ⟨k, p, hk, hp, hp₁, hp₂⟩
    have hkk : 2 ∣ k * k := by
      refine ⟨p + 3, ?_⟩
      rw [← pow_two, ← hk, hp]
      omega
    obtain ⟨m, hm⟩ := (Nat.prime_two.dvd_mul.mp hkk).elim id id
    have he : 2 * m ^ 2 = p + 3 := by
      have hs : n = 4 * m ^ 2 := by rw [hk, hm]; ring
      omega
    have hm₂ : 2 ≤ m := by
      by_contra! h
      interval_cases m <;> norm_num at he
    obtain ⟨h₁, h₂⟩ := eval_pair m hm₂
    refine ⟨m, hm₂, hk.trans (congrArg (fun x : ℕ => x ^ 2) hm), ?_, ?_⟩
    · rwa [h₁, show 2 * m ^ 2 - 3 = p by omega]
    · rwa [h₂, show 2 * m ^ 2 + 3 = p + 6 by omega]
  · rintro ⟨m, hm, rfl, hm₁, hm₂⟩
    obtain ⟨h₁, h₂⟩ := eval_pair m hm
    have h : 3 ≤ 2 * m ^ 2 := by
      have h' := Nat.pow_le_pow_left hm 2
      omega
    refine ⟨2 * m, 2 * m ^ 2 - 3, rfl, ?_, ?_, ?_⟩
    · have hs : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
      omega
    · rwa [h₁] at hm₁
    · rwa [h₂, show 2 * m ^ 2 + 3 = (2 * m ^ 2 - 3) + 6 by omega] at hm₂

/-- Number of residues modulo `q` at which the product vanishes. -/
private noncomputable def rootCount (f g : ℤ[X]) (q : ℕ) : ℕ :=
  ((Finset.range q).filter fun m : ℕ => (q : ℤ) ∣ f.eval (m : ℤ) * g.eval (m : ℤ)).card

open scoped BigOperators

/-- Bateman–Horn singular series truncated to primes strictly less than `N`. -/
private noncomputable def partialProduct (f g : ℤ[X]) (N : ℕ) : ℝ :=
  ∏ q ∈ (Finset.range N).filter Nat.Prime,
    (1 - (rootCount f g q : ℝ) / q) / (1 - 1 / (q : ℝ)) ^ 2

private theorem roots_lt (q : ℕ) (hq : q.Prime) :
    rootCount (quadratic (-3)) (quadratic 3) q < q := by
  obtain ⟨m, hm, hnd⟩ := pair_admissible q hq
  unfold rootCount
  calc
    _ < (Finset.range q).card :=
      Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨m, Finset.mem_range.mpr hm, hnd⟩)
    _ = q := Finset.card_range q

/-- The infinitude consequence of Bateman–Horn for two distinct quadratics whose singular series
converges to a positive real. -/
def H1 : Prop :=
  ∀ f g : ℤ[X], f.natDegree = 2 → g.natDegree = 2 →
    0 < f.leadingCoeff → 0 < g.leadingCoeff → Irreducible f → Irreducible g → f ≠ g →
    (∀ q : ℕ, q.Prime → rootCount f g q < q) →
    (∃ C > 0, Filter.Tendsto (partialProduct f g) Filter.atTop (nhds C)) →
    ∀ B : ℕ, ∃ m : ℕ, B < m ∧ (f.eval (m : ℤ)).natAbs.Prime ∧ (g.eval (m : ℤ)).natAbs.Prime

/-- The singular series for `2X² − 3` and `2X² + 3` converges to a positive real. -/
def H2 : Prop :=
  ∃ C > 0, Filter.Tendsto (partialProduct (quadratic (-3)) (quadratic 3)) Filter.atTop (nhds C)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401046.main := by
  intro h hseries
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨m, hm, hp₁, hp₂⟩ := h (quadratic (-3)) (quadratic 3)
    (natDegree_eq_of_degree_eq_some (quadratic_degree _))
    (natDegree_eq_of_degree_eq_some (quadratic_degree _))
    (by rw [quadratic_leading]; decide) (by rw [quadratic_leading]; decide)
    (quadratic_irreducible _ (Or.inl rfl)) (quadratic_irreducible _ (Or.inr rfl))
    (by
      intro he
      have hc := congrArg (fun f : ℤ[X] => f.coeff 0) he
      norm_num [quadratic, coeff_C_mul_X_pow, coeff_C] at hc)
    roots_lt hseries (B + 1)
  have hm₂ : 2 ≤ m := by omega
  have hle : (2 * m) ^ 2 ≤ B := hB ((square_iff _).2 ⟨m, hm₂, rfl, hp₁, hp₂⟩)
  have hm_sq := Nat.le_mul_self m
  nlinarith

end OMA.R_oeis_a401046_R1
