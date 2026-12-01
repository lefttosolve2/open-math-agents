import OMAStatements.S_oeis_a113424

namespace OMA.R_oeis_a113424_R1

open PowerSeries OMA.S_oeis_a113424

/-- Construct the normalized integer series with the prescribed factorial diagonal. -/
def H1 : Prop := ∃ G : PowerSeries ℤ, constantCoeff G = 1 ∧
  ∀ n : ℕ, coeff n (G ^ (60 * n)) = (a n : ℤ)

/-- At each primitive base index and level, check only a finite range of exponents. -/
def H2 : Prop := ∀ G : PowerSeries ℤ, constantCoeff G = 1 →
    (∀ n : ℕ, coeff n (G ^ (60 * n)) = (a n : ℤ)) →
    ∀ k p m t : ℕ, 1 ≤ k → p.Prime → 7 ≤ p → ¬ p ∣ m → k ≤ m * p ^ (t + 1) →
    (p : ℤ) ^ (3 * (t + 1)) ∣
      coeff (m * p ^ (t + 1)) (G ^ (k * (m * p ^ (t + 1)))) -
      coeff (m * p ^ t) (G ^ (k * (m * p ^ t)))

/-- The first differing coefficient is detected by the diagonal of powers. -/
lemma diagonal_unique (F Y : PowerSeries ℚ)
    (hF : constantCoeff F = 1) (hY : constantCoeff Y = 1)
    (h : ∀ n : ℕ, coeff n (F ^ (60 * n)) = coeff n (Y ^ (60 * n))) : F = Y := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, coeff_zero_eq_constantCoeff, hF, hY]
    let r := 60 * n
    let U : PowerSeries ℚ := ∑ i ∈ Finset.range r, F ^ i * Y ^ (r - 1 - i)
    have hU : constantCoeff U = r := by simp [U, hF, hY]
    have hmul : (F - Y) * U = F ^ r - Y ^ r := (Commute.all F Y).mul_geom_sum₂ r
    have hzero : coeff n ((F - Y) * U) = 0 := by rw [hmul, map_sub, h n, sub_self]
    rw [coeff_mul, Finset.sum_eq_single_of_mem (n, 0) (by simp)] at hzero
    · rw [map_sub, coeff_zero_eq_constantCoeff, hU] at hzero
      have hr : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.mul_ne_zero (by decide) hn)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hr)
    · intro x hx hne
      obtain ⟨i, j⟩ := x
      have hij : i + j = n := by simpa using hx
      have hi : i < n := by
        by_contra! hi
        exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      simp [ih i hi]

lemma coeff_map_pow (G : PowerSeries ℤ) (d k : ℕ) :
    coeff d ((PowerSeries.map (Int.castRingHom ℚ) G) ^ k) = (coeff d (G ^ k) : ℤ) := by
  rw [← map_pow]
  rfl

/-- Integer binomial coefficients make the triangular interpolation valid modulo any additive subgroup. -/
theorem binomial_values_mem {V : Type*} [AddCommGroup V] (L : AddSubgroup V)
    (f d : ℕ → V) (M : ℕ)
    (expand : ∀ k, f k = ∑ i ∈ Finset.range (k + 1), (k.choose i) • d i)
    (cutoff : ∀ i, M < i → d i = 0)
    (initial : ∀ k, k ≤ M → f k ∈ L) : ∀ k, f k ∈ L := by
  have coeff_mem : ∀ i, i ≤ M → d i ∈ L := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have prior : (∑ j ∈ Finset.range i, (i.choose j) • d j) ∈ L := by
        apply L.sum_mem
        intro j hj
        have hji := Finset.mem_range.mp hj
        exact L.nsmul_mem (ih j hji (by omega)) _
      have value := initial i hi
      rw [expand, Finset.sum_range_succ, Nat.choose_self, one_smul] at value
      simpa using L.sub_mem value prior
  intro k
  rw [expand]
  apply L.sum_mem
  intro i _
  apply L.nsmul_mem
  by_cases hi : i ≤ M
  · exact coeff_mem i hi
  · rw [cutoff i (by omega)]
    exact L.zero_mem


theorem higher_coeff_pow_vanish (F : PowerSeries ℤ) (hF : constantCoeff F = 1)
    (m i : ℕ) (h : m < i) : coeff m ((F ^ m - 1) ^ i) = 0 := by
  obtain ⟨G, hG⟩ : (X : PowerSeries ℤ) ∣ F ^ m - 1 := X_dvd_iff.mpr (by simp [hF])
  rw [hG, mul_pow, coeff_X_pow_mul', if_neg (by omega)]


lemma coeff_pow_binomial (G : PowerSeries ℤ) (m k : ℕ) :
    coeff m (G ^ (k*m)) = ∑ i ∈ Finset.range (k+1),
      (k.choose i) • coeff m ((G ^ m - 1) ^ i) := by
  rw [Nat.mul_comm k m, pow_mul]
  conv_lhs => rw [← sub_add_cancel (G ^ m) 1, add_pow, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [one_pow, mul_one]
  rw [← map_natCast (C : ℤ →+* PowerSeries ℤ), coeff_mul_C, nsmul_eq_mul, mul_comm]

lemma all_exponents (G : PowerSeries ℤ) (hG : constantCoeff G = 1)
    {m M : ℕ} (hm : 0 < m) (hM : m ≤ M) (q : ℤ)
    (small : ∀ k : ℕ, 1 ≤ k → k ≤ M →
      q ∣ coeff M (G ^ (k*M)) - coeff m (G ^ (k*m))) :
    ∀ k : ℕ, q ∣ coeff M (G ^ (k*M)) - coeff m (G ^ (k*m)) := by
  let f := fun k : ℕ => coeff M (G ^ (k*M)) - coeff m (G ^ (k*m))
  let d := fun i : ℕ => coeff M ((G ^ M - 1) ^ i) - coeff m ((G ^ m - 1) ^ i)
  have all_mem := binomial_values_mem (AddSubgroup.zmultiples q) f d M
  simp only [Int.mem_zmultiples_iff] at all_mem
  apply all_mem
  · intro k
    simp only [f, d, coeff_pow_binomial, ← Finset.sum_sub_distrib, nsmul_sub]
  · intro i hi
    simp [d, higher_coeff_pow_vanish G hG _ i hi, higher_coeff_pow_vanish G hG _ i (by omega : m < i)]
  · intro k hk
    obtain rfl | hpos := Nat.eq_zero_or_pos k
    · have hm' : m ≠ 0 := by omega
      have hM' : M ≠ 0 := by omega
      simp [f, PowerSeries.coeff_one, hm', hM']
    · exact small k hpos hk

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a113424.main := by
  intro h₁ h₂ F hF hdiag
  obtain ⟨G, hG, hGdiag⟩ := h₁
  let Y := PowerSeries.map (Int.castRingHom ℚ) G
  have hY : constantCoeff Y = 1 := by
    change ((constantCoeff G : ℤ) : ℚ) = 1
    rw [hG, Int.cast_one]
  have hFY : F = Y := by
    apply diagonal_unique _ _ hF hY
    intro n
    rw [hdiag, coeff_map_pow, hGdiag, Int.cast_natCast]
  subst F
  constructor
  · intro n
    exact ⟨coeff n G, rfl⟩
  · intro k p n j hk hp hp7 hn hj
    obtain ⟨e, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.ne_one
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hpos : 0 < m * p ^ (e + t) :=
      Nat.mul_pos (Nat.pos_of_ne_zero (fun h => hm (h ▸ dvd_zero p))) (pow_pos hp.pos _)
    have hle : m * p ^ (e + t) ≤ m * p ^ (e + t + 1) := by
      rw [pow_succ, ← Nat.mul_assoc]
      exact Nat.le_mul_of_pos_right _ hp.pos
    obtain ⟨z, hz⟩ := all_exponents G hG hpos hle ((p : ℤ) ^ (3 * (e + t + 1)))
      (fun l hl hlM => h₂ G hG hGdiag l p m (e + t) hl hp hp7 hm hlM) k
    have heq₁ : n * p ^ (t + 1) = m * p ^ (e + t + 1) := by
      rw [hnm, Nat.add_assoc, pow_add p e]; ring
    have heq₀ : n * p ^ t = m * p ^ (e + t) := by
      rw [hnm, pow_add]; ring
    refine ⟨(p : ℤ) ^ (3 * e) * z, ?_⟩
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one, b, heq₁, heq₀, Y, coeff_map_pow]
    have hpows : (p : ℤ) ^ (3 * (e + t + 1)) = (p : ℤ) ^ (3 * (t + 1)) * (p : ℤ) ^ (3 * e) := by
      rw [← pow_add]; congr 1; omega
    rw [hpows, mul_assoc] at hz
    exact_mod_cast hz

end OMA.R_oeis_a113424_R1
