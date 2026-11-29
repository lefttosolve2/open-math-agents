import OMAStatements.S_oeis_a153197

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a153197_Proof

open OMA.S_oeis_a153197 PowerSeries Finset
open scoped PowerSeries

noncomputable section

private lemma one_sub_X_mul_geom : (1 - X : S) * geom = 1 := by
  have h : constantCoeff (1 - X : S) ≠ 0 := by
    simp [map_sub, map_one, constantCoeff_X]
  exact PowerSeries.mul_inv_cancel (1 - X) h

private lemma strip_mul_cancel (b : ℕ) (f : S) :
    (1 - (b : S) * X - X ^ 2 * f) * strip b f = 1 := by
  have h : constantCoeff (1 - (b : S) * X - X ^ 2 * f) ≠ 0 := by
    simp [map_sub, map_mul, map_pow, map_one, constantCoeff_X]
  exact PowerSeries.mul_inv_cancel (1 - (b : S) * X - X ^ 2 * f) h

private lemma hasSubst_X_mul_geom : HasSubst (X * geom) := by
  apply HasSubst.of_constantCoeff_zero
  rw [map_mul, mul_eq_zero]
  left
  exact PowerSeries.constantCoeff_X

private lemma coeff_geom (n : ℕ) : coeff n geom = 1 := by
  have hrel : geom = 1 + X * geom := by
    linear_combination one_sub_X_mul_geom
  induction n with
  | zero =>
    have h0 := congr_arg (coeff 0) hrel
    simp [map_add, coeff_zero_eq_constantCoeff, constantCoeff_X] at h0
    rw [coeff_zero_eq_constantCoeff]
    exact h0
  | succ k ih =>
    have hk := congr_arg (coeff (k + 1)) hrel
    simp [map_add, coeff_one, coeff_succ_X_mul] at hk
    rw [hk, ih]

private lemma coeff_geom_mul_pow (j k : ℕ) :
    coeff k (geom * (X * geom) ^ j) = (k.choose j : ℚ) := by
  induction j generalizing k with
  | zero =>
    simp [coeff_geom]
  | succ j ih =>
    have hrel : geom * (X * geom) ^ (j + 1) =
        X * (geom * (X * geom) ^ (j + 1)) + X * (geom * (X * geom) ^ j) := by
      have h1 : (1 - X) * (geom * (X * geom) ^ (j + 1)) = X * (geom * (X * geom) ^ j) := by
        calc
          (1 - X) * (geom * (X * geom) ^ (j + 1))
              = ((1 - X) * geom) * (X * (geom * (X * geom) ^ j)) := by ring
          _ = 1 * (X * (geom * (X * geom) ^ j)) := by rw [one_sub_X_mul_geom]
          _ = X * (geom * (X * geom) ^ j) := one_mul _
      linear_combination h1
    induction k with
    | zero =>
      simp [coeff_zero_eq_constantCoeff, constantCoeff_X]
    | succ k ihk =>
      have hk := congr_arg (coeff (k + 1)) hrel
      simp [map_add, coeff_succ_X_mul] at hk
      rw [hk, ihk, ih k, Nat.choose_succ_succ, Nat.cast_add, add_comm]

private lemma coeff_X_pow_mul_eq_zero {j k : ℕ} (h : k < j) (f : S) :
    coeff k (X ^ j * f) = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hp1 : p.1 < j := lt_of_le_of_lt (Nat.le_of_add_right_le (Finset.mem_antidiagonal.mp hp).le) h
  rw [coeff_X_pow, if_neg (ne_of_lt hp1), zero_mul]

private lemma coeff_binom (f : S) (n : ℕ) :
    coeff n (binom f) = ∑ j ∈ range (n + 1), (n.choose j : ℚ) * coeff j f := by
  unfold binom
  rw [coeff_mul]
  have hsub : ∀ p ∈ antidiagonal n,
      coeff p.2 (subst (X * geom) f) =
        ∑ j ∈ range (n + 1), coeff j f * coeff p.2 ((X * geom) ^ j) := by
    intro p hp
    have hcs : coeff p.2 (subst (X * geom) f) =
        ∑ᶠ j : ℕ, coeff j f * coeff p.2 ((X * geom) ^ j) := by
      simpa [PowerSeries.coeff, smul_eq_mul] using
        PowerSeries.coeff_subst hasSubst_X_mul_geom f (Finsupp.single () p.2)
    rw [hcs]
    rw [finsum_eq_sum_of_support_subset _ (s := range (n + 1))]
    intro j hj
    rw [Function.mem_support] at hj
    rw [Finset.mem_coe, mem_range]
    by_contra hlt
    have hge : n + 1 ≤ j := Nat.le_of_not_lt hlt
    have hp2 : p.2 < j := lt_of_le_of_lt (Nat.le_of_add_left_le (Finset.mem_antidiagonal.mp hp).le)
      (Nat.lt_of_succ_le hge)
    have hz : coeff p.2 ((X * geom) ^ j) = 0 := by
      rw [mul_pow]
      exact coeff_X_pow_mul_eq_zero hp2 _
    exact hj (by rw [hz, mul_zero])
  calc
    ∑ p ∈ antidiagonal n, coeff p.1 geom * coeff p.2 (subst (X * geom) f)
        = ∑ p ∈ antidiagonal n, coeff p.1 geom *
            ∑ j ∈ range (n + 1), coeff j f * coeff p.2 ((X * geom) ^ j) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [hsub p hp]
    _ = ∑ p ∈ antidiagonal n, ∑ j ∈ range (n + 1),
          coeff j f * (coeff p.1 geom * coeff p.2 ((X * geom) ^ j)) := by
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ = ∑ j ∈ range (n + 1), ∑ p ∈ antidiagonal n,
          coeff j f * (coeff p.1 geom * coeff p.2 ((X * geom) ^ j)) := Finset.sum_comm
    _ = ∑ j ∈ range (n + 1), coeff j f * coeff n (geom * (X * geom) ^ j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← Finset.mul_sum, ← coeff_mul]
    _ = ∑ j ∈ range (n + 1), (n.choose j : ℚ) * coeff j f := by
          apply Finset.sum_congr rfl
          intro j _
          rw [coeff_geom_mul_pow, mul_comm]

private lemma binom_congr {f g : S} {m : ℕ}
    (h : ∀ k < m, coeff k f = coeff k g) :
    ∀ k < m, coeff k (binom f) = coeff k (binom g) := by
  intro k hk
  rw [coeff_binom, coeff_binom]
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hj)) hk)]

private lemma binom_zero : binom 0 = 0 := by
  apply PowerSeries.ext
  intro n
  simp [coeff_binom]

private lemma binom_strip (b : ℕ) (f : S) :
    binom (strip b f) = strip (b + 1) (binom f) := by
  let φ := substAlgHom (R := ℚ) hasSubst_X_mul_geom
  have h1 : φ ((1 - (b : S) * X - X ^ 2 * f) * strip b f) = 1 := by
    rw [strip_mul_cancel, map_one]
  have hφ : (1 - (b : S) * (X * geom) - (X * geom) ^ 2 * subst (X * geom) f) *
      subst (X * geom) (strip b f) = 1 := by
    simp only [map_mul, map_sub, map_one, map_pow, map_natCast] at h1
    have hcoe : ∀ g : S, φ g = subst (X * geom) g := fun g =>
      congr_fun (PowerSeries.coe_substAlgHom (R := ℚ) hasSubst_X_mul_geom) g
    rw [hcoe, hcoe, hcoe, subst_X hasSubst_X_mul_geom] at h1
    exact h1
  have hleft : (1 - ((b + 1 : ℕ) : S) * X - X ^ 2 * binom f) =
      (1 - X) * (1 - (b : S) * (X * geom) - (X * geom) ^ 2 * subst (X * geom) f) := by
    unfold binom
    push_cast
    calc
      1 - ((b : S) + 1) * X - X ^ 2 * (geom * subst (X * geom) f)
          = (1 - X) - (b : S) * X * ((1 - X) * geom) -
              X ^ 2 * ((1 - X) * geom) * geom * subst (X * geom) f := by
            rw [one_sub_X_mul_geom]
            ring
      _ = (1 - X) * (1 - (b : S) * (X * geom) - (X * geom) ^ 2 * subst (X * geom) f) := by
            ring
  have hprod : (1 - ((b + 1 : ℕ) : S) * X - X ^ 2 * binom f) * binom (strip b f) = 1 := by
    rw [hleft]
    unfold binom
    calc
      (1 - X) * (1 - (b : S) * (X * geom) - (X * geom) ^ 2 * subst (X * geom) f) *
          (geom * subst (X * geom) (strip b f))
          = ((1 - X) * geom) *
              ((1 - (b : S) * (X * geom) - (X * geom) ^ 2 * subst (X * geom) f) *
                subst (X * geom) (strip b f)) := by ring
      _ = 1 * 1 := by rw [one_sub_X_mul_geom, hφ]
      _ = 1 := one_mul 1
  have hstrip := strip_mul_cancel (b + 1) (binom f)
  calc
    binom (strip b f)
        = binom (strip b f) * ((1 - ((b + 1 : ℕ) : S) * X - X ^ 2 * binom f) *
            strip (b + 1) (binom f)) := by rw [hstrip, mul_one]
    _ = ((1 - ((b + 1 : ℕ) : S) * X - X ^ 2 * binom f) * binom (strip b f)) *
          strip (b + 1) (binom f) := by ring
    _ = 1 * strip (b + 1) (binom f) := by rw [hprod]
    _ = strip (b + 1) (binom f) := one_mul _

private lemma strip_eq (b : ℕ) (f : S) :
    strip b f = 1 + (b : S) * (X * strip b f) + X ^ 2 * (f * strip b f) := by
  linear_combination strip_mul_cancel b f

private lemma strip_congr (b : ℕ) {f g : S} {m : ℕ}
    (h : ∀ k < m, coeff k f = coeff k g) :
    ∀ k < m + 2, coeff k (strip b f) = coeff k (strip b g) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hf := congr_arg (coeff k) (strip_eq b f)
    have hg := congr_arg (coeff k) (strip_eq b g)
    rw [hf, hg]
    simp only [map_add]
    congr 1
    · congr 1
      cases k with
      | zero =>
        simp [coeff_zero_eq_constantCoeff, constantCoeff_X]
      | succ k' =>
        have hnat : (b : S) = C (b : ℚ) := by simp
        rw [hnat, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul]
        rw [ih k' (Nat.lt_succ_self k') (lt_trans (Nat.lt_succ_self k') hk)]
    · match k with
      | 0 =>
        rw [coeff_X_pow_mul_eq_zero (by omega : 0 < 2),
          coeff_X_pow_mul_eq_zero (by omega : 0 < 2)]
      | 1 =>
        rw [coeff_X_pow_mul_eq_zero (by omega : 1 < 2),
          coeff_X_pow_mul_eq_zero (by omega : 1 < 2)]
      | k' + 2 =>
        have hX2 : ∀ u : S, coeff (k' + 2) (X ^ 2 * u) = coeff k' u := by
          intro u
          rw [pow_two, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul]
        rw [hX2, hX2, coeff_mul, coeff_mul]
        apply Finset.sum_congr rfl
        intro p hp
        have hp_sum := Finset.mem_antidiagonal.mp hp
        have hp1 : p.1 < m := by omega
        have hp2 : p.2 < k' + 2 := by omega
        rw [h p.1 hp1, ih p.2 hp2 (lt_trans hp2 hk)]

private lemma truncation_congr :
    ∀ d b d₁ d₂, d ≤ d₁ → d ≤ d₂ → ∀ k < 2 * d,
      coeff k (truncation b d₁) = coeff k (truncation b d₂) := by
  intro d
  induction d with
  | zero =>
    intro b d₁ d₂ _ _ k hk
    omega
  | succ d ih =>
    intro b d₁ d₂ hd₁ hd₂ k hk
    obtain ⟨d₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d₁ ≠ 0)
    obtain ⟨d₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d₂ ≠ 0)
    simp only [truncation]
    exact strip_congr b (ih (b + 1) d₁' d₂' (by omega) (by omega)) k (by omega)

private lemma coeff_jacobi_eq_truncation (b n d : ℕ) (h : n < 2 * d) :
    coeff n (jacobi b) = coeff n (truncation b d) := by
  simp only [jacobi, coeff_mk]
  exact truncation_congr (min (n + 1) d) b (n + 1) d (min_le_left _ _) (min_le_right _ _) n
    (by omega)

private lemma strip_jacobi (b : ℕ) : strip b (jacobi (b + 1)) = jacobi b := by
  apply PowerSeries.ext
  intro n
  have h1 : coeff n (jacobi b) = coeff n (truncation b (n + 2)) :=
    coeff_jacobi_eq_truncation b n (n + 2) (by omega)
  rw [h1]
  simp only [truncation]
  exact strip_congr b (fun k hk => coeff_jacobi_eq_truncation (b + 1) k (n + 1) (by omega)) n
    (by omega)

private lemma binom_truncation (b d : ℕ) :
    binom (truncation b d) = truncation (b + 1) d := by
  induction d generalizing b with
  | zero =>
    simp [truncation, binom_zero]
  | succ d ih =>
    simp only [truncation]
    rw [binom_strip, ih (b + 1)]

private lemma binom_jacobi (b : ℕ) : binom (jacobi b) = jacobi (b + 1) := by
  apply PowerSeries.ext
  intro n
  have h1 : coeff n (binom (jacobi b)) = coeff n (binom (truncation b (n + 1))) :=
    binom_congr (m := n + 1)
      (fun k hk => coeff_jacobi_eq_truncation b k (n + 1) (by omega)) n (by omega)
  rw [h1, binom_truncation]
  simp [jacobi]

private lemma firstBinom_jacobi : firstBinom (jacobi 1) = jacobi 1 := by
  simp [firstBinom, binom_jacobi, strip_jacobi]

private lemma firstInvert_eq (f : S) : firstInvert f = strip 2 (binom f) :=
  binom_strip 1 f

private lemma firstInvert_jacobi : firstInvert (jacobi 2) = jacobi 2 := by
  simp [firstInvert, strip_jacobi, binom_jacobi]

private lemma firstBinom_iter_congr (f : S) :
    ∀ r n, n < 2 * r → coeff n (firstBinom^[r] f) = coeff n (jacobi 1) := by
  intro r
  induction r with
  | zero =>
    intro n hn
    omega
  | succ r ih =>
    intro n hn
    rw [Function.iterate_succ_apply', ← firstBinom_jacobi]
    exact strip_congr 1 (binom_congr ih) n (by omega)

private lemma firstInvert_iter_congr (f : S) :
    ∀ r n, n < 2 * r → coeff n (firstInvert^[r] f) = coeff n (jacobi 2) := by
  intro r
  induction r with
  | zero =>
    intro n hn
    omega
  | succ r ih =>
    intro n hn
    rw [Function.iterate_succ_apply', ← firstInvert_jacobi, firstInvert_eq, firstInvert_eq]
    exact strip_congr 2 (binom_congr ih) n (by omega)

end

end OMA.S_oeis_a153197_Proof

open OMA.S_oeis_a153197 OMA.S_oeis_a153197_Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a153197.main := by
  refine ⟨coeff_binom, ⟨binom_jacobi 1, strip_jacobi 1⟩, ?_⟩
  intro f r n hn
  have h1 := firstBinom_iter_congr f r
  have h3 := firstInvert_iter_congr f r
  refine ⟨h1 n hn, ?_, h3 n hn, ?_⟩
  · rw [← binom_jacobi 1]
    exact binom_congr h1 n hn
  · rw [← strip_jacobi 1]
    exact strip_congr 1 h3 n (by omega)
