import OMAStatements.S_mo_119611
import Mathlib.Tactic

/-!
# Proof for MO 119611 (Solutions of σ(σ(n) - n) = n up to 300)

We implement a fast divisor-sum evaluator `sigmaFast m` summing divisor pairs `(d, m / d)`
up to `d ≤ 35`, prove `sigmaFast m = σ 1 m` for all `0 < m ≤ 1225` via `Finset.sum_bij`
partitioning `m.divisors` around `d * d ≤ m`, and certify all `1 ≤ n ≤ 300` via six
50-element `rfl` range checks.
-/

open scoped ArithmeticFunction.sigma

private def pairTerm (m d : ℕ) : ℕ :=
  if d * d ≤ m ∧ d ∣ m then if d * d = m then d else d + m / d else 0

private def sigmaFastAux (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => sigmaFastAux m d + pairTerm m (d + 1)

private def sigmaFast (m : ℕ) : ℕ := sigmaFastAux m 35

private lemma sigmaFastAux_eq_sum (m k : ℕ) :
    sigmaFastAux m k = ∑ d ∈ Finset.Icc 1 k, pairTerm m d := by
  induction k with
  | zero => simp [sigmaFastAux]
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = Finset.Icc 1 k ∪ {k + 1} := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
      omega
    have hdisj : Disjoint (Finset.Icc 1 k) {k + 1} := by
      simp only [Finset.disjoint_singleton_right, Finset.mem_Icc]
      omega
    rw [sigmaFastAux, ih, hsplit, Finset.sum_union hdisj, Finset.sum_singleton]

private lemma sigmaFast_eq (m : ℕ) (hm0 : 0 < m) (hm : m ≤ 1225) :
    sigmaFast m = σ 1 m := by
  let A := m.divisors.filter (fun d => d * d ≤ m)
  let B := m.divisors.filter (fun d => ¬ d * d ≤ m)
  let A_lt := m.divisors.filter (fun d => d * d < m)
  have hterm : ∀ d ∈ Finset.Icc 1 35,
      pairTerm m d = (if d ∈ A then d else 0) + (if d ∈ A_lt then m / d else 0) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hmem : d ∈ m.divisors ↔ d ∣ m := by
      rw [Nat.mem_divisors]
      exact ⟨fun h => h.1, fun h => ⟨h, hm0.ne'⟩⟩
    by_cases hcond : d * d ≤ m ∧ d ∣ m
    · have hA : d ∈ A := Finset.mem_filter.mpr ⟨hmem.mpr hcond.2, hcond.1⟩
      by_cases heq : d * d = m
      · have hAlt : d ∉ A_lt := by
          simp only [A_lt, Finset.mem_filter, not_and]
          intro _
          omega
        simp [pairTerm, hcond, heq, hA, hAlt]
      · have hlt : d * d < m := Nat.lt_of_le_of_ne hcond.1 heq
        have hAlt : d ∈ A_lt := Finset.mem_filter.mpr ⟨hmem.mpr hcond.2, hlt⟩
        simp [pairTerm, hcond, heq, hA, hAlt]
    · have hA : d ∉ A := by
        simp only [A, Finset.mem_filter, hmem, not_and]
        intro hdiv hle
        exact hcond ⟨hle, hdiv⟩
      have hAlt : d ∉ A_lt := by
        simp only [A_lt, Finset.mem_filter, hmem, not_and]
        intro hdiv hlt
        exact hcond ⟨hlt.le, hdiv⟩
      simp [pairTerm, hcond, hA, hAlt]
  have hA_sub : A ⊆ Finset.Icc 1 35 := by
    intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 hm0
    have hd_le : d ≤ 35 := by nlinarith [hd.2]
    exact Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩
  have hAlt_sub : A_lt ⊆ Finset.Icc 1 35 := by
    intro d hd
    rw [Finset.mem_filter] at hd
    exact hA_sub (Finset.mem_filter.mpr ⟨hd.1, hd.2.le⟩)
  have hbij : ∑ d ∈ A_lt, m / d = ∑ e ∈ B, e := by
    refine Finset.sum_bij (fun d _ => m / d) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      rcases hd with ⟨⟨hd_dvd, _⟩, hd_sq⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hm0
      have he_eq : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd
      have he_dvd : m / d ∣ m := ⟨d, by linarith⟩
      have he_pos : 0 < m / d := by nlinarith
      have hlt : d < m / d := by nlinarith
      have he_gt : ¬ (m / d) * (m / d) ≤ m := by nlinarith
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨he_dvd, hm0.ne'⟩, he_gt⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      rw [Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      have h1 : d₁ * (m / d₁) = m := Nat.mul_div_cancel' hd₁.1.1
      have h2 : d₂ * (m / d₂) = m := Nat.mul_div_cancel' hd₂.1.1
      have hpos : 0 < m / d₁ := by nlinarith
      nlinarith
    · intro e he
      rw [Finset.mem_filter, Nat.mem_divisors] at he
      rcases he with ⟨⟨he_dvd, _⟩, he_gt⟩
      have hd_eq : e * (m / e) = m := Nat.mul_div_cancel' he_dvd
      have hd_dvd : m / e ∣ m := ⟨e, by linarith⟩
      have hd_pos : 0 < m / e := by nlinarith
      have hlt : m / e < e := by nlinarith
      have hd_sq : (m / e) * (m / e) < m := by nlinarith
      refine ⟨m / e, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, hm0.ne'⟩, hd_sq⟩, ?_⟩
      exact Nat.div_eq_of_eq_mul_left hd_pos hd_eq.symm
  calc
    sigmaFast m = ∑ d ∈ Finset.Icc 1 35, pairTerm m d := sigmaFastAux_eq_sum m 35
    _ = ∑ d ∈ Finset.Icc 1 35, ((if d ∈ A then d else 0) + (if d ∈ A_lt then m / d else 0)) :=
      Finset.sum_congr rfl hterm
    _ = (∑ d ∈ Finset.Icc 1 35, if d ∈ A then d else 0) +
          (∑ d ∈ Finset.Icc 1 35, if d ∈ A_lt then m / d else 0) :=
      Finset.sum_add_distrib
    _ = (∑ d ∈ Finset.Icc 1 35 ∩ A, d) + (∑ d ∈ Finset.Icc 1 35 ∩ A_lt, m / d) := by
      simp only [Finset.sum_ite_mem]
    _ = (∑ d ∈ A, d) + (∑ d ∈ A_lt, m / d) := by
      rw [Finset.inter_eq_right.mpr hA_sub, Finset.inter_eq_right.mpr hAlt_sub]
    _ = (∑ d ∈ A, d) + (∑ e ∈ B, e) := by rw [hbij]
    _ = ∑ d ∈ m.divisors, d := Finset.sum_filter_add_sum_filter_not m.divisors (fun d => d * d ≤ m) id
    _ = σ 1 m := by
      rw [ArithmeticFunction.sigma_apply]
      simp

private def checkOne (n : ℕ) : Bool :=
  let s1 := sigmaFast n
  let s2 := if s1 ≤ n then 0 else sigmaFast (s1 - n)
  (decide (n ≤ 1225)) && (decide (s1 ≤ 1225)) &&
    (decide (s2 = n) == decide (n = 4 ∨ n = 8 ∨ n = 32 ∨ n = 128))

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | n, k + 1 => checkOne n && checkRange (n + 1) k

private lemma checkOne_sound (n : ℕ) (hn0 : 0 < n) (hok : checkOne n = true) :
    σ 1 (σ 1 n - n) = n ↔ (n = 4 ∨ n = 8 ∨ n = 32 ∨ n = 128) := by
  dsimp only [checkOne] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ⟨⟨hn_le, hs1_le⟩, heq⟩
  have hs1 : sigmaFast n = σ 1 n := sigmaFast_eq n hn0 hn_le
  have hs2 : (if sigmaFast n ≤ n then 0 else sigmaFast (sigmaFast n - n)) = σ 1 (σ 1 n - n) := by
    by_cases hle : sigmaFast n ≤ n
    · rw [if_pos hle]
      have hsub : σ 1 n - n = 0 := Nat.sub_eq_zero_of_le (hs1 ▸ hle)
      rw [hsub]
      simp
    · rw [if_neg hle, hs1]
      have hpos : 0 < σ 1 n - n := by omega
      have hle2 : σ 1 n - n ≤ 1225 := by omega
      exact sigmaFast_eq (σ 1 n - n) hpos hle2
  rw [hs2] at heq
  exact ⟨fun h => of_decide_eq_true (heq.symm.trans (decide_eq_true h)),
    fun h => of_decide_eq_true (heq.trans (decide_eq_true h))⟩

private lemma checkRange_sound (a k : ℕ) (hok : checkRange a k = true) :
    ∀ n, a ≤ n → n < a + k → checkOne n = true := by
  induction k generalizing a with
  | zero =>
    intro n h1 h2
    omega
  | succ k ih =>
    simp only [checkRange, Bool.and_eq_true] at hok
    intro n h1 h2
    by_cases hna : n = a
    · subst hna
      exact hok.1
    · exact ih (a + 1) hok.2 n (by omega) (by omega)

/-- Proves `OMA.S_mo_119611.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_119611.main := by
  have h1 : checkRange 1 50 = true := rfl
  have h2 : checkRange 51 50 = true := rfl
  have h3 : checkRange 101 50 = true := rfl
  have h4 : checkRange 151 50 = true := rfl
  have h5 : checkRange 201 50 = true := rfl
  have h6 : checkRange 251 50 = true := rfl
  intro n hn0 hn300
  refine checkOne_sound n hn0 ?_
  by_cases c1 : n < 51
  · exact checkRange_sound 1 50 h1 n hn0 c1
  · by_cases c2 : n < 101
    · exact checkRange_sound 51 50 h2 n (by omega) c2
    · by_cases c3 : n < 151
      · exact checkRange_sound 101 50 h3 n (by omega) c3
      · by_cases c4 : n < 201
        · exact checkRange_sound 151 50 h4 n (by omega) c4
        · by_cases c5 : n < 251
          · exact checkRange_sound 201 50 h5 n (by omega) c5
          · exact checkRange_sound 251 50 h6 n (by omega) (by omega)
