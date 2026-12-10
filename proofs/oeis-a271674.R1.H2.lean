import OMAReductions.R_oeis_a271674_R1

/-! D-finite ⇒ P-recursive: if `∑_{i ≤ 27} q_i(z) D^i (∑ c n z^n) = 0` with `q_27 ≠ 0`, then
`c` satisfies a recurrence with polynomial coefficients and nonzero top coefficient.
Coefficient of `z^(n+d)` (`d` = max degree of the `q_i`) gives, for the shift `t = d - j + i`,
the polynomial `∑ q_{i,j} (X + d - j + 1)⋯(X + d - j + i)`; the shift from the leading
coefficient of `q_27` has nonzero `X^27`-coefficient; cut at the top nonzero shift. -/

open PowerSeries Finset

namespace OMA.A271674H2

/-- the rising-factorial polynomial `∏_{l<i} (X + a + l)` -/
noncomputable def rp (i : ℕ) (a : ℚ) : Polynomial ℚ :=
  ∏ l ∈ range i, (Polynomial.X + Polynomial.C (a + l))

lemma rp_eval (i n m : ℕ) : (rp i (m : ℚ)).eval (n : ℚ) = ((n + m).ascFactorial i : ℚ) := by
  rw [rp, Polynomial.eval_prod, Nat.ascFactorial_eq_prod_range]
  push_cast
  refine prod_congr rfl fun l _ => ?_
  simp; ring

lemma rp_monic (i : ℕ) (a : ℚ) : (rp i a).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _

lemma rp_natDegree (i : ℕ) (a : ℚ) : (rp i a).natDegree = i := by
  rw [rp, Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _]
  simp only [Polynomial.natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one]

lemma coeff_identity (K : ℕ) (c : ℕ → ℚ) (q : Fin (K+1) → Polynomial ℚ) (d : ℕ)
    (hd : ∀ i, (q i).natDegree ≤ d)
    (h : ∑ i : Fin (K+1), (q i : PowerSeries ℚ) * (derivative ℚ)^[(i : ℕ)] (PowerSeries.mk c) = 0)
    (n : ℕ) :
    ∑ i : Fin (K+1), ∑ j ∈ range (d+1),
      (q i).coeff j * ((n + (d - j) + 1).ascFactorial i : ℚ) * c (n + (d - j) + i) = 0 := by
  have h2 := congrArg (PowerSeries.coeff (n + d)) h
  rw [map_sum, map_zero] at h2
  rw [← h2]
  refine sum_congr rfl fun i _ => ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j m => coeff j (q i : PowerSeries ℚ) * coeff m ((derivative ℚ)^[(i : ℕ)] (mk c)))]
  have hsplit : range (n + d + 1) = range (d + 1) ∪ (Ico (d+1) (n + d + 1)) := by
    ext x; simp; omega
  rw [hsplit, sum_union (by intro s h1 h2 x hx; have := h1 hx; have := h2 hx; simp_all; omega)]
  have hz : ∑ x ∈ Ico (d + 1) (n + d + 1),
      coeff x (q i : PowerSeries ℚ) * coeff (n + d - x) ((derivative ℚ)^[(i : ℕ)] (mk c)) = 0 := by
    refine sum_eq_zero fun x hx => ?_
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt, zero_mul]
    simp at hx; have := hd i; omega
  rw [hz, add_zero]
  refine sum_congr rfl fun j hj => ?_
  simp at hj
  rw [Polynomial.coeff_coe, coeff_iterate_derivative, coeff_mk]
  have e1 : n + d - j = n + (d - j) := by omega
  rw [e1]; ring

noncomputable def PP (K d : ℕ) (q : Fin (K+1) → Polynomial ℚ) (t : ℕ) : Polynomial ℚ :=
  ∑ i : Fin (K+1), ∑ j ∈ range (d+1),
    if d - j + (i : ℕ) = t then Polynomial.C ((q i).coeff j) * rp i ((d - j + 1 : ℕ) : ℚ) else 0

lemma PP_rec (K : ℕ) (c : ℕ → ℚ) (q : Fin (K+1) → Polynomial ℚ) (d : ℕ)
    (hd : ∀ i, (q i).natDegree ≤ d)
    (h : ∑ i : Fin (K+1), (q i : PowerSeries ℚ) * (derivative ℚ)^[(i : ℕ)] (PowerSeries.mk c) = 0)
    (n : ℕ) :
    ∑ t ∈ range (d + K + 1), (PP K d q t).eval (n : ℚ) * c (n + t) = 0 := by
  rw [← coeff_identity K c q d hd h n]
  have step : ∀ t, (PP K d q t).eval (n : ℚ) * c (n + t) =
      ∑ i : Fin (K+1), ∑ j ∈ range (d+1), if d - j + (i : ℕ) = t then
        (q i).coeff j * ((n + (d - j) + 1).ascFactorial i : ℚ) * c (n + (d - j) + i) else 0 := by
    intro t
    simp only [PP, Polynomial.eval_finsetSum, sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · rw [Polynomial.eval_mul, Polynomial.eval_C, rp_eval]
      have e1 : n + (d - j + 1) = n + (d - j) + 1 := by omega
      have e2 : n + t = n + (d - j) + i := by omega
      rw [e1, e2]
    · simp
  simp only [step]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_ite_eq]
  simp at hj
  have : d - j + (i : ℕ) ∈ range (d + K + 1) := by
    simp; have := i.isLt; omega
  rw [if_pos this]

lemma PP_ne (K : ℕ) (q : Fin (K+1) → Polynomial ℚ) (d j0 : ℕ) (hj0 : j0 ≤ d)
    (hq : (q (Fin.last K)).coeff j0 ≠ 0) : PP K d q (d - j0 + K) ≠ 0 := by
  intro hP
  have h2 := congrArg (fun p => Polynomial.coeff p K) hP
  simp only [PP, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at h2
  rw [Fintype.sum_eq_single (Fin.last K)] at h2
  · rw [sum_eq_single j0] at h2
    · rw [if_pos (by simp), Polynomial.coeff_C_mul] at h2
      have hm := rp_monic K (((d - j0 + 1 : ℕ) : ℚ))
      have : (rp K (((d - j0 + 1 : ℕ) : ℚ))).coeff K = 1 := by
        have := hm.coeff_natDegree; rwa [rp_natDegree] at this
      simp only [Fin.val_last] at h2
      rw [this, mul_one] at h2
      exact hq h2
    · intro j hj hne
      simp at hj
      rw [if_neg (by simp; omega)]; simp
    · intro h; simp at h; omega
  · intro i hi
    refine sum_eq_zero fun j _ => ?_
    split_ifs
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (p := rp i _), mul_zero]
      rw [rp_natDegree]
      have h1 := i.isLt
      have h3 : (i : ℕ) ≠ K := fun h => hi (Fin.ext (by simp [h]))
      omega
    · rfl

lemma trunc (R : ℕ) (P : ℕ → Polynomial ℚ) (c : ℕ → ℚ) (t0 : ℕ) (ht0 : t0 ≤ R) (hP : P t0 ≠ 0)
    (h : ∀ n : ℕ, ∑ t ∈ range (R+1), (P t).eval (n : ℚ) * c (n + t) = 0) :
    ∃ r : ℕ, ∃ p : Fin (r + 1) → Polynomial ℚ, p (Fin.last r) ≠ 0 ∧
      ∀ n : ℕ, ∑ i : Fin (r + 1), (p i).eval (n : ℚ) * c (n + i) = 0 := by
  classical
  set r := Nat.findGreatest (fun t => P t ≠ 0) R with hrdef
  have hr : P r ≠ 0 := Nat.findGreatest_spec (P := fun t => P t ≠ 0) ht0 hP
  have hrR : r ≤ R := Nat.findGreatest_le R
  refine ⟨r, fun i => P i, by simpa using hr, fun n => ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun i => (P i).eval (n : ℚ) * c (n + i)) (r+1)]
  rw [← h n, ← Finset.sum_range_add_sum_Ico _ (by omega : r + 1 ≤ R + 1)]
  have hz : ∑ k ∈ Ico (r + 1) (R + 1), (P k).eval (n : ℚ) * c (n + k) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    simp at hk
    have : ¬ (P k ≠ 0) :=
      Nat.findGreatest_is_greatest (P := fun t => P t ≠ 0) (n := R) (by omega) (by omega)
    simp [not_not.mp this]
  rw [hz, add_zero]

end OMA.A271674H2

open OMA.A271674H2 in
theorem OMA.solution : OMA.R_oeis_a271674_R1.H2 := by
  intro c q hq h
  set d := univ.sup (fun i => (q i).natDegree)
  have hd : ∀ i, (q i).natDegree ≤ d := fun i => le_sup (f := fun i => (q i).natDegree) (mem_univ i)
  have hj0 : (q (Fin.last 27)).coeff (q 27).natDegree ≠ 0 := by
    show (q 27).leadingCoeff ≠ 0
    exact Polynomial.leadingCoeff_ne_zero.mpr hq
  exact trunc (d + 27) (PP 27 d q) c (d - (q 27).natDegree + 27) (by omega)
    (PP_ne 27 q d _ (hd 27) hj0) (PP_rec 27 c q d hd h)
