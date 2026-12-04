import OMAStatements.S_mo_258499

namespace OMA.X_mo_258499
open OMA.S_mo_258499 Finset

theorem bm_eval (k j : ℕ) (p : ℝ) :
    binomialMass k j p = (bernsteinPolynomial ℝ k j).eval p := by
  simp [binomialMass, bernsteinPolynomial]

theorem sum0 (k : ℕ) (p : ℝ) : ∑ j ∈ range (k + 1), binomialMass k j p = 1 := by
  simp_rw [bm_eval]
  rw [← Polynomial.eval_finset_sum, bernsteinPolynomial.sum]; simp

theorem sum1 (k : ℕ) (p : ℝ) : ∑ j ∈ range (k + 1), (j : ℝ) * binomialMass k j p = k * p := by
  have := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum_smul (R := ℝ) k)
  rw [Polynomial.eval_finset_sum] at this
  simpa [bm_eval, nsmul_eq_mul] using this

theorem te_congr (n k : ℕ) (p q : ℝ) (f g : ℕ → ℕ → ℝ)
    (h : ∀ j ≤ k, ∀ l ≤ n - k, f j l = g j l) :
    trainingExpectation n k p q f = trainingExpectation n k p q g := by
  unfold trainingExpectation
  refine Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun l hl => ?_))
  rw [h j (by simpa [Nat.lt_succ_iff] using hj) l (by simpa [Nat.lt_succ_iff] using hl)]

theorem te_lin (n k : ℕ) (p q α β γ : ℝ) :
    trainingExpectation n k p q (fun j l => α + β * j + γ * l) =
      α + β * (k * p) + γ * ((n - k : ℕ) * q) := by
  unfold trainingExpectation
  have inner : ∀ j, ∑ l ∈ range (n - k + 1),
      binomialMass k j p * binomialMass (n - k) l q * (α + β * j + γ * l) =
      binomialMass k j p * (α + γ * ((n - k : ℕ) * q)) + β * ((j : ℝ) * binomialMass k j p) := by
    intro j
    rw [Finset.sum_congr rfl (fun l _ => show binomialMass k j p * binomialMass (n - k) l q *
        (α + β * j + γ * l) = (binomialMass k j p * (α + β * j)) * binomialMass (n - k) l q +
        (binomialMass k j p * γ) * ((l : ℝ) * binomialMass (n - k) l q) by ring),
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum0, sum1]
    ring
  rw [Finset.sum_congr rfl (fun j _ => inner j), Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, sum0, sum1]
  ring

theorem loss_lin (p x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : coinLoss p x = p + x * (1 - 2 * p) := by
  unfold coinLoss
  rw [abs_of_nonpos (by linarith), abs_of_nonneg h0]; ring

theorem pooled_eq (n k : ℕ) (hk : 0 < k) (hkn : k < n) (p q z : ℝ) :
    pooledRisk n k p q z = (z * p + (1 - z) * q) + (1 - 2 * (z * p + (1 - z) * q)) / n * (k * p)
      + (1 - 2 * (z * p + (1 - z) * q)) / n * ((n - k : ℕ) * q) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold pooledRisk
  rw [te_congr n k p q _ (fun j l => (z * p + (1 - z) * q) +
      (1 - 2 * (z * p + (1 - z) * q)) / n * j + (1 - 2 * (z * p + (1 - z) * q)) / n * l), te_lin]
  intro j hj l hl
  have hjl : ((j + l : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : j + l ≤ n)
  rw [loss_lin _ _ (by positivity) (by rw [div_le_one hn]; exact hjl)]
  push_cast; field_simp; ring

theorem selector_eq (n k : ℕ) (hk : 0 < k) (hkn : k < n) (p q z : ℝ) :
    selectorRisk n k p q z = (z * p + (1 - z) * q) + z * (1 - 2 * p) * p
      + (1 - z) * (1 - 2 * q) * q := by
  have hK : (0 : ℝ) < k := by exact_mod_cast hk
  have hNK : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  unfold selectorRisk
  rw [te_congr n k p q _ (fun j l => (z * p + (1 - z) * q) + z * (1 - 2 * p) / k * j +
      (1 - z) * (1 - 2 * q) / ((n - k : ℕ) : ℝ) * l), te_lin]
  · field_simp
  intro j hj l hl
  have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
  have hl' : (l : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast hl
  rw [loss_lin _ _ (by positivity) (by rw [div_le_one hK]; exact hj'),
    loss_lin _ _ (by positivity) (by rw [div_le_one hNK]; exact hl')]
  field_simp; ring

theorem diff_eq (n k : ℕ) (hk : 0 < k) (hkn : k < n) (p q z : ℝ) :
    pooledRisk n k p q z - selectorRisk n k p q z =
      2 * z * (1 - z) * (p - q)^2 +
        ((k : ℝ) / n - z) * (p - q) * (1 - 2 * (z * p + (1 - z) * q)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [pooled_eq n k hk hkn, selector_eq n k hk hkn]
  rw [Nat.cast_sub hkn.le]
  field_simp; ring

end OMA.X_mo_258499

open OMA.S_mo_258499 OMA.X_mo_258499

theorem OMA.solution : type_of% @OMA.S_mo_258499.main := by
  refine ⟨fun n k hk hkn p q z _ _ _ => diff_eq n k hk hkn p q z, fun n k hk hkn => ?_⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hK : (0 : ℝ) < k := by exact_mod_cast hk
  have hKN : (k : ℝ) < n := by exact_mod_cast hkn
  have hd : ∀ p q : ℝ, pooledRisk n k p q (1/2) - selectorRisk n k p q (1/2) =
      (p - q)^2 / 2 + ((k : ℝ) / n - 1/2) * (p - q) * (1 - p - q) := by
    intro p q; rw [diff_eq n k hk hkn]; ring
  set c : ℝ := (k : ℝ) / n - 1/2 with hc
  have hc1 : c < 1/2 := by
    have : (k : ℝ) / n < 1 := by rw [div_lt_one hn]; exact hKN
    linarith
  have hc2 : -(1/2) < c := by
    have : 0 < (k : ℝ) / n := by positivity
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨1, ⟨by norm_num, by norm_num⟩, 0, ⟨by norm_num, by norm_num⟩, ?_⟩⟩
  · rintro ⟨p, _, q, _, hlt⟩ h2
    have hc0 : c = 0 := by
      rw [hc]
      have : (k : ℝ) * 2 = n := by exact_mod_cast (by omega : k * 2 = n)
      rw [← this]; field_simp; ring
    have := hd p q
    rw [hc0] at this
    nlinarith [sq_nonneg (p - q)]
  · intro h2
    have hc0 : c ≠ 0 := by
      intro h0
      apply h2
      have : (k : ℝ) / n = 1/2 := by linarith
      rw [div_eq_iff hn.ne'] at this
      have : (2 * k : ℝ) = n := by linarith
      exact_mod_cast this
    rcases lt_or_gt_of_ne hc0 with hneg | hpos
    · refine ⟨-c, ⟨by linarith, by linarith⟩, 0, ⟨le_refl _, by norm_num⟩, ?_⟩
      have := hd (-c) 0
      have hv : (-c - 0)^2 / 2 + c * (-c - 0) * (1 - -c - 0) = c^2 * (-c - 1/2) := by ring
      rw [hv] at this
      have : c^2 * (-c - 1/2) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (by linarith)
      linarith
    · refine ⟨0, ⟨le_refl _, by norm_num⟩, c, ⟨by linarith, by linarith⟩, ?_⟩
      have := hd 0 c
      have hv : (0 - c)^2 / 2 + c * (0 - c) * (1 - 0 - c) = c^2 * (c - 1/2) := by ring
      rw [hv] at this
      have : c^2 * (c - 1/2) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (by linarith)
      linarith
  · have := hd 1 0
    have hv : ((1:ℝ) - 0)^2 / 2 + c * (1 - 0) * (1 - 1 - 0) = 1/2 := by ring
    rw [hv] at this
    linarith
