import OMAStatements.S_arxiv_2201_00410

-- Problem: Thresholds and more bands of A.C. spectrum for the Molchanov--Vainberg Schrödinger operator with a more general long range condition
-- Upstream: formal-conjectures statements/arxiv-2201.00410.lean:0 (declaration OMA.S_arxiv_2201_00410.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial Polynomial.Chebyshev

lemma U_rec (n : ℤ) : U ℝ (n + 2) = 2 * X * U ℝ (n + 1) - U ℝ n := U_add_two ℝ n
lemma T_rec (n : ℤ) : T ℝ (n + 2) = 2 * X * T ℝ (n + 1) - T ℝ n := T_add_two ℝ n

lemma addU (m : ℤ) : ∀ k : ℕ, 2 * T ℝ (k : ℤ) * U ℝ m = U ℝ (m + k) + U ℝ (m - k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [T_zero]; ring
    | 1 =>
      simp only [Nat.cast_one, T_one]
      have h := U_rec (m - 1)
      rw [show m - 1 + 2 = m + 1 by ring, show m - 1 + 1 = m by ring] at h
      rw [h]; ring
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have ht := T_rec (k : ℤ)
      push_cast at h1 h0 ⊢
      rw [ht]
      have e1 := U_rec (m + k)
      have e2 := U_rec (m - (k + 2))
      rw [show m + k + 2 = m + (k + 2) by ring, show m + k + 1 = m + (k + 1) by ring] at e1
      rw [show m - (k + 2) + 2 = m - k by ring, show m - (k + 2) + 1 = m - (k + 1) by ring] at e2
      linear_combination (2 * X) * h1 - h0 - e1 - e2
      
lemma compU (k : ℕ) : ∀ a : ℕ, U ℝ ((a : ℤ) * k - 1) = (U ℝ ((a : ℤ) - 1)).comp (T ℝ k) * U ℝ ((k : ℤ) - 1) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    match a with
    | 0 => simp [U_neg_one]
    | 1 => simp [U_zero]
    | a + 2 =>
      have h1 := ih (a + 1) (by omega)
      have h0 := ih a (by omega)
      have hA := addU (((a : ℤ) + 1) * k - 1) k
      rw [show ((a : ℤ) + 1) * k - 1 + k = ((a : ℤ) + 2) * k - 1 by ring,
        show ((a : ℤ) + 1) * k - 1 - k = (a : ℤ) * k - 1 by ring] at hA
      have hr := U_rec ((a : ℤ) - 1)
      rw [show (a : ℤ) - 1 + 2 = (a : ℤ) + 1 by ring, show (a : ℤ) - 1 + 1 = a by ring] at hr
      push_cast at h1 ⊢
      rw [show (a : ℤ) + 1 - 1 = a by ring] at h1
      rw [show (a : ℤ) + 2 - 1 = a + 1 by ring, hr]
      simp only [sub_comp, mul_comp, X_comp, ofNat_comp]
      have : U ℝ (((a : ℤ) + 2) * k - 1) = 2 * T ℝ k * U ℝ (((a : ℤ) + 1) * k - 1) - U ℝ ((a : ℤ) * k - 1) := by
        rw [hA]; ring
      rw [this, h1, h0]; ring


lemma evU (k a : ℕ) (x : ℝ) : (U ℝ ((a : ℤ) * k - 1)).eval x =
    (U ℝ ((a : ℤ) - 1)).eval ((T ℝ k).eval x) * (U ℝ ((k : ℤ) - 1)).eval x := by
  rw [compU k a, eval_mul, eval_comp]

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_00410.main := by
  intro κ _ x y _ _
  simp only [evU κ]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    obtain ⟨hu, hv, hab⟩ := hc
    have := h 1 2 le_rfl (by norm_num)
    norm_num [U_zero, U_one] at this
    apply hab
    have hm : 2 * ((U ℝ ((κ : ℤ) - 1)).eval x * (U ℝ ((κ : ℤ) - 1)).eval y) *
        ((T ℝ κ).eval y - (T ℝ κ).eval x) = 0 := by linear_combination this
    rcases mul_eq_zero.mp hm with h1 | h1
    · exfalso
      rcases mul_eq_zero.mp h1 with h2 | h2
      · norm_num at h2
      · rcases mul_eq_zero.mp h2 with h3 | h3
        · exact hu h3
        · exact hv h3
    · linarith
  · intro h α β _ _
    rcases h with h | h | h
    · rw [h]; ring
    · rw [h]; ring
    · rw [h]; ring
