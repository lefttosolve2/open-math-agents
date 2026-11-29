import OMAStatements.S_mo_82994
import Mathlib

namespace OMA.Proof_mo_82994

open scoped ContDiff

private lemma eval_aeval_X (P : MvPolynomial (Fin 1) ℝ) (t : ℝ) :
    Polynomial.eval t (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℝ)) P) =
      MvPolynomial.eval (fun _ : Fin 1 => t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ihp =>
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [ihp]

private lemma coeff_comp_C_mul_X (q : Polynomial ℝ) (c : ℝ) (k : ℕ) :
    (q.comp (Polynomial.C c * Polynomial.X)).coeff k = c ^ k * q.coeff k := by
  induction q using Polynomial.induction_on' with
  | add p r ihp ihr =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihr]
    ring
  | monomial n a =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases h : n = k
    · subst h; simp [mul_comm]
    · have h' : k ≠ n := Ne.symm h
      simp [h, h']

private lemma poly_const_of_scale_sq (P : MvPolynomial (Fin 1) ℝ)
    (hP : ∀ x : Fin 1 → ℝ,
      MvPolynomial.eval (fun _ : Fin 1 => (x 0) ^ 2) P =
        MvPolynomial.eval (fun _ : Fin 1 => 2 * (x 0) ^ 2) P) :
    ∀ y z : Fin 1 → ℝ, MvPolynomial.eval y P = MvPolynomial.eval z P := by
  let q : Polynomial ℝ := MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℝ)) P
  have hq_eq : q.comp (Polynomial.C 2 * Polynomial.X) = q := by
    let r : Polynomial ℝ := q.comp (Polynomial.C 2 * Polynomial.X) - q
    have hr_zero : r = 0 := by
      by_contra hne
      have hfin : (r.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
      have hinf : (Set.Ici (0 : ℝ)).Infinite := Set.Ici_infinite 0
      have hsub : Set.Ici (0 : ℝ) ⊆ (r.roots.toFinset : Set ℝ) := by
        intro u hu
        simp only [Set.mem_Ici] at hu
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
        have hsq : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu
        have h1 := hP (fun _ => Real.sqrt u)
        rw [hsq] at h1
        have hev1 : q.eval u = MvPolynomial.eval (fun _ : Fin 1 => u) P := eval_aeval_X P u
        have hev2 : q.eval (2 * u) = MvPolynomial.eval (fun _ : Fin 1 => 2 * u) P :=
          eval_aeval_X P (2 * u)
        simp only [r, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, hev1, hev2, h1, sub_self]
      exact hinf (hfin.subset hsub)
    exact sub_eq_zero.mp hr_zero
  have hcoeff_zero : ∀ k : ℕ, 1 ≤ k → q.coeff k = 0 := by
    intro k hk
    have h1 := congr_arg (fun p : Polynomial ℝ => p.coeff k) hq_eq
    rw [coeff_comp_C_mul_X] at h1
    have h2k : (2 : ℝ) ^ k ≠ 1 := by
      have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
        calc
          (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
      linarith
    have hmul : ((2 : ℝ) ^ k - 1) * q.coeff k = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact absurd (sub_eq_zero.mp h0) h2k
    · exact h0
  have hq_const : ∀ t : ℝ, q.eval t = q.coeff 0 := by
    intro t
    rw [Polynomial.eval_eq_sum_range]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      rw [hcoeff_zero k (Nat.pos_of_ne_zero hk0), zero_mul]
    · intro h0
      simp at h0
  intro y z
  have hy : y = fun _ : Fin 1 => y 0 := funext fun i => by rw [Subsingleton.elim i 0]
  have hz : z = fun _ : Fin 1 => z 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [hy, hz, ← eval_aeval_X P (y 0), ← eval_aeval_X P (z 0), hq_const (y 0), hq_const (z 0)]

private lemma main_disproof :
    ¬ (∀ (m n : ℕ) (F G : Fin n → MvPolynomial (Fin m) ℝ) (h : (Fin n → ℝ) → ℝ),
      ContDiff ℝ ∞ h →
      (∀ x : Fin m → ℝ,
        h (fun i => MvPolynomial.eval x (F i)) = h (fun i => MvPolynomial.eval x (G i))) →
      ∀ K : Set (Fin n → ℝ), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ P : MvPolynomial (Fin n) ℝ,
          (∀ x : Fin m → ℝ,
            MvPolynomial.eval (fun i => MvPolynomial.eval x (F i)) P =
              MvPolynomial.eval (fun i => MvPolynomial.eval x (G i)) P) ∧
          ∀ y ∈ K, |h y - MvPolynomial.eval y P| < ε) := by
  intro hall
  let F : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ => (MvPolynomial.X 0) ^ 2
  let G : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ => MvPolynomial.C 2 * (MvPolynomial.X 0) ^ 2
  let h : (Fin 1 → ℝ) → ℝ := fun y => Real.smoothTransition (-(y 0))
  have hh_smooth : ContDiff ℝ ∞ h :=
    Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 0).neg
  have hh_eq : ∀ x : Fin 1 → ℝ,
      h (fun i => MvPolynomial.eval x (F i)) = h (fun i => MvPolynomial.eval x (G i)) := by
    intro x
    simp only [h, F, G, map_pow, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    rw [Real.smoothTransition.zero_of_nonpos (by nlinarith),
      Real.smoothTransition.zero_of_nonpos (by nlinarith)]
  let y0 : Fin 1 → ℝ := fun _ => 0
  let y1 : Fin 1 → ℝ := fun _ => -1
  let K : Set (Fin 1 → ℝ) := {y0, y1}
  have hK_compact : IsCompact K := (Set.finite_singleton y1 |>.insert y0).isCompact
  obtain ⟨P, hP_eq, hP_approx⟩ := hall 1 1 F G h hh_smooth hh_eq K hK_compact (1 / 3) (by norm_num)
  have hP_scale : ∀ x : Fin 1 → ℝ,
      MvPolynomial.eval (fun _ : Fin 1 => (x 0) ^ 2) P =
        MvPolynomial.eval (fun _ : Fin 1 => 2 * (x 0) ^ 2) P := by
    intro x
    have := hP_eq x
    simpa [F, G] using this
  have hP_const : MvPolynomial.eval y0 P = MvPolynomial.eval y1 P :=
    poly_const_of_scale_sq P hP_scale y0 y1
  have hy0_approx := hP_approx y0 (by simp [K])
  have hy1_approx := hP_approx y1 (by simp [K])
  have hh0 : h y0 = 0 := by
    simp only [h, y0, neg_zero]
    exact Real.smoothTransition.zero_of_nonpos le_rfl
  have hh1 : h y1 = 1 := by
    simp only [h, y1, neg_neg]
    exact Real.smoothTransition.one_of_one_le le_rfl
  rw [hh0] at hy0_approx
  rw [hh1, ← hP_const] at hy1_approx
  rw [abs_lt] at hy0_approx hy1_approx
  linarith

end OMA.Proof_mo_82994

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82994.main) :=
  OMA.Proof_mo_82994.main_disproof
