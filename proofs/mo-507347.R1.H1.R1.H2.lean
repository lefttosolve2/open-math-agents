import OMAReductions.R_mo_507347_R1_H1_R1
import Mathlib

/-!
# Gaussian moment bound for normalized Hermite polynomials (step H2 of mo-507347.R1.H1.R1)

For degrees d_1, ..., d_p, write W(d) for the Gaussian expectation of the product of the
Hermite polynomials He_(d_i). Gaussian integration by parts, E[X f] = E[f'], together with
He_(a+1) = X He_a - He_a' and He_a' = a He_(a-1), gives the recursion

  W(d) = sum over j other than i of d_j * W(d - e_i - e_j),

for any index i with d_i >= 1. Choosing i with d_i maximal, Cauchy-Schwarz and induction on the
total degree give

  W(d)^2 <= (p - 1)^(sum of d) * prod of (d_j)!.

With all d_j = 2k and p = n + 2 this is the claimed bound after dividing by sqrt((2k)!)^(n+2).
This is the hypercontractive bound for Hermite polynomials, proved here by a direct induction.
-/

open MeasureTheory ProbabilityTheory Polynomial

namespace MO507347H2

/-- Hermite polynomial with real coefficients. -/
noncomputable def Q (m : ℕ) : ℝ[X] := (hermite m).map (Int.castRingHom ℝ)

lemma derivative_hermite_succ : ∀ n : ℕ,
    derivative (hermite (n + 1)) = ((n + 1 : ℕ) : ℤ[X]) * hermite n
  | 0 => by simp [hermite_zero]
  | n + 1 => by
    rw [hermite_succ (n + 1)]
    simp only [derivative_sub, derivative_mul, derivative_X, one_mul, derivative_hermite_succ n,
      derivative_natCast, zero_mul, zero_add]
    rw [hermite_succ n]
    push_cast
    ring

lemma Q_zero : Q 0 = 1 := by simp [Q, hermite_zero]

lemma Q_succ (a : ℕ) : Q (a + 1) = X * Q a - derivative (Q a) := by
  simp [Q, hermite_succ, Polynomial.map_sub, Polynomial.map_mul, derivative_map]

lemma derivative_Q (e : ℕ) : derivative (Q e) = (e : ℝ[X]) * Q (e - 1) := by
  rcases e with _ | e
  · simp [Q_zero]
  · rw [Q, derivative_map, derivative_hermite_succ, Polynomial.map_mul, Polynomial.map_natCast,
      Nat.add_sub_cancel]
    rfl

lemma aeval_hermite (m : ℕ) (x : ℝ) : aeval x (hermite m) = (Q m).eval x := by
  rw [Q, eval_map, aeval_def, algebraMap_int_eq]

lemma integrable_eval (f : ℝ[X]) : Integrable (fun x => f.eval x) (gaussianReal 0 1) := by
  have hpow : ∀ i : ℕ, Integrable (fun x : ℝ => x ^ i) (gaussianReal 0 1) := by
    intro i
    have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (i : ENNReal)
      (ENNReal.natCast_ne_top i)).integrable_norm_pow'
    refine h.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    simp [norm_pow]
  have hf : (fun x => f.eval x) =
      fun x => ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * x ^ i := by
    funext x
    exact eval_eq_sum_range x
  rw [hf]
  exact integrable_finsetSum _ fun i _ => (hpow i).const_mul _

/-- The Gaussian expectation of a polynomial, as a linear map. -/
noncomputable def L : ℝ[X] →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f.eval x ∂(gaussianReal 0 1)
  map_add' f g := by
    simp only [eval_add]
    exact integral_add (integrable_eval f) (integrable_eval g)
  map_smul' c f := by
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply]
    exact integral_const_mul c _

lemma L_apply (f : ℝ[X]) : L f = ∫ x, f.eval x ∂(gaussianReal 0 1) := rfl

lemma L_one : L 1 = 1 := by simp [L_apply]

lemma L_natCast_mul (n : ℕ) (f : ℝ[X]) : L ((n : ℝ[X]) * f) = (n : ℝ) * L f := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

/-- Gaussian integration by parts for polynomials. -/
lemma L_X_mul (f : ℝ[X]) : L (X * f) = L (derivative f) := by
  set φ : ℝ → ℝ := fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) with hφ
  have hpdf : gaussianPDFReal 0 1 = φ := by
    funext x
    simp [gaussianPDFReal, hφ]
  have key : ∀ g : ℝ[X], L g = ∫ x, φ x * g.eval x := by
    intro g
    rw [L_apply, integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0), hpdf]
    rfl
  have hint : ∀ g : ℝ[X], Integrable (fun x => g.eval x * φ x) := by
    intro g
    have h := integrable_eval g
    rw [gaussianReal_of_var_ne_zero _ (one_ne_zero), integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [toReal_gaussianPDF, hpdf, smul_eq_mul]
    ring
  have hder : ∀ x : ℝ, HasDerivAt φ (-x * φ x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x :=
      (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv (by norm_num; ring)
    have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
    rw [hφ]
    exact h2.congr_deriv (by beta_reduce; ring)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x => f.eval x) (v := φ) (u' := fun x => (derivative f).eval x)
    (v' := fun x => -x * φ x)
    (fun x _ => Polynomial.hasDerivAt f x) (fun x _ => hder x)
    ((hint (-(X * f))).congr (ae_of_all _ fun x => by simp [eval_mul]; ring))
    ((hint (derivative f)).congr (ae_of_all _ fun x => by simp))
    ((hint f).congr (ae_of_all _ fun x => by simp))
  rw [key, key]
  calc ∫ x, φ x * (X * f).eval x = -∫ x, f.eval x * (-x * φ x) := by
        rw [← integral_neg]
        congr 1
        funext x
        simp [eval_mul]
        ring
    _ = ∫ x, (derivative f).eval x * φ x := by rw [hibp, neg_neg]
    _ = ∫ x, φ x * (derivative f).eval x := by
        congr 1
        funext x
        ring

lemma L_shift (a : ℕ) (G : ℝ[X]) : L (Q (a + 1) * G) = L (Q a * derivative G) := by
  have h1 : Q (a + 1) * G = X * (Q a * G) - derivative (Q a) * G := by
    rw [Q_succ]; ring
  rw [h1, map_sub, L_X_mul, derivative_mul, map_add]
  ring

/-- Cauchy-Schwarz for a sum over a multiset. -/
lemma sq_sum_le (E : Multiset ℕ) (g : ℕ → ℝ) :
    ((E.map g).sum) ^ 2 ≤ (Multiset.card E : ℝ) * (E.map fun e => g e ^ 2).sum := by
  induction E using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    push_cast
    set S := (s.map g).sum
    set T := (s.map fun e => g e ^ 2).sum
    set n : ℝ := (Multiset.card s : ℝ)
    have hn : 0 ≤ n := Nat.cast_nonneg _
    have hT : 0 ≤ T := Multiset.sum_nonneg fun y hy => by
      obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hy
      positivity
    rcases hn.eq_or_lt with h0 | hpos
    · rw [← h0] at ih ⊢
      have hS : S = 0 := by nlinarith [sq_nonneg S]
      rw [hS]
      nlinarith [sq_nonneg (g x)]
    · have h3 : 0 ≤ n * (n * g x ^ 2 + T - 2 * g x * S) := by
        nlinarith [sq_nonneg (n * g x - S)]
      have h4 : 0 ≤ n * g x ^ 2 + T - 2 * g x * S := by
        by_contra hc
        push Not at hc
        nlinarith
      nlinarith

/-- The main inequality: squared Gaussian moment of a product of Hermite polynomials. -/
theorem core (c : ℝ) (hc : 0 ≤ c) : ∀ N : ℕ, ∀ D : Multiset ℕ, D.sum = N →
    (Multiset.card D : ℝ) ≤ c + 1 →
    (L (D.map Q).prod) ^ 2 ≤ c ^ N * ((D.map Nat.factorial).prod : ℝ) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro D hDN hcard
  classical
  by_cases hz : ∀ z ∈ D, z = 0
  · have hD1 : D.map Q = D.map fun _ => (1 : ℝ[X]) :=
      Multiset.map_congr rfl fun z hz' => by rw [hz z hz', Q_zero]
    have hD2 : D.map Nat.factorial = D.map fun _ => 1 :=
      Multiset.map_congr rfl fun z hz' => by rw [hz z hz', Nat.factorial_zero]
    rw [hD1, hD2]
    simp only [Multiset.map_const', Multiset.prod_replicate, one_pow, L_one]
    have : N = 0 := by
      rw [← hDN]
      exact Multiset.sum_eq_zero hz
    subst this
    simp
  push Not at hz
  obtain ⟨z0, hz0, hz0ne⟩ := hz
  have hne : D.toFinset.Nonempty := ⟨z0, Multiset.mem_toFinset.mpr hz0⟩
  obtain ⟨M, hM, hMmax⟩ := Finset.exists_max_image D.toFinset id hne
  rw [Multiset.mem_toFinset] at hM
  have hMmax' : ∀ z ∈ D, z ≤ M := fun z hz => hMmax z (Multiset.mem_toFinset.mpr hz)
  obtain ⟨a, rfl⟩ : ∃ a, M = a + 1 := ⟨M - 1, by have := hMmax' z0 hz0; omega⟩
  set E := D.erase (a + 1) with hE
  have hDE : D = (a + 1) ::ₘ E := (Multiset.cons_erase hM).symm
  set S := E.sum with hS
  have hNS : N = a + 1 + S := by rw [← hDN, hDE, Multiset.sum_cons]
  have hcardE : (Multiset.card E : ℝ) ≤ c := by
    rw [hDE, Multiset.card_cons] at hcard
    push_cast at hcard
    linarith
  -- expansion by the recursion
  set t : ℕ → ℝ := fun e => L ((((a ::ₘ (e - 1) ::ₘ E.erase e)).map Q).prod) with ht
  have hexp : L ((D.map Q).prod) = (E.map fun e : ℕ => (e : ℝ) * t e).sum := by
    rw [hDE, Multiset.map_cons, Multiset.prod_cons, L_shift, derivative_prod,
      ← Multiset.sum_map_mul_left, map_multiset_sum, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro e _
    simp only [Function.comp_apply, ht, derivative_Q, Multiset.map_cons, Multiset.prod_cons]
    rw [← L_natCast_mul]
    exact congrArg L (by ring)
  -- bound for each term
  set K : ℝ := c ^ (a + (S - 1)) * ((a.factorial : ℝ) * ((E.map Nat.factorial).prod : ℝ))
    with hK
  have hK0 : 0 ≤ K := by rw [hK]; exact mul_nonneg (pow_nonneg hc _) (by positivity)
  have hterm : ∀ e ∈ E, ((e : ℝ) * t e) ^ 2 ≤ (e : ℝ) * K := by
    intro e he
    rcases Nat.eq_zero_or_pos e with he0 | he0
    · subst he0; simp
    have heS : e ≤ S := Multiset.le_sum_of_mem he
    have hsum' : (a ::ₘ (e - 1) ::ₘ E.erase e).sum = a + (S - 1) := by
      rw [Multiset.sum_cons, Multiset.sum_cons]
      have := Multiset.sum_erase he
      omega
    have hcard' : (Multiset.card (a ::ₘ (e - 1) ::ₘ E.erase e) : ℝ) ≤ c + 1 := by
      have : 1 ≤ Multiset.card E := Multiset.card_pos_iff_exists_mem.mpr ⟨e, he⟩
      have hce : Multiset.card (a ::ₘ (e - 1) ::ₘ E.erase e) = Multiset.card D := by
        rw [hDE, Multiset.card_cons, Multiset.card_cons, Multiset.card_cons,
          Multiset.card_erase_of_mem he, Nat.pred_eq_sub_one]
        omega
      rw [hce]
      exact hcard
    have hih := ih (a + (S - 1)) (by omega) _ hsum' hcard'
    have hfac : ((E.map Nat.factorial).prod : ℝ) =
        (e : ℝ) * (((e - 1).factorial : ℝ) * (((E.erase e).map Nat.factorial).prod : ℝ)) := by
      rw [← Multiset.prod_map_erase he]
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      ring
    calc ((e : ℝ) * t e) ^ 2 = (e : ℝ) ^ 2 * (t e) ^ 2 := by ring
      _ ≤ (e : ℝ) ^ 2 * (c ^ (a + (S - 1)) *
          (((a ::ₘ (e - 1) ::ₘ E.erase e).map Nat.factorial).prod : ℝ)) :=
          mul_le_mul_of_nonneg_left hih (by positivity)
      _ = (e : ℝ) * K := by
          rw [hK, hfac]
          simp only [Multiset.map_cons, Multiset.prod_cons, Nat.cast_mul]
          ring
  have hsumE : ((E.map fun e : ℕ => (e : ℝ)).sum) ≤ c * ((a + 1 : ℕ) : ℝ) := by
    calc (E.map fun e : ℕ => (e : ℝ)).sum ≤ (E.map fun _ : ℕ => ((a + 1 : ℕ) : ℝ)).sum :=
          Multiset.sum_map_le_sum_map _ _ fun e he => by
            have := hMmax' e (by rw [hDE]; exact Multiset.mem_cons_of_mem he)
            exact_mod_cast this
      _ = (Multiset.card E : ℝ) * ((a + 1 : ℕ) : ℝ) := by
          rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
      _ ≤ c * ((a + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hcardE (by positivity)
  rw [hexp]
  have h1 := sq_sum_le E fun e : ℕ => (e : ℝ) * t e
  have h2 : (E.map fun e : ℕ => ((e : ℝ) * t e) ^ 2).sum ≤ (E.map fun e : ℕ => (e : ℝ) * K).sum :=
    Multiset.sum_map_le_sum_map _ _ hterm
  have h3 : (E.map fun e : ℕ => (e : ℝ) * K).sum = (E.map fun e : ℕ => (e : ℝ)).sum * K := by
    rw [Multiset.sum_map_mul_right]
  have hsum0 : 0 ≤ (E.map fun e : ℕ => (e : ℝ)).sum :=
    Multiset.sum_nonneg fun y hy => by
      obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hy
      positivity
  -- final assembly
  rcases Nat.eq_zero_or_pos S with hS0 | hSpos
  · -- all other degrees vanish, so the sum is zero
    have hE0 : (E.map fun e : ℕ => (e : ℝ)).sum = 0 := by
      apply Multiset.sum_eq_zero
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
      have := Multiset.le_sum_of_mem hz
      have hz0 : z = 0 := by omega
      simp [hz0]
    have : ((E.map fun e : ℕ => (e : ℝ) * t e).sum) ^ 2 ≤ 0 := by
      calc _ ≤ (Multiset.card E : ℝ) * (E.map fun e : ℕ => ((e : ℝ) * t e) ^ 2).sum := h1
        _ ≤ (Multiset.card E : ℝ) * ((E.map fun e : ℕ => (e : ℝ)).sum * K) := by
            rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ = 0 := by rw [hE0]; ring
    have hR : 0 ≤ c ^ N * ((D.map Nat.factorial).prod : ℝ) :=
      mul_nonneg (pow_nonneg hc _) (by positivity)
    linarith
  · have hpow : c ^ N = c ^ 2 * c ^ (a + (S - 1)) := by
      rw [← pow_add, hNS]; congr 1; omega
    have hfacD : ((D.map Nat.factorial).prod : ℝ) =
        ((a + 1 : ℕ) : ℝ) * ((a.factorial : ℝ) * ((E.map Nat.factorial).prod : ℝ)) := by
      rw [hDE, Multiset.map_cons, Multiset.prod_cons, Nat.factorial_succ]
      push_cast
      ring
    rw [hpow, hfacD]
    calc ((E.map fun e : ℕ => (e : ℝ) * t e).sum) ^ 2
        ≤ (Multiset.card E : ℝ) * (E.map fun e : ℕ => ((e : ℝ) * t e) ^ 2).sum := h1
      _ ≤ (Multiset.card E : ℝ) * ((E.map fun e : ℕ => (e : ℝ)).sum * K) := by
          rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ ≤ c * ((c * ((a + 1 : ℕ) : ℝ)) * K) := by
          apply mul_le_mul hcardE _ (mul_nonneg hsum0 hK0) hc
          exact mul_le_mul_of_nonneg_right hsumE hK0
      _ = _ := by rw [hK]; ring

end MO507347H2

theorem OMA.solution : OMA.R_mo_507347_R1_H1_R1.H2 := by
  intro k _ n
  have hcore := MO507347H2.core ((n : ℝ) + 1) (by positivity) (2 * k * (n + 2))
    (Multiset.replicate (n + 2) (2 * k)) (by simp [Multiset.sum_replicate]; ring)
    (by simp)
  simp only [Multiset.map_replicate, Multiset.prod_replicate] at hcore
  have hint : ∫ x, (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2) ∂(gaussianReal 0 1) =
      MO507347H2.L (MO507347H2.Q (2 * k) ^ (n + 2)) /
        Real.sqrt ((2 * k).factorial : ℝ) ^ (n + 2) := by
    rw [MO507347H2.L_apply, ← integral_div]
    congr 1
    funext x
    simp only [OMA.S_mo_507347.H, MO507347H2.aeval_hermite, eval_pow, div_pow]
  set s := Real.sqrt ((2 * k).factorial : ℝ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  rw [hint, abs_div, abs_of_pos (pow_pos hs0 _)]
  have hss : s ^ 2 = ((2 * k).factorial : ℝ) := Real.sq_sqrt (by positivity)
  rw [div_le_iff₀ (by positivity)]
  have hR : 0 ≤ ((n : ℝ) + 1) ^ (k * (n + 2)) * s ^ (n + 2) := by positivity
  have hR2 : (((n : ℝ) + 1) ^ (k * (n + 2)) * s ^ (n + 2)) ^ 2 =
      ((n : ℝ) + 1) ^ (2 * k * (n + 2)) * ((2 * k).factorial : ℝ) ^ (n + 2) := by
    rw [← hss]
    ring
  push_cast at hcore
  have hsq : (MO507347H2.L (MO507347H2.Q (2 * k) ^ (n + 2))) ^ 2 ≤
      (((n : ℝ) + 1) ^ (k * (n + 2)) * s ^ (n + 2)) ^ 2 := by
    rw [hR2]
    exact hcore
  have := sq_le_sq.mp hsq
  rwa [abs_of_nonneg hR] at this
