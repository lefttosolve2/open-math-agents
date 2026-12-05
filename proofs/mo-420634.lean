import OMAStatements.S_mo_420634
import Mathlib

namespace MO420634

lemma eval_aeval (f : MvPolynomial (Fin 4) ℂ) (g : Fin 4 → Polynomial ℂ) (s : ℂ) :
    (MvPolynomial.aeval g f).eval s = MvPolynomial.eval (fun i => (g i).eval s) f := by
  induction f using MvPolynomial.induction_on
  · simp
  · rename_i p q hp hq; simp [hp, hq]
  · rename_i p i hp; simp [hp]

lemma vec_eval (a b c e : Polynomial ℂ) (s : ℂ) :
    (fun i => (![a, b, c, e] i).eval s) = ![a.eval s, b.eval s, c.eval s, e.eval s] := by
  funext i; fin_cases i <;> rfl

lemma const_of_no_root (p : Polynomial ℂ) (h : ∀ s, p.eval s ≠ 0) (s : ℂ) :
    p.eval s = p.eval 0 := by
  have hdeg : p.degree = 0 := by
    by_contra hne
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root p hne
    exact h x hx
  rw [Polynomial.eq_C_of_degree_eq_zero hdeg]; simp

lemma hom_sum {f : MvPolynomial (Fin 4) ℂ} {d : ℕ} (hf : f.IsHomogeneous d)
    {m : Fin 4 →₀ ℕ} (hm : m ∈ f.support) : ∑ i : Fin 4, m i = d := by
  rw [hf.degree_eq_sum_deg_support hm]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  simpa using hi

lemma scale {f : MvPolynomial (Fin 4) ℂ} {d : ℕ} (hf : f.IsHomogeneous d) (s : ℂ)
    (v : Fin 4 → ℂ) :
    MvPolynomial.eval (fun i => s * v i) f = s ^ d * MvPolynomial.eval v f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hom_sum hf hm]
  ring

lemma additive {f : MvPolynomial (Fin 4) ℂ} (hf : f.IsHomogeneous 1) (a b : Fin 4 → ℂ) :
    MvPolynomial.eval (a + b) f = MvPolynomial.eval a f + MvPolynomial.eval b f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', MvPolynomial.eval_eq',
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hs := hom_sum hf hm
  rw [Fin.sum_univ_four] at hs
  rw [← mul_add]
  congr 1
  simp only [Fin.prod_univ_four, Pi.add_apply]
  have hc : (m 0 = 1 ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 0) ∨ (m 0 = 0 ∧ m 1 = 1 ∧ m 2 = 0 ∧ m 3 = 0) ∨
      (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 1 ∧ m 3 = 0) ∨ (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 1) := by
    omega
  rcases hc with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ <;> simp [h0, h1, h2, h3]

end MO420634

open MO420634 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420634.main) := by
  rintro ⟨d, f, hd, hf, h1, h2, ⟨y0, z0, t0, h3⟩, hs⟩
  simp only [OMA.S_mo_420634.value] at h1 h2 h3
  set c : ℂ := MvPolynomial.eval ![1, 0, 0, 0] f with hc
  have GA : ∀ x : ℂ, x ≠ 0 → ∀ z t : ℂ, MvPolynomial.eval ![x, 0, z, t] f = x ^ d * c := by
    intro x hx z t
    have a1 := const_of_no_root
      (MvPolynomial.aeval ![Polynomial.C x, 0, Polynomial.X, Polynomial.C t] f)
      (by intro s; rw [eval_aeval, vec_eval]; simpa using h2 x s t hx) z
    rw [eval_aeval, eval_aeval, vec_eval, vec_eval] at a1
    simp only [Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at a1
    have a2 := const_of_no_root
      (MvPolynomial.aeval ![Polynomial.C x, 0, 0, Polynomial.X] f)
      (by intro s; rw [eval_aeval, vec_eval]; simpa using h2 x 0 s hx) t
    rw [eval_aeval, eval_aeval, vec_eval, vec_eval] at a2
    simp only [Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at a2
    have a3 := scale hf x ![1, 0, 0, 0]
    have e3 : (fun i => x * (![1, 0, 0, 0] : Fin 4 → ℂ) i) = ![x, 0, 0, 0] := by
      funext i; fin_cases i <;> simp
    rw [e3] at a3
    rw [a1, a2, a3]
  have G0 : ∀ z t : ℂ, MvPolynomial.eval ![0, 0, z, t] f = 0 := by
    intro z t
    have hQ : MvPolynomial.aeval ![Polynomial.X, 0, Polynomial.C z, Polynomial.C t] f
        - Polynomial.C c * Polynomial.X ^ d = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono ?_ (Set.Finite.infinite_compl (Set.finite_singleton (0 : ℂ)))
      intro x hx
      have hx' : x ≠ 0 := by simpa using hx
      simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, eval_aeval,
        vec_eval, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_mul,
        Polynomial.eval_pow]
      rw [GA x hx' z t]; ring
    have h0 := congrArg (Polynomial.eval 0) hQ
    simp only [Polynomial.eval_sub, eval_aeval, vec_eval, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_zero, Polynomial.eval_mul, Polynomial.eval_pow] at h0
    rw [zero_pow hd.ne', mul_zero, sub_zero] at h0
    exact h0
  rcases Nat.lt_or_ge d 2 with hd2 | hd2
  · have hd1 : d = 1 := by omega
    subst hd1
    apply h3
    have e : (![0, y0, z0, t0] : Fin 4 → ℂ) = ![0, y0, 0, t0] + ![0, 0, z0, 0] := by
      funext i; fin_cases i <;> simp
    rw [e, additive hf, h1 y0 t0, G0 z0 0, add_zero]
  · have hp0 : (![0, 0, 0, 1] : Fin 4 → ℂ) ≠ 0 := by
      intro h; have := congrFun h 3; simp at this
    obtain ⟨i, hi⟩ := hs ![0, 0, 0, 1] hp0 (h1 0 1)
    apply hi
    have k0 : deriv (fun s : ℂ => MvPolynomial.eval
        ((![0, 0, 0, 1] : Fin 4 → ℂ) + s • Pi.single (0 : Fin 4) (1 : ℂ)) f) 0 = 0 := by
      have e : (fun s : ℂ => MvPolynomial.eval
          ((![0, 0, 0, 1] : Fin 4 → ℂ) + s • Pi.single (0 : Fin 4) (1 : ℂ)) f) =
          fun s => s ^ d * c := by
        funext s
        have e' : (![0, 0, 0, 1] : Fin 4 → ℂ) + s • Pi.single (0 : Fin 4) (1 : ℂ) =
            ![s, 0, 0, 1] := by
          funext j; fin_cases j <;> simp
        rw [e']
        by_cases hs0 : s = 0
        · subst hs0; rw [G0 0 1, zero_pow hd.ne', zero_mul]
        · exact GA s hs0 0 1
      rw [e]
      have hder := ((hasDerivAt_pow d (0 : ℂ)).mul_const c).deriv
      rw [hder]; simp [zero_pow (show d - 1 ≠ 0 by omega)]
    have k1 : deriv (fun s : ℂ => MvPolynomial.eval
        ((![0, 0, 0, 1] : Fin 4 → ℂ) + s • Pi.single (1 : Fin 4) (1 : ℂ)) f) 0 = 0 := by
      have e : (fun s : ℂ => MvPolynomial.eval
          ((![0, 0, 0, 1] : Fin 4 → ℂ) + s • Pi.single (1 : Fin 4) (1 : ℂ)) f) =
          fun _ => (0 : ℂ) := by
        funext s
        have e' : (![0, 0, 0, 1] : Fin 4 → ℂ) + s • Pi.single (1 : Fin 4) (1 : ℂ) =
            ![0, s, 0, 1] := by
          funext j; fin_cases j <;> simp
        rw [e']; exact h1 s 1
      rw [e]; simp
    have k2 : deriv (fun s : ℂ => MvPolynomial.eval
        ((![0, 0, 0, 1] : Fin 4 → ℂ) + s • Pi.single (2 : Fin 4) (1 : ℂ)) f) 0 = 0 := by
      have e : (fun s : ℂ => MvPolynomial.eval
          ((![0, 0, 0, 1] : Fin 4 → ℂ) + s • Pi.single (2 : Fin 4) (1 : ℂ)) f) =
          fun _ => (0 : ℂ) := by
        funext s
        have e' : (![0, 0, 0, 1] : Fin 4 → ℂ) + s • Pi.single (2 : Fin 4) (1 : ℂ) =
            ![0, 0, s, 1] := by
          funext j; fin_cases j <;> simp
        rw [e']; exact G0 s 1
      rw [e]; simp
    have k3 : deriv (fun s : ℂ => MvPolynomial.eval
        ((![0, 0, 0, 1] : Fin 4 → ℂ) + s • Pi.single (3 : Fin 4) (1 : ℂ)) f) 0 = 0 := by
      have e : (fun s : ℂ => MvPolynomial.eval
          ((![0, 0, 0, 1] : Fin 4 → ℂ) + s • Pi.single (3 : Fin 4) (1 : ℂ)) f) =
          fun _ => (0 : ℂ) := by
        funext s
        have e' : (![0, 0, 0, 1] : Fin 4 → ℂ) + s • Pi.single (3 : Fin 4) (1 : ℂ) =
            ![0, 0, 0, 1 + s] := by
          funext j; fin_cases j <;> simp
        rw [e']; exact h1 0 (1 + s)
      rw [e]; simp
    fin_cases i
    exacts [k0, k1, k2, k3]
