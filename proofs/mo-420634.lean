import OMAStatements.S_mo_420634
import Mathlib

open OMA.S_mo_420634

theorem OMA.P420634.scale (d : ℕ) (f : MvPolynomial (Fin 4) ℂ) (hom : f.IsHomogeneous d)
    (l : ℂ) (p : Fin 4 → ℂ) :
    MvPolynomial.eval (l • p) f = l ^ d * MvPolynomial.eval p f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i, m i = d := by
    rw [hom.degree_eq_sum_deg_support hm]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simpa using hi
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem OMA.P420634.slice (f : MvPolynomial (Fin 4) ℂ) (g : Fin 4 → Polynomial ℂ) (s : ℂ) :
    Polynomial.eval s (MvPolynomial.aeval g f)
      = MvPolynomial.eval (fun i => Polynomial.eval s (g i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem OMA.P420634.slice_const (f : MvPolynomial (Fin 4) ℂ)
    (h2 : ∀ x z t : ℂ, x ≠ 0 → value f x 0 z t ≠ 0) (a b : ℂ) :
    value f 1 0 a b = value f 1 0 0 0 := by
  set q : Polynomial ℂ := MvPolynomial.aeval
    (![1, 0, Polynomial.C a * Polynomial.X, Polynomial.C b * Polynomial.X] :
      Fin 4 → Polynomial ℂ) f with hq
  have hev : ∀ s : ℂ, Polynomial.eval s q = value f 1 0 (a * s) (b * s) := by
    intro s
    have hpt : (fun i => Polynomial.eval s ((![1, 0, Polynomial.C a * Polynomial.X,
        Polynomial.C b * Polynomial.X] : Fin 4 → Polynomial ℂ) i))
        = (![1, 0, a * s, b * s] : Fin 4 → ℂ) := by
      funext i
      fin_cases i <;> simp
    rw [hq, OMA.P420634.slice, hpt]
    rfl
  have hdeg : ¬ (0 < q.degree) := by
    intro h
    obtain ⟨z, hz⟩ := Complex.exists_root h
    exact h2 1 (a * z) (b * z) one_ne_zero (by rw [← hev]; exact hz)
  have hC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_degree_le_zero (not_lt.mp hdeg)
  have h1 := hev 1
  have h0 := hev 0
  rw [hC] at h1 h0
  simp only [Polynomial.eval_C, mul_one, mul_zero] at h1 h0
  rw [← h1, ← h0]

theorem OMA.P420634.key (d : ℕ) (f : MvPolynomial (Fin 4) ℂ)
    (hom : f.IsHomogeneous d)
    (h2 : ∀ x z t : ℂ, x ≠ 0 → value f x 0 z t ≠ 0) (x z t : ℂ) :
    value f x 0 z t = value f 1 0 0 0 * x ^ d := by
  have hne : ∀ x : ℂ, x ≠ 0 → value f x 0 z t = value f 1 0 0 0 * x ^ d := by
    intro x hx
    have hpt : (![x, 0, z, t] : Fin 4 → ℂ) = x • ![1, 0, z / x, t / x] := by
      funext i
      fin_cases i <;> simp <;> field_simp
    have h := OMA.P420634.scale d f hom x ![1, 0, z / x, t / x]
    rw [← hpt] at h
    have hU := OMA.P420634.slice_const f h2 (z / x) (t / x)
    unfold value at hU ⊢
    rw [h, hU]
    ring
  set P : Polynomial ℂ := MvPolynomial.aeval
    (![Polynomial.X, 0, Polynomial.C z, Polynomial.C t] : Fin 4 → Polynomial ℂ) f with hP
  have hev : ∀ s : ℂ, Polynomial.eval s P = value f s 0 z t := by
    intro s
    have hpt : (fun i => Polynomial.eval s ((![Polynomial.X, 0, Polynomial.C z,
        Polynomial.C t] : Fin 4 → Polynomial ℂ) i))
        = (![s, 0, z, t] : Fin 4 → ℂ) := by
      funext i
      fin_cases i <;> simp
    rw [hP, OMA.P420634.slice, hpt]
    rfl
  have hfun : (fun s : ℂ => Polynomial.eval s P) = fun s : ℂ => value f 1 0 0 0 * s ^ d := by
    apply Continuous.ext_on (dense_compl_singleton (0 : ℂ)) P.continuous (by fun_prop)
    intro s hs
    show Polynomial.eval s P = value f 1 0 0 0 * s ^ d
    rw [hev]
    exact hne s hs
  have h := congrFun hfun x
  rw [← hev]
  exact h

theorem OMA.P420634.additive (f : MvPolynomial (Fin 4) ℂ) (hom : f.IsHomogeneous 1)
    (p q : Fin 4 → ℂ) :
    MvPolynomial.eval (p + q) f = MvPolynomial.eval p f + MvPolynomial.eval q f := by
  have hmem : f ∈ MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 1 := hom
  rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X] at hmem
  clear hom
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    simp
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add, map_add, hx, hy]
    ring
  | smul a x _ hx =>
    simp only [MvPolynomial.smul_eval, hx]
    ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420634.main) := by
  rintro ⟨d, f, hd, hom, h1, h2, ⟨y, z, t, h3⟩, hs⟩
  have hK := OMA.P420634.key d f hom h2
  have hi : ∀ z t : ℂ, value f 0 0 z t = 0 := by
    intro z t
    rw [hK 0 z t, zero_pow hd.ne', mul_zero]
  rcases Nat.lt_or_ge d 2 with hlt | hge
  · have hd1 : d = 1 := by omega
    subst hd1
    apply h3
    have hpt : (![0, y, z, t] : Fin 4 → ℂ) = ![0, y, 0, t] + ![0, 0, z, 0] := by
      funext i
      fin_cases i <;> simp
    have a1 := h1 y t
    have a2 := hi z 0
    unfold value at a1 a2 ⊢
    rw [hpt, OMA.P420634.additive f hom, a1, a2, add_zero]
  · have hp0 : (![0, 0, 0, 1] : Fin 4 → ℂ) ≠ 0 := by
      intro h
      have := congrFun h 3
      simp at this
    obtain ⟨i, hi'⟩ := hs ![0, 0, 0, 1] hp0 (h1 0 1)
    apply hi'
    have e0 : deriv (fun s : ℂ => MvPolynomial.eval
        ((![0, 0, 0, 1] : Fin 4 → ℂ) + s • Pi.single (0 : Fin 4) (1 : ℂ)) f) 0 = 0 := by
      have hfun : (fun s : ℂ => MvPolynomial.eval
          ((![0, 0, 0, 1] : Fin 4 → ℂ) + s • Pi.single (0 : Fin 4) (1 : ℂ)) f)
          = fun s : ℂ => value f 1 0 0 0 * s ^ d := by
        funext s
        have hpt : (![0, 0, 0, 1] : Fin 4 → ℂ) + s • Pi.single (0 : Fin 4) (1 : ℂ)
            = ![s, 0, 0, 1] := by
          funext j
          fin_cases j <;> simp
        rw [hpt]
        exact hK s 0 1
      rw [hfun, ((hasDerivAt_pow d (0 : ℂ)).const_mul (value f 1 0 0 0)).deriv]
      have hd' : d - 1 ≠ 0 := by omega
      rw [zero_pow hd', mul_zero, mul_zero]
    have e1 : deriv (fun s : ℂ => MvPolynomial.eval
        ((![0, 0, 0, 1] : Fin 4 → ℂ) + s • Pi.single (1 : Fin 4) (1 : ℂ)) f) 0 = 0 := by
      have hfun : (fun s : ℂ => MvPolynomial.eval
          ((![0, 0, 0, 1] : Fin 4 → ℂ) + s • Pi.single (1 : Fin 4) (1 : ℂ)) f)
          = fun _ : ℂ => (0 : ℂ) := by
        funext s
        have hpt : (![0, 0, 0, 1] : Fin 4 → ℂ) + s • Pi.single (1 : Fin 4) (1 : ℂ)
            = ![0, s, 0, 1] := by
          funext j
          fin_cases j <;> simp
        rw [hpt]
        exact h1 s 1
      rw [hfun]
      exact deriv_const 0 0
    have e2 : deriv (fun s : ℂ => MvPolynomial.eval
        ((![0, 0, 0, 1] : Fin 4 → ℂ) + s • Pi.single (2 : Fin 4) (1 : ℂ)) f) 0 = 0 := by
      have hfun : (fun s : ℂ => MvPolynomial.eval
          ((![0, 0, 0, 1] : Fin 4 → ℂ) + s • Pi.single (2 : Fin 4) (1 : ℂ)) f)
          = fun _ : ℂ => (0 : ℂ) := by
        funext s
        have hpt : (![0, 0, 0, 1] : Fin 4 → ℂ) + s • Pi.single (2 : Fin 4) (1 : ℂ)
            = ![0, 0, s, 1] := by
          funext j
          fin_cases j <;> simp
        rw [hpt]
        exact hi s 1
      rw [hfun]
      exact deriv_const 0 0
    have e3 : deriv (fun s : ℂ => MvPolynomial.eval
        ((![0, 0, 0, 1] : Fin 4 → ℂ) + s • Pi.single (3 : Fin 4) (1 : ℂ)) f) 0 = 0 := by
      have hfun : (fun s : ℂ => MvPolynomial.eval
          ((![0, 0, 0, 1] : Fin 4 → ℂ) + s • Pi.single (3 : Fin 4) (1 : ℂ)) f)
          = fun _ : ℂ => (0 : ℂ) := by
        funext s
        have hpt : (![0, 0, 0, 1] : Fin 4 → ℂ) + s • Pi.single (3 : Fin 4) (1 : ℂ)
            = ![0, 0, 0, 1 + s] := by
          funext j
          fin_cases j <;> simp
        rw [hpt]
        exact h1 0 (1 + s)
      rw [hfun]
      exact deriv_const 0 0
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3
