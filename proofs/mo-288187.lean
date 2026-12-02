import OMAStatements.S_mo_288187
import Mathlib

/-!
The first four conjuncts are direct computations: a point of the cuspidal curve with second
and third coordinates `y`, `z` has a unique parameter `s` with `s ^ 3 = y` and `s ^ 2 = z`.
For the last one, an invariant polynomial `P` restricting to the first coordinate on the
parametrised curve satisfies `P (0, s ^ 3, s ^ 2) = s` for every `s`. Substituting
`(0, X ^ 3, X ^ 2)` in `P` gives a univariate polynomial whose coefficient of `X` vanishes,
yet it agrees with `X` at every point of the infinite field `K`, so it equals `X`: a
contradiction.
-/

private lemma mo_288187_eval {K : Type*} [Field K] (P : MvPolynomial (Fin 3) K) (s : K) :
    Polynomial.eval s (MvPolynomial.eval₂ Polynomial.C
      (![0, Polynomial.X ^ 3, Polynomial.X ^ 2] : Fin 3 → Polynomial K) P) =
      MvPolynomial.eval (![0, s ^ 3, s ^ 2] : Fin 3 → K) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.eval₂_C, Polynomial.eval_C, MvPolynomial.eval_C]
  | add p q hp hq => rw [MvPolynomial.eval₂_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, hp, map_mul,
      MvPolynomial.eval_X]
    congr 1
    fin_cases i
    · show Polynomial.eval s (0 : Polynomial K) = 0
      exact Polynomial.eval_zero
    · show Polynomial.eval s ((Polynomial.X : Polynomial K) ^ 3) = s ^ 3
      rw [Polynomial.eval_pow, Polynomial.eval_X]
    · show Polynomial.eval s ((Polynomial.X : Polynomial K) ^ 2) = s ^ 2
      rw [Polynomial.eval_pow, Polynomial.eval_X]

private lemma mo_288187_coeff {K : Type*} [Field K] (P : MvPolynomial (Fin 3) K) :
    (MvPolynomial.eval₂ Polynomial.C
      (![0, Polynomial.X ^ 3, Polynomial.X ^ 2] : Fin 3 → Polynomial K) P).coeff 1 = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂_C]
    exact Polynomial.coeff_C_of_ne_zero one_ne_zero
  | add p q hp hq => rw [MvPolynomial.eval₂_add, Polynomial.coeff_add, hp, hq, add_zero]
  | mul_X p i _ =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    fin_cases i
    · show (MvPolynomial.eval₂ Polynomial.C _ p * (0 : Polynomial K)).coeff 1 = 0
      rw [mul_zero, Polynomial.coeff_zero]
    · show (MvPolynomial.eval₂ Polynomial.C _ p * (Polynomial.X : Polynomial K) ^ 3).coeff 1 = 0
      rw [Polynomial.coeff_mul_X_pow', if_neg (show ¬ (3 ≤ 1) by norm_num)]
    · show (MvPolynomial.eval₂ Polynomial.C _ p * (Polynomial.X : Polynomial K) ^ 2).coeff 1 = 0
      rw [Polynomial.coeff_mul_X_pow', if_neg (show ¬ (2 ≤ 1) by norm_num)]

private lemma mo_288187_cube_sq {K : Type*} [Field K] (r s : K) (h2 : r ^ 2 = s ^ 2)
    (h3 : r ^ 3 = s ^ 3) : r = s := by
  by_cases hs : s = 0
  · subst hs
    have h0 : r ^ 2 = 0 := by rw [h2]; ring
    exact (pow_eq_zero_iff two_ne_zero).1 h0
  · have h : r * s ^ 2 = s * s ^ 2 := by
      calc r * s ^ 2 = r ^ 3 := by rw [← h2]; ring
        _ = s ^ 3 := h3
        _ = s * s ^ 2 := by ring
    exact mul_right_cancel₀ (pow_ne_zero 2 hs) h

theorem OMA.solution : type_of% @OMA.S_mo_288187.main := by
  intro K _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨h1, h2⟩ := hv
    show v 1 ^ 2 = v 2 ^ 3
    rw [h1, h2]
    ring
  · exact fun _ _ hv => hv
  · intro v w
    constructor
    · rintro ⟨_, rfl⟩
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      refine ⟨w 0 - v 0, ?_⟩
      funext i
      fin_cases i
      · show w 0 = v 0 + (w 0 - v 0)
        ring
      · exact h1
      · exact h2
  · intro v hv
    have hv' : v 1 ^ 2 = v 2 ^ 3 := hv
    have hex : ∃ s : K, s ^ 3 = v 1 ∧ s ^ 2 = v 2 := by
      by_cases h2 : v 2 = 0
      · have h1 : v 1 = 0 := by
          have h0 : v 1 ^ 2 = 0 := by rw [hv', h2]; ring
          exact (pow_eq_zero_iff two_ne_zero).1 h0
        refine ⟨0, ?_, ?_⟩
        · rw [h1]; ring
        · rw [h2]; ring
      · refine ⟨v 1 / v 2, ?_, ?_⟩
        · rw [div_pow, div_eq_iff (pow_ne_zero 3 h2), ← hv']
          ring
        · rw [div_pow, hv', div_eq_iff (pow_ne_zero 2 h2)]
          ring
    obtain ⟨s, hs3, hs2⟩ := hex
    have hw : (![s, v 1, v 2] : Fin 3 → K) ∈ OMA.S_mo_288187.X' K := by
      show v 1 = s ^ 3 ∧ v 2 = s ^ 2
      exact ⟨hs3.symm, hs2.symm⟩
    have hact : (![s, v 1, v 2] : Fin 3 → K) = OMA.S_mo_288187.act (s - v 0) v := by
      funext i
      fin_cases i
      · show s = v 0 + (s - v 0)
        ring
      · rfl
      · rfl
    refine ⟨![s, v 1, v 2], ⟨hw, s - v 0, hact⟩, ?_⟩
    rintro _ ⟨⟨hy1', hy2'⟩, t, rfl⟩
    have hy1 : v 1 = (v 0 + t) ^ 3 := hy1'
    have hy2 : v 2 = (v 0 + t) ^ 2 := hy2'
    have hrs : v 0 + t = s :=
      mo_288187_cube_sq (v 0 + t) s (hy2.symm.trans hs2.symm) (hy1.symm.trans hs3.symm)
    funext i
    fin_cases i
    · exact hrs
    · rfl
    · rfl
  · rintro ⟨P, hinv, hres⟩
    have key : ∀ s : K, Polynomial.eval s (MvPolynomial.eval₂ Polynomial.C
        (![0, Polynomial.X ^ 3, Polynomial.X ^ 2] : Fin 3 → Polynomial K) P) =
        Polynomial.eval s Polynomial.X := by
      intro s
      rw [mo_288187_eval, Polynomial.eval_X]
      have hX : (![0, s ^ 3, s ^ 2] : Fin 3 → K) ∈ OMA.S_mo_288187.X K := by
        show (s ^ 3) ^ 2 = (s ^ 2) ^ 3
        ring
      have h1 := hinv s _ hX
      have hX' : OMA.S_mo_288187.act s ![0, s ^ 3, s ^ 2] ∈ OMA.S_mo_288187.X' K := by
        show s ^ 3 = (0 + s) ^ 3 ∧ s ^ 2 = (0 + s) ^ 2
        constructor <;> ring
      have h2 := hres _ hX'
      calc MvPolynomial.eval (![0, s ^ 3, s ^ 2] : Fin 3 → K) P
          = MvPolynomial.eval (OMA.S_mo_288187.act s ![0, s ^ 3, s ^ 2]) P := h1.symm
        _ = OMA.S_mo_288187.act s ![0, s ^ 3, s ^ 2] 0 := h2
        _ = 0 + s := rfl
        _ = s := zero_add s
    have hq := Polynomial.funext key
    have hc := mo_288187_coeff P
    rw [hq, Polynomial.coeff_X_one] at hc
    exact one_ne_zero hc
