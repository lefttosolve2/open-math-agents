import OMAStatements.S_mo_99379
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_99379.main := by
  have hr (x : ℂ) (n : ℕ) :
      OMA.S_mo_99379.risingFactorial x (n + 1) =
        OMA.S_mo_99379.risingFactorial x n * (x + (n : ℂ)) := by
    simp [OMA.S_mo_99379.risingFactorial, Fin.prod_univ_castSucc]
  have hfact (n : ℕ) :
      OMA.S_mo_99379.risingFactorial 1 n = (Nat.factorial n : ℂ) := by
    induction n with
    | zero => simp [OMA.S_mo_99379.risingFactorial]
    | succ n ih =>
        rw [hr, ih, Nat.factorial_succ]
        push_cast
        ring
  have hneg (m : ℕ) (hm : 2 ≤ m) :
      OMA.S_mo_99379.risingFactorial (-1) m = 0 := by
    unfold OMA.S_mo_99379.risingFactorial
    refine Finset.prod_eq_zero
      (Finset.mem_univ (⟨1, by omega⟩ : Fin m)) ?_
    norm_num
  have hg (k : ℕ) :
      OMA.S_mo_99379.gaussianCoeff 1 1 1 1 k = 1 := by
    simp only [OMA.S_mo_99379.gaussianCoeff, hfact, one_pow, mul_one]
    have hF : (Nat.factorial k : ℂ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero k
    exact div_self (mul_ne_zero hF hF)
  have hsecond (m : ℕ) :
      OMA.S_mo_99379.gaussianCoeff (-1) 1 2 1 m =
        if m = 0 then 1 else if m = 1 then -(2 : ℂ)⁻¹ else 0 := by
    by_cases hm0 : m = 0
    · subst m
      norm_num [OMA.S_mo_99379.gaussianCoeff,
        OMA.S_mo_99379.risingFactorial]
    · by_cases hm1 : m = 1
      · subst m
        norm_num [OMA.S_mo_99379.gaussianCoeff,
          OMA.S_mo_99379.risingFactorial]
      · have hm : 2 ≤ m := by omega
        simp [OMA.S_mo_99379.gaussianCoeff, hneg m hm, hm0, hm1]
  have hsucc (m : ℕ) :
      OMA.S_mo_99379.productExampleCoeff (m + 1) = (2 : ℂ)⁻¹ := by
    have hzero :
        (∑ k ∈ Finset.range m,
          OMA.S_mo_99379.gaussianCoeff 1 1 1 1 k *
            OMA.S_mo_99379.gaussianCoeff (-1) 1 2 1 (m + 1 - k)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk' : k < m := Finset.mem_range.mp hk
      rw [hg, hsecond]
      have h0 : m + 1 - k ≠ 0 := by omega
      have h1 : m + 1 - k ≠ 1 := by omega
      simp [h0, h1]
    rw [OMA.S_mo_99379.productExampleCoeff, Finset.sum_range_succ,
      Finset.sum_range_succ, hzero]
    have hm : m + 1 - m = 1 := by omega
    have hlast : m + 1 - (m + 1) = 0 := by omega
    norm_num [hg, hsecond, hm, hlast]
  have hfirst :
      ∀ n : ℕ, OMA.S_mo_99379.productExampleCoeff n =
        if n = 0 then 1 else (2 : ℂ)⁻¹ := by
    intro n
    cases n with
    | zero =>
        norm_num [OMA.S_mo_99379.productExampleCoeff, hg, hsecond]
    | succ n =>
        simpa using hsucc n
  refine ⟨hfirst, ?_⟩
  rintro ⟨p, q, a, b, w, h⟩
  have hcoeff (n : ℕ) :
      OMA.S_mo_99379.hypergeometricCoeff a b w n =
        if n = 0 then 1 else (2 : ℂ)⁻¹ :=
    (h n).trans (hfirst n)
  have hne (n : ℕ) :
      OMA.S_mo_99379.hypergeometricCoeff a b w n ≠ 0 := by
    rw [hcoeff n]
    split <;> norm_num
  have hpos (n : ℕ) (hn : n ≠ 0) :
      OMA.S_mo_99379.hypergeometricCoeff a b w n = (2 : ℂ)⁻¹ := by
    rw [hcoeff n, if_neg hn]
  have hden (n : ℕ) :
      (∏ j, OMA.S_mo_99379.risingFactorial (b j) n) *
        (Nat.factorial n : ℂ) ≠ 0 := by
    intro hd
    apply hne n
    simp [OMA.S_mo_99379.hypergeometricCoeff, hd]
  have hnum (n : ℕ) :
      (∏ i, OMA.S_mo_99379.risingFactorial (a i) n) * w ^ n ≠ 0 := by
    intro hn
    apply hne n
    simp [OMA.S_mo_99379.hypergeometricCoeff, hn]
  have hB : (∏ j, b j) ≠ 0 := by
    have hd := hden 1
    simpa [OMA.S_mo_99379.risingFactorial] using hd
  have h1 : (∏ i, a i) * w / (∏ j, b j) = (2 : ℂ)⁻¹ := by
    simpa [OMA.S_mo_99379.hypergeometricCoeff,
      OMA.S_mo_99379.risingFactorial] using hpos 1 (by norm_num)
  have h0 : (∏ i, a i) * w = (2 : ℂ)⁻¹ * ∏ j, b j :=
    (div_eq_iff hB).mp h1
  have hrec (n : ℕ) (hn : n ≠ 0) :
      w * ∏ i, ((n : ℂ) + a i) =
        ((n : ℂ) + 1) * ∏ j, ((n : ℂ) + b j) := by
    let N : ℂ :=
      (∏ i, OMA.S_mo_99379.risingFactorial (a i) n) * w ^ n
    let D : ℂ :=
      (∏ j, OMA.S_mo_99379.risingFactorial (b j) n) *
        (Nat.factorial n : ℂ)
    let PA : ℂ := ∏ i, (a i + (n : ℂ))
    let PB : ℂ := ∏ j, (b j + (n : ℂ))
    have hN : N ≠ 0 := by
      simpa [N] using hnum n
    have hD : D ≠ 0 := by
      simpa [D] using hden n
    have hv : N / D = (2 : ℂ)⁻¹ := by
      simpa [N, D, OMA.S_mo_99379.hypergeometricCoeff] using hpos n hn
    have hvnext :
        (N * PA * w) / (D * PB * ((n : ℂ) + 1)) = (2 : ℂ)⁻¹ := by
      rw [← hpos (n + 1) (by omega)]
      simp only [OMA.S_mo_99379.hypergeometricCoeff]
      simp_rw [hr]
      simp only [Finset.prod_mul_distrib, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, pow_succ]
      dsimp [N, D, PA, PB]
      ring
    have hden' : D * PB * ((n : ℂ) + 1) ≠ 0 := by
      intro hd
      rw [hd, div_zero] at hvnext
      norm_num at hvnext
    have hnCross : N = (2 : ℂ)⁻¹ * D := (div_eq_iff hD).mp hv
    have hnextCross :
        N * PA * w =
          (2 : ℂ)⁻¹ * (D * PB * ((n : ℂ) + 1)) :=
      (div_eq_iff hden').mp hvnext
    have hCD : (2 : ℂ)⁻¹ * D ≠ 0 := by
      rw [← hnCross]
      exact hN
    have hcancel :
        ((2 : ℂ)⁻¹ * D) * (PA * w) =
          ((2 : ℂ)⁻¹ * D) * (PB * ((n : ℂ) + 1)) := by
      calc
        ((2 : ℂ)⁻¹ * D) * (PA * w) = N * PA * w := by
          rw [← hnCross]
          ring
        _ = (2 : ℂ)⁻¹ * (D * PB * ((n : ℂ) + 1)) := hnextCross
        _ = ((2 : ℂ)⁻¹ * D) * (PB * ((n : ℂ) + 1)) := by ring
    have hid : PA * w = PB * ((n : ℂ) + 1) :=
      mul_left_cancel₀ hCD hcancel
    simpa only [PA, PB, add_comm, mul_comm] using hid
  let P : Polynomial ℂ :=
    Polynomial.C w * ∏ i, (Polynomial.X + Polynomial.C (a i))
  let Q : Polynomial ℂ :=
    (Polynomial.X + 1) * ∏ j, (Polynomial.X + Polynomial.C (b j))
  have heval (n : ℕ) (hn : n ≠ 0) :
      Polynomial.eval (n : ℂ) P = Polynomial.eval (n : ℂ) Q := by
    simpa [P, Q, Polynomial.eval_prod] using hrec n hn
  have hPQ : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinj : Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : ℂ)) := by
      intro x y hxy
      change ((x + 1 : ℕ) : ℂ) = ((y + 1 : ℕ) : ℂ) at hxy
      have hnat : x + 1 = y + 1 := by exact_mod_cast hxy
      omega
    have hinf :
        Set.Infinite (Set.range (fun n : ℕ => ((n + 1 : ℕ) : ℂ))) :=
      Set.infinite_range_of_injective hinj
    apply hinf.mono
    rintro _ ⟨n, rfl⟩
    exact heval (n + 1) (by omega)
  have hzero := congrArg (Polynomial.eval (0 : ℂ)) hPQ
  have hzero' : w * (∏ i, a i) = ∏ j, b j := by
    simpa [P, Q, Polynomial.eval_prod] using hzero
  have hEq : (∏ j, b j) = (2 : ℂ)⁻¹ * ∏ j, b j := by
    calc
      (∏ j, b j) = w * ∏ i, a i := hzero'.symm
      _ = (∏ i, a i) * w := by ring
      _ = (2 : ℂ)⁻¹ * ∏ j, b j := h0
  have hc1 : (1 : ℂ) = (2 : ℂ)⁻¹ := by
    apply mul_left_cancel₀ hB
    calc
      (∏ j, b j) * 1 = ∏ j, b j := by ring
      _ = (2 : ℂ)⁻¹ * ∏ j, b j := hEq
      _ = (∏ j, b j) * (2 : ℂ)⁻¹ := by ring
  norm_num at hc1
