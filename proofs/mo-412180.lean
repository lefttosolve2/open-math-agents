import OMAStatements.S_mo_412180

namespace OMA.P_mo_412180

open OMA.S_mo_412180

/-! ### Section 1: Univariate line restriction and Part 1 (Knop's General Theorem) -/

private noncomputable def linePoly {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (w : Fin n → ℂ) :
    Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.C (w i) * Polynomial.X) f

private lemma linePoly_eval {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (w : Fin n → ℂ) (c : ℂ) :
    (linePoly f w).eval c = MvPolynomial.eval (c • w) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [linePoly]
  | add p q hp hq =>
    simp only [linePoly, map_add, Polynomial.eval_add]
    exact congr_arg₂ (· + ·) hp hq
  | mul_X p i hp =>
    simp only [linePoly, map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul] at hp ⊢
    rw [hp]
    ring

private lemma linePoly_coeff_zero {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (w : Fin n → ℂ) :
    (linePoly f w).coeff 0 = MvPolynomial.eval 0 f := by
  rw [Polynomial.coeff_zero_eq_eval_zero, linePoly_eval, zero_smul]

private lemma diffAtZero_C {n : ℕ} (a : ℂ) (w : Fin n → ℂ) :
    diffAtZero (MvPolynomial.C a) w = 0 := by
  simp [diffAtZero]

private lemma diffAtZero_add {n : ℕ} (p q : MvPolynomial (Fin n) ℂ) (w : Fin n → ℂ) :
    diffAtZero (p + q) w = diffAtZero p w + diffAtZero q w := by
  simp only [diffAtZero, map_add, mul_add, Finset.sum_add_distrib]

private lemma diffAtZero_mul_X {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (i : Fin n) (w : Fin n → ℂ) :
    diffAtZero (p * MvPolynomial.X i) w = w i * MvPolynomial.eval 0 p := by
  simp only [diffAtZero, Derivation.leibniz, map_add, smul_eq_mul]
  have hterm : ∀ j : Fin n,
      w j * (MvPolynomial.eval 0 (p * (MvPolynomial.pderiv j) (MvPolynomial.X i)) +
        MvPolynomial.eval 0 (MvPolynomial.X i * (MvPolynomial.pderiv j) p)) =
        if j = i then w i * MvPolynomial.eval 0 p else 0 := by
    intro j
    rw [map_mul, map_mul, MvPolynomial.eval_X, Pi.zero_apply, zero_mul, add_zero,
      MvPolynomial.pderiv_X]
    by_cases hji : j = i
    · subst hji; simp [Pi.single_eq_same]
    · simp [hji]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma linePoly_coeff_one {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (w : Fin n → ℂ) :
    (linePoly f w).coeff 1 = diffAtZero f w := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [linePoly, diffAtZero_C]
  | add p q hp hq =>
    simp only [linePoly, map_add, Polynomial.coeff_add, diffAtZero_add]
    exact congr_arg₂ (· + ·) hp hq
  | mul_X p i _ =>
    simp only [linePoly, map_mul, MvPolynomial.aeval_X, diffAtZero_mul_X]
    rw [← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ← linePoly, linePoly_coeff_zero]
    ring

/-- Explicit linear-factor division identity: for any $p \in \mathbb{C}[X]$ and $a \in \mathbb{C}$,
there exists $q$ with $\deg q + 1 \le \deg p$ (when $\deg p \ge 1$) and
$p = (X - C a) q + C (p(a))$. -/
private lemma poly_factor_sub_eval (p : Polynomial ℂ) (a : ℂ) :
    ∃ q : Polynomial ℂ,
      p = (Polynomial.X - Polynomial.C a) * q + Polynomial.C (p.eval a) ∧
      (∀ n : ℕ, p.natDegree ≤ n + 1 → q.natDegree ≤ n) := by
  let q : Polynomial ℂ :=
    ∑ i ∈ Finset.range (p.natDegree + 1),
      Polynomial.C (p.coeff i) *
        ∑ j ∈ Finset.range i, Polynomial.C (a ^ (i - 1 - j)) * Polynomial.X ^ j
  have hmon : ∀ i : ℕ,
      (Polynomial.X - Polynomial.C a) *
        (∑ j ∈ Finset.range i, Polynomial.C (a ^ (i - 1 - j)) * Polynomial.X ^ j) =
        Polynomial.X ^ i - Polynomial.C (a ^ i) := by
    intro i
    induction i with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel]
      have hsub : ∀ j ∈ Finset.range k, k - j = (k - 1 - j) + 1 := by
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        omega
      have hshift :
          ∑ j ∈ Finset.range k, Polynomial.C (a ^ (k - j)) * Polynomial.X ^ j =
            Polynomial.C a *
              ∑ j ∈ Finset.range k, Polynomial.C (a ^ (k - 1 - j)) * Polynomial.X ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [hsub j hj, pow_succ', map_mul, mul_assoc]
      have hterm0 : k - k = 0 := Nat.sub_self k
      rw [hterm0, pow_zero, map_one, one_mul, mul_add, hshift]
      calc (Polynomial.X - Polynomial.C a) *
              (Polynomial.C a *
                ∑ j ∈ Finset.range k, Polynomial.C (a ^ (k - 1 - j)) * Polynomial.X ^ j) +
            (Polynomial.X - Polynomial.C a) * Polynomial.X ^ k
          = Polynomial.C a *
              ((Polynomial.X - Polynomial.C a) *
                ∑ j ∈ Finset.range k, Polynomial.C (a ^ (k - 1 - j)) * Polynomial.X ^ j) +
            (Polynomial.X - Polynomial.C a) * Polynomial.X ^ k := by ring
        _ = Polynomial.C a * (Polynomial.X ^ k - Polynomial.C (a ^ k)) +
            (Polynomial.X - Polynomial.C a) * Polynomial.X ^ k := by rw [ih]
        _ = Polynomial.X ^ (k + 1) - Polynomial.C (a ^ (k + 1)) := by
            rw [pow_succ', pow_succ', map_mul]; ring
  refine ⟨q, ?_, ?_⟩
  · have hmul : (Polynomial.X - Polynomial.C a) * q =
        ∑ i ∈ Finset.range (p.natDegree + 1),
          Polynomial.C (p.coeff i) * (Polynomial.X ^ i - Polynomial.C (a ^ i)) := by
      dsimp only [q]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      calc (Polynomial.X - Polynomial.C a) *
              (Polynomial.C (p.coeff i) *
                ∑ j ∈ Finset.range i, Polynomial.C (a ^ (i - 1 - j)) * Polynomial.X ^ j)
          = Polynomial.C (p.coeff i) *
              ((Polynomial.X - Polynomial.C a) *
                ∑ j ∈ Finset.range i, Polynomial.C (a ^ (i - 1 - j)) * Polynomial.X ^ j) := by ring
        _ = Polynomial.C (p.coeff i) * (Polynomial.X ^ i - Polynomial.C (a ^ i)) := by rw [hmon i]
    have hp_sum : p = ∑ i ∈ Finset.range (p.natDegree + 1),
        Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
      ext k
      rw [Polynomial.finsetSum_coeff]
      have hterm : ∀ i ∈ Finset.range (p.natDegree + 1),
          (Polynomial.C (p.coeff i) * Polynomial.X ^ i).coeff k =
            if i = k then p.coeff k else 0 := by
        intro i _
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hik : i = k
        · subst hik; simp
        · simp [hik, Ne.symm hik]
      rw [Finset.sum_congr rfl hterm]
      by_cases hk : k < p.natDegree + 1
      · simp [Finset.mem_range.mpr hk]
      · simp only [Finset.sum_ite_eq', Finset.mem_range, hk, ↓reduceIte]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hev_sum : Polynomial.C (p.eval a) =
        ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff i) * Polynomial.C (a ^ i) := by
      conv_lhs => rw [hp_sum]
      simp [Polynomial.eval_finsetSum, map_sum, map_mul]
    rw [hmul, hev_sum, ← Finset.sum_add_distrib]
    conv_lhs => rw [hp_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  · intro n hn
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    simp only [q, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i hi
    have hi_le : i ≤ n + 1 := by
      have := Finset.mem_range.mp hi
      omega
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    have hinner : ∑ j ∈ Finset.range i,
        (Polynomial.C (a ^ (i - 1 - j)) * Polynomial.X ^ j).coeff k = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hjk : j < k := by
        have := Finset.mem_range.mp hj
        omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (ne_of_gt hjk), mul_zero]
    rw [hinner, mul_zero]

private lemma poly_eq_zero_of_eval_nat_shift :
    ∀ (n : ℕ) (p : Polynomial ℂ) (m₀ : ℕ),
      p.natDegree ≤ n →
      (∀ k : ℕ, p.eval ((m₀ + k : ℕ) : ℂ) = 0) →
      p = 0 := by
  intro n
  induction n with
  | zero =>
    intro p m₀ hdeg hev
    have hp : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hdeg
    have h0 : p.eval ((m₀ + 0 : ℕ) : ℂ) = 0 := hev 0
    rw [hp, Polynomial.eval_C] at h0
    rw [hp, h0, map_zero]
  | succ m ih =>
    intro p m₀ hdeg hev
    rcases poly_factor_sub_eval p ((m₀ : ℕ) : ℂ) with ⟨q, hq, hqdeg⟩
    have hm0 : p.eval ((m₀ : ℕ) : ℂ) = 0 := by simpa using hev 0
    rw [hm0, map_zero, add_zero] at hq
    have hq0 : q = 0 := by
      apply ih q (m₀ + 1) (hqdeg m hdeg)
      intro k
      have hk := hev (k + 1)
      have hnat : ((m₀ + (k + 1) : ℕ) : ℂ) = ((m₀ + 1 + k : ℕ) : ℂ) := by
        push_cast; ring
      rw [hnat, hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at hk
      have hne : ((m₀ + 1 + k : ℕ) : ℂ) - ((m₀ : ℕ) : ℂ) ≠ 0 := by
        have heq : ((m₀ + 1 + k : ℕ) : ℂ) - ((m₀ : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) := by
          push_cast; ring
        rw [heq]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      exact (mul_eq_zero.mp hk).resolve_left hne
    rw [hq, hq0, mul_zero]

private lemma poly_eq_zero_of_eval_ne_zero (p : Polynomial ℂ)
    (h : ∀ c : ℂ, c ≠ 0 → p.eval c = 0) : p = 0 :=
  poly_eq_zero_of_eval_nat_shift p.natDegree p 1 le_rfl (fun k =>
    h _ (Nat.cast_ne_zero.mpr (by omega)))

private lemma eval_zero_and_diff_zero_of_cone {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (w : Fin n → ℂ)
    (h : ∀ c : ℂ, c ≠ 0 → MvPolynomial.eval (c • w) f = 0) :
    MvPolynomial.eval 0 f = 0 ∧ diffAtZero f w = 0 := by
  have hp : linePoly f w = 0 := poly_eq_zero_of_eval_ne_zero _ (fun c hc => by
    rw [linePoly_eval]; exact h c hc)
  constructor
  · rw [← linePoly_coeff_zero f w, hp, Polynomial.coeff_zero]
  · rw [← linePoly_coeff_one f w, hp, Polynomial.coeff_zero]

private def tangentSubmodule {n : ℕ} (S : Set (Fin n → ℂ)) : Submodule ℂ (Fin n → ℂ) where
  carrier := tangentSpaceAtZero S
  add_mem' := by
    intro u v hu hv f hf
    change diffAtZero f (u + v) = 0
    have hadd : diffAtZero f (u + v) = diffAtZero f u + diffAtZero f v := by
      simp only [diffAtZero, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hadd, hu f hf, hv f hf, add_zero]
  zero_mem' := by
    intro f _
    simp [diffAtZero]
  smul_mem' := by
    intro c u hu f hf
    change diffAtZero f (c • u) = 0
    have hsmul : diffAtZero f (c • u) = c * diffAtZero f u := by
      simp only [diffAtZero, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [hsmul, hu f hf, mul_zero]

private lemma diffAtZero_X {n : ℕ} (i : Fin n) (w : Fin n → ℂ) :
    diffAtZero (MvPolynomial.X i) w = w i := by
  have h : MvPolynomial.X i = (1 : MvPolynomial (Fin n) ℂ) * MvPolynomial.X i := (one_mul _).symm
  rw [h, diffAtZero_mul_X, map_one, mul_one]

private lemma part1 :
    ∀ (n : ℕ) (H : Type) (ρ : H → Matrix (Fin n) (Fin n) ℂ),
      (∃ e : H, ρ e = 1) →
      (∀ h₁ h₂ : H, ∃ h₃ : H, ρ h₁ * ρ h₂ = ρ h₃) →
      (∀ h : H, ∃ h' : H, ρ h * ρ h' = 1 ∧ ρ h' * ρ h = 1) →
      IsIrrep ρ →
      ∀ v : Fin n → ℂ,
        (∀ f ∈ vanishingIdeal (scaledOrbit ρ v), MvPolynomial.eval 0 f = 0) ∧
        (∀ h : H, (ρ h).mulVec v ∈ tangentSpaceAtZero (scaledOrbit ρ v)) ∧
        (v = 0 → tangentSpaceAtZero (scaledOrbit ρ v) = {0}) ∧
        (v ≠ 0 → tangentSpaceAtZero (scaledOrbit ρ v) = Set.univ ∧
          ∀ f ∈ vanishingIdeal (scaledOrbit ρ v), ∀ w : Fin n → ℂ, diffAtZero f w = 0) := by
  intro n H ρ ⟨e, he⟩ hmul _ hirrep v
  have hcone : ∀ (f : MvPolynomial (Fin n) ℂ), f ∈ vanishingIdeal (scaledOrbit ρ v) →
      ∀ h : H, MvPolynomial.eval 0 f = 0 ∧ diffAtZero f ((ρ h).mulVec v) = 0 := by
    intro f hf h
    exact eval_zero_and_diff_zero_of_cone f ((ρ h).mulVec v) (fun c hc =>
      hf (c • (ρ h).mulVec v) ⟨c, h, hc, rfl⟩)
  refine ⟨fun f hf => (hcone f hf e).1, fun h f hf => (hcone f hf h).2, ?_, ?_⟩
  · intro hv
    subst hv
    ext w
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hw
      ext i
      have hXi : MvPolynomial.X i ∈ vanishingIdeal (scaledOrbit ρ 0) := by
        rintro x ⟨c, h, _, rfl⟩
        simp [Matrix.mulVec_zero]
      have h0 := hw (MvPolynomial.X i) hXi
      rwa [diffAtZero_X] at h0
    · intro hw
      subst hw
      intro f _
      simp [diffAtZero]
  · intro hv
    let W : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ {u | ∃ h : H, u = (ρ h).mulVec v}
    have hW_inv : ∀ h : H, ∀ w ∈ W, (ρ h).mulVec w ∈ W := by
      intro h w hw
      induction hw using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨h', rfl⟩
        rcases hmul h h' with ⟨h₃, hh₃⟩
        rw [Matrix.mulVec_mulVec, hh₃]
        exact Submodule.subset_span ⟨h₃, rfl⟩
      | zero =>
        rw [Matrix.mulVec_zero]
        exact W.zero_mem
      | add x y _ _ hx hy =>
        rw [Matrix.mulVec_add]
        exact W.add_mem hx hy
      | smul c x _ hx =>
        rw [Matrix.mulVec_smul]
        exact W.smul_mem c hx
    have hW_ne_bot : W ≠ ⊥ := by
      intro hbot
      have hvW : v ∈ W := by
        have hv1 : v = (ρ e).mulVec v := by rw [he, Matrix.one_mulVec]
        rw [hv1]
        exact Submodule.subset_span ⟨e, rfl⟩
      rw [hbot, Submodule.mem_bot] at hvW
      exact hv hvW
    have hW_top : W = ⊤ := (hirrep W hW_inv).resolve_left hW_ne_bot
    have hW_le : W ≤ tangentSubmodule (scaledOrbit ρ v) := by
      rw [Submodule.span_le]
      rintro u ⟨h, rfl⟩ f hf
      exact (hcone f hf h).2
    have hT_top : tangentSubmodule (scaledOrbit ρ v) = ⊤ := top_unique (hW_top ▸ hW_le)
    have hT_univ : tangentSpaceAtZero (scaledOrbit ρ v) = Set.univ := by
      ext w
      simp only [Set.mem_univ, iff_true]
      have : w ∈ tangentSubmodule (scaledOrbit ρ v) := by rw [hT_top]; trivial
      exact this
    exact ⟨hT_univ, fun f hf w => by
      have hw : w ∈ tangentSpaceAtZero (scaledOrbit ρ v) := by rw [hT_univ]; trivial
      exact hw f hf⟩

/-! ### Section 2: Part 2 — Quaternion group `Q_8` on `ℂ²` -/

private lemma q8Mat_0 : q8Mat 0 = !![1, 0; 0, 1] := rfl
private lemma q8Mat_2 : q8Mat 2 = !![Complex.I, 0; 0, -Complex.I] := rfl
private lemma q8Mat_4 : q8Mat 4 = !![0, 1; -1, 0] := rfl

private lemma q8_one : ∃ e : Fin 8, q8Mat e = 1 :=
  ⟨0, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Mat_0]⟩

private def q8Base (r : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match r.val with
  | 0 => !![1, 0; 0, 1]
  | 1 => !![Complex.I, 0; 0, -Complex.I]
  | 2 => !![0, 1; -1, 0]
  | _ => !![0, Complex.I; Complex.I, 0]

private lemma q8Mat_eq_sign_base (k : Fin 8) :
    ∃ (s : Bool) (r : Fin 4), q8Mat k = (if s then (-1 : ℂ) else 1) • q8Base r := by
  fin_cases k
  · exact ⟨false, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Mat, q8Base]⟩
  · exact ⟨true, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Mat, q8Base]⟩
  · exact ⟨false, 1, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Mat, q8Base]⟩
  · exact ⟨true, 1, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Mat, q8Base]⟩
  · exact ⟨false, 2, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Mat, q8Base]⟩
  · exact ⟨true, 2, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Mat, q8Base]⟩
  · exact ⟨false, 3, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Mat, q8Base]⟩
  · exact ⟨true, 3, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Mat, q8Base]⟩

private lemma sign_base_eq_q8Mat (s : Bool) (r : Fin 4) :
    ∃ k : Fin 8, (if s then (-1 : ℂ) else 1) • q8Base r = q8Mat k := by
  cases s <;> fin_cases r
  · exact ⟨0, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Mat, q8Base]⟩
  · exact ⟨2, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Mat, q8Base]⟩
  · exact ⟨4, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Mat, q8Base]⟩
  · exact ⟨6, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Mat, q8Base]⟩
  · exact ⟨1, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Mat, q8Base]⟩
  · exact ⟨3, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Mat, q8Base]⟩
  · exact ⟨5, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Mat, q8Base]⟩
  · exact ⟨7, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Mat, q8Base]⟩

private lemma q8Base_mul (r₁ r₂ : Fin 4) :
    ∃ (s : Bool) (r₃ : Fin 4), q8Base r₁ * q8Base r₂ = (if s then (-1 : ℂ) else 1) • q8Base r₃ := by
  fin_cases r₁ <;> fin_cases r₂
  · exact ⟨false, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Base, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨false, 1, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Base, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨false, 2, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Base, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨false, 3, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Base, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨false, 1, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Base, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨true, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Base, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]⟩
  · exact ⟨false, 3, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Base, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨true, 2, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Base, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]⟩
  · exact ⟨false, 2, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Base, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨true, 3, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Base, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨true, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Base, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨false, 1, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Base, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨false, 3, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Base, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨false, 2, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Base, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]⟩
  · exact ⟨true, 1, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Base, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨true, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp [q8Base, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]⟩

private lemma q8_mul : ∀ a b : Fin 8, ∃ c : Fin 8, q8Mat a * q8Mat b = q8Mat c := by
  intro a b
  rcases q8Mat_eq_sign_base a with ⟨s₁, r₁, ha⟩
  rcases q8Mat_eq_sign_base b with ⟨s₂, r₂, hb⟩
  rcases q8Base_mul r₁ r₂ with ⟨s₃, r₃, hmul⟩
  rcases sign_base_eq_q8Mat (xor (xor s₁ s₂) s₃) r₃ with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  rw [ha, hb, Matrix.smul_mul, Matrix.mul_smul, hmul, smul_smul, smul_smul, ← hc]
  cases s₁ <;> cases s₂ <;> cases s₃ <;> simp

private def q8InvIdx (a : Fin 8) : Fin 8 :=
  match a.val with
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 7 | _ => 6

private lemma q8_inv : ∀ a : Fin 8, ∃ b : Fin 8, q8Mat a * q8Mat b = 1 ∧ q8Mat b * q8Mat a = 1 := by
  intro a
  refine ⟨q8InvIdx a, ?_⟩
  fin_cases a <;>
    (constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [q8Mat, q8InvIdx, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I])

private lemma q8_irrep : IsIrrep q8Mat := by
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ w ∈ W, w ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hbot
      ext w
      simp only [Submodule.mem_bot]
      exact ⟨hall w, fun hw => hw ▸ W.zero_mem⟩
    rcases hex with ⟨w, hwW, hw0⟩
    have hq2 : (q8Mat 2).mulVec w ∈ W := hW 2 w hwW
    have hq2_eq : (q8Mat 2).mulVec w = ![Complex.I * w 0, -(Complex.I * w 1)] := by
      ext i; fin_cases i <;> simp [q8Mat_2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hproj0 : (![w 0, 0] : Fin 2 → ℂ) ∈ W := by
      have hcomb : (1 / 2 : ℂ) • (w + (-Complex.I) • (q8Mat 2).mulVec w) ∈ W :=
        W.smul_mem _ (W.add_mem hwW (W.smul_mem _ hq2))
      have heq : (1 / 2 : ℂ) • (w + (-Complex.I) • (q8Mat 2).mulVec w) = ![w 0, 0] := by
        rw [hq2_eq]
        ext i
        fin_cases i
        · change (1 / 2 : ℂ) * (w 0 + -Complex.I * (Complex.I * w 0)) = w 0
          calc (1 / 2 : ℂ) * (w 0 + -Complex.I * (Complex.I * w 0))
              = (1 / 2 : ℂ) * (w 0 - (Complex.I * Complex.I) * w 0) := by ring
            _ = w 0 := by rw [Complex.I_mul_I]; ring
        · change (1 / 2 : ℂ) * (w 1 + -Complex.I * -(Complex.I * w 1)) = 0
          calc (1 / 2 : ℂ) * (w 1 + -Complex.I * -(Complex.I * w 1))
              = (1 / 2 : ℂ) * (w 1 + (Complex.I * Complex.I) * w 1) := by ring
            _ = 0 := by rw [Complex.I_mul_I]; ring
      rwa [heq] at hcomb
    have hproj1 : (![0, w 1] : Fin 2 → ℂ) ∈ W := by
      have hcomb : (1 / 2 : ℂ) • (w + Complex.I • (q8Mat 2).mulVec w) ∈ W :=
        W.smul_mem _ (W.add_mem hwW (W.smul_mem _ hq2))
      have heq : (1 / 2 : ℂ) • (w + Complex.I • (q8Mat 2).mulVec w) = ![0, w 1] := by
        rw [hq2_eq]
        ext i
        fin_cases i
        · change (1 / 2 : ℂ) * (w 0 + Complex.I * (Complex.I * w 0)) = 0
          calc (1 / 2 : ℂ) * (w 0 + Complex.I * (Complex.I * w 0))
              = (1 / 2 : ℂ) * (w 0 + (Complex.I * Complex.I) * w 0) := by ring
            _ = 0 := by rw [Complex.I_mul_I]; ring
        · change (1 / 2 : ℂ) * (w 1 + Complex.I * -(Complex.I * w 1)) = w 1
          calc (1 / 2 : ℂ) * (w 1 + Complex.I * -(Complex.I * w 1))
              = (1 / 2 : ℂ) * (w 1 - (Complex.I * Complex.I) * w 1) := by ring
            _ = w 1 := by rw [Complex.I_mul_I]; ring
      rwa [heq] at hcomb
    have he01 : (![1, 0] : Fin 2 → ℂ) ∈ W ∧ (![0, 1] : Fin 2 → ℂ) ∈ W := by
      by_cases hw0' : w 0 ≠ 0
      · have he0 : (![1, 0] : Fin 2 → ℂ) ∈ W := by
          have hs := W.smul_mem (w 0)⁻¹ hproj0
          have heq : (w 0)⁻¹ • (![w 0, 0] : Fin 2 → ℂ) = ![1, 0] := by
            ext i; fin_cases i <;> simp [inv_mul_cancel₀ hw0']
          rwa [heq] at hs
        have he1 : (![0, 1] : Fin 2 → ℂ) ∈ W := by
          have hs := W.smul_mem (-1 : ℂ) (hW 4 _ he0)
          have heq : (-1 : ℂ) • (q8Mat 4).mulVec ![1, 0] = ![0, 1] := by
            ext i; fin_cases i <;> simp [q8Mat_4]
          rwa [heq] at hs
        exact ⟨he0, he1⟩
      · push Not at hw0'
        have hw1' : w 1 ≠ 0 := by
          intro h1
          apply hw0
          ext i; fin_cases i <;> assumption
        have he1 : (![0, 1] : Fin 2 → ℂ) ∈ W := by
          have hs := W.smul_mem (w 1)⁻¹ hproj1
          have heq : (w 1)⁻¹ • (![0, w 1] : Fin 2 → ℂ) = ![0, 1] := by
            ext i; fin_cases i <;> simp [inv_mul_cancel₀ hw1']
          rwa [heq] at hs
        have he0 : (![1, 0] : Fin 2 → ℂ) ∈ W := by
          have hs := hW 4 _ he1
          have heq : (q8Mat 4).mulVec ![0, 1] = ![1, 0] := by
            ext i; fin_cases i <;> simp [q8Mat_4]
          rwa [heq] at hs
        exact ⟨he0, he1⟩
    rw [eq_top_iff]
    intro u _
    have hu : u = u 0 • (![1, 0] : Fin 2 → ℂ) + u 1 • (![0, 1] : Fin 2 → ℂ) := by
      ext i; fin_cases i <;> simp
    rw [hu]
    exact W.add_mem (W.smul_mem _ he01.1) (W.smul_mem _ he01.2)

private lemma linearForm2_ne_zero (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0) :
    MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C b * MvPolynomial.X (1 : Fin 2) ≠ 0 := by
  intro h
  rcases hab with ha | hb
  · have h0 := congr_arg (MvPolynomial.eval ![1, 0]) h
    simp at h0
    exact ha h0
  · have h1 := congr_arg (MvPolynomial.eval ![0, 1]) h
    simp at h1
    exact hb h1

private lemma part2 :
    IsIrrep q8Mat ∧
    ∀ v : Fin 2 → ℂ, v ≠ 0 →
      tangentSpaceAtZero (scaledOrbit q8Mat v) = Set.univ ∧
      ∃ f ∈ vanishingIdeal (scaledOrbit q8Mat v), f ≠ 0 := by
  refine ⟨q8_irrep, fun v hv => ?_⟩
  have hT := ((part1 2 (Fin 8) q8Mat q8_one q8_mul q8_inv q8_irrep v).2.2.2 hv).1
  refine ⟨hT, ?_⟩
  let f1 : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C (v 1) * MvPolynomial.X 0 + MvPolynomial.C (-v 0) * MvPolynomial.X 1
  let f2 : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C (v 1) * MvPolynomial.X 0 + MvPolynomial.C (v 0) * MvPolynomial.X 1
  let f3 : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C (v 0) * MvPolynomial.X 0 + MvPolynomial.C (v 1) * MvPolynomial.X 1
  let f4 : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C (v 0) * MvPolynomial.X 0 + MvPolynomial.C (-v 1) * MvPolynomial.X 1
  refine ⟨f1 * f2 * f3 * f4, ?_, ?_⟩
  · rintro x ⟨c, k, _, rfl⟩
    simp only [f1, f2, f3, f4, map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.smul_apply, smul_eq_mul]
    fin_cases k <;>
      (simp only [q8Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; ring)
  · have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv
      ext i; fin_cases i <;> [exact hall.1; exact hall.2]
    have hf1 : f1 ≠ 0 := linearForm2_ne_zero _ _ (by
      rcases hv' with h0 | h1; exact Or.inr (neg_ne_zero.mpr h0); exact Or.inl h1)
    have hf2 : f2 ≠ 0 := linearForm2_ne_zero _ _ hv'.symm
    have hf3 : f3 ≠ 0 := linearForm2_ne_zero _ _ hv'
    have hf4 : f4 ≠ 0 := linearForm2_ne_zero _ _ (by
      rcases hv' with h0 | h1; exact Or.inl h0; exact Or.inr (neg_ne_zero.mpr h1))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hf1 hf2) hf3) hf4

/-! ### Section 3: Part 3 — Adjoint representation `sl_3(ℂ)` of `SL_3(ℂ)` -/

/-- Explicit $3 \times 3$ matrix trace (avoids importing `Matrix.Trace`). -/
private def tr3 (M : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  M 0 0 + M 1 1 + M 2 2

private lemma tr3_add (A B : Matrix (Fin 3) (Fin 3) ℂ) : tr3 (A + B) = tr3 A + tr3 B := by
  simp only [tr3, Matrix.add_apply]; ring

private lemma tr3_sub (A B : Matrix (Fin 3) (Fin 3) ℂ) : tr3 (A - B) = tr3 A - tr3 B := by
  simp only [tr3, Matrix.sub_apply]; ring

private lemma tr3_smul (c : ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) : tr3 (c • A) = c * tr3 A := by
  simp only [tr3, Matrix.smul_apply, smul_eq_mul]; ring

private lemma tr3_zero : tr3 0 = 0 := by simp [tr3]

private lemma tr3_one : tr3 1 = 3 := by simp [tr3]; norm_num

private lemma tr3_mul_comm (A B : Matrix (Fin 3) (Fin 3) ℂ) : tr3 (A * B) = tr3 (B * A) := by
  simp only [tr3, Matrix.mul_apply, Fin.sum_univ_three]; ring

private lemma sl3Mat_trace (x : Fin 8 → ℂ) : tr3 (sl3Mat x) = 0 := by
  simp [tr3, sl3Mat]

private lemma sl3Coords_sl3Mat (x : Fin 8 → ℂ) : sl3Coords (sl3Mat x) = x := by
  ext i
  fin_cases i <;> rfl

private lemma sl3Mat_sl3Coords (M : Matrix (Fin 3) (Fin 3) ℂ) (htr : tr3 M = 0) :
    sl3Mat (sl3Coords M) = M := by
  have h22 : -(M 0 0 + M 1 1) = M 2 2 := by
    simp only [tr3] at htr
    calc -(M 0 0 + M 1 1) = M 2 2 - (M 0 0 + M 1 1 + M 2 2) := by ring
      _ = M 2 2 := by rw [htr, sub_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl3Mat, sl3Coords, h22]

private lemma sl3Mat_add (x y : Fin 8 → ℂ) : sl3Mat (x + y) = sl3Mat x + sl3Mat y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl3Mat]; ring

private lemma sl3Mat_smul (c : ℂ) (x : Fin 8 → ℂ) : sl3Mat (c • x) = c • sl3Mat x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl3Mat]; ring

private lemma sl3Mat_zero : sl3Mat 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl3Mat]

private lemma sl3Mat_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 8 → ℂ) :
    sl3Mat (∑ k ∈ s, f k) = ∑ k ∈ s, sl3Mat (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sl3Mat_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, sl3Mat_add, ih, Finset.sum_insert ha]

private lemma sl3Coords_add (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    sl3Coords (A + B) = sl3Coords A + sl3Coords B := by
  ext i; fin_cases i <;> simp [sl3Coords]

private lemma sl3Coords_smul (c : ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    sl3Coords (c • A) = c • sl3Coords A := by
  ext i; fin_cases i <;> simp [sl3Coords]

private lemma sl3Coords_zero : sl3Coords 0 = 0 := by
  ext i; fin_cases i <;> simp [sl3Coords]

private lemma sl3Coords_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin 3) (Fin 3) ℂ) :
    sl3Coords (∑ k ∈ s, f k) = ∑ k ∈ s, sl3Coords (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sl3Coords_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, sl3Coords_add, ih, Finset.sum_insert ha]

private lemma sl3AdMat_mulVec (g : SL3) (x : Fin 8 → ℂ) :
    (sl3AdMat g).mulVec x = sl3Coords (g.1.1 * sl3Mat x * g.1.2) := by
  have hx : x = ∑ j : Fin 8, x j • Pi.single j (1 : ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hM : sl3Mat x = ∑ j : Fin 8, x j • sl3Mat (Pi.single j 1) := by
    conv_lhs => rw [hx]
    rw [sl3Mat_sum]
    refine Finset.sum_congr rfl (fun j _ => sl3Mat_smul _ _)
  rw [hM, Matrix.mul_sum, Matrix.sum_mul, sl3Coords_sum]
  ext i
  simp only [Matrix.mulVec, dotProduct, sl3AdMat, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.mul_smul, Matrix.smul_mul, sl3Coords_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma trace_conj_sl3 (g : SL3) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    tr3 (g.1.1 * M * g.1.2) = tr3 M := by
  rw [tr3_mul_comm, ← Matrix.mul_assoc, g.2.2.2, Matrix.one_mul]

private lemma sl3Mat_sl3AdMat_mulVec (g : SL3) (x : Fin 8 → ℂ) :
    sl3Mat ((sl3AdMat g).mulVec x) = g.1.1 * sl3Mat x * g.1.2 := by
  rw [sl3AdMat_mulVec, sl3Mat_sl3Coords]
  rw [trace_conj_sl3, sl3Mat_trace]

private lemma sl3Ad_one : ∃ e : SL3, sl3AdMat e = 1 := by
  refine ⟨⟨(1, 1), Matrix.det_one, Matrix.mul_one 1, Matrix.one_mul 1⟩, ?_⟩
  ext i j
  simp only [sl3AdMat, Matrix.one_mul, Matrix.mul_one, sl3Coords_sl3Mat]
  by_cases hij : i = j
  · subst hij; simp [Pi.single_eq_same]
  · simp [Pi.single_eq_of_ne hij, Matrix.one_apply_ne hij]

private lemma sl3Ad_mul : ∀ g₁ g₂ : SL3, ∃ g₃ : SL3, sl3AdMat g₁ * sl3AdMat g₂ = sl3AdMat g₃ := by
  intro g₁ g₂
  have hdet : (g₁.1.1 * g₂.1.1).det = 1 := by
    rw [Matrix.det_mul, g₁.2.1, g₂.2.1, mul_one]
  have h12 : (g₁.1.1 * g₂.1.1) * (g₂.1.2 * g₁.1.2) = 1 := by
    calc (g₁.1.1 * g₂.1.1) * (g₂.1.2 * g₁.1.2)
        = g₁.1.1 * ((g₂.1.1 * g₂.1.2) * g₁.1.2) := by simp [Matrix.mul_assoc]
      _ = g₁.1.1 * g₁.1.2 := by rw [g₂.2.2.1, Matrix.one_mul]
      _ = 1 := g₁.2.2.1
  have h21 : (g₂.1.2 * g₁.1.2) * (g₁.1.1 * g₂.1.1) = 1 := by
    calc (g₂.1.2 * g₁.1.2) * (g₁.1.1 * g₂.1.1)
        = g₂.1.2 * ((g₁.1.2 * g₁.1.1) * g₂.1.1) := by simp [Matrix.mul_assoc]
      _ = g₂.1.2 * g₂.1.1 := by rw [g₁.2.2.2, Matrix.one_mul]
      _ = 1 := g₂.2.2.2
  let g₃ : SL3 := ⟨(g₁.1.1 * g₂.1.1, g₂.1.2 * g₁.1.2), hdet, h12, h21⟩
  refine ⟨g₃, ?_⟩
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, sl3AdMat_mulVec, sl3AdMat_mulVec, sl3Mat_sl3Coords,
    sl3AdMat_mulVec]
  · congr 1
    simp [g₃, Matrix.mul_assoc]
  · rw [trace_conj_sl3, sl3Mat_trace]

private lemma sl3Ad_inv : ∀ g : SL3, ∃ g' : SL3,
    sl3AdMat g * sl3AdMat g' = 1 ∧ sl3AdMat g' * sl3AdMat g = 1 := by
  intro g
  have hdet' : g.1.2.det = 1 := by
    have hmul : g.1.1.det * g.1.2.det = 1 := by
      rw [← Matrix.det_mul, g.2.2.1, Matrix.det_one]
    rw [g.2.1, one_mul] at hmul
    exact hmul
  let g' : SL3 := ⟨(g.1.2, g.1.1), hdet', g.2.2.2, g.2.2.1⟩
  refine ⟨g', ?_, ?_⟩
  · apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, sl3AdMat_mulVec, sl3AdMat_mulVec, sl3Mat_sl3Coords,
      Matrix.one_mulVec]
    · have h1 : g.1.1 * (g.1.2 * sl3Mat (Pi.single j 1) * g.1.1) * g.1.2 =
          sl3Mat (Pi.single j 1) := by
        calc g.1.1 * (g.1.2 * sl3Mat (Pi.single j 1) * g.1.1) * g.1.2
            = (g.1.1 * g.1.2) * sl3Mat (Pi.single j 1) * (g.1.1 * g.1.2) := by
              simp [Matrix.mul_assoc]
          _ = sl3Mat (Pi.single j 1) := by rw [g.2.2.1, Matrix.one_mul, Matrix.mul_one]
      rw [h1, sl3Coords_sl3Mat]
    · rw [trace_conj_sl3 g', sl3Mat_trace]
  · apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, sl3AdMat_mulVec, sl3AdMat_mulVec, sl3Mat_sl3Coords,
      Matrix.one_mulVec]
    · have h1 : g.1.2 * (g.1.1 * sl3Mat (Pi.single j 1) * g.1.2) * g.1.1 =
          sl3Mat (Pi.single j 1) := by
        calc g.1.2 * (g.1.1 * sl3Mat (Pi.single j 1) * g.1.2) * g.1.1
            = (g.1.2 * g.1.1) * sl3Mat (Pi.single j 1) * (g.1.2 * g.1.1) := by
              simp [Matrix.mul_assoc]
          _ = sl3Mat (Pi.single j 1) := by rw [g.2.2.2, Matrix.one_mul, Matrix.mul_one]
      rw [h1, sl3Coords_sl3Mat]
    · rw [trace_conj_sl3 g, sl3Mat_trace]

/-- Six explicit elementary unipotent matrices $I + t E_{ab} \in \mathrm{SL}_3(\mathbb{C})$. -/
private def e01SL3 (t : ℂ) : SL3 :=
  ⟨(!![1, t, 0; 0, 1, 0; 0, 0, 1], !![1, -t, 0; 0, 1, 0; 0, 0, 1]),
   by simp [Matrix.det_fin_three],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

private def e10SL3 (t : ℂ) : SL3 :=
  ⟨(!![1, 0, 0; t, 1, 0; 0, 0, 1], !![1, 0, 0; -t, 1, 0; 0, 0, 1]),
   by simp [Matrix.det_fin_three],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

private def e02SL3 (t : ℂ) : SL3 :=
  ⟨(!![1, 0, t; 0, 1, 0; 0, 0, 1], !![1, 0, -t; 0, 1, 0; 0, 0, 1]),
   by simp [Matrix.det_fin_three],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

private def e20SL3 (t : ℂ) : SL3 :=
  ⟨(!![1, 0, 0; 0, 1, 0; t, 0, 1], !![1, 0, 0; 0, 1, 0; -t, 0, 1]),
   by simp [Matrix.det_fin_three],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

private def e12SL3 (t : ℂ) : SL3 :=
  ⟨(!![1, 0, 0; 0, 1, t; 0, 0, 1], !![1, 0, 0; 0, 1, -t; 0, 0, 1]),
   by simp [Matrix.det_fin_three],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

private def e21SL3 (t : ℂ) : SL3 :=
  ⟨(!![1, 0, 0; 0, 1, 0; 0, t, 1], !![1, 0, 0; 0, 1, 0; 0, -t, 1]),
   by simp [Matrix.det_fin_three],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

/-- Cyclic permutation matrix in $\mathrm{SL}_3(\mathbb{C})$ sending $0 \to 1 \to 2 \to 0$. -/
private def cycSL3 : SL3 :=
  ⟨(!![0, 0, 1; 1, 0, 0; 0, 1, 0], !![0, 1, 0; 0, 0, 1; 1, 0, 0]),
   by simp [Matrix.det_fin_three],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

/-- Signed transposition matrix in $\mathrm{SL}_3(\mathbb{C})$ swapping $0 \leftrightarrow 1$ with sign $-1$ on $2$. -/
private def swap01SL3 : SL3 :=
  ⟨(!![0, 1, 0; 1, 0, 0; 0, 0, -1], !![0, 1, 0; 1, 0, 0; 0, 0, -1]),
   by simp [Matrix.det_fin_three],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

private lemma sl3_extract_e01 (x : Fin 8 → ℂ) :
    (sl3AdMat (e01SL3 1)).mulVec x + (sl3AdMat (e01SL3 (-1))).mulVec x - (2 : ℂ) • x =
      (-2 * x 4) • Pi.single (2 : Fin 8) (1 : ℂ) := by
  rw [sl3AdMat_mulVec, sl3AdMat_mulVec]
  ext i; fin_cases i <;>
    (simp [e01SL3, sl3Coords, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three]; ring)

private lemma sl3_extract_e10 (x : Fin 8 → ℂ) :
    (sl3AdMat (e10SL3 1)).mulVec x + (sl3AdMat (e10SL3 (-1))).mulVec x - (2 : ℂ) • x =
      (-2 * x 2) • Pi.single (4 : Fin 8) (1 : ℂ) := by
  rw [sl3AdMat_mulVec, sl3AdMat_mulVec]
  ext i; fin_cases i <;>
    (simp [e10SL3, sl3Coords, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three]; ring)

private lemma sl3_extract_e02 (x : Fin 8 → ℂ) :
    (sl3AdMat (e02SL3 1)).mulVec x + (sl3AdMat (e02SL3 (-1))).mulVec x - (2 : ℂ) • x =
      (-2 * x 6) • Pi.single (3 : Fin 8) (1 : ℂ) := by
  rw [sl3AdMat_mulVec, sl3AdMat_mulVec]
  ext i; fin_cases i <;>
    (simp [e02SL3, sl3Coords, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three]; ring)

private lemma sl3_extract_e20 (x : Fin 8 → ℂ) :
    (sl3AdMat (e20SL3 1)).mulVec x + (sl3AdMat (e20SL3 (-1))).mulVec x - (2 : ℂ) • x =
      (-2 * x 3) • Pi.single (6 : Fin 8) (1 : ℂ) := by
  rw [sl3AdMat_mulVec, sl3AdMat_mulVec]
  ext i; fin_cases i <;>
    (simp [e20SL3, sl3Coords, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three]; ring)

private lemma sl3_extract_e12 (x : Fin 8 → ℂ) :
    (sl3AdMat (e12SL3 1)).mulVec x + (sl3AdMat (e12SL3 (-1))).mulVec x - (2 : ℂ) • x =
      (-2 * x 7) • Pi.single (5 : Fin 8) (1 : ℂ) := by
  rw [sl3AdMat_mulVec, sl3AdMat_mulVec]
  ext i; fin_cases i <;>
    (simp [e12SL3, sl3Coords, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three]; ring)

private lemma sl3_extract_e21 (x : Fin 8 → ℂ) :
    (sl3AdMat (e21SL3 1)).mulVec x + (sl3AdMat (e21SL3 (-1))).mulVec x - (2 : ℂ) • x =
      (-2 * x 5) • Pi.single (7 : Fin 8) (1 : ℂ) := by
  rw [sl3AdMat_mulVec, sl3AdMat_mulVec]
  ext i; fin_cases i <;>
    (simp [e21SL3, sl3Coords, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three]; ring)

private lemma sl3Ad_cyc_e2 : (sl3AdMat cycSL3).mulVec (Pi.single 2 1) = Pi.single 5 1 := by
  rw [sl3AdMat_mulVec]
  ext i; fin_cases i <;>
    simp [cycSL3, sl3Coords, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three]

private lemma sl3Ad_cyc_e5 : (sl3AdMat cycSL3).mulVec (Pi.single 5 1) = Pi.single 6 1 := by
  rw [sl3AdMat_mulVec]
  ext i; fin_cases i <;>
    simp [cycSL3, sl3Coords, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three]

private lemma sl3Ad_cyc_e6 : (sl3AdMat cycSL3).mulVec (Pi.single 6 1) = Pi.single 2 1 := by
  rw [sl3AdMat_mulVec]
  ext i; fin_cases i <;>
    simp [cycSL3, sl3Coords, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three]

private lemma sl3Ad_swap_e2 : (sl3AdMat swap01SL3).mulVec (Pi.single 2 1) = Pi.single 4 1 := by
  rw [sl3AdMat_mulVec]
  ext i; fin_cases i <;>
    simp [swap01SL3, sl3Coords, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three]

private lemma sl3Ad_swap_e4 : (sl3AdMat swap01SL3).mulVec (Pi.single 4 1) = Pi.single 2 1 := by
  rw [sl3AdMat_mulVec]
  ext i; fin_cases i <;>
    simp [swap01SL3, sl3Coords, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three]

private lemma sl3Ad_cyc_e4 : (sl3AdMat cycSL3).mulVec (Pi.single 4 1) = Pi.single 7 1 := by
  rw [sl3AdMat_mulVec]
  ext i; fin_cases i <;>
    simp [cycSL3, sl3Coords, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three]

private lemma sl3Ad_cyc_e7 : (sl3AdMat cycSL3).mulVec (Pi.single 7 1) = Pi.single 3 1 := by
  rw [sl3AdMat_mulVec]
  ext i; fin_cases i <;>
    simp [cycSL3, sl3Coords, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three]

private lemma sl3Ad_cyc_e3 : (sl3AdMat cycSL3).mulVec (Pi.single 3 1) = Pi.single 4 1 := by
  rw [sl3AdMat_mulVec]
  ext i; fin_cases i <;>
    simp [cycSL3, sl3Coords, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three]

private lemma sl3Ad_e10_e2 :
    (sl3AdMat (e10SL3 1)).mulVec (Pi.single 2 1) - Pi.single 2 1 + Pi.single 4 1 =
      -Pi.single (0 : Fin 8) (1 : ℂ) + Pi.single (1 : Fin 8) (1 : ℂ) := by
  rw [sl3AdMat_mulVec]
  ext i; fin_cases i <;>
    simp [e10SL3, sl3Coords, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.vecHead, Matrix.vecTail]

private lemma sl3Ad_e20_e3 :
    (sl3AdMat (e20SL3 1)).mulVec (Pi.single 3 1) - Pi.single 3 1 + Pi.single 6 1 =
      -Pi.single (0 : Fin 8) (1 : ℂ) := by
  rw [sl3AdMat_mulVec]
  ext i; fin_cases i <;>
    simp [e20SL3, sl3Coords, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.vecHead, Matrix.vecTail]

private lemma sl3_irrep : IsIrrep sl3AdMat := by
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ x ∈ W, x ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hbot
      ext x
      simp only [Submodule.mem_bot]
      exact ⟨hall x, fun hx => hx ▸ W.zero_mem⟩
    rcases hex with ⟨x, hxW, hx0⟩
    have hfrom_e2 : Pi.single (2 : Fin 8) (1 : ℂ) ∈ W → W = ⊤ := by
      intro he2
      have he5 : Pi.single (5 : Fin 8) (1 : ℂ) ∈ W := by
        have h := hW cycSL3 _ he2
        rwa [sl3Ad_cyc_e2] at h
      have he6 : Pi.single (6 : Fin 8) (1 : ℂ) ∈ W := by
        have h := hW cycSL3 _ he5
        rwa [sl3Ad_cyc_e5] at h
      have he4 : Pi.single (4 : Fin 8) (1 : ℂ) ∈ W := by
        have h := hW swap01SL3 _ he2
        rwa [sl3Ad_swap_e2] at h
      have he7 : Pi.single (7 : Fin 8) (1 : ℂ) ∈ W := by
        have h := hW cycSL3 _ he4
        rwa [sl3Ad_cyc_e4] at h
      have he3 : Pi.single (3 : Fin 8) (1 : ℂ) ∈ W := by
        have h := hW cycSL3 _ he7
        rwa [sl3Ad_cyc_e7] at h
      have hdiag1 : (sl3AdMat (e10SL3 1)).mulVec (Pi.single 2 1) -
          Pi.single 2 1 + Pi.single 4 1 ∈ W :=
        W.add_mem (W.sub_mem (hW _ _ he2) he2) he4
      rw [sl3Ad_e10_e2] at hdiag1
      have hdiag2 : (sl3AdMat (e20SL3 1)).mulVec (Pi.single 3 1) -
          Pi.single 3 1 + Pi.single 6 1 ∈ W :=
        W.add_mem (W.sub_mem (hW _ _ he3) he3) he6
      rw [sl3Ad_e20_e3] at hdiag2
      have he0 : Pi.single (0 : Fin 8) (1 : ℂ) ∈ W := by
        have h := W.neg_mem hdiag2
        rwa [neg_neg] at h
      have he1 : Pi.single (1 : Fin 8) (1 : ℂ) ∈ W := by
        have h := W.add_mem hdiag1 he0
        have heq : (-Pi.single (0 : Fin 8) (1 : ℂ) + Pi.single (1 : Fin 8) (1 : ℂ) +
            Pi.single (0 : Fin 8) (1 : ℂ) : Fin 8 → ℂ) = Pi.single (1 : Fin 8) (1 : ℂ) := by abel
        rwa [heq] at h
      have hall_e : ∀ j : Fin 8, Pi.single j (1 : ℂ) ∈ W := by
        intro j; fin_cases j
        · exact he0
        · exact he1
        · exact he2
        · exact he3
        · exact he4
        · exact he5
        · exact he6
        · exact he7
      rw [eq_top_iff]
      intro u _
      have hu : u = ∑ j : Fin 8, u j • Pi.single j (1 : ℂ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hu]
      exact W.sum_mem (fun j _ => W.smul_mem _ (hall_e j))
    have hfrom_off : ∀ k : Fin 8, k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 →
        Pi.single k (1 : ℂ) ∈ W → W = ⊤ := by
      intro k hk hek
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hfrom_e2 hek
      · apply hfrom_e2
        have h1 : Pi.single (4 : Fin 8) (1 : ℂ) ∈ W := by
          have h := hW cycSL3 _ hek; rwa [sl3Ad_cyc_e3] at h
        have h2 := hW swap01SL3 _ h1
        rwa [sl3Ad_swap_e4] at h2
      · apply hfrom_e2
        have h := hW swap01SL3 _ hek
        rwa [sl3Ad_swap_e4] at h
      · apply hfrom_e2
        have h1 : Pi.single (6 : Fin 8) (1 : ℂ) ∈ W := by
          have h := hW cycSL3 _ hek; rwa [sl3Ad_cyc_e5] at h
        have h2 := hW cycSL3 _ h1
        rwa [sl3Ad_cyc_e6] at h2
      · apply hfrom_e2
        have h := hW cycSL3 _ hek
        rwa [sl3Ad_cyc_e6] at h
      · apply hfrom_e2
        have h1 : Pi.single (3 : Fin 8) (1 : ℂ) ∈ W := by
          have h := hW cycSL3 _ hek; rwa [sl3Ad_cyc_e7] at h
        have h2 : Pi.single (4 : Fin 8) (1 : ℂ) ∈ W := by
          have h := hW cycSL3 _ h1; rwa [sl3Ad_cyc_e3] at h
        have h3 := hW swap01SL3 _ h2
        rwa [sl3Ad_swap_e4] at h3
    have hsmul_cancel : ∀ (c : ℂ) (k : Fin 8), c ≠ 0 → c • Pi.single k (1 : ℂ) ∈ W →
        Pi.single k (1 : ℂ) ∈ W := by
      intro c k hc hmem
      have h := W.smul_mem c⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h
    by_cases h4 : x 4 ≠ 0
    · apply hfrom_off 2 (Or.inl rfl)
      apply hsmul_cancel (-2 * x 4) 2 (mul_ne_zero (by norm_num) h4)
      rw [← sl3_extract_e01 x]
      exact W.sub_mem (W.add_mem (hW _ x hxW) (hW _ x hxW)) (W.smul_mem 2 hxW)
    · by_cases h2 : x 2 ≠ 0
      · apply hfrom_off 4 (Or.inr (Or.inr (Or.inl rfl)))
        apply hsmul_cancel (-2 * x 2) 4 (mul_ne_zero (by norm_num) h2)
        rw [← sl3_extract_e10 x]
        exact W.sub_mem (W.add_mem (hW _ x hxW) (hW _ x hxW)) (W.smul_mem 2 hxW)
      · by_cases h6 : x 6 ≠ 0
        · apply hfrom_off 3 (Or.inr (Or.inl rfl))
          apply hsmul_cancel (-2 * x 6) 3 (mul_ne_zero (by norm_num) h6)
          rw [← sl3_extract_e02 x]
          exact W.sub_mem (W.add_mem (hW _ x hxW) (hW _ x hxW)) (W.smul_mem 2 hxW)
        · by_cases h3 : x 3 ≠ 0
          · apply hfrom_off 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            apply hsmul_cancel (-2 * x 3) 6 (mul_ne_zero (by norm_num) h3)
            rw [← sl3_extract_e20 x]
            exact W.sub_mem (W.add_mem (hW _ x hxW) (hW _ x hxW)) (W.smul_mem 2 hxW)
          · by_cases h7 : x 7 ≠ 0
            · apply hfrom_off 5 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              apply hsmul_cancel (-2 * x 7) 5 (mul_ne_zero (by norm_num) h7)
              rw [← sl3_extract_e12 x]
              exact W.sub_mem (W.add_mem (hW _ x hxW) (hW _ x hxW)) (W.smul_mem 2 hxW)
            · by_cases h5 : x 5 ≠ 0
              · apply hfrom_off 7 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
                apply hsmul_cancel (-2 * x 5) 7 (mul_ne_zero (by norm_num) h5)
                rw [← sl3_extract_e21 x]
                exact W.sub_mem (W.add_mem (hW _ x hxW) (hW _ x hxW)) (W.smul_mem 2 hxW)
              · push Not at h2 h3 h4 h5 h6 h7
                by_cases hd01 : x 1 - x 0 ≠ 0
                · apply hfrom_off 2 (Or.inl rfl)
                  apply hsmul_cancel (x 1 - x 0) 2 hd01
                  have heq : (sl3AdMat (e01SL3 1)).mulVec x - x =
                      (x 1 - x 0) • Pi.single (2 : Fin 8) (1 : ℂ) := by
                    rw [sl3AdMat_mulVec]
                    ext i; fin_cases i <;>
                      (simp [e01SL3, sl3Coords, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three,
                        h2, h3, h4, h5, h6, h7]; try ring)
                  rw [← heq]
                  exact W.sub_mem (hW (e01SL3 1) x hxW) hxW
                · push Not at hd01
                  have hx01 : x 1 = x 0 := sub_eq_zero.mp hd01
                  have hx0_ne : x 0 ≠ 0 := by
                    intro h0
                    apply hx0
                    ext i; fin_cases i
                    · exact h0
                    · exact hx01.trans h0
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact h6
                    · exact h7
                  have hd02 : -(3 : ℂ) * x 0 ≠ 0 := mul_ne_zero (by norm_num) hx0_ne
                  apply hfrom_off 3 (Or.inr (Or.inl rfl))
                  apply hsmul_cancel (-(3 : ℂ) * x 0) 3 hd02
                  have heq : (sl3AdMat (e02SL3 1)).mulVec x - x =
                      (-(3 : ℂ) * x 0) • Pi.single (3 : Fin 8) (1 : ℂ) := by
                    rw [sl3AdMat_mulVec]
                    ext i; fin_cases i <;>
                      (simp [e02SL3, sl3Coords, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three,
                        h2, h3, h4, h5, h6, h7, hx01]; try ring)
                  rw [← heq]
                  exact W.sub_mem (hW (e02SL3 1) x hxW) hxW

/-! #### Centralizer dimension ≥ 2 in `sl_3(ℂ)` -/

/-- Cayley-Hamilton identity for traceless $3 \times 3$ matrices:
$M^3 = \frac{\mathrm{tr}(M^2)}{2} M + \det(M) I$. -/
private lemma sl3_cayley_hamilton (x : Fin 8 → ℂ) :
    let M := sl3Mat x
    M * M * M = (tr3 (M * M) / 2) • M + M.det • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  intro M
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [M, sl3Mat, tr3, Matrix.mul_apply, Matrix.det_fin_three, Fin.sum_univ_three]; ring)

/-- Explicit 2-element basis of $v^\perp \subset \mathbb{C}^3$ for any $v \neq 0$. -/
private lemma exists_two_perp (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    ∃ w₁ w₂ : Fin 3 → ℂ,
      dotProduct w₁ v = 0 ∧ dotProduct w₂ v = 0 ∧
      ∀ a b : ℂ, a • w₁ + b • w₂ = 0 → a = 0 ∧ b = 0 := by
  by_cases h0 : v 0 ≠ 0
  · refine ⟨![-v 1, v 0, 0], ![-v 2, 0, v 0], ?_, ?_, ?_⟩
    · simp [dotProduct, Fin.sum_univ_three]; ring
    · simp [dotProduct, Fin.sum_univ_three]; ring
    · intro a b hab
      have h1 := congr_fun hab 1
      have h2 := congr_fun hab 2
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, mul_zero, add_zero, zero_add] at h1 h2
      exact ⟨(mul_eq_zero.mp h1).resolve_right h0, (mul_eq_zero.mp h2).resolve_right h0⟩
  · push Not at h0
    by_cases h1 : v 1 ≠ 0
    · refine ⟨![1, 0, 0], ![0, -v 2, v 1], ?_, ?_, ?_⟩
      · simp [dotProduct, Fin.sum_univ_three, h0]
      · simp [dotProduct, Fin.sum_univ_three, h0]; ring
      · intro a b hab
        have ha := congr_fun hab 0
        have hb := congr_fun hab 2
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, mul_zero, add_zero, zero_add, mul_one] at ha hb
        exact ⟨ha, (mul_eq_zero.mp hb).resolve_right h1⟩
    · push Not at h1
      have h2 : v 2 ≠ 0 := by
        intro h2
        apply hv
        ext i; fin_cases i <;> assumption
      refine ⟨![1, 0, 0], ![0, 1, 0], ?_, ?_, ?_⟩
      · simp [dotProduct, Fin.sum_univ_three, h0, h1]
      · simp [dotProduct, Fin.sum_univ_three, h0, h1]
      · intro a b hab
        have ha := congr_fun hab 0
        have hb := congr_fun hab 1
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_zero, add_zero, zero_add, mul_one] at ha hb
        exact ⟨ha, hb⟩

/-- Outer product $u w^T$ of two vectors in $\mathbb{C}^3$. -/
private def outer3 (u w : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => u i * w j

private lemma outer3_trace (u w : Fin 3 → ℂ) : tr3 (outer3 u w) = dotProduct w u := by
  simp only [tr3, outer3, dotProduct, Fin.sum_univ_three]
  ring

private lemma sl3_centralizer_dim_ge_two (x : Fin 8 → ℂ) :
    ∃ u₁ u₂ : Fin 8 → ℂ,
      u₁ ∈ sl3Centralizer (sl3Mat x) ∧
      u₂ ∈ sl3Centralizer (sl3Mat x) ∧
      ∀ a b : ℂ, a • u₁ + b • u₂ = 0 → a = 0 ∧ b = 0 := by
  let M := sl3Mat x
  by_cases hx0 : x = 0
  · subst hx0
    refine ⟨Pi.single 0 1, Pi.single 1 1, ?_, ?_, ?_⟩
    · change sl3Mat 0 * _ = _ * sl3Mat 0; rw [sl3Mat_zero, Matrix.zero_mul, Matrix.mul_zero]
    · change sl3Mat 0 * _ = _ * sl3Mat 0; rw [sl3Mat_zero, Matrix.zero_mul, Matrix.mul_zero]
    · intro a b hab
      have h0 := congr_fun hab 0
      have h1 := congr_fun hab 1
      simp at h0 h1
      exact ⟨h0, h1⟩
  · have hM_ne : M ≠ 0 := by
      intro hM0
      apply hx0
      have h1 : sl3Coords M = 0 := by rw [hM0, sl3Coords_zero]
      rwa [sl3Coords_sl3Mat] at h1
    have hx_mem : x ∈ sl3Centralizer M := by
      change M * M = M * M; rfl
    let d : ℂ := tr3 (M * M) / 3
    let N : Matrix (Fin 3) (Fin 3) ℂ := M * M - d • (1 : Matrix (Fin 3) (Fin 3) ℂ)
    have hN_tr : tr3 N = 0 := by
      simp only [N, d, tr3_sub, tr3_smul, tr3_one]
      ring
    let y : Fin 8 → ℂ := sl3Coords N
    have hNy : sl3Mat y = N := sl3Mat_sl3Coords N hN_tr
    have hy_mem : y ∈ sl3Centralizer M := by
      change M * sl3Mat y = sl3Mat y * M
      rw [hNy]
      simp only [N, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    by_cases hdep : ∃ c : ℂ, y = c • x
    · rcases hdep with ⟨c, hc⟩
      have hM2 : M * M = c • M + d • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        have h1 : N = c • M := by rw [← hNy, hc, sl3Mat_smul]
        simp only [N] at h1
        exact eq_add_of_sub_eq h1
      have htrM2 : tr3 (M * M) = 3 * d := by
        simp only [d]; ring
      have hCH := sl3_cayley_hamilton x
      have hM3 : M * M * M = (c ^ 2 + d) • M + (c * d) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        rw [hM2, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, hM2]
        ext i j; simp; ring
      have hcoef : (c ^ 2 - d / 2) • M = (M.det - c * d) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        have hEq : (c ^ 2 + d) • M + (c * d) • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
            (tr3 (M * M) / 2) • M + M.det • (1 : Matrix (Fin 3) (Fin 3) ℂ) :=
          hM3.symm.trans hCH
        rw [htrM2] at hEq
        ext i j
        have hij := congr_fun (congr_fun hEq i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
        apply eq_of_sub_eq_zero
        calc (c ^ 2 - d / 2) * M i j - (M.det - c * d) * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j
            = ((c ^ 2 + d) * M i j + c * d * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j) -
              (3 * d / 2 * M i j + M.det * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j) := by ring
          _ = 0 := sub_eq_zero.mpr hij
      have hdet_eq : M.det - c * d = 0 := by
        have htr := congr_arg tr3 hcoef
        rw [tr3_smul, tr3_smul, sl3Mat_trace, tr3_one, mul_zero] at htr
        have h3 : (M.det - c * d) * 3 = 0 := htr.symm
        exact (mul_eq_zero.mp h3).resolve_right (by norm_num)
      have hd_eq : d = 2 * c ^ 2 := by
        rw [hdet_eq, zero_smul] at hcoef
        have h0 : c ^ 2 - d / 2 = 0 := by
          by_contra hne
          apply hM_ne
          have h1 := congr_arg (fun A => (c ^ 2 - d / 2)⁻¹ • A) hcoef
          simpa [smul_smul, inv_mul_cancel₀ hne] using h1
        apply eq_of_sub_eq_zero
        calc d - 2 * c ^ 2 = -2 * (c ^ 2 - d / 2) := by ring
          _ = 0 := by rw [h0, mul_zero]
      by_cases hc0 : c = 0
      · -- Subcase M^2 = 0 (nilpotent rank-1 matrix)
        have hM2_zero : M * M = 0 := by rw [hM2, hd_eq, hc0]; simp
        have hex_entry : ∃ i₀ j₀ : Fin 3, M i₀ j₀ ≠ 0 := by
          by_contra hall; push Not at hall; apply hM_ne; ext i j; exact hall i j
        rcases hex_entry with ⟨i₀, j₀, hij0⟩
        let v : Fin 3 → ℂ := fun i => M i j₀
        have hv_ne : v ≠ 0 := fun hv => hij0 (congr_fun hv i₀)
        have hrank1 : ∀ i j : Fin 3, M i j * M i₀ j₀ = M i j₀ * M i₀ j := by
          intro i j
          by_contra hminor
          let u₁ : Fin 3 → ℂ := fun k => M k j₀
          let u₂ : Fin 3 → ℂ := fun k => M k j
          have hMu₁ : M.mulVec u₁ = 0 := by
            ext k
            have hk := congr_fun (congr_fun hM2_zero k) j₀
            simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, u₁] using hk
          have hMu₂ : M.mulVec u₂ = 0 := by
            ext k
            have hk := congr_fun (congr_fun hM2_zero k) j
            simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, u₂] using hk
          let w : Fin 3 → ℂ := ![u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1,
            u₁ 2 * u₂ 0 - u₁ 0 * u₂ 2, u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0]
          have hw_ne : ∃ k : Fin 3, w k ≠ 0 := by
            by_contra hall
            push Not at hall
            have h0 := hall 0
            have h1 := hall 1
            have h2 := hall 2
            simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
              Matrix.cons_val_two, Matrix.tail_cons] at h0 h1 h2
            simp only [u₁, u₂] at h0 h1 h2
            have h01 : M 0 j * M 1 j₀ = M 0 j₀ * M 1 j := eq_of_sub_eq_zero (by
              calc M 0 j * M 1 j₀ - M 0 j₀ * M 1 j = -(M 0 j₀ * M 1 j - M 1 j₀ * M 0 j) := by ring
                _ = 0 := by rw [h2, neg_zero])
            have h02 : M 0 j * M 2 j₀ = M 0 j₀ * M 2 j := eq_of_sub_eq_zero (by
              calc M 0 j * M 2 j₀ - M 0 j₀ * M 2 j = M 2 j₀ * M 0 j - M 0 j₀ * M 2 j := by ring
                _ = 0 := h1)
            have h12 : M 1 j * M 2 j₀ = M 1 j₀ * M 2 j := eq_of_sub_eq_zero (by
              calc M 1 j * M 2 j₀ - M 1 j₀ * M 2 j = -(M 1 j₀ * M 2 j - M 2 j₀ * M 1 j) := by ring
                _ = 0 := by rw [h0, neg_zero])
            apply hminor
            fin_cases i <;> fin_cases i₀
            · ring
            · exact h01
            · exact h02
            · calc M 1 j * M 0 j₀ = M 0 j₀ * M 1 j := by ring
                _ = M 0 j * M 1 j₀ := h01.symm
                _ = M 1 j₀ * M 0 j := by ring
            · ring
            · exact h12
            · calc M 2 j * M 0 j₀ = M 0 j₀ * M 2 j := by ring
                _ = M 0 j * M 2 j₀ := h02.symm
                _ = M 2 j₀ * M 0 j := by ring
            · calc M 2 j * M 1 j₀ = M 1 j₀ * M 2 j := by ring
                _ = M 1 j * M 2 j₀ := h12.symm
                _ = M 2 j₀ * M 1 j := by ring
            · ring
          rcases hw_ne with ⟨k, hwk⟩
          let A : Matrix (Fin 3) (Fin 3) ℂ :=
            Matrix.of fun a b => match b.val with | 0 => u₁ a | 1 => u₂ a | _ => if a = k then 1 else 0
          let B : Matrix (Fin 3) (Fin 3) ℂ :=
            !![A 1 1 * A 2 2 - A 1 2 * A 2 1, -(A 0 1 * A 2 2 - A 0 2 * A 2 1), A 0 1 * A 1 2 - A 0 2 * A 1 1;
               -(A 1 0 * A 2 2 - A 1 2 * A 2 0), A 0 0 * A 2 2 - A 0 2 * A 2 0, -(A 0 0 * A 1 2 - A 0 2 * A 1 0);
               A 1 0 * A 2 1 - A 1 1 * A 2 0, -(A 0 0 * A 2 1 - A 0 1 * A 2 0), A 0 0 * A 1 1 - A 0 1 * A 1 0]
          have hAB : A * B = w k • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
            ext a b
            rw [Matrix.mul_apply, Fin.sum_univ_three]
            fin_cases k <;> fin_cases a <;> fin_cases b <;>
              (simp [A, B, w]; try ring)
          have hMA0 : ∀ a : Fin 3, (M * A) a 0 = 0 := fun a => by
            rw [Matrix.mul_apply]
            simpa [Matrix.mulVec, dotProduct, A] using congr_fun hMu₁ a
          have hMA1 : ∀ a : Fin 3, (M * A) a 1 = 0 := fun a => by
            rw [Matrix.mul_apply]
            simpa [Matrix.mulVec, dotProduct, A] using congr_fun hMu₂ a
          have hMAB : ∀ a b : Fin 3, w k * M a b = (M * A) a 2 * B 2 b := by
            intro a b
            have h1 : (M * (A * B)) a b = ((M * A) * B) a b := by rw [Matrix.mul_assoc]
            rw [hAB, Matrix.mul_smul, Matrix.mul_one] at h1
            rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_three,
              hMA0, hMA1, zero_mul, zero_mul, zero_add, zero_add] at h1
            exact h1
          have hminor_w : (w k * w k) * (M i j * M i₀ j₀ - M i j₀ * M i₀ j) = 0 := by
            have h1 := hMAB i j
            have h2 := hMAB i₀ j₀
            have h3 := hMAB i j₀
            have h4 := hMAB i₀ j
            calc (w k * w k) * (M i j * M i₀ j₀ - M i j₀ * M i₀ j)
                = (w k * M i j) * (w k * M i₀ j₀) - (w k * M i j₀) * (w k * M i₀ j) := by ring
              _ = ((M * A) i 2 * B 2 j) * ((M * A) i₀ 2 * B 2 j₀) -
                  ((M * A) i 2 * B 2 j₀) * ((M * A) i₀ 2 * B 2 j) := by rw [h1, h2, h3, h4]
              _ = 0 := by ring
          have hsub0 : M i j * M i₀ j₀ - M i j₀ * M i₀ j = 0 :=
            (mul_eq_zero.mp hminor_w).resolve_left (mul_ne_zero hwk hwk)
          exact hminor (sub_eq_zero.mp hsub0)
        rcases exists_two_perp v hv_ne with ⟨w₁, w₂, hw₁, hw₂, hind_w⟩
        have hcomm_w : ∀ w : Fin 3 → ℂ, dotProduct w v = 0 →
            M * outer3 v w = outer3 v w * M := by
          intro w hw
          ext a b
          have hL : (M * outer3 v w) a b = 0 := by
            simp only [Matrix.mul_apply, outer3, ← mul_assoc, ← Finset.sum_mul]
            have hMv : ∑ k : Fin 3, M a k * v k = 0 := by
              have h := congr_fun (congr_fun hM2_zero a) j₀
              simpa [Matrix.mul_apply, v] using h
            rw [hMv, zero_mul]
          have hR : (outer3 v w * M) a b = 0 := by
            simp only [Matrix.mul_apply, outer3, mul_assoc, ← Finset.mul_sum]
            have hwM : ∑ k : Fin 3, w k * M k b = 0 := by
              have h1 : (∑ k : Fin 3, w k * M k b) * M i₀ j₀ =
                  (∑ k : Fin 3, w k * v k) * M i₀ b := by
                rw [Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl (fun k _ => ?_)
                rw [mul_assoc, hrank1 k b, mul_assoc]
              have h2 : ∑ k : Fin 3, w k * v k = 0 := hw
              rw [h2, zero_mul] at h1
              exact (mul_eq_zero.mp h1).resolve_right hij0
            rw [hwM, mul_zero]
          rw [hL, hR]
        refine ⟨sl3Coords (outer3 v w₁), sl3Coords (outer3 v w₂), ?_, ?_, ?_⟩
        · change M * sl3Mat (sl3Coords (outer3 v w₁)) = sl3Mat (sl3Coords (outer3 v w₁)) * M
          rw [sl3Mat_sl3Coords _ (by rw [outer3_trace, hw₁])]
          exact hcomm_w w₁ hw₁
        · change M * sl3Mat (sl3Coords (outer3 v w₂)) = sl3Mat (sl3Coords (outer3 v w₂)) * M
          rw [sl3Mat_sl3Coords _ (by rw [outer3_trace, hw₂])]
          exact hcomm_w w₂ hw₂
        · intro a b hab
          have hmat : sl3Mat (a • sl3Coords (outer3 v w₁) + b • sl3Coords (outer3 v w₂)) = 0 := by
            rw [hab, sl3Mat_zero]
          rw [sl3Mat_add, sl3Mat_smul, sl3Mat_smul,
            sl3Mat_sl3Coords _ (by rw [outer3_trace, hw₁]),
            sl3Mat_sl3Coords _ (by rw [outer3_trace, hw₂])] at hmat
          have hlin : a • w₁ + b • w₂ = 0 := by
            ext j
            have h := congr_fun (congr_fun hmat i₀) j
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, outer3,
              smul_eq_mul] at h
            have h' : v i₀ * (a * w₁ j + b * w₂ j) = 0 := by
              calc v i₀ * (a * w₁ j + b * w₂ j) = a * (v i₀ * w₁ j) + b * (v i₀ * w₂ j) := by ring
                _ = 0 := h
            exact (mul_eq_zero.mp h').resolve_left hij0
          exact hind_w a b hlin
      · -- Subcase c ≠ 0: P = (1 / (3 c)) • (M + c I) is a rank-1 idempotent
        let P : Matrix (Fin 3) (Fin 3) ℂ := (3 * c)⁻¹ • (M + c • (1 : Matrix (Fin 3) (Fin 3) ℂ))
        have hc3 : 3 * c ≠ 0 := mul_ne_zero (by norm_num) hc0
        have hP2 : P * P = P := by
          simp only [P, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
            Matrix.one_mul, Matrix.mul_one, hM2, hd_eq]
          ext i j
          simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
          have hinv : (3 * c)⁻¹ * (3 * c) = 1 := inv_mul_cancel₀ hc3
          calc (3 * c)⁻¹ * ((3 * c)⁻¹ *
                (c * M i j + 2 * c ^ 2 * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j + c * M i j) +
                  c * ((3 * c)⁻¹ * (M i j + c * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j)))
              = (3 * c)⁻¹ * (((3 * c)⁻¹ * (3 * c)) *
                  (M i j + c * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j)) := by ring
            _ = (3 * c)⁻¹ * (M i j + c * (1 : Matrix (Fin 3) (Fin 3) ℂ) i j) := by
                rw [hinv, one_mul]
        have hPtr : tr3 P = 1 := by
          have hMtr : tr3 M = 0 := sl3Mat_trace x
          simp only [P, tr3_smul, tr3_add, hMtr, tr3_one, zero_add]
          rw [mul_comm c 3, inv_mul_cancel₀ hc3]
        have hMP : M = (3 * c) • P - c • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
          simp only [P, smul_smul, mul_inv_cancel₀ hc3, one_smul, add_sub_cancel_right]
        have hP_ne : P ≠ 0 := by
          intro h0; rw [h0, tr3_zero] at hPtr; exact zero_ne_one hPtr
        let Q : Matrix (Fin 3) (Fin 3) ℂ := 1 - P
        have hPQ : P * Q = 0 := by simp [Q, Matrix.mul_sub, hP2]
        have hQP : Q * P = 0 := by simp [Q, Matrix.sub_mul, hP2]
        have hQ2 : Q * Q = Q := by simp [Q, Matrix.sub_mul, Matrix.mul_sub, hP2]
        have hQtr : tr3 Q = 2 := by
          simp only [Q, tr3_sub, tr3_one, hPtr]; norm_num
        have hex_B : ∃ B : Matrix (Fin 3) (Fin 3) ℂ,
            tr3 B = 0 ∧ P * B = 0 ∧ B * P = 0 ∧ B ≠ 0 := by
          by_contra hall
          push Not at hall
          have hQ_scalar : ∀ A : Matrix (Fin 3) (Fin 3) ℂ,
              Q * A * Q = (tr3 (Q * A * Q) / 2) • Q := by
            intro A
            let B := Q * A * Q - (tr3 (Q * A * Q) / 2) • Q
            have hBtr : tr3 B = 0 := by
              simp only [B, tr3_sub, tr3_smul, hQtr]; ring
            have hPB : P * B = 0 := by
              simp only [B, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, hPQ,
                Matrix.zero_mul, smul_zero, sub_zero]
            have hBP : B * P = 0 := by
              simp only [B, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hQP,
                Matrix.mul_zero, smul_zero, sub_zero]
            exact sub_eq_zero.mp (hall B hBtr hPB hBP)
          have hEntry : ∀ i j k l : Fin 3, Q k i * Q j l = (Q j i / 2) * Q k l := by
            intro i j k l
            let E : Matrix (Fin 3) (Fin 3) ℂ := fun a b => if a = i ∧ b = j then 1 else 0
            have hQEQ : ∀ a b : Fin 3, (Q * E * Q) a b = Q a i * Q j b := by
              intro a b
              simp only [Matrix.mul_apply]
              have h1 : ∀ c : Fin 3, (∑ d : Fin 3, Q a d * E d c) =
                  if c = j then Q a i else 0 := by
                intro c
                simp only [E]
                by_cases hcj : c = j
                · subst hcj; simp
                · simp [hcj]
              simp [h1]
            have htrQEQ : tr3 (Q * E * Q) = Q j i := by
              simp only [tr3, hQEQ]
              have h := congr_fun (congr_fun hQ2 j) i
              simp only [Matrix.mul_apply, Fin.sum_univ_three] at h
              rw [← h]; ring
            have hEq := congr_fun (congr_fun (hQ_scalar E) k) l
            rw [hQEQ, htrQEQ] at hEq
            simpa [Matrix.smul_apply, smul_eq_mul] using hEq
          have h41 : (4 : ℂ) = 1 := by
            have hsumL : ∑ i : Fin 3, ∑ j : Fin 3, Q i i * Q j j = 4 := by
              calc ∑ i : Fin 3, ∑ j : Fin 3, Q i i * Q j j
                  = (∑ i : Fin 3, Q i i) * (∑ j : Fin 3, Q j j) := by
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
                _ = tr3 Q * tr3 Q := by simp [tr3, Fin.sum_univ_three]
                _ = 4 := by rw [hQtr]; norm_num
            have hsumR : ∑ i : Fin 3, ∑ j : Fin 3, (Q j i / 2) * Q i j = 1 := by
              calc ∑ i : Fin 3, ∑ j : Fin 3, (Q j i / 2) * Q i j
                  = (1 / 2 : ℂ) * ∑ j : Fin 3, ∑ i : Fin 3, Q j i * Q i j := by
                    rw [Finset.sum_comm, Finset.mul_sum]
                    refine Finset.sum_congr rfl (fun j _ => ?_)
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl (fun i _ => by ring)
                _ = (1 / 2 : ℂ) * tr3 (Q * Q) := by
                    simp [tr3, Matrix.mul_apply, Fin.sum_univ_three]
                _ = 1 := by rw [hQ2, hQtr]; norm_num
            have hEq : (∑ i : Fin 3, ∑ j : Fin 3, Q i i * Q j j) =
                ∑ i : Fin 3, ∑ j : Fin 3, (Q j i / 2) * Q i j :=
              Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hEntry i j i j))
            rw [hsumL, hsumR] at hEq
            exact hEq
          norm_num at h41
        rcases hex_B with ⟨B, hBtr, hPB, hBP, hBne⟩
        refine ⟨x, sl3Coords B, hx_mem, ?_, ?_⟩
        · change M * sl3Mat (sl3Coords B) = sl3Mat (sl3Coords B) * M
          rw [sl3Mat_sl3Coords B hBtr, hMP]
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, hPB, hBP, smul_zero]
        · intro a b hab
          have hmat : a • M + b • B = 0 := by
            have h := congr_arg sl3Mat hab
            rw [sl3Mat_add, sl3Mat_smul, sl3Mat_smul, sl3Mat_sl3Coords B hBtr, sl3Mat_zero] at h
            exact h
          have hPM : P * M = (2 * c) • P := by
            have h1 : P * ((3 * c) • P) = (3 * c) • P := by rw [Matrix.mul_smul, hP2]
            have h2 : P * (c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = c • P := by
              rw [Matrix.mul_smul, Matrix.mul_one]
            rw [hMP, Matrix.mul_sub, h1, h2]
            ext i j; simp; ring
          have hPa : (a * (2 * c)) • P = 0 := by
            have h := congr_arg (fun T => P * T) hmat
            simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_zero, hPM, hPB, smul_zero,
              add_zero, smul_smul] at h
            exact h
          have ha : a = 0 := by
            by_contra ha0
            apply hP_ne
            have hne : a * (2 * c) ≠ 0 := mul_ne_zero ha0 (mul_ne_zero (by norm_num) hc0)
            have h1 := congr_arg (fun T => (a * (2 * c))⁻¹ • T) hPa
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at h1
            exact h1
          rw [ha, zero_smul, zero_add] at hmat
          have hb : b = 0 := by
            by_contra hb0
            apply hBne
            have h1 := congr_arg (fun T => b⁻¹ • T) hmat
            simpa [smul_smul, inv_mul_cancel₀ hb0] using h1
          exact ⟨ha, hb⟩
    · refine ⟨x, y, hx_mem, hy_mem, fun a b hab => ?_⟩
      by_cases hb : b = 0
      · subst hb
        simp only [zero_smul, add_zero] at hab
        have ha : a = 0 := by
          by_contra ha0
          apply hx0
          have h1 := congr_arg (fun z => a⁻¹ • z) hab
          simpa [smul_smul, inv_mul_cancel₀ ha0] using h1
        exact ⟨ha, rfl⟩
      · exfalso
        apply hdep
        refine ⟨-b⁻¹ * a, ?_⟩
        have h1 : b • y = (-a) • x := by
          have h := eq_neg_of_add_eq_zero_right hab
          simpa [neg_smul] using h
        have h2 := congr_arg (fun z => b⁻¹ • z) h1
        simpa [smul_smul, inv_mul_cancel₀ hb] using h2

/-! #### Non-zero orbit-vanishing polynomial on `sl_3(ℂ)` -/

private noncomputable def sl3Poly2 : MvPolynomial (Fin 8) ℂ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 +
    MvPolynomial.C 2 * (MvPolynomial.X 2 * MvPolynomial.X 4 +
      MvPolynomial.X 3 * MvPolynomial.X 6 + MvPolynomial.X 5 * MvPolynomial.X 7)

private noncomputable def sl3Poly3 : MvPolynomial (Fin 8) ℂ :=
  -(MvPolynomial.X 0 + MvPolynomial.X 1) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
    MvPolynomial.X 2 * MvPolynomial.X 5 * MvPolynomial.X 6 +
    MvPolynomial.X 3 * MvPolynomial.X 4 * MvPolynomial.X 7 -
    MvPolynomial.X 3 * MvPolynomial.X 1 * MvPolynomial.X 6 -
    MvPolynomial.X 2 * MvPolynomial.X 4 * (-(MvPolynomial.X 0 + MvPolynomial.X 1)) -
    MvPolynomial.X 0 * MvPolynomial.X 5 * MvPolynomial.X 7

private lemma eval_sl3Poly2 (x : Fin 8 → ℂ) :
    MvPolynomial.eval x sl3Poly2 = tr3 (sl3Mat x * sl3Mat x) := by
  simp [sl3Poly2, sl3Mat, tr3, Matrix.mul_apply, Fin.sum_univ_three]
  ring

private lemma eval_sl3Poly3 (x : Fin 8 → ℂ) :
    MvPolynomial.eval x sl3Poly3 = (sl3Mat x).det := by
  simp [sl3Poly3, sl3Mat, Matrix.det_fin_three]
  ring

private lemma sl3_orbit_vanishing_poly (x : Fin 8 → ℂ) :
    ∃ f ∈ vanishingIdeal (scaledOrbit sl3AdMat x), f ≠ 0 := by
  let a : ℂ := tr3 (sl3Mat x * sl3Mat x)
  let b : ℂ := (sl3Mat x).det
  have htr_inv : ∀ (c : ℂ) (g : SL3),
      tr3 (sl3Mat (c • (sl3AdMat g).mulVec x) * sl3Mat (c • (sl3AdMat g).mulVec x)) =
        c ^ 2 * a := by
    intro c g
    rw [sl3Mat_smul, sl3Mat_sl3AdMat_mulVec, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      tr3_smul]
    have hsq : (g.1.1 * sl3Mat x * g.1.2) * (g.1.1 * sl3Mat x * g.1.2) =
        g.1.1 * (sl3Mat x * sl3Mat x) * g.1.2 := by
      calc (g.1.1 * sl3Mat x * g.1.2) * (g.1.1 * sl3Mat x * g.1.2)
          = g.1.1 * sl3Mat x * (g.1.2 * g.1.1) * sl3Mat x * g.1.2 := by simp [Matrix.mul_assoc]
        _ = g.1.1 * (sl3Mat x * sl3Mat x) * g.1.2 := by
          rw [g.2.2.2, Matrix.mul_one]; simp [Matrix.mul_assoc]
    rw [hsq, trace_conj_sl3, sq]
  have hdet_inv : ∀ (c : ℂ) (g : SL3),
      (sl3Mat (c • (sl3AdMat g).mulVec x)).det = c ^ 3 * b := by
    intro c g
    rw [sl3Mat_smul, sl3Mat_sl3AdMat_mulVec, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_mul, Matrix.det_mul]
    have hdet2 : g.1.2.det = 1 := by
      have h := congr_arg Matrix.det g.2.2.1
      rw [Matrix.det_mul, Matrix.det_one, g.2.1, one_mul] at h
      exact h
    rw [g.2.1, hdet2, one_mul, mul_one]
  by_cases ha : a = 0
  · refine ⟨sl3Poly2, ?_, ?_⟩
    · rintro y ⟨c, g, _, rfl⟩
      rw [eval_sl3Poly2, htr_inv, ha, mul_zero]
    · intro h0
      have hev := congr_arg (MvPolynomial.eval (Pi.single 0 1)) h0
      rw [eval_sl3Poly2, map_zero] at hev
      have h2 : tr3 (sl3Mat (Pi.single 0 1) * sl3Mat (Pi.single 0 1)) = 2 := by
        simp [tr3, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
      rw [h2] at hev
      norm_num at hev
  · by_cases hb : b = 0
    · refine ⟨sl3Poly3, ?_, ?_⟩
      · rintro y ⟨c, g, _, rfl⟩
        rw [eval_sl3Poly3, hdet_inv, hb, mul_zero]
      · intro h0
        let d0 : Fin 8 → ℂ := Pi.single 0 1 + Pi.single 1 1
        have hev := congr_arg (MvPolynomial.eval d0) h0
        rw [eval_sl3Poly3, map_zero] at hev
        have hdet : (sl3Mat d0).det = -2 := by
          simp [d0, sl3Mat, Matrix.det_fin_three]; norm_num
        rw [hdet] at hev
        norm_num at hev
    · refine ⟨MvPolynomial.C (b ^ 2) * sl3Poly2 ^ 3 - MvPolynomial.C (a ^ 3) * sl3Poly3 ^ 2,
        ?_, ?_⟩
      · rintro y ⟨c, g, _, rfl⟩
        simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_C, eval_sl3Poly2, eval_sl3Poly3,
          htr_inv, hdet_inv]
        ring
      · intro h0
        have hev := congr_arg (MvPolynomial.eval (Pi.single 0 1)) h0
        simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_C, map_zero,
          eval_sl3Poly2, eval_sl3Poly3] at hev
        have hp2 : tr3 (sl3Mat (Pi.single 0 1) * sl3Mat (Pi.single 0 1)) = 2 := by
          simp [tr3, sl3Mat, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
        have hp3 : (sl3Mat (Pi.single 0 1)).det = 0 := by
          simp [sl3Mat, Matrix.det_fin_three]
        rw [hp2, hp3] at hev
        have hb2 : b ^ 2 * 8 = 0 := by
          calc b ^ 2 * 8 = b ^ 2 * 2 ^ 3 - a ^ 3 * 0 ^ 2 := by ring
            _ = 0 := hev
        have hb2' : b * b = 0 := by rw [← sq]; exact (mul_eq_zero.mp hb2).resolve_right (by norm_num)
        exact hb ((mul_eq_zero.mp hb2').elim id id)

private lemma part3 :
    IsIrrep sl3AdMat ∧
    (∀ x : Fin 8 → ℂ,
      ∃ u₁ u₂ : Fin 8 → ℂ,
        u₁ ∈ sl3Centralizer (sl3Mat x) ∧
        u₂ ∈ sl3Centralizer (sl3Mat x) ∧
        ∀ a b : ℂ, a • u₁ + b • u₂ = 0 → a = 0 ∧ b = 0) ∧
    ∀ x : Fin 8 → ℂ, x ≠ 0 →
      tangentSpaceAtZero (scaledOrbit sl3AdMat x) = Set.univ ∧
      ∃ f ∈ vanishingIdeal (scaledOrbit sl3AdMat x), f ≠ 0 := by
  refine ⟨sl3_irrep, sl3_centralizer_dim_ge_two, fun x hx => ?_⟩
  have hT := ((part1 8 SL3 sl3AdMat sl3Ad_one sl3Ad_mul sl3Ad_inv sl3_irrep x).2.2.2 hx).1
  exact ⟨hT, sl3_orbit_vanishing_poly x⟩

/-! ### Section 4: Part 4 — Smooth Orbit Closure Criterion (Open-Orbit Summand) -/

/-- Every linear functional on a subspace $W \subseteq \mathbb{C}^n$ extends to $\mathbb{C}^n$
as $w \mapsto c \cdot w$ (proved directly by induction on $n$ with zero extra imports). -/
private lemma exists_linear_extension {n : ℕ} (W : Submodule ℂ (Fin n → ℂ))
    (φ : W →ₗ[ℂ] ℂ) :
    ∃ c : Fin n → ℂ, ∀ (w : Fin n → ℂ) (hw : w ∈ W), dotProduct c w = φ ⟨w, hw⟩ := by
  induction n with
  | zero =>
    refine ⟨0, fun w hw => ?_⟩
    have hw0 : w = 0 := by ext i; exact Fin.elim0 i
    have hsub : (⟨w, hw⟩ : W) = 0 := Subtype.ext hw0
    rw [hsub, map_zero, hw0, dotProduct_zero]
  | succ m ih =>
    let tailMap : (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
      { toFun := Fin.tail
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let W' : Submodule ℂ (Fin m → ℂ) := Submodule.map tailMap W
    have hdiff_e0 : ∀ x y : Fin (m + 1) → ℂ, Fin.tail x = Fin.tail y →
        x - y = (x 0 - y 0) • Pi.single (0 : Fin (m + 1)) (1 : ℂ) := by
      intro x y hxy
      ext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j
        have hj := congr_fun hxy j
        simp [Fin.tail] at hj
        simp [hj]
    by_cases he0 : Pi.single (0 : Fin (m + 1)) (1 : ℂ) ∈ W
    · let c0 : ℂ := φ ⟨Pi.single 0 1, he0⟩
      have hwell : ∀ x y : W, Fin.tail x.1 = Fin.tail y.1 →
          φ x - c0 * x.1 0 = φ y - c0 * y.1 0 := by
        intro x y hxy
        have hd : x - y = (x.1 0 - y.1 0) • ⟨Pi.single 0 1, he0⟩ :=
          Subtype.ext (hdiff_e0 x.1 y.1 hxy)
        have hφ := congr_arg φ hd
        simp only [map_sub, map_smul, smul_eq_mul] at hφ
        apply eq_of_sub_eq_zero
        calc (φ x - c0 * x.1 0) - (φ y - c0 * y.1 0)
            = (φ x - φ y) - (x.1 0 - y.1 0) * c0 := by ring
          _ = 0 := sub_eq_zero.mpr hφ
      let liftW : W' → W := fun z =>
        let h := Submodule.mem_map.mp z.2
        ⟨Classical.choose h, (Classical.choose_spec h).1⟩
      have hlift_tail : ∀ z : W', Fin.tail (liftW z).1 = z.1 := fun z =>
        (Classical.choose_spec (Submodule.mem_map.mp z.2)).2
      let φ' : W' →ₗ[ℂ] ℂ :=
        { toFun := fun z => φ (liftW z) - c0 * (liftW z).1 0
          map_add' := fun z₁ z₂ => by
            have htail : Fin.tail (liftW (z₁ + z₂)).1 = Fin.tail (liftW z₁ + liftW z₂).1 := by
              rw [hlift_tail]; exact (congr_arg₂ (· + ·) (hlift_tail z₁) (hlift_tail z₂)).symm
            rw [hwell (liftW (z₁ + z₂)) (liftW z₁ + liftW z₂) htail]
            simp only [map_add, Submodule.coe_add, Pi.add_apply]
            ring
          map_smul' := fun a z => by
            have htail : Fin.tail (liftW (a • z)).1 = Fin.tail (a • liftW z).1 := by
              rw [hlift_tail]; exact (congr_arg (a • ·) (hlift_tail z)).symm
            rw [hwell (liftW (a • z)) (a • liftW z) htail]
            simp only [map_smul, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            ring }
      rcases ih W' φ' with ⟨c', hc'⟩
      refine ⟨Fin.cons c0 c', fun w hw => ?_⟩
      have hdot : dotProduct (Fin.cons c0 c') w = c0 * w 0 + dotProduct c' (Fin.tail w) := by
        simp [dotProduct, Fin.sum_univ_succ, Fin.tail]
      rw [hdot, hc' (Fin.tail w) (Submodule.mem_map_of_mem hw)]
      have hw' : Fin.tail (liftW ⟨Fin.tail w, Submodule.mem_map_of_mem hw⟩).1 =
          Fin.tail (⟨w, hw⟩ : W).1 := hlift_tail _
      have hEq := hwell (liftW ⟨Fin.tail w, Submodule.mem_map_of_mem hw⟩) ⟨w, hw⟩ hw'
      simp only [φ', LinearMap.coe_mk, AddHom.coe_mk]
      rw [hEq]; ring
    · have hwell : ∀ x y : W, Fin.tail x.1 = Fin.tail y.1 → x = y := by
        intro x y hxy
        have hd : x.1 - y.1 = (x.1 0 - y.1 0) • Pi.single (0 : Fin (m + 1)) (1 : ℂ) :=
          hdiff_e0 x.1 y.1 hxy
        have h0 : x.1 0 - y.1 0 = 0 := by
          by_contra hne
          apply he0
          have hmem : (x.1 0 - y.1 0)⁻¹ • (x.1 - y.1) ∈ W :=
            W.smul_mem _ (W.sub_mem x.2 y.2)
          rw [hd, smul_smul, inv_mul_cancel₀ hne, one_smul] at hmem
          exact hmem
        rw [h0, zero_smul] at hd
        exact Subtype.ext (sub_eq_zero.mp hd)
      let liftW : W' → W := fun z =>
        let h := Submodule.mem_map.mp z.2
        ⟨Classical.choose h, (Classical.choose_spec h).1⟩
      have hlift_tail : ∀ z : W', Fin.tail (liftW z).1 = z.1 := fun z =>
        (Classical.choose_spec (Submodule.mem_map.mp z.2)).2
      let φ' : W' →ₗ[ℂ] ℂ :=
        { toFun := fun z => φ (liftW z)
          map_add' := fun z₁ z₂ => by
            have htail : Fin.tail (liftW (z₁ + z₂)).1 = Fin.tail (liftW z₁ + liftW z₂).1 := by
              rw [hlift_tail]; exact (congr_arg₂ (· + ·) (hlift_tail z₁) (hlift_tail z₂)).symm
            rw [hwell (liftW (z₁ + z₂)) (liftW z₁ + liftW z₂) htail, map_add]
          map_smul' := fun a z => by
            have htail : Fin.tail (liftW (a • z)).1 = Fin.tail (a • liftW z).1 := by
              rw [hlift_tail]; exact (congr_arg (a • ·) (hlift_tail z)).symm
            rw [hwell (liftW (a • z)) (a • liftW z) htail, map_smul, RingHom.id_apply] }
      rcases ih W' φ' with ⟨c', hc'⟩
      refine ⟨Fin.cons 0 c', fun w hw => ?_⟩
      have hdot : dotProduct (Fin.cons 0 c') w = dotProduct c' (Fin.tail w) := by
        simp [dotProduct, Fin.sum_univ_succ, Fin.tail]
      rw [hdot, hc' (Fin.tail w) (Submodule.mem_map_of_mem hw)]
      have hEq := hwell (liftW ⟨Fin.tail w, Submodule.mem_map_of_mem hw⟩) ⟨w, hw⟩ (hlift_tail _)
      simp only [φ', LinearMap.coe_mk, AddHom.coe_mk, hEq]

/-- For any subspace $W \subseteq \mathbb{C}^n$ and $u \notin W$, there exists a linear functional
vanishing on $W$ and non-zero on $u$. -/
private lemma exists_dual_vanishing {n : ℕ} (W : Submodule ℂ (Fin n → ℂ))
    (u : Fin n → ℂ) (hu : u ∉ W) :
    ∃ c : Fin n → ℂ, (∀ w ∈ W, dotProduct c w = 0) ∧ dotProduct c u ≠ 0 := by
  let W' : Submodule ℂ (Fin n → ℂ) := W ⊔ Submodule.span ℂ {u}
  have hdecomp : ∀ z : W', ∃ w ∈ W, ∃ a : ℂ, z.1 = w + a • u := by
    intro z
    rcases Submodule.mem_sup.mp z.2 with ⟨w, hw, y, hy, hwy⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨a, rfl⟩
    exact ⟨w, hw, a, hwy.symm⟩
  have huniq : ∀ (w₁ w₂ : Fin n → ℂ), w₁ ∈ W → w₂ ∈ W → ∀ a₁ a₂ : ℂ,
      w₁ + a₁ • u = w₂ + a₂ • u → a₁ = a₂ := by
    intro w₁ w₂ hw₁ hw₂ a₁ a₂ heq
    by_contra hne
    have hsub : (a₁ - a₂) • u = w₂ - w₁ := by
      rw [sub_smul]
      apply eq_sub_of_add_eq
      calc a₁ • u - a₂ • u + w₁ = (w₁ + a₁ • u) - a₂ • u := by abel
        _ = (w₂ + a₂ • u) - a₂ • u := by rw [heq]
        _ = w₂ := by abel
    apply hu
    have hmem : (a₁ - a₂)⁻¹ • (w₂ - w₁) ∈ W := W.smul_mem _ (W.sub_mem hw₂ hw₁)
    rw [← hsub, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hmem
    exact hmem
  let coord : W' → ℂ := fun z => Classical.choose (Classical.choose_spec (hdecomp z)).2
  have hcoord_spec : ∀ z : W', ∃ w ∈ W, z.1 = w + coord z • u := fun z =>
    ⟨Classical.choose (hdecomp z), (Classical.choose_spec (hdecomp z)).1,
      Classical.choose_spec (Classical.choose_spec (hdecomp z)).2⟩
  let φ : W' →ₗ[ℂ] ℂ :=
    { toFun := coord
      map_add' := fun z₁ z₂ => by
        rcases hcoord_spec z₁ with ⟨w₁, hw₁, h1⟩
        rcases hcoord_spec z₂ with ⟨w₂, hw₂, h2⟩
        rcases hcoord_spec (z₁ + z₂) with ⟨w₃, hw₃, h3⟩
        have heq : w₃ + coord (z₁ + z₂) • u = (w₁ + w₂) + (coord z₁ + coord z₂) • u := by
          rw [← h3, Submodule.coe_add, h1, h2, add_smul]; abel
        exact huniq w₃ (w₁ + w₂) hw₃ (W.add_mem hw₁ hw₂) _ _ heq
      map_smul' := fun b z => by
        rcases hcoord_spec z with ⟨w, hw, h1⟩
        rcases hcoord_spec (b • z) with ⟨w', hw', h2⟩
        have heq : w' + coord (b • z) • u = (b • w) + (b * coord z) • u := by
          rw [← h2, SetLike.val_smul, h1, smul_add, smul_smul]
        exact huniq w' (b • w) hw' (W.smul_mem b hw) _ _ heq }
  rcases exists_linear_extension W' φ with ⟨c, hc⟩
  refine ⟨c, ?_, ?_⟩
  · intro w hw
    have hw' : w ∈ W' := Submodule.mem_sup_left hw
    rw [hc w hw']
    rcases hcoord_spec ⟨w, hw'⟩ with ⟨w₀, hw₀, h0⟩
    have heq : w₀ + coord ⟨w, hw'⟩ • u = w + (0 : ℂ) • u := by
      simpa using h0.symm
    exact huniq w₀ w hw₀ hw _ 0 heq
  · have hu' : u ∈ W' := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton u))
    rw [hc u hu']
    rcases hcoord_spec ⟨u, hu'⟩ with ⟨w₀, hw₀, h0⟩
    have heq : w₀ + coord ⟨u, hu'⟩ • u = 0 + (1 : ℂ) • u := by
      simpa using h0.symm
    have h1 : coord ⟨u, hu'⟩ = 1 := huniq w₀ 0 hw₀ W.zero_mem _ 1 heq
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, h1]
    exact one_ne_zero

private lemma part4 :
    ∀ (n : ℕ) (H : Type) (ρ : H → Matrix (Fin n) (Fin n) ℂ)
        (W : Submodule ℂ (Fin n → ℂ)) (v : Fin n → ℂ),
      scaledOrbit ρ v ⊆ (W : Set (Fin n → ℂ)) →
      (∀ f ∈ vanishingIdeal (scaledOrbit ρ v), ∀ w ∈ W, MvPolynomial.eval w f = 0) →
      vanishingIdeal (scaledOrbit ρ v) = vanishingIdeal (W : Set (Fin n → ℂ)) ∧
      tangentSpaceAtZero (scaledOrbit ρ v) = (W : Set (Fin n → ℂ)) := by
  intro n H ρ W v hsub hdense
  have hideal : vanishingIdeal (scaledOrbit ρ v) = vanishingIdeal (W : Set (Fin n → ℂ)) := by
    ext f
    exact ⟨fun hf w hw => hdense f hf w hw, fun hf x hx => hf x (hsub hx)⟩
  refine ⟨hideal, ?_⟩
  ext u
  constructor
  · intro hu
    by_contra huW
    rcases exists_dual_vanishing W u huW with ⟨c, hcW, hcu⟩
    let f : MvPolynomial (Fin n) ℂ := ∑ i : Fin n, MvPolynomial.C (c i) * MvPolynomial.X i
    have hfW : f ∈ vanishingIdeal (W : Set (Fin n → ℂ)) := by
      intro w hw
      have hev : MvPolynomial.eval w f = dotProduct c w := by
        simp [f, dotProduct, map_sum, map_mul]
      rw [hev]
      exact hcW w hw
    have hfO : f ∈ vanishingIdeal (scaledOrbit ρ v) := hideal.symm ▸ hfW
    have hdiff : diffAtZero f u = dotProduct c u := by
      have h1 : ∀ i : Fin n, diffAtZero (MvPolynomial.C (c i) * MvPolynomial.X i) u = c i * u i := by
        intro i
        rw [diffAtZero_mul_X, MvPolynomial.eval_C, mul_comm]
      have hsum : ∀ s : Finset (Fin n),
          diffAtZero (∑ i ∈ s, MvPolynomial.C (c i) * MvPolynomial.X i) u =
            ∑ i ∈ s, c i * u i := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp [diffAtZero]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, diffAtZero_add, h1 a, ih, Finset.sum_insert ha]
      exact hsum Finset.univ
    have h0 := hu f hfO
    rw [hdiff] at h0
    exact hcu h0
  · intro huW f hf
    have hfW : f ∈ vanishingIdeal (W : Set (Fin n → ℂ)) := hideal ▸ hf
    exact (eval_zero_and_diff_zero_of_cone f u (fun c _ => hfW (c • u) (W.smul_mem c huW))).2

end OMA.P_mo_412180

theorem OMA.solution : type_of% @OMA.S_mo_412180.main :=
  ⟨OMA.P_mo_412180.part1,
   OMA.P_mo_412180.part2,
   OMA.P_mo_412180.part3,
   OMA.P_mo_412180.part4⟩
