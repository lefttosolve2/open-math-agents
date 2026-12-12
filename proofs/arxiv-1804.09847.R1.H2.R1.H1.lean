import OMAReductions.R_arxiv_1804_09847_R1_H2_R1
import Mathlib

-- Reference: google-deepmind/formal-papers (PaperLib.NumberTheory.LegendreSymbol.Stepanov)
-- Credit: @Oceanswave

/-!
# Weil Riemann Hypothesis for Quadratic Dirichlet L-Functions over `𝔽_q[T]`

We prove `OMA.R_arxiv_1804_09847_R1_H2_R1.H1` with the explicit constant `A = 1`:
for any finite field `K` with `|K| ≡ 1 (mod 4)`, any monic squarefree `D : K[X]` of positive
degree, and every `k ≥ 1`,
`|∑_{d ∣ k} ∑_{P monic irred, deg P = d} d · χ_D(P)^{k/d}| ≤ deg(D) · (√|K|)^k`.

Proof outline:
1. Stepanov's elementary character sum bound via Hasse derivatives and auxiliary polynomials:
   for any finite field `L` of odd characteristic and any monic non-square `f : L[X]` with
   `1 ≤ deg f`, `|∑_{x ∈ L} χ_L(f(x))| ≤ 4 (deg f + 1)^(3/2) √|L|`.
2. Trace identity over `L = SplittingField (X^(q^k) - X)` (`|L| = q^k`):
   partitioning `L` by minimal polynomials `P = minpoly K x` and applying Euler's criterion in
   `AdjoinRoot P` and `L` gives `S_k = ∑_{x ∈ L} χ_L(D(x))`, hence `|S_k| ≤ C_D (√q)^k`.
3. Quadratic reciprocity (`q ≡ 1 (mod 4)`), one-factor CRT vanishing of `∑_{deg f = n} χ_D(f)`
   for `n ≥ deg D`, factorization `L(u, χ_D) = ∏_{i < r} (1 - α_i u)` (`r < deg D`) over `ℂ`,
   and the `PowerSeries ℂ` Euler product logarithmic derivative give `S_k = -∑_{i < r} α_i^k`.
4. Elementary ray-pole bound on `F(t) = ∑_i (α_i t z_0) / (1 - α_i t z_0)` as `t → 1⁻` forces
   `‖α_i‖ ≤ √q` for all `i`, yielding `|S_k| ≤ r (√q)^k ≤ deg(D) (√q)^k`.
-/

namespace OMA.Proof_arxiv_1804_09847_R1_H2_R1_H1

open OMA.S_arxiv_1804_09847 Polynomial
open scoped BigOperators Classical

/-! ### Section 1: Stepanov's Elementary Character Sum Bound -/

section StepanovBound

private lemma X_sub_C_pow_dvd_iff_forall_eval_hasseDeriv_eq_zero {R : Type*} [CommRing R]
    {p : R[X]} {r : R} {n : ℕ} :
    (X - C r) ^ n ∣ p ↔ ∀ i < n, (hasseDeriv i p).eval r = 0 := by
  simp [X_sub_C_pow_dvd_iff, ← taylor_apply, X_pow_dvd_iff, taylor_coeff]

private lemma card_mul_le_natDegree_of_forall_X_sub_C_pow_dvd {R : Type*} [CommRing R] [IsDomain R]
    {W : R[X]} (hW : W ≠ 0) {M : ℕ} {S : Finset R}
    (hdvd : ∀ x ∈ S, (X - C x) ^ M ∣ W) : M * S.card ≤ W.natDegree := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · have hsub : S ⊆ W.roots.toFinset := fun x hx ↦ by
      rw [Multiset.mem_toFinset, mem_roots hW, ← dvd_iff_isRoot]
      exact (dvd_pow_self _ hM).trans (hdvd x hx)
    calc M * S.card = ∑ _ ∈ S, M := by simp [mul_comm]
      _ ≤ ∑ x ∈ S, W.roots.count x := Finset.sum_le_sum fun x hx ↦ by
          rw [count_roots, le_rootMultiplicity_iff hW]; exact hdvd x hx
      _ ≤ ∑ x ∈ W.roots.toFinset, W.roots.count x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
      _ = W.roots.card := Multiset.toFinset_sum_count_eq _
      _ ≤ W.natDegree := card_roots' W

private lemma dvd_choose_mul_pow_of_lt {p : ℕ} (hp : p.Prime) :
    ∀ (s i k : ℕ), 1 ≤ k → k < p ^ s → p ∣ (i * p ^ s).choose k
  | 0, _, k, hk1, hk2 => by simp only [pow_zero] at hk2; omega
  | s + 1, i, k, hk1, hk2 => by
    have : Fact p.Prime := ⟨hp⟩
    have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := i * p ^ (s + 1)) (k := k) (p := p)
    have hmul : i * p ^ (s + 1) = i * p ^ s * p := by rw [pow_succ, ← mul_assoc]
    have hrem : i * p ^ (s + 1) % p = 0 := by rw [hmul, Nat.mul_mod_left]
    have hdiv : i * p ^ (s + 1) / p = i * p ^ s := by rw [hmul, Nat.mul_div_cancel _ hp.pos]
    rw [hrem, hdiv] at hmod
    rw [← Nat.modEq_zero_iff_dvd]
    refine hmod.trans ?_
    rw [Nat.modEq_zero_iff_dvd]
    by_cases hkp : k % p = 0
    · rw [hkp, Nat.choose_zero_right, one_mul]
      have hk_div_pos : 1 ≤ k / p := by
        obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hkp
        rw [Nat.mul_div_cancel_left _ hp.pos]
        rcases eq_or_ne m 0 with rfl | hm <;> omega
      exact dvd_choose_mul_pow_of_lt hp s i (k / p) hk_div_pos
        (by rw [Nat.div_lt_iff_lt_mul hp.pos, ← pow_succ]; exact hk2)
    · rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hkp), zero_mul]; exact dvd_zero p

private lemma hasseDeriv_comp_X_pow_card {F : Type*} [Field F] [Fintype F] (g : F[X]) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < Fintype.card F) :
    hasseDeriv k (g.comp (X ^ Fintype.card F)) = 0 := by
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ ih₁ ih₂ => rw [add_comp, map_add, ih₁, ih₂, add_zero]
  | monomial i a =>
    rw [monomial_comp, ← pow_mul, mul_comm (Fintype.card F) i, ← smul_eq_C_mul, map_smul]
    set p := ringChar F
    have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
    obtain ⟨s, _, hs⟩ := FiniteField.card F p
    rw [hs] at hk2 ⊢
    rw [← monomial_one_right_eq_X_pow, hasseDeriv_monomial]
    have hdvd : p ∣ (i * p ^ (s : ℕ)).choose k :=
      dvd_choose_mul_pow_of_lt Fact.out (s : ℕ) i k hk1 hk2
    have hcast : (((i * p ^ (s : ℕ)).choose k : ℕ) : F) = 0 :=
      (CharP.cast_eq_zero_iff F p _).mpr hdvd
    rw [hcast, zero_mul, monomial_zero_right, smul_zero]

private lemma hasseDeriv_comp_X_pow_card_mul {F : Type*} [Field F] [Fintype F] (g h : F[X]) {k : ℕ}
    (hk2 : k < Fintype.card F) :
    hasseDeriv k (g.comp (X ^ Fintype.card F) * h) =
      g.comp (X ^ Fintype.card F) * hasseDeriv k h := by
  rw [hasseDeriv_mul, Finset.sum_eq_single (0, k)]
  · simp
  · intro ij hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hij1 : 1 ≤ ij.1 := by
      rcases eq_or_ne ij.1 0 with h0 | h0 <;> [exact (hne (Prod.ext h0 (by omega))).elim; omega]
    rw [hasseDeriv_comp_X_pow_card g hij1 (by omega), zero_mul]
  · exact fun hnot ↦ (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add k))).elim

private lemma exists_hasseDeriv_pow_eq {S : Type*} [CommSemiring S] (f : S[X]) :
    ∀ (E k : ℕ), k ≤ E →
      ∃ A : S[X], A.natDegree ≤ k * f.natDegree ∧ hasseDeriv k (f ^ E) = f ^ (E - k) * A
  | 0, k, hk => by
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    exact ⟨1, by simp, by simp⟩
  | E + 1, k, hk => by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact ⟨hasseDeriv (E + 1) (f ^ (E + 1)),
        (natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans natDegree_pow_le), by simp⟩
    · have hterm : ∀ ij : ℕ × ℕ, ∃ C_ij : S[X], ij ∈ Finset.HasAntidiagonal.antidiagonal k →
          C_ij.natDegree ≤ k * f.natDegree ∧
            hasseDeriv ij.1 (f ^ E) * hasseDeriv ij.2 f = f ^ (E + 1 - k) * C_ij := fun ij ↦ by
        by_cases hij : ij ∈ Finset.HasAntidiagonal.antidiagonal k
        · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
          obtain ⟨A₁, hA₁deg, hA₁eq⟩ := exists_hasseDeriv_pow_eq f E ij.1 (by omega)
          rcases eq_or_ne ij.2 0 with h2 | h2
          · obtain rfl : ij.1 = k := by omega
            refine ⟨A₁, fun _ ↦ ⟨hA₁deg, ?_⟩⟩
            rw [h2, hasseDeriv_zero', hA₁eq]
            have hexp : E + 1 - ij.1 = (E - ij.1) + 1 := by omega
            rw [hexp, pow_succ]
            ring
          · refine ⟨f ^ (ij.2 - 1) * A₁ * hasseDeriv ij.2 f, fun _ ↦ ⟨?_, ?_⟩⟩
            · refine natDegree_mul_le.trans
                ((add_le_add natDegree_mul_le (natDegree_hasseDeriv_le f ij.2)).trans ?_)
              have hpow : (f ^ (ij.2 - 1)).natDegree ≤ (ij.2 - 1) * f.natDegree :=
                natDegree_pow_le
              have hsub : f.natDegree - ij.2 ≤ f.natDegree := Nat.sub_le _ _
              have hsum : (ij.2 - 1) * f.natDegree + ij.1 * f.natDegree + f.natDegree =
                  k * f.natDegree := by
                calc
                  (ij.2 - 1) * f.natDegree + ij.1 * f.natDegree + f.natDegree
                      = (ij.1 + (ij.2 - 1 + 1)) * f.natDegree := by ring
                  _ = k * f.natDegree := by congr 1; omega
              omega
            · rw [hA₁eq]
              have hexp : E - ij.1 = (E + 1 - k) + (ij.2 - 1) := by omega
              rw [hexp, pow_add]
              ring
        · exact ⟨0, fun h ↦ (hij h).elim⟩
      choose C_fn hC using hterm
      refine ⟨∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, C_fn ij,
        (natDegree_sum_le _ _).trans ?_, ?_⟩
      · rw [Finset.fold_max_le]
        exact ⟨Nat.zero_le _, fun ij hij ↦ (hC ij hij).1⟩
      · rw [pow_succ, hasseDeriv_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ij hij ↦ (hC ij hij).2

private lemma exists_mul_hasseDeriv_pow_mul_X_pow_eq {S : Type*} [CommSemiring S] (f : S[X])
    {E k : ℕ} (hk : k ≤ E) (j : ℕ) :
    ∃ B : S[X], B.natDegree ≤ k * f.natDegree + j ∧
      f ^ k * hasseDeriv k (f ^ E * X ^ j) = f ^ E * B := by
  have hterm : ∀ ij : ℕ × ℕ, ∃ B_ij : S[X], ij ∈ Finset.HasAntidiagonal.antidiagonal k →
      B_ij.natDegree ≤ k * f.natDegree + j ∧
        f ^ k * (hasseDeriv ij.1 (f ^ E) * hasseDeriv ij.2 (X ^ j)) = f ^ E * B_ij := fun ij ↦ by
    by_cases hij : ij ∈ Finset.HasAntidiagonal.antidiagonal k
    · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      obtain ⟨A₁, hA₁deg, hA₁eq⟩ := exists_hasseDeriv_pow_eq f E ij.1 (by omega)
      refine ⟨f ^ ij.2 * A₁ * hasseDeriv ij.2 (X ^ j), fun _ ↦ ⟨?_, ?_⟩⟩
      · refine natDegree_mul_le.trans
          ((add_le_add natDegree_mul_le (natDegree_hasseDeriv_le (X ^ j) ij.2)).trans ?_)
        have hpow : (f ^ ij.2).natDegree ≤ ij.2 * f.natDegree := natDegree_pow_le
        have hX : (X ^ j : S[X]).natDegree - ij.2 ≤ j :=
          (Nat.sub_le _ _).trans (natDegree_X_pow_le j)
        have hsum : ij.2 * f.natDegree + ij.1 * f.natDegree = k * f.natDegree := by
          rw [← add_mul, add_comm, hij]
        omega
      · rw [hA₁eq]
        have hexp : k + (E - ij.1) = E + ij.2 := by omega
        calc
          f ^ k * (f ^ (E - ij.1) * A₁ * hasseDeriv ij.2 (X ^ j))
              = f ^ (k + (E - ij.1)) * A₁ * hasseDeriv ij.2 (X ^ j) := by rw [pow_add]; ring
          _ = f ^ E * (f ^ ij.2 * A₁ * hasseDeriv ij.2 (X ^ j)) := by rw [hexp, pow_add]; ring
    · exact ⟨0, fun h ↦ (hij h).elim⟩
  choose B_fn hB using hterm
  refine ⟨∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, B_fn ij,
    (natDegree_sum_le _ _).trans ?_, ?_⟩
  · rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun ij hij ↦ (hB ij hij).1⟩
  · rw [hasseDeriv_mul, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ij hij ↦ (hB ij hij).2

private lemma separable_not_isSquare_of_one_le_natDegree {K : Type*} [Field K] {f : K[X]}
    (hf : f.Separable) (hd : 1 ≤ f.natDegree) : ¬ IsSquare f := by
  rintro ⟨g, rfl⟩
  have hunit : IsUnit g := hf.squarefree g dvd_rfl
  rw [natDegree_mul hunit.ne_zero hunit.ne_zero, natDegree_eq_zero_of_isUnit hunit] at hd
  omega

private lemma pow_card_eq_comp_X_pow_card {F : Type*} [Field F] [Fintype F] (f : F[X]) :
    f ^ Fintype.card F = f.comp (X ^ Fintype.card F) := by
  set p := ringChar F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  obtain ⟨s, _, hs⟩ := FiniteField.card F p
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => rw [hs, add_pow_char_pow, ← hs, ih₁, ih₂, add_comp]
  | monomial i a =>
    rw [monomial_comp, ← C_mul_X_pow_eq_monomial, mul_pow, ← C_pow, FiniteField.pow_card,
      ← pow_mul, mul_comm i (Fintype.card F), pow_mul]

private lemma coeff_eval_X_pow_eq {R : Type*} [CommRing R] {Q : ℕ} {P : (R[X])[X]}
    (hdeg : ∀ i : ℕ, (P.coeff i).natDegree < Q) (m : ℕ) {r : ℕ} (hr : r < Q) :
    (P.eval (X ^ Q)).coeff (m * Q + r) = (P.coeff m).coeff r := by
  set N := max (P.natDegree + 1) (m + 1)
  rw [eval_eq_sum_range' (n := N) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)),
    finsetSum_coeff, Finset.sum_eq_single m]
  · rw [← pow_mul, mul_comm Q m, coeff_mul_X_pow']; simp
  · intro i _ him
    rw [← pow_mul, mul_comm Q i, coeff_mul_X_pow']
    split_ifs with hle
    · have hi_lt : i < m := by
        by_contra hge
        have := Nat.mul_le_mul_right Q (lt_of_le_of_ne (not_lt.mp hge) him.symm)
        rw [Nat.succ_mul] at this; omega
      have hQ_le : Q ≤ m * Q + r - i * Q := by
        have := Nat.mul_le_mul_right Q hi_lt; rw [Nat.succ_mul] at this; omega
      exact coeff_eq_zero_of_natDegree_lt ((hdeg i).trans_le hQ_le)
    · rfl
  · exact fun hmN ↦ (hmN (Finset.mem_range.mpr
      (lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _)))).elim

private lemma eq_of_eval_X_pow_eq {R : Type*} [CommRing R] {Q : ℕ} {P₁ P₂ : (R[X])[X]}
    (hdeg₁ : ∀ i : ℕ, (P₁.coeff i).natDegree < Q)
    (hdeg₂ : ∀ i : ℕ, (P₂.coeff i).natDegree < Q)
    (heval : P₁.eval (X ^ Q) = P₂.eval (X ^ Q)) : P₁ = P₂ := by
  rw [← sub_eq_zero]
  have hdeg : ∀ i : ℕ, ((P₁ - P₂).coeff i).natDegree < Q := fun i ↦ by
    rw [coeff_sub]; exact (natDegree_sub_le _ _).trans_lt (max_lt (hdeg₁ i) (hdeg₂ i))
  have hev0 : (P₁ - P₂).eval (X ^ Q) = 0 := by rw [eval_sub, heval, sub_self]
  ext m r; rw [coeff_zero, coeff_zero]
  by_cases hr : r < Q
  · rw [← coeff_eval_X_pow_eq hdeg m hr, hev0, coeff_zero]
  · exact coeff_eq_zero_of_natDegree_lt ((hdeg m).trans_le (not_lt.mp hr))

private lemma natDegree_coeff_mul_le {R : Type*} [CommRing R] {P₁ P₂ : (R[X])[X]} {d₁ d₂ : ℕ}
    (h₁ : ∀ i : ℕ, (P₁.coeff i).natDegree ≤ d₁)
    (h₂ : ∀ i : ℕ, (P₂.coeff i).natDegree ≤ d₂) (m : ℕ) :
    ((P₁ * P₂).coeff m).natDegree ≤ d₁ + d₂ := by
  rw [coeff_mul]; refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
  exact ⟨Nat.zero_le _, fun ij _ ↦ natDegree_mul_le.trans (add_le_add (h₁ ij.1) (h₂ ij.2))⟩

private lemma coeff_sum_monomial_fin {S : Type*} [Semiring S] {L : ℕ} (u : Fin L → S) (i : ℕ) :
    (∑ l : Fin L, monomial (l : ℕ) (u l)).coeff i = if h : i < L then u ⟨i, h⟩ else 0 := by
  rw [finsetSum_coeff]
  by_cases hi : i < L
  · simp only [hi, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · exact fun l _ hne ↦ by rw [coeff_monomial, if_neg (fun h ↦ hne (Fin.ext h))]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · simp only [hi, ↓reduceDIte]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [coeff_monomial, if_neg (by omega)]

private lemma stepanov_two_var_ne_zero {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {f : F[X]} (hf_monic : f.Monic) (hf_sq : ¬ IsSquare f)
    {U V : (F[X])[X]} (hUV : U ≠ 0 ∨ V ≠ 0) {K' : ℕ}
    (hU : ∀ i : ℕ, (U.coeff i).natDegree ≤ K') (hV : ∀ i : ℕ, (V.coeff i).natDegree ≤ K')
    (hK' : 2 * K' + f.natDegree < Fintype.card F) :
    U.eval (X ^ Fintype.card F) + f ^ ((Fintype.card F - 1) / 2) * V.eval (X ^ Fintype.card F) ≠
      0 := by
  set Q := Fintype.card F; set E := (Q - 1) / 2; intro hzero
  have h2E : 2 * E + 1 = Q := by obtain ⟨m, hm⟩ := hodd; omega
  have heq_eval : (U.eval (X ^ Q)) ^ 2 * f = (V.eval (X ^ Q)) ^ 2 * f ^ Q := by
    rw [eq_neg_of_add_eq_zero_left hzero, ← h2E]
    ring
  set P₁ : (F[X])[X] := U ^ 2 * C f; set P₂ : (F[X])[X] := V ^ 2 * f.map C
  have hP_eval : P₁.eval (X ^ Q) = P₂.eval (X ^ Q) := by
    dsimp [P₁, P₂]
    rw [eval_mul, eval_pow, eval_C, eval_mul, eval_pow, eval_map, ← comp,
      ← pow_card_eq_comp_X_pow_card, heq_eval]
  have hU2 : ∀ i : ℕ, ((U ^ 2).coeff i).natDegree ≤ K' + K' :=
    fun i ↦ by rw [sq]; exact natDegree_coeff_mul_le hU hU i
  have hV2 : ∀ i : ℕ, ((V ^ 2).coeff i).natDegree ≤ K' + K' :=
    fun i ↦ by rw [sq]; exact natDegree_coeff_mul_le hV hV i
  have hP₁_deg : ∀ i : ℕ, (P₁.coeff i).natDegree < Q := fun i ↦ by
    dsimp [P₁]; rw [coeff_mul_C]
    have := natDegree_mul_le.trans (add_le_add (hU2 i) (le_refl f.natDegree)); omega
  have hP₂_deg : ∀ i : ℕ, (P₂.coeff i).natDegree < Q := fun i ↦ by
    dsimp [P₂]
    have hfC : ∀ j : ℕ, ((f.map (C : F →+* F[X])).coeff j).natDegree ≤ 0 := fun j ↦ by
      rw [coeff_map, natDegree_C]
    have := natDegree_coeff_mul_le hV2 hfC i; omega
  have hP_eq : P₁ = P₂ := eq_of_eval_X_pow_eq hP₁_deg hP₂_deg hP_eval
  have hf_map_monic : (f.map (C : F →+* F[X])).Monic := hf_monic.map C
  have hU_ne : U ≠ 0 := fun hU0 ↦ hUV.elim (· hU0) fun hV_ne ↦ hV_ne <| by
    have h0 : V ^ 2 * f.map C = 0 := by
      dsimp [P₁, P₂] at hP_eq; rw [hU0, zero_pow (by decide), zero_mul] at hP_eq; exact hP_eq.symm
    exact (mul_eq_zero.mp h0).elim sq_eq_zero_iff.mp fun hf0 ↦ (hf_map_monic.ne_zero hf0).elim
  have hlead := congrArg leadingCoeff hP_eq; dsimp [P₁, P₂] at hlead
  rw [leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_C, leadingCoeff_mul, leadingCoeff_pow,
    hf_map_monic.leadingCoeff, mul_one] at hlead
  obtain ⟨w, hw⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    ⟨f, hlead.symm⟩
  exact hf_sq ⟨w, mul_left_cancel₀ (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hU_ne))
    (by rw [hw] at hlead; linear_combination hlead)⟩

private lemma stepanov_aux_poly_ne_zero {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {f : F[X]} (hf_monic : f.Monic) (hf_sq : ¬ IsSquare f)
    {L K : ℕ} {u v : Fin L → F[X]} (huv : (∃ l, u l ≠ 0) ∨ (∃ l, v l ≠ 0))
    (hu : ∀ l, (u l).natDegree < K) (hv : ∀ l, (v l).natDegree < K)
    (hK : 2 * (K - 1) + f.natDegree < Fintype.card F) :
    ∑ l : Fin L, (u l + f ^ ((Fintype.card F - 1) / 2) * v l) * X ^ ((l : ℕ) * Fintype.card F) ≠
      0 := by
  set Q := Fintype.card F; set E := (Q - 1) / 2
  set U : (F[X])[X] := ∑ l : Fin L, monomial (l : ℕ) (u l)
  set V : (F[X])[X] := ∑ l : Fin L, monomial (l : ℕ) (v l)
  have hsum_ne {w : Fin L → F[X]} {l : Fin L} (hl : w l ≠ 0) :
      (∑ m : Fin L, monomial (m : ℕ) (w m)) ≠ 0 := fun h0 ↦ hl <| by
    have h := congrArg (·.coeff (l : ℕ)) h0
    rw [coeff_sum_monomial_fin, coeff_zero] at h
    simpa [l.isLt] using h
  have hUV : U ≠ 0 ∨ V ≠ 0 := huv.imp (fun ⟨_, hl⟩ ↦ hsum_ne hl) (fun ⟨_, hl⟩ ↦ hsum_ne hl)
  have hdeg_le {w : Fin L → F[X]} (hw : ∀ l, (w l).natDegree < K) (i : ℕ) :
      ((∑ l : Fin L, monomial (l : ℕ) (w l)).coeff i).natDegree ≤ K - 1 := by
    rw [coeff_sum_monomial_fin]
    split_ifs with hi <;> [exact Nat.le_sub_one_of_lt (hw ⟨i, hi⟩); simp]
  have hne := stepanov_two_var_ne_zero hodd hf_monic hf_sq hUV (hdeg_le hu) (hdeg_le hv) hK
  have heq : ∑ l : Fin L, (u l + f ^ E * v l) * X ^ ((l : ℕ) * Q) =
      U.eval (X ^ Q) + f ^ E * V.eval (X ^ Q) := by
    dsimp [U, V]
    rw [eval_finsetSum, eval_finsetSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [eval_monomial, eval_monomial, ← pow_mul, mul_comm Q (l : ℕ)]
    ring
  rwa [heq]

private noncomputable def stepanovU {R : Type*} [Semiring R] {L K : ℕ}
    (a : Bool × Fin L × Fin K → R) (l : Fin L) : R[X] :=
  ∑ j : Fin K, monomial (j : ℕ) (a (false, l, j))

private noncomputable def stepanovV {R : Type*} [Semiring R] {L K : ℕ}
    (a : Bool × Fin L × Fin K → R) (l : Fin L) : R[X] :=
  ∑ j : Fin K, monomial (j : ℕ) (a (true, l, j))

private lemma coeff_stepanovU {R : Type*} [Semiring R] {L K : ℕ}
    (a : Bool × Fin L × Fin K → R) (l : Fin L) (i : ℕ) :
    (stepanovU a l).coeff i = if h : i < K then a (false, l, ⟨i, h⟩) else 0 := by
  rw [stepanovU, coeff_sum_monomial_fin]

private lemma coeff_stepanovV {R : Type*} [Semiring R] {L K : ℕ}
    (a : Bool × Fin L × Fin K → R) (l : Fin L) (i : ℕ) :
    (stepanovV a l).coeff i = if h : i < K then a (true, l, ⟨i, h⟩) else 0 := by
  rw [stepanovV, coeff_sum_monomial_fin]

private lemma stepanovU_natDegree_le {R : Type*} [Semiring R] {L K : ℕ}
    (a : Bool × Fin L × Fin K → R) (l : Fin L) :
    (stepanovU a l).natDegree ≤ K - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro n hn
  rw [coeff_stepanovU]; simp [show ¬ n < K by omega]

private lemma stepanovV_natDegree_le {R : Type*} [Semiring R] {L K : ℕ}
    (a : Bool × Fin L × Fin K → R) (l : Fin L) :
    (stepanovV a l).natDegree ≤ K - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro n hn
  rw [coeff_stepanovV]; simp [show ¬ n < K by omega]

private lemma stepanovU_sub {R : Type*} [Ring R] {L K : ℕ}
    (a₁ a₂ : Bool × Fin L × Fin K → R) (l : Fin L) :
    stepanovU (a₁ - a₂) l = stepanovU a₁ l - stepanovU a₂ l := by
  simp only [stepanovU, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]

private noncomputable def stepanovAuxPoly {R : Type*} [CommSemiring R] (Q : ℕ) (f : R[X]) (E : ℕ)
    {L K : ℕ} (a : Bool × Fin L × Fin K → R) : R[X] :=
  ∑ l : Fin L, (stepanovU a l + f ^ E * stepanovV a l) * X ^ ((l : ℕ) * Q)

private lemma natDegree_stepanovAuxPoly_le {R : Type*} [CommSemiring R] (Q : ℕ) (f : R[X]) (E : ℕ)
    {L K : ℕ} (a : Bool × Fin L × Fin K → R) :
    (stepanovAuxPoly Q f E a).natDegree ≤ (L - 1) * Q + E * f.natDegree + K := by
  rw [stepanovAuxPoly]; refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun l _ ↦ natDegree_mul_le.trans ?_⟩
  have hX : (X ^ ((l : ℕ) * Q) : R[X]).natDegree ≤ (L - 1) * Q :=
    (natDegree_X_pow_le _).trans (Nat.mul_le_mul_right Q (Nat.le_sub_one_of_lt l.isLt))
  have hadd : (stepanovU a l + f ^ E * stepanovV a l).natDegree ≤ E * f.natDegree + K :=
    (natDegree_add_le _ _).trans (max_le (by have := stepanovU_natDegree_le a l; omega)
      (natDegree_mul_le.trans (by
        have := natDegree_pow_le (p := f) (n := E); have := stepanovV_natDegree_le a l; omega)))
  omega

private noncomputable def stepanovLowPoly {R : Type*} [CommSemiring R] (f : R[X]) (c : R)
    {L K M : ℕ} (B : Fin M → Fin K → R[X]) (a : Bool × Fin L × Fin K → R) (k : Fin M) : R[X] :=
  ∑ l : Fin L, (f ^ (k : ℕ) * hasseDeriv (k : ℕ) (stepanovU a l) +
    C c * ∑ j : Fin K, C (a (true, l, j)) * B k j) * X ^ (l : ℕ)

private lemma natDegree_stepanovLowPoly_lt {R : Type*} [CommSemiring R] (f : R[X]) (c : R)
    {L K M : ℕ} (hL : 1 ≤ L) (hK : 1 ≤ K) {B : Fin M → Fin K → R[X]}
    (hB : ∀ (k : Fin M) (j : Fin K), (B k j).natDegree ≤ (k : ℕ) * f.natDegree + (j : ℕ))
    (a : Bool × Fin L × Fin K → R) (k : Fin M) :
    (stepanovLowPoly f c B a k).natDegree < M * f.natDegree + K + L := by
  rw [stepanovLowPoly]; refine (natDegree_sum_le _ _).trans_lt ?_; rw [Finset.fold_max_lt]
  refine ⟨by omega, fun l _ ↦ natDegree_mul_le.trans_lt ?_⟩
  have hX : (X ^ (l : ℕ) : R[X]).natDegree ≤ L - 1 :=
    (natDegree_X_pow_le _).trans (Nat.le_sub_one_of_lt l.isLt)
  have hkd : (k : ℕ) * f.natDegree ≤ M * f.natDegree := Nat.mul_le_mul_right _ k.isLt.le
  have h1 : (f ^ (k : ℕ) * hasseDeriv (k : ℕ) (stepanovU a l)).natDegree ≤
      (k : ℕ) * f.natDegree + (K - 1) :=
    natDegree_mul_le.trans (add_le_add natDegree_pow_le
      ((natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans (stepanovU_natDegree_le a l))))
  have h2 : (C c * ∑ j : Fin K, C (a (true, l, j)) * B k j).natDegree ≤
      (k : ℕ) * f.natDegree + (K - 1) := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_sum_le _ _).trans ?_)
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun j _ ↦ (natDegree_C_mul_le _ _).trans
      ((hB k j).trans (by have := j.isLt; omega))⟩
  have hadd := (natDegree_add_le _ _).trans (max_le h1 h2)
  omega

private lemma stepanovLowPoly_sub {R : Type*} [CommRing R] (f : R[X]) (c : R) {L K M : ℕ}
    (B : Fin M → Fin K → R[X]) (a₁ a₂ : Bool × Fin L × Fin K → R) (k : Fin M) :
    stepanovLowPoly f c B (a₁ - a₂) k =
      stepanovLowPoly f c B a₁ k - stepanovLowPoly f c B a₂ k := by
  simp only [stepanovLowPoly, stepanovU_sub, map_sub, Pi.sub_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma stepanovLowPoly_eval_eq {F : Type*} [Field F] [Fintype F] (f : F[X]) (E : ℕ) (c : F)
    {L K M : ℕ} {B : Fin M → Fin K → F[X]}
    (hB : ∀ (k : Fin M) (j : Fin K),
      f ^ (k : ℕ) * hasseDeriv (k : ℕ) (f ^ E * X ^ (j : ℕ)) = f ^ E * B k j)
    (a : Bool × Fin L × Fin K → F) (k : Fin M) (hkQ : (k : ℕ) < Fintype.card F)
    {x : F} (hx : (f.eval x) ^ E = c) :
    (f.eval x) ^ (k : ℕ) * (hasseDeriv (k : ℕ) (stepanovAuxPoly (Fintype.card F) f E a)).eval x =
      (stepanovLowPoly f c B a k).eval x := by
  set Q := Fintype.card F
  have hderiv : f ^ (k : ℕ) * hasseDeriv (k : ℕ) (stepanovAuxPoly Q f E a) =
      ∑ l : Fin L, (f ^ (k : ℕ) * hasseDeriv (k : ℕ) (stepanovU a l) +
        f ^ E * ∑ j : Fin K, C (a (true, l, j)) * B k j) * X ^ ((l : ℕ) * Q) := by
    rw [stepanovAuxPoly, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hcomp : (X : F[X]) ^ ((l : ℕ) * Q) = (X ^ (l : ℕ)).comp (X ^ Q) := by
      rw [X_pow_comp, ← pow_mul, mul_comm]
    rw [mul_comm _ (X ^ ((l : ℕ) * Q)), hcomp,
      hasseDeriv_comp_X_pow_card_mul (X ^ (l : ℕ)) _ hkQ, ← hcomp, mul_comm (X ^ ((l : ℕ) * Q)),
      ← mul_assoc, map_add, mul_add]
    congr 2
    rw [stepanovV, Finset.mul_sum, map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm (f ^ E), ← smul_eq_C_mul, LinearMap.map_smul,
      smul_eq_C_mul, mul_left_comm (f ^ (k : ℕ)), hB k j]
    ring
  have heval := congrArg (eval x) hderiv
  rw [eval_mul, eval_pow] at heval
  rw [heval, stepanovLowPoly, eval_finsetSum, eval_finsetSum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X, hx]
  rw [mul_comm (l : ℕ) Q, pow_mul, FiniteField.pow_card]

private lemma stepanov_card_mul_le_of_forall_pow_eq {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {f : F[X]} (hf_monic : f.Monic) (hf_sq : ¬ IsSquare f)
    {L K M : ℕ} (hL : 1 ≤ L) (hK : 1 ≤ K) (hME : M ≤ (Fintype.card F - 1) / 2)
    (hdim : M * (M * f.natDegree + K + L) < 2 * L * K)
    (hKdeg : 2 * (K - 1) + f.natDegree < Fintype.card F) (c : F) {S : Finset F}
    (hS : ∀ x ∈ S, f.eval x ≠ 0 ∧ (f.eval x) ^ ((Fintype.card F - 1) / 2) = c) :
    M * S.card ≤
      (L - 1) * Fintype.card F + ((Fintype.card F - 1) / 2) * f.natDegree + K := by
  set Q := Fintype.card F; set E := (Q - 1) / 2; set N := M * f.natDegree + K + L
  choose B hB using fun p : Fin M × Fin K ↦
    exists_mul_hasseDeriv_pow_mul_X_pow_eq f (p.1.isLt.le.trans hME) (p.2 : ℕ)
  let B' : Fin M → Fin K → F[X] := fun k j ↦ B (k, j)
  have hcard_lt : Fintype.card (Fin M × Fin N → F) < Fintype.card (Bool × Fin L × Fin K → F) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      ← mul_assoc]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card hdim
  obtain ⟨a₁, a₂, ha_ne, ha_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun (a : Bool × Fin L × Fin K → F) (kn : Fin M × Fin N) ↦
      (stepanovLowPoly f c B' a kn.1).coeff (kn.2 : ℕ)) hcard_lt
  set a := a₁ - a₂
  have hlow_zero : ∀ k : Fin M, stepanovLowPoly f c B' a k = 0 := fun k ↦ by
    ext n; rw [coeff_zero]
    by_cases hn : n < N
    · rw [stepanovLowPoly_sub, coeff_sub, congrFun ha_eq (k, ⟨n, hn⟩), sub_self]
    · exact coeff_eq_zero_of_natDegree_lt
        ((natDegree_stepanovLowPoly_lt f c hL hK (fun k j ↦ (hB (k, j)).1) a k).trans_le
          (not_lt.mp hn))
  have ha0 : a ≠ 0 := sub_ne_zero.mpr ha_ne
  have huv : (∃ l, stepanovU a l ≠ 0) ∨ (∃ l, stepanovV a l ≠ 0) := by
    obtain ⟨⟨b, l, j⟩, hne⟩ := Function.ne_iff.mp ha0
    cases b
    · exact Or.inl ⟨l, fun h0 ↦ hne (by
        have hc := congrArg (·.coeff (j : ℕ)) h0
        rw [coeff_stepanovU, coeff_zero] at hc
        simpa [j.isLt] using hc)⟩
    · exact Or.inr ⟨l, fun h0 ↦ hne (by
        have hc := congrArg (·.coeff (j : ℕ)) h0
        rw [coeff_stepanovV, coeff_zero] at hc
        simpa [j.isLt] using hc)⟩
  have hW_ne : stepanovAuxPoly Q f E a ≠ 0 := stepanov_aux_poly_ne_zero hodd hf_monic hf_sq huv
    (fun l ↦ by have := stepanovU_natDegree_le a l; omega)
    (fun l ↦ by have := stepanovV_natDegree_le a l; omega) hKdeg
  have hdvd : ∀ x ∈ S, (X - C x) ^ M ∣ stepanovAuxPoly Q f E a := fun x hx ↦ by
    rw [X_sub_C_pow_dvd_iff_forall_eval_hasseDeriv_eq_zero]
    intro k hk
    have hkQ : k < Q := by have := Fintype.one_lt_card (α := F); omega
    have hev := stepanovLowPoly_eval_eq f E c (fun k j ↦ (hB (k, j)).2) a ⟨k, hk⟩ hkQ (hS x hx).2
    rw [hlow_zero ⟨k, hk⟩, eval_zero] at hev
    exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero k (hS x hx).1)
  exact (card_mul_le_natDegree_of_forall_X_sub_C_pow_dvd hW_ne hdvd).trans
    (natDegree_stepanovAuxPoly_le Q f E a)

private lemma stepanov_card_mul_le_of_forall_quadraticChar_eq {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {f : F[X]} (hf_monic : f.Monic) (hf_sq : ¬ IsSquare f)
    {L K M : ℕ} (hL : 1 ≤ L) (hK : 1 ≤ K) (hME : M ≤ (Fintype.card F - 1) / 2)
    (hdim : M * (M * f.natDegree + K + L) < 2 * L * K)
    (hKdeg : 2 * (K - 1) + f.natDegree < Fintype.card F) {ε : ℤ} (hε : ε ≠ 0) :
    M * (Finset.univ.filter (fun x : F ↦ quadraticChar F (f.eval x) = ε)).card ≤
      (L - 1) * Fintype.card F + ((Fintype.card F - 1) / 2) * f.natDegree + K := by
  have hodd : Odd (Fintype.card F) := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hF)
  refine stepanov_card_mul_le_of_forall_pow_eq hodd hf_monic hf_sq hL hK hME hdim hKdeg (ε : F)
    fun x hx ↦ ?_
  have hx' := (Finset.mem_filter.mp hx).2
  refine ⟨fun h0 ↦ hε (by rw [← hx', h0, quadraticChar_zero]), ?_⟩
  have hE : (Fintype.card F - 1) / 2 = Fintype.card F / 2 := by obtain ⟨m, hm⟩ := hodd; omega
  rw [hE, ← quadraticChar_eq_pow_of_char_ne_two' hF (f.eval x), hx']

private lemma stepanov_param_bounds {d l q : ℕ} (hd : 1 ≤ d) (hl : 2 ≤ l)
    (hodd : Odd q) (h8 : 8 * (d + 1) * l ^ 2 ≤ q) :
    let M := 2 * l - 1
    let K := M * (M * d + l) + 1
    1 ≤ l ∧ 1 ≤ K ∧ M ≤ (q - 1) / 2 ∧ M * (M * d + K + l) < 2 * l * K ∧
      2 * (K - 1) + d < q ∧ 2 * K + (M - 1) * d ≤ 2 * q := by
  dsimp only
  set M := 2 * l - 1
  set K := M * (M * d + l) + 1
  have h2M : M + 1 = 2 * l := by omega
  have hM2 : M ^ 2 + 2 * M + 1 = 4 * l ^ 2 := by
    calc M ^ 2 + 2 * M + 1 = (M + 1) ^ 2 := by ring
      _ = 4 * l ^ 2 := by rw [h2M]; ring
  have hMl : M * l + l = 2 * l ^ 2 := by
    calc M * l + l = (M + 1) * l := by ring
      _ = 2 * l ^ 2 := by rw [h2M]; ring
  have hl2 : 2 * l ≤ l ^ 2 := by nlinarith
  have hl2_ge4 : 4 ≤ l ^ 2 := by nlinarith
  have hM2d : 2 * (M ^ 2 * d) + (2 * M) * d < 8 * (d * l ^ 2) := by
    have hmul := congrArg (· * d) hM2
    have hmul' : M ^ 2 * d + 2 * M * d + d = 4 * (d * l ^ 2) := by linear_combination hmul
    have hdl_pos : 4 ≤ d * l ^ 2 := by nlinarith
    omega
  have h8_expand : 8 * (d * l ^ 2) + 8 * l ^ 2 = 8 * (d + 1) * l ^ 2 := by ring
  have hME : M ≤ (q - 1) / 2 := by
    obtain ⟨r, hr⟩ := hodd
    have hdiv : (q - 1) / 2 = r := by omega
    have h16 : 16 * l ^ 2 ≤ 8 * (d + 1) * l ^ 2 := Nat.mul_le_mul_right (l ^ 2) (by omega)
    omega
  have hdim : M * (M * d + K + l) < 2 * l * K := by
    have hid : 2 * l * K = M * (M * d + K + l) + 1 := by
      rw [← h2M]
      calc (M + 1) * K = M * K + (M * (M * d + l) + 1) := by ring
        _ = M * (M * d + K + l) + 1 := by ring
    omega
  have hKdeg : 2 * (K - 1) + d < q := by
    have hK1 : 2 * (K - 1) + d = 2 * (M ^ 2 * d) + 2 * (M * l) + d := by
      have hk : K - 1 = M * (M * d + l) := by omega
      rw [hk]; ring
    have hd_le : d ≤ (2 * M) * d := Nat.le_mul_of_pos_left d (by omega)
    omega
  have hrem : 2 * K + (M - 1) * d ≤ 2 * q := by
    have hK2 : 2 * K + (M - 1) * d = 2 * (M ^ 2 * d) + (M - 1) * d + 2 * (M * l) + 2 := by
      dsimp [K]; ring
    have hm1_le : (M - 1) * d ≤ (2 * M) * d := Nat.mul_le_mul_right d (by omega)
    omega
  exact ⟨by omega, by omega, hME, hdim, hKdeg, hrem⟩

private lemma stepanov_diff_mul_le {d l q a b z : ℕ} (hl : 2 ≤ l) (hodd : Odd q)
    (hpart : a + b + z = q) (hz : z ≤ d)
    (hrem : 2 * ((2 * l - 1) * ((2 * l - 1) * d + l) + 1) + (2 * l - 1 - 1) * d ≤ 2 * q)
    (hstep : (2 * l - 1) * a ≤
      (l - 1) * q + ((q - 1) / 2) * d + ((2 * l - 1) * ((2 * l - 1) * d + l) + 1)) :
    ((2 * l - 1 : ℕ) : ℤ) * ((a : ℤ) - b) ≤ (d + 1 : ℤ) * q := by
  set M := 2 * l - 1
  set K := M * (M * d + l) + 1
  have h2E : 2 * ((q - 1) / 2) = q - 1 := by obtain ⟨r, hr⟩ := hodd; omega
  have hMa : 2 * (M * a) ≤ 2 * ((l - 1) * q) + (q - 1) * d + 2 * K := by
    have hmul2 := Nat.mul_le_mul_left 2 hstep
    have hqd : 2 * (((q - 1) / 2) * d) = (q - 1) * d := by rw [← mul_assoc, h2E]
    omega
  have hsum_ab : M * a + M * b + M * z = M * q := by
    calc M * a + M * b + M * z = M * (a + b + z) := by ring
      _ = M * q := by rw [hpart]
  have hMz : M * z ≤ M * d := Nat.mul_le_mul_left M hz
  have h2l_q : 2 * ((l - 1) * q) + q = M * q := by
    have hMl1 : 2 * (l - 1) + 1 = M := by omega
    calc 2 * ((l - 1) * q) + q = (2 * (l - 1) + 1) * q := by ring
      _ = M * q := by rw [hMl1]
  have hqd2 : (q - 1) * d + M * d = q * d + (M - 1) * d := by
    have hq1 : 1 ≤ q := by obtain ⟨r, hr⟩ := hodd; omega
    have hM1 : 1 ≤ M := by omega
    zify [hq1, hM1]; ring
  have hdq : q * d + 2 * q = (d + 1) * q + q := by ring
  have hlhs : M * a + M * q ≤ M * b + M * q + (d + 1) * q := by
    have h1 := Nat.add_le_add (Nat.add_le_add_right hMa (M * b + q)) hMz
    have hl1 : 2 * (M * a) + (M * b + q) + M * z = M * a + M * q + q := by
      calc 2 * (M * a) + (M * b + q) + M * z = M * a + (M * a + M * b + M * z) + q := by ring
        _ = M * a + M * q + q := by rw [hsum_ab]
    have hr1 : 2 * ((l - 1) * q) + (q - 1) * d + 2 * K + (M * b + q) + M * d =
        M * b + M * q + (q * d + (M - 1) * d + 2 * K) := by
      calc 2 * ((l - 1) * q) + (q - 1) * d + 2 * K + (M * b + q) + M * d
          = M * b + (2 * ((l - 1) * q) + q) + ((q - 1) * d + M * d + 2 * K) := by ring
        _ = M * b + M * q + (q * d + (M - 1) * d + 2 * K) := by rw [h2l_q, hqd2]
    rw [hl1, hr1] at h1
    omega
  zify at hlhs
  linarith

private lemma abs_sum_quadraticChar_eval_le {L : Type*} [Field L] [Fintype L] [DecidableEq L]
    (hchar : ringChar L ≠ 2) {f : L[X]} (hf_monic : f.Monic) (hd : 1 ≤ f.natDegree)
    (hnsq : ¬ IsSquare f) :
    |∑ x : L, (quadraticChar L (f.eval x) : ℝ)| ≤
      4 * (f.natDegree + 1 : ℝ) * Real.sqrt (f.natDegree + 1) * Real.sqrt (Fintype.card L) := by
  set q := Fintype.card L
  set d := f.natDegree
  set S_pos := Finset.univ.filter (fun x : L ↦ quadraticChar L (f.eval x) = 1)
  set S_neg := Finset.univ.filter (fun x : L ↦ quadraticChar L (f.eval x) = -1)
  set S_zero := Finset.univ.filter (fun x : L ↦ quadraticChar L (f.eval x) = 0)
  have hunion1 : Disjoint S_pos S_neg := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion2 : Disjoint (S_pos ∪ S_neg) S_zero := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega,
      Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega⟩
  have hall : S_pos ∪ S_neg ∪ S_zero = Finset.univ := by
    ext x; simp only [S_pos, S_neg, S_zero, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases quadraticChar_isQuadratic L (f.eval x) with h | h | h <;> simp [h]
  have hpart : S_pos.card + S_neg.card + S_zero.card = q := by
    rw [← Finset.card_union_of_disjoint hunion1, ← Finset.card_union_of_disjoint hunion2,
      hall, Finset.card_univ]
  have hsum_int : ∑ x : L, quadraticChar L (f.eval x) = (S_pos.card : ℤ) - S_neg.card := by
    rw [← hall, Finset.sum_union hunion2, Finset.sum_union hunion1,
      Finset.sum_congr (s₁ := S_pos) rfl (fun _ hx ↦ (Finset.mem_filter.mp hx).2),
      Finset.sum_congr (s₁ := S_neg) rfl (fun _ hx ↦ (Finset.mem_filter.mp hx).2),
      Finset.sum_congr (s₁ := S_zero) rfl (fun _ hx ↦ (Finset.mem_filter.mp hx).2),
      Finset.sum_const, Finset.sum_const, Finset.sum_const_zero, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have habs_real : |∑ x : L, (quadraticChar L (f.eval x) : ℝ)| =
      |(S_pos.card : ℝ) - S_neg.card| := by
    have hcast : ∑ x : L, (quadraticChar L (f.eval x) : ℝ) = (S_pos.card : ℝ) - S_neg.card := by
      exact_mod_cast hsum_int
    rw [hcast]
  have hS0_le : S_zero.card ≤ d := by
    have hsub : S_zero ⊆ f.roots.toFinset := fun x hx ↦ by
      rw [Finset.mem_filter] at hx
      rw [Multiset.mem_toFinset, mem_roots hf_monic.ne_zero, IsRoot.def]
      exact quadraticChar_eq_zero_iff.mp hx.2
    exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' f))
  rw [habs_real]
  by_cases hsmall : q < 32 * (d + 1)
  · have htriv : |(S_pos.card : ℝ) - S_neg.card| ≤ q := by
      rw [abs_le]
      have hp_le : (S_pos.card : ℝ) ≤ q := by exact_mod_cast (by omega : S_pos.card ≤ q)
      have hn_le : (S_neg.card : ℝ) ≤ q := by exact_mod_cast (by omega : S_neg.card ≤ q)
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) S_pos.card,
        Nat.cast_nonneg (α := ℝ) S_neg.card]
    have hq_nonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have hd1_nonneg : (0 : ℝ) ≤ d + 1 := by positivity
    have hsq : (q : ℝ) ^ 2 ≤
        (4 * (d + 1 : ℝ) * Real.sqrt (d + 1) * Real.sqrt q) ^ 2 := by
      have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hq_le : (q : ℝ) ≤ 32 * (d + 1 : ℝ) := by exact_mod_cast hsmall.le
      have h32_le : 32 * (d + 1 : ℝ) ≤ 16 * (d + 1 : ℝ) ^ 3 := by
        have hsq_ge : (4 : ℝ) ≤ (d + 1 : ℝ) ^ 2 := by nlinarith
        nlinarith
      calc
        (q : ℝ) ^ 2 = (q : ℝ) * q := sq _
        _ ≤ (32 * (d + 1 : ℝ)) * q := mul_le_mul_of_nonneg_right hq_le hq_nonneg
        _ ≤ (16 * (d + 1 : ℝ) ^ 3) * q := mul_le_mul_of_nonneg_right h32_le hq_nonneg
        _ = (4 * (d + 1 : ℝ) * Real.sqrt (d + 1) * Real.sqrt q) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd1_nonneg, Real.sq_sqrt hq_nonneg]; ring
    have hrhs_nonneg : 0 ≤ 4 * (d + 1 : ℝ) * Real.sqrt (d + 1) * Real.sqrt q := by positivity
    nlinarith [abs_nonneg ((S_pos.card : ℝ) - S_neg.card)]
  · push Not at hsmall
    have hodd_q : Odd q := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hchar)
    have h8d_pos : (0 : ℝ) < 8 * (d + 1 : ℝ) := by positivity
    set t : ℝ := Real.sqrt ((q : ℝ) / (8 * (d + 1 : ℝ)))
    have ht_sq : t ^ 2 = (q : ℝ) / (8 * (d + 1 : ℝ)) :=
      Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) h8d_pos.le)
    have ht_ge_two : 2 ≤ t := by
      rw [Real.le_sqrt (by positivity) (div_nonneg (Nat.cast_nonneg _) h8d_pos.le),
        le_div_iff₀ h8d_pos]
      have hq32 : 32 * (d + 1 : ℝ) ≤ q := by exact_mod_cast hsmall
      linarith
    set l : ℕ := ⌊t⌋₊
    have hl_le_t : (l : ℝ) ≤ t := Nat.floor_le (by positivity)
    have ht_lt_l1 : t < (l : ℝ) + 1 := Nat.lt_floor_add_one t
    have hl_ge_two : 2 ≤ l := (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast ht_ge_two)
    set M : ℕ := 2 * l - 1
    set K : ℕ := M * (M * d + l) + 1
    have hM_gt_t : t < (M : ℝ) := by
      have hMl_real : (l : ℝ) + 1 ≤ M := by exact_mod_cast (show l + 1 ≤ M by omega)
      linarith
    have h8dl_le_q : 8 * (d + 1) * l ^ 2 ≤ q := by
      have hreal : 8 * (d + 1 : ℝ) * (l : ℝ) ^ 2 ≤ q := by
        calc 8 * (d + 1 : ℝ) * (l : ℝ) ^ 2 ≤ 8 * (d + 1 : ℝ) * t ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hl_le_t 2) h8d_pos.le
          _ = q := by rw [ht_sq, mul_div_cancel₀ _ h8d_pos.ne']
      exact_mod_cast hreal
    obtain ⟨hl1, hK1, hME, hdim, hKdeg, hrem⟩ :=
      stepanov_param_bounds hd hl_ge_two hodd_q h8dl_le_q
    have hstep_pos : M * S_pos.card ≤ (l - 1) * q + ((q - 1) / 2) * d + K :=
      stepanov_card_mul_le_of_forall_quadraticChar_eq hchar hf_monic hnsq hl1 hK1 hME hdim hKdeg
        (ε := 1) (by decide)
    have hstep_neg : M * S_neg.card ≤ (l - 1) * q + ((q - 1) / 2) * d + K :=
      stepanov_card_mul_le_of_forall_quadraticChar_eq hchar hf_monic hnsq hl1 hK1 hME hdim hKdeg
        (ε := -1) (by decide)
    have hbound_int : (M : ℤ) * |(S_pos.card : ℤ) - S_neg.card| ≤ (d + 1 : ℤ) * q := by
      rcases le_total (S_pos.card : ℤ) S_neg.card with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        exact stepanov_diff_mul_le hl_ge_two hodd_q (by omega) hS0_le hrem hstep_neg
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact stepanov_diff_mul_le hl_ge_two hodd_q hpart hS0_le hrem hstep_pos
    have hbound_real : (M : ℝ) * |(S_pos.card : ℝ) - S_neg.card| ≤ (d + 1 : ℝ) * q := by
      simpa only [Int.cast_mul, Int.cast_abs, Int.cast_sub, Int.cast_natCast,
        Int.cast_add, Int.cast_one] using Int.cast_mono (R := ℝ) hbound_int
    have ht_pos : 0 < t := by linarith
    have ht_mul : t * |(S_pos.card : ℝ) - S_neg.card| ≤ (d + 1 : ℝ) * q :=
      (mul_le_mul_of_nonneg_right hM_gt_t.le (abs_nonneg _)).trans hbound_real
    have hsq_lhs : (t * |(S_pos.card : ℝ) - S_neg.card|) ^ 2 ≤ ((d + 1 : ℝ) * q) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg ht_pos.le (abs_nonneg _)) ht_mul 2
    rw [mul_pow, ht_sq] at hsq_lhs
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
    have habs_sq : |(S_pos.card : ℝ) - S_neg.card| ^ 2 ≤ 8 * (d + 1 : ℝ) ^ 3 * q := by
      have hmul8 := mul_le_mul_of_nonneg_left hsq_lhs h8d_pos.le
      rw [← mul_assoc, mul_div_cancel₀ _ h8d_pos.ne'] at hmul8
      exact le_of_mul_le_mul_left (by linarith) hq_pos
    have h16_sq : 8 * (d + 1 : ℝ) ^ 3 * q ≤
        (4 * (d + 1 : ℝ) * Real.sqrt (d + 1) * Real.sqrt q) ^ 2 := by
      have hd1_nonneg : (0 : ℝ) ≤ d + 1 := by positivity
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd1_nonneg, Real.sq_sqrt hq_pos.le]
      have hp3 : 0 ≤ (d + 1 : ℝ) ^ 3 * q := mul_nonneg (pow_nonneg hd1_nonneg 3) hq_pos.le
      linarith
    have htot_sq := habs_sq.trans h16_sq
    have hrhs_nonneg : 0 ≤ 4 * (d + 1 : ℝ) * Real.sqrt (d + 1) * Real.sqrt q := by positivity
    nlinarith [abs_nonneg ((S_pos.card : ℝ) - S_neg.card)]

end StepanovBound

/-! ### Section 2: Finite Fields, Monic Polynomials, and Quadratic Reciprocity -/

section BasicAndReciprocity

private lemma two_ne_zero_of_odd_card (F : Type*) [Field F] [Fintype F]
    (hodd : Fintype.card F % 2 = 1) : (2 : F) ≠ 0 := by
  intro h2
  have hord : addOrderOf (1 : F) = 2 := by
    rw [addOrderOf_eq_iff (by decide)]
    refine ⟨by simpa [two_nsmul] using h2, fun m hm0 hm2 ↦ ?_⟩
    interval_cases m
    simp
  have hdvd : 2 ∣ Fintype.card F := hord ▸ addOrderOf_dvd_card (x := (1 : F))
  omega

private lemma ringChar_ne_two_of_odd_card (F : Type*) [Field F] [Fintype F]
    (hodd : Fintype.card F % 2 = 1) : ringChar F ≠ 2 := by
  intro h2
  apply two_ne_zero_of_odd_card F hodd
  have h0 : ((ringChar F : ℕ) : F) = 0 := by
    exact_mod_cast (ringChar.spec F (ringChar F)).mpr dvd_rfl
  simpa [h2] using h0

private lemma sum_fin_C_mul_X_pow_coeff {K : Type} [Field K] {m : ℕ} (c : Fin m → K) (j : ℕ) :
    (∑ i : Fin m, C (c i) * X ^ (i : ℕ)).coeff j =
      if h : j < m then c ⟨j, h⟩ else 0 := by
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro i _ hi
      have hne : j ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : j ≠ (i : ℕ) := fun h ↦ hj (h ▸ i.2)
    simp [hne]

private lemma sum_fin_C_mul_X_pow_degree_lt {K : Type} [Field K] {m : ℕ} (c : Fin m → K) :
    (∑ i : Fin m, C (c i) * X ^ (i : ℕ)).degree < (m : WithBot ℕ) := by
  refine (degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun i _ ↦ ?_
  refine (degree_C_mul_X_pow_le (i : ℕ) (c i)).trans_lt ?_
  exact WithBot.coe_lt_coe.mpr i.2

private lemma mem_monicOfDegree {K : Type} [Field K] [Fintype K] {m : ℕ} {f : K[X]} :
    f ∈ monicOfDegree K m ↔ f.Monic ∧ f.natDegree = m := by
  unfold monicOfDegree
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c, _, rfl⟩
    have hlt : (∑ i : Fin m, C (c i) * X ^ (i : ℕ)).degree < (X ^ m : K[X]).degree := by
      rw [degree_X_pow]
      exact sum_fin_C_mul_X_pow_degree_lt c
    refine ⟨(monic_X_pow m).add_of_left hlt, ?_⟩
    rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
  · rintro ⟨hfm, hfd⟩
    refine ⟨fun i ↦ f.coeff (i : ℕ), Finset.mem_univ _, ?_⟩
    ext j
    rw [coeff_add, coeff_X_pow, sum_fin_C_mul_X_pow_coeff]
    rcases lt_trichotomy j m with hlt | rfl | hgt
    · simp [hlt.ne, hlt]
    · simp [← hfd, hfm.coeff_natDegree]
    · simp [hgt.ne', not_lt.mpr hgt.le, coeff_eq_zero_of_natDegree_lt (hfd.symm ▸ hgt)]

private noncomputable def irredOfDegree (K : Type) [Field K] [Fintype K] (d : ℕ) : Finset K[X] :=
  (monicOfDegree K d).filter Irreducible

private noncomputable def irredsUpTo (K : Type) [Field K] [Fintype K] (m : ℕ) : Finset K[X] :=
  (Finset.Icc 1 m).biUnion (irredOfDegree K)

private lemma mem_irredOfDegree {K : Type} [Field K] [Fintype K] {d : ℕ} {P : K[X]} :
    P ∈ irredOfDegree K d ↔ P.Monic ∧ Irreducible P ∧ P.natDegree = d := by
  rw [irredOfDegree, Finset.mem_filter, mem_monicOfDegree]
  tauto

private lemma mem_irredsUpTo {K : Type} [Field K] [Fintype K] {m : ℕ} {P : K[X]} :
    P ∈ irredsUpTo K m ↔ P.Monic ∧ Irreducible P ∧ 1 ≤ P.natDegree ∧ P.natDegree ≤ m := by
  rw [irredsUpTo, Finset.mem_biUnion]
  constructor
  · rintro ⟨d, hd, hPd⟩
    obtain ⟨hPm, hPi, rfl⟩ := mem_irredOfDegree.mp hPd
    exact ⟨hPm, hPi, (Finset.mem_Icc.mp hd).1, (Finset.mem_Icc.mp hd).2⟩
  · rintro ⟨hPm, hPi, h1, hm⟩
    exact ⟨P.natDegree, Finset.mem_Icc.mpr ⟨h1, hm⟩, mem_irredOfDegree.mpr ⟨hPm, hPi, rfl⟩⟩

private lemma pairwiseDisjoint_irredOfDegree (K : Type) [Field K] [Fintype K] :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (irredOfDegree K) := by
  intro d₁ _ d₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro f hf₁ hf₂
  exact hne ((mem_irredOfDegree.mp hf₁).2.2.symm.trans (mem_irredOfDegree.mp hf₂).2.2)

private noncomputable def polysOfDegreeLt (K : Type) [Field K] [Fintype K] (N : ℕ) : Finset K[X] :=
  Finset.univ.image fun c : Fin N → K ↦ ∑ i : Fin N, C (c i) * X ^ (i : ℕ)

private lemma mem_polysOfDegreeLt {K : Type} [Field K] [Fintype K] {N : ℕ} {r : K[X]} :
    r ∈ polysOfDegreeLt K N ↔ r.degree < (N : WithBot ℕ) := by
  unfold polysOfDegreeLt
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c, _, rfl⟩
    exact sum_fin_C_mul_X_pow_degree_lt c
  · intro hdeg
    refine ⟨fun i ↦ r.coeff (i : ℕ), Finset.mem_univ _, ?_⟩
    ext j
    rw [sum_fin_C_mul_X_pow_coeff]
    split_ifs with hj
    · rfl
    · refine (coeff_eq_zero_of_degree_lt ?_).symm
      exact hdeg.trans_le (by exact_mod_cast le_of_not_gt hj)

private lemma card_polysOfDegreeLt (K : Type) [Field K] [Fintype K] (N : ℕ) :
    (polysOfDegreeLt K N).card = Fintype.card K ^ N := by
  unfold polysOfDegreeLt
  rw [Finset.card_image_of_injective]
  · simp [Fintype.card_pi]
  · intro c₁ c₂ h
    ext i
    have hcoeff := congrArg (fun p : K[X] ↦ p.coeff (i : ℕ)) h
    simp only [sum_fin_C_mul_X_pow_coeff, i.2, ↓reduceDIte] at hcoeff
    exact hcoeff

private lemma monic_of_mem_normalizedFactors {K : Type} [Field K] {f g : K[X]}
    (hg : g ∈ UniqueFactorizationMonoid.normalizedFactors f) : g.Monic := by
  have hg0 : g ≠ 0 := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hg
  have hnorm : normalize g = g := UniqueFactorizationMonoid.normalize_normalized_factor g hg
  have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
  have h1 : g.leadingCoeff = 1 := by
    rw [← hnorm, leadingCoeff_normalize, normalize_eq_one.mpr (isUnit_iff_ne_zero.mpr hlc)]
  exact h1

private lemma natDegree_pos_of_irreducible {K : Type} [Field K] {P : K[X]}
    (hPm : P.Monic) (hPi : Irreducible P) : 0 < P.natDegree := by
  by_contra h0
  have hdeg0 : P.natDegree = 0 := by omega
  have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPm hdeg0
  exact hPi.not_isUnit (hP1 ▸ isUnit_one)

private lemma separable_X_pow_card_pow_sub_X (K : Type) [Field K] [Fintype K]
    {m : ℕ} (hm : 1 ≤ m) :
    (X ^ (Fintype.card K ^ m) - X : K[X]).Separable := by
  obtain ⟨p, _, k, _, hcard⟩ := FiniteField.card' K
  have hcast : ((Fintype.card K ^ m : ℕ) : K) = 0 := by
    rw [hcard, ← pow_mul, Nat.cast_pow, CharP.cast_eq_zero K p,
      zero_pow (Nat.mul_ne_zero k.pos.ne' (by omega))]
  have hderiv : derivative (X ^ (Fintype.card K ^ m) - X : K[X]) = -1 := by
    rw [derivative_sub, derivative_X_pow, derivative_X, hcast, map_zero, zero_mul, zero_sub]
  exact ⟨0, -1, by rw [hderiv]; ring⟩

private lemma chi_one {K : Type} [Field K] (D : K[X]) : chi D (1 : K[X]) = 1 := by
  simp [chi]

private lemma chi_mul {K : Type} [Field K] (D : K[X]) {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    chi D (f * g) = chi D f * chi D g := by
  rw [chi, UniqueFactorizationMonoid.normalizedFactors_mul hf hg,
    Multiset.map_add, Multiset.prod_add]
  rfl

private lemma chi_pow {K : Type} [Field K] (D : K[X]) {f : K[X]} (hf : f ≠ 0) (m : ℕ) :
    chi D (f ^ m) = (chi D f) ^ m := by
  induction m with
  | zero => simp [chi_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, chi_mul D (pow_ne_zero n hf) hf, ih]

private lemma chi_of_monic_irred {K : Type} [Field K] (D : K[X]) {P : K[X]}
    (hPm : P.Monic) (hPi : Irreducible P) :
    chi D P = residueSymbol D P := by
  rw [chi, UniqueFactorizationMonoid.normalizedFactors_irreducible hPi, hPm.normalize_eq_self]
  simp

private lemma residueSymbol_congr {K : Type} [Field K] {Q f₁ f₂ : K[X]} (hdvd : Q ∣ f₁ - f₂) :
    residueSymbol f₁ Q = residueSymbol f₂ Q := by
  unfold residueSymbol
  have hd : Q ∣ f₁ ↔ Q ∣ f₂ := by
    constructor
    · intro h1; have := dvd_sub h1 hdvd; simpa using this
    · intro h2; have := dvd_add h2 hdvd; simpa using this
  have hsq : (∃ g : K[X], Q ∣ g ^ 2 - f₁) ↔ (∃ g : K[X], Q ∣ g ^ 2 - f₂) := by
    constructor
    · rintro ⟨g, hg⟩; refine ⟨g, ?_⟩
      have := dvd_add hg hdvd; simpa [sub_add_sub_cancel] using this
    · rintro ⟨g, hg⟩; refine ⟨g, ?_⟩
      have := dvd_sub hg hdvd; simpa [sub_eq_add_neg, add_assoc] using this
  simp only [hd, hsq]

private lemma chi_congr_left {K : Type} [Field K] {B f₁ f₂ : K[X]}
    (hdvd : B ∣ f₁ - f₂) : chi f₁ B = chi f₂ B := by
  unfold chi
  congr 1
  refine Multiset.map_congr rfl fun Q hQ ↦ ?_
  exact residueSymbol_congr ((UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ).trans hdvd)

private lemma normalizedFactors_ne_zero_of_not_isUnit {K : Type} [Field K] {f : K[X]}
    (hf0 : f ≠ 0) (hnu : ¬ IsUnit f) : UniqueFactorizationMonoid.normalizedFactors f ≠ 0 := by
  intro h0
  have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hf0
  rw [h0, Multiset.prod_zero] at hassoc
  obtain ⟨u, hu⟩ := hassoc
  rw [one_mul] at hu
  exact hnu (hu ▸ u.isUnit)

private lemma chi_mem_values {K : Type} [Field K] (A B : K[X]) :
    chi A B = -1 ∨ chi A B = 0 ∨ chi A B = 1 := by
  unfold chi
  refine Multiset.induction_on (UniqueFactorizationMonoid.normalizedFactors B) ?_ ?_
  · exact Or.inr (Or.inr rfl)
  · intro P t ih
    rw [Multiset.map_cons, Multiset.prod_cons]
    have hP : residueSymbol A P = -1 ∨ residueSymbol A P = 0 ∨ residueSymbol A P = 1 := by
      unfold residueSymbol
      split_ifs <;> simp
    rcases hP with h1 | h1 | h1 <;> rcases ih with h2 | h2 | h2 <;> simp [h1, h2]

private lemma int_eq_of_cast_eq {F : Type*} [Field F] [Fintype F]
    (hodd : Fintype.card F % 2 = 1) {x y : ℤ}
    (hx : x = -1 ∨ x = 0 ∨ x = 1) (hy : y = -1 ∨ y = 0 ∨ y = 1)
    (hcast : (x : F) = (y : F)) : x = y := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card F hodd
  have h1m1 : (1 : F) ≠ -1 := by
    intro h
    apply h2
    calc
      (2 : F) = 1 + 1 := by norm_num
      _ = 1 + -1 := by nth_rw 2 [h]
      _ = 0 := add_neg_cancel 1
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp_all [h1m1.symm]

private lemma norm_adjoinRoot_mk_eq_resultant {K : Type} [Field K] [Fintype K]
    {P : K[X]} (hPm : P.Monic) (hPi : Irreducible P) (D : K[X]) :
    letI : Fact (Irreducible P) := ⟨hPi⟩
    Algebra.norm K (AdjoinRoot.mk P D) = P.resultant D := by
  let _ : Fact (Irreducible P) := ⟨hPi⟩
  let pb := AdjoinRoot.powerBasis hPi.ne_zero
  have _ : FiniteDimensional K (AdjoinRoot P) := pb.finite
  have _ : Algebra.IsAlgebraic K (AdjoinRoot P) := Algebra.IsAlgebraic.of_finite K (AdjoinRoot P)
  let E := AlgebraicClosure K
  apply (algebraMap K E).injective
  rw [Algebra.norm_eq_prod_embeddings K E (AdjoinRoot.mk P D)]
  have hPsep : P.Separable := PerfectField.separable_of_irreducible hPi
  have hnodup : (P.aroots E).Nodup := Polynomial.nodup_roots hPsep.map
  let s : Finset E := (P.aroots E).toFinset
  let e : (AdjoinRoot P →ₐ[K] E) ≃ s :=
    (AdjoinRoot.equiv E K P hPi.ne_zero).trans
      (Equiv.subtypeEquivRight fun x ↦ (Multiset.mem_toFinset).symm)
  have he_apply : ∀ σ : AdjoinRoot P →ₐ[K] E, (e σ : E) = σ (AdjoinRoot.root P) := fun σ ↦ by
    simp [e, AdjoinRoot.equiv, AdjoinRoot.powerBasis_gen]
  have hσ_mk : ∀ σ : AdjoinRoot P →ₐ[K] E,
      σ (AdjoinRoot.mk P D) = (D.map (algebraMap K E)).eval (e σ : E) := fun σ ↦ by
    rw [he_apply, ← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map]
  have hlhs : ∏ σ : AdjoinRoot P →ₐ[K] E, σ (AdjoinRoot.mk P D) =
      ((P.map (algebraMap K E)).roots.map (D.map (algebraMap K E)).eval).prod := by
    calc
      ∏ σ : AdjoinRoot P →ₐ[K] E, σ (AdjoinRoot.mk P D)
        = ∏ σ : AdjoinRoot P →ₐ[K] E, (D.map (algebraMap K E)).eval (e σ : E) := by
          refine Finset.prod_congr rfl fun σ _ ↦ hσ_mk σ
      _ = ∏ r : s, (D.map (algebraMap K E)).eval (r : E) :=
          Fintype.prod_equiv e _ _ (fun _ ↦ rfl)
      _ = ∏ r ∈ s, (D.map (algebraMap K E)).eval r :=
          Finset.prod_coe_sort s (fun r ↦ (D.map (algebraMap K E)).eval r)
      _ = (s.val.map (D.map (algebraMap K E)).eval).prod := Finset.prod_eq_multiset_prod _ _
      _ = ((P.map (algebraMap K E)).roots.map (D.map (algebraMap K E)).eval).prod := by
          simp [s, Multiset.dedup_eq_self.mpr hnodup]
  rw [hlhs]
  change ((P.map (algebraMap K E)).roots.map (D.map (algebraMap K E)).eval).prod =
    algebraMap K E (P.resultant D P.natDegree D.natDegree)
  rw [← Polynomial.resultant_map_map,
    ← Polynomial.natDegree_map_eq_of_injective (algebraMap K E).injective (p := P),
    ← Polynomial.natDegree_map_eq_of_injective (algebraMap K E).injective (p := D),
    Polynomial.resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _),
    (hPm.map (algebraMap K E)).leadingCoeff, one_pow, one_mul]

private lemma cast_residueSymbol_eq_resultant_pow {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) {P : K[X]} (hPm : P.Monic) (hPi : Irreducible P) (D : K[X]) :
    ((residueSymbol D P : ℤ) : K) = (P.resultant D) ^ ((Fintype.card K - 1) / 2) := by
  have hq_gt : 1 < Fintype.card K := Fintype.one_lt_card
  have hq_ge5 : 5 ≤ Fintype.card K := by omega
  have h2dvd : 2 ∣ Fintype.card K - 1 := by omega
  let _ : Fact (Irreducible P) := ⟨hPi⟩
  let L := AdjoinRoot P
  let pb := AdjoinRoot.powerBasis hPi.ne_zero
  let _ : Fintype L := Fintype.ofEquiv (Fin pb.dim → K) pb.basis.equivFun.toEquiv.symm
  have hcardL : Fintype.card L = Fintype.card K ^ P.natDegree := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin,
      AdjoinRoot.powerBasis_dim]
  have hdeg_pos : 0 < P.natDegree := natDegree_pos_of_irreducible hPm hPi
  have hcardL_ge5 : 5 ≤ Fintype.card L := by
    rw [hcardL]
    exact le_trans hq_ge5 (Nat.le_self_pow hdeg_pos.ne' (Fintype.card K))
  have hcardL_odd : Fintype.card L % 2 = 1 := by
    rw [hcardL, Nat.pow_mod, show Fintype.card K % 2 = 1 by omega, one_pow]
    rfl
  have hcharL : ringChar L ≠ 2 := ringChar_ne_two_of_odd_card L hcardL_odd
  let x : L := AdjoinRoot.mk P D
  let r : K := (P.resultant D) ^ ((Fintype.card K - 1) / 2)
  have hexp :
      ((Nat.card L - 1) / (Nat.card K - 1)) * ((Fintype.card K - 1) / 2) =
        Fintype.card L / 2 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hdvd_pow : Fintype.card K - 1 ∣ Fintype.card L - 1 := by
      rw [hcardL]
      exact Nat.sub_one_dvd_pow_sub_one (Fintype.card K) P.natDegree
    have hmul : 2 * (((Fintype.card L - 1) / (Fintype.card K - 1)) *
        ((Fintype.card K - 1) / 2)) = Fintype.card L - 1 := by
      calc
        2 * (((Fintype.card L - 1) / (Fintype.card K - 1)) * ((Fintype.card K - 1) / 2))
          = ((Fintype.card L - 1) / (Fintype.card K - 1)) * (2 * ((Fintype.card K - 1) / 2)) := by
            ring
        _ = ((Fintype.card L - 1) / (Fintype.card K - 1)) * (Fintype.card K - 1) := by
            rw [Nat.mul_div_cancel' h2dvd]
        _ = Fintype.card L - 1 := Nat.div_mul_cancel hdvd_pow
    omega
  have hmap : algebraMap K L r = x ^ (Fintype.card L / 2) := by
    calc
      algebraMap K L r
        = (algebraMap K L (P.resultant D)) ^ ((Fintype.card K - 1) / 2) := map_pow _ _ _
      _ = (algebraMap K L (Algebra.norm K x)) ^ ((Fintype.card K - 1) / 2) := by
          rw [norm_adjoinRoot_mk_eq_resultant hPm hPi D]
      _ = (x ^ ((Nat.card L - 1) / (Nat.card K - 1))) ^ ((Fintype.card K - 1) / 2) := by
          rw [FiniteField.algebraMap_norm_eq_pow]
      _ = x ^ (((Nat.card L - 1) / (Nat.card K - 1)) * ((Fintype.card K - 1) / 2)) := by
          rw [← pow_mul]
      _ = x ^ (Fintype.card L / 2) := by rw [hexp]
  unfold residueSymbol
  by_cases hdvd : P ∣ D
  · rw [if_pos hdvd, Int.cast_zero]
    have hx0 : x = 0 := AdjoinRoot.mk_eq_zero.mpr hdvd
    apply (algebraMap K L).injective
    rw [map_zero, hmap, hx0, zero_pow (by omega)]
  · rw [if_neg hdvd]
    have hxne : x ≠ 0 := mt AdjoinRoot.mk_eq_zero.mp hdvd
    have hrsq : r ^ 2 = 1 := by
      apply (algebraMap K L).injective
      rw [map_pow, map_one, hmap, ← pow_mul, show Fintype.card L / 2 * 2 = Fintype.card L - 1 by omega]
      exact FiniteField.pow_card_sub_one_eq_one x hxne
    have hrcases : r = 1 ∨ r = -1 := sq_eq_one_iff.mp hrsq
    have hsq_iff : (∃ g : K[X], P ∣ g ^ 2 - D) ↔ IsSquare x := by
      constructor
      · rintro ⟨g, hg⟩
        refine ⟨AdjoinRoot.mk P g, ?_⟩
        have hsub : AdjoinRoot.mk P (g ^ 2 - D) = 0 := AdjoinRoot.mk_eq_zero.mpr hg
        rw [map_sub, map_pow, sub_eq_zero] at hsub
        simpa [x, sq] using hsub.symm
      · rintro ⟨u, hu⟩
        obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective u
        refine ⟨g, AdjoinRoot.mk_eq_zero.mp ?_⟩
        rw [map_sub, map_pow, sub_eq_zero]
        simpa [x, sq] using hu.symm
    by_cases hsq : ∃ g : K[X], P ∣ g ^ 2 - D
    · rw [if_pos hsq, Int.cast_one]
      have hxpow : x ^ (Fintype.card L / 2) = 1 :=
        (FiniteField.isSquare_iff hcharL hxne).mp (hsq_iff.mp hsq)
      apply (algebraMap K L).injective
      rw [map_one, hmap, hxpow]
    · rw [if_neg hsq, Int.cast_neg, Int.cast_one]
      have hxpow : x ^ (Fintype.card L / 2) ≠ 1 :=
        mt (FiniteField.isSquare_iff hcharL hxne).mpr (mt hsq_iff.mpr hsq)
      rcases hrcases with hr1 | hrm1
      · exfalso
        apply hxpow
        rw [← hmap, hr1, map_one]
      · exact hrm1.symm

private lemma cast_chi_eq_resultant_pow {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) (A : K[X]) {B : K[X]} (hB : B.Monic) :
    ((chi A B : ℤ) : K) = (B.resultant A) ^ ((Fintype.card K - 1) / 2) := by
  have hprod : (UniqueFactorizationMonoid.normalizedFactors B).prod = B := by
    have h := Polynomial.leadingCoeff_mul_prod_normalizedFactors B
    rwa [hB.leadingCoeff, C_1, one_mul] at h
  have hmem : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors B, P.Monic ∧ Irreducible P := by
    intro P hP
    have hiff := (Polynomial.mem_normalizedFactors_iff hB.ne_zero).mp hP
    exact ⟨hiff.2.1, hiff.1⟩
  have hind : ∀ s : Multiset K[X], (∀ P ∈ s, P.Monic ∧ Irreducible P) →
      (((s.map (residueSymbol A)).prod : ℤ) : K) =
        (s.prod.resultant A) ^ ((Fintype.card K - 1) / 2) := by
    intro s
    refine Multiset.induction_on s ?_ ?_
    · intro _
      change ((1 : ℤ) : K) =
        ((1 : K[X]).resultant A (1 : K[X]).natDegree A.natDegree) ^ ((Fintype.card K - 1) / 2)
      simp
    · intro P t ih hs
      have hP : P.Monic ∧ Irreducible P := hs P (Multiset.mem_cons_self P t)
      have ht : ∀ Q ∈ t, Q.Monic ∧ Irreducible Q :=
        fun Q hQ ↦ hs Q (Multiset.mem_cons_of_mem hQ)
      have ht_monic : t.prod.Monic := by
        simpa using Polynomial.monic_multiset_prod_of_monic t id (fun Q hQ ↦ (ht Q hQ).1)
      rw [Multiset.map_cons, Multiset.prod_cons, Int.cast_mul,
        cast_residueSymbol_eq_resultant_pow hq hP.1 hP.2 A, ih ht, ← mul_pow,
        Multiset.prod_cons]
      congr 1
      change P.resultant A P.natDegree A.natDegree * t.prod.resultant A t.prod.natDegree A.natDegree =
        (P * t.prod).resultant A (P * t.prod).natDegree A.natDegree
      rw [hP.1.natDegree_mul ht_monic]
      exact (Polynomial.resultant_mul_left P t.prod A A.natDegree le_rfl).symm
  unfold chi
  have h := hind (UniqueFactorizationMonoid.normalizedFactors B) hmem
  rw [hprod] at h
  exact h

private lemma quad_reciprocity {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) {A B : K[X]} (hA : A.Monic) (hB : B.Monic) :
    chi A B = chi B A := by
  refine int_eq_of_cast_eq (F := K) (by omega) (chi_mem_values A B) (chi_mem_values B A) ?_
  rw [cast_chi_eq_resultant_pow hq A hB, cast_chi_eq_resultant_pow hq B hA]
  change (B.resultant A B.natDegree A.natDegree) ^ ((Fintype.card K - 1) / 2) =
    (A.resultant B A.natDegree B.natDegree) ^ ((Fintype.card K - 1) / 2)
  rw [Polynomial.resultant_comm B A B.natDegree A.natDegree, mul_pow, ← pow_mul]
  have hdiv : (Fintype.card K - 1) / 2 = 2 * ((Fintype.card K - 1) / 4) := by omega
  rw [hdiv,
    show B.natDegree * A.natDegree * (2 * ((Fintype.card K - 1) / 4)) =
      2 * (B.natDegree * A.natDegree * ((Fintype.card K - 1) / 4)) by ring,
    pow_mul, neg_one_sq, one_pow, one_mul]

end BasicAndReciprocity

/-! ### Section 3: Trace Identity and Stepanov Upper Bound for `S_k` -/

section TraceIdentity

private noncomputable def primePowerSum {K : Type} [Field K] [Fintype K] (D : K[X]) (k : ℕ) : ℤ :=
  ∑ d ∈ k.divisors, ∑ P ∈ irredOfDegree K d, (d : ℤ) * (chi D P) ^ (k / d)

private lemma pow_card_pow_eq_self {K : Type} [Field K] [Fintype K] (a : K) :
    ∀ k : ℕ, a ^ (Fintype.card K ^ k) = a
  | 0 => by simp
  | k + 1 => by rw [pow_succ, pow_mul, pow_card_pow_eq_self a k, FiniteField.pow_card]

private lemma geom_sum_odd_parity {b : ℕ} (hb : Odd b) :
    ∀ m : ℕ, (∑ j ∈ Finset.range m, b ^ j) % 2 = m % 2
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, Nat.add_mod, geom_sum_odd_parity hb m]
    have hpow : b ^ m % 2 = 1 := Nat.odd_iff.mp (hb.pow)
    rw [hpow]
    omega

private lemma geom_sum_mul_sub_one_nat (b : ℕ) (hb : 1 ≤ b) :
    ∀ m : ℕ, (b - 1) * (∑ j ∈ Finset.range m, b ^ j) = b ^ m - 1
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, mul_add, geom_sum_mul_sub_one_nat b hb m]
    have hbm : 1 ≤ b ^ m := Nat.one_le_pow m b hb
    zify [hb, hbm, Nat.one_le_pow (m + 1) b hb]
    rw [pow_succ]
    ring

private lemma residueSymbol_eq_quadraticChar_adjoinRoot {K : Type} [Field K] [Fintype K]
    {P : K[X]} (hPm : P.Monic) (hPi : Irreducible P) (D : K[X]) :
    letI : Fact (Irreducible P) := ⟨hPi⟩
    letI : Fintype (AdjoinRoot P) :=
      Fintype.ofEquiv (Fin (AdjoinRoot.powerBasis hPm.ne_zero).dim → K)
        (AdjoinRoot.powerBasis hPm.ne_zero).basis.equivFun.toEquiv.symm
    residueSymbol D P = quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P D) := by
  let _ : Fact (Irreducible P) := ⟨hPi⟩
  let E := AdjoinRoot P
  let pb := AdjoinRoot.powerBasis hPm.ne_zero
  let _ : Fintype E := Fintype.ofEquiv (Fin pb.dim → K) pb.basis.equivFun.toEquiv.symm
  change residueSymbol D P = quadraticCharFun E (AdjoinRoot.mk P D)
  unfold residueSymbol quadraticCharFun
  have hz : P ∣ D ↔ AdjoinRoot.mk P D = 0 := AdjoinRoot.mk_eq_zero.symm
  have hsq : (∃ g : K[X], P ∣ g ^ 2 - D) ↔ IsSquare (AdjoinRoot.mk P D) := by
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨AdjoinRoot.mk P g, ?_⟩
      have heq : AdjoinRoot.mk P (g ^ 2) = AdjoinRoot.mk P D := AdjoinRoot.mk_eq_mk.mpr hg
      rw [map_pow, sq] at heq
      exact heq.symm
    · rintro ⟨a, ha⟩
      obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
      refine ⟨g, AdjoinRoot.mk_eq_mk.mp ?_⟩
      rw [map_pow, sq, ha]
  simp only [hz, hsq]

private lemma quadraticChar_lift_eq_pow {K L : Type} [Field K] [Fintype K]
    [Field L] [Fintype L] [Algebra K L]
    (hq : Fintype.card K % 4 = 1) {k d : ℕ} (hk : 0 < k) (hd : d ∣ k)
    (hcardL : Fintype.card L = Fintype.card K ^ k)
    {P : K[X]} (hPm : P.Monic) (hPi : Irreducible P) (hPd : P.natDegree = d)
    {x : L} (hx : aeval x P = 0) (D : K[X]) :
    quadraticChar L (aeval x D) = (chi D P) ^ (k / d) := by
  let _ : Fact (Irreducible P) := ⟨hPi⟩
  let E := AdjoinRoot P
  let pb := AdjoinRoot.powerBasis hPm.ne_zero
  let _ : Fintype E := Fintype.ofEquiv (Fin pb.dim → K) pb.basis.equivFun.toEquiv.symm
  have hcardE : Fintype.card E = Fintype.card K ^ d := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_pi]
    simp [pb, AdjoinRoot.powerBasis_dim, hPd]
  have hoddK : Odd (Fintype.card K) := ⟨Fintype.card K / 2, by omega⟩
  have hoddE : Odd (Fintype.card E) := by rw [hcardE]; exact hoddK.pow
  have hoddL : Odd (Fintype.card L) := by rw [hcardL]; exact hoddK.pow
  have hcharE : ringChar E ≠ 2 := ringChar_ne_two_of_odd_card E (Nat.odd_iff.mp hoddE)
  have hcharL : ringChar L ≠ 2 := ringChar_ne_two_of_odd_card L (Nat.odd_iff.mp hoddL)
  have hchi_eq : chi D P = quadraticChar E (AdjoinRoot.mk P D) := by
    rw [chi_of_monic_irred D hPm hPi]
    exact residueSymbol_eq_quadraticChar_adjoinRoot hPm hPi D
  rw [hchi_eq]
  have hx_eval₂ : eval₂ (algebraMap K L) x P = 0 := by simpa [aeval_def] using hx
  let φ : E →+* L := AdjoinRoot.lift (algebraMap K L) x hx_eval₂
  have hφ_mk : φ (AdjoinRoot.mk P D) = aeval x D := by
    rw [aeval_def]
    exact AdjoinRoot.lift_mk (f := P) hx_eval₂ D
  rw [← hφ_mk]
  set a : E := AdjoinRoot.mk P D
  have hd_pos : 0 < d := hPd ▸ natDegree_pos_of_irreducible hPm hPi
  have hkd_pos : 0 < k / d := Nat.div_pos (Nat.le_of_dvd hk hd) hd_pos
  by_cases ha0 : a = 0
  · rw [ha0, map_zero, quadraticChar_zero, quadraticChar_zero, zero_pow hkd_pos.ne']
  · have hφa0 : φ a ≠ 0 := by
      intro h0
      exact ha0 (φ.injective (h0.trans (map_zero φ).symm))
    have hεE : quadraticChar E a = -1 ∨ quadraticChar E a = 1 := by
      rcases quadraticChar_isQuadratic E a with h0 | h1 | hm1
      · exact False.elim (ha0 (quadraticChar_eq_zero_iff.mp h0))
      · exact Or.inr h1
      · exact Or.inl hm1
    have hεL : quadraticChar L (φ a) = -1 ∨ quadraticChar L (φ a) = 0 ∨
        quadraticChar L (φ a) = 1 := by
      rcases quadraticChar_isQuadratic L (φ a) with h | h | h <;> simp [h]
    have hpow_vals : (quadraticChar E a) ^ (k / d) = -1 ∨ (quadraticChar E a) ^ (k / d) = 0 ∨
        (quadraticChar E a) ^ (k / d) = 1 := by
      rcases hεE with hm1 | h1
      · rw [hm1]
        rcases Nat.even_or_odd (k / d) with hev | hod
        · exact Or.inr (Or.inr hev.neg_one_pow)
        · exact Or.inl hod.neg_one_pow
      · rw [h1, one_pow]; exact Or.inr (Or.inr rfl)
    refine int_eq_of_cast_eq (F := L) (Nat.odd_iff.mp hoddL) hεL hpow_vals ?_
    set q := Fintype.card K
    set b := q ^ d
    set m := k / d
    set M := ∑ j ∈ Finset.range m, b ^ j
    have hbm : b ^ m = q ^ k := by
      rw [← pow_mul, Nat.mul_div_cancel' hd]
    have hb1 : 1 ≤ b := Nat.one_le_pow d q Fintype.card_pos
    have hodd_b : Odd b := hoddK.pow
    have hgeom : (b - 1) * M = q ^ k - 1 := by
      rw [← hbm]
      exact geom_sum_mul_sub_one_nat b hb1 m
    have hdiv_eq : Fintype.card L / 2 = (Fintype.card E / 2) * M := by
      rw [hcardL, hcardE]
      have h2b : 2 * (b / 2) = b - 1 := by obtain ⟨r, hr⟩ := hodd_b; omega
      have h2qk : 2 * (q ^ k / 2) = q ^ k - 1 := by
        obtain ⟨r, hr⟩ := hoddK.pow (n := k); omega
      have hmul2 : 2 * ((b / 2) * M) = 2 * (q ^ k / 2) := by
        calc 2 * ((b / 2) * M) = (2 * (b / 2)) * M := by ring
          _ = (b - 1) * M := by rw [h2b]
          _ = q ^ k - 1 := hgeom
          _ = 2 * (q ^ k / 2) := h2qk.symm
      omega
    have hparity : M % 2 = m % 2 := geom_sum_odd_parity hodd_b m
    have hpow_int : (quadraticChar E a) ^ M = (quadraticChar E a) ^ m := by
      rcases hεE with hm1 | h1
      · rw [hm1]
        rcases Nat.even_or_odd m with hm_ev | hm_od
        · have hM_ev : Even M := Nat.even_iff.mpr (by rw [hparity]; exact Nat.even_iff.mp hm_ev)
          rw [hM_ev.neg_one_pow, hm_ev.neg_one_pow]
        · have hM_od : Odd M := Nat.odd_iff.mpr (by rw [hparity]; exact Nat.odd_iff.mp hm_od)
          rw [hM_od.neg_one_pow, hm_od.neg_one_pow]
      · rw [h1, one_pow, one_pow]
    calc
      ((quadraticChar L (φ a) : ℤ) : L)
          = (φ a) ^ (Fintype.card L / 2) := quadraticChar_eq_pow_of_char_ne_two' hcharL (φ a)
      _ = ((φ a) ^ (Fintype.card E / 2)) ^ M := by rw [hdiv_eq, pow_mul]
      _ = (φ (a ^ (Fintype.card E / 2))) ^ M := by rw [map_pow]
      _ = (φ ((quadraticChar E a : ℤ) : E)) ^ M := by
          rw [← quadraticChar_eq_pow_of_char_ne_two' hcharE a]
      _ = (((quadraticChar E a : ℤ) : L)) ^ M := by rw [map_intCast]
      _ = (((quadraticChar E a) ^ M : ℤ) : L) := by rw [Int.cast_pow]
      _ = (((quadraticChar E a) ^ m : ℤ) : L) := by rw [hpow_int]

private lemma exists_splitting_extension_card {K : Type} [Field K] [Fintype K]
    {k : ℕ} (hk : 0 < k) :
    let Fk : K[X] := X ^ (Fintype.card K ^ k) - X
    ∃ (_ : Fintype Fk.SplittingField),
      Fintype.card Fk.SplittingField = Fintype.card K ^ k := by
  let Fk : K[X] := X ^ (Fintype.card K ^ k) - X
  let L := Fk.SplittingField
  have hfin : Finite L := Module.finite_of_finite K
  let _ : Fintype L := Fintype.ofFinite L
  refine ⟨inferInstance, ?_⟩
  set q := Fintype.card K
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqk_gt : 1 < q ^ k := Nat.one_lt_pow hk.ne' hq2
  have hFk_monic : Fk.Monic := (monic_X_pow (q ^ k)).sub_of_left
    (by rw [degree_X, degree_X_pow]; exact_mod_cast hqk_gt)
  have hFk_deg : Fk.natDegree = q ^ k := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hqk_gt), natDegree_X_pow]
  set p := ringChar K
  have hp : p.Prime := CharP.char_is_prime K p
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, _, hs⟩ := FiniteField.card K p
  have hq_eq : q = p ^ (s : ℕ) := hs
  have hcharL : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  let R : Subalgebra K L :=
    { carrier := {x : L | x ^ (q ^ k) = x}
      mul_mem' := fun hx hy ↦ by
        show ( _ * _ ) ^ (q ^ k) = _
        rw [mul_pow, hx, hy]
      one_mem' := by show (1 : L) ^ (q ^ k) = 1; exact one_pow _
      add_mem' := fun hx hy ↦ by
        show (_ + _) ^ (q ^ k) = _
        rw [hq_eq, ← pow_mul, add_pow_char_pow, pow_mul, ← hq_eq, hx, hy]
      zero_mem' := by show (0 : L) ^ (q ^ k) = 0; exact zero_pow (by positivity)
      algebraMap_mem' := fun a ↦ by
        show (algebraMap K L a) ^ (q ^ k) = algebraMap K L a
        rw [← map_pow, pow_card_pow_eq_self a k] }
  have hroot_le : Fk.rootSet L ⊆ (R : Set L) := fun x hx ↦ by
    have haev : aeval x Fk = 0 := (mem_rootSet.mp hx).2
    show x ^ (q ^ k) = x
    have hsub : x ^ (q ^ k) - x = 0 := by simpa [Fk] using haev
    exact sub_eq_zero.mp hsub
  have hR_top : R = ⊤ := eq_top_iff.mpr ((SplittingField.adjoin_rootSet Fk) ▸
    Algebra.adjoin_le hroot_le)
  have hall_pow : ∀ x : L, x ^ (q ^ k) = x := fun x ↦ by
    have hx : x ∈ R := hR_top ▸ Algebra.mem_top
    exact hx
  let FkL : L[X] := Fk.map (algebraMap K L)
  have hFkL_sep : FkL.Separable := (separable_X_pow_card_pow_sub_X K hk).map
  have hFkL_nodup : FkL.roots.Nodup := Polynomial.nodup_roots hFkL_sep
  have hFkL_splits : FkL.Splits := SplittingField.splits Fk
  have hFkL_ne : FkL ≠ 0 := (hFk_monic.map (algebraMap K L)).ne_zero
  have hFkL_roots_univ : FkL.roots.toFinset = Finset.univ := by
    ext x
    simp only [Multiset.mem_toFinset, mem_roots hFkL_ne, IsRoot.def, Finset.mem_univ, iff_true]
    have hx_pow : x ^ Fintype.card K ^ k = x := hall_pow x
    simp [FkL, Fk, hx_pow]
  calc Fintype.card L = (Finset.univ : Finset L).card := Finset.card_univ.symm
    _ = FkL.roots.toFinset.card := by rw [hFkL_roots_univ]
    _ = FkL.roots.card := Multiset.toFinset_card_of_nodup hFkL_nodup
    _ = FkL.natDegree := hFkL_splits.natDegree_eq_card_roots.symm
    _ = Fk.natDegree := Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective Fk
    _ = q ^ k := hFk_deg

private lemma trace_identity_over_extension {K L : Type} [Field K] [Fintype K]
    [Field L] [Fintype L] [Algebra K L]
    (hq : Fintype.card K % 4 = 1) {k : ℕ} (hk : 0 < k)
    (hcardL : Fintype.card L = Fintype.card K ^ k) (D : K[X]) :
    primePowerSum D k = ∑ x : L, quadraticChar L ((D.map (algebraMap K L)).eval x) := by
  set q := Fintype.card K
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqk_gt : 1 < q ^ k := Nat.one_lt_pow hk.ne' hq2
  let Fk : K[X] := X ^ (q ^ k) - X
  have hFk_monic : Fk.Monic := (monic_X_pow (q ^ k)).sub_of_left
    (by rw [degree_X, degree_X_pow]; exact_mod_cast hqk_gt)
  let FkL : L[X] := Fk.map (algebraMap K L)
  have hFkL_ne : FkL ≠ 0 := (hFk_monic.map (algebraMap K L)).ne_zero
  have hFkL_sep : FkL.Separable := (separable_X_pow_card_pow_sub_X K hk).map
  have hFkL_splits : FkL.Splits := by
    have hprod_dvd : (∏ a : L, (X - C a)) ∣ FkL := by
      refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦ ?_) (fun a _ ↦ ?_)
      · exact (Polynomial.irreducible_X_sub_C a).coprime_iff_not_dvd.mpr fun hdvd ↦ by
          have hroot := Polynomial.dvd_iff_isRoot.mp hdvd
          simp [IsRoot.def, sub_eq_zero] at hroot
          exact hab hroot
      · rw [Polynomial.dvd_iff_isRoot, IsRoot.def]
        simp [FkL, Fk, ← hcardL, FiniteField.pow_card]
    have hprod_monic : (∏ a : L, (X - C a)).Monic :=
      monic_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a
    have hprod_deg : (∏ a : L, (X - C a)).natDegree = q ^ k := by
      rw [natDegree_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a]
      simp [hcardL]
    have hFkL_monic : FkL.Monic := hFk_monic.map (algebraMap K L)
    have hFkL_deg : FkL.natDegree = q ^ k := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective,
        natDegree_sub_eq_left_of_natDegree_lt (by simpa using hqk_gt), natDegree_X_pow]
    have heq : FkL = ∏ a : L, (X - C a) := by
      obtain ⟨Q, hQ⟩ := hprod_dvd
      have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hFkL_ne)
      have hQdeg : Q.natDegree = 0 := by
        have hsum := natDegree_mul hprod_monic.ne_zero hQ0
        rw [← hQ, hFkL_deg, hprod_deg] at hsum
        omega
      have hQlc : Q.leadingCoeff = 1 := by
        have hlc := congrArg leadingCoeff hQ
        rw [hFkL_monic.leadingCoeff, leadingCoeff_mul, hprod_monic.leadingCoeff, one_mul] at hlc
        exact hlc.symm
      have hQ1 : Q = 1 := eq_one_of_monic_natDegree_zero hQlc hQdeg
      rw [hQ, hQ1, mul_one]
    rw [heq]
    exact Splits.prod fun a _ ↦ Splits.X_sub_C a
  have hfin : FiniteDimensional K L := Module.Finite.of_finite
  let S_irred : Finset K[X] := k.divisors.biUnion (irredOfDegree K)
  have hmaps : ∀ x ∈ (Finset.univ : Finset L), minpoly K x ∈ S_irred := fun x _ ↦ by
    have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
    have hPm : (minpoly K x).Monic := minpoly.monic hint
    have hPi : Irreducible (minpoly K x) := minpoly.irreducible hint
    have haev : aeval x Fk = 0 := by
      simp [Fk, ← hcardL, FiniteField.pow_card]
    have hdvd : minpoly K x ∣ X ^ (Nat.card K) ^ k - X := by
      rw [Nat.card_eq_fintype_card]
      exact minpoly.dvd K x haev
    have hd_dvd : (minpoly K x).natDegree ∣ k :=
      hPi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr hdvd
    exact Finset.mem_biUnion.mpr ⟨(minpoly K x).natDegree,
      Nat.mem_divisors.mpr ⟨hd_dvd, hk.ne'⟩,
      mem_irredOfDegree.mpr ⟨hPm, hPi, rfl⟩⟩
  have hpart : ∑ x : L, quadraticChar L ((D.map (algebraMap K L)).eval x) =
      ∑ P ∈ S_irred, ∑ x ∈ Finset.univ.filter (fun x : L ↦ minpoly K x = P),
        quadraticChar L ((D.map (algebraMap K L)).eval x) :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  rw [hpart, Finset.sum_biUnion fun d₁ _ d₂ _ hne ↦
    pairwiseDisjoint_irredOfDegree K trivial trivial hne, primePowerSum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  obtain ⟨hPm, hPi, hPd⟩ := mem_irredOfDegree.mp hP
  have hfib_eq : Finset.univ.filter (fun x : L ↦ minpoly K x = P) =
      (P.map (algebraMap K L)).roots.toFinset := by
    have hPL_ne : P.map (algebraMap K L) ≠ 0 := (hPm.map (algebraMap K L)).ne_zero
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset,
      mem_roots hPL_ne, IsRoot.def]
    constructor
    · intro hmin
      rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def, ← hmin]
      exact minpoly.aeval K x
    · intro hev
      have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
      have haev : aeval x P = 0 := by rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      have hdvd : minpoly K x ∣ P := minpoly.dvd K x haev
      exact eq_of_monic_of_associated (minpoly.monic hint) hPm
        ((minpoly.irreducible hint).associated_of_dvd hPi hdvd)
  have hP_dvd_Fk : P ∣ Fk := by
    have h := hPi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (hPd.symm ▸ hd_dvd)
    rwa [Nat.card_eq_fintype_card] at h
  have hPL_dvd : P.map (algebraMap K L) ∣ FkL := Polynomial.map_dvd (algebraMap K L) hP_dvd_Fk
  have hPL_splits : (P.map (algebraMap K L)).Splits := hFkL_splits.of_dvd hFkL_ne hPL_dvd
  have hPL_sep : (P.map (algebraMap K L)).Separable :=
    (PerfectField.separable_of_irreducible hPi).map
  have hfib_card : (Finset.univ.filter (fun x : L ↦ minpoly K x = P)).card = d := by
    rw [hfib_eq, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hPL_sep),
      ← hPL_splits.natDegree_eq_card_roots,
      Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective, hPd]
  have hconst : ∀ x ∈ Finset.univ.filter (fun x : L ↦ minpoly K x = P),
      quadraticChar L ((D.map (algebraMap K L)).eval x) = (chi D P) ^ (k / d) := fun x hx ↦ by
    have hmin : minpoly K x = P := (Finset.mem_filter.mp hx).2
    have haev : aeval x P = 0 := hmin ▸ minpoly.aeval K x
    rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
    exact quadraticChar_lift_eq_pow hq hk hd_dvd hcardL hPm hPi hPd haev D
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfib_card, nsmul_eq_mul]

private lemma abs_primePowerSum_le_stepanov {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) {D : K[X]} (hDm : D.Monic) (hDs : Squarefree D)
    (hDpos : 0 < D.natDegree) {k : ℕ} (hk : 0 < k) :
    |(primePowerSum D k : ℝ)| ≤
      4 * (D.natDegree + 1 : ℝ) * Real.sqrt (D.natDegree + 1) *
        Real.sqrt (Fintype.card K) ^ k := by
  let Fk : K[X] := X ^ (Fintype.card K ^ k) - X
  let L := Fk.SplittingField
  obtain ⟨hfinL, hcardL⟩ := exists_splitting_extension_card (K := K) hk
  let _ : Fintype L := hfinL
  have hoddK : Odd (Fintype.card K) := ⟨Fintype.card K / 2, by omega⟩
  have hoddL : Odd (Fintype.card L) := by rw [hcardL]; exact hoddK.pow
  have hcharL : ringChar L ≠ 2 := ringChar_ne_two_of_odd_card L (Nat.odd_iff.mp hoddL)
  let f : L[X] := D.map (algebraMap K L)
  have hf_monic : f.Monic := hDm.map (algebraMap K L)
  have hf_deg : f.natDegree = D.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective D
  have hf_sep : f.Separable := ((PerfectField.separable_iff_squarefree (g := D)).mpr hDs).map
  have hf_nsq : ¬ IsSquare f :=
    separable_not_isSquare_of_one_le_natDegree hf_sep (hf_deg.symm ▸ hDpos)
  have htrace := trace_identity_over_extension (K := K) (L := L) hq hk hcardL D
  have hcast : (primePowerSum D k : ℝ) = ∑ x : L, (quadraticChar L (f.eval x) : ℝ) := by
    exact_mod_cast htrace
  rw [hcast]
  have hsqrt_pow : ∀ n : ℕ, Real.sqrt ((Fintype.card K : ℝ) ^ n) =
      Real.sqrt (Fintype.card K) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg _) m), ih]
  have hbound := abs_sum_quadraticChar_eval_le hcharL hf_monic (hf_deg.symm ▸ hDpos) hf_nsq
  rw [hf_deg, hcardL, Nat.cast_pow, hsqrt_pow k] at hbound
  exact hbound

end TraceIdentity

/-! ### Section 4: Character Sum Vanishing for `n ≥ deg D` -/

section CharacterVanishing

private lemma sum_polysOfDegreeLt_residueSymbol_eq_zero {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) {Q : K[X]} (hQm : Q.Monic) (hQi : Irreducible Q) :
    ∑ r ∈ polysOfDegreeLt K Q.natDegree, residueSymbol r Q = 0 := by
  let _ : Fact (Irreducible Q) := ⟨hQi⟩
  let E := AdjoinRoot Q
  let pb := AdjoinRoot.powerBasis hQm.ne_zero
  let _ : Fintype E := Fintype.ofEquiv (Fin pb.dim → K) pb.basis.equivFun.toEquiv.symm
  have hcardE : Fintype.card E = Fintype.card K ^ Q.natDegree := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_pi]
    simp [pb, AdjoinRoot.powerBasis_dim]
  have hoddE : Odd (Fintype.card E) := by
    have hoddK : Odd (Fintype.card K) := ⟨Fintype.card K / 2, by omega⟩
    rw [hcardE]; exact hoddK.pow
  have hcharE : ringChar E ≠ 2 := ringChar_ne_two_of_odd_card E (Nat.odd_iff.mp hoddE)
  let φ : K[X] → E := AdjoinRoot.mk Q
  have hbij : ∑ r ∈ polysOfDegreeLt K Q.natDegree, residueSymbol r Q =
      ∑ a : E, quadraticChar E a := by
    refine Finset.sum_bij (fun r _ ↦ φ r) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro r₁ hr₁ r₂ hr₂ heq
      have hdvd : Q ∣ r₁ - r₂ := AdjoinRoot.mk_eq_mk.mp heq
      by_contra hne
      have hsub_ne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
      have hdeg_le : Q.degree ≤ (r₁ - r₂).degree := degree_le_of_dvd hdvd hsub_ne
      have hdeg_lt : (r₁ - r₂).degree < Q.degree := by
        rw [degree_eq_natDegree hQm.ne_zero]
        exact (degree_sub_le r₁ r₂).trans_lt (max_lt (mem_polysOfDegreeLt.mp hr₁)
          (mem_polysOfDegreeLt.mp hr₂))
      exact not_lt_of_ge hdeg_le hdeg_lt
    · intro a _
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
      refine ⟨p %ₘ Q, mem_polysOfDegreeLt.mpr ?_, ?_⟩
      · rw [← degree_eq_natDegree hQm.ne_zero]
        exact degree_modByMonic_lt p hQm
      · dsimp only [φ]
        symm
        rw [AdjoinRoot.mk_eq_mk]
        refine ⟨p /ₘ Q, ?_⟩
        have hdiv := modByMonic_add_div p Q
        linear_combination -hdiv
    · intro r _
      exact residueSymbol_eq_quadraticChar_adjoinRoot hQm hQi r
  rw [hbij]
  exact quadraticChar_sum_zero hcharE

private lemma sum_polysOfDegreeLt_chi_eq_zero {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) {D : K[X]} (hDm : D.Monic) (hDs : Squarefree D)
    (hDpos : 0 < D.natDegree) :
    ∑ r ∈ polysOfDegreeLt K D.natDegree, chi r D = 0 := by
  have hnu : ¬ IsUnit D := fun hu ↦ by
    have := natDegree_eq_zero_of_isUnit hu; omega
  have hnf_ne : UniqueFactorizationMonoid.normalizedFactors D ≠ 0 :=
    normalizedFactors_ne_zero_of_not_isUnit hDm.ne_zero hnu
  obtain ⟨P, hP_mem⟩ := Multiset.exists_mem_of_ne_zero hnf_ne
  have hPm : P.Monic := monic_of_mem_normalizedFactors hP_mem
  have hPi : Irreducible P := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP_mem
  obtain ⟨B, hDB⟩ := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP_mem
  have hBm : B.Monic := by
    have hlc := congrArg leadingCoeff hDB
    rw [hDm.leadingCoeff, leadingCoeff_mul, hPm.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hP_ndvd_B : ¬ P ∣ B := by
    rintro ⟨C, rfl⟩
    have hsq : P * P ∣ D := ⟨C, by rw [hDB]; ring⟩
    exact hPi.not_isUnit (hDs P hsq)
  have hcop : IsCoprime P B := hPi.coprime_iff_not_dvd.mpr hP_ndvd_B
  have hDdeg : D.natDegree = P.natDegree + B.natDegree := by
    rw [hDB, hPm.natDegree_mul hBm]
  let S := polysOfDegreeLt K D.natDegree
  let T := polysOfDegreeLt K P.natDegree ×ˢ polysOfDegreeLt K B.natDegree
  let ψ : K[X] → K[X] × K[X] := fun r ↦ (r %ₘ P, r %ₘ B)
  have hmaps : Set.MapsTo ψ (S : Set K[X]) (T : Set (K[X] × K[X])) := fun r _ ↦ by
    rw [Finset.mem_coe, Finset.mem_product, mem_polysOfDegreeLt, mem_polysOfDegreeLt]
    exact ⟨by rw [← degree_eq_natDegree hPm.ne_zero]; exact degree_modByMonic_lt r hPm,
      by rw [← degree_eq_natDegree hBm.ne_zero]; exact degree_modByMonic_lt r hBm⟩
  have hinj : Set.InjOn ψ (S : Set K[X]) := fun r₁ hr₁ r₂ hr₂ heq ↦ by
    have h1 : r₁ %ₘ P = r₂ %ₘ P := congrArg Prod.fst heq
    have h2 : r₁ %ₘ B = r₂ %ₘ B := congrArg Prod.snd heq
    have hdP : P ∣ r₁ - r₂ := by
      refine ⟨r₁ /ₘ P - r₂ /ₘ P, ?_⟩
      have ha := modByMonic_add_div r₁ P
      have hb := modByMonic_add_div r₂ P
      linear_combination -ha + hb + h1
    have hdB : B ∣ r₁ - r₂ := by
      refine ⟨r₁ /ₘ B - r₂ /ₘ B, ?_⟩
      have ha := modByMonic_add_div r₁ B
      have hb := modByMonic_add_div r₂ B
      linear_combination -ha + hb + h2
    have hdD : D ∣ r₁ - r₂ := hDB ▸ hcop.mul_dvd hdP hdB
    by_contra hne
    have hsub_ne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_le : D.degree ≤ (r₁ - r₂).degree := degree_le_of_dvd hdD hsub_ne
    have hdeg_lt : (r₁ - r₂).degree < D.degree := by
      rw [degree_eq_natDegree hDm.ne_zero]
      exact (degree_sub_le r₁ r₂).trans_lt (max_lt (mem_polysOfDegreeLt.mp hr₁)
        (mem_polysOfDegreeLt.mp hr₂))
    exact not_lt_of_ge hdeg_le hdeg_lt
  have hcard : T.card ≤ S.card := by
    rw [Finset.card_product, card_polysOfDegreeLt, card_polysOfDegreeLt, card_polysOfDegreeLt,
      ← pow_add, ← hDdeg]
  have hsurj : ∀ p ∈ T, ∃ r, ∃ (_ : r ∈ S), p = ψ r :=
    Finset.surj_on_of_inj_on_of_card_le (fun r _ ↦ ψ r) (fun r hr ↦ hmaps hr)
      (fun r₁ r₂ hr₁ hr₂ h ↦ hinj hr₁ hr₂ h) hcard
  have hsum_eq : ∑ r ∈ S, chi r D = ∑ p ∈ T, residueSymbol p.1 P * chi p.2 B := by
    refine Finset.sum_bij (fun r _ ↦ ψ r) (fun r hr ↦ hmaps hr)
      (fun r₁ hr₁ r₂ hr₂ h ↦ hinj hr₁ hr₂ h)
      (fun p hp ↦ by obtain ⟨r, hr, hpr⟩ := hsurj p hp; exact ⟨r, hr, hpr.symm⟩)
      (fun r _ ↦ ?_)
    rw [hDB, chi_mul r hPm.ne_zero hBm.ne_zero, chi_of_monic_irred r hPm hPi]
    have hdP : P ∣ r - r %ₘ P := ⟨r /ₘ P, by linear_combination -(modByMonic_add_div r P)⟩
    have hdB : B ∣ r - r %ₘ B := ⟨r /ₘ B, by linear_combination -(modByMonic_add_div r B)⟩
    rw [residueSymbol_congr hdP, chi_congr_left hdB]
  rw [hsum_eq, Finset.sum_product]
  dsimp only
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_polysOfDegreeLt_residueSymbol_eq_zero hq hPm hPi, zero_mul]

private lemma sum_monicOfDegree_chi_eq_zero {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) {D : K[X]} (hDm : D.Monic) (hDs : Squarefree D)
    (hDpos : 0 < D.natDegree) {n : ℕ} (hn : D.natDegree ≤ n) :
    ∑ f ∈ monicOfDegree K n, chi D f = 0 := by
  have hDdeg_eq : D.degree = D.natDegree := degree_eq_natDegree hDm.ne_zero
  let P := monicOfDegree K (n - D.natDegree) ×ˢ polysOfDegreeLt K D.natDegree
  have hbij : ∑ f ∈ monicOfDegree K n, chi D f = ∑ p ∈ P, chi p.2 D := by
    refine (Finset.sum_bij (fun p _ ↦ D * p.1 + p.2) ?_ ?_ ?_ ?_).symm
    · intro p hp
      obtain ⟨hg, hr⟩ := Finset.mem_product.mp hp
      obtain ⟨hgm, hgd⟩ := mem_monicOfDegree.mp hg
      have hrdeg : p.2.degree < D.natDegree := mem_polysOfDegreeLt.mp hr
      have hDgm : (D * p.1).Monic := hDm.mul hgm
      have hDgd : (D * p.1).natDegree = n := by
        rw [hDm.natDegree_mul hgm, hgd]; omega
      have hlt : p.2.degree < (D * p.1).degree := by
        rw [degree_eq_natDegree hDgm.ne_zero, hDgd]
        exact hrdeg.trans_le (by exact_mod_cast hn)
      exact mem_monicOfDegree.mpr ⟨hDgm.add_of_left hlt, by
        rw [natDegree_add_eq_left_of_degree_lt hlt, hDgd]⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨_, hr₁⟩ := Finset.mem_product.mp hp₁
      obtain ⟨_, hr₂⟩ := Finset.mem_product.mp hp₂
      have hlt₁ : p₁.2.degree < D.degree := hDdeg_eq ▸ mem_polysOfDegreeLt.mp hr₁
      have hlt₂ : p₂.2.degree < D.degree := hDdeg_eq ▸ mem_polysOfDegreeLt.mp hr₂
      have huniq₁ := div_modByMonic_unique p₁.1 p₁.2 hDm ⟨add_comm _ _, hlt₁⟩
      have huniq₂ := div_modByMonic_unique p₂.1 p₂.2 hDm ⟨by rw [add_comm, ← heq], hlt₂⟩
      exact Prod.ext (huniq₁.1.symm.trans huniq₂.1) (huniq₁.2.symm.trans huniq₂.2)
    · intro f hf
      obtain ⟨hfm, hfd⟩ := mem_monicOfDegree.mp hf
      have hr_lt : (f %ₘ D).degree < D.degree := degree_modByMonic_lt f hDm
      have hdiv_eq : f %ₘ D + D * (f /ₘ D) = f := modByMonic_add_div f D
      have hDg_eq : D * (f /ₘ D) = f - f %ₘ D := eq_sub_of_add_eq' hdiv_eq
      have hr_lt_f : (f %ₘ D).degree < f.degree := by
        rw [degree_eq_natDegree hfm.ne_zero, hfd]
        exact (hDdeg_eq ▸ hr_lt).trans_le (by exact_mod_cast hn)
      have hDg_monic : (D * (f /ₘ D)).Monic := by
        rw [hDg_eq]; exact hfm.sub_of_left hr_lt_f
      have hgm : (f /ₘ D).Monic := by
        have hlc := hDg_monic.leadingCoeff
        rwa [leadingCoeff_mul, hDm.leadingCoeff, one_mul] at hlc
      have hDg_deg : (D * (f /ₘ D)).natDegree = n := by
        rw [hDg_eq, sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt (by rwa [degree_neg]), hfd]
      have hgd : (f /ₘ D).natDegree = n - D.natDegree := by
        rw [hDm.natDegree_mul hgm] at hDg_deg; omega
      refine ⟨(f /ₘ D, f %ₘ D), Finset.mem_product.mpr
        ⟨mem_monicOfDegree.mpr ⟨hgm, hgd⟩, mem_polysOfDegreeLt.mpr (hDdeg_eq ▸ hr_lt)⟩, ?_⟩
      rw [add_comm, hdiv_eq]
    · intro p hp
      obtain ⟨hg, hr⟩ := Finset.mem_product.mp hp
      obtain ⟨hgm, hgd⟩ := mem_monicOfDegree.mp hg
      have hrdeg : p.2.degree < D.natDegree := mem_polysOfDegreeLt.mp hr
      have hDgm : (D * p.1).Monic := hDm.mul hgm
      have hDgd : (D * p.1).natDegree = n := by
        rw [hDm.natDegree_mul hgm, hgd]; omega
      have hlt : p.2.degree < (D * p.1).degree := by
        rw [degree_eq_natDegree hDgm.ne_zero, hDgd]
        exact hrdeg.trans_le (by exact_mod_cast hn)
      have hfm : (D * p.1 + p.2).Monic := hDgm.add_of_left hlt
      rw [quad_reciprocity hq hDm hfm]
      exact (chi_congr_left ⟨p.1, by ring⟩).symm
  rw [hbij, Finset.sum_product]
  exact Finset.sum_eq_zero fun _ _ ↦ sum_polysOfDegreeLt_chi_eq_zero hq hDm hDs hDpos

end CharacterVanishing

/-! ### Section 5: Rationality of `L(u, χ_D)` and Euler Product Logarithmic Derivative -/

section EulerProductAndLogDeriv

private lemma poly_factor_one_sub :
    ∀ (n : ℕ) (p : ℂ[X]), p.natDegree = n → p.eval 0 = 1 →
      ∃ α : Fin n → ℂ, p = ∏ i : Fin n, (1 - C (α i) * X)
  | 0, p, hdeg, hev => by
    refine ⟨Fin.elim0, ?_⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    have hC := eq_C_of_natDegree_eq_zero hdeg
    have hc0 : p.coeff 0 = 1 := by
      have := congrArg (eval 0) hC
      simpa [hev] using this.symm
    rw [hC, hc0, map_one]
  | n + 1, p, hdeg, hev => by
    have hp0 : p ≠ 0 := fun h0 ↦ by simp [h0] at hev
    have hdeg_ne : p.degree ≠ 0 := by
      rw [degree_eq_natDegree hp0, hdeg]
      exact_mod_cast Nat.succ_ne_zero n
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p hdeg_ne
    have hz0 : z ≠ 0 := fun h0 ↦ by
      rw [IsRoot.def, h0, hev] at hz
      exact one_ne_zero hz
    let a : ℂ := z⁻¹
    have ha0 : a ≠ 0 := inv_ne_zero hz0
    obtain ⟨q₀, hq₀⟩ := dvd_iff_isRoot.mpr hz
    let q : ℂ[X] := C (-z) * q₀
    have hlin : (1 - C a * X) * C (-z) = X - C z := by
      rw [sub_mul, one_mul, mul_assoc, mul_comm X, ← mul_assoc, ← C_mul,
        show a * -z = -1 by dsimp only [a]; field_simp [hz0]]
      simp only [map_neg, map_one]
      ring
    have hp_eq : p = (1 - C a * X) * q := by
      dsimp only [q]
      rw [← mul_assoc, hlin, ← hq₀]
    have hq_ev : q.eval 0 = 1 := by
      have := congrArg (eval 0) hp_eq
      simpa [hev] using this.symm
    have hq_ne : q ≠ 0 := fun h0 ↦ by simp [h0] at hq_ev
    have hlin_deg : (1 - C a * X).natDegree = 1 := by
      have h1 : (1 - C a * X : ℂ[X]) = C (-a) * (X - C z) := by
        rw [mul_sub, ← C_mul, show -a * z = -1 by dsimp only [a]; field_simp [hz0]]
        simp only [map_neg, map_one]
        ring
      rw [h1, natDegree_C_mul (neg_ne_zero.mpr ha0), natDegree_X_sub_C]
    have hlin_ne : (1 - C a * X : ℂ[X]) ≠ 0 := fun h0 ↦ by
      have := congrArg (eval 0) h0; simp at this
    have hq_deg : q.natDegree = n := by
      have hmul := congrArg natDegree hp_eq
      rw [natDegree_mul hlin_ne hq_ne, hlin_deg, hdeg] at hmul
      omega
    obtain ⟨β, hβ⟩ := poly_factor_one_sub n q hq_deg hq_ev
    refine ⟨Fin.cons a β, ?_⟩
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp_rw [Fin.cons_succ]
    rw [← hβ, ← hp_eq]

private lemma logDeriv_prod_eq_sum {ι : Type*} (s : Finset ι)
    (f g : ι → PowerSeries ℂ) (hfg : ∀ i ∈ s, f i * g i = 1) :
    PowerSeries.derivative ℂ (∏ i ∈ s, f i) * (∏ i ∈ s, g i) =
      ∑ i ∈ s, PowerSeries.derivative ℂ (f i) * g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have hfa : f a * g a = 1 := hfg a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, f i * g i = 1 := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    have hprod_one : (∏ i ∈ t, f i) * (∏ i ∈ t, g i) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one hft
    rw [Finset.prod_insert hat, Finset.prod_insert hat, Finset.sum_insert hat,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_mul]
    have h1 : f a * PowerSeries.derivative ℂ (∏ i ∈ t, f i) * (g a * ∏ i ∈ t, g i) =
        ∑ i ∈ t, PowerSeries.derivative ℂ (f i) * g i := by
      calc f a * PowerSeries.derivative ℂ (∏ i ∈ t, f i) * (g a * ∏ i ∈ t, g i)
          = (f a * g a) * (PowerSeries.derivative ℂ (∏ i ∈ t, f i) * ∏ i ∈ t, g i) := by ring
        _ = ∑ i ∈ t, PowerSeries.derivative ℂ (f i) * g i := by rw [hfa, one_mul, ih hft]
    have h2 : (∏ i ∈ t, f i) * PowerSeries.derivative ℂ (f a) * (g a * ∏ i ∈ t, g i) =
        PowerSeries.derivative ℂ (f a) * g a := by
      calc (∏ i ∈ t, f i) * PowerSeries.derivative ℂ (f a) * (g a * ∏ i ∈ t, g i)
          = ((∏ i ∈ t, f i) * ∏ i ∈ t, g i) * (PowerSeries.derivative ℂ (f a) * g a) := by ring
        _ = PowerSeries.derivative ℂ (f a) * g a := by rw [hprod_one, one_mul]
    rw [h1, h2, add_comm]

private lemma one_sub_C_mul_X_pow_mul_geom (a : ℂ) {d : ℕ} (hd : 1 ≤ d) :
    (1 - PowerSeries.C a * PowerSeries.X ^ d) *
      PowerSeries.mk (fun n ↦ if d ∣ n then a ^ (n / d) else 0) = 1 := by
  set e : PowerSeries ℂ := PowerSeries.mk (fun n ↦ if d ∣ n then a ^ (n / d) else 0)
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  simp only [mul_ite, mul_zero, e, PowerSeries.coeff_mk]
  by_cases hn0 : n = 0
  · subst hn0
    have hnd : ¬ d ≤ 0 := by omega
    simp [hnd]
  · simp only [hn0, ↓reduceIte]
    by_cases hdn : d ≤ n
    · simp only [hdn, ↓reduceIte]
      have hdvd_iff : d ∣ n ↔ d ∣ n - d := by
        constructor
        · intro h; exact Nat.dvd_sub h dvd_rfl
        · intro h
          have := dvd_add h dvd_rfl
          rwa [Nat.sub_add_cancel hdn] at this
      by_cases hdv : d ∣ n
      · have hdv' : d ∣ n - d := hdvd_iff.mp hdv
        simp only [hdv, hdv', ↓reduceIte]
        have hdiv : n / d = (n - d) / d + 1 := by
          obtain ⟨m, hm⟩ := hdv
          have hm1 : 1 ≤ m := by
            rcases m with _ | m
            · simp at hm; exact absurd hm hn0
            · omega
          have hsub : n - d = d * (m - 1) := by
            rw [hm]; cases m with | zero => omega | succ m' => simp [Nat.mul_succ]
          rw [hsub, hm, Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd]
          omega
        rw [hdiv, pow_succ', sub_self]
      · have hdv' : ¬ d ∣ n - d := mt hdvd_iff.mpr hdv
        simp [hdv, hdv']
    · simp only [hdn, ↓reduceIte, sub_zero]
      have hndvd : ¬ d ∣ n := fun h ↦ hdn (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h)
      simp [hndvd]

private noncomputable def eulerFactor {K : Type} [Field K] (D P : K[X]) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦
    if P.natDegree ∣ n then (chi D P : ℂ) ^ (n / P.natDegree) else 0

private noncomputable def smoothPolys {K : Type} [Field K] [Fintype K]
    (S : Finset K[X]) (n : ℕ) : Finset K[X] :=
  (monicOfDegree K n).filter fun f ↦
    ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors f, P ∈ S

private lemma coeff_prod_eulerFactor_eq_sum_smoothPolys {K : Type} [Field K] [Fintype K]
    (D : K[X]) (S : Finset K[X]) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    ∀ n : ℕ, PowerSeries.coeff n (∏ P ∈ S, eulerFactor D P) =
      ∑ f ∈ smoothPolys S n, (chi D f : ℂ) := by
  induction S using Finset.induction_on with
  | empty =>
    intro n
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    by_cases hn0 : n = 0
    · subst hn0
      have hs0 : smoothPolys (∅ : Finset K[X]) 0 = {1} := by
        ext f
        simp only [smoothPolys, Finset.mem_filter, mem_monicOfDegree, Finset.mem_singleton,
          Finset.notMem_empty, imp_false]
        constructor
        · rintro ⟨⟨hfm, hfd⟩, _⟩
          exact eq_one_of_monic_natDegree_zero hfm hfd
        · rintro rfl
          exact ⟨⟨monic_one, natDegree_one⟩, fun P hP ↦ by simp at hP⟩
      rw [if_pos rfl, hs0, Finset.sum_singleton, chi_one, Int.cast_one]
    · rw [if_neg hn0]
      have hse : smoothPolys (∅ : Finset K[X]) n = ∅ := by
        ext f
        simp only [smoothPolys, Finset.mem_filter, mem_monicOfDegree, Finset.notMem_empty,
          imp_false, iff_false]
        rintro ⟨⟨hfm, hfd⟩, hno⟩
        have hnu : ¬ IsUnit f := fun hu ↦ hn0 (hfd ▸ natDegree_eq_zero_of_isUnit hu)
        obtain ⟨P, hP⟩ := Multiset.exists_mem_of_ne_zero
          (normalizedFactors_ne_zero_of_not_isUnit hfm.ne_zero hnu)
        exact hno P hP
      rw [hse, Finset.sum_empty]
  | @insert P s hPs ih =>
    intro n
    have hP : P.Monic ∧ Irreducible P := hS P (Finset.mem_insert_self P s)
    have hs : ∀ Q ∈ s, Q.Monic ∧ Irreducible Q := fun Q hQ ↦ hS Q (Finset.mem_insert_of_mem hQ)
    set d := P.natDegree
    have hd_pos : 0 < d := natDegree_pos_of_irreducible hP.1 hP.2
    rw [Finset.prod_insert hPs, PowerSeries.coeff_mul]
    have hstep1 :
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
            PowerSeries.coeff p.1 (eulerFactor D P) *
              PowerSeries.coeff p.2 (∏ Q ∈ s, eulerFactor D Q) =
          ∑ m ∈ Finset.range (n / d + 1),
            (chi D P : ℂ) ^ m * ∑ g ∈ smoothPolys s (n - m * d), (chi D g : ℂ) := by
      have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff p.1 (eulerFactor D P) *
              PowerSeries.coeff p.2 (∏ Q ∈ s, eulerFactor D Q) =
            if d ∣ p.1 then (chi D P : ℂ) ^ (p.1 / d) *
              ∑ g ∈ smoothPolys s p.2, (chi D g : ℂ) else 0 := fun p _ ↦ by
        rw [eulerFactor, PowerSeries.coeff_mk, ih hs p.2]
        dsimp only [d]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      refine (Finset.sum_bij (fun m _ ↦ (m * d, n - m * d)) ?_ ?_ ?_ ?_).symm
      · intro m hm
        have hm_le : m * d ≤ n := by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          exact (Nat.mul_le_mul_right d this).trans (Nat.div_mul_le_self n d)
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨Nat.add_sub_of_le hm_le, dvd_mul_left d m⟩
      · intro m₁ _ m₂ _ heq
        have h1 : m₁ * d = m₂ * d := congrArg Prod.fst heq
        exact Nat.eq_of_mul_eq_mul_right hd_pos h1
      · intro p hp
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        obtain ⟨hsum, ⟨m, hm⟩⟩ := hp
        have hmd : m * d = p.1 := by linarith
        have hm_le : m ≤ n / d := by
          rw [Nat.le_div_iff_mul_le hd_pos]
          omega
        refine ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le), ?_⟩
        ext <;> dsimp
        · exact hmd
        · omega
      · intro m _
        rw [Nat.mul_div_cancel m hd_pos]
    rw [hstep1]
    simp_rw [Finset.mul_sum]
    have hsig :
        ∑ m ∈ Finset.range (n / d + 1), ∑ g ∈ smoothPolys s (n - m * d),
            (chi D P : ℂ) ^ m * (chi D g : ℂ) =
          ∑ x ∈ (Finset.range (n / d + 1)).sigma (fun m ↦ smoothPolys s (n - m * d)),
            (chi D P : ℂ) ^ x.1 * (chi D x.2 : ℂ) :=
      (Finset.sum_sigma (Finset.range (n / d + 1)) (fun m ↦ smoothPolys s (n - m * d))
        (fun x : Σ _ : ℕ, K[X] ↦ (chi D P : ℂ) ^ x.1 * (chi D x.2 : ℂ))).symm
    rw [hsig]
    refine Finset.sum_bij (fun x _ ↦ P ^ x.1 * x.2) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hm, hg⟩ := Finset.mem_sigma.mp hx
      have hm_le : x.1 * d ≤ n :=
        (Nat.mul_le_mul_right d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).trans
          (Nat.div_mul_le_self n d)
      obtain ⟨hgm_deg, hgs⟩ := Finset.mem_filter.mp hg
      obtain ⟨hgm, hgd⟩ := mem_monicOfDegree.mp hgm_deg
      rw [smoothPolys, Finset.mem_filter, mem_monicOfDegree]
      refine ⟨⟨(hP.1.pow x.1).mul hgm, ?_⟩, ?_⟩
      · rw [(hP.1.pow x.1).natDegree_mul hgm, hP.1.natDegree_pow, hgd]
        change x.1 * d + (n - x.1 * d) = n
        omega
      · intro Q hQ
        rw [UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero x.1 hP.1.ne_zero)
          hgm.ne_zero, Multiset.mem_add] at hQ
        rcases hQ with hQ1 | hQ2
        · rw [UniqueFactorizationMonoid.normalizedFactors_pow,
            UniqueFactorizationMonoid.normalizedFactors_irreducible hP.2,
            hP.1.normalize_eq_self, Multiset.nsmul_singleton, Multiset.mem_replicate] at hQ1
          rw [hQ1.2]; exact Finset.mem_insert_self P s
        · exact Finset.mem_insert_of_mem (hgs Q hQ2)
    · intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨_, hg₁⟩ := Finset.mem_sigma.mp hx₁
      obtain ⟨_, hg₂⟩ := Finset.mem_sigma.mp hx₂
      obtain ⟨hg₁m_deg, hg₁s⟩ := Finset.mem_filter.mp hg₁
      obtain ⟨hg₂m_deg, hg₂s⟩ := Finset.mem_filter.mp hg₂
      obtain ⟨hg₁m, _⟩ := mem_monicOfDegree.mp hg₁m_deg
      obtain ⟨hg₂m, _⟩ := mem_monicOfDegree.mp hg₂m_deg
      have hcnt (m : ℕ) (g : K[X]) (hgm : g.Monic)
          (hgs : ∀ Q ∈ UniqueFactorizationMonoid.normalizedFactors g, Q ∈ s) :
          (UniqueFactorizationMonoid.normalizedFactors (P ^ m * g)).count P = m := by
        rw [UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero m hP.1.ne_zero) hgm.ne_zero,
          Multiset.count_add, UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_irreducible hP.2,
          hP.1.normalize_eq_self, Multiset.nsmul_singleton, Multiset.count_replicate_self]
        have hP_not : P ∉ UniqueFactorizationMonoid.normalizedFactors g :=
          fun hmem ↦ hPs (hgs P hmem)
        rw [Multiset.count_eq_zero.mpr hP_not, add_zero]
      have hm_eq : x₁.1 = x₂.1 := by
        rw [← hcnt x₁.1 x₁.2 hg₁m hg₁s, ← hcnt x₂.1 x₂.2 hg₂m hg₂s, heq]
      have hg_eq : x₁.2 = x₂.2 :=
        mul_left_cancel₀ (pow_ne_zero x₁.1 hP.1.ne_zero) (hm_eq ▸ heq)
      exact Sigma.ext hm_eq (heq_of_eq hg_eq)
    · intro f hf
      obtain ⟨hfm_deg, hfs⟩ := Finset.mem_filter.mp hf
      obtain ⟨hfm, hfd⟩ := mem_monicOfDegree.mp hfm_deg
      set nf := UniqueFactorizationMonoid.normalizedFactors f
      set m := nf.count P
      set t := nf.filter (· ≠ P)
      have hnf_split : nf = Multiset.replicate m P + t := by
        ext Q
        rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
        by_cases hQP : Q = P
        · subst hQP; simp [m]
        · simp [hQP, Ne.symm hQP]
      have hf_prod : f = nf.prod := by
        have h := Polynomial.leadingCoeff_mul_prod_normalizedFactors f
        rw [hfm.leadingCoeff, C_1, one_mul] at h
        exact h.symm
      set g := t.prod
      have ht_mem : ∀ Q ∈ t, Q.Monic ∧ Irreducible Q ∧ Q ∈ s := fun Q hQ ↦ by
        obtain ⟨hQnf, hQne⟩ := Multiset.mem_filter.mp hQ
        have hQins := hfs Q hQnf
        exact ⟨monic_of_mem_normalizedFactors hQnf,
          UniqueFactorizationMonoid.irreducible_of_normalized_factor Q hQnf,
          (Finset.mem_insert.mp hQins).resolve_left hQne⟩
      have hgm : g.Monic := by
        simpa using Polynomial.monic_multiset_prod_of_monic t id fun Q hQ ↦ (ht_mem Q hQ).1
      have hf_eq : P ^ m * g = f := by
        rw [hf_prod, hnf_split, Multiset.prod_add, Multiset.prod_replicate]
      have hdeg_eq : m * d + g.natDegree = n := by
        rw [← hfd, ← hf_eq, (hP.1.pow m).natDegree_mul hgm, hP.1.natDegree_pow]
      have hm_le : m ≤ n / d := by
        rw [Nat.le_div_iff_mul_le hd_pos]; omega
      have hgd : g.natDegree = n - m * d := by omega
      have hnf_g : UniqueFactorizationMonoid.normalizedFactors g = t := by
        have h1 : Multiset.replicate m P + UniqueFactorizationMonoid.normalizedFactors g =
            Multiset.replicate m P + t := by
          rw [← hnf_split]
          calc Multiset.replicate m P + UniqueFactorizationMonoid.normalizedFactors g
              = UniqueFactorizationMonoid.normalizedFactors (P ^ m) +
                  UniqueFactorizationMonoid.normalizedFactors g := by
                rw [UniqueFactorizationMonoid.normalizedFactors_pow,
                  UniqueFactorizationMonoid.normalizedFactors_irreducible hP.2,
                  hP.1.normalize_eq_self, Multiset.nsmul_singleton]
            _ = UniqueFactorizationMonoid.normalizedFactors (P ^ m * g) :=
                (UniqueFactorizationMonoid.normalizedFactors_mul
                  (pow_ne_zero m hP.1.ne_zero) hgm.ne_zero).symm
            _ = nf := by rw [hf_eq]
        exact add_left_cancel h1
      refine ⟨⟨m, g⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le), ?_⟩,
        hf_eq⟩
      rw [smoothPolys, Finset.mem_filter, mem_monicOfDegree, hnf_g]
      exact ⟨⟨hgm, hgd⟩, fun Q hQ ↦ (ht_mem Q hQ).2.2⟩
    · intro x hx
      obtain ⟨_, hg⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hgm, _⟩ := mem_monicOfDegree.mp (Finset.mem_filter.mp hg).1
      rw [chi_mul D (pow_ne_zero x.1 hP.1.ne_zero) hgm.ne_zero,
        chi_pow D hP.1.ne_zero x.1, Int.cast_mul, Int.cast_pow]

private lemma smoothPolys_irredsUpTo_eq {K : Type} [Field K] [Fintype K]
    {M n : ℕ} (hn : n ≤ M) :
    smoothPolys (irredsUpTo K M) n = monicOfDegree K n := by
  ext f
  simp only [smoothPolys, Finset.mem_filter, and_iff_left_iff_imp]
  intro hf P hP
  obtain ⟨hfm, hfd⟩ := mem_monicOfDegree.mp hf
  have hPm : P.Monic := monic_of_mem_normalizedFactors hP
  have hPi : Irreducible P := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
  have hdvd : P ∣ f := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
  have hdeg_le : P.natDegree ≤ M :=
    (natDegree_le_of_dvd hdvd hfm.ne_zero).trans (hfd.le.trans hn)
  exact mem_irredsUpTo.mpr ⟨hPm, hPi, natDegree_pos_of_irreducible hPm hPi, hdeg_le⟩

private lemma exists_inverse_roots_primePowerSum {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) {D : K[X]} (hDm : D.Monic) (hDs : Squarefree D)
    (hDpos : 0 < D.natDegree) :
    ∃ (r : ℕ) (α : Fin r → ℂ), r < D.natDegree ∧
      ∀ k : ℕ, 1 ≤ k → (primePowerSum D k : ℂ) = - ∑ i : Fin r, (α i) ^ k := by
  let c : ℕ → ℂ := fun n ↦ ∑ f ∈ monicOfDegree K n, (chi D f : ℂ)
  have hc0 : c 0 = 1 := by
    have hm0 : monicOfDegree K 0 = {1} := by
      ext f
      simp only [mem_monicOfDegree, Finset.mem_singleton]
      exact ⟨fun ⟨hfm, hfd⟩ ↦ eq_one_of_monic_natDegree_zero hfm hfd,
        fun h ↦ h ▸ ⟨monic_one, natDegree_one⟩⟩
    simp [c, hm0, chi_one]
  have hc_zero : ∀ n : ℕ, D.natDegree ≤ n → c n = 0 := fun n hn ↦ by
    dsimp only [c]
    exact_mod_cast sum_monicOfDegree_chi_eq_zero hq hDm hDs hDpos hn
  let Lpoly : ℂ[X] := ∑ n ∈ Finset.range D.natDegree, C (c n) * X ^ n
  have hLpoly_coeff : ∀ n : ℕ, Lpoly.coeff n = c n := fun n ↦ by
    dsimp only [Lpoly]
    rw [finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hn : n < D.natDegree
    · rw [Finset.sum_eq_single n]
      · simp
      · intro j _ hjn; simp [Ne.symm hjn]
      · intro h; exact absurd (Finset.mem_range.mpr hn) h
    · rw [Finset.sum_eq_zero]
      · exact (hc_zero n (not_lt.mp hn)).symm
      · intro j hj
        have hjn : j ≠ n := by have := Finset.mem_range.mp hj; omega
        simp [Ne.symm hjn]
  have hLpoly_ev0 : Lpoly.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, hLpoly_coeff 0, hc0]
  have hLpoly_deg : Lpoly.natDegree < D.natDegree := by
    dsimp only [Lpoly]
    refine (natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨hDpos, fun n hn ↦ (natDegree_C_mul_X_pow_le (c n) n).trans_lt (Finset.mem_range.mp hn)⟩
  set r : ℕ := Lpoly.natDegree
  obtain ⟨α, hα⟩ := poly_factor_one_sub r Lpoly rfl hLpoly_ev0
  refine ⟨r, α, hLpoly_deg, fun k hk ↦ ?_⟩
  let F : PowerSeries ℂ := (Lpoly : PowerSeries ℂ)
  have hF_coeff : ∀ n : ℕ, PowerSeries.coeff n F = c n := fun n ↦ by
    dsimp only [F]
    rw [Polynomial.coeff_coe, hLpoly_coeff n]
  let f_fac : Fin r → PowerSeries ℂ :=
    fun i ↦ 1 - PowerSeries.C (α i) * PowerSeries.X
  let g_fac : Fin r → PowerSeries ℂ :=
    fun i ↦ PowerSeries.mk fun n ↦ (α i) ^ n
  have hfg : ∀ i ∈ (Finset.univ : Finset (Fin r)), f_fac i * g_fac i = 1 :=
    fun i _ ↦ by
      have h := one_sub_C_mul_X_pow_mul_geom (α i) (d := 1) le_rfl
      simpa [f_fac, g_fac] using h
  have hF_prod : F = ∏ i : Fin r, f_fac i := by
    dsimp only [F]
    rw [hα]
    have hcast_prod : ∀ (s : Finset (Fin r)),
        (((∏ i ∈ s, (1 - C (α i) * X)) : ℂ[X]) : PowerSeries ℂ) = ∏ i ∈ s, f_fac i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        rw [Finset.prod_insert hat, Finset.prod_insert hat, Polynomial.coe_mul, ih]
        congr 1
        ext n
        simp [f_fac, PowerSeries.coeff_X]
    exact hcast_prod Finset.univ
  let G : PowerSeries ℂ := ∏ i : Fin r, g_fac i
  have hFG : F * G = 1 := by
    rw [hF_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one hfg
  have hside1 : PowerSeries.coeff (k - 1) (PowerSeries.derivative ℂ F * G) =
      - ∑ i : Fin r, (α i) ^ k := by
    have hld := logDeriv_prod_eq_sum Finset.univ f_fac g_fac hfg
    rw [← hF_prod] at hld
    change PowerSeries.coeff (k - 1) (PowerSeries.derivative ℂ F * G) = _
    rw [hld, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hderiv_f : PowerSeries.derivative ℂ (f_fac i) = - PowerSeries.C (α i) := by
      ext m
      rw [PowerSeries.coeff_derivative, map_neg, PowerSeries.coeff_C]
      dsimp only [f_fac]
      rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      by_cases hm : m = 0
      · subst hm; simp
      · simp [hm]
    rw [hderiv_f, neg_mul, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    have hexp : k - 1 + 1 = k := by omega
    rw [← pow_succ', hexp]
  let I : Finset K[X] := irredsUpTo K k
  have hI : ∀ P ∈ I, P.Monic ∧ Irreducible P := fun P hP ↦
    ⟨(mem_irredsUpTo.mp hP).1, (mem_irredsUpTo.mp hP).2.1⟩
  let h_fac : K[X] → PowerSeries ℂ :=
    fun P ↦ 1 - PowerSeries.C (chi D P : ℂ) * PowerSeries.X ^ P.natDegree
  let e_fac : K[X] → PowerSeries ℂ := fun P ↦ eulerFactor D P
  let H_k : PowerSeries ℂ := ∏ P ∈ I, h_fac P
  let E_k : PowerSeries ℂ := ∏ P ∈ I, e_fac P
  have hhe : ∀ P ∈ I, h_fac P * e_fac P = 1 := fun P hP ↦
    one_sub_C_mul_X_pow_mul_geom (chi D P : ℂ) (mem_irredsUpTo.mp hP).2.2.1
  have hHE : H_k * E_k = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one hhe
  have hFE_agree : ∀ n ≤ k, PowerSeries.coeff n F = PowerSeries.coeff n E_k := fun n hn ↦ by
    rw [hF_coeff n, coeff_prod_eulerFactor_eq_sum_smoothPolys D I hI n,
      smoothPolys_irredsUpTo_eq hn]
  have hGH_agree : ∀ n ≤ k, PowerSeries.coeff n G = PowerSeries.coeff n H_k := fun n hn ↦ by
    have hdiff : G - H_k = G * (E_k - F) * H_k := by
      calc G - H_k = G * 1 - 1 * H_k := by ring
        _ = G * (H_k * E_k) - (F * G) * H_k := by rw [hHE, hFG]
        _ = G * (E_k - F) * H_k := by ring
    have hvan : ∀ m ≤ k, PowerSeries.coeff m (E_k - F) = 0 := fun m hm ↦ by
      rw [map_sub, hFE_agree m hm, sub_self]
    have hmul_zero : ∀ (A B : PowerSeries ℂ), (∀ m ≤ k, PowerSeries.coeff m B = 0) →
        ∀ m ≤ k, PowerSeries.coeff m (A * B) = 0 := fun A B hB m hm ↦ by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ij hij ↦ ?_
      have hij2 : ij.2 ≤ k := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega
      rw [hB ij.2 hij2, mul_zero]
    have h0 : PowerSeries.coeff n (G - H_k) = 0 := by
      rw [hdiff, mul_comm (G * (E_k - F)) H_k]
      exact hmul_zero H_k (G * (E_k - F)) (hmul_zero G (E_k - F) hvan) n hn
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  have hderiv_agree : ∀ n ≤ k - 1,
      PowerSeries.coeff n (PowerSeries.derivative ℂ F) =
        PowerSeries.coeff n (PowerSeries.derivative ℂ E_k) := fun n hn ↦ by
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, hFE_agree (n + 1) (by omega)]
  have hcoeff_eq : PowerSeries.coeff (k - 1) (PowerSeries.derivative ℂ F * G) =
      PowerSeries.coeff (k - 1) (PowerSeries.derivative ℂ E_k * H_k) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [hderiv_agree ij.1 (by omega), hGH_agree ij.2 (by omega)]
  have hld_E : PowerSeries.derivative ℂ E_k * H_k =
      - (PowerSeries.derivative ℂ H_k * E_k) := by
    have h0 : PowerSeries.derivative ℂ (H_k * E_k) = 0 := by
      rw [hHE, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h0
    linear_combination h0
  have hside2 : PowerSeries.coeff (k - 1) (PowerSeries.derivative ℂ E_k * H_k) =
      (primePowerSum D k : ℂ) := by
    rw [hld_E, logDeriv_prod_eq_sum I h_fac e_fac hhe, map_neg, map_sum, ← Finset.sum_neg_distrib]
    have hterm : ∀ P ∈ I,
        - PowerSeries.coeff (k - 1) (PowerSeries.derivative ℂ (h_fac P) * e_fac P) =
          if P.natDegree ∣ k then
            (P.natDegree : ℂ) * (chi D P : ℂ) ^ (k / P.natDegree) else 0 := fun P hP ↦ by
      set d := P.natDegree
      have hd1 : 1 ≤ d := (mem_irredsUpTo.mp hP).2.2.1
      have hdk : d ≤ k := (mem_irredsUpTo.mp hP).2.2.2
      have hderiv_h : PowerSeries.derivative ℂ (h_fac P) =
          - PowerSeries.C ((d : ℂ) * (chi D P : ℂ)) * PowerSeries.X ^ (d - 1) := by
        ext m
        rw [PowerSeries.coeff_derivative, neg_mul, map_neg, PowerSeries.coeff_C_mul_X_pow]
        have hfac_eq : h_fac P = 1 - PowerSeries.C (chi D P : ℂ) * PowerSeries.X ^ d := rfl
        rw [hfac_eq, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow]
        by_cases hm : m = d - 1
        · subst hm
          have hm1 : d - 1 + 1 = d := by omega
          have hd0 : d ≠ 0 := by omega
          have hcast_d : ((d - 1 : ℕ) : ℂ) + 1 = (d : ℂ) := by
            have : (d - 1) + 1 = d := by omega
            exact_mod_cast this
          rw [hm1, if_neg hd0, if_pos rfl, if_pos rfl, zero_sub, neg_mul, hcast_d, mul_comm]
        · have hm1 : m + 1 ≠ d := by omega
          rw [if_neg hm, if_neg hm1, if_neg (Nat.succ_ne_zero m)]
          simp
      rw [hderiv_h, neg_mul, neg_mul, map_neg, neg_neg, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow_mul']
      have hd_le : d - 1 ≤ k - 1 := by omega
      rw [if_pos hd_le, show k - 1 - (d - 1) = k - d by omega]
      dsimp only [e_fac, eulerFactor]
      rw [PowerSeries.coeff_mk]
      have hdvd_iff : d ∣ k - d ↔ d ∣ k := by
        constructor
        · intro h; have := dvd_add h dvd_rfl; rwa [Nat.sub_add_cancel hdk] at this
        · intro h; exact Nat.dvd_sub h dvd_rfl
      by_cases hdv : d ∣ k
      · have hdv' : d ∣ k - d := hdvd_iff.mpr hdv
        rw [if_pos hdv', if_pos hdv]
        have hdiv : (k - d) / d + 1 = k / d := by
          obtain ⟨m, hm⟩ := hdv
          have hm1 : 1 ≤ m := by
            rcases m with _ | m
            · simp at hm; omega
            · omega
          have hsub : k - d = d * (m - 1) := by
            rw [hm]; cases m with | zero => omega | succ m' => simp [Nat.mul_succ]
          rw [hsub, hm, Nat.mul_div_cancel_left _ hd1, Nat.mul_div_cancel_left _ hd1]
          omega
        rw [mul_assoc, ← pow_succ', hdiv]
      · have hdv' : ¬ d ∣ k - d := mt hdvd_iff.mp hdv
        rw [if_neg hdv', if_neg hdv, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    dsimp only [I, irredsUpTo]
    rw [Finset.sum_biUnion fun d₁ _ d₂ _ hne ↦
      pairwiseDisjoint_irredOfDegree K trivial trivial hne]
    have hcongr : ∀ d ∈ Finset.Icc 1 k,
        (∑ P ∈ irredOfDegree K d,
            if P.natDegree ∣ k then (P.natDegree : ℂ) * (chi D P : ℂ) ^ (k / P.natDegree) else 0) =
          if d ∣ k then ∑ P ∈ irredOfDegree K d, (d : ℂ) * (chi D P : ℂ) ^ (k / d) else 0 :=
      fun d _ ↦ by
        by_cases hdv : d ∣ k
        · rw [if_pos hdv]
          refine Finset.sum_congr rfl fun P hP ↦ ?_
          rw [(mem_irredOfDegree.mp hP).2.2, if_pos hdv]
        · rw [if_neg hdv]
          refine Finset.sum_eq_zero fun P hP ↦ ?_
          rw [(mem_irredOfDegree.mp hP).2.2, if_neg hdv]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 k).filter (· ∣ k) = k.divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, _⟩, hdv⟩; exact ⟨hdv, by omega⟩
      · rintro ⟨hdv, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdv hk, Nat.le_of_dvd hk hdv⟩, hdv⟩
    rw [hfilt, primePowerSum]
    push_cast
    rfl
  rw [← hside2, ← hcoeff_eq, hside1]

end EulerProductAndLogDeriv

/-! ### Section 6: Elementary Ray-Pole Limit and Main Theorem -/

section RayPoleAndMain

private lemma norm_le_of_powerSum_bound {r : ℕ} (α : Fin r → ℂ) {B C : ℝ}
    (hB : 0 < B) (hC : 0 ≤ C)
    (hbound : ∀ k : ℕ, 1 ≤ k → ‖∑ i : Fin r, (α i) ^ k‖ ≤ C * B ^ k) :
    ∀ i : Fin r, ‖α i‖ ≤ B := by
  by_contra hnot
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖α i‖) hne
  set R : ℝ := ‖α j‖
  have hBR : B < R := hi₀.trans_le (hj_max i₀ (Finset.mem_univ i₀))
  have hR_pos : 0 < R := hB.trans hBR
  have hαj_ne : α j ≠ 0 := norm_pos_iff.mp hR_pos
  set z₀ : ℂ := (α j)⁻¹
  have hz₀_norm : ‖z₀‖ = R⁻¹ := by rw [norm_inv]
  have hαj_z₀ : α j * z₀ = 1 := mul_inv_cancel₀ hαj_ne
  set ρ : ℝ := B / R
  have hρ0 : 0 ≤ ρ := div_nonneg hB.le hR_pos.le
  have hρ1 : ρ < 1 := (div_lt_one hR_pos).mpr hBR
  set M : ℝ := (C * ρ) * (1 - ρ)⁻¹
  have hM0 : 0 ≤ M := mul_nonneg (mul_nonneg hC hρ0) (inv_nonneg.mpr (sub_pos.mpr hρ1).le)
  let F : ℝ → ℂ := fun t ↦ ∑ i : Fin r, (α i * ((t : ℂ) * z₀)) / (1 - α i * ((t : ℂ) * z₀))
  have hF_le : ∀ t : ℝ, 0 < t → t < 1 → ‖F t‖ ≤ M := fun t ht0 ht1 ↦ by
    set w : ℂ := (t : ℂ) * z₀
    have hw_norm : ‖w‖ = t * R⁻¹ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hz₀_norm]
    have hlt_i : ∀ i : Fin r, ‖α i * w‖ < 1 := fun i ↦ by
      rw [norm_mul, hw_norm]
      have hle : ‖α i‖ * (t * R⁻¹) ≤ R * (t * R⁻¹) :=
        mul_le_mul_of_nonneg_right (hj_max i (Finset.mem_univ i)) (by positivity)
      have heq : R * (t * R⁻¹) = t := by field_simp [hR_pos.ne']
      linarith
    have hhas_i : ∀ i : Fin r,
        HasSum (fun k : ℕ ↦ (α i * w) ^ (k + 1)) ((α i * w) / (1 - α i * w)) := fun i ↦ by
      have h := (hasSum_geometric_of_norm_lt_one (hlt_i i)).mul_left (α i * w)
      simpa only [← pow_succ', ← div_eq_mul_inv] using h
    have hhas_F : HasSum (fun k : ℕ ↦ (∑ i : Fin r, (α i) ^ (k + 1)) * w ^ (k + 1)) (F t) := by
      have h := hasSum_sum (s := (Finset.univ : Finset (Fin r))) fun i _ ↦ hhas_i i
      refine h.congr_fun fun k ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ (mul_pow (α i) w (k + 1)).symm
    have hgeom_M : HasSum (fun k : ℕ ↦ C * ρ ^ (k + 1)) M := by
      have h := (hasSum_geometric_of_lt_one hρ0 hρ1).mul_left (C * ρ)
      refine h.congr_fun fun k ↦ ?_
      rw [mul_assoc, ← pow_succ']
    have hterm_le : ∀ k : ℕ,
        ‖(∑ i : Fin r, (α i) ^ (k + 1)) * w ^ (k + 1)‖ ≤ C * ρ ^ (k + 1) := fun k ↦ by
      rw [norm_mul, norm_pow, hw_norm]
      have h1 := hbound (k + 1) (Nat.succ_pos k)
      have h2 : (t * R⁻¹) ^ (k + 1) ≤ (R⁻¹) ^ (k + 1) :=
        pow_le_pow_left₀ (by positivity) (by nlinarith [inv_nonneg.mpr hR_pos.le]) (k + 1)
      calc ‖∑ i : Fin r, (α i) ^ (k + 1)‖ * (t * R⁻¹) ^ (k + 1)
          ≤ (C * B ^ (k + 1)) * (R⁻¹) ^ (k + 1) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = C * (B * R⁻¹) ^ (k + 1) := by rw [mul_pow, mul_assoc]
        _ = C * ρ ^ (k + 1) := by dsimp only [ρ]; rw [div_eq_mul_inv]
    have hsum_norm : Summable fun k : ℕ ↦ ‖(∑ i : Fin r, (α i) ^ (k + 1)) * w ^ (k + 1)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom_M.summable
    calc ‖F t‖ = ‖∑' k : ℕ, (∑ i : Fin r, (α i) ^ (k + 1)) * w ^ (k + 1)‖ := by
          rw [hhas_F.tsum_eq]
      _ ≤ ∑' k : ℕ, ‖(∑ i : Fin r, (α i) ^ (k + 1)) * w ^ (k + 1)‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k : ℕ, C * ρ ^ (k + 1) :=
          hsum_norm.tsum_le_tsum hterm_le hgeom_M.summable
      _ = M := hgeom_M.tsum_eq
  let I_eq : Finset (Fin r) := Finset.univ.filter fun i ↦ α i = α j
  let I_ne : Finset (Fin r) := Finset.univ.filter fun i ↦ α i ≠ α j
  have hj_eq : j ∈ I_eq := Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩
  have hI_eq_card : (1 : ℝ) ≤ (I_eq.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨j, hj_eq⟩
  have hδ_pos : ∀ i ∈ I_ne, 0 < ‖1 - α i * z₀‖ := fun i hi ↦ by
    have hne_i : α i ≠ α j := (Finset.mem_filter.mp hi).2
    rw [norm_pos_iff, sub_ne_zero]
    intro h1
    apply hne_i
    calc α i = (α i * z₀) * α j := by rw [mul_assoc, inv_mul_cancel₀ hαj_ne, mul_one]
      _ = α j := by rw [← h1, one_mul]
  let δ : ℝ := if h : I_ne.Nonempty then I_ne.inf' h (fun i ↦ ‖1 - α i * z₀‖) else 1
  have hδ0 : 0 < δ := by
    dsimp only [δ]
    split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr hδ_pos
    · norm_num
  have hδ_le : ∀ i ∈ I_ne, δ ≤ ‖1 - α i * z₀‖ := fun i hi ↦ by
    dsimp only [δ]
    rw [dif_pos ⟨i, hi⟩]
    exact Finset.inf'_le (fun i ↦ ‖1 - α i * z₀‖) hi
  set B_err : ℝ := (I_ne.card : ℝ) * (2 / δ)
  have hB_err0 : 0 ≤ B_err := by positivity
  set ε : ℝ := min (min (1 / 2) (δ / 2)) (1 / (4 * (M + B_err + 1)))
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    exact lt_min (lt_min (by norm_num) (by linarith)) (by positivity)
  have hε_half : ε ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_δ : ε ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_bound : ε ≤ 1 / (4 * (M + B_err + 1)) := min_le_right _ _
  set t : ℝ := 1 - ε
  have ht_half : 1 / 2 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have ht1 : t < 1 := by linarith
  have h1mt : (1 : ℂ) - (t : ℂ) = (ε : ℂ) := by
    push_cast [t]; ring
  set w : ℂ := (t : ℂ) * z₀
  have hsplit_F : (ε : ℂ) * F t =
      (∑ i ∈ I_eq, (ε : ℂ) * ((α i * w) / (1 - α i * w))) +
        (∑ i ∈ I_ne, (ε : ℂ) * ((α i * w) / (1 - α i * w))) := by
    dsimp only [F]
    rw [Finset.mul_sum, ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
    congr 1
    ext i
    simp [em]
  have hmain_eq : ∑ i ∈ I_eq, (ε : ℂ) * ((α i * w) / (1 - α i * w)) =
      (I_eq.card : ℂ) * (t : ℂ) := by
    have hterm : ∀ i ∈ I_eq, (ε : ℂ) * ((α i * w) / (1 - α i * w)) = (t : ℂ) := fun i hi ↦ by
      have hi_eq : α i = α j := (Finset.mem_filter.mp hi).2
      have hαw : α i * w = (t : ℂ) := by
        dsimp only [w]
        rw [hi_eq, ← mul_assoc, mul_comm (α j) (t : ℂ), mul_assoc, hαj_z₀, mul_one]
      have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
      rw [hαw, h1mt, mul_div_cancel₀ _ hε_ne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hmain_norm : 1 / 2 ≤ ‖∑ i ∈ I_eq, (ε : ℂ) * ((α i * w) / (1 - α i * w))‖ := by
    rw [hmain_eq, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    nlinarith
  have herr_norm : ‖∑ i ∈ I_ne, (ε : ℂ) * ((α i * w) / (1 - α i * w))‖ ≤ ε * B_err := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ I_ne, ‖(ε : ℂ) * ((α i * w) / (1 - α i * w))‖
        ≤ ∑ _i ∈ I_ne, ε * (2 / δ) := Finset.sum_le_sum fun i hi ↦ ?_
      _ = ε * B_err := by rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [B_err]; ring
    have hαz_le : ‖α i * z₀‖ ≤ 1 := by
      rw [norm_mul, hz₀_norm]
      have h := mul_le_mul_of_nonneg_right (hj_max i (Finset.mem_univ i)) (inv_nonneg.mpr hR_pos.le)
      rwa [mul_inv_cancel₀ hR_pos.ne'] at h
    have hden_eq : 1 - α i * w = (1 - α i * z₀) + (ε : ℂ) * (α i * z₀) := by
      dsimp only [w]
      have ht_eq : (t : ℂ) = 1 - (ε : ℂ) := by push_cast [t]; rfl
      rw [ht_eq]; ring
    have hden_ge : δ / 2 ≤ ‖1 - α i * w‖ := by
      have hrev := norm_sub_norm_le (1 - α i * z₀) (- ((ε : ℂ) * (α i * z₀)))
      rw [sub_neg_eq_add, ← hden_eq, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hε_pos.le] at hrev
      have h1 : ε * ‖α i * z₀‖ ≤ ε := mul_le_of_le_one_right hε_pos.le hαz_le
      have h2 := hδ_le i hi
      linarith
    have hnum_le : ‖α i * w‖ ≤ 1 := by
      have heq : α i * w = (t : ℂ) * (α i * z₀) := by dsimp only [w]; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      nlinarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le, norm_div]
    refine mul_le_mul_of_nonneg_left ?_ hε_pos.le
    calc ‖α i * w‖ / ‖1 - α i * w‖
        ≤ 1 / (δ / 2) := div_le_div₀ zero_le_one hnum_le (by linarith) hden_ge
      _ = 2 / δ := by field_simp [hδ0.ne']
  have hF_norm : ‖(ε : ℂ) * F t‖ ≤ ε * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
    exact mul_le_mul_of_nonneg_left (hF_le t ht0 ht1) hε_pos.le
  have htri : ‖∑ i ∈ I_eq, (ε : ℂ) * ((α i * w) / (1 - α i * w))‖ ≤
      ‖(ε : ℂ) * F t‖ + ‖∑ i ∈ I_ne, (ε : ℂ) * ((α i * w) / (1 - α i * w))‖ := by
    have heq : ∑ i ∈ I_eq, (ε : ℂ) * ((α i * w) / (1 - α i * w)) =
        (ε : ℂ) * F t - ∑ i ∈ I_ne, (ε : ℂ) * ((α i * w) / (1 - α i * w)) := by
      rw [hsplit_F, add_sub_cancel_right]
    rw [heq]
    exact norm_sub_le _ _
  have hε_small : ε * (M + B_err) ≤ 1 / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hε_bound (by linarith only [hM0, hB_err0] : 0 ≤ M + B_err + 1)
    have hrhs : 1 / (4 * (M + B_err + 1)) * (M + B_err + 1) = 1 / 4 := by
      field_simp [show M + B_err + 1 ≠ 0 by linarith only [hM0, hB_err0]]
    rw [hrhs] at hmul
    have hsub : ε * (M + B_err) = ε * (M + B_err + 1) - ε := by ring
    linarith only [hsub, hmul, hε_pos]
  linarith only [hmain_norm, htri, hF_norm, herr_norm, hε_small]

private lemma weil_prime_power_sum_bound (K : Type) [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) :
    ∃ A : ℝ, ∀ D : K[X], D.Monic → Squarefree D → 0 < D.natDegree → ∀ k : ℕ, 0 < k →
      |∑ d ∈ k.divisors, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
          (d : ℝ) * (chi D P : ℝ) ^ (k / d)| ≤
        A * D.natDegree * Real.sqrt (Fintype.card K) ^ k := by
  refine ⟨1, fun D hDm hDs hDpos k hk ↦ ?_⟩
  obtain ⟨r, α, hr_lt, hS_eq⟩ := exists_inverse_roots_primePowerSum hq hDm hDs hDpos
  set B : ℝ := Real.sqrt (Fintype.card K)
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  set C : ℝ := 4 * (D.natDegree + 1 : ℝ) * Real.sqrt (D.natDegree + 1)
  have hC_nonneg : 0 ≤ C := by positivity
  have hpower_bound : ∀ m : ℕ, 1 ≤ m → ‖∑ i : Fin r, (α i) ^ m‖ ≤ C * B ^ m := fun m hm ↦ by
    have hnorm : ‖∑ i : Fin r, (α i) ^ m‖ = |(primePowerSum D m : ℝ)| := by
      rw [← norm_neg, ← hS_eq m hm, Complex.norm_intCast]
    rw [hnorm]
    exact abs_primePowerSum_le_stepanov hq hDm hDs hDpos hm
  have hα_le : ∀ i : Fin r, ‖α i‖ ≤ B := norm_le_of_powerSum_bound α hB_pos hC_nonneg hpower_bound
  have hcast : ∑ d ∈ k.divisors, ∑ P ∈ (monicOfDegree K d).filter Irreducible,
        (d : ℝ) * (chi D P : ℝ) ^ (k / d) = (primePowerSum D k : ℝ) := by
    unfold primePowerSum irredOfDegree
    push_cast
    rfl
  rw [hcast]
  have hnorm_k : |(primePowerSum D k : ℝ)| = ‖∑ i : Fin r, (α i) ^ k‖ := by
    rw [← norm_neg, ← hS_eq k hk, Complex.norm_intCast]
  rw [hnorm_k, one_mul]
  calc ‖∑ i : Fin r, (α i) ^ k‖
      ≤ ∑ i : Fin r, ‖(α i) ^ k‖ := norm_sum_le _ _
    _ = ∑ i : Fin r, ‖α i‖ ^ k := Finset.sum_congr rfl fun i _ ↦ norm_pow (α i) k
    _ ≤ ∑ _i : Fin r, B ^ k := Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hα_le i) k
    _ = (r : ℝ) * B ^ k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (D.natDegree : ℝ) * B ^ k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hr_lt.le) (pow_nonneg hB_pos.le k)

end RayPoleAndMain

end OMA.Proof_arxiv_1804_09847_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_1804_09847_R1_H2_R1.H1 :=
  fun K _ _ hq ↦ OMA.Proof_arxiv_1804_09847_R1_H2_R1_H1.weil_prime_power_sum_bound K hq
