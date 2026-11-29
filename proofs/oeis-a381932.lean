import OMAStatements.S_oeis_a381932
import Mathlib

/-!
# Proof of OEIS A381932: Second leading coefficient of the fractional iterates of exp(x) - 1

We prove the four conjuncts of `OMA.S_oeis_a381932.main`:
1. For each `n : ℕ`, there is a unique polynomial `p : ℚ[X]` such that `p.eval r = coeff (n + 1) (iterateExp r)` for all `r : ℕ`.
2. For each `j : ℕ`, the degree-`j` coefficient of the polynomial representing `j + 1` is `-((j + 1) / (3 * 2 ^ (j + 1))) * (harmonic (j + 1) - 1)`.
3. Concrete verification at `n = 2` (row 2) and `n = 20` (row 20), together with `harmonicDifference 1 = 0` and `harmonicDifference 20 = 40315631`.

## Method
Using commutativity `subst E (iterateExp r) = subst (iterateExp r) E`, taking `coeff (n + 1)` yields a
discrete difference equation `a_n(r + 1) - a_n(r) = ∑_{k=2}^{n+1} (1 / k!) * coeff (n + 1) ((iterateExp r) ^ k)`.
By strong induction on `n`, the right-hand side is a polynomial `Q_n` of degree at most `n - 1`,
which integrates via a discrete antiderivative to a polynomial `p_n` of degree at most `n`.
Only `k = 2` contributes to the degree `n - 1` term of `Q_n`, giving leading coefficient `c_n = 1 / 2 ^ n`.
Only `k = 2, 3` contribute to the degree `n - 2` term of `Q_n`, yielding a linear recurrence for `u_n = 2 ^ n * d_n`
whose first difference telescopes to `u_n / n = -(1 / 3) * (harmonic n - 1)`.
-/

namespace OMA.A381932Proof

open OMA.S_oeis_a381932
open PowerSeries
open scoped PowerSeries Polynomial

noncomputable section

/-! ### Part 1: Degree-bound predicate and polynomial algebra -/

def DegLe (p : ℚ[X]) (m : ℕ) : Prop :=
  ∀ d, m < d → p.coeff d = 0

lemma degLe_zero (m : ℕ) : DegLe 0 m := fun _ _ => Polynomial.coeff_zero _

lemma degLe_C (c : ℚ) (m : ℕ) : DegLe (Polynomial.C c) m := fun d hd => by
  rw [Polynomial.coeff_C]
  split_ifs with h
  · omega
  · rfl

lemma degLe_one (m : ℕ) : DegLe 1 m := by
  simpa using degLe_C 1 m

lemma degLe_X_pow (k : ℕ) : DegLe (Polynomial.X ^ k) k := fun d hd => by
  rw [Polynomial.coeff_X_pow]
  split_ifs with h
  · omega
  · rfl

lemma degLe_mono {p : ℚ[X]} {m n : ℕ} (h : DegLe p m) (hmn : m ≤ n) : DegLe p n :=
  fun d hd => h d (lt_of_le_of_lt hmn hd)

lemma degLe_add {p q : ℚ[X]} {m : ℕ} (hp : DegLe p m) (hq : DegLe q m) : DegLe (p + q) m :=
  fun d hd => by rw [Polynomial.coeff_add, hp d hd, hq d hd, add_zero]

lemma degLe_sub {p q : ℚ[X]} {m : ℕ} (hp : DegLe p m) (hq : DegLe q m) : DegLe (p - q) m :=
  fun d hd => by rw [Polynomial.coeff_sub, hp d hd, hq d hd, sub_zero]

lemma degLe_C_mul {p : ℚ[X]} {m : ℕ} (c : ℚ) (hp : DegLe p m) : DegLe (Polynomial.C c * p) m :=
  fun d hd => by rw [Polynomial.coeff_C_mul, hp d hd, mul_zero]

lemma degLe_sum {ι : Type*} {s : Finset ι} {f : ι → ℚ[X]} {m : ℕ}
    (h : ∀ i ∈ s, DegLe (f i) m) : DegLe (∑ i ∈ s, f i) m := fun d hd => by
  rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun i hi => h i hi d hd

lemma degLe_mul {p q : ℚ[X]} {a b : ℕ} (hp : DegLe p a) (hq : DegLe q b) :
    DegLe (p * q) (a + b) := fun d hd => by
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h1 : a < x.1
  · rw [hp x.1 h1, zero_mul]
  · have h2 : b < x.2 := by omega
    rw [hq x.2 h2, mul_zero]

lemma degLe_eq_sum {p : ℚ[X]} {m : ℕ} (hp : DegLe p m) :
    p = ∑ k ∈ Finset.range (m + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ k := by
  ext d
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hd : d ≤ m
  · rw [Finset.sum_eq_single d]
    · simp
    · intro k _ hkd
      simp [Ne.symm hkd]
    · intro hmem
      exfalso
      exact hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))
  · push Not at hd
    rw [hp d hd, Finset.sum_eq_zero]
    intro k hk
    rw [Finset.mem_range] at hk
    have hkd : k ≠ d := by omega
    simp [Ne.symm hkd]

lemma finsetSum_comp {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (g : ℚ[X]) :
    (∑ i ∈ s, f i).comp g = ∑ i ∈ s, (f i).comp g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_comp, ih]

lemma mul_coeff_top {p q : ℚ[X]} {a b : ℕ} (hp : DegLe p a) (hq : DegLe q b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : a < x.1
    · rw [hp x.1 h1, zero_mul]
    · have h2 : b < x.2 := by
        by_contra h2
        push Not at h1 h2
        apply hne
        ext <;> omega
      rw [hq x.2 h2, mul_zero]
  · intro hmem
    exfalso
    exact hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)

lemma mul_coeff_sub_one {p q : ℚ[X]} {a b : ℕ} (hp : DegLe p a) (hq : DegLe q b)
    (hab : 1 ≤ a + b) :
    (p * q).coeff (a + b - 1) =
      (if a = 0 then 0 else p.coeff (a - 1)) * q.coeff b +
      p.coeff a * (if b = 0 then 0 else q.coeff (b - 1)) := by
  rw [Polynomial.coeff_mul]
  by_cases ha : a = 0
  · subst ha
    have hb : 1 ≤ b := by omega
    rw [if_pos rfl, zero_mul, zero_add, if_neg (by omega)]
    rw [Finset.sum_eq_single (0, b - 1)]
    · simp
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases h1 : 0 < x.1
      · rw [hp x.1 h1, zero_mul]
      · exfalso
        apply hne
        ext <;> omega
    · intro hmem
      exfalso
      exact hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))
  · by_cases hb : b = 0
    · subst hb
      rw [if_neg ha, if_pos rfl, mul_zero, add_zero]
      rw [Finset.sum_eq_single (a - 1, 0)]
      · simp
      · intro x hx hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        by_cases h2 : 0 < x.2
        · rw [hq x.2 h2, mul_zero]
        · exfalso
          apply hne
          ext <;> omega
      · intro hmem
        exfalso
        exact hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))
    · rw [if_neg ha, if_neg hb]
      have hne_pair : (a - 1, b) ≠ (a, b - 1) := by
        intro h
        have := congrArg Prod.fst h
        omega
      have hmem1 : (a - 1, b) ∈ Finset.HasAntidiagonal.antidiagonal (a + b - 1) :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
      have hmem2 : (a, b - 1) ∈ Finset.HasAntidiagonal.antidiagonal (a + b - 1) :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
      rw [← Finset.sum_subset (s₁ := {(a - 1, b), (a, b - 1)})]
      · rw [Finset.sum_pair hne_pair]
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · intro x hx hnot
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        by_cases h1 : a < x.1
        · rw [hp x.1 h1, zero_mul]
        · by_cases h2 : b < x.2
          · rw [hq x.2 h2, mul_zero]
          · exfalso
            push Not at h1 h2
            have : x = (a - 1, b) ∨ x = (a, b - 1) := by
              by_cases hx1 : x.1 = a
              · right; ext <;> omega
              · left; ext <;> omega
            rcases this with h | h
            · exact hnot.1 h
            · exact hnot.2 h

/-! ### Part 2: Discrete antiderivative on `ℚ[X]` -/

def monoAntideriv (d : ℕ) : ℚ[X] :=
  Polynomial.C ((d + 1 : ℚ)⁻¹) *
    (Polynomial.X ^ (d + 1) -
      ∑ j : Fin d, Polynomial.C ((d + 1).choose j.1 : ℚ) * monoAntideriv j.1)

lemma monoAntideriv_eval_zero (d : ℕ) : (monoAntideriv d).eval 0 = 0 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rw [monoAntideriv]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_finsetSum]
    have hsum : ∑ j : Fin d, ((d + 1).choose j.1 : ℚ) * (monoAntideriv j.1).eval 0 = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [ih j.1 j.2, mul_zero]
    rw [hsum, zero_pow (Nat.succ_ne_zero d), sub_zero, mul_zero]

lemma monoAntideriv_degLe (d : ℕ) : DegLe (monoAntideriv d) (d + 1) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rw [monoAntideriv]
    apply degLe_C_mul
    apply degLe_sub (degLe_X_pow (d + 1))
    apply degLe_sum
    intro j _
    apply degLe_C_mul
    exact degLe_mono (ih j.1 j.2) (by omega)

lemma monoAntideriv_diff (d : ℕ) :
    (monoAntideriv d).comp (Polynomial.X + 1) - monoAntideriv d = Polynomial.X ^ d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rw [monoAntideriv]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.pow_comp,
      Polynomial.X_comp, finsetSum_comp]
    rw [← mul_sub]
    have hsub :
        ((Polynomial.X + 1) ^ (d + 1) -
          ∑ j : Fin d, Polynomial.C ((d + 1).choose j.1 : ℚ) *
            (monoAntideriv j.1).comp (Polynomial.X + 1)) -
        (Polynomial.X ^ (d + 1) -
          ∑ j : Fin d, Polynomial.C ((d + 1).choose j.1 : ℚ) * monoAntideriv j.1) =
        ((Polynomial.X + 1) ^ (d + 1) - Polynomial.X ^ (d + 1)) -
          ∑ j : Fin d, Polynomial.C ((d + 1).choose j.1 : ℚ) *
            ((monoAntideriv j.1).comp (Polynomial.X + 1) - monoAntideriv j.1) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hsub]
    have hsum_ih :
        ∑ j : Fin d, Polynomial.C ((d + 1).choose j.1 : ℚ) *
          ((monoAntideriv j.1).comp (Polynomial.X + 1) - monoAntideriv j.1) =
        ∑ j ∈ Finset.range d, Polynomial.C ((d + 1).choose j : ℚ) * Polynomial.X ^ j := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => Polynomial.C ((d + 1).choose j : ℚ) * Polynomial.X ^ j) d]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ih j.1 j.2]
    rw [hsum_ih]
    have hbinom :
        (Polynomial.X + 1 : ℚ[X]) ^ (d + 1) =
          ∑ j ∈ Finset.range (d + 2),
            Polynomial.C ((d + 1).choose j : ℚ) * Polynomial.X ^ j := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [mul_comm]
    rw [hbinom, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, map_one, one_mul, Nat.choose_succ_self_right,
      Nat.cast_add]
    have hcancel :
        ((∑ j ∈ Finset.range d, Polynomial.C ((d + 1).choose j : ℚ) * Polynomial.X ^ j) +
            Polynomial.C ((d : ℚ) + 1) * Polynomial.X ^ d + Polynomial.X ^ (d + 1) -
            Polynomial.X ^ (d + 1)) -
          ∑ j ∈ Finset.range d, Polynomial.C ((d + 1).choose j : ℚ) * Polynomial.X ^ j =
        Polynomial.C ((d : ℚ) + 1) * Polynomial.X ^ d := by
      ring
    rw [hcancel, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (by positivity : (d : ℚ) + 1 ≠ 0),
      map_one, one_mul]

def deltaInv (n : ℕ) (Q : ℚ[X]) : ℚ[X] :=
  ∑ d ∈ Finset.range n, Polynomial.C (Q.coeff d) * monoAntideriv d

lemma deltaInv_eval_zero (n : ℕ) (Q : ℚ[X]) : (deltaInv n Q).eval 0 = 0 := by
  rw [deltaInv, Polynomial.eval_finsetSum]
  exact Finset.sum_eq_zero fun d _ => by
    rw [Polynomial.eval_mul, monoAntideriv_eval_zero, mul_zero]

lemma deltaInv_degLe (n : ℕ) (Q : ℚ[X]) : DegLe (deltaInv n Q) n := by
  rw [deltaInv]
  apply degLe_sum
  intro d hd
  rw [Finset.mem_range] at hd
  apply degLe_C_mul
  exact degLe_mono (monoAntideriv_degLe d) (by omega)

lemma deltaInv_diff {m : ℕ} {Q : ℚ[X]} (hQ : DegLe Q m) :
    (deltaInv (m + 1) Q).comp (Polynomial.X + 1) - deltaInv (m + 1) Q = Q := by
  rw [deltaInv, finsetSum_comp, ← Finset.sum_sub_distrib]
  have hterm :
      ∑ d ∈ Finset.range (m + 1),
        ((Polynomial.C (Q.coeff d) * monoAntideriv d).comp (Polynomial.X + 1) -
          Polynomial.C (Q.coeff d) * monoAntideriv d) =
      ∑ d ∈ Finset.range (m + 1), Polynomial.C (Q.coeff d) * Polynomial.X ^ d := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, ← mul_sub, monoAntideriv_diff]
  rw [hterm, ← degLe_eq_sum hQ]

lemma coeff_X_add_one_pow (m k : ℕ) :
    ((Polynomial.X + 1 : ℚ[X]) ^ m).coeff k = (m.choose k : ℚ) := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  by_cases hkm : k ≤ m
  · rw [Finset.sum_eq_single k]
    · simp [Polynomial.coeff_X_pow]
    · intro j _ hjk
      simp [Polynomial.coeff_X_pow, Ne.symm hjk]
    · intro hmem
      exfalso
      exact hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))
  · push Not at hkm
    rw [Nat.choose_eq_zero_of_lt hkm, Nat.cast_zero, Finset.sum_eq_zero]
    intro j hj
    rw [Finset.mem_range] at hj
    have hjk : j ≠ k := by omega
    simp [Polynomial.coeff_X_pow, Ne.symm hjk]

lemma diff_coeff_sub_one {p : ℚ[X]} {n : ℕ} (hn : 1 ≤ n) (hp : DegLe p n) :
    (p.comp (Polynomial.X + 1) - p).coeff (n - 1) = (n : ℚ) * p.coeff n := by
  conv_lhs => rw [degLe_eq_sum hp]
  rw [finsetSum_comp, ← Finset.sum_sub_distrib, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single n]
  · rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← mul_sub, Polynomial.coeff_C_mul, Polynomial.coeff_sub, coeff_X_add_one_pow,
      Polynomial.coeff_X_pow, if_neg (by omega), sub_zero]
    have hch : n.choose (n - 1) = n := by
      cases n with
      | zero => omega
      | succ m => simp [Nat.choose_succ_self_right]
    rw [hch, mul_comm]
  · intro m hm hmn
    rw [Finset.mem_range] at hm
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← mul_sub, Polynomial.coeff_C_mul, Polynomial.coeff_sub, coeff_X_add_one_pow,
      Polynomial.coeff_X_pow]
    by_cases hmeq : m = n - 1
    · subst hmeq
      simp
    · rw [if_neg (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      simp
  · intro hmem
    exfalso
    exact hmem (Finset.mem_range.mpr (Nat.lt_succ_self n))

lemma diff_coeff_sub_two {p : ℚ[X]} {n : ℕ} (hn : 2 ≤ n) (hp : DegLe p n) :
    (p.comp (Polynomial.X + 1) - p).coeff (n - 2) =
      (n : ℚ) * ((n : ℚ) - 1) / 2 * p.coeff n + ((n : ℚ) - 1) * p.coeff (n - 1) := by
  conv_lhs => rw [degLe_eq_sum hp]
  rw [finsetSum_comp, ← Finset.sum_sub_distrib, Polynomial.finsetSum_coeff]
  have hne : n ≠ n - 1 := by omega
  rw [← Finset.sum_subset (s₁ := {n, n - 1})]
  · rw [Finset.sum_pair hne]
    have h1 :
        ((Polynomial.C (p.coeff n) * Polynomial.X ^ n).comp (Polynomial.X + 1) -
          Polynomial.C (p.coeff n) * Polynomial.X ^ n).coeff (n - 2) =
        (n : ℚ) * ((n : ℚ) - 1) / 2 * p.coeff n := by
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        ← mul_sub, Polynomial.coeff_C_mul, Polynomial.coeff_sub, coeff_X_add_one_pow,
        Polynomial.coeff_X_pow, if_neg (by omega), sub_zero]
      have hch : (n.choose (n - 2) : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
        rw [← Nat.choose_symm (by omega : n - 2 ≤ n)]
        have hsub : n - (n - 2) = 2 := by omega
        rw [hsub, Nat.choose_two_right]
        have hdiv : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
        have hcast : ((n * (n - 1) / 2 : ℕ) : ℚ) = (n * (n - 1) : ℕ) / 2 := by
          exact_mod_cast Nat.cast_div hdiv (by norm_num : (2 : ℚ) ≠ 0)
        rw [hcast]
        push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
        ring
      rw [hch, mul_comm]
    have h2 :
        ((Polynomial.C (p.coeff (n - 1)) * Polynomial.X ^ (n - 1)).comp (Polynomial.X + 1) -
          Polynomial.C (p.coeff (n - 1)) * Polynomial.X ^ (n - 1)).coeff (n - 2) =
        ((n : ℚ) - 1) * p.coeff (n - 1) := by
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        ← mul_sub, Polynomial.coeff_C_mul, Polynomial.coeff_sub, coeff_X_add_one_pow,
        Polynomial.coeff_X_pow, if_neg (by omega), sub_zero]
      have hch : (n - 1).choose (n - 2) = n - 1 := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        simp [Nat.choose_succ_self_right]
      rw [hch, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, mul_comm]
    rw [h1, h2]
  · intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [Finset.mem_range]
    rcases hm with rfl | rfl <;> omega
  · intro m hm hnot
    rw [Finset.mem_range] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← mul_sub, Polynomial.coeff_C_mul, Polynomial.coeff_sub, coeff_X_add_one_pow,
      Polynomial.coeff_X_pow]
    by_cases hmeq : m = n - 2
    · subst hmeq
      simp
    · rw [if_neg (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      simp

/-! ### Part 3: Power series properties of `E` and `iterateExp` -/

lemma constantCoeff_E : constantCoeff E = 0 := by
  simp [E, PowerSeries.constantCoeff_exp]

lemma hasSubst_E : HasSubst E :=
  HasSubst.of_constantCoeff_zero constantCoeff_E

lemma coeff_E (k : ℕ) (hk : 1 ≤ k) : coeff k E = (k.factorial : ℚ)⁻¹ := by
  simp [E, PowerSeries.coeff_exp, Nat.one_le_iff_ne_zero.mp hk]

lemma constantCoeff_iterateExp (r : ℕ) : constantCoeff (iterateExp r) = 0 := by
  induction r with
  | zero => simp [iterateExp]
  | succ r ih =>
    exact PowerSeries.constantCoeff_subst_eq_zero constantCoeff_E (iterateExp r) ih

lemma hasSubst_iterateExp (r : ℕ) : HasSubst (iterateExp r) :=
  HasSubst.of_constantCoeff_zero (constantCoeff_iterateExp r)

lemma iterateExp_comm (r : ℕ) :
    subst E (iterateExp r) = subst (iterateExp r) E := by
  induction r with
  | zero =>
    simp [iterateExp, PowerSeries.subst_X hasSubst_E, PowerSeries.X_subst]
  | succ r ih =>
    calc
      subst E (iterateExp (r + 1))
          = subst E (subst E (iterateExp r)) := rfl
      _ = subst E (subst (iterateExp r) E) := by rw [ih]
      _ = subst (subst E (iterateExp r)) E := by
            rw [PowerSeries.subst_comp_subst_apply (hasSubst_iterateExp r) hasSubst_E E]
      _ = subst (iterateExp (r + 1)) E := rfl

lemma iterateExp_succ_eq (r : ℕ) : iterateExp (r + 1) = subst (iterateExp r) E :=
  iterateExp_comm r

lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommSemiring R] {f : R⟦X⟧}
    (hf : constantCoeff f = 0) {k m : ℕ} (h : m < k) :
    coeff m (f ^ k) = 0 := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hx2 : x.2 = 0
    · have : coeff x.2 f = 0 := by simpa [hx2] using hf
      rw [this, mul_zero]
    · have hx1 : x.1 < k := by omega
      rw [ih hx1, zero_mul]

lemma shift_mul_X {R : Type*} [CommSemiring R] {f : R⟦X⟧} (hf : constantCoeff f = 0) :
    f = X * PowerSeries.mk (fun m => coeff (m + 1) f) := by
  ext m
  cases m with
  | zero =>
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hf
  | succ m =>
    rw [mul_comm, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk]

lemma coeff_pow_shift {R : Type*} [CommSemiring R] {f : R⟦X⟧} (hf : constantCoeff f = 0)
    (k m : ℕ) (hkm : k ≤ m) :
    coeff m (f ^ k) = coeff (m - k) ((PowerSeries.mk (fun j => coeff (j + 1) f)) ^ k) := by
  conv_lhs => rw [shift_mul_X hf, mul_pow]
  have hm : m = (m - k) + k := by omega
  conv_lhs => rw [hm]
  rw [mul_comm, PowerSeries.coeff_mul_X_pow]

lemma coeff_iterateExp_one (r : ℕ) : coeff 1 (iterateExp r) = 1 := by
  induction r with
  | zero => simp [iterateExp]
  | succ r ih =>
    rw [iterateExp_succ_eq, PowerSeries.coeff_subst' (hasSubst_iterateExp r)]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range 2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [constantCoeff_E, coeff_E 1 le_rfl, ih]
    · intro k hk
      simp only [Function.mem_support, ne_eq] at hk
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra h
      push Not at h
      have hz := coeff_pow_eq_zero_of_lt (constantCoeff_iterateExp r) (by omega : 1 < k)
      exact hk (by simp [hz])

lemma coeff_iterateExp_succ_sub (n r : ℕ) (hn : 1 ≤ n) :
    coeff (n + 1) (iterateExp (r + 1)) - coeff (n + 1) (iterateExp r) =
      ∑ k ∈ Finset.Icc 2 (n + 1),
        (k.factorial : ℚ)⁻¹ *
          coeff (n + 1 - k) ((PowerSeries.mk (fun j => coeff (j + 1) (iterateExp r))) ^ k) := by
  rw [iterateExp_succ_eq, PowerSeries.coeff_subst' (hasSubst_iterateExp r)]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 2))]
  · have hsplit : Finset.range (n + 2) = {0, 1} ∪ Finset.Icc 2 (n + 1) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Icc]
      omega
    have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 (n + 1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
      rw [Finset.mem_Icc] at hk2
      omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    have h0 : coeff 0 E = 0 := by
      simpa [PowerSeries.coeff_zero_eq_constantCoeff] using constantCoeff_E
    have h1 : coeff 1 E = 1 := by simpa using coeff_E 1 le_rfl
    simp only [h0, h1, pow_zero, pow_one, zero_mul, one_mul, zero_add, smul_eq_mul]
    rw [add_sub_cancel_left]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    rw [coeff_E k (by omega), coeff_pow_shift (constantCoeff_iterateExp r) k (n + 1) hk.2]
  · intro k hk
    simp only [Function.mem_support, ne_eq] at hk
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra h
    push Not at h
    have hz := coeff_pow_eq_zero_of_lt (constantCoeff_iterateExp r) (by omega : n + 1 < k)
    exact hk (by simp [hz])

/-! ### Part 4: Power series over `ℚ[X]` and construction of `polySeq` -/

lemma coeff_pow_degLe {G : (ℚ[X])⟦X⟧} (hG : ∀ j, DegLe (coeff j G) j) :
    ∀ k m, DegLe (coeff m (G ^ k)) m := by
  intro k
  induction k with
  | zero =>
    intro m
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs
    · exact degLe_one m
    · exact degLe_zero m
  | succ k ih =>
    intro m
    rw [pow_succ, PowerSeries.coeff_mul]
    apply degLe_sum
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [← hx]
    exact degLe_mul (ih x.1) (hG x.2)

lemma coeff_pow_congr {R : Type*} [CommSemiring R] {f g : R⟦X⟧} {N : ℕ}
    (h : ∀ j ≤ N, coeff j f = coeff j g) :
    ∀ k m, m ≤ N → coeff m (f ^ k) = coeff m (g ^ k) := by
  intro k
  induction k with
  | zero =>
    intro m _
    simp
  | succ k ih =>
    intro m hm
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [ih x.1 (by omega), h x.2 (by omega)]

def polySeq : ℕ → ℚ[X]
  | 0 => 1
  | n + 1 =>
    let G : (ℚ[X])⟦X⟧ := PowerSeries.mk fun m => if _ : m < n + 1 then polySeq m else 0
    let Q : ℚ[X] :=
      ∑ k ∈ Finset.Icc 2 (n + 2),
        Polynomial.C ((k.factorial : ℚ)⁻¹) * coeff (n + 2 - k) (G ^ k)
    deltaInv (n + 1) Q

def polyG (n : ℕ) : (ℚ[X])⟦X⟧ :=
  PowerSeries.mk fun m => if m < n then polySeq m else 0

def polyQ (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.Icc 2 (n + 1),
    Polynomial.C ((k.factorial : ℚ)⁻¹) * coeff (n + 1 - k) (polyG n ^ k)

lemma polySeq_zero : polySeq 0 = 1 := by
  rw [polySeq]

lemma polySeq_succ (n : ℕ) : polySeq (n + 1) = deltaInv (n + 1) (polyQ (n + 1)) := by
  rw [polySeq]
  rfl

lemma polySeq_degLe (n : ℕ) : DegLe (polySeq n) n := by
  cases n with
  | zero =>
    rw [polySeq_zero]
    exact degLe_one 0
  | succ n =>
    rw [polySeq_succ]
    exact deltaInv_degLe (n + 1) _

lemma polyG_degLe (n : ℕ) : ∀ j, DegLe (coeff j (polyG n)) j := by
  intro j
  rw [polyG, PowerSeries.coeff_mk]
  split_ifs
  · exact polySeq_degLe j
  · exact degLe_zero j

lemma polyQ_degLe (n : ℕ) (hn : 1 ≤ n) : DegLe (polyQ n) (n - 1) := by
  rw [polyQ]
  apply degLe_sum
  intro k hk
  rw [Finset.mem_Icc] at hk
  apply degLe_C_mul
  exact degLe_mono (coeff_pow_degLe (polyG_degLe n) k (n + 1 - k)) (by omega)

lemma polySeq_diff (n : ℕ) (hn : 1 ≤ n) :
    (polySeq n).comp (Polynomial.X + 1) - polySeq n = polyQ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [polySeq_succ]
  exact deltaInv_diff (polyQ_degLe (m + 1) (by omega))

lemma polySeq_eval_zero (n : ℕ) (hn : 1 ≤ n) : (polySeq n).eval 0 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [polySeq_succ]
  exact deltaInv_eval_zero (m + 1) _

lemma polySeq_represents (n : ℕ) : represents n (polySeq n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      intro r
      rw [polySeq_zero, Polynomial.eval_one, coeff_iterateExp_one]
    | succ n =>
      intro r
      induction r with
      | zero =>
        rw [Nat.cast_zero, polySeq_eval_zero (n + 1) (by omega), iterateExp,
          PowerSeries.coeff_X, if_neg (by omega)]
      | succ r ihr =>
        have hstep :
            (polySeq (n + 1)).eval ((r + 1 : ℕ) : ℚ) - (polySeq (n + 1)).eval (r : ℚ) =
              (polyQ (n + 1)).eval (r : ℚ) := by
          have hd := congrArg (Polynomial.eval (r : ℚ)) (polySeq_diff (n + 1) (by omega))
          simpa [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_one, Nat.cast_add, Nat.cast_one] using hd
        have hQeval :
            (polyQ (n + 1)).eval (r : ℚ) =
              coeff (n + 2) (iterateExp (r + 1)) - coeff (n + 2) (iterateExp r) := by
          rw [coeff_iterateExp_succ_sub (n + 1) r (by omega), polyQ, Polynomial.eval_finsetSum]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_Icc] at hk
          rw [Polynomial.eval_mul, Polynomial.eval_C]
          congr 1
          let ev := Polynomial.evalRingHom (r : ℚ)
          change ev (coeff (n + 2 - k) (polyG (n + 1) ^ k)) = _
          rw [← PowerSeries.coeff_map, map_pow]
          apply coeff_pow_congr (N := n) _ k (n + 2 - k) (by omega)
          intro j hj
          rw [PowerSeries.coeff_map, polyG, PowerSeries.coeff_mk, if_pos (by omega),
            PowerSeries.coeff_mk]
          exact ih j (by omega) r
        linarith

lemma represents_unique {n : ℕ} {p q : ℚ[X]} (hp : represents n p) (hq : represents n q) :
    p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hroot : ∀ r : ℕ, (r : ℚ) ∈ (p - q).roots := fun r => by
    rw [Polynomial.mem_roots hsub, Polynomial.IsRoot, Polynomial.eval_sub, hp r, hq r, sub_self]
  have hinf : Set.Infinite (Set.range (Nat.cast : ℕ → ℚ)) :=
    Set.infinite_range_of_injective Nat.cast_injective
  have hfin : (Set.range (Nat.cast : ℕ → ℚ)).Finite :=
    ((p - q).roots.toFinset.finite_toSet).subset (by
      rintro _ ⟨r, rfl⟩
      exact Multiset.mem_toFinset.mpr (hroot r))
  exact hinf hfin

/-! ### Part 5: Leading coefficient `c_n = 1 / 2 ^ n` -/

def leadC (n : ℕ) : ℚ := (polySeq n).coeff n

lemma leadC_zero : leadC 0 = 1 := by
  simp [leadC, polySeq_zero]

lemma coeff_polyG_sq_top (n m : ℕ) (hmn : m < n) :
    (coeff m (polyG n ^ 2)).coeff m = ∑ i ∈ Finset.range (m + 1), leadC i * leadC (m - i) := by
  rw [sq, PowerSeries.coeff_mul, Polynomial.finsetSum_coeff,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (coeff a (polyG n) * coeff b (polyG n)).coeff m)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have htop := mul_coeff_top (polyG_degLe n i) (polyG_degLe n (m - i))
  have hsum : i + (m - i) = m := by omega
  rw [hsum] at htop
  rw [htop]
  simp only [polyG, PowerSeries.coeff_mk, if_pos (by omega : i < n), if_pos (by omega : m - i < n)]
  rfl

lemma leadC_eq (n : ℕ) : leadC n = (1 : ℚ) / 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp [leadC_zero]
    | succ m =>
      have hdiff := congrArg (fun p => p.coeff m) (polySeq_diff (m + 1) (by omega))
      have hd1 := diff_coeff_sub_one (n := m + 1) (by omega) (polySeq_degLe (m + 1))
      simp only [Nat.add_sub_cancel] at hd1
      rw [hd1] at hdiff
      have hQ : (polyQ (m + 1)).coeff m =
          (1 / 2 : ℚ) * ∑ i ∈ Finset.range (m + 1), leadC i * leadC (m - i) := by
        rw [polyQ, Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single 2]
        · rw [Polynomial.coeff_C_mul]
          have hsub : m + 1 + 1 - 2 = m := by omega
          rw [hsub, coeff_polyG_sq_top (m + 1) m (by omega)]
          norm_num
        · intro k hk hk2
          rw [Finset.mem_Icc] at hk
          rw [Polynomial.coeff_C_mul]
          have hdeg := coeff_pow_degLe (polyG_degLe (m + 1)) k (m + 1 + 1 - k)
          rw [hdeg m (by omega), mul_zero]
        · intro hmem
          exfalso
          exact hmem (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      rw [hQ] at hdiff
      have hsum : ∑ i ∈ Finset.range (m + 1), leadC i * leadC (m - i) =
          ((m + 1 : ℕ) : ℚ) / 2 ^ m := by
        have hterm : ∀ i ∈ Finset.range (m + 1),
            leadC i * leadC (m - i) = (1 : ℚ) / 2 ^ m := by
          intro i hi
          rw [Finset.mem_range] at hi
          rw [ih i (by omega), ih (m - i) (by omega)]
          rw [div_mul_div_comm, one_mul, ← pow_add, Nat.add_sub_of_le (by omega)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      rw [hsum] at hdiff
      change ((m + 1 : ℕ) : ℚ) * leadC (m + 1) = _ at hdiff
      have hpos : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hval : leadC (m + 1) = (1 / 2 : ℚ) * (1 / 2 ^ m) := by
        apply mul_left_cancel₀ hpos
        rw [hdiff]
        ring
      rw [hval, pow_succ]
      ring

/-! ### Part 6: Second leading coefficient `d_n` and harmonic numbers -/

def secD (n : ℕ) : ℚ := if n = 0 then 0 else (polySeq n).coeff (n - 1)

lemma secD_zero : secD 0 = 0 := by simp [secD]

lemma secD_one : secD 1 = 0 := by
  have h0 := polySeq_eval_zero 1 le_rfl
  have hdeg := degLe_eq_sum (polySeq_degLe 1)
  have h1 : (polySeq 1).coeff 0 = 0 := by
    have hev := congrArg (Polynomial.eval 0) hdeg
    rw [h0] at hev
    simp [Finset.sum_range_succ] at hev
    exact hev.symm
  simp [secD, h1]

lemma coeff_polyG_sq_sub_one (n : ℕ) (hn : 2 ≤ n) :
    (coeff (n - 1) (polyG n ^ 2)).coeff (n - 2) =
      2 * ∑ i ∈ Finset.range n, secD i * leadC (n - 1 - i) := by
  rw [sq, PowerSeries.coeff_mul, Polynomial.finsetSum_coeff,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (coeff a (polyG n) * coeff b (polyG n)).coeff (n - 2))]
  have hnr : (n - 1).succ = n := by omega
  rw [hnr]
  have hterm : ∀ i ∈ Finset.range n,
      (coeff i (polyG n) * coeff (n - 1 - i) (polyG n)).coeff (n - 2) =
        secD i * leadC (n - 1 - i) + leadC i * secD (n - 1 - i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hsub1 := mul_coeff_sub_one (polyG_degLe n i) (polyG_degLe n (n - 1 - i)) (by omega)
    have hidx : i + (n - 1 - i) - 1 = n - 2 := by omega
    rw [hidx] at hsub1
    rw [hsub1]
    simp only [polyG, PowerSeries.coeff_mk, if_pos (by omega : i < n),
      if_pos (by omega : n - 1 - i < n)]
    rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hrefl :
      ∑ i ∈ Finset.range n, leadC i * secD (n - 1 - i) =
        ∑ i ∈ Finset.range n, secD i * leadC (n - 1 - i) := by
    rw [← Finset.sum_range_reflect (fun i => leadC i * secD (n - 1 - i)) n]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have h1 : n - 1 - (n - 1 - i) = i := by omega
    rw [h1, mul_comm]
  rw [hrefl, two_mul]

lemma sum_range_succ_nat (m : ℕ) :
    2 * ∑ a ∈ Finset.range (m + 1), (a + 1) = (m + 2) * (m + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

lemma coeff_polyG_cube_top (n : ℕ) (hn : 2 ≤ n) :
    (coeff (n - 2) (polyG n ^ 3)).coeff (n - 2) =
      2 * (n : ℚ) * ((n : ℚ) - 1) / 2 ^ n := by
  rw [pow_succ, PowerSeries.coeff_mul, Polynomial.finsetSum_coeff,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (coeff a (polyG n ^ 2) * coeff b (polyG n)).coeff (n - 2))]
  have hterm : ∀ a ∈ Finset.range (n - 2).succ,
      (coeff a (polyG n ^ 2) * coeff (n - 2 - a) (polyG n)).coeff (n - 2) =
        ((a + 1 : ℕ) : ℚ) / 2 ^ (n - 2) := by
    intro a ha
    rw [Finset.mem_range] at ha
    have htop := mul_coeff_top (coeff_pow_degLe (polyG_degLe n) 2 a) (polyG_degLe n (n - 2 - a))
    have hsum : a + (n - 2 - a) = n - 2 := by omega
    rw [hsum] at htop
    rw [htop, coeff_polyG_sq_top n a (by omega)]
    simp only [polyG, PowerSeries.coeff_mk, if_pos (by omega : n - 2 - a < n)]
    change (∑ i ∈ Finset.range (a + 1), leadC i * leadC (a - i)) * leadC (n - 2 - a) = _
    have hsq : ∑ i ∈ Finset.range (a + 1), leadC i * leadC (a - i) =
        ((a + 1 : ℕ) : ℚ) / 2 ^ a := by
      have ht : ∀ i ∈ Finset.range (a + 1), leadC i * leadC (a - i) = 1 / 2 ^ a := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [leadC_eq i, leadC_eq (a - i), div_mul_div_comm, one_mul, ← pow_add,
          Nat.add_sub_of_le (by omega)]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hsq, leadC_eq (n - 2 - a), div_mul_div_comm, mul_one, ← pow_add,
      Nat.add_sub_of_le (by omega)]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hsum_nat : ∑ a ∈ Finset.range (n - 2).succ, ((a + 1 : ℕ) : ℚ) =
      (n : ℚ) * ((n : ℚ) - 1) / 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hq : (2 : ℚ) * ∑ a ∈ Finset.range (m + 1), ((a + 1 : ℕ) : ℚ) =
        ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) := by
      exact_mod_cast sum_range_succ_nat m
    have hsub : (m + 2 - 2).succ = m + 1 := by omega
    rw [hsub]
    push_cast at hq ⊢
    linarith
  rw [hsum_nat]
  have hpow : (2 : ℚ) ^ n = 4 * 2 ^ (n - 2) := by
    have : n = (n - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  rw [hpow]
  field_simp
  ring

def scaledU (n : ℕ) : ℚ := 2 ^ n * secD n

lemma scaledU_zero : scaledU 0 = 0 := by simp [scaledU, secD_zero]
lemma scaledU_one : scaledU 1 = 0 := by simp [scaledU, secD_one]

lemma scaledU_rec (n : ℕ) (hn : 2 ≤ n) :
    ((n : ℚ) - 1) * scaledU n =
      2 * ∑ i ∈ Finset.range n, scaledU i - (n : ℚ) * ((n : ℚ) - 1) / 6 := by
  have hdiff := congrArg (fun p => p.coeff (n - 2)) (polySeq_diff n (by omega))
  rw [diff_coeff_sub_two hn (polySeq_degLe n)] at hdiff
  have hQ : (polyQ n).coeff (n - 2) =
      (∑ i ∈ Finset.range n, secD i * leadC (n - 1 - i)) +
        (n : ℚ) * ((n : ℚ) - 1) / (3 * 2 ^ n) := by
    rw [polyQ, Polynomial.finsetSum_coeff]
    have hsub : {2, 3} ⊆ Finset.Icc 2 (n + 1) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_Icc]
      rcases hk with rfl | rfl <;> omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
      have h2 :
          (Polynomial.C (((2 : ℕ).factorial : ℚ)⁻¹) * coeff (n + 1 - 2) (polyG n ^ 2)).coeff (n - 2) =
            ∑ i ∈ Finset.range n, secD i * leadC (n - 1 - i) := by
        rw [Polynomial.coeff_C_mul]
        have hidx : n + 1 - 2 = n - 1 := by omega
        rw [hidx, coeff_polyG_sq_sub_one n hn]
        have hfac : (((2 : ℕ).factorial : ℚ)⁻¹) = 1 / 2 := by norm_num
        rw [hfac]
        ring
      have h3 :
          (Polynomial.C (((3 : ℕ).factorial : ℚ)⁻¹) * coeff (n + 1 - 3) (polyG n ^ 3)).coeff (n - 2) =
            (n : ℚ) * ((n : ℚ) - 1) / (3 * 2 ^ n) := by
        rw [Polynomial.coeff_C_mul]
        have hidx : n + 1 - 3 = n - 2 := by omega
        rw [hidx, coeff_polyG_cube_top n hn]
        have hfac : ((3 : ℕ).factorial : ℚ) = 6 := by norm_num
        rw [hfac]
        ring
      rw [h2, h3]
    · intro k hk hnot
      rw [Finset.mem_Icc] at hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [Polynomial.coeff_C_mul]
      have hdeg := coeff_pow_degLe (polyG_degLe n) k (n + 1 - k)
      rw [hdeg (n - 2) (by omega), mul_zero]
  rw [hQ] at hdiff
  have hlead : (polySeq n).coeff n = 1 / 2 ^ n := leadC_eq n
  have hsec : (polySeq n).coeff (n - 1) = secD n := by simp [secD, show n ≠ 0 by omega]
  rw [hlead, hsec] at hdiff
  have hsum :
      2 ^ n * ∑ i ∈ Finset.range n, secD i * leadC (n - 1 - i) =
        2 * ∑ i ∈ Finset.range n, scaledU i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [leadC_eq (n - 1 - i), scaledU]
    have hpow : (2 : ℚ) ^ n = 2 * 2 ^ i * 2 ^ (n - 1 - i) := by
      have : n = 1 + i + (n - 1 - i) := by omega
      conv_lhs => rw [this, pow_add, pow_add, pow_one]
    rw [hpow]
    field_simp
  have hmul := congrArg (fun x => (2 : ℚ) ^ n * x) hdiff
  have h2ne : (2 : ℚ) ^ n ≠ 0 := by positivity
  have h1 : (2 : ℚ) ^ n * ((n : ℚ) * ((n : ℚ) - 1) / 2 * (1 / 2 ^ n) + ((n : ℚ) - 1) * secD n) =
      (n : ℚ) * ((n : ℚ) - 1) / 2 + ((n : ℚ) - 1) * scaledU n := by
    rw [scaledU]
    field_simp
  have h2 : (2 : ℚ) ^ n * ((n : ℚ) * ((n : ℚ) - 1) / (3 * 2 ^ n)) =
      (n : ℚ) * ((n : ℚ) - 1) / 3 := by
    field_simp
  rw [h1, mul_add, hsum, h2] at hmul
  linarith

lemma harmonic_1 : harmonic 1 = 1 := by
  simp [harmonic]

lemma harmonic_2 : harmonic 2 = 3 / 2 := by
  rw [harmonic_succ, harmonic_1]
  norm_num

lemma scaledU_formula (j : ℕ) :
    scaledU (j + 1) = -(((j + 1 : ℕ) : ℚ) / 3) * (harmonic (j + 1) - 1) := by
  induction j with
  | zero =>
    simp [scaledU_one]
  | succ k ih =>
    cases k with
    | zero =>
      have h2 := scaledU_rec 2 le_rfl
      rw [Finset.sum_range_succ, Finset.sum_range_one, scaledU_zero, scaledU_one] at h2
      rw [harmonic_2]
      norm_num at h2 ⊢
      linarith
    | succ m =>
      have hrec1 := scaledU_rec (m + 2) (by omega)
      have hrec2 := scaledU_rec (m + 3) (by omega)
      rw [Finset.sum_range_succ] at hrec2
      have hstep :
          ((m + 2 : ℕ) : ℚ) * scaledU (m + 3) =
            ((m + 3 : ℕ) : ℚ) * scaledU (m + 2) - ((m + 2 : ℕ) : ℚ) / 3 := by
        push_cast at hrec1 hrec2 ⊢
        linarith
      rw [ih] at hstep
      have hh : harmonic (m + 3) = harmonic (m + 2) + ((m + 3 : ℚ))⁻¹ := by
        rw [harmonic_succ]
        push_cast
        ring
      rw [hh]
      have hne : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      have hne3 : ((m + 3 : ℕ) : ℚ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hne
      rw [hstep]
      push_cast at hne3 ⊢
      field_simp
      ring

lemma polySeq_coeff_sub_one (j : ℕ) :
    (polySeq (j + 1)).coeff j =
      -((j + 1 : ℚ) / (3 * 2 ^ (j + 1))) * (harmonic (j + 1) - 1) := by
  have h := scaledU_formula j
  rw [scaledU, secD, if_neg (Nat.succ_ne_zero j)] at h
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
  have h2ne : (2 : ℚ) ^ (j + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ h2ne
  rw [h]
  field_simp

/-! ### Part 7: Numerical evaluations for rows 2 and 20 -/

lemma harmonic_20 : harmonic 20 = 55835135 / 15519504 := by
  simp only [harmonic, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num

lemma part3 (p : ℚ[X]) (hp : represents 2 p) :
    |(p.coeff 1).num| = 1 ∧ harmonicDifference 1 = 0 := by
  have hpeq : p = polySeq 2 := represents_unique hp (polySeq_represents 2)
  subst hpeq
  have hc : (polySeq 2).coeff 1 = -((1 + 1 : ℚ) / (3 * 2 ^ 2)) * (harmonic 2 - 1) :=
    polySeq_coeff_sub_one 1
  constructor
  · rw [hc, harmonic_2]
    norm_num
  · simp [harmonicDifference]

lemma part4 (p : ℚ[X]) (hp : represents 20 p) :
    |(p.coeff 19).num| = 201578155 ∧ harmonicDifference 20 = 40315631 := by
  have hpeq : p = polySeq 20 := represents_unique hp (polySeq_represents 20)
  subst hpeq
  have hc : (polySeq 20).coeff 19 = -((19 + 1 : ℚ) / (3 * 2 ^ 20)) * (harmonic 20 - 1) :=
    polySeq_coeff_sub_one 19
  constructor
  · rw [hc, harmonic_20]
    norm_num
  · rw [harmonicDifference, harmonic_20]
    norm_num

end

end OMA.A381932Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a381932.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨OMA.A381932Proof.polySeq n, OMA.A381932Proof.polySeq_represents n,
      fun q hq => OMA.A381932Proof.represents_unique hq (OMA.A381932Proof.polySeq_represents n)⟩
  · intro j p hp
    have hpeq : p = OMA.A381932Proof.polySeq (j + 1) :=
      OMA.A381932Proof.represents_unique hp (OMA.A381932Proof.polySeq_represents (j + 1))
    subst hpeq
    exact OMA.A381932Proof.polySeq_coeff_sub_one j
  · exact OMA.A381932Proof.part3
  · exact OMA.A381932Proof.part4
