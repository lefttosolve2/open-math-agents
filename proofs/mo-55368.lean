import OMAStatements.S_mo_55368
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace MO55368

open OMA.S_mo_55368 LieAlgebra LieAlgebra.IsKilling LieModule

universe u v

/-! ### Section 1: Finite nilpotent exponentials, symmetric tensors of `GL₂(ℂ)`, and Sylvester
continuity -/

section NilExp

variable {E : Type v} [AddCommGroup E] [Module ℂ E]

noncomputable def nilExp (N : ℕ) (A : Module.End ℂ E) : Module.End ℂ E :=
  ∑ k ∈ Finset.range N, ((k.factorial : ℂ)⁻¹) • (A ^ k)

lemma nilExp_zero (N : ℕ) (hN : 0 < N) : nilExp N (0 : Module.End ℂ E) = 1 := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN) with ⟨m, rfl⟩
  rw [nilExp, Finset.sum_range_succ']
  simp

lemma nilExp_mul_of_commute (N : ℕ) {A B : Module.End ℂ E} (hcomm : Commute A B)
    (hA : A ^ N = 0) (hB : B ^ N = 0) (hAB : (A + B) ^ N = 0) :
    nilExp N A * nilExp N B = nilExp N (A + B) := by
  have pow_ge : ∀ {X : Module.End ℂ E}, X ^ N = 0 → ∀ k, N ≤ k → X ^ k = 0 := by
    intro X hX k hk
    rcases Nat.exists_eq_add_of_le hk with ⟨d, rfl⟩
    rw [pow_add, hX, zero_mul]
  have vanish : ∀ p : ℕ × ℕ, ¬ (p.1 < N ∧ p.2 < N) →
      ((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) • (A ^ p.1 * B ^ p.2) = 0 := by
    rintro ⟨a, b⟩ hab
    by_cases ha : a < N
    · have hb : N ≤ b := by omega
      simp [pow_ge hB b hb]
    · have ha' : N ≤ a := by omega
      simp [pow_ge hA a ha']
  have hRHS : nilExp N (A + B) =
      ∑ k ∈ Finset.range (2 * N), ((k.factorial : ℂ)⁻¹) • ((A + B) ^ k) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
    rw [Finset.mem_range, not_lt] at hk
    rw [pow_ge hAB k hk, smul_zero]
  rw [hRHS, nilExp, nilExp, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm]
  rw [← Finset.sum_product']
  let S : Finset (ℕ × ℕ) := (Finset.range (2 * N)).biUnion Finset.antidiagonal
  have hsub : Finset.range N ×ˢ Finset.range N ⊆ S := by
    rintro ⟨a, b⟩ h
    simp only [Finset.mem_product, Finset.mem_range] at h
    exact Finset.mem_biUnion.mpr ⟨a + b, Finset.mem_range.mpr (by omega),
      Finset.mem_antidiagonal.mpr rfl⟩
  rw [Finset.sum_subset hsub (fun p _ hp => vanish p (by
    simpa [Finset.mem_product, Finset.mem_range] using hp))]
  rw [Finset.sum_biUnion (fun k₁ _ k₂ _ hne => Finset.disjoint_left.mpr fun p h₁ h₂ =>
    hne ((Finset.mem_antidiagonal.mp h₁).symm.trans (Finset.mem_antidiagonal.mp h₂)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hcomm.add_pow', Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← Finset.mem_antidiagonal.mp hp]
  have hf1 : (p.1.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (p.2.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfk : ((p.1 + p.2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch : (((p.1 + p.2).choose p.1 : ℂ)) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ) =
      ((p.1 + p.2).factorial : ℂ) := by
    have := Nat.add_choose_mul_factorial_mul_factorial p.2 p.1
    rw [add_comm] at this
    have h2 : (p.1 + p.2).choose p.1 * p.1.factorial * p.2.factorial = (p.1 + p.2).factorial := by
      linarith
    exact_mod_cast h2
  congr 1
  field_simp
  linear_combination -hch

lemma nilExp_smul_mul_neg (N : ℕ) (hN : 0 < N) {A : Module.End ℂ E} (hA : A ^ N = 0) (s : ℂ) :
    nilExp N (s • A) * nilExp N ((-s) • A) = 1 := by
  have hs : ∀ t : ℂ, (t • A) ^ N = 0 := fun t => by rw [smul_pow, hA, smul_zero]
  have hcomm : Commute (s • A) ((-s) • A) := (Commute.refl A).smul_left s |>.smul_right (-s)
  have hsum : s • A + (-s) • A = 0 := by rw [← add_smul, add_neg_cancel, zero_smul]
  rw [nilExp_mul_of_commute N hcomm (hs s) (hs (-s)) (by rw [hsum, zero_pow (Nat.ne_of_gt hN)]),
    hsum, nilExp_zero N hN]

def adEnd (A : Module.End ℂ E) : Module.End ℂ (Module.End ℂ E) where
  toFun X := A * X - X * A
  map_add' X Y := by noncomm_ring
  map_smul' c X := by ext; simp [smul_sub]

lemma adEnd_pow_apply (A X : Module.End ℂ E) :
    ∀ k : ℕ, (adEnd A ^ k) X =
      ∑ p ∈ Finset.antidiagonal k,
        ((k.choose p.1 : ℂ) * (-1 : ℂ) ^ p.2) • (A ^ p.1 * X * A ^ p.2)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', Module.End.mul_apply, adEnd_pow_apply A X k]
    simp only [adEnd, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc, ← Finset.sum_sub_distrib]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have h1 :
        (∑ i ∈ Finset.range (k + 1),
          (((k.choose i : ℂ) * (-1 : ℂ) ^ (k - i)) • (A * (A ^ i * X * A ^ (k - i))) -
            ((k.choose i : ℂ) * (-1 : ℂ) ^ (k - i)) • (A ^ i * X * A ^ (k - i) * A))) =
        (∑ i ∈ Finset.range (k + 1),
          ((k.choose i : ℂ) * (-1 : ℂ) ^ (k - i)) • (A ^ (i + 1) * X * A ^ (k - i))) +
        (∑ i ∈ Finset.range (k + 1),
          ((k.choose i : ℂ) * (-1 : ℂ) ^ (k + 1 - i)) • (A ^ i * X * A ^ (k + 1 - i))) := by
      rw [Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, ← mul_assoc, ← pow_succ']
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsub : k + 1 - i = k - i + 1 := by omega
        rw [hsub, pow_succ (-1 : ℂ), pow_succ A, ← mul_assoc, ← neg_smul]
        congr 1
        ring
    rw [h1]
    conv_lhs =>
      arg 1
      rw [← zero_add (∑ i ∈ Finset.range (k + 1), _)]
    have hshift :
        (0 : Module.End ℂ E) +
          (∑ i ∈ Finset.range (k + 1),
            ((k.choose i : ℂ) * (-1 : ℂ) ^ (k - i)) • (A ^ (i + 1) * X * A ^ (k - i))) =
        ∑ i ∈ Finset.range (k + 2),
          ((if i = 0 then (0 : ℂ) else (k.choose (i - 1) : ℂ)) * (-1 : ℂ) ^ (k + 1 - i)) •
            (A ^ i * X * A ^ (k + 1 - i)) := by
      symm
      rw [Finset.sum_range_succ', add_comm]
      simp only [↓reduceIte, zero_mul, zero_smul, zero_add, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.add_sub_cancel, Nat.reduceSubDiff]
    have hext :
        (∑ i ∈ Finset.range (k + 1),
          ((k.choose i : ℂ) * (-1 : ℂ) ^ (k + 1 - i)) • (A ^ i * X * A ^ (k + 1 - i))) =
        ∑ i ∈ Finset.range (k + 2),
          ((k.choose i : ℂ) * (-1 : ℂ) ^ (k + 1 - i)) • (A ^ i * X * A ^ (k + 1 - i)) := by
      symm
      rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_smul, add_zero]
    rw [hshift, hext, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul]
    congr 1
    rcases i with _ | j
    · simp
    · simp [Nat.choose_succ_succ, add_mul]

lemma nilExp_conj (N : ℕ) {A : Module.End ℂ E} (hA : A ^ N = 0) (X : Module.End ℂ E) :
    nilExp N A * X * nilExp N (-A) =
      ∑ k ∈ Finset.range (2 * N), ((k.factorial : ℂ)⁻¹) • ((adEnd A ^ k) X) := by
  have pow_ge : ∀ k, N ≤ k → A ^ k = 0 := fun k hk => by
    rcases Nat.exists_eq_add_of_le hk with ⟨d, rfl⟩
    rw [pow_add, hA, zero_mul]
  have vanish : ∀ p : ℕ × ℕ, ¬ (p.1 < N ∧ p.2 < N) →
      ((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ p.2) •
        (A ^ p.1 * X * A ^ p.2) = 0 := by
    rintro ⟨a, b⟩ hab
    by_cases ha : a < N
    · simp [pow_ge b (by omega)]
    · simp [pow_ge a (by omega)]
  have hneg_pow : ∀ j : ℕ, (-A) ^ j = ((-1 : ℂ) ^ j) • (A ^ j) := fun j => by
    rw [← neg_one_smul ℂ A, smul_pow]
  rw [nilExp, nilExp, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, hneg_pow, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hmul :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((i.factorial : ℂ)⁻¹ * ((j.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ j)) • (A ^ i * X * A ^ j)) =
      ∑ p ∈ Finset.range N ×ˢ Finset.range N,
        ((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ p.2) •
          (A ^ p.1 * X * A ^ p.2) := by
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => by congr 1; ring
  rw [hmul]
  let S : Finset (ℕ × ℕ) := (Finset.range (2 * N)).biUnion Finset.antidiagonal
  have hsub : Finset.range N ×ˢ Finset.range N ⊆ S := by
    rintro ⟨a, b⟩ h
    simp only [Finset.mem_product, Finset.mem_range] at h
    exact Finset.mem_biUnion.mpr ⟨a + b, Finset.mem_range.mpr (by omega),
      Finset.mem_antidiagonal.mpr rfl⟩
  rw [Finset.sum_subset hsub (fun p _ hp => vanish p (by
    simpa [Finset.mem_product, Finset.mem_range] using hp))]
  rw [Finset.sum_biUnion (fun k₁ _ k₂ _ hne => Finset.disjoint_left.mpr fun p h₁ h₂ =>
    hne ((Finset.mem_antidiagonal.mp h₁).symm.trans (Finset.mem_antidiagonal.mp h₂)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [adEnd_pow_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [smul_smul, ← Finset.mem_antidiagonal.mp hp]
  have hf1 : (p.1.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (p.2.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfk : ((p.1 + p.2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch : (((p.1 + p.2).choose p.1 : ℂ)) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ) =
      ((p.1 + p.2).factorial : ℂ) := by
    have := Nat.add_choose_mul_factorial_mul_factorial p.2 p.1
    rw [add_comm] at this
    have h2 : (p.1 + p.2).choose p.1 * p.1.factorial * p.2.factorial = (p.1 + p.2).factorial := by
      linarith
    exact_mod_cast h2
  have hch0 : (((p.1 + p.2).choose p.1 : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  congr 1
  rw [← hch]
  field_simp

lemma nilExp_conj_of_ad_cube_zero (N : ℕ) (hN : 2 ≤ N) {A : Module.End ℂ E} (hA : A ^ N = 0)
    {X : Module.End ℂ E} (h3 : adEnd A (adEnd A (adEnd A X)) = 0) :
    nilExp N A * X * nilExp N (-A) =
      X + adEnd A X + (2 : ℂ)⁻¹ • adEnd A (adEnd A X) := by
  rw [nilExp_conj N hA X]
  have hsub : Finset.range 3 ⊆ Finset.range (2 * N) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · simp [Finset.sum_range_succ, pow_succ', Nat.factorial]
  · intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    rcases Nat.exists_eq_add_of_le hk with ⟨d, rfl⟩
    have hzero : ∀ d : ℕ, (adEnd A ^ (3 + d)) X = 0 := by
      intro d; induction d with
      | zero => simpa [pow_succ'] using h3
      | succ d ih =>
        rw [show 3 + (d + 1) = (3 + d) + 1 by omega, pow_succ', Module.End.mul_apply, ih, map_zero]
    rw [hzero d, smul_zero]

lemma nilExp_adjoint {F : Type v} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (N : ℕ) {A A' : Module.End ℂ F} (hadj : ∀ u v : F, inner ℂ (A u) v = inner ℂ u (A' v))
    (u v : F) :
    inner ℂ (nilExp N A u) v = inner ℂ u (nilExp N A' v) := by
  have hpow : ∀ k u v, inner ℂ ((A ^ k) u) v = inner ℂ u ((A' ^ k) v) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro u v
      rw [pow_succ', pow_succ, Module.End.mul_apply, Module.End.mul_apply, hadj, ih]
  simp only [nilExp, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [hpow k u v]

end NilExp

/-! ### Covariant tensor representation of `GL₂(ℂ)` and symmetric basis `basisQ m r` -/

section SymTens

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

abbrev Tens (m : ℕ) := (Fin m → Fin 2) → ℂ

def onesCount {m : ℕ} (idx : Fin m → Fin 2) : ℕ :=
  (Finset.univ.filter fun t : Fin m => idx t = 1).card

def basisQ (m r : ℕ) : Tens m :=
  fun idx => if onesCount idx = r then 1 else 0

def tensAct (m : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) : Module.End ℂ (Tens m) where
  toFun f idx := ∑ j : Fin m → Fin 2, (∏ t : Fin m, g (idx t) (j t)) * f j
  map_add' f₁ f₂ := by
    funext idx
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext idx
    simp [Finset.mul_sum, mul_left_comm]

lemma tendsto_tensAct_apply (m : ℕ) (g : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (g₀ : Matrix (Fin 2) (Fin 2) ℂ) (l : Filter ℝ)
    (hg : ∀ α β : Fin 2, Filter.Tendsto (fun a => g a α β) l (nhds (g₀ α β)))
    (T : Tens m) (idx : Fin m → Fin 2) :
    Filter.Tendsto (fun a => tensAct m (g a) T idx) l (nhds (tensAct m g₀ T idx)) := by
  simp only [tensAct, LinearMap.coe_mk, AddHom.coe_mk]
  refine tendsto_finsetSum Finset.univ fun j _ => ?_
  exact (tendsto_finsetProd Finset.univ fun t _ => hg (idx t) (j t)).mul_const (T j)

lemma tensAct_one (m : ℕ) : tensAct m (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  apply LinearMap.ext; intro f; funext idx
  change (∑ j : Fin m → Fin 2, (∏ t : Fin m, (1 : Matrix (Fin 2) (Fin 2) ℂ) (idx t) (j t)) * f j) =
    f idx
  rw [Finset.sum_eq_single idx]
  · simp
  · intro j _ hne
    have ⟨t, ht⟩ : ∃ t, idx t ≠ j t := Function.ne_iff.mp hne.symm
    have hp : (∏ s : Fin m, (1 : Matrix (Fin 2) (Fin 2) ℂ) (idx s) (j s)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t) (Matrix.one_apply_ne ht)
    rw [hp, zero_mul]
  · intro h; exact absurd (Finset.mem_univ idx) h

lemma tensAct_mul (m : ℕ) (g₁ g₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    tensAct m (g₁ * g₂) = tensAct m g₁ * tensAct m g₂ := by
  apply LinearMap.ext; intro f; funext idx
  simp only [tensAct, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.mul_apply, Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, Finset.prod_mul_distrib]

lemma tensAct_lower (m r : ℕ) (s : ℂ) :
    tensAct m !![(1 : ℂ), 0; s, 1] (basisQ m r) =
      ∑ k ∈ Finset.range (m + 1),
        (if r ≤ k then (k.choose r : ℂ) * s ^ (k - r) else 0) • basisQ m k := by
  funext idx
  simp only [tensAct, LinearMap.coe_mk, AddHom.coe_mk, basisQ, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  set S : Finset (Fin m) := Finset.univ.filter fun t => idx t = 1
  have hk : onesCount idx < m + 1 := Nat.lt_succ_of_le (by
    simpa [onesCount] using Finset.card_le_univ S)
  rw [Finset.sum_eq_single (onesCount idx)
    (fun k _ hne => if_neg (Ne.symm hne)) (fun h => absurd (Finset.mem_range.mpr hk) h),
    if_pos rfl]
  have hterm : ∀ j : Fin m → Fin 2,
      (if onesCount j = r then ∏ t : Fin m, !![(1 : ℂ), 0; s, 1] (idx t) (j t) else 0) =
      if (Finset.univ.filter fun t => j t = 1) ∈ S.powersetCard r then
        s ^ (onesCount idx - r)
      else 0 := by
    intro j
    set T : Finset (Fin m) := Finset.univ.filter fun t => j t = 1
    by_cases hcard : onesCount j = r
    · rw [if_pos hcard]
      have hcard' : T.card = r := hcard
      by_cases hsub : T ⊆ S
      · rw [if_pos (Finset.mem_powersetCard.mpr ⟨hsub, hcard'⟩)]
        have hval : ∀ t : Fin m, !![(1 : ℂ), 0; s, 1] (idx t) (j t) =
            if t ∈ S \ T then s else 1 := by
          intro t
          have htS : t ∈ S ↔ idx t = 1 := Finset.mem_filter.trans (and_iff_right (Finset.mem_univ t))
          have htT : t ∈ T ↔ j t = 1 := Finset.mem_filter.trans (and_iff_right (Finset.mem_univ t))
          have hTS : j t = 1 → idx t = 1 := fun h => htS.mp (hsub (htT.mpr h))
          rcases fin2_cases (idx t) with h1 | h1 <;> rcases fin2_cases (j t) with h2 | h2
          · simp [htS, htT, h1, h2]
          · exact absurd (hTS h2) (by simp [h1])
          · simp [htS, htT, h1, h2]
          · simp [htS, htT, h1, h2]
        simp_rw [hval]
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
          show (Finset.univ.filter fun t => t ∈ S \ T) = S \ T by ext t; simp,
          Finset.card_sdiff_of_subset hsub, hcard']; rfl
      · rw [if_neg (fun h => hsub (Finset.mem_powersetCard.mp h).1)]
        rw [Finset.not_subset] at hsub
        rcases hsub with ⟨t, htT, htS⟩
        refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
        have hj1 : j t = 1 := (Finset.mem_filter.mp htT).2
        have hi1 : idx t ≠ 1 := fun h => htS (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)
        have hi0 : idx t = 0 := by rcases fin2_cases (idx t) with h | h <;> simp_all
        simp [hi0, hj1]
    · rw [if_neg hcard, if_neg (fun h => hcard (Finset.mem_powersetCard.mp h).2)]
  simp_rw [hterm]
  have hbij :
      (∑ j : Fin m → Fin 2,
        if (Finset.univ.filter fun t => j t = 1) ∈ S.powersetCard r then
          s ^ (onesCount idx - r)
        else 0) =
      ∑ _T ∈ S.powersetCard r, s ^ (onesCount idx - r) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ => Finset.univ.filter fun t => j t = 1)
      (fun j hj => (Finset.mem_filter.mp hj).2)
      (fun j₁ _ j₂ _ heq => funext fun t => by
        have h := Finset.ext_iff.mp heq t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
        rcases fin2_cases (j₁ t) with h1 | h1 <;> rcases fin2_cases (j₂ t) with h2 | h2 <;> simp_all)
      (fun T hT => ⟨fun t => if t ∈ T then 1 else 0, by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        convert hT; ext t; simp, by ext t; simp⟩)
      (fun _ _ => rfl)
  rw [hbij, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  change (S.card.choose r : ℂ) * s ^ (onesCount idx - r) = _
  have hSc : S.card = onesCount idx := rfl
  rw [hSc]
  split_ifs with hle
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hle), Nat.cast_zero, zero_mul]

lemma tensAct_upper (m r : ℕ) (s : ℂ) :
    tensAct m !![(1 : ℂ), s; 0, 1] (basisQ m r) =
      ∑ k ∈ Finset.range (m + 1),
        (if k ≤ r then ((m - k).choose (r - k) : ℂ) * s ^ (r - k) else 0) • basisQ m k := by
  funext idx
  simp only [tensAct, LinearMap.coe_mk, AddHom.coe_mk, basisQ, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  set S : Finset (Fin m) := Finset.univ.filter fun t => idx t = 1
  have hScard : S.card ≤ m := by simpa using Finset.card_le_univ S
  have hk : onesCount idx < m + 1 := Nat.lt_succ_of_le hScard
  rw [Finset.sum_eq_single (onesCount idx)
    (fun k _ hne => if_neg (Ne.symm hne)) (fun h => absurd (Finset.mem_range.mpr hk) h),
    if_pos rfl]
  by_cases hle : onesCount idx ≤ r
  · rw [if_pos hle]
    have hterm : ∀ j : Fin m → Fin 2,
        (if onesCount j = r then ∏ t : Fin m, !![(1 : ℂ), s; 0, 1] (idx t) (j t) else 0) =
        if (Finset.univ.filter fun t => j t = 1) \ S ∈ Sᶜ.powersetCard (r - onesCount idx) ∧
            S ⊆ (Finset.univ.filter fun t => j t = 1) then
          s ^ (r - onesCount idx)
        else 0 := by
      intro j
      set T : Finset (Fin m) := Finset.univ.filter fun t => j t = 1
      by_cases hsub : S ⊆ T
      · have hcard_iff : onesCount j = r ↔ (T \ S).card = r - onesCount idx := by
          have hc : (T \ S).card = onesCount j - onesCount idx := Finset.card_sdiff_of_subset hsub
          have hge : onesCount idx ≤ onesCount j := Finset.card_le_card hsub
          omega
        have hsubc : T \ S ⊆ Sᶜ := fun t ht => Finset.mem_compl.mpr (Finset.mem_sdiff.mp ht).2
        by_cases hcard : onesCount j = r
        · rw [if_pos hcard, if_pos ⟨Finset.mem_powersetCard.mpr ⟨hsubc, hcard_iff.mp hcard⟩, hsub⟩]
          have hval : ∀ t : Fin m, !![(1 : ℂ), s; 0, 1] (idx t) (j t) =
              if t ∈ T \ S then s else 1 := by
            intro t
            have htS : t ∈ S ↔ idx t = 1 :=
              Finset.mem_filter.trans (and_iff_right (Finset.mem_univ t))
            have htT : t ∈ T ↔ j t = 1 :=
              Finset.mem_filter.trans (and_iff_right (Finset.mem_univ t))
            have hST : idx t = 1 → j t = 1 := fun h => htT.mp (hsub (htS.mpr h))
            rcases fin2_cases (idx t) with h1 | h1 <;> rcases fin2_cases (j t) with h2 | h2
            · simp [htS, htT, h1, h2]
            · simp [htS, htT, h1, h2]
            · exact absurd (hST h1) (by simp [h2])
            · simp [htS, htT, h1, h2]
          simp_rw [hval]
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
            show (Finset.univ.filter fun t => t ∈ T \ S) = T \ S by ext t; simp,
            hcard_iff.mp hcard]
        · rw [if_neg hcard, if_neg (fun h =>
            hcard (hcard_iff.mpr (Finset.mem_powersetCard.mp h.1).2))]
      · have hnot : ¬ (T \ S ∈ Sᶜ.powersetCard (r - onesCount idx) ∧ S ⊆ T) := fun h => hsub h.2
        rw [if_neg hnot]
        split_ifs with hcard
        · rw [Finset.not_subset] at hsub
          rcases hsub with ⟨t, htS, htT⟩
          refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
          have hi1 : idx t = 1 := (Finset.mem_filter.mp htS).2
          have hj1 : j t ≠ 1 := fun h => htT (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)
          have hj0 : j t = 0 := by rcases fin2_cases (j t) with h | h <;> simp_all
          simp [hi1, hj0]
        · rfl
    simp_rw [hterm, ← Finset.sum_filter]
    have hbij :
        (∑ _j ∈ Finset.univ.filter (fun j : Fin m → Fin 2 =>
          (Finset.univ.filter fun t => j t = 1) \ S ∈ Sᶜ.powersetCard (r - onesCount idx) ∧
            S ⊆ (Finset.univ.filter fun t => j t = 1)), s ^ (r - onesCount idx)) =
        ∑ _U ∈ Sᶜ.powersetCard (r - onesCount idx), s ^ (r - onesCount idx) := by
      refine Finset.sum_bij (fun j _ => (Finset.univ.filter fun t => j t = 1) \ S)
        (fun j hj => (Finset.mem_filter.mp hj).2.1)
        (fun j₁ hj₁ j₂ hj₂ heq => funext fun t => by
          have hs1 := (Finset.mem_filter.mp hj₁).2.2
          have hs2 := (Finset.mem_filter.mp hj₂).2.2
          have hu : (Finset.univ.filter fun s => j₁ s = 1) =
              (Finset.univ.filter fun s => j₂ s = 1) := by
            rw [← Finset.sdiff_union_of_subset hs1, ← Finset.sdiff_union_of_subset hs2, heq]
          have ht := Finset.ext_iff.mp hu t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          rcases fin2_cases (j₁ t) with h1 | h1 <;> rcases fin2_cases (j₂ t) with h2 | h2 <;> simp_all)
        (fun U hU => ⟨fun t => if t ∈ U ∪ S then 1 else 0, by
          have hdisj : Disjoint U S := Finset.disjoint_left.mpr fun t htU htS =>
            (Finset.mem_compl.mp ((Finset.mem_powersetCard.mp hU).1 htU)) htS
          have hfilt : (Finset.univ.filter fun t => (if t ∈ U ∪ S then (1 : Fin 2) else 0) = 1) =
              U ∪ S := by ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ite_eq_left_iff]; exact ⟨fun h => Classical.byContradiction fun hn => by simpa using h hn, fun h hn => absurd h hn⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hfilt, Finset.union_sdiff_cancel_right hdisj]
          exact ⟨hU, Finset.subset_union_right⟩, by
          have hdisj : Disjoint U S := Finset.disjoint_left.mpr fun t htU htS =>
            (Finset.mem_compl.mp ((Finset.mem_powersetCard.mp hU).1 htU)) htS
          have hfilt : (Finset.univ.filter fun t => (if t ∈ U ∪ S then (1 : Fin 2) else 0) = 1) =
              U ∪ S := by ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ite_eq_left_iff]; exact ⟨fun h => Classical.byContradiction fun hn => by simpa using h hn, fun h hn => absurd h hn⟩
          rw [hfilt, Finset.union_sdiff_cancel_right hdisj]⟩)
        (fun _ _ => rfl)
    rw [hbij, Finset.sum_const, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
      nsmul_eq_mul]
    rfl
  · rw [if_neg hle]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hcard
    · have hlt : r < S.card := lt_of_not_ge hle
      have hnsub : ¬ S ⊆ (Finset.univ.filter fun t => j t = 1) := fun hs =>
        not_le_of_gt hlt (hcard ▸ Finset.card_le_card hs)
      rw [Finset.not_subset] at hnsub
      rcases hnsub with ⟨t, htS, htT⟩
      refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
      have hi1 : idx t = 1 := (Finset.mem_filter.mp htS).2
      have hj1 : j t ≠ 1 := fun h => htT (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)
      have hj0 : j t = 0 := by rcases fin2_cases (j t) with h | h <;> simp_all
      simp [hi1, hj0]
    · rfl

lemma tensAct_diag (m r : ℕ) (hr : r ≤ m) {ζ : ℂ} (hζ : ζ ≠ 0) :
    tensAct m !![ζ, 0; 0, ζ⁻¹] (basisQ m r) = (ζ ^ ((m : ℤ) - 2 * (r : ℤ))) • basisQ m r := by
  funext idx
  simp only [tensAct, LinearMap.coe_mk, AddHom.coe_mk, basisQ, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single idx]
  · split_ifs with hc
    · rw [mul_one, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin m => idx t = 1)]
      have hp1 : (∏ t ∈ Finset.univ.filter (fun t : Fin m => idx t = 1),
          !![ζ, 0; 0, ζ⁻¹] (idx t) (idx t)) = (ζ⁻¹) ^ r := by
        calc _ = ∏ _t ∈ Finset.univ.filter (fun t : Fin m => idx t = 1), ζ⁻¹ :=
              Finset.prod_congr rfl fun t ht => by simp [(Finset.mem_filter.mp ht).2]
          _ = (ζ⁻¹) ^ r := by rw [Finset.prod_const, ← hc]; rfl
      have hp0 : (∏ t ∈ Finset.univ.filter (fun t : Fin m => ¬ idx t = 1),
          !![ζ, 0; 0, ζ⁻¹] (idx t) (idx t)) = ζ ^ (m - r) := by
        have hcard0 : (Finset.univ.filter (fun t : Fin m => ¬ idx t = 1)).card = m - r := by
          have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
            (fun t : Fin m => idx t = 1)
          rw [Finset.card_univ, Fintype.card_fin] at this
          have h1 : (Finset.univ.filter (fun t : Fin m => idx t = 1)).card = r := hc
          omega
        calc _ = ∏ _t ∈ Finset.univ.filter (fun t : Fin m => ¬ idx t = 1), ζ :=
              Finset.prod_congr rfl fun t ht => by
                have hne := (Finset.mem_filter.mp ht).2
                have h0 : idx t = 0 := by rcases fin2_cases (idx t) with h | h <;> simp_all
                simp [h0]
          _ = ζ ^ (m - r) := by rw [Finset.prod_const, hcard0]
      rw [hp1, hp0, ← zpow_natCast ζ⁻¹, inv_zpow, ← zpow_neg, ← zpow_natCast ζ,
        ← zpow_add₀ hζ]
      rw [Int.ofNat_sub hr]; ring
    · simp
  · intro j _ hne
    rcases Function.ne_iff.mp hne.symm with ⟨t, ht⟩
    have hp : (∏ s : Fin m, !![ζ, 0; 0, ζ⁻¹] (idx s) (j s)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t) (by
        rcases fin2_cases (idx t) with h1 | h1 <;> rcases fin2_cases (j t) with h2 | h2 <;> simp_all)
    rw [hp, zero_mul]
  · intro h; exact absurd (Finset.mem_univ idx) h

lemma tensAct_weyl (m r : ℕ) (hr : r ≤ m) {c : ℂ} (hc : c ≠ 0) :
    tensAct m !![(0 : ℂ), -c; c⁻¹, 0] (basisQ m r) =
      ((-1 : ℂ) ^ r * c ^ (-((m : ℤ) - 2 * (r : ℤ)))) • basisQ m (m - r) := by
  funext idx
  simp only [tensAct, LinearMap.coe_mk, AddHom.coe_mk, basisQ, Pi.smul_apply, smul_eq_mul]
  let flipIdx : Fin m → Fin 2 := fun t => if idx t = 0 then 1 else 0
  rw [Finset.sum_eq_single flipIdx]
  · have hflip_card : onesCount flipIdx = m - onesCount idx := by
      have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun t : Fin m => idx t = 1)
      rw [Finset.card_univ, Fintype.card_fin] at htot
      have heq : (Finset.univ.filter fun t : Fin m => flipIdx t = 1) =
          Finset.univ.filter fun t : Fin m => ¬ idx t = 1 := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipIdx]
        rcases fin2_cases (idx t) with h | h <;> simp [h]
      change (Finset.univ.filter fun t : Fin m => flipIdx t = 1).card = _
      rw [heq]
      change _ = m - (Finset.univ.filter fun t : Fin m => idx t = 1).card
      omega
    have hle : onesCount idx ≤ m := by
      simpa [onesCount] using Finset.card_le_univ (Finset.univ.filter fun t : Fin m => idx t = 1)
    have hiff : onesCount flipIdx = r ↔ onesCount idx = m - r := by omega
    by_cases hmatch : onesCount idx = m - r
    · rw [if_pos (hiff.mpr hmatch), if_pos hmatch, mul_one, mul_one]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin m => idx t = 1)]
      have hp1 : (∏ t ∈ Finset.univ.filter (fun t : Fin m => idx t = 1),
          !![(0 : ℂ), -c; c⁻¹, 0] (idx t) (flipIdx t)) = (c⁻¹) ^ (m - r) := by
        calc _ = ∏ _t ∈ Finset.univ.filter (fun t : Fin m => idx t = 1), c⁻¹ :=
              Finset.prod_congr rfl fun t ht => by
                have h1 := (Finset.mem_filter.mp ht).2
                simp [flipIdx, h1]
          _ = (c⁻¹) ^ (m - r) := by rw [Finset.prod_const, ← hmatch]; rfl
      have hp0 : (∏ t ∈ Finset.univ.filter (fun t : Fin m => ¬ idx t = 1),
          !![(0 : ℂ), -c; c⁻¹, 0] (idx t) (flipIdx t)) = (-c) ^ r := by
        have hc0 : (Finset.univ.filter (fun t : Fin m => ¬ idx t = 1)).card = r := by
          have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
            (fun t : Fin m => idx t = 1)
          rw [Finset.card_univ, Fintype.card_fin] at htot
          have h1 : (Finset.univ.filter (fun t : Fin m => idx t = 1)).card = m - r := hmatch
          omega
        calc _ = ∏ _t ∈ Finset.univ.filter (fun t : Fin m => ¬ idx t = 1), (-c) :=
              Finset.prod_congr rfl fun t ht => by
                have hne := (Finset.mem_filter.mp ht).2
                have h0 : idx t = 0 := by rcases fin2_cases (idx t) with h | h <;> simp_all
                simp [flipIdx, h0]
          _ = (-c) ^ r := by rw [Finset.prod_const, hc0]
      have hsubz : ((m - r : ℕ) : ℤ) = (m : ℤ) - (r : ℤ) := Int.ofNat_sub hr
      have hpowc : (c⁻¹) ^ (m - r) * c ^ r = c ^ (-((m : ℤ) - 2 * (r : ℤ))) := by
        rw [← zpow_natCast c⁻¹, inv_zpow, ← zpow_neg, ← zpow_natCast c, ← zpow_add₀ hc]
        congr 1; omega
      rw [hp1, hp0, neg_eq_neg_one_mul c, mul_pow, ← mul_assoc, mul_comm ((c⁻¹) ^ _),
        mul_assoc, hpowc]
    · rw [if_neg (mt hiff.mp hmatch), if_neg hmatch, mul_zero, mul_zero]
  · intro j _ hne
    rcases Function.ne_iff.mp hne with ⟨t, ht⟩
    have hp : (∏ s : Fin m, !![(0 : ℂ), -c; c⁻¹, 0] (idx s) (j s)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t) (by
        simp only [flipIdx] at ht
        rcases fin2_cases (idx t) with h1 | h1 <;> rcases fin2_cases (j t) with h2 | h2 <;> simp_all)
    rw [hp, zero_mul]
  · intro h; exact absurd (Finset.mem_univ flipIdx) h

def canonIdx (m : ℕ) (r : Fin (m + 1)) : Fin m → Fin 2 :=
  fun t => if t.1 < r.1 then 1 else 0

lemma onesCount_canonIdx (m : ℕ) (r : Fin (m + 1)) : onesCount (canonIdx m r) = r.1 := by
  unfold onesCount canonIdx
  have hcard : (Finset.univ.filter fun t : Fin m => t.1 < r.1).card = r.1 := by
    have hb : (Finset.univ.filter fun t : Fin m => t.1 < r.1).card = (Finset.range r.1).card :=
      Finset.card_bij (fun (t : Fin m) _ => t.1)
        (fun t ht => Finset.mem_range.mpr (Finset.mem_filter.mp ht).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk =>
          let hkr : k < r.1 := Finset.mem_range.mp hk
          ⟨⟨k, lt_of_lt_of_le hkr (Nat.lt_succ_iff.mp r.2)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkr⟩, rfl⟩)
    exact hb.trans (Finset.card_range r.1)
  convert hcard using 2
  ext t
  simp

lemma basisQ_canonIdx (m : ℕ) (r s : Fin (m + 1)) :
    basisQ m r.1 (canonIdx m s) = if s = r then 1 else 0 := by
  simp [basisQ, onesCount_canonIdx, Fin.ext_iff]

lemma tensAct_sym (m : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) (r : ℕ) :
    tensAct m g (basisQ m r) =
      ∑ s : Fin (m + 1), (tensAct m g (basisQ m r) (canonIdx m s)) • basisQ m s.1 := by
  have hperm : ∀ (σ : Equiv.Perm (Fin m)) (idx : Fin m → Fin 2),
      tensAct m g (basisQ m r) (idx ∘ σ) = tensAct m g (basisQ m r) idx := by
    intro σ idx
    simp only [tensAct, LinearMap.coe_mk, AddHom.coe_mk, basisQ]
    let e : (Fin m → Fin 2) ≃ (Fin m → Fin 2) :=
      { toFun := fun j => j ∘ σ
        invFun := fun j => j ∘ σ.symm
        left_inv := fun j => funext fun t => by simp
        right_inv := fun j => funext fun t => by simp }
    refine (Equiv.sum_comp e
      (fun j => (∏ t : Fin m, g (idx (σ t)) (j t)) * if onesCount j = r then 1 else 0)).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    · exact Equiv.prod_comp σ (fun t => g (idx t) (j t))
    · have hc : onesCount (j ∘ σ) = onesCount j :=
        Finset.card_bij (fun t _ => σ t)
          (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)
          (fun _ _ _ _ h => σ.injective h)
          (fun t ht => ⟨σ.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using (Finset.mem_filter.mp ht).2⟩, σ.apply_symm_apply t⟩)
      exact congr_arg (fun c => if c = r then (1 : ℂ) else 0) hc
  funext idx
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisQ, mul_ite, mul_one, mul_zero]
  have hle : onesCount idx ≤ m := by
    simpa [onesCount] using Finset.card_le_univ (Finset.univ.filter fun t : Fin m => idx t = 1)
  let s₀ : Fin (m + 1) := ⟨onesCount idx, Nat.lt_succ_of_le hle⟩
  rw [Finset.sum_eq_single s₀ (fun s _ hne => if_neg fun h => hne (Fin.ext h.symm))
    (fun h => absurd (Finset.mem_univ s₀) h), if_pos rfl]
  -- Build a permutation sending `{t | idx t = 1}` to `{t | canonIdx m s₀ t = 1}`
  set A : Finset (Fin m) := Finset.univ.filter fun t => idx t = 1
  set B : Finset (Fin m) := Finset.univ.filter fun t => canonIdx m s₀ t = 1
  have hcardAB : A.card = B.card := (onesCount_canonIdx m s₀).symm
  have hcardAc : (Aᶜ : Finset (Fin m)).card = (Bᶜ : Finset (Fin m)).card := by
    rw [Finset.card_compl, Finset.card_compl, hcardAB]
  let e1 : A ≃ B := Fintype.equivOfCardEq (by simpa using hcardAB)
  let e2 : (Aᶜ : Finset (Fin m)) ≃ (Bᶜ : Finset (Fin m)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcardAc])
  let σ : Equiv.Perm (Fin m) :=
    { toFun := fun t => if h : t ∈ A then (e1 ⟨t, h⟩).1 else (e2 ⟨t, Finset.mem_compl.mpr h⟩).1
      invFun := fun t =>
        if h : t ∈ B then (e1.symm ⟨t, h⟩).1 else (e2.symm ⟨t, Finset.mem_compl.mpr h⟩).1
      left_inv := fun t => by
        by_cases h : t ∈ A
        · simp [h, (e1 ⟨t, h⟩).2]
        · have hnb : (e2 ⟨t, Finset.mem_compl.mpr h⟩).1 ∉ B :=
            Finset.mem_compl.mp (e2 ⟨t, Finset.mem_compl.mpr h⟩).2
          simp [h, hnb]
      right_inv := fun t => by
        by_cases h : t ∈ B
        · simp [h, (e1.symm ⟨t, h⟩).2]
        · have hna : (e2.symm ⟨t, Finset.mem_compl.mpr h⟩).1 ∉ A :=
            Finset.mem_compl.mp (e2.symm ⟨t, Finset.mem_compl.mpr h⟩).2
          simp [h, hna] }
  have hcomp : canonIdx m s₀ ∘ σ = idx := by
    funext t
    simp only [Function.comp_apply, σ, Equiv.coe_fn_mk]
    by_cases h : t ∈ A
    · have hb : (e1 ⟨t, h⟩).1 ∈ B := (e1 ⟨t, h⟩).2
      rw [dif_pos h, (Finset.mem_filter.mp hb).2, (Finset.mem_filter.mp h).2]
    · have hnb : (e2 ⟨t, Finset.mem_compl.mpr h⟩).1 ∉ B :=
        Finset.mem_compl.mp (e2 ⟨t, Finset.mem_compl.mpr h⟩).2
      rw [dif_neg h]
      have h1 : canonIdx m s₀ (e2 ⟨t, Finset.mem_compl.mpr h⟩).1 ≠ 1 := fun hc =>
        hnb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      have h2 : idx t ≠ 1 := fun hc => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      rcases fin2_cases (canonIdx m s₀ (e2 ⟨t, Finset.mem_compl.mpr h⟩).1) with p1 | p1 <;>
        rcases fin2_cases (idx t) with p2 | p2 <;> simp_all
  rw [← hcomp, hperm]

end SymTens

/-! ### Inverse continuity for finite-dimensional linear operator families -/

section LinearFamilyInv

lemma tendsto_linear_inv_at_zero {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace E] [IsModuleTopology ℂ E]
    {L : ℝ → Module.End ℂ E} {u : ℝ → E} {v : ℝ → E}
    (hL0 : Function.Bijective (L 0))
    (hL_cont : ∀ (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) (p q : Fin (Module.finrank ℂ E)),
      Filter.Tendsto (fun a => LinearMap.toMatrix b b (L a) p q) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (LinearMap.toMatrix b b (L 0) p q)))
    (hv : Filter.Tendsto v (nhdsWithin 0 (Set.Ioi 0)) (nhds (v 0)))
    (heq : ∀ᶠ a in nhdsWithin 0 (Set.Ioi 0), L a (u a) = v a)
    (heq0 : L 0 (u 0) = v 0) :
    Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhds (u 0)) := by
  let n := Module.finrank ℂ E
  let b : Module.Basis (Fin n) ℂ E := Module.finBasis ℂ E
  let M : ℝ → Matrix (Fin n) (Fin n) ℂ := fun a => LinearMap.toMatrix b b (L a)
  have hM : ∀ p q, Filter.Tendsto (fun a => M a p q) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (M 0 p q)) := hL_cont b
  have hdet_of : ∀ N : ℝ → Matrix (Fin n) (Fin n) ℂ,
      (∀ p q, Filter.Tendsto (fun a => N a p q) (nhdsWithin 0 (Set.Ioi 0)) (nhds (N 0 p q))) →
      Filter.Tendsto (fun a => (N a).det) (nhdsWithin 0 (Set.Ioi 0)) (nhds (N 0).det) := by
    intro N hN
    simp only [Matrix.det_apply']
    refine tendsto_finsetSum _ fun σ _ => ?_
    have hp : Filter.Tendsto (fun a => ∏ p : Fin n, N a (σ p) p)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∏ p : Fin n, N 0 (σ p) p)) :=
      tendsto_finsetProd _ fun p _ => hN (σ p) p
    exact hp.const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hdet_tend : Filter.Tendsto (fun a => (M a).det) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (M 0).det) := hdet_of M hM
  have hdet0 : (M 0).det ≠ 0 := by
    let e := LinearEquiv.ofBijective (L 0) hL0
    have hmul : M 0 * LinearMap.toMatrix b b e.symm.toLinearMap = 1 := by
      rw [← LinearMap.toMatrix_mul]
      have : L 0 * e.symm.toLinearMap = 1 :=
        LinearMap.ext fun x => e.apply_symm_apply x
      rw [this, LinearMap.toMatrix_one]
    have hd := congr_arg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact left_ne_zero_of_mul_eq_one hd
  have hdet_ev : ∀ᶠ a in nhdsWithin 0 (Set.Ioi 0), (M a).det ≠ 0 :=
    hdet_tend.eventually_ne hdet0
  have hadj_tend : ∀ p q, Filter.Tendsto (fun a => (M a).adjugate p q)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((M 0).adjugate p q)) := by
    intro p q
    simp only [Matrix.adjugate_apply]
    refine hdet_of (fun a => (M a).updateRow q (Pi.single p 1)) fun r s => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact tendsto_const_nhds
    · exact hM r s
  have hinv_formula : ∀ {a : ℝ}, (M a).det ≠ 0 → L a (u a) = v a →
      u a = ∑ p : Fin n,
        (((M a).det)⁻¹ * ∑ q : Fin n, (M a).adjugate p q * b.repr (v a) q) • b p := by
    intro a hda hla
    have hmul : (M a).mulVec (b.repr (u a)) = b.repr (v a) := by
      have h := LinearMap.toMatrix_mulVec_repr b b (L a) (u a)
      rw [hla] at h; exact h
    have hsol : (b.repr (u a) : Fin n → ℂ) =
        ((M a).det)⁻¹ • (M a).adjugate.mulVec (b.repr (v a)) := by
      rw [← hmul, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hda, one_smul]
    conv_lhs => rw [← b.sum_repr (u a)]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp := congr_fun hsol p
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hp
    rw [hp]
  have hv_coord : ∀ q : Fin n, Filter.Tendsto (fun a => b.repr (v a) q)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (b.repr (v 0) q)) := fun q => by
    let φ : E →ₗ[ℂ] ℂ := (Finsupp.lapply q).comp b.repr.toLinearMap
    exact (IsModuleTopology.continuous_of_linearMap φ).continuousAt.tendsto.comp hv
  let rhs : ℝ → E := fun a =>
    ∑ p : Fin n, (((M a).det)⁻¹ * ∑ q : Fin n, (M a).adjugate p q * b.repr (v a) q) • b p
  let _ : ContinuousAdd E := IsModuleTopology.toContinuousAdd ℂ E
  let _ : ContinuousSMul ℂ E := IsModuleTopology.toContinuousSMul ℂ E
  have hrhs_tend : Filter.Tendsto rhs (nhdsWithin 0 (Set.Ioi 0)) (nhds (rhs 0)) := by
    refine tendsto_finsetSum _ fun p _ => ?_
    refine Filter.Tendsto.smul_const ?_ (b p)
    refine Filter.Tendsto.mul (hdet_tend.inv₀ hdet0) ?_
    exact tendsto_finsetSum _ fun q _ => (hadj_tend p q).mul (hv_coord q)
  rw [hinv_formula hdet0 heq0]
  refine hrhs_tend.congr' ?_
  filter_upwards [hdet_ev, heq] with a hda hla
  exact (hinv_formula hda hla).symm

end LinearFamilyInv

/-! ### Real multivariate polynomials and linear-hyperplane pole cancellation -/

section MvPolyCancel

lemma list_prod_ne_zero {R : Type*} [CommRing R] [NoZeroDivisors R] [Nontrivial R]
    {l : List R} (hl : ∀ x ∈ l, x ≠ 0) : l.prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    exact mul_ne_zero (hl a List.mem_cons_self) (ih fun x hx => hl x (List.mem_cons_of_mem a hx))

lemma ne_zero_of_list_prod_ne_zero {R : Type*} [CommRing R]
    {l : List R} (hl : l.prod ≠ 0) {x : R} (hx : x ∈ l) : x ≠ 0 := by
  induction l with
  | nil => cases hx
  | cons a tl ih =>
    rw [List.prod_cons] at hl
    rcases List.mem_cons.mp hx with rfl | hm
    · exact left_ne_zero_of_mul hl
    · exact ih (right_ne_zero_of_mul hl) hm

variable {ι : Type*} [Fintype ι]

noncomputable def linPoly (c : ι → ℝ) : MvPolynomial ι ℝ :=
  ∑ j : ι, MvPolynomial.C (c j) * MvPolynomial.X j

lemma eval_linPoly (c x : ι → ℝ) :
    MvPolynomial.eval x (linPoly c) = ∑ j : ι, c j * x j := by
  simp [linPoly, map_sum]

/-- A real multivariate polynomial vanishing on all of `ι → ℝ` is zero. -/
lemma mvPoly_eq_zero_of_eval_zero :
    ∀ {κ : Type*} [Fintype κ] (P : MvPolynomial κ ℝ),
      (∀ x : κ → ℝ, MvPolynomial.eval x P = 0) → P = 0 := fun {κ} hfin => by
  classical
  refine @Fintype.induction_empty_option
    (fun α _ => ∀ P : MvPolynomial α ℝ, (∀ x : α → ℝ, MvPolynomial.eval x P = 0) → P = 0)
    ?_ ?_ ?_ κ hfin
  · intro α β _ e ih P hP
    have h0 : MvPolynomial.rename e.symm P = 0 := ih _ fun y => by
      rw [MvPolynomial.eval_rename]; exact hP (y ∘ e.symm)
    exact MvPolynomial.rename_injective e.symm e.symm.injective (by simpa using h0)
  · intro P hP
    have hC : ∀ Q : MvPolynomial PEmpty ℝ, Q = MvPolynomial.C (MvPolynomial.eval PEmpty.elim Q) := by
      intro Q; induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]
      | mul_X _ j _ => exact j.elim
    replace hC := hC P
    rw [hC, hP PEmpty.elim, map_zero]
  · intro α _ ih P hP
    let e := MvPolynomial.optionEquivLeft ℝ α
    suffices e P = 0 from e.injective (by simpa using this)
    have heval : ∀ (y : α → ℝ) (r : ℝ) (Q : MvPolynomial (Option α) ℝ),
        Polynomial.eval r (Polynomial.map (MvPolynomial.eval y) (e Q)) =
          MvPolynomial.eval (fun o => Option.casesOn o r y) Q := fun y r Q => by
      induction Q using MvPolynomial.induction_on with
      | C a => simp [e]
      | add p q hp hq => simp [map_add, Polynomial.map_add, hp, hq]
      | mul_X p o hp => cases o <;> simp [e, map_mul, Polynomial.map_mul, hp]
    have hcoeff : ∀ y : α → ℝ, Polynomial.map (MvPolynomial.eval y) (e P) = 0 := fun y =>
      Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_univ.mono fun r _ => by
        change Polynomial.eval r (Polynomial.map (MvPolynomial.eval y) (e P)) = 0
        rw [heval]; exact hP _)
    refine Polynomial.ext fun d => ?_
    rw [Polynomial.coeff_zero]
    exact ih _ fun y => by
      have := congr_arg (fun q : Polynomial ℝ => q.coeff d) (hcoeff y)
      simpa [Polynomial.coeff_map] using this

lemma mvPoly_exists_eval_ne_zero {P : MvPolynomial ι ℝ} (hP : P ≠ 0) :
    ∃ x : ι → ℝ, MvPolynomial.eval x P ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hP (mvPoly_eq_zero_of_eval_zero P hall)

variable [DecidableEq ι]

/-- Eliminating a coordinate `k₀` with `c k₀ ≠ 0` along the hyperplane `∑ c_j x_j = 0`. -/
noncomputable def elimAlgHom (c : ι → ℝ) (k₀ : ι) :
    MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial ι ℝ :=
  MvPolynomial.aeval fun j : ι =>
    if j = k₀ then
      -(∑ r ∈ Finset.univ.erase k₀, MvPolynomial.C (c r / c k₀) * MvPolynomial.X r)
    else MvPolynomial.X j

noncomputable def elimPt (c : ι → ℝ) (k₀ : ι) (y : ι → ℝ) : ι → ℝ :=
  fun j => if j = k₀ then -(∑ r ∈ Finset.univ.erase k₀, (c r / c k₀) * y r) else y j

lemma eval_elimAlgHom (c : ι → ℝ) (k₀ : ι) (y : ι → ℝ) (P : MvPolynomial ι ℝ) :
    MvPolynomial.eval y (elimAlgHom c k₀ P) = MvPolynomial.eval (elimPt c k₀ y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [elimAlgHom]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, elimAlgHom, MvPolynomial.aeval_X]
    congr 1
    by_cases h : j = k₀
    · subst h; simp [elimPt, map_sum]
    · simp [elimPt, h]

lemma sum_elimPt_eq_zero {c : ι → ℝ} {k₀ : ι} (hk : c k₀ ≠ 0) (y : ι → ℝ) :
    ∑ j : ι, c j * elimPt c k₀ y j = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
  simp only [elimPt, ↓reduceIte, mul_neg, Finset.mul_sum]
  have h1 : (∑ r ∈ Finset.univ.erase k₀, c k₀ * (c r / c k₀ * y r)) =
      ∑ r ∈ Finset.univ.erase k₀, c r * y r :=
    Finset.sum_congr rfl fun r _ => by field_simp
  have h2 : (∑ r ∈ Finset.univ.erase k₀, c r * (if r = k₀ then
      -(∑ s ∈ Finset.univ.erase k₀, c s / c k₀ * y s) else y r)) =
      ∑ r ∈ Finset.univ.erase k₀, c r * y r :=
    Finset.sum_congr rfl fun r hr => by rw [if_neg (Finset.ne_of_mem_erase hr)]
  rw [h1, h2, neg_add_cancel]

lemma linPoly_dvd_sub_elim {c : ι → ℝ} {k₀ : ι} (hk : c k₀ ≠ 0) (P : MvPolynomial ι ℝ) :
    linPoly c ∣ (P - elimAlgHom c k₀ P) := by
  have hX : ∀ j : ι, linPoly c ∣ (MvPolynomial.X j - elimAlgHom c k₀ (MvPolynomial.X j)) := by
    intro j
    simp only [elimAlgHom, MvPolynomial.aeval_X]
    by_cases hj : j = k₀
    · subst hj
      rw [if_pos rfl, sub_neg_eq_add]
      refine ⟨MvPolynomial.C (c j)⁻¹, ?_⟩
      rw [linPoly, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), mul_comm,
        mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hk, map_one, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_assoc, ← map_mul, div_eq_mul_inv, mul_comm (c j)⁻¹]
    · rw [if_neg hj, sub_self]
      exact dvd_zero _
  induction P using MvPolynomial.induction_on with
  | C a => simp [elimAlgHom]
  | add p q hp hq =>
    have heq : p + q - elimAlgHom c k₀ (p + q) =
        (p - elimAlgHom c k₀ p) + (q - elimAlgHom c k₀ q) := by rw [map_add]; ring
    rw [heq]
    exact dvd_add hp hq
  | mul_X p j hp =>
    have heq : p * MvPolynomial.X j - elimAlgHom c k₀ (p * MvPolynomial.X j) =
        (p - elimAlgHom c k₀ p) * MvPolynomial.X j +
          elimAlgHom c k₀ p * (MvPolynomial.X j - elimAlgHom c k₀ (MvPolynomial.X j)) := by
      rw [map_mul]; ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (hX j) _)

/-- If `¬ (linPoly c ∣ P)` and `rs` is a finite list of linear forms none of which is a scalar
multiple of `c`, there is `x₀` on `{∑ c_j x_j = 0}` where `P` and every `r ∈ rs` are nonzero. -/
lemma exists_hyperplane_generic_pt {c : ι → ℝ} (hc : ∃ k, c k ≠ 0)
    {P : MvPolynomial ι ℝ} (hndvd : ¬ linPoly c ∣ P)
    (rs : List (ι → ℝ)) (hrs : ∀ r ∈ rs, ∀ t : ℝ, r ≠ t • c) :
    ∃ x₀ : ι → ℝ, (∑ j, c j * x₀ j = 0) ∧ MvPolynomial.eval x₀ P ≠ 0 ∧
      ∀ r ∈ rs, ∑ j, r j * x₀ j ≠ 0 := by
  rcases hc with ⟨k₀, hk₀⟩
  have hP0 : elimAlgHom c k₀ P ≠ 0 := fun h0 =>
    hndvd (by simpa [h0] using linPoly_dvd_sub_elim hk₀ P)
  have hr0 : ∀ r ∈ rs, elimAlgHom c k₀ (linPoly r) ≠ 0 := by
    intro r hr h0
    refine hrs r hr (r k₀ / c k₀) (funext fun j => ?_)
    by_cases hj : j = k₀
    · subst hj; simp [Pi.smul_apply, div_mul_cancel₀ _ hk₀]
    · have hcoeff : MvPolynomial.coeff (Finsupp.single j 1) (elimAlgHom c k₀ (linPoly r)) =
          r j - (r k₀ / c k₀) * c j := by
        have hsplit : elimAlgHom c k₀ (linPoly r) =
            ∑ s ∈ Finset.univ.erase k₀,
              MvPolynomial.C (r s - (r k₀ / c k₀) * c s) * MvPolynomial.X s :=
          sub_eq_zero.mp (mvPoly_eq_zero_of_eval_zero _ fun y => by
            rw [map_sub, eval_elimAlgHom, eval_linPoly, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
            simp only [elimPt, ↓reduceIte, map_sum, map_mul, MvPolynomial.eval_C,
              MvPolynomial.eval_X, mul_neg, Finset.mul_sum]
            have h2 : (∑ s ∈ Finset.univ.erase k₀,
                r s * (if s = k₀ then -(∑ t ∈ Finset.univ.erase k₀, c t / c k₀ * y t) else y s)) =
                ∑ s ∈ Finset.univ.erase k₀, r s * y s :=
              Finset.sum_congr rfl fun s hs => by rw [if_neg (Finset.ne_of_mem_erase hs)]
            rw [h2, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_eq_zero fun s _ => by ring)
        rw [hsplit, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single j]
        · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, if_pos rfl, mul_one]
        · intro s _ hsj
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
            if_neg (fun h => hsj (by
              have := Finsupp.ext_iff.mp h s
              simp [hsj.symm] at this)), mul_zero]
        · intro hmj
          exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) hmj
      rw [h0, MvPolynomial.coeff_zero] at hcoeff
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith
  let big : MvPolynomial ι ℝ :=
    elimAlgHom c k₀ P * (rs.map fun r => elimAlgHom c k₀ (linPoly r)).prod
  have hbig : big ≠ 0 := by
    refine mul_ne_zero hP0 (list_prod_ne_zero fun q hq => ?_)
    rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩
    exact hr0 r hr
  rcases mvPoly_exists_eval_ne_zero hbig with ⟨y, hy⟩
  refine ⟨elimPt c k₀ y, sum_elimPt_eq_zero hk₀ y, ?_, ?_⟩
  · rw [← eval_elimAlgHom]
    exact left_ne_zero_of_mul (by simpa [big] using hy)
  · intro r hr
    rw [← eval_linPoly, ← eval_elimAlgHom]
    have hprod : MvPolynomial.eval y (rs.map fun s => elimAlgHom c k₀ (linPoly s)).prod ≠ 0 :=
      right_ne_zero_of_mul (by simpa [big] using hy)
    rw [map_list_prod, List.map_map] at hprod
    exact ne_zero_of_list_prod_ne_zero hprod (List.mem_map.mpr ⟨r, hr, rfl⟩)

end MvPolyCancel

/-! ### Section 2: Structure of `L`, `V`, weight decomposition, and root/coroot integrality -/

section RepSetup
open Classical

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsSimple ℂ L]
variable (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
variable (b : (rootSystem H).Base)
variable {B : Module.Dual ℂ H →ₗ[ℂ] Module.Dual ℂ H →ₗ[ℂ] ℂ}
variable {Eplus Eminus : b.support → L}
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable [LieRingModule L V] [LieModule ℂ L V] [LieModule.IsIrreducible ℂ L V]
variable {i₀ : b.support} {Λ ω₀ : Module.Dual ℂ H} {v₀ : V}

omit [FiniteDimensional ℂ L] [IsSimple ℂ L] in
lemma bracket_mem_rootSpace {α β : H → ℂ} {x y : L}
    (hx : x ∈ rootSpace H α) (hy : y ∈ rootSpace H β) :
    ⁅x, y⁆ ∈ rootSpace H (α + β) := by
  have h := mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace ℂ L H L α β hx hy
  simpa using h

lemma lie_eq_of_mem_rootSpace_add {α : H → ℂ} {x : L} (hx : x ∈ rootSpace H α) (h : H) :
    ⁅(h : L), x⁆ = α h • x :=
  lie_eq_smul_of_mem_rootSpace hx h

omit [FiniteDimensional ℂ L] [IsSimple ℂ L] in
/-- Elementary `𝔰𝔩₂` relation `[e, (ad f)^{s+1} u] = (s+1)(μ - s) (ad f)^s u` for `[e, u] = 0`. -/
lemma sl2_ad_lowering {e f h : L} (hef : ⁅e, f⁆ = h) (hhf : ⁅h, f⁆ = (-2 : ℂ) • f)
    {u : L} {μ : ℂ} (heu : ⁅e, u⁆ = 0) (hhu : ⁅h, u⁆ = μ • u) :
    ∀ s : ℕ,
      ⁅h, ((LieAlgebra.ad ℂ L f) ^ s) u⁆ = (μ - 2 * (s : ℂ)) • ((LieAlgebra.ad ℂ L f) ^ s) u ∧
      ⁅e, ((LieAlgebra.ad ℂ L f) ^ (s + 1)) u⁆ =
        (((s : ℂ) + 1) * (μ - (s : ℂ))) • ((LieAlgebra.ad ℂ L f) ^ s) u
  | 0 => by
    refine ⟨by simpa using hhu, ?_⟩
    simp only [zero_add, pow_one, pow_zero, Module.End.one_apply, LieAlgebra.ad_apply,
      Nat.cast_zero, sub_zero, one_mul]
    rw [leibniz_lie, hef, hhu, heu, lie_zero, add_zero]
  | s + 1 => by
    obtain ⟨hh_s, he_s⟩ := sl2_ad_lowering hef hhf heu hhu s
    have hh_succ :
        ⁅h, ((LieAlgebra.ad ℂ L f) ^ (s + 1)) u⁆ =
          (μ - 2 * ((s + 1 : ℕ) : ℂ)) • ((LieAlgebra.ad ℂ L f) ^ (s + 1)) u := by
      rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply, leibniz_lie, hhf, hh_s,
        smul_lie, lie_smul, ← add_smul]
      congr 1; push_cast; ring
    refine ⟨hh_succ, ?_⟩
    conv_lhs => rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply]
    rw [leibniz_lie, hef, hh_succ, he_s, lie_smul]
    have hstep : ⁅f, ((LieAlgebra.ad ℂ L f) ^ s) u⁆ = ((LieAlgebra.ad ℂ L f) ^ (s + 1)) u := by
      rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply]
    rw [hstep]
    rw [← add_smul]
    congr 1; push_cast; ring

/-- If `γ, δ` are roots with `δ = γ + α_i` (`i ∈ b.support`) and `0 ≠ x ∈ L_γ`, then
`[E_i⁺, x] ≠ 0` (and symmetrically `[E_i⁻, y] ≠ 0` for `0 ≠ y ∈ L_{-γ}`). -/
lemma sl2_root_step_ne_zero {e f h : L} {h_el : H} {α : Module.Dual ℂ H}
    (hα0 : α ≠ 0) (hef : ⁅e, f⁆ = h) (hαh : α h_el = 2)
    (he : ∀ t : H, ⁅(t : L), e⁆ = α t • e)
    (hf : ∀ t : H, ⁅(t : L), f⁆ = (-α t) • f)
    (hh_eq : h = (h_el : L))
    {γ δ : H.root} (hδ : (rootSystem H).root δ = (rootSystem H).root γ + α)
    {x : L} (hx : x ∈ rootSpace H γ.1) (hx0 : x ≠ 0) :
    ⁅e, x⁆ ≠ 0 := by
  classical
  intro hex
  have hhe : ⁅h, e⁆ = (2 : ℂ) • e := by rw [hh_eq, he h_el, hαh]
  have hhf : ⁅h, f⁆ = (-2 : ℂ) • f := by rw [hh_eq, hf h_el, hαh, neg_smul]
  have ad_wt : ∀ (g : L) (φ ψ : Module.Dual ℂ H),
      (∀ t : H, ⁅(t : L), g⁆ = φ t • g) →
      ∀ (k : ℕ) {w : L}, (∀ t : H, ⁅(t : L), w⁆ = ψ t • w) →
        ∀ t : H, ⁅(t : L), ((LieAlgebra.ad ℂ L g) ^ k) w⁆ =
          (ψ t + (k : ℂ) * φ t) • ((LieAlgebra.ad ℂ L g) ^ k) w := by
    intro g φ ψ hg k
    induction k with
    | zero => intro w hw t; simpa using hw t
    | succ k ih =>
      intro w hw t
      rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply, leibniz_lie, hg t, ih hw t,
        smul_lie, lie_smul, ← add_smul]
      congr 1; push_cast; ring
  have exists_vanish : ∀ (g : L) (φ ψ : Module.Dual ℂ H), φ ≠ 0 →
      (∀ t : H, ⁅(t : L), g⁆ = φ t • g) →
      ∀ {w : L}, (∀ t : H, ⁅(t : L), w⁆ = ψ t • w) →
        ∃ k : ℕ, ((LieAlgebra.ad ℂ L g) ^ k) w = 0 := by
    intro g φ ψ hφ hg w hw
    by_contra hall
    push Not at hall
    rcases DFunLike.ne_iff.mp hφ with ⟨t₀, ht₀⟩
    let T : Module.End ℂ L := LieAlgebra.ad ℂ L (t₀ : L)
    let m := Module.finrank ℂ L + 1
    have heig : ∀ k : Fin m,
        Module.End.HasEigenvector T (ψ t₀ + (k.1 : ℂ) * φ t₀)
          (((LieAlgebra.ad ℂ L g) ^ k.1) w) := fun k =>
      ⟨Module.End.mem_eigenspace_iff.mpr (ad_wt g φ ψ hg k.1 hw t₀), hall k.1⟩
    have hinj : Function.Injective (fun k : Fin m => ψ t₀ + (k.1 : ℂ) * φ t₀) := by
      intro k₁ k₂ heq
      have : (k₁.1 : ℂ) = (k₂.1 : ℂ) := mul_right_cancel₀ (by exact ht₀) (add_left_cancel heq)
      exact Fin.ext (Nat.cast_injective this)
    have hli : LinearIndependent ℂ (fun k : Fin m => ((LieAlgebra.ad ℂ L g) ^ k.1) w) :=
      T.eigenvectors_linearIndependent' (fun k : Fin m => ψ t₀ + (k.1 : ℂ) * φ t₀) hinj
        (v := fun k : Fin m => ((LieAlgebra.ad ℂ L g) ^ k.1) w) heig
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    omega
  -- Step 1: `[e, x] = 0` forces `γ(h_el) = s₀` for some `s₀ : ℕ`.
  have hx_wt : ∀ t : H, ⁅(t : L), x⁆ = ((rootSystem H).root γ) t • x :=
    fun t => lie_eq_smul_of_mem_rootSpace hx t
  obtain ⟨kf, hkf⟩ := exists_vanish f (-α) ((rootSystem H).root γ) (neg_ne_zero.mpr hα0)
    (fun t => by simpa using hf t) hx_wt
  let ex_f : ∃ k, ((LieAlgebra.ad ℂ L f) ^ k) x = 0 := ⟨kf, hkf⟩
  set sf := Nat.find ex_f with hsf_def
  have hmin_f : ((LieAlgebra.ad ℂ L f) ^ sf) x = 0 := Nat.find_spec ex_f
  have hsf_pos : 0 < sf := Nat.pos_of_ne_zero fun h0 => hx0 (by simpa [h0] using hmin_f)
  obtain ⟨s₀, hs₀⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hsf_pos)
  have hus₀_ne : ((LieAlgebra.ad ℂ L f) ^ s₀) x ≠ 0 := Nat.find_min ex_f (by omega)
  have hrel_x := (sl2_ad_lowering hef hhf hex (by rw [hh_eq]; exact hx_wt h_el) s₀).2
  rw [show s₀ + 1 = sf from hs₀.symm, hmin_f, lie_zero] at hrel_x
  have hcoef0 : ((s₀ : ℂ) + 1) * (((rootSystem H).root γ) h_el - (s₀ : ℂ)) = 0 :=
    (smul_eq_zero.mp hrel_x.symm).resolve_right hus₀_ne
  have hs01 : ((s₀ : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s₀
  have hγh : ((rootSystem H).root γ) h_el = (s₀ : ℂ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hcoef0).resolve_left hs01)
  -- Step 2: Take `0 ≠ z ∈ L_δ`, raise maximally to `u = (ad e)^r z`, then lower `r + 1` steps into
  -- the 1-dimensional root space `L_γ`.
  have hδ_ne : rootSpace H δ.1 ≠ ⊥ := δ.1.genWeightSpace_ne_bot
  rcases (Submodule.ne_bot_iff _).mp (show (rootSpace H δ.1 : Submodule ℂ L) ≠ ⊥ by simpa using hδ_ne) with ⟨z, hz, hz0⟩
  have hz_wt : ∀ t : H, ⁅(t : L), z⁆ = ((rootSystem H).root δ) t • z :=
    fun t => lie_eq_smul_of_mem_rootSpace hz t
  obtain ⟨ke, hke⟩ := exists_vanish e α ((rootSystem H).root δ) hα0 he hz_wt
  let ex_e : ∃ k, ((LieAlgebra.ad ℂ L e) ^ k) z = 0 := ⟨ke, hke⟩
  set se := Nat.find ex_e with hse_def
  have hmin_e : ((LieAlgebra.ad ℂ L e) ^ se) z = 0 := Nat.find_spec ex_e
  have hse_pos : 0 < se := Nat.pos_of_ne_zero fun h0 => hz0 (by simpa [h0] using hmin_e)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hse_pos)
  set u := ((LieAlgebra.ad ℂ L e) ^ r) z
  have hu_ne : u ≠ 0 := Nat.find_min ex_e (by omega)
  have heu : ⁅e, u⁆ = 0 := by
    have : ((LieAlgebra.ad ℂ L e) ^ (r + 1)) z = 0 := by simpa [hr] using hmin_e
    simpa [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply, u] using this
  let m : ℕ := s₀ + 2 + 2 * r
  have hhu : ⁅h, u⁆ = (m : ℂ) • u := by
    rw [hh_eq, ad_wt e α ((rootSystem H).root δ) he r hz_wt h_el, hδ, LinearMap.add_apply,
      hγh, hαh]
    congr 1; simp [m]; ring
  have hlow_ne : ∀ s : ℕ, s ≤ r + 1 → ((LieAlgebra.ad ℂ L f) ^ s) u ≠ 0 := by
    intro s
    induction s with
    | zero => intro _; simpa using hu_ne
    | succ s ih =>
      intro hs hzero
      have hrel := (sl2_ad_lowering hef hhf heu hhu s).2
      rw [hzero, lie_zero] at hrel
      have hc : ((s : ℂ) + 1) * ((m : ℂ) - (s : ℂ)) ≠ 0 := by
        refine mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero s) ?_
        have hlt : s < m := by omega
        exact sub_ne_zero.mpr (by exact_mod_cast (ne_of_lt hlt).symm)
      exact ih (by omega) ((smul_eq_zero.mp hrel.symm).resolve_left hc)
  set w := ((LieAlgebra.ad ℂ L f) ^ (r + 1)) u
  have hew_ne : ⁅e, w⁆ ≠ 0 := by
    rw [(sl2_ad_lowering hef hhf heu hhu r).2]
    refine smul_ne_zero ?_ (hlow_ne r (Nat.le_succ r))
    refine mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero r) ?_
    have hlt : r < m := by omega
    exact sub_ne_zero.mpr (by exact_mod_cast (ne_of_lt hlt).symm)
  have hw_mem : w ∈ rootSpace H γ.1 := by
    rw [LieModule.mem_genWeightSpace]
    intro t
    refine ⟨1, ?_⟩
    have hwt := ad_wt f (-α) ((rootSystem H).root δ + (r : ℂ) • α)
      (fun q => by simpa using hf q) (r + 1)
      (fun q => by simpa [LinearMap.add_apply] using ad_wt e α ((rootSystem H).root δ) he r hz_wt q) t
    change ⁅(t : L), w⁆ - (γ.1 t) • w = 0
    rw [hwt]
    have hval : ((rootSystem H).root δ + (r : ℂ) • α) t + ((r + 1 : ℕ) : ℂ) * (-α t) = γ.1 t := by
      have hd : ((rootSystem H).root δ) t = γ.1 t + α t := by
        simpa [LinearMap.add_apply] using congr_arg (fun φ : Module.Dual ℂ H => φ t) hδ
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hd]
      push_cast; ring
    simp only [LinearMap.neg_apply]
    rw [hval, sub_self]
  have hfin1 : Module.finrank ℂ (rootSpace H γ.1) = 1 :=
    finrank_rootSpace_eq_one _ (H.isNonZero_coe_root γ)
  have hmem_span : (⟨w, hw_mem⟩ : rootSpace H γ.1) ∈
      Submodule.span ℂ ({(⟨x, hx⟩ : rootSpace H γ.1)} : Set (rootSpace H γ.1)) := by
    have ht : Submodule.span ℂ ({(⟨x, hx⟩ : rootSpace H γ.1)} : Set (rootSpace H γ.1)) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [hfin1]
      exact finrank_span_singleton fun h => hx0 (congr_arg Subtype.val h)
    rw [ht]; trivial
  rcases Submodule.mem_span_singleton.mp hmem_span with ⟨c, hc⟩
  have hwx : w = c • x := (congr_arg Subtype.val hc).symm
  exact hew_ne (by rw [hwx, lie_smul, hex, smul_zero])

/-- The Chevalley generators `{E_i⁺, E_i⁻ : i ∈ b.support}` generate all of `L` as a Lie algebra. -/
lemma chevalley_lieSpan_eq_top (hchev : IsChevalleySystem H b Eplus Eminus) :
    LieSubalgebra.lieSpan ℂ L (Set.range Eplus ∪ Set.range Eminus) = ⊤ := by
  set L₀ := LieSubalgebra.lieSpan ℂ L (Set.range Eplus ∪ Set.range Eminus)
  have hEp : ∀ i : b.support, Eplus i ∈ L₀ := fun i =>
    LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩)
  have hEm : ∀ i : b.support, Eminus i ∈ L₀ := fun i =>
    LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩)
  have hcor : ∀ i : b.support, (coroot i.1.1 : L) ∈ L₀ := fun i => by
    rw [← (hchev i).2.2]
    exact L₀.lie_mem (hEp i) (hEm i)
  have hH : ∀ t : H, (t : L) ∈ L₀ := by
    intro t
    have hmem : t ∈ Submodule.span ℂ ((rootSystem H).coroot '' (b.support : Set H.root)) := by
      rw [b.span_coroot_support]
      have htop : (rootSystem H).corootSpan ℂ = ⊤ := by
        rw [eq_top_iff]
        intro y _
        have hy : y ∈ ⨆ α : Weight ℂ H L, (⨆ (_ : α.IsNonZero), corootSpace α).toSubmodule := by
          have : y ∈ (⊤ : LieSubmodule ℂ H H) := trivial
          rw [← biSup_corootSpace_eq_top, ← LieSubmodule.mem_toSubmodule,
            LieSubmodule.iSup_toSubmodule] at this
          exact this
        refine Submodule.iSup_induction _ (motive := fun z => z ∈ (rootSystem H).corootSpan ℂ) hy
          (fun α z hz => ?_) (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
        by_cases h0 : α.IsNonZero
        · rw [iSup_pos h0] at hz
          have hz' : z ∈ Submodule.span ℂ ({coroot α} : Set H) :=
            (coe_corootSpace_eq_span_singleton α) ▸ hz
          rcases Submodule.mem_span_singleton.mp hz' with ⟨c, rfl⟩
          exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨α, by simpa using h0⟩, rfl⟩)
        · have hz0 : z = 0 := by
            rw [iSup_neg h0] at hz; exact hz
          simp [hz0]
      rw [htop]; trivial
    refine Submodule.span_induction (fun y hy => ?_) (by simp)
      (fun _ _ _ _ hx hy => L₀.add_mem hx hy) (fun c _ _ hx => L₀.smul_mem c hx) hmem
    rcases hy with ⟨α, hα, rfl⟩
    exact hcor ⟨α, hα⟩
  have rootSpace_le_of_nonzero : ∀ (β : H.root) {x : L},
      x ∈ rootSpace H β.1 → x ≠ 0 → x ∈ L₀ → ∀ y ∈ rootSpace H β.1, y ∈ L₀ := by
    intro β x hx hx0 hxL y hy
    have hfin1 : Module.finrank ℂ (rootSpace H β.1) = 1 :=
      finrank_rootSpace_eq_one _ (H.isNonZero_coe_root β)
    have ht : Submodule.span ℂ ({(⟨x, hx⟩ : rootSpace H β.1)} : Set (rootSpace H β.1)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [hfin1]
        exact finrank_span_singleton fun h => hx0 (congr_arg Subtype.val h))
    have hm : (⟨y, hy⟩ : rootSpace H β.1) ∈
        Submodule.span ℂ ({(⟨x, hx⟩ : rootSpace H β.1)} : Set (rootSpace H β.1)) := by
      rw [ht]; trivial
    rcases Submodule.mem_span_singleton.mp hm with ⟨c, hc⟩
    have hyx : y = c • x := (congr_arg Subtype.val hc).symm
    rw [hyx]
    exact L₀.smul_mem c hxL
  let _instNeg : InvolutiveNeg H.root := (rootSystem H).indexNeg
  have neg_coe : ∀ β : H.root, ((-β : H.root).1 : H → ℂ) = -(β.1 : H → ℂ) := by
    intro β
    ext t
    have h1 := (rootSystem H).root_reflectionPerm β β
    rw [(rootSystem H).reflection_apply_self] at h1
    exact congr_arg (fun φ : Module.Dual ℂ H => φ t) h1
  have hpos_both : ∀ β : H.root, b.IsPos β →
      (∀ y ∈ rootSpace H β.1, y ∈ L₀) ∧ (∀ y ∈ rootSpace H (-β : H.root).1, y ∈ L₀) := by
    intro β hβ
    refine hβ.induction_on_add (p := fun β => (∀ y ∈ rootSpace H β.1, y ∈ L₀) ∧
        (∀ y ∈ rootSpace H (-β : H.root).1, y ∈ L₀))
      (fun j hj => ?_) (fun γ j δ hδ ih hj => ?_)
    · let idx : b.support := ⟨j, hj⟩
      have htwo : ((rootSystem H).root j) (coroot j.1) = 2 := (rootSystem H).coroot_root_two j
      have hc0 : (coroot j.1 : L) ≠ 0 := fun h0 => by
        have : coroot j.1 = 0 := Subtype.ext h0
        rw [this, map_zero] at htwo
        norm_num at htwo
      have hEp0 : Eplus idx ≠ 0 := fun h0 => hc0 (by
        have := (hchev idx).2.2; rwa [h0, zero_lie, eq_comm] at this)
      have hEm0 : Eminus idx ≠ 0 := fun h0 => hc0 (by
        have := (hchev idx).2.2; rwa [h0, lie_zero, eq_comm] at this)
      have hEm_mem : Eminus idx ∈ rootSpace H (-j : H.root).1 := by
        rw [neg_coe j]; exact (hchev idx).2.1
      exact ⟨rootSpace_le_of_nonzero j (hchev idx).1 hEp0 (hEp idx),
        rootSpace_le_of_nonzero (-j) hEm_mem hEm0 (hEm idx)⟩
    · let idx : b.support := ⟨j, hj⟩
      have htwo : ((rootSystem H).root j) (coroot j.1) = 2 := (rootSystem H).coroot_root_two j
      have hα0 : (rootSystem H).root j ≠ 0 := fun h0 => by
        rw [h0, LinearMap.zero_apply] at htwo; norm_num at htwo
      constructor
      · rcases (Submodule.ne_bot_iff _).mp (show (rootSpace H γ.1 : Submodule ℂ L) ≠ ⊥ by simpa using γ.1.genWeightSpace_ne_bot) with ⟨x, hx, hx0⟩
        have hne : ⁅Eplus idx, x⁆ ≠ 0 :=
          sl2_root_step_ne_zero H (h_el := coroot j.1) hα0 (hchev idx).2.2 htwo
            (fun t => lie_eq_smul_of_mem_rootSpace (hchev idx).1 t)
            (fun t => lie_eq_smul_of_mem_rootSpace (hchev idx).2.1 t)
            rfl hδ hx hx0
        have hmem : ⁅Eplus idx, x⁆ ∈ rootSpace H δ.1 := by
          have h1 := bracket_mem_rootSpace H (hchev idx).1 hx
          have heq : (j.1 : H → ℂ) + (γ.1 : H → ℂ) = (δ.1 : H → ℂ) := by
            ext t
            simpa [add_comm] using congr_arg (fun φ : Module.Dual ℂ H => φ t) hδ.symm
          rwa [heq] at h1
        exact rootSpace_le_of_nonzero δ hmem hne (L₀.lie_mem (hEp idx) (ih.1 x hx))
      · rcases (Submodule.ne_bot_iff _).mp (show (rootSpace H (-γ : H.root).1 : Submodule ℂ L) ≠ ⊥ by simpa using (-γ : H.root).1.genWeightSpace_ne_bot) with
          ⟨x, hx, hx0⟩
        have hfe : ⁅Eminus idx, Eplus idx⁆ = ((-coroot j.1 : H) : L) := by
          rw [← lie_skew, (hchev idx).2.2]; rfl
        have htwo' : (-(rootSystem H).root j) (-coroot j.1) = 2 := by
          simpa only [LinearMap.neg_apply, map_neg, neg_neg] using htwo
        have hδ' : (rootSystem H).root (-δ) = (rootSystem H).root (-γ) + (-(rootSystem H).root j) := by
          ext t
          have hd := congr_arg (fun φ : Module.Dual ℂ H => φ t) hδ
          have hn1 := congr_fun (neg_coe δ) t
          have hn2 := congr_fun (neg_coe γ) t
          change ((-δ : H.root).1 : H → ℂ) t = ((-γ : H.root).1 : H → ℂ) t - j.1 t
          rw [hn1, hn2]
          simp only [Pi.neg_apply]
          simp only [LinearMap.add_apply] at hd
          change δ.1 t = γ.1 t + j.1 t at hd
          linear_combination -hd
        have hne : ⁅Eminus idx, x⁆ ≠ 0 :=
          sl2_root_step_ne_zero H (h_el := -coroot j.1) (neg_ne_zero.mpr hα0) hfe htwo'
            (fun t => lie_eq_smul_of_mem_rootSpace (hchev idx).2.1 t)
            (fun t => by simpa using lie_eq_smul_of_mem_rootSpace (hchev idx).1 t)
            rfl hδ' hx hx0
        have hmem : ⁅Eminus idx, x⁆ ∈ rootSpace H (-δ : H.root).1 := by
          have h1 := bracket_mem_rootSpace H (hchev idx).2.1 hx
          have heq : -(j.1 : H → ℂ) + ((-γ : H.root).1 : H → ℂ) = ((-δ : H.root).1 : H → ℂ) := by
            ext t
            have hd := congr_arg (fun φ : Module.Dual ℂ H => φ t) hδ'
            simp only [LinearMap.add_apply, LinearMap.neg_apply] at hd
            change ((-δ : H.root).1 : H → ℂ) t = ((-γ : H.root).1 : H → ℂ) t + -(j.1 t) at hd
            simpa [add_comm] using hd.symm
          rwa [heq] at h1
        exact rootSpace_le_of_nonzero (-δ) hmem hne (L₀.lie_mem (hEm idx) (ih.2 x hx))
  have hall_root : ∀ α : Weight ℂ H L, α.IsNonZero → ∀ y ∈ rootSpace H α, y ∈ L₀ := by
    intro α hα y hy
    let β : H.root := ⟨α, by simpa using hα⟩
    rcases RootPairing.Base.IsPos.or_neg b β with hp | hn
    · exact (hpos_both β hp).1 y hy
    · have hnn : (-(-β) : H.root) = β := by
        apply (rootSystem H).root.injective
        ext t
        have h1 := congr_fun (neg_coe (-β)) t
        have h2 := congr_fun (neg_coe β) t
        change ((-(-β) : H.root).1 : H → ℂ) t = (β.1 : H → ℂ) t
        rw [h1, Pi.neg_apply, h2, Pi.neg_apply, neg_neg]
      have h2 := (hpos_both (-β) hn).2
      rw [hnn] at h2
      exact h2 y hy
  rw [eq_top_iff]
  intro x _
  have htop : (x : L) ∈ (H.toLieSubmodule ⊔ ⨆ α : Weight ℂ H L, genWeightSpace L α :
      LieSubmodule ℂ H L) := by
    rw [← rootSpace_zero_eq ℂ L H]
    have : (⨆ α : Weight ℂ H L, genWeightSpace L α : LieSubmodule ℂ H L) = ⊤ :=
      iSup_genWeightSpace_eq_top' ℂ H L
    rw [this, sup_top_eq]; trivial
  have hle : (H.toLieSubmodule ⊔ ⨆ α : Weight ℂ H L, genWeightSpace L α :
      LieSubmodule ℂ H L).toSubmodule ≤ L₀.toSubmodule := by
    simp only [LieSubmodule.sup_toSubmodule, LieSubmodule.iSup_toSubmodule, sup_le_iff, iSup_le_iff]
    refine ⟨fun y hy => hH ⟨y, hy⟩, fun α y hy => ?_⟩
    by_cases h0 : α.IsZero
    · have hy' : y ∈ rootSpace H (0 : H → ℂ) := by rwa [h0.eq] at hy
      rw [rootSpace_zero_eq] at hy'
      exact hH ⟨y, hy'⟩
    · exact hall_root α h0 y hy
  exact hle htop

/-- `[E_i⁺, E_j⁻] = 0` for distinct simple roots `i ≠ j`. -/
lemma chevalley_bracket_ne (hchev : IsChevalleySystem H b Eplus Eminus)
    {i j : b.support} (hij : i ≠ j) :
    ⁅Eplus i, Eminus j⁆ = 0 := by
  by_contra hne
  have hmem : ⁅Eplus i, Eminus j⁆ ∈ rootSpace H ((i.1.1 : H → ℂ) + -(j.1.1 : H → ℂ)) :=
    bracket_mem_rootSpace H (hchev i).1 (hchev j).2.1
  have hbot : rootSpace H ((i.1.1 : H → ℂ) + -(j.1.1 : H → ℂ)) ≠ ⊥ := fun hb =>
    hne (by rw [hb] at hmem; exact hmem)
  let w : Weight ℂ H L := ⟨(i.1.1 : H → ℂ) + -(j.1.1 : H → ℂ), hbot⟩
  have hnz : w.IsNonZero := fun hz => by
    have heq : (rootSystem H).root i.1 = (rootSystem H).root j.1 := by
      ext t
      have : (i.1.1 : H → ℂ) t + -(j.1.1 : H → ℂ) t = 0 := congr_fun hz t
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using this)
    exact hij (Subtype.ext ((rootSystem H).root.injective heq))
  let β : H.root := ⟨w, by simpa using hnz⟩
  have hrange : (rootSystem H).root i.1 - (rootSystem H).root j.1 ∈
      Set.range (rootSystem H).root := by
    refine ⟨β, ?_⟩
    ext t
    simp [β, w, sub_eq_add_neg]
  exact b.sub_notMem_range_root i.2 j.2 hrange

/-- Weight space `V_w` as a `ℂ`-submodule of `V`. -/
def wtSub (V : Type v) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    (w : Module.Dual ℂ H) : Submodule ℂ V where
  carrier := repWeightSpace H V w
  zero_mem' h := by simp
  add_mem' {x y} hx hy h := by simp [lie_add, hx h, hy h, smul_add]
  smul_mem' c {x} hx h := by rw [lie_smul, hx h, smul_comm]

omit [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ L V] in
lemma lie_mem_wtSub_of_mem_rootSpace {α : Module.Dual ℂ H} {g : L}
    (hg : g ∈ rootSpace H α) {w : Module.Dual ℂ H} {x : V} (hx : x ∈ wtSub H V w) :
    ⁅g, x⁆ ∈ wtSub H V (w + α) := by
  intro t
  have hgt : ⁅(t : L), g⁆ = α t • g := lie_eq_smul_of_mem_rootSpace hg t
  rw [leibniz_lie, hgt, hx t, smul_lie, lie_smul, ← add_smul, LinearMap.add_apply, add_comm]

omit [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ L V] in
lemma lie_Eminus_mem_wtSub (hchev : IsChevalleySystem H b Eplus Eminus)
    (j : b.support) {w : Module.Dual ℂ H} {x : V} (hx : x ∈ wtSub H V w) :
    ⁅Eminus j, x⁆ ∈ wtSub H V (w - (rootSystem H).root j.1) := by
  intro t
  have hgt : ⁅(t : L), Eminus j⁆ = (-(rootSystem H).root j.1 : H → ℂ) t • Eminus j :=
    lie_eq_smul_of_mem_rootSpace (hchev j).2.1 t
  rw [leibniz_lie, hgt, hx t, smul_lie, lie_smul, ← add_smul,
    LinearMap.sub_apply, Pi.neg_apply, sub_eq_add_neg, add_comm]

omit [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ L V] in
lemma lie_Eplus_mem_wtSub (hchev : IsChevalleySystem H b Eplus Eminus)
    (j : b.support) {w : Module.Dual ℂ H} {x : V} (hx : x ∈ wtSub H V w) :
    ⁅Eplus j, x⁆ ∈ wtSub H V (w + (rootSystem H).root j.1) := by
  intro t
  have hgt : ⁅(t : L), Eplus j⁆ = ((rootSystem H).root j.1 : H → ℂ) t • Eplus j :=
    lie_eq_smul_of_mem_rootSpace (hchev j).1 t
  rw [leibniz_lie, hgt, hx t, smul_lie, lie_smul, ← add_smul,
    LinearMap.add_apply, add_comm]

omit [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [LieModule ℂ L V]
  [LieModule.IsIrreducible ℂ L V] in
lemma applyLowering_append (x : V) (σ₁ σ₂ : List b.support) :
    applyLowering Eminus x (σ₁ ++ σ₂) = applyLowering Eminus (applyLowering Eminus x σ₁) σ₂ := by
  induction σ₁ generalizing x with
  | nil => rfl
  | cons i rest ih => exact ih ⁅Eminus i, x⁆

lemma endWeight_eq_sub_sum (cur : Module.Dual ℂ H) (σ : List b.support) :
    endWeight H cur σ = cur - (σ.map fun i => (rootSystem H).root i.1).sum := by
  induction σ generalizing cur with
  | nil => simp [endWeight]
  | cons i rest ih =>
    simp only [endWeight, ih, List.map_cons, List.sum_cons]
    abel

lemma endWeight_append (cur : Module.Dual ℂ H) (σ₁ σ₂ : List b.support) :
    endWeight H cur (σ₁ ++ σ₂) = endWeight H (endWeight H cur σ₁) σ₂ := by
  simp only [endWeight_eq_sub_sum, List.map_append, List.sum_append]
  abel

lemma visitedWeights_append (cur : Module.Dual ℂ H) (σ₁ σ₂ : List b.support) :
    visitedWeights H cur (σ₁ ++ σ₂) =
      visitedWeights H cur σ₁ ++ visitedWeights H (endWeight H cur σ₁) σ₂ := by
  induction σ₁ generalizing cur with
  | nil => rfl
  | cons i rest ih => simp [visitedWeights, endWeight, ih]

omit [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ L V] in
lemma applyLowering_mem_wtSub (hchev : IsChevalleySystem H b Eplus Eminus)
    {cur : Module.Dual ℂ H} {x : V} (hx : x ∈ wtSub H V cur) (σ : List b.support) :
    applyLowering Eminus x σ ∈ wtSub H V (endWeight H cur σ) := by
  induction σ generalizing cur x with
  | nil => exact hx
  | cons i rest ih =>
    refine ih ?_
    exact lie_Eminus_mem_wtSub H b hchev i hx

omit [FiniteDimensional ℂ V] in
/-- The lowered vectors `E_{i_n}⁻ ⋯ E_{i_1}⁻ v₀` span `V`. -/
lemma span_applyLowering_eq_top (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀) :
    Submodule.span ℂ (Set.range fun σ : List b.support => applyLowering Eminus v₀ σ) = ⊤ := by
  obtain ⟨_, hv0_ne, hv0_wt, hv0_hw⟩ := hhw
  set M := Submodule.span ℂ (Set.range fun σ : List b.support => applyLowering Eminus v₀ σ)
  have hgen : ∀ σ : List b.support, applyLowering Eminus v₀ σ ∈ M := fun σ =>
    Submodule.subset_span ⟨σ, rfl⟩
  have hEm : ∀ (i : b.support) {y : V}, y ∈ M → ⁅Eminus i, y⁆ ∈ M := by
    intro i y hy
    refine Submodule.span_induction (fun z hz => ?_) (by simp)
      (fun _ _ _ _ h1 h2 => by rw [lie_add]; exact M.add_mem h1 h2)
      (fun c _ _ h1 => by rw [lie_smul]; exact M.smul_mem c h1) hy
    rcases hz with ⟨σ, rfl⟩
    have : ⁅Eminus i, applyLowering Eminus v₀ σ⁆ = applyLowering Eminus v₀ (σ ++ [i]) := by
      rw [applyLowering_append]; rfl
    rw [this]; exact hgen _
  have hH : ∀ (t : H) (σ : List b.support),
      ⁅(t : L), applyLowering Eminus v₀ σ⁆ ∈ M := fun t σ => by
    rw [applyLowering_mem_wtSub H b hchev hv0_wt σ t]
    exact M.smul_mem _ (hgen σ)
  have hEp_gen : ∀ (n : ℕ) (σ : List b.support), σ.length = n →
      ∀ i : b.support, ⁅Eplus i, applyLowering Eminus v₀ σ⁆ ∈ M := by
    intro n
    induction n with
    | zero =>
      intro σ hlen i
      cases List.eq_nil_of_length_eq_zero hlen
      simp [applyLowering, hv0_hw i]
    | succ n ih =>
      intro σ hlen i
      rcases List.eq_nil_or_concat σ with rfl | ⟨σ', j, rfl⟩
      · simp at hlen
      · simp only [List.concat_eq_append, List.length_append, List.length_singleton,
          Nat.add_right_cancel_iff] at hlen
        rw [List.concat_eq_append, applyLowering_append]
        change ⁅Eplus i, ⁅Eminus j, applyLowering Eminus v₀ σ'⁆⁆ ∈ M
        rw [leibniz_lie]
        refine M.add_mem ?_ (hEm j (ih σ' hlen i))
        by_cases hij : i = j
        · subst hij
          rw [(hchev i).2.2]
          exact hH (coroot i.1.1) σ'
        · rw [chevalley_bracket_ne H b hchev hij, zero_lie]
          exact M.zero_mem
  have hEp : ∀ (i : b.support) {y : V}, y ∈ M → ⁅Eplus i, y⁆ ∈ M := by
    intro i y hy
    refine Submodule.span_induction (fun z hz => ?_) (by simp)
      (fun _ _ _ _ h1 h2 => by rw [lie_add]; exact M.add_mem h1 h2)
      (fun c _ _ h1 => by rw [lie_smul]; exact M.smul_mem c h1) hy
    rcases hz with ⟨σ, rfl⟩
    exact hEp_gen σ.length σ rfl i
  let stab : LieSubalgebra ℂ L :=
    { carrier := {g : L | ∀ y ∈ M, ⁅g, y⁆ ∈ M}
      zero_mem' := fun _ _ => by simp
      add_mem' := fun {g₁ g₂} h₁ h₂ y hy => by rw [add_lie]; exact M.add_mem (h₁ y hy) (h₂ y hy)
      smul_mem' := fun c {g} hg y hy => by rw [smul_lie]; exact M.smul_mem c (hg y hy)
      lie_mem' := fun {g₁ g₂} h₁ h₂ y hy => by
        rw [lie_lie]
        exact M.sub_mem (h₁ _ (h₂ y hy)) (h₂ _ (h₁ y hy)) }
  have hsub : Set.range Eplus ∪ Set.range Eminus ⊆ (stab : Set L) := by
    rintro g (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact fun y hy => hEp i hy
    · exact fun y hy => hEm i hy
  have hstab_top : stab = ⊤ :=
    top_unique (chevalley_lieSpan_eq_top H b hchev ▸ LieSubalgebra.lieSpan_le.mpr hsub)
  let Nsub : LieSubmodule ℂ L V :=
    { M with
      lie_mem := fun {g y} hy => by
        have hg : g ∈ stab := by rw [hstab_top]; trivial
        exact hg y hy }
  have hN_ne : Nsub ≠ ⊥ := fun hb =>
    hv0_ne ((Submodule.mem_bot ℂ).mp (by
      have : v₀ ∈ (Nsub : Submodule ℂ V) := hgen []
      rwa [hb] at this))
  have hN_top : Nsub = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top Nsub).resolve_left hN_ne
  exact congr_arg LieSubmodule.toSubmodule hN_top

omit [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ L V] in
/-- Simple coroots `H_i` are self-adjoint under the contravariant Hermitian form. -/
lemma coroot_selfAdjoint (hchev : IsChevalleySystem H b Eplus Eminus)
    (hform : IsContravariantForm Eplus Eminus V) (i : b.support) (x y : V) :
    inner ℂ ⁅(coroot i.1.1 : L), x⁆ y = inner ℂ x ⁅(coroot i.1.1 : L), y⁆ := by
  simp only [← (hchev i).2.2, lie_lie, inner_sub_left, inner_sub_right]
  have hEm_adj : ∀ u v : V, inner ℂ ⁅Eminus i, u⁆ v = inner ℂ u ⁅Eplus i, v⁆ := fun u v => by
    rw [← inner_conj_symm, ← hform i v u, inner_conj_symm]
  rw [hform i, hEm_adj, hEm_adj, hform i]

omit [FiniteDimensional ℂ L] [IsSimple ℂ L] [H.IsCartanSubalgebra]
  [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ L V] in
/-- Nonzero weight vectors of pairwise distinct weights are linearly independent. -/
lemma wtSub_independent :
    ∀ (S : Finset (Module.Dual ℂ H)) (f : Module.Dual ℂ H → V),
      (∀ w ∈ S, f w ∈ wtSub H V w) → ∑ w ∈ S, f w = 0 → ∀ w ∈ S, f w = 0 := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => intro _ _ _ _ hw; exact absurd hw (Finset.notMem_empty _)
  | insert w₀ S hnot ih =>
    intro f hf hsum
    by_cases hS : S = ∅
    · subst hS
      rw [Finset.sum_insert hnot, Finset.sum_empty, add_zero] at hsum
      intro w hw
      rw [Finset.mem_singleton.mp hw]
      exact hsum
    · have hsum_split : f w₀ + ∑ w ∈ S, f w = 0 := by
        rwa [Finset.sum_insert hnot] at hsum
      -- Prove `f w = 0` for all `w ∈ S` first by picking for any `w₁ ∈ S` a `t : H` separating
      -- `w₀` and `w₁`, applying `ad t - w₀(t)`.
      have hall_zero : ∀ w ∈ S, f w = 0 := by
        by_contra hne
        push Not at hne
        rcases hne with ⟨w₁, hw₁, hfw₁⟩
        have hw10 : w₁ ≠ w₀ := fun h => hnot (h ▸ hw₁)
        rcases DFunLike.ne_iff.mp hw10 with ⟨t, ht⟩
        have happ : ⁅(t : L), f w₀ + ∑ w ∈ S, f w⁆ - w₀ t • (f w₀ + ∑ w ∈ S, f w) = 0 := by
          rw [hsum_split, lie_zero, smul_zero, sub_self]
        rw [lie_add, lie_sum, (hf w₀ (Finset.mem_insert_self w₀ S)) t,
          smul_add, Finset.smul_sum] at happ
        have hred : ∑ w ∈ S, (w t - w₀ t) • f w = 0 := by
          have : (f w₀ + ∑ w ∈ S, f w) = f w₀ + ∑ w ∈ S, f w := rfl
          calc ∑ w ∈ S, (w t - w₀ t) • f w
              = ∑ w ∈ S, (⁅(t : L), f w⁆ - w₀ t • f w) :=
                Finset.sum_congr rfl fun w hw => by
                  rw [(hf w (Finset.mem_insert_of_mem hw)) t, sub_smul]
            _ = (w₀ t • f w₀ + ∑ w ∈ S, ⁅(t : L), f w⁆) -
                  (w₀ t • f w₀ + ∑ w ∈ S, w₀ t • f w) := by
                rw [Finset.sum_sub_distrib]; abel
            _ = 0 := happ
        have h0 := ih (fun w => (w t - w₀ t) • f w)
          (fun w hw => (wtSub H V w).smul_mem _ (hf w (Finset.mem_insert_of_mem hw)))
          hred w₁ hw₁
        exact hfw₁ ((smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ht))
      have hfw₀ : f w₀ = 0 := by
        rw [Finset.sum_eq_zero hall_zero, add_zero] at hsum_split
        exact hsum_split
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hmem
      · exact hfw₀
      · exact hall_zero w hmem

omit [FiniteDimensional ℂ L] [IsSimple ℂ L] [H.IsCartanSubalgebra]
  [LieModule.IsIrreducible ℂ L V] in
lemma repWeights_finite : (repWeights H V).Finite := by
  classical
  by_contra hinf
  obtain ⟨S, hSsub, hScard⟩ :=
    Set.Infinite.exists_subset_card_eq hinf (Module.finrank ℂ V + 1)
  have hex : ∀ w : S, ∃ x ∈ wtSub H V w.1, x ≠ 0 := fun w => hSsub w.2
  choose vec hvec_mem hvec_ne using hex
  have hli : LinearIndependent ℂ vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc w
    have h0 : ∑ u ∈ S, (if h : u ∈ S then c ⟨u, h⟩ • vec ⟨u, h⟩ else 0) = 0 := by
      rw [← Finset.sum_attach S]
      simpa using hc
    have hw := wtSub_independent H S
      (fun u => if h : u ∈ S then c ⟨u, h⟩ • vec ⟨u, h⟩ else 0)
      (fun u hu => by simp [hu, (wtSub H V u).smul_mem _ (hvec_mem ⟨u, hu⟩)])
      h0 w.1 w.2
    simp only [w.2, ↓reduceDIte] at hw
    exact (smul_eq_zero.mp hw).resolve_right (hvec_ne w)
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_coe, hScard] at hle
  omega

noncomputable def omegaFinset (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [LieRingModule L V] [LieModule ℂ L V] :
    Finset (Module.Dual ℂ H) :=
  (repWeights_finite (H := H) (V := V)).toFinset

omit [FiniteDimensional ℂ L] [IsSimple ℂ L] [H.IsCartanSubalgebra]
  [LieModule.IsIrreducible ℂ L V] in
lemma mem_omegaFinset {w : Module.Dual ℂ H} :
    w ∈ omegaFinset H V ↔ w ∈ repWeights H V := by
  unfold omegaFinset; exact (repWeights_finite (H := H) (V := V)).mem_toFinset

omit [FiniteDimensional ℂ L] [IsSimple ℂ L] [H.IsCartanSubalgebra]
  [LieModule.IsIrreducible ℂ L V] in
lemma eq_zero_of_mem_wtSub_of_notMem {w : Module.Dual ℂ H} (hw : w ∉ omegaFinset H V)
    {x : V} (hx : x ∈ wtSub H V w) : x = 0 := by
  by_contra hx0
  exact hw (mem_omegaFinset H |>.mpr ⟨x, hx, hx0⟩)

/-- Every `w ∈ V` decomposes uniquely as `∑ w ∈ Ω, f w` with `f w ∈ V_w`. -/
lemma exists_wt_decomp (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀) (y : V) :
    ∃ f : Module.Dual ℂ H → V,
      (∀ w ∈ omegaFinset H V, f w ∈ wtSub H V w) ∧
      (∀ w ∉ omegaFinset H V, f w = 0) ∧
      ∑ w ∈ omegaFinset H V, f w = y := by
  classical
  have hmem : y ∈ Submodule.span ℂ
      (Set.range fun σ : List b.support => applyLowering Eminus v₀ σ) := by
    rw [span_applyLowering_eq_top H b hchev hhw]; trivial
  refine Submodule.span_induction (fun z hz => ?_) ?_ ?_ ?_ hmem
  · rcases hz with ⟨σ, rfl⟩
    let w₀ := endWeight H Λ σ
    have hw₀ : applyLowering Eminus v₀ σ ∈ wtSub H V w₀ :=
      applyLowering_mem_wtSub H b hchev hhw.2.2.1 σ
    by_cases hz0 : applyLowering Eminus v₀ σ = 0
    · exact ⟨0, fun _ _ => (wtSub H V _).zero_mem, fun _ _ => rfl, by simp [hz0]⟩
    · have hmemΩ : w₀ ∈ omegaFinset H V :=
        (mem_omegaFinset H).mpr ⟨_, hw₀, hz0⟩
      refine ⟨fun w => if w = w₀ then applyLowering Eminus v₀ σ else 0,
        fun w _ => by
          dsimp only
          by_cases h : w = w₀
          · rw [if_pos h, h]; exact hw₀
          · rw [if_neg h]; exact (wtSub H V w).zero_mem,
        fun w hw => if_neg fun h => hw (by rwa [h]),
        by simp [hmemΩ]⟩
  · exact ⟨0, fun _ _ => (wtSub H V _).zero_mem, fun _ _ => rfl, by simp⟩
  · rintro _ _ _ _ ⟨f₁, hf₁, h₀₁, hs₁⟩ ⟨f₂, hf₂, h₀₂, hs₂⟩
    exact ⟨fun w => f₁ w + f₂ w,
      fun w hw => (wtSub H V w).add_mem (hf₁ w hw) (hf₂ w hw),
      fun w hw => by simp [h₀₁ w hw, h₀₂ w hw],
      by rw [Finset.sum_add_distrib, hs₁, hs₂]⟩
  · rintro c _ _ ⟨f, hf, h₀, hs⟩
    exact ⟨fun w => c • f w,
      fun w hw => (wtSub H V w).smul_mem c (hf w hw),
      fun w hw => by simp [h₀ w hw],
      by rw [← Finset.smul_sum, hs]⟩

/-- Every weight `w ∈ Ω` is `Λ - ∑ j, c_j α_j` for a unique `c : b.support → ℕ`. -/
lemma simple_roots_linearIndependent :
    LinearIndependent ℂ (fun i : b.support => (rootSystem H).root i.1) :=
  b.linearIndepOn_root

lemma weight_coord_unique {c₁ c₂ : b.support → ℕ}
    (heq : Λ - ∑ j : b.support, (c₁ j : ℂ) • (rootSystem H).root j.1 =
      Λ - ∑ j : b.support, (c₂ j : ℂ) • (rootSystem H).root j.1) :
    c₁ = c₂ := by
  have hsum : ∑ j : b.support, (c₁ j : ℂ) • (rootSystem H).root j.1 =
      ∑ j : b.support, (c₂ j : ℂ) • (rootSystem H).root j.1 := by
    have := congr_arg (fun φ => Λ - φ) heq
    simpa using this
  have hli := Fintype.linearIndependent_iff.mp (simple_roots_linearIndependent H b)
    (fun j => (c₁ j : ℂ) - (c₂ j : ℂ))
    (by simp_rw [sub_smul, Finset.sum_sub_distrib, hsum, sub_self])
  funext j
  exact Nat.cast_injective (R := ℂ) (sub_eq_zero.mp (hli j))

lemma endWeight_eq_sub_count (σ : List b.support) :
    endWeight H Λ σ =
      Λ - ∑ j : b.support, (σ.count j : ℂ) • (rootSystem H).root j.1 := by
  classical
  rw [endWeight_eq_sub_sum]
  congr 1
  induction σ with
  | nil => simp
  | cons i rest ih =>
    rw [List.map_cons, List.sum_cons, ih]
    have hcnt : ∀ j : b.support,
        ((i :: rest).count j : ℂ) = (rest.count j : ℂ) + if j = i then 1 else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji; simp [List.count_cons_self]
      · simp [List.count_cons_of_ne (Ne.symm hji), hji]
    have hsum : (∑ j : b.support, (((i :: rest).count j : ℕ) : ℂ) • (rootSystem H).root j.1) =
        (∑ j : b.support, (rest.count j : ℂ) • (rootSystem H).root j.1) +
          (rootSystem H).root i.1 := by
      calc (∑ j : b.support, (((i :: rest).count j : ℕ) : ℂ) • (rootSystem H).root j.1)
          = ∑ j : b.support, ((rest.count j : ℂ) • (rootSystem H).root j.1 +
              ((if j = i then (1 : ℕ) else 0 : ℕ) : ℂ) • (rootSystem H).root j.1) :=
            Finset.sum_congr rfl fun j _ => by
              rw [hcnt j, add_smul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        _ = _ := by
            rw [Finset.sum_add_distrib]
            simp [Nat.cast_ite]
    rw [hsum]; abel

lemma exists_coord_of_mem_omega (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    {w : Module.Dual ℂ H} (hw : w ∈ omegaFinset H V) :
    ∃ c : b.support → ℕ, w = Λ - ∑ j : b.support, (c j : ℂ) • (rootSystem H).root j.1 := by
  classical
  let S : Set (Module.Dual ℂ H) :=
    {u | ∃ c : b.support → ℕ, u = Λ - ∑ j : b.support, (c j : ℂ) • (rootSystem H).root j.1}
  let W' : Submodule ℂ V :=
    Submodule.span ℂ {x : V | ∃ u ∈ S, x ∈ wtSub H V u}
  have htop : W' = ⊤ := by
    rw [eq_top_iff, ← span_applyLowering_eq_top H b hchev hhw, Submodule.span_le]
    rintro _ ⟨σ, rfl⟩
    exact Submodule.subset_span ⟨endWeight H Λ σ,
      ⟨fun j => σ.count j, by convert endWeight_eq_sub_count H b (Λ := Λ) σ⟩,
      applyLowering_mem_wtSub H b hchev hhw.2.2.1 σ⟩
  rcases (mem_omegaFinset H).mp hw with ⟨x, hx, hx0⟩
  by_contra hnot
  have hle : W' ≤ ⨆ u ∈ (omegaFinset H V).erase w, wtSub H V u := by
    rw [Submodule.span_le]
    rintro y ⟨u, huS, hyu⟩
    by_cases hy0 : y = 0
    · subst hy0; exact Submodule.zero_mem _
    · have huΩ : u ∈ omegaFinset H V := (mem_omegaFinset H).mpr ⟨y, hyu, hy0⟩
      have huw : u ≠ w := fun h => hnot (h ▸ huS)
      exact Submodule.mem_iSup_of_mem u
        (Submodule.mem_iSup_of_mem (Finset.mem_erase.mpr ⟨huw, huΩ⟩) hyu)
  have hx_sup : x ∈ ⨆ u ∈ (omegaFinset H V).erase w, wtSub H V u :=
    hle (by rw [htop]; trivial)
  have hex_sum : ∀ z ∈ (⨆ u ∈ (omegaFinset H V).erase w, wtSub H V u),
      ∃ f : Module.Dual ℂ H → V,
        (∀ u ∈ (omegaFinset H V).erase w, f u ∈ wtSub H V u) ∧
        ∑ u ∈ (omegaFinset H V).erase w, f u = z := by
    intro z hz
    refine Submodule.iSup_induction (fun u => ⨆ (_ : u ∈ (omegaFinset H V).erase w), wtSub H V u)
      (motive := fun z => ∃ f : Module.Dual ℂ H → V,
        (∀ u ∈ (omegaFinset H V).erase w, f u ∈ wtSub H V u) ∧
        ∑ u ∈ (omegaFinset H V).erase w, f u = z) hz
      (fun u z hz' => ?_)
      ⟨0, fun _ _ => (wtSub H V _).zero_mem, by simp⟩
      (fun _ _ ⟨f₁, h₁, s₁⟩ ⟨f₂, h₂, s₂⟩ =>
        ⟨fun u => f₁ u + f₂ u, fun u hu => (wtSub H V u).add_mem (h₁ u hu) (h₂ u hu),
          by rw [Finset.sum_add_distrib, s₁, s₂]⟩)
    by_cases hu : u ∈ (omegaFinset H V).erase w
    · simp only [hu, iSup_pos] at hz'
      exact ⟨fun q => if q = u then z else 0,
        fun q _ => by
          dsimp only
          by_cases h : q = u
          · rw [if_pos h, h]; exact hz'
          · rw [if_neg h]; exact (wtSub H V q).zero_mem,
        by simp [hu]⟩
    · simp only [hu, iSup_neg, not_false_eq_true, Submodule.mem_bot] at hz'
      exact ⟨0, fun _ _ => (wtSub H V _).zero_mem, by simp [hz']⟩
  rcases hex_sum x hx_sup with ⟨f, hf, hsum⟩
  let g : Module.Dual ℂ H → V := fun u => if u = w then -x else f u
  have hzero : ∑ u ∈ omegaFinset H V, g u = 0 := by
    rw [← Finset.add_sum_erase _ _ hw]
    simp only [g, ↓reduceIte]
    have : (∑ u ∈ (omegaFinset H V).erase w, if u = w then -x else f u) =
        ∑ u ∈ (omegaFinset H V).erase w, f u :=
      Finset.sum_congr rfl fun u hu => if_neg (Finset.ne_of_mem_erase hu)
    rw [this, hsum, neg_add_cancel]
  have hgw := wtSub_independent H (omegaFinset H V) g
    (fun u hu => by
      by_cases huw : u = w
      · subst huw; simp [g, (wtSub H V u).neg_mem hx]
      · simp [g, huw, hf u (Finset.mem_erase.mpr ⟨huw, hu⟩)])
    hzero w hw
  simp only [g, ↓reduceIte, neg_eq_zero] at hgw
  exact hx0 hgw

noncomputable def wtCoord (Λ w : Module.Dual ℂ H) : b.support → ℕ :=
  letI := Classical.propDecidable
  if h : ∃ c : b.support → ℕ, w = Λ - ∑ j : b.support, (c j : ℂ) • (rootSystem H).root j.1 then
    Classical.choose h
  else 0

lemma wtCoord_spec (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    {w : Module.Dual ℂ H} (hw : w ∈ omegaFinset H V) :
    w = Λ - ∑ j : b.support, (wtCoord H b Λ w j : ℂ) • (rootSystem H).root j.1 := by
  have hex := exists_coord_of_mem_omega H b hchev hhw hw
  simp only [wtCoord, dif_pos hex]
  exact Classical.choose_spec hex

lemma wtCoord_eq_of_eq {w : Module.Dual ℂ H} {c : b.support → ℕ}
    (hc : w = Λ - ∑ j : b.support, (c j : ℂ) • (rootSystem H).root j.1) :
    wtCoord H b Λ w = c := by
  have hex : ∃ c' : b.support → ℕ, w = Λ - ∑ j : b.support, (c' j : ℂ) • (rootSystem H).root j.1 :=
    ⟨c, hc⟩
  have hspec : w = Λ - ∑ j : b.support, (wtCoord H b Λ w j : ℂ) • (rootSystem H).root j.1 := by
    simp only [wtCoord, dif_pos hex]; exact Classical.choose_spec hex
  exact weight_coord_unique H b (hspec.symm.trans hc)

noncomputable def wtHt (Λ w : Module.Dual ℂ H) : ℕ :=
  ∑ j : b.support, wtCoord H b Λ w j

lemma loweringLength_eq_wtHt {w : Module.Dual ℂ H} {c : b.support → ℕ}
    (hc : w = Λ - ∑ j : b.support, (c j : ℂ) • (rootSystem H).root j.1) :
    loweringLength H b Λ w = wtHt H b Λ w := by
  classical
  have hcw : wtCoord H b Λ w = c := wtCoord_eq_of_eq H b hc
  -- Build a list realizing `c`.
  have hex_list : ∃ σ : List b.support, ∀ j : b.support, σ.count j = c j := by
    have : ∀ S : Finset b.support, ∃ σ : List b.support,
        ∀ j : b.support, σ.count j = if j ∈ S then c j else 0 := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact ⟨[], fun _ => by simp⟩
      | insert a S hna ih =>
        rcases ih with ⟨σ, hσ⟩
        refine ⟨List.replicate (c a) a ++ σ, fun j => ?_⟩
        rw [List.count_append, List.count_replicate, hσ j]
        by_cases hja : j = a
        · subst hja; simp [hna]
        · simp only [beq_iff_eq, Ne.symm hja, ↓reduceIte, zero_add]
          by_cases hjS : j ∈ S <;> simp [hja, hjS]
    rcases this Finset.univ with ⟨σ, hσ⟩
    exact ⟨σ, fun j => by simpa using hσ j⟩
  rcases hex_list with ⟨σ₀, hσ₀⟩
  have hend₀ : endWeight H Λ σ₀ = w := by
    have he0 := endWeight_eq_sub_count H b (Λ := Λ) σ₀
    rw [he0, hc]; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    exact hσ₀ j
  have hex : ∃ n : ℕ, ∃ σ : Fin n → b.support, endWeight H Λ (List.ofFn σ) = w :=
    ⟨σ₀.length, σ₀.get, by simpa using hend₀⟩
  simp only [loweringLength, dif_pos hex]
  rcases Classical.choose_spec hex with ⟨σ, hσ⟩
  have hcnt : ∀ j : b.support, (List.ofFn σ).count j = c j := fun j =>
    by
      have he := endWeight_eq_sub_count H b (Λ := Λ) (List.ofFn σ)
      have hj := congr_fun (weight_coord_unique H b (Λ := Λ) (he.symm.trans (hσ.trans hc))) j
      exact hj
  have hlen : ∀ l : List b.support, l.length = ∑ j : b.support, l.count j := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      rw [List.length_cons, ih]
      have : ∀ j : b.support, (a :: rest).count j = rest.count j + if j = a then 1 else 0 := fun j => by
        by_cases h : j = a
        · subst h; simp [List.count_cons_self]
        · simp [List.count_cons_of_ne (Ne.symm h), h]
      simp_rw [this, Finset.sum_add_distrib]
      simp
  have h1 := hlen (List.ofFn σ)
  rw [List.length_ofFn] at h1
  rw [h1, wtHt, hcw]
  exact Finset.sum_congr rfl fun j _ => hcnt j

lemma wtCoord_highest : wtCoord H b Λ Λ = 0 :=
  wtCoord_eq_of_eq H b (by simp)

omit [LieModule.IsIrreducible ℂ L V] in
lemma highest_mem_omega (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀) :
    Λ ∈ omegaFinset H V :=
  (mem_omegaFinset H).mpr ⟨v₀, hhw.2.2.1, hhw.2.1⟩

/-- Pairwise orthogonality of distinct weight spaces in `Ω`. -/
lemma wtSub_orthogonal (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    {w₁ w₂ : Module.Dual ℂ H} (hw₁ : w₁ ∈ omegaFinset H V) (_hw₂ : w₂ ∈ omegaFinset H V)
    (hne : w₁ ≠ w₂) {x y : V} (hx : x ∈ wtSub H V w₁) (hy : y ∈ wtSub H V w₂) :
    inner ℂ x y = 0 := by
  have hex_i : ∃ i : b.support, w₁ (coroot i.1.1) ≠ w₂ (coroot i.1.1) := by
    by_contra hall
    push Not at hall
    refine hne (LinearMap.ext fun t => ?_)
    have ht : t ∈ Submodule.span ℂ ((rootSystem H).coroot '' (b.support : Set H.root)) := by
      rw [b.span_coroot_support]
      have hmem0 : t ∈ ⨆ α : Weight ℂ H L, (⨆ (_ : α.IsNonZero), corootSpace α).toSubmodule := by
        have : t ∈ (⊤ : LieSubmodule ℂ H H) := trivial
        rw [← biSup_corootSpace_eq_top, ← LieSubmodule.mem_toSubmodule,
          LieSubmodule.iSup_toSubmodule] at this
        exact this
      exact Submodule.iSup_induction _ (motive := fun z => z ∈ (rootSystem H).corootSpan ℂ) hmem0
        (fun α z hz => by
          by_cases h0 : α.IsNonZero
          · rw [iSup_pos h0] at hz
            have hz' : z ∈ Submodule.span ℂ ({coroot α} : Set H) :=
              (coe_corootSpace_eq_span_singleton α) ▸ hz
            rcases Submodule.mem_span_singleton.mp hz' with ⟨c, rfl⟩
            exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨α, by simpa using h0⟩, rfl⟩)
          · have hz0 : z = 0 := by
              rw [iSup_neg h0] at hz; exact hz
            simp [hz0])
        (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
    refine Submodule.span_induction (fun z hz => ?_) (by simp)
      (fun _ _ _ _ h1 h2 => by simp [map_add, h1, h2])
      (fun c _ _ h1 => by simp [map_smul, h1]) ht
    rcases hz with ⟨α, hα, rfl⟩
    exact hall ⟨α, hα⟩
  rcases hex_i with ⟨i, hi⟩
  have hint : ∀ w ∈ omegaFinset H V, ∃ k : ℤ, w (coroot i.1.1) = (k : ℂ) := by
    classical
    intro w hw
    let k : ℤ := (if i = i₀ then 1 else 0) -
      ∑ j : b.support, (wtCoord H b Λ w j : ℤ) * (rootSystem H).pairingIn ℤ j.1 i.1
    refine ⟨k, ?_⟩
    conv_lhs => rw [wtCoord_spec H b hchev hhw hw]
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      k, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    congr 1
    · have hhi := hhw.1 i; rw [hhi]; by_cases h : i = i₀ <;> simp [h]
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      simpa using ((rootSystem H).algebraMap_pairingIn ℤ j.1 i.1).symm
  rcases hint w₁ hw₁ with ⟨k₁, hk₁⟩
  have hconj : starRingEnd ℂ (w₁ (coroot i.1.1)) = w₁ (coroot i.1.1) := by simp [hk₁]
  have hsa := coroot_selfAdjoint H b hchev hform i x y
  rw [hx (coroot i.1.1), hy (coroot i.1.1), inner_smul_left, inner_smul_right, hconj] at hsa
  have hzero : (w₁ (coroot i.1.1) - w₂ (coroot i.1.1)) * inner ℂ x y = 0 := by
    linear_combination hsa
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hi)

/-- Canonical orthogonal projection `wtProj w : V →ₗ[ℂ] V` onto `wtSub H V w`. -/
noncomputable def wtProj (w : Module.Dual ℂ H) : Module.End ℂ V :=
  (wtSub H V w).starProjection.toLinearMap

omit [FiniteDimensional ℂ L] [IsSimple ℂ L] [H.IsCartanSubalgebra]
  [LieModule.IsIrreducible ℂ L V] in
lemma wtProj_mem (w : Module.Dual ℂ H) (x : V) : wtProj H w x ∈ wtSub H V w :=
  Submodule.starProjection_apply_mem (wtSub H V w) x

omit [FiniteDimensional ℂ L] [IsSimple ℂ L] [H.IsCartanSubalgebra]
  [LieModule.IsIrreducible ℂ L V] in
lemma wtProj_of_mem {w : Module.Dual ℂ H} {x : V} (hx : x ∈ wtSub H V w) :
    wtProj H w x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx

lemma wtProj_of_mem_ne (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    {w₁ w₂ : Module.Dual ℂ H} (hne : w₁ ≠ w₂) {x : V} (hx : x ∈ wtSub H V w₂) :
    wtProj H w₁ x = 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hw₂ : w₂ ∈ omegaFinset H V := (mem_omegaFinset H).mpr ⟨x, hx, hx0⟩
    by_cases hw₁ : w₁ ∈ omegaFinset H V
    · have horth : x ∈ (wtSub H V w₁)ᗮ :=
        Submodule.mem_orthogonal (wtSub H V w₁) x |>.mpr fun u hu =>
          wtSub_orthogonal H b hchev hhw hform hw₁ hw₂ hne hu hx
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      rw [wtProj]
      change inner ℂ ((wtSub H V w₁).starProjection x : V)
        ((wtSub H V w₁).starProjection x : V) = 0
      rw [← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]
      exact (Submodule.mem_orthogonal (wtSub H V w₁) x).mp horth _
        (Submodule.starProjection_apply_mem _ _)
    · exact eq_zero_of_mem_wtSub_of_notMem H hw₁ (wtProj_mem H w₁ x)

lemma sum_wtProj (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V) (x : V) :
    ∑ w ∈ omegaFinset H V, wtProj H w x = x := by
  rcases exists_wt_decomp H b hchev hhw x with ⟨f, hf, _, rfl⟩
  have h1 : ∀ w ∈ omegaFinset H V, wtProj H w (∑ u ∈ omegaFinset H V, f u) = f w := by
    intro w hw
    rw [map_sum, Finset.sum_eq_single w]
    · exact wtProj_of_mem H (hf w hw)
    · intro u hu huw
      exact wtProj_of_mem_ne H b hchev hhw hform huw.symm (hf u hu)
    · intro h; exact absurd hw h
  exact Finset.sum_congr rfl h1

omit [FiniteDimensional ℂ L] [IsSimple ℂ L] [H.IsCartanSubalgebra]
  [LieModule.IsIrreducible ℂ L V] in
lemma wtProj_selfAdjoint (w : Module.Dual ℂ H) (x y : V) :
    inner ℂ (wtProj H w x) y = inner ℂ x (wtProj H w y) :=
  Submodule.inner_starProjection_left_eq_right (wtSub H V w) x y

omit [FiniteDimensional ℂ L] [IsSimple ℂ L] [H.IsCartanSubalgebra]
  [LieModule.IsIrreducible ℂ L V] in
lemma wtProj_eq_zero_of_notMem {w : Module.Dual ℂ H} (hw : w ∉ omegaFinset H V) (x : V) :
    wtProj H w x = 0 :=
  eq_zero_of_mem_wtSub_of_notMem H hw (wtProj_mem H w x)

/-! ### Invariant form, root and coroot coordinates, and integer pairings `kappa` -/

lemma two_mul_form_root (hB : IsInvariantWeightForm H B)
    (φ : Module.Dual ℂ H) (β : H.root) :
    2 * B φ ((rootSystem H).root β) =
      φ ((rootSystem H).coroot β) * B ((rootSystem H).root β) ((rootSystem H).root β) := by
  obtain ⟨_, hinv, _⟩ := hB
  have h := hinv β φ ((rootSystem H).root β)
  rw [(rootSystem H).reflection_apply_self, (rootSystem H).reflection_apply] at h
  simp only [map_sub, map_neg, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at h
  have hcor : (rootSystem H).coroot' β φ = φ ((rootSystem H).coroot β) := rfl
  rw [hcor] at h
  linear_combination -h

lemma rootCoeff_exists (β : H.root) : ∃ f : b.support → ℤ,
    (rootSystem H).root β = ∑ j : b.support, (f j : ℂ) • (rootSystem H).root j.1 := by
  classical
  rcases b.exists_root_eq_sum_int β with ⟨g, _, _, hg⟩
  refine ⟨fun j => g j.1, ?_⟩
  rw [hg, ← Finset.sum_attach b.support]
  exact Finset.sum_congr rfl fun j _ => (Int.cast_smul_eq_zsmul ℂ (g j.1) _).symm

noncomputable def rootCoeff (β : H.root) : b.support → ℤ :=
  Classical.choose (rootCoeff_exists H b β)

lemma rootCoeff_spec (β : H.root) :
    (rootSystem H).root β = ∑ j : b.support, (rootCoeff H b β j : ℂ) • (rootSystem H).root j.1 :=
  Classical.choose_spec (rootCoeff_exists H b β)

lemma rootCoeff_eq_of_eq {β : H.root} {f : b.support → ℤ}
    (hf : (rootSystem H).root β = ∑ j : b.support, (f j : ℂ) • (rootSystem H).root j.1) :
    rootCoeff H b β = f := by
  have hli := Fintype.linearIndependent_iff.mp (simple_roots_linearIndependent H b)
    (fun j => (rootCoeff H b β j : ℂ) - (f j : ℂ))
    (by simp_rw [sub_smul, Finset.sum_sub_distrib, ← rootCoeff_spec H b β, ← hf, sub_self])
  funext j
  exact Int.cast_injective (α := ℂ) (sub_eq_zero.mp (hli j))

lemma rootCoeff_simple (i : b.support) :
    rootCoeff H b i.1 = fun j => if j = i then 1 else 0 := by
  classical
  exact rootCoeff_eq_of_eq H b (by simp)

lemma mem_posRoots {β : H.root} : β ∈ posRoots H b ↔ b.IsPos β := by
  let _ := Classical.propDecidable
  change β ∈ Finset.univ.filter (fun γ : H.root => b.IsPos γ) ↔ b.IsPos β
  simp

lemma rootCoeff_nonneg_of_pos {β : H.root} (hβ : β ∈ posRoots H b) :
    ∀ j : b.support, 0 ≤ rootCoeff H b β j := by
  have hpos : b.IsPos β := (mem_posRoots H b).mp hβ
  have hind : ∀ γ : H.root, b.IsPos γ → ∀ j : b.support, 0 ≤ rootCoeff H b γ j := by
    classical
    intro γ hγ
    refine hγ.induction_on_add (p := fun γ => ∀ j : b.support, 0 ≤ rootCoeff H b γ j)
      (fun i hi j => ?_) (fun γ₁ i γ₂ hadd ih hi j => ?_)
    · rw [rootCoeff_simple H b ⟨i, hi⟩]; dsimp only; split_ifs <;> omega
    · have hsum : rootCoeff H b γ₂ = fun k => rootCoeff H b γ₁ k + rootCoeff H b i k :=
        rootCoeff_eq_of_eq H b (by
          rw [hadd, rootCoeff_spec H b γ₁, rootCoeff_spec H b i, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by push_cast; rw [add_smul])
      rw [hsum]
      have h1 := ih j
      have h2 : 0 ≤ rootCoeff H b (⟨i, hi⟩ : b.support).1 j := by
        rw [rootCoeff_simple H b ⟨i, hi⟩]; dsimp only; split_ifs <;> omega
      exact add_nonneg h1 h2
  exact hind β hpos

lemma rootCoeff_ne_zero (β : H.root) : ∃ j : b.support, rootCoeff H b β j ≠ 0 := by
  by_contra hall
  push Not at hall
  have h0 : (rootSystem H).root β = 0 := by
    rw [rootCoeff_spec H b β]
    simp [hall]
  have htwo : ((rootSystem H).root β) ((rootSystem H).coroot β) = 2 :=
    (rootSystem H).coroot_root_two β
  rw [h0, LinearMap.zero_apply] at htwo
  norm_num at htwo

lemma corootCoeff_exists (β : H.root) : ∃ f : b.support → ℤ,
    (rootSystem H).coroot β = ∑ j : b.support, (f j : ℂ) • (rootSystem H).coroot j.1 := by
  classical
  rcases b.flip.exists_root_eq_sum_int β with ⟨g, _, _, hg⟩
  refine ⟨fun j => g j.1, ?_⟩
  change (rootSystem H).coroot β = ∑ j ∈ b.support, g j • (rootSystem H).coroot j at hg
  rw [hg, ← Finset.sum_attach b.support]
  exact Finset.sum_congr rfl fun j _ => (Int.cast_smul_eq_zsmul ℂ (g j.1) _).symm

noncomputable def corootCoeff (β : H.root) : b.support → ℤ :=
  Classical.choose (corootCoeff_exists H b β)

lemma corootCoeff_spec (β : H.root) :
    (rootSystem H).coroot β =
      ∑ j : b.support, (corootCoeff H b β j : ℂ) • (rootSystem H).coroot j.1 :=
  Classical.choose_spec (corootCoeff_exists H b β)

lemma corootCoeff_eq_of_eq {β : H.root} {f : b.support → ℤ}
    (hf : (rootSystem H).coroot β =
      ∑ j : b.support, (f j : ℂ) • (rootSystem H).coroot j.1) :
    corootCoeff H b β = f := by
  have hli := Fintype.linearIndependent_iff.mp b.linearIndepOn_coroot
    (fun j => (corootCoeff H b β j : ℂ) - (f j : ℂ))
    (by
      simp_rw [sub_smul]
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr ((corootCoeff_spec H b β).symm.trans hf))
  funext j
  exact Int.cast_injective (α := ℂ) (sub_eq_zero.mp (hli j))

lemma corootCoeff_simple (i : b.support) :
    corootCoeff H b i.1 = fun j => if j = i then 1 else 0 := by
  classical
  refine corootCoeff_eq_of_eq H b ?_
  rw [Finset.sum_eq_single i (fun j _ hji => by rw [if_neg hji, Int.cast_zero, zero_smul])
    (fun h => absurd (Finset.mem_univ i) h), if_pos rfl, Int.cast_one, one_smul]

noncomputable def evalRoot (x : b.support → ℝ) (β : H.root) : ℝ :=
  ∑ j : b.support, (rootCoeff H b β j : ℝ) * x j

lemma evalRoot_pos_of_pos {x : b.support → ℝ} (hx : ∀ j, 0 < x j)
    {β : H.root} (hβ : β ∈ posRoots H b) :
    0 < evalRoot H b x β := by
  have hnn := rootCoeff_nonneg_of_pos H b hβ
  rcases rootCoeff_ne_zero H b β with ⟨j₀, hj₀⟩
  have hpos₀ : 0 < (rootCoeff H b β j₀ : ℝ) * x j₀ :=
    mul_pos (Int.cast_pos.mpr (lt_of_le_of_ne (hnn j₀) hj₀.symm)) (hx j₀)
  exact Finset.sum_pos' (fun j _ => mul_nonneg (Int.cast_nonneg_iff.mpr (hnn j)) (le_of_lt (hx j)))
    ⟨j₀, Finset.mem_univ j₀, hpos₀⟩

lemma form_omega_root (hdom : IsStrictlyDominantWeight H b B ω₀) (β : H.root) :
    B ω₀ ((rootSystem H).root β) =
      (evalRoot H b (fun j => (B ω₀ ((rootSystem H).root j.1)).re) β : ℂ) := by
  rw [rootCoeff_spec H b β, map_sum]
  simp only [evalRoot, map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact Complex.ext rfl (hdom j).2

lemma corootCoeff_nonneg_of_pos (hB : IsInvariantWeightForm H B)
    (hdom : IsStrictlyDominantWeight H b B ω₀)
    {β : H.root} (hβ : β ∈ posRoots H b) :
    ∀ j : b.support, 0 ≤ corootCoeff H b β j := by
  classical
  have hω_cor : ∀ α : H.root,
      ω₀ ((rootSystem H).coroot α) =
        (((2 * (B ω₀ ((rootSystem H).root α)).re /
          (B ((rootSystem H).root α) ((rootSystem H).root α)).re : ℝ)) : ℂ) := by
    intro α
    have hbb : B ((rootSystem H).root α) ((rootSystem H).root α) =
        ((B ((rootSystem H).root α) ((rootSystem H).root α)).re : ℂ) :=
      Complex.ext rfl (hB.2.2 α).2
    have hbb_ne : B ((rootSystem H).root α) ((rootSystem H).root α) ≠ 0 := by
      rw [hbb]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt (hB.2.2 α).1)
    have h2 := two_mul_form_root H hB ω₀ α
    have hωα : B ω₀ ((rootSystem H).root α) = ((B ω₀ ((rootSystem H).root α)).re : ℂ) := by
      rw [form_omega_root H b hdom α]
      simp
    apply mul_right_cancel₀ hbb_ne
    rw [← h2, hbb, hωα]
    exact_mod_cast (div_mul_cancel₀ (2 * (B ω₀ ((rootSystem H).root α)).re)
      (ne_of_gt (hB.2.2 α).1)).symm
  have hω_pos : 0 < (ω₀ ((rootSystem H).coroot β)).re := by
    rw [hω_cor β, Complex.ofReal_re]
    refine div_pos (mul_pos two_pos ?_) (hB.2.2 β).1
    rw [form_omega_root H b hdom β, Complex.ofReal_re]
    exact evalRoot_pos_of_pos H b (fun j => (hdom j).1) hβ
  have hω_simple_pos : ∀ j : b.support, 0 < (ω₀ ((rootSystem H).coroot j.1)).re := by
    intro j
    rw [hω_cor j.1, Complex.ofReal_re]
    exact div_pos (mul_pos two_pos (hdom j).1) (hB.2.2 j.1).1
  rcases b.flip.exists_root_eq_sum_nat_or_neg β with ⟨g, _, hg | hg⟩
  · have heq : corootCoeff H b β = fun j => (g j.1 : ℤ) :=
      corootCoeff_eq_of_eq H b (by
        change (rootSystem H).coroot β = ∑ j ∈ b.support, g j • (rootSystem H).coroot j at hg
        rw [hg, ← Finset.sum_attach b.support]
        exact Finset.sum_congr rfl fun j _ => (Nat.cast_smul_eq_nsmul ℂ (g j.1) _).symm)
    intro j; rw [heq]; exact Int.natCast_nonneg _
  · exfalso
    have heq : (rootSystem H).coroot β =
        -(∑ j : b.support, (g j.1 : ℂ) • (rootSystem H).coroot j.1) := by
      change (rootSystem H).coroot β = -∑ j ∈ b.support, g j • (rootSystem H).coroot j at hg
      rw [hg, ← Finset.sum_attach b.support]
      congr 1
      exact Finset.sum_congr rfl fun j _ => (Nat.cast_smul_eq_nsmul ℂ (g j.1) _).symm
    have hre : (ω₀ ((rootSystem H).coroot β)).re ≤ 0 := by
      rw [heq, map_neg, map_sum, Complex.neg_re, neg_nonpos, Complex.re_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [map_smul, smul_eq_mul]
      have : ((g j.1 : ℂ) * ω₀ ((rootSystem H).coroot j.1)).re =
          (g j.1 : ℝ) * (ω₀ ((rootSystem H).coroot j.1)).re := by
        simp
      rw [this]
      exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hω_simple_pos j))
    linarith

/-- Integer pairing `κ(w, β) = w(H_β) = 2⟨w, β⟩ / ⟨β, β⟩` for `w ∈ Ω`. -/
noncomputable def kappa (i₀ : b.support) (Λ w : Module.Dual ℂ H) (β : H.root) : ℤ :=
  corootCoeff H b β i₀ -
    ∑ j : b.support, (wtCoord H b Λ w j : ℤ) * (rootSystem H).pairingIn ℤ j.1 β

lemma kappa_cast_eq (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    {w : Module.Dual ℂ H} (hw : w ∈ omegaFinset H V) (β : H.root) :
    (kappa H b i₀ Λ w β : ℂ) = w ((rootSystem H).coroot β) := by
  have hΛ : Λ ((rootSystem H).coroot β) = (corootCoeff H b β i₀ : ℂ) := by
    classical
    rw [corootCoeff_spec H b β, map_sum]
    simp only [map_smul, smul_eq_mul]
    have : ∀ j : b.support, Λ ((rootSystem H).coroot j.1) = if j = i₀ then 1 else 0 := fun j => by
      have hj := hhw.1 j; change Λ (coroot j.1.1) = _
      rw [hj]; by_cases h : j = i₀ <;> simp [h]
    simp_rw [this]
    simp
  conv_rhs => rw [wtCoord_spec H b hchev hhw hw]
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    hΛ, kappa, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simpa using (rootSystem H).algebraMap_pairingIn ℤ j.1 β

lemma two_form_div_eq_kappa (hB : IsInvariantWeightForm H B)
    (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    {w : Module.Dual ℂ H} (hw : w ∈ omegaFinset H V) (β : H.root) :
    2 * (B w ((rootSystem H).root β)).re /
      (B ((rootSystem H).root β) ((rootSystem H).root β)).re =
    (kappa H b i₀ Λ w β : ℝ) := by
  have h2 := two_mul_form_root H hB w β
  rw [← kappa_cast_eq H b hchev hhw hw β] at h2
  have hbb : B ((rootSystem H).root β) ((rootSystem H).root β) =
      ((B ((rootSystem H).root β) ((rootSystem H).root β)).re : ℂ) :=
    Complex.ext rfl (hB.2.2 β).2
  rw [hbb] at h2
  have hre := congr_arg Complex.re h2
  have hlhs : (2 * B w ((rootSystem H).root β)).re = 2 * (B w ((rootSystem H).root β)).re := by
    simp
  have hrhs : ((kappa H b i₀ Λ w β : ℂ) *
      ((B ((rootSystem H).root β) ((rootSystem H).root β)).re : ℂ)).re =
      (kappa H b i₀ Λ w β : ℝ) * (B ((rootSystem H).root β) ((rootSystem H).root β)).re := by
    norm_cast
  rw [hlhs, hrhs] at hre
  exact div_eq_iff (ne_of_gt (hB.2.2 β).1) |>.mpr hre

lemma sum_posRoots_pairingIn_simple (j : b.support) :
    ∑ β ∈ posRoots H b, (rootSystem H).pairingIn ℤ j.1 β = 2 := by
  classical
  have hj_mem : j.1 ∈ posRoots H b :=
    (mem_posRoots H b).mpr (b.isPos_of_mem_support j.2)
  rw [← Finset.add_sum_erase _ _ hj_mem]
  have hself : (rootSystem H).pairingIn ℤ j.1 j.1 = 2 := (rootSystem H).pairingIn_same ℤ j.1
  rw [hself]
  suffices h0 : ∑ β ∈ (posRoots H b).erase j.1, (rootSystem H).pairingIn ℤ j.1 β = 0 by omega
  have hperm : ∀ β ∈ (posRoots H b).erase j.1,
      (rootSystem H).reflectionPerm j.1 β ∈ (posRoots H b).erase j.1 := by
    intro β hβ
    obtain ⟨hne, hpos⟩ := Finset.mem_erase.mp hβ
    refine Finset.mem_erase.mpr ⟨fun heq => ?_,
      (mem_posRoots H b).mpr (((mem_posRoots H b).mp hpos).reflectionPerm j.2 hne)⟩
    have hβneg : β = (rootSystem H).reflectionPerm j.1 j.1 := by
      simpa using congr_arg ((rootSystem H).reflectionPerm j.1) heq
    have hneg_pos : b.IsPos ((rootSystem H).reflectionPerm j.1 j.1) :=
      hβneg ▸ (mem_posRoots H b).mp hpos
    exact ((RootPairing.Base.IsPos.neg_iff_not b j.1).mp hneg_pos) (b.isPos_of_mem_support j.2)
  have hflip :
      (∑ β ∈ (posRoots H b).erase j.1, (rootSystem H).pairingIn ℤ j.1 β) =
      -(∑ β ∈ (posRoots H b).erase j.1, (rootSystem H).pairingIn ℤ j.1 β) := by
    conv_lhs =>
      rw [← Finset.sum_bij (fun β _ => (rootSystem H).reflectionPerm j.1 β)
        hperm (fun _ _ _ _ h => (rootSystem H).reflectionPerm j.1 |>.injective h)
        (fun β hβ => ⟨(rootSystem H).reflectionPerm j.1 β, hperm β hβ, by simp⟩)
        (fun _ _ => rfl)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hp := (rootSystem H).pairingIn_reflectionPerm (S := ℤ) j.1 j.1 β
    rw [(rootSystem H).pairingIn_reflectionPerm_self_left] at hp
    linarith
  omega

lemma sum_posRoots_kappa (w : Module.Dual ℂ H) :
    ∑ β ∈ posRoots H b, kappa H b i₀ Λ w β =
      (∑ β ∈ posRoots H b, kappa H b i₀ Λ Λ β) - 2 * (wtHt H b Λ w : ℤ) := by
  have hΛ : ∀ β, kappa H b i₀ Λ Λ β = corootCoeff H b β i₀ := fun β => by
    simp [kappa, wtCoord_highest]
  simp_rw [hΛ, kappa, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_posRoots_pairingIn_simple, ← Finset.sum_mul, wtHt]
  push_cast; ring

lemma sum_posRoots_kappa_highest_pos (hB : IsInvariantWeightForm H B)
    (hdom : IsStrictlyDominantWeight H b B ω₀) :
    1 ≤ ∑ β ∈ posRoots H b, kappa H b i₀ Λ Λ β := by
  classical
  have hi₀_mem : i₀.1 ∈ posRoots H b :=
    (mem_posRoots H b).mpr (b.isPos_of_mem_support i₀.2)
  have hnn : ∀ β ∈ posRoots H b, 0 ≤ kappa H b i₀ Λ Λ β := fun β hβ => by
    simp only [kappa, wtCoord_highest, Pi.zero_apply, Nat.cast_zero, zero_mul,
      Finset.sum_const_zero, sub_zero]
    exact corootCoeff_nonneg_of_pos H b hB hdom hβ i₀
  have hi₀_val : kappa H b i₀ Λ Λ i₀.1 = 1 := by
    simp [kappa, wtCoord_highest, corootCoeff_simple]
  rw [← hi₀_val]
  exact Finset.single_le_sum hnn hi₀_mem

/-- Simple-reflection action on real simple-root parameters `x : b.support → ℝ`. -/
noncomputable def sAct (i : b.support) (x : b.support → ℝ) : b.support → ℝ :=
  fun j => x j - ((rootSystem H).pairingIn ℤ j.1 i.1 : ℝ) * x i

lemma sAct_involutive (i : b.support) (x : b.support → ℝ) :
    sAct H b i (sAct H b i x) = x := by
  funext j
  simp only [sAct]
  have hself : ((rootSystem H).pairingIn ℤ i.1 i.1 : ℝ) = 2 := by
    exact_mod_cast (rootSystem H).pairingIn_same ℤ i.1
  rw [hself]
  ring

lemma sAct_self (i : b.support) (x : b.support → ℝ) :
    sAct H b i x i = -x i := by
  simp only [sAct]
  have hself : ((rootSystem H).pairingIn ℤ i.1 i.1 : ℝ) = 2 := by
    exact_mod_cast (rootSystem H).pairingIn_same ℤ i.1
  rw [hself]; ring

lemma evalRoot_simple (x : b.support → ℝ) (i : b.support) :
    evalRoot H b x i.1 = x i := by
  classical
  rw [evalRoot, rootCoeff_simple, Finset.sum_eq_single i
    (fun j _ hji => by dsimp only; rw [if_neg hji]; simp)
    (fun h => absurd (Finset.mem_univ i) h)]; simp

lemma evalRoot_sAct (i : b.support) (x : b.support → ℝ) (β : H.root) :
    evalRoot H b (sAct H b i x) β = evalRoot H b x ((rootSystem H).reflectionPerm i.1 β) := by
  classical
  have hrefl : rootCoeff H b ((rootSystem H).reflectionPerm i.1 β) = fun k =>
      rootCoeff H b β k -
        (if k = i then ∑ j : b.support, rootCoeff H b β j * (rootSystem H).pairingIn ℤ j.1 i.1
         else 0) := by
    refine rootCoeff_eq_of_eq H b ?_
    rw [(rootSystem H).root_reflectionPerm, rootCoeff_spec H b β, map_sum]
    simp_rw [map_smul, (rootSystem H).reflection_apply_root, smul_sub]
    rw [Finset.sum_sub_distrib]
    have hsub : (∑ j : b.support,
        ((rootCoeff H b β j - if j = i then ∑ k : b.support,
          rootCoeff H b β k * (rootSystem H).pairingIn ℤ k.1 i.1 else 0 : ℤ) : ℂ) •
          (rootSystem H).root j.1) =
        (∑ j : b.support, (rootCoeff H b β j : ℂ) • (rootSystem H).root j.1) -
        (∑ j : b.support, ((if j = i then ∑ k : b.support,
          rootCoeff H b β k * (rootSystem H).pairingIn ℤ k.1 i.1 else 0 : ℤ) : ℂ) •
          (rootSystem H).root j.1) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by push_cast; rw [sub_smul]
    rw [hsub]; congr 1
    symm
    rw [Finset.sum_eq_single i (fun k _ hki => by rw [if_neg hki, Int.cast_zero, zero_smul])
      (fun h => absurd (Finset.mem_univ i) h), if_pos rfl, Int.cast_sum, Finset.sum_smul]
    symm
    simp only [Int.cast_mul, smul_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    simpa using ((rootSystem H).algebraMap_pairingIn ℤ j.1 i.1).symm
  simp only [evalRoot, hrefl, sAct]
  simp_rw [Int.cast_sub, sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
  congr 1
  symm
  calc ∑ k : b.support, ((if k = i then ∑ j : b.support, rootCoeff H b β j *
          (rootSystem H).pairingIn ℤ j.1 i.1 else 0 : ℤ) : ℝ) * x k
      = (∑ j : b.support, (rootCoeff H b β j : ℝ) *
          ((rootSystem H).pairingIn ℤ j.1 i.1 : ℝ)) * x i := by
          rw [Finset.sum_eq_single i (fun k _ hki => by rw [if_neg hki]; simp)
            (fun h => absurd (Finset.mem_univ i) h), if_pos rfl]
          push_cast; rfl
    _ = ∑ j : b.support, (rootCoeff H b β j : ℝ) *
          (((rootSystem H).pairingIn ℤ j.1 i.1 : ℝ) * x i) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

lemma kappa_reflection (hB : IsInvariantWeightForm H B)
    (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (i : b.support) {w : Module.Dual ℂ H} (hw : w ∈ omegaFinset H V)
    (hsw : (rootSystem H).reflection i.1 w ∈ omegaFinset H V) (β : H.root) :
    kappa H b i₀ Λ ((rootSystem H).reflection i.1 w) β =
      kappa H b i₀ Λ w ((rootSystem H).reflectionPerm i.1 β) := by
  let β' := (rootSystem H).reflectionPerm i.1 β
  have h1 := two_mul_form_root H hB ((rootSystem H).reflection i.1 w) β
  have h2 := two_mul_form_root H hB w β'
  rw [← kappa_cast_eq H b hchev hhw hsw β] at h1
  rw [← kappa_cast_eq H b hchev hhw hw β'] at h2
  have hlhs : B ((rootSystem H).reflection i.1 w) ((rootSystem H).root β) =
      B w ((rootSystem H).root β') := by
    have := hB.2.1 i.1 ((rootSystem H).reflection i.1 w) ((rootSystem H).root β)
    rw [(rootSystem H).reflection_same, ← (rootSystem H).root_reflectionPerm] at this
    exact this.symm
  have hnorm : B ((rootSystem H).root β) ((rootSystem H).root β) =
      B ((rootSystem H).root β') ((rootSystem H).root β') := by
    have := (hB.2.1 i.1 ((rootSystem H).root β) ((rootSystem H).root β)).symm
    rwa [← (rootSystem H).root_reflectionPerm] at this
  have hne : B ((rootSystem H).root β') ((rootSystem H).root β') ≠ 0 := fun h0 =>
    ne_of_gt (hB.2.2 β').1 (by rw [h0]; simp)
  rw [hlhs, hnorm] at h1
  exact Int.cast_injective (α := ℂ) (mul_right_cancel₀ hne (h1.symm.trans h2))

lemma kappa_reflection_self (hB : IsInvariantWeightForm H B)
    (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (i : b.support) {w : Module.Dual ℂ H} (hw : w ∈ omegaFinset H V)
    (hsw : (rootSystem H).reflection i.1 w ∈ omegaFinset H V) :
    kappa H b i₀ Λ ((rootSystem H).reflection i.1 w) i.1 = -kappa H b i₀ Λ w i.1 := by
  rw [kappa_reflection H b hB hchev hhw i hw hsw i.1]
  have h1 := kappa_cast_eq H b hchev hhw hw ((rootSystem H).reflectionPerm i.1 i.1)
  have h2 := kappa_cast_eq H b hchev hhw hw i.1
  have hcor : (rootSystem H).coroot ((rootSystem H).reflectionPerm i.1 i.1) =
      -(rootSystem H).coroot i.1 := by
    rw [(rootSystem H).coroot_reflectionPerm, (rootSystem H).coreflection_apply_self]
  rw [hcor, map_neg, ← h2] at h1
  exact Int.cast_injective (α := ℂ) (by simpa using h1)

/-! ### Orthogonal `𝔰𝔩₂^{(i)}` decomposition of `V` and `GL₂(ℂ)` intertwining -/

lemma toEnd_chevalley_pow_zero (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V) (i : b.support) :
    let N := Module.finrank ℂ V + 1
    (toEnd ℂ L V (Eplus i)) ^ N = 0 ∧ (toEnd ℂ L V (Eminus i)) ^ N = 0 := by
  intro N
  have hnil : ∀ (g : L) (α : Module.Dual ℂ H), α ≠ 0 → g ∈ rootSpace H α →
      (toEnd ℂ L V g) ^ N = 0 := by
    intro g α hα hg
    have hpow_wt : ∀ (k : ℕ) {w : Module.Dual ℂ H} {y : V}, y ∈ wtSub H V w →
        ((toEnd ℂ L V g) ^ k) y ∈ wtSub H V (w + (k : ℂ) • α) := by
      intro k
      induction k with
      | zero => intro w y hy; simpa using hy
      | succ k ih =>
        intro w y hy
        rw [pow_succ', Module.End.mul_apply, toEnd_apply_apply]
        have := lie_mem_wtSub_of_mem_rootSpace H hg (ih hy)
        convert this using 1
        push_cast; rw [add_smul, one_smul, add_assoc]
    have hvan : ∀ {w : Module.Dual ℂ H} {y : V}, y ∈ wtSub H V w →
        ((toEnd ℂ L V g) ^ N) y = 0 := by
      intro w y hy
      by_contra hne
      have hall : ∀ k : Fin N, ((toEnd ℂ L V g) ^ k.1) y ≠ 0 := by
        intro k hk0
        have hle : k.1 ≤ N := le_of_lt k.2
        rcases Nat.exists_eq_add_of_le hle with ⟨d, hd⟩
        refine hne ?_
        rw [hd, add_comm, pow_add, Module.End.mul_apply, hk0, map_zero]
      have hinj : Function.Injective (fun k : Fin N => w + (k.1 : ℂ) • α) := by
        intro k₁ k₂ heq
        have hsub : ((k₁.1 : ℂ) - (k₂.1 : ℂ)) • α = 0 := by
          rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel heq)
        exact Fin.ext (Nat.cast_injective (sub_eq_zero.mp
          ((smul_eq_zero.mp hsub).resolve_right hα)))
      have hli : LinearIndependent ℂ (fun k : Fin N => ((toEnd ℂ L V g) ^ k.1) y) := by
        classical
        rw [Fintype.linearIndependent_iff]
        intro c hc k
        let S := Finset.univ.image (fun r : Fin N => w + (r.1 : ℂ) • α)
        have hsum : ∑ u ∈ S,
            (∑ r ∈ Finset.univ.filter (fun r : Fin N => w + (r.1 : ℂ) • α = u),
              c r • ((toEnd ℂ L V g) ^ r.1) y) = 0 := by
          exact (Finset.sum_fiberwise_of_maps_to (fun r _ => Finset.mem_image_of_mem _ (Finset.mem_univ r)) _).trans hc
        have hk0 := wtSub_independent H S _
          (fun u _ => Submodule.sum_mem _ fun r hr =>
            (wtSub H V u).smul_mem _ ((Finset.mem_filter.mp hr).2 ▸ hpow_wt r.1 hy))
          hsum (w + (k.1 : ℂ) • α) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
        have hflt : Finset.univ.filter (fun r : Fin N => w + (r.1 : ℂ) • α = w + (k.1 : ℂ) • α) =
            {k} := by
          ext r; simp [hinj.eq_iff]
        rw [hflt, Finset.sum_singleton] at hk0
        exact (smul_eq_zero.mp hk0).resolve_right (hall k)
      have hle := hli.fintype_card_le_finrank
      rw [Fintype.card_fin] at hle
      omega
    ext y
    rw [LinearMap.zero_apply, ← sum_wtProj H b hchev hhw hform y, map_sum]
    exact Finset.sum_eq_zero fun w _ => hvan (wtProj_mem H w y)
  have htwo : ((rootSystem H).root i.1) (coroot i.1.1) = 2 := (rootSystem H).coroot_root_two i.1
  have hα : (rootSystem H).root i.1 ≠ 0 := fun h0 => by
    rw [h0, LinearMap.zero_apply] at htwo; norm_num at htwo
  exact ⟨hnil (Eplus i) ((rootSystem H).root i.1) hα (hchev i).1,
    hnil (Eminus i) (-(rootSystem H).root i.1) (neg_ne_zero.mpr hα) (hchev i).2.1⟩

def primSub (Eplus : b.support → L) (V : Type v) [AddCommGroup V] [Module ℂ V]
    [LieRingModule L V] [LieModule ℂ L V] (i : b.support) (w : Module.Dual ℂ H) :
    Submodule ℂ V :=
  wtSub H V w ⊓ LinearMap.ker (toEnd ℂ L V (Eplus i))

noncomputable def qVec {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
    {b : (rootSystem H).Base} (Eminus : b.support → L) (i : b.support) (u : V) (r : ℕ) : V :=
  ((r.factorial : ℂ)⁻¹) • (((toEnd ℂ L V (Eminus i)) ^ r) u)

omit [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ L V] in
lemma qVec_zero (i : b.support) (u : V) : qVec Eminus i u 0 = u := by
  simp [qVec]

omit [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ L V] in
lemma qVec_mem_wtSub (hchev : IsChevalleySystem H b Eplus Eminus)
    (i : b.support) {w : Module.Dual ℂ H} {u : V} (hu : u ∈ wtSub H V w) (r : ℕ) :
    qVec Eminus i u r ∈ wtSub H V (w - (r : ℂ) • (rootSystem H).root i.1) := by
  refine (wtSub H V _).smul_mem _ ?_
  induction r with
  | zero => simpa using hu
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, toEnd_apply_apply]
    have := lie_Eminus_mem_wtSub H b hchev i ih
    convert this using 1
    push_cast; rw [add_smul, one_smul]; abel

omit [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ L V] in
lemma qVec_lower (i : b.support) (u : V) (r : ℕ) :
    ⁅Eminus i, qVec Eminus i u r⁆ = ((r + 1 : ℕ) : ℂ) • qVec Eminus i u (r + 1) := by
  simp only [qVec, lie_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv, pow_succ',
    Module.End.mul_apply, toEnd_apply_apply, smul_smul]
  congr 1
  have hr : ((r + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  field_simp

omit [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ L V] in
lemma qVec_raise (hchev : IsChevalleySystem H b Eplus Eminus)
    (i : b.support) {w : Module.Dual ℂ H} {u : V} (hu : u ∈ primSub H b Eplus V i w) (r : ℕ) :
    ⁅Eplus i, qVec Eminus i u (r + 1)⁆ =
      (w (coroot i.1.1) - (r : ℂ)) • qVec Eminus i u r := by
  have hpow : ∀ s : ℕ,
      ⁅Eplus i, ((toEnd ℂ L V (Eminus i)) ^ (s + 1)) u⁆ =
        (((s : ℂ) + 1) * (w (coroot i.1.1) - (s : ℂ))) •
          ((toEnd ℂ L V (Eminus i)) ^ s) u := by
    intro s
    induction s with
    | zero =>
      simp only [zero_add, pow_one, pow_zero, Module.End.one_apply, toEnd_apply_apply,
        Nat.cast_zero, sub_zero, one_mul]
      have heu : ⁅Eplus i, u⁆ = 0 := hu.2
      rw [leibniz_lie, (hchev i).2.2, hu.1 (coroot i.1.1), heu, lie_zero, add_zero]
    | succ s ih =>
      have hwt : ((toEnd ℂ L V (Eminus i)) ^ (s + 1)) u ∈
          wtSub H V (w - ((s + 1 : ℕ) : ℂ) • (rootSystem H).root i.1) := by
        have hq := qVec_mem_wtSub H b hchev i hu.1 (s + 1)
        have hfac : (((s + 1).factorial : ℂ)) • qVec Eminus i u (s + 1) =
            ((toEnd ℂ L V (Eminus i)) ^ (s + 1)) u := by
          simp [qVec, smul_smul, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
        rw [← hfac]
        exact (wtSub H V _).smul_mem _ hq
      have htwo : ((rootSystem H).root i.1) (coroot i.1.1) = 2 :=
        (rootSystem H).coroot_root_two i.1
      conv_lhs => rw [pow_succ', Module.End.mul_apply, toEnd_apply_apply]
      rw [leibniz_lie, (hchev i).2.2, hwt (coroot i.1.1), ih, lie_smul]
      simp only [pow_succ', Module.End.mul_apply, toEnd_apply_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, htwo, ← add_smul]
      congr 1; push_cast; ring
  simp only [qVec, lie_smul, hpow r, smul_smul, Nat.factorial_succ, Nat.cast_mul]
  congr 1
  have hr1 : ((r : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hcast : ((r + 1 : ℕ) : ℂ) = (r : ℂ) + 1 := by push_cast; ring
  rw [hcast]
  field_simp

omit [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ L V] in
lemma qVec_inner_same_r (hchev : IsChevalleySystem H b Eplus Eminus)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) {w : Module.Dual ℂ H} {u₁ u₂ : V}
    (hu₁ : u₁ ∈ primSub H b Eplus V i w) (_ : u₂ ∈ primSub H b Eplus V i w)
    {m : ℕ} (hm : w (coroot i.1.1) = (m : ℂ)) (r : ℕ) :
    inner ℂ (qVec Eminus i u₁ r) (qVec Eminus i u₂ r) =
      (m.choose r : ℂ) * inner ℂ u₁ u₂ := by
  induction r with
  | zero => simp [qVec]
  | succ r ih =>
    have hlow : qVec Eminus i u₂ (r + 1) =
        (((r + 1 : ℕ) : ℂ)⁻¹) • ⁅Eminus i, qVec Eminus i u₂ r⁆ := by
      rw [qVec_lower, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero r), one_smul]
    rw [hlow, inner_smul_right, ← hform i, qVec_raise H b hchev i hu₁ r, hm, inner_smul_left, ih]
    simp only [map_sub, map_natCast, ← mul_assoc]
    congr 1
    have hr1 : ((r + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
    have hrec : (m.choose (r + 1) : ℂ) * ((r + 1 : ℕ) : ℂ) =
        (m.choose r : ℂ) * ((m : ℂ) - (r : ℂ)) := by
      by_cases hle : r < m
      · have hnat := Nat.choose_succ_right_eq m r
        have hcast : ((m.choose r * (m - r) : ℕ) : ℂ) =
            ((m.choose (r + 1) * (r + 1) : ℕ) : ℂ) := by exact_mod_cast hnat.symm
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (le_of_lt hle)] at hcast
        exact hcast.symm
      · have hgt : m ≤ r := not_lt.mp hle
        rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le hgt), Nat.cast_zero, zero_mul]
        rcases eq_or_lt_of_le hgt with rfl | hlt
        · simp
        · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
    calc ((r + 1 : ℕ) : ℂ)⁻¹ * ((m : ℂ) - (r : ℂ)) * (m.choose r : ℂ)
        = ((m.choose r : ℂ) * ((m : ℂ) - (r : ℂ))) * ((r + 1 : ℕ) : ℂ)⁻¹ := by ring
      _ = (m.choose (r + 1) : ℂ) * ((r + 1 : ℕ) : ℂ) * ((r + 1 : ℕ) : ℂ)⁻¹ := by rw [hrec]
      _ = (m.choose (r + 1) : ℂ) := by rw [mul_assoc, mul_inv_cancel₀ hr1, mul_one]

omit [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ L V] in
lemma qVec_inner_ne_r (hchev : IsChevalleySystem H b Eplus Eminus)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) {w₁ w₂ : Module.Dual ℂ H} {u₁ u₂ : V}
    (hu₁ : u₁ ∈ primSub H b Eplus V i w₁) (hu₂ : u₂ ∈ primSub H b Eplus V i w₂)
    {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) :
    inner ℂ (qVec Eminus i u₁ r₁) (qVec Eminus i u₂ r₂) = 0 := by
  have hlt : ∀ {a d : ℕ} {φ₁ φ₂ : Module.Dual ℂ H} {z₁ z₂ : V},
      z₁ ∈ primSub H b Eplus V i φ₁ → z₂ ∈ primSub H b Eplus V i φ₂ → a < d →
      inner ℂ (qVec Eminus i z₁ a) (qVec Eminus i z₂ d) = 0 := by
    intro a
    induction a with
    | zero =>
      intro d φ₁ φ₂ z₁ z₂ hz₁ _ hd
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd) with ⟨s, rfl⟩
      have hlow : qVec Eminus i z₂ (s + 1) =
          (((s + 1 : ℕ) : ℂ)⁻¹) • ⁅Eminus i, qVec Eminus i z₂ s⁆ := by
        rw [qVec_lower, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero s), one_smul]
      have hez : ⁅Eplus i, z₁⁆ = 0 := hz₁.2
      rw [qVec_zero, hlow, inner_smul_right, ← hform i, hez, inner_zero_left, mul_zero]
    | succ a ih =>
      intro d φ₁ φ₂ z₁ z₂ hz₁ hz₂ hd
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_trans (Nat.zero_lt_succ a) hd)) with
        ⟨s, rfl⟩
      have has : a < s := Nat.lt_of_succ_lt_succ hd
      have hlow : qVec Eminus i z₂ (s + 1) =
          (((s + 1 : ℕ) : ℂ)⁻¹) • ⁅Eminus i, qVec Eminus i z₂ s⁆ := by
        rw [qVec_lower, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero s), one_smul]
      rw [hlow, inner_smul_right, ← hform i, qVec_raise H b hchev i hz₁ a, inner_smul_left,
        ih hz₁ hz₂ has, mul_zero, mul_zero]
  rcases lt_or_gt_of_ne hne with h1 | h2
  · exact hlt hu₁ hu₂ h1
  · rw [← inner_conj_symm, hlt hu₂ hu₁ h2, map_zero]

lemma prim_kappa_nonneg (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) {w : Module.Dual ℂ H} (hw : w ∈ omegaFinset H V)
    {u : V} (hu : u ∈ primSub H b Eplus V i w) (hu0 : u ≠ 0) :
    0 ≤ kappa H b i₀ Λ w i.1 := by
  have h1 : inner ℂ (qVec Eminus i u 1) (qVec Eminus i u 1) =
      (kappa H b i₀ Λ w i.1 : ℂ) * inner ℂ u u := by
    have hlow : qVec Eminus i u 1 = ⁅Eminus i, u⁆ := by simp [qVec]
    have hstep : inner ℂ (qVec Eminus i u 1) (qVec Eminus i u 1) =
        inner ℂ ⁅Eminus i, u⁆ (qVec Eminus i u 1) := by
      conv_lhs => arg 2; rw [hlow]
    rw [hstep, ← inner_conj_symm, ← hform i, inner_conj_symm,
      qVec_raise H b hchev i hu 0, Nat.cast_zero, sub_zero, qVec_zero, inner_smul_right]
    have hk : w (coroot i.1.1) = (kappa H b i₀ Λ w i.1 : ℂ) :=
      (kappa_cast_eq H b hchev hhw hw i.1).symm
    rw [hk]
  have hnn : 0 ≤ (inner ℂ (qVec Eminus i u 1) (qVec Eminus i u 1)).re := by
    rw [inner_self_eq_norm_sq_to_K]; exact_mod_cast sq_nonneg ‖qVec Eminus i u 1‖
  have hpos : 0 < (inner ℂ u u).re := by
    rw [inner_self_eq_norm_sq_to_K]
    exact_mod_cast sq_pos_of_pos (norm_pos_iff.mpr hu0)
  rw [h1] at hnn
  have hre : ((kappa H b i₀ Λ w i.1 : ℂ) * inner ℂ u u).re =
      (kappa H b i₀ Λ w i.1 : ℝ) * (inner ℂ u u).re := by
    simp
  rw [hre] at hnn
  have : (0 : ℝ) ≤ (kappa H b i₀ Λ w i.1 : ℝ) := nonneg_of_mul_nonneg_left hnn hpos
  exact_mod_cast this

omit [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ L V] in
lemma qVec_eq_zero_of_gt (hchev : IsChevalleySystem H b Eplus Eminus)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) {w : Module.Dual ℂ H} {u : V} (hu : u ∈ primSub H b Eplus V i w)
    {m : ℕ} (hm : w (coroot i.1.1) = (m : ℂ)) {r : ℕ} (hr : m < r) :
    qVec Eminus i u r = 0 := by
  have hin := qVec_inner_same_r H b hchev hform i hu hu hm r
  rw [Nat.choose_eq_zero_of_lt hr, Nat.cast_zero, zero_mul] at hin
  exact inner_self_eq_zero.mp hin

lemma qVec_inner_general (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) {w₁ w₂ : Module.Dual ℂ H}
    (hw₁ : w₁ ∈ omegaFinset H V) (hw₂ : w₂ ∈ omegaFinset H V)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ primSub H b Eplus V i w₁) (hu₂ : u₂ ∈ primSub H b Eplus V i w₂)
    (r₁ r₂ : ℕ) :
    letI := Classical.decEq (Module.Dual ℂ H)
    inner ℂ (qVec Eminus i u₁ r₁) (qVec Eminus i u₂ r₂) =
      if w₁ = w₂ ∧ r₁ = r₂ then
        (((kappa H b i₀ Λ w₁ i.1).toNat.choose r₁ : ℕ) : ℂ) * inner ℂ u₁ u₂
      else 0 := by
  classical
  by_cases hr : r₁ = r₂
  · subst hr
    by_cases hw : w₁ = w₂
    · subst hw
      rw [if_pos ⟨rfl, rfl⟩]
      by_cases hu10 : u₁ = 0
      · simp [hu10, qVec]
      · have hnn := prim_kappa_nonneg H b hchev hhw hform i hw₁ hu₁ hu10
        have hm : w₁ (coroot i.1.1) = ((kappa H b i₀ Λ w₁ i.1).toNat : ℂ) := by
          change w₁ ((rootSystem H).coroot i.1) = _
          rw [← kappa_cast_eq H b hchev hhw hw₁ i.1]
          exact_mod_cast (Int.toNat_of_nonneg hnn).symm
        exact qVec_inner_same_r H b hchev hform i hu₁ hu₂ hm r₁
    · rw [if_neg (fun h => hw h.1)]
      have hne : w₁ - (r₁ : ℂ) • (rootSystem H).root i.1 ≠
          w₂ - (r₁ : ℂ) • (rootSystem H).root i.1 := fun h => hw (sub_left_inj.mp h)
      have hm1 := qVec_mem_wtSub H b hchev i hu₁.1 r₁
      have hm2 := qVec_mem_wtSub H b hchev i hu₂.1 r₁
      by_cases h10 : qVec Eminus i u₁ r₁ = 0
      · simp [h10]
      · by_cases h20 : qVec Eminus i u₂ r₁ = 0
        · simp [h20]
        · exact wtSub_orthogonal H b hchev hhw hform
            ((mem_omegaFinset H).mpr ⟨_, hm1, h10⟩)
            ((mem_omegaFinset H).mpr ⟨_, hm2, h20⟩) hne hm1 hm2
  · rw [if_neg (fun h => hr h.2)]
    exact qVec_inner_ne_r H b hchev hform i hu₁ hu₂ hr

/-- Index set of primitive orthonormal basis vectors across all weights in `Ω`. -/
noncomputable def PrimIdx (Eplus : b.support → L) (V : Type v) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    (i : b.support) : Type u :=
  Σ w : (omegaFinset H V), Fin (Module.finrank ℂ (primSub H b Eplus V i w.1))

noncomputable instance instFintypePrimIdx (i : b.support) :
    Fintype (PrimIdx H b Eplus V i) := by
  unfold PrimIdx; infer_instance

noncomputable def primVec (i : b.support) (p : PrimIdx H b Eplus V i) : V :=
  ((stdOrthonormalBasis ℂ (primSub H b Eplus V i p.1.1)) p.2).1

noncomputable def primDeg (i₀ : b.support) (Λ : Module.Dual ℂ H) (i : b.support)
    (p : PrimIdx H b Eplus V i) : ℕ :=
  (kappa H b i₀ Λ p.1.1 i.1).toNat

omit [LieModule.IsIrreducible ℂ L V] in
lemma primVec_mem (i : b.support) (p : PrimIdx H b Eplus V i) :
    primVec H b i p ∈ primSub H b Eplus V i p.1.1 :=
  ((stdOrthonormalBasis ℂ (primSub H b Eplus V i p.1.1)) p.2).2

omit [LieModule.IsIrreducible ℂ L V] in
lemma primVec_ne_zero (i : b.support) (p : PrimIdx H b Eplus V i) :
    primVec H b i p ≠ 0 := by
  have hn : ‖primVec H b i p‖ = 1 :=
    (stdOrthonormalBasis ℂ (primSub H b Eplus V i p.1.1)).orthonormal.1 p.2
  exact norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)

lemma primDeg_spec (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) (p : PrimIdx H b Eplus V i) :
    (primDeg H b i₀ Λ i p : ℤ) = kappa H b i₀ Λ p.1.1 i.1 :=
  Int.toNat_of_nonneg
    (prim_kappa_nonneg H b hchev hhw hform i p.1.2 (primVec_mem H b i p) (primVec_ne_zero H b i p))

lemma primDeg_coroot (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) (p : PrimIdx H b Eplus V i) :
    p.1.1 (coroot i.1.1) = (primDeg H b i₀ Λ i p : ℂ) := by
  change p.1.1 ((rootSystem H).coroot i.1) = _
  rw [← kappa_cast_eq H b hchev hhw p.1.2 i.1]
  exact_mod_cast (primDeg_spec H b hchev hhw hform i p).symm

lemma qVec_prim_inner (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) (p₁ p₂ : PrimIdx H b Eplus V i) (r₁ r₂ : ℕ) :
    letI := Classical.decEq (PrimIdx H b Eplus V i)
    inner ℂ (qVec Eminus i (primVec H b i p₁) r₁) (qVec Eminus i (primVec H b i p₂) r₂) =
      if p₁ = p₂ ∧ r₁ = r₂ then ((primDeg H b i₀ Λ i p₁).choose r₁ : ℂ) else 0 := by
  classical
  rw [qVec_inner_general H b hchev hhw hform i p₁.1.2 p₂.1.2
    (primVec_mem H b i p₁) (primVec_mem H b i p₂) r₁ r₂]
  rcases p₁ with ⟨w₁, a₁⟩
  rcases p₂ with ⟨w₂, a₂⟩
  by_cases hw : w₁ = w₂
  · subst hw
    by_cases hr : r₁ = r₂
    · subst hr
      have hon := (stdOrthonormalBasis ℂ (primSub H b Eplus V i w₁.1)).orthonormal
      by_cases ha : a₁ = a₂
      · subst ha
        have h1 : ‖primVec H b i ⟨w₁, a₁⟩‖ = 1 := hon.1 a₁
        rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
        rw [inner_self_eq_norm_sq_to_K, h1]; simp [primDeg]
      · have h0 : inner ℂ (primVec H b i ⟨w₁, a₁⟩) (primVec H b i ⟨w₁, a₂⟩) = 0 := hon.2 ha
        have hne_p : ¬ ((⟨w₁, a₁⟩ : PrimIdx H b Eplus V i) = ⟨w₁, a₂⟩ ∧ r₁ = r₁) :=
          fun h => ha (eq_of_heq (Sigma.mk.inj h.1).2)
        rw [if_pos ⟨rfl, rfl⟩, h0, mul_zero]
        split_ifs with hp
        · exact absurd hp hne_p
        · rfl
    · simp [hr]
  · have hw' : ¬ (w₁.1 = w₂.1 ∧ r₁ = r₂) := fun h => hw (Subtype.ext h.1)
    have hne_p : ¬ ((⟨w₁, a₁⟩ : PrimIdx H b Eplus V i) = ⟨w₂, a₂⟩ ∧ r₁ = r₂) :=
      fun h => hw (Sigma.mk.inj h.1).1
    rw [if_neg hw']
    split_ifs with hp
    · exact absurd hp hne_p
    · rfl

lemma qVec_prim_ne_zero (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) (p : PrimIdx H b Eplus V i) {r : ℕ} (hr : r ≤ primDeg H b i₀ Λ i p) :
    qVec Eminus i (primVec H b i p) r ≠ 0 := fun h0 => by
  have := qVec_prim_inner H b hchev hhw hform i p p r r
  rw [if_pos ⟨rfl, rfl⟩, h0, inner_zero_left] at this
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hr)) this.symm

/-- Every vector `y ∈ V` expands uniquely in the orthogonal `𝔰𝔩₂^{(i)}` basis `qVec p r`. -/
noncomputable def sl2Coeff (i₀ : b.support) (Λ : Module.Dual ℂ H) (i : b.support)
    (p : PrimIdx H b Eplus V i) (r : ℕ) (y : V) : ℂ :=
  (((primDeg H b i₀ Λ i p).choose r : ℂ)⁻¹) *
    inner ℂ (qVec Eminus i (primVec H b (Eplus := Eplus) i p) r) y

lemma sum_sl2_decomp (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) (y : V) :
    ∑ p : PrimIdx H b Eplus V i,
      ∑ r ∈ Finset.range (primDeg H b i₀ Λ i p + 1),
        sl2Coeff H b (Eminus := Eminus) i₀ Λ i p r y • qVec Eminus i (primVec H b i p) r = y := by
  classical
  let W : Submodule ℂ V := Submodule.span ℂ
    {z : V | ∃ (p : PrimIdx H b Eplus V i) (r : ℕ),
      r ≤ primDeg H b i₀ Λ i p ∧ z = qVec Eminus i (primVec H b i p) r}
  have hqW : ∀ (p : PrimIdx H b Eplus V i) (r : ℕ),
      qVec Eminus i (primVec H b i p) r ∈ W := by
    intro p r
    by_cases hr : r ≤ primDeg H b i₀ Λ i p
    · exact Submodule.subset_span ⟨p, r, hr, rfl⟩
    · rw [qVec_eq_zero_of_gt H b hchev hform i (primVec_mem H b i p)
        (primDeg_coroot H b hchev hhw hform i p) (lt_of_not_ge hr)]
      exact W.zero_mem
  have hEmW : ∀ z ∈ W, ⁅Eminus i, z⁆ ∈ W := fun z hz =>
    Submodule.span_induction
      (fun _ ⟨p, r, _, heq⟩ => by rw [heq, qVec_lower]; exact W.smul_mem _ (hqW p (r + 1)))
      (by simp) (fun _ _ _ _ h1 h2 => by rw [lie_add]; exact W.add_mem h1 h2)
      (fun c _ _ h1 => by rw [lie_smul]; exact W.smul_mem c h1) hz
  have hprojW : ∀ (w : Module.Dual ℂ H), ∀ z ∈ W, wtProj H w z ∈ W := fun w z hz =>
    Submodule.span_induction
      (fun _ ⟨p, r, _, heq⟩ => by
        rw [heq]
        have hm := qVec_mem_wtSub H b hchev i (primVec_mem H b i p).1 r
        by_cases he : w = p.1.1 - (r : ℂ) • (rootSystem H).root i.1
        · rw [he, wtProj_of_mem H hm]; exact hqW p r
        · rw [wtProj_of_mem_ne H b hchev hhw hform he hm]; exact W.zero_mem)
      (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add]; exact W.add_mem h1 h2)
      (fun c _ _ h1 => by rw [map_smul]; exact W.smul_mem c h1) hz
  have hW_top : W = ⊤ := by
    by_contra hne
    have horth_ne : Wᗮ ≠ ⊥ := fun hb => hne (by
      have := Submodule.orthogonal_orthogonal W
      rw [hb, Submodule.bot_orthogonal_eq_top] at this
      exact this.symm)
    rcases (Submodule.ne_bot_iff _).mp horth_ne with ⟨z, hz, hz0⟩
    have hex_wt : ∃ k : ℕ, ∃ w ∈ omegaFinset H V, wtCoord H b Λ w i = k ∧
        ∃ u ∈ wtSub H V w, u ∈ Wᗮ ∧ u ≠ 0 := by
      have : ∃ w ∈ omegaFinset H V, wtProj H w z ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hz0 (by rw [← sum_wtProj H b hchev hhw hform z]; exact Finset.sum_eq_zero hall)
      rcases this with ⟨w, hw, hwz⟩
      refine ⟨wtCoord H b Λ w i, w, hw, rfl, wtProj H w z, wtProj_mem H w z, ?_, hwz⟩
      exact (Submodule.mem_orthogonal W _).mpr fun q hq => by
        rw [← wtProj_selfAdjoint H w q z]
        exact (Submodule.mem_orthogonal W z).mp hz _ (hprojW w q hq)
    let k₀ := Nat.find hex_wt
    rcases Nat.find_spec hex_wt with ⟨w, hw, hwk, u, hu_wt, hu_orth, hu0⟩
    have heu_orth : ⁅Eplus i, u⁆ ∈ Wᗮ :=
      (Submodule.mem_orthogonal W _).mpr fun q hq => by
        rw [← inner_conj_symm, hform i u q, inner_conj_symm]
        exact (Submodule.mem_orthogonal W u).mp hu_orth _ (hEmW q hq)
    have heu_wt : ⁅Eplus i, u⁆ ∈ wtSub H V (w + (rootSystem H).root i.1) :=
      lie_Eplus_mem_wtSub H b hchev i hu_wt
    have heu0 : ⁅Eplus i, u⁆ = 0 := by
      by_contra hne'
      have hw' : w + (rootSystem H).root i.1 ∈ omegaFinset H V :=
        (mem_omegaFinset H).mpr ⟨_, heu_wt, hne'⟩
      have hcoord_add : wtCoord H b Λ w i = wtCoord H b Λ (w + (rootSystem H).root i.1) i + 1 := by
        have h1 := wtCoord_spec H b hchev hhw hw
        have h2 := wtCoord_spec H b hchev hhw hw'
        let c' : b.support → ℕ := fun j =>
          wtCoord H b Λ (w + (rootSystem H).root i.1) j + if j = i then 1 else 0
        have heq : w = Λ - ∑ j : b.support, (c' j : ℂ) • (rootSystem H).root j.1 := by
          have : w = (w + (rootSystem H).root i.1) - (rootSystem H).root i.1 := by abel
          conv_lhs => rw [this, h2]
          simp only [c', Nat.cast_add, add_smul, Finset.sum_add_distrib]
          simp [sub_sub]
        have hc := congr_fun (wtCoord_eq_of_eq H b heq) i
        simpa [c'] using hc
      have hlt : wtCoord H b Λ (w + (rootSystem H).root i.1) i < k₀ := by omega
      exact Nat.find_min hex_wt hlt ⟨w + (rootSystem H).root i.1, hw', rfl,
        ⁅Eplus i, u⁆, heu_wt, heu_orth, hne'⟩
    have hu_prim : u ∈ primSub H b Eplus V i w := ⟨hu_wt, heu0⟩
    have hu_W : u ∈ W := by
      let onb := stdOrthonormalBasis ℂ (primSub H b Eplus V i w)
      have hrep := onb.sum_repr ⟨u, hu_prim⟩
      have hval := congr_arg Subtype.val hrep
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hval
      rw [← hval]
      refine Submodule.sum_mem W fun a _ => W.smul_mem _ ?_
      have : (onb a).1 = qVec Eminus i (primVec H b (Eplus := Eplus) i ⟨⟨w, hw⟩, a⟩) 0 := by
        simp [qVec, primVec, onb]
      rw [this]
      exact hqW ⟨⟨w, hw⟩, a⟩ 0
    exact hu0 (inner_self_eq_zero.mp ((Submodule.mem_orthogonal W u).mp hu_orth u hu_W))
  -- Since `y - sum` is orthogonal to every generator `qVec p r` of `W = ⊤`, it is zero.
  set s := ∑ p : PrimIdx H b Eplus V i,
    ∑ r ∈ Finset.range (primDeg H b i₀ Λ i p + 1),
      sl2Coeff H b (Eminus := Eminus) i₀ Λ i p r y • qVec Eminus i (primVec H b i p) r
  have horth : ∀ (p₀ : PrimIdx H b Eplus V i) (r₀ : ℕ),
      r₀ ≤ primDeg H b i₀ Λ i p₀ →
      inner ℂ (qVec Eminus i (primVec H b i p₀) r₀) s =
        inner ℂ (qVec Eminus i (primVec H b i p₀) r₀) y := by
    intro p₀ r₀ hr₀
    simp only [s, inner_sum, inner_smul_right, qVec_prim_inner H b hchev hhw hform i]
    rw [Finset.sum_eq_single p₀]
    · rw [Finset.sum_eq_single r₀]
      · simp only [and_self, ↓reduceIte, sl2Coeff]
        have hch : ((primDeg H b i₀ Λ i p₀).choose r₀ : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hr₀))
        rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hch, one_mul]
      · intro r _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr₀)) h
    · intro p _ hne
      exact Finset.sum_eq_zero fun r _ => by simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ p₀) h
  have hmem_orth : s - y ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    refine Submodule.span_induction (fun _ ⟨p₀, r₀, hr₀, heq⟩ => ?_) (by simp)
      (fun _ _ _ _ h1 h2 => by rw [inner_add_left, h1, h2, add_zero])
      (fun c _ _ h1 => by rw [inner_smul_left, h1, mul_zero]) hz
    rw [heq, inner_sub_right, horth p₀ r₀ hr₀, sub_self]
  rw [hW_top, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hmem_orth
  exact sub_eq_zero.mp hmem_orth

/-- Embedding `sl2Emb i p : Tens m →ₗ[ℂ] V` mapping `basisQ m r ↦ qVec p r`. -/
noncomputable def sl2Emb (i₀ : b.support) (Λ : Module.Dual ℂ H) (i : b.support)
    (p : PrimIdx H b Eplus V i) : Tens (primDeg H b i₀ Λ i p) →ₗ[ℂ] V where
  toFun f := ∑ r : Fin (primDeg H b i₀ Λ i p + 1),
    f (canonIdx (primDeg H b i₀ Λ i p) r) • qVec Eminus i (primVec H b i p) r.1
  map_add' f₁ f₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum, smul_smul]

omit [LieModule.IsIrreducible ℂ L V] in
lemma sl2Emb_basisQ (i : b.support) (p : PrimIdx H b Eplus V i) {r : ℕ}
    (hr : r ≤ primDeg H b i₀ Λ i p) :
    sl2Emb H b (Eminus := Eminus) i₀ Λ i p (basisQ (primDeg H b i₀ Λ i p) r) =
      qVec Eminus i (primVec H b i p) r := by
  let r' : Fin (primDeg H b i₀ Λ i p + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
  change ∑ s : Fin (primDeg H b i₀ Λ i p + 1),
    basisQ (primDeg H b i₀ Λ i p) r'.1 (canonIdx (primDeg H b i₀ Λ i p) s) •
      qVec Eminus i (primVec H b i p) s.1 = _
  simp_rw [basisQ_canonIdx, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_eq_single r' (fun s _ hs => if_neg hs) (fun h => absurd (Finset.mem_univ r') h), if_pos rfl]

omit [LieModule.IsIrreducible ℂ L V] in
lemma sl2Emb_comp_tensAct (i : b.support) (p : PrimIdx H b Eplus V i)
    (g₁ g₂ : Matrix (Fin 2) (Fin 2) ℂ) {r : ℕ} (_hr : r ≤ primDeg H b i₀ Λ i p) :
    let m := primDeg H b i₀ Λ i p
    sl2Emb H b (Eminus := Eminus) i₀ Λ i p (tensAct m (g₁ * g₂) (basisQ m r)) =
      ∑ s : Fin (m + 1),
        (tensAct m g₂ (basisQ m r) (canonIdx m s)) •
          sl2Emb H b (Eminus := Eminus) i₀ Λ i p (tensAct m g₁ (basisQ m s.1)) := by
  intro m
  rw [tensAct_mul, Module.End.mul_apply]
  conv_lhs => rw [tensAct_sym m g₂ r]
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [map_smul, map_smul]

lemma nilExp_Eminus_qVec (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) (p : PrimIdx H b Eplus V i) (s : ℂ) {r : ℕ}
    (hr : r ≤ primDeg H b i₀ Λ i p) :
    let N := Module.finrank ℂ V + 1
    let m := primDeg H b i₀ Λ i p
    nilExp N (s • toEnd ℂ L V (Eminus i)) (qVec Eminus i (primVec H b i p) r) =
      sl2Emb H b (Eminus := Eminus) i₀ Λ i p (tensAct m !![(1 : ℂ), 0; s, 1] (basisQ m r)) := by
  intro N m
  have hpow : ∀ d : ℕ, ((toEnd ℂ L V (Eminus i)) ^ d) (qVec Eminus i (primVec H b i p) r) =
      (((r + d).choose r * d.factorial : ℕ) : ℂ) • qVec Eminus i (primVec H b i p) (r + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, toEnd_apply_apply, qVec_lower, smul_smul]
      congr 1
      have hch : (r + d + 1).choose r * (d + 1).factorial =
          (r + d).choose r * d.factorial * (r + d + 1) := by
        have hd1 : (r + (d + 1)).choose r * (r.factorial * (d + 1).factorial) =
            (r + (d + 1)).factorial := by
          have := Nat.add_choose_mul_factorial_mul_factorial (d + 1) r
          rw [add_comm] at this; linarith
        have hd2 : (r + d).choose r * (r.factorial * d.factorial) = (r + d).factorial := by
          have := Nat.add_choose_mul_factorial_mul_factorial d r
          rw [add_comm] at this; linarith
        have hmul : (r + d + 1).choose r * (d + 1).factorial * r.factorial =
            (r + d).choose r * d.factorial * (r + d + 1) * r.factorial := by
          calc (r + d + 1).choose r * (d + 1).factorial * r.factorial
              = (r + (d + 1)).choose r * (r.factorial * (d + 1).factorial) := by ring
            _ = (r + d + 1).factorial := hd1
            _ = (r + d + 1) * (r + d).factorial := Nat.factorial_succ (r + d)
            _ = (r + d + 1) * ((r + d).choose r * (r.factorial * d.factorial)) := by rw [hd2]
            _ = (r + d).choose r * d.factorial * (r + d + 1) * r.factorial := by ring
        exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos r) hmul
      exact_mod_cast hch.symm
  have hterm : ∀ d : ℕ,
      ((d.factorial : ℂ)⁻¹) • (((s • toEnd ℂ L V (Eminus i)) ^ d)
        (qVec Eminus i (primVec H b i p) r)) =
      (((r + d).choose r : ℂ) * s ^ d) • qVec Eminus i (primVec H b i p) (r + d) := by
    intro d
    rw [smul_pow, LinearMap.smul_apply, hpow d, smul_smul, smul_smul, Nat.cast_mul]
    congr 1
    have hdf : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    field_simp
  have hm_lt_N : m - r < N := by
    by_cases hmr : m - r < N
    · exact hmr
    · exfalso
      have hge : N ≤ m - r := not_lt.mp hmr
      have h0 : ((toEnd ℂ L V (Eminus i)) ^ N) (qVec Eminus i (primVec H b i p) r) = 0 := by
        rw [(toEnd_chevalley_pow_zero H b hchev hhw hform i).2]; rfl
      rw [hpow N] at h0
      have hne := qVec_prim_ne_zero H b hchev hhw hform i p (r := r + N) (by omega)
      have hc0 : (((r + N).choose r * N.factorial : ℕ) : ℂ) = 0 :=
        (smul_eq_zero.mp h0).resolve_right hne
      exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero
        (Nat.ne_of_gt (Nat.choose_pos (by omega))) (Nat.factorial_ne_zero N)) hc0
  rw [nilExp, LinearMap.sum_apply]
  simp_rw [LinearMap.smul_apply, hterm]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hm_lt_N)) (fun d _ hd => by
    have hgt : m < r + d := by rw [Finset.mem_range] at hd; omega
    rw [qVec_eq_zero_of_gt H b hchev hform i (primVec_mem H b i p)
      (primDeg_coroot H b hchev hhw hform i p) hgt, smul_zero])]
  rw [tensAct_lower, map_sum]
  simp_rw [map_smul]
  have hflt : (∑ k ∈ Finset.range (m + 1),
      (if r ≤ k then (k.choose r : ℂ) * s ^ (k - r) else 0) •
        sl2Emb H b (Eminus := Eminus) i₀ Λ i p (basisQ m k)) =
      ∑ k ∈ (Finset.range (m + 1)).filter (fun k => r ≤ k),
        (if r ≤ k then (k.choose r : ℂ) * s ^ (k - r) else 0) •
          sl2Emb H b (Eminus := Eminus) i₀ Λ i p (basisQ m k) := by
    symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnf => by
      have : ¬ r ≤ k := fun h => hnf (Finset.mem_filter.mpr ⟨hk, h⟩)
      simp [this]
  rw [hflt]
  refine Finset.sum_bij (fun d _ => r + d)
    (fun d hd => Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega), Nat.le_add_right r d⟩)
    (fun _ _ _ _ h => Nat.add_left_cancel h)
    (fun k hk => by
      obtain ⟨hkm, hrk⟩ := Finset.mem_filter.mp hk
      exact ⟨k - r, Finset.mem_range.mpr (by have := Finset.mem_range.mp hkm; omega),
        Nat.add_sub_of_le hrk⟩)
    (fun d hd => by
      have hle : r + d ≤ m := by have := Finset.mem_range.mp hd; omega
      have hsb := sl2Emb_basisQ H b (Eplus := Eplus) (Eminus := Eminus)
        (i₀ := i₀) (Λ := Λ) i p hle
      change _ = (if r ≤ r + d then (((r + d).choose r : ℂ) * s ^ (r + d - r)) else 0) •
        sl2Emb H b (Eminus := Eminus) i₀ Λ i p (basisQ (primDeg H b i₀ Λ i p) (r + d))
      rw [hsb, if_pos (Nat.le_add_right r d), Nat.add_sub_cancel_left])

lemma nilExp_Eplus_qVec (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) (p : PrimIdx H b Eplus V i) (s : ℂ) {r : ℕ}
    (hr : r ≤ primDeg H b i₀ Λ i p) :
    let N := Module.finrank ℂ V + 1
    let m := primDeg H b i₀ Λ i p
    nilExp N (s • toEnd ℂ L V (Eplus i)) (qVec Eminus i (primVec H b i p) r) =
      sl2Emb H b (Eminus := Eminus) i₀ Λ i p (tensAct m !![(1 : ℂ), s; 0, 1] (basisQ m r)) := by
  intro N m
  have hmc : p.1.1 (coroot i.1.1) = (m : ℂ) := primDeg_coroot H b hchev hhw hform i p
  have hpow : ∀ d : ℕ,
      ((toEnd ℂ L V (Eplus i)) ^ d) (qVec Eminus i (primVec H b i p) r) =
        if d ≤ r then
          (((m - (r - d)).choose d * d.factorial : ℕ) : ℂ) •
            qVec Eminus i (primVec H b i p) (r - d)
        else 0 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      by_cases hdr : d + 1 ≤ r
      · rw [if_pos (by omega), if_pos hdr, map_smul, toEnd_apply_apply]
        have hsub : r - d = (r - (d + 1)) + 1 := by omega
        rw [hsub, qVec_raise H b hchev i (primVec_mem H b i p) (r - (d + 1)), hmc, smul_smul]
        congr 1
        set k := r - (d + 1)
        have hkm : k + d < m := by omega
        have hnat : (m - k).choose (d + 1) * (d + 1).factorial =
            (m - (k + 1)).choose d * d.factorial * (m - k) := by
          have h1 : (m - k).choose (d + 1) * (d + 1) = (m - k) * (m - k - 1).choose d := by
            have := Nat.add_one_mul_choose_eq (m - k - 1) d
            have hmk : m - k - 1 + 1 = m - k := by omega
            rw [hmk] at this
            linarith
          have hmk1 : m - (k + 1) = m - k - 1 := by omega
          rw [hmk1, Nat.factorial_succ]
          calc (m - k).choose (d + 1) * ((d + 1) * d.factorial)
              = ((m - k).choose (d + 1) * (d + 1)) * d.factorial := by ring
            _ = ((m - k) * (m - k - 1).choose d) * d.factorial := by rw [h1]
            _ = (m - k - 1).choose d * d.factorial * (m - k) := by ring
        have hcast : (((m - k).choose (d + 1) * (d + 1).factorial : ℕ) : ℂ) =
            (((m - (k + 1)).choose d * d.factorial : ℕ) : ℂ) * ((m : ℂ) - (k : ℂ)) := by
          rw [← Nat.cast_sub (show k ≤ m by omega), ← Nat.cast_mul]
          exact_mod_cast hnat
        exact hcast.symm
      · rw [if_neg hdr]
        by_cases hd : d ≤ r
        · have hdr_eq : r - d = 0 := by omega
          have he0 : ⁅Eplus i, primVec H b i p⁆ = 0 := (primVec_mem H b i p).2
          rw [if_pos hd, hdr_eq, qVec_zero, map_smul, toEnd_apply_apply, he0, smul_zero]
        · rw [if_neg hd, map_zero]
  have hr_lt_N : r < N := by
    by_contra hnr
    have hge : N ≤ r := not_lt.mp hnr
    have h0 : ((toEnd ℂ L V (Eplus i)) ^ N) (qVec Eminus i (primVec H b i p) r) = 0 := by
      rw [(toEnd_chevalley_pow_zero H b hchev hhw hform i).1]; rfl
    rw [hpow N, if_pos hge] at h0
    have hne := qVec_prim_ne_zero H b hchev hhw hform i p (r := r - N) (by omega)
    have hc0 := (smul_eq_zero.mp h0).resolve_right hne
    exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero
      (Nat.ne_of_gt (Nat.choose_pos (by omega))) (Nat.factorial_ne_zero N)) hc0
  rw [nilExp, LinearMap.sum_apply]
  simp_rw [LinearMap.smul_apply, smul_pow, LinearMap.smul_apply, hpow]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hr_lt_N)) (fun d _ hd => by
    have hgt : ¬ d ≤ r := by rw [Finset.mem_range] at hd; omega
    simp [hgt])]
  rw [tensAct_upper, map_sum]
  simp_rw [map_smul]
  have hflt : (∑ k ∈ Finset.range (m + 1),
      (if k ≤ r then ((m - k).choose (r - k) : ℂ) * s ^ (r - k) else 0) •
        sl2Emb H b (Eminus := Eminus) i₀ Λ i p (basisQ m k)) =
      ∑ k ∈ (Finset.range (m + 1)).filter (fun k => k ≤ r),
        (if k ≤ r then ((m - k).choose (r - k) : ℂ) * s ^ (r - k) else 0) •
          sl2Emb H b (Eminus := Eminus) i₀ Λ i p (basisQ m k) := by
    symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnf => by
      have : ¬ k ≤ r := fun h => hnf (Finset.mem_filter.mpr ⟨hk, h⟩)
      simp [this]
  rw [hflt]
  refine Finset.sum_bij (fun d _ => r - d)
    (fun d _ => Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), Nat.sub_le r d⟩)
    (fun d₁ hd₁ d₂ hd₂ h => by
      have h1 := Finset.mem_range.mp hd₁
      have h2 := Finset.mem_range.mp hd₂
      omega)
    (fun k hk => by
      have hkr := (Finset.mem_filter.mp hk).2
      exact ⟨r - k, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun d hd => by
      have hdr : d ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hdf : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      have hsub : r - (r - d) = d := by omega
      rw [if_pos hdr, if_pos (Nat.sub_le r d), hsub, sl2Emb_basisQ H b i p (by omega),
        smul_smul, smul_smul, Nat.cast_mul]
      congr 1; field_simp)

/-- Weyl reflection operator `g_i(c) = exp(c⁻¹ E_i⁻) exp(-c E_i⁺) exp(c⁻¹ E_i⁻)` for `c ≠ 0`. -/
noncomputable def weylOp {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
    {b : (rootSystem H).Base} {Eplus Eminus : b.support → L}
    (i : b.support) (c : ℂ) : Module.End ℂ V :=
  let N := Module.finrank ℂ V + 1
  nilExp N (c⁻¹ • toEnd ℂ L V (Eminus i)) *
    nilExp N ((-c) • toEnd ℂ L V (Eplus i)) *
    nilExp N (c⁻¹ • toEnd ℂ L V (Eminus i))

lemma weylOp_qVec (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) (p : PrimIdx H b Eplus V i) {c : ℂ} (hc : c ≠ 0)
    {r : ℕ} (hr : r ≤ primDeg H b i₀ Λ i p) :
    let m := primDeg H b i₀ Λ i p
    weylOp (Eplus := Eplus) (Eminus := Eminus) i c (qVec Eminus i (primVec H b i p) r) =
      ((-1 : ℂ) ^ r * c ^ (-((m : ℤ) - 2 * (r : ℤ)))) •
        qVec Eminus i (primVec H b i p) (m - r) := by
  intro m
  let gL : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; c⁻¹, 1]
  let gU : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), -c; 0, 1]
  have h1 : nilExp (Module.finrank ℂ V + 1) (c⁻¹ • toEnd ℂ L V (Eminus i))
      (qVec Eminus i (primVec H b i p) r) =
      sl2Emb H b (Eminus := Eminus) i₀ Λ i p (tensAct m gL (basisQ m r)) :=
    nilExp_Eminus_qVec H b hchev hhw hform i p c⁻¹ hr
  have h2 : ∀ s : Fin (m + 1),
      nilExp (Module.finrank ℂ V + 1) ((-c) • toEnd ℂ L V (Eplus i))
        (qVec Eminus i (primVec H b i p) s.1) =
      sl2Emb H b (Eminus := Eminus) i₀ Λ i p (tensAct m gU (basisQ m s.1)) :=
    fun s => nilExp_Eplus_qVec H b hchev hhw hform i p (-c) (Nat.lt_succ_iff.mp s.2)
  have h3 : ∀ s : Fin (m + 1),
      nilExp (Module.finrank ℂ V + 1) (c⁻¹ • toEnd ℂ L V (Eminus i))
        (qVec Eminus i (primVec H b i p) s.1) =
      sl2Emb H b (Eminus := Eminus) i₀ Λ i p (tensAct m gL (basisQ m s.1)) :=
    fun s => nilExp_Eminus_qVec H b hchev hhw hform i p c⁻¹ (Nat.lt_succ_iff.mp s.2)
  have hstep1 :
      (nilExp (Module.finrank ℂ V + 1) ((-c) • toEnd ℂ L V (Eplus i)))
        (sl2Emb H b (Eminus := Eminus) i₀ Λ i p (tensAct m gL (basisQ m r))) =
      sl2Emb H b (Eminus := Eminus) i₀ Λ i p (tensAct m (gU * gL) (basisQ m r)) := by
    rw [sl2Emb_comp_tensAct H b i p gU gL hr]
    change (nilExp _ _) (∑ s : Fin (m + 1), _ • qVec Eminus i (primVec H b i p) s.1) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul, h2 s]
  have hstep2 :
      (nilExp (Module.finrank ℂ V + 1) (c⁻¹ • toEnd ℂ L V (Eminus i)))
        (sl2Emb H b (Eminus := Eminus) i₀ Λ i p (tensAct m (gU * gL) (basisQ m r))) =
      sl2Emb H b (Eminus := Eminus) i₀ Λ i p (tensAct m (gL * (gU * gL)) (basisQ m r)) := by
    rw [sl2Emb_comp_tensAct H b i p gL (gU * gL) hr]
    change (nilExp _ _) (∑ s : Fin (m + 1), _ • qVec Eminus i (primVec H b i p) s.1) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul, h3 s]
  have hmat : gL * (gU * gL) = !![(0 : ℂ), -c; c⁻¹, 0] := by
    ext a d
    fin_cases a <;> fin_cases d <;> simp [gL, gU, Matrix.mul_apply, mul_inv_cancel₀ hc, inv_mul_cancel₀ hc]
  calc weylOp (Eplus := Eplus) (Eminus := Eminus) i c (qVec Eminus i (primVec H b i p) r)
      = nilExp _ (c⁻¹ • toEnd ℂ L V (Eminus i))
          (nilExp _ ((-c) • toEnd ℂ L V (Eplus i))
            (nilExp _ (c⁻¹ • toEnd ℂ L V (Eminus i))
              (qVec Eminus i (primVec H b i p) r))) := rfl
    _ = sl2Emb H b (Eminus := Eminus) i₀ Λ i p (tensAct m (gL * (gU * gL)) (basisQ m r)) := by
        rw [h1, hstep1, hstep2]
    _ = ((-1 : ℂ) ^ r * c ^ (-((m : ℤ) - 2 * (r : ℤ)))) •
          qVec Eminus i (primVec H b i p) (m - r) := by
        rw [hmat, tensAct_weyl m r hr hc, map_smul, sl2Emb_basisQ H b i p (Nat.sub_le m r)]

lemma weylOp_wtProj_norm_sq (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) {c : ℝ} (hc : c ≠ 0) {w : Module.Dual ℂ H} (hw : w ∈ omegaFinset H V)
    (y : V) :
    let sw := (rootSystem H).reflection i.1 w
    (inner ℂ (wtProj H sw (weylOp (Eplus := Eplus) (Eminus := Eminus) i (c : ℂ) y))
      (wtProj H sw (weylOp (Eplus := Eplus) (Eminus := Eminus) i (c : ℂ) y))).re =
    c ^ (-2 * kappa H b i₀ Λ w i.1) *
      (inner ℂ (wtProj H w y) (wtProj H w y)).re := by
  classical
  intro sw
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hwt_refl : ∀ (p : PrimIdx H b Eplus V i) {r : ℕ}, r ≤ primDeg H b i₀ Λ i p →
      let m := primDeg H b i₀ Λ i p
      p.1.1 - ((m - r : ℕ) : ℂ) • (rootSystem H).root i.1 =
        (rootSystem H).reflection i.1 (p.1.1 - (r : ℂ) • (rootSystem H).root i.1) := by
    intro p r hr m
    rw [(rootSystem H).reflection_apply]
    have hcor : (rootSystem H).coroot' i.1 (p.1.1 - (r : ℂ) • (rootSystem H).root i.1) =
        (m : ℂ) - 2 * (r : ℂ) := by
      change (p.1.1 - (r : ℂ) • (rootSystem H).root i.1) (coroot i.1.1) = _
      rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        primDeg_coroot H b hchev hhw hform i p,
        show ((rootSystem H).root i.1) (coroot i.1.1) = 2 from (rootSystem H).coroot_root_two i.1]
      ring
    rw [hcor, Nat.cast_sub hr, sub_smul, sub_smul, mul_smul,
      show (2 : ℂ) • (r : ℂ) • (rootSystem H).root i.1 =
        (r : ℂ) • (rootSystem H).root i.1 + (r : ℂ) • (rootSystem H).root i.1 by rw [two_smul]]
    abel
  have hwt_iff : ∀ (p : PrimIdx H b Eplus V i) {r : ℕ}, r ≤ primDeg H b i₀ Λ i p →
      (p.1.1 - ((primDeg H b i₀ Λ i p - r : ℕ) : ℂ) • (rootSystem H).root i.1 = sw ↔
        p.1.1 - (r : ℂ) • (rootSystem H).root i.1 = w) := by
    intro p r hr
    rw [hwt_refl p hr]
    exact (rootSystem H).reflection i.1 |>.injective.eq_iff
  have hkappa_eq : ∀ (p : PrimIdx H b Eplus V i) {r : ℕ},
      p.1.1 - (r : ℂ) • (rootSystem H).root i.1 = w →
      ((primDeg H b i₀ Λ i p : ℤ) - 2 * (r : ℤ)) = kappa H b i₀ Λ w i.1 := by
    intro p r heq
    apply Int.cast_injective (α := ℂ)
    rw [kappa_cast_eq H b hchev hhw hw i.1, ← heq]
    rw [show (p.1.1 - (r : ℂ) • (rootSystem H).root i.1) ((rootSystem H).coroot i.1) =
        (p.1.1 - (r : ℂ) • (rootSystem H).root i.1) (coroot i.1.1) from rfl]
    rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      primDeg_coroot H b hchev hhw hform i p,
      show ((rootSystem H).root i.1) (coroot i.1.1) = 2 from (rootSystem H).coroot_root_two i.1]
    push_cast; ring
  have hy := (sum_sl2_decomp H b hchev hhw hform i y).symm
  have hproj_y : wtProj H w y =
      ∑ p : PrimIdx H b Eplus V i,
        ∑ r ∈ Finset.range (primDeg H b i₀ Λ i p + 1),
          (if p.1.1 - (r : ℂ) • (rootSystem H).root i.1 = w then
            sl2Coeff H b (Eminus := Eminus) i₀ Λ i p r y else 0) •
            qVec Eminus i (primVec H b i p) r := by
    conv_lhs => rw [hy]
    simp_rw [map_sum, map_smul]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    have hm := qVec_mem_wtSub H b hchev i (primVec_mem H b i p).1 r
    by_cases he : p.1.1 - (r : ℂ) • (rootSystem H).root i.1 = w
    · rw [if_pos he, ← he, wtProj_of_mem H hm]
    · rw [if_neg he, wtProj_of_mem_ne H b hchev hhw hform (Ne.symm he) hm, smul_zero, zero_smul]
  have hproj_wy : wtProj H sw (weylOp (Eplus := Eplus) (Eminus := Eminus) i (c : ℂ) y) =
      ∑ p : PrimIdx H b Eplus V i,
        ∑ r ∈ Finset.range (primDeg H b i₀ Λ i p + 1),
          (if p.1.1 - (r : ℂ) • (rootSystem H).root i.1 = w then
            sl2Coeff H b (Eminus := Eminus) i₀ Λ i p r y *
              ((-1 : ℂ) ^ r * (c : ℂ) ^ (-kappa H b i₀ Λ w i.1))
           else 0) •
            qVec Eminus i (primVec H b i p) (primDeg H b i₀ Λ i p - r) := by
    conv_lhs => rw [hy]
    simp_rw [map_sum, map_smul]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r hr => ?_
    have hle : r ≤ primDeg H b i₀ Λ i p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [weylOp_qVec H b hchev hhw hform i p hcC hle, map_smul, smul_smul]
    have hm := qVec_mem_wtSub H b hchev i (primVec_mem H b i p).1 (primDeg H b i₀ Λ i p - r)
    by_cases he : p.1.1 - (r : ℂ) • (rootSystem H).root i.1 = w
    · have hes : p.1.1 - ((primDeg H b i₀ Λ i p - r : ℕ) : ℂ) • (rootSystem H).root i.1 = sw :=
        (hwt_iff p hle).mpr he
      rw [if_pos he, ← hes, wtProj_of_mem H hm, hkappa_eq p he]
    · have hes : p.1.1 - ((primDeg H b i₀ Λ i p - r : ℕ) : ℂ) • (rootSystem H).root i.1 ≠ sw :=
        mt (hwt_iff p hle).mp he
      rw [if_neg he, wtProj_of_mem_ne H b hchev hhw hform (Ne.symm hes) hm, smul_zero, zero_smul]
  rw [hproj_y, hproj_wy]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    qVec_prim_inner H b hchev hhw hform i, Complex.re_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
  have hle₁ : r₁ ≤ primDeg H b i₀ Λ i p₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)
  rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p₂ _ => ?_
  rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
  have hle₂ : r₂ ≤ primDeg H b i₀ Λ i p₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₂)
  by_cases hp : p₁ = p₂
  · subst hp
    have hsub_iff : primDeg H b i₀ Λ i p₁ - r₂ = primDeg H b i₀ Λ i p₁ - r₁ ↔ r₂ = r₁ := by omega
    by_cases hr : r₂ = r₁
    · subst hr
      simp only [and_self, ↓reduceIte, Nat.choose_symm hle₂]
      by_cases he : p₁.1.1 - (r₂ : ℂ) • (rootSystem H).root i.1 = w
      · simp only [he, ↓reduceIte]
        set k := kappa H b i₀ Λ w i.1
        set α := sl2Coeff H b (Eminus := Eminus) i₀ Λ i p₁ r₂ y
        set ch : ℝ := ((primDeg H b i₀ Λ i p₁).choose r₂ : ℝ)
        have hsign : starRingEnd ℂ ((-1 : ℂ) ^ r₂) * (-1 : ℂ) ^ r₂ = 1 := by
          rw [map_pow, map_neg, map_one, ← mul_pow, neg_one_mul, neg_neg, one_pow]
        have hcpow : starRingEnd ℂ ((c : ℂ) ^ (-k)) * (c : ℂ) ^ (-k) =
            ((c ^ (-2 * k) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_zpow, Complex.conj_ofReal, ← Complex.ofReal_mul,
            ← zpow_add₀ hc]
          congr 2; omega
        have hprod :
            (α * ((-1 : ℂ) ^ r₂ * (c : ℂ) ^ (-k))) *
              (starRingEnd ℂ (α * ((-1 : ℂ) ^ r₂ * (c : ℂ) ^ (-k))) * (ch : ℂ)) =
            ((c ^ (-2 * k) : ℝ) : ℂ) * (α * (starRingEnd ℂ α * (ch : ℂ))) := by
          simp only [map_mul]
          calc α * ((-1 : ℂ) ^ r₂ * (c : ℂ) ^ (-k)) *
                (starRingEnd ℂ α *
                  (starRingEnd ℂ ((-1 : ℂ) ^ r₂) * starRingEnd ℂ ((c : ℂ) ^ (-k))) * (ch : ℂ))
              = (starRingEnd ℂ ((-1 : ℂ) ^ r₂) * (-1 : ℂ) ^ r₂) *
                  (starRingEnd ℂ ((c : ℂ) ^ (-k)) * (c : ℂ) ^ (-k)) *
                  (α * (starRingEnd ℂ α * (ch : ℂ))) := by ring
            _ = ((c ^ (-2 * k) : ℝ) : ℂ) * (α * (starRingEnd ℂ α * (ch : ℂ))) := by
                rw [hsign, hcpow, one_mul]
        change ((α * ((-1 : ℂ) ^ r₂ * (c : ℂ) ^ (-k))) *
          (starRingEnd ℂ (α * ((-1 : ℂ) ^ r₂ * (c : ℂ) ^ (-k))) * (ch : ℂ))).re =
          c ^ (-2 * k) * (α * (starRingEnd ℂ α * (ch : ℂ))).re
        rw [hprod]
        simpa using Complex.re_ofReal_mul (c ^ (-2 * k)) (α * (starRingEnd ℂ α * (ch : ℂ)))
      · simp only [he, ↓reduceIte, map_zero, zero_mul, Complex.zero_re, mul_zero]
    · have hsub_ne : primDeg H b i₀ Λ i p₁ - r₂ ≠ primDeg H b i₀ Λ i p₁ - r₁ :=
        mt hsub_iff.mp hr
      simp [hr, hsub_ne]
  · simp [Ne.symm hp]

lemma reflection_mem_omega (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) {w : Module.Dual ℂ H} (hw : w ∈ omegaFinset H V) :
    (rootSystem H).reflection i.1 w ∈ omegaFinset H V := by
  rcases (mem_omegaFinset H).mp hw with ⟨y, hy, hy0⟩
  have hnorm := weylOp_wtProj_norm_sq H b hchev hhw hform i one_ne_zero hw y
  dsimp only at hnorm
  rw [Complex.ofReal_one, one_zpow, one_mul, wtProj_of_mem H hy] at hnorm
  have hpos : 0 < (inner ℂ (wtProj H ((rootSystem H).reflection i.1 w)
      (weylOp (Eplus := Eplus) (Eminus := Eminus) i 1 y))
      (wtProj H ((rootSystem H).reflection i.1 w)
      (weylOp (Eplus := Eplus) (Eminus := Eminus) i 1 y))).re := by
    rw [hnorm, inner_self_eq_norm_sq_to_K]; exact_mod_cast sq_pos_of_pos (norm_pos_iff.mpr hy0)
  refine (mem_omegaFinset H).mpr ⟨wtProj H ((rootSystem H).reflection i.1 w)
    (weylOp (Eplus := Eplus) (Eminus := Eminus) i 1 y), wtProj_mem H _ _, fun h0 => ?_⟩
  simp [h0] at hpos

lemma wtCoord_reflection (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) {w : Module.Dual ℂ H} (hw : w ∈ omegaFinset H V) :
    ∀ j : b.support,
      (wtCoord H b Λ ((rootSystem H).reflection i.1 w) j : ℤ) =
        (wtCoord H b Λ w j : ℤ) + if j = i then kappa H b i₀ Λ w i.1 else 0 := by
  classical
  have hsw := reflection_mem_omega H b hchev hhw hform i hw
  have h1 := wtCoord_spec H b hchev hhw hw
  have h2 := wtCoord_spec H b hchev hhw hsw
  have hrefl : (rootSystem H).reflection i.1 w =
      w - (kappa H b i₀ Λ w i.1 : ℂ) • (rootSystem H).root i.1 := by
    rw [(rootSystem H).reflection_apply,
      show (rootSystem H).coroot' i.1 w = w ((rootSystem H).coroot i.1) from rfl,
      ← kappa_cast_eq H b hchev hhw hw i.1]
  have hsum : ∑ j : b.support,
      ((wtCoord H b Λ ((rootSystem H).reflection i.1 w) j : ℂ) -
        ((wtCoord H b Λ w j : ℂ) + if j = i then (kappa H b i₀ Λ w i.1 : ℂ) else 0)) •
        (rootSystem H).root j.1 = 0 := by
    simp_rw [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hite : (∑ j : b.support,
        (if j = i then (kappa H b i₀ Λ w i.1 : ℂ) else 0) • (rootSystem H).root j.1) =
        (kappa H b i₀ Λ w i.1 : ℂ) • (rootSystem H).root i.1 := by simp
    rw [hite]
    have heq : Λ - ∑ j, (wtCoord H b Λ ((rootSystem H).reflection i.1 w) j : ℂ) •
        (rootSystem H).root j.1 =
        (Λ - ∑ j, (wtCoord H b Λ w j : ℂ) • (rootSystem H).root j.1) -
          (kappa H b i₀ Λ w i.1 : ℂ) • (rootSystem H).root i.1 := by
      rw [← h2, ← h1, hrefl]
    have h0 := sub_eq_zero.mpr heq
    calc ∑ x, (wtCoord H b Λ ((rootSystem H).reflection i.1 w) x : ℂ) • (rootSystem H).root x.1 -
          ((∑ x, (wtCoord H b Λ w x : ℂ) • (rootSystem H).root x.1) +
            (kappa H b i₀ Λ w i.1 : ℂ) • (rootSystem H).root i.1)
        = -((Λ - ∑ j, (wtCoord H b Λ ((rootSystem H).reflection i.1 w) j : ℂ) •
              (rootSystem H).root j.1) -
            (Λ - ∑ j, (wtCoord H b Λ w j : ℂ) • (rootSystem H).root j.1 -
              (kappa H b i₀ Λ w i.1 : ℂ) • (rootSystem H).root i.1)) := by abel
      _ = 0 := by rw [h0, neg_zero]
  have hli := Fintype.linearIndependent_iff.mp (simple_roots_linearIndependent H b) _ hsum
  intro j
  apply Int.cast_injective (α := ℂ)
  have hj := sub_eq_zero.mp (hli j)
  push_cast
  by_cases hji : j = i <;> simp [hji] at hj ⊢ <;> exact hj

lemma wtHt_reflection (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) {w : Module.Dual ℂ H} (hw : w ∈ omegaFinset H V) :
    (wtHt H b Λ ((rootSystem H).reflection i.1 w) : ℤ) =
      (wtHt H b Λ w : ℤ) + kappa H b i₀ Λ w i.1 := by
  classical
  simp only [wtHt, Nat.cast_sum]
  simp_rw [wtCoord_reflection H b hchev hhw hform i hw]
  rw [Finset.sum_add_distrib, add_right_inj,
    Finset.sum_eq_single i (fun j _ hji => if_neg hji)
      (fun h => absurd (Finset.mem_univ i) h), if_pos rfl]

/-! ### Section 3: Unipotent diagonalization `U_x`, coset diagonalization `V_x^{(i)}`,
Weyl invariance, pole removal, and negative homogeneity -/

noncomputable def hEig (Λ : Module.Dual ℂ H) (x : b.support → ℝ) (w : Module.Dual ℂ H) : ℝ :=
  -(∑ j : b.support, (wtCoord H b Λ w j : ℝ) * x j)

omit [LieModule.IsIrreducible ℂ L V] in
lemma hEig_sAct (_hchev : IsChevalleySystem H b Eplus Eminus)
    (_hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (i : b.support) (x : b.support → ℝ) {w : Module.Dual ℂ H} (_hw : w ∈ omegaFinset H V) :
    hEig H b Λ (sAct H b i x) w =
      hEig H b Λ x w - (kappa H b i₀ Λ w i.1 : ℝ) * x i +
        (corootCoeff H b i.1 i₀ : ℝ) * x i := by
  simp only [hEig, sAct, kappa]
  push_cast
  simp_rw [mul_sub, ← mul_assoc]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

lemma hEig_reflection (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) (x : b.support → ℝ) {w : Module.Dual ℂ H} (hw : w ∈ omegaFinset H V) :
    hEig H b Λ x ((rootSystem H).reflection i.1 w) =
      hEig H b Λ x w - (kappa H b i₀ Λ w i.1 : ℝ) * x i := by
  classical
  have hcast : ∀ j : b.support,
      (wtCoord H b Λ ((rootSystem H).reflection i.1 w) j : ℝ) =
        (wtCoord H b Λ w j : ℝ) + if j = i then (kappa H b i₀ Λ w i.1 : ℝ) else 0 := by
    intro j
    have := wtCoord_reflection H b hchev hhw hform i hw j
    exact_mod_cast this
  simp only [hEig]
  simp_rw [hcast, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]; ring

def IsGeneric (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    (Λ : Module.Dual ℂ H) (x : b.support → ℝ) : Prop :=
  (∀ β ∈ posRoots H b, evalRoot H b x β ≠ 0) ∧
  (∀ w₁ ∈ omegaFinset H V, ∀ w₂ ∈ omegaFinset H V, w₁ ≠ w₂ →
    hEig H b Λ x w₁ ≠ hEig H b Λ x w₂)

lemma isGeneric_sAct (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) {x : b.support → ℝ} (hx : IsGeneric H b V Λ x) :
    IsGeneric H b V Λ (sAct H b i x) := by
  have hi_mem : i.1 ∈ posRoots H b :=
    (mem_posRoots H b).mpr (b.isPos_of_mem_support i.2)
  refine ⟨fun β hβ => ?_, fun w₁ hw₁ w₂ hw₂ hne => ?_⟩
  · by_cases hβi : β = i.1
    · subst hβi
      rw [evalRoot_simple, sAct_self]
      exact neg_ne_zero.mpr (by simpa [evalRoot_simple] using hx.1 i.1 hi_mem)
    · rw [evalRoot_sAct]
      exact hx.1 _ ((mem_posRoots H b).mpr (((mem_posRoots H b).mp hβ).reflectionPerm i.2 hβi))
  · rw [hEig_sAct H b hchev hhw i x hw₁, hEig_sAct H b hchev hhw i x hw₂,
      ← hEig_reflection H b hchev hhw hform i x hw₁,
      ← hEig_reflection H b hchev hhw hform i x hw₂]
    intro heq
    exact hx.2 _ (reflection_mem_omega H b hchev hhw hform i hw₁)
      _ (reflection_mem_omega H b hchev hhw hform i hw₂)
      (fun h => hne ((rootSystem H).reflection i.1 |>.injective h))
      (add_right_cancel heq)

/-- Generalized path vector `pathVec x w` and sum `S(x)` parameterized by `x : b.support → ℝ`. -/
noncomputable def pathDenom {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
    {b : (rootSystem H).Base} (x : b.support → ℝ) : List b.support → ℝ
  | [] => 1
  | i :: rest => (-(x i + (rest.map x).sum)) * pathDenom x rest

lemma pathDenom_eq_visited (x : b.support → ℝ) (cur : Module.Dual ℂ H) (σ : List b.support)
    {B' : Module.Dual ℂ H →ₗ[ℂ] Module.Dual ℂ H →ₗ[ℂ] ℂ} {μ : Module.Dual ℂ H}
    (hx : ∀ j : b.support, B' ((rootSystem H).root j.1) μ = (x j : ℂ)) :
    ((visitedWeights H cur σ).map fun wa => B' (endWeight H cur σ - wa) μ).prod =
      (pathDenom x σ : ℂ) := by
  induction σ generalizing cur with
  | nil => simp [visitedWeights, pathDenom]
  | cons i rest ih =>
    simp only [visitedWeights, endWeight, List.map_cons, List.prod_cons, ih, pathDenom,
      Complex.ofReal_mul]
    congr 1
    rw [endWeight_eq_sub_sum]
    have hdiff : cur - (rootSystem H).root i.1 -
        (rest.map fun j : b.support => (rootSystem H).root j.1).sum - cur =
        -((rootSystem H).root i.1 +
          (rest.map fun j : b.support => (rootSystem H).root j.1).sum) := by abel
    rw [hdiff, map_neg, LinearMap.neg_apply, map_add, LinearMap.add_apply, hx i]
    have hrest : B' (rest.map fun j : b.support => (rootSystem H).root j.1).sum μ =
        ((rest.map x).sum : ℂ) := by
      have hgen : ∀ l : List b.support,
          B' ((l.map fun a : b.support => (rootSystem H).root a.1).sum) μ =
            ((l.map x).sum : ℂ) := by
        intro l; induction l with
        | nil => simp
        | cons k tl ihtl =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, map_add,
            LinearMap.add_apply, hx k, ihtl, Complex.ofReal_add]
      exact hgen rest
    rw [hrest]; push_cast; ring

lemma pathDenom_ne_zero_of_pos {x : b.support → ℝ} (hx : ∀ j, 0 < x j) (σ : List b.support) :
    pathDenom x σ ≠ 0 := by
  induction σ with
  | nil => simp [pathDenom]
  | cons i rest ih =>
    simp only [pathDenom]
    refine mul_ne_zero (neg_ne_zero.mpr (ne_of_gt (add_pos_of_pos_of_nonneg (hx i) ?_))) ih
    exact List.sum_nonneg (by intro r hr; rcases List.mem_map.mp hr with ⟨j, _, rfl⟩; linarith [hx j])

noncomputable def pathVec (Eminus : b.support → L) (Λ : Module.Dual ℂ H) (v₀ : V)
    (x : b.support → ℝ) (w : Module.Dual ℂ H) : V :=
  letI := Classical.propDecidable
  ∑ σ : Fin (wtHt H b Λ w) → b.support,
    if endWeight H Λ (List.ofFn σ) = w then
      (((pathDenom x (List.ofFn σ) : ℝ)⁻¹ : ℝ) : ℂ) • applyLowering Eminus v₀ (List.ofFn σ)
    else 0

lemma pathVec_eq_weightPathVector (hB : IsInvariantWeightForm H B)
    (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hdom : IsStrictlyDominantWeight H b B ω₀)
    {w : Module.Dual ℂ H} (hw : w ∈ omegaFinset H V) :
    pathVec H b Eminus Λ v₀ (fun j => (B ω₀ ((rootSystem H).root j.1)).re) w =
      weightPathVector H b B Eminus Λ ω₀ v₀ w := by
  classical
  have hlen : loweringLength H b Λ w = wtHt H b Λ w :=
    loweringLength_eq_wtHt H b (wtCoord_spec H b hchev hhw hw)
  unfold pathVec weightPathVector
  revert hlen
  generalize loweringLength H b Λ w = n
  intro hlen; subst hlen
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs with he
  · congr 1
    have hpd := pathDenom_eq_visited H b (fun j => (B ω₀ ((rootSystem H).root j.1)).re) Λ
      (List.ofFn σ) (B' := B) (μ := ω₀) (fun j => by
        rw [hB.1]; exact Complex.ext rfl (hdom j).2)
    rw [he] at hpd
    rw [hpd, ← Complex.ofReal_inv]
  · rfl

noncomputable def mainSum (Eminus : b.support → L) (i₀ : b.support) (Λ : Module.Dual ℂ H)
    (v₀ : V) (x : b.support → ℝ) : ℝ :=
  ∑ w ∈ omegaFinset H V,
    (-1 : ℝ) ^ wtHt H b Λ w *
      (inner ℂ (pathVec H b Eminus Λ v₀ x w) (pathVec H b Eminus Λ v₀ x w)).re *
      ∏ β ∈ posRoots H b, (evalRoot H b x β) ^ (-kappa H b i₀ Λ w β)

lemma mainSum_eq_target (hB : IsInvariantWeightForm H B)
    (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hdom : IsStrictlyDominantWeight H b B ω₀) :
    mainSum H b Eminus i₀ Λ v₀ (fun j => (B ω₀ ((rootSystem H).root j.1)).re) =
      ∑ᶠ w ∈ repWeights H V,
        (-1 : ℝ) ^ loweringLength H b Λ w *
          (inner ℂ (weightPathVector H b B Eminus Λ ω₀ v₀ w)
            (weightPathVector H b B Eminus Λ ω₀ v₀ w)).re *
          ∏ β ∈ posRoots H b,
            (B ω₀ ((rootSystem H).root β)).re ^
              (-(2 * (B w ((rootSystem H).root β)).re /
                (B ((rootSystem H).root β) ((rootSystem H).root β)).re)) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (repWeights_finite H)]
  change mainSum H b Eminus i₀ Λ v₀ _ = ∑ w ∈ omegaFinset H V, _
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [loweringLength_eq_wtHt H b (wtCoord_spec H b hchev hhw hw),
    pathVec_eq_weightPathVector H b hB hchev hhw hdom hw]
  congr 1
  refine Finset.prod_congr rfl fun β hβ => ?_
  rw [two_form_div_eq_kappa H b hB hchev hhw hw β, form_omega_root H b hdom β,
    Complex.ofReal_re, ← Int.cast_neg, Real.rpow_intCast]

omit [LieModule.IsIrreducible ℂ L V] in
lemma mainSum_smul_pos {x : b.support → ℝ} {t : ℝ} (ht : 0 < t) :
    mainSum H b Eminus i₀ Λ v₀ (t • x) =
      t ^ (-(∑ β ∈ posRoots H b, kappa H b i₀ Λ Λ β)) * mainSum H b Eminus i₀ Λ v₀ x := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hden : ∀ σ : List b.support, pathDenom (t • x) σ = t ^ σ.length * pathDenom x σ := by
    intro σ
    induction σ with
    | nil => simp [pathDenom]
    | cons i rest ih =>
      have hmap : ∀ l : List b.support, (l.map (t • x)).sum = t * (l.map x).sum := by
        intro l; induction l with
        | nil => simp
        | cons k tl ihtl =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ihtl]
          simp [Pi.smul_apply, smul_eq_mul, mul_add]
      specialize hmap rest
      simp only [pathDenom, List.length_cons, pow_succ', Pi.smul_apply, smul_eq_mul, hmap, ih]
      ring
  have hpv : ∀ w : Module.Dual ℂ H,
      pathVec H b Eminus Λ v₀ (t • x) w =
        (((t ^ wtHt H b Λ w)⁻¹ : ℝ) : ℂ) • pathVec H b Eminus Λ v₀ x w := by
    intro w
    simp only [pathVec, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with he
    · rw [hden (List.ofFn σ), List.length_ofFn, mul_inv, Complex.ofReal_mul, smul_smul]
    · simp
  have hev : ∀ β : H.root, evalRoot H b (t • x) β = t * evalRoot H b x β := fun β => by
    simp only [evalRoot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold mainSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hpv w, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul]
  have hre : ((((t ^ wtHt H b Λ w)⁻¹ * (t ^ wtHt H b Λ w)⁻¹ : ℝ) : ℂ) *
      inner ℂ (pathVec H b Eminus Λ v₀ x w) (pathVec H b Eminus Λ v₀ x w)).re =
      t ^ (-2 * (wtHt H b Λ w : ℤ)) *
        (inner ℂ (pathVec H b Eminus Λ v₀ x w) (pathVec H b Eminus Λ v₀ x w)).re := by
    rw [Complex.re_ofReal_mul]
    congr 1
    rw [← mul_inv, ← sq, ← pow_mul, ← zpow_natCast, ← zpow_neg]
    congr 1; push_cast; ring
  rw [hre]
  have hprod : (∏ β ∈ posRoots H b, (evalRoot H b (t • x) β) ^ (-kappa H b i₀ Λ w β)) =
      t ^ (-(∑ β ∈ posRoots H b, kappa H b i₀ Λ w β)) *
        ∏ β ∈ posRoots H b, (evalRoot H b x β) ^ (-kappa H b i₀ Λ w β) := by
    simp_rw [hev, mul_zpow]
    rw [Finset.prod_mul_distrib]
    congr 1
    have : ∀ S : Finset H.root, (∏ β ∈ S, t ^ (-kappa H b i₀ Λ w β)) =
        t ^ (-(∑ β ∈ S, kappa H b i₀ Λ w β)) := by
      classical
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S hna ih =>
        rw [Finset.prod_insert hna, ih, ← zpow_add₀ ht0, Finset.sum_insert hna, neg_add]
    exact this (posRoots H b)
  rw [hprod, sum_posRoots_kappa H b w]
  have hexp : t ^ (-2 * (wtHt H b Λ w : ℤ)) *
      t ^ (-((∑ β ∈ posRoots H b, kappa H b i₀ Λ Λ β) - 2 * (wtHt H b Λ w : ℤ))) =
      t ^ (-(∑ β ∈ posRoots H b, kappa H b i₀ Λ Λ β)) := by
    rw [← zpow_add₀ ht0]; congr 1; ring
  calc (-1 : ℝ) ^ wtHt H b Λ w *
        (t ^ (-2 * (wtHt H b Λ w : ℤ)) *
          (inner ℂ (pathVec H b Eminus Λ v₀ x w) (pathVec H b Eminus Λ v₀ x w)).re) *
        (t ^ (-((∑ β ∈ posRoots H b, kappa H b i₀ Λ Λ β) - 2 * (wtHt H b Λ w : ℤ))) *
          ∏ β ∈ posRoots H b, evalRoot H b x β ^ (-kappa H b i₀ Λ w β))
      = (t ^ (-2 * (wtHt H b Λ w : ℤ)) *
          t ^ (-((∑ β ∈ posRoots H b, kappa H b i₀ Λ Λ β) - 2 * (wtHt H b Λ w : ℤ)))) *
        ((-1 : ℝ) ^ wtHt H b Λ w *
          (inner ℂ (pathVec H b Eminus Λ v₀ x w) (pathVec H b Eminus Λ v₀ x w)).re *
          ∏ β ∈ posRoots H b, evalRoot H b x β ^ (-kappa H b i₀ Λ w β)) := by ring
    _ = _ := by rw [hexp]

/-! ### Diagonal operator `hOp x`, lowering sum `fOp`, and unipotent diagonalizer `uOp x` -/

noncomputable def hOp (Λ : Module.Dual ℂ H) (x : b.support → ℝ) : Module.End ℂ V :=
  ∑ w ∈ omegaFinset H V, (hEig H b Λ x w : ℂ) • wtProj H w

noncomputable def fOp {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
    {b : (rootSystem H).Base} (Eminus : b.support → L) : Module.End ℂ V :=
  ∑ j : b.support, toEnd ℂ L V (Eminus j)

lemma hOp_of_mem (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (x : b.support → ℝ) {w : Module.Dual ℂ H} {y : V} (hy : y ∈ wtSub H V w) :
    hOp H b Λ x y = (hEig H b Λ x w : ℂ) • y := by
  by_cases hy0 : y = 0
  · simp [hy0]
  · have hw : w ∈ omegaFinset H V := (mem_omegaFinset H).mpr ⟨y, hy, hy0⟩
    simp only [hOp, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Finset.sum_eq_single w (fun u _ huw => by
        rw [wtProj_of_mem_ne H b hchev hhw hform huw hy, smul_zero])
      (fun h => absurd hw h), wtProj_of_mem H hy]

lemma wtProj_hOp (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (x : b.support → ℝ) (w : Module.Dual ℂ H) (y : V) :
    wtProj H w (hOp H b Λ x y) = (hEig H b Λ x w : ℂ) • wtProj H w y := by
  conv_lhs => rw [← sum_wtProj H b hchev hhw hform y]
  simp_rw [map_sum, hOp_of_mem H b hchev hhw hform x (wtProj_mem H _ _), map_smul]
  by_cases hw : w ∈ omegaFinset H V
  · rw [Finset.sum_eq_single w (fun u _ huw => by
        rw [wtProj_of_mem_ne H b hchev hhw hform huw.symm (wtProj_mem H u y), smul_zero])
      (fun h => absurd hw h), wtProj_of_mem H (wtProj_mem H w y)]
  · simp [wtProj_eq_zero_of_notMem H hw]

lemma hEig_sub_simple (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (x : b.support → ℝ) {w : Module.Dual ℂ H} (hw : w ∈ omegaFinset H V) (j : b.support) :
    hEig H b Λ x (w - (rootSystem H).root j.1) = hEig H b Λ x w - x j := by
  classical
  let c : b.support → ℕ := fun k => wtCoord H b Λ w k + if k = j then 1 else 0
  have heq : w - (rootSystem H).root j.1 =
      Λ - ∑ k : b.support, (c k : ℂ) • (rootSystem H).root k.1 := by
    conv_lhs => rw [wtCoord_spec H b hchev hhw hw]
    simp only [c, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    simp [sub_sub]
  simp only [hEig, wtCoord_eq_of_eq H b heq, c, Nat.cast_add, add_mul, Finset.sum_add_distrib,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

lemma wtHt_sub_simple (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    {w : Module.Dual ℂ H} (hw : w ∈ omegaFinset H V) (j : b.support) :
    wtHt H b Λ (w - (rootSystem H).root j.1) = wtHt H b Λ w + 1 := by
  classical
  let c : b.support → ℕ := fun k => wtCoord H b Λ w k + if k = j then 1 else 0
  have heq : w - (rootSystem H).root j.1 =
      Λ - ∑ k : b.support, (c k : ℂ) • (rootSystem H).root k.1 := by
    conv_lhs => rw [wtCoord_spec H b hchev hhw hw]
    simp only [c, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    simp [sub_sub]
  rw [wtHt, wtCoord_eq_of_eq H b heq]
  simp [wtHt, c, Finset.sum_add_distrib]

/-- Unipotent operator `uOp x` with `uOp x (hOp x + fOp) = hOp x (uOp x)` for `x ∈ IsGeneric`. -/
noncomputable def uBlock (Eminus : b.support → L) (Λ : Module.Dual ℂ H) (x : b.support → ℝ)
    (w₂ : Module.Dual ℂ H) : ℕ → ∀ _w₁ : Module.Dual ℂ H, Module.End ℂ V
  | 0, w₁ =>
    letI := Classical.decEq (Module.Dual ℂ H)
    if w₂ = w₁ then wtProj H w₁ else 0
  | d + 1, w₁ =>
    (((hEig H b Λ x w₂ - hEig H b Λ x w₁ : ℝ)⁻¹ : ℝ) : ℂ) •
      ∑ j : b.support,
        uBlock Eminus Λ x w₂ d (w₁ - (rootSystem H).root j.1) *
          toEnd ℂ L V (Eminus j) * wtProj H w₁

omit [LieModule.IsIrreducible ℂ L V] in
lemma uBlock_mem (x : b.support → ℝ) (w₂ : Module.Dual ℂ H) :
    ∀ (d : ℕ) (w₁ : Module.Dual ℂ H) (y : V),
      uBlock H b Eminus Λ x w₂ d w₁ y ∈ wtSub H V w₂
  | 0, w₁, y => by
    classical
    simp only [uBlock]
    split_ifs with h
    · subst h; exact wtProj_mem H w₂ y
    · exact (wtSub H V w₂).zero_mem
  | d + 1, w₁, y => by
    simp only [uBlock, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply]
    exact (wtSub H V w₂).smul_mem _
      (Submodule.sum_mem _ fun j _ => uBlock_mem x w₂ d _ _)

lemma uBlock_of_mem_ne (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (x : b.support → ℝ) (w₂ : Module.Dual ℂ H) :
    ∀ (d : ℕ) {w₁ u : Module.Dual ℂ H}, w₁ ≠ u → ∀ {y : V}, y ∈ wtSub H V u →
      uBlock H b Eminus Λ x w₂ d w₁ y = 0
  | 0, w₁, _, hne, _, hy => by
    classical
    simp only [uBlock]
    split_ifs
    · exact wtProj_of_mem_ne H b hchev hhw hform hne hy
    · rfl
  | d + 1, w₁, _, hne, _, hy => by
    simp [uBlock, wtProj_of_mem_ne H b hchev hhw hform hne hy]

lemma uBlock_eq_zero_of_wtHt_ne (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (x : b.support → ℝ) {w₂ : Module.Dual ℂ H} :
    ∀ (d : ℕ) {w₁ : Module.Dual ℂ H},
      w₁ ∈ omegaFinset H V → wtHt H b Λ w₂ ≠ wtHt H b Λ w₁ + d →
      uBlock H b (V := V) Eminus Λ x w₂ d w₁ = 0
  | 0, w₁, _, hne => by
    classical
    simp only [uBlock]
    exact if_neg fun h => hne (by simp [h])
  | d + 1, w₁, hw₁, hne => by
    ext y
    simp only [uBlock, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply,
      toEnd_apply_apply, LinearMap.zero_apply]
    rw [Finset.sum_eq_zero (fun j _ => ?_), smul_zero]
    have hmem_wt : ⁅Eminus j, wtProj H w₁ y⁆ ∈ wtSub H V (w₁ - (rootSystem H).root j.1) := by
      exact lie_Eminus_mem_wtSub H b hchev j (wtProj_mem H w₁ y)
    by_cases hmem : w₁ - (rootSystem H).root j.1 ∈ omegaFinset H V
    · have hht := wtHt_sub_simple H b hchev hhw hw₁ j
      rw [uBlock_eq_zero_of_wtHt_ne hchev hhw x d hmem (by omega), LinearMap.zero_apply]
    · rw [eq_zero_of_mem_wtSub_of_notMem H hmem hmem_wt, map_zero]

noncomputable def uOp (Eminus : b.support → L) (Λ : Module.Dual ℂ H) (x : b.support → ℝ) :
    Module.End ℂ V :=
  ∑ w₁ ∈ omegaFinset H V, ∑ w₂ ∈ omegaFinset H V,
    uBlock H b Eminus Λ x w₂ (wtHt H b Λ w₂ - wtHt H b Λ w₁) w₁

lemma wtProj_uOp_of_mem (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (x : b.support → ℝ) {w₁ w₂ : Module.Dual ℂ H}
    (hw₁ : w₁ ∈ omegaFinset H V) (hw₂ : w₂ ∈ omegaFinset H V)
    {y : V} (hy : y ∈ wtSub H V w₁) :
    wtProj H w₂ (uOp H b Eminus Λ x y) =
      uBlock H b Eminus Λ x w₂ (wtHt H b Λ w₂ - wtHt H b Λ w₁) w₁ y := by
  simp only [uOp, LinearMap.sum_apply, map_sum]
  rw [Finset.sum_eq_single w₁ (fun u _ hne =>
      Finset.sum_eq_zero fun q _ => by
        rw [uBlock_of_mem_ne H b hchev hhw hform x q _ hne hy, map_zero])
    (fun h => absurd hw₁ h)]
  rw [Finset.sum_eq_single w₂ (fun q _ hne =>
      wtProj_of_mem_ne H b hchev hhw hform hne.symm (uBlock_mem H b x q _ w₁ y))
    (fun h => absurd hw₂ h)]
  exact wtProj_of_mem H (uBlock_mem H b x w₂ _ w₁ y)

lemma wtProj_uOp_v0 (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (x : b.support → ℝ) {w : Module.Dual ℂ H} (hw : w ∈ omegaFinset H V) :
    wtProj H w (uOp H b Eminus Λ x v₀) = pathVec H b Eminus Λ v₀ x w := by
  have hΛ : Λ ∈ omegaFinset H V := highest_mem_omega H b hhw
  have hhtΛ : wtHt H b Λ Λ = 0 := by simp [wtHt, wtCoord_highest]
  rw [wtProj_uOp_of_mem H b hchev hhw hform x hΛ hw hhw.2.2.1, hhtΛ, Nat.sub_zero]
  have hsum_cnt : ∀ l : List b.support,
      ∑ k : b.support, (l.count k : ℝ) * x k = (l.map x).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih =>
      have : ∀ k : b.support, ((a :: tl).count k : ℝ) =
          (tl.count k : ℝ) + if k = a then 1 else 0 := fun k => by
        by_cases h : k = a
        · subst h; simp [List.count_cons_self]
        · simp [List.count_cons_of_ne (Ne.symm h), h]
      simp_rw [this, add_mul]
      rw [Finset.sum_add_distrib, ih]
      simp [List.map_cons, List.sum_cons, add_comm]
  have hrec : ∀ (d : ℕ) (cur : Module.Dual ℂ H) (c : b.support → ℕ) (z : V),
      cur = Λ - ∑ k : b.support, (c k : ℂ) • (rootSystem H).root k.1 →
      z ∈ wtSub H V cur →
      uBlock H b Eminus Λ x w d cur z =
        ∑ σ : Fin d → b.support,
          if endWeight H cur (List.ofFn σ) = w then
            (((pathDenom x (List.ofFn σ) : ℝ)⁻¹ : ℝ) : ℂ) •
              applyLowering Eminus z (List.ofFn σ)
          else 0 := by
    intro d
    induction d with
    | zero =>
      intro cur _ z _ hz
      simp only [uBlock]
      rw [Finset.univ_unique, Finset.sum_singleton]
      have hnil : List.ofFn (default : Fin 0 → b.support) = [] := rfl
      rw [hnil]
      simp only [endWeight, applyLowering, eq_comm (a := cur)]
      split_ifs
      · simp [pathDenom, wtProj_of_mem H hz]
      · rfl
    | succ d ih =>
      intro cur c z hcur hz
      simp only [uBlock, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply,
        toEnd_apply_apply, wtProj_of_mem H hz]
      have hstep : ∀ j : b.support,
          uBlock H b Eminus Λ x w d (cur - (rootSystem H).root j.1) ⁅Eminus j, z⁆ =
            ∑ τ : Fin d → b.support,
              if endWeight H (cur - (rootSystem H).root j.1) (List.ofFn τ) = w then
                (((pathDenom x (List.ofFn τ) : ℝ)⁻¹ : ℝ) : ℂ) •
                  applyLowering Eminus ⁅Eminus j, z⁆ (List.ofFn τ)
              else 0 := fun j =>
        ih (cur - (rootSystem H).root j.1) (fun k => c k + if k = j then 1 else 0)
          ⁅Eminus j, z⁆
          (by rw [hcur]; simp [Nat.cast_add, add_smul, Finset.sum_add_distrib, sub_sub])
          (by
            exact lie_Eminus_mem_wtSub H b hchev j hz)
      simp_rw [hstep, Finset.smul_sum]
      symm
      refine (Equiv.sum_comp (Fin.consEquiv fun _ : Fin (d + 1) => b.support) _).symm.trans ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun τ _ => ?_
      have hcons : List.ofFn (Fin.cons j τ) = j :: List.ofFn τ := List.ofFn_cons j τ
      change (if endWeight H cur (List.ofFn (Fin.cons j τ)) = w then
          (((pathDenom x (List.ofFn (Fin.cons j τ)) : ℝ)⁻¹ : ℝ) : ℂ) •
            applyLowering Eminus z (List.ofFn (Fin.cons j τ))
        else 0) = _
      rw [hcons]
      simp only [endWeight, applyLowering, pathDenom]
      by_cases he : endWeight H (cur - (rootSystem H).root j.1) (List.ofFn τ) = w
      · simp only [he, ↓reduceIte, smul_smul, mul_inv, Complex.ofReal_mul]
        refine congr_arg (fun α : ℂ => α • applyLowering Eminus ⁅Eminus j, z⁆ (List.ofFn τ)) ?_
        have hcc : wtCoord H b Λ cur = c := wtCoord_eq_of_eq H b hcur
        have hcw : wtCoord H b Λ w = fun k => c k + (j :: List.ofFn τ).count k := by
          refine wtCoord_eq_of_eq H b ?_
          have hw_eq : w = endWeight H cur (j :: List.ofFn τ) := he.symm
          rw [hw_eq, endWeight_eq_sub_sum, hcur]
          have hls : ((j :: List.ofFn τ).map fun a : b.support => (rootSystem H).root a.1).sum =
              ∑ k : b.support, ((j :: List.ofFn τ).count k : ℂ) • (rootSystem H).root k.1 := by
            have hsub := endWeight_eq_sub_count H b (Λ := Λ) (j :: List.ofFn τ)
            rw [endWeight_eq_sub_sum] at hsub
            exact sub_right_inj.mp hsub
          rw [hls]
          have hadd : (∑ k : b.support,
              ((c k + (j :: List.ofFn τ).count k : ℕ) : ℂ) • (rootSystem H).root k.1) =
              (∑ k : b.support, (c k : ℂ) • (rootSystem H).root k.1) +
              (∑ k : b.support, ((j :: List.ofFn τ).count k : ℂ) • (rootSystem H).root k.1) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ => by rw [Nat.cast_add, add_smul]
          rw [hadd, sub_sub]
        have heig : hEig H b Λ x w - hEig H b Λ x cur =
            -(x j + ((List.ofFn τ).map x).sum) := by
          simp only [hEig, hcw, hcc, Nat.cast_add, add_mul, Finset.sum_add_distrib,
            hsum_cnt (j :: List.ofFn τ), List.map_cons, List.sum_cons]
          ring
        rw [heig]
      · simp only [he, ↓reduceIte, smul_zero]
  have h0 : (Λ : Module.Dual ℂ H) =
      Λ - ∑ k : b.support, ((0 : b.support → ℕ) k : ℂ) • (rootSystem H).root k.1 := by simp
  rw [hrec (wtHt H b Λ w) Λ 0 v₀ h0 hhw.2.2.1]
  let Idx := Fin (wtHt H b Λ w) → b.support
  have hft : ∀ (f1 f2 : Fintype Idx) (g1 g2 : Idx → V),
      (∀ σ, g1 σ = g2 σ) →
      @Finset.sum Idx V _ (@Finset.univ Idx f1) g1 =
        @Finset.sum Idx V _ (@Finset.univ Idx f2) g2 := by
    intro f1 f2 g1 g2 hg; cases Subsingleton.elim f1 f2
    exact Finset.sum_congr rfl fun σ _ => hg σ
  exact hft _ _ _ _ fun σ => by split_ifs <;> rfl

lemma uOp_intertwine (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    {x : b.support → ℝ} (hx : IsGeneric H b V Λ x) :
    uOp H b (V := V) Eminus Λ x * (hOp H b (V := V) Λ x + fOp (V := V) Eminus) =
      hOp H b (V := V) Λ x * uOp H b (V := V) Eminus Λ x := by
  suffices hcell : ∀ w₁ ∈ omegaFinset H V, ∀ w₂ ∈ omegaFinset H V, ∀ y ∈ wtSub H V w₁,
      wtProj H w₂ ((uOp H b (V := V) Eminus Λ x *
        (hOp H b (V := V) Λ x + fOp (V := V) Eminus)) y) =
        wtProj H w₂ ((hOp H b (V := V) Λ x * uOp H b (V := V) Eminus Λ x) y) by
    ext y
    rw [← sum_wtProj H b hchev hhw hform
        ((uOp H b (V := V) Eminus Λ x * (hOp H b (V := V) Λ x + fOp (V := V) Eminus)) y),
      ← sum_wtProj H b hchev hhw hform ((hOp H b (V := V) Λ x * uOp H b (V := V) Eminus Λ x) y)]
    refine Finset.sum_congr rfl fun w₂ hw₂ => ?_
    conv_lhs => arg 2; arg 2; rw [← sum_wtProj H b hchev hhw hform y]
    conv_rhs => arg 2; arg 2; rw [← sum_wtProj H b hchev hhw hform y]
    simp_rw [map_sum]
    exact Finset.sum_congr rfl fun w₁ hw₁ => hcell w₁ hw₁ w₂ hw₂ _ (wtProj_mem H w₁ y)
  intro w₁ hw₁ w₂ hw₂ y hy
  simp only [Module.End.mul_apply, LinearMap.add_apply, map_add,
    hOp_of_mem H b hchev hhw hform x hy, map_smul,
    wtProj_hOp H b hchev hhw hform x w₂,
    wtProj_uOp_of_mem H b hchev hhw hform x hw₁ hw₂ hy]
  rw [eq_comm, ← sub_eq_zero, sub_add_eq_sub_sub, ← sub_smul, sub_eq_zero]
  have hRHS : wtProj H w₂ (uOp H b Eminus Λ x (fOp Eminus y)) =
      ∑ j : b.support,
        if w₁ - (rootSystem H).root j.1 ∈ omegaFinset H V then
          uBlock H b Eminus Λ x w₂
            (wtHt H b Λ w₂ - wtHt H b Λ (w₁ - (rootSystem H).root j.1))
            (w₁ - (rootSystem H).root j.1) ⁅Eminus j, y⁆
        else 0 := by
    simp only [fOp, LinearMap.sum_apply, toEnd_apply_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hm : ⁅Eminus j, y⁆ ∈ wtSub H V (w₁ - (rootSystem H).root j.1) := by
      exact lie_Eminus_mem_wtSub H b hchev j hy
    by_cases hmem : w₁ - (rootSystem H).root j.1 ∈ omegaFinset H V
    · rw [if_pos hmem, wtProj_uOp_of_mem H b hchev hhw hform x hmem hw₂ hm]
    · rw [if_neg hmem, eq_zero_of_mem_wtSub_of_notMem H hmem hm, map_zero, map_zero]
  rw [hRHS]
  set d := wtHt H b Λ w₂ - wtHt H b Λ w₁
  by_cases hlt : wtHt H b Λ w₁ < wtHt H b Λ w₂
  · have hd : d = (d - 1) + 1 := by omega
    have hne : hEig H b Λ x w₂ - hEig H b Λ x w₁ ≠ 0 :=
      sub_ne_zero.mpr (hx.2 w₂ hw₂ w₁ hw₁ (fun h => by rw [h] at hlt; omega))
    rw [hd, uBlock, LinearMap.smul_apply, smul_smul]
    have hmul : (hEig H b Λ x w₂ - hEig H b Λ x w₁ : ℂ) *
        (((hEig H b Λ x w₂ - hEig H b Λ x w₁ : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ hne
    rw [hmul, one_smul, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Module.End.mul_apply, toEnd_apply_apply, wtProj_of_mem H hy]
    have hm : ⁅Eminus j, y⁆ ∈ wtSub H V (w₁ - (rootSystem H).root j.1) := by
      exact lie_Eminus_mem_wtSub H b hchev j hy
    by_cases hmem : w₁ - (rootSystem H).root j.1 ∈ omegaFinset H V
    · rw [if_pos hmem]
      have hht := wtHt_sub_simple H b hchev hhw hw₁ j
      have hdeq : d - 1 = wtHt H b Λ w₂ - wtHt H b Λ (w₁ - (rootSystem H).root j.1) := by omega
      rw [hdeq]
    · rw [if_neg hmem, eq_zero_of_mem_wtSub_of_notMem H hmem hm, map_zero]
  · have hd0 : d = 0 := by omega
    rw [hd0]
    have hlhs : (hEig H b Λ x w₂ - hEig H b Λ x w₁ : ℂ) •
        uBlock H b Eminus Λ x w₂ 0 w₁ y = 0 := by
      classical
      simp only [uBlock]; split_ifs with h <;> simp [h]
    rw [hlhs]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hmem
    · have hht := wtHt_sub_simple H b hchev hhw hw₁ j
      have hsub0 : wtHt H b Λ w₂ - wtHt H b Λ (w₁ - (rootSystem H).root j.1) = 0 := by omega
      rw [hsub0, uBlock_eq_zero_of_wtHt_ne H b hchev hhw x 0 hmem (by omega), LinearMap.zero_apply]
    · rfl

/-! ### `α_i`-coset decomposition and off-simple diagonalizer `vOp i x` -/

noncomputable def cosetKey (i : b.support) (Λ w : Module.Dual ℂ H) : b.support → ℕ :=
  fun j => if j = i then 0 else wtCoord H b Λ w j

noncomputable def cosetHt (i : b.support) (K : b.support → ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.erase i, K j

noncomputable def cosetProj (i : b.support) (Λ : Module.Dual ℂ H) (K : b.support → ℕ) :
    Module.End ℂ V :=
  ∑ w ∈ (omegaFinset H V).filter (fun w => cosetKey H b i Λ w = K), wtProj H w

noncomputable def cosetSub (i : b.support) (Λ : Module.Dual ℂ H) (K : b.support → ℕ) :
    Submodule ℂ V :=
  LinearMap.range (cosetProj H b (V := V) i Λ K)

noncomputable def cosetFinset (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    (i : b.support) (Λ : Module.Dual ℂ H) : Finset (b.support → ℕ) :=
  (omegaFinset H V).image (cosetKey H b i Λ)

lemma wtProj_cosetProj (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) (K : b.support → ℕ) (w : Module.Dual ℂ H) (y : V) :
    wtProj H w (cosetProj H b i Λ K y) =
      if w ∈ omegaFinset H V ∧ cosetKey H b i Λ w = K then wtProj H w y else 0 := by
  classical
  simp only [cosetProj, LinearMap.sum_apply, map_sum]
  by_cases h : w ∈ omegaFinset H V ∧ cosetKey H b i Λ w = K
  · rw [if_pos h, Finset.sum_eq_single w
      (fun u _ hne => wtProj_of_mem_ne H b hchev hhw hform hne.symm (wtProj_mem H u y))
      (fun hn => absurd (Finset.mem_filter.mpr h) hn),
      wtProj_of_mem H (wtProj_mem H w y)]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun u hu =>
      wtProj_of_mem_ne H b hchev hhw hform
        (fun he => h (by rw [he]; exact Finset.mem_filter.mp hu)) (wtProj_mem H u y)

lemma sum_cosetProj (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) (y : V) :
    ∑ K ∈ cosetFinset H b V i Λ, cosetProj H b i Λ K y = y := by
  classical
  have hfib : ∑ K ∈ cosetFinset H b V i Λ,
      ∑ w ∈ (omegaFinset H V).filter (fun w => cosetKey H b i Λ w = K), wtProj H w y =
      ∑ w ∈ omegaFinset H V, wtProj H w y :=
    Finset.sum_fiberwise_of_maps_to
      (g := cosetKey H b i Λ) (s := omegaFinset H V) (t := cosetFinset H b V i Λ)
      (fun w hw => Finset.mem_image_of_mem (cosetKey H b i Λ) hw)
      (fun w => wtProj H w y)
  simp only [cosetProj, LinearMap.sum_apply]
  exact hfib.trans (sum_wtProj H b hchev hhw hform y)

lemma cosetProj_of_mem (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) (K : b.support → ℕ) {w : Module.Dual ℂ H}
    (hw : w ∈ omegaFinset H V) (hK : cosetKey H b i Λ w = K)
    {y : V} (hy : y ∈ wtSub H V w) :
    cosetProj H b i Λ K y = y := by
  classical
  simp only [cosetProj, LinearMap.sum_apply]
  rw [Finset.sum_eq_single w
    (fun u _ hne => wtProj_of_mem_ne H b hchev hhw hform hne hy)
    (fun hn => absurd (Finset.mem_filter.mpr ⟨hw, hK⟩) hn),
    wtProj_of_mem H hy]

lemma cosetProj_of_mem_ne (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) {K : b.support → ℕ} {w : Module.Dual ℂ H}
    (hK : cosetKey H b i Λ w ≠ K) {y : V} (hy : y ∈ wtSub H V w) :
    cosetProj H b i Λ K y = 0 := by
  classical
  simp only [cosetProj, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun u hu =>
    wtProj_of_mem_ne H b hchev hhw hform
      (fun he => hK (by rw [← he]; exact (Finset.mem_filter.mp hu).2)) hy

lemma cosetProj_idem (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) (K₁ K₂ : b.support → ℕ) :
    cosetProj H b (V := V) i Λ K₁ * cosetProj H b (V := V) i Λ K₂ =
      if K₁ = K₂ then cosetProj H b (V := V) i Λ K₁ else 0 := by
  classical
  ext y
  simp only [Module.End.mul_apply]
  rw [← sum_wtProj H b hchev hhw hform (cosetProj H b i Λ K₁ (cosetProj H b i Λ K₂ y))]
  simp_rw [wtProj_cosetProj H b hchev hhw hform i]
  by_cases h : K₁ = K₂
  · subst h
    simp only [↓reduceIte]
    rw [← sum_wtProj H b hchev hhw hform (cosetProj H b i Λ K₁ y)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [wtProj_cosetProj H b hchev hhw hform i]
    split_ifs <;> rfl
  · simp only [h, ↓reduceIte, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    split_ifs with h1 h2
    · exact absurd (h1.2.symm.trans h2.2) h
    · rfl
    · rfl

lemma cosetKey_sub_simple (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (i j : b.support) {w : Module.Dual ℂ H} (hw : w ∈ omegaFinset H V) :
    cosetKey H b i Λ (w - (rootSystem H).root j.1) =
      if j = i then cosetKey H b i Λ w
      else fun k => cosetKey H b i Λ w k + if k = j then 1 else 0 := by
  classical
  let c : b.support → ℕ := fun k => wtCoord H b Λ w k + if k = j then 1 else 0
  have hc : wtCoord H b Λ (w - (rootSystem H).root j.1) = c :=
    wtCoord_eq_of_eq H b (by
      conv_lhs => rw [wtCoord_spec H b hchev hhw hw]
      simp [c, Nat.cast_add, add_smul, Finset.sum_add_distrib, sub_sub])
  funext k
  simp only [cosetKey, hc, c]
  by_cases hji : j = i
  · subst hji
    by_cases hki : k = j <;> simp [cosetKey, hki]
  · rw [if_neg hji]
    by_cases hki : k = i
    · subst hki; have hkj : k ≠ j := Ne.symm hji; simp [hkj]
    · simp [hki]

lemma cosetKey_add_self (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (i : b.support) {w : Module.Dual ℂ H} (_hw : w ∈ omegaFinset H V)
    (hw' : w + (rootSystem H).root i.1 ∈ omegaFinset H V) :
    cosetKey H b i Λ (w + (rootSystem H).root i.1) = cosetKey H b i Λ w := by
  have := cosetKey_sub_simple H b hchev hhw i i hw'
  have hsub : w + (rootSystem H).root i.1 - (rootSystem H).root i.1 = w := by abel
  rw [hsub, if_pos rfl] at this
  exact this.symm

lemma cosetProj_comm_hOp (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) (x : b.support → ℝ) (K : b.support → ℕ) :
    cosetProj H b (V := V) i Λ K * hOp H b Λ x =
      hOp H b Λ x * cosetProj H b (V := V) i Λ K := by
  classical
  ext y
  rw [← sum_wtProj H b hchev hhw hform y]
  simp_rw [map_sum, Module.End.mul_apply]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [hOp_of_mem H b hchev hhw hform x (wtProj_mem H w y), map_smul]
  by_cases hK : cosetKey H b i Λ w = K
  · rw [cosetProj_of_mem H b hchev hhw hform i K hw hK (wtProj_mem H w y),
      hOp_of_mem H b hchev hhw hform x (wtProj_mem H w y)]
  · rw [cosetProj_of_mem_ne H b hchev hhw hform i hK (wtProj_mem H w y), map_zero, smul_zero]

lemma cosetProj_comm_Eminus_self (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) (K : b.support → ℕ) :
    cosetProj H b (V := V) i Λ K * toEnd ℂ L V (Eminus i) =
      toEnd ℂ L V (Eminus i) * cosetProj H b (V := V) i Λ K := by
  classical
  ext y
  rw [← sum_wtProj H b hchev hhw hform y]
  simp_rw [map_sum, Module.End.mul_apply, toEnd_apply_apply]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hm : ⁅Eminus i, wtProj H w y⁆ ∈ wtSub H V (w - (rootSystem H).root i.1) := by
    exact lie_Eminus_mem_wtSub H b hchev i (wtProj_mem H w y)
  have hkey : cosetKey H b i Λ (w - (rootSystem H).root i.1) = cosetKey H b i Λ w := by
    simpa using cosetKey_sub_simple H b hchev hhw i i hw
  by_cases hK : cosetKey H b i Λ w = K
  · rw [cosetProj_of_mem H b hchev hhw hform i K hw hK (wtProj_mem H w y)]
    by_cases hm' : w - (rootSystem H).root i.1 ∈ omegaFinset H V
    · exact cosetProj_of_mem H b hchev hhw hform i K hm' (hkey.trans hK) hm
    · rw [eq_zero_of_mem_wtSub_of_notMem H hm' hm, map_zero]
  · rw [cosetProj_of_mem_ne H b hchev hhw hform i hK (wtProj_mem H w y), lie_zero]
    exact cosetProj_of_mem_ne H b hchev hhw hform i (hkey.symm ▸ hK) hm

lemma cosetProj_comm_Eplus_self (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) (K : b.support → ℕ) :
    cosetProj H b (V := V) i Λ K * toEnd ℂ L V (Eplus i) =
      toEnd ℂ L V (Eplus i) * cosetProj H b (V := V) i Λ K := by
  ext y
  rw [← sum_wtProj H b hchev hhw hform y]
  simp_rw [map_sum, Module.End.mul_apply, toEnd_apply_apply]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hm : ⁅Eplus i, wtProj H w y⁆ ∈ wtSub H V (w + (rootSystem H).root i.1) :=
    lie_Eplus_mem_wtSub H b hchev i (wtProj_mem H w y)
  by_cases hm' : w + (rootSystem H).root i.1 ∈ omegaFinset H V
  · have hkey := cosetKey_add_self H b hchev hhw i hw hm'
    by_cases hK : cosetKey H b i Λ w = K
    · rw [cosetProj_of_mem H b hchev hhw hform i K hw hK (wtProj_mem H w y),
        cosetProj_of_mem H b hchev hhw hform i K hm' (hkey.trans hK) hm]
    · rw [cosetProj_of_mem_ne H b hchev hhw hform i hK (wtProj_mem H w y), lie_zero,
        cosetProj_of_mem_ne H b hchev hhw hform i (hkey.symm ▸ hK) hm]
  · rw [eq_zero_of_mem_wtSub_of_notMem H hm' hm, map_zero]
    by_cases hK : cosetKey H b i Λ w = K
    · rw [cosetProj_of_mem H b hchev hhw hform i K hw hK (wtProj_mem H w y),
        eq_zero_of_mem_wtSub_of_notMem H hm' hm]
    · rw [cosetProj_of_mem_ne H b hchev hhw hform i hK (wtProj_mem H w y), lie_zero]

omit [LieModule.IsIrreducible ℂ L V] in
lemma cosetProj_comm_nilExp {A : Module.End ℂ V} {i : b.support} {K : b.support → ℕ}
    (hcomm : cosetProj H b (V := V) i Λ K * A = A * cosetProj H b (V := V) i Λ K)
    (N : ℕ) (s : ℂ) :
    cosetProj H b (V := V) i Λ K * nilExp N (s • A) =
      nilExp N (s • A) * cosetProj H b (V := V) i Λ K :=
  Commute.sum_right _ _ _ fun k _ =>
    (((show Commute (cosetProj H b i Λ K) A from hcomm).smul_right s).pow_right k).smul_right _

lemma exp_Eminus_conj_hOp (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) (x : b.support → ℝ) {c : ℝ} (hci : c = x i) (hc : c ≠ 0) :
    let N := Module.finrank ℂ V + 1
    nilExp N (((-c⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eminus i)) *
      (hOp H b Λ x + toEnd ℂ L V (Eminus i)) =
    hOp H b Λ x * nilExp N (((-c⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eminus i)) := by
  intro N
  have hN1 : 0 < N := Nat.succ_pos _
  have hN2 : 2 ≤ N := by
    have hpos : 0 < Module.finrank ℂ V :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨v₀, hhw.2.1⟩
    omega
  set A := ((c⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eminus i)
  have hEm_pow : toEnd ℂ L V (Eminus i) ^ N = 0 :=
    (toEnd_chevalley_pow_zero H b hchev hhw hform i).2
  have hA_pow : A ^ N = 0 := by rw [smul_pow, hEm_pow, smul_zero]
  have had1 : adEnd (toEnd ℂ L V (Eminus i)) (hOp H b Λ x) =
      (x i : ℂ) • toEnd ℂ L V (Eminus i) := by
    ext y
    rw [← sum_wtProj H b hchev hhw hform y]
    simp_rw [map_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    simp only [adEnd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, Module.End.mul_apply,
      toEnd_apply_apply, LinearMap.smul_apply,
      hOp_of_mem H b hchev hhw hform x (wtProj_mem H w y), lie_smul]
    have hm : ⁅Eminus i, wtProj H w y⁆ ∈ wtSub H V (w - (rootSystem H).root i.1) := by
      exact lie_Eminus_mem_wtSub H b hchev i (wtProj_mem H w y)
    rw [hOp_of_mem H b hchev hhw hform x hm, hEig_sub_simple H b hchev hhw x hw i, ← sub_smul]
    congr 1; push_cast; ring
  have hadA : adEnd A (hOp H b Λ x) = toEnd ℂ L V (Eminus i) := by
    have : adEnd A (hOp H b Λ x) = ((c⁻¹ : ℝ) : ℂ) • adEnd (toEnd ℂ L V (Eminus i)) (hOp H b Λ x) := by
      simp only [adEnd, A, LinearMap.coe_mk, AddHom.coe_mk, smul_sub,
        smul_mul_assoc, mul_smul_comm]
    rw [this, had1, smul_smul, ← hci]
    have hmul : ((c⁻¹ : ℝ) : ℂ) * (c : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hc
    rw [hmul, one_smul]
  have hadA2 : adEnd A (toEnd ℂ L V (Eminus i)) = 0 := by
    ext z; simp [adEnd, A]
  have hconj := nilExp_conj_of_ad_cube_zero N hN2 hA_pow (X := hOp H b Λ x)
    (by rw [hadA, hadA2, map_zero])
  rw [hadA, hadA2, smul_zero, add_zero] at hconj
  have hnegA : -A = ((-c⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eminus i) := by
    rw [Complex.ofReal_neg, neg_smul]
  have hinv : nilExp N (-A) * nilExp N A = 1 := by
    have h1 := nilExp_smul_mul_neg N hN1 hEm_pow (-((c⁻¹ : ℝ) : ℂ))
    simpa only [A, neg_smul, neg_neg] using h1
  rw [hnegA] at hinv
  rw [← hconj, hnegA, ← mul_assoc, ← mul_assoc, hinv, one_mul]

lemma exp_Eplus_conj_hOp_add_fOp (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) (x : b.support → ℝ) :
    let N := Module.finrank ℂ V + 1
    let c : ℂ := (x i : ℂ)
    nilExp N ((-c) • toEnd ℂ L V (Eplus i)) * (hOp H b Λ x + fOp Eminus) *
      nilExp N (c • toEnd ℂ L V (Eplus i)) =
    hOp H b Λ (sAct H b i x) + fOp Eminus -
      ((corootCoeff H b i.1 i₀ : ℂ) * c) • (1 : Module.End ℂ V) := by
  intro N c
  have hN2 : 2 ≤ N := by
    have hpos : 0 < Module.finrank ℂ V :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨v₀, hhw.2.1⟩
    omega
  set e := toEnd ℂ L V (Eplus i)
  set A := (-c) • e
  have hEp_pow : e ^ N = 0 := (toEnd_chevalley_pow_zero H b hchev hhw hform i).1
  have hA_pow : A ^ N = 0 := by rw [smul_pow, hEp_pow, smul_zero]
  have hade_h : adEnd e (hOp H b Λ x) = (-c) • e := by
    ext y
    rw [← sum_wtProj H b hchev hhw hform y]
    simp_rw [map_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    simp only [adEnd, e, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
      Module.End.mul_apply, toEnd_apply_apply, LinearMap.smul_apply,
      hOp_of_mem H b hchev hhw hform x (wtProj_mem H w y), lie_smul]
    have hm : ⁅Eplus i, wtProj H w y⁆ ∈ wtSub H V (w + (rootSystem H).root i.1) :=
      lie_Eplus_mem_wtSub H b hchev i (wtProj_mem H w y)
    by_cases hm' : w + (rootSystem H).root i.1 ∈ omegaFinset H V
    · have hadd : hEig H b Λ x (w + (rootSystem H).root i.1) = hEig H b Λ x w + x i := by
        have := hEig_sub_simple H b hchev hhw x hm' i
        have hs : w + (rootSystem H).root i.1 - (rootSystem H).root i.1 = w := by abel
        rw [hs] at this; linarith
      rw [hOp_of_mem H b hchev hhw hform x hm, hadd, ← sub_smul]
      congr 1; simp [c]
    · simp [eq_zero_of_mem_wtSub_of_notMem H hm' hm]
  have hade_f : adEnd e (fOp Eminus) = toEnd ℂ L V (coroot i.1.1 : L) := by
    classical
    simp only [fOp, map_sum]
    rw [Finset.sum_eq_single i]
    · ext y
      simp only [adEnd, e, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
        Module.End.mul_apply, toEnd_apply_apply, ← (hchev i).2.2, lie_lie]
    · intro j _ hji
      ext y
      have h0 : ⁅Eplus i, Eminus j⁆ = 0 := chevalley_bracket_ne H b hchev hji.symm
      have := lie_lie (Eplus i) (Eminus j) y
      rw [h0, zero_lie, eq_comm, sub_eq_zero] at this
      simp [adEnd, e, this]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hade_cor : adEnd e (toEnd ℂ L V (coroot i.1.1 : L)) = (-2 : ℂ) • e := by
    ext y
    have hlie : ⁅Eplus i, (coroot i.1.1 : L)⁆ = (-2 : ℂ) • Eplus i := by
      have hce : ⁅(coroot i.1.1 : L), Eplus i⁆ =
          ((rootSystem H).root i.1) (coroot i.1.1) • Eplus i :=
        lie_eq_smul_of_mem_rootSpace (hchev i).1 (coroot i.1.1)
      have h2 : ((rootSystem H).root i.1) (coroot i.1.1) = 2 :=
        (rootSystem H).coroot_root_two i.1
      rw [← lie_skew, hce, h2, neg_smul]
    have := lie_lie (Eplus i) (coroot i.1.1 : L) y
    rw [hlie, smul_lie] at this
    simpa [adEnd, e] using this.symm
  have hadA_scale : ∀ X, adEnd A X = (-c) • adEnd e X := fun X => by
    simp only [adEnd, A, LinearMap.coe_mk, AddHom.coe_mk, smul_sub, smul_mul_assoc, mul_smul_comm]
  have had1 : adEnd A (hOp H b Λ x + fOp Eminus) =
      (c * c) • e + (-c) • toEnd ℂ L V (coroot i.1.1 : L) := by
    rw [map_add, hadA_scale, hadA_scale, hade_h, hade_f, smul_smul, neg_mul_neg]
  have hade_e : adEnd e e = 0 := by simp [adEnd]
  have had2 : adEnd A (adEnd A (hOp H b Λ x + fOp Eminus)) =
      ((-2 : ℂ) * (c * c)) • e := by
    rw [had1, map_add, hadA_scale, hadA_scale, map_smul, map_smul, hade_e, hade_cor,
      smul_zero, smul_zero, zero_add, smul_smul, smul_smul]
    congr 1; ring
  have had3 : adEnd A (adEnd A (adEnd A (hOp H b Λ x + fOp Eminus))) = 0 := by
    rw [had2, hadA_scale, map_smul, hade_e, smul_zero, smul_zero]
  have hnegA : -A = c • e := by simp [A, neg_smul]
  have hconj := nilExp_conj_of_ad_cube_zero N hN2 hA_pow (X := hOp H b Λ x + fOp Eminus) had3
  have had2' : adEnd A ((c * c) • e + (-c) • toEnd ℂ L V (coroot i.1.1 : L)) =
      ((-2 : ℂ) * (c * c)) • e := by rw [← had1, had2]
  rw [hnegA, had1, had2', smul_smul] at hconj
  have hcancel : (hOp H b Λ x + fOp Eminus) +
      ((c * c) • e + (-c) • toEnd ℂ L V (coroot i.1.1 : L)) +
      ((2 : ℂ)⁻¹ * (-2 * (c * c))) • e =
      hOp H b Λ x + (-c) • toEnd ℂ L V (coroot i.1.1 : L) + fOp Eminus := by
    have : (2 : ℂ)⁻¹ * (-2 * (c * c)) = -(c * c) := by ring
    rw [this]; module
  rw [hcancel] at hconj
  rw [hconj]
  suffices hh : hOp H b Λ x + (-c) • toEnd ℂ L V (coroot i.1.1 : L) =
      hOp H b Λ (sAct H b i x) - ((corootCoeff H b i.1 i₀ : ℂ) * c) • (1 : Module.End ℂ V) by
    rw [hh]; abel
  ext y
  rw [← sum_wtProj H b hchev hhw hform y]
  simp_rw [map_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    toEnd_apply_apply, hOp_of_mem H b hchev hhw hform x (wtProj_mem H w y),
    hOp_of_mem H b hchev hhw hform (sAct H b i x) (wtProj_mem H w y),
    (wtProj_mem H w y) (coroot i.1.1),
    hEig_sAct H b hchev hhw i x hw, smul_smul, ← add_smul, ← sub_smul]
  rw [show w (coroot i.1.1) = (kappa H b i₀ Λ w i.1 : ℂ) from
    (kappa_cast_eq H b hchev hhw hw i.1).symm]
  congr 1; simp [c]; ring

lemma exp_Eplus_conj_hOp_add_Eminus (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) (x : b.support → ℝ) :
    let N := Module.finrank ℂ V + 1
    let c : ℂ := (x i : ℂ)
    nilExp N ((-c) • toEnd ℂ L V (Eplus i)) * (hOp H b Λ x + toEnd ℂ L V (Eminus i)) *
      nilExp N (c • toEnd ℂ L V (Eplus i)) =
    hOp H b Λ (sAct H b i x) + toEnd ℂ L V (Eminus i) -
      ((corootCoeff H b i.1 i₀ : ℂ) * c) • (1 : Module.End ℂ V) := by
  classical
  intro N c
  have hfull := exp_Eplus_conj_hOp_add_fOp H b hchev hhw hform i x
  set fRest : Module.End ℂ V := ∑ j ∈ Finset.univ.erase i, toEnd ℂ L V (Eminus j)
  have hf_split : fOp Eminus = toEnd ℂ L V (Eminus i) + fRest := by
    simp [fOp, fRest]
  have hf_comm : Commute (nilExp N ((-c) • toEnd ℂ L V (Eplus i))) fRest := by
    refine Commute.sum_left _ _ _ fun k _ => (Commute.sum_right _ _ _ fun j hj => ?_).pow_left k
      |>.smul_left _
    refine (show Commute (toEnd ℂ L V (Eplus i)) (toEnd ℂ L V (Eminus j)) from ?_).smul_left _
    ext y
    have h0 := chevalley_bracket_ne H b hchev (Finset.ne_of_mem_erase hj).symm
    have := lie_lie (Eplus i) (Eminus j) y
    rw [h0, zero_lie, eq_comm, sub_eq_zero] at this
    exact this
  have hinv : nilExp N ((-c) • toEnd ℂ L V (Eplus i)) * nilExp N (c • toEnd ℂ L V (Eplus i)) = 1 := by
    simpa using nilExp_smul_mul_neg N (Nat.succ_pos _)
      (toEnd_chevalley_pow_zero H b hchev hhw hform i).1 (-c)
  have hf_conj : nilExp N ((-c) • toEnd ℂ L V (Eplus i)) * fRest *
      nilExp N (c • toEnd ℂ L V (Eplus i)) = fRest := by
    rw [hf_comm.eq, mul_assoc, hinv, mul_one]
  dsimp only at hfull
  rw [hf_split, ← add_assoc, mul_add (nilExp N ((-c) • toEnd ℂ L V (Eplus i))), add_mul, hf_conj] at hfull
  have : nilExp N ((-c) • toEnd ℂ L V (Eplus i)) * (hOp H b Λ x + toEnd ℂ L V (Eminus i)) *
      nilExp N (c • toEnd ℂ L V (Eplus i)) =
      (hOp H b Λ (sAct H b i x) + (toEnd ℂ L V (Eminus i) + fRest) -
        ((corootCoeff H b i.1 i₀ : ℂ) * c) • (1 : Module.End ℂ V)) - fRest :=
    eq_sub_of_add_eq hfull
  rw [this]; abel

/-- Subspace of endomorphisms mapping `cosetSub K₁` into `cosetSub K₂`, with its Sylvester map. -/
noncomputable def blockSub (i : b.support) (Λ : Module.Dual ℂ H) (K₁ K₂ : b.support → ℕ) :
    Submodule ℂ (Module.End ℂ V) where
  carrier := {T | cosetProj H b i Λ K₂ * T * cosetProj H b i Λ K₁ = T}
  zero_mem' := by simp
  add_mem' {T₁ T₂} h₁ h₂ := by
    change cosetProj H b i Λ K₂ * (T₁ + T₂) * cosetProj H b i Λ K₁ = T₁ + T₂
    rw [mul_add, add_mul, h₁, h₂]
  smul_mem' c {T} h := by
    change cosetProj H b i Λ K₂ * (c • T) * cosetProj H b i Λ K₁ = c • T
    rw [mul_smul_comm, smul_mul_assoc]; exact congr_arg (c • ·) h

noncomputable def sylvMap (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) (K₁ K₂ : b.support → ℕ) (x : b.support → ℝ) :
    Module.End ℂ (blockSub H b (V := V) i Λ K₁ K₂) where
  toFun T :=
    ⟨(hOp H b Λ x + toEnd ℂ L V (Eminus i)) * T.1 -
        T.1 * (hOp H b Λ x + toEnd ℂ L V (Eminus i)), by
      have hT : cosetProj H b i Λ K₂ * T.1 * cosetProj H b i Λ K₁ = T.1 := T.2
      have hc : ∀ K, cosetProj H b (V := V) i Λ K * (hOp H b Λ x + toEnd ℂ L V (Eminus i)) =
          (hOp H b Λ x + toEnd ℂ L V (Eminus i)) * cosetProj H b (V := V) i Λ K := fun K => by
        rw [mul_add, add_mul, cosetProj_comm_hOp H b hchev hhw hform i x K,
          cosetProj_comm_Eminus_self H b hchev hhw hform i K]
      set A := hOp H b Λ x + toEnd ℂ L V (Eminus i)
      calc cosetProj H b i Λ K₂ * (A * T.1 - T.1 * A) * cosetProj H b i Λ K₁
          = (cosetProj H b i Λ K₂ * A) * T.1 * cosetProj H b i Λ K₁ -
              cosetProj H b i Λ K₂ * T.1 * (A * cosetProj H b i Λ K₁) := by
              simp [mul_sub, sub_mul, mul_assoc]
        _ = A * (cosetProj H b i Λ K₂ * T.1 * cosetProj H b i Λ K₁) -
              (cosetProj H b i Λ K₂ * T.1 * cosetProj H b i Λ K₁) * A := by
              rw [hc K₂, ← hc K₁]; simp [mul_assoc]
        _ = A * T.1 - T.1 * A := by rw [hT]⟩
  map_add' T₁ T₂ := Subtype.ext (by simp [mul_add, add_mul]; abel)
  map_smul' c T := Subtype.ext (by simp [smul_sub])

lemma sylvMap_bijective_of_generic (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) {K₁ K₂ : b.support → ℕ} (hK : K₁ ≠ K₂)
    {x : b.support → ℝ} (hx : IsGeneric H b V Λ x) :
    Function.Bijective (sylvMap H b hchev hhw hform i K₁ K₂ x) := by
  rw [← Module.End.isUnit_iff, LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro ⟨T, hT⟩ h0
  apply Subtype.ext
  have heq : (hOp H b Λ x + toEnd ℂ L V (Eminus i)) * T =
      T * (hOp H b Λ x + toEnd ℂ L V (Eminus i)) :=
    sub_eq_zero.mp (congr_arg Subtype.val h0)
  have hci : x i ≠ 0 := by
    have := hx.1 i.1 ((mem_posRoots H b).mpr (b.isPos_of_mem_support i.2))
    rwa [evalRoot_simple] at this
  let N := Module.finrank ℂ V + 1
  set E := nilExp N (((-(x i)⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eminus i))
  set Einv := nilExp N ((((x i)⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eminus i))
  have hEE : E * Einv = 1 := by
    simpa [E, Einv, neg_smul] using nilExp_smul_mul_neg N (Nat.succ_pos _)
      (toEnd_chevalley_pow_zero H b hchev hhw hform i).2 (((-(x i)⁻¹ : ℝ) : ℂ))
  have hEE' : Einv * E = 1 := by
    simpa [E, Einv, neg_smul] using nilExp_smul_mul_neg N (Nat.succ_pos _)
      (toEnd_chevalley_pow_zero H b hchev hhw hform i).2 ((((x i)⁻¹ : ℝ) : ℂ))
  have hconj : E * (hOp H b Λ x + toEnd ℂ L V (Eminus i)) = hOp H b Λ x * E := by
    simpa [E, N] using exp_Eminus_conj_hOp H b hchev hhw hform i x rfl hci
  set T' := E * T * Einv
  have hT'_comm : hOp H b Λ x * T' = T' * hOp H b Λ x := by
    calc hOp H b Λ x * (E * T * Einv)
        = (hOp H b Λ x * E) * T * Einv := by simp [mul_assoc]
      _ = E * ((hOp H b Λ x + toEnd ℂ L V (Eminus i)) * T) * Einv := by
          rw [← hconj]; simp [mul_assoc]
      _ = E * T * (Einv * E) * (hOp H b Λ x + toEnd ℂ L V (Eminus i)) * Einv := by
          rw [heq, hEE']; simp [mul_assoc]
      _ = E * T * Einv * (hOp H b Λ x * E * Einv) := by
          rw [← hconj]; simp [mul_assoc]
      _ = (E * T * Einv) * hOp H b Λ x := by rw [mul_assoc (hOp H b Λ x), hEE, mul_one]
  have hT'_block : cosetProj H b i Λ K₂ * T' * cosetProj H b i Λ K₁ = T' := by
    have hc1 := cosetProj_comm_nilExp H b
      (cosetProj_comm_Eminus_self H b hchev hhw hform i K₁) N (((x i)⁻¹ : ℝ) : ℂ)
    have hc2 := cosetProj_comm_nilExp H b
      (cosetProj_comm_Eminus_self H b hchev hhw hform i K₂) N (((-(x i)⁻¹ : ℝ) : ℂ))
    calc cosetProj H b i Λ K₂ * (E * T * Einv) * cosetProj H b i Λ K₁
        = (cosetProj H b i Λ K₂ * E) * T * (Einv * cosetProj H b i Λ K₁) := by
            simp [mul_assoc]
      _ = E * (cosetProj H b i Λ K₂ * T * cosetProj H b i Λ K₁) * Einv := by
            change (cosetProj H b i Λ K₂ * nilExp N (((-(x i)⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eminus i))) *
              T * (nilExp N ((((x i)⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eminus i)) * cosetProj H b i Λ K₁) = _
            rw [hc2, ← hc1]; simp [E, Einv, mul_assoc]
      _ = T' := by rw [hT]
  have hT'0 : T' = 0 := by
    classical
    ext y
    rw [LinearMap.zero_apply, ← sum_wtProj H b hchev hhw hform y, map_sum]
    refine Finset.sum_eq_zero fun w₁ hw₁ => ?_
    by_cases hK1 : cosetKey H b i Λ w₁ = K₁
    · rw [← sum_wtProj H b hchev hhw hform (T' (wtProj H w₁ y))]
      refine Finset.sum_eq_zero fun w₂ hw₂ => ?_
      by_cases hK2 : cosetKey H b i Λ w₂ = K₂
      · have hne : w₂ ≠ w₁ := fun h => hK (hK1.symm.trans (h ▸ hK2))
        have happ := congr_arg (fun S : Module.End ℂ V => wtProj H w₂ (S (wtProj H w₁ y))) hT'_comm
        simp only [Module.End.mul_apply, wtProj_hOp H b hchev hhw hform x w₂,
          hOp_of_mem H b hchev hhw hform x (wtProj_mem H w₁ y), map_smul] at happ
        have hzero : (hEig H b Λ x w₂ - hEig H b Λ x w₁ : ℂ) •
            wtProj H w₂ (T' (wtProj H w₁ y)) = 0 := by rw [sub_smul, happ, sub_self]
        exact (smul_eq_zero.mp hzero).resolve_left
          (by exact_mod_cast sub_ne_zero.mpr (hx.2 w₂ hw₂ w₁ hw₁ hne))
      · rw [← hT'_block]
        simp only [Module.End.mul_apply, wtProj_cosetProj H b hchev hhw hform i]
        exact if_neg fun h => hK2 h.2
    · rw [← hT'_block]
      simp [Module.End.mul_apply, cosetProj_of_mem_ne H b hchev hhw hform i hK1 (wtProj_mem H w₁ y)]
  calc T = (Einv * E) * T * (Einv * E) := by rw [hEE', one_mul, mul_one]
    _ = Einv * T' * E := by simp [T', mul_assoc]
    _ = 0 := by simp [hT'0]

lemma hEig_eq_coset_of_zero {x₀ : b.support → ℝ} {i : b.support} (hxi : x₀ i = 0)
    (w : Module.Dual ℂ H) :
    hEig H b Λ x₀ w = -(∑ j : b.support, (cosetKey H b i Λ w j : ℝ) * x₀ j) := by
  classical
  simp only [hEig, cosetKey]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · subst hji; simp [hxi]
  · simp [hji]

lemma sylvMap_bijective_of_wall (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) {K₁ K₂ : b.support → ℕ}
    {x₀ : b.support → ℝ} (hxi : x₀ i = 0)
    (hsep : -(∑ j : b.support, (K₂ j : ℝ) * x₀ j) ≠ -(∑ j : b.support, (K₁ j : ℝ) * x₀ j)) :
    Function.Bijective (sylvMap H b hchev hhw hform i K₁ K₂ x₀) := by
  rw [← Module.End.isUnit_iff, LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro ⟨T, hT⟩ h0
  apply Subtype.ext
  set μ₁ : ℝ := -(∑ j : b.support, (K₁ j : ℝ) * x₀ j)
  set μ₂ : ℝ := -(∑ j : b.support, (K₂ j : ℝ) * x₀ j)
  have hh_proj : ∀ (K : b.support → ℕ),
      hOp H b Λ x₀ * cosetProj H b (V := V) i Λ K =
        ((-(∑ j : b.support, (K j : ℝ) * x₀ j) : ℝ) : ℂ) • cosetProj H b (V := V) i Λ K := by
    classical
    intro K; ext y
    simp only [cosetProj, Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hOp_of_mem H b hchev hhw hform x₀ (wtProj_mem H w y),
      hEig_eq_coset_of_zero H b hxi w, (Finset.mem_filter.mp hw).2]
  have hhT1 : T * hOp H b Λ x₀ = (μ₁ : ℂ) • T := by
    calc T * hOp H b Λ x₀
        = (cosetProj H b i Λ K₂ * T * cosetProj H b i Λ K₁) * hOp H b Λ x₀ := by rw [hT]
      _ = cosetProj H b i Λ K₂ * T * (cosetProj H b i Λ K₁ * hOp H b Λ x₀) := by rw [mul_assoc]
      _ = (μ₁ : ℂ) • (cosetProj H b i Λ K₂ * T * cosetProj H b i Λ K₁) := by
            rw [cosetProj_comm_hOp H b hchev hhw hform i x₀ K₁, hh_proj K₁, mul_smul_comm]
      _ = (μ₁ : ℂ) • T := by rw [hT]
  have hhT2 : hOp H b Λ x₀ * T = (μ₂ : ℂ) • T := by
    calc hOp H b Λ x₀ * T
        = hOp H b Λ x₀ * (cosetProj H b i Λ K₂ * T * cosetProj H b i Λ K₁) := by rw [hT]
      _ = (hOp H b Λ x₀ * cosetProj H b i Λ K₂) * T * cosetProj H b i Λ K₁ := by simp only [mul_assoc]
      _ = (μ₂ : ℂ) • T := by
            rw [hh_proj K₂, smul_mul_assoc, smul_mul_assoc]; exact congr_arg ((μ₂ : ℂ) • ·) hT
  have heq := congr_arg Subtype.val h0
  change (hOp H b Λ x₀ + toEnd ℂ L V (Eminus i)) * T -
    T * (hOp H b Λ x₀ + toEnd ℂ L V (Eminus i)) = 0 at heq
  rw [add_mul, mul_add, hhT2, hhT1] at heq
  set δ : ℂ := (μ₂ : ℂ) - (μ₁ : ℂ)
  have hδ : δ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hsep)
  have hadT : adEnd (toEnd ℂ L V (Eminus i)) T = (-δ) • T := by
    change toEnd ℂ L V (Eminus i) * T - T * toEnd ℂ L V (Eminus i) = (-δ) • T
    have : (toEnd ℂ L V (Eminus i) * T - T * toEnd ℂ L V (Eminus i)) + δ • T = 0 := by
      rw [sub_smul]; abel_nf at heq ⊢; exact heq
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left this
  let N := Module.finrank ℂ V + 1
  have hpowN : (toEnd ℂ L V (Eminus i)) ^ N = 0 :=
    (toEnd_chevalley_pow_zero H b hchev hhw hform i).2
  have hiter : ∀ k : ℕ, (adEnd (toEnd ℂ L V (Eminus i)) ^ k) T = ((-δ) ^ k) • T := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hadT, smul_smul, pow_succ]
  have hvan : (adEnd (toEnd ℂ L V (Eminus i)) ^ (2 * N)) T = 0 := by
    rw [adEnd_pow_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = 2 * N := Finset.mem_antidiagonal.mp hp
    have pow_ge : ∀ m, N ≤ m → (toEnd ℂ L V (Eminus i)) ^ m = 0 := fun m hm => by
      rcases Nat.exists_eq_add_of_le hm with ⟨d, rfl⟩; rw [pow_add, hpowN, zero_mul]
    by_cases h1 : N ≤ p.1
    · simp [pow_ge p.1 h1]
    · simp [pow_ge p.2 (by omega)]
  rw [hiter (2 * N)] at hvan
  exact (smul_eq_zero.mp hvan).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr hδ))

/-- Inverse of `sylvMap` (or `0` when not bijective). -/
noncomputable def sylvInv (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) (K₁ K₂ : b.support → ℕ) (x : b.support → ℝ)
    (R : blockSub H b (V := V) i Λ K₁ K₂) : blockSub H b (V := V) i Λ K₁ K₂ :=
  letI := Classical.propDecidable
  if h : Function.Bijective (sylvMap H b hchev hhw hform i K₁ K₂ x) then
    (LinearEquiv.ofBijective _ h).symm R
  else 0

lemma sylvMap_sylvInv (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) (K₁ K₂ : b.support → ℕ) (x : b.support → ℝ)
    (hbij : Function.Bijective (sylvMap H b hchev hhw hform i K₁ K₂ x))
    (R : blockSub H b (V := V) i Λ K₁ K₂) :
    sylvMap H b hchev hhw hform i K₁ K₂ x (sylvInv H b hchev hhw hform i K₁ K₂ x R) = R := by
  simp only [sylvInv, dif_pos hbij]
  exact (LinearEquiv.ofBijective _ hbij).apply_symm_apply R

noncomputable def fRest {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
    {b : (rootSystem H).Base} (Eminus : b.support → L) (i : b.support) : Module.End ℂ V :=
  ∑ j ∈ Finset.univ.erase i, toEnd ℂ L V (Eminus j)

lemma fRest_coset_step (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) {K₁ K₂ : b.support → ℕ} (hne : cosetHt H b i K₂ ≠ cosetHt H b i K₁ + 1) :
    cosetProj H b (V := V) i Λ K₂ * fRest Eminus i * cosetProj H b (V := V) i Λ K₁ = 0 := by
  classical
  ext y
  rw [LinearMap.zero_apply, ← sum_wtProj H b hchev hhw hform y, map_sum]
  refine Finset.sum_eq_zero fun w₁ hw₁ => ?_
  simp only [Module.End.mul_apply]
  classical
  by_cases hK1 : cosetKey H b i Λ w₁ = K₁
  · rw [cosetProj_of_mem H b hchev hhw hform i K₁ hw₁ hK1 (wtProj_mem H w₁ y)]
    simp only [fRest, LinearMap.sum_apply, toEnd_apply_apply, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hm : ⁅Eminus j, wtProj H w₁ y⁆ ∈ wtSub H V (w₁ - (rootSystem H).root j.1) := by
      exact lie_Eminus_mem_wtSub H b hchev j (wtProj_mem H w₁ y)
    have hkey : cosetKey H b i Λ (w₁ - (rootSystem H).root j.1) =
        fun k => K₁ k + if k = j then 1 else 0 := by
      rw [cosetKey_sub_simple H b hchev hhw i j hw₁, if_neg hji, hK1]
    have hht : cosetHt H b i (cosetKey H b i Λ (w₁ - (rootSystem H).root j.1)) =
        cosetHt H b i K₁ + 1 := by
      rw [hkey]; simp only [cosetHt, Finset.sum_add_distrib, Finset.sum_ite_eq', hj, ↓reduceIte]
    exact cosetProj_of_mem_ne H b hchev hhw hform i (fun he => hne (by rwa [he] at hht)) hm
  · simp [cosetProj_of_mem_ne H b hchev hhw hform i hK1 (wtProj_mem H w₁ y)]

/-- Recursive blocks `vBlock i x K₂ d K₁ ∈ blockSub K₁ K₂` of `vOp i x`. -/
noncomputable def vBlock (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) (x : b.support → ℝ) (K₂ : b.support → ℕ) :
    ℕ → ∀ K₁ : b.support → ℕ, blockSub H b (V := V) i Λ K₁ K₂
  | 0, K₁ =>
    if h : K₂ = K₁ then
      ⟨cosetProj H b i Λ K₁, by
        subst h
        change cosetProj H b (V := V) i Λ K₂ * cosetProj H b (V := V) i Λ K₂ *
          cosetProj H b (V := V) i Λ K₂ = cosetProj H b (V := V) i Λ K₂
        have hid : cosetProj H b (V := V) i Λ K₂ * cosetProj H b (V := V) i Λ K₂ =
            cosetProj H b (V := V) i Λ K₂ := by
          simpa using cosetProj_idem H b (V := V) hchev hhw hform i K₂ K₂
        rw [hid, hid]⟩
    else 0
  | d + 1, K₁ =>
    sylvInv H b hchev hhw hform i K₁ K₂ x
      ⟨∑ Km ∈ (cosetFinset H b V i Λ).filter
          (fun Km => cosetHt H b i Km = cosetHt H b i K₁ + 1),
          (vBlock hchev hhw hform i x K₂ d Km).1 * fRest Eminus i * cosetProj H b i Λ K₁, by
        change cosetProj H b i Λ K₂ * (∑ Km ∈ _, _) * cosetProj H b i Λ K₁ = _
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun Km _ => ?_
        have hvb := (vBlock hchev hhw hform i x K₂ d Km).2
        have hidem1 : cosetProj H b (V := V) i Λ K₁ * cosetProj H b (V := V) i Λ K₁ =
            cosetProj H b (V := V) i Λ K₁ := by
          simp [cosetProj_idem H b hchev hhw hform i]
        calc cosetProj H b i Λ K₂ *
              ((vBlock hchev hhw hform i x K₂ d Km).1 * fRest Eminus i *
                cosetProj H b i Λ K₁) * cosetProj H b i Λ K₁
            = (cosetProj H b i Λ K₂ * (vBlock hchev hhw hform i x K₂ d Km).1) *
                fRest Eminus i * (cosetProj H b i Λ K₁ * cosetProj H b i Λ K₁) := by
                simp [mul_assoc]
          _ = (vBlock hchev hhw hform i x K₂ d Km).1 * fRest Eminus i *
                cosetProj H b i Λ K₁ := by
                rw [hidem1]
                have h2 : cosetProj H b i Λ K₂ * (vBlock hchev hhw hform i x K₂ d Km).1 =
                    (vBlock hchev hhw hform i x K₂ d Km).1 := by
                  conv_lhs => arg 2; rw [← hvb]
                  have hidem2 : cosetProj H b (V := V) i Λ K₂ * cosetProj H b (V := V) i Λ K₂ =
                      cosetProj H b (V := V) i Λ K₂ := by
                    simp [cosetProj_idem H b hchev hhw hform i]
                  rw [← mul_assoc, ← mul_assoc, hidem2, hvb]
                rw [h2]⟩

noncomputable def vOp (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) (x : b.support → ℝ) : Module.End ℂ V :=
  ∑ K₁ ∈ cosetFinset H b V i Λ, ∑ K₂ ∈ cosetFinset H b V i Λ,
    (vBlock H b hchev hhw hform i x K₂ (cosetHt H b i K₂ - cosetHt H b i K₁) K₁).1

lemma cosetProj_vOp_cosetProj (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) (x : b.support → ℝ)
    {K₁ K₂ : b.support → ℕ}
    (hK₁ : K₁ ∈ cosetFinset H b V i Λ) (hK₂ : K₂ ∈ cosetFinset H b V i Λ) :
    cosetProj H b i Λ K₂ * vOp H b hchev hhw hform i x * cosetProj H b i Λ K₁ =
      (vBlock H b hchev hhw hform i x K₂ (cosetHt H b i K₂ - cosetHt H b i K₁) K₁).1 := by
  classical
  have hleft : ∀ {A B C : b.support → ℕ} (T : blockSub H b (V := V) i Λ A B),
      cosetProj H b i Λ C * T.1 = if C = B then T.1 else 0 := by
    intro A B C T
    conv_lhs => arg 2; rw [← T.2]
    rw [← mul_assoc, ← mul_assoc, cosetProj_idem H b hchev hhw hform i]
    split_ifs with h
    · subst h; exact T.2
    · simp
  have hright : ∀ {A B C : b.support → ℕ} (T : blockSub H b (V := V) i Λ A B),
      T.1 * cosetProj H b i Λ C = if A = C then T.1 else 0 := by
    intro A B C T
    conv_lhs => arg 1; rw [← T.2]
    rw [mul_assoc, cosetProj_idem H b hchev hhw hform i]
    split_ifs with h
    · subst h; exact T.2
    · simp
  simp only [vOp, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_eq_single K₁ (fun A _ hne =>
      Finset.sum_eq_zero fun B _ => by
        rw [mul_assoc, hright, if_neg hne, mul_zero])
    (fun h => absurd hK₁ h)]
  rw [Finset.sum_eq_single K₂ (fun B _ hne => by
      rw [hleft, if_neg hne.symm, zero_mul])
    (fun h => absurd hK₂ h)]
  exact (vBlock H b hchev hhw hform i x K₂ _ K₁).2

lemma vOp_intertwine (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) {x : b.support → ℝ} (hx : IsGeneric H b V Λ x) :
    vOp H b hchev hhw hform i x * (hOp H b Λ x + fOp Eminus) =
      (hOp H b Λ x + toEnd ℂ L V (Eminus i)) * vOp H b hchev hhw hform i x := by
  classical
  set Vop := vOp H b hchev hhw hform i x
  set A := hOp H b Λ x + toEnd ℂ L V (Eminus i)
  have hf_split : hOp H b Λ x + fOp Eminus = A + fRest Eminus i := by
    simp [A, fOp, fRest, add_assoc]
  have hcA : ∀ K, cosetProj H b (V := V) i Λ K * A = A * cosetProj H b (V := V) i Λ K := fun K => by
    simp [A, mul_add, add_mul, cosetProj_comm_hOp H b hchev hhw hform i x K,
      cosetProj_comm_Eminus_self H b hchev hhw hform i K]
  suffices hblock : ∀ K₁ ∈ cosetFinset H b V i Λ, ∀ K₂ ∈ cosetFinset H b V i Λ,
      cosetProj H b i Λ K₂ * (A * Vop - Vop * A) * cosetProj H b i Λ K₁ =
        cosetProj H b i Λ K₂ * (Vop * fRest Eminus i) * cosetProj H b i Λ K₁ by
    have hdiff : A * Vop - Vop * A = Vop * fRest Eminus i := by
      ext y
      rw [← sum_cosetProj H b hchev hhw hform i ((A * Vop - Vop * A) y),
        ← sum_cosetProj H b hchev hhw hform i ((Vop * fRest (V := V) Eminus i) y)]
      refine Finset.sum_congr rfl fun K₂ hK₂ => ?_
      conv_lhs => arg 2; arg 2; rw [← sum_cosetProj H b hchev hhw hform i y]
      conv_rhs => arg 2; arg 2; rw [← sum_cosetProj H b hchev hhw hform i y]
      simp_rw [map_sum]
      exact Finset.sum_congr rfl fun K₁ hK₁ =>
        congr_arg (fun T : Module.End ℂ V => T y) (hblock K₁ hK₁ K₂ hK₂)
    rw [hf_split, mul_add, ← hdiff]; abel
  intro K₁ hK₁ K₂ hK₂
  set B := vBlock H b hchev hhw hform i x K₂ (cosetHt H b i K₂ - cosetHt H b i K₁) K₁
  have hlhs : cosetProj H b i Λ K₂ * (A * Vop - Vop * A) * cosetProj H b i Λ K₁ =
      (sylvMap H b hchev hhw hform i K₁ K₂ x B).1 := by
    have hB : cosetProj H b i Λ K₂ * Vop * cosetProj H b i Λ K₁ = B.1 :=
      cosetProj_vOp_cosetProj H b hchev hhw hform i x hK₁ hK₂
    calc cosetProj H b i Λ K₂ * (A * Vop - Vop * A) * cosetProj H b i Λ K₁
        = (cosetProj H b i Λ K₂ * A) * Vop * cosetProj H b i Λ K₁ -
            cosetProj H b i Λ K₂ * Vop * (A * cosetProj H b i Λ K₁) := by
            simp [mul_sub, sub_mul, mul_assoc]
      _ = A * (cosetProj H b i Λ K₂ * Vop * cosetProj H b i Λ K₁) -
            (cosetProj H b i Λ K₂ * Vop * cosetProj H b i Λ K₁) * A := by
            rw [hcA K₂, ← hcA K₁]; simp [mul_assoc]
      _ = A * B.1 - B.1 * A := by rw [hB]
  have hrhs : cosetProj H b i Λ K₂ * (Vop * fRest Eminus i) * cosetProj H b i Λ K₁ =
      ∑ Km ∈ (cosetFinset H b V i Λ).filter
          (fun Km => cosetHt H b i Km = cosetHt H b i K₁ + 1),
        (vBlock H b hchev hhw hform i x K₂ (cosetHt H b i K₂ - cosetHt H b i Km) Km).1 *
          fRest Eminus i * cosetProj H b i Λ K₁ := by
    have hmid : cosetProj H b i Λ K₂ * Vop * fRest Eminus i * cosetProj H b i Λ K₁ =
        ∑ Km ∈ cosetFinset H b V i Λ,
          (cosetProj H b i Λ K₂ * Vop * cosetProj H b i Λ Km) *
            (cosetProj H b i Λ Km * fRest Eminus i * cosetProj H b i Λ K₁) := by
      ext y
      simp only [LinearMap.sum_apply, Module.End.mul_apply]
      conv_lhs =>
        arg 2; arg 2
        rw [← sum_cosetProj H b hchev hhw hform i (fRest Eminus i (cosetProj H b i Λ K₁ y))]
      simp_rw [map_sum]
      refine Finset.sum_congr rfl fun Km _ => ?_
      have hidem : cosetProj H b i Λ Km (cosetProj H b i Λ Km
          (fRest Eminus i (cosetProj H b i Λ K₁ y))) =
          cosetProj H b i Λ Km (fRest Eminus i (cosetProj H b i Λ K₁ y)) := by
        have := congr_arg (fun T : Module.End ℂ V =>
          T (fRest Eminus i (cosetProj H b i Λ K₁ y)))
          (cosetProj_idem H b hchev hhw hform i Km Km)
        simpa using this
      rw [hidem]
    calc cosetProj H b i Λ K₂ * (Vop * fRest Eminus i) * cosetProj H b i Λ K₁
        = cosetProj H b i Λ K₂ * Vop * fRest Eminus i * cosetProj H b i Λ K₁ := by
            simp [mul_assoc]
      _ = _ := hmid
      _ = ∑ Km ∈ (cosetFinset H b V i Λ).filter
            (fun Km => cosetHt H b i Km = cosetHt H b i K₁ + 1),
          (cosetProj H b i Λ K₂ * Vop * cosetProj H b i Λ Km) *
            (cosetProj H b i Λ Km * fRest Eminus i * cosetProj H b i Λ K₁) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun Km hKm hnf => ?_
          have hne : cosetHt H b i Km ≠ cosetHt H b i K₁ + 1 := fun h =>
            hnf (Finset.mem_filter.mpr ⟨hKm, h⟩)
          rw [fRest_coset_step H b hchev hhw hform i hne, mul_zero]
      _ = _ := by
          refine Finset.sum_congr rfl fun Km hKm => ?_
          have hmem := (Finset.mem_filter.mp hKm).1
          rw [cosetProj_vOp_cosetProj H b hchev hhw hform i x hmem hK₂]
          set blk := vBlock H b hchev hhw hform i x K₂ (cosetHt H b i K₂ - cosetHt H b i Km) Km
          have hright : blk.1 * cosetProj H b i Λ Km = blk.1 := by
            conv_lhs => arg 1; rw [← blk.2]
            have hidem : cosetProj H b (V := V) i Λ Km * cosetProj H b (V := V) i Λ Km =
                cosetProj H b (V := V) i Λ Km := by
              simp [cosetProj_idem H b hchev hhw hform i]
            rw [mul_assoc, hidem, blk.2]
          calc blk.1 * (cosetProj H b i Λ Km * fRest Eminus i * cosetProj H b i Λ K₁)
              = (blk.1 * cosetProj H b i Λ Km) * fRest Eminus i * cosetProj H b i Λ K₁ := by
                  simp [mul_assoc]
            _ = blk.1 * fRest Eminus i * cosetProj H b i Λ K₁ := by rw [hright]
  rw [hlhs, hrhs]
  set d := cosetHt H b i K₂ - cosetHt H b i K₁
  by_cases hlt : cosetHt H b i K₁ < cosetHt H b i K₂
  · have hK_ne : K₁ ≠ K₂ := fun h => by rw [h] at hlt; omega
    have hd : d = (d - 1) + 1 := by omega
    have hB_eq : B = vBlock H b hchev hhw hform i x K₂ ((d - 1) + 1) K₁ := by rw [← hd]
    rw [hB_eq]
    have hB_val : B = sylvInv H b hchev hhw hform i K₁ K₂ x
        ⟨∑ Km ∈ (cosetFinset H b V i Λ).filter
            (fun Km => cosetHt H b i Km = cosetHt H b i K₁ + 1),
            (vBlock H b hchev hhw hform i x K₂ (d - 1) Km).1 * fRest Eminus i *
              cosetProj H b i Λ K₁, by
          change cosetProj H b i Λ K₂ * (∑ Km ∈ _, _) * cosetProj H b i Λ K₁ = _
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun Km _ => ?_
          have hvb := (vBlock H b hchev hhw hform i x K₂ (d - 1) Km).2
          have hid1 : cosetProj H b (V := V) i Λ K₁ * cosetProj H b (V := V) i Λ K₁ =
              cosetProj H b (V := V) i Λ K₁ := by
            simpa using cosetProj_idem H b (V := V) hchev hhw hform i K₁ K₁
          have hid2 : cosetProj H b (V := V) i Λ K₂ * cosetProj H b (V := V) i Λ K₂ =
              cosetProj H b (V := V) i Λ K₂ := by
            simpa using cosetProj_idem H b (V := V) hchev hhw hform i K₂ K₂
          have h2 : cosetProj H b i Λ K₂ *
              (vBlock H b hchev hhw hform i x K₂ (d - 1) Km).1 =
              (vBlock H b hchev hhw hform i x K₂ (d - 1) Km).1 := by
            conv_lhs => arg 2; rw [← hvb]
            rw [← mul_assoc, ← mul_assoc, hid2, hvb]
          calc cosetProj H b i Λ K₂ *
                ((vBlock H b hchev hhw hform i x K₂ (d - 1) Km).1 * fRest Eminus i *
                  cosetProj H b i Λ K₁) * cosetProj H b i Λ K₁
              = (cosetProj H b i Λ K₂ * (vBlock H b hchev hhw hform i x K₂ (d - 1) Km).1) *
                  fRest Eminus i * (cosetProj H b i Λ K₁ * cosetProj H b i Λ K₁) := by
                  simp only [mul_assoc]
            _ = _ := by rw [h2, hid1]⟩ := by
      rw [hB_eq, vBlock]
    rw [← hB_eq, hB_val, sylvMap_sylvInv H b hchev hhw hform i K₁ K₂ x
      (sylvMap_bijective_of_generic H b hchev hhw hform i hK_ne hx)]
    dsimp only
    refine Finset.sum_congr rfl fun Km hKm => ?_
    have hht := (Finset.mem_filter.mp hKm).2
    have hdeq : d - 1 = cosetHt H b i K₂ - cosetHt H b i Km := by omega
    rw [hdeq]
  · have hd0 : d = 0 := by omega
    have hB0 : (sylvMap H b hchev hhw hform i K₁ K₂ x B).1 = 0 := by
      have hB_eq : B = vBlock H b hchev hhw hform i x K₂ 0 K₁ := by rw [← hd0]
      rw [hB_eq]
      simp only [vBlock]
      split_ifs with he
      · subst he
        change A * cosetProj H b i Λ K₂ - cosetProj H b i Λ K₂ * A = 0
        rw [hcA K₂, sub_self]
      · change (sylvMap H b hchev hhw hform i K₁ K₂ x 0).1 = 0; rw [map_zero]; rfl
    rw [hB0]
    symm
    refine Finset.sum_eq_zero fun Km hKm => ?_
    have hht := (Finset.mem_filter.mp hKm).2
    have hsub0 : cosetHt H b i K₂ - cosetHt H b i Km = 0 := by omega
    have hne : K₂ ≠ Km := fun h => by rw [h] at hlt; omega
    rw [hsub0]
    simp [vBlock, hne]

lemma vOp_unique (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) {x : b.support → ℝ} (hx : IsGeneric H b V Λ x)
    {W : Module.End ℂ V}
    (hint : W * (hOp H b Λ x + fOp Eminus) =
      (hOp H b Λ x + toEnd ℂ L V (Eminus i)) * W)
    (hdiag : ∀ K ∈ cosetFinset H b V i Λ,
      cosetProj H b i Λ K * W * cosetProj H b i Λ K = cosetProj H b i Λ K)
    (htri : ∀ K₁ ∈ cosetFinset H b V i Λ, ∀ K₂ ∈ cosetFinset H b V i Λ,
      K₂ ≠ K₁ → cosetHt H b i K₂ ≤ cosetHt H b i K₁ →
      cosetProj H b i Λ K₂ * W * cosetProj H b i Λ K₁ = 0) :
    W = vOp H b hchev hhw hform i x := by
  classical
  set D := W - vOp H b hchev hhw hform i x
  set A := hOp H b Λ x + toEnd ℂ L V (Eminus i)
  have hf_split : hOp H b Λ x + fOp Eminus = A + fRest Eminus i := by
    simp [A, fOp, fRest, add_assoc]
  have hDint : A * D - D * A = D * fRest Eminus i := by
    have h1 : D * (A + fRest Eminus i) = A * D := by
      rw [← hf_split]
      simp [D, A, sub_mul, mul_sub, hint, vOp_intertwine H b hchev hhw hform i hx]
    rw [mul_add] at h1
    rw [← h1]; abel
  have hcA : ∀ K, cosetProj H b (V := V) i Λ K * A = A * cosetProj H b (V := V) i Λ K := fun K => by
    simp [A, mul_add, add_mul, cosetProj_comm_hOp H b hchev hhw hform i x K,
      cosetProj_comm_Eminus_self H b hchev hhw hform i K]
  have hcell : ∀ (k : ℕ) (K₁ K₂ : b.support → ℕ),
      K₁ ∈ cosetFinset H b V i Λ → K₂ ∈ cosetFinset H b V i Λ →
      cosetHt H b i K₂ - cosetHt H b i K₁ = k →
      cosetProj H b i Λ K₂ * D * cosetProj H b i Λ K₁ = 0 := by
    intro k
    induction k with
    | zero =>
      intro K₁ K₂ hK₁ hK₂ hk
      simp only [D, mul_sub, sub_mul, cosetProj_vOp_cosetProj H b hchev hhw hform i x hK₁ hK₂,
        hk, vBlock]
      by_cases he : K₂ = K₁
      · subst he; simp [hdiag K₂ hK₂]
      · simp [he, htri K₁ hK₁ K₂ hK₂ he (by omega)]
    | succ k ih =>
      intro K₁ K₂ hK₁ hK₂ hk
      have hK_ne : K₁ ≠ K₂ := fun h => by rw [h] at hk; simp at hk
      let blk : blockSub H b (V := V) i Λ K₁ K₂ :=
        ⟨cosetProj H b i Λ K₂ * D * cosetProj H b i Λ K₁, by
          have h1 : cosetProj H b (V := V) i Λ K₁ * cosetProj H b (V := V) i Λ K₁ =
              cosetProj H b (V := V) i Λ K₁ := by simp [cosetProj_idem H b hchev hhw hform i]
          have h2 : cosetProj H b (V := V) i Λ K₂ * cosetProj H b (V := V) i Λ K₂ =
              cosetProj H b (V := V) i Λ K₂ := by simp [cosetProj_idem H b hchev hhw hform i]
          calc cosetProj H b i Λ K₂ * (cosetProj H b i Λ K₂ * D * cosetProj H b i Λ K₁) *
                cosetProj H b i Λ K₁
              = (cosetProj H b i Λ K₂ * cosetProj H b i Λ K₂) * D *
                (cosetProj H b i Λ K₁ * cosetProj H b i Λ K₁) := by simp [mul_assoc]
            _ = _ := by rw [h1, h2]⟩
      have hsylv0 : sylvMap H b hchev hhw hform i K₁ K₂ x blk = 0 := by
        apply Subtype.ext
        change A * blk.1 - blk.1 * A = 0
        have hlhs : A * blk.1 - blk.1 * A =
            cosetProj H b i Λ K₂ * (D * fRest Eminus i) * cosetProj H b i Λ K₁ := by
          rw [← hDint]
          calc A * (cosetProj H b i Λ K₂ * D * cosetProj H b i Λ K₁) -
                (cosetProj H b i Λ K₂ * D * cosetProj H b i Λ K₁) * A
              = (A * cosetProj H b i Λ K₂) * D * cosetProj H b i Λ K₁ -
                  cosetProj H b i Λ K₂ * D * (cosetProj H b i Λ K₁ * A) := by simp [mul_assoc]
            _ = cosetProj H b i Λ K₂ * (A * D - D * A) * cosetProj H b i Λ K₁ := by
                rw [← hcA K₂, hcA K₁]; simp [mul_sub, sub_mul, mul_assoc]
        rw [hlhs]
        ext y
        simp only [Module.End.mul_apply, LinearMap.zero_apply]
        rw [← sum_cosetProj H b hchev hhw hform i (fRest Eminus i (cosetProj H b i Λ K₁ y))]
        simp_rw [map_sum]
        refine Finset.sum_eq_zero fun Km hKm => ?_
        by_cases hht : cosetHt H b i Km = cosetHt H b i K₁ + 1
        · have h0 := congr_arg (fun T : Module.End ℂ V =>
            T (fRest Eminus i (cosetProj H b i Λ K₁ y)))
            (ih Km K₂ hKm hK₂ (by omega))
          simpa [Module.End.mul_apply] using h0
        · have h0 := congr_arg (fun T : Module.End ℂ V => T y)
            (fRest_coset_step H b hchev hhw hform i hht)
          simp only [Module.End.mul_apply, LinearMap.zero_apply] at h0
          rw [h0, map_zero, map_zero]
      have hinj := (sylvMap_bijective_of_generic H b hchev hhw hform i hK_ne hx).1
      exact congr_arg Subtype.val (hinj (hsylv0.trans (map_zero _).symm))
  suffices hD0 : D = 0 from sub_eq_zero.mp hD0
  ext y
  rw [LinearMap.zero_apply, ← sum_cosetProj H b hchev hhw hform i (D y)]
  refine Finset.sum_eq_zero fun K₂ hK₂ => ?_
  rw [← sum_cosetProj H b hchev hhw hform i y, map_sum, map_sum]
  exact Finset.sum_eq_zero fun K₁ hK₁ =>
    congr_arg (fun T : Module.End ℂ V => T y) (hcell _ K₁ K₂ hK₁ hK₂ rfl)

lemma uOp_eq_exp_Eminus_vOp (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) {x : b.support → ℝ} (hx : IsGeneric H b V Λ x) :
    let N := Module.finrank ℂ V + 1
    uOp H b Eminus Λ x =
      nilExp N (((-(x i)⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eminus i)) *
        vOp H b hchev hhw hform i x := by
  classical
  intro N
  have hci : x i ≠ 0 := by
    simpa [evalRoot_simple] using
      hx.1 i.1 ((mem_posRoots H b).mpr (b.isPos_of_mem_support i.2))
  set Em := nilExp N (((-(x i)⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eminus i))
  set Ep := nilExp N ((((x i)⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eminus i))
  have hmp : Em * Ep = 1 := by
    simpa [Em, Ep, neg_smul] using nilExp_smul_mul_neg N (Nat.succ_pos _)
      (toEnd_chevalley_pow_zero H b hchev hhw hform i).2 (((-(x i)⁻¹ : ℝ) : ℂ))
  have hpm : Ep * Em = 1 := by
    simpa [Em, Ep, neg_smul] using nilExp_smul_mul_neg N (Nat.succ_pos _)
      (toEnd_chevalley_pow_zero H b hchev hhw hform i).2 ((((x i)⁻¹ : ℝ) : ℂ))
  have hconj : Em * (hOp H b Λ x + toEnd ℂ L V (Eminus i)) = hOp H b Λ x * Em := by
    simpa [Em, N] using exp_Eminus_conj_hOp H b hchev hhw hform i x rfl hci
  have hconj' : Ep * hOp H b Λ x = (hOp H b Λ x + toEnd ℂ L V (Eminus i)) * Ep := by
    calc Ep * hOp H b Λ x
        = Ep * (hOp H b Λ x * Em) * Ep := by simp [mul_assoc, hmp]
      _ = (Ep * Em) * (hOp H b Λ x + toEnd ℂ L V (Eminus i)) * Ep := by
          rw [← hconj]; simp [mul_assoc]
      _ = (hOp H b Λ x + toEnd ℂ L V (Eminus i)) * Ep := by rw [hpm, one_mul]
  -- Support property of `uBlock`: vanishes unless `cosetHt K₁ ≤ cosetHt K₂`, and if equality holds
  -- then only `j = i` steps survive, reproducing `Em` on each coset.
  have huBlock_coset : ∀ (w₂ : Module.Dual ℂ H), w₂ ∈ omegaFinset H V →
      ∀ (d : ℕ) (w₁ : Module.Dual ℂ H), w₁ ∈ omegaFinset H V →
      let K₁ := cosetKey H b i Λ w₁
      let K₂ := cosetKey H b i Λ w₂
      (K₂ ≠ K₁ → cosetHt H b i K₂ ≤ cosetHt H b i K₁ → uBlock H b (V := V) Eminus Λ x w₂ d w₁ = 0) ∧
      (K₂ = K₁ → ∀ y ∈ wtSub H V w₁,
        uBlock H b Eminus Λ x w₂ d w₁ y =
          if w₂ = w₁ - (d : ℂ) • (rootSystem H).root i.1 then
            ((d.factorial : ℂ)⁻¹ * (((-(x i)⁻¹ : ℝ) : ℂ) ^ d)) •
              (((toEnd ℂ L V (Eminus i)) ^ d) y)
          else 0) := by
    intro w₂ hw₂ d
    induction d with
    | zero =>
      intro w₁ _ K₁ K₂
      refine ⟨fun hK _ => ?_, fun _ y hy => ?_⟩
      · simp only [uBlock]; exact if_neg fun h : w₂ = w₁ => hK (by dsimp only [K₁, K₂]; rw [h])
      · simp only [uBlock, Nat.cast_zero, zero_smul, sub_zero, Nat.factorial_zero, Nat.cast_one,
          inv_one, pow_zero, mul_one, Module.End.one_apply, one_smul]
        split_ifs
        · exact wtProj_of_mem H hy
        · rfl
    | succ d ih =>
      intro w₁ hw₁ K₁ K₂
      have hstep_other : ∀ j : b.support, j ≠ i →
          cosetHt H b i K₂ ≤ cosetHt H b i K₁ →
          uBlock H b Eminus Λ x w₂ d (w₁ - (rootSystem H).root j.1) *
            toEnd ℂ L V (Eminus j) * wtProj H w₁ = 0 := by
        intro j hji hKle
        ext y
        simp only [Module.End.mul_apply, toEnd_apply_apply, LinearMap.zero_apply]
        have hm : ⁅Eminus j, wtProj H w₁ y⁆ ∈ wtSub H V (w₁ - (rootSystem H).root j.1) := by
          exact lie_Eminus_mem_wtSub H b hchev j (wtProj_mem H w₁ y)
        by_cases hmem : w₁ - (rootSystem H).root j.1 ∈ omegaFinset H V
        · have hkey : cosetKey H b i Λ (w₁ - (rootSystem H).root j.1) =
              fun k => K₁ k + if k = j then 1 else 0 := by
            rw [cosetKey_sub_simple H b hchev hhw i j hw₁, if_neg hji]
          have hht : cosetHt H b i (cosetKey H b i Λ (w₁ - (rootSystem H).root j.1)) =
              cosetHt H b i K₁ + 1 := by
            have hjmem : j ∈ (Finset.univ : Finset b.support).erase i :=
              Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
            rw [hkey]
            simp only [cosetHt, Finset.sum_add_distrib, Finset.sum_ite_eq', hjmem, ↓reduceIte]
          have hK_ne : K₂ ≠ cosetKey H b i Λ (w₁ - (rootSystem H).root j.1) := fun he => by
            rw [← he] at hht; omega
          have hle' : cosetHt H b i K₂ ≤
              cosetHt H b i (cosetKey H b i Λ (w₁ - (rootSystem H).root j.1)) := by omega
          rw [(ih _ hmem).1 hK_ne hle', LinearMap.zero_apply]
        · rw [eq_zero_of_mem_wtSub_of_notMem H hmem hm, map_zero]
      refine ⟨fun hK hKle => ?_, fun hKeq y hy => ?_⟩
      · simp only [uBlock]
        rw [Finset.sum_eq_zero (fun j _ => ?_), smul_zero]
        by_cases hji : j = i
        · subst hji
          ext y
          simp only [Module.End.mul_apply, toEnd_apply_apply, LinearMap.zero_apply]
          have hm : ⁅Eminus j, wtProj H w₁ y⁆ ∈ wtSub H V (w₁ - (rootSystem H).root j.1) := by
            exact lie_Eminus_mem_wtSub H b hchev j (wtProj_mem H w₁ y)
          by_cases hmem : w₁ - (rootSystem H).root j.1 ∈ omegaFinset H V
          · have hkey : cosetKey H b j Λ (w₁ - (rootSystem H).root j.1) = K₁ := by
              simpa using cosetKey_sub_simple H b hchev hhw j j hw₁
            rw [(ih _ hmem).1 (hkey.symm ▸ hK) (hkey.symm ▸ hKle), LinearMap.zero_apply]
          · rw [eq_zero_of_mem_wtSub_of_notMem H hmem hm, map_zero]
        · exact hstep_other j hji hKle
      · have hKle : cosetHt H b i K₂ ≤ cosetHt H b i K₁ := by rw [hKeq]
        simp only [uBlock, LinearMap.smul_apply, LinearMap.sum_apply]
        rw [Finset.sum_eq_single i (fun j _ hji => by
            rw [hstep_other j hji hKle, LinearMap.zero_apply])
          (fun h => absurd (Finset.mem_univ i) h)]
        simp only [Module.End.mul_apply, toEnd_apply_apply, wtProj_of_mem H hy]
        have hm : ⁅Eminus i, y⁆ ∈ wtSub H V (w₁ - (rootSystem H).root i.1) := by
          exact lie_Eminus_mem_wtSub H b hchev i hy
        have hweq : w₁ - (rootSystem H).root i.1 - (d : ℂ) • (rootSystem H).root i.1 =
            w₁ - ((d + 1 : ℕ) : ℂ) • (rootSystem H).root i.1 := by
          push_cast; rw [add_smul, one_smul]; abel
        by_cases hmem : w₁ - (rootSystem H).root i.1 ∈ omegaFinset H V
        · have hkey : cosetKey H b i Λ (w₁ - (rootSystem H).root i.1) = K₁ := by
            simpa using cosetKey_sub_simple H b hchev hhw i i hw₁
          rw [(ih _ hmem).2 (hKeq.trans hkey.symm) _ hm, hweq]
          by_cases hw : w₂ = w₁ - ((d + 1 : ℕ) : ℂ) • (rootSystem H).root i.1
          · rw [if_pos hw, if_pos hw, smul_smul]
            have heig : hEig H b Λ x w₂ - hEig H b Λ x w₁ = -(((d + 1 : ℕ) : ℝ) * x i) := by
              let c' : b.support → ℕ := fun k => wtCoord H b Λ w₁ k + if k = i then d + 1 else 0
              have hc' : wtCoord H b Λ w₂ = c' := wtCoord_eq_of_eq H b (by
                rw [hw]; conv_lhs => arg 1; rw [wtCoord_spec H b hchev hhw hw₁]
                simp [c', Nat.cast_add, add_smul, Finset.sum_add_distrib, sub_sub])
              simp only [hEig, hc', c', Nat.cast_add, add_mul, Finset.sum_add_distrib]
              simp; ring
            have hpow_step : ((toEnd ℂ L V (Eminus i)) ^ (d + 1)) y =
                ((toEnd ℂ L V (Eminus i)) ^ d) ⁅Eminus i, y⁆ := by
              rw [pow_succ, Module.End.mul_apply, toEnd_apply_apply]
            rw [heig, hpow_step]
            congr 1
            rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
            have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
            have hd1C : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
            have hdfC : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
            have hinv_eq : (((-((d + 1 : ℕ) : ℝ) * x i)⁻¹ : ℝ) : ℂ) =
                ((d + 1 : ℕ) : ℂ)⁻¹ * ((-(x i)⁻¹ : ℝ) : ℂ) := by
              push_cast; field_simp [Complex.ofReal_ne_zero.mpr hci]
            rw [neg_mul] at *
            rw [hinv_eq]; field_simp
          · rw [if_neg hw, if_neg hw, smul_zero]
        · have hz : ⁅Eminus i, y⁆ = 0 := eq_zero_of_mem_wtSub_of_notMem H hmem hm
          rw [hz, map_zero, smul_zero]
          split_ifs with hw
          · simp [pow_succ, hz]
          · rfl
  have hVeq : Ep * uOp H b Eminus Λ x = vOp H b hchev hhw hform i x := by
    refine vOp_unique H b hchev hhw hform i hx ?_ ?_ ?_
    · rw [mul_assoc, uOp_intertwine H b hchev hhw hform hx, ← mul_assoc, hconj', mul_assoc]
    · intro K hK
      have hcEp := cosetProj_comm_nilExp H b
        (cosetProj_comm_Eminus_self H b hchev hhw hform i K) N (((x i)⁻¹ : ℝ) : ℂ)
      suffices hcu : cosetProj H b i Λ K * uOp H b Eminus Λ x * cosetProj H b i Λ K =
          Em * cosetProj H b i Λ K by
        calc cosetProj H b i Λ K * (Ep * uOp H b Eminus Λ x) * cosetProj H b i Λ K
            = (cosetProj H b i Λ K * Ep) * uOp H b Eminus Λ x * cosetProj H b i Λ K := by simp only [mul_assoc]
          _ = Ep * (cosetProj H b i Λ K * uOp H b Eminus Λ x * cosetProj H b i Λ K) := by
                change (cosetProj H b i Λ K * nilExp N ((((x i)⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eminus i))) *
                  uOp H b Eminus Λ x * cosetProj H b i Λ K = _
                rw [hcEp]; simp only [Ep, mul_assoc]
          _ = (Ep * Em) * cosetProj H b i Λ K := by rw [hcu, mul_assoc]
          _ = cosetProj H b i Λ K := by rw [hpm, one_mul]
      ext y
      rw [← sum_wtProj H b hchev hhw hform y]
      simp_rw [map_sum, Module.End.mul_apply]
      refine Finset.sum_congr rfl fun w₁ hw₁ => ?_
      by_cases hK1 : cosetKey H b i Λ w₁ = K
      · rw [cosetProj_of_mem H b hchev hhw hform i K hw₁ hK1 (wtProj_mem H w₁ y)]
        rw [← sum_wtProj H b hchev hhw hform (cosetProj H b i Λ K (uOp H b Eminus Λ x _))]
        simp_rw [wtProj_cosetProj H b hchev hhw hform i]
        simp only [Em, nilExp, LinearMap.sum_apply, LinearMap.smul_apply, smul_pow]
        have hterm : ∀ k : ℕ,
            ((toEnd ℂ L V (Eminus i)) ^ k) (wtProj H w₁ y) ∈
              wtSub H V (w₁ - (k : ℂ) • (rootSystem H).root i.1) := fun k => by
          have hq := qVec_mem_wtSub H b hchev i (wtProj_mem H w₁ y) k
          have hf : (k.factorial : ℂ) • qVec Eminus i (wtProj H w₁ y) k =
              ((toEnd ℂ L V (Eminus i)) ^ k) (wtProj H w₁ y) := by
            simp [qVec, smul_smul, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
          rw [← hf]; exact (wtSub H V _).smul_mem _ hq
        rw [← sum_wtProj H b hchev hhw hform (∑ k ∈ Finset.range N, _)]
        refine Finset.sum_congr rfl fun w₂ hw₂ => ?_
        rw [map_sum]
        by_cases hK2 : cosetKey H b i Λ w₂ = K
        · rw [if_pos ⟨hw₂, hK2⟩,
            wtProj_uOp_of_mem H b hchev hhw hform x hw₁ hw₂ (wtProj_mem H w₁ y),
            (huBlock_coset w₂ hw₂ _ w₁ hw₁).2 (hK2.trans hK1.symm) _ (wtProj_mem H w₁ y)]
          set d := wtHt H b Λ w₂ - wtHt H b Λ w₁
          by_cases hw : w₂ = w₁ - (d : ℂ) • (rootSystem H).root i.1
          · rw [if_pos hw]
            by_cases hdN : d < N
            · rw [Finset.sum_eq_single d (fun k _ hne => ?_)
                (fun h => absurd (Finset.mem_range.mpr hdN) h)]
              · have htd : ((toEnd ℂ L V (Eminus i)) ^ d) (wtProj H w₁ y) ∈ wtSub H V w₂ := by
                  rw [hw]; exact hterm d
                rw [map_smul, map_smul, wtProj_of_mem H htd, smul_smul]
              · rw [map_smul, map_smul, wtProj_of_mem_ne H b hchev hhw hform ?_ (hterm k),
                  smul_zero, smul_zero]
                intro he
                have h2 : ((rootSystem H).root i.1) (coroot i.1.1) = 2 :=
                  (rootSystem H).coroot_root_two i.1
                have := congr_arg (fun φ : Module.Dual ℂ H => φ (coroot i.1.1)) (hw.symm.trans he)
                simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h2] at this
                have : (k : ℂ) = (d : ℂ) := by linear_combination this / 2
                exact hne (Nat.cast_injective this)
            · have hge : N ≤ d := not_lt.mp hdN
              have h0 : ((toEnd ℂ L V (Eminus i)) ^ d) (wtProj H w₁ y) = 0 := by
                obtain ⟨r, hdr⟩ := Nat.exists_eq_add_of_le hge
                rw [hdr, pow_add, (toEnd_chevalley_pow_zero H b hchev hhw hform i).2, zero_mul]; rfl
              rw [h0, smul_zero]
              refine (Finset.sum_eq_zero fun k hk => ?_).symm
              have hne : k ≠ d := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk) hge)
              rw [map_smul, map_smul, wtProj_of_mem_ne H b hchev hhw hform ?_ (hterm k),
                smul_zero, smul_zero]
              intro he
              have h2 : ((rootSystem H).root i.1) (coroot i.1.1) = 2 :=
                (rootSystem H).coroot_root_two i.1
              have := congr_arg (fun φ : Module.Dual ℂ H => φ (coroot i.1.1)) (hw.symm.trans he)
              simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h2] at this
              have : (k : ℂ) = (d : ℂ) := by linear_combination this / 2
              exact hne (Nat.cast_injective this)
          · rw [if_neg hw]
            symm
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [map_smul, map_smul, wtProj_of_mem_ne H b hchev hhw hform ?_ (hterm k),
              smul_zero, smul_zero]
            intro he
            let c' : b.support → ℕ := fun j => wtCoord H b Λ w₁ j + if j = i then k else 0
            have hc' : wtCoord H b Λ w₂ = c' := wtCoord_eq_of_eq H b (by
              rw [he]; conv_lhs => arg 1; rw [wtCoord_spec H b hchev hhw hw₁]
              simp [c', Nat.cast_add, add_smul, Finset.sum_add_distrib, sub_sub])
            have hht : wtHt H b Λ w₂ = wtHt H b Λ w₁ + k := by
              simp [wtHt, hc', c', Finset.sum_add_distrib]
            have hkd : k = d := by omega
            exact hw (hkd ▸ he)
        · rw [if_neg (fun h => hK2 h.2)]
          symm
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [map_smul, map_smul, wtProj_of_mem_ne H b hchev hhw hform ?_ (hterm k),
            smul_zero, smul_zero]
          intro he
          let c' : b.support → ℕ := fun j => wtCoord H b Λ w₁ j + if j = i then k else 0
          have hc' : wtCoord H b Λ w₂ = c' := wtCoord_eq_of_eq H b (by
            rw [he]; conv_lhs => arg 1; rw [wtCoord_spec H b hchev hhw hw₁]
            simp [c', Nat.cast_add, add_smul, Finset.sum_add_distrib, sub_sub])
          refine hK2 (hK1 ▸ funext fun j => ?_)
          simp only [cosetKey, hc', c']
          by_cases hji : j = i <;> simp [hji]
      · simp [cosetProj_of_mem_ne H b hchev hhw hform i hK1 (wtProj_mem H w₁ y)]
    · intro K₁ hK₁ K₂ hK₂ hne hle
      have hcEp := cosetProj_comm_nilExp H b
        (cosetProj_comm_Eminus_self H b hchev hhw hform i K₂) N (((x i)⁻¹ : ℝ) : ℂ)
      suffices hcu : cosetProj H b i Λ K₂ * uOp H b Eminus Λ x * cosetProj H b i Λ K₁ = 0 by
        calc cosetProj H b i Λ K₂ * (Ep * uOp H b Eminus Λ x) * cosetProj H b i Λ K₁
            = (cosetProj H b i Λ K₂ * Ep) * uOp H b Eminus Λ x * cosetProj H b i Λ K₁ := by
                simp only [mul_assoc]
          _ = Ep * (cosetProj H b i Λ K₂ * uOp H b Eminus Λ x * cosetProj H b i Λ K₁) := by
                dsimp only [Ep]; rw [hcEp]; simp only [mul_assoc]
          _ = 0 := by rw [hcu, mul_zero]
      ext y
      rw [LinearMap.zero_apply, ← sum_wtProj H b hchev hhw hform y, map_sum]
      refine Finset.sum_eq_zero fun w₁ hw₁ => ?_
      simp only [Module.End.mul_apply]
      by_cases hK1 : cosetKey H b i Λ w₁ = K₁
      · rw [cosetProj_of_mem H b hchev hhw hform i K₁ hw₁ hK1 (wtProj_mem H w₁ y)]
        rw [← sum_wtProj H b hchev hhw hform (cosetProj H b i Λ K₂ _)]
        refine Finset.sum_eq_zero fun w₂ hw₂ => ?_
        rw [wtProj_cosetProj H b hchev hhw hform i]
        split_ifs with h
        · rw [wtProj_uOp_of_mem H b hchev hhw hform x hw₁ hw₂ (wtProj_mem H w₁ y),
            (huBlock_coset w₂ hw₂ _ w₁ hw₁).1 (by rw [h.2, hK1]; exact hne)
              (by rw [h.2, hK1]; exact hle), LinearMap.zero_apply]
        · rfl
      · simp [cosetProj_of_mem_ne H b hchev hhw hform i hK1 (wtProj_mem H w₁ y)]
  rw [← hVeq, ← mul_assoc, hmp, one_mul]

/-- Simple-reflection relation `vOp i (sAct i x) = exp(-c E_i⁺) * vOp i x * exp(c E_i⁺)`. -/
lemma vOp_sAct (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) {x : b.support → ℝ} (hx : IsGeneric H b V Λ x) :
    let N := Module.finrank ℂ V + 1
    let c : ℂ := (x i : ℂ)
    vOp H b hchev hhw hform i (sAct H b i x) =
      nilExp N ((-c) • toEnd ℂ L V (Eplus i)) * vOp H b hchev hhw hform i x *
        nilExp N (c • toEnd ℂ L V (Eplus i)) := by
  intro N c
  have hsx := isGeneric_sAct H b hchev hhw hform i hx
  set Em := nilExp N ((-c) • toEnd ℂ L V (Eplus i))
  set Ep := nilExp N (c • toEnd ℂ L V (Eplus i))
  set Vop := vOp H b hchev hhw hform i x
  have hmp : Em * Ep = 1 := by
    simpa [Em, Ep] using nilExp_smul_mul_neg N (Nat.succ_pos _)
      (toEnd_chevalley_pow_zero H b hchev hhw hform i).1 (-c)
  have hpm : Ep * Em = 1 := by
    simpa [Em, Ep] using nilExp_smul_mul_neg N (Nat.succ_pos _)
      (toEnd_chevalley_pow_zero H b hchev hhw hform i).1 c
  set γ : ℂ := (corootCoeff H b i.1 i₀ : ℂ) * c
  have hcf := exp_Eplus_conj_hOp_add_fOp H b hchev hhw hform i x
  have hce := exp_Eplus_conj_hOp_add_Eminus H b hchev hhw hform i x
  symm
  refine vOp_unique H b hchev hhw hform i hsx ?_ ?_ ?_
  · have h1 : (Em * Vop * Ep) * (Em * (hOp H b Λ x + fOp Eminus) * Ep) =
        (Em * (hOp H b Λ x + toEnd ℂ L V (Eminus i)) * Ep) * (Em * Vop * Ep) := by
      have hv := vOp_intertwine H b hchev hhw hform i hx
      calc Em * Vop * Ep * (Em * (hOp H b Λ x + fOp Eminus) * Ep)
          = Em * Vop * (Ep * Em) * (hOp H b Λ x + fOp Eminus) * Ep := by simp [mul_assoc]
        _ = Em * (Vop * (hOp H b Λ x + fOp Eminus)) * Ep := by rw [hpm]; simp [mul_assoc]
        _ = Em * ((hOp H b Λ x + toEnd ℂ L V (Eminus i)) * Vop) * Ep := by rw [hv]
        _ = Em * (hOp H b Λ x + toEnd ℂ L V (Eminus i)) * (Ep * Em) * Vop * Ep := by
            rw [hpm]; simp [mul_assoc]
        _ = _ := by simp [mul_assoc]
    change (Em * Vop * Ep) * (hOp H b Λ (sAct H b i x) + fOp Eminus) =
      (hOp H b Λ (sAct H b i x) + toEnd ℂ L V (Eminus i)) * (Em * Vop * Ep)
    have hcf' : Em * (hOp H b Λ x + fOp Eminus) * Ep =
        hOp H b Λ (sAct H b i x) + fOp Eminus - γ • 1 := hcf
    have hce' : Em * (hOp H b Λ x + toEnd ℂ L V (Eminus i)) * Ep =
        hOp H b Λ (sAct H b i x) + toEnd ℂ L V (Eminus i) - γ • 1 := hce
    rw [hcf', hce', mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul] at h1
    exact sub_left_inj.mp h1
  · intro K hK
    have hc1 := cosetProj_comm_nilExp H b
      (cosetProj_comm_Eplus_self H b hchev hhw hform i K) N (-c)
    have hc2 := cosetProj_comm_nilExp H b
      (cosetProj_comm_Eplus_self H b hchev hhw hform i K) N c
    have hdiag : cosetProj H b i Λ K * Vop * cosetProj H b i Λ K = cosetProj H b i Λ K := by
      rw [cosetProj_vOp_cosetProj H b hchev hhw hform i x hK hK, Nat.sub_self]
      simp [vBlock]
    calc cosetProj H b i Λ K * (Em * Vop * Ep) * cosetProj H b i Λ K
        = (cosetProj H b i Λ K * Em) * Vop * (Ep * cosetProj H b i Λ K) := by simp [mul_assoc]
      _ = Em * (cosetProj H b i Λ K * Vop * cosetProj H b i Λ K) * Ep := by
          dsimp only [Em, Ep]; rw [hc1, ← hc2]; simp only [mul_assoc]
      _ = (Em * Ep) * cosetProj H b i Λ K := by
          rw [hdiag, mul_assoc]; dsimp only [Ep]; rw [hc2, ← mul_assoc]
      _ = cosetProj H b i Λ K := by rw [hmp, one_mul]
  · intro K₁ hK₁ K₂ hK₂ hne hle
    have hc1 := cosetProj_comm_nilExp H b
      (cosetProj_comm_Eplus_self H b hchev hhw hform i K₂) N (-c)
    have hc2 := cosetProj_comm_nilExp H b
      (cosetProj_comm_Eplus_self H b hchev hhw hform i K₁) N c
    have h0 : cosetProj H b i Λ K₂ * Vop * cosetProj H b i Λ K₁ = 0 := by
      rw [cosetProj_vOp_cosetProj H b hchev hhw hform i x hK₁ hK₂,
        show cosetHt H b i K₂ - cosetHt H b i K₁ = 0 by omega]
      simp [vBlock, hne]
    calc cosetProj H b i Λ K₂ * (Em * Vop * Ep) * cosetProj H b i Λ K₁
        = (cosetProj H b i Λ K₂ * Em) * Vop * (Ep * cosetProj H b i Λ K₁) := by simp [mul_assoc]
      _ = Em * (cosetProj H b i Λ K₂ * Vop * cosetProj H b i Λ K₁) * Ep := by
          dsimp only [Em, Ep]; rw [hc1, ← hc2]; simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]

/-- Simple-reflection invariance `mainSum (sAct i x) = mainSum x` on `IsGeneric`. -/
lemma mainSum_sAct (hB : IsInvariantWeightForm H B)
    (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) {x : b.support → ℝ} (hx : IsGeneric H b V Λ x) :
    mainSum H b Eminus i₀ Λ v₀ (sAct H b i x) = mainSum H b Eminus i₀ Λ v₀ x := by
  classical
  have hsx := isGeneric_sAct H b hchev hhw hform i hx
  let N := Module.finrank ℂ V + 1
  set c : ℝ := x i
  have hi_mem : i.1 ∈ posRoots H b :=
    (mem_posRoots H b).mpr (b.isPos_of_mem_support i.2)
  have hc : c ≠ 0 := by simpa [c, evalRoot_simple] using hx.1 i.1 hi_mem
  have hexp_v0 : nilExp N ((c : ℂ) • toEnd ℂ L V (Eplus i)) v₀ = v₀ := by
    rw [nilExp, LinearMap.sum_apply, Finset.sum_eq_single 0 (fun k _ hk => ?_)
      (fun h => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h)]
    · simp
    · rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨m, rfl⟩
      simp [pow_succ, hhw.2.2.2 i]
  have hu_rel : uOp H b Eminus Λ (sAct H b i x) v₀ =
      weylOp (Eplus := Eplus) (Eminus := Eminus) i (c : ℂ) (uOp H b Eminus Λ x v₀) := by
    have hux := uOp_eq_exp_Eminus_vOp H b hchev hhw hform i hx
    have husx := uOp_eq_exp_Eminus_vOp H b hchev hhw hform i hsx
    have hinv_u : nilExp N (((c⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eminus i)) *
        uOp H b Eminus Λ x = vOp H b hchev hhw hform i x := by
      rw [hux, ← mul_assoc]
      have h1 : nilExp N (((c⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eminus i)) *
          nilExp N (((-c⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eminus i)) = 1 := by
        simpa [neg_smul] using nilExp_smul_mul_neg N (Nat.succ_pos _)
          (toEnd_chevalley_pow_zero H b hchev hhw hform i).2 (((c⁻¹ : ℝ) : ℂ))
      change nilExp N (((c⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eminus i)) *
        nilExp N (((-c⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eminus i)) * _ = _
      rw [h1, one_mul]
    rw [husx, sAct_self, neg_inv, neg_neg, vOp_sAct H b hchev hhw hform i hx]
    simp only [Module.End.mul_apply, weylOp]
    have hvv : vOp H b hchev hhw hform i x v₀ =
        nilExp N (((c⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eminus i)) (uOp H b Eminus Λ x v₀) := by
      rw [← hinv_u]; rfl
    have hev0 : nilExp N ((c : ℂ) • toEnd ℂ L V (Eplus i)) v₀ = v₀ := hexp_v0
    dsimp only [c] at hev0 hvv
    rw [hev0, hvv]
    simp only [c, N, Complex.ofReal_inv]
  unfold mainSum
  symm
  refine Finset.sum_bij (fun w _ => (rootSystem H).reflection i.1 w)
    (fun w hw => reflection_mem_omega H b hchev hhw hform i hw)
    (fun _ _ _ _ h => (rootSystem H).reflection i.1 |>.injective h)
    (fun w hw => ⟨(rootSystem H).reflection i.1 w,
      reflection_mem_omega H b hchev hhw hform i hw, by simp⟩)
    (fun w hw => ?_)
  set sw := (rootSystem H).reflection i.1 w
  have hsw : sw ∈ omegaFinset H V := reflection_mem_omega H b hchev hhw hform i hw
  rw [← wtProj_uOp_v0 H b hchev hhw hform x hw,
    ← wtProj_uOp_v0 H b hchev hhw hform (sAct H b i x) hsw,
    hu_rel, weylOp_wtProj_norm_sq H b hchev hhw hform i hc hw]
  set kw := kappa H b i₀ Λ w i.1
  have hsign : (-1 : ℝ) ^ wtHt H b Λ sw = (-1 : ℝ) ^ wtHt H b Λ w * (-1 : ℝ) ^ kw := by
    rw [← zpow_natCast (-1 : ℝ), ← zpow_natCast (-1 : ℝ),
      wtHt_reflection H b hchev hhw hform i hw, zpow_add₀ (by norm_num)]
  have hprod_split :
      (∏ β ∈ posRoots H b, (evalRoot H b (sAct H b i x) β) ^ (-kappa H b i₀ Λ sw β)) =
      ((-1 : ℝ) ^ kw * c ^ kw) *
        ∏ β ∈ (posRoots H b).erase i.1, (evalRoot H b x β) ^ (-kappa H b i₀ Λ w β) := by
    rw [← Finset.mul_prod_erase _ _ hi_mem]
    congr 1
    · rw [evalRoot_simple, sAct_self, kappa_reflection_self H b hB hchev hhw i hw hsw, neg_neg]
      change (-c) ^ kw = (-1 : ℝ) ^ kw * c ^ kw
      rw [neg_eq_neg_one_mul c, mul_zpow]
    · have hperm : ∀ β ∈ (posRoots H b).erase i.1,
          (rootSystem H).reflectionPerm i.1 β ∈ (posRoots H b).erase i.1 := fun β hβ => by
        obtain ⟨hne, hpos⟩ := Finset.mem_erase.mp hβ
        refine Finset.mem_erase.mpr ⟨fun he => ((RootPairing.Base.IsPos.neg_iff_not b i.1).mp
            (show b.IsPos ((rootSystem H).reflectionPerm i.1 i.1) from (by simpa using congr_arg ((rootSystem H).reflectionPerm i.1) he : β = _) ▸ (mem_posRoots H b).mp hpos)) (b.isPos_of_mem_support i.2),
          (mem_posRoots H b).mpr (((mem_posRoots H b).mp hpos).reflectionPerm i.2 hne)⟩
      refine Finset.prod_bij (fun β _ => (rootSystem H).reflectionPerm i.1 β)
        hperm (fun _ _ _ _ h => (rootSystem H).reflectionPerm i.1 |>.injective h)
        (fun β hβ => ⟨(rootSystem H).reflectionPerm i.1 β, hperm β hβ, by simp⟩)
        (fun β _ => by rw [evalRoot_sAct, kappa_reflection H b hB hchev hhw i hw hsw])
  have hprod_x :
      (∏ β ∈ posRoots H b, (evalRoot H b x β) ^ (-kappa H b i₀ Λ w β)) =
      c ^ (-kw) * ∏ β ∈ (posRoots H b).erase i.1, (evalRoot H b x β) ^ (-kappa H b i₀ Λ w β) := by
    rw [← Finset.mul_prod_erase _ _ hi_mem, evalRoot_simple]
  rw [hsign, hprod_split, hprod_x]
  have hs2 : (-1 : ℝ) ^ kw * (-1 : ℝ) ^ kw = 1 := by
    rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow]
  have hc2 : c ^ (-2 * kw) * c ^ kw = c ^ (-kw) := by
    rw [← zpow_add₀ hc]; congr 1; omega
  set N2 := (inner ℂ (wtProj H w (uOp H b Eminus Λ x v₀))
    (wtProj H w (uOp H b Eminus Λ x v₀))).re
  set Pr := ∏ β ∈ (posRoots H b).erase i.1, evalRoot H b x β ^ (-kappa H b i₀ Λ w β)
  calc (-1 : ℝ) ^ wtHt H b Λ w * N2 * (c ^ (-kw) * Pr)
      = ((-1 : ℝ) ^ kw * (-1 : ℝ) ^ kw) * (c ^ (-2 * kw) * c ^ kw) *
          ((-1 : ℝ) ^ wtHt H b Λ w * N2 * Pr) := by rw [hs2, hc2, one_mul]; ring
    _ = (-1 : ℝ) ^ wtHt H b Λ w * (-1 : ℝ) ^ kw * (c ^ (-2 * kw) * N2) *
          ((-1 : ℝ) ^ kw * c ^ kw * Pr) := by ring

/-- Iterated simple-reflection action `wAct ws x` and continuity of `mainSum` on the dominant cone
and near any non-root point. -/
noncomputable def wAct : List b.support → (b.support → ℝ) → (b.support → ℝ)
  | [], x => x
  | i :: rest, x => sAct H b i (wAct rest x)

lemma wAct_reverse_cancel (ws : List b.support) (x : b.support → ℝ) :
    wAct H b ws.reverse (wAct H b ws x) = x := by
  have happ : ∀ l₁ l₂ y, wAct H b (l₁ ++ l₂) y = wAct H b l₁ (wAct H b l₂ y) := by
    intro l₁; induction l₁ with
    | nil => simp [wAct]
    | cons a tl ih => simp [wAct, ih]
  induction ws with
  | nil => rfl
  | cons i rest ih =>
    simp [wAct, happ, sAct_involutive, ih]

lemma isGeneric_wAct (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (ws : List b.support) {x : b.support → ℝ} (hx : IsGeneric H b V Λ x) :
    IsGeneric H b V Λ (wAct H b ws x) := by
  induction ws with
  | nil => exact hx
  | cons i rest ih => exact isGeneric_sAct H b hchev hhw hform i ih

lemma mainSum_wAct (hB : IsInvariantWeightForm H B)
    (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (ws : List b.support) {x : b.support → ℝ} (hx : IsGeneric H b V Λ x) :
    mainSum H b Eminus i₀ Λ v₀ (wAct H b ws x) = mainSum H b Eminus i₀ Λ v₀ x := by
  induction ws with
  | nil => rfl
  | cons i rest ih =>
    rw [wAct, mainSum_sAct H b hB hchev hhw hform i
      (isGeneric_wAct H b hchev hhw hform rest hx), ih]

omit [LieModule.IsIrreducible ℂ L V] in
lemma continuousAt_mainSum_of_pos {x₀ : b.support → ℝ} (hx₀ : ∀ j, 0 < x₀ j) :
    ContinuousAt (mainSum H b Eminus i₀ Λ v₀) x₀ := by
  have hcont_den : ∀ σ : List b.support, Continuous (fun x : b.support → ℝ => pathDenom x σ) := by
    intro σ; induction σ with
    | nil => exact continuous_const
    | cons i rest ih =>
      refine Continuous.mul (Continuous.neg (Continuous.add (continuous_apply i) ?_)) ih
      clear ih; induction rest with
      | nil => exact continuous_const
      | cons k tl ihtl =>
        have hc : Continuous (fun x : b.support → ℝ => x k + (tl.map x).sum) :=
          Continuous.add (continuous_apply k) ihtl
        simpa only [List.map_cons, List.sum_cons] using hc
  have hcont_pv : ∀ w : Module.Dual ℂ H,
      ContinuousAt (fun x : b.support → ℝ => pathVec H b Eminus Λ v₀ x w) x₀ := fun w => by
    refine tendsto_finsetSum _ fun σ _ => ?_
    by_cases he : endWeight H Λ (List.ofFn σ) = w
    · simp only [he, ↓reduceIte]
      have hc1 : ContinuousAt (fun x : b.support → ℝ =>
          (((pathDenom x (List.ofFn σ))⁻¹ : ℝ) : ℂ)) x₀ :=
        Complex.continuous_ofReal.continuousAt.comp
          (((hcont_den (List.ofFn σ)).continuousAt (x := x₀)).inv₀
            (pathDenom_ne_zero_of_pos H b hx₀ _))
      exact hc1.smul continuousAt_const
    · simp only [he, ↓reduceIte]; exact continuousAt_const
  have hcont_ev : ∀ β : H.root, Continuous (fun x : b.support → ℝ => evalRoot H b x β) := fun β =>
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  refine tendsto_finsetSum _ fun w _ => ?_
  refine ContinuousAt.mul (ContinuousAt.mul continuousAt_const ?_) ?_
  · exact Complex.continuous_re.continuousAt.comp
      (ContinuousAt.inner (hcont_pv w) (hcont_pv w))
  · exact tendsto_finsetProd _ fun β hβ =>
      ((hcont_ev β).continuousAt (x := x₀)).zpow₀ (-kappa H b i₀ Λ w β)
        (Or.inl (ne_of_gt (evalRoot_pos_of_pos H b hx₀ hβ)))

omit [LieModule.IsIrreducible ℂ L V] in
/-- Any `x₀` outside all root hyperplanes can be mapped into the open dominant chamber `{∀ j, 0 < x j}`
by a finite sequence of simple reflections. -/
lemma exists_wAct_pos_of_nonroot {x₀ : b.support → ℝ}
    (hnon : ∀ β ∈ posRoots H b, evalRoot H b x₀ β ≠ 0) :
    ∃ ws : List b.support, ∀ j : b.support, 0 < wAct H b ws x₀ j := by
  classical
  let negCnt (y : b.support → ℝ) : ℕ :=
    ((posRoots H b).filter fun β => evalRoot H b y β < 0).card
  have step : ∀ (k : ℕ) (y : b.support → ℝ),
      (∀ β ∈ posRoots H b, evalRoot H b y β ≠ 0) → negCnt y = k →
      ∃ ws : List b.support, ∀ j : b.support, 0 < wAct H b ws y j := by
    intro k
    induction k with
    | zero =>
      intro y hy h0
      refine ⟨[], fun j => lt_of_le_of_ne (not_lt.mp fun hlt => ?_) ?_⟩
      · have hj : j.1 ∈ (posRoots H b).filter (fun β => evalRoot H b y β < 0) :=
          Finset.mem_filter.mpr
            ⟨(mem_posRoots H b).mpr (b.isPos_of_mem_support j.2),
              by rwa [evalRoot_simple]⟩
        exact Finset.card_ne_zero.mpr ⟨j.1, hj⟩ h0
      · symm
        simpa [wAct, evalRoot_simple] using
          hy j.1 ((mem_posRoots H b).mpr (b.isPos_of_mem_support j.2))
    | succ k ih =>
      intro y hy hk
      have hex_j : ∃ j : b.support, y j < 0 := by
        by_contra hall; push Not at hall
        have hpos : ∀ j, 0 < y j := fun j => lt_of_le_of_ne (hall j) (Ne.symm (by
          simpa [evalRoot_simple] using
            hy j.1 ((mem_posRoots H b).mpr (b.isPos_of_mem_support j.2))))
        have hempty : (posRoots H b).filter (fun β => evalRoot H b y β < 0) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun β hβ =>
            not_lt_of_gt (evalRoot_pos_of_pos H b hpos hβ)
        simp [negCnt, hempty] at hk
      rcases hex_j with ⟨j, hj⟩
      have hj_pos : j.1 ∈ posRoots H b :=
        (mem_posRoots H b).mpr (b.isPos_of_mem_support j.2)
      have hsy_non : ∀ β ∈ posRoots H b, evalRoot H b (sAct H b j y) β ≠ 0 := fun β hβ => by
        by_cases hβj : β = j.1
        · subst hβj; rw [evalRoot_simple, sAct_self]; linarith
        · rw [evalRoot_sAct]
          exact hy _ ((mem_posRoots H b).mpr (((mem_posRoots H b).mp hβ).reflectionPerm j.2 hβj))
      have hcnt : negCnt (sAct H b j y) = k := by
        have hj_in : j.1 ∈ (posRoots H b).filter (fun β => evalRoot H b y β < 0) :=
          Finset.mem_filter.mpr ⟨hj_pos, by rwa [evalRoot_simple]⟩
        have hcard_er : (((posRoots H b).filter (fun β => evalRoot H b y β < 0)).erase j.1).card = k := by
          rw [Finset.card_erase_of_mem hj_in]; change negCnt y - 1 = k; omega
        rw [← hcard_er]
        refine Finset.card_bij (fun β _ => (rootSystem H).reflectionPerm j.1 β)
          (fun β hβ => by
            obtain ⟨hβp, hlt⟩ := Finset.mem_filter.mp hβ
            have hne : β ≠ j.1 := fun he => by
              subst he; rw [evalRoot_simple, sAct_self] at hlt; linarith
            refine Finset.mem_erase.mpr ⟨fun he => ((RootPairing.Base.IsPos.neg_iff_not b j.1).mp
                (show b.IsPos ((rootSystem H).reflectionPerm j.1 j.1) from (by simpa using congr_arg ((rootSystem H).reflectionPerm j.1) he : β = _) ▸ (mem_posRoots H b).mp hβp)) (b.isPos_of_mem_support j.2),
              Finset.mem_filter.mpr ⟨(mem_posRoots H b).mpr (((mem_posRoots H b).mp hβp).reflectionPerm j.2 hne),
                by rwa [← evalRoot_sAct]⟩⟩)
          (fun _ _ _ _ h => (rootSystem H).reflectionPerm j.1 |>.injective h)
          (fun β hβ => by
            obtain ⟨hne, hf⟩ := Finset.mem_erase.mp hβ
            obtain ⟨hβp, hlt⟩ := Finset.mem_filter.mp hf
            refine ⟨(rootSystem H).reflectionPerm j.1 β, Finset.mem_filter.mpr
              ⟨(mem_posRoots H b).mpr (((mem_posRoots H b).mp hβp).reflectionPerm j.2 hne),
                by rw [evalRoot_sAct, (rootSystem H).reflectionPerm_self]; exact hlt⟩,
              by simp⟩)
      rcases ih (sAct H b j y) hsy_non hcnt with ⟨ws, hws⟩
      refine ⟨ws ++ [j], ?_⟩
      have : wAct H b (ws ++ [j]) y = wAct H b ws (sAct H b j y) := by
        clear hws; induction ws with
        | nil => rfl
        | cons a tl ihtl => simp [wAct, ihtl]
      rwa [this]
  exact step (negCnt x₀) x₀ hnon rfl

/-! ### Part D: Simple-root hyperplane pole removal via `SL₂(ℂ)` cancellation -/

lemma mainSum_tendsto_simple_root
    (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (i : b.support) {x₀ : b.support → ℝ} (hxi : x₀ i = 0)
    (hroot : ∀ β ∈ (posRoots H b).erase i.1, evalRoot H b x₀ β ≠ 0)
    (hcoset : ∀ K₁ ∈ cosetFinset H b V i Λ, ∀ K₂ ∈ cosetFinset H b V i Λ, K₁ ≠ K₂ →
      -(∑ j : b.support, (K₂ j : ℝ) * x₀ j) ≠ -(∑ j : b.support, (K₁ j : ℝ) * x₀ j)) :
    ∃ (Lval : ℝ),
      Filter.Tendsto (fun a : ℝ => mainSum H b Eminus i₀ Λ v₀ (Function.update x₀ i a))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds Lval) ∧
      ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0),
        IsGeneric H b V Λ (Function.update x₀ i a) := by
  classical
  let xa : ℝ → (b.support → ℝ) := fun a => Function.update x₀ i a
  have hxa0 : xa 0 = x₀ := Function.update_eq_self_iff.mpr hxi.symm
  have hxa_cont : Continuous xa :=
    continuous_pi fun j => by
      by_cases hji : j = i
      · subst hji; simpa [xa] using continuous_id'
      · simpa [xa, hji] using continuous_const
  have hev_cont : ∀ β : H.root, Continuous (fun a : ℝ => evalRoot H b (xa a) β) := fun β =>
    continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_apply j).comp hxa_cont)
  have hxa_i : ∀ a : ℝ, xa a i = a := fun a => Function.update_self i a x₀
  -- Step 1: `xa a ∈ IsGeneric` for small `a > 0`.
  have hev_pos : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < a := self_mem_nhdsWithin
  have hev_roots : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ β ∈ (posRoots H b).erase i.1, 0 < evalRoot H b (xa a) β / evalRoot H b x₀ β := by
    rw [Filter.eventually_all_finset]
    intro β hβ
    have hlim : Filter.Tendsto (fun a => evalRoot H b (xa a) β / evalRoot H b x₀ β)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hc : ContinuousAt (fun a => evalRoot H b (xa a) β / evalRoot H b x₀ β) 0 :=
        ((hev_cont β).continuousAt).div_const _
      have ht : Filter.Tendsto (fun a => evalRoot H b (xa a) β / evalRoot H b x₀ β)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (evalRoot H b (xa 0) β / evalRoot H b x₀ β)) :=
        hc.tendsto.mono_left nhdsWithin_le_nhds
      rwa [hxa0, div_self (hroot β hβ)] at ht
    exact hlim.eventually (lt_mem_nhds one_pos)
  have hev_gen : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), IsGeneric H b V Λ (xa a) := by
    have hsep_ev : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ∀ w₁ ∈ omegaFinset H V, ∀ w₂ ∈ omegaFinset H V,
          cosetKey H b i Λ w₁ ≠ cosetKey H b i Λ w₂ →
          hEig H b Λ (xa a) w₁ ≠ hEig H b Λ (xa a) w₂ := by
      rw [Filter.eventually_all_finset]; intro w₁ hw₁
      rw [Filter.eventually_all_finset]; intro w₂ hw₂
      by_cases hK : cosetKey H b i Λ w₁ ≠ cosetKey H b i Λ w₂
      · have hcont_e : ∀ u, Continuous (fun a => hEig H b Λ (xa a) u) := fun u =>
          Continuous.neg (continuous_finsetSum _ fun j _ =>
            continuous_const.mul ((continuous_apply j).comp hxa_cont))
        have hne0 : hEig H b Λ (xa 0) w₁ ≠ hEig H b Λ (xa 0) w₂ := by
          rw [hxa0, hEig_eq_coset_of_zero H b hxi w₁, hEig_eq_coset_of_zero H b hxi w₂]
          exact (hcoset _ (Finset.mem_image_of_mem _ hw₁) _
            (Finset.mem_image_of_mem _ hw₂) hK).symm
        exact (((hcont_e w₁).sub (hcont_e w₂)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds).eventually_ne (sub_ne_zero.mpr hne0) |>.mono
          fun a ha _ => sub_ne_zero.mp ha
      · exact Filter.Eventually.of_forall fun _ h => absurd h hK
    filter_upwards [hev_pos, hev_roots, hsep_ev] with a ha hr hs
    refine ⟨fun β hβ => ?_, fun w₁ hw₁ w₂ hw₂ hne => ?_⟩
    · by_cases hβi : β = i.1
      · subst hβi; rw [evalRoot_simple, hxa_i]; exact ne_of_gt ha
      · intro h0
        have := hr β (Finset.mem_erase.mpr ⟨hβi, hβ⟩)
        simp [h0] at this
    · by_cases hK : cosetKey H b i Λ w₁ = cosetKey H b i Λ w₂
      · have hci_ne : wtCoord H b Λ w₁ i ≠ wtCoord H b Λ w₂ i := fun hci => hne (by
          rw [wtCoord_spec H b hchev hhw hw₁, wtCoord_spec H b hchev hhw hw₂]
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hji : j = i
          · subst hji; rw [hci]
          · have := congr_fun hK j; simp only [cosetKey, if_neg hji] at this; rw [this])
        have hdiff : hEig H b Λ (xa a) w₁ - hEig H b Λ (xa a) w₂ =
            -((wtCoord H b Λ w₁ i : ℝ) - (wtCoord H b Λ w₂ i : ℝ)) * a := by
          simp only [hEig, neg_sub_neg, ← Finset.sum_sub_distrib]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hxa_i]
          have h0 : ∑ j ∈ Finset.univ.erase i,
              ((wtCoord H b Λ w₂ j : ℝ) * xa a j - (wtCoord H b Λ w₁ j : ℝ) * xa a j) = 0 :=
            Finset.sum_eq_zero fun j hj => by
              have hji := Finset.ne_of_mem_erase hj
              have := congr_fun hK j
              simp only [cosetKey, if_neg hji] at this
              rw [this, sub_self]
          rw [h0, add_zero]; ring
        intro heq
        have h0 := sub_eq_zero.mpr heq
        rw [hdiff] at h0
        have : (wtCoord H b Λ w₁ i : ℝ) = (wtCoord H b Λ w₂ i : ℝ) := by
          have := (mul_eq_zero.mp h0).resolve_right (ne_of_gt ha)
          linarith
        exact hci_ne (Nat.cast_injective this)
      · exact hs w₁ hw₁ w₂ hw₂ hK
  -- Step 2: `ya a := vOp i (xa a) v₀` converges to `vOp i x₀ v₀` as `a → 0⁺`.
  let _ : TopologicalSpace (Module.End ℂ V) := moduleTopology ℂ (Module.End ℂ V)
  have _ : IsModuleTopology ℂ (Module.End ℂ V) := ⟨rfl⟩
  have _ : IsTopologicalAddGroup (Module.End ℂ V) :=
    IsModuleTopology.topologicalAddGroup ℂ (Module.End ℂ V)
  have _ : ContinuousAdd (Module.End ℂ V) :=
    IsModuleTopology.toContinuousAdd ℂ (Module.End ℂ V)
  have _ : ContinuousSMul ℂ (Module.End ℂ V) :=
    IsModuleTopology.toContinuousSMul ℂ (Module.End ℂ V)
  have _ : ∀ K₁ K₂ : b.support → ℕ,
      IsModuleTopology ℂ (blockSub H b (V := V) i Λ K₁ K₂) := fun K₁ K₂ => by
    let S := blockSub H b (V := V) i Λ K₁ K₂
    have hEq : (instTopologicalSpaceSubtype : TopologicalSpace S) = moduleTopology ℂ S := by
      have hmS : @IsModuleTopology ℂ _ S _ _ (moduleTopology ℂ S) :=
        @IsModuleTopology.mk ℂ _ S _ _ (moduleTopology ℂ S) rfl
      have haS : @ContinuousAdd S (moduleTopology ℂ S) _ := by
        let _ : TopologicalSpace S := moduleTopology ℂ S
        have _ : IsModuleTopology ℂ S := hmS
        exact IsModuleTopology.toContinuousAdd ℂ S
      refine le_antisymm ?_ ?_
      · rcases S.subtype.exists_leftInverse_of_injective S.ker_subtype with ⟨ret, hret⟩
        have hret_c : @Continuous (Module.End ℂ V) S
            (moduleTopology ℂ (Module.End ℂ V)) (moduleTopology ℂ S) ret := by
          let _ : TopologicalSpace S := moduleTopology ℂ S
          have _ : ContinuousAdd S := haS
          exact IsModuleTopology.continuous_of_linearMap ret
        rw [TopologicalSpace.le_def]
        intro U hU
        have hopen : @IsOpen (Module.End ℂ V) (moduleTopology ℂ (Module.End ℂ V)) (ret ⁻¹' U) :=
          @IsOpen.preimage (Module.End ℂ V) S (moduleTopology ℂ (Module.End ℂ V))
            (moduleTopology ℂ S) ret hret_c U hU
        refine isOpen_induced_iff.mpr ⟨ret ⁻¹' U, hopen, Set.ext fun z => ?_⟩
        change ret (S.subtype z) ∈ U ↔ z ∈ U
        rw [show ret (S.subtype z) = z from LinearMap.congr_fun hret z]
      · have hsub : @Continuous S (Module.End ℂ V)
            (moduleTopology ℂ S) (moduleTopology ℂ (Module.End ℂ V)) S.subtype := by
          let _ : TopologicalSpace S := moduleTopology ℂ S
          have _ : IsModuleTopology ℂ S := hmS
          exact IsModuleTopology.continuous_of_linearMap S.subtype
        rw [TopologicalSpace.le_def]
        intro U hU
        rcases isOpen_induced_iff.mp hU with ⟨W, hW, rfl⟩
        exact @IsOpen.preimage S (Module.End ℂ V) (moduleTopology ℂ S)
          (moduleTopology ℂ (Module.End ℂ V)) S.subtype hsub W hW
    exact @IsModuleTopology.mk ℂ _ S _ _ instTopologicalSpaceSubtype hEq
  have hvBlock_tend : ∀ (d : ℕ) (K₁ K₂ : b.support → ℕ),
      K₁ ∈ cosetFinset H b V i Λ → K₂ ∈ cosetFinset H b V i Λ →
      cosetHt H b i K₂ - cosetHt H b i K₁ = d →
      Filter.Tendsto (fun a => vBlock H b hchev hhw hform i (xa a) K₂ d K₁)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (vBlock H b hchev hhw hform i (xa 0) K₂ d K₁)) := by
    intro d
    induction d with
    | zero =>
      intro K₁ K₂ _ _ _
      simp only [vBlock]
      exact tendsto_const_nhds
    | succ d ih =>
      intro K₁ K₂ hK₁ hK₂ hd
      have hK_ne : K₁ ≠ K₂ := fun h => by rw [h] at hd; simp at hd
      have hbij0 : Function.Bijective (sylvMap H b hchev hhw hform i K₁ K₂ (xa 0)) := by
        rw [hxa0]
        exact sylvMap_bijective_of_wall H b hchev hhw hform i hxi (hcoset K₁ hK₁ K₂ hK₂ hK_ne)
      let rhs : ℝ → blockSub H b (V := V) i Λ K₁ K₂ := fun a =>
        ⟨∑ Km ∈ (cosetFinset H b V i Λ).filter
            (fun Km => cosetHt H b i Km = cosetHt H b i K₁ + 1),
          (vBlock H b hchev hhw hform i (xa a) K₂ d Km).1 * fRest Eminus i *
            cosetProj H b i Λ K₁,
          by
            refine Submodule.sum_mem _ fun Km _ => ?_
            have hvb := (vBlock H b hchev hhw hform i (xa a) K₂ d Km).2
            have hid1 : cosetProj H b (V := V) i Λ K₁ * cosetProj H b (V := V) i Λ K₁ =
                cosetProj H b (V := V) i Λ K₁ := by simp [cosetProj_idem H b hchev hhw hform i]
            have hid2 : cosetProj H b (V := V) i Λ K₂ * cosetProj H b (V := V) i Λ K₂ =
                cosetProj H b (V := V) i Λ K₂ := by simp [cosetProj_idem H b hchev hhw hform i]
            change cosetProj H b i Λ K₂ * _ * cosetProj H b i Λ K₁ = _
            have h2 : cosetProj H b i Λ K₂ *
                (vBlock H b hchev hhw hform i (xa a) K₂ d Km).1 =
                (vBlock H b hchev hhw hform i (xa a) K₂ d Km).1 := by
              conv_lhs => arg 2; rw [← hvb]
              rw [← mul_assoc, ← mul_assoc, hid2, hvb]
            calc cosetProj H b i Λ K₂ *
                  ((vBlock H b hchev hhw hform i (xa a) K₂ d Km).1 * fRest Eminus i *
                    cosetProj H b i Λ K₁) * cosetProj H b i Λ K₁
                = (cosetProj H b i Λ K₂ * (vBlock H b hchev hhw hform i (xa a) K₂ d Km).1) *
                    fRest Eminus i * (cosetProj H b i Λ K₁ * cosetProj H b i Λ K₁) := by
                    simp [mul_assoc]
              _ = _ := by rw [h2, hid1]⟩
      have hrhs_tend : Filter.Tendsto rhs (nhdsWithin 0 (Set.Ioi 0)) (nhds (rhs 0)) := by
        rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
        refine tendsto_finsetSum _ fun Km hKm => ?_
        obtain ⟨hKm_mem, hKm_ht⟩ := Finset.mem_filter.mp hKm
        let mulR : Module.End ℂ V →ₗ[ℂ] Module.End ℂ V :=
          LinearMap.mulRight ℂ (fRest Eminus i * cosetProj H b i Λ K₁)
        have hcont : Continuous (fun T : blockSub H b (V := V) i Λ Km K₂ => mulR T.1) :=
          (IsModuleTopology.continuous_of_linearMap mulR).comp continuous_subtype_val
        have hval := hcont.continuousAt.tendsto.comp
          (ih Km K₂ hKm_mem hK₂ (by omega))
        simpa only [Function.comp_def, mulR, LinearMap.mulRight_apply, mul_assoc] using hval
      have hL_cont : ∀ (bas : Module.Basis
            (Fin (Module.finrank ℂ (blockSub H b (V := V) i Λ K₁ K₂))) ℂ
            (blockSub H b (V := V) i Λ K₁ K₂)) p q,
          Filter.Tendsto
            (fun a => LinearMap.toMatrix bas bas
              (sylvMap H b hchev hhw hform i K₁ K₂ (xa a)) p q)
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds (LinearMap.toMatrix bas bas
              (sylvMap H b hchev hhw hform i K₁ K₂ (xa 0)) p q)) := by
        intro bas p q
        let φ : blockSub H b (V := V) i Λ K₁ K₂ →ₗ[ℂ] ℂ :=
          (Finsupp.lapply p).comp bas.repr.toLinearMap
        have hφ : Continuous (fun T : blockSub H b (V := V) i Λ K₁ K₂ => φ T) :=
          IsModuleTopology.continuous_of_linearMap φ
        have hsylv_q : Continuous (fun a : ℝ =>
            sylvMap H b hchev hhw hform i K₁ K₂ (xa a) (bas q)) := by
          rw [Topology.IsInducing.subtypeVal.continuous_iff]
          change Continuous (fun a : ℝ =>
            (hOp H b Λ (xa a) + toEnd ℂ L V (Eminus i)) * (bas q).1 -
              (bas q).1 * (hOp H b Λ (xa a) + toEnd ℂ L V (Eminus i)))
          have hh_cont : Continuous (fun a : ℝ => hOp H b (V := V) Λ (xa a)) := by
            refine continuous_finsetSum _ fun w _ =>
              Continuous.smul (f := fun a : ℝ => (hEig H b Λ (xa a) w : ℂ))
                (g := fun _ => wtProj H w) ?_ continuous_const
            exact Complex.continuous_ofReal.comp (Continuous.neg
              (continuous_finsetSum _ fun j _ =>
                continuous_const.mul ((continuous_apply j).comp hxa_cont)))
          have hA_cont : Continuous (fun a : ℝ => hOp H b Λ (xa a) + toEnd ℂ L V (Eminus i)) :=
            hh_cont.add continuous_const
          exact ((IsModuleTopology.continuous_of_linearMap
              (LinearMap.mulRight ℂ (bas q).1)).comp hA_cont).sub
            ((IsModuleTopology.continuous_of_linearMap
              (LinearMap.mulLeft ℂ (bas q).1)).comp hA_cont)
        have hlin_c : Continuous (fun a : ℝ =>
            φ (sylvMap H b hchev hhw hform i K₁ K₂ (xa a) (bas q))) := hφ.comp hsylv_q
        have hmeq : ∀ a : ℝ,
            LinearMap.toMatrix bas bas (sylvMap H b hchev hhw hform i K₁ K₂ (xa a)) p q =
              φ (sylvMap H b hchev hhw hform i K₁ K₂ (xa a) (bas q)) := fun a => by
          simp only [LinearMap.toMatrix_apply, φ, LinearMap.comp_apply,
            LinearEquiv.coe_coe, Finsupp.lapply_apply]
        simp_rw [hmeq]
        exact (hlin_c.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have hvb_def : ∀ a : ℝ, vBlock H b hchev hhw hform i (xa a) K₂ (d + 1) K₁ =
          sylvInv H b hchev hhw hform i K₁ K₂ (xa a) (rhs a) := fun _ => rfl
      have heq_ev : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0),
          sylvMap H b hchev hhw hform i K₁ K₂ (xa a)
            (vBlock H b hchev hhw hform i (xa a) K₂ (d + 1) K₁) = rhs a := by
        filter_upwards [hev_gen] with a ha
        rw [hvb_def]
        exact sylvMap_sylvInv H b hchev hhw hform i K₁ K₂ (xa a)
          (sylvMap_bijective_of_generic H b hchev hhw hform i hK_ne ha) (rhs a)
      have heq0 : sylvMap H b hchev hhw hform i K₁ K₂ (xa 0)
          (vBlock H b hchev hhw hform i (xa 0) K₂ (d + 1) K₁) = rhs 0 := by
        rw [hvb_def]
        exact sylvMap_sylvInv H b hchev hhw hform i K₁ K₂ (xa 0) hbij0 (rhs 0)
      exact tendsto_linear_inv_at_zero hbij0 hL_cont hrhs_tend heq_ev heq0
  have hya_tend : Filter.Tendsto
      (fun a => vOp H b hchev hhw hform i (xa a) v₀)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (vOp H b hchev hhw hform i (xa 0) v₀)) := by
    simp only [vOp, LinearMap.sum_apply]
    refine tendsto_finsetSum _ fun K₁ hK₁ => tendsto_finsetSum _ fun K₂ hK₂ => ?_
    let ev0 : Module.End ℂ V →ₗ[ℂ] V := LinearMap.applyₗ v₀
    have hc : Continuous (fun T : blockSub H b (V := V) i Λ K₁ K₂ => ev0 T.1) :=
      (IsModuleTopology.continuous_of_linearMap ev0).comp continuous_subtype_val
    exact hc.continuousAt.tendsto.comp (hvBlock_tend _ K₁ K₂ hK₁ hK₂ rfl)
  -- Step 3: Smooth scaling factor `ua a` with `ua 0 = 1`, `HasDerivAt ua u' 0`, and
  -- `(ua a) ^ (-2) = ∏_{β ∈ Φ⁺.erase i} (evalRoot (xa a) β) ^ (pairingIn i β)`.
  let ua : ℝ → ℝ := fun a =>
    Real.exp (-(2 : ℝ)⁻¹ * ∑ β ∈ (posRoots H b).erase i.1,
      ((rootSystem H).pairingIn ℤ i.1 β : ℝ) *
        Real.log (evalRoot H b (xa a) β / evalRoot H b x₀ β))
  have hua0 : ua 0 = 1 := by
    simp only [ua, hxa0]
    have : ∑ β ∈ (posRoots H b).erase i.1,
        ((rootSystem H).pairingIn ℤ i.1 β : ℝ) *
          Real.log (evalRoot H b x₀ β / evalRoot H b x₀ β) = 0 :=
      Finset.sum_eq_zero fun β hβ => by rw [div_self (hroot β hβ), Real.log_one, mul_zero]
    rw [this, mul_zero, Real.exp_zero]
  have hua_deriv : ∃ u' : ℝ, HasDerivAt ua u' 0 := by
    have hlin_d : ∀ β ∈ (posRoots H b).erase i.1,
        ∃ dβ : ℝ, HasDerivAt (fun a =>
          ((rootSystem H).pairingIn ℤ i.1 β : ℝ) *
            Real.log (evalRoot H b (xa a) β / evalRoot H b x₀ β)) dβ 0 := by
      intro β hβ
      have hd1 : HasDerivAt (fun a => evalRoot H b (xa a) β / evalRoot H b x₀ β)
          ((rootCoeff H b β i : ℝ) / evalRoot H b x₀ β) 0 := by
        have hd_ev : HasDerivAt (fun a => evalRoot H b (xa a) β) (rootCoeff H b β i : ℝ) 0 := by
          have : ∀ j : b.support, HasDerivAt (fun a => (rootCoeff H b β j : ℝ) * xa a j)
              (if j = i then (rootCoeff H b β i : ℝ) else 0) 0 := fun j => by
            by_cases hji : j = i
            · subst hji; simpa [xa] using (hasDerivAt_id (0 : ℝ)).const_mul _
            · simpa [xa, hji] using hasDerivAt_const (0 : ℝ) ((rootCoeff H b β j : ℝ) * x₀ j)
          have hs : HasDerivAt (fun a => ∑ j : b.support, (rootCoeff H b β j : ℝ) * xa a j)
              (∑ j : b.support, if j = i then (rootCoeff H b β i : ℝ) else 0) 0 :=
            HasDerivAt.fun_sum fun j _ => this j
          have hval : (∑ j : b.support, if j = i then (rootCoeff H b β i : ℝ) else 0) =
              (rootCoeff H b β i : ℝ) := by simp
          rw [hval] at hs
          exact hs
        exact hd_ev.div_const _
      have hne1 : evalRoot H b (xa 0) β / evalRoot H b x₀ β ≠ 0 := by
        rw [hxa0, div_self (hroot β hβ)]; exact one_ne_zero
      exact ⟨_, (hd1.log hne1).const_mul _⟩
    choose dβ hdβ using hlin_d
    have hsum_d : HasDerivAt (fun a => -(2 : ℝ)⁻¹ * ∑ β ∈ (posRoots H b).erase i.1,
        ((rootSystem H).pairingIn ℤ i.1 β : ℝ) *
          Real.log (evalRoot H b (xa a) β / evalRoot H b x₀ β))
        (-(2 : ℝ)⁻¹ * ∑ β ∈ (posRoots H b).erase i.1,
          if h : β ∈ (posRoots H b).erase i.1 then dβ β h else 0) 0 := by
      let dβ' : H.root → ℝ := fun β =>
        if h : β ∈ (posRoots H b).erase i.1 then dβ β h else 0
      have hs : HasDerivAt (fun a => ∑ β ∈ (posRoots H b).erase i.1,
          ((rootSystem H).pairingIn ℤ i.1 β : ℝ) *
            Real.log (evalRoot H b (xa a) β / evalRoot H b x₀ β))
          (∑ β ∈ (posRoots H b).erase i.1, dβ' β) 0 :=
        HasDerivAt.fun_sum fun β hβ => by
          have hd := hdβ β hβ
          have heq : dβ' β = dβ β hβ := dif_pos hβ
          exact heq.symm ▸ hd
      exact hs.const_mul (-(2 : ℝ)⁻¹)
    exact ⟨_, hsum_d.exp⟩
  rcases hua_deriv with ⟨u', hu'⟩
  have hua_cont : Filter.Tendsto ua (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    hua0 ▸ hu'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hua_pos : ∀ a, 0 < ua a := fun a => Real.exp_pos _
  have hdiff_quot : Filter.Tendsto (fun a : ℝ => (ua a - (ua a)⁻¹) / a)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * u')) := by
    have hd_sub : HasDerivAt (fun a => ua a - (ua a)⁻¹) (2 * u') 0 := by
      have hinv_d : HasDerivAt (fun a => (ua a)⁻¹) (-u') 0 := by
        have h0 : HasDerivAt (fun a => (ua a)⁻¹) (-u' / ua 0 ^ 2) 0 :=
          hu'.inv (by rw [hua0]; exact one_ne_zero)
        have hv : -u' / ua 0 ^ 2 = -u' := by rw [hua0]; ring
        exact hv ▸ h0
      have h1 : HasDerivAt (fun a => ua a - (ua a)⁻¹) (u' - -u') 0 := hu'.sub hinv_d
      have hv2 : u' - -u' = 2 * u' := by ring
      exact hv2 ▸ h1
    have hslope := hd_sub.tendsto_slope_zero_right
    simpa [hua0, smul_eq_mul, div_eq_inv_mul] using hslope
  have hx₀_pair_prod :
      ∏ β ∈ (posRoots H b).erase i.1,
        (evalRoot H b x₀ β) ^ ((rootSystem H).pairingIn ℤ i.1 β) = 1 := by
    have hsx₀ : sAct H b i x₀ = x₀ := by funext j; simp [sAct, hxi]
    let S := (posRoots H b).erase i.1
    let σ : H.root → H.root := (rootSystem H).reflectionPerm i.1
    have hσ_mem : ∀ β ∈ S, σ β ∈ S := fun β hβ => by
      obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hβ
      refine Finset.mem_erase.mpr ⟨fun he => ?_,
        (mem_posRoots H b).mpr (((mem_posRoots H b).mp hp).reflectionPerm i.2 hne)⟩
      have hβeq : β = (rootSystem H).reflectionPerm i.1 i.1 := by
        have := congr_arg ((rootSystem H).reflectionPerm i.1) he
        simpa [σ] using this
      have hpos_neg : b.IsPos ((rootSystem H).reflectionPerm i.1 i.1) :=
        hβeq ▸ (mem_posRoots H b).mp hp
      exact ((RootPairing.Base.IsPos.neg_iff_not b i.1).mp hpos_neg)
        (b.isPos_of_mem_support i.2)
    have hev_σ : ∀ β, evalRoot H b x₀ (σ β) = evalRoot H b x₀ β := fun β => by
      rw [← evalRoot_sAct, hsx₀]
    have hpair_σ : ∀ β, (rootSystem H).pairingIn ℤ i.1 (σ β) =
        -(rootSystem H).pairingIn ℤ i.1 β := fun β => by
      have hp1 := (rootSystem H).pairingIn_reflectionPerm (S := ℤ) i.1 i.1 β
      have hp2 := (rootSystem H).pairingIn_reflectionPerm_self_left (S := ℤ) i.1 β
      dsimp only [σ]
      rw [hp1, hp2]
    have hsplit : ∀ T : Finset H.root, (∀ β ∈ T, σ β ∈ T) → (∀ β ∈ T, evalRoot H b x₀ β ≠ 0) →
        ∏ β ∈ T, (evalRoot H b x₀ β) ^ ((rootSystem H).pairingIn ℤ i.1 β) = 1 := by
      intro T
      induction T using Finset.strongInduction with
      | H T ih =>
        intro hT hnz
        by_cases hTe : T = ∅
        · simp [hTe]
        · rcases Finset.nonempty_iff_ne_empty.mpr hTe with ⟨β, hβ⟩
          by_cases hfix : σ β = β
          · have hp0 : (rootSystem H).pairingIn ℤ i.1 β = 0 := by
              have := hpair_σ β; rw [hfix] at this; omega
            rw [← Finset.mul_prod_erase _ _ hβ, hp0, zpow_zero, one_mul]
            refine ih (T.erase β) (Finset.erase_ssubset hβ) (fun γ hγ => ?_)
              (fun γ hγ => hnz γ (Finset.mem_of_mem_erase hγ))
            obtain ⟨hne, hγT⟩ := Finset.mem_erase.mp hγ
            exact Finset.mem_erase.mpr ⟨fun he => hne (by
              have := congr_arg σ he; simpa [σ, hfix] using this), hT γ hγT⟩
          · have hσβ : σ β ∈ T.erase β := Finset.mem_erase.mpr ⟨hfix, hT β hβ⟩
            rw [← Finset.mul_prod_erase _ _ hβ, ← Finset.mul_prod_erase _ _ hσβ, ← mul_assoc,
              hev_σ β, hpair_σ β, ← zpow_add₀ (hnz β hβ), add_neg_cancel, zpow_zero, one_mul]
            refine ih ((T.erase β).erase (σ β))
              (lt_trans (Finset.erase_ssubset hσβ) (Finset.erase_ssubset hβ))
              (fun γ hγ => ?_)
              (fun γ hγ => hnz γ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hγ)))
            obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hγ
            obtain ⟨h3, hγT⟩ := Finset.mem_erase.mp h2
            refine Finset.mem_erase.mpr ⟨fun he => h3 (by
              have := congr_arg σ he; simpa [σ] using this),
              Finset.mem_erase.mpr ⟨fun he => h1 (by rw [← he]; simp [σ]), hT γ hγT⟩⟩
    exact hsplit S hσ_mem hroot
  have hua_inv_sq : ∀ {a : ℝ},
      (∀ β ∈ (posRoots H b).erase i.1, 0 < evalRoot H b (xa a) β / evalRoot H b x₀ β) →
      (ua a) ^ (-2 : ℤ) =
        ∏ β ∈ (posRoots H b).erase i.1,
          (evalRoot H b (xa a) β) ^ ((rootSystem H).pairingIn ℤ i.1 β) := by
    intro a hr
    have hexp : (ua a) ^ (-2 : ℤ) =
        Real.exp (∑ β ∈ (posRoots H b).erase i.1,
          ((rootSystem H).pairingIn ℤ i.1 β : ℝ) *
            Real.log (evalRoot H b (xa a) β / evalRoot H b x₀ β)) := by
      have : (ua a) ^ (-2 : ℤ) = ((ua a) ^ (2 : ℕ))⁻¹ := by simp [zpow_neg]
      rw [this, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1; push_cast; ring
    rw [hexp, Real.exp_sum]
    calc (∏ β ∈ (posRoots H b).erase i.1,
            Real.exp (((rootSystem H).pairingIn ℤ i.1 β : ℝ) *
              Real.log (evalRoot H b (xa a) β / evalRoot H b x₀ β)))
        = ∏ β ∈ (posRoots H b).erase i.1,
            (evalRoot H b (xa a) β / evalRoot H b x₀ β) ^
              ((rootSystem H).pairingIn ℤ i.1 β) := by
          refine Finset.prod_congr rfl fun β hβ => ?_
          rw [mul_comm, Real.exp_mul, Real.exp_log (hr β hβ), Real.rpow_intCast]
      _ = (∏ β ∈ (posRoots H b).erase i.1,
            (evalRoot H b (xa a) β) ^ ((rootSystem H).pairingIn ℤ i.1 β)) /
          (∏ β ∈ (posRoots H b).erase i.1,
            (evalRoot H b x₀ β) ^ ((rootSystem H).pairingIn ℤ i.1 β)) := by
          simp_rw [div_zpow]; rw [Finset.prod_div_distrib]
      _ = _ := by rw [hx₀_pair_prod, div_one]
  -- Step 4: Express `mainSum (xa a)` via the regular `SL₂(ℂ)` matrix `matReg a` on each `W_p`!
  let matReg : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun a =>
    !![Complex.I * (((ua a - (ua a)⁻¹) / a : ℝ) : ℂ), Complex.I / (ua a : ℂ);
       Complex.I / (ua a : ℂ), -Complex.I * (a : ℂ) / (ua a : ℂ)]
  let matLim : Matrix (Fin 2) (Fin 2) ℂ :=
    !![Complex.I * ((2 * u' : ℝ) : ℂ), Complex.I; Complex.I, 0]
  have hmat_tend : ∀ α β : Fin 2,
      Filter.Tendsto (fun a => matReg a α β) (nhdsWithin 0 (Set.Ioi 0)) (nhds (matLim α β)) := by
    intro α β
    have huaC : Filter.Tendsto (fun a : ℝ => (ua a : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
      (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.comp hua_cont
    have haC : Filter.Tendsto (fun a : ℝ => (a : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    fin_cases α <;> fin_cases β
    · change Filter.Tendsto (fun a => Complex.I * (((ua a - (ua a)⁻¹) / a : ℝ) : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.I * ((2 * u' : ℝ) : ℂ)))
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hdiff_quot).const_mul Complex.I
    · change Filter.Tendsto (fun a : ℝ => Complex.I / (ua a : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds Complex.I)
      have h : Filter.Tendsto (fun a : ℝ => Complex.I / (ua a : ℂ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.I / 1)) :=
        Filter.Tendsto.div tendsto_const_nhds huaC one_ne_zero
      rwa [div_one] at h
    · change Filter.Tendsto (fun a : ℝ => Complex.I / (ua a : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds Complex.I)
      have h : Filter.Tendsto (fun a : ℝ => Complex.I / (ua a : ℂ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.I / 1)) :=
        Filter.Tendsto.div tendsto_const_nhds huaC one_ne_zero
      rwa [div_one] at h
    · change Filter.Tendsto (fun a : ℝ => -Complex.I * (a : ℂ) / (ua a : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
      have h : Filter.Tendsto (fun a : ℝ => -Complex.I * (a : ℂ) / (ua a : ℂ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Complex.I * 0 / 1)) :=
        Filter.Tendsto.div (haC.const_mul (-Complex.I)) huaC one_ne_zero
      have hz : (-Complex.I * 0 / 1 : ℂ) = 0 := by ring
      rwa [hz] at h
  let pref : PrimIdx H b Eplus V i → ℝ → ℂ := fun p a =>
    ((-1 : ℂ) ^ wtHt H b Λ p.1.1) *
      ((∏ β ∈ (posRoots H b).erase i.1,
        (evalRoot H b (xa a) β) ^ (-kappa H b i₀ Λ p.1.1 β) : ℝ) : ℂ) *
      ((Complex.I * (ua a : ℂ)) ^ (-(primDeg H b i₀ Λ i p : ℤ)))
  have hpref_tend : ∀ p : PrimIdx H b Eplus V i,
      Filter.Tendsto (pref p) (nhdsWithin 0 (Set.Ioi 0)) (nhds (pref p 0)) := fun p => by
    refine Filter.Tendsto.mul (Filter.Tendsto.mul tendsto_const_nhds ?_) ?_
    · refine Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_finsetProd _ fun β hβ => ?_)
      exact Filter.Tendsto.zpow₀
        (((hev_cont β).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
        (-kappa H b i₀ Λ p.1.1 β) (Or.inl (by rw [hxa0]; exact hroot β hβ))
    · have hIu : Filter.Tendsto (fun a => Complex.I * (ua a : ℂ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.I * (ua 0 : ℂ))) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (hua0.symm ▸ hua_cont)).const_mul _
      have hIu_ne : Complex.I * (ua 0 : ℂ) ≠ 0 := by
        rw [hua0, Complex.ofReal_one, mul_one]; exact Complex.I_ne_zero
      exact Filter.Tendsto.zpow₀ hIu (-(primDeg H b i₀ Λ i p : ℤ)) (Or.inl hIu_ne)
  let sumFormula : ℝ → ℝ := fun a =>
    (∑ p : PrimIdx H b Eplus V i,
      ∑ r ∈ Finset.range (primDeg H b i₀ Λ i p + 1),
        pref p a * sl2Coeff H b (Eminus := Eminus) i₀ Λ i p r (vOp H b hchev hhw hform i (xa a) v₀) *
          inner ℂ (vOp H b hchev hhw hform i (xa a) v₀)
            (sl2Emb H b (Eminus := Eminus) i₀ Λ i p
              (tensAct (primDeg H b i₀ Λ i p) (if a = 0 then matLim else matReg a)
                (basisQ (primDeg H b i₀ Λ i p) r)))).re
  have hsum_tend : Filter.Tendsto sumFormula (nhdsWithin 0 (Set.Ioi 0))
      (nhds (sumFormula 0)) := by
    refine Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun r _ => ?_)
    let m := primDeg H b i₀ Λ i p
    have hcoeff_t : Filter.Tendsto
        (fun a => sl2Coeff H b (Eminus := Eminus) i₀ Λ i p r (vOp H b hchev hhw hform i (xa a) v₀))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (sl2Coeff H b (Eminus := Eminus) i₀ Λ i p r (vOp H b hchev hhw hform i (xa 0) v₀))) :=
      (Filter.Tendsto.inner tendsto_const_nhds hya_tend).const_mul _
    have hemb_t : Filter.Tendsto
        (fun a => sl2Emb H b (Eminus := Eminus) i₀ Λ i p
          (tensAct m (if a = 0 then matLim else matReg a) (basisQ m r)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (sl2Emb H b (Eminus := Eminus) i₀ Λ i p (tensAct m matLim (basisQ m r)))) := by
      have hmat_t' : ∀ α β : Fin 2,
          Filter.Tendsto (fun a : ℝ => (if a = 0 then matLim else matReg a) α β)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (matLim α β)) := fun α β =>
        (hmat_tend α β).congr' (by
          filter_upwards [hev_pos] with a ha; rw [if_neg (ne_of_gt ha)])
      have htens_t : ∀ s : Fin (m + 1),
          Filter.Tendsto
            (fun a : ℝ => tensAct m (if a = 0 then matLim else matReg a) (basisQ m r)
              (canonIdx m s))
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds (tensAct m matLim (basisQ m r) (canonIdx m s))) := fun s =>
        tendsto_tensAct_apply m (fun a => if a = 0 then matLim else matReg a) matLim
          (nhdsWithin 0 (Set.Ioi 0)) hmat_t' (basisQ m r) (canonIdx m s)
      exact tendsto_finsetSum (Finset.univ : Finset (Fin (m + 1))) fun s _ =>
        Filter.Tendsto.smul_const (htens_t s) (qVec Eminus i (primVec H b i p) s.1)
    have hemb_t' : Filter.Tendsto
        (fun a => sl2Emb H b (Eminus := Eminus) i₀ Λ i p
          (tensAct m (if a = 0 then matLim else matReg a) (basisQ m r)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (sl2Emb H b (Eminus := Eminus) i₀ Λ i p
          (tensAct m (if (0 : ℝ) = 0 then matLim else matReg 0) (basisQ m r)))) := by
      rwa [if_pos rfl]
    exact ((hpref_tend p).mul hcoeff_t).mul (Filter.Tendsto.inner hya_tend hemb_t')
  refine ⟨sumFormula 0, hsum_tend.congr' ?_, hev_gen⟩
  filter_upwards [hev_pos, hev_roots, hev_gen] with a ha hroots_a hgen
  rw [show sumFormula a = _ from rfl]
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hi_mem : i.1 ∈ posRoots H b :=
    (mem_posRoots H b).mpr (b.isPos_of_mem_support i.2)
  let N := Module.finrank ℂ V + 1
  let y := vOp H b hchev hhw hform i (xa a) v₀
  -- Define the combined diagonal weight operator `cdOp`.
  let cdScalar : Module.Dual ℂ H → ℂ := fun w =>
    (((-1 : ℝ) ^ wtHt H b Λ w *
      ∏ β ∈ posRoots H b, (evalRoot H b (xa a) β) ^ (-kappa H b i₀ Λ w β) : ℝ) : ℂ)
  let cdOp : Module.End ℂ V := ∑ w ∈ omegaFinset H V, cdScalar w • wtProj H w
  have hmain_inner : mainSum H b Eminus i₀ Λ v₀ (xa a) =
      (inner ℂ y
        (nilExp N (((-a⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eplus i))
          (cdOp (nilExp N (((-a⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eminus i)) y)))).re := by
    have hu : uOp H b Eminus Λ (xa a) v₀ =
        nilExp N (((-a⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eminus i)) y := by
      have := congr_arg (fun T : Module.End ℂ V => T v₀)
        (uOp_eq_exp_Eminus_vOp H b hchev hhw hform i hgen)
      simpa [hxa_i, y] using this
    have hadj : ∀ u v : V,
        inner ℂ ((((-a⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eminus i)) u) v =
          inner ℂ u ((((-a⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eplus i)) v) := fun u v => by
      simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, toEnd_apply_apply]
      congr 1
      rw [← inner_conj_symm, ← hform i v u, inner_conj_symm]
    rw [← nilExp_adjoint N hadj, ← hu]
    set z := uOp H b Eminus Λ (xa a) v₀
    simp only [cdOp, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right,
      Complex.re_sum, mainSum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [← wtProj_uOp_v0 H b hchev hhw hform (xa a) hw]
    have hself : inner ℂ z (wtProj H w z) = inner ℂ (wtProj H w z) (wtProj H w z) := by
      have hidem : wtProj H w (wtProj H w z) = wtProj H w z :=
        wtProj_of_mem H (wtProj_mem H w z)
      conv_lhs => rw [← hidem]
      rw [wtProj_selfAdjoint]
    rw [hself]
    simp only [cdScalar]
    rw [Complex.re_ofReal_mul]
    change (-1 : ℝ) ^ wtHt H b Λ w * (inner ℂ (wtProj H w z) (wtProj H w z)).re *
        ∏ β ∈ posRoots H b, evalRoot H b (xa a) β ^ (-kappa H b i₀ Λ w β) = _
    ring
  rw [hmain_inner]
  have hcell : ∀ (p : PrimIdx H b Eplus V i) {r : ℕ}, r ≤ primDeg H b i₀ Λ i p →
      let m := primDeg H b i₀ Λ i p
      nilExp N (((-a⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eplus i))
        (cdOp (nilExp N (((-a⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eminus i))
          (qVec Eminus i (primVec H b i p) r))) =
      pref p a •
        sl2Emb H b (Eminus := Eminus) i₀ Λ i p (tensAct m (matReg a) (basisQ m r)) := by
    intro p r hr m
    set u := ua a
    have hu0 : u ≠ 0 := ne_of_gt (hua_pos a)
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0
    set ζ : ℂ := Complex.I * (u : ℂ) / (a : ℂ)
    have hζ : ζ ≠ 0 := div_ne_zero (mul_ne_zero Complex.I_ne_zero huC) haC
    have hcd_q : ∀ s : Fin (m + 1),
        cdOp (qVec Eminus i (primVec H b i p) s.1) =
          pref p a • sl2Emb H b (Eminus := Eminus) i₀ Λ i p
            (tensAct m !![ζ, 0; 0, ζ⁻¹] (basisQ m s.1)) := by
      intro s
      have hs : s.1 ≤ m := Nat.lt_succ_iff.mp s.2
      have hq_ne := qVec_prim_ne_zero H b hchev hhw hform i p hs
      set ws := p.1.1 - (s.1 : ℂ) • (rootSystem H).root i.1
      have hq_mem : qVec Eminus i (primVec H b i p) s.1 ∈ wtSub H V ws :=
        qVec_mem_wtSub H b hchev i (primVec_mem H b i p).1 s.1
      have hws : ws ∈ omegaFinset H V := (mem_omegaFinset H).mpr ⟨_, hq_mem, hq_ne⟩
      have hcd_app : cdOp (qVec Eminus i (primVec H b i p) s.1) =
          cdScalar ws • qVec Eminus i (primVec H b i p) s.1 := by
        simp only [cdOp, LinearMap.sum_apply, LinearMap.smul_apply]
        rw [Finset.sum_eq_single ws (fun w _ hne => by
            rw [wtProj_of_mem_ne H b hchev hhw hform hne hq_mem, smul_zero])
          (fun h => absurd hws h), wtProj_of_mem H hq_mem]
      rw [hcd_app, tensAct_diag m s.1 hs hζ, map_smul, sl2Emb_basisQ H b i p hs, smul_smul]
      congr 1
      -- Match scalar `cdScalar ws = pref p a * ζ ^ (m - 2 s)`.
      have hht_ws : wtHt H b Λ ws = wtHt H b Λ p.1.1 + s.1 := by
        let c' : b.support → ℕ := fun j => wtCoord H b Λ p.1.1 j + if j = i then s.1 else 0
        have hc' : wtCoord H b Λ ws = c' := wtCoord_eq_of_eq H b (by
          simp only [ws]; conv_lhs => arg 1; rw [wtCoord_spec H b hchev hhw p.1.2]
          simp [c', Nat.cast_add, add_smul, Finset.sum_add_distrib, sub_sub])
        simp [wtHt, hc', c', Finset.sum_add_distrib]
      have hkap_ws : ∀ β : H.root,
          kappa H b i₀ Λ ws β =
            kappa H b i₀ Λ p.1.1 β - (s.1 : ℤ) * (rootSystem H).pairingIn ℤ i.1 β := by
        intro β
        apply Int.cast_injective (α := ℂ)
        rw [kappa_cast_eq H b hchev hhw hws β, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
          kappa_cast_eq H b hchev hhw p.1.2 β]
        simp only [ws, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        congr 2
        simpa using ((rootSystem H).algebraMap_pairingIn ℤ i.1 β).symm
      have hkap_i : kappa H b i₀ Λ ws i.1 = (m : ℤ) - 2 * (s.1 : ℤ) := by
        rw [hkap_ws i.1, (rootSystem H).pairingIn_same ℤ i.1,
          ← primDeg_spec H b hchev hhw hform i p]
        ring
      have hprod_ws :
          (∏ β ∈ posRoots H b, (evalRoot H b (xa a) β) ^ (-kappa H b i₀ Λ ws β)) =
          a ^ (-((m : ℤ) - 2 * (s.1 : ℤ))) *
            (∏ β ∈ (posRoots H b).erase i.1,
              (evalRoot H b (xa a) β) ^ (-kappa H b i₀ Λ p.1.1 β)) *
            u ^ (-2 * (s.1 : ℤ)) := by
        rw [← Finset.mul_prod_erase _ _ hi_mem, evalRoot_simple, hxa_i, hkap_i, mul_assoc]
        congr 1
        have hfac : ∀ β ∈ (posRoots H b).erase i.1,
            (evalRoot H b (xa a) β) ^ (-kappa H b i₀ Λ ws β) =
            (evalRoot H b (xa a) β) ^ (-kappa H b i₀ Λ p.1.1 β) *
              (evalRoot H b (xa a) β) ^ ((s.1 : ℤ) * (rootSystem H).pairingIn ℤ i.1 β) := by
          intro β hβ
          have hnz : evalRoot H b (xa a) β ≠ 0 :=
            hgen.1 β (Finset.mem_of_mem_erase hβ)
          rw [hkap_ws β, ← zpow_add₀ hnz]; congr 1; ring
        rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
        congr 1
        have hpow_s : ∀ β ∈ (posRoots H b).erase i.1,
            (evalRoot H b (xa a) β) ^ ((s.1 : ℤ) * (rootSystem H).pairingIn ℤ i.1 β) =
              ((evalRoot H b (xa a) β) ^ ((rootSystem H).pairingIn ℤ i.1 β)) ^ s.1 := by
          intro β _; rw [mul_comm, zpow_mul, zpow_natCast]
        rw [Finset.prod_congr rfl hpow_s, Finset.prod_pow, ← hua_inv_sq hroots_a,
          ← zpow_natCast, ← zpow_mul]
      simp only [cdScalar, hht_ws, pow_add, hprod_ws, pref]
      push_cast
      have hIu0 : Complex.I * (u : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero huC
      have hζ_id : (Complex.I * (u : ℂ)) ^ (-(m : ℤ)) * ζ ^ ((m : ℤ) - 2 * (s.1 : ℤ)) =
          (-1 : ℂ) ^ s.1 * (a : ℂ) ^ (-((m : ℤ) - 2 * (s.1 : ℤ))) *
            (u : ℂ) ^ (-2 * (s.1 : ℤ)) := by
        have h1 : ζ ^ ((m : ℤ) - 2 * (s.1 : ℤ)) =
            (Complex.I * (u : ℂ)) ^ ((m : ℤ) - 2 * (s.1 : ℤ)) *
              (a : ℂ) ^ (-((m : ℤ) - 2 * (s.1 : ℤ))) := by
          rw [show ζ = Complex.I * (u : ℂ) / (a : ℂ) from rfl, div_zpow, div_eq_mul_inv,
            ← zpow_neg]
        have h2 : (Complex.I * (u : ℂ)) ^ (-(m : ℤ)) *
            (Complex.I * (u : ℂ)) ^ ((m : ℤ) - 2 * (s.1 : ℤ)) =
            (-1 : ℂ) ^ s.1 * (u : ℂ) ^ (-2 * (s.1 : ℤ)) := by
          rw [← zpow_add₀ hIu0, show -(m : ℤ) + ((m : ℤ) - 2 * (s.1 : ℤ)) =
              -2 * (s.1 : ℤ) by ring, mul_zpow]
          congr 1
          rw [zpow_mul, zpow_natCast]
          congr 1
          have : Complex.I ^ (-2 : ℤ) = (Complex.I ^ (2 : ℕ))⁻¹ := by simp [zpow_neg]
          rw [this, Complex.I_sq, inv_neg, inv_one]
        rw [h1, ← mul_assoc, h2]; ring
      set P0 : ℂ := ∏ β ∈ (posRoots H b).erase i.1,
        (evalRoot H b (xa a) β : ℂ) ^ (-kappa H b i₀ Λ p.1.1 β)
      calc (-1 : ℂ) ^ wtHt H b Λ p.1.1 * (-1 : ℂ) ^ s.1 *
            ((a : ℂ) ^ (-(↑m - 2 * (s.1 : ℤ))) * P0 * (u : ℂ) ^ (-2 * (s.1 : ℤ)))
          = (-1 : ℂ) ^ wtHt H b Λ p.1.1 * P0 *
              ((-1 : ℂ) ^ s.1 * (a : ℂ) ^ (-(↑m - 2 * (s.1 : ℤ))) *
                (u : ℂ) ^ (-2 * (s.1 : ℤ))) := by ring
        _ = (-1 : ℂ) ^ wtHt H b Λ p.1.1 * P0 *
              ((Complex.I * (u : ℂ)) ^ (-(m : ℤ)) * ζ ^ ((m : ℤ) - 2 * (s.1 : ℤ))) := by
              rw [← hζ_id]
        _ = (-1 : ℂ) ^ wtHt H b Λ p.1.1 * P0 * (Complex.I * (u : ℂ)) ^ (-(m : ℤ)) *
              ζ ^ ((m : ℤ) - 2 * (s.1 : ℤ)) := by ring
    let gL : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; ((-a⁻¹ : ℝ) : ℂ), 1]
    let gD : Matrix (Fin 2) (Fin 2) ℂ := !![ζ, 0; 0, ζ⁻¹]
    let gU : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), ((-a⁻¹ : ℝ) : ℂ); 0, 1]
    have hstep1 := nilExp_Eminus_qVec H b hchev hhw hform i p ((-a⁻¹ : ℝ) : ℂ) hr
    have hstep2 : cdOp (sl2Emb H b (Eminus := Eminus) i₀ Λ i p (tensAct m gL (basisQ m r))) =
        pref p a • sl2Emb H b (Eminus := Eminus) i₀ Λ i p
          (tensAct m (gD * gL) (basisQ m r)) := by
      rw [sl2Emb_comp_tensAct H b i p gD gL hr, Finset.smul_sum]
      change cdOp (∑ s : Fin (m + 1), _ • qVec Eminus i (primVec H b i p) s.1) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [map_smul, hcd_q s, smul_comm]
    have hstep3 : nilExp N (((-a⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eplus i))
        (sl2Emb H b (Eminus := Eminus) i₀ Λ i p (tensAct m (gD * gL) (basisQ m r))) =
        sl2Emb H b (Eminus := Eminus) i₀ Λ i p
          (tensAct m (gU * (gD * gL)) (basisQ m r)) := by
      rw [sl2Emb_comp_tensAct H b i p gU (gD * gL) hr]
      change (nilExp N _) (∑ s : Fin (m + 1), _ • qVec Eminus i (primVec H b i p) s.1) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun s _ => by
        rw [map_smul, nilExp_Eplus_qVec H b hchev hhw hform i p ((-a⁻¹ : ℝ) : ℂ)
          (Nat.lt_succ_iff.mp s.2)]
    have hmat_eq : gU * (gD * gL) = matReg a := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hζ_inv : ζ⁻¹ = -Complex.I * (a : ℂ) / (u : ℂ) := by
        apply mul_left_cancel₀ hζ
        rw [mul_inv_cancel₀ hζ]
        simp only [ζ]
        field_simp
        rw [Complex.I_sq]; ring
      ext α β
      fin_cases α <;> fin_cases β <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
      · change (1 : ℂ) * (ζ * 1 + 0 * ((-a⁻¹ : ℝ) : ℂ)) +
            ((-a⁻¹ : ℝ) : ℂ) * (0 * 1 + ζ⁻¹ * ((-a⁻¹ : ℝ) : ℂ)) =
            Complex.I * (((u - u⁻¹) / a : ℝ) : ℂ)
        rw [hζ_inv, show ζ = Complex.I * (u : ℂ) / (a : ℂ) from rfl]
        push_cast; field_simp [haC, huC]; ring
      · change (1 : ℂ) * (ζ * 0 + 0 * 1) +
            ((-a⁻¹ : ℝ) : ℂ) * (0 * 0 + ζ⁻¹ * 1) = Complex.I / (u : ℂ)
        rw [hζ_inv]
        push_cast; field_simp [haC, huC]; ring
      · change (0 : ℂ) * (ζ * 1 + 0 * ((-a⁻¹ : ℝ) : ℂ)) +
            (1 : ℂ) * (0 * 1 + ζ⁻¹ * ((-a⁻¹ : ℝ) : ℂ)) = Complex.I / (u : ℂ)
        rw [hζ_inv]
        push_cast; field_simp [haC, huC]; ring
      · change (0 : ℂ) * (ζ * 0 + 0 * 1) +
            (1 : ℂ) * (0 * 0 + ζ⁻¹ * 1) = -Complex.I * (a : ℂ) / (u : ℂ)
        rw [hζ_inv]; ring
    rw [hstep1, hstep2, map_smul, hstep3, hmat_eq]
  have hinner_eq :
      inner ℂ y (nilExp N (((-a⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eplus i))
        (cdOp (nilExp N (((-a⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eminus i)) y))) =
      ∑ p : PrimIdx H b Eplus V i, ∑ r ∈ Finset.range (primDeg H b i₀ Λ i p + 1),
        pref p a * sl2Coeff H b (Eminus := Eminus) i₀ Λ i p r y *
          inner ℂ y (sl2Emb H b (Eminus := Eminus) i₀ Λ i p
            (tensAct (primDeg H b i₀ Λ i p) (if a = 0 then matLim else matReg a)
              (basisQ (primDeg H b i₀ Λ i p) r))) := by
    let ysum : V := ∑ p : PrimIdx H b Eplus V i,
      ∑ r ∈ Finset.range (primDeg H b i₀ Λ i p + 1),
        sl2Coeff H b (Eminus := Eminus) i₀ Λ i p r y • qVec Eminus i (primVec H b i p) r
    have hys : nilExp N (((-a⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eminus i)) y =
        nilExp N (((-a⁻¹ : ℝ) : ℂ) • toEnd ℂ L V (Eminus i)) ysum :=
      congr_arg _ (sum_sl2_decomp H b hchev hhw hform i y).symm
    rw [hys]
    simp only [ysum, map_sum, map_smul, inner_sum, inner_smul_right, if_neg ha0]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r hr => ?_
    rw [hcell p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), inner_smul_right]
    ring
  exact (congr_arg Complex.re hinner_eq).symm

/-! ### Part E: Clearing denominators, hyperplane pole cancellation, and vanishing -/

lemma exists_generic (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀) :
    ∃ y : b.support → ℝ, IsGeneric H b V Λ y ∧ ∀ c : b.support → ℝ,
      c = 0 ∨ True := by
  classical
  -- Show any extra nonzero linear form can be avoided simultaneously with `IsGeneric`.
  have hforms : ∀ (extra : List (b.support → ℝ)), (∀ c ∈ extra, ∃ j, c j ≠ 0) →
      ∃ y : b.support → ℝ, IsGeneric H b V Λ y ∧ ∀ c ∈ extra, ∑ j, c j * y j ≠ 0 := by
    intro extra hextra
    let rForms : List (b.support → ℝ) :=
      (posRoots H b).toList.map fun β j => (rootCoeff H b β j : ℝ)
    let wPairs : List (Module.Dual ℂ H × Module.Dual ℂ H) :=
      ((omegaFinset H V ×ˢ omegaFinset H V).filter fun p => p.1 ≠ p.2).toList
    let wForms : List (b.support → ℝ) :=
      wPairs.map fun p j => (wtCoord H b Λ p.2 j : ℝ) - (wtCoord H b Λ p.1 j : ℝ)
    let allForms := rForms ++ wForms ++ extra
    have hnz : ∀ c ∈ allForms, linPoly c ≠ 0 := by
      intro c hc h0
      have hcz : ∀ j, c j = 0 := fun j => by
        have := congr_arg (MvPolynomial.coeff (Finsupp.single j 1)) h0
        simp only [linPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_X, MvPolynomial.coeff_zero] at this
        rw [Finset.sum_eq_single j (fun k _ hkj => by
            simp [Finsupp.single_eq_single_iff, hkj])
          (fun h => absurd (Finset.mem_univ j) h)] at this
        simpa using this
      simp only [allForms, List.mem_append] at hc
      rcases hc with (hr | hw) | he
      · rcases List.mem_map.mp hr with ⟨β, _, rfl⟩
        rcases rootCoeff_ne_zero H b β with ⟨j, hj⟩
        exact hj (Int.cast_injective (α := ℝ) (by simpa using hcz j))
      · rcases List.mem_map.mp hw with ⟨⟨w₁, w₂⟩, hp, rfl⟩
        have hp' := Finset.mem_filter.mp (Finset.mem_toList.mp hp)
        obtain ⟨hw₁, hw₂⟩ := Finset.mem_product.mp hp'.1
        refine hp'.2 ?_
        rw [wtCoord_spec H b hchev hhw hw₁, wtCoord_spec H b hchev hhw hw₂]
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        have : wtCoord H b Λ w₁ j = wtCoord H b Λ w₂ j :=
          Nat.cast_injective (R := ℝ) (sub_eq_zero.mp (hcz j)).symm
        rw [this]
      · rcases hextra c he with ⟨j, hj⟩
        exact hj (hcz j)
    have hprod : (allForms.map linPoly).prod ≠ 0 := list_prod_ne_zero fun q hq => by
      rcases List.mem_map.mp hq with ⟨c, hc, rfl⟩; exact hnz c hc
    rcases mvPoly_exists_eval_ne_zero hprod with ⟨y, hy⟩
    rw [map_list_prod, List.map_map] at hy
    have hall : ∀ c ∈ allForms, ∑ j, c j * y j ≠ 0 := fun c hc => by
      rw [← eval_linPoly]
      exact ne_zero_of_list_prod_ne_zero hy (List.mem_map.mpr ⟨c, hc, rfl⟩)
    refine ⟨y, ⟨fun β hβ => hall _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨β, Finset.mem_toList.mpr hβ, rfl⟩))),
      fun w₁ hw₁ w₂ hw₂ hne heq => hall _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨(w₁, w₂), Finset.mem_toList.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw₁, hw₂⟩, hne⟩), rfl⟩))) (by
          have : hEig H b Λ y w₁ - hEig H b Λ y w₂ =
              ∑ j, ((wtCoord H b Λ w₂ j : ℝ) - (wtCoord H b Λ w₁ j : ℝ)) * y j := by
            simp only [hEig, sub_mul, Finset.sum_sub_distrib]; ring
          rw [← this, heq, sub_self])⟩,
      fun c hc => hall c (List.mem_append_right _ hc)⟩
  rcases hforms [] (by simp) with ⟨y, hy, _⟩
  exact ⟨y, hy, fun _ => Or.inr trivial⟩

lemma exists_generic_avoiding (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    {c : b.support → ℝ} (hc : ∃ j, c j ≠ 0) :
    ∃ y : b.support → ℝ, IsGeneric H b V Λ y ∧ ∑ j, c j * y j ≠ 0 := by
  rcases exists_generic H b hchev hhw with ⟨y, hy, _⟩
  by_cases hcy : ∑ j, c j * y j ≠ 0
  · exact ⟨y, hy, hcy⟩
  · push Not at hcy
    rcases hc with ⟨j₀, hj₀⟩
    classical
    let z : ℝ → (b.support → ℝ) := fun ε => y + ε • Pi.single j₀ 1
    have hcont_ev : ∀ β, Continuous (fun ε => evalRoot H b (z ε) β) := fun β =>
      continuous_finsetSum _ fun j _ =>
        continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))
    have hcont_eig : ∀ w, Continuous (fun ε => hEig H b Λ (z ε) w) := fun w =>
      Continuous.neg (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const)))
    have hev1 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ∀ β ∈ posRoots H b, evalRoot H b (z ε) β ≠ 0 := by
      rw [Filter.eventually_all_finset]; intro β hβ
      exact ((hcont_ev β).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne
        (by simpa [z] using hy.1 β hβ)
    have hev2 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ∀ w₁ ∈ omegaFinset H V, ∀ w₂ ∈ omegaFinset H V,
          w₁ ≠ w₂ → hEig H b Λ (z ε) w₁ ≠ hEig H b Λ (z ε) w₂ := by
      rw [Filter.eventually_all_finset]; intro w₁ hw₁
      rw [Filter.eventually_all_finset]; intro w₂ hw₂
      by_cases hne : w₁ ≠ w₂
      · exact (((hcont_eig w₁).sub (hcont_eig w₂)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds).eventually_ne
          (by simpa [z, sub_ne_zero] using hy.2 w₁ hw₁ w₂ hw₂ hne) |>.mono
          fun ε h _ => sub_ne_zero.mp h
      · exact Filter.Eventually.of_forall fun _ h => absurd h hne
    have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        0 < ε ∧ IsGeneric H b V Λ (z ε) := by
      filter_upwards [self_mem_nhdsWithin, hev1, hev2] with ε h1 h2 h3
      exact ⟨h1, h2, h3⟩
    rcases (hev.and self_mem_nhdsWithin).exists with ⟨ε, ⟨hε, hgz⟩, _⟩
    refine ⟨z ε, hgz, ?_⟩
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      hcy, zero_add, Pi.single_apply]
    simp [ne_of_gt hε, hj₀]

/-- Representation of `f : (b.support → ℝ) → ℝ` on `IsGeneric` as a polynomial divided by a product
of nonzero linear forms. -/
def IsGenRat (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule L V] [LieModule ℂ L V] (Λ : Module.Dual ℂ H)
    (f : (b.support → ℝ) → ℝ) : Prop :=
  ∃ (fs : List (b.support → ℝ)) (P : MvPolynomial b.support ℝ),
    (∀ c ∈ fs, ∃ j, c j ≠ 0) ∧
    ∀ x : b.support → ℝ, IsGeneric H b V Λ x →
      MvPolynomial.eval x (fs.map linPoly).prod * f x = MvPolynomial.eval x P

omit [LieModule.IsIrreducible ℂ L V] in
lemma isGenRat_zero (Λ : Module.Dual ℂ H) {f : (b.support → ℝ) → ℝ} (hf : ∀ x, f x = 0) :
    IsGenRat H b V Λ f :=
  ⟨[], 0, fun _ hc => (List.not_mem_nil hc).elim, fun x _ => by rw [hf x, mul_zero, map_zero]⟩

omit [LieModule.IsIrreducible ℂ L V] in
lemma isGenRat_congr (Λ : Module.Dual ℂ H) {f₁ f₂ : (b.support → ℝ) → ℝ}
    (h : ∀ x, f₁ x = f₂ x) : IsGenRat H b V Λ f₁ → IsGenRat H b V Λ f₂ :=
  fun ⟨fs, P, hfs, e⟩ => ⟨fs, P, hfs, fun x hx => by rw [← h x]; exact e x hx⟩

omit [LieModule.IsIrreducible ℂ L V] in
lemma isGenRat_mul (Λ : Module.Dual ℂ H) {f₁ f₂ : (b.support → ℝ) → ℝ} :
    IsGenRat H b V Λ f₁ → IsGenRat H b V Λ f₂ → IsGenRat H b V Λ (fun x => f₁ x * f₂ x) := by
  rintro ⟨fs₁, P₁, h1, e1⟩ ⟨fs₂, P₂, h2, e2⟩
  refine ⟨fs₁ ++ fs₂, P₁ * P₂, fun c hc => ?_, fun x hx => ?_⟩
  · rcases List.mem_append.mp hc with h | h
    · exact h1 c h
    · exact h2 c h
  · rw [List.map_append, List.prod_append, map_mul, map_mul, ← e1 x hx, ← e2 x hx]
    ring

omit [LieModule.IsIrreducible ℂ L V] in
lemma isGenRat_add (Λ : Module.Dual ℂ H) {f₁ f₂ : (b.support → ℝ) → ℝ} :
    IsGenRat H b V Λ f₁ → IsGenRat H b V Λ f₂ → IsGenRat H b V Λ (fun x => f₁ x + f₂ x) := by
  rintro ⟨fs₁, P₁, h1, e1⟩ ⟨fs₂, P₂, h2, e2⟩
  refine ⟨fs₁ ++ fs₂, (fs₂.map linPoly).prod * P₁ + (fs₁.map linPoly).prod * P₂,
    fun c hc => ?_, fun x hx => ?_⟩
  · rcases List.mem_append.mp hc with h | h
    · exact h1 c h
    · exact h2 c h
  · rw [List.map_append, List.prod_append, map_mul, map_add, map_mul, map_mul,
      mul_add, ← e1 x hx, ← e2 x hx]
    ring

omit [LieModule.IsIrreducible ℂ L V] in
lemma isGenRat_sum {α : Type u} (Λ : Module.Dual ℂ H) (S : Finset α)
    (f : α → (b.support → ℝ) → ℝ) (hf : ∀ a ∈ S, IsGenRat H b V Λ (f a)) :
    IsGenRat H b V Λ (fun x => ∑ a ∈ S, f a x) := by
  induction S using Finset.induction_on with
  | empty => exact isGenRat_zero H b Λ fun _ => Finset.sum_empty
  | @insert a T hna ih =>
    refine isGenRat_congr H b Λ (fun x => (Finset.sum_insert hna).symm)
      (isGenRat_add H b Λ (hf a (Finset.mem_insert_self a T))
        (ih fun z hz => hf z (Finset.mem_insert_of_mem hz)))

omit [LieModule.IsIrreducible ℂ L V] in
lemma pathDenom_inv_isGenRat (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    {w : Module.Dual ℂ H} (hw : w ∈ omegaFinset H V)
    (σ : List b.support) (r : ℝ) (hend : endWeight H Λ σ = w)
    (hr0 : applyLowering Eminus v₀ σ = 0 → r = 0) :
    IsGenRat H b V Λ (fun x => (pathDenom x σ)⁻¹ * r) := by
  have den_as_prod : ∀ σ : List b.support,
      ∃ fs : List (b.support → ℝ),
        (∀ c ∈ fs, ∃ j, c j ≠ 0) ∧
        ∀ x : b.support → ℝ, pathDenom x σ = MvPolynomial.eval x (fs.map linPoly).prod := by
    intro σ
    induction σ with
    | nil => exact ⟨[], by simp, fun _ => by simp [pathDenom]⟩
    | cons i rest ih =>
      rcases ih with ⟨fs, hfs, heq⟩
      let c : b.support → ℝ := fun j => -(((i :: rest).count j : ℕ) : ℝ)
      have hc : ∃ j, c j ≠ 0 := ⟨i, by
        simp only [c, List.count_cons_self, neg_ne_zero]
        exact_mod_cast Nat.succ_ne_zero (rest.count i)⟩
      refine ⟨c :: fs, fun d hd => (List.mem_cons.mp hd).elim (fun h => h ▸ hc) (hfs d),
        fun x => ?_⟩
      simp only [pathDenom, List.map_cons, List.prod_cons, map_mul, ← heq x, eval_linPoly]
      congr 1
      have hcnt : ∀ l : List b.support,
          ∑ j : b.support, -((l.count j : ℝ)) * x j = -(l.map x).sum := by
        intro l; induction l with
        | nil => simp
        | cons a tl ihtl =>
          have : ∀ j : b.support, ((a :: tl).count j : ℝ) =
              (tl.count j : ℝ) + if j = a then 1 else 0 := by
            intro j; by_cases h : j = a
            · subst h; simp [List.count_cons_self]
            · simp [List.count_cons_of_ne (Ne.symm h), h]
          simp_rw [this, neg_add, add_mul]
          rw [Finset.sum_add_distrib, ihtl]
          simp [List.map_cons, List.sum_cons]
      simpa [c] using (hcnt (i :: rest)).symm
  -- Note: for `x ∈ IsGeneric`, `pathDenom x σ` can vanish ONLY for paths whose suffix sum happens
  -- to vanish, wait — in `pathVec x w` (`endWeight Λ σ = w ∈ Ω`), EVERY visited weight `w_a` of a
  -- NONZERO vector `applyLowering Eminus v₀ σ ≠ 0` lies in `Ω` (since its prefix lowering is
  -- nonzero!) AND `w_a ≠ w`, so `hEig x w - hEig x w_a ≠ 0` on `IsGeneric`!!
  have hden_ne_of_apply_ne : ∀ {x : b.support → ℝ}, IsGeneric H b V Λ x →
      ∀ {cur : Module.Dual ℂ H} {z : V}, z ∈ wtSub H V cur →
      ∀ (σ : List b.support), applyLowering Eminus z σ ≠ 0 →
      endWeight H cur σ ∈ omegaFinset H V →
      (∃ c : b.support → ℕ, cur = Λ - ∑ j, (c j : ℂ) • (rootSystem H).root j.1) →
      (∀ (cur' : Module.Dual ℂ H) (z' : V), z' ∈ wtSub H V cur' → z' ≠ 0 →
        cur' ∈ omegaFinset H V) →
      (∀ i : b.support, Eminus i ∈ rootSpace H (-i.1.1)) →
      pathDenom x σ ≠ 0 := by
    intro x hx cur z hz σ
    induction σ generalizing cur z with
    | nil => intros; simp [pathDenom]
    | cons i rest ih =>
      intro happ hend ⟨c, hcur⟩ hmemΩ hEm
      have hz0 : z ≠ 0 := fun h0 => happ (by
        clear ih hend; subst h0
        have : ∀ l : List b.support, applyLowering Eminus (0 : V) l = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons a tl ihtl => simpa [applyLowering] using ihtl
        simpa [applyLowering] using this rest)
      have hcurΩ : cur ∈ omegaFinset H V := hmemΩ cur z hz hz0
      have hstep_wt : ⁅Eminus i, z⁆ ∈ wtSub H V (cur - (rootSystem H).root i.1) := by
        simpa [sub_eq_add_neg] using lie_mem_wtSub_of_mem_rootSpace H
          (α := -(rootSystem H).root i.1) (hEm i) hz
      have hrest := ih hstep_wt happ hend
        ⟨fun j => c j + if j = i then 1 else 0, by
          rw [hcur]; simp [Nat.cast_add, add_smul, Finset.sum_add_distrib, sub_sub]⟩
        hmemΩ hEm
      simp only [pathDenom]
      refine mul_ne_zero ?_ hrest
      set w := endWeight H (cur - (rootSystem H).root i.1) rest
      have hcc : wtCoord H b Λ cur = c := wtCoord_eq_of_eq H b hcur
      have hcw : wtCoord H b Λ w = fun j => c j + (i :: rest).count j := by
        refine wtCoord_eq_of_eq H b ?_
        have h1 : w = endWeight H cur (i :: rest) := rfl
        rw [h1, endWeight_eq_sub_sum, hcur]
        have hls : ((i :: rest).map fun a : b.support => (rootSystem H).root a.1).sum =
            ∑ j : b.support, ((i :: rest).count j : ℂ) • (rootSystem H).root j.1 :=
          sub_right_inj.mp (by
            have h1 := endWeight_eq_sub_sum H b (cur := Λ) (i :: rest)
            have h2 := endWeight_eq_sub_count H b (Λ := Λ) (i :: rest)
            exact h1.symm.trans h2)
        rw [hls]; simp [Nat.cast_add, add_smul, Finset.sum_add_distrib, sub_sub]
      have hw_ne : w ≠ cur := fun he => by
        have := congr_fun (he ▸ hcw) i
        rw [hcc, List.count_cons_self] at this
        omega
      have hdiff : -(x i + (rest.map x).sum) = hEig H b Λ x w - hEig H b Λ x cur := by
        have hcnt : ∀ l : List b.support,
            ∑ j : b.support, (l.count j : ℝ) * x j = (l.map x).sum := by
          intro l; induction l with
          | nil => simp
          | cons a tl ihtl =>
            have : ∀ j : b.support, ((a :: tl).count j : ℝ) =
                (tl.count j : ℝ) + if j = a then 1 else 0 := by
              intro j; by_cases h : j = a
              · subst h; simp [List.count_cons_self]
              · simp [List.count_cons_of_ne (Ne.symm h), h]
            simp_rw [this, add_mul]; rw [Finset.sum_add_distrib, ihtl]
            simp [List.map_cons, List.sum_cons, add_comm]
        simp only [hEig, hcw, hcc, Nat.cast_add, add_mul, Finset.sum_add_distrib,
          hcnt (i :: rest), List.map_cons, List.sum_cons]
        ring
      rw [hdiff]
      exact sub_ne_zero.mpr (hx.2 w hend cur hcurΩ hw_ne)
  by_cases happ : applyLowering Eminus v₀ σ = 0
  · exact isGenRat_zero H b Λ fun x => by rw [hr0 happ, mul_zero]
  · rcases den_as_prod σ with ⟨fs, hfs, heq⟩
    refine ⟨fs, MvPolynomial.C r, hfs, fun x hx => ?_⟩
    have hnz : pathDenom x σ ≠ 0 :=
      hden_ne_of_apply_ne hx hhw.2.2.1 σ happ (hend.symm ▸ hw) ⟨0, by simp⟩
        (fun u z hz hz0 => (mem_omegaFinset H).mpr ⟨z, hz, hz0⟩)
        (fun i => (hchev i).2.1)
    rw [← heq x, ← mul_assoc, mul_inv_cancel₀ hnz, one_mul, MvPolynomial.eval_C]

omit [LieModule.IsIrreducible ℂ L V] in
lemma pathVec_norm_isGenRat (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    {w : Module.Dual ℂ H} (hw : w ∈ omegaFinset H V) :
    IsGenRat H b V Λ (fun x => (-1 : ℝ) ^ wtHt H b Λ w *
      (inner ℂ (pathVec H b Eminus Λ v₀ x w) (pathVec H b Eminus Λ v₀ x w)).re) := by
  let Idx := Fin (wtHt H b Λ w) → b.support
  let F : Idx × Idx → (b.support → ℝ) → ℝ := fun p x =>
    if endWeight H Λ (List.ofFn p.1) = w ∧ endWeight H Λ (List.ofFn p.2) = w then
      (pathDenom x (List.ofFn p.1))⁻¹ *
        ((pathDenom x (List.ofFn p.2))⁻¹ *
          ((-1 : ℝ) ^ wtHt H b Λ w *
            (inner ℂ (applyLowering Eminus v₀ (List.ofFn p.1))
              (applyLowering Eminus v₀ (List.ofFn p.2))).re))
    else 0
  have hexpand : ∀ x,
      ∑ p : Idx × Idx, F p x =
      (-1 : ℝ) ^ wtHt H b Λ w *
        (inner ℂ (pathVec H b Eminus Λ v₀ x w) (pathVec H b Eminus Λ v₀ x w)).re := fun x => by
    symm
    let term : Idx → V := fun σ =>
      if endWeight H Λ (List.ofFn σ) = w then
        (((pathDenom x (List.ofFn σ))⁻¹ : ℝ) : ℂ) • applyLowering Eminus v₀ (List.ofFn σ)
      else 0
    have hpv : pathVec H b Eminus Λ v₀ x w = ∑ σ : Idx, term σ := by
      have hft : ∀ (f1 f2 : Fintype Idx) (g1 g2 : Idx → V),
          (∀ σ, g1 σ = g2 σ) →
          @Finset.sum Idx V _ (@Finset.univ Idx f1) g1 =
            @Finset.sum Idx V _ (@Finset.univ Idx f2) g2 := by
        intro f1 f2 g1 g2 hg; cases Subsingleton.elim f1 f2
        exact Finset.sum_congr rfl fun σ _ => hg σ
      exact hft _ _ _ _ fun _ => rfl
    rw [hpv, sum_inner]
    have hre : (∑ σ₁ : Idx, inner ℂ (term σ₁) (∑ σ₂ : Idx, term σ₂)).re =
        ∑ p : Idx × Idx, (inner ℂ (term p.1) (term p.2)).re := by
      calc (∑ σ₁ : Idx, inner ℂ (term σ₁) (∑ σ₂ : Idx, term σ₂)).re
          = ∑ σ₁ : Idx, ∑ σ₂ : Idx, (inner ℂ (term σ₁) (term σ₂)).re := by
              rw [Complex.re_sum]
              exact Finset.sum_congr rfl fun σ₁ _ => by rw [inner_sum, Complex.re_sum]
        _ = ∑ p : Idx × Idx, (inner ℂ (term p.1) (term p.2)).re :=
              (Finset.sum_product' Finset.univ Finset.univ
                (fun a b => (inner ℂ (term a) (term b)).re)).symm
    rw [hre, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨σ₁, σ₂⟩ _ => ?_
    dsimp only [term, F]
    by_cases h1 : endWeight H Λ (List.ofFn σ₁) = w
    · by_cases h2 : endWeight H Λ (List.ofFn σ₂) = w
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
        ring
      · have h12 : ¬(endWeight H Λ (List.ofFn σ₁) = w ∧ endWeight H Λ (List.ofFn σ₂) = w) :=
          fun h => h2 h.2
        rw [if_neg h2, if_neg h12, inner_zero_right, Complex.zero_re, mul_zero]
    · have h12 : ¬(endWeight H Λ (List.ofFn σ₁) = w ∧ endWeight H Λ (List.ofFn σ₂) = w) :=
        fun h => h1 h.1
      rw [if_neg h1, if_neg h12, inner_zero_left, Complex.zero_re, mul_zero]
  refine isGenRat_congr H b Λ hexpand
    (isGenRat_sum H b Λ (Finset.univ : Finset (Idx × Idx)) F ?_)
  rintro ⟨σ₁, σ₂⟩ _
  by_cases h1 : endWeight H Λ (List.ofFn σ₁) = w
  · by_cases h2 : endWeight H Λ (List.ofFn σ₂) = w
    · let c0 : ℝ := (-1 : ℝ) ^ wtHt H b Λ w *
        (inner ℂ (applyLowering Eminus v₀ (List.ofFn σ₁))
          (applyLowering Eminus v₀ (List.ofFn σ₂))).re
      by_cases ha1 : applyLowering Eminus v₀ (List.ofFn σ₁) = 0
      · refine isGenRat_zero H b Λ fun x => ?_
        have h0c : c0 = 0 := by
          dsimp only [c0]; rw [ha1, inner_zero_left, Complex.zero_re, mul_zero]
        have hif : F (σ₁, σ₂) x =
            (pathDenom x (List.ofFn σ₁))⁻¹ * ((pathDenom x (List.ofFn σ₂))⁻¹ * c0) :=
          if_pos ⟨h1, h2⟩
        rw [hif, h0c, mul_zero, mul_zero]
      · have hr1 := pathDenom_inv_isGenRat H b hchev hhw hw (List.ofFn σ₁) 1 h1
          (fun h => absurd h ha1)
        have hr2 := pathDenom_inv_isGenRat H b hchev hhw hw (List.ofFn σ₂) c0 h2
          (fun h => by dsimp only [c0]; rw [h, inner_zero_right, Complex.zero_re, mul_zero])
        refine isGenRat_congr H b Λ (fun x => ?_) (isGenRat_mul H b Λ hr1 hr2)
        have hif : F (σ₁, σ₂) x =
            (pathDenom x (List.ofFn σ₁))⁻¹ * ((pathDenom x (List.ofFn σ₂))⁻¹ * c0) :=
          if_pos ⟨h1, h2⟩
        rw [hif, mul_one]
    · exact isGenRat_zero H b Λ fun _ => if_neg (fun h => h2 h.2)
  · exact isGenRat_zero H b Λ fun _ => if_neg (fun h => h1 h.1)

omit [LieModule.IsIrreducible ℂ L V] in
/-- Clearing all linear denominators in `mainSum` yields a list `fs` of nonzero linear forms and a
real polynomial `P` with `eval x (fs.map linPoly).prod * mainSum x = eval x P` on `IsGeneric`. -/
lemma mainSum_rational (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀) :
    ∃ (fs : List (b.support → ℝ)) (P : MvPolynomial b.support ℝ),
      (∀ c ∈ fs, ∃ j, c j ≠ 0) ∧
      ∀ x : b.support → ℝ, IsGeneric H b V Λ x →
        MvPolynomial.eval x (fs.map linPoly).prod * mainSum H b Eminus i₀ Λ v₀ x =
          MvPolynomial.eval x P := by
  have rational_prod : ∀ {α : Type u} (S : Finset α) (f : α → (b.support → ℝ) → ℝ),
      (∀ a ∈ S, IsGenRat H b V Λ (f a)) →
      IsGenRat H b V Λ (fun x => ∏ a ∈ S, f a x) := by
    intro α S f hf
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨[], 1, fun _ hc => (List.not_mem_nil hc).elim, fun x _ => by simp⟩
    | @insert a T hna ih =>
      refine isGenRat_congr H b Λ (fun x => (Finset.prod_insert hna).symm)
        (isGenRat_mul H b Λ (hf a (Finset.mem_insert_self a T))
          (ih fun z hz => hf z (Finset.mem_insert_of_mem hz)))
  refine isGenRat_sum H b Λ (omegaFinset H V) (fun w x =>
    (-1 : ℝ) ^ wtHt H b Λ w *
      (inner ℂ (pathVec H b Eminus Λ v₀ x w) (pathVec H b Eminus Λ v₀ x w)).re *
      ∏ β ∈ posRoots H b, (evalRoot H b x β) ^ (-kappa H b i₀ Λ w β)) fun w hw => ?_
  have hprod_rat : ∃ (fs : List (b.support → ℝ)) (P : MvPolynomial b.support ℝ),
      (∀ c ∈ fs, ∃ j, c j ≠ 0) ∧
      ∀ x, IsGeneric H b V Λ x →
        MvPolynomial.eval x (fs.map linPoly).prod *
          (∏ β ∈ posRoots H b, (evalRoot H b x β) ^ (-kappa H b i₀ Λ w β)) =
          MvPolynomial.eval x P := by
    refine rational_prod (posRoots H b) _ fun β hβ => ?_
    let cβ : b.support → ℝ := fun j => (rootCoeff H b β j : ℝ)
    have hcβ : ∃ j, cβ j ≠ 0 := by
      rcases rootCoeff_ne_zero H b β with ⟨j, hj⟩
      exact ⟨j, Int.cast_ne_zero.mpr hj⟩
    set k : ℤ := -kappa H b i₀ Λ w β
    by_cases hk : 0 ≤ k
    · let n : ℕ := k.toNat
      have hk_eq : k = (n : ℤ) := (Int.toNat_of_nonneg hk).symm
      refine ⟨[], (linPoly cβ) ^ n, fun _ hc => (List.not_mem_nil hc).elim, fun x _ => ?_⟩
      dsimp only
      rw [List.map_nil, List.prod_nil, map_one, one_mul, map_pow, eval_linPoly,
        hk_eq, zpow_natCast]
      rfl
    · have hn : 0 ≤ -k := by omega
      let n : ℕ := (-k).toNat
      have hk_eq : k = -(n : ℤ) := by
        have h1 : (n : ℤ) = -k := Int.toNat_of_nonneg hn
        change k = -(n : ℤ)
        omega
      refine ⟨List.replicate n cβ, 1,
        fun c hc => (List.eq_of_mem_replicate hc) ▸ hcβ, fun x hx => ?_⟩
      dsimp only
      rw [List.map_replicate, List.prod_replicate, map_pow, eval_linPoly,
        hk_eq, zpow_neg, zpow_natCast, map_one]
      have hev : (∑ j, cβ j * x j) = evalRoot H b x β := rfl
      rw [hev, mul_inv_cancel₀ (pow_ne_zero n (hx.1 β hβ))]
  exact isGenRat_mul H b Λ (pathVec_norm_isGenRat H b hchev hhw hw) hprod_rat

/-- Every positive root `β ∈ posRoots H b` is mapped to some simple root `α_i` (`i ∈ b.support`)
by an iterated simple reflection `wAct ws`. -/
lemma exists_wAct_root_eq_simple' (hB : IsInvariantWeightForm H B)
    {β : H.root} (hβ : β ∈ posRoots H b) :
    ∃ (ws : List b.support) (i : b.support),
      ∀ x : b.support → ℝ, evalRoot H b (wAct H b ws x) β = x i := by
  suffices hgen : ∀ n : ℕ, ∀ γ : H.root, γ ∈ posRoots H b →
      (∑ k : b.support, (rootCoeff H b γ k).toNat) = n →
      ∃ (ws : List b.support) (i : b.support),
        ∀ x : b.support → ℝ, evalRoot H b (wAct H b ws x) γ = x i from
    hgen _ β hβ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro γ hγ hsum
    by_cases hmem : γ ∈ b.support
    · exact ⟨[], ⟨γ, hmem⟩, fun x => evalRoot_simple H b x ⟨γ, hmem⟩⟩
    · have hpos_norm : 0 < (B ((rootSystem H).root γ) ((rootSystem H).root γ)).re := (hB.2.2 γ).1
      have hexp : (B ((rootSystem H).root γ) ((rootSystem H).root γ)).re =
          ∑ k : b.support, (rootCoeff H b γ k : ℝ) *
            (B ((rootSystem H).root γ) ((rootSystem H).root k.1)).re := by
        conv_lhs => arg 1; arg 2; rw [rootCoeff_spec H b γ]
        simp [map_sum, map_smul, Complex.re_sum]
      have hex_j : ∃ idx : b.support, 0 < (rootSystem H).pairingIn ℤ γ idx.1 := by
        by_contra hall; push Not at hall
        have hle : ∑ k : b.support, (rootCoeff H b γ k : ℝ) *
            (B ((rootSystem H).root γ) ((rootSystem H).root k.1)).re ≤ 0 := by
          refine Finset.sum_nonpos fun k _ => ?_
          have hc_nn : (0 : ℝ) ≤ (rootCoeff H b γ k : ℝ) :=
            Int.cast_nonneg_iff.mpr (rootCoeff_nonneg_of_pos H b hγ k)
          have hkk : 0 < (B ((rootSystem H).root k.1) ((rootSystem H).root k.1)).re :=
            (hB.2.2 k.1).1
          have hcor := two_mul_form_root H hB ((rootSystem H).root γ) k.1
          have hpC : ((rootSystem H).root γ) (coroot k.1.1) =
              ((rootSystem H).pairingIn ℤ γ k.1 : ℂ) := by
            simpa using ((rootSystem H).algebraMap_pairingIn ℤ γ k.1).symm
          have hBk : B ((rootSystem H).root γ) ((rootSystem H).root k.1) =
              ((2 : ℂ)⁻¹ * ((rootSystem H).pairingIn ℤ γ k.1 : ℂ)) *
                B ((rootSystem H).root k.1) ((rootSystem H).root k.1) := by
            have hcor' : 2 * B ((rootSystem H).root γ) ((rootSystem H).root k.1) =
                ((rootSystem H).pairingIn ℤ γ k.1 : ℂ) *
                  B ((rootSystem H).root k.1) ((rootSystem H).root k.1) := by
              rw [hcor, ← hpC]; rfl
            linear_combination (2 : ℂ)⁻¹ * hcor'
          have hre : (B ((rootSystem H).root γ) ((rootSystem H).root k.1)).re =
              (2 : ℝ)⁻¹ * ((rootSystem H).pairingIn ℤ γ k.1 : ℝ) *
                (B ((rootSystem H).root k.1) ((rootSystem H).root k.1)).re := by
            have hq : B ((rootSystem H).root γ) ((rootSystem H).root k.1) =
                (((2 : ℝ)⁻¹ * ((rootSystem H).pairingIn ℤ γ k.1 : ℝ) : ℝ) : ℂ) *
                  B ((rootSystem H).root k.1) ((rootSystem H).root k.1) := by
              rw [hBk]; push_cast; ring
            rw [hq, Complex.re_ofReal_mul]
          have hpk : ((rootSystem H).pairingIn ℤ γ k.1 : ℝ) ≤ 0 := by exact_mod_cast hall k
          exact mul_nonpos_of_nonneg_of_nonpos hc_nn
            (by rw [hre]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hkk.le)
        linarith
      rcases hex_j with ⟨idx, hpair⟩
      have hne : γ ≠ idx.1 := fun he => hmem (he ▸ idx.2)
      have hγ' : (rootSystem H).reflectionPerm idx.1 γ ∈ posRoots H b := by
        let _ := (rootSystem H).indexNeg
        let σγ := (rootSystem H).reflectionPerm idx.1 γ
        by_cases hp : b.IsPos σγ
        · exact (mem_posRoots H b).mpr hp
        · exfalso
          have hex_k : ∃ k : b.support, k ≠ idx ∧ 0 < rootCoeff H b γ k := by
            by_contra hno; push Not at hno
            have h0 : ∀ k : b.support, k ≠ idx → rootCoeff H b γ k = 0 := fun k hk =>
              le_antisymm (hno k hk) (rootCoeff_nonneg_of_pos H b hγ k)
            have hsm : (rootSystem H).root γ =
                (rootCoeff H b γ idx : ℂ) • (rootSystem H).root idx.1 := by
              rw [rootCoeff_spec H b γ, Finset.sum_eq_single idx
                (fun k _ hk => by rw [h0 k hk, Int.cast_zero, zero_smul])
                (fun h => absurd (Finset.mem_univ idx) h)]
            have _ : IsAddTorsionFree (Module.Dual ℂ H) :=
              ⟨fun n hn φ ψ h => (smul_right_injective (Module.Dual ℂ H)
                (Nat.cast_ne_zero (R := ℂ).mpr hn))
                (by simpa only [Nat.cast_smul_eq_nsmul] using h)⟩
            have _ : IsAddTorsionFree H :=
              ⟨fun n hn φ ψ h => (smul_right_injective H
                (Nat.cast_ne_zero (R := ℂ).mpr hn))
                (by simpa only [Nat.cast_smul_eq_nsmul] using h)⟩
            have hpm : (rootCoeff H b γ idx : ℂ) = 1 ∨ (rootCoeff H b γ idx : ℂ) = -1 :=
              b.eq_one_or_neg_one_of_mem_support_of_smul_mem idx.1 idx.2 (rootCoeff H b γ idx : ℂ) ⟨γ, hsm⟩
            rcases hpm with h1 | hm1
            · rw [h1, one_smul] at hsm; exact hne ((rootSystem H).root.injective hsm)
            · have hnn := rootCoeff_nonneg_of_pos H b hγ idx
              have : rootCoeff H b γ idx = -1 :=
                Int.cast_injective (α := ℂ) (by simpa using hm1)
              omega
          rcases hex_k with ⟨k, hki, hkpos⟩
          let δ := -σγ
          have hδ : δ ∈ posRoots H b :=
            (mem_posRoots H b).mpr ((RootPairing.Base.IsPos.neg_iff_not b σγ).mpr hp)
          have hnnδ := rootCoeff_nonneg_of_pos H b hδ k
          have hneg_root : (rootSystem H).root δ = -(rootSystem H).root σγ := by
            have hr := (rootSystem H).root_reflectionPerm σγ σγ
            rw [(rootSystem H).reflection_apply_self] at hr
            exact hr
          have hrc_neg : rootCoeff H b δ =
              fun q => -(rootCoeff H b γ q -
                if q = idx then (rootSystem H).pairingIn ℤ γ idx.1 else 0) :=
            rootCoeff_eq_of_eq H b (by
              rw [hneg_root, (rootSystem H).root_reflectionPerm,
                (rootSystem H).reflection_apply_root, rootCoeff_spec H b γ]
              have hterm_eq : ∀ q : b.support,
                  ((-(rootCoeff H b γ q -
                    if q = idx then (rootSystem H).pairingIn ℤ γ idx.1 else 0) : ℤ) : ℂ) •
                    (rootSystem H).root q.1 =
                  -((rootCoeff H b γ q : ℂ) • (rootSystem H).root q.1 -
                    ((if q = idx then (rootSystem H).pairingIn ℤ γ idx.1 else 0 : ℤ) : ℂ) •
                      (rootSystem H).root q.1) := fun q => by
                rw [Int.cast_neg, neg_smul, Int.cast_sub, sub_smul]
              simp_rw [hterm_eq]
              rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, neg_inj]; congr 1
              symm
              rw [Finset.sum_eq_single idx
                (fun q _ hq => by rw [if_neg hq, Int.cast_zero, zero_smul])
                (fun h => absurd (Finset.mem_univ idx) h), if_pos rfl]
              congr 1; simpa using (rootSystem H).algebraMap_pairingIn ℤ γ idx.1)
          have hδk : rootCoeff H b δ k = -rootCoeff H b γ k := by
            rw [hrc_neg]; simp [hki]
          omega
      have hrc : rootCoeff H b ((rootSystem H).reflectionPerm idx.1 γ) =
          fun k => rootCoeff H b γ k -
            if k = idx then (rootSystem H).pairingIn ℤ γ idx.1 else 0 :=
        rootCoeff_eq_of_eq H b (by
          rw [(rootSystem H).root_reflectionPerm, (rootSystem H).reflection_apply_root,
            rootCoeff_spec H b γ]
          have hs : (∑ k : b.support, ((rootCoeff H b γ k -
              if k = idx then (rootSystem H).pairingIn ℤ γ idx.1 else 0 : ℤ) : ℂ) •
              (rootSystem H).root k.1) =
              (∑ k : b.support, (rootCoeff H b γ k : ℂ) • (rootSystem H).root k.1) -
              ((rootSystem H).pairingIn ℤ γ idx.1 : ℂ) • (rootSystem H).root idx.1 := by
            have h1 : ∀ k : b.support,
                ((rootCoeff H b γ k -
                  if k = idx then (rootSystem H).pairingIn ℤ γ idx.1 else 0 : ℤ) : ℂ) •
                  (rootSystem H).root k.1 =
                (rootCoeff H b γ k : ℂ) • (rootSystem H).root k.1 -
                ((if k = idx then (rootSystem H).pairingIn ℤ γ idx.1 else 0 : ℤ) : ℂ) •
                  (rootSystem H).root k.1 := fun k => by rw [Int.cast_sub, sub_smul]
            simp_rw [h1]; rw [Finset.sum_sub_distrib]; congr 1
            symm
            rw [Finset.sum_eq_single idx
              (fun k _ hk => by rw [if_neg hk, Int.cast_zero, zero_smul])
              (fun h => absurd (Finset.mem_univ idx) h), if_pos rfl]
          rw [hs]; congr 2
          simpa using ((rootSystem H).algebraMap_pairingIn ℤ γ idx.1).symm)
      have hlt : (∑ k : b.support,
          (rootCoeff H b ((rootSystem H).reflectionPerm idx.1 γ) k).toNat) < n := by
        have hz1 : ((∑ k, (rootCoeff H b γ k).toNat : ℕ) : ℤ) =
            ∑ k, rootCoeff H b γ k := by
          rw [Nat.cast_sum]
          exact Finset.sum_congr rfl fun k _ =>
            Int.toNat_of_nonneg (rootCoeff_nonneg_of_pos H b hγ k)
        have hz2 : ((∑ k, (rootCoeff H b
            ((rootSystem H).reflectionPerm idx.1 γ) k).toNat : ℕ) : ℤ) =
            ∑ k, rootCoeff H b ((rootSystem H).reflectionPerm idx.1 γ) k := by
          rw [Nat.cast_sum]
          exact Finset.sum_congr rfl fun k _ =>
            Int.toNat_of_nonneg (rootCoeff_nonneg_of_pos H b hγ' k)
        have hdiff : (∑ k, rootCoeff H b ((rootSystem H).reflectionPerm idx.1 γ) k) =
            (∑ k, rootCoeff H b γ k) - (rootSystem H).pairingIn ℤ γ idx.1 := by
          simp_rw [hrc]; rw [Finset.sum_sub_distrib]; simp
        rw [← hsum]; omega
      rcases ih _ hlt _ hγ' rfl with ⟨ws, i, heq⟩
      exact ⟨idx :: ws, i, fun x => by simp only [wAct, evalRoot_sAct, heq]⟩

/-- `wAct ws` as an algebra endomorphism on `MvPolynomial b.support ℝ`. -/
noncomputable def pullPoly (ws : List b.support) :
    MvPolynomial b.support ℝ →ₐ[ℝ] MvPolynomial b.support ℝ :=
  MvPolynomial.aeval fun j : b.support =>
    ∑ k : b.support, MvPolynomial.C (wAct H b ws (Pi.single k 1) j) * MvPolynomial.X k

lemma wAct_linear (ws : List b.support) (x : b.support → ℝ) (j : b.support) :
    wAct H b ws x j = ∑ k : b.support, wAct H b ws (Pi.single k 1) j * x k := by
  classical
  have hadd : ∀ l (u v : b.support → ℝ), wAct H b l (u + v) = wAct H b l u + wAct H b l v := by
    intro l; induction l with
    | nil => intros; rfl
    | cons i rest ih =>
      intro u v; funext r; simp only [wAct, ih, sAct, Pi.add_apply]; ring
  have hsmul : ∀ l (t : ℝ) (u : b.support → ℝ), wAct H b l (t • u) = t • wAct H b l u := by
    intro l; induction l with
    | nil => intros; rfl
    | cons i rest ih =>
      intro t u; funext r; simp only [wAct, ih, sAct, Pi.smul_apply, smul_eq_mul]; ring
  have hx : x = ∑ k : b.support, x k • Pi.single k (1 : ℝ) := by
    funext r; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  have hsum : ∀ (S : Finset b.support),
      wAct H b ws (∑ k ∈ S, x k • Pi.single k (1 : ℝ)) j =
        ∑ k ∈ S, wAct H b ws (Pi.single k 1) j * x k := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      have := hsmul ws 0 0
      simpa using congr_fun this j
    | insert a S hna ih =>
      rw [Finset.sum_insert hna, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul,
        mul_comm (x a), ih, Finset.sum_insert hna]
  exact hsum Finset.univ

lemma eval_pullPoly (ws : List b.support) (x : b.support → ℝ) (P : MvPolynomial b.support ℝ) :
    MvPolynomial.eval x (pullPoly H b ws P) = MvPolynomial.eval (wAct H b ws x) P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [pullPoly]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp]
    simp only [pullPoly, MvPolynomial.aeval_X, MvPolynomial.eval_X, map_sum,
      map_mul, MvPolynomial.eval_C]
    rw [wAct_linear H b ws x j]

lemma pullPoly_reverse_cancel (ws : List b.support) (P : MvPolynomial b.support ℝ) :
    pullPoly H b ws.reverse (pullPoly H b ws P) = P :=
  sub_eq_zero.mp (mvPoly_eq_zero_of_eval_zero _ fun x => by
    have hrev := wAct_reverse_cancel H b ws.reverse x
    rw [List.reverse_reverse] at hrev
    rw [map_sub, eval_pullPoly, eval_pullPoly, hrev, sub_self])

lemma continuous_eval_line (u v : b.support → ℝ) (Q : MvPolynomial b.support ℝ) :
    Continuous (fun a : ℝ => MvPolynomial.eval (u + a • v) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C r => simpa only [MvPolynomial.eval_C] using (continuous_const : Continuous fun _ : ℝ => r)
  | add p q hp hq =>
    have h : Continuous (fun a : ℝ =>
        MvPolynomial.eval (u + a • v) p + MvPolynomial.eval (u + a • v) q) := hp.add hq
    simpa only [map_add] using h
  | mul_X p j hp =>
    have hj : Continuous (fun a : ℝ => (u + a • v) j) :=
      continuous_const.add (continuous_id'.mul continuous_const)
    have h : Continuous (fun a : ℝ =>
        MvPolynomial.eval (u + a • v) p * (u + a • v) j) := hp.mul hj
    simpa only [map_mul, MvPolynomial.eval_X] using h

/-- Cancelling every linear factor of `Q` proves `mainSum x = eval x P` for some polynomial `P`. -/
lemma mainSum_eq_poly (hB : IsInvariantWeightForm H B)
    (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V) :
    ∃ P : MvPolynomial b.support ℝ,
      ∀ x : b.support → ℝ, IsGeneric H b V Λ x →
        mainSum H b Eminus i₀ Λ v₀ x = MvPolynomial.eval x P := by
  classical
  rcases mainSum_rational H b hchev hhw with ⟨fs₀, P₀, hfs₀, heq₀⟩
  have cancel : ∀ (n : ℕ) (fs : List (b.support → ℝ)) (P : MvPolynomial b.support ℝ),
      fs.length = n →
      (∀ c ∈ fs, ∃ j, c j ≠ 0) →
      (∀ x, IsGeneric H b V Λ x →
        MvPolynomial.eval x (fs.map linPoly).prod * mainSum H b Eminus i₀ Λ v₀ x =
          MvPolynomial.eval x P) →
      ∃ P' : MvPolynomial b.support ℝ,
        ∀ x, IsGeneric H b V Λ x → mainSum H b Eminus i₀ Λ v₀ x = MvPolynomial.eval x P' := by
    intro n
    induction n with
    | zero =>
      intro fs P hlen _ heq
      cases List.eq_nil_of_length_eq_zero hlen
      exact ⟨P, fun x hx => by simpa using heq x hx⟩
    | succ n ih =>
      intro fs P hlen hnz heq
      rcases fs with _ | ⟨c, rest⟩
      · simp at hlen
      · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have hc : ∃ j, c j ≠ 0 := hnz c List.mem_cons_self
        have hrest_nz : ∀ d ∈ rest, ∃ j, d j ≠ 0 := fun d hd =>
          hnz d (List.mem_cons_of_mem c hd)
        by_cases hdvd : linPoly c ∣ P
        · rcases hdvd with ⟨P', rfl⟩
          refine ih rest P' hlen hrest_nz fun x hx => ?_
          by_cases hcx : MvPolynomial.eval x (linPoly c) ≠ 0
          · have h := heq x hx
            simp only [List.map_cons, List.prod_cons, map_mul] at h
            exact mul_left_cancel₀ hcx (by linarith)
          · push Not at hcx
            rcases exists_generic_avoiding H b hchev hhw hc with ⟨y, _, hcy⟩
            -- Perturb `x` to `x + ε • y` for small `ε > 0`; `mainSum` is continuous at `x ∈ IsGeneric`
            -- via `exists_wAct_pos_of_nonroot`!
            rcases exists_wAct_pos_of_nonroot H b hx.1 with ⟨ws, hws_pos⟩
            have hS_cont : Filter.Tendsto (fun ε : ℝ => mainSum H b Eminus i₀ Λ v₀ (x + ε • y))
                (nhdsWithin 0 (Set.Ioi 0)) (nhds (mainSum H b Eminus i₀ Λ v₀ x)) := by
              have hw_cont : Continuous (fun ε : ℝ => wAct H b ws (x + ε • y)) :=
                continuous_pi fun j => by
                  have hfn : (fun ε : ℝ => wAct H b ws (x + ε • y) j) =
                      fun ε => ∑ k, (x k + ε * y k) * wAct H b ws (Pi.single k 1) j := by
                    ext ε; simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
                      wAct_linear H b ws (x + ε • y) j
                  rw [hfn]
                  exact continuous_finsetSum _ fun k _ =>
                    (continuous_const.add (continuous_id'.mul continuous_const)).mul
                      continuous_const
              have hcomp := (continuousAt_mainSum_of_pos H b (Eminus := Eminus) (i₀ := i₀) (Λ := Λ) (v₀ := v₀) hws_pos).tendsto.comp
                (show Filter.Tendsto (fun ε : ℝ => wAct H b ws (x + ε • y))
                  (nhdsWithin 0 (Set.Ioi 0)) (nhds (wAct H b ws x)) by
                  simpa using (hw_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
              have hgen_ev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
                  IsGeneric H b V Λ (x + ε • y) := by
                have h1 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
                    ∀ β ∈ posRoots H b, evalRoot H b (x + ε • y) β ≠ 0 := by
                  rw [Filter.eventually_all_finset]; intro β hβ
                  have hct : Continuous (fun ε : ℝ => evalRoot H b (x + ε • y) β) :=
                    continuous_finsetSum _ fun j _ =>
                      continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))
                  exact (hct.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne
                    (by simpa using hx.1 β hβ)
                have h2 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
                    ∀ w₁ ∈ omegaFinset H V, ∀ w₂ ∈ omegaFinset H V, w₁ ≠ w₂ →
                      hEig H b Λ (x + ε • y) w₁ ≠ hEig H b Λ (x + ε • y) w₂ := by
                  rw [Filter.eventually_all_finset]; intro w₁ hw₁
                  rw [Filter.eventually_all_finset]; intro w₂ hw₂
                  by_cases hne : w₁ ≠ w₂
                  · have hct : ∀ u, Continuous (fun ε : ℝ => hEig H b Λ (x + ε • y) u) := fun u =>
                      Continuous.neg (continuous_finsetSum _ fun j _ =>
                        continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const)))
                    exact (((hct w₁).sub (hct w₂)).continuousAt.tendsto.mono_left
                      nhdsWithin_le_nhds).eventually_ne
                      (by simpa [sub_ne_zero] using hx.2 w₁ hw₁ w₂ hw₂ hne) |>.mono
                      fun ε h _ => sub_ne_zero.mp h
                  · exact Filter.Eventually.of_forall fun _ h => absurd h hne
                filter_upwards [h1, h2] with ε a1 a2; exact ⟨a1, a2⟩
              rw [← mainSum_wAct H b hB hchev hhw hform ws hx]
              exact hcomp.congr' (by
                filter_upwards [hgen_ev] with ε hε
                exact mainSum_wAct H b hB hchev hhw hform ws hε)
            have hpoly_cont : ∀ Q : MvPolynomial b.support ℝ,
                Continuous (fun ε : ℝ => MvPolynomial.eval (x + ε • y) Q) := fun Q => by
              exact continuous_eval_line H b _ _ Q
            have hgen_ev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
                0 < ε ∧ IsGeneric H b V Λ (x + ε • y) := by
              have h1 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
                  ∀ β ∈ posRoots H b, evalRoot H b (x + ε • y) β ≠ 0 := by
                rw [Filter.eventually_all_finset]; intro β hβ
                have hct : Continuous (fun ε : ℝ => evalRoot H b (x + ε • y) β) :=
                  continuous_finsetSum _ fun j _ =>
                    continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))
                exact (hct.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne
                  (by simpa using hx.1 β hβ)
              have h2 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
                  ∀ w₁ ∈ omegaFinset H V, ∀ w₂ ∈ omegaFinset H V, w₁ ≠ w₂ →
                    hEig H b Λ (x + ε • y) w₁ ≠ hEig H b Λ (x + ε • y) w₂ := by
                rw [Filter.eventually_all_finset]; intro w₁ hw₁
                rw [Filter.eventually_all_finset]; intro w₂ hw₂
                by_cases hne : w₁ ≠ w₂
                · have hct : ∀ u, Continuous (fun ε : ℝ => hEig H b Λ (x + ε • y) u) := fun u =>
                    Continuous.neg (continuous_finsetSum _ fun j _ =>
                      continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const)))
                  exact (((hct w₁).sub (hct w₂)).continuousAt.tendsto.mono_left
                    nhdsWithin_le_nhds).eventually_ne
                    (by simpa [sub_ne_zero] using hx.2 w₁ hw₁ w₂ hw₂ hne) |>.mono
                    fun ε h _ => sub_ne_zero.mp h
                · exact Filter.Eventually.of_forall fun _ h => absurd h hne
              filter_upwards [self_mem_nhdsWithin, h1, h2] with ε a0 a1 a2; exact ⟨a0, a1, a2⟩
            have hev_eq : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
                MvPolynomial.eval (x + ε • y) (rest.map linPoly).prod *
                  mainSum H b Eminus i₀ Λ v₀ (x + ε • y) =
                MvPolynomial.eval (x + ε • y) P' := by
              filter_upwards [hgen_ev] with ε ⟨hε, hgε⟩
              have hcε : MvPolynomial.eval (x + ε • y) (linPoly c) ≠ 0 := by
                rw [eval_linPoly] at hcx ⊢
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
                  Finset.sum_add_distrib, hcx, zero_add]
                have heps : ∑ j, c j * (ε * y j) = ε * ∑ j, c j * y j := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
                rw [heps]; exact mul_ne_zero (ne_of_gt hε) hcy
              have h := heq (x + ε • y) hgε
              simp only [List.map_cons, List.prod_cons, map_mul] at h
              exact mul_left_cancel₀ hcε (by linarith)
            have hlhs_t : Filter.Tendsto (fun ε : ℝ =>
                MvPolynomial.eval (x + ε • y) (rest.map linPoly).prod *
                  mainSum H b Eminus i₀ Λ v₀ (x + ε • y))
                (nhdsWithin 0 (Set.Ioi 0))
                (nhds (MvPolynomial.eval x (rest.map linPoly).prod *
                  mainSum H b Eminus i₀ Λ v₀ x)) :=
              Filter.Tendsto.mul
                (by simpa using (((hpoly_cont (rest.map linPoly).prod).continuousAt
                  (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)) hS_cont
            have hrhs_t : Filter.Tendsto (fun ε : ℝ => MvPolynomial.eval (x + ε • y) P')
                (nhdsWithin 0 (Set.Ioi 0)) (nhds (MvPolynomial.eval x P')) := by
              simpa using ((hpoly_cont P').continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
            exact tendsto_nhds_unique (hlhs_t.congr' hev_eq) hrhs_t |> fun h => h.symm.symm
        · -- `¬ (linPoly c ∣ P)`: derive contradiction on either a non-root hyperplane or a
          -- Weyl-translated simple-root hyperplane!
          exfalso
          have hpoly_cont_line : ∀ (u v : b.support → ℝ) (Q : MvPolynomial b.support ℝ),
              Continuous (fun a : ℝ => MvPolynomial.eval (u + a • v) Q) := fun u v Q => by
            exact continuous_eval_line H b _ _ Q
          by_cases hprop : ∃ β ∈ posRoots H b, ∃ lam : ℝ, lam ≠ 0 ∧
              c = lam • (fun j => (rootCoeff H b β j : ℝ))
          · -- Root hyperplane case: map `β` to a simple root `i` via `wAct ws`, pull back `P, Q`,
            -- and invoke `mainSum_tendsto_simple_root`.
            rcases hprop with ⟨β, hβ, lam, hlam, hc_eq⟩
            rcases exists_wAct_root_eq_simple' H b hB hβ with ⟨ws, i, hws_β⟩
            let P' := pullPoly H b ws P
            let c' : b.support → ℝ := Pi.single i 1
            have hc'_eq : pullPoly H b ws (linPoly c) = MvPolynomial.C lam * linPoly c' :=
              sub_eq_zero.mp (mvPoly_eq_zero_of_eval_zero _ fun x => by
                rw [map_sub, eval_pullPoly, eval_linPoly, hc_eq, map_mul, MvPolynomial.eval_C,
                  eval_linPoly]
                simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
                rw [← Finset.mul_sum]
                have hev : ∑ j, (rootCoeff H b β j : ℝ) * wAct H b ws x j =
                    evalRoot H b (wAct H b ws x) β := rfl
                have hc's : ∑ j, c' j * x j = x i := by
                  rw [Finset.sum_eq_single i
                    (fun j _ hji => by simp [c', Pi.single_eq_of_ne hji])
                    (fun h => absurd (Finset.mem_univ i) h)]
                  simp [c']
                rw [hev, hws_β x, hc's, sub_self])
            have hndvd' : ¬ linPoly c' ∣ P' := fun ⟨R, hR⟩ => hdvd (by
              refine ⟨MvPolynomial.C lam⁻¹ * pullPoly H b ws.reverse R, ?_⟩
              have h1 := congr_arg (pullPoly H b ws.reverse) hR
              rw [pullPoly_reverse_cancel, map_mul] at h1
              have h2 := congr_arg (pullPoly H b ws.reverse) hc'_eq
              rw [pullPoly_reverse_cancel, map_mul,
                show pullPoly H b ws.reverse (MvPolynomial.C lam) = MvPolynomial.C lam by
                  simp [pullPoly]] at h2
              have h3 : pullPoly H b ws.reverse (linPoly c') =
                  MvPolynomial.C lam⁻¹ * linPoly c := by
                have h2' : MvPolynomial.C lam⁻¹ * linPoly c =
                    pullPoly H b ws.reverse (linPoly c') := by
                  rw [h2, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hlam, map_one, one_mul]
                exact h2'.symm
              rw [h1, h3]; ring)
            let Qrest' := pullPoly H b ws (rest.map linPoly).prod
            let rForms : List (b.support → ℝ) :=
              ((posRoots H b).erase i.1).toList.map fun γ j => (rootCoeff H b γ j : ℝ)
            let cPairs : List ((b.support → ℕ) × (b.support → ℕ)) :=
              ((cosetFinset H b V i Λ ×ˢ cosetFinset H b V i Λ).filter
                fun p => p.1 ≠ p.2).toList
            let kForms : List (b.support → ℝ) :=
              cPairs.map fun p j => (p.1 j : ℝ) - (p.2 j : ℝ)
            have hnot_mult : ∀ r ∈ rForms ++ kForms, ∀ t : ℝ, r ≠ t • c' := by
              intro r hr t he
              rcases List.mem_append.mp hr with hrf | hkf
              · rcases List.mem_map.mp hrf with ⟨γ, hγ, rfl⟩
                obtain ⟨hγi, hγp⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp hγ)
                have hsmul : (rootSystem H).root γ = (t : ℂ) • (rootSystem H).root i.1 := by
                  rw [rootCoeff_spec H b γ]
                  have : ∀ j : b.support, (rootCoeff H b γ j : ℂ) =
                      if j = i then (t : ℂ) else 0 := fun j => by
                    have hj := congr_fun he j
                    simp only [c', Pi.smul_apply, Pi.single_apply, smul_eq_mul] at hj
                    by_cases hji : j = i
                    · subst hji; simp at hj ⊢; exact congr_arg Complex.ofReal hj
                    · simp [hji] at hj ⊢; exact_mod_cast hj
                  simp_rw [this]; simp
                have hti : (rootCoeff H b γ i : ℝ) = t := by
                  simpa [c'] using congr_fun he i
                have ht_int : (rootSystem H).root γ =
                    (rootCoeff H b γ i : ℂ) • (rootSystem H).root i.1 := by
                  rw [hsmul, ← hti]; norm_cast
                have _ : IsAddTorsionFree (Module.Dual ℂ H) :=
              ⟨fun n hn φ ψ h => (smul_right_injective (Module.Dual ℂ H)
                (Nat.cast_ne_zero (R := ℂ).mpr hn))
                (by simpa only [Nat.cast_smul_eq_nsmul] using h)⟩
                have _ : IsAddTorsionFree H :=
              ⟨fun n hn φ ψ h => (smul_right_injective H
                (Nat.cast_ne_zero (R := ℂ).mpr hn))
                (by simpa only [Nat.cast_smul_eq_nsmul] using h)⟩
                have hpm : (rootCoeff H b γ i : ℂ) = 1 ∨ (rootCoeff H b γ i : ℂ) = -1 :=
                  b.eq_one_or_neg_one_of_mem_support_of_smul_mem i.1 i.2 (rootCoeff H b γ i : ℂ) ⟨γ, ht_int⟩
                rcases hpm with h1 | hm1
                · rw [h1, one_smul] at ht_int
                  exact hγi ((rootSystem H).root.injective ht_int)
                · have hnn := rootCoeff_nonneg_of_pos H b hγp i
                  have : rootCoeff H b γ i = -1 := Int.cast_injective (α := ℂ) (by simpa using hm1)
                  omega
              · rcases List.mem_map.mp hkf with ⟨⟨K₁, K₂⟩, hp, rfl⟩
                have hp' := Finset.mem_filter.mp (Finset.mem_toList.mp hp)
                obtain ⟨hK₁, hK₂⟩ := Finset.mem_product.mp hp'.1
                refine hp'.2 (funext fun j => ?_)
                by_cases hji : j = i
                · subst hji
                  rcases Finset.mem_image.mp hK₁ with ⟨w₁, _, rfl⟩
                  rcases Finset.mem_image.mp hK₂ with ⟨w₂, _, rfl⟩
                  simp [cosetKey]
                · have hj := congr_fun he j
                  simp only [c', Pi.smul_apply, Pi.single_eq_of_ne hji, smul_eq_mul, mul_zero] at hj
                  exact Nat.cast_injective (R := ℝ) (sub_eq_zero.mp hj)
            rcases exists_hyperplane_generic_pt ⟨i, by simp [c']⟩ hndvd' (rForms ++ kForms)
              hnot_mult with ⟨x₀, hx₀i, hPx₀, hall⟩
            have hxi : x₀ i = 0 := by
              rw [Finset.sum_eq_single i
                (fun j _ hji => by simp [c', Pi.single_eq_of_ne hji])
                (fun h => absurd (Finset.mem_univ i) h)] at hx₀i
              simpa [c'] using hx₀i
            have hroot : ∀ γ ∈ (posRoots H b).erase i.1, evalRoot H b x₀ γ ≠ 0 := fun γ hγ =>
              hall _ (List.mem_append_left _ (List.mem_map.mpr ⟨γ, Finset.mem_toList.mpr hγ, rfl⟩))
            have hcoset : ∀ K₁ ∈ cosetFinset H b V i Λ, ∀ K₂ ∈ cosetFinset H b V i Λ, K₁ ≠ K₂ →
                -(∑ j, (K₂ j : ℝ) * x₀ j) ≠ -(∑ j, (K₁ j : ℝ) * x₀ j) := fun K₁ h1 K₂ h2 hne he =>
              hall _ (List.mem_append_right _ (List.mem_map.mpr ⟨(K₁, K₂),
                Finset.mem_toList.mpr (Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hne⟩), rfl⟩)) (by
                simp_rw [sub_mul, Finset.sum_sub_distrib]; linarith)
            rcases mainSum_tendsto_simple_root H b hchev hhw hform i hxi hroot hcoset with
              ⟨Lval, hStend, hgen_ev⟩
            have hupd : ∀ a : ℝ, Function.update x₀ i a = x₀ + a • c' := fun a => by
              funext j; by_cases hji : j = i
              · subst hji; simp [c', hxi]
              · simp [c', hji]
            have hev_eq : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0),
                MvPolynomial.eval (x₀ + a • c') P' =
                  lam * a * MvPolynomial.eval (x₀ + a • c') Qrest' *
                    mainSum H b Eminus i₀ Λ v₀ (Function.update x₀ i a) := by
              filter_upwards [hgen_ev] with a ha
              have hwgen := isGeneric_wAct H b hchev hhw hform ws ha
              have h := heq (wAct H b ws (Function.update x₀ i a)) hwgen
              rw [mainSum_wAct H b hB hchev hhw hform ws ha, List.map_cons, List.prod_cons,
                map_mul, ← eval_pullPoly, ← eval_pullPoly, ← eval_pullPoly, hc'_eq, map_mul,
                MvPolynomial.eval_C, eval_linPoly] at h
              rw [← hupd a] at *
              have hca : ∑ j, c' j * Function.update x₀ i a j = a := by
                rw [Finset.sum_eq_single i
                  (fun j _ hji => by simp [c', Pi.single_eq_of_ne hji])
                  (fun h => absurd (Finset.mem_univ i) h)]
                simp [c']
              rw [hca] at h
              exact h.symm
            have hPt : Filter.Tendsto (fun a : ℝ => MvPolynomial.eval (x₀ + a • c') P')
                (nhdsWithin 0 (Set.Ioi 0)) (nhds (MvPolynomial.eval x₀ P')) := by
              simpa using ((hpoly_cont_line x₀ c' P').continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
            have hRt : Filter.Tendsto (fun a : ℝ =>
                lam * a * MvPolynomial.eval (x₀ + a • c') Qrest' *
                  mainSum H b Eminus i₀ Λ v₀ (Function.update x₀ i a))
                (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
              have hQt : Filter.Tendsto (fun a : ℝ => MvPolynomial.eval (x₀ + a • c') Qrest')
                  (nhdsWithin 0 (Set.Ioi 0)) (nhds (MvPolynomial.eval x₀ Qrest')) := by
                simpa using ((hpoly_cont_line x₀ c' Qrest').continuousAt (x := 0)).tendsto.mono_left
                  nhdsWithin_le_nhds
              have hat : Filter.Tendsto (fun a : ℝ => lam * a)
                  (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
                have hca : Continuous (fun a : ℝ => lam * a) :=
                  continuous_const.mul continuous_id'
                simpa using (hca.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
              simpa using (hat.mul hQt).mul hStend
            exact hPx₀ (tendsto_nhds_unique hPt (hRt.congr' (hev_eq.mono fun _ h => h.symm)))
          · -- Non-root hyperplane case: `c` is not proportional to any `β ∈ posRoots H b`.
            push Not at hprop
            let rForms : List (b.support → ℝ) :=
              (posRoots H b).toList.map fun β j => (rootCoeff H b β j : ℝ)
            have hnot_mult : ∀ r ∈ rForms, ∀ t : ℝ, r ≠ t • c := by
              intro r hr t he
              rcases List.mem_map.mp hr with ⟨β, hβ, rfl⟩
              have ht0 : t ≠ 0 := fun h0 => by
                rcases rootCoeff_ne_zero H b β with ⟨j, hj⟩
                have := congr_fun he j
                simp [h0] at this
                exact hj (by exact_mod_cast this)
              exact hprop β (Finset.mem_toList.mp hβ) t⁻¹ (inv_ne_zero ht0)
                (by rw [he, smul_smul, inv_mul_cancel₀ ht0, one_smul])
            rcases exists_hyperplane_generic_pt hc hdvd rForms hnot_mult with
              ⟨x₀, hcx₀, hPx₀, hroots⟩
            have hnon : ∀ β ∈ posRoots H b, evalRoot H b x₀ β ≠ 0 := fun β hβ =>
              hroots _ (List.mem_map.mpr ⟨β, Finset.mem_toList.mpr hβ, rfl⟩)
            rcases exists_wAct_pos_of_nonroot H b hnon with ⟨ws, hws_pos⟩
            rcases exists_generic H b hchev hhw with ⟨y, hy, _⟩
            have hgen_ev : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0),
                IsGeneric H b V Λ (x₀ + a • y) := by
              have h1 : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0),
                  ∀ β ∈ posRoots H b, evalRoot H b (x₀ + a • y) β ≠ 0 := by
                rw [Filter.eventually_all_finset]; intro β hβ
                have hct : Continuous (fun a : ℝ => evalRoot H b (x₀ + a • y) β) :=
                  continuous_finsetSum _ fun j _ =>
                    continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))
                exact (hct.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne
                  (by simpa using hnon β hβ)
              have h2 : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0),
                  ∀ w₁ ∈ omegaFinset H V, ∀ w₂ ∈ omegaFinset H V, w₁ ≠ w₂ →
                    hEig H b Λ (x₀ + a • y) w₁ ≠ hEig H b Λ (x₀ + a • y) w₂ := by
                rw [Filter.eventually_all_finset]; intro w₁ hw₁
                rw [Filter.eventually_all_finset]; intro w₂ hw₂
                by_cases hne : w₁ ≠ w₂
                · by_cases h0 : hEig H b Λ x₀ w₁ ≠ hEig H b Λ x₀ w₂
                  · have hct : ∀ u, Continuous (fun a : ℝ => hEig H b Λ (x₀ + a • y) u) := fun u =>
                      Continuous.neg (continuous_finsetSum _ fun j _ =>
                        continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const)))
                    exact (((hct w₁).sub (hct w₂)).continuousAt.tendsto.mono_left
                      nhdsWithin_le_nhds).eventually_ne (by simpa [sub_ne_zero] using h0) |>.mono
                      fun a h _ => sub_ne_zero.mp h
                  · push Not at h0
                    filter_upwards [self_mem_nhdsWithin] with a ha _ heq
                    have ha0 : (0 : ℝ) < a := ha
                    refine hy.2 w₁ hw₁ w₂ hw₂ hne ?_
                    have hlin : ∀ u, hEig H b Λ (x₀ + a • y) u =
                        hEig H b Λ x₀ u + a * hEig H b Λ y u := fun u => by
                      simp only [hEig, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
                        Finset.sum_add_distrib]
                      have hs : ∑ j, (wtCoord H b Λ u j : ℝ) * (a * y j) =
                          a * ∑ j, (wtCoord H b Λ u j : ℝ) * y j := by
                        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
                      rw [hs]; ring
                    rw [hlin w₁, hlin w₂, h0] at heq
                    exact mul_left_cancel₀ (ne_of_gt ha0) (add_left_cancel heq)
                · exact Filter.Eventually.of_forall fun _ h => absurd h hne
              filter_upwards [h1, h2] with a a1 a2; exact ⟨a1, a2⟩
            have hStend : Filter.Tendsto
                (fun a : ℝ => mainSum H b Eminus i₀ Λ v₀ (x₀ + a • y))
                (nhdsWithin 0 (Set.Ioi 0))
                (nhds (mainSum H b Eminus i₀ Λ v₀ (wAct H b ws x₀))) := by
              have hw_cont : Continuous (fun a : ℝ => wAct H b ws (x₀ + a • y)) :=
                continuous_pi fun j => by
                  have hfn : (fun ε : ℝ => wAct H b ws (x₀ + ε • y) j) =
                      fun ε => ∑ k, (x₀ k + ε * y k) * wAct H b ws (Pi.single k 1) j := by
                    ext ε; simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
                      wAct_linear H b ws (x₀ + ε • y) j
                  rw [hfn]
                  exact continuous_finsetSum _ fun k _ =>
                    (continuous_const.add (continuous_id'.mul continuous_const)).mul
                      continuous_const
              have hcomp := (continuousAt_mainSum_of_pos H b (Eminus := Eminus) (i₀ := i₀) (Λ := Λ) (v₀ := v₀) hws_pos).tendsto.comp
                (show Filter.Tendsto (fun a : ℝ => wAct H b ws (x₀ + a • y))
                  (nhdsWithin 0 (Set.Ioi 0)) (nhds (wAct H b ws x₀)) by
                  simpa using (hw_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
              exact hcomp.congr' (by
                filter_upwards [hgen_ev] with a ha
                exact mainSum_wAct H b hB hchev hhw hform ws ha)
            have hQt : Filter.Tendsto
                (fun a : ℝ => MvPolynomial.eval (x₀ + a • y) ((c :: rest).map linPoly).prod)
                (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
              have h0 : MvPolynomial.eval x₀ ((c :: rest).map linPoly).prod = 0 := by
                simp only [List.map_cons, List.prod_cons, map_mul, eval_linPoly, hcx₀, zero_mul]
              have ht : Filter.Tendsto
                  (fun a : ℝ => MvPolynomial.eval (x₀ + a • y) ((c :: rest).map linPoly).prod)
                  (nhdsWithin 0 (Set.Ioi 0))
                  (nhds (MvPolynomial.eval (x₀ + (0 : ℝ) • y) ((c :: rest).map linPoly).prod)) :=
                ((hpoly_cont_line x₀ y
                  ((c :: rest).map linPoly).prod).continuousAt (x := 0)).tendsto.mono_left
                  nhdsWithin_le_nhds
              simpa only [zero_smul, add_zero, h0] using ht
            have hPt : Filter.Tendsto (fun a : ℝ => MvPolynomial.eval (x₀ + a • y) P)
                (nhdsWithin 0 (Set.Ioi 0)) (nhds (MvPolynomial.eval x₀ P)) := by
              simpa using ((hpoly_cont_line x₀ y P).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
            have hRt : Filter.Tendsto (fun a : ℝ =>
                MvPolynomial.eval (x₀ + a • y) ((c :: rest).map linPoly).prod *
                  mainSum H b Eminus i₀ Λ v₀ (x₀ + a • y))
                (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
              simpa using hQt.mul hStend
            exact hPx₀ (tendsto_nhds_unique hPt
              (hRt.congr' (hgen_ev.mono fun a ha => heq (x₀ + a • y) ha)))
  exact cancel fs₀.length fs₀ P₀ rfl hfs₀ heq₀

/-- Extending `mainSum x = eval x P` to the open dominant cone and scaling `x ↦ t • x` (`t → 0⁺`)
forces `mainSum x = 0` for every strictly dominant `x`. -/
lemma mainSum_eq_zero_of_pos (hB : IsInvariantWeightForm H B)
    (hchev : IsChevalleySystem H b Eplus Eminus)
    (hhw : IsFundamentalHighestWeight H b Eplus i₀ Λ v₀)
    (hform : IsContravariantForm Eplus Eminus V)
    (hdom : IsStrictlyDominantWeight H b B ω₀)
    {x₀ : b.support → ℝ} (hx₀ : ∀ j, 0 < x₀ j) :
    mainSum H b Eminus i₀ Λ v₀ x₀ = 0 := by
  rcases mainSum_eq_poly H b hB hchev hhw hform with ⟨P, hP⟩
  have hpoly_line : ∀ (u v : b.support → ℝ),
      Continuous (fun a : ℝ => MvPolynomial.eval (u + a • v) P) := fun u v => by
    exact continuous_eval_line H b u v P
  have hcone : ∀ x : b.support → ℝ, (∀ j, 0 < x j) →
      mainSum H b Eminus i₀ Λ v₀ x = MvPolynomial.eval x P := by
    intro x hx
    rcases exists_generic H b hchev hhw with ⟨y, hy, _⟩
    have hgen_ev : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), IsGeneric H b V Λ (x + a • y) := by
      have h1 : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0),
          ∀ β ∈ posRoots H b, evalRoot H b (x + a • y) β ≠ 0 := by
        rw [Filter.eventually_all_finset]; intro β hβ
        have hct : Continuous (fun a : ℝ => evalRoot H b (x + a • y) β) :=
          continuous_finsetSum _ fun j _ =>
            continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))
        exact (hct.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne
          (by simpa using ne_of_gt (evalRoot_pos_of_pos H b hx hβ))
      have h2 : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0),
          ∀ w₁ ∈ omegaFinset H V, ∀ w₂ ∈ omegaFinset H V, w₁ ≠ w₂ →
            hEig H b Λ (x + a • y) w₁ ≠ hEig H b Λ (x + a • y) w₂ := by
        rw [Filter.eventually_all_finset]; intro w₁ hw₁
        rw [Filter.eventually_all_finset]; intro w₂ hw₂
        by_cases hne : w₁ ≠ w₂
        · by_cases h0 : hEig H b Λ x w₁ ≠ hEig H b Λ x w₂
          · have hct : ∀ u, Continuous (fun a : ℝ => hEig H b Λ (x + a • y) u) := fun u =>
              Continuous.neg (continuous_finsetSum _ fun j _ =>
                continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const)))
            exact (((hct w₁).sub (hct w₂)).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds).eventually_ne (by simpa [sub_ne_zero] using h0) |>.mono
              fun a h _ => sub_ne_zero.mp h
          · push Not at h0
            filter_upwards [self_mem_nhdsWithin] with a ha _ heq
            have ha0 : (0 : ℝ) < a := ha
            refine hy.2 w₁ hw₁ w₂ hw₂ hne ?_
            have hlin : ∀ u, hEig H b Λ (x + a • y) u =
                hEig H b Λ x u + a * hEig H b Λ y u := fun u => by
              simp only [hEig, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
                Finset.sum_add_distrib]
              have hs : ∑ j, (wtCoord H b Λ u j : ℝ) * (a * y j) =
                  a * ∑ j, (wtCoord H b Λ u j : ℝ) * y j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
              rw [hs]; ring
            rw [hlin w₁, hlin w₂, h0] at heq
            exact mul_left_cancel₀ (ne_of_gt ha0) (add_left_cancel heq)
        · exact Filter.Eventually.of_forall fun _ h => absurd h hne
      filter_upwards [h1, h2] with a a1 a2; exact ⟨a1, a2⟩
    have hline_cont : Continuous (fun a : ℝ => x + a • y) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hSt : Filter.Tendsto (fun a : ℝ => mainSum H b Eminus i₀ Λ v₀ (x + a • y))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (mainSum H b Eminus i₀ Λ v₀ x)) :=
      (continuousAt_mainSum_of_pos H b hx).tendsto.comp
        (by simpa using (hline_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
    have hPt : Filter.Tendsto (fun a : ℝ => MvPolynomial.eval (x + a • y) P)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (MvPolynomial.eval x P)) := by
      simpa using ((hpoly_line x y).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique hSt (hPt.congr' (hgen_ev.mono fun a ha => (hP _ ha).symm))
  have hd_pos : 1 ≤ ∑ β ∈ posRoots H b, kappa H b i₀ Λ Λ β :=
    sum_posRoots_kappa_highest_pos H b hB hdom
  set d : ℕ := (∑ β ∈ posRoots H b, kappa H b i₀ Λ Λ β).toNat
  have hd_eq : (d : ℤ) = ∑ β ∈ posRoots H b, kappa H b i₀ Λ Λ β :=
    Int.toNat_of_nonneg (by omega)
  have hd_ne : d ≠ 0 := by omega
  have hid : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      t ^ d * MvPolynomial.eval (0 + t • x₀) P = mainSum H b Eminus i₀ Λ v₀ x₀ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [zero_add, ← hcone (t • x₀) (fun j => mul_pos ht (hx₀ j)),
      mainSum_smul_pos H b ht, ← hd_eq, zpow_neg, zpow_natCast, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero d (ne_of_gt ht)), one_mul]
  have hlim0 : Filter.Tendsto (fun t : ℝ => t ^ d * MvPolynomial.eval (0 + t • x₀) P)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have htd : Filter.Tendsto (fun t : ℝ => t ^ d) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa [zero_pow hd_ne] using
        (((continuous_pow d).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
    have hPt : Filter.Tendsto (fun t : ℝ => MvPolynomial.eval (0 + t • x₀) P)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (MvPolynomial.eval 0 P)) := by
      have ht := ((hpoly_line 0 x₀).continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa only [zero_smul, add_zero] using ht
    simpa using htd.mul hPt
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hid.mono fun _ h => h.symm)) hlim0

end RepSetup

end MO55368

theorem OMA.solution : type_of% @OMA.S_mo_55368.main := by
  intro L _ _ _ _ H _ b B Eplus Eminus V _ _ _ _ _ _ i₀ Λ ω₀ v₀ hB hchev hhw hform hdom
  rw [← MO55368.mainSum_eq_target H b hB hchev hhw hdom]
  exact MO55368.mainSum_eq_zero_of_pos H b hB hchev hhw hform hdom (fun j => (hdom j).1)
