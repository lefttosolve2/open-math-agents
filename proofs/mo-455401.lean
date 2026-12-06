import OMAStatements.S_mo_455401
import Mathlib

/-!
# Proof of MO 455401: Symmetric Laurent polynomials over ℂ

Proves `{f : ℂ[T;T⁻¹] | invert f = f} = Algebra.adjoin ℂ {T 1 + T (-1)}`:
- `(⊇)`: `T 1 + T (-1)` is fixed by `invert`, which is a `ℂ`-algebra homomorphism.
- `(⊆)`: Shows `T (k : ℤ) + T (-(k : ℤ)) ∈ adjoin` for all `k : ℕ` via the Chebyshev recurrence,
  then inducts on the maximum `n.natAbs` in the support of `f` to subtract `C (coeff (m+1)) * (T (m+1) + T (-(m+1)))`.
-/

open LaurentPolynomial

private lemma T_add_T_neg_mem (k : ℕ) :
    (T (k : ℤ) + T (-(k : ℤ)) : ℂ[T;T⁻¹]) ∈ Algebra.adjoin ℂ {(T 1 + T (-1) : ℂ[T;T⁻¹])} := by
  let A := Algebra.adjoin ℂ {(T 1 + T (-1) : ℂ[T;T⁻¹])}
  have hgen : (T 1 + T (-1) : ℂ[T;T⁻¹]) ∈ A :=
    Algebra.subset_adjoin (Set.mem_singleton _)
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · show (T ((0 : ℕ) : ℤ) + T (-((0 : ℕ) : ℤ)) : ℂ[T;T⁻¹]) ∈ A
      simp only [Nat.cast_zero, neg_zero, T_zero]
      exact A.add_mem A.one_mem A.one_mem
    · simpa using hgen
    · have hk1 := ih (k + 1) (by omega)
      have hk0 := ih k (by omega)
      have hmul : (T (k + 2 : ℤ) + T (-(k + 2 : ℤ)) : ℂ[T;T⁻¹]) =
          (T 1 + T (-1)) * (T (k + 1 : ℤ) + T (-(k + 1 : ℤ))) - (T (k : ℤ) + T (-(k : ℤ))) := by
        simp only [add_mul, mul_add, ← T_add]
        have h1 : (1 : ℤ) + (k + 1 : ℤ) = (k + 2 : ℤ) := by omega
        have h2 : (1 : ℤ) + -(k + 1 : ℤ) = -(k : ℤ) := by omega
        have h3 : (-1 : ℤ) + (k + 1 : ℤ) = (k : ℤ) := by omega
        have h4 : (-1 : ℤ) + -(k + 1 : ℤ) = -(k + 2 : ℤ) := by omega
        rw [h1, h2, h3, h4]
        ring
      have hsub : (T ((k + 2 : ℕ) : ℤ) + T (-((k + 2 : ℕ) : ℤ)) : ℂ[T;T⁻¹]) =
          (T (k + 2 : ℤ) + T (-(k + 2 : ℤ)) : ℂ[T;T⁻¹]) := by
        push_cast; rfl
      rw [hsub, hmul]
      exact A.sub_mem (A.mul_mem hgen hk1) hk0

private lemma coeff_CT (c : ℂ) (k n : ℤ) :
    (C c * T k : ℂ[T;T⁻¹]).coeff n = if k = n then c else 0 := by
  first
  | rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  | rw [← single_eq_C_mul_T, Finsupp.single_apply]
  | simp [← single_eq_C_mul_T, Finsupp.single_apply]
  | simp [Finsupp.single_apply]

private lemma coeff_sub' (p q : ℂ[T;T⁻¹]) (n : ℤ) :
    (p - q).coeff n = p.coeff n - q.coeff n := by
  first
  | rfl
  | simp

private lemma coeff_add' (p q : ℂ[T;T⁻¹]) (n : ℤ) :
    (p + q).coeff n = p.coeff n + q.coeff n := by
  first
  | rfl
  | simp

private lemma coeff_term (c : ℂ) (k n : ℤ) :
    (C c * (T k + T (-k)) : ℂ[T;T⁻¹]).coeff n =
      (if k = n then c else 0) + (if -k = n then c else 0) := by
  rw [mul_add, coeff_add', coeff_CT, coeff_CT]

theorem OMA.solution : type_of% @OMA.S_mo_455401.main := by
  let A := Algebra.adjoin ℂ {(T 1 + T (-1) : ℂ[T;T⁻¹])}
  have hinv_T_add : invert (T 1 + T (-1) : ℂ[T;T⁻¹]) = T 1 + T (-1) := by
    simp [map_add, invert_T, add_comm]
  have hinv_C : ∀ c : ℂ, invert (C c : ℂ[T;T⁻¹]) = C c := fun c => invert_C c
  have hsub_ind : ∀ (M : ℕ) (f : ℂ[T;T⁻¹]), invert f = f →
      (∀ n : ℤ, M < n.natAbs → f.coeff n = 0) → f ∈ A := by
    intro M
    induction M with
    | zero =>
      intro f hf hsupp
      have hzero : f = C (f.coeff 0) := by
        ext n
        by_cases hn : n = 0
        · subst hn; simp
        · have hgt : 0 < n.natAbs := Int.natAbs_pos.mpr hn
          rw [hsupp n hgt, C_apply, if_neg hn]
      rw [hzero]
      change algebraMap ℂ ℂ[T;T⁻¹] (f.coeff 0) ∈ A
      exact A.algebraMap_mem _
    | succ m ih =>
      intro f hf hsupp
      let c : ℂ := f.coeff ((m + 1 : ℕ) : ℤ)
      let g : ℂ[T;T⁻¹] := f - C c * (T ((m + 1 : ℕ) : ℤ) + T (-((m + 1 : ℕ) : ℤ)))
      have hg_inv : invert g = g := by
        dsimp [g]
        rw [map_sub, map_mul, hinv_C, map_add, invert_T, invert_T, neg_neg, hf]
        ring_nf
      have hcoeff_neg : f.coeff (-((m + 1 : ℕ) : ℤ)) = c := by
        have h : (invert f).coeff (-((m + 1 : ℕ) : ℤ)) = f.coeff (-((m + 1 : ℕ) : ℤ)) := by
          rw [hf]
        rw [invert_apply, neg_neg] at h
        exact h.symm
      have hg_supp : ∀ n : ℤ, m < n.natAbs → g.coeff n = 0 := by
        intro n hn
        show (f - C c * (T ((m + 1 : ℕ) : ℤ) + T (-((m + 1 : ℕ) : ℤ)))).coeff n = 0
        rw [coeff_sub', coeff_term]
        by_cases hgt : m + 1 < n.natAbs
        · have hne1 : ((m + 1 : ℕ) : ℤ) ≠ n := by omega
          have hne2 : -((m + 1 : ℕ) : ℤ) ≠ n := by omega
          rw [if_neg hne1, if_neg hne2, hsupp n hgt]
          simp
        · have habs : n.natAbs = m + 1 := by omega
          rcases Int.natAbs_eq n with hn1 | hn2
          · have hneq : n = ((m + 1 : ℕ) : ℤ) := by omega
            have hne2 : -((m + 1 : ℕ) : ℤ) ≠ n := by omega
            rw [if_pos hneq.symm, if_neg hne2, add_zero, hneq]
            exact sub_self _
          · have hneq : n = -((m + 1 : ℕ) : ℤ) := by omega
            have hne1 : ((m + 1 : ℕ) : ℤ) ≠ n := by omega
            rw [if_neg hne1, if_pos hneq.symm, zero_add, hneq, hcoeff_neg]
            exact sub_self _
      have hgA : g ∈ A := ih g hg_inv hg_supp
      have hterm : C c * (T ((m + 1 : ℕ) : ℤ) + T (-((m + 1 : ℕ) : ℤ))) ∈ A := by
        have hC : C c ∈ A := A.algebraMap_mem c
        exact A.mul_mem hC (T_add_T_neg_mem (m + 1))
      have heq : f = g + C c * (T ((m + 1 : ℕ) : ℤ) + T (-((m + 1 : ℕ) : ℤ))) := by
        dsimp [g]; ring
      rw [heq]
      exact A.add_mem hgA hterm
  ext f
  simp only [Set.mem_setOf_eq, SetLike.mem_coe]
  constructor
  · intro hf
    let M := f.coeff.support.sup Int.natAbs
    refine hsub_ind M f hf fun n hn => ?_
    by_contra hne
    have hmem : n ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hne
    have hle : n.natAbs ≤ M := Finset.le_sup hmem
    omega
  · intro hfA
    let L : Subalgebra ℂ ℂ[T;T⁻¹] :=
      { carrier := {p | invert p = p}
        add_mem' := fun {a b} ha hb => by
          change invert a = a at ha
          change invert b = b at hb
          change invert (a + b) = a + b
          rw [map_add, ha, hb]
        zero_mem' := by
          change invert (0 : ℂ[T;T⁻¹]) = 0
          exact map_zero _
        mul_mem' := fun {a b} ha hb => by
          change invert a = a at ha
          change invert b = b at hb
          change invert (a * b) = a * b
          rw [map_mul, ha, hb]
        algebraMap_mem' := fun c => by
          change invert (algebraMap ℂ ℂ[T;T⁻¹] c) = algebraMap ℂ ℂ[T;T⁻¹] c
          rw [← C_eq_algebraMap, hinv_C] }
    have hle : A ≤ L := Algebra.adjoin_le (fun x hx => by
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact hinv_T_add)
    exact hle hfA
