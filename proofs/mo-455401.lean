import OMAStatements.S_mo_455401
import Mathlib

open LaurentPolynomial

private lemma T_add_T_neg_mem_adjoin (n : ℕ) :
    (T (n : ℤ) + T (-(n : ℤ)) : ℂ[T;T⁻¹]) ∈
      Algebra.adjoin ℂ {(T 1 + T (-1) : ℂ[T;T⁻¹])} := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [add_mem (Subalgebra.one_mem _) (Subalgebra.one_mem _)]
  | one =>
    exact Algebra.subset_adjoin (Set.mem_singleton _)
  | more n ih0 ih1 =>
    have hmul :
        (T ((n + 1 : ℕ) : ℤ) + T (-((n + 1 : ℕ) : ℤ))) * (T 1 + T (-1) : ℂ[T;T⁻¹]) -
          (T (n : ℤ) + T (-(n : ℤ))) =
          T ((n + 2 : ℕ) : ℤ) + T (-((n + 2 : ℕ) : ℤ)) := by
      have h1 : (T ((n + 2 : ℕ) : ℤ) : ℂ[T;T⁻¹]) = T ((n + 1 : ℕ) : ℤ) * T 1 := by
        rw [← T_add]; rfl
      have h2 : (T (-((n + 2 : ℕ) : ℤ)) : ℂ[T;T⁻¹]) = T (-((n + 1 : ℕ) : ℤ)) * T (-1) := by
        rw [← T_add]; congr 1
      have h3 : (T (n : ℤ) : ℂ[T;T⁻¹]) = T ((n + 1 : ℕ) : ℤ) * T (-1) := by
        rw [← T_add]; congr 1; omega
      have h4 : (T (-(n : ℤ)) : ℂ[T;T⁻¹]) = T (-((n + 1 : ℕ) : ℤ)) * T 1 := by
        rw [← T_add]; congr 1; omega
      rw [h1, h2, h3, h4]
      ring
    rw [← hmul]
    exact sub_mem (mul_mem ih1 (Algebra.subset_adjoin (Set.mem_singleton _))) ih0

private lemma mem_adjoin_of_invert_eq_self (N : ℕ) :
    ∀ f : ℂ[T;T⁻¹], invert f = f → (∀ k ∈ f.coeff.support, k.natAbs ≤ N) →
      f ∈ Algebra.adjoin ℂ {(T 1 + T (-1) : ℂ[T;T⁻¹])} := by
  induction N with
  | zero =>
    intro f _ hsupp
    have hf : f = C (f.coeff 0) := by
      ext k
      by_cases hk : k = 0
      · subst hk; simp
      · have hk0 : f.coeff k = 0 := by
          by_contra hne
          have hmem : k ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hne
          have := hsupp k hmem
          omega
        simp [hk, hk0]
    rw [hf, C_eq_algebraMap]
    exact Subalgebra.algebraMap_mem _ _
  | succ n ih =>
    intro f hinv hsupp
    let c : ℂ := f.coeff ((n + 1 : ℕ) : ℤ)
    let g : ℂ[T;T⁻¹] := f - C c * (T ((n + 1 : ℕ) : ℤ) + T (-((n + 1 : ℕ) : ℤ)))
    have hginv : invert g = g := by
      dsimp [g]
      simp [map_sub, map_mul, map_add, hinv, add_comm]
    have hgsupp : ∀ k ∈ g.coeff.support, k.natAbs ≤ n := by
      intro k hk
      have hkne : g.coeff k ≠ 0 := Finsupp.mem_support_iff.mp hk
      by_contra hgt
      have hge : n + 1 ≤ k.natAbs := by omega
      rcases eq_or_lt_of_le hge with heq | hlt
      · have hcases : k = ((n + 1 : ℕ) : ℤ) ∨ k = -((n + 1 : ℕ) : ℤ) := by omega
        rcases hcases with rfl | rfl
        · apply hkne
          simp [g, c, mul_add, ← single_eq_C_mul_T, Finsupp.single_apply]
          intro h; omega
        · apply hkne
          have hsym : f.coeff (-((n + 1 : ℕ) : ℤ)) = f.coeff ((n + 1 : ℕ) : ℤ) := by
            have := congr_arg (fun p => p.coeff (-((n + 1 : ℕ) : ℤ))) hinv
            simpa [invert_apply] using this.symm
          simp [g, c, mul_add, ← single_eq_C_mul_T, Finsupp.single_apply]
          split_ifs with h
          · omega
          · rw [show (-1 + -(n : ℤ)) = -((n + 1 : ℕ) : ℤ) by omega]
            rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by omega]
            rw [hsym]; ring
      · have hfk : f.coeff k = 0 := by
          by_contra hne
          have := hsupp k (Finsupp.mem_support_iff.mpr hne)
          omega
        apply hkne
        simp [g, mul_add, ← single_eq_C_mul_T, Finsupp.single_apply, hfk]
        split_ifs <;> simp_all <;> omega
    have hg_mem := ih g hginv hgsupp
    have hterm : C c * (T ((n + 1 : ℕ) : ℤ) + T (-((n + 1 : ℕ) : ℤ))) ∈
        Algebra.adjoin ℂ {(T 1 + T (-1) : ℂ[T;T⁻¹])} := by
      rw [C_eq_algebraMap]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) (T_add_T_neg_mem_adjoin (n + 1))
    have hf_eq : f = g + C c * (T ((n + 1 : ℕ) : ℤ) + T (-((n + 1 : ℕ) : ℤ))) := by
      dsimp [g]; ring
    rw [hf_eq]
    exact add_mem hg_mem hterm

theorem OMA.solution : type_of% @OMA.S_mo_455401.main := by
  ext f
  constructor
  · intro hf
    exact mem_adjoin_of_invert_eq_self (f.coeff.support.sup Int.natAbs) f hf
      (fun k hk => Finset.le_sup hk)
  · intro hf
    let S : Subalgebra ℂ ℂ[T;T⁻¹] :=
      { carrier := {g | invert g = g}
        mul_mem' := fun {a b} ha hb => by
          change invert a = a at ha
          change invert b = b at hb
          change invert (a * b) = a * b
          rw [map_mul, ha, hb]
        one_mem' := by simp
        add_mem' := fun {a b} ha hb => by
          change invert a = a at ha
          change invert b = b at hb
          change invert (a + b) = a + b
          rw [map_add, ha, hb]
        zero_mem' := by simp
        algebraMap_mem' := fun r => by simp [← C_eq_algebraMap] }
    have hle : Algebra.adjoin ℂ {(T 1 + T (-1) : ℂ[T;T⁻¹])} ≤ S := by
      apply Algebra.adjoin_le
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      show invert (T 1 + T (-1) : ℂ[T;T⁻¹]) = T 1 + T (-1)
      simp [add_comm]
    exact hle hf
