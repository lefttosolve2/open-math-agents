import OMAStatements.S_mo_442038
import Mathlib

/-!
Write `s = sin²θ`, so `cos²θ = 1 - s`. As `θ` varies, `s` covers `[0, 1]`. Hence the identity in `θ`
holds iff the polynomial `P = Σ Xᵃⁱ (1 - X)ᵇⁱ` equals `1`, because a polynomial with infinitely
many roots is zero.

It remains to see that `P = 1` forces `aᵢ + bᵢ < n`. Evaluating at `X = 1/2` gives the Kraft
equality `Σ 2^-(aᵢ+bᵢ) = 1`. For a multiset `m` of depths with `Σ 2^-d = 1`, every depth is
`< |m|`: let `D` be the largest depth. By parity (multiply by `2^D`), `D` occurs at least twice
when `D ≥ 1`. Merging two copies of `D` into one `D - 1` keeps the sum and lowers `|m|` by one;
conclude by induction.
-/

namespace OMA.P442038

open OMA.S_mo_442038 Polynomial

/-- Kraft: if `Σ_{d ∈ m} 2^-d = 1` then every `d ∈ m` is `< |m|`. -/
theorem kraft : ∀ (k : ℕ) (m : Multiset ℕ), Multiset.card m = k →
    (m.map fun d => ((1 : ℚ) / 2) ^ d).sum = 1 → ∀ d ∈ m, d < k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro m hk hs
    have hne : m ≠ 0 := by
      rintro rfl
      simp at hs
    have hfin : m.toFinset.Nonempty := by
      rw [Multiset.toFinset_nonempty]
      exact hne
    set D := m.toFinset.max' hfin with hD
    have hDm : D ∈ m := Multiset.mem_toFinset.mp (Finset.max'_mem _ _)
    have hle : ∀ d ∈ m, d ≤ D := fun d hd => Finset.le_max' _ _ (Multiset.mem_toFinset.mpr hd)
    rcases Nat.eq_zero_or_pos D with hD0 | hDpos
    · -- all depths are zero, so `m` is a single `0`
      have hall : ∀ d ∈ m, d = 0 := fun d hd => by have := hle d hd; omega
      have hsum : (m.map fun d => ((1 : ℚ) / 2) ^ d).sum = Multiset.card m := by
        rw [Multiset.map_congr (g := fun _ => (1 : ℚ)) rfl (fun d hd => by rw [hall d hd, pow_zero]),
          Multiset.map_const',
          Multiset.sum_replicate, nsmul_eq_mul, mul_one]
      rw [hs, hk] at hsum
      have hk1 : k = 1 := by exact_mod_cast hsum.symm
      intro d hd
      rw [hall d hd, hk1]
      norm_num
    · -- `D` occurs at least twice
      clear_value D
      clear hD hfin
      obtain ⟨m1, rfl⟩ : ∃ m1, m = D ::ₘ m1 := ⟨m.erase D, (Multiset.cons_erase hDm).symm⟩
      have hD2 : D ∈ m1 := by
        by_contra hnot
        have hlt : ∀ d ∈ m1, d < D := fun d hd =>
          lt_of_le_of_ne (hle d (Multiset.mem_cons_of_mem hd)) (fun h => hnot (h ▸ hd))
        -- multiply the Kraft sum by `2^D`
        have h1 : ((2 : ℚ) ^ D) * (m1.map fun d => ((1 : ℚ) / 2) ^ d).sum =
            ((m1.map fun d => 2 * 2 ^ (D - d - 1)).sum : ℕ) := by
          rw [← Multiset.sum_map_mul_left, Nat.cast_multiset_sum, Multiset.map_map]
          congr 1
          apply Multiset.map_congr rfl
          intro d hd
          have hdD := hlt d hd
          simp only [Function.comp_apply]
          push_cast
          have e : (2 : ℚ) ^ D = 2 ^ d * 2 * 2 ^ (D - d - 1) := by
            rw [← pow_succ, ← pow_add]
            congr 1
            omega
          rw [e, show (2 : ℚ) ^ d * 2 * 2 ^ (D - d - 1) * (1 / 2) ^ d =
            2 * 2 ^ (D - d - 1) * ((2 : ℚ) ^ d * (1 / 2) ^ d) by ring, ← mul_pow]
          norm_num
        rw [Multiset.map_cons, Multiset.sum_cons] at hs
        have h2 : (2 : ℚ) ^ D * (((1 : ℚ) / 2) ^ D + (m1.map fun d => ((1 : ℚ) / 2) ^ d).sum) =
            2 ^ D := by rw [hs, mul_one]
        rw [mul_add, h1, show (2 : ℚ) ^ D * (1 / 2) ^ D = 1 by rw [← mul_pow]; norm_num] at h2
        have h3 : 1 + (m1.map fun d => 2 * 2 ^ (D - d - 1)).sum = 2 ^ D := by exact_mod_cast h2
        rw [Multiset.sum_map_mul_left] at h3
        have h4 : 2 ^ D = 2 * 2 ^ (D - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        omega
      obtain ⟨m2, rfl⟩ : ∃ m2, m1 = D ::ₘ m2 := ⟨m1.erase D, (Multiset.cons_erase hD2).symm⟩
      -- merge the two copies of `D`
      have hcard : Multiset.card ((D - 1) ::ₘ m2) = k - 1 := by
        rw [Multiset.card_cons]
        rw [Multiset.card_cons, Multiset.card_cons] at hk
        omega
      have hsum' : (((D - 1) ::ₘ m2).map fun d => ((1 : ℚ) / 2) ^ d).sum = 1 := by
        rw [Multiset.map_cons, Multiset.sum_cons]
        rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons] at hs
        have hhalf : ((1 : ℚ) / 2) ^ D = (1 / 2) ^ (D - 1) * (1 / 2) := by
          rw [← pow_succ]
          congr 1
          omega
        linarith
      have hk2 : 2 ≤ k := by
        rw [Multiset.card_cons, Multiset.card_cons] at hk
        omega
      have hrec := ih (k - 1) (by omega) _ hcard hsum'
      have hD1 := hrec (D - 1) (Multiset.mem_cons_self _ _)
      intro d hd
      have := hle d hd
      omega

/-- The polynomial `Σ Xᵃⁱ (1 - X)ᵇⁱ`. -/
noncomputable def P {n : ℕ} (a b : Fin n → ℕ) : ℤ[X] := ∑ i, X ^ a i * (1 - X) ^ b i

lemma eval_P {n : ℕ} (a b : Fin n → ℕ) {R : Type*} [CommRing R] (s : R) :
    ((P a b).map (Int.castRingHom R)).eval s = ∑ i, s ^ a i * (1 - s) ^ b i := by
  simp [P, Polynomial.map_sum, Polynomial.eval_finsetSum]

theorem main' (n : ℕ) (a b : Fin n → ℕ) :
    (∀ θ : ℝ, ∑ i, Real.sin θ ^ (2 * a i) * Real.cos θ ^ (2 * b i) = 1) ↔
    (∀ i, a i + b i < n) ∧ P a b = 1 := by
  constructor
  · intro h
    -- the polynomial identity
    have hP : P a b = 1 := by
      have hroot : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ((P a b - 1).map (Int.castRingHom ℝ)).IsRoot s := by
        intro s hs
        have hs0 := hs.1
        have hs1 := hs.2
        set θ := Real.arcsin (Real.sqrt s)
        have hsin : Real.sin θ ^ 2 = s := by
          rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg s])
            (Real.sqrt_le_one.mpr hs1), Real.sq_sqrt hs0]
        have hcos : Real.cos θ ^ 2 = 1 - s := by rw [Real.cos_sq', hsin]
        have := h θ
        simp only [pow_mul, hsin, hcos] at this
        rw [IsRoot, Polynomial.map_sub, eval_sub, eval_P, this, Polynomial.map_one, eval_one,
          sub_self]
      have hinf : {x : ℝ | ((P a b - 1).map (Int.castRingHom ℝ)).IsRoot x}.Infinite :=
        (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).mono hroot
      have h0 := Polynomial.eq_zero_of_infinite_isRoot _ hinf
      have h1 : P a b - 1 = 0 :=
        Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective (by rw [h0, Polynomial.map_zero])
      exact sub_eq_zero.mp h1
    refine ⟨?_, hP⟩
    -- Kraft at `1/2`
    have hK : ((Finset.univ.val.map fun i => a i + b i).map fun d => ((1 : ℚ) / 2) ^ d).sum = 1 := by
      have := congrArg (fun p : ℤ[X] => (p.map (Int.castRingHom ℚ)).eval (1 / 2)) hP
      simp only [eval_P, Polynomial.map_one, eval_one] at this
      rw [Multiset.map_map]
      have e : (Finset.univ.val.map ((fun d => ((1 : ℚ) / 2) ^ d) ∘ fun i => a i + b i)).sum =
          ∑ i, ((1 : ℚ) / 2) ^ a i * (1 - 1 / 2) ^ b i := by
        rw [Finset.sum_eq_multiset_sum]
        congr 1
        apply Multiset.map_congr rfl
        intro i _
        simp only [Function.comp_apply, pow_add]
        norm_num
      rw [e]
      exact this
    intro i
    exact kraft n _ (by simp) hK _ (Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), rfl⟩)
  · rintro ⟨-, hP⟩ θ
    have := congrArg (fun p : ℤ[X] => (p.map (Int.castRingHom ℝ)).eval (Real.sin θ ^ 2)) hP
    simp only [eval_P, Polynomial.map_one, eval_one] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_mul, pow_mul, ← Real.cos_sq']

end OMA.P442038

theorem OMA.solution : type_of% @OMA.S_mo_442038.main := fun n _ a b => OMA.P442038.main' n a b
