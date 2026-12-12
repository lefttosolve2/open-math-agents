import OMAStatements.S_mo_485444
import Mathlib

/-!
Species factor through evaluation at the image of `J_2`; `U_n(2) = n + 1` gives the Brauer
species. The `p - 1` roots of `U_{p-1}` are `ζ^k + ζ^{-k}` for a primitive `2p`-th root `ζ`,
via `(η - η⁻¹) U_n(η + η⁻¹) = η^{n+1} - η^{-(n+1)}`, and there are at most `deg U_{p-1}` roots.
-/
open OMA.S_mo_485444 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_485444.main := by
  intro K _ _ _
  have hU0 : chebyshevU K 0 = 1 := rfl
  have hU1 : chebyshevU K 1 = X := rfl
  have hU2 : ∀ n : ℕ, chebyshevU K (n + 1 + 1) = X * chebyshevU K (n + 1) - chebyshevU K n :=
    fun n => rfl
  have hev2 : ∀ n : ℕ, (chebyshevU K n).eval 2 = (n : K) + 1 ∧
      (chebyshevU K (n + 1)).eval 2 = ((n : K) + 1) + 1 := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [hU0, eval_one, Nat.cast_zero, zero_add]
      · rw [zero_add, hU1, eval_X, Nat.cast_zero, zero_add, one_add_one_eq_two]
    | succ n ih =>
      refine ⟨by rw [ih.2, Nat.cast_succ], ?_⟩
      rw [hU2, eval_sub, eval_mul, eval_X, ih.1, ih.2, Nat.cast_succ]
      ring
  have hev : ∀ n : ℕ, (chebyshevU K n).eval 2 = (n : K) + 1 := fun n => (hev2 n).1
  have hdeg : ∀ n : ℕ, (chebyshevU K n).natDegree ≤ n ∧
      (chebyshevU K (n + 1)).natDegree ≤ n + 1 := by
    intro n
    induction n with
    | zero => exact ⟨natDegree_one.le, natDegree_X_le⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [hU2]
      refine (natDegree_sub_le _ _).trans (max_le ?_ (ih.1.trans (by omega)))
      have h1 := natDegree_X_le (R := K)
      have h2 := ih.2
      exact natDegree_mul_le.trans (by omega)
  have hid : ∀ η ν : K, η * ν = 1 → ∀ n : ℕ,
      (η - ν) * (chebyshevU K n).eval (η + ν) = η ^ (n + 1) - ν ^ (n + 1) ∧
      (η - ν) * (chebyshevU K (n + 1)).eval (η + ν) = η ^ (n + 1 + 1) - ν ^ (n + 1 + 1) := by
    intro η ν hην n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [hU0, eval_one]
        ring
      · rw [zero_add, hU1, eval_X]
        ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [hU2, eval_sub, eval_mul, eval_X]
      linear_combination (η + ν) * ih.2 - ih.1 + (η ^ (n + 1) - ν ^ (n + 1)) * hην
  have key : ∀ (p : ℕ) (t : cyclicGreenRing K p →ₐ[K] K) (q : K[X]),
      t (Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p) q) = q.eval (t (cyclicIndec K p 2)) := by
    intro p t q
    have h : t.comp (Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p)) =
        aeval (t (cyclicIndec K p 2)) :=
      Polynomial.algHom_ext (by rw [AlgHom.comp_apply, aeval_X]; rfl)
    have h2 := AlgHom.congr_fun h q
    rw [AlgHom.comp_apply, coe_aeval_eq_eval] at h2
    exact h2
  have hI0 : ∀ p : ℕ, Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p)
      ((X - 2) * chebyshevU K (p - 1)) = 0 := by
    intro p
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hext : ∀ p : ℕ, 2 ≤ p → ∀ lam : K, (chebyshevU K (p - 1)).eval lam = 0 →
      ∃! t : cyclicGreenRing K p →ₐ[K] K, t (cyclicIndec K p 2) = lam := by
    intro p _ lam hlam
    have hvan : ∀ a : K[X], a ∈ cyclicGreenIdeal K p → aeval lam a = 0 := by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [coe_aeval_eq_eval, eval_mul, eval_mul, hlam, mul_zero, zero_mul]
    refine ⟨Ideal.Quotient.liftₐ (cyclicGreenIdeal K p) (aeval lam) hvan, ?_, ?_⟩
    · have hc := AlgHom.congr_fun
        (Ideal.Quotient.liftₐ_comp (cyclicGreenIdeal K p) (aeval lam) hvan) X
      rw [AlgHom.comp_apply, aeval_X] at hc
      exact hc
    · intro t' ht'
      have hc := AlgHom.congr_fun
        (Ideal.Quotient.liftₐ_comp (cyclicGreenIdeal K p) (aeval lam) hvan) X
      rw [AlgHom.comp_apply, aeval_X] at hc
      refine AlgHom.ext fun y => ?_
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (cyclicGreenIdeal K p) y
      rw [key p t' q, key p _ q, ht']
      exact congrArg (fun z => q.eval z) hc.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ _ t
    refine ⟨fun T τT E h => ?_, fun P hP Ω Ωk d hΩ hd => ?_⟩
    · rw [map_sub, map_add] at h
      linear_combination -h
    · have hΩ' : ∀ M : A, t (Ω M) = t Ωk * t M := by
        intro M
        have h := hP _ (hΩ M)
        rw [map_sub, map_mul] at h
        linear_combination h
      have hd' : t Ωk ^ d = 1 := by
        have h := hP _ hd
        rw [map_sub, map_pow, map_one] at h
        linear_combination h
      have hn : ∀ (n : ℕ) (M : A), t (Ω^[n] M) = t Ωk ^ n * t M := by
        intro n
        induction n with
        | zero =>
          intro M
          rw [Function.iterate_zero_apply, pow_zero, one_mul]
        | succ n ih =>
          intro M
          rw [Function.iterate_succ_apply', hΩ', ih]
          ring
      exact ⟨hd', hn, fun M => by rw [hn, hd', one_mul]⟩
  · intro p _
    refine ⟨fun r hr2 _ => ?_, fun r hr1 _ => ?_⟩
    · obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
      unfold cyclicIndec
      rw [show s + 2 - 1 - 1 = s by omega, show s + 2 - 1 = s + 1 by omega,
        show s + 2 + 1 - 1 = s + 1 + 1 by omega, ← map_mul, ← map_add, hU2 s,
        show chebyshevU K (2 - 1) = X from rfl]
      congr 1
      ring
    · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      unfold cyclicIndec
      rw [Nat.add_sub_cancel, ← map_mul,
        ← map_smul (Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p)),
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
      have hdvd : X - C 2 ∣ chebyshevU K s - C ((s + 1 : ℕ) : K) := by
        rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, hev, Nat.cast_succ, sub_self]
      obtain ⟨q, hq⟩ := hdvd
      have hC2 : (C 2 : K[X]) = 2 := map_ofNat C 2
      rw [hC2] at hq
      refine Ideal.mem_span_singleton.mpr ⟨q, ?_⟩
      rw [smul_eq_C_mul]
      linear_combination (chebyshevU K (p - 1)) * hq
  · intro p _
    refine ⟨fun t => ?_, hext p (by omega)⟩
    have hJ : ∀ r : ℕ, t (cyclicIndec K p r) =
        (chebyshevU K (r - 1)).eval (t (cyclicIndec K p 2)) :=
      fun r => key p t (chebyshevU K (r - 1))
    have hrel : (t (cyclicIndec K p 2) - 2) *
        (chebyshevU K (p - 1)).eval (t (cyclicIndec K p 2)) = 0 := by
      have h0 := key p t ((X - 2) * chebyshevU K (p - 1))
      rw [hI0 p, map_zero, eval_mul, eval_sub, eval_X, eval_ofNat] at h0
      exact h0.symm
    refine ⟨fun r _ => hJ r, ?_⟩
    by_cases hx2 : t (cyclicIndec K p 2) = 2
    · left
      refine ⟨hx2, fun r hr1 _ => ?_, ?_⟩
      · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
        rw [hJ (s + 1), hx2, Nat.add_sub_cancel, hev s, Nat.cast_succ]
      · rw [map_sub, map_add, hJ 1, hx2, Nat.sub_self, hU0, eval_one]
        norm_num
    · right
      have hU : (chebyshevU K (p - 1)).eval (t (cyclicIndec K p 2)) = 0 :=
        (mul_eq_zero.mp hrel).resolve_left (sub_ne_zero.mpr hx2)
      refine ⟨hU, by rw [hJ p]; exact hU, ?_⟩
      rw [map_sub, map_add, hJ 1, Nat.sub_self, hU0, eval_one]
      intro h
      apply hx2
      linear_combination -h
  · intro p hp
    classical
    have hNK : NeZero ((2 * p : ℕ) : K) := ⟨by exact_mod_cast (by omega : 2 * p ≠ 0)⟩
    obtain ⟨ζ, hζroot⟩ := IsAlgClosed.exists_root (cyclotomic (2 * p) K)
      (degree_cyclotomic_pos (2 * p) K (by omega)).ne'
    have hζ : IsPrimitiveRoot ζ (2 * p) := isRoot_cyclotomic_iff.mp hζroot
    obtain ⟨μ, hζμ⟩ : ∃ μ : K, ζ * μ = 1 := ⟨ζ ^ (2 * p - 1), by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * p)]
      exact hζ.pow_eq_one⟩
    have hroot : ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 →
        (chebyshevU K (p - 1)).eval (ζ ^ k + μ ^ k) = 0 := by
      intro k hk1 hk2
      have hkm : ζ ^ k * μ ^ k = 1 := by rw [← mul_pow, hζμ, one_pow]
      have h1 := (hid (ζ ^ k) (μ ^ k) hkm (p - 1)).1
      rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h1
      have hA : (ζ ^ k) ^ p * (ζ ^ k) ^ p = 1 := by
        calc (ζ ^ k) ^ p * (ζ ^ k) ^ p = (ζ ^ (2 * p)) ^ k := by ring
          _ = 1 := by rw [hζ.pow_eq_one, one_pow]
      have hB : (ζ ^ k) ^ p * (μ ^ k) ^ p = 1 := by rw [← mul_pow, hkm, one_pow]
      have hAB : (ζ ^ k) ^ p - (μ ^ k) ^ p = 0 := by
        linear_combination (μ ^ k) ^ p * hA - (ζ ^ k) ^ p * hB
      rw [hAB] at h1
      have hne : ζ ^ k - μ ^ k ≠ 0 := by
        intro h
        apply hζ.pow_ne_one_of_pos_of_lt (l := k + k) (by omega) (by omega)
        rw [pow_add]
        linear_combination ζ ^ k * h + hkm
      exact (mul_eq_zero.mp h1).resolve_left hne
    have hinj : ∀ k j : ℕ, 1 ≤ k → k ≤ p - 1 → 1 ≤ j → j ≤ p - 1 →
        ζ ^ k + μ ^ k = ζ ^ j + μ ^ j → k = j := by
      intro k j hk1 hk2 hj1 hj2 h
      have hk : (ζ * μ) ^ k = 1 := by rw [hζμ, one_pow]
      have hj : (ζ * μ) ^ j = 1 := by rw [hζμ, one_pow]
      have hkj : (ζ * μ) ^ (k + j) = 1 := by rw [hζμ, one_pow]
      have hprod : (ζ ^ k - ζ ^ j) * (1 - μ ^ (k + j)) = 0 := by
        linear_combination h - μ ^ j * hk + μ ^ k * hj
      rcases mul_eq_zero.mp hprod with h' | h'
      · exact hζ.pow_inj (by omega) (by omega) (sub_eq_zero.mp h')
      · exfalso
        apply hζ.pow_ne_one_of_pos_of_lt (l := k + j) (by omega) (by omega)
        linear_combination ζ ^ (k + j) * h' + hkj
    have hUne : chebyshevU K (p - 1) ≠ 0 := by
      intro h
      have h3 := hev (p - 1)
      rw [h, eval_zero] at h3
      have h4 : ((p - 1 + 1 : ℕ) : K) = 0 := by
        rw [Nat.cast_succ]
        exact h3.symm
      exact absurd (Nat.cast_eq_zero.mp h4) (by omega)
    have hS : ∀ lam : K, lam ∈ (chebyshevU K (p - 1)).roots.toFinset ↔
        (chebyshevU K (p - 1)).eval lam = 0 :=
      fun lam => (Multiset.mem_toFinset).trans (mem_roots hUne)
    have hup : (chebyshevU K (p - 1)).roots.toFinset.card ≤ p - 1 :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hdeg (p - 1)).1)
    have hinj' : Set.InjOn (fun k : ℕ => ζ ^ k + μ ^ k) ↑(Finset.Icc 1 (p - 1)) := by
      intro k hk j hj h
      have hk' := Finset.mem_Icc.mp (Finset.mem_coe.mp hk)
      have hj' := Finset.mem_Icc.mp (Finset.mem_coe.mp hj)
      have h' : ζ ^ k + μ ^ k = ζ ^ j + μ ^ j := h
      exact hinj k j hk'.1 hk'.2 hj'.1 hj'.2 h'
    have hsub : (Finset.Icc 1 (p - 1)).image (fun k : ℕ => ζ ^ k + μ ^ k) ⊆
        (chebyshevU K (p - 1)).roots.toFinset := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hk' := Finset.mem_Icc.mp hk
      exact (hS _).mpr (hroot k hk'.1 hk'.2)
    have hcard := Finset.card_image_of_injOn hinj'
    rw [Nat.card_Icc] at hcard
    have hle := Finset.card_le_card hsub
    have hp1 : ∀ t : cyclicGreenRing K p →ₐ[K] K,
        (chebyshevU K (p - 1)).eval (t (cyclicIndec K p 2)) = 0 →
        t (cyclicIndec K p p) = 0 :=
      fun t h => (key p t (chebyshevU K (p - 1))).trans h
    obtain ⟨t₁, ht₁, -⟩ := hext p (by omega) _ (hroot 1 le_rfl (by omega))
    obtain ⟨t₂, ht₂, -⟩ := hext p (by omega) _ (hroot 2 (by omega) (by omega))
    have ht₁0 : t₁ (cyclicIndec K p p) = 0 :=
      hp1 t₁ (by rw [ht₁]; exact hroot 1 le_rfl (by omega))
    have ht₂0 : t₂ (cyclicIndec K p p) = 0 :=
      hp1 t₂ (by rw [ht₂]; exact hroot 2 (by omega) (by omega))
    refine ⟨⟨(chebyshevU K (p - 1)).roots.toFinset, by omega, hS⟩, t₁, t₂, ?_, ht₁0, ?_⟩
    · intro x hx
      have hle' : cyclicTrivSubalg K p ≤ AlgHom.equalizer t₁ t₂ := by
        apply Algebra.adjoin_le
        rw [Set.singleton_subset_iff, SetLike.mem_coe, AlgHom.mem_equalizer, ht₁0, ht₂0]
      exact hle' hx
    · rw [ht₁, ht₂]
      intro h
      have h12 := hinj 1 2 le_rfl (by omega) (by omega) (by omega) h
      omega
