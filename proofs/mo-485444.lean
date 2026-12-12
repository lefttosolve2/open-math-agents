import OMAStatements.S_mo_485444
import Mathlib
/-- Species are evaluations at roots of (X-2)U_{p-1}; U_n(z+1/z)(z-1/z) = z^{n+1}-z^{-n-1} gives the p-1 distinct roots w^k+w^{-k} for a primitive 2p-th root w, and degree counting gives exactly these. -/
theorem OMA.solution : type_of% @OMA.S_mo_485444.main := by
  open Polynomial OMA.S_mo_485444 in
  focus
    classical
    intro K _ _ _
    have hU0 : chebyshevU K 0 = 1 := rfl
    have hU1 : chebyshevU K 1 = X := rfl
    have hUr : ∀ n, chebyshevU K (n + 2) = X * chebyshevU K (n + 1) - chebyshevU K n :=
      fun n => rfl
    have hU2 : ∀ n, (chebyshevU K n).eval 2 = (n : K) + 1 := by
      have : ∀ n, (chebyshevU K n).eval 2 = (n : K) + 1 ∧
          (chebyshevU K (n + 1)).eval 2 = ((n + 1 : ℕ) : K) + 1 := by
        intro n
        induction n with
        | zero => constructor <;> simp [hU0, hU1] <;> norm_num
        | succ n ih =>
          refine ⟨ih.2, ?_⟩
          rw [hUr, eval_sub, eval_mul, eval_X, ih.1, ih.2]; push_cast; ring
      exact fun n => (this n).1
    have hUz : ∀ z : K, z ≠ 0 → ∀ n, (chebyshevU K n).eval (z + z⁻¹) * (z - z⁻¹) =
        z ^ (n + 1) - z⁻¹ ^ (n + 1) := by
      intro z hz
      have hzw : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
      have : ∀ n, (chebyshevU K n).eval (z + z⁻¹) * (z - z⁻¹) = z ^ (n + 1) - z⁻¹ ^ (n + 1) ∧
          (chebyshevU K (n + 1)).eval (z + z⁻¹) * (z - z⁻¹) = z ^ (n + 1 + 1) - z⁻¹ ^ (n + 1 + 1) := by
        intro n
        induction n with
        | zero => exact ⟨by rw [hU0, eval_one]; ring, by rw [hU1, eval_X]; ring⟩
        | succ n ih =>
          refine ⟨ih.2, ?_⟩
          rw [hUr, eval_sub, eval_mul, eval_X]
          linear_combination (z + z⁻¹) * ih.2 - ih.1 + (z ^ (n + 1) - z⁻¹ ^ (n + 1)) * hzw
      exact fun n => (this n).1
    have hdeg : ∀ n, (chebyshevU K n).natDegree ≤ n := by
      have : ∀ n, (chebyshevU K n).natDegree ≤ n ∧ (chebyshevU K (n + 1)).natDegree ≤ n + 1 := by
        intro n
        induction n with
        | zero => exact ⟨by rw [hU0, natDegree_one], by rw [hU1]; exact natDegree_X_le⟩
        | succ n ih =>
          refine ⟨ih.2, ?_⟩
          rw [hUr]
          have h1 := natDegree_sub_le (X * chebyshevU K (n + 1)) (chebyshevU K n)
          have h2 := natDegree_mul_le (p := (X : Polynomial K)) (q := chebyshevU K (n + 1))
          have h3 := (natDegree_X_le : (X : Polynomial K).natDegree ≤ 1)
          have := ih.1
          have := ih.2
          omega
      exact fun n => (this n).1
    have teval : ∀ (p : ℕ) (t : cyclicGreenRing K p →ₐ[K] K) (f : Polynomial K),
        t (Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p) f) = f.eval (t (cyclicIndec K p 2)) := by
      intro p t f
      have h : t.comp (Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p)) =
          aeval (t (cyclicIndec K p 2)) := by
        apply Polynomial.algHom_ext
        rw [aeval_X, AlgHom.comp_apply]; rfl
      have := DFunLike.congr_fun h f
      rw [AlgHom.comp_apply] at this
      rw [this, coe_aeval_eq_eval]
    have hg0 : ∀ (p : ℕ) (t : cyclicGreenRing K p →ₐ[K] K),
        (t (cyclicIndec K p 2) - 2) * (chebyshevU K (p - 1)).eval (t (cyclicIndec K p 2)) = 0 := by
      intro p t
      have hg : Ideal.Quotient.mkₐ K (cyclicGreenIdeal K p) ((X - 2) * chebyshevU K (p - 1)) = 0 := by
        rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton_self _
      have := teval p t ((X - 2) * chebyshevU K (p - 1))
      rw [hg, map_zero] at this
      simp only [eval_mul, eval_sub, eval_X, eval_ofNat] at this
      exact this.symm
    have ex : ∀ (p : ℕ) (lam : K), (chebyshevU K (p - 1)).eval lam = 0 →
        ∃ t : cyclicGreenRing K p →ₐ[K] K, t (cyclicIndec K p 2) = lam := by
      intro p lam hlam
      have hφ : ∀ a ∈ cyclicGreenIdeal K p, (aeval lam : Polynomial K →ₐ[K] K) a = 0 := by
        intro a ha
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
        simp [hlam]
      refine ⟨Ideal.Quotient.liftₐ _ (aeval lam) hφ, ?_⟩
      show (Ideal.Quotient.liftₐ _ (aeval lam) hφ)
        (Ideal.Quotient.mkₐ K _ (chebyshevU K (2 - 1))) = lam
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.liftₐ_apply]
      erw [Ideal.Quotient.lift_mk]
      simp [hU1]
    have uniq : ∀ (p : ℕ) (t t' : cyclicGreenRing K p →ₐ[K] K),
        t (cyclicIndec K p 2) = t' (cyclicIndec K p 2) → t = t' := by
      intro p t t' h
      apply Ideal.Quotient.algHom_ext
      apply Polynomial.algHom_ext
      exact h
    refine ⟨fun {A} _ _ t => ⟨fun T τT E h => ?_, fun P hP Ω Ωk d hΩ hd => ?_⟩, fun p hp => ⟨?_, ?_⟩,
      fun p hp => ⟨fun t => ⟨fun r _ => teval p t _, ?_⟩, fun lam hlam => ?_⟩, fun p hp => ?_⟩
    · rw [map_sub, map_add] at h; linear_combination -h
    · have key : ∀ M, t (Ω M) = t Ωk * t M := by
        intro M
        have := hP _ (hΩ M)
        rw [map_sub, map_mul] at this
        linear_combination this
      have h1 : t Ωk ^ d = 1 := by
        have := hP _ hd
        rw [map_sub, map_pow, map_one] at this
        linear_combination this
      have h2 : ∀ (n : ℕ) (M : A), t (Ω^[n] M) = t Ωk ^ n * t M := by
        intro n
        induction n with
        | zero => intro M; simp
        | succ n ih => intro M; rw [Function.iterate_succ_apply', key, ih]; ring
      exact ⟨h1, h2, fun M => by rw [h2, h1, one_mul]⟩
    · intro r hr2 hrp
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
      unfold cyclicIndec
      rw [← map_mul, ← map_add]
      congr 1
      rw [show (2 : ℕ) - 1 = 1 from rfl, show s + 2 - 1 = s + 1 by omega,
        show s + 1 - 1 = s by omega, show s + 2 + 1 - 1 = s + 2 by omega, hU1, hUr]
      ring
    · intro r hr1 hrp
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      unfold cyclicIndec
      rw [← map_mul, ← map_smul, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq, cyclicGreenIdeal, Ideal.mem_span_singleton, Polynomial.smul_eq_C_mul,
        show s + 1 - 1 = s by omega]
      have hd : X - C 2 ∣ chebyshevU K s - C ((s + 1 : ℕ) : K) := by
        rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_C, hU2]
        push_cast
        try ring
      obtain ⟨q, hq⟩ := hd
      refine ⟨q, ?_⟩
      rw [show chebyshevU K s * chebyshevU K (p - 1) - C ((s + 1 : ℕ) : K) * chebyshevU K (p - 1) =
        (chebyshevU K s - C ((s + 1 : ℕ) : K)) * chebyshevU K (p - 1) by ring, hq]
      rw [map_ofNat C 2]; ring
    · have tJ : ∀ r, t (cyclicIndec K p r) =
          (chebyshevU K (r - 1)).eval (t (cyclicIndec K p 2)) := fun r => teval p t _
      have t1 : t (cyclicIndec K p 1) = 1 := by rw [tJ]; simp [hU0]
      rcases mul_eq_zero.mp (hg0 p t) with h | h
      · have h2 : t (cyclicIndec K p 2) = 2 := sub_eq_zero.mp h
        left
        refine ⟨h2, fun r hr _ => ?_, ?_⟩
        · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
          rw [tJ, h2, hU2]; simp
        · rw [map_sub, map_add, t1, h2]; norm_num
      · right
        refine ⟨h, by rw [tJ]; exact h, ?_⟩
        have hne : t (cyclicIndec K p 2) ≠ 2 := by
          intro h2
          rw [h2, hU2] at h
          have e : ((p - 1 + 1 : ℕ) : K) = 0 := by push_cast; exact h
          rw [Nat.cast_eq_zero] at e
          omega
        rw [map_sub, map_add, t1]
        intro h'
        apply hne
        linear_combination -h'
    · obtain ⟨t, ht⟩ := ex p lam hlam
      exact ⟨t, ht, fun t' ht' => uniq p t' t (ht'.trans ht.symm)⟩
    · haveI : NeZero ((2 * p : ℕ) : K) := ⟨by exact_mod_cast (by omega : 2 * p ≠ 0)⟩
      obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root (cyclotomic (2 * p) K)
        (ne_of_gt (degree_cyclotomic_pos (2 * p) K (by omega)))
      rw [isRoot_cyclotomic_iff] at hω
      have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
      let f : ℕ → K := fun k => ω ^ (k + 1) + (ω ^ (k + 1))⁻¹
      have hroot : ∀ k < p - 1, (chebyshevU K (p - 1)).eval (f k) = 0 := by
        intro k hk
        obtain ⟨z, hz⟩ : ∃ z, z = ω ^ (k + 1) := ⟨_, rfl⟩
        show (chebyshevU K (p - 1)).eval (ω ^ (k + 1) + (ω ^ (k + 1))⁻¹) = 0
        rw [← hz]
        have z0 : z ≠ 0 := by rw [hz]; exact pow_ne_zero _ hω0
        have e := hUz z z0 (p - 1)
        rw [show p - 1 + 1 = p by omega] at e
        have zp : z ^ p * z ^ p = 1 := by
          rw [← pow_add, hz, ← pow_mul]
          exact (hω.pow_eq_one_iff_dvd _).2 ⟨k + 1, by ring⟩
        rw [inv_pow, inv_eq_of_mul_eq_one_right zp, sub_self] at e
        have zz : z - z⁻¹ ≠ 0 := by
          intro h
          have h' : z * z = 1 := by
            rw [sub_eq_zero] at h
            calc z * z = z * z⁻¹ := by rw [← h]
              _ = 1 := mul_inv_cancel₀ z0
          rw [hz, ← pow_add, hω.pow_eq_one_iff_dvd] at h'
          obtain ⟨c, hc⟩ := h'
          rcases Nat.eq_zero_or_pos c with h0 | h0
          · subst h0; omega
          · have : k + 1 < p := by omega
            nlinarith
        exact (mul_eq_zero.mp e).resolve_right zz
      have inj : ∀ a < p - 1, ∀ b < p - 1, f a = f b → a = b := by
        intro a ha b hb h
        obtain ⟨za, hza⟩ : ∃ z, z = ω ^ (a + 1) := ⟨_, rfl⟩
        obtain ⟨zb, hzb⟩ : ∃ z, z = ω ^ (b + 1) := ⟨_, rfl⟩
        have h' : za + za⁻¹ = zb + zb⁻¹ := by rw [hza, hzb]; exact h
        have ia : za * za⁻¹ = 1 := mul_inv_cancel₀ (by rw [hza]; exact pow_ne_zero _ hω0)
        have ib : zb * zb⁻¹ = 1 := mul_inv_cancel₀ (by rw [hzb]; exact pow_ne_zero _ hω0)
        have key : (za - zb) * (za * zb - 1) = 0 := by
          linear_combination (za * zb) * h' - zb * ia + za * ib
        rcases mul_eq_zero.mp key with h1 | h1
        · rw [sub_eq_zero, hza, hzb] at h1
          have := hω.pow_inj (by omega) (by omega) h1
          omega
        · rw [sub_eq_zero, hza, hzb, ← pow_add, hω.pow_eq_one_iff_dvd] at h1
          obtain ⟨c, hc⟩ := h1
          rcases Nat.eq_zero_or_pos c with h0 | h0
          · subst h0; omega
          · rcases Nat.lt_or_ge c 2 with h2 | h2
            · have : c = 1 := by omega
              subst this; omega
            · have : a + 1 < p := by omega
              have : b + 1 < p := by omega
              nlinarith
      let S := (Finset.range (p - 1)).image f
      have hScard : S.card = p - 1 := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro a ha b hb h
        exact inj a (by simpa using ha) b (by simpa using hb) h
      have hUne : chebyshevU K (p - 1) ≠ 0 := by
        intro h
        have := hU2 (p - 1)
        rw [h, eval_zero] at this
        have e : ((p - 1 + 1 : ℕ) : K) = 0 := by push_cast; linear_combination -this
        rw [Nat.cast_eq_zero] at e
        omega
      have hSR : S ⊆ (chebyshevU K (p - 1)).roots.toFinset := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
        exact Multiset.mem_toFinset.2 ((mem_roots hUne).2 (hroot k (by simpa using hk)))
      have hSeq : S = (chebyshevU K (p - 1)).roots.toFinset :=
        Finset.eq_of_subset_of_card_le hSR (by
          rw [hScard]
          exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hdeg _)))
      refine ⟨⟨S, hScard, fun lam => ?_⟩, ?_⟩
      · rw [hSeq, Multiset.mem_toFinset, mem_roots hUne, IsRoot.def]
      · obtain ⟨t₁, ht₁⟩ := ex p (f 0) (hroot 0 (by omega))
        obtain ⟨t₂, ht₂⟩ := ex p (f 1) (hroot 1 (by omega))
        have tJp : ∀ t : cyclicGreenRing K p →ₐ[K] K, (∃ k < p - 1, t (cyclicIndec K p 2) = f k) →
            t (cyclicIndec K p p) = 0 := by
          rintro t ⟨k, hk, htk⟩
          rw [show t (cyclicIndec K p p) = _ from teval p t _, htk]
          exact hroot k hk
        have z1 := tJp t₁ ⟨0, by omega, ht₁⟩
        have z2 := tJp t₂ ⟨1, by omega, ht₂⟩
        refine ⟨t₁, t₂, fun x hx => ?_, z1, ?_⟩
        · have hle : cyclicTrivSubalg K p ≤ AlgHom.equalizer t₁ t₂ := by
            apply Algebra.adjoin_le
            rw [Set.singleton_subset_iff, SetLike.mem_coe, AlgHom.mem_equalizer, z1, z2]
          exact (AlgHom.mem_equalizer t₁ t₂ x).1 (hle hx)
        · rw [ht₁, ht₂]
          intro h
          have := inj 0 (by omega) 1 (by omega) h
          omega
