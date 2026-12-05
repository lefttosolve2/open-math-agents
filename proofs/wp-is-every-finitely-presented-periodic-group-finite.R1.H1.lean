import OMAReductions.R_wp_is_every_finitely_presented_periodic_group_finite_R1

theorem OMA.solution : OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1.H1 := by
  intro h n s hs htor
  rcases n with _ | _ | m
  · let q : FreeGroup (Fin 0) →* PresentedGroup s :=
      QuotientGroup.mk' (Subgroup.normalClosure s)
    have hq : ∀ w : FreeGroup (Fin 0), q w = 1 := by
      intro w
      refine FreeGroup.induction_on w (map_one q) ?_ ?_ ?_
      · intro a
        exact Fin.elim0 a
      · intro a _
        exact Fin.elim0 a
      · intro u v hu hv
        rw [map_mul, hu, hv, mul_one]
    have hsub : Subsingleton (PresentedGroup s) := by
      refine subsingleton_of_forall_eq 1 fun x => ?_
      refine QuotientGroup.induction_on x fun w => hq w
    exact Finite.of_subsingleton
  · let q : FreeGroup (Fin 1) →* PresentedGroup s :=
      QuotientGroup.mk' (Subgroup.normalClosure s)
    let g : PresentedGroup s := PresentedGroup.of (0 : Fin 1)
    obtain ⟨k, hk, hgk⟩ := isOfFinOrder_iff_pow_eq_one.mp (htor g)
    have hgen : ∀ x : PresentedGroup s, ∃ m : ℤ, g ^ m = x := by
      have hq : ∀ w : FreeGroup (Fin 1), ∃ m : ℤ, g ^ m = q w := by
        intro w
        refine FreeGroup.induction_on w ⟨0, by rw [zpow_zero, map_one]⟩ ?_ ?_ ?_
        · intro a
          have ha : a = 0 := Fin.eq_zero a
          subst ha
          exact ⟨1, zpow_one g⟩
        · intro a _
          have ha : a = 0 := Fin.eq_zero a
          subst ha
          refine ⟨-1, ?_⟩
          rw [zpow_neg, zpow_one, map_inv]
          rfl
        · intro u v ⟨mu, hmu⟩ ⟨mv, hmv⟩
          refine ⟨mu + mv, ?_⟩
          rw [zpow_add, map_mul, hmu, hmv]
      intro x
      exact QuotientGroup.induction_on x hq
    have hsurj : Function.Surjective (fun i : Fin k => g ^ (i : ℕ)) := by
      intro x
      obtain ⟨m, rfl⟩ := hgen x
      have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hk
      have hr0 : 0 ≤ m % (k : ℤ) := Int.emod_nonneg m (ne_of_gt hkZ)
      have hrlt : (m % (k : ℤ)).toNat < k := by
        have hlt : m % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos m hkZ
        omega
      refine ⟨⟨(m % (k : ℤ)).toNat, hrlt⟩, ?_⟩
      have hdiv : (k : ℤ) * (m / (k : ℤ)) + ((m % (k : ℤ)).toNat : ℤ) = m := by
        have h1 := Int.mul_ediv_add_emod m (k : ℤ)
        have h2 : ((m % (k : ℤ)).toNat : ℤ) = m % (k : ℤ) := Int.toNat_of_nonneg hr0
        linarith
      calc
        g ^ (m % (k : ℤ)).toNat
            = g ^ (((m % (k : ℤ)).toNat : ℤ)) := (zpow_natCast g _).symm
        _ = 1 * g ^ (((m % (k : ℤ)).toNat : ℤ)) := (one_mul _).symm
        _ = (g ^ (k : ℕ)) ^ (m / (k : ℤ)) * g ^ (((m % (k : ℤ)).toNat : ℤ)) := by
            rw [hgk, one_zpow]
        _ = g ^ ((k : ℤ) * (m / (k : ℤ)) + ((m % (k : ℤ)).toNat : ℤ)) := by
            rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast]
        _ = g ^ m := by rw [hdiv]
    exact Finite.of_surjective _ hsurj
  · let R : Finset (FreeGroup (Fin (m + 2))) := hs.toFinset
    have hRs : (R : Set (FreeGroup (Fin (m + 2)))) = s := hs.coe_toFinset
    by_cases hR : R.Nonempty
    · rw [← hRs] at htor ⊢
      exact h (m + 2) R (by omega) hR htor
    · have hs_empty : s = ∅ := by
        rw [← hRs]
        simp [Finset.not_nonempty_iff_eq_empty.mp hR]
      let f : PresentedGroup s →* Multiplicative ℤ :=
        PresentedGroup.toGroup (f := fun _ : Fin (m + 2) => Multiplicative.ofAdd (1 : ℤ)) (by
          intro r hr
          rw [hs_empty] at hr
          exact False.elim hr)
      let x0 : PresentedGroup s := PresentedGroup.of (0 : Fin (m + 2))
      obtain ⟨k, hk, hxk⟩ := isOfFinOrder_iff_pow_eq_one.mp (htor x0)
      have hmap : f (x0 ^ k) = f 1 := congrArg f hxk
      rw [map_pow, map_one] at hmap
      have hfx0 : f x0 = Multiplicative.ofAdd (1 : ℤ) := PresentedGroup.toGroup.of _
      rw [hfx0] at hmap
      have hpow : (Multiplicative.ofAdd (1 : ℤ)) ^ k = Multiplicative.ofAdd ((k : ℤ)) := by
        change Multiplicative.ofAdd (k • (1 : ℤ)) = Multiplicative.ofAdd (k : ℤ)
        simp
      rw [hpow] at hmap
      have hk0 : (k : ℤ) = 0 := Multiplicative.ofAdd.injective hmap
      omega
