import OMAReductions.R_wp_is_every_finitely_presented_periodic_group_finite_R1

theorem OMA.solution : OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1.H1 := by
  intro hcore n s hs htor
  set R : Finset (FreeGroup (Fin n)) := hs.toFinset
  have hRs : (R : Set (FreeGroup (Fin n))) = s := hs.coe_toFinset
  rw [← hRs] at htor ⊢
  by_cases hn0 : n = 0
  · subst hn0
    have hsub : Subsingleton (PresentedGroup (R : Set (FreeGroup (Fin 0)))) := by
      constructor
      intro a b
      obtain ⟨fa, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨fb, rfl⟩ := QuotientGroup.mk_surjective b
      have hfree : ∀ w : FreeGroup (Fin 0), w = 1 := by
        intro w
        refine FreeGroup.induction_on w rfl (fun i => Fin.elim0 i)
          (fun i _ => Fin.elim0 i) (fun _ _ h1 h2 => by rw [h1, h2, mul_one])
      rw [hfree fa, hfree fb]
    exact Finite.of_subsingleton
  · by_cases hn1 : n = 1
    · subst hn1
      let g : PresentedGroup (R : Set (FreeGroup (Fin 1))) := PresentedGroup.of (0 : Fin 1)
      obtain ⟨k, hk, hgk⟩ := isOfFinOrder_iff_pow_eq_one.mp (htor g)
      have hgen : ∀ x : PresentedGroup (R : Set (FreeGroup (Fin 1))), ∃ z : ℤ, g ^ z = x := by
        intro x
        obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
        refine FreeGroup.induction_on w
          ⟨0, rfl⟩
          (fun i => ⟨1, by
            have hi : i = 0 := Subsingleton.elim i 0
            subst hi
            rw [zpow_one]; rfl⟩)
          (fun i _ => ⟨-1, by
            have hi : i = 0 := Subsingleton.elim i 0
            subst hi
            rw [zpow_neg_one]; rfl⟩)
          (fun _ _ ⟨z1, hz1⟩ ⟨z2, hz2⟩ => ⟨z1 + z2, by
            rw [zpow_add, hz1, hz2]; rfl⟩)
      have hsurj : Function.Surjective (fun i : Fin k => g ^ (i : ℕ)) := by
        intro x
        obtain ⟨z, rfl⟩ := hgen x
        have hk_pos_z : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
        set q : ℤ := z / (k : ℤ)
        set rem : ℤ := z % (k : ℤ)
        have hrem_nn : 0 ≤ rem := Int.emod_nonneg z hk_pos_z.ne'
        have hrem_lt : rem < (k : ℤ) := Int.emod_lt_of_pos z hk_pos_z
        have hdiv : (k : ℤ) * q + rem = z := Int.mul_ediv_add_emod z (k : ℤ)
        refine ⟨⟨rem.toNat, by omega⟩, ?_⟩
        change g ^ rem.toNat = g ^ z
        have hrem_eq : ((rem.toNat : ℕ) : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
        have hz_eq : z = (k : ℤ) * q + ((rem.toNat : ℕ) : ℤ) := by rw [hrem_eq]; exact hdiv.symm
        rw [hz_eq, zpow_add, zpow_mul, zpow_natCast, hgk, one_zpow, one_mul, zpow_natCast]
      exact Finite.of_surjective _ hsurj
    · have hn2 : 2 ≤ n := by omega
      by_cases hRne : R.Nonempty
      · exact hcore n R hn2 hRne htor
      · exfalso
        have hRempty : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRne
        have hRset : (R : Set (FreeGroup (Fin n))) = ∅ := by simp [hRempty]
        let φ : PresentedGroup (R : Set (FreeGroup (Fin n))) →* Multiplicative ℤ :=
          PresentedGroup.toGroup (f := fun _ : Fin n => Multiplicative.ofAdd (1 : ℤ)) (by
            intro r hr
            rw [hRset] at hr
            exact False.elim hr)
        let g : PresentedGroup (R : Set (FreeGroup (Fin n))) :=
          PresentedGroup.of ⟨0, by omega⟩
        obtain ⟨k, hk, hgk⟩ := isOfFinOrder_iff_pow_eq_one.mp (htor g)
        have hmap := congrArg φ hgk
        rw [map_pow, map_one] at hmap
        have hφg : φ g = Multiplicative.ofAdd (1 : ℤ) := by
          simp [φ, g, PresentedGroup.toGroup.of]
        rw [hφg] at hmap
        have hadd : (k : ℤ) * 1 = 0 := by
          have := congrArg Multiplicative.toAdd hmap
          simpa [nsmul_eq_mul] using this
        omega
