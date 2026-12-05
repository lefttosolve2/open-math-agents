import OMAReductions.R_wp_is_every_finitely_presented_periodic_group_finite_R1

-- Step wp-is-every-finitely-presented-periodic-group-finite.R1.H1: hypothesis H1 of reduction wp-is-every-finitely-presented-periodic-group-finite.R1
-- Credit: @a5sl

private lemma freeGroup_fin_zero_subsingleton : Subsingleton (FreeGroup (Fin 0)) := by
  refine ⟨fun x y => ?_⟩
  have h1 : ∀ z : FreeGroup (Fin 0), z = 1 := fun z =>
    FreeGroup.induction_on z rfl (fun i => Fin.elim0 i) (fun i _ => Fin.elim0 i)
      (fun _ _ ha hb => by simp [ha, hb])
  rw [h1 x, h1 y]

private lemma freeGroup_fin_one_eq_zpow (x : FreeGroup (Fin 1)) :
    ∃ z : ℤ, x = FreeGroup.of (0 : Fin 1) ^ z := by
  induction x using FreeGroup.induction_on with
  | C1 => exact ⟨0, by simp⟩
  | of i => exact ⟨1, by rw [Subsingleton.elim i 0]; simp⟩
  | inv_of i _ => exact ⟨-1, by rw [Subsingleton.elim i 0]; simp⟩
  | mul a b h1 h2 =>
      rcases h1 with ⟨z1, hz1⟩
      rcases h2 with ⟨z2, hz2⟩
      exact ⟨z1 + z2, by rw [zpow_add, hz1, hz2]⟩

private lemma finite_presented_fin_one {s : Set (FreeGroup (Fin 1))}
    (htor : IsMulTorsion (PresentedGroup s)) : Finite (PresentedGroup s) := by
  let g : PresentedGroup s := PresentedGroup.of (0 : Fin 1)
  obtain ⟨k, hk, hgk⟩ := isOfFinOrder_iff_pow_eq_one.mp (htor g)
  refine Finite.of_surjective (fun i : Fin k => g ^ (i : ℕ)) ?_
  intro y
  obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective s y
  obtain ⟨z, rfl⟩ := freeGroup_fin_one_eq_zpow x
  have hmk : PresentedGroup.mk s (FreeGroup.of 0 ^ z) = g ^ z := map_zpow (PresentedGroup.mk s) _ z
  have hk_ne : (k : ℤ) ≠ 0 := by omega
  have hk_pos : (0 : ℤ) < k := by omega
  let m : ℕ := (z % (k : ℤ)).toNat
  have hm_nonneg : 0 ≤ z % (k : ℤ) := Int.emod_nonneg z hk_ne
  have hm_lt : m < k := by
    have hlt : z % (k : ℤ) < k := Int.emod_lt_of_pos z hk_pos
    omega
  have hm_eq : (m : ℤ) = z % (k : ℤ) := Int.toNat_of_nonneg hm_nonneg
  refine ⟨⟨m, hm_lt⟩, ?_⟩
  rw [hmk]
  calc
    g ^ m = g ^ (m : ℤ) := (zpow_natCast g m).symm
    _ = g ^ (z % (k : ℤ)) := by rw [hm_eq]
    _ = (g ^ k) ^ (z / (k : ℤ)) * g ^ (z % (k : ℤ)) := by rw [hgk, one_zpow, one_mul]
    _ = g ^ ((k : ℤ) * (z / (k : ℤ)) + z % (k : ℤ)) := by
        rw [zpow_add, zpow_mul, zpow_natCast]
    _ = g ^ z := by rw [Int.mul_ediv_add_emod]

private lemma not_torsion_presented_empty (n : ℕ) (hn : 0 < n) :
    ¬ IsMulTorsion (PresentedGroup (∅ : Set (FreeGroup (Fin n)))) := by
  intro htor
  let φ : PresentedGroup (∅ : Set (FreeGroup (Fin n))) →* Multiplicative ℤ :=
    PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd (1 : ℤ)) (by simp)
  let i0 : Fin n := ⟨0, hn⟩
  obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (htor (PresentedGroup.of i0))
  have hmap := congrArg (fun x => Multiplicative.toAdd (φ x)) hpow
  simp only [map_pow, map_one, toAdd_one, φ, PresentedGroup.toGroup.of, toAdd_pow, toAdd_ofAdd,
    nsmul_eq_mul, mul_one] at hmap
  omega

theorem OMA.solution : OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1.H1 := by
  intro hmain n s hs htor
  cases n with
  | zero =>
      haveI : Subsingleton (FreeGroup (Fin 0)) := freeGroup_fin_zero_subsingleton
      exact Finite.of_surjective _ (PresentedGroup.mk_surjective _)
  | succ n' =>
      cases n' with
      | zero => exact finite_presented_fin_one htor
      | succ m =>
          let R : Finset (FreeGroup (Fin (m + 2))) := hs.toFinset
          have hsR : (R : Set (FreeGroup (Fin (m + 2)))) = s := hs.coe_toFinset
          rw [← hsR] at htor ⊢
          by_cases hR : R.Nonempty
          · exact hmain (m + 2) R (by omega) hR htor
          · exfalso
            have hRe : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
            rw [hRe, Finset.coe_empty] at htor
            exact not_torsion_presented_empty (m + 2) (by omega) htor
