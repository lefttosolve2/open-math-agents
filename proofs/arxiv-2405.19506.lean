import OMAStatements.S_arxiv_2405_19506

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_19506.main := by
  intro p hp W _ _ G
  haveI : Fact p.Prime := hp
  haveI : Fintype W := Fintype.ofFinite W
  haveI : Fintype G := Fintype.ofFinite G
  have hsylow_trans : (∃ n : ℕ, Nat.card W = p ^ n) → MulAction.IsPretransitive G W →
      ∀ P : Sylow p G, MulAction.IsPretransitive (P : Subgroup G) W := by
    rintro ⟨n, hcardW⟩ hGtrans P
    obtain ⟨w₀⟩ := ‹Nonempty W›
    have hG_orb_univ : MulAction.orbit G w₀ = Set.univ := by
      ext w
      simp only [Set.mem_univ, iff_true, MulAction.mem_orbit_iff]
      exact MulAction.exists_smul_eq G w₀ w
    have hG_os : Nat.card G = Nat.card W * Nat.card (MulAction.stabilizer G w₀) := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer G w₀)
      have heq : Nat.card (G ⧸ MulAction.stabilizer G w₀) = Nat.card W := by
        have e1 := (MulAction.orbitEquivQuotientStabilizer G w₀).symm
        have e2 : (MulAction.orbit G w₀) ≃ W := (Equiv.setCongr hG_orb_univ).trans (Equiv.Set.univ W)
        exact Nat.card_congr (e1.trans e2)
      rw [heq] at h1
      exact h1
    have hP_os : Nat.card (P : Subgroup G) =
        Nat.card (MulAction.orbit (P : Subgroup G) w₀) *
          Nat.card (MulAction.stabilizer (P : Subgroup G) w₀) := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer (P : Subgroup G) w₀)
      have heq : Nat.card ((P : Subgroup G) ⧸ MulAction.stabilizer (P : Subgroup G) w₀) =
          Nat.card (MulAction.orbit (P : Subgroup G) w₀) :=
        Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (P : Subgroup G) w₀).symm
      rw [heq] at h1
      exact h1
    have hstab_dvd : Nat.card (MulAction.stabilizer (P : Subgroup G) w₀) ∣
        Nat.card (MulAction.stabilizer G w₀) := by
      let φ : MulAction.stabilizer (P : Subgroup G) w₀ →* MulAction.stabilizer G w₀ :=
        { toFun := fun g => ⟨g.1.1, g.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      have hinj : Function.Injective φ := fun a b hab => by
        apply Subtype.ext; apply Subtype.ext
        exact congrArg (fun x : MulAction.stabilizer G w₀ => x.1) hab
      have hcard_eq : Nat.card (MulAction.stabilizer (P : Subgroup G) w₀) = Nat.card φ.range :=
        Nat.card_congr (Equiv.ofInjective φ hinj)
      rw [hcard_eq]
      exact Subgroup.card_subgroup_dvd_card φ.range
    have hstab_p : IsPGroup p (MulAction.stabilizer (P : Subgroup G) w₀) := by
      intro x
      obtain ⟨k, hk⟩ := P.isPGroup' x.1
      refine ⟨k, ?_⟩
      apply Subtype.ext
      exact hk
    obtain ⟨m, hm⟩ := hstab_p.exists_card_eq
    have hG_ne : Nat.card G ≠ 0 := Nat.card_pos.ne'
    have hstabG_ne : Nat.card (MulAction.stabilizer G w₀) ≠ 0 := Nat.card_pos.ne'
    have hW_ne : Nat.card W ≠ 0 := Nat.card_pos.ne'
    have hm_le : m ≤ padicValNat p (Nat.card (MulAction.stabilizer G w₀)) := by
      rw [hm] at hstab_dvd
      exact (padicValNat_dvd_iff_le hstabG_ne).mp hstab_dvd
    have hval_G : padicValNat p (Nat.card G) = n + padicValNat p (Nat.card (MulAction.stabilizer G w₀)) := by
      rw [hG_os, padicValNat.mul hW_ne hstabG_ne, hcardW, padicValNat.prime_pow]
    have horb_ge : p ^ n ≤ Nat.card (MulAction.orbit (P : Subgroup G) w₀) := by
      have hpm_pos : 0 < p ^ m := pow_pos hp.out.pos m
      have hexp : n + m ≤ (Nat.card G).factorization p := by
        rw [Nat.factorization_def (Nat.card G) hp.out, hval_G]
        omega
      have hmul_le : p ^ n * p ^ m ≤ Nat.card (MulAction.orbit (P : Subgroup G) w₀) * p ^ m := by
        calc p ^ n * p ^ m = p ^ (n + m) := (pow_add p n m).symm
          _ ≤ p ^ (Nat.card G).factorization p := Nat.pow_le_pow_right hp.out.pos hexp
          _ = Nat.card (P : Subgroup G) := P.card_eq_multiplicity.symm
          _ = Nat.card (MulAction.orbit (P : Subgroup G) w₀) *
                Nat.card (MulAction.stabilizer (P : Subgroup G) w₀) := hP_os
          _ = Nat.card (MulAction.orbit (P : Subgroup G) w₀) * p ^ m := by rw [hm]
      exact Nat.le_of_mul_le_mul_right hmul_le hpm_pos
    have horb_univ : MulAction.orbit (P : Subgroup G) w₀ = Set.univ := by
      have hfin : (MulAction.orbit (P : Subgroup G) w₀).Finite := Set.toFinite _
      letI : Fintype (MulAction.orbit (P : Subgroup G) w₀) := hfin.fintype
      have hcard_le : Nat.card (MulAction.orbit (P : Subgroup G) w₀) =
          hfin.toFinset.card := by
        rw [Nat.card_eq_fintype_card, ← Set.Finite.card_toFinset]
      have hle_univ : Fintype.card W ≤ hfin.toFinset.card := by
        rw [← hcard_le, ← Nat.card_eq_fintype_card, hcardW]
        exact horb_ge
      have hfin_eq : hfin.toFinset = Finset.univ :=
        Finset.eq_univ_of_card hfin.toFinset (le_antisymm (Finset.card_le_univ _) hle_univ)
      ext w
      simp only [Set.mem_univ, iff_true]
      rw [← Set.Finite.mem_toFinset hfin, hfin_eq]
      exact Finset.mem_univ w
    refine ⟨fun x y => ?_⟩
    have hx : x ∈ MulAction.orbit (P : Subgroup G) w₀ := horb_univ ▸ Set.mem_univ x
    have hy : y ∈ MulAction.orbit (P : Subgroup G) w₀ := horb_univ ▸ Set.mem_univ y
    rcases MulAction.mem_orbit_iff.mp hx with ⟨g₁, rfl⟩
    rcases MulAction.mem_orbit_iff.mp hy with ⟨g₂, rfl⟩
    exact ⟨g₂ * g₁⁻¹, by rw [mul_smul, inv_smul_smul]⟩
  refine ⟨⟨?_, ?_⟩, hsylow_trans⟩
  · rintro ⟨H, hHp, hHtrans⟩
    have hGtrans : MulAction.IsPretransitive G W :=
      ⟨fun x y => by
        obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H x y
        exact ⟨h.1, hh⟩⟩
    obtain ⟨w₀⟩ := ‹Nonempty W›
    have hH_orb_univ : MulAction.orbit H w₀ = Set.univ := by
      ext w
      simp only [Set.mem_univ, iff_true, MulAction.mem_orbit_iff]
      exact MulAction.exists_smul_eq H w₀ w
    have hW_dvd : Nat.card W ∣ Nat.card H := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer H w₀)
      have heq : Nat.card (H ⧸ MulAction.stabilizer H w₀) = Nat.card W := by
        have e1 := (MulAction.orbitEquivQuotientStabilizer H w₀).symm
        have e2 : (MulAction.orbit H w₀) ≃ W := (Equiv.setCongr hH_orb_univ).trans (Equiv.Set.univ W)
        exact Nat.card_congr (e1.trans e2)
      rw [heq] at h1
      exact ⟨Nat.card (MulAction.stabilizer H w₀), h1⟩
    obtain ⟨m, hm⟩ := hHp.exists_card_eq
    rw [hm] at hW_dvd
    obtain ⟨n, _, hn⟩ := (Nat.dvd_prime_pow hp.out).mp hW_dvd
    exact ⟨⟨n, hn⟩, hGtrans⟩
  · rintro ⟨hcardW, hGtrans⟩
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
    exact ⟨P.toSubgroup, P.isPGroup', hsylow_trans hcardW hGtrans P⟩
