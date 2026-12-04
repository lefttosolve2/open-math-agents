import OMAStatements.S_arxiv_2405_19506

namespace OMA.P_arxiv_2405_19506

open OMA.S_arxiv_2405_19506

private lemma sylow_transitive (p : ℕ) [hp : Fact p.Prime] (W : Type) [Finite W] [Nonempty W]
    (G : Subgroup (Equiv.Perm W)) (hcard : ∃ n : ℕ, Nat.card W = p ^ n)
    (htrans : MulAction.IsPretransitive G W) (P : Sylow p G) :
    MulAction.IsPretransitive (P : Subgroup G) W := by
  let _ : Fintype W := Fintype.ofFinite W
  classical
  obtain ⟨w⟩ := ‹Nonempty W›
  obtain ⟨n, hn⟩ := hcard
  have hG_fin : Finite G := inferInstance
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (P : Subgroup G) := Fintype.ofFinite _
  -- Orbit of w under P has size dividing |P| and divisible by p^n!
  have horb_G : Nat.card (MulAction.orbit G w) = Nat.card W := by
    have h := MulAction.orbit_eq_univ G w
    rw [h, Nat.card_coe_set_eq, Set.ncard_univ]
  have hG_card : Nat.card G = Nat.card W * Nat.card (MulAction.stabilizer G w) := by
    have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G w
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h
    rw [horb_G] at h
    exact h.symm
  have hP_card : Nat.card (P : Subgroup G) =
      Nat.card (MulAction.orbit (P : Subgroup G) w) *
        Nat.card (MulAction.stabilizer (P : Subgroup G) w) := by
    have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (P : Subgroup G) w
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h
    exact h.symm
  -- Compare p-adic valuations (factorization p)!
  have hP_fact : (Nat.card (P : Subgroup G)).factorization p = (Nat.card G).factorization p := by
    have h := P.card_eq_multiplicity
    rw [h, Nat.Prime.factorization_pow hp.out]
    simp
  have hG_ne : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hW_ne : Nat.card W ≠ 0 := Nat.card_pos.ne'
  have hStabG_ne : Nat.card (MulAction.stabilizer G w) ≠ 0 := Nat.card_pos.ne'
  let _ : Nonempty (MulAction.orbit (P : Subgroup G) w) := ⟨⟨w, MulAction.mem_orbit_self w⟩⟩
  have hOrbP_ne : Nat.card (MulAction.orbit (P : Subgroup G) w) ≠ 0 := Nat.card_pos.ne'
  have hStabP_ne : Nat.card (MulAction.stabilizer (P : Subgroup G) w) ≠ 0 := Nat.card_pos.ne'
  -- |stab_P(w)| divides |stab_G(w)|
  have hstab_dvd : Nat.card (MulAction.stabilizer (P : Subgroup G) w) ∣
      Nat.card (MulAction.stabilizer G w) := by
    let f : MulAction.stabilizer (P : Subgroup G) w →* MulAction.stabilizer G w :=
      { toFun := fun ⟨⟨g, _⟩, hg⟩ => ⟨g, hg⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hfinj : Function.Injective f := by
      rintro ⟨⟨g₁, _⟩, _⟩ ⟨⟨g₂, _⟩, _⟩ h
      have : g₁ = g₂ := congrArg Subtype.val h
      subst this; rfl
    have hcard_range : Nat.card f.range = Nat.card (MulAction.stabilizer (P : Subgroup G) w) :=
      Nat.card_congr (Equiv.ofBijective (fun x => (⟨f x, ⟨x, rfl⟩⟩ : f.range))
        ⟨fun x y h => hfinj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩).symm
    rw [← hcard_range]
    exact Subgroup.card_subgroup_dvd_card f.range
  have hstab_le : (Nat.card (MulAction.stabilizer (P : Subgroup G) w)).factorization p ≤
      (Nat.card (MulAction.stabilizer G w)).factorization p :=
    (Nat.factorization_le_iff_dvd hStabP_ne hStabG_ne).mpr hstab_dvd p
  have hG_val : (Nat.card G).factorization p =
      n + (Nat.card (MulAction.stabilizer G w)).factorization p := by
    rw [hG_card, Nat.factorization_mul hW_ne hStabG_ne, Finsupp.add_apply, hn,
      Nat.Prime.factorization_pow hp.out, Finsupp.single_eq_same]
  have hP_val : (Nat.card (P : Subgroup G)).factorization p =
      (Nat.card (MulAction.orbit (P : Subgroup G) w)).factorization p +
        (Nat.card (MulAction.stabilizer (P : Subgroup G) w)).factorization p := by
    rw [hP_card, Nat.factorization_mul hOrbP_ne hStabP_ne, Finsupp.add_apply]
  have horb_val_ge : n ≤ (Nat.card (MulAction.orbit (P : Subgroup G) w)).factorization p := by
    omega
  have hp_pow_dvd : p ^ n ∣ Nat.card (MulAction.orbit (P : Subgroup G) w) :=
    (Nat.Prime.pow_dvd_iff_le_factorization hp.out hOrbP_ne).mpr horb_val_ge
  have horb_ge : Nat.card W ≤ Nat.card (MulAction.orbit (P : Subgroup G) w) := by
    rw [hn]
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hOrbP_ne) hp_pow_dvd
  have horb_le : Nat.card (MulAction.orbit (P : Subgroup G) w) ≤ Nat.card W := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_le _
  have horb_eq : MulAction.orbit (P : Subgroup G) w = Set.univ := by
    have hcard_eq : Fintype.card (MulAction.orbit (P : Subgroup G) w) = Fintype.card W := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact le_antisymm horb_le horb_ge
    ext x
    simp only [Set.mem_univ, iff_true]
    have hsub : (MulAction.orbit (P : Subgroup G) w).toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [Set.toFinset_card] using hcard_eq)
    have : x ∈ (MulAction.orbit (P : Subgroup G) w).toFinset := by rw [hsub]; exact Finset.mem_univ x
    exact Set.mem_toFinset.mp this
  refine ⟨fun x y => ?_⟩
  have hx : x ∈ MulAction.orbit (P : Subgroup G) w := by rw [horb_eq]; trivial
  have hy : y ∈ MulAction.orbit (P : Subgroup G) w := by rw [horb_eq]; trivial
  obtain ⟨g₁, rfl⟩ := hx
  obtain ⟨g₂, rfl⟩ := hy
  refine ⟨g₂ * g₁⁻¹, ?_⟩
  rw [mul_smul, inv_smul_smul]

theorem solution : type_of% @OMA.S_arxiv_2405_19506.main := by
  intro p hp W _ _ G
  refine ⟨?_, fun hcard htrans P => sylow_transitive p W G hcard htrans P⟩
  constructor
  · rintro ⟨H, hP, hHtrans⟩
    classical
    let _ : Fintype W := Fintype.ofFinite W
    let _ : Fintype G := Fintype.ofFinite G
    let _ : Fintype H := Fintype.ofFinite H
    obtain ⟨w⟩ := ‹Nonempty W›
    have hGtrans : MulAction.IsPretransitive G W := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨h, hh⟩ := hHtrans.exists_smul_eq x y
      exact ⟨h.1, hh⟩
    have horb : Nat.card (MulAction.orbit H w) = Nat.card W := by
      rw [MulAction.orbit_eq_univ H w, Nat.card_coe_set_eq, Set.ncard_univ]
    have hdvd : Nat.card W ∣ Nat.card H := by
      have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H w
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        horb] at h
      exact ⟨_, h.symm⟩
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hP
    rw [hm] at hdvd
    obtain ⟨n, _, hn⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
    exact ⟨⟨n, hn⟩, hGtrans⟩
  · rintro ⟨hcard, htrans⟩
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
    exact ⟨(P : Subgroup G), P.isPGroup', sylow_transitive p W G hcard htrans P⟩

end OMA.P_arxiv_2405_19506

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_19506.main :=
  OMA.P_arxiv_2405_19506.solution
