import OMAStatements.S_arxiv_2405_19506
import Mathlib

-- Proof of pending statement arxiv-2405.19506 (pull request 142099), verified faithful against
-- Coulembier and Flake, Towards higher Frobenius functors for symmetric tensor categories,
-- Lemma 5.1.3 (clauses (3) and (4) and Sylow transitivity).

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_19506.main := by
  intro p hp W hFin hNe G
  haveI : Fintype W := Fintype.ofFinite W
  haveI : Fintype G := Fintype.ofFinite G
  have hSylow : (∃ n : ℕ, Nat.card W = p ^ n) → MulAction.IsPretransitive G W →
      ∀ P : Sylow p G, MulAction.IsPretransitive (P : Subgroup G) W := by
    rintro ⟨n, hWn⟩ hG P
    obtain ⟨w⟩ := hNe
    haveI : Fintype (P : Subgroup G) := Fintype.ofFinite _
    haveI : Fintype (MulAction.orbit G w) := Fintype.ofFinite _
    haveI : Fintype (MulAction.stabilizer G w) := Fintype.ofFinite _
    haveI : Fintype (MulAction.orbit (P : Subgroup G) w) := Fintype.ofFinite _
    haveI : Fintype (MulAction.stabilizer (P : Subgroup G) w) := Fintype.ofFinite _
    have hW_card : Fintype.card W = p ^ n := by rwa [Nat.card_eq_fintype_card] at hWn
    have horbG : Fintype.card (MulAction.orbit G w) = p ^ n := by
      have huniv : MulAction.orbit G w = Set.univ := MulAction.orbit_eq_univ G w
      rw [← hW_card]
      exact Fintype.card_congr ((Equiv.setCongr huniv).trans (Equiv.Set.univ W))
    have hG_eq : p ^ n * Fintype.card (MulAction.stabilizer G w) = Fintype.card G := by
      rw [← horbG]
      exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group G w
    have hP_eq : Fintype.card (MulAction.orbit (P : Subgroup G) w) *
        Fintype.card (MulAction.stabilizer (P : Subgroup G) w) = Fintype.card (P : Subgroup G) :=
      MulAction.card_orbit_mul_card_stabilizer_eq_card_group (P : Subgroup G) w
    -- Stabilizer of w in P embeds as a subgroup of stabilizer of w in G, so its cardinality divides |G_w|.
    let stabMap : MulAction.stabilizer (P : Subgroup G) w →* MulAction.stabilizer G w :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hstab_inj : Function.Injective stabMap := by
      intro a b hab
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun z : MulAction.stabilizer G w => z.1) hab
    have hstab_dvd : Fintype.card (MulAction.stabilizer (P : Subgroup G) w) ∣
        Fintype.card (MulAction.stabilizer G w) := by
      haveI : Fintype stabMap.range := Fintype.ofFinite _
      have heq : Fintype.card (MulAction.stabilizer (P : Subgroup G) w) =
          Fintype.card (stabMap.range) :=
        Fintype.card_congr (Equiv.ofBijective stabMap.rangeRestrict
          ⟨fun a b h => hstab_inj (congrArg Subtype.val h), stabMap.rangeRestrict_surjective⟩)
      rw [heq, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact Subgroup.card_subgroup_dvd_card stabMap.range
    -- Use p-adic multiplicity: |P| = p^(v_p(|G|)), |G| = p^n * |G_w|, |P_w| | |G_w|.
    have hP_card : Nat.card (P : Subgroup G) = p ^ (Nat.card G).factorization p :=
      P.card_eq_multiplicity
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hP_card
    have hG_pos : 0 < Fintype.card G := Fintype.card_pos
    have hGw_pos : 0 < Fintype.card (MulAction.stabilizer G w) := Fintype.card_pos
    have hPw_pos : 0 < Fintype.card (MulAction.stabilizer (P : Subgroup G) w) := Fintype.card_pos
    have horbP_pos : 0 < Fintype.card (MulAction.orbit (P : Subgroup G) w) := by
      rw [Fintype.card_pos_iff]; exact ⟨⟨w, MulAction.mem_orbit_self w⟩⟩
    have hvG : (Fintype.card G).factorization p = n + (Fintype.card (MulAction.stabilizer G w)).factorization p := by
      rw [← hG_eq, Nat.factorization_mul (pow_ne_zero n hp.out.ne_zero) hGw_pos.ne',
          Finsupp.add_apply, hp.out.factorization_pow, Finsupp.single_eq_same]
    have hvPw_le : (Fintype.card (MulAction.stabilizer (P : Subgroup G) w)).factorization p ≤
        (Fintype.card (MulAction.stabilizer G w)).factorization p :=
      (Nat.factorization_le_iff_dvd hPw_pos.ne' hGw_pos.ne').mpr hstab_dvd p
    have hvP : (Fintype.card (MulAction.orbit (P : Subgroup G) w)).factorization p +
        (Fintype.card (MulAction.stabilizer (P : Subgroup G) w)).factorization p =
        (Fintype.card G).factorization p := by
      have h1 := congrArg (fun m => m.factorization p) hP_eq
      rw [hP_card, Nat.factorization_mul horbP_pos.ne' hPw_pos.ne', Finsupp.add_apply,
          hp.out.factorization_pow, Finsupp.single_eq_same] at h1
      exact h1
    have hvn_le : n ≤ (Fintype.card (MulAction.orbit (P : Subgroup G) w)).factorization p := by omega
    have hpow_dvd : p ^ n ∣ Fintype.card (MulAction.orbit (P : Subgroup G) w) :=
      (hp.out.pow_dvd_iff_le_factorization horbP_pos.ne').mpr hvn_le
    have hle_orb : p ^ n ≤ Fintype.card (MulAction.orbit (P : Subgroup G) w) :=
      Nat.le_of_dvd horbP_pos hpow_dvd
    have horb_le : Fintype.card (MulAction.orbit (P : Subgroup G) w) ≤ Fintype.card W :=
      Fintype.card_subtype_le _
    have horb_eq : Fintype.card (MulAction.orbit (P : Subgroup G) w) = Fintype.card W := by omega
    have hall : ∀ y : W, y ∈ MulAction.orbit (P : Subgroup G) w := by
      have hfin : (Set.toFinset (MulAction.orbit (P : Subgroup G) w)).card = Fintype.card W := by
        simpa [Set.toFinset_card] using horb_eq
      have huniv : Set.toFinset (MulAction.orbit (P : Subgroup G) w) = Finset.univ :=
        Finset.eq_univ_of_card _ hfin
      intro y
      have : y ∈ Set.toFinset (MulAction.orbit (P : Subgroup G) w) := by rw [huniv]; exact Finset.mem_univ y
      exact Set.mem_toFinset.mp this
    refine ⟨fun x y => ?_⟩
    obtain ⟨a, ha⟩ := hall x
    obtain ⟨b, hb⟩ := hall y
    refine ⟨b * a⁻¹, ?_⟩
    change b • (a⁻¹ • x) = y
    have ha' : a • w = x := ha
    have hb' : b • w = y := hb
    rw [← ha', inv_smul_smul, hb']
  refine ⟨?_, hSylow⟩
  constructor
  · rintro ⟨H, hHp, hHtr⟩
    have hGtr : MulAction.IsPretransitive G W := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨h, hh⟩ := hHtr.exists_smul_eq x y
      exact ⟨h.1, hh⟩
    refine ⟨?_, hGtr⟩
    obtain ⟨w⟩ := hNe
    haveI : Fintype H := Fintype.ofFinite H
    haveI : Fintype (MulAction.orbit H w) := Fintype.ofFinite _
    haveI : Fintype (MulAction.stabilizer H w) := Fintype.ofFinite _
    have hH_pow : ∃ k : ℕ, Nat.card H = p ^ k := IsPGroup.iff_card.mp hHp
    obtain ⟨k, hk⟩ := hH_pow
    rw [Nat.card_eq_fintype_card] at hk
    have horbH : Fintype.card (MulAction.orbit H w) = Fintype.card W := by
      have huniv : MulAction.orbit H w = Set.univ := MulAction.orbit_eq_univ H w
      exact Fintype.card_congr ((Equiv.setCongr huniv).trans (Equiv.Set.univ W))
    have hdvd : Fintype.card W ∣ p ^ k := by
      rw [← hk, ← horbH]
      exact ⟨Fintype.card (MulAction.stabilizer H w),
        (MulAction.card_orbit_mul_card_stabilizer_eq_card_group H w).symm⟩
    obtain ⟨n, _, hn⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
    exact ⟨n, by rwa [Nat.card_eq_fintype_card]⟩
  · rintro ⟨hn, hGtr⟩
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
    exact ⟨P, P.isPGroup', hSylow hn hGtr P⟩
