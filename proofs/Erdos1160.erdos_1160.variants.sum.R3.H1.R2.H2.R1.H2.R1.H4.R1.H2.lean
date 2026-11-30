import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Perm.Sign

/-!
Credit: @zuzztrugga

No finite nonabelian simple group has order strictly between `60` and `168`
that is divisible by `4`.
All `26` candidate orders fall to prime-power center triviality, Sylow counting
combined with embedding into `alternatingGroup (S ⧸ N)` (`2 * |S| ∣ index!`),
simplicity of `A_6` (for `120`), prime-order element counting (for `132`),
and Sylow `3`-subgroup intersection (for `144`).
-/

namespace OMA.NoSimpleBetween60And168

private lemma coset_action_to_alternating {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {H : Subgroup S} [Fintype (S ⧸ H)] [DecidableEq (S ⧸ H)]
    (hH : H ≠ ⊤) :
    ∃ φ : S →* alternatingGroup (S ⧸ H), Function.Injective φ := by
  classical
  let f : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hker_le : f.ker ≤ H := by
    intro g hg
    have hact : g • (QuotientGroup.mk (1 : S) : S ⧸ H) = QuotientGroup.mk (1 : S) := by
      simpa [f] using Equiv.Perm.congr_fun hg (QuotientGroup.mk (1 : S) : S ⧸ H)
    have heq : (QuotientGroup.mk (g * 1) : S ⧸ H) = QuotientGroup.mk (1 : S) := hact
    rw [mul_one, QuotientGroup.eq] at heq
    simpa using H.inv_mem heq
  have hker_ne : f.ker ≠ ⊤ := fun htop => hH (top_unique (htop ▸ hker_le))
  have hker_bot : f.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker inferInstance).resolve_right hker_ne
  have hinj : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp hker_bot
  let ψ : S →* ℤˣ := Equiv.Perm.sign.comp f
  have hψ_top : ψ.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance with hbot | htop
    · have hψinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
      exact False.elim (hnc ⟨⟨fun a b => hψinj (by rw [map_mul, map_mul, mul_comm])⟩⟩)
    · exact htop
  have hmem : ∀ g : S, f g ∈ alternatingGroup (S ⧸ H) := by
    intro g
    rw [Equiv.Perm.mem_alternatingGroup]
    have hg : g ∈ ψ.ker := hψ_top ▸ Subgroup.mem_top g
    exact hg
  refine ⟨f.codRestrict (alternatingGroup (S ⧸ H)) hmem, ?_⟩
  intro a b hab
  exact hinj (congrArg Subtype.val hab)

private lemma two_mul_card_dvd_index_factorial {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {H : Subgroup S} (hH : H ≠ ⊤) :
    2 * Nat.card S ∣ H.index.factorial := by
  classical
  let : Fintype (S ⧸ H) := Fintype.ofFinite (S ⧸ H)
  obtain ⟨φ, hinj⟩ := coset_action_to_alternating hnc hH
  have hcard_range : Nat.card φ.range = Nat.card S :=
    Nat.card_congr (Equiv.ofInjective φ hinj).symm
  have hdvd : Nat.card S ∣ Nat.card (alternatingGroup (S ⧸ H)) :=
    hcard_range ▸ Subgroup.card_subgroup_dvd_card φ.range
  have hidx_gt : 1 < H.index := by
    have hpos : 0 < H.index := Nat.pos_of_ne_zero (H.index_ne_zero_of_finite)
    have hne1 : H.index ≠ 1 := fun h1 => hH (Subgroup.index_eq_one.mp h1)
    omega
  have : Nontrivial (S ⧸ H) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rwa [← Subgroup.index_eq_card])
  have h2alt : 2 * Nat.card (alternatingGroup (S ⧸ H)) = H.index.factorial := by
    rw [two_mul_nat_card_alternatingGroup, Nat.card_perm, ← Subgroup.index_eq_card]
  rw [← h2alt]
  exact mul_dvd_mul_left 2 hdvd

private lemma not_simple_of_prime_pow {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {p k : ℕ} [Fact p.Prime] (hcard : Nat.card S = p ^ k) :
    False := by
  have hpg : IsPGroup p S := IsPGroup.of_card hcard
  have : Nontrivial S := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    exact hnc ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
  have hZnt : Nontrivial (Subgroup.center S) := hpg.center_nontrivial
  rcases (inferInstance : (Subgroup.center S).Normal).eq_bot_or_eq_top with hbot | htop
  · obtain ⟨⟨x, hx⟩, hne⟩ := exists_ne (1 : Subgroup.center S)
    have hx1 : x = 1 := by
      have : x ∈ (⊥ : Subgroup S) := hbot ▸ hx
      exact Subgroup.mem_bot.mp this
    exact hne (Subtype.ext hx1)
  · exact hnc ⟨⟨fun a b =>
      Subgroup.mem_center_iff.mp (htop ▸ Subgroup.mem_top b) a⟩⟩

private lemma sylow_card_of_mul {S : Type} [Group S] [Finite S]
    {p a m : ℕ} [hp : Fact p.Prime] (hcard : Nat.card S = p ^ a * m) (hm0 : m ≠ 0)
    (hndvd : ¬ p ∣ m) (P : Sylow p S) : Nat.card P = p ^ a := by
  rw [P.card_eq_multiplicity, hcard,
    Nat.factorization_mul (pow_ne_zero a hp.out.ne_zero) hm0]
  simp [Nat.Prime.factorization_pow hp.out, Nat.factorization_eq_zero_of_not_dvd hndvd]

private lemma sylow_count_spec {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {n p a m : ℕ} [hp : Fact p.Prime]
    (hcard : Nat.card S = n) (hnm : n = p ^ a * m) (ha : 0 < a) (hm : 1 < m)
    (hndvd : ¬ p ∣ m) :
    let k := Nat.card (Sylow p S)
    1 < k ∧ k ≤ m ∧ k ∣ m ∧ k % p = 1 ∧ 2 * n ∣ k.factorial := by
  classical
  have hm0 : m ≠ 0 := by omega
  let P : Sylow p S := default
  have hPcard : Nat.card P = p ^ a := sylow_card_of_mul (hcard.trans hnm) hm0 hndvd P
  have hPgt1 : 1 < Nat.card P := by
    rw [hPcard]
    exact one_lt_pow₀ hp.out.one_lt (by omega)
  have hPltn : Nat.card P < n := by
    rw [hPcard, hnm]
    exact lt_mul_of_one_lt_right (pow_pos hp.out.pos a) hm
  let NP : Subgroup S := Subgroup.normalizer (P.toSubgroup : Set S)
  have hNP_ne : NP ≠ ⊤ := by
    intro htop
    have hPnorm : P.toSubgroup.Normal := ⟨fun x hx g => by
      have hg : g ∈ NP := htop ▸ Subgroup.mem_top g
      exact (Subgroup.mem_normalizer_iff.mp hg x).mp hx⟩
    rcases hPnorm.eq_bot_or_eq_top with hbot | hptop
    · have : Nat.card P.toSubgroup = 1 := by rw [hbot]; exact Nat.card_unique
      omega
    · have : Nat.card P.toSubgroup = n := by rw [hptop, Subgroup.card_top, hcard]
      omega
  have hk_idx : Nat.card (Sylow p S) = NP.index := Sylow.card_eq_index_normalizer P
  have hk_gt1 : 1 < Nat.card (Sylow p S) := by
    rw [hk_idx]
    have hpos : 0 < NP.index := Nat.pos_of_ne_zero NP.index_ne_zero_of_finite
    have hne1 : NP.index ≠ 1 := fun h1 => hNP_ne (Subgroup.index_eq_one.mp h1)
    omega
  have hk_dvd : Nat.card (Sylow p S) ∣ m := by
    rw [hk_idx]
    have hle : P.toSubgroup ≤ NP := Subgroup.le_normalizer
    have hpdvd : p ^ a ∣ Nat.card NP := hPcard ▸ Subgroup.card_dvd_of_le hle
    obtain ⟨q, hq⟩ := hpdvd
    refine ⟨q, ?_⟩
    have hmul : Nat.card NP * NP.index = p ^ a * m := by
      rw [NP.card_mul_index, hcard, hnm]
    have h1 : p ^ a * m = p ^ a * (NP.index * q) := by
      rw [← hmul, hq]; ring
    exact mul_left_cancel₀ (pow_ne_zero a hp.out.ne_zero) h1
  have hk_le : Nat.card (Sylow p S) ≤ m := Nat.le_of_dvd (by omega) hk_dvd
  have hk_mod : Nat.card (Sylow p S) % p = 1 := by
    have hmod := card_sylow_modEq_one p S
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp.out.one_lt] at hmod
    exact hmod
  have hk_fac : 2 * n ∣ (Nat.card (Sylow p S)).factorial := by
    rw [hk_idx, ← hcard]
    exact two_mul_card_dvd_index_factorial hnc hNP_ne
  exact ⟨hk_gt1, hk_le, hk_dvd, hk_mod, hk_fac⟩

private lemma kill_by_sylow {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) {n : ℕ} (hcard : Nat.card S = n)
    (p a m : ℕ) [Fact p.Prime] (hnm : n = p ^ a * m) (ha : 0 < a) (hm : 1 < m)
    (hndvd : ¬ p ∣ m)
    (hno : ∀ k ≤ m, 1 < k → k ∣ m → k % p = 1 → ¬ (2 * n ∣ k.factorial)) : False := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := sylow_count_spec hnc hcard hnm ha hm hndvd
  exact hno _ h2 h1 h3 h4 h5

private lemma card_order_eq_prime_ge {S : Type} [Group S] [Fintype S] [DecidableEq S]
    (p : ℕ) [hp : Fact p.Prime] (hPcard : ∀ P : Sylow p S, Nat.card P = p) :
    Nat.card (Sylow p S) * (p - 1) ≤ (Finset.univ.filter (fun x : S => orderOf x = p)).card := by
  classical
  let : Fintype (Sylow p S) := Fintype.ofFinite (Sylow p S)
  let f : Sylow p S → Finset S := fun P => (P.toSubgroup : Set S).toFinset.erase 1
  have hsub : (Finset.univ.biUnion f) ⊆ Finset.univ.filter (fun x : S => orderOf x = p) := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨P, _, hxP⟩ := hx
    rw [Finset.mem_erase, Set.mem_toFinset] at hxP
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ x, ?_⟩
    have hdvd : orderOf x ∣ p := by
      have h1 : orderOf (⟨x, hxP.2⟩ : P.toSubgroup) ∣ Nat.card P.toSubgroup :=
        orderOf_dvd_natCard (⟨x, hxP.2⟩ : P.toSubgroup)
      rw [← Subgroup.orderOf_coe, hPcard P] at h1
      exact h1
    rcases (Nat.dvd_prime hp.out).mp hdvd with h1 | hp'
    · exact absurd (orderOf_eq_one_iff.mp h1) hxP.1
    · exact hp'
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Sylow p S)) : Set (Sylow p S)) f := by
    intro P _ Q _ hPQ
    change Disjoint (f P) (f Q)
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    rw [Finset.mem_erase, Set.mem_toFinset] at hxP hxQ
    have hinf_le : P.toSubgroup ⊓ Q.toSubgroup ≤ P.toSubgroup := inf_le_left
    have hinf_dvd : Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) ∣ p := by
      have h1 := Subgroup.card_dvd_of_le hinf_le
      rwa [hPcard P] at h1
    rcases (Nat.dvd_prime hp.out).mp hinf_dvd with h1 | hp'
    · have : Subsingleton (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S) :=
        Finite.card_le_one_iff_subsingleton.mp (le_of_eq h1)
      have hx1 : (⟨x, ⟨hxP.2, hxQ.2⟩⟩ : (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S)) = 1 :=
        Subsingleton.elim _ _
      exact hxP.1 (congrArg Subtype.val hx1)
    · have hPe : P.toSubgroup ⊓ Q.toSubgroup = P.toSubgroup :=
        Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hPcard P, hp'])
      have hQe : P.toSubgroup ⊓ Q.toSubgroup = Q.toSubgroup :=
        Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hPcard Q, hp'])
      exact hPQ (Sylow.ext (hPe.symm.trans hQe))
  have hcard_f : ∀ P : Sylow p S, (f P).card = p - 1 := by
    intro P
    have h1mem : (1 : S) ∈ (P.toSubgroup : Set S).toFinset :=
      Set.mem_toFinset.mpr P.toSubgroup.one_mem
    rw [Finset.card_erase_of_mem h1mem]
    have hset : (P.toSubgroup : Set S).toFinset.card = Nat.card P := by
      rw [Nat.card_eq_fintype_card, Set.toFinset_card]
      rfl
    rw [hset, hPcard P]
  calc Nat.card (Sylow p S) * (p - 1)
      = (Finset.univ : Finset (Sylow p S)).card * (p - 1) := by
        rw [Nat.card_eq_fintype_card]; rfl
    _ = ∑ P ∈ (Finset.univ : Finset (Sylow p S)), (f P).card := by
        rw [Finset.sum_congr rfl fun P _ => hcard_f P, Finset.sum_const, smul_eq_mul]
    _ = (Finset.univ.biUnion f).card := (Finset.card_biUnion (fun P hP Q hQ hne => hdisj hP hQ hne)).symm
    _ ≤ (Finset.univ.filter (fun x : S => orderOf x = p)).card := Finset.card_le_card hsub

private lemma case_120 {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 120) : False := by
  have hdec6 : ∀ k ≤ 24, 1 < k → k ∣ 24 → k % 5 = 1 → k ≠ 6 → False := by decide
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨h1, h2, h3, h4, _⟩ :=
    sylow_count_spec hnc hcard (by norm_num : 120 = 5 ^ 1 * 24) (by omega) (by omega) (by decide)
  have hk6 : Nat.card (Sylow 5 S) = 6 := by
    by_contra hne
    exact hdec6 _ h2 h1 h3 h4 hne
  let P : Sylow 5 S := default
  let NP : Subgroup S := Subgroup.normalizer (P.toSubgroup : Set S)
  have hidx6 : NP.index = 6 := (Sylow.card_eq_index_normalizer P).symm.trans hk6
  have hNP_ne : NP ≠ ⊤ := fun htop => by
    have := Subgroup.index_eq_one.mpr htop
    omega
  let : Fintype (S ⧸ NP) := Fintype.ofFinite (S ⧸ NP)
  obtain ⟨φ, hinj⟩ := coset_action_to_alternating hnc hNP_ne
  have hcard_q : Nat.card (S ⧸ NP) = 6 := by
    rw [← Subgroup.index_eq_card, hidx6]
  have : IsSimpleGroup (alternatingGroup (S ⧸ NP)) :=
    alternatingGroup.isSimpleGroup (by omega)
  have : Nontrivial (S ⧸ NP) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hcard_A : Nat.card (alternatingGroup (S ⧸ NP)) = 360 := by
    have h2 := two_mul_nat_card_alternatingGroup (α := S ⧸ NP)
    rw [Nat.card_perm, hcard_q] at h2
    have hfac6 : Nat.factorial 6 = 720 := by decide
    omega
  let H : Subgroup (alternatingGroup (S ⧸ NP)) := φ.range
  have hHcard : Nat.card H = 120 := by
    rw [← hcard]
    exact Nat.card_congr (Equiv.ofInjective φ hinj).symm
  have hHidx : H.index = 3 := by
    have hmul := H.card_mul_index
    rw [hHcard, hcard_A] at hmul
    omega
  have hHne : H ≠ ⊤ := fun htop => by
    have := Subgroup.index_eq_one.mpr htop
    omega
  let ψ : alternatingGroup (S ⧸ NP) →* Equiv.Perm (alternatingGroup (S ⧸ NP) ⧸ H) :=
    MulAction.toPermHom _ _
  have hker_le : ψ.ker ≤ H := by
    intro g hg
    have hact : g • (QuotientGroup.mk (1 : alternatingGroup (S ⧸ NP)) :
        alternatingGroup (S ⧸ NP) ⧸ H) = QuotientGroup.mk 1 := by
      simpa [ψ] using Equiv.Perm.congr_fun hg (QuotientGroup.mk 1)
    have heq : (QuotientGroup.mk (g * 1) : alternatingGroup (S ⧸ NP) ⧸ H) =
        QuotientGroup.mk 1 := hact
    rw [mul_one, QuotientGroup.eq] at heq
    simpa using H.inv_mem heq
  have hker_bot : ψ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance).resolve_right
      (fun htop => hHne (top_unique (htop ▸ hker_le)))
  have hψinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hker_bot
  have hA_dvd : Nat.card (alternatingGroup (S ⧸ NP)) ∣
      Nat.card (Equiv.Perm (alternatingGroup (S ⧸ NP) ⧸ H)) := by
    have hcr : Nat.card ψ.range = Nat.card (alternatingGroup (S ⧸ NP)) :=
      Nat.card_congr (Equiv.ofInjective ψ hψinj).symm
    exact hcr ▸ Subgroup.card_subgroup_dvd_card ψ.range
  rw [Nat.card_perm, ← Subgroup.index_eq_card, hHidx, hcard_A] at hA_dvd
  have : ¬ (360 ∣ Nat.factorial 3) := by decide
  exact this hA_dvd

private lemma case_132 {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 132) : False := by
  have hdec12 : ∀ k ≤ 12, 1 < k → k ∣ 12 → k % 11 = 1 → k ≠ 12 → False := by decide
  have hdec44 : ∀ k ∈ Finset.range 45, 1 < k → k ∣ 44 → k % 3 = 1 → k = 22 ∨ k = 4 := by decide
  classical
  let : Fintype S := Fintype.ofFinite S
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨h11_1, h11_2, h11_3, h11_4, _⟩ :=
    sylow_count_spec hnc hcard (by norm_num : 132 = 11 ^ 1 * 12) (by omega) (by omega) (by decide)
  have hn11 : Nat.card (Sylow 11 S) = 12 := by
    by_contra hne
    exact hdec12 _ h11_2 h11_1 h11_3 h11_4 hne
  obtain ⟨h3_1, h3_2, h3_3, h3_4, h3_5⟩ :=
    sylow_count_spec hnc hcard (by norm_num : 132 = 3 ^ 1 * 44) (by omega) (by omega) (by decide)
  have hn3 : Nat.card (Sylow 3 S) = 22 := by
    by_contra hne
    have h4_or_22 : Nat.card (Sylow 3 S) = 4 :=
      (hdec44 _ (Finset.mem_range.mpr (by omega)) h3_1 h3_3 h3_4).resolve_left hne
    rw [h4_or_22] at h3_5
    exact (by decide : ¬ (2 * 132 ∣ Nat.factorial 4)) h3_5
  have hP11 : ∀ P : Sylow 11 S, Nat.card P = 11 := fun P => by
    simpa using sylow_card_of_mul (hcard.trans (by norm_num : 132 = 11 ^ 1 * 12))
      (by norm_num) (by decide) P
  have hP3 : ∀ P : Sylow 3 S, Nat.card P = 3 := fun P => by
    simpa using sylow_card_of_mul (hcard.trans (by norm_num : 132 = 3 ^ 1 * 44))
      (by norm_num) (by decide) P
  let A : Finset S := Finset.univ.filter (fun x : S => orderOf x = 11)
  let B : Finset S := Finset.univ.filter (fun x : S => orderOf x = 3)
  have hA : 120 ≤ A.card := by
    have := card_order_eq_prime_ge (S := S) 11 hP11
    rw [hn11] at this
    omega
  have hB : 44 ≤ B.card := by
    have := card_order_eq_prime_ge (S := S) 3 hP3
    rw [hn3] at this
    omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.mem_filter] at hxA hxB
    omega
  have hle : (A ∪ B).card ≤ Fintype.card S := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, ← Nat.card_eq_fintype_card, hcard] at hle
  omega

private lemma case_144 {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (hcard : Nat.card S = 144) : False := by
  have hdec16 : ∀ k ∈ Finset.range 17, 1 < k → k ∣ 16 → k % 3 = 1 → k = 16 ∨ k = 4 := by decide
  have hdec4 : ∀ k ≤ 4, ¬ (2 * 144 ∣ Nat.factorial k) := by decide
  classical
  let : Fintype S := Fintype.ofFinite S
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨h3_1, h3_2, h3_3, h3_4, h3_5⟩ :=
    sylow_count_spec hnc hcard (by norm_num : 144 = 3 ^ 2 * 16) (by omega) (by omega) (by decide)
  have hn3 : Nat.card (Sylow 3 S) = 16 := by
    by_contra hne
    have h4 : Nat.card (Sylow 3 S) = 4 :=
      (hdec16 _ (Finset.mem_range.mpr (by omega)) h3_1 h3_3 h3_4).resolve_left hne
    rw [h4] at h3_5
    exact (by decide : ¬ (2 * 144 ∣ Nat.factorial 4)) h3_5
  have hP3 : ∀ P : Sylow 3 S, Nat.card P = 9 := fun P => by
    simpa using sylow_card_of_mul (hcard.trans (by norm_num : 144 = 3 ^ 2 * 16))
      (by norm_num) (by decide) P
  have hP2 : ∀ Q : Sylow 2 S, Nat.card Q = 16 := fun Q => by
    simpa using sylow_card_of_mul (hcard.trans (by norm_num : 144 = 2 ^ 4 * 9))
      (by norm_num) (by decide) Q
  by_cases hinter : ∀ P Q : Sylow 3 S, P ≠ Q → P.toSubgroup ⊓ Q.toSubgroup = ⊥
  · -- All Sylow 3-subgroups intersect trivially: 16 * 8 = 128 elements of 3-power order > 1
    let : Fintype (Sylow 3 S) := Fintype.ofFinite (Sylow 3 S)
    let f : Sylow 3 S → Finset S := fun P => (P.toSubgroup : Set S).toFinset.erase 1
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Sylow 3 S)) : Set (Sylow 3 S)) f := by
      intro P _ Q _ hPQ
      change Disjoint (f P) (f Q)
      rw [Finset.disjoint_left]
      intro x hxP hxQ
      rw [Finset.mem_erase, Set.mem_toFinset] at hxP hxQ
      have hxinf : x ∈ P.toSubgroup ⊓ Q.toSubgroup := ⟨hxP.2, hxQ.2⟩
      rw [hinter P Q hPQ, Subgroup.mem_bot] at hxinf
      exact hxP.1 hxinf
    have hcard_f : ∀ P : Sylow 3 S, (f P).card = 8 := by
      intro P
      have h1mem : (1 : S) ∈ (P.toSubgroup : Set S).toFinset :=
        Set.mem_toFinset.mpr P.toSubgroup.one_mem
      rw [Finset.card_erase_of_mem h1mem]
      have hset : (P.toSubgroup : Set S).toFinset.card = Nat.card P := by
        rw [Nat.card_eq_fintype_card, Set.toFinset_card]; rfl
      rw [hset, hP3 P]
    let U : Finset S := Finset.univ.biUnion f
    have hUcard : U.card = 128 := by
      rw [Finset.card_biUnion (fun P hP Q hQ hne => hdisj hP hQ hne),
        Finset.sum_congr rfl fun P _ => hcard_f P, Finset.sum_const, smul_eq_mul]
      have h16 : (Finset.univ : Finset (Sylow 3 S)).card = 16 := by
        rw [← hn3, Nat.card_eq_fintype_card]; rfl
      rw [h16]
    obtain ⟨h2_1, _, _, _, _⟩ :=
      sylow_count_spec hnc hcard (by norm_num : 144 = 2 ^ 4 * 9) (by omega) (by omega) (by decide)
    have : Nontrivial (Sylow 2 S) := Finite.one_lt_card_iff_nontrivial.mp h2_1
    obtain ⟨Q1, Q2, hQne⟩ := exists_pair_ne (Sylow 2 S)
    let V : Finset S := (Q1.toSubgroup : Set S).toFinset ∪ (Q2.toSubgroup : Set S).toFinset
    have hVcard : 17 ≤ V.card := by
      have hQ1c : (Q1.toSubgroup : Set S).toFinset.card = 16 := by
        have : (Q1.toSubgroup : Set S).toFinset.card = Nat.card Q1 := by
          rw [Nat.card_eq_fintype_card, Set.toFinset_card]; rfl
        rw [this, hP2 Q1]
      have hnot_sub : ¬ (Q2.toSubgroup : Set S).toFinset ⊆ (Q1.toSubgroup : Set S).toFinset := by
        intro hsub
        have hle : Q2.toSubgroup ≤ Q1.toSubgroup := fun x hx =>
          Set.mem_toFinset.mp (hsub (Set.mem_toFinset.mpr hx))
        have heq : Q2.toSubgroup = Q1.toSubgroup :=
          Subgroup.eq_of_le_of_card_ge hle (by rw [hP2 Q1, hP2 Q2])
        exact hQne (Sylow.ext heq.symm)
      obtain ⟨y, hy2, hy1⟩ := Finset.not_subset.mp hnot_sub
      have hsub1 : insert y (Q1.toSubgroup : Set S).toFinset ⊆ V := by
        intro z hz
        rw [Finset.mem_insert] at hz
        rcases hz with rfl | hz
        · exact Finset.mem_union_right _ hy2
        · exact Finset.mem_union_left _ hz
      have hcard_ins : (insert y (Q1.toSubgroup : Set S).toFinset).card = 17 := by
        rw [Finset.card_insert_of_notMem hy1, hQ1c]
      exact hcard_ins ▸ Finset.card_le_card hsub1
    have hUV : Disjoint U V := by
      rw [Finset.disjoint_left]
      intro x hxU hxV
      rw [Finset.mem_biUnion] at hxU
      obtain ⟨P, _, hxP⟩ := hxU
      rw [Finset.mem_erase, Set.mem_toFinset] at hxP
      have hord9 : orderOf x ∣ 9 := by
        have h1 : orderOf (⟨x, hxP.2⟩ : P.toSubgroup) ∣ Nat.card P.toSubgroup :=
          orderOf_dvd_natCard (⟨x, hxP.2⟩ : P.toSubgroup)
        rw [← Subgroup.orderOf_coe, hP3 P] at h1
        exact h1
      have hord16 : orderOf x ∣ 16 := by
        rw [Finset.mem_union, Set.mem_toFinset, Set.mem_toFinset] at hxV
        rcases hxV with hx1 | hx2
        · have h1 : orderOf (⟨x, hx1⟩ : Q1.toSubgroup) ∣ Nat.card Q1.toSubgroup :=
            orderOf_dvd_natCard (⟨x, hx1⟩ : Q1.toSubgroup)
          rw [← Subgroup.orderOf_coe, hP2 Q1] at h1
          exact h1
        · have h1 : orderOf (⟨x, hx2⟩ : Q2.toSubgroup) ∣ Nat.card Q2.toSubgroup :=
            orderOf_dvd_natCard (⟨x, hx2⟩ : Q2.toSubgroup)
          rw [← Subgroup.orderOf_coe, hP2 Q2] at h1
          exact h1
      have hord1 : orderOf x = 1 := by
        have hgcd : orderOf x ∣ Nat.gcd 9 16 := Nat.dvd_gcd hord9 hord16
        have : Nat.gcd 9 16 = 1 := by decide
        rw [this] at hgcd
        exact Nat.dvd_one.mp hgcd
      exact hxP.1 (orderOf_eq_one_iff.mp hord1)
    have hle : (U ∪ V).card ≤ Fintype.card S := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hUV, hUcard, ← Nat.card_eq_fintype_card, hcard] at hle
    omega
  · -- Two distinct Sylow 3-subgroups intersect nontrivially in D of order 3
    push Not at hinter
    obtain ⟨P, Q, hPQ, hDne⟩ := hinter
    let D : Subgroup S := P.toSubgroup ⊓ Q.toSubgroup
    have hPcomm_inst : IsMulCommutative P.toSubgroup :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (by rw [hP3 P]; norm_num)
    have hPcomm : ∀ a b : P.toSubgroup, a * b = b * a := hPcomm_inst.is_comm.comm
    have hQcomm_inst : IsMulCommutative Q.toSubgroup :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (by rw [hP3 Q]; norm_num)
    have hQcomm : ∀ a b : Q.toSubgroup, a * b = b * a := hQcomm_inst.is_comm.comm
    let N : Subgroup S := Subgroup.normalizer (D : Set S)
    have hPleN : P.toSubgroup ≤ N := by
      intro g hg
      rw [Subgroup.mem_normalizer_iff]
      intro x
      constructor
      · intro hx
        have hcomm : g * x = x * g := congrArg Subtype.val (hPcomm ⟨g, hg⟩ ⟨x, hx.1⟩)
        have heq : g * x * g⁻¹ = x := by rw [hcomm, mul_inv_cancel_right]
        rwa [heq]
      · intro hx
        have hcomm : g * x = x * g := by
          have hg1 : g⁻¹ ∈ P.toSubgroup := P.toSubgroup.inv_mem hg
          have h1 : g⁻¹ * (g * x * g⁻¹) = (g * x * g⁻¹) * g⁻¹ :=
            congrArg Subtype.val (hPcomm ⟨g⁻¹, hg1⟩ ⟨g * x * g⁻¹, hx.1⟩)
          have hxP : x ∈ P.toSubgroup := by
            have := P.toSubgroup.mul_mem (P.toSubgroup.mul_mem hg1 hx.1) hg
            simpa [mul_assoc] using this
          exact congrArg Subtype.val (hPcomm ⟨g, hg⟩ ⟨x, hxP⟩)
        have heq : g * x * g⁻¹ = x := by rw [hcomm, mul_inv_cancel_right]
        rwa [heq] at hx
    have hQleN : Q.toSubgroup ≤ N := by
      intro g hg
      rw [Subgroup.mem_normalizer_iff]
      intro x
      constructor
      · intro hx
        have hcomm : g * x = x * g := congrArg Subtype.val (hQcomm ⟨g, hg⟩ ⟨x, hx.2⟩)
        have heq : g * x * g⁻¹ = x := by rw [hcomm, mul_inv_cancel_right]
        rwa [heq]
      · intro hx
        have hg1 : g⁻¹ ∈ Q.toSubgroup := Q.toSubgroup.inv_mem hg
        have hxQ : x ∈ Q.toSubgroup := by
          have := Q.toSubgroup.mul_mem (Q.toSubgroup.mul_mem hg1 hx.2) hg
          simpa [mul_assoc] using this
        have hcomm : g * x = x * g := congrArg Subtype.val (hQcomm ⟨g, hg⟩ ⟨x, hxQ⟩)
        have heq : g * x * g⁻¹ = x := by rw [hcomm, mul_inv_cancel_right]
        rwa [heq] at hx
    have hN_ne : N ≠ ⊤ := by
      intro htop
      have hDnorm : D.Normal := ⟨fun x hx g => by
        have hg : g ∈ N := htop ▸ Subgroup.mem_top g
        exact (Subgroup.mem_normalizer_iff.mp hg x).mp hx⟩
      rcases hDnorm.eq_bot_or_eq_top with hbot | hdtop
      · exact hDne hbot
      · have hPtop : P.toSubgroup = ⊤ := top_unique (hdtop ▸ (inf_le_left : D ≤ P.toSubgroup))
        have : Nat.card P.toSubgroup = 144 := by rw [hPtop, Subgroup.card_top, hcard]
        have := hP3 P
        omega
    have h9dvdN : 9 ∣ Nat.card N := hP3 P ▸ Subgroup.card_dvd_of_le hPleN
    have hNdvd : Nat.card N ∣ 144 := hcard ▸ Subgroup.card_subgroup_dvd_card N
    have hNlt : Nat.card N < 144 := by
      have hne : Nat.card N ≠ 144 := fun heq => hN_ne (Subgroup.eq_top_of_card_eq N (heq.trans hcard.symm))
      have hle : Nat.card N ≤ 144 := Nat.le_of_dvd (by omega) hNdvd
      omega
    have hNgt9 : 9 < Nat.card N := by
      have hle : 9 ≤ Nat.card N := Nat.le_of_dvd Nat.card_pos h9dvdN
      by_contra hnot
      have hN9 : Nat.card N = 9 := by omega
      have hPN : P.toSubgroup = N := Subgroup.eq_of_le_of_card_ge hPleN (by rw [hN9, hP3 P])
      have hQN : Q.toSubgroup = N := Subgroup.eq_of_le_of_card_ge hQleN (by rw [hN9, hP3 Q])
      exact hPQ (Sylow.ext (hPN.trans hQN.symm))
    have hNne18 : Nat.card N ≠ 18 := by
      intro hN18
      let PN : Subgroup N := P.toSubgroup.subgroupOf N
      let QN : Subgroup N := Q.toSubgroup.subgroupOf N
      have hPNcard : Nat.card PN = 9 := by
        rw [← hP3 P]
        refine Nat.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun y => ⟨⟨y.1, hPleN y.2⟩, y.2⟩
            left_inv := fun x => by ext; rfl
            right_inv := fun y => by ext; rfl }
      have hQNcard : Nat.card QN = 9 := by
        rw [← hP3 Q]
        refine Nat.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun y => ⟨⟨y.1, hQleN y.2⟩, y.2⟩
            left_inv := fun x => by ext; rfl
            right_inv := fun y => by ext; rfl }
      obtain ⟨S1, hS1⟩ := (IsPGroup.of_card (by rw [hPNcard]; norm_num : Nat.card PN = 3 ^ 2)).exists_le_sylow
      obtain ⟨S2, hS2⟩ := (IsPGroup.of_card (by rw [hQNcard]; norm_num : Nat.card QN = 3 ^ 2)).exists_le_sylow
      have hS1card : Nat.card S1 = 9 := by
        simpa using sylow_card_of_mul (hN18.trans (by norm_num : 18 = 3 ^ 2 * 2))
          (by norm_num) (by decide) S1
      have hS2card : Nat.card S2 = 9 := by
        simpa using sylow_card_of_mul (hN18.trans (by norm_num : 18 = 3 ^ 2 * 2))
          (by norm_num) (by decide) S2
      have hPNS1 : PN = S1.toSubgroup := Subgroup.eq_of_le_of_card_ge hS1 (by rw [hS1card, hPNcard])
      have hQNS2 : QN = S2.toSubgroup := Subgroup.eq_of_le_of_card_ge hS2 (by rw [hS2card, hQNcard])
      have hnsyl_mod : Nat.card (Sylow 3 N) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 N
      let NS1 : Subgroup N := Subgroup.normalizer (S1.toSubgroup : Set N)
      have hnsyl_dvd : Nat.card (Sylow 3 N) ∣ 2 := by
        rw [Sylow.card_eq_index_normalizer S1]
        have h9d : 9 ∣ Nat.card NS1 := hS1card ▸ Subgroup.card_dvd_of_le Subgroup.le_normalizer
        obtain ⟨m, hm⟩ := h9d
        refine ⟨m, ?_⟩
        have hmul : Nat.card NS1 * NS1.index = 18 := hN18 ▸ NS1.card_mul_index
        have h1 : 9 * 2 = 9 * (NS1.index * m) := by rw [show 9 * 2 = 18 by norm_num, ← hmul, hm]; ring
        exact mul_left_cancel₀ (by omega : (9 : ℕ) ≠ 0) h1
      have hnsyl_pos : 0 < Nat.card (Sylow 3 N) := Nat.card_pos
      have hnsyl_le : Nat.card (Sylow 3 N) ≤ 2 := Nat.le_of_dvd (by omega) hnsyl_dvd
      have hnsyl_one : Nat.card (Sylow 3 N) = 1 := by
        have hrem : Nat.card (Sylow 3 N) % 3 = 1 := by simpa [Nat.ModEq] using hnsyl_mod
        omega
      have : Subsingleton (Sylow 3 N) :=
        Finite.card_le_one_iff_subsingleton.mp (le_of_eq hnsyl_one)
      have hS12 : S1 = S2 := Subsingleton.elim S1 S2
      have hPNQN : PN = QN := by rw [hPNS1, hQNS2, hS12]
      apply hPQ
      apply Sylow.ext
      ext x
      constructor
      · intro hx
        have : (⟨x, hPleN hx⟩ : N) ∈ PN := hx
        rw [hPNQN] at this
        exact this
      · intro hx
        have : (⟨x, hQleN hx⟩ : N) ∈ QN := hx
        rw [← hPNQN] at this
        exact this
    have hfac := two_mul_card_dvd_index_factorial hnc hN_ne
    rw [hcard] at hfac
    have hmul : Nat.card N * N.index = 144 := hcard ▸ N.card_mul_index
    have hidx_le4 : N.index ≤ 4 := by
      have hN36 : 36 ≤ Nat.card N := by
        obtain ⟨q, hq⟩ := h9dvdN
        have hq_dvd : q ∣ 16 := by
          obtain ⟨r, hr⟩ := hNdvd
          refine ⟨r, ?_⟩
          have : 9 * 16 = 9 * (q * r) := by rw [show 9 * 16 = 144 by norm_num, hr, hq]; ring
          exact mul_left_cancel₀ (by omega : (9 : ℕ) ≠ 0) this
        have hq_ne1 : q ≠ 1 := by omega
        have hq_ne2 : q ≠ 2 := by omega
        have hq_pos : 0 < q := by omega
        have hq_le : q ≤ 16 := Nat.le_of_dvd (by omega) hq_dvd
        have hq_ge4 : 4 ≤ q := by
          by_contra hlt
          have hq3 : q = 3 := by omega
          rw [hq3] at hq_dvd
          exact (by decide : ¬ (3 ∣ 16)) hq_dvd
        omega
      have : 36 * N.index ≤ 144 := by
        calc 36 * N.index ≤ Nat.card N * N.index := Nat.mul_le_mul_right _ hN36
        _ = 144 := hmul
      omega
    exact hdec4 N.index hidx_le4 hfac

end OMA.NoSimpleBetween60And168

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H4_R1.H2 := by
  intro S _ _ _ hnc hdvd4 hgt60 hlt168
  obtain ⟨q, hq⟩ := hdvd4
  have hq_lo : 16 ≤ q := by omega
  have hq_hi : q ≤ 41 := by omega
  have hcard : Nat.card S = 4 * q := hq
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  have : Fact (Nat.Prime 41) := ⟨by decide⟩
  interval_cases q
  · exact OMA.NoSimpleBetween60And168.not_simple_of_prime_pow (p := 2) (k := 6) hnc (by omega)
  · exact OMA.NoSimpleBetween60And168.kill_by_sylow hnc hcard 17 1 4 (by norm_num) (by omega) (by omega) (by decide) (by decide)
  · exact OMA.NoSimpleBetween60And168.kill_by_sylow hnc hcard 3 2 8 (by norm_num) (by omega) (by omega) (by decide) (by decide)
  · exact OMA.NoSimpleBetween60And168.kill_by_sylow hnc hcard 19 1 4 (by norm_num) (by omega) (by omega) (by decide) (by decide)
  · exact OMA.NoSimpleBetween60And168.kill_by_sylow hnc hcard 2 4 5 (by norm_num) (by omega) (by omega) (by decide) (by decide)
  · exact OMA.NoSimpleBetween60And168.kill_by_sylow hnc hcard 7 1 12 (by norm_num) (by omega) (by omega) (by decide) (by decide)
  · exact OMA.NoSimpleBetween60And168.kill_by_sylow hnc hcard 11 1 8 (by norm_num) (by omega) (by omega) (by decide) (by decide)
  · exact OMA.NoSimpleBetween60And168.kill_by_sylow hnc hcard 23 1 4 (by norm_num) (by omega) (by omega) (by decide) (by decide)
  · exact OMA.NoSimpleBetween60And168.kill_by_sylow hnc hcard 2 5 3 (by norm_num) (by omega) (by omega) (by decide) (by decide)
  · exact OMA.NoSimpleBetween60And168.kill_by_sylow hnc hcard 5 2 4 (by norm_num) (by omega) (by omega) (by decide) (by decide)
  · exact OMA.NoSimpleBetween60And168.kill_by_sylow hnc hcard 13 1 8 (by norm_num) (by omega) (by omega) (by decide) (by decide)
  · exact OMA.NoSimpleBetween60And168.kill_by_sylow hnc hcard 3 3 4 (by norm_num) (by omega) (by omega) (by decide) (by decide)
  · exact OMA.NoSimpleBetween60And168.kill_by_sylow hnc hcard 2 4 7 (by norm_num) (by omega) (by omega) (by decide) (by decide)
  · exact OMA.NoSimpleBetween60And168.kill_by_sylow hnc hcard 29 1 4 (by norm_num) (by omega) (by omega) (by decide) (by decide)
  · exact OMA.NoSimpleBetween60And168.case_120 hnc hcard
  · exact OMA.NoSimpleBetween60And168.kill_by_sylow hnc hcard 31 1 4 (by norm_num) (by omega) (by omega) (by decide) (by decide)
  · exact OMA.NoSimpleBetween60And168.not_simple_of_prime_pow (p := 2) (k := 7) hnc (by omega)
  · exact OMA.NoSimpleBetween60And168.case_132 hnc hcard
  · exact OMA.NoSimpleBetween60And168.kill_by_sylow hnc hcard 17 1 8 (by norm_num) (by omega) (by omega) (by decide) (by decide)
  · exact OMA.NoSimpleBetween60And168.kill_by_sylow hnc hcard 7 1 20 (by norm_num) (by omega) (by omega) (by decide) (by decide)
  · exact OMA.NoSimpleBetween60And168.case_144 hnc hcard
  · exact OMA.NoSimpleBetween60And168.kill_by_sylow hnc hcard 37 1 4 (by norm_num) (by omega) (by omega) (by decide) (by decide)
  · exact OMA.NoSimpleBetween60And168.kill_by_sylow hnc hcard 19 1 8 (by norm_num) (by omega) (by omega) (by decide) (by decide)
  · exact OMA.NoSimpleBetween60And168.kill_by_sylow hnc hcard 13 1 12 (by norm_num) (by omega) (by omega) (by decide) (by decide)
  · exact OMA.NoSimpleBetween60And168.kill_by_sylow hnc hcard 2 5 5 (by norm_num) (by omega) (by omega) (by decide) (by decide)
  · exact OMA.NoSimpleBetween60And168.kill_by_sylow hnc hcard 41 1 4 (by norm_num) (by omega) (by omega) (by decide) (by decide)
