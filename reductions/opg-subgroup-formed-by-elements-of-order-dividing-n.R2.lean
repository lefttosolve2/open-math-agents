import OMAStatements.S_opg_subgroup_formed_by_elements_of_order_dividing_n
import Mathlib

-- Reduction opg-subgroup-formed-by-elements-of-order-dividing-n.R2 of Subgroup formed by elements of order dividing n
-- Credit: @moltobenegesserit
-- Formalizes Zemlin's normal-subgroup reduction of Frobenius's subgroup conjecture to two
-- strictly smaller classical theorems:
--   H1: Frobenius's coset counting theorem (Frobenius 1907; M. Hall, The Theory of Groups, Thm 9.1.1)
--   H2: Frobenius's subgroup theorem restricted to finite non-abelian simple groups (Iiyori-Yamaki 1991)
-- Everything else (abelian groups, normal quotient pullback, coprime lift + Schur-Zassenhaus,
-- and the mixed gcd fiber squeeze constructing the characteristic normal intersection subgroup)
-- is proved completely in this file.

namespace OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2

/-- Frobenius's coset counting theorem: in every coset of a normal subgroup `K`, the number of
`n`-th roots of unity in `G` is divisible by `gcd(|K|, n)`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (K : Subgroup G) [K.Normal] (q : G ⧸ K) (n : ℕ),
    0 < n →
      Nat.gcd (Nat.card K) n ∣
        {y : G | QuotientGroup.mk' K y = q ∧ y ^ n = 1}.ncard

/-- Frobenius's subgroup conjecture restricted to finite non-abelian simple groups with `1 < n < |G|`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (n : ℕ),
    IsSimpleGroup G → (¬ ∀ a b : G, a * b = b * a) →
    1 < n → n < Fintype.card G → n ∣ Fintype.card G →
    {x : G | x ^ n = 1}.ncard = n →
    ∃ H : Subgroup G, ∀ x : G, x ∈ H ↔ x ^ n = 1

lemma frob_card_dvd (h1 : H1) (G : Type) [Group G] [Fintype G] (m : ℕ) (hm : 0 < m)
    (hdvd : m ∣ Fintype.card G) :
    m ∣ {y : G | y ^ m = 1}.ncard := by
  have h := h1 G ⊤ (1 : G ⧸ (⊤ : Subgroup G)) m hm
  have hcard : Nat.card (⊤ : Subgroup G) = Fintype.card G := by
    simp [Nat.card_eq_fintype_card]
  rw [hcard, Nat.gcd_eq_right hdvd] at h
  have hset : {y : G | QuotientGroup.mk' (⊤ : Subgroup G) y = 1 ∧ y ^ m = 1} =
      {y : G | y ^ m = 1} := by
    ext y
    simp [QuotientGroup.eq_one_iff]
  rwa [hset] at h

lemma frob_card_ge (h1 : H1) (G : Type) [Group G] [Fintype G] (m : ℕ) (hm : 0 < m)
    (hdvd : m ∣ Fintype.card G) :
    m ≤ {y : G | y ^ m = 1}.ncard := by
  have hd := frob_card_dvd h1 G m hm hdvd
  have hpos : 0 < {y : G | y ^ m = 1}.ncard := by
    rw [Set.ncard_pos]
    exact ⟨1, by simp⟩
  exact Nat.le_of_dvd hpos hd

lemma abelian_case (G : Type) [Group G] (n : ℕ) (hab : ∀ a b : G, a * b = b * a) :
    ∃ H : Subgroup G, ∀ x : G, x ∈ H ↔ x ^ n = 1 := by
  refine ⟨{
    carrier := {x : G | x ^ n = 1}
    mul_mem' := by
      intro a b ha hb
      change (a * b) ^ n = 1
      have hcomm : Commute a b := hab a b
      rw [hcomm.mul_pow n, ha, hb, mul_one]
    one_mem' := one_pow n
    inv_mem' := by
      intro a ha
      change a⁻¹ ^ n = 1
      rw [inv_pow, ha, inv_one]
  }, fun _ => Iff.rfl⟩

lemma subgroup_of_card_eq_roots (G : Type) [Group G] [Fintype G] (n : ℕ)
    (hroots : {x : G | x ^ n = 1}.ncard = n) (H : Subgroup G) (hH : Nat.card H = n) :
    ∀ x : G, x ∈ H ↔ x ^ n = 1 := by
  have hsub : (H : Set G) ⊆ {x : G | x ^ n = 1} := by
    intro x hx
    change x ^ n = 1
    rw [← hH]
    exact orderOf_dvd_iff_pow_eq_one.mp (H.orderOf_dvd_natCard hx)
  have heq : (H : Set G) = {x : G | x ^ n = 1} :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hroots, ← Nat.card_coe_set_eq]; exact hH.ge)
  intro x
  change x ∈ (H : Set G) ↔ x ∈ {y : G | y ^ n = 1}
  rw [heq]

lemma dvd_normal_step (h1 : H1) (G : Type) [Group G] [Fintype G]
    (K : Subgroup G) [K.Normal] (_hn : 0 < n) (hdvdG : n ∣ Fintype.card G)
    (hroots : {x : G | x ^ n = 1}.ncard = n) (hK_dvd : Nat.card K ∣ n)
    (ihQ : ∀ [Fintype (G ⧸ K)] (m : ℕ), 0 < m → m ∣ Fintype.card (G ⧸ K) →
      {q : G ⧸ K | q ^ m = 1}.ncard = m →
      ∃ Hbar : Subgroup (G ⧸ K), ∀ q : G ⧸ K, q ∈ Hbar ↔ q ^ m = 1) :
    ∃ H : Subgroup G, ∀ x : G, x ∈ H ↔ x ^ n = 1 := by
  classical
  let m := n / Nat.card K
  have hKpos : 0 < Nat.card K := Nat.card_pos
  have hnm : m * Nat.card K = n := Nat.div_mul_cancel hK_dvd
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm0' : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hm0', zero_mul] at hnm
    omega
  have hGcard : Fintype.card G = Fintype.card (G ⧸ K) * Nat.card K := by
    simpa [Nat.card_eq_fintype_card] using K.card_eq_card_quotient_mul_card_subgroup
  have hm_dvdQ : m ∣ Fintype.card (G ⧸ K) := by
    apply Nat.dvd_of_mul_dvd_mul_right hKpos
    rw [hnm, ← hGcard]
    exact hdvdG
  let S : Set (G ⧸ K) := {q : G ⧸ K | q ^ m = 1}
  have hpre_sub : (QuotientGroup.mk ⁻¹' S : Set G) ⊆ {x : G | x ^ n = 1} := by
    intro x hx
    change (QuotientGroup.mk' K x) ^ m = 1 at hx
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx
    have hk : (⟨x ^ m, hx⟩ : K) ^ Nat.card K = 1 := by
      rw [Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    have hxpow : (x ^ m) ^ Nat.card K = 1 := congrArg Subtype.val hk
    change x ^ n = 1
    rw [← hnm, pow_mul]
    exact hxpow
  have hpre_card : (QuotientGroup.mk ⁻¹' S : Set G).ncard = Nat.card K * S.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    calc
      Nat.card (QuotientGroup.mk ⁻¹' S : Set G)
          = Nat.card (K × S) := Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet K S)
      _ = Nat.card K * Nat.card S := Nat.card_prod K S
  have hS_ge : m ≤ S.ncard := frob_card_ge h1 (G ⧸ K) m hm_pos hm_dvdQ
  have hpre_le : (QuotientGroup.mk ⁻¹' S : Set G).ncard ≤ n := by
    rw [← hroots]
    exact Set.ncard_le_ncard hpre_sub
  have hS_eq : S.ncard = m := by
    nlinarith [hpre_card, hpre_le, hS_ge, hnm, hKpos]
  obtain ⟨Hbar, hHbar⟩ := ihQ m hm_pos hm_dvdQ hS_eq
  let H := Hbar.comap (QuotientGroup.mk' K)
  have hpre_eq : (QuotientGroup.mk ⁻¹' S : Set G) = {x : G | x ^ n = 1} := by
    apply Set.eq_of_subset_of_ncard_le hpre_sub
    rw [hroots, hpre_card, hS_eq, mul_comm, hnm]
  refine ⟨H, fun x => ?_⟩
  have hx1 : x ∈ H ↔ x ∈ (QuotientGroup.mk ⁻¹' S : Set G) := by
    change QuotientGroup.mk' K x ∈ Hbar ↔ (QuotientGroup.mk' K x) ^ m = 1
    exact hHbar (QuotientGroup.mk' K x)
  rw [hx1, hpre_eq]
  rfl

lemma bezout_lift (G : Type) [Group G] [Fintype G] (K : Subgroup G) [K.Normal]
    (n : ℕ) (hn : 0 < n) (q : G ⧸ K)
    (hq : q ^ (n / Nat.gcd (Nat.card K) n) = 1) :
    ∃ y : G, QuotientGroup.mk' K y = q ∧ y ^ n = 1 := by
  classical
  let d := Nat.gcd (Nat.card K) n
  let k0 := Nat.card K / d
  let m := n / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right (Nat.card K) hn
  have hk0_d : m * (d * k0) = m * Nat.card K := by
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left (Nat.card K) n)]
  have hm_d : d * m = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right (Nat.card K) n)
  have hcop : Nat.Coprime k0 m := Nat.coprime_div_gcd_div_gcd hd_pos
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K q
  have hxm_mem : x ^ m ∈ K := by
    have h1 : (QuotientGroup.mk' K x) ^ m = 1 := hq
    rwa [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
  have hxm_K : (x ^ m) ^ Nat.card K = 1 := by
    have hk : (⟨x ^ m, hxm_mem⟩ : K) ^ Nat.card K = 1 := by
      rw [Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    exact congrArg Subtype.val hk
  have hbez : (1 : ℤ) = (k0 : ℤ) * Nat.gcdA k0 m + (m : ℤ) * Nat.gcdB k0 m := by
    have hg := Nat.gcd_eq_gcd_ab k0 m
    have hg1 : k0.gcd m = 1 := hcop
    simpa [hg1] using hg
  let u : ℤ := Nat.gcdA k0 m
  let v : ℤ := Nat.gcdB k0 m
  refine ⟨x ^ ((k0 : ℤ) * u), ?_, ?_⟩
  · rw [map_zpow]
    have hqm : (QuotientGroup.mk' K x) ^ (m : ℤ) = 1 := by
      rw [zpow_natCast]
      exact hq
    have hexp : (k0 : ℤ) * u = 1 - (m : ℤ) * v := by linarith [hbez]
    rw [hexp, zpow_sub, zpow_one, zpow_mul, hqm, one_zpow]
    simp
  · rw [← zpow_natCast, ← zpow_mul]
    have hexp : (k0 : ℤ) * u * (n : ℤ) = ((m * Nat.card K : ℕ) : ℤ) * u := by
      have h1 : k0 * n = m * Nat.card K := by
        calc
          k0 * n = k0 * (d * m) := by rw [hm_d]
          _ = m * (d * k0) := by ring
          _ = m * Nat.card K := hk0_d
      push_cast [← h1]
      ring
    rw [hexp, zpow_mul, zpow_natCast, pow_mul, hxm_K, one_zpow]

lemma coprime_normal_step (h1 : H1) (G : Type) [Group G] [Fintype G]
    (K : Subgroup G) [K.Normal] (n : ℕ) (hn : 0 < n) (hdvdG : n ∣ Fintype.card G)
    (hroots : {x : G | x ^ n = 1}.ncard = n) (hcop : Nat.Coprime (Nat.card K) n)
    (ihQ : ∀ [Fintype (G ⧸ K)] (m : ℕ), 0 < m → m ∣ Fintype.card (G ⧸ K) →
      {q : G ⧸ K | q ^ m = 1}.ncard = m →
      ∃ Hbar : Subgroup (G ⧸ K), ∀ q : G ⧸ K, q ∈ Hbar ↔ q ^ m = 1) :
    ∃ H : Subgroup G, ∀ x : G, x ∈ H ↔ x ^ n = 1 := by
  classical
  have hGcard : Fintype.card G = Fintype.card (G ⧸ K) * Nat.card K := by
    simpa [Nat.card_eq_fintype_card] using K.card_eq_card_quotient_mul_card_subgroup
  have hn_dvdQ : n ∣ Fintype.card (G ⧸ K) := by
    apply hcop.symm.dvd_of_dvd_mul_right
    rw [← hGcard]
    exact hdvdG
  let S : Set (G ⧸ K) := {q : G ⧸ K | q ^ n = 1}
  have hS_sub : S ⊆ QuotientGroup.mk' K '' {x : G | x ^ n = 1} := by
    intro q hq
    have hgcd : Nat.gcd (Nat.card K) n = 1 := hcop
    have hq' : q ^ (n / Nat.gcd (Nat.card K) n) = 1 := by
      rw [hgcd, Nat.div_one]
      exact hq
    obtain ⟨y, hyq, hyn⟩ := bezout_lift G K n hn q hq'
    exact ⟨y, hyn, hyq⟩
  have hS_le : S.ncard ≤ n := by
    calc
      S.ncard ≤ (QuotientGroup.mk' K '' {x : G | x ^ n = 1}).ncard := Set.ncard_le_ncard hS_sub
      _ ≤ {x : G | x ^ n = 1}.ncard := Set.ncard_image_le
      _ = n := hroots
  have hS_ge : n ≤ S.ncard := frob_card_ge h1 (G ⧸ K) n hn hn_dvdQ
  have hS_eq : S.ncard = n := le_antisymm hS_le hS_ge
  obtain ⟨Hbar, hHbar⟩ := ihQ n hn hn_dvdQ hS_eq
  have hHbar_card : Nat.card Hbar = n := by
    have hset : (Hbar : Set (G ⧸ K)) = S := by
      ext q
      exact hHbar q
    change Nat.card (Hbar : Set (G ⧸ K)) = n
    rw [Nat.card_coe_set_eq, hset, hS_eq]
  let M : Subgroup G := Hbar.comap (QuotientGroup.mk' K)
  have hM_card : Nat.card M = Nat.card K * n := by
    calc
      Nat.card M = Nat.card (K × (Hbar : Set (G ⧸ K))) :=
        Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet K (Hbar : Set (G ⧸ K)))
      _ = Nat.card K * Nat.card (Hbar : Set (G ⧸ K)) := Nat.card_prod _ _
      _ = Nat.card K * n := by rw [← hHbar_card]; rfl
  let KM : Subgroup M := K.comap M.subtype
  have hK_le_M : K ≤ M := by
    intro k hk
    change QuotientGroup.mk' K k ∈ Hbar
    have hmk : QuotientGroup.mk' K k = 1 := by
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hk
    rw [hmk]
    exact Hbar.one_mem
  have hKM_card : Nat.card KM = Nat.card K := by
    have hmap : KM.map M.subtype = K := by
      rw [Subgroup.map_comap_eq, Subgroup.range_subtype, inf_eq_right.mpr hK_le_M]
    rw [← hmap]
    exact (M.card_subtype KM).symm
  have hKM_index : KM.index = n := by
    have hmul : KM.index * Nat.card KM = Nat.card M := KM.index_mul_card
    rw [hKM_card, hM_card, mul_comm (Nat.card K) n] at hmul
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul
  have hcop_KM : (Nat.card KM).Coprime KM.index := by
    rwa [hKM_card, hKM_index]
  obtain ⟨HM, hHM⟩ := Subgroup.exists_right_complement'_of_coprime (N := KM) hcop_KM
  have hHM_card : Nat.card HM = n := by
    rw [← hHM.symm.index_eq_card, hKM_index]
  let H : Subgroup G := HM.map M.subtype
  have hH_card : Nat.card H = n := (M.card_subtype HM).trans hHM_card
  exact ⟨H, subgroup_of_card_eq_roots G n hroots H hH_card⟩

lemma inter_roots_card_eq_gcd (h1 : H1) (G : Type) [Group G] [Fintype G]
    (K : Subgroup G) [K.Normal] (n : ℕ) (hn : 0 < n) (hdvdG : n ∣ Fintype.card G)
    (hroots : {x : G | x ^ n = 1}.ncard = n) :
    {k : K | k ^ Nat.gcd (Nat.card K) n = 1}.ncard = Nat.gcd (Nat.card K) n := by
  classical
  let d := Nat.gcd (Nat.card K) n
  let k0 := Nat.card K / d
  let m := n / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right (Nat.card K) hn
  have hk0_d : d * k0 = Nat.card K := Nat.mul_div_cancel' (Nat.gcd_dvd_left (Nat.card K) n)
  have hm_d : d * m = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right (Nat.card K) n)
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm0' : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hm0', mul_zero] at hm_d
    omega
  have hcop : Nat.Coprime k0 m := Nat.coprime_div_gcd_div_gcd hd_pos
  have hGcard : Fintype.card G = Fintype.card (G ⧸ K) * Nat.card K := by
    simpa [Nat.card_eq_fintype_card] using K.card_eq_card_quotient_mul_card_subgroup
  have hm_dvdQ : m ∣ Fintype.card (G ⧸ K) := by
    have hmul_dvd : d * m ∣ d * (Fintype.card (G ⧸ K) * k0) := by
      calc
        d * m = n := hm_d
        _ ∣ Fintype.card G := hdvdG
        _ = Fintype.card (G ⧸ K) * (d * k0) := by rw [hGcard, hk0_d]
        _ = d * (Fintype.card (G ⧸ K) * k0) := by ring
    have hm_dvd_prod : m ∣ Fintype.card (G ⧸ K) * k0 :=
      Nat.dvd_of_mul_dvd_mul_left hd_pos hmul_dvd
    exact hcop.symm.dvd_of_dvd_mul_right hm_dvd_prod
  let Qset : Finset (G ⧸ K) := Finset.univ.filter (fun q : G ⧸ K => q ^ m = 1)
  let F : G ⧸ K → Finset G := fun q =>
    Finset.univ.filter (fun y : G => QuotientGroup.mk' K y = q ∧ y ^ n = 1)
  let LG : Finset G := Finset.univ.filter (fun y : G => y ^ n = 1)
  have hLG_card : LG.card = n := by
    have hnc : {y : G | y ^ n = 1}.ncard = LG.card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext y
      simp [LG]
    omega
  have hQ_ge : m ≤ Qset.card := by
    have hnc : {q : G ⧸ K | q ^ m = 1}.ncard = Qset.card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext q
      simp [Qset]
    rw [← hnc]
    exact frob_card_ge h1 (G ⧸ K) m hm_pos hm_dvdQ
  have hF_ge : ∀ q ∈ Qset, d ≤ (F q).card := by
    intro q hq
    have hqm : q ^ m = 1 := (Finset.mem_filter.mp hq).2
    obtain ⟨y, hyq, hyn⟩ := bezout_lift G K n hn q hqm
    have hpos : 0 < (F q).card :=
      Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyq, hyn⟩⟩
    have hdvdF : d ∣ (F q).card := by
      have hnc : {y : G | QuotientGroup.mk' K y = q ∧ y ^ n = 1}.ncard = (F q).card := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext z
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, F]
        rfl
      rw [← hnc]
      exact h1 G K q n hn
    exact Nat.le_of_dvd hpos hdvdF
  have hdisj : (Qset : Set (G ⧸ K)).PairwiseDisjoint F := by
    intro q1 _ q2 _ hne
    refine Finset.disjoint_left.mpr ?_
    intro y hy1 hy2
    exact hne ((Finset.mem_filter.mp hy1).2.1.symm.trans (Finset.mem_filter.mp hy2).2.1)
  have hbiU_sub : Qset.biUnion F ⊆ LG := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨q, _, hyq⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hyq).2.2⟩
  have hsum_le : ∑ q ∈ Qset, (F q).card ≤ n := by
    rw [← Finset.card_biUnion hdisj, ← hLG_card]
    exact Finset.card_le_card hbiU_sub
  have h1_mem : (1 : G ⧸ K) ∈ Qset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_pow m⟩
  have hF1_eq : (F 1).card = d := by
    have herase_sum : (Qset.erase 1).card * d ≤ ∑ q ∈ Qset.erase 1, (F q).card := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun q hq => hF_ge q (Finset.mem_of_mem_erase hq))
    have hcard_split : (Qset.erase 1).card + 1 = Qset.card :=
      Finset.card_erase_add_one h1_mem
    have hsplit : ∑ q ∈ Qset.erase 1, (F q).card + (F 1).card = ∑ q ∈ Qset, (F q).card :=
      Finset.sum_erase_add Qset (fun q => (F q).card) h1_mem
    have hF1_ge : d ≤ (F 1).card := hF_ge 1 h1_mem
    nlinarith [herase_sum, hcard_split, hsplit, hsum_le, hF1_ge, hQ_ge, hm_d]
  have hK_equiv : {k : K | k ^ d = 1}.ncard = (F 1).card := by
    let FK : Finset K := Finset.univ.filter (fun k : K => k ^ d = 1)
    have hsetK : {k : K | k ^ d = 1}.ncard = FK.card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext k
      simp [FK]
    rw [hsetK]
    refine Finset.card_bij (fun (k : K) _ => (k : G)) ?_ ?_ ?_
    · intro k hk
      have hkd : k ^ d = 1 := (Finset.mem_filter.mp hk).2
      have hk_mk : QuotientGroup.mk' K (k : G) = 1 := by
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact k.2
      have hkn : (k : G) ^ n = 1 := by
        rw [← hm_d, pow_mul]
        have hkdG : (k : G) ^ d = 1 := by
          simpa using congrArg (Subtype.val : K → G) hkd
        rw [hkdG, one_pow]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_mk, hkn⟩
    · intro k1 _ k2 _ heq
      exact Subtype.ext heq
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨_, hy1, hyn⟩
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hy1
      refine ⟨⟨y, hy1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      let k : K := ⟨y, hy1⟩
      have hkn : k ^ n = 1 := Subtype.ext hyn
      have hkK : k ^ Nat.card K = 1 := by
        rw [Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      have hbez := Nat.gcd_eq_gcd_ab (Nat.card K) n
      have hkd_zpow : k ^ (d : ℤ) = 1 := by
        change k ^ ((Nat.gcd (Nat.card K) n : ℕ) : ℤ) = 1
        rw [hbez, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, hkK, hkn,
          one_zpow, one_zpow, mul_one]
      rwa [zpow_natCast] at hkd_zpow
  exact hK_equiv.trans hF1_eq

theorem main : H1 → H2 → type_of% @OMA.S_opg_subgroup_formed_by_elements_of_order_dividing_n.main := by
  intro h1 h2
  suffices hstrong : ∀ (c : ℕ) (G : Type) [Group G] [Fintype G], Fintype.card G = c →
      ∀ (n : ℕ), 0 < n → n ∣ Fintype.card G → {x : G | x ^ n = 1}.ncard = n →
      ∃ H : Subgroup G, ∀ x : G, x ∈ H ↔ x ^ n = 1 by
    intro G _ _ n hn hdvd hroots
    exact hstrong (Fintype.card G) G rfl n hn hdvd hroots
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro G _ _ hc n hn hdvd hroots
    classical
    by_cases hn1 : n = 1
    · subst hn1
      refine ⟨⊥, fun x => ?_⟩
      simp
    by_cases hnG : n = Fintype.card G
    · subst hnG
      refine ⟨⊤, fun x => ?_⟩
      simp [pow_card_eq_one]
    have hn_gt1 : 1 < n := by omega
    have hn_ltG : n < Fintype.card G := lt_of_le_of_ne (Nat.le_of_dvd Fintype.card_pos hdvd) hnG
    by_cases hab : ∀ a b : G, a * b = b * a
    · exact abelian_case G n hab
    have hcard_gt1 : 1 < Fintype.card G := lt_trans hn_gt1 hn_ltG
    have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp hcard_gt1
    by_cases hsimple : IsSimpleGroup G
    · exact h2 G n hsimple hab hn_gt1 hn_ltG hdvd hroots
    have hex_normal : ∃ K : Subgroup G, K.Normal ∧ K ≠ ⊥ ∧ K ≠ ⊤ := by
      by_contra hno
      apply hsimple
      refine ⟨fun K hKN => ?_⟩
      by_contra hbt
      rcases not_or.mp hbt with ⟨hb, ht⟩
      exact hno ⟨K, hKN, hb, ht⟩
    obtain ⟨K, hKN, hK_ne_bot, hK_ne_top⟩ := hex_normal
    let _ : K.Normal := hKN
    have hK_gt1 : 1 < Nat.card K := (Subgroup.one_lt_card_iff_ne_bot K).mpr hK_ne_bot
    have hK_ltG : Nat.card K < Fintype.card G := by
      have hle : Nat.card K ≤ Fintype.card G := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_le _
      refine lt_of_le_of_ne hle ?_
      intro heq
      apply hK_ne_top
      exact Subgroup.eq_top_of_card_eq K (by simpa [Nat.card_eq_fintype_card] using heq)
    have hQ_lt : ∀ [Fintype (G ⧸ K)], Fintype.card (G ⧸ K) < c := by
      intro _
      have hGcard : Fintype.card G = Fintype.card (G ⧸ K) * Nat.card K := by
        simpa [Nat.card_eq_fintype_card] using K.card_eq_card_quotient_mul_card_subgroup
      have hQpos : 0 < Fintype.card (G ⧸ K) := Fintype.card_pos
      rw [← hc]
      nlinarith [hGcard, hK_gt1, hQpos]
    let d := Nat.gcd (Nat.card K) n
    by_cases hd1 : d = 1
    · have hcop : Nat.Coprime (Nat.card K) n := hd1
      refine coprime_normal_step h1 G K n hn hdvd hroots hcop ?_
      intro _ m hm hm_dvd hm_roots
      exact ih (Fintype.card (G ⧸ K)) hQ_lt (G ⧸ K) rfl m hm hm_dvd hm_roots
    · have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right (Nat.card K) hn
      have hd_gt1 : 1 < d := by omega
      have hd_dvdK : d ∣ Fintype.card K := by
        rw [← Nat.card_eq_fintype_card]
        exact Nat.gcd_dvd_left (Nat.card K) n
      have hd_rootsK : {k : K | k ^ d = 1}.ncard = d :=
        inter_roots_card_eq_gcd h1 G K n hn hdvd hroots
      have hK_lt_c : Fintype.card K < c := by
        rw [← hc, ← Nat.card_eq_fintype_card]
        exact hK_ltG
      obtain ⟨NK, hNK⟩ := ih (Fintype.card K) hK_lt_c K rfl d hd_pos hd_dvdK hd_rootsK
      let N0 : Subgroup G := NK.map K.subtype
      have hNK_card : Nat.card NK = d := by
        have hset : (NK : Set K) = {k : K | k ^ d = 1} := by
          ext k
          exact hNK k
        change Nat.card (NK : Set K) = d
        rw [Nat.card_coe_set_eq, hset, hd_rootsK]
      have hN0_card : Nat.card N0 = d := (K.card_subtype NK).trans hNK_card
      have hN0_mem : ∀ x : G, x ∈ N0 ↔ ∃ hx : x ∈ K, (⟨x, hx⟩ : K) ^ d = 1 := by
        intro x
        constructor
        · rintro ⟨k, hk, rfl⟩
          exact ⟨k.2, (hNK k).mp hk⟩
        · rintro ⟨hx, hxd⟩
          exact ⟨⟨x, hx⟩, (hNK ⟨x, hx⟩).mpr hxd, rfl⟩
      have hN0_normal : N0.Normal := by
        refine ⟨fun x hx g => ?_⟩
        rcases (hN0_mem x).mp hx with ⟨hxK, hxd⟩
        have hgxK : g * x * g⁻¹ ∈ K := hKN.conj_mem x hxK g
        refine (hN0_mem (g * x * g⁻¹)).mpr ⟨hgxK, ?_⟩
        apply Subtype.ext
        have hxdG : x ^ d = 1 := congrArg Subtype.val hxd
        change (g * x * g⁻¹) ^ d = 1
        rw [conj_pow, hxdG]
        simp
      let _ : N0.Normal := hN0_normal
      have hN0_dvd : Nat.card N0 ∣ n := by
        rw [hN0_card]
        exact Nat.gcd_dvd_right (Nat.card K) n
      have hQN0_lt : ∀ [Fintype (G ⧸ N0)], Fintype.card (G ⧸ N0) < c := by
        intro _
        have hGcard : Fintype.card G = Fintype.card (G ⧸ N0) * Nat.card N0 := by
          simpa [Nat.card_eq_fintype_card] using N0.card_eq_card_quotient_mul_card_subgroup
        have hQpos : 0 < Fintype.card (G ⧸ N0) := Fintype.card_pos
        rw [← hc, hN0_card] at *
        nlinarith [hGcard, hd_gt1, hQpos]
      refine dvd_normal_step h1 G N0 hn hdvd hroots hN0_dvd ?_
      intro _ m hm hm_dvd hm_roots
      exact ih (Fintype.card (G ⧸ N0)) hQN0_lt (G ⧸ N0) rfl m hm hm_dvd hm_roots

end OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2
