import OMAReductions.R_mo_206188_R1
import Mathlib

/-!
# Relative cyclicity and reciprocal indices of maximal overgroups

Reduction of mo-206188.R1.H2. Credit: @istamenkovic.

The lemmas prove the conclusion whenever the reciprocal indices of the non-normal
maximal overgroups of H sum to less than one. Intersect the normal maximal overgroups
to obtain a normal subgroup N containing H. Order uniqueness makes G/N cyclic.
Among lifts of a quotient generator, a maximal subgroup of index d excludes at most
1/d of the choices in N. A union bound therefore leaves a generating lift.

Non-normal maximal subgroups have distinct indices at least three. Hence up to four
exceptions give reciprocal sum at most 1/3 + 1/4 + 1/5 + 1/6 = 19/20 < 1.
This also covers every finite nilpotent group, including non-normal H.

The remaining cases have reciprocal sum at least one and at least five non-normal
maximal overgroups. H1 isolates exactly five; H2 isolates at least six.
The unrestricted finite-group conjecture remains open unless both are proved.
-/

namespace OMA.R_mo_206188_R1_H2_R1

open scoped BigOperators Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cbca7557de8ea4239ee3de83b0393f888fadec57/proofs/Arxiv.2604.08040.solvable_of_cyc_lt_two_pow_succ.lean#L749-L824 (via LTS Wiki)
-- Credit: @kintonc (the counting lemma below).
lemma powCount_eq_sum_cycCount {G : Type*} [Group G] [Fintype G]
    {d : ℕ} (hd : 0 < d) :
    Fintype.card {x : G // x ^ d = 1} =
      ∑ k ∈ d.divisors, Fintype.card {H : Subgroup G // IsCyclic H ∧ Nat.card H = k} * k.totient := by
  classical
  let A := Finset.univ.filter (fun x : G => x ^ d = 1)
  have hA : Fintype.card {x : G // x ^ d = 1} = A.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl G) fun x => by simp [A])
  rw [hA, Finset.card_eq_sum_card_fiberwise (f := Subgroup.zpowers)
    (t := A.image Subgroup.zpowers) (fun x hx => Finset.mem_image_of_mem _ hx)]
  have himg : A.image Subgroup.zpowers =
      Finset.univ.filter (fun H : Subgroup G => IsCyclic H ∧ Nat.card H ∣ d) := by
    ext H
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, A]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨inferInstance, ?_⟩
      rw [Nat.card_zpowers]
      exact orderOf_dvd_iff_pow_eq_one.mpr hx
    · rintro ⟨hcyc, hdvd⟩
      obtain ⟨⟨x, hxH⟩, hxgen⟩ := IsCyclic.exists_generator (α := H)
      have hH_eq : Subgroup.zpowers x = H := by
        apply le_antisymm (Subgroup.zpowers_le_of_mem hxH)
        intro y hy
        obtain ⟨k, hk⟩ := hxgen ⟨y, hy⟩
        rw [Subgroup.mem_zpowers_iff]
        exact ⟨k, congrArg Subtype.val hk⟩
      refine ⟨x, ?_, hH_eq⟩
      rw [← orderOf_dvd_iff_pow_eq_one, ← Nat.card_zpowers, hH_eq]
      exact hdvd
  rw [himg]
  have hfib : ∀ H ∈ Finset.univ.filter (fun H : Subgroup G => IsCyclic H ∧ Nat.card H ∣ d),
      (A.filter (fun x => Subgroup.zpowers x = H)).card = (Nat.card H).totient := by
    intro H hH
    obtain ⟨hcyc, hdvd⟩ := (Finset.mem_filter.mp hH).2
    have hset : (A.filter (fun x => Subgroup.zpowers x = H)).card =
        (Finset.univ.filter (fun x : H => orderOf x = Fintype.card H)).card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨x, hx⟩ => ⟨⟨x, by
            have hzx : Subgroup.zpowers x = H := (Finset.mem_filter.mp hx).2
            rw [← hzx]
            exact Subgroup.mem_zpowers x⟩, by
            have hzx : Subgroup.zpowers x = H := (Finset.mem_filter.mp hx).2
            have hxH : x ∈ H := hzx ▸ Subgroup.mem_zpowers x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Nat.card_eq_fintype_card]
            have hord : orderOf (⟨x, hxH⟩ : H) = orderOf x := (Subgroup.orderOf_coe ⟨x, hxH⟩).symm
            rw [hord, ← hzx, Nat.card_zpowers]⟩
          invFun := fun ⟨⟨x, hxH⟩, hxord⟩ => ⟨x, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, A]
            have hxord' : orderOf x = Fintype.card H := by simpa [Subgroup.orderOf_coe] using hxord
            have hxord'' : orderOf x = Nat.card H := by rw [Nat.card_eq_fintype_card]; exact hxord'
            refine ⟨orderOf_dvd_iff_pow_eq_one.mp (hxord'' ▸ hdvd), ?_⟩
            exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le_of_mem hxH)
              (by rw [Nat.card_zpowers, hxord''])⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [hset, IsCyclic.card_orderOf_eq_totient dvd_rfl, ← Nat.card_eq_fintype_card]
  rw [Finset.sum_congr rfl hfib]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun H : Subgroup G => Nat.card H)
    (t := d.divisors) (fun H hH => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hH).2.2, hd.ne'⟩)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_const : ∀ H ∈ (Finset.univ.filter (fun H : Subgroup G => IsCyclic H ∧ Nat.card H ∣ d)).filter
      (fun H : Subgroup G => Nat.card H = k), (Nat.card H).totient = k.totient := by
    intro H hH
    rw [(Finset.mem_filter.mp hH).2]
  rw [Finset.sum_congr rfl hk_const, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [← Fintype.card_coe]
  refine Fintype.card_congr ?_
  exact Equiv.subtypeEquiv (Equiv.refl _) fun H => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, rfl⟩; exact ⟨⟨h1, (Nat.mem_divisors.mp hk).1⟩, rfl⟩

theorem cyclic_of_unique_card {G : Type*} [Group G] [Finite G]
    (unique : ∀ K L : Subgroup G, Nat.card K = Nat.card L → K = L) : IsCyclic G := by
  classical
  let : Fintype G := Fintype.ofFinite G
  apply isCyclic_of_card_pow_eq_one_le
  intro d hd
  have count_le : Fintype.card {x : G // x ^ d = 1} ≤ d := by
    rw [powCount_eq_sum_cycCount (G := G) hd]
    calc
      _ ≤ ∑ k ∈ d.divisors, 1 * k.totient := by
        apply Finset.sum_le_sum
        intro k _
        apply Nat.mul_le_mul_right
        have : Subsingleton {K : Subgroup G // IsCyclic K ∧ Nat.card K = k} :=
          ⟨fun A B => Subtype.ext (unique A.val B.val (A.property.2.trans B.property.2.symm))⟩
        exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
      _ = d := by simpa using Nat.sum_totient d
  simpa only [Fintype.card_subtype] using count_le

theorem unique_card_quotient {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] (hHN : H ≤ N)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) :
    ∀ K L : Subgroup (G ⧸ N), Nat.card K = Nat.card L → K = L := by
  intro K L hcard
  let q := QuotientGroup.mk' N
  have surj : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hi : K.index = L.index := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := K))
    rw [K.card_mul_index, hcard, L.card_mul_index]
  have hc : Nat.card (K.comap q) = Nat.card (L.comap q) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero K.index_ne_zero_of_finite)
    rw [← K.index_comap_of_surjective surj, (K.comap q).card_mul_index,
      K.index_comap_of_surjective surj, hi, ← L.index_comap_of_surjective surj,
      (L.comap q).card_mul_index]
  have heq := unique (K.comap q) (L.comap q)
    (hHN.trans (by simpa [q] using K.ker_le_comap q))
    (hHN.trans (by simpa [q] using L.ker_le_comap q)) hc
  exact Subgroup.comap_injective surj heq

theorem relative_cyclic_of_normal {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) [H.Normal]
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  have : IsCyclic (G ⧸ H) := cyclic_of_unique_card (unique_card_quotient H H le_rfl unique)
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic (G ⧸ H))
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H x
  refine ⟨g, ?_⟩
  have hmap : (H ⊔ Subgroup.zpowers g).map (QuotientGroup.mk' H) = ⊤ := by
    rw [Subgroup.map_sup, MonoidHom.map_zpowers, hx, sup_top_eq]
  have hcomap := congrArg (Subgroup.comap (QuotientGroup.mk' H)) hmap
  have hk : (QuotientGroup.mk' H).ker ≤ H ⊔ Subgroup.zpowers g := by
    simpa only [QuotientGroup.ker_mk'] using (le_sup_left : H ≤ H ⊔ Subgroup.zpowers g)
  simpa only [Subgroup.comap_map_eq_self hk, Subgroup.comap_top] using hcomap

theorem generator_avoiding_subgroup {G : Type*} [Group G]
    (N M : Subgroup G) (x : G) (hx : N ⊔ Subgroup.zpowers x = ⊤) (hM : M ≠ ⊤) :
    ∃ g : G, N ⊔ Subgroup.zpowers g = ⊤ ∧ g ∉ M := by
  classical
  by_cases hxM : x ∈ M
  · have hn : ¬ N ≤ M := by
      intro h
      apply hM
      apply top_unique
      rw [← hx]
      exact sup_le h (Subgroup.zpowers_le.mpr hxM)
    obtain ⟨z, hzN, hzM⟩ := Set.not_subset.mp hn
    refine ⟨z * x, ?_, ?_⟩
    · have hxmem : x ∈ N ⊔ Subgroup.zpowers (z * x) := by
        have h₁ : z⁻¹ ∈ N ⊔ Subgroup.zpowers (z * x) :=
          (show N ≤ N ⊔ Subgroup.zpowers (z * x) from le_sup_left) (N.inv_mem hzN)
        have h₂ : z * x ∈ N ⊔ Subgroup.zpowers (z * x) :=
          (show Subgroup.zpowers (z * x) ≤ N ⊔ Subgroup.zpowers (z * x) from le_sup_right)
            (Subgroup.mem_zpowers _)
        simpa [mul_assoc] using (N ⊔ Subgroup.zpowers (z * x)).mul_mem h₁ h₂
      apply top_unique
      rw [← hx]
      exact sup_le le_sup_left (Subgroup.zpowers_le.mpr hxmem)
    · intro h
      apply hzM
      simpa [mul_assoc] using M.mul_mem h (M.inv_mem hxM)
  · exact ⟨x, hx, hxM⟩

/-- One exceptional non-normal maximal overgroup can be avoided by changing a quotient generator. -/
theorem relative_cyclic_of_normal_maximals_except {G : Type*} [Group G] [Finite G]
    (H M : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (normal : ∀ K : Subgroup G, IsCoatom K → H ≤ K → K ≠ M → K.Normal) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  classical
  let I := {K : Subgroup G // IsCoatom K ∧ H ≤ K ∧ K ≠ M}
  let N : Subgroup G := ⨅ K : I, K.val
  have hHN : H ≤ N := le_iInf fun K => K.property.2.1
  have : N.Normal := Subgroup.normal_iInf_normal fun K =>
    normal K.val K.property.1 K.property.2.1 K.property.2.2
  obtain ⟨x, hx⟩ := relative_cyclic_of_normal N
    (fun K L hK hL h => unique K L (hHN.trans hK) (hHN.trans hL) h)
  have finish (g : G) (hg : N ⊔ Subgroup.zpowers g = ⊤)
      (avoid : M ≠ ⊤ → g ∉ M) : H ⊔ Subgroup.zpowers g = ⊤ := by
    rcases eq_top_or_exists_le_coatom (H ⊔ Subgroup.zpowers g) with h | ⟨K, hK, hle⟩
    · exact h
    · have hHK : H ≤ K := le_sup_left.trans hle
      have hgK : g ∈ K := hle
        ((show Subgroup.zpowers g ≤ H ⊔ Subgroup.zpowers g from le_sup_right)
          (Subgroup.mem_zpowers g))
      have hKM : K ≠ M := by
        rintro rfl
        exact avoid hK.ne_top hgK
      have hNK : N ≤ K := iInf_le (fun L : I => L.val) ⟨K, hK, hHK, hKM⟩
      have htop : ⊤ ≤ K := by
        rw [← hg]
        exact sup_le hNK (Subgroup.zpowers_le.mpr hgK)
      exact False.elim (hK.ne_top (top_unique htop))
  by_cases hM : M = ⊤
  · exact ⟨x, finish x hx (by simp [hM])⟩
  · obtain ⟨g, hg, avoid⟩ := generator_avoiding_subgroup N M x hx hM
    exact ⟨g, finish g hg (fun _ => avoid)⟩

theorem relative_cyclic_of_at_most_one_nonnormal {G : Type*} [Group G] [Finite G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (one : ∀ K L : Subgroup G, IsCoatom K → IsCoatom L → H ≤ K → H ≤ L →
      ¬ K.Normal → ¬ L.Normal → K = L) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  classical
  by_cases hex : ∃ M : Subgroup G, IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal
  · obtain ⟨M, hM, hHM, hMn⟩ := hex
    apply relative_cyclic_of_normal_maximals_except H M unique
    intro K hK hHK hKM
    by_contra hKn
    exact hKM (one K M hK hM hHK hHM hKn hMn)
  · apply relative_cyclic_of_normal_maximals_except H ⊤ unique
    intro K hK hHK _
    by_contra hKn
    exact hex ⟨K, hK, hHK, hKn⟩

theorem relative_cyclic_of_nilpotent {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  apply relative_cyclic_of_normal_maximals_except H ⊤ unique
  intro K hK _ _
  exact ((Group.isNilpotent_of_finite_tfae (G := G)).out 0 2 rfl rfl).mp inferInstance K hK

theorem relIndex_eq_index_of_normal_sup {G : Type*} [Group G] [Finite G]
    (N M : Subgroup G) [N.Normal] (hsup : M ⊔ N = ⊤) : M.relIndex N = M.index := by
  have hn : N.relIndex M = N.index := by
    rw [← Subgroup.relIndex_sup_right M N, hsup, Subgroup.relIndex_top_right]
  have h₁ := Subgroup.relIndex_mul_index (H := M ⊓ N) (K := N) inf_le_right
  have h₂ := Subgroup.relIndex_mul_index (H := N ⊓ M) (K := M) inf_le_right
  rw [Subgroup.inf_relIndex_right] at h₁ h₂
  rw [hn] at h₂
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero N.index_ne_zero_of_finite)
  calc
    M.relIndex N * N.index = (M ⊓ N).index := h₁
    _ = (N ⊓ M).index := by rw [inf_comm]
    _ = N.index * M.index := h₂.symm
    _ = M.index * N.index := Nat.mul_comm _ _

/-- A maximal subgroup excludes at most the reciprocal of its index among generator lifts. -/
theorem card_bad_lifts_mul_index_le {G : Type*} [Group G] [Finite G]
    (N M : Subgroup G) [N.Normal] (x : G) (hM : IsCoatom M)
    (hx : N ⊔ Subgroup.zpowers x = ⊤) :
    Nat.card {z : N // (z : G) * x ∈ M} * M.index ≤ Nat.card N := by
  classical
  by_cases he : Nonempty {z : N // (z : G) * x ∈ M}
  · let z₀ := Classical.choice he
    have hn : ¬ N ≤ M := by
      intro hNM
      have hxM : x ∈ M := by
        simpa [mul_assoc] using M.mul_mem (M.inv_mem (hNM z₀.val.property)) z₀.property
      apply hM.ne_top
      apply top_unique
      rw [← hx]
      exact sup_le hNM (Subgroup.zpowers_le.mpr hxM)
    have hsup : M ⊔ N = ⊤ :=
      hM.2 _ (lt_of_le_of_ne le_sup_left (fun h => hn (sup_eq_left.mp h.symm)))
    have hcard : Nat.card {z : N // (z : G) * x ∈ M} = Nat.card (M.subgroupOf N) := by
      apply Nat.card_congr
      exact
        { toFun := fun z => ⟨z.val * z₀.val⁻¹, by
            change (z.val : G) * (z₀.val : G)⁻¹ ∈ M
            simpa [mul_inv_rev, mul_assoc] using M.mul_mem z.property (M.inv_mem z₀.property)⟩
          invFun := fun w => ⟨w.val * z₀.val, by
            change (w.val : G) * (z₀.val : G) * x ∈ M
            simpa [mul_assoc] using M.mul_mem w.property z₀.property⟩
          left_inv := fun z => by apply Subtype.ext; simp
          right_inv := fun w => by apply Subtype.ext; simp }
    rw [hcard, ← relIndex_eq_index_of_normal_sup N M hsup]
    exact le_of_eq (M.subgroupOf N).card_mul_index
  · have : IsEmpty {z : N // (z : G) * x ∈ M} := not_nonempty_iff.mp he
    simp

theorem reciprocal_sum_le_four (s : Finset ℕ) (hl : ∀ d ∈ s, 3 ≤ d) (hc : s.card ≤ 4) :
    (∑ d ∈ s, (1 : ℚ) / d) ≤ 19 / 20 := by
  have term (d : ℕ) (hd : 3 ≤ d) :
      (1 : ℚ) / d ≤ 1 / 6 + (if d = 3 then 1 / 6 else 0) +
        (if d = 4 then 1 / 12 else 0) + (if d = 5 then 1 / 30 else 0) := by
    rcases lt_or_ge d 6 with h | h
    · interval_cases d <;> norm_num
    · have hq : (6 : ℚ) ≤ d := by exact_mod_cast h
      simp only [if_neg (show d ≠ 3 by omega), if_neg (show d ≠ 4 by omega),
        if_neg (show d ≠ 5 by omega), add_zero]
      exact one_div_le_one_div_of_le (by norm_num) hq
  have hcq : (s.card : ℚ) ≤ 4 := by exact_mod_cast hc
  calc
    _ ≤ ∑ d ∈ s, (1 / 6 + (if d = 3 then 1 / 6 else 0) +
        (if d = 4 then 1 / 12 else 0) + (if d = 5 then 1 / 30 else 0) : ℚ) :=
      Finset.sum_le_sum (fun d hd => term d (hl d hd))
    _ = (s.card : ℚ) / 6 + (if 3 ∈ s then 1 / 6 else 0) +
        (if 4 ∈ s then 1 / 12 else 0) + (if 5 ∈ s then 1 / 30 else 0) := by
      simp [Finset.sum_add_distrib, div_eq_mul_inv]
    _ ≤ 4 / 6 + 1 / 6 + 1 / 12 + 1 / 30 := by split_ifs <;> linarith
    _ = 19 / 20 := by norm_num

theorem three_le_index_of_nonnormal {G : Type*} [Group G] [Finite G]
    (M : Subgroup G) (hn : ¬ M.Normal) : 3 ≤ M.index := by
  have h₀ := M.index_ne_zero_of_finite
  have h₁ : M.index ≠ 1 := by
    intro h
    have htop := Subgroup.index_eq_one.mp h
    subst M
    exact hn inferInstance
  have h₂ : M.index ≠ 2 := fun h => hn (M.normal_of_index_eq_two h)
  omega

theorem index_injective_over {G : Type*} [Group G] [Finite G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    {K L : Subgroup G} (hK : H ≤ K) (hL : H ≤ L) (hi : K.index = L.index) : K = L := by
  apply unique K L hK hL
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero K.index_ne_zero_of_finite)
  rw [K.card_mul_index, hi, L.card_mul_index]

theorem exists_generator_avoiding_of_reciprocal_lt {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (S : Finset (Subgroup G))
    (hS : ∀ M ∈ S, IsCoatom M) (x : G) (hx : N ⊔ Subgroup.zpowers x = ⊤)
    (small : (∑ M ∈ S, (1 : ℚ) / M.index) < 1) :
    ∃ g : G, N ⊔ Subgroup.zpowers g = ⊤ ∧ ∀ M ∈ S, g ∉ M := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let B (M : Subgroup G) : Finset N := Finset.univ.filter (fun z => (z : G) * x ∈ M)
  have bound (M : Subgroup G) (hM : M ∈ S) :
      ((B M).card : ℚ) ≤ (Nat.card N : ℚ) * (1 / (M.index : ℚ)) := by
    have h : (B M).card * M.index ≤ Nat.card N := by
      simpa [B, Nat.card_eq_fintype_card, Fintype.card_subtype] using
        card_bad_lifts_mul_index_le N M x (hS M hM) hx
    have hq : ((B M).card : ℚ) * (M.index : ℚ) ≤ (Nat.card N : ℚ) := by exact_mod_cast h
    have pos : (0 : ℚ) < M.index := by exact_mod_cast Nat.pos_of_ne_zero M.index_ne_zero_of_finite
    simpa [div_eq_mul_inv] using (le_div_iff₀ pos).mpr hq
  have hn : (0 : ℚ) < Nat.card N := by exact_mod_cast (Nat.card_pos (α := N))
  have hcard : ((S.biUnion B).card : ℚ) < (Nat.card N : ℚ) := by
    calc
      _ ≤ ∑ M ∈ S, ((B M).card : ℚ) := by exact_mod_cast (Finset.card_biUnion_le (s := S) (t := B))
      _ ≤ ∑ M ∈ S, (Nat.card N : ℚ) * (1 / (M.index : ℚ)) := Finset.sum_le_sum bound
      _ = (Nat.card N : ℚ) * ∑ M ∈ S, (1 : ℚ) / M.index := by rw [Finset.mul_sum]
      _ < (Nat.card N : ℚ) * 1 := mul_lt_mul_of_pos_left small hn
      _ = (Nat.card N : ℚ) := mul_one _
  have hlt : (S.biUnion B).card < (Finset.univ : Finset N).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact_mod_cast hcard
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨(z : G) * x, ?_, ?_⟩
  · have hxmem : x ∈ N ⊔ Subgroup.zpowers ((z : G) * x) := by
      have h₁ : (z : G)⁻¹ ∈ N ⊔ Subgroup.zpowers ((z : G) * x) :=
        Subgroup.mem_sup_left (N.inv_mem z.property)
      have h₂ : (z : G) * x ∈ N ⊔ Subgroup.zpowers ((z : G) * x) :=
        Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
      simpa [mul_assoc] using (N ⊔ Subgroup.zpowers ((z : G) * x)).mul_mem h₁ h₂
    apply top_unique
    rw [← hx]
    exact sup_le le_sup_left (Subgroup.zpowers_le.mpr hxmem)
  · intro M hM hmem
    apply hz
    exact Finset.mem_biUnion.mpr ⟨M, hM, by simpa [B] using hmem⟩

theorem relative_cyclic_of_small_exceptional_sum {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (S : Finset (Subgroup G))
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (hS : ∀ M ∈ S, IsCoatom M)
    (normal : ∀ K : Subgroup G, IsCoatom K → H ≤ K → K ∉ S → K.Normal)
    (small : (∑ M ∈ S, (1 : ℚ) / M.index) < 1) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  classical
  let I := {K : Subgroup G // IsCoatom K ∧ H ≤ K ∧ K ∉ S}
  let N : Subgroup G := ⨅ K : I, K.val
  have hHN : H ≤ N := le_iInf fun K => K.property.2.1
  have : N.Normal := Subgroup.normal_iInf_normal fun K =>
    normal K.val K.property.1 K.property.2.1 K.property.2.2
  obtain ⟨x, hx⟩ := relative_cyclic_of_normal N
    (fun K L hK hL h => unique K L (hHN.trans hK) (hHN.trans hL) h)
  obtain ⟨g, hg, avoid⟩ := exists_generator_avoiding_of_reciprocal_lt N S hS x hx small
  refine ⟨g, ?_⟩
  rcases eq_top_or_exists_le_coatom (H ⊔ Subgroup.zpowers g) with h | ⟨K, hK, hle⟩
  · exact h
  · have hHK : H ≤ K := le_sup_left.trans hle
    have hgK : g ∈ K := hle (Subgroup.mem_sup_right (Subgroup.mem_zpowers g))
    have hKS : K ∉ S := fun hmem => avoid K hmem hgK
    have hNK : N ≤ K := iInf_le (fun L : I => L.val) ⟨K, hK, hHK, hKS⟩
    have htop : ⊤ ≤ K := by
      rw [← hg]
      exact sup_le hNK (Subgroup.zpowers_le.mpr hgK)
    exact False.elim (hK.ne_top (top_unique htop))

/-- Under the order-uniqueness hypothesis, four non-normal maximal overgroups still suffice. -/
theorem relative_cyclic_of_at_most_four_nonnormal {G : Type*} [Group G] [Finite G]
    (H : Subgroup G)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (few : Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal} ≤ 4) :
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤ := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let S : Finset (Subgroup G) := Finset.univ.filter (fun M => IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
  have mem (M : Subgroup G) : M ∈ S ↔ IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal := by simp [S]
  have hcard : S.card ≤ 4 := by
    simpa [S, Nat.card_eq_fintype_card, Fintype.card_subtype] using few
  have inj : Set.InjOn (fun M : Subgroup G => M.index) (S : Set (Subgroup G)) := by
    intro K hK L hL h
    exact index_injective_over H unique ((mem K).mp hK).2.1 ((mem L).mp hL).2.1 h
  have lower : ∀ d ∈ S.image (fun M => M.index), 3 ≤ d := by
    intro d hd
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hd
    exact three_le_index_of_nonnormal M ((mem M).mp hM).2.2
  have bound : (∑ M ∈ S, (1 : ℚ) / M.index) ≤ 19 / 20 := by
    have h := reciprocal_sum_le_four (S.image (fun M => M.index)) lower
      (Finset.card_image_le.trans hcard)
    rwa [Finset.sum_image inj] at h
  apply relative_cyclic_of_small_exceptional_sum H S unique
    (fun M hM => ((mem M).mp hM).1)
  · intro K hK hHK hKS
    by_contra hn
    exact hKS ((mem K).mpr ⟨hK, hHK, hn⟩)
  · linarith


/-- Exactly five non-normal maximal overgroups, with reciprocal indices summing to at least one. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G), ¬ H.Normal →
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    let bad := Finset.univ.filter (fun M : Subgroup G => IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
    bad.card = 5 → (1 : ℚ) ≤ ∑ M ∈ bad, (1 : ℚ) / M.index →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤

/-- At least six non-normal maximal overgroups, with reciprocal indices summing to at least one. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G), ¬ H.Normal →
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    let bad := Finset.univ.filter (fun M : Subgroup G => IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
    6 ≤ bad.card → (1 : ℚ) ≤ ∑ M ∈ bad, (1 : ℚ) / M.index →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤

theorem main : H1 → H2 → OMA.R_mo_206188_R1.H2 := by
  intro five six G _ _ H hH unique
  classical
  let : Fintype G := Fintype.ofFinite G
  let bad := Finset.univ.filter (fun M : Subgroup G => IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)
  have mem (M : Subgroup G) : M ∈ bad ↔ IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal := by simp [bad]
  by_cases hsum : (∑ M ∈ bad, (1 : ℚ) / M.index) < 1
  · apply relative_cyclic_of_small_exceptional_sum H bad unique
      (fun M hM => ((mem M).mp hM).1)
    · intro K hK hHK hKb
      by_contra hn
      exact hKb ((mem K).mpr ⟨hK, hHK, hn⟩)
    · exact hsum
  · have hge : (1 : ℚ) ≤ ∑ M ∈ bad, (1 : ℚ) / M.index := le_of_not_gt hsum
    by_cases few : bad.card ≤ 4
    · apply relative_cyclic_of_at_most_four_nonnormal H unique
      simpa [bad, Nat.card_eq_fintype_card, Fintype.card_subtype] using few
    · by_cases exact_five : bad.card = 5
      · exact five G H hH unique exact_five hge
      · exact six G H hH unique (by change 6 ≤ bad.card; omega) hge

end OMA.R_mo_206188_R1_H2_R1
