import OMAReductions.R_mo_206188_R1
import Mathlib

/-!
# Relative cyclicity and non-normal maximal overgroups

Reduction of mo-206188.R1.H2. Credit: @istamenkovic.

The lemmas below prove the conclusion when at most one maximal subgroup containing H
is non-normal. In particular they settle every finite nilpotent group, even for non-normal H.
Intersect the other maximal overgroups to obtain a normal subgroup N containing H.
The order-uniqueness hypothesis makes G/N cyclic. A lift of its generator can be moved
by an element of N to avoid one exceptional proper subgroup, while it already avoids
all the other maximal overgroups.

H1 isolates exactly two non-normal maximal overgroups; H2 isolates at least three.
The main theorem combines these residual cases with the proved sufficient condition.
The full finite-group problem remains open unless both residual hypotheses are proved.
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


/-- The residual case with exactly two non-normal maximal overgroups. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), ¬ H.Normal →
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    let bad := fun K : Subgroup G => IsCoatom K ∧ H ≤ K ∧ ¬ K.Normal
    (∃ M₁ M₂ : Subgroup G, M₁ ≠ M₂ ∧ bad M₁ ∧ bad M₂ ∧
      ∀ K : Subgroup G, bad K → K = M₁ ∨ K = M₂) →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤

/-- The residual case with at least three non-normal maximal overgroups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), ¬ H.Normal →
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    let bad := fun K : Subgroup G => IsCoatom K ∧ H ≤ K ∧ ¬ K.Normal
    (∃ M₁ M₂ M₃ : Subgroup G, M₁ ≠ M₂ ∧ M₁ ≠ M₃ ∧ M₂ ≠ M₃ ∧
      bad M₁ ∧ bad M₂ ∧ bad M₃) →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤

theorem main : H1 → H2 → OMA.R_mo_206188_R1.H2 := by
  intro two three G _ _ H hH unique
  classical
  let bad := fun K : Subgroup G => IsCoatom K ∧ H ≤ K ∧ ¬ K.Normal
  by_cases hex : ∃ M₁ M₂ : Subgroup G, bad M₁ ∧ bad M₂ ∧ M₁ ≠ M₂
  · obtain ⟨M₁, M₂, h₁, h₂, hne⟩ := hex
    by_cases cover : ∀ K : Subgroup G, bad K → K = M₁ ∨ K = M₂
    · exact two G H hH unique ⟨M₁, M₂, hne, h₁, h₂, cover⟩
    · push Not at cover
      obtain ⟨M₃, h₃, h₃₁, h₃₂⟩ := cover
      exact three G H hH unique ⟨M₁, M₂, M₃, hne, h₃₁.symm, h₃₂.symm, h₁, h₂, h₃⟩
  · apply relative_cyclic_of_at_most_one_nonnormal H unique
    intro K L hK hL hHK hHL hKn hLn
    by_contra hne
    exact hex ⟨K, L, ⟨hK, hHK, hKn⟩, ⟨hL, hHL, hLn⟩, hne⟩

end OMA.R_mo_206188_R1_H2_R1
