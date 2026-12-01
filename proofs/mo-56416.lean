import OMAStatements.S_mo_56416
import Mathlib

open Set

private theorem separate {α : Type*} [DistribLattice α] (a b : α) (hab : ¬ a ≤ b) :
    ∃ J : Order.Ideal α, J.IsPrime ∧ b ∈ J ∧ a ∉ J := by
  classical
  let S : Set (Set α) := {I | IsLowerSet I ∧ (∀ ⦃x y⦄, x ∈ I → y ∈ I → x ⊔ y ∈ I) ∧ b ∈ I ∧ a ∉ I}
  have hbase : Iic b ∈ S := by
    refine ⟨?_, ?_, le_rfl, hab⟩
    · intro x y hxy hy
      exact hxy.trans hy
    · intro x y hx hy
      exact sup_le hx hy
  have hz : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ I ∈ S, ∀ J ∈ c, J ⊆ I := by
    intro c hc hchain
    by_cases he : c.Nonempty
    · obtain ⟨K, hK⟩ := he
      refine ⟨⋃₀ c, ?_, fun J hJ => subset_sUnion_of_mem hJ⟩
      refine ⟨?_, ?_, mem_sUnion_of_mem (hc hK).2.2.1 hK, ?_⟩
      · intro x y hxy hy
        obtain ⟨J, hJ, hyJ⟩ := mem_sUnion.mp hy
        exact mem_sUnion_of_mem ((hc hJ).1 hxy hyJ) hJ
      · intro x y hx hy
        obtain ⟨J, hJ, hxJ⟩ := mem_sUnion.mp hx
        obtain ⟨K, hK, hyK⟩ := mem_sUnion.mp hy
        rcases hchain.total hJ hK with hjk | hkj
        · exact mem_sUnion_of_mem ((hc hK).2.1 (hjk hxJ) hyK) hK
        · exact mem_sUnion_of_mem ((hc hJ).2.1 hxJ (hkj hyK)) hJ
      · intro ha
        obtain ⟨J, hJ, haJ⟩ := mem_sUnion.mp ha
        exact (hc hJ).2.2.2 haJ
    · exact ⟨Iic b, hbase, fun J hJ => (he ⟨J, hJ⟩).elim⟩
  obtain ⟨I, hI, hmax⟩ := zorn_subset S hz
  rcases hI with ⟨hdown, hsup, hb, ha⟩
  have bound (x : α) (hx : x ∉ I) : ∃ i ∈ I, a ≤ i ⊔ x := by
    by_contra hn
    let K : Set α := {z | ∃ i ∈ I, z ≤ i ⊔ x}
    have hIK : I ⊆ K := fun i hi => ⟨i, hi, le_sup_left⟩
    have hK : K ∈ S := by
      refine ⟨?_, ?_, hIK hb, hn⟩
      · rintro u v huv ⟨i, hi, hv⟩
        exact ⟨i, hi, huv.trans hv⟩
      · rintro u v ⟨i, hi, hu⟩ ⟨j, hj, hv⟩
        exact ⟨i ⊔ j, hsup hi hj, sup_le (hu.trans (sup_le_sup_right le_sup_left _))
          (hv.trans (sup_le_sup_right le_sup_right _))⟩
    have hxK : x ∈ K := ⟨b, hb, le_sup_right⟩
    exact hx (hmax hK hIK hxK)
  let J : Order.Ideal α := ⟨⟨I, hdown⟩, ⟨b, hb⟩, fun x hx y hy =>
    ⟨x ⊔ y, hsup hx hy, le_sup_left, le_sup_right⟩⟩
  have : J.IsProper := ⟨fun h => by
    apply ha
    change a ∈ (J : Set α)
    rw [h]
    exact mem_univ a⟩
  refine ⟨J, Order.Ideal.isPrime_iff_mem_or_mem.mpr ?_, hb, ha⟩
  intro x y hxy
  change x ∈ I ∨ y ∈ I
  by_contra hn
  push Not at hn
  obtain ⟨i, hi, hai⟩ := bound x hn.1
  obtain ⟨j, hj, haj⟩ := bound y hn.2
  let k := i ⊔ j
  have hak : a ≤ (k ⊔ x) ⊓ (k ⊔ y) := le_inf
    (hai.trans (sup_le_sup_right le_sup_left _)) (haj.trans (sup_le_sup_right le_sup_right _))
  rw [← sup_inf_left] at hak
  exact ha (hdown hak (hsup (hsup hi hj) hxy))

private theorem dist_le {α : Type*} [Lattice α]
    (hs : OMA.S_mo_56416.primeSeparation α) (a b c : α) :
    a ⊓ (b ⊔ c) ≤ (a ⊓ b) ⊔ (a ⊓ c) := by
  by_contra hn
  obtain ⟨J, hJ, hm, hnm⟩ := hs _ _ hn
  have hab : a ⊓ b ∈ J := J.lower le_sup_left hm
  have hac : a ⊓ c ∈ J := J.lower le_sup_right hm
  rcases hJ.mem_or_mem hab with ha | hb
  · exact hnm (J.lower inf_le_left ha)
  rcases hJ.mem_or_mem hac with ha | hc
  · exact hnm (J.lower inf_le_left ha)
  · exact hnm (J.lower inf_le_right (Order.Ideal.sup_mem hb hc))

theorem OMA.solution : type_of% @OMA.S_mo_56416.main := by
  intro X F _
  constructor
  · rintro ⟨D, hD⟩
    exact ⟨D.toLattice, hD, @separate F D⟩
  · rintro ⟨L, hL, hs⟩
    exact ⟨@DistribLattice.ofInfSupLe F L (@dist_le F L hs), hL⟩
