import OMAStatements.S_arxiv_2507_13154
import Mathlib

namespace OMA.P2507b

open MeasureTheory

-- Doubling is injective on a finite abelian group of odd order.
theorem double_injective_of_odd (A : Type*) [AddCommGroup A] [Fintype A]
    (h : Odd (Fintype.card A)) : Function.Injective (fun x : A => x + x) := by
  intro x y hxy
  have hxy' : x + x = y + y := hxy
  have h2 : 2 • (x - y) = 0 := by
    rw [two_nsmul]
    have hrew : x - y + (x - y) = (x + x) - (y + y) := by abel
    rw [hrew, hxy', sub_self]
  have hd2 : addOrderOf (x - y) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2
  have hdc : addOrderOf (x - y) ∣ Fintype.card A := addOrderOf_dvd_card
  have hcop : Nat.gcd 2 (Fintype.card A) = 1 := Nat.coprime_two_left.mpr h
  have h1 : addOrderOf (x - y) ∣ 1 := by
    have hg := Nat.dvd_gcd hd2 hdc
    rwa [hcop] at hg
  have h0 : x - y = 0 := AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp h1)
  exact sub_eq_zero.mp h0

-- If doubling is bijective on a finite abelian group, the group has odd order.
theorem odd_of_double_bijective (A : Type*) [AddCommGroup A] [Fintype A]
    (h : Function.Bijective (fun x : A => x + x)) : Odd (Fintype.card A) := by
  by_contra hodd
  have heven : Even (Fintype.card A) := Nat.not_odd_iff_even.mp hodd
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card 2 heven.two_dvd
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, addOrderOf_zero] at hx
    omega
  have h2 : 2 • x = 0 := by
    have hn := addOrderOf_nsmul_eq_zero x
    rwa [hx] at hn
  apply hx0
  apply h.1
  show x + x = 0 + 0
  rw [← two_nsmul, h2, add_zero]

-- A bijective doubling map preserves counting measure.
theorem double_measurePreserving (A : Type*) [AddCommGroup A] [Fintype A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (h : Function.Bijective (fun x : A => x + x)) :
    MeasurePreserving (fun x : A => x + x) Measure.count Measure.count := by
  refine ⟨Measurable.of_discrete, ?_⟩
  ext s hs
  rw [Measure.map_apply Measurable.of_discrete hs, Measure.count_apply hs,
    Measure.count_apply MeasurableSet.of_discrete,
    Set.encard_preimage_of_bijective h]

end OMA.P2507b

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_13154.main := by
  intro A _ _ _ _
  refine ⟨⟨fun h => OMA.P2507b.odd_of_double_bijective A h, fun h => ?_⟩, fun h => ?_⟩
  · exact (OMA.P2507b.double_injective_of_odd A h).bijective_of_finite
  · exact OMA.P2507b.double_measurePreserving A
      (OMA.P2507b.double_injective_of_odd A h).bijective_of_finite
