import OMAStatements.S_mo_348652
import Mathlib

/-!
For an almost cyclic group with covering element `y`, the abelianization is
cyclic. If the group is nonabelian then this quotient is finite: a nonidentity
commutator is conjugate to a nonzero power of `y`. The derived subgroup is
almost cyclic with covering element `y` raised to the order of its image in
the abelianization. In fact this subgroup is perfect: modulo the second
derived subgroup every group element is a power of the image of `y`.

Finite presentation passes to a finite-index subgroup by Reidemeister–Schreier,
see C. F. Miller III, Combinatorial Group Theory, Theorem 4.3,
https://www.macs.hw.ac.uk/~lc45/Teaching/kggt/miller.pdf.
-/

namespace OMA.R_mo_348652_R1

open scoped commutatorElement

private def PowerCover {G : Type} [Group G] (y : G) : Prop :=
  ∀ x : G, ∃ (z : G) (n : ℤ), z * x * z⁻¹ = y ^ n

variable {G : Type} [Group G]

private theorem mem_derived {x : G} : x ∈ commutator G ↔ Abelianization.of x = 1 := by
  rw [← Abelianization.ker_of]
  rfl

private theorem abelian_power {y : G} (h : PowerCover y) (x : G) :
    ∃ n : ℤ, Abelianization.of x = (Abelianization.of y) ^ n := by
  obtain ⟨z, n, hn⟩ := h x
  have he := congrArg (Abelianization.of : G →* Abelianization G) hn
  simp only [map_mul, map_inv, map_zpow] at he
  rw [mul_comm (Abelianization.of z), mul_assoc, mul_inv_cancel, mul_one] at he
  exact ⟨n, he⟩

private theorem abelianization_finite {y : G} (h : PowerCover y)
    (hnonabelian : ∃ a b : G, a * b ≠ b * a) : Finite (Abelianization G) := by
  classical
  obtain ⟨a, b, hab⟩ := hnonabelian
  have hne : ⁅a, b⁆ ≠ (1 : G) := fun he => hab (commutatorElement_eq_one_iff_mul_comm.mp he)
  have hc : ⁅a, b⁆ ∈ commutator G := by
    rw [commutator_eq_closure]
    exact Subgroup.subset_closure (commutator_mem_commutatorSet a b)
  obtain ⟨z, n, he⟩ := h ⁅a, b⁆
  have hn : n ≠ 0 := by
    intro hzero
    subst n
    simp only [zpow_zero] at he
    apply hne
    calc
      ⁅a, b⁆ = z⁻¹ * (z * ⁅a, b⁆ * z⁻¹) * z := by group
      _ = 1 := by simp [he]
  have ht : IsOfFinOrder (Abelianization.of y) := by
    apply isOfFinOrder_iff_zpow_eq_one.mpr
    refine ⟨n, hn, ?_⟩
    have hmem : y ^ n ∈ commutator G := he ▸ (inferInstance : (commutator G).Normal).conj_mem _ hc z
    simpa only [map_zpow] using mem_derived.mp hmem
  let p : Fin (orderOf (Abelianization.of y)) → Abelianization G := fun i => (Abelianization.of y) ^ i.val
  refine Finite.of_surjective p ?_
  intro t
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) t
  obtain ⟨n, hn⟩ := abelian_power h x
  have hmem : Abelianization.of x ∈ Subgroup.zpowers (Abelianization.of y) := ⟨n, hn.symm⟩
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp (ht.mem_zpowers_iff_mem_range_orderOf.mp hmem)
  exact ⟨⟨j, Finset.mem_range.mp hj⟩, he⟩

private theorem derived_conjugator {y : G} (h : PowerCover y) (x : commutator G) :
    ∃ (u : commutator G) (n : ℤ), (u : G) * (x : G) * (u : G)⁻¹ = y ^ n := by
  obtain ⟨z, n, hz⟩ := h (x : G)
  obtain ⟨m, hm⟩ := abelian_power h z
  refine ⟨⟨(y ^ m)⁻¹ * z, ?_⟩, n, ?_⟩
  · exact mem_derived.mpr (by rw [map_mul, map_inv, map_zpow, hm, inv_mul_cancel])
  · change ((y ^ m)⁻¹ * z) * (x : G) * ((y ^ m)⁻¹ * z)⁻¹ = y ^ n
    calc
      _ = (y ^ m)⁻¹ * (z * (x : G) * z⁻¹) * y ^ m := by group
      _ = y ^ n := by
        rw [hz, ← zpow_neg, zpow_mul_comm y (-m) n, zpow_neg, mul_assoc, inv_mul_cancel, mul_one]

private theorem derived_cover {y : G} (h : PowerCover y) :
    ∃ v : commutator G, (v : G) = y ^ orderOf (Abelianization.of y) ∧ PowerCover v := by
  let d := orderOf (Abelianization.of y)
  have hp : y ^ d ∈ commutator G := mem_derived.mpr (by rw [map_pow, pow_orderOf_eq_one])
  let v : commutator G := ⟨y ^ d, hp⟩
  refine ⟨v, rfl, fun x => ?_⟩
  obtain ⟨u, n, hu⟩ := derived_conjugator h x
  have hn : y ^ n ∈ commutator G := hu ▸ ((u * x * u⁻¹).property)
  have hz : (Abelianization.of y) ^ n = 1 := by simpa only [map_zpow] using mem_derived.mp hn
  obtain ⟨m, hm⟩ := orderOf_dvd_iff_zpow_eq_one.mpr hz
  refine ⟨u, m, Subtype.ext ?_⟩
  change (u : G) * (x : G) * (u : G)⁻¹ = (y ^ d) ^ m
  rw [hu, hm, zpow_mul, zpow_natCast]

private theorem derived_perfect {y : G} (h : PowerCover y) : Group.IsPerfect (commutator G) := by
  let K := commutator G
  let D := ⁅K, K⁆
  let P := Subgroup.zpowers y
  have hK : K ≤ D ⊔ P := by
    intro x hx
    obtain ⟨u, n, hu⟩ := derived_conjugator h ⟨x, hx⟩
    have hc : ⁅(u : G), x⁆ ∈ D := Subgroup.commutator_mem_commutator u.property hx
    have hp : y ^ n ∈ P := ⟨n, rfl⟩
    have he : x = ⁅(u : G), x⁆⁻¹ * y ^ n := by
      rw [← hu, commutatorElement_def]
      group
    rw [he]
    exact (D ⊔ P).mul_mem ((show D ≤ D ⊔ P from le_sup_left) (D.inv_mem hc))
      ((show P ≤ D ⊔ P from le_sup_right) hp)
  have htop : D ⊔ P = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨n, hn⟩ := abelian_power h x
    have h₁ : x * (y ^ n)⁻¹ ∈ K := mem_derived.mpr (by
      rw [map_mul, map_inv, map_zpow, hn, mul_inv_cancel])
    have h₂ : y ^ n ∈ D ⊔ P := (show P ≤ D ⊔ P from le_sup_right) ⟨n, rfl⟩
    simpa [mul_assoc] using (D ⊔ P).mul_mem (hK h₁) h₂
  have hKD : K ≤ D := Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top htop inferInstance
  exact Subgroup.isPerfect_iff.mpr (le_antisymm (Subgroup.commutator_le_right _ _) hKD)

private def FiniteIndexPresentation : Prop := ∀ (G : Type) [Group G] [Group.IsFinitelyPresented G]
  (H : Subgroup G) [H.FiniteIndex], Group.IsFinitelyPresented H

private def DerivedWitness : Prop := ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧
  (commutator G).FiniteIndex ∧ Infinite (commutator G) ∧ Group.IsPerfect (commutator G) ∧
  ∃ y : commutator G, PowerCover y

private def PerfectWitness : Prop := ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧
  Infinite G ∧ Group.IsPerfect G ∧ ∃ y : G, PowerCover y

private theorem perfect_witness (hRS : FiniteIndexPresentation) (h : DerivedWitness) : PerfectWitness := by
  obtain ⟨G, _, _, _, hinf, hperfect, y, hy⟩ := h
  exact ⟨commutator G, inferInstance, hRS G _, hinf, hperfect, y, hy⟩

private theorem original_of_perfect (h : PerfectWitness) : type_of% @OMA.S_mo_348652.main := by
  obtain ⟨G, hG, hfp, hinf, hperfect, y, hcover⟩ := h
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  have hy : y ≠ 1 := by
    intro he
    obtain ⟨z, n, hz⟩ := hcover x
    rw [he, one_zpow] at hz
    apply hx
    calc
      x = z⁻¹ * (z * x * z⁻¹) * z := by group
      _ = 1 := by simp [hz]
  have hnab : ∃ a b : G, a * b ≠ b * a := by
    by_contra! hcomm
    have hbot : commutator G = ⊥ := (commutator_eq_bot_iff G).mpr ⟨⟨hcomm⟩⟩
    exact hx (Subgroup.mem_bot.mp (hbot ▸ Group.IsPerfect.mem_commutator (g := x)))
  refine ⟨G, hG, hfp, hinf, hnab, y, hy, fun u hu => ?_⟩
  obtain ⟨z, n, hz⟩ := hcover u
  refine ⟨z, n, fun hn => hu ?_, hz⟩
  subst n
  rw [zpow_zero] at hz
  calc
    u = z⁻¹ * (z * u * z⁻¹) * z := by group
    _ = 1 := by simp [hz]

/-- The finite-index case of the Reidemeister–Schreier presentation theorem. -/
def H1 : Prop := FiniteIndexPresentation

/-- A finitely presented group whose derived subgroup is infinite, perfect,
finite index, and has a cyclic subgroup intersecting every conjugacy class. -/
def H2 : Prop := DerivedWitness

theorem main : H1 → H2 → type_of% @OMA.S_mo_348652.main :=
  fun hRS h => original_of_perfect (perfect_witness hRS h)

private theorem normal_form (h : type_of% @OMA.S_mo_348652.main) : H2 := by
  obtain ⟨G, hG, hfp, hinf, hnab, y, _, hy⟩ := h
  have hcover : PowerCover y := by
    intro x
    by_cases hx : x = 1
    · exact ⟨1, 0, by simp [hx]⟩
    · obtain ⟨z, n, _, hz⟩ := hy x hx
      exact ⟨z, n, hz⟩
  let K := commutator G
  have : Finite (G ⧸ K) := abelianization_finite hcover hnab
  have : K.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hKinfinite : Infinite K := by
    rw [← not_finite_iff_infinite]
    intro hf
    exact not_finite_iff_infinite.mpr hinf
      ((Subgroup.finite_iff_finite_and_finiteIndex K).mpr ⟨hf, inferInstance⟩)
  obtain ⟨v, _, hv⟩ := derived_cover hcover
  exact ⟨G, hG, hfp, inferInstance, hKinfinite, derived_perfect hcover, v, hv⟩

private theorem perfect_form_iff (hRS : H1) : PerfectWitness ↔ type_of% @OMA.S_mo_348652.main :=
  ⟨original_of_perfect, fun h => perfect_witness hRS (normal_form h)⟩

end OMA.R_mo_348652_R1
