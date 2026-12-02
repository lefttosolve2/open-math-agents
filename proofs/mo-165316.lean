import OMAStatements.S_mo_165316
import Mathlib

-- Problem: mo-165316
-- Upstream: formal-conjectures statements/mo-165316.lean (declaration OMA.S_mo_165316.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Counterexample: G = ULift (Multiplicative ℤ × SL(2, ZMod 3)), M = preimage of the cyclic subgroup
C = ⟨c⟩ of order 6 (c = -[[1,1],[0,1]]). M ≅ ℤ × C₆ is abelian. C is maximal in SL(2,3): a subgroup
strictly above C has order 12 or 24, and order 12 means index 2, so it holds every square, and the
products of two squares already give all 24 elements. So M is maximal. But SL(2,3) is not
metabelian: ⁅⁅a,b⁆,⁅a,y⁆⁆ = -1 for explicit a, b, y. G maps onto SL(2,3), so G'' ≠ 1.
-/

namespace OMA.D_mo_165316

open scoped commutatorElement

abbrev SL3 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

def mk (a b c d : ZMod 3) (h : a * d - b * c = 1) : SL3 :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact h⟩

def c0 : SL3 := mk 2 2 0 2 (by decide)
def a0 : SL3 := mk 0 1 2 0 (by decide)
def b0 : SL3 := mk 0 1 2 1 (by decide)
def y0 : SL3 := mk 0 1 2 2 (by decide)

lemma card_SL3 : Nat.card SL3 = 24 := by
  rw [Nat.card_eq_fintype_card]; rfl

lemma orderOf_c0 : orderOf c0 = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, ?_⟩
  decide

def C : Subgroup SL3 := Subgroup.zpowers c0

lemma card_C : Nat.card C = 6 := by
  rw [C, Nat.card_zpowers, orderOf_c0]

lemma C_comm : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x := by
  intro x hx y hy
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  exact zpow_mul_comm c0 i j

lemma sq_cover : ∀ x : SL3, ∃ p ∈ (Finset.univ : Finset (SL3 × SL3)), x = p.1 ^ 2 * p.2 ^ 2 := by
  decide +kernel

lemma C_ne_top : C ≠ ⊤ := by
  intro h
  have := card_C
  rw [h, Subgroup.card_top, card_SL3] at this
  norm_num at this

lemma C_coatom : IsCoatom C := by
  refine ⟨C_ne_top, fun K hK => ?_⟩
  have hle := hK.le
  have h6 : 6 ∣ Nat.card K := card_C ▸ Subgroup.card_dvd_of_le hle
  have h24 : Nat.card K ∣ 24 := card_SL3 ▸ Subgroup.card_subgroup_dvd_card K
  have hk : Nat.card K ≤ 24 := Nat.le_of_dvd (by norm_num) h24
  have hne : Nat.card K ≠ 6 := by
    intro h
    exact hK.ne (Subgroup.eq_of_le_of_card_ge hle (by rw [h, card_C]))
  obtain ⟨m, hm⟩ := h6
  have : m = 2 ∨ m = 4 := by
    have hm4 : m ≤ 4 := by omega
    interval_cases m <;> simp_all
  rcases this with rfl | rfl
  · exfalso
    have hidx : K.index = 2 := by
      have := Subgroup.card_mul_index K
      rw [hm, card_SL3] at this
      omega
    have htop : K = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨p, _, rfl⟩ := sq_cover x
      exact K.mul_mem (Subgroup.sq_mem_of_index_two hidx _) (Subgroup.sq_mem_of_index_two hidx _)
    have := hm
    rw [htop, Subgroup.card_top, card_SL3] at this
    norm_num at this
  · exact (Subgroup.card_eq_iff_eq_top K).mp (by rw [hm, card_SL3])

abbrev H0 := Multiplicative ℤ × SL3

def M0 : Subgroup H0 := C.comap (MonoidHom.snd (Multiplicative ℤ) SL3)

lemma M0_comm : IsMulCommutative M0 :=
  IsMulCommutative.of_setLike_mul_comm fun p hp q hq =>
    Prod.ext (mul_comm p.1 q.1) (C_comm p.2 hp q.2 hq)

lemma M0_coatom : IsCoatom M0 := by
  refine ⟨fun h => C_ne_top ?_, fun K hK => ?_⟩
  · rw [eq_top_iff]
    intro x _
    have : ((1 : Multiplicative ℤ), x) ∈ M0 := h ▸ Subgroup.mem_top _
    exact this
  · have hCL : C < K.map (MonoidHom.snd (Multiplicative ℤ) SL3) := by
      refine lt_of_le_of_ne (fun x hx => ⟨((1 : Multiplicative ℤ), x), hK.le hx, rfl⟩) ?_
      intro hEq
      obtain ⟨p, hpK, hpM⟩ := SetLike.exists_of_lt hK
      apply hpM
      have : p.2 ∈ K.map (MonoidHom.snd (Multiplicative ℤ) SL3) := ⟨p, hpK, rfl⟩
      rw [← hEq] at this
      exact this
    have hL := C_coatom.2 _ hCL
    rw [eq_top_iff]
    intro q _
    have hq2 : q.2 ∈ K.map (MonoidHom.snd (Multiplicative ℤ) SL3) := hL ▸ Subgroup.mem_top _
    obtain ⟨p, hpK, hp⟩ := hq2
    have h1 : ((q.1 * p.1⁻¹ : Multiplicative ℤ), (1 : SL3)) ∈ K := hK.le (C.one_mem)
    have : q = ((q.1 * p.1⁻¹ : Multiplicative ℤ), (1 : SL3)) * p := by
      refine Prod.ext ?_ ?_
      · simp
      · simp only [Prod.snd_mul, one_mul]
        exact hp.symm
    rw [this]
    exact K.mul_mem h1 hpK

lemma comm_val : ⁅⁅a0, b0⁆, ⁅a0, y0⁆⁆ = (mk 2 0 0 2 (by decide)) := by
  decide +kernel

lemma not_metabelian : derivedSeries SL3 2 ≠ ⊥ := by
  intro h
  have hmem : ⁅⁅a0, b0⁆, ⁅a0, y0⁆⁆ ∈ derivedSeries SL3 2 := by
    rw [derivedSeries_succ, derivedSeries_succ, derivedSeries_zero]
    exact Subgroup.commutator_mem_commutator
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  rw [h, Subgroup.mem_bot, comm_val] at hmem
  exact absurd hmem (by decide)

end OMA.D_mo_165316

open OMA.D_mo_165316 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165316.main) := by
  intro h
  let e : ULift H0 ≃* H0 := MulEquiv.ulift
  have : Infinite H0 := inferInstance
  have := M0_comm
  have hM : IsCoatom (M0.comap (e : ULift H0 →* H0)) := (Subgroup.isCoatom_comap e).mpr M0_coatom
  have hC : IsMulCommutative (M0.comap (e : ULift H0 →* H0)) :=
    Subgroup.comap_injective_isMulCommutative M0 e.injective
  have h2 := (@h (ULift H0) _ (Infinite.of_injective ULift.up ULift.up_injective) ⟨_, hM, hC⟩).2
  let f : ULift H0 →* SL3 := (MonoidHom.snd (Multiplicative ℤ) SL3).comp (e : ULift H0 →* H0)
  have hf : Function.Surjective f := fun x => ⟨e.symm ((1 : Multiplicative ℤ), x), by simp [f]⟩
  apply not_metabelian
  rw [← map_derivedSeries_eq hf 2, h2, Subgroup.map_bot]
