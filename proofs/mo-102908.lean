import OMAStatements.S_mo_102908
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Counterexample of Derek Holt, https://math.stackexchange.com/a/174155 .
The concrete group is the zero-sum plane in F5^3, acted on by S3 through
coordinate permutations. All subgroup and element counts are checked by
Lean kernel reduction; no native evaluator is used as a proof.
-/

namespace OMA.S_mo_102908

def plane : AddSubgroup (Fin 3 → ZMod 5) where
  carrier := {v | ∑ i, v i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change ∑ i, (a i + b i) = 0
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    change ∑ i, -a i = 0
    rw [Finset.sum_neg_distrib, ha, neg_zero]

def planeEquiv : plane ≃ ZMod 5 × ZMod 5 where
  toFun v := (v.1 0, v.1 1)
  invFun v := ⟨![v.1, v.2, -v.1-v.2], by simp [plane, Fin.sum_univ_succ]⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    have hv : v.1 0 + v.1 1 + v.1 2 = 0 := by
      simpa [plane, Fin.sum_univ_succ, add_assoc] using v.2
    fin_cases i <;> simp
    linear_combination -hv
  right_inv v := by simp

instance planeFintype : Fintype plane := Fintype.ofEquiv _ planeEquiv.symm

def permPlane (σ : Equiv.Perm (Fin 3)) : plane ≃+ plane where
  toFun v := ⟨fun i => v.1 (σ⁻¹ i), by
    change ∑ i, v.1 (σ⁻¹ i) = 0
    rw [Equiv.sum_comp]
    exact v.2⟩
  invFun v := ⟨fun i => v.1 (σ i), by
    change ∑ i, v.1 (σ i) = 0
    rw [Equiv.sum_comp]
    exact v.2⟩
  left_inv v := by apply Subtype.ext; funext i; simp
  right_inv v := by apply Subtype.ext; funext i; simp
  map_add' v w := by rfl

abbrev V := Multiplicative plane

def action : Equiv.Perm (Fin 3) →* MulAut V where
  toFun σ := AddEquiv.toMultiplicative (permPlane σ)
  map_one' := by
    ext v i
    rfl
  map_mul' σ τ := by
    ext v i
    rfl

def permList : Fin 6 → Equiv.Perm (Fin 3) := ![1,
  Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
  Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1]

theorem permList_bijective : Function.Bijective permList := by
  apply (Fintype.bijective_iff_injective_and_card permList).mpr
  constructor
  · decide
  · norm_num [Fintype.card_perm, Nat.factorial]

instance permFintype : Fintype (Equiv.Perm (Fin 3)) :=
  Fintype.ofSurjective permList permList_bijective.surjective

abbrev G := V ⋊[action] Equiv.Perm (Fin 3)

instance groupFintype : Fintype G := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

instance groupDecidableEq : DecidableEq G := fun a b =>
  decidable_of_iff (a.left = b.left ∧ a.right = b.right)
    ⟨fun h => SemidirectProduct.ext h.1 h.2,
      fun h => ⟨congrArg SemidirectProduct.left h, congrArg SemidirectProduct.right h⟩⟩

theorem exactOrder_iff_orderOf {H : Type*} [Group H] (k : ℕ) (hk : 0 < k) (g : H) :
    HasExactOrder k g ↔ orderOf g = k := by
  rw [orderOf_eq_iff hk]
  constructor
  · rintro ⟨_, hpow, hmin⟩
    exact ⟨hpow, fun i hi hi0 => hmin ⟨i, hi⟩ hi0⟩
  · rintro ⟨hpow, hmin⟩
    exact ⟨hk, hpow, fun i hi0 => hmin i.val i.isLt hi0⟩

theorem powers_eq_generated {H : Type*} [Group H] [DecidableEq H]
    (k : ℕ) (hk : 0 < k) (g : H) (hg : HasExactOrder k g) :
    ((Finset.range k).image (g ^ ·) : Set H) = Subgroup.zpowers g := by
  have ho := (exactOrder_iff_orderOf k hk g).mp hg
  have hf : IsOfFinOrder g := orderOf_pos_iff.mp (ho ▸ hk)
  ext x
  simpa [ho] using (hf.mem_zpowers_iff_mem_range_orderOf (y := x)).symm

def kernel : Subgroup G := SemidirectProduct.rightHom.ker

instance : kernel.Normal := inferInstanceAs SemidirectProduct.rightHom.ker.Normal

def kernelEquiv : kernel ≃ V where
  toFun g := g.1.left
  invFun v := ⟨SemidirectProduct.inl v, by simp [kernel]⟩
  left_inv g := by
    apply Subtype.ext
    apply SemidirectProduct.ext
    · rfl
    · exact g.2.symm
  right_inv v := rfl

theorem card_V : Nat.card V = 25 := by
  rw [Nat.card_eq_fintype_card]
  change Fintype.card plane = 25
  rw [Fintype.ofEquiv_card]
  decide

theorem card_G : Nat.card G = 150 := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, card_V]
  rw [Nat.card_eq_fintype_card]
  decide

theorem card_kernel : Nat.card kernel = 25 := by
  rw [Nat.card_congr kernelEquiv, card_V]

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def sylow : Sylow 5 G :=
  (IsPGroup.of_card (show Nat.card kernel = 5 ^ 2 by rw [card_kernel]; norm_num)).toSylow (by
    have h := kernel.card_mul_index
    rw [card_kernel, card_G] at h
    have hi : kernel.index = 6 := by omega
    rw [hi]
    decide)

instance : (sylow : Subgroup G).Normal := inferInstanceAs kernel.Normal

theorem card_sylow : Nat.card sylow = 5 ^ 2 := by
  change Nat.card kernel = 5 ^ 2
  rw [card_kernel]
  norm_num


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem elementCount_five : elementCount (G := G) 5 = 24 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem cyclicCount_five : cyclicSubgroupCount (G := G) 5 = 6 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem cyclicCount_two : cyclicSubgroupCount (G := G) 2 = 15 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem elementCount_ten : elementCount (G := G) 10 = 60 := by decide +kernel

end OMA.S_mo_102908

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_102908.main) := by
  intro h
  have hd := h OMA.S_mo_102908.G 5 OMA.S_mo_102908.sylow (by decide)
    inferInstance OMA.S_mo_102908.card_sylow
    OMA.S_mo_102908.cyclicCount_five OMA.S_mo_102908.cyclicCount_two
  rw [OMA.S_mo_102908.elementCount_five, OMA.S_mo_102908.elementCount_ten] at hd
  norm_num at hd
