import OMAStatements.S_mo_255073
import Mathlib.Tactic

/-!
Independent proof of the multiplication-table/Möbius criterion in the target.
Source: Marius Tarnauceanu, MathOverflow255073,
https://mathoverflow.net/questions/255073 (CC BY-SA).
The formal criterion is due to @alireza-karimi, PR119142.
This verifies the explicit counting criterion, without a structural classification.
-/

namespace D8Fix
open Finset

noncomputable def cnt {F : Type*} [Fintype F] (p : F → Prop) : ℤ := by
  classical
  exact ∑ a, if p a then 1 else 0

lemma cnt_nonneg {F : Type*} [Fintype F] (p : F → Prop) : 0≤cnt p := by
  classical
  unfold cnt
  apply Finset.sum_nonneg
  intro a ha
  split_ifs <;> norm_num

lemma one_le_cnt {F : Type*} [Fintype F] (p : F → Prop) (a : F) (ha : p a) : 1≤cnt p := by
  classical
  unfold cnt
  have h : (if p a then (1:ℤ) else 0) ≤ ∑ x : F, if p x then 1 else 0 :=
    Finset.single_le_sum (f := fun x : F => if p x then (1:ℤ) else 0) (fun x _ => by split_ifs <;> norm_num) (Finset.mem_univ a)
  simpa only [if_pos ha] using h

lemma cnt_zero {F : Type*} [Fintype F] (p : F → Prop) :
    cnt p=0 ↔ ∀ a, ¬p a := by
  classical
  constructor
  · intro h a ha
    have hp := one_le_cnt p a ha
    rw [h] at hp
    omega
  · intro h
    unfold cnt
    apply Finset.sum_eq_zero
    intro a ha
    rw [if_neg (h a)]

lemma cnt_congr {F : Type*} [Fintype F] (p q : F → Prop) (h : ∀ a, p a↔q a) :
    cnt p=cnt q := by
  classical
  unfold cnt
  apply Finset.sum_congr rfl
  intro a ha
  rw [h a]

lemma card_cnt {F : Type*} [Fintype F] (p : F → Prop) :
    (Nat.card {a // p a} : ℤ)=cnt p := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  unfold cnt
  rw [Finset.sum_boole]

lemma sum_fibers {F X : Type*} [Fintype F] (f : F → X) (s : Finset X) :
    ∑ x ∈ s, cnt (fun a => f a=x) = cnt (fun a => f a∈s) := by
  classical
  unfold cnt
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  simp

lemma cnt_pair {F : Type*} [Fintype F] (p q : F → Prop) :
    cnt p*cnt q = cnt (fun a : F×F => p a.1 ∧ q a.2) := by
  classical
  unfold cnt
  rw [Finset.sum_mul_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hp : p a <;> by_cases hq : q b <;> simp [hp,hq]

section Inversion
variable {F X : Type*} [Fintype F] [PartialOrder X] [LocallyFiniteOrder X] [DecidableEq X]

lemma lower_inv [OrderBot X] (f : F → X) (x : X) :
    ∑ y ∈ Iic x, IncidenceAlgebra.mu ℤ y x * cnt (fun a => f a≤y) = cnt (fun a => f a=x) := by
  classical
  have h (y : X) : cnt (fun a => f a≤y) = ∑ z ∈ Iic y, cnt (fun a => f a=z) := by
    simpa only [Finset.mem_Iic] using (sum_fibers f (Iic y)).symm
  exact (IncidenceAlgebra.moebius_inversion_bot _ _ h x).symm

lemma upper_inv [OrderTop X] (f : F → X) (x : X) :
    ∑ y ∈ Ici x, IncidenceAlgebra.mu ℤ x y * cnt (fun a => y≤f a) = cnt (fun a => f a=x) := by
  classical
  have h (y : X) : cnt (fun a => y≤f a) = ∑ z ∈ Ici y, cnt (fun a => f a=z) := by
    simpa only [Finset.mem_Ici] using (sum_fibers f (Ici y)).symm
  exact (IncidenceAlgebra.moebius_inversion_top _ _ h x).symm

end Inversion

section Lattice
variable {F X : Type*} [Fintype F] [Lattice X]

lemma pair_upper (f : F → X) (x : X) :
    cnt (fun a => x≤f a)^2 = cnt (fun p : F×F => x≤f p.1⊓f p.2) := by
  rw [pow_two,cnt_pair]
  apply cnt_congr
  intro p
  exact le_inf_iff.symm

lemma pair_lower (f : F → X) (x : X) :
    cnt (fun a => f a≤x)^2 = cnt (fun p : F×F => f p.1⊔f p.2≤x) := by
  rw [pow_two,cnt_pair]
  apply cnt_congr
  intro p
  exact sup_le_iff.symm

lemma upper_square [LocallyFiniteOrder X] [OrderTop X] [DecidableEq X] (f : F → X) (x : X) :
    ∑ y ∈ Ici x, IncidenceAlgebra.mu ℤ x y * cnt (fun a => y≤f a)^2 =
      cnt (fun p : F×F => f p.1⊓f p.2=x) := by
  simp_rw [pair_upper]
  exact upper_inv (fun p : F×F => f p.1⊓f p.2) x

lemma lower_square [LocallyFiniteOrder X] [OrderBot X] [DecidableEq X] (f : F → X) (x : X) :
    ∑ y ∈ Iic x, IncidenceAlgebra.mu ℤ y x * cnt (fun a => f a≤y)^2 =
      cnt (fun p : F×F => f p.1⊔f p.2=x) := by
  simp_rw [pair_lower]
  exact lower_inv (fun p : F×F => f p.1⊔f p.2) x

noncomputable def missing (f : F → X) (x : X) : ℤ := by
  classical
  exact if cnt (fun a => f a=x)=0 then
    cnt (fun p : F×F => f p.1⊓f p.2=x) + cnt (fun p : F×F => f p.1⊔f p.2=x) else 0

lemma missing_nonneg (f : F → X) (x : X) : 0≤missing f x := by
  classical
  unfold missing
  split_ifs
  · exact add_nonneg (cnt_nonneg _) (cnt_nonneg _)
  · exact le_rfl

noncomputable def total [Fintype X] (f : F → X) : ℤ := ∑ x, missing f x

lemma missing_le_total [Fintype X] (f : F → X) (x : X) : missing f x≤total f := by
  classical
  unfold total
  exact Finset.single_le_sum (fun y _ => missing_nonneg f y) (Finset.mem_univ x)

lemma range_lattice [Fintype X] (f : F → X) :
    IsSublattice (Set.range f) ↔ total f=0 := by
  classical
  constructor
  · intro hc
    unfold total
    apply Finset.sum_eq_zero
    intro x hx
    unfold missing
    split_ifs with hw
    · have hnot := (cnt_zero (fun a => f a=x)).mp hw
      have hm : cnt (fun p : F×F => f p.1⊓f p.2=x)=0 := by
        apply (cnt_zero _).mpr
        rintro ⟨a,b⟩ hab
        obtain ⟨c,hc⟩ := hc.infClosed ⟨a,rfl⟩ ⟨b,rfl⟩
        exact hnot c (hc.trans hab)
      have hj : cnt (fun p : F×F => f p.1⊔f p.2=x)=0 := by
        apply (cnt_zero _).mpr
        rintro ⟨a,b⟩ hab
        obtain ⟨c,hc⟩ := hc.supClosed ⟨a,rfl⟩ ⟨b,rfl⟩
        exact hnot c (hc.trans hab)
      rw [hm,hj]
      rfl
    · rfl
  · intro ht
    constructor
    · intro x hx y hy
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      by_contra hnot
      have hz : cnt (fun c => f c=f a⊔f b)=0 := (cnt_zero _).mpr (fun c h => hnot ⟨c,h⟩)
      have hp : 1≤cnt (fun p : F×F => f p.1⊔f p.2=f a⊔f b) := one_le_cnt _ (a,b) rfl
      have hn := cnt_nonneg (fun p : F×F => f p.1⊓f p.2=f a⊔f b)
      have hh := missing_le_total f (f a⊔f b)
      unfold missing at hh
      rw [if_pos hz,ht] at hh
      omega
    · intro x hx y hy
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      by_contra hnot
      have hz : cnt (fun c => f c=f a⊓f b)=0 := (cnt_zero _).mpr (fun c h => hnot ⟨c,h⟩)
      have hp : 1≤cnt (fun p : F×F => f p.1⊓f p.2=f a⊓f b) := one_le_cnt _ (a,b) rfl
      have hn := cnt_nonneg (fun p : F×F => f p.1⊔f p.2=f a⊓f b)
      have hh := missing_le_total f (f a⊓f b)
      unfold missing at hh
      rw [if_pos hz,ht] at hh
      omega

end Lattice
end D8Fix
namespace D8Group
noncomputable section
open OMA.S_mo_255073 D8Fix Finset
open scoped OMA.S_mo_255073

variable {G : Type*} [Group G] [Finite G]

local instance : Fintype G := Fintype.ofFinite G
local instance : Finite (G →* G) :=
  Finite.of_injective (fun f : G →* G => (f : G → G)) DFunLike.coe_injective
local instance : Fintype (G →* G) := Fintype.ofFinite _
local instance : Finite (G ≃* G) :=
  Finite.of_injective (fun f : G ≃* G => (f : G → G)) DFunLike.coe_injective
local instance : Fintype (G ≃* G) := Fintype.ofFinite _

abbrev EndoFix (H : Subgroup G) := {f : G →* G // ∀ x ∈ H, f x=x}
local instance (H : Subgroup G) : Fintype (EndoFix H) := Fintype.ofFinite _

lemma le_fixed_iff (H : Subgroup G) (e : G ≃* G) :
    H≤fixedSubgroup e ↔ ∀ x ∈ H, e x=x := Iff.rfl

def tableEquiv (H J : Subgroup G) :
    {f : EndoFix H // f.val.range≤J} ≃ {g : G →* J // ∀ x ∈ H, (g x : G)=x} where
  toFun f := ⟨f.val.val.codRestrict J (fun x => f.property (MonoidHom.mem_range.mpr ⟨x,rfl⟩)),
    fun x hx => f.val.property x hx⟩
  invFun g := ⟨⟨J.subtype.comp g.val,g.property⟩,by
    intro y hy
    obtain ⟨x,rfl⟩ := MonoidHom.mem_range.mp hy
    exact (g.val x).property⟩
  left_inv f := Subtype.ext (Subtype.ext (MonoidHom.ext (fun x => rfl)))
  right_inv g := Subtype.ext (MonoidHom.ext (fun x => Subtype.ext rfl))

lemma table_eq_cnt (H J : Subgroup G) :
    tableCount H J = cnt (fun f : EndoFix H => f.val.range≤J) := by
  classical
  unfold tableCount
  rw [← Nat.card_congr (tableEquiv H J)]
  exact card_cnt _

def topEquiv (H : Subgroup G) :
    {f : EndoFix H // f.val.range=⊤} ≃ {e : G ≃* G // H≤fixedSubgroup e} where
  toFun f := by
    have hs : Function.Surjective f.val.val := MonoidHom.range_eq_top.mp f.property
    let e := MulEquiv.ofBijective f.val.val ⟨Finite.injective_iff_surjective.mpr hs,hs⟩
    refine ⟨e,(le_fixed_iff H e).mpr ?_⟩
    intro x hx
    exact f.val.property x hx
  invFun e := ⟨⟨e.val.toMonoidHom,(le_fixed_iff H e.val).mp e.property⟩,
    MonoidHom.range_eq_top.mpr e.val.surjective⟩
  left_inv f := Subtype.ext (Subtype.ext (MonoidHom.ext (fun x => rfl)))
  right_inv e := Subtype.ext (MulEquiv.ext (fun x => rfl))

lemma containing_eq_cnt (H : Subgroup G) :
    containingCount H = cnt (fun e : G ≃* G => H≤fixedSubgroup e) := by
  classical
  unfold containingCount lowerTransform
  simp_rw [table_eq_cnt]
  rw [lower_inv]
  rw [← card_cnt,Nat.card_congr (topEquiv H)]
  exact card_cnt _

lemma exact_eq_cnt (H : Subgroup G) :
    exactCount H = cnt (fun e : G ≃* G => fixedSubgroup e=H) := by
  classical
  unfold exactCount upperTransform
  simp_rw [containing_eq_cnt]
  exact upper_inv (fixedSubgroup (G := G)) H

lemma contained_eq_cnt (H : Subgroup G) :
    containedCount H = cnt (fun e : G ≃* G => fixedSubgroup e≤H) := by
  classical
  unfold containedCount
  simp_rw [exact_eq_cnt]
  simpa only [Finset.mem_Iic] using sum_fibers (fixedSubgroup (G := G)) (Iic H)

lemma upper_pair (H : Subgroup G) :
    upperTransform (fun J => containingCount J^2) H =
      cnt (fun p : (G ≃* G)×(G ≃* G) => fixedSubgroup p.1⊓fixedSubgroup p.2=H) := by
  classical
  unfold upperTransform
  simp_rw [containing_eq_cnt]
  exact upper_square (fixedSubgroup (G := G)) H

lemma lower_pair (H : Subgroup G) :
    lowerTransform (fun J => containedCount J^2) H =
      cnt (fun p : (G ≃* G)×(G ≃* G) => fixedSubgroup p.1⊔fixedSubgroup p.2=H) := by
  classical
  unfold lowerTransform
  simp_rw [contained_eq_cnt]
  exact lower_square (fixedSubgroup (G := G)) H

lemma obstruction_eq_total : obstruction G = total (fixedSubgroup (G := G)) := by
  classical
  simp only [obstruction,total,missing,exact_eq_cnt,upper_pair,lower_pair]

lemma fixedCriterion :
    IsSublattice (Set.range (fixedSubgroup (G := G))) ↔ obstruction G=0 := by
  rw [obstruction_eq_total]
  exact range_lattice (fixedSubgroup (G := G))

end
end D8Group
theorem OMA.solution : type_of% @OMA.S_mo_255073.main := by
  intro G _ _
  exact D8Group.fixedCriterion (G := G)
