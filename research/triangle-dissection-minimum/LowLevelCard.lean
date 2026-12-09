import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Real.Basic
open Classical
namespace TriLower

theorem three_doubleton_levels (level width : Fin 14→ℝ) (nonzero : ∀ z,width z≠0)
    (nonneg : ∀ z,0≤level z) (upper : ∀ z,level z<1)
    (balance : ∀ h,(∑ z,if level z=h then width z else 0)=if h=0 then 1 else 0)
    (source : 2≤(Finset.univ.filter fun z=>level z=0).card)
    (high : 5≤((Finset.univ.image level).erase 0).card) :
    ∃ h : Fin 3→ℝ, Function.Injective h ∧ ∀ i,0<h i ∧ h i<1 ∧
      (Finset.univ.filter fun z=>level z=h i).card=2 := by
  classical
  let H := (Finset.univ.image level).erase 0
  let g (l : ℝ) := (Finset.univ.filter fun z=>level z=l).card
  let A := H.filter fun l=>g l=2
  let B := H\A
  have every (l : ℝ) (mem : l∈H) : 2≤g l := by
    have zt := Finset.mem_erase.mp mem
    obtain ⟨z,_,hz⟩ := Finset.mem_image.mp zt.2
    have hm : z∈Finset.univ.filter fun v=>level v=l := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
    have pos : 0<g l := Finset.card_pos.mpr ⟨z,hm⟩
    by_contra! bad
    have c : g l=1 := by omega
    obtain ⟨a,eq⟩ := Finset.card_eq_one.mp c
    have s := balance l
    rw [←Finset.sum_filter,eq,Finset.sum_singleton,if_neg zt.1] at s
    exact nonzero a s
  have big (l) (m : l∈B) : 3≤g l := by
    obtain ⟨ht,ha⟩ := Finset.mem_sdiff.mp m
    have ne : g l≠2 := fun h=>ha (Finset.mem_filter.mpr ⟨ht,h⟩)
    have := every _ ht; omega
  have sub : A⊆H := Finset.filter_subset _ _
  have ds : Disjoint A B := Finset.disjoint_sdiff
  have total : A∪B=H := Finset.union_sdiff_of_subset sub
  have cc : A.card+B.card=H.card := (Finset.card_union_of_disjoint ds).symm.trans (congrArg Finset.card total)
  change 2≤g 0 at source
  have cover : (∑ l∈H,g l)+g 0=14 := by
    have neq : 0∉H := by simp [H]
    rw [Nat.add_comm _ (g 0),←Finset.sum_insert (f:=g) neq,show insert 0 H=Finset.univ.image level by
      apply Finset.insert_erase
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<g 0 by omega)
      exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩]
    rw [show (∑ l∈Finset.univ.image level,g l)=(Finset.univ.filter fun x=>level x∈Finset.univ.image level).card from
      Finset.sum_card_fiberwise_eq_card_filter ..]
    simp
  have asum : (∑ l∈A,g l)=2*A.card := by
    rw [Finset.sum_congr rfl (fun l hl=> (Finset.mem_filter.mp hl).2)]
    simp [Nat.mul_comm,A]
  have bsum : (∑ _∈B,(3:ℕ))≤∑ l∈B,g l := Finset.sum_le_sum big
  simp only [Finset.sum_const,smul_eq_mul] at bsum
  rw [←total,Finset.sum_union ds,asum] at cover
  have enough : 3≤A.card := by change 5≤H.card at high; change 2≤g 0 at source; omega
  obtain ⟨S,inc,card⟩ := Finset.exists_subset_card_eq enough
  have cS : Fintype.card S=3 := by simpa using card
  let E := (Fintype.equivFinOfCardEq cS).symm
  refine ⟨fun v=>(E v).val, Subtype.val_injective.comp E.injective,?_⟩
  intro i
  obtain ⟨hm,count⟩ := Finset.mem_filter.mp (inc (E i).property)
  obtain ⟨nz,rng⟩ := Finset.mem_erase.mp hm
  obtain ⟨z,_,hz⟩ := Finset.mem_image.mp rng
  refine ⟨lt_of_le_of_ne ?_ nz.symm,?_,count⟩
  · simpa only [←hz] using nonneg z
  · simpa only [←hz] using upper z

end TriLower
