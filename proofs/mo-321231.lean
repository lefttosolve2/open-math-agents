import OMAStatements.S_mo_321231
import Mathlib

open OMA.S_mo_321231

namespace Counter

structure Tree where
  path : List Bool

instance : PartialOrder Tree where
  le a b := b.path <+: a.path
  le_refl a := List.prefix_refl a.path
  le_trans _ _ _ h k := k.trans h
  le_antisymm a b h k := by
    change b.path <+: a.path at h
    change a.path <+: b.path at k
    have hl := Nat.le_antisymm k.length_le h.length_le
    obtain ⟨t, ht⟩ := k
    have hlen : t.length = 0 := by simpa [← ht] using hl
    have hempty : t = [] := List.length_eq_zero_iff.mp hlen
    have he : a.path = b.path := by simpa [hempty] using ht
    cases a
    cases b
    congr 1

def child (a : Tree) (b : Bool) : Tree := ⟨a.path ++ [b]⟩

theorem below (a : Tree) (b : Bool) : child a b ≤ a := List.prefix_append ..

theorem split (a : Tree) (x : Tree) : ¬ (x ≤ child a true ∧ x ≤ child a false) := by
  rintro ⟨⟨s,hs⟩,⟨t,ht⟩⟩
  change (a.path ++ [true]) ++ s = x.path at hs
  change (a.path ++ [false]) ++ t = x.path at ht
  simpa using hs.trans ht.symm

theorem idem {P : Type} [PartialOrder P] (U : Set P) : dn (dn U) = dn U := by
  ext p; constructor
  · intro h q hq
    obtain ⟨r,hr,k⟩ := h q hq
    obtain ⟨s,hs,l⟩ := k r le_rfl
    exact ⟨s,hs.trans hr,l⟩
  · intro h q hq
    exact ⟨q,le_rfl,fun r hr => h r (hr.trans hq)⟩

theorem dn_empty {P : Type} [PartialOrder P] : dn (∅ : Set P) = ∅ := by
  ext p; constructor
  · intro h
    obtain ⟨r,_,hr⟩ := h p le_rfl
    exact hr
  · intro h
    exact h.elim

def cone (a : Tree) : Reg Tree := ⟨dn (Set.Iic a), idem _⟩

def full : Reg Tree := ⟨Set.univ, by
  ext p; constructor
  · intro _; trivial
  · intro _ q _; exact ⟨q,le_rfl,Set.mem_univ q⟩⟩

def zero : Reg Tree := ⟨∅, dn_empty⟩

end Counter

open Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321231.main) := by
  rintro ⟨F,-⟩
  let f : ℕ →o Tree := ⟨fun _ => ⟨[]⟩,fun _ _ _ => le_rfl⟩
  let A := F f
  have hz : (A.obj zero).val = ∅ := by
    simpa only [Set.iUnion_empty, Set.biUnion_empty, dn_empty] using
      A.join ∅ zero (by simp [zero, dn_empty])
  let S : Set (Reg Tree) := {U | (0 : ℕ) ∉ (A.obj U).val}
  have dense : full.val = dn (⋃ U ∈ S, U.val) := by
    ext p; constructor
    · intro _ q _
      have disj : zero.val = (cone (child q true)).val ∩ (cone (child q false)).val := by
        ext x; constructor
        · simp [zero]
        · rintro ⟨h,k⟩
          obtain ⟨r,hr,ha⟩ := h x le_rfl
          obtain ⟨s,hs,hb⟩ := k r hr
          exact split q s ⟨hs.trans ha,hb⟩
      have ex : ∃ b, cone (child q b) ∈ S := by
        by_contra! hn
        have ht := A.meet _ _ _ disj
        have hh : (0 : ℕ) ∈ (A.obj zero).val := by
          rw [ht]
          exact ⟨Classical.not_not.mp (hn true),Classical.not_not.mp (hn false)⟩
        simp [hz] at hh
      obtain ⟨b,hb⟩ := ex
      refine ⟨child q b,below ..,Set.mem_iUnion₂.mpr ⟨_,hb,?_⟩⟩
      exact fun r hr => ⟨r,le_rfl,hr⟩
    · intro _; trivial
  have h := A.join S full dense
  rw [A.top full rfl] at h
  have k : (0 : ℕ) ∈ dn (⋃ U ∈ S, (A.obj U).val) := by rw [← h]; trivial
  obtain ⟨r,hr,hm⟩ := k 0 le_rfl
  obtain ⟨U,hU,hu⟩ := Set.mem_iUnion₂.mp hm
  exact hU (Nat.eq_zero_of_le_zero hr ▸ hu)
