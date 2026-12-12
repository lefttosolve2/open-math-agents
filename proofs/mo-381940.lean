import OMAStatements.S_mo_381940
import Mathlib

/-!
# Testing the proposed list via the component stabilizer

Right W-cosets describe flags. A transitive union containing the
reference flag must itself be a group. Use the normal reflection
closure, leaving the possible ambient types as classification data.
The critical infinite-family exclusion uses a permutation action on
axes. Its restriction to the simple alternating subgroup is neither
faithful (by cardinality) nor trivial (by a 3-element).
-/

namespace OMA.S_mo_381940

open Subgroup Equiv

lemma flags (H : Type) [Group H] (W : Subgroup H) (C : Set H) (e : 1 ∈ C)
    (h : ∀ x ∈ C, ∀ w ∈ W, x*w ∈ C) :
    regularFlags C ↔ ∃ K : Subgroup H, W ≤ K ∧ C = (K : Set H) := by
  constructor
  · intro hr
    have act (y : H) (hy : y ∈ C) (z : H) : z ∈ C ↔ y*z ∈ C := by
      obtain ⟨a,ha,hb⟩ := hr 1 e y hy
      rw [mul_one] at ha
      exact ha ▸ hb z
    let K : Subgroup H := {
      carrier := C
      one_mem' := e
      mul_mem' := fun {x y} hx hy => (act x hx y).mp hy
      inv_mem' := fun {x} hx => (act x hx x⁻¹).mpr (by simpa) }
    refine ⟨K,?_,rfl⟩
    intro w hw
    change w ∈ C
    simpa using h 1 e w hw
  · rintro ⟨K,_,rfl⟩ x hx y hy
    refine ⟨y*x⁻¹,by group,?_⟩
    intro z
    have h1 := K.mul_mem hy (K.inv_mem hx)
    constructor
    · exact K.mul_mem h1
    · intro hz
      change z ∈ K
      simpa only [inv_mul_cancel_left] using K.mul_mem (K.inv_mem h1) hz

variable {G : Type} [Group G] {W R : Subgroup G} {d : ℕ}

/-- Restrict the action on axes to the simple alternating subgroup.
It cannot be faithful by size or trivial by the exponent-two kernel. -/
lemma noAxes (h : W ≤ R) (hw : simplex W d) (hd : 4 ≤ d) (ha : axes R d) : False := by
  have : Nontrivial (Fin (d+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have : IsSimpleGroup (alternatingGroup (Fin (d+1))) :=
    alternatingGroup.isSimpleGroup (by simpa using (show 5 ≤ d+1 by omega))
  obtain ⟨π,hπ⟩ := ha
  obtain ⟨e⟩ := hw.2.2
  let f := (inclusion h).comp (e.toMonoidHom.comp (alternatingGroup (Fin (d+1))).subtype)
  let g := π.comp f
  have fi : Function.Injective f :=
    (inclusion_injective h).comp (e.injective.comp (alternatingGroup _).subtype_injective)
  have size := two_mul_nat_card_alternatingGroup (α := Fin (d+1))
  rw [Nat.card_perm,Nat.card_fin] at size
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal g.ker inferInstance with l|l
  · have big := Nat.card_le_card_of_injective g ((MonoidHom.ker_eq_bot_iff g).mp l)
    rw [Nat.card_perm,Nat.card_fin] at big
    have a := Nat.mul_lt_mul_of_pos_right (show 2 < d+1 by omega) (Nat.factorial_pos d)
    rw [Nat.factorial_succ] at size
    omega
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h3 : 3 ∣ Nat.card (alternatingGroup (Fin (d+1))) := by
      have h6 := Nat.dvd_factorial (by decide : 0 < 3) (show 3 ≤ d+1 by omega)
      rw [← size] at h6
      omega
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 3 h3
    have one : g x = 1 := MonoidHom.mem_ker.mp (by rw [l]; exact mem_top _)
    have two : x^2=1 := fi (by rw [map_pow,map_one]; exact hπ (f x) one)
    have dv := orderOf_dvd_of_pow_eq_one two
    rw [hx] at dv
    omega

end OMA.S_mo_381940

namespace OMA.S_mo_381940
open Subgroup Equiv
variable {G : Type} [Group G] [Finite G] {W R : Subgroup G} {d : ℕ}

lemma factorCompare (d : ℕ) (hd : 3 ≤ d) : d+1 < 2^d := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ d h ih => rw [pow_succ]; omega

lemma decideTypes (hd : 3 ≤ d) (hw : 1 < W.index) (le : W ≤ R) (data : rows R d) :
    (simplex W d → W.index = 2 ∨ (d = 4 ∧ W.index = 120) ∨
          (d = 7 ∧ W.index = 72) ∨ (d = 8 ∧ W.index = 1920)) ∧
      (Nat.card W = 2^d * d.factorial → d = 4 ∧ (W.index = 3 ∨ W.index = 6)) ∧
      (d = 4 → Nat.card W = 1152 → W.index = 2) ∧
      (d = 3 → Nat.card W ≠ 120) ∧ (d = 4 → Nat.card W ≠ 14400) := by
  have div := card_dvd_of_le le
  have count := W.card_mul_index.trans R.card_mul_index.symm
  have ord := card_le_of_le le
  have rid : 0 < R.index := by
    by_contra! h
    have m := R.card_mul_index
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at m
    exact (Nat.card_pos (α:=G)).ne m
  have big : Nat.card W < Nat.card R * R.index := by
    rw [← count]
    simpa using Nat.mul_lt_mul_of_pos_left hw (Nat.card_pos (α:=W))
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro h
    have size := h.1
    have none (d4 : 4 ≤ d) := noAxes le h d4
    have exp : ¬ (∀ g : R, g^30=1) := by
      intro he
      obtain ⟨g,hg⟩ := h.2.1
      apply hg
      apply inclusion_injective le
      rw [map_pow,map_one,he]
    rw [size] at count div
    rcases data with a|b|c|p|q|r|u|v|w
    · rw [a.1] at count
      have := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) count
      omega
    · have eq : d=3 := by by_contra e; exact none (by omega) b.2.2
      rw [b.1,b.2.1,eq] at count
      norm_num [Nat.factorial] at count
      omega
    · exact (none c.1 c.2.2.2).elim
    · exact (exp p.2.2.2).elim
    · rw [q.1,q.2.1] at div
      norm_num [Nat.factorial] at div
    · rw [r.1,r.2.1,r.2.2] at count
      norm_num [Nat.factorial] at count
      omega
    · rw [u.1,u.2.1] at div
      norm_num [Nat.factorial] at div
    · rw [v.1,v.2.1,v.2.2] at count
      norm_num [Nat.factorial] at count
      omega
    · rw [w.1,w.2.1,w.2.2] at count
      norm_num [Nat.factorial] at count
      omega
  · intro size
    rw [size] at ord big div count
    rcases data with a|b|c|p|q|r|u|v|w
    · rw [a.1,Nat.factorial_succ] at ord
      have hd' := factorCompare d hd
      exact (Nat.not_lt_of_ge ord (Nat.mul_lt_mul_of_pos_right hd' (Nat.factorial_pos _))).elim
    · rw [b.1,b.2.1,mul_one] at big
      exact (lt_irrefl _ big).elim
    · rw [c.2.1] at ord
      have e := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : d-1<d)
      exact (Nat.not_lt_of_ge ord (Nat.mul_lt_mul_of_pos_right e (Nat.factorial_pos _))).elim
    · rw [p.1,p.2.1] at div
      norm_num [Nat.factorial] at div
    · rw [q.1,q.2.1] at count
      norm_num [Nat.factorial] at count
      omega
    · rw [r.1,r.2.1] at div
      norm_num [Nat.factorial] at div
    · rw [u.1,u.2.1] at div
      norm_num [Nat.factorial] at div
    · rw [v.1,v.2.1] at div
      norm_num [Nat.factorial] at div
    · rw [w.1,w.2.1] at div
      norm_num [Nat.factorial] at div
  · rintro rfl m
    rw [m] at count div ord
    norm_num [rows,Nat.factorial] at data
    rcases data with a|b|c|q|r
    · omega
    · omega
    · omega
    · rw [q.1] at count; omega
    · rw [r.1] at div; norm_num at div
  · rintro rfl m
    rw [m] at big
    norm_num [rows,Nat.factorial] at data
    rcases data with a|b|c
    · rw [a.1] at big; omega
    · rw [b.1] at big; omega
    · rw [c.1,c.2.1,Subgroup.index_top] at big; omega
  · rintro rfl m
    rw [m] at ord big
    norm_num [rows,Nat.factorial] at data
    rcases data with a|b|c|q|r
    · omega
    · omega
    · omega
    · omega
    · rw [r.1,r.2,Subgroup.index_top] at big; omega

end OMA.S_mo_381940

open OMA.S_mo_381940 Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_381940.main := by
  refine ⟨flags,?_⟩
  intro G _ _ W d hd hw h
  exact decideTypes hd hw (show W ≤ normalClosure (W : Set G) from subset_normalClosure) h
