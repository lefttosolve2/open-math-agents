import OMAReductions.R_oeis_a121571_R1_H3_R1

/-! Split the eight exact counts into four independent kernel calculations, giving the two largest low-cardinality searches their own files. Credit: @Oceanswave. -/

namespace OMA.R_oeis_a121571_R1_H3_R1_H4_R2
open Finset
open scoped Classical

private theorem sum_eight (f : ℕ → ℕ) :
    (∑ r ∈ range 240, if 145≤r ∧ r≤152 then f r else 0) =
      f 145+f 146+f 147+f 148+f 149+f 150+f 151+f 152 := by
  have reindex : (∑ r ∈ range 240, if 145≤r ∧ r≤152 then f r else 0)=∑ k∈range 8,f (145+k) := by
    rw [←sum_filter]
    apply sum_bij (fun r _ => r-145)
    · intro r hr
      have h := (mem_filter.mp hr).2
      exact mem_range.mpr (by omega)
    · intro i hi j hj eq
      have h := (mem_filter.mp hi).2
      have k := (mem_filter.mp hj).2
      omega
    · intro k hk
      have h := mem_range.mp hk
      exact ⟨145+k,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,by omega⟩
    · intro r hr
      have h := (mem_filter.mp hr).2
      exact congrArg f (by omega)
  rw [reindex]
  simp only [sum_range_succ,sum_range_zero,zero_add]

def H1 : Prop :=
  ((Finset.range (340250525752/240+1)).filter (fun q =>
    240*q+145≤340250525752 ∧ 0<240*q+145 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+145))).card +
  ((Finset.range (340250525752/240+1)).filter (fun q =>
    240*q+146≤340250525752 ∧ 0<240*q+146 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+146))).card +
  ((Finset.range (340250525752/240+1)).filter (fun q =>
    240*q+147≤340250525752 ∧ 0<240*q+147 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+147))).card = 559078529

def H2 : Prop :=
  ((Finset.range (340250525752/240+1)).filter (fun q =>
    240*q+148≤340250525752 ∧ 0<240*q+148 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+148))).card +
  ((Finset.range (340250525752/240+1)).filter (fun q =>
    240*q+149≤340250525752 ∧ 0<240*q+149 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+149))).card +
  ((Finset.range (340250525752/240+1)).filter (fun q =>
    240*q+150≤340250525752 ∧ 0<240*q+150 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+150))).card = 724323461

def H3 : Prop :=
  ((Finset.range (340250525752/240+1)).filter (fun q =>
    240*q+151≤340250525752 ∧ 0<240*q+151 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+151))).card = 93082930

def H4 : Prop :=
  ((Finset.range (340250525752/240+1)).filter (fun q =>
    240*q+152≤340250525752 ∧ 0<240*q+152 ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+152))).card = 3034126

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1.H4 := by
  intro a b c d
  let missed := fun (r : ℕ) => ((Finset.range (340250525752/240+1)).filter (fun q =>
    240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+r))).card
  change missed 145+missed 146+missed 147=559078529 at a
  change missed 148+missed 149+missed 150=724323461 at b
  change missed 151=93082930 at c
  change missed 152=3034126 at d
  change (∑ r∈range 240, if 145≤r ∧ r≤152 then missed r else 0)=1379519046
  rw [sum_eight]
  omega
end OMA.R_oeis_a121571_R1_H3_R1_H4_R2
