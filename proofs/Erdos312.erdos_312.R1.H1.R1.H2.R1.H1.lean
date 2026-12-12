import OMAReductions.R_Erdos312_erdos_312_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.FrobeniusNumber

/-! Two-coin representations under multiplicity caps. -/

open Finset


/-- Every numerator just below pq in the Frobenius range has a two-coin representation
with both digits strictly below their respective denominators. -/
private theorem digits {p q t : ℕ} (hp : 1<p) (hq : 1<q) (hc : p.Coprime q)
    (ht : 0<t) (hu : t<p+q) :
    ∃ i j : ℕ, i<p ∧ j<q ∧ i*q+j*p+t=p*q := by
  have hpq := Nat.add_le_mul hp hq
  have hr := (frobeniusNumber_iff.mp (frobeniusNumber_pair hc hp hq)).2
    (p*q-t) (by omega)
  rw [AddSubmonoid.mem_closure_pair] at hr
  obtain ⟨j,i,he⟩ := hr
  change j*p + i*q = p*q-t at he
  have e : i*q+j*p+t=p*q := by omega
  refine ⟨i,j,?_,?_,e⟩
  · by_contra! hb
    have := Nat.mul_le_mul_right q hb
    omega
  · by_contra! hb
    have := Nat.mul_le_mul_left p hb
    rw [Nat.mul_comm p j] at this
    omega

/-- Removing digits beyond a and b spoils at most (p-1-a)+(q-1-b) numerators
in any window shorter than both moduli, even if the desired offsets have holes. -/
theorem OMA.solution : OMA.R_Erdos312_erdos_312_R1_H1_R1_H2_R1.H1 := by
  intro p q a b h L hp hq hc ha hb hLp hLq hmax T hT hm
  classical
  have hget (t : T) := digits hp hq hc (t := t.val)
    (by have := (hT t t.property).1;omega) (lt_of_le_of_lt (hT t t.property).2 hmax)
  choose i j hi hj he using hget
  have distinct {u v : T} {m : ℕ} (hmL : L ≤ m) (hr : u.val ≡ v.val [MOD m]) : u=v := by
    have hu := hT u u.property
    have hv := hT v v.property
    have hn : u.val-h-1 ≡ v.val-h-1 [MOD m] := by
      have lift : h+1+(u.val-h-1) ≡ h+1+(v.val-h-1) [MOD m] := by
        simpa only [show h+1+(u.val-h-1)=u.val by omega,
          show h+1+(v.val-h-1)=v.val by omega] using hr
      exact Nat.ModEq.add_left_cancel' (h+1) lift
    have e := hn.eq_of_lt_of_lt (by omega) (by omega)
    apply Subtype.ext
    omega
  have hinj : Function.Injective i := by
    intro u v hh
    apply distinct hLp
    have e : j u*p + u.val = j v*p+v.val := by
      have e1 := he u;have e2 := he v;rw [hh] at e1;omega
    simpa only [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add,Nat.mod_mod] using congrArg (·%p) e
  have hjnj : Function.Injective j := by
    intro u v hh
    apply distinct hLq
    have e : i u*q + u.val = i v*q+v.val := by
      have e1 := he u;have e2 := he v;rw [hh] at e1;omega
    simpa only [Nat.ModEq, Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod] using congrArg (·%q) e
  let X := Finset.univ.filter fun t : T => a < i t
  let Y := Finset.univ.filter fun t : T => b < j t
  have hX : X.card ≤ p-1-a := by
    have h := Finset.card_le_card_of_injOn (s := X) (t := Finset.Ioo a p) i
      (fun t ht => Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp ht).2,hi t⟩) hinj.injOn
    rw [Nat.card_Ioo] at h
    omega
  have hY : Y.card ≤ q-1-b := by
    have h := Finset.card_le_card_of_injOn (s := Y) (t := Finset.Ioo b q) j
      (fun t ht => Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp ht).2,hj t⟩) hjnj.injOn
    rw [Nat.card_Ioo] at h
    omega
  by_contra! hno
  have hcover : (Finset.univ : Finset T) ⊆ X ∪ Y := by
    intro t _
    by_cases h : a < i t
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    · apply Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩)
      by_contra! hh
      exact hno t t.property (i t) (by omega) (j t) hh (he t)
  have h := (Finset.card_le_card hcover).trans (Finset.card_union_le ..)
  simp only [Finset.card_univ,Fintype.card_coe] at h
  omega
