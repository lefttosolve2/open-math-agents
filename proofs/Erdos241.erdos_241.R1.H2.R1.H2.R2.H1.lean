import OMAReductions.R_Erdos241_erdos_241_R1_H2_R1_H2_R2
import Mathlib

/-! Uses the unordered-triple encoding from @ehsanmok's proof of
Erdos241.erdos_241.R1.H2.R1.H1. The quotient-residue count applies at any modulus. -/
open Finset
open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos241_erdos_241_R1_H2_R1_H2_R2.H1 := by
  classical
  intro N q A _hq hA hB
  let f (s : Sym A 3) := ((s : Multiset A).map Subtype.val).sum
  have inj : Function.Injective f := by
    intro s t h
    apply Sym.coe_injective
    apply Multiset.map_injective Subtype.val_injective
    apply hB _ _ (by simp) (by simp) _ _ h <;>
      intro x hx <;> obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hx <;> exact a.property
  have hsum (s : Sym A 3) : f s ∈ A+A+A ∧ f s ≤ 3*N := by
    obtain ⟨x,y,z,h⟩ := Multiset.card_eq_three.mp s.property
    have he : f s = (x:ℕ)+y+z := by
      change ((s.val.map Subtype.val).sum) = _
      rw [h]
      simp [add_assoc, add_comm, add_left_comm]
    rw [he]
    exact ⟨Finset.mem_add.mpr ⟨_,Finset.mem_add.mpr ⟨_,x.property,_,y.property,rfl⟩,_,z.property,rfl⟩,
      by have hx := (mem_Icc.mp (hA x.property)).2
         have hy := (mem_Icc.mp (hA y.property)).2
         have hz := (mem_Icc.mp (hA z.property)).2
         omega⟩
  let R := (A+A+A).image (fun s => s%q)
  let encode (s : Sym A 3) := (f s%q,f s/q)
  have hm (s : Sym A 3) : encode s ∈ R ×ˢ range (3*N/q+1) :=
    Finset.mem_product.mpr ⟨mem_image_of_mem _ (hsum s).1,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hsum s).2))⟩
  have hi : Function.Injective encode := by
    intro s t h
    apply inj
    have h₁ : f s % q = f t % q := congrArg Prod.fst h
    have h₂ : f s / q = f t / q := congrArg Prod.snd h
    calc
      f s = f s%q + q*(f s/q) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [h₁,h₂,Nat.mod_add_div]
  have hcard := Finset.card_le_card_of_injOn encode (s := (univ : Finset (Sym A 3)))
    (fun s _ => hm s) (fun a _ b _ h => hi h)
  rw [Finset.card_univ,Sym.card_sym_eq_choose, Fintype.card_coe,Finset.card_product,Finset.card_range] at hcard
  have hchoose : (A.card+2).choose 3 ≤ R.card*(3*N/q+1) := hcard
  have he := Nat.descFactorial_eq_factorial_mul_choose (A.card+2) 3
  simp [Nat.descFactorial_succ, Nat.factorial] at he
  change A.card*(A.card+1)*(A.card+2) ≤ 6*R.card*(3*N/q+1)
  nlinarith [Nat.mul_le_mul_left 6 hchoose]
