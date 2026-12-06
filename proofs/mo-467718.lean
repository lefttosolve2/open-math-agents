import OMAStatements.S_mo_467718
import Mathlib

open OMA.S_mo_467718

theorem OMA.solution : type_of% @OMA.S_mo_467718.main := by
  intro k _ C N
  let i := N + C + 1
  have hi : 0 < i := by dsimp [i]; omega
  refine ⟨i, by dsimp [i]; omega, ?_⟩
  let U := unfoldedTensor k i
  let P := periodicTensor k i
  have hu : U.range.comap U.ker.subtype = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨⟨a,b,c,d⟩,hx⟩ := x
    change (b+c, d, -d, (0 : Fin i × Fin i → k)) = (0 : Chains (Fin i × Fin i) k) at hx
    have hbc := congrArg Prod.fst hx
    have hd := congrArg (fun x : Chains (Fin i × Fin i) k => x.2.1) hx
    change b+c=0 at hbc
    change d=0 at hd
    change ∃ y, U y = (a,b,c,d)
    refine ⟨(0,a,0,b), ?_⟩
    change (a+0,b,-b,0) = (a,b,c,d)
    have hc : -b = c := by rw [eq_neg_of_add_eq_zero_left hbc, neg_neg]
    simp [hc,hd]
  have hU : Module.finrank k (H k U) = 0 := by
    unfold H
    rw [hu]
    have h := (⊤ : Submodule k U.ker).finrank_quotient_add_finrank
    rw [finrank_top] at h
    omega
  let f : Fin i → k := fun j => if j.val = 0 then 1 else 0
  have hf : down k i f = 0 := by
    ext j; simp [down, f]
  let z : P.ker := ⟨(0,0,0,f), by change ((0:Fin i → k)+0, down k i f, -down k i f, 0) = (0 : Chains (Fin i) k); simp [hf]⟩
  have hz : z ∉ P.range.comap P.ker.subtype := by
    rintro ⟨y, hy⟩
    have he := congrArg (fun x : Chains (Fin i) k => x.2.2.2 ⟨0,hi⟩) hy
    change (0:k) = f ⟨0,hi⟩ at he
    simp [f] at he
  have hq : (Submodule.Quotient.mk z : H k P) ≠ 0 := by
    intro h
    apply hz
    rwa [Submodule.Quotient.mk_eq_zero] at h
  letI : Nontrivial (H k P) := ⟨⟨_,_,hq⟩⟩
  have hp : 0 < Module.finrank k (H k P) := Module.finrank_pos
  change Module.finrank k (H k U) + C < i * Module.finrank k (H k P)
  rw [hU, zero_add]
  calc C < i := by dsimp [i]; omega
       _ = i * 1 := by simp
       _ ≤ _ := Nat.mul_le_mul_left _ hp
