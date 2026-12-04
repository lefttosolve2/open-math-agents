import OMAStatements.S_mo_470905
import Mathlib
open OMA.S_mo_470905
theorem OMA.solution : type_of% @OMA.S_mo_470905.main := by
  intro r s hs
  have hd (x : L r) : x + x ∈ plus s ⊔ minus s := by
    convert AddSubgroup.add_mem_sup (show x + s x ∈ plus s by simp [plus, hs, add_comm]) (show x - s x ∈ minus s by simp [minus, hs]) using 1
    abel
  have hf : Function.Surjective fun a : Fin r → Fin 2 => (QuotientAddGroup.mk (fun i => (a i : ℤ)) : L r ⧸ (plus s ⊔ minus s)) := by
    refine QuotientAddGroup.mk_surjective.forall.2 fun x => ⟨fun i => ⟨(x i % 2).toNat, by omega⟩, QuotientAddGroup.eq.2 ?_⟩
    convert hd (x / 2) using 1
    ext i
    simp
    omega
  have := Finite.of_surjective _ hf
  refine ⟨AddSubgroup.disjoint_def.2 fun {x} hp hm => funext fun i => ?_, Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite, by simpa [Nat.card_pi, AddSubgroup.index] using Nat.card_le_card_of_surjective _ hf⟩
  have := congrFun ((show s x = x from hp).symm.trans hm) i
  simp at this ⊢
  omega
