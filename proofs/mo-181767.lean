import OMAStatements.S_mo_181767
import Mathlib.Tactic

/-!
# Proof for MO 181767: Cayley graph `Γ((ℤ/2)^4, S)` is strongly regular `(16, 5, 0, 2)`

We prove `OMA.S_mo_181767.main`: `OMA.S_mo_181767.cayley.IsSRGWith 16 5 0 2`.
Because `(ℤ/2)^4` has characteristic 2 (`-x = x`), adjacency in `cayley` reduces to `v - u ∈ S`.
We characterize `neighborFinset u` as `S.image (u + ·)` (giving regularity of degree 5) and
translate `commonNeighbors u v` by `u` to `{s ∈ S | s + (u - v) ∈ S}`, whose cardinality is
verified directly by `decide` over the 16 elements `d : Fin 4 → ZMod 2`.
-/

namespace OMA.P_mo_181767

open OMA.S_mo_181767

private abbrev V := Fin 4 → ZMod 2

private lemma neg_eq_self_zmod2 (x : V) : -x = x := by
  have hz : ∀ z : ZMod 2, -z = z := by decide
  ext i
  exact hz (x i)

private lemma card_S : S.card = 5 := by decide

private lemma zero_not_mem_S : (0 : V) ∉ S := by decide

private lemma adj_iff (u v : V) : cayley.Adj u v ↔ v - u ∈ S := by
  change (u ≠ v ∧ (u - v ∈ S ∨ v - u ∈ S)) ↔ v - u ∈ S
  constructor
  · rintro ⟨_, h | h⟩
    · have hswap : v - u = u - v := by
        rw [← neg_sub u v, neg_eq_self_zmod2]
      rwa [hswap]
    · exact h
  · intro h
    refine ⟨?_, Or.inr h⟩
    intro heq
    subst heq
    rw [sub_self] at h
    exact zero_not_mem_S h

private lemma neighborFinset_eq (u : V) :
    cayley.neighborFinset u = S.image (fun s : V => u + s) := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, adj_iff, Finset.mem_image]
  constructor
  · intro h
    refine ⟨v - u, h, ?_⟩
    rw [add_sub_cancel]
  · rintro ⟨s, hs, rfl⟩
    simpa [add_sub_cancel_left] using hs

private lemma filter_card_S :
    ∀ d : V, d ≠ 0 →
      (S.filter fun s => s + d ∈ S).card = if d ∈ S then 0 else 2 := by
  decide

private lemma card_commonNeighbors_eq (u v : V) (huv : u ≠ v) :
    Fintype.card (cayley.commonNeighbors u v) = if (u - v) ∈ S then 0 else 2 := by
  have himg : (cayley.commonNeighbors u v).toFinset =
      (S.filter fun s => s + (u - v) ∈ S).image (fun s => u + s) := by
    ext w
    simp only [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors, adj_iff, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · rintro ⟨hwu, hwv⟩
      refine ⟨w - u, ⟨hwu, ?_⟩, add_sub_cancel u w⟩
      have heq : (w - u) + (u - v) = w - v := by abel
      rwa [heq]
    · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
      refine ⟨by simpa [add_sub_cancel_left] using hs1, ?_⟩
      have heq : (u + s) - v = s + (u - v) := by abel
      rwa [heq]
  rw [← Set.toFinset_card (cayley.commonNeighbors u v), himg,
    Finset.card_image_of_injective _ (add_right_injective u)]
  exact filter_card_S (u - v) (sub_ne_zero.mpr huv)

end OMA.P_mo_181767

theorem OMA.solution : type_of% @OMA.S_mo_181767.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · intro u
    rw [SimpleGraph.degree, OMA.P_mo_181767.neighborFinset_eq u,
      Finset.card_image_of_injective _ (add_right_injective u), OMA.P_mo_181767.card_S]
  · intro u v huv
    have hc := OMA.P_mo_181767.card_commonNeighbors_eq u v huv.ne
    have hmem : u - v ∈ OMA.S_mo_181767.S := by
      have h := (OMA.P_mo_181767.adj_iff u v).mp huv
      have hswap : u - v = v - u := by rw [← neg_sub v u, OMA.P_mo_181767.neg_eq_self_zmod2]
      rwa [hswap]
    rwa [if_pos hmem] at hc
  · intro u v huv hnot
    have hc := OMA.P_mo_181767.card_commonNeighbors_eq u v huv
    have hnotmem : u - v ∉ OMA.S_mo_181767.S := by
      intro hmem
      apply hnot
      rw [OMA.P_mo_181767.adj_iff]
      have hswap : v - u = u - v := by rw [← neg_sub u v, OMA.P_mo_181767.neg_eq_self_zmod2]
      rwa [hswap]
    rwa [if_neg hnotmem] at hc
