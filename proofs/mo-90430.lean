import OMAStatements.S_mo_90430
import Mathlib

open OMA.S_mo_90430 Function

theorem OMA.solution : type_of% @OMA.S_mo_90430.main := by
  classical
  intro n L hn h01 hs
  have ex (i : Fin n) : ∃ j, L i j = 1 := by
    by_contra! h
    have hz (j) : L i j = 0 := (h01 i j).resolve_right (h j)
    simpa [hz] using hs i
  choose f hf using ex
  have row (i j) : L i j = if j = f i then 1 else 0 := by
    split_ifs with h
    · simpa [h] using hf i
    · have b := Finset.sum_le_sum_of_subset_of_nonneg (s := {j, f i}) (t := Finset.univ) (f := L i) (Finset.subset_univ _) (by simp)
      simp [h, hf, hs] at b
      omega
  let S := (periodicPts f).toFinset
  have bij := bijOn_periodicPts f
  let g : S → S := fun i => ⟨f i, Set.mem_toFinset.mpr (bij.mapsTo (Set.mem_toFinset.mp i.property))⟩
  have gb : Bijective g := by
    constructor
    · intro a b h
      exact Subtype.ext (bij.injOn (Set.mem_toFinset.mp a.property) (Set.mem_toFinset.mp b.property) (congrArg Subtype.val h))
    · intro b
      obtain ⟨a, ha, he⟩ := bij.surjOn (Set.mem_toFinset.mp b.property)
      exact ⟨⟨a, by simpa [S] using ha⟩, Subtype.ext he⟩
  have sne : S.Nonempty := by
    let i : Fin n := ⟨0, hn⟩
    obtain ⟨a,b,hab,he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => f^[k] i) (t := Set.univ) (by simp) Set.finite_univ
    refine ⟨f^[a] i, ?_⟩
    simp only [S, Set.mem_toFinset]
    refine ⟨b-a, by omega, ?_⟩
    change f^[b-a] (f^[a] i) = f^[a] i
    rw [← iterate_add_apply, Nat.sub_add_cancel hab.le, ← he]
  refine ⟨S.card, Finset.card_pos.mpr sne, Finset.card_le_univ S |>.trans_eq (Fintype.card_fin n), S, ⟨rfl, Equiv.ofBijective g gb, ?_⟩, ?_⟩
  · intro i j
    rw [row]
    congr 1
    simp [g, Subtype.ext_iff]
  · rintro T ⟨hc, σ, hσ⟩
    apply Finset.eq_of_subset_of_card_le _ hc.ge
    intro x hx
    have comm : Semiconj (Subtype.val : T → Fin n) σ f := by
      intro i
      have h := hσ i (σ i)
      simpa [row] using h
    let i : T := ⟨x,hx⟩
    have hp := isOfFinOrder_of_finite σ
    obtain ⟨k,hk,he⟩ := hp.exists_pow_eq_one
    have hh := comm.iterate_right k i
    have hi : σ^[k] i = i := by rw [← Equiv.Perm.coe_pow, he]; rfl
    exact Set.mem_toFinset.mpr ⟨k, hk, by
      change f^[k] (i : Fin n) = (i : Fin n)
      simpa [hi, i] using hh.symm⟩
