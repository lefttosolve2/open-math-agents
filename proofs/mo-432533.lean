import OMAStatements.S_mo_432533
import Mathlib

/-!
Proof of mo-432533. (1) The `n.choose d` coordinate subspaces `span {e_j : j ∈ s}` (`|s| = d`)
are distinct and their Plücker vectors `e_{s₁} ∧ ⋯ ∧ e_{s_d}` form the standard basis of
`⋀^d F^n` (`exteriorPower.ιMulti_family_linearIndependent_ofBasis`). (2) If the family satisfies
the Dilworth condition, applying it to all `N` members gives `N + d - 1 ≤ n`. (3) For
`2 ≤ d < n`, `n - d + 1 < n ≤ n.choose d`.
-/

open OMA.S_mo_432533

namespace OMA.P_mo_432533

theorem choose_ge_one (N : ℕ) : ∀ j, 1 + j ≤ N / 2 → N.choose 1 ≤ N.choose (1 + j) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro h
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem n_le_choose (N k : ℕ) (h1 : 1 ≤ k) (hk : k + 1 ≤ N) : N ≤ N.choose k := by
  rcases le_or_gt k (N / 2) with h | h
  · have := choose_ge_one N (k - 1) (by omega)
    rw [show 1 + (k - 1) = k by omega, Nat.choose_one_right] at this
    exact this
  · rw [← Nat.choose_symm (by omega : k ≤ N)]
    have := choose_ge_one N (N - k - 1) (by omega)
    rw [show 1 + (N - k - 1) = N - k by omega, Nat.choose_one_right] at this
    exact this

end OMA.P_mo_432533

open OMA.P_mo_432533 in
theorem OMA.solution : type_of% @OMA.S_mo_432533.main := by
  intro F _ n d hd hdn
  refine ⟨?_, ?_, ?_⟩
  · let b := Pi.basisFun F (Fin n)
    have hcard : Nat.card (Set.powersetCard (Fin n) d) = n.choose d := by
      rw [Nat.card_eq_fintype_card]
      simp [Set.powersetCard.coe_finset]
    let e : Fin (n.choose d) ≃ Set.powersetCard (Fin n) d := (Finite.equivFinOfCardEq hcard).symm
    let emb : Fin (n.choose d) → (Fin d ↪o Fin n) := fun i =>
      Set.powersetCard.ofFinEmbEquiv.symm (e i)
    let v : Fin (n.choose d) → Fin d → (Fin n → F) := fun i => b ∘ emb i
    have hli : ∀ i, LinearIndependent F (v i) := fun i =>
      b.linearIndependent.comp _ (emb i).injective
    have hrank : ∀ i, Module.finrank F (Submodule.span F (Set.range (v i))) = d := by
      intro i
      rw [finrank_span_eq_card (hli i), Fintype.card_fin]
    let U : Fin (n.choose d) → Gr F n d := fun i => ⟨Submodule.span F (Set.range (v i)), hrank i⟩
    have hrange : ∀ i, Set.range (v i) = b '' (e i : Set (Fin n)) := by
      intro i
      ext x
      simp only [v, Set.mem_range, Function.comp_apply, Set.mem_image, SetLike.mem_coe]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨emb i k, (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem (e i) _).1
          ⟨k, rfl⟩, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨k, hk⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem (e i) a).2 ha
        exact ⟨k, by rw [← hk]⟩
    refine ⟨U, ?_, v, fun i => ⟨hli i, rfl⟩, ?_⟩
    · intro i j hij
      have hsp : Submodule.span F (Set.range (v i)) = Submodule.span F (Set.range (v j)) :=
        congrArg Subtype.val hij
      rw [hrange, hrange] at hsp
      apply e.injective
      rw [Set.powersetCard.eq_iff_subset]
      intro a ha
      have hmem : b a ∈ Submodule.span F (b '' (e j : Set (Fin n))) := by
        rw [← hsp]
        exact Submodule.subset_span ⟨a, ha, rfl⟩
      rw [Module.Basis.mem_span_image] at hmem
      have : a ∈ ((b.repr (b a)).support : Set (Fin n)) := by simp
      exact hmem this
    · exact (exteriorPower.ιMulti_family_linearIndependent_ofBasis F d b).comp e e.injective
  · intro N U hU
    rcases Nat.eq_zero_or_pos N with h | h
    · omega
    · have := hU Finset.univ ⟨⟨0, h⟩, Finset.mem_univ _⟩
      have hle := Submodule.finrank_le (⨆ i ∈ (Finset.univ : Finset (Fin N)), (U i).val)
      simp only [Module.finrank_fin_fun, Finset.card_univ, Fintype.card_fin] at this hle
      omega
  · have := n_le_choose n d (by omega) (by omega)
    omega
