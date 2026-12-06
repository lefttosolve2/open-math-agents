import OMAStatements.S_arxiv_2208_02726

/-!
# Proof of arxiv-2208.02726

Proves Theorem `diagonal` of arXiv:2208.02726:
- Pick `a ∈ V` witnessing `ContainsDiagonal V` and choose the indicator output `T`
  sending `a ↦ 1` and every other point to `0`.
- Since `2 ≤ V.card`, `T` is non-constant on `V`, so any minimal fitting variable set
  `S₁ ⊆ Finset.univ` is nonempty (`∃ i₁ ∈ S₁`).
- Because `a` differs from every `b ∈ V \ {a}` in at least two coordinates,
  `Finset.univ.erase i₁` still separates `a` from every `b ∈ V \ {a}`, hence fits `(V, T)`
  and contains a minimal fitting subset `S₂ ⊆ Finset.univ.erase i₁`. Since `i₁ ∈ S₁`
  and `i₁ ∉ S₂`, `S₁ ≠ S₂`.
-/

namespace OMA.P_arxiv_2208_02726

open OMA.S_arxiv_2208_02726

private lemma exists_minset_subset {p n : ℕ}
    (V : Finset (Fin n → ZMod p)) (T : (Fin n → ZMod p) → ZMod p)
    (U : Finset (Fin n)) (hU : Fits V T U) :
    ∃ S ⊆ U, IsMinset V T S := by
  classical
  let cands : Finset (Finset (Fin n)) := U.powerset.filter (Fits V T)
  have hne : cands.Nonempty := ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self U, hU⟩⟩
  obtain ⟨S, hSmem, hSmin⟩ := cands.exists_min_image Finset.card hne
  have hSU : S ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hSmem).1
  have hSFit : Fits V T S := (Finset.mem_filter.mp hSmem).2
  refine ⟨S, hSU, hSFit, fun S' hS' hFit' => ?_⟩
  have hS'mem : S' ∈ cands := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hS'.le.trans hSU), hFit'⟩
  have hcard := hSmin S' hS'mem
  have hlt := Finset.card_lt_card hS'
  omega

end OMA.P_arxiv_2208_02726

open OMA.S_arxiv_2208_02726 OMA.P_arxiv_2208_02726 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_02726.main := by
  classical
  intro p hp n V hV hdiag
  obtain ⟨a, haV, ha_diff⟩ := hdiag
  let T : (Fin n → ZMod p) → ZMod p := fun x => if x = a then 1 else 0
  have hUniv : Fits V T Finset.univ := ⟨T, fun x y hxy => by
    have hxy' : x = y := funext fun i => hxy i (Finset.mem_univ i)
    rw [hxy'], fun _ _ => rfl⟩
  obtain ⟨S₁, _, hMin1⟩ := exists_minset_subset V T Finset.univ hUniv
  have hV_other : ∃ b ∈ V, b ≠ a := by
    have hpos : 0 < (V.erase a).card := by
      rw [Finset.card_erase_of_mem haV]
      omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
    exact ⟨b, Finset.mem_of_mem_erase hb, Finset.ne_of_mem_erase hb⟩
  obtain ⟨b₀, hb₀V, hb₀_ne⟩ := hV_other
  have hS₁_ne : S₁.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    subst hEmpty
    obtain ⟨f, hdep, hfit⟩ := hMin1.1
    have hfa := hfit a haV
    have hfb := hfit b₀ hb₀V
    have heq : f a = f b₀ := hdep a b₀ (fun _ h => by simp at h)
    have h10 : (1 : ZMod p) = 0 := by
      have haT : T a = 1 := if_pos rfl
      have hbT : T b₀ = 0 := if_neg hb₀_ne
      rw [← haT, ← hfa, heq, hfb, hbT]
    exact one_ne_zero h10
  obtain ⟨i₁, hi₁⟩ := hS₁_ne
  let U : Finset (Fin n) := Finset.univ.erase i₁
  have hU_fit : Fits V T U := by
    refine ⟨fun x => if ∀ i ∈ U, x i = a i then 1 else 0, ?_, ?_⟩
    · intro x y hxy
      have hiff : (∀ i ∈ U, x i = a i) ↔ (∀ i ∈ U, y i = a i) := by
        constructor <;> intro h i hi
        · rw [← hxy i hi]; exact h i hi
        · rw [hxy i hi]; exact h i hi
      simp [hiff]
    · intro v hv
      by_cases hva : v = a
      · subst hva; simp [T]
      · have hcard := ha_diff v hv hva
        let D := Finset.univ.filter (fun i => a i ≠ v i)
        have hD_card : 2 ≤ D.card := hcard
        have hD_pos : 0 < (D.erase i₁).card := by
          have : D.card - 1 ≤ (D.erase i₁).card := Finset.pred_card_le_card_erase
          omega
        obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp hD_pos
        have hi₂_ne : i₂ ≠ i₁ := Finset.ne_of_mem_erase hi₂
        have hi₂_mem : a i₂ ≠ v i₂ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi₂)).2
        have hi₂_U : i₂ ∈ U := Finset.mem_erase.mpr ⟨hi₂_ne, Finset.mem_univ i₂⟩
        have hnot : ¬ ∀ i ∈ U, v i = a i := fun h => hi₂_mem (h i₂ hi₂_U).symm
        simp [T, hva, hnot]
  obtain ⟨S₂, hS₂U, hMin2⟩ := exists_minset_subset V T U hU_fit
  refine ⟨T, S₁, S₂, ?_, hMin1, hMin2⟩
  intro heq
  rw [← heq] at hS₂U
  exact (Finset.mem_erase.mp (hS₂U hi₁)).1 rfl
