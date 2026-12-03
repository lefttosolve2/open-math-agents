import OMAStatements.S_arxiv_2509_25938
import Mathlib

namespace OMA.PTwisted

open OMA.S_arxiv_2509_25938

theorem le_of_sub_le {n : ℕ} (as bs a : Exponent n) (h : as + bs - a ≤ bs) : as ≤ a := by
  have h1 : as + bs ≤ bs + a := sub_le_iff_le_add.mp h
  have h2 : as + bs ≤ a + bs := by rwa [add_comm bs a] at h1
  exact le_of_add_le_add_right h2

end OMA.PTwisted

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_25938.main := by
  intro n R _ _ Q₂ _ u C X P hP hPC hk a₀ ha₀
  classical
  by_contra hna
  set S := X.support.filter (fun a => a - a₀ ∈ C) with hS
  have hSne : S.Nonempty := ⟨a₀, by simp [hS, ha₀]⟩
  have hPne : P.support.Nonempty := Finsupp.support_nonempty_iff.mpr hP
  set as := S.max' hSne with has_def
  set bs := P.support.max' hPne with hbs_def
  have has : as ∈ S := S.max'_mem hSne
  have hbs : bs ∈ P.support := P.support.max'_mem hPne
  have hasX : as ∈ X.support := (Finset.mem_filter.mp has).1
  have hasC : as - a₀ ∈ C := (Finset.mem_filter.mp has).2
  have hbsC : bs ∈ C := hPC bs hbs
  have hknC : as + bs ∉ C := by
    intro h
    apply hna
    have e : a₀ = (as + bs) - bs - (as - a₀) := by abel
    rw [e]
    exact C.sub_mem (C.sub_mem h hbsC) hasC
  apply hknC
  apply hk
  unfold OMA.S_arxiv_2509_25938.productCoeff
  rw [Finset.sum_eq_single as]
  · rw [add_sub_cancel_left]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (Units.ne_zero _)
    · exact Finsupp.mem_support_iff.mp hasX
    · exact Finsupp.mem_support_iff.mp hbs
  · intro a ha hne
    by_cases hb : (as + bs - a) ∈ P.support
    · exfalso
      have hbC := hPC _ hb
      have haS : a ∈ S := by
        rw [Finset.mem_filter]
        refine ⟨ha, ?_⟩
        have e : a - a₀ = (as - a₀) + bs - (as + bs - a) := by abel
        rw [e]
        exact C.sub_mem (C.add_mem hasC hbsC) hbC
      have hle : a ≤ as := S.le_max' a haS
      have hble : as + bs - a ≤ bs := P.support.le_max' _ hb
      have hge : as ≤ a := OMA.PTwisted.le_of_sub_le as bs a hble
      exact hne (le_antisymm hle hge)
    · rw [Finsupp.notMem_support_iff.mp hb]
      simp
  · intro h
    exact absurd hasX h
