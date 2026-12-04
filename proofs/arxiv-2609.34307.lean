import OMAStatements.S_arxiv_2609_34307
import Mathlib

-- Proof of pending statement arxiv-2609.34307 (pull request 145105), verified faithful against
-- Prem Dagar and Hariom Sharma, On Representations of GL_n(D) admitting a generalized linear period,
-- Lemma 2.5.

open OMA.S_arxiv_2609_34307

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_34307.main := by
  intro G V _ _ _ _ _ H χ hfin hper
  obtain ⟨f, hf_ne, hf_eq⟩ := hper
  obtain ⟨s, hhead, hlast⟩ := isFiniteLength_iff_exists_compositionSeries.mp hfin
  refine ⟨s, hhead, hlast, ?_⟩
  classical
  have hex_top : ∃ v ∈ s (Fin.last s.length), f v ≠ 0 := by
    have hne : ∃ v : V, f v ≠ 0 := by
      by_contra hall; push Not at hall
      exact hf_ne (LinearMap.ext hall)
    obtain ⟨v, hv⟩ := hne
    refine ⟨v, ?_, hv⟩
    have hl : s (Fin.last s.length) = ⊤ := hlast
    rw [hl]; trivial
  have hex_nat : ∃ k : ℕ, ∃ hk : k ≤ s.length, ∃ v ∈ s ⟨k, Nat.lt_succ_of_le hk⟩, f v ≠ 0 :=
    ⟨s.length, le_rfl, hex_top⟩
  let m := Nat.find hex_nat
  obtain ⟨hm_le, v₀, hv₀_mem, hv₀_ne⟩ := Nat.find_spec hex_nat
  have hm_ne_zero : m ≠ 0 := by
    intro hm0
    have hbot : s ⟨m, Nat.lt_succ_of_le hm_le⟩ = ⊥ := by
      have : (⟨m, Nat.lt_succ_of_le hm_le⟩ : Fin (s.length + 1)) = 0 := Fin.ext hm0
      rw [this]; exact hhead
    rw [hbot, Submodule.mem_bot] at hv₀_mem
    rw [hv₀_mem, map_zero] at hv₀_ne
    exact hv₀_ne rfl
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne_zero
  let i : Fin s.length := ⟨m - 1, by omega⟩
  have hi_succ : i.succ = ⟨m, Nat.lt_succ_of_le hm_le⟩ := by ext; dsimp [i]; omega
  have hzero_prev : ∀ v ∈ s i.castSucc, f v = 0 := by
    intro v hv
    by_contra hne
    have hlt : m - 1 < m := by omega
    exact Nat.find_min hex_nat hlt ⟨by omega, v, hv, hne⟩
  refine ⟨i, ?_⟩
  let S_hi := s i.succ
  let S_lo : Submodule (MonoidAlgebra ℂ G) S_hi := (s i.castSucc).comap S_hi.subtype
  let f_sub : S_hi →ₗ[ℂ] ℂ := f.comp ((S_hi.restrictScalars ℂ).subtype)
  have hker : S_lo.restrictScalars ℂ ≤ LinearMap.ker f_sub := by
    intro x hx
    rw [LinearMap.mem_ker]
    exact hzero_prev x.1 hx
  let F : (S_hi ⧸ S_lo) →ₗ[ℂ] ℂ :=
    (S_lo.restrictScalars ℂ).liftQ f_sub hker
  refine ⟨F, ?_, ?_⟩
  · intro hF0
    have hv₀' : v₀ ∈ S_hi := by dsimp only [S_hi]; rwa [hi_succ]
    have hval : F (Submodule.Quotient.mk ⟨v₀, hv₀'⟩) = f v₀ := rfl
    rw [hF0, LinearMap.zero_apply] at hval
    exact hv₀_ne hval.symm
  · intro g q
    refine Submodule.Quotient.induction_on S_lo q fun x => ?_
    change F (Submodule.Quotient.mk (MonoidAlgebra.single (g : G) (1 : ℂ) • x)) =
      (χ g : ℂ) * F (Submodule.Quotient.mk x)
    exact hf_eq g x.1
