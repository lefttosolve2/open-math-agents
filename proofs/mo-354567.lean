import OMAStatements.S_mo_354567
import Mathlib

open Filter
open OMA.S_mo_354567

theorem OMA.solution : type_of% @OMA.S_mo_354567.main := by
  intro U hU
  have hev : ∀ {f g : ℕ → ℕ}, f ≤ᶠ[Filter.atTop] g →
      f ≤ᶠ[(U : Filter ℕ)] g := by
    intro f g hfg
    have hfg' : ∀ᶠ n in Filter.atTop, f n ≤ g n := hfg
    rw [Filter.eventually_atTop] at hfg'
    obtain ⟨N, hN⟩ := hfg'
    have hmem : (↑(Finset.range N) : Set ℕ)ᶜ ∈ (U : Filter ℕ) := by
      rcases U.mem_or_compl_mem (↑(Finset.range N) : Set ℕ) with h | h
      · exact (hU (Finset.range N) h).elim
      · exact h
    filter_upwards [hmem] with n hn
    apply hN n
    simpa only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt] using hn
  have hdom : ∀ {F : Set (ℕ → ℕ)}, Dominating F → UDominating U F := by
    intro F hF g
    obtain ⟨f, hf, hgf⟩ := hF g
    exact ⟨f, hf, hev hgf⟩
  have hunbdd : ∀ {F : Set (ℕ → ℕ)}, UDominating U F → Unbounded F := by
    intro F hF g
    by_contra h
    have hbound : ∀ f ∈ F, f ≤ᶠ[Filter.atTop] g := by
      intro f hf
      by_contra hfg
      exact h ⟨f, hf, hfg⟩
    obtain ⟨f, hf, hplus⟩ := hF (fun n => g n + 1)
    have hbad : (fun n => g n + 1) ≤ᶠ[(U : Filter ℕ)] g :=
      hplus.trans (hev (hbound f hf))
    have hbad' : ∀ᶠ n in (U : Filter ℕ), g n + 1 ≤ g n := hbad
    obtain ⟨n, hn⟩ := hbad'.exists
    omega
  have huniv : Dominating (Set.univ : Set (ℕ → ℕ)) := by
    intro g
    exact ⟨g, Set.mem_univ g, Filter.Eventually.of_forall (fun _ => le_rfl)⟩
  constructor
  · unfold b cofGerm
    apply le_csInf
    · exact ⟨Cardinal.mk ((Set.univ : Set (ℕ → ℕ)) : Type),
        Set.univ, hdom huniv, rfl⟩
    · intro c hc
      obtain ⟨F, hF, rfl⟩ := hc
      exact csInf_le (OrderBot.bddBelow _) ⟨F, hunbdd hF, rfl⟩
  · unfold cofGerm d
    apply le_csInf
    · exact ⟨Cardinal.mk ((Set.univ : Set (ℕ → ℕ)) : Type),
        Set.univ, huniv, rfl⟩
    · intro c hc
      obtain ⟨F, hF, rfl⟩ := hc
      exact csInf_le (OrderBot.bddBelow _) ⟨F, hdom hF, rfl⟩
