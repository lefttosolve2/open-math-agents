import OMAReductions.R_Erdos155_erdos_155_R2
import Mathlib

-- Step Erdos155.erdos_155.R2.H1: hypothesis H1 of reduction Erdos155.erdos_155.R2
-- Credit: @shenxicao
-- F (N + k) is the sup of |A| over Sidon A in [1, N + k]. If A has at least two elements above N the
-- hypothesis gives a Sidon B in [1, N] with |A| <= |B| + 1 <= F N + 1. Otherwise A minus its (at most
-- one) element above N is a Sidon subset of [1, N], so again |A| <= F N + 1.

open Filter

lemma OMA.weak_of_sidon155 (A : Finset ℕ) (h : IsSidon (A : Set ℕ)) :
    ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → a = c ∨ a = d := by
  intro a ha b hb c hc d hd e
  rcases h a ha c hc b hb d hd e with h1 | h1
  · exact Or.inl h1.1
  · exact Or.inr h1.1

lemma OMA.sidon_of_weak155 (B : Finset ℕ)
    (h : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d → a = c ∨ a = d) :
    IsSidon (B : Set ℕ) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ e
  rcases h i₁ hi₁ i₂ hi₂ j₁ hj₁ j₂ hj₂ e with h1 | h1
  · left; exact ⟨h1, by omega⟩
  · right; exact ⟨h1, by omega⟩

lemma OMA.le_F155 (N : ℕ) (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 N) (hs : IsSidon (B : Set ℕ)) :
    B.card ≤ Erdos155.F N := by
  classical
  unfold Erdos155.F Finset.maxSidonSubsetCard
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB, hs⟩)

theorem OMA.solution : OMA.R_Erdos155_erdos_155_R2.H1 := by
  classical
  intro h k hk
  obtain ⟨N₀, hN₀⟩ := h k hk
  rw [eventually_atTop]
  refine ⟨N₀, fun N hN => ?_⟩
  show Finset.maxSidonSubsetCard (Finset.Icc 1 (N + k)) ≤ Erdos155.F N + 1
  unfold Finset.maxSidonSubsetCard
  apply Finset.sup_le
  intro A hA
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  obtain ⟨hsub, hsid⟩ := hA
  by_cases h2 : 2 ≤ (A.filter (fun x => N < x)).card
  · obtain ⟨B, hBsub, hBw, hcard⟩ := hN₀ N hN A hsub h2 (OMA.weak_of_sidon155 A hsid)
    have := OMA.le_F155 N B hBsub (OMA.sidon_of_weak155 B hBw)
    omega
  · have hsplit := Finset.card_filter_add_card_filter_not (s := A) (p := fun x => N < x)
    have hlow : (A.filter (fun x => ¬ N < x)) ⊆ Finset.Icc 1 N := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have := hsub hx.1
      rw [Finset.mem_Icc] at this ⊢
      omega
    have hlows : IsSidon ((A.filter (fun x => ¬ N < x) : Finset ℕ) : Set ℕ) := by
      intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ e
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi₁ hj₁ hi₂ hj₂
      exact hsid i₁ hi₁.1 j₁ hj₁.1 i₂ hi₂.1 j₂ hj₂.1 e
    have := OMA.le_F155 N _ hlow hlows
    omega
