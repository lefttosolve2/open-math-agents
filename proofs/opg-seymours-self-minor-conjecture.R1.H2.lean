import OMAReductions.R_opg_seymours_self_minor_conjecture_R1
import Mathlib

open OMA.S_opg_seymours_self_minor_conjecture

theorem OMA.solution : OMA.R_opg_seymours_self_minor_conjecture_R1.H2 := by
  intro V _ _ G ⟨F, hF⟩
  classical
  -- pigeonhole on neighbourhoods inside F
  have hinf : Infinite {v : V // v ∉ F} := by
    have : ((F : Set V)ᶜ).Infinite := (Finset.finite_toSet F).infinite_compl
    exact this.to_subtype
  let f : {v : V // v ∉ F} → Set (↥F) := fun v => {x | G.Adj v.1 x.1}
  obtain ⟨N, hN⟩ := Finite.exists_infinite_fiber f
  let emb := Infinite.natEmbedding (f ⁻¹' {N})
  let e : ℕ → V := fun k => (emb k).1.1
  have he_inj : Function.Injective e := by
    intro a b h
    apply emb.injective
    apply Subtype.ext
    apply Subtype.ext
    exact h
  have he_notF : ∀ k, e k ∉ F := fun k => (emb k).1.2
  have he_nb : ∀ k j, ∀ x ∈ F, G.Adj (e k) x → G.Adj (e j) x := by
    intro k j x hx h
    have hk : f (emb k).1 = N := (emb k).2
    have hj : f (emb j).1 = N := (emb j).2
    have : (⟨x, hx⟩ : ↥F) ∈ f (emb k).1 := h
    rw [hk, ← hj] at this
    exact this
  let σ : V → V := fun v => if h : v ∈ Set.range e then e (Classical.choose h + 1) else v
  have hσe : ∀ k, σ (e k) = e (k + 1) := by
    intro k
    have h : e k ∈ Set.range e := ⟨k, rfl⟩
    simp only [σ, dif_pos h]
    have := Classical.choose_spec h
    rw [he_inj this]
  have hσo : ∀ v, v ∉ Set.range e → σ v = v := by
    intro v hv
    simp only [σ, dif_neg hv]
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    by_cases ha : a ∈ Set.range e <;> by_cases hb : b ∈ Set.range e
    · obtain ⟨k, rfl⟩ := ha
      obtain ⟨j, rfl⟩ := hb
      rw [hσe, hσe] at hab
      have := he_inj hab
      rw [show k = j by omega]
    · obtain ⟨k, rfl⟩ := ha
      rw [hσe, hσo b hb] at hab
      exact absurd ⟨k + 1, hab⟩ hb
    · obtain ⟨j, rfl⟩ := hb
      rw [hσe, hσo a ha] at hab
      exact absurd ⟨j + 1, hab.symm⟩ ha
    · rwa [hσo a ha, hσo b hb] at hab
  refine ⟨fun v => {σ v}, ⟨fun v => ?_, fun u v huv => ?_, fun u v huv => ?_⟩, Or.inl ⟨e 0, ?_⟩⟩
  · exact ⟨SimpleGraph.Preconnected.of_subsingleton⟩
  · show Disjoint ({σ u} : Set V) {σ v}
    rw [Set.disjoint_singleton]
    exact fun h => huv (hσ_inj h)
  · refine ⟨σ u, rfl, σ v, rfl, ?_⟩
    by_cases hu : u ∈ Set.range e <;> by_cases hv : v ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hu
      obtain ⟨j, rfl⟩ := hv
      rcases hF _ _ huv with h | h
      · exact absurd h (he_notF k)
      · exact absurd h (he_notF j)
    · obtain ⟨k, rfl⟩ := hu
      rw [hσe, hσo v hv]
      have hvF : v ∈ F := (hF _ _ huv).resolve_left (he_notF k)
      exact he_nb k (k + 1) v hvF huv
    · obtain ⟨j, rfl⟩ := hv
      rw [hσe, hσo u hu]
      have huF : u ∈ F := (hF _ _ huv).resolve_right (he_notF j)
      exact (he_nb j (j + 1) u huF huv.symm).symm
    · rwa [hσo u hu, hσo v hv]
  · intro v hv
    rw [Set.mem_singleton_iff] at hv
    by_cases h : v ∈ Set.range e
    · obtain ⟨k, rfl⟩ := h
      rw [hσe] at hv
      have := he_inj hv
      omega
    · rw [hσo v h] at hv
      exact h ⟨0, hv⟩
