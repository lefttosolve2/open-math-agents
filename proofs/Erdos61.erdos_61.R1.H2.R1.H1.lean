import OMAReductions.R_Erdos61_erdos_61_R1_H2_R1

-- Step Erdos61.erdos_61.R1.H2.R1.H1: hypothesis H1 of reduction Erdos61.erdos_61.R1.H2.R1
-- Credit: @EN1AK

open Erdos61 Filter SimpleGraph

namespace OMA.R_Erdos61_erdos_61_R1_H2_R1

lemma comap_compl {α β : Type*} (H : SimpleGraph α) (g : β ↪ α) :
    Hᶜ.comap g = (H.comap g)ᶜ := by
  ext x y
  simp [g.injective.eq_iff]

lemma small_graph {m : ℕ} (hm : m ≤ 2) (H : SimpleGraph (Fin m)) : H = ⊤ ∨ H = ⊥ := by
  revert H
  interval_cases m
  · decide
  · decide
  · intro H
    by_cases h : H.Adj 0 1
    · left
      ext x y
      fin_cases x <;> fin_cases y <;> simp_all [SimpleGraph.adj_comm]
    · right
      ext x y
      fin_cases x <;> fin_cases y <;> simp_all [SimpleGraph.adj_comm]

lemma compl_bound {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) (f : ℕ → ℝ)
    (h : IsErdosHajnalLowerBound Hᶜ f) : IsErdosHajnalLowerBound H f := by
  unfold IsErdosHajnalLowerBound at h ⊢
  filter_upwards [h] with n hn G hG
  have hno : ¬∃ g : α ↪ Fin n, Hᶜ = Gᶜ.comap g := by
    rintro ⟨g, hg⟩
    apply hG
    refine ⟨g, ?_⟩
    have hc := congrArg (fun K : SimpleGraph α => Kᶜ) hg
    simpa only [compl_compl, comap_compl] using hc
  have out := hn Gᶜ hno
  simpa only [indepNum_compl, cliqueNum_compl, or_comm] using out

end OMA.R_Erdos61_erdos_61_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos61_erdos_61_R1_H2_R1.H1 := by
  intro h m H htop hbot
  by_cases hm : m ≤ 2
  · rcases OMA.R_Erdos61_erdos_61_R1_H2_R1.small_graph hm H with rfl | rfl
    · exact (htop rfl).elim
    · exact (hbot rfl).elim
  have hm3 : 3 ≤ m := by omega
  letI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rcases H.connected_or_connected_compl with hc | hc
  · obtain ⟨k, hk⟩ := h m H hm3 htop hbot hc
    exact ⟨1 / ((k : ℝ) + 1), by positivity, hk⟩
  · have hctop : Hᶜ ≠ ⊤ := by
      intro he
      apply hbot
      have hc' := congrArg (fun K : SimpleGraph (Fin m) => Kᶜ) he
      simpa using hc'
    have hcbot : Hᶜ ≠ ⊥ := by
      intro he
      apply htop
      have hc' := congrArg (fun K : SimpleGraph (Fin m) => Kᶜ) he
      simpa using hc'
    obtain ⟨k, hk⟩ := h m Hᶜ hm3 hctop hcbot hc
    exact ⟨1 / ((k : ℝ) + 1), by positivity,
      OMA.R_Erdos61_erdos_61_R1_H2_R1.compl_bound H _ hk⟩
