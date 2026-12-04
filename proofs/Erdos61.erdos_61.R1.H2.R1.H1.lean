import OMAReductions.R_Erdos61_erdos_61_R1_H2_R1
import Mathlib.Tactic

-- Step Erdos61.erdos_61.R1.H2.R1.H1: hypothesis H1 of reduction Erdos61.erdos_61.R1.H2.R1
-- Credit: @ehsanmok

open Erdos61 SimpleGraph

theorem OMA.solution : OMA.R_Erdos61_erdos_61_R1_H2_R1.H1 := by
  intro hyp m H htop hbot
  -- complement transfer
  have transfer : ∀ f : ℕ → ℝ, IsErdosHajnalLowerBound Hᶜ f → IsErdosHajnalLowerBound H f := by
    intro f hf
    filter_upwards [hf] with n hn G hG
    have h' : ¬∃ g : Fin m ↪ Fin n, Hᶜ = Gᶜ.comap g := by
      rintro ⟨g, hg⟩
      apply hG
      refine ⟨g, ?_⟩
      ext u v
      have := congrArg (fun K : SimpleGraph (Fin m) => K.Adj u v) hg
      simp only [compl_adj, comap_adj, eq_iff_iff] at this
      have hinj : g u = g v ↔ u = v := g.injective.eq_iff
      rw [comap_adj]
      by_cases huv : u = v
      · subst huv; simp
      · have hg' : g u ≠ g v := fun h => huv (hinj.mp h)
        constructor
        · intro h; by_contra h2; exact (this.mpr ⟨hg', h2⟩).2 h
        · intro h; by_contra h2; exact (this.mp ⟨huv, h2⟩).2 h
    rcases hn Gᶜ h' with h | h
    · right; simpa using h
    · left; simpa using h
  -- non-adjacent and adjacent pairs
  obtain ⟨u, v, huv, hnuv⟩ : ∃ u v : Fin m, u ≠ v ∧ ¬ H.Adj u v := by
    by_contra hc
    push_neg at hc
    exact htop (by ext a b; simp only [top_adj]; exact ⟨fun h => H.ne_of_adj h, hc a b⟩)
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin m, H.Adj a b := by
    by_contra hc
    push_neg at hc
    exact hbot (by ext a b; simp only [bot_adj, iff_false]; exact hc a b)
  have hm : 3 ≤ m := by
    by_contra hlt
    push_neg at hlt
    have hab' := H.ne_of_adj hab
    interval_cases m
    · exact u.elim0
    · exact huv (Subsingleton.elim _ _)
    · fin_cases u <;> fin_cases v <;> fin_cases a <;> fin_cases b <;> simp_all [H.adj_comm]
  have : Nonempty (Fin m) := ⟨u⟩
  rcases H.connected_or_preconnected_compl with hc | hc
  · obtain ⟨k, hk⟩ := hyp m H hm htop hbot hc
    exact ⟨1 / ((k : ℝ) + 1), by positivity, hk⟩
  · have hc' : Hᶜ.Connected := ⟨hc⟩
    have h1 : Hᶜ ≠ ⊤ := by
      intro h; apply hbot; rw [← compl_compl H, h, compl_top]
    have h2 : Hᶜ ≠ ⊥ := by
      intro h; apply htop; rw [← compl_compl H, h, compl_bot]
    obtain ⟨k, hk⟩ := hyp m Hᶜ hm h1 h2 hc'
    exact ⟨1 / ((k : ℝ) + 1), by positivity, transfer _ hk⟩
