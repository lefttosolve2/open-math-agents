import OMAReductions.R_Erdos61_erdos_61_R1_H2_R1
import Mathlib

/-! A graph `H` on `Fin m` other than the complete and the empty graph has `m ≥ 3`, and either `H`
or its complement is connected. The Erdős–Hajnal bound passes to the complement (a graph avoids an
induced `Hᶜ` exactly when its complement avoids an induced `H`, and complementing swaps clique and
independence numbers), so the hypothesis for connected graphs covers every `H`, with exponent
`1 / (k + 1) > 0`. -/

namespace E61R1H2R1H1

open SimpleGraph

theorem comap_compl' {α β : Type} (G : SimpleGraph β) (g : α ↪ β) :
    (Gᶜ.comap g)ᶜ = G.comap g := by
  ext a b
  simp only [compl_adj, comap_adj, ne_eq, g.injective.eq_iff, not_and, not_not]
  constructor
  · rintro ⟨hab, h⟩; exact h hab
  · intro h; exact ⟨fun e => h.ne (congrArg g e), fun _ => h⟩

theorem ehlb_compl {α : Type} [Fintype α] [DecidableEq α] (H : SimpleGraph α) (f : ℕ → ℝ)
    (h : Erdos61.IsErdosHajnalLowerBound H f) : Erdos61.IsErdosHajnalLowerBound Hᶜ f := by
  unfold Erdos61.IsErdosHajnalLowerBound at h ⊢
  filter_upwards [h] with n hn G hG
  have h2 := hn Gᶜ (by
    rintro ⟨g, hg⟩
    apply hG
    refine ⟨g, ?_⟩
    rw [hg, comap_compl'])
  rw [indepNum_compl, cliqueNum_compl] at h2
  exact h2.symm

theorem adjc {V : Type} (H : SimpleGraph V) {a b : V} (h : ¬ H.Reachable a b) : Hᶜ.Adj a b := by
  rw [compl_adj]
  refine ⟨fun e => h (e ▸ Reachable.refl a), fun e => h e.reachable⟩

theorem conn_or {V : Type} [Nonempty V] (H : SimpleGraph V) : H.Connected ∨ Hᶜ.Connected := by
  by_cases hc : H.Preconnected
  · exact Or.inl ((connected_iff H).mpr ⟨hc, inferInstance⟩)
  · right
    refine (connected_iff _).mpr ⟨fun x y => ?_, inferInstance⟩
    simp only [Preconnected, not_forall] at hc
    obtain ⟨u, v, huv⟩ := hc
    by_cases hxy : H.Reachable x y
    · by_cases hxu : H.Reachable x u
      · have hxv : ¬ H.Reachable x v := fun hxv => huv (hxu.symm.trans hxv)
        have hyv : ¬ H.Reachable y v := fun hyv => hxv (hxy.trans hyv)
        exact (adjc H hxv).reachable.trans (adjc H hyv).symm.reachable
      · have hyu : ¬ H.Reachable y u := fun hyu => hxu (hxy.trans hyu)
        exact (adjc H hxu).reachable.trans (adjc H hyu).symm.reachable
    · exact (adjc H hxy).reachable

theorem three_le {m : ℕ} (H : SimpleGraph (Fin m)) (hT : H ≠ ⊤) (hB : H ≠ ⊥) : 3 ≤ m := by
  by_contra hm
  have e1 : ∃ a b, H.Adj a b := by
    by_contra hn
    push_neg at hn
    exact hB (by ext a b; simp [hn a b])
  have e2 : ∃ c d, c ≠ d ∧ ¬ H.Adj c d := by
    by_contra hn
    push_neg at hn
    exact hT (by ext a b; simp only [top_adj]; exact ⟨fun h => h.ne, hn a b⟩)
  obtain ⟨a, b, hab⟩ := e1
  obtain ⟨c, d, hcd, hn⟩ := e2
  have hne := hab.ne
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  have hne' : a.val ≠ b.val := fun e => hne (Fin.ext e)
  have hcd' : c.val ≠ d.val := fun e => hcd (Fin.ext e)
  rcases (show (c.val = a.val ∧ d.val = b.val) ∨ (c.val = b.val ∧ d.val = a.val) by omega) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Fin.ext h1, Fin.ext h2] at hn; exact hn hab
  · rw [Fin.ext h1, Fin.ext h2] at hn; exact hn hab.symm

end E61R1H2R1H1

open E61R1H2R1H1 in
theorem OMA.solution : OMA.R_Erdos61_erdos_61_R1_H2_R1.H1 := by
  intro h m H hT hB
  have hm : 3 ≤ m := three_le H hT hB
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rcases conn_or H with hc | hc
  · obtain ⟨k, hk⟩ := h m H hm hT hB hc
    exact ⟨1 / ((k : ℝ) + 1), by positivity, hk⟩
  · have hT' : Hᶜ ≠ ⊤ := by
      intro e; apply hB; rw [← compl_compl H, e, compl_top]
    have hB' : Hᶜ ≠ ⊥ := by
      intro e; apply hT; rw [← compl_compl H, e, compl_bot]
    obtain ⟨k, hk⟩ := h m Hᶜ hm hT' hB' hc
    refine ⟨1 / ((k : ℝ) + 1), by positivity, ?_⟩
    have h2 := ehlb_compl Hᶜ _ hk
    rwa [compl_compl] at h2
