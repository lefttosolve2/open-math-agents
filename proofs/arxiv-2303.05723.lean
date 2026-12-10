import OMAStatements.S_arxiv_2303_05723
import Mathlib

namespace Arxiv230305723Aux

open SimpleGraph

theorem split_admissible (V : Type) [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (K : Set V) (hK : G.IsClique K) (hI : ∀ x ∈ Kᶜ, ∀ y ∈ Kᶜ, ¬ G.Adj x y) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ x y : V, G.Adj x y → T.dist x y ≤ 3 := by
  classical
  by_cases hKne : ∃ c, c ∈ K
  swap
  · push Not at hKne
    obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
    refine ⟨T, hTG, hT, ?_⟩
    intro x y hxy
    exact absurd hxy (hI x (hKne x) y (hKne y))
  obtain ⟨c, hc⟩ := hKne
  have hnb : ∀ x, x ∉ K → ∃ y, y ∈ K ∧ G.Adj x y := by
    intro x hx
    obtain ⟨p⟩ := hG.preconnected x c
    cases p with
    | nil => exact absurd hc hx
    | cons h q =>
      refine ⟨_, ?_, h⟩
      by_contra hn
      exact hI _ hx _ hn h
  choose! f hfK hfadj using hnb
  let H : SimpleGraph V :=
    SimpleGraph.fromRel (fun x y => (x ∈ K ∧ y = c) ∨ (x ∉ K ∧ y = f x))
  have hHadj : ∀ x y, H.Adj x y ↔ x ≠ y ∧ (((x ∈ K ∧ y = c) ∨ (x ∉ K ∧ y = f x)) ∨
      ((y ∈ K ∧ x = c) ∨ (y ∉ K ∧ x = f y))) := fun x y => SimpleGraph.fromRel_adj _ x y
  have hHG : H ≤ G := by
    intro x y h
    rw [hHadj] at h
    obtain ⟨hne, h⟩ := h
    rcases h with (⟨hx, hy⟩ | ⟨hx, hy⟩) | (⟨hy, hx⟩ | ⟨hy, hx⟩)
    · subst hy; exact hK hx hc hne
    · subst hy; exact hfadj x hx
    · subst hx; exact hK hc hy hne
    · subst hx; exact (hfadj y hy).symm
  have hHnotK : ∀ w u, w ∉ K → H.Adj w u → u = f w := by
    intro w u hw h
    rw [hHadj] at h
    obtain ⟨_, h⟩ := h
    rcases h with (⟨hx, _⟩ | ⟨_, hy⟩) | (⟨_, hx⟩ | ⟨_, hx⟩)
    · exact absurd hx hw
    · exact hy
    · subst hx; exact absurd hc hw
    · exact absurd (hx ▸ hfK u ‹_›) hw
  have hreach : ∀ x, H.Reachable c x := by
    have hK' : ∀ x, x ∈ K → H.Reachable c x := by
      intro x hx
      by_cases hxc : x = c
      · subst hxc; exact Reachable.refl _
      · have : H.Adj x c := (hHadj x c).2 ⟨hxc, Or.inl (Or.inl ⟨hx, rfl⟩)⟩
        exact this.symm.reachable
    intro x
    by_cases hx : x ∈ K
    · exact hK' x hx
    · have hne : x ≠ f x := fun h => hx (h ▸ hfK x hx)
      have : H.Adj x (f x) := (hHadj x (f x)).2 ⟨hne, Or.inl (Or.inr ⟨hx, rfl⟩)⟩
      exact (hK' _ (hfK x hx)).trans this.symm.reachable
  have hHconn : H.Connected := (connected_iff_exists_forall_reachable H).2 ⟨c, hreach⟩
  obtain ⟨T, hTH, hT⟩ := hHconn.exists_isTree_le
  have hTpre := hT.connected.preconnected
  have key1 : ∀ x, x ∉ K → T.Adj x (f x) := by
    intro x hx
    have hxc : x ≠ c := fun h => hx (h ▸ hc)
    obtain ⟨p⟩ := hTpre x c
    cases p with
    | nil => exact absurd rfl hxc
    | cons h q =>
      have := hHnotK x _ hx (hTH h)
      rw [← this]
      exact h
  have key2 : ∀ k, k ∈ K → k ≠ c → T.Adj k c := by
    intro k hk hkc
    obtain ⟨p⟩ := hTpre k c
    obtain ⟨q, hq⟩ : ∃ q : T.Walk k c, q.IsPath := ⟨p.bypass, p.bypass_isPath⟩
    cases q with
    | nil => exact absurd rfl hkc
    | cons h r =>
      rename_i w
      have hHkw := hTH h
      rw [hHadj] at hHkw
      obtain ⟨_, hh⟩ := hHkw
      rcases hh with (⟨_, hw⟩ | ⟨hk', _⟩) | (⟨_, hkc'⟩ | ⟨hwK, hkf⟩)
      · rw [hw] at h; exact h
      · exact absurd hk hk'
      · exact absurd hkc' hkc
      · exfalso
        have hwc : w ≠ c := fun h => hwK (h ▸ hc)
        cases r with
        | nil => exact hwc rfl
        | cons h' r' =>
          rename_i u
          have hu : u = f w := hHnotK w u hwK (hTH h')
          rw [Walk.cons_isPath_iff] at hq
          apply hq.2
          rw [Walk.support_cons]
          apply List.mem_cons_of_mem
          have : u = k := hu.trans hkf.symm
          subst this
          exact Walk.start_mem_support r'
  have hKK : ∀ a b, a ∈ K → b ∈ K → ∃ p : T.Walk a b, p.length ≤ 2 := by
    intro a b ha hb
    by_cases hab : a = b
    · subst hab; exact ⟨Walk.nil, by simp⟩
    by_cases hac : a = c
    · subst hac
      have hbc : b ≠ a := fun h => hab h.symm
      exact ⟨Walk.cons (key2 b hb hbc).symm Walk.nil, by simp⟩
    by_cases hbc : b = c
    · subst hbc
      exact ⟨Walk.cons (key2 a ha hac) Walk.nil, by simp⟩
    exact ⟨Walk.cons (key2 a ha hac) (Walk.cons (key2 b hb hbc).symm Walk.nil), by simp⟩
  have hout : ∀ x y, x ∉ K → y ∈ K → T.dist x y ≤ 3 := by
    intro x y hx hy
    obtain ⟨p, hp⟩ := hKK (f x) y (hfK x hx) hy
    have := SimpleGraph.dist_le (Walk.cons (key1 x hx) p)
    simp only [Walk.length_cons] at this
    omega
  refine ⟨T, hTH.trans hHG, hT, ?_⟩
  intro x y hxy
  by_cases hx : x ∈ K
  · by_cases hy : y ∈ K
    · obtain ⟨p, hp⟩ := hKK x y hx hy
      exact (SimpleGraph.dist_le p).trans (by omega)
    · rw [SimpleGraph.dist_comm]
      exact hout y x hy hx
  · by_cases hy : y ∈ K
    · exact hout x y hx hy
    · exact absurd hxy (hI x hx y hy)

end Arxiv230305723Aux

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_05723.main := by
  intro V _ G hG hS
  obtain ⟨K, hK, hI⟩ := hS
  exact Arxiv230305723Aux.split_admissible V G hG K hK hI
