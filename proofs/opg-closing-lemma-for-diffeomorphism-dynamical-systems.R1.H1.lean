import OMAReductions.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1
import Mathlib

open scoped ContDiff Manifold Topology
open OMA.S_opg_closing_lemma_for_diffeomorphism_dynamical_systems

theorem OMA.solution : OMA.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1.H1 := by
  intro h d M _ _ _ _ _ _ r hr f p hp o m ho s t K hK ε hε
  classical
  by_cases hperiodic : ∃ n : ℕ, 0 < n ∧ ((f : M → M)^[n]) p = p
  · refine ⟨f, hperiodic, fun i => ⟨(hK i).2, ?_⟩⟩
    intro l hl z hz
    simpa using hε
  have hd : 1 ≤ d := by
    by_contra hdim
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos hdim
    subst d
    have : DiscreteTopology M := ChartedSpace.discreteTopology (Euclidean 0) M
    obtain ⟨n, hn, x, hx, hfx⟩ :=
      hp {p} ((isOpen_discrete {p}).mem_nhds (Set.mem_singleton p))
    have hxp : x = p := Set.mem_singleton_iff.mp hx
    subst x
    exact hperiodic ⟨n, hn, Set.mem_singleton_iff.mp hfx⟩
  have hoMax : ((max 1 o : ℕ) : ℕ∞) ≤ r := by
    rcases le_total 1 o with ho₁ | ho₁
    · rwa [max_eq_right ho₁]
    · simpa only [max_eq_left ho₁, ENat.natCast_one] using hr
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨g, hg, hgK⟩ :=
    h d M hd r hr f p hp (fun n hn heq => hperiodic ⟨n, hn, heq⟩)
      (max 1 o) m (le_max_left _ _) hoMax s t K hK k
  refine ⟨g, hg, fun i => ⟨(hgK i).1, ?_⟩⟩
  intro l hl z hz
  exact ((hgK i).2 l (hl.trans (le_max_right _ _)) z hz).trans hk
