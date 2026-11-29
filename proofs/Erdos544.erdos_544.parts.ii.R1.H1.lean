import OMAReductions.R_Erdos544_erdos_544_parts_ii_R1
import Mathlib

namespace OMA.Aux_Erdos544_erdos_544_parts_ii_R1_H1

open SimpleGraph

/-- Every triangle-free graph on `Fin n` has an independent set of size `k`. -/
def P (n k : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n),
    (∀ u v w : Fin n, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) →
    ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

/-- The set whose infimum is `classicalRamsey 3 k`. -/
def RS (k : ℕ) : Set ℕ :=
  { n : ℕ | ∀ (C : SimpleGraph (Fin n)),
      (completeGraph (Fin 3)).IsContained C ∨ (completeGraph (Fin k)).IsContained Cᶜ }

lemma classicalRamsey_eq (k : ℕ) : SimpleGraph.classicalRamsey 3 k = sInf (RS k) := rfl

lemma tri_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    (completeGraph (Fin 3)).IsContained G ↔ ∃ u v w, G.Adj u v ∧ G.Adj v w ∧ G.Adj u w := by
  rw [← not_cliqueFree_iff_top_isContained]
  unfold CliqueFree
  push_neg
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.1 ht
    exact ⟨a, b, c, hab, hbc, hac⟩
  · rintro ⟨u, v, w, huv, hvw, huw⟩
    exact ⟨{u, v, w}, is3Clique_iff.2 ⟨u, v, w, huv, huw, hvw, rfl⟩⟩

lemma ind_iff {n k : ℕ} (G : SimpleGraph (Fin n)) :
    (completeGraph (Fin k)).IsContained Gᶜ ↔
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
  rw [← not_cliqueFree_iff_top_isContained]
  unfold CliqueFree
  push_neg
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ht.card_eq, fun u hu v hv => ?_⟩
    by_cases huv : u = v
    · subst huv
      exact G.irrefl
    · have := ht.isClique hu hv huv
      rw [compl_adj] at this
      exact this.2
  · rintro ⟨S, hS, h⟩
    refine ⟨S, ⟨?_, hS⟩⟩
    intro u hu v hv huv
    rw [compl_adj]
    exact ⟨huv, h u hu v hv⟩

lemma mem_iff (n k : ℕ) : n ∈ RS k ↔ P n k := by
  unfold RS P
  simp only [Set.mem_setOf_eq]
  refine forall_congr' fun G => ?_
  rw [tri_iff, ind_iff]
  constructor
  · intro h hfree
    rcases h with ⟨u, v, w, h⟩ | h
    · exact absurd h (hfree u v w)
    · exact h
  · intro h
    by_cases hT : ∃ u v w, G.Adj u v ∧ G.Adj v w ∧ G.Adj u w
    · exact Or.inl hT
    · right
      apply h
      intro u v w huvw
      exact hT ⟨u, v, w, huvw⟩

lemma P_mono {n k : ℕ} (h : P n (k + 1)) : P n k := by
  intro G hG
  obtain ⟨S, hS, hind⟩ := h G hG
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (s := S) (n := k) (by omega)
  exact ⟨T, hT, fun u hu v hv => hind u (hTS hu) v (hTS hv)⟩

end OMA.Aux_Erdos544_erdos_544_parts_ii_R1_H1

open OMA.Aux_Erdos544_erdos_544_parts_ii_R1_H1 in
theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_ii_R1.H1 := by
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / c)
  have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := by
    have : 0 < m := by exact_mod_cast hm0
    omega
  obtain ⟨K, hK⟩ := h m hm1
  filter_upwards [Filter.eventually_ge_atTop K] with k hk
  have key : SimpleGraph.classicalRamsey 3 k ≤ SimpleGraph.classicalRamsey 3 (k + 1) ∧
      SimpleGraph.classicalRamsey 3 (k + 1) ≤ SimpleGraph.classicalRamsey 3 k + k / m := by
    rw [classicalRamsey_eq, classicalRamsey_eq]
    by_cases hne : (RS k).Nonempty
    · have h1 : sInf (RS k) ∈ RS k := Nat.sInf_mem hne
      have h2 : sInf (RS k) + k / m ∈ RS (k + 1) :=
        (mem_iff _ _).2 (hK k hk _ ((mem_iff _ _).1 h1))
      have h3 : sInf (RS (k + 1)) ∈ RS (k + 1) := Nat.sInf_mem ⟨_, h2⟩
      exact ⟨Nat.sInf_le ((mem_iff _ _).2 (P_mono ((mem_iff _ _).1 h3))), Nat.sInf_le h2⟩
    · have hne' : ¬ (RS (k + 1)).Nonempty := by
        rintro ⟨n, hn⟩
        exact hne ⟨n, (mem_iff _ _).2 (P_mono ((mem_iff _ _).1 hn))⟩
      rw [Set.not_nonempty_iff_eq_empty] at hne hne'
      rw [hne, hne']
      simp
  obtain ⟨k1, k2⟩ := key
  have e1 : (SimpleGraph.classicalRamsey 3 k : ℝ) ≤ SimpleGraph.classicalRamsey 3 (k + 1) := by
    exact_mod_cast k1
  have e2 : (SimpleGraph.classicalRamsey 3 (k + 1) : ℝ) ≤
      SimpleGraph.classicalRamsey 3 k + ((k / m : ℕ) : ℝ) := by
    exact_mod_cast k2
  have e3 : ((k / m : ℕ) : ℝ) ≤ (k : ℝ) / m := Nat.cast_div_le
  have e4 : (k : ℝ) / m ≤ c * k := by
    have h5 : 1 / (m : ℝ) ≤ c := by
      rw [div_le_iff₀ hm0]
      rw [div_lt_iff₀ hc] at hm
      linarith
    have h6 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc (k : ℝ) / m = (1 / m) * k := by ring
      _ ≤ c * k := mul_le_mul_of_nonneg_right h5 h6
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg (Nat.cast_nonneg k)]
  linarith
