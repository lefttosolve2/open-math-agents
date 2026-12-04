import OMAStatements.S_arxiv_2506_02770
import Mathlib


open OMA.S_arxiv_2506_02770 in
lemma OMA.P2506.hinc {A V : Type*} [Fintype A] [Fintype V] [DecidableEq V]
    (endpoint : A → V) (weight : A → ℕ) :
    ∑ v, incoming endpoint weight v = ∑ a, (weight a : ℤ) := by
  unfold incoming
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

open OMA.S_arxiv_2506_02770 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_02770.main := by
  intro V E L _ _ _ _ G d hG
  obtain ⟨_, _, _, _, hleg, hdiv, _⟩ := hG
  have htot : ∑ v, divergence G v = 2 * (d : ℤ) := by
    unfold divergence
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, OMA.P2506.hinc, OMA.P2506.hinc,
      OMA.P2506.hinc]
    have : ∑ l, (G.legWeight l : ℤ) = 2 * d := by exact_mod_cast hleg
    rw [this]
    ring
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => divergence G v = 2)] at htot
  have e1 : ∑ v ∈ Finset.univ.filter (fun v => divergence G v = 2), divergence G v =
      ∑ v ∈ Finset.univ.filter (fun v => divergence G v = 2), (2 : ℤ) :=
    Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
  have hf : Finset.univ.filter (fun v => ¬ divergence G v = 2) =
      Finset.univ.filter (fun v => divergence G v = 4) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hdiv v with h | h <;> simp [h]
  have e2 : ∑ v ∈ Finset.univ.filter (fun v => ¬ divergence G v = 2), divergence G v =
      ∑ v ∈ Finset.univ.filter (fun v => divergence G v = 4), (4 : ℤ) := by
    rw [hf]
    exact Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
  rw [e1, e2, Finset.sum_const, Finset.sum_const] at htot
  simp only [nsmul_eq_mul] at htot
  have : (((Finset.univ.filter (fun v => divergence G v = 2)).card +
      2 * (Finset.univ.filter (fun v => divergence G v = 4)).card : ℕ) : ℤ) = d := by
    push_cast
    linarith
  exact_mod_cast this
