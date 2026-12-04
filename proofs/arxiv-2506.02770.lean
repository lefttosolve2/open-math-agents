import OMAStatements.S_arxiv_2506_02770
import Mathlib

/-!
Summing the divergence over all vertices, every edge weight is counted once with a plus sign (at
its target) and once with a minus sign (at its source), so only the leg weights remain: the total
is `2 * d`. Each divergence is 2 or 4, so the total is also twice the number of vertices of
divergence 2 plus four times the number of vertices of divergence 4. Halving gives the claim.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_02770.main := by
  intro V E L _ _ _ _ G d hG
  obtain ⟨-, -, -, -, hleg, hdiv, -⟩ := hG
  have hE1 : ∑ v : V, OMA.S_arxiv_2506_02770.incoming G.target G.edgeWeight v =
      ∑ e : E, (G.edgeWeight e : ℤ) := by
    unfold OMA.S_arxiv_2506_02770.incoming
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _ => by simp)
  have hE2 : ∑ v : V, OMA.S_arxiv_2506_02770.incoming G.source G.edgeWeight v =
      ∑ e : E, (G.edgeWeight e : ℤ) := by
    unfold OMA.S_arxiv_2506_02770.incoming
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _ => by simp)
  have hL : ∑ v : V, OMA.S_arxiv_2506_02770.incoming G.legVertex G.legWeight v =
      ∑ l : L, (G.legWeight l : ℤ) := by
    unfold OMA.S_arxiv_2506_02770.incoming
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _ => by simp)
  have htot : ∑ v : V, OMA.S_arxiv_2506_02770.divergence G v = 2 * (d : ℤ) := by
    unfold OMA.S_arxiv_2506_02770.divergence
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hE1, hE2, hL]
    have h : (∑ l : L, (G.legWeight l : ℤ)) = 2 * (d : ℤ) := by exact_mod_cast hleg
    rw [h]
    ring
  have hpt : ∀ v : V, OMA.S_arxiv_2506_02770.divergence G v =
      2 * (if OMA.S_arxiv_2506_02770.divergence G v = 2 then (1 : ℤ) else 0) +
        4 * (if OMA.S_arxiv_2506_02770.divergence G v = 4 then (1 : ℤ) else 0) := by
    intro v
    rcases hdiv v with h | h <;> rw [h] <;> norm_num
  have hsum : ∑ v : V, OMA.S_arxiv_2506_02770.divergence G v =
      ∑ v : V, (2 * (if OMA.S_arxiv_2506_02770.divergence G v = 2 then (1 : ℤ) else 0) +
        4 * (if OMA.S_arxiv_2506_02770.divergence G v = 4 then (1 : ℤ) else 0)) :=
    Finset.sum_congr rfl (fun v _ => hpt v)
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_boole] at htot
  omega
