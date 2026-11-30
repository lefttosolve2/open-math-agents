import OMAReductions.R_Erdos812_erdos_812_parts_i_R1
import Mathlib

open Combinatorics Filter

theorem OMA.solution : OMA.R_Erdos812_erdos_812_parts_i_R1.H1 := by
  classical
  rintro ⟨k, N, hk, hN⟩
  -- membership of the graph-Ramsey bound in the hypergraph-Ramsey set
  have hmem : ∀ n m : ℕ, (∀ G : SimpleGraph (Fin m), ∃ S : Finset (Fin m), S.card = n ∧
        ((∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) ∨ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v))) →
      m ∈ { m | ∀ (c : Finset (Fin m) → Bool), ∃ (S : Finset (Fin m)), S.card = n ∧
        ∃ (color : Bool), ∀ (e : Finset (Fin m)), e ⊆ S → e.card = 2 → c e = color } := by
    intro n m hG c
    obtain ⟨S, hS, hcl⟩ := hG (SimpleGraph.fromRel (fun u v => c {u, v} = true))
    refine ⟨S, hS, ?_⟩
    rcases hcl with hcl | hcl
    · refine ⟨true, fun e he he2 => ?_⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 he2
      have hu : u ∈ S := he (by simp)
      have hv : v ∈ S := he (by simp)
      have := hcl u hu v hv huv
      rw [SimpleGraph.fromRel_adj] at this
      rcases this.2 with h | h
      · exact h
      · rw [Finset.pair_comm]; exact h
    · refine ⟨false, fun e he he2 => ?_⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 he2
      have hu : u ∈ S := he (by simp)
      have hv : v ∈ S := he (by simp)
      have := hcl u hu v hv huv
      rw [SimpleGraph.fromRel_adj] at this
      push_neg at this
      have h := (this huv).1
      simpa using h
  have hle : ∀ n ≥ N, ∃ m : ℕ, hypergraphRamsey 2 n ≤ m ∧ (k + 1) * m ≤ k * hypergraphRamsey 2 (n + 1) := by
    intro n hn
    obtain ⟨m, hG, hH⟩ := hN n hn
    refine ⟨m, Nat.sInf_le (hmem n m hG), ?_⟩
    obtain ⟨m', hG', -⟩ := hN (n + 1) (by omega)
    have hR : hypergraphRamsey 2 (n + 1) ∈ { m | ∀ (c : Finset (Fin m) → Bool),
        ∃ (S : Finset (Fin m)), S.card = n + 1 ∧
        ∃ (color : Bool), ∀ (e : Finset (Fin m)), e ⊆ S → e.card = 2 → c e = color } :=
      Nat.sInf_mem ⟨m', hmem (n + 1) m' hG'⟩
    by_contra hlt
    push_neg at hlt
    obtain ⟨H, hHT⟩ := hH (hypergraphRamsey 2 (n + 1)) (by linarith)
    obtain ⟨S, hS, b, hb⟩ := hR (fun e => decide (∀ u ∈ e, ∀ v ∈ e, u ≠ v → H.Adj u v))
    obtain ⟨⟨u, hu, v, hv, huv, hnadj⟩, ⟨u', hu', v', hv', huv', hadj⟩⟩ := hHT S hS
    have key : ∀ x y, x ≠ y →
        ((∀ a ∈ ({x, y} : Finset _), ∀ c ∈ ({x, y} : Finset _), a ≠ c → H.Adj a c) ↔ H.Adj x y) := by
      intro x y hxy
      constructor
      · intro h; exact h x (by simp) y (by simp) hxy
      · intro h a ha c hc hac
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc
        rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
        · exact absurd rfl hac
        · exact h
        · exact h.symm
        · exact absurd rfl hac
    have h1 := hb {u', v'} (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption) (Finset.card_pair huv')
    have h2 := hb {u, v} (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption) (Finset.card_pair huv)
    rw [← h1] at h2
    have h3 := decide_eq_decide.mp h2
    exact hnadj ((key u v huv).1 (h3.2 ((key u' v' huv').2 hadj)))
  refine ⟨1 / (k : ℝ), by positivity, ?_⟩
  rw [eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨m, hRm, hmR⟩ := hle n hnN
  obtain ⟨m0, hG0, -⟩ := hN n hnN
  have hR0 : hypergraphRamsey 2 n ∈ { m | ∀ (c : Finset (Fin m) → Bool),
      ∃ (S : Finset (Fin m)), S.card = n ∧
      ∃ (color : Bool), ∀ (e : Finset (Fin m)), e ⊆ S → e.card = 2 → c e = color } :=
    Nat.sInf_mem ⟨m0, hmem n m0 hG0⟩
  have hpos : 0 < hypergraphRamsey 2 n := by
    obtain ⟨S, hS, -⟩ := hR0 (fun _ => true)
    have := S.card_le_univ
    simp only [Fintype.card_fin] at this
    omega
  have hR0pos : (0:ℝ) < hypergraphRamsey 2 n := by exact_mod_cast hpos
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  have hm1 : ((k:ℝ) + 1) * hypergraphRamsey 2 n ≤ k * hypergraphRamsey 2 (n + 1) := by
    have a : (hypergraphRamsey 2 n : ℝ) ≤ m := by exact_mod_cast hRm
    have b : ((k:ℝ) + 1) * m ≤ k * hypergraphRamsey 2 (n + 1) := by exact_mod_cast hmR
    nlinarith
  rw [ge_iff_le, le_div_iff₀ hR0pos]
  have e : (1 + 1 / (k:ℝ)) * hypergraphRamsey 2 n = ((k:ℝ) + 1) * hypergraphRamsey 2 n / k := by
    field_simp
  rw [e, div_le_iff₀ hkpos]
  linarith
