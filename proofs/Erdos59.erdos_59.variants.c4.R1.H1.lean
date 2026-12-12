import OMAReductions.R_Erdos59_erdos_59_variants_c4_R1
import Mathlib

-- Proof of Erdos59.erdos_59.variants.c4.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos59.erdos_59.variants.c4.R1.H1`

1. Takes an extremal $C_4$-free graph $G$ on `Fin n` via `SimpleGraph.exists_isExtremal_free`
   and embeds `G.edgeFinset.powerset` injectively into `{G' | (cycleGraph 4).Free G'}` via
   `SimpleGraph.fromEdgeSet`, proving $2^{\mathrm{ex}(n; C_4)} \le \mathrm{numFree}(C_4, n)$.
2. Proves the exact equivalence between the $(1 + \varepsilon)$ exponential inequality and the
   sequential logarithmic inequality at $\varepsilon = 1 / (m + 1)$.
-/

namespace OMA.P_Erdos59_erdos_59_variants_c4_R1_H1

open Filter SimpleGraph Erdos59

private lemma cycleGraph_four_ne_bot : cycleGraph 4 ≠ ⊥ := by
  intro h
  have hadj : (cycleGraph 4).Adj 0 1 := by decide
  rw [h] at hadj
  exact hadj

private lemma two_pow_ex_le_numFree (n : ℕ) :
    2 ^ extremalNumber n (cycleGraph 4) ≤ numFree (cycleGraph 4) n := by
  obtain ⟨G, hdec, hGext⟩ := exists_isExtremal_free (V := Fin n) cycleGraph_four_ne_bot
  let _ : DecidableRel G.Adj := hdec
  obtain ⟨hGfree, hGcard⟩ := SimpleGraph.isExtremal_free_iff.mp hGext
  rw [Fintype.card_fin] at hGcard
  let f : Finset (Sym2 (Fin n)) → SimpleGraph (Fin n) := fun E => SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))
  have hf_edge : ∀ E ∈ G.edgeFinset.powerset, (f E).edgeSet = (E : Set (Sym2 (Fin n))) := by
    intro E hE
    have hEsub : (E : Set (Sym2 (Fin n))) ⊆ G.edgeSet := by
      intro e he
      have := Finset.mem_powerset.mp hE he
      exact G.mem_edgeFinset.mp this
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_diff, and_iff_left_iff_imp]
    intro he hdiag
    exact G.not_isDiag_of_mem_edgeSet (hEsub he) hdiag
  have hf_inj : Set.InjOn f ↑(G.edgeFinset.powerset) := by
    intro E₁ hE₁ E₂ hE₂ heq
    have hset : (E₁ : Set (Sym2 (Fin n))) = (E₂ : Set (Sym2 (Fin n))) := by
      rw [← hf_edge E₁ (Finset.mem_coe.mp hE₁), ← hf_edge E₂ (Finset.mem_coe.mp hE₂), heq]
    exact Finset.coe_injective hset
  have hf_maps : Set.MapsTo f ↑(G.edgeFinset.powerset) {G' : SimpleGraph (Fin n) | (cycleGraph 4).Free G'} := by
    intro E hE
    have hEsub : (E : Set (Sym2 (Fin n))) ⊆ G.edgeSet := by
      intro e he
      exact G.mem_edgeFinset.mp (Finset.mem_powerset.mp (Finset.mem_coe.mp hE) he)
    have hle : f E ≤ G := by
      intro u v huv
      rw [← SimpleGraph.mem_edgeSet] at huv ⊢
      rw [hf_edge E (Finset.mem_coe.mp hE)] at huv
      exact hEsub huv
    rintro ⟨φ⟩
    exact hGfree ⟨⟨⟨φ.toHom.toFun, fun huv => hle (φ.toHom.map_rel' huv)⟩, φ.injective⟩⟩
  have hle_card : (G.edgeFinset.powerset).card ≤ numFree (cycleGraph 4) n := by
    unfold numFree
    calc (G.edgeFinset.powerset).card
        = (↑(G.edgeFinset.powerset) : Set (Finset (Sym2 (Fin n)))).ncard := (Set.ncard_coe_finset _).symm
      _ = (f '' (↑(G.edgeFinset.powerset) : Set (Finset (Sym2 (Fin n))))).ncard := (hf_inj.ncard_image).symm
      _ ≤ {G' : SimpleGraph (Fin n) | (cycleGraph 4).Free G'}.ncard :=
          Set.ncard_le_ncard (Set.image_subset_iff.mpr hf_maps) (Set.toFinite _)
  rw [Finset.card_powerset, hGcard] at hle_card
  exact hle_card

theorem proof : OMA.R_Erdos59_erdos_59_variants_c4_R1.H1 := by
  refine ⟨two_pow_ex_le_numFree, ?_⟩
  constructor
  · intro h m
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    filter_upwards [h (1 / ((m : ℝ) + 1)) hpos] with n hn
    have hnf_pos : (0 : ℝ) < (numFree (cycleGraph 4) n : ℝ) := by
      exact_mod_cast numFree_pos cycleGraph_four_ne_bot n
    calc Real.log (numFree (cycleGraph 4) n : ℝ)
        ≤ Real.log ((2 : ℝ) ^ ((1 + 1 / ((m : ℝ) + 1)) * (extremalNumber n (cycleGraph 4) : ℝ))) :=
          Real.log_le_log hnf_pos hn
      _ = (1 + 1 / ((m : ℝ) + 1)) * (extremalNumber n (cycleGraph 4) : ℝ) * Real.log 2 := by
          rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  · intro h ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    filter_upwards [h m] with n hn
    have hnf_pos : (0 : ℝ) < (numFree (cycleGraph 4) n : ℝ) := by
      exact_mod_cast numFree_pos cycleGraph_four_ne_bot n
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hex_nonneg : (0 : ℝ) ≤ (extremalNumber n (cycleGraph 4) : ℝ) := by positivity
    have hmono : Real.log (numFree (cycleGraph 4) n : ℝ) ≤
        (1 + ε) * (extremalNumber n (cycleGraph 4) : ℝ) * Real.log 2 := by
      calc Real.log (numFree (cycleGraph 4) n : ℝ)
          ≤ (1 + 1 / ((m : ℝ) + 1)) * (extremalNumber n (cycleGraph 4) : ℝ) * Real.log 2 := hn
        _ ≤ (1 + ε) * (extremalNumber n (cycleGraph 4) : ℝ) * Real.log 2 := by
            have hle : 1 + 1 / ((m : ℝ) + 1) ≤ 1 + ε := by linarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hex_nonneg) hlog2
    rw [← Real.exp_log hnf_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [mul_comm (Real.log 2)]
    exact Real.exp_le_exp.mpr hmono

end OMA.P_Erdos59_erdos_59_variants_c4_R1_H1

theorem OMA.solution : OMA.R_Erdos59_erdos_59_variants_c4_R1.H1 :=
  OMA.P_Erdos59_erdos_59_variants_c4_R1_H1.proof
