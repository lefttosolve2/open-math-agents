import OMAStatements.S_mo_50156
import Mathlib
open OMA.S_mo_50156
open scoped BigOperators
namespace OMAAux_S_mo_50156
open scoped BigOperators
theorem main_aux : ¬ (∀ V : Submodule ℝ Vec, Module.finrank ℝ V = 2 →
    ∃ W : Submodule ℝ Vec, Module.finrank ℝ W = 2 ∧
      ∀ x ∈ V, ‖x‖ = sSup (pairing x '' testBall W)) := by
  intro h
  let L : Vec →ₗ[ℝ] ℝ := ∑ i : Fin 3, LinearMap.proj i
  have hL : ∀ x : Vec, L x = x 0 + x 1 + x 2 := by
    intro x
    simp [L, Fin.sum_univ_three]
  have hsurj : Function.Surjective L := fun r => ⟨![r,0,0], by rw [hL]; simp⟩
  have hrank : Module.finrank ℝ (LinearMap.ker L) = 2 := by
    have h1 := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h1
    omega
  obtain ⟨W, hW, hn⟩ := h (LinearMap.ker L) hrank
  have hcpt : IsCompact (testBall W) := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · refine IsClosed.inter W.closed_of_finiteDimensional ?_
      exact isClosed_le (continuous_finsetSum _ fun j _ => (continuous_apply j).abs) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0:Vec)) (r := 1)).subset fun y hy => ?_
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs]
      exact le_trans (Finset.single_le_sum (f := fun j => |y j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)) hy.2
  have hmem : ∀ k : Fin 3, (Pi.single k 1 : Vec) ∈ W := by
    intro k
    set x : Vec := fun j => if j = k then 2 else -1 with hx
    have hxV : x ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker, hL]
      fin_cases k <;> simp [hx] <;> norm_num
    have hxn : ‖x‖ = 2 := by
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg zero_le_two]
        intro i
        simp only [hx]
        split_ifs <;> norm_num
      · refine le_trans ?_ (norm_le_pi_norm x k)
        simp [hx]
    have h1 := hn x hxV
    rw [hxn] at h1
    have hc : IsCompact (pairing x '' testBall W) := by
      refine hcpt.image ?_
      unfold pairing
      exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
    have hne : (pairing x '' testBall W).Nonempty := ⟨_, 0, ⟨W.zero_mem, by simp⟩, rfl⟩
    have h2 := hc.sSup_mem hne
    rw [← h1] at h2
    obtain ⟨y, ⟨hyW, hy1⟩, hy2⟩ := h2
    unfold pairing at hy2
    rw [Fin.sum_univ_three] at hy2 hy1
    have key : ∀ a b c : ℝ, |a| + |b| + |c| ≤ 1 → 2*a - b - c = 2 → a = 1 ∧ b = 0 ∧ c = 0 := by
      intro a b c h1 h2
      have e1 := le_abs_self a
      have e2 := neg_le_abs b
      have e3 := neg_le_abs c
      have f1 := abs_nonneg b
      have f2 := abs_nonneg c
      have ha : |a| ≤ 1 := by linarith
      have hb : |b| = 0 := by linarith
      have hc : |c| = 0 := by linarith
      rw [abs_eq_zero] at hb hc
      refine ⟨?_, hb, hc⟩
      subst hb hc
      linarith
    have hy : y = Pi.single k 1 := by
      fin_cases k
      · simp [hx] at hy2
        obtain ⟨a, b, c⟩ := key (y 0) (y 1) (y 2) hy1 (by linarith)
        funext i; fin_cases i <;> simp [a, b, c]
      · simp [hx] at hy2
        obtain ⟨a, b, c⟩ := key (y 1) (y 0) (y 2) (by linarith) (by linarith)
        funext i; fin_cases i <;> simp [a, b, c]
      · simp [hx] at hy2
        obtain ⟨a, b, c⟩ := key (y 2) (y 0) (y 1) (by linarith) (by linarith)
        funext i; fin_cases i <;> simp [a, b, c]
    rw [← hy]; exact hyW
  have htop : W = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have e : v = v 0 • (Pi.single 0 1 : Vec) + v 1 • (Pi.single 1 1 : Vec) + v 2 • (Pi.single 2 1 : Vec) := by
      funext i; fin_cases i <;> simp
    rw [e]
    exact add_mem (add_mem (W.smul_mem _ (hmem 0)) (W.smul_mem _ (hmem 1))) (W.smul_mem _ (hmem 2))
  rw [htop, finrank_top, Module.finrank_fin_fun] at hW
  omega
end OMAAux_S_mo_50156

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50156.main) := by exact @OMAAux_S_mo_50156.main_aux
