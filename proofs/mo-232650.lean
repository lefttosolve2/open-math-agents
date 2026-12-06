import OMAStatements.S_mo_232650
import Mathlib

namespace P14mo232650
open OMA.S_mo_232650 Filter Topology

theorem key (y : ℂ) (V : Set (ℂ × ℂ)) (hV : IsOpen V) (hy : ((0 : ℂ), y) ∈ V) :
    ((0 : ℂ), y) ∈ closure (S ∩ V) := by
  have hT : Tendsto (fun n : ℕ => (((1 : ℂ) / ((n : ℂ) + 1)), y)) atTop (𝓝 ((0 : ℂ), y)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat).prodMk_nhds tendsto_const_nhds
  apply mem_closure_of_tendsto hT
  have hev : ∀ᶠ n : ℕ in atTop, (((1 : ℂ) / ((n : ℂ) + 1)), y) ∈ V := hT (hV.mem_nhds hy)
  filter_upwards [hev] with n hn
  refine ⟨Or.inl ?_, hn⟩
  have : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simpa using this

theorem notS (y : ℂ) (hy : y ≠ 0) : ((0 : ℂ), y) ∉ S := by
  rintro (h | h)
  · exact h rfl
  · exact hy h

theorem ball_pt (ε : ℝ) (hε : 0 < ε) : ((0 : ℂ), ((ε / 2 : ℝ) : ℂ)) ∈ Metric.ball ((0 : ℂ × ℂ)) ε := by
  rw [Metric.mem_ball, Prod.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, dist_self, dist_zero_right, Complex.norm_real,
    Real.norm_eq_abs]
  rw [abs_of_pos (by linarith)]
  rw [max_lt_iff]
  constructor <;> linarith

theorem ne0 (ε : ℝ) (hε : 0 < ε) : ((ε / 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (by linarith : ε / 2 ≠ 0)

end P14mo232650

open P14mo232650 OMA.S_mo_232650 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_232650.main := by
  refine ⟨?_, ?_⟩
  · rintro ⟨U, Z, hU, hZ, hSUZ⟩
    have h0 : ((0 : ℂ), (0 : ℂ)) ∈ U := by
      have : ((0 : ℂ), (0 : ℂ)) ∈ S := Or.inr rfl
      rw [hSUZ] at this
      exact this.1
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU _ h0
    have hpU : ((0 : ℂ), ((ε / 2 : ℝ) : ℂ)) ∈ U := hball (ball_pt ε hε)
    have hcl := key ((ε / 2 : ℝ) : ℂ) U hU hpU
    have hsub : S ∩ U ⊆ Z := by
      intro p hp
      have := hp.1
      rw [hSUZ] at this
      exact this.2
    have hpZ : ((0 : ℂ), ((ε / 2 : ℝ) : ℂ)) ∈ Z := hZ.closure_subset_iff.mpr hsub hcl
    have hpS : ((0 : ℂ), ((ε / 2 : ℝ) : ℂ)) ∈ S := by
      rw [hSUZ]; exact ⟨hpU, hpZ⟩
    exact notS _ (ne0 ε hε) hpS
  · intro hlc
    let x0 : S := ⟨((0 : ℂ), (0 : ℂ)), Or.inr rfl⟩
    obtain ⟨K, hK, -, hKc⟩ := local_compact_nhds (x := x0) (n := Set.univ) Filter.univ_mem
    rw [nhds_subtype, Filter.mem_comap] at hK
    obtain ⟨U, hU, hUK⟩ := hK
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    have hK'c : IsCompact (Subtype.val '' K) := hKc.image continuous_subtype_val
    have hK'closed : IsClosed (Subtype.val '' K) := hK'c.isClosed
    have hcl := key ((ε / 2 : ℝ) : ℂ) (Metric.ball 0 ε) Metric.isOpen_ball (ball_pt ε hε)
    have hsub : S ∩ Metric.ball 0 ε ⊆ Subtype.val '' K := by
      intro p hp
      exact ⟨⟨p, hp.1⟩, hUK (hball hp.2), rfl⟩
    have hp := hK'closed.closure_subset_iff.mpr hsub hcl
    obtain ⟨q, -, hq⟩ := hp
    have := q.2
    rw [hq] at this
    exact notS _ (ne0 ε hε) this
