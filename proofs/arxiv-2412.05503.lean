import OMAStatements.S_arxiv_2412_05503
import Mathlib

namespace OMA.S_arxiv_2412_05503

def steps9 : Finset (Site 9) :=
  (Fintype.piFinset (fun _ : Fin 9 => ({-2, 0, 2} : Finset ℤ))).erase 0

def xpt (r : ℕ) : Torus 9 r := fun i => if i = 0 then 1 else 0

theorem steps9_coord {u : Site 9} (hu : u ∈ steps9) (i : Fin 9) :
    u i = -2 ∨ u i = 0 ∨ u i = 2 := by
  have h := (Fintype.mem_piFinset.1 (Finset.mem_of_mem_erase hu)) i
  simpa using h

theorem steps9_nonempty : steps9.Nonempty := by
  refine ⟨fun _ => 2, ?_⟩
  simp only [steps9, Finset.mem_erase, Fintype.mem_piFinset]
  refine ⟨?_, fun _ => by simp⟩
  intro h
  have := congrFun h 0
  simp at this

theorem steps9_zero : (0 : Site 9) ∉ steps9 := by
  simp [steps9]

theorem steps9_symm : IsSymmetric steps9 := by
  intro u hu σ negate
  have hc := steps9_coord hu
  simp only [steps9, Finset.mem_erase, Fintype.mem_piFinset] at hu ⊢
  obtain ⟨hne, -⟩ := hu
  constructor
  · intro h0
    apply hne
    funext i
    have := congrFun h0 (σ.symm i)
    simp only [Equiv.apply_symm_apply, Pi.zero_apply] at this
    split_ifs at this
    · simpa using this
    · simpa using this
  · intro i
    rcases hc (σ i) with h | h | h <;> split_ifs <;> simp [h]

theorem reach_inv {V : Type} {G : SimpleGraph V} (P : V → Prop)
    (hP : ∀ u v, G.Adj u v → P u → P v) {u v : V} (h : G.Reachable u v) (hu : P u) : P v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact hu
  | cons hadj p ih => exact ih (hP _ _ hadj hu)

theorem noconf {V : Type} {G : SimpleGraph V} (P : V → Prop)
    (hP : ∀ u v, G.Adj u v → P u → P v) {u v : V} (hu : P u) (hv : ¬ P v) (model : Model)
    (H : G.Subgraph) : ¬ IsConfiguration model u v H := by
  rintro ⟨-, hu', hv', hc, -⟩
  have hr : H.coe.Reachable ⟨u, hu'⟩ ⟨v, hv'⟩ := hc.preconnected _ _
  have hr2 : G.Reachable u v := hr.map H.hom
  exact hv (reach_inv P hP hr2 hu)

theorem lattice_inv (u v : Site 9) (h : (latticeGraph steps9).Adj u v) (hu : Even (u 0)) :
    Even (v 0) := by
  rw [latticeGraph, SimpleGraph.fromRel_adj] at h
  rw [Int.even_iff] at hu ⊢
  rcases h.2 with h | h
  · have := steps9_coord h 0
    simp only [Pi.sub_apply] at this
    omega
  · have := steps9_coord h 0
    simp only [Pi.sub_apply] at this
    omega

theorem cast2 {a : ℤ} (h : a = -2 ∨ a = 0 ∨ a = 2) : ((a : ℤ) : ZMod 2) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  rcases h with h | h | h <;> rw [h] <;> decide

theorem torus_inv (r : ℕ) (h2 : 2 ∣ r + 1) (u v : Torus 9 r)
    (h : (torusGraph steps9 r).Adj u v)
    (hu : ZMod.castHom h2 (ZMod 2) (u 0) = 0) : ZMod.castHom h2 (ZMod 2) (v 0) = 0 := by
  rw [torusGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨step, hs, he⟩ | ⟨step, hs, he⟩
  · have h1 := congrArg (ZMod.castHom h2 (ZMod 2)) (he 0)
    rw [map_sub, map_intCast, cast2 (steps9_coord hs 0), hu, sub_zero] at h1
    exact h1
  · have h1 := congrArg (ZMod.castHom h2 (ZMod 2)) (he 0)
    rw [map_sub, map_intCast, cast2 (steps9_coord hs 0), hu, zero_sub, neg_eq_zero] at h1
    exact h1

theorem torus_zero (r : ℕ) (hr : Odd r) (z : ℝ) :
    torusTwoPoint steps9 Model.animal r z (xpt r) = 0 := by
  have h2 : 2 ∣ r + 1 := by
    obtain ⟨k, hk⟩ := hr
    exact ⟨k + 1, by omega⟩
  have : IsEmpty {H : (torusGraph steps9 r).Subgraph //
      IsConfiguration Model.animal 0 (xpt r) H} := by
    refine ⟨fun H => ?_⟩
    refine noconf (fun u : Torus 9 r => ZMod.castHom h2 (ZMod 2) (u 0) = 0)
      (torus_inv r h2) ?_ ?_ _ H.1 H.2
    · simp
    · simp only [xpt, if_true, map_one]
      decide
  unfold torusTwoPoint finiteTwoPoint
  exact Finset.sum_of_isEmpty _

theorem rep_odd (r : ℕ) (hr : Odd r) : ¬ Even (representative (xpt r) 0) := by
  have h1 : 1 ≤ r := by
    obtain ⟨k, hk⟩ := hr
    omega
  have hv : (xpt r 0).val = 1 := by
    simp only [xpt, if_true]
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_eq_of_lt (by omega)
  unfold representative
  simp only [hv]
  rw [if_pos (by omega)]
  decide

theorem inf_zero (r : ℕ) (hr : Odd r) (z : ℝ) :
    infiniteTwoPoint steps9 Model.animal z (representative (xpt r)) = 0 := by
  have key : ∀ m : ℕ, numberWithBonds (G := latticeGraph steps9) Model.animal 0
      (representative (xpt r)) m = 0 := by
    intro m
    have : IsEmpty {H : (latticeGraph steps9).Subgraph //
        IsConfiguration Model.animal 0 (representative (xpt r)) H ∧ H.edgeSet.ncard = m} := by
      refine ⟨fun H => ?_⟩
      refine noconf (fun u : Site 9 => Even (u 0)) lattice_inv ?_ (rep_odd r hr) _ H.1 H.2.1
      simp
    unfold numberWithBonds
    exact Nat.card_of_isEmpty
  unfold infiniteTwoPoint
  simp [key]

end OMA.S_arxiv_2412_05503

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2412_05503.main) := by
  intro h
  obtain ⟨a, b, ha, hb, hs⟩ := h 9 (by norm_num) OMA.S_arxiv_2412_05503.steps9
    OMA.S_arxiv_2412_05503.steps9_nonempty OMA.S_arxiv_2412_05503.steps9_zero
    OMA.S_arxiv_2412_05503.steps9_symm OMA.S_arxiv_2412_05503.Model.animal
  have h1 := (hs 0).1 OMA.S_arxiv_2412_05503.xpt
  have h2 := h1.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h2
  have hodd : Odd (2 * N + 1) := ⟨N, rfl⟩
  have h3 := hN (2 * N + 1) (by omega)
  simp only [OMA.S_arxiv_2412_05503.torus_zero _ hodd, OMA.S_arxiv_2412_05503.inf_zero _ hodd,
    sub_zero, zero_div] at h3
  norm_num at h3
