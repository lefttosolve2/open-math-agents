import OMAStatements.S_mo_324822
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
A finite obstruction to the representation asked for in MO324822.
Joshua Grochow's source answer (2019) already argues that the claim is
false in general using walk statistics, and suggests a finite inconsistent
linear system, possibly on five vertices. Here the connected pattern is K1,4,
and the hosts are its sixteen spanning substars. Inclusion-exclusion over
the four leaf edges annihilates every adjacency power from1 through5:
a walk that covers all four edges requires at least six steps.

The integer matrix identities are checked by ordinary kernel reduction
and then transported to real matrices. Degree monotonicity shows that
only the full star has any copy of the pattern. Its copy count is positive,
contradicting any fixed linear combination of those adjacency powers.
Mathlib.copyCount is the ordinary unlabelled non-induced copy count; no
normalization or reinterpretation of the source's subgraphs is used.
-/

namespace OMA.S_mo_324822

private def graph (mask : Fin 16) : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧
    ((u = 0 ∧ mask.val.testBit (v.val - 1) = true) ∨
     (v = 0 ∧ mask.val.testBit (u.val - 1) = true))
  symm := ⟨by
    intro u v h
    exact ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

private instance (mask : Fin 16) : DecidableRel (graph mask).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private def weight : Fin 16 → ℤ :=
  ![1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1]

private lemma proper_degree : ∀ mask : Fin 16, mask ≠ 15 →
    ∀ v : Fin 5, (graph mask).degree v ≤ 3 := by decide

private lemma full_center_degree : (graph 15).degree 0 = 4 := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
private lemma integer_cancellation : ∀ i : Fin 5, ∀ u v : Fin 5,
    ∑ mask : Fin 16, weight mask * ((graph mask).adjMatrix ℤ ^ (i.val + 1)) u v = 0 := by
  decide


private lemma adjacency_cast (mask : Fin 16) :
    (Int.castRingHom ℝ).mapMatrix ((graph mask).adjMatrix ℤ) = adjacency (graph mask) := by
  ext u v
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, adjacency, SimpleGraph.adjMatrix_apply]

private lemma power_cast (mask : Fin 16) (i : ℕ) (u v : Fin 5) :
    (((graph mask).adjMatrix ℤ ^ i) u v : ℝ) = (adjacency (graph mask) ^ i) u v := by
  have h := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M u v)
    (map_pow (Int.castRingHom ℝ).mapMatrix ((graph mask).adjMatrix ℤ) i)
  rw [adjacency_cast] at h
  exact h

private lemma real_cancellation (i : Fin 5) (u v : Fin 5) :
    ∑ mask : Fin 16, (weight mask : ℝ) * (adjacency (graph mask) ^ (i.val + 1)) u v = 0 := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (integer_cancellation i u v)
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_zero, power_cast] using h

private lemma statistic_cancellation (coefficients : Fin 5 → Matrix (Fin 5) (Fin 5) ℝ) :
    ∑ mask : Fin 16, (weight mask : ℝ) * statistic coefficients (graph mask) = 0 := by
  unfold statistic
  calc
    _ = ∑ i : Fin 5, ∑ u : Fin 5, ∑ v : Fin 5, coefficients i u v *
        (∑ mask : Fin 16, (weight mask : ℝ) *
          (adjacency (graph mask) ^ (i.val + 1)) u v) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro mask _
      ac_rfl
    _ = 0 := by simp [real_cancellation]

private lemma copyCount_eq_zero_of_degree {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (S : SimpleGraph W) (c : W)
    [DecidableRel G.Adj] [DecidableRel S.Adj]
    (h : ∀ v : V, G.degree v < S.degree c) : G.copyCount S = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hp
  obtain ⟨f⟩ := SimpleGraph.copyCount_pos.mp hp
  exact (Nat.not_le_of_lt (h (f c))) (f.degree_le c)

private lemma copyCount_self_pos {V : Type*} [Fintype V] (S : SimpleGraph V) :
    0 < S.copyCount S := by
  exact SimpleGraph.copyCount_pos.mpr (SimpleGraph.IsContained.refl S)

private lemma proper_copyCount (mask : Fin 16) (hm : mask ≠ 15) :
    (graph mask).copyCount (graph 15) = 0 := by
  apply copyCount_eq_zero_of_degree _ _ 0
  intro v
  rw [full_center_degree]
  exact Nat.lt_succ_of_le (proper_degree mask hm v)

private lemma full_copyCount_pos : 0 < (graph 15).copyCount (graph 15) :=
  copyCount_self_pos _

private lemma full_center_adj : ∀ v : Fin 5, v ≠ 0 → (graph 15).Adj 0 v := by
  decide

private lemma full_connected : (graph 15).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨0, fun v => ?_⟩
  by_cases hv : v = 0
  · subst v
    exact SimpleGraph.Reachable.rfl
  · exact (full_center_adj v hv).reachable

private lemma alternating_copies_pos :
    0 < ∑ mask : Fin 16, (weight mask : ℝ) *
      ((graph mask).copyCount (graph 15) : ℝ) := by
  have hsum : (∑ mask : Fin 16, (weight mask : ℝ) *
      ((graph mask).copyCount (graph 15) : ℝ)) =
      ((graph 15).copyCount (graph 15) : ℝ) := by
    rw [Finset.sum_eq_single (15 : Fin 16)]
    · have hw : weight 15 = 1 := by decide
      rw [hw]
      simp
    · intro mask _ hm
      rw [proper_copyCount mask hm]
      simp
    · simp
  rw [hsum]
  exact_mod_cast full_copyCount_pos


private theorem no_representation :
    ¬ ∃ coefficients : Fin 5 → Matrix (Fin 5) (Fin 5) ℝ,
      ∀ G : SimpleGraph (Fin 5), (G.copyCount (graph 15) : ℝ) = statistic coefficients G := by
  rintro ⟨coefficients, h⟩
  have heq := statistic_cancellation coefficients
  have hp := alternating_copies_pos
  simp_rw [h] at hp
  rw [heq] at hp
  exact (lt_irrefl 0) hp


end OMA.S_mo_324822

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_324822.main) := by
  intro h
  exact OMA.S_mo_324822.no_representation
    (h 5 5 (OMA.S_mo_324822.graph 15) OMA.S_mo_324822.full_connected)
