import OMAStatements.S_mo_431130
import Mathlib

/-!
Number the pieces from a root so that every other piece has an earlier parent.
Absolute motions are obtained by composing the parent's motion with a relative
motion fixing the hinge. This construction supplies all hinge agreements and
connectivity. The two remaining hypotheses construct the partitions and
relative motions with collision-free trajectories and the specified endpoints.
-/

namespace OMA.R_mo_431130_R1

open OMA.S_mo_431130 Set

private theorem exists_motion {E : Type*} {n : ℕ} (parent : Fin (n + 1) → Fin (n + 1))
    (hparent : ∀ i, i ≠ 0 → parent i < i)
    (relative : Fin (n + 1) → ℝ → E → E) :
    ∃ σ : Fin (n + 1) → ℝ → E → E, ∀ i,
      σ i = if i = 0 then relative i else fun t x => σ (parent i) t (relative i t x) := by
  let w := (measure (fun i : Fin (n + 1) => i.val)).wf
  let step (i : Fin (n + 1))
      (earlier : ∀ j : Fin (n + 1), j.val < i.val → ℝ → E → E) :
      ℝ → E → E :=
    if hi : i = 0 then relative i
    else fun t x => earlier (parent i) (hparent i hi) t (relative i t x)
  refine ⟨w.fix step, ?_⟩
  intro i
  rw [WellFounded.fix_eq]
  by_cases hi : i = 0 <;> simp [step, hi]

private theorem motion_properties {E : Type*} [MetricSpace E] {n : ℕ}
    (parent : Fin (n + 1) → Fin (n + 1)) (hparent : ∀ i, i ≠ 0 → parent i < i)
    (relative σ : Fin (n + 1) → ℝ → E → E)
    (hσ : ∀ i, σ i = if i = 0 then relative i else fun t x => σ (parent i) t (relative i t x))
    (hiso : ∀ i t, Isometry (relative i t))
    (hcont : ∀ i, ContinuousOn (fun p : ℝ × E => relative i p.1 p.2) (Icc 0 1 ×ˢ univ))
    (hstart : ∀ i, relative i 0 = id) (i : Fin (n + 1)) :
    (∀ t, Isometry (σ i t)) ∧
    ContinuousOn (fun p : ℝ × E => σ i p.1 p.2) (Icc 0 1 ×ˢ univ) ∧ σ i 0 = id := by
  refine (measure (fun j : Fin (n + 1) => j.val)).wf.induction
    (C := fun j => (∀ t, Isometry (σ j t)) ∧
      ContinuousOn (fun p : ℝ × E => σ j p.1 p.2) (Icc 0 1 ×ˢ univ) ∧ σ j 0 = id) i ?_
  intro i ih
  by_cases hi : i = 0
  · rw [hσ i, if_pos hi]
    exact ⟨hiso i, hcont i, hstart i⟩
  · obtain ⟨hpIso, hpCont, hpStart⟩ := ih (parent i) (hparent i hi)
    rw [hσ i, if_neg hi]
    refine ⟨fun t => (hpIso t).comp (hiso i t), ?_, ?_⟩
    · exact hpCont.comp (continuous_fst.continuousOn.prodMk (hcont i))
        (fun _ hx => ⟨hx.1, mem_univ _⟩)
    · rw [hpStart, hstart i]
      rfl

private theorem connected_parent_graph {n : ℕ} (parent : Fin (n + 1) → Fin (n + 1))
    (hparent : ∀ i, i ≠ 0 → parent i < i) :
    (SimpleGraph.fromRel (fun i j => ∃ k, parent k = i ∧ k = j)).Connected := by
  let G : SimpleGraph (Fin (n + 1)) :=
    SimpleGraph.fromRel (fun i j => ∃ k, parent k = i ∧ k = j)
  have hreach (i : Fin (n + 1)) : G.Reachable 0 i := by
    refine (measure (fun j : Fin (n + 1) => j.val)).wf.induction
      (C := fun j => G.Reachable 0 j) i ?_
    intro i ih
    by_cases hi : i = 0
    · subst i
      exact SimpleGraph.Reachable.refl 0
    · have hlt := hparent i hi
      have hadj : G.Adj (parent i) i := ⟨ne_of_lt hlt, Or.inl ⟨i, rfl, rfl⟩⟩
      exact (ih (parent i) hlt).trans hadj.reachable
  rw [SimpleGraph.connected_iff]
  exact ⟨fun i j => (hreach i).symm.trans (hreach j), ⟨0⟩⟩

private theorem dissection_of_relative_motion {E : Type*} [MetricSpace E] {A B : Set E} {n : ℕ}
    (P : Fin (n + 1) → Set E) (parent : Fin (n + 1) → Fin (n + 1))
    (hinge : Fin (n + 1) → E) (relative : Fin (n + 1) → ℝ → E → E)
    (hpRoot : parent 0 = 0) (hparent : ∀ i, i ≠ 0 → parent i < i)
    (hnonempty : ∀ i, (P i).Nonempty) (hdisjoint : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hcover : (⋃ i, P i) = A) (hiso : ∀ i t, Isometry (relative i t))
    (hcont : ∀ i, ContinuousOn (fun p : ℝ × E => relative i p.1 p.2) (Icc 0 1 ×ˢ univ))
    (hstart : ∀ i, relative i 0 = id)
    (hclosure : ∀ i, hinge i ∈ closure (P (parent i)) ∩ closure (P i))
    (hfix : ∀ i, i ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1, relative i t (hinge i) = hinge i)
    (hgeometry : ∀ σ : Fin (n + 1) → ℝ → E → E,
      (∀ i, σ i = if i = 0 then relative i else fun t x => σ (parent i) t (relative i t x)) →
      (∀ t ∈ Icc (0 : ℝ) 1, Pairwise (fun i j => Disjoint (σ i t '' P i) (σ j t '' P j))) ∧
      (⋃ i, σ i 1 '' P i) = B) : HingedDissection A B := by
  obtain ⟨σ, hσ⟩ := exists_motion parent hparent relative
  obtain ⟨hcollision, htarget⟩ := hgeometry σ hσ
  have hprop i := motion_properties parent hparent relative σ hσ hiso hcont hstart i
  refine ⟨n + 1, n + 1, P, σ, hinge, parent, id, hnonempty, hdisjoint, hcover,
    fun i => (hprop i).1, fun i => (hprop i).2.1, hclosure, fun i => (hprop i).2.2,
    hcollision, htarget, ?_, connected_parent_graph parent hparent⟩
  intro i t ht
  change σ (parent i) t (hinge i) = σ i t (hinge i)
  by_cases hi : i = 0
  · subst i
    rw [hpRoot]
  · conv_rhs => rw [hσ i, if_neg hi]
    exact congrArg (σ (parent i) t) (hfix i hi t ht).symm

/-- Construct the partition and relative motions for the ball duplication. -/
def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  ∃ (n : ℕ) (P : Fin (n + 1) → Set E) (parent : Fin (n + 1) → Fin (n + 1))
    (hinge : Fin (n + 1) → E) (rel : Fin (n + 1) → ℝ → E → E),
    parent 0 = 0 ∧ (∀ i, i ≠ 0 → parent i < i) ∧
    (∀ i, (P i).Nonempty) ∧ Pairwise (fun i j => Disjoint (P i) (P j)) ∧
    (⋃ i, P i) = Metric.closedBall 0 1 ∧ (∀ i t, Isometry (rel i t)) ∧
    (∀ i, ContinuousOn (fun p : ℝ × E => rel i p.1 p.2) (Icc 0 1 ×ˢ univ)) ∧
    (∀ i, rel i 0 = id) ∧ (∀ i, hinge i ∈ closure (P (parent i)) ∩ closure (P i)) ∧
    (∀ i, i ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1, rel i t (hinge i) = hinge i) ∧
    ∀ σ : Fin (n + 1) → ℝ → E → E,
      (∀ i, σ i = if i = 0 then rel i else fun t x => σ (parent i) t (rel i t x)) →
      (∀ t ∈ Icc (0 : ℝ) 1, Pairwise (fun i j => Disjoint (σ i t '' P i) (σ j t '' P j))) ∧
      (⋃ i, σ i 1 '' P i) = Metric.closedBall (-e₀) 1 ∪ Metric.closedBall e₀ 1

/-- Construct the partition and relative motions for circle squaring. -/
def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  ∃ (n : ℕ) (P : Fin (n + 1) → Set E) (parent : Fin (n + 1) → Fin (n + 1))
    (hinge : Fin (n + 1) → E) (rel : Fin (n + 1) → ℝ → E → E),
    parent 0 = 0 ∧ (∀ i, i ≠ 0 → parent i < i) ∧
    (∀ i, (P i).Nonempty) ∧ Pairwise (fun i j => Disjoint (P i) (P j)) ∧
    (⋃ i, P i) = Metric.closedBall 0 1 ∧ (∀ i t, Isometry (rel i t)) ∧
    (∀ i, ContinuousOn (fun p : ℝ × E => rel i p.1 p.2) (Icc 0 1 ×ˢ univ)) ∧
    (∀ i, rel i 0 = id) ∧ (∀ i, hinge i ∈ closure (P (parent i)) ∩ closure (P i)) ∧
    (∀ i, i ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1, rel i t (hinge i) = hinge i) ∧
    ∀ σ : Fin (n + 1) → ℝ → E → E,
      (∀ i, σ i = if i = 0 then rel i else fun t x => σ (parent i) t (rel i t x)) →
      (∀ t ∈ Icc (0 : ℝ) 1, Pairwise (fun i j => Disjoint (σ i t '' P i) (σ j t '' P j))) ∧
      (⋃ i, σ i 1 '' P i) = {x : E | ∀ i, x i ∈ Icc 0 (Real.sqrt Real.pi)}

theorem main : H1 → H2 → type_of% @OMA.S_mo_431130.main := by
  intro h1 h2
  constructor
  · obtain ⟨n, P, parent, hinge, rel, hroot, hparent, hne, hd, hc, hi, hcon,
      hs, hclos, hf, hg⟩ := h1
    exact dissection_of_relative_motion P parent hinge rel hroot hparent hne hd hc hi hcon
      hs hclos hf hg
  · obtain ⟨n, P, parent, hinge, rel, hroot, hparent, hne, hd, hc, hi, hcon,
      hs, hclos, hf, hg⟩ := h2
    exact dissection_of_relative_motion P parent hinge rel hroot hparent hne hd hc hi hcon
      hs hclos hf hg

end OMA.R_mo_431130_R1
