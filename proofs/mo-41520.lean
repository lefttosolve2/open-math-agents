import OMAStatements.S_mo_41520
import Mathlib

namespace OMA.P41520
open OMA.S_mo_41520

lemma energy_disjoint {V W : Type} (E : Finset (V × V)) (F : Finset (W × W)) (s : V ⊕ W → Bool) :
    energy (disjoint E F) s = energy E (s ∘ Sum.inl) + energy F (s ∘ Sum.inr) := by
  classical
  unfold energy disjoint
  rw [Finset.sum_union]
  · simp [Finset.sum_map]
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_map] at hx hx'
    obtain ⟨a, _, rfl⟩ := hx
    obtain ⟨b, _, hb⟩ := hx'
    have := congrArg Prod.fst hb
    simp at this

lemma mag_sum {V W : Type} [Fintype V] [Fintype W] (s : V ⊕ W → Bool) :
    magnetization s = magnetization (s ∘ Sum.inl) + magnetization (s ∘ Sum.inr) := by
  unfold magnetization
  rw [Fintype.sum_sum_type]
  rfl

lemma part_disjoint {V W : Type} [Fintype V] [Fintype W] (E : Finset (V × V))
    (F : Finset (W × W)) (J h : ℝ) :
    partition (disjoint E F) J h = partition E J h * partition F J h := by
  classical
  unfold partition
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  set e := Equiv.sumArrowEquivProdArrow V W Bool
  have h1 := Fintype.sum_equiv e (fun s => Real.exp (J * energy (disjoint E F) s + h * magnetization s))
    (fun p => Real.exp (J * energy (disjoint E F) (e.symm p) + h * magnetization (e.symm p)))
    (fun s => by simp)
  refine Eq.trans (Eq.trans (by congr 1; ext; simp) h1) ?_
  refine Finset.sum_congr (by ext; simp) ?_
  intro p _
  rw [energy_disjoint, mag_sum, ← Real.exp_add]
  congr 1
  have h1 : ((Equiv.sumArrowEquivProdArrow V W Bool).symm p) ∘ Sum.inl = p.1 := by
    funext x; rfl
  have h2 : ((Equiv.sumArrowEquivProdArrow V W Bool).symm p) ∘ Sum.inr = p.2 := by
    funext x; rfl
  rw [h1, h2]
  ring

lemma part_unit (J h : ℝ) :
    partition (∅ : Finset (Unit × Unit)) J h = Real.exp h + Real.exp (-h) := by
  classical
  unfold partition
  set e := Equiv.funUnique Unit Bool
  have h1 := Fintype.sum_equiv e (fun s => Real.exp (J * energy (∅ : Finset (Unit × Unit)) s +
    h * magnetization s)) (fun p => Real.exp (J * energy (∅ : Finset (Unit × Unit)) (e.symm p) +
    h * magnetization (e.symm p))) (fun s => by simp)
  refine Eq.trans (Eq.trans (by congr 1; ext; simp) h1) ?_
  simp [energy, magnetization, spin, e]

lemma part_edge (J : ℝ) :
    partition ({(false, true)} : Finset (Bool × Bool)) J 0 = 2 * Real.exp J + 2 * Real.exp (-J) := by
  classical
  unfold partition
  set e := Equiv.boolArrowEquivProd Bool
  have h1 := Fintype.sum_equiv e (fun s => Real.exp (J * energy ({(false, true)} : Finset (Bool × Bool))
    s + 0 * magnetization s)) (fun p => Real.exp (J * energy ({(false, true)} : Finset (Bool × Bool))
    (e.symm p) + 0 * magnetization (e.symm p))) (fun s => by simp)
  refine Eq.trans (Eq.trans (by congr 1; ext; simp) h1) ?_
  simp [energy, magnetization, spin, Fintype.sum_prod_type, e]
  ring_nf

end OMA.P41520

theorem OMA.solution : type_of% @OMA.S_mo_41520.main := by
  intro V _ E
  have hdh : ∀ J x, DifferentiableAt ℝ (fun h => OMA.S_mo_41520.partition E J h) x := by
    intro J x
    unfold OMA.S_mo_41520.partition
    fun_prop
  have hdJ : ∀ x, DifferentiableAt ℝ (fun J => OMA.S_mo_41520.partition E J 0) x := by
    intro x
    unfold OMA.S_mo_41520.partition
    fun_prop
  refine ⟨?_, ?_, ?_⟩
  · intro J h hh
    have hiso : (OMA.S_mo_41520.partition (OMA.S_mo_41520.isolated E) J) =
        fun x => OMA.S_mo_41520.partition E J x * (Real.exp x + Real.exp (-x)) := by
      funext x
      unfold OMA.S_mo_41520.isolated
      rw [OMA.P41520.part_disjoint, OMA.P41520.part_unit]
    have hc : HasDerivAt (fun x : ℝ => Real.exp x + Real.exp (-x)) (Real.exp h - Real.exp (-h)) h := by
      have := (Real.hasDerivAt_exp h).add ((Real.hasDerivAt_exp (-h)).comp h (hasDerivAt_neg h))
      convert this using 1
      all_goals first | rfl | ring
    have hm : HasDerivAt (fun x => OMA.S_mo_41520.partition E J x * (Real.exp x + Real.exp (-x)))
        (deriv (fun x => OMA.S_mo_41520.partition E J x) h * (Real.exp h + Real.exp (-h)) +
          OMA.S_mo_41520.partition E J h * (Real.exp h - Real.exp (-h))) h :=
      (hdh J h).hasDerivAt.mul hc
    rw [hiso, hm.deriv]
    have hne : Real.exp h - Real.exp (-h) ≠ 0 := by
      intro H
      have := Real.exp_injective (sub_eq_zero.1 H)
      exact hh (by linarith)
    field_simp
    ring
  · intro J hJ
    have hed : (fun x => OMA.S_mo_41520.partition (OMA.S_mo_41520.oneEdge E) x 0) =
        fun x => OMA.S_mo_41520.partition E x 0 * (2 * Real.exp x + 2 * Real.exp (-x)) := by
      funext x
      unfold OMA.S_mo_41520.oneEdge
      rw [OMA.P41520.part_disjoint, OMA.P41520.part_edge]
    have hc : HasDerivAt (fun x : ℝ => 2 * Real.exp x + 2 * Real.exp (-x))
        (2 * Real.exp J - 2 * Real.exp (-J)) J := by
      have := ((Real.hasDerivAt_exp J).const_mul 2).add
        (((Real.hasDerivAt_exp (-J)).comp J (hasDerivAt_neg J)).const_mul 2)
      convert this using 1
      all_goals first | rfl | ring
    have hm : HasDerivAt (fun x => OMA.S_mo_41520.partition E x 0 * (2 * Real.exp x + 2 * Real.exp (-x)))
        (deriv (fun x => OMA.S_mo_41520.partition E x 0) J * (2 * Real.exp J + 2 * Real.exp (-J)) +
          OMA.S_mo_41520.partition E J 0 * (2 * Real.exp J - 2 * Real.exp (-J))) J :=
      (hdJ J).hasDerivAt.mul hc
    rw [hed, hm.deriv]
    have hne : 2 * Real.exp J - 2 * Real.exp (-J) ≠ 0 := by
      intro H
      have := Real.exp_injective (by linarith : Real.exp J = Real.exp (-J))
      exact hJ (by linarith)
    have hne2 : Real.exp J - Real.exp (-J) ≠ 0 := fun H => hne (by linarith)
    field_simp
    ring
  · unfold OMA.S_mo_41520.partition
    simp
