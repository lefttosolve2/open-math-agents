import OMAStatements.S_mo_41520
import Mathlib

open scoped BigOperators
open Finset

namespace OMA.P41520

open OMA.S_mo_41520

private lemma energy_union {V W : Type*} (E : Finset (V × V)) (F : Finset (W × W))
    (s : V ⊕ W → Bool) : energy (disjoint E F) s =
      energy E (s ∘ Sum.inl) + energy F (s ∘ Sum.inr) := by
  classical
  unfold energy disjoint
  rw [Finset.sum_union]
  · simp only [Finset.sum_map]
    rfl
  · rw [Finset.disjoint_left]
    rintro z hz hw
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hw
    exact Sum.inl_ne_inr (congrArg Prod.fst hy).symm

private lemma partition_union {V W : Type*} [Fintype V] [Fintype W]
    (E : Finset (V × V)) (F : Finset (W × W)) (J h : ℝ) :
    partition (disjoint E F) J h = partition E J h * partition F J h := by
  classical
  let : DecidableEq V := Classical.decEq V
  let : DecidableEq W := Classical.decEq W
  let : DecidableEq (V ⊕ W) := Classical.decEq (V ⊕ W)
  unfold partition
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let g : (V → Bool) × (W → Bool) → ℝ := fun p =>
    Real.exp (J * energy E p.1 + h * magnetization p.1) *
      Real.exp (J * energy F p.2 + h * magnetization p.2)
  refine (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V W Bool) _ g ?_).trans
    (Fintype.sum_prod_type g)
  intro s
  have hmag : magnetization s = magnetization (s ∘ Sum.inl) + magnetization (s ∘ Sum.inr) :=
    Fintype.sum_sum_type _
  simp only [energy_union, hmag, g]
  change _ = Real.exp (J * energy E (s ∘ Sum.inl) + h * magnetization (s ∘ Sum.inl)) *
    Real.exp (J * energy F (s ∘ Sum.inr) + h * magnetization (s ∘ Sum.inr))
  rw [← Real.exp_add]
  congr 1
  ring

private lemma partition_isolated (J h : ℝ) :
    partition (∅ : Finset (Unit × Unit)) J h = Real.exp h + Real.exp (-h) := by
  classical
  let : DecidableEq Unit := Classical.decEq Unit
  unfold partition
  refine (Fintype.sum_equiv (Equiv.funUnique Unit Bool) _ (fun s => Real.exp (h * spin s)) ?_).trans ?_
  · intro s
    simp [energy, magnetization, Equiv.funUnique]
  · simp [spin]

private lemma partition_edge (J : ℝ) :
    partition ({(false, true)} : Finset (Bool × Bool)) J 0 =
      2 * Real.exp J + 2 * Real.exp (-J) := by
  classical
  let : DecidableEq Bool := Classical.decEq Bool
  unfold partition
  refine (Fintype.sum_equiv (Equiv.boolArrowEquivProd Bool) _
    (fun s => Real.exp (J * (spin s.1 * spin s.2))) ?_).trans ?_
  · intro s
    simp [energy, Equiv.boolArrowEquivProd]
  · rw [Fintype.sum_prod_type]
    simp [spin]
    ring

private lemma recover (z q : ℝ → ℝ) (x a : ℝ)
    (hz : DifferentiableAt ℝ z x) (hq : HasDerivAt q a x) (ha : a ≠ 0) :
    z x = (deriv (fun t => z t * q t) x - q x * deriv z x) / a := by
  have h := (hz.hasDerivAt.mul hq).deriv
  change deriv (fun t => z t * q t) x = _ at h
  apply (eq_div_iff ha).mpr
  rw [h]
  ring

end OMA.P41520

open OMA.S_mo_41520 OMA.P41520 in
theorem OMA.solution : type_of% @OMA.S_mo_41520.main := by
  classical
  intro V _ E
  have hn (x : ℝ) (hx : x ≠ 0) : Real.exp x ≠ Real.exp (-x) := by
    intro h
    have := Real.exp_injective h
    exact hx (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · intro J h hh
    have hf : partition (isolated E) J =
        fun t => partition E J t * (Real.exp t + Real.exp (-t)) := by
      funext t
      rw [isolated, partition_union, partition_isolated]
    rw [hf]
    refine recover (partition E J) (fun t => Real.exp t + Real.exp (-t))
      h _ ?_ ?_ (sub_ne_zero.mpr (hn h hh))
    · unfold partition
      fun_prop
    · simpa [sub_eq_add_neg] using (Real.hasDerivAt_exp h).fun_add ((hasDerivAt_neg h).exp)
  · intro J hJ
    have hf : (fun t => partition (oneEdge E) t 0) =
        fun t => partition E t 0 * (2 * Real.exp t + 2 * Real.exp (-t)) := by
      funext t
      rw [oneEdge, partition_union, partition_edge]
    rw [hf]
    have hne : 2 * Real.exp J - 2 * Real.exp (-J) ≠ 0 := by
      intro he
      apply hn J hJ
      linarith
    refine recover (fun t => partition E t 0) (fun t => 2 * Real.exp t + 2 * Real.exp (-t))
      J _ ?_ ?_ hne
    · unfold partition
      fun_prop
    · simpa [sub_eq_add_neg] using ((Real.hasDerivAt_exp J).const_mul 2).fun_add
        (((hasDerivAt_neg J).exp).const_mul 2)
  · simp [partition, Fintype.card_bool]
