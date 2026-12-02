import OMAStatements.S_oeis_a144841

/-! A reflection-symmetric configuration and 27 pairs supply the certificate. The connected-component argument is adapted from the previous proof by @ethduke (PR #109849). -/

namespace A144841D

open OMA.S_oeis_a144841

/-- Reflection in the equatorial plane exchanges the last two sphere points. -/
def zP : Fin 5 → Point ℤ := ![(15,0,0),(9,-12,0),(-15,0,0),(5,2,14),(5,2,-14)]

/-- A witness above the equator and its reflected copy for each of 27 sign patterns. -/
def zT (i : Fin 54) : Point ℤ :=
  let (x,y,z) := (![(6,-1,12),(7,-4,9),(11,1,8),(14,1,2),(6,2,1),(12,0,4),(6,0,1),(6,1,1),(13,-1,2),(6,-1,1),(14,-4,1),(5,0,13),(0,-1,8),(4,-2,13),(0,-7,1),(0,0,1),(0,1,1),(0,-1,1),(7,-13,2),(-1,-8,1),(12,3,6),(5,3,1),(1,3,13),(-6,1,8),(-7,1,6),(0,4,1),(0,2,1)] : Fin 27 → Point ℤ) (Fin.ofNat 27 i.val)
  (x,y,if i.val < 27 then z else -z)

/-- Integer points as real points. -/
def cast3 (a : Point ℤ) : Point ℝ := ((a.1 : ℝ), (a.2.1 : ℝ), (a.2.2 : ℝ))

theorem side_cast (a b c x : Point ℤ) :
    side (cast3 a) (cast3 b) (cast3 c) (cast3 x) = ((side a b c x : ℤ) : ℝ) := by
  simp only [side, cast3]
  push_cast
  ring

theorem sq_cast (a : Point ℤ) : OMA.S_oeis_a144841.sq (cast3 a) = ((OMA.S_oeis_a144841.sq a : ℤ) : ℝ) := by
  simp only [OMA.S_oeis_a144841.sq, cast3]
  push_cast
  ring

theorem cast3_injective : Function.Injective cast3 := by
  rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h
  simpa [cast3] using h

/-- The real configuration. -/
def p : Fin 5 → Point ℝ := fun i => cast3 (zP i)

theorem zP_sphere : ∀ i, OMA.S_oeis_a144841.sq (zP i) = 225 := by decide

theorem zP_inj : Function.Injective zP := by decide

theorem zP_gen : ∀ i j k l : Fin 5, i < j → j < k → k < l → side (zP i) (zP j) (zP k) (zP l) ≠ 0 := by
  decide

theorem p_valid : valid (15 : ℝ) p := by
  refine ⟨by norm_num, cast3_injective.comp zP_inj, fun i => ?_, fun i j k l hij hjk hkl => ?_⟩
  · simp only [p, sq_cast, zP_sphere]
    norm_num
  · simp only [p, side_cast]
    exact_mod_cast zP_gen i j k l hij hjk hkl

theorem zT_ball : ∀ t, OMA.S_oeis_a144841.sq (zT t) < 225 := by decide

set_option maxRecDepth 100000 in
theorem zT_off : ∀ t, ∀ i j k : Fin 5, i < j → j < k → side (zP i) (zP j) (zP k) (zT t) ≠ 0 := by
  decide +kernel

/-- The test points as points of the cut ball. -/
def tp (t : Fin 54) : Cut (15 : ℝ) p :=
  ⟨cast3 (zT t), by
    refine ⟨?_, fun i j k hij hjk => ?_⟩
    · rw [sq_cast]
      have := zT_ball t
      norm_num
      exact_mod_cast this
    · simp only [p, side_cast]
      exact_mod_cast zT_off t i j k hij hjk⟩

/-- Points in one connected component lie on the same side of every plane. -/
theorem same_side (i j k : Fin 5) (hij : i < j) (hjk : j < k) (x y : Cut (15 : ℝ) p)
    (h : ConnectedComponents.mk x = ConnectedComponents.mk y)
    (hx : 0 < side (p i) (p j) (p k) x.1) : 0 < side (p i) (p j) (p k) y.1 := by
  set f : Cut (15 : ℝ) p → ℝ := fun z => side (p i) (p j) (p k) z.1 with hf
  have hcont : Continuous f := by
    simp only [hf, side]
    fun_prop
  have hne : ∀ z, f z ≠ 0 := fun z => z.2.2 i j k hij hjk
  have hU : IsClopen {z | 0 < f z} := by
    constructor
    · have : {z | 0 < f z} = {z | 0 ≤ f z} := by
        ext z
        change (0 < f z) ↔ (0 ≤ f z)
        exact ⟨le_of_lt, fun h0 => lt_of_le_of_ne h0 (Ne.symm (hne z))⟩
      rw [this]
      exact isClosed_le continuous_const hcont
    · exact isOpen_lt continuous_const hcont
  have hsub := hU.connectedComponent_subset (x := x) hx
  rw [ConnectedComponents.coe_eq_coe.mp h] at hsub
  exact hsub mem_connectedComponent

set_option maxRecDepth 100000 in
theorem zT_sep : ∀ s t : Fin 54, s ≠ t → ∃ i j k : Fin 5, i < j ∧ j < k ∧
    ¬ (0 < side (zP i) (zP j) (zP k) (zT s) ↔ 0 < side (zP i) (zP j) (zP k) (zT t)) := by
  decide +kernel

theorem attain : attainable 5 54 := by
  refine ⟨15, p, p_valid, ⟨⟨fun t => ConnectedComponents.mk (tp t), fun s t hst => ?_⟩⟩⟩
  by_contra hne
  obtain ⟨i, j, k, hij, hjk, hcase⟩ := zT_sep s t hne
  have key : ∀ u v : Fin 54, ConnectedComponents.mk (tp u) = ConnectedComponents.mk (tp v) →
      0 < side (zP i) (zP j) (zP k) (zT u) → 0 < side (zP i) (zP j) (zP k) (zT v) := by
    intro u v huv hu
    have hu' : 0 < side (p i) (p j) (p k) (tp u).1 := by
      simp only [tp, p, side_cast]
      exact_mod_cast hu
    have := same_side i j k hij hjk (tp u) (tp v) huv hu'
    simp only [tp, p, side_cast] at this
    exact_mod_cast this
  exact hcase ⟨key s t hst, key t s hst.symm⟩

theorem disproof_main : ¬ (∀ n : Nat, IsGreatest {m | attainable n m} (formula n)) := by
  intro h
  have h54 : 54 ≤ formula 5 := (h 5).2 attain
  revert h54
  decide

end A144841D

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a144841.main) := A144841D.disproof_main
