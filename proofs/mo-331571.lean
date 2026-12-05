import OMAStatements.S_mo_331571
import Mathlib
open OMA.S_mo_331571 Set
open scoped BigOperators
private def projx {ι : Type} (x : X (Option ι)) : X ι := fun i => x (some i)
private def embedx {ι : Type} (x : X ι) : X (Option ι) := fun i => i.elim 0 x
private noncomputable def eu {ι : Type} (u : X ι → ℝ) (x : X (Option ι)) := Real.exp (x none) * u (projx x)
private noncomputable def liftU {ι : Type} (u : X ι → ℝ) (x : X (Option ι)) := 1 + eu u x
private def liftA {ι : Type} (a : X ι → ι → ι → ℝ) (x : X (Option ι)) : Option ι → Option ι → ℝ
  | none, none => 1
  | some i, some j => a (projx x) i j
  | _, _ => 0
private def liftB {ι : Type} (b : X ι → ι → ℝ) (c : X ι → ℝ) (x : X (Option ι)) : Option ι → ℝ
  | none => c (projx x) - 1
  | some i => b (projx x) i
private theorem du {ι : Type} [DecidableEq ι] (u : X ι → ℝ) (i : Option ι) : D i (liftU u) = D i (eu u) := by
  funext x
  exact deriv_const_add 1
private theorem ds {ι : Type} [DecidableEq ι] (u : X ι → ℝ) (i : ι) : D (some i) (eu u) = eu (D i u) := by
  funext x
  have hs (s : ℝ) : projx (x + s • Pi.single (some i) 1) = projx x + s • Pi.single i 1 := by
    ext j
    simp [projx,Pi.single_apply]
  simp only [D,eu,hs,Pi.add_apply,Pi.smul_apply,Pi.single_apply]
  have hne : (none : Option ι) ≠ some i := by simp
  simp only [hne, if_false, smul_zero, add_zero, deriv_const_mul_field]
private theorem dn {ι : Type} [DecidableEq ι] (u : X ι → ℝ) : D none (eu u) = eu u := by
  funext x
  have hs (s : ℝ) : projx (x + s • Pi.single none 1) = projx x := by
    ext j
    simp [projx]
  simp only [D,eu,hs,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one,deriv_mul_const_field]
  rw [show deriv (fun s : ℝ => Real.exp (x none + s)) 0 = Real.exp (x none) by simpa using (((hasDerivAt_id (0:ℝ)).const_add (x none)).exp.deriv)]
private theorem useEmbed {ι : Type} (u : X ι → ℝ) (x : X ι) : liftU u (embedx x) = 1 + u x := by
  change 1 + Real.exp 0 * u x = _
  simp

theorem OMA.solution : type_of% @OMA.S_mo_331571.main := by
  intro h ι _ _ _ Ω ho hc a b c u ha hac hbc hcc hsign hu hL p hp hm hmax
  rcases hm.eq_or_lt with hz | hpos
  · let W := projx ⁻¹' Ω
    have cb : Continuous (projx (ι := ι)) := continuous_pi fun i => continuous_apply (some i)
    have wo : IsOpen W := ho.preimage cb
    have wc : IsConnected W := by
      let g : X ι × ℝ → X (Option ι) := fun q i => i.elim q.2 q.1
      have cg : Continuous g := continuous_pi fun i => by cases i with
        | none => exact continuous_snd
        | some i => exact (continuous_apply i).comp continuous_fst
      have he : W = g '' (Ω ×ˢ (univ : Set ℝ)) := by
        ext x
        constructor
        · intro hx
          exact ⟨(projx x,x none), ⟨hx,mem_univ _⟩, funext fun i => by cases i <;> rfl⟩
        · rintro ⟨q,hq,rfl⟩
          exact hq.1
      rw [he]
      exact (hc.prod isConnected_univ).image g cg.continuousOn
    obtain ⟨k,hk,hqa⟩ := ha
    have qa : ∃ K : ℝ, 0 < K ∧ ∀ x ∈ W, ∀ ξ : X (Option ι), K * (∑ i, (ξ i)^2) ≤ ∑ i, ∑ j, liftA a x i j * ξ i * ξ j := by
      refine ⟨min 1 k, lt_min zero_lt_one hk, ?_⟩
      intro x hx ξ
      have hh := hqa (projx x) hx (projx ξ)
      have hs : 0 ≤ ∑ i, (projx ξ i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      simp [Fintype.sum_option, liftA, mul_add, ← sq]
      exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)) ((mul_le_mul_of_nonneg_right (min_le_right _ _) hs).trans hh)
    have reg : ContDiffOn ℝ 2 (liftU u) W := by
      apply contDiffOn_const.add
      apply ContDiffOn.mul
      · fun_prop
      · exact hu.comp (contDiffOn_pi.mpr fun i => (contDiff_apply ℝ ℝ (some i)).contDiffOn) (fun _ hx => hx)
    have op : ∀ x ∈ W, 0 ≤ L (liftA a) (liftB b c) (fun _ => 0) (liftU u) x := by
      intro x hx
      have hh := mul_nonneg (Real.exp_pos (x none)).le (hL (projx x) hx)
      unfold L at *
      simp only [mul_add, Finset.mul_sum] at hh
      simp [Fintype.sum_option, liftA, liftB,du,dn,ds,eu]
      simp only [mul_left_comm, mul_assoc, mul_comm] at hh ⊢
      linarith only [hh]
    have res := h (Option ι) W wo wc (liftA a) (liftB b c) (fun _ => 0) (liftU u) qa (fun i j => by cases i <;> cases j <;> first | exact continuousOn_const | exact (hac _ _).comp cb.continuousOn (fun _ hx => hx)) (fun i => by cases i with
      | none => exact (hcc.comp cb.continuousOn (fun _ hx => hx)).sub continuousOn_const
      | some i => exact (hbc i).comp cb.continuousOn (fun _ hx => hx)) continuousOn_const (by simp) reg op (embedx p) (show p ∈ Ω from hp) (by rw [useEmbed,← hz]; norm_num) (by
        intro y hy
        have hy' := hmax (projx y) hy
        rw [← hz] at hy'
        rw [useEmbed, ← hz, add_zero]
        exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (y none)).le hy'))
    intro y hy
    have rr := res (embedx y) (show y ∈ Ω from hy)
    simpa only [useEmbed,add_right_inj] using rr
  · exact h ι Ω ho hc a b c u ha hac hbc hcc hsign hu hL p hp hpos hmax
