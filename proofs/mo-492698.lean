import OMAStatements.S_mo_492698
import Mathlib

namespace OMA.P492698

open OMA.S_mo_492698 Topology

theorem yz_ne (p : V) : p.1.2.1 ≠ 0 ∧ p.1.2.2 ≠ 0 := by
  have h : p.1.1 * p.1.2.1 * p.1.2.2 - 1 = 0 := p.2
  constructor
  · intro h0
    rw [h0] at h
    norm_num at h
  · intro h0
    rw [h0] at h
    norm_num at h

theorem cont_sign (c : V → ℝ) (hc : Continuous c) (hne : ∀ p, c p ≠ 0) :
    Continuous (fun p => decide (0 < c p)) := by
  rw [continuous_discrete_rng]
  intro b
  cases b
  · have e : (fun p => decide (0 < c p)) ⁻¹' {false} = {p | c p < 0} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false_iff_not, not_lt,
        Set.mem_setOf_eq]
      constructor
      · intro h
        exact lt_of_le_of_ne h (hne p)
      · intro h
        exact h.le
    rw [e]
    exact isOpen_lt hc continuous_const
  · have e : (fun p => decide (0 < c p)) ⁻¹' {true} = {p | 0 < c p} := by
      ext p
      simp
    rw [e]
    exact isOpen_lt continuous_const hc

theorem cy : Continuous (fun p : V => p.1.2.1) :=
  continuous_fst.comp (continuous_snd.comp continuous_subtype_val)

theorem cz : Continuous (fun p : V => p.1.2.2) :=
  continuous_snd.comp (continuous_snd.comp continuous_subtype_val)

noncomputable def f (p : V) : Bool × Bool := (decide (0 < p.1.2.1), decide (0 < p.1.2.2))

theorem hf : Continuous f :=
  (cont_sign _ cy (fun p => (yz_ne p).1)).prodMk (cont_sign _ cz (fun p => (yz_ne p).2))

theorem same_sign {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (h : decide (0 < u) = decide (0 < v)) :
    ∃ a : ℝ, 0 < a * u ∧ 0 < a * v := by
  by_cases hv0 : 0 < v
  · have hu0 : 0 < u := by
      simpa [hv0] using h
    exact ⟨1, by linarith, by linarith⟩
  · have hu0 : ¬ 0 < u := by
      simpa [hv0] using h
    have hv1 : v < 0 := lt_of_le_of_ne (not_lt.mp hv0) hv
    have hu1 : u < 0 := lt_of_le_of_ne (not_lt.mp hu0) hu
    exact ⟨-1, by linarith, by linarith⟩

theorem quadrant_convex (a b : ℝ) :
    Convex ℝ {w : ℝ × ℝ | 0 < a * w.1 ∧ 0 < b * w.2} := by
  intro u hu v hv s t hs ht hst
  simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hu hv ⊢
  rcases hs.lt_or_eq with hs' | hs'
  · constructor
    · nlinarith [mul_pos hs' hu.1, mul_nonneg ht hv.1.le]
    · nlinarith [mul_pos hs' hu.2, mul_nonneg ht hv.2.le]
  · subst hs'
    have ht1 : t = 1 := by linarith
    subst ht1
    constructor
    · nlinarith [hv.1]
    · nlinarith [hv.2]

theorem piece_preconnected (a b : ℝ) :
    IsPreconnected {r : V | 0 < a * r.1.2.1 ∧ 0 < b * r.1.2.2} := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  set Q := {w : ℝ × ℝ | 0 < a * w.1 ∧ 0 < b * w.2} with hQ
  let ψ : ℝ × ℝ → ℝ × ℝ × ℝ := fun w => (1 / (w.1 * w.2), w.1, w.2)
  have himg : Subtype.val '' {r : V | 0 < a * r.1.2.1 ∧ 0 < b * r.1.2.2} = ψ '' Q := by
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨(r.1.2.1, r.1.2.2), hr, ?_⟩
      have hne := yz_ne r
      have h : r.1.1 * r.1.2.1 * r.1.2.2 - 1 = 0 := r.2
      have hx : 1 / (r.1.2.1 * r.1.2.2) = r.1.1 := by
        rw [div_eq_iff (mul_ne_zero hne.1 hne.2)]
        linear_combination -h
      simp only [ψ]
      rw [hx]
    · rintro ⟨w, hw0, rfl⟩
      have hw : 0 < a * w.1 ∧ 0 < b * w.2 := hw0
      have h1 : w.1 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hw
        exact lt_irrefl 0 hw.1
      have h2 : w.2 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hw
        exact lt_irrefl 0 hw.2
      have hmem : ψ w ∈ V := by
        show 1 / (w.1 * w.2) * w.1 * w.2 - 1 = 0
        field_simp
        ring
      exact ⟨⟨ψ w, hmem⟩, hw0, rfl⟩
  rw [himg]
  apply (quadrant_convex a b).isPreconnected.image
  have hcont : ContinuousOn (fun w : ℝ × ℝ => 1 / (w.1 * w.2)) Q := by
    apply ContinuousOn.div continuousOn_const
    · exact (continuous_fst.mul continuous_snd).continuousOn
    · intro w hw0
      have hw : 0 < a * w.1 ∧ 0 < b * w.2 := hw0
      have h1 : w.1 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hw
        exact lt_irrefl 0 hw.1
      have h2 : w.2 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hw
        exact lt_irrefl 0 hw.2
      exact mul_ne_zero h1 h2
  exact hcont.prodMk (continuous_fst.continuousOn.prodMk continuous_snd.continuousOn)

theorem g_bij : Function.Bijective hf.connectedComponentsLift := by
  constructor
  · intro A B hAB
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe A
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe B
    rw [hf.connectedComponentsLift_apply_coe, hf.connectedComponentsLift_apply_coe] at hAB
    simp only [f, Prod.mk.injEq] at hAB
    obtain ⟨a, ha1, ha2⟩ := same_sign (yz_ne p).1 (yz_ne q).1 hAB.1
    obtain ⟨b, hb1, hb2⟩ := same_sign (yz_ne p).2 (yz_ne q).2 hAB.2
    rw [ConnectedComponents.coe_eq_coe']
    exact (piece_preconnected a b).subset_connectedComponent ⟨ha2, hb2⟩ ⟨ha1, hb1⟩
  · rintro ⟨b1, b2⟩
    cases b1 <;> cases b2
    · refine ⟨((⟨((1 : ℝ), (-1 : ℝ), (-1 : ℝ)), by norm_num [V]⟩ : V) :
        ConnectedComponents V), ?_⟩
      rw [hf.connectedComponentsLift_apply_coe]
      simp [f]
    · refine ⟨((⟨((-1 : ℝ), (-1 : ℝ), (1 : ℝ)), by norm_num [V]⟩ : V) :
        ConnectedComponents V), ?_⟩
      rw [hf.connectedComponentsLift_apply_coe]
      simp [f]
    · refine ⟨((⟨((-1 : ℝ), (1 : ℝ), (-1 : ℝ)), by norm_num [V]⟩ : V) :
        ConnectedComponents V), ?_⟩
      rw [hf.connectedComponentsLift_apply_coe]
      simp [f]
    · refine ⟨((⟨((1 : ℝ), (1 : ℝ), (1 : ℝ)), by norm_num [V]⟩ : V) :
        ConnectedComponents V), ?_⟩
      rw [hf.connectedComponentsLift_apply_coe]
      simp [f]

end OMA.P492698

theorem OMA.solution : type_of% @OMA.S_mo_492698.main := by
  rw [Nat.card_congr (Equiv.ofBijective _ OMA.P492698.g_bij)]
  simp
