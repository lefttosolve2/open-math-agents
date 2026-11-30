import OMAStatements.S_mo_512461

namespace OMA.S_mo_512461

open Polynomial
open Filter Set

lemma exists_badCriticalPoint_of_neg {p : ℝ[X]}
    (hp0 : 0 ≤ p.eval 0) (hlc : 0 ≤ p.leadingCoeff)
    {x : ℝ} (hx : 0 ≤ x) (hpx : p.eval x < 0) :
    ∃ c : ℝ, c ∈ badCriticalPoints p := by
  have hxne : x ≠ 0 := by
    intro hx0
    subst x
    exact not_lt_of_ge hp0 hpx
  have hxpos : 0 < x := lt_of_le_of_ne hx hxne.symm
  have hdegpos : 0 < p.degree := by
    by_contra hnotpos
    have hdegle : p.degree ≤ 0 := le_of_not_gt hnotpos
    have hpC : p = C (p.coeff 0) := eq_C_of_degree_le_zero hdegle
    have hxeq : p.eval x = p.eval 0 := by
      rw [hpC]
      simp
    rw [hxeq] at hpx
    exact not_lt_of_ge hp0 hpx
  obtain ⟨z, hz⟩ := Filter.Eventually.exists_forall_of_atTop <|
    (p.tendsto_atTop_of_leadingCoeff_nonneg hdegpos hlc).eventually_gt_atTop 0
  let B : ℝ := max x z
  have hxB : x ≤ B := le_max_left x z
  have hzB : z ≤ B := le_max_right x z
  have hpB : 0 < p.eval B := hz B hzB
  have h0B : 0 ≤ B := le_trans hx hxB
  have hxmem : x ∈ Icc 0 B := ⟨hx, hxB⟩
  obtain ⟨c, hcmem, hcmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h0B) p.continuous.continuousOn
  have hpcneg : p.eval c < 0 := lt_of_le_of_lt (isMinOn_iff.mp hcmin x hxmem) hpx
  have hc0le : 0 ≤ c := hcmem.1
  have hcne0 : c ≠ 0 := by
    intro hc0
    subst c
    exact not_lt_of_ge hp0 hpcneg
  have hcpos : 0 < c := lt_of_le_of_ne hc0le hcne0.symm
  have hcBle : c ≤ B := hcmem.2
  have hcneB : c ≠ B := by
    intro hcB
    subst c
    exact not_lt_of_ge hpB.le hpcneg
  have hcltB : c < B := lt_of_le_of_ne hcBle hcneB
  have hloc : IsLocalMin (fun y => p.eval y) c :=
    hcmin.isLocalMin (Icc_mem_nhds hcpos hcltB)
  have hderfun : deriv (fun y => p.eval y) c = 0 := hloc.deriv_eq_zero
  have hderval : p.derivative.eval c = 0 := by
    rw [← p.deriv]
    exact hderfun
  have hnatdegpos : 0 < p.natDegree := natDegree_pos_iff_degree_pos.mpr hdegpos
  have hdne : p.derivative ≠ 0 := by
    rw [Polynomial.derivative_ne_zero]
    exact ne_of_gt hnatdegpos
  have hrootmem : c ∈ p.derivative.roots := by
    rw [Polynomial.mem_roots hdne]
    exact hderval
  have hmemrootsfin : c ∈ p.derivative.roots.toFinset := Multiset.mem_toFinset.mpr hrootmem
  refine ⟨c, ?_⟩
  unfold badCriticalPoints
  simp [hmemrootsfin, hcpos, hpcneg]

lemma nonneg_iff_endpoint_and_no_bad (p : ℝ[X]) :
    (∀ x : ℝ, 0 ≤ x → 0 ≤ p.eval x) ↔
      (0 ≤ p.eval 0 ∧ 0 ≤ p.leadingCoeff) ∧ (badCriticalPoints p).card = 0 := by
  constructor
  · intro hnn
    have hp0 : 0 ≤ p.eval 0 := hnn 0 le_rfl
    have hlc : 0 ≤ p.leadingCoeff := by
      by_cases hdeg : p.degree ≤ 0
      · have hpC : p = C (p.coeff 0) := eq_C_of_degree_le_zero hdeg
        have hv : 0 ≤ p.eval 1 := hnn 1 zero_le_one
        rw [hpC, eval_C] at hv
        rw [hpC, leadingCoeff_C]
        exact hv
      · have hdegpos : 0 < p.degree := not_le.mp hdeg
        by_contra hnot
        have hle : p.leadingCoeff ≤ 0 := le_of_not_ge hnot
        have ht : Tendsto (fun y => p.eval y) atTop atBot :=
          p.tendsto_atBot_of_leadingCoeff_nonpos hdegpos hle
        obtain ⟨z, hz⟩ := (Filter.tendsto_atTop_atBot.mp ht) (-1)
        let y : ℝ := max 1 z
        have hz_y : z ≤ y := le_max_right 1 z
        have hy0 : 0 ≤ y := le_trans zero_le_one (le_max_left 1 z)
        have hyminus : p.eval y ≤ -1 := hz y hz_y
        have hyneg : p.eval y < 0 := lt_of_le_of_lt hyminus (by norm_num)
        exact not_lt_of_ge (hnn y hy0) hyneg
    have hbad : (badCriticalPoints p).card = 0 := by
      rw [Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      change c ∈ p.derivative.roots.toFinset.filter (fun x => 0 < x ∧ p.eval x < 0) at hc
      rw [Finset.mem_filter] at hc
      exact not_lt_of_ge (hnn c hc.2.1.le) hc.2.2
    exact ⟨⟨hp0, hlc⟩, hbad⟩
  · intro hcond x hx
    by_contra hnotge
    have hneg : p.eval x < 0 := lt_of_not_ge hnotge
    obtain ⟨c, hc⟩ :=
      exists_badCriticalPoint_of_neg hcond.1.1 hcond.1.2 hx hneg
    have hempty : badCriticalPoints p = ∅ := Finset.card_eq_zero.mp hcond.2
    rw [hempty] at hc
    exact Finset.notMem_empty c hc

end OMA.S_mo_512461

open Polynomial
open Filter Set
open OMA.S_mo_512461

theorem OMA.solution : type_of% @OMA.S_mo_512461.main := by
  intro n
  classical
  have hset : {p : ℝ[X] | p ∈ family n ∧ ∀ x : ℝ, 0 ≤ x → 0 ≤ p.eval x} =
      ↑((family n).filter fun p => ∀ x : ℝ, 0 ≤ x → 0 ≤ p.eval x) :=
    (Finset.coe_filter _ _).symm
  rw [hset, Set.ncard_coe_finset]
  have hfiltereq :
      (family n).filter (fun p => ∀ x : ℝ, 0 ≤ x → 0 ≤ p.eval x)
        = (endpointCandidates n).filter (fun p => (badCriticalPoints p).card = 0) := by
    unfold endpointCandidates
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro p hp
    exact nonneg_iff_endpoint_and_no_bad p
  rw [hfiltereq, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro p hp
  rw [zero_pow_eq]
