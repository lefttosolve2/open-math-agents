import OMAStatements.S_mo_397898
import Mathlib
namespace OMA.S_mo_397898
open Polynomial
noncomputable section
private def hpoly {K : Type*} [Field K] : List K → K[X]
| [] => 1
| b :: bs => C b + X * hpoly bs
private theorem tr1 {K : Type*} [Field K] (t x w : K) :
    triple on (Pt.aff 0 0) (Pt.aff 1 t) (Pt.aff x w) ↔ w = t*x := by
  constructor
  · rintro ⟨l, h0, h1, hx⟩
    cases l with
    | graph m b =>
      simp [on] at h0 h1 hx
      simpa [← h0, h1] using hx
    | vert c => exact (zero_ne_one (h0.trans h1.symm)).elim
    | infinity => simp [on] at h0
  · intro h
    refine ⟨.graph t 0, ?_, ?_, ?_⟩ <;> simp [on, h]
private theorem tr2 {K : Type*} [Field K] (b w v : K) :
    triple on (Pt.dir 1) (Pt.aff 0 b) (Pt.aff w v) ↔ v = w+b := by
  constructor
  · rintro ⟨l, hd, h0, hw⟩
    cases l with
    | graph m c =>
      simp [on] at hd h0 hw
      simpa [← hd, ← h0] using hw
    | vert c => simp [on] at hd
    | infinity => simp [on] at h0
  · intro h
    refine ⟨.graph 1 b, ?_, ?_, ?_⟩ <;> simp [on, h]
private theorem corr {K : Type*} [Field K] (x : K) (bs : List K) (v : K) :
    steps on Pt.aff (.dir 1) 0 1 x bs v ↔ v = (hpoly bs).eval x := by
  induction bs generalizing v with
  | nil => simp [steps, hpoly]
  | cons b bs ih =>
    constructor
    · rintro ⟨t, w, ht, hmul, hadd⟩
      have ht' := (ih t).mp ht
      have hw : w = t*x := (tr1 t x w).mp hmul
      have hv : v = w+b := (tr2 b w v).mp hadd
      rw [hv, hw, ht']
      simp [hpoly]
      ring
    · intro hv
      have he : v = (hpoly bs).eval x * x + b := by
        simpa [hpoly, mul_comm, add_comm] using hv
      refine ⟨_, (hpoly bs).eval x * x, (ih _).mpr rfl, (tr1 _ _ _).mpr rfl, (tr2 _ _ _).mpr he⟩
private theorem degH {K : Type*} [Field K] (bs : List K) :
    (hpoly bs).Monic ∧ (hpoly bs).natDegree = bs.length := by
  induction bs with
  | nil => simp [hpoly]
  | cons b bs ih =>
    have hd := natDegree_X_mul ih.1.ne_zero
    have hlt : (C b).natDegree < (X * hpoly bs).natDegree := by simp [hd]
    exact ⟨(monic_X.mul ih.1).add_of_right (degree_lt_degree hlt),
      by simp [hpoly, natDegree_add_eq_right_of_natDegree_lt hlt, hd, ih.2]⟩
private theorem reprH {K : Type*} [Field K] (p : K[X]) (hp : p.Monic) : ∃ bs, hpoly bs = p := by
  by_cases h : p.natDegree = 0
  · have eq := eq_C_of_natDegree_eq_zero h
    have hv := Monic.def.mp hp
    rw [eq, leadingCoeff_C] at hv
    exact ⟨[], by rw [eq, hv]; simp [hpoly]⟩
  · have hm : p.divX.Monic := by
      change p.divX.coeff p.divX.natDegree = 1
      rw [coeff_divX, natDegree_divX_eq_natDegree_tsub_one,
        show p.natDegree - 1 + 1 = p.natDegree by omega]
      exact hp
    obtain ⟨bs, hbs⟩ := reprH p.divX hm
    exact ⟨p.coeff 0 :: bs, by simp [hpoly, hbs, add_comm]⟩
termination_by p.natDegree
decreasing_by rw [natDegree_divX_eq_natDegree_tsub_one]; omega
end
end OMA.S_mo_397898
open OMA.S_mo_397898 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_397898.main := by
  intro K inst
  constructor
  · intro ha b bs
    have hdeg : (hpoly (b :: bs)).degree ≠ 0 := by
      intro hz
      have hn : (hpoly (b :: bs)).natDegree = 0 := natDegree_eq_of_degree_eq_some hz
      rw [(degH (b :: bs)).2] at hn
      simp at hn
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (hpoly (b :: bs)) hdeg
    exact ⟨x, (corr ..).mpr hx.symm⟩
  · intro ht
    apply IsAlgClosed.of_exists_root
    intro p hp hi
    obtain ⟨bs, rfl⟩ := reprH p hp
    cases bs with
    | nil => exact (hi.not_isUnit (by simp [hpoly])).elim
    | cons b bs =>
      obtain ⟨x, hx⟩ := ht b bs
      exact ⟨x, ((corr ..).mp hx).symm⟩
