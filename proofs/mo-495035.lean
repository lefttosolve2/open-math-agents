import OMAStatements.S_mo_495035
import Mathlib

/-!
# Degree tests and the quadric construction

After the linear equations are eliminated, equality in Bézout leaves
no spare nonlinear equation. The simultaneous nonvanishing conditions
are tested on finitely many products using the Nullstellensatz. The
bidegrees for a quadric telescope by taking floor differences along the
list. Finally invert Frobenius fixed counts by induction over divisors.
-/

namespace OMA.P495035
open OMA.S_mo_495035 MvPolynomial

lemma saturation (d : List ℕ) (c : ℕ) (hd : ∀ a ∈ d, 2 ≤ a) (hl : c ≤ d.length)
    (h : d.prod ≤ (d.take c).prod) : c = d.length := by
  induction d generalizing c with
  | nil => simpa using hl
  | cons a ds ih =>
    obtain ⟨ha,hs⟩ := List.forall_mem_cons.mp hd
    cases c with
    | zero =>
      have hp : 0 < ds.prod := List.prod_pos fun b hb => by have := hs b hb; omega
      have hx := Nat.le_mul_of_pos_right a hp
      simp only [List.take_zero,List.prod_nil,List.prod_cons] at h
      omega
    | succ c =>
      simp only [List.take_succ_cons,List.prod_cons] at h
      simp only [List.length_cons] at hl ⊢
      exact congrArg Nat.succ (ih c hs (by omega)
        (Nat.le_of_mul_le_mul_left h (by omega)))

lemma radicalTest (σ ι : Type) [Finite σ] [Fintype ι] (S : Finset (MvPolynomial σ ℚ))
    (B : ι → Finset (MvPolynomial σ ℚ)) :
    (∃ x : σ → ℂ, (∀ f ∈ S, aeval x f = 0) ∧ ∀ i, ∃ f ∈ B i, aeval x f ≠ 0) ↔
      ∃ g : ι → MvPolynomial σ ℚ, (∀ i, g i ∈ B i) ∧
        (∏ i, g i) ∉ (Ideal.span (S : Set (MvPolynomial σ ℚ))).radical := by
  classical
  rw [← vanishingIdeal_zeroLocus_eq_radical (K:=ℂ),zeroLocus_span]
  constructor
  · rintro ⟨x,hx,h⟩
    choose g hg hn using h
    refine ⟨g,hg,fun he => ?_⟩
    have ho := mem_vanishingIdeal_iff.mp he x hx
    rw [map_prod] at ho
    exact (Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)) ho
  · rintro ⟨g,hg,hh⟩
    rw [mem_vanishingIdeal_iff] at hh
    push Not at hh
    obtain ⟨x,hx,h⟩ := hh
    rw [map_prod] at h
    exact ⟨x,hx,fun i => ⟨g i,hg i,Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)⟩⟩

end OMA.P495035

namespace OMA.P495035
open OMA.S_mo_495035

lemma balanced (ds : List ℕ) (hd : ∀ d ∈ ds, 0 < d) :
    (split ds).map (fun x => x.1+x.2) = ds ∧
    ((split ds).map Prod.fst).sum = ds.sum/2 ∧
    ((split ds).map Prod.snd).sum = ds.sum - ds.sum/2 ∧
    ∀ x ∈ split ds, (0 < x.1 ∧ 0 < x.2) ∨ x = (1,0) ∨ x = (0,1) := by
  induction ds with
  | nil => simp [split]
  | cons d ds ih =>
    obtain ⟨hd0,hds⟩ := List.forall_mem_cons.mp hd
    obtain ⟨hh,ha,hb,hc⟩ := ih hds
    simp only [split,List.map_cons,List.sum_cons, List.cons.injEq, hh, ha, hb,
      List.forall_mem_cons, Prod.mk.injEq]
    refine ⟨⟨?_,trivial⟩,?_,?_,?_,hc⟩ <;> omega

lemma orbitCounts (D : ℕ) (u v : List ℕ) (hu : ∀ i ∈ u, 0 < i)
    (hv : ∀ i ∈ v, 0 < i) (lu : u.sum ≤ D) (lv : v.sum ≤ D) :
    (∀ i ∈ u, i ∣ D.factorial) ∧
      ((∀ r, 1 ≤ r → r ≤ D → fixed u r = fixed v r) ↔ u.Perm v) := by
  refine ⟨fun i hi => Nat.dvd_factorial (hu i hi) ((List.le_sum_of_mem hi).trans lu),?_⟩
  constructor
  · intro h
    apply List.perm_iff_count.mpr
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      by_cases hr : 1 ≤ r ∧ r ≤ D
      · have he := h r hr.1 hr.2
        have h0 : 0 < r := hr.1
        have hrm : r ∈ r.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,h0.ne'⟩
        have hl : (∑ j ∈ r.divisors.erase r, j * u.count j) =
            ∑ j ∈ r.divisors.erase r, j * v.count j := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hj
          have hjr := Nat.le_of_dvd h0 (Nat.mem_divisors.mp hm).1
          rw [ih j (lt_of_le_of_ne hjr hne)]
        unfold fixed at he
        rw [← Finset.add_sum_erase _ _ hrm,← Finset.add_sum_erase _ (fun j => j*v.count j) hrm,hl] at he
        exact Nat.eq_of_mul_eq_mul_left h0 (Nat.add_right_cancel he)
      · have nu : r ∉ u := fun hr' => hr ⟨hu r hr',(List.le_sum_of_mem hr').trans lu⟩
        have nv : r ∉ v := fun hr' => hr ⟨hv r hr',(List.le_sum_of_mem hr').trans lv⟩
        rw [List.count_eq_zero.mpr nu, List.count_eq_zero.mpr nv]
  · intro he r _ _
    exact Finset.sum_congr rfl (fun j _ => by rw [he.count_eq])

end OMA.P495035

open OMA.S_mo_495035 OMA.P495035
theorem OMA.solution : type_of% @OMA.S_mo_495035.main := by
  refine ⟨saturation,radicalTest,?_,orbitCounts⟩
  intro ds b h he
  obtain ⟨h1,h2,h3,h4⟩ := balanced ds h
  exact ⟨h1,by omega,by omega,h4⟩
