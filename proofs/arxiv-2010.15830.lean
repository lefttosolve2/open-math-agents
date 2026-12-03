import OMAStatements.S_arxiv_2010_15830

open MeasureTheory Filter Set Finset OMA.S_arxiv_2010_15830
open scoped ENNReal

namespace OMA.X_arxiv_2010_15830

variable {d : ℕ}

private def last {A : Finset (Site d)} (i : (↥A) × ℕ) : Set (Path d) :=
  {p | p i.2 = i.1.val ∧ (fun j => p (i.2+j)) ∈ escape A}

private theorem measurable_escape (A : Finset (Site d)) : MeasurableSet (escape A) := by
  rw [show escape A = ⋂ n : ℕ, {p : Path d | p (n+1) ∉ A} by
    ext p
    simp only [escape,Set.mem_setOf_eq,Set.mem_iInter]]
  refine MeasurableSet.iInter fun n => ?_
  exact ((A.finite_toSet.measurableSet).preimage (measurable_pi_apply (n+1))).compl

private theorem measurable_last {A : Finset (Site d)} (i : (↥A) × ℕ) :
    MeasurableSet (last i) := by
  apply MeasurableSet.inter
  · exact (measurable_pi_apply i.2) (measurableSet_singleton _)
  · exact (measurable_escape A).preimage
      (measurable_pi_lambda (fun (p : Path d) j => p (i.2+j)) fun j => measurable_pi_apply (i.2+j))

private theorem disjoint_last (A : Finset (Site d)) :
    Pairwise (fun i j => Disjoint (last (A := A) i) (last j)) := by
  intro i j h
  apply Set.disjoint_left.mpr
  intro p hi hj
  change p i.2 = i.1.val ∧ (fun j => p (i.2+j)) ∈ escape A at hi
  change p j.2 = j.1.val ∧ (fun k => p (j.2+k)) ∈ escape A at hj
  rcases lt_trichotomy i.2 j.2 with hlt | heq | hgt
  · have hh := hi.2 (j.2-i.2-1)
    have he : i.2+(j.2-i.2-1+1) = j.2 := by omega
    dsimp only at hh
    rw [he,hj.1] at hh
    exact hh j.1.property
  · apply h
    exact Prod.ext (Subtype.ext (hi.1.symm.trans ((congrArg p heq).trans hj.1))) heq
  · have hh := hj.2 (i.2-j.2-1)
    have he : j.2+(i.2-j.2-1+1) = i.2 := by omega
    dsimp only at hh
    rw [he,hi.1] at hh
    exact hh i.1.property

private theorem last_exit (X : Walk d) (A : Finset (Site d)) (x : Site d) :
    X.law x (hit A) = ∑ y ∈ A, green X x y * X.law y (escape A) := by
  classical
  have he : hit A =ᵐ[X.law x] ⋃ i : (↥A) × ℕ, last i := by
    filter_upwards [X.transient x A] with p hp
    apply propext
    constructor
    · rintro ⟨j,hj⟩
      obtain ⟨n,hn⟩ := hp
      have hjn : j ≤ n := le_of_not_gt (fun h => hn j h hj)
      let k := Nat.findGreatest (fun j => p j ∈ A) n
      have hk : p k ∈ A := Nat.findGreatest_spec (P := fun j => p j ∈ A) hjn hj
      refine mem_iUnion.mpr ⟨⟨⟨p k,hk⟩,k⟩,rfl,?_⟩
      intro b hb
      by_cases h : k+(b+1) ≤ n
      · have hkle : k+(b+1) ≤ k := Nat.le_findGreatest (P := fun j => p j ∈ A) h hb
        omega
      · exact hn _ (lt_of_not_ge h) hb
    · intro hh
      obtain ⟨i,hi⟩ := mem_iUnion.mp hh
      exact ⟨i.2,hi.1.symm ▸ i.1.property⟩
  rw [measure_congr he, measure_iUnion (disjoint_last A) measurable_last]
  have h (i : (↥A) × ℕ) : X.law x (last i) =
      X.law x (atSite i.2 i.1.val)*X.law i.1.val (escape A) :=
    X.markov x i.1.val i.2 (escape A) (measurable_escape A)
  simp_rw [h]
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_mul_right,green]
  rw [tsum_fintype]
  exact A.sum_attach (fun y => green X x y * X.law y (escape A))

private theorem cross_eq (X : Walk d) (A B : Finset (Site d)) :
    crossTerm X A B = (2*(d:ℝ≥0∞)) * ∑ x ∈ A, X.law x (escape A)*X.law x (hit B) := by
  unfold crossTerm
  simp_rw [mul_assoc, ← mul_sum, ← last_exit]

private theorem cross_comm (X : Walk d) (hg : ∀ x y, green X x y = green X y x)
    (A B : Finset (Site d)) : crossTerm X A B = crossTerm X B A := by
  unfold crossTerm
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  rw [hg x y]
  ac_rfl

end OMA.X_arxiv_2010_15830

open OMA.X_arxiv_2010_15830

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_15830.main := by
  intro d X hg hfin A A' B B' hA hB
  have hr (U V V' : Finset (Site d)) (h : V ⊆ V') : crossTerm X U V ≤ crossTerm X U V' := by
    rw [cross_eq,cross_eq]
    gcongr with x hx
    rintro p ⟨n,hn⟩
    exact ⟨n,h hn⟩
  apply ENNReal.toReal_mono
  · unfold crossTerm
    apply ENNReal.mul_ne_top (by finiteness)
    apply ENNReal.sum_ne_top.mpr
    intro x hx
    apply ENNReal.sum_ne_top.mpr
    intro y hy
    haveI := X.probability x
    haveI := X.probability y
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) (hfin _ _)) (measure_ne_top _ _)
  calc
    crossTerm X A B ≤ crossTerm X A B' := hr _ _ _ hB
    _ = crossTerm X B' A := cross_comm X hg _ _
    _ ≤ crossTerm X B' A' := hr _ _ _ hA
    _ = _ := cross_comm X hg _ _
