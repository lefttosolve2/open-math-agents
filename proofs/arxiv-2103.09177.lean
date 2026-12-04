import OMAStatements.S_arxiv_2103_09177
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_09177.main := by
  intro F ι _ classes risk emp pen erm ch hbdd herm hmin hsel
  intro best
  refine ⟨?_, ?_⟩
  · intro hdev
    refine le_csInf ⟨_, ch, rfl⟩ ?_
    rintro _ ⟨r, rfl⟩
    have hk : risk (erm ch) - 2 * pen r ≤ sInf (risk '' classes r) := by
      refine le_csInf ⟨_, erm r, herm r, rfl⟩ ?_
      rintro _ ⟨f, hf, rfl⟩
      have a1 := abs_le.mp (hdev ch (erm ch) (herm ch))
      have a2 := abs_le.mp (hdev r f hf)
      have s1 := hsel r
      have s2 := hmin r f hf
      linarith [a1.1, a1.2, a2.1, a2.2]
    show risk (erm ch) - best ≤ sInf (risk '' classes r) - best + 2 * pen r
    linarith
  · intro hcm _ opt hopt hoptmin hcond
    refine le_csInf ⟨_, ch, rfl⟩ ?_
    rintro _ ⟨r, rfl⟩
    have hinf : sInf (risk '' classes r) = risk (opt r) := by
      apply IsLeast.csInf_eq
      refine ⟨⟨opt r, hopt r, rfl⟩, ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      exact hoptmin r f hf
    show risk (erm ch) - best ≤ sInf (risk '' classes r) - best + 3 * pen r
    rw [hinf]
    have hpr : 0 ≤ pen r := by
      have := (hcond r (opt r) (hopt r)).1
      linarith
    have hpc : 0 ≤ pen ch := by
      have := (hcond ch (opt ch) (hopt ch)).1
      linarith
    have s1 := hsel r
    have hm := hmin r (opt r) (hopt r)
    rcases le_total r ch with hrc | hcr
    · have ho : opt r ∈ classes ch := hcm hrc (hopt r)
      have c1 := (hcond ch (erm ch) (herm ch)).1
      have c2 := (hcond ch (opt r) ho).2
      have m1 := hmin ch (opt ch) (hopt ch)
      have m2 := hoptmin ch (erm ch) (herm ch)
      have m3 := hoptmin ch (opt r) ho
      linarith
    · have hg : erm ch ∈ classes r := hcm hcr (herm ch)
      have c := (hcond r (erm ch) hg).1
      linarith
