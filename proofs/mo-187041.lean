import OMAStatements.S_mo_187041
import Mathlib

/-! Use the dense linear functional suggested in the original MathOverflow
discussion. Its strict upper level sets are unions of translates of any other
level set. Translation adds an element of its countable image to the threshold.
Density distinguishes the level sets, so a threshold outside the image suffices. -/

theorem OMA.solution : type_of% @OMA.S_mo_187041.main := by
  let v (p : ℤ × ℤ) : ℝ := p.1 * Real.sqrt 2 + p.2
  let A (s : ℝ) := {p | s < v p}
  have dense (s u : ℝ) (h : s < u) : ∃ q, s < v q ∧ v q < u := by
    obtain ⟨x,hx,hxs,hxu⟩ := ((dense_addSubgroupClosure_pair_iff (a := Real.sqrt 2) (b := 1)).2
      (by simpa using irrational_sqrt_two)).exists_between h
    obtain ⟨i,j,rfl⟩ := AddSubgroup.mem_closure_pair.mp hx
    exact ⟨(i,j),by simpa [v] using hxs,by simpa [v] using hxu⟩
  have tr (t : ℤ × ℤ) (s : ℝ) : (fun b => t+b) '' A s = A (v t + s) := by
    ext x
    constructor
    · rintro ⟨b,hb,rfl⟩
      change s < v b at hb
      change v t + s < v (t+b)
      simp [v,add_mul] at *
      linarith
    · intro hx
      refine ⟨x-t,?_,by abel⟩
      change v t+s < v x at hx
      change s < v (x-t)
      simp [v,sub_mul] at *
      linarith
  have cover (s u : ℝ) : ∃ X : Set (ℤ × ℤ), A s = ⋃ t ∈ X, (fun b => t+b) '' A u := by
    refine ⟨A (s-u),?_⟩
    ext x
    simp only [tr,Set.mem_iUnion,exists_prop]
    change s < v x ↔ ∃ t, s-u < v t ∧ v t+u < v x
    constructor
    · intro hx
      obtain ⟨t,ht,hx'⟩ := dense (s-u) (v x-u) (by linarith)
      exact ⟨t,ht,by linarith⟩
    · rintro ⟨t,h₁,h₂⟩
      linarith
  have strict : StrictAnti A := by
    intro s u h
    obtain ⟨q,hs,hu⟩ := dense s u h
    exact Set.ssubset_iff_of_subset (fun _ hx => h.trans hx) |>.2 ⟨q,hs,hu.not_gt⟩
  obtain ⟨s,hs⟩ := Classical.not_forall.mp (not_surjective_countable_uncountable v)
  refine ⟨A s,A 0,cover s 0,cover 0 s,fun t ht => hs ⟨t,?_⟩⟩
  rw [tr,add_zero] at ht
  exact (strict.injective ht).symm
