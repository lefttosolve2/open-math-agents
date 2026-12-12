import OMAReductions.R_oeis_a194435_R1_H2_R1
import Mathlib

-- Credit: @DoyeonKim3604
open OMA.S_oeis_a194435

private theorem outward {t : ℕ} {p u d : Point} (ht : 2 ≤ t)
    (hp : (|p.1| = (t:ℤ) ∧ |p.2| = (t:ℤ)/2 ∧ |u.1| = (t:ℤ)-1 ∧ u.2=p.2) ∨
      (|p.2| = (t:ℤ) ∧ |p.1| = (t:ℤ)/2 ∧ |u.2| = (t:ℤ)-1 ∧ u.1=p.1))
    (hd : d ∈ branchDirs (p.1-u.1,p.2-u.2)) :
    (t:ℤ) < |p.1 + d.1| ∨ (t:ℤ) < |p.2 + d.2| := by
  rcases hp with ⟨a,_,b,h⟩ | ⟨a,_,b,h⟩
  · rw [abs_eq_max_neg] at a b
    have nz : p.1 - u.1 ≠ 0 := by omega
    simp [branchDirs,h,nz] at hd
    rcases hd with rfl|rfl <;> left <;> dsimp <;> rw [abs_eq_max_neg] <;> omega
  · rw [abs_eq_max_neg] at a b
    simp [branchDirs,h] at hd
    rcases hd with rfl|rfl <;> right <;> dsimp <;> rw [abs_eq_max_neg] <;> omega

theorem OMA.solution : OMA.R_oeis_a194435_R1_H2_R1.H3 := by
  intro t S old ht shell age e he
  have free : e ∈ freeCandidates S := (Finset.mem_filter.mp he).1
  have raw : e ∈ rawCandidates S := (Finset.mem_filter.mp free).1
  obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp raw
  dsimp only at hv
  split at hv
  next one =>
    obtain ⟨u,hu,hd⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp hd
    have dir := List.mem_toFinset.mp hd
    have fresh := age v e ⟨one,u,hu,d,dir,eq⟩ free
    have card : neighbors S v = {u} := by
      obtain ⟨x,h⟩ := Finset.card_eq_one.mp one
      rw [h] at hu
      exact (Finset.mem_singleton.mp hu).symm ▸ h
    have out := outward ht (shell v u fresh card) dir
    subst e
    unfold mkEdge
    split <;> dsimp only <;> omega
  next => simp at hv
