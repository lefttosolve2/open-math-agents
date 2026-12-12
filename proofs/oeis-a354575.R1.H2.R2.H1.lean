import OMAReductions.R_oeis_a354575_R1_H2_R2

-- Credit: @sunidhiashtekar
namespace GreedyOmissionProof
open OMA.S_oeis_a354575
open OMA.R_oeis_a354575_R1_H2_R2

/-- Count each distinct term x>m for which m is coprime to x and the actual
next term also exceeds m. -/
noncomputable def heads (m N : ℕ) : Finset ℕ :=
  ((Finset.range N).filter fun i =>
    m < a (i+1) ∧ m.Coprime (a (i+1)) ∧ m < a (i+2)).image fun i => a (i+1)

/-- A negative difference d could have blocked the choice of m from head
m-d only when that head is coprime to m. -/
noncomputable def drops (m N : ℕ) : Finset ℤ :=
  (diffs (terms N)).toFinset.filter fun d => d < 0 ∧ m.Coprime ((m:ℤ)-d).toNat

private theorem past {x : ℕ} (N : ℕ) (h : x ∈ terms N) :
    ∃ i ≤ N, a (i+1) = x := by
  induction N with
  | zero =>
    have eq : x = 1 := by simpa [terms] using h
    exact ⟨0,le_rfl,eq.symm⟩
  | succ N ih =>
    rw [terms,List.mem_cons] at h
    rcases h with h|h
    · exact ⟨N+1,le_rfl,by simpa [a,terms] using h.symm⟩
    · obtain ⟨i,hi,he⟩ := ih h
      exact ⟨i,by omega,he⟩

private theorem persist (N : ℕ) {d : ℤ} (h : d ∈ diffs (terms N)) :
    d ∈ diffs (terms (N+1)) := by
  rw [terms]
  cases eq : terms N with
  | nil => simp [eq,diffs] at h
  | cons x xs =>
    rw [eq] at h
    exact List.mem_cons_of_mem _ h

private theorem persist_to {i n : ℕ} {d : ℤ} (hi : i ≤ n)
    (h : d ∈ diffs (terms i)) : d ∈ diffs (terms n) := by
  induction n, hi using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact persist n ih

theorem omission_bound {m N : ℕ} (hm : 0 < m)
    (missing : ∀ i < N, a (i+1) ≠ m) : (heads m N).card ≤ (drops m N).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun x : ℕ => (m:ℤ) - x)
  · intro x hx
    obtain ⟨i,mem,ex⟩ := Finset.mem_image.mp hx
    obtain ⟨ri,hx',cop,hn⟩ := Finset.mem_filter.mp mem
    have hi := Finset.mem_range.mp ri
    rw [ex] at hx' cop
    have hh : a (i+1) = (terms i).headD 0 := by simp [a]
    have hnext : a (i+2) = OMA.S_oeis_a354575.next (terms i) := by simp [a,terms]
    have fresh : (m:ℤ)-x ∈ diffs (terms i) := by
      by_contra no
      have unused : m ∉ terms i := by
        intro mem
        obtain ⟨j,hj,eq⟩ := past i mem
        exact missing j (by omega) eq
      have eh : (terms i).headD 0 = x := hh.symm.trans ex
      have possible : OMA.S_oeis_a354575.next (terms i) ≤ m :=
        Nat.sInf_le ⟨hm,unused,by rwa [eh],by rwa [eh]⟩
      omega
    have all := persist_to (Nat.le_of_lt hi) fresh
    apply Finset.mem_filter.mpr
    refine ⟨List.mem_toFinset.mpr all,?_,?_⟩
    · change (m:ℤ) - (x:ℤ) < 0
      omega
    · simpa using cop
  · intro x _ y _ eq
    change (m:ℤ)-(x:ℤ) = (m:ℤ)-(y:ℤ) at eq
    omega

end GreedyOmissionProof

theorem OMA.solution : OMA.R_oeis_a354575_R1_H2_R2.H1 :=
  fun _ _ hm hn => GreedyOmissionProof.omission_bound hm hn
