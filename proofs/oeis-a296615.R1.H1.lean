import OMAReductions.R_oeis_a296615_R1
/-! First-occurrence indices, positivity and the greedy comparison for A296615.
Credit: @ordinarybob. The construction chooses the least admissible integer. -/
open OMA.S_oeis_a296615
namespace OMA.CubeXorPath

private theorem admissible (l : List ℕ) :
    ∃ m : ℕ, 0  <  m ∧ m ∉ l ∧ ∃ j : ℕ, l.headD 0 ^^^ m=j^3 := by
  classical
  let f (j : ℕ) := l.headD 0 ^^^ j^3
  have inj : Function.Injective f := by
    intro a b eq
    have h := congrArg (fun m : ℕ => l.headD 0 ^^^ m) eq
    simp only [f,Nat.xor_xor_cancel_left] at h
    exact Nat.pow_left_injective (by decide : (3:ℕ)≠0) h
  obtain ⟨x,⟨j,rfl⟩,out⟩ := (Set.infinite_range_of_injective inj).exists_notMem_finset
    (insert 0 l.toFinset)
  have fresh : f j≠0 ∧ f j∉l := by simpa using out
  exact ⟨f j,Nat.pos_of_ne_zero fresh.1,fresh.2,j,Nat.xor_xor_cancel_left _ _⟩

private theorem next_spec (l : List ℕ) :
    0  <  OMA.S_oeis_a296615.next l ∧ OMA.S_oeis_a296615.next l ∉ l ∧
      ∃ j : ℕ, l.headD 0 ^^^ OMA.S_oeis_a296615.next l=j^3 := by
  exact Nat.sInf_mem (s:={m : ℕ | 0 < m ∧ m∉l ∧ ∃ j : ℕ, l.headD 0 ^^^ m=j^3}) (admissible l)

private theorem length_terms (k : ℕ) : (terms k).length=k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms,ih]

private theorem last_of_reverse (k : ℕ) : (terms k).reverse.getD k 0=(terms k).headD 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [terms,List.reverse_cons,List.getD_append_right _ _ _ _ (by simp [length_terms])]
    simp [length_terms]

theorem at_succ (k : ℕ) : a (k+1)=(terms k).headD 0 := by
  rw [a,if_neg (by omega),terms,List.reverse_cons]
  rw [List.getD_append _ _ _ _ (by simp [length_terms])]
  simpa using last_of_reverse k

theorem after (k : ℕ) : a (k+2)=OMA.S_oeis_a296615.next (terms k) := by
  rw [at_succ (k+1),terms]; rfl

private theorem history (k x : ℕ) : x∈terms k ↔ ∃ i  ≤  k, a (i+1)=x := by
  induction k with
  | zero => simp [terms,at_succ,eq_comm]
  | succ k ih =>
    rw [terms,List.mem_cons,←after,ih]
    constructor
    · rintro (eq|⟨i,hi,eq⟩)
      · exact ⟨k+1,le_rfl,eq.symm⟩
      · exact ⟨i,by omega,eq⟩
    · rintro ⟨i,hi,eq⟩
      by_cases top : i=k+1
      · subst i; exact Or.inl eq.symm
      · exact Or.inr ⟨i,by omega,eq⟩

theorem positive (i : ℕ) : 0 < a (i+1) := by
  cases i with
  | zero => rw [at_succ]; decide
  | succ i => rw [after]; exact (next_spec _).1

theorem earlier_ne {i j : ℕ} (lt : i < j) : a (i+1)≠a (j+1) := by
  obtain ⟨h,rfl⟩ : ∃ h, j=h+1 := ⟨j-1,by omega⟩
  intro eq
  have old := (history h (a (i+1))).mpr ⟨i,by omega,rfl⟩
  rw [after] at eq; rw [eq] at old
  exact (next_spec _).2.1 old

theorem greedy {i m : ℕ} (hm : 1 ≤ m) (outside : m∉Set.range a)
    (cube : ∃ j : ℕ, a (i+1) ^^^ m=j^3) : a (i+2) ≤ m := by
  have unseen : m∉terms i := by
    intro mem
    obtain ⟨j,_,eq⟩ := (history i m).mp mem
    exact outside ⟨j+1,eq⟩
  rw [at_succ] at cube
  rw [after]
  exact Nat.sInf_le (s:={v : ℕ | 0 < v ∧ v∉terms i ∧ ∃ j : ℕ, (terms i).headD 0 ^^^ v=j^3})
    ⟨hm,unseen,cube⟩
end OMA.CubeXorPath

theorem OMA.solution : OMA.R_oeis_a296615_R1.H1 := by
  refine ⟨?_,?_,?_⟩
  · intro n hn
    change 1 ≤ n at hn
    obtain ⟨i,rfl⟩ : ∃ i, n=i+1 := ⟨n-1,by omega⟩
    exact OMA.CubeXorPath.positive i
  · intro u hu v hv eq
    change 1 ≤ u at hu
    change 1 ≤ v at hv
    obtain ⟨i,rfl⟩ : ∃ i, u=i+1 := ⟨u-1,by omega⟩
    obtain ⟨j,rfl⟩ : ∃ j, v=j+1 := ⟨v-1,by omega⟩
    rcases lt_trichotomy i j with lo|same|hi
    · exact (OMA.CubeXorPath.earlier_ne lo eq).elim
    · rw [same]
    · exact (OMA.CubeXorPath.earlier_ne hi eq.symm).elim
  · intro n m hn hm miss cube
    obtain ⟨i,rfl⟩ : ∃ i, n=i+1 := ⟨n-1,by omega⟩
    exact OMA.CubeXorPath.greedy hm miss cube
