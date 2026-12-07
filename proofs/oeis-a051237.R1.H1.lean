import OMAReductions.R_oeis_a051237_R1

namespace PrimePyramidLimit
open OMA.S_oeis_a051237

theorem seq_length (k : ℕ) : (seqList k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [seq_cons, List.length_cons, ih]

theorem row_minimum {n : ℕ} {w : List ℕ} (hw : IsPyramidRow n w) :
    ∃ l, IsEarliestRow n l := by
  classical
  let rows := ((List.range n).map (· + 1)).permutations.toFinset.filter (IsPyramidRow n)
  have mem (l : List ℕ) : l ∈ rows ↔ IsPyramidRow n l := by
    simp only [rows, Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
    exact ⟨And.right,fun h => ⟨h.1,h⟩⟩
  have ne : rows.Nonempty := ⟨w,(mem w).2 hw⟩
  exact ⟨rows.min' ne,(mem _).1 (rows.min'_mem _),fun m hm => rows.min'_le _ ((mem m).2 hm)⟩

private theorem earlier (p : List ℕ) {x y : ℕ} (lt : x < y) (u v : List ℕ) :
    p ++ x :: u < p ++ y :: v := by
  induction p with
  | nil => exact List.Lex.rel lt
  | cons _ _ ih => exact List.Lex.cons ih

theorem earliest_prefix {n : ℕ} {l : List ℕ} (hl : IsEarliestRow n l) (k : ℕ) :
    ∀ t : List ℕ, IsPyramidRow n ((seqList k).reverse ++ t) →
      ∃ u : List ℕ, l = (seqList k).reverse ++ u := by
  induction k with
  | zero =>
    intro _ _
    have first := hl.1.2.1
    cases l with
    | nil => simp at first
    | cons a u =>
      have eq : a = 1 := by simpa using first
      subst a
      exact ⟨u,rfl⟩
  | succ k ih =>
    intro t hw
    let p := (seqList k).reverse
    let a := (seqList (k+1)).headD 0
    have rev : (seqList (k+1)).reverse = p ++ [a] := (congrArg List.reverse (seq_cons k)).trans List.reverse_cons
    have witness : IsPyramidRow n (p ++ a :: t) := by
      simpa only [rev,List.append_assoc,List.singleton_append] using hw
    obtain ⟨u,eq⟩ := ih (a::t) witness
    have len := (hl.1.1.trans witness.1.symm).length_eq
    cases u with
    | nil => simp [eq,p] at len
    | cons y v =>
      have hy : y ∈ l := by simp [eq]
      have py : 0 < y := by
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp (hl.1.1.mem_iff.mp hy)
        omega
      have nd : l.Nodup := hl.1.1.nodup_iff.mpr
        ((List.nodup_range).map (show Function.Injective (fun x : ℕ => x+1) by exact Nat.succ_injective))
      rw [eq] at nd
      have unused : y ∉ seqList k := by
        intro h
        exact (List.nodup_append'.mp nd).2.2 (by simpa [p] using h : y ∈ p) (by simp)
      have joint := hl.1.2.2.2
      change l.IsChain (fun a b => (a+b).Prime) at joint
      rw [eq] at joint
      have last : (seqList k).headD 0 ∈ p.getLast? := by
        rw [show p.getLast? = (seqList k).head? from List.getLast?_reverse]
        have nonempty : seqList k ≠ [] := by intro e; have := seq_length k; simp [e] at this
        cases h : seqList k with
        | nil => exact (nonempty h).elim
        | cons => simp
      have sumPrime := (List.isChain_append.mp joint).2.2 _ last y (by simp)
      have le : a ≤ y := (step_spec k).2 y py unused sumPrime
      have same : a=y := by
        by_contra h
        have hlt := earlier p (lt_of_le_of_ne le h) t v
        exact (not_lt_of_ge (hl.2 _ witness)) (by simpa only [eq] using hlt)
      refine ⟨v, ?_⟩
      simpa only [rev,List.append_assoc,List.singleton_append,same] using eq

theorem forced_position {n k : ℕ} (t : List ℕ)
    (hw : IsPyramidRow n ((seqList k).reverse ++ t)) :
    ∃ l : List ℕ, IsEarliestRow n l ∧ l[k]? = some (A055265 (k+1)) := by
  obtain ⟨l,hl⟩ := row_minimum hw
  obtain ⟨u,eq⟩ := earliest_prefix hl k t hw
  refine ⟨l,hl,?_⟩
  rw [eq,List.getElem?_append_left (by simp [seq_length]),List.getElem?_reverse' (j:=0) (by simp [seq_length])]
  change (seqList k)[0]? = some ((seqList k).headD 0)
  cases k with
  | zero => rfl
  | succ k => rw [seq_cons k]; rfl

end PrimePyramidLimit

theorem OMA.solution : OMA.R_oeis_a051237_R1.H1 := by
  intro n k t h
  exact PrimePyramidLimit.forced_position t h
