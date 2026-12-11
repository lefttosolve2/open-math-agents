import OMAStatements.S_mo_479342

namespace OMA.R_mo_479342_R2

open Finset OMA.S_mo_479342

private theorem succ_sum (s : Multiset ℕ) :
    (s.map Nat.succ).sum = s.sum + s.card := by
  induction s using Multiset.induction with
  | empty => simp
  | cons x s ih => simp [ih]; omega

private theorem peel (s : Multiset ℕ) (pos : ∀ x ∈ s, 0 < x) :
    ∃ u : Multiset ℕ, (∀ x ∈ u, 0 < x) ∧ u.card ≤ s.card ∧
      s = u.map Nat.succ + Multiset.replicate (s.card-u.card) 1 := by
  induction s using Multiset.induction with
  | empty => exact ⟨0,by simp,by simp,by simp⟩
  | cons x s ih =>
    obtain ⟨u,hpos,hsize,he⟩ := ih (fun y hy => pos y (Multiset.mem_cons_of_mem hy))
    have hx := pos x (Multiset.mem_cons_self _ _)
    by_cases one : x = 1
    · subst x
      refine ⟨u,hpos,by simp; omega,?_⟩
      rw [Multiset.card_cons,show s.card+1-u.card = (s.card-u.card)+1 by omega,
        Multiset.replicate_succ, Multiset.add_cons,← he]
    · refine ⟨(x-1) ::ₘ u,?_,by simpa,?_⟩
      · intro y hy
        rcases Multiset.mem_cons.mp hy with rfl|h
        · omega
        · exact hpos y h
      · simp only [Multiset.card_cons, Nat.add_sub_add_right, Multiset.map_cons,
          Multiset.cons_add]
        rw [←he,show (x-1).succ=x by omega]

/-- Delete the first column of a diagram with k parts. Its remaining positive
rows form an arbitrary partition of a with at most k parts. -/
theorem first_column (a k : ℕ) :
    pnk (a+k) k = ((univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card ≤ k)).card := by
  classical
  symm
  unfold pnk
  let extend (p : Nat.Partition a) (h : p.parts.card ≤ k) : Nat.Partition (a+k) :=
    ⟨p.parts.map Nat.succ + Multiset.replicate (k-p.parts.card) 1, by
      intro x hx
      rcases Multiset.mem_add.mp hx with h|h
      · obtain ⟨y,_,rfl⟩ := Multiset.mem_map.mp h
        omega
      · have := Multiset.eq_of_mem_replicate h
        omega, by simp [p.parts_sum]; omega⟩
  apply card_bij (fun p hp => extend p (mem_filter.mp hp).2)
  · intro p hp
    have h := (mem_filter.mp hp).2
    simp [extend]; omega
  · intro p hp q hq eq
    apply Nat.Partition.ext
    apply Multiset.ext.mpr
    intro x
    by_cases z : x=0
    · subst x
      rw [Multiset.count_eq_zero_of_notMem (fun h => (Nat.lt_irrefl 0) (p.parts_pos h)),Multiset.count_eq_zero_of_notMem (fun h => (Nat.lt_irrefl 0) (q.parts_pos h))]
    · have he := congrArg (fun u : Nat.Partition (a+k) => u.parts.count (x+1)) eq
      have hn : x+1 ≠ 1 := by omega
      change (p.parts.map Nat.succ + Multiset.replicate (k-p.parts.card) 1).count (Nat.succ x) =
        (q.parts.map Nat.succ + Multiset.replicate (k-q.parts.card) 1).count (Nat.succ x) at he
      simp only [Multiset.count_add,Multiset.count_map_eq_count' Nat.succ _ Nat.succ_injective,
        Multiset.count_replicate,if_neg (Ne.symm hn),add_zero] at he
      exact he
  · intro q hq
    have h := (mem_filter.mp hq).2
    obtain ⟨u,pos,sz,he⟩ := peel q.parts (fun _ hx => q.parts_pos hx)
    have sum := congrArg Multiset.sum he
    simp only [q.parts_sum,Multiset.sum_add,succ_sum,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id,mul_one] at sum
    let p : Nat.Partition a := ⟨u,fun {_} hx => pos _ hx,by omega⟩
    have hpk : p.parts.card ≤ k := sz.trans h.le
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,hpk⟩,Nat.Partition.ext (by simpa [extend,p,h] using he.symm)⟩

private theorem parts_bound {a : ℕ} (p : Nat.Partition a) : p.parts.card ≤ a := by
  obtain ⟨u,_,hs,he⟩ := peel p.parts (fun _ h => p.parts_pos h)
  have e := congrArg Multiset.sum he
  simp only [p.parts_sum,Multiset.sum_add,succ_sum,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id,mul_one] at e
  omega

open Polynomial

private theorem entry (m i : ℕ) : (pPoly m).coeff i =
    if i < m then (pnk m (i+1) : ℤ) else 0 := by
  classical
  rw [pPoly,finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [sum_eq_single (i+1)]
    · simp
    · intro b hb hn
      have hb1 := (mem_Icc.mp hb).1
      exact if_neg (by omega)
    · intro hnot
      exact (hnot (mem_Icc.mpr ⟨by omega,by omega⟩)).elim
  · refine sum_eq_zero fun b hb => if_neg ?_
    obtain ⟨h1,h2⟩ := mem_Icc.mp hb
    omega

private theorem deg (m : ℕ) : (pPoly m).natDegree ≤ m-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [entry,if_neg (by omega)]

private theorem rev_entry (m a : ℕ) (hm : 0 < m) :
    ((pPoly m).reflect (m-1)).coeff a =
      (((univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a ≤ m)).card : ℤ) := by
  classical
  rw [coeff_reflect,entry]
  by_cases h : a ≤ m-1
  · rw [revAt_le h,if_pos (by omega),show m-1-a+1=m-a by omega]
    have hrow := first_column a (m-a)
    rw [show a+(m-a)=m by omega] at hrow
    rw [hrow]
    congr 2
    ext p
    simp only [mem_filter,mem_univ,true_and]
    omega
  · rw [revAt_eq_self_of_lt (by omega),if_neg (by omega)]
    suffices empty : (univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a ≤ m) = ∅ by
      simp [empty]
    apply filter_eq_empty_iff.mpr
    intro p _ hp
    have z : p.parts.card = 0 := by omega
    have empty := Multiset.card_eq_zero.mp z
    have := p.parts_sum
    rw [empty,Multiset.sum_zero] at this
    omega

private theorem layer_diff (m a : ℕ) (hm : 0 < m) :
    (((univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a ≤ m)).card : ℤ) -
      (((univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a ≤ m-1)).card : ℤ) =
      (((univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a = m)).card : ℤ) := by
  classical
  let L := (univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a ≤ m-1)
  let T := (univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a = m)
  have he : L ∪ T = (univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a ≤ m) := by
    ext p; simp [L,T]; omega
  have hd : Disjoint L T := disjoint_left.mpr (by
    intro p h1 h2
    have := (mem_filter.mp h1).2
    have := (mem_filter.mp h2).2
    omega)
  have h := card_union_of_disjoint hd
  rw [he] at h
  dsimp [L,T] at h
  omega

/-- On a sufficiently low pair of defect indices, a nonempty boundary on one
factor makes the other factor an unrestricted partition count. -/
private theorem unrestrict (m b a : ℕ) (hpar : 2*a ≤ m ∨
    ((univ : Finset (Nat.Partition b)).filter (fun p => p.parts.card+b = m)).card = 0) :
    (((univ : Finset (Nat.Partition a)).filter (fun p => p.parts.card+a ≤ m)).card : ℤ) *
      (((univ : Finset (Nat.Partition b)).filter (fun p => p.parts.card+b = m)).card : ℤ) =
    (Fintype.card (Nat.Partition a) : ℤ) *
      (((univ : Finset (Nat.Partition b)).filter (fun p => p.parts.card+b = m)).card : ℤ) := by
  classical
  rcases hpar with small|zero
  · rw [filter_true_of_mem (fun p _ => by have := parts_bound p; omega),card_univ]
  · simp [zero]

/-- Exact signed boundary formula for all upper-half coefficients. -/
theorem upper_coeff (n d : ℕ) (hn : 1 ≤ n) (hd : d ≤ 2*n) :
    (pPoly (2*n)^2-pPoly (2*n-1)*pPoly (2*n+1)).coeff (4*n-2-d) =
    (∑ x ∈ Finset.HasAntidiagonal.antidiagonal d, (Fintype.card (Nat.Partition x.1) : ℤ) *
      ((((univ : Finset (Nat.Partition x.2)).filter (fun p => p.parts.card+x.2=2*n)).card : ℤ) -
       (((univ : Finset (Nat.Partition x.2)).filter (fun p => p.parts.card+x.2=2*n+1)).card : ℤ))) := by
  classical
  let Q := fun m : ℕ => (pPoly m).reflect (m-1)
  have hm : (2*n-1)-1 + ((2*n+1)-1) = 4*n-2 := by omega
  have he : (2*n-1)+(2*n-1)=4*n-2 := by omega
  have bal : reflect (4*n-2) (pPoly (2*n)^2) = Q (2*n)*Q (2*n) := by
    rw [sq,←he]
    exact reflect_mul _ _ (deg _) (deg _)
  have mix : reflect (4*n-2) (pPoly (2*n-1)*pPoly (2*n+1)) = Q (2*n-1)*Q (2*n+1) := by
    rw [←hm]
    exact reflect_mul _ _ (deg _) (deg _)
  rw [←revAt_le (N := 4*n-2) (i := d) (by omega), ←coeff_reflect,reflect_sub,bal,mix]
  have alg : Q (2*n)*Q (2*n)-Q (2*n-1)*Q (2*n+1) =
      Q (2*n)*(Q (2*n)-Q (2*n-1)) - Q (2*n-1)*(Q (2*n+1)-Q (2*n)) := by ring
  rw [alg,coeff_sub,coeff_mul,coeff_mul,←sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  simp only [Q,coeff_sub, rev_entry _ _ (show 0<2*n by omega),
    rev_entry _ _ (show 0<2*n-1 by omega),rev_entry _ _ (show 0<2*n+1 by omega)]
  have next := layer_diff (2*n+1) x.2 (by omega)
  simp only [Nat.add_sub_cancel] at next
  rw [layer_diff _ _ (by omega),next,mul_sub]
  congr 1
  · apply unrestrict
    by_cases bound : 2*x.1 ≤ 2*n
    · exact Or.inl bound
    · right
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro p _ hp
      have := parts_bound p
      omega
  · by_cases bound : 2*x.1 ≤ 2*n-1
    · rw [filter_true_of_mem (fun p _ => by have h := parts_bound p; omega),card_univ]
    · have zero : ((univ : Finset (Nat.Partition x.2)).filter
          (fun p => p.parts.card+x.2=2*n+1)).card = 0 := by
        apply card_eq_zero.mpr
        apply filter_eq_empty_iff.mpr
        intro p _ hp
        have := parts_bound p
        omega
      simp [zero]

/-- Lower degrees which are not covered by the boundary comparison. -/
def H1 : Prop := ∀ n i : ℕ, 1 ≤ n → i < 2*n-2 →
    0 ≤ (pPoly (2*n)^2-pPoly (2*n-1)*pPoly (2*n+1)).coeff i

/-- Compare two adjacent boundaries, weighted by ordinary partition counts. -/
def H2 : Prop := ∀ n d : ℕ, 1 ≤ n → d ≤ 2*n →
    0 ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d, (Fintype.card (Nat.Partition x.1) : ℤ) *
      ((((univ : Finset (Nat.Partition x.2)).filter (fun p => p.parts.card+x.2=2*n)).card : ℤ) -
       (((univ : Finset (Nat.Partition x.2)).filter (fun p => p.parts.card+x.2=2*n+1)).card : ℤ))

theorem main : H1 → H2 → type_of% @OMA.S_mo_479342.main := by
  intro low high n hn i
  by_cases hl : i < 2*n-2
  · exact low n i hn hl
  by_cases hb : i ≤ 4*n-2
  · have h := upper_coeff n (4*n-2-i) hn (by omega)
    rw [show 4*n-2-(4*n-2-i)=i by omega] at h
    rw [h]
    exact high n _ hn (by omega)
  · rw [coeff_eq_zero_of_natDegree_lt]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
    apply max_lt
    · rw [sq]
      exact lt_of_le_of_lt natDegree_mul_le (by have := deg (2*n); omega)
    · exact lt_of_le_of_lt natDegree_mul_le (by have := deg (2*n-1); have := deg (2*n+1); omega)

end OMA.R_mo_479342_R2
