import OMAStatements.S_oeis_a194443

-- Credit: @DoyeonKim3604
-- Source: https://oeis.org/A194443
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a194433.R1.H1.R1.lean
-- Sources for the dyadic shells and corner projection: A194433.R1.H2 desk
-- note 2398323 and A194697 desk note 2399589. The Pascal front and the
-- delayed squares suffice. The corner condition follows from the two axis
-- families at offset zero, independently of the square shell for A194433.

namespace OMA.R_oeis_a194443_R2
open OMA.S_oeis_a194443 Finset

private lemma digit (n i : ℕ) :
    Nat.choose n i % 2 =
      Nat.choose (n%2) (i%2) * Nat.choose (n/2) (i/2) % 2 := by
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)

private lemma split (n m : ℕ) :
    (∑ i ∈ range (2*m), Nat.choose n i % 2) =
    (1 + n%2) * ∑ i ∈ range m, Nat.choose (n/2) i % 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, sum_range_succ, sum_range_succ, ih, sum_range_succ,
        mul_add, digit n (2*m), digit n (2*m+1)]
    rw [show (2*m)%2 = 0 by omega,show (2*m+1)%2 = 1 by omega,
        show 2*m/2 = m by omega,show (2*m+1)/2 = m by omega]
    rcases (show n%2=0 ∨ n%2=1 by omega) with e|e <;>
      (rw [e]; norm_num; try omega)

private lemma full (k : ℕ) :
    (∑ i ∈ range (2^k), Nat.choose (2^k-1) i % 2) = 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : 0 < (2:ℕ)^k := by positivity
    rw [pow_succ', split, show (2*2^k-1)%2 = 1 by omega,
      show (2*2^k-1)/2 = 2^k-1 by omega, ih]

private lemma almost (k j : ℕ) (hj : j ≤ 3) :
    (∑ i ∈ range (2^(k+2)), Nat.choose (2^(k+2)-1-j) i % 2) =
      (if j = 0 then 4 else if j = 3 then 1 else 2) * 2^k := by
  have h : 0 < (2:ℕ)^k := by positivity
  rw [pow_succ', pow_succ', split, split,
    show (2 * (2 * 2 ^ k) - 1 - j) / 2 / 2 = 2^k - 1 by omega, full]
  interval_cases j <;>
    first | rw [show (2 * (2 * 2 ^ k) - 1 - 0)%2 = 1 by omega,
                 show (2 * (2 * 2 ^ k) - 1 - 0)/2%2 = 1 by omega]
          | rw [show (2 * (2 * 2 ^ k) - 1 - 1)%2 = 0 by omega,
                 show (2 * (2 * 2 ^ k) - 1 - 1)/2%2 = 1 by omega]
          | rw [show (2 * (2 * 2 ^ k) - 1 - 2)%2 = 1 by omega,
                 show (2 * (2 * 2 ^ k) - 1 - 2)/2%2 = 0 by omega]
          | rw [show (2 * (2 * 2 ^ k) - 1 - 3)%2 = 0 by omega,
                 show (2 * (2 * 2 ^ k) - 1 - 3)/2%2 = 0 by omega]
  all_goals norm_num <;> omega

private lemma born (n : ℕ) (hn : 2 ≤ n) : a n = (addedEdges (structureAt (n-1))).card := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  rw [hm, add_comm]
  rfl

private lemma recenter (x y : ℤ) : Function.Injective (fun e : Edge =>
      ((e.1.1 - x, e.1.2 - y),(e.2.1 - x, e.2.2 - y))) := by
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨u,v⟩,⟨w,z⟩⟩
  simp

private lemma side (k : ℕ) : Function.Injective (fun v : Fin (2^(k+1)-1) × Fin 4 =>
      let x : ℤ := 2^(k+3) + 4*(v.1.val:ℤ) - 1
      let y : ℤ := 2^(k+4) - 4*(v.1.val:ℤ) - 9
      if v.2 = 0 then ((x,y),(x,y+1)) else if v.2 = 1 then ((x,y),(x+1,y))
      else if v.2 = 2 then ((x,y+1),(x+1,y+1)) else ((x+1,y),(x+1,y+1))) := by
  rintro ⟨i,b⟩ ⟨j,c⟩
  fin_cases b <;> fin_cases c <;> simp [Fin.ext_iff] <;> intros <;> omega

private lemma card_both {α : Type} (B : Finset α) (p : α → Prop) [DecidablePred p] :
    B.card = (B.filter p).card + (B.filter fun e => ¬p e).card :=
  (card_filter_add_card_filter_not p).symm

/-- Front segment count with the central overlaps restored, and the two axis families at offset zero. -/
def H1 : Prop :=
  (∀ k j : ℕ, j ≤ 6 →
    let n := 2^(k+4)-j
    let l := n+n/2-1
    ((addedEdges (structureAt (n-1))).filter (fun e : Edge => e.1.1 + e.1.2 = (l : ℤ) ∨ e.2.1 + e.2.2 = (l : ℤ))).card +
      (if j = 1 then 2^(k+2)-1 else 0) =
        2 * ∑ i ∈ range (2^(k+3)), Nat.choose (2^(k+3)-1-j/2) i % 2) ∧
  (∀ k : ℕ,
    let n : ℕ := 2^(k+4)
    let l := n+n/2-1
    let m : ℕ := 2^(k+3)
    let P (i : ℕ) : Point := ((m:ℤ)+i,(n:ℤ)-1-i)
    ((addedEdges (structureAt (n-1))).filter (fun e : Edge =>
        e.1.1 + e.1.2 = (l : ℤ) ∨ e.2.1 + e.2.2 = (l : ℤ))) =
      (range m).image (fun i => (P i,P i+(1,0))) ∪
      (range m).image (fun i => (P i,P i+(0,1))))

/-- Off-front births are exactly the four sides of each delayed square. -/
def H2 : Prop :=
  ∀ k j : ℕ, j ≤ 6 →
    let n := 2^(k+4)-j
    let l := n+n/2-1
    ((addedEdges (structureAt (n-1))).filter (fun e : Edge =>
        ¬(e.1.1 + e.1.2 = (l : ℤ) ∨ e.2.1 + e.2.2 = (l : ℤ)))) =
      if j = 4 then univ.image (fun v : Fin (2^(k+1)-1) × Fin 4 =>
      let x : ℤ := 2^(k+3) + 4*(v.1.val:ℤ) - 1
      let y : ℤ := 2^(k+4) - 4*(v.1.val:ℤ) - 9
      if v.2 = 0 then ((x,y),(x,y+1)) else if v.2 = 1 then ((x,y),(x+1,y))
      else if v.2 = 2 then ((x,y+1),(x+1,y+1)) else ((x+1,y),(x+1,y+1))) else ∅

lemma freshOfFree {A S : Finset Edge} (st : S = A ∪ addedEdges A)
    (clear : addedEdges A = freeCandidates A) {p : Point}
    (one : (neighbors S p).card = 1) (nz : p ≠ (0,0))
    (right : p.1 ≤ 2*p.2) (left : p.2 ≤ 2*p.1)
    {u : Point} (near : u ∈ neighbors S p)
    {d : Point} (turn : d ∈ branchDirs (p.1-u.1,p.2-u.2))
    (offer : mkEdge p (p.1+d.1,p.2+d.2) ∈ freeCandidates S) :
    p ∉ vertices A := by
  intro was
  have sub : A ⊆ S := by rw [st]; exact subset_union_left
  have ns : neighbors A p ⊆ neighbors S p := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    obtain ⟨h1,h2⟩ := mem_filter.mp he
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨sub h1,h2⟩,rfl⟩
  have nonempty : (neighbors A p).Nonempty := by
    obtain ⟨e,he,h⟩ := mem_biUnion.mp was
    have touch : e.1=p ∨ e.2=p := by simp at h; tauto
    exact ⟨_,mem_image.mpr ⟨e,mem_filter.mpr ⟨he,touch⟩,rfl⟩⟩
  have same : neighbors A p = neighbors S p :=
    eq_of_subset_of_card_le ns (one ▸ card_pos.mpr nonempty)
  have old : mkEdge p (p.1+d.1,p.2+d.2) ∈ freeCandidates A := by
    refine mem_filter.mpr ⟨?_,fun h => (mem_filter.mp offer).2.1 (sub h),?_⟩
    · apply mem_biUnion.mpr
      refine ⟨p,was,?_⟩
      rw [same,if_pos ⟨one,nz,right,left⟩]
      exact mem_biUnion.mpr ⟨u,near,mem_image.mpr ⟨d,List.mem_toFinset.mpr turn,rfl⟩⟩
    · rintro ⟨diag,h⟩
      exact (mem_filter.mp offer).2.2 ⟨diag,sub h⟩
  apply (mem_filter.mp offer).2.1
  rw [st,clear]
  exact mem_union_right _ old

private lemma order (p u : Point) :
    mkEdge p u = (p,u) ∨ mkEdge p u = (u,p) := by
  unfold mkEdge
  split <;> simp

private lemma vertex {S : Finset Edge} {e : Edge} {p : Point} (h : e ∈ S)
    (atp : p=e.1 ∨ p=e.2) : p ∈ vertices S :=
  mem_biUnion.mpr ⟨e,h,by simpa only [mem_insert,mem_singleton] using atp⟩

private lemma nearM {S : Finset Edge} {p u : Point} (h : u ∈ neighbors S p) :
    ∃ e ∈ S, e=(p,u) ∨ e=(u,p) := by
  obtain ⟨⟨a,b⟩,inc,rfl⟩ := mem_image.mp h
  obtain ⟨h,ab⟩ := mem_filter.mp inc
  refine ⟨(a,b),h,?_⟩
  dsimp only at ab ⊢
  rcases ab with rfl|rfl <;> split <;> simp_all

private lemma orient {S : Finset Edge} {p u : Point} (h : mkEdge p u ∈ S) :
    u ∈ neighbors S p := by
  rcases order p u with eq|eq <;> rw [eq] at h
  · exact mem_image.mpr ⟨_,mem_filter.mpr ⟨h,by simp⟩,by simp⟩
  · exact mem_image.mpr ⟨_,mem_filter.mpr ⟨h,by simp⟩,by dsimp only; split <;> first | rfl | exact Eq.symm (by assumption)⟩

lemma witnessed {S : Finset Edge} {p u : Point} (h : u ∈ neighbors S p) :
    p ∈ vertices S := by
  obtain ⟨e,he,eq⟩ := nearM h
  apply vertex he
  rcases eq with rfl|rfl <;> simp

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16000 in
private lemma basic : (∀ m : ℕ, addedEdges (structureAt m) = freeCandidates (structureAt m)) ∧
    (∀ k : ℕ,
    let x : ℤ := 2^(k+4)
    let y : ℤ := 2^(k+3)
    let S := structureAt (2^(k+4))
    let A := structureAt (2^(k+4)-1)
    (∀ p ∈ vertices S, p.1 ≤ x ∧ p.2 ≤ x ∧ p.1+p.2 ≤ x+y) ∧
    neighbors S (x,y) = {(x-1,y)} ∧
    neighbors S (y,x) = {(y,x-1)} ∧
    addedEdges A = freeCandidates A) ∧
    ((∀ k : ℕ,
            let x : ℤ := 2^(k+4)
            let S := structureAt (2^(k+4))
            let D := structureAt (2^(k+4)-1)
            ∀ p ∈ vertices S, p ∉ vertices D → (neighbors S p).card = 1 →
              p ≠ (0,0) → p.1 ≤ 2*p.2 → p.2 ≤ 2*p.1 →
              p.1 = x ∨ p.2 = x) → (∀ k : ℕ,
    let h : ℤ := 2^(k+3)
    let S := structureAt (2^(k+4))
    (2*h-2,h+2) ∈ vertices S ∧ (h+2,2*h-2) ∈ vertices S)) := by
  let hist (m : ℕ) := structureAt (m+1)
  let level (m : ℕ) : ℤ := m + 2 + (m:ℤ)/2
  let bound (m : ℕ) (p : Point) : Prop :=
    p.1 ≤ (m:ℤ)+1 ∧ p.2 ≤ (m:ℤ)+1 ∧ p.1+p.2 ≤ level m
  let color (m : ℕ) (p : Point) : Prop := (p.1+p.2)%2 = level m % 2
  let directed (m : ℕ) (p u : Point) : Prop :=
    let a := p.1-u.1
    let b := p.2-u.2
    (-1:ℤ) ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 ∧
    (a ≠ 0 ∨ b ≠ 0) ∧
    ((m:ℤ)%2 = 0 → a ≠ 0 ∧ b ≠ 0) ∧ ((m:ℤ)%2 = 1 → a = 0 ∨ b = 0)

  let Inv (m : ℕ) : Prop :=
    (∀ p ∈ vertices (hist m), bound m p) ∧
    (∀ p, p ∉ vertices (structureAt m) → p ≠ (0,0) →
      ∀ u ∈ neighbors (hist m) p, directed m p u ∧ color m p) ∧
    addedEdges (structureAt m) = freeCandidates (structureAt m)
  have goodTurn {m : ℕ} {p u d : Point} (lim : bound m p)
      (lit : directed m p u ∧ color m p)
      (hd : d ∈ branchDirs (p.1-u.1,p.2-u.2)) :
      bound (m+1) (p.1+d.1,p.2+d.2) ∧ directed (m+1) (p.1+d.1,p.2+d.2) p ∧
        color (m+1) (p.1+d.1,p.2+d.2) := by
    unfold branchDirs at hd
    split_ifs at hd <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hd <;>
      rcases hd with rfl|rfl <;> dsimp [bound,directed,color,level] at lim lit ⊢ <;> omega

  have proposed {m : ℕ} (ih : Inv m) {e : Edge} (h : e ∈ freeCandidates (hist m)) :
      ∃ p q : Point, p ∈ vertices (hist m) ∧ color m p ∧ e=mkEdge p q ∧
        bound (m+1) q ∧ directed (m+1) q p ∧ color (m+1) q := by
    obtain ⟨p,hp,fan⟩ := mem_biUnion.mp (mem_filter.mp h).1
    dsimp only at fan
    split at fan
    next src =>
      obtain ⟨u,hu,direct⟩ := mem_biUnion.mp fan
      obtain ⟨d,hd,rfl⟩ := mem_image.mp direct
      have dir := List.mem_toFinset.mp hd
      have absent : p ∉ vertices (structureAt m) := by
        cases m with
        | zero => simp [structureAt, vertices]
        | succ m =>
          exact freshOfFree rfl ih.2.2 src.1 src.2.1 src.2.2.1 src.2.2.2 hu dir h
      have on := ih.2.1 p absent src.2.1 u hu
      exact ⟨p,_,hp,on.2,rfl,goodTurn (ih.1 p hp) on dir⟩
    next => simp at fan

  have diagTag {m : ℕ} (ih : Inv m) {e : Edge}
      (h : e ∈ freeCandidates (hist m)) (diag : isDiag e = true) :
      (e.1.1+e.1.2)%2 = level (m+1)%2 ∧
      (e.1.1+e.2.2)%2 ≠ level (m+1)%2 ∧ (e.2.1+e.1.2)%2 ≠ level (m+1)%2 := by
    obtain ⟨p,q,_,_,rfl,_,dir,c⟩ := proposed ih h
    rcases order p q with h|h <;> rw [h] at diag ⊢ <;> simp [isDiag] at diag <;>
      dsimp [directed,color] at dir c ⊢ <;> omega

  have noCross {m : ℕ} (ih : Inv m) :
      addedEdges (hist m) = freeCandidates (hist m) := by
    apply filter_true_of_mem
    intro e he
    rintro ⟨diag,opp⟩
    have c := diagTag ih he diag
    have d : isDiag (oppDiag e) = true := by
      unfold oppDiag mkEdge
      split <;> simp [isDiag] at diag ⊢ <;> omega
    have alt := (diagTag ih opp d).1
    unfold oppDiag mkEdge at alt
    split at alt
    · exact c.2.1 alt
    · exact c.2.2 alt

  have seedInv : Inv 0 := by
    refine ⟨?_,?_,?_⟩
    · intro p hp
      simp [hist,structureAt,seed,mkEdge,ptLe,vertices] at hp
      rcases hp with rfl|rfl <;> unfold bound <;> decide +kernel
    · intro p _ nz u hu
      obtain ⟨e,he,h⟩ := nearM hu
      simp [hist,structureAt,seed,mkEdge,ptLe] at he
      rw [he] at h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (nz rfl).elim
      · unfold directed color
        decide +kernel
    · decide +kernel

  have nextInv {m : ℕ} (ih : Inv m) : Inv (m+1) := by
    have st : hist (m+1) = hist m ∪ freeCandidates (hist m) := by
      rw [← noCross ih]
      rfl
    refine ⟨?_,?_,?_⟩
    · intro v hv
      obtain ⟨e,he,hv⟩ := mem_biUnion.mp hv
      rw [st,mem_union] at he
      simp only [mem_insert,mem_singleton] at hv
      have lift (h : v ∈ vertices (hist m)) : bound (m+1) v := by
        have g := ih.1 v h
        dsimp [bound,level] at g ⊢
        omega
      rcases he with he|he
      · exact lift (vertex he hv)
      · obtain ⟨p,q,hp,_,rfl,hq,_⟩ := proposed ih he
        have d : v=p ∨ v=q := by
          rcases order p q with f|f <;> rw [f] at hv <;> dsimp only at hv <;> first | exact hv | exact hv.symm
        rcases d with rfl|rfl
        · exact lift hp
        · exact hq
    · intro v absent _ u hu
      obtain ⟨e,he,h⟩ := nearM hu
      rw [st,mem_union] at he
      rcases he with he|he
      · apply (absent (vertex he ?_)).elim
        rcases h with rfl|rfl <;> simp
      · obtain ⟨p,q,hp,_,rfl,_,hq⟩ := proposed ih he
        have vp : v ≠ p := by rintro rfl; exact absent hp
        have g : v=q ∧ u=p := by
          rcases order p q with f|f <;> rw [f] at h <;> simp only [Prod.mk.injEq] at h <;>
            rcases h with h|h <;> first | exact ⟨h.1.symm,h.2.symm⟩ | exact ⟨h.2.symm,h.1.symm⟩ | exact (vp h.1.symm).elim | exact (vp h.2.symm).elim
        rw [g.1,g.2]
        exact hq
    · exact noCross ih

  have invariant (m : ℕ) : Inv m := by
    induction m with
    | zero => exact seedInv
    | succ _ h => exact nextInv h

  let peak (m : ℕ) : Point := ((m:ℤ)+1,(m:ℤ)/2+1)
  let back (m : ℕ) : Point := ((m:ℤ),((m:ℤ)-1)/2+1)

  have fromOutside {m : ℕ} {v u : Point}
      (out : (m:ℤ)+1 < v.1 ∨ (m:ℤ)+1 < v.2) (near : u ∈ neighbors (hist (m+1)) v) :
      bound m u ∧ directed (m+1) v u := by
    have ih := invariant m
    have absent : v ∉ vertices (hist m) := by
      intro h
      have g := ih.1 v h
      unfold bound at g
      omega
    obtain ⟨e,he,h⟩ := nearM near
    have st : hist (m+1) = hist m ∪ freeCandidates (hist m) := by
      rw [← noCross ih]; rfl
    rw [st,mem_union] at he
    rcases he with he|he
    · apply (absent (vertex he ?_)).elim
      rcases h with rfl|rfl <;> simp
    · obtain ⟨p,q,hp,_,rfl,_,hq,_⟩ := proposed ih he
      have vp : v ≠ p := by rintro rfl; exact absent hp
      have g : v=q ∧ u=p := by
        rcases order p q with f|f <;> rw [f] at h <;> simp only [Prod.mk.injEq] at h <;>
          rcases h with h|h <;> first | exact ⟨h.1.symm,h.2.symm⟩ | exact ⟨h.2.symm,h.1.symm⟩ | exact (vp h.1.symm).elim | exact (vp h.2.symm).elim
      rw [g.1,g.2]
      exact ⟨ih.1 _ hp,hq⟩

  have outward {m : ℕ} {p q u : Point}
      (leaf : neighbors (hist m) p = {u}) (nz : p ≠ (0,0))
      (right : p.1 ≤ 2*p.2) (left : p.2 ≤ 2*p.1)
      (turn : (q.1-p.1,q.2-p.2) ∈ branchDirs (p.1-u.1,p.2-u.2))
      (out : (m:ℤ)+1 < q.1 ∨ (m:ℤ)+1 < q.2) :
      p ∈ neighbors (hist (m+1)) q := by
    have ih := invariant m
    have hp : p ∈ vertices (hist m) := by
      obtain ⟨e,he,h⟩ := nearM (show u ∈ neighbors (hist m) p by rw [leaf];simp)
      apply vertex he
      rcases h with rfl|rfl <;> simp
    have limit (e : Edge) (hin : e ∈ hist m) :
        e.1.1 ≤ (m:ℤ)+1 ∧ e.1.2 ≤ (m:ℤ)+1 ∧ e.2.1 ≤ (m:ℤ)+1 ∧ e.2.2 ≤ (m:ℤ)+1 := by
      have a := ih.1 _ (vertex hin (Or.inl rfl))
      have b := ih.1 _ (vertex hin (Or.inr rfl))
      exact ⟨a.1,a.2.1,b.1,b.2.1⟩
    have good : mkEdge p q ∈ freeCandidates (hist m) := by
      refine mem_filter.mpr ⟨?_,?_,?_⟩
      · apply mem_biUnion.mpr
        refine ⟨p,hp,?_⟩
        dsimp only
        rw [if_pos ⟨by rw [leaf]; simp,nz,right,left⟩]
        refine mem_biUnion.mpr ⟨u,by rw [leaf];simp,?_⟩
        exact mem_image.mpr ⟨_,List.mem_toFinset.mpr turn,by simp⟩
      · intro h
        have lim := limit _ h
        rcases order p q with f|f <;> rw [f] at lim <;> dsimp only at lim <;> omega
      · rintro ⟨_,h⟩
        have lim := limit _ h
        unfold oppDiag at lim
        rcases order p q with f|f <;> rw [f] at lim <;> unfold mkEdge at lim <;>
          split at lim <;> dsimp only at lim <;> omega
    have added : mkEdge p q ∈ hist (m+1) := by
      change mkEdge p q ∈ hist m ∪ addedEdges (hist m)
      rw [noCross ih]
      exact mem_union_right _ good
    rcases order p q with f|f <;> rw [f] at added
    · exact mem_image.mpr ⟨_, mem_filter.mpr ⟨added,by simp⟩,by dsimp only; split <;> first | rfl | exact Eq.symm (by assumption)⟩
    · exact mem_image.mpr ⟨_, mem_filter.mpr ⟨added,by simp⟩,by simp⟩

  have peaks (m : ℕ) :
      neighbors (hist m) (peak m) = {back m} ∧
      neighbors (hist m) (peak m).swap = {(back m).swap} := by
    induction m with
    | zero => decide +kernel
    | succ m ih =>
      have backeq : back (m+1) = peak m := by
        apply Prod.ext <;> dsimp [back,peak]
        omega
      have a : peak m ∈ neighbors (hist (m+1)) (peak (m+1)) := by
        apply outward ih.1
        · simp only [peak,ne_eq,Prod.mk.injEq]; omega
        · dsimp [peak]; omega
        · dsimp [peak]; omega
        · dsimp [peak,back,branchDirs]
          split_ifs <;> simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] <;> omega
        · dsimp [peak]; omega
      have b : (peak m).swap ∈ neighbors (hist (m+1)) (peak (m+1)).swap := by
        apply outward ih.2
        · simp only [peak,Prod.swap_prod_mk,ne_eq,Prod.mk.injEq]; omega
        · dsimp [peak]; omega
        · dsimp [peak]; omega
        · dsimp [peak,back,branchDirs]
          split_ifs <;> simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] <;> omega
        · dsimp [peak]; omega
      rw [backeq]
      constructor
      · ext u
        rw [mem_singleton]
        constructor
        · intro hu
          have h := fromOutside (m:=m) (by dsimp [peak];omega) hu
          apply Prod.ext <;> dsimp [peak,bound,directed,level] at h ⊢ <;> omega
        · rintro rfl;exact a
      · ext u
        rw [mem_singleton]
        constructor
        · intro hu
          have h := fromOutside (m:=m) (by dsimp [peak];omega) hu
          apply Prod.ext <;> dsimp [peak,bound,directed,level] at h ⊢ <;> omega
        · rintro rfl;exact b

  /- No two unblocked candidates ever cross at the same time. -/
  have clearEveryStage (m : ℕ) :
      addedEdges (structureAt m) = freeCandidates (structureAt m) :=
    (invariant m).2.2

  /- Actual bounds at every even stage. These include endpoints outside the
  branching wedge, and explicitly name the two neighbors of the extreme tips. -/
  have evenGeometry (h : ℕ) (pos : 0 < h) :
      let x : ℤ := 2*(h:ℤ)
      let y : ℤ := h
      let S := structureAt (2*h)
      (∀ p ∈ vertices S, p.1 ≤ x ∧ p.2 ≤ x ∧ p.1+p.2 ≤ x+y) ∧
      neighbors S (x,y) = {(x-1,y)} ∧
      neighbors S (y,x) = {(y,x-1)} := by
    let m := 2*h-1
    have tm : 2*h=m+1 := by dsimp [m]; omega
    have eq : structureAt (2*h) = hist m := congrArg _ tm
    have endp : peak m = (2*(h:ℤ),(h:ℤ)) := by
      apply Prod.ext <;> dsimp [peak,m] <;> omega
    have pred : back m = (2*(h:ℤ)-1,(h:ℤ)) := by
      apply Prod.ext <;> dsimp [back,m] <;> omega
    have edges := peaks m
    rw [endp,pred] at edges
    dsimp only
    rw [eq]
    refine ⟨?_,edges⟩
    intro p hp
    have extent := (invariant m).1 _ hp
    dsimp [bound,level,m] at extent
    omega

  /- The direct dyadic geometry needed by both corner charts. -/
  have dyadicGeometry (k : ℕ) :
      let x : ℤ := 2^(k+4)
      let y : ℤ := 2^(k+3)
      let S := structureAt (2^(k+4))
      let A := structureAt (2^(k+4)-1)
      (∀ p ∈ vertices S, p.1 ≤ x ∧ p.2 ≤ x ∧ p.1+p.2 ≤ x+y) ∧
      neighbors S (x,y) = {(x-1,y)} ∧
      neighbors S (y,x) = {(y,x-1)} ∧
      addedEdges A = freeCandidates A := by
    have geom := evenGeometry (2^(k+3)) (by positivity)
    dsimp only at geom ⊢
    push_cast at geom
    rw [← pow_succ' (2:ℕ) (k+3),← pow_succ' (2:ℤ) (k+3)] at geom
    exact ⟨geom.1,geom.2.1,geom.2.2,clearEveryStage _⟩

  -- A fresh interior front vertex cannot have just one parent: the second
  -- parent is forced, and its other axial branch supplies the old blocker.
  have interior : (∀ k : ℕ,
            let x : ℤ := 2^(k+4)
            let S := structureAt (2^(k+4))
            let D := structureAt (2^(k+4)-1)
            ∀ p ∈ vertices S, p ∉ vertices D → (neighbors S p).card = 1 →
              p ≠ (0,0) → p.1 ≤ 2*p.2 → p.2 ≤ 2*p.1 →
              p.1 = x ∨ p.2 = x) → (∀ k : ℕ,
    let h : ℤ := 2^(k+3)
    let S := structureAt (2^(k+4))
    (2*h-2,h+2) ∈ vertices S ∧ (h+2,2*h-2) ∈ vertices S) := by
    intro wall k
    let h : ℤ := 2^(k+3)
    let m : ℕ := 2^(k+4)-2
    have big : 8 ≤ h := by
      have g : (2:ℤ)^3 ≤ (2:ℤ)^(k+3) := pow_le_pow_right₀ (by decide) (by omega)
      norm_num at g
      exact g
    have clock : (m:ℤ) = 2*h-2 := by
      have low : 2 ≤ (2:ℕ)^(k+4) := Nat.le_self_pow (by omega) 2
      dsimp [m,h]
      rw [Nat.cast_sub low]
      push_cast
      rw [pow_succ' (2:ℤ) (k+3)]
    have fine : 2^(k+4) = m+1+1 := by
      have low : 2 ≤ (2:ℕ)^(k+4) := Nat.le_self_pow (by omega) 2
      dsimp [m];omega
    have lim {p : Point} (hp : p ∈ vertices (hist m)) : p.1+p.2 ≤ 3*h-1 := by
      have b := (invariant m).1 p hp
      dsimp [bound,level] at b
      omega
    have absnt {p : Point} (tot : p.1+p.2=3*h) : p ∉ vertices (hist m) :=
      fun hv => by have := lim hv; omega
    have st : hist (m+1) = hist m ∪ freeCandidates (hist m) := by
      rw [← noCross (invariant m)]; rfl
    have fire {p q u : Point} (leaf : neighbors (hist m) p = {u})
        (r : p.1 ≤ 2*p.2) (l : p.2 ≤ 2*p.1) (tot : p.1+p.2=3*h-1)
        (dir : p.1-u.1=1 ∧ p.2-u.2=1)
        (axis : q=(p.1+1,p.2) ∨ q=(p.1,p.2+1)) :
        p ∈ neighbors (hist (m+1)) q := by
      have hu : u ∈ neighbors (hist m) p := by rw [leaf]; simp
      have nz : p ≠ (0,0) := by intro e; rw [e] at tot; dsimp at tot; omega
      have ht : (q.1-p.1,q.2-p.2) ∈ branchDirs (p.1-u.1,p.2-u.2) := by
        rw [dir.1,dir.2]
        rcases axis with rfl|rfl <;> simp [branchDirs]
      have high : q.1+q.2=3*h := by rcases axis with rfl|rfl <;> dsimp <;> omega
      have good : mkEdge p q ∈ freeCandidates (hist m) := by
        refine mem_filter.mpr ⟨?_,?_,?_⟩
        · apply mem_biUnion.mpr
          refine ⟨p,witnessed hu,?_⟩
          dsimp only
          rw [if_pos ⟨by rw [leaf]; simp,nz,r,l⟩]
          exact mem_biUnion.mpr ⟨u,hu,mem_image.mpr ⟨_,List.mem_toFinset.mpr ht,by simp⟩⟩
        · intro told
          apply absnt high
          apply vertex told
          rcases order p q with e|e <;> simp [e]
        · rintro ⟨dia,_⟩
          rcases order p q with e|e <;> rw [e] at dia <;>
            rcases axis with rfl|rfl <;> simp [isDiag] at dia
      have a : mkEdge p q ∈ hist (m+1) := st.symm ▸ mem_union_right _ good
      rcases order p q with f|f <;> rw [f] at a
      · exact mem_image.mpr ⟨_, mem_filter.mpr ⟨a,by simp⟩,by dsimp only; split <;> first | rfl | exact Eq.symm (by assumption)⟩
      · exact mem_image.mpr ⟨_, mem_filter.mpr ⟨a,by simp⟩,by simp⟩
    have origin {w p : Point} (top : w.1+w.2=3*h) (hn : p ∈ neighbors (hist (m+1)) w) :
        (w=(p.1+1,p.2) ∨ w=(p.1,p.2+1)) ∧
        (∀ q : Point, q=(p.1+1,p.2) ∨ q=(p.1,p.2+1) → q ∈ vertices (hist (m+1))) := by
      obtain ⟨e,he,eq⟩ := nearM hn
      rw [st,mem_union] at he
      rcases he with he|he
      · apply (absnt top (vertex he ?_)).elim
        rcases eq with rfl|rfl <;> simp
      obtain ⟨v,z,hv,_,f,_,stepv,_⟩ := proposed (invariant m) he
      have vn : w ≠ v := by intro ev; apply absnt top; rwa [ev]
      have ident : w=z ∧ p=v := by
        rcases order v z with o|o <;> rw [o] at f <;> rw [f] at eq <;>
          simp only [Prod.mk.injEq] at eq <;> rcases eq with g|g <;>
          first | exact ⟨g.1.symm,g.2.symm⟩ | exact ⟨g.2.symm,g.1.symm⟩ | exact (vn g.1.symm).elim | exact (vn g.2.symm).elim
      rw [← ident.1,← ident.2] at stepv
      rw [← ident.2] at hv
      have lower := lim hv
      dsimp [directed] at stepv
      have tot : p.1+p.2=3*h-1 := by omega
      have axis : w=(p.1+1,p.2) ∨ w=(p.1,p.2+1) := by
        simp only [Prod.ext_iff]; omega
      refine ⟨axis,?_⟩
      obtain ⟨b,hb,fan⟩ := mem_biUnion.mp (mem_filter.mp he).1
      dsimp only at fan
      split at fan
      next src =>
        obtain ⟨u,hu,dirs⟩ := mem_biUnion.mp fan
        obtain ⟨d,_,gen⟩ := mem_image.mp dirs
        have bw : b ≠ w := by intro eqb;apply absnt top; rwa [← eqb]
        have bp : b=p := by
          rcases order b (b.1+d.1,b.2+d.2) with ord|ord <;> rw [ord] at gen <;>
            rw [← gen] at eq <;> simp only [Prod.mk.injEq] at eq <;>
            rcases eq with g|g <;> first | exact g.1 | exact g.2 | exact (bw g.1).elim | exact (bw g.2).elim
        subst b
        obtain ⟨a,ha⟩ := card_eq_one.mp src.1
        rw [ha,mem_singleton] at hu
        subst a
        have lit : u ∈ neighbors (hist m) p := by rw [ha];simp
        let i := m-1
        have mt : m=i+1 := by dsimp [i];omega
        have oldlim {b : Point} (hb : b ∈ vertices (hist i)) : b.1+b.2 ≤ 3*h-3 := by
          have a := (invariant i).1 _ hb
          dsimp [bound,level] at a
          omega
        have np : p ∉ vertices (hist i) := by intro hp; have := oldlim hp;omega
        obtain ⟨g,hg,ge⟩ := nearM lit
        rw [mt,show hist (i+1) = hist i ∪ freeCandidates (hist i) by
          rw [← noCross (invariant i)];rfl,mem_union] at hg
        rcases hg with hg|hg
        · apply (np (vertex hg ?_)).elim
          rcases ge with rfl|rfl <;> simp
        obtain ⟨b,c,hb,_,s,_,dc,_⟩ := proposed (invariant i) hg
        have diff : p ≠ b := by intro ev;apply np;rwa [ev]
        have rr : p=c ∧ u=b := by
          rcases order b c with o|o <;> rw [o] at s <;> rw [s] at ge <;>
            simp only [Prod.mk.injEq] at ge <;> rcases ge with v|v <;>
            first | exact ⟨v.1.symm,v.2.symm⟩ | exact ⟨v.2.symm,v.1.symm⟩ | exact (diff v.1.symm).elim | exact (diff v.2.symm).elim
        have bd := oldlim hb
        rw [← rr.1,← rr.2] at dc
        rw [← rr.2] at bd
        dsimp [directed] at dc
        have dir : p.1-u.1=1 ∧ p.2-u.2=1 := by omega
        intro q way
        exact witnessed (fire ha src.2.2.1 src.2.2.2 tot dir way)
      next => simp at fan
    have hit {w v : Point} (top : w.1+w.2=3*h) (right : w.1 ≤ 2*w.2) (left : w.2 ≤ 2*w.1)
        (inside : w.1 < 2*h ∧ w.2 < 2*h) (hv : v ∈ neighbors (hist (m+1)) w) :
        ∃ p ∈ neighbors (hist (m+1)) w, p ≠ v := by
      by_contra! han
      have eq : neighbors (hist (m+1)) w = {v} := by
        ext z
        rw [mem_singleton]
        exact ⟨han z,fun hz => hz.symm ▸ hv⟩
      have sh := wall k
      dsimp only at sh
      rw [fine,Nat.add_sub_cancel,pow_succ' (2:ℤ) (k+3)] at sh
      have zero : w ≠ (0,0) := by intro e;rw [e] at top;dsimp at top;omega
      have unit : (neighbors (hist (m+1)) w).card=1 := by rw [eq];simp
      have edge : w.1=2*h ∨ w.2=2*h := sh w (witnessed hv) (absnt top) unit zero right left
      omega
    dsimp only
    rw [fine]
    change (2*h-2,h+2) ∈ vertices (hist (m+1)) ∧ (h+2,2*h-2) ∈ vertices (hist (m+1))
    constructor
    · let w : Point := (2*h-1,h+1)
      have a : peak m ∈ neighbors (hist (m+1)) w := by
        apply fire (peaks m).1 <;> simp only [w,peak,back,Prod.swap_prod_mk,Prod.mk.injEq] <;> omega
      obtain ⟨p,hp,diff⟩ := hit (by dsimp [w];omega) (by dsimp [w];omega) (by dsimp [w];omega) (by dsimp [w];omega) a
      obtain ⟨axis,shots⟩ := origin (by dsimp [w];omega) hp
      have spec : p=(2*h-2,h+1) := by
        simp only [w,peak,ne_eq,Prod.ext_iff,Prod.mk.injEq] at axis diff
        apply Prod.ext <;> dsimp only <;> omega
      apply shots
      right; rw [spec]; apply Prod.ext <;> dsimp only <;> omega
    · let w : Point := (h+1,2*h-1)
      have a : (peak m).swap ∈ neighbors (hist (m+1)) w := by
        apply fire (peaks m).2 <;> simp only [w,peak,back,Prod.swap_prod_mk,Prod.mk.injEq] <;> omega
      obtain ⟨p,hp,diff⟩ := hit (by dsimp [w];omega) (by dsimp [w];omega) (by dsimp [w];omega) (by dsimp [w];omega) a
      obtain ⟨axis,shots⟩ := origin (by dsimp [w];omega) hp
      have spec : p=(h+1,2*h-2) := by
        simp only [w,peak,ne_eq,Prod.swap_prod_mk,Prod.ext_iff,Prod.mk.injEq] at axis diff
        apply Prod.ext <;> dsimp only <;> omega
      apply shots
      left; rw [spec]; apply Prod.ext <;> dsimp only <;> omega

  exact ⟨clearEveryStage,dyadicGeometry,interior⟩

/-- The hypothesis concerns emitters with a free forward direction.
It deliberately allows other old degree-one vertices to be stalled. -/
lemma corners (S : Finset Edge) (x y : ℤ) (sep : 4 ≤ y) (aspect : x = 2*y)
    (bounds : ∀ p ∈ vertices S, p.1 ≤ x ∧ p.2 ≤ x ∧ p.1+p.2 ≤ x+y)
    (east : neighbors S (x,y) = {(x-1,y)})
    (north : neighbors S (y,x) = {(y,x-1)})
    (shell : ∀ p ∈ vertices S, (neighbors S p).card = 1 → p ≠ (0,0) →
      p.1 ≤ 2*p.2 → p.2 ≤ 2*p.1 →
      ∀ u ∈ neighbors S p, ∀ d ∈ branchDirs (p.1-u.1, p.2-u.2),
        mkEdge p (p.1+d.1,p.2+d.2) ∈ freeCandidates S → p.1 = x ∨ p.2 = x) :
    freeCandidates S = {((y-1,x+1),(y,x)), ((y,x),(y+1,x+1)),
              ((x,y),(x+1,y-1)), ((x,y),(x+1,y+1))} := by
  let fan := fun p : Point =>
    if (neighbors S p).card = 1 ∧ p ≠ (0, 0) ∧ p.1 ≤ 2*p.2 ∧ p.2 ≤ 2*p.1 then
      (neighbors S p).biUnion fun u =>
        (branchDirs (p.1-u.1,p.2-u.2)).toFinset.image fun d =>
          mkEdge p (p.1+d.1,p.2+d.2)
    else ∅
  have edgeBound (e : Edge) (he : e ∈ S) :
      e.1.1 ≤ x ∧ e.1.2 ≤ x ∧ e.2.1 ≤ x ∧ e.2.2 ≤ x := by
    have hp := bounds e.1 (mem_biUnion.mpr ⟨e,he, by simp⟩)
    have hq := bounds e.2 (mem_biUnion.mpr ⟨e,he, by simp⟩)
    exact ⟨hp.1,hp.2.1,hq.1,hq.2.1⟩
  have hasVertex (p q : Point) (h : neighbors S p = {q}) : p ∈ vertices S := by
    have hb : q ∈ neighbors S p := by rw [h]; simp
    obtain ⟨e,he,_⟩ := mem_image.mp hb
    obtain ⟨ins,atp⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨e,ins,by simp; tauto⟩
  have hxy : y ≤ 2*x := by omega
  have hy : y ≠ 0 := by omega
  have hx : x ≠ 0 := by omega
  have h2 : x ≤ 2*y := aspect.le
  have ef (e : Edge) : e ∈ fan (x,y) ↔
      e = ((x,y),(x+1,y-1)) ∨ e = ((x,y),(x+1,y+1)) := by
    simp [fan,east,hx,hy,hxy,h2,branchDirs,mkEdge,ptLe,sub_eq_add_neg]
    tauto
  have nf (e : Edge) : e ∈ fan (y,x) ↔
      e = ((y-1,x+1),(y,x)) ∨ e = ((y,x),(y+1,x+1)) := by
    simp [fan,north,hx,hy,hxy,h2,branchDirs,mkEdge,ptLe,sub_eq_add_neg]
    tauto
  have outside {e : Edge} (raw : e ∈ (vertices S).biUnion fan)
      (far : x < e.1.1 ∨ x < e.1.2 ∨ x < e.2.1 ∨ x < e.2.2) :
      e ∈ freeCandidates S := by
    refine mem_filter.mpr ⟨raw,?_,?_⟩
    · intro h
      have := edgeBound e h
      omega
    · rintro ⟨_,h⟩
      have hg := edgeBound _ h
      unfold oppDiag mkEdge at hg
      split at hg <;> dsimp only at hg <;> omega
  ext e
  constructor
  · intro he
    have raw : e ∈ (vertices S).biUnion fan := (mem_filter.mp he).1
    obtain ⟨p,hp,offer⟩ := mem_biUnion.mp raw
    have sub : p.1=x ∨ p.2=x := by
      unfold fan at offer
      split at offer
      next eligible =>
        obtain ⟨u,hu,h⟩ := mem_biUnion.mp offer
        obtain ⟨d,hd,rfl⟩ := mem_image.mp h
        exact shell p hp eligible.1 eligible.2.1 eligible.2.2.1 eligible.2.2.2
          u hu d (List.mem_toFinset.mp hd) he
      next => simp at offer
    have casesp : p=(x,y) ∨ p=(y,x) := by
      have lim := bounds p hp
      unfold fan at offer
      split at offer
      next eligible =>
        simp only [Prod.ext_iff]
        omega
      next => simp at offer
    simp only [mem_insert,mem_singleton]
    rcases casesp with rfl|rfl
    · exact Or.inr (Or.inr ((ef _).mp offer))
    · rcases (nf _).mp offer with a|b
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
  · intro h
    simp only [mem_insert,mem_singleton] at h
    apply outside
    · rcases h with a|b|c|d
      · exact mem_biUnion.mpr ⟨_,hasVertex _ _ north,(nf e).mpr (Or.inl a)⟩
      · exact mem_biUnion.mpr ⟨_,hasVertex _ _ north,(nf e).mpr (Or.inr b)⟩
      · exact mem_biUnion.mpr ⟨_,hasVertex _ _ east,(ef e).mpr (Or.inl c)⟩
      · exact mem_biUnion.mpr ⟨_,hasVertex _ _ east,(ef e).mpr (Or.inr d)⟩
    · rcases h with rfl|rfl|rfl|rfl <;> dsimp only <;> omega

lemma big (k : ℕ) : 8 ≤ (2:ℤ)^(k+3) := by
  have w : (2:ℤ)^3 ≤ (2:ℤ)^(k+3) := pow_le_pow_right₀ (by decide) (by omega)
  norm_num at w
  exact w

lemma stage (k i : ℕ) :
    structureAt (2^(k+4)+(i+1)) = structureAt (2^(k+4)+i) ∪
      addedEdges (structureAt (2^(k+4)+i)) := by
  have w : 0 < (2:ℕ)^(k+4) := by positivity
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show 2^(k+4)+i≠0 by omega)
  rw [← Nat.add_assoc,hm]
  rfl

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
lemma cornerEvolution : (∀ k : ℕ,
            let x : ℤ := 2^(k+4)
            let S := structureAt (2^(k+4))
            let D := structureAt (2^(k+4)-1)
            ∀ p ∈ vertices S, p ∉ vertices D → (neighbors S p).card = 1 →
              p ≠ (0,0) → p.1 ≤ 2*p.2 → p.2 ≤ 2*p.1 →
              p.1 = x ∨ p.2 = x) → (
∀ k j : ℕ, 1 ≤ j → j ≤ 6 →
    let B := addedEdges (structureAt (2^(k+4)+j-1))
    let tr := fun x y : ℤ => fun e : Edge =>
      ((e.1.1 - x, e.1.2 - y),(e.2.1 - x, e.2.2 - y))
    (((B.filter (fun e => e.1.1 ≤ e.1.2)).image (tr (2^(k+3)) (2^(k+4)))),
     ((B.filter (fun e => ¬e.1.1 ≤ e.1.2)).image (tr (2^(k+4)) (2^(k+3))))) =
      ([({((-1,1),(0,0)),((0,0),(1,1))},{((0,0),(1,-1)),((0,0),(1,1))}),
       ({((1,1),(1,2)),((1,1),(2,1))},{((1,1),(1,2)),((1,1),(2,1))}),
       ({((0,3),(1,2)),((1,2),(2,3)),((2,1),(3,0)),((2,1),(3,2))},{((0,3),(1,2)),((1,2),(2,3)),((2,1),(3,0)),((2,1),(3,2))}),
       ({((2,3),(2,4)),((2,3),(3,3)),((3,-1),(3,0)),((3,0),(4,0)),((3,2),(3,3)),((3,2),(4,2))},{((-1,3),(0,3)),((0,3),(0,4)),((2,3),(2,4)),((2,3),(3,3)),((3,2),(3,3)),((3,2),(4,2))}),
       ({((1,5),(2,4)),((2,-2),(3,-1)),((2,4),(3,5)),((3,-1),(4,-2)),((4,0),(5,-1)),((4,0),(5,1)),((4,2),(5,1)),((4,2),(5,3))},{((-2,2),(-1,3)),((-2,4),(-1,3)),((-1,5),(0,4)),((0,4),(1,5)),((1,5),(2,4)),((2,4),(3,5)),((4,2),(5,1)),((4,2),(5,3))}),
       ({((3,5),(3,6)),((3,5),(4,5)),((4,-3),(4,-2)),((4,-2),(5,-2)),((5,-2),(5,-1)),((5,-1),(6,-1)),((5,3),(5,4)),((5,3),(6,3))},{((-3,4),(-2,4)),((-2,4),(-2,5)),((-2,5),(-1,5)),((-1,5),(-1,6)),((3,5),(3,6)),((3,5),(4,5)),((5,3),(5,4)),((5,3),(6,3))})] : List (Finset Edge × Finset Edge)).getD (j-1) (∅,∅)) := by
  obtain ⟨clearEveryStage,dyadicGeometry,interior⟩ := basic
  let off (h : ℤ) (d : Bool) : Point := if d then (h,2*h) else (2*h,h)
  let atP (h : ℤ) (d : Bool) (p : Point) : Point := off h d + p
  let atE (h : ℤ) (d : Bool) (e : Edge) : Edge := (atP h d e.1, atP h d e.2)
  let edges (h : ℤ) (d : Bool) (S : Finset Edge) := S.image (atE h d)
  let Chart := Bool → Finset Edge
  let both (h : ℤ) (S : Chart) := edges h true (S true) ∪ edges h false (S false)
  let plus (A B : Chart) : Chart := fun d => A d ∪ B d

  let base : Chart := fun d =>
    if d then {((-1,1),(0,0)),((0,0),(1,1))}
    else {((0,0),(1,-1)),((0,0),(1,1))}
  let side (d : Bool) (p : Point) : Prop :=
    if d then p.1-p.2<8 else p.2-p.1<8
  let cone (d : Bool) (p : Point) : Prop :=
    if d then p.2 ≤ 2*p.1 else p.1 ≤ 2*p.2
  let light (p : Point) : Prop := 0<p.1+p.2
  let far (d : Bool) (e : Edge) : Prop :=
    (light e.1 ∧ side d e.1) ∨ (light e.2 ∧ side d e.2)

  let news (d : Bool) (A b : Finset Edge) : Finset Edge :=
    let fresh := (vertices b \ vertices A).filter fun p =>
      light p ∧ cone d p ∧ (neighbors b p).card = 1
    fresh.biUnion fun p => (neighbors b p).image fun u => (p,u)
  let trial (d : Bool) (A b : Finset Edge) : Finset Edge :=
    (news d A b).biUnion fun z =>
      (branchDirs (z.1 - z.2)).toFinset.image fun u => mkEdge z.1 (z.1 + u)
  let nextB (A B : Chart) : Chart := fun d => trial d (A d) (B d)
  let pair (i : ℕ) := Nat.rec (motive:=fun _ => Chart × Chart)
    (fun _ => ∅,base) (fun _ ab => (plus ab.1 ab.2,nextB ab.1 ab.2)) i
  let A (n : ℕ) := (pair n).1
  let B (n : ℕ) := (pair n).2

  let Safe (d : Bool) (a b : Finset Edge) : Prop :=
    (∀ p ∈ vertices (a ∪ b), side d p) ∧
    (∀ p ∈ vertices b, cone d p → light p ∨ p=(0,0) ∨ p=if d then (2,-2) else (-2,2)) ∧
    (∀ e ∈ trial d a b, far d e ∧ e ∉ a ∪ b ∧
      (isDiag e = true → far d (oppDiag e) ∧ oppDiag e ∉ a ∪ b ∧ oppDiag e ∉ trial d a b))

  have safe (i : ℕ) (hi : i<5) (d : Bool) : Safe d (A i d) (B i d) := by
    interval_cases i <;> cases d <;> decide +kernel

  have apart (i : ℕ) (hi : i<6) (d : Bool) : ∀ p ∈ vertices (B i d), side d p := by
    interval_cases i <;> cases d <;> decide +kernel

  have atP_inj {h : ℤ} {d : Bool} {p q : Point} :
      atP h d p = atP h d q ↔ p=q := by simp [atP]
  have atE_inj {h : ℤ} {d : Bool} {e f : Edge} :
      atE h d e = atE h d f ↔ e=f := by
    simp only [atE, Prod.mk.injEq, atP_inj]
    exact Prod.ext_iff.symm
  have memE {h : ℤ} {d : Bool} {e : Edge} {s : Finset Edge} :
      atE h d e ∈ edges h d s ↔ e ∈ s := by simp [edges,atE_inj]
  have bothI {h : ℤ} {d : Bool} {e : Edge} {S : Chart} (he : e ∈ S d) :
      atE h d e ∈ both h S := by
    cases d
    · exact mem_union_right _ (memE.mpr he)
    · exact mem_union_left _ (memE.mpr he)
  have bothE {h : ℤ} {e : Edge} {S : Chart} (he : e ∈ both h S) :
      ∃ d, ∃ f ∈ S d, e=atE h d f := by
    rcases mem_union.mp he with he|he
    · obtain ⟨f,hf,rfl⟩ := mem_image.mp he
      exact ⟨true,f,hf,rfl⟩
    · obtain ⟨f,hf,rfl⟩ := mem_image.mp he
      exact ⟨false,f,hf,rfl⟩
  have plusE (h : ℤ) (S T : Chart) : both h (plus S T) = both h S ∪ both h T := by
    simp only [both,edges,plus,image_union]
    ac_rfl
  have atV {h : ℤ} {d : Bool} {p : Point} {S : Chart}
      (hp : p ∈ vertices (S d)) : atP h d p ∈ vertices (both h S) := by
    obtain ⟨e,he,hp⟩ := mem_biUnion.mp hp
    apply vertex (bothI (h:=h) (S:=S) he)
    simp only [atE,atP_inj]
    simpa only [mem_insert,mem_singleton] using hp
  have bothV {h : ℤ} {p : Point} {S : Chart} (hp : p ∈ vertices (both h S)) :
      ∃ d, ∃ q ∈ vertices (S d), p=atP h d q := by
    obtain ⟨e,he,hp⟩ := mem_biUnion.mp hp
    obtain ⟨d,f,hf,rfl⟩ := bothE he
    simp only [mem_insert,mem_singleton,atE] at hp
    rcases hp with rfl|rfl
    · exact ⟨d,_,vertex hf (.inl rfl),rfl⟩
    · exact ⟨d,_,vertex hf (.inr rfl),rfl⟩
  have vertOr (S T : Finset Edge) (p : Point) :
      p ∈ vertices (S ∪ T) ↔ p ∈ vertices S ∨ p ∈ vertices T := by simp [vertices,union_biUnion]
  have moveOrder (h : ℤ) (d : Bool) (p q : Point) :
      ptLe (atP h d p) (atP h d q) = ptLe p q := by
    apply Bool.eq_iff_iff.mpr
    simp [ptLe,atP]
  have moveMk (h : ℤ) (d : Bool) (p q : Point) :
      mkEdge (atP h d p) (atP h d q) = atE h d (mkEdge p q) := by
    unfold mkEdge
    rw [moveOrder]
    split <;> rfl
  have moveOpp (h : ℤ) (d : Bool) (e : Edge) :
      oppDiag (atE h d e) = atE h d (oppDiag e) := by
    exact moveMk h d (e.1.1,e.2.2) (e.2.1,e.1.2)
  have moveDiag (h : ℤ) (d : Bool) (e : Edge) :
      isDiag (atE h d e)=true ↔ isDiag e=true := by
    simp [isDiag, atE, atP]
  have moveAdd (h : ℤ) (d : Bool) (p u : Point) :
      atP h d p + u = atP h d (p+u) := add_assoc _ _ _
  have moveSub (h : ℤ) (d : Bool) (p q : Point) :
      atP h d p - atP h d q = p-q := by simp [atP]

  let oldBase (h : ℤ) (U : Finset Edge) : Prop :=
    (∀ p ∈ vertices U, p.1+p.2 ≤ 3*h) ∧
    (∀ d, atP h d (0,0) ∈ vertices U) ∧
    (∀ d, atP h d (if d then (2,-2) else (-2,2)) ∈ vertices U)

  have oldDyadic (past : (∀ k : ℕ,
    let h : ℤ := 2^(k+3)
    let S := structureAt (2^(k+4))
    (2*h-2,h+2) ∈ vertices S ∧ (h+2,2*h-2) ∈ vertices S)) (k : ℕ) :
      oldBase (2^(k+3)) (structureAt (2^(k+4))) := by
    let h : ℤ := 2^(k+3)
    have h2 : (2:ℤ)^(k+4)=2*h := pow_succ' _ _
    obtain ⟨bd,e,w,_⟩ := dyadicGeometry k
    refine ⟨fun p hp => ?_,?_,?_⟩
    · have lim := (bd p hp).2.2
      dsimp [h] at *
      omega
    · intro d
      cases d
      · dsimp [atP,off]
        rw [add_zero,add_zero,← h2]
        exact witnessed (e.symm ▸ mem_singleton_self _)
      · dsimp [atP,off]
        rw [add_zero,add_zero,← h2]
        exact witnessed (w.symm ▸ mem_singleton_self _)
    · intro d
      cases d
      · simpa [atP,off,sub_eq_add_neg] using (past k).1
      · simpa [atP,off,sub_eq_add_neg] using (past k).2

  let Separated (S : Chart) : Prop := ∀ d, ∀ p ∈ vertices (S d), side d p

  have pin {h : ℤ} (hh : 8 ≤ h) {d z : Bool} {p q : Point}
      (a : side d p) (b : side z q) (eq : atP h d p = atP h z q) :
      d=z := by
    cases d <;> cases z <;> try rfl
    all_goals simp [side,atP,off,Prod.ext_iff] at a b eq
    all_goals omega

  have window {h : ℤ} (hh : 8 ≤ h) {d : Bool} {p : Point} (a : side d p) (b : light p) :
      let u := atP h d p
      u ≠ (0,0) ∧ (cone d p ↔ u.1 ≤ 2*u.2 ∧ u.2 ≤ 2*u.1) := by
    cases d <;> simp [atP,off,cone,side,light,Prod.ext_iff] at a b ⊢ <;> omega

  have inside {h : ℤ} {U : Finset Edge} (old : oldBase h U) {d : Bool} {p : Point}
      (l : light p) : atP h d p ∉ vertices U := by
    intro bad
    have lim := old.1 _ bad
    cases d <;> dsimp [atP,off,light] at lim l <;> omega

  have mvNear (S : Finset Edge) (p q : Point) :
      q ∈ neighbors S p ↔ (p,q) ∈ S ∨ (q,p) ∈ S := by
    constructor
    · intro h
      obtain ⟨e,he,rfl|rfl⟩ := nearM h
      · exact .inl he
      · exact .inr he
    · rintro (he|he)
      · exact mem_image.mpr ⟨_,mem_filter.mpr ⟨he,by simp⟩,by simp⟩
      · exact mem_image.mpr ⟨_,mem_filter.mpr ⟨he,by simp⟩,by dsimp only; split <;> first | rfl | exact Eq.symm (by assumption)⟩

  have translated {h : ℤ} (hh : 8 ≤ h) {d : Bool} {p : Point} (a : side d p)
      {S : Chart} (sep : Separated S) :
      neighbors (both h S) (atP h d p) = (neighbors (S d) p).image (atP h d) := by
    ext q
    rw [mvNear]
    constructor
    · rintro (he|he)
      · obtain ⟨z,f,hf,eq⟩ := bothE he
        obtain ⟨eq1,eq2⟩ := Prod.mk.inj eq
        have id := pin hh a (sep z _ (vertex hf (.inl rfl))) eq1
        subst z
        have rel := atP_inj.mp eq1
        exact mem_image.mpr ⟨f.2, (mvNear _ _ _).mpr (.inl (by rwa [rel,Prod.mk.eta])),eq2.symm⟩
      · obtain ⟨z,f,hf,eq⟩ := bothE he
        obtain ⟨eq1,eq2⟩ := Prod.mk.inj eq
        have id := pin hh a (sep z _ (vertex hf (.inr rfl))) eq2
        subst z
        have rel := atP_inj.mp eq2
        exact mem_image.mpr ⟨f.1, (mvNear _ _ _).mpr (.inr (by rwa [rel,Prod.mk.eta])),eq1.symm⟩
    · intro he
      obtain ⟨v,hv,rfl⟩ := mem_image.mp he
      rcases (mvNear _ _ _).mp hv with hv|hv
      · exact .inl (bothI (S:=S) hv)
      · exact .inr (bothI (S:=S) hv)

  have recentN {h : ℤ} (hh : 8 ≤ h) {d : Bool} {p : Point} (a : side d p)
      {S : Chart} (sep : Separated S) {D : Finset Edge} (none : atP h d p ∉ vertices D) :
      neighbors (D ∪ both h S) (atP h d p) = (neighbors (S d) p).image (atP h d) := by
    rw [← translated hh a sep]
    ext q
    rw [mvNear,mvNear]
    have ab : (atP h d p,q) ∉ D := fun m => none (vertex m (.inl rfl))
    have ba : (q,atP h d p) ∉ D := fun m => none (vertex m (.inr rfl))
    simp only [mem_union,ab,ba,false_or]

  have exclude {h : ℤ} (hh : 8 ≤ h) {d : Bool} {S : Chart} (sep : Separated S)
      {U : Finset Edge} (old : oldBase h U) {e : Edge} (a : far d e) (ab : e ∉ S d) :
      atE h d e ∉ U ∪ both h S := by
    intro he
    rcases mem_union.mp he with he|he
    · rcases a with a|a
      · exact inside (d:=d) old a.1 (vertex he (.inl rfl))
      · exact inside (d:=d) old a.1 (vertex he (.inr rfl))
    · obtain ⟨z,f,hf,eq⟩ := bothE he
      have eqz : d=z := by
        rcases a with a|a
        · exact pin hh a.2 (sep z _ (vertex hf (.inl rfl))) (congrArg Prod.fst eq)
        · exact pin hh a.2 (sep z _ (vertex hf (.inr rfl))) (congrArg Prod.snd eq)
      subst z
      exact ab ((atE_inj.mp eq).symm ▸ hf)

  let Clean (U : Finset Edge) (h : ℤ) (a b : Chart) : Prop :=
    oldBase h U ∧ 8 ≤ h ∧ ∀ d, Safe d (a d) (b d)

  have source {S : Finset Edge} {p u : Point} (one : (neighbors S p).card=1)
      (nz : p ≠ (0,0)) (cut : p.1≤2*p.2 ∧ p.2≤2*p.1)
      (near : u ∈ neighbors S p) {v : Point} (turn : v ∈ branchDirs (p-u)) :
      mkEdge p (p+v) ∈ rawCandidates S := by
    refine mem_biUnion.mpr ⟨p,witnessed near,?_⟩
    dsimp only
    rw [if_pos ⟨one,nz,cut⟩]
    exact mem_biUnion.mpr ⟨u,near,mem_image.mpr ⟨v,List.mem_toFinset.mpr turn,rfl⟩⟩

  have nextGeneration {U : Finset Edge} {h : ℤ} {a b : Chart}
      (c : Clean U h a b) {D S : Finset Edge} (prior : D=U ∪ both h a)
      (first : addedEdges D=both h b) (second : S = D ∪ addedEdges D)
      (ok : addedEdges D=freeCandidates D) :
      freeCandidates S=both h (nextB a b) := by
    obtain ⟨old,hh,safe⟩ := c
    have sep : Separated (plus a b) := fun d => (safe d).1
    have sa : Separated a := fun d p hp => sep d p ((vertOr _ _ _).mpr (.inl hp))
    have sb : Separated b := fun d p hp => sep d p ((vertOr _ _ _).mpr (.inr hp))
    have replaced : S=D ∪ both h b := by rw [second,first]
    have whole : S=U ∪ both h (plus a b) := by rw [replaced,prior,plusE,union_assoc]
    have calcN {d : Bool} {p : Point} (hp : p ∈ vertices (b d))
        (none : atP h d p ∉ vertices D) :
        neighbors S (atP h d p) = (neighbors (b d) p).image (atP h d) := by
      rw [replaced]
      exact recentN hh (sb d _ hp) sb none
    have sizeN {d : Bool} {p : Point} (hp : p ∈ vertices (b d))
        (none : atP h d p ∉ vertices D) :
        (neighbors S (atP h d p)).card=(neighbors (b d) p).card := by
      rw [calcN hp none]
      exact card_image_of_injective _ (fun _ _ he => atP_inj.mp he)
    ext e
    constructor
    · intro he
      obtain ⟨p,hp,fan⟩ := mem_biUnion.mp (mem_filter.mp he).1
      dsimp only at fan
      split at fan
      case isFalse => simp at fan
      next spec =>
        obtain ⟨u,hu,choice⟩ := mem_biUnion.mp fan
        obtain ⟨v,hv,rfl⟩ := mem_image.mp choice
        have none := freshOfFree second ok spec.1 spec.2.1 spec.2.2.1 spec.2.2.2 hu
          (List.mem_toFinset.mp hv) he
        rw [replaced,vertOr] at hp
        obtain ⟨d,p,hb,rfl⟩ := bothV (hp.resolve_left none)
        have notold : atP h d p ∉ vertices U := by
          intro hu
          apply none
          rw [prior,vertOr]
          exact .inl hu
        have absent : p ∉ vertices (a d) := by
          intro past
          apply none
          rw [prior,vertOr]
          exact .inr (atV past)
        have active : cone d p := by
          have cut := spec.2.2
          cases d <;> dsimp [cone,atP,off] at cut ⊢ <;> omega
        have bright : light p := by
          rcases (safe d).2.1 _ hb active with l|v0|v2
          · exact l
          · exact (notold (v0.symm ▸ old.2.1 d)).elim
          · exact (notold (v2.symm ▸ old.2.2 d)).elim
        have lone := (sizeN hb none).symm.trans spec.1
        rw [calcN hb none] at hu
        obtain ⟨u,hne,rfl⟩ := mem_image.mp hu
        change v ∈ (branchDirs (atP h d p - atP h d u)).toFinset at hv
        rw [moveSub] at hv
        change mkEdge (atP h d p) (atP h d p + v) ∈ _
        rw [moveAdd,moveMk]
        apply bothI
        apply mem_biUnion.mpr
        refine ⟨(p,u),?_,mem_image.mpr ⟨v,hv,rfl⟩⟩
        exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,absent⟩,bright,
          active,lone⟩,mem_image.mpr ⟨u,hne,rfl⟩⟩
    · intro he
      obtain ⟨d,e,hnew,rfl⟩ := bothE he
      obtain ⟨clean,empty,diag⟩ := (safe d).2.2 e hnew
      refine mem_filter.mpr ⟨?_,?_,?_⟩
      · obtain ⟨z,hz,offer⟩ := mem_biUnion.mp hnew
        obtain ⟨p,hp,hz⟩ := mem_biUnion.mp hz
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
        obtain ⟨v,hv,rfl⟩ := mem_image.mp offer
        obtain ⟨ps,bright,active,lone⟩ := mem_filter.mp hp
        obtain ⟨vb,absent⟩ := mem_sdiff.mp ps
        have none : atP h d p ∉ vertices D := by
          rw [prior,vertOr]
          rintro (hu|ha)
          · exact inside old bright hu
          · obtain ⟨k,q,hq,eq⟩ := bothV ha
            have same := pin hh (sb d _ vb) (sa k _ hq) eq
            subst k
            exact absent ((atP_inj.mp eq).symm ▸ hq)
        change atE h d (mkEdge p (p+v)) ∈ _
        rw [← moveMk,← moveAdd]
        have cut := window hh (sb d _ vb) bright
        apply source ((sizeN vb none).trans lone) cut.1 (cut.2.mp active) (u:=atP h d u)
        · rw [calcN vb none]
          exact mem_image.mpr ⟨_,hu,rfl⟩
        · rw [moveSub]
          exact List.mem_toFinset.mp hv
      · rw [whole]
        exact exclude hh sep old clean empty
      · rintro ⟨hd,hg⟩
        obtain ⟨cf,absent,_⟩ := diag ((moveDiag _ _ _).mp hd)
        rw [moveOpp,whole] at hg
        exact exclude hh sep old cf absent hg

  have initial (wall : (∀ k : ℕ,
            let x : ℤ := 2^(k+4)
            let S := structureAt (2^(k+4))
            let D := structureAt (2^(k+4)-1)
            ∀ p ∈ vertices S, p ∉ vertices D → (neighbors S p).card = 1 →
              p ≠ (0,0) → p.1 ≤ 2*p.2 → p.2 ≤ 2*p.1 →
              p.1 = x ∨ p.2 = x)) (k : ℕ) :
      addedEdges (structureAt (2^(k+4))) = both (2^(k+3)) base := by
    let x : ℤ := 2^(k+4)
    let y : ℤ := 2^(k+3)
    have sep : 4 ≤ y := by exact le_trans (by decide) (big k)
    have aspect : x = 2*y := pow_succ' (2:ℤ) (k+3)
    have st : structureAt (2^(k+4)) = structureAt (2^(k+4)-1) ∪
        addedEdges (structureAt (2^(k+4)-1)) := by
      have h : (2:ℕ)^1 ≤ 2^(k+4) := Nat.pow_le_pow_right (by decide) (by omega)
      obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le h
      rw [hn,add_comm]
      rfl
    obtain ⟨bounds,east,north,clear⟩ := dyadicGeometry k
    have shell := wall k
    have g := corners _ x y sep aspect bounds east north (by
      intro p hp one nz right left u near d fan offer
      exact shell p hp (freshOfFree st clear one nz right left near fan offer)
        one nz right left)
    rw [clearEveryStage,g,aspect]
    simp [base,both,edges,atE,atP,off,y,sub_eq_add_neg]
    ext u
    simp only [mem_insert,mem_singleton]
    exact ⟨fun h => h.elim (fun a => .inr (.inl a)) (fun h => h.elim (fun b => .inr (.inr (.inl b))) (fun h => h.elim .inl (fun d => .inr (.inr (.inr d))))), fun h => h.elim (fun c => .inr (.inr (.inl c))) (fun h => h.elim .inl (fun h => h.elim (fun b => .inr (.inl b)) (fun d => .inr (.inr (.inr d)))))⟩

  have batches (wall : (∀ k : ℕ,
            let x : ℤ := 2^(k+4)
            let S := structureAt (2^(k+4))
            let D := structureAt (2^(k+4)-1)
            ∀ p ∈ vertices S, p ∉ vertices D → (neighbors S p).card = 1 →
              p ≠ (0,0) → p.1 ≤ 2*p.2 → p.2 ≤ 2*p.1 →
              p.1 = x ∨ p.2 = x)) (past : (∀ k : ℕ,
    let h : ℤ := 2^(k+3)
    let S := structureAt (2^(k+4))
    (2*h-2,h+2) ∈ vertices S ∧ (h+2,2*h-2) ∈ vertices S)) (k i : ℕ) (hi : i<6) :
      let h : ℤ := 2^(k+3)
      let U := structureAt (2^(k+4))
      let D := structureAt (2^(k+4)+i)
      D = U ∪ both h (A i) ∧ addedEdges D=both h (B i) := by
    dsimp only
    induction i with
    | zero =>
      constructor
      · simp [both,A,pair,edges]
      · exact initial wall k
    | succ i ih =>
      obtain ⟨pr,ns⟩ := ih (by omega)
      constructor
      · change _ = _ ∪ both _ (plus (A i) (B i))
        rw [stage,ns,pr,plusE,union_assoc]
      · rw [clearEveryStage]
        exact nextGeneration (a:=A i) (b:=B i) ⟨oldDyadic past k,big k,safe i (by omega)⟩
          pr ns (stage k i) (clearEveryStage _)

  let tr (a b : ℤ) (e : Edge) : Edge :=
      ((e.1.1-a,e.1.2-b),(e.2.1-a,e.2.2-b))
  let parts (k : ℕ) (d : Bool) (i : ℕ) :=
    let x : ℤ := 2^(k+4)
    let y : ℤ := 2^(k+3)
    let z := addedEdges (structureAt (2^(k+4)+i))
    if d then (z.filter (fun e => e.1.1 ≤ e.1.2)).image (tr y x)
    else (z.filter (fun e => ¬e.1.1 ≤ e.1.2)).image (tr x y)

  have extract (h : ℤ) (hh : 8 ≤ h) (S : Chart) (sep : Separated S) (d : Bool) :
      (if d then ((both h S).filter (fun e => e.1.1 ≤ e.1.2)).image (tr h (2*h))
        else ((both h S).filter (fun e => ¬e.1.1 ≤ e.1.2)).image (tr (2*h) h)) = S d := by
    have north {e : Edge} (he : e ∈ S true) : (atE h true e).1.1 ≤ (atE h true e).1.2 := by
      have good := sep true _ (vertex he (.inl rfl))
      dsimp [atE,atP,off,side] at good ⊢
      omega
    have east {e : Edge} (he : e ∈ S false) : ¬(atE h false e).1.1 ≤ (atE h false e).1.2 := by
      have good := sep false _ (vertex he (.inl rfl))
      dsimp [atE,atP,off,side] at good ⊢
      omega
    have undoN (e : Edge) : tr h (2*h) (atE h true e) = e := by
      simp [atE,atP,off,tr]
    have undoE (e : Edge) : tr (2*h) h (atE h false e) = e := by
      simp [atE,atP,off,tr]
    ext e
    cases d
    · rw [if_neg (by decide)]
      constructor
      · intro he
        obtain ⟨q,hq,rfl⟩ := mem_image.mp he
        obtain ⟨incl,cut⟩ := mem_filter.mp hq
        obtain ⟨z,f,hf,rfl⟩ := bothE incl
        cases z
        · rwa [undoE]
        · exact (cut (north hf)).elim
      · intro he
        exact mem_image.mpr ⟨_,mem_filter.mpr ⟨bothI (S:=S) he,east he⟩,undoE e⟩
    · rw [if_pos rfl]
      constructor
      · intro he
        obtain ⟨q,hq,rfl⟩ := mem_image.mp he
        obtain ⟨incl,cut⟩ := mem_filter.mp hq
        obtain ⟨z,f,hf,rfl⟩ := bothE incl
        cases z
        · exact (east hf cut).elim
        · rwa [undoN]
      · intro he
        exact mem_image.mpr ⟨_,mem_filter.mpr ⟨bothI (S:=S) he,north he⟩,undoN e⟩

  have recover (wall : (∀ k : ℕ,
            let x : ℤ := 2^(k+4)
            let S := structureAt (2^(k+4))
            let D := structureAt (2^(k+4)-1)
            ∀ p ∈ vertices S, p ∉ vertices D → (neighbors S p).card = 1 →
              p ≠ (0,0) → p.1 ≤ 2*p.2 → p.2 ≤ 2*p.1 →
              p.1 = x ∨ p.2 = x)) (past : (∀ k : ℕ,
    let h : ℤ := 2^(k+3)
    let S := structureAt (2^(k+4))
    (2*h-2,h+2) ∈ vertices S ∧ (h+2,2*h-2) ∈ vertices S)) (k : ℕ) (d : Bool) (i : ℕ) (hi : i<6) :
      parts k d i = B i d := by
    dsimp only [parts]
    rw [(batches wall past k i hi).2,pow_succ' (2:ℤ) (k+3)]
    exact extract _ (big k) _ (apart i hi) d

  intro wall k j hj top
  have past := interior wall
  let tab : List (Finset Edge × Finset Edge) := ([({((-1,1),(0,0)),((0,0),(1,1))},{((0,0),(1,-1)),((0,0),(1,1))}),
       ({((1,1),(1,2)),((1,1),(2,1))},{((1,1),(1,2)),((1,1),(2,1))}),
       ({((0,3),(1,2)),((1,2),(2,3)),((2,1),(3,0)),((2,1),(3,2))},{((0,3),(1,2)),((1,2),(2,3)),((2,1),(3,0)),((2,1),(3,2))}),
       ({((2,3),(2,4)),((2,3),(3,3)),((3,-1),(3,0)),((3,0),(4,0)),((3,2),(3,3)),((3,2),(4,2))},{((-1,3),(0,3)),((0,3),(0,4)),((2,3),(2,4)),((2,3),(3,3)),((3,2),(3,3)),((3,2),(4,2))}),
       ({((1,5),(2,4)),((2,-2),(3,-1)),((2,4),(3,5)),((3,-1),(4,-2)),((4,0),(5,-1)),((4,0),(5,1)),((4,2),(5,1)),((4,2),(5,3))},{((-2,2),(-1,3)),((-2,4),(-1,3)),((-1,5),(0,4)),((0,4),(1,5)),((1,5),(2,4)),((2,4),(3,5)),((4,2),(5,1)),((4,2),(5,3))}),
       ({((3,5),(3,6)),((3,5),(4,5)),((4,-3),(4,-2)),((4,-2),(5,-2)),((5,-2),(5,-1)),((5,-1),(6,-1)),((5,3),(5,4)),((5,3),(6,3))},{((-3,4),(-2,4)),((-2,4),(-2,5)),((-2,5),(-1,5)),((-1,5),(-1,6)),((3,5),(3,6)),((3,5),(4,5)),((5,3),(5,4)),((5,3),(6,3))})] : List (Finset Edge × Finset Edge))
  have exactSix (i : ℕ) (hi : i < 6) :
      (B i true,B i false) = tab.getD i (∅,∅) := by
    interval_cases i <;> decide +kernel
  have eq : (2:ℕ)^(k+4)+j-1 = 2^(k+4)+(j-1) := Nat.add_sub_assoc hj (2^(k+4))
  rw [eq]
  change (parts k true (j-1),parts k false (j-1)) = tab.getD (j-1) (∅,∅)
  rw [recover wall past k true _ (by omega),recover wall past k false _ (by omega)]
  exact exactSix _ (by omega)

/-- At offset zero the axis families have two outward edges at every source.
Every target other than their two extreme points has two distinct parents. -/
private lemma wallDerived (front : H1) (behind : H2) :
    ∀ k : ℕ,
    let x : ℤ := 2^(k+4)
    let S := structureAt (2^(k+4))
    let D := structureAt (2^(k+4)-1)
    ∀ p ∈ vertices S, p ∉ vertices D → (neighbors S p).card = 1 →
      p ≠ (0,0) → p.1 ≤ 2*p.2 → p.2 ≤ 2*p.1 →
      p.1 = x ∨ p.2 = x := by
  intro k
  dsimp only
  intro p _ old one _ _ _
  let n : ℕ := 2^(k+4)
  let m : ℕ := 2^(k+3)
  let P (i : ℕ) : Point := ((m:ℤ)+i,(n:ℤ)-1-i)
  let S := structureAt n
  let A := structureAt (n-1)
  let l := n+n/2-1
  let keep := fun e : Edge => e.1.1 + e.1.2 = (l : ℤ) ∨ e.2.1 + e.2.2 = (l : ℤ)
  have hn : n = 2*m := pow_succ' _ _
  have pos : 0 < m := by dsimp [m];positivity
  have cast : (n:ℤ) = 2^(k+4) := by simp [n]
  have stepS : S = A ∪ addedEdges A := by
    dsimp [S,A]
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    rw [show n-1=z+1 by omega,show n=z+2 by omega]
    rfl
  have all : addedEdges A =
      (range m).image (fun i => (P i,P i+(1,0))) ∪
      (range m).image (fun i => (P i,P i+(0,1))) := by
    have hit := front.2 k
    have off := behind k 0 (by decide)
    dsimp only at hit off
    rw [if_neg (by decide : (0:ℕ)≠4)] at off
    have ok (e : Edge) (he : e ∈ addedEdges A) : keep e := by
      by_contra no
      have bad : e ∈ (addedEdges A).filter (fun e => ¬keep e) := mem_filter.mpr ⟨he,no⟩
      have off' : (addedEdges A).filter (fun e => ¬keep e) = ∅ := off
      rw [off'] at bad
      contradiction
    exact (filter_true_of_mem ok).symm.trans hit
  have child {a b : Point} (h : (a,b) ∈ S) :
      b ∈ neighbors S a ∧ a ∈ neighbors S b := by
    constructor
    · exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨h,by simp⟩,by simp⟩
    · exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨h,by simp⟩,by dsimp only;split <;> first | rfl | exact Eq.symm (by assumption)⟩
  have x (i : ℕ) (hi : i < m) : (P i,P i+(1,0)) ∈ S := by
    rw [stepS,all]
    exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩))
  have y (i : ℕ) (hi : i < m) : (P i,P i+(0,1)) ∈ S := by
    rw [stepS,all]
    exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩))
  have twin {q r : Point} (hp : (neighbors S q).card = 1)
      (h : r ∈ neighbors S q) (v : Point) (hv : v ∈ neighbors S q) : r=v := by
    obtain ⟨u,hq⟩ := card_eq_one.mp hp
    rw [hq,mem_singleton] at h hv
    exact h.trans hv.symm
  have both (i : ℕ) (hi : i < m) : p ≠ P i := by
    intro eq
    have c : (neighbors S (P i)).card = 1 := eq ▸ one
    have bad := twin c (child (x i hi)).1 _ (child (y i hi)).1
    simp at bad
  have shared (i : ℕ) (hi : i+1 < m) : p ≠ P i+(1,0) := by
    intro eq
    have c : (neighbors S (P i+(1,0))).card = 1 := eq ▸ one
    have north := (child (y (i+1) hi)).2
    rw [show P (i+1)+(0,1)=P i+(1,0) by apply Prod.ext <;> dsimp [P] <;> omega] at north
    have bad := twin c (child (x i (by omega))).2 _ north
    dsimp [P] at bad
    simp only [Prod.mk.injEq] at bad
    omega
  obtain ⟨u,near⟩ := card_eq_one.mp one
  have hu : u ∈ neighbors S p := by change u ∈ neighbors (structureAt (2^(k+4))) p; rw [near];simp
  obtain ⟨e,he,touch⟩ := nearM hu
  have member : p=e.1 ∨ p=e.2 := by rcases touch with rfl|rfl <;> simp
  rw [stepS,mem_union] at he
  have active := he.resolve_left (fun prev => old (vertex prev member))
  rw [all,mem_union] at active
  rcases active with e|e
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp e
    rw [mem_range] at hi
    have pt := member.resolve_left (both i hi)
    change p=P i+(1,0) at pt
    have last : i+1=m := by
      by_contra h
      exact shared i (by omega) pt
    left
    rw [pt,← cast]
    dsimp [P];omega
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp e
    rw [mem_range] at hi
    have pt := member.resolve_left (both i hi)
    change p=P i+(0,1) at pt
    cases i with
    | zero =>
      right
      rw [pt,← cast]
      dsimp [P];omega
    | succ i =>
      apply (shared i hi _).elim
      rw [pt]
      apply Prod.ext <;> dsimp [P] <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a194443.main := by
  set_option maxHeartbeats 10000000 in
  exact by
    have last7 (h1 : H1) (h2 : H2) (k j : ℕ) (hj : j ≤ 6) :
        a (2^(k+4)-j) =
          if j = 0 then 2^(k+4) else if j = 1 then 3*2^(k+2)+1 else if j = 4 then 2^(k+4)-4
          else if j = 6 then 2^(k+2) else 2^(k+3) := by
      have hn : 2 ≤ 2^(k+4)-j := by
        have hp : 0 < (2:ℕ)^k := by positivity
        rw [pow_add]
        norm_num
        omega
      let n := 2^(k+4)-j
      let l := n+n/2-1
      have h := h1.1 k j hj
      have g := h2 k j hj
      dsimp only at h g
      rw [born _ hn, card_both _ (fun e : Edge => e.1.1 + e.1.2 = (l : ℤ) ∨ e.2.1 + e.2.2 = (l : ℤ)), g]
      rw [almost (k+1) (j/2) (by omega)] at h
      rw [apply_ite Finset.card, card_empty, card_image_of_injective _ (side k),
        card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have calcScore (d u : ℕ) (hd : d ≤ 6)
          (hu : u + (if d=1 then 2^(k+2)-1 else 0) =
            2*((if d/2=0 then 4 else if d/2=3 then 1 else 2)*2^(k+1))) :
          u + (if d=4 then (2^(k+1)-1)*4 else 0) =
            if d = 0 then 2^(k+4) else if d = 1 then 3*2^(k+2)+1 else if d = 4 then 2^(k+4)-4
            else if d = 6 then 2^(k+2) else 2^(k+3) := by
        have hp : 0 < (2:ℕ)^(k+1) := by positivity
        have hx : (2:ℕ)^(k+2) = 2^(k+1)*2 := by ring
        have hy : (2:ℕ)^(k+3) = 2^(k+1)*4 := by ring
        have hz : (2:ℕ)^(k+4) = 2^(k+1)*8 := by ring
        interval_cases d <;> norm_num at hu ⊢ <;> omega
      exact calcScore j _ hj h

    have next6 (h3 : (∀ k : ℕ,
            let x : ℤ := 2^(k+4)
            let S := structureAt (2^(k+4))
            let D := structureAt (2^(k+4)-1)
            ∀ p ∈ vertices S, p ∉ vertices D → (neighbors S p).card = 1 →
              p ≠ (0,0) → p.1 ≤ 2*p.2 → p.2 ≤ 2*p.1 →
              p.1 = x ∨ p.2 = x)) (k j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 6) :
        a (2^(k+4)+j) = if j ≤ 2 then 4 else if j = 3 then 8 else if j = 4 then 12 else 16 := by
      have hn : 2 ≤ 2^(k+4)+j := by
        have : 0 < (2:ℕ)^(k+4) := by positivity
        omega
      have h := congrArg (fun c : Finset Edge × Finset Edge => c.1.card + c.2.card) (cornerEvolution h3 k j lo hi)
      dsimp only at h
      rw [card_image_of_injective _ (recenter _ _), card_image_of_injective _ (recenter _ _)] at h
      rw [born _ hn, card_both _ (fun e : Edge => e.1.1 ≤ e.1.2), h]
      interval_cases j <;> decide +kernel

    intro h1 h2
    have h3 := wallDerived h1 h2
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro k hk
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact last7 h1 h2 r 6 (by decide)
      · interval_cases k
        decide +kernel
    · intro k hk
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact last7 h1 h2 r 5 (by decide)
      · interval_cases k
        decide +kernel
    · intro k hk
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact last7 h1 h2 r 4 (by decide)
      · interval_cases k <;> decide +kernel
    · intro k hk
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact last7 h1 h2 r 3 (by decide)
      · interval_cases k
        decide +kernel
    · intro k hk
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact last7 h1 h2 r 2 (by decide)
      · interval_cases k <;> decide +kernel
    · intro k hk
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact last7 h1 h2 r 1 (by decide)
      · interval_cases k <;> decide +kernel
    · intro k
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact last7 h1 h2 r 0 (by decide)
      · interval_cases k <;> decide +kernel
    · intro k hk
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact next6 h3 r 1 (by decide) (by decide)
      · interval_cases k <;> decide +kernel
    · intro k hk
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact next6 h3 r 2 (by decide) (by decide)
      · interval_cases k <;> decide +kernel
    · intro k hk
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact next6 h3 r 3 (by decide) (by decide)
      · interval_cases k
        decide +kernel
    · intro k hk
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact next6 h3 r 4 (by decide) (by decide)
      · interval_cases k
        decide +kernel
    · intro k hk
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact next6 h3 r 5 (by decide) (by decide)
      · omega
    · intro k hk
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact next6 h3 r 6 (by decide) (by decide)
      · omega

end OMA.R_oeis_a194443_R2
