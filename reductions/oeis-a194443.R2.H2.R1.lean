import OMAReductions.R_oeis_a194443_R2

-- Credit: @DoyeonKim3604
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/263293
-- Source: https://oeis.org/A194443
-- The local parity and crossing argument is from the parent reduction.
-- Its two-layer refinement separates confinement in the last seven stages
-- from the exact directions of the delayed records on the second layer.

namespace OMA.R_oeis_a194443_R2_H2_R1
open OMA.S_oeis_a194443 Finset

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


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
private lemma parity (n : ℕ) (hn : 2 ≤ n) :
    let S := structureAt (n-1)
    let l : ℤ := (↑(n+n/2-1 : ℕ) : ℤ)
    addedEdges (structureAt (n-2)) = freeCandidates (structureAt (n-2)) ∧
    ∀ p ∈ vertices S, p ∉ vertices (structureAt (n-2)) → p ≠ (0,0) →
      ∀ u ∈ neighbors S p, p.1+p.2 ≤ l ∧ (p.1+p.2)%2=l%2 := by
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
          exact OMA.R_oeis_a194443_R2.freshOfFree rfl ih.2.2 src.1 src.2.1 src.2.2.1 src.2.2.2 hu dir h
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

  dsimp only
  have inv := invariant (n-2)
  have clock : hist (n-2) = structureAt (n-1) := by
    unfold hist
    rw [show n-2+1=n-1 by omega]
  refine ⟨inv.2.2,?_⟩
  intro p hp absent nz u hu
  rw [← clock] at hp hu
  have b := inv.1 p hp
  have c := (inv.2.1 p absent nz u hu).2
  dsimp [bound,color,level] at b c
  omega

private lemma square (x y : ℤ) (e : Edge) :
    (∃ c : Fin 4, (if c = 0 then ((x,y),(x,y+1)) else if c = 1 then ((x,y),(x+1,y))
      else if c = 2 then ((x,y+1),(x+1,y+1)) else ((x+1,y),(x+1,y+1))) = e) ↔
    (∃ d ∈ branchDirs (1,-1), mkEdge (x,y+1) ((x,y+1)+d) = e) ∨
    (∃ d ∈ branchDirs (-1,1), mkEdge (x+1,y) ((x+1,y)+d) = e) := by
  have a : mkEdge (x,y+1) ((x,y+1)+(1,0)) = ((x,y+1),(x+1,y+1)) := by
    simp [mkEdge,ptLe,Prod.mk_add_mk]
  have b : mkEdge (x,y+1) ((x,y+1)+(0,-1)) = ((x,y),(x,y+1)) := by
    simp [mkEdge,ptLe,Prod.mk_add_mk]
  have c : mkEdge (x+1,y) ((x+1,y)+(-1,0)) = ((x,y),(x+1,y)) := by
    simp [mkEdge,ptLe,Prod.mk_add_mk]
  have d : mkEdge (x+1,y) ((x+1,y)+(0,1)) = ((x+1,y),(x+1,y+1)) := by
    simp [mkEdge,ptLe,Prod.mk_add_mk]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact .inl ⟨(0,-1),by decide,b⟩
    · exact .inr ⟨(-1,0),by decide,c⟩
    · exact .inl ⟨(1,0),by decide,a⟩
    · exact .inr ⟨(0,1),by decide,d⟩
  · rintro (⟨v,h,rfl⟩|⟨v,h,rfl⟩)
    · have choices : v=(1,0) ∨ v=(0,-1) := by simpa [branchDirs] using h
      rcases choices with rfl|rfl
      · exact ⟨2,a.symm⟩
      · exact ⟨0,b.symm⟩
    · have choices : v=(-1,0) ∨ v=(0,1) := by simpa [branchDirs] using h
      rcases choices with rfl|rfl
      · exact ⟨1,c.symm⟩
      · exact ⟨3,d.symm⟩

private lemma delayed {S : Finset Edge} {p u v d : Point} {l : ℤ}
    (low : p.1+p.2+2=l) (nz : p ≠ (0,0)) (a : p.1 ≤ 2*p.2) (b : p.2 ≤ 2*p.1)
    (near : neighbors S p = {u}) (axis : v=(1,-1) ∨ v=(-1,1))
    (incoming : p-u=v) (dir : d ∈ branchDirs v) :
    mkEdge p (p+d) ∈ addedEdges S ∧
    ¬((mkEdge p (p+d)).1.1 + (mkEdge p (p+d)).1.2 = l ∨
      (mkEdge p (p+d)).2.1 + (mkEdge p (p+d)).2.2 = l) := by
  have move : d=(1,0) ∨ d=(0,-1) ∨ d=(-1,0) ∨ d=(0,1) := by
    rcases axis with rfl|rfl <;> simp [branchDirs] at dir <;> tauto
  have inc : u ∈ neighbors S p := by rw [near];simp
  have nd : isDiag (mkEdge p (p+d)) ≠ true := by
    rcases order p (p+d) with h|h <;> rw [h] <;>
      rcases move with rfl|rfl|rfl|rfl <;> simp [isDiag]
  constructor
  · apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨?_,?_,fun h => nd h.1⟩,fun h => nd h.1⟩
    · refine mem_biUnion.mpr ⟨p,OMA.R_oeis_a194443_R2.witnessed inc,?_⟩
      dsimp only
      rw [if_pos ⟨by rw [near];simp,nz,a,b⟩]
      rw [← incoming] at dir
      exact mem_biUnion.mpr ⟨u,inc,mem_image.mpr ⟨d,List.mem_toFinset.mpr dir,rfl⟩⟩
    · intro e
      have eq := orient e
      rw [near,mem_singleton] at eq
      rcases axis with rfl|rfl <;> rcases move with rfl|rfl|rfl|rfl <;>
        simp only [Prod.ext_iff,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at eq incoming <;> omega
  · rcases order p (p+d) with h|h <;> rw [h] <;> rcases move with rfl|rfl|rfl|rfl <;>
      dsimp <;> omega

/-- No newly reached eligible leaf is deeper than the second layer. -/
def H1 : Prop :=
  ∀ k j : ℕ, j ≤ 6 →
    let n := 2^(k+4)-j
    let l := n+n/2-1
    let S := structureAt (n-1)
    let A := structureAt (n-2)
    ∀ p ∈ vertices S, p ∉ vertices A → (neighbors S p).card = 1 →
      p ≠ (0,0) → p.1 ≤ 2*p.2 → p.2 ≤ 2*p.1 → (l:ℤ) ≤ p.1+p.2+2

/-- Eligible leaves newly reached two units below the front, with directions. -/
def H2 : Prop :=
  ∀ k j : ℕ, j ≤ 6 →
    let n := 2^(k+4)-j
    let l := n+n/2-1
    let S := structureAt (n-1)
    let A := structureAt (n-2)
    ∀ p u : Point,
      (p.1+p.2+2=(l:ℤ) ∧ p ≠ (0,0) ∧ p.1 ≤ 2*p.2 ∧ p.2 ≤ 2*p.1 ∧
        p ∉ vertices A ∧ neighbors S p = {u}) ↔
      j=4 ∧ ∃ i : Fin (2^(k+1)-1),
        let x : ℤ := 2^(k+3) + 4*(i.val:ℤ) - 1
        let y : ℤ := 2^(k+4) - 4*(i.val:ℤ) - 9
        (p=(x,y+1) ∧ p-u=(1,-1)) ∨ (p=(x+1,y) ∧ p-u=(-1,1))

theorem main : H1 → H2 → OMA.R_oeis_a194443_R2.H2 := by
  intro conf records k j hj
  let n := 2^(k+4)-j
  let S := structureAt (n-1)
  let A := structureAt (n-2)
  let l : ℤ := ↑(n+n/2-1 : ℕ)
  let X (i : Fin (2^(k+1)-1)) : ℤ := 2^(k+3) + 4*(i.val:ℤ) - 1
  let Y (i : Fin (2^(k+1)-1)) : ℤ := 2^(k+4) - 4*(i.val:ℤ) - 9
  let edge (w : Fin (2^(k+1)-1) × Fin 4) : Edge :=
    let x := X w.1
    let y := Y w.1
    if w.2 = 0 then ((x,y),(x,y+1)) else if w.2 = 1 then ((x,y),(x+1,y))
    else if w.2 = 2 then ((x,y+1),(x+1,y+1)) else ((x+1,y),(x+1,y+1))
  have big : 16 ≤ (2:ℕ)^(k+4) :=
    Nat.pow_le_pow_right (n:=2) (by decide) (show 4≤k+4 by omega)
  have hn : 3 ≤ n := by dsimp [n];omega
  have grow : S = A ∪ addedEdges A := by
    dsimp [S,A]
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hn
    rw [show n-1=t+2 by omega,show n-2=t+1 by omega]
    rfl
  have law := parity n (by omega)
  have lit := records k j hj
  have old := conf k j hj
  dsimp only at lit old law
  change ((addedEdges S).filter (fun e : Edge => ¬(e.1.1+e.1.2=l ∨ e.2.1+e.2.2=l))) =
    if j=4 then univ.image edge else ∅
  ext e
  have chart : e ∈ (if j=4 then univ.image edge else ∅) ↔ j=4 ∧
      ∃ i : Fin (2^(k+1)-1),
        (∃ d ∈ branchDirs (1,-1), mkEdge (X i,Y i+1) ((X i,Y i+1)+d) = e) ∨
        (∃ d ∈ branchDirs (-1,1), mkEdge (X i+1,Y i) ((X i+1,Y i)+d) = e) := by
    by_cases eq : j=4
    · rw [if_pos eq,mem_image,and_iff_right eq]
      constructor
      · rintro ⟨⟨i,c⟩,_,h⟩
        exact ⟨i,(square _ _ e).mp ⟨c,h⟩⟩
      · rintro ⟨i,h⟩
        obtain ⟨c,hc⟩ := (square _ _ e).mpr h
        exact ⟨(i,c),mem_univ _,hc⟩
    · simp [eq]
  rw [chart,mem_filter]
  constructor
  · rintro ⟨he,off⟩
    have free := (mem_filter.mp he).1
    obtain ⟨p,hp,fan⟩ := mem_biUnion.mp (mem_filter.mp free).1
    dsimp only at fan
    split at fan
    case isFalse => simp at fan
    next act =>
      obtain ⟨u,hu,choices⟩ := mem_biUnion.mp fan
      obtain ⟨d,hd,rfl⟩ := mem_image.mp choices
      have turn := List.mem_toFinset.mp hd
      obtain ⟨one,nz,a,b⟩ := act
      have absent := OMA.R_oeis_a194443_R2.freshOfFree grow law.1 one nz a b hu turn free
      obtain ⟨z,hz⟩ := card_eq_one.mp one
      have near : neighbors S p = {u} := by
        have tmp := hu
        rw [hz,mem_singleton] at tmp
        rwa [tmp]
      have depth : l ≤ p.1+p.2+2 := old p hp absent one nz a b
      have cap : p.1+p.2 ≤ l ∧ (p.1+p.2)%2=l%2 := law.2 p hp absent nz u hu
      have gap : p.1+p.2+2=l := by
        unfold mkEdge at off
        split at off <;> dsimp only at off <;> omega
      obtain ⟨eq,i,h⟩ := (lit p u).mp ⟨gap,nz,a,b,absent,near⟩
      refine ⟨eq,i,?_⟩
      change d ∈ branchDirs (p-u) at turn
      rcases h with ⟨rfl,c⟩|⟨rfl,c⟩
      · rw [c] at turn
        exact .inl ⟨d,turn,rfl⟩
      · rw [c] at turn
        exact .inr ⟨d,turn,rfl⟩
  · rintro ⟨eq,i,h⟩
    rcases h with ⟨d,hd,rfl⟩|⟨d,hd,rfl⟩
    · let p : Point := (X i,Y i+1)
      let u : Point := p-(1,-1)
      have inc : p-u=(1,-1) := sub_sub_cancel _ _
      obtain ⟨gap,nz,a,b,_,near⟩ := (lit p u).mpr ⟨eq,i,.inl ⟨rfl,inc⟩⟩
      exact delayed gap nz a b near (.inl rfl) inc hd
    · let p : Point := (X i+1,Y i)
      let u : Point := p-(-1,1)
      have inc : p-u=(-1,1) := sub_sub_cancel _ _
      obtain ⟨gap,nz,a,b,_,near⟩ := (lit p u).mpr ⟨eq,i,.inr ⟨rfl,inc⟩⟩
      exact delayed gap nz a b near (.inr rfl) inc hd

end OMA.R_oeis_a194443_R2_H2_R1
