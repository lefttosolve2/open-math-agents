import OMAStatements.S_oeis_a255170
import Mathlib


namespace OMA.S_oeis_a255170

def Tree.children : Tree → List Tree
  | .leaf => []
  | .cons h t => h::t.children

noncomputable def Tree.code : Tree → Ordinal.{0}
  | .leaf => 0
  | .cons h t => Ordinal.omega0 ^ h.code + t.code

def Tree.Good : Tree → Prop
  | .leaf => True
  | .cons h t => h.Good ∧ t.Good ∧ ∀ c∈t.children,c.code≤h.code

def Tree.Star (t : Tree) := ∀ x∈t.children, x=Tree.leaf

def q1 (k : ℕ) := {t : Tree | t.Good ∧ t.weight=k}
def q8 (n : ℕ) := {t : Tree | t.Good ∧ t.weight≤n ∧ (t.Star → t.weight=n)}

open Ordinal

theorem qo (t : Tree) (o : Ordinal) (h : ∀ c ∈ t.children, c.code < o) :
    t.code < omega0 ^ o := by
  induction t with
  | leaf => exact opow_pos _ omega0_pos
  | cons a b _ ib =>
    apply isPrincipal_add_omega0_opow o
    · exact (opow_lt_opow_iff_right one_lt_omega0).2 (h a (by simp [Tree.children]))
    · exact ib (fun c hc => h c (by simp [Tree.children, hc]))

theorem qd (h t : Tree) : 0 < (Tree.cons h t).code :=
  lt_of_lt_of_le (opow_pos _ omega0_pos) (le_self_add : omega0 ^ h.code ≤ _ + t.code)

theorem qk {t : Tree} (eq : t.code=0) : t=.leaf := by
  cases t with
  | leaf => rfl
  | cons a b => exact absurd eq (qd a b).ne'

private theorem qy {h t k u : Tree} (g : (Tree.cons h t).Good)
    (eq : (Tree.cons h t).code = (Tree.cons k u).code) : k.code ≤ h.code := by
  by_contra! lt
  have small := qo (.cons h t) k.code (by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact lt
    · exact (g.2.2 c hc).trans_lt lt)
  rw [eq] at small
  exact (not_lt_of_ge (le_self_add : omega0 ^ k.code ≤ _ + u.code)) small

theorem qc {a b : Tree} (ha : a.Good) (hb : b.Good) (eq : a.code=b.code) : a=b := by
  induction a generalizing b with
  | leaf => exact (qk eq.symm).symm
  | cons h t ih it =>
    cases b with
    | leaf => exact absurd eq (qd h t).ne'
    | cons k u =>
      have e := le_antisymm (qy hb eq.symm) (qy ha eq)
      have he := ih ha.1 hb.1 e
      subst k
      have te : t.code=u.code := add_left_cancel eq
      rw [it ha.2.1 hb.2.1 te]

noncomputable def Expr.grade : Expr → Ordinal
  | .atom => 0
  | .power l r => l.grade + omega0 ^ r.grade

theorem qg (e : Expr) : e.value = omega0 ^ (omega0 ^ e.grade) := by
  induction e with
  | atom => simp [Expr.value, Expr.grade]
  | power a b ia ib => rw [Expr.value, ia, ib, ← opow_mul, ← opow_add]; rfl

noncomputable def Tree.graft (l r : Tree) : Tree :=
  match l with
  | .leaf => .cons r .leaf
  | .cons h s => if h.code<r.code then .cons r .leaf else .cons h (s.graft r)

theorem qR (l r : Tree) : r ∈ (l.graft r).children := by
  induction l with
  | leaf => simp [Tree.graft, Tree.children]
  | cons a b _ ib => by_cases h : a.code<r.code <;> simp [Tree.graft, h, Tree.children, ib]

theorem qC (l r : Tree) {x : Tree} (hm : x ∈ (l.graft r).children) :
    x=r ∨ x ∈ l.children := by
  induction l with
  | leaf => simpa [Tree.graft, Tree.children] using hm
  | cons a b _ ib =>
    by_cases h : a.code<r.code
    · exact Or.inl (by simpa [Tree.graft, h, Tree.children] using hm)
    · simp only [Tree.graft, if_neg h, Tree.children, List.mem_cons] at hm ⊢
      rcases hm with rfl | hm
      · exact Or.inr (Or.inl rfl)
      · exact (ib hm).imp_right Or.inr

theorem qK (l r : Tree) (gl : l.Good) (gr : r.Good) : (l.graft r).Good := by
  have one : (Tree.cons r .leaf).Good := ⟨gr, trivial, by simp [Tree.children]⟩
  induction l with
  | leaf => exact one
  | cons a b _ ib =>
    by_cases h : a.code<r.code
    · simpa [Tree.graft, h] using one
    · rw [Tree.graft, if_neg h]
      refine ⟨gl.1, ib gl.2.1, ?_⟩
      intro x hx
      rcases qC b r hx with rfl | hx
      · exact le_of_not_gt h
      · exact gl.2.2 x hx

theorem qL (l r : Tree) (gl : l.Good) : (l.graft r).code = l.code + omega0 ^ r.code := by
  induction l with
  | leaf => simp [Tree.graft, Tree.code]
  | cons a b _ ib =>
    by_cases h : a.code<r.code
    · rw [Tree.graft, if_pos h, add_omega0_opow (qo (.cons a b) r.code (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h
        · exact (gl.2.2 x hx).trans_lt h))]
      simp [Tree.code]
    · rw [Tree.graft, if_neg h, Tree.code, ib gl.2.1, Tree.code, add_assoc]

theorem qQ (t : Tree) : 0 < t.weight := by
  induction t with
  | leaf => decide
  | cons a b ia ib => simp [Tree.weight]; omega

theorem qB (l r : Tree) : (l.graft r).weight ≤ l.weight+r.weight := by
  induction l with
  | leaf => simp [Tree.graft, Tree.weight, Nat.add_comm]
  | cons a b _ ib =>
    by_cases h : a.code<r.code
    · have := qQ a
      simp [Tree.graft, h, Tree.weight]; omega
    · simp [Tree.graft, h, Tree.weight]; omega

theorem qf (l : Tree) : (l.graft .leaf).weight=l.weight+1 := by
  induction l with
  | leaf => rfl
  | cons a b _ ib => simp [Tree.graft, Tree.code, Tree.weight, ib, Nat.add_assoc]

theorem qp (l : Tree) (h : (l.graft .leaf).Star) : l.Star := by
  induction l with
  | leaf => simp [Tree.Star, Tree.children]
  | cons a b _ ib =>
    simp only [Tree.graft, Tree.code, not_lt_zero, if_false] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h x (by simp [Tree.children])
    · exact ib (fun y hy => h y (List.mem_cons_of_mem _ hy)) x hx

noncomputable def Expr.encode : Expr → Tree
  | .atom => .leaf
  | .power l r => l.encode.graft r.encode

theorem qn (e : Expr) : e.encode.Good := by
  induction e with
  | atom => trivial
  | power a b ia ib => exact qK _ _ ia ib

theorem qM (e : Expr) : e.grade=e.encode.code := by
  induction e with
  | atom => rfl
  | power a b ia ib => simp [Expr.grade, Expr.encode, qL _ _ (qn _), ia, ib]

theorem qD (e : Expr) : e.encode.weight ≤ e.leaves := by
  induction e with
  | atom => rfl
  | power a b ia ib => exact (qB _ _).trans (Nat.add_le_add ia ib)

theorem qH (e : Expr) (h : e.encode.Star) : e.encode.weight=e.leaves := by
  induction e with
  | atom => rfl
  | power a b ia ib =>
    have rb := h _ (qR a.encode b.encode)
    have bs : b.encode.Star := by rw [rb]; simp [Tree.Star, Tree.children]
    change (a.encode.graft b.encode).Star at h
    rw [rb] at h
    have be := ib bs
    rw [rb] at be
    change (a.encode.graft b.encode).weight=a.leaves+b.leaves
    rw [rb, qf, ia (qp _ h), ← be]
    rfl

private theorem q3 (t : Tree) : 0 < t.weight := by
  induction t with
  | leaf => decide
  | cons a b ia ib => simp only [Tree.weight]; omega

private def qb : ℕ → Finset Tree
  | 0 => ∅
  | n+1 => insert .leaf (((qb n) ×ˢ (qb n)).image (fun p => Tree.cons p.1 p.2))

private theorem qG (n : ℕ) (t : Tree) (le : t.weight ≤ n) : t ∈ qb n := by
  induction n generalizing t with
  | zero => have := q3 t; omega
  | succ n ih =>
    cases t with
    | leaf => simp [qb]
    | cons a b =>
      simp only [Tree.weight] at le
      have ap := q3 a
      have bp := q3 b
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ih a (by omega), ih b (by omega)⟩, rfl⟩

private def q0 (n : ℕ) := {t : Tree | t.Good ∧ t.weight ≤ n}

private theorem q4 (n : ℕ) : (q0 n).Finite :=
  (qb n).finite_toSet.subset fun t ht => qG n t ht.2

theorem qP (n : ℕ) : (q8 n).Finite :=
  (q4 n).subset fun _ ht => ⟨ht.1, ht.2.1⟩

private theorem qO (n : ℕ) : (q1 n).Finite :=
  (q4 n).subset fun _ ht => ⟨ht.1, le_of_eq ht.2⟩

private theorem qx (n : ℕ) :
    (q0 n).ncard = ∑ i ∈ Finset.range n, (q1 (i+1)).ncard := by
  induction n with
  | zero =>
    have empty : q0 0 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have le := ht.2
      have pos := q3 t
      omega
    simp [empty]
  | succ n ih =>
    have eq : q0 (n+1) = q0 n ∪ q1 (n+1) := by
      ext t
      change (_ ∧ _) ↔ (_ ∧ _) ∨ (_ ∧ _)
      constructor
      · rintro ⟨g, h⟩
        by_cases q : t.weight ≤ n
        · exact Or.inl ⟨g, q⟩
        · exact Or.inr ⟨g, by omega⟩
      · rintro (⟨g, h⟩ | ⟨g, h⟩)
        · exact ⟨g, by omega⟩
        · exact ⟨g, by omega⟩
    have disj : Disjoint (q0 n) (q1 (n+1)) := by
      rw [Set.disjoint_left]
      intro t ht hu
      have le := ht.2
      have eq := hu.2
      omega
    rw [eq, Set.ncard_union_eq disj (q4 n) (qO _), ih, Finset.sum_range_succ]

private def q2 : ℕ → Tree
  | 0 => .leaf
  | k+1 => .cons .leaf (q2 k)

private theorem q6 (k : ℕ) : (q2 k).weight = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [q2, Tree.weight, ih, Nat.add_comm]

private theorem qq (k : ℕ) : (q2 k).Star := by
  induction k with
  | zero => simp [q2, Tree.Star, Tree.children]
  | succ k ih => simpa [q2, Tree.Star, Tree.children] using ih

private theorem qN (k : ℕ) : (q2 k).Good := by
  induction k with
  | zero => trivial
  | succ k ih =>
    refine ⟨trivial, ih, ?_⟩
    intro x hx
    rw [qq k x hx]

private theorem qF (t : Tree) (h : t.Star) : ∃ k, q2 k = t := by
  induction t with
  | leaf => exact ⟨0, rfl⟩
  | cons a b ia ib =>
    have ha : a = .leaf := h a (by simp [Tree.children])
    have hb : b.Star := fun x hx => h x (by simp [Tree.children,hx])
    obtain ⟨k,hk⟩ := ib hb
    exact ⟨k+1, by rw [q2, hk, ha]⟩

private theorem qr : Function.Injective q2 := by
  intro k m eq
  have ht := congrArg Tree.weight eq
  simpa only [q6, Nat.add_right_cancel_iff] using ht

theorem qv (n : ℕ) (hn : 1 ≤ n) :
    (q8 n).ncard + (n-1) = ∑ i ∈ Finset.range n, (q1 (i+1)).ncard := by
  let omitted := q2 '' (↑(Finset.range (n-1)) : Set ℕ)
  have sub : omitted ⊆ q0 n := by
    rintro _ ⟨k,hk,rfl⟩
    have hk' : k < n-1 := Finset.mem_range.mp hk
    exact ⟨qN k, by rw [q6]; omega⟩
  have eq : q0 n \ omitted = q8 n := by
    ext t
    constructor
    · rintro ⟨ht, notOm⟩
      refine ⟨ht.1, ht.2, ?_⟩
      intro h
      obtain ⟨k,rfl⟩ := qF t h
      have le := ht.2
      rw [q6] at le ⊢
      by_contra ne
      exact notOm ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
    · rintro ⟨good,le,hs⟩
      refine ⟨⟨good,le⟩, ?_⟩
      rintro ⟨k,hk,rfl⟩
      have bound := Finset.mem_range.mp hk
      have e := hs (qq k)
      rw [q6] at e
      omega
  have count := Set.ncard_sdiff_add_ncard_of_subset sub (q4 n)
  rw [eq, qx] at count
  simpa [omitted, Set.ncard_image_of_injective _ qr] using count

theorem qh {a b} (s : SameShape a b) : a.weight = b.weight := by
  induction s with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | cons _ _ h₁ h₂ => simp [Tree.weight, h₁, h₂]
  | swap => simp [Tree.weight]; omega

private noncomputable def place (a : Tree) : Tree → Tree
  | .leaf => .cons a .leaf
  | .cons b t => if a.code < b.code then .cons b (place a t) else .cons a (.cons b t)

private theorem qs (a t x : Tree) :
    x ∈ (place a t).children ↔ x = a ∨ x ∈ t.children := by
  induction t with
  | leaf => simp [place, Tree.children]
  | cons b t _ ih =>
    by_cases p : a.code < b.code
    · simp [place, p, Tree.children, ih, or_left_comm]
    · simp [place, p, Tree.children]

private theorem qJ {a t : Tree} (ga : a.Good) (gt : t.Good) : (place a t).Good := by
  induction t with
  | leaf => exact ⟨ga, trivial, by simp [Tree.children]⟩
  | cons b t _ ih =>
    by_cases p : a.code < b.code
    · rw [place,if_pos p]
      refine ⟨gt.1, ih gt.2.1, ?_⟩
      intro c hc
      rcases (qs _ _ _).mp hc with rfl | h
      · exact p.le
      · exact gt.2.2 c h
    · rw [place,if_neg p]
      refine ⟨ga,gt,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | h
      · exact le_of_not_gt p
      · exact (gt.2.2 c h).trans (le_of_not_gt p)

private theorem qI (a t : Tree) : SameShape (.cons a t) (place a t) := by
  induction t with
  | leaf => exact .refl _
  | cons b t _ ih =>
    rw [place]
    split
    · exact .trans (.swap a b t) (.cons (.refl b) ih)
    · exact .refl _

private theorem qw {a b : Tree} (ga : a.Good) (gb : b.Good) (t : Tree) :
    place a (place b t) = place b (place a t) := by
  by_cases eq : a.code = b.code
  · rw [qc ga gb eq]
  induction t with
  | leaf =>
    change (if a.code < b.code then _ else _) = (if b.code < a.code then _ else _)
    split_ifs <;> first | rfl | (exfalso; order)
  | cons x t _ ih =>
    by_cases ax : a.code < x.code <;> by_cases bx : b.code < x.code
    · simp only [place, ax, bx, if_true, ih]
    · have ab : a.code < b.code := ax.trans_le (le_of_not_gt bx)
      simp only [place, ax, bx, ab, if_true, if_false]
    · have ba : b.code < a.code := bx.trans_le (le_of_not_gt ax)
      simp only [place, ax, bx, ba, if_true, if_false]
    · simp only [place, ax, bx, if_false]
      rcases lt_or_gt_of_ne eq with ab | ba
      · simp [ab,not_lt_of_gt ab]
      · simp [ba,not_lt_of_gt ba]

private noncomputable def q5 : Tree → Tree
  | .leaf => .leaf
  | .cons a t => place (q5 a) (q5 t)

private theorem qa (t : Tree) : (q5 t).Good := by
  induction t with
  | leaf => trivial
  | cons a t ga gt => exact qJ ga gt

private theorem qm (t : Tree) : SameShape t (q5 t) := by
  induction t with
  | leaf => exact .refl _
  | cons a t ia it => exact .trans (.cons ia it) (qI _ _)

private theorem qj {a b : Tree} (s : SameShape a b) : q5 a = q5 b := by
  induction s with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | cons _ _ i j => simp [q5,i,j]
  | swap a b t => exact qw (qa a) (qa b) (q5 t)

private theorem qe {t : Tree} (g : t.Good) : q5 t = t := by
  induction t with
  | leaf => rfl
  | cons a t ia it =>
    rw [q5, ia g.1, it g.2.1]
    cases t with
    | leaf => rfl
    | cons b t =>
      have p := g.2.2 b (by simp [Tree.children])
      simp [place, not_lt_of_ge p]

theorem qE (k : ℕ) : (shapeAt k).ncard = (q1 k).ncard := by
  let f : Tree → UnorderedTree := Quotient.mk shapeRelation
  have eq : f '' q1 k = shapeAt k := by
    ext u
    induction u using Quotient.inductionOn with
    | _ t =>
      constructor
      · rintro ⟨a,ha,e⟩
        exact (congrArg UnorderedTree.weight e).symm.trans ha.2
      · intro h
        exact ⟨q5 t, ⟨qa t,(qh (qm t)).symm.trans h⟩,
          Quotient.sound (qm t).symm⟩
  have inj : Set.InjOn f (q1 k) := by
    intro a ha b hb eq
    have v := qj (Quotient.exact eq : SameShape a b)
    simpa only [qe ha.1, qe hb.1] using v
  rw [←eq, inj.ncard_image]

open Ordinal

theorem q9 (t : Tree) (acc : Expr) : ∃ out : Expr,
    out.leaves+1=acc.leaves+t.weight ∧ out.grade=acc.grade+t.code := by
  induction t generalizing acc with
  | leaf => exact ⟨acc, rfl, (add_zero _).symm⟩
  | cons h s ih is =>
    obtain ⟨root, lr, vr⟩ := ih .atom
    change root.leaves + 1 = 1+h.weight at lr
    change root.grade = 0+h.code at vr
    rw [zero_add] at vr
    obtain ⟨out, lo, vo⟩ := is (.power acc root)
    change out.leaves+1=acc.leaves+root.leaves+s.weight at lo
    change out.grade=(acc.grade+omega0^root.grade)+s.code at vo
    exact ⟨out, by change _ = acc.leaves+(h.weight+s.weight); omega,
      by rw [vo, vr, add_assoc, Tree.code]⟩

private theorem ql (t : Tree) : ∃ e : Expr, e.leaves=t.weight ∧ e.grade=t.code := by
  obtain ⟨e, l, g⟩ := q9 t .atom
  exact ⟨e, by change e.leaves+1=1+t.weight at l; omega, by simpa [Expr.grade] using g⟩

private def q7 : ℕ → Expr
  | 0 => .atom
  | k+1 => .power (q7 k) .atom

private theorem qA (k : ℕ) : (q7 k).leaves=k+1 ∧ (q7 k).grade=(k : Ordinal) := by
  induction k with
  | zero => simp [q7, Expr.leaves, Expr.grade]
  | succ k ih => simp [q7, Expr.leaves, Expr.grade, ih.1, ih.2]

private theorem qt {h s : Tree} (g : (Tree.cons h s).Good)
    (ns : ¬(Tree.cons h s).Star) : 0<h.code := by
  by_contra! le
  apply ns
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact qk (le_antisymm le zero_le)
  · exact qk (le_antisymm ((g.2.2 _ hx).trans le) zero_le)

theorem qi {n : ℕ} {t : Tree} (ht : t ∈ q8 n) :
    ∃ e : Expr, e.leaves=n ∧ e.grade=t.code := by
  obtain ⟨g,le,star⟩ := ht
  by_cases eq : t.weight=n
  · rw [← eq]; apply ql
  have ns : ¬ t.Star := fun h => eq (star h)
  cases t with
  | leaf => exact (ns (by simp [Tree.Star, Tree.children])).elim
  | cons h s =>
    have pos := qt g ns
    let k := n-(Tree.cons h s).weight
    obtain ⟨r,lr,vr⟩ := ql h
    obtain ⟨lk,gk⟩ := qA k
    have small : (k:Ordinal)<omega0^h.code := by
      have power := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.mpr pos)
      rw [opow_one] at power
      exact (natCast_lt_omega0 k).trans_le power
    obtain ⟨out, lo, vo⟩ := q9 s (.power (q7 k) r)
    change out.leaves+1=(q7 k).leaves+r.leaves+s.weight at lo
    change out.grade=((q7 k).grade+omega0^r.grade)+s.code at vo
    refine ⟨out, ?_, ?_⟩
    · rw [lk,lr] at lo
      dsimp [k,Tree.weight] at lo
      change h.weight+s.weight ≤ n at le
      omega
    · rw [vo,gk,vr,add_omega0_opow small]; rfl

noncomputable def qS (t : Tree) : Ordinal := omega0 ^ (omega0 ^ t.code)

theorem qz (n : ℕ) : values n=qS '' q8 n := by
  ext v
  constructor
  · rintro ⟨e,le,rfl⟩
    refine ⟨e.encode, ⟨qn e, le ▸ qD e, ?_⟩, ?_⟩
    · intro h
      exact (qH e h).trans le
    · rw [qg, qM]; rfl
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨e,le,eq⟩ := qi ht
    exact ⟨e,le,by rw [qg,eq]; rfl⟩

theorem qu (n : ℕ) : (values n).ncard=(q8 n).ncard := by
  rw [qz]
  apply Set.InjOn.ncard_image
  intro x hx y hy he
  exact qc hx.1 hy.1 ((opow_right_inj one_lt_omega0).mp
    ((opow_right_inj one_lt_omega0).mp he))

theorem tower_count (n : ℕ) (hn : 1 ≤ n) :
    (values n).ncard+(n-1)=∑ i ∈ Finset.range n, (shapeAt (i+1)).ncard := by
  simpa only [qu, qE] using qv n hn

end OMA.S_oeis_a255170

theorem OMA.solution : type_of% @OMA.S_oeis_a255170.main :=
  OMA.S_oeis_a255170.tower_count
