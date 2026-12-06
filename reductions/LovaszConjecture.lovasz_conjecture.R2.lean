import FormalConjectures.Wikipedia.LovaszConjecture
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-! Lift a Hamiltonian path across complete bipartite connections between equal fibers.
Hall's theorem gives the regular base graph a permutation along edges. Splice
its cycles into a spanning path until every base vertex occurs once per fiber
vertex, then give distinct labels to its occurrences. -/
-- Credit: @magnusbjorklof
namespace OMA.R_LovaszConjecture_lovasz_conjecture_R2
open Finset SimpleGraph LovaszConjecture

section Lifting
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem neighbor_permutation {d : ℕ} (hd : 0<d) (hreg : G.IsRegularOfDegree d) :
    ∃ e : Equiv.Perm V, ∀ x, G.Adj x (e x) := by
  classical
  have hall (s : Finset V) : s.card ≤ (s.biUnion (fun x => G.neighborFinset x)).card := by
    let t := s.biUnion (fun x => G.neighborFinset x)
    apply (mul_le_mul_iff_left₀ hd).mp
    apply Finset.card_mul_le_card_mul G.Adj (s:=s) (t:=t)
    · intro a ha
      have sub : G.neighborFinset a ⊆ t.bipartiteAbove G.Adj a := by
        intro b hb
        exact (mem_bipartiteAbove G.Adj).mpr ⟨mem_biUnion.mpr ⟨a,ha,hb⟩,(G.mem_neighborFinset a b).mp hb⟩
      exact (show (G.neighborFinset a).card=d from hreg a) ▸ card_le_card sub
    · intro b _
      have sub : s.bipartiteBelow G.Adj b ⊆ G.neighborFinset b := by
        intro a ha
        exact (G.mem_neighborFinset b a).mpr ((mem_bipartiteBelow G.Adj).mp ha).2.symm
      exact (card_le_card sub).trans_eq (hreg b)
  obtain ⟨f,hf,hadj⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun x => G.neighborFinset x)).mp hall
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf),fun x => (G.mem_neighborFinset ..).mp (hadj x)⟩

omit [DecidableRel G.Adj] in
private theorem orbit_chain (e : Equiv.Perm V) (he : ∀ x, G.Adj x (e x)) (x : V) :
    (e.toList x ++ [x]).IsChain G.Adj := by
  let L := e.toList x
  have hs : x ∈ e.support := Equiv.Perm.mem_support.mpr (fun h => G.loopless.irrefl x (by simpa only [h] using he x))
  have hl : 0<L.length := e.length_toList_pos_of_mem_support x hs
  have hz : L[0]=x := e.toList_getElem_zero x hs
  change (L++[x]).IsChain G.Adj
  rw [List.isChain_iff_getElem]
  intro i hi
  have hi' : i<L.length := by simpa using hi
  have mem : L[i] ∈ L := List.getElem_mem hi'
  have step := e.next_toList_eq_apply x L[i] mem
  rw [List.next_getElem L (e.nodup_toList x) i hi'] at step
  rw [List.getElem_append_left hi']
  by_cases hn : i+1<L.length
  · rw [List.getElem_append_left hn]
    have st : L[i+1]=e L[i] := by simpa only [Nat.mod_eq_of_lt hn] using step
    rw [st]; exact he _
  · have eq : i+1=L.length := by omega
    have st : x=e L[i] := by simpa only [eq,Nat.mod_self,hz] using step
    rw [List.getElem_append_right (by omega)]
    simpa [eq,←st] using he L[i]

omit [Fintype V] in
private theorem splice {R : V → V → Prop} {x : V} {L C : List V} (hx : x∈L)
    (start : C.head?=some x) (hL : L.IsChain R) (hC : (C++[x]).IsChain R) :
    ∃ M : List V, M.IsChain R ∧ ∀ y, M.count y=L.count y+C.count y := by
  obtain ⟨a,b,hab⟩ := List.append_of_mem hx
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp start
  subst L
  have orig : (a++[x]++b).IsChain R := by simpa using hL
  have pre : (a++[x]).IsChain R := orig.left_of_append
  have post : ([x]++b).IsChain R := hL.right_of_append
  have cycle : ([x]++(t++[x])).IsChain R := by simpa using hC
  have left := pre.append_overlap cycle (by simp)
  have left' : ((a++(x::t))++[x]).IsChain R := by simpa [List.append_assoc] using left
  have whole := left'.append_overlap post (by simp)
  refine ⟨(a++(x::t))++[x]++b,whole,fun y => ?_⟩
  simp only [List.count_append,List.count_cons]
  split <;> simp_all <;> omega

omit [DecidableRel G.Adj] in
private theorem pad_once (e : Equiv.Perm V) (he : ∀ x, G.Adj x (e x))
    (L : List V) (hL : L.IsChain G.Adj) (hall : ∀ x, x∈L) :
    ∃ M : List V, M.IsChain G.Adj ∧ ∀ x, M.count x=L.count x+1 := by
  classical
  let rel : Setoid V := Equiv.Perm.SameCycle.setoid e
  let Q := Quotient rel
  let : Fintype Q := Fintype.ofFinite _
  let cls : V → Q := Quotient.mk rel
  have aux (s : Finset Q) : ∃ M : List V, M.IsChain G.Adj ∧
      ∀ y, M.count y=L.count y+(if cls y∈s then 1 else 0) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨L,hL,by simp⟩
    | @insert c s hc ih =>
      obtain ⟨M,hm,hcount⟩ := ih
      let x : V := Quotient.out c
      have hclass : cls x=c := Quotient.out_eq c
      let C := e.toList x
      have xs : x ∈ e.support := Equiv.Perm.mem_support.mpr (fun h => G.loopless.irrefl x (by simpa only [h] using he x))
      have cpos := e.length_toList_pos_of_mem_support x xs
      have hhead : C.head?=some x := by rw [List.head?_eq_getElem?]; simp [C,List.getElem?_eq_getElem cpos,e.toList_getElem_zero x xs]
      have hxm : x∈M := List.count_pos_iff.mp (by rw [hcount]; exact Nat.add_pos_left (List.count_pos_iff.mpr (hall x)) _)
      obtain ⟨M',hm',hc'⟩ := splice hxm hhead hm (orbit_chain G e he x)
      refine ⟨M',hm',fun y => ?_⟩
      have mem : y ∈ C ↔ cls y=c := by
        rw [show C=e.toList x from rfl,Equiv.Perm.mem_toList_iff,and_iff_left xs,←hclass,eq_comm]
        exact ⟨fun h => Quotient.sound (s:=rel) h,fun h => Quotient.exact h⟩
      rw [hc',hcount]
      by_cases hy : cls y=c
      · have count := List.count_eq_one_of_mem (e.nodup_toList x) (mem.mpr hy)
        simp [C,hy,hc,count]
      · have count := List.count_eq_zero_of_not_mem (mt mem.mp hy)
        simp [hy,count]
  obtain ⟨M,hM,hcnt⟩ := aux univ
  exact ⟨M,hM,fun x => by simpa using hcnt x⟩

omit [Fintype V] in
private theorem label_word (xs : List V) :
    ∃ B : List (V × ℕ), B.map Prod.fst=xs ∧ B.Nodup ∧
    ∀ x j, (x,j)∈B ↔ j<xs.count x := by
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons a xs ih =>
    obtain ⟨B,hfst,hnd,hmem⟩ := ih
    refine ⟨(a,xs.count a)::B,by simp [hfst],?_,?_⟩
    · simp [hnd,hmem]
    · intro x j
      simp only [List.mem_cons,Prod.mk.injEq,hmem,List.count_cons]
      by_cases ax : a=x
      · subst a; simp; omega
      · simp [ax,Ne.symm ax]

/-- Every graph containing the cross-fiber edges over a traceable, positive-degree
regular quotient is traceable when all fibers have the same finite positive size. -/
theorem lift_uniform {U : Type} [DecidableEq U] {d m : ℕ} (hd : 0<d) (hm : 0 < m) (hreg : G.IsRegularOfDegree d)
    (hpath : HasHamiltonianPath G) (H : SimpleGraph U) (E : (V × Fin m) ≃ U)
    (cross : ∀ a b : V × Fin m, G.Adj a.1 b.1 → H.Adj (E a) (E b)) : HasHamiltonianPath H := by
  classical
  obtain ⟨e,he⟩ := neighbor_permutation G hd hreg
  obtain ⟨a,b,p,hp⟩ := hpath
  have words (k : ℕ) : ∃ L : List V, L.IsChain G.Adj ∧ ∀ x, L.count x=k+1 := by
    induction k with
    | zero => exact ⟨p.support,p.isChain_adj_support,hp⟩
    | succ k ih =>
      obtain ⟨L,hL,hk⟩ := ih
      obtain ⟨M,hM,inc⟩ := pad_once G e he L hL (fun x => List.count_pos_iff.mp (by rw [hk]; omega))
      exact ⟨M,hM,fun x => by rw [inc,hk]⟩
  obtain ⟨L,hL,hcnt⟩ := words (m-1)
  have counts (x : V) : L.count x=m := by rw [hcnt]; omega
  obtain ⟨B,hfst,hnd,hmem⟩ := label_word L
  let castLabel (t : {x // x∈B}) : V × Fin m :=
    (t.1.1,⟨t.1.2,by rw [←counts t.1.1]; exact (hmem ..).mp t.2⟩)
  let colored := B.attach.map castLabel
  have uncolor : colored.map Prod.fst=L := by
    calc
      _ = (B.attach.map Subtype.val).map Prod.fst := by simp [colored,castLabel,List.map_map,Function.comp_def]
      _ = _ := by
        have hv : B.attach.map Subtype.val=B := B.attach_map_subtype_val
        rw [hv,hfst]
  have colored_chain : (colored.map E).IsChain H.Adj := by
    rw [List.isChain_map]
    rw [←uncolor,List.isChain_map] at hL
    exact hL.imp (fun a b hab => cross a b hab)
  have inj : Function.Injective castLabel := by
    intro x y heq
    apply Subtype.ext
    refine Prod.ext (show x.1.1=y.1.1 from congrArg (fun z : V × Fin m => z.1) heq) ?_
    exact congrArg (fun z : V × Fin m => (z.2:ℕ)) heq
  have nd : colored.Nodup := (hnd.attach).map inj
  have allv (x : V × Fin m) : x∈colored := by
    have mem : (x.1,(x.2:ℕ)) ∈ B := (hmem ..).mpr (by rw [counts]; exact x.2.isLt)
    exact List.mem_map.mpr ⟨⟨_,mem⟩,List.mem_attach ..,by rfl⟩
  have ne : colored≠[] := by have := allv (a,⟨0,hm⟩); rintro eq; simp [eq] at this
  have allU (u : U) : u∈colored.map E := List.mem_map.mpr ⟨_,allv (E.symm u),E.apply_symm_apply u⟩
  let walk := SimpleGraph.Walk.ofSupport (colored.map E) (by simpa using ne) colored_chain
  refine ⟨_,_,walk,fun x => ?_⟩
  rw [show walk.support=colored.map E by simp [walk]]
  exact List.count_eq_one_of_mem (nd.map E.injective) (allU x)


/-- In a smallest counterexample no two different vertices have the same
open neighborhood. Such classes have equal size, and every edge of their
quotient lifts to a complete bipartite graph. -/
theorem lift_twins (conn : G.Connected) (trans : IsVertexTransitive G)
    (twins : ¬Function.Injective G.neighborSet)
    (smaller : ∀ {U : Type} [Fintype U] [DecidableEq U] (Q : SimpleGraph U) [DecidableRel Q.Adj],
      Fintype.card U<Fintype.card V → Q.Connected → IsVertexTransitive Q → HasHamiltonianPath Q) :
    HasHamiltonianPath G := by
  classical
  let rel := Setoid.ker G.neighborSet
  let U := Quotient rel
  let : Fintype U := Fintype.ofFinite _
  let f : V → U := Quotient.mk rel
  have fs : Function.Surjective f := fun u => ⟨u.out,Quotient.out_eq u⟩
  have rep (x : V) : G.neighborSet (f x).out=G.neighborSet x :=
    Quotient.exact (Quotient.out_eq (f x))
  let Q : SimpleGraph U := G.comap (fun u : U => u.out)
  have left {x y : V} (h : G.neighborSet x=G.neighborSet y) (z : V) :
      G.Adj x z ↔ G.Adj y z := Set.ext_iff.mp h z
  have adj (x y : V) : Q.Adj (f x) (f y) ↔ G.Adj x y := by
    change G.Adj (f x).out (f y).out ↔ G.Adj x y
    rw [left (rep x),G.adj_comm x, left (rep y),G.adj_comm]
  have preserves (g : G ≃g G) (x y : V) (h : G.neighborSet x=G.neighborSet y) :
      G.neighborSet (g x)=G.neighborSet (g y) := by
    ext z
    obtain ⟨w,rfl⟩ := g.toEquiv.surjective z
    change G.Adj (g x) (g w) ↔ G.Adj (g y) (g w)
    simpa only [g.map_rel_iff] using left h w
  have faithful (g : G ≃g G) (x y : V) : rel x y ↔ rel (g x) (g y) := by
    refine ⟨preserves g x y,fun h => ?_⟩
    simpa using preserves g.symm (g x) (g y) h
  let act (g : G ≃g G) : Equiv.Perm U := Quotient.congr g.toEquiv (faithful g)
  have ac (g : G ≃g G) (x : V) : act g (f x)=f (g x) := rfl
  have lift (u v : U) : ∃ g : G ≃g G, act g u=v := by
    obtain ⟨x,rfl⟩ := fs u
    obtain ⟨y,rfl⟩ := fs v
    obtain ⟨g,hg⟩ := trans x y
    exact ⟨g,by rw [ac,hg]⟩
  have qt : IsVertexTransitive Q := by
    intro u v
    obtain ⟨g,hg⟩ := lift u v
    have isIso {i j : U} : Q.Adj (act g i) (act g j) ↔ Q.Adj i j := by
      obtain ⟨x,rfl⟩ := fs i
      obtain ⟨y,rfl⟩ := fs j
      rw [ac,ac,adj,adj,g.map_rel_iff]
    let iso : Q ≃g Q := { toEquiv := act g, map_rel_iff' := isIso }
    exact ⟨iso,hg⟩
  let hom : G →g Q := ⟨f,fun {x y} h => (adj x y).mpr h⟩
  have qc := conn.map hom fs
  have lt : Fintype.card U<Fintype.card V :=
    Fintype.card_lt_of_surjective_not_injective f fs (fun hi => twins fun _ _ h => hi (Quotient.sound h))
  have path := smaller Q lt qc qt
  obtain ⟨x⟩ := conn.nonempty
  have : Nontrivial V := by
    by_contra! h
    exact twins (fun _ _ _ => Subsingleton.elim _ _)
  obtain ⟨y,hy⟩ := conn.preconnected.exists_adj_of_nontrivial x
  let d := Q.degree (f x)
  have dpos : 0<d := Finset.card_pos.mpr ⟨f y,(Q.mem_neighborFinset ..).mpr ((adj x y).mpr hy)⟩
  have regular : Q.IsRegularOfDegree d := by
    intro i
    obtain ⟨g,hg⟩ := qt i (f x)
    simpa only [card_neighborSet_eq_degree,hg,d] using Fintype.card_congr (g.mapNeighborSet i)
  let fiber (i : U) := {v : V // f v=i}
  let m := Fintype.card (fiber (f x))
  have hm : 0 < m := Fintype.card_pos_iff.mpr ⟨⟨x,rfl⟩⟩
  have equ (i : U) : Nonempty (fiber i ≃ Fin m) := by
    obtain ⟨g,hg⟩ := lift i (f x)
    let e : fiber i ≃ fiber (f x) := Equiv.subtypeEquiv g.toEquiv (by
      intro v
      change f v=i ↔ f (g v)=f x
      rw [←ac,←hg]; exact (act g).injective.eq_iff.symm)
    exact ⟨e.trans (Fintype.equivFin _)⟩
  let F (i : U) : fiber i ≃ Fin m := (equ i).some
  let E : (U × Fin m) ≃ V := (Equiv.sigmaEquivProdOfEquiv F).symm.trans (Equiv.sigmaFiberEquiv f)
  have projection (a : U × Fin m) : f (E a)=a.1 := ((F a.1).symm a.2).property
  exact lift_uniform Q dpos hm regular path G E (fun a b h => (adj ..).mp (by rwa [projection,projection]))

end Lifting

/-- The vertex-primitive case, in which the full automorphism group preserves
no nontrivial system of blocks. -/
def H1 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
  G.Connected → IsVertexTransitive G → Function.Injective G.neighborSet → MulAction.IsPreprimitive (G ≃g G) V →
  HasHamiltonianPath G

/-- The imprimitive case after excluding every spanning uniform enlargement
of a smaller connected vertex-transitive graph of positive degree. Arbitrary
additional edges in or between the fibers are allowed by the exclusion. -/
def H2 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
  G.Connected → IsVertexTransitive G → Function.Injective G.neighborSet → ¬MulAction.IsPreprimitive (G ≃g G) V →
  (∀ r m : ℕ, 1 < r → 1 < m → ∀ (Q : SimpleGraph (Fin r)) [DecidableRel Q.Adj],
    Q.Connected → IsVertexTransitive Q →
    ∀ E : (Fin r × Fin m) ≃ V, ∃ a b : Fin r × Fin m, Q.Adj a.1 b.1 ∧ ¬G.Adj (E a) (E b)) →
  HasHamiltonianPath G

theorem main : H1 → H2 → type_of% @LovaszConjecture.lovasz_conjecture := by
  intro primitive residual
  have covers (n : ℕ) : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], Fintype.card V=n → G.Connected → IsVertexTransitive G →
      HasHamiltonianPath G := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ _ G _ order conn trans
      classical
      by_cases distinct : Function.Injective G.neighborSet
      swap
      · apply lift_twins G conn trans distinct
        intro U _ _ Q _ hlt qc qt
        exact ih (Fintype.card U) (hlt.trans_eq order) Q rfl qc qt
      by_cases prim : MulAction.IsPreprimitive (G ≃g G) V
      · exact primitive G conn trans distinct prim
      by_contra fail
      apply fail
      apply residual G conn trans distinct prim
      intro r m hr hm Q _ qc qt E
      by_contra! h
      have size := Fintype.card_congr E
      simp only [Fintype.card_prod,Fintype.card_fin,order] at size
      have smaller : r<n := by nlinarith [Nat.mul_le_mul_left r (show 2 ≤ m by omega)]
      have qpath := ih r smaller Q (Fintype.card_fin r) qc qt
      let x : Fin r := ⟨0,by omega⟩
      let d := Q.degree x
      have qr : Q.IsRegularOfDegree d := by
        intro y
        obtain ⟨f,hf⟩ := qt y x
        simpa only [card_neighborSet_eq_degree,hf,d] using Fintype.card_congr (f.mapNeighborSet y)
      have : Nontrivial (Fin r) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hr)
      obtain ⟨y,hy⟩ := qc.preconnected.exists_adj_of_nontrivial x
      have hd : 0<d := Finset.card_pos.mpr ⟨y,(Q.mem_neighborFinset x y).mpr hy⟩
      exact fail (lift_uniform Q hd (by omega) qr qpath G E h)
  intro V _ _ G _ conn trans
  exact covers _ G rfl conn trans

end OMA.R_LovaszConjecture_lovasz_conjecture_R2
