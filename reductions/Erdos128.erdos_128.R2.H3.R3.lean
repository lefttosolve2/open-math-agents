import OMAReductions.R_Erdos128_erdos_128_R2

/-
# The degree distribution outside a minimum half of a triangle-free graph

Write d_S(x) for the number of neighbors of x in S. For any minimum
h-set S and any nonempty set L outside S with all d_S(y) ≤ q, the
first lemma asks for

    2 e(S) + sum_{y in L} d_S(y) ≤ h q + 2^|L| |L|².

This is a block exchange estimate. It does not assume the sparse-half
conjecture, or even that h is half the graph order.

In the second step, an arbitrary fixed number r of the smallest crossing
degrees can be controlled simultaneously. At order 100k each edge of an
edge-minimal obstruction lies in a 50k-set S with exactly 200k²+1
edges. In increasing order, the j-th outside degree into S is at least
8k + ceil(4j/25) up to j = r. In particular at most six outsiders can
have 8k+1 neighbors in S, at most twelve can have 8k+2 or fewer, and so on.

The proof uses the balanced blowup and structural theorems of @iskamag
in the parent R2, followed by edge minimization on the enlarged vertex set.
The low-degree vertex has a large independent fiber even after edge deletion.
-/

namespace OMA.R_Erdos128_erdos_128_R2_H3_R3

open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R2
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.CliqueFree 3 → ∀ S : Finset V,
    (∀ T : Finset V, #T = #S →
      (G.induce (S : Set V)).edgeSet.ncard ≤ (G.induce (T : Set V)).edgeSet.ncard) →
    ∀ L : Finset V, L.Nonempty → Disjoint L S → ∀ q : ℕ,
      (∀ y ∈ L, #(S.filter (G.Adj y)) ≤ q) →
      (∑ x ∈ S, #(S.filter (G.Adj x))) + (∑ y ∈ L, #(S.filter (G.Adj y))) ≤
        #S*q + 2^#L * (#L * #L)

/-- A single finite choice of r suffices. The ordering condition is given
without sorting, by testing arbitrary subsets L of the outside vertices. -/
def H2 : Prop :=
  ∃ r : ℕ, 13 ≤ r ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ),
    let n := Fintype.card V
    n = 100*k → 2^r * (r*r) ≤ k → G.CliqueFree 3 →
    73*n^2 < 800*G.edgeSet.ncard → 500000*G.edgeSet.ncard < 99999*n^2 →
    (∀ I : Set V, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (∃ I : Finset V, r ≤ #I ∧ G.IsIndepSet (I : Set V) ∧
      ∀ v ∈ I, 3*(G.neighborSet v).ncard ≤ n) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬G.Adj a c ∧ ¬G.Adj a d ∧ ¬G.Adj b c ∧ ¬G.Adj b d) →
    (∀ x y : V, G.Adj x y → ∃ S : Finset V, x ∈ S ∧ y ∈ S ∧ #S = 50*k ∧
      (G.induce (S : Set V)).edgeSet.ncard = 200*k^2+1 ∧
      (∀ u ∈ S, ∀ v ∉ S, #(S.filter (G.Adj u)) ≤ #((S.erase u).filter (G.Adj v))) ∧
      (∀ L : Finset V, L.Nonempty → Disjoint L S → #L ≤ r →
        ∃ v ∈ L, 200*k + 4*#L ≤ 25*#(S.filter (G.Adj v)))) →
    ∃ T : Finset V, #T = 50*k ∧ (G.induce (T : Set V)).edgeSet.ncard ≤ 200*k^2



lemma induce_le {V : Type} (G : SimpleGraph V) {A B : Finset V} (h : A ⊆ B) :
    (G.induce (A : Set V)).edgeSet.ncard ≤ (G.induce (B : Set V)).edgeSet.ncard := by
  rw [← Nat.mul_le_mul_left_iff (by decide : 0 < 2), two_mul_induce_edgeSet_ncard,
    two_mul_induce_edgeSet_ncard]
  exact (sum_le_sum (s := A) (fun x _ => card_le_card (filter_subset_filter (G.Adj x) h))).trans
    (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _))

variable {V : Type} [Fintype V]

lemma critical_half (G : SimpleGraph V)
    (hbad : ∀ U : Set V, 2 * U.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce U).edgeSet.ncard > Fintype.card V ^ 2)
    (hmin : ∀ H : SimpleGraph V, H ≤ G → H.edgeSet.ncard < G.edgeSet.ncard →
      ∃ U : Set V, 2 * U.ncard + 1 ≥ Fintype.card V ∧
        50 * (H.induce U).edgeSet.ncard ≤ Fintype.card V ^ 2)
    {x y : V} (hxy : G.Adj x y) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧ x ∈ S ∧ y ∈ S ∧
      (G.induce (S : Set V)).edgeSet.ncard = Fintype.card V ^ 2 / 50 + 1 := by
  let H := G.deleteEdges {s(x,y)}
  have less : H.edgeSet.ncard < G.edgeSet.ncard := by
    dsimp [H]
    rw [edgeSet_deleteEdges]
    have h := Set.ncard_sdiff_singleton_add_one ((G.mem_edgeSet).mpr hxy)
    omega
  obtain ⟨U,hU,hcount⟩ := hmin H (deleteEdges_le _) less
  obtain ⟨S,hS,hs⟩ := Finset.exists_subset_card_eq
    (show Fintype.card V / 2 ≤ U.toFinset.card by rw [← Set.ncard_eq_toFinset_card']; omega)
  have hh := induce_le H hS
  rw [Set.coe_toFinset] at hh
  have hb := hbad (S : Set V) (by rw [Set.ncard_coe_finset]; omega)
  have hex : ∃ e, e ∈ (G.induce (S : Set V)).edgeSet ∧ e ∉ (H.induce (S : Set V)).edgeSet := by
    by_contra! hn
    have := Set.ncard_le_ncard (show (G.induce (S : Set V)).edgeSet ⊆
        (H.induce (S : Set V)).edgeSet from fun e he => hn e he)
    omega
  obtain ⟨e,he,hne⟩ := hex
  have unique (e : Sym2 (S : Set V)) (hg : e ∈ (G.induce (S : Set V)).edgeSet)
      (hh' : e ∉ (H.induce (S : Set V)).edgeSet) : e.map Subtype.val = s(x,y) := by
    induction e using Sym2.ind with
    | _ u v =>
      by_contra h
      exact hh' (show H.Adj u.val v.val from deleteEdges_adj.mpr ⟨hg,h⟩)
  have hsub : (G.induce (S : Set V)).edgeSet ⊆ insert e (H.induce (S : Set V)).edgeSet := by
    intro f hf
    by_cases hf' : f ∈ (H.induce (S : Set V)).edgeSet
    · exact Set.mem_insert_of_mem _ hf'
    · exact Set.mem_insert_iff.mpr (.inl (Sym2.map.injective Subtype.val_injective
        ((unique f hf hf').trans (unique e he hne).symm)))
  have hle := (Set.ncard_le_ncard hsub).trans (Set.ncard_insert_le _ _)
  refine ⟨S,hs,?_,?_,by omega⟩
  all_goals
    have heq := unique e he hne
    clear hsub he hne hle
    induction e using Sym2.ind with
    | _ u v =>
      change s(u.val,v.val) = s(x,y) at heq
      have hu : u.val ∈ S := u.property
      have hv : v.val ∈ S := v.property
      rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption

lemma minimal (G : SimpleGraph V)
    (hbad : ∀ U : Set V, 2 * U.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce U).edgeSet.ncard > Fintype.card V ^ 2) :
    ∃ H : SimpleGraph V, H ≤ G ∧
      (∀ U : Set V, 2 * U.ncard + 1 ≥ Fintype.card V →
        50 * (H.induce U).edgeSet.ncard > Fintype.card V ^ 2) ∧
      ∀ x y : V, H.Adj x y → ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
        x ∈ S ∧ y ∈ S ∧ (H.induce (S : Set V)).edgeSet.ncard = Fintype.card V ^ 2 / 50 + 1 := by
  let p (m : ℕ) := ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeSet.ncard = m ∧
    ∀ U : Set V, 2 * U.ncard + 1 ≥ Fintype.card V →
        50 * (H.induce U).edgeSet.ncard > Fintype.card V ^ 2
  have ex : ∃ m, p m := ⟨_,G,le_rfl,rfl,hbad⟩
  obtain ⟨H,hle,he,hb⟩ := Nat.find_spec ex
  refine ⟨H,hle,hb,fun _ _ hxy => critical_half H hb ?_ hxy⟩
  intro K hk hlt
  by_contra! bad
  exact (Nat.find_min ex (hlt.trans_eq he)) ⟨K,hk.trans hle,rfl,bad⟩


lemma swap_degree {V : Type} {G : SimpleGraph V} {S : Finset V}
    (hopt : ∀ T : Finset V, #T = #S →
      (G.induce (S : Set V)).edgeSet.ncard ≤ (G.induce (T : Set V)).edgeSet.ncard)
    (x : V) (hx : x ∈ S) (y : V) (hout : y ∉ S) :
    #(S.filter (G.Adj x)) ≤ #((S.erase x).filter (G.Adj y)) := by
  let T := insert y (S.erase x)
  have ht : #T = #S := by
    rw [show T = insert y (S.erase x) by rfl, card_insert_of_notMem
      (fun e => hout (mem_erase.mp e).2), card_erase_of_mem hx]
    have := card_pos.mpr ⟨x,hx⟩
    omega
  have left := induce_edgeSet_ncard_sdiff_indep G (singleton_subset_iff.mpr hx)
    (by simp)
  have right := induce_edgeSet_ncard_sdiff_indep G
    (singleton_subset_iff.mpr (show y ∈ T from mem_insert_self _ _)) (by simp)
  have ht' : T \ {y} = S.erase x := by
    ext z
    simp only [T,mem_sdiff,mem_insert,mem_singleton,mem_erase]
    grind
  rw [sdiff_singleton_eq_erase,sum_singleton] at left
  rw [ht',sum_singleton] at right
  have he : T.filter (G.Adj y) = (S.erase x).filter (G.Adj y) := by
    ext z
    simp only [T,mem_filter,mem_insert]
    constructor
    · rintro ⟨h,ha⟩
      exact ⟨h.resolve_left ha.ne.symm,ha⟩
    · exact fun h => ⟨Or.inr h.1,h.2⟩
  rw [he] at right
  have := hopt T ht
  omega

lemma outside_order {V : Type} (hp : H1) (G : SimpleGraph V) (htf : G.CliqueFree 3)
    (k r : ℕ) (hk : 2^r * (r*r) ≤ k)
    (S : Finset V) (hs : #S = 50*k)
    (ht : (G.induce (S : Set V)).edgeSet.ncard = 200*k^2+1)
    (hopt : ∀ T : Finset V, #T = #S →
      (G.induce (S : Set V)).edgeSet.ncard ≤ (G.induce (T : Set V)).edgeSet.ncard)
    (L : Finset V) (hne : L.Nonempty) (hd : Disjoint L S) (hl : #L ≤ r) :
    ∃ v ∈ L, 200*k + 4*#L ≤ 25*#(S.filter (G.Adj v)) := by
  have sumS := two_mul_induce_edgeSet_ncard G S
  rw [ht] at sumS
  have low (y : V) (hy : y ∈ L) : 8*k+1 ≤ #(S.filter (G.Adj y)) := by
    by_contra! h
    have all (x : V) (hx : x ∈ S) : #(S.filter (G.Adj x)) ≤ 8*k :=
      (swap_degree hopt x hx y (disjoint_left.mp hd hy)).trans
        ((card_le_card (filter_subset_filter (G.Adj y) (erase_subset x S))).trans (by omega))
    have bound := sum_le_card_nsmul S (fun x => #(S.filter (G.Adj x))) (8*k) all
    rw [smul_eq_mul,hs] at bound
    nlinarith only [bound,sumS]
  obtain ⟨v,hv,hq⟩ := exists_max_image L (fun y => #(S.filter (G.Adj y))) hne
  refine ⟨v,hv,?_⟩
  have h := hp V G htf S hopt L hne hd _ hq
  have err : 2^#L * (#L * #L) ≤ k :=
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hl) (Nat.mul_le_mul hl hl)).trans hk
  have bound := sum_le_sum low
  rw [sum_const,smul_eq_mul] at bound
  rw [← sumS,hs] at h
  by_contra! hlt
  have hmul := Nat.mul_le_mul_left (2*k) (show 25*#(S.filter (G.Adj v)) + 1 ≤ 200*k + 4*#L by omega)
  nlinarith only [hmul,h,bound,err,Nat.zero_le #L,Nat.zero_le k]

lemma order_six (hp : H1) (G : SimpleGraph V) (htf : G.CliqueFree 3)
    (k : ℕ) (hk : 6272 ≤ k) (S : Finset V) (hs : #S = 50*k)
    (ht : (G.induce (S : Set V)).edgeSet.ncard = 200*k^2+1)
    (hopt : ∀ T : Finset V, #T = #S →
      (G.induce (S : Set V)).edgeSet.ncard ≤ (G.induce (T : Set V)).edgeSet.ncard) :
    #(Sᶜ.filter (fun y => #(S.filter (G.Adj y)) ≤ 8*k+1)) ≤ 6 := by
  by_contra! h
  obtain ⟨L,hl,hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
  have hd : Disjoint L S :=
    disjoint_left.mpr fun y hy => mem_compl.mp (mem_filter.mp (hl hy)).1
  obtain ⟨v,hv,hb⟩ := outside_order hp G htf k 7 hk S hs ht hopt L
    (card_pos.mp (by omega)) hd (by omega)
  have := (mem_filter.mp (hl hv)).2
  omega

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2.H3 := by
  intro hp residual V _ G hn _ _ _ _ _ _ hlow hbad htf
  obtain ⟨r,hr,hcore⟩ := residual
  obtain ⟨a,ha⟩ := hlow
  let b := 2^r * (r*r) + r
  let m := 50*b
  let k := Fintype.card V * b
  have hb : r ≤ b := by dsimp [b]; omega
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hk : 2^r * (r*r) ≤ k := by
    have hm' := Nat.mul_le_mul_right b (show 1 ≤ Fintype.card V by omega)
    rw [one_mul] at hm'
    change 2^r * (r*r) ≤ Fintype.card V * b
    exact le_trans (Nat.le_add_right _ _) hm'
  obtain ⟨M,hmadj,hmt,hmb,_,hmdeg⟩ := blowup_counterexample G htf hbad m hm
  obtain ⟨H,hle,hbH,hedges⟩ := minimal M hmb
  have ht := CliqueFree.anti hle hmt
  have hcard : Fintype.card (V × Fin (2*m)) = 100*k := by
    rw [Fintype.card_prod,Fintype.card_fin]
    dsimp [k,m]
    ring
  have hI : ∃ I : Finset (V × Fin (2*m)), r ≤ #I ∧ H.IsIndepSet (I : Set (V × Fin (2*m))) ∧
      ∀ v ∈ I, 3*(H.neighborSet v).ncard ≤ Fintype.card (V × Fin (2*m)) := by
    let I := ({a} : Finset V) ×ˢ (univ : Finset (Fin (2*m)))
    refine ⟨I,?_,?_,?_⟩
    · rw [show I = ({a} : Finset V) ×ˢ univ by rfl,card_product,card_singleton,one_mul,
        card_univ,Fintype.card_fin]
      dsimp [m]
      omega
    · rintro ⟨x,i⟩ hx ⟨y,j⟩ hy _ adj
      have xx : x = a := mem_singleton.mp (mem_product.mp hx).1
      have yy : y = a := mem_singleton.mp (mem_product.mp hy).1
      exact ((hmadj x i y j).mp (hle adj)).ne (xx.trans yy.symm)
    · rintro ⟨x,i⟩ hx
      have xx : x = a := mem_singleton.mp (mem_product.mp hx).1
      subst x
      have hsub : H.neighborSet (a,i) ⊆ M.neighborSet (a,i) := fun _ h => hle h
      apply (Nat.mul_le_mul_left 3 (Set.ncard_le_ncard hsub)).trans
      rw [hmdeg,Fintype.card_prod,Fintype.card_fin]
      nlinarith only [Nat.mul_le_mul_left (2*m) ha]
  have hfamily (x y) (hxy : H.Adj x y) := hedges x y hxy
  obtain ⟨T,hsize,hcost⟩ := hcore _ H k hcard hk ht (eight_hundred_mul_edges_gt H ht hbH)
    (five_hundred_thousand_mul_edges_lt H ht hbH) (five_mul_indep_lt_two_mul_card H ht hbH)
    hI (exists_fourCycle H ht hbH) (exists_fiveCycle H ht hbH) (exists_induced_twoK2 H ht hbH)
    (by
      intro x y hxy
      obtain ⟨S,hs,hx,hy,he⟩ := hfamily x y hxy
      have hs' : #S = 50*k := by omega
      have he' : (H.induce (S : Set (V × Fin (2*m)))).edgeSet.ncard = 200*k^2+1 := by
        rw [he,hcard,show (100*k)^2 = 50*(200*k^2) by ring]
        omega
      have hopt (U : Finset (V × Fin (2*m))) (hu : #U = #S) :
          (H.induce (S : Set (V × Fin (2*m)))).edgeSet.ncard ≤
            (H.induce (U : Set (V × Fin (2*m)))).edgeSet.ncard := by
        have hh := hbH (U : Set (V × Fin (2*m))) (by rw [Set.ncard_coe_finset]; omega)
        omega
      exact ⟨S,hx,hy,hs',he',swap_degree hopt,outside_order hp H ht k r hk S hs' he' hopt⟩)
  have hh := hbH (T : Set (V × Fin (2*m))) (by rw [Set.ncard_coe_finset]; omega)
  rw [hcard] at hh
  nlinarith only [hh,hcost]

end OMA.R_Erdos128_erdos_128_R2_H3_R3
