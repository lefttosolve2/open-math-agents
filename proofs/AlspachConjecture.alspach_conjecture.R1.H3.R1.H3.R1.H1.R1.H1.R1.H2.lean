import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! The odd-order two-Hamilton construction. -/

/- Circulant -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

def Circulant (n : ℕ) [NeZero n] (S : Finset ℕ) : SimpleGraph (Fin n) :=
  circulantGraph {d | d.val ∈ S}

open Classical in
def Realizes {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : Multiset ℕ) : Prop :=
  ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧ lengths C = m

variable {V : Type*} {G H K : SimpleGraph V}

def liftCycle (h : G ≤ K) (c : Cycle G) : Cycle K :=
  ⟨c.base, c.walk.mapLe h, c.isCycle.map (by exact Function.injective_id)⟩

@[simp] theorem lift_edges (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).edges = c.edges := c.walk.edges_mapLe_eq_edges h

@[simp] theorem lift_length (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).length = c.length := c.walk.length_mapLe h

open Classical in
private theorem count_lift [DecidableEq V] (h : G ≤ K) (C : Multiset (Cycle G)) (e : Sym2 V) :
    ((C.map (liftCycle h)).filter fun c => e ∈ c.edges).card =
      (C.filter fun c => e ∈ c.edges).card := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons a s ih => by_cases he : e ∈ a.edges <;> simp [he, ih]

open Classical in
private theorem count_edges [Fintype V] [DecidableEq V] (C : Multiset (Cycle G)) (hc : IsCycleDecomposition G C)
    (e : Sym2 V) : (C.filter fun c => e ∈ c.edges).card = if e ∈ G.edgeSet then 1 else 0 := by
  split_ifs with he
  · exact hc e (mem_edgeFinset.mpr he)
  · suffices C.filter (fun c => e ∈ c.edges) = 0 by simp [this]
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro c hc'
    exact he (c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc').2)

theorem join [Fintype V] [DecidableEq V] {m r : Multiset ℕ} (hg : G ≤ K) (hh : H ≤ K)
    (partition : ∀ e ∈ K.edgeSet, e ∈ H.edgeSet ↔ e ∉ G.edgeSet)
    (a : Realizes G m) (b : Realizes H r) : Realizes K (m + r) := by
  classical
  obtain ⟨A, hA, rfl⟩ := a
  obtain ⟨B, hB, rfl⟩ := b
  refine ⟨A.map (liftCycle hg) + B.map (liftCycle hh), ?_, ?_⟩
  · intro e he
    rw [Multiset.filter_add, Multiset.card_add, count_lift, count_lift,
      count_edges A hA, count_edges B hB]
    have := partition e (mem_edgeFinset.mp he)
    split_ifs <;> tauto
  · simp [lengths, Multiset.map_map]

end TwoHams
end

/- Difference -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

variable {n : ℕ} [NeZero n] {S : Finset ℕ}

def Short (n : ℕ) (S : Finset ℕ) : Prop := ∀ d ∈ S, 0 < d ∧ 2*d < n

def stepEdge (p : Fin n) (d : ℕ) : Sym2 (Fin n) := s(p, p + (d : Fin n))

theorem step_unique {p q : Fin n} {d f : ℕ} (hd : 0 < d ∧ 2*d < n)
    (hf : 0 < f ∧ 2*f < n) (he : stepEdge p d = stepEdge q f) : p = q ∧ d = f := by
  rcases Sym2.eq_iff.mp he with ⟨rfl,h⟩ | ⟨h,h'⟩
  · have hc := congrArg Fin.val (add_left_cancel h)
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show d < n by omega),
      Nat.mod_eq_of_lt (show f < n by omega)] at hc
    exact ⟨rfl,hc⟩
  · have hz : ((f+d : ℕ) : Fin n) = 0 := by
      push_cast
      rw [h, add_assoc] at h'
      exact add_left_cancel (h'.trans (add_zero q).symm)
    have hz' := congrArg Fin.val hz
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show f+d < n by omega), Fin.val_zero] at hz'
    omega

theorem circulant_edge_iff (short : Short n S) (e : Sym2 (Fin n)) :
    e ∈ (Circulant n S).edgeSet ↔ ∃ d ∈ S, ∃ p : Fin n, e = stepEdge p d := by
  induction e using Sym2.ind with
  | h a b =>
    change (a ≠ b ∧ ((a-b).val ∈ S ∨ (b-a).val ∈ S)) ↔ _
    constructor
    · rintro ⟨_,hab|hba⟩
      · exact ⟨_,hab,b,by simp [stepEdge]⟩
      · exact ⟨_,hba,a,by simp [stepEdge]⟩
    · rintro ⟨d,hd,p,he⟩
      obtain ⟨dp,db⟩ := short d hd
      have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
      have nz : (d : Fin n) ≠ 0 := by intro hz; rw [hz] at val; simp at val; omega
      rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩ <;> subst a <;> subst b <;> simp_all

def shift (t : Fin n) : Circulant n S →g Circulant n S where
  toFun x := x+t
  map_rel' := (circulantGraph_adj_translate).mpr

def shiftCycle (t : Fin n) (c : Cycle (Circulant n S)) : Cycle (Circulant n S) :=
  ⟨c.base+t, c.walk.map (shift t), c.isCycle.map (add_left_injective t)⟩

@[simp] theorem shift_length (t : Fin n) (c : Cycle (Circulant n S)) :
    (shiftCycle t c).length = c.length := c.walk.length_map _

private theorem step_shift (p t : Fin n) (d : ℕ) :
    Sym2.map (fun x => x+t) (stepEdge p d) = stepEdge (p+t) d := by
  simp [stepEdge, add_right_comm]

theorem develop (short : Short n S) (c : Cycle (Circulant n S)) (origin : ℕ → Fin n)
    (starter : ∀ e, e ∈ c.edges ↔ ∃ d ∈ S, e = stepEdge (origin d) d) :
    Realizes (Circulant n S) (Multiset.replicate n c.length) := by
  classical
  have shifted (t : Fin n) (e : Sym2 (Fin n)) :
      e ∈ (shiftCycle t c).edges ↔ ∃ d ∈ S, e = stepEdge (origin d+t) d := by
    change e ∈ (c.walk.map (shift t)).edges ↔ _
    rw [Walk.edges_map, List.mem_map]
    constructor
    · rintro ⟨f,hf,rfl⟩
      obtain ⟨d,hd,rfl⟩ := (starter f).mp hf
      exact ⟨d,hd,step_shift ..⟩
    · rintro ⟨d,hd,rfl⟩
      exact ⟨_,(starter _).mpr ⟨d,hd,rfl⟩,step_shift ..⟩
  refine ⟨Finset.univ.val.map (fun t => shiftCycle t c), ?_, ?_⟩
  · intro e he
    obtain ⟨d,hd,p,rfl⟩ := (circulant_edge_iff short e).mp (mem_edgeFinset.mp he)
    rw [Multiset.filter_map, Multiset.card_map]
    change (Finset.univ.filter _).card = 1
    apply Finset.card_eq_one_iff_existsUnique.mpr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, shifted]
    refine ⟨p-origin d, ⟨d, hd, by simp⟩, ?_⟩
    rintro t ⟨f,hf,ht⟩
    obtain ⟨hpos,rfl⟩ := step_unique (short d hd) (short f hf) ht
    rw [hpos]
    abel
  · simp [lengths, Function.comp_def]; rfl

end TwoHams
end

/- Quintuples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

theorem closed_quintuple {n : ℕ} [NeZero n] (d : Fin 5 → ℕ) (di : Function.Injective d)
    (short : ∀ i, 0 < d i ∧ 2*d i < n) (x o : Fin 5 → Fin n)
    (step : ∀ i, s(x i,x (i+1)) = stepEdge (o i) (d i)) :
    Realizes (Circulant n (Finset.univ.image d)) (Multiset.replicate n 5) := by
  classical
  let S := Finset.univ.image d
  let G := Circulant n S
  have sh : Short n S := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact short i
  have adj (i : Fin 5) : G.Adj (x i) (x (i+1)) :=
    (circulant_edge_iff sh _).mpr ⟨_,Finset.mem_image_of_mem d (Finset.mem_univ i),_,step i⟩
  have one (i : Fin 5) : x i ≠ x (i+1) := (adj i).ne
  have two (i : Fin 5) : x i ≠ x (i+1+1) := by
    intro h
    have he : stepEdge (o i) (d i) = stepEdge (o (i+1)) (d (i+1)) := by
      rw [← step, ← step, ← h, Sym2.eq_swap]
    have bad := di (step_unique (short i) (short (i+1)) he).2
    exact (by decide : ∀ j : Fin 5, j ≠ j+1) i bad
  let p : G.Walk (x 0) (x 0) :=
    .cons (adj 0) (.cons (adj 1) (.cons (adj 2) (.cons (adj 3) (.cons (adj 4) .nil))))
  have hc : p.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
    have h01 := one 0
    have h12 := one 1
    have h23 := one 2
    have h34 := one 3
    have h40 := one 4
    have h02 := two 0
    have h13 := two 1
    have h24 := two 2
    have h30 := two 3
    have h41 := two 4
    change x 4 ≠ x 0 at h40
    change x 3 ≠ x 0 at h30
    change x 4 ≠ x 1 at h41
    constructor
    · change [x 1,x 2,x 3,x 4,x 0].Nodup
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil]
      grind
    · exact (by decide : 3 ≤ 5)
  let c : Cycle G := ⟨_,p,hc⟩
  let start := fun k => o (Function.invFun d k)
  apply develop sh c start
  intro e
  change e ∈ [s(x 0,x 1),s(x 1,x 2),s(x 2,x 3),s(x 3,x 4),s(x 4,x 0)] ↔ _
  have src : (∃ i : Fin 5, e = s(x i,x (i+1))) ↔
      ∃ k ∈ S, e = stepEdge (start k) k := by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨d i,Finset.mem_image_of_mem _ (Finset.mem_univ i),by
        simpa only [start, Function.leftInverse_invFun di i] using hi.trans (step i)⟩
    · rintro ⟨k,hk,he⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
      exact ⟨i,by simpa only [start,Function.leftInverse_invFun di i, step] using he⟩
  rw [← src]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (h|h|h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
  · rintro ⟨i,h⟩
    fin_cases i <;> tauto

theorem signed_quintuple {n : ℕ} [NeZero n] (d : Fin 5 → ℕ) (di : Function.Injective d)
    (short : ∀ i, 0 < d i ∧ 2*d i < n) (positive : Fin 5 → Bool)
    (v : Fin 5 → Fin n) (signs : ∀ i, v i = if positive i then (d i : Fin n) else -(d i : Fin n))
    (sum : v 0 + v 1 + v 2 + v 3 + v 4 = 0) :
    Realizes (Circulant n (Finset.univ.image d)) (Multiset.replicate n 5) := by
  let x : Fin 5 → Fin n := ![0, v 0, v 0 + v 1, v 0 + v 1 + v 2, v 0 + v 1 + v 2 + v 3]
  have next (i : Fin 5) : x (i+1) = x i + v i := by
    fin_cases i
    · exact (zero_add _).symm
    · rfl
    · rfl
    · rfl
    · exact sum.symm
  let o := fun i => if positive i then x i else x (i+1)
  apply closed_quintuple d di short x o
  intro i
  cases hp : positive i
  · have hv : v i = -(d i : Fin n) := by simpa [hp] using signs i
    simp [stepEdge,o,hp,next i,hv]
  · have hv : v i = (d i : Fin n) := by simpa [hp] using signs i
    simp [stepEdge,o,hp,next i,hv]

end TwoHams
end

/- Relabel -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def relabelCycle (f : G ≃g H) (c : Cycle G) : Cycle H :=
  ⟨f c.base, c.walk.map f.toHom, c.isCycle.map f.injective⟩

@[simp] theorem relabel_length (f : G ≃g H) (c : Cycle G) :
    (relabelCycle f c).length = c.length := c.walk.length_map _

theorem relabel_edges (f : G ≃g H) (c : Cycle G) (e : Sym2 V) :
    Sym2.map f e ∈ (relabelCycle f c).edges ↔ e ∈ c.edges := by
  change _ ∈ (c.walk.map f.toHom).edges ↔ _
  rw [Walk.edges_map, List.mem_map]
  exact ⟨fun ⟨d,hd,he⟩ => (Sym2.map.injective f.injective he) ▸ hd,
    fun h => ⟨e,h,rfl⟩⟩

theorem relabel [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : G ≃g H) {m : Multiset ℕ} (hm : Realizes G m) : Realizes H m := by
  classical
  obtain ⟨C,hC,rfl⟩ := hm
  refine ⟨C.map (relabelCycle f), ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨u,rfl⟩ := f.surjective x
      obtain ⟨v,rfl⟩ := f.surjective y
      have hg : s(u,v) ∈ G.edgeFinset :=
        mem_edgeFinset.mpr (f.map_rel_iff.mp (mem_edgeFinset.mp he))
      change (Multiset.filter (fun c : Cycle H => Sym2.map f s(u,v) ∈ c.edges) _).card = 1
      rw [Multiset.filter_map, Multiset.card_map]
      simpa only [Function.comp_def, relabel_edges] using hC s(u,v) hg
  · simp [lengths, Multiset.map_map]

end TwoHams
end

/- HamiltonSteps -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

private theorem cycle_graph_ham {n : ℕ} (hn : 3 ≤ n) : Realizes (cycleGraph n) {n} := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  classical
  let c : Cycle (cycleGraph (k+3)) := ⟨_,cycleGraph.cycle k,cycleGraph.isCycle_cycle⟩
  have hc : c.edges.toFinset = (cycleGraph (k+3)).edgeFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      exact mem_edgeFinset.mpr (c.walk.edges_subset_edgeSet (List.mem_toFinset.mp he))
    · have h := (cycleGraph (k+3)).sum_degrees_eq_twice_card_edges
      simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h
      change (k+3)*2 = 2*(cycleGraph (k+3)).edgeFinset.card at h
      rw [List.card_toFinset, List.dedup_eq_self.mpr (show c.edges.Nodup from c.isCycle.edges_nodup)]
      change _ ≤ (cycleGraph.cycle k).edges.length
      rw [Walk.length_edges, cycleGraph.length_cycle]
      omega
  refine ⟨{c}, ?_, ?_⟩
  · intro e he
    have he' : e ∈ (cycleGraph (k+3)).edgeFinset := by
      convert he using 0
      congr!
    have hem : e ∈ c.edges := List.mem_toFinset.mp (hc ▸ he')
    rw [Multiset.filter_singleton, if_pos hem, Multiset.card_singleton]
  · simp [lengths,c, SimpleGraph.Cycle.length]

variable {n : ℕ} [NeZero n]

private theorem coprime_injective {d : ℕ} (hn : d.Coprime n) :
    Function.Injective (fun x : Fin n => (d : Fin n)*x) := by
  intro x y h
  have hmod : d*x.val ≡ d*y.val [MOD n] := by
    have h' := congrArg Fin.val h
    simpa [Nat.ModEq, Fin.val_mul] using h'
  exact Fin.ext ((hmod.cancel_left_of_coprime hn.symm).eq_of_lt_of_lt x.isLt y.isLt)

theorem single_ham {d : ℕ} (hs : 0 < d ∧ 2*d < n) (hd : d.Coprime n) :
    Realizes (Circulant n {d}) {n} := by
  let f := fun x : Fin n => (d : Fin n)*x
  have hi : Function.Injective f := coprime_injective hd
  have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
  have unitVal : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have iffD (x : Fin n) : x.val = d ↔ x = (d : Fin n) := by rw [Fin.ext_iff, val]
  have iffOne (x : Fin n) : x.val = 1 ↔ x = 1 := by rw [Fin.ext_iff, unitVal]
  let iso : cycleGraph n ≃g Circulant n {d} := {
    toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
    map_rel_iff' := by
      intro x y
      change (f x ≠ f y ∧ ((f x-f y).val ∈ ({d} : Finset ℕ) ∨ (f y-f x).val ∈ ({d} : Finset ℕ))) ↔ _
      rw [cycleGraph_adj']
      simp only [Finset.mem_singleton, iffD, iffOne]
      have eq1 (x y : Fin n) : f x - f y = (d : Fin n) ↔ x-y = 1 := by
        change (d : Fin n)*x - (d : Fin n)*y = _ ↔ _
        rw [← mul_sub]
        simpa [f] using (show f (x-y) = f 1 ↔ x-y = 1 from hi.eq_iff)
      rw [eq1,eq1,hi.ne_iff]
      constructor
      · exact And.right
      · intro h
        refine ⟨?_,h⟩
        rintro rfl
        have : (0 : Fin n) = 1 := by simpa using h
        have := congrArg Fin.val this
        simp_all }
  exact relabel iso (cycle_graph_ham (by omega))

theorem join_jumps {S T : Finset ℕ} (hs : Short n (S ∪ T)) (hd : Disjoint S T)
    {a b : Multiset ℕ} (ha : Realizes (Circulant n S) a) (hb : Realizes (Circulant n T) b) :
    Realizes (Circulant n (S ∪ T)) (a+b) := by
  have hS : Short n S := fun d h => hs d (Finset.mem_union_left _ h)
  have hT : Short n T := fun d h => hs d (Finset.mem_union_right _ h)
  apply join (G := Circulant n S) (H := Circulant n T) _ _ _ ha hb
  · intro x y h
    exact ⟨h.1, h.2.imp (Finset.mem_union_left _) (Finset.mem_union_left _)⟩
  · intro x y h
    exact ⟨h.1, h.2.imp (Finset.mem_union_right _) (Finset.mem_union_right _)⟩
  · intro e he
    rw [circulant_edge_iff hS, circulant_edge_iff hT]
    obtain ⟨d,hd',p,rfl⟩ := (circulant_edge_iff hs _).mp he
    constructor
    · rintro ⟨u,hu,q,hq⟩ ⟨v,hv,r,hr⟩
      have eq := (step_unique (hT u hu) (hS v hv) (hq.symm.trans hr)).2
      exact Finset.disjoint_left.mp hd hv (eq ▸ hu)
    · intro h
      refine ⟨d,?_,p,rfl⟩
      exact (Finset.mem_union.mp hd').resolve_left (fun hx => h ⟨d,hx,p,rfl⟩)

theorem coprime_hams (S : Finset ℕ) (hs : Short n S) (units : ∀ d ∈ S, d.Coprime n) :
    Realizes (Circulant n S) (Multiset.replicate S.card n) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, by simp [lengths]⟩
    intro e he
    obtain ⟨_,h,_⟩ := (circulant_edge_iff hs _).mp (mem_edgeFinset.mp he)
    simp at h
  | @insert d S h ih =>
    have sub (k) (hk : k ∈ S) : k ∈ insert d S := Finset.mem_insert_of_mem hk
    have hb := ih (fun k hk => hs k (sub k hk)) (fun k hk => units k (sub k hk))
    have ha := single_ham (hs d (Finset.mem_insert_self ..)) (units d (Finset.mem_insert_self ..))
    have same : {d} ∪ S = insert d S := Finset.singleton_union _ _
    simpa [same, h, Multiset.replicate_succ, Multiset.singleton_add] using
      join_jumps (same.symm ▸ hs) (Finset.disjoint_singleton_left.mpr h) ha hb

end TwoHams
end

/- Quadruples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

end TwoHams
end

/- Triples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

end TwoHams
end

/- PrimeOrders -/
section
open SimpleGraph

namespace TwoHams

variable {n : ℕ} [NeZero n]

theorem complement_interval (w : ℕ) (_hw : w ≤ n/2) :
    Circulant n (Finset.Icc (w+1) (n/2)) = (Circulant n (Finset.Icc 1 w))ᶜ := by
  ext u v
  change (u ≠ v ∧ ((u-v).val ∈ Finset.Icc (w+1) (n/2) ∨ (v-u).val ∈ Finset.Icc (w+1) (n/2))) ↔
    u ≠ v ∧ ¬ (u ≠ v ∧ ((u-v).val ∈ Finset.Icc 1 w ∨ (v-u).val ∈ Finset.Icc 1 w))
  simp only [Finset.mem_Icc]
  rcases lt_trichotomy u v with h|rfl|h
  · rw [Fin.coe_sub_iff_lt.mpr h, Fin.coe_sub_iff_le.mpr h.le]
    have := u.isLt
    have : u.val < v.val := h
    omega
  · simp
  · rw [Fin.coe_sub_iff_le.mpr h.le, Fin.coe_sub_iff_lt.mpr h]
    have := v.isLt
    have : v.val < u.val := h
    omega

def ConsecutivePairs (n : ℕ) [NeZero n] := ∀ d : ℕ, 0 < d → 2*(d+1) < n →
  Realizes (Circulant n {d,d+1}) (Multiset.replicate 2 n)

theorem hamTail_of_pairs (odd : Odd n) (pairs : ConsecutivePairs n) {w h : ℕ}
    (total : w+h = n/2) :
    Realizes (Circulant n (Finset.Icc 1 w))ᶜ (Multiset.replicate h n) := by
  rw [← complement_interval w (by omega)]
  induction h using Nat.strong_induction_on generalizing w with
  | h h ih =>
    obtain ⟨k,hk⟩ := odd
    have half : n/2 = k := by omega
    by_cases hz : h = 0
    · have empty : Finset.Icc (w+1) (n/2) = ∅ := by
        apply Finset.Icc_eq_empty_of_lt; omega
      rw [empty,hz]
      simpa using coprime_hams (n := n) ∅ (by simp [Short]) (by simp)
    by_cases one : h = 1
    · have single : Finset.Icc (w+1) (n/2) = {k} := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [single,one,Multiset.replicate_one]
      have unit : k.Coprime n := by
        rw [hk, Nat.coprime_mul_right_add_right]
        exact Nat.coprime_one_right _
      exact single_ham (by omega) unit
    let A : Finset ℕ := {w+1,w+2}
    let B := Finset.Icc (w+3) (n/2)
    have union : A ∪ B = Finset.Icc (w+1) (n/2) := by
      ext d; simp only [A,B,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc]
      omega
    have disj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro d da db
      simp only [A,Finset.mem_insert,Finset.mem_singleton] at da
      have := (Finset.mem_Icc.mp db).1
      change w+3 ≤ d at this
      omega
    have short : Short n (A ∪ B) := by
      rw [union]
      intro d hd
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hd
      omega
    have pair := pairs (w+1) (by omega) (by omega)
    have rest := ih (h-2) (by omega) (w := w+2) (by omega)
    have both := join_jumps short disj pair rest
    rw [union, ← Multiset.replicate_add, show 2+(h-2) = h by omega] at both
    exact both

end TwoHams
end

/- Tables -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

namespace Table

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def follow (u b : V) : List V → Option (G.Walk u b)
  | [] => if h : G.Adj u b then some (.cons h .nil) else none
  | v :: vs => if h : G.Adj u v then (follow v b vs).map (.cons h) else none

def cycle? : List V → Option (Cycle G)
  | [] => none
  | b :: vs => do
    let p ← follow G b b vs
    if h : p.edges.Nodup ∧ ¬ p.Nil ∧ p.support.tail.Nodup then
      return ⟨b,p,by rw [Walk.isCycle_def, Walk.isTrail_def]; simpa only [ne_eq, Walk.eq_nil_iff_nil] using h⟩
    else none

def cycles (rows : List (List V)) := rows.filterMap (cycle? G)

theorem realizes [Fintype V] (rows : List (List V)) (m : Multiset ℕ)
    (coverage : ∀ x y, G.Adj x y →
      ((cycles G rows).filter fun c => decide (s(x,y) ∈ c.edges)).length = 1)
    (sizes : ((cycles G rows).map SimpleGraph.Cycle.length : Multiset ℕ) = m) : Realizes G m := by
  have hc : IsCycleDecomposition G (cycles G rows : Multiset _) := by
    intro e he
    induction e using Sym2.ind with
    | h x y => exact coverage x y (mem_edgeFinset.mp he)
  unfold Realizes
  refine ⟨(cycles G rows : Multiset (Cycle G)), ?_, ?_⟩
  · convert hc using 0
    congr!
  · simpa only [lengths, Multiset.map_coe] using sizes

end Table

end TwoHams
end

/- Starters -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

end TwoHams
end

/- OrbitFamilies -/
section
open SimpleGraph

namespace TwoHams

end TwoHams
end

/- Ancestor -/
section
namespace TwoHams

abbrev rep (k d : ℕ) := Multiset.replicate k d

def parts (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5

def middle (n : ℕ) (a : Multiset ℕ) := a.filter fun x => 6 ≤ x ∧ x < n

def Ancestor (n : ℕ) (a : Multiset ℕ) : Prop :=
  (middle n a).card ≤ 1 ∧
  (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
  (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
  (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
  (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
  (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)

@[simp] theorem sum_parts (x y z : ℕ) : (parts x y z).sum = 3*x + 4*y + 5*z := by
  simp [parts, rep, Nat.mul_comm]

end TwoHams
end

/- Selection -/
section
namespace TwoHams

structure Selection (w p q r d : ℕ) (few other : Prop) where
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  t : ℕ
  u : ℕ
  v : ℕ
  h : ℕ
  p_eq : p = i+t
  q_eq : q = j+u
  r_eq : r = k+v
  d_eq : d = l+h
  size : ℕ
  width : size = w + 3*i + 4*j + 5*k + l
  range : 2 ≤ size ∧ size ≤ 8
  low : few → size ≤ 7
  tiny : size ≤ 3 → t = 0 ∧ u = 0 ∧ v = 0 ∧ 1 ≤ h ∧ l ≤ 1
  two : size = 2 → l = 1
  large : 4 ≤ size → 2 ≤ h ∧ l = 0
  types : (few → v = 0) ∧ (¬ few → t = 0 ∧ u = 0)
  exception : size = 5 → 0 < j ∨ 0 < k ∨ other

end TwoHams
end

/- MsLemma -/
section
namespace TwoHams

def smallList (n x y z l : ℕ) (E : Multiset ℕ) := parts x y z + E + rep l n

def bulk (n t q r h : ℕ) := parts (t*n) (q*n) (r*n) + rep h n

structure Partition (n : ℕ) (a : Multiset ℕ) where
  x : ℕ
  y : ℕ
  z : ℕ
  l : ℕ
  t : ℕ
  q : ℕ
  r : ℕ
  h : ℕ
  w : ℕ
  split : a = smallList n x y z l (middle n a) + bulk n t q r h
  sum_small : (smallList n x y z l (middle n a)).sum = w*n
  widths : 2 ≤ w ∧ w ≤ 8
  few_width : a.count 5 ≤ 2 → w ≤ 7
  tiny : w ≤ 3 → t = 0 ∧ q = 0 ∧ r = 0 ∧ 1 ≤ h ∧ l ≤ 1
  two : w = 2 → l = 1
  large : 4 ≤ w → 2 ≤ h ∧ l = 0
  types : (a.count 5 ≤ 2 → r = 0) ∧ (¬ a.count 5 ≤ 2 → t = 0 ∧ q = 0)
  exception : w = 5 → 0 < y + z + (middle n a).sum

end TwoHams
end

/- SmallSpec -/
section
namespace TwoHams

def jumps (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

end TwoHams
end

/- PrimeComplements -/
section
open SimpleGraph

namespace TwoHams

theorem available_graph {n : ℕ} [NeZero n] (odd : Odd n) (S : Finset ℕ)
    (sub : S ⊆ Finset.Icc 1 (n/2)) :
    Circulant n (Finset.Icc 1 (n/2) \ S) = (Circulant n S)ᶜ := by
  let U := Finset.Icc 1 (n/2)
  have full : Circulant n U = completeGraph (Fin n) := by
    have eq := complement_interval (n := n) 0 (Nat.zero_le _)
    have empty : Circulant n (Finset.Icc 1 0) = ⊥ := by ext; simp [Circulant]
    simpa only [U, Nat.zero_add, empty, compl_bot, completeGraph_eq_top] using eq
  have short : Short n U := by
    intro d hd
    obtain ⟨_,_⟩ := Finset.mem_Icc.mp hd
    obtain ⟨k,hk⟩ := odd
    omega
  have sh := fun d (hd : d ∈ U \ S) => short d (Finset.mem_sdiff.mp hd).1
  have ss := fun d (hd : d ∈ S) => short d (sub hd)
  ext u v
  change s(u,v) ∈ (Circulant n (U \ S)).edgeSet ↔ u ≠ v ∧ s(u,v) ∉ (Circulant n S).edgeSet
  rw [circulant_edge_iff sh,circulant_edge_iff ss]
  constructor
  · intro h
    have ha := (circulant_edge_iff sh _).mpr h
    obtain ⟨d,hd,p,eq⟩ := h
    refine ⟨(show (Circulant n (U \ S)).Adj u v from ha).ne,?_⟩
    rintro ⟨f,hf,q,eq'⟩
    have := (step_unique (sh d hd) (ss f hf) (eq.symm.trans eq')).2
    exact (Finset.mem_sdiff.mp hd).2 (this ▸ hf)
  · rintro ⟨hne,hn⟩
    have ha : (Circulant n U).Adj u v := full ▸ hne
    obtain ⟨d,hd,p,eq⟩ := (circulant_edge_iff short s(u,v)).mp ha
    exact ⟨d,Finset.mem_sdiff.mpr ⟨hd,fun ds => hn ⟨d,ds,p,eq⟩⟩,p,eq⟩

end TwoHams
end

/- PairComplements -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

private theorem pair_adj {n a b : ℕ} [NeZero n] (ha : 0 < a ∧ a < n) (hb : 0 < b ∧ b < n)
    (x y : Fin n) : (Circulant n {a,b}).Adj x y ↔
    (x-y = ↑a ∨ x-y = ↑b) ∨ (y-x = ↑a ∨ y-x = ↑b) := by
  change (x ≠ y ∧ _) ↔ _
  have av : ((a : Fin n)).val = a := Nat.mod_eq_of_lt ha.2
  have bv : ((b : Fin n)).val = b := Nat.mod_eq_of_lt hb.2
  simp only [Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,av,bv]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rintro rfl
  simp only [sub_self,Fin.val_zero] at h
  omega

theorem distance_two_pair {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (a : ℕ) (pos : 0 < a) (room : 2*(a+2) < n) :
    Realizes (Circulant n {a,a+2}) (rep 2 n) := by
  have unit : Nat.Coprime 2 n := Nat.coprime_two_left.mpr odd
  let f (x : Fin n) := 2*x
  have fi : Function.Injective f := by
    intro x y h
    have modEq : 2*x.val ≡ 2*y.val [MOD n] := by
      have h' := congrArg Fin.val h
      simpa [f,Nat.ModEq,Fin.val_mul,show (2 : Fin n).val = 2 from Nat.mod_eq_of_lt (show 2 < n by omega)] using h'
    exact Fin.ext ((modEq.cancel_left_of_coprime unit.symm).eq_of_lt_of_lt x.isLt y.isLt)
  have mul (d u v : ℕ) (hd : 0 < d) (bd : 2*(d+1) < n)
      (uv : {u,v} = ({a,a+2} : Finset ℕ))
      (hu : 0 < u ∧ u < n) (hv : 0 < v ∧ v < n)
      (sign : (f (d : Fin n) = ↑u ∧ f ((d+1 : ℕ) : Fin n) = ↑v) ∨
        (f (d : Fin n) = -↑u ∧ f ((d+1 : ℕ) : Fin n) = -↑v)) :
      Realizes (Circulant n {a,a+2}) (rep 2 n) := by
    rw [← uv]
    have diff (x y : Fin n) : f x - f y = f (x-y) := (mul_sub ..).symm
    apply relabel (G := Circulant n {d,d+1}) _ (pairs d hd bd)
    refine { toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi), map_rel_iff' := ?_ }
    intro x y
    change (Circulant n {u,v}).Adj (f x) (f y) ↔ _
    rw [pair_adj hu hv,pair_adj (by omega) (by omega),diff,diff]
    rcases sign with ⟨ua,va⟩|⟨ua,va⟩
    · simp only [← ua,← va,fi.eq_iff]
    · have fd (x y : Fin n) (k b : ℕ) (eq : f (k : Fin n) = -↑b) :
          f (x-y) = ↑b ↔ y-x = ↑k := by
        rw [← fi.eq_iff (a := y-x) (b := (k : Fin n)),eq,← diff,← diff]
        rw [← neg_sub (f x) (f y), neg_inj]
      rw [fd _ _ _ _ ua,fd _ _ _ _ va,fd _ _ _ _ ua,fd _ _ _ _ va,or_comm]
  have cast (t : ℕ) : f (t : Fin n) = ((2*t : ℕ) : Fin n) := by
    apply Fin.ext
    simp [f,Fin.val_mul,Fin.val_natCast]
  obtain ⟨k,hk⟩ := odd
  by_cases even : a%2=0
  · apply mul (a/2) a (a+2) (by omega) (by omega) rfl (by omega) (by omega)
    left
    constructor <;> rw [cast] <;> congr 1 <;> omega
  · let d := (n-(a+2))/2
    have u : 2*d+(a+2) = n := by dsimp [d]; omega
    have v : 2*(d+1)+a = n := by omega
    apply mul d (a+2) a (by dsimp [d]; omega) (by omega) (Finset.pair_comm ..) (by omega) (by omega)
    right
    constructor
    · rw [cast,← add_eq_zero_iff_eq_neg,← Nat.cast_add,u,Fin.natCast_self]
    · rw [cast,← add_eq_zero_iff_eq_neg,← Nat.cast_add,v,Fin.natCast_self]

variable {n : ℕ} [NeZero n]

end TwoHams
end

/- PentagonPlans -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

structure PentagonRow where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  deriving DecidableEq, Repr

namespace PentagonRow

def labels (P : PentagonRow) := [P.a,P.b,P.c,P.d,P.e]

def balanced (P : PentagonRow) := P.a+P.b+P.c = P.d+P.e

instance (P : PentagonRow) : Decidable P.balanced := inferInstanceAs (Decidable (_ = _))

theorem realizes {n : ℕ} [NeZero n] (P : PentagonRow) (ok : P.balanced)
    (nd : P.labels.Nodup) (sh : Short n P.labels.toFinset) :
    Realizes (Circulant n P.labels.toFinset) (rep n 5) := by
  let d : Fin 5 → ℕ := ![P.a,P.b,P.c,P.d,P.e]
  have mem (i : Fin 5) : d i ∈ P.labels := by fin_cases i <;> simp [d,labels]
  have distinct : Function.Injective d := by
    simp [labels] at nd
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [d]
  let positive : Fin 5 → Bool := ![true,true,true,false,false]
  let v (i : Fin 5) : Fin n := if positive i then ↑(d i) else -↑(d i)
  have bal := congrArg (fun t : ℕ => (t : Fin n)) ok
  change ((P.a+P.b+P.c : ℕ) : Fin n) = ((P.d+P.e : ℕ) : Fin n) at bal
  push_cast at bal
  have sum : v 0+v 1+v 2+v 3+v 4 = 0 := by
    change (P.a : Fin n)+P.b+P.c+-P.d+-P.e = 0
    rw [bal]; abel
  have S : Finset.univ.image d = P.labels.toFinset := by
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and,List.mem_toFinset]
    constructor
    · rintro ⟨i,rfl⟩; exact mem i
    · simp only [labels,List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl|rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
  exact S ▸ signed_quintuple d distinct (fun i => sh _ (List.mem_toFinset.mpr (mem i)))
    positive v (fun _ => rfl) sum

end PentagonRow

private theorem pentagon_rows {n : ℕ} [NeZero n] (L : List PentagonRow)
    (ok : ∀ P ∈ L, P.balanced) (nd : (L.flatMap PentagonRow.labels).Nodup)
    (sh : Short n (L.flatMap PentagonRow.labels).toFinset) :
    Realizes (Circulant n (L.flatMap PentagonRow.labels).toFinset) (rep (L.length*n) 5) := by
  induction L with
  | nil => simpa [rep] using coprime_hams (n:=n) ∅ (by simp [Short]) (by simp)
  | cons P L ih =>
    simp only [List.flatMap_cons,List.toFinset_append] at sh ⊢
    rw [List.flatMap_cons,List.nodup_append] at nd
    have front := P.realizes (ok _ List.mem_cons_self) nd.1
      (fun d hd => sh _ (Finset.mem_union_left _ hd))
    have rest := ih (fun Q h => ok _ (List.mem_cons_of_mem _ h)) nd.2.1
      (fun d hd => sh _ (Finset.mem_union_right _ hd))
    have disj : Disjoint P.labels.toFinset (L.flatMap PentagonRow.labels).toFinset := by
      rw [Finset.disjoint_left]
      intro d h h'
      exact nd.2.2 _ (List.mem_toFinset.mp h) _ (List.mem_toFinset.mp h') rfl
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,rep,Multiset.replicate_add]
    exact join_jumps sh disj front rest

structure PentagonPlan where
  rows : List PentagonRow
  u : ℕ
  v : ℕ
  deriving Repr

def PentagonPlan.Valid (P : PentagonPlan) (w r : ℕ) : Prop :=
  P.rows.length = r ∧ (∀ x ∈ P.rows, x.balanced) ∧
  ((P.rows.flatMap PentagonRow.labels) ++ [P.u,P.v]).Nodup ∧
  (P.u+1 = P.v ∨ P.u+2 = P.v) ∧
  ((P.rows.flatMap PentagonRow.labels) ++ [P.u,P.v]).toFinset =
    Finset.Icc 1 (w+5*r+2) \ jumps w

instance (P : PentagonPlan) (w r : ℕ) : Decidable (P.Valid w r) := by
  unfold PentagonPlan.Valid
  infer_instance

theorem PentagonPlan.realizes {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (P : PentagonPlan) (w r h : ℕ) (ok : P.Valid w r) (hw : 4 ≤ w) (hh : 2 ≤ h)
    (total : w+5*r+h = n/2) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n 0 0 r h) := by
  obtain ⟨k,hk⟩ := odd
  obtain ⟨len,balanced,nd,uv,cover⟩ := ok
  let Q := (P.rows.flatMap PentagonRow.labels).toFinset
  let D : Finset ℕ := {P.u,P.v}
  let B := w+5*r+2
  let A := Finset.Icc 1 B \ jumps w
  let H := Finset.Icc (B+1) (n/2)
  let U := Finset.Icc 1 (n/2)
  have frontUnion : Q ∪ D = A := by simpa [Q,D,A,B] using cover
  have bounded (d) (hd : d ∈ jumps w) : 1 ≤ d ∧ d ≤ B := by
    unfold jumps at hd
    dsimp [B]
    split at hd <;> simp only [Finset.mem_insert,Finset.mem_Icc] at hd <;> omega
  have sub : jumps w ⊆ U := fun {d} hd => by
    have := bounded d hd
    dsimp [B] at this
    apply Finset.mem_Icc.mpr; omega
  have union : A ∪ H = U \ jumps w := by
    ext d
    simp only [A,H,U,Finset.mem_union,Finset.mem_sdiff,Finset.mem_Icc]
    by_cases hd : d ∈ jumps w
    · have b := bounded d hd
      simp [hd]; omega
    · dsimp [B]
      simp [hd]; omega
  have short : Short n (U \ jumps w) := by
    intro d hd
    have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    omega
  have shA : Short n A := fun d hd => short d (union ▸ Finset.mem_union_left H hd)
  have shQD : Short n (Q ∪ D) := frontUnion.symm ▸ shA
  have dq : Disjoint Q D := by
    rw [Finset.disjoint_left]
    intro d hd dd
    have h := (List.nodup_append.mp nd).2.2
    apply h _ (List.mem_toFinset.mp hd) d _ rfl
    simpa [D] using dd
  have front := pentagon_rows P.rows balanced (List.nodup_append.mp nd).1
    (fun d hd => shQD d (Finset.mem_union_left D hd))
  have su := shQD P.u (Finset.mem_union_right Q (show P.u ∈ D by simp [D]))
  have sv := shQD P.v (Finset.mem_union_right Q (show P.v ∈ D by simp [D]))
  have pair : Realizes (Circulant n D) (rep 2 n) := by
    rcases uv with eq|eq
    · simpa only [D,eq] using pairs P.u su.1 (by omega : 2*(P.u+1)<n)
    · simpa only [D,eq] using distance_two_pair ⟨k,hk⟩ pairs P.u su.1 (by omega : 2*(P.u+2)<n)
  have packed := join_jumps shQD dq front pair
  rw [frontUnion,len] at packed
  have tail := hamTail_of_pairs ⟨k,hk⟩ pairs (w:=B) (h:=h-2) (by dsimp [B]; omega)
  rw [← complement_interval _ (by dsimp [B]; omega)] at tail
  have disj : Disjoint A H := by
    rw [Finset.disjoint_left]
    intro d da dh
    have a := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp da).1).2
    have b := (Finset.mem_Icc.mp dh).1
    omega
  have full := join_jumps (union.symm ▸ short) disj packed tail
  rw [union,available_graph ⟨k,hk⟩ _ sub] at full
  simpa only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,zero_add,add_assoc,
    ← Multiset.replicate_add,show 2+(h-2)=h by omega] using full

end TwoHams
end

/- LangfordPentagons -/
section
namespace TwoHams

def PentagonBlock (d m : ℕ) : Prop := ∃ L : List PentagonRow,
  L.length = m ∧ (∀ P ∈ L, P.balanced) ∧ (L.flatMap PentagonRow.labels).Nodup ∧
    (L.flatMap PentagonRow.labels).toFinset = Finset.Icc (d+1) (d+5*m)

structure PairBand where
  count : ℕ
  left : ℕ
  right : ℕ

def PairBand.lo (b : PairBand) (i : ℕ) := b.left-i
def PairBand.hi (b : PairBand) (i : ℕ) := b.right+i
def PairBand.diff (b : PairBand) (i : ℕ) := b.hi i-b.lo i

structure LangfordBands (d m : ℕ) (b : Fin 10 → PairBand) : Prop where
  count : ∑ g, (b g).count = m
  range : ∀ g i, i < (b g).count → 1 ≤ (b g).lo i ∧ (b g).lo i < (b g).hi i ∧
    (b g).hi i ≤ 2*m ∧ d ≤ (b g).diff i ∧ (b g).diff i < d+m
  separate : ∀ g g' i j, i < (b g).count → j < (b g').count →
    g ≠ g' ∨ i ≠ j →
    (b g).lo i ≠ (b g').lo j ∧ (b g).hi i ≠ (b g').hi j ∧
    (b g).lo i ≠ (b g').hi j ∧ (b g).hi i ≠ (b g').lo j ∧ (b g).diff i ≠ (b g').diff j

theorem LangfordBands.pentagons {d m : ℕ} {b : Fin 10 → PairBand} (ok : LangfordBands d m b) :
    PentagonBlock d m := by
  classical
  let I := Finset.univ.sigma (fun g : Fin 10 => Finset.range (b g).count)
  let row (i : (_ : Fin 10) × ℕ) : PentagonRow :=
    let z := (b i.1).diff i.2
    let c := d+3*m+1+2*(z-d)
    ⟨z+1,d+m+(b i.1).lo i.2,c,d+m+(b i.1).hi i.2,c+1⟩
  have member (i) : i ∈ I.toList ↔ i.2 < (b i.1).count := by simp [I]
  have fits (i) (hi : i ∈ I.toList) := ok.range i.1 i.2 ((member i).mp hi)
  let L := I.toList.map row
  have len : L.length = m := by simpa [L,I,Finset.card_sigma] using ok.count
  have balanced (P) (hp : P ∈ L) : P.balanced := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have := fits i hi
    dsimp [PentagonRow.balanced,row,PairBand.diff] at *
    omega
  have nd : (L.flatMap PentagonRow.labels).Nodup := by
    unfold L
    rw [List.flatMap_map,List.nodup_flatMap]
    constructor
    · intro i hi
      have := fits i hi
      simp only [PentagonRow.labels,row,List.nodup_cons,List.mem_cons,
        List.not_mem_nil,or_false,List.nodup_nil]
      simp only [not_false_eq_true,and_true]
      omega
    · apply I.nodup_toList.imp_of_mem
      intro i j hi hj ne x xi xj
      have a := fits i hi
      have c := fits j hj
      have sep := ok.separate i.1 j.1 i.2 j.2 ((member _).mp hi) ((member _).mp hj)
        (by by_contra! both; exact ne (Sigma.ext both.1 (heq_of_eq both.2)))
      simp only [PentagonRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xi xj
      omega
  refine ⟨L,len,balanced,nd,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨P,hP,xP⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hP
    have := fits i hi
    simp only [PentagonRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xP
    apply Finset.mem_Icc.mpr; omega
  · rw [List.toFinset_card_of_nodup nd]
    have length_labels (A : List PentagonRow) : (A.flatMap PentagonRow.labels).length = 5*A.length := by
      induction A with
      | nil => rfl
      | cons P A ih => simp [PentagonRow.labels] at ih ⊢; omega
    simp only [Nat.card_Icc,length_labels,len]; omega

end TwoHams
end

/- OddLangford -/
section
namespace TwoHams

private def evenDefect (t u : ℕ) : Fin 10 → PairBand := ![
  ⟨t+1-u,2*t+1,2*t+2*u+2⟩,
  ⟨t+1-u,t+u-1,3*t+u+3⟩,
  ⟨u-1,2*u-2,4*t+4⟩,
  ⟨1,2*t+u+1,4*t+u+3⟩,
  ⟨u-1,u-1,4*t+u+4⟩,
  ⟨1,t+u,5*t+u+4⟩,
  ⟨u,2*t+2*u+1,6*t+6⟩,
  ⟨u-1,2*t+u,6*t+u+6⟩,
  ⟨t+1-u,6*t+5,6*t+2*u+5⟩,
  ⟨t+1-u,5*t+u+3,7*t+u+6⟩]

private def oddDefect (t u : ℕ) : Fin 10 → PairBand := ![
  ⟨t+1-u,2*t,2*t+2*u⟩,
  ⟨t+1-u,t+u-2,3*t+u+1⟩,
  ⟨u-1,2*u-3,4*t+2⟩,
  ⟨1,2*t+u,4*t+u+1⟩,
  ⟨u-2,u-2,4*t+u+2⟩,
  ⟨1,t+u-1,5*t+u+1⟩,
  ⟨u-1,2*t+2*u-1,6*t+3⟩,
  ⟨u-1,2*t+u-1,6*t+u+2⟩,
  ⟨t+1-u,6*t+2,6*t+2*u+1⟩,
  ⟨t+1-u,5*t+u,7*t+u+2⟩]

set_option maxHeartbeats 4000000 in
private theorem even_bands {u t : ℕ} (hu : 2 ≤ u) (ht : u ≤ t+1) :
    LangfordBands (2*u) (4*t+3) (evenDefect t u) := by
  constructor
  · simp [Fin.sum_univ_succ,evenDefect]; omega
  · intro g i hi
    fin_cases g <;> simp [evenDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega
  · intro g h i j hi hj ne
    fin_cases g <;> fin_cases h <;>
      simp [evenDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega

set_option maxHeartbeats 4000000 in
private theorem odd_bands {u t : ℕ} (hu : 2 ≤ u) (ht : u ≤ t+1) :
    LangfordBands (2*u-1) (4*t+1) (oddDefect t u) := by
  constructor
  · simp [Fin.sum_univ_succ,oddDefect]; omega
  · intro g i hi
    fin_cases g <;> simp [oddDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega
  · intro g h i j hi hj ne
    fin_cases g <;> fin_cases h <;>
      simp [oddDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega

theorem odd_langford_bands {d m : ℕ} (hd : 4 ≤ d) (room : 2*d-1 ≤ m)
    (cong : m%4 = (2*d-1)%4) : ∃ b, LangfordBands d m b := by
  by_cases even : d%2=0
  · have b := even_bands (u:=d/2) (t:=m/4) (by omega) (by omega)
    refine ⟨evenDefect (m/4) (d/2),?_⟩
    convert b using 1 <;> omega
  · have b := odd_bands (u:=(d+1)/2) (t:=m/4) (by omega) (by omega)
    refine ⟨oddDefect (m/4) ((d+1)/2),?_⟩
    convert b using 1 <;> omega

theorem odd_langford_pentagons {d m : ℕ} (hd : 4 ≤ d) (room : 2*d-1 ≤ m)
    (cong : m%4 = (2*d-1)%4) : PentagonBlock d m := by
  obtain ⟨b,ok⟩ := odd_langford_bands hd room cong
  exact ok.pentagons

end TwoHams
end

/- JumpPartition -/
section
namespace TwoHams

def availableLabels (w b : ℕ) := (List.range' 1 b).filter (fun i => i ∉ jumps w)

def labelMask : List ℕ → ℕ
  | [] => 0
  | i :: xs => 2^i ||| labelMask xs

theorem mask_mem (xs : List ℕ) (i : ℕ) : (labelMask xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [labelMask]
  | cons a xs ih =>
    simp only [labelMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    tauto

def sameLabels (xs ys : List ℕ) := labelMask xs = labelMask ys ∧ xs.length = ys.length

instance (xs ys : List ℕ) : Decidable (sameLabels xs ys) := by unfold sameLabels; infer_instance

theorem verified_labels {xs : List ℕ} {w b : ℕ}
    (test : sameLabels xs (availableLabels w b)) :
    xs.Nodup ∧ xs.toFinset = Finset.Icc 1 b \ jumps w := by
  let ys := availableLabels w b
  have nd : ys.Nodup := List.Nodup.filter _ (List.nodup_range' ..)
  have eq : xs.toFinset = ys.toFinset := by
    ext i
    simp only [List.mem_toFinset,← mask_mem,test.1,ys]
  constructor
  · have card : xs.toFinset.card = xs.length := by rw [eq,List.toFinset_card_of_nodup nd,test.2]
    exact Multiset.toFinset_card_eq_card_iff_nodup.mp (show (xs : Multiset ℕ).toFinset.card = _ from card)
  · rw [eq]
    ext i
    simp only [ys,availableLabels,List.mem_toFinset,List.mem_filter,List.mem_range'_1,
      decide_eq_true_eq,Finset.mem_sdiff,Finset.mem_Icc]
    rw [show i < 1+b ↔ i ≤ b by omega]

end TwoHams
end

/- PentagonSchedule -/
section
namespace TwoHams

def PentagonPlan.check (P : PentagonPlan) (w r : ℕ) :=
  P.rows.length = r ∧ (∀ x ∈ P.rows, x.balanced) ∧
  (P.u+1 = P.v ∨ P.u+2 = P.v) ∧
  sameLabels ((P.rows.flatMap PentagonRow.labels) ++ [P.u,P.v]) (availableLabels w (w+5*r+2))

instance (P : PentagonPlan) (w r : ℕ) : Decidable (P.check w r) := by
  unfold PentagonPlan.check; infer_instance

theorem PentagonPlan.valid_of_check {P : PentagonPlan} {w r : ℕ} (h : P.check w r) : P.Valid w r := by
  obtain ⟨l,v,d,s⟩ := h
  obtain ⟨nd,eq⟩ := verified_labels s
  exact ⟨l,v,nd,d,eq⟩

namespace PentagonTable

def limit : ℕ → ℕ
  | 4 => 6 | 5 => 30 | 6 => 32 | 7 => 12 | 8 => 14 | _ => 0

def seed (w r : ℕ) : ℕ :=
  let s := (2*w+3-r%4)%4
  if w=8 ∧ s=1 then 5 else s

def grows (w r : ℕ) : Prop :=
  let s := seed w r
  s ≤ r ∧ 2*(w+5*s+2)-1 ≤ r-s

instance (w r : ℕ) : Decidable (grows w r) := by unfold grows; infer_instance

end PentagonTable
end TwoHams
end

/- PentagonTables -/
section
namespace TwoHams
namespace PentagonTable

private def pentRow (n : ℕ) : PentagonRow :=
  let a := n &&& 127
  let b := (n >>> 7) &&& 255
  let c := (n >>> 15) &&& 511
  let d := (n >>> 24) &&& 255
  ⟨a, b, c, d, a + b + c - d⟩

private def pentRows : List ℕ → List PentagonRow
  | [] => []
  | n :: ns => pentRow n :: pentRows ns

def plan : ℕ → ℕ → PentagonPlan
  | 4, 0 => ⟨[],5,6⟩
  | 4, 1 => ⟨pentRows [134447877],9,11⟩
  | 4, 2 => ⟨pentRows [151257989, 218498310],14,16⟩
  | 4, 3 => ⟨pentRows [185074693, 218498182, 252216583],20,21⟩
  | 4, 4 => ⟨pentRows [218793349, 285934598, 302647047, 252052745],25,26⟩
  | 4, 5 => ⟨pentRows [369985157, 252184326, 319554567, 286033289,
      302843402],29,31⟩
  | 4, 6 => ⟨pentRows [353370885, 336462855, 319784457, 437159690,
      302516107, 420415629],34,36⟩
  | 4, 7 => ⟨pentRows [353175685, 336463750, 319751815, 420481288,
      403769353, 387057418, 370345483],40,41⟩
  | 4, 8 => ⟨pentRows [437160709, 403671430, 353404807, 336692872,
      420645001, 387155722, 471107851, 454395916],45,46⟩
  | 4, 9 => ⟨pentRows [319817605, 420547078, 387057799, 487787272,
      504629898, 471140619, 454428684, 437716749,
      521669641],49,51⟩
  | 4, 10 => ⟨pentRows [336693253, 437422726, 403933447, 538217608,
      521505546, 555125643, 504859020, 488147085,
      471435150, 572165513],54,56⟩
  | 4, 12 => ⟨pentRows [655659397, 387287302, 437684743, 521636872,
      504924937, 639209098, 622497163, 605785228,
      672960013, 572361358, 555649423, 538937488],65,66⟩
  | 4, 13 => ⟨pentRows [437652229, 706155142, 504892423, 471403144,
      538577802, 689639307, 672927372, 656215437,
      639503502, 555682191, 589302288, 572590353,
      723653129],69,71⟩
  | 4, 14 => ⟨pentRows [488082565, 471370630, 756650887, 505056009,
      706449546, 572296203, 723357708, 639536397,
      740265870, 689999247, 589400592, 623020689,
      606308754, 774149128],74,76⟩
  | 4, 16 => ⟨pentRows [505056517, 823891462, 773624839, 840799624,
      538872841, 606047626, 589335691, 706842508,
      555911821, 857969422, 807702799, 874877584,
      757501585, 656902930, 690523027, 791252500],85,86⟩
  | 4, 17 => ⟨pentRows [505154821, 555552135, 605949576, 891229833,
      622857738, 908137995, 824316684, 790827405,
      874779534, 774180879, 673582224, 841421073,
      807931794, 690555795, 724175892, 707463957,
      925636998],89,91⟩
  | 4, 18 => ⟨pentRows [639471877, 874420102, 505383943, 941660296,
      589401481, 958568458, 690196363, 606375052,
      925209997, 841388686, 673680655, 908628880,
      757698193, 774540819, 858492948, 892113045,
      741182358, 976131346],94,96⟩
  | 4, 20 => ⟨pentRows [589336453, 1059167494, 925014151, 1008966280,
      941922313, 572886154, 606506251, 640126348,
      875074573, 959026702, 858428047, 791384080,
      757894801, 992843026, 774802963, 1043305876,
      842043157, 909217942, 1026724759, 1077122200],105,106⟩
  | 4, 21 => ⟨pentRows [690098821, 1076043142, 639897607, 589630984,
      1109794057, 757535242, 1093147531, 707334028,
      1059723661, 942347662, 1009522447, 908923792,
      791547666, 1043273235, 808455828, 892407957,
      1026692118, 825429399, 959713560, 842337561,
      1127619089],109,111⟩
  | 4, 24 => ⟨pentRows [1277600773, 1244111494, 1042848775, 875140744,
      640323337, 1261150474, 841782283, 774738316,
      724471693, 1177525390, 1060149391, 741445264,
      1194498961, 1144232338, 1093965715, 1026921748,
      892768405, 1010275222, 909676567, 993628696,
      976916761, 1228642330, 1128043675, 1077777052],125,126⟩
  | 4, 25 => ⟨pentRows [690492037, 1294541830, 740954887, 774574984,
      1261183369, 825037834, 1311646219, 892278028,
      1244667661, 1278287758, 1160911632, 875762193,
      1093933074, 1026889107, 1077286548, 1178016021,
      926421270, 1228478871, 943329432, 1195055001,
      1010569626, 960303003, 993923100, 977211165,
      1329602831],129,131⟩
  | 4, 28 => ⟨pentRows [623677573, 1429055494, 1395566215, 1445963656,
      1412474377, 1362207754, 993171595, 1026791692,
      942970381, 909481102, 1463198863, 959943952,
      859345297, 1262066962, 1195022995, 1245420436,
      1094489749, 1010668438, 1178507287, 1161795352,
      1480630297, 1145148826, 1044550171, 1128502300,
      1111790365, 1061523742, 1380358687, 1313314720],145,146⟩
  | 4, 29 => ⟨pentRows [791549317, 657395974, 959453575, 1496393992,
      1446127369, 942872331, 1244929932, 1010112525,
      1479943566, 1412899599, 842535312, 976819473,
      1278877074, 1513825299, 1195121172, 1362960021,
      1463689494, 1044321303, 1128273432, 1229002905,
      1346509722, 1329797787, 1078203036, 1162155165,
      1095111198, 1145508639, 1430788896, 1296635553,
      1531586954],149,151⟩
  | 4, 32 => ⟨pentRows [1613934085, 1110679174, 1580510215, 875927176,
      1630973065, 1094163466, 1597549195, 825856780,
      1127914381, 1060870414, 1564256143, 1648208272,
      1681828369, 1296014866, 1379966995, 1514251156,
      960664213, 1665378070, 1363451287, 1044747160,
      1212586009, 1145542042, 1346935579, 1229559580,
      1162515613, 1280022430, 1179423775, 1263375904,
      1246663969, 1531944226, 1464900259, 1448188324],165,166⟩
  | 4, 36 => ⟨pentRows [859346821, 976853638, 1782231559, 1195089928,
      1799139721, 1094556682, 1212063499, 1061132812,
      1849733389, 1145150350, 1698868111, 1816374928,
      1883549713, 994415890, 1581688339, 1866968596,
      1766369941, 1833544726, 1598727319, 1514906008,
      1246533913, 1749919642, 1263442075, 1632609052,
      1498455709, 1448189086, 1414699807, 1532206624,
      1297389217, 1716888226, 1314297379, 1398249508,
      1381537573, 1733927206, 1364891047, 1348179112],185,186⟩
  | 4, 40 => ⟨pentRows [2017376773, 1916778118, 1883288839, 1849799560,
      1128439177, 1044617866, 1262788747, 1145412748,
      1967568013, 1296539662, 1900589455, 2001318928,
      1279958545, 2085336466, 1330421395, 1162713364,
      1649321749, 2052043414, 1984999447, 1632740632,
      1515364633, 1817422234, 2035593115, 1213568668,
      1381407517, 1717019806, 1683530527, 1582931872,
      1482333217, 1415289250, 1935452323, 1566416164,
      1432262821, 1549769638, 1449170983, 1533123112,
      1868735401, 1466144554, 1499764651, 2070259756],205,206⟩
  | 5, 0 => ⟨[],5,7⟩
  | 5, 1 => ⟨pentRows [151257989],10,12⟩
  | 5, 2 => ⟨pentRows [184976389, 201655431],16,17⟩
  | 5, 3 => ⟨pentRows [235537285, 268928264, 218498441],21,22⟩
  | 5, 4 => ⟨pentRows [252511109, 336331912, 285738634, 302450187],25,27⟩
  | 5, 5 => ⟨pentRows [319718789, 386892935, 420349960, 302483082,
      352880396],30,32⟩
  | 5, 6 => ⟨pentRows [353404549, 420578823, 370115720, 454100362,
      386467726, 336169104],36,37⟩
  | 5, 7 => ⟨pentRows [420742405, 387122695, 454199048, 521374089,
      487623179, 369690509, 436897936],41,42⟩
  | 5, 8 => ⟨pentRows [521537669, 487851527, 605326344, 420840841,
      555026314, 436930957, 386533390, 538151570],45,47⟩
  | 5, 9 => ⟨pentRows [437683845, 454526727, 504825096, 605587465,
      487983243, 470584204, 588581135, 520882835,
      655887124],50,52⟩
  | 5, 10 => ⟨pentRows [471533573, 488277895, 504957064, 521799433,
      538543754, 605554955, 571836812, 554536084,
      639142805, 588057622],56,57⟩
  | 5, 11 => ⟨pentRows [505251973, 521996295, 538675464, 555517833,
      572131722, 589039371, 672827916, 605424397,
      706416021, 621710615, 638454936],61,62⟩
  | 5, 12 => ⟨pentRows [538970373, 555714695, 572393864, 589236233,
      605850122, 622757771, 672926348, 639469325,
      722897814, 655331096, 740101529, 688819738],65,67⟩
  | 5, 13 => ⟨pentRows [572688773, 589433095, 606112264, 622954633,
      639568522, 656476171, 689834764, 673187725,
      790530958, 739675288, 824151962, 705728283,
      722472604],70,72⟩
  | 5, 14 => ⟨pentRows [606407173, 623151495, 639830664, 656673033,
      673286922, 690194571, 706743180, 773884941,
      723683214, 891358352, 756419994, 857870108,
      789680285, 806424607],76,77⟩
  | 5, 15 => ⟨pentRows [640092805, 656837127, 673516296, 690358665,
      706972554, 723880203, 740428812, 773950605,
      757368846, 790890639, 874220954, 908267932,
      823300637, 857903134, 806424735],81,82⟩
  | 5, 16 => ⟨pentRows [673811205, 690555527, 707234696, 724077065,
      740690954, 757598603, 774147212, 790859021,
      807864590, 891555215, 841386128, 907775772,
      975541021, 823366175, 856854816, 941953441],85,87⟩
  | 5, 17 => ⟨pentRows [707529605, 724273927, 740953096, 757795465,
      774409354, 791317003, 807865612, 824577421,
      841582990, 891653647, 858327184, 1025937042,
      924520606, 1009259295, 873730976, 975671842,
      940872355],90,92⟩
  | 5, 18 => ⟨pentRows [724404997, 741149319, 757828488, 774670857,
      791284746, 808192395, 841550988, 858262797,
      874974606, 892012815, 925240848, 992382609,
      907580190, 1042977695, 1026069536, 940905633,
      975802786, 958894756],96,97⟩
  | 5, 19 => ⟨pentRows [758123397, 774867719, 808356872, 825068681,
      841943690, 858524939, 875236748, 892209677,
      908693006, 925404815, 942475664, 992481041,
      1076432786, 1110218016, 1093375393, 957846434,
      974525603, 1026167844, 1009423141],101,102⟩
  | 5, 20 => ⟨pentRows [791809029, 808553351, 825232520, 842074889,
      858688778, 875596427, 892145036, 908856845,
      925862414, 942313103, 959383952, 992579345,
      1093341074, 1008701728, 1143871009, 1127060899,
      974591268, 1076663461, 1024889894, 1747692071],105,107⟩
  | 5, 21 => ⟨pentRows [825527429, 842271751, 858950920, 875793289,
      892407178, 909314827, 925863436, 942575245,
      959580814, 976031503, 993102352, 1009487761,
      1076629522, 1143771283, 1042191266, 1194366627,
      1177556772, 1058543525, 1127159078, 1110316456,
      1093506601],110,112⟩
  | 5, 22 => ⟨pentRows [859245829, 875990151, 892669320, 909511689,
      926125578, 943033227, 959581836, 993103629,
      1009815438, 1026853647, 1043271696, 1060375185,
      1076727954, 1143869715, 1211011476, 1092425508,
      1244829605, 1228084902, 1108940839, 1177524392,
      1160844713, 1127224874],116,117⟩
  | 5, 23 => ⟨pentRows [892931461, 909675783, 926354952, 943197321,
      959811210, 976718859, 993267468, 1009979277,
      1026984846, 1043435535, 1060506384, 1076891793,
      1093603602, 1110772371, 1194299796, 1210454820,
      1295292709, 1261672615, 1159338408, 1228052521,
      1177687850, 1125619371, 1999712428],121,122⟩
  | 5, 24 => ⟨pentRows [926649861, 943394183, 960073352, 976915721,
      993529610, 1010437259, 1026985868, 1043697677,
      1060703246, 1077153935, 1094224784, 1110610193,
      1127322002, 1144490771, 1194398228, 1278349973,
      1176834982, 1345788200, 1328945577, 1159371306,
      1295194923, 1261770796, 1228183469, 1211340974],125,127⟩
  | 5, 25 => ⟨pentRows [960368261, 977112583, 993791752, 1010634121,
      1027248010, 1044155659, 1060704268, 1077416077,
      1094421646, 1110872335, 1127943184, 1144328593,
      1161040402, 1178209171, 1211306644, 1278448405,
      1362400150, 1227069224, 1396283945, 1379441322,
      1345788715, 1328946092, 1243355565, 1295489071,
      1261803825],130,132⟩
  | 5, 26 => ⟨pentRows [994086661, 1010830983, 1027510152, 1044352521,
      1060966410, 1077874059, 1094422668, 1111134477,
      1144656270, 1161694479, 1178112528, 1195216017,
      1211568786, 1228280595, 1245482004, 1278546837,
      1345688598, 1429640343, 1260493482, 1446779691,
      1413159468, 1396284333, 1293720622, 1362599215,
      1329142064, 1312299441],136,137⟩
  | 5, 27 => ⟨pentRows [1027772293, 1044516615, 1061195784, 1078038153,
      1094652042, 1111559691, 1128108300, 1144820109,
      1161825678, 1178276367, 1195347216, 1211732625,
      1228444434, 1245613203, 1261900692, 1279134741,
      1328976918, 1412928663, 1395398058, 1497177260,
      1463524653, 1446779950, 1293818799, 1310562992,
      1362795057, 1345919794, 2335848499],141,142⟩
  | 5, 28 => ⟨pentRows [1078333701, 1095078023, 1111757192, 1128599561,
      1145213450, 1162121099, 1178669708, 1195381517,
      1212387086, 1228837775, 1245908624, 1262294033,
      1279005842, 1296174611, 1312462100, 1329696149,
      1379538326, 1346407703, 1497044504, 1564186265,
      1395300270, 1581227568, 1547640241, 1530764978,
      1361026227, 1480465460, 1444879669, 1413258166],145,147⟩
  | 5, 29 => ⟨pentRows [1112052101, 1128796423, 1145475592, 1162317961,
      1178931850, 1195839499, 1212388108, 1229099917,
      1246105486, 1262556175, 1279627024, 1296012433,
      1312724242, 1329893011, 1346180500, 1379702293,
      1396968982, 1446778519, 1413680536, 1581094681,
      1648236442, 1428724400, 1614945969, 1598136114,
      1564515891, 1461723060, 1530928438, 1495309751,
      1480531128],150,152⟩
  | 5, 30 => ⟨pentRows [1632049797, 1396940167, 1212779272, 1195805321,
      1162413834, 1447596555, 1229590796, 1548226701,
      1749164303, 1145243792, 1581652498, 1463785875,
      1866801300, 1379831191, 1262522136, 1246076569,
      1497666970, 1430199068, 1480661149, 1716195743,
      1799853728, 1296146341, 1598199590, 1514839207,
      1176901928, 1413489065, 1363418154, 1310530476,
      1344282159, 1933451056],156,157⟩
  | 5, 31 => ⟨pentRows [184976389, 201655431, 1412670096, 1328848785,
      1396023570, 1429643667, 1530373140, 1345887765,
      1278843798, 1597678743, 1262197272, 1295817369,
      1513988250, 1245616155, 1363122972, 1648403229,
      1312921758, 1581424671, 1715708832, 1564778145,
      1699062306, 1615240995, 1447532964, 1548262437,
      1380554406, 1481283879, 1632345384, 1665965481,
      1464702762, 1498322859, 1682939052],161,162⟩
  | 5, 34 => ⟨pentRows [184976389, 201655431, 1228414224, 1379475729,
      1798974738, 1748708115, 1413226644, 1497178773,
      1396580118, 1547641623, 1463820312, 1346444313,
      1329732378, 1682122011, 1715742108, 1598366109,
      1631986206, 1816602399, 1363679520, 1732846497,
      1833575970, 1867196067, 1481382564, 1431115941,
      1649286822, 1850680359, 1615862952, 1532041641,
      1565661738, 1699945899, 1783898028, 1666522029,
      1767251502, 1582766127],176,177⟩
  | 5, 38 => ⟨pentRows [184976389, 201655431, 1581131664, 1916743953,
      1547707794, 1212226323, 2051158932, 1564681365,
      1531192086, 1850027031, 1699096344, 1279728153,
      1430789658, 1783179291, 1514807196, 1716200733,
      1380719262, 2001546399, 1598955552, 1833903777,
      1968187938, 2018585379, 1615994532, 2069048229,
      1985226918, 2035624359, 1633033512, 1867981737,
      1817715114, 1801003179, 1666849836, 1901798061,
      1683757998, 1767710127, 1750998192, 1952391729,
      1935679794, 1885413171],196,197⟩
  | 5, 42 => ⟨pentRows [184976389, 201655431, 2202286608, 2235906705,
      2001089298, 1296506259, 1397235732, 1447633173,
      1481253270, 1800088215, 1699489560, 1598890905,
      2102276634, 2052010011, 1733305884, 2018586141,
      1666327326, 1884498207, 1985227680, 1565859489,
      1767253026, 1582767651, 2086153380, 2253992229,
      2153393574, 2270900391, 1750868136, 1818042921,
      1918772394, 2220829995, 2069899308, 1784749869,
      2170694190, 1935876783, 2036606256, 2137335729,
      2187733170, 1902583731, 2120754612, 1835605173,
      1869225270, 1852513335],216,217⟩
  | 6, 0 => ⟨[],6,8⟩
  | 6, 1 => ⟨pentRows [168068102],11,12⟩
  | 6, 2 => ⟨pentRows [201753734, 235242760],17,18⟩
  | 6, 3 => ⟨pentRows [218694662, 268994057, 252118410],21,23⟩
  | 6, 4 => ⟨pentRows [252184070, 285935368, 302744969, 336234122],26,28⟩
  | 6, 5 => ⟨pentRows [319652870, 353142921, 302843274, 386795276,
      336070541],32,33⟩
  | 6, 6 => ⟨pentRows [353305734, 420514184, 370017674, 437225612,
      336070413, 487590159],37,38⟩
  | 6, 7 => ⟨pentRows [437323398, 387058056, 538118409, 403670538,
      369756171, 504531598, 470911119],41,43⟩
  | 6, 8 => ⟨pentRows [403899782, 454296712, 470845194, 538250124,
      605390989, 437488015, 571771536, 420153874],46,48⟩
  | 6, 9 => ⟨pentRows [437683590, 555059592, 454493705, 487982730,
      471304462, 504138383, 655690512, 823660817,
      537660308],52,53⟩
  | 6, 10 => ⟨pentRows [471467526, 555256328, 572065417, 488113546,
      656051470, 504859663, 521767312, 689375889,
      537758610, 621907094],57,58⟩
  | 6, 11 => ⟨pentRows [656018310, 555550472, 504989321, 672860298,
      572229131, 588384911, 639372432, 773393682,
      538610195, 756846102, 521047448],61,63⟩
  | 6, 12 => ⟨pentRows [673123078, 656083208, 706611209, 639436938,
      589040011, 538054412, 622824973, 756911246,
      823889807, 554502804, 740199447, 807177883],66,68⟩
  | 6, 13 => ⟨pentRows [807538438, 656509576, 706611337, 672991114,
      891326347, 824151692, 689901965, 605064462,
      841025936, 790465298, 639634452, 756977687,
      571346329],72,73⟩
  | 6, 14 => ⟨pentRows [706972550, 807602696, 941920777, 857869834,
      874516747, 621842316, 673056781, 790727822,
      757041807, 690030993, 740560530, 723554070,
      638685208, 774016410],77,78⟩
  | 6, 15 => ⟨pentRows [841386630, 858131336, 740527113, 807506442,
      773984011, 757434892, 707007117, 925143310,
      790956175, 723421456, 958565779, 672173334,
      891752473, 655330972, 1076040483],81,83⟩
  | 6, 16 => ⟨pentRows [807864838, 706940936, 908497161, 790956042,
      724010507, 925011725, 774146446, 858131343,
      673778705, 841519890, 975441557, 740822422,
      1025873561, 689049498, 1092849820, 823366307],86,88⟩
  | 6, 17 => ⟨pentRows [774506758, 908758664, 791415305, 740853258,
      891718283, 875038477, 1076338191, 975573648,
      858328081, 1026264595, 756322326, 1093078807,
      959026201, 722571162, 1126535451, 806687265,
      1244337062],92,93⟩
  | 6, 18 => ⟨pentRows [808030470, 841681032, 942052489, 875040522,
      975639435, 1110249612, 1093178125, 741052814,
      1009323279, 925535760, 824841490, 908855827,
      1042681493, 858624022, 756191127, 791448984,
      891065753, 992449572],97,98⟩
  | 6, 19 => ⟨pentRows [875039878, 841650696, 959219849, 1144001162,
      1026492939, 808061708, 908987789, 824741774,
      858458127, 1059655442, 1160614291, 1227592597,
      1009587863, 773591832, 1680779674, 789976092,
      892080285, 924161312, 1194300578],101,103⟩
  | 6, 20 => ⟨pentRows [1026690182, 1009781768, 959350409, 1043271562,
      993069707, 925666828, 1076565518, 1110609551,
      808555024, 858622225, 1059986195, 1093407124,
      1126927766, 875598487, 1294636954, 841814302,
      1378849568, 942282529, 823464999, 890672553],106,108⟩
  | 6, 21 => ⟨pentRows [858885510, 1462808200, 925962377, 1160975242,
      992970635, 1110609548, 1228018061, 1244927246,
      875891088, 1059949713, 909480722, 975410708,
      1211044501, 1127026966, 1143869335, 1412732312,
      1026561946, 959681052, 941167646, 890672288,
      1008244782],112,113⟩
  | 6, 22 => ⟨pentRows [1211242758, 1144327688, 1345787145, 1899476362,
      1177979531, 992941836, 1110741133, 1127452302,
      959516431, 909380752, 1094060305, 1076892819,
      1261408916, 1043369238, 941791639, 924292632,
      1025021979, 1227984927, 890475298, 1379045923,
      1480071720, 1278416555],117,118⟩
  | 6, 23 => ⟨pentRows [1026852486, 1329141512, 1144100105, 1244926986,
      1178110987, 1194988044, 1211242638, 1228344975,
      1094192272, 959680401, 943298194, 993368467,
      1295062420, 1110774037, 1395824918, 1126927639,
      924324635, 1446189596, 1261935390, 1278614176,
      1008178721, 1043763875, 1429247143],121,123⟩
  | 6, 24 => ⟨pentRows [1698346118, 1161595016, 1279004297, 1194890250,
      1094190859, 1261802764, 1127944589, 1312527503,
      1429805456, 1144394258, 1111068051, 1228148244,
      1043991445, 1362334614, 991697048, 1496749849,
      974624410, 1345654686, 1060966688, 958404129,
      1025217957, 1513298214, 1480006448, 1563925172],126,128⟩
  | 6, 25 => ⟨pentRows [977013638, 959777160, 1110741385, 993101194,
      1094323852, 1228050573, 1060833934, 1194955279,
      1261474704, 1077087377, 1178012946, 1127289620,
      1211241110, 1480136472, 1312034331, 2100999710,
      2084026015, 943036064, 1429969698, 1008440872,
      1043568553, 1143117226, 1564252464, 1379408433,
      1580767923],132,133⟩
  | 6, 26 => ⟨pentRows [1161827590, 1127941256, 1279068810, 1446680459,
      1228870028, 1111230477, 1077645966, 1178208655,
      1194858769, 1027676178, 1245287444, 1413451670,
      1463327511, 1044159128, 1480495257, 1563926042,
      1429641627, 1531023132, 1094751389, 1547114016,
      1312692770, 1765648292, 1209900198, 1631131047,
      1260133293, 1058871470],137,138⟩
  | 6, 27 => ⟨pentRows [1362859782, 1228969224, 1061363465, 1413550986,
      1077480203, 1194889868, 1665276941, 1144653838,
      1094355471, 1211960593, 1547671570, 1480594963,
      1429839381, 1111363223, 1346636952, 1497208731,
      1631753884, 1380028574, 1161730463, 1295981856,
      1176410402, 1614582563, 1681595044, 1329339816,
      1125948329, 1244010667, 1749261108],141,143⟩
  | 6, 28 => ⟨pentRows [1547933446, 1346245512, 1195149321, 1380060810,
      1161566859, 1094977164, 1665440142, 1228835215,
      1413451281, 1429902738, 1396870164, 2420523285,
      1715478550, 1127945239, 1749391257, 1631297050,
      1648401307, 1142922014, 1109659807, 1295982240,
      1699124514, 1243454755, 1833113764, 1463918373,
      1681758502, 1765611561, 1276943404, 1514478125],146,148⟩
  | 6, 29 => ⟨pentRows [1430493318, 1111033224, 1312530057, 1564549002,
      1194953996, 1178472461, 1245810446, 1614846991,
      1631917456, 1598037265, 1346145042, 1497762323,
      1463326229, 1648726807, 1262690072, 1211830681,
      1446940187, 1396315293, 1161302175, 1145214626,
      2487500580, 1094555685, 1413619239, 1296340264,
      1075550638, 1226447151, 2453650101, 1547508918,
      1832658875],152,153⟩
  | 6, 30 => ⟨pentRows [1397197830, 1480563720, 1280053641, 2000961674,
      1631984907, 1682545420, 1195970061, 1212254990,
      1430425359, 1229656208, 1447237777, 1347068178,
      1531677843, 1413811604, 1296175381, 1615108759,
      1782587034, 1766332317, 1176508703, 1497732128,
      1866898340, 1800017701, 1665209254, 1984143529,
      1377934890, 2101915179, 1581719340, 1243388333,
      1310562864, 1646436927],157,158⟩
  | 6, 31 => ⟨pentRows [1229395590, 1430657928, 1397493641, 1330419082,
      1514348555, 1414073740, 1531611789, 1615760526,
      1363480335, 1380223248, 1749392017, 1280117267,
      1665703190, 1648630295, 1346475032, 1733170714,
      1817023388, 1447172893, 1313578144, 1260560801,
      1243683234, 1632244259, 1883479077, 1799527974,
      1464311593, 1598758570, 2101878958, 1565105583,
      1850120368, 1210261426, 1781277636],161,163⟩
  | 6, 32 => ⟨pentRows [1296763782, 1582273032, 1548557833, 1414170634,
      1732551691, 1280315660, 1816765325, 1363419150,
      1665635983, 1649022481, 1447989138, 1431179923,
      1631819028, 1330482837, 1564907670, 1699451672,
      1917133081, 1615632154, 1783144987, 1243651996,
      1261017502, 1951471904, 1514542241, 1313904547,
      1599020839, 1984502440, 1346837803, 2051546032,
      1900387124, 1478697656, 1462018489, 1766596283],166,168⟩
  | 6, 33 => ⟨pentRows [201753734, 235242760, 1496786065, 1412964754,
      1345920787, 1329208852, 1614489109, 1664886550,
      1430069143, 1379802520, 1698637465, 1581261466,
      1631658907, 1715611036, 1396906909, 1514413726,
      1598365855, 1766204704, 1363613857, 1732780834,
      1447631395, 1531583524, 1464539557, 1833706534,
      1481447719, 1548622504, 1817125417, 1800413482,
      1783701547, 1683102892, 1649613613, 1565792302,
      1750408495],172,173⟩
  | 6, 36 => ⟨pentRows [201753734, 235242760, 1278975505, 1430037010,
      1346215699, 1564386580, 1396678549, 1514185366,
      1547805463, 1497538840, 1933815193, 1782884506,
      1816504603, 1648796572, 1917299485, 1967696926,
      1632215455, 1833608992, 1464572833, 1850517154,
      1900914595, 1598987685, 1884267942, 1867556007,
      1615961256, 1582471977, 1767088170, 1800708267,
      1750441644, 1951835181, 1733795118, 1717083183,
      1666816560, 1700436657, 1683724722, 1985784356],186,188⟩
  | 6, 40 => ⟨pentRows [201753734, 235242760, 1380032785, 1497539602,
      1665378451, 1514447764, 1732618645, 1279695766,
      1615308055, 1699260057, 1481219994, 1967828379,
      2135667228, 1598857629, 1649255070, 2068754079,
      2102374176, 2169548961, 2018618274, 2119347747,
      2035526436, 1951705125, 2052434598, 1716953127,
      1985456040, 2086185513, 2002364202, 1935320235,
      1750834860, 1918673709, 1901961774, 1767808431,
      1885315248, 1784716593, 1868668722, 1851956787,
      1801690164, 1835310261, 2154145206, 2187769368],206,208⟩
  | 6, 44 => ⟨pentRows [201753734, 235242760, 1581754129, 1430823442,
      1363779475, 1598727700, 1380687637, 1766631958,
      1666033303, 2286860440, 2135929753, 1750116250,
      2085728539, 1850911132, 1918085917, 1481940382,
      2220208927, 2069278240, 2321003809, 2354623906,
      2186915875, 2304422565, 2254155942, 2103225255,
      1834853160, 2237574825, 2371858986, 2204150955,
      1952556204, 1868734893, 2271456558, 2120525871,
      2053481904, 2338762161, 2036835378, 1936236723,
      2020188852, 1886035509, 2003542326, 1986830391,
      2171446584, 1970183865, 2154800058, 2389751332],226,228⟩
  | 7, 0 => ⟨[],8,9⟩
  | 7, 1 => ⟨pentRows [218432648],11,12⟩
  | 7, 2 => ⟨pentRows [235308424, 252052745],17,19⟩
  | 7, 3 => ⟨pentRows [235472264, 268993801, 319260300],22,24⟩
  | 7, 4 => ⟨pentRows [336299656, 269125001, 302482954, 436930702],28,29⟩
  | 7, 5 => ⟨pentRows [353241096, 386762121, 336398090, 302483084,
      487360913],33,34⟩
  | 7, 6 => ⟨pentRows [370083208, 420480521, 386828554, 437290893,
      403671182, 336234896],37,39⟩
  | 7, 7 => ⟨pentRows [454231304, 437290505, 403868043, 387024909,
      538053390, 420121103, 504432913],42,44⟩
  | 7, 8 => ⟨pentRows [538118664, 420776713, 437355914, 454396172,
      555027341, 605292942, 487328399, 471042192],48,49⟩
  | 7, 9 => ⟨pentRows [538347784, 504759817, 555026826, 571936011,
      672664077, 487328526, 471304207, 453806737,
      857051799],53,54⟩
  | 7, 10 => ⟨pentRows [756520712, 505022089, 588809994, 554929419,
      605554700, 487459343, 521734929, 537758738,
      706382995, 689539989],57,59⟩
  | 7, 11 => ⟨pentRows [639403912, 622430985, 723192714, 538709515,
      555288972, 689605645, 521996814, 655626000,
      588909841, 571313298, 773557909],62,64⟩
  | 7, 12 => ⟨pentRows [622593416, 605783689, 656279818, 588517260,
      706709518, 554536079, 1092426897, 773523987,
      840797077, 740232214, 722472730, 874417820],68,69⟩
  | 7, 13 => ⟨pentRows [605523592, 639143689, 572099722, 622497163,
      589007884, 740069389, 773689486, 756977551,
      723488272, 706776337, 656509714, 690129811,
      673417876],73,74⟩
  | 7, 14 => ⟨pentRows [655953928, 605687305, 572198026, 672927499,
      622660876, 807276942, 790565007, 773853072,
      757141137, 740429202, 690162579, 723782676,
      707070741, 824578829],77,79⟩
  | 7, 15 => ⟨pentRows [572165512, 689672329, 672960394, 656248459,
      639536397, 840929934, 824217999, 857838096,
      807571473, 790859538, 774147603, 723880980,
      757501077, 740789142, 875074828],82,84⟩
  | 7, 16 => ⟨pentRows [589041160, 706547977, 605949322, 891229579,
      689966860, 740364301, 857871118, 908268559,
      874779280, 925176721, 841355410, 824643475,
      807931540, 757664917, 791285014, 774573079],88,89⟩
  | 7, 18 => ⟨pentRows [639569673, 689967114, 740364555, 773984652,
      757272717, 1008998286, 958731663, 908465040,
      891753105, 992482578, 975770643, 808062612,
      942346773, 875302806, 825036183, 858656280,
      841944345, 1026562952],97,99⟩
  | 7, 19 => ⟨pentRows [572558728, 757174921, 790795018, 706973580,
      807703053, 1042651278, 958829967, 1026004752,
      942183441, 875139474, 992646291, 1059821076,
      841781013, 1009619862, 909021207, 858754584,
      892374681, 976326810, 1077058443],102,104⟩
  | 7, 20 => ⟨pentRows [790762504, 656609161, 723783946, 1042618891,
      1109793676, 1025972365, 1076369806, 774443023,
      757731088, 892015249, 1093408786, 992810131,
      1059984916, 976163605, 842010262, 959517079,
      942805144, 1009979929, 1127486746, 909446683],108,109⟩
  | 7, 22 => ⟨pentRows [807736456, 723915145, 1109859466, 774377995,
      757666060, 1143610254, 1126898319, 1093409040,
      791482257, 908989074, 1009718547, 1177557396,
      1211177493, 1026692118, 1194530967, 942936216,
      1060443033, 1161172506, 1077351195, 993529884,
      976817949, 1228545805],117,119⟩
  | 7, 23 => ⟨pentRows [975608200, 807900169, 774410890, 740921611,
      1143643276, 824939022, 757895055, 1043175312,
      1261346193, 1177524882, 1227922323, 1194433044,
      1244830485, 1010013078, 1211406615, 1110807960,
      943099929, 1060606746, 1127781531, 1161401628,
      1027248285, 1077645726, 1279041677],122,124⟩
  | 7, 24 => ⟨pentRows [1227366664, 1076435977, 1328161546, 858461323,
      1244405644, 1294803085, 757993486, 959387023,
      892343056, 842076433, 993137938, 976426003,
      1144264852, 926224789, 1127618326, 1278679831,
      1010307736, 1194923929, 1027215898, 1312496155,
      1262229532, 1211962909, 1044254878, 1161761695],128,129⟩
  | 7, 26 => ⟨pentRows [925571080, 858527113, 1361912715, 1412310156,
      1378820877, 976230030, 842076687, 993138192,
      942871569, 1328815890, 1010111763, 1211505300,
      1245125397, 1127749398, 1396252311, 1345985688,
      1278941721, 1060901658, 1262295195, 1077809820,
      1161761949, 1145050014, 1094783391, 1312954272,
      1111691553, 1430529674],137,139⟩
  | 7, 27 => ⟨pentRows [892114696, 942512137, 1412343178, 1395631243,
      825266829, 1076992398, 842174991, 1345560720,
      1429512849, 1194695442, 1362534291, 1027052820,
      993563541, 1043960982, 1295686551, 1127978520,
      1279040025, 1379769498, 1446944283, 1212126876,
      1111528221, 1463917854, 1178768415, 1245943200,
      1329895329, 1145409954, 1481025292],142,144⟩
  | 7, 30 => ⟨pentRows [1546726024, 926029705, 842208267, 1563699468,
      1026889869, 1077287310, 1043798031, 1580738448,
      976819473, 1345986450, 1396383891, 1279007892,
      1446846741, 1597908246, 1530864279, 1514152344,
      1312889625, 1363287066, 1178801691, 1145312412,
      1464147357, 1212552606, 1262950047, 1296570144,
      1414076961, 1196036898, 1229656995, 1481382564,
      1615666725, 1632513162],157,159⟩
  | 7, 31 => ⟨pentRows [1630711048, 1613998986, 1597287051, 1010145420,
      1228316301, 1664592654, 943232271, 1060739088,
      1161468561, 1278975378, 1094490003, 1044223380,
      1245616917, 1530897174, 1346411799, 1581360024,
      1547870745, 1497604122, 1397005467, 1212520092,
      1128698781, 1413979038, 1380489759, 1363777824,
      1649058081, 1330353954, 1313642019, 1263375396,
      1296995493, 1481611686, 1683009161],162,164⟩
  | 7, 34 => ⟨pentRows [876025480, 1782067465, 1262035210, 1245323275,
      1815818380, 1614555661, 993859342, 1061034127,
      1681861264, 1665149329, 1145117074, 1027740948,
      1229134485, 1447305366, 1581589527, 1178998680,
      1531388313, 1799891226, 1732847259, 1464475164,
      1749755421, 1330387230, 1699554207, 1498291488,
      1347360801, 1481644962, 1515265059, 1314002340,
      1767056037, 1364465190, 1599413415, 1565924136,
      1716985641, 1834495507],177,179⟩
  | 7, 35 => ⟨pentRows [943233160, 876189193, 926586634, 1648077835,
      1161600268, 1748872717, 1245617806, 1765780879,
      1111529872, 1262591377, 1413652882, 1799597203,
      1044682132, 1296407701, 1581687958, 1715972119,
      1816701592, 1867099033, 1699391002, 1196136091,
      1665967132, 1833805981, 1632543262, 1515167263,
      1615896736, 1850844961, 1397922082, 1381210020,
      1783931685, 1683333030, 1448515623, 1733795880,
      1566087849, 1599707946, 1884989347],182,184⟩
  | 7, 38 => ⟨pentRows [2017278088, 1933456777, 1161764362, 1212161803,
      1312891276, 1816277005, 1195580686, 1950626575,
      1061492752, 1363550226, 1967600019, 2001220116,
      1112086293, 1867132182, 1766533527, 1347165336,
      1632445593, 1699620378, 1531912347, 1917856668,
      1649484573, 1414667166, 1834166175, 1431575328,
      1381308705, 1851139746, 1448548899, 1733829156,
      1599675813, 1884956070, 1583029287, 1482430632,
      1566382761, 1549670826, 1499404203, 1751129772,
      1986077997, 2036479249],197,199⟩
  | 7, 42 => ⟨pentRows [1363354888, 977541385, 1178934922, 2202418315,
      1145511052, 2152217101, 1263083278, 1632250255,
      2219522704, 2186033425, 1162680850, 2169386899,
      1464803733, 2001744150, 1750149399, 1615996056,
      1498620057, 1280579994, 1985293851, 1784031132,
      1901537949, 2069376798, 1700340639, 1817847456,
      1885022241, 2086415778, 2052926499, 1801331748,
      2019502629, 2137009446, 1566645159, 2103585576,
      1734549417, 1600396074, 1717902891, 1667636268,
      1852252461, 1835540526, 1768496559, 1684675248,
      2120951601, 2238462356],217,219⟩
  | 7, 46 => ⟨pentRows [1229529352, 1296704137, 1615539082, 2420917003,
      2353873036, 1984836877, 1179589647, 1330651152,
      2387689233, 2370977298, 1498620819, 2069115924,
      2186622741, 2153133462, 1280776983, 2035822872,
      2136552345, 2052731034, 1583030811, 1415322780,
      1448942877, 2019437982, 1902061983, 2405447712,
      2304849057, 1935812898, 1667440803, 1516510116,
      1969563813, 1684414374, 1952917287, 1701322536,
      1919493417, 2288660394, 1718296107, 2272013868,
      1869423021, 2322476718, 2205100719, 2003838000,
      1836129969, 1819418034, 2104698291, 2339646516,
      2222270517, 2440446606],237,239⟩
  | 8, 0 => ⟨[],9,10⟩
  | 8, 2 => ⟨pentRows [268895625, 252085770],17,19⟩
  | 8, 3 => ⟨pentRows [268928649, 302548746, 336168459],24,25⟩
  | 8, 4 => ⟨pentRows [302548489, 319293322, 453741195, 420218637],29,30⟩
  | 8, 5 => ⟨pentRows [336365577, 353273610, 369723659, 386795660,
      403539853],33,35⟩
  | 8, 6 => ⟨pentRows [487655433, 386794890, 369756300, 420481421,
      403670926, 588286610],38,40⟩
  | 8, 7 => ⟨pentRows [403834121, 420186379, 487754380, 471009805,
      437192590, 538151056, 571575059],44,45⟩
  | 8, 8 => ⟨pentRows [454395529, 588483466, 521144971, 437651340,
      487885326, 470583440, 605359122, 571738899],49,50⟩
  | 8, 9 => ⟨pentRows [840472329, 487394186, 555189899, 521571468,
      588777358, 470878352, 672532882, 537758356,
      622169110],53,55⟩
  | 8, 10 => ⟨pentRows [504466825, 723192970, 605587083, 538511116,
      639109647, 554602000, 572164497, 521767570,
      655854870, 706350103],58,60⟩
  | 8, 11 => ⟨pentRows [622463369, 572166026, 739970059, 555484812,
      773426958, 538774287, 605850768, 790465169,
      638684562, 672894228, 655265303],64,65⟩
  | 8, 12 => ⟨pentRows [706741769, 672959626, 740264971, 773687949,
      756878094, 807144975, 656314000, 689672593,
      621743506, 571443731, 891228311, 840831002],69,70⟩
  | 8, 13 => ⟨pentRows [689932169, 706546442, 639733515, 790531212,
      757074061, 740231694, 621841808, 673222162,
      958533267, 908135317, 891457560, 722603930,
      924717474],73,75⟩
  | 8, 14 => ⟨pentRows [707005193, 740460042, 841289099, 723519373,
      773950606, 807602576, 690000145, 908298898,
      672305556, 655561239, 757206680, 924684442,
      891588508, 857804830],78,80⟩
  | 8, 15 => ⟨pentRows [706416905, 740037002, 672993035, 723390476,
      656346509, 689966606, 857805455, 891425552,
      874713617, 841224338, 824512403, 807800468,
      757533845, 791153942, 774442007],84,85⟩
  | 8, 16 => ⟨pentRows [723292553, 756912650, 639536651, 740266124,
      689999501, 924947726, 891458447, 774082448,
      941921297, 908432018, 874942739, 858230804,
      841518869, 791252246, 824872343, 808160408],89,90⟩
  | 8, 17 => ⟨pentRows [673058825, 773788298, 757076363, 690032396,
      924980621, 941823247, 740560528, 874844689,
      807800722, 958862227, 891818260, 975770389,
      908726422, 824905111, 858525208, 841813273,
      992876430],93,95⟩
  | 8, 18 => ⟨pentRows [656379785, 706777226, 807506699, 757240076,
      790860173, 992253710, 941986960, 1009161745,
      958895122, 1026069907, 925471252, 841649941,
      975934102, 908890135, 858623512, 892243609,
      875531674, 1043372175],98,100⟩
  | 8, 20 => ⟨pentRows [1143119369, 774083210, 723816587, 841323404,
      791056781, 891786254, 1109957135, 1059690512,
      908759825, 1043043986, 1126996115, 858624020,
      1026462869, 1093637654, 1076925719, 993104408,
      976392473, 926125850, 959745947, 943034012],109,110⟩
  | 8, 21 => ⟨pentRows [723784073, 891622922, 690360076, 908530957,
      824709646, 1009325839, 1126832656, 1059788689,
      1143740818, 976032787, 1160648980, 1093605013,
      925896982, 1177622551, 942805144, 1026757273,
      1077154714, 959778715, 993398812, 1110905629,
      1194860299],113,115⟩
  | 8, 22 => ⟨pentRows [656773001, 690393098, 841454603, 908629388,
      1227464333, 959092238, 942380303, 1177328528,
      1076729873, 1160682002, 1194302099, 1144035476,
      1110546197, 1211275670, 1127454359, 1010078360,
      993366425, 976654490, 1043829275, 1094226716,
      1060737310, 1245353885],118,120⟩
  | 8, 24 => ⟨pentRows [1160289929, 774476426, 1311416843, 875271308,
      858559373, 942511502, 1345233167, 1261411856,
      976262417, 925995794, 1295162771, 1077122708,
      1228184213, 1194694934, 1278647063, 1178048408,
      960008345, 1245288602, 1044025883, 1127978012,
      1211930141, 1060999454, 1094619551, 1329567776],129,130⟩
  | 8, 25 => ⟨pentRows [925505417, 858461450, 942413579, 1244471053,
      841880206, 875500303, 1362108688, 1328619409,
      1009915282, 1295195539, 1211374228, 1312103701,
      1379278486, 1278679831, 959975704, 1077482521,
      1178211994, 1262164123, 1195120156, 1161630877,
      1144918942, 1094652319, 1128272416, 1346443297,
      1396843660],133,135⟩
  | 8, 26 => ⟨pentRows [942381065, 908891659, 1429054732, 925799821,
      976197262, 892375951, 1043437456, 959616145,
      1345560466, 1379180563, 1412800660, 1328979349,
      1362599446, 1396219543, 1211734168, 1262131609,
      1295751706, 1279039771, 1228773148, 1111397149,
      1195349278, 1178637343, 1128370720, 1161990817,
      1145278882, 1447339786],138,140⟩
  | 8, 28 => ⟨pentRows [1546562057, 1479518090, 1043372555, 1529980940,
      1496491661, 1026791438, 993302159, 1312137104,
      1094097041, 976721042, 943231763, 1178179988,
      1111136021, 1362861590, 1446813719, 1513988504,
      1195284377, 1145017754, 1279301915, 1380031388,
      1430428829, 1162056734, 1397004959, 1262851616,
      1246139681, 1464310562, 1229493155, 1212781220],149,150⟩
  | 8, 29 => ⟨pentRows [1546660361, 1496393738, 993138827, 959649548,
      842273549, 892670990, 943068431, 1127684624,
      1329078161, 1530471698, 1161435539, 1362829076,
      1446781205, 1262295830, 1514021399, 1480532120,
      1430265497, 1178670619, 1463950876, 1396906909,
      1564745758, 1313151007, 1212552352, 1296504481,
      1279792546, 1229525923, 1380587428, 1581980965,
      1598825370],153,155⟩
  | 8, 30 => ⟨pentRows [1630645258, 1563601291, 1077123724, 1614064141,
      1094031886, 1026987919, 959943952, 1111005457,
      1144625554, 1044026899, 1446748564, 1346149909,
      1513988758, 1547608855, 1581228952, 1312856857,
      1363254298, 1245878299, 1229166364, 1464114589,
      1212519838, 1430690719, 1497865504, 1598594977,
      1380554914, 1330288291, 1263244324, 1296864421,
      1280152486, 1649323401],158,160⟩
  | 8, 32 => ⟨pentRows [1731506057, 1010145674, 1664527499, 1714924940,
      1094228621, 1127848718, 1111136783, 1077647504,
      1698474641, 1061000978, 1463722643, 1581229460,
      1749068309, 1396809494, 1614980375, 1229166872,
      1212454937, 1564844570, 1380359195, 1648862108,
      1447599389, 1279891358, 1682613023, 1481350304,
      1296864929, 1548590498, 1313773091, 1515166628,
      1632673445, 1330746662, 1364366759, 1347654824],169,170⟩
  | 8, 33 => ⟨pentRows [1748381705, 1060575883, 1161305356, 1111038733,
      1782197902, 1731931279, 1279008400, 1044190993,
      1144920466, 1765747603, 1262492692, 1681991701,
      1581393046, 1128470167, 1631855896, 1329929113,
      1598432026, 1648829467, 1548230812, 1481186845,
      1296701470, 1699423135, 1363941664, 1531780513,
      1515068578, 1448024611, 1313871268, 1431378085,
      1414666150, 1716723751, 1398019624, 1381307689,
      1800810890],173,175⟩
  | 8, 34 => ⟨pentRows [1748480009, 1832432138, 1245290507, 1127914508,
      1799073677, 1732029710, 1161665423, 1295949584,
      1279237649, 1195416338, 1782688787, 1816308884,
      1111725845, 1665443606, 1581622295, 1179031448,
      1766303770, 1430822299, 1548329116, 1330289053,
      1447795870, 1229755807, 1263375904, 1414437409,
      1380948130, 1716560419, 1397856292, 1364367013,
      1649647270, 1700044711, 1633000744, 1565956777,
      1532467498, 1851304857],178,180⟩
  | 8, 36 => ⟨pentRows [1010473481, 1933292810, 1547479307, 1044224396,
      1849602317, 1883222414, 1128307343, 1061263376,
      1195547537, 1766042642, 1246010387, 1732618772,
      1682352149, 1179097238, 1699260311, 1464442904,
      1900719257, 1716233882, 1431084443, 1598923292,
      1867426205, 1582276766, 1280349983, 1313970080,
      1800578465, 1918085282, 1532271779, 1565891876,
      1633066661, 1834460198, 1750638887, 1817813672,
      1515886889, 1448842922, 1616681771, 1952294060],189,190⟩
  | 8, 37 => ⟨pentRows [1245454601, 1866281738, 1950233867, 1883189900,
      1128274829, 1312891022, 1916940815, 1279467152,
      1933848977, 1262820626, 1212554003, 1179064724,
      1497899669, 1229527574, 1347034264, 1833642649,
      1967926810, 1816996123, 1850616220, 1800349597,
      1901079070, 1515265567, 1599217696, 1364400289,
      1616125858, 1767187363, 1633034020, 1750540837,
      1465391398, 1582898215, 1448744872, 1566251689,
      1985750698, 1482495787, 1532893228, 1734286765,
      2002792727],193,195⟩
  | 8, 38 => ⟨pentRows [2000533385, 1916712074, 1849668107, 1413522445,
      1245814414, 1967305615, 1094949136, 1313120017,
      1715841682, 1128700051, 1548199060, 1279826965,
      1699325974, 1179293719, 1833675544, 1984737049,
      1934470426, 1900981147, 1380948892, 1263572893,
      1817290654, 1498586527, 1397987872, 1616158753,
      1565892130, 1532402851, 1750573732, 1666752421,
      1482267046, 1784324647, 1633393960, 2036115625,
      1801298218, 1600035499, 2019534508, 1650498349,
      1952555950, 2053289996],198,200⟩
  | 8, 40 => ⟨pentRows [1967175305, 2101459466, 2017638155, 2051258252,
      1296343181, 2135275790, 1078368527, 1279762064,
      1749593105, 1196006162, 1179294227, 1766566676,
      1582081301, 2152576406, 1414438679, 2068820504,
      1733339033, 1532076314, 1263704219, 1884531356,
      1817487389, 1498783262, 1666622111, 1649910176,
      1515756833, 1784259746, 2035985315, 1985718692,
      1549573157, 1935517478, 1600036007, 1717542824,
      1566612137, 1617009578, 1700961707, 2086906028,
      2120526125, 1902486062, 1634113967, 2003280944],209,210⟩
  | 8, 42 => ⟨pentRows [2068035977, 2118433418, 1279631627, 2219228300,
      2085074957, 1397269262, 2101983119, 1347068048,
      1649125649, 2135734034, 1431150995, 1213110932,
      1246731029, 1917890198, 2203170455, 2052239768,
      1465098137, 2153034650, 1314232859, 1498849052,
      1951902749, 1901636126, 1801037471, 1549442720,
      2237379233, 1532796194, 1583193635, 1751032484,
      1600101797, 1818272678, 1784783399, 1617075368,
      2003019689, 1768202282, 1634048939, 1986438572,
      2187832109, 1718131759, 2020189360, 2171250865,
      1684773298, 2255269166],218,220⟩
  | 8, 44 => ⟨pentRows [1246142729, 2319958154, 2286468875, 2202647564,
      1363845773, 1397465870, 1582082063, 1716366224,
      1196333969, 1833938450, 1263574163, 2052174740,
      1230150293, 1381211798, 1414831895, 1297455896,
      2253829913, 2220340634, 2186851355, 1952033948,
      2237314205, 1935387422, 1599905951, 2304619808,
      1969138337, 1868539682, 2086710563, 2153885348,
      2137173413, 2103684134, 2271522983, 2355475112,
      1684446761, 1667734826, 1651022891, 2338959404,
      2070587309, 2037098030, 1986831407, 1919787440,
      1886298161, 1819254194, 1903206323, 2003935796],229,230⟩
  | 8, 46 => ⟨pentRows [1196007305, 2387264138, 2336997515, 2118957452,
      2102245517, 2286861710, 2370813839, 2303769872,
      1683073553, 1616029586, 1431544211, 1263836180,
      1364565653, 1314299030, 1381473815, 1968746264,
      1700374169, 1566220826, 2153493275, 1918675741,
      1465752862, 2321462815, 1767875872, 2422257697,
      1667342626, 1734517411, 1868801572, 1784980261,
      2271588646, 2036771239, 2003281960, 2221452841,
      2204740906, 2188028971, 2355867820, 1953276973,
      2255334574, 1852743727, 1836031792, 1802542513,
      1752275890, 2440212403, 2087953588, 2406788533,
      1987420342, 2457254940],238,240⟩
  | 8, 48 => ⟨pentRows [1481418761, 1162714634, 2253307403, 2404368908,
      1532012429, 1599187214, 1649584655, 1280548496,
      1498719377, 2471870738, 2539045523, 2354560148,
      2438512277, 1750706582, 1448779799, 2321267096,
      1365023897, 1734190874, 2053025819, 2153755292,
      1465949597, 2556542366, 1549967135, 2338567712,
      2170859681, 2422585250, 2288431907, 2506602788,
      2456336165, 1768530470, 2204806823, 2490087080,
      1785504041, 2372776490, 1802412203, 2020583084,
      2003871149, 2272374062, 1987224623, 1970512688,
      2390011697, 1953866162, 1903599539, 2524426676,
      2306386613, 2138678582, 1887083831, 2122032056],249,250⟩
  | 8, 50 => ⟨pentRows [1179623177, 1481680778, 1280418059, 1246928780,
      2639513741, 2404696334, 2555757839, 2539045904,
      2421669905, 1431872018, 1717152275, 1549444244,
      1801169813, 2271000854, 1381867031, 2237576984,
      2573189273, 2204153114, 1734452891, 2221061276,
      1684251677, 2103750686, 1667605151, 2389096352,
      2590489889, 1953016226, 2087300387, 2523576740,
      1701552293, 1970055206, 2624437031, 2507060905,
      2339352874, 2305863595, 2255596972, 1819451437,
      2121509038, 2037687727, 2356522672, 2004263857,
      2138548018, 2474160307, 2608444468, 1903861429,
      1887149494, 2491199287, 2373823288, 2071896505,
      2457840826, 2659236904],258,260⟩
  | 8, 54 => ⟨pentRows [2706754570, 2673265291, 2606221324, 1448649997,
      2522465422, 2723858959, 1968943888, 1599907729,
      1667082514, 1583261203, 2757740692, 1767942805,
      1466016022, 2590163479, 2657338264, 1818536473,
      1734715162, 1919331355, 2355607708, 1835575453,
      2338961182, 2792014879, 2406201376, 2087497249,
      1634574370, 2641280419, 1936697380, 2775629989,
      1752277414, 2255663143, 1802740264, 2205461929,
      1953867178, 2843131819, 2826419884, 2390274349,
      2625222574, 2809838767, 2474357296, 2004657073,
      1987945138, 2021565235, 2373954868, 2575348405,
      2189534902, 2692920631, 2323884472, 2156176441,
      2458234042, 2542186171, 2055708604, 2240324797,
      2122948798, 2861224329],278,280⟩
  | 8, 58 => ⟨pentRows [3009140105, 2656881290, 2975716235, 3042891020,
      2522858765, 2489369486, 2036446607, 3026375312,
      1566811793, 2674181906, 1785048083, 1516675988,
      1869065621, 1500029462, 2926169111, 2372582168,
      1768663193, 1970056730, 1819126043, 2792277404,
      2691678749, 1836099614, 2943469727, 2255664032,
      1702077089, 2960443298, 2020977443, 2591472548,
      1752670630, 2239279015, 2826551464, 2608511401,
      1903928362, 2893857067, 2155719340, 2071898029,
      2709502510, 2088806191, 2910961456, 2206378417,
      2055447730, 2726606899, 2575676212, 2458300213,
      2139596086, 2542317751, 2106172216, 2357897785,
      2425072570, 2626466107, 2844636988, 2291050045,
      2643439678, 2307958207, 2744234560, 2995960129,
      2761142722, 3063204261],298,300⟩
  | 8, 62 => ⟨pentRows [1432462985, 3110262794, 3093550859, 3211057676,
      1650830093, 1600563470, 3127367183, 1885909136,
      2422849553, 3144340754, 1567335827, 1835838740,
      2104341653, 3161379734, 2909784983, 1718658968,
      1685169689, 2758985114, 1752409883, 2037690140,
      2591407901, 3229012382, 2323101215, 3011037728,
      2943993761, 3195719330, 2273030819, 2726084516,
      2575153829, 3179203622, 2709503399, 2676014120,
      2625747497, 2357375402, 2609100971, 2189732780,
      2793782573, 2995176110, 2978464175, 1988666288,
      3247032497, 2223679922, 2458628147, 2089591988,
      2660087093, 2307828278, 2257561655, 2777724728,
      2475797945, 2173871162, 2845030331, 2509548733,
      2392172734, 2526456895, 3063397312, 2878911937,
      2828645314, 3046816195, 2375787844, 2694622789,
      3080567110, 3265184828],318,320⟩
  | 8, 66 => ⟨pentRows [1516742921, 1718136458, 2204744716, 3379224205,
      2120988814, 3329022991, 3261979024, 2976829585,
      2171582482, 1987097107, 3346127380, 3228751381,
      3396590230, 3295991575, 1970646808, 3078016921,
      2222437786, 1735960219, 1870244380, 1819977757,
      3447445534, 1786553887, 3212693536, 3112094881,
      2390734498, 3162557731, 2625748132, 3431126053,
      2877539110, 2911159207, 2139466792, 2860957993,
      2156374954, 2475209899, 2810822188, 2743778221,
      3364605358, 2525803567, 2324540848, 2760817201,
      2425335730, 3197158963, 2794568116, 2509418677,
      2945695030, 3147088567, 2291509432, 2492902969,
      2660741818, 3281568955, 2644095292, 2409277885,
      2342233918, 3416049343, 3130899904, 2996746561,
      2543823682, 2443225027, 2560731844, 3248668357,
      2778968134, 2846142919, 2460329416, 3064379209,
      2728897738, 3467174539],338,340⟩
  | 8, 70 => ⟨pentRows [1852683017, 3496928138, 3530548235, 3597723020,
      3463569677, 3379748366, 2356395664, 3195328273,
      3396721810, 2088154387, 2054665108, 3581468821,
      2390342806, 1803201175, 1836821272, 3632062489,
      2122166938, 2004790939, 1954524316, 2223027229,
      3313619998, 3296908063, 1904453920, 3129265441,
      3515209762, 1988536867, 2844246820, 2475210661,
      2894709670, 3649755559, 3565934248, 2643245737,
      3029190058, 2995700779, 2408559148, 2979054253,
      2777791534, 2425532719, 2861809072, 2945761201,
      2442506290, 3331770931, 2459414452, 3482897845,
      3080306998, 3214591159, 3097215160, 3147612601,
      2879240506, 3550399675, 2510269756, 2678108605,
      2376181822, 2812458175, 2695082176, 2544151489,
      3617966914, 3433481539, 3282550852, 2728963909,
      2712251974, 3064641607, 2561386696, 2746002889,
      3048060490, 3182344651, 2662312396, 2763041869,
      2628888526, 3669157519],358,360⟩
  | _, _ => ⟨[],0,0⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem valid4 (r : ℕ) (small : r ≤ limit 4 ∨ ¬ grows 4 r)
    (_special : 4 = 8 → r ≠ 1) : (plan 4 r).Valid 4 r := by
  have concrete : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=20 ∨ r=21 ∨ r=24 ∨ r=25 ∨ r=28 ∨ r=29 ∨ r=32 ∨ r=36 ∨ r=40 := by
    simp only [limit,grows,seed] at small
    split_ifs at small <;> omega
  rcases concrete with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply PentagonPlan.valid_of_check <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem valid5 (r : ℕ) (small : r ≤ limit 5 ∨ ¬ grows 5 r)
    (_special : 5 = 8 → r ≠ 1) : (plan 5 r).Valid 5 r := by
  have concrete : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 ∨ r=26 ∨ r=27 ∨ r=28 ∨ r=29 ∨ r=30 ∨ r=31 ∨ r=34 ∨ r=38 ∨ r=42 := by
    simp only [limit,grows,seed] at small
    split_ifs at small <;> omega
  rcases concrete with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply PentagonPlan.valid_of_check <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem valid6 (r : ℕ) (small : r ≤ limit 6 ∨ ¬ grows 6 r)
    (_special : 6 = 8 → r ≠ 1) : (plan 6 r).Valid 6 r := by
  have concrete : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 ∨ r=26 ∨ r=27 ∨ r=28 ∨ r=29 ∨ r=30 ∨ r=31 ∨ r=32 ∨ r=33 ∨ r=36 ∨ r=40 ∨ r=44 := by
    simp only [limit,grows,seed] at small
    split_ifs at small <;> omega
  rcases concrete with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply PentagonPlan.valid_of_check <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem valid7 (r : ℕ) (small : r ≤ limit 7 ∨ ¬ grows 7 r)
    (_special : 7 = 8 → r ≠ 1) : (plan 7 r).Valid 7 r := by
  have concrete : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=26 ∨ r=27 ∨ r=30 ∨ r=31 ∨ r=34 ∨ r=35 ∨ r=38 ∨ r=42 ∨ r=46 := by
    simp only [limit,grows,seed] at small
    split_ifs at small <;> omega
  rcases concrete with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply PentagonPlan.valid_of_check <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem valid8 (r : ℕ) (small : r ≤ limit 8 ∨ ¬ grows 8 r)
    (special : 8 = 8 → r ≠ 1) : (plan 8 r).Valid 8 r := by
  have concrete : r=0 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=24 ∨ r=25 ∨ r=26 ∨ r=28 ∨ r=29 ∨ r=30 ∨ r=32 ∨ r=33 ∨ r=34 ∨ r=36 ∨ r=37 ∨ r=38 ∨ r=40 ∨ r=42 ∨ r=44 ∨ r=46 ∨ r=48 ∨ r=50 ∨ r=54 ∨ r=58 ∨ r=62 ∨ r=66 ∨ r=70 := by
    simp only [limit,grows,seed] at small
    split_ifs at small <;> omega
  rcases concrete with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply PentagonPlan.valid_of_check <;> decide +kernel

theorem valid (w r : ℕ) (hw : 4 ≤ w) (up : w ≤ 8) (small : r ≤ limit w ∨ ¬ grows w r)
    (special : w=8 → r ≠ 1) : (plan w r).Valid w r := by
  interval_cases w
  · exact valid4 r small special
  · exact valid5 r small special
  · exact valid6 r small special
  · exact valid7 r small special
  · exact valid8 r small special

end PentagonTable
end TwoHams
end

/- PentagonSpecial -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

private theorem small31 : Realizes (Circulant 31 (jumps 8))ᶜ (bulk 31 0 0 1 2) := by
  let d : Fin 5 → ℕ := ![9,11,13,14,15]
  let positive : Fin 5 → Bool := ![true,true,true,true,true]
  let v (i : Fin 5) : Fin 31 := if positive i then ↑(d i) else -↑(d i)
  have pent := signed_quintuple d (by decide) (by decide) positive v (fun _ => rfl) (by decide)
  let H : Finset ℕ := {10,12}
  have hams := coprime_hams (n:=31) H (by unfold Short; decide) (by decide)
  have un : Finset.univ.image d ∪ H = Finset.Icc 9 (31/2) := by decide
  have sh : Short 31 (Finset.Icc 9 (31/2)) := by
    intro j hj
    have := Finset.mem_Icc.mp hj
    omega
  have both := join_jumps (un.symm ▸ sh) (by decide) pent hams
  rw [un,show Finset.Icc 9 (31/2) = Finset.Icc (8+1) (31/2) by rfl,complement_interval 8 (by decide)] at both
  exact both

private theorem small33 : Realizes (Circulant 33 (jumps 8))ᶜ (bulk 33 0 0 1 3) := by
  let d : Fin 5 → ℕ := ![9,11,12,15,16]
  let positive : Fin 5 → Bool := ![true,true,true,false,true]
  let v (i : Fin 5) : Fin 33 := if positive i then ↑(d i) else -↑(d i)
  have pent := signed_quintuple d (by decide) (by decide) positive v (fun _ => rfl) (by decide)
  let H : Finset ℕ := {10,13,14}
  have hams := coprime_hams (n:=33) H (by unfold Short; decide) (by decide)
  have un : Finset.univ.image d ∪ H = Finset.Icc 9 (33/2) := by decide
  have sh : Short 33 (Finset.Icc 9 (33/2)) := by
    intro j hj
    have := Finset.mem_Icc.mp hj
    omega
  have both := join_jumps (un.symm ▸ sh) (by decide) pent hams
  rw [un,show Finset.Icc 9 (33/2) = Finset.Icc (8+1) (33/2) by rfl,complement_interval 8 (by decide)] at both
  exact both

theorem width_eight_one {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (h : ℕ) (hh : 2 ≤ h) (total : 8+5+h = n/2) :
    Realizes (Circulant n (jumps 8))ᶜ (bulk n 0 0 1 h) := by
  obtain ⟨k,hk⟩ := odd
  by_cases low : h < 4
  · rcases (show n=31 ∧ h=2 ∨ n=33 ∧ h=3 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact small31
    · exact small33
  let P : PentagonRow := ⟨9,10,11,14,16⟩
  let A : Finset ℕ := {12,13}
  let B : Finset ℕ := {15,17}
  let J := Finset.Icc 9 17
  have union : P.labels.toFinset ∪ (A ∪ B) = J := by decide
  have short : Short n J := by intro d hd; have := Finset.mem_Icc.mp hd; omega
  have s := union.symm ▸ short
  have pent := P.realizes (by decide) (by decide) (fun d hd => s d (Finset.mem_union_left _ hd))
  have ab := join_jumps (fun d hd => s d (Finset.mem_union_right _ hd))
    (show Disjoint A B by decide) (pairs 12 (by decide) (by omega))
    (distance_two_pair ⟨k,hk⟩ pairs 15 (by decide) (by omega))
  have base := join_jumps s (by decide) pent ab
  rw [union] at base
  have tail := hamTail_of_pairs ⟨k,hk⟩ pairs (w:=17) (h:=h-4) (by omega)
  rw [← complement_interval _ (by omega)] at tail
  let T := Finset.Icc 18 (n/2)
  have all : J ∪ T = Finset.Icc 9 (n/2) := by ext; simp [J,T]; omega
  have ds : Disjoint J T := by
    rw [Finset.disjoint_left]
    intro d hj ht
    have := (Finset.mem_Icc.mp hj).2
    have := (Finset.mem_Icc.mp ht).1
    omega
  have sh : Short n (Finset.Icc 9 (n/2)) := by intro d hd; have := Finset.mem_Icc.mp hd; omega
  have full := join_jumps (all.symm ▸ sh) ds base tail
  rw [all,show Finset.Icc 9 (n/2) = Finset.Icc (8+1) (n/2) by rfl,complement_interval 8 (by omega)] at full
  simpa only [jumps,show ¬ (8=5 ∨ 8=6) by decide,if_false,bulk,parts,rep,Nat.zero_mul,
    Nat.one_mul,Multiset.replicate_zero,zero_add,add_assoc,← Multiset.replicate_add,
    show 2+(2+(h-4)) = h by omega] using full

end TwoHams
end

/- PentagonExtend -/
section
open SimpleGraph

namespace TwoHams

theorem extend_pentagon_plan {w s m : ℕ} {P : PentagonPlan} (old : P.Valid w s)
    (block : PentagonBlock (w+5*s+2) m) : ∃ Q : PentagonPlan, Q.Valid w (s+m) := by
  obtain ⟨len,ok,nd,uv,cov⟩ := old
  obtain ⟨L,ll,balanced,fresh,cover⟩ := block
  refine ⟨⟨P.rows++L,P.u,P.v⟩,?_,?_,?_,uv,?_⟩
  · simp [len,ll]
  · intro x hx
    exact (List.mem_append.mp hx).elim (ok x) (balanced x)
  · let A := P.rows.flatMap PentagonRow.labels
    let B := L.flatMap PentagonRow.labels
    let C := [P.u,P.v]
    have oldB (x : ℕ) (h : x ∈ A++C) : x ≤ w+5*s+2 := by
      have hx := List.mem_toFinset.mpr h
      change x ∈ ((P.rows.flatMap PentagonRow.labels)++[P.u,P.v]).toFinset at hx
      rw [cov] at hx
      exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2
    have newB (x : ℕ) (h : x ∈ B) : w+5*s+2 < x := by
      have hx := List.mem_toFinset.mpr h
      change x ∈ (L.flatMap PentagonRow.labels).toFinset at hx
      rw [cover] at hx
      exact (Finset.mem_Icc.mp hx).1
    rw [List.flatMap_append,List.nodup_append']
    have disj : List.Disjoint (A++C) B := fun x h h' => by have := oldB x h; have := newB x h'; omega
    have o := List.nodup_append'.mp nd
    exact ⟨List.nodup_append'.mpr ⟨o.1,fresh,fun x h => disj (List.mem_append_left _ h)⟩,
      o.2.1,fun x h hc => (List.mem_append.mp h).elim (fun ha => o.2.2 ha hc)
        (disj (List.mem_append_right _ hc))⟩
  · rw [List.flatMap_append,List.toFinset_append,List.toFinset_append,Finset.union_right_comm,
      ← List.toFinset_append,cov,cover]
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_Icc]
    have small : x ∈ jumps w → x ≤ w+1 := by
      intro h
      unfold jumps at h
      split at h <;> simp only [Finset.mem_insert,Finset.mem_Icc] at h <;> omega
    by_cases h : x ∈ jumps w
    · have := small h
      simp [h]; omega
    · simp [h]; omega

private theorem fives_with_tables
    (lookup : ∀ w r, 4 ≤ w → w ≤ 8 → (r ≤ PentagonTable.limit w ∨ ¬ PentagonTable.grows w r) →
      (w=8 → r ≠ 1) → ∃ P : PentagonPlan, P.Valid w r) {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (w r h : ℕ) (hw : 4 ≤ w) (up : w ≤ 8) (hh : 2 ≤ h) (total : w+5*r+h=n/2) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n 0 0 r h) := by
  by_cases special : w=8 ∧ r=1
  · obtain ⟨rfl,rfl⟩ := special
    exact width_eight_one odd pairs h hh total
  have ns : w=8 → r ≠ 1 := fun a b => special ⟨a,b⟩
  by_cases small : r ≤ PentagonTable.limit w ∨ ¬ PentagonTable.grows w r
  · obtain ⟨P,ok⟩ := lookup w r hw up small ns
    exact P.realizes odd pairs w r h ok hw hh total
  let s := PentagonTable.seed w r
  have hs : s ≤ r ∧ 2*(w+5*s+2)-1 ≤ r-s := Classical.byContradiction (fun h => small (Or.inr h))
  have seedBound : s ≤ PentagonTable.limit w := by
    interval_cases w <;> simp [s,PentagonTable.seed,PentagonTable.limit] <;> split_ifs <;> omega
  have seedSpecial : w=8 → s ≠ 1 := by
    intro eq
    dsimp [s,PentagonTable.seed]
    split_ifs <;> omega
  obtain ⟨_,p⟩ := lookup w s hw up (Or.inl seedBound) seedSpecial
  have congruence : (r-s)%4 = (2*(w+5*s+2)-1)%4 := by
    dsimp [s,PentagonTable.seed] at hs ⊢
    split_ifs at hs ⊢ <;> omega
  have block := odd_langford_pentagons (by omega : 4 ≤ w+5*s+2) hs.2 congruence
  obtain ⟨P,ok⟩ := extend_pentagon_plan p block
  rw [Nat.add_sub_of_le hs.1] at ok
  exact P.realizes odd pairs w r h ok hw hh total

theorem fives_of_pairs {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (w r h : ℕ) (hw : 4 ≤ w) (up : w ≤ 8) (hh : 2 ≤ h) (total : w+5*r+h=n/2) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n 0 0 r h) :=
  fives_with_tables (fun w r hw up b s => ⟨_,PentagonTable.valid w r hw up b s⟩)
    odd pairs w r h hw up hh total

end TwoHams
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := fun _ odd _ _ => fives_of_pairs odd
