import FormalConjectures.Wikipedia.RamseyNumbers
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Embedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.FinCases
import Mathlib.Order.Preorder.Finite

/-!
# R(3,8) by a low-edge 20-vertex core

Credit: @ipt01titus

The sum over vertices of (edges outside the closed neighbourhood
+ squared degree) equals 28 times the number of edges. Subtracting
14 times the degree at every vertex leaves zero in total. Outside
degree seven each summand is strictly positive by the 21-vertex bound.
Thus some degree-seven vertex leaves at most 48 edges unless the graph
is regular. In the regular case every contact row has size six.

The lower witness and its verification come from @TheWaler, PR #1730.
The neighbourhood identities and contact lemmas are adapted from
@sturdy4days, PR #13293, and @physbuzz, PR #9042. The elementary
small-order bounds are adapted from the proof of R(3,9).R2.H1, commit
fb96faa6c1c, following @dasante78, @Deldor14 and @physbuzz.
-/

open SimpleGraph RamseyNumbers Finset

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R2

-- A clique search branches on its least vertex, retaining only larger neighbours.
lemma exclude_search {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (cert : (Nat.rec (motive := fun _ => List (Fin n) → Bool) (fun _ => true)
      (fun j rec vs => if vs.length < j+1 then false else vs.any fun v => rec (vs.filter fun w => decide (v < w ∧ G.Adj v w)))
      k (List.finRange n)) = false) : G.CliqueFree k := by
  let search := Nat.rec (motive := fun _ => List (Fin n) → Bool) (fun _ => true)
    (fun j rec vs => if vs.length < j+1 then false else vs.any fun v => rec (vs.filter fun w => decide (v < w ∧ G.Adj v w)))
  have found (j : ℕ) (vs : List (Fin n)) (s : Finset (Fin n)) (hs : G.IsNClique j s)
      (hsub : ∀ x ∈ s, x ∈ vs) : search j vs = true := by
    induction j generalizing vs s with
    | zero => rfl
    | succ j ih =>
      have hne : s.Nonempty := Finset.card_pos.mp (by rw [hs.card_eq]; omega)
      let v := s.min' hne
      have hv : v ∈ s := s.min'_mem hne
      have hlen : s.card ≤ vs.length :=
        (Finset.card_le_card (show s ⊆ vs.toFinset from fun x hx => List.mem_toFinset.mpr (hsub x hx))).trans
          (List.toFinset_card_le vs)
      have enough : ¬ vs.length < j+1 := by rw [hs.card_eq] at hlen; omega
      change (if vs.length < j+1 then false else vs.any _) = true
      rw [if_neg enough]
      apply List.any_eq_true.mpr
      refine ⟨v, hsub v hv, ih _ (s.erase v) (hs.erase_of_mem hv) ?_⟩
      intro w hw
      obtain ⟨hne, hw⟩ := Finset.mem_erase.mp hw
      exact List.mem_filter.mpr ⟨hsub w hw, decide_eq_true
        ⟨lt_of_le_of_ne (s.min'_le _ hw) hne.symm, hs.isClique hv hw hne.symm⟩⟩
  intro s hs
  have yes := found k (List.finRange n) s hs (by simp)
  change search k (List.finRange n) = false at cert
  simp_all

-- Data from McKay's combinatorial data collection (CC BY 4.0), r38_27.g6.gz,
-- first graph of the Brinkmann--Goedgebeur enumeration, recoded as binary masks.
-- The size pruning and mask representation follow VinnyMo's proof in PR 1435.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
lemma twentyseven_fails : ¬ IsGraphRamsey 27 3 8 := by
  let rows : Array ℕ := #[0x4486410, 0x31494, 0x48e042, 0x9094a0, 0x208923, 0x464058, 0x4101524, 0x604090a, 0xc100d0, 0x442d800, 0x204084b, 0x1082690, 0x208224a, 0x231805, 0x2210225, 0x205021c, 0x110e102, 0x2902222, 0x12884a0, 0x941805, 0x6b0048, 0x4946010, 0x1100325, 0x12a0108, 0x6c50800, 0x102d480, 0x12002c1]
  let G : SimpleGraph (Fin 27) :=
    { Adj := fun u v => u ≠ v ∧ rows[min u.val v.val]!.testBit (max u.val v.val) = true
      symm := ⟨fun {u v} h => ⟨h.1.symm, by simpa only [min_comm v.val u.val, max_comm v.val u.val] using h.2⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  let : DecidableRel G.Adj := fun u v => inferInstanceAs
    (Decidable (u ≠ v ∧ rows[min u.val v.val]!.testBit (max u.val v.val) = true))
  intro h
  exact h G ⟨exclude_search G 3 (by dsimp +zetaDelta only; decide +kernel), exclude_search Gᶜ 8 (by dsimp +zetaDelta only; decide +kernel)⟩

theorem sum_neighbor_degrees {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∑ v, ∑ w ∈ G.neighborFinset v, G.degree w) = ∑ v, G.degree v ^ 2 := by
  simp only [SimpleGraph.neighborFinset_eq_filter,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  calc
    (∑ v, if G.Adj v w then G.degree w else 0) =
        ∑ v ∈ univ.filter (G.Adj w), G.degree w := by
          rw [Finset.sum_filter]
          simp only [G.adj_comm]
    _ = G.degree w^2 := by
      rw [← G.neighborFinset_eq_filter,Finset.sum_const,G.card_neighborFinset_eq_degree,nsmul_eq_mul,pow_two]
      norm_cast

/-- Restrict the anti-neighbourhood of v to any m of its vertices. An
independent k-set in the restriction would extend by v. -/
theorem extract_anti {n m k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (ind : Gᶜ.CliqueFree (k+1)) (v : Fin n)
    (enough : m≤Gᶜ.degree v) :
    let D := G.induce ((Gᶜ.neighborFinset v : Finset (Fin n)) : Set (Fin n))
    ∃ (K : SimpleGraph (Fin m)) (_ : DecidableRel K.Adj),
      K.CliqueFree 3 ∧ Kᶜ.CliqueFree k ∧ K.edgeFinset.card≤D.edgeFinset.card := by
  classical
  let B := Gᶜ.neighborFinset v
  let D := G.induce (B : Set (Fin n))
  have card : m ≤ Fintype.card B := by rw [Fintype.card_coe]; exact enough
  obtain ⟨f,_⟩ := Function.Embedding.exists_of_card_le_finset (α:=Fin m) (s:=(univ : Finset B)) (by simpa using card)
  let K := D.comap f
  let e : K ↪g D := SimpleGraph.Embedding.comap f D
  let into : D ↪g G := SimpleGraph.Embedding.comap (Function.Embedding.subtype (· ∈ B)) G
  let all : K ↪g G := e.trans into
  have transport := Fintype.card_le_of_embedding e.toCopy.mapEdgeSet
  rw [K.card_edgeSet,D.card_edgeSet] at transport
  refine ⟨K,inferInstance,CliqueFree.comap all.isContained tri,?_,transport⟩
  intro S cl
  have mapped : Gᶜ.IsNClique k (S.map all.toEmbedding) := by
    refine ⟨?_,(card_map _).trans cl.card_eq⟩
    intro x hx y hy ne
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact (SimpleGraph.Embedding.complEquiv all).map_adj_iff.mpr
      (cl.isClique ha hb (fun h => ne (congrArg all h)))
  apply ind _ (mapped.insert (a:=v) ?_)
  intro w hw
  obtain ⟨i,_,rfl⟩ := mem_map.mp hw
  exact (Gᶜ.mem_neighborFinset _ _).mp (f i).property

/-- The neighbors of a neighbor of the root all lie in the antineighborhood,
apart from the root itself. -/
theorem row_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ht : G.CliqueFree 3) (v : Fin n) :
    let N := G.neighborFinset v
    let B := Gᶜ.neighborFinset v
    let A (i : N) := (univ : Finset B).filter (fun x => G.Adj i.val x.val)
    ∀ i : N, (A i).card+1=G.degree i.val := by
  intro N B A i
  let f : B ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  have root := (G.mem_neighborFinset ..).mp i.property
  have eq : (A i).map f=(G.neighborFinset i.val).erase v := by
    ext y
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_map.mp h
      exact mem_erase.mpr ⟨((Gᶜ.mem_neighborFinset ..).mp x.property).ne.symm,
        (G.mem_neighborFinset ..).mpr (mem_filter.mp hx).2⟩
    · intro h
      obtain ⟨ne,ha⟩ := mem_erase.mp h
      have adj := (G.mem_neighborFinset ..).mp ha
      have notAdj : ¬G.Adj v y := fun hit =>
        G.isIndepSet_neighborSet_of_triangleFree ht v root hit adj.ne adj
      exact mem_map.mpr ⟨⟨y,(Gᶜ.mem_neighborFinset ..).mpr ⟨ne.symm,notAdj⟩⟩,
        mem_filter.mpr ⟨mem_univ _,adj⟩,rfl⟩
  rw [←card_map (f:=f) (s:=A i),eq,card_erase_add_one ((G.mem_neighborFinset ..).mpr root.symm)]
  rfl

theorem removed_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ht : G.CliqueFree 3) (v : Fin n) :
    let N := G.neighborFinset v
    let B := Gᶜ.neighborFinset v
    let D := G.induce (B : Set (Fin n))
    D.edgeFinset.card+(∑ i ∈ N, G.degree i) = G.edgeFinset.card := by
  let N := G.neighborFinset v
  let B := Gᶜ.neighborFinset v
  let D := G.induce (B : Set (Fin n))
  let U : Finset (Fin n) := univ
  let W (X Y : Finset (Fin n)) := ∑ i ∈ X, ∑ j ∈ Y, (if G.Adj i j then 1 else 0 : ℕ)
  have flip (X Y) : W X Y = W Y X := by
    unfold W
    rw [Finset.sum_comm]
    simp only [G.adj_comm]
  have partition (X Y) : W X Y + W Xᶜ Y = W U Y := Finset.sum_add_sum_compl X _
  have total (X) : W X U=∑ i ∈ X, G.degree i := by
    simp [W,U,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
  have vanish : W N N=0 := by
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    have un : ¬G.Adj a b := fun adj => G.isIndepSet_neighborSet_of_triangleFree ht v
      ((G.mem_neighborFinset _ _).mp ha) ((G.mem_neighborFinset _ _).mp hb) adj.ne adj
    simp [un]
  have complement : Nᶜ=insert v B := by
    ext x
    by_cases h : x=v
    · subst x
      simp [N]
    · simp only [N,B,mem_compl,mem_insert,G.mem_neighborFinset,Gᶜ.mem_neighborFinset,SimpleGraph.compl_adj]; tauto
  have absent : v∉B := by simp [B]
  have drop {Z : Finset (Fin n)} (isolated : ∀ j∈Z,¬G.Adj v j) : W Nᶜ Z=W B Z := by
    rw [complement]
    simp [W,sum_insert absent]
    exact fun x hx => isolated x hx
  have outside : ∀ j∈Nᶜ,¬G.Adj v j := fun j hj adj => (mem_compl.mp hj) ((G.mem_neighborFinset ..).mpr adj)
  have outB : ∀ j∈B,¬G.Adj v j := fun j hj => ((Gᶜ.mem_neighborFinset ..).mp hj).2
  have exactCut : W Nᶜ Nᶜ=W B B := (drop outside).trans ((flip B Nᶜ).trans (drop outB))
  have db : W B B = 2*D.edgeFinset.card := by
    calc
      W B B = ∑ i : B, ∑ j ∈ B, (if G.Adj i.val j then 1 else 0 : ℕ) :=
        (Finset.sum_coe_sort B _).symm
      _ = ∑ i : B, ∑ j : B, (if D.Adj i j then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (Finset.sum_coe_sort B (fun j => if G.Adj i.val j then 1 else 0)).symm
      _ = ∑ i : B, D.degree i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
        exact Finset.sum_boole (R:=ℕ) (D.Adj i) univ
      _ = _ := D.sum_degrees_eq_twice_card_edges
  have p1 := partition N U
  have p2 := partition N N
  have p3 := partition N Nᶜ
  have f1 := flip Nᶜ U
  have f2 := flip N U
  have f3 := flip Nᶜ N
  have a := total N
  have b := total U
  have all : (∑ i ∈ U,G.degree i) = 2*G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  change D.edgeFinset.card+(∑ i ∈ N,G.degree i)=G.edgeFinset.card
  omega

lemma removed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (v : Fin n) :
    let N := G.neighborFinset v
    let B := Gᶜ.neighborFinset v
    let D := G.induce (B : Set (Fin n))
    D.edgeFinset.card + (∑ i ∈ N, G.degree i) ≤ G.edgeFinset.card :=
  (removed_eq G ht v).le

lemma degree_lt {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree k) (v : Fin n) : G.degree v < k := by
  by_contra! h
  apply hc.mono h (G.neighborFinset v)
  refine ⟨?_, rfl⟩
  rw [G.coe_neighborFinset, G.isClique_compl]
  exact G.isIndepSet_neighborSet_of_triangleFree hG v

-- An independent k-set among non-neighbours extends to an independent (k+1)-set.
lemma nonneighbors_lt {n k m : ℕ} (hr : IsGraphRamsey m 3 k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (hc : Gᶜ.CliqueFree (k + 1)) (v : Fin n) : Gᶜ.degree v < m := by
  classical
  by_contra! h
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin m) (s := Gᶜ.neighborFinset v) (by simpa using h)
  have hv (i : Fin m) : Gᶜ.Adj v (f i) :=
    (Gᶜ.mem_neighborFinset v (f i)).mp (hf ⟨i, rfl⟩)
  let H := G.comap f
  let e : H ↪g G := SimpleGraph.Embedding.comap f G
  let ec : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  apply hr H
  refine ⟨CliqueFree.comap e.isContained hG, ?_⟩
  intro t ht
  have hs : Gᶜ.IsNClique k (t.map f) := by
    refine ⟨?_, (Finset.card_map _).trans ht.card_eq⟩
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    exact ec.map_adj_iff.mpr (ht.isClique hi hj (fun he => hxy (congrArg f he)))
  apply hc _ (hs.insert (a := v) ?_)
  intro w hw
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
  exact hv i

lemma three_works : IsGraphRamsey 3 3 2 := by
  classical
  rintro G ⟨hG, hc⟩
  apply hG Finset.univ
  refine ⟨?_, by simp⟩
  intro u _ v _ hne
  by_contra h
  apply hc {u, v}
  refine ⟨?_, Finset.card_pair hne⟩
  intro a ha b hb hab
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  refine ⟨hab, ?_⟩
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · exact h
  · exact fun h' => h h'.symm
  · exact (hab rfl).elim

lemma six_works : IsGraphRamsey 6 3 3 := by
  classical
  rintro G ⟨hG, hc⟩
  have hd := degree_lt G hG hc 0
  have hdc := degree_lt Gᶜ hc (by simpa using hG : Gᶜᶜ.CliqueFree 3) 0
  rw [G.degree_compl, Fintype.card_fin] at hdc
  omega

lemma nine_works : IsGraphRamsey 9 3 4 := by
  classical
  rintro G ⟨hG, hc⟩
  have hdegree (v : Fin 9) : G.degree v = 3 := by
    have hd := degree_lt G hG hc v
    have hdc := nonneighbors_lt six_works G hG hc v
    rw [G.degree_compl, Fintype.card_fin] at hdc
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp [hdegree] at hsum
  omega

lemma fourteen_works : IsGraphRamsey 14 3 5 := by
  classical
  rintro G ⟨hG, hc⟩
  have hd := degree_lt G hG hc 0
  have hdc := nonneighbors_lt nine_works G hG hc 0
  rw [G.degree_compl, Fintype.card_fin] at hdc
  omega

lemma card_edgeFinset_ge_sub {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : Gᶜ.CliqueFree k) : n + 1 - k ≤ G.edgeFinset.card := by
  classical
  let S : Finset (Fin n) := G.edgeFinset.image (fun e => e.out.1)
  have hS : S.card ≤ G.edgeFinset.card := Finset.card_image_le
  have hindep : Gᶜ.IsClique ((Sᶜ : Finset (Fin n)) : Set (Fin n)) := by
    intro u hu v hv hne
    refine ⟨hne, fun hadj => ?_⟩
    let e : Sym2 (Fin n) := s(u, v)
    have hmem : e ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
    have hpt : e.out.1 ∈ e := by
      have hq : s(e.out.1, e.out.2) = e := Quot.out_eq e
      exact Eq.mp (congrArg (fun x => e.out.1 ∈ x) hq) (by simp)
    have hinS : e.out.1 ∈ S := Finset.mem_image.mpr ⟨e, hmem, rfl⟩
    rcases Sym2.mem_iff.mp hpt with heq | heq
    · rw [heq] at hinS
      exact (Finset.mem_compl.mp (Finset.mem_coe.mp hu)) hinS
    · rw [heq] at hinS
      exact (Finset.mem_compl.mp (Finset.mem_coe.mp hv)) hinS
  have hlt : Sᶜ.card < k := by
    by_contra! hge
    exact hc.mono hge Sᶜ ⟨hindep, rfl⟩
  have hcompl := Finset.card_compl_add_card S
  rw [Fintype.card_fin] at hcompl
  omega

lemma gy_step {n k m : ℕ} (hr : IsGraphRamsey m 3 k) (lb : ℕ → ℕ)
    (hlb : ∀ d, n - 1 - d < m → ∀ (H : SimpleGraph (Fin (n - 1 - d))) [DecidableRel H.Adj],
      H.CliqueFree 3 → Hᶜ.CliqueFree k → lb (n - 1 - d) ≤ H.edgeFinset.card)
    (a b : ℕ)
    (hstep : ∀ d, d ≤ k → n - 1 - d < m → a + b * d ≤ d ^ 2 + lb (n - 1 - d))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree (k + 1)) :
    n * a + 2 * b * G.edgeFinset.card ≤ n * G.edgeFinset.card := by
  have hlocal (v : Fin n) :
      lb (n - 1 - G.degree v) + ∑ w ∈ G.neighborFinset v, G.degree w ≤ G.edgeFinset.card := by
    have hdc := nonneighbors_lt hr G ht hc v
    rw [G.degree_compl, Fintype.card_fin] at hdc
    obtain ⟨H,dec,htH,hiH,heH⟩ := extract_anti
      (m := n - 1 - G.degree v) G ht hc v (by rw [G.degree_compl,Fintype.card_fin])
    have he := @hlb (G.degree v) hdc H dec htH hiH
    exact (Nat.add_le_add_right (he.trans heH) _).trans (removed G ht v)
  have hsum_local := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun v _ => hlocal v)
  rw [Finset.sum_add_distrib, sum_neighbor_degrees, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum_local
  have hpoint (v : Fin n) : a + b * G.degree v ≤ G.degree v ^ 2 + lb (n - 1 - G.degree v) := by
    have hd := degree_lt G ht hc v
    have hdc := nonneighbors_lt hr G ht hc v
    rw [G.degree_compl, Fintype.card_fin] at hdc
    exact hstep (G.degree v) (by omega) hdc
  have hsum_pt := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun v _ => hpoint v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges] at hsum_pt
  have hcomm : b * (2 * G.edgeFinset.card) = 2 * b * G.edgeFinset.card := by ring
  omega

/- Extremal edge bounds ladder. -/

lemma e33_3 (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj]
    (_ : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 3) : 1 ≤ G.edgeFinset.card :=
  card_edgeFinset_ge_sub G hc

lemma e33_4 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    (_ : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 3) : 2 ≤ G.edgeFinset.card :=
  card_edgeFinset_ge_sub G hc

lemma e33_5 (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 3) : 5 ≤ G.edgeFinset.card := by
  have hdeg (v : Fin 5) : 2 ≤ G.degree v := by
    have hdc := nonneighbors_lt three_works G ht hc v
    rw [G.degree_compl, Fintype.card_fin] at hdc
    omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) (fun v _ => hdeg v)
  have htot := G.sum_degrees_eq_twice_card_edges
  simp at hsum
  omega

private lemma lb33_ok : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
    H.CliqueFree 3 → Hᶜ.CliqueFree 3 → (fun m : ℕ => match m with
  | 3 => 1
  | 4 => 2
  | 5 => 5
  | _ => 0) m ≤ H.edgeFinset.card
  | 3, H, _, ht, hc => e33_3 H ht hc
  | 4, H, _, ht, hc => e33_4 H ht hc
  | 5, H, _, ht, hc => e33_5 H ht hc
  | 0, _, _, _, _ | 1, _, _, _, _ | 2, _, _, _, _ | _ + 6, _, _, _, _ => Nat.zero_le _

lemma e34_4 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    (_ : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 4) : 1 ≤ G.edgeFinset.card :=
  card_edgeFinset_ge_sub G hc

lemma e34_5 (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (_ : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 4) : 2 ≤ G.edgeFinset.card :=
  card_edgeFinset_ge_sub G hc

lemma e34_6 (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (_ : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 4) : 3 ≤ G.edgeFinset.card :=
  card_edgeFinset_ge_sub G hc

lemma e34_7 (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 4) : 6 ≤ G.edgeFinset.card := by
  have h := gy_step six_works (fun m : ℕ => match m with
    | 3 => 1
    | 4 => 2
    | 5 => 5
    | _ => 0) (fun _ _ => lb33_ok _) 6 0
    (fun d hd hlt => by interval_cases d <;> first | decide | omega) G ht hc
  omega

lemma e34_8 (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 4) : 10 ≤ G.edgeFinset.card := by
  have h := gy_step six_works (fun m : ℕ => match m with
    | 3 => 1
    | 4 => 2
    | 5 => 5
    | _ => 0) (fun _ _ => lb33_ok _) 7 1
    (fun d hd hlt => by interval_cases d <;> first | decide | omega) G ht hc
  omega

private lemma lb34_ok : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
    H.CliqueFree 3 → Hᶜ.CliqueFree 4 → (fun m : ℕ => match m with
  | 4 => 1
  | 5 => 2
  | 6 => 3
  | 7 => 6
  | 8 => 10
  | _ => 0) m ≤ H.edgeFinset.card
  | 4, H, _, ht, hc => e34_4 H ht hc
  | 5, H, _, ht, hc => e34_5 H ht hc
  | 6, H, _, ht, hc => e34_6 H ht hc
  | 7, H, _, ht, hc => e34_7 H ht hc
  | 8, H, _, ht, hc => e34_8 H ht hc
  | 0, _, _, _, _ | 1, _, _, _, _ | 2, _, _, _, _ | 3, _, _, _, _ | _ + 9, _, _, _, _ => Nat.zero_le _

lemma e35_9 (G : SimpleGraph (Fin 9)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) : 7 ≤ G.edgeFinset.card := by
  have h := gy_step nine_works (fun m : ℕ => match m with
    | 4 => 1
    | 5 => 2
    | 6 => 3
    | 7 => 6
    | 8 => 10
    | _ => 0) (fun _ _ => lb34_ok _) 7 0
    (fun d hd hlt => by interval_cases d <;> decide) G ht hc
  omega

lemma e35_10 (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) : 10 ≤ G.edgeFinset.card := by
  have h := gy_step nine_works (fun m : ℕ => match m with
    | 4 => 1
    | 5 => 2
    | 6 => 3
    | 7 => 6
    | 8 => 10
    | _ => 0) (fun _ _ => lb34_ok _) 10 0
    (fun d hd hlt => by interval_cases d <;> first | decide | omega) G ht hc
  omega

lemma e35_11 (G : SimpleGraph (Fin 11)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) : 15 ≤ G.edgeFinset.card := by
  have h := gy_step nine_works (fun m : ℕ => match m with
    | 4 => 1
    | 5 => 2
    | 6 => 3
    | 7 => 6
    | 8 => 10
    | _ => 0) (fun _ _ => lb34_ok _) 12 1
    (fun d hd hlt => by interval_cases d <;> first | decide | omega) G ht hc
  omega

lemma e35_12 (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) : 20 ≤ G.edgeFinset.card := by
  have h := gy_step nine_works (fun m : ℕ => match m with
    | 4 => 1
    | 5 => 2
    | 6 => 3
    | 7 => 6
    | 8 => 10
    | _ => 0) (fun _ _ => lb34_ok _) 16 1
    (fun d hd hlt => by interval_cases d <;> first | decide | omega) G ht hc
  omega

lemma e35_13 (G : SimpleGraph (Fin 13)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) : 26 ≤ G.edgeFinset.card := by
  have hdeg (v : Fin 13) : 4 ≤ G.degree v := by
    have hdc := nonneighbors_lt nine_works G ht hc v
    rw [G.degree_compl, Fintype.card_fin] at hdc
    omega
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 13))) (fun v _ => hdeg v)
  have htot := G.sum_degrees_eq_twice_card_edges
  simp at hsum
  omega

lemma lb35_ok : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
    H.CliqueFree 3 → Hᶜ.CliqueFree 5 → (fun m : ℕ => match m with
  | 8 => 4
  | 9 => 7
  | 10 => 10
  | 11 => 15
  | 12 => 20
  | 13 => 26
  | _ => 0) m ≤ H.edgeFinset.card
  | 8, H, _, _, hc => card_edgeFinset_ge_sub H hc
  | 9, H, _, ht, hc => e35_9 H ht hc
  | 10, H, _, ht, hc => e35_10 H ht hc
  | 11, H, _, ht, hc => e35_11 H ht hc
  | 12, H, _, ht, hc => e35_12 H ht hc
  | 13, H, _, ht, hc => e35_13 H ht hc
  | 0, _, _, _, _ | 1, _, _, _, _ | 2, _, _, _, _ | 3, _, _, _, _ | 4, _, _, _, _
  | 5, _, _, _, _ | 6, _, _, _, _ | 7, _, _, _, _ | _ + 14, _, _, _, _ => Nat.zero_le _

lemma e36_15 (G : SimpleGraph (Fin 15)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) : 25 ≤ G.edgeFinset.card := by
  have h := gy_step fourteen_works (fun m : ℕ => match m with
    | 8 => 4
    | 9 => 7
    | 10 => 10
    | 11 => 15
    | 12 => 20
    | 13 => 26
    | _ => 0) (fun _ _ => lb35_ok _) 21 1
    (fun d hd hlt => by interval_cases d <;> first | decide | omega) G ht hc
  omega

lemma e36_17 (G : SimpleGraph (Fin 17)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) : 38 ≤ G.edgeFinset.card := by
  have h := gy_step fourteen_works (fun m : ℕ => match m with
    | 8 => 4
    | 9 => 7
    | 10 => 10
    | 11 => 15
    | 12 => 20
    | 13 => 26
    | _ => 0) (fun _ _ => lb35_ok _) 24 3
    (fun d hd hlt => by interval_cases d <;> first | decide | omega) G ht hc
  omega

lemma e36_13 (G : SimpleGraph (Fin 13)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) : 15 ≤ G.edgeFinset.card := by
  have h := gy_step fourteen_works (fun m : ℕ => match m with
    | 8 => 4
    | 9 => 7
    | 10 => 10
    | 11 => 15
    | 12 => 20
    | 13 => 26
    | _ => 0) (fun _ _ => lb35_ok _) 10 2
    (fun d hd hlt => by interval_cases d <;> decide) G ht hc
  omega

lemma e36_16_31 (G : SimpleGraph (Fin 16)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) : 31 ≤ G.edgeFinset.card := by
  have h := gy_step fourteen_works (fun m : ℕ => match m with
    | 8 => 4
    | 9 => 7
    | 10 => 10
    | 11 => 15
    | 12 => 20
    | 13 => 26
    | _ => 0) (fun _ _ => lb35_ok _) 23 2
    (fun d hd hlt => by interval_cases d <;> first | decide | omega) G ht hc
  omega

lemma e36_14 (G : SimpleGraph (Fin 14)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) : 19 ≤ G.edgeFinset.card := by
  have h := gy_step fourteen_works (fun m : ℕ => match m with
    | 8 => 4
    | 9 => 7
    | 10 => 10
    | 11 => 15
    | 12 => 20
    | 13 => 26
    | _ => 0) (fun _ _ => lb35_ok _) 19 0
    (fun d hd hlt => by interval_cases d <;> decide) G ht hc
  omega

lemma lift_card {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (hi : Gᶜ.CliqueFree 8) (S : Finset (Gᶜ.neighborFinset v))
    (cl : ((G.induce ((Gᶜ.neighborFinset v : Finset V) : Set V))ᶜ).IsClique S) :
    S.card ≤ 6 := by
  classical
  let B := Gᶜ.neighborFinset v
  let f : B ↪ V := Function.Embedding.subtype _
  have free : Gᶜ.IsClique (S.map f) := by
    intro x hx y hy hxy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact ⟨hxy,(cl ha hb (fun h => hxy (congrArg f h))).2⟩
  have hv : v ∉ S.map f := by
    intro hm
    obtain ⟨b,_,eq⟩ := mem_map.mp hm
    exact ((Gᶜ.mem_neighborFinset _ _).mp b.2).ne eq.symm
  have ext : Gᶜ.IsClique (insert v (S.map f)) := free.insert (by
    intro b hb _
    obtain ⟨i,_,rfl⟩ := mem_map.mp hb
    exact (Gᶜ.mem_neighborFinset _ _).mp i.2)
  have lim : (insert v (S.map f)).card < 8 := lt_of_not_ge (fun h =>
    hi.mono h _ ⟨by simpa only [Finset.coe_insert] using ext,rfl⟩)
  rw [card_insert_of_notMem hv,card_map] at lim
  omega

theorem neighborhood_data {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) :
    let N := G.neighborFinset v
    let B := Gᶜ.neighborFinset v
    let D := G.induce (B : Set V)
    let A (i : N) := (univ : Finset B).filter fun x => G.Adj i.val x.val
    D.CliqueFree 3 ∧ Dᶜ.CliqueFree 7 ∧
      (∀ i, Dᶜ.IsClique (A i)) ∧
      (∀ (J : Finset N) (S : Finset B), Dᶜ.IsClique S → (∀ a ∈ J, Disjoint (A a) S) → J.card+S.card≤7) := by
  classical
  let N := G.neighborFinset v
  let B := Gᶜ.neighborFinset v
  let D := G.induce (B : Set V)
  let A (i : N) := (univ : Finset B).filter fun x => G.Adj i.val x.val
  let f : B ↪ V := Function.Embedding.subtype _
  let g : N ↪ V := Function.Embedding.subtype _
  let em : D ↪g G := SimpleGraph.Embedding.comap f G
  have nd (a : N) := (G.mem_neighborFinset v a.val).mp a.2
  have bd (a : B) := (Gᶜ.mem_neighborFinset v a.val).mp a.2
  have split (a : N) (b : B) : a.val≠b.val := fun eq => (bd b).2 (eq ▸ nd a)
  have nr (a b : N) : ¬G.Adj a.val b.val := by
    intro h
    exact G.isIndepSet_neighborSet_of_triangleFree ht v (nd a) (nd b) h.ne h
  change D.CliqueFree 3 ∧ Dᶜ.CliqueFree 7 ∧ (∀ i, Dᶜ.IsClique (A i)) ∧ _
  refine ⟨CliqueFree.comap em.isContained ht,?_,?_,?_⟩
  · intro S hS
    have h := lift_card G v hi S hS.isClique
    have eq := hS.card_eq
    omega
  · intro i a ha b hb hne
    refine ⟨hne,?_⟩
    intro h
    exact G.isIndepSet_neighborSet_of_triangleFree ht i.val (mem_filter.mp ha).2 (mem_filter.mp hb).2
      (Subtype.val_injective.ne hne) h
  · intro J S cl dis
    let X := J.map g
    let Y := S.map f
    have apart : Disjoint X Y := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨a,_,rfl⟩ := mem_map.mp hx
      obtain ⟨b,_,eq⟩ := mem_map.mp hy
      exact split a b eq.symm
    have sx : Gᶜ.IsClique X := by
      intro u hu w hw hne
      obtain ⟨a,_,rfl⟩ := mem_map.mp hu
      obtain ⟨b,_,rfl⟩ := mem_map.mp hw
      exact ⟨hne,nr a b⟩
    have sy : Gᶜ.IsClique Y := by
      intro u hu w hw hne
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hw
      exact ⟨hne,(cl ha hb (fun h => hne (congrArg f h))).2⟩
    have cross (u : V) (hu : u∈X) (w : V) (hw : w∈Y) : Gᶜ.Adj u w := by
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hw
      exact ⟨split a b,fun h => Finset.disjoint_left.mp (dis a ha) (mem_filter.mpr ⟨mem_univ _,h⟩) hb⟩
    have full : Gᶜ.IsClique (X ∪ Y) := by
      intro u hu w hw hne
      rcases hu with hu|hu <;> rcases hw with hw|hw
      · exact sx hu hw hne
      · exact cross _ hu _ hw
      · exact (cross _ hw _ hu).symm
      · exact sy hu hw hne
    have lim : (X ∪ Y).card < 8 := lt_of_not_ge (fun h =>
      hi.mono h _ ⟨by simpa only [Finset.coe_union] using full,rfl⟩)
    rw [card_union_of_disjoint apart,card_map,card_map] at lim
    omega

/-- Small edge bounds on 20 and 21 vertices. For d ≤ 2 we only use
17 non-neighbours, avoiding any input at orders above 17. -/
lemma density {n : ℕ} (size : n = 20 ∨ n = 21)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 7) :
    (if n = 20 then 42 else 49) ≤ G.edgeFinset.card := by
  let b := if n = 20 then 3 else 4
  let a := if n = 20 then 29 else 30
  have point (v : Fin n) : a + b * G.degree v + (∑ w ∈ G.neighborFinset v, G.degree w)
      ≤ G.degree v ^ 2 + G.edgeFinset.card := by
    have cap : G.degree v ≤ 6 := Nat.le_of_lt_succ (degree_lt G ht hi v)
    let m := min 17 (n - 1 - G.degree v)
    have hm : 13 ≤ m ∧ m ≤ 17 := by unfold m; omega
    obtain ⟨K,dec,tri,free,sub⟩ := extract_anti (m:=m) G ht hi v
      (by rw [G.degree_compl,Fintype.card_fin]; exact min_le_right _ _)
    have lower (u : ℕ) (hu : 13 ≤ u ∧ u ≤ 17)
        (L : SimpleGraph (Fin u)) [DecidableRel L.Adj] (h1 : L.CliqueFree 3)
        (h2 : Lᶜ.CliqueFree 6) :
        (if u=13 then 15 else if u=14 then 19 else if u=15 then 25 else
          if u=16 then 31 else 38) ≤ L.edgeFinset.card := by
      obtain ⟨hu₁,hu₂⟩ := hu
      interval_cases u
      · exact e36_13 L h1 h2
      · exact e36_14 L h1 h2
      · exact e36_15 L h1 h2
      · exact e36_16_31 L h1 h2
      · exact e36_17 L h1 h2
    have sum := (Nat.add_le_add_right ((@lower m hm K dec tri free).trans sub) _).trans
      (removed G ht v)
    have localBound (u d : ℕ) (hu : u=20 ∨ u=21) (hd : d≤6) :
        let t := min 17 (u-1-d)
        (if u=20 then 29 else 30) + (if u=20 then 3 else 4) * d ≤ d^2 +
          (if t=13 then 15 else if t=14 then 19 else if t=15 then 25 else
          if t=16 then 31 else 38) := by
      rcases hu with rfl | rfl <;> interval_cases d <;> decide
    have lb := localBound n (G.degree v) size cap
    dsimp only [a,b,m] at *
    omega
  have total := Finset.sum_le_sum (s := univ) (fun v _ => point v)
  simp only [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id, ← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges,
    sum_neighbor_degrees] at total
  dsimp only [a,b] at total
  rcases size with rfl | rfl <;> norm_num at total ⊢ <;> omega

/-- If every degree-seven vertex leaves at least 49 edges then the graph
is regular and all these cores have exactly 49 edges. -/
theorem select_core (G : SimpleGraph (Fin 28)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) :
    ∃ v, G.degree v = 7 ∧
      let D := G.induce ((Gᶜ.neighborFinset v : Finset (Fin 28)) : Set (Fin 28))
      42 ≤ D.edgeFinset.card ∧ D.edgeFinset.card ≤ 49 ∧
      (D.edgeFinset.card = 49 → ∀ w, G.degree w = 7) := by
  let core (v : Fin 28) :=
    (G.induce ((Gᶜ.neighborFinset v : Finset (Fin 28)) : Set (Fin 28))).edgeFinset.card
  have anti (v : Fin 28) (m : ℕ) (size : m=20 ∨ m=21) (enough : G.degree v + m ≤ 27) :
      (if m=20 then 42 else 49) ≤ core v := by
    obtain ⟨K,dec,tri,free,sub⟩ := extract_anti (m:=m) G ht hi v
      (by rw [G.degree_compl,Fintype.card_fin]; omega)
    exact (@density m size K dec tri free).trans sub
  by_cases small : ∃ v, G.degree v = 7 ∧ core v ≤ 48
  · obtain ⟨v,d,e⟩ := small
    exact ⟨v,d,anti v 20 (Or.inl rfl) (by omega),Nat.le_succ_of_le e,
      fun h => by change core v = 49 at h; omega⟩
  have cost (v : Fin 28) : 14 * G.degree v ≤ core v + G.degree v ^ 2 ∧
      (14 * G.degree v = core v + G.degree v ^ 2 → G.degree v = 7 ∧ core v = 49) := by
    have cap := degree_lt G ht hi v
    by_cases d : G.degree v = 7
    · have h : 49 ≤ core v := by
        by_contra! h
        exact small ⟨v,d,by omega⟩
      rw [d]
      omega
    · have h : 49 ≤ core v := anti v 21 (Or.inr rfl) (by omega)
      have hd : G.degree v ≤ 6 := by omega
      have strict (r : ℕ) (hr : r ≤ 6) : 14*r < 49+r^2 := by interval_cases r <;> decide
      have := strict _ hd
      omega
  have balance (v : Fin 28) :
      core v + (∑ w ∈ G.neighborFinset v, G.degree w) = G.edgeFinset.card :=
    removed_eq G ht v
  have total := sum_congr (s₁ := (univ : Finset (Fin 28))) (s₂ := univ) rfl
    (fun v _ => balance v)
  rw [sum_add_distrib,sum_neighbor_degrees] at total
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at total
  have each (v : Fin 28) : G.degree v = 7 ∧ core v = 49 := by
    apply (cost v).2
    by_contra h
    have strict := Finset.sum_lt_sum (s := univ) (fun w _ => (cost w).1)
      ⟨v,mem_univ _,lt_of_le_of_ne (cost v).1 h⟩
    rw [← Finset.mul_sum,G.sum_degrees_eq_twice_card_edges,sum_add_distrib] at strict
    omega
  have atZero := each 0
  exact ⟨0,atZero.1,by change 42 ≤ core 0; omega,atZero.2.le,fun _ w => (each w).1⟩

/-- Extending each row to a maximal independent set preserves all upper
bounds on the number of rows disjoint from any independent set S.
At S={x} this forces coverage. At S=N(x) it bounds the column at x. -/
theorem maximal_contacts {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (A : I → Finset V)
    (n : Fintype.card I = 7) (tri : D.CliqueFree 3) (free : Dᶜ.CliqueFree 7)
    (row : ∀ i, Dᶜ.IsClique (A i))
    (cap : ∀ (J : Finset I) (S : Finset V), Dᶜ.IsClique S →
      (∀ a ∈ J, Disjoint (A a) S) → J.card + S.card ≤ 7) :
    ∃ M : I → Finset V,
      (∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i)) ∧
      (∀ i, (A i).card ≤ (M i).card ∧ (M i).card ≤ 6) ∧
      (∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
        (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) ∧
      (∀ (J : Finset I) (S : Finset V), Dᶜ.IsClique S →
        (∀ a ∈ J, Disjoint (M a) S) → J.card + S.card ≤ 7) := by
  choose M sub maximal using fun i =>
    Finite.exists_le_maximal (p := fun U : Finset V => Dᶜ.IsClique U) (row i)
  have lim (J : Finset I) (S : Finset V) (hs : Dᶜ.IsClique S)
      (dis : ∀ a ∈ J, Disjoint (M a) S) : J.card + S.card ≤ 7 :=
    cap J S hs fun a ha => (dis a ha).mono_left (sub a)
  refine ⟨M,maximal,?_,?_,lim⟩
  · intro i
    refine ⟨card_le_card (sub i),?_⟩
    by_contra! big
    exact free.mono big (M i) ⟨(maximal i).1,rfl⟩
  · intro x
    constructor
    · apply Finset.card_pos.mpr
      by_contra h
      have no (a : I) : x ∉ M a :=
        fun hx => h ⟨a,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
      have bad := lim univ {x} (by simp) (fun a _ => by simp [no a])
      simp [n] at bad
    · have cl : Dᶜ.IsClique (D.neighborFinset x) := by
        rw [coe_neighborFinset,isClique_compl]
        exact D.isIndepSet_neighborSet_of_triangleFree tri x
      apply lim _ (D.neighborFinset x) cl
      intro i hi
      apply Finset.disjoint_left.mpr
      intro y hy adj
      have xy := (D.mem_neighborFinset ..).mp adj
      exact ((maximal i).1 (mem_filter.mp hi).2 hy xy.ne).2 xy

/- Each of the four independent finite tasks needs only the indicated
edge band. The rows may repeat. The 49-edge task only needs six-sets. -/

def H1 : Prop :=
  ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (M : I → Finset V),
    Fintype.card V = 20 → Fintype.card I = 7 →
    D.CliqueFree 3 → Dᶜ.CliqueFree 7 → 42 ≤ D.edgeFinset.card → D.edgeFinset.card ≤ 46 →
    (∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i)) →
    (∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
      (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) →
    ∃ (J : Finset I) (S : Finset V), Dᶜ.IsClique S ∧
      (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card

def H2 : Prop :=
  ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (M : I → Finset V),
    Fintype.card V = 20 → Fintype.card I = 7 →
    D.CliqueFree 3 → Dᶜ.CliqueFree 7 → D.edgeFinset.card = 47 →
    (∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i)) →
    (∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
      (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) →
    ∃ (J : Finset I) (S : Finset V), Dᶜ.IsClique S ∧
      (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card

def H3 : Prop :=
  ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (M : I → Finset V),
    Fintype.card V = 20 → Fintype.card I = 7 →
    D.CliqueFree 3 → Dᶜ.CliqueFree 7 → D.edgeFinset.card = 48 →
    (∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i)) →
    (∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
      (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) →
    ∃ (J : Finset I) (S : Finset V), Dᶜ.IsClique S ∧
      (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card

def H4 : Prop :=
  ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (M : I → Finset V),
    Fintype.card V = 20 → Fintype.card I = 7 →
    D.CliqueFree 3 → Dᶜ.CliqueFree 7 → D.edgeFinset.card = 49 →
    (∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i)) →
    (∀ i, (M i).card = 6) →
    (∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
      (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) →
    ∃ (J : Finset I) (S : Finset V), Dᶜ.IsClique S ∧
      (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card

theorem main : H1 → H2 → H3 → H4 → type_of% @RamseyNumbers.ramsey_number_three_eight := by
  classical
  intro low at47 at48 at49
  have upper : IsGraphRamsey 28 3 8 := by
    rintro G ⟨ht,hi⟩
    obtain ⟨v,dv,lb,ub,regular⟩ := select_core G ht hi
    let N := G.neighborFinset v
    let B := Gᶜ.neighborFinset v
    let D := G.induce (B : Set (Fin 28))
    let A (i : N) := (univ : Finset B).filter fun x => G.Adj i.val x.val
    have nN : Fintype.card N = 7 := (Fintype.card_coe N).trans dv
    have nB : Fintype.card B = 20 := by
      rw [Fintype.card_coe]
      change Gᶜ.degree v = 20
      rw [G.degree_compl, Fintype.card_fin,dv]
    obtain ⟨tri,free,rows,cap⟩ := neighborhood_data G v ht hi
    obtain ⟨M,maximal,sizes,column,lim⟩ := maximal_contacts D A nN tri free rows cap
    change 42 ≤ D.edgeFinset.card at lb
    change D.edgeFinset.card ≤ 49 at ub
    have witness : ∃ (J : Finset N) (S : Finset B), Dᶜ.IsClique S ∧
        (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card := by
      rcases (show D.edgeFinset.card ≤ 46 ∨ D.edgeFinset.card = 47 ∨
          D.edgeFinset.card = 48 ∨ D.edgeFinset.card = 49 by omega) with e | e | e | e
      · exact low B N D M nB nN tri free lb e maximal column
      · exact at47 B N D M nB nN tri free e maximal column
      · exact at48 B N D M nB nN tri free e maximal column
      · apply at49 B N D M nB nN tri free e maximal _ column
        intro i
        have a : (A i).card + 1 = G.degree i.val := row_card G ht v i
        have b := regular e i.val
        have c := sizes i
        omega
    obtain ⟨J,S,ind,dis,big⟩ := witness
    have := lim J S ind dis
    omega
  rw [classicalRamsey_eq_sInf]
  apply IsLeast.csInf_eq
  refine ⟨upper, ?_⟩
  intro n hn
  by_contra! hlt
  have mono : Monotone (fun m => IsGraphRamsey m 3 8) :=
    monotone_nat_of_le_succ fun m => IsGraphRamsey.succ m 3 8
  exact twentyseven_fails (mono (show n ≤ 27 by omega) hn)

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R2
