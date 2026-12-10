import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R4
import Mathlib

/-! Give the singleton case a sparse seed on thirteen, fourteen, or fifteen
vertices. The weighted degree argument uses the Graver–Yackel inequalities
in the accepted R(3,9) R2.H1 proof and the degree-sum and anti-neighborhood
restriction lemmas in R(3,9) R2. -/

open Finset SimpleGraph
open scoped Classical

namespace RamseyDeficiency
theorem removed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ht : G.CliqueFree 3) (v : Fin n) :
    let N := G.neighborFinset v
    let B := Gᶜ.neighborFinset v
    let D := G.induce (B : Set (Fin n))
    D.edgeFinset.card+(∑ i ∈ N, G.degree i) ≤ G.edgeFinset.card := by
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
  have inside : B ⊆ Nᶜ := fun i hi => Finset.mem_compl.mpr fun h =>
    ((Gᶜ.mem_neighborFinset _ _).mp hi).2 ((G.mem_neighborFinset _ _).mp h)
  have inc (X Y Z : Finset (Fin n)) (sub : X ⊆ Y) : W X Z ≤ W Y Z :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
  have le : W B B ≤ W Nᶜ Nᶜ :=
    (inc B Nᶜ B inside).trans ((flip Nᶜ B) ▸ inc B Nᶜ Nᶜ inside)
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
  change D.edgeFinset.card+(∑ i ∈ N,G.degree i)≤G.edgeFinset.card
  omega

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

end RamseyDeficiency


/- Extracted from the merged RamseyNumbers.ramsey_number_three_nine.R2.H1
proof in lefttosolve2/open-math-agents. The edge-counting step follows
Graver and Yackel and reuses the imported R2 removal identity. -/

/- Small triangle-free graph edge bounds. The Graver–Yackel lemma and lower-order
    estimates below adapt the checked framework of @dasante78 (#12460) and its
    use of @physbuzz's neighborhood degree identities. -/
namespace Ramsey39Children

open RamseyNumbers SimpleGraph Finset
open RamseyDeficiency (removed sum_neighbor_degrees)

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
    obtain ⟨H,dec,htH,hiH,heH⟩ := RamseyDeficiency.extract_anti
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
    H.CliqueFree 3 → Hᶜ.CliqueFree 3 → (fun m : ℕ => match m with | 3 => 1 | 4 => 2 | 5 => 5 | _ => 0) m ≤ H.edgeFinset.card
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
  have h := gy_step six_works (fun m : ℕ => match m with | 3 => 1 | 4 => 2 | 5 => 5 | _ => 0) (fun _ _ => lb33_ok _) 6 0
    (fun d hd hlt => by interval_cases d <;> first | decide | omega) G ht hc
  omega

lemma e34_8 (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 4) : 10 ≤ G.edgeFinset.card := by
  have h := gy_step six_works (fun m : ℕ => match m with | 3 => 1 | 4 => 2 | 5 => 5 | _ => 0) (fun _ _ => lb33_ok _) 7 1
    (fun d hd hlt => by interval_cases d <;> first | decide | omega) G ht hc
  omega

private lemma lb34_ok : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
    H.CliqueFree 3 → Hᶜ.CliqueFree 4 → (fun m : ℕ => match m with | 4 => 1 | 5 => 2 | 6 => 3 | 7 => 6 | 8 => 10 | _ => 0) m ≤ H.edgeFinset.card
  | 4, H, _, ht, hc => e34_4 H ht hc
  | 5, H, _, ht, hc => e34_5 H ht hc
  | 6, H, _, ht, hc => e34_6 H ht hc
  | 7, H, _, ht, hc => e34_7 H ht hc
  | 8, H, _, ht, hc => e34_8 H ht hc
  | 0, _, _, _, _ | 1, _, _, _, _ | 2, _, _, _, _ | 3, _, _, _, _ | _ + 9, _, _, _, _ => Nat.zero_le _

lemma e35_9 (G : SimpleGraph (Fin 9)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) : 7 ≤ G.edgeFinset.card := by
  have h := gy_step nine_works (fun m : ℕ => match m with | 4 => 1 | 5 => 2 | 6 => 3 | 7 => 6 | 8 => 10 | _ => 0) (fun _ _ => lb34_ok _) 7 0
    (fun d hd hlt => by interval_cases d <;> decide) G ht hc
  omega

lemma e35_10 (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) : 10 ≤ G.edgeFinset.card := by
  have h := gy_step nine_works (fun m : ℕ => match m with | 4 => 1 | 5 => 2 | 6 => 3 | 7 => 6 | 8 => 10 | _ => 0) (fun _ _ => lb34_ok _) 10 0
    (fun d hd hlt => by interval_cases d <;> first | decide | omega) G ht hc
  omega

lemma e35_11 (G : SimpleGraph (Fin 11)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) : 15 ≤ G.edgeFinset.card := by
  have h := gy_step nine_works (fun m : ℕ => match m with | 4 => 1 | 5 => 2 | 6 => 3 | 7 => 6 | 8 => 10 | _ => 0) (fun _ _ => lb34_ok _) 12 1
    (fun d hd hlt => by interval_cases d <;> first | decide | omega) G ht hc
  omega

lemma e35_12 (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 5) : 20 ≤ G.edgeFinset.card := by
  have h := gy_step nine_works (fun m : ℕ => match m with | 4 => 1 | 5 => 2 | 6 => 3 | 7 => 6 | 8 => 10 | _ => 0) (fun _ _ => lb34_ok _) 16 1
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
    H.CliqueFree 3 → Hᶜ.CliqueFree 5 → (fun m : ℕ => match m with | 8 => 4 | 9 => 7 | 10 => 10 | 11 => 15 | 12 => 20 | 13 => 26 | _ => 0) m ≤ H.edgeFinset.card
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
  have h := gy_step fourteen_works (fun m : ℕ => match m with | 8 => 4 | 9 => 7 | 10 => 10 | 11 => 15 | 12 => 20 | 13 => 26 | _ => 0) (fun _ _ => lb35_ok _) 21 1
    (fun d hd hlt => by interval_cases d <;> first | decide | omega) G ht hc
  omega

lemma e36_17 (G : SimpleGraph (Fin 17)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) : 38 ≤ G.edgeFinset.card := by
  have h := gy_step fourteen_works (fun m : ℕ => match m with | 8 => 4 | 9 => 7 | 10 => 10 | 11 => 15 | 12 => 20 | 13 => 26 | _ => 0) (fun _ _ => lb35_ok _) 24 3
    (fun d hd hlt => by interval_cases d <;> first | decide | omega) G ht hc
  omega


lemma e36_12 (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) : 11 ≤ G.edgeFinset.card := by
  have h := gy_step fourteen_works (fun m : ℕ => match m with | 8 => 4 | 9 => 7 | 10 => 10 | 11 => 15 | 12 => 20 | 13 => 26 | _ => 0) (fun _ _ => lb35_ok _) 11 0
    (fun d hd hlt => by interval_cases d <;> decide) G ht hc
  omega

lemma e36_13 (G : SimpleGraph (Fin 13)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) : 15 ≤ G.edgeFinset.card := by
  have h := gy_step fourteen_works (fun m : ℕ => match m with | 8 => 4 | 9 => 7 | 10 => 10 | 11 => 15 | 12 => 20 | 13 => 26 | _ => 0) (fun _ _ => lb35_ok _) 10 2
    (fun d hd hlt => by interval_cases d <;> decide) G ht hc
  omega

lemma e36_16_31 (G : SimpleGraph (Fin 16)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) : 31 ≤ G.edgeFinset.card := by
  have h := gy_step fourteen_works (fun m : ℕ => match m with | 8 => 4 | 9 => 7 | 10 => 10 | 11 => 15 | 12 => 20 | 13 => 26 | _ => 0) (fun _ _ => lb35_ok _) 23 2
    (fun d hd hlt => by interval_cases d <;> first | decide | omega) G ht hc
  omega

lemma e36_14 (G : SimpleGraph (Fin 14)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 6) : 19 ≤ G.edgeFinset.card := by
  have h := gy_step fourteen_works (fun m : ℕ => match m with | 8 => 4 | 9 => 7 | 10 => 10 | 11 => 15 | 12 => 20 | 13 => 26 | _ => 0) (fun _ _ => lb35_ok _) 19 0
    (fun d hd hlt => by interval_cases d <;> decide) G ht hc
  omega

end Ramsey39Children

/- A weighted degree sum reduces a sparse twenty-vertex Ramsey graph
to smaller candidate nonneighbor graphs with explicit edge budgets. -/

open Finset SimpleGraph

namespace OMA.Ramsey38.Rooted

set_option maxHeartbeats 800000 in
private theorem weighted_vertex (G : SimpleGraph (Fin 20)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (a b : ℕ)
    (strict : 20 * G.edgeFinset.card < a * (2 * G.edgeFinset.card) + 20 * (b + 1)) :
    ∃ v, (G.induce (Gᶜ.neighborFinset v : Set (Fin 20))).edgeFinset.card + G.degree v ^ 2
      ≤ a * G.degree v + b := by
  classical
  let E (v : Fin 20) := (G.induce (Gᶜ.neighborFinset v : Set (Fin 20))).edgeFinset.card
  have each (v : Fin 20) : E v + ∑ w ∈ G.neighborFinset v, G.degree w ≤ G.edgeFinset.card :=
    RamseyDeficiency.removed G tri v
  have upper := Finset.sum_le_sum (s := (univ : Finset (Fin 20))) (fun v _ => each v)
  rw [Finset.sum_add_distrib, RamseyDeficiency.sum_neighbor_degrees] at upper
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_id] at upper
  by_contra! none
  have all (v : Fin 20) : a * G.degree v + (b + 1) ≤ E v + G.degree v ^ 2 := by
    have h : a * G.degree v + b < E v + G.degree v ^ 2 := none v
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using Nat.succ_le_of_lt h
  have lower := Finset.sum_le_sum (s := (univ : Finset (Fin 20))) (fun v _ => all v)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at lower
  exact (not_le_of_gt strict) (lower.trans upper)

private theorem anti_lower {m c : ℕ}
    (density : ∀ (J : SimpleGraph (Fin m)) [DecidableRel J.Adj],
      J.CliqueFree 3 → Jᶜ.CliqueFree 6 → c ≤ J.edgeFinset.card)
    (G : SimpleGraph (Fin 20)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (ind : Gᶜ.CliqueFree 7) (v : Fin 20)
    (room : m ≤ Gᶜ.degree v) :
    c ≤ (G.induce (Gᶜ.neighborFinset v : Set (Fin 20))).edgeFinset.card := by
  obtain ⟨J, dec, hjt, hji, hje⟩ := RamseyDeficiency.extract_anti (k := 6) G tri ind v room
  exact (@density J dec hjt hji).trans hje

/-- Using the accepted 15-vertex density bound, every possible 20-vertex
outside graph has a degree-five or degree-six root with a sparse residual. -/
theorem two_seed_cases
    (density15 : ∀ (J : SimpleGraph (Fin 15)) [DecidableRel J.Adj],
      J.CliqueFree 3 → Jᶜ.CliqueFree 6 → 25 ≤ J.edgeFinset.card)
    (G : SimpleGraph (Fin 20)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (ind : Gᶜ.CliqueFree 7) (edges : G.edgeFinset.card ≤ 49) :
    ∃ v, let e := (G.induce (Gᶜ.neighborFinset v : Set (Fin 20))).edgeFinset.card
         (G.degree v = 5 ∧ e ≤ 24) ∨ (G.degree v = 6 ∧ e ≤ 22) := by
  classical
  obtain ⟨v, h⟩ := weighted_vertex G tri 9 4 (by omega)
  have cap := OMA.R_RamseyNumbers_ramsey_number_three_eight_R4.degree_lt G tri ind v
  have min : 5 ≤ G.degree v := by
    by_contra! lt
    have lo := anti_lower density15 G tri ind v (by rw [G.degree_compl, Fintype.card_fin]; omega)
    generalize G.degree v = d at lt h
    interval_cases d <;> norm_num at h <;> omega
  refine ⟨v, ?_⟩
  rcases (show G.degree v = 5 ∨ G.degree v = 6 by omega) with he | he
  · exact Or.inl ⟨he, by rw [he] at h; norm_num at h; omega⟩
  · exact Or.inr ⟨he, by rw [he] at h; norm_num at h; omega⟩

/-- A different weight introduces a third case but greatly reduces the
13-vertex edge budget. The stronger known 16-vertex bound is 32. -/
theorem three_seed_cases
    (density16 : ∀ (J : SimpleGraph (Fin 16)) [DecidableRel J.Adj],
      J.CliqueFree 3 → Jᶜ.CliqueFree 6 → 31 ≤ J.edgeFinset.card)
    (G : SimpleGraph (Fin 20)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (ind : Gᶜ.CliqueFree 7) (edges : G.edgeFinset.card ≤ 49) :
    ∃ v, let e := (G.induce (Gᶜ.neighborFinset v : Set (Fin 20))).edgeFinset.card
         (G.degree v = 4 ∧ e ≤ 28) ∨ (G.degree v = 5 ∧ e ≤ 24) ∨ (G.degree v = 6 ∧ e ≤ 18) := by
  classical
  obtain ⟨v, h⟩ := weighted_vertex G tri 5 24 (by omega)
  have cap := OMA.R_RamseyNumbers_ramsey_number_three_eight_R4.degree_lt G tri ind v
  have min : 4 ≤ G.degree v := by
    by_contra! lt
    have lo := anti_lower density16 G tri ind v (by rw [G.degree_compl, Fintype.card_fin]; omega)
    generalize G.degree v = d at lt h
    interval_cases d <;> norm_num at h <;> omega
  refine ⟨v, ?_⟩
  rcases (show G.degree v = 4 ∨ G.degree v = 5 ∨ G.degree v = 6 by omega) with he | he | he
  · exact Or.inl ⟨he, by rw [he] at h; norm_num at h; omega⟩
  · exact Or.inr (Or.inl ⟨he, by rw [he] at h; norm_num at h; omega⟩)
  · exact Or.inr (Or.inr ⟨he, by rw [he] at h; norm_num at h; omega⟩)

end OMA.Ramsey38.Rooted

namespace OMA.Ramsey38.Rooted

theorem two_seed_cases_checked (G : SimpleGraph (Fin 20)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (ind : Gᶜ.CliqueFree 7) (edges : G.edgeFinset.card ≤ 49) :
    ∃ v, let e := (G.induce (Gᶜ.neighborFinset v : Set (Fin 20))).edgeFinset.card
         (G.degree v = 5 ∧ e ≤ 24) ∨ (G.degree v = 6 ∧ e ≤ 22) :=
  two_seed_cases Ramsey39Children.e36_15 G tri ind edges

theorem three_seed_cases_checked (G : SimpleGraph (Fin 20)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (ind : Gᶜ.CliqueFree 7) (edges : G.edgeFinset.card ≤ 49) :
    ∃ v, let e := (G.induce (Gᶜ.neighborFinset v : Set (Fin 20))).edgeFinset.card
         (G.degree v = 4 ∧ e ≤ 28) ∨ (G.degree v = 5 ∧ e ≤ 24) ∨ (G.degree v = 6 ∧ e ≤ 18) :=
  three_seed_cases Ramsey39Children.e36_16_31 G tri ind edges

end OMA.Ramsey38.Rooted


namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R1

def H1 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card) → (∃ i, (A i).card = 1) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card ≤ 6) →
    (∀ i, F.degree i + (A i).card ≤ 7) → F.edgeFinset.card ≤ 49 →
    (∃ v, F.degree v = 4 ∧
      (F.induce (Fᶜ.neighborFinset v : Set (Fin 20))).edgeFinset.card ≤ 28) →
    ∃ I : Finset (Fin 20), Fᶜ.IsClique I ∧ (I.biUnion A).card < I.card


def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card) → (∃ i, (A i).card = 1) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card ≤ 6) →
    (∀ i, F.degree i + (A i).card ≤ 7) → F.edgeFinset.card ≤ 49 →
    (∃ v, F.degree v = 5 ∧
      (F.induce (Fᶜ.neighborFinset v : Set (Fin 20))).edgeFinset.card ≤ 24) →
    ∃ I : Finset (Fin 20), Fᶜ.IsClique I ∧ (I.biUnion A).card < I.card


def H3 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card) → (∃ i, (A i).card = 1) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card ≤ 6) →
    (∀ i, F.degree i + (A i).card ≤ 7) → F.edgeFinset.card ≤ 49 →
    (∃ v, F.degree v = 6 ∧
      (F.induce (Fᶜ.neighborFinset v : Set (Fin 20))).edgeFinset.card ≤ 18) →
    ∃ I : Finset (Fin 20), Fᶜ.IsClique I ∧ (I.biUnion A).card < I.card


theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R4.H3 := by
  intro four five six F A tri ind nonempty singleton dis cap degree edges
  classical
  obtain ⟨v, seed⟩ := OMA.Ramsey38.Rooted.three_seed_cases_checked F tri ind edges
  rcases seed with h | h | h
  · exact four F A tri ind nonempty singleton dis cap degree edges ⟨v, h⟩
  · exact five F A tri ind nonempty singleton dis cap degree edges ⟨v, h⟩
  · exact six F A tri ind nonempty singleton dis cap degree edges ⟨v, h⟩

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R1
