import FormalConjectures.Wikipedia.RamseyNumbers
import Mathlib

open RamseyNumbers SimpleGraph Finset
open scoped Classical BigOperators

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R2

-- The 27-vertex lower witness and its finite clique check are from the merged R1.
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

-- With no triangle and no independent k-set, each vertex has fewer than k neighbours.
/-- Local edge budget in the maximum-degree-six case. Deleting v and its
neighbours leaves at least 21 vertices with no independent seven-set. A
49-edge lower bound there suffices. Triangle-freeness makes the edges
removed exactly the sum of the degrees of the neighbours. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 28)) (v : Fin 28), G.CliqueFree 3 → G.degree v ≤ 6 →
    (∀ S : Finset (Fin 28), Gᶜ.IsNClique 7 S → v ∉ S → ∃ w ∈ S, G.Adj v w) →
      49 + (∑ w ∈ G.neighborFinset v, G.degree w) ≤ G.edgeFinset.card

/-- In the degree-seven search, every putative Ramsey graph completes a
partial assignment with a witnessed smaller relabelling. P and N contain
ordered pairs forced present and absent by the assignment. The strict
pivot and all earlier active slots follow the published matrix_lex rule.
The unused upper triangle is padding in the enumeration. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 28), G.CliqueFree 3 → Gᶜ.CliqueFree 8 →
    (∃ v, 7 ≤ G.degree v) →
    ∃ P N : Finset (Fin 28 × Fin 28),
      (∀ e ∈ P, G.Adj e.1 e.2) ∧ (∀ e ∈ N, ¬ G.Adj e.1 e.2) ∧
      ∃ (σ : Equiv.Perm (Fin 28)) (t : Fin (28 * 28)),
        let c : Fin (28 * 28) → Fin 28 × Fin 28 := finProdFinEquiv.symm
        let d (j : Fin (28 * 28)) := (σ (c j).1, σ (c j).2)
        (c t).2 < (c t).1 ∧ d t ∈ N ∧ c t ∈ P ∧
          ∀ j < t, (c j).2 < (c j).1 →
            d j ∈ N ∨ c j ∈ P ∨ d j = c j ∨ d j = (c j).swap

/-- Earlier slots can already be strictly smaller even if one bit is
unassigned. Use the first actual strict position of the completed object. -/
lemma lex_of_pivot {n : ℕ} (u v : Fin n → ℕ) (t : Fin n)
    (pivot : u t < v t) (prior : ∀ j < t, u j ≤ v j) : toLex u < toLex v := by
  classical
  let D := Finset.univ.filter (fun j => u j < v j)
  have ht : t ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,pivot⟩
  let s := D.min' ⟨t,ht⟩
  have hs : s ∈ D := D.min'_mem _
  have le : s ≤ t := D.min'_le t ht
  refine ⟨s,?_,(Finset.mem_filter.mp hs).2⟩
  intro j hj
  apply le_antisymm (prior j (lt_of_lt_of_le hj le))
  apply le_of_not_gt
  intro smaller
  exact (not_le_of_gt hj) (D.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,smaller⟩))

lemma degree_seven (localBound : H1) (G : SimpleGraph (Fin 28))
    (tri : G.CliqueFree 3) (indep : Gᶜ.CliqueFree 8) : ∃ v, 7 ≤ G.degree v := by
  classical
  by_contra! small
  have degBound (v : Fin 28) : G.degree v ≤ 6 := by have := small v; omega
  have meets (v : Fin 28) (S : Finset (Fin 28)) (hs : Gᶜ.IsNClique 7 S) (hv : v ∉ S) :
      ∃ w ∈ S, G.Adj v w := by
    by_contra! none
    apply indep _ (hs.insert (a := v) ?_)
    intro w hw
    exact ⟨fun eq => hv (eq.symm ▸ hw),none w hw⟩
  have localSum := Finset.sum_le_sum
    (s := (Finset.univ : Finset (Fin 28)))
    (fun v _ => localBound G v tri (degBound v) (meets v))
  have countTwice : (∑ v, ∑ w ∈ G.neighborFinset v, G.degree w) =
      ∑ w, G.degree w * G.degree w := by
    simp_rw [G.neighborFinset_eq_filter,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    calc
      (∑ v : Fin 28, if G.Adj v w then G.degree w else 0) =
          ∑ v : Fin 28, if G.Adj w v then G.degree w else 0 := by
            apply Finset.sum_congr rfl
            intro v _
            rw [G.adj_comm v w]
      _ = G.degree w * G.degree w := by
            rw [← Finset.sum_filter,← G.neighborFinset_eq_filter]
            simp [nsmul_eq_mul]
  have lower : 1372 + (∑ w, G.degree w * G.degree w) ≤ 28 * G.edgeFinset.card := by
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,countTwice] using localSum
  have arith (d : ℕ) (hd : d ≤ 6) : 14*d ≤ d*d+48 := by
    interval_cases d <;> decide
  have upperSum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 28)))
    (fun v _ => arith (G.degree v) (degBound v))
  have upper : 14 * (2 * G.edgeFinset.card) ≤ (∑ w, G.degree w * G.degree w) + 1344 := by
    simpa only [← Finset.mul_sum,G.sum_degrees_eq_twice_card_edges,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using upperSum
  omega

theorem main : H1 → H2 → type_of% @RamseyNumbers.ramsey_number_three_eight := by
  classical
  intro localBound covered
  have upper : IsGraphRamsey 28 3 8 := by
    rintro G ⟨tri,indep⟩
    let c : Fin (28 * 28) → Fin 28 × Fin 28 := finProdFinEquiv.symm
    let bits (F : SimpleGraph (Fin 28)) (j : Fin (28 * 28)) : ℕ :=
      if (c j).2 < (c j).1 ∧ F.Adj (c j).1 (c j).2 then 1 else 0
    let rank (ρ : Equiv.Perm (Fin 28)) := toLex (bits (G.comap ρ))
    obtain ⟨ρ,_,least⟩ := Finset.exists_min_image Finset.univ rank Finset.univ_nonempty
    let H := G.comap ρ
    let e : H ↪g G := SimpleGraph.Embedding.comap ρ.toEmbedding G
    have ht := CliqueFree.comap e.isContained tri
    have hi := CliqueFree.comap (SimpleGraph.Embedding.complEquiv e).isContained indep
    obtain ⟨P,N,hP,hN,σ,t,active,zero,one,previous⟩ :=
      covered H ht hi (degree_seven localBound H ht hi)
    let d (j : Fin (28*28)) := (σ (c j).1,σ (c j).2)
    have entry (j : Fin (28*28)) : bits (H.comap σ) j =
        if (c j).2 < (c j).1 ∧ H.Adj (d j).1 (d j).2 then 1 else 0 := by rfl
    have smaller : bits (H.comap σ) t < bits H t := by
      rw [entry]
      simp [bits,active,hN (d t) zero,hP (c t) one]
    have earlier (j : Fin (28*28)) (hj : j < t) : bits (H.comap σ) j ≤ bits H j := by
      rw [entry]
      by_cases live : (c j).2 < (c j).1
      · rcases previous j hj live with absent | present | fixed | flipped
        · simp [bits,live,hN (d j) absent]
        · by_cases adj : H.Adj (d j).1 (d j).2 <;> simp [bits,live,adj,hP (c j) present]
        · rw [show d j = c j from fixed]
          simp [bits]
        · rw [show d j = (c j).swap from flipped]
          simp only [Prod.fst_swap,Prod.snd_swap,bits]
          rw [H.adj_comm (c j).2 (c j).1]
      · simp [bits,live]
    have improves := lex_of_pivot _ _ t smaller earlier
    have minimal : toLex (bits H) ≤ toLex (bits (H.comap σ)) :=
      least (σ.trans ρ) (Finset.mem_univ _)
    exact (not_lt_of_ge minimal) improves
  rw [classicalRamsey_eq_sInf]
  apply IsLeast.csInf_eq
  refine ⟨upper, ?_⟩
  intro n hn
  by_contra! hlt
  have mono : Monotone (fun m => IsGraphRamsey m 3 8) :=
    monotone_nat_of_le_succ fun m => IsGraphRamsey.succ m 3 8
  exact twentyseven_fails (mono (show n ≤ 27 by omega) hn)

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R2
