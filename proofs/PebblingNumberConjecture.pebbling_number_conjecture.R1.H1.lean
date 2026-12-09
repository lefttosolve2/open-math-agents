import OMAReductions.R_PebblingNumberConjecture_pebbling_number_conjecture_R1

-- Credit: @vincentkoc (OpenAI Codex)

/-!
This is the sufficient direction of the cover solvability criterion in
N. G. Watson, *The Complexity of Pebbling and Cover Pebbling*, Theorem 1
(https://arxiv.org/abs/math/0503511).

A feasible multiset of moves can include moves that need never be made.
If a demand is unmet, that vertex has more incoming than outgoing edges.
Since the two totals agree, another vertex has more outgoing than incoming
edges. Its balance inequality supplies two pebbles, so one of its moves
can be performed and removed from the multiset.
-/

open PebblingNumberConjecture

private theorem realize {U : Type} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) (initial target : U → ℕ) (F : Multiset (U × U))
    (D : U → ℕ) (path : IsReachable G initial D)
    (edges : ∀ e ∈ F, G.Adj e.1 e.2)
    (balance : ∀ v, target v + 2 * (F.map Prod.fst).count v ≤ D v + (F.map Prod.snd).count v) :
    ∃ B, IsReachable G initial B ∧ ∀ v, target v ≤ B v := by
  classical
  induction F using Multiset.strongInductionOn generalizing D with
  | _ F ih =>
    by_cases done : ∀ v, target v ≤ D v
    · exact ⟨D, path, done⟩
    obtain ⟨v, hv⟩ := not_forall.mp done
    have deficit : (F.map Prod.fst).count v < (F.map Prod.snd).count v := by
      have := balance v
      omega
    have surplus : ∃ u, (F.map Prod.snd).count u < (F.map Prod.fst).count u := by
      by_contra! h
      have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun u _ => h u)
        ⟨v, Finset.mem_univ _, deficit⟩
      simp at hlt
    obtain ⟨u, hu⟩ := surplus
    have ready : 2 ≤ D u := by
      have := balance u
      omega
    have mem : u ∈ F.map Prod.fst := Multiset.count_pos.mp (by omega)
    obtain ⟨⟨a, w⟩, he, rfl⟩ := Multiset.mem_map.mp mem
    have adj : G.Adj a w := edges _ he
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem he
    let next := fun t => if t = w then D t + 1 else if t = a then D t - 2 else D t
    have moved : IsReachable G initial next := by
      obtain ⟨p⟩ := path
      exact ⟨p.step (IsPebblingMove.refl G D ready adj)⟩
    apply ih R (Multiset.lt_cons_self _ _) next moved
    · exact fun e he => edges e (Multiset.mem_cons_of_mem he)
    · intro t
      have hb := balance t
      have haw := adj.ne
      by_cases hw : t = w <;> by_cases ha : t = a <;>
        simp_all only [next, Multiset.map_cons, Multiset.count_cons,
          ite_true, ite_false] <;> omega

theorem OMA.solution : OMA.R_PebblingNumberConjecture_pebbling_number_conjecture_R1.H1 := by
  intro U _ _ G D T F edges balance
  exact realize G D T F D (IsReachable.refl G D) edges balance
