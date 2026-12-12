import OMAReductions.R_Erdos544_erdos_544_parts_i_R1

/- A counting criterion for adding labelled clones to Ramsey witnesses.
Credit: @billylubanski. -/

namespace OMA.R_Erdos544_erdos_544_parts_i_R1_H2_R1

open Finset

/-- Near-quadratic growth, with room to spare at every fixed exponent.
This concerns only a single independence threshold. -/
def H1 : Prop := ∀ M : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ n : ℕ, 0 < n ∧
    (∀ r : ℕ, 2 ≤ r → r ≤ M → 2^M * k^(2*r-1) < n^r) ∧
    ∃ G : SimpleGraph (Fin n),
      (∀ u v w, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) ∧
      ∀ S : Finset (Fin n), S.card = k → ∃ u ∈ S, ∃ v ∈ S, G.Adj u v

/-- The r-tuples that occur together in an independent set of size at
least k+1-r form a small subset of the full tuple space. Repetitions are
allowed. For r=2 this counts ordered pairs in maximum independent sets. -/
def H2 : Prop := ∀ M : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ n : ℕ,
    (∃ G : SimpleGraph (Fin n),
      (∀ u v w, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) ∧
      (∀ S : Finset (Fin n), S.card = k → ∃ u ∈ S, ∃ v ∈ S, G.Adj u v)) →
    ∃ G : SimpleGraph (Fin n),
      (∀ u v w, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) ∧
      (∀ S : Finset (Fin n), S.card = k → ∃ u ∈ S, ∃ v ∈ S, G.Adj u v) ∧
      ∀ R : Finset (Fin M), 2 ≤ R.card →
        {f : R → Fin n | ∃ T : Finset (Fin n), k+1 ≤ T.card + R.card ∧
          (∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v) ∧ ∀ i, f i ∈ T}.ncard ≤ k^(2*R.card-1)

/-- A finite union bound for partial assignments, with the cost of each
event scaled by the size of its own coordinate space. -/
theorem avoid {n M : ℕ} (bad : ∀ R : Finset (Fin M), Set (R → Fin n))
    (bound : ∀ R : Finset (Fin M), 2^M * (bad R).ncard < n^R.card)
    (hn : 0 < n) :
    ∃ a : Fin M → Fin n, ∀ R : Finset (Fin M), (fun i : R => a i) ∉ bad R := by
  classical
  let E := fun R : Finset (Fin M) =>
    {a : Fin M → Fin n | (fun i : R => a i) ∈ bad R}
  have few (R : Finset (Fin M)) : 2^M * (E R).ncard < n^M := by
    let split := fun a : Fin M → Fin n =>
      ((fun i : R => a i),(fun i : (Rᶜ : Finset (Fin M)) => a i))
    have inj : Function.Injective split := by
      intro a b he
      funext i
      by_cases hi : i ∈ R
      · exact congrFun (congrArg Prod.fst he) ⟨i,hi⟩
      · exact congrFun (congrArg Prod.snd he) ⟨i,mem_compl.mpr hi⟩
    have hcard : (E R).ncard ≤
        (bad R ×ˢ (Set.univ : Set ((Rᶜ : Finset (Fin M)) → Fin n))).ncard :=
      Set.ncard_le_ncard_of_injOn split (fun _ h => ⟨h,Set.mem_univ _⟩) inj.injOn
    rw [Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hcard
    calc
      _ ≤ 2^M * ((bad R).ncard * n^Rᶜ.card) := Nat.mul_le_mul_left _ hcard
      _ = (2^M * (bad R).ncard) * n^Rᶜ.card := by ring
      _ < n^R.card * n^Rᶜ.card := Nat.mul_lt_mul_of_pos_right (bound R) (by positivity)
      _ = n^M := by rw [← pow_add,card_add_card_compl,Fintype.card_fin]
  by_contra! h
  have cover : (Set.univ : Set (Fin M → Fin n)) ⊆ ⋃ R ∈ univ, E R := by
    intro a _
    obtain ⟨R,hr⟩ := h a
    exact Set.mem_iUnion₂.mpr ⟨R,mem_univ _,hr⟩
  have hsum := (Set.ncard_le_ncard cover).trans (univ.set_ncard_biUnion_le E)
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hsum
  have hx : 2^M * ∑ R, (E R).ncard < 2^M * n^M := by
    rw [mul_sum]
    calc
      _ < ∑ _R : Finset (Fin M), n^M :=
        sum_lt_sum_of_nonempty univ_nonempty (fun R _ => few R)
      _ = _ := by simp
  exact hx.not_ge (Nat.mul_le_mul_left _ hsum)

/-- Pull adjacency back along a labelling map. An independent set projects
to an independent set and loses at most one point per used clone label. -/
theorem clone {k n N M : ℕ} (hn : n ≤ N) (G : SimpleGraph (Fin N))
    (tri : ∀ u v w, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w))
    (a : Fin M → Fin N)
    (safe : ∀ (R : Finset (Fin M)) (T : Finset (Fin N)),
      k+1 ≤ T.card + R.card → (∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v) →
      (∀ i ∈ R, a i ∈ T) → False) :
    ∃ H : SimpleGraph (Fin (n + M)),
      (∀ u v w, ¬ (H.Adj u v ∧ H.Adj v w ∧ H.Adj u w)) ∧
      ∀ S : Finset (Fin (n + M)), S.card = k+1 → ∃ u ∈ S, ∃ v ∈ S, H.Adj u v := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin (n+M) ↪ (Fin N ⊕ Fin M)) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  let f : Fin N ⊕ Fin M → Fin N := Sum.elim id a
  refine ⟨G.comap (f ∘ e),fun u v w => tri _ _ _,?_⟩
  intro S hsize
  by_contra! hind
  let U := S.map e
  let T := U.image f
  have hs : U.toLeft ⊆ T := fun p hp => mem_image.mpr ⟨Sum.inl p,mem_toLeft.mp hp,rfl⟩
  apply safe U.toRight T
  · have := card_le_card hs
    have hc : U.card = k+1 := by simp [U,hsize]
    have he : U.toLeft.card + U.toRight.card = U.card := card_toLeft_add_card_toRight
    omega
  · intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
    exact hind i hi j hj
  · intro i hi
    exact mem_image.mpr ⟨Sum.inr i,mem_toRight.mp hi,rfl⟩

theorem main : H1 → H2 → OMA.R_Erdos544_erdos_544_parts_i_R1.H2 := by
  classical
  intro large sparse M
  obtain ⟨K,hK⟩ := large M
  obtain ⟨L,hL⟩ := sparse M
  refine ⟨max K L,?_⟩
  intro k hk n hw
  obtain ⟨m,hm,hbound,hmw⟩ := hK k (by omega)
  let N := max n m
  have hN : 0 < N := by dsimp [N]; omega
  have hn : n ≤ N := le_max_left _ _
  have hmw' : ∃ G : SimpleGraph (Fin N),
      (∀ u v w, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) ∧
      (∀ S : Finset (Fin N), S.card = k → ∃ u ∈ S, ∃ v ∈ S, G.Adj u v) := by
    rcases le_total n m with h|h
    · rw [show N = m from max_eq_right h]; exact hmw
    · rw [show N = n from max_eq_left h]; exact hw
  obtain ⟨G,tri,small,hs⟩ := hL k (by omega) N hmw'
  let bad := fun R : Finset (Fin M) => {f : R → Fin N |
    ∃ T : Finset (Fin N), k+1 ≤ T.card + R.card ∧
      (∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v) ∧ ∀ i, f i ∈ T}
  have hbad (R : Finset (Fin M)) : 2^M * (bad R).ncard < N^R.card := by
    by_cases hr : 2 ≤ R.card
    · have hle : R.card ≤ M := by simpa using R.card_le_univ
      exact (Nat.mul_le_mul_left _ (hs R hr)).trans_lt
        ((hbound _ hr hle).trans_le (Nat.pow_le_pow_left (le_max_right _ _) _))
    · have hem : bad R = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro f ⟨T,hT,hind,_⟩
        obtain ⟨S,hsub,hcard⟩ := exists_subset_card_eq (show k ≤ T.card by omega)
        obtain ⟨u,hu,v,hv,h⟩ := small S hcard
        exact hind u (hsub hu) v (hsub hv) h
      rw [hem,Set.ncard_empty,mul_zero]
      positivity
  obtain ⟨a,ha⟩ := avoid bad hbad hN
  exact clone hn G tri a (fun R T hT hind hin => ha R ⟨T,hT,hind,fun i => hin _ i.property⟩)

end OMA.R_Erdos544_erdos_544_parts_i_R1_H2_R1

