import OMAReductions.R_LovaszConjecture_lovasz_conjecture_R1

-- Reduction LovaszConjecture.lovasz_conjecture.R1.H2.R3
-- Credit: @billylubanski
-- Lift paths through a partition into connected vertex-transitive fibers.
-- The graph Q on the fibers needs only selected adjacencies: above each
-- edge, every vertex in its first fiber can exit into its second fiber.
-- Strong induction removes every graph with such a proper decomposition.

namespace OMA.R_LovaszConjecture_lovasz_conjecture_R1_H2_R3
open SimpleGraph LovaszConjecture
open OMA.R_LovaszConjecture_lovasz_conjecture_R1 (turner composite_cases)

-- The smaller-order input is needed because a fiber or the graph of fibers
-- may have just two prime factors, even if the original graph has more.
def H1 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Fintype.card V = p*q) →
    G.Connected → IsVertexTransitive G →
    (¬ ∃ (W : Type) (fw : Fintype W) (Q : SimpleGraph W) (π : V → W),
      1 < @Fintype.card W fw ∧ @Fintype.card W fw < Fintype.card V ∧
      Function.Surjective π ∧ Q.Connected ∧ IsVertexTransitive Q ∧
      (∀ i, (G.induce {x | π x = i}).Connected ∧ IsVertexTransitive (G.induce {x | π x = i})) ∧
      ∀ x i, Q.Adj (π x) i → ∃ y, G.Adj x y ∧ π y = i) →
    HasHamiltonianPath G

-- Only graphs with no such proper partition remain in the original range.
def H2 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∃ p q r m : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 0 < m ∧
      Fintype.card V = p*q*r*m) → G.Connected → IsVertexTransitive G →
    (¬ ∃ (W : Type) (fw : Fintype W) (Q : SimpleGraph W) (π : V → W),
      1 < @Fintype.card W fw ∧ @Fintype.card W fw < Fintype.card V ∧
      Function.Surjective π ∧ Q.Connected ∧ IsVertexTransitive Q ∧
      (∀ i, (G.induce {x | π x = i}).Connected ∧ IsVertexTransitive (G.induce {x | π x = i})) ∧
      ∀ x i, Q.Adj (π x) i → ∃ y, G.Adj x y ∧ π y = i) →
    HasHamiltonianPath G

variable {V W : Type} [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {Q : SimpleGraph W}

lemma start_anywhere (ht : IsVertexTransitive G) (hh : HasHamiltonianPath G) (x : V) :
    ∃ y : V, ∃ w : G.Walk x y, w.IsHamiltonian := by
  obtain ⟨a, b, w, hw⟩ := hh
  obtain ⟨σ, hσ⟩ := ht a x
  rw [← hσ]
  exact ⟨σ b, w.map σ.toHom, hw.map σ.toHom σ.bijective⟩

lemma visit_fiber (π : V → W) (x : V)
    (ht : IsVertexTransitive (G.induce {z | π z = π x}))
    (hh : HasHamiltonianPath (G.induce {z | π z = π x})) :
    ∃ y : V, π y = π x ∧ ∃ w : G.Walk x y,
      ∀ z, w.support.count z = if π x = π z then 1 else 0 := by
  let S : Set V := {z | π z = π x}
  let inc : G.induce S →g G := (SimpleGraph.Embedding.induce S).toHom
  obtain ⟨y, w, hw⟩ := start_anywhere ht hh ⟨x, rfl⟩
  refine ⟨y.val, y.property, w.map inc, ?_⟩
  intro z
  erw [Walk.support_map inc w]
  by_cases hz : π x = π z
  · rw [if_pos hz]
    let t : S := ⟨z, hz.symm⟩
    exact List.count_eq_one_of_mem
      (hw.isPath.support_nodup.map (show Function.Injective inc from Subtype.val_injective))
      (List.mem_map.mpr ⟨t, hw.mem_support t, rfl⟩)
  · rw [if_neg hz]
    apply List.count_eq_zero_of_not_mem
    intro h
    obtain ⟨t, _, ht'⟩ := List.mem_map.mp h
    exact hz (by rw [← ht']; exact (show π t.val = π x from t.property).symm)

-- This works for every walk, including walks with repeated vertices.
-- A vertex z is visited once per occurrence of π z in the quotient walk.
lemma lift_walk (π : V → W)
    (fibers : ∀ i, IsVertexTransitive (G.induce {z | π z = i}) ∧
      HasHamiltonianPath (G.induce {z | π z = i}))
    (exits : ∀ x i, Q.Adj (π x) i → ∃ y, G.Adj x y ∧ π y = i)
    {i j : W} (w : Q.Walk i j) (x : V) (hx : π x = i) :
    ∃ y : V, ∃ p : G.Walk x y, ∀ z, p.support.count z = w.support.count (π z) := by
  induction w generalizing x with
  | nil =>
    obtain ⟨y, _, p, hp⟩ := visit_fiber π x (fibers _).1 (fibers _).2
    exact ⟨y, p, fun z => by simp [hp, hx, List.count_singleton]⟩
  | @cons i j k h w ih =>
    obtain ⟨y, hy, p, hp⟩ := visit_fiber π x (fibers _).1 (fibers _).2
    obtain ⟨u, hu, huj⟩ := exits y j (by rw [hy, hx]; exact h)
    obtain ⟨v, q, hq⟩ := ih u huj
    refine ⟨v, p.append (.cons hu q), fun z => ?_⟩
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.count_append,
      hp, hq, Walk.support_cons, List.count_cons, hx, Nat.add_comm]
    simp

lemma lift_path (π : V → W) (surj : Function.Surjective π)
    (fibers : ∀ i, IsVertexTransitive (G.induce {z | π z = i}) ∧
      HasHamiltonianPath (G.induce {z | π z = i}))
    (exits : ∀ x i, Q.Adj (π x) i → ∃ y, G.Adj x y ∧ π y = i)
    (hh : HasHamiltonianPath Q) : HasHamiltonianPath G := by
  obtain ⟨i, j, w, hw⟩ := hh
  obtain ⟨x, hx⟩ := surj i
  obtain ⟨y, p, hp⟩ := lift_walk π fibers exits w x hx
  exact ⟨x, y, p, fun z => (hp z).trans (hw (π z))⟩

lemma all_orders (h1 : H1) (h2 : H2) (n : ℕ) :
    ∀ {U : Type} [Fintype U] [DecidableEq U] (A : SimpleGraph U) [DecidableRel A.Adj],
      Fintype.card U = n → A.Connected → IsVertexTransitive A → HasHamiltonianPath A := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ _ A _ hn hc ht
    have hne : Nonempty U := hc.nonempty
    have hpos : 0 < Fintype.card U := Fintype.card_pos
    by_cases hone : Fintype.card U = 1
    · have : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp hone.le
      obtain ⟨u⟩ := hne
      exact ⟨u, u, Walk.nil, Walk.IsHamiltonian.of_subsingleton⟩
    by_cases hprime : (Fintype.card U).Prime
    · exact turner A hprime hc ht
    by_cases parts : ∃ (T : Type) (ft : Fintype T) (B : SimpleGraph T) (π : U → T),
        1 < @Fintype.card T ft ∧ @Fintype.card T ft < Fintype.card U ∧
        Function.Surjective π ∧ B.Connected ∧ IsVertexTransitive B ∧
        (∀ i, (A.induce {x | π x = i}).Connected ∧ IsVertexTransitive (A.induce {x | π x = i})) ∧
        ∀ x i, B.Adj (π x) i → ∃ y, A.Adj x y ∧ π y = i
    · obtain ⟨T, ft, B, π, hlo, hlt, surj, hbc, hbt, hf, exits⟩ := parts
      have hsmall : HasHamiltonianPath B := ih _ (hlt.trans_eq hn) B rfl hbc hbt
      refine lift_path π surj (fun i => ⟨(hf i).2, ?_⟩) exits hsmall
      let S : Set U := {u | π u = i}
      have hcard : Fintype.card S < Fintype.card U := by
        apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
        intro cover
        have : Nontrivial T := Fintype.one_lt_card_iff_nontrivial.mp hlo
        obtain ⟨j, hji⟩ := exists_ne i
        obtain ⟨u, hu⟩ := surj j
        obtain ⟨v, hv⟩ := cover u
        exact hji (by rw [← hu, ← hv]; exact v.property)
      exact ih _ (hcard.trans_eq hn) (A.induce S) rfl (hf i).1 (hf i).2
    · rcases composite_cases (Fintype.card U) (by omega) hprime with h | h
      · exact h1 A h hc ht parts
      · exact h2 A h hc ht parts

theorem main : H1 → H2 → OMA.R_LovaszConjecture_lovasz_conjecture_R1.H2 := by
  intro h1 h2 V _ _ G _ _ hc ht
  exact all_orders h1 h2 _ G rfl hc ht

end OMA.R_LovaszConjecture_lovasz_conjecture_R1_H2_R3
