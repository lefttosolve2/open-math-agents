import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2
-- Credit: @billylubanski

/-! Prune two copies of any rooted branch, orienting their attachment arcs
oppositely. Their internal orientations agree. At each image of the parent,
the two admissible sets of branch homomorphisms are disjoint. -/
open scoped Classical
open Finset
namespace OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R2

-- Adapted from the sibling-leaf count_pair, replacing vertices by entire homomorphisms.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R2.lean#L13-L73 (via LTS Wiki)
theorem paired_count {V A B W : Type} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W]
    (D : Digraph V) (P : Digraph A) (Q : Digraph B) (G : Digraph W)
    [DecidableRel D.Adj] [DecidableRel P.Adj] [DecidableRel Q.Adj] [DecidableRel G.Adj]
    (hG : G.IsTournament) (i : A → V) (l r : B → V) (a : A) (b : B)
    (cover : ∀ v, (∃ x, i x=v) ∨ (∃ x, l x=v) ∨ (∃ x, r x=v))
    (pi' : ∀ x y, P.Adj x y → D.Adj (i x) (i y))
    (ql : ∀ x y, Q.Adj x y → D.Adj (l x) (l y))
    (qr : ∀ x y, Q.Adj x y → D.Adj (r x) (r y))
    (e : D.Adj (l b) (i a)) (e' : D.Adj (i a) (r b)) :
    4 * D.homCount G ≤ P.homCount G * (Q.homCount G)^2 := by
  let core (f : D →g G) : P →g G := ⟨fun x => f (i x), fun h => f.map_adj' (pi' _ _ h)⟩
  let L (f : D →g G) : Q →g G := ⟨fun x => f (l x), fun h => f.map_adj' (ql _ _ h)⟩
  let R (f : D →g G) : Q →g G := ⟨fun x => f (r x), fun h => f.map_adj' (qr _ _ h)⟩
  let F (g : P →g G) := {h : Q →g G // G.Adj (h b) (g a)} × {h : Q →g G // G.Adj (g a) (h b)}
  let enc (f : D →g G) : Σ g : P →g G, F g :=
    ⟨core f, ⟨L f,f.map_adj' e⟩, ⟨R f,f.map_adj' e'⟩⟩
  have inj : Function.Injective enc := by
    intro f g eq
    have same : f.toFun = g.toFun := by
      funext v
      rcases cover v with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩
      · exact congrArg (fun z : Σ h : P →g G, F h => z.1 x) eq
      · exact congrArg (fun z : Σ h : P →g G, F h => z.2.1.val x) eq
      · exact congrArg (fun z : Σ h : P →g G, F h => z.2.2.val x) eq
    cases f
    cases g
    congr
  have bound (g : P →g G) : 4 * Fintype.card (F g) ≤ Q.homCount G ^ 2 := by
    let I := univ.filter (fun h : Q →g G => G.Adj (h b) (g a))
    let O := univ.filter (fun h : Q →g G => G.Adj (g a) (h b))
    have dis : Disjoint I O := by
      refine disjoint_left.mpr ?_
      intro h hi ho
      have x := (mem_filter.mp hi).2
      by_cases eq : h b = g a
      · rw [eq] at x
        exact hG.1 _ x
      · exact ((hG.2 _ _ eq).mp x) (mem_filter.mp ho).2
    have le : I.card+O.card ≤ Q.homCount G := by
      rw [← card_union_of_disjoint dis]
      exact card_le_univ _
    have ci : Fintype.card {h : Q →g G // G.Adj (h b) (g a)} = I.card :=
      Fintype.card_of_subtype _ (by simp [I])
    have co : Fintype.card {h : Q →g G // G.Adj (g a) (h b)} = O.card :=
      Fintype.card_of_subtype _ (by simp [O])
    rw [show Fintype.card (F g) = _ from Fintype.card_prod _ _,ci,co]
    apply le_trans _ (Nat.pow_le_pow_left le 2)
    zify
    nlinarith [sq_nonneg ((I.card : ℤ)-O.card)]
  calc
    _ ≤ 4 * Fintype.card (Σ g : P →g G, F g) :=
      Nat.mul_le_mul_left _ (Fintype.card_le_of_injective enc inj)
    _ = ∑ g : P →g G, 4 * Fintype.card (F g) := by rw [Fintype.card_sigma,mul_sum]
    _ ≤ ∑ _g : P →g G, Q.homCount G ^ 2 := sum_le_sum fun g _ => bound g
    _ = _ := by simp [Digraph.homCount]

/-- Trees with no nonidentity automorphism fixing a vertex. -/
def H1 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj], T.IsTree →
    (∀ e : T ≃g T, ∀ x, e x=x → ∀ y, e y=y) →
    ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W)
        [DecidableRel G.Adj], G.IsTournament → D.homDensity G ≤ (1/2 : ℝ)^T.edgeFinset.card

/-- A purely structural decomposition and orientation extension. No host tournament
or density enters this part. Root at a fixed vertex and take two children exchanged
or moved to one another at a first branching point where the action is nontrivial. -/
def H2 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj], T.IsTree →
    (∃ e : T ≃g T, ∃ x y, e x=x ∧ e y≠y) →
    ∃ (A B : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype B) (_ : DecidableEq B)
      (U : SimpleGraph A) (J : SimpleGraph B) (_ : DecidableRel U.Adj) (_ : DecidableRel J.Adj),
      U.IsTree ∧ J.IsTree ∧ Fintype.card V = Fintype.card A + 2 * Fintype.card B ∧
      ∃ (i : A → V) (l r : B → V) (a : A) (b : B),
        (∀ v, (∃ x, i x=v) ∨ (∃ x, l x=v) ∨ (∃ x, r x=v)) ∧
        ∀ (P : Digraph A) (Q : Digraph B), P.IsOrientation U → Q.IsOrientation J →
        ∃ D : Digraph V, D.IsOrientation T ∧
          (∀ x y, P.Adj x y → D.Adj (i x) (i y)) ∧
          (∀ x y, Q.Adj x y → D.Adj (l x) (l y)) ∧
          (∀ x y, Q.Adj x y → D.Adj (r x) (r y)) ∧
          D.Adj (l b) (i a) ∧ D.Adj (i a) (r b)

theorem induction_step (base : H1) (split : H2) (n : ℕ) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
      Fintype.card V=n → T.IsTree →
      ∃ D : Digraph V, D.IsOrientation T ∧
        ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W)
          [DecidableRel G.Adj], G.IsTournament → D.homDensity G ≤ (1/2 : ℝ)^T.edgeFinset.card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ T _ size tree
    by_cases h : ∃ e : T ≃g T, ∃ x y, e x=x ∧ e y≠y
    · obtain ⟨A,B,fa,da,fb,db,U,J,du,dj,tu,tj,card,i,l,r,a,b,cov,ext⟩ := split T tree h
      have bp : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨b⟩
      obtain ⟨P,hP,p⟩ := ih (Fintype.card A) (by omega) U rfl tu
      obtain ⟨Q,hQ,q⟩ := ih (Fintype.card B) (by omega) J rfl tj
      obtain ⟨D,hD,pi',ql,qr,e,e'⟩ := ext P Q hP hQ
      refine ⟨D,hD,?_⟩
      intro W _ _ _ G _ hg
      have hc := paired_count D P Q G hg i l r a b cov pi' ql qr e e'
      have count : 4 * (D.homCount G : ℝ) ≤ (P.homCount G : ℝ)*(Q.homCount G : ℝ)^2 := by
        exact_mod_cast hc
      have wp : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
      have h1 := (div_le_iff₀ (pow_pos wp _)).mp (p G hg)
      have h2 := (div_le_iff₀ (pow_pos wp _)).mp (q G hg)
      have h3 := mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 2) (by positivity) (by positivity)
      have edges : T.edgeFinset.card = U.edgeFinset.card + J.edgeFinset.card*2 + 2 := by
        have := tree.card_edgeFinset
        have := tu.card_edgeFinset
        have := tj.card_edgeFinset
        omega
      unfold Digraph.homDensity
      apply (div_le_iff₀ (pow_pos wp _)).mpr
      rw [edges,card, Nat.mul_comm 2 (Fintype.card B), pow_add,pow_add,pow_mul,pow_add,pow_mul]
      nlinarith only [count,h3]
    · exact base T tree fun e x hx y => by
        by_contra hy
        exact h ⟨e,x,y,hx,hy⟩

theorem main : H1 → H2 →
    OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2.H2 := by
  intro base split V _ _ T _ tree _ _
  exact induction_step base split _ T rfl tree

end OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R2
