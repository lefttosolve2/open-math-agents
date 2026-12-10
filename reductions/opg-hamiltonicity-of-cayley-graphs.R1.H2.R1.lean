import OMAReductions.R_opg_hamiltonicity_of_cayley_graphs_R1

-- Credit: @para1lel
-- The full-order generator argument adapts @Oceanswave's proof of the prime-order case.

namespace OMA.R_opg_hamiltonicity_of_cayley_graphs_R1_H2_R1

open SimpleGraph OMA.S_opg_hamiltonicity_of_cayley_graphs

/-!
A full-order connection element traverses the whole graph by its powers.
Also, when the connection set contains two cyclic product directions, one
of even order, the corresponding spanning grid has a Hamiltonian cycle.
Traverse each row in the opposite direction from the previous row. This
makes each row end in the same column where the next row starts. The last
row ends in the first column, so the last vertical edge closes the cycle.
-/

private theorem ofCyclicOrder {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {n : ℕ} (hn : 3 ≤ n) (size : n = Fintype.card V) (f : Fin n ↪ V)
    (step : ∀ i, G.Adj (f i) (f (finRotate n i))) : G.IsHamiltonian := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  have copy : (cycleGraph (d + 2)).IsContained G := by
    refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
    intro a b hab
    rcases cycleGraph_adj.mp hab with h | h
    · have he := (sub_eq_iff_eq_add'.mp h).trans (finRotate_apply b).symm
      simpa only [he] using (step b).symm
    · have he := (sub_eq_iff_eq_add'.mp h).trans (finRotate_apply a).symm
      simpa only [he] using step a
  obtain ⟨v, c, hc, len⟩ := (cycleGraph_isContained_iff hn).mp copy
  exact fun _ => ⟨v, c, Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hc, len.trans size⟩⟩

private theorem fullOrder {G : Type} [Group G] [Fintype G] [DecidableEq G] (S : Set G)
    (hsize : 3 ≤ Fintype.card G) (s : G) (hs : s ∈ S) (ord : orderOf s = Fintype.card G) :
    (cayley S).IsHamiltonian := by
  have hsne : s ≠ 1 := by
    intro he
    have h := orderOf_eq_one_iff.mpr he
    omega
  let f : Fin (Fintype.card G) ↪ G := ⟨fun i => s ^ i.val, fun i j h =>
    Fin.ext (pow_injOn_Iio_orderOf (ord.symm ▸ i.isLt) (ord.symm ▸ j.isLt) h)⟩
  apply ofCyclicOrder (cayley S) hsize rfl f
  intro i
  have hstep : (f i)⁻¹ * f (finRotate _ i) = s := by
    have hval : (finRotate (Fintype.card G) i).val = (i.val + 1) % Fintype.card G := by
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < Fintype.card G)]
    change (s ^ i.val)⁻¹ * s ^ (finRotate (Fintype.card G) i).val = s
    have hmod : (i.val + 1) % Fintype.card G = (i.val + 1) % orderOf s :=
      congrArg ((i.val + 1) % ·) ord.symm
    rw [hval, hmod, pow_mod_orderOf, pow_succ, inv_mul_cancel_left]
  have hne : f i ≠ f (finRotate _ i) := fun he => hsne (by rw [← hstep, he, inv_mul_cancel])
  rw [cayley, SimpleGraph.fromRel_adj]
  exact ⟨hne, Or.inl (hstep.symm ▸ hs)⟩

private theorem gridCycle {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hsize : 3 ≤ Fintype.card V) {m n : ℕ} (even : Even (m + 1))
    (e : Fin (m + 1) × Fin (n + 1) ≃ V)
    (horiz : ∀ (i : Fin (m + 1)) (j : Fin n), G.Adj (e (i, j.castSucc)) (e (i, j.succ)))
    (vert : ∀ i j, G.Adj (e (i, j)) (e (finRotate (m + 1) i, j))) : G.IsHamiltonian := by
  let r (i : Fin (m + 1)) (j : Fin (n + 1)) : Fin (n + 1) :=
    if Even i.val then j else j.rev
  have inv (i) (j) : r i (r i j) = j := by
    by_cases h : Even i.val <;> simp [r, h]
  let snake : Equiv.Perm (Fin (m + 1) × Fin (n + 1)) :=
    ⟨fun p => (p.1, r p.1 p.2), fun p => (p.1, r p.1 p.2),
      fun p => Prod.ext rfl (inv _ _), fun p => Prod.ext rfl (inv _ _)⟩
  let F := finProdFinEquiv.symm.trans (snake.trans e)
  have size : (m + 1) * (n + 1) = Fintype.card V := by
    simpa using Fintype.card_congr F
  have orderBound : 3 ≤ (m + 1) * (n + 1) := size.symm ▸ hsize
  have rotateIndex (u v : Fin ((m + 1) * (n + 1)))
      (h : v.val = (u.val + 1) % ((m + 1) * (n + 1))) : finRotate _ u = v := by
    apply Fin.ext
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < (m + 1) * (n + 1))]
    exact h.symm
  apply ofCyclicOrder G orderBound size F.toEmbedding
  intro k
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  change G.Adj (F (finProdFinEquiv (i, j))) (F (finRotate _ (finProdFinEquiv (i, j))))
  have form (a : Fin (m + 1)) (b : Fin (n + 1)) :
      F (finProdFinEquiv (a, b)) = e (a, r a b) := by simp [F, snake]
  rw [form]
  by_cases hj : j.val < n
  · let b : Fin n := ⟨j.val, hj⟩
    have cast : b.castSucc = j := rfl
    have next : finRotate _ (finProdFinEquiv (i, j)) = finProdFinEquiv (i, b.succ) := by
      apply rotateIndex
      change j.val + 1 + (n + 1) * i.val =
        (j.val + (n + 1) * i.val + 1) % ((m + 1) * (n + 1))
      have bound := (finProdFinEquiv (i, b.succ)).isLt
      change j.val + 1 + (n + 1) * i.val < (m + 1) * (n + 1) at bound
      rw [Nat.add_right_comm j.val] at bound ⊢
      exact (Nat.mod_eq_of_lt bound).symm
    rw [next, form, ← cast]
    by_cases he : Even i.val
    · simpa [r, he] using horiz i b
    · have left : b.castSucc.rev = b.rev.succ := Fin.ext (by
        simp [Fin.val_rev]
        have := b.isLt
        omega)
      have right : b.succ.rev = b.rev.castSucc := Fin.ext (by simp [Fin.val_rev])
      simpa [r, he, left, right] using (horiz i b.rev).symm
  · have last : j = Fin.last n := Fin.ext (by have := j.isLt; simp; omega)
    subst j
    let i' := finRotate (m + 1) i
    have nextRow (hi : i.val < m) : i'.val = i.val + 1 := by
      change (finRotate (m + 1) i).val = _
      have hne : i ≠ Fin.last m := by
        intro h
        have he := congrArg Fin.val h
        simp at he
        omega
      rw [finRotate_apply, Fin.val_add_one, if_neg hne]
    have next : finRotate _ (finProdFinEquiv (i, Fin.last n)) = finProdFinEquiv (i', 0) := by
      apply rotateIndex
      by_cases hi : i.val < m
      · have ni := nextRow hi
        have hlt := (finProdFinEquiv (i', (0 : Fin (n + 1)))).isLt
        change 0 + (n + 1) * i'.val < (m + 1) * (n + 1) at hlt
        change 0 + (n + 1) * i'.val = (n + (n + 1) * i.val + 1) % ((m + 1) * (n + 1))
        rw [ni, Nat.mul_add, mul_one] at hlt ⊢
        rw [show n + (n + 1) * i.val + 1 = 0 + ((n + 1) * i.val + (n + 1)) by omega,
          Nat.mod_eq_of_lt hlt]
      · have lastI : i = Fin.last m := Fin.ext (by have := i.isLt; simp; omega)
        subst i
        have hz : i' = 0 := finRotate_last
        rw [hz]
        change 0 + (n + 1) * 0 = (n + (n + 1) * m + 1) % ((m + 1) * (n + 1))
        rw [show n + (n + 1) * m + 1 = (m + 1) * (n + 1) by ring]
        simp
    have same : r i (Fin.last n) = r i' 0 := by
      by_cases hi : i.val < m
      · have ni := nextRow hi
        by_cases he : Even i.val <;> simp [r, he, ni, Nat.even_add_one]
      · have lastI : i = Fin.last m := Fin.ext (by have := i.isLt; simp; omega)
        subst i
        have ho : ¬ Even m := Nat.even_add_one.mp even
        simp [r, i', ho]
    rw [next, form, ← same]
    exact vert i (r i (Fin.last n))

private theorem gridOfGenerators {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (S : Set G) (hsize : 3 ≤ Fintype.card G) {m n : ℕ} (even : Even (m + 1))
    (s t : G) (hs : s ∈ S) (ht : t ∈ S) (e : Fin (m + 1) × Fin (n + 1) ≃ G)
    (htwo : 2 ≤ m + 1)
    (horizontal : ∀ (i : Fin (m + 1)) (j : Fin n), e (i, j.succ) = e (i, j.castSucc) * s)
    (vertical : ∀ i j, e (finRotate (m + 1) i, j) = e (i, j) * t) : (cayley S).IsHamiltonian := by
  have adj {a b : G} (hne : a ≠ b) (hc : a⁻¹ * b ∈ S) : (cayley S).Adj a b := by
    rw [cayley, SimpleGraph.fromRel_adj]
    exact ⟨hne, Or.inl hc⟩
  apply gridCycle (cayley S) hsize even e
  · intro i j
    refine adj (fun he => ?_) (by rw [horizontal, inv_mul_cancel_left]; exact hs)
    have eq := congrArg (fun p : Fin (m + 1) × Fin (n + 1) => p.2.val) (e.injective he)
    simp at eq
  · intro i j
    refine adj (fun he => ?_) (by rw [vertical, inv_mul_cancel_left]; exact ht)
    have eq := congrArg Prod.fst (e.injective he)
    have ne : (1 : Fin (m + 1)) ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at this
      contradiction
    change i = finRotate (m + 1) i at eq
    rw [finRotate_apply] at eq
    exact ne (add_left_cancel (show i + 1 = i + 0 by simpa using eq.symm))

/-- Commutative groups with neither a full-order generator nor an even cyclic grid in the given directions. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], 3 ≤ Fintype.card G →
    ¬ (Fintype.card G).Prime → (∀ x y : G, x * y = y * x) →
    ∀ S : Set G, Subgroup.closure S = ⊤ →
      (∀ s ∈ S, orderOf s ≠ Fintype.card G) →
      (¬ ∃ (m n : ℕ) (s t : G) (e : Fin (m + 1) × Fin (n + 1) ≃ G),
        2 ≤ m + 1 ∧ Even (m + 1) ∧ s ∈ S ∧ t ∈ S ∧
        (∀ (i : Fin (m + 1)) (j : Fin n), e (i, j.succ) = e (i, j.castSucc) * s) ∧
        (∀ i j, e (finRotate (m + 1) i, j) = e (i, j) * t)) →
      (cayley S).IsHamiltonian

/-- Noncommutative groups with no even cyclic grid in the given directions. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], 3 ≤ Fintype.card G →
    ¬ (Fintype.card G).Prime → (∃ x y : G, x * y ≠ y * x) →
    ∀ S : Set G, Subgroup.closure S = ⊤ →
      (¬ ∃ (m n : ℕ) (s t : G) (e : Fin (m + 1) × Fin (n + 1) ≃ G),
        2 ≤ m + 1 ∧ Even (m + 1) ∧ s ∈ S ∧ t ∈ S ∧
        (∀ (i : Fin (m + 1)) (j : Fin n), e (i, j.succ) = e (i, j.castSucc) * s) ∧
        (∀ i j, e (finRotate (m + 1) i, j) = e (i, j) * t)) →
      (cayley S).IsHamiltonian

theorem main : H1 → H2 → OMA.R_opg_hamiltonicity_of_cayley_graphs_R1.H2 := by
  intro commCase noncommCase G _ _ _ hsize composite S generates
  by_cases grid : ∃ (m n : ℕ) (s t : G) (e : Fin (m + 1) × Fin (n + 1) ≃ G),
      2 ≤ m + 1 ∧ Even (m + 1) ∧ s ∈ S ∧ t ∈ S ∧
      (∀ (i : Fin (m + 1)) (j : Fin n), e (i, j.succ) = e (i, j.castSucc) * s) ∧
      (∀ i j, e (finRotate (m + 1) i, j) = e (i, j) * t)
  · obtain ⟨m,n,s,t,e,htwo,even,hs,ht,horiz,vert⟩ := grid
    exact gridOfGenerators S hsize even s t hs ht e htwo horiz vert
  by_cases comm : ∀ x y : G, x * y = y * x
  · by_cases full : ∃ s ∈ S, orderOf s = Fintype.card G
    · obtain ⟨s, hs, ord⟩ := full
      exact fullOrder S hsize s hs ord
    · push Not at full
      exact commCase G hsize composite comm S generates full grid
  · push Not at comm
    exact noncommCase G hsize composite comm S generates grid

end OMA.R_opg_hamiltonicity_of_cayley_graphs_R1_H2_R1
