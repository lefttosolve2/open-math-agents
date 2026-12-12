import OMAReductions.R_wp_strongly_regular_R1

-- Credit: @Wineondili

namespace OMA.R_wp_strongly_regular_R1_H1_R1

open Finset SimpleGraph Classical

/-- If symmetric arrays have the same row sums, upper bounds off a distinguished
row and column force equality everywhere. -/
theorem star_completion {V : Type*} [Fintype V] [DecidableEq V]
    (a b : V → V → ℕ) (r : V)
    (sa : ∀ x y, a x y = a y x) (sb : ∀ x y, b x y = b y x)
    (rows : ∀ x, ∑ y, a x y = ∑ y, b x y) (diag : a r r = b r r)
    (upper : ∀ x y, x ≠ r → y ≠ r → a x y ≤ b x y) : ∀ x y, a x y = b x y := by
  have lower (x : V) : b r x ≤ a r x := by
    by_cases hx : x = r
    · simpa [hx] using diag.ge
    rw [sa r x, sb r x]
    have hle := sum_le_sum (s := univ.erase r) (f := a x) (g := b x)
      (fun y hy => upper x y hx (mem_erase.mp hy).1)
    have ha := sum_erase_add univ (a x) (mem_univ r)
    have hb := sum_erase_add univ (b x) (mem_univ r)
    have h := rows x
    omega
  have first (y : V) : b r y = a r y :=
    (sum_eq_sum_iff_of_le (s := univ) (fun i _ => lower i)).mp (rows r).symm y (mem_univ y)
  intro x y
  by_cases hx : x = r
  · simpa [hx] using (first y).symm
  apply (sum_eq_sum_iff_of_le (s := univ) (f := a x) (g := b x) ?_).mp (rows x) y (mem_univ y)
  intro z _
  by_cases hz : z = r
  · subst z
    rw [sa x r, sb x r, first x]
  · exact upper x z hx hz

/-- The two-walk matrix has row sum k squared on a k-regular graph. -/
theorem codegree_row {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (reg : G.IsRegularOfDegree k) (x : V) :
    ∑ y, Fintype.card (G.commonNeighbors x y) = k * k := by
  have entry (u v : V) : Fintype.card (G.commonNeighbors u v) =
      (G.adjMatrix ℕ * G.adjMatrix ℕ) u v := by
    rw [← pow_two, adjMatrix_pow_apply_eq_card_walk]
    exact (Fintype.card_congr (G.walkLengthTwoEquivCommonNeighbors u v)).symm
  simp_rw [entry, adjMatrix_mul_apply]
  rw [sum_comm]
  have row (u : V) : ∑ y, G.adjMatrix ℕ u y = k := by
    simp only [adjMatrix_apply, sum_boole, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree, reg u, Nat.cast_id]
  simp only [row, sum_const, card_neighborFinset_eq_degree, reg x, smul_eq_mul]


/-- A 21-regular graph on 400 vertices is certified by one-sided common-neighbour
bounds only on pairs avoiding one vertex. -/
theorem srg_of_punctured_caps {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : V)
    (order : Fintype.card V = 400)
    (reg : G.IsRegularOfDegree 21)
    (cap : ∀ x y, x ≠ r → y ≠ r → x ≠ y →
      Fintype.card (G.commonNeighbors x y) ≤ (if G.Adj x y then 2 else 1)) :
    G.IsSRGWith 400 21 2 1 := by
  let a (x y : V) := Fintype.card (G.commonNeighbors x y)
  let b (x y : V) := (if x = y then 20 else 0) + 1 + (if G.Adj x y then 1 else 0 : ℕ)
  have ad (x : V) : a x x = 21 := by
    change Fintype.card (G.commonNeighbors x x) = 21
    have hset : G.commonNeighbors x x = G.neighborSet x := Set.inter_self _
    simpa only [← Nat.card_eq_fintype_card, hset, Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using (show G.degree x = 21 from reg x)
  have rows (x : V) : ∑ y, a x y = ∑ y, b x y := by
    have ar := codegree_row G reg x
    have neighbors : ∑ y, (if G.Adj x y then 1 else 0 : ℕ) = 21 := by
      rw [sum_boole, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree, reg x]
      rfl
    simpa [a, b, sum_add_distrib, neighbors, order] using ar
  have eqs := star_completion a b r (fun x y => by simp only [a, G.commonNeighbors_symm x y])
    (fun x y => by simp only [b, @eq_comm _ x y, G.adj_comm x y]) rows
    (by simp [b, ad]) (by
      intro x y hx hy
      by_cases hxy : x = y
      · subst y; simp [b, ad]
      · have h := cap x y hx hy hxy
        by_cases e : G.Adj x y <;> simpa [a, b, hxy, e] using h)
  refine ⟨order, reg, ?_, ?_⟩
  · intro x y h
    simpa [a, b, h.ne, h] using eqs x y
  · intro x y hxy h
    simpa [a, b, hxy, h] using eqs x y

/-- The 378 outer vertices are arranged in 21 fibres of size 18. Each fibre
induces a 2-regular graph. Each pair of different fibres is empty or a perfect
matching, with exactly two empty partners per fibre. Only upper bounds are
required on the common-neighbour counts. -/
def H1 : Prop := ∃ (R : SimpleGraph (Fin 21 × Fin 18)) (M : SimpleGraph (Fin 21)),
    R.IsRegularOfDegree 20 ∧ M.IsRegularOfDegree 2 ∧
    (∀ x i, (∑ b : Fin 18, if R.Adj x (i, b) then 1 else 0 : ℕ) =
      if x.1 = i then 2 else if M.Adj x.1 i then 0 else 1) ∧
    (∀ x y, x ≠ y → Fintype.card (R.commonNeighbors x y) + (if x.1 = y.1 then 1 else 0) ≤
      if R.Adj x y then 2 else 1)

/-- The quotient bound forces the 2-regular graph of missing fibre pairs to
be a disjoint union of triangles. This is a problem on 21 labels only. -/
def H2 : Prop := ∀ M : SimpleGraph (Fin 21), M.IsRegularOfDegree 2 →
    let q (i j : Fin 21) : ℕ := if i = j then 2 else if M.Adj i j then 0 else 1
    (∀ i j, i ≠ j → ∑ t, q i t * q t j ≤ 18 + q i j) →
    ∀ i j, i ≠ j → Fintype.card (M.commonNeighbors i j) ≤ if M.Adj i j then 1 else 0

/-- A form of the common-neighbour count convenient for disjoint vertex types. -/
theorem count_common {V : Type*} [Fintype V] (G : SimpleGraph V) (x y : V) :
    Fintype.card (G.commonNeighbors x y) = ∑ z, if G.Adj x z ∧ G.Adj y z then 1 else 0 := by
  rw [← Finset.card_filter]
  exact Fintype.card_ofFinset _ (fun z => by simp [G.mem_commonNeighbors])

theorem count_degree {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) :
    G.degree x = ∑ z, if G.Adj x z then 1 else 0 := by
  rw [← Finset.card_filter, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree]

/-- Counting two-edge walks from one vertex of fibre i into fibre j, first
by their middle fibre and then by their endpoint, gives the quotient bound. -/
theorem quotient_bound (R : SimpleGraph (Fin 21 × Fin 18)) (q : Fin 21 → Fin 21 → ℕ)
    (fibre : ∀ x i, (∑ b : Fin 18, if R.Adj x (i, b) then 1 else 0 : ℕ) = q x.1 i)
    (cap : ∀ x y, x ≠ y → Fintype.card (R.commonNeighbors x y) + (if x.1 = y.1 then 1 else 0) ≤
      if R.Adj x y then 2 else 1) (i j : Fin 21) (hij : i ≠ j) :
    ∑ t, q i t * q t j ≤ 18 + q i j := by
  let x : Fin 21 × Fin 18 := (i, 0)
  have entry (b : Fin 18) : Fintype.card (R.commonNeighbors x (j,b)) =
      ∑ z, (if R.Adj x z then 1 else 0 : ℕ) * (if R.Adj z (j,b) then 1 else 0 : ℕ) := by
    rw [count_common]
    refine sum_congr rfl (fun z _ => ?_)
    rw [R.adj_comm (j,b) z]
    split_ifs <;> simp_all
  have double : (∑ b : Fin 18, Fintype.card (R.commonNeighbors x (j,b))) = ∑ t, q i t * q t j := by
    simp_rw [entry]
    rw [sum_comm, Fintype.sum_prod_type]
    simp_rw [← mul_sum, fibre, ← sum_mul, fibre]
    rfl
  rw [← double]
  calc
    _ ≤ ∑ b : Fin 18, (1 + if R.Adj x (j,b) then 1 else 0 : ℕ) := by
      apply sum_le_sum; intro b _
      have ne : x ≠ (j,b) := fun h => hij (congrArg Prod.fst h)
      have hc := cap x (j,b) ne
      by_cases e : R.Adj x (j,b) <;> simpa [x, hij, e] using hc
    _ = _ := by rw [sum_add_distrib, fibre]; simp [x]

theorem canonical_ite (p : Prop) [d : Decidable p] (m n : ℕ) :
    @ite ℕ p d m n = @ite ℕ p (Classical.propDecidable p) m n := by
  rw [Subsingleton.elim d (Classical.propDecidable p)]

/-- Add a root and 21 labels to the outer graph, joining each label to its
fibre, the root to every label, and the labels along the missing fibre pairs. -/
theorem assemble (R : SimpleGraph (Fin 21 × Fin 18)) (M : SimpleGraph (Fin 21))
    (rr : R.IsRegularOfDegree 20) (mr : M.IsRegularOfDegree 2)
    (fibre : ∀ x i, (∑ b : Fin 18, if R.Adj x (i,b) then 1 else 0 : ℕ) =
      if x.1 = i then 2 else if M.Adj x.1 i then 0 else 1)
    (cap : ∀ x y, x ≠ y → Fintype.card (R.commonNeighbors x y) + (if x.1 = y.1 then 1 else 0) ≤
      if R.Adj x y then 2 else 1)
    (tri : ∀ i j, i ≠ j → Fintype.card (M.commonNeighbors i j) ≤ if M.Adj i j then 1 else 0) :
    OMA.R_wp_strongly_regular_R1.H1 := by
  let V := Unit ⊕ (Fin 21 ⊕ (Fin 21 × Fin 18))
  let rel : V → V → Prop
    | .inl _, .inr (.inl _) | .inr (.inl _), .inl _ => True
    | .inr (.inl i), .inr (.inl j) => M.Adj i j
    | .inr (.inl i), .inr (.inr x) | .inr (.inr x), .inr (.inl i) => x.1 = i
    | .inr (.inr x), .inr (.inr y) => R.Adj x y
    | _, _ => False
  let G : SimpleGraph V := {
    Adj := rel
    symm := ⟨by rintro (u | i | x) (v | j | y) <;> simp [rel, M.adj_comm, R.adj_comm]⟩
    loopless := ⟨by rintro (u | i | x) <;> simp [rel]⟩ }
  let root : V := .inl ()
  have order : Fintype.card V = 400 := by simp [V]
  have point (i : Fin 21) (n : ℕ) : (∑ j : Fin 21, if j = i then n else 0) = n := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h; simp [h]
    · simp
  have point' (i : Fin 21) (n : ℕ) : (∑ j : Fin 21, if i = j then n else 0) = n := by
    simpa only [eq_comm] using point i n
  simp only [canonical_ite] at point point'
  have reg : G.IsRegularOfDegree 21 := by
    rintro (u | i | x)
    · rw [count_degree]; simp only [V, Fintype.sum_sum_type, G, rel]; simp
    · have dm := (count_degree M i).symm.trans (mr i)
      rw [count_degree]; simp only [V, Fintype.sum_sum_type, G, rel]
      rw [dm, Fintype.sum_prod_type]
      simp only [canonical_ite, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_ite, mul_one, mul_zero]
      simp only [Fintype.card_unique, if_true, Nat.reduceAdd, point]
    · have dr := (count_degree R x).symm.trans (rr x)
      rw [count_degree]; simp only [V, Fintype.sum_sum_type, G, rel]
      rw [dr]
      simp only [canonical_ite, if_false, sum_const_zero, zero_add, point', Nat.reduceAdd]
  have bounds : ∀ u v : V, u ≠ root → v ≠ root → u ≠ v →
      Fintype.card (G.commonNeighbors u v) ≤ if G.Adj u v then 2 else 1 := by
    have mixed (i : Fin 21) (x : Fin 21 × Fin 18) :
        Fintype.card (G.commonNeighbors (.inr (.inl i)) (.inr (.inr x))) ≤
          if x.1 = i then 2 else 1 := by
      rw [count_common]; simp only [V, Fintype.sum_sum_type, G, rel]
      rw [Fintype.sum_prod_type]
      have outer : (∑ t : Fin 21, ∑ b : Fin 18, if t = i ∧ R.Adj x (t,b) then 1 else 0 : ℕ) =
          ∑ b : Fin 18, if R.Adj x (i,b) then 1 else 0 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro t _ ht; simp [ht]
        · simp
      simp only [canonical_ite] at outer ⊢
      rw [outer]
      simp only [canonical_ite] at fibre
      rw [fibre]
      have lab : (∑ t : Fin 21, if M.Adj i t ∧ x.1 = t then 1 else 0 : ℕ) =
          (if M.Adj i x.1 then 1 else 0) := by
        rw [Finset.sum_eq_single x.1]
        · simp
        · intro t _ ht; simp [Ne.symm ht]
        · simp
      simp only [canonical_ite] at lab
      rw [lab]
      by_cases same : x.1 = i
      · simp [same]
      · by_cases e : M.Adj x.1 i <;> simp [same, e, M.adj_comm i x.1]
    rintro (u | i | x) (v | j | y) hu hv hne
    all_goals try {cases u; exact (hu rfl).elim}
    all_goals try {cases v; exact (hv rfl).elim}
    · have ne : i ≠ j := fun h => hne (by subst j; rfl)
      have ht := tri i j ne
      rw [count_common] at ht ⊢
      simp only [V, Fintype.sum_sum_type, G, rel]
      have noOuter : (∑ z : Fin 21 × Fin 18, if z.1 = i ∧ z.1 = j then 1 else 0 : ℕ) = 0 :=
        sum_eq_zero (fun z _ => if_neg (fun h => ne (h.1.symm.trans h.2)))
      simp only [canonical_ite] at noOuter ht ⊢
      rw [noOuter]
      simp only [and_self, if_true, sum_const, card_univ, Fintype.card_unique, smul_eq_mul, one_mul, Nat.add_zero]
      by_cases e : M.Adj i j <;> simp only [e, if_true, if_false] at ht ⊢ <;> omega
    · by_cases e : y.1 = i <;> simpa [G, rel, e] using mixed i y
    · have h := mixed j x
      simp only [G.commonNeighbors_symm (.inr (.inl j)) (.inr (.inr x))] at h
      by_cases e : x.1 = j <;> simpa [G, rel, e] using h
    · have ne : x ≠ y := fun h => hne (by subst y; rfl)
      have h := cap x y ne
      rw [count_common] at h ⊢
      simp only [V, Fintype.sum_sum_type, G, rel]
      have labels : (∑ i : Fin 21, if x.1 = i ∧ y.1 = i then 1 else 0 : ℕ) =
          if x.1 = y.1 then 1 else 0 := by
        rw [Finset.sum_eq_single x.1]
        · simp [eq_comm]
        · intro i _ hi; simp [Ne.symm hi]
        · simp
      simp only [canonical_ite] at labels h ⊢
      rw [labels]; simpa [Nat.add_comm] using h
  have srg := srg_of_punctured_caps G root order reg bounds
  have nt : G ≠ ⊤ := by
    intro h
    have edge : G.Adj root (.inr (.inr (0,0))) := h ▸ (top_adj _ _).mpr (by decide)
    exact edge
  exact ⟨V, inferInstance, G, inferInstance, 400, 21, 2, srg, by decide, nt⟩

/-- In the quotient, the weight matrix is J + I - A. Expanding its square
turns the fibre bound into the triangle condition on the missing pairs. -/
theorem quotient_rigidity : H2 := by
  intro M mr
  let q (i j : Fin 21) : ℕ := if i = j then 2 else if M.Adj i j then 0 else 1
  change (∀ i j, i ≠ j → ∑ t, q i t * q t j ≤ 18 + q i j) → _
  intro bound i j hij
  let A := M.adjMatrix ℤ
  let J : Matrix (Fin 21) (Fin 21) ℤ := Matrix.of (fun _ _ => 1)
  let Q := J + 1 - A
  have entry (u v : Fin 21) : (q u v : ℤ) = Q u v := by
    by_cases e : u = v
    · subst v; simp [q, Q, A, J]
    · by_cases a : M.Adj u v <;> simp [q, Q, A, J, e, a, adjMatrix_apply]
  have JJ : J * J = 21 • J := by ext u v; simp [J, Matrix.mul_apply]
  have AJ : A * J = 2 • J := by
    ext u v
    simp [A, J, adjMatrix_mul_apply, mr u]
  have JA : J * A = 2 • J := by
    ext u v
    simp [A, J, mul_adjMatrix_apply, mr v]
  have expansion : Q * Q = 19 • J + 1 - 2 • A + A * A := by
    dsimp only [Q]
    simp only [sub_mul, mul_sub, add_mul, mul_add, JJ, AJ, JA, one_mul, mul_one]
    abel
  have c : (A * A) i j = (Fintype.card (M.commonNeighbors i j) : ℤ) := by
    rw [← pow_two, show A = M.adjMatrix ℤ from rfl, adjMatrix_pow_apply_eq_card_walk]
    exact_mod_cast Fintype.card_congr (M.walkLengthTwoEquivCommonNeighbors i j)
  have h : (Q * Q) i j ≤ 18 + Q i j := by
    have hc : ((∑ t, q i t * q t j : ℕ) : ℤ) ≤ (18 : ℤ) + (q i j : ℤ) := by exact_mod_cast bound i j hij
    simpa only [Nat.cast_sum, Nat.cast_mul, entry, Matrix.mul_apply] using hc
  rw [expansion] at h
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, c] at h
  simp only [nsmul_eq_mul] at h
  have delta : (1 : Matrix (Fin 21) (Fin 21) ℤ) i j = 0 := Matrix.one_apply_ne' hij.symm
  change 19 * 1 + (1 : Matrix _ _ ℤ) i j - 2 * A i j + (Fintype.card (M.commonNeighbors i j) : ℤ) ≤
      18 + (1 + (1 : Matrix _ _ ℤ) i j - A i j) at h
  by_cases edge : M.Adj i j <;> simp only [A, adjMatrix_apply, edge, delta, if_true, if_false] at h ⊢ <;> omega

theorem main : H1 → H2 → OMA.R_wp_strongly_regular_R1.H1 := by
  rintro ⟨R, M, rr, mr, fibre, cap⟩ rigidity
  exact assemble R M rr mr fibre cap (rigidity M mr (quotient_bound R _ fibre cap))

/-- Only the labelled outer graph construction remains. -/
theorem outer_suffices (outer : H1) : OMA.R_wp_strongly_regular_R1.H1 :=
  main outer quotient_rigidity

end OMA.R_wp_strongly_regular_R1_H1_R1
