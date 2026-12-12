import OMAReductions.R_arxiv_2611_07082_R1

open OMA.S_arxiv_2611_07082

-- Count ordered adjacent vertex pairs in two parts.
private def mass {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U V : Finset (Fin n)) : ℤ :=
  ∑ x ∈ U, ∑ y ∈ V, if G.Adj x y then (1 : ℤ) else 0

private lemma mass_symm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U V : Finset (Fin n)) : mass G U V = mass G V U := by
  unfold mass
  rw [Finset.sum_comm]
  simp_rw [G.adj_comm]

private lemma mass_union {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U V W : Finset (Fin n)) (h : Disjoint U V) :
    mass G (U ∪ V) W = mass G U W + mass G V W := by
  exact Finset.sum_union h

private lemma mass_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) : mass G A Finset.univ = ∑ x ∈ A, (G.degree x : ℤ) := by
  unfold mass
  apply Finset.sum_congr rfl
  intro x hx
  rw [← G.card_neighborFinset_eq_degree x, G.neighborFinset_eq_filter]
  simp [Finset.sum_boole]

private lemma edgesIn_univ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    edgesIn G Finset.univ = G.edgeFinset.card := by simp [edgesIn]

private lemma mass_diag {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) : mass G A A = 2 * (edgesIn G A : ℤ) := by
  classical
  let H : SimpleGraph (Fin n) := {
    Adj := fun x y => x ∈ A ∧ y ∈ A ∧ G.Adj x y
    symm := ⟨fun x y h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
    loopless := ⟨fun x h => G.loopless.irrefl x h.2.2⟩ }
  have he : H.edgeFinset = G.edgeFinset.filter (fun s => ∀ x ∈ s, x ∈ A) := by
    ext e
    obtain ⟨x, y⟩ := e
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.forall_mem_pair]
    change (x ∈ A ∧ y ∈ A ∧ G.Adj x y) ↔ G.Adj x y ∧ x ∈ A ∧ y ∈ A
    tauto
  have hentry (x y : Fin n) : (if H.Adj x y then (1 : ℤ) else 0) =
      if x ∈ A then (if y ∈ A then (if G.Adj x y then 1 else 0) else 0) else 0 := by
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [H, hx, hy]
  have hmass : mass H Finset.univ Finset.univ = mass G A A := by
    simp [mass, hentry, Finset.sum_ite_irrel]
  rw [← hmass, mass_degree]
  have h := H.sum_degrees_eq_twice_card_edges
  rw [he] at h
  exact_mod_cast h

-- Splitting consecutive vertices in degree order keeps the two degree sums close.
private def graphPairGood {α : Type*} [DecidableEq α]
    (cost : Finset α → ℤ) (A B : Finset α) : Prop :=
  2 * (cost A + cost B) ≤ cost (A ∪ B)

private theorem graphPairPartition {α : Type*} [DecidableEq α]
    (d : α → ℤ) (cost : Finset α → ℤ) (H : ℤ) (hH : 0 ≤ H)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ H)
    (h0 : graphPairGood cost ∅ ∅) (h1 : ∀ u, graphPairGood cost {u} ∅)
    (hstep : ∀ (A B : Finset α) (u v : α), Disjoint A B → u ≠ v →
      u ∉ A ∪ B → v ∉ A ∪ B → graphPairGood cost A B →
      graphPairGood cost (insert u A) (insert v B) ∨
      graphPairGood cost (insert v A) (insert u B))
    (L : List α) (hn : L.Nodup) (hs : L.Pairwise (fun u v => d u ≤ d v)) :
    ∃ A B : Finset α, Disjoint A B ∧ A ∪ B = L.toFinset ∧
      A.card ≤ B.card + 1 ∧ B.card ≤ A.card + 1 ∧ graphPairGood cost A B ∧
      |(∑ i ∈ A, d i) - (∑ i ∈ B, d i)| ≤ 2 * H := by
  suffices aux : ∀ (l : List α) (z : ℤ), z ≤ H → (∀ i ∈ l, z ≤ d i) →
      l.Nodup → l.Pairwise (fun u v => d u ≤ d v) →
      ∃ A B : Finset α, Disjoint A B ∧ A ∪ B = l.toFinset ∧
        A.card ≤ B.card + 1 ∧ B.card ≤ A.card + 1 ∧ graphPairGood cost A B ∧
        |(∑ i ∈ A, d i) - (∑ i ∈ B, d i)| ≤ H - z + H by
    simpa only [sub_zero, two_mul] using aux L 0 hH (fun i _ => (hd i).1) hn hs
  intro l
  induction l using List.twoStepInduction with
  | nil =>
    intro z hz _ _ _
    exact ⟨∅, ∅, by simp, by simp, by simp, by simp, h0, by simp; omega⟩
  | singleton u =>
    intro z hz _ _ _
    refine ⟨{u}, ∅, by simp, by simp, by simp, by simp, h1 u, ?_⟩
    simp only [Finset.sum_singleton, Finset.sum_empty, sub_zero, abs_of_nonneg (hd u).1]
    linarith [(hd u).2]
  | cons_cons u v tail ih _ =>
    intro z hz hlo nodup sorted
    obtain ⟨hu, hn'⟩ := List.nodup_cons.mp nodup
    obtain ⟨hv, ht⟩ := List.nodup_cons.mp hn'
    obtain ⟨huv, hut⟩ := not_or.mp (by simpa only [List.mem_cons] using hu)
    obtain ⟨huLe, hs'⟩ := List.pairwise_cons.mp sorted
    obtain ⟨hvLe, hsTail⟩ := List.pairwise_cons.mp hs'
    have hzu : z ≤ d u := hlo u (by simp)
    have huvLe : d u ≤ d v := huLe v (by simp)
    obtain ⟨A, B, disj, covered, hcA, hcB, good, bound⟩ :=
      ih (d v) (hd v).2 hvLe ht hsTail
    have fu : u ∉ A ∪ B := by simpa [covered] using hut
    have fv : v ∉ A ∪ B := by simpa [covered] using hv
    have finish (x y : α) (hne : x ≠ y) (fx : x ∉ A ∪ B) (fy : y ∉ A ∪ B)
        (hcover : insert x (insert y tail.toFinset) = (u :: v :: tail).toFinset)
        (delta : |d x - d y| ≤ d v - d u)
        (ok : graphPairGood cost (insert x A) (insert y B)) :
        ∃ A' B' : Finset α, Disjoint A' B' ∧ A' ∪ B' = (u :: v :: tail).toFinset ∧
          A'.card ≤ B'.card + 1 ∧ B'.card ≤ A'.card + 1 ∧ graphPairGood cost A' B' ∧
          |(∑ i ∈ A', d i) - (∑ i ∈ B', d i)| ≤ H - z + H := by
      obtain ⟨hxA, hxB⟩ := not_or.mp (Finset.mem_union.not.mp fx)
      obtain ⟨hyA, hyB⟩ := not_or.mp (Finset.mem_union.not.mp fy)
      refine ⟨insert x A, insert y B, ?_, ?_, ?_, ?_, ok, ?_⟩
      · simp [Finset.disjoint_insert_left, Finset.disjoint_insert_right, disj, Ne.symm hne, hxB, hyA]
      · rw [Finset.insert_union, Finset.union_insert, covered, hcover]
      · simpa [Finset.card_insert_of_notMem hxA, Finset.card_insert_of_notMem hyB] using hcA
      · simpa [Finset.card_insert_of_notMem hxA, Finset.card_insert_of_notMem hyB] using hcB
      · rw [Finset.sum_insert hxA, Finset.sum_insert hyB]
        obtain ⟨bl, br⟩ := abs_le.mp bound
        obtain ⟨dl, dr⟩ := abs_le.mp delta
        apply abs_le.mpr
        constructor <;> linarith
    rcases hstep A B u v disj huv fu fv good with ok | ok
    · apply finish u v huv fu fv (by simp) _ ok
      rw [abs_of_nonpos (by omega : d u - d v ≤ 0)]
      omega
    · apply finish v u (Ne.symm huv) fv fu (by simp [Finset.insert_comm]) _ ok
      rw [abs_of_nonneg (by omega : 0 ≤ d v - d u)]

-- One of the two orientations of each new pair preserves the internal-edge bound.
private theorem insert_mass_left {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n)) (u : Fin n) (fresh : u ∉ A) :
    mass G (insert u A) B = mass G {u} B + mass G A B := by
  simp [mass, Finset.sum_insert fresh]

private theorem insert_mass_right {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n)) (u : Fin n) (fresh : u ∉ B) :
    mass G A (insert u B) = mass G A {u} + mass G A B := by
  rw [mass_symm G A (insert u B), insert_mass_left G B A u fresh,
    mass_symm G {u} A, mass_symm G B A]

private theorem insert_mass_diag {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (u : Fin n) (hu : u ∉ A) :
    mass G (insert u A) (insert u A) = mass G A A + 2 * mass G {u} A := by
  rw [insert_mass_left G _ _ _ hu, insert_mass_right G _ _ _ hu, insert_mass_right G _ _ _ hu]
  have self : mass G {u} {u} = 0 := by simp [mass]
  rw [self, mass_symm G A {u}]
  ring

private theorem extend_pair {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A B : Finset (Fin n)) (u v : Fin n) (disj : Disjoint A B)
    (uv : u ≠ v) (hu : u ∉ A ∪ B) (hv : v ∉ A ∪ B)
    (good : 2 * (mass G A A + mass G B B) ≤ mass G (A ∪ B) (A ∪ B)) :
    2 * (mass G (insert u A) (insert u A) + mass G (insert v B) (insert v B)) ≤
        mass G (insert u A ∪ insert v B) (insert u A ∪ insert v B) ∨
    2 * (mass G (insert v A) (insert v A) + mass G (insert u B) (insert u B)) ≤
        mass G (insert v A ∪ insert u B) (insert v A ∪ insert u B) := by
  have hA : u ∉ A ∧ v ∉ A := ⟨fun h => hu (Finset.mem_union_left _ h),
    fun h => hv (Finset.mem_union_left _ h)⟩
  have hB : u ∉ B ∧ v ∉ B := ⟨fun h => hu (Finset.mem_union_right _ h),
    fun h => hv (Finset.mem_union_right _ h)⟩
  have u_out : u ∉ insert v (A ∪ B) := by simp [uv, hu]
  have ueq : insert u A ∪ insert v B = insert u (insert v (A ∪ B)) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union]
    tauto
  have veq : insert v A ∪ insert u B = insert u (insert v (A ∪ B)) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union]
    tauto
  have split (x : Fin n) : mass G {x} (A ∪ B) = mass G {x} A + mass G {x} B := by
    simp [mass, Finset.sum_union disj]
  have gap : 0 ≤ mass G {u} {v} := by simp [mass]
  rw [ueq, veq, insert_mass_diag G _ u u_out, insert_mass_diag G _ v hv,
    insert_mass_right G _ _ v hv, split, split, insert_mass_diag G _ u hA.1,
    insert_mass_diag G _ v hB.2, insert_mass_diag G _ v hA.2, insert_mass_diag G _ u hB.1]
  omega

-- Apply the triangle-free edge bound and convert the two estimates to bounds on each part.
private theorem four_edges_le_square {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) : 4 * G.edgeFinset.card ≤ n ^ 2 := by
  have h := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2) ht
  simp only [Fintype.card_fin] at h
  have hsmall := Nat.mod_lt n (by decide : 0 < 2)
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with he | he <;>
    rw [he] at h <;> norm_num at h <;> omega

private theorem sorted_vertices {n : ℕ} (d : Fin n → ℤ) :
    ∃ L : List (Fin n), L.Nodup ∧ L.toFinset = Finset.univ ∧
      L.Pairwise (fun u v => d u ≤ d v) := by
  let base := (Finset.univ : Finset (Fin n)).toList
  let cmp (u v : Fin n) : Bool := decide (d u ≤ d v)
  have perm := List.mergeSort_perm base cmp
  refine ⟨base.mergeSort cmp, perm.nodup_iff.mpr (Finset.nodup_toList _), ?_, ?_⟩
  · rw [List.toFinset_eq_of_perm _ _ perm, Finset.toList_toFinset]
  · have transitive : ∀ u v w, cmp u v → cmp v w → cmp u w := by
      simp only [cmp, decide_eq_true_eq]
      exact fun _ _ _ => le_trans
    have total : ∀ u v, cmp u v || cmp v u := by
      simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
      exact fun u v => le_total _ _
    simpa only [cmp, decide_eq_true_eq] using List.pairwise_mergeSort transitive total base

theorem OMA.solution : OMA.R_arxiv_2611_07082_R1.H1 := by
  classical
  intro ε hε
  refine ⟨1000, ?_⟩
  intro n hn G _ _ _ ht
  let d (i : Fin n) : ℤ := G.degree i
  let cost (A : Finset (Fin n)) : ℤ := mass G A A
  have bounds (i : Fin n) : 0 ≤ d i ∧ d i ≤ n := by
    have hd : G.degree i < n := by simpa using G.degree_lt_card_verts i
    dsimp [d]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast hd.le⟩
  obtain ⟨L, hnL, hL, hsL⟩ := sorted_vertices d
  obtain ⟨A, B, disj, covers, cardA, cardB, internal, degree⟩ :=
    graphPairPartition d cost n (Int.natCast_nonneg n) bounds
      (by simp [graphPairGood, cost, mass])
      (by
        intro u
        have z : mass G {u} {u} = 0 := by simp only [mass, Finset.sum_singleton]; simp
        simp [graphPairGood, cost, z, show mass G ∅ ∅ = 0 by simp [mass]])
      (fun A B u v => extend_pair G A B u v) L hnL hsL
  rw [hL] at covers
  have comp : Aᶜ = B := by
    ext x
    rw [Finset.mem_compl]
    have hmem : x ∈ A ∪ B := covers ▸ Finset.mem_univ x
    have hab : x ∈ A → x ∈ B → False := fun h₁ h₂ => Finset.disjoint_left.mp disj h₁ h₂
    have hor := Finset.mem_union.mp hmem
    tauto
  refine ⟨A, ?_⟩
  rw [comp]
  refine ⟨cardA, cardB, ?_⟩
  change 2 * (mass G A A + mass G B B) ≤ mass G (A ∪ B) (A ∪ B) at internal
  rw [covers, mass_diag, mass_diag, mass_diag, edgesIn_univ] at internal
  change |(∑ i ∈ A, (G.degree i : ℤ)) - (∑ i ∈ B, (G.degree i : ℤ))| ≤ _ at degree
  rw [← mass_degree, ← mass_degree] at degree
  have split (U : Finset (Fin n)) :
      mass G U Finset.univ = mass G U A + mass G U B := by
    rw [← covers, mass_symm G U (A ∪ B), mass_union G A B U disj,
      mass_symm G A U, mass_symm G B U]
  rw [split A, split B, mass_symm G B A, mass_diag, mass_diag] at degree
  have both := abs_le.mp degree
  have size := four_edges_le_square G ht
  have sch : 4 * (G.edgeFinset.card : ℤ) ≤ (n : ℤ)^2 := by exact_mod_cast size
  have each : 16 * (edgesIn G A : ℤ) ≤ (n : ℤ)^2 + 8 * n ∧
      16 * (edgesIn G B : ℤ) ≤ (n : ℤ)^2 + 8 * n := by constructor <;> omega
  have bound (m : ℕ) (h : 16 * (m : ℤ) ≤ (n : ℤ)^2 + 8 * n) :
      (m : ℝ) ≤ (425 / 6498 + ε) * (n : ℝ)^2 := by
    have hm : 16 * (m : ℝ) ≤ (n : ℝ)^2 + 8 * n := by exact_mod_cast h
    have hlarge : (1000 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hlarge) (Nat.cast_nonneg (α := ℝ) n),
      mul_nonneg hε.le (sq_nonneg (n : ℝ))]
  exact ⟨bound _ each.1, bound _ each.2⟩
