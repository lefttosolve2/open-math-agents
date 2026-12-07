import OMAReductions.R_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube_R1

-- Step opg-extremal-4-neighbour-bootstrap-percolation-in-the-hypercube.R1.H2: hypothesis H2 of reduction opg-extremal-4-neighbour-bootstrap-percolation-in-the-hypercube.R1
-- Credit: @Deathtr0yer
-- H2 := ∀ d : ℕ, 4 ≤ d → Even d →     m (hypercube d) 4 ≤ (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1
-- Uses Noel's r-meta bootstrap lifting (arXiv:2604.15534 Lemma 2.2) with ell_0^6, S_4^6, ell_0^4,
-- ell_0^12, and an optimal 4-meta Q_8 certificate ell_0^8 (counts 1, 6, 14, 14), verified by
-- bit-parallel Nat bitmask simulation.

namespace BootstrapH2Proof

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube

/-! ### Part 1: Bootstrap closure and hypercube flips -/

private def bClosure {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) (A : Set V) : Set V :=
  ⋃ n : ℕ, infectIter G r A n

private lemma infectIter_succ_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) (r : ℕ) (A : Set V) (n : ℕ) :
    infectIter G r A (n + 1) = infectStep G r (infectIter G r A n) := rfl

private lemma infectIter_mono {V : Type*} [Fintype V]
    (G : SimpleGraph V) (r : ℕ) (A : Set V) {a b : ℕ} (h : a ≤ b) :
    infectIter G r A a ⊆ infectIter G r A b := by
  induction h with
  | refl => exact Set.Subset.rfl
  | @step m _ ih =>
    intro _ hx
    exact Or.inl (ih hx)

private lemma subset_bClosure {V : Type*} [Fintype V]
    (G : SimpleGraph V) (r : ℕ) (A : Set V) : A ⊆ bClosure G r A :=
  fun _ hx => Set.mem_iUnion.mpr ⟨0, hx⟩

private lemma percolates_of_bClosure_univ {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r : ℕ} {A : Set V}
    (h : ∀ v : V, v ∈ bClosure G r A) : Percolates G r A :=
  fun v => Set.mem_iUnion.mp (h v)

private lemma mem_bClosure_of_finset_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} {A : Set V} {v : V}
    (S : Finset V) (hcard : r ≤ S.card)
    (hS : ∀ u ∈ S, G.Adj v u ∧ u ∈ bClosure G r A) :
    v ∈ bClosure G r A := by
  classical
  have hex : ∀ u ∈ S, ∃ n : ℕ, u ∈ infectIter G r A n :=
    fun u hu => Set.mem_iUnion.mp (hS u hu).2
  let f : V → ℕ := fun u => if hu : u ∈ S then (hex u hu).choose else 0
  let N : ℕ := S.sup f
  have hsub : (S : Set V) ⊆ G.neighborSet v ∩ infectIter G r A N := by
    intro u hu
    have hu' : u ∈ S := hu
    refine ⟨(hS u hu').1, ?_⟩
    have hle : f u ≤ N := Finset.le_sup (f := f) hu'
    have hmem : u ∈ infectIter G r A (f u) := by
      dsimp [f]
      rw [dif_pos hu']
      exact (hex u hu').choose_spec
    exact infectIter_mono G r A hle hmem
  have hncard : r ≤ (G.neighborSet v ∩ infectIter G r A N).ncard := by
    calc r ≤ S.card := hcard
      _ = (S : Set V).ncard := (Set.ncard_coe_finset S).symm
      _ ≤ (G.neighborSet v ∩ infectIter G r A N).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
  exact Set.mem_iUnion.mpr ⟨N + 1, Or.inr hncard⟩

private def flipBit {d : ℕ} (v : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  Function.update v i (!v i)

private lemma flipBit_self {d : ℕ} (v : Fin d → Bool) (i : Fin d) :
    flipBit v i i = !v i := by
  simp [flipBit]

private lemma flipBit_ne {d : ℕ} (v : Fin d → Bool) {i j : Fin d} (h : j ≠ i) :
    flipBit v i j = v j := by
  simp [flipBit, h]

private lemma flipBit_involutive {d : ℕ} (v : Fin d → Bool) (i : Fin d) :
    flipBit (flipBit v i) i = v := by
  funext j
  by_cases h : j = i
  · subst h; simp [flipBit]
  · simp [flipBit, h]

private lemma flipBit_injective {d : ℕ} (v : Fin d → Bool) :
    Function.Injective (flipBit v) := by
  intro i j hij
  by_contra hne
  have := congrFun hij i
  rw [flipBit_self, flipBit_ne v hne] at this
  cases hvi : v i <;> simp [hvi] at this

private lemma hypercube_adj_flipBit {d : ℕ} (v : Fin d → Bool) (i : Fin d) :
    (hypercube d).Adj v (flipBit v i) := by
  rw [hypercube, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨i, ?_, ?_⟩⟩
  · intro heq
    have := congrFun heq i
    rw [flipBit_self] at this
    cases hvi : v i <;> simp [hvi] at this
  · rw [flipBit_self]; cases v i <;> simp
  · intro j hj; exact (flipBit_ne v hj).symm

private lemma eq_flipBit_of_hypercube_adj {d : ℕ} {u v : Fin d → Bool}
    (h : (hypercube d).Adj u v) : ∃ i : Fin d, v = flipBit u i := by
  rw [hypercube, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨i, hne, hrest⟩ | ⟨i, hne, hrest⟩
  · refine ⟨i, ?_⟩
    funext j
    by_cases hj : j = i
    · subst hj
      rw [flipBit_self]
      cases hu : u j <;> cases hv : v j <;> simp_all
    · rw [flipBit_ne u hj]
      exact (hrest j hj).symm
  · refine ⟨i, ?_⟩
    funext j
    by_cases hj : j = i
    · subst hj
      rw [flipBit_self]
      cases hu : u j <;> cases hv : v j <;> simp_all
    · rw [flipBit_ne u hj]
      exact hrest j hj

private lemma mem_bClosure_of_flip_finset {d r : ℕ} {A : Set (Fin d → Bool)} {v : Fin d → Bool}
    (I : Finset (Fin d)) (hcard : r ≤ I.card)
    (hI : ∀ i ∈ I, flipBit v i ∈ bClosure (hypercube d) r A) :
    v ∈ bClosure (hypercube d) r A := by
  classical
  refine mem_bClosure_of_finset_neighbors (I.image (flipBit v)) ?_ ?_
  · rwa [Finset.card_image_of_injective I (flipBit_injective v)]
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
    exact ⟨hypercube_adj_flipBit v i, hI i hi⟩

private lemma m_le_of_percolates {d r k : ℕ} {A : Set (Fin d → Bool)}
    (hP : Percolates (hypercube d) r A) (hcard : A.ncard ≤ k) :
    m (hypercube d) r ≤ k :=
  le_trans (Nat.sInf_le ⟨A, rfl, hP⟩) hcard

private lemma percolates_univ (d r : ℕ) : Percolates (hypercube d) r Set.univ :=
  fun _ => ⟨0, trivial⟩

private lemma percolates_zero_empty (d : ℕ) : Percolates (hypercube d) 0 (∅ : Set (Fin d → Bool)) :=
  fun _ => ⟨1, Or.inr (Nat.zero_le _)⟩

/-! ### Part 2: Product decomposition and fiber lifting (Completion & Promotion) -/

private def joinVec {n k : ℕ} (x : Fin n → Bool) (y : Fin k → Bool) : Fin (n + k) → Bool :=
  Fin.append x y

private def leftVec {n k : ℕ} (z : Fin (n + k) → Bool) : Fin n → Bool :=
  fun i => z (Fin.castAdd k i)

private def rightVec {n k : ℕ} (z : Fin (n + k) → Bool) : Fin k → Bool :=
  fun j => z (Fin.natAdd n j)

private lemma joinVec_castAdd {n k : ℕ} (x : Fin n → Bool) (y : Fin k → Bool) (i : Fin n) :
    joinVec x y (Fin.castAdd k i) = x i := by
  simp [joinVec, Fin.append_left]

private lemma joinVec_natAdd {n k : ℕ} (x : Fin n → Bool) (y : Fin k → Bool) (j : Fin k) :
    joinVec x y (Fin.natAdd n j) = y j := by
  simp [joinVec, Fin.append_right]

private lemma joinVec_left_right {n k : ℕ} (z : Fin (n + k) → Bool) :
    joinVec (leftVec z) (rightVec z) = z := by
  funext c
  refine Fin.addCases ?_ ?_ c
  · intro i; rw [joinVec_castAdd]; rfl
  · intro j; rw [joinVec_natAdd]; rfl

private lemma joinVec_injective {n k : ℕ} (y : Fin k → Bool) :
    Function.Injective (fun x : Fin n → Bool => joinVec x y) := by
  intro x₁ x₂ h
  funext i
  have := congrFun h (Fin.castAdd k i)
  simpa [joinVec_castAdd] using this

private lemma flipBit_joinVec_left {n k : ℕ} (x : Fin n → Bool) (y : Fin k → Bool) (i : Fin n) :
    flipBit (joinVec x y) (Fin.castAdd k i) = joinVec (flipBit x i) y := by
  funext c
  refine Fin.addCases ?_ ?_ c
  · intro a
    by_cases ha : a = i
    · subst ha; simp [flipBit, joinVec_castAdd]
    · have hne : Fin.castAdd k a ≠ Fin.castAdd k i := fun h => ha (Fin.castAdd_injective n k h)
      simp [flipBit, hne, ha, joinVec_castAdd]
  · intro b
    have hne : Fin.natAdd n b ≠ Fin.castAdd k i := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv; omega
    simp [flipBit, hne, joinVec_natAdd]

private lemma flipBit_joinVec_right {n k : ℕ} (x : Fin n → Bool) (y : Fin k → Bool) (j : Fin k) :
    flipBit (joinVec x y) (Fin.natAdd n j) = joinVec x (flipBit y j) := by
  funext c
  refine Fin.addCases ?_ ?_ c
  · intro a
    have hne : Fin.castAdd k a ≠ Fin.natAdd n j := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv; omega
    simp [flipBit, hne, joinVec_castAdd]
  · intro b
    by_cases hb : b = j
    · subst hb; simp [flipBit, joinVec_natAdd]
    · have hne : Fin.natAdd n b ≠ Fin.natAdd n j := fun h => hb (Fin.natAdd_injective k n h)
      simp [flipBit, hne, hb, joinVec_natAdd]

/-- Rule 1 (Completion): If `B` `i`-percolates `Q_n`, `B × {y}` is in the `r`-closure of `A`,
and `y` has at least `r - i` full-fiber neighbors in `Q_k`, then the entire fiber `Q_n × {y}`
is in the `r`-closure of `A`. -/
private lemma fiber_complete {n k r i : ℕ} (hir : i ≤ r)
    {B : Set (Fin n → Bool)} (hPerc : Percolates (hypercube n) i B)
    {A : Set (Fin (n + k) → Bool)} {y : Fin k → Bool}
    (hB : ∀ x ∈ B, joinVec x y ∈ bClosure (hypercube (n + k)) r A)
    (J : Finset (Fin k)) (hJcard : r - i ≤ J.card)
    (hJ : ∀ j ∈ J, ∀ x : Fin n → Bool, joinVec x (flipBit y j) ∈ bClosure (hypercube (n + k)) r A) :
    ∀ x : Fin n → Bool, joinVec x y ∈ bClosure (hypercube (n + k)) r A := by
  classical
  have hstep : ∀ t : ℕ, ∀ x ∈ infectIter (hypercube n) i B t,
      joinVec x y ∈ bClosure (hypercube (n + k)) r A := by
    intro t
    induction t with
    | zero => exact hB
    | succ t ih =>
      intro x hx
      rcases hx with hx0 | hxn
      · exact ih x hx0
      · let I : Finset (Fin n) := Finset.univ.filter fun a => flipBit x a ∈ infectIter (hypercube n) i B t
        have hIsub : (hypercube n).neighborSet x ∩ infectIter (hypercube n) i B t ⊆
            (I.image (flipBit x) : Set (Fin n → Bool)) := by
          intro u hu
          rcases eq_flipBit_of_hypercube_adj hu.1 with ⟨a, rfl⟩
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩, rfl⟩)
        have hIcard : i ≤ I.card := by
          calc i ≤ ((hypercube n).neighborSet x ∩ infectIter (hypercube n) i B t).ncard := hxn
            _ ≤ (I.image (flipBit x) : Set (Fin n → Bool)).ncard :=
              Set.ncard_le_ncard hIsub (Set.toFinite _)
            _ = (I.image (flipBit x)).card := Set.ncard_coe_finset _
            _ = I.card := Finset.card_image_of_injective I (flipBit_injective x)
        let fL : Fin n ↪ Fin (n + k) := ⟨Fin.castAdd k, Fin.castAdd_injective n k⟩
        let fR : Fin k ↪ Fin (n + k) := ⟨Fin.natAdd n, Fin.natAdd_injective k n⟩
        have hdisj : Disjoint (I.map fL) (J.map fR) := by
          rw [Finset.disjoint_left]
          intro c hcL hcR
          rcases Finset.mem_map.mp hcL with ⟨a, _, rfl⟩
          rcases Finset.mem_map.mp hcR with ⟨b, _, hEq⟩
          have hv := congrArg Fin.val hEq
          simp [fL, fR] at hv; omega
        refine mem_bClosure_of_flip_finset (I.map fL ∪ J.map fR) ?_ ?_
        · rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
          omega
        · intro c hc
          rcases Finset.mem_union.mp hc with hcL | hcR
          · rcases Finset.mem_map.mp hcL with ⟨a, ha, rfl⟩
            rw [show fL a = Fin.castAdd k a from rfl, flipBit_joinVec_left]
            exact ih _ (Finset.mem_filter.mp ha).2
          · rcases Finset.mem_map.mp hcR with ⟨b, hb, rfl⟩
            rw [show fR b = Fin.natAdd n b from rfl, flipBit_joinVec_right]
            exact hJ b hb x
  intro x
  rcases hPerc x with ⟨t, ht⟩
  exact hstep t x ht

/-- Rule 2 (Promotion): If `y` has at least `r` neighbors `y'` whose fibers already contain `B`,
then the fiber of `y` also contains `B` in the `r`-closure. -/
private lemma fiber_promote {n k r : ℕ}
    {B : Set (Fin n → Bool)} {A : Set (Fin (n + k) → Bool)} {y : Fin k → Bool}
    (J : Finset (Fin k)) (hJcard : r ≤ J.card)
    (hJ : ∀ j ∈ J, ∀ x ∈ B, joinVec x (flipBit y j) ∈ bClosure (hypercube (n + k)) r A) :
    ∀ x ∈ B, joinVec x y ∈ bClosure (hypercube (n + k)) r A := by
  intro x hx
  let fR : Fin k ↪ Fin (n + k) := ⟨Fin.natAdd n, Fin.natAdd_injective k n⟩
  refine mem_bClosure_of_flip_finset (J.map fR) (by simpa using hJcard) ?_
  intro c hc
  rcases Finset.mem_map.mp hc with ⟨j, hj, rfl⟩
  rw [show fR j = Fin.natAdd n j from rfl, flipBit_joinVec_right]
  exact hJ j hj x hx

/-! ### Part 3: Bit-parallel Nat bitmask engine and soundness -/

private def natToVec (k v : ℕ) : Fin k → Bool :=
  fun j => v.testBit j.val

private def vecToNat : {k : ℕ} → (Fin k → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, y => (if y 0 then 1 else 0) + 2 * vecToNat (fun j => y j.succ)

private lemma vecToNat_lt : ∀ {k : ℕ} (y : Fin k → Bool), vecToNat y < 2 ^ k
  | 0, _ => by simp [vecToNat]
  | k + 1, y => by
    have ih := vecToNat_lt (fun j : Fin k => y j.succ)
    simp only [vecToNat, pow_succ]
    cases y 0 <;> simp <;> omega

private lemma testBit_vecToNat : ∀ {k : ℕ} (y : Fin k → Bool) (j : Fin k),
    (vecToNat y).testBit j.val = y j
  | 0, _, j => Fin.elim0 j
  | k + 1, y, j => by
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.val_zero, vecToNat]
      cases hy : y 0
      · simp [Nat.testBit_zero]
      · simp [Nat.testBit_zero]
    · intro i
      simp only [Fin.val_succ, vecToNat]
      have hdiv : ((if y 0 then 1 else 0) + 2 * vecToNat (fun m : Fin k => y m.succ)) / 2 =
          vecToNat (fun m : Fin k => y m.succ) := by
        cases y 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      rw [Nat.testBit_succ, hdiv]
      exact testBit_vecToNat (fun m : Fin k => y m.succ) i

private lemma natToVec_vecToNat {k : ℕ} (y : Fin k → Bool) :
    natToVec k (vecToNat y) = y := by
  funext j
  exact testBit_vecToNat y j

private lemma natToVec_xor_flip (k v : ℕ) (j : Fin k) :
    natToVec k (v ^^^ (1 <<< j.val)) = flipBit (natToVec k v) j := by
  funext i
  by_cases hij : i = j
  · subst hij
    rw [flipBit_self]
    simp [natToVec, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_zero]
  · rw [flipBit_ne _ hij]
    have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp only [natToVec, Nat.testBit_xor, Nat.testBit_shiftLeft]
    by_cases hlt : j.val ≤ i.val
    · have hpos : i.val - j.val ≠ 0 := by omega
      have h1 : Nat.testBit 1 (i.val - j.val) = false := by
        cases h : i.val - j.val with
        | zero => exact absurd h hpos
        | succ m => simp [Nat.testBit_succ]
      simp [hlt, h1]
    · simp [hlt]

private lemma xor_shiftLeft_lt {k b v : ℕ} (hb : b < k) (hv : v < 2 ^ k) :
    v ^^^ (1 <<< b) < 2 ^ k := by
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.xor_lt_two_pow hv (Nat.pow_lt_pow_right (by omega) hb)

private def repeatBlock (w x : ℕ) : ℕ → ℕ
  | 0 => x
  | m + 1 =>
    let y := repeatBlock w x m
    y ||| (y <<< (w <<< m))

private lemma testBit_repeatBlock (w x : ℕ) (_hw : 0 < w)
    (hx : ∀ i, w ≤ i → x.testBit i = false) :
    ∀ m i, (repeatBlock w x m).testBit i = (decide (i < w * 2 ^ m) && x.testBit (i % w)) := by
  intro m
  induction m with
  | zero =>
    intro i
    simp only [repeatBlock, pow_zero, mul_one]
    by_cases hi : i < w
    · simp [hi, Nat.mod_eq_of_lt hi]
    · simp [hi, hx i (le_of_not_gt hi)]
  | succ m ih =>
    intro i
    simp only [repeatBlock, Nat.testBit_or, Nat.testBit_shiftLeft]
    simp only [Nat.shiftLeft_eq]
    rw [ih i]
    by_cases hlt : i < w * 2 ^ m
    · have hlt2 : i < w * 2 ^ (m + 1) := by
        calc i < w * 2 ^ m := hlt
          _ ≤ w * 2 ^ (m + 1) := Nat.mul_le_mul_left w (Nat.pow_le_pow_right (by omega) (Nat.le_succ m))
      have hge : ¬ (w * 2 ^ m ≤ i) := not_le.mpr hlt
      simp [hlt, hlt2, hge]
    · have hge : w * 2 ^ m ≤ i := le_of_not_gt hlt
      rw [ih (i - w * 2 ^ m)]
      have hmod : (i - w * 2 ^ m) % w = i % w := by
        have h1 : i = (i - w * 2 ^ m) + w * 2 ^ m := (Nat.sub_add_cancel hge).symm
        conv_rhs => rw [h1]
        rw [Nat.add_mul_mod_self_left]
      have hiff : i - w * 2 ^ m < w * 2 ^ m ↔ i < w * 2 ^ (m + 1) := by
        rw [pow_succ, ← mul_assoc, mul_two]
        omega
      simp [hlt, hge, hmod, hiff]

private def mask0 (k b : ℕ) : ℕ :=
  let sh := 1 <<< b
  repeatBlock (sh <<< 1) ((1 <<< sh) - 1) (k - b - 1)

private lemma testBit_pow_two_sub_one (n i : ℕ) :
    (2 ^ n - 1).testBit i = decide (i < n) := by
  rw [Nat.testBit_two_pow_sub_one]

private lemma testBit_mask0 {k b v : ℕ} (hb : b < k) :
    (mask0 k b).testBit v = (decide (v < 2 ^ k) && !v.testBit b) := by
  unfold mask0
  simp only [Nat.shiftLeft_eq, one_mul, pow_one]
  have hw : 0 < 2 ^ b * 2 := by positivity
  have hx : ∀ i, 2 ^ b * 2 ≤ i → (2 ^ (2 ^ b) - 1).testBit i = false := by
    intro i hi
    rw [testBit_pow_two_sub_one]
    simp; omega
  rw [testBit_repeatBlock (2 ^ b * 2) (2 ^ (2 ^ b) - 1) hw hx (k - b - 1) v]
  have hmul : 2 ^ b * 2 * 2 ^ (k - b - 1) = 2 ^ k := by
    rw [← pow_succ, ← pow_add]
    congr 1; omega
  rw [hmul, testBit_pow_two_sub_one]
  congr 1
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 0 < 2 ^ b := by positivity
  have hmod_iff : v % (2 ^ b * 2) < 2 ^ b ↔ (v / 2 ^ b) % 2 ≠ 1 := by
    have hdiv := Nat.div_add_mod v (2 ^ b)
    have hdiv2 := Nat.div_add_mod (v / 2 ^ b) 2
    have hlt1 : v % 2 ^ b < 2 ^ b := Nat.mod_lt v hpow
    have hlt2 : (v / 2 ^ b) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hrem : v % (2 ^ b * 2) = 2 ^ b * ((v / 2 ^ b) % 2) + v % 2 ^ b := by
      have hdecomp : v = (2 ^ b * 2) * (v / 2 ^ b / 2) + (2 ^ b * ((v / 2 ^ b) % 2) + v % 2 ^ b) := by
        have h1 : 2 ^ b * (v / 2 ^ b) + v % 2 ^ b = v := hdiv
        have h2 : 2 * (v / 2 ^ b / 2) + (v / 2 ^ b) % 2 = v / 2 ^ b := hdiv2
        calc v = 2 ^ b * (v / 2 ^ b) + v % 2 ^ b := h1.symm
          _ = 2 ^ b * (2 * (v / 2 ^ b / 2) + (v / 2 ^ b) % 2) + v % 2 ^ b := by rw [h2]
          _ = (2 ^ b * 2) * (v / 2 ^ b / 2) + (2 ^ b * ((v / 2 ^ b) % 2) + v % 2 ^ b) := by ring
      have hlt3 : 2 ^ b * ((v / 2 ^ b) % 2) + v % 2 ^ b < 2 ^ b * 2 := by
        have : (v / 2 ^ b) % 2 ≤ 1 := by omega
        nlinarith
      conv_lhs => rw [hdecomp]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt3]
    rw [hrem]
    constructor
    · intro h h1; rw [h1] at h; omega
    · intro hne
      have h0 : (v / 2 ^ b) % 2 = 0 := by omega
      rw [h0]; simp [hlt1]
  cases h : decide ((v / 2 ^ b) % 2 = 1)
  · simp only [Bool.not_false, decide_eq_true_eq]
    have : (v / 2 ^ b) % 2 ≠ 1 := by simpa using h
    exact hmod_iff.mpr this
  · simp only [Bool.not_true, decide_eq_false_iff_not]
    have : (v / 2 ^ b) % 2 = 1 := by simpa using h
    exact fun hlt => (hmod_iff.mp hlt) this

private def flipMask (k b M : ℕ) : ℕ :=
  let m0 := mask0 k b
  let sh := 1 <<< b
  ((M &&& m0) <<< sh) ||| ((M &&& (m0 <<< sh)) >>> sh)

private lemma xor_two_pow_of_testBit_false {v b : ℕ} (hbit : v.testBit b = false) :
    v ^^^ 2 ^ b = v + 2 ^ b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  have hsh_pos : 0 < 2 ^ b := by positivity
  have hi_pos : 0 < 2 ^ i := by positivity
  have hmod_b : (v / 2 ^ b) % 2 = 0 := by
    have htb : v.testBit b = decide ((v / 2 ^ b) % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    rw [hbit] at htb
    have hne : (v / 2 ^ b) % 2 ≠ 1 := by simpa using htb.symm
    omega
  rcases lt_trichotomy i b with hlt | rfl | hgt
  · have hne : b ≠ i := by omega
    simp only [hne, decide_false, Bool.xor_false]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ b = 2 ^ i * 2 ^ (b - i) := by rw [← pow_add]; congr 1; omega
    have hdiv : (v + 2 ^ b) / 2 ^ i = v / 2 ^ i + 2 ^ (b - i) := by
      rw [hpow, Nat.add_mul_div_left _ _ hi_pos]
    have heven : 2 ^ (b - i) % 2 = 0 := by
      have h1 : b - i = (b - i - 1) + 1 := by omega
      rw [h1, pow_succ]; omega
    have hmod_eq : (v / 2 ^ i + 2 ^ (b - i)) % 2 = (v / 2 ^ i) % 2 := by
      rw [Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
    rw [hdiv, hmod_eq]
  · simp only [decide_true, hbit, Bool.false_xor]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ hsh_pos]
    simp; omega
  · have hne : b ≠ i := by omega
    simp only [hne, decide_false, Bool.xor_false]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv_eq : (v + 2 ^ b) / 2 ^ i = v / 2 ^ i := by
      have hlt_rem : v % 2 ^ i + 2 ^ b < 2 ^ i := by
        have hpow_i : 2 ^ i = 2 ^ (b + 1) * 2 ^ (i - (b + 1)) := by rw [← pow_add]; congr 1; omega
        have hpow_b1 : 2 ^ (b + 1) = 2 ^ b * 2 := by rw [pow_succ]
        have hrem_b1 : v % 2 ^ (b + 1) < 2 ^ b := by
          have h1 := Nat.div_add_mod v (2 ^ b)
          have h2 := Nat.div_add_mod (v / 2 ^ b) 2
          have hlt1 : v % 2 ^ b < 2 ^ b := Nat.mod_lt v hsh_pos
          have hdecomp : v = 2 ^ (b + 1) * (v / 2 ^ b / 2) + v % 2 ^ b := by
            have hq : v / 2 ^ b = 2 * (v / 2 ^ b / 2) := by omega
            calc v = 2 ^ b * (v / 2 ^ b) + v % 2 ^ b := h1.symm
              _ = 2 ^ b * (2 * (v / 2 ^ b / 2)) + v % 2 ^ b := congrArg (fun t => 2 ^ b * t + v % 2 ^ b) hq
              _ = 2 ^ (b + 1) * (v / 2 ^ b / 2) + v % 2 ^ b := by rw [hpow_b1]; ring
          conv_lhs => rw [hdecomp]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [hpow_b1]; omega)]
          exact hlt1
        have hmod_mod : (v % 2 ^ i) % 2 ^ (b + 1) = v % 2 ^ (b + 1) := by
          rw [hpow_i, Nat.mod_mul_right_mod]
        have hdiv_lt : (v % 2 ^ i) / 2 ^ (b + 1) < 2 ^ (i - (b + 1)) := by
          have hlti : v % 2 ^ i < 2 ^ (b + 1) * 2 ^ (i - (b + 1)) := by
            rw [← hpow_i]; exact Nat.mod_lt v hi_pos
          exact Nat.div_lt_of_lt_mul hlti
        have hdecomp_r := Nat.div_add_mod (v % 2 ^ i) (2 ^ (b + 1))
        rw [hmod_mod] at hdecomp_r
        have hle_q : (v % 2 ^ i) / 2 ^ (b + 1) + 1 ≤ 2 ^ (i - (b + 1)) := hdiv_lt
        have hmul_le : 2 ^ (b + 1) * ((v % 2 ^ i) / 2 ^ (b + 1) + 1) ≤ 2 ^ i :=
          calc 2 ^ (b + 1) * ((v % 2 ^ i) / 2 ^ (b + 1) + 1)
              ≤ 2 ^ (b + 1) * 2 ^ (i - (b + 1)) := Nat.mul_le_mul_left _ hle_q
            _ = 2 ^ i := hpow_i.symm
        nlinarith
      have hdecomp := Nat.div_add_mod v (2 ^ i)
      have hv_add : v + 2 ^ b = 2 ^ i * (v / 2 ^ i) + (v % 2 ^ i + 2 ^ b) := by omega
      rw [hv_add, Nat.mul_add_div hi_pos, Nat.div_eq_of_lt hlt_rem, Nat.add_zero]
    rw [hdiv_eq]

private lemma testBit_sub_two_pow {v b : ℕ} (hge : 2 ^ b ≤ v) :
    (v - 2 ^ b).testBit b = !v.testBit b := by
  have hsh_pos : 0 < 2 ^ b := by positivity
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hdivsub : (v - 2 ^ b) / 2 ^ b = v / 2 ^ b - 1 := by
    have hadd : (v - 2 ^ b) + 2 ^ b = v := Nat.sub_add_cancel hge
    have hdivadd : ((v - 2 ^ b) + 2 ^ b) / 2 ^ b = (v - 2 ^ b) / 2 ^ b + 1 := by
      rw [Nat.add_div_right _ hsh_pos]
    rw [hadd] at hdivadd
    rw [hdivadd, Nat.add_sub_cancel]
  have hdivpos : 1 ≤ v / 2 ^ b := (Nat.le_div_iff_mul_le hsh_pos).mpr (by simpa using hge)
  rw [hdivsub]
  have hmod2 : (v / 2 ^ b) % 2 = 0 ∨ (v / 2 ^ b) % 2 = 1 := by omega
  rcases hmod2 with h0 | h1
  · have : (v / 2 ^ b - 1) % 2 = 1 := by omega
    simp [h0, this]
  · have : (v / 2 ^ b - 1) % 2 = 0 := by omega
    simp [h1, this]

private lemma testBit_flipMask {k b M v : ℕ} (hb : b < k) (hv : v < 2 ^ k) :
    (flipMask k b M).testBit v = M.testBit (v ^^^ (1 <<< b)) := by
  unfold flipMask
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_and]
  simp only [Nat.shiftLeft_eq, one_mul]
  have hge_add : decide (2 ^ b + v ≥ 2 ^ b) = true := decide_eq_true (Nat.le_add_right _ _)
  have hsub_add : 2 ^ b + v - 2 ^ b = v := Nat.add_sub_cancel_left _ _
  rw [hge_add, Bool.true_and, hsub_add]
  by_cases hbit : v.testBit b = true
  · have hge : 2 ^ b ≤ v := by
      by_contra hlt
      have := Nat.testBit_lt_two_pow (lt_of_not_ge hlt)
      rw [hbit] at this; exact Bool.noConfusion this
    have hvsub_bit : (v - 2 ^ b).testBit b = false := by
      rw [testBit_sub_two_pow hge, hbit]; rfl
    have hxor_sub : (v - 2 ^ b) ^^^ 2 ^ b = v := by
      rw [xor_two_pow_of_testBit_false hvsub_bit, Nat.sub_add_cancel hge]
    have hxor : v ^^^ 2 ^ b = v - 2 ^ b := by
      calc v ^^^ 2 ^ b = ((v - 2 ^ b) ^^^ 2 ^ b) ^^^ 2 ^ b := by rw [hxor_sub]
        _ = (v - 2 ^ b) ^^^ (2 ^ b ^^^ 2 ^ b) := Nat.xor_assoc _ _ _
        _ = (v - 2 ^ b) ^^^ 0 := by rw [Nat.xor_self]
        _ = v - 2 ^ b := Nat.xor_zero _
    have hvsub_lt : v - 2 ^ b < 2 ^ k := lt_of_le_of_lt (Nat.sub_le _ _) hv
    rw [hxor, testBit_mask0 hb, testBit_mask0 hb]
    simp [hge, hv, hbit, hvsub_lt, hvsub_bit]
  · have hbitF : v.testBit b = false := Bool.eq_false_iff.mpr hbit
    have hxor : v ^^^ 2 ^ b = v + 2 ^ b := xor_two_pow_of_testBit_false hbitF
    have hleft : (decide (v ≥ 2 ^ b) && (M.testBit (v - 2 ^ b) && (mask0 k b).testBit (v - 2 ^ b))) = false := by
      by_cases hge : 2 ^ b ≤ v
      · rw [testBit_mask0 hb, testBit_sub_two_pow hge, hbitF]
        simp
      · have hnot : decide (v ≥ 2 ^ b) = false := decide_eq_false hge
        simp [hnot]
    rw [hxor, Nat.add_comm v (2 ^ b), hleft, Bool.false_or, testBit_mask0 hb]
    simp [hv, hbitF]

private def tally4Loop (k : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ × ℕ × ℕ)
  | 0, _, c1, c2, c3, c4 => (c1, c2, c3, c4)
  | b + 1, M, c1, c2, c3, c4 =>
    let x := flipMask k b M
    tally4Loop k b M (c1 ||| x) (c2 ||| (c1 &&& x)) (c3 ||| (c2 &&& x)) (c4 ||| (c3 &&& x))

private def tally4 (k M : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  tally4Loop k k M 0 0 0 0

private def nbFinset (M v m : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun b => M.testBit (v ^^^ (1 <<< b)) = true)

private lemma tally4Loop_sound (k M v : ℕ) (hv : v < 2 ^ k) :
    ∀ (m : ℕ) (_hm : m ≤ k) (c1 c2 c3 c4 : ℕ) (a : ℕ),
      (c1.testBit v = true → 1 ≤ a) →
      (c2.testBit v = true → 2 ≤ a) →
      (c3.testBit v = true → 3 ≤ a) →
      (c4.testBit v = true → 4 ≤ a) →
      let res := tally4Loop k m M c1 c2 c3 c4
      let tot := a + (nbFinset M v m).card
      (res.1.testBit v = true → 1 ≤ tot) ∧
      (res.2.1.testBit v = true → 2 ≤ tot) ∧
      (res.2.2.1.testBit v = true → 3 ≤ tot) ∧
      (res.2.2.2.testBit v = true → 4 ≤ tot) := by
  intro m
  induction m with
  | zero =>
    intro _ c1 c2 c3 c4 a h1 h2 h3 h4
    simp only [tally4Loop, nbFinset, Finset.range_zero, Finset.filter_empty, Finset.card_empty,
      Nat.add_zero]
    exact ⟨h1, h2, h3, h4⟩
  | succ m ih =>
    intro hm c1 c2 c3 c4 a h1 h2 h3 h4
    have hmk : m < k := by omega
    have hbit : (flipMask k m M).testBit v = M.testBit (v ^^^ (1 <<< m)) :=
      testBit_flipMask hmk hv
    have hrange : (nbFinset M v (m + 1)).card =
        (nbFinset M v m).card + if M.testBit (v ^^^ (1 <<< m)) = true then 1 else 0 := by
      simp only [nbFinset, Finset.range_add_one, Finset.filter_insert]
      have hnotmem : m ∉ (Finset.range m).filter (fun b => M.testBit (v ^^^ (1 <<< b)) = true) := by
        simp [Finset.mem_filter, Finset.mem_range]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem hnotmem]
      · simp
    let inc := if M.testBit (v ^^^ (1 <<< m)) = true then 1 else 0
    have hstep := ih (by omega)
      (c1 ||| flipMask k m M)
      (c2 ||| (c1 &&& flipMask k m M))
      (c3 ||| (c2 &&& flipMask k m M))
      (c4 ||| (c3 &&& flipMask k m M))
      (a + inc)
      (by
        simp only [Nat.testBit_or, hbit, Bool.or_eq_true]
        rintro (hc | hx)
        · have := h1 hc; omega
        · simp [inc, hx])
      (by
        simp only [Nat.testBit_or, Nat.testBit_and, hbit, Bool.or_eq_true, Bool.and_eq_true]
        rintro (hc | ⟨hc1, hx⟩)
        · have := h2 hc; omega
        · have := h1 hc1; simp [inc, hx]; omega)
      (by
        simp only [Nat.testBit_or, Nat.testBit_and, hbit, Bool.or_eq_true, Bool.and_eq_true]
        rintro (hc | ⟨hc2, hx⟩)
        · have := h3 hc; omega
        · have := h2 hc2; simp [inc, hx]; omega)
      (by
        simp only [Nat.testBit_or, Nat.testBit_and, hbit, Bool.or_eq_true, Bool.and_eq_true]
        rintro (hc | ⟨hc3, hx⟩)
        · have := h4 hc; omega
        · have := h3 hc3; simp [inc, hx]; omega)
    have htot : a + inc + (nbFinset M v m).card = a + (nbFinset M v (m + 1)).card := by
      rw [hrange]; dsimp [inc]; omega
    simpa only [tally4Loop, htot] using hstep

private lemma nbFinset_card_eq_fin {k M v : ℕ} :
    (nbFinset M v k).card =
      (Finset.univ.filter (fun j : Fin k => M.testBit (v ^^^ (1 <<< j.val)) = true)).card := by
  let e : Fin k ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hmap : (Finset.univ.filter (fun j : Fin k => M.testBit (v ^^^ (1 <<< j.val)) = true)).map e =
      nbFinset M v k := by
    ext b
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, nbFinset,
      Finset.mem_range, e, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j.isLt, hj⟩
    · rintro ⟨hb, hM⟩; exact ⟨⟨b, hb⟩, hM, rfl⟩
  rw [← hmap, Finset.card_map]

private lemma tally4_finset {k M v : ℕ} (hv : v < 2 ^ k) :
    let J := Finset.univ.filter (fun j : Fin k => M.testBit (v ^^^ (1 <<< j.val)) = true)
    ((tally4 k M).1.testBit v = true → 1 ≤ J.card) ∧
    ((tally4 k M).2.1.testBit v = true → 2 ≤ J.card) ∧
    ((tally4 k M).2.2.1.testBit v = true → 3 ≤ J.card) ∧
    ((tally4 k M).2.2.2.testBit v = true → 4 ≤ J.card) := by
  have h := tally4Loop_sound k M v hv k le_rfl 0 0 0 0 0
    (by simp) (by simp) (by simp) (by simp)
  simpa only [tally4, Nat.zero_add, nbFinset_card_eq_fin] using h

private def fullMask (k : ℕ) : ℕ := (1 <<< (1 <<< k)) - 1

private lemma testBit_fullMask {k v : ℕ} (hv : v < 2 ^ k) :
    (fullMask k).testBit v = true := by
  unfold fullMask
  simp only [Nat.shiftLeft_eq, one_mul, testBit_pow_two_sub_one, decide_eq_true_eq]
  exact hv

private def listMask (l : List ℕ) : ℕ :=
  l.foldl (fun acc v => acc ||| (1 <<< v)) 0

private lemma testBit_listMask_aux (l : List ℕ) (acc v : ℕ) :
    (l.foldl (fun a u => a ||| (1 <<< u)) acc).testBit v = true ↔
      acc.testBit v = true ∨ v ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    rw [List.foldl_cons, ih]
    simp only [Nat.testBit_or, Bool.or_eq_true, List.mem_cons,
      Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
    tauto

private lemma testBit_listMask (l : List ℕ) (v : ℕ) :
    (listMask l).testBit v = true ↔ v ∈ l := by
  simpa [listMask] using testBit_listMask_aux l 0 v

/-! ### Part 4: 3-Meta and 4-Meta Bootstrap Lifting Theorems -/

private def meta3Step (k : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (b1, b2, b3) := s
  let (r1, r2, r3, _) := tally4 k b3
  let nb3 := b3 ||| (b2 &&& r1) ||| (b1 &&& r2) ||| r3
  let nb2 := b2 ||| nb3 ||| (tally4 k b2).2.2.1
  let nb1 := b1 ||| nb2 ||| (tally4 k b1).2.2.1
  (nb1, nb2, nb3)

private def runMeta3 (k : ℕ) : ℕ → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ)
  | 0, s => s
  | n + 1, s => runMeta3 k n (meta3Step k s)

private def liftSet3 {n k : ℕ} (S1 S2 S3 : Set (Fin n → Bool))
    (L1 L2 L3 : List ℕ) : Set (Fin (n + k) → Bool) :=
  (⋃ v ∈ L3, (fun x => joinVec x (natToVec k v)) '' S3) ∪
  (⋃ v ∈ L2, (fun x => joinVec x (natToVec k v)) '' S2) ∪
  (⋃ v ∈ L1, (fun x => joinVec x (natToVec k v)) '' S1)

private lemma liftSet3_ncard_le {n k : ℕ} (S1 S2 S3 : Set (Fin n → Bool))
    (L1 L2 L3 : List ℕ) :
    (liftSet3 (k := k) S1 S2 S3 L1 L2 L3).ncard ≤
      L3.length * S3.ncard + L2.length * S2.ncard + L1.length * S1.ncard := by
  have hlist : ∀ (L : List ℕ) (S : Set (Fin n → Bool)),
      (⋃ v ∈ L, (fun x => joinVec x (natToVec k v)) '' S).ncard ≤ L.length * S.ncard := by
    intro L S
    induction L with
    | nil => simp
    | cons hd tl ih =>
      have heq : (⋃ v ∈ (hd :: tl), (fun x => joinVec x (natToVec k v)) '' S) =
          ((fun x => joinVec x (natToVec k hd)) '' S) ∪
            (⋃ v ∈ tl, (fun x => joinVec x (natToVec k v)) '' S) := by
        ext z; simp
      rw [heq, List.length_cons]
      have hu := Set.ncard_union_le
        ((fun x => joinVec x (natToVec k hd)) '' S)
        (⋃ v ∈ tl, (fun x => joinVec x (natToVec k v)) '' S)
      have him := Set.ncard_image_le (f := fun x => joinVec x (natToVec k hd)) (Set.toFinite S)
      have hmul : (tl.length + 1) * S.ncard = S.ncard + tl.length * S.ncard := by ring
      omega
  unfold liftSet3
  calc _ ≤ ((⋃ v ∈ L3, (fun x => joinVec x (natToVec k v)) '' S3) ∪
              (⋃ v ∈ L2, (fun x => joinVec x (natToVec k v)) '' S2)).ncard +
            (⋃ v ∈ L1, (fun x => joinVec x (natToVec k v)) '' S1).ncard := Set.ncard_union_le _ _
    _ ≤ (⋃ v ∈ L3, (fun x => joinVec x (natToVec k v)) '' S3).ncard +
          (⋃ v ∈ L2, (fun x => joinVec x (natToVec k v)) '' S2).ncard +
          (⋃ v ∈ L1, (fun x => joinVec x (natToVec k v)) '' S1).ncard :=
        Nat.add_le_add_right (Set.ncard_union_le _ _) _
    _ ≤ L3.length * S3.ncard + L2.length * S2.ncard + L1.length * S1.ncard := by
        have h3 := hlist L3 S3; have h2 := hlist L2 S2; have h1 := hlist L1 S1; omega

private lemma meta3_percolates {n k steps : ℕ}
    {S1 S2 S3 : Set (Fin n → Bool)}
    (h12 : S1 ⊆ S2)
    (hP1 : Percolates (hypercube n) 1 S1)
    (hP2 : Percolates (hypercube n) 2 S2)
    (hP3 : Percolates (hypercube n) 3 S3)
    (L1 L2 L3 : List ℕ)
    (hcert : (runMeta3 k steps
      (listMask L3 ||| listMask L2 ||| listMask L1,
       listMask L3 ||| listMask L2,
       listMask L3)).2.2 = fullMask k) :
    Percolates (hypercube (n + k)) 3 (liftSet3 (k := k) S1 S2 S3 L1 L2 L3) := by
  let A := liftSet3 (k := k) S1 S2 S3 L1 L2 L3
  let OK : ℕ × ℕ × ℕ → Prop := fun s =>
    (∀ v < 2 ^ k, s.2.2.testBit v = true → ∀ x, joinVec x (natToVec k v) ∈ bClosure (hypercube (n + k)) 3 A) ∧
    (∀ v < 2 ^ k, s.2.1.testBit v = true → ∀ x ∈ S2, joinVec x (natToVec k v) ∈ bClosure (hypercube (n + k)) 3 A) ∧
    (∀ v < 2 ^ k, s.1.testBit v = true → ∀ x ∈ S1, joinVec x (natToVec k v) ∈ bClosure (hypercube (n + k)) 3 A)
  have hinit3 : ∀ v < 2 ^ k, (listMask L3).testBit v = true →
      ∀ x, joinVec x (natToVec k v) ∈ bClosure (hypercube (n + k)) 3 A := by
    intro v _ hv
    have hvL : v ∈ L3 := (testBit_listMask L3 v).mp hv
    refine fiber_complete (i := 3) (r := 3) le_rfl hP3 (fun x hx => ?_) ∅ (by simp) (by simp)
    exact subset_bClosure _ _ _ (Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨v, hvL, ⟨x, hx, rfl⟩⟩)))
  have hinit2 : ∀ v < 2 ^ k, (listMask L3 ||| listMask L2).testBit v = true →
      ∀ x ∈ S2, joinVec x (natToVec k v) ∈ bClosure (hypercube (n + k)) 3 A := by
    intro v hv hbit x hx
    simp only [Nat.testBit_or, Bool.or_eq_true] at hbit
    rcases hbit with h3 | h2
    · exact hinit3 v hv h3 x
    · have hvL : v ∈ L2 := (testBit_listMask L2 v).mp h2
      exact subset_bClosure _ _ _ (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨v, hvL, ⟨x, hx, rfl⟩⟩)))
  have hinit1 : ∀ v < 2 ^ k, (listMask L3 ||| listMask L2 ||| listMask L1).testBit v = true →
      ∀ x ∈ S1, joinVec x (natToVec k v) ∈ bClosure (hypercube (n + k)) 3 A := by
    intro v hv hbit x hx
    simp only [Nat.testBit_or, Bool.or_eq_true] at hbit
    rcases hbit with h32 | h1
    · exact hinit2 v hv (by simpa [Nat.testBit_or] using h32) x (h12 hx)
    · have hvL : v ∈ L1 := (testBit_listMask L1 v).mp h1
      exact subset_bClosure _ _ _ (Or.inr (Set.mem_iUnion₂.mpr ⟨v, hvL, ⟨x, hx, rfl⟩⟩))
  have hstep : ∀ s, OK s → OK (meta3Step k s) := by
    rintro ⟨b1, b2, b3⟩ ⟨h3, h2, h1⟩
    have hnb3 : ∀ v < 2 ^ k,
        (b3 ||| (b2 &&& (tally4 k b3).1) ||| (b1 &&& (tally4 k b3).2.1) ||| (tally4 k b3).2.2.1).testBit v = true →
        ∀ x, joinVec x (natToVec k v) ∈ bClosure (hypercube (n + k)) 3 A := by
      intro v hv hbit
      have htf := tally4_finset (k := k) (M := b3) hv
      have hnb_ok : ∀ j ∈ Finset.univ.filter (fun j : Fin k => b3.testBit (v ^^^ (1 <<< j.val)) = true),
          ∀ x, joinVec x (flipBit (natToVec k v) j) ∈ bClosure (hypercube (n + k)) 3 A := by
        intro j hj x
        rw [← natToVec_xor_flip]
        exact h3 _ (xor_shiftLeft_lt j.isLt hv) (Finset.mem_filter.mp hj).2 x
      simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at hbit
      rcases hbit with ((hb3 | ⟨hb2, hr1⟩) | ⟨hb1, hr2⟩) | hr3
      · exact h3 v hv hb3
      · exact fiber_complete (i := 2) (r := 3) (by omega) hP2 (h2 v hv hb2) _ (htf.1 hr1) hnb_ok
      · exact fiber_complete (i := 1) (r := 3) (by omega) hP1 (h1 v hv hb1) _ (htf.2.1 hr2) hnb_ok
      · exact fiber_complete (i := 0) (r := 3) (by omega) (percolates_zero_empty n) (by simp) _ (htf.2.2.1 hr3) hnb_ok
    have hnb2 : ∀ v < 2 ^ k,
        (b2 ||| (b3 ||| (b2 &&& (tally4 k b3).1) ||| (b1 &&& (tally4 k b3).2.1) ||| (tally4 k b3).2.2.1) |||
          (tally4 k b2).2.2.1).testBit v = true →
        ∀ x ∈ S2, joinVec x (natToVec k v) ∈ bClosure (hypercube (n + k)) 3 A := by
      intro v hv hbit x hx
      simp only [Nat.testBit_or, Bool.or_eq_true] at hbit
      rcases hbit with (hb2 | htop) | hp2
      · exact h2 v hv hb2 x hx
      · exact hnb3 v hv (by simpa [Nat.testBit_or] using htop) x
      · have htf := tally4_finset (k := k) (M := b2) hv
        refine fiber_promote _ (htf.2.2.1 hp2) (fun j hj x' hx' => ?_) x hx
        rw [← natToVec_xor_flip]
        exact h2 _ (xor_shiftLeft_lt j.isLt hv) (Finset.mem_filter.mp hj).2 x' hx'
    have hnb1 : ∀ v < 2 ^ k,
        (b1 ||| (b2 ||| (b3 ||| (b2 &&& (tally4 k b3).1) ||| (b1 &&& (tally4 k b3).2.1) ||| (tally4 k b3).2.2.1) |||
          (tally4 k b2).2.2.1) ||| (tally4 k b1).2.2.1).testBit v = true →
        ∀ x ∈ S1, joinVec x (natToVec k v) ∈ bClosure (hypercube (n + k)) 3 A := by
      intro v hv hbit x hx
      simp only [Nat.testBit_or, Bool.or_eq_true] at hbit
      rcases hbit with (hb1 | hmid) | hp1
      · exact h1 v hv hb1 x hx
      · exact hnb2 v hv (by simpa [Nat.testBit_or] using hmid) x (h12 hx)
      · have htf := tally4_finset (k := k) (M := b1) hv
        refine fiber_promote _ (htf.2.2.1 hp1) (fun j hj x' hx' => ?_) x hx
        rw [← natToVec_xor_flip]
        exact h1 _ (xor_shiftLeft_lt j.isLt hv) (Finset.mem_filter.mp hj).2 x' hx'
    exact ⟨hnb3, hnb2, hnb1⟩
  have hrun : ∀ t s, OK s → OK (runMeta3 k t s) := by
    intro t
    induction t with
    | zero => intro s hs; exact hs
    | succ t ih => intro s hs; exact ih _ (hstep s hs)
  have hfinal := hrun steps
    (listMask L3 ||| listMask L2 ||| listMask L1,
     listMask L3 ||| listMask L2,
     listMask L3) ⟨hinit3, hinit2, hinit1⟩
  refine percolates_of_bClosure_univ fun z => ?_
  rw [← joinVec_left_right z, ← natToVec_vecToNat (rightVec z)]
  have hlt := vecToNat_lt (rightVec z)
  have hbit : (runMeta3 k steps
    (listMask L3 ||| listMask L2 ||| listMask L1,
     listMask L3 ||| listMask L2,
     listMask L3)).2.2.testBit (vecToNat (rightVec z)) = true := by
    rw [hcert]; exact testBit_fullMask hlt
  exact hfinal.1 _ hlt hbit _

private def meta4Step (k : ℕ) (s : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (b1, b2, b3, b4) := s
  let (r1, r2, r3, r4) := tally4 k b4
  let nb4 := b4 ||| (b3 &&& r1) ||| (b2 &&& r2) ||| (b1 &&& r3) ||| r4
  let nb3 := b3 ||| nb4 ||| (tally4 k b3).2.2.2
  let nb2 := b2 ||| nb3 ||| (tally4 k b2).2.2.2
  let nb1 := b1 ||| nb2 ||| (tally4 k b1).2.2.2
  (nb1, nb2, nb3, nb4)

private def runMeta4 (k : ℕ) : ℕ → (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ)
  | 0, s => s
  | n + 1, s => runMeta4 k n (meta4Step k s)

private def liftSet4 {n k : ℕ} (S1 S2 S3 S4 : Set (Fin n → Bool))
    (L1 L2 L3 L4 : List ℕ) : Set (Fin (n + k) → Bool) :=
  (⋃ v ∈ L4, (fun x => joinVec x (natToVec k v)) '' S4) ∪
  (⋃ v ∈ L3, (fun x => joinVec x (natToVec k v)) '' S3) ∪
  (⋃ v ∈ L2, (fun x => joinVec x (natToVec k v)) '' S2) ∪
  (⋃ v ∈ L1, (fun x => joinVec x (natToVec k v)) '' S1)

private lemma liftSet4_ncard_le {n k : ℕ} (S1 S2 S3 S4 : Set (Fin n → Bool))
    (L1 L2 L3 L4 : List ℕ) :
    (liftSet4 (k := k) S1 S2 S3 S4 L1 L2 L3 L4).ncard ≤
      L4.length * S4.ncard + L3.length * S3.ncard + L2.length * S2.ncard + L1.length * S1.ncard := by
  have hlist : ∀ (L : List ℕ) (S : Set (Fin n → Bool)),
      (⋃ v ∈ L, (fun x => joinVec x (natToVec k v)) '' S).ncard ≤ L.length * S.ncard := by
    intro L S
    induction L with
    | nil => simp
    | cons hd tl ih =>
      have heq : (⋃ v ∈ (hd :: tl), (fun x => joinVec x (natToVec k v)) '' S) =
          ((fun x => joinVec x (natToVec k hd)) '' S) ∪
            (⋃ v ∈ tl, (fun x => joinVec x (natToVec k v)) '' S) := by
        ext z; simp
      rw [heq, List.length_cons]
      have hu := Set.ncard_union_le
        ((fun x => joinVec x (natToVec k hd)) '' S)
        (⋃ v ∈ tl, (fun x => joinVec x (natToVec k v)) '' S)
      have him := Set.ncard_image_le (f := fun x => joinVec x (natToVec k hd)) (Set.toFinite S)
      have hmul : (tl.length + 1) * S.ncard = S.ncard + tl.length * S.ncard := by ring
      omega
  unfold liftSet4
  have h4 := hlist L4 S4; have h3 := hlist L3 S3; have h2 := hlist L2 S2; have h1 := hlist L1 S1
  have u1 := Set.ncard_union_le
    ((⋃ v ∈ L4, (fun x => joinVec x (natToVec k v)) '' S4) ∪
      (⋃ v ∈ L3, (fun x => joinVec x (natToVec k v)) '' S3) ∪
      (⋃ v ∈ L2, (fun x => joinVec x (natToVec k v)) '' S2))
    (⋃ v ∈ L1, (fun x => joinVec x (natToVec k v)) '' S1)
  have u2 := Set.ncard_union_le
    ((⋃ v ∈ L4, (fun x => joinVec x (natToVec k v)) '' S4) ∪
      (⋃ v ∈ L3, (fun x => joinVec x (natToVec k v)) '' S3))
    (⋃ v ∈ L2, (fun x => joinVec x (natToVec k v)) '' S2)
  have u3 := Set.ncard_union_le
    (⋃ v ∈ L4, (fun x => joinVec x (natToVec k v)) '' S4)
    (⋃ v ∈ L3, (fun x => joinVec x (natToVec k v)) '' S3)
  omega

private lemma meta4_percolates {n k steps : ℕ}
    {S1 S2 S3 S4 : Set (Fin n → Bool)}
    (h12 : S1 ⊆ S2) (h23 : S2 ⊆ S3)
    (hP1 : Percolates (hypercube n) 1 S1)
    (hP2 : Percolates (hypercube n) 2 S2)
    (hP3 : Percolates (hypercube n) 3 S3)
    (hP4 : Percolates (hypercube n) 4 S4)
    (L1 L2 L3 L4 : List ℕ)
    (hcert : (runMeta4 k steps
      (listMask L4 ||| listMask L3 ||| listMask L2 ||| listMask L1,
       listMask L4 ||| listMask L3 ||| listMask L2,
       listMask L4 ||| listMask L3,
       listMask L4)).2.2.2 = fullMask k) :
    Percolates (hypercube (n + k)) 4 (liftSet4 (k := k) S1 S2 S3 S4 L1 L2 L3 L4) := by
  let A := liftSet4 (k := k) S1 S2 S3 S4 L1 L2 L3 L4
  let OK : ℕ × ℕ × ℕ × ℕ → Prop := fun s =>
    (∀ v < 2 ^ k, s.2.2.2.testBit v = true → ∀ x, joinVec x (natToVec k v) ∈ bClosure (hypercube (n + k)) 4 A) ∧
    (∀ v < 2 ^ k, s.2.2.1.testBit v = true → ∀ x ∈ S3, joinVec x (natToVec k v) ∈ bClosure (hypercube (n + k)) 4 A) ∧
    (∀ v < 2 ^ k, s.2.1.testBit v = true → ∀ x ∈ S2, joinVec x (natToVec k v) ∈ bClosure (hypercube (n + k)) 4 A) ∧
    (∀ v < 2 ^ k, s.1.testBit v = true → ∀ x ∈ S1, joinVec x (natToVec k v) ∈ bClosure (hypercube (n + k)) 4 A)
  have hinit4 : ∀ v < 2 ^ k, (listMask L4).testBit v = true →
      ∀ x, joinVec x (natToVec k v) ∈ bClosure (hypercube (n + k)) 4 A := by
    intro v _ hv
    have hvL : v ∈ L4 := (testBit_listMask L4 v).mp hv
    refine fiber_complete (i := 4) (r := 4) le_rfl hP4 (fun x hx => ?_) ∅ (by simp) (by simp)
    exact subset_bClosure _ _ _ (Or.inl (Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨v, hvL, ⟨x, hx, rfl⟩⟩))))
  have hinit3 : ∀ v < 2 ^ k, (listMask L4 ||| listMask L3).testBit v = true →
      ∀ x ∈ S3, joinVec x (natToVec k v) ∈ bClosure (hypercube (n + k)) 4 A := by
    intro v hv hbit x hx
    simp only [Nat.testBit_or, Bool.or_eq_true] at hbit
    rcases hbit with h4 | h3
    · exact hinit4 v hv h4 x
    · have hvL : v ∈ L3 := (testBit_listMask L3 v).mp h3
      exact subset_bClosure _ _ _ (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨v, hvL, ⟨x, hx, rfl⟩⟩))))
  have hinit2 : ∀ v < 2 ^ k, (listMask L4 ||| listMask L3 ||| listMask L2).testBit v = true →
      ∀ x ∈ S2, joinVec x (natToVec k v) ∈ bClosure (hypercube (n + k)) 4 A := by
    intro v hv hbit x hx
    simp only [Nat.testBit_or, Bool.or_eq_true] at hbit
    rcases hbit with h43 | h2
    · exact hinit3 v hv (by simpa [Nat.testBit_or] using h43) x (h23 hx)
    · have hvL : v ∈ L2 := (testBit_listMask L2 v).mp h2
      exact subset_bClosure _ _ _ (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨v, hvL, ⟨x, hx, rfl⟩⟩)))
  have hinit1 : ∀ v < 2 ^ k,
      (listMask L4 ||| listMask L3 ||| listMask L2 ||| listMask L1).testBit v = true →
      ∀ x ∈ S1, joinVec x (natToVec k v) ∈ bClosure (hypercube (n + k)) 4 A := by
    intro v hv hbit x hx
    simp only [Nat.testBit_or, Bool.or_eq_true] at hbit
    rcases hbit with h432 | h1
    · exact hinit2 v hv (by simpa [Nat.testBit_or] using h432) x (h12 hx)
    · have hvL : v ∈ L1 := (testBit_listMask L1 v).mp h1
      exact subset_bClosure _ _ _ (Or.inr (Set.mem_iUnion₂.mpr ⟨v, hvL, ⟨x, hx, rfl⟩⟩))
  have hstep : ∀ s, OK s → OK (meta4Step k s) := by
    rintro ⟨b1, b2, b3, b4⟩ ⟨h4, h3, h2, h1⟩
    let nb4 := b4 ||| (b3 &&& (tally4 k b4).1) ||| (b2 &&& (tally4 k b4).2.1) |||
      (b1 &&& (tally4 k b4).2.2.1) ||| (tally4 k b4).2.2.2
    have hnb4 : ∀ v < 2 ^ k, nb4.testBit v = true →
        ∀ x, joinVec x (natToVec k v) ∈ bClosure (hypercube (n + k)) 4 A := by
      intro v hv hbit
      have htf := tally4_finset (k := k) (M := b4) hv
      have hnb_ok : ∀ j ∈ Finset.univ.filter (fun j : Fin k => b4.testBit (v ^^^ (1 <<< j.val)) = true),
          ∀ x, joinVec x (flipBit (natToVec k v) j) ∈ bClosure (hypercube (n + k)) 4 A := by
        intro j hj x
        rw [← natToVec_xor_flip]
        exact h4 _ (xor_shiftLeft_lt j.isLt hv) (Finset.mem_filter.mp hj).2 x
      dsimp only [nb4] at hbit
      simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at hbit
      rcases hbit with (((hb4 | ⟨hb3, hr1⟩) | ⟨hb2, hr2⟩) | ⟨hb1, hr3⟩) | hr4
      · exact h4 v hv hb4
      · exact fiber_complete (i := 3) (r := 4) (by omega) hP3 (h3 v hv hb3) _ (htf.1 hr1) hnb_ok
      · exact fiber_complete (i := 2) (r := 4) (by omega) hP2 (h2 v hv hb2) _ (htf.2.1 hr2) hnb_ok
      · exact fiber_complete (i := 1) (r := 4) (by omega) hP1 (h1 v hv hb1) _ (htf.2.2.1 hr3) hnb_ok
      · exact fiber_complete (i := 0) (r := 4) (by omega) (percolates_zero_empty n) (by simp) _ (htf.2.2.2 hr4) hnb_ok
    let nb3 := b3 ||| nb4 ||| (tally4 k b3).2.2.2
    have hnb3 : ∀ v < 2 ^ k, nb3.testBit v = true →
        ∀ x ∈ S3, joinVec x (natToVec k v) ∈ bClosure (hypercube (n + k)) 4 A := by
      intro v hv hbit x hx
      dsimp only [nb3] at hbit
      simp only [Nat.testBit_or, Bool.or_eq_true] at hbit
      rcases hbit with (hb3 | ht4) | hp3
      · exact h3 v hv hb3 x hx
      · exact hnb4 v hv ht4 x
      · have htf := tally4_finset (k := k) (M := b3) hv
        refine fiber_promote _ (htf.2.2.2 hp3) (fun j hj x' hx' => ?_) x hx
        rw [← natToVec_xor_flip]
        exact h3 _ (xor_shiftLeft_lt j.isLt hv) (Finset.mem_filter.mp hj).2 x' hx'
    let nb2 := b2 ||| nb3 ||| (tally4 k b2).2.2.2
    have hnb2 : ∀ v < 2 ^ k, nb2.testBit v = true →
        ∀ x ∈ S2, joinVec x (natToVec k v) ∈ bClosure (hypercube (n + k)) 4 A := by
      intro v hv hbit x hx
      dsimp only [nb2] at hbit
      simp only [Nat.testBit_or, Bool.or_eq_true] at hbit
      rcases hbit with (hb2 | ht3) | hp2
      · exact h2 v hv hb2 x hx
      · exact hnb3 v hv ht3 x (h23 hx)
      · have htf := tally4_finset (k := k) (M := b2) hv
        refine fiber_promote _ (htf.2.2.2 hp2) (fun j hj x' hx' => ?_) x hx
        rw [← natToVec_xor_flip]
        exact h2 _ (xor_shiftLeft_lt j.isLt hv) (Finset.mem_filter.mp hj).2 x' hx'
    let nb1 := b1 ||| nb2 ||| (tally4 k b1).2.2.2
    have hnb1 : ∀ v < 2 ^ k, nb1.testBit v = true →
        ∀ x ∈ S1, joinVec x (natToVec k v) ∈ bClosure (hypercube (n + k)) 4 A := by
      intro v hv hbit x hx
      dsimp only [nb1] at hbit
      simp only [Nat.testBit_or, Bool.or_eq_true] at hbit
      rcases hbit with (hb1 | ht2) | hp1
      · exact h1 v hv hb1 x hx
      · exact hnb2 v hv ht2 x (h12 hx)
      · have htf := tally4_finset (k := k) (M := b1) hv
        refine fiber_promote _ (htf.2.2.2 hp1) (fun j hj x' hx' => ?_) x hx
        rw [← natToVec_xor_flip]
        exact h1 _ (xor_shiftLeft_lt j.isLt hv) (Finset.mem_filter.mp hj).2 x' hx'
    exact ⟨hnb4, hnb3, hnb2, hnb1⟩
  have hrun : ∀ t s, OK s → OK (runMeta4 k t s) := by
    intro t
    induction t with
    | zero => intro s hs; exact hs
    | succ t ih => intro s hs; exact ih _ (hstep s hs)
  have hfinal := hrun steps
    (listMask L4 ||| listMask L3 ||| listMask L2 ||| listMask L1,
     listMask L4 ||| listMask L3 ||| listMask L2,
     listMask L4 ||| listMask L3,
     listMask L4) ⟨hinit4, hinit3, hinit2, hinit1⟩
  refine percolates_of_bClosure_univ fun z => ?_
  rw [← joinVec_left_right z, ← natToVec_vecToNat (rightVec z)]
  have hlt := vecToNat_lt (rightVec z)
  have hbit : (runMeta4 k steps
    (listMask L4 ||| listMask L3 ||| listMask L2 ||| listMask L1,
     listMask L4 ||| listMask L3 ||| listMask L2,
     listMask L4 ||| listMask L3,
     listMask L4)).2.2.2.testBit (vecToNat (rightVec z)) = true := by
    rw [hcert]; exact testBit_fullMask hlt
  exact hfinal.1 _ hlt hbit _

/-! ### Part 5: Explicit nested families S₁ ⊆ S₂ ⊆ S₃ for 6 ∣ d -/

private def zeroVec (d : ℕ) : Fin d → Bool := fun _ => false

private def S1 (d : ℕ) : Set (Fin d → Bool) := {zeroVec d}

private lemma S1_ncard (d : ℕ) : (S1 d).ncard = 1 :=
  Set.ncard_singleton (zeroVec d)

private lemma S1_percolates (d : ℕ) : Percolates (hypercube d) 1 (S1 d) := by
  classical
  refine percolates_of_bClosure_univ fun v => ?_
  have hwt : ∀ w : ℕ, ∀ v : Fin d → Bool,
      (Finset.univ.filter (fun i : Fin d => v i = true)).card = w →
      v ∈ bClosure (hypercube d) 1 (S1 d) := by
    intro w
    induction w with
    | zero =>
      intro v hw
      have hv : v = zeroVec d := by
        funext i
        have := Finset.card_eq_zero.mp hw
        have hnot : i ∉ Finset.univ.filter (fun j : Fin d => v j = true) := by simp [this]
        simp [Finset.mem_filter] at hnot
        exact hnot
      rw [hv]; exact subset_bClosure _ _ _ (Set.mem_singleton _)
    | succ w ih =>
      intro v hw
      have hne : (Finset.univ.filter (fun i : Fin d => v i = true)).Nonempty :=
        Finset.card_pos.mp (by omega)
      rcases hne with ⟨i, hi⟩
      have hvi : v i = true := (Finset.mem_filter.mp hi).2
      refine mem_bClosure_of_flip_finset {i} (by simp) ?_
      intro j hj
      rw [Finset.mem_singleton.mp hj]
      refine ih (flipBit v i) ?_
      have hfilt : Finset.univ.filter (fun a : Fin d => flipBit v i a = true) =
          (Finset.univ.filter (fun a : Fin d => v a = true)).erase i := by
        ext a
        by_cases ha : a = i
        · subst ha; simp [Finset.mem_erase, Finset.mem_filter, flipBit_self, hvi]
        · simp [Finset.mem_erase, Finset.mem_filter, flipBit_ne v ha, ha]
      rw [hfilt, Finset.card_erase_of_mem hi, hw]; omega
  exact hwt _ v rfl

private def pairVec (d : ℕ) (m : ℕ) : Fin d → Bool :=
  fun i => decide (i.val = 2 * m ∨ i.val = 2 * m + 1)

private def S2 (d : ℕ) : Set (Fin d → Bool) :=
  {zeroVec d} ∪ (fun m : Fin (d / 2) => pairVec d m.val) '' Set.univ

private lemma S1_subset_S2 (d : ℕ) : S1 d ⊆ S2 d := Set.subset_union_left

private lemma S2_ncard_le (d : ℕ) : (S2 d).ncard ≤ d / 2 + 1 := by
  unfold S2
  calc ({zeroVec d} ∪ (fun m : Fin (d / 2) => pairVec d m.val) '' Set.univ).ncard
      ≤ ({zeroVec d} : Set (Fin d → Bool)).ncard +
          ((fun m : Fin (d / 2) => pairVec d m.val) '' Set.univ).ncard := Set.ncard_union_le _ _
    _ ≤ 1 + (Set.univ : Set (Fin (d / 2))).ncard := by
        rw [Set.ncard_singleton]
        exact Nat.add_le_add_left (Set.ncard_image_le (Set.toFinite _)) 1
    _ = 1 + d / 2 := by rw [Set.ncard_univ, Nat.card_fin]
    _ = d / 2 + 1 := Nat.add_comm _ _

private lemma S2_two_percolates : ∀ m : ℕ, Percolates (hypercube (2 * m)) 2 (S2 (2 * m)) := by
  intro m
  induction m with
  | zero =>
    refine percolates_of_bClosure_univ fun v => ?_
    have hv : v = zeroVec 0 := funext fun i => Fin.elim0 i
    rw [hv]; exact subset_bClosure _ _ _ (Or.inl rfl)
  | succ m ih =>
    -- Identify 2 * (m + 1) = 2 * m + 2
    have hdim : 2 * (m + 1) = 2 * m + 2 := by omega
    let e : (Fin (2 * (m + 1)) → Bool) ≃ (Fin (2 * m + 2) → Bool) :=
      Equiv.arrowCongr (finCongr hdim) (Equiv.refl Bool)
    -- Work directly in Fin (2 * m + 2) → Bool via `hdim`
    rw [hdim]
    let A := S2 (2 * m + 2)
    have h00_sub : ∀ x ∈ S2 (2 * m), joinVec x (natToVec 2 0) ∈ bClosure (hypercube (2 * m + 2)) 2 A := by
      intro x hx
      apply subset_bClosure
      rcases hx with rfl | ⟨j, _, rfl⟩
      · left
        funext c
        refine Fin.addCases ?_ ?_ c
        · intro a; simp [joinVec_castAdd, zeroVec]
        · intro b; simp [joinVec_natAdd, natToVec, zeroVec]
      · right
        have hjlt : j.val < (2 * m + 2) / 2 := by
          have := j.isLt; omega
        refine ⟨⟨j.val, hjlt⟩, trivial, ?_⟩
        funext c
        refine Fin.addCases ?_ ?_ c
        · intro a; simp [joinVec_castAdd, pairVec]
        · intro b
          have := j.isLt
          simp only [joinVec_natAdd, natToVec, Nat.zero_testBit, pairVec, Fin.val_natAdd,
            decide_eq_false_iff_not]
          omega
    have h00_full : ∀ x, joinVec x (natToVec 2 0) ∈ bClosure (hypercube (2 * m + 2)) 2 A :=
      fiber_complete (i := 2) (r := 2) le_rfl ih h00_sub ∅ (by simp) (by simp)
    have h11_zero : joinVec (zeroVec (2 * m)) (natToVec 2 3) ∈ bClosure (hypercube (2 * m + 2)) 2 A := by
      apply subset_bClosure
      right
      refine ⟨⟨m, by omega⟩, trivial, ?_⟩
      funext c
      refine Fin.addCases ?_ ?_ c
      · intro a
        have ha := a.isLt
        simp only [joinVec_castAdd, zeroVec, pairVec, Fin.val_castAdd, decide_eq_false_iff_not]
        omega
      · intro b
        fin_cases b
        · simp [joinVec_natAdd, natToVec, pairVec]
        · simp [joinVec_natAdd, natToVec, pairVec]; decide
    have h10_zero : joinVec (zeroVec (2 * m)) (natToVec 2 1) ∈ bClosure (hypercube (2 * m + 2)) 2 A := by
      refine fiber_promote (B := S1 (2 * m)) (J := Finset.univ) (by simp) (fun j _ x hx => ?_) _ rfl
      rw [Set.mem_singleton_iff.mp hx, ← natToVec_xor_flip]
      fin_cases j
      · simpa using h00_full (zeroVec (2 * m))
      · simpa using h11_zero
    have h01_zero : joinVec (zeroVec (2 * m)) (natToVec 2 2) ∈ bClosure (hypercube (2 * m + 2)) 2 A := by
      refine fiber_promote (B := S1 (2 * m)) (J := Finset.univ) (by simp) (fun j _ x hx => ?_) _ rfl
      rw [Set.mem_singleton_iff.mp hx, ← natToVec_xor_flip]
      fin_cases j
      · simpa using h11_zero
      · simpa using h00_full (zeroVec (2 * m))
    have h10_full : ∀ x, joinVec x (natToVec 2 1) ∈ bClosure (hypercube (2 * m + 2)) 2 A := by
      refine fiber_complete (i := 1) (r := 2) (by omega) (S1_percolates (2 * m))
        (fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact h10_zero)
        {(0 : Fin 2)} (by simp) (fun j hj x => ?_)
      rw [Finset.mem_singleton.mp hj, ← natToVec_xor_flip]
      simpa using h00_full x
    have h01_full : ∀ x, joinVec x (natToVec 2 2) ∈ bClosure (hypercube (2 * m + 2)) 2 A := by
      refine fiber_complete (i := 1) (r := 2) (by omega) (S1_percolates (2 * m))
        (fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact h01_zero)
        {(1 : Fin 2)} (by simp) (fun j hj x => ?_)
      rw [Finset.mem_singleton.mp hj, ← natToVec_xor_flip]
      simpa using h00_full x
    have h11_full : ∀ x, joinVec x (natToVec 2 3) ∈ bClosure (hypercube (2 * m + 2)) 2 A := by
      refine fiber_complete (i := 0) (r := 2) (by omega) (percolates_zero_empty (2 * m)) (by simp)
        Finset.univ (by simp) (fun j _ x => ?_)
      rw [← natToVec_xor_flip]
      fin_cases j
      · simpa using h01_full x
      · simpa using h10_full x
    refine percolates_of_bClosure_univ fun z => ?_
    rw [← joinVec_left_right z, ← natToVec_vecToNat (rightVec z)]
    have hlt := vecToNat_lt (rightVec z)
    match hv : vecToNat (rightVec z), hlt with
    | 0, _ => exact h00_full _
    | 1, _ => exact h10_full _
    | 2, _ => exact h01_full _
    | 3, _ => exact h11_full _

/-! ### Part 6: Verified finite meta-labeling certificates -/

-- Noel's 3-meta Q_6 labeling (arXiv:2604.15534, Lemma 3.1): counts (5, 4, 1)
private def ell6_L1 : List ℕ := [12, 26, 45, 59, 62]
private def ell6_L2 : List ℕ := [0, 5, 40, 48]
private def ell6_L3 : List ℕ := [3]

private theorem cert_ell6 :
    (runMeta3 6 12
      (listMask ell6_L3 ||| listMask ell6_L2 ||| listMask ell6_L1,
       listMask ell6_L3 ||| listMask ell6_L2,
       listMask ell6_L3)).2.2 = fullMask 6 := rfl

-- Noel's 4-percolating set S_4^6 (arXiv:2604.15534, Lemma 4.3): size 18
private def S4_6_L4 : List ℕ :=
  [3, 6, 8, 15, 17, 18, 20, 27, 29, 30, 33, 43, 45, 46, 48, 55, 57, 58]

private theorem cert_S4_6 :
    (runMeta4 6 6
      (listMask S4_6_L4 ||| listMask [] ||| listMask [] ||| listMask [],
       listMask S4_6_L4 ||| listMask [] ||| listMask [],
       listMask S4_6_L4 ||| listMask [],
       listMask S4_6_L4)).2.2.2 = fullMask 6 := rfl

-- Noel's 4-meta Q_4 labeling (arXiv:2604.15534, Lemma 5.1): counts (1, 3, 3, 1)
private def ell4_L1 : List ℕ := [12]
private def ell4_L2 : List ℕ := [0, 9, 10]
private def ell4_L3 : List ℕ := [3, 5, 15]
private def ell4_L4 : List ℕ := [6]

private theorem cert_ell4 :
    (runMeta4 4 7
      (listMask ell4_L4 ||| listMask ell4_L3 ||| listMask ell4_L2 ||| listMask ell4_L1,
       listMask ell4_L4 ||| listMask ell4_L3 ||| listMask ell4_L2,
       listMask ell4_L4 ||| listMask ell4_L3,
       listMask ell4_L4)).2.2.2 = fullMask 4 := rfl

-- Optimal 4-meta Q_8 labeling: counts (14, 14, 6, 1)
private def ell8_L1 : List ℕ := [57, 78, 92, 116, 119, 136, 141, 159, 165, 201, 225, 243, 245, 250]
private def ell8_L2 : List ℕ := [24, 27, 33, 36, 51, 58, 99, 106, 126, 144, 147, 166, 190, 210]
private def ell8_L3 : List ℕ := [23, 30, 66, 80, 96, 150]
private def ell8_L4 : List ℕ := [0]

set_option maxRecDepth 2000 in
private theorem cert_ell8 :
    (runMeta4 8 48
      (listMask ell8_L4 ||| listMask ell8_L3 ||| listMask ell8_L2 ||| listMask ell8_L1,
       listMask ell8_L4 ||| listMask ell8_L3 ||| listMask ell8_L2,
       listMask ell8_L4 ||| listMask ell8_L3,
       listMask ell8_L4)).2.2.2 = fullMask 8 := rfl

-- Noel's 4-meta Q_12 labeling (arXiv:2604.15534, Lemma 5.2): counts (55, 33, 9, 1)
private def ell12_L1 : List ℕ :=
  [25, 98, 149, 311, 337, 407, 541, 578, 651, 779, 978, 1037, 1061, 1098, 1191, 1303, 1318,
   1546, 1560, 1638, 2062, 2064, 2132, 2188, 2226, 2287, 2309, 2335, 2337, 2350, 2352, 2376,
   2405, 2513, 2611, 2665, 2751, 2843, 2889, 2959, 2967, 3102, 3138, 3145, 3164, 3173, 3309,
   3335, 3393, 3506, 3679, 3751, 3855, 3915, 4071]
private def ell12_L2 : List ℕ :=
  [43, 83, 135, 257, 275, 513, 1043, 1059, 2051, 2071, 2086, 2089, 2130, 2145, 2163, 2215,
   2338, 2375, 2379, 2443, 2565, 2577, 2599, 2689, 2707, 2947, 3073, 3087, 3143, 3203, 3330,
   3586, 3595]
private def ell12_L3 : List ℕ := [129, 130, 2074, 2090, 2176, 2247, 2499, 2755, 3082]
private def ell12_L4 : List ℕ := [0]

set_option maxRecDepth 2000 in
private theorem cert_ell12 :
    (runMeta4 12 57
      (listMask ell12_L4 ||| listMask ell12_L3 ||| listMask ell12_L2 ||| listMask ell12_L1,
       listMask ell12_L4 ||| listMask ell12_L3 ||| listMask ell12_L2,
       listMask ell12_L4 ||| listMask ell12_L3,
       listMask ell12_L4)).2.2.2 = fullMask 12 := rfl

/-! ### Part 7: Recursive 3-percolating and 4-percolating sets for 6 ∣ d -/

private lemma S2_percolates_mul6 (t : ℕ) : Percolates (hypercube (6 * t)) 2 (S2 (6 * t)) := by
  have h : 6 * t = 2 * (3 * t) := by omega
  rw [h]
  exact S2_two_percolates (3 * t)

private lemma exists_S3_mul6 : ∀ t : ℕ, ∃ S3 : Set (Fin (6 * t) → Bool),
    S2 (6 * t) ⊆ S3 ∧ S3.ncard ≤ 6 * t ^ 2 + 3 * t + 1 ∧ Percolates (hypercube (6 * t)) 3 S3 := by
  intro t
  induction t with
  | zero =>
    refine ⟨Set.univ, Set.subset_univ _, ?_, percolates_univ 0 3⟩
    simp [Set.ncard_univ]
  | succ t ih =>
    rcases ih with ⟨S3, h23, hcard3, hP3⟩
    have hdim : 6 * (t + 1) = 6 * t + 6 := by omega
    rw [hdim]
    refine ⟨liftSet3 (k := 6) (S1 (6 * t)) (S2 (6 * t)) S3 ell6_L1 ell6_L2 ell6_L3, ?_, ?_, ?_⟩
    · -- S2 (6*t + 6) ⊆ liftSet3 ...
      intro z hz
      rcases hz with rfl | ⟨j, _, rfl⟩
      · -- zeroVec (6*t + 6) = joinVec (zeroVec (6*t)) (natToVec 6 0), and 0 ∈ ell6_L2
        refine Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨0, by decide, zeroVec (6 * t), Or.inl rfl, ?_⟩))
        funext c
        refine Fin.addCases ?_ ?_ c
        · intro a; simp [joinVec_castAdd, zeroVec]
        · intro b; simp [joinVec_natAdd, natToVec, zeroVec]
      · have hjlt : j.val < 3 * t + 3 := by have := j.isLt; omega
        by_cases hlt : j.val < 3 * t
        · -- pair in first 6*t coords: use v = 0 ∈ ell6_L2
          have hmem2 : pairVec (6 * t) j.val ∈ S2 (6 * t) :=
            Or.inr ⟨⟨j.val, by omega⟩, trivial, rfl⟩
          refine Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨0, by decide, pairVec (6 * t) j.val, hmem2, ?_⟩))
          funext c
          refine Fin.addCases ?_ ?_ c
          · intro a; simp [joinVec_castAdd, pairVec]
          · intro b
            simp only [joinVec_natAdd, natToVec, Nat.zero_testBit, pairVec, Fin.val_natAdd]
            symm; rw [decide_eq_false_iff_not]; omega
        · -- j.val ∈ {3*t, 3*t + 1, 3*t + 2}: use v = 3 ∈ ell6_L3, 12 ∈ ell6_L1, 48 ∈ ell6_L2
          have hcases : j.val = 3 * t ∨ j.val = 3 * t + 1 ∨ j.val = 3 * t + 2 := by omega
          rcases hcases with hj0 | hj1 | hj2
          · refine Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨3, by decide, zeroVec (6 * t),
              h23 (S1_subset_S2 (6 * t) rfl), ?_⟩))
            funext c
            refine Fin.addCases ?_ ?_ c
            · intro a; have ha := a.isLt
              simp only [joinVec_castAdd, zeroVec, pairVec, Fin.val_castAdd]
              symm; rw [decide_eq_false_iff_not]; omega
            · intro b
              fin_cases b
              · simp only [joinVec_natAdd, natToVec, pairVec, Fin.val_natAdd, hj0]; symm; change decide _ = true; rw [decide_eq_true_eq]; omega
              · simp only [joinVec_natAdd, natToVec, pairVec, Fin.val_natAdd, hj0]; symm; change decide _ = true; rw [decide_eq_true_eq]; omega
              · simp only [joinVec_natAdd, natToVec, pairVec, Fin.val_natAdd, hj0]; symm; change decide _ = false; rw [decide_eq_false_iff_not]; omega
              · simp only [joinVec_natAdd, natToVec, pairVec, Fin.val_natAdd, hj0]; symm; change decide _ = false; rw [decide_eq_false_iff_not]; omega
              · simp only [joinVec_natAdd, natToVec, pairVec, Fin.val_natAdd, hj0]; symm; change decide _ = false; rw [decide_eq_false_iff_not]; omega
              · simp only [joinVec_natAdd, natToVec, pairVec, Fin.val_natAdd, hj0]; symm; change decide _ = false; rw [decide_eq_false_iff_not]; omega
          · refine Or.inr (Set.mem_iUnion₂.mpr ⟨12, by decide, zeroVec (6 * t), rfl, ?_⟩)
            funext c
            refine Fin.addCases ?_ ?_ c
            · intro a; have ha := a.isLt
              simp only [joinVec_castAdd, zeroVec, pairVec, Fin.val_castAdd]
              symm; rw [decide_eq_false_iff_not]; omega
            · intro b
              fin_cases b
              · simp only [joinVec_natAdd, natToVec, pairVec, Fin.val_natAdd, hj1]; symm; change decide _ = false; rw [decide_eq_false_iff_not]; omega
              · simp only [joinVec_natAdd, natToVec, pairVec, Fin.val_natAdd, hj1]; symm; change decide _ = false; rw [decide_eq_false_iff_not]; omega
              · simp only [joinVec_natAdd, natToVec, pairVec, Fin.val_natAdd, hj1]; symm; change decide _ = true; rw [decide_eq_true_eq]; omega
              · simp only [joinVec_natAdd, natToVec, pairVec, Fin.val_natAdd, hj1]; symm; change decide _ = true; rw [decide_eq_true_eq]; omega
              · simp only [joinVec_natAdd, natToVec, pairVec, Fin.val_natAdd, hj1]; symm; change decide _ = false; rw [decide_eq_false_iff_not]; omega
              · simp only [joinVec_natAdd, natToVec, pairVec, Fin.val_natAdd, hj1]; symm; change decide _ = false; rw [decide_eq_false_iff_not]; omega
          · refine Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨48, by decide, zeroVec (6 * t),
              S1_subset_S2 (6 * t) rfl, ?_⟩))
            funext c
            refine Fin.addCases ?_ ?_ c
            · intro a; have ha := a.isLt
              simp only [joinVec_castAdd, zeroVec, pairVec, Fin.val_castAdd]
              symm; rw [decide_eq_false_iff_not]; omega
            · intro b
              fin_cases b
              · simp only [joinVec_natAdd, natToVec, pairVec, Fin.val_natAdd, hj2]; symm; change decide _ = false; rw [decide_eq_false_iff_not]; omega
              · simp only [joinVec_natAdd, natToVec, pairVec, Fin.val_natAdd, hj2]; symm; change decide _ = false; rw [decide_eq_false_iff_not]; omega
              · simp only [joinVec_natAdd, natToVec, pairVec, Fin.val_natAdd, hj2]; symm; change decide _ = false; rw [decide_eq_false_iff_not]; omega
              · simp only [joinVec_natAdd, natToVec, pairVec, Fin.val_natAdd, hj2]; symm; change decide _ = false; rw [decide_eq_false_iff_not]; omega
              · simp only [joinVec_natAdd, natToVec, pairVec, Fin.val_natAdd, hj2]; symm; change decide _ = true; rw [decide_eq_true_eq]; omega
              · simp only [joinVec_natAdd, natToVec, pairVec, Fin.val_natAdd, hj2]; symm; change decide _ = true; rw [decide_eq_true_eq]; omega
    · -- Cardinality bound
      have hle := liftSet3_ncard_le (k := 6) (S1 (6 * t)) (S2 (6 * t)) S3 ell6_L1 ell6_L2 ell6_L3
      have h1 := S1_ncard (6 * t)
      have h2 := S2_ncard_le (6 * t)
      have hdiv6 : 6 * t / 2 = 3 * t := by omega
      rw [hdiv6] at h2
      have hl1 : ell6_L1.length = 5 := rfl
      have hl2 : ell6_L2.length = 4 := rfl
      have hl3 : ell6_L3.length = 1 := rfl
      rw [hl1, hl2, hl3, h1] at hle
      nlinarith
    · -- Percolation via cert_ell6
      exact meta3_percolates (S1_subset_S2 (6 * t)) (S1_percolates (6 * t))
        (S2_percolates_mul6 t) hP3 ell6_L1 ell6_L2 ell6_L3 cert_ell6

private def target (d : ℕ) : ℕ :=
  (d * (d ^ 2 + 3 * d + 14) + 23) / 24 + 1

private lemma dvd24_even (m : ℕ) : 24 ∣ (2 * m) * ((2 * m) ^ 2 + 3 * (2 * m) + 14) := by
  have hfac : (2 * m) * ((2 * m) ^ 2 + 3 * (2 * m) + 14) = 4 * (m * (2 * m ^ 2 + 3 * m + 7)) := by
    ring
  rw [hfac]
  have h2 : 2 ∣ m * (2 * m ^ 2 + 3 * m + 7) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * (k + k) ^ 2 + 3 * (k + k) + 7), by ring⟩
    · exact ⟨(2 * k + 1) * (4 * k ^ 2 + 7 * k + 6), by ring⟩
  have h3 : 3 ∣ m * (2 * m ^ 2 + 3 * m + 7) := by
    have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2'
    · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k := ⟨m / 3, by omega⟩
      exact ⟨k * (2 * (3 * k) ^ 2 + 3 * (3 * k) + 7), by ring⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 1 := ⟨m / 3, by omega⟩
      exact ⟨(3 * k + 1) * (6 * k ^ 2 + 7 * k + 4), by ring⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 2 := ⟨m / 3, by omega⟩
      exact ⟨(3 * k + 2) * (6 * k ^ 2 + 11 * k + 7), by ring⟩
  have h6 : 6 ∣ m * (2 * m ^ 2 + 3 * m + 7) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h2 h3
  rcases h6 with ⟨q, hq⟩
  exact ⟨q, by omega⟩

private lemma target_mul_24 (m : ℕ) :
    24 * (target (2 * m) - 1) = (2 * m) * ((2 * m) ^ 2 + 3 * (2 * m) + 14) := by
  unfold target
  rcases dvd24_even m with ⟨q, hq⟩
  rw [hq]
  have hdiv : (24 * q + 23) / 24 = q := by omega
  omega

private lemma target_pos (d : ℕ) : 1 ≤ target d := by
  unfold target; omega

private lemma exists_S4_mul6 : ∀ t : ℕ, ∃ S4 : Set (Fin (6 * t) → Bool),
    S4.ncard ≤ target (6 * t) ∧ Percolates (hypercube (6 * t)) 4 S4 := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    match t with
    | 0 =>
      refine ⟨Set.univ, ?_, percolates_univ 0 4⟩
      simp [Set.ncard_univ, target]
    | 1 =>
      have hdim : 6 * 1 = 0 + 6 := rfl
      rw [hdim]
      refine ⟨liftSet4 (k := 6) Set.univ Set.univ Set.univ Set.univ [] [] [] S4_6_L4, ?_, ?_⟩
      · have hle := liftSet4_ncard_le (n := 0) (k := 6) Set.univ Set.univ Set.univ Set.univ [] [] [] S4_6_L4
        have hu : (Set.univ : Set (Fin 0 → Bool)).ncard = 1 := by simp [Set.ncard_univ]
        have hl4 : S4_6_L4.length = 18 := rfl
        rw [hl4, hu] at hle
        simpa [target] using hle
      · exact meta4_percolates Set.Subset.rfl Set.Subset.rfl
          (percolates_univ 0 1) (percolates_univ 0 2) (percolates_univ 0 3) (percolates_univ 0 4)
          [] [] [] S4_6_L4 cert_S4_6
    | t + 2 =>
      rcases ih t (by omega) with ⟨S4, hcard4, hP4⟩
      rcases exists_S3_mul6 t with ⟨S3, h23, hcard3, hP3⟩
      have hdim : 6 * (t + 2) = 6 * t + 12 := by omega
      rw [hdim]
      refine ⟨liftSet4 (k := 12) (S1 (6 * t)) (S2 (6 * t)) S3 S4 ell12_L1 ell12_L2 ell12_L3 ell12_L4,
        ?_, ?_⟩
      · have hle := liftSet4_ncard_le (k := 12) (S1 (6 * t)) (S2 (6 * t)) S3 S4
          ell12_L1 ell12_L2 ell12_L3 ell12_L4
        have h1 := S1_ncard (6 * t)
        have h2 := S2_ncard_le (6 * t)
        have hl1 : ell12_L1.length = 55 := rfl
        have hl2 : ell12_L2.length = 33 := rfl
        have hl3 : ell12_L3.length = 9 := rfl
        have hl4 : ell12_L4.length = 1 := rfl
        rw [hl1, hl2, hl3, hl4, h1] at hle
        have hstep_arith :
            target (6 * t) + 9 * (6 * t ^ 2 + 3 * t + 1) + 33 * (3 * t + 1) + 55 ≤
              target (6 * t + 12) := by
          have ht1 := target_mul_24 (3 * t)
          have ht2 := target_mul_24 (3 * t + 6)
          have hp1 := target_pos (6 * t)
          have hp2 := target_pos (6 * t + 12)
          have he1 : 2 * (3 * t) = 6 * t := by omega
          have he2 : 2 * (3 * t + 6) = 6 * t + 12 := by omega
          rw [he1] at ht1; rw [he2] at ht2
          have h24 : 24 * (target (6 * t) - 1 + 9 * (6 * t ^ 2 + 3 * t + 1) + 33 * (3 * t + 1) + 55) =
              24 * (target (6 * t + 12) - 1) := by
            nlinarith
          omega
        have hdiv6 : 6 * t / 2 = 3 * t := by omega
        rw [hdiv6] at h2
        nlinarith
      · exact meta4_percolates (S1_subset_S2 (6 * t)) h23
          (S1_percolates (6 * t)) (S2_percolates_mul6 t) hP3 hP4
          ell12_L1 ell12_L2 ell12_L3 ell12_L4 cert_ell12

private lemma arith_lift4 (t : ℕ) :
    target (6 * t) + 3 * (6 * t ^ 2 + 3 * t + 1) + 3 * (3 * t + 1) + 1 ≤ target (6 * t + 4) := by
  have ht1 := target_mul_24 (3 * t)
  have ht2 := target_mul_24 (3 * t + 2)
  have hp1 := target_pos (6 * t)
  have hp2 := target_pos (6 * t + 4)
  have he1 : 2 * (3 * t) = 6 * t := by omega
  have he2 : 2 * (3 * t + 2) = 6 * t + 4 := by omega
  rw [he1] at ht1; rw [he2] at ht2
  have h24 : 24 * (target (6 * t) - 1 + 3 * (6 * t ^ 2 + 3 * t + 1) + 3 * (3 * t + 1) + 1) =
      24 * (target (6 * t + 4) - 1) := by
    nlinarith
  omega

private lemma arith_lift8 (t : ℕ) :
    target (6 * t) + 6 * (6 * t ^ 2 + 3 * t + 1) + 14 * (3 * t + 1) + 14 ≤ target (6 * t + 8) := by
  have ht1 := target_mul_24 (3 * t)
  have ht2 := target_mul_24 (3 * t + 4)
  have hp1 := target_pos (6 * t)
  have hp2 := target_pos (6 * t + 8)
  have he1 : 2 * (3 * t) = 6 * t := by omega
  have he2 : 2 * (3 * t + 4) = 6 * t + 8 := by omega
  rw [he1] at ht1; rw [he2] at ht2
  have h24 : 24 * (target (6 * t) - 1 + 6 * (6 * t ^ 2 + 3 * t + 1) + 14 * (3 * t + 1) + 14) =
      24 * (target (6 * t + 8) - 1) := by
    nlinarith
  omega

private theorem h2_main : OMA.R_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube_R1.H2 := by
  intro d hd heven
  rcases heven with ⟨k, rfl⟩
  have hmod : (k + k) % 6 = 0 ∨ (k + k) % 6 = 2 ∨ (k + k) % 6 = 4 := by omega
  rcases hmod with h0 | h2 | h4
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, k + k = 6 * t := ⟨(k + k) / 6, by omega⟩
    rw [ht]
    rcases exists_S4_mul6 t with ⟨S4, hcard, hP⟩
    exact m_le_of_percolates hP hcard
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, k + k = 6 * t + 8 := ⟨(k + k - 8) / 6, by omega⟩
    rw [ht]
    rcases exists_S4_mul6 t with ⟨S4, hcard4, hP4⟩
    rcases exists_S3_mul6 t with ⟨S3, h23, hcard3, hP3⟩
    refine m_le_of_percolates
      (meta4_percolates (S1_subset_S2 (6 * t)) h23
        (S1_percolates (6 * t)) (S2_percolates_mul6 t) hP3 hP4
        ell8_L1 ell8_L2 ell8_L3 ell8_L4 cert_ell8) ?_
    have hle := liftSet4_ncard_le (k := 8) (S1 (6 * t)) (S2 (6 * t)) S3 S4
      ell8_L1 ell8_L2 ell8_L3 ell8_L4
    have h1 := S1_ncard (6 * t)
    have h2 := S2_ncard_le (6 * t)
    have hdiv6 : 6 * t / 2 = 3 * t := by omega
    rw [hdiv6] at h2
    have hl1 : ell8_L1.length = 14 := rfl
    have hl2 : ell8_L2.length = 14 := rfl
    have hl3 : ell8_L3.length = 6 := rfl
    have hl4 : ell8_L4.length = 1 := rfl
    rw [hl1, hl2, hl3, hl4, h1] at hle
    exact le_trans (by nlinarith) (arith_lift8 t)
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, k + k = 6 * t + 4 := ⟨(k + k - 4) / 6, by omega⟩
    rw [ht]
    rcases exists_S4_mul6 t with ⟨S4, hcard4, hP4⟩
    rcases exists_S3_mul6 t with ⟨S3, h23, hcard3, hP3⟩
    refine m_le_of_percolates
      (meta4_percolates (S1_subset_S2 (6 * t)) h23
        (S1_percolates (6 * t)) (S2_percolates_mul6 t) hP3 hP4
        ell4_L1 ell4_L2 ell4_L3 ell4_L4 cert_ell4) ?_
    have hle := liftSet4_ncard_le (k := 4) (S1 (6 * t)) (S2 (6 * t)) S3 S4
      ell4_L1 ell4_L2 ell4_L3 ell4_L4
    have h1 := S1_ncard (6 * t)
    have h2 := S2_ncard_le (6 * t)
    have hdiv6 : 6 * t / 2 = 3 * t := by omega
    rw [hdiv6] at h2
    have hl1 : ell4_L1.length = 1 := rfl
    have hl2 : ell4_L2.length = 3 := rfl
    have hl3 : ell4_L3.length = 3 := rfl
    have hl4 : ell4_L4.length = 1 := rfl
    rw [hl1, hl2, hl3, hl4, h1] at hle
    exact le_trans (by nlinarith) (arith_lift4 t)

end BootstrapH2Proof

theorem OMA.solution : OMA.R_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube_R1.H2 :=
  BootstrapH2Proof.h2_main
