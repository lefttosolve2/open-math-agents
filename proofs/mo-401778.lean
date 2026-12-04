import OMAStatements.S_mo_401778

namespace CoxeterQuiver

open Matrix Polynomial OMA.S_mo_401778

private theorem pow_entry_eq_zero {n : ℕ} (A : Mat n ℕ) (hA : Ordered A)
    (k : ℕ) (i j : Fin n) (h : j.val < i.val + k) : (A ^ k) i j = 0 := by
  induction k generalizing i j with
  | zero =>
      rw [pow_zero, Matrix.one_apply_ne]
      intro heq
      subst j
      omega
  | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hil : l.val < i.val + k
      · rw [ih i l hil, zero_mul]
      · have hjl : j ≤ l := Fin.le_iff_val_le_val.mpr (by omega)
        rw [hA l j hjl, mul_zero]

private theorem pow_dimension_eq_zero {n : ℕ} (A : Mat n ℕ) (hA : Ordered A) :
    A ^ n = 0 := by
  ext i j
  exact pow_entry_eq_zero A hA n i j (by have := j.isLt; omega)

private theorem entry_le_cartan {n : ℕ} (A : Mat n ℕ) (i j : Fin n) :
    A i j ≤ cartan A i j := by
  rw [cartan, Matrix.sum_apply]
  have hn : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by have := i.isLt; omega)
  simpa only [pow_one] using
    (Finset.single_le_sum (f := fun k : ℕ => (A ^ k) i j) (fun _ _ => Nat.zero_le _) hn)

private theorem cartan_diagonal {n : ℕ} (A : Mat n ℕ) (hA : Ordered A) (i : Fin n) :
    cartan A i i = 1 := by
  rw [cartan, Matrix.sum_apply, Finset.sum_range_succ']
  simp only [pow_zero, Matrix.one_apply_eq, add_eq_right]
  exact Finset.sum_eq_zero fun k _ => pow_entry_eq_zero A hA (k+1) i i (by omega)

private theorem cartan_inverse {n : ℕ} (A : Mat n ℕ) (hA : Ordered A) :
    (integral (cartan A))⁻¹ = 1 - integral A := by
  let castMatrix : Mat n ℕ →+* Mat n ℤ := (Nat.castRingHom ℤ).mapMatrix
  have hc : integral (cartan A) = ∑ k ∈ Finset.range (n+1), (integral A)^k := by
    change castMatrix (∑ k ∈ Finset.range (n+1), A^k) = ∑ k ∈ Finset.range (n+1), (castMatrix A)^k
    simp only [map_sum, map_pow]
  have hz : (integral A)^n = 0 := by
    change (castMatrix A)^n = 0
    rw [← map_pow, pow_dimension_eq_zero A hA, map_zero]
  apply Matrix.inv_eq_right_inv
  rw [hc, geom_sum_mul_neg, pow_succ, hz, zero_mul, sub_zero]

private theorem coxeter_trace {n : ℕ} (A : Mat n ℕ) (hA : Ordered A) :
    (coxeter A).trace =
      (∑ i : Fin n, ∑ j : Fin n, (A i j : ℤ) * (cartan A i j : ℤ)) - n := by
  rw [coxeter, cartan_inverse A hA, sub_mul, one_mul, neg_sub]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, Finset.sum_sub_distrib,
    Matrix.mul_apply, Matrix.transpose_apply, integral, Matrix.map_apply,
    cartan_diagonal A hA, Nat.cast_one, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ, Fintype.card_fin]

private theorem entry_sq_le_trace {n : ℕ} (A : Mat n ℕ) (hA : Ordered A) (i j : Fin n) :
    (A i j : ℤ)^2 ≤ (n : ℤ) + (coxeter A).trace := by
  rw [coxeter_trace A hA, add_sub_cancel]
  have h₁ : (A i j : ℤ)^2 ≤ (A i j : ℤ) * (cartan A i j : ℤ) := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast entry_le_cartan A i j) (by positivity)
  have h₂ : (A i j : ℤ) * (cartan A i j : ℤ) ≤ ∑ l : Fin n, (A i l : ℤ) * (cartan A i l : ℤ) :=
    Finset.single_le_sum (f := fun l => (A i l : ℤ) * (cartan A i l : ℤ))
      (fun l _ => by positivity) (Finset.mem_univ j)
  have h₃ : (∑ l : Fin n, (A i l : ℤ) * (cartan A i l : ℤ)) ≤
      ∑ k : Fin n, ∑ l : Fin n, (A k l : ℤ) * (cartan A k l : ℤ) :=
    Finset.single_le_sum (f := fun k => ∑ l : Fin n, (A k l : ℤ) * (cartan A k l : ℤ))
      (fun k _ => Finset.sum_nonneg fun l _ => by positivity) (Finset.mem_univ i)
  exact h₁.trans (h₂.trans h₃)

theorem realization_entry_bound (p : ℤ[X]) (A : Mat p.natDegree ℕ) (hA : realizes p A)
    (i j : Fin p.natDegree) : A i j ≤ p.natDegree + (p.coeff (p.natDegree - 1)).natAbs := by
  let : Nonempty (Fin p.natDegree) := ⟨i⟩
  have ht := Matrix.trace_eq_neg_charpoly_coeff (coxeter A)
  change (coxeter A).trace = -((polynomial A).coeff (Fintype.card (Fin p.natDegree) - 1)) at ht
  rw [hA.2.2, Fintype.card_fin] at ht
  have hb := entry_sq_le_trace A hA.1 i j
  rw [ht] at hb
  have hc : -(p.coeff (p.natDegree - 1)) ≤ ((p.coeff (p.natDegree - 1)).natAbs : ℤ) := by
    omega
  have hentry : (A i j : ℤ) ≤ (A i j : ℤ)^2 := by
    by_cases hz : A i j = 0
    · simp [hz]
    · have hp : (1 : ℤ) ≤ A i j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      nlinarith
  exact_mod_cast (show (A i j : ℤ) ≤ (p.natDegree : ℤ) + (p.coeff (p.natDegree - 1)).natAbs by
    linarith)

end CoxeterQuiver

namespace CoxeterQuiver

open Matrix Polynomial OMA.S_mo_401778

theorem polynomial_eq_iff_det_samples (p : ℤ[X]) (A : Mat p.natDegree ℕ) (hA : Ordered A) :
    polynomial A = p ↔ ∀ t : Fin (p.natDegree + 1),
      (Matrix.scalar _ (t.val : ℤ) +
        (1 - integral A) * (integral (cartan A))ᵀ).det = p.eval (t.val : ℤ) := by
  have heval (t : ℤ) : (polynomial A).eval t =
      (Matrix.scalar _ t + (1 - integral A) * (integral (cartan A))ᵀ).det := by
    rw [polynomial, Matrix.eval_charpoly, coxeter, cartan_inverse A hA, sub_neg_eq_add]
  constructor
  · intro h t
    rw [← heval, h]
  · intro h
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq (polynomial A) p
      (f := fun t : Fin (p.natDegree + 1) => (t.val : ℤ))
    · intro i j hij
      exact Fin.ext (Int.ofNat.inj hij)
    · intro t
      rw [heval]
      exact h t
    · simp [polynomial]

end CoxeterQuiver


namespace CoxeterQuiver

/-- All length-`k` lists over a given finite alphabet. -/
def listsOver {α : Type} (alphabet : List α) : ℕ → List (List α)
  | 0 => [[]]
  | k + 1 => alphabet.flatMap fun a => (listsOver alphabet k).map (List.cons a)

theorem mem_listsOver {α : Type} (alphabet : List α) (k : ℕ) (xs : List α) :
    xs ∈ listsOver alphabet k ↔ xs.length = k ∧ ∀ x ∈ xs, x ∈ alphabet := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [listsOver]
  | succ k ih =>
      cases xs with
      | nil => simp [listsOver]
      | cons x xs =>
          simp [listsOver, ih, and_assoc, and_left_comm, and_comm]

theorem primrec_listsOver {α : Type} [Primcodable α] :
    Primrec₂ (listsOver : List α → ℕ → List (List α)) := by
  apply Primrec.of_eq (f := fun a : List α × ℕ =>
    a.2.rec (motive := fun _ => List (List α)) [[]]
      (fun _ words => a.1.flatMap fun x => words.map (List.cons x)))
  · refine Primrec.nat_rec' (h := fun (a : List α × ℕ) (s : ℕ × List (List α)) =>
      a.1.flatMap fun x => s.2.map (List.cons x)) Primrec.snd (Primrec.const [[]]) ?_
    unfold Primrec₂
    apply Primrec.list_flatMap (Primrec.fst.comp Primrec.fst)
    unfold Primrec₂
    apply Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    exact Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  · intro a
    induction a.2 with
    | zero => rfl
    | succ k ih =>
        change a.1.flatMap (fun x => (_ : List (List α)).map (List.cons x)) = listsOver a.1 (k + 1)
        rw [ih]
        rfl

def boundedLists (b k : ℕ) : List (List ℕ) := listsOver (List.range b) k

theorem mem_boundedLists (b k : ℕ) (xs : List ℕ) :
    xs ∈ boundedLists b k ↔ xs.length = k ∧ ∀ x ∈ xs, x < b := by
  simp [boundedLists, mem_listsOver]

theorem primrec_boundedLists : Primrec₂ boundedLists :=
  primrec_listsOver.comp (Primrec.list_range.comp Primrec.fst) Primrec.snd

/-- All square matrices of dimension `n` with entries less than `b`, as row lists. -/
def boundedRows (n b : ℕ) : List (List (List ℕ)) :=
  listsOver (boundedLists b n) n

theorem primrec_boundedRows : Primrec₂ boundedRows :=
  primrec_listsOver.comp (primrec_boundedLists.comp Primrec.snd Primrec.fst) Primrec.fst

theorem mem_boundedRows (n b : ℕ) (rows : List (List ℕ)) :
    rows ∈ boundedRows n b ↔
      rows.length = n ∧ ∀ row ∈ rows, row.length = n ∧ ∀ x ∈ row, x < b := by
  simp [boundedRows, mem_listsOver, mem_boundedLists]

open OMA.S_mo_401778

theorem entries_mem_boundedLists {n b : ℕ} (A : Mat n ℕ) (hA : ∀ i j, A i j < b) :
    entries A ∈ boundedLists b (n * n) := by
  rw [mem_boundedLists]
  constructor
  · simp [entries, List.length_flatten, List.sum_ofFn]
  · intro x hx
    simp only [entries, List.mem_flatten, List.mem_ofFn, exists_exists_eq_and] at hx
    obtain ⟨i, j, rfl⟩ := hx
    exact hA i j

theorem matrixRows_mem_boundedRows {n b : ℕ} (A : Mat n ℕ) (hA : ∀ i j, A i j < b) :
    (List.ofFn fun i => List.ofFn (A i)) ∈ boundedRows n b := by
  rw [mem_boundedRows]
  refine ⟨by simp, ?_⟩
  intro row hrow
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
  refine ⟨by simp, ?_⟩
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  exact hA i j

def rowsMatrix (n : ℕ) (rows : List (List ℕ)) : Mat n ℕ :=
  fun i j => (rows.getD i.val []).getD j.val 0

theorem rowsMatrix_entries_lt {n b : ℕ} {rows : List (List ℕ)} (h : rows ∈ boundedRows n b)
    (i j : Fin n) : rowsMatrix n rows i j < b := by
  obtain ⟨hrows, hall⟩ := (mem_boundedRows n b rows).mp h
  have hi : i.val < rows.length := hrows.symm ▸ i.isLt
  have hrow := hall rows[i.val] (List.getElem_mem hi)
  have hj : j.val < rows[i.val].length := hrow.1.symm ▸ j.isLt
  rw [rowsMatrix, List.getD_eq_getElem rows [] hi, List.getD_eq_getElem rows[i.val] 0 hj]
  exact hrow.2 _ (List.getElem_mem hj)

theorem rowsMatrix_roundTrip {n b : ℕ} {rows : List (List ℕ)} (h : rows ∈ boundedRows n b) :
    (List.ofFn fun i => List.ofFn (rowsMatrix n rows i)) = rows := by
  obtain ⟨hrows, hall⟩ := (mem_boundedRows n b rows).mp h
  apply List.ext_getElem (by simp [hrows])
  intro i hi hir
  simp only [List.getElem_ofFn]
  have hrow := hall rows[i] (List.getElem_mem hir)
  apply List.ext_getElem (by simp [hrow.1])
  intro j hj hjr
  simp only [List.getElem_ofFn, rowsMatrix, List.getD_eq_getElem rows [] hir, List.getD_eq_getElem rows[i] 0 hjr]

theorem permutation_mem_boundedLists {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (List.ofFn fun i => (σ i).val) ∈ boundedLists n n := by
  simp [mem_boundedLists, List.mem_ofFn]

end CoxeterQuiver


namespace CoxeterQuiver

open OMA.S_mo_401778

def Move {n : ℕ} (U V : Mat n ℕ) : Prop :=
  (∃ σ : Equiv.Perm (Fin n), ∀ i j, V i j = U (σ i) (σ j)) ∨
    (∃ v, ((∀ w, U v w = 0) ∨ (∀ w, U w v = 0)) ∧
      ∀ i j, V i j = if i = v ∨ j = v then U j i else U i j)

def Bounded {n : ℕ} (b : ℕ) (A : Mat n ℕ) : Prop :=
  ∀ i j, A i j ≤ b

theorem Move.bounded {n b : ℕ} {U V : Mat n ℕ} (h : Move U V)
    (hU : Bounded b U) : Bounded b V := by
  intro i j
  rcases h with ⟨σ, hσ⟩ | ⟨v, _, hv⟩
  · rw [hσ]
    exact hU _ _
  · rw [hv]
    split <;> apply hU

theorem Move.symm {n : ℕ} {U V : Mat n ℕ} (h : Move U V) : Move V U := by
  rcases h with ⟨σ, hσ⟩ | ⟨v, hzero, hv⟩
  · left
    exact ⟨σ.symm, fun i j => by simp [hσ]⟩
  · right
    refine ⟨v, ?_, ?_⟩
    · rcases hzero with hrow | hcol
      · right
        intro w
        simpa [hv] using hrow w
      · left
        intro w
        simpa [hv] using hcol w
    · intro i j
      by_cases h : i = v ∨ j = v
      · have h' : j = v ∨ i = v := h.symm
        simp [h, hv j i, h']
      · simp [h, hv i j]

def BoundedMatrix (n b : ℕ) := {A : Mat n ℕ // Bounded b A}

/-- Each vertex of the search graph has finitely many choices for each entry. -/
def boundedMatrixEquiv (n b : ℕ) :
    BoundedMatrix n b ≃ (Fin n → Fin n → Fin (b + 1)) where
  toFun A i j := ⟨A.val i j, Nat.lt_succ_of_le (A.property i j)⟩
  invFun A := ⟨fun i j => (A i j).val, fun i j => Nat.le_of_lt_succ (A i j).isLt⟩
  left_inv A := Subtype.ext rfl
  right_inv A := by
    funext i j
    exact Fin.ext rfl

def boundedMove {n b : ℕ} (U V : BoundedMatrix n b) : Prop := Move U.val V.val

theorem sameClass_iff_bounded {n b : ℕ} (A B : BoundedMatrix n b) :
    sameClass A.val B.val ↔ Relation.ReflTransGen boundedMove A B := by
  constructor
  · intro h
    change Relation.ReflTransGen Move A.val B.val at h
    suffices liftPath : ∀ {V : Mat n ℕ}, Relation.ReflTransGen Move A.val V →
        ∃ V' : BoundedMatrix n b, V'.val = V ∧ Relation.ReflTransGen boundedMove A V' by
      obtain ⟨V', heq, h'⟩ := liftPath h
      have he : V' = B := Subtype.ext heq
      exact he ▸ h'
    intro V hV
    induction hV with
    | refl => exact ⟨A, rfl, .refl⟩
    | tail _ hstep ih =>
        obtain ⟨U', rfl, hU'⟩ := ih
        exact ⟨⟨_, hstep.bounded U'.property⟩, rfl, hU'.tail hstep⟩
  · exact Relation.ReflTransGen.lift Subtype.val (fun _ _ h => h) A B

end CoxeterQuiver


namespace CoxeterQuiver

/-- Test reachability by intersecting the successor-closed subsets containing the start. -/
def reachableByClosedSets {α : Type} [DecidableEq α] (vertices : List α)
    (edge : α → α → Bool) (start target : α) : Bool :=
  vertices.sublists'.all fun chosen =>
    !(chosen.contains start &&
      vertices.all (fun u => vertices.all (fun v =>
        !(chosen.contains u && edge u v) || chosen.contains v))) ||
      chosen.contains target

theorem reachableByClosedSets_iff {α : Type} [DecidableEq α] (vertices : List α)
    (edge : α → α → Bool) (start target : α) (hstart : start ∈ vertices) :
    reachableByClosedSets vertices edge start target = true ↔
      Relation.ReflTransGen (fun u v =>
        u ∈ vertices ∧ v ∈ vertices ∧ edge u v = true) start target := by
  classical
  let step := fun u v => u ∈ vertices ∧ v ∈ vertices ∧ edge u v = true
  have hspec : reachableByClosedSets vertices edge start target = true ↔
      ∀ chosen ∈ vertices.sublists', start ∈ chosen →
        (∀ u v, step u v → u ∈ chosen → v ∈ chosen) → target ∈ chosen := by
    simp [reachableByClosedSets, List.all_eq_true, step, imp_iff_or_not]
    grind
  rw [hspec]
  constructor
  · intro h
    let chosen := vertices.filter fun v => decide (Relation.ReflTransGen step start v)
    have hmem (v : α) : v ∈ chosen ↔ v ∈ vertices ∧ Relation.ReflTransGen step start v := by
      simp [chosen]
    apply ((hmem target).mp ?_).2
    apply h chosen (List.mem_sublists'.mpr List.filter_sublist)
      ((hmem start).mpr ⟨hstart, Relation.ReflTransGen.refl⟩)
    intro u v huv hu
    exact (hmem v).mpr ⟨huv.2.1, ((hmem u).mp hu).2.tail huv⟩
  · intro path chosen _ hs hclosed
    clear hspec
    induction path with
    | refl => exact hs
    | tail _ hstep ih => exact hclosed _ _ hstep ih

theorem primrec_sublists {α : Type} [Primcodable α] :
    Primrec (List.sublists' : List α → List (List α)) := by
  apply Primrec.of_eq (f := fun l : List α =>
    l.foldr (fun a tails => tails ++ tails.map (List.cons a)) [[]])
  · refine Primrec.list_foldr (h := fun _ (s : α × List (List α)) =>
      s.2 ++ s.2.map (List.cons s.1)) Primrec.id (Primrec.const [[]]) ?_
    unfold Primrec₂
    apply Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
    apply Primrec.list_map (Primrec.snd.comp Primrec.snd)
    unfold Primrec₂
    exact Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      Primrec.snd
  · intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [List.sublists'_cons, ih]

private theorem primrec_all {α β : Type} [Primcodable α] [Primcodable β]
    {l : α → List β} {f : α → β → Bool} (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec (fun a => (l a).all (f a)) := by
  apply Primrec.of_eq (f := fun a => (l a).foldr (fun b acc => f a b && acc) true)
  · refine Primrec.list_foldr (h := fun a (s : β × Bool) => f a s.1 && s.2)
      hl (Primrec.const true) ?_
    exact (Primrec.dom_bool₂ Bool.and).comp
      (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  · intro a
    induction l a with
    | nil => rfl
    | cons b tail ih => simp [List.all_cons, ih]

private theorem primrec_contains {α : Type} [Primcodable α] [DecidableEq α] :
    Primrec₂ (List.contains : List α → α → Bool) := by
  have hp := (Primrec.eq (α := α)).exists_mem_list
  exact hp.decide.of_eq fun l a => by
    apply Bool.eq_iff_iff.mpr
    simp

theorem primrec_reachableByClosedSets {α γ : Type} [Primcodable α] [Primcodable γ]
    [DecidableEq α] {vertices : γ → List α} {edge : γ → α → α → Bool}
    {start target : γ → α} (hv : Primrec vertices)
    (he : Primrec (fun p : (γ × α) × α => edge p.1.1 p.1.2 p.2))
    (hs : Primrec start) (ht : Primrec target) :
    Primrec (fun g => reachableByClosedSets (vertices g) (edge g) (start g) (target g)) := by
  unfold reachableByClosedSets
  apply primrec_all (primrec_sublists.comp hv)
  unfold Primrec₂
  apply (Primrec.dom_bool₂ Bool.or).comp
  · apply (Primrec.dom_bool Bool.not).comp
    apply (Primrec.dom_bool₂ Bool.and).comp
    · exact primrec_contains.comp Primrec.snd (hs.comp Primrec.fst)
    · apply primrec_all (hv.comp Primrec.fst)
      unfold Primrec₂
      apply primrec_all (hv.comp (Primrec.fst.comp Primrec.fst))
      unfold Primrec₂
      apply (Primrec.dom_bool₂ Bool.or).comp
      · apply (Primrec.dom_bool Bool.not).comp
        apply (Primrec.dom_bool₂ Bool.and).comp
        · exact primrec_contains.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.fst)
        · exact he.comp ((Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)
      · exact primrec_contains.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  · exact primrec_contains.comp Primrec.snd (ht.comp Primrec.fst)

end CoxeterQuiver

namespace CoxeterQuiver

open OMA.S_mo_401778

def matrixRows {n : ℕ} (A : Mat n ℕ) : List (List ℕ) :=
  List.ofFn fun i => List.ofFn (A i)

def readEntry (rows : List (List ℕ)) (i j : ℕ) : ℕ :=
  (rows.getD i []).getD j 0

@[simp] theorem readEntry_matrixRows {n : ℕ} (A : Mat n ℕ) (i j : Fin n) :
    readEntry (matrixRows A) i.val j.val = A i j := by
  simp [readEntry, matrixRows, List.getD, i.isLt, j.isLt]

def reflectsAt (n : ℕ) (U V : List (List ℕ)) (v : ℕ) : Bool :=
  let vertices := List.range n
  (vertices.all (fun w => readEntry U v w == 0) ||
    vertices.all (fun w => readEntry U w v == 0)) &&
    vertices.all (fun i => vertices.all (fun j =>
      readEntry V i j == bif i == v || j == v then readEntry U j i else readEntry U i j))

theorem reflectsAt_iff {n : ℕ} (U V : Mat n ℕ) (v : Fin n) :
    reflectsAt n (matrixRows U) (matrixRows V) v.val = true ↔
      ((∀ w, U v w = 0) ∨ (∀ w, U w v = 0)) ∧
        ∀ i j, V i j = if i = v ∨ j = v then U j i else U i j := by
  have hall (p : ℕ → Bool) : (List.range n).all p = true ↔ ∀ i : Fin n, p i.val = true := by
    simp only [List.all_eq_true, List.mem_range]
    exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i, hi⟩⟩
  simp only [reflectsAt, Bool.and_eq_true, Bool.or_eq_true, hall, readEntry_matrixRows, beq_iff_eq, Bool.cond_eq_ite]
  simp only [Fin.val_inj]

theorem primrec_readEntry :
    Primrec (fun p : (List (List ℕ) × ℕ) × ℕ => readEntry p.1.1 p.1.2 p.2) :=
  (Primrec.list_getD 0).comp
    ((Primrec.list_getD []).comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst)) Primrec.snd

private theorem primrec_read {α : Type} [Primcodable α]
    {rows : α → List (List ℕ)} {i j : α → ℕ}
    (hr : Primrec rows) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun a => readEntry (rows a) (i a) (j a)) :=
  primrec_readEntry.comp ((hr.pair hi).pair hj)

theorem primrec_reflectsAt :
    Primrec (fun p : ℕ × List (List ℕ) × List (List ℕ) × ℕ =>
      reflectsAt p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let Params := ℕ × List (List ℕ) × List (List ℕ) × ℕ
  let vertices : Primrec (fun p : Params => List.range p.1) :=
    Primrec.list_range.comp Primrec.fst
  let source : Primrec (fun p : Params => p.2.1) := Primrec.fst.comp Primrec.snd
  let target : Primrec (fun p : Params => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  let pivot : Primrec (fun p : Params => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  unfold reflectsAt
  apply (Primrec.dom_bool₂ Bool.and).comp
  · apply (Primrec.dom_bool₂ Bool.or).comp
    · apply primrec_all vertices
      unfold Primrec₂
      exact Primrec.beq.comp
        (primrec_read (source.comp Primrec.fst) (pivot.comp Primrec.fst) Primrec.snd)
        (Primrec.const 0)
    · apply primrec_all vertices
      unfold Primrec₂
      exact Primrec.beq.comp
        (primrec_read (source.comp Primrec.fst) Primrec.snd (pivot.comp Primrec.fst))
        (Primrec.const 0)
  · apply primrec_all vertices
    unfold Primrec₂
    apply primrec_all (vertices.comp Primrec.fst)
    unfold Primrec₂
    let params : Primrec (fun p : (Params × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
    let row : Primrec (fun p : (Params × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
    apply Primrec.beq.comp (primrec_read (target.comp params) row Primrec.snd)
    apply Primrec.cond
    · exact (Primrec.dom_bool₂ Bool.or).comp
        (Primrec.beq.comp row (pivot.comp params))
        (Primrec.beq.comp Primrec.snd (pivot.comp params))
    · exact primrec_read (source.comp params) Primrec.snd row
    · exact primrec_read (source.comp params) row Primrec.snd

end CoxeterQuiver

namespace CoxeterQuiver

open OMA.S_mo_401778

def permutedBy (n : ℕ) (U V : List (List ℕ)) (p : List ℕ) : Bool :=
  let vertices := List.range n
  let image := fun i => p.getD i 0
  vertices.all (fun i => image i < n) &&
  vertices.all (fun i => vertices.all (fun j => !(image i == image j) || i == j)) &&
  vertices.all (fun i => vertices.all (fun j =>
    readEntry V i j == readEntry U (image i) (image j)))

def permutes (n : ℕ) (U V candidates : List (List ℕ)) : Bool :=
  candidates.any (permutedBy n U V)

theorem permutes_iff {n : ℕ} (U V : Mat n ℕ) (candidates : List (List ℕ))
    (hcomplete : ∀ σ : Equiv.Perm (Fin n), (List.ofFn fun i => (σ i).val) ∈ candidates) :
    permutes n (matrixRows U) (matrixRows V) candidates = true ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i j, V i j = U (σ i) (σ j) := by
  classical
  have hall (p : ℕ → Bool) : (List.range n).all p = true ↔ ∀ i : Fin n, p i.val = true := by
    simp only [List.all_eq_true, List.mem_range]
    exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i, hi⟩⟩
  have hs (p : List ℕ) : permutedBy n (matrixRows U) (matrixRows V) p = true ↔
      (∀ i : Fin n, p.getD i.val 0 < n) ∧
      (∀ i j : Fin n, p.getD i.val 0 = p.getD j.val 0 → i = j) ∧
      (∀ i j : Fin n, V i j = readEntry (matrixRows U) (p.getD i.val 0) (p.getD j.val 0)) := by
    simp [permutedBy, hall, Fin.val_inj, imp_iff_or_not, and_assoc, or_comm]
  rw [permutes, List.any_eq_true]
  constructor
  · rintro ⟨p, _, hp⟩
    obtain ⟨hbound, hinj, hentry⟩ := (hs p).mp hp
    let f : Fin n → Fin n := fun i => ⟨p.getD i.val 0, hbound i⟩
    have hf : Function.Injective f := fun i j h => hinj i j (congrArg Fin.val h)
    let σ := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
    refine ⟨σ, fun i j => (hentry i j).trans ?_⟩
    exact readEntry_matrixRows U (f i) (f j)
  · rintro ⟨σ, hσ⟩
    let p : List ℕ := List.ofFn fun i => (σ i).val
    have hp (i : Fin n) : p.getD i.val 0 = (σ i).val := by
      simp [p, List.getD, i.isLt]
    refine ⟨p, hcomplete σ, (hs p).mpr ⟨fun i => hp i ▸ (σ i).isLt, ?_, ?_⟩⟩
    · intro i j hij
      exact σ.injective (Fin.ext ((hp i).symm.trans (hij.trans (hp j))))
    · intro i j
      rw [hp i, hp j, readEntry_matrixRows, hσ]

def quiverMove (n : ℕ) (U V candidates : List (List ℕ)) : Bool :=
  permutes n U V candidates || (List.range n).any (reflectsAt n U V)

theorem quiverMove_iff {n : ℕ} (U V : Mat n ℕ) (candidates : List (List ℕ))
    (hcomplete : ∀ σ : Equiv.Perm (Fin n), (List.ofFn fun i => (σ i).val) ∈ candidates) :
    quiverMove n (matrixRows U) (matrixRows V) candidates = true ↔
      (∃ σ : Equiv.Perm (Fin n), ∀ i j, V i j = U (σ i) (σ j)) ∨
      (∃ v, ((∀ w, U v w = 0) ∨ (∀ w, U w v = 0)) ∧
        ∀ i j, V i j = if i = v ∨ j = v then U j i else U i j) := by
  rw [quiverMove, Bool.or_eq_true, permutes_iff U V candidates hcomplete]
  apply or_congr_right
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v, hv, h⟩
    let i : Fin n := ⟨v, List.mem_range.mp hv⟩
    exact ⟨i, (reflectsAt_iff U V i).mp h⟩
  · rintro ⟨i, h⟩
    exact ⟨i.val, List.mem_range.mpr i.isLt, (reflectsAt_iff U V i).mpr h⟩

end CoxeterQuiver

namespace CoxeterQuiver

private theorem primrec_any {α β : Type} [Primcodable α] [Primcodable β]
    {l : α → List β} {f : α → β → Bool} (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec (fun a => (l a).any (f a)) := by
  have hnot : Primrec₂ (fun a b => !(f a b)) :=
    (Primrec.dom_bool Bool.not).comp hf
  refine ((Primrec.dom_bool Bool.not).comp (primrec_all hl hnot)).of_eq ?_
  intro a
  induction l a with
  | nil => rfl
  | cons b tail ih => simp [List.all_cons, List.any_cons, ← ih]

theorem primrec_permutedBy :
    Primrec (fun p : ℕ × List (List ℕ) × List (List ℕ) × List ℕ =>
      permutedBy p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let Params := ℕ × List (List ℕ) × List (List ℕ) × List ℕ
  let vertices : Primrec (fun p : Params => List.range p.1) :=
    Primrec.list_range.comp Primrec.fst
  let source : Primrec (fun p : Params => p.2.1) := Primrec.fst.comp Primrec.snd
  let target : Primrec (fun p : Params => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  let permutation : Primrec (fun p : Params => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  let params : Primrec (fun p : (Params × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  let row : Primrec (fun p : (Params × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  let imageRow := (Primrec.list_getD 0).comp (permutation.comp params) row
  let imageCol := (Primrec.list_getD 0).comp (permutation.comp params) Primrec.snd
  unfold permutedBy
  apply (Primrec.dom_bool₂ Bool.and).comp
  · apply (Primrec.dom_bool₂ Bool.and).comp
    · apply primrec_all vertices
      unfold Primrec₂
      exact Primrec.nat_lt.decide.comp
        ((Primrec.list_getD 0).comp (permutation.comp Primrec.fst) Primrec.snd)
        (Primrec.fst.comp Primrec.fst)
    · apply primrec_all vertices
      unfold Primrec₂
      apply primrec_all (vertices.comp Primrec.fst)
      unfold Primrec₂
      exact (Primrec.dom_bool₂ Bool.or).comp
        ((Primrec.dom_bool Bool.not).comp (Primrec.beq.comp imageRow imageCol))
        (Primrec.beq.comp row Primrec.snd)
  · apply primrec_all vertices
    unfold Primrec₂
    apply primrec_all (vertices.comp Primrec.fst)
    unfold Primrec₂
    exact Primrec.beq.comp (primrec_read (target.comp params) row Primrec.snd)
      (primrec_read (source.comp params) imageRow imageCol)

theorem primrec_quiverMove :
    Primrec (fun p : ℕ × List (List ℕ) × List (List ℕ) × List (List ℕ) =>
      quiverMove p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let Params := ℕ × List (List ℕ) × List (List ℕ) × List (List ℕ)
  let dimension : Primrec (fun p : Params => p.1) := Primrec.fst
  let source : Primrec (fun p : Params => p.2.1) := Primrec.fst.comp Primrec.snd
  let target : Primrec (fun p : Params => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have rearrange {β : Type} [Primcodable β] : Primrec (fun p : Params × β => (p.1.1, p.1.2.1, p.1.2.2.1, p.2)) :=
    (dimension.comp Primrec.fst).pair
      ((source.comp Primrec.fst).pair ((target.comp Primrec.fst).pair Primrec.snd))
  unfold quiverMove permutes
  apply (Primrec.dom_bool₂ Bool.or).comp
  · apply primrec_any (f := fun (p : Params) l => permutedBy p.1 p.2.1 p.2.2.1 l)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    unfold Primrec₂
    exact primrec_permutedBy.comp rearrange
  · apply primrec_any (Primrec.list_range.comp dimension)
    unfold Primrec₂
    exact primrec_reflectsAt.comp rearrange

end CoxeterQuiver

namespace CoxeterQuiver

open OMA.S_mo_401778

def boundedQuiverSearch (n b : ℕ) (U V : List (List ℕ)) : Bool :=
  reachableByClosedSets (boundedRows n (b + 1))
    (fun P Q => quiverMove n P Q (boundedLists n n)) U V

theorem boundedQuiverSearch_iff {n b : ℕ} (U V : BoundedMatrix n b) :
    boundedQuiverSearch n b (matrixRows U.val) (matrixRows V.val) = true ↔
      sameClass U.val V.val := by
  let vertices := boundedRows n (b + 1)
  have hvertex (A : BoundedMatrix n b) : matrixRows A.val ∈ vertices :=
    matrixRows_mem_boundedRows A.val (fun i j => Nat.lt_succ_of_le (A.property i j))
  let step := fun P Q => P ∈ vertices ∧ Q ∈ vertices ∧
    quiverMove n P Q (boundedLists n n) = true
  have move_iff (A B : Mat n ℕ) :
      quiverMove n (matrixRows A) (matrixRows B) (boundedLists n n) = true ↔ Move A B :=
    quiverMove_iff A B _ permutation_mem_boundedLists
  have decode_encode (A : Mat n ℕ) : rowsMatrix n (matrixRows A) = A := by
    funext i j
    exact readEntry_matrixRows A i j
  refine (reachableByClosedSets_iff vertices _ _ _ (hvertex U)).trans ?_
  change Relation.ReflTransGen step (matrixRows U.val) (matrixRows V.val) ↔ _
  constructor
  · intro h
    have hstep : step ≤ (fun P Q => Move (rowsMatrix n P) (rowsMatrix n Q)) := by
      intro P Q hPQ
      have hP : matrixRows (rowsMatrix n P) = P := rowsMatrix_roundTrip hPQ.1
      have hQ : matrixRows (rowsMatrix n Q) = Q := rowsMatrix_roundTrip hPQ.2.1
      apply (move_iff _ _).mp
      rw [hP, hQ]
      exact hPQ.2.2
    have hc := Relation.ReflTransGen.lift (rowsMatrix n) hstep _ _ h
    rw [Function.onFun, decode_encode, decode_encode] at hc
    exact hc
  · intro h
    have hstep : boundedMove ≤ (fun A B : BoundedMatrix n b => step (matrixRows A.val) (matrixRows B.val)) := by
      intro A B hAB
      exact ⟨hvertex A, hvertex B, (move_iff _ _).mpr hAB⟩
    exact Relation.ReflTransGen.lift (fun A : BoundedMatrix n b => matrixRows A.val) hstep U V
      ((sameClass_iff_bounded U V).mp h)

theorem primrec_boundedQuiverSearch :
    Primrec (fun p : ℕ × ℕ × List (List ℕ) × List (List ℕ) =>
      boundedQuiverSearch p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let Params := ℕ × ℕ × List (List ℕ) × List (List ℕ)
  let dimension : Primrec (fun p : Params => p.1) := Primrec.fst
  have vertices : Primrec (fun p : Params => boundedRows p.1 (p.2.1 + 1)) :=
    primrec_boundedRows.comp dimension (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
  have edge : Primrec (fun p : (Params × List (List ℕ)) × List (List ℕ) =>
      quiverMove p.1.1.1 p.1.2 p.2 (boundedLists p.1.1.1 p.1.1.1)) := by
    let params : Primrec (fun p : (Params × List (List ℕ)) × List (List ℕ) => p.1.1) :=
      Primrec.fst.comp Primrec.fst
    let n : Primrec (fun p : (Params × List (List ℕ)) × List (List ℕ) => p.1.1.1) :=
      dimension.comp params
    have candidates : Primrec (fun p : (Params × List (List ℕ)) × List (List ℕ) =>
        boundedLists p.1.1.1 p.1.1.1) := primrec_boundedLists.comp n n
    have assemble : Primrec (fun p : (Params × List (List ℕ)) × List (List ℕ) =>
        (p.1.1.1, p.1.2, p.2, boundedLists p.1.1.1 p.1.1.1)) :=
      n.pair ((Primrec.snd.comp Primrec.fst).pair (Primrec.snd.pair candidates))
    have composed := Primrec.comp primrec_quiverMove assemble
    exact composed
  exact primrec_reachableByClosedSets (start := fun p : Params => p.2.2.1)
    (target := fun p : Params => p.2.2.2) vertices edge
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

end CoxeterQuiver

namespace CoxeterQuiver

open OMA.S_mo_401778

def orderedRows (n : ℕ) (rows : List (List ℕ)) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j => !(j ≤ i) || readEntry rows i j == 0

def connectedRows (n : ℕ) (rows : List (List ℕ)) : Bool :=
  let vertices := List.range n
  (0 < n) && vertices.sublists'.all fun cut =>
    cut.isEmpty || vertices.all cut.contains ||
    cut.any (fun i => vertices.any (fun j =>
      !cut.contains j && (!(readEntry rows i j == 0) || !(readEntry rows j i == 0))))

theorem orderedRows_iff {n : ℕ} (A : Mat n ℕ) :
    orderedRows n (matrixRows A) = true ↔ Ordered A := by
  have hall (p : ℕ → Bool) : (List.range n).all p = true ↔ ∀ i : Fin n, p i.val = true := by
    simp only [List.all_eq_true, List.mem_range]
    exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i, hi⟩⟩
  simp [orderedRows, hall, Ordered, imp_iff_or_not, or_comm]

theorem connectedRows_iff {n : ℕ} (A : Mat n ℕ) :
    connectedRows n (matrixRows A) = true ↔ Connected A := by
  classical
  let vertices := List.range n
  have hspec : connectedRows n (matrixRows A) = true ↔
      0 < n ∧ ∀ cut, List.Sublist cut vertices → cut ≠ [] → (∃ j : Fin n, j.val ∉ cut) →
        ∃ i j : Fin n, i.val ∈ cut ∧ j.val ∉ cut ∧ (A i j ≠ 0 ∨ A j i ≠ 0) := by
    simp only [connectedRows, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.any_eq_true, List.mem_sublists', List.isEmpty_iff,
      List.contains_iff_mem, Bool.not_eq_true', beq_eq_false_iff_ne, List.mem_range]
    constructor
    · rintro ⟨hn, H⟩
      refine ⟨hn, ?_⟩
      rintro cut hcut hne ⟨j, hj⟩
      rcases H cut hcut with (hempty | hfull) | ⟨i, hi, k, hk, hnk, he⟩
      · exact (hne hempty).elim
      · exact (hj (hfull j.val j.isLt)).elim
      · let ii : Fin n := ⟨i, List.mem_range.mp (hcut.subset hi)⟩
        let kk : Fin n := ⟨k, hk⟩
        change readEntry (matrixRows A) ii.val kk.val ≠ 0 ∨
          readEntry (matrixRows A) kk.val ii.val ≠ 0 at he
        exact ⟨ii, kk, hi, by simpa using hnk, by simpa only [readEntry_matrixRows] using he⟩
    · rintro ⟨hn, H⟩
      refine ⟨hn, ?_⟩
      intro cut hcut
      by_cases hne : cut = []
      · exact Or.inl (Or.inl hne)
      by_cases hfull : ∀ j : ℕ, j < n → j ∈ cut
      · exact Or.inl (Or.inr hfull)
      · push Not at hfull
        obtain ⟨k, hk, hnk⟩ := hfull
        obtain ⟨i, j, hi, hj, he⟩ := H cut hcut hne ⟨⟨k, hk⟩, hnk⟩
        exact Or.inr ⟨i.val, hi, j.val, j.isLt, by simpa using hj, by simpa only [readEntry_matrixRows] using he⟩
  rw [hspec]
  constructor
  · rintro ⟨hn, H⟩
    refine ⟨hn, ?_⟩
    intro s hne hproper
    let cut := vertices.filter (fun i => decide (∃ j ∈ s, (j : Fin n).val = i))
    have hcut : List.Sublist cut vertices := List.filter_sublist
    have mem_cut (i : Fin n) : i.val ∈ cut ↔ i ∈ s := by
      simp [cut, vertices, i.isLt, Fin.val_inj]
    have hnonempty : cut ≠ [] := by
      obtain ⟨i, hi⟩ := hne
      have := (mem_cut i).mpr hi
      aesop
    have hmiss : ∃ j : Fin n, j.val ∉ cut := by
      by_contra! h
      exact hproper (Finset.eq_univ_of_forall (fun i => (mem_cut i).mp (h i)))
    obtain ⟨i, j, hi, hj, he⟩ := H cut hcut hnonempty hmiss
    exact ⟨i, (mem_cut i).mp hi, j, fun h => hj ((mem_cut j).mpr h), he⟩
  · rintro ⟨hn, H⟩
    refine ⟨hn, ?_⟩
    rintro cut hcut hne ⟨j, hj⟩
    let s := (Finset.univ : Finset (Fin n)).filter (fun i => i.val ∈ cut)
    have mem_s (i : Fin n) : i ∈ s ↔ i.val ∈ cut := by simp [s]
    have hnonempty : s.Nonempty := by
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil cut hne
      let k : Fin n := ⟨i, List.mem_range.mp (hcut.subset hi)⟩
      exact ⟨k, (mem_s k).mpr hi⟩
    have hproper : s ≠ Finset.univ := by
      intro hs
      exact hj ((mem_s j).mp (hs.symm ▸ Finset.mem_univ j))
    obtain ⟨i, hi, k, hk, he⟩ := H s hnonempty hproper
    exact ⟨i, k, (mem_s i).mp hi, fun h => hk ((mem_s k).mpr h), he⟩

end CoxeterQuiver

namespace CoxeterQuiver

theorem primrec_orderedRows : Primrec₂ orderedRows := by
  let Params := ℕ × List (List ℕ)
  let vertices : Primrec (fun p : Params => List.range p.1) :=
    Primrec.list_range.comp Primrec.fst
  unfold Primrec₂ orderedRows
  apply primrec_all vertices
  unfold Primrec₂
  apply primrec_all (vertices.comp Primrec.fst)
  unfold Primrec₂
  let params : Primrec (fun p : (Params × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  let row : Primrec (fun p : (Params × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  apply (Primrec.dom_bool₂ Bool.or).comp
  · exact (Primrec.dom_bool Bool.not).comp (Primrec.nat_le.decide.comp Primrec.snd row)
  · exact Primrec.beq.comp (primrec_read (Primrec.snd.comp params) row Primrec.snd)
      (Primrec.const 0)

private theorem primrec_isEmpty {α : Type} [Primcodable α] :
    Primrec (List.isEmpty : List α → Bool) :=
  (Primrec.beq.comp Primrec.list_length (Primrec.const 0)).of_eq fun l => by cases l <;> rfl

theorem primrec_connectedRows : Primrec₂ connectedRows := by
  let Params := ℕ × List (List ℕ)
  let vertices : Primrec (fun p : Params => List.range p.1) :=
    Primrec.list_range.comp Primrec.fst
  unfold Primrec₂ connectedRows
  apply (Primrec.dom_bool₂ Bool.and).comp
  · exact Primrec.nat_lt.decide.comp (Primrec.const 0) Primrec.fst
  · apply primrec_all (primrec_sublists.comp vertices)
    unfold Primrec₂
    apply (Primrec.dom_bool₂ Bool.or).comp
    · apply (Primrec.dom_bool₂ Bool.or).comp (primrec_isEmpty.comp Primrec.snd)
      apply primrec_all (vertices.comp Primrec.fst)
      unfold Primrec₂
      exact primrec_contains.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
    · apply primrec_any Primrec.snd
      unfold Primrec₂
      apply primrec_any (vertices.comp (Primrec.fst.comp Primrec.fst))
      unfold Primrec₂
      let Context := ((Params × List ℕ) × ℕ) × ℕ
      let pair : Primrec (fun p : Context => p.1.1) := Primrec.fst.comp Primrec.fst
      let row : Primrec (fun p : Context => p.1.2) := Primrec.snd.comp Primrec.fst
      let matrix : Primrec (fun p : Context => p.1.1.1.2) :=
        Primrec.snd.comp (Primrec.fst.comp pair)
      let cut : Primrec (fun p : Context => p.1.1.2) := Primrec.snd.comp pair
      apply (Primrec.dom_bool₂ Bool.and).comp
      · exact (Primrec.dom_bool Bool.not).comp (primrec_contains.comp cut Primrec.snd)
      · apply (Primrec.dom_bool₂ Bool.or).comp
        · exact (Primrec.dom_bool Bool.not).comp
            (Primrec.beq.comp (primrec_read matrix row Primrec.snd) (Primrec.const 0))
        · exact (Primrec.dom_bool Bool.not).comp
            (Primrec.beq.comp (primrec_read matrix Primrec.snd row) (Primrec.const 0))

end CoxeterQuiver

namespace CoxeterQuiver

open Matrix OMA.S_mo_401778

def sumRangeNat (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  (List.range n).foldr (fun i acc => f i + acc) 0

theorem sumRangeNat_eq_sum (n : ℕ) (f : ℕ → ℕ) :
    sumRangeNat n f = ∑ i ∈ Finset.range n, f i := by
  have fold_add (l : List ℕ) (a : ℕ) :
      l.foldr (fun i acc => f i + acc) a = l.foldr (fun i acc => f i + acc) 0 + a := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih, Nat.add_assoc]
  induction n with
  | zero => simp [sumRangeNat]
  | succ n ih =>
      rw [sumRangeNat, List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil,
        Nat.add_zero, fold_add, ← sumRangeNat, ih, Finset.sum_range_succ]

private theorem primrec_sumRangeNat {α : Type} [Primcodable α]
    {n : α → ℕ} {f : α → ℕ → ℕ} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec (fun a => sumRangeNat (n a) (f a)) := by
  unfold sumRangeNat
  refine Primrec.list_foldr (h := fun a (s : ℕ × ℕ) => f a s.1 + s.2)
    (Primrec.list_range.comp hn) (Primrec.const 0) ?_
  exact (Primrec.nat_add.comp (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)).to₂

def tabRows (n : ℕ) (f : ℕ → ℕ → ℕ) : List (List ℕ) :=
  (List.range n).map fun i => (List.range n).map (f i)

theorem tabRows_eq_matrixRows (n : ℕ) (f : ℕ → ℕ → ℕ) :
    tabRows n f = matrixRows (fun i j : Fin n => f i.val j.val) := by
  apply List.ext_getElem (by simp [tabRows, matrixRows])
  intro i hi hj
  simp only [tabRows, matrixRows, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  apply List.ext_getElem (by simp)
  intro j hj₁ hj₂
  simp

private theorem primrec_tabRows {α : Type} [Primcodable α]
    {n : α → ℕ} {f : α → ℕ → ℕ → ℕ} (hn : Primrec n)
    (hf : Primrec (fun p : (α × ℕ) × ℕ => f p.1.1 p.1.2 p.2)) :
    Primrec (fun a => tabRows (n a) (f a)) := by
  unfold tabRows
  apply Primrec.list_map (Primrec.list_range.comp hn)
  unfold Primrec₂
  exact Primrec.list_map (Primrec.list_range.comp (hn.comp Primrec.fst)) hf

def cartanStep (n : ℕ) (A C : List (List ℕ)) : List (List ℕ) :=
  tabRows n fun i j =>
    (if i = j then 1 else 0) + sumRangeNat n (fun k => readEntry C i k * readEntry A k j)

theorem cartanStep_eq {n : ℕ} (A C : Mat n ℕ) :
    cartanStep n (matrixRows A) (matrixRows C) = matrixRows (1 + C * A) := by
  rw [cartanStep, tabRows_eq_matrixRows]
  congr 1
  funext i j
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
  congr 1
  · simp [Fin.val_inj]
  · rw [sumRangeNat_eq_sum, ← Fin.sum_univ_eq_sum_range]
    simp

def cartanRows (n : ℕ) (A : List (List ℕ)) : List (List ℕ) :=
  (n + 1).rec (tabRows n (fun _ _ => 0)) (fun _ C => cartanStep n A C)

theorem cartanRows_eq {n : ℕ} (A : Mat n ℕ) :
    cartanRows n (matrixRows A) = matrixRows (cartan A) := by
  have h (k : ℕ) :
      k.rec (tabRows n (fun _ _ => 0)) (fun _ C => cartanStep n (matrixRows A) C) =
        matrixRows (∑ l ∈ Finset.range k, A ^ l) := by
    induction k with
    | zero => simp only [Nat.rec_zero, tabRows_eq_matrixRows, Finset.range_zero, Finset.sum_empty]; rfl
    | succ k ih =>
        change cartanStep n (matrixRows A) (_ : List (List ℕ)) = _
        rw [ih, cartanStep_eq, Finset.sum_mul, Finset.sum_range_succ']
        simp only [pow_succ, pow_zero]
        rw [add_comm]
  exact h (n + 1)

theorem primrec_cartanStep :
    Primrec (fun p : ℕ × List (List ℕ) × List (List ℕ) => cartanStep p.1 p.2.1 p.2.2) := by
  let Params := ℕ × List (List ℕ) × List (List ℕ)
  let Entry := (Params × ℕ) × ℕ
  let params : Primrec (fun p : Entry => p.1.1) := Primrec.fst.comp Primrec.fst
  let row : Primrec (fun p : Entry => p.1.2) := Primrec.snd.comp Primrec.fst
  let C : Primrec (fun p : Entry => p.1.1.2.2) := Primrec.snd.comp (Primrec.snd.comp params)
  let A : Primrec (fun p : Entry => p.1.1.2.1) := Primrec.fst.comp (Primrec.snd.comp params)
  unfold cartanStep
  apply primrec_tabRows (Primrec.fst : Primrec (Prod.fst : Params → ℕ))
  apply Primrec.nat_add.comp
  · exact Primrec.ite (Primrec.eq.comp row Primrec.snd) (Primrec.const 1) (Primrec.const 0)
  · apply primrec_sumRangeNat (Primrec.fst.comp params)
    unfold Primrec₂
    exact Primrec.nat_mul.comp
      (primrec_read (C.comp Primrec.fst) (row.comp Primrec.fst) Primrec.snd)
      (primrec_read (A.comp Primrec.fst) Primrec.snd (Primrec.snd.comp Primrec.fst))

theorem primrec_cartanRows : Primrec₂ cartanRows := by
  unfold Primrec₂ cartanRows
  let Params := ℕ × List (List ℕ)
  have size : Primrec (fun p : Params => p.1 + 1) := Primrec.succ.comp Primrec.fst
  have base : Primrec (fun p : Params => tabRows p.1 (fun _ _ => 0)) :=
    primrec_tabRows Primrec.fst (Primrec.const 0)
  have arg : Primrec (fun p : Params × (ℕ × List (List ℕ)) => (p.1.1, p.1.2, p.2.2)) :=
    (Primrec.fst.comp Primrec.fst).pair
      ((Primrec.snd.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd))
  have rawStep := Primrec.comp primrec_cartanStep arg
  have step : Primrec₂ (fun (p : Params) (s : ℕ × List (List ℕ)) => cartanStep p.1 p.2 s.2) :=
    rawStep
  have result := Primrec.nat_rec' size base step
  exact result

end CoxeterQuiver

namespace CoxeterQuiver

/-- A difference of naturals, used to perform integer arithmetic in primitive-recursive code. -/
abbrev IntegerPair := ℕ × ℕ

namespace IntegerPair

def value (x : IntegerPair) : ℤ := (x.1 : ℤ) - x.2

def add (x y : IntegerPair) : IntegerPair := (x.1 + y.1, x.2 + y.2)

def neg (x : IntegerPair) : IntegerPair := (x.2, x.1)

def mul (x y : IntegerPair) : IntegerPair :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def equal (x y : IntegerPair) : Bool := x.1 + y.2 == y.1 + x.2

def fromSigned (x : ℕ × Bool) : IntegerPair :=
  bif x.2 then (0, x.1) else (x.1, 0)

@[simp] theorem value_add (x y : IntegerPair) : value (add x y) = value x + value y := by
  simp only [value, add, Nat.cast_add]
  ring

@[simp] theorem value_neg (x : IntegerPair) : value (neg x) = -value x := by
  simp only [value, neg]
  ring

@[simp] theorem value_mul (x y : IntegerPair) : value (mul x y) = value x * value y := by
  simp only [value, mul, Nat.cast_add, Nat.cast_mul]
  ring

@[simp] theorem value_fromSigned (x : ℤ) :
    value (fromSigned (x.natAbs, decide (x < 0))) = x := by
  cases x with
  | ofNat a =>
      have hn : ¬ (a : ℤ) < 0 := by omega
      simp [value, fromSigned, Bool.cond_eq_ite, hn]
  | negSucc a => simp [value, fromSigned, Bool.cond_eq_ite]; omega

theorem equal_iff (x y : IntegerPair) : equal x y = true ↔ value x = value y := by
  simp only [equal, beq_iff_eq, value]
  omega

theorem primrec_add : Primrec₂ add :=
  ((Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂

theorem primrec_neg : Primrec neg := Primrec.snd.pair Primrec.fst

theorem primrec_mul : Primrec₂ mul := by
  let a : Primrec (fun p : IntegerPair × IntegerPair => p.1.1) := Primrec.fst.comp Primrec.fst
  let b : Primrec (fun p : IntegerPair × IntegerPair => p.1.2) := Primrec.snd.comp Primrec.fst
  let c : Primrec (fun p : IntegerPair × IntegerPair => p.2.1) := Primrec.fst.comp Primrec.snd
  let d : Primrec (fun p : IntegerPair × IntegerPair => p.2.2) := Primrec.snd.comp Primrec.snd
  exact ((Primrec.nat_add.comp (Primrec.nat_mul.comp a c) (Primrec.nat_mul.comp b d)).pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp a d) (Primrec.nat_mul.comp b c))).to₂

theorem primrec_equal : Primrec₂ equal :=
  (Primrec.beq.comp
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))).to₂

theorem primrec_fromSigned : Primrec fromSigned :=
  Primrec.cond Primrec.snd ((Primrec.const 0).pair Primrec.fst)
    (Primrec.fst.pair (Primrec.const 0))

/-- Horner evaluation for an ascending list of signed coefficients. -/
def horner (t : ℕ) (coeffs : List (ℕ × Bool)) : IntegerPair :=
  coeffs.foldr (fun c acc => add (fromSigned c) (mul (t, 0) acc)) (0, 0)

noncomputable def coefficientPolynomial (coeffs : List (ℕ × Bool)) : Polynomial ℤ :=
  coeffs.foldr (fun c p => Polynomial.C (value (fromSigned c)) + Polynomial.X * p) 0

theorem value_horner (t : ℕ) (coeffs : List (ℕ × Bool)) :
    value (horner t coeffs) = (coefficientPolynomial coeffs).eval (t : ℤ) := by
  induction coeffs with
  | nil => simp [horner, coefficientPolynomial, value]
  | cons c cs ih =>
      change value (add (fromSigned c) (mul (t, 0) (horner t cs))) =
        (Polynomial.C (value (fromSigned c)) + Polynomial.X * coefficientPolynomial cs).eval (t : ℤ)
      rw [value_add, value_mul, ih]
      simp [value]

theorem primrec_horner : Primrec₂ horner := by
  unfold Primrec₂ horner
  let Params := ℕ × List (ℕ × Bool)
  refine Primrec.list_foldr
    (h := fun (a : Params) (s : (ℕ × Bool) × IntegerPair) =>
      add (fromSigned s.1) (mul (a.1, 0) s.2))
    Primrec.snd (Primrec.const (0, 0)) ?_
  unfold Primrec₂
  exact primrec_add.comp (primrec_fromSigned.comp (Primrec.fst.comp Primrec.snd))
    (primrec_mul.comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.const 0))
      (Primrec.snd.comp Primrec.snd))

end IntegerPair

end CoxeterQuiver

namespace CoxeterQuiver.IntegerPair

open Polynomial OMA.S_mo_401778

theorem coeff_coefficientPolynomial (coeffs : List (ℕ × Bool)) (k : ℕ) :
    (coefficientPolynomial coeffs).coeff k =
      ((coeffs[k]?).map (fun c => value (fromSigned c))).getD 0 := by
  induction coeffs generalizing k with
  | nil => simp [coefficientPolynomial]
  | cons c cs ih =>
      cases k with
      | zero => simp [coefficientPolynomial]
      | succ k =>
          change (C (value (fromSigned c)) + X * coefficientPolynomial cs).coeff (k+1) = _
          rw [Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero k), zero_add,
            Polynomial.coeff_X_mul]
          exact ih k

theorem coefficientPolynomial_coefficientData (p : ℤ[X]) :
    coefficientPolynomial (coefficientData p) = p := by
  ext k
  rw [coeff_coefficientPolynomial]
  by_cases hk : k < p.natDegree + 1
  · simp [coefficientData, hk]
  · have hzero := Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (by omega : p.natDegree < k)
    simp [coefficientData, hk, hzero]

theorem value_horner_coefficientData (t : ℕ) (p : ℤ[X]) :
    value (horner t (coefficientData p)) = p.eval (t : ℤ) := by
  rw [value_horner, coefficientPolynomial_coefficientData]

end CoxeterQuiver.IntegerPair

namespace CoxeterQuiver

open Matrix OMA.S_mo_401778

/-- An entry of the characteristic matrix evaluated at the integer `t`. -/
def sampleEntry (n t : ℕ) (rows : List (List ℕ)) (i j : ℕ) : IntegerPair :=
  let C := cartanRows n rows
  ((if i = j then t else 0) + readEntry C j i,
    sumRangeNat n (fun k => readEntry rows i k * readEntry C j k))

theorem value_sampleEntry {n : ℕ} (A : Mat n ℕ) (t : ℕ) (i j : Fin n) :
    IntegerPair.value (sampleEntry n t (matrixRows A) i.val j.val) =
      ((Matrix.scalar (Fin n) (t : ℤ) + (1 - integral A) * (integral (cartan A))ᵀ) : Mat n ℤ) i j := by
  rw [sampleEntry, cartanRows_eq, readEntry_matrixRows, sumRangeNat_eq_sum,
    ← Fin.sum_univ_eq_sum_range]
  simp only [IntegerPair.value, Nat.cast_add, Nat.cast_sum, Nat.cast_mul,
    readEntry_matrixRows, sub_mul, one_mul, Matrix.add_apply, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.transpose_apply, integral, Matrix.map_apply, Matrix.scalar_apply]
  by_cases hij : i = j
  · subst j
    simp [add_sub_assoc]
  · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [Matrix.diagonal_apply_ne _ hij, hval]

theorem primrec_sampleEntry :
    Primrec (fun p : ℕ × ℕ × List (List ℕ) × ℕ × ℕ =>
      sampleEntry p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let Params := ℕ × ℕ × List (List ℕ) × ℕ × ℕ
  let n : Primrec (fun p : Params => p.1) := Primrec.fst
  let t : Primrec (fun p : Params => p.2.1) := Primrec.fst.comp Primrec.snd
  let rows : Primrec (fun p : Params => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  let i : Primrec (fun p : Params => p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  let j : Primrec (fun p : Params => p.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have C : Primrec (fun p : Params => cartanRows p.1 p.2.2.1) :=
    primrec_cartanRows.comp n rows
  have above : Primrec (fun p : Params =>
      (if p.2.2.2.1 = p.2.2.2.2 then p.2.1 else 0) +
      readEntry (cartanRows p.1 p.2.2.1) p.2.2.2.2 p.2.2.2.1) :=
    Primrec.nat_add.comp (Primrec.ite (Primrec.eq.comp i j) t (Primrec.const 0))
      (primrec_read C j i)
  have below : Primrec (fun p : Params =>
      sumRangeNat p.1 (fun k => readEntry p.2.2.1 p.2.2.2.1 k *
        readEntry (cartanRows p.1 p.2.2.1) p.2.2.2.2 k)) := by
    apply primrec_sumRangeNat n
    unfold Primrec₂
    exact Primrec.nat_mul.comp
      (primrec_read (rows.comp Primrec.fst) (i.comp Primrec.fst) Primrec.snd)
      (primrec_read (C.comp Primrec.fst) (j.comp Primrec.fst) Primrec.snd)
  exact above.pair below

end CoxeterQuiver

namespace CoxeterQuiver

open Matrix IntegerPair

def sumRangePairs (n : ℕ) (f : ℕ → IntegerPair) : IntegerPair :=
  (List.range n).foldr (fun i acc => IntegerPair.add (f i) acc) (0, 0)

theorem value_sumRangePairs (n : ℕ) (f : ℕ → IntegerPair) :
    (sumRangePairs n f).value = ∑ i ∈ Finset.range n, (f i).value := by
  have fold_add (l : List ℕ) (a : IntegerPair) :
      (l.foldr (fun i acc => IntegerPair.add (f i) acc) a).value =
        (l.foldr (fun i acc => IntegerPair.add (f i) acc) (0, 0)).value + a.value := by
    induction l with
    | nil => simp [IntegerPair.value]
    | cons i l ih => simp [ih, add_assoc]
  induction n with
  | zero => simp [sumRangePairs, IntegerPair.value]
  | succ n ih =>
      rw [sumRangePairs, List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil,
        fold_add, ← sumRangePairs, ih, IntegerPair.value_add, Finset.sum_range_succ]
      simp [IntegerPair.value]

def cofactorSign (j : ℕ) (v : IntegerPair) : IntegerPair :=
  if j % 2 = 0 then v else v.neg

theorem value_cofactorSign (j : ℕ) (v : IntegerPair) :
    (cofactorSign j v).value = (-1 : ℤ)^j * v.value := by
  by_cases h : j % 2 = 0
  · have he : Even j := Nat.even_iff.mpr h
    simp [cofactorSign, h, he.neg_one_pow]
  · have ho : Odd j := Nat.odd_iff.mpr (by omega)
    simp [cofactorSign, h, ho.neg_one_pow]

def skipColumn (j k : ℕ) : ℕ := if k < j then k else k + 1

theorem val_succAbove_eq_skipColumn {n : ℕ} (j : Fin (n+1)) (k : Fin n) :
    (j.succAbove k).val = skipColumn j.val k.val := by
  unfold skipColumn
  by_cases h : k.val < j.val
  · rw [if_pos h, Fin.succAbove_of_castSucc_lt j k h]
    rfl
  · rw [if_neg h, Fin.succAbove_of_le_castSucc j k (Nat.le_of_not_gt h)]
    rfl

/-- Laplace expansion over an entry function, with encoded integer arithmetic. -/
def laplace : ℕ → (ℕ → ℕ → IntegerPair) → IntegerPair
  | 0, _ => (1, 0)
  | n+1, entry => sumRangePairs (n+1) fun j =>
      cofactorSign j ((entry 0 j).mul
        (laplace n (fun i k => entry (i+1) (skipColumn j k))))

theorem value_laplace (n : ℕ) (entry : ℕ → ℕ → IntegerPair) :
    (laplace n entry).value = (Matrix.of fun i j : Fin n => (entry i.val j.val).value).det := by
  induction n generalizing entry with
  | zero => simp [laplace, Matrix.det_fin_zero, IntegerPair.value]
  | succ n ih =>
      rw [laplace, value_sumRangePairs, ← Fin.sum_univ_eq_sum_range, Matrix.det_succ_row_zero]
      apply Finset.sum_congr rfl
      intro j _
      rw [value_cofactorSign, IntegerPair.value_mul, ih, mul_assoc]
      congr 2
      congr 1
      ext i k
      simp [Matrix.of_apply, Matrix.submatrix_apply, val_succAbove_eq_skipColumn]

open OMA.S_mo_401778

def sampleDet (n t : ℕ) (rows : List (List ℕ)) : IntegerPair :=
  laplace n (sampleEntry n t rows)

theorem value_sampleDet {n : ℕ} (A : Mat n ℕ) (t : ℕ) :
    (sampleDet n t (matrixRows A)).value =
      (Matrix.scalar (Fin n) (t : ℤ) +
        (1 - integral A) * (integral (cartan A))ᵀ).det := by
  rw [sampleDet, value_laplace]
  congr 1
  ext i j
  exact value_sampleEntry A t i j

end CoxeterQuiver

namespace CoxeterQuiver

private abbrev MinorTable := List (List ℕ × IntegerPair)

private def minorLookup (columns : List ℕ) (table : MinorTable) : IntegerPair :=
  ((table.find? fun p => p.1 == columns).map Prod.snd).getD (0, 0)

private theorem minorLookup_map (columns : List ℕ) (keys : List (List ℕ))
    (f : List ℕ → IntegerPair) (h : columns ∈ keys) :
    minorLookup columns (keys.map fun c => (c, f c)) = f columns := by
  induction keys with
  | nil => simp at h
  | cons c cs ih =>
      by_cases hc : c = columns
      · subst c
        simp [minorLookup]
      · have ht : columns ∈ cs := (List.mem_cons.mp h).resolve_left (Ne.symm hc)
        simpa [minorLookup, hc] using ih ht

private def minorStep (n t k : ℕ) (rows : List (List ℕ)) (prev : MinorTable)
    (columns : List ℕ) : IntegerPair :=
  sumRangePairs (k + 1) fun j =>
    cofactorSign j ((sampleEntry n t rows (n - (k + 1)) (columns.getD j 0)).mul
      (minorLookup (columns.eraseIdx j) prev))

private def minorTable (n t : ℕ) (rows : List (List ℕ)) : ℕ → MinorTable
  | 0 => [([], (1, 0))]
  | k+1 => (List.range n).sublists'.map fun columns =>
      (columns, minorStep n t k rows (minorTable n t rows k) columns)

private theorem minorLookup_correct (n t : ℕ) (rows : List (List ℕ)) (k : ℕ)
    (hk : k ≤ n) (columns : List ℕ) (hlen : columns.length = k)
    (hsub : List.Sublist columns (List.range n)) :
    (minorLookup columns (minorTable n t rows k)).value =
      (laplace k (fun i j => sampleEntry n t rows (n - k + i) (columns.getD j 0))).value := by
  induction k generalizing columns with
  | zero =>
      have : columns = [] := List.length_eq_zero_iff.mp hlen
      subst columns
      simp [minorTable, minorLookup, laplace]
  | succ k ih =>
      rw [minorTable, minorLookup_map columns _ _ (List.mem_sublists'.mpr hsub), minorStep, laplace,
        value_sumRangePairs, value_sumRangePairs]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j < columns.length := by simpa [hlen] using Finset.mem_range.mp hj
      have hlen' : (columns.eraseIdx j).length = k := by
        rw [List.length_eraseIdx_of_lt hj', hlen]
        omega
      have htail := ih (by omega) (columns.eraseIdx j) hlen'
        ((List.eraseIdx_sublist columns j).trans hsub)
      simp only [value_cofactorSign, IntegerPair.value_mul, Nat.add_zero, htail]
      have hentry : (fun i a => sampleEntry n t rows (n - k + i) ((columns.eraseIdx j).getD a 0)) =
          (fun i a => sampleEntry n t rows (n - (k+1) + (i+1)) (columns.getD (skipColumn j a) 0)) := by
        funext i a
        have hrow : n - k + i = n - (k+1) + (i+1) := by omega
        rw [hrow]
        by_cases ha : a < j <;> simp [List.getD, List.getElem?_eraseIdx, skipColumn, ha]
      rw [hentry]

def sampleDetTable (n t : ℕ) (rows : List (List ℕ)) : IntegerPair :=
  minorLookup (List.range n) (minorTable n t rows n)

theorem value_sampleDetTable (n t : ℕ) (rows : List (List ℕ)) :
    (sampleDetTable n t rows).value = (sampleDet n t rows).value := by
  rw [sampleDetTable, minorLookup_correct n t rows n le_rfl _ (List.length_range (n := n))
    (List.Sublist.refl _), sampleDet]
  rw [value_laplace, value_laplace]
  congr 1
  ext i j
  simp [List.getD]

end CoxeterQuiver

namespace CoxeterQuiver

private theorem primrec_minorLookup : Primrec₂ minorLookup := by
  let Params := List ℕ × MinorTable
  have index : Primrec (fun p : Params => p.2.findIdx (fun q => q.1 == p.1)) := by
    have key : Primrec (fun p : Params × (List ℕ × IntegerPair) => p.2.1) :=
      Primrec.fst.comp Primrec.snd
    have sought : Primrec (fun p : Params × (List ℕ × IntegerPair) => p.1.1) :=
      Primrec.fst.comp Primrec.fst
    have equal : Primrec₂ (fun (p : Params) (q : List ℕ × IntegerPair) => q.1 == p.1) :=
      (Primrec.beq.comp key sought).to₂.of_eq fun p q => by
        apply Bool.eq_iff_iff.mpr
        simp
    exact Primrec.list_findIdx Primrec.snd equal
  have read : Primrec (fun p : Params => p.2[p.2.findIdx (fun q => q.1 == p.1)]?) :=
    Primrec.list_getElem?.comp Primrec.snd index
  unfold Primrec₂ minorLookup
  rw [show (fun p : Params => ((p.2.find? fun q => q.1 == p.1).map Prod.snd).getD (0, 0)) =
    (fun p : Params => (p.2[p.2.findIdx (fun q => q.1 == p.1)]?.map Prod.snd).getD (0, 0)) by
      funext p
      rw [List.find?_eq_getElem?_findIdx]]
  exact Primrec.option_getD.comp ((Primrec.option_map₁ Primrec.snd).comp read)
    (Primrec.const (0, 0))

private theorem primrec_eraseColumn : Primrec₂ (List.eraseIdx : List ℕ → ℕ → List ℕ) := by
  exact (Primrec.list_append.comp (Primrec.list_take.comp Primrec.snd Primrec.fst)
    (Primrec.list_drop.comp (Primrec.succ.comp Primrec.snd) Primrec.fst)).to₂.of_eq
    (fun l i => (List.eraseIdx_eq_take_drop_succ l i).symm)

private theorem primrec_cofactorSign : Primrec₂ cofactorSign := by
  unfold Primrec₂ cofactorSign
  exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2))
    (Primrec.const 0)) Primrec.snd (IntegerPair.primrec_neg.comp Primrec.snd)

private theorem primrec_sumRangePairs {α : Type} [Primcodable α]
    {n : α → ℕ} {f : α → ℕ → IntegerPair} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec (fun a => sumRangePairs (n a) (f a)) := by
  unfold sumRangePairs
  refine Primrec.list_foldr (h := fun a (s : ℕ × IntegerPair) => IntegerPair.add (f a s.1) s.2)
    (Primrec.list_range.comp hn) (Primrec.const (0, 0)) ?_
  exact (IntegerPair.primrec_add.comp (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)).to₂

private abbrev MinorArgs := ℕ × ℕ × ℕ × List (List ℕ) × MinorTable × List ℕ

private theorem primrec_minorStep :
    Primrec (fun p : MinorArgs => minorStep p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  let n : Primrec (fun p : MinorArgs => p.1) := Primrec.fst
  let t : Primrec (fun p : MinorArgs => p.2.1) := Primrec.fst.comp Primrec.snd
  let k : Primrec (fun p : MinorArgs => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  let rest : Primrec (fun p : MinorArgs => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  let rows : Primrec (fun p : MinorArgs => p.2.2.2.1) := Primrec.fst.comp rest
  let prev : Primrec (fun p : MinorArgs => p.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp rest)
  let cols : Primrec (fun p : MinorArgs => p.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp rest)
  have size := Primrec.succ.comp k
  unfold minorStep
  apply primrec_sumRangePairs size
  unfold Primrec₂
  have row := (Primrec.nat_sub.comp n size).comp
    (Primrec.fst : Primrec (Prod.fst : MinorArgs × ℕ → MinorArgs))
  have col := (Primrec.list_getD 0).comp (cols.comp Primrec.fst) Primrec.snd
  have arg := (n.comp Primrec.fst).pair
    ((t.comp Primrec.fst).pair ((rows.comp Primrec.fst).pair (row.pair col)))
  have entry := Primrec.comp primrec_sampleEntry arg
  have minor := primrec_minorLookup.comp
    (primrec_eraseColumn.comp (cols.comp Primrec.fst) Primrec.snd) (prev.comp Primrec.fst)
  exact primrec_cofactorSign.comp Primrec.snd (IntegerPair.primrec_mul.comp entry minor)

private abbrev MinorStageArgs := (ℕ × ℕ × List (List ℕ)) × ℕ × MinorTable

private def minorStage (p : MinorStageArgs) : MinorTable :=
  (List.range p.1.1).sublists'.map fun columns =>
    (columns, minorStep p.1.1 p.1.2.1 p.2.1 p.1.2.2 p.2.2 columns)

private theorem primrec_minorStage : Primrec minorStage := by
  have n : Primrec (fun p : MinorStageArgs => p.1.1) := Primrec.fst.comp Primrec.fst
  unfold minorStage
  apply Primrec.list_map (primrec_sublists.comp (Primrec.list_range.comp n))
  unfold Primrec₂
  let Context := MinorStageArgs × List ℕ
  let params : Primrec (fun p : Context => p.1.1) := Primrec.fst.comp Primrec.fst
  let stage : Primrec (fun p : Context => p.1.2) := Primrec.snd.comp Primrec.fst
  have args : Primrec (fun p : Context => (p.1.1.1, p.1.1.2.1, p.1.2.1, p.1.1.2.2, p.1.2.2, p.2)) :=
    (Primrec.fst.comp params).pair
      ((Primrec.fst.comp (Primrec.snd.comp params)).pair
        ((Primrec.fst.comp stage).pair
          ((Primrec.snd.comp (Primrec.snd.comp params)).pair
            ((Primrec.snd.comp stage).pair Primrec.snd))))
  have result := Primrec.comp primrec_minorStep args
  exact Primrec.snd.pair result

theorem primrec_sampleDetTable :
    Primrec (fun p : ℕ × ℕ × List (List ℕ) => sampleDetTable p.1 p.2.1 p.2.2) := by
  let Params := ℕ × ℕ × List (List ℕ)
  let table : Params → MinorTable := fun p =>
    p.1.rec (motive := fun _ => MinorTable) [([], (1, 0))]
      (fun k prev => minorStage (p, k, prev))
  have step : Primrec₂ (fun (p : Params) (s : ℕ × MinorTable) => minorStage (p, s)) :=
    primrec_minorStage
  have htable : Primrec table := Primrec.nat_rec' Primrec.fst (Primrec.const _) step
  have lookup := primrec_minorLookup.comp (Primrec.list_range.comp (Primrec.fst :
    Primrec (Prod.fst : Params → ℕ))) htable
  apply lookup.of_eq
  intro p
  have h (k : ℕ) :
      k.rec (motive := fun _ => MinorTable) [([], (1, 0))]
        (fun k prev => minorStage (p, k, prev)) = minorTable p.1 p.2.1 p.2.2 k := by
    induction k with
    | zero => rfl
    | succ k ih =>
        change minorStage (p, k, _) = _
        rw [ih]
        rfl
  change minorLookup (List.range p.1) (table p) = _
  rw [sampleDetTable, show table p = minorTable p.1 p.2.1 p.2.2 p.1 from h p.1]

end CoxeterQuiver

namespace CoxeterQuiver

open Matrix Polynomial OMA.S_mo_401778

def realizesRows (coeffs : List (ℕ × Bool)) (rows : List (List ℕ)) : Bool :=
  let n := coeffs.length - 1
  orderedRows n rows && connectedRows n rows &&
    (List.range (n + 1)).all fun t =>
      (sampleDetTable n t rows).equal (IntegerPair.horner t coeffs)

@[simp] theorem length_coefficientData (p : ℤ[X]) :
    (coefficientData p).length = p.natDegree + 1 := by
  simp [coefficientData]

theorem realizesRows_iff (p : ℤ[X]) (A : Mat p.natDegree ℕ) :
    realizesRows (coefficientData p) (matrixRows A) = true ↔ realizes p A := by
  have hall (f : ℕ → Bool) : (List.range (p.natDegree + 1)).all f = true ↔
      ∀ i : Fin (p.natDegree + 1), f i.val = true := by
    simp only [List.all_eq_true, List.mem_range]
    exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i, hi⟩⟩
  simp only [realizesRows, length_coefficientData, Nat.add_sub_cancel, Bool.and_eq_true,
    orderedRows_iff, connectedRows_iff, hall, IntegerPair.equal_iff, value_sampleDetTable,
    value_sampleDet, IntegerPair.value_horner_coefficientData, realizes]
  constructor
  · rintro ⟨⟨ho, hc⟩, hp⟩
    exact ⟨ho, hc, (polynomial_eq_iff_det_samples p A ho).mpr hp⟩
  · rintro ⟨ho, hc, hp⟩
    exact ⟨⟨ho, hc⟩, (polynomial_eq_iff_det_samples p A ho).mp hp⟩

theorem primrec_realizesRows : Primrec₂ realizesRows := by
  let Params := List (ℕ × Bool) × List (List ℕ)
  let n : Primrec (fun p : Params => p.1.length - 1) :=
    Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.fst) (Primrec.const 1)
  unfold Primrec₂ realizesRows
  apply (Primrec.dom_bool₂ Bool.and).comp
  · exact (Primrec.dom_bool₂ Bool.and).comp
      (primrec_orderedRows.comp n Primrec.snd) (primrec_connectedRows.comp n Primrec.snd)
  · apply primrec_all (Primrec.list_range.comp (Primrec.succ.comp n))
    unfold Primrec₂
    have arg : Primrec (fun p : Params × ℕ => (p.1.1.length - 1, p.2, p.1.2)) :=
      (n.comp Primrec.fst).pair (Primrec.snd.pair (Primrec.snd.comp Primrec.fst))
    have sample := Primrec.comp primrec_sampleDetTable arg
    exact IntegerPair.primrec_equal.comp sample
      (IntegerPair.primrec_horner.comp Primrec.snd (Primrec.fst.comp Primrec.fst))

end CoxeterQuiver

namespace CoxeterQuiver

open Polynomial OMA.S_mo_401778

def inputBound (coeffs : List (ℕ × Bool)) : ℕ :=
  let n := coeffs.length - 1
  n + (coeffs.getD (n - 1) (0, false)).1

theorem inputBound_eq (p : ℤ[X]) :
    inputBound (coefficientData p) = p.natDegree + (p.coeff (p.natDegree - 1)).natAbs := by
  have h : p.natDegree - 1 < p.natDegree + 1 := by omega
  simp [inputBound, coefficientData, List.getD, h]

theorem primrec_inputBound : Primrec inputBound := by
  let n : Primrec (fun c : List (ℕ × Bool) => c.length - 1) :=
    Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1)
  unfold inputBound
  exact Primrec.nat_add.comp n (Primrec.fst.comp
    ((Primrec.list_getD (0, false)).comp Primrec.id (Primrec.nat_sub.comp n (Primrec.const 1))))

def realizations (coeffs : List (ℕ × Bool)) : List (List (List ℕ)) :=
  (boundedRows (coeffs.length - 1) (inputBound coeffs + 1)).filter (realizesRows coeffs)

theorem mem_realizations (p : ℤ[X]) (rows : List (List ℕ)) :
    rows ∈ realizations (coefficientData p) ↔
      ∃ A : Mat p.natDegree ℕ, realizes p A ∧ matrixRows A = rows := by
  simp only [realizations, length_coefficientData, Nat.add_sub_cancel, List.mem_filter]
  constructor
  · rintro ⟨hb, hp⟩
    let A := rowsMatrix p.natDegree rows
    have hr : matrixRows A = rows := rowsMatrix_roundTrip hb
    exact ⟨A, (realizesRows_iff p A).mp (hr.symm ▸ hp), hr⟩
  · rintro ⟨A, hA, rfl⟩
    refine ⟨matrixRows_mem_boundedRows A (fun i j => Nat.lt_succ_of_le ?_),
      (realizesRows_iff p A).mpr hA⟩
    rw [inputBound_eq]
    exact realization_entry_bound p A hA i j

theorem primrec_realizations : Primrec realizations := by
  let n : Primrec (fun c : List (ℕ × Bool) => c.length - 1) :=
    Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1)
  have enumerated := primrec_boundedRows.comp n (Primrec.succ.comp primrec_inputBound)
  unfold realizations
  apply Primrec.of_eq (f := fun c =>
    (boundedRows (c.length - 1) (inputBound c + 1)).foldr
      (fun r acc => if realizesRows c r then r :: acc else acc) [])
  · refine Primrec.list_foldr (h := fun c (s : List (List ℕ) × List (List (List ℕ))) =>
      if realizesRows c s.1 then s.1 :: s.2 else s.2) enumerated (Primrec.const []) ?_
    unfold Primrec₂
    exact Primrec.ite (Primrec.eq.comp
      (primrec_realizesRows.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.const true))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  · intro c
    induction boundedRows (c.length - 1) (inputBound c + 1) with
    | nil => rfl
    | cons r rs ih => simp [List.filter_cons, ih]

def buildQuiver (coeffs : List (ℕ × Bool)) : List ℕ :=
  ((realizations coeffs).getD 0 []).flatten

theorem primrec_buildQuiver : Primrec buildQuiver :=
  Primrec.list_flatten.comp ((Primrec.list_getD []).comp primrec_realizations (Primrec.const 0))

theorem buildQuiver_spec (p : ℤ[X]) (h : ∃ A, realizes p A) :
    ∃ A, realizes p A ∧ entries A = buildQuiver (coefficientData p) := by
  obtain ⟨A, hA⟩ := h
  have hm := (mem_realizations p (matrixRows A)).mpr ⟨A, hA, rfl⟩
  generalize he : realizations (coefficientData p) = rs at hm
  cases rs with
  | nil => simp at hm
  | cons r rs =>
      obtain ⟨B, hB, hrow⟩ := (mem_realizations p r).mp (by rw [he]; simp)
      exact ⟨B, hB, by simp [buildQuiver, he, List.getD, ← hrow, entries, matrixRows]⟩

def classifyQuiver (coeffs : List (ℕ × Bool)) : Bool :=
  let candidates := realizations coeffs
  candidates.all fun U => candidates.all fun V =>
    boundedQuiverSearch (coeffs.length - 1) (inputBound coeffs) U V

theorem primrec_classifyQuiver : Primrec classifyQuiver := by
  let Params := List (ℕ × Bool)
  unfold classifyQuiver
  apply primrec_all primrec_realizations
  unfold Primrec₂
  apply primrec_all (primrec_realizations.comp Primrec.fst)
  unfold Primrec₂
  let input : Primrec (fun p : (Params × List (List ℕ)) × List (List ℕ) => p.1.1) :=
    Primrec.fst.comp Primrec.fst
  have length := Primrec.nat_sub.comp (Primrec.list_length.comp input) (Primrec.const 1)
  have arg := length.pair ((primrec_inputBound.comp input).pair
    ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  have result := Primrec.comp primrec_boundedQuiverSearch arg
  exact result

theorem classifyQuiver_spec (p : ℤ[X]) :
    classifyQuiver (coefficientData p) = true ↔
      ∀ A B, realizes p A → realizes p B → sameClass A B := by
  simp only [classifyQuiver, List.all_eq_true, length_coefficientData, Nat.add_sub_cancel]
  let b := inputBound (coefficientData p)
  have bounded (A : Mat p.natDegree ℕ) (hA : realizes p A) : Bounded b A := by
    intro i j
    rw [show b = _ from inputBound_eq p]
    exact realization_entry_bound p A hA i j
  constructor
  · intro h A B hA hB
    have hAm := (mem_realizations p (matrixRows A)).mpr ⟨A, hA, rfl⟩
    have hBm := (mem_realizations p (matrixRows B)).mpr ⟨B, hB, rfl⟩
    exact (boundedQuiverSearch_iff (⟨A, bounded A hA⟩ : BoundedMatrix _ b)
      ⟨B, bounded B hB⟩).mp (h _ hAm _ hBm)
  · intro h U hU V hV
    obtain ⟨A, hA, rfl⟩ := (mem_realizations p U).mp hU
    obtain ⟨B, hB, rfl⟩ := (mem_realizations p V).mp hV
    exact (boundedQuiverSearch_iff (⟨A, bounded A hA⟩ : BoundedMatrix _ b)
      ⟨B, bounded B hB⟩).mpr (h A B hA hB)

end CoxeterQuiver

theorem OMA.solution : type_of% @OMA.S_mo_401778.main := by
  exact ⟨⟨CoxeterQuiver.buildQuiver, CoxeterQuiver.primrec_buildQuiver.to_comp,
      CoxeterQuiver.buildQuiver_spec⟩,
    ⟨CoxeterQuiver.classifyQuiver, CoxeterQuiver.primrec_classifyQuiver.to_comp,
      fun p _ => CoxeterQuiver.classifyQuiver_spec p⟩⟩
