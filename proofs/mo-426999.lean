import OMAStatements.S_mo_426999

open Finset Polynomial OMA.S_mo_426999

private def prepend (t : ℕ) : List ℕ ↪ List ℕ :=
  ⟨List.cons t, fun _ _ h => (List.cons.inj h).2⟩

private def diagrams : List ℕ → ℕ → Finset (List ℕ)
  | [], _ => {[]}
  | b :: bs, h => (range (min b h + 1)).biUnion fun t => (diagrams bs t).map (prepend t)

private theorem fits_cons (b : ℕ) (bs : List ℕ) (h t : ℕ) (w : List ℕ) :
    Fits (b :: bs) h (t :: w) ↔ t ≤ min b h ∧ Fits bs t w := by
  simp only [Fits, List.forall₂_cons, List.pairwise_cons (a := h), List.mem_cons, forall_eq_or_imp, le_min_iff, ge_iff_le]
  constructor
  · rintro ⟨⟨ht, hw⟩, ⟨hh, _⟩, hp⟩
    exact ⟨⟨ht, hh⟩, hw, hp⟩
  · rintro ⟨⟨ht, hh⟩, hw, hp⟩
    exact ⟨⟨ht, hw⟩, ⟨hh, fun a ha => ((List.pairwise_cons.mp hp).1 a ha).trans hh⟩, hp⟩

private theorem mem_diagrams (bs : List ℕ) (h : ℕ) (w : List ℕ) :
    w ∈ diagrams bs h ↔ Fits bs h w := by
  induction bs generalizing h w with
  | nil => cases w <;> simp [diagrams, Fits]
  | cons b bs ih =>
    cases w with
    | nil => simp [diagrams, Fits, prepend, Function.Embedding.coeFn_mk]
    | cons t w =>
      rw [fits_cons, diagrams]
      constructor
      · intro hm
        obtain ⟨a, ha, hm⟩ := Finset.mem_biUnion.mp hm
        obtain ⟨v, hv, he⟩ := Finset.mem_map.mp hm
        change a :: v = t :: w at he
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        exact ⟨Nat.lt_succ_iff.mp (mem_range.mp ha), (ih _ _).mp hv⟩
      · rintro ⟨ht, hw⟩
        exact Finset.mem_biUnion.mpr ⟨t, mem_range.mpr (Nat.lt_succ_iff.mpr ht),
          Finset.mem_map.mpr ⟨w, (ih _ _).mpr hw, rfl⟩⟩

private theorem row_sum (bs : List ℕ) (h : ℕ) :
    rowPolynomial bs h = ∑ w ∈ diagrams bs h, X ^ w.sum := by
  induction bs generalizing h with
  | nil => simp [diagrams, rowPolynomial]
  | cons b bs ih =>
    rw [diagrams, rowPolynomial, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.sum_map, ih, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w hw
      change X ^ t * X ^ w.sum = X ^ (t :: w).sum
      rw [List.sum_cons, pow_add]
    · intro t ht u hu hne
      apply Finset.disjoint_left.mpr
      intro w hw hw'
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hw
      obtain ⟨c, _, hc⟩ := Finset.mem_map.mp hw'
      exact hne ((List.cons.inj hc).1.symm)

private theorem row_coeff (bs : List ℕ) (h x : ℕ) :
    (rowPolynomial bs h).coeff x = shapeCount bs h x := by
  classical
  have hs : ({w : List ℕ | Fits bs h w ∧ w.sum = x} : Set (List ℕ)) =
      ↑((diagrams bs h).filter (fun w => w.sum = x)) := by
    ext w
    simp [mem_diagrams]
  rw [shapeCount, hs, Set.ncard_coe_finset, row_sum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  ext w
  simp [eq_comm]

private noncomputable def term (b : ℕ) (F : ℕ → Polynomial ℕ) (j : ℕ) : Polynomial ℕ :=
  if j ≤ b then X ^ j * F j else 0

private theorem prefix_get (b : ℕ) (F : ℕ → Polynomial ℕ) (i k : ℕ)
    (vs : List (Polynomial ℕ)) (hv : ∀ j ≤ i, vs[j]? = some (F (k+j))) :
    (rowPrefix b k (X ^ k) (∑ j ∈ range k, term b F j) vs)[i]? =
      some (∑ j ∈ range (k+i+1), term b F j) := by
  induction i generalizing k vs with
  | zero =>
    cases vs with
    | nil => simpa using hv 0 le_rfl
    | cons v vs =>
      have h0 : v = F k := by simpa using hv 0 le_rfl
      subst v
      simp [rowPrefix, term, Finset.sum_range_succ]
  | succ i ih =>
    cases vs with
    | nil => simpa using hv 0 (Nat.zero_le _)
    | cons v vs =>
      have h0 : v = F k := by simpa using hv 0 (Nat.zero_le _)
      subst v
      rw [rowPrefix, List.getElem?_cons_succ, ← pow_succ]
      change (rowPrefix b (k+1) (X ^ (k+1))
        ((∑ j ∈ range k, term b F j) + term b F k) vs)[i]? = _
      rw [← Finset.sum_range_succ]
      rw [ih (k+1) vs (by
        intro j hj
        have he : k + (j+1) = k+1+j := by omega
        simpa only [List.getElem?_cons_succ, he] using hv (j+1) (Nat.succ_le_succ hj))]
      rw [show k+1+i+1 = k+i.succ+1 by omega]

private theorem truncate_sum (b h : ℕ) (F : ℕ → Polynomial ℕ) :
    (∑ j ∈ range (h+1), term b F j) = ∑ j ∈ range (min b h + 1), X ^ j * F j := by
  rw [← Finset.sum_subset (s₁ := range (min b h + 1)) (s₂ := range (h+1))
    (f := term b F) (by intro j hj; simp only [mem_range] at *; omega) (by
      intro j hj hn
      simp only [mem_range] at hj hn
      have : ¬ j ≤ b := by omega
      simp [term, this])]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [mem_range] at hj
  have : j ≤ b := by omega
  simp [term, this]

private theorem table_get (bs : List ℕ) (width h : ℕ) (hh : h ≤ width) :
    (areaTable bs width)[h]? = some (rowPolynomial bs h) := by
  induction bs generalizing h with
  | nil => simp [areaTable, rowPolynomial, Nat.lt_succ_of_le hh]
  | cons b bs ih =>
    have hp := prefix_get b (rowPolynomial bs) h 0 (areaTable bs width) (by
      intro j hj
      simpa using ih j (hj.trans hh))
    simpa [areaTable, rowPolynomial, truncate_sum] using hp

theorem OMA.solution : type_of% @OMA.S_mo_426999.main := by
  intro m n _ _ _ x
  rw [areaPolynomial, List.getD_eq_getElem?_getD, table_get _ _ _ le_rfl]
  exact row_coeff _ _ _
