import OMAStatements.S_mo_507444

namespace OMA.S_mo_507444_proof

open scoped Classical

abbrev PermN (n : ℕ) := Equiv.Perm (Fin n)
abbrev Alg (n : ℕ) := MonoidAlgebra ℂ (PermN n)

local instance instFiniteDimensionalAlg (n : ℕ) : FiniteDimensional ℂ (Alg n) :=
  Module.Finite.of_basis (MonoidAlgebra.basis (PermN n) ℂ)

/-! ### Partitions, Canonical Tableaux, Row and Column Stabilizers -/

def rowList {n : ℕ} (p : Nat.Partition n) : List ℕ :=
  (p.parts.sort (· ≤ ·)).reverse

lemma rowList_pos {n : ℕ} (p : Nat.Partition n) {a : ℕ} (ha : a ∈ rowList p) : 0 < a := by
  have ha' : a ∈ p.parts.sort (· ≤ ·) := List.mem_reverse.mp ha
  rw [Multiset.mem_sort] at ha'
  exact p.parts_pos ha'

lemma rowList_sum {n : ℕ} (p : Nat.Partition n) : (rowList p).sum = n := by
  rw [rowList, List.sum_reverse, ← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]

lemma rowList_antitone {n : ℕ} (p : Nat.Partition n) {i j : ℕ}
    (hi : i < (rowList p).length) (hj : j < (rowList p).length) (hij : i < j) :
    (rowList p)[j] ≤ (rowList p)[i] := by
  have hpair : (rowList p).Pairwise (fun a b => b ≤ a) :=
    (Multiset.pairwise_sort p.parts (· ≤ ·)).reverse
  exact (List.pairwise_iff_getElem.mp hpair) i j hi hj hij

lemma rowList_injective {n : ℕ} : Function.Injective (@rowList n) := by
  intro p q h
  have hrev : p.parts.sort (· ≤ ·) = q.parts.sort (· ≤ ·) := List.reverse_injective h
  apply Nat.Partition.ext
  rw [← Multiset.sort_eq (p.parts) (· ≤ ·), ← Multiset.sort_eq (q.parts) (· ≤ ·), hrev]

def rowLen {n : ℕ} (p : Nat.Partition n) (r : ℕ) : ℕ :=
  if h : r < (rowList p).length then (rowList p)[r] else 0

lemma rowLen_antitone {n : ℕ} (p : Nat.Partition n) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    rowLen p r₂ ≤ rowLen p r₁ := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  · unfold rowLen
    split_ifs with h₂ h₁
    · exact rowList_antitone p h₁ h₂ hlt
    · omega
    · exact Nat.zero_le _
    · exact le_rfl

lemma rowLen_pos_iff {n : ℕ} (p : Nat.Partition n) {r : ℕ} :
    0 < rowLen p r ↔ r < (rowList p).length := by
  unfold rowLen
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rowList_pos p (List.getElem_mem h)⟩
  · exact ⟨fun h0 => (Nat.lt_irrefl 0 h0).elim, fun hr => (h hr).elim⟩

lemma ext_rowLen {n : ℕ} {p q : Nat.Partition n} (h : ∀ r, rowLen p r = rowLen q r) : p = q := by
  have hlen : (rowList p).length = (rowList q).length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : 0 < rowLen q (rowList p).length := (rowLen_pos_iff q).mpr hlt
      rw [← h] at hpos
      exact (Nat.lt_irrefl _) ((rowLen_pos_iff p).mp hpos)
    · have hpos : 0 < rowLen p (rowList q).length := (rowLen_pos_iff p).mpr hgt
      rw [h] at hpos
      exact (Nat.lt_irrefl _) ((rowLen_pos_iff q).mp hpos)
  apply rowList_injective
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hi := h i
  simp only [rowLen, dif_pos hi₁, dif_pos hi₂] at hi
  exact hi

def rowStart {n : ℕ} (p : Nat.Partition n) (r : ℕ) : ℕ :=
  ((rowList p).take r).sum

lemma rowStart_zero {n : ℕ} (p : Nat.Partition n) : rowStart p 0 = 0 := by
  simp [rowStart]

lemma rowStart_succ {n : ℕ} (p : Nat.Partition n) (r : ℕ) :
    rowStart p (r + 1) = rowStart p r + rowLen p r := by
  unfold rowStart rowLen
  split_ifs with h
  · exact List.sum_take_succ (rowList p) r h
  · rw [not_lt] at h
    rw [List.take_of_length_le h, List.take_of_length_le (Nat.le_succ_of_le h), add_zero]

lemma rowStart_mono {n : ℕ} (p : Nat.Partition n) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    rowStart p r₁ ≤ rowStart p r₂ := by
  induction r₂ with
  | zero =>
    have h0 : r₁ = 0 := Nat.eq_zero_of_le_zero h
    subst h0
    exact le_rfl
  | succ r₂ ih =>
    rcases Nat.le_succ_iff.mp h with hle | rfl
    · exact le_trans (ih hle) (by rw [rowStart_succ]; omega)
    · exact le_rfl

lemma rowStart_length {n : ℕ} (p : Nat.Partition n) :
    rowStart p (rowList p).length = n := by
  rw [rowStart, List.take_of_length_le le_rfl, rowList_sum]

lemma rowStart_le_n {n : ℕ} (p : Nat.Partition n) (r : ℕ) : rowStart p r ≤ n := by
  by_cases h : r ≤ (rowList p).length
  · exact le_trans (rowStart_mono p h) (le_of_eq (rowStart_length p))
  · rw [not_le] at h
    rw [rowStart, List.take_of_length_le (le_of_lt h), rowList_sum]

lemma rowStart_eq_of_rowLen_eq {n : ℕ} {p q : Nat.Partition n} {k : ℕ}
    (h : ∀ j < k, rowLen p j = rowLen q j) : rowStart p k = rowStart q k := by
  induction k with
  | zero => rw [rowStart_zero, rowStart_zero]
  | succ k ih =>
    rw [rowStart_succ, rowStart_succ, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)),
      h k (Nat.lt_succ_self k)]

lemma exists_rowStart_gt {n : ℕ} (p : Nat.Partition n) (x : Fin n) :
    ∃ r, x.val < rowStart p (r + 1) := by
  refine ⟨(rowList p).length, ?_⟩
  have h1 : n = rowStart p (rowList p).length := (rowStart_length p).symm
  have h2 : rowStart p (rowList p).length ≤ rowStart p ((rowList p).length + 1) :=
    rowStart_mono p (Nat.le_succ _)
  omega

noncomputable def rowOf {n : ℕ} (p : Nat.Partition n) (x : Fin n) : ℕ :=
  Nat.find (exists_rowStart_gt p x)

noncomputable def colOf {n : ℕ} (p : Nat.Partition n) (x : Fin n) : ℕ :=
  x.val - rowStart p (rowOf p x)

lemma lt_rowStart_succ_rowOf {n : ℕ} (p : Nat.Partition n) (x : Fin n) :
    x.val < rowStart p (rowOf p x + 1) :=
  Nat.find_spec (exists_rowStart_gt p x)

lemma rowStart_rowOf_le {n : ℕ} (p : Nat.Partition n) (x : Fin n) :
    rowStart p (rowOf p x) ≤ x.val := by
  cases hr : rowOf p x with
  | zero => rw [rowStart_zero]; exact Nat.zero_le _
  | succ r =>
    have hlt : r < rowOf p x := by omega
    have hmin := Nat.find_min (exists_rowStart_gt p x) hlt
    omega

lemma rowStart_add_colOf {n : ℕ} (p : Nat.Partition n) (x : Fin n) :
    rowStart p (rowOf p x) + colOf p x = x.val := by
  unfold colOf
  have hle := rowStart_rowOf_le p x
  omega

lemma colOf_lt_rowLen {n : ℕ} (p : Nat.Partition n) (x : Fin n) :
    colOf p x < rowLen p (rowOf p x) := by
  have h1 := lt_rowStart_succ_rowOf p x
  rw [rowStart_succ] at h1
  have h2 := rowStart_rowOf_le p x
  unfold colOf
  omega

lemma rowOf_lt_length {n : ℕ} (p : Nat.Partition n) (x : Fin n) :
    rowOf p x < (rowList p).length :=
  (rowLen_pos_iff p).mp (lt_of_le_of_lt (Nat.zero_le _) (colOf_lt_rowLen p x))

lemma rowOf_lt_iff {n : ℕ} (p : Nat.Partition n) (x : Fin n) (k : ℕ) :
    rowOf p x < k ↔ x.val < rowStart p k := by
  constructor
  · intro h
    have h1 : x.val < rowStart p (rowOf p x + 1) := lt_rowStart_succ_rowOf p x
    have h2 : rowStart p (rowOf p x + 1) ≤ rowStart p k :=
      rowStart_mono p (by omega : rowOf p x + 1 ≤ k)
    exact lt_of_lt_of_le h1 h2
  · intro h
    cases k with
    | zero =>
      rw [rowStart_zero] at h
      omega
    | succ k' =>
      have hle : rowOf p x ≤ k' := Nat.find_min' (exists_rowStart_gt p x) h
      omega

lemma eq_of_rowOf_eq_colOf_eq {n : ℕ} (p : Nat.Partition n) {x y : Fin n}
    (hr : rowOf p x = rowOf p y) (hc : colOf p x = colOf p y) : x = y := by
  apply Fin.ext
  rw [← rowStart_add_colOf p x, ← rowStart_add_colOf p y, hr, hc]

def cellOf {n : ℕ} (p : Nat.Partition n) (r c : ℕ) (hc : c < rowLen p r) : Fin n :=
  ⟨rowStart p r + c, by
    have hle := rowStart_le_n p (r + 1)
    rw [rowStart_succ] at hle
    omega⟩

lemma rowOf_cellOf {n : ℕ} (p : Nat.Partition n) (r c : ℕ) (hc : c < rowLen p r) :
    rowOf p (cellOf p r c hc) = r := by
  have hle : rowOf p (cellOf p r c hc) ≤ r := by
    apply Nat.find_min' (exists_rowStart_gt p (cellOf p r c hc))
    change rowStart p r + c < rowStart p (r + 1)
    rw [rowStart_succ]
    omega
  have hnotlt : ¬ rowOf p (cellOf p r c hc) < r := by
    rw [rowOf_lt_iff]
    change ¬ rowStart p r + c < rowStart p r
    omega
  omega

lemma colOf_cellOf {n : ℕ} (p : Nat.Partition n) (r c : ℕ) (hc : c < rowLen p r) :
    colOf p (cellOf p r c hc) = c := by
  unfold colOf
  rw [rowOf_cellOf]
  change rowStart p r + c - rowStart p r = c
  omega

def partLt {n : ℕ} (μ lam : Nat.Partition n) : Prop :=
  ∃ i, (∀ j < i, rowLen μ j = rowLen lam j) ∧ rowLen μ i < rowLen lam i

lemma partLt_or_partLt_of_ne {n : ℕ} {p q : Nat.Partition n} (hne : p ≠ q) :
    partLt p q ∨ partLt q p := by
  have hex : ∃ r, rowLen p r ≠ rowLen q r := by
    by_contra hall
    exact hne (ext_rowLen (fun r => Classical.not_not.mp (fun hr => hall ⟨r, hr⟩)))
  let i := Nat.find hex
  have hmin : ∀ j < i, rowLen p j = rowLen q j := by
    intro j hj
    exact Classical.not_not.mp (Nat.find_min hex hj)
  have hspec : rowLen p i ≠ rowLen q i := Nat.find_spec hex
  rcases lt_or_gt_of_ne hspec with hlt | hgt
  · exact Or.inl ⟨i, hmin, hlt⟩
  · exact Or.inr ⟨i, fun j hj => (hmin j hj).symm, hgt⟩

noncomputable def rowStab {n : ℕ} (p : Nat.Partition n) : Subgroup (PermN n) where
  carrier := { σ | ∀ x : Fin n, rowOf p (σ x) = rowOf p x }
  one_mem' _ := rfl
  mul_mem' hσ hτ x := by rw [Equiv.Perm.mul_apply, hσ, hτ]
  inv_mem' {σ} hσ x := by
    have h := hσ (σ⁻¹ x)
    simpa using h.symm

noncomputable def colStab {n : ℕ} (p : Nat.Partition n) : Subgroup (PermN n) where
  carrier := { σ | ∀ x : Fin n, colOf p (σ x) = colOf p x }
  one_mem' _ := rfl
  mul_mem' hσ hτ x := by rw [Equiv.Perm.mul_apply, hσ, hτ]
  inv_mem' {σ} hσ x := by
    have h := hσ (σ⁻¹ x)
    simpa using h.symm

lemma rowStab_inter_colStab {n : ℕ} (p : Nat.Partition n) {σ : PermN n}
    (hr : σ ∈ rowStab p) (hc : σ ∈ colStab p) : σ = 1 := by
  refine Equiv.ext fun x => ?_
  rw [Equiv.Perm.one_apply]
  exact eq_of_rowOf_eq_colOf_eq p (hr x) (hc x)

lemma swap_mem_rowStab {n : ℕ} (p : Nat.Partition n) {x y : Fin n}
    (h : rowOf p x = rowOf p y) : Equiv.swap x y ∈ rowStab p := by
  intro z
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; exact h.symm
  · subst h2; exact h
  · rfl

lemma swap_mem_colStab {n : ℕ} (p : Nat.Partition n) {x y : Fin n}
    (h : colOf p x = colOf p y) : Equiv.swap x y ∈ colStab p := by
  intro z
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; exact h.symm
  · subst h2; exact h
  · rfl

/-! ### Fundamental Combinatorial Lemma for Young Symmetrizers -/

lemma exists_colStab_agree_below {n : ℕ} (μ lam : Nat.Partition n) (g : PermN n)
    (hno : ∀ x y : Fin n, x ≠ y → rowOf lam x = rowOf lam y →
      colOf μ (g⁻¹ x) ≠ colOf μ (g⁻¹ y)) :
    ∀ k : ℕ, (∀ j < k, rowLen μ j = rowLen lam j) →
      ∃ q ∈ colStab μ, ∀ x : Fin n, rowOf lam x < k → rowOf μ (q (g⁻¹ x)) = rowOf lam x := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨1, (colStab μ).one_mem, fun _ hx => (Nat.not_lt_zero _ hx).elim⟩
  | succ k ih =>
    intro hagree
    obtain ⟨q, hq_col, hq_row⟩ := ih (fun j hj => hagree j (Nat.lt_succ_of_lt hj))
    let φ : PermN n := q * g⁻¹
    have hφ_apply : ∀ x : Fin n, φ x = q (g⁻¹ x) := fun _ => rfl
    have hstart : rowStart μ k = rowStart lam k :=
      rowStart_eq_of_rowLen_eq (fun j hj => hagree j (Nat.lt_succ_of_lt hj))
    let S : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.val < rowStart lam k)
    have hS_lam : ∀ x : Fin n, x ∈ S ↔ rowOf lam x < k := by
      intro x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, rowOf_lt_iff]
    have hS_μ : ∀ z : Fin n, z ∈ S ↔ rowOf μ z < k := by
      intro z
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, rowOf_lt_iff, hstart]
    have hsub : S.image φ ⊆ S := by
      intro z hz
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hz
      rw [hS_μ, hφ_apply, hq_row x ((hS_lam x).mp hxS)]
      exact (hS_lam x).mp hxS
    have himg : S.image φ = S :=
      Finset.eq_of_subset_of_card_le hsub
        (le_of_eq (Finset.card_image_of_injective S φ.injective).symm)
    have hge : ∀ x : Fin n, k ≤ rowOf lam x → k ≤ rowOf μ (φ x) := by
      intro x hx
      by_contra hlt
      rw [not_le] at hlt
      have hmem : φ x ∈ S.image φ := himg.symm ▸ (hS_μ (φ x)).mpr hlt
      obtain ⟨y, hyS, hyφ⟩ := Finset.mem_image.mp hmem
      have hxy : y = x := φ.injective hyφ
      subst hxy
      have hxl : rowOf lam y < k := (hS_lam y).mp hyS
      omega
    have hstep : ∀ T : Finset (Fin n), (∀ x ∈ T, rowOf lam x = k) →
        ∃ q' ∈ colStab μ, (∀ z : Fin n, rowOf μ z < k → q' z = z) ∧
          (∀ x ∈ T, rowOf μ (q' (φ x)) = k) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨1, (colStab μ).one_mem, fun _ _ => rfl, by simp⟩
      | insert x T' hxT' ihT =>
        intro hT
        obtain ⟨q', hq'_col, hq'_fix, hq'_row⟩ :=
          ihT (fun y hy => hT y (Finset.mem_insert_of_mem hy))
        have hxk : rowOf lam x = k := hT x (Finset.mem_insert_self x T')
        let w : Fin n := q' (φ x)
        have hw_ge : k ≤ rowOf μ w := by
          by_contra hlt
          rw [not_le] at hlt
          have hqw : q' (φ x) = q' w := (hq'_fix w hlt).symm
          have hφw : φ x = w := q'.injective hqw
          have h1 : k ≤ rowOf μ (φ x) := hge x (le_of_eq hxk.symm)
          rw [hφw] at h1
          omega
        have hc_lt : colOf μ w < rowLen μ k :=
          lt_of_lt_of_le (colOf_lt_rowLen μ w) (rowLen_antitone μ hw_ge)
        let z₀ : Fin n := cellOf μ k (colOf μ w) hc_lt
        have hz₀_row : rowOf μ z₀ = k := rowOf_cellOf μ k (colOf μ w) hc_lt
        have hz₀_col : colOf μ z₀ = colOf μ w := colOf_cellOf μ k (colOf μ w) hc_lt
        let q'' : PermN n := Equiv.swap w z₀ * q'
        refine ⟨q'', (colStab μ).mul_mem (swap_mem_colStab μ hz₀_col.symm) hq'_col, ?_, ?_⟩
        · intro z hz
          rw [Equiv.Perm.mul_apply, hq'_fix z hz]
          have hzw : z ≠ w := fun h => by subst h; omega
          have hzz₀ : z ≠ z₀ := fun h => by subst h; omega
          exact Equiv.swap_apply_of_ne_of_ne hzw hzz₀
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyT'
          · rw [Equiv.Perm.mul_apply]
            change rowOf μ (Equiv.swap w z₀ w) = k
            rw [Equiv.swap_apply_left]
            exact hz₀_row
          · rw [Equiv.Perm.mul_apply]
            let u : Fin n := q' (φ y)
            have hu_row : rowOf μ u = k := hq'_row y hyT'
            have hyx : y ≠ x := fun h => hxT' (h ▸ hyT')
            have hyk : rowOf lam y = k := hT y (Finset.mem_insert_of_mem hyT')
            have hcol_ne : colOf μ (g⁻¹ y) ≠ colOf μ (g⁻¹ x) :=
              hno y x hyx (hyk.trans hxk.symm)
            have hu_col : colOf μ u = colOf μ (g⁻¹ y) :=
              (hq'_col (q (g⁻¹ y))).trans (hq_col (g⁻¹ y))
            have hw_col : colOf μ w = colOf μ (g⁻¹ x) :=
              (hq'_col (q (g⁻¹ x))).trans (hq_col (g⁻¹ x))
            have huw : u ≠ w := fun h =>
              hcol_ne (hu_col.symm.trans ((congrArg (colOf μ) h).trans hw_col))
            have huz₀ : u ≠ z₀ := fun h =>
              hcol_ne (hu_col.symm.trans (((congrArg (colOf μ) h).trans hz₀_col).trans hw_col))
            change rowOf μ (Equiv.swap w z₀ u) = k
            rw [Equiv.swap_apply_of_ne_of_ne huw huz₀]
            exact hu_row
    let Rk : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => rowOf lam x = k)
    obtain ⟨q', hq'_col, hq'_fix, hq'_row⟩ :=
      hstep Rk (fun x hx => (Finset.mem_filter.mp hx).2)
    refine ⟨q' * q, (colStab μ).mul_mem hq'_col hq_col, ?_⟩
    intro x hx
    rw [Equiv.Perm.mul_apply]
    rcases (Nat.lt_succ_iff.mp hx).lt_or_eq with hlt | heq
    · have hqx : rowOf μ (q (g⁻¹ x)) = rowOf lam x := hq_row x hlt
      have hqlt : rowOf μ (q (g⁻¹ x)) < k := by omega
      rw [hq'_fix (q (g⁻¹ x)) hqlt, hqx]
    · have hxRk : x ∈ Rk := Finset.mem_filter.mpr ⟨Finset.mem_univ x, heq⟩
      exact (hq'_row x hxRk).trans heq.symm

lemma exists_swap_of_partLt {n : ℕ} {μ lam : Nat.Partition n} (h : partLt μ lam) (g : PermN n) :
    ∃ x y : Fin n, x ≠ y ∧ rowOf lam x = rowOf lam y ∧ colOf μ (g⁻¹ x) = colOf μ (g⁻¹ y) := by
  obtain ⟨i, hagree, hlt⟩ := h
  by_contra hno
  have hno' : ∀ x y : Fin n, x ≠ y → rowOf lam x = rowOf lam y →
      colOf μ (g⁻¹ x) ≠ colOf μ (g⁻¹ y) :=
    fun x y hxy hr hc => hno ⟨x, y, hxy, hr, hc⟩
  obtain ⟨q, hq_col, hq_row⟩ := exists_colStab_agree_below μ lam g hno' i hagree
  let φ : PermN n := q * g⁻¹
  have hstart : rowStart μ i = rowStart lam i := rowStart_eq_of_rowLen_eq hagree
  let S : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.val < rowStart lam i)
  have hS_lam : ∀ x : Fin n, x ∈ S ↔ rowOf lam x < i := by
    intro x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, rowOf_lt_iff]
  have hS_μ : ∀ z : Fin n, z ∈ S ↔ rowOf μ z < i := by
    intro z
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, rowOf_lt_iff, hstart]
  have hsub : S.image φ ⊆ S := by
    intro z hz
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hz
    rw [hS_μ]
    change rowOf μ (q (g⁻¹ x)) < i
    rw [hq_row x ((hS_lam x).mp hxS)]
    exact (hS_lam x).mp hxS
  have himg : S.image φ = S :=
    Finset.eq_of_subset_of_card_le hsub
      (le_of_eq (Finset.card_image_of_injective S φ.injective).symm)
  have hge : ∀ x : Fin n, rowOf lam x = i → i ≤ rowOf μ (φ x) := by
    intro x hx
    by_contra hlt'
    rw [not_le] at hlt'
    have hmem : φ x ∈ S.image φ := himg.symm ▸ (hS_μ (φ x)).mpr hlt'
    obtain ⟨y, hyS, hyφ⟩ := Finset.mem_image.mp hmem
    have hxy : y = x := φ.injective hyφ
    subst hxy
    have hyl : rowOf lam y < i := (hS_lam y).mp hyS
    omega
  let f : Fin (rowLen lam i) → Fin (rowLen μ i) := fun c =>
    ⟨colOf μ (φ (cellOf lam i c.val c.isLt)),
      lt_of_lt_of_le (colOf_lt_rowLen μ _)
        (rowLen_antitone μ (hge _ (rowOf_cellOf lam i c.val c.isLt)))⟩
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ hfc
    have hcol : colOf μ (φ (cellOf lam i c₁.val c₁.isLt)) =
        colOf μ (φ (cellOf lam i c₂.val c₂.isLt)) := congrArg Fin.val hfc
    change colOf μ (q (g⁻¹ (cellOf lam i c₁.val c₁.isLt))) =
      colOf μ (q (g⁻¹ (cellOf lam i c₂.val c₂.isLt))) at hcol
    rw [hq_col (g⁻¹ (cellOf lam i c₁.val c₁.isLt)),
      hq_col (g⁻¹ (cellOf lam i c₂.val c₂.isLt))] at hcol
    by_contra hne
    have hcell_ne : cellOf lam i c₁.val c₁.isLt ≠ cellOf lam i c₂.val c₂.isLt := by
      intro heq
      have hc := congrArg (colOf lam) heq
      rw [colOf_cellOf, colOf_cellOf] at hc
      exact hne (Fin.ext hc)
    have hrow_eq : rowOf lam (cellOf lam i c₁.val c₁.isLt) =
        rowOf lam (cellOf lam i c₂.val c₂.isLt) := by
      rw [rowOf_cellOf, rowOf_cellOf]
    exact hno' _ _ hcell_ne hrow_eq hcol
  have hcard := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_fin] at hcard
  omega

lemma mem_rowStab_mul_colStab_or_exists_swap {n : ℕ} (p : Nat.Partition n) (g : PermN n) :
    (∃ σ ∈ rowStab p, ∃ τ ∈ colStab p, g = σ * τ) ∨
      (∃ x y : Fin n, x ≠ y ∧ rowOf p x = rowOf p y ∧ colOf p (g⁻¹ x) = colOf p (g⁻¹ y)) := by
  by_cases hex : ∃ x y : Fin n, x ≠ y ∧ rowOf p x = rowOf p y ∧ colOf p (g⁻¹ x) = colOf p (g⁻¹ y)
  · exact Or.inr hex
  · left
    have hno' : ∀ x y : Fin n, x ≠ y → rowOf p x = rowOf p y →
        colOf p (g⁻¹ x) ≠ colOf p (g⁻¹ y) :=
      fun x y hxy hr hc => hex ⟨x, y, hxy, hr, hc⟩
    obtain ⟨q, hq_col, hq_row⟩ :=
      exists_colStab_agree_below p p g hno' (rowList p).length (fun _ _ => rfl)
    have hqg : q * g⁻¹ ∈ rowStab p := by
      intro x
      exact hq_row x (rowOf_lt_length p x)
    have hσ : (q * g⁻¹)⁻¹ ∈ rowStab p := (rowStab p).inv_mem hqg
    refine ⟨(q * g⁻¹)⁻¹, hσ, q, hq_col, ?_⟩
    simp [mul_inv_rev]

/-! ### Young Symmetrizers in ℂ[S_n] -/

def sgn {n : ℕ} (σ : PermN n) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ)

lemma sgn_one {n : ℕ} : sgn (1 : PermN n) = 1 := by
  simp [sgn]

lemma sgn_mul {n : ℕ} (σ τ : PermN n) : sgn (σ * τ) = sgn σ * sgn τ := by
  simp [sgn, Units.val_mul]

lemma sgn_inv {n : ℕ} (σ : PermN n) : sgn σ⁻¹ = sgn σ := by
  simp [sgn]

lemma sgn_sq {n : ℕ} (σ : PermN n) : sgn σ * sgn σ = 1 := by
  calc sgn σ * sgn σ = sgn σ⁻¹ * sgn σ := by rw [sgn_inv]
    _ = sgn (σ⁻¹ * σ) := (sgn_mul σ⁻¹ σ).symm
    _ = 1 := by rw [inv_mul_cancel, sgn_one]

lemma sgn_swap {n : ℕ} {x y : Fin n} (h : x ≠ y) : sgn (Equiv.swap x y) = -1 := by
  simp [sgn, Equiv.Perm.sign_swap h]

lemma sgn_im {n : ℕ} (σ : PermN n) : (sgn σ).im = 0 :=
  Complex.intCast_im _

noncomputable def rowSum {n : ℕ} (p : Nat.Partition n) : Alg n :=
  ∑ σ : rowStab p, MonoidAlgebra.single (σ : PermN n) (1 : ℂ)

noncomputable def colSum {n : ℕ} (p : Nat.Partition n) : Alg n :=
  ∑ τ : colStab p, MonoidAlgebra.single (τ : PermN n) (sgn (τ : PermN n))

noncomputable def youngSymm {n : ℕ} (p : Nat.Partition n) : Alg n :=
  rowSum p * colSum p

lemma coeff_finset_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Alg n) (g : PermN n) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s ha ih => simp [ih]

lemma rowSum_mul_single {n : ℕ} (p : Nat.Partition n) {σ₀ : PermN n} (hσ₀ : σ₀ ∈ rowStab p) :
    rowSum p * MonoidAlgebra.single σ₀ (1 : ℂ) = rowSum p := by
  unfold rowSum
  rw [Finset.sum_mul]
  let s₀ : rowStab p := ⟨σ₀, hσ₀⟩
  refine Fintype.sum_bijective (· * s₀) (Group.mulRight_bijective s₀) _ _ fun σ => ?_
  change MonoidAlgebra.single (σ : PermN n) (1 : ℂ) * MonoidAlgebra.single σ₀ (1 : ℂ) =
    MonoidAlgebra.single ((σ : PermN n) * σ₀) (1 : ℂ)
  rw [MonoidAlgebra.single_mul_single, one_mul]

lemma single_mul_colSum {n : ℕ} (p : Nat.Partition n) {τ₀ : PermN n} (hτ₀ : τ₀ ∈ colStab p) :
    MonoidAlgebra.single τ₀ (1 : ℂ) * colSum p = sgn τ₀ • colSum p := by
  unfold colSum
  rw [Finset.mul_sum, Finset.smul_sum]
  let t₀ : colStab p := ⟨τ₀, hτ₀⟩
  refine Fintype.sum_bijective (t₀ * ·) (Group.mulLeft_bijective t₀) _ _ fun τ => ?_
  change MonoidAlgebra.single τ₀ (1 : ℂ) * MonoidAlgebra.single (τ : PermN n) (sgn (τ : PermN n)) =
    sgn τ₀ • MonoidAlgebra.single (τ₀ * (τ : PermN n)) (sgn (τ₀ * (τ : PermN n)))
  rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.smul_single, smul_eq_mul,
    sgn_mul, ← mul_assoc, sgn_sq, one_mul]

lemma rowSum_single_colSum_eq_zero_of_swap {n : ℕ} (μ lam : Nat.Partition n) (g : PermN n)
    {x y : Fin n} (hxy : x ≠ y) (hrow : rowOf lam x = rowOf lam y)
    (hcol : colOf μ (g⁻¹ x) = colOf μ (g⁻¹ y)) :
    rowSum lam * MonoidAlgebra.single g (1 : ℂ) * colSum μ = 0 := by
  let t : PermN n := Equiv.swap x y
  let t' : PermN n := Equiv.swap (g⁻¹ x) (g⁻¹ y)
  have ht : t ∈ rowStab lam := swap_mem_rowStab lam hrow
  have ht' : t' ∈ colStab μ := swap_mem_colStab μ hcol
  have htg : t * g = g * t' := by
    ext w
    simp only [t, t', Equiv.Perm.mul_apply]
    by_cases h1 : w = g⁻¹ x
    · subst h1
      simp
    · by_cases h2 : w = g⁻¹ y
      · subst h2
        simp
      · have hgx : g w ≠ x := fun h => h1 (by rw [← h]; simp)
        have hgy : g w ≠ y := fun h => h2 (by rw [← h]; simp)
        rw [Equiv.swap_apply_of_ne_of_ne hgx hgy, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hsgn : sgn t' = -1 := sgn_swap (fun h => hxy (g⁻¹.injective h))
  let z : Alg n := rowSum lam * MonoidAlgebra.single g (1 : ℂ) * colSum μ
  have hz : z = -z := by
    calc z = (rowSum lam * MonoidAlgebra.single t (1 : ℂ)) * MonoidAlgebra.single g (1 : ℂ) * colSum μ := by
            rw [rowSum_mul_single lam ht]
      _ = rowSum lam * MonoidAlgebra.single (t * g) (1 : ℂ) * colSum μ := by
            simp only [mul_assoc, MonoidAlgebra.single_mul_single, one_mul]
      _ = rowSum lam * MonoidAlgebra.single (g * t') (1 : ℂ) * colSum μ := by rw [htg]
      _ = rowSum lam * MonoidAlgebra.single g (1 : ℂ) * (MonoidAlgebra.single t' (1 : ℂ) * colSum μ) := by
            have hgt : MonoidAlgebra.single (g * t') (1 : ℂ) =
                MonoidAlgebra.single g (1 : ℂ) * MonoidAlgebra.single t' (1 : ℂ) := by
              rw [MonoidAlgebra.single_mul_single, one_mul]
            rw [hgt]; simp only [mul_assoc]
      _ = rowSum lam * MonoidAlgebra.single g (1 : ℂ) * (sgn t' • colSum μ) := by
            rw [single_mul_colSum μ ht']
      _ = -z := by rw [hsgn, neg_one_smul, mul_neg]
  have h2 : (2 : ℂ) • z = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hz
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

lemma rowSum_mul_colSum_eq_zero_of_partLt {n : ℕ} {μ lam : Nat.Partition n}
    (h : partLt μ lam) (x : Alg n) :
    rowSum lam * x * colSum μ = 0 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂, add_zero]
  | single g c =>
    have hsc : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : ℂ) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsc, mul_smul_comm, smul_mul_assoc]
    obtain ⟨u, v, huv, hrow, hcol⟩ := exists_swap_of_partLt h g
    rw [rowSum_single_colSum_eq_zero_of_swap μ lam g huv hrow hcol, smul_zero]

lemma youngSymm_mul_youngSymm_eq_zero_of_partLt {n : ℕ} {μ lam : Nat.Partition n}
    (h : partLt μ lam) (x : Alg n) :
    youngSymm lam * x * youngSymm μ = 0 := by
  unfold youngSymm
  calc rowSum lam * colSum lam * x * (rowSum μ * colSum μ)
      = rowSum lam * (colSum lam * x * rowSum μ) * colSum μ := by simp only [mul_assoc]
    _ = 0 := rowSum_mul_colSum_eq_zero_of_partLt h (colSum lam * x * rowSum μ)

lemma exists_rowSum_mul_colSum_eq_smul {n : ℕ} (p : Nat.Partition n) (x : Alg n) :
    ∃ α : ℂ, rowSum p * x * colSum p = α • youngSymm p := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x₁ x₂ h₁ h₂ =>
    obtain ⟨α₁, hα₁⟩ := h₁
    obtain ⟨α₂, hα₂⟩ := h₂
    refine ⟨α₁ + α₂, ?_⟩
    rw [mul_add, add_mul, hα₁, hα₂, add_smul]
  | single g c =>
    have hsc : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : ℂ) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsc, mul_smul_comm, smul_mul_assoc]
    rcases mem_rowStab_mul_colStab_or_exists_swap p g with ⟨σ, hσ, τ, hτ, rfl⟩ | ⟨u, v, huv, hrow, hcol⟩
    · refine ⟨c * sgn τ, ?_⟩
      have h1 : rowSum p * MonoidAlgebra.single (σ * τ) (1 : ℂ) * colSum p = sgn τ • youngSymm p := by
        calc rowSum p * MonoidAlgebra.single (σ * τ) (1 : ℂ) * colSum p
            = rowSum p * (MonoidAlgebra.single σ (1 : ℂ) * MonoidAlgebra.single τ (1 : ℂ)) * colSum p := by
                rw [MonoidAlgebra.single_mul_single, one_mul]
          _ = (rowSum p * MonoidAlgebra.single σ (1 : ℂ)) * (MonoidAlgebra.single τ (1 : ℂ) * colSum p) := by
                simp only [mul_assoc]
          _ = rowSum p * (sgn τ • colSum p) := by
                rw [rowSum_mul_single p hσ, single_mul_colSum p hτ]
          _ = sgn τ • youngSymm p := by
                rw [mul_smul_comm, youngSymm]
      rw [h1, smul_smul]
    · refine ⟨0, ?_⟩
      rw [rowSum_single_colSum_eq_zero_of_swap p p g huv hrow hcol, smul_zero, zero_smul]

lemma exists_youngSymm_mul_youngSymm {n : ℕ} (p : Nat.Partition n) (x : Alg n) :
    ∃ α : ℂ, youngSymm p * x * youngSymm p = α • youngSymm p := by
  obtain ⟨α, hα⟩ := exists_rowSum_mul_colSum_eq_smul p (colSum p * x * rowSum p)
  refine ⟨α, ?_⟩
  unfold youngSymm at hα ⊢
  calc rowSum p * colSum p * x * (rowSum p * colSum p)
      = rowSum p * (colSum p * x * rowSum p) * colSum p := by simp only [mul_assoc]
    _ = α • (rowSum p * colSum p) := hα

lemma youngSymm_coeff {n : ℕ} (p : Nat.Partition n) (g : PermN n) :
    (youngSymm p).coeff g =
      ∑ σ : rowStab p, ∑ τ : colStab p,
        if (σ : PermN n) * (τ : PermN n) = g then sgn (τ : PermN n) else 0 := by
  unfold youngSymm rowSum colSum
  rw [Finset.sum_mul, coeff_finset_sum_apply]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum, coeff_finset_sum_apply]
  apply Finset.sum_congr rfl
  intro τ _
  rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma youngSymm_coeff_one {n : ℕ} (p : Nat.Partition n) : (youngSymm p).coeff 1 = 1 := by
  rw [youngSymm_coeff]
  rw [Finset.sum_eq_single (1 : rowStab p)]
  · rw [Finset.sum_eq_single (1 : colStab p)]
    · simp [sgn_one]
    · intro τ _ hτ
      simp only [Subgroup.coe_one, one_mul, ite_eq_right_iff]
      intro h
      exact (hτ (Subtype.ext h)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro σ _ hσ
    apply Finset.sum_eq_zero
    intro τ _
    simp only [ite_eq_right_iff]
    intro h
    have hinv : (σ : PermN n) = (τ : PermN n)⁻¹ := eq_inv_of_mul_eq_one_left h
    have hmem : (σ : PermN n) ∈ colStab p := hinv ▸ (colStab p).inv_mem τ.2
    exact (hσ (Subtype.ext (rowStab_inter_colStab p σ.2 hmem))).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma youngSymm_coeff_im {n : ℕ} (p : Nat.Partition n) (g : PermN n) :
    ((youngSymm p).coeff g).im = 0 := by
  rw [youngSymm_coeff, Complex.im_sum]
  apply Finset.sum_eq_zero
  intro σ _
  rw [Complex.im_sum]
  apply Finset.sum_eq_zero
  intro τ _
  split_ifs
  · exact sgn_im _
  · exact Complex.zero_im

lemma coeff_mul_im_eq_zero {n : ℕ} {x y : Alg n}
    (hx : ∀ g, (x.coeff g).im = 0) (hy : ∀ g, (y.coeff g).im = 0) (g : PermN n) :
    ((x * y).coeff g).im = 0 := by
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, Complex.im_sum]
  apply Finset.sum_eq_zero
  intro h _
  rw [Complex.mul_im, hx h, hy (h⁻¹ * g), mul_zero, zero_mul, add_zero]

/-! ### Non-vanishing of the Young Symmetrizer Scalar via Trace -/

lemma trace_eq_zero_of_sq_eq_zero {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : Module.End ℂ M) (hf : f * f = 0) : LinearMap.trace ℂ M f = 0 := by
  obtain ⟨L, hL⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  let π : Module.End ℂ M := (LinearMap.ker f).projection L hL
  have h1 : π * f = f := by
    refine LinearMap.ext fun x => ?_
    have hfx : f x ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker]
      exact LinearMap.congr_fun hf x
    exact Submodule.projection_apply_of_mem_left hL hfx
  have h2 : f * π = 0 := by
    refine LinearMap.ext fun x => ?_
    exact LinearMap.mem_ker.mp (Submodule.projection_apply_mem hL x)
  rw [← h1, LinearMap.trace_mul_comm, h2, map_zero]

noncomputable def youngScalar {n : ℕ} (p : Nat.Partition n) : ℂ :=
  (youngSymm p * youngSymm p).coeff 1

lemma youngSymm_sq {n : ℕ} (p : Nat.Partition n) :
    youngSymm p * youngSymm p = youngScalar p • youngSymm p := by
  obtain ⟨α, hα⟩ := exists_youngSymm_mul_youngSymm p 1
  rw [mul_one] at hα
  have hval : youngScalar p = α := by
    unfold youngScalar
    rw [hα, MonoidAlgebra.coeff_smul_apply, youngSymm_coeff_one, smul_eq_mul, mul_one]
  rw [hval]
  exact hα

lemma youngScalar_im {n : ℕ} (p : Nat.Partition n) : (youngScalar p).im = 0 :=
  coeff_mul_im_eq_zero (youngSymm_coeff_im p) (youngSymm_coeff_im p) 1

lemma youngScalar_ne_zero {n : ℕ} (p : Nat.Partition n) : youngScalar p ≠ 0 := by
  intro h0
  have hsq : youngSymm p * youngSymm p = 0 := by
    rw [youngSymm_sq, h0, zero_smul]
  let R : Module.End ℂ (Alg n) := LinearMap.mulRight ℂ (youngSymm p)
  have hRsq : R * R = 0 := by
    refine LinearMap.ext fun x => ?_
    change (x * youngSymm p) * youngSymm p = 0
    rw [mul_assoc, hsq, mul_zero]
  have htr0 : LinearMap.trace ℂ (Alg n) R = 0 := trace_eq_zero_of_sq_eq_zero R hRsq
  let b := MonoidAlgebra.basis (PermN n) ℂ
  have htr : LinearMap.trace ℂ (Alg n) R = (Fintype.card (PermN n) : ℂ) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b R, Matrix.trace]
    trans ∑ _g : PermN n, (1 : ℂ)
    · apply Finset.sum_congr rfl
      intro g _
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
      change (MonoidAlgebra.single g (1 : ℂ) * youngSymm p).coeff g = 1
      rw [MonoidAlgebra.coeff_single_mul_apply, one_mul, inv_mul_cancel, youngSymm_coeff_one]
    · simp
  rw [htr] at htr0
  exact (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := PermN n))) htr0

/-! ### Real Idempotents and Simple Left Ideals (Specht Modules) -/

noncomputable def idem {n : ℕ} (p : Nat.Partition n) : Alg n :=
  (youngScalar p)⁻¹ • youngSymm p

lemma idem_mul_idem {n : ℕ} (p : Nat.Partition n) : idem p * idem p = idem p := by
  unfold idem
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, youngSymm_sq, smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ (youngScalar_ne_zero p), mul_one]

lemma idem_coeff_one {n : ℕ} (p : Nat.Partition n) : (idem p).coeff 1 = (youngScalar p)⁻¹ := by
  unfold idem
  rw [MonoidAlgebra.coeff_smul_apply, youngSymm_coeff_one, smul_eq_mul, mul_one]

lemma idem_ne_zero {n : ℕ} (p : Nat.Partition n) : idem p ≠ 0 := by
  intro h0
  have h1 : (idem p).coeff 1 = 0 := by
    rw [h0, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  rw [idem_coeff_one] at h1
  exact inv_ne_zero (youngScalar_ne_zero p) h1

lemma idem_coeff_im {n : ℕ} (p : Nat.Partition n) (g : PermN n) : ((idem p).coeff g).im = 0 := by
  unfold idem
  rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, Complex.mul_im,
    Complex.inv_im, youngScalar_im p, youngSymm_coeff_im p g]
  simp

lemma exists_idem_mul_idem {n : ℕ} (p : Nat.Partition n) (x : Alg n) :
    ∃ α : ℂ, idem p * x * idem p = α • idem p := by
  obtain ⟨β, hβ⟩ := exists_youngSymm_mul_youngSymm p x
  refine ⟨(youngScalar p)⁻¹ * β, ?_⟩
  unfold idem
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, hβ, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

lemma idem_mul_idem_eq_zero_of_partLt {n : ℕ} {μ lam : Nat.Partition n}
    (h : partLt μ lam) (x : Alg n) : idem lam * x * idem μ = 0 := by
  unfold idem
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    youngSymm_mul_youngSymm_eq_zero_of_partLt h x, smul_zero, smul_zero]

noncomputable def spechtIdeal {n : ℕ} (p : Nat.Partition n) : Submodule (Alg n) (Alg n) :=
  Submodule.span (Alg n) {idem p}

lemma mem_spechtIdeal_idem {n : ℕ} (p : Nat.Partition n) : idem p ∈ spechtIdeal p :=
  Submodule.subset_span (Set.mem_singleton _)

lemma mem_spechtIdeal_iff {n : ℕ} (p : Nat.Partition n) {x : Alg n} :
    x ∈ spechtIdeal p ↔ x * idem p = x := by
  rw [spechtIdeal, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    change (r * idem p) * idem p = r * idem p
    rw [mul_assoc, idem_mul_idem]
  · intro hx
    exact ⟨x, hx⟩

lemma spechtIdeal_isSimple {n : ℕ} (p : Nat.Partition n) :
    IsSimpleModule (Alg n) (spechtIdeal p) := by
  haveI : NeZero (Nat.card (PermN n) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (Nat.card_pos (α := PermN n)).ne'⟩
  rw [isSimpleModule_iff]
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
  · intro h
    have hmem : (⟨idem p, mem_spechtIdeal_idem p⟩ : spechtIdeal p) ∈
        (⊥ : Submodule (Alg n) (spechtIdeal p)) := by
      rw [h]
      trivial
    rw [Submodule.mem_bot] at hmem
    exact idem_ne_zero p (congrArg Subtype.val hmem)
  · intro P
    obtain ⟨Q, hPQ⟩ := MonoidAlgebra.Submodule.exists_isCompl P
    let π : spechtIdeal p →ₗ[Alg n] spechtIdeal p := P.projection Q hPQ
    let e0 : spechtIdeal p := ⟨idem p, mem_spechtIdeal_idem p⟩
    let y : Alg n := (π e0).1
    have hy_right : y * idem p = y := (mem_spechtIdeal_iff p).mp (π e0).2
    have hy_left : idem p * y = y := by
      have h1 : idem p • e0 = e0 := Subtype.ext (idem_mul_idem p)
      have h2 : π e0 = idem p • π e0 := by
        rw [← map_smul π (idem p) e0, h1]
      exact (congrArg Subtype.val h2).symm
    have hy_sand : idem p * y * idem p = y := by rw [hy_left, hy_right]
    obtain ⟨α, hα⟩ := exists_idem_mul_idem p y
    rw [hy_sand] at hα
    have hπe0 : π e0 = (algebraMap ℂ (Alg n) α) • e0 := by
      apply Subtype.ext
      change y = algebraMap ℂ (Alg n) α * idem p
      rw [← Algebra.smul_def, hα]
    have hidem_π : π (π e0) = π e0 :=
      Submodule.projection_apply_of_mem_left hPQ (Submodule.projection_apply_mem hPQ e0)
    have hαsq : (α * α) • idem p = α • idem p := by
      have h1 : π (π e0) = (algebraMap ℂ (Alg n) (α * α)) • e0 := by
        rw [hπe0, map_smul, hπe0, smul_smul, map_mul]
      rw [hidem_π, hπe0] at h1
      have h2 := congrArg Subtype.val h1
      change algebraMap ℂ (Alg n) α * idem p = algebraMap ℂ (Alg n) (α * α) * idem p at h2
      rw [← Algebra.smul_def, ← Algebra.smul_def] at h2
      exact h2.symm
    have hα_cases : α = 0 ∨ α = 1 := by
      have hsub : (α * α - α) • idem p = 0 := by rw [sub_smul, hαsq, sub_self]
      have hzero : α * α - α = 0 := (smul_eq_zero.mp hsub).resolve_right (idem_ne_zero p)
      have hmul : α * (α - 1) = 0 := by rw [mul_sub, mul_one]; exact hzero
      rcases mul_eq_zero.mp hmul with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    rcases hα_cases with rfl | rfl
    · left
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_bot]
      have hv_eq : v = v.1 • e0 := Subtype.ext ((mem_spechtIdeal_iff p).mp v.2).symm
      have hπv : π v = v := Submodule.projection_apply_of_mem_left hPQ hv
      rw [← hπv, hv_eq, map_smul, hπe0, map_zero, zero_smul, smul_zero]
    · right
      rw [eq_top_iff]
      intro v _
      have he0_mem : e0 ∈ P := by
        have h1 : π e0 ∈ P := Submodule.projection_apply_mem hPQ e0
        rw [hπe0, map_one, one_smul] at h1
        exact h1
      have hv_eq : v = v.1 • e0 := Subtype.ext ((mem_spechtIdeal_iff p).mp v.2).symm
      rw [hv_eq]
      exact P.smul_mem v.1 he0_mem

noncomputable abbrev spechtSpace {n : ℕ} (p : Nat.Partition n) : Submodule ℂ (Alg n) :=
  (spechtIdeal p).restrictScalars ℂ

noncomputable def spechtRep {n : ℕ} (p : Nat.Partition n) :
    Representation ℂ (PermN n) (spechtSpace p) where
  toFun σ :=
    { toFun := fun x => ⟨MonoidAlgebra.single σ (1 : ℂ) * x.1,
        (spechtIdeal p).smul_mem (MonoidAlgebra.single σ (1 : ℂ)) x.2⟩
      map_add' := fun x y => Subtype.ext (mul_add (MonoidAlgebra.single σ (1 : ℂ)) x.1 y.1)
      map_smul' := fun c x => Subtype.ext (mul_smul_comm c (MonoidAlgebra.single σ (1 : ℂ)) x.1) }
  map_one' := LinearMap.ext fun x => Subtype.ext (by
    change MonoidAlgebra.single (1 : PermN n) (1 : ℂ) * x.1 = x.1
    rw [← MonoidAlgebra.one_def, one_mul])
  map_mul' := fun σ τ => LinearMap.ext fun x => Subtype.ext (by
    change MonoidAlgebra.single (σ * τ) (1 : ℂ) * x.1 =
      MonoidAlgebra.single σ (1 : ℂ) * (MonoidAlgebra.single τ (1 : ℂ) * x.1)
    rw [← mul_assoc, MonoidAlgebra.single_mul_single, one_mul])

lemma spechtRep_asAlgebraHom_val {n : ℕ} (p : Nat.Partition n) (r : Alg n) (x : spechtSpace p) :
    ((spechtRep p).asAlgebraHom r x).1 = r * x.1 := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r₁ r₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, h₁, h₂, add_mul]
  | single σ c =>
    rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, Submodule.coe_smul]
    change c • (MonoidAlgebra.single σ (1 : ℂ) * x.1) = MonoidAlgebra.single σ c * x.1
    rw [← smul_mul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

noncomputable def spechtIdealEquivAsModule {n : ℕ} (p : Nat.Partition n) :
    spechtIdeal p ≃ₗ[Alg n] (spechtRep p).asModule where
  toFun x := (spechtRep p).asModuleEquiv.symm ⟨x.1, x.2⟩
  invFun x := ⟨((spechtRep p).asModuleEquiv x).1, ((spechtRep p).asModuleEquiv x).2⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := (spechtRep p).asModuleEquiv.injective (Subtype.ext (by simp))
  map_add' x y := (spechtRep p).asModuleEquiv.injective (Subtype.ext (by simp))
  map_smul' r x := (spechtRep p).asModuleEquiv.injective (Subtype.ext (by
    simp only [RingHom.id_apply, Representation.asModuleEquiv_map_smul,
      LinearEquiv.apply_symm_apply, spechtRep_asAlgebraHom_val]
    rfl))

instance spechtRep_isIrreducible {n : ℕ} (p : Nat.Partition n) : (spechtRep p).IsIrreducible := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  exact (spechtIdealEquivAsModule p).isSimpleModule_iff.mp (spechtIdeal_isSimple p)

lemma equiv_spechtRep_mul_val {n : ℕ} {p q : Nat.Partition n}
    (φ : (spechtRep p).Equiv (spechtRep q)) (r : Alg n) (v : spechtSpace p) :
    (φ ⟨r * v.1, (spechtIdeal p).smul_mem r v.2⟩).1 = r * (φ v).1 := by
  induction r using MonoidAlgebra.induction_linear with
  | zero =>
    have h0 : (⟨(0 : Alg n) * v.1, (spechtIdeal p).smul_mem 0 v.2⟩ : spechtSpace p) = 0 :=
      Subtype.ext (zero_mul v.1)
    rw [h0, map_zero, Submodule.coe_zero, zero_mul]
  | add r₁ r₂ h₁ h₂ =>
    have hadd : (⟨(r₁ + r₂) * v.1, (spechtIdeal p).smul_mem (r₁ + r₂) v.2⟩ : spechtSpace p) =
        ⟨r₁ * v.1, (spechtIdeal p).smul_mem r₁ v.2⟩ +
        ⟨r₂ * v.1, (spechtIdeal p).smul_mem r₂ v.2⟩ :=
      Subtype.ext (add_mul r₁ r₂ v.1)
    rw [hadd, map_add, Submodule.coe_add, h₁, h₂, add_mul]
  | single σ c =>
    have hsmul : (⟨MonoidAlgebra.single σ c * v.1,
        (spechtIdeal p).smul_mem (MonoidAlgebra.single σ c) v.2⟩ : spechtSpace p) =
        c • spechtRep p σ v := by
      apply Subtype.ext
      change MonoidAlgebra.single σ c * v.1 = c • (MonoidAlgebra.single σ (1 : ℂ) * v.1)
      rw [← smul_mul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, map_smul]
    have hint : φ (spechtRep p σ v) = spechtRep q σ (φ v) :=
      LinearMap.congr_fun (φ.toIntertwiningMap.isIntertwining' σ) v
    rw [hint, Submodule.coe_smul]
    change c • (MonoidAlgebra.single σ (1 : ℂ) * (φ v).1) = MonoidAlgebra.single σ c * (φ v).1
    rw [← smul_mul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

lemma spechtRep_not_equiv_of_partLt {n : ℕ} {μ lam : Nat.Partition n} (h : partLt μ lam) :
    IsEmpty ((spechtRep lam).Equiv (spechtRep μ)) := by
  refine ⟨fun φ => ?_⟩
  let e0 : spechtSpace lam := ⟨idem lam, mem_spechtIdeal_idem lam⟩
  have he_mul : (⟨idem lam * e0.1, (spechtIdeal lam).smul_mem (idem lam) e0.2⟩ : spechtSpace lam) =
      e0 := Subtype.ext (idem_mul_idem lam)
  have h1 : (φ e0).1 = idem lam * (φ e0).1 := by
    have := equiv_spechtRep_mul_val φ (idem lam) e0
    rw [he_mul] at this
    exact this
  have h2 : (φ e0).1 * idem μ = (φ e0).1 := (mem_spechtIdeal_iff μ).mp (φ e0).2
  have h3 : (φ e0).1 = 0 := by
    calc (φ e0).1 = (φ e0).1 * idem μ := h2.symm
      _ = idem lam * (φ e0).1 * idem μ := by rw [← h1]
      _ = 0 := idem_mul_idem_eq_zero_of_partLt h (φ e0).1
  have hφ0 : φ e0 = 0 := Subtype.ext h3
  have he0 : e0 = 0 := EquivLike.injective φ (hφ0.trans (map_zero φ).symm)
  exact idem_ne_zero lam (congrArg Subtype.val he0)

lemma spechtRep_not_equiv {n : ℕ} {p q : Nat.Partition n} (hne : p ≠ q) :
    IsEmpty ((spechtRep p).Equiv (spechtRep q)) := by
  rcases partLt_or_partLt_of_ne hne with hlt | hgt
  · exact ⟨fun φ => (spechtRep_not_equiv_of_partLt hlt).false φ.symm⟩
  · exact spechtRep_not_equiv_of_partLt hgt

/-! ### Conjugacy Classes of S_n and Exhaustiveness via Character Orthogonality -/

def permPartition {n : ℕ} (σ : PermN n) : Nat.Partition n where
  parts := σ.cycleType + Multiset.replicate (n - σ.support.card) 1
  parts_pos {k hk} := by
    rcases Multiset.mem_add.mp hk with hk | hk
    · exact lt_trans zero_lt_one (Equiv.Perm.one_lt_of_mem_cycleType hk)
    · rw [Multiset.eq_of_mem_replicate hk]; exact zero_lt_one
  parts_sum := by
    rw [Multiset.sum_add, Equiv.Perm.sum_cycleType, Multiset.sum_replicate, smul_eq_mul, mul_one]
    have hle : σ.support.card ≤ n := by simpa using σ.support.card_le_univ
    omega

lemma filter_permPartition_eq_cycleType {n : ℕ} (σ : PermN n) :
    (permPartition σ).parts.filter (2 ≤ ·) = σ.cycleType := by
  rw [permPartition, Multiset.filter_add,
    Multiset.filter_eq_self.mpr (fun _ => Equiv.Perm.two_le_of_mem_cycleType),
    Multiset.filter_eq_nil.mpr (fun a ha => by rw [Multiset.eq_of_mem_replicate ha]; omega),
    add_zero]

lemma permPartition_eq_iff_isConj {n : ℕ} {σ τ : PermN n} :
    permPartition σ = permPartition τ ↔ IsConj σ τ := by
  rw [Equiv.Perm.isConj_iff_cycleType_eq]
  constructor
  · intro h
    rw [← filter_permPartition_eq_cycleType σ, ← filter_permPartition_eq_cycleType τ, h]
  · intro h
    apply Nat.Partition.ext
    change σ.cycleType + Multiset.replicate (n - σ.support.card) 1 =
      τ.cycleType + Multiset.replicate (n - τ.support.card) 1
    rw [← Equiv.Perm.sum_cycleType, ← Equiv.Perm.sum_cycleType, h]

lemma permPartition_surjective {n : ℕ} : Function.Surjective (@permPartition n) := by
  intro p
  let m : Multiset ℕ := p.parts.filter (2 ≤ ·)
  let m₁ : Multiset ℕ := p.parts.filter (fun a => ¬ 2 ≤ a)
  have hsplit : p.parts = m + m₁ := (Multiset.filter_add_not (2 ≤ ·) p.parts).symm
  have hsum_split : m.sum + m₁.sum = n := by
    rw [← Multiset.sum_add, ← hsplit, p.parts_sum]
  have hsum_le : m.sum ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  have h2 : ∀ a ∈ m, 2 ≤ a := fun a ha => (Multiset.mem_filter.mp ha).2
  obtain ⟨σ, hσ⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin n)).mpr ⟨hsum_le, h2⟩
  refine ⟨σ, ?_⟩
  have hm₁_rep : m₁ = Multiset.replicate (Multiset.card m₁) 1 := by
    apply Multiset.eq_replicate_card.mpr
    intro a ha
    have hmem := Multiset.mem_filter.mp ha
    have hpos := p.parts_pos hmem.1
    omega
  have hm₁_sum : m₁.sum = Multiset.card m₁ := by
    conv_lhs => rw [hm₁_rep]
    rw [Multiset.sum_replicate, smul_eq_mul, mul_one]
  have hcard : Multiset.card m₁ = n - σ.support.card := by
    rw [← Equiv.Perm.sum_cycleType, hσ]
    omega
  apply Nat.Partition.ext
  rw [hsplit, ← hσ, hm₁_rep, hcard]
  rfl

noncomputable def conjClassesToPartition (n : ℕ) : ConjClasses (PermN n) → Nat.Partition n :=
  Quotient.lift (s := IsConj.setoid (PermN n)) (@permPartition n)
    (fun _ _ h => permPartition_eq_iff_isConj.mpr h)

noncomputable def conjClassesEquivPartition (n : ℕ) :
    ConjClasses (PermN n) ≃ Nat.Partition n :=
  Equiv.ofBijective (conjClassesToPartition n)
    ⟨fun a b hab => by
      obtain ⟨σ, rfl⟩ := ConjClasses.exists_rep a
      obtain ⟨τ, rfl⟩ := ConjClasses.exists_rep b
      rw [ConjClasses.mk_eq_mk_iff_isConj]
      exact permPartition_eq_iff_isConj.mp hab,
     fun p => by
      obtain ⟨σ, rfl⟩ := permPartition_surjective p
      exact ⟨ConjClasses.mk σ, rfl⟩⟩

lemma exists_spechtRep_equiv {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (PermN n) V) [ρ.IsIrreducible] :
    ∃ p : Nat.Partition n, Nonempty ((spechtRep p).Equiv ρ) := by
  by_contra hnone
  have hnone' : ∀ p : Nat.Partition n, ¬ Nonempty ((spechtRep p).Equiv ρ) :=
    fun p hp => hnone ⟨p, hp⟩
  haveI : Invertible (Nat.card (PermN n) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := PermN n)).ne')
  let classChar : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (τ : Representation ℂ (PermN n) W), ConjClasses (PermN n) → ℂ :=
    fun τ => Quotient.lift (s := IsConj.setoid (PermN n)) τ.character (fun σ₁ σ₂ h => by
      obtain ⟨g, rfl⟩ := isConj_iff.mp h
      exact (τ.char_conj σ₁ g).symm)
  let v : Option (Nat.Partition n) → (ConjClasses (PermN n) → ℂ) :=
    fun o => match o with
      | some p => classChar (spechtRep p)
      | none => classChar ρ
  let rawChar : Option (Nat.Partition n) → PermN n → ℂ :=
    fun o g => v o (ConjClasses.mk g)
  have hraw_some : ∀ p g, rawChar (some p) g = (spechtRep p).character g := fun _ _ => rfl
  have hraw_none : ∀ g, rawChar none g = ρ.character g := fun _ => rfl
  have hortho : ∀ i j : Option (Nat.Partition n),
      (Nat.card (PermN n) : ℂ)⁻¹ * ∑ g : PermN n, rawChar i g * rawChar j g⁻¹ =
        if i = j then 1 else 0 := by
    intro i j
    cases i with
    | none =>
      cases j with
      | none =>
        have h := Representation.char_orthonormal ρ ρ
        rw [if_pos ⟨Representation.Equiv.refl ρ⟩] at h
        simpa [hraw_none] using h
      | some q =>
        have h := Representation.char_orthonormal ρ (spechtRep q)
        rw [if_neg (hnone' q)] at h
        simpa [hraw_none, hraw_some] using h
    | some p =>
      cases j with
      | none =>
        have h := Representation.char_orthonormal (spechtRep p) ρ
        have hne : ¬ Nonempty (ρ.Equiv (spechtRep p)) := fun ⟨e⟩ => hnone' p ⟨e.symm⟩
        rw [if_neg hne] at h
        simpa [hraw_some, hraw_none] using h
      | some q =>
        by_cases hpq : p = q
        · subst hpq
          have h := Representation.char_orthonormal (spechtRep p) (spechtRep p)
          rw [if_pos ⟨Representation.Equiv.refl (spechtRep p)⟩] at h
          simpa [hraw_some] using h
        · have h := Representation.char_orthonormal (spechtRep p) (spechtRep q)
          have hne : ¬ Nonempty ((spechtRep q).Equiv (spechtRep p)) :=
            not_nonempty_iff.mpr (spechtRep_not_equiv (Ne.symm hpq))
          rw [if_neg hne] at h
          simpa [hraw_some, hpq] using h
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hpoint : ∀ g : PermN n, (∑ i : Option (Nat.Partition n), c i * rawChar i g) = 0 := by
      intro g
      have h := congrFun hc (ConjClasses.mk g)
      simpa [rawChar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
    have h0 : (Nat.card (PermN n) : ℂ)⁻¹ *
        ∑ g : PermN n, (∑ i : Option (Nat.Partition n), c i * rawChar i g) * rawChar j g⁻¹ = 0 := by
      simp [hpoint]
    have hcalc : (Nat.card (PermN n) : ℂ)⁻¹ *
        ∑ g : PermN n, (∑ i : Option (Nat.Partition n), c i * rawChar i g) * rawChar j g⁻¹ = c j := by
      calc (Nat.card (PermN n) : ℂ)⁻¹ *
            ∑ g : PermN n, (∑ i : Option (Nat.Partition n), c i * rawChar i g) * rawChar j g⁻¹
          = (Nat.card (PermN n) : ℂ)⁻¹ *
            ∑ g : PermN n, ∑ i : Option (Nat.Partition n), c i * (rawChar i g * rawChar j g⁻¹) := by
              congr 1
              apply Finset.sum_congr rfl
              intro g _
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro i _
              ring
        _ = (Nat.card (PermN n) : ℂ)⁻¹ *
            ∑ i : Option (Nat.Partition n), ∑ g : PermN n, c i * (rawChar i g * rawChar j g⁻¹) := by
              rw [Finset.sum_comm]
        _ = ∑ i : Option (Nat.Partition n), c i *
            ((Nat.card (PermN n) : ℂ)⁻¹ * ∑ g : PermN n, rawChar i g * rawChar j g⁻¹) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              rw [← Finset.mul_sum]
              ring
        _ = ∑ i : Option (Nat.Partition n), c i * (if i = j then 1 else 0) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [hortho i j]
        _ = c j := by simp
    exact hcalc.symm.trans h0
  have hle : Fintype.card (Option (Nat.Partition n)) ≤
      Module.finrank ℂ (ConjClasses (PermN n) → ℂ) :=
    hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option,
    Fintype.card_congr (conjClassesEquivPartition n)] at hle
  omega

/-! ### Invariant Symmetric Nondegenerate Bilinear Form on Specht Modules -/

noncomputable def algBilin (n : ℕ) : LinearMap.BilinForm ℂ (Alg n) :=
  LinearMap.mk₂ ℂ
    (fun x y => ∑ g : PermN n, x.coeff g * y.coeff g)
    (fun x₁ x₂ y => by simp [add_mul, Finset.sum_add_distrib])
    (fun c x y => by simp [Finset.mul_sum, mul_assoc])
    (fun x y₁ y₂ => by simp [mul_add, Finset.sum_add_distrib])
    (fun c x y => by simp [Finset.mul_sum, mul_left_comm])

lemma algBilin_apply {n : ℕ} (x y : Alg n) :
    algBilin n x y = ∑ g : PermN n, x.coeff g * y.coeff g := rfl

lemma algBilin_symm {n : ℕ} (x y : Alg n) : algBilin n x y = algBilin n y x := by
  rw [algBilin_apply, algBilin_apply]
  exact Finset.sum_congr rfl fun g _ => mul_comm _ _

lemma algBilin_left_inv {n : ℕ} (σ : PermN n) (x y : Alg n) :
    algBilin n (MonoidAlgebra.single σ (1 : ℂ) * x) (MonoidAlgebra.single σ (1 : ℂ) * y) =
      algBilin n x y := by
  rw [algBilin_apply, algBilin_apply]
  simp only [MonoidAlgebra.coeff_single_mul_apply, one_mul]
  exact Fintype.sum_bijective (σ⁻¹ * ·) (Group.mulLeft_bijective σ⁻¹) _ _ fun _ => rfl

noncomputable def spechtBilin {n : ℕ} (p : Nat.Partition n) :
    LinearMap.BilinForm ℂ (spechtSpace p) :=
  LinearMap.mk₂ ℂ
    (fun x y => algBilin n x.1 y.1)
    (fun x₁ x₂ y => by rw [Submodule.coe_add, map_add, LinearMap.add_apply])
    (fun c x y => by rw [Submodule.coe_smul, map_smul, LinearMap.smul_apply])
    (fun x y₁ y₂ => by rw [Submodule.coe_add, map_add])
    (fun c x y => by rw [Submodule.coe_smul, map_smul])

lemma spechtBilin_apply {n : ℕ} (p : Nat.Partition n) (x y : spechtSpace p) :
    spechtBilin p x y = ∑ g : PermN n, x.1.coeff g * y.1.coeff g := rfl

lemma spechtBilin_symm {n : ℕ} (p : Nat.Partition n) (x y : spechtSpace p) :
    spechtBilin p x y = spechtBilin p y x :=
  algBilin_symm x.1 y.1

lemma spechtBilin_inv {n : ℕ} (p : Nat.Partition n) (σ : PermN n) (x y : spechtSpace p) :
    spechtBilin p (spechtRep p σ x) (spechtRep p σ y) = spechtBilin p x y :=
  algBilin_left_inv σ x.1 y.1

lemma sum_coeff_mul_self_ne_zero {n : ℕ} (e : Alg n)
    (him : ∀ g, (e.coeff g).im = 0) (h1 : e.coeff 1 ≠ 0) :
    ∑ g : PermN n, e.coeff g * e.coeff g ≠ 0 := by
  intro hsum
  have hre : (∑ g : PermN n, e.coeff g * e.coeff g).re = 0 := by
    rw [hsum, Complex.zero_re]
  rw [Complex.re_sum] at hre
  have hterm : ∀ g : PermN n, (e.coeff g * e.coeff g).re = (e.coeff g).re ^ 2 := by
    intro g
    rw [Complex.mul_re, him g, mul_zero, sub_zero, sq]
  simp_rw [hterm] at hre
  have hle : (e.coeff 1).re ^ 2 ≤ ∑ g : PermN n, (e.coeff g).re ^ 2 :=
    Finset.single_le_sum (f := fun g : PermN n => (e.coeff g).re ^ 2)
      (fun g _ => sq_nonneg _) (Finset.mem_univ (1 : PermN n))
  have hre1_ne : (e.coeff 1).re ≠ 0 := by
    intro hre1
    exact h1 (Complex.ext hre1 (him 1))
  have hpos : 0 < (e.coeff 1).re ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hre1_ne).symm
  linarith

lemma spechtBilin_idem_ne_zero {n : ℕ} (p : Nat.Partition n) :
    spechtBilin p ⟨idem p, mem_spechtIdeal_idem p⟩ ⟨idem p, mem_spechtIdeal_idem p⟩ ≠ 0 := by
  rw [spechtBilin_apply]
  exact sum_coeff_mul_self_ne_zero (idem p) (idem_coeff_im p) (by
    rw [idem_coeff_one]
    exact inv_ne_zero (youngScalar_ne_zero p))

lemma spechtBilin_nondegenerate {n : ℕ} (p : Nat.Partition n) :
    ∀ v : spechtSpace p, (∀ w : spechtSpace p, spechtBilin p v w = 0) → v = 0 := by
  let radSub : Submodule ℂ (spechtSpace p) :=
    { carrier := { v | ∀ w, spechtBilin p v w = 0 }
      add_mem' := fun {v₁ v₂} h₁ h₂ w => by
        change spechtBilin p (v₁ + v₂) w = 0
        rw [map_add, LinearMap.add_apply, h₁ w, h₂ w, add_zero]
      zero_mem' := fun w => by
        change spechtBilin p 0 w = 0
        rw [map_zero, LinearMap.zero_apply]
      smul_mem' := fun c {v} hv w => by
        change spechtBilin p (c • v) w = 0
        rw [map_smul, LinearMap.smul_apply, hv w, smul_zero] }
  let rad : Subrepresentation (spechtRep p) :=
    { toSubmodule := radSub
      apply_mem_toSubmodule := fun σ v hv w => by
        change spechtBilin p (spechtRep p σ v) w = 0
        have hinv := spechtBilin_inv p σ v (spechtRep p σ⁻¹ w)
        have hcancel : spechtRep p σ (spechtRep p σ⁻¹ w) = w :=
          Representation.self_inv_apply (spechtRep p) σ w
        rw [hcancel] at hinv
        rw [hinv]
        exact hv (spechtRep p σ⁻¹ w) }
  have hcases : rad = ⊥ ∨ rad = ⊤ := eq_bot_or_eq_top rad
  rcases hcases with hbot | htop
  · intro v hv
    have hv' : v ∈ (⊥ : Subrepresentation (spechtRep p)) := hbot ▸ hv
    exact (Submodule.mem_bot ℂ).mp hv'
  · exfalso
    have he : (⟨idem p, mem_spechtIdeal_idem p⟩ : spechtSpace p) ∈ rad := by
      rw [htop]
      trivial
    exact spechtBilin_idem_ne_zero p (he ⟨idem p, mem_spechtIdeal_idem p⟩)

end OMA.S_mo_507444_proof

theorem OMA.solution : type_of% @OMA.S_mo_507444.main := by
  intro n V _ _ _ ρ _
  obtain ⟨p, ⟨φ⟩⟩ := OMA.S_mo_507444_proof.exists_spechtRep_equiv ρ
  let B : LinearMap.BilinForm ℂ V :=
    LinearMap.mk₂ ℂ
      (fun v w => OMA.S_mo_507444_proof.spechtBilin p (φ.symm v) (φ.symm w))
      (fun v₁ v₂ w => by rw [map_add, map_add, LinearMap.add_apply])
      (fun c v w => by rw [map_smul, map_smul, LinearMap.smul_apply])
      (fun v w₁ w₂ => by rw [map_add, map_add])
      (fun c v w => by rw [map_smul, map_smul])
  refine ⟨B, ?_, ?_, ?_⟩
  · intro v w
    exact OMA.S_mo_507444_proof.spechtBilin_symm p (φ.symm v) (φ.symm w)
  · intro v hv
    have h0 : φ.symm v = 0 :=
      OMA.S_mo_507444_proof.spechtBilin_nondegenerate p (φ.symm v) (fun u => by
        have hu : OMA.S_mo_507444_proof.spechtBilin p (φ.symm v) (φ.symm (φ u)) = 0 := hv (φ u)
        rw [φ.symm_apply_apply] at hu
        exact hu)
    calc v = φ (φ.symm v) := (φ.apply_symm_apply v).symm
      _ = φ 0 := by rw [h0]
      _ = 0 := map_zero φ
  · intro σ v w
    have hvσ : φ.symm (ρ σ v) = OMA.S_mo_507444_proof.spechtRep p σ (φ.symm v) :=
      LinearMap.congr_fun (φ.symm.toIntertwiningMap.isIntertwining' σ) v
    have hwσ : φ.symm (ρ σ w) = OMA.S_mo_507444_proof.spechtRep p σ (φ.symm w) :=
      LinearMap.congr_fun (φ.symm.toIntertwiningMap.isIntertwining' σ) w
    change OMA.S_mo_507444_proof.spechtBilin p (φ.symm (ρ σ v)) (φ.symm (ρ σ w)) =
      OMA.S_mo_507444_proof.spechtBilin p (φ.symm v) (φ.symm w)
    rw [hvσ, hwσ]
    exact OMA.S_mo_507444_proof.spechtBilin_inv p σ (φ.symm v) (φ.symm w)
