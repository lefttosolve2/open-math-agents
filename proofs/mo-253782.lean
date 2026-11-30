import OMAStatements.S_mo_253782

open scoped BigOperators Matrix
open MvPowerSeries

namespace OMA.Mo253782

open OMA.S_mo_253782

/-! ### Section 1: MacMahon Master Theorem Recurrence for `B` -/

def A (i j : Fin 4) : ℤ := if i = j then -1 else 1

abbrev Nsum (n : Fin 4 → ℕ) : ℕ := n 0 + n 1 + n 2 + n 3

abbrev Valid (n : Fin 4 → ℕ) (w : Fin (Nsum n) → Fin 4) : Prop :=
  ∀ t, (Finset.univ.filter fun p => w p = t).card = n t

def supp (n : Fin 4 → ℕ) : Finset (Fin 4) :=
  Finset.univ.filter fun i => 0 < n i

def subInd (n : Fin 4 → ℕ) (S : Finset (Fin 4)) : Fin 4 → ℕ :=
  fun i => if i ∈ S then n i - 1 else n i

def M (S : Finset (Fin 4)) : ℤ :=
  (-1 : ℤ) ^ S.card *
    ∑ σ : Equiv.Perm (Fin 4),
      if ∀ i ∉ S, σ i = i then (Equiv.Perm.sign σ : ℤ) * ∏ i ∈ S, A i (σ i) else 0

lemma B_eq_prod_A (n : Fin 4 → ℕ) :
    B n = ∑ w : Fin (Nsum n) → Fin 4,
      if Valid n w then ∏ p : Fin (Nsum n), A (box n p) (w p) else 0 := by
  unfold B
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : Valid n w
  · rw [if_pos h, if_pos h]
    have : ∏ p : Fin (Nsum n), A (box n p) (w p) =
        ∏ p ∈ Finset.univ.filter (fun p : Fin (Nsum n) => w p = box n p), (-1 : ℤ) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p => w p = box n p)]
      have h1 : ∀ p ∈ Finset.univ.filter (fun p : Fin (Nsum n) => w p = box n p),
          A (box n p) (w p) = -1 := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [A, hp]
      have h2 : ∀ p ∈ Finset.univ.filter (fun p : Fin (Nsum n) => ¬ w p = box n p),
          A (box n p) (w p) = 1 := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hne : box n p ≠ w p := fun heq => hp heq.symm
        simp [A, hne]
      rw [Finset.prod_congr rfl h1, Finset.prod_congr rfl h2, Finset.prod_const_one, mul_one]
    rw [this, Finset.prod_const]
  · rw [if_neg h, if_neg h]

lemma M_eq_det (S : Finset (Fin 4)) :
    M S = (-1 : ℤ) ^ S.card *
      (Matrix.of fun i j : Fin 4 =>
        if i ∈ S then (if j ∈ S then A i j else 0) else (if i = j then 1 else 0)).det := by
  unfold M
  congr 1
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hσ : ∀ i ∉ S, σ i = i
  · rw [if_pos hσ]
    congr 1
    rw [← Finset.prod_mul_prod_compl S]
    have h1 : ∏ i ∈ S, (Matrix.of fun i j : Fin 4 =>
        if i ∈ S then (if j ∈ S then A i j else 0) else (if i = j then 1 else 0))ᵀ (σ i) i =
        ∏ i ∈ S, A i (σ i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hσi : σ i ∈ S := by
        by_contra hnot
        have hinv : σ (σ i) = σ i := hσ (σ i) hnot
        have hEq : σ i = i := σ.injective hinv
        exact hnot (hEq.symm ▸ hi)
      simp [hi, hσi]
    have h2 : ∏ i ∈ Sᶜ, (Matrix.of fun i j : Fin 4 =>
        if i ∈ S then (if j ∈ S then A i j else 0) else (if i = j then 1 else 0))ᵀ (σ i) i = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hi' : i ∉ S := Finset.mem_compl.mp hi
      simp [hi', hσ i hi']
    rw [h1, h2, mul_one]
  · rw [if_neg hσ]
    push Not at hσ
    rcases hσ with ⟨i, hi, hne⟩
    have hzero : ∏ j : Fin 4, (Matrix.of fun i j : Fin 4 =>
        if i ∈ S then (if j ∈ S then A i j else 0) else (if i = j then 1 else 0))ᵀ (σ j) j = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hne' : i ≠ σ i := fun h => hne h.symm
      simp [hi, hne']
    rw [hzero, mul_zero]

lemma M_val (S : Finset (Fin 4)) :
    M S = if S.card = 0 then 1 else if S.card = 1 then 1
          else if S.card = 2 then 0 else if S.card = 3 then -4 else -16 := by
  rw [M_eq_det]
  by_cases h0 : (0 : Fin 4) ∈ S <;>
  by_cases h1 : (1 : Fin 4) ∈ S <;>
  by_cases h2 : (2 : Fin 4) ∈ S <;>
  by_cases h3 : (3 : Fin 4) ∈ S <;>
  · have hS : S = (if (0 : Fin 4) ∈ S then {0} else ∅) ∪
                  (if (1 : Fin 4) ∈ S then {1} else ∅) ∪
                  (if (2 : Fin 4) ∈ S then {2} else ∅) ∪
                  (if (3 : Fin 4) ∈ S then {3} else ∅) := by
      ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    rw [hS]
    simp only [h0, h1, h2, h3, ↓reduceIte, Finset.empty_union, Finset.union_empty]
    simp only [Matrix.det_succ_row_zero, Matrix.submatrix_apply,
      Matrix.of_apply, Fin.sum_univ_four, Fin.succAbove,
      Fin.isValue, A]
    decide

/-! #### Slot bijection for the MacMahon recurrence -/

def boxStart (n : Fin 4 → ℕ) : Fin 4 → ℕ
  | 0 => 0
  | 1 => n 0
  | 2 => n 0 + n 1
  | 3 => n 0 + n 1 + n 2

lemma box_eq_iff (n : Fin 4 → ℕ) (p : ℕ) (hp : p < Nsum n) (i : Fin 4) :
    box n p = i ↔ boxStart n i ≤ p ∧ p < boxStart n i + n i := by
  unfold box Nsum at *
  fin_cases i <;> simp only [boxStart, Fin.isValue, Fin.zero_eta, Fin.mk_one] at * <;>
    split_ifs <;> simp <;> omega

lemma boxStart_lt (n : Fin 4 → ℕ) (i : Fin 4) (hi : 0 < n i) : boxStart n i < Nsum n := by
  unfold Nsum; fin_cases i <;> simp [boxStart] at hi ⊢ <;> omega

lemma box_boxStart (n : Fin 4 → ℕ) (i : Fin 4) (hi : 0 < n i) : box n (boxStart n i) = i := by
  rw [box_eq_iff n (boxStart n i) (boxStart_lt n i hi) i]
  omega

def embedNat (n : Fin 4 → ℕ) (S : Finset (Fin 4)) (p : ℕ) : ℕ :=
  let i := box (subInd n S) p
  boxStart n i + (if i ∈ S then 1 else 0) + (p - boxStart (subInd n S) i)

def unembedNat (n : Fin 4 → ℕ) (S : Finset (Fin 4)) (q : ℕ) : ℕ :=
  let i := box n q
  boxStart (subInd n S) i + (q - boxStart n i - if i ∈ S then 1 else 0)

lemma boxStart_add_le (n : Fin 4 → ℕ) (i : Fin 4) : boxStart n i + n i ≤ Nsum n := by
  unfold Nsum; fin_cases i <;> simp [boxStart] <;> omega

lemma embedNat_bounds {n : Fin 4 → ℕ} {S : Finset (Fin 4)} (hS : S ⊆ supp n)
    {p : ℕ} (hp : p < Nsum (subInd n S)) :
    let i := box (subInd n S) p
    boxStart n i + (if i ∈ S then 1 else 0) ≤ embedNat n S p ∧
    embedNat n S p < boxStart n i + n i := by
  have hbox := (box_eq_iff (subInd n S) p hp (box (subInd n S) p)).mp rfl
  have hiS : box (subInd n S) p ∈ S → 0 < n (box (subInd n S) p) := fun hi => by
    have := hS hi
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  simp only [embedNat, subInd] at hbox ⊢
  by_cases hi : box (subInd n S) p ∈ S
  · have := hiS hi
    simp only [hi, ↓reduceIte] at hbox ⊢
    omega
  · simp only [hi, ↓reduceIte] at hbox ⊢
    omega

lemma embedNat_lt {n : Fin 4 → ℕ} {S : Finset (Fin 4)} (hS : S ⊆ supp n)
    {p : ℕ} (hp : p < Nsum (subInd n S)) : embedNat n S p < Nsum n := by
  have hb := (embedNat_bounds hS hp).2
  have hle := boxStart_add_le n (box (subInd n S) p)
  omega

lemma box_embedNat {n : Fin 4 → ℕ} {S : Finset (Fin 4)} (hS : S ⊆ supp n)
    {p : ℕ} (hp : p < Nsum (subInd n S)) : box n (embedNat n S p) = box (subInd n S) p := by
  have hb := embedNat_bounds hS hp
  rw [box_eq_iff n (embedNat n S p) (embedNat_lt hS hp)]
  exact ⟨by omega, hb.2⟩

lemma embedNat_ne_boxStart {n : Fin 4 → ℕ} {S : Finset (Fin 4)} (hS : S ⊆ supp n)
    {p : ℕ} (hp : p < Nsum (subInd n S)) {j : Fin 4} (hj : j ∈ S) :
    embedNat n S p ≠ boxStart n j := by
  intro heq
  have hjpos : 0 < n j := by
    have := hS hj
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have hbox : box (subInd n S) p = j := by
    rw [← box_embedNat hS hp, heq, box_boxStart n j hjpos]
  have hb := (embedNat_bounds hS hp).1
  rw [hbox, heq, if_pos hj] at hb
  omega

lemma unembedNat_bounds {n : Fin 4 → ℕ} {S : Finset (Fin 4)} (_hS : S ⊆ supp n)
    {q : ℕ} (hq : q < Nsum n) (hne : ∀ j ∈ S, q ≠ boxStart n j) :
    let i := box n q
    boxStart (subInd n S) i ≤ unembedNat n S q ∧
    unembedNat n S q < boxStart (subInd n S) i + subInd n S i := by
  have hbox := (box_eq_iff n q hq (box n q)).mp rfl
  simp only [unembedNat, subInd]
  by_cases hi : box n q ∈ S
  · have hqne : q ≠ boxStart n (box n q) := hne (box n q) hi
    simp only [hi, ↓reduceIte]
    omega
  · simp only [hi, ↓reduceIte]
    omega

lemma unembedNat_lt {n : Fin 4 → ℕ} {S : Finset (Fin 4)} (hS : S ⊆ supp n)
    {q : ℕ} (hq : q < Nsum n) (hne : ∀ j ∈ S, q ≠ boxStart n j) :
    unembedNat n S q < Nsum (subInd n S) := by
  have hb := (unembedNat_bounds hS hq hne).2
  have hle := boxStart_add_le (subInd n S) (box n q)
  omega

lemma box_unembedNat {n : Fin 4 → ℕ} {S : Finset (Fin 4)} (hS : S ⊆ supp n)
    {q : ℕ} (hq : q < Nsum n) (hne : ∀ j ∈ S, q ≠ boxStart n j) :
    box (subInd n S) (unembedNat n S q) = box n q := by
  have hb := unembedNat_bounds hS hq hne
  rw [box_eq_iff (subInd n S) (unembedNat n S q) (unembedNat_lt hS hq hne)]
  exact hb

lemma unembedNat_embedNat {n : Fin 4 → ℕ} {S : Finset (Fin 4)} (hS : S ⊆ supp n)
    {p : ℕ} (hp : p < Nsum (subInd n S)) :
    unembedNat n S (embedNat n S p) = p := by
  have hbox : box n (embedNat n S p) = box (subInd n S) p := box_embedNat hS hp
  have hbp : boxStart (subInd n S) (box (subInd n S) p) ≤ p :=
    ((box_eq_iff (subInd n S) p hp _).mp rfl).1
  unfold unembedNat
  rw [hbox]
  unfold embedNat
  dsimp only
  split_ifs <;> omega

lemma embedNat_unembedNat {n : Fin 4 → ℕ} {S : Finset (Fin 4)} (hS : S ⊆ supp n)
    {q : ℕ} (hq : q < Nsum n) (hne : ∀ j ∈ S, q ≠ boxStart n j) :
    embedNat n S (unembedNat n S q) = q := by
  have hbox : box (subInd n S) (unembedNat n S q) = box n q := box_unembedNat hS hq hne
  have hbq : boxStart n (box n q) ≤ q := ((box_eq_iff n q hq _).mp rfl).1
  unfold embedNat
  rw [hbox]
  unfold unembedNat
  dsimp only
  by_cases hi : box n q ∈ S
  · have hqne := hne (box n q) hi
    simp only [hi, ↓reduceIte]
    omega
  · simp only [hi, ↓reduceIte]
    omega

def slotEquiv (n : Fin 4 → ℕ) (S : Finset (Fin 4)) (hS : S ⊆ supp n) :
    Fin (Nsum (subInd n S)) ⊕ {i : Fin 4 // i ∈ S} ≃ Fin (Nsum n) where
  toFun := fun x => match x with
    | Sum.inl p => ⟨embedNat n S p.1, embedNat_lt hS p.2⟩
    | Sum.inr ⟨i, hi⟩ =>
      ⟨boxStart n i, boxStart_lt n i (by
        have := hS hi
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this)⟩
  invFun := fun q =>
    if h : box n q.1 ∈ S ∧ q.1 = boxStart n (box n q.1) then
      Sum.inr ⟨box n q.1, h.1⟩
    else
      Sum.inl ⟨unembedNat n S q.1, unembedNat_lt hS q.2 fun j hj heq => by
        apply h
        have hjpos : 0 < n j := by
          have := hS hj
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact this
        have hbj : box n q.1 = j := by rw [heq, box_boxStart n j hjpos]
        exact ⟨hbj ▸ hj, by rw [hbj, heq]⟩⟩
  left_inv := fun x => by
    cases x with
    | inl p =>
      have hnot : ¬ (box n (embedNat n S p.1) ∈ S ∧
          embedNat n S p.1 = boxStart n (box n (embedNat n S p.1))) := by
        rintro ⟨hm, heq⟩
        exact embedNat_ne_boxStart hS p.2 hm heq
      simp only [dif_neg hnot]
      congr 1
      exact Fin.ext (unembedNat_embedNat hS p.2)
    | inr i =>
      rcases i with ⟨i, hi⟩
      have hipos : 0 < n i := by
        have := hS hi
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this
      have hyes : box n (boxStart n i) ∈ S ∧ boxStart n i = boxStart n (box n (boxStart n i)) := by
        rw [box_boxStart n i hipos]
        exact ⟨hi, rfl⟩
      simp only [dif_pos hyes]
      congr 1
      exact Subtype.ext (box_boxStart n i hipos)
  right_inv := fun q => by
    by_cases h : box n q.1 ∈ S ∧ q.1 = boxStart n (box n q.1)
    · simp only [dif_pos h]
      exact Fin.ext h.2.symm
    · simp only [dif_neg h]
      exact Fin.ext (embedNat_unembedNat hS q.2 fun j hj heq => by
        apply h
        have hjpos : 0 < n j := by
          have := hS hj
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact this
        have hbj : box n q.1 = j := by rw [heq, box_boxStart n j hjpos]
        exact ⟨hbj ▸ hj, by rw [hbj, heq]⟩)

def firstVal (n : Fin 4 → ℕ) (w : Fin (Nsum n) → Fin 4) (i : Fin 4) : Fin 4 :=
  if h : 0 < n i then w ⟨boxStart n i, boxStart_lt n i h⟩ else i

lemma inner_word_sum (n : Fin 4 → ℕ) (S : Finset (Fin 4)) (hS : S ⊆ supp n)
    (σ : Equiv.Perm (Fin 4)) (hσ : ∀ i ∉ S, σ i = i) :
    (∏ i ∈ S, A i (σ i)) * B (subInd n S) =
      ∑ w : Fin (Nsum n) → Fin 4,
        if Valid n w ∧ (∀ i ∈ S, σ i = firstVal n w i) then
          ∏ q : Fin (Nsum n), A (box n q) (w q)
        else 0 := by
  rw [B_eq_prod_A, Finset.mul_sum]
  let e := slotEquiv n S hS
  let liftW : (Fin (Nsum (subInd n S)) → Fin 4) → (Fin (Nsum n) → Fin 4) :=
    fun w' q => match e.symm q with
      | Sum.inl p => w' p
      | Sum.inr i => σ i.1
  have hlift_inl : ∀ w' p, liftW w' (e (Sum.inl p)) = w' p := by
    intro w' p; simp [liftW]
  have hlift_inr : ∀ w' i, liftW w' (e (Sum.inr i)) = σ i.1 := by
    intro w' i; simp [liftW]
  have hlift_firstVal : ∀ w' i (hi : i ∈ S), firstVal n (liftW w') i = σ i := by
    intro w' i hi
    have hipos : 0 < n i := by
      have := hS hi
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    unfold firstVal
    rw [dif_pos hipos]
    have hq : (⟨boxStart n i, boxStart_lt n i hipos⟩ : Fin (Nsum n)) = e (Sum.inr ⟨i, hi⟩) := rfl
    rw [hq, hlift_inr]
  have hσ_mem : ∀ i ∈ S, σ i ∈ S := by
    intro i hi
    by_contra hnot
    have hEq : σ i = i := σ.injective (hσ (σ i) hnot)
    exact hnot (hEq.symm ▸ hi)
  have hσ_inv_mem : ∀ t ∈ S, σ⁻¹ t ∈ S := by
    intro t ht
    by_contra hnot
    have := hσ (σ⁻¹ t) hnot
    have h1 : σ (σ⁻¹ t) = t := by simp
    rw [h1] at this
    exact hnot (this ▸ ht)
  have hlift_valid : ∀ w', Valid n (liftW w') ↔ Valid (subInd n S) w' := by
    intro w'
    have hcard : ∀ t : Fin 4,
        (Finset.univ.filter fun q : Fin (Nsum n) => liftW w' q = t).card =
        (Finset.univ.filter fun p : Fin (Nsum (subInd n S)) => w' p = t).card +
          if t ∈ S then 1 else 0 := by
      intro t
      have h1 : (Finset.univ.filter fun q : Fin (Nsum n) => liftW w' q = t).card =
          (Finset.univ.filter fun x : Fin (Nsum (subInd n S)) ⊕ {i : Fin 4 // i ∈ S} =>
            liftW w' (e x) = t).card := by
        refine Finset.card_bij (fun q _ => e.symm q) ?_ ?_ ?_
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          simpa using hq
        · intro q1 _ q2 _ h; exact e.symm.injective h
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact ⟨e x, by simp [hx], by simp⟩
      rw [h1]
      have hsum_card :
          (Finset.univ.filter fun x : Fin (Nsum (subInd n S)) ⊕ {i : Fin 4 // i ∈ S} =>
            liftW w' (e x) = t).card =
          (Finset.univ.filter fun p : Fin (Nsum (subInd n S)) => w' p = t).card +
          (Finset.univ.filter fun i : {i : Fin 4 // i ∈ S} => σ i.1 = t).card := by
        simp only [Finset.card_filter, Fintype.sum_sum_type, hlift_inl, hlift_inr]
      rw [hsum_card]
      congr 1
      by_cases ht : t ∈ S
      · rw [if_pos ht]
        have hsing : (Finset.univ.filter fun i : {i : Fin 4 // i ∈ S} => σ i.1 = t) =
            {⟨σ⁻¹ t, hσ_inv_mem t ht⟩} := by
          ext ⟨i, hi⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Subtype.mk.injEq]
          exact ⟨fun h => by rw [← h]; simp,
                 fun h => by rw [h]; simp⟩
        rw [hsing, Finset.card_singleton]
      · rw [if_neg ht]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ⟨i, hi⟩ _ heq
        exact ht (heq ▸ hσ_mem i hi)
    unfold Valid
    constructor
    · intro hv t
      have ht := hv t
      rw [hcard t] at ht
      simp only [subInd]
      by_cases htm : t ∈ S
      · simp only [htm, ↓reduceIte] at ht ⊢; omega
      · simp only [htm, ↓reduceIte] at ht ⊢; omega
    · intro hv t
      rw [hcard t, hv t]
      simp only [subInd]
      by_cases htm : t ∈ S
      · have htpos : 0 < n t := by
          have := hS htm
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact this
        simp only [htm, ↓reduceIte]; omega
      · simp only [htm, ↓reduceIte]; omega
  have hlift_prod : ∀ w',
      ∏ q : Fin (Nsum n), A (box n q) (liftW w' q) =
        (∏ i ∈ S, A i (σ i)) * ∏ p : Fin (Nsum (subInd n S)), A (box (subInd n S) p) (w' p) := by
    intro w'
    rw [← Equiv.prod_comp e (fun q => A (box n q) (liftW w' q)), Fintype.prod_sum_type, mul_comm]
    congr 1
    · rw [← Finset.prod_coe_sort S (fun i => A i (σ i))]
      refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
      rw [hlift_inr]
      have hipos : 0 < n i := by
        have := hS hi
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this
      change A (box n (boxStart n i)) (σ i) = A i (σ i)
      rw [box_boxStart n i hipos]
    · refine Finset.prod_congr rfl fun p _ => ?_
      rw [hlift_inl]
      change A (box n (embedNat n S p.1)) (w' p) = _
      rw [box_embedNat hS p.2]
  -- Now compare the two sums over filtered finsets
  simp_rw [mul_ite, mul_zero]
  rw [← Finset.sum_filter (s := Finset.univ) (p := fun w' => Valid (subInd n S) w')]
  symm
  rw [← Finset.sum_filter (s := Finset.univ)
      (p := fun w => Valid n w ∧ ∀ i ∈ S, σ i = firstVal n w i)]
  symm
  refine Finset.sum_bij (fun w' _ => liftW w') ?_ ?_ ?_ ?_
  · intro w' hw'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw' ⊢
    exact ⟨(hlift_valid w').mpr hw', fun i hi => (hlift_firstVal w' i hi).symm⟩
  · intro w1 _ w2 _ h
    funext p
    have := congr_fun h (e (Sum.inl p))
    simpa [hlift_inl] using this
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    let w' : Fin (Nsum (subInd n S)) → Fin 4 := fun p => w (e (Sum.inl p))
    have hlift_eq : liftW w' = w := by
      funext q
      have hq := e.apply_symm_apply q
      rcases hx : e.symm q with p | ⟨i, hi⟩
      · simp only [liftW, hx, w']
        rw [← hx, hq]
      · simp only [liftW, hx]
        have hipos : 0 < n i := by
          have := hS hi
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact this
        have hqi : q = ⟨boxStart n i, boxStart_lt n i hipos⟩ := by
          rw [← hq, hx]; rfl
        rw [hqi]
        have hfv := hw.2 i hi
        unfold firstVal at hfv
        rw [dif_pos hipos] at hfv
        exact hfv
    refine ⟨w', ?_, hlift_eq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hlift_valid w').mp (hlift_eq.symm ▸ hw.1)
  · intro w' _
    exact (hlift_prod w').symm

/-! #### Cycle cancellation on `Fin 4` -/

lemma fin4_cycle_cancel (U : Finset (Fin 4)) (hU : U.Nonempty) (f : Fin 4 → Fin 4)
    (hf : ∀ i ∈ U, f i ∈ U) :
    ∑ S ∈ U.powerset,
      ∑ σ : Equiv.Perm (Fin 4),
        (if (∀ i ∉ S, σ i = i) ∧ (∀ i ∈ S, σ i = f i) then
          (-1 : ℤ) ^ S.card * (Equiv.Perm.sign σ : ℤ)
        else 0) = 0 := by
  rcases hU with ⟨x₀, hx₀⟩
  have hiter_mem : ∀ k : ℕ, f^[k] x₀ ∈ U := by
    intro k
    induction k with
    | zero => simpa using hx₀
    | succ k ih => rw [Function.iterate_succ_apply']; exact hf _ ih
  -- Pigeonhole on `Fin 5 → Fin 4`
  have hpig : ∃ i j : Fin 5, i ≠ j ∧ f^[i.1] x₀ = f^[j.1] x₀ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin 5 => f^[k.1] x₀) (by decide)
  rcases hpig with ⟨i, j, hij, heq⟩
  have hex_per : ∃ p : ℕ, 0 < p ∧ f^[p] (f^[4] x₀) = f^[4] x₀ := by
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hij.symm heq.symm (Nat.lt_of_le_of_ne (not_lt.mp hlt) (fun h => hij (Fin.ext h.symm)))
    refine ⟨j.1 - i.1, by omega, ?_⟩
    have hi4 : i.1 ≤ 4 := by omega
    have hstep : f^[j.1 - i.1] (f^[i.1] x₀) = f^[i.1] x₀ := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
      exact heq.symm
    calc f^[j.1 - i.1] (f^[4] x₀)
        = f^[j.1 - i.1] (f^[4 - i.1 + i.1] x₀) := by rw [Nat.sub_add_cancel hi4]
      _ = f^[j.1 - i.1] (f^[4 - i.1] (f^[i.1] x₀)) := by rw [Function.iterate_add_apply]
      _ = f^[j.1 - i.1 + (4 - i.1)] (f^[i.1] x₀) := (Function.iterate_add_apply f _ _ _).symm
      _ = f^[4 - i.1 + (j.1 - i.1)] (f^[i.1] x₀) := by rw [add_comm]
      _ = f^[4 - i.1] (f^[j.1 - i.1] (f^[i.1] x₀)) := Function.iterate_add_apply f _ _ _
      _ = f^[4 - i.1] (f^[i.1] x₀) := by rw [hstep]
      _ = f^[4] x₀ := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi4]
  have hex_a₀ : ∃ a₀ ∈ U, ∃ p : ℕ, 0 < p ∧ f^[p] a₀ = a₀ := ⟨f^[4] x₀, hiter_mem 4, hex_per⟩
  rcases hex_a₀ with ⟨a₀, ha₀_mem, hex_per'⟩
  have ha₀_iter : ∀ k : ℕ, f^[k] a₀ ∈ U := by
    intro k
    induction k with
    | zero => simpa using ha₀_mem
    | succ k ih => rw [Function.iterate_succ_apply']; exact hf _ ih
  classical
  set L : ℕ := Nat.find hex_per'
  have hL_spec : 0 < L ∧ f^[L] a₀ = a₀ := Nat.find_spec hex_per'
  have hL_pos : 0 < L := hL_spec.1
  have hL_eq : f^[L] a₀ = a₀ := hL_spec.2
  have hL_min : ∀ k, 0 < k → k < L → f^[k] a₀ ≠ a₀ := by
    intro k hk hlt heqk
    exact Nat.find_min hex_per' hlt ⟨hk, heqk⟩
  have hinj_range : ∀ k₁ k₂, k₁ < L → k₂ < L → f^[k₁] a₀ = f^[k₂] a₀ → k₁ = k₂ := by
    intro k₁ k₂ h1 h2 heqk
    wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
    · exact (this k₂ k₁ h2 h1 heqk.symm (le_of_not_ge hle)).symm
    by_contra hne
    have hlt : k₁ < k₂ := lt_of_le_of_ne hle hne
    have hper : f^[k₂ - k₁] a₀ = a₀ := by
      have h1' : f^[L - k₁] (f^[k₁] a₀) = f^[L - k₁] (f^[k₂] a₀) := congr_arg (f^[L - k₁]) heqk
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
          Nat.sub_add_cancel (le_of_lt h1), hL_eq] at h1'
      have hadd : L - k₁ + k₂ = (k₂ - k₁) + L := by omega
      rw [hadd, Function.iterate_add_apply, hL_eq] at h1'
      exact h1'.symm
    exact hL_min (k₂ - k₁) (by omega) (by omega) hper
  set C : Finset (Fin 4) := (Finset.range L).image (fun k => f^[k] a₀)
  have ha₀C : a₀ ∈ C := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL_pos, rfl⟩
  have hC_card : C.card = L := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro k₁ h1 k₂ h2 heqk
    exact hinj_range k₁ k₂ (Finset.mem_range.mp h1) (Finset.mem_range.mp h2) heqk
  have hC_sub_U : C ⊆ U := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact ha₀_iter k
  have hf_maps_C : ∀ x ∈ C, f x ∈ C := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    have hkL : k < L := Finset.mem_range.mp hk
    rw [← Function.iterate_succ_apply' f k a₀]
    by_cases hkl : k + 1 < L
    · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hkl, rfl⟩
    · have hk1 : k + 1 = L := by omega
      change f^[k + 1] a₀ ∈ C
      rw [hk1, hL_eq]
      exact ha₀C
  have hf_inj_C : Set.InjOn f C := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨k₂, hk₂, rfl⟩
    have h1 : k₁ < L := Finset.mem_range.mp hk₁
    have h2 : k₂ < L := Finset.mem_range.mp hk₂
    have hsucc : f^[k₁ + 1] a₀ = f^[k₂ + 1] a₀ := by
      simpa [Function.iterate_succ_apply'] using hxy
    have hback := congr_arg (f^[L - 1]) hsucc
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at hback
    have ha1 : L - 1 + (k₁ + 1) = k₁ + L := by omega
    have ha2 : L - 1 + (k₂ + 1) = k₂ + L := by omega
    rw [ha1, ha2, Function.iterate_add_apply, Function.iterate_add_apply, hL_eq] at hback
    exact hback
  -- Build permutation `τ` acting as `f` on `C` and `id` outside `C`
  let τFun : Fin 4 → Fin 4 := fun x => if x ∈ C then f x else x
  have hτ_inj : Function.Injective τFun := by
    intro x y hxy
    dsimp only [τFun] at hxy
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
    · simp only [hx, hy, ↓reduceIte] at hxy
      exact hf_inj_C hx hy hxy
    · simp only [hx, hy, ↓reduceIte] at hxy
      exact absurd (hxy ▸ hf_maps_C x hx) hy
    · simp only [hx, hy, ↓reduceIte] at hxy
      exact absurd (hxy.symm ▸ hf_maps_C y hy) hx
    · simpa [hx, hy] using hxy
  let τ : Equiv.Perm (Fin 4) := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
  have hτ_apply : ∀ x, τ x = if x ∈ C then f x else x := fun _ => rfl
  have hτ_mem_C : ∀ x ∈ C, τ x ∈ C := fun x hx => by rw [hτ_apply, if_pos hx]; exact hf_maps_C x hx
  have hτ_inv_mem_C : ∀ x ∈ C, τ⁻¹ x ∈ C := by
    intro x hx
    by_contra hnot
    have hfix : τ (τ⁻¹ x) = τ⁻¹ x := by rw [hτ_apply, if_neg hnot]
    have h1 : τ (τ⁻¹ x) = x := by simp
    rw [h1] at hfix
    exact hnot (hfix ▸ hx)
  have hτ_inv_not_C : ∀ x ∉ C, τ⁻¹ x = x := by
    intro x hx
    have hnot : τ⁻¹ x ∉ C := fun h => hx (by
      have := hτ_mem_C (τ⁻¹ x) h
      simpa using this)
    have hfix : τ (τ⁻¹ x) = τ⁻¹ x := by rw [hτ_apply, if_neg hnot]
    have h1 : τ (τ⁻¹ x) = x := by simp
    rw [h1] at hfix
    exact hfix.symm
  -- Compute `(-1)^C.card * sign τ = -1`
  have hτ_sign : (-1 : ℤ) ^ C.card * (Equiv.Perm.sign τ : ℤ) = -1 := by
    by_cases hL1 : L = 1
    · have hτ1 : τ = 1 := by
        apply Equiv.ext
        intro x
        rw [hτ_apply, Equiv.Perm.one_apply]
        split_ifs with hx
        · rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
          have hk0 : k = 0 := by have := Finset.mem_range.mp hk; omega
          subst hk0
          simpa [hL1] using hL_eq
        · rfl
      rw [hC_card, hL1, hτ1, map_one]
      norm_num
    · have hL2 : 2 ≤ L := by omega
      have hsupp : τ.support = C := by
        ext x
        simp only [Equiv.Perm.mem_support, hτ_apply]
        constructor
        · intro hne
          by_contra hx
          rw [if_neg hx] at hne
          exact hne rfl
        · intro hx
          rw [if_pos hx]
          intro hfx
          rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
          have hkL : k < L := Finset.mem_range.mp hk
          have h1 : f^[k + 1] a₀ = f^[k] a₀ := by simpa [Function.iterate_succ_apply'] using hfx
          have h2 := congr_arg (f^[L - k]) h1
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at h2
          have ha1 : L - k + (k + 1) = 1 + L := by omega
          have ha2 : L - k + k = L := by omega
          rw [ha1, ha2, Function.iterate_add_apply, hL_eq] at h2
          exact hL_min 1 (by omega) (by omega) h2
      have hτ_iter : ∀ k : ℕ, (τ ^ k) a₀ = f^[k] a₀ := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply', hτ_apply]
          have hmem : f^[k] a₀ ∈ C := by
            have : f^[k % L] a₀ = f^[k] a₀ := by
              have hdiv : ∀ q r, f^[q * L + r] a₀ = f^[r] a₀ := by
                intro q r
                induction q with
                | zero => simp
                | succ q ihq =>
                  rw [show (q + 1) * L + r = (q * L + r) + L by ring,
                      Function.iterate_add_apply, hL_eq, ihq]
              have hmod := Nat.div_add_mod k L
              have := hdiv (k / L) (k % L)
              rw [mul_comm (k / L) L, hmod] at this
              exact this.symm
            rw [← this]
            exact Finset.mem_image.mpr ⟨k % L, Finset.mem_range.mpr (Nat.mod_lt k hL_pos), rfl⟩
          rw [if_pos hmem]
      have hcyc : τ.IsCycle := by
        refine ⟨a₀, ?_, ?_⟩
        · exact Equiv.Perm.mem_support.mp (hsupp.symm ▸ ha₀C)
        · intro y hy
          have hyC : y ∈ C := hsupp ▸ Equiv.Perm.mem_support.mpr hy
          rcases Finset.mem_image.mp hyC with ⟨k, _, rfl⟩
          exact ⟨(k : ℤ), by simpa using hτ_iter k⟩
      have hs := hcyc.sign
      rw [hsupp] at hs
      have hsz : (Equiv.Perm.sign τ : ℤ) = -((-1 : ℤ) ^ C.card) := by
        have := congr_arg (Units.val (α := ℤ)) hs
        simpa using this
      rw [hsz]
      have hsq : (-1 : ℤ) ^ C.card * (-1 : ℤ) ^ C.card = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      linarith
  -- Now set up the sign-reversing involution on valid pairs `(S, σ)`
  let V : Finset (Finset (Fin 4) × Equiv.Perm (Fin 4)) :=
    (U.powerset ×ˢ Finset.univ).filter fun p =>
      (∀ i ∉ p.1, p.2 i = i) ∧ (∀ i ∈ p.1, p.2 i = f i)
  let val : Finset (Fin 4) × Equiv.Perm (Fin 4) → ℤ :=
    fun p => (-1 : ℤ) ^ p.1.card * (Equiv.Perm.sign p.2 : ℤ)
  have hsum_V :
      ∑ S ∈ U.powerset,
        ∑ σ : Equiv.Perm (Fin 4),
          (if (∀ i ∉ S, σ i = i) ∧ (∀ i ∈ S, σ i = f i) then
            (-1 : ℤ) ^ S.card * (Equiv.Perm.sign σ : ℤ)
          else 0) =
      ∑ p ∈ V, val p := by
    rw [← Finset.sum_product', ← Finset.sum_filter]
  rw [hsum_V]
  have hf_closed : ∀ p ∈ V, ∀ x ∈ p.1, f x ∈ p.1 := by
    intro p hp x hx
    have hp' := (Finset.mem_filter.mp hp).2
    rw [← hp'.2 x hx]
    by_contra hnot
    have hEq : p.2 x = x := p.2.injective (hp'.1 (p.2 x) hnot)
    exact hnot (hEq.symm ▸ hx)
  have hC_sub_of_mem : ∀ p ∈ V, a₀ ∈ p.1 → C ⊆ p.1 := by
    intro p hp ha x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    have hiter : ∀ m, f^[m] a₀ ∈ p.1 := by
      intro m
      induction m with
      | zero => simpa using ha
      | succ m ih => rw [Function.iterate_succ_apply']; exact hf_closed p hp _ ih
    exact hiter k
  have hC_disj_of_not_mem : ∀ p ∈ V, a₀ ∉ p.1 → Disjoint p.1 C := by
    intro p hp hna
    rw [Finset.disjoint_left]
    intro x hxS hxC
    rcases Finset.mem_image.mp hxC with ⟨k, hk, rfl⟩
    have hkL : k < L := Finset.mem_range.mp hk
    have hiter : ∀ m, f^[m] (f^[k] a₀) ∈ p.1 := by
      intro m
      induction m with
      | zero => simpa using hxS
      | succ m ih => rw [Function.iterate_succ_apply']; exact hf_closed p hp _ ih
    have ha := hiter (L - k)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hkL), hL_eq] at ha
    exact hna ha
  let invMap : Finset (Fin 4) × Equiv.Perm (Fin 4) → Finset (Fin 4) × Equiv.Perm (Fin 4) :=
    fun p => if a₀ ∈ p.1 then (p.1 \ C, p.2 * τ⁻¹) else (p.1 ∪ C, p.2 * τ)
  have hinv_mem : ∀ p ∈ V, invMap p ∈ V := by
    intro p hp
    have hp0 := Finset.mem_filter.mp hp
    have hpU : p.1 ⊆ U := Finset.mem_powerset.mp (Finset.mem_product.mp hp0.1).1
    have hp1 : ∀ i ∉ p.1, p.2 i = i := hp0.2.1
    have hp2 : ∀ i ∈ p.1, p.2 i = f i := hp0.2.2
    simp only [invMap]
    split_ifs with ha
    · have hCsub : C ⊆ p.1 := hC_sub_of_mem p hp ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hpU), Finset.mem_univ _⟩, ?_, ?_⟩
      · intro i hi
        simp only [Finset.mem_sdiff, not_and, not_not] at hi
        rw [Equiv.Perm.mul_apply]
        by_cases hiC : i ∈ C
        · have htiC : τ⁻¹ i ∈ C := hτ_inv_mem_C i hiC
          rw [hp2 (τ⁻¹ i) (hCsub htiC)]
          have : f (τ⁻¹ i) = τ (τ⁻¹ i) := by rw [hτ_apply, if_pos htiC]
          rw [this]; simp
        · have hiS : i ∉ p.1 := fun h => hiC (hi h)
          rw [hτ_inv_not_C i hiC, hp1 i hiS]
      · intro i hi
        have hiS : i ∈ p.1 := (Finset.mem_sdiff.mp hi).1
        have hiC : i ∉ C := (Finset.mem_sdiff.mp hi).2
        rw [Equiv.Perm.mul_apply, hτ_inv_not_C i hiC, hp2 i hiS]
    · have hdisj : Disjoint p.1 C := hC_disj_of_not_mem p hp ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (Finset.union_subset hpU hC_sub_U), Finset.mem_univ _⟩, ?_, ?_⟩
      · intro i hi
        simp only [Finset.mem_union, not_or] at hi
        rw [Equiv.Perm.mul_apply, hτ_apply, if_neg hi.2, hp1 i hi.1]
      · intro i hi
        rw [Equiv.Perm.mul_apply]
        rcases Finset.mem_union.mp hi with hiS | hiC
        · have hiC' : i ∉ C := Finset.disjoint_left.mp hdisj hiS
          rw [hτ_apply, if_neg hiC', hp2 i hiS]
        · rw [hτ_apply, if_pos hiC]
          have hfiC : f i ∈ C := hf_maps_C i hiC
          have hfiS : f i ∉ p.1 := Finset.disjoint_right.mp hdisj hfiC
          exact hp1 (f i) hfiS
  have hinv_invol : ∀ p ∈ V, invMap (invMap p) = p := by
    intro p hp
    by_cases ha : a₀ ∈ p.1
    · have hCsub : C ⊆ p.1 := hC_sub_of_mem p hp ha
      have hna : a₀ ∉ p.1 \ C := fun h => (Finset.mem_sdiff.mp h).2 ha₀C
      simp only [invMap, if_pos ha, if_neg hna]
      ext1
      · exact Finset.sdiff_union_of_subset hCsub
      · simp
    · have hdisj : Disjoint p.1 C := hC_disj_of_not_mem p hp ha
      have ha' : a₀ ∈ p.1 ∪ C := Finset.mem_union_right _ ha₀C
      simp only [invMap, if_neg ha, if_pos ha']
      ext1
      · exact Finset.union_sdiff_cancel_right hdisj
      · simp
  have hinv_neg : ∀ p ∈ V, val (invMap p) = -val p := by
    intro p hp
    simp only [invMap, val]
    split_ifs with ha
    · have hCsub : C ⊆ p.1 := hC_sub_of_mem p hp ha
      have hcard : (p.1 \ C).card + C.card = p.1.card := Finset.card_sdiff_add_card_eq_card hCsub
      have hsign_inv : (Equiv.Perm.sign τ⁻¹ : ℤ) = (Equiv.Perm.sign τ : ℤ) := by
        rw [map_inv]
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
      have hsign : (Equiv.Perm.sign (p.2 * τ⁻¹) : ℤ) =
          (Equiv.Perm.sign p.2 : ℤ) * (Equiv.Perm.sign τ : ℤ) := by
        rw [map_mul, Units.val_mul, hsign_inv]
      rw [hsign]
      have hpow : (-1 : ℤ) ^ (p.1 \ C).card * (-1 : ℤ) ^ C.card = (-1 : ℤ) ^ p.1.card := by
        rw [← pow_add, hcard]
      have hsq : (-1 : ℤ) ^ C.card * (-1 : ℤ) ^ C.card = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hpow' : (-1 : ℤ) ^ (p.1 \ C).card = (-1 : ℤ) ^ p.1.card * (-1 : ℤ) ^ C.card := by
        calc (-1 : ℤ) ^ (p.1 \ C).card
            = (-1 : ℤ) ^ (p.1 \ C).card * ((-1 : ℤ) ^ C.card * (-1 : ℤ) ^ C.card) := by
                rw [hsq, mul_one]
          _ = ((-1 : ℤ) ^ (p.1 \ C).card * (-1 : ℤ) ^ C.card) * (-1 : ℤ) ^ C.card := by ring
          _ = (-1 : ℤ) ^ p.1.card * (-1 : ℤ) ^ C.card := by rw [hpow]
      rw [hpow']
      calc (-1 : ℤ) ^ p.1.card * (-1 : ℤ) ^ C.card *
              ((Equiv.Perm.sign p.2 : ℤ) * (Equiv.Perm.sign τ : ℤ))
          = ((-1 : ℤ) ^ p.1.card * (Equiv.Perm.sign p.2 : ℤ)) *
              ((-1 : ℤ) ^ C.card * (Equiv.Perm.sign τ : ℤ)) := by ring
        _ = ((-1 : ℤ) ^ p.1.card * (Equiv.Perm.sign p.2 : ℤ)) * (-1) := by rw [hτ_sign]
        _ = -((-1 : ℤ) ^ p.1.card * (Equiv.Perm.sign p.2 : ℤ)) := by ring
    · have hdisj : Disjoint p.1 C := hC_disj_of_not_mem p hp ha
      rw [Finset.card_union_of_disjoint hdisj, pow_add, map_mul, Units.val_mul]
      calc (-1 : ℤ) ^ p.1.card * (-1 : ℤ) ^ C.card *
              ((Equiv.Perm.sign p.2 : ℤ) * (Equiv.Perm.sign τ : ℤ))
          = ((-1 : ℤ) ^ p.1.card * (Equiv.Perm.sign p.2 : ℤ)) *
              ((-1 : ℤ) ^ C.card * (Equiv.Perm.sign τ : ℤ)) := by ring
        _ = ((-1 : ℤ) ^ p.1.card * (Equiv.Perm.sign p.2 : ℤ)) * (-1) := by rw [hτ_sign]
        _ = -((-1 : ℤ) ^ p.1.card * (Equiv.Perm.sign p.2 : ℤ)) := by ring
  have hsum_eq : ∑ p ∈ V, val p = ∑ p ∈ V, val (invMap p) := by
    symm
    refine Finset.sum_bij (fun p _ => invMap p) hinv_mem ?_ ?_ (fun _ _ => rfl)
    · intro p1 h1 p2 h2 heq
      rw [← hinv_invol p1 h1, ← hinv_invol p2 h2, heq]
    · intro p hp
      exact ⟨invMap p, hinv_mem p hp, hinv_invol p hp⟩
  have hsum_neg : ∑ p ∈ V, val (invMap p) = -(∑ p ∈ V, val p) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hinv_neg
  omega

lemma B_recurrence (n : Fin 4 → ℕ) :
    ∑ S ∈ (supp n).powerset, M S * B (subInd n S) = if n = 0 then 1 else 0 := by
  have hstep1 : ∑ S ∈ (supp n).powerset, M S * B (subInd n S) =
      ∑ S ∈ (supp n).powerset, ∑ σ : Equiv.Perm (Fin 4),
        if ∀ i ∉ S, σ i = i then
          (-1 : ℤ) ^ S.card * (Equiv.Perm.sign σ : ℤ) *
            ((∏ i ∈ S, A i (σ i)) * B (subInd n S))
        else 0 := by
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold M
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> ring
  rw [hstep1]
  have hstep2 :
      (∑ S ∈ (supp n).powerset, ∑ σ : Equiv.Perm (Fin 4),
        if ∀ i ∉ S, σ i = i then
          (-1 : ℤ) ^ S.card * (Equiv.Perm.sign σ : ℤ) *
            ((∏ i ∈ S, A i (σ i)) * B (subInd n S))
        else 0) =
      ∑ w : Fin (Nsum n) → Fin 4,
        if Valid n w then
          (∏ q : Fin (Nsum n), A (box n q) (w q)) *
          (∑ S ∈ (supp n).powerset, ∑ σ : Equiv.Perm (Fin 4),
            if (∀ i ∉ S, σ i = i) ∧ (∀ i ∈ S, σ i = firstVal n w i) then
              (-1 : ℤ) ^ S.card * (Equiv.Perm.sign σ : ℤ)
            else 0)
        else 0 := by
    have hinner : ∀ S ∈ (supp n).powerset, ∀ σ : Equiv.Perm (Fin 4),
        (if ∀ i ∉ S, σ i = i then
          (-1 : ℤ) ^ S.card * (Equiv.Perm.sign σ : ℤ) *
            ((∏ i ∈ S, A i (σ i)) * B (subInd n S))
        else 0) =
        ∑ w : Fin (Nsum n) → Fin 4,
          if Valid n w ∧ (∀ i ∉ S, σ i = i) ∧ (∀ i ∈ S, σ i = firstVal n w i) then
            (∏ q : Fin (Nsum n), A (box n q) (w q)) *
              ((-1 : ℤ) ^ S.card * (Equiv.Perm.sign σ : ℤ))
          else 0 := by
      intro S hS σ
      by_cases hσ : ∀ i ∉ S, σ i = i
      · rw [if_pos hσ, inner_word_sum n S (Finset.mem_powerset.mp hS) σ hσ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hvalid : Valid n w ∧ ∀ i ∈ S, σ i = firstVal n w i
        · rw [if_pos hvalid, if_pos ⟨hvalid.1, hσ, hvalid.2⟩]; ring
        · rw [if_neg hvalid, if_neg (fun h => hvalid ⟨h.1, h.2.2⟩), mul_zero]
      · rw [if_neg hσ]
        symm
        refine Finset.sum_eq_zero fun w _ => ?_
        rw [if_neg (fun h => hσ h.2.1)]
    calc (∑ S ∈ (supp n).powerset, ∑ σ : Equiv.Perm (Fin 4),
            if ∀ i ∉ S, σ i = i then
              (-1 : ℤ) ^ S.card * (Equiv.Perm.sign σ : ℤ) *
                ((∏ i ∈ S, A i (σ i)) * B (subInd n S))
            else 0)
        = (∑ S ∈ (supp n).powerset, ∑ σ : Equiv.Perm (Fin 4),
            ∑ w : Fin (Nsum n) → Fin 4,
              if Valid n w ∧ (∀ i ∉ S, σ i = i) ∧ (∀ i ∈ S, σ i = firstVal n w i) then
                (∏ q : Fin (Nsum n), A (box n q) (w q)) *
                  ((-1 : ℤ) ^ S.card * (Equiv.Perm.sign σ : ℤ))
              else 0) := by
          refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun σ _ => hinner S hS σ
      _ = (∑ S ∈ (supp n).powerset, ∑ w : Fin (Nsum n) → Fin 4, ∑ σ : Equiv.Perm (Fin 4),
            if Valid n w ∧ (∀ i ∉ S, σ i = i) ∧ (∀ i ∈ S, σ i = firstVal n w i) then
              (∏ q : Fin (Nsum n), A (box n q) (w q)) *
                ((-1 : ℤ) ^ S.card * (Equiv.Perm.sign σ : ℤ))
            else 0) := by
          refine Finset.sum_congr rfl fun S _ => Finset.sum_comm
      _ = (∑ w : Fin (Nsum n) → Fin 4, ∑ S ∈ (supp n).powerset, ∑ σ : Equiv.Perm (Fin 4),
            if Valid n w ∧ (∀ i ∉ S, σ i = i) ∧ (∀ i ∈ S, σ i = firstVal n w i) then
              (∏ q : Fin (Nsum n), A (box n q) (w q)) *
                ((-1 : ℤ) ^ S.card * (Equiv.Perm.sign σ : ℤ))
            else 0) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases hw : Valid n w
          · rw [if_pos hw, Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [mul_ite, mul_zero]
            by_cases hc : (∀ i ∉ S, σ i = i) ∧ ∀ i ∈ S, σ i = firstVal n w i
            · rw [if_pos ⟨hw, hc⟩, if_pos hc]
            · rw [if_neg (fun h => hc h.2), if_neg hc]
          · rw [if_neg hw]
            refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun σ _ => ?_
            rw [if_neg (fun h => hw h.1)]
  rw [hstep2]
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl]
    have hsupp0 : supp (0 : Fin 4 → ℕ) = ∅ := by
      ext i; simp [supp]
    have hN0 : Nsum (0 : Fin 4 → ℕ) = 0 := rfl
    have huniq : ∀ w : Fin (Nsum (0 : Fin 4 → ℕ)) → Fin 4, Valid 0 w := by
      intro w t
      have : Finset.univ.filter (fun p : Fin (Nsum (0 : Fin 4 → ℕ)) => w p = t) = ∅ := by
        ext p; exact Fin.elim0 (hN0 ▸ p)
      simp [this]
    have hcard1 : (Finset.univ : Finset (Fin (Nsum (0 : Fin 4 → ℕ)) → Fin 4)).card = 1 := by
      simp [hN0]
    rcases Finset.card_eq_one.mp hcard1 with ⟨w₀, hw₀⟩
    rw [hw₀, Finset.sum_singleton, if_pos (huniq w₀)]
    have hprod1 : ∏ q : Fin (Nsum (0 : Fin 4 → ℕ)), A (box 0 q) (w₀ q) = 1 := by
      refine Finset.prod_eq_one fun q _ => Fin.elim0 (hN0 ▸ q)
    rw [hprod1, one_mul, hsupp0, Finset.powerset_empty, Finset.sum_singleton]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 4))]
    · simp
    · intro σ _ hne
      have hnot : ¬ ∀ i ∉ (∅ : Finset (Fin 4)), σ i = i := by
        intro hall
        apply hne
        apply Equiv.ext
        intro i
        exact hall i (Finset.notMem_empty i)
      rw [if_neg (fun h => hnot h.1)]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [if_neg hn]
    have hsupp_ne : (supp n).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hn
      funext i
      have hi : i ∉ supp n := by rw [h]; exact Finset.notMem_empty i
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hi
      exact hi
    refine Finset.sum_eq_zero fun w _ => ?_
    split_ifs with hw
    · have hf_maps : ∀ i ∈ supp n, firstVal n w i ∈ supp n := by
        intro i hi
        have hipos : 0 < n i := by
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hi
        have hfv : firstVal n w i = w ⟨boxStart n i, boxStart_lt n i hipos⟩ := by
          unfold firstVal; rw [dif_pos hipos]
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hw (firstVal n w i)]
        refine Finset.card_pos.mpr ⟨⟨boxStart n i, boxStart_lt n i hipos⟩, ?_⟩
        simp [hfv]
      rw [fin4_cycle_cancel (supp n) hsupp_ne (firstVal n w) hf_maps, mul_zero]
    · rfl

/-! ### Section 2: `MvPowerSeries (Fin 4) ℚ` Algebra -/

abbrev PS := MvPowerSeries (Fin 4) ℚ

def totalDeg (d : Fin 4 →₀ ℕ) : ℕ := d 0 + d 1 + d 2 + d 3

def grade (d : Fin 4 →₀ ℕ) : ℤ := (d 0 : ℤ) + d 1 - (d 2 + d 3)

lemma totalDeg_add (a b : Fin 4 →₀ ℕ) : totalDeg (a + b) = totalDeg a + totalDeg b := by
  simp only [totalDeg, Finsupp.add_apply]; omega

lemma totalDeg_eq_zero (d : Fin 4 →₀ ℕ) : totalDeg d = 0 ↔ d = 0 := by
  constructor
  · intro h
    ext i
    simp only [totalDeg] at h
    fin_cases i <;> simp <;> omega
  · rintro rfl; simp [totalDeg]

lemma grade_add (a b : Fin 4 →₀ ℕ) : grade (a + b) = grade a + grade b := by
  simp only [grade, Finsupp.add_apply, Nat.cast_add]; ring

noncomputable section

def P_B : PS := fun d => (B (fun i => d i) : ℚ)

def eS (S : Finset (Fin 4)) : Fin 4 →₀ ℕ := ∑ i ∈ S, Finsupp.single i 1

def Q : PS :=
  1 + (X 0 + X 1 + X 2 + X 3)
    - 4 * (X 0 * X 1 * X 2 + X 0 * X 1 * X 3 + X 0 * X 2 * X 3 + X 1 * X 2 * X 3)
    - 16 * X 0 * X 1 * X 2 * X 3

def C0 : PS := 1 - 16 * X 0 * X 1 * X 2 * X 3
def Cp : PS := (X 0 + X 1) - 4 * X 0 * X 1 * (X 2 + X 3)
def Cm : PS := (X 2 + X 3) - 4 * X 2 * X 3 * (X 0 + X 1)

lemma Q_eq_split : Q = C0 + Cp + Cm := by
  unfold Q C0 Cp Cm; ring

lemma monomial_eS (S : Finset (Fin 4)) (c : ℚ) :
    (monomial (eS S) c : PS) = MvPowerSeries.C c * ∏ i ∈ S, X i := by
  induction S using Finset.induction_on with
  | empty =>
    simp [eS, monomial_zero_eq_C]
  | insert a S ha ih =>
    rw [eS, Finset.sum_insert ha, ← eS, Finset.prod_insert ha]
    have hmul : (monomial (Finsupp.single a 1 + eS S) c : PS) =
        monomial (Finsupp.single a 1) 1 * monomial (eS S) c := by
      rw [monomial_mul_monomial, one_mul]
    rw [hmul, ih]
    change X a * (MvPowerSeries.C c * ∏ i ∈ S, X i) = MvPowerSeries.C c * (X a * ∏ i ∈ S, X i)
    ring

lemma Q_eq_sum_monomial : Q = ∑ S : Finset (Fin 4), monomial (eS S) (M S : ℚ) := by
  have huniv : (Finset.univ : Finset (Finset (Fin 4))) =
      List.toFinset [∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
       {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}] := by decide
  rw [huniv, List.sum_toFinset _ (by decide)]
  simp_rw [monomial_eS, M_val]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Finset.card_empty, Finset.card_singleton, Finset.card_insert_of_notMem,
    Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_empty, Finset.prod_singleton, Finset.prod_insert,
    not_false_eq_true, or_self, Fin.isValue, Fin.reduceEq]
  norm_num [Q, map_ofNat]
  ring

lemma Q_mul_PB : Q * P_B = 1 := by
  ext d
  rw [Q_eq_sum_monomial, Finset.sum_mul, map_sum]
  have h1 : ∀ S : Finset (Fin 4),
      coeff d (monomial (eS S) (M S : ℚ) * P_B) =
        if S ∈ (supp (fun i => d i)).powerset then
          (M S : ℚ) * (B (subInd (fun i => d i) S) : ℚ)
        else 0 := by
    intro S
    rw [coeff_monomial_mul]
    have hle : eS S ≤ d ↔ S ∈ (supp (fun i => d i)).powerset := by
      simp only [Finsupp.le_def, eS, Finsupp.finsetSum_apply, Finsupp.single_apply,
        Finset.mem_powerset, Finset.subset_iff, supp, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro h i hi
        have := h i
        simp [hi] at this
        omega
      · intro h i
        by_cases hi : i ∈ S
        · simp [hi]; exact h hi
        · simp [hi]
    by_cases hle1 : eS S ≤ d
    · rw [if_pos hle1, if_pos (hle.mp hle1)]
      congr 1
      change (B (fun i => (d - eS S) i) : ℚ) = (B (subInd (fun i => d i) S) : ℚ)
      congr 2; ext i
      simp only [Finsupp.tsub_apply, eS, Finsupp.finsetSum_apply, Finsupp.single_apply, subInd]
      by_cases hi : i ∈ S <;> simp [hi]
    · rw [if_neg hle1, if_neg (fun h => hle1 (hle.mpr h))]
  simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
  have hrec := congr_arg (Int.cast (R := ℚ)) (B_recurrence (fun i => d i))
  push_cast at hrec
  rw [hrec, coeff_one]
  by_cases hd : d = 0
  · subst hd
    have hfn : (fun i : Fin 4 => (0 : Fin 4 →₀ ℕ) i) = 0 := rfl
    rw [if_pos hfn, if_pos rfl]
  · have hfn : (fun i => d i) ≠ 0 := by
      intro h; apply hd; ext i; exact congr_fun h i
    rw [if_neg hfn, if_neg hd]

def IsPureGrade (k : ℤ) (f : PS) : Prop :=
  ∀ d, grade d ≠ k → coeff d f = 0

def diag (f : PS) : PS :=
  fun d => if grade d = 0 then coeff d f else 0

lemma isPureGrade_add {k : ℤ} {f g : PS} (hf : IsPureGrade k f) (hg : IsPureGrade k g) :
    IsPureGrade k (f + g) := by
  intro d hd; rw [map_add, hf d hd, hg d hd, add_zero]

lemma isPureGrade_sub {k : ℤ} {f g : PS} (hf : IsPureGrade k f) (hg : IsPureGrade k g) :
    IsPureGrade k (f - g) := by
  intro d hd; rw [map_sub, hf d hd, hg d hd, sub_zero]

lemma isPureGrade_neg {k : ℤ} {f : PS} (hf : IsPureGrade k f) : IsPureGrade k (-f) := by
  intro d hd; rw [map_neg, hf d hd, neg_zero]

lemma isPureGrade_mul {k l : ℤ} {f g : PS} (hf : IsPureGrade k f) (hg : IsPureGrade l g) :
    IsPureGrade (k + l) (f * g) := by
  intro d hd
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hadd : x.1 + x.2 = d := by simpa using hx
  have hg_add : grade x.1 + grade x.2 = grade d := by rw [← grade_add, hadd]
  by_cases h1 : grade x.1 = k
  · have h2 : grade x.2 ≠ l := by omega
    rw [hg x.2 h2, mul_zero]
  · rw [hf x.1 h1, zero_mul]

lemma isPureGrade_one : IsPureGrade 0 (1 : PS) := by
  intro d hd
  rw [coeff_one]
  split_ifs with h
  · subst h; simp [grade] at hd
  · rfl

lemma isPureGrade_C (c : ℚ) : IsPureGrade 0 (MvPowerSeries.C c : PS) := by
  intro d hd
  rw [coeff_C]
  split_ifs with h
  · subst h; simp [grade] at hd
  · rfl

lemma isPureGrade_pow {k : ℤ} {f : PS} (hf : IsPureGrade k f) (m : ℕ) :
    IsPureGrade (m * k) (f ^ m) := by
  induction m with
  | zero => simpa using isPureGrade_one
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact isPureGrade_mul ih hf

lemma isPureGrade_X (i : Fin 4) :
    IsPureGrade (if i = 0 ∨ i = 1 then 1 else -1) (X i : PS) := by
  intro d hd
  rw [coeff_X]
  split_ifs with h
  · subst h
    fin_cases i <;> simp [grade] at hd
  · rfl

lemma isPureGrade_C0 : IsPureGrade 0 C0 := by
  unfold C0
  refine isPureGrade_sub isPureGrade_one ?_
  have h16 : (16 : PS) = MvPowerSeries.C 16 := (map_ofNat (MvPowerSeries.C (σ := Fin 4) (R := ℚ)) 16).symm
  rw [h16]
  have h01 := isPureGrade_mul (isPureGrade_X 0) (isPureGrade_X 1)
  have h23 := isPureGrade_mul (isPureGrade_X 2) (isPureGrade_X 3)
  have h0123 := isPureGrade_mul h01 h23
  have hall := isPureGrade_mul (isPureGrade_C 16) h0123
  simpa [mul_assoc] using hall

lemma isPureGrade_Cp : IsPureGrade 1 Cp := by
  unfold Cp
  have h0 : IsPureGrade 1 (X 0 : PS) := by simpa using isPureGrade_X 0
  have h1 : IsPureGrade 1 (X 1 : PS) := by simpa using isPureGrade_X 1
  have h2 : IsPureGrade (-1) (X 2 : PS) := by simpa using isPureGrade_X 2
  have h3 : IsPureGrade (-1) (X 3 : PS) := by simpa using isPureGrade_X 3
  refine isPureGrade_sub (isPureGrade_add h0 h1) ?_
  have h4 : (4 : PS) = MvPowerSeries.C 4 := (map_ofNat (MvPowerSeries.C (σ := Fin 4) (R := ℚ)) 4).symm
  rw [h4]
  have := isPureGrade_mul (isPureGrade_mul (isPureGrade_mul (isPureGrade_C 4) h0) h1)
    (isPureGrade_add h2 h3)
  simpa using this

lemma isPureGrade_Cm : IsPureGrade (-1) Cm := by
  unfold Cm
  have h0 : IsPureGrade 1 (X 0 : PS) := by simpa using isPureGrade_X 0
  have h1 : IsPureGrade 1 (X 1 : PS) := by simpa using isPureGrade_X 1
  have h2 : IsPureGrade (-1) (X 2 : PS) := by simpa using isPureGrade_X 2
  have h3 : IsPureGrade (-1) (X 3 : PS) := by simpa using isPureGrade_X 3
  refine isPureGrade_sub (isPureGrade_add h2 h3) ?_
  have h4 : (4 : PS) = MvPowerSeries.C 4 := (map_ofNat (MvPowerSeries.C (σ := Fin 4) (R := ℚ)) 4).symm
  rw [h4]
  have := isPureGrade_mul (isPureGrade_mul (isPureGrade_mul (isPureGrade_C 4) h2) h3)
    (isPureGrade_add h0 h1)
  simpa using this

lemma diag_mul_of_pure0 {f : PS} (hf : IsPureGrade 0 f) (h : PS) :
    diag (f * h) = f * diag h := by
  ext d
  change (if grade d = 0 then coeff d (f * h) else 0) = coeff d (f * diag h)
  rw [coeff_mul]
  split_ifs with hd
  · rw [coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hadd : x.1 + x.2 = d := by simpa using hx
    have hg : grade x.1 + grade x.2 = 0 := by rw [← grade_add, hadd, hd]
    by_cases h1 : grade x.1 = 0
    · have h2 : grade x.2 = 0 := by omega
      change coeff x.1 f * coeff x.2 h = coeff x.1 f * (if grade x.2 = 0 then coeff x.2 h else 0)
      rw [if_pos h2]
    · rw [hf x.1 h1, zero_mul, zero_mul]
  · symm
    refine Finset.sum_eq_zero fun x hx => ?_
    have hadd : x.1 + x.2 = d := by simpa using hx
    have hg : grade x.1 + grade x.2 = grade d := by rw [← grade_add, hadd]
    by_cases h1 : grade x.1 = 0
    · have h2 : grade x.2 ≠ 0 := by omega
      change coeff x.1 f * (if grade x.2 = 0 then coeff x.2 h else 0) = 0
      rw [if_neg h2, mul_zero]
    · rw [hf x.1 h1, zero_mul]

lemma diag_one : diag (1 : PS) = 1 := by
  ext d
  change (if grade d = 0 then coeff d (1 : PS) else 0) = coeff d (1 : PS)
  rw [coeff_one]
  by_cases h1 : grade d = 0
  · rw [if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : d = 0
    · subst h2; simp [grade] at h1
    · rw [if_neg h2]

lemma isPureGrade_inv_of_pure0 {f : PS} (hf : IsPureGrade 0 f) (h0 : constantCoeff f ≠ 0) :
    IsPureGrade 0 f⁻¹ := by
  have hinv : f * f⁻¹ = 1 := by rw [mul_comm]; exact MvPowerSeries.inv_mul_cancel f h0
  have hdiag : diag f⁻¹ = f⁻¹ := by
    have h1 : f * diag f⁻¹ = 1 := by
      rw [← diag_mul_of_pure0 hf, hinv, diag_one]
    calc diag f⁻¹ = 1 * diag f⁻¹ := (one_mul _).symm
      _ = (f⁻¹ * f) * diag f⁻¹ := by rw [MvPowerSeries.inv_mul_cancel f h0]
      _ = f⁻¹ * (f * diag f⁻¹) := mul_assoc _ _ _
      _ = f⁻¹ * 1 := by rw [h1]
      _ = f⁻¹ := mul_one _
  intro d hd
  rw [← hdiag]
  change (if grade d = 0 then coeff d f⁻¹ else 0) = 0
  rw [if_neg hd]

lemma coeff_pow_eq_zero_of_lt {y : PS} (hy : constantCoeff y = 0) :
    ∀ (m : ℕ) (d : Fin 4 →₀ ℕ), totalDeg d < m → coeff d (y ^ m) = 0 := by
  intro m
  induction m with
  | zero => intro d hd; omega
  | succ m ih =>
    intro d hd
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hadd : x.1 + x.2 = d := by simpa using hx
    have htd : totalDeg x.1 + totalDeg x.2 = totalDeg d := by rw [← totalDeg_add, hadd]
    by_cases hx2 : x.2 = 0
    · rw [hx2, coeff_zero_eq_constantCoeff, hy, mul_zero]
    · have hpos : 0 < totalDeg x.2 := Nat.pos_of_ne_zero (fun h => hx2 ((totalDeg_eq_zero _).mp h))
      rw [ih x.1 (by omega), zero_mul]

def geom (y : PS) : PS :=
  fun d => ∑ m ∈ Finset.range (totalDeg d + 1), coeff d (y ^ m)

def S (y : PS) : PS :=
  fun d => ∑ r ∈ Finset.range (totalDeg d + 1), (Nat.choose (2 * r) r : ℚ) * coeff d (y ^ r)

lemma coeff_geom_eq_trunc {y : PS} (hy : constantCoeff y = 0) {d : Fin 4 →₀ ℕ} {M : ℕ}
    (hM : totalDeg d ≤ M) :
    coeff d (geom y) = coeff d (∑ m ∈ Finset.range (M + 1), y ^ m) := by
  rw [map_sum]
  change ∑ m ∈ Finset.range (totalDeg d + 1), coeff d (y ^ m) = _
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro m hm hnot
  simp only [Finset.mem_range] at hm hnot
  exact coeff_pow_eq_zero_of_lt hy m d (by omega)

lemma coeff_S_eq_trunc {y : PS} (hy : constantCoeff y = 0) {d : Fin 4 →₀ ℕ} {M : ℕ}
    (hM : totalDeg d ≤ M) :
    coeff d (S y) = coeff d (∑ r ∈ Finset.range (M + 1), (Nat.choose (2 * r) r : ℚ) • y ^ r) := by
  rw [map_sum]
  simp_rw [map_smul, smul_eq_mul]
  change ∑ r ∈ Finset.range (totalDeg d + 1), (Nat.choose (2 * r) r : ℚ) * coeff d (y ^ r) = _
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro r hr hnot
  simp only [Finset.mem_range] at hr hnot
  rw [coeff_pow_eq_zero_of_lt hy r d (by omega), mul_zero]

lemma one_sub_mul_geom {y : PS} (hy : constantCoeff y = 0) :
    (1 - y) * geom y = 1 := by
  ext d
  set M := totalDeg d
  set P : PS := ∑ m ∈ Finset.range (M + 1), y ^ m
  have hmul : coeff d ((1 - y) * geom y) = coeff d ((1 - y) * P) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hadd : x.1 + x.2 = d := by simpa using hx
    have hle : totalDeg x.2 ≤ M := by
      have := totalDeg_add x.1 x.2; rw [hadd] at this; omega
    rw [coeff_geom_eq_trunc hy hle]
  rw [hmul]
  have htel : (1 - y) * P = 1 - y ^ (M + 1) := by
    calc (1 - y) * P = P * (1 - y) := mul_comm _ _
      _ = -(P * (y - 1)) := by ring
      _ = -(y ^ (M + 1) - 1) := by rw [geom_sum_mul]
      _ = 1 - y ^ (M + 1) := by ring
  rw [htel, map_sub, coeff_pow_eq_zero_of_lt hy (M + 1) d (by omega), sub_zero]

lemma ring_choose_succ_rat (a : ℚ) (n : ℕ) :
    ((n + 1 : ℕ) : ℚ) * Ring.choose a (n + 1) = (a - n) * Ring.choose a n := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_natCast]
  simp only [smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, mul_inv, pow_one, pow_zero]
  have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp [hn1]
  ring

lemma ring_choose_neg_half (n : ℕ) :
    Ring.choose (-1 / 2 : ℚ) n = (-1 : ℚ) ^ n * (Nat.choose (2 * n) n : ℚ) / 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ring_choose_succ_rat (-1 / 2 : ℚ) n
    have h2 := congr_arg (Nat.cast (R := ℚ)) (Nat.succ_mul_centralBinom_succ n)
    simp only [Nat.centralBinom_eq_two_mul_choose, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat] at h2
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [ih] at h1
    apply mul_left_cancel₀ hn1
    rw [h1]
    have h4 : (4 : ℚ) ^ (n + 1) = 4 * (4 : ℚ) ^ n := by ring
    have hm : (-1 : ℚ) ^ (n + 1) = -((-1 : ℚ) ^ n) := by ring
    rw [h4, hm]
    have h4ne : (4 : ℚ) ^ n ≠ 0 := by positivity
    field_simp [h4ne]
    push_cast
    linarith [h2]

lemma ring_choose_neg_one (n : ℕ) : Ring.choose (-1 : ℚ) n = (-1 : ℚ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ring_choose_succ_rat (-1 : ℚ) n
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [ih] at h1
    apply mul_left_cancel₀ hn1
    rw [h1]
    push_cast; ring

lemma central_binom_conv (m : ℕ) :
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m,
      (Nat.choose (2 * ij.1) ij.1 : ℚ) * (Nat.choose (2 * ij.2) ij.2 : ℚ) = (4 : ℚ) ^ m := by
  have hcv := Ring.add_choose_eq (r := (-1 / 2 : ℚ)) (s := (-1 / 2 : ℚ)) m (Commute.all _ _)
  have hsum : (-1 / 2 : ℚ) + (-1 / 2 : ℚ) = -1 := by norm_num
  rw [hsum, ring_choose_neg_one] at hcv
  simp_rw [ring_choose_neg_half] at hcv
  have h4 : (4 : ℚ) ^ m ≠ 0 := by positivity
  have hrhs : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m,
      ((-1 : ℚ) ^ ij.1 * (Nat.choose (2 * ij.1) ij.1 : ℚ) / 4 ^ ij.1) *
      ((-1 : ℚ) ^ ij.2 * (Nat.choose (2 * ij.2) ij.2 : ℚ) / 4 ^ ij.2) =
      (-1 : ℚ) ^ m / 4 ^ m *
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m,
        (Nat.choose (2 * ij.1) ij.1 : ℚ) * (Nat.choose (2 * ij.2) ij.2 : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hm : ij.1 + ij.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [← hm, pow_add (-1 : ℚ), pow_add (4 : ℚ)]
    ring
  rw [hrhs] at hcv
  field_simp [h4] at hcv
  exact hcv.symm

lemma S_sq_eq_geom {y : PS} (hy : constantCoeff y = 0) :
    (S y) ^ 2 = geom (4 * y) := by
  ext d
  set M := totalDeg d
  set SM : PS := ∑ r ∈ Finset.range (M + 1), (Nat.choose (2 * r) r : ℚ) • y ^ r
  have hsq : coeff d ((S y) ^ 2) = coeff d (SM * SM) := by
    rw [sq, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hadd : x.1 + x.2 = d := by simpa using hx
    have htd := totalDeg_add x.1 x.2
    rw [hadd] at htd
    rw [coeff_S_eq_trunc hy (by omega : totalDeg x.1 ≤ M),
        coeff_S_eq_trunc hy (by omega : totalDeg x.2 ≤ M)]
  rw [hsq]
  have hy4 : constantCoeff (4 * y) = 0 := by rw [map_mul, hy, mul_zero]
  rw [coeff_geom_eq_trunc hy4 (le_refl M)]
  dsimp only [SM]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum, smul_mul_smul_comm, ← pow_add, map_smul, smul_eq_mul]
  have hsplit : ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
      ((Nat.choose (2 * i) i : ℚ) * (Nat.choose (2 * j) j : ℚ)) * coeff d (y ^ (i + j)) =
      ∑ m ∈ Finset.range (M + 1),
        (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m,
          (Nat.choose (2 * ij.1) ij.1 : ℚ) * (Nat.choose (2 * ij.2) ij.2 : ℚ)) *
          coeff d (y ^ m) := by
    rw [← Finset.sum_product']
    have hsub : ∀ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)),
        p.1 + p.2 ∉ Finset.range (M + 1) →
        ((Nat.choose (2 * p.1) p.1 : ℚ) * (Nat.choose (2 * p.2) p.2 : ℚ)) *
          coeff d (y ^ (p.1 + p.2)) = 0 := by
      intro p _ hp
      simp only [Finset.mem_range, not_lt] at hp
      rw [coeff_pow_eq_zero_of_lt hy (p.1 + p.2) d (by omega), mul_zero]
    rw [← Finset.sum_filter_of_ne (p := fun p : ℕ × ℕ => p.1 + p.2 ∈ Finset.range (M + 1))
        (fun p hp hne => by by_contra h; exact hne (hsub p hp h))]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)
        (fun p hp => (Finset.mem_filter.mp hp).2)]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_mul]
    have hfib : (Finset.filter (fun p : ℕ × ℕ => p.1 + p.2 = m)
        (Finset.filter (fun p : ℕ × ℕ => p.1 + p.2 ∈ Finset.range (M + 1))
          (Finset.range (M + 1) ×ˢ Finset.range (M + 1)))) = Finset.HasAntidiagonal.antidiagonal m := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
      simp only [Finset.mem_range] at hm
      omega
    rw [hfib]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hij]
  rw [hsplit]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [central_binom_conv m, mul_pow]
  have h4m : (4 : PS) ^ m = MvPowerSeries.C ((4 : ℚ) ^ m) := by
    rw [map_pow]
    exact congr_arg (· ^ m) (map_ofNat (MvPowerSeries.C (σ := Fin 4) (R := ℚ)) 4).symm
  rw [h4m, coeff_C_mul]

lemma one_sub_four_mul_S_sq {y : PS} (hy : constantCoeff y = 0) :
    (1 - 4 * y) * (S y) ^ 2 = 1 := by
  rw [S_sq_eq_geom hy]
  exact one_sub_mul_geom (by rw [map_mul, hy, mul_zero])

lemma constantCoeff_C0 : constantCoeff C0 = 1 := by simp [C0]
lemma constantCoeff_Cp : constantCoeff Cp = 0 := by simp [Cp]
lemma constantCoeff_Cm : constantCoeff Cm = 0 := by simp [Cm]

lemma constantCoeff_S {y : PS} (_hy : constantCoeff y = 0) :
    constantCoeff (S y) = 1 := by
  rw [← coeff_zero_eq_constantCoeff]
  change ∑ r ∈ Finset.range (totalDeg 0 + 1), (Nat.choose (2 * r) r : ℚ) * coeff 0 (y ^ r) = 1
  simp [totalDeg]

lemma diag_geom_add {u v : PS} (hu0 : constantCoeff u = 0) (hv0 : constantCoeff v = 0)
    (hu : IsPureGrade 1 u) (hv : IsPureGrade (-1) v) :
    diag (geom (u + v)) = S (u * v) := by
  have huv_pure : IsPureGrade 0 (u * v) := by
    simpa using isPureGrade_mul hu hv
  have hS_pure : IsPureGrade 0 (S (u * v)) := by
    intro d hd
    change ∑ r ∈ Finset.range (totalDeg d + 1), _ = 0
    refine Finset.sum_eq_zero fun r _ => ?_
    have hr : IsPureGrade 0 ((u * v) ^ r) := by simpa using isPureGrade_pow huv_pure r
    rw [hr d hd, mul_zero]
  ext d
  by_cases hd : grade d = 0
  · change (if grade d = 0 then coeff d (geom (u + v)) else 0) = coeff d (S (u * v))
    rw [if_pos hd]
    change ∑ m ∈ Finset.range (totalDeg d + 1), coeff d ((u + v) ^ m) =
      ∑ r ∈ Finset.range (totalDeg d + 1), (Nat.choose (2 * r) r : ℚ) * coeff d ((u * v) ^ r)
    have hterm : ∀ m, coeff d ((u + v) ^ m) =
        if Even m then (Nat.choose m (m / 2) : ℚ) * coeff d ((u * v) ^ (m / 2)) else 0 := by
      intro m
      rw [add_pow, map_sum]
      split_ifs with hev
      · rcases hev with ⟨r, rfl⟩
        have hr_mem : r ∈ Finset.range (r + r + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single r]
        · have hsub : r + r - r = r := by omega
          have hdiv : (r + r) / 2 = r := by omega
          rw [hsub, hdiv, mul_pow]
          have hnat : ((Nat.choose (r + r) r : ℕ) : PS) =
              MvPowerSeries.C (Nat.choose (r + r) r : ℚ) :=
            (map_natCast (MvPowerSeries.C (σ := Fin 4) (R := ℚ)) _).symm
          rw [mul_comm (u ^ r * v ^ r), hnat, coeff_C_mul]
        · intro j hj hne
          have hnat : ((Nat.choose (r + r) j : ℕ) : PS) =
              MvPowerSeries.C (Nat.choose (r + r) j : ℚ) :=
            (map_natCast (MvPowerSeries.C (σ := Fin 4) (R := ℚ)) _).symm
          rw [mul_comm (u ^ j * v ^ (r + r - j)), hnat, coeff_C_mul]
          have hpg := isPureGrade_mul (isPureGrade_pow hu j) (isPureGrade_pow hv (r + r - j))
          have hne_g : grade d ≠ (j : ℤ) * 1 + ((r + r - j : ℕ) : ℤ) * (-1) := by
            simp only [Finset.mem_range] at hj
            omega
          rw [hpg d hne_g, mul_zero]
        · intro hnot; exact absurd hr_mem hnot
      · refine Finset.sum_eq_zero fun j hj => ?_
        have hnat : ((Nat.choose m j : ℕ) : PS) = MvPowerSeries.C (Nat.choose m j : ℚ) :=
          (map_natCast (MvPowerSeries.C (σ := Fin 4) (R := ℚ)) _).symm
        rw [mul_comm (u ^ j * v ^ (m - j)), hnat, coeff_C_mul]
        have hpg := isPureGrade_mul (isPureGrade_pow hu j) (isPureGrade_pow hv (m - j))
        have hne_g : grade d ≠ (j : ℤ) * 1 + ((m - j : ℕ) : ℤ) * (-1) := by
          simp only [Finset.mem_range] at hj
          intro heq
          apply hev
          refine ⟨j, ?_⟩
          omega
        rw [hpg d hne_g, mul_zero]
    simp_rw [hterm]
    have hvan : ∀ r, totalDeg d < 2 * r → coeff d ((u * v) ^ r) = 0 := by
      intro r hr
      rw [mul_pow, coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hadd : x.1 + x.2 = d := by simpa using hx
      have htd := totalDeg_add x.1 x.2
      rw [hadd] at htd
      by_cases h1 : totalDeg x.1 < r
      · rw [coeff_pow_eq_zero_of_lt hu0 r x.1 h1, zero_mul]
      · rw [coeff_pow_eq_zero_of_lt hv0 r x.2 (by omega), mul_zero]
    rw [← Finset.sum_filter]
    symm
    rw [← Finset.sum_filter_of_ne (p := fun r => 2 * r ≤ totalDeg d)
        (fun r _ hne => by by_contra h; exact hne (by rw [hvan r (by omega), mul_zero]))]
    refine Finset.sum_bij (fun r _ => 2 * r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      exact ⟨by omega, even_two_mul r⟩
    · intro r1 _ r2 _ h; omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      rcases hm.2 with ⟨r, rfl⟩
      exact ⟨r, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
    · intro r _
      have hdiv : 2 * r / 2 = r := by omega
      rw [hdiv]
  · change (if grade d = 0 then coeff d (geom (u + v)) else 0) = coeff d (S (u * v))
    rw [if_neg hd]
    exact (hS_pure d hd).symm

def F : PS := diag P_B
def G : PS := S (X 0 * X 2) * S (X 0 * X 3) * S (X 1 * X 2) * S (X 1 * X 3)

lemma F_eq_G : F = G := by
  have hC0ne : constantCoeff C0 ≠ 0 := by rw [constantCoeff_C0]; norm_num
  have hC0inv : C0⁻¹ * C0 = 1 := MvPowerSeries.inv_mul_cancel C0 hC0ne
  have hC0inv' : C0 * C0⁻¹ = 1 := by rw [mul_comm]; exact hC0inv
  have hC0inv_pure : IsPureGrade 0 C0⁻¹ := isPureGrade_inv_of_pure0 isPureGrade_C0 hC0ne
  set u : PS := -(C0⁻¹ * Cp)
  set v : PS := -(C0⁻¹ * Cm)
  have hu0 : constantCoeff u = 0 := by simp [u, constantCoeff_Cp]
  have hv0 : constantCoeff v = 0 := by simp [v, constantCoeff_Cm]
  have hu_pure : IsPureGrade 1 u := by
    simpa [u] using isPureGrade_neg (isPureGrade_mul hC0inv_pure isPureGrade_Cp)
  have hv_pure : IsPureGrade (-1) v := by
    simpa [v] using isPureGrade_neg (isPureGrade_mul hC0inv_pure isPureGrade_Cm)
  have hPB : P_B = C0⁻¹ * geom (u + v) := by
    have h1 : (1 - (u + v)) * (C0 * P_B) = 1 := by
      have : (1 - (u + v)) * C0 = Q := by
        rw [Q_eq_split]
        dsimp only [u, v]
        calc (1 - (-(C0⁻¹ * Cp) + -(C0⁻¹ * Cm))) * C0
            = C0 + (C0⁻¹ * C0) * Cp + (C0⁻¹ * C0) * Cm := by ring
          _ = C0 + 1 * Cp + 1 * Cm := by rw [hC0inv]
          _ = C0 + Cp + Cm := by ring
      rw [← mul_assoc, this, Q_mul_PB]
    have h2 : (1 - (u + v)) * geom (u + v) = 1 := one_sub_mul_geom (by simp [hu0, hv0])
    have h3 : C0 * P_B = geom (u + v) := by
      calc C0 * P_B = 1 * (C0 * P_B) := (one_mul _).symm
        _ = (geom (u + v) * (1 - (u + v))) * (C0 * P_B) := by rw [mul_comm (geom _), h2]
        _ = geom (u + v) * ((1 - (u + v)) * (C0 * P_B)) := mul_assoc _ _ _
        _ = geom (u + v) * 1 := by rw [h1]
        _ = geom (u + v) := mul_one _
    calc P_B = (C0⁻¹ * C0) * P_B := by rw [hC0inv, one_mul]
      _ = C0⁻¹ * (C0 * P_B) := mul_assoc _ _ _
      _ = C0⁻¹ * geom (u + v) := by rw [h3]
  have hF : F = C0⁻¹ * S (u * v) := by
    rw [F, hPB, diag_mul_of_pure0 hC0inv_pure, diag_geom_add hu0 hv0 hu_pure hv_pure]
  have hRF : (C0 ^ 2 - 4 * Cp * Cm) * F ^ 2 = 1 := by
    have hSsq := one_sub_four_mul_S_sq (y := u * v) (by simp [hu0])
    have huv : u * v = C0⁻¹ ^ 2 * Cp * Cm := by dsimp only [u, v]; ring
    have h1 : (C0 ^ 2 - 4 * Cp * Cm) * F ^ 2 = (1 - 4 * (u * v)) * (S (u * v)) ^ 2 := by
      rw [hF, huv]
      have hsq : C0 ^ 2 * C0⁻¹ ^ 2 = 1 := by rw [← mul_pow, hC0inv', one_pow]
      calc (C0 ^ 2 - 4 * Cp * Cm) * (C0⁻¹ * S (C0⁻¹ ^ 2 * Cp * Cm)) ^ 2
          = (C0 ^ 2 * C0⁻¹ ^ 2 - 4 * (C0⁻¹ ^ 2 * Cp * Cm)) *
              (S (C0⁻¹ ^ 2 * Cp * Cm)) ^ 2 := by ring
        _ = (1 - 4 * (C0⁻¹ ^ 2 * Cp * Cm)) * (S (C0⁻¹ ^ 2 * Cp * Cm)) ^ 2 := by rw [hsq]
    rw [h1, hSsq]
  have hRG : ((1 - 4 * X 0 * X 2) * (1 - 4 * X 0 * X 3) *
              (1 - 4 * X 1 * X 2) * (1 - 4 * X 1 * X 3)) * G ^ 2 = 1 := by
    have h02 := one_sub_four_mul_S_sq (y := (X 0 * X 2 : PS)) (by simp)
    have h03 := one_sub_four_mul_S_sq (y := (X 0 * X 3 : PS)) (by simp)
    have h12 := one_sub_four_mul_S_sq (y := (X 1 * X 2 : PS)) (by simp)
    have h13 := one_sub_four_mul_S_sq (y := (X 1 * X 3 : PS)) (by simp)
    dsimp only [G]
    calc ((1 - 4 * X 0 * X 2) * (1 - 4 * X 0 * X 3) *
            (1 - 4 * X 1 * X 2) * (1 - 4 * X 1 * X 3)) *
            (S (X 0 * X 2) * S (X 0 * X 3) * S (X 1 * X 2) * S (X 1 * X 3)) ^ 2
        = ((1 - 4 * (X 0 * X 2)) * (S (X 0 * X 2)) ^ 2) *
          ((1 - 4 * (X 0 * X 3)) * (S (X 0 * X 3)) ^ 2) *
          ((1 - 4 * (X 1 * X 2)) * (S (X 1 * X 2)) ^ 2) *
          ((1 - 4 * (X 1 * X 3)) * (S (X 1 * X 3)) ^ 2) := by ring
      _ = 1 * 1 * 1 * 1 := by rw [h02, h03, h12, h13]
      _ = 1 := by ring
  have hR_eq : C0 ^ 2 - 4 * Cp * Cm =
      (1 - 4 * X 0 * X 2) * (1 - 4 * X 0 * X 3) *
      (1 - 4 * X 1 * X 2) * (1 - 4 * X 1 * X 3) := by
    unfold C0 Cp Cm; ring
  rw [← hR_eq] at hRG
  have hsq_eq : F ^ 2 = G ^ 2 := by
    calc F ^ 2 = F ^ 2 * ((C0 ^ 2 - 4 * Cp * Cm) * G ^ 2) := by rw [hRG, mul_one]
      _ = ((C0 ^ 2 - 4 * Cp * Cm) * F ^ 2) * G ^ 2 := by ring
      _ = 1 * G ^ 2 := by rw [hRF]
      _ = G ^ 2 := one_mul _
  have hdiff : (F - G) * (F + G) = 0 := by
    calc (F - G) * (F + G) = F ^ 2 - G ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hsq_eq
  have hF0 : constantCoeff F = 1 := by
    rw [hF, map_mul, constantCoeff_S (by simp [hu0]), mul_one]
    have h1 := congr_arg constantCoeff hC0inv
    rw [map_mul, constantCoeff_C0, mul_one, map_one] at h1
    exact h1
  have hG0 : constantCoeff G = 1 := by
    simp only [G, map_mul, constantCoeff_S (y := (X _ * X _ : PS)) (by simp), mul_one]
  have hFGne : constantCoeff (F + G) ≠ 0 := by
    rw [map_add, hF0, hG0]; norm_num
  have hinv := MvPowerSeries.inv_mul_cancel (F + G) hFGne
  have hsub0 : F - G = 0 := by
    calc F - G = (F - G) * ((F + G) * (F + G)⁻¹) := by rw [mul_comm (F + G), hinv, mul_one]
      _ = ((F - G) * (F + G)) * (F + G)⁻¹ := (mul_assoc _ _ _).symm
      _ = 0 * (F + G)⁻¹ := by rw [hdiff]
      _ = 0 := zero_mul _
  exact sub_eq_zero.mp hsub0

/-! ### Section 3: Closed Lower Bound on `coeff d G` -/

lemma coeff_S_X_mul_X {i j : Fin 4} (hij : i ≠ j) (d : Fin 4 →₀ ℕ) :
    coeff d (S (X i * X j)) =
      if d = d i • Finsupp.single i 1 + d i • Finsupp.single j 1 then
        (Nat.choose (2 * d i) (d i) : ℚ)
      else 0 := by
  change ∑ r ∈ Finset.range (totalDeg d + 1), (Nat.choose (2 * r) r : ℚ) * coeff d ((X i * X j) ^ r) = _
  have hpow : ∀ r : ℕ, ((X i * X j : PS) ^ r) =
      monomial (r • Finsupp.single i 1 + r • Finsupp.single j 1) 1 := by
    intro r
    induction r with
    | zero => simp [monomial_zero_eq_C]
    | succ r ih =>
      rw [pow_succ, ih, show (X i : PS) = monomial (Finsupp.single i 1) 1 from rfl,
          show (X j : PS) = monomial (Finsupp.single j 1) 1 from rfl,
          monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one]
      congr 1
      simp only [add_smul, one_smul]
      ac_rfl
  simp_rw [hpow, coeff_monomial]
  split_ifs with hd
  · have hle : d i < totalDeg d + 1 := by
      simp only [totalDeg]; fin_cases i <;> simp <;> omega
    rw [Finset.sum_eq_single (d i)]
    · rw [if_pos hd, mul_one]
    · intro r _ hne
      have hne_m : r • Finsupp.single i 1 + r • Finsupp.single j 1 ≠ d := by
        intro heq
        have := congr_arg (fun f : Fin 4 →₀ ℕ => f i) heq
        simp [hij] at this
        exact hne this
      rw [if_neg hne_m.symm, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hle) hnot
  · refine Finset.sum_eq_zero fun r _ => ?_
    have hne_m : r • Finsupp.single i 1 + r • Finsupp.single j 1 ≠ d := by
      intro heq
      have hri : r = d i := by
        have := congr_arg (fun f : Fin 4 →₀ ℕ => f i) heq
        simpa [hij] using this
      rw [hri] at heq
      exact hd heq.symm
    rw [if_neg hne_m.symm, mul_zero]

lemma coeff_H0 (u : Fin 4 →₀ ℕ) :
    coeff u (S (X 0 * X 2) * S (X 0 * X 3)) =
      if u 1 = 0 ∧ u 0 = u 2 + u 3 then
        (Nat.choose (2 * u 2) (u 2) : ℚ) * (Nat.choose (2 * u 3) (u 3) : ℚ)
      else 0 := by
  rw [coeff_mul]
  set p0 : Fin 4 →₀ ℕ := u 2 • Finsupp.single 0 1 + u 2 • Finsupp.single 2 1
  set q0 : Fin 4 →₀ ℕ := u 3 • Finsupp.single 0 1 + u 3 • Finsupp.single 3 1
  have hterm : ∀ x : (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ), x.1 + x.2 = u →
      coeff x.1 (S (X 0 * X 2)) * coeff x.2 (S (X 0 * X 3)) ≠ 0 →
      x = (p0, q0) := by
    intro x hadd hne
    rw [coeff_S_X_mul_X (by decide), coeff_S_X_mul_X (by decide)] at hne
    have h1 : x.1 = x.1 0 • Finsupp.single 0 1 + x.1 0 • Finsupp.single 2 1 := by
      by_contra h; rw [if_neg h, zero_mul] at hne; exact hne rfl
    have h2 : x.2 = x.2 0 • Finsupp.single 0 1 + x.2 0 • Finsupp.single 3 1 := by
      by_contra h; rw [if_neg h, mul_zero] at hne; exact hne rfl
    have hu2 : u 2 = x.1 0 := by
      have := congr_arg (fun f : Fin 4 →₀ ℕ => f 2) hadd
      rw [Finsupp.add_apply, h1, h2] at this; simpa using this.symm
    have hu3 : u 3 = x.2 0 := by
      have := congr_arg (fun f : Fin 4 →₀ ℕ => f 3) hadd
      rw [Finsupp.add_apply, h1, h2] at this; simpa using this.symm
    exact Prod.ext (by rw [h1, ← hu2]) (by rw [h2, ← hu3])
  split_ifs with hu
  · have hadd0 : p0 + q0 = u := by
      ext i
      fin_cases i <;> simp [p0, q0, hu.1, hu.2]
    rw [Finset.sum_eq_single (p0, q0)]
    · rw [coeff_S_X_mul_X (by decide), coeff_S_X_mul_X (by decide)]
      have hp0 : p0 0 = u 2 := by simp [p0]
      have hq0 : q0 0 = u 3 := by simp [q0]
      rw [hp0, hq0, if_pos rfl, if_pos rfl]
    · intro x hx hne
      by_contra h0
      exact hne (hterm x (by simpa using hx) h0)
    · intro hnot
      exact absurd (by simpa using hadd0) hnot
  · refine Finset.sum_eq_zero fun x hx => ?_
    by_contra h0
    have hxeq := hterm x (by simpa using hx) h0
    subst hxeq
    have hadd : p0 + q0 = u := by simpa using hx
    apply hu
    constructor
    · have := congr_arg (fun f : Fin 4 →₀ ℕ => f 1) hadd
      simpa [p0, q0] using this.symm
    · have := congr_arg (fun f : Fin 4 →₀ ℕ => f 0) hadd
      simpa [p0, q0] using this.symm

lemma coeff_H1 (v : Fin 4 →₀ ℕ) :
    coeff v (S (X 1 * X 2) * S (X 1 * X 3)) =
      if v 0 = 0 ∧ v 1 = v 2 + v 3 then
        (Nat.choose (2 * v 2) (v 2) : ℚ) * (Nat.choose (2 * v 3) (v 3) : ℚ)
      else 0 := by
  rw [coeff_mul]
  set p0 : Fin 4 →₀ ℕ := v 2 • Finsupp.single 1 1 + v 2 • Finsupp.single 2 1
  set q0 : Fin 4 →₀ ℕ := v 3 • Finsupp.single 1 1 + v 3 • Finsupp.single 3 1
  have hterm : ∀ x : (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ), x.1 + x.2 = v →
      coeff x.1 (S (X 1 * X 2)) * coeff x.2 (S (X 1 * X 3)) ≠ 0 →
      x = (p0, q0) := by
    intro x hadd hne
    rw [coeff_S_X_mul_X (by decide), coeff_S_X_mul_X (by decide)] at hne
    have h1 : x.1 = x.1 1 • Finsupp.single 1 1 + x.1 1 • Finsupp.single 2 1 := by
      by_contra h; rw [if_neg h, zero_mul] at hne; exact hne rfl
    have h2 : x.2 = x.2 1 • Finsupp.single 1 1 + x.2 1 • Finsupp.single 3 1 := by
      by_contra h; rw [if_neg h, mul_zero] at hne; exact hne rfl
    have hv2 : v 2 = x.1 1 := by
      have := congr_arg (fun f : Fin 4 →₀ ℕ => f 2) hadd
      rw [Finsupp.add_apply, h1, h2] at this; simpa using this.symm
    have hv3 : v 3 = x.2 1 := by
      have := congr_arg (fun f : Fin 4 →₀ ℕ => f 3) hadd
      rw [Finsupp.add_apply, h1, h2] at this; simpa using this.symm
    exact Prod.ext (by rw [h1, ← hv2]) (by rw [h2, ← hv3])
  split_ifs with hv
  · have hadd0 : p0 + q0 = v := by
      ext i
      fin_cases i <;> simp [p0, q0, hv.1, hv.2]
    rw [Finset.sum_eq_single (p0, q0)]
    · rw [coeff_S_X_mul_X (by decide), coeff_S_X_mul_X (by decide)]
      have hp0 : p0 1 = v 2 := by simp [p0]
      have hq0 : q0 1 = v 3 := by simp [q0]
      rw [hp0, hq0, if_pos rfl, if_pos rfl]
    · intro x hx hne
      by_contra h0
      exact hne (hterm x (by simpa using hx) h0)
    · intro hnot
      exact absurd (by simpa using hadd0) hnot
  · refine Finset.sum_eq_zero fun x hx => ?_
    by_contra h0
    have hxeq := hterm x (by simpa using hx) h0
    subst hxeq
    have hadd : p0 + q0 = v := by simpa using hx
    apply hv
    constructor
    · have := congr_arg (fun f : Fin 4 →₀ ℕ => f 0) hadd
      simpa [p0, q0] using this.symm
    · have := congr_arg (fun f : Fin 4 →₀ ℕ => f 1) hadd
      simpa [p0, q0] using this.symm

lemma B_ge_sum (N : ℕ) (n : Fin 4 → ℕ) (h01 : n 0 + n 1 = N) (h23 : n 2 + n 3 = N) :
    ((∑ a ∈ Finset.Icc (n 0 + n 2 - N) (min (n 0) (n 2)),
      Nat.choose (2 * a) a * Nat.choose (2 * (n 0 - a)) (n 0 - a) *
      Nat.choose (2 * (n 2 - a)) (n 2 - a) *
      Nat.choose (2 * (n 3 - (n 0 - a))) (n 3 - (n 0 - a)) : ℕ) : ℚ) ≤ (B n : ℚ) := by
  let d : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm n
  have hd_apply : ∀ i, d i = n i := fun i => rfl
  have hgd : grade d = 0 := by simp [grade, hd_apply]; omega
  have hBG : (B n : ℚ) = coeff d G := by
    have hFG := congr_arg (coeff d) F_eq_G
    rw [← hFG]
    change (B n : ℚ) = if grade d = 0 then coeff d P_B else 0
    rw [if_pos hgd]
    rfl
  rw [hBG]
  have hGmul : G = (S (X 0 * X 2) * S (X 0 * X 3)) * (S (X 1 * X 2) * S (X 1 * X 3)) := by
    unfold G; ring
  rw [hGmul, coeff_mul]
  let f : ℕ → (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ) := fun a =>
    (n 0 • Finsupp.single 0 1 + a • Finsupp.single 2 1 + (n 0 - a) • Finsupp.single 3 1,
     n 1 • Finsupp.single 1 1 + (n 2 - a) • Finsupp.single 2 1 +
       (n 3 - (n 0 - a)) • Finsupp.single 3 1)
  have hf_add : ∀ a ∈ Finset.Icc (n 0 + n 2 - N) (min (n 0) (n 2)), (f a).1 + (f a).2 = d := by
    intro a ha
    simp only [Finset.mem_Icc] at ha
    ext i
    fin_cases i <;> simp [f, hd_apply] <;> omega
  have hf_inj : Set.InjOn f (Finset.Icc (n 0 + n 2 - N) (min (n 0) (n 2))) := by
    intro a1 _ a2 _ h
    have := congr_arg (fun p : (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ) => p.1 2) h
    simpa [f] using this
  have hnonneg : ∀ x : (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ),
      0 ≤ coeff x.1 (S (X 0 * X 2) * S (X 0 * X 3)) *
          coeff x.2 (S (X 1 * X 2) * S (X 1 * X 3)) := by
    intro x
    rw [coeff_H0, coeff_H1]
    split_ifs <;> positivity
  calc ((∑ a ∈ Finset.Icc (n 0 + n 2 - N) (min (n 0) (n 2)),
          Nat.choose (2 * a) a * Nat.choose (2 * (n 0 - a)) (n 0 - a) *
          Nat.choose (2 * (n 2 - a)) (n 2 - a) *
          Nat.choose (2 * (n 3 - (n 0 - a))) (n 3 - (n 0 - a)) : ℕ) : ℚ)
      = ∑ a ∈ Finset.Icc (n 0 + n 2 - N) (min (n 0) (n 2)),
          coeff (f a).1 (S (X 0 * X 2) * S (X 0 * X 3)) *
          coeff (f a).2 (S (X 1 * X 2) * S (X 1 * X 3)) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        simp only [Finset.mem_Icc] at ha
        rw [coeff_H0, coeff_H1]
        have hu1 : (f a).1 1 = 0 := by simp [f]
        have hu0 : (f a).1 0 = (f a).1 2 + (f a).1 3 := by simp [f]; omega
        have hv0 : (f a).2 0 = 0 := by simp [f]
        have hv1 : (f a).2 1 = (f a).2 2 + (f a).2 3 := by simp [f]; omega
        rw [if_pos ⟨hu1, hu0⟩, if_pos ⟨hv0, hv1⟩]
        simp [f]
        ring
    _ = ∑ x ∈ (Finset.Icc (n 0 + n 2 - N) (min (n 0) (n 2))).image f,
          coeff x.1 (S (X 0 * X 2) * S (X 0 * X 3)) *
          coeff x.2 (S (X 1 * X 2) * S (X 1 * X 3)) := by
        rw [Finset.sum_image hf_inj]
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hnonneg x)
        exact Finset.image_subset_iff.mpr fun a ha => by simpa using hf_add a ha

/-! ### Section 4: Elementary Lower Bound -/

lemma centralBinom_sq_bound (k : ℕ) :
    16 ^ k ≤ (Nat.choose (2 * k) k) ^ 2 * (4 * k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := Nat.succ_mul_centralBinom_succ k
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at hstep
    have hmul : (k + 1) ^ 2 * 16 ^ (k + 1) ≤
        (k + 1) ^ 2 * ((Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 * (4 * (k + 1) + 1)) := by
      have h1 : (k + 1) ^ 2 * 16 ^ (k + 1) = 16 * (k + 1) ^ 2 * 16 ^ k := by ring
      have h2 : 16 * (k + 1) ^ 2 * (4 * k + 1) ≤ 4 * (2 * k + 1) ^ 2 * (4 * (k + 1) + 1) := by
        nlinarith
      have h3 : 4 * (2 * k + 1) ^ 2 * (Nat.choose (2 * k) k) ^ 2 =
          (k + 1) ^ 2 * (Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 := by
        have := congr_arg (· ^ 2) hstep
        linarith
      calc (k + 1) ^ 2 * 16 ^ (k + 1)
          = 16 * (k + 1) ^ 2 * 16 ^ k := h1
        _ ≤ 16 * (k + 1) ^ 2 * ((Nat.choose (2 * k) k) ^ 2 * (4 * k + 1)) :=
            Nat.mul_le_mul_left _ ih
        _ = (16 * (k + 1) ^ 2 * (4 * k + 1)) * (Nat.choose (2 * k) k) ^ 2 := by ring
        _ ≤ (4 * (2 * k + 1) ^ 2 * (4 * (k + 1) + 1)) * (Nat.choose (2 * k) k) ^ 2 :=
            Nat.mul_le_mul_right _ h2
        _ = (4 * (2 * k + 1) ^ 2 * (Nat.choose (2 * k) k) ^ 2) * (4 * (k + 1) + 1) := by ring
        _ = (k + 1) ^ 2 * ((Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 * (4 * (k + 1) + 1)) := by
            rw [h3]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

lemma main_bound : ∃ ε : ℝ, 0 < ε ∧ ∀ (N : ℕ) (n : Fin 4 → ℕ), 1 ≤ N → n 0 + n 1 = N →
    n 2 + n 3 = N → ε * 4 ^ N / N ≤ B n := by
  refine ⟨1 / 20, by norm_num, fun N n hN h01 h23 => ?_⟩
  set m := min (min (n 0) (n 1)) (min (n 2) (n 3))
  set I := Finset.Icc (n 0 + n 2 - N) (min (n 0) (n 2))
  have hcard : I.card = m + 1 := by
    simp only [I, Nat.card_Icc, m]; omega
  have hterm : ∀ a ∈ I,
      4 ^ N ≤ Nat.choose (2 * a) a * Nat.choose (2 * (n 0 - a)) (n 0 - a) *
              Nat.choose (2 * (n 2 - a)) (n 2 - a) *
              Nat.choose (2 * (n 3 - (n 0 - a))) (n 3 - (n 0 - a)) *
              ((4 * m + 1) * (4 * N + 1)) := by
    intro a ha
    simp only [I, Finset.mem_Icc] at ha
    set b := n 0 - a
    set c := n 2 - a
    set e := n 3 - b
    have hsum : a + b + c + e = N := by omega
    have hsq1 := centralBinom_sq_bound a
    have hsq2 := centralBinom_sq_bound b
    have hsq3 := centralBinom_sq_bound c
    have hsq4 := centralBinom_sq_bound e
    have hprod_le : (4 * a + 1) * (4 * b + 1) * (4 * c + 1) * (4 * e + 1) ≤
        ((4 * m + 1) * (4 * N + 1)) ^ 2 := by
      have haN : a ≤ N := by omega
      have hbN : b ≤ N := by omega
      have hcN : c ≤ N := by omega
      have heN : e ≤ N := by omega
      rcases le_total (min (n 0) (n 1)) (min (n 2) (n 3)) with hle1 | hle1
      · have hm1 : m = min (n 0) (n 1) := min_eq_left hle1
        rcases le_total (n 0) (n 1) with hle2 | hle2
        · have hm0 : m = n 0 := by rw [hm1, min_eq_left hle2]
          have ha' : a ≤ m := by omega
          have hb' : b ≤ m := by omega
          calc (4 * a + 1) * (4 * b + 1) * (4 * c + 1) * (4 * e + 1)
              ≤ (4 * m + 1) * (4 * m + 1) * (4 * N + 1) * (4 * N + 1) := by gcongr
            _ = ((4 * m + 1) * (4 * N + 1)) ^ 2 := by ring
        · have hm0 : m = n 1 := by rw [hm1, min_eq_right hle2]
          have hc' : c ≤ m := by omega
          have he' : e ≤ m := by omega
          calc (4 * a + 1) * (4 * b + 1) * (4 * c + 1) * (4 * e + 1)
              ≤ (4 * N + 1) * (4 * N + 1) * (4 * m + 1) * (4 * m + 1) := by gcongr
            _ = ((4 * m + 1) * (4 * N + 1)) ^ 2 := by ring
      · have hm1 : m = min (n 2) (n 3) := min_eq_right hle1
        rcases le_total (n 2) (n 3) with hle2 | hle2
        · have hm0 : m = n 2 := by rw [hm1, min_eq_left hle2]
          have ha' : a ≤ m := by omega
          have hc' : c ≤ m := by omega
          calc (4 * a + 1) * (4 * b + 1) * (4 * c + 1) * (4 * e + 1)
              ≤ (4 * m + 1) * (4 * N + 1) * (4 * m + 1) * (4 * N + 1) := by gcongr
            _ = ((4 * m + 1) * (4 * N + 1)) ^ 2 := by ring
        · have hm0 : m = n 3 := by rw [hm1, min_eq_right hle2]
          have hb' : b ≤ m := by omega
          have he' : e ≤ m := by omega
          calc (4 * a + 1) * (4 * b + 1) * (4 * c + 1) * (4 * e + 1)
              ≤ (4 * N + 1) * (4 * m + 1) * (4 * N + 1) * (4 * m + 1) := by gcongr
            _ = ((4 * m + 1) * (4 * N + 1)) ^ 2 := by ring
    have h16 : (4 ^ N) ^ 2 ≤
        (Nat.choose (2 * a) a * Nat.choose (2 * b) b *
         Nat.choose (2 * c) c * Nat.choose (2 * e) e *
         ((4 * m + 1) * (4 * N + 1))) ^ 2 := by
      have hpow : (4 ^ N) ^ 2 = 16 ^ a * 16 ^ b * 16 ^ c * 16 ^ e := by
        rw [← pow_add, ← pow_add, ← pow_add, hsum, ← pow_mul, mul_comm N 2, pow_mul]
        norm_num
      rw [hpow]
      calc 16 ^ a * 16 ^ b * 16 ^ c * 16 ^ e
          ≤ ((Nat.choose (2 * a) a) ^ 2 * (4 * a + 1)) *
            ((Nat.choose (2 * b) b) ^ 2 * (4 * b + 1)) *
            ((Nat.choose (2 * c) c) ^ 2 * (4 * c + 1)) *
            ((Nat.choose (2 * e) e) ^ 2 * (4 * e + 1)) := by gcongr
        _ = (Nat.choose (2 * a) a * Nat.choose (2 * b) b *
             Nat.choose (2 * c) c * Nat.choose (2 * e) e) ^ 2 *
            ((4 * a + 1) * (4 * b + 1) * (4 * c + 1) * (4 * e + 1)) := by ring
        _ ≤ (Nat.choose (2 * a) a * Nat.choose (2 * b) b *
             Nat.choose (2 * c) c * Nat.choose (2 * e) e) ^ 2 *
            ((4 * m + 1) * (4 * N + 1)) ^ 2 := Nat.mul_le_mul_left _ hprod_le
        _ = _ := by ring
    by_contra hlt
    push Not at hlt
    have hlt2 := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    omega
  have hsum_nat : (m + 1) * 4 ^ N ≤
      (∑ a ∈ I, Nat.choose (2 * a) a * Nat.choose (2 * (n 0 - a)) (n 0 - a) *
        Nat.choose (2 * (n 2 - a)) (n 2 - a) *
        Nat.choose (2 * (n 3 - (n 0 - a))) (n 3 - (n 0 - a))) *
      ((4 * m + 1) * (4 * N + 1)) := by
    calc (m + 1) * 4 ^ N = ∑ _a ∈ I, 4 ^ N := by rw [Finset.sum_const, hcard, smul_eq_mul]
      _ ≤ ∑ a ∈ I, (Nat.choose (2 * a) a * Nat.choose (2 * (n 0 - a)) (n 0 - a) *
            Nat.choose (2 * (n 2 - a)) (n 2 - a) *
            Nat.choose (2 * (n 3 - (n 0 - a))) (n 3 - (n 0 - a)) *
            ((4 * m + 1) * (4 * N + 1))) := Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_mul]
  have hB_q := B_ge_sum N n h01 h23
  have hB_z : ((∑ a ∈ I, Nat.choose (2 * a) a * Nat.choose (2 * (n 0 - a)) (n 0 - a) *
      Nat.choose (2 * (n 2 - a)) (n 2 - a) *
      Nat.choose (2 * (n 3 - (n 0 - a))) (n 3 - (n 0 - a)) : ℕ) : ℤ) ≤ B n := by
    exact_mod_cast hB_q
  have hB_r : ((∑ a ∈ I, Nat.choose (2 * a) a * Nat.choose (2 * (n 0 - a)) (n 0 - a) *
      Nat.choose (2 * (n 2 - a)) (n 2 - a) *
      Nat.choose (2 * (n 3 - (n 0 - a))) (n 3 - (n 0 - a)) : ℕ) : ℝ) ≤ (B n : ℝ) := by
    exact_mod_cast hB_z
  have hsum_r : ((m + 1 : ℕ) : ℝ) * (4 : ℝ) ^ N ≤
      (B n : ℝ) * (((4 * m + 1 : ℕ) : ℝ) * ((4 * N + 1 : ℕ) : ℝ)) := by
    have h1 : ((m + 1 : ℕ) : ℝ) * (4 : ℝ) ^ N ≤
        ((∑ a ∈ I, Nat.choose (2 * a) a * Nat.choose (2 * (n 0 - a)) (n 0 - a) *
          Nat.choose (2 * (n 2 - a)) (n 2 - a) *
          Nat.choose (2 * (n 3 - (n 0 - a))) (n 3 - (n 0 - a)) : ℕ) : ℝ) *
        (((4 * m + 1 : ℕ) : ℝ) * ((4 * N + 1 : ℕ) : ℝ)) := by
      exact_mod_cast hsum_nat
    exact h1.trans (mul_le_mul_of_nonneg_right hB_r (by positivity))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h4m : ((4 * m + 1 : ℕ) : ℝ) ≤ 4 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h4N : ((4 * N + 1 : ℕ) : ℝ) ≤ 5 * (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    push_cast; linarith
  have hBnonneg : (0 : ℝ) ≤ B n := by
    exact le_trans (by positivity) hB_r
  rw [div_le_iff₀ hNpos]
  have hprod_bound : ((4 * m + 1 : ℕ) : ℝ) * ((4 * N + 1 : ℕ) : ℝ) ≤
      20 * ((m + 1 : ℕ) : ℝ) * (N : ℝ) := by
    calc ((4 * m + 1 : ℕ) : ℝ) * ((4 * N + 1 : ℕ) : ℝ)
        ≤ (4 * ((m + 1 : ℕ) : ℝ)) * (5 * (N : ℝ)) := by gcongr
      _ = 20 * ((m + 1 : ℕ) : ℝ) * (N : ℝ) := by ring
  have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hprod_bound hBnonneg]

end

end OMA.Mo253782

theorem OMA.solution : type_of% @OMA.S_mo_253782.main :=
  OMA.Mo253782.main_bound
