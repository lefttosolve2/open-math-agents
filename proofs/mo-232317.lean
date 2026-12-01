import OMAStatements.S_mo_232317

namespace Proof_S_mo_232317

open Finset
open OMA.S_mo_232317

structure q0 (n b : ℕ) where
  coord : Fin n → Fin (b + 1)
  deriving DecidableEq, Fintype

instance {n b : ℕ} : CoeFun (q0 n b) (fun _ => Fin n → Fin (b + 1)) :=
  ⟨q0.coord⟩

lemma q11 {n b : ℕ} {x y : q0 n b} (h : ∀ i, x i = y i) : x = y := by
  cases x
  cases y
  congr
  exact funext h

-- The order compares the largest value at a differing coordinate, with the
-- coordinate index breaking ties. It restricts to the same order on every q7.
def key {n : ℕ} (i : Fin n) (v : ℕ) : ℕ := v * n + i.val

lemma q29 {n : ℕ} {i j : Fin n} {u v : ℕ} :
    key i u < key j v ↔ u < v ∨ u = v ∧ i < j := by
  have aux (a c : ℕ) (p q : Fin n) (h : a < c) : key p a < key q c := by
    have hmul := Nat.mul_le_mul_right n (show a + 1 ≤ c by omega)
    rw [Nat.add_mul] at hmul
    have hp := p.isLt
    unfold key
    omega
  rcases lt_trichotomy u v with h | h | h
  · simp [h, aux u v i j h]
  · subst v
    change u * n + i.val < u * n + j.val ↔ u < u ∨ u = u ∧ i.val < j.val
    omega
  · have h' := aux v u j i h
    simp [not_lt_of_gt h, (ne_of_gt h), not_lt_of_gt h']

def q5 {n b : ℕ} (x y : q0 n b) : Prop :=
  ∃ i : Fin n, x i < y i ∧
    ∀ j : Fin n, y j < x j → key j (x j).val < key i (y i).val

instance {n b : ℕ} (x y : q0 n b) : Decidable (q5 x y) :=
  inferInstanceAs (Decidable (∃ i : Fin n, x i < y i ∧
    ∀ j : Fin n, y j < x j → key j (x j).val < key i (y i).val))

lemma q71 {n b : ℕ} (x : q0 n b) : ¬ q5 x x := by
  rintro ⟨i, hi, _⟩
  exact (lt_irrefl _ hi)

lemma q49 {n b : ℕ} {x y : q0 n b} (h : q5 x y) : ¬ q5 y x := by
  rintro ⟨j, hj, hj'⟩
  obtain ⟨i, hi, hi'⟩ := h
  exact (lt_asymm (hi' j hj)) (hj' i hi)

lemma q43 {n : ℕ} (i : Fin n) : Monotone (key i) := by
  intro a b h
  exact Nat.add_le_add_right (Nat.mul_le_mul_right n h) _

lemma q100 {n : ℕ} (i : Fin n) : StrictMono (key i) := by
  intro a b h
  exact q29.mpr (Or.inl h)

lemma q76 {n b : ℕ} {x y z : q0 n b} (hxy : q5 x y)
    (hyz : q5 y z) : q5 x z := by
  obtain ⟨i, hi, hi'⟩ := hxy
  obtain ⟨j, hj, hj'⟩ := hyz
  by_cases h : key i (y i).val ≤ key j (z j).val
  · refine ⟨j, lt_of_not_ge (fun hc => ?_), fun l hl => ?_⟩
    · exact (not_lt_of_ge (h.trans (q43 j hc))) (hi' j (lt_of_lt_of_le hj hc))
    · by_cases hly : y l < x l
      · exact (hi' l hly).trans_le h
      · exact (q43 l (le_of_not_gt hly)).trans_lt (hj' l (hl.trans_le (le_of_not_gt hly)))
  · have hh := lt_of_not_ge h
    have hiz : y i ≤ z i := by
      by_contra! h'
      exact lt_asymm hh (hj' i h')
    refine ⟨i, hi.trans_le hiz, fun l hl => ?_⟩
    by_cases hly : y l < x l
    · exact (hi' l hly).trans_le (q43 i hiz)
    · exact ((q43 l (le_of_not_gt hly)).trans_lt
        ((hj' l (hl.trans_le (le_of_not_gt hly))).trans hh)).trans_le (q43 i hiz)

lemma q48 {n b : ℕ} {x y : q0 n b} (h : x ≠ y) :
    q5 x y ∨ q5 y x := by
  classical
  let s := univ.filter fun i : Fin n => x i ≠ y i
  have hs : s.Nonempty := by
    by_contra hh
    apply h
    apply q11
    intro i
    by_contra hne
    exact hh ⟨i, mem_filter.mpr ⟨mem_univ _, hne⟩⟩
  let w (i : Fin n) := key i (max (x i).val (y i).val)
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s w hs
  have hi' : x i ≠ y i := (mem_filter.mp hi).2
  have hstrict (j : Fin n) (hj : x j ≠ y j) (hji : j ≠ i) : w j < w i := by
    have hle := hmax j (by simp [s, hj])
    apply lt_of_le_of_ne hle
    intro heq
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · rcases lt_trichotomy (max (x j).val (y j).val) (max (x i).val (y i).val) with hv | hv | hv
      · exact (ne_of_lt (q29.mpr (Or.inl hv))) heq
      · exact (ne_of_lt (q29.mpr (Or.inr ⟨hv, hlt⟩))) heq
      · exact (ne_of_gt (q29.mpr (Or.inl hv))) heq
    · rcases lt_trichotomy (max (x j).val (y j).val) (max (x i).val (y i).val) with hv | hv | hv
      · exact (ne_of_lt (q29.mpr (Or.inl hv))) heq
      · exact (ne_of_gt (q29.mpr (Or.inr ⟨hv.symm, hgt⟩))) heq
      · exact (ne_of_gt (q29.mpr (Or.inl hv))) heq
  rcases lt_or_gt_of_ne hi' with hlt | hgt
  · left
    refine ⟨i, hlt, fun j hj => ?_⟩
    have hji : j ≠ i := fun e => lt_asymm (e ▸ hj) hlt
    simpa [w, max_eq_left (show (y j).val ≤ (x j).val from hj.le),
      max_eq_right (show (x i).val ≤ (y i).val from hlt.le)] using hstrict j (ne_of_gt hj) hji
  · right
    refine ⟨i, hgt, fun j hj => ?_⟩
    have hji : j ≠ i := fun e => lt_asymm (e ▸ hj) hgt
    simpa [w, max_eq_right (show (x j).val ≤ (y j).val from hj.le),
      max_eq_left (show (y i).val ≤ (x i).val from hgt.le)] using hstrict j (ne_of_lt hj) hji

instance {n b : ℕ} : LinearOrder (q0 n b) where
  lt := q5
  le x y := x = y ∨ q5 x y
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | hxy
    · exact hyz
    rcases hyz with rfl | hyz
    · exact Or.inr hxy
    exact Or.inr (q76 hxy hyz)
  le_antisymm x y hxy hyx := by
    rcases hxy with h | h
    · exact h
    rcases hyx with h' | h'
    · exact h'.symm
    exact False.elim (q49 h h')
  le_total x y := by
    by_cases h : x = y
    · exact Or.inl (Or.inl h)
    exact (q48 h).imp Or.inr Or.inr
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      refine ⟨Or.inr h, fun hh => ?_⟩
      rcases hh with rfl | hh
      · exact q71 _ h
      exact q49 h hh
    · rintro ⟨h | h, hh⟩
      · exact False.elim (hh (Or.inl h.symm))
      · exact h
  toDecidableLE := fun x y => inferInstanceAs (Decidable (x = y ∨ q5 x y))
  toDecidableEq := instDecidableEqQ0
  toDecidableLT := fun x y => inferInstanceAs (Decidable (q5 x y))

lemma q45 {n b : ℕ} {x y : q0 n b} (hle : ∀ i, x i ≤ y i)
    (hne : x ≠ y) : x < y := by
  rcases q48 hne with h | ⟨i, hi, _⟩
  · exact h
  · exact False.elim (not_lt_of_ge (hle i) hi)

def put {n b : ℕ} (x : q0 n b) (i : Fin n) (a : Fin (b + 1)) : q0 n b :=
  ⟨Function.update x.coord i a⟩

@[simp] lemma q66 {n b : ℕ} (x : q0 n b) (i : Fin n) (a : Fin (b + 1)) :
    put x i a i = a := by simp [put]

@[simp] lemma q1 {n b : ℕ} (x : q0 n b) {i j : Fin n} (h : j ≠ i)
    (a : Fin (b + 1)) : put x i a j = x j := by
  exact Function.update_of_ne h a x.coord

def q12 {n b : ℕ} (i : Fin (n + 1)) (a : Fin (b + 1)) (x : q0 n b) : q0 (n + 1) b :=
  ⟨i.insertNth a x.coord⟩

def q55 {n b : ℕ} (i : Fin (n + 1)) (x : q0 (n + 1) b) : q0 n b :=
  ⟨fun j => x (i.succAbove j)⟩

@[simp] lemma q85 {n b : ℕ} (i : Fin (n + 1)) (a : Fin (b + 1)) (x : q0 n b) :
    q12 i a x i = a :=
  Fin.insertNth_apply_same (α := fun _ => Fin (b + 1)) i a x.coord

@[simp] lemma q38 {n b : ℕ} (i : Fin (n + 1)) (a : Fin (b + 1)) (x : q0 n b)
    (j : Fin n) : q12 i a x (i.succAbove j) = x j :=
  Fin.insertNth_apply_succAbove (α := fun _ => Fin (b + 1)) i a x.coord j

@[simp] lemma q99 {n b : ℕ} (i : Fin (n + 1)) (a : Fin (b + 1)) (x : q0 n b) :
    q55 i (q12 i a x) = x := by
  apply q11
  intro j
  exact q38 i a x j

@[simp] lemma q14 {n b : ℕ} (i : Fin (n + 1)) (x : q0 (n + 1) b) :
    q12 i (x i) (q55 i x) = x := by
  apply q11
  intro j
  by_cases h : j = i
  · subst j
    simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    exact q38 i (x i) (q55 i x) k

lemma q15 {n b : ℕ} (i : Fin (n + 1)) (a : Fin (b + 1)) :
    StrictMono (q12 (b := b) i a) := by
  intro x y h
  obtain ⟨k, hk, hl⟩ := h
  change q5 (q12 i a x) (q12 i a y)
  refine ⟨i.succAbove k, by simpa using hk, ?_⟩
  intro j hj
  have hji : j ≠ i := by
    rintro rfl
    simp at hj
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hji
  have hh := q29.mp (hl l (by simpa using hj))
  simp only [q38]
  exact q29.mpr (hh.imp id (fun ⟨hv, hi⟩ => ⟨hv, Fin.strictMono_succAbove i hi⟩))


def q31 (n b : ℕ) : Fin (Fintype.card (q0 n b)) ≃o q0 n b :=
  Fintype.orderIsoFinOfCardEq _ rfl

def q42 {n b : ℕ} (x : q0 n b) : ℕ := ((q31 n b).symm x).val

lemma q21 {n b : ℕ} : StrictMono (q42 (n := n) (b := b)) :=
  fun _ _ h => (q31 n b).symm.strictMono h

def q2 (n b m : ℕ) : Finset (q0 n b) :=
  univ.filter fun x => q42 x < m

@[simp] lemma q9 {n b m : ℕ} {x : q0 n b} :
    x ∈ q2 n b m ↔ q42 x < m := by simp [q2]

lemma q4 {n b m : ℕ} (hm : m ≤ Fintype.card (q0 n b)) :
    #(q2 n b m) = m := by
  let e := q31 n b
  let f : Fin m ↪ q0 n b := (Fin.castLEEmb hm).trans e.toEquiv.toEmbedding
  have he : q2 n b m = univ.map f := by
    ext x
    simp only [q9, mem_map, mem_univ, true_and]
    constructor
    · intro h
      refine ⟨⟨q42 x, h⟩, ?_⟩
      change e (e.symm x) = x
      exact e.apply_symm_apply x
    · rintro ⟨i, rfl⟩
      simp [f, q42, e]
  rw [he, card_map, card_univ, Fintype.card_fin]

def q13 {α : Type*} [LT α] (A : Finset α) : Prop :=
  ∀ ⦃x y⦄, x < y → y ∈ A → x ∈ A

lemma q16 (n b m : ℕ) : q13 (q2 n b m) := by
  intro x y h hy
  exact q9.mpr ((q21 h).trans (q9.mp hy))

lemma q47 {α : Type*} [LinearOrder α] {A B : Finset α}
    (ha : q13 A) (hb : q13 B) (hc : #A = #B) : A = B := by
  by_contra hn
  have hab : ¬ A ⊆ B := fun h => hn (eq_of_subset_of_card_le h hc.ge)
  have hba : ¬ B ⊆ A := fun h => hn ((eq_of_subset_of_card_le h hc.le).symm)
  obtain ⟨a, ha', ha''⟩ := not_subset.mp hab
  obtain ⟨b, hb', hb''⟩ := not_subset.mp hba
  rcases lt_trichotomy a b with h | rfl | h
  · exact ha'' (hb h hb')
  · exact ha'' hb'
  · exact hb'' (ha h ha')

lemma q19 {α : Type*} [LinearOrder α] (f : α → ℕ) (hf : StrictMono f)
    {A B : Finset α} (hc : #A = #B) (hne : A ≠ B)
    (h : ∀ x ∈ A \ B, ∀ y ∈ B \ A, x < y) :
    (∑ x ∈ A, f x) < ∑ x ∈ B, f x := by
  classical
  have hA := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := A) (s₂ := B))
  have hB := card_sdiff_add_card_eq_card (inter_subset_right (s₁ := A) (s₂ := B))
  have eA : A \ (A ∩ B) = A \ B := by ext x; simp only [mem_sdiff, mem_inter]; tauto
  have eB : B \ (A ∩ B) = B \ A := by ext x; simp only [mem_sdiff, mem_inter]; tauto
  rw [eA] at hA
  rw [eB] at hB
  have he : #(A \ B) = #(B \ A) := by omega
  have hp : (A \ B).Nonempty := by
    by_contra hn
    have hh := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hn)
    exact hne (eq_of_subset_of_card_le hh hc.ge)
  have hq : (B \ A).Nonempty := card_pos.mp (he ▸ card_pos.mpr hp)
  let y := (B \ A).min' hq
  have hy : y ∈ B \ A := min'_mem _ _
  have hu : (∑ x ∈ A \ B, f x) < ∑ _x ∈ A \ B, f y := by
    obtain ⟨x, hx⟩ := hp
    exact sum_lt_sum (fun z hz => (hf (h z hz y hy)).le) ⟨x, hx, hf (h x hx y hy)⟩
  have hv : (∑ _x ∈ B \ A, f y) ≤ ∑ x ∈ B \ A, f x :=
    sum_le_sum fun z hz => hf.monotone (min'_le _ _ hz)
  simp only [sum_const, nsmul_eq_mul] at hu hv
  rw [he] at hu
  have hu' := hu.trans_le hv
  have hsa := sum_sdiff (f := f) (inter_subset_left (s₁ := A) (s₂ := B))
  have hsb := sum_sdiff (f := f) (inter_subset_right (s₁ := A) (s₂ := B))
  rw [eA] at hsa
  rw [eB] at hsb
  omega

lemma q70 {n b : ℕ} (f : q0 n b → ℕ) (hf : StrictMono f)
    (A : Finset (q0 n b)) :
    (∑ x ∈ q2 n b #A, f x) ≤ ∑ x ∈ A, f x := by
  by_cases he : q2 n b #A = A
  · rw [he]
  · apply (q19 f hf (q4 (card_le_univ A)) he ?_).le
    intro x hx y hy
    apply lt_of_not_ge
    intro hh
    exact (mem_sdiff.mp hy).2 (q9.mpr
      ((q21.monotone hh).trans_lt (q9.mp (mem_sdiff.mp hx).1)))

lemma q69 {n b : ℕ} (f : q0 n b → ℕ) (hf : StrictMono f)
    {A : Finset (q0 n b)} (he : q2 n b #A ≠ A) :
    (∑ x ∈ q2 n b #A, f x) < ∑ x ∈ A, f x := by
  apply q19 f hf (q4 (card_le_univ A)) he
  intro x hx y hy
  apply lt_of_not_ge
  intro hh
  exact (mem_sdiff.mp hy).2 (q9.mpr
    ((q21.monotone hh).trans_lt (q9.mp (mem_sdiff.mp hx).1)))

def q59 {n b : ℕ} (i : Fin (n + 1)) (a : Fin (b + 1)) : q0 n b ↪ q0 (n + 1) b :=
  ⟨q12 i a, (q15 i a).injective⟩

def q7 {n b : ℕ} (A : Finset (q0 (n + 1) b)) (i : Fin (n + 1))
    (a : Fin (b + 1)) : Finset (q0 n b) :=
  univ.filter fun x => q12 i a x ∈ A

@[simp] lemma q24 {n b : ℕ} {A : Finset (q0 (n + 1) b)} {i : Fin (n + 1)}
    {a : Fin (b + 1)} {x : q0 n b} : x ∈ q7 A i a ↔ q12 i a x ∈ A := by
  simp [q7]

lemma q79 {n b : ℕ} (A : Finset (q0 (n + 1) b)) (i : Fin (n + 1))
    (a : Fin (b + 1)) : (q7 A i a).map (q59 i a) = A.filter fun x => x i = a := by
  ext x
  simp only [mem_map, q24, mem_filter]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, q85 i a y⟩
  · rintro ⟨hx, hxi⟩
    subst a
    exact ⟨q55 i x, by simpa only [q14] using hx, q14 i x⟩

lemma q51 {n b : ℕ} (A : Finset (q0 (n + 1) b)) (i : Fin (n + 1))
    (w : q0 (n + 1) b → ℕ) :
    (∑ a : Fin (b + 1), ∑ x ∈ q7 A i a, w (q12 i a x)) = ∑ x ∈ A, w x := by
  rw [← sum_fiberwise A (fun x => x i) w]
  apply sum_congr rfl
  intro a _
  rw [← q79 A i a, sum_map]
  rfl

lemma q32 {n b : ℕ} (A : Finset (q0 (n + 1) b)) (i : Fin (n + 1)) :
    (∑ a : Fin (b + 1), #(q7 A i a)) = #A := by
  simpa using q51 A i (fun _ => 1)

def q17 {n b : ℕ} (i : Fin (n + 1)) (S : Fin (b + 1) → Finset (q0 n b)) :
    Finset (q0 (n + 1) b) := univ.filter fun x => q55 i x ∈ S (x i)

@[simp] lemma q10 {n b : ℕ} (i : Fin (n + 1)) (S : Fin (b + 1) → Finset (q0 n b))
    (a : Fin (b + 1)) : q7 (q17 i S) i a = S a := by
  ext x
  simp [q17]

-- Setting one coordinate to zero represents the projection that deletes it.
-- The sum of the projection sizes is the quantity minimized by compression.
def q6 {n b : ℕ} (A : Finset (q0 n b)) (i : Fin n) : Finset (q0 n b) :=
  A.image fun x => put x i 0

def q3 {n b : ℕ} (A : Finset (q0 n b)) : ℕ := ∑ i, #(q6 A i)

lemma q67 {n b : ℕ} (i : Fin (n + 1)) (a : Fin (b + 1)) (x : q0 n b)
    (j : Fin n) (c : Fin (b + 1)) :
    put (q12 i a x) (i.succAbove j) c = q12 i a (put x j c) := by
  apply q11
  intro l
  by_cases h : l = i
  · subst l
    simp [Ne.symm (Fin.succAbove_ne i j)]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    by_cases hkj : k = j
    · subst k
      simp
    · simp [hkj, (Fin.succAbove_right_injective (p := i)).ne hkj]

lemma q91 {n b : ℕ} (A : Finset (q0 (n + 1) b)) (i : Fin (n + 1))
    (a : Fin (b + 1)) (j : Fin n) :
    q7 (q6 A (i.succAbove j)) i a = q6 (q7 A i a) j := by
  ext x
  simp only [q24, q6, mem_image]
  constructor
  · rintro ⟨y, hy, he⟩
    have hya : y i = a := by
      have hh := congrArg (fun z : q0 (n + 1) b => z i) he
      simpa [Ne.symm (Fin.succAbove_ne i j)] using hh
    refine ⟨q55 i y, by rw [← hya, q14]; exact hy, ?_⟩
    have hh : q12 i a (q55 i y) = y := hya ▸ q14 i y
    rw [← hh, q67] at he
    exact (q15 i a).injective he
  · rintro ⟨y, hy, rfl⟩
    exact ⟨q12 i a y, hy, q67 i a y j 0⟩

lemma q25 {n b : ℕ} (A : Finset (q0 (n + 1) b)) (i : Fin (n + 1)) :
    q3 A = #(q6 A i) + ∑ a : Fin (b + 1), q3 (q7 A i a) := by
  unfold q3
  rw [Fin.sum_univ_succAbove _ i]
  congr 1
  simp_rw [← q91, ← q32 (q6 A _) i]
  exact sum_comm

lemma q39 {n b : ℕ} (i : Fin (n + 1)) (a c : Fin (b + 1)) (x : q0 n b) :
    put (q12 i a x) i c = q12 i c x := by
  apply q11
  intro j
  by_cases h : j = i
  · subst j
    simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    simp [Fin.succAbove_ne]

lemma q46 {n b : ℕ} (i : Fin (n + 1))
    (S : Fin (b + 1) → Finset (q0 n b)) :
    q6 (q17 i S) i = (univ.biUnion S).map (q59 i 0) := by
  ext x
  simp only [q6, mem_image, mem_map, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : q55 i y ∈ S (y i) := by simpa [q17] using hy
    refine ⟨q55 i y, ⟨y i, hy'⟩, ?_⟩
    change q12 i 0 (q55 i y) = put y i 0
    rw [← q39 i (y i), q14]
  · rintro ⟨y, ⟨a, ha⟩, rfl⟩
    exact ⟨q12 i a y, by simpa [q17] using ha, q39 i a 0 y⟩

lemma q62 {n b : ℕ} (A : Finset (q0 (n + 1) b)) (i : Fin (n + 1)) :
    q17 i (q7 A i) = A := by
  ext x
  simp [q17]

lemma q73 {n b : ℕ} (A : Finset (q0 (n + 1) b)) (i : Fin (n + 1))
    (a : Fin (b + 1)) : #(q7 A i a) ≤ #(q6 A i) := by
  conv_rhs => rw [← q62 A i, q46, card_map]
  exact card_le_card (subset_biUnion_of_mem _ (mem_univ a))

lemma q27 {n b m : ℕ} (i : Fin (n + 1)) (M : Fin (b + 1) → ℕ)
    (hM : ∀ a, M a ≤ m) :
    #(q6 (q17 i fun a => q2 n b (M a)) i) ≤ m := by
  rw [q46, card_map]
  have hsub : univ.biUnion (fun a => q2 n b (M a)) ⊆ q2 n b (min m (Fintype.card (q0 n b))) := by
    intro x hx
    obtain ⟨a, _, hxa⟩ := mem_biUnion.mp hx
    exact q9.mpr (lt_min ((q9.mp hxa).trans_le (hM a))
      ((q31 n b).symm x).isLt)
  exact (card_le_card hsub).trans (by rw [q4 (min_le_right _ _)]; exact min_le_left _ _)


def q72 {n b : ℕ} (A : Finset (q0 n b)) : Prop :=
  ∀ ⦃x y : q0 n b⦄, x < y → y ∈ A → (∃ i : Fin n, x i = y i) → x ∈ A

lemma q57 {n b : ℕ} {A : Finset (q0 (n + 1) b)}
    (h : ∀ i a, q13 (q7 A i a)) : q72 A := by
  rintro x y hxy hy ⟨i, hi⟩
  have hy' : q55 i y ∈ q7 A i (y i) := by simpa using hy
  have hxy' : q55 i x < q55 i y := by
    apply (q15 i (y i)).lt_iff_lt.mp
    have hx' : q12 i (y i) (q55 i x) = x := hi ▸ q14 i x
    rwa [hx', q14]
  have hx := q24.mp (h i (y i) hxy' hy')
  rwa [← hi, q14] at hx

lemma q37 {n b : ℕ} {A : Finset (q0 (n + 2) b)} (h : q72 A)
    {x : q0 (n + 2) b} (hx : x ∈ A) (i : Fin (n + 2)) {a : Fin (b + 1)}
    (ha : a ≤ x i) : put x i a ∈ A := by
  by_cases he : put x i a = x
  · rwa [he]
  have hle (j : Fin (n + 2)) : put x i a j ≤ x j := by
    by_cases hi : j = i
    · subst j
      simpa using ha
    · simp [q1 x hi a]
  obtain ⟨j, hj⟩ := exists_ne i
  exact h (q45 hle he) hx ⟨j, q1 x hj a⟩

lemma q94 {n b : ℕ} {A : Finset (q0 (n + 2) b)} (h : q72 A)
    {x y : q0 (n + 2) b} (hx : x ∈ A) (hy : y ∉ A) (hlt : y < x) :
    ∃ i, y i < x i ∧
      ∀ j, j ≠ i → x j < y j ∧ key j (y j).val < key i (x i).val := by
  obtain ⟨i, hi, hw⟩ := hlt
  refine ⟨i, hi, fun j hj => ?_⟩
  have hj' : x j < y j := by
    by_contra! hh
    have hp : put x j (y j) ∈ A := q37 h hx j hh
    have ht : q5 y (put x j (y j)) := by
      refine ⟨i, by simpa [q1 x (Ne.symm hj)] using hi, ?_⟩
      intro l hl
      by_cases he : l = j
      · subst l
        simp at hl
      · simpa [q1 x he, q1 x (Ne.symm hj)] using
          hw l (by simpa [q1 x he] using hl)
    exact hy (h ht hp ⟨j, (q66 x j (y j)).symm⟩)
  exact ⟨hj', hw j hj'⟩

lemma q68 {n b : ℕ} (x : q0 n b) (i : Fin n) (a c : Fin (b + 1)) :
    put (put x i a) i c = put x i c := by
  apply q11
  intro j
  by_cases h : j = i
  · subst j
    simp
  · simp [q1, h]

lemma q36 {n b : ℕ} {A : Finset (q0 n b)} {x : q0 n b} {i : Fin n}
    (h : put x i 0 ∈ A) : put x i 0 ∈ q6 A i :=
  mem_image.mpr ⟨put x i 0, h, q68 x i 0 0⟩

lemma q74 {n b : ℕ} (x : q0 n b) (i : Fin n) (h : x i ≠ 0) :
    put x i 0 < x := by
  change q5 (put x i 0) x
  refine ⟨i, by simpa only [q66] using (Fin.pos_iff_ne_zero.mpr h), ?_⟩
  intro j hj
  by_cases hj' : j = i
  · subst j
    simp at hj
  · simp [q1, hj'] at hj

lemma q18 {n b : ℕ} {A B : Finset (q0 n b)} (h : A ⊆ B) (i : Fin n) :
    q6 A i ⊆ q6 B i := image_subset_image h

lemma q52 {n b : ℕ} (A B : Finset (q0 n b)) (i : Fin n) :
    q6 (A ∪ B) i = q6 A i ∪ q6 B i := image_union _ _

lemma q95 {n b : ℕ} {A B : Finset (q0 n b)} (h : A ⊆ B) : q3 A ≤ q3 B :=
  sum_le_sum fun i _ => card_le_card (q18 h i)

lemma q86 {n b : ℕ} {A B : Finset (q0 n b)} (h : A ⊆ B)
    (i : Fin n) (hi : q6 A i ⊂ q6 B i) : q3 A < q3 B :=
  sum_lt_sum (fun j _ => card_le_card (q18 h j))
    ⟨i, mem_univ _, card_lt_card hi⟩

lemma q56 {n b : ℕ} (A S : Finset (q0 n b)) (i : Fin n)
    (hi : #(q6 S i) ≤ 1) (hs : ∀ j, j ≠ i → q6 S j ⊆ q6 A j) :
    q3 (A ∪ S) ≤ q3 A + 1 := by
  unfold q3
  calc
    (∑ j, #(q6 (A ∪ S) j)) ≤ ∑ j : Fin n, (#(q6 A j) + if j = i then 1 else 0) := by
      apply sum_le_sum
      intro j _
      by_cases h : j = i
      · subst j
        simpa [q52] using (card_union_le (q6 A i) (q6 S i)).trans (Nat.add_le_add_left hi _)
      · simp [h, q52, union_eq_left.mpr (hs j h)]
    _ = _ := by simp [sum_add_distrib]

lemma q81 {n b : ℕ} {A T : Finset (q0 n b)} {i : Fin n} {x : q0 n b}
    (hx : x ∈ A) (h : ∀ z ∈ A, put z i 0 = put x i 0 → z ∈ T) :
    q3 (A \ T) < q3 A := by
  apply q86 sdiff_subset i
  refine Finset.ssubset_iff_subset_ne.mpr ⟨q18 sdiff_subset i, fun he => ?_⟩
  have hp : put x i 0 ∈ q6 (A \ T) i := he ▸ mem_image.mpr ⟨x, hx, rfl⟩
  obtain ⟨z, hz, hzx⟩ := mem_image.mp hp
  exact (mem_sdiff.mp hz).2 (h z (mem_sdiff.mp hz).1 hzx)

lemma q20 {n b : ℕ} {x y : q0 n b} {i j : Fin n}
    (h : put x i 0 = put y i 0) (hj : j ≠ i) : x j = y j := by
  simpa [q1, hj] using congrArg (fun z : q0 n b => z j) h

lemma q40 {n b : ℕ} {A : Finset (q0 n b)} {x : q0 n b}
    (hx : ∀ z ∈ A, z ≤ x) (i : Fin n) {z : q0 n b} (hz : z ∈ A)
    (he : put z i 0 = put x i 0) : z i ≤ x i := by
  by_contra! h
  have hlt : q5 x z := ⟨i, h, fun j hj => by
    by_cases hji : j = i
    · subst j
      exact False.elim (lt_asymm h hj)
    · exact False.elim (ne_of_lt hj (q20 he hji))⟩
  exact (not_lt_of_ge (hx z hz)) hlt

lemma q34 {α : Type*} [DecidableEq α] {A S T : Finset α}
    (ht : T ⊆ A) (hs : Disjoint S A) (hc : #S = #T) :
    #((A \ T) ∪ S) = #A := by
  rw [card_union_of_disjoint (hs.symm.mono_left sdiff_subset), hc,
    card_sdiff_add_card_eq_card ht]

lemma q30 {n b : ℕ} {A S T : Finset (q0 n b)}
    (ht : T ⊆ A) (hs : Disjoint S A) (hc : #S = #T) (hp : S.Nonempty)
    (hlt : ∀ s ∈ S, ∀ t ∈ T, s < t) :
    (∑ z ∈ (A \ T) ∪ S, q42 z) < ∑ z ∈ A, q42 z := by
  apply q19 q42 q21 (q34 ht hs hc)
  · obtain ⟨s, hS⟩ := hp
    intro he
    exact disjoint_left.mp hs hS (he ▸ mem_union_right _ hS)
  · intro s hS t hT
    have hs' : s ∈ S := (mem_union.mp (mem_sdiff.mp hS).1).resolve_left
      (fun h => (mem_sdiff.mp hS).2 (mem_sdiff.mp h).1)
    have ht' : t ∈ T := by
      by_contra hn
      exact (mem_sdiff.mp hT).2 (mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hT).1, hn⟩))
    exact hlt _ hs' _ ht'

def q84 {n b : ℕ} (x : q0 n b) (i : Fin n) (t : Fin (b + 1)) :
    Finset (q0 n b) := (Iic t).image fun r => put x i r

@[simp] lemma q23 {n b : ℕ} {x y : q0 n b} {i : Fin n} {t : Fin (b + 1)} :
    y ∈ q84 x i t ↔ ∃ r ≤ t, put x i r = y := by simp [q84]

lemma q96 {n b : ℕ} (x : q0 n b) (i : Fin n) (t : Fin (b + 1)) :
    #(q84 x i t) = t.val + 1 := by
  rw [q84, card_image_of_injective]
  · exact Fin.card_Iic t
  · intro a c h
    simpa using congrArg (fun z : q0 n b => z i) h

lemma q83 {n b : ℕ} (x : q0 n b) (i : Fin n) (t : Fin (b + 1)) :
    #(q6 (q84 x i t) i) ≤ 1 := by
  calc
    #(q6 (q84 x i t) i) ≤ #({put x i 0} : Finset _) := by
      apply card_le_card
      intro p hp
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
      obtain ⟨r, _, rfl⟩ := q23.mp hz
      simp [q68]
    _ = 1 := card_singleton _

-- A set whose slices are q2 can still have inversions. A single point
-- exchange repairs one unless it would add a projection without removing one.
-- In that case move a whole q84, trading one projection for another.
lemma q60 {n b : ℕ} {A : Finset (q0 (n + 2) b)}
    (h : q72 A) (hn : ¬ q13 A) :
    ∃ B : Finset (q0 (n + 2) b), #B = #A ∧ q3 B ≤ q3 A ∧
      (∑ z ∈ B, q42 z) < ∑ z ∈ A, q42 z := by
  classical
  obtain ⟨y₀, x₀, hlt₀, hx₀, hy₀⟩ : ∃ y x, y < x ∧ x ∈ A ∧ y ∉ A := by
    unfold q13 at hn
    push Not at hn
    exact hn
  let x := A.max' ⟨x₀, hx₀⟩
  let y := Aᶜ.min' ⟨y₀, mem_compl.mpr hy₀⟩
  have hx : x ∈ A := max'_mem _ _
  have hy : y ∉ A := mem_compl.mp (min'_mem _ _)
  have hmax : ∀ z ∈ A, z ≤ x := fun z hz => le_max' _ _ hz
  have hmin {z : q0 (n + 2) b} (hz : z < y) : z ∈ A := by
    by_contra hn'
    exact not_lt_of_ge (min'_le _ _ (mem_compl.mpr hn')) hz
  have hlt : y < x := (min'_le _ _ (mem_compl.mpr hy₀)).trans_lt (hlt₀.trans_le (hmax _ hx₀))
  obtain ⟨i, hi, hw⟩ := q94 h hx hy hlt
  have hypos (j) (hj : j ≠ i) : y j ≠ 0 := by
    exact ne_of_gt (bot_le.trans_lt (hw j hj).1)
  have singleton_candidate :
      q3 ((A \ {x}) ∪ {y}) ≤ q3 A →
      ∃ B : Finset (q0 (n + 2) b), #B = #A ∧ q3 B ≤ q3 A ∧
        (∑ z ∈ B, q42 z) < ∑ z ∈ A, q42 z := by
    intro hc
    have ht : ({x} : Finset _) ⊆ A := singleton_subset_iff.mpr hx
    have hs : Disjoint ({y} : Finset _) A := disjoint_singleton_left.mpr hy
    have he : #({y} : Finset _) = #({x} : Finset _) := by simp
    exact ⟨_, q34 ht hs he, hc, q30 ht hs he (singleton_nonempty _) (by simpa using hlt)⟩
  have hproj (j) (hj : y j ≠ 0) :
      q6 ({y} : Finset _) j ⊆ q6 (A \ {x}) j := by
    have he := q74 y j hj
    have hm : put y j 0 ∈ A \ {x} :=
      mem_sdiff.mpr ⟨hmin he, by simpa using (he.trans hlt).ne⟩
    simpa [q6] using (singleton_subset_iff.mpr (q36 hm) :
      ({put y j 0} : Finset _) ⊆ q6 (A \ {x}) j)
  by_cases hyi : y i = 0
  · by_cases hxz : ∃ j, x j = 0
    · obtain ⟨j, hj⟩ := hxz
      apply singleton_candidate
      have hcost := q56 (A \ {x}) {y} i (by simp [q6])
        (fun l hl => hproj l (hypos l hl))
      have hloss : q3 (A \ {x}) < q3 A := by
        apply q81 hx (i := j)
        intro z hz hz'
        have hcoord := q40 hmax j hz hz'
        have hsame : z = x := by
          apply q11
          intro l
          by_cases he : l = j
          · subst l
            rw [hj] at hcoord ⊢
            exact le_antisymm hcoord bot_le
          · exact q20 hz' he
        simp [hsame]
      exact hcost.trans (Nat.succ_le_of_lt hloss)
    · obtain ⟨j, hj⟩ := exists_ne i
      let T := q84 x j (x j)
      let S := q84 y i (x j)
      have hsmall : x j < x i := by
        have hh := q29.mp (hw j hj).2
        have hh' := (hw j hj).1
        exact hh'.trans_le (hh.elim (fun h' => h'.le) (fun h' => h'.1.le))
      have ht : T ⊆ A := by
        intro t ht
        obtain ⟨q, hq, rfl⟩ := q23.mp ht
        exact q37 h hx j hq
      have hs : Disjoint S A := by
        apply disjoint_left.mpr
        intro s hs' hsA
        obtain ⟨r, hr, rfl⟩ := q23.mp hs'
        have hh := q37 h hsA i (a := 0) (by exact bot_le)
        apply hy
        have he : put y i 0 = y := by
          apply q11
          intro l
          by_cases hl : l = i
          · subst l; simp [hyi]
          · simp [q1, hl]
        simpa only [q68, he] using hh
      have hc : #S = #T := by simp [S, T, q96]
      have hp : S.Nonempty := ⟨put y i 0, q23.mpr ⟨0, bot_le, rfl⟩⟩
      have hcross : ∀ s ∈ S, ∀ t ∈ T, s < t := by
        intro s hs' t ht'
        obtain ⟨r, hr, rfl⟩ := q23.mp hs'
        obtain ⟨q, hq, rfl⟩ := q23.mp ht'
        change q5 (put y i r) (put x j q)
        refine ⟨i, by simpa [q1, Ne.symm hj] using hr.trans_lt hsmall, ?_⟩
        intro l hl
        by_cases hli : l = i
        · subst l
          exact False.elim (lt_asymm (hr.trans_lt hsmall) (by simpa [q1, Ne.symm hj] using hl))
        · simpa [q1, hli, Ne.symm hj] using (hw l hli).2
      have hloss : q3 (A \ T) < q3 A := by
        apply q81 hx (i := j)
        intro z hz hz'
        refine q23.mpr ⟨z j, q40 hmax j hz hz', ?_⟩
        apply q11
        intro l
        by_cases he : l = j
        · subst l
          simp
        · simp [q1, he, q20 hz' he]
      have hsub (l) (hl : l ≠ i) : q6 S l ⊆ q6 (A \ T) l := by
        intro p hp'
        obtain ⟨s, hs', rfl⟩ := mem_image.mp hp'
        obtain ⟨r, hr, rfl⟩ := q23.mp hs'
        apply q36
        have hlt' : q5 (put (put y i r) l 0) (put x l 0) := by
          refine ⟨i, by simpa [q1, Ne.symm hl] using hr.trans_lt hsmall, ?_⟩
          intro a ha
          by_cases hai : a = i
          · subst a
            exact False.elim (lt_asymm (hr.trans_lt hsmall) (by simpa [q1, Ne.symm hl] using ha))
          by_cases hal : a = l
          · subst a
            simp at ha
          · simpa [q1, hai, hal, Ne.symm hl] using (hw a hai).2
        have hA : put (put y i r) l 0 ∈ A :=
          h hlt' (q37 h hx l bot_le) ⟨l, by simp⟩
        refine mem_sdiff.mpr ⟨hA, fun hT => ?_⟩
        obtain ⟨q, _, hq⟩ := q23.mp hT
        have he := congrArg (fun p : q0 (n + 2) b => p i) hq
        exact (hr.trans_lt hsmall).ne (by simpa [q1, Ne.symm hl, Ne.symm hj] using he.symm)
      have hcost := q56 (A \ T) S i (q83 y i (x j)) hsub
      exact ⟨_, q34 ht hs hc, hcost.trans (Nat.succ_le_of_lt hloss),
        q30 ht hs hc hp hcross⟩
  · apply singleton_candidate
    have he : q3 ((A \ {x}) ∪ {y}) ≤ q3 (A \ {x}) := by
      apply sum_le_sum
      intro j _
      have hj : y j ≠ 0 := by
        by_cases hj : j = i
        · simpa [hj] using hyi
        · exact hypos j hj
      rw [q52, union_eq_left.mpr (hproj j hj)]
    exact he.trans (q95 sdiff_subset)


lemma q54 (n b : ℕ) : q3 (∅ : Finset (q0 n b)) = 0 := by
  simp [q3, q6]

lemma q87 {b : ℕ} {A : Finset (q0 1 b)} (h : A.Nonempty) : q3 A = 1 := by
  obtain ⟨x, hx⟩ := h
  unfold q3
  rw [Fin.sum_univ_one]
  have he : q6 A 0 = {put x 0 0} := by
    ext z
    simp only [q6, mem_image, mem_singleton]
    constructor
    · rintro ⟨y, hy, rfl⟩
      apply q11
      intro i
      have : i = 0 := Subsingleton.elim _ _
      subst i
      simp
    · rintro rfl
      exact ⟨x, hx, rfl⟩
  simp [he]

-- Among sets with no larger q3, minimize the sum of the ranks. Compression
-- makes every q7 q2, and the exchange argument makes the whole set q2.
lemma q61 (n b : ℕ) (A : Finset (q0 n b)) :
    q3 (q2 n b #A) ≤ q3 A := by
  induction n with
  | zero => simp [q3]
  | succ n ih =>
    cases n with
    | zero =>
      by_cases he : A.Nonempty
      · have h' : (q2 1 b #A).Nonempty := card_pos.mp (by
          rw [q4 (card_le_univ A)]; exact card_pos.mpr he)
        rw [q87 he, q87 h']
      · rw [not_nonempty_iff_eq_empty.mp he]
        simp [q2, q54]
    | succ n =>
      let candidates := (univ : Finset (Finset (q0 (n + 2) b))).filter
        fun B => #B = #A ∧ q3 B ≤ q3 A
      have hA : A ∈ candidates := by simp [candidates]
      obtain ⟨B, hB, hBmin⟩ := exists_min_image candidates (fun B => ∑ x ∈ B, q42 x) ⟨A, hA⟩
      have hB' : #B = #A ∧ q3 B ≤ q3 A := by simpa [candidates] using hB
      have hstable : q72 B := by
        apply q57
        intro i a
        by_contra hnot
        let C := q17 i fun t => q2 (n + 1) b #(q7 B i t)
        have hcard : #C = #B := by
          rw [← q32 C i, ← q32 B i]
          apply sum_congr rfl
          intro t _
          rw [q10, q4 (card_le_univ _)]
        have hcost : q3 C ≤ q3 B := by
          rw [q25 C i, q25 B i]
          apply Nat.add_le_add
          · exact q27 i _ (q73 B i)
          · apply sum_le_sum
            intro t _
            rw [q10]
            exact ih (q7 B i t)
        have hC : C ∈ candidates := by
          simp [candidates, hcard, hB'.1, hcost.trans hB'.2]
        have hlt : (∑ x ∈ C, q42 x) < ∑ x ∈ B, q42 x := by
          rw [← q51 C i q42, ← q51 B i q42]
          apply sum_lt_sum
          · intro t _
            rw [q10]
            exact q70 _ (q21.comp (q15 i t)) _
          · refine ⟨a, mem_univ _, ?_⟩
            rw [q10]
            apply q69 _ (q21.comp (q15 i a))
            intro he
            exact hnot (he ▸ q16 _ _ _)
        exact (not_lt_of_ge (hBmin C hC)) hlt
      have hinit : q13 B := by
        by_contra hnot
        obtain ⟨C, hcard, hcost, hlt⟩ := q60 hstable hnot
        have hC : C ∈ candidates := by simp [candidates, hcard, hB'.1, hcost.trans hB'.2]
        exact (not_lt_of_ge (hBmin C hC)) hlt
      have he : q2 (n + 2) b #A = B :=
        q47 (q16 _ _ _) hinit ((q4 (card_le_univ A)).trans hB'.1.symm)
      rw [he]
      exact hB'.2

lemma q22 {α : Type*} [LinearOrder α] {A B : Finset α}
    (ha : q13 A) (hb : q13 B) (hc : #A ≤ #B) : A ⊆ B := by
  intro x hx
  by_contra hn
  have hba : B ⊆ A := by
    intro y hy
    apply ha _ hx
    rcases lt_trichotomy y x with h | rfl | h
    · exact h
    · exact False.elim (hn hy)
    · exact False.elim (hn (hb h hy))
  exact hn (eq_of_subset_of_card_le hba hc ▸ hx)

def q53 (n b : ℕ) : (Fin n → Fin (b + 1)) ≃ q0 n b where
  toFun := q0.mk
  invFun := q0.coord
  left_inv _ := rfl
  right_inv x := by cases x; rfl

lemma q92 (n b : ℕ) : Fintype.card (q0 n b) = (b + 1) ^ n := by
  rw [← Fintype.card_congr (q53 n b), Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

def box {n b : ℕ} (c : Fin n → ℕ) : Finset (q0 n b) :=
  univ.filter fun x => ∀ i, (x i).val < c i

@[simp] lemma q28 {n b : ℕ} {c : Fin n → ℕ} {x : q0 n b} :
    x ∈ box c ↔ ∀ i, (x i).val < c i := by simp [box]

def q44 (b c : ℕ) : Finset (Fin (b + 1)) := univ.filter fun x => x.val < c

lemma q78 (b c : ℕ) (h : c ≤ b + 1) : #(q44 b c) = c := by
  have he : q44 b c = (univ : Finset (Fin c)).map (Fin.castLEEmb h) := by
    ext x
    simp only [q44, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hx
      exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  simp [he]

lemma q88 {n b : ℕ} (c : Fin n → ℕ) (h : ∀ i, c i ≤ b + 1) :
    #(box (b := b) c) = ∏ i, c i := by
  have he : box (b := b) c =
      (Fintype.piFinset fun i => q44 b (c i)).map (q53 n b).toEmbedding := by
    ext x
    simp only [q28, mem_map, Fintype.mem_piFinset, q44, mem_filter, mem_univ, true_and]
    constructor
    · intro hx
      exact ⟨x.coord, hx, (q53 n b).right_inv x⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  rw [he, card_map, Fintype.card_piFinset]
  simp_rw [q78 b _ (h _)]

lemma q98 {n b : ℕ} (c : Fin n → ℕ) (hc : ∀ i, 0 < c i) (i : Fin n) :
    q6 (box (b := b) c) i = box (Function.update c i 1) := by
  ext x
  simp only [q6, mem_image, q28]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    by_cases hj : j = i
    · subst j
      simp
    · simp [q1, hj, hy j]
  · intro hx
    have hxi : x i = 0 := Fin.ext (by simpa using hx i)
    have he : put x i 0 = x := by
      apply q11
      intro j
      by_cases hj : j = i
      · subst j
        simp [hxi]
      · simp [q1, hj]
    refine ⟨x, fun j => ?_, he⟩
    by_cases hj : j = i
    · subst j
      simpa [hxi] using hc i
    · simpa [hj] using hx j

def q8 (n K j : ℕ) (i : Fin n) : ℕ := if i.val < j then K + 1 else K

lemma q35 {n b K j : ℕ} : q13 (box (b := b) (q8 n K j)) := by
  intro x y hxy hy
  by_contra hx
  obtain ⟨i, hi⟩ : ∃ i, q8 n K j i ≤ (x i).val := by
    have h' := mt q28.mpr hx
    push Not at h'
    exact h'
  have hy' := q28.mp hy
  obtain ⟨l, hl, hl'⟩ := hxy
  have hki : key l (y l).val < key i (x i).val := by
    apply q29.mpr
    have hyl := hy' l
    by_cases hii : i.val < j <;> by_cases hll : l.val < j <;>
      simp only [q8, hii, hll, if_true, if_false] at hi hyl <;>
      change _ ∨ _ ∧ l.val < i.val <;> omega
  exact lt_asymm hki (hl' i ((hy' i).trans_le hi))

lemma q90 {n K j : ℕ} (i : Fin n) (hi : i.val = j) :
    q8 n K (j + 1) = Function.update (q8 n K j) i (K + 1) := by
  funext l
  by_cases hl : l = i
  · subst l
    simp [q8, hi]
  · rw [Function.update_of_ne hl]
    have he : l.val ≠ j := fun h => hl (Fin.ext (h.trans hi.symm))
    have hlt : l.val < j + 1 ↔ l.val < j := by omega
    simp only [q8, hlt]

lemma q26 {n j : ℕ} (hj : j ≤ n) :
    #((univ : Finset (Fin n)).filter fun i => i.val < j) = j := by
  have he : (univ : Finset (Fin n)).filter (fun i => i.val < j) =
      (univ : Finset (Fin j)).map (Fin.castLEEmb hj) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro h
      exact ⟨⟨i.val, h⟩, Fin.ext rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.isLt
  simp [he]

lemma q65 {n K j : ℕ} (hj : j ≤ n) :
    (∏ i, q8 n K j i) = K ^ (n - j) * (K + 1) ^ j := by
  have hc : #((univ : Finset (Fin n)).filter fun i => ¬ i.val < j) = n - j := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => i.val < j)
    rw [q26 hj, card_univ, Fintype.card_fin] at h
    omega
  unfold q8
  rw [prod_ite]
  simp only [prod_const, q26 hj, hc, mul_comm]

lemma q50 {n b K j : ℕ} (hK : K ≤ b) (hj : j ≤ n) :
    #(box (b := b) (q8 n K j)) = K ^ (n - j) * (K + 1) ^ j := by
  rw [q88, q65 hj]
  intro i
  unfold q8
  split <;> omega


lemma q75 {n b : ℕ} (c : Fin (n + 1) → ℕ) (hc : ∀ i, 0 < c i)
    (hb : ∀ i, c i ≤ b + 1) (i : Fin (n + 1)) :
    c i * #(q6 (box (b := b) c) i) = ∏ j, c j := by
  rw [q98 c hc, q88]
  · rw [Fin.prod_univ_succAbove c i, Fin.prod_univ_succAbove (Function.update c i 1) i]
    simp [Function.update_of_ne, Fin.succAbove_ne]
  · intro j
    by_cases h : j = i
    · subst j
      simp
    · simpa [h] using hb j

lemma q80 {n K j : ℕ} (hK : 0 < K) (i : Fin n) : 0 < q8 n K j i := by
  unfold q8
  split <;> omega

lemma q97 {n K j b : ℕ} (hK : K ≤ b) (i : Fin n) : q8 n K j i ≤ b + 1 := by
  unfold q8
  split <;> omega

lemma q77 {n b K j : ℕ} (hK : 0 < K) (hb : K ≤ b) (hj : j ≤ n) :
    q3 (box (b := b) (q8 (n + 1) K j)) = deriv (n + 1) K j := by
  let d := n + 1
  have hlow : d - j - 1 + 1 = d - j := by dsimp [d]; omega
  have hproj (i : Fin d) :
      #(q6 (box (b := b) (q8 d K j)) i) =
        if i.val < j then K ^ (d - j) * (K + 1) ^ (j - 1)
        else K ^ (d - j - 1) * (K + 1) ^ j := by
    have he := q75 (q8 d K j) (q80 hK) (q97 hb) i
    rw [q65 (show j ≤ d by dsimp [d]; omega)] at he
    by_cases hi : i.val < j
    · simp only [q8, hi, if_true] at he
      simp only [hi, if_true]
      apply Nat.eq_of_mul_eq_mul_left (show 0 < K + 1 by omega)
      rw [he, ← show j - 1 + 1 = j by omega, pow_succ]
      rw [show j - 1 + 1 - 1 = j - 1 by omega]
      ring
    · simp only [q8, hi, if_false] at he
      simp only [hi, if_false]
      apply Nat.eq_of_mul_eq_mul_left hK
      rw [he, ← hlow, pow_succ]
      rw [show d - j - 1 + 1 - 1 = d - j - 1 by omega]
      ring
  have hic := q26 (n := d) (j := j) (by dsimp [d]; omega)
  have hnc : #((univ : Finset (Fin d)).filter fun i => ¬ i.val < j) = d - j := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin d))) (fun i => i.val < j)
    rw [hic, card_univ, Fintype.card_fin] at h
    omega
  change (∑ i : Fin d, #(q6 (box (b := b) (q8 d K j)) i)) = deriv d K j
  simp_rw [hproj]
  rw [sum_ite]
  simp only [sum_const, Nat.nsmul_eq_mul, hic, hnc]
  unfold OMA.S_mo_232317.deriv
  split
  · rename_i h
    subst j
    simp
  · rename_i h
    have hj' : j - 1 + 1 = j := by omega
    have he : K * d + d - j = K * d + (d - j) := by dsimp [d] at *; omega
    rw [he]
    have hp : (K + 1) ^ j = (K + 1) ^ (j - 1) * (K + 1) := by
      conv_lhs => rw [← hj', pow_succ]
    have hq : K ^ (d - j) = K ^ (d - j - 1) * K := by
      conv_lhs => rw [← hlow, pow_succ]
    rw [hp, hq]
    have hd : d = (d - j) + j := by dsimp [d]; omega
    calc
      _ = (K * ((d - j) + j) + (d - j)) * K ^ (d - j - 1) * (K + 1) ^ (j - 1) := by ring
      _ = _ := by rw [← hd]

lemma q58 {n b : ℕ} {A B : Finset (q0 (n + 1) b)}
    (i : Fin (n + 1)) (a : Fin (b + 1)) (hAB : B ⊆ A)
    (hB : ∀ x ∈ B, x i < a) (hA : ∀ x ∈ A, x i ≠ a → x ∈ B)
    (hproj : ∀ x ∈ A, put x i 0 ∈ B) :
    q3 A = q3 B + q3 (q7 A i a) := by
  have hp : q6 A i = q6 B i := by
    apply Subset.antisymm _ (q18 hAB _)
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact q36 (hproj x hx)
  rw [q25 A i, q25 B i, hp]
  have hzero : q7 B i a = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hh := hB _ (q24.mp hx)
    simp at hh
  have hsame (t : Fin (b + 1)) (ht : t ≠ a) : q7 A i t = q7 B i t := by
    ext x
    simp only [q24]
    exact ⟨fun hx => hA _ hx (by simpa using ht), fun hx => hAB hx⟩
  have he : (∑ t, q3 (q7 A i t)) =
      ∑ t : Fin (b + 1), (q3 (q7 B i t) + if t = a then q3 (q7 A i a) else 0) := by
    apply sum_congr rfl
    intro t _
    by_cases ht : t = a
    · subst t
      simp [hzero, q54]
    · simp [ht, hsame t ht]
  rw [he, sum_add_distrib]
  simp [Nat.add_assoc]

lemma q64 (n : ℕ) : σ n 0 = 0 := by
  cases n <;> simp [σ]

lemma q89 {n b m : ℕ} (hn : 0 < n) (hm : m ≤ b) :
    m ≤ Fintype.card (q0 n b) := by
  rw [q92]
  exact hm.trans ((Nat.le_succ b).trans
    (by simpa using (Nat.pow_le_pow_right (show 0 < b + 1 by omega) (show 1 ≤ n by omega))))

-- The q2 segment consists of a balanced box and one q2 q7 from
-- the next face. Their costs are the derivative term and the recursive term.
lemma q41 (n b m : ℕ) (hm : m ≤ b) :
    q3 (q2 n b m) = σ n m := by
  induction n generalizing m with
  | zero => simp [q3, σ]
  | succ n ih =>
    by_cases hz : m = 0
    · subst m
      simp [q2, q54, q64]
    let d := n + 1
    let K := Nat.findGreatest (fun K => K ^ d ≤ m) m
    let j := Nat.findGreatest (fun j => K ^ (d - j) * (K + 1) ^ j ≤ m) n
    have hK1 : 0 < K := Nat.le_findGreatest (show 1 ≤ m by omega) (by simpa using (show 1 ≤ m by omega))
    have hKm : K ≤ m := Nat.findGreatest_le _
    have hKb := hKm.trans hm
    have hpow : K ^ d ≤ m := by
      apply Nat.findGreatest_spec (P := fun t => t ^ d ≤ m) (m := 1) (n := m) (by omega)
      simpa using (show 1 ≤ m by omega)
    have hnextK : m < (K + 1) ^ d := by
      by_contra! h
      have he : K + 1 ≤ (K + 1) ^ d := by
        simpa using (Nat.pow_le_pow_right (show 0 < K + 1 by omega) (show 1 ≤ d by dsimp [d]; omega))
      have hh : K + 1 ≤ K := Nat.le_findGreatest (he.trans h) h
      omega
    have hj : j ≤ n := Nat.findGreatest_le _
    have hfirst : K ^ (d - j) * (K + 1) ^ j ≤ m := by
      apply Nat.findGreatest_spec (P := fun t => K ^ (d - t) * (K + 1) ^ t ≤ m) (m := 0) (Nat.zero_le n)
      simpa using hpow
    have hnext : m < K ^ (d - (j + 1)) * (K + 1) ^ (j + 1) := by
      by_cases h : j = n
      · have he : d - (j + 1) = 0 := by dsimp [d]; omega
        have hh : j + 1 = d := by dsimp [d]; omega
        rw [he, hh, pow_zero, one_mul]
        exact hnextK
      · by_contra! hh
        have he : j + 1 ≤ j := Nat.le_findGreatest (show j + 1 ≤ n by omega) hh
        omega
    let i : Fin d := ⟨j, by dsimp [d]; omega⟩
    let a : Fin (b + 1) := ⟨K, by omega⟩
    let B := box (b := b) (q8 d K j)
    let C := box (b := b) (q8 d K (j + 1))
    let A := q2 d b m
    have hBcard : #B = K ^ (d - j) * (K + 1) ^ j := q50 hKb (by dsimp [d]; omega)
    have hCcard : #C = K ^ (d - (j + 1)) * (K + 1) ^ (j + 1) :=
      q50 hKb (by dsimp [d]; omega)
    have hAcard : #A = m := q4 (q89 (by dsimp [d]; omega) hm)
    have hBA : B ⊆ A := q22 q35 (q16 _ _ _) (by omega)
    have hAC : A ⊆ C := q22 (q16 _ _ _) q35 (by omega)
    have hBi : ∀ x ∈ B, x i < a := by
      intro x hx
      change (x i).val < K
      simpa [q8, i] using (q28.mp hx i)
    have hCstep : q8 d K (j + 1) = Function.update (q8 d K j) i (K + 1) :=
      q90 i rfl
    have hCother {x : q0 d b} (hx : x ∈ C) (l : Fin d) (hl : l ≠ i) :
        (x l).val < q8 d K j l := by
      simpa [hCstep, hl] using (q28.mp hx l)
    have hCi {x : q0 d b} (hx : x ∈ C) : (x i).val < K + 1 := by
      simpa [hCstep] using (q28.mp hx i)
    have hAB : ∀ x ∈ A, x i ≠ a → x ∈ B := by
      intro x hx hne
      apply q28.mpr
      intro l
      by_cases hl : l = i
      · subst l
        have hv := hCi (hAC hx)
        have he : (x i).val ≠ K := fun he => hne (Fin.ext he)
        change (x i).val < q8 d K j i
        simpa [q8, i] using (show (x i).val < K by omega)
      · exact hCother (hAC hx) l hl
    have hproj : ∀ x ∈ A, put x i 0 ∈ B := by
      intro x hx
      apply q28.mpr
      intro l
      by_cases hl : l = i
      · subst l
        simpa only [q66, Fin.val_zero] using (q80 (n := d) (j := j) hK1 i)
      · simpa [q1, hl] using hCother (hAC hx) l hl
    have hs : #(q7 A i a) = m - K ^ (d - j) * (K + 1) ^ j := by
      have he : (q7 A i a).map (q59 i a) = A \ B := by
        rw [q79]
        ext x
        simp only [mem_filter, mem_sdiff]
        exact ⟨fun ⟨hx, he⟩ => ⟨hx, fun hb' => (hBi x hb').ne he⟩,
          fun ⟨hx, hy⟩ => ⟨hx, by by_contra h; exact hy (hAB x hx h)⟩⟩
      have hh := card_sdiff_add_card_eq_card hBA
      rw [← he, card_map, hBcard, hAcard] at hh
      omega
    have hsl : q13 (q7 A i a) := by
      intro x y hxy hy
      exact q24.mpr (q16 _ _ _ (q15 i a hxy) (q24.mp hy))
    have hse : q7 A i a = q2 n b (m - K ^ (d - j) * (K + 1) ^ j) := by
      apply q47 hsl (q16 _ _ _)
      rw [q4 (by rw [← hs]; exact card_le_univ _), hs]
    change q3 A = σ (n + 1) m
    rw [q58 i a hBA hBi hAB hproj, hse, ih _ (by omega), q77 hK1 hKb hj]
    conv_rhs => rw [σ]
    simp only [if_neg hz]
    rfl


lemma q93 {m : ℕ} (hm : m ≠ 0) : σ 1 m = 1 := by
  simp [σ, hm, OMA.S_mo_232317.deriv]

def q33 {k b : ℕ} (m : Fin k → ℕ) (a : Fin (b + 1)) : ℕ :=
  if ha : a.val < k then m ⟨a.val, ha⟩ else 0

lemma q63 {k b : ℕ} (hk : k ≤ b + 1) (m : Fin k → ℕ)
    (f : ℕ → ℕ) (hf : f 0 = 0) :
    (∑ a : Fin (b + 1), f (q33 m a)) = ∑ i : Fin k, f (m i) := by
  let e := Fin.castLEEmb hk
  have he : (∑ a ∈ (univ : Finset (Fin k)).map e, f (q33 m a)) =
      ∑ a : Fin (b + 1), f (q33 m a) := by
    apply sum_subset (subset_univ _)
    intro a _ ha
    have hna : ¬ a.val < k := by
      intro h
      exact ha (mem_map.mpr ⟨⟨a.val, h⟩, mem_univ _, Fin.ext rfl⟩)
    simp [q33, hna, hf]
  rw [← he, sum_map]
  apply sum_congr rfl
  intro i _
  simp [q33, e]

lemma q82 {k n : ℕ} (m : Fin k → ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hm : ∀ i, 1 ≤ m i) :
    σ n (∑ i, m i) ≤ (∑ i, σ (n - 1) (m i)) + univ.sup m := by
  obtain ⟨i₀⟩ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      have hi : m i₀ ≤ ∑ i, m i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i₀)
      have hp : (∑ i, m i) ≠ 0 := by have := hm i₀; omega
      rw [q93 hp]
      have hsup : m i₀ ≤ univ.sup m := le_sup (mem_univ i₀)
      have := hm i₀
      omega
    | succ n =>
      -- Stack q2 segments of sizes given by the input. Their union in the
      -- deleted coordinate is bounded by the largest segment.
      let t := ∑ i, m i
      let b := t + k
      let i : Fin (n + 2) := 0
      let S (a : Fin (b + 1)) := q2 (n + 1) b (q33 m a)
      let A := q17 i S
      have hkb : k ≤ b + 1 := by dsimp [b]; omega
      have htb : t ≤ b := by dsimp [b]; omega
      have hsup (a : Fin (b + 1)) : q33 m a ≤ univ.sup m := by
        unfold q33
        split
        · exact le_sup (mem_univ _)
        · exact Nat.zero_le _
      have hb (a : Fin (b + 1)) : q33 m a ≤ b := by
        unfold q33
        split
        · exact (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)).trans htb
        · exact Nat.zero_le _
      have hcard : #A = t := by
        rw [← q32 A i]
        simp only [A, q10, S]
        simp_rw [q4 (q89 (n := n + 1) (by omega) (hb _))]
        exact q63 hkb m id rfl
      have hop := q61 (n + 2) b A
      rw [hcard, q41 _ _ _ htb, q25 A i] at hop
      have hp : #(q6 A i) ≤ univ.sup m := q27 i _ hsup
      have hc : (∑ a : Fin (b + 1), q3 (q7 A i a)) = ∑ j, σ (n + 1) (m j) := by
        simp only [A, q10, S]
        simp_rw [q41 _ _ _ (hb _)]
        exact q63 hkb m (σ (n + 1)) (q64 _)
      rw [hc] at hop
      change σ (n + 2) t ≤ (∑ j, σ (n + 1) (m j)) + univ.sup m
      rw [Nat.add_comm (∑ j : Fin k, σ (n + 1) (m j)) (univ.sup m)]
      exact hop.trans (Nat.add_le_add_right hp _)

end Proof_S_mo_232317

theorem OMA.solution : type_of% @OMA.S_mo_232317.main := by
  intro k n m hk hn hm
  exact Proof_S_mo_232317.q82 m hk hn hm
