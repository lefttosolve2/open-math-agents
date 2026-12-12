import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2_H1_R1

/-! Quotient the two independent sides by their incidence on the five remaining
vertices. The opposite-side degree and maximality tests become restrictions on
which subsets can be used. The larger side disappears from the optimization:
its best response is the sum of separate minima, one per occupied subset.

The use of aggregate cuts was inspired by @latte-a's proof of the four-vertex
case (PR 228312). Here the buckets record exact subsets instead of just ranks.
The three finite estimates below concern an empty exterior, a nonempty star
with a four-element row, and nonempty exteriors with rows of size at most three.

The estimates only use multiplicities, without a labelling of either side.
For a finite check, fix one empty row and enumerate the seven remaining p-rows
in order up to permutations preserving a. For each candidate q-row T, count
how many p-rows it misses. That count plus the size of T must reach seven,
and the missed rows together with T and its neighbors must cover all columns.
Every used p-row must in turn be maximal against these candidate q-rows.
Only then do the eight remaining q-rows need to be chosen. Both lower bounds
on w and the sum of the two w values prune partial lists of rows.

For the objective, a useful first choice is to keep one side monochromatic
and optimize the other side separately at each row. Further choices for g
are the indicators of the rows disjoint from a fixed subset of columns.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2_H1_R1_H2_R1
open Finset
open scoped Classical

/-- The independent exterior. -/
def H1 : Prop :=
  ∀ (p q : Finset (Fin 5) → ℕ),
    let a : Fin 5 → Finset (Fin 5) := fun _ => ∅
    let allowed (u v : Finset (Fin 5) → ℕ) (S : Finset (Fin 5)) :=
      0 < u S →
      (∀ x ∈ S, Disjoint S (a x)) ∧
      7 ≤ S.card + (∑ T, if Disjoint S T then v T else 0) ∧
      (∀ x ∉ S, Disjoint S (a x) → ∃ T, 0 < v T ∧ Disjoint S T ∧ x ∈ T)
    let w (u : Finset (Fin 5) → ℕ) := ∑ S, u S * S.card
    let occ (u : Finset (Fin 5) → ℕ) (x : Fin 5) := ∑ S, if x ∈ S then u S else 0
    let inside := ∑ x, (a x).card
    (∑ S, p S) = 8 → (∑ S, q S) = 9 → 0 < p ∅ → 0 < q ∅ →
    (∀ S, allowed p q S) → (∀ S, allowed q p S) →
    (∀ x, 7 ≤ (a x).card + occ p x + occ q x) →
    34 ≤ w p + w q → 34 ≤ inside + 2 * w p → 34 ≤ inside + 2 * w q →
    ∃ (f : Fin 5 → Bool) (g : Finset (Fin 5) → Bool),
      let hit (S : Finset (Fin 5)) (b : Bool) := ∑ x ∈ S, if b = f x then 1 else 0
      let loss (T : Finset (Fin 5)) (b : Bool) :=
        hit T b + (∑ S, if Disjoint T S ∧ b = g S then p S else 0)
      (∑ x, hit (a x) (f x)) + 2 * ((∑ S, p S * hit S (g S)) +
        (∑ T, q T * min (loss T true) (loss T false))) < 34

/-- One column covers all exterior edges. Its complement is an occupied row. -/
def H2 : Prop :=
  ∀ (a : Fin 5 → Finset (Fin 5)) (p q : Finset (Fin 5) → ℕ),
    (∀ x, x ∉ a x) → (∀ x y, y ∈ a x ↔ x ∈ a y) →
    (∃ b : Fin 5 → Bool, ∀ x, ∀ y ∈ a x, b x ≠ b y) →
    (∃ x y, y ∈ a x) →
    (∃ z, (∀ x, ∀ y ∈ a x, x = z ∨ y = z) ∧ 0 < p ({z}ᶜ) + q ({z}ᶜ)) →
    let allowed (u v : Finset (Fin 5) → ℕ) (S : Finset (Fin 5)) :=
      0 < u S →
      (∀ x ∈ S, Disjoint S (a x)) ∧
      7 ≤ S.card + (∑ T, if Disjoint S T then v T else 0) ∧
      (∀ x ∉ S, Disjoint S (a x) → ∃ T, 0 < v T ∧ Disjoint S T ∧ x ∈ T)
    let w (u : Finset (Fin 5) → ℕ) := ∑ S, u S * S.card
    let occ (u : Finset (Fin 5) → ℕ) (x : Fin 5) := ∑ S, if x ∈ S then u S else 0
    let inside := ∑ x, (a x).card
    (∑ S, p S) = 8 → (∑ S, q S) = 9 → 0 < p ∅ → 0 < q ∅ →
    (∀ S, allowed p q S) → (∀ S, allowed q p S) →
    (∀ x, 7 ≤ (a x).card + occ p x + occ q x) →
    34 ≤ w p + w q → 34 ≤ inside + 2 * w p → 34 ≤ inside + 2 * w q →
    ∃ (f : Fin 5 → Bool) (g : Finset (Fin 5) → Bool),
      let hit (S : Finset (Fin 5)) (b : Bool) := ∑ x ∈ S, if b = f x then 1 else 0
      let loss (T : Finset (Fin 5)) (b : Bool) :=
        hit T b + (∑ S, if Disjoint T S ∧ b = g S then p S else 0)
      (∑ x, hit (a x) (f x)) + 2 * ((∑ S, p S * hit S (g S)) +
        (∑ T, q T * min (loss T true) (loss T false))) < 34

/-- The nonempty case with only the 26 subsets of rank at most three available. -/
def H3 : Prop :=
  ∀ (a : Fin 5 → Finset (Fin 5)) (p q : Finset (Fin 5) → ℕ),
    (∀ x, x ∉ a x) → (∀ x y, y ∈ a x ↔ x ∈ a y) →
    (∃ b : Fin 5 → Bool, ∀ x, ∀ y ∈ a x, b x ≠ b y) →
    (∃ x y, y ∈ a x) →
    (∀ S, 0 < p S + q S → S.card ≤ 3) →
    let allowed (u v : Finset (Fin 5) → ℕ) (S : Finset (Fin 5)) :=
      0 < u S →
      (∀ x ∈ S, Disjoint S (a x)) ∧
      7 ≤ S.card + (∑ T, if Disjoint S T then v T else 0) ∧
      (∀ x ∉ S, Disjoint S (a x) → ∃ T, 0 < v T ∧ Disjoint S T ∧ x ∈ T)
    let w (u : Finset (Fin 5) → ℕ) := ∑ S, u S * S.card
    let occ (u : Finset (Fin 5) → ℕ) (x : Fin 5) := ∑ S, if x ∈ S then u S else 0
    let inside := ∑ x, (a x).card
    (∑ S, p S) = 8 → (∑ S, q S) = 9 → 0 < p ∅ → 0 < q ∅ →
    (∀ S, allowed p q S) → (∀ S, allowed q p S) →
    (∀ x, 7 ≤ (a x).card + occ p x + occ q x) →
    34 ≤ w p + w q → 34 ≤ inside + 2 * w p → 34 ≤ inside + 2 * w q →
    ∃ (f : Fin 5 → Bool) (g : Finset (Fin 5) → Bool),
      let hit (S : Finset (Fin 5)) (b : Bool) := ∑ x ∈ S, if b = f x then 1 else 0
      let loss (T : Finset (Fin 5)) (b : Bool) :=
        hit T b + (∑ S, if Disjoint T S ∧ b = g S then p S else 0)
      (∑ x, hit (a x) (f x)) + 2 * ((∑ S, p S * hit S (g S)) +
        (∑ T, q T * min (loss T true) (loss T false))) < 34

lemma bucket_sum (U : Finset (Fin 22)) (m : Fin 22 → Finset (Fin 5))
    (p : Finset (Fin 5) → ℕ) (hp : ∀ S, p S = (U.filter fun i => m i = S).card)
    (F : Finset (Fin 5) → ℕ) :
    (∑ i ∈ U, F (m i)) = ∑ S, p S * F S := by
  rw [← sum_fiberwise U m (fun i => F (m i))]
  refine sum_congr rfl fun S _ => ?_
  calc
    _ = ∑ _i ∈ U.filter (fun i => m i = S), F S := by
      exact sum_congr rfl fun i hi => congrArg F (mem_filter.mp hi).2
    _ = _ := by rw [hp, sum_const, smul_eq_mul]

lemma bucket_if (U : Finset (Fin 22)) (m : Fin 22 → Finset (Fin 5))
    (p : Finset (Fin 5) → ℕ) (hp : ∀ S, p S = (U.filter fun i => m i = S).card)
    (B : Finset (Fin 5) → Prop) [DecidablePred B] :
    (∑ i ∈ U, if B (m i) then 1 else 0) = ∑ S, if B S then p S else 0 := by
  rw [bucket_sum U m p hp (fun S => if B S then 1 else 0)]
  exact sum_congr rfl fun S _ => by by_cases h : B S <;> simp [h]

lemma bucket_mem {U : Finset (Fin 22)} {m : Fin 22 → Finset (Fin 5)}
    {p : Finset (Fin 5) → ℕ} (hp : ∀ S, p S = (U.filter fun i => m i = S).card)
    (S : Finset (Fin 5)) : 0 < p S ↔ ∃ i ∈ U, m i = S := by
  simp only [hp, card_pos, Finset.Nonempty, mem_filter]

lemma partition_sum (P Q : Finset (Fin 22)) (E : Fin 5 → Fin 22)
    (hD : Disjoint P Q) (hE : Function.Injective E) (hX : univ.image E = (P ∪ Q)ᶜ)
    (f : Fin 22 → ℕ) : (∑ i, f i) = (∑ i ∈ P, f i) + (∑ i ∈ Q, f i) + ∑ x, f (E x) := by
  rw [← sum_add_sum_compl (P ∪ Q) f, sum_union hD, ← hX, sum_image hE.injOn]

lemma neighbor_count (V : Finset (Fin 22)) (E : Fin 5 → Fin 22)
    (m : Fin 22 → Finset (Fin 5)) (A : Fin 22 → Fin 22 → Prop) [DecidableRel A]
    (p : Finset (Fin 5) → ℕ) (hp : ∀ S, p S = (V.filter fun i => m i = S).card)
    (i : Fin 22) (h : ∀ j ∈ V, A i j ↔ Disjoint (m i) (m j))
    (hX : ∀ x, A i (E x) ↔ x ∈ m i) :
    (∑ j ∈ V, if A i j then 1 else 0) + (∑ x, if A i (E x) then 1 else 0) =
      (m i).card + ∑ S, if Disjoint (m i) S then p S else 0 := by
  rw [add_comm, ← bucket_if V m p hp (Disjoint (m i)), card_eq_sum_ones]
  congr 1
  · simp only [hX, ← card_filter, filter_mem_eq_inter, univ_inter, ← card_eq_sum_ones]
  · exact sum_congr rfl fun j hj => by simp only [h j hj]

lemma cut_blocks (P Q : Finset (Fin 22)) (E : Fin 5 → Fin 22)
    (hD : Disjoint P Q) (hE : Function.Injective E) (hX : univ.image E = (P ∪ Q)ᶜ)
    (B : Fin 22 → Fin 22 → ℕ) (sym : ∀ i j, B i j = B j i)
    (hP : ∀ i ∈ P, ∀ j ∈ P, B i j = 0) (hQ : ∀ i ∈ Q, ∀ j ∈ Q, B i j = 0) :
    (∑ i, ∑ j, B i j) = (∑ x, ∑ y, B (E x) (E y)) +
      2 * ((∑ i ∈ P, ∑ x, B i (E x)) +
        ∑ i ∈ Q, ((∑ x, B i (E x)) + ∑ j ∈ P, B i j)) := by
  have hp : (∑ i ∈ P, ∑ j ∈ P, B i j) = 0 := sum_eq_zero fun i hi => sum_eq_zero (hP i hi)
  have hq : (∑ i ∈ Q, ∑ j ∈ Q, B i j) = 0 := sum_eq_zero fun i hi => sum_eq_zero (hQ i hi)
  have h1 : (∑ i ∈ P, ∑ j ∈ Q, B i j) = ∑ j ∈ Q, ∑ i ∈ P, B j i := by
    rw [sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => sym _ _
  have h2 (S : Finset (Fin 22)) : (∑ x, ∑ i ∈ S, B (E x) i) = ∑ i ∈ S, ∑ x, B i (E x) := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => sym _ _
  have hs := partition_sum P Q E hD hE hX
  rw [hs (fun i => ∑ j, B i j)]
  have hh (i) := hs (B i)
  simp only [hh, sum_add_distrib]
  rw [hp, hq, h1, h2, h2]
  omega

lemma transfer_lower
    (P Q : Finset (Fin 22)) (E : Fin 5 → Fin 22)
    (hD : Disjoint P Q) (hE : Function.Injective E) (hX : univ.image E = (P ∪ Q)ᶜ)
    (A : Fin 22 → Fin 22 → Prop) [DecidableRel A]
    (sym : ∀ i j, A i j ↔ A j i) (m : Fin 22 → Finset (Fin 5))
    (ext : ∀ i x, A i (E x) ↔ x ∈ m i)
    (p q : Finset (Fin 5) → ℕ)
    (hp : ∀ S, p S = (P.filter fun i => m i = S).card)
    (hq : ∀ S, q S = (Q.filter fun i => m i = S).card)
    (hP : ∀ i ∈ P, ∀ j ∈ P, ¬ A i j) (hQ : ∀ i ∈ Q, ∀ j ∈ Q, ¬ A i j)
    (cross : ∀ i ∈ Q, ∀ j ∈ P, A i j ↔ Disjoint (m i) (m j))
    (hbad : ∀ c : Fin 22 → Bool, 34 ≤ (∑ i, ∑ j, if A i j ∧ c i = c j then 1 else 0))
    (f : Fin 5 → Bool) (g h : Finset (Fin 5) → Bool) :
    let hit (S : Finset (Fin 5)) (b : Bool) := ∑ x ∈ S, if b = f x then 1 else 0
    let loss (T : Finset (Fin 5)) (b : Bool) :=
      hit T b + (∑ S, if Disjoint T S ∧ b = g S then p S else 0)
    34 ≤ (∑ x, hit (m (E x)) (f x)) + 2 * ((∑ S, p S * hit S (g S)) +
      (∑ T, q T * loss T (h T))) := by
  intro hit loss
  let c (i : Fin 22) := if i ∈ P then g (m i) else if i ∈ Q then h (m i) else f (Function.invFun E i)
  have cp (i) (hi : i ∈ P) : c i = g (m i) := by simp [c, hi]
  have cq (i) (hi : i ∈ Q) : c i = h (m i) := by
    simp [c, hi, disjoint_left.mp hD.symm hi]
  have ce (x) : c (E x) = f x := by
    have he : E x ∈ (P ∪ Q)ᶜ := by rw [← hX]; exact mem_image_of_mem E (mem_univ x)
    simp only [mem_compl, mem_union, not_or] at he
    simp [c, he.1, he.2, Function.leftInverse_invFun hE x]
  let B (i j : Fin 22) := if A i j ∧ c i = c j then 1 else 0
  have bs (i j) : B i j = B j i := by simp only [B, sym i j, show c i = c j ↔ c j = c i from eq_comm]
  have bp (i) (hi : i ∈ P) (j) (hj : j ∈ P) : B i j = 0 := if_neg fun z => hP i hi j hj z.1
  have bq (i) (hi : i ∈ Q) (j) (hj : j ∈ Q) : B i j = 0 := if_neg fun z => hQ i hi j hj z.1
  have be (i) : ∑ x, B i (E x) = hit (m i) (c i) := by
    have he : m i = univ.filter (fun x => x ∈ m i) := by simp
    unfold hit
    conv => rhs; rw [he, sum_filter]
    exact sum_congr rfl fun x _ => by simp only [B, ext i x, ce, ite_and]
  have bqp (i) (hi : i ∈ Q) : (∑ x, B i (E x)) + (∑ j ∈ P, B i j) = loss (m i) (h (m i)) := by
    rw [be i, cq i hi]
    unfold loss
    rw [← bucket_if P m p hp (fun S => Disjoint (m i) S ∧ h (m i) = g S)]
    exact congrArg (_ + ·) (sum_congr rfl fun j hj => by simp only [B, cross i hi j hj, cq i hi, cp j hj])
  have h0 := hbad c
  change 34 ≤ ∑ i, ∑ j, B i j at h0
  rw [cut_blocks P Q E hD hE hX B bs bp bq] at h0
  rw [← bucket_sum P m p hp (fun S => hit S (g S)), ← bucket_sum Q m q hq (fun T => loss T (h T))]
  have b1 : (∑ x, ∑ y, B (E x) (E y)) = ∑ x, hit (m (E x)) (f x) := by simp only [be, ce]
  have b2 : (∑ i ∈ P, ∑ x, B i (E x)) = ∑ i ∈ P, hit (m i) (g (m i)) := by
    exact sum_congr rfl fun i hi => by rw [be, cp i hi]
  rw [b1, b2, sum_congr rfl bqp] at h0
  exact h0

lemma side_rows
    (P Q : Finset (Fin 22)) (E : Fin 5 → Fin 22)
    (hD : Disjoint P Q) (hE : Function.Injective E) (hX : univ.image E = (P ∪ Q)ᶜ)
    (A : Fin 22 → Fin 22 → Prop) [DecidableRel A]
    (sym : ∀ i j, A i j ↔ A j i) (m : Fin 22 → Finset (Fin 5))
    (ext : ∀ i x, A i (E x) ↔ x ∈ m i)
    (p q : Finset (Fin 5) → ℕ)
    (hp : ∀ S, p S = (P.filter fun i => m i = S).card)
    (hq : ∀ S, q S = (Q.filter fun i => m i = S).card)
    (tri : ∀ i j, A i j → Disjoint (univ.filter (A i)) (univ.filter (A j)))
    (mx : ∀ i j, i ≠ j → ¬ A i j → ¬ Disjoint (univ.filter (A i)) (univ.filter (A j)))
    (deg : ∀ i, 7 ≤ (univ.filter (A i)).card)
    (hP : ∀ i ∈ P, ∀ j ∈ P, ¬ A i j)
    (cross : ∀ i ∈ P, ∀ j ∈ Q, A i j ↔ Disjoint (m i) (m j))
    (S : Finset (Fin 5)) (used : 0 < p S) :
    (∀ x ∈ S, Disjoint S (m (E x))) ∧
    7 ≤ S.card + (∑ T, if Disjoint S T then q T else 0) ∧
    (∀ x ∉ S, Disjoint S (m (E x)) → ∃ T, 0 < q T ∧ Disjoint S T ∧ x ∈ T) := by
  obtain ⟨i, hi, rfl⟩ := (bucket_mem hp S).mp used
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    apply disjoint_left.mpr
    intro y hy hy'
    exact disjoint_left.mp (tri i (E x) ((ext i x).mpr hx))
      (mem_filter.mpr ⟨mem_univ _, (ext i y).mpr hy⟩)
      (mem_filter.mpr ⟨mem_univ _, (ext _ y).mpr hy'⟩)
  · have d := deg i
    rw [card_filter, partition_sum P Q E hD hE hX] at d
    have z : (∑ j ∈ P, if A i j then 1 else 0) = 0 := sum_eq_zero fun j hj => if_neg (hP i hi j hj)
    rw [z, zero_add, neighbor_count Q E m A q hq i (cross i hi) (ext i)] at d
    exact d
  · intro x hx hd
    have ne : i ≠ E x := by
      intro eq
      have hx' : i ∈ (P ∪ Q)ᶜ := by rw [← hX, eq]; exact mem_image_of_mem E (mem_univ _)
      exact (mem_compl.mp hx') (mem_union_left _ hi)
    obtain ⟨j, hj, hj'⟩ := not_disjoint_iff.mp (mx _ _ ne (mt (ext i x).mp hx))
    have ij := (mem_filter.mp hj).2
    have xj := (mem_filter.mp hj').2
    by_cases hjq : j ∈ Q
    · exact ⟨m j, (bucket_mem hq _).mpr ⟨j, hjq, rfl⟩, (cross i hi j hjq).mp ij,
        (ext j x).mp ((sym _ _).mp xj)⟩
    have je : j ∈ univ.image E := by
      rw [hX]
      exact mem_compl.mpr fun ha => (mem_union.mp ha).elim (fun a => hP i hi j a ij) hjq
    obtain ⟨y, _, rfl⟩ := mem_image.mp je
    exact False.elim (disjoint_left.mp hd ((ext i y).mp ij) ((ext _ y).mp xj))

lemma exterior_degree
    (P Q : Finset (Fin 22)) (E : Fin 5 → Fin 22)
    (hD : Disjoint P Q) (hE : Function.Injective E) (hX : univ.image E = (P ∪ Q)ᶜ)
    (A : Fin 22 → Fin 22 → Prop) [DecidableRel A]
    (sym : ∀ i j, A i j ↔ A j i) (m : Fin 22 → Finset (Fin 5))
    (ext : ∀ i x, A i (E x) ↔ x ∈ m i)
    (p q : Finset (Fin 5) → ℕ)
    (hp : ∀ S, p S = (P.filter fun i => m i = S).card)
    (hq : ∀ S, q S = (Q.filter fun i => m i = S).card)
    (deg : ∀ i, 7 ≤ (univ.filter (A i)).card) (x : Fin 5) :
    7 ≤ (m (E x)).card + (∑ S, if x ∈ S then p S else 0) + ∑ S, if x ∈ S then q S else 0 := by
  have d := deg (E x)
  rw [card_filter, partition_sum P Q E hD hE hX] at d
  have s (U : Finset (Fin 22)) : (∑ j ∈ U, if A (E x) j then 1 else 0) =
      ∑ j ∈ U, if x ∈ m j then 1 else 0 := by
    exact sum_congr rfl fun j _ => by simp only [sym (E x) j, ext]
  have t : (∑ y, if A (E x) (E y) then 1 else 0) = (m (E x)).card := by
    simp only [ext, ← card_filter, filter_mem_eq_inter, univ_inter]
  rw [s P, s Q, t, bucket_if P m p hp (fun S => x ∈ S), bucket_if Q m q hq (fun S => x ∈ S)] at d
  omega

set_option maxHeartbeats 600000 in
lemma necessary_bounds (a : Fin 5 → Finset (Fin 5)) (p q : Finset (Fin 5) → ℕ)
    (bip : ∃ b : Fin 5 → Bool, ∀ x, ∀ y ∈ a x, b x ≠ b y)
    (lower : ∀ (f : Fin 5 → Bool) (g h : Finset (Fin 5) → Bool),
    let hit (S : Finset (Fin 5)) (b : Bool) := ∑ x ∈ S, if b = f x then 1 else 0
    let loss (T : Finset (Fin 5)) (b : Bool) :=
      hit T b + (∑ S, if Disjoint T S ∧ b = g S then p S else 0)
    34 ≤ (∑ x, hit (a x) (f x)) + 2 * ((∑ S, p S * hit S (g S)) +
      (∑ T, q T * loss T (h T)))) :
    let w (u : Finset (Fin 5) → ℕ) := ∑ S, u S * S.card
    let inside := ∑ x, (a x).card
    34 ≤ w p + w q ∧ 34 ≤ inside + 2 * w p ∧ 34 ≤ inside + 2 * w q := by
  intro w inside
  have hp := lower (fun _ => true) (fun _ => true) (fun _ => false)
  have hq := lower (fun _ => false) (fun _ => true) (fun _ => false)
  refine ⟨?_, by simpa [w, inside] using hp, by simpa [w, inside] using hq⟩
  obtain ⟨b, hb⟩ := bip
  let count (u : Finset (Fin 5) → ℕ) (c : Bool) :=
    ∑ S, u S * (∑ x ∈ S, if c = b x then 1 else 0)
  have zero : (∑ x, ∑ y ∈ a x, if b x = b y then 1 else 0) = 0 :=
    sum_eq_zero fun x _ => sum_eq_zero fun y hy => if_neg (hb x y hy)
  have h1 : 34 ≤ 2 * (count p true + count q false) := by
    simpa only [count, zero, Bool.true_eq_false, Bool.false_eq_true, and_false, if_false, sum_const_zero, add_zero, zero_add] using lower b (fun _ => true) (fun _ => false)
  have h2 : 34 ≤ 2 * (count p false + count q true) := by
    simpa only [count, zero, Bool.true_eq_false, Bool.false_eq_true, and_false, if_false, sum_const_zero, add_zero, zero_add] using lower b (fun _ => false) (fun _ => true)
  have hw (u) : count u true + count u false = w u := by
    unfold count w
    rw [← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    rw [← mul_add, ← sum_add_distrib, card_eq_sum_ones]
    exact congrArg (u S * ·) (sum_congr rfl fun x _ => by cases b x <;> simp)
  rw [← hw, ← hw]
  omega

lemma impossible (a : Fin 5 → Finset (Fin 5)) (p q : Finset (Fin 5) → ℕ)
    (lower : ∀ (f : Fin 5 → Bool) (g h : Finset (Fin 5) → Bool),
    let hit (S : Finset (Fin 5)) (b : Bool) := ∑ x ∈ S, if b = f x then 1 else 0
    let loss (T : Finset (Fin 5)) (b : Bool) :=
      hit T b + (∑ S, if Disjoint T S ∧ b = g S then p S else 0)
    34 ≤ (∑ x, hit (a x) (f x)) + 2 * ((∑ S, p S * hit S (g S)) +
      (∑ T, q T * loss T (h T))))
    (bound :
    ∃ (f : Fin 5 → Bool) (g : Finset (Fin 5) → Bool),
      let hit (S : Finset (Fin 5)) (b : Bool) := ∑ x ∈ S, if b = f x then 1 else 0
      let loss (T : Finset (Fin 5)) (b : Bool) :=
        hit T b + (∑ S, if Disjoint T S ∧ b = g S then p S else 0)
      (∑ x, hit (a x) (f x)) + 2 * ((∑ S, p S * hit S (g S)) +
        (∑ T, q T * min (loss T true) (loss T false))) < 34) : False := by
  obtain ⟨f, g, result⟩ := bound
  let hit (S : Finset (Fin 5)) (b : Bool) := ∑ x ∈ S, if b = f x then 1 else 0
  let loss (T : Finset (Fin 5)) (b : Bool) :=
    hit T b + (∑ S, if Disjoint T S ∧ b = g S then p S else 0)
  let h (T : Finset (Fin 5)) := decide (loss T true ≤ loss T false)
  have best (T) : loss T (h T) = min (loss T true) (loss T false) := by
    by_cases k : loss T true ≤ loss T false
    · simp [h, k]
    · simp [h, k, min_eq_right (le_of_not_ge k)]
  have h0 := lower f g h
  change 34 ≤ (∑ x, hit (a x) (f x)) + 2 * ((∑ S, p S * hit S (g S)) +
    (∑ T, q T * loss T (h T))) at h0
  simp only [best] at h0
  exact not_lt_of_ge h0 result

lemma estimate (h1 : H1) (h2 : H2) (h3 : H3)
    (a : Fin 5 → Finset (Fin 5)) (p q : Finset (Fin 5) → ℕ)
    (no : ∀ x, x ∉ a x) (sym : ∀ x y, y ∈ a x ↔ x ∈ a y)
    (bip : ∃ b : Fin 5 → Bool, ∀ x, ∀ y ∈ a x, b x ≠ b y) :
    let allowed (u v : Finset (Fin 5) → ℕ) (S : Finset (Fin 5)) :=
      0 < u S →
      (∀ x ∈ S, Disjoint S (a x)) ∧
      7 ≤ S.card + (∑ T, if Disjoint S T then v T else 0) ∧
      (∀ x ∉ S, Disjoint S (a x) → ∃ T, 0 < v T ∧ Disjoint S T ∧ x ∈ T)
    let w (u : Finset (Fin 5) → ℕ) := ∑ S, u S * S.card
    let occ (u : Finset (Fin 5) → ℕ) (x : Fin 5) := ∑ S, if x ∈ S then u S else 0
    let inside := ∑ x, (a x).card
    (∑ S, p S) = 8 → (∑ S, q S) = 9 → 0 < p ∅ → 0 < q ∅ →
    (∀ S, allowed p q S) → (∀ S, allowed q p S) →
    (∀ x, 7 ≤ (a x).card + occ p x + occ q x) →
    34 ≤ w p + w q → 34 ≤ inside + 2 * w p → 34 ≤ inside + 2 * w q →
    ∃ (f : Fin 5 → Bool) (g : Finset (Fin 5) → Bool),
      let hit (S : Finset (Fin 5)) (b : Bool) := ∑ x ∈ S, if b = f x then 1 else 0
      let loss (T : Finset (Fin 5)) (b : Bool) :=
        hit T b + (∑ S, if Disjoint T S ∧ b = g S then p S else 0)
      (∑ x, hit (a x) (f x)) + 2 * ((∑ S, p S * hit S (g S)) +
        (∑ T, q T * min (loss T true) (loss T false))) < 34 := by
  intro allowed w occ inside sp sq zp zq ap aq deg wt wp wq
  by_cases edge : ∃ x y, y ∈ a x
  · by_cases small : ∀ S, 0 < p S + q S → S.card ≤ 3
    · exact h3 a p q no sym bip edge small sp sq zp zq ap aq deg wt wp wq
    push Not at small
    obtain ⟨S, used, large⟩ := small
    have ind (x) (hx : x ∈ S) : Disjoint S (a x) := by
      by_cases pos : 0 < p S
      · exact (ap S pos).1 x hx
      · exact (aq S (by omega)).1 x hx
    have misses (x) (y) (hy : y ∈ a x) : x ∈ Sᶜ ∨ y ∈ Sᶜ := by
      by_cases hx : x ∈ S
      · exact Or.inr (mem_compl.mpr fun h => disjoint_left.mp (ind x hx) h hy)
      exact Or.inl (mem_compl.mpr hx)
    obtain ⟨x, y, hy⟩ := edge
    have hn : Sᶜ.Nonempty := by
      rcases misses x y hy with h|h
      · exact ⟨x, h⟩
      · exact ⟨y, h⟩
    obtain ⟨z, hz⟩ := hn
    have hle : Sᶜ.card ≤ 1 := by rw [card_compl, Fintype.card_fin]; omega
    have unique (i) (hi : i ∈ Sᶜ) : i = z := card_le_one.mp hle i hi z hz
    have cover : ∀ i, ∀ j ∈ a i, i = z ∨ j = z := fun i j hj =>
      (misses i j hj).imp (unique i) (unique j)
    have hs : Sᶜ = {z} := by
      ext i
      rw [mem_singleton]
      exact ⟨unique i, fun he => he.symm ▸ hz⟩
    have hu : 0 < p ({z}ᶜ) + q ({z}ᶜ) := by rw [← hs, compl_compl]; exact used
    exact h2 a p q no sym bip ⟨x,y,hy⟩ ⟨z,cover,hu⟩ sp sq zp zq ap aq deg wt wp wq
  · have emp : a = fun _ => ∅ := by
      ext x y
      simp only [notMem_empty, iff_false]
      exact fun h => edge ⟨x, y, h⟩
    subst a
    exact h1 p q sp sq zp zq ap aq deg wt wp wq

set_option maxHeartbeats 600000 in
lemma normalized (h1 : H1) (h2 : H2) (h3 : H3)
    (P Q : Finset (Fin 22)) (E : Fin 5 → Fin 22)
    (hD : Disjoint P Q) (hE : Function.Injective E) (hX : univ.image E = (P ∪ Q)ᶜ)
    (A : Fin 22 → Fin 22 → Prop) [DecidableRel A]
    (sym : ∀ i j, A i j ↔ A j i) (m : Fin 22 → Finset (Fin 5))
    (ext : ∀ i x, A i (E x) ↔ x ∈ m i)
    (empP : ∃ i ∈ P, m i = ∅) (empQ : ∃ i ∈ Q, m i = ∅)
    (hP : ∀ i ∈ P, ∀ j ∈ P, ¬ A i j) (hQ : ∀ i ∈ Q, ∀ j ∈ Q, ¬ A i j)
    (cross : ∀ i ∈ Q, ∀ j ∈ P, A i j ↔ Disjoint (m i) (m j))
    (tri : ∀ i j, A i j → Disjoint (univ.filter (A i)) (univ.filter (A j)))
    (mx : ∀ i j, i ≠ j → ¬ A i j → ¬ Disjoint (univ.filter (A i)) (univ.filter (A j)))
    (deg : ∀ i, 7 ≤ (univ.filter (A i)).card)
    (no : ∀ x, x ∉ m (E x))
    (bip : ∃ b : Fin 5 → Bool, ∀ x, ∀ y ∈ m (E x), b x ≠ b y)
    (hbad : ∀ c : Fin 22 → Bool, 34 ≤ (∑ i, ∑ j, if A i j ∧ c i = c j then 1 else 0))
    (sizeP : P.card = 8) (sizeQ : Q.card = 9) : False := by
  let p (S : Finset (Fin 5)) := (P.filter fun i => m i = S).card
  let q (S : Finset (Fin 5)) := (Q.filter fun i => m i = S).card
  have sp : ∑ S, p S = 8 := by
    simpa [sizeP] using (bucket_sum P m p (fun _ => rfl) (fun _ => 1)).symm
  have sq : ∑ S, q S = 9 := by
    simpa [sizeQ] using (bucket_sum Q m q (fun _ => rfl) (fun _ => 1)).symm
  have zp : 0 < p ∅ := (bucket_mem (U := P) (m := m) (p := p) (fun _ => rfl) _).mpr empP
  have zq : 0 < q ∅ := (bucket_mem (U := Q) (m := m) (p := q) (fun _ => rfl) _).mpr empQ
  have rev (i) (hi : i ∈ P) (j) (hj : j ∈ Q) : A i j ↔ Disjoint (m i) (m j) :=
    (sym i j).trans ((cross j hj i hi).trans disjoint_comm)
  have hd : univ.image E = (Q ∪ P)ᶜ := by rw [union_comm]; exact hX
  have ap := side_rows P Q E hD hE hX A sym m ext p q (fun _ => rfl) (fun _ => rfl)
    tri mx deg hP rev
  have aq := side_rows Q P E hD.symm hE hd A sym m ext q p (fun _ => rfl) (fun _ => rfl)
    tri mx deg hQ cross
  have de := exterior_degree P Q E hD hE hX A sym m ext p q (fun _ => rfl) (fun _ => rfl) deg
  have lower := transfer_lower P Q E hD hE hX A sym m ext p q (fun _ => rfl) (fun _ => rfl)
    hP hQ cross hbad
  let a (x) := m (E x)
  have sy (x y) : y ∈ a x ↔ x ∈ a y :=
    (ext (E x) y).symm.trans ((sym _ _).trans (ext (E y) x))
  obtain ⟨wt, wp, wq⟩ := necessary_bounds a p q bip lower
  exact impossible a p q lower (estimate h1 h2 h3 a p q no sy bip sp sq zp zq ap aq de wt wp wq)

set_option maxHeartbeats 850000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 h3 P Q t X A N hd hp hq hx sub irr empP empQ sym tri mx deg _ _ bip _
  by_contra bad
  push Not at bad
  have total : P.card + Q.card + X.card = 22 := by
    rw [← card_union_of_disjoint hd]
    exact (card_add_card_compl (P ∪ Q)).trans (Fintype.card_fin _)
  let e : Fin 5 ≃ X := (Fintype.equivFinOfCardEq ((Fintype.card_coe X).trans hx)).symm
  let E (x) : Fin 22 := e x
  have ei : Function.Injective E := fun _ _ h => e.injective (Subtype.ext h)
  have ex (x) : E x ∈ X := (e x).property
  have rep (i) (hi : i ∈ X) : ∃ x, E x = i := by
    obtain ⟨x, h⟩ := e.surjective ⟨i,hi⟩
    exact ⟨x, congrArg Subtype.val h⟩
  have image : univ.image E = X := by
    ext i
    simpa only [mem_image, mem_univ, true_and] using
      (show (∃ x, E x = i) ↔ i ∈ X from ⟨by rintro ⟨x,rfl⟩; exact ex x, rep i⟩)
  let m (i) := univ.filter fun x => E x ∈ t i
  have em (i x) : x ∈ m i ↔ E x ∈ t i := by simp [m]
  have dm (i j) : Disjoint (t i) (t j) ↔ Disjoint (m i) (m j) := by
    rw [disjoint_left, disjoint_left]
    constructor
    · exact fun d x hi hj => d ((em i x).mp hi) ((em j x).mp hj)
    · intro d k hi hj
      obtain ⟨x, rfl⟩ := rep k (sub i hi)
      exact d ((em i x).mpr hi) ((em j x).mpr hj)
  have sn (i) (hi : i ∈ P ∪ Q) (j) : i ∉ t j := fun h => mem_compl.mp (sub j h) hi
  have symA (i j) : A i j ↔ A j i := by
    dsimp [A]
    rw [show Disjoint (t i) (t j) ↔ Disjoint (t j) (t i) from disjoint_comm]
    tauto
  have extA (i x) : A i (E x) ↔ x ∈ m i := by
    rw [em]
    have nx := mem_compl.mp (ex x)
    refine ⟨?_, fun h => Or.inr (Or.inl h)⟩
    rintro (h|h|⟨(⟨_,h⟩|⟨_,h⟩),_⟩)
    · exact (sym i (sub _ h) _ (ex x)).mpr h
    · exact h
    · exact False.elim (nx (mem_union_right _ h))
    · exact False.elim (nx (mem_union_left _ h))
  have pp (i) (hi : i ∈ P) (j) (hj : j ∈ P) : ¬ A i j := by
    simp [A, sn i (mem_union_left Q hi), sn j (mem_union_left Q hj),
      disjoint_left.mp hd hi, disjoint_left.mp hd hj]
  have qq (i) (hi : i ∈ Q) (j) (hj : j ∈ Q) : ¬ A i j := by
    simp [A, sn i (mem_union_right P hi), sn j (mem_union_right P hj),
      disjoint_left.mp hd.symm hi, disjoint_left.mp hd.symm hj]
  have cross (i) (hi : i ∈ Q) (j) (hj : j ∈ P) : A i j ↔ Disjoint (m i) (m j) := by
    simp [A, sn i (mem_union_right P hi), sn j (mem_union_left Q hj), hi, hj, dm]
  have swap (i) (hi : i ∈ P) (j) (hj : j ∈ Q) : A i j ↔ Disjoint (m i) (m j) :=
    (symA i j).trans ((cross j hj i hi).trans disjoint_comm)
  have empty (U : Finset (Fin 22)) (h : ∃ i ∈ U, t i = ∅) : ∃ i ∈ U, m i = ∅ := by
    obtain ⟨i, hi, he⟩ := h
    exact ⟨i, hi, by ext x; simp [em, he]⟩
  have no (x) : x ∉ m (E x) := mt (em _ _).mp (irr _)
  obtain ⟨b, hb⟩ := bip
  have bi : ∃ f : Fin 5 → Bool, ∀ x, ∀ y ∈ m (E x), f x ≠ f y :=
    ⟨fun x => b (E x), fun x y hy => hb _ (ex x) _ (ex y) ((em _ _).mp hy)⟩
  by_cases h : P.card = 8
  · exact normalized h1 h2 h3 P Q E hd ei image A symA m extA (empty P empP) (empty Q empQ)
      pp qq cross tri mx deg no bi bad h (by omega)
  · have image' : univ.image E = (Q ∪ P)ᶜ := by rw [union_comm]; exact image
    exact normalized h1 h2 h3 Q P E hd.symm ei image' A symA m extA (empty Q empQ) (empty P empP)
      qq pp swap tri mx deg no bi bad (by omega) (by omega)

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2_H1_R1_H2_R1
