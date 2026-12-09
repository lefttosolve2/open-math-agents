import OMAStatements.S_mo_264734

-- Credit: @Sprengmeister-dev

/-!
# Constant rows in Boolean matrices

Answer to Berk U.'s MathOverflow question 264734, also listed as mo-264734 on
Left to Solve. The input consists of the row count, the column sums, and the
pairwise Hamming distances. A constant row is all zeros or all ones.

The central theorems are BooleanRows.attained_extrema for an exact algorithm,
DistanceBounds.constant_interval for a simple distance bound,
BooleanRows.Four.ambiguity_attained for each fixed height at width four,
and GeneralSharp.sharp_all_widths for the exact worst-case fraction at every
width of at least two. Only the Lean standard library is needed.

https://mathoverflow.net/questions/264734
-/

/-!
# How many rows of a Boolean matrix can be constant?

Source: https://mathoverflow.net/questions/264734 (Berk U.)

The algorithm returns all attainable counts from the column sums and the
pairwise Hamming distances. Its minimum and maximum therefore give sharp
bounds for every feasible input. At every stage it identifies partial
matrices with the same summary and the same count.
-/

namespace BooleanRows

abbrev Row := List Bool
abbrev Matrix := List Row

def bit (r : Row) (j : Nat) := r[j]?.getD false

def distanceBit (r : Row) (j k : Nat) : Nat := (bit r j != bit r k).toNat

def constantBit (r : Row) : Nat :=
  (r.all (fun b => b == (r.head?.getD false))).toNat

def columnSum (X : Matrix) (j : Nat) : Nat := (X.map (fun r => (bit r j).toNat)).sum

def distance (X : Matrix) (j k : Nat) : Nat := (X.map (fun r => distanceBit r j k)).sum

def count (X : Matrix) : Nat := (X.map constantBit).sum

def patterns : Nat → List Row
  | 0 => [[]]
  | d+1 => ((patterns d).map (false :: ·)) ++ ((patterns d).map (true :: ·))

theorem mem_patterns {r : Row} {d : Nat} : r ∈ patterns d ↔ r.length = d := by
  induction d generalizing r with
  | zero => simp [patterns]
  | succ d ih =>
    cases r with
    | nil => simp [patterns]
    | cons b r => cases b <;> simp [patterns, ih]

def tests (d : Nat) : List (Row → Nat) :=
  (List.range d).map (fun j r => (bit r j).toNat) ++
  (List.range d).flatMap (fun j => (List.range d).map (fun k r => distanceBit r j k))

def sums (T : List (Row → Nat)) (X : Matrix) : List Nat :=
  T.map (fun f => (X.map f).sum)

def extend (T : List (Row → Nat)) (r : Row) (v : List Nat × Nat) : List Nat × Nat :=
  (List.zipWith (· + ·) (T.map (fun f => f r)) v.1, constantBit r + v.2)

theorem zip_sums (T : List (Row → Nat)) (r : Row) (X : Matrix) :
    List.zipWith (· + ·) (T.map (fun f => f r)) (sums T X) = sums T (r :: X) := by
  induction T with
  | nil => rfl
  | cons f T ih => simp_all [sums]

def states (d : Nat) : Nat → List (List Nat × Nat)
  | 0 => [(sums (tests d) [], 0)]
  | n+1 =>
    let prev := states d n
    let T := tests d
    ((patterns d).flatMap (fun r => prev.map (extend T r))).eraseDups

theorem mem_states (d n : Nat) (v : List Nat × Nat) :
    v ∈ states d n ↔ ∃ X : Matrix, X.length = n ∧ (∀ r ∈ X, r.length = d) ∧
      (sums (tests d) X, count X) = v := by
  induction n generalizing v with
  | zero => simp [states, count, eq_comm]
  | succ n ih =>
    simp only [states, List.mem_eraseDups, List.mem_flatMap, mem_patterns, List.mem_map]
    constructor
    · rintro ⟨r, hr, w, hw, rfl⟩
      obtain ⟨X, hX, hrect, rfl⟩ := (ih w).mp hw
      refine ⟨r :: X, by simp [hX], by simpa using And.intro hr hrect, ?_⟩
      simp [extend, zip_sums, count]
    · rintro ⟨X, hX, hrect, rfl⟩
      cases X with
      | nil => simp at hX
      | cons r X =>
        simp only [List.length_cons, Nat.succ.injEq] at hX
        simp only [List.mem_cons, forall_eq_or_imp] at hrect
        exact ⟨r, hrect.1, _, (ih _).mpr ⟨X, hX, hrect.2, rfl⟩, by
          simp [extend, zip_sums, count]⟩

def possible (d n : Nat) (data : List Nat) : List Nat :=
  ((states d n).filter (fun v => v.1 == data)).map Prod.snd

/-- The target data consists of the d column sums followed by the d*d
Hamming distances, in row-major order. -/
theorem summary_encoding (d : Nat) (X : Matrix) :
    sums (tests d) X =
      (List.range d).map (columnSum X) ++
      (List.range d).flatMap (fun j => (List.range d).map (distance X j)) := by
  simp [sums, tests, List.map_flatMap, List.map_map, Function.comp_def]
  rfl

theorem possible_exact (d n : Nat) (data : List Nat) (k : Nat) :
    k ∈ possible d n data ↔ ∃ X : Matrix, X.length = n ∧ (∀ r ∈ X, r.length = d) ∧
      sums (tests d) X = data ∧ count X = k := by
  simp only [possible, List.mem_map, List.mem_filter, beq_iff_eq, mem_states]
  constructor
  · rintro ⟨v, ⟨⟨X,h,h',rfl⟩,hd⟩,hk⟩
    exact ⟨X,h,h',hd,hk⟩
  · rintro ⟨X,h,h',hd,hk⟩
    exact ⟨_, ⟨⟨X,h,h',rfl⟩,hd⟩,hk⟩

/-- With at most one column, every row is constant. -/
theorem count_short (X : Matrix) (h : ∀ r ∈ X, r.length ≤ 1) : count X = X.length := by
  induction X with
  | nil => rfl
  | cons r X ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have hr : constantBit r = 1 := by
      obtain hr := h.1
      cases r with
      | nil => rfl
      | cons a t =>
        cases t with
        | nil => cases a <;> rfl
        | cons _ _ => simp at hr
    specialize ih h.2
    simp [count] at ih ⊢
    omega

private theorem pair_row (r : Row) (h : r.length = 2) :
    constantBit r + distanceBit r 0 1 = 1 := by
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  all_goals simp at h
  cases a <;> cases b <;> decide

theorem two_columns (X : Matrix) (h : ∀ r ∈ X, r.length = 2) :
    count X + distance X 0 1 = X.length := by
  induction X with
  | nil => rfl
  | cons r X ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have hr := pair_row r h.1
    specialize ih h.2
    simp [count, distance] at ih ⊢
    omega

private theorem triple_row (r : Row) (h : r.length = 3) :
    2 * constantBit r + distanceBit r 0 1 + distanceBit r 0 2 + distanceBit r 1 2 = 2 := by
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, rest⟩⟩⟩⟩
  all_goals simp at h
  cases a <;> cases b <;> cases c <;> decide

/-- For three columns the distance summary determines the exact number:
each nonconstant row contributes exactly two pair disagreements. -/
theorem three_columns (X : Matrix) (h : ∀ r ∈ X, r.length = 3) :
    2 * count X + distance X 0 1 + distance X 0 2 + distance X 1 2 = 2 * X.length := by
  induction X with
  | nil => rfl
  | cons r X ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have hr := triple_row r h.1
    specialize ih h.2
    simp [count, distance] at ih ⊢
    omega

/-- A proposed count is realizable by a rectangular Boolean matrix with
the requested summaries. The input has the encoding in summary_encoding. -/
def Realizable (d n : Nat) (data : List Nat) (k : Nat) : Prop :=
  ∃ X : Matrix, X.length = n ∧ (∀ r ∈ X, r.length = d) ∧
    sums (tests d) X = data ∧ count X = k

def lower (d n : Nat) (data : List Nat) := (possible d n data).min?

def upper (d n : Nat) (data : List Nat) := (possible d n data).max?

/-- The lower bound is attained, and no smaller count is attainable. -/
theorem lower_exact (d n : Nat) (data : List Nat) (k : Nat) :
    lower d n data = some k ↔
    Realizable d n data k ∧ ∀ t, Realizable d n data t → k ≤ t := by
  simp only [lower, List.min?_eq_some_iff, possible_exact, Realizable]

/-- The upper bound is attained, and no larger count is attainable. -/
theorem upper_exact (d n : Nat) (data : List Nat) (k : Nat) :
    upper d n data = some k ↔
    Realizable d n data k ∧ ∀ t, Realizable d n data t → t ≤ k := by
  simp only [upper, List.max?_eq_some_iff, possible_exact, Realizable]

/-- At widths up to three, even the column sums are unnecessary. -/
theorem determined_up_to_three (d : Nat) (hd : d ≤ 3) (X Y : Matrix)
    (hX : ∀ r ∈ X, r.length = d) (hY : ∀ r ∈ Y, r.length = d)
    (hn : X.length = Y.length)
    (hD : ∀ j k, j < d → k < d → distance X j k = distance Y j k) :
    count X = count Y := by
  by_cases h : d ≤ 1
  · have hx := count_short X (fun r hr => by simpa [hX r hr] using h)
    have hy := count_short Y (fun r hr => by simpa [hY r hr] using h)
    omega
  · have h' : d = 2 ∨ d = 3 := by omega
    rcases h' with rfl | rfl
    · have hx := two_columns X hX
      have hy := two_columns Y hY
      have h01 := hD 0 1 (by decide) (by decide)
      omega
    · have hx := three_columns X hX
      have hy := three_columns Y hY
      have h01 := hD 0 1 (by decide) (by decide)
      have h02 := hD 0 2 (by decide) (by decide)
      have h12 := hD 1 2 (by decide) (by decide)
      omega

/-- Every feasible input has two attained endpoints. -/
theorem attained_extrema (d n : Nat) (data : List Nat) (h : ∃ k, Realizable d n data k) :
    ∃ lo hi, lower d n data = some lo ∧ upper d n data = some hi ∧
      Realizable d n data lo ∧ Realizable d n data hi ∧
      ∀ t, Realizable d n data t → lo ≤ t ∧ t ≤ hi := by
  obtain ⟨k,hk⟩ := h
  have hm := (possible_exact d n data k).mpr hk
  have hne : possible d n data ≠ [] := by intro hnil; simp [hnil] at hm
  cases hlow : lower d n data with
  | none => exact (hne (List.min?_eq_none_iff.mp hlow)).elim
  | some lo =>
    cases hhigh : upper d n data with
    | none => exact (hne (List.max?_eq_none_iff.mp hhigh)).elim
    | some hi =>
      have hL := (lower_exact d n data lo).mp hlow
      have hH := (upper_exact d n data hi).mp hhigh
      exact ⟨lo,hi,rfl,rfl,hL.1,hH.1,fun t ht => ⟨hL.2 t ht,hH.2 t ht⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- The sample rows 000, 010, 110 have column sums 1,2,0
and distances 1,1,2 at pairs 01,02,12. Those summaries force one constant row. -/
example : possible 3 3 [1,2,0, 0,1,1, 1,0,2, 1,2,0] = [1] := by decide

/-- An odd distance between two zero columns is impossible. -/
example : possible 2 2 [0,0, 0,1,1,0] = [] := by decide

end BooleanRows

/-!
# Bounds from the sum of pairwise column distances

The sum of all unordered Hamming distances is computed directly from the
distance matrix. A row with x zeros and y ones contributes x*y. A mixed row
therefore contributes at least d-1 and at most floor(d*d/4).
-/
namespace DistanceBounds

abbrev Matrix := List (List Bool)

def bit (r : List Bool) (j : Nat) : Bool := r[j]?.getD false
def diff (r : List Bool) (i j : Nat) := (bit r i != bit r j).toNat
def distance (X : Matrix) (i j : Nat) := (X.map (fun r => diff r i j)).sum

/-- Sum f(j) for 0 ≤ j < d. -/
def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | d+1, f => f 0 + sumN d (fun j => f (j+1))

/-- Sum f(i,j) over 0 ≤ i < j < d, so diagonal pairs are excluded. -/
def pairs : Nat → (Nat → Nat → Nat) → Nat
  | 0, _ => 0
  | d+1, f => sumN d (fun j => f 0 (j+1)) + pairs d (fun i j => f (i+1) (j+1))

theorem sumN_add (d) (f g : Nat → Nat) :
    sumN d (fun i => f i + g i) = sumN d f + sumN d g := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih => simp only [sumN, ih]; omega

theorem pairs_add (d) (f g : Nat → Nat → Nat) :
    pairs d (fun i j => f i j + g i j) = pairs d f + pairs d g := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih => simp only [pairs, sumN_add, ih]; omega

@[simp] theorem sumN_zero (d) : sumN d (fun _ => 0) = 0 := by
  induction d <;> simp_all [sumN]

@[simp] theorem pairs_zero (d) : pairs d (fun _ _ => 0) = 0 := by
  induction d <;> simp_all [pairs]

theorem sumN_opposite (r : List Bool) (b : Bool) :
    sumN r.length (fun j => (b != bit r j).toNat) = r.count (!b) := by
  induction r with
  | nil => rfl
  | cons c r ih =>
    cases c <;> cases b <;> simp_all [sumN, bit, Nat.add_comm]

/-- The double count for one row, including the empty row. -/
theorem pairs_row (r : List Bool) : pairs r.length (diff r) = r.count false * r.count true := by
  induction r with
  | nil => rfl
  | cons b r ih =>
    have step : pairs (b :: r).length (diff (b::r)) =
      sumN r.length (fun j => (b != bit r j).toNat) + pairs r.length (diff r) := rfl
    rw [step, sumN_opposite, ih]
    cases b <;> simp [Nat.add_mul, Nat.mul_add, Nat.add_comm]

theorem length_counts (r : List Bool) : r.length = r.count false + r.count true := by
  induction r with
  | nil => rfl
  | cons b r ih => cases b <;> simp [ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- A mixed row has at least one zero and at least one one. -/
def mixedBit (r : List Bool) : Nat := if r.count false = 0 ∨ r.count true = 0 then 0 else 1

def mixed (X : Matrix) := (X.map mixedBit).sum
def capacity (d : Nat) := d*d/4

private theorem four_mul_le_sq (x y : Nat) : 4 * (x*y) ≤ (x+y)*(x+y) := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    grind

theorem row_bounds (r : List Bool) :
    (r.length - 1) * mixedBit r ≤ pairs r.length (diff r) ∧
    pairs r.length (diff r) ≤ capacity r.length * mixedBit r := by
  rw [pairs_row, length_counts]
  unfold mixedBit
  split
  · rename_i h
    rcases h with h | h <;> simp [h]
  · rename_i h
    simp only [Nat.mul_one]
    generalize r.count false = x, r.count true = y at *
    constructor
    · cases x with
      | zero => simp at h
      | succ x =>
        cases y with
        | zero => simp at h
        | succ y => simp [Nat.succ_mul, Nat.mul_succ]; omega
    · apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
      simpa [Nat.mul_comm] using four_mul_le_sq x y

theorem total_bounds (X : Matrix) (d : Nat) (hd : ∀ r ∈ X, r.length = d) :
    (d - 1) * mixed X ≤ pairs d (distance X) ∧
    pairs d (distance X) ≤ capacity d * mixed X := by
  induction X with
  | nil => change _ * 0 ≤ pairs d (fun _ _ => 0) ∧ pairs d (fun _ _ => 0) ≤ _ * 0; simp
  | cons r X ih =>
    have hr := hd r (by simp)
    have hrb := row_bounds r
    rw [hr] at hrb
    have hX := ih (fun s hs => hd s (by simp [hs]))
    have consDist : distance (r::X) = fun i j => diff r i j + distance X i j := rfl
    have consMixed : mixed (r::X) = mixedBit r + mixed X := rfl
    rw [consMixed, consDist, pairs_add, Nat.mul_add, Nat.mul_add]
    omega

theorem mixed_le_size (X : Matrix) : mixed X ≤ X.length := by
  induction X with
  | nil => decide
  | cons r X ih =>
    change mixedBit r + mixed X ≤ X.length+1
    unfold mixedBit
    split <;> omega

/-- Count all-constant rows directly by comparison with their first entry. -/
def constantBit (r : List Bool) :=
  (r.all (fun b => b == r.head?.getD false)).toNat
def constantRows (X : Matrix) := (X.map constantBit).sum

theorem row_partition (r : List Bool) : constantBit r + mixedBit r = 1 := by
  cases r with
  | nil => decide
  | cons b r =>
    cases b <;> simp [constantBit, mixedBit]
    all_goals split <;> simp_all [List.count_eq_zero]

theorem matrix_partition (X : Matrix) : constantRows X + mixed X = X.length := by
  induction X with
  | nil => rfl
  | cons r X ih =>
    have hr := row_partition r
    change constantBit r + constantRows X + (mixedBit r + mixed X) = X.length+1
    omega

/-- Two matrices with the same column distances and the same number n of rows
have constant-row counts differing by at most n*(q-(d-1))/q, where q=floor(d²/4).
The inequality is stated without division, including the degenerate small d. -/
theorem ambiguity (X Y : Matrix) (d : Nat) (hx : ∀ r ∈ X, r.length = d)
    (hy : ∀ r ∈ Y, r.length = d) (hn : X.length = Y.length)
    (hD : pairs d (distance X) = pairs d (distance Y)) :
    capacity d * (constantRows X - constantRows Y) ≤ (capacity d - (d-1)) * X.length := by
  have hl := (total_bounds Y d hy).1
  have hu := (total_bounds X d hx).2
  have ht : (d-1)*mixed Y ≤ capacity d * mixed X := by omega
  have hP := matrix_partition X
  have hQ := matrix_partition Y
  have hsub : constantRows X - constantRows Y = mixed Y - mixed X := by omega
  rw [hsub, Nat.mul_sub]
  calc
    capacity d * mixed Y - capacity d * mixed X
        ≤ capacity d * mixed Y - (d-1) * mixed Y := by omega
    _ = (capacity d - (d-1)) * mixed Y := (Nat.sub_mul ..).symm
    _ ≤ (capacity d - (d-1)) * X.length := by
      rw [hn]
      exact Nat.mul_le_mul_left _ (mixed_le_size Y)

/-- Explicit distance-only interval, with both roundings done in natural numbers. -/
theorem constant_interval (X : Matrix) (d : Nat) (hd : ∀ r ∈ X, r.length = d)
    (hd2 : 2 ≤ d) :
    X.length - pairs d (distance X) / (d-1) ≤ constantRows X ∧
    constantRows X ≤ X.length - ((pairs d (distance X) + capacity d - 1) / capacity d) := by
  have hp : 0 < d-1 := by omega
  have hq : 0 < capacity d := Nat.div_pos (Nat.mul_self_le_mul_self hd2) (by decide)
  obtain ⟨hlo,hhi⟩ := total_bounds X d hd
  have h1 : mixed X ≤ pairs d (distance X) / (d-1) :=
    (Nat.le_div_iff_mul_le hp).mpr (by rwa [Nat.mul_comm])
  have h2 : (pairs d (distance X) + capacity d - 1) / capacity d ≤ mixed X := by
    apply (Nat.div_le_iff_le_mul hq).mpr
    rw [Nat.mul_comm]
    omega
  have := matrix_partition X
  omega

theorem bit_mem {r : List Bool} {i : Nat} (h : i < r.length) : bit r i ∈ r := by
  simp [bit, List.getElem?_eq_getElem h]

theorem diff_le_mixed {r : List Bool} {i j : Nat} (hi : i < r.length) (hj : j < r.length) :
    diff r i j ≤ mixedBit r := by
  have h1 := bit_mem hi
  have h2 := bit_mem hj
  unfold diff mixedBit
  cases h : bit r i <;> cases h' : bit r j <;> simp_all [List.count_eq_zero]

/-- A pair of columns that differs on every row forces zero constant rows. -/
theorem single_distance_bound (X : Matrix) (d i j : Nat) (hd : ∀ r ∈ X, r.length = d)
    (hi : i < d) (hj : j < d) : constantRows X + distance X i j ≤ X.length := by
  have hm : distance X i j ≤ mixed X := by
    induction X with
    | nil => exact Nat.le_refl 0
    | cons r X ih =>
      have he := hd r (by simp)
      have hrow : diff r i j ≤ mixedBit r := diff_le_mixed (he.symm ▸ hi) (he.symm ▸ hj)
      have hX := ih (fun t ht => hd t (by simp [ht]))
      change diff r i j + distance X i j ≤ mixedBit r + mixed X
      omega
  have := matrix_partition X
  omega

end DistanceBounds

/-!
# Sharp ambiguity for four Boolean columns

The number of constant rows can differ by at most floor(n/4) between two
n-row, four-column matrices with the same summaries. Every n attains this
bound. The example also matches the column sums, although the upper bound
uses only distances.
-/

namespace BooleanRows.Four

def total (X : Matrix) :=
  distance X 0 1 + distance X 0 2 + distance X 0 3 +
  distance X 1 2 + distance X 1 3 + distance X 2 3

def Rect (X : Matrix) := ∀ r ∈ X, r.length = 4

def Same (X Y : Matrix) : Prop :=
  (∀ j : Fin 4, columnSum X j = columnSum Y j) ∧
  (∀ i j : Fin 4, distance X i j = distance Y i j)

private theorem rowBounds {r : Row} (h : r.length = 4) :
    3 ≤ total [r] + 3 * constantBit r ∧
    total [r] + 4 * constantBit r ≤ 4 := by
  rcases r with _ | ⟨a,r⟩ <;> simp at h
  rcases r with _ | ⟨b,r⟩ <;> simp at h
  rcases r with _ | ⟨c,r⟩ <;> simp at h
  rcases r with _ | ⟨d,r⟩ <;> simp at h
  subst r
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem total_cons (r : Row) (X : Matrix) :
    total (r :: X) = total [r] + total X := by
  simp [total, distance]
  omega

theorem matrixBounds {X : Matrix} (h : Rect X) :
    3 * X.length ≤ total X + 3 * count X ∧
    total X + 4 * count X ≤ 4 * X.length := by
  induction X with
  | nil => decide
  | cons r X ih =>
    have hr := rowBounds (h r (by simp))
    obtain ⟨hl, hu⟩ := ih (fun t ht => h t (by simp [ht]))
    have hh : count (r :: X) = constantBit r + count X := by simp [count]
    rw [List.length_cons, total_cons, hh]
    omega

private theorem total_eq {X Y : Matrix} (h : Same X Y) : total X = total Y := by
  unfold total
  have h01 := h.2 (0 : Fin 4) 1
  have h02 := h.2 (0 : Fin 4) 2
  have h03 := h.2 (0 : Fin 4) 3
  have h12 := h.2 (1 : Fin 4) 2
  have h13 := h.2 (1 : Fin 4) 3
  have h23 := h.2 (2 : Fin 4) 3
  change distance X 0 1 = distance Y 0 1 at h01
  change distance X 0 2 = distance Y 0 2 at h02
  change distance X 0 3 = distance Y 0 3 at h03
  change distance X 1 2 = distance Y 1 2 at h12
  change distance X 1 3 = distance Y 1 3 at h13
  change distance X 2 3 = distance Y 2 3 at h23
  rw [h01,h02,h03,h12,h13,h23]

/-- Swapping the two matrices gives the reverse inequality as well. -/
theorem ambiguity_le {X Y : Matrix} (hx : Rect X) (hy : Rect Y)
    (hn : X.length = Y.length) (hs : Same X Y) :
    count X ≤ count Y + X.length / 4 := by
  have h₁ := (matrixBounds hx).2
  have h₂ := (matrixBounds hy).1
  have h₃ := total_eq hs
  omega

def evenBlock : Matrix := [[false,false,false,false], [false,true,true,false],
                           [true,false,true,false], [true,true,false,false]]
def oddBlock : Matrix := [[false,false,true,false], [false,true,false,false],
                          [true,false,false,false], [true,true,true,false]]
def zeroRow : Row := [false,false,false,false]

private theorem sameBlock : Same evenBlock oddBlock := by
  constructor <;> decide

private theorem same_append {A B X Y : Matrix} (ha : Same A B) (hx : Same X Y) :
    Same (A ++ X) (B ++ Y) := by
  constructor
  · intro j
    simpa [columnSum] using congr (congrArg Nat.add (ha.1 j)) (hx.1 j)
  · intro i j
    simpa [distance] using congr (congrArg Nat.add (ha.2 i j)) (hx.2 i j)

private theorem same_refl (X : Matrix) : Same X X := ⟨fun _ => rfl, fun _ _ => rfl⟩

def blocks (B : Matrix) : Nat → Matrix
  | 0 => []
  | k+1 => B ++ blocks B k

private theorem blockFacts (k : Nat) :
    Rect (blocks evenBlock k) ∧ Rect (blocks oddBlock k) ∧
    (blocks evenBlock k).length = 4*k ∧ (blocks oddBlock k).length = 4*k ∧
    Same (blocks evenBlock k) (blocks oddBlock k) ∧
    count (blocks evenBlock k) = k ∧ count (blocks oddBlock k) = 0 := by
  induction k with
  | zero => exact ⟨by simp [Rect,blocks],by simp [Rect,blocks],rfl,rfl,same_refl _,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨he,ho, le',lo,hs,ce,co⟩ := ih
    have re : Rect evenBlock := by simp [Rect, evenBlock]
    have ro : Rect oddBlock := by simp [Rect, oddBlock]
    have rc {A B : Matrix} (a : Rect A) (b : Rect B) : Rect (A ++ B) := by
      intro r hr
      exact (List.mem_append.mp hr).elim (a r) (b r)
    have ca (A B : Matrix) : count (A ++ B) = count A + count B := by simp [count]
    refine ⟨rc re he, rc ro ho, ?_, ?_, same_append sameBlock hs, ?_, ?_⟩
    · simp only [blocks, List.length_append, le']; change 4 + 4*k = _; omega
    · simp only [blocks, List.length_append, lo]; change 4 + 4*k = _; omega
    · rw [blocks,ca,ce]; change 1+k=k+1; omega
    · rw [blocks,ca,co]; rfl

/-- For every row count there are two matrices attaining the universal upper bound. -/
theorem ambiguity_attained (n : Nat) :
    ∃ X Y : Matrix, X.length = n ∧ Y.length = n ∧ Rect X ∧ Rect Y ∧
    Same X Y ∧ count X = count Y + n / 4 := by
  let P := List.replicate (n % 4) zeroRow
  have hp : Rect P := by
    intro r hr
    have t := List.eq_of_mem_replicate hr
    subst r
    rfl
  obtain ⟨he,ho,le',lo,hs,ce,co⟩ := blockFacts (n/4)
  have rc {A : Matrix} (h : Rect A) : Rect (A ++ P) := by
    intro r hr
    exact (List.mem_append.mp hr).elim (h r) (hp r)
  have ca (A : Matrix) : count (A ++ P) = count A + count P := by simp [count]
  refine ⟨_, _, ?_, ?_, rc he, rc ho, same_append hs (same_refl P), ?_⟩
  · simp only [List.length_append, le', P, List.length_replicate]; omega
  · simp only [List.length_append, lo, P, List.length_replicate]; omega
  · rw [ca,ca,ce,co]; omega

end BooleanRows.Four

/-! # Distances determine all constant-row counts with at most three rows

Fix an anchor column. For each nonconstant row of one matrix, select one column
where that row differs from the anchor. Restriction to these columns preserves
the count in this matrix and can only increase the count in any other matrix.
With at most three rows all this fits into four columns, where the sharp
quarter-of-the-height bound forces exact agreement.
-/

namespace BooleanRows.Few

def witness (r : Row) : Nat :=
  if (!bit r 0) ∈ r then r.idxOf (!bit r 0) else 0

theorem witness_lt {r : Row} (hr : 0 < r.length) : witness r < r.length := by
  unfold witness
  split <;> rename_i h
  · exact List.idxOf_lt_length_iff.mpr h
  · exact hr

theorem witness_opposite (r : Row) (h : (!bit r 0) ∈ r) : bit r (witness r) = !(bit r 0) := by
  rw [witness, if_pos h]
  have hl := List.idxOf_lt_length_iff.mpr h
  change (r[r.idxOf (!bit r 0)]?).getD false = _
  rw [List.getElem?_eq_getElem hl]
  exact List.getElem_idxOf hl

def pick (idx : List Nat) (r : Row) := idx.map (bit r)
def restrict (idx : List Nat) (X : Matrix) := X.map (pick idx)

/-- Three slots besides the anchor, padded with repeated copies of the anchor. -/
def slots (X : Matrix) := X.map witness ++ List.replicate (3-X.length) 0

theorem all_slots_valid {d : Nat} (hd : 0 < d) {X : Matrix} (hr : ∀ r ∈ X, r.length = d) :
    ∀ j ∈ 0 :: slots X, j < d := by
  intro j hj
  simp only [slots, List.mem_cons, List.mem_append, List.mem_map] at hj
  rcases hj with rfl | ⟨r,hr',rfl⟩ | h
  · exact hd
  · have := witness_lt (r := r) (by simpa [hr r hr'] using hd)
    simpa [hr r hr'] using this
  · have := (List.mem_replicate.mp h).2
    omega

theorem anchor_iff (r : Row) : constantBit r = 1 ↔ (!bit r 0) ∉ r := by
  cases r with
  | nil => decide
  | cons b r =>
    cases b <;> simp [constantBit, bit, List.all_eq_true]

theorem pick_anchor (js : List Nat) (r : Row) : bit (pick (0 :: js) r) 0 = bit r 0 := rfl

theorem pick_const_le {d : Nat} (js : List Nat) (r : Row) (hs : ∀ j ∈ 0 :: js, j < d)
    (hr : r.length = d) : constantBit r ≤ constantBit (pick (0 :: js) r) := by
  have h1 : constantBit r ≤ 1 := Bool.toNat_le _
  by_cases h : constantBit r = 1
  · rw [h]
    apply Nat.le_of_eq
    symm
    apply (anchor_iff _).mpr
    rw [pick_anchor]
    intro hin
    obtain ⟨j,hj,hval⟩ := List.mem_map.mp hin
    have hlt : j < r.length := hr ▸ hs j hj
    have hm : bit r j ∈ r := by simp [bit, List.getElem?_eq_getElem hlt]
    exact (anchor_iff r).mp h (hval ▸ hm)
  · omega

theorem pick_const_eq {d : Nat} (js : List Nat) (r : Row) (hs : ∀ j ∈ 0 :: js, j < d)
    (hr : r.length = d) (hw : witness r ∈ 0 :: js) :
    constantBit r = constantBit (pick (0 :: js) r) := by
  have hle := pick_const_le js r hs hr
  have hb : constantBit (pick (0 :: js) r) ≤ 1 := Bool.toNat_le _
  by_cases h : constantBit r = 1
  · omega
  · have hmem : (!bit r 0) ∈ r := by
      by_cases hmem : (!bit r 0) ∈ r
      · exact hmem
      · exact (h ((anchor_iff r).mpr hmem)).elim
    have hbad : (!bit (pick (0 :: js) r) 0) ∈ pick (0 :: js) r :=
      List.mem_map.mpr ⟨witness r, hw, witness_opposite r hmem⟩
    have hzero : constantBit (pick (0 :: js) r) ≠ 1 := fun he => (anchor_iff _).mp he hbad
    omega

theorem restricted_count_ge {d : Nat} {X : Matrix} {js : List Nat} (hs : ∀ j ∈ 0 :: js, j < d)
    (hr : ∀ r ∈ X, r.length = d) : count X ≤ count (restrict (0 :: js) X) := by
  induction X with
  | nil => exact Nat.le_refl 0
  | cons r X ih =>
    have hlocal := pick_const_le js r hs (hr r (by simp))
    have hrec := ih (fun t ht => hr t (by simp [ht]))
    exact Nat.add_le_add hlocal hrec

theorem restricted_count_eq {d : Nat} {X : Matrix} {js : List Nat} (hs : ∀ j ∈ 0 :: js, j < d)
    (hr : ∀ r ∈ X, r.length = d) (hw : ∀ r ∈ X, witness r ∈ 0 :: js) :
    count X = count (restrict (0 :: js) X) := by
  induction X with
  | nil => rfl
  | cons r X ih =>
    have hlocal := pick_const_eq js r hs (hr r (by simp)) (hw r (by simp))
    have hrec := ih (fun t ht => hr t (by simp [ht])) (fun t ht => hw t (by simp [ht]))
    change constantBit r + count X = constantBit (pick _ r) + count (restrict _ X)
    rw [hlocal,hrec]

theorem distance_restrict (idx : List Nat) (X : Matrix) (i j : Nat)
    (hi : i < idx.length) (hj : j < idx.length) :
    distance (restrict idx X) i j = distance X idx[i] idx[j] := by
  simp [distance, restrict, List.map_map, Function.comp_def, distanceBit, bit, pick,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]

private theorem count_ge (X Y : Matrix) (d : Nat) (hd : 0 < d) (hn : X.length = Y.length)
    (hn3 : X.length ≤ 3) (hX : ∀ r ∈ X, r.length = d) (hY : ∀ r ∈ Y, r.length = d)
    (hD : ∀ i j, i < d → j < d → distance X i j = distance Y i j) :
    count Y ≤ count X := by
  let idx := 0 :: slots X
  have hidx : idx.length = 4 := by simp [idx,slots]; omega
  have valid := all_slots_valid hd hX
  have xEq : count X = count (restrict idx X) := restricted_count_eq valid hX (by
    intro r hr; simp [slots, List.mem_map.mpr ⟨r,hr,rfl⟩])
  have yLe : count Y ≤ count (restrict idx Y) := restricted_count_ge valid hY
  have rect (Z : Matrix) : Four.Rect (restrict idx Z) := by
    intro r hr
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    simp [pick,hidx]
  have DE (i j : Nat) (hi : i < 4) (hj : j < 4) :
      distance (restrict idx X) i j = distance (restrict idx Y) i j := by
    have hi' : i < idx.length := hidx ▸ hi
    have hj' : j < idx.length := hidx ▸ hj
    rw [distance_restrict _ _ _ _ hi' hj', distance_restrict _ _ _ _ hi' hj']
    exact hD _ _ (valid _ (List.getElem_mem hi')) (valid _ (List.getElem_mem hj'))
  have tot : Four.total (restrict idx X) = Four.total (restrict idx Y) := by
    unfold Four.total
    rw [DE 0 1 (by decide) (by decide), DE 0 2 (by decide) (by decide),
      DE 0 3 (by decide) (by decide), DE 1 2 (by decide) (by decide),
      DE 1 3 (by decide) (by decide), DE 2 3 (by decide) (by decide)]
  obtain ⟨hx1,hx2⟩ := Four.matrixBounds (rect X)
  obtain ⟨hy1,hy2⟩ := Four.matrixBounds (rect Y)
  simp only [restrict,List.length_map] at hx1 hx2 hy1 hy2
  change 3 * X.length ≤ Four.total (restrict idx X) + 3 * count (restrict idx X) at hx1
  change Four.total (restrict idx Y) + 4 * count (restrict idx Y) ≤ 4 * Y.length at hy2
  omega

/-- With at most three rows and any number of columns, distances alone
determine the exact number of constant rows. -/
theorem determined_up_to_three_rows (d : Nat) (X Y : Matrix) (hn : X.length = Y.length)
    (hn3 : X.length ≤ 3) (hX : ∀ r ∈ X, r.length = d) (hY : ∀ r ∈ Y, r.length = d)
    (hD : ∀ i j, i < d → j < d → distance X i j = distance Y i j) :
    count X = count Y := by
  by_cases h : 0 < d
  · exact Nat.le_antisymm (count_ge Y X d h hn.symm (hn ▸ hn3) hY hX
      (fun i j hi hj => (hD i j hi hj).symm)) (count_ge X Y d h hn hn3 hX hY hD)
  · have hd : d = 0 := by omega
    rw [count_short X (fun r hr => by simp [hX r hr,hd]),
      count_short Y (fun r hr => by simp [hY r hr,hd]),hn]

private theorem columnSum_restrict (idx : List Nat) (X : Matrix) (i : Nat)
    (hi : i < idx.length) : columnSum (restrict idx X) i = columnSum X idx[i] := by
  simp [columnSum, restrict, List.map_map, Function.comp_def, bit, pick, List.getElem?_eq_getElem hi]

/-- At every height and width of at least four there are indistinguishable
matrices with different constant-row counts. The witnesses match column sums
as well as distances, and differ by at least floor(n/4). -/
theorem ambiguous_of_four_le (n d : Nat) (hn : 4 ≤ n) (hd : 4 ≤ d) :
    ∃ X Y : Matrix, X.length = n ∧ Y.length = n ∧
      (∀ r ∈ X, r.length = d) ∧ (∀ r ∈ Y, r.length = d) ∧
      (∀ j, j < d → columnSum X j = columnSum Y j) ∧
      (∀ i j, i < d → j < d → distance X i j = distance Y i j) ∧
      count X = count Y + n / 4 ∧ count X ≠ count Y := by
  obtain ⟨A,B,ha,hb,rA,rB,same,gap⟩ := Four.ambiguity_attained n
  let js := [1,2,3] ++ List.replicate (d-4) 0
  let idx := 0 :: js
  have size : idx.length = d := by simp [idx,js]; omega
  have valid : ∀ j ∈ idx, j < 4 := by
    intro j hj
    simp [idx,js] at hj
    omega
  have rect (Z : Matrix) : ∀ r ∈ restrict idx Z, r.length = d := by
    intro r hr
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    simp [pick,size]
  have ceq (Z : Matrix) (hz : Four.Rect Z) : count Z = count (restrict idx Z) := by
    apply restricted_count_eq valid hz
    intro r hr
    have h := witness_lt (r := r) (by rw [hz r hr]; decide)
    rw [hz r hr] at h
    simp [js]
    omega
  refine ⟨restrict idx A,restrict idx B,by simp [restrict,ha],by simp [restrict,hb],
      rect A,rect B,?_,?_,?_,?_⟩
  · intro i hi
    have hlt : i < idx.length := size ▸ hi
    rw [columnSum_restrict _ _ _ hlt,columnSum_restrict _ _ _ hlt]
    exact same.1 ⟨idx[i],valid _ (List.getElem_mem hlt)⟩
  · intro i j hi hj
    have hi' : i < idx.length := size ▸ hi
    have hj' : j < idx.length := size ▸ hj
    rw [distance_restrict _ _ _ _ hi' hj',distance_restrict _ _ _ _ hi' hj']
    exact same.2 ⟨idx[i],valid _ (List.getElem_mem hi')⟩ ⟨idx[j],valid _ (List.getElem_mem hj')⟩
  · rwa [←ceq A rA,←ceq B rB]
  · rw [←ceq A rA,←ceq B rB]; omega

/-- Complete classification of the dimensions for which the supplied
statistics always determine the number of constant rows. -/
theorem determined_dimensions_iff (n d : Nat) :
    (∀ X Y : Matrix, X.length = n → Y.length = n →
      (∀ r ∈ X, r.length = d) → (∀ r ∈ Y, r.length = d) →
      (∀ j, j < d → columnSum X j = columnSum Y j) →
      (∀ i j, i < d → j < d → distance X i j = distance Y i j) → count X = count Y)
      ↔ n ≤ 3 ∨ d ≤ 3 := by
  constructor
  · intro h
    by_cases hn : n ≤ 3
    · exact Or.inl hn
    by_cases hd : d ≤ 3
    · exact Or.inr hd
    obtain ⟨X,Y,hx,hy,rx,ry,hs,hD,_,hne⟩ := ambiguous_of_four_le n d (by omega) (by omega)
    exact (hne (h X Y hx hy rx ry hs hD)).elim
  · intro h X Y hx hy rx ry _ hD
    rcases h with hn | hd
    · exact determined_up_to_three_rows d X Y (hx.trans hy.symm) (hx ▸ hn) rx ry hD
    · exact determined_up_to_three d hd X Y rx ry (hx.trans hy.symm) hD

end BooleanRows.Few

/-!
# Uniform layers of the Boolean cube

A layer lists the binary rows of a prescribed weight. Integer residual weights
make the Pascal recurrence uniform at the boundary. Fixing one coordinate
removes one free bit. Fixing two different coordinates removes two free bits.
-/
namespace UniformLayers
open BooleanRows

def pre (b : Bool) (A : Matrix) := A.map (b :: ·)

def words : Nat → Int → Matrix
  | 0, s => if s = 0 then [[]] else []
  | d+1, s => pre false (words d s) ++ pre true (words d (s-1))

def layer (d k : Nat) := words d k

theorem words_spec (d : Nat) (s : Int) (r : Row) :
    r ∈ words d s ↔ r.length = d ∧ (r.count true : Int) = s := by
  induction d generalizing r s with
  | zero =>
    cases r <;> by_cases hs : s=0 <;> simp_all [words] <;> omega
  | succ d ih =>
    cases r with
    | nil => simp [words, pre]
    | cons b r =>
      cases b <;> simp [words, pre, ih] <;> omega

theorem row_spec {d k : Nat} {r : Row} (hr : r ∈ layer d k) :
    r.length = d ∧ r.count true = k := by
  obtain ⟨h1,h2⟩ := (words_spec ..).mp hr
  exact ⟨h1, by omega⟩

theorem positive (d k : Nat) (h : k ≤ d) : 0 < (layer d k).length := by
  let r := List.replicate k true ++ List.replicate (d-k) false
  have hr : r ∈ layer d k := by
    apply (words_spec ..).mpr
    simp [r, List.count_replicate]; omega
  exact List.length_pos_of_mem hr

private theorem len_succ (d : Nat) (k : Int) :
    (words (d+1) k).length = (words d k).length + (words d (k-1)).length := by
  simp [words, pre]

private theorem step_words (d : Nat) (k : Int) : words (d+1) k =
    pre false (words d k) ++ pre true (words d (k-1)) := rfl

private theorem ft (l : List α) : l.filter (fun _ => true) = l := by
  induction l <;> simp_all
private theorem ff (l : List α) : l.filter (fun _ => false) = [] := by
  induction l <;> simp_all

def hits (f : Row → Bool) (A : Matrix) : Nat := (A.filter f).length
private theorem hits_pre (f : Row → Bool) (b : Bool) (A : Matrix) :
    hits f (pre b A) = hits (fun r => f (b::r)) A := by
  simp [hits, pre, List.filter_map, Function.comp_def]
private theorem hits_add (f : Row → Bool) (A B : Matrix) :
    hits f (A ++ B) = hits f A + hits f B := by simp [hits]

def matchAt (i : Nat) (b : Bool) (r : Row) := bit r i == b

private theorem mark_one (d : Nat) (k : Int) (i : Nat) (hi : i < d+1) (b : Bool) :
    hits (matchAt i b) (words (d+1) k) = (words d (k - b.toNat)).length := by
  induction d generalizing i k with
  | zero =>
    have h : i=0 := by omega
    subst i
    rw [step_words, hits_add, hits_pre, hits_pre]
    cases b <;> simp [matchAt, hits, bit, ff, ft]
  | succ d ih =>
    cases i with
    | zero =>
      rw [step_words, hits_add, hits_pre, hits_pre]
      cases b <;> simp [matchAt, hits, bit, ff, ft]
    | succ i =>
      rw [step_words, hits_add, hits_pre, hits_pre]
      change hits (matchAt i b) (words (d+1) k) + hits (matchAt i b) (words (d+1) (k-1)) = _
      rw [ih k i (by omega), ih (k-1) i (by omega), len_succ]
      have e : k - 1 - (b.toNat:Int) = k - b.toNat - 1 := by omega
      rw [e]

def both (i j : Nat) (b c : Bool) (r : Row) := matchAt i b r && matchAt j c r

private theorem mark_two (d : Nat) (k : Int) (i j : Nat) (hij : i < j) (hj : j < d+2)
    (b c : Bool) :
    hits (both i j b c) (words (d+2) k) = (words d (k - b.toNat - c.toNat)).length := by
  induction d generalizing i j k with
  | zero =>
    have hi : i=0 := by omega
    have hj' : j=1 := by omega
    subst i; subst j
    rw [show 0+2=1+1 by decide, step_words, hits_add, hits_pre, hits_pre]
    cases b <;> simp [both, matchAt, bit, hits, ff] <;>
      exact mark_one 0 _ 0 (by decide) c
  | succ d ih =>
    cases i with
    | zero =>
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [show d+1+2=d+2+1 by omega, step_words, hits_add, hits_pre, hits_pre]
      cases b <;> simp [both, matchAt, bit, hits, ff] <;>
        exact mark_one (d+1) _ j (by omega) c
    | succ i =>
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [show d+1+2=d+2+1 by omega, step_words, hits_add, hits_pre, hits_pre]
      change hits (both i j b c) (words (d+2) k) + hits (both i j b c) (words (d+2) (k-1)) = _
      rw [ih k i j (by omega) (by omega), ih (k-1) i j (by omega) (by omega), len_succ]
      have e : k-1-b.toNat-c.toNat = k-b.toNat-c.toNat-1 := by omega
      rw [e]

private theorem dist_split (A : Matrix) (i j : Nat) :
    distance A i j = hits (both i j true false) A + hits (both i j false true) A := by
  induction A with
  | nil => rfl
  | cons r A ih =>
    have h : distanceBit r i j =
        (both i j true false r).toNat + (both i j false true r).toNat := by
      unfold distanceBit both matchAt
      cases bit r i <;> cases bit r j <;> rfl
    change distanceBit r i j + distance A i j = _
    rw [h,ih]
    simp only [hits, List.filter_cons]
    cases both i j true false r <;> cases both i j false true r <;> simp <;> omega

private theorem dist_symm (A : Matrix) (i j : Nat) : distance A i j = distance A j i := by
  simp [distance, distanceBit, bne_comm]

theorem uniform (d k i j : Nat) (hi : i < d) (hj : j < d) (hne : i ≠ j) :
    distance (layer d k) i j = distance (layer d k) 0 1 := by
  have hd : 2 ≤ d := by omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hd
  have he : d = t+2 := by omega
  clear ht
  subst d
  have aux : ∀ a b, a<b → b<t+2 → distance (layer (t+2) k) a b =
      (words t ((k:Int)-1)).length + (words t ((k:Int)-1)).length := by
    intro a b hab hb
    rw [dist_split]
    unfold layer
    rw [mark_two t _ _ _ hab hb true false, mark_two t _ _ _ hab hb false true]
    simp
  rw [aux 0 1 (by omega) (by omega)]
  rcases Nat.lt_or_gt_of_ne hne with h|h
  · exact aux i j h hj
  · rw [dist_symm]; exact aux j i h hi

end UniformLayers

/-! # Constructing matrices with matching summaries from uniform blocks -/

namespace UniformScale

open BooleanRows

/-- Repeat a whole matrix k times. -/
def copies : Nat → Matrix → Matrix
  | 0, _ => []
  | k+1, X => X ++ copies k X

@[simp] theorem copies_length (k : Nat) (X : Matrix) : (copies k X).length = k * X.length := by
  induction k <;> simp_all [copies, Nat.succ_mul, Nat.add_comm]

theorem copies_width {d : Nat} {X : Matrix} (h : ∀ r ∈ X, r.length = d) (k : Nat) :
    ∀ r ∈ copies k X, r.length = d := by
  induction k with
  | zero => simp [copies]
  | succ k ih => simpa [copies] using fun r (hr : r ∈ X ∨ r ∈ copies k X) => hr.elim (h r) (ih r)

private theorem sum_copies (k : Nat) (X : Matrix) (f : Row → Nat) :
    ((copies k X).map f).sum = k * (X.map f).sum := by
  induction k <;> simp_all [copies, List.sum_append, Nat.succ_mul, Nat.add_comm]

@[simp] theorem copies_column (k) (X : Matrix) (j) :
    columnSum (copies k X) j = k * columnSum X j := sum_copies k X _
@[simp] theorem copies_distance (k) (X : Matrix) (i j) :
    distance (copies k X) i j = k * distance X i j := sum_copies k X _
@[simp] theorem copies_count (k) (X : Matrix) :
    count (copies k X) = k * count X := sum_copies k X _

/-- One all-zero row and one all-one row. -/
def pad (d : Nat) : Matrix := [List.replicate d false, List.replicate d true]

@[simp] theorem pad_length (d : Nat) : (pad d).length = 2 := rfl

theorem pad_width (d : Nat) : ∀ r ∈ pad d, r.length = d := by
  simp [pad]

private theorem replicate_bit (d j : Nat) (hj : j < d) (b : Bool) :
    bit (List.replicate d b) j = b := by simp [bit,hj]

theorem pad_column {d j : Nat} (hj : j < d) : columnSum (pad d) j = 1 := by
  simp [pad, columnSum, replicate_bit d j hj]

theorem pad_distance {d i j : Nat} (hi : i < d) (hj : j < d) :
    distance (pad d) i j = 0 := by
  simp [pad, distance, distanceBit, replicate_bit d i hi, replicate_bit d j hj]

private theorem constant_replicate (d : Nat) (b : Bool) :
    constantBit (List.replicate d b) = 1 := by
  cases d <;> cases b <;> simp [constantBit, List.replicate_succ]

@[simp] theorem pad_count (d : Nat) : count (pad d) = 2 := by
  simp [pad,count,constant_replicate]

/-- The two matrices have equal column and distance statistics. The first has
no constant rows and the second attains the sharp upper bound on ambiguity. -/
theorem attain {d a b u v M : Nat} (A B : Matrix)
    (wA : ∀ r ∈ A, r.length = d) (wB : ∀ r ∈ B, r.length = d)
    (lA : A.length = 2*a) (lB : B.length = 2*b)
    (zA : count A = 0) (zB : count B = 0)
    (cA : ∀ j < d, columnSum A j = a) (cB : ∀ j < d, columnSum B j = b)
    (pA : ∀ i < d, ∀ j < d, i ≠ j → distance A i j = u)
    (pB : ∀ i < d, ∀ j < d, i ≠ j → distance B i j = v)
    (leSize : u*b ≤ v*a) (tight : M*(u*b) = (d-1)*(v*a)) :
    ∃ X Y : Matrix,
      X.length = 2*(v*a) ∧ Y.length = X.length ∧
      (∀ r ∈ X, r.length = d) ∧ (∀ r ∈ Y, r.length = d) ∧
      (∀ j < d, columnSum X j = columnSum Y j) ∧
      (∀ i < d, ∀ j < d, distance X i j = distance Y i j) ∧
      count X = 0 ∧ count Y = 2*(v*a-u*b) ∧
      M * count Y + (d-1) * X.length = M * X.length := by
  let k := v*a-u*b
  let X := copies v A
  let Y := copies u B ++ copies k (pad d)
  have eqk : k+u*b = v*a := Nat.sub_add_cancel leSize
  have diag (Z : Matrix) (i : Nat) : distance Z i i = 0 := by
    induction Z with
    | nil => rfl
    | cons x xs ih => change distanceBit x i i + distance xs i i = 0; simp [ih, distanceBit]
  have hx : X.length = 2*(v*a) := by simp [X,lA,Nat.mul_left_comm]
  have hy : Y.length = X.length := by
    simp only [Y,List.length_append,copies_length,lB,pad_length,hx]
    calc
      u*(2*b)+k*2 = 2*(k+u*b) := by grind
      _ = _ := by rw [eqk]
  have hc : count Y = 2*k := by
    change ((copies u B ++ copies k (pad d)).map constantBit).sum = 2*k
    rw [List.map_append,List.sum_append]
    change count (copies u B) + count (copies k (pad d)) = 2*k
    simp [zB,Nat.mul_comm]
  refine ⟨X,Y,hx,hy,copies_width wA v,?_,?_,?_,by simp [X,zA],hc,?_⟩
  · intro r hr
    exact (List.mem_append.mp hr).elim (copies_width wB u r) (copies_width (pad_width d) k r)
  · intro j hj
    change columnSum (copies v A) j = ((copies u B ++ copies k (pad d)).map _).sum
    rw [List.map_append,List.sum_append]
    change columnSum (copies v A) j = columnSum (copies u B) j + columnSum (copies k (pad d)) j
    simp [cA j hj,cB j hj,pad_column hj]
    omega
  · intro i hi j hj
    by_cases e : i=j
    · subst j; simp [diag]
    · change distance (copies v A) i j = ((copies u B ++ copies k (pad d)).map _).sum
      rw [List.map_append,List.sum_append]
      change distance (copies v A) i j = distance (copies u B) i j + distance (copies k (pad d)) i j
      simp [pA i hi j hj e,pB i hi j hj e,pad_distance hi hj,Nat.mul_comm]
  · rw [hc,hx]
    calc
      M*(2*k)+(d-1)*(2*(v*a)) = 2*(M*k + (d-1)*(v*a)) := by grind
      _ = 2*(M*(k+u*b)) := by rw [←tight,Nat.mul_add M k (u*b)]
      _ = M*(2*(v*a)) := by rw [eqk]; grind
end UniformScale

namespace UniformScale

open BooleanRows

/-- Adjoin the bitwise complement of every row. -/
def symm (Z : Matrix) : Matrix := Z ++ Z.map (fun r => r.map Bool.not)

@[simp] theorem symm_length (Z : Matrix) : (symm Z).length = 2*Z.length := by
  simp [symm, Nat.two_mul]

theorem symm_width {Z : Matrix} {d : Nat} (h : ∀ r ∈ Z, r.length = d) :
    ∀ r ∈ symm Z, r.length = d := by
  intro r hr
  rcases List.mem_append.mp hr with hl|hr
  · exact h r hl
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    simpa using h s hs

private theorem not_bit {r : Row} {j : Nat} (hj : j < r.length) :
    bit (r.map Bool.not) j = !(bit r j) := by
  simp [bit,hj]

private theorem columnSymmAux (Z : Matrix) (j : Nat) (h : ∀ r ∈ Z, j < r.length) :
    columnSum Z j + columnSum (Z.map (fun r => r.map Bool.not)) j = Z.length := by
  induction Z with
  | nil => rfl
  | cons r Z ih =>
    have hz := ih (fun s hs => h s (by simp [hs]))
    have hr := not_bit (h r (by simp))
    change ((bit r j).toNat + columnSum Z j) + ((bit (r.map Bool.not) j).toNat + columnSum (Z.map (fun r => r.map Bool.not)) j) = Z.length+1
    rw [hr]
    cases bit r j <;> simp only [Bool.not_false,Bool.not_true,Bool.toNat_false,Bool.toNat_true] <;> omega

theorem symm_column {Z : Matrix} {d : Nat} (h : ∀ r ∈ Z, r.length = d) {j : Nat} (hj : j < d) :
    columnSum (symm Z) j = Z.length := by
  simpa [symm,columnSum,List.sum_append] using
    columnSymmAux Z j (fun r hr => (h r hr) ▸ hj)

private theorem distComplement (Z : Matrix) (i j : Nat) (h : ∀ r ∈ Z, i < r.length ∧ j < r.length) :
    distance (Z.map (fun r => r.map Bool.not)) i j = distance Z i j := by
  induction Z with
  | nil => rfl
  | cons r Z ih =>
    have hz := ih (fun s hs => h s (by simp [hs]))
    have hr := h r (by simp)
    change distanceBit (r.map Bool.not) i j + _ = distanceBit r i j + _
    rw [show distanceBit (r.map Bool.not) i j = distanceBit r i j by
      simp only [distanceBit,not_bit hr.1,not_bit hr.2]
      cases bit r i <;> cases bit r j <;> rfl]
    exact congrArg (_ + ·) hz

theorem symm_distance {Z : Matrix} {d : Nat} (h : ∀ r ∈ Z, r.length = d)
    {i j : Nat} (hi : i < d) (hj : j < d) : distance (symm Z) i j = 2*distance Z i j := by
  have hn := distComplement Z i j (fun r hr => (h r hr) ▸ ⟨hi,hj⟩)
  change ((Z ++ _).map _).sum = _
  rw [List.map_append,List.sum_append]
  change distance Z i j + distance (Z.map (fun r => r.map Bool.not)) i j = _
  rw [hn,Nat.two_mul]

private theorem not_constant (r : Row) : constantBit (r.map Bool.not) = constantBit r := by
  cases r with
  | nil => rfl
  | cons b r => cases b <;> simp [constantBit,Function.comp_def]

@[simp] theorem symm_count (Z : Matrix) : count (symm Z) = 2*count Z := by
  simp [symm,count,List.sum_append,Nat.two_mul,Function.comp_def,not_constant]

end UniformScale

namespace UniformScale
open BooleanRows

/-- Any positive-size equality example gives equality examples with arbitrarily
many rows in exactly the same dimension. -/
theorem amplify {d M : Nat} (X Y : Matrix) (pos : 0 < X.length) (len : Y.length = X.length)
    (wX : ∀ r ∈ X, r.length = d) (wY : ∀ r ∈ Y, r.length = d)
    (cols : ∀ j < d, columnSum X j = columnSum Y j)
    (dist : ∀ i < d, ∀ j < d, distance X i j = distance Y i j)
    (zero : count X = 0) (sharp : M*count Y + (d-1)*X.length = M*X.length)
    (N : Nat) :
    ∃ A B : Matrix, N < A.length ∧ B.length = A.length ∧
      (∀ r ∈ A, r.length = d) ∧ (∀ r ∈ B, r.length = d) ∧
      (∀ j < d, columnSum A j = columnSum B j) ∧
      (∀ i < d, ∀ j < d, distance A i j = distance B i j) ∧
      count A = 0 ∧ M*count B + (d-1)*A.length = M*A.length := by
  let k := N+1
  refine ⟨copies k X,copies k Y,?_,by simp [len],copies_width wX k,copies_width wY k,
    fun j hj => by simp [cols j hj],fun i hi j hj => by simp [dist i hi j hj],by simp [zero],?_⟩
  · rw [copies_length]
    have h := Nat.mul_le_mul_left k (show 1 ≤ X.length from pos)
    simp only [Nat.mul_one] at h
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h
  · simp only [copies_count,copies_length]
    calc
      M*(k*count Y)+(d-1)*(k*X.length) = k*(M*count Y + (d-1)*X.length) := by grind
      _ = M*(k*X.length) := by rw [sharp]; grind
end UniformScale

/-!
# Equality cases for the uniform bound at every width

This development double-counts column pairs in constant-weight layers.
-/
namespace GeneralSharp

open BooleanRows
open DistanceBounds (pairs sumN capacity)

theorem sumN_value (d v : Nat) (f : Nat → Nat) (h : ∀ i < d, f i = v) :
    sumN d f = d * v := by
  induction d generalizing f with
  | zero => simp [sumN]
  | succ d ih =>
    rw [sumN, h 0 (by omega), ih (fun i => f (i+1)) (by intro i hi; apply h; omega), Nat.succ_mul]
    omega

def numPairs : Nat → Nat
  | 0 => 0
  | d+1 => d + numPairs d

theorem numPairs_pos {d : Nat} (hd : 2 ≤ d) : 0 < numPairs d := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hd
  change 0 < (j+1) + numPairs (j+1)
  omega

theorem pairs_value (d e : Nat) (f : Nat → Nat → Nat)
    (hf : ∀ i j, i < j → j < d → f i j = e) : pairs d f = numPairs d * e := by
  induction d generalizing f with
  | zero => simp [pairs, numPairs]
  | succ d ih =>
    rw [pairs, sumN_value d e _ (by intro i hi; apply hf <;> omega),
      ih _ (by intro i j h1 h2; apply hf <;> omega), numPairs, Nat.add_mul]

theorem matrix_layer_distance (X : Matrix) (d k : Nat)
    (hd : ∀ r ∈ X, r.length = d) (hk : ∀ r ∈ X, r.count true = k) :
    pairs d (distance X) = X.length * ((d-k)*k) := by
  induction X with
  | nil => change pairs d (fun _ _ => 0) = 0 * _; simp
  | cons r X ih =>
    have hr := hd r (by simp)
    have hw := hk r (by simp)
    have hh := DistanceBounds.length_counts r
    have hz : r.count false = d-k := by omega
    have hP := DistanceBounds.pairs_row r
    rw [hr,hw,hz] at hP
    have hX := ih (by intro t ht; exact hd _ (by simp [ht])) (by intro t ht; exact hk _ (by simp [ht]))
    change pairs d (fun i j => DistanceBounds.diff r i j + distance X i j) = (X.length+1) * _
    rw [DistanceBounds.pairs_add, hP, hX, Nat.succ_mul]
    omega

theorem layer_no_constants (X : Matrix) (d k : Nat)
    (hd : ∀ r ∈ X, r.length = d) (hk : ∀ r ∈ X, r.count true = k) (hp : 0 < k) (hq : k < d) :
    count X = 0 := by
  induction X with
  | nil => rfl
  | cons r X ih =>
    have hr := hd r (by simp)
    have hw := hk r (by simp)
    have hh := DistanceBounds.length_counts r
    have hz : r.count false ≠ 0 := by omega
    have hn : r.count true ≠ 0 := by omega
    have hM : DistanceBounds.mixedBit r = 1 := by simp [DistanceBounds.mixedBit, hz, hn]
    have hP := DistanceBounds.row_partition r
    have hnot : DistanceBounds.constantBit r = 0 := by omega
    have hX := ih (by intro t ht; exact hd _ (by simp [ht])) (by intro t ht; exact hk _ (by simp [ht]))
    change DistanceBounds.constantBit r + count X = 0
    omega

theorem capacity_middle (d : Nat) : capacity d = (d-(d/2))*(d/2) := by
  have h : d = (d/2)*2 ∨ d = (d/2)*2+1 := by omega
  generalize d/2 = k at *
  rcases h with h | h
  · rw [h]
    unfold capacity
    have hz : k*2-k = k := by omega
    rw [hz]
    have he : k*2*(k*2) = k*k*4 := by grind
    simp [he]
  · rw [h]
    unfold capacity
    have hz : k*2+1-k = k+1 := by omega
    rw [hz]
    have he : (k*2+1)*(k*2+1) = ((k+1)*k)*4+1 := by grind
    rw [he]
    omega

theorem small_le_capacity (d : Nat) (hd : 2 ≤ d) : d-1 ≤ capacity d := by
  rw [capacity_middle]
  have hp : 0 < d/2 := by omega
  have hq : 0 < d-d/2 := by omega
  have hadd : d/2 + (d-d/2) = d := by omega
  generalize d/2 = a at *
  generalize d-a = b at *
  have hh : a+b = d := by omega
  cases a with
  | zero => omega
  | succ a => cases b with
    | zero => omega
    | succ b => simp only [Nat.succ_mul,Nat.mul_succ]; omega

theorem layer_double_count (X : Matrix) (d k e : Nat)
    (hd : ∀ r ∈ X, r.length = d) (hk : ∀ r ∈ X, r.count true = k)
    (he : ∀ i j, i < j → j < d → distance X i j = e) :
    numPairs d * e = X.length * ((d-k)*k) :=
  (pairs_value d e _ he).symm.trans (matrix_layer_distance X d k hd hk)

private theorem scale_parameters {d a b e f : Nat} (hd : 2 ≤ d) (ha : 0 < a) (hb : 0 < b)
    (h1 : numPairs d * e = a * (d-1)) (h2 : numPairs d * f = b * capacity d) :
    (2*e)*b ≤ (2*f)*a ∧
    capacity d * ((2*e)*b) = (d-1)*((2*f)*a) ∧ 0 < 2*((2*f)*a) := by
  have hp := numPairs_pos hd
  have hq := small_le_capacity d hd
  have hM : 0 < capacity d := by omega
  have he : 0 < f := by
    have ht := Nat.mul_pos hb hM
    cases f with
    | zero => simp only [Nat.mul_zero] at h2; omega
    | succ => omega
  have heq : numPairs d * (capacity d * ((2*e)*b)) = numPairs d * ((d-1)*((2*f)*a)) := by
    calc
      _ = b * capacity d * (2 * (numPairs d * e)) := by ac_rfl
      _ = (a * (d-1)) * (2 * (numPairs d * f)) := by rw [h1,h2]; ac_rfl
      _ = _ := by ac_rfl
  have het := Nat.eq_of_mul_eq_mul_left hp heq
  have ht : (d-1) * ((2*f)*a) ≤ capacity d * ((2*f)*a) := Nat.mul_le_mul_right _ hq
  refine ⟨Nat.le_of_mul_le_mul_left (by rw [het]; exact ht) hM, het, ?_⟩
  exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (by decide) he) ha)

/-- Equality in the ambiguity bound, including equality of every individual
reported summary. The first matrix has zero constant rows. -/
def SharpWitness (d : Nat) (X Y : Matrix) : Prop :=
  0 < X.length ∧ Y.length = X.length ∧
  (∀ r ∈ X, r.length = d) ∧ (∀ r ∈ Y, r.length = d) ∧
  (∀ j < d, columnSum X j = columnSum Y j) ∧
  (∀ i < d, ∀ j < d, distance X i j = distance Y i j) ∧
  count X = 0 ∧ capacity d * count Y + (d-1)*X.length = capacity d * X.length

theorem attain_from_layers (d : Nat) (hd : 2 ≤ d)
    (F : Nat → Matrix)
    (spec : ∀ k, ∀ r ∈ F k, r.length = d ∧ r.count true = k)
    (pos : ∀ k, k ≤ d → 0 < (F k).length)
    (uniform : ∀ k i j, i < d → j < d → i ≠ j → distance (F k) i j = distance (F k) 0 1) :
    ∃ X Y : Matrix, SharpWitness d X Y := by
  let t := d/2
  have ht : 0 < t := by dsimp [t]; omega
  have htd : t < d := by dsimp [t]; omega
  let e (k : Nat) := distance (F k) 0 1
  have rect (k : Nat) : ∀ r ∈ F k, r.length = d := fun r hr => (spec k r hr).1
  have weight (k : Nat) : ∀ r ∈ F k, r.count true = k := fun r hr => (spec k r hr).2
  have end_count (k) (h1 : 0 < k) (h2 : k < d) : count (UniformScale.symm (F k)) = 0 := by
    rw [UniformScale.symm_count, layer_no_constants _ _ k (rect k) (weight k) h1 h2]
  have pA (k) : ∀ i < d, ∀ j < d, i ≠ j →
      distance (UniformScale.symm (F k)) i j = 2*e k := by
    intro i hi j hj hn
    rw [UniformScale.symm_distance (rect k) hi hj, uniform k i j hi hj hn]
  have calcPairs k : numPairs d * e k = (F k).length * ((d-k)*k) :=
    layer_double_count _ _ _ _ (rect k) (weight k)
      (fun i j hij hj => uniform k i j (by omega) hj (by omega))
  have he : numPairs d * e 1 = (F 1).length * (d-1) := by simpa using calcPairs 1
  have hf : numPairs d * e t = (F t).length * capacity d := by
    rw [capacity_middle]
    exact calcPairs t
  obtain ⟨hle,htight,hpos⟩ := scale_parameters hd (pos 1 (by omega)) (pos t (by omega)) he hf
  obtain ⟨X,Y,hX,hY,hRX,hRY,hcols,hpairs,hzero,_,hEq⟩ :=
    UniformScale.attain (UniformScale.symm (F 1)) (UniformScale.symm (F t))
      (UniformScale.symm_width (rect 1)) (UniformScale.symm_width (rect t))
      (UniformScale.symm_length _) (UniformScale.symm_length _)
      (end_count 1 (by decide) (by omega)) (end_count t ht htd)
      (fun _ hj => UniformScale.symm_column (rect _) hj)
      (fun _ hj => UniformScale.symm_column (rect _) hj)
      (pA 1) (pA t) hle htight
  exact ⟨X,Y,by rw [hX]; exact hpos,hY,hRX,hRY,hcols,hpairs,hzero,hEq⟩

/-- Repeating a sharp example preserves equality and both summaries. -/
theorem repeat_witness {d : Nat} {X Y : Matrix} (h : SharpWitness d X Y) (s : Nat)
    (hs : 0 < s) : SharpWitness d (UniformScale.copies s X) (UniformScale.copies s Y) := by
  obtain ⟨hp,hlen,hX,hY,hc,hD,h0,hE⟩ := h
  refine ⟨?_,?_,UniformScale.copies_width hX _,UniformScale.copies_width hY _,?_,?_,?_,?_⟩
  · simpa using Nat.mul_pos hs hp
  · simp [hlen]
  · intro j hj; simp [hc j hj]
  · intro i hi j hj; simp [hD i hi j hj]
  · simp [h0]
  · simp only [UniformScale.copies_count, UniformScale.copies_length]
    calc
      _ = s * (capacity d * count Y + (d-1) * X.length) := by rw [Nat.mul_add]; ac_rfl
      _ = _ := by rw [hE]; ac_rfl

private theorem sumN_congr (d) (f g : Nat → Nat) (h : ∀ i < d, f i = g i) :
    sumN d f = sumN d g := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih =>
    rw [sumN, sumN, h 0 (by omega), ih _ (fun i => g (i+1)) (by intro i hi; apply h; omega)]

private theorem pairs_congr (d) (f g : Nat → Nat → Nat)
    (h : ∀ i j, i < j → j < d → f i j = g i j) : pairs d f = pairs d g := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih =>
    simp only [pairs]
    rw [sumN_congr d _ (fun j => g 0 (j+1)) (by intro i hi; apply h <;> omega),
      ih _ (fun i j => g (i+1) (j+1)) (by intro i j hij hj; apply h <;> omega)]

/-- The upper bound applies to any two matrices for which each actual
off-diagonal column distance agrees. Column sums may also be supplied. -/
theorem sharp_upper (d : Nat) (X Y : Matrix) (hn : X.length = Y.length)
    (hX : ∀ r ∈ X, r.length = d) (hY : ∀ r ∈ Y, r.length = d)
    (hD : ∀ i j, i < j → j < d → distance X i j = distance Y i j) :
    capacity d * (count X - count Y) ≤ (capacity d - (d-1)) * X.length :=
  DistanceBounds.ambiguity X Y d hX hY hn (pairs_congr d _ _ hD)

/-- At every width d≥2 the bound is attained with arbitrarily large numbers of
rows, even when both all column sums and all pairwise distances must agree. -/
theorem sharp_all_widths (d : Nat) (hd : 2 ≤ d) (N : Nat) :
    ∃ X Y : Matrix, N < X.length ∧ SharpWitness d X Y := by
  obtain ⟨X,Y,h⟩ := attain_from_layers d hd (UniformLayers.layer d)
    (fun _ _ hr => UniformLayers.row_spec hr)
    (UniformLayers.positive d)
    (UniformLayers.uniform d)
  have h' := repeat_witness h (N+1) (by omega)
  refine ⟨_,_,?_,h'⟩
  rw [UniformScale.copies_length]
  have hp : 1 ≤ X.length := h.1
  have hb := Nat.mul_le_mul_left (N+1) hp
  omega

end GeneralSharp

namespace OMA.Mo264734Compatibility

private theorem summary_eq (d : Nat) (X : BooleanRows.Matrix) :
    BooleanRows.sums (BooleanRows.tests d) X = OMA.S_mo_264734.summary d X :=
  BooleanRows.summary_encoding d X

private theorem attainable_iff (n d : Nat) (v : List Nat) (k : Nat) :
    OMA.S_mo_264734.attainable n d v k ↔ BooleanRows.Realizable d n v k := by
  unfold OMA.S_mo_264734.attainable BooleanRows.Realizable
  simp only [summary_eq]
  rfl

private theorem same_distance {X Y : BooleanRows.Matrix} {d i j : Nat}
    (he : BooleanRows.sums (BooleanRows.tests d) X = BooleanRows.sums (BooleanRows.tests d) Y)
    (hi : i < d) (hj : j < d) :
    BooleanRows.distance X i j = BooleanRows.distance Y i j := by
  apply List.map_inj_left.mp he (fun r => BooleanRows.distanceBit r i j)
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  exact ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩

private theorem proper {n d lo hi : Nat} {v : List Nat} (hn : 0 < n) (_hd : 0 < d)
    (hL : BooleanRows.Realizable d n v lo) (hH : BooleanRows.Realizable d n v hi) :
    hi ≤ n ∧ (0 < lo ∨ hi < n) := by
  obtain ⟨A, hA, hrA, hsA, hcA⟩ := hL
  obtain ⟨B, hB, hrB, hsB, hcB⟩ := hH
  have hb := DistanceBounds.matrix_partition B
  change BooleanRows.count B + _ = B.length at hb
  refine ⟨by omega, ?_⟩
  by_cases hd1 : d ≤ 1
  · have h := BooleanRows.count_short A (fun r hr => by rw [hrA r hr]; exact hd1)
    omega
  · by_cases hl : 0 < lo
    · exact Or.inl hl
    · right
      apply Classical.byContradiction
      intro hhi
      have ehi : hi = n := by omega
      have elo : lo = 0 := by omega
      have hu := GeneralSharp.sharp_upper d B A (hB.trans hA.symm) hrB hrA
        (fun i j hij hj => same_distance (hsB.trans hsA.symm) (by omega) hj)
      rw [hcB,hcA,ehi,elo,Nat.sub_zero,hB] at hu
      have hcap : 0 < DistanceBounds.capacity d := by
        unfold DistanceBounds.capacity
        exact Nat.div_pos (Nat.mul_self_le_mul_self (show 2 ≤ d by omega)) (by decide)
      have strict : (DistanceBounds.capacity d - (d-1))*n < DistanceBounds.capacity d*n :=
        Nat.mul_lt_mul_of_pos_right (by omega) hn
      omega

end OMA.Mo264734Compatibility

theorem OMA.solution : type_of% @OMA.S_mo_264734.main := by
  refine ⟨fun n d v => BooleanRows.possible d n v, ?_⟩
  intro n d hn hd v
  have hiff := OMA.Mo264734Compatibility.attainable_iff n d v
  constructor
  · intro k
    exact (BooleanRows.possible_exact d n v k).trans (hiff k).symm
  · rintro ⟨k,hk⟩
    obtain ⟨lo,hi,hlo,hhi,hL,hH,hall⟩ :=
      BooleanRows.attained_extrema d n v ⟨k,(hiff k).mp hk⟩
    exact ⟨lo,hi,hlo,hhi,(hiff lo).mpr hL,(hiff hi).mpr hH,
      fun t ht => hall t ((hiff t).mp ht), OMA.Mo264734Compatibility.proper hn hd hL hH⟩
