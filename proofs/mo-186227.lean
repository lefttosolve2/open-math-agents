import OMAStatements.S_mo_186227

/-!
# A minimum-cut construction for every length and weight

Source: https://mathoverflow.net/questions/186227
Credit: @pq321
-/

namespace OMA.S_mo_186227

theorem Word.monotone {p w} (s : Word p w) {i j : Nat} (h : i ≤ j) (hj : j ≤ p) :
    s.count i ≤ s.count j := by
  induction j with
  | zero => have := Nat.le_zero.mp h; subst i; exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega) (by omega)) (s.step j (by omega)).1

/-- A source-side assignment respecting the infinite-capacity arcs.
Threshold 0 is the source. Every threshold above w is the sink. -/
structure Cut (p w : Nat) where
  side : Nat → Nat → Bool
  zero : ∀ i, side i 0 = true
  above : ∀ i k, w < k → side i k = false
  down : ∀ i k, side i (k+1) = true → side i k = true
  start : ∀ k, side 0 k = decide (k ≤ 0)
  finish : ∀ k, side p k = decide (k ≤ w)
  advance : ∀ i k, i < p → side i k = true → side (i+1) k = true
  atMostOne : ∀ i k, i < p → side (i+1) (k+1) = true → side i k = true

def encode {p w} (s : Word p w) : Cut p w where
  side i k := decide (k ≤ s.count i)
  zero _ := by simp
  above i k h := by simp [show ¬ k ≤ s.count i from Nat.not_le.mpr (Nat.lt_of_le_of_lt (s.bounded i) h)]
  down _ _ := by simp; omega
  start k := by simp [s.start]
  finish k := by simp [s.finish]
  advance i k h := by simp; have := s.step i h; omega
  atMostOne i k h := by simp; have := s.step i h; omega

private def level (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if f (n+1) then n+1 else level f n

private theorem level_le (f : Nat → Bool) (n : Nat) : level f n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => simp only [level]; split <;> omega

private theorem downward {p w} (c : Cut p w) {i j k} (le : k ≤ j)
    (h : c.side i j = true) : c.side i k = true := by
  induction j with
  | zero => simpa [Nat.le_zero.mp le] using h
  | succ j ih =>
    by_cases eq : k = j+1
    · simpa [eq] using h
    · exact ih (by omega) (c.down i j h)

private theorem level_spec {p w} (c : Cut p w) (i n k : Nat) (hk : k ≤ n) :
    k ≤ level (c.side i) n ↔ c.side i k = true := by
  induction n with
  | zero => have := Nat.le_zero.mp hk; subst k; simp [level, c.zero]
  | succ n ih =>
    simp only [level]
    split
    next h => simp [hk, downward c hk h]
    next h =>
      by_cases hn : k ≤ n
      · exact ih hn
      · have e : k = n+1 := by omega
        have := level_le (c.side i) n
        simp_all <;> omega

private theorem read_side {p w} (c : Cut p w) (i k : Nat) :
    decide (k ≤ level (c.side i) w) = c.side i k := by
  by_cases hk : k ≤ w
  · simp [level_spec c i w k hk]
  · have := level_le (c.side i) w
    simp [c.above i k (by omega), show ¬ k ≤ level (c.side i) w by omega]

def decode {p w} (c : Cut p w) : Word p w where
  count i := level (c.side i) w
  start := by
    have h := read_side c 0 1
    rw [c.start] at h
    simp at h
    omega
  finish := by
    have h := read_side c p w
    rw [c.finish] at h
    have := level_le (c.side p) w
    simp at h
    omega
  bounded i := level_le _ _
  step i h := by
    constructor
    · let a := level (c.side i) w
      have ha : c.side i a = true := by rw [← read_side]; simp [a]
      have hb := c.advance i a h ha
      rwa [← read_side, decide_eq_true_eq] at hb
    · let b := level (c.side (i+1)) w
      cases hb : b with
      | zero => change b ≤ _; omega
      | succ k =>
        have h1 : c.side (i+1) (k+1) = true := by rw [← read_side]; change decide (k+1 ≤ b) = true; simp [hb]
        have h2 := c.atMostOne i k h h1
        rw [← read_side, decide_eq_true_eq] at h2
        change b ≤ _
        omega

theorem roundtrip {p w} (c : Cut p w) (i k : Nat) :
    (encode (decode c)).side i k = c.side i k := read_side c i k

def height (p w i x : Nat) := p*x + (p-i)*w

private theorem gate_le {p : Nat} (hp : 0 < p) (w i t x : Nat) :
    gate p w i t ≤ x ↔ t ≤ height p w i x := by
  unfold gate height
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hp, Nat.succ_mul, Nat.mul_comm x p]
  omega

private theorem layers (a b n : Nat) :
    crossings (fun t => decide (t ≤ a)) (fun t => decide (t ≤ b)) n =
    gap (min n a) (min n b) := by
  induction n with
  | zero => simp [crossings, gap]
  | succ n ih =>
    simp only [crossings, ih, gap]
    by_cases ha : n+1 ≤ a <;> by_cases hb : n+1 ≤ b <;> simp [ha,hb] <;> omega

private theorem height_le {p w} (s : Word p w) (i : Nat) :
    height p w i (s.count i) ≤ bound p w := by
  have h := Nat.mul_le_mul_left p (s.bounded i)
  have g := Nat.mul_le_mul_right w (Nat.sub_le p i)
  unfold height bound
  omega

private theorem valid_pair {p i j} (h : (i,j) ∈ pairs p) : i+2 ≤ j ∧ j ≤ p := by
  simp [pairs] at h
  grind

/-- Capacity crossing the cut, counted over all interval edges. -/
def capacity {p w} (c : Cut p w) := ((pairs p).map fun (i,j) =>
  factorial p / (j-i) * crossings (fun t => c.side i (gate p w i t))
    (fun t => c.side j (gate p w j t)) (bound p w)).sum

private theorem gap_height {p w} (s : Word p w) {i j} (hij : i ≤ j) (hj : j ≤ p) :
    gap (height p w i (s.count i)) (height p w j (s.count j)) =
    gap (p*(s.count j-s.count i)) ((j-i)*w) := by
  have m := Nat.mul_le_mul_left p (s.monotone hij hj)
  have offset : (p-i)*w = (p-j)*w + (j-i)*w := by
    rw [← Nat.add_mul]; congr 1; omega
  unfold height gap
  rw [offset, Nat.mul_sub]
  omega

theorem cost_preserved {p w} (hp : 0 < p) (s : Word p w) :
    capacity (encode s) = score s := by
  unfold capacity score
  apply congrArg List.sum
  apply List.map_congr_left
  intro ⟨i,j⟩ h
  obtain ⟨hij,hj⟩ := valid_pair h
  simp only [encode, gate_le hp, layers, Nat.min_eq_right (height_le s i),
    Nat.min_eq_right (height_le s j), gap_height s (by omega : i ≤ j) hj]

private theorem recovered_cost {p w} (hp : 0 < p) (c : Cut p w) :
    capacity c = score (decode c) := by
  rw [← cost_preserved hp]
  unfold capacity
  simp only [roundtrip]

/-- All minimizing words are exactly the words whose threshold cuts are minimum. -/
theorem all_minimizers {p w} (hp : 0 < p) (s : Word p w) :
    (∀ r : Word p w, score s ≤ score r) ↔
    (∀ c : Cut p w, capacity (encode s) ≤ capacity c) := by
  constructor
  · intro h c
    rw [cost_preserved hp, recovered_cost hp c]
    exact h _
  · intro h r
    simpa [cost_preserved hp] using h (encode r)

private theorem respects {p w f} (h : misses p w f = 0) {a b : Node}
    (mem : (a,b) ∈ hardArcs p w) : f a.1 a.2 = true → f b.1 b.2 = true := by
  intro ha
  cases hb : f b.1 b.2 with
  | true => rfl
  | false =>
    have bad : (a,b) ∈ (hardArcs p w).filter (broken f) :=
      List.mem_filter.mpr ⟨mem, by simp [broken,ha,hb]⟩
    have emp := List.length_eq_zero_iff.mp h
    simp [emp] at bad

private theorem raw_eq {p w} (s : Word p w) {i : Nat} (hi : i ≤ p) (k : Nat) :
    rawSide p w (encode s).side i k = (encode s).side i k := by
  unfold rawSide
  split <;> rename_i h
  · simp [h,encode]
  split
  · exact ((encode s).above _ _ (by assumption)).symm
  split
  · subst i; simp [encode,s.start,h]
  split
  · have e : i = p := by omega
    simp [encode,e,s.finish]; omega
  · rfl

private def asCut {p w} (hp : 0 < p) (x : Assignment)
    (h : misses p w (rawSide p w x) = 0) : Cut p w where
  side := rawSide p w x
  zero _ := by simp [rawSide]
  above i k hk := by simp [rawSide, hk, show k ≠ 0 by omega]
  start k := by simp [rawSide]
  finish k := by by_cases hk : k ≤ w <;> simp_all [rawSide, Nat.ne_of_gt hp] <;> omega
  down i k := by
    by_cases hi : i ≤ p
    · by_cases hk : k ≤ w
      · apply respects h (a := (i,k+1)) (b := (i,k))
        simp [hardArcs,List.mem_flatMap]
        exact ⟨i, by omega, k, by omega, Or.inl ⟨rfl,rfl⟩⟩
      · simp [rawSide, show w < k+1 by omega]
    · simp [rawSide, show p ≤ i by omega, show i ≠ 0 by omega]
      grind
  advance i k hi := by
    by_cases hk : k ≤ w
    · apply respects h (a := (i,k)) (b := (i+1,k))
      simp [hardArcs,List.mem_flatMap]
      exact ⟨i, by omega, k, by omega, by simp [hi]⟩
    · simp [rawSide, show w < k by omega, show k ≠ 0 by omega]
  atMostOne i k hi := by
    by_cases hk : k ≤ w
    · apply respects h (a := (i+1,k+1)) (b := (i,k))
      simp [hardArcs,List.mem_flatMap]
      exact ⟨i, by omega, k, by omega, by simp [hi]⟩
    · simp [rawSide, show w < k+1 by omega]

private theorem word_misses {p w} (s : Word p w) :
    misses p w (rawSide p w (encode s).side) = 0 := by
  unfold misses
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨hm, hb⟩ := List.mem_filter.mp he
  simp only [hardArcs, List.mem_flatMap, List.mem_range, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  obtain ⟨i,hi,k,_,hk⟩ := hm
  have hi' : i ≤ p := by omega
  rcases hk with rfl | hor
  · simp only [broken,raw_eq s hi'] at hb
    simp [encode] at hb
    omega
  · split at hor
    next hh =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hor
      have hj : i+1 ≤ p := by omega
      have step := s.step i hh
      rcases hor with rfl | rfl <;> simp only [broken, raw_eq s hi',raw_eq s hj] at hb <;> simp [encode] at hb <;> omega
    next => simp at hor

private theorem crossings_le (f g : Nat → Bool) (n : Nat) : crossings f g n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => simp only [crossings]; split <;> omega

private theorem soft_le (p w : Nat) (f : Assignment) : soft p w f ≤ budget p w := by
  unfold soft budget
  induction pairs p with
  | nil => simp
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (crossings_le ..)) ih

private theorem word_soft {p w} (s : Word p w) :
    soft p w (rawSide p w (encode s).side) = capacity (encode s) := by
  unfold soft capacity
  apply congrArg List.sum
  apply List.map_congr_left
  intro ⟨i,j⟩ h
  obtain ⟨hij,hj⟩ := valid_pair h
  simp only [raw_eq s hj,raw_eq s (by omega : i ≤ p)]

theorem word_cost {p w} (hp : 0 < p) (s : Word p w) :
    graphCost p w (encode s).side = score s := by
  simp [graphCost,word_misses,word_soft,cost_preserved hp]

/-- Comparison with *all* assignments of the finite graph, including infeasible cuts. -/
theorem minimum_cut_characterization {p w} (hp : 0 < p) (s : Word p w) :
    (∀ r : Word p w, score s ≤ score r) ↔
    (∀ x : Assignment, graphCost p w (encode s).side ≤ graphCost p w x) := by
  constructor
  · intro optimal x
    rw [word_cost hp]
    by_cases ok : misses p w (rawSide p w x) = 0
    · let c := asCut hp x ok
      have lower := (all_minimizers hp s).mp optimal c
      rw [cost_preserved hp] at lower
      simpa [graphCost,ok,soft,capacity,c,asCut] using lower
    · have boundS := soft_le p w (rawSide p w (encode s).side)
      rw [word_soft,cost_preserved hp] at boundS
      have penalty := Nat.mul_le_mul_left (budget p w+1)
        (show 1 ≤ misses p w (rawSide p w x) by omega)
      simp only [Nat.mul_one] at penalty
      change score s ≤ soft p w _ + (budget p w+1)*misses p w (rawSide p w x)
      omega
  · intro minimal r
    simpa [word_cost hp] using minimal (encode r).side

/-- Decode any minimum cut. A single feasible word suffices to bound its cost. -/
theorem every_minimum_decodes {p w} (hp : 0 < p) (seed : Word p w) (x : Assignment)
    (least : ∀ y, graphCost p w x ≤ graphCost p w y) :
    ∃ r : Word p w, (∀ i k, i ≤ p → (encode r).side i k = rawSide p w x i k) ∧
      score r = graphCost p w x ∧ ∀ s : Word p w, score r ≤ score s := by
  have h := least (encode seed).side
  rw [word_cost hp] at h
  have ub := soft_le p w (rawSide p w (encode seed).side)
  rw [word_soft, cost_preserved hp] at ub
  have ok : misses p w (rawSide p w x) = 0 := by
    by_cases ok : misses p w (rawSide p w x) = 0
    · exact ok
    · have penalty := Nat.mul_le_mul_left (budget p w+1)
        (show 1 ≤ misses p w (rawSide p w x) by omega)
      simp only [Nat.mul_one] at penalty
      change soft p w _ + (budget p w+1)*misses p w (rawSide p w x) ≤ score seed at h
      omega
  let c := asCut hp x ok
  have eq : score (decode c) = graphCost p w x := by
    rw [← recovered_cost hp c]
    simp [c, asCut, graphCost, ok, capacity, soft]
  refine ⟨decode c, fun i k _ => roundtrip c i k, eq, ?_⟩
  intro s
  rw [eq, ← word_cost hp s]
  exact least _

end OMA.S_mo_186227

theorem OMA.solution : type_of% @OMA.S_mo_186227.main := by
  intro p w hp s
  exact ⟨OMA.S_mo_186227.minimum_cut_characterization hp s,
    fun x hx => OMA.S_mo_186227.every_minimum_decodes hp s x hx⟩
