import OMAReductions.R_oeis_a030077_R1
import Mathlib

-- Step oeis-a030077.R1.H1: hypothesis H1 of reduction oeis-a030077.R1.
-- H1: for a prime n ≥ 3, every list of n - 1 edge lengths from 1, ..., (n - 1) / 2 with at most two
-- distinct values is the list of cyclic edge lengths of a Hamiltonian q18 of K_n on 0, ..., n - 1.
-- This formalizes the proof of P. Horak and A. Rosa, On a problem of Marco Buratti, Electron. J.
-- Combin. 16 (2009) #R20, Theorem 3.2: multiply the vertices by a unit so that the more frequent
-- length becomes 1, realize {1^x, d^y} on the integers 0, ..., x + y by walking the columns of the
-- residues mod d (forward, reversed, or with one extra unit edge when d is odd), and note that lengths
-- at most (n - 1) / 2 are the same in the q48 and the cyclic sense.

namespace OMAa030077H1

open List

/-! ## Consecutive values of a list -/

/-- `q1 f [a₀, a₁, ..., aₘ] = [f a₀ a₁, ..., f aₘ₋₁ aₘ]`. -/
def q1 (f : ℕ → ℕ → ℕ) : List ℕ → List ℕ
  | a :: b :: l => f a b :: q1 f (b :: l)
  | _ => []

@[simp] theorem q2 (f : ℕ → ℕ → ℕ) : q1 f [] = [] := rfl

@[simp] theorem q3 (f : ℕ → ℕ → ℕ) (a : ℕ) : q1 f [a] = [] := rfl

@[simp] theorem q4 (f : ℕ → ℕ → ℕ) (a b : ℕ) (l : List ℕ) :
    q1 f (a :: b :: l) = f a b :: q1 f (b :: l) := rfl

theorem q5 (f : ℕ → ℕ → ℕ) (l₁ l₂ : List ℕ) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    q1 f (l₁ ++ l₂) = q1 f l₁ ++ f (l₁.getLast h₁) (l₂.head h₂) :: q1 f l₂ := by
  induction l₁ with
  | nil => exact absurd rfl h₁
  | cons a t ih =>
    cases t with
    | nil =>
      cases l₂ with
      | nil => exact absurd rfl h₂
      | cons b l => simp
    | cons b t' =>
      have := ih (by simp)
      simp only [cons_append, q4] at this ⊢
      rw [this]
      simp

theorem q6 (f : ℕ → ℕ → ℕ) : ∀ l : List ℕ, (q1 f l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    simp only [q4, length_cons, q6 f (b :: l)]
    omega

theorem q7 (f : ℕ → ℕ → ℕ) (g : ℕ → ℕ) : ∀ l : List ℕ,
    q1 f (l.map g) = q1 (fun a b => f (g a) (g b)) l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    simp only [map_cons, q4]
    rw [← map_cons, q7 f g (b :: l)]

theorem q8 (f g : ℕ → ℕ → ℕ) : ∀ l : List ℕ, (∀ a ∈ l, ∀ b ∈ l, f a b = g a b) →
    q1 f l = q1 g l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, h => by
    simp only [q4]
    rw [h a (by simp) b (by simp), q8 f g (b :: l) (fun x hx y hy =>
      h x (mem_cons_of_mem _ hx) y (mem_cons_of_mem _ hy))]

theorem q9 (f : ℕ → ℕ → ℕ) (g : ℕ → ℕ) : ∀ l : List ℕ,
    q1 (fun a b => g (f a b)) l = (q1 f l).map g
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    simp only [q4, map_cons]
    rw [q9 f g (b :: l)]

theorem q10 (f : ℕ → ℕ → ℕ) (hf : ∀ a b, f a b = f b a) : ∀ l : List ℕ,
    q1 f l.reverse = (q1 f l).reverse
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have ih := q10 f hf (b :: l)
    rw [reverse_cons, q5 f _ [a] (by simp) (by simp), ih]
    simp only [q4, reverse_cons, q3, head_cons]
    rw [getLast_concat, hf]

/-- The values of `q1` are those of `ofFn` along consecutive indices. -/
theorem q11 (f : ℕ → ℕ → ℕ) : ∀ (l : List ℕ),
    List.ofFn (fun k : Fin (l.length - 1) => f (l[k.val]'(by omega)) (l[k.val + 1]'(by omega))) =
      q1 f l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have ih := q11 f (b :: l)
    simp only [q4]
    rw [← ih]
    simp only [length_cons, Nat.add_sub_cancel]
    rw [List.ofFn_succ]
    simp only [getElem_cons_succ]
    congr 1

/-! ## Column runs -/

/-- `q12 d t r len = [t + d r, t + d (r + 1), ..., t + d (r + len - 1)]`. -/
def q12 (d t : ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | r, len + 1 => (t + d * r) :: q12 d t (r + 1) len

theorem q13 (d t : ℕ) : ∀ r len, (q12 d t r len).length = len
  | _, 0 => rfl
  | r, len + 1 => by simp [q12, q13 d t (r + 1) len]

theorem q14 (d t : ℕ) : ∀ r len v, v ∈ q12 d t r len ↔ ∃ i < len, v = t + d * (r + i)
  | r, 0, v => by simp [q12]
  | r, len + 1, v => by
    simp only [q12, mem_cons, q14 d t (r + 1) len v]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨0, by omega, by simpa using h⟩
      · exact ⟨i + 1, by omega, by rw [h]; ring_nf⟩
    · rintro ⟨i, hi, h⟩
      rcases i with _ | i
      · left; simpa using h
      · right; exact ⟨i, by omega, by rw [h]; ring_nf⟩

theorem q15 (d t : ℕ) : ∀ r len, q1 Nat.dist (q12 d t r len) = replicate (len - 1) d
  | _, 0 => rfl
  | _, 1 => rfl
  | r, len + 2 => by
    have ih := q15 d t (r + 1) (len + 1)
    simp only [q12] at ih ⊢
    rw [q4, ih]
    have : Nat.dist (t + d * r) (t + d * (r + 1)) = d := by
      rw [Nat.dist_eq_sub_of_le (by nlinarith)]
      rw [mul_add, mul_one]; omega
    rw [this]
    simp [replicate_succ]

theorem q16 (d t r len : ℕ) (h : q12 d t r (len + 1) ≠ []) :
    (q12 d t r (len + 1)).head h = t + d * r := rfl

theorem q17 (d t : ℕ) : ∀ r len (h : q12 d t r (len + 1) ≠ []),
    (q12 d t r (len + 1)).getLast h = t + d * (r + len)
  | r, 0, h => by simp [q12]
  | r, len + 1, h => by
    have ih := q17 d t (r + 1) len (by simp [q12])
    simp only [q12] at ih ⊢
    rw [getLast_cons (by simp)]
    rw [ih]
    ring_nf

/-! ## Paths made of column pieces -/

/-- A piece of column `col`: rows `row, ..., row + len - 1`, traversed downward or upward. -/
structure Piece where
  col : ℕ
  row : ℕ
  len : ℕ
  down : Bool

/-- The vertices of a piece, in the order of traversal. -/
def Piece.verts (d : ℕ) (p : Piece) : List ℕ :=
  if p.down then q12 d p.col p.row p.len else (q12 d p.col p.row p.len).reverse

/-- The first vertex of a piece. -/
def Piece.first (d : ℕ) (p : Piece) : ℕ :=
  if p.down then p.col + d * p.row else p.col + d * (p.row + (p.len - 1))

/-- The last vertex of a piece. -/
def Piece.last (d : ℕ) (p : Piece) : ℕ :=
  if p.down then p.col + d * (p.row + (p.len - 1)) else p.col + d * p.row

/-- The q18 through a list of pieces. -/
def q18 (d : ℕ) (ps : List Piece) : List ℕ := ps.flatMap (Piece.verts d)

theorem Piece.length_verts (d : ℕ) (p : Piece) : (p.verts d).length = p.len := by
  unfold Piece.verts
  split_ifs <;> simp [q13]

theorem Piece.verts_ne_nil (d : ℕ) (p : Piece) (h : 0 < p.len) : p.verts d ≠ [] := by
  intro h'
  have := p.length_verts d
  rw [h'] at this
  simp at this
  omega

theorem Piece.mem_verts (d : ℕ) (p : Piece) (v : ℕ) :
    v ∈ p.verts d ↔ ∃ i < p.len, v = p.col + d * (p.row + i) := by
  unfold Piece.verts
  split_ifs <;> simp [q14]

theorem Piece.head_verts (d : ℕ) (p : Piece) (h : p.verts d ≠ []) : (p.verts d).head h = p.first d := by
  obtain ⟨c, r, len, down⟩ := p
  rcases len with _ | len
  · simp [Piece.verts, q12] at h
  · cases down
    · simp only [Piece.verts, Piece.first, Bool.false_eq_true, if_false]
      rw [head_reverse, q17]
      simp
    · simp only [Piece.verts, Piece.first, if_true]
      rfl

theorem Piece.getLast_verts (d : ℕ) (p : Piece) (h : p.verts d ≠ []) :
    (p.verts d).getLast h = p.last d := by
  obtain ⟨c, r, len, down⟩ := p
  rcases len with _ | len
  · simp [Piece.verts, q12] at h
  · cases down
    · simp only [Piece.verts, Piece.last, Bool.false_eq_true, if_false]
      rw [getLast_reverse]
      rfl
    · simp only [Piece.verts, Piece.last, if_true]
      rw [q17]
      simp

theorem Piece.pairMap_verts (d : ℕ) (p : Piece) :
    q1 Nat.dist (p.verts d) = replicate (p.len - 1) d := by
  unfold Piece.verts
  split_ifs
  · exact q15 d _ _ _
  · rw [q10 _ Nat.dist_comm, q15]
    simp

theorem q19 (d : ℕ) (ps : List Piece) : (q18 d ps).length = (ps.map Piece.len).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [q18, Piece.length_verts]

theorem q20 (d : ℕ) (ps : List Piece) (v : ℕ) :
    v ∈ q18 d ps ↔ ∃ p ∈ ps, ∃ i < p.len, v = p.col + d * (p.row + i) := by
  simp [q18, Piece.mem_verts]

theorem q21 : ∀ ps : List Piece, (∀ p ∈ ps, 0 < p.len) → ps.length ≤ (ps.map Piece.len).sum
  | [], _ => by simp
  | p :: ps, h => by
    have := q21 ps (fun x hx => h x (mem_cons_of_mem _ hx))
    have := h p (by simp)
    simp only [length_cons, map_cons, sum_cons]
    omega

/-- The distances along a q18 of pieces: `d` inside the pieces and `1` at each junction. -/
theorem q22 (d : ℕ) : ∀ ps : List Piece, (∀ p ∈ ps, 0 < p.len) →
    ps.IsChain (fun p q => Nat.dist (p.last d) (q.first d) = 1) →
    (q1 Nat.dist (q18 d ps) : Multiset ℕ) =
      Multiset.replicate ((ps.map Piece.len).sum - ps.length) d +
        Multiset.replicate (ps.length - 1) 1
  | [], _, _ => by simp [q18]
  | [p], _, _ => by simp [q18, Piece.pairMap_verts, Multiset.coe_replicate]
  | p :: q :: rest, hlen, hchain => by
    have hp := hlen p (by simp)
    have hq := hlen q (by simp)
    have hrest : ∀ r ∈ q :: rest, 0 < r.len := fun r hr => hlen r (mem_cons_of_mem _ hr)
    have hch := List.isChain_cons_cons.mp hchain
    have ih := q22 d (q :: rest) hrest hch.2
    have hne₁ := p.verts_ne_nil d hp
    have hne₂ : q18 d (q :: rest) ≠ [] := by
      simp only [q18, flatMap_cons]
      exact append_ne_nil_of_left_ne_nil (q.verts_ne_nil d hq) _
    have hpath : q18 d (p :: q :: rest) = p.verts d ++ q18 d (q :: rest) := rfl
    have hhead : (q18 d (q :: rest)).head hne₂ = q.first d := by
      simp only [q18, flatMap_cons]
      rw [head_append_of_ne_nil (q.verts_ne_nil d hq), Piece.head_verts]
    have hsum := q21 (q :: rest) hrest
    rw [hpath, q5 _ _ _ hne₁ hne₂, hhead, Piece.getLast_verts, hch.1, Piece.pairMap_verts]
    rw [← Multiset.coe_add, ← Multiset.cons_coe, ih]
    simp only [map_cons, sum_cons, length_cons] at hsum ⊢
    rw [Multiset.coe_replicate]
    rw [show (p.len + (q.len + (rest.map Piece.len).sum) - (rest.length + 1 + 1)) =
      (p.len - 1) + (q.len + (rest.map Piece.len).sum - (rest.length + 1)) by omega]
    rw [Multiset.replicate_add, show rest.length + 1 + 1 - 1 = (rest.length + 1 - 1) + 1 by omega,
      Multiset.replicate_succ]
    rw [Multiset.add_cons, add_assoc]
    simp only [Multiset.add_cons]

/-! ## Realizations -/

/-- `L` lists `0, ..., N - 1` once each, starts at `0`, and has the multiset `M` of consecutive
distances. -/
def q23 (N : ℕ) (L : List ℕ) (M : Multiset ℕ) : Prop :=
  L.length = N ∧ L.Nodup ∧ (∀ v ∈ L, v < N) ∧ L.head? = some 0 ∧ (q1 Nat.dist L : Multiset ℕ) = M

theorem q24 (L : List ℕ) (N : ℕ) (hlen : L.length = N) (hcov : ∀ v < N, v ∈ L) :
    L.Nodup := by
  have h1 : Finset.range N ⊆ L.toFinset := fun v hv => List.mem_toFinset.mpr (hcov v
    (Finset.mem_range.mp hv))
  have h2 := Finset.card_le_card h1
  rw [Finset.card_range, List.card_toFinset] at h2
  have h3 := (List.dedup_sublist L).length_le
  have h4 : L.dedup = L := (List.dedup_sublist L).eq_of_length (by omega)
  rw [← h4]
  exact List.nodup_dedup L

/-- A q18 of pieces through all of `0, ..., N - 1` that starts at `0` is a realization. -/
theorem q25 (d N k : ℕ) (ps : List Piece) (hk : ps.length = k) (hlen : ∀ p ∈ ps, 0 < p.len)
    (hchain : ps.IsChain (fun p q => Nat.dist (p.last d) (q.first d) = 1))
    (hsum : (ps.map Piece.len).sum = N) (hcov : ∀ v < N, v ∈ q18 d ps)
    (hbd : ∀ v ∈ q18 d ps, v < N) (hhead : (q18 d ps).head? = some 0) :
    q23 N (q18 d ps) (Multiset.replicate (N - k) d + Multiset.replicate (k - 1) 1) := by
  subst hk
  have hl : (q18 d ps).length = N := by rw [q19, hsum]
  refine ⟨hl, q24 _ N hl hcov, hbd, hhead, ?_⟩
  rw [q22 d ps hlen hchain, hsum]

theorem q26 : ∀ A : ℕ, q1 Nat.dist (List.range A) = List.replicate (A - 1) 1
  | 0 => rfl
  | 1 => rfl
  | A + 2 => by
    rw [List.range_succ, q5 _ _ _ (by simp) (by simp), q26 (A + 1)]
    rw [List.getLast_eq_getElem]
    simp only [List.length_range, List.getElem_range, head_cons, q3]
    rw [Nat.dist_eq_sub_of_le (by omega), show A + 1 - (A + 1 - 1) = 1 by omega,
      show A + 2 - 1 = (A + 1 - 1) + 1 by omega, List.replicate_succ']

/-- Units in front: `0, 1, ..., A - 1` followed by the shifted realization. -/
theorem q27 (N A : ℕ) (L : List ℕ) (M : Multiset ℕ) (h : q23 N L M) :
    q23 (A + N) (List.range A ++ L.map (· + A)) (Multiset.replicate A 1 + M) := by
  obtain ⟨hlen, hnd, hbd, hhd, hM⟩ := h
  have hne : L ≠ [] := by rintro rfl; simp at hhd
  obtain ⟨b, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [head?_cons, Option.some.injEq] at hhd
  subst hhd
  rcases Nat.eq_zero_or_pos A with hA | hA
  · subst hA
    simp only [range_zero, nil_append, add_zero, Multiset.replicate_zero, zero_add]
    refine ⟨by simpa using hlen, by simpa using hnd, by simpa using hbd, by simp, ?_⟩
    rw [show (fun x => x) = id from rfl] <;> simpa using hM
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [hlen]; omega
  · rw [List.nodup_append]
    refine ⟨List.nodup_range, (List.nodup_map_iff (fun a b h => by simpa using h)).mpr hnd, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_range] at ha
    simp only [List.mem_map] at hb
    obtain ⟨c, _, rfl⟩ := hb
    omega
  · intro v hv
    simp only [List.mem_append, List.mem_range, List.mem_map] at hv
    rcases hv with hv | ⟨c, hc, rfl⟩
    · omega
    · have := hbd c hc; omega
  · cases A with
    | zero => omega
    | succ A => simp [List.range_succ_eq_map]
  · have hr : List.range A ≠ [] := by simp; omega
    have hm : (0 :: l).map (· + A) ≠ [] := by simp
    rw [q5 _ _ _ hr hm]
    have hlast : (List.range A).getLast hr = A - 1 := by
      rw [List.getLast_eq_getElem]; simp
    have hhead : ((0 :: l).map (· + A)).head hm = A := by simp
    rw [hlast, hhead, q7, q26]
    have hd : Nat.dist (A - 1) A = 1 := by rw [Nat.dist_eq_sub_of_le (by omega)]; omega
    rw [hd]
    have hcongr : q1 (fun a b => Nat.dist (a + A) (b + A)) (0 :: l) = q1 Nat.dist (0 :: l) :=
      q8 _ _ _ (fun a _ b _ => by
        unfold Nat.dist; omega)
    rw [hcongr, ← hM, ← Multiset.coe_add, ← Multiset.cons_coe, Multiset.add_cons,
      Multiset.coe_replicate]
    conv_rhs => rw [show A = (A - 1) + 1 by omega, Multiset.replicate_succ, Multiset.cons_add]

/-! ## Columns -/

/-- The length of column `t` when `N = R d + s`. -/
def q28 (R s t : ℕ) : ℕ := if t < s then R + 1 else R

theorem q29 (R s : ℕ) : ∀ m : ℕ, ((List.range m).map (q28 R s)).sum = m * R + min m s
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, q29 R s m]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, q28]
    split_ifs with h
    · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]; ring
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]; ring

theorem q30 (d R s v : ℕ) (hd : 0 < d) (hs : s < d) (hv : v < R * d + s) :
    v / d < q28 R s (v % d) := by
  have hdiv := Nat.mod_add_div v d
  have hmod := Nat.mod_lt v hd
  unfold q28
  split_ifs with h
  · rw [Nat.div_lt_iff_lt_mul hd]; nlinarith
  · rw [Nat.div_lt_iff_lt_mul hd]
    by_contra hc
    push_neg at hc
    have : R ≤ v / d := (Nat.le_div_iff_mul_le hd).mpr hc
    nlinarith

theorem q31 (d R s t i : ℕ) (ht : t < d) (hi : i < q28 R s t) : t + d * i < R * d + s := by
  unfold q28 at hi
  split_ifs at hi with h
  · nlinarith
  · have : i + 1 ≤ R := hi
    nlinarith

theorem q32 (a : ℕ) : Nat.dist a (a + 1) = 1 := by unfold Nat.dist; omega

theorem q33 (a : ℕ) : Nat.dist (a + 1) a = 1 := by unfold Nat.dist; omega

/-- The full column `t`, downward when `t` is even. -/
def q34 (R s t : ℕ) : Piece := ⟨t, 0, q28 R s t, decide (t % 2 = 0)⟩

/-- Consecutive full columns, alternately downward and upward, meet at distance `1` when `s` is
even. -/
theorem q35 (d R s m : ℕ) (hs : s % 2 = 0) :
    Nat.dist ((q34 R s m).last d) ((q34 R s (m + 1)).first d) = 1 := by
  simp only [Piece.last, Piece.first, q34]
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have h' : ¬ (m + 1) % 2 = 0 := by omega
    have hc : q28 R s m = q28 R s (m + 1) := by unfold q28; split_ifs <;> omega
    simp only [h, h', decide_true, decide_false, if_true, Bool.false_eq_true, if_false, hc]
    rw [show m + 1 + d * (0 + (q28 R s (m + 1) - 1)) = (m + d * (0 + (q28 R s (m + 1) - 1))) + 1
      by ring]
    exact q32 _
  · have h' : (m + 1) % 2 = 0 := by omega
    have h'' : ¬ m % 2 = 0 := by omega
    simp only [h', h'', decide_true, decide_false, if_true, Bool.false_eq_true, if_false]
    rw [show m + 1 + d * 0 = (m + d * 0) + 1 by ring]
    exact q32 _

theorem q36 (d R s t v : ℕ) :
    v ∈ (q34 R s t).verts d ↔ ∃ i < q28 R s t, v = t + d * i := by
  rw [Piece.mem_verts]; simp [q34]

/-! ### The forward snake: all columns in order -/

def q37 (d R s : ℕ) : List Piece := (List.range d).map (q34 R s)

theorem q38 (d R s : ℕ) (hd : 2 ≤ d) (hs : s < d) (hR : 1 ≤ R) (hse : s % 2 = 0) :
    q23 (R * d + s) (q18 d (q37 d R s))
      (Multiset.replicate (R * d + s - d) d + Multiset.replicate (d - 1) 1) := by
  have hlenF : (q37 d R s).length = d := by simp [q37]
  refine q25 d (R * d + s) d (q37 d R s) hlenF ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [q37, List.mem_map, List.mem_range] at hp
    obtain ⟨t, _, rfl⟩ := hp
    simp only [q34, q28]; split_ifs <;> omega
  · rw [q37, List.isChain_map, List.isChain_range]
    intro m _
    exact q35 d R s m hse
  · rw [q37, List.map_map]
    have : (Piece.len ∘ q34 R s) = q28 R s := rfl
    rw [this, q29, Nat.min_eq_right hs.le]; ring
  · intro v hv
    rw [q20]
    refine ⟨q34 R s (v % d), ?_, v / d, ?_, ?_⟩
    · simp only [q37, List.mem_map, List.mem_range]
      exact ⟨v % d, Nat.mod_lt _ (by omega), rfl⟩
    · exact q30 d R s v (by omega) hs hv
    · simp only [q34, zero_add]; exact (Nat.mod_add_div v d).symm
  · intro v hv
    rw [q20] at hv
    obtain ⟨p, hp, i, hi, rfl⟩ := hv
    simp only [q37, List.mem_map, List.mem_range] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    simp only [q34, zero_add] at hi ⊢
    exact q31 d R s t i ht hi
  · have h0 : 0 < d := by omega
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hc : 0 < q28 R s 0 := by unfold q28; split_ifs <;> omega
    obtain ⟨c, hc'⟩ : ∃ c, q28 R s 0 = c + 1 := ⟨q28 R s 0 - 1, by omega⟩
    simp [q37, List.range_succ_eq_map, q18, q34, Piece.verts, hc', q12]

/-! ### The reversed snake: column `0`, then columns `d - 1, ..., 1` -/

/-- Direction of column `t ≥ 1` in the reversed snake. -/
def q39 (d s t : ℕ) : Bool := if s ≤ t then decide ((d - 1 - t) % 2 = 1) else decide ((s - 1 - t) % 2 = 0)

def q40 (d R s t : ℕ) : Piece := ⟨t, 0, q28 R s t, q39 d s t⟩

def q41 (d R s : ℕ) : List Piece :=
  ⟨0, 0, q28 R s 0, true⟩ :: ((List.range (d - 1)).reverse.map (fun j => q40 d R s (j + 1)))

theorem Piece.first_of_down {d : ℕ} {p : Piece} (h : p.down = true) :
    p.first d = p.col + d * p.row := by simp [Piece.first, h]

theorem Piece.first_of_up {d : ℕ} {p : Piece} (h : p.down = false) :
    p.first d = p.col + d * (p.row + (p.len - 1)) := by simp [Piece.first, h]

theorem Piece.last_of_down {d : ℕ} {p : Piece} (h : p.down = true) :
    p.last d = p.col + d * (p.row + (p.len - 1)) := by simp [Piece.last, h]

theorem Piece.last_of_up {d : ℕ} {p : Piece} (h : p.down = false) :
    p.last d = p.col + d * p.row := by simp [Piece.last, h]

/-- Two adjacent columns of equal length traversed in opposite directions meet at distance `1`,
for the higher column `t + 1` first. -/
theorem q42 (d t L : ℕ) (p q : Piece) (hp : p.col = t + 1 ∧ p.row = 0 ∧ p.len = L)
    (hq : q.col = t ∧ q.row = 0 ∧ q.len = L) (hdir : p.down = !q.down) :
    Nat.dist (p.last d) (q.first d) = 1 := by
  obtain ⟨hpc, hpr, hpl⟩ := hp
  obtain ⟨hqc, hqr, hql⟩ := hq
  cases hqd : q.down
  · have hpd : p.down = true := by rw [hdir, hqd]; rfl
    rw [Piece.last_of_down hpd, Piece.first_of_up hqd, hpc, hpr, hpl, hqc, hqr, hql]
    rw [show t + 1 + d * (0 + (L - 1)) = (t + d * (0 + (L - 1))) + 1 by ring]
    exact q33 _
  · have hpd : p.down = false := by rw [hdir, hqd]; rfl
    rw [Piece.last_of_up hpd, Piece.first_of_down hqd, hpc, hpr, hqc, hqr]
    rw [show t + 1 + d * 0 = (t + d * 0) + 1 by ring]
    exact q33 _

theorem q43 (d R s t : ℕ) (hd : 2 ≤ d) (ht : 1 ≤ t) (ht' : t + 1 ≤ d - 1) (hR : 1 ≤ R)
    (hok : s ≠ t + 1 ∨ (d - s) % 2 = 1 ∨ R = 1) :
    Nat.dist ((q40 d R s (t + 1)).last d) ((q40 d R s t).first d) = 1 := by
  by_cases h1 : s ≤ t
  · have h2 : s ≤ t + 1 := by omega
    have hc1 : q28 R s t = R := by unfold q28; split_ifs <;> omega
    have hc2 : q28 R s (t + 1) = R := by unfold q28; split_ifs <;> omega
    apply q42 d t R
    · exact ⟨rfl, rfl, hc2⟩
    · exact ⟨rfl, rfl, hc1⟩
    · simp only [q40, q39, if_pos h1, if_pos h2]
      rcases Nat.mod_two_eq_zero_or_one (d - 1 - t) with h | h
      · have h' : (d - 1 - (t + 1)) % 2 = 1 := by omega
        simp [h, h']
      · have h' : (d - 1 - (t + 1)) % 2 = 0 := by omega
        simp [h, h']
  · by_cases h2 : s ≤ t + 1
    · -- column `s` meets column `s - 1`
      have hst : s = t + 1 := by omega
      subst hst
      have hc1 : q28 R (t + 1) t = R + 1 := by unfold q28; split_ifs <;> omega
      have hc2 : q28 R (t + 1) (t + 1) = R := by unfold q28; split_ifs <;> omega
      have hqd : (q40 d R (t + 1) t).down = true := by simp [q40, q39]
      rw [Piece.first_of_down hqd]
      simp only [q40]
      rcases Nat.mod_two_eq_zero_or_one (d - 1 - (t + 1)) with h | h
      · have hpd : (⟨t + 1, 0, q28 R (t + 1) (t + 1), q39 d (t + 1) (t + 1)⟩ : Piece).down =
            false := by simp [q39, h]
        rw [Piece.last_of_up hpd]
        rw [show t + 1 + d * 0 = (t + d * 0) + 1 by ring]
        exact q33 _
      · have hR1 : R = 1 := by omega
        subst hR1
        have hpd : (⟨t + 1, 0, q28 1 (t + 1) (t + 1), q39 d (t + 1) (t + 1)⟩ : Piece).down =
            true := by simp [q39, h]
        rw [Piece.last_of_down hpd, hc2]
        simp only [Nat.sub_self, add_zero, mul_zero]
        exact q33 _
    · have hc1 : q28 R s t = R + 1 := by unfold q28; split_ifs <;> omega
      have hc2 : q28 R s (t + 1) = R + 1 := by unfold q28; split_ifs <;> omega
      apply q42 d t (R + 1)
      · exact ⟨rfl, rfl, hc2⟩
      · exact ⟨rfl, rfl, hc1⟩
      · simp only [q40, q39, if_neg h1, if_neg h2]
        rcases Nat.mod_two_eq_zero_or_one (s - 1 - t) with h | h
        · have h' : (s - 1 - (t + 1)) % 2 = 1 := by omega
          simp [h, h']
        · have h' : (s - 1 - (t + 1)) % 2 = 0 := by omega
          simp [h, h']

theorem q44 (d R s : ℕ) (hd : 2 ≤ d) (hs : s < d) (hR : 1 ≤ R) (hs1 : 1 ≤ s)
    (hok : s = 1 ∨ (d - s) % 2 = 1 ∨ R = 1) :
    q23 (R * d + s) (q18 d (q41 d R s))
      (Multiset.replicate (R * d + s - d) d + Multiset.replicate (d - 1) 1) := by
  have hlenV : (q41 d R s).length = d := by simp [q41]; omega
  have hc0 : q28 R s 0 = R + 1 := by unfold q28; split_ifs <;> omega
  refine q25 d (R * d + s) d (q41 d R s) hlenV ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [q41, List.mem_cons, List.mem_map, List.mem_reverse, List.mem_range] at hp
    rcases hp with rfl | ⟨j, _, rfl⟩
    · simp [hc0]
    · simp only [q40, q28]; split_ifs <;> omega
  · rw [q41, List.isChain_cons]
    constructor
    · intro y hy
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
      simp only [show d' + 2 - 1 = d' + 1 by omega, List.range_succ, List.reverse_append,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.map_cons,
        List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      have hcl : q28 R s (d' + 1) = R := by unfold q28; split_ifs <;> omega
      have hpd : (⟨0, 0, q28 R s 0, true⟩ : Piece).down = true := rfl
      have hqd : (q40 (d' + 2) R s (d' + 1)).down = false := by
        simp [q40, q39, show s ≤ d' + 1 by omega]
      rw [Piece.last_of_down hpd, Piece.first_of_up hqd]
      simp only [q40, hc0, hcl]
      obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
      rw [show R' + 1 + 1 - 1 = R' + 1 by omega, show R' + 1 - 1 = R' by omega]
      rw [show 0 + (d' + 2) * (0 + (R' + 1)) = (d' + 1 + (d' + 2) * (0 + R')) + 1 by ring]
      exact q33 _
    · rw [List.isChain_map, List.isChain_reverse, List.isChain_range]
      intro m hm
      exact q43 d R s (m + 1) hd (by omega) (by omega) hR (by omega)
  · rw [q41]
    simp only [List.map_cons, List.sum_cons, List.map_map, List.map_reverse, List.sum_reverse]
    have hfun : (Piece.len ∘ fun j => q40 d R s (j + 1)) = fun j => q28 R s (j + 1) := rfl
    rw [hfun, hc0]
    have key : ∀ m, ((List.range m).map (fun j => q28 R s (j + 1))).sum + q28 R s 0 =
        ((List.range (m + 1)).map (q28 R s)).sum := by
      intro m
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      have : (q28 R s ∘ Nat.succ) = fun j => q28 R s (j + 1) := rfl
      rw [this]; ring
    have := key (d - 1)
    rw [hc0, show d - 1 + 1 = d by omega, q29, Nat.min_eq_right hs.le] at this
    linarith
  · intro v hv
    rw [q20]
    by_cases ht : v % d = 0
    · refine ⟨⟨0, 0, q28 R s 0, true⟩, List.mem_cons_self .., v / d, ?_, ?_⟩
      · have := q30 d R s v (by omega) hs hv
        rwa [ht] at this
      · simp only [zero_add]
        have := Nat.mod_add_div v d
        rw [ht] at this; omega
    · refine ⟨q40 d R s (v % d), ?_, v / d, ?_, ?_⟩
      · simp only [q41, List.mem_cons, List.mem_map, List.mem_reverse, List.mem_range]
        right
        refine ⟨v % d - 1, ?_, ?_⟩
        · have := Nat.mod_lt v (show d > 0 by omega); omega
        · congr 1; omega
      · exact q30 d R s v (by omega) hs hv
      · simp only [q40, zero_add]; exact (Nat.mod_add_div v d).symm
  · intro v hv
    rw [q20] at hv
    obtain ⟨p, hp, i, hi, rfl⟩ := hv
    simp only [q41, List.mem_cons, List.mem_map, List.mem_reverse, List.mem_range] at hp
    rcases hp with rfl | ⟨j, hj, rfl⟩
    · simp only [zero_add] at hi ⊢
      simpa using q31 d R s 0 i (by omega) hi
    · simp only [q40, zero_add] at hi ⊢
      exact q31 d R s (j + 1) i (by omega) hi
  · simp [q41, q18, Piece.verts, hc0, q12]

/-! ### The tail variant: one more unit edge, for `d` odd -/

def q45 (d R s : ℕ) : List Piece :=
  (List.range (d - 2)).map (q34 R s) ++
    [⟨d - 2, R - 1, q28 R s (d - 2) - R + 1, false⟩, ⟨d - 1, 0, R, false⟩, ⟨d - 2, 0, R - 1, true⟩]

theorem q46 (d R s : ℕ) (hd : 5 ≤ d) (hdo : d % 2 = 1) (hs : s < d) (hR : 2 ≤ R)
    (hse : s % 2 = 0) :
    q23 (R * d + s) (q18 d (q45 d R s))
      (Multiset.replicate (R * d + s - (d + 1)) d + Multiset.replicate (d + 1 - 1) 1) := by
  have hlenT : (q45 d R s).length = d + 1 := by simp [q45]; omega
  have hcl1 : q28 R s (d - 1) = R := by unfold q28; split_ifs <;> omega
  have hcl2 : R ≤ q28 R s (d - 2) := by unfold q28; split_ifs <;> omega
  have hcl3 : q28 R s (d - 2) ≤ R + 1 := by unfold q28; split_ifs <;> omega
  have hcl23 : q28 R s (d - 3) = q28 R s (d - 2) := by unfold q28; split_ifs <;> omega
  refine q25 d (R * d + s) (d + 1) (q45 d R s) hlenT ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [q45, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with ⟨t, _, rfl⟩ | rfl | rfl | rfl
    · simp only [q34, q28]; split_ifs <;> omega
    · simp only; omega
    · simp only; omega
    · simp only; omega
  · rw [q45, List.isChain_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.isChain_map, List.isChain_range]
      intro m _
      exact q35 d R s m hse
    · simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
      constructor
      · simp only [Piece.last, Piece.first, Bool.false_eq_true, if_false]
        rw [show d - 1 + d * (0 + (R - 1)) = (d - 2 + d * (R - 1)) + 1 by
          obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
          simp only [show d' + 2 - 1 = d' + 1 by omega, Nat.add_sub_cancel, zero_add]; ring]
        exact q32 _
      · simp only [Piece.last, Piece.first, Bool.false_eq_true, if_false, if_true, mul_zero,
          add_zero]
        rw [show d - 1 = (d - 2) + 1 by omega]
        exact q33 _
    · intro x hx y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 3 := ⟨d - 3, by omega⟩
      rw [show d' + 3 - 2 = d' + 1 by omega, List.range_succ, List.map_append,
        List.getLast?_append] at hx
      simp only [List.map_cons, List.map_nil, List.getLast?_singleton, Option.some_or,
        Option.mem_def, Option.some.injEq] at hx
      subst hx
      have hev : d' % 2 = 0 := by omega
      simp only [Piece.last, Piece.first, q34, hev, decide_true, if_true, Bool.false_eq_true,
        if_false]
      rw [show d' + 3 - 3 = d' by omega] at hcl23
      rw [show d' + 3 - 2 = d' + 1 by omega] at hcl2 hcl3 hcl23 ⊢
      rw [hcl23]
      rw [show d' + 1 + (d' + 3) * (R - 1 + (q28 R s (d' + 1) - R + 1 - 1)) =
        (d' + (d' + 3) * (0 + (q28 R s (d' + 1) - 1))) + 1 by
          rw [show R - 1 + (q28 R s (d' + 1) - R + 1 - 1) = 0 + (q28 R s (d' + 1) - 1) by omega]
          ring]
      exact q32 _
  · rw [q45, List.map_append, List.sum_append, List.map_map]
    have : (Piece.len ∘ q34 R s) = q28 R s := rfl
    rw [this, q29]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    unfold q28
    split_ifs with h1
    · rw [Nat.min_eq_left (by omega)]
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
      simp only [Nat.add_sub_cancel]
      have : s = d' + 1 := by omega
      subst this
      ring_nf; omega
    · rw [Nat.min_eq_right (by omega)]
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring_nf; omega
  · intro v hv
    rw [q20]
    have hvd := Nat.mod_add_div v d
    have hcov := q30 d R s v (by omega) hs hv
    have hlt := Nat.mod_lt v (show d > 0 by omega)
    by_cases h1 : v % d < d - 2
    · refine ⟨q34 R s (v % d), ?_, v / d, hcov, ?_⟩
      · simp only [q45, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl ⟨v % d, h1, rfl⟩
      · simp only [q34, zero_add]; exact hvd.symm
    · by_cases h2 : v % d = d - 1
      · refine ⟨⟨d - 1, 0, R, false⟩, by simp [q45], v / d, ?_, ?_⟩
        · rw [h2, hcl1] at hcov; exact hcov
        · simp only [zero_add]; rw [← h2]; exact hvd.symm
      · have h3 : v % d = d - 2 := by omega
        rw [h3] at hcov
        by_cases h4 : R - 1 ≤ v / d
        · refine ⟨⟨d - 2, R - 1, q28 R s (d - 2) - R + 1, false⟩, by simp [q45], v / d - (R - 1),
            by simp only; omega, ?_⟩
          simp only
          rw [show R - 1 + (v / d - (R - 1)) = v / d by omega, ← h3]; exact hvd.symm
        · refine ⟨⟨d - 2, 0, R - 1, true⟩, by simp [q45], v / d, by simp only; omega, ?_⟩
          simp only [zero_add]; rw [← h3]; exact hvd.symm
  · intro v hv
    rw [q20] at hv
    obtain ⟨p, hp, i, hi, rfl⟩ := hv
    simp only [q45, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with ⟨t, ht, rfl⟩ | rfl | rfl | rfl
    · simp only [q34, zero_add] at hi ⊢
      exact q31 d R s t i (by omega) hi
    · simp only at hi ⊢
      exact q31 d R s (d - 2) (R - 1 + i) (by omega) (by omega)
    · simp only [zero_add] at hi ⊢
      exact q31 d R s (d - 1) i (by omega) (by rw [hcl1]; exact hi)
    · simp only [zero_add] at hi ⊢
      exact q31 d R s (d - 2) i (by omega) (by omega)
  · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 3 := ⟨d - 3, by omega⟩
    have hc : 0 < q28 R s 0 := by unfold q28; split_ifs <;> omega
    obtain ⟨c, hc'⟩ : ∃ c, q28 R s 0 = c + 1 := ⟨q28 R s 0 - 1, by omega⟩
    simp [q45, show d' + 3 - 2 = d' + 1 by omega, List.range_succ_eq_map, q18, q34, Piece.verts,
      hc', q12]

/-! ### Linear realizations of `{1^x, d^y}` -/

theorem q47 {N N' : ℕ} {L : List ℕ} {M M' : Multiset ℕ} (h : q23 N L M) (hN : N = N')
    (hM : M = M') : q23 N' L M' := hN ▸ hM ▸ h

/-- For `2 ≤ d ≤ x`, the list `{1^x, d^y}` has a q48 realization on `0, ..., x + y` that starts at
`0` (Horak and Rosa, Lemma 3.8 and Theorem 3.2, with the extra unit edge used for `d` odd). -/
theorem q48 (d x y : ℕ) (hd : 2 ≤ d) (hx : d ≤ x) :
    ∃ L, q23 (x + y + 1) L (Multiset.replicate x 1 + Multiset.replicate y d) := by
  have hdiv : ((y + d) / d) * d + (y + d) % d = y + d := by
    rw [mul_comm]; exact Nat.div_add_mod (y + d) d
  have hR : 1 ≤ (y + d) / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hs : (y + d) % d < d := Nat.mod_lt _ (by omega)
  generalize (y + d) / d = R at hdiv hR
  generalize (y + d) % d = s at hdiv hs
  by_cases h1 : s % 2 = 0
  · refine ⟨_, q47 (q27 _ (x - (d - 1)) _ _ (q38 d R s hd hs hR h1)) ?_ ?_⟩
    · omega
    · rw [show R * d + s - d = y by omega, add_left_comm, ← Multiset.replicate_add,
        show x - (d - 1) + (d - 1) = x by omega, add_comm]
  by_cases h2 : s = 1 ∨ (d - s) % 2 = 1 ∨ R = 1
  · refine ⟨_, q47 (q27 _ (x - (d - 1)) _ _
      (q44 d R s hd hs hR (by omega) h2)) ?_ ?_⟩
    · omega
    · rw [show R * d + s - d = y by omega, add_left_comm, ← Multiset.replicate_add,
        show x - (d - 1) + (d - 1) = x by omega, add_comm]
  · push_neg at h2
    obtain ⟨h21, h22, h23⟩ := h2
    have hT := q46 d R (s + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨_, q47 (q27 _ (x - d) _ _ hT) ?_ ?_⟩
    · omega
    · rw [show R * d + (s + 1) - (d + 1) = y by omega, show d + 1 - 1 = d by omega, add_left_comm,
        ← Multiset.replicate_add, show x - d + d = x by omega, add_comm]

/-! ## Cyclic lengths -/

/-- The cyclic length of the edge `{a, b}` of `K_n` on `0, ..., n - 1`. -/
def q49 (n a b : ℕ) : ℕ := min (Nat.dist a b) (n - Nat.dist a b)

/-- The cyclic norm of a residue. -/
def q50 {n : ℕ} (z : ZMod n) : ℕ := min z.val (-z).val

theorem q51 {n : ℕ} (z : ZMod n) : q50 (-z) = q50 z := by
  unfold q50; rw [neg_neg, min_comm]

theorem q52 {n : ℕ} [NeZero n] (a : ℕ) (ha : a < n) : q50 (a : ZMod n) = min a (n - a) := by
  unfold q50
  rw [ZMod.val_natCast_of_lt ha]
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0; simp
  · rw [ZMod.neg_val, if_neg, ZMod.val_natCast_of_lt ha]
    intro h
    have := (ZMod.natCast_eq_zero_iff a n).mp h
    exact absurd (Nat.le_of_dvd h0 this) (by omega)

theorem q53 {n : ℕ} [NeZero n] (a b : ℕ) (ha : a < n) (hb : b < n) :
    q49 n a b = q50 ((a : ZMod n) - (b : ZMod n)) := by
  unfold q49
  rcases le_total b a with h | h
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, ← q52 (a - b) (by omega),
      Nat.cast_sub h]
  · rw [Nat.dist_eq_sub_of_le h, ← q52 (b - a) (by omega), Nat.cast_sub h, ← q51,
      neg_sub]

/-- Multiplying the vertices by `A` multiplies the cyclic lengths by `A`. -/
theorem q54 {n : ℕ} [NeZero n] (A a b : ℕ) (ha : a < n) (hb : b < n) :
    q49 n (A * a % n) (A * b % n) = q50 ((A : ZMod n) * ((Nat.dist a b : ℕ) : ZMod n)) := by
  rw [q53 _ _ (Nat.mod_lt _ (NeZero.pos n)) (Nat.mod_lt _ (NeZero.pos n))]
  simp only [ZMod.natCast_mod, Nat.cast_mul]
  rcases le_total b a with h | h
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, Nat.cast_sub h, mul_sub]
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, ← q51, mul_sub, neg_sub]

theorem q55 {n : ℕ} [NeZero n] (z : ZMod n) : q50 z ≤ n / 2 := by
  unfold q50
  by_cases hz : z = 0
  · subst hz; simp
  · rw [ZMod.neg_val, if_neg hz]
    have := ZMod.val_lt z
    omega

theorem q56 {n : ℕ} [NeZero n] (z : ZMod n) (hz : z ≠ 0) : 1 ≤ q50 z := by
  unfold q50
  rw [ZMod.neg_val, if_neg hz]
  have h1 : z.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  have := ZMod.val_lt z
  omega

theorem q57 {n : ℕ} [NeZero n] (z : ZMod n) (h : q50 z = 1) : z = 1 ∨ z = -1 := by
  unfold q50 at h
  rcases Nat.le_total z.val (-z).val with h' | h'
  · rw [Nat.min_eq_left h'] at h
    left
    rw [← ZMod.natCast_zmod_val z, h, Nat.cast_one]
  · rw [Nat.min_eq_right h'] at h
    right
    rw [← neg_neg z, ← ZMod.natCast_zmod_val (-z), h, Nat.cast_one]

/-! ## From realizations to the statement -/

theorem q58 (n : ℕ) (hn : 1 ≤ n) : q23 n (List.range n) (Multiset.replicate (n - 1) 1) := by
  refine ⟨List.length_range, List.nodup_range, fun v hv => List.mem_range.mp hv, ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [List.range_succ_eq_map]
  · rw [q26, Multiset.coe_replicate]

/-- Multiplying a realization by a unit `A` modulo the prime `n`. -/
theorem q59 (n A : ℕ) [hp : Fact n.Prime] (hA : (A : ZMod n) ≠ 0) (L : List ℕ) (M : Multiset ℕ)
    (h : q23 n L M) :
    ∃ W : List ℕ, W.length = n ∧ W.Nodup ∧ (∀ v ∈ W, v < n) ∧
      (q1 (q49 n) W : Multiset ℕ) = M.map (fun δ : ℕ => q50 ((A : ZMod n) * (δ : ZMod n))) := by
  obtain ⟨hlen, hnd, hbd, _, hM⟩ := h
  refine ⟨L.map (fun v => A * v % n), by simp [hlen], ?_, ?_, ?_⟩
  · apply hnd.map_on
    intro v hv w hw hvw
    have h1 : ((A * v % n : ℕ) : ZMod n) = ((A * w % n : ℕ) : ZMod n) := by rw [hvw]
    simp only [ZMod.natCast_mod, Nat.cast_mul] at h1
    have h2 := mul_left_cancel₀ hA h1
    rw [ZMod.natCast_eq_natCast_iff'] at h2
    rwa [Nat.mod_eq_of_lt (hbd v hv), Nat.mod_eq_of_lt (hbd w hw)] at h2
  · intro v hv
    simp only [List.mem_map] at hv
    obtain ⟨w, _, rfl⟩ := hv
    exact Nat.mod_lt _ hp.out.pos
  · rw [q7, q8 _ (fun a b => q50 ((A : ZMod n) * ((Nat.dist a b : ℕ) : ZMod n))) L
      (fun a ha b hb => q54 A a b (hbd a ha) (hbd b hb))]
    rw [q9 Nat.dist (fun δ => q50 ((A : ZMod n) * (δ : ZMod n))), ← hM, Multiset.map_coe]

theorem q60 (n : ℕ) (W : List ℕ) (hlen : W.length = n) (hnd : W.Nodup)
    (hbd : ∀ v ∈ W, v < n) :
    ∃ p : Equiv.Perm (Fin n), ∀ i : Fin n, (p i).val = W[i.val]'(by omega) := by
  let f : Fin n → Fin n := fun i => ⟨W[i.val]'(by omega), hbd _ (List.getElem_mem _)⟩
  have hf : Function.Injective f := by
    intro i j hij
    have : W[i.val]'(by omega) = W[j.val]'(by omega) := congrArg Fin.val hij
    exact Fin.ext ((hnd.getElem_inj_iff).mp this)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun i => rfl⟩

theorem q61 (n : ℕ) (W : List ℕ) (hlen : W.length = n) (p : Equiv.Perm (Fin n))
    (hp : ∀ i : Fin n, (p i).val = W[i.val]'(by omega)) :
    List.ofFn (fun k : Fin (n - 1) =>
        let δ := Nat.dist (p ⟨k.val, by omega⟩).val (p ⟨k.val + 1, by omega⟩).val
        min δ (n - δ)) = q1 (q49 n) W := by
  subst hlen
  rw [← q11]
  congr 1
  funext k
  simp only [hp, q49]

/-- A multiset with at most two values. -/
theorem q62 (M : Multiset ℕ) (hM : M.toFinset.card ≤ 2) (hne : M ≠ 0) :
    ∃ A B x y : ℕ, M = Multiset.replicate x A + Multiset.replicate y B ∧ A ∈ M ∧
      (y = 0 ∨ (B ∈ M ∧ A ≠ B)) ∧ y ≤ x := by
  have hpos : 0 < M.toFinset.card := by
    rw [Finset.card_pos, Multiset.toFinset_nonempty]; exact hne
  rcases (show M.toFinset.card = 1 ∨ M.toFinset.card = 2 by omega) with h | h
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    have hall : ∀ b ∈ M, b = a := by
      intro b hb
      have : b ∈ M.toFinset := Multiset.mem_toFinset.mpr hb
      rw [ha] at this
      exact Finset.mem_singleton.mp this
    refine ⟨a, a, Multiset.card M, 0, ?_, ?_, Or.inl rfl, Nat.zero_le _⟩
    · rw [Multiset.replicate_zero, add_zero]
      exact Multiset.eq_replicate.mpr ⟨rfl, hall⟩
    · have : a ∈ M.toFinset := by rw [ha]; exact Finset.mem_singleton_self a
      exact Multiset.mem_toFinset.mp this
  · obtain ⟨a, b, hab, hab'⟩ := Finset.card_eq_two.mp h
    have hma : a ∈ M := Multiset.mem_toFinset.mp (by rw [hab']; simp)
    have hmb : b ∈ M := Multiset.mem_toFinset.mp (by rw [hab']; simp)
    have hsplit : M = Multiset.replicate (M.count a) a + Multiset.replicate (M.count b) b := by
      ext c
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
      by_cases hca : c = a
      · subst hca; rw [if_pos rfl, if_neg (Ne.symm hab)]; simp
      · by_cases hcb : c = b
        · subst hcb; rw [if_neg (Ne.symm hca), if_pos rfl]; simp
        · rw [if_neg (Ne.symm hca), if_neg (Ne.symm hcb)]
          apply Multiset.count_eq_zero.mpr
          intro hc
          have : c ∈ M.toFinset := Multiset.mem_toFinset.mpr hc
          rw [hab'] at this
          simp [hca, hcb] at this
    rcases le_total (M.count b) (M.count a) with hle | hle
    · exact ⟨a, b, M.count a, M.count b, hsplit, hma, Or.inr ⟨hmb, hab⟩, hle⟩
    · exact ⟨b, a, M.count b, M.count a, by rw [add_comm]; exact hsplit, hmb,
        Or.inr ⟨hma, Ne.symm hab⟩, hle⟩

/-- Buratti's conjecture for lists with at most two distinct lengths (Horak and Rosa, Theorem 3.2). -/
theorem q63 : ∀ (n : ℕ), n.Prime → 3 ≤ n → ∀ s : Sym (Fin (n / 2)) (n - 1),
    s.val.toFinset.card ≤ 2 → ∃ p : Equiv.Perm (Fin n),
      (↑(List.ofFn fun k : Fin (n - 1) =>
        let d := Nat.dist (p ⟨k.val, by omega⟩).val (p ⟨k.val + 1, by omega⟩).val
        min d (n - d)) : Multiset ℕ) = s.val.map (fun i => i.val + 1) := by
  intro n hn hn3 s hs
  have := Fact.mk hn
  have hodd : n % 2 = 1 := by
    rcases hn.eq_two_or_odd with h | h
    · omega
    · exact h
  have hMcard : Multiset.card (s.val.map (fun i => i.val + 1)) = n - 1 := by
    rw [Multiset.card_map]; exact s.2
  have hMfin : (s.val.map (fun i => i.val + 1)).toFinset.card ≤ 2 := by
    rw [Multiset.toFinset_map]; exact Finset.card_image_le.trans hs
  have hMne : s.val.map (fun i => i.val + 1) ≠ 0 := by
    intro h; rw [h] at hMcard; simp at hMcard; omega
  have hMrange : ∀ a ∈ s.val.map (fun i => i.val + 1), 1 ≤ a ∧ a ≤ n / 2 := by
    intro a ha
    rw [Multiset.mem_map] at ha
    obtain ⟨i, _, rfl⟩ := ha
    exact ⟨by omega, i.isLt⟩
  generalize s.val.map (fun i => i.val + 1) = M at hMcard hMfin hMne hMrange ⊢
  obtain ⟨A, B, x, y, hsplit, hA, hB, hyx⟩ := q62 M hMfin hMne
  have hxy : x + y = n - 1 := by rw [hsplit] at hMcard; simpa using hMcard
  obtain ⟨hA1, hAk⟩ := hMrange A hA
  have hAz : (A : ZMod n) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hgA : q50 ((A : ZMod n) * ((1 : ℕ) : ZMod n)) = A := by
    rw [Nat.cast_one, mul_one, q52 A (by omega)]; omega
  suffices hL : ∃ (L : List ℕ) (C : ℕ), q23 n L (Multiset.replicate x 1 + Multiset.replicate y C) ∧
      (y = 0 ∨ q50 ((A : ZMod n) * (C : ZMod n)) = B) by
    obtain ⟨L, C, hreal, hC⟩ := hL
    obtain ⟨W, hWlen, hWnd, hWbd, hWM⟩ := q59 n A hAz L _ hreal
    obtain ⟨p, hp⟩ := q60 n W hWlen hWnd hWbd
    refine ⟨p, ?_⟩
    rw [q61 n W hWlen p hp, hWM, hsplit, Multiset.map_add, Multiset.map_replicate,
      Multiset.map_replicate, hgA]
    rcases hC with h0 | hC
    · subst h0; simp
    · rw [hC]
  rcases hB with h0 | ⟨hBm, hAB⟩
  · subst h0
    refine ⟨List.range n, 2, ?_, Or.inl rfl⟩
    rw [Multiset.replicate_zero, add_zero, show x = n - 1 by omega]
    exact q58 n (by omega)
  · obtain ⟨hB1, hBk⟩ := hMrange B hBm
    have hBz : (B : ZMod n) ≠ 0 := by
      intro h
      rw [ZMod.natCast_eq_zero_iff] at h
      exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    have hAu : (A : ZMod n) * ((A : ZMod n)⁻¹ * (B : ZMod n)) = B := mul_inv_cancel_left₀ hAz _
    have hu : (A : ZMod n)⁻¹ * (B : ZMod n) ≠ 0 := mul_ne_zero (inv_ne_zero hAz) hBz
    have hC2 : 2 ≤ q50 ((A : ZMod n)⁻¹ * (B : ZMod n)) := by
      have h1 := q56 _ hu
      by_contra h
      rcases q57 ((A : ZMod n)⁻¹ * (B : ZMod n)) (by omega) with h' | h'
      · rw [h', mul_one] at hAu
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hAu
        exact hAB hAu
      · rw [h', mul_neg, mul_one] at hAu
        have hsum : ((A + B : ℕ) : ZMod n) = 0 := by push_cast; rw [← hAu]; ring
        rw [ZMod.natCast_eq_zero_iff] at hsum
        have := Nat.le_of_dvd (by omega) hsum
        omega
    have hCk := q55 ((A : ZMod n)⁻¹ * (B : ZMod n))
    obtain ⟨L, hL⟩ := q48 (q50 ((A : ZMod n)⁻¹ * (B : ZMod n))) x y hC2 (by omega)
    refine ⟨L, q50 ((A : ZMod n)⁻¹ * (B : ZMod n)), ?_, Or.inr ?_⟩
    · rwa [show x + y + 1 = n by omega] at hL
    · have hCu : ((q50 ((A : ZMod n)⁻¹ * (B : ZMod n)) : ℕ) : ZMod n) = (A : ZMod n)⁻¹ * (B : ZMod n) ∨
          ((q50 ((A : ZMod n)⁻¹ * (B : ZMod n)) : ℕ) : ZMod n) = -((A : ZMod n)⁻¹ * (B : ZMod n)) := by
        unfold q50
        rcases Nat.le_total ((A : ZMod n)⁻¹ * (B : ZMod n)).val
          (-((A : ZMod n)⁻¹ * (B : ZMod n))).val with h | h
        · left; rw [Nat.min_eq_left h, ZMod.natCast_zmod_val]
        · right; rw [Nat.min_eq_right h, ZMod.natCast_zmod_val]
      rcases hCu with h | h
      · rw [h, hAu, q52 B (by omega)]; omega
      · rw [h, mul_neg, hAu, q51, q52 B (by omega)]; omega

end OMAa030077H1

theorem OMA.solution : OMA.R_oeis_a030077_R1.H1 := OMAa030077H1.q63
