import OMAStatements.S_mo_339464

-- Problem: chromatic class of graphs of order $n$
-- Upstream: formal-conjectures statements/mo-339464.lean:0 (declaration OMA.S_mo_339464.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)
-- Part 1: Whitney expansion (inclusion-exclusion over edge subsets).
-- Part 2: for n = 1..7 the linear coefficients of all 2^(n(n-1)/2) labelled graphs are computed
-- at once in the kernel by bit-sliced big-number arithmetic (one lane per edge mask):
-- connectivity by reachability rounds, a zeta transform over edge subsets, and a table lookup.
-- Per-lane semantic lemmas tie this computation to the definitions.

namespace MO339464
open OMA.S_mo_339464

/-- index of the edge (i,j), i<j, in the list of edges of K_n ordered by j then i -/
def eidx (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

/-- index of the (unordered) edge {u,v} -/
def adjIdx (u v : ℕ) : ℕ := if u < v then eidx u v else eidx v u

/-- number of edges of K_n -/
def numE (n : ℕ) : ℕ := n * (n - 1) / 2

/-- all lanes c < 2^m set -/
def ones (m : ℕ) : ℕ := 2 ^ (2 ^ m) - 1

/-- lanes c < 2^m with bit k of c set -/
def xpat : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, k => bif k == m then ((2 ^ (2 ^ m) - 1) <<< (2 ^ m))
      else (xpat m k ||| (xpat m k <<< (2 ^ m)))

def bigOr (l : List ℕ) (g : ℕ → ℕ) : ℕ := l.foldr (fun u acc => g u ||| acc) 0

/-- one round of reachability propagation (lane c = edge mask c) -/
def round (n m : ℕ) (R : List ℕ) : List ℕ :=
  (List.range n).map fun v =>
    R.getD v 0 ||| bigOr (List.range n)
      (fun u => bif u == v then 0 else (R.getD u 0 &&& xpat m (adjIdx u v)))

def rounds (n m : ℕ) : ℕ → List ℕ → List ℕ
  | 0, R => R
  | k + 1, R => rounds n m k (round n m R)

def R0 (n m : ℕ) : List ℕ := (List.range n).map fun v => bif v == 0 then ones m else 0

def conn (n m : ℕ) : ℕ := (rounds n m (n - 1) (R0 n m)).foldr (fun r acc => r &&& acc) (ones m)

def parity (m : ℕ) : ℕ := (List.range m).foldr (fun k acc => xpat m k ^^^ acc) 0

/-- bit-sliced ripple-carry addition (planes LSB first) -/
def addP : List ℕ → List ℕ → ℕ → List ℕ
  | a :: as, b :: bs, c => (a ^^^ b ^^^ c) :: addP as bs ((a &&& b) ||| (c &&& (a ^^^ b)))
  | _, _, _ => []

/-- zeta-transform pass for coordinate j: lane c += lane (c - 2^j) when bit j of c is set -/
def zetaPass (m : ℕ) (P : List ℕ) (j : ℕ) : List ℕ :=
  addP P (P.map fun p => (p &&& (ones m ^^^ xpat m j)) <<< (2 ^ j)) 0

/-- number of bit planes (values are computed modulo 2^K) -/
def K : ℕ := 23

def planes0 (n m : ℕ) : List ℕ :=
  conn n m :: List.replicate (K - 1) (conn n m &&& parity m)

def planes (n m : ℕ) : List ℕ := (List.range m).foldl (zetaPass m) (planes0 n m)

/-- table lookup on MSB-first planes: lane c is set iff `tbl` has bit (value of lane c) -/
def lookup (o : ℕ) : List ℕ → ℕ → ℕ
  | [], tbl => bif tbl % 2 == 1 then o else 0
  | p :: ps, tbl => bif tbl == 0 then 0 else
      ((p &&& lookup o ps (tbl >>> (2 ^ ps.length))) |||
        ((o ^^^ p) &&& lookup o ps (tbl % (2 ^ (2 ^ ps.length)))))

def tcode (s : ℤ) : ℕ := (s % (2 ^ K : ℤ)).toNat

def tableOf (vals : List ℤ) : ℕ := vals.foldr (fun s acc => (2 ^ tcode s) ||| acc) 0

def check (n : ℕ) (vals : List ℤ) : Bool :=
  (lookup (ones (numE n)) (planes n (numE n)).reverse (tableOf vals) == ones (numE n)) &&
    vals.all (fun s => lookup (ones (numE n)) (planes n (numE n)).reverse (2 ^ tcode s) != 0)

-- Semantic (per-lane) definitions

/-- value of lane c of LSB-first planes -/
def valLSB : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, c => (if p.testBit c then 1 else 0) + 2 * valLSB ps c

/-- value of lane c of MSB-first planes -/
def valMSB : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, c => (if p.testBit c then 2 ^ ps.length else 0) + valMSB ps c

/-- per-lane reachability from vertex 0 within k steps, in the graph with edge mask c -/
def reachLane (n c : ℕ) : ℕ → ℕ → Bool
  | 0, v => v == 0
  | k + 1, v => reachLane n c k v ||
      (List.range n).any (fun u => (u != v) && reachLane n c k u && c.testBit (adjIdx u v))

/-- the edge set encoded by the mask c -/
def decode (n c : ℕ) : Finset (Fin n × Fin n) :=
  (possibleEdges n).filter (fun e => c.testBit (eidx e.1 e.2))

/-- the linear coefficient -/
noncomputable def a1 {n : ℕ} (E : Finset (Fin n × Fin n)) : ℤ := (chromaticPolynomial E).coeff 1

/-- zeta sums after processing the edge indices below j -/
noncomputable def zsum (n : ℕ) (g : Finset (Fin n × Fin n) → ℤ) (j c : ℕ) : ℤ :=
  ∑ F ∈ ((decode n c).filter (fun e => eidx e.1 e.2 < j)).powerset,
    g (F ∪ (decode n c).filter (fun e => j ≤ eidx e.1 e.2))

/-! ## Group B1 : bit-pattern semantics -/

theorem B1_any_congr {l : List ℕ} {p q : ℕ → Bool} (h : ∀ a ∈ l, p a = q a) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem B1_all_congr {l : List ℕ} {p q : ℕ → Bool} (h : ∀ a ∈ l, p a = q a) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem testBit_ones (m c : ℕ) : (ones m).testBit c = decide (c < 2 ^ m) := by
  unfold ones
  exact Nat.testBit_two_pow_sub_one _ _

theorem B1_testBit_top (m c : ℕ) (hc : c < 2 ^ (m + 1)) :
    c.testBit m = decide (2 ^ m ≤ c) := by
  by_cases h : 2 ^ m ≤ c
  · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h hc]
    simp [h]
  · rw [Nat.testBit_lt_two_pow (by omega)]
    simp [h]

theorem testBit_xpat (m k c : ℕ) (hk : k < m) :
    (xpat m k).testBit c = (decide (c < 2 ^ m) && c.testBit k) := by
  induction m generalizing c with
  | zero => omega
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    by_cases hkm : k = m
    · subst hkm
      simp only [xpat, beq_self_eq_true, cond_true, Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one]
      by_cases hc : c < 2 ^ (k + 1)
      · rw [B1_testBit_top k c hc]
        by_cases h2 : 2 ^ k ≤ c
        · simp [h2, hc]
          omega
        · simp [h2, hc]
      · have : ¬ c - 2 ^ k < 2 ^ k := by omega
        simp [hc, this]
    · have hk' : k < m := by omega
      have hb : (k == m) = false := by simp [hkm]
      have ih' : ∀ c, (xpat m k).testBit c = (decide (c < 2 ^ m) && c.testBit k) :=
        fun c => ih c hk'
      simp only [xpat, hb, cond_false, Nat.testBit_or, Nat.testBit_shiftLeft, ih']
      by_cases h1 : c < 2 ^ m
      · have : ¬ c ≥ 2 ^ m := by omega
        have h2 : c < 2 ^ (m + 1) := by omega
        simp [h1, h2, this]
      · by_cases h2 : c < 2 ^ (m + 1)
        · have h3 : c - 2 ^ m < 2 ^ m := by omega
          have h4 : c ≥ 2 ^ m := by omega
          have hceq : c = 2 ^ m + (c - 2 ^ m) := by omega
          have : c.testBit k = (c - 2 ^ m).testBit k := by
            conv_lhs => rw [hceq]
            exact Nat.testBit_two_pow_add_gt hk' _
          simp [h1, h2, h3, h4, this]
        · have h3 : ¬ c - 2 ^ m < 2 ^ m := by omega
          simp [h1, h2, h3]

theorem testBit_bigOr (l : List ℕ) (g : ℕ → ℕ) (c : ℕ) :
    (bigOr l g).testBit c = l.any (fun u => (g u).testBit c) := by
  induction l with
  | nil => simp [bigOr]
  | cons a l ih =>
    simp only [bigOr, List.foldr_cons, Nat.testBit_or, List.any_cons] at ih ⊢
    rw [ih]

theorem eidx_lt {i j n : ℕ} (hij : i < j) (hj : j < n) : eidx i j < numE n := by
  unfold eidx numE
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : (j' + 1) * j' + 2 * (j' + 1) = (j' + 2) * (j' + 1) := by ring
  have h2 : ((j' + 1) * j' + 2 * (j' + 1)) / 2 = (j' + 1) * j' / 2 + (j' + 1) :=
    Nat.add_mul_div_left _ _ (by norm_num)
  have h3 : (j' + 2) * (j' + 1) ≤ (n' + 1) * n' :=
    Nat.mul_le_mul (by omega) (by omega)
  have h4 : (j' + 2) * (j' + 1) / 2 ≤ (n' + 1) * n' / 2 := Nat.div_le_div_right h3
  rw [h1] at h2
  omega

theorem adjIdx_lt {u v n : ℕ} (hu : u < n) (hv : v < n) (huv : u ≠ v) : adjIdx u v < numE n := by
  unfold adjIdx
  split_ifs with h
  · exact eidx_lt h hv
  · exact eidx_lt (by omega) hu

theorem B1_rounds_succ (n m k : ℕ) (R : List ℕ) :
    rounds n m (k + 1) R = round n m (rounds n m k R) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    show rounds n m (k + 1) (round n m R) = round n m (rounds n m (k + 1) R)
    rw [ih]
    rfl

theorem B1_getD_map_range (n v : ℕ) (f : ℕ → ℕ) (hv : v < n) :
    ((List.range n).map f).getD v 0 = f v := by
  simp [List.getD_eq_getElem?_getD, hv]

theorem rounds_getD_testBit (n k v c : ℕ) (hv : v < n) (hc : c < 2 ^ numE n) :
    ((rounds n (numE n) k (R0 n (numE n))).getD v 0).testBit c = reachLane n c k v := by
  induction k generalizing v with
  | zero =>
    simp only [rounds, R0, reachLane]
    rw [B1_getD_map_range n v _ hv]
    by_cases h0 : v = 0
    · subst h0
      simp [testBit_ones, hc]
    · have : (v == 0) = false := by simp [h0]
      simp [this]
  | succ k ih =>
    rw [B1_rounds_succ]
    simp only [round, reachLane]
    rw [B1_getD_map_range n v _ hv, Nat.testBit_or, ih v hv, testBit_bigOr]
    congr 1
    apply B1_any_congr
    intro u hu
    have hu' : u < n := List.mem_range.mp hu
    by_cases huv : u = v
    · subst huv
      simp
    · have hb : (u == v) = false := by simp [huv]
      have hb' : (u != v) = true := by simp [huv]
      rw [hb, hb', cond_false, Nat.testBit_and, ih u hu',
        testBit_xpat _ _ _ (adjIdx_lt hu' hv huv)]
      simp [hc]

theorem B1_length_round (n m : ℕ) (R : List ℕ) : (round n m R).length = n := by
  simp [round]

theorem B1_length_rounds (n m k : ℕ) (R : List ℕ) (hR : R.length = n) :
    (rounds n m k R).length = n := by
  induction k generalizing R with
  | zero => exact hR
  | succ k ih =>
    show (rounds n m k (round n m R)).length = n
    exact ih _ (B1_length_round n m R)

theorem B1_eq_map_range (L : List ℕ) :
    L = (List.range L.length).map (fun v => L.getD v 0) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, h1]

theorem B1_testBit_foldr_and (L : List ℕ) (x c : ℕ) :
    (L.foldr (fun r acc => r &&& acc) x).testBit c =
      (L.all (fun r => r.testBit c) && x.testBit c) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldr_cons, Nat.testBit_and, List.all_cons, ih, Bool.and_assoc]

theorem conn_testBit (n c : ℕ) (hc : c < 2 ^ numE n) :
    (conn n (numE n)).testBit c = (List.range n).all (fun v => reachLane n c (n - 1) v) := by
  unfold conn
  rw [B1_testBit_foldr_and, testBit_ones]
  have hlen : (rounds n (numE n) (n - 1) (R0 n (numE n))).length = n :=
    B1_length_rounds _ _ _ _ (by simp [R0])
  rw [B1_eq_map_range (rounds n (numE n) (n - 1) (R0 n (numE n))), List.all_map, hlen]
  simp only [hc, decide_true, Bool.and_true]
  apply B1_all_congr
  intro v hv
  exact rounds_getD_testBit n (n - 1) v c (List.mem_range.mp hv) hc

theorem B1_testBit_foldr_xor (m c : ℕ) (hc : c < 2 ^ m) (l : List ℕ) (hl : ∀ k ∈ l, k < m) :
    (l.foldr (fun k acc => xpat m k ^^^ acc) 0).testBit c =
      decide (((l.filter (fun k => c.testBit k)).length) % 2 = 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a < m := hl a (by simp)
    have ih' := ih (fun k hk => hl k (by simp [hk]))
    simp only [List.foldr_cons, Nat.testBit_xor, ih', testBit_xpat m a c ha, hc,
      decide_true, Bool.true_and, List.filter_cons]
    cases hb : c.testBit a
    · simp
    · simp only [if_true, List.length_cons]
      rcases Nat.mod_two_eq_zero_or_one (List.filter (fun k => c.testBit k) l).length with h | h
      · simp [h, Nat.add_mod]
      · simp [h, Nat.add_mod]

theorem parity_testBit (m c : ℕ) (hc : c < 2 ^ m) :
    (parity m).testBit c =
      decide ((((List.range m).filter (fun k => c.testBit k)).length) % 2 = 1) := by
  unfold parity
  exact B1_testBit_foldr_xor m c hc _ (fun k hk => List.mem_range.mp hk)

theorem testBit_tableOf (vals : List ℤ) (x : ℕ) :
    (tableOf vals).testBit x = vals.any (fun s => tcode s == x) := by
  unfold tableOf
  induction vals with
  | nil => simp
  | cons s vals ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Nat.testBit_two_pow, List.any_cons, ih]
    by_cases h : tcode s = x <;> simp [h]

/-! ## Group B1 (statements only, proved elsewhere) -/



/-! ## Group B2 : bit-sliced arithmetic semantics -/

theorem valLSB_lt (l : List ℕ) (c : ℕ) : valLSB l c < 2 ^ l.length := by
  induction l with
  | nil => simp [valLSB]
  | cons p ps ih =>
    simp only [valLSB, List.length_cons, pow_succ]
    split <;> omega

theorem length_addP (a b : List ℕ) (cr : ℕ) (h : a.length = b.length) :
    (addP a b cr).length = a.length := by
  induction a generalizing b cr with
  | nil => cases b <;> simp [addP]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [addP, List.length_cons]
      rw [ih ys _ (by simpa using h)]

theorem B2_mod (s X L : ℕ) (hs : s ≤ 1) :
    (s + 2 * X) % 2 ^ (L + 1) = s + 2 * (X % 2 ^ L) := by
  have h1 := Nat.div_add_mod X (2 ^ L)
  have h2 := Nat.mod_lt X (Nat.two_pow_pos L)
  rw [pow_succ]
  have e : s + 2 * X = (s + 2 * (X % 2 ^ L)) + (2 ^ L * 2) * (X / 2 ^ L) := by
    generalize X / 2 ^ L = q at *
    generalize X % 2 ^ L = r at *
    generalize 2 ^ L = A at *
    subst h1
    ring
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  omega

theorem B2_fa (p q r : Bool) (Vx Vy L : ℕ) :
    (if (p ^^ q ^^ r) = true then 1 else 0) +
        2 * ((Vx + Vy + if (p && q || r && (p ^^ q)) = true then 1 else 0) % 2 ^ L) =
      ((if p = true then 1 else 0) + 2 * Vx + ((if q = true then 1 else 0) + 2 * Vy) +
        if r = true then 1 else 0) % 2 ^ (L + 1) := by
  have e : (if p = true then 1 else 0) + 2 * Vx + ((if q = true then 1 else 0) + 2 * Vy) +
      (if r = true then 1 else 0) = (if (p ^^ q ^^ r) = true then 1 else 0) +
        2 * (Vx + Vy + if (p && q || r && (p ^^ q)) = true then 1 else 0) := by
    cases p <;> cases q <;> cases r <;> simp <;> omega
  rw [e, B2_mod]
  split <;> omega

theorem valLSB_addP (a b : List ℕ) (cr c : ℕ) (h : a.length = b.length) :
    valLSB (addP a b cr) c =
      (valLSB a c + valLSB b c + (if cr.testBit c then 1 else 0)) % 2 ^ a.length := by
  induction a generalizing b cr with
  | nil => cases b <;> simp [addP, valLSB] <;> omega
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      have h': xs.length = ys.length := by simpa using h
      simp only [addP, valLSB, List.length_cons]
      rw [ih ys _ h']
      simp only [Nat.testBit_xor, Nat.testBit_land, Nat.testBit_lor]
      exact B2_fa _ _ _ _ _ _

theorem length_zetaPass (m j : ℕ) (P : List ℕ) : (zetaPass m P j).length = P.length := by
  unfold zetaPass
  rw [length_addP]
  simp

theorem B2_valLSB_map (P : List ℕ) (f : ℕ → ℕ) (c d : ℕ) (b : Bool)
    (hf : ∀ p, (f p).testBit c = (p.testBit d && b)) :
    valLSB (P.map f) c = if b = true then valLSB P d else 0 := by
  induction P with
  | nil => simp [valLSB]
  | cons p ps ih =>
    simp only [List.map_cons, valLSB, ih, hf]
    cases b <;> simp

theorem B2_sub_testBit (c j : ℕ) (h : 2 ^ j ≤ c) :
    (c - 2 ^ j).testBit j = !(c.testBit j) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have e : (c - 2 ^ j) / 2 ^ j = c / 2 ^ j - 1 := by
    have := Nat.sub_mul_div c (2 ^ j) 1
    simpa using this
  have hq : 1 ≤ c / 2 ^ j := (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).2 (by simpa using h)
  rw [e]
  by_cases h3 : c / 2 ^ j % 2 = 1
  · have : (c / 2 ^ j - 1) % 2 = 0 := by omega
    simp [h3, this]
  · have : (c / 2 ^ j - 1) % 2 = 1 := by omega
    simp [h3, this]

theorem B2_zeta_bit (m j c p : ℕ) (hj : j < m) (hc : c < 2 ^ m) :
    ((p &&& (ones m ^^^ xpat m j)) <<< (2 ^ j)).testBit c =
      (p.testBit (c - 2 ^ j) && c.testBit j) := by
  rw [Nat.testBit_shiftLeft, Nat.testBit_land, Nat.testBit_xor, testBit_ones,
    testBit_xpat m j _ hj]
  cases hb : c.testBit j
  · by_cases hle : 2 ^ j ≤ c
    · have := B2_sub_testBit c j hle
      rw [hb] at this
      simp [this]
    · simp [hle]
  · have hle : 2 ^ j ≤ c := Nat.ge_two_pow_of_testBit hb
    have := B2_sub_testBit c j hle
    rw [hb] at this
    have hlt : c - 2 ^ j < 2 ^ m := lt_of_le_of_lt (Nat.sub_le _ _) hc
    simp [this, hle, hlt]

theorem valLSB_zetaPass (m j c : ℕ) (P : List ℕ) (hj : j < m) (hc : c < 2 ^ m) :
    valLSB (zetaPass m P j) c =
      (valLSB P c + if c.testBit j then valLSB P (c - 2 ^ j) else 0) % 2 ^ P.length := by
  unfold zetaPass
  rw [valLSB_addP _ _ _ _ (by simp)]
  rw [B2_valLSB_map P _ c (c - 2 ^ j) (c.testBit j) (fun p => B2_zeta_bit m j c p hj hc)]
  simp [Nat.zero_testBit]

theorem B2_valMSB_append (l : List ℕ) (p c : ℕ) :
    valMSB (l ++ [p]) c = 2 * valMSB l c + (if p.testBit c then 1 else 0) := by
  induction l with
  | nil => simp [valMSB]
  | cons x xs ih =>
    simp only [List.cons_append, valMSB, ih, List.length_append, List.length_cons,
      List.length_nil, pow_succ]
    split <;> omega

theorem valMSB_reverse (l : List ℕ) (c : ℕ) : valMSB l.reverse c = valLSB l c := by
  induction l with
  | nil => simp [valMSB, valLSB]
  | cons p ps ih =>
    rw [List.reverse_cons, B2_valMSB_append, ih, valLSB]
    omega

theorem B2_valMSB_lt (l : List ℕ) (c : ℕ) : valMSB l c < 2 ^ l.length := by
  induction l with
  | nil => simp [valMSB]
  | cons p ps ih =>
    simp only [valMSB, List.length_cons, pow_succ]
    split <;> omega

theorem testBit_lookup (o : ℕ) (ps : List ℕ) (tbl c : ℕ) :
    (lookup o ps tbl).testBit c = (o.testBit c && tbl.testBit (valMSB ps c)) := by
  induction ps generalizing tbl with
  | nil =>
    simp only [lookup, valMSB, Nat.testBit_zero]
    by_cases h : tbl % 2 = 1
    · simp [h]
    · have h' : tbl % 2 = 0 := by omega
      simp [h']
  | cons p ps ih =>
    by_cases h0 : tbl = 0
    · subst h0
      simp [lookup]
    · have hV := B2_valMSB_lt ps c
      have hb : (tbl == 0) = false := by simp [h0]
      simp only [lookup, hb, cond_false, Nat.testBit_lor, Nat.testBit_land, Nat.testBit_xor,
        ih, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, valMSB, hV, decide_true,
        Bool.true_and]
      cases hp : p.testBit c <;> cases ho : o.testBit c <;> simp [Nat.add_comm]

theorem length_planes0 (n m : ℕ) : (planes0 n m).length = K := by
  simp [planes0, K]

theorem B2_valLSB_replicate (r x c : ℕ) :
    valLSB (List.replicate r x) c = if x.testBit c then 2 ^ r - 1 else 0 := by
  induction r with
  | zero => simp [valLSB]
  | succ r ih =>
    rw [List.replicate_succ, valLSB, ih]
    have := Nat.one_le_two_pow (n := r)
    rw [pow_succ]
    split <;> omega

theorem valLSB_planes0 (n m c : ℕ) :
    valLSB (planes0 n m) c =
      if (conn n m).testBit c then (if (parity m).testBit c then 2 ^ K - 1 else 1) else 0 := by
  rw [planes0, valLSB, B2_valLSB_replicate, Nat.testBit_land]
  cases (conn n m).testBit c <;> cases (parity m).testBit c <;> simp [K]

/-! ## Group G : graph side -/

theorem adj_decode (n c : ℕ) (u v : Fin n) :
    (graph (decode n c)).Adj u v ↔ u ≠ v ∧ c.testBit (adjIdx u v) = true := by
  show (u ≠ v ∧ ((u, v) ∈ decode n c ∨ (v, u) ∈ decode n c)) ↔ _
  simp only [decode, possibleEdges, Finset.mem_filter, Finset.mem_univ, true_and, adjIdx]
  constructor
  · rintro ⟨hne, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · have h1' : (u : ℕ) < v := h1
      exact ⟨hne, by rw [if_pos h1']; exact h2⟩
    · have h1' : (v : ℕ) < u := h1
      exact ⟨hne, by rw [if_neg (by omega)]; exact h2⟩
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    by_cases huv : (u : ℕ) < v
    · rw [if_pos huv] at h
      exact Or.inl ⟨huv, h⟩
    · rw [if_neg huv] at h
      have hne' : (u : ℕ) ≠ v := fun e => hne (Fin.ext e)
      have hvu : v < u := by
        show (v : ℕ) < u
        omega
      exact Or.inr ⟨hvu, h⟩

theorem G_walk_cases {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    p.length = 0 ∨ ∃ (w : V) (_ : G.Adj a w) (q : G.Walk w b), p.length = q.length + 1 := by
  cases p with
  | nil => exact Or.inl rfl
  | cons h q => exact Or.inr ⟨_, h, q, rfl⟩

theorem G_reach_walk (n c : ℕ) (hn : 0 < n) (k : ℕ) :
    ∀ v : Fin n, reachLane n c k v = true ↔
      ∃ p : (graph (decode n c)).Walk ⟨0, hn⟩ v, p.length ≤ k := by
  induction k with
  | zero =>
    intro v
    simp only [reachLane, beq_iff_eq, Nat.le_zero]
    constructor
    · intro h
      have hv : v = ⟨0, hn⟩ := Fin.ext h
      subst hv
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    · rintro ⟨p, hp⟩
      have := SimpleGraph.Walk.eq_of_length_eq_zero hp
      rw [← this]
  | succ k ih =>
    intro v
    simp only [reachLane, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, bne_iff_ne]
    constructor
    · rintro (h | ⟨u, hu, ⟨huv, hk⟩, hb⟩)
      · obtain ⟨p, hp⟩ := (ih v).1 h
        exact ⟨p, by omega⟩
      · obtain ⟨p, hp⟩ := (ih ⟨u, hu⟩).1 hk
        have hadj : (graph (decode n c)).Adj ⟨u, hu⟩ v := by
          rw [adj_decode]
          refine ⟨fun e => huv (congrArg Fin.val e), hb⟩
        refine ⟨p.concat hadj, ?_⟩
        rw [SimpleGraph.Walk.length_concat]
        omega
    · rintro ⟨p, hp⟩
      rcases G_walk_cases p.reverse with h0 | ⟨w, hw, q, hq⟩
      · left
        rw [ih]
        refine ⟨p, ?_⟩
        rw [SimpleGraph.Walk.length_reverse] at h0
        omega
      · right
        rw [SimpleGraph.Walk.length_reverse] at hq
        refine ⟨w, w.isLt, ⟨?_, ?_⟩, ?_⟩
        · intro e
          exact hw.ne (Fin.ext e).symm
        · rw [ih]
          refine ⟨q.reverse, ?_⟩
          rw [SimpleGraph.Walk.length_reverse]
          omega
        · exact ((adj_decode n c w v).1 hw.symm).2

theorem reachLane_iff (n c : ℕ) (hn : 0 < n) (v : Fin n) :
    reachLane n c (n - 1) v = true ↔ (graph (decode n c)).Reachable ⟨0, hn⟩ v := by
  rw [G_reach_walk n c hn]
  constructor
  · rintro ⟨p, _⟩
    exact ⟨p⟩
  · rintro ⟨p⟩
    refine ⟨p.bypass, ?_⟩
    have := (SimpleGraph.Walk.bypass_isPath p).length_lt
    rw [Fintype.card_fin] at this
    omega

theorem card_cc_eq_one_iff {n : ℕ} (E : Finset (Fin n × Fin n)) (hn : 0 < n) :
    Nat.card (graph E).ConnectedComponent = 1 ↔ ∀ v : Fin n, (graph E).Reachable ⟨0, hn⟩ v := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨hs, _⟩ v
    exact SimpleGraph.ConnectedComponent.eq.1 (Subsingleton.elim _ _)
  · intro h
    refine ⟨⟨fun c1 c2 => ?_⟩, ⟨(graph E).connectedComponentMk ⟨0, hn⟩⟩⟩
    induction c1 using SimpleGraph.ConnectedComponent.ind with
    | h a =>
    induction c2 using SimpleGraph.ConnectedComponent.ind with
    | h b =>
    exact SimpleGraph.ConnectedComponent.eq.2 ((h a).symm.trans (h b))

/-! ## Group B1 (used) -/


/-! ## Group Z : sums, zeta transform, encoding -/

theorem a1_eq {n : ℕ} (E : Finset (Fin n × Fin n)) :
    a1 E = ∑ F ∈ E.powerset,
      (-1 : ℤ) ^ F.card * (if Nat.card (graph F).ConnectedComponent = 1 then 1 else 0) := by
  unfold a1 chromaticPolynomial
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases h : Nat.card (graph F).ConnectedComponent = 1
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem abs_a1_le {n : ℕ} (E : Finset (Fin n × Fin n)) : |a1 E| ≤ 2 ^ E.card := by
  rw [a1_eq]
  calc |∑ F ∈ E.powerset,
        (-1 : ℤ) ^ F.card * (if Nat.card (graph F).ConnectedComponent = 1 then 1 else 0)|
      ≤ ∑ F ∈ E.powerset,
        |(-1 : ℤ) ^ F.card * (if Nat.card (graph F).ConnectedComponent = 1 then 1 else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ F ∈ E.powerset, (1 : ℤ) := by
        apply Finset.sum_le_sum
        intro F _
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        split_ifs <;> simp
    _ = 2 ^ E.card := by simp [Finset.card_powerset]

theorem Z1_T_succ (b : ℕ) : (b + 1) * (b + 1 - 1) / 2 = b * (b - 1) / 2 + b := by
  cases b with
  | zero => rfl
  | succ k =>
    have h1 : k + 1 + 1 - 1 = k + 1 := rfl
    have h2 : k + 1 - 1 = k := rfl
    rw [h1, h2]
    have h3 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [h3, Nat.add_mul_div_left _ _ (by norm_num)]

theorem Z1_T_mono {b b' : ℕ} (h : b ≤ b') : b * (b - 1) / 2 ≤ b' * (b' - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

theorem Z1_lt_of_lt {a b a' b' : ℕ} (ha : a < b) (hb : b < b') :
    eidx a b < eidx a' b' := by
  unfold eidx
  have h1 := Z1_T_mono (show b + 1 ≤ b' from hb)
  have h2 := Z1_T_succ b
  omega

theorem eidx_inj {n : ℕ} {e e' : Fin n × Fin n} (he : e ∈ possibleEdges n)
    (he' : e' ∈ possibleEdges n) (h : eidx e.1 e.2 = eidx e'.1 e'.2) : e = e' := by
  unfold possibleEdges at he he'
  rw [Finset.mem_filter] at he he'
  have hlt : (e.1 : ℕ) < e.2 := he.2
  have hlt' : (e'.1 : ℕ) < e'.2 := he'.2
  have hb : (e.2 : ℕ) = e'.2 := by
    rcases lt_trichotomy (e.2 : ℕ) e'.2 with h3 | h3 | h3
    · have := Z1_lt_of_lt (a' := (e'.1 : ℕ)) hlt h3
      omega
    · exact h3
    · have := Z1_lt_of_lt (a' := (e.1 : ℕ)) hlt' h3
      omega
  have ha : (e.1 : ℕ) = e'.1 := by
    unfold eidx at h
    rw [hb] at h
    omega
  exact Prod.ext (Fin.ext ha) (Fin.ext hb)

theorem Z1_mem_decode {n c : ℕ} {e : Fin n × Fin n} :
    e ∈ decode n c ↔ e ∈ possibleEdges n ∧ c.testBit (eidx e.1 e.2) = true := by
  unfold decode
  rw [Finset.mem_filter]

theorem Z1_lt_of_mem {n : ℕ} {e : Fin n × Fin n} (he : e ∈ possibleEdges n) :
    eidx e.1 e.2 < numE n := by
  unfold possibleEdges at he
  rw [Finset.mem_filter] at he
  exact eidx_lt he.2 e.2.isLt

theorem card_decode (n c : ℕ)
    (hsurj : ∀ k < numE n, ∃ e ∈ possibleEdges n, eidx e.1 e.2 = k) :
    (decode n c).card = ((List.range (numE n)).filter (fun k => c.testBit k)).length := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _), List.toFinset_filter,
    List.toFinset_range]
  refine Finset.card_bij (fun e _ => eidx e.1 e.2) ?_ ?_ ?_
  · intro e he
    rw [Z1_mem_decode] at he
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Z1_lt_of_mem he.1, he.2⟩
  · intro e₁ h₁ e₂ h₂ h
    rw [Z1_mem_decode] at h₁ h₂
    exact eidx_inj h₁.1 h₂.1 h
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨e, he, hek⟩ := hsurj k hk.1
    refine ⟨e, ?_, hek⟩
    rw [Z1_mem_decode, hek]
    exact ⟨he, hk.2⟩

theorem powerset_eq_image (n : ℕ)
    (hsurj : ∀ k < numE n, ∃ e ∈ possibleEdges n, eidx e.1 e.2 = k)
    (hcard : (possibleEdges n).card = numE n) :
    (possibleEdges n).powerset = (Finset.range (2 ^ numE n)).image (decode n) := by
  have hsub : (Finset.range (2 ^ numE n)).image (decode n) ⊆ (possibleEdges n).powerset := by
    intro E hE
    rw [Finset.mem_image] at hE
    obtain ⟨c, _, rfl⟩ := hE
    rw [Finset.mem_powerset]
    exact Finset.filter_subset _ _
  have hinj : Set.InjOn (decode n) (Finset.range (2 ^ numE n) : Set ℕ) := by
    intro c hc c' hc' h
    rw [Finset.coe_range, Set.mem_Iio] at hc hc'
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < numE n
    · obtain ⟨e, he, hek⟩ := hsurj k hk
      have key : e ∈ decode n c ↔ e ∈ decode n c' := by rw [h]
      rw [Z1_mem_decode, Z1_mem_decode, hek] at key
      cases hb : c.testBit k <;> cases hb' : c'.testBit k <;> simp_all
    · have hpow : 2 ^ numE n ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]
  have hc : ((Finset.range (2 ^ numE n)).image (decode n)).card = 2 ^ numE n := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [hc, Finset.card_powerset, hcard]

/-! ## Group B1 (statement only) -/


/-! ## Group Z (statement only) -/


/-! ## Z2 : zeta-sum lemmas -/

theorem Z2_testBit_sub_two_pow {c j : ℕ} (hcj : c.testBit j = true) (i : ℕ) :
    (c - 2 ^ j).testBit i = (c.testBit i && i != j) := by
  have hpos : 0 < 2 ^ (j + 1) := Nat.two_pow_pos _
  have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  have hrlt : c % 2 ^ (j + 1) < 2 ^ (j + 1) := Nat.mod_lt _ hpos
  have hrj : (c % 2 ^ (j + 1)).testBit j = true := by
    rw [Nat.testBit_mod_two_pow]; simp [hcj]
  have hc : c = 2 ^ (j + 1) * (c / 2 ^ (j + 1)) + c % 2 ^ (j + 1) :=
    (Nat.div_add_mod c _).symm
  generalize c / 2 ^ (j + 1) = q at hc
  generalize c % 2 ^ (j + 1) = r at hc hrlt hrj
  subst hc
  have hle : 2 ^ j ≤ r := by
    by_contra h
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_not_le h)] at hrj
    exact Bool.false_ne_true hrj
  obtain ⟨s, rfl⟩ : ∃ s, r = 2 ^ j + s := ⟨r - 2 ^ j, by omega⟩
  have hslt : s < 2 ^ j := by omega
  have hslt' : s < 2 ^ (j + 1) := by omega
  have hsub : 2 ^ (j + 1) * q + (2 ^ j + s) - 2 ^ j = 2 ^ (j + 1) * q + s := by omega
  rw [hsub, Nat.testBit_two_pow_mul_add _ hslt', Nat.testBit_two_pow_mul_add _ hrlt]
  by_cases hi : i < j + 1
  · rw [if_pos hi, if_pos hi]
    rcases Nat.lt_or_ge i j with h | h
    · rw [Nat.testBit_two_pow_add_gt h]
      simp [Nat.ne_of_lt h]
    · obtain rfl : i = j := by omega
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hslt]
      simp
  · rw [if_neg hi, if_neg hi]
    have : i ≠ j := by omega
    simp [this]

theorem Z2_testBit_sub_two_pow_iff {c j : ℕ} (hcj : c.testBit j = true) (i : ℕ) :
    (c - 2 ^ j).testBit i = true ↔ c.testBit i = true ∧ i ≠ j := by
  rw [Z2_testBit_sub_two_pow hcj]
  simp

theorem zsum_zero (n : ℕ) (g : Finset (Fin n × Fin n) → ℤ) (c : ℕ) :
    zsum n g 0 c = g (decode n c) := by
  unfold zsum
  have h1 : (decode n c).filter (fun e => eidx e.1 e.2 < 0) = ∅ := by
    apply Finset.filter_false_of_mem
    intro e _
    omega
  have h2 : (decode n c).filter (fun e => 0 ≤ eidx e.1 e.2) = decode n c := by
    apply Finset.filter_true_of_mem
    intro e _
    omega
  rw [h1, h2, Finset.powerset_empty, Finset.sum_singleton, Finset.empty_union]

theorem zsum_full (n : ℕ) (g : Finset (Fin n × Fin n) → ℤ) (c : ℕ) :
    zsum n g (numE n) c = ∑ F ∈ (decode n c).powerset, g F := by
  unfold zsum
  have hlt : ∀ e ∈ decode n c, eidx e.1 e.2 < numE n := by
    intro e he
    have he' : e ∈ possibleEdges n := (Finset.mem_filter.mp he).1
    have hlt' : e.1 < e.2 := (Finset.mem_filter.mp he').2
    exact eidx_lt (Fin.lt_def.mp hlt') e.2.isLt
  have h1 : (decode n c).filter (fun e => eidx e.1 e.2 < numE n) = decode n c :=
    Finset.filter_true_of_mem hlt
  have h2 : (decode n c).filter (fun e => numE n ≤ eidx e.1 e.2) = ∅ := by
    apply Finset.filter_false_of_mem
    intro e he
    have := hlt e he
    omega
  rw [h1, h2]
  simp only [Finset.union_empty]

theorem zsum_succ (n : ℕ) (g : Finset (Fin n × Fin n) → ℤ) (j c : ℕ)
    (hsurj : ∀ k < numE n, ∃ e ∈ possibleEdges n, eidx e.1 e.2 = k) (hj : j < numE n) :
    zsum n g (j + 1) c = zsum n g j c + if c.testBit j then zsum n g j (c - 2 ^ j) else 0 := by
  unfold zsum
  by_cases hcj : c.testBit j = true
  · rw [if_pos hcj]
    obtain ⟨e0, he0, he0j⟩ := hsurj j hj
    have he0D : e0 ∈ decode n c := Finset.mem_filter.mpr ⟨he0, by rw [he0j]; exact hcj⟩
    have hL : (decode n c).filter (fun e => eidx e.1 e.2 < j + 1) =
        insert e0 ((decode n c).filter (fun e => eidx e.1 e.2 < j)) := by
      ext e
      simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ⟨heD, hlt⟩
        by_cases h : eidx e.1 e.2 = j
        · left
          exact eidx_inj (Finset.mem_filter.mp heD).1 he0 (h.trans he0j.symm)
        · right
          exact ⟨heD, by omega⟩
      · rintro (rfl | ⟨heD, hlt⟩)
        · exact ⟨he0D, by omega⟩
        · exact ⟨heD, by omega⟩
    have hH : (decode n c).filter (fun e => j ≤ eidx e.1 e.2) =
        insert e0 ((decode n c).filter (fun e => j + 1 ≤ eidx e.1 e.2)) := by
      ext e
      simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ⟨heD, hle⟩
        by_cases h : eidx e.1 e.2 = j
        · left
          exact eidx_inj (Finset.mem_filter.mp heD).1 he0 (h.trans he0j.symm)
        · right
          exact ⟨heD, by omega⟩
      · rintro (rfl | ⟨heD, hle⟩)
        · exact ⟨he0D, by omega⟩
        · exact ⟨heD, by omega⟩
    have hnot : e0 ∉ (decode n c).filter (fun e => eidx e.1 e.2 < j) := by
      intro h
      have := (Finset.mem_filter.mp h).2
      omega
    have hL' : (decode n (c - 2 ^ j)).filter (fun e => eidx e.1 e.2 < j) =
        (decode n c).filter (fun e => eidx e.1 e.2 < j) := by
      ext e
      simp only [decode, Finset.mem_filter, Z2_testBit_sub_two_pow_iff hcj]
      constructor
      · rintro ⟨⟨h1, h2, _⟩, h4⟩
        exact ⟨⟨h1, h2⟩, h4⟩
      · rintro ⟨⟨h1, h2⟩, h4⟩
        exact ⟨⟨h1, h2, by omega⟩, h4⟩
    have hH' : (decode n (c - 2 ^ j)).filter (fun e => j ≤ eidx e.1 e.2) =
        (decode n c).filter (fun e => j + 1 ≤ eidx e.1 e.2) := by
      ext e
      simp only [decode, Finset.mem_filter, Z2_testBit_sub_two_pow_iff hcj]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨⟨h1, h2⟩, by omega⟩
      · rintro ⟨⟨h1, h2⟩, h4⟩
        exact ⟨⟨h1, h2, by omega⟩, by omega⟩
    rw [hL, Finset.sum_powerset_insert hnot, hL', hH', hH, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro F _
    rw [Finset.insert_union, Finset.union_insert]
  · rw [if_neg hcj, add_zero]
    have hne : ∀ e ∈ decode n c, eidx e.1 e.2 ≠ j := by
      intro e he h
      have hb := (Finset.mem_filter.mp he).2
      rw [h] at hb
      exact hcj hb
    have hL : (decode n c).filter (fun e => eidx e.1 e.2 < j + 1) =
        (decode n c).filter (fun e => eidx e.1 e.2 < j) := by
      apply Finset.filter_congr
      intro e he
      have := hne e he
      omega
    have hH : (decode n c).filter (fun e => j + 1 ≤ eidx e.1 e.2) =
        (decode n c).filter (fun e => j ≤ eidx e.1 e.2) := by
      apply Finset.filter_congr
      intro e he
      have := hne e he
      omega
    rw [hL, hH]

/-! ## Group W : Whitney expansion (Part 1) -/

open Polynomial

theorem W_const_of_walk {n k : ℕ} (F : Finset (Fin n × Fin n)) (f : Fin n → Fin k)
    (hf : ∀ e ∈ F, f e.1 = f e.2) {v w : Fin n} (p : (graph F).Walk v w) : f v = f w := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    rw [← ih]
    rcases h.2 with h' | h'
    · exact hf _ h'
    · exact (hf _ h').symm

theorem W_card_const (n : ℕ) (F : Finset (Fin n × Fin n)) (k : ℕ) :
    Nat.card ((graph F).ConnectedComponent → Fin k) =
      Nat.card {f : Fin n → Fin k // ∀ e ∈ F, f e.1 = f e.2} := by
  refine Nat.card_congr
    { toFun := fun g => ⟨fun v => g ((graph F).connectedComponentMk v), ?_⟩
      invFun := fun f => SimpleGraph.ConnectedComponent.lift f.1
        (fun v w p _ => W_const_of_walk F f.1 f.2 p)
      left_inv := ?_
      right_inv := ?_ }
  · intro e he
    by_cases h : e.1 = e.2
    · rw [h]
    · have hadj : (graph F).Adj e.1 e.2 := ⟨h, Or.inl (by simpa using he)⟩
      exact congrArg g (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj)
  · intro g
    funext C
    induction C using SimpleGraph.ConnectedComponent.ind
    rfl
  · intro f
    rfl

theorem W_pow_card (n : ℕ) (F : Finset (Fin n × Fin n)) (k : ℕ) :
    (k : ℤ) ^ Nat.card (graph F).ConnectedComponent =
      ∑ f : Fin n → Fin k, if (∀ e ∈ F, f e.1 = f e.2) then (1 : ℤ) else 0 := by
  classical
  have h1 := W_card_const n F k
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin,
    Nat.card_eq_fintype_card (α := {f : Fin n → Fin k // ∀ e ∈ F, f e.1 = f e.2}),
    Fintype.card_subtype] at h1
  rw [Finset.sum_boole]
  exact_mod_cast h1

theorem W_inner {n k : ℕ} (E : Finset (Fin n × Fin n)) (f : Fin n → Fin k) :
    ∑ F ∈ E.powerset, (-1 : ℤ) ^ F.card * (if (∀ e ∈ F, f e.1 = f e.2) then (1 : ℤ) else 0)
      = if (∀ e ∈ E, f e.1 ≠ f e.2) then 1 else 0 := by
  classical
  have h1 : ∑ F ∈ E.powerset, (-1 : ℤ) ^ F.card *
      (if (∀ e ∈ F, f e.1 = f e.2) then (1 : ℤ) else 0)
      = ∑ F ∈ (E.filter (fun e => f e.1 = f e.2)).powerset, (-1 : ℤ) ^ F.card := by
    have hs : (E.filter (fun e => f e.1 = f e.2)).powerset
        = E.powerset.filter (fun F => ∀ e ∈ F, f e.1 = f e.2) := by
      ext F
      simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_iff]
      constructor
      · intro h
        exact ⟨fun x hx => (h hx).1, fun e he => (h he).2⟩
      · intro h x hx
        exact ⟨h.1 hx, h.2 x hx⟩
    rw [hs, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun F _ => ?_)
    split_ifs <;> simp
  rw [h1, Finset.sum_powerset_neg_one_pow_card]
  congr 1
  apply propext
  rw [Finset.filter_eq_empty_iff]

theorem W_card_coloring (n : ℕ) (E : Finset (Fin n × Fin n)) (hE : E ⊆ possibleEdges n)
    (k : ℕ) :
    Nat.card ((graph E).Coloring (Fin k)) =
      Nat.card {f : Fin n → Fin k // ∀ e ∈ E, f e.1 ≠ f e.2} := by
  refine Nat.card_congr
    { toFun := fun C => ⟨fun v => C v, ?_⟩
      invFun := fun f => SimpleGraph.Coloring.mk f.1 ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro e he
    have hlt : e.1 < e.2 := by
      have := hE he
      simp only [possibleEdges, Finset.mem_filter] at this
      exact this.2
    have hadj : (graph E).Adj e.1 e.2 := ⟨ne_of_lt hlt, Or.inl (by simpa using he)⟩
    exact C.valid hadj
  · intro v w h
    rcases h.2 with h' | h'
    · exact f.2 _ h'
    · exact (f.2 _ h').symm
  · intro C
    rfl
  · intro f
    rfl

theorem whitney (n : ℕ) (E : Finset (Fin n × Fin n)) (hE : E ⊆ possibleEdges n) (k : ℕ) :
    (chromaticPolynomial E).eval (k : ℤ) = (Nat.card ((graph E).Coloring (Fin k)) : ℤ) := by
  classical
  rw [W_card_coloring n E hE k, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [chromaticPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  simp_rw [W_pow_card, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [W_inner]
  rw [Finset.sum_boole]

/-! ## Assembly -/

/-- the summand of the linear coefficient -/
noncomputable def gF {n : ℕ} (F : Finset (Fin n × Fin n)) : ℤ :=
  (-1 : ℤ) ^ F.card * (if Nat.card (graph F).ConnectedComponent = 1 then 1 else 0)

theorem conn_bit_iff (n c : ℕ) (hn : 0 < n) (hc : c < 2 ^ numE n) :
    (conn n (numE n)).testBit c = true ↔
      Nat.card (graph (decode n c)).ConnectedComponent = 1 := by
  rw [conn_testBit n c hc, card_cc_eq_one_iff _ hn, List.all_eq_true]
  constructor
  · intro h v
    exact (reachLane_iff n c hn v).1 (h v (List.mem_range.2 v.2))
  · intro h v hv
    exact (reachLane_iff n c hn ⟨v, List.mem_range.1 hv⟩).2 (h _)

theorem modEq_two_pow_K_sub_one : (((2 ^ K - 1 : ℕ)) : ℤ) ≡ -1 [ZMOD 2 ^ K] := by
  unfold Int.ModEq K
  norm_num

theorem lane_base (n c : ℕ) (hn : 0 < n)
    (hsurj : ∀ k < numE n, ∃ e ∈ possibleEdges n, eidx e.1 e.2 = k) (hc : c < 2 ^ numE n) :
    (valLSB (planes0 n (numE n)) c : ℤ) ≡ gF (decode n c) [ZMOD 2 ^ K] := by
  rw [valLSB_planes0]
  unfold gF
  by_cases hconn : (conn n (numE n)).testBit c = true
  · have h1 := (conn_bit_iff n c hn hc).1 hconn
    rw [if_pos hconn, if_pos h1, mul_one, parity_testBit _ _ hc, ← card_decode n c hsurj]
    by_cases hp : (decode n c).card % 2 = 1
    · have hneg : (-1 : ℤ) ^ (decode n c).card = -1 := by
        rw [← Nat.mod_add_div (decode n c).card 2, hp, pow_add, pow_mul]
        norm_num
      rw [if_pos (by simpa using hp), hneg]
      exact modEq_two_pow_K_sub_one
    · have hpos : (-1 : ℤ) ^ (decode n c).card = 1 := by
        have hp0 : (decode n c).card % 2 = 0 := by omega
        rw [← Nat.mod_add_div (decode n c).card 2, hp0, pow_add, pow_mul]
        norm_num
      rw [if_neg (by simpa using hp), hpos]
      rfl
  · have h1 : ¬ Nat.card (graph (decode n c)).ConnectedComponent = 1 :=
      fun h => hconn ((conn_bit_iff n c hn hc).2 h)
    rw [if_neg hconn, if_neg h1]
    simp

theorem lane_fold (n : ℕ) (hn : 0 < n)
    (hsurj : ∀ k < numE n, ∃ e ∈ possibleEdges n, eidx e.1 e.2 = k) :
    ∀ j ≤ numE n,
      ((List.range j).foldl (zetaPass (numE n)) (planes0 n (numE n))).length = K ∧
      ∀ c < 2 ^ numE n,
        (valLSB ((List.range j).foldl (zetaPass (numE n)) (planes0 n (numE n))) c : ℤ)
          ≡ zsum n gF j c [ZMOD 2 ^ K] := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨length_planes0 _ _, fun c hc => ?_⟩
    simp only [List.range_zero, List.foldl_nil]
    rw [zsum_zero]
    exact lane_base n c hn hsurj hc
  | succ j ih =>
    intro hj
    obtain ⟨hlen, hval⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by rw [length_zetaPass, hlen], fun c hc => ?_⟩
    rw [valLSB_zetaPass _ _ _ _ (by omega) hc, hlen, zsum_succ n gF j c hsurj (by omega)]
    have h1 := hval c hc
    split_ifs with hb
    · have hlt : c - 2 ^ j < 2 ^ numE n := lt_of_le_of_lt (Nat.sub_le _ _) hc
      have h2 := hval (c - 2 ^ j) hlt
      rw [Int.natCast_mod]
      push_cast
      exact (Int.mod_modEq _ _).trans (h1.add h2)
    · rw [Int.natCast_mod]
      push_cast
      simpa using (Int.mod_modEq _ _).trans h1

theorem planes_eq (n m : ℕ) : planes n m = (List.range m).foldl (zetaPass m) (planes0 n m) := rfl

theorem lane_value (n : ℕ) (hn : 0 < n)
    (hsurj : ∀ k < numE n, ∃ e ∈ possibleEdges n, eidx e.1 e.2 = k) (c : ℕ)
    (hc : c < 2 ^ numE n) :
    valLSB (planes n (numE n)) c = tcode (a1 (decode n c)) := by
  obtain ⟨hlen, hval⟩ := lane_fold n hn hsurj (numE n) le_rfl
  have h := hval c hc
  have hsum : zsum n gF (numE n) c = a1 (decode n c) := by
    rw [zsum_full, a1_eq]
    rfl
  rw [hsum] at h
  rw [← planes_eq] at hlen h
  have hlt := valLSB_lt (planes n (numE n)) c
  rw [hlen] at hlt
  have hK : (0 : ℤ) < 2 ^ K := by positivity
  have hv : (valLSB (planes n (numE n)) c : ℤ) = a1 (decode n c) % 2 ^ K := by
    have e1 : (valLSB (planes n (numE n)) c : ℤ) % 2 ^ K = (valLSB (planes n (numE n)) c : ℤ) :=
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)
    rw [← e1]
    exact h
  unfold tcode
  rw [← hv]
  simp

theorem tcode_inj {s t : ℤ} (hs : |s| ≤ 2 ^ 21) (ht : |t| ≤ 2 ^ 21) (h : tcode s = tcode t) :
    s = t := by
  unfold tcode at h
  have hK : (0 : ℤ) < 2 ^ K := by positivity
  have hs0 := Int.emod_nonneg s hK.ne'
  have ht0 := Int.emod_nonneg t hK.ne'
  have h1 : s % 2 ^ K = t % 2 ^ K := by
    rw [← Int.toNat_of_nonneg hs0, ← Int.toNat_of_nonneg ht0, h]
  have h2 : (2 : ℤ) ^ K ∣ s - t := (Int.ModEq.dvd h1.symm)
  have h3 : |s - t| < 2 ^ K := by
    have := abs_sub s t
    unfold K
    norm_num at hs ht ⊢
    linarith
  have := Int.eq_zero_of_abs_lt_dvd h2 h3
  linarith

theorem decode_subset (n c : ℕ) : decode n c ⊆ possibleEdges n := Finset.filter_subset _ _

theorem check_spec (n : ℕ) (hn : 0 < n)
    (hsurj : ∀ k < numE n, ∃ e ∈ possibleEdges n, eidx e.1 e.2 = k)
    (hcard : (possibleEdges n).card = numE n) (hm : numE n ≤ 21)
    (vals : List ℤ) (hvals : ∀ s ∈ vals, |s| ≤ 2 ^ 21) (hchk : check n vals = true) :
    (∀ c < 2 ^ numE n, a1 (decode n c) ∈ vals) ∧
      (∀ s ∈ vals, ∃ c < 2 ^ numE n, a1 (decode n c) = s) := by
  unfold check at hchk
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  obtain ⟨h1, h2⟩ := hchk
  have hbound : ∀ c, |a1 (decode n c)| ≤ 2 ^ 21 := by
    intro c
    calc |a1 (decode n c)| ≤ 2 ^ (decode n c).card := abs_a1_le _
      _ ≤ 2 ^ 21 := by
        apply pow_le_pow_right₀ (by norm_num)
        have := Finset.card_le_card (decode_subset n c)
        omega
  constructor
  · intro c hc
    have hb : (lookup (ones (numE n)) (planes n (numE n)).reverse (tableOf vals)).testBit c =
        (ones (numE n)).testBit c := by rw [h1]
    rw [testBit_lookup, testBit_ones, decide_eq_true hc, Bool.true_and, valMSB_reverse,
      lane_value n hn hsurj c hc, testBit_tableOf, List.any_eq_true] at hb
    obtain ⟨s, hs, hst⟩ := hb
    have := tcode_inj (hvals s hs) (hbound c) (beq_iff_eq.1 hst)
    rw [← this]
    exact hs
  · intro s hs
    have h := h2 s hs
    have hne : lookup (ones (numE n)) (planes n (numE n)).reverse (2 ^ tcode s) ≠ 0 := by
      simpa using h
    obtain ⟨c, hcbit⟩ := Nat.exists_testBit_of_ne_zero hne
    rw [testBit_lookup, testBit_ones, Bool.and_eq_true, decide_eq_true_eq, valMSB_reverse] at hcbit
    obtain ⟨hc, hbit⟩ := hcbit
    rw [lane_value n hn hsurj c hc, Nat.testBit_two_pow] at hbit
    refine ⟨c, hc, tcode_inj (hbound c) (hvals s hs) ?_⟩
    simpa [eq_comm] using hbit

theorem classCount_eq (n : ℕ) (hn : 0 < n)
    (hsurj : ∀ k < numE n, ∃ e ∈ possibleEdges n, eidx e.1 e.2 = k)
    (hcard : (possibleEdges n).card = numE n) (hm : numE n ≤ 21)
    (vals : List ℤ) (hvals : ∀ s ∈ vals, |s| ≤ 2 ^ 21) (hnodup : vals.Nodup)
    (hchk : check n vals = true) :
    classCount n = vals.length := by
  obtain ⟨hA, hB⟩ := check_spec n hn hsurj hcard hm vals hvals hchk
  unfold classCount
  rw [powerset_eq_image n hsurj hcard, Finset.image_image, ← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_range, Function.comp, List.mem_toFinset]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact hA c hc
  · intro hx
    obtain ⟨c, hc, h⟩ := hB x hx
    exact ⟨c, hc, h⟩

theorem classCount_zero : classCount 0 = 1 := by
  unfold classCount possibleEdges
  simp

theorem part2 : (List.range 8).map classCount = [1, 1, 2, 3, 6, 13, 38, 122] := by
  have h1 : classCount 1 = 1 :=
    classCount_eq 1 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      [1] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 : classCount 2 = 2 :=
    classCount_eq 2 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      [-1, 0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h3 : classCount 3 = 3 :=
    classCount_eq 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      [0, 1, 2] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h4 : classCount 4 = 6 :=
    classCount_eq 4 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      [-6, -4, -3, -2, -1, 0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h5 : classCount 5 = 13 :=
    classCount_eq 5 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 14, 18, 24] (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  have h6 : classCount 6 = 38 :=
    classCount_eq 6 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      [-120, -96, -78, -72, -64, -60, -54, -48, -46, -42, -38, -36, -34, -32, -31, -30, -28,
        -26, -24, -22, -20, -18, -17, -16, -15, -14, -12, -10, -9, -8, -7, -6, -5, -4, -3, -2,
        -1, 0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h7 : classCount 7 = 122 :=
    classCount_eq 7 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 28,
        30, 31, 32, 34, 36, 37, 38, 40, 41, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66,
        68, 69, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 106, 108,
        110, 114, 115, 116, 120, 122, 124, 126, 128, 130, 132, 138, 142, 144, 146, 150, 152, 156,
        162, 168, 170, 174, 180, 184, 186, 192, 198, 204, 206, 210, 216, 222, 230, 234, 240, 252,
        258, 264, 270, 276, 284, 288, 312, 330, 336, 348, 360, 384, 408, 426, 480, 504, 600, 720]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, classCount_zero, h1, h2, h3, h4, h5, h6, h7, List.cons_append, List.nil_append]

theorem final : (∀ (n : ℕ) (E : Finset (Fin n × Fin n)), E ⊆ possibleEdges n →
      ∀ k : ℕ, (chromaticPolynomial E).eval (k : ℤ) =
        (Nat.card ((graph E).Coloring (Fin k)) : ℤ)) ∧
    (List.range 8).map classCount = [1, 1, 2, 3, 6, 13, 38, 122] :=
  ⟨fun n E hE k => whitney n E hE k, part2⟩


end MO339464

theorem OMA.solution : type_of% @OMA.S_mo_339464.main := MO339464.final
