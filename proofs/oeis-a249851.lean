import OMAStatements.S_oeis_a249851
import Mathlib



namespace Mine.S_oeis_a249851

/-- `ilt x v` is `1` when `x < v`, else `0`. -/
def ilt (x v : ℕ) : ℕ := if x < v then 1 else 0

/-- `ile x v` is `1` when `x ≤ v`, else `0`. -/
def ile (x v : ℕ) : ℕ := if x ≤ v then 1 else 0

/-- `PP6 w.. v`: at most 1 of the window's values are below `v` and at least 3 are at most `v`. -/
def PP6 (w0 w1 w2 w3 w4 v : ℕ) : Prop :=
  ilt w0 v + ilt w1 v + ilt w2 v + ilt w3 v + ilt w4 v ≤ 1 ∧
    3 ≤ ile w0 v + ile w1 v + ile w2 v + ile w3 v + ile w4 v

instance (w0 w1 w2 w3 w4 v : ℕ) : Decidable (PP6 w0 w1 w2 w3 w4 v) :=
  inferInstanceAs (Decidable (ilt w0 v + ilt w1 v + ilt w2 v + ilt w3 v + ilt w4 v ≤ 1 ∧
    3 ≤ ile w0 v + ile w1 v + ile w2 v + ile w3 v + ile w4 v))

/-- the window is not a hit: no entry `v` of it satisfies `PP6` -/
def GP (w0 w1 w2 w3 w4 : ℕ) : Prop :=
  ¬PP6 w0 w1 w2 w3 w4 w0 ∧
    ¬PP6 w0 w1 w2 w3 w4 w1 ∧
    ¬PP6 w0 w1 w2 w3 w4 w2 ∧
    ¬PP6 w0 w1 w2 w3 w4 w3 ∧
    ¬PP6 w0 w1 w2 w3 w4 w4

instance (w0 w1 w2 w3 w4 : ℕ) : Decidable (GP w0 w1 w2 w3 w4) :=
  inferInstanceAs (Decidable (¬PP6 w0 w1 w2 w3 w4 w0 ∧
    ¬PP6 w0 w1 w2 w3 w4 w1 ∧
    ¬PP6 w0 w1 w2 w3 w4 w2 ∧
    ¬PP6 w0 w1 w2 w3 w4 w3 ∧
    ¬PP6 w0 w1 w2 w3 w4 w4))

/-- the array condition, window by window -/
def Q (x : Fin 11 → ℕ) : Prop :=
  GP (x 0) (x 1) (x 2) (x 3) (x 4) ∧
    GP (x 1) (x 2) (x 3) (x 4) (x 5) ∧
    GP (x 2) (x 3) (x 4) (x 5) (x 6) ∧
    GP (x 3) (x 4) (x 5) (x 6) (x 7) ∧
    GP (x 4) (x 5) (x 6) (x 7) (x 8) ∧
    GP (x 5) (x 6) (x 7) (x 8) (x 9) ∧
    GP (x 6) (x 7) (x 8) (x 9) (x 10)

instance : DecidablePred Q := fun x => by unfold Q; infer_instance

/-- `a n` = number of arrays `x : Fin 11 → Fin (n + 1)` in which no window of 5 consecutive
entries is a hit. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 11 → Fin (n + 1))).filter fun x =>
    Q (fun i => (x i).val)).card

/-- The closed form and Colin Barker's conjectures for A249851: the closed form, the linear
recurrence for `n > 12`, and the g.f.
`x*(10 + 3846*x + 176573*x^2 + 2104937*x^3 + 8824523*x^4 + 14875683*x^5 + 10543155*x^6 + 3058279*x^7 + 321259*x^8 + 8535*x^9 + 0*x^10 + 0*x^11) / (1 - x)^12`. -/
def MainProp : Prop :=
    (∀ n : ℕ, 39916800 * (a n : ℤ) =
      39916800 * (n : ℤ) ^ 11 + -44858880 * (n : ℤ) ^ 10 + 263041680 * (n : ℤ) ^ 9 + -217221840 * (n : ℤ) ^ 8 + 338294880 * (n : ℤ) ^ 7 + 65862720 * (n : ℤ) ^ 6 + -274816080 * (n : ℤ) ^ 5 + 379661040 * (n : ℤ) ^ 4 + -183485280 * (n : ℤ) ^ 3 + 16140960 * (n : ℤ) ^ 2 + 16632000 * (n : ℤ) + 0) ∧
    (∀ n : ℕ, 12 < n →
      (a n : ℤ) = 12 * a (n - 1) - 66 * a (n - 2) + 220 * a (n - 3) - 495 * a (n - 4) + 792 * a (n - 5) - 924 * a (n - 6) + 792 * a (n - 7) - 495 * a (n - 8) + 220 * a (n - 9) - 66 * a (n - 10) + 12 * a (n - 11) - a (n - 12)) ∧
    (1 - PowerSeries.X) ^ 12 * PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) =
      PowerSeries.X * (10 + 3846 * PowerSeries.X + 176573 * PowerSeries.X ^ 2 + 2104937 * PowerSeries.X ^ 3 + 8824523 * PowerSeries.X ^ 4 + 14875683 * PowerSeries.X ^ 5 + 10543155 * PowerSeries.X ^ 6 + 3058279 * PowerSeries.X ^ 7 + 321259 * PowerSeries.X ^ 8 + 8535 * PowerSeries.X ^ 9 + 0 * PowerSeries.X ^ 10 + 0 * PowerSeries.X ^ 11)


end Mine.S_oeis_a249851


namespace A249851
open Finset
/-- number of surjective arrays onto `Fin k` with the property `Q` -/
def cnt (m : ℕ) (Q : (Fin m → ℕ) → Prop) [DecidablePred Q] (k : ℕ) : ℕ :=
  (univ.filter fun y : Fin m → Fin k => Function.Surjective y ∧ Q (fun i => (y i).val)).card

theorem fib (m N : ℕ) (Q : (Fin m → ℕ) → Prop) [DecidablePred Q]
    (hQ : ∀ x y : Fin m → ℕ, (∀ i j, x i < x j ↔ y i < y j) → (Q x ↔ Q y))
    (S : Finset (Fin N)) :
    cnt m Q S.card =
    ((univ.filter fun x : Fin m → Fin N => Q (fun i => (x i).val)).filter
      fun x => univ.image x = S).card := by
  have hlt : ∀ a b : Fin S.card,
      ((S.orderEmbOfFin rfl a : Fin N).val < (S.orderEmbOfFin rfl b : Fin N).val) ↔
        a.val < b.val := by
    intro a b
    show (S.orderEmbOfFin rfl a) < (S.orderEmbOfFin rfl b) ↔ a < b
    exact OrderEmbedding.lt_iff_lt _
  unfold cnt
  refine Finset.card_bij (fun y _ i => S.orderEmbOfFin rfl (y i)) ?_ ?_ ?_
  · intro y hy
    obtain ⟨-, hsurj, hq⟩ := Finset.mem_filter.1 hy
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact (hQ (fun i => ((S.orderEmbOfFin rfl (y i) : Fin N)).val) (fun i => (y i).val)
        (fun i j => hlt (y i) (y j))).2 hq
    · ext s
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact Finset.orderEmbOfFin_mem S rfl (y i)
      · intro hs
        have h2 : s ∈ Set.range (S.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hs
        obtain ⟨j, rfl⟩ := h2
        obtain ⟨i, rfl⟩ := hsurj j
        exact ⟨i, rfl⟩
  · intro y1 _ y2 _ h
    funext i
    exact (S.orderEmbOfFin rfl).injective (congrFun h i)
  · intro x hx
    obtain ⟨hx1, himg⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, hq⟩ := Finset.mem_filter.1 hx1
    have hmem : ∀ i, ∃ j, S.orderEmbOfFin rfl j = x i := by
      intro i
      have h1 : x i ∈ S := by
        rw [← himg]; exact Finset.mem_image_of_mem x (Finset.mem_univ i)
      have h2 : x i ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact h1
      exact h2
    choose y hy using hmem
    refine ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, funext hy⟩
    · intro j
      have h1 : S.orderEmbOfFin rfl j ∈ univ.image x := by
        rw [himg]; exact Finset.orderEmbOfFin_mem S rfl j
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h1
      exact ⟨i, (S.orderEmbOfFin rfl).injective ((hy i).trans hi)⟩
    · refine (hQ (fun i => (x i).val) (fun i => (y i).val) (fun i j => ?_)).1 hq
      have h3 := hlt (y i) (y j)
      rw [hy i, hy j] at h3
      exact h3

/-- an order-pattern property is counted by a sum of binomials -/
theorem pattern_count (m N : ℕ) (Q : (Fin m → ℕ) → Prop) [DecidablePred Q]
    (hQ : ∀ x y : Fin m → ℕ, (∀ i j, x i < x j ↔ y i < y j) → (Q x ↔ Q y)) :
    (univ.filter fun x : Fin m → Fin N => Q (fun i => (x i).val)).card =
      ∑ k ∈ range (N + 1), N.choose k * cnt m Q k := by
  have h1 := Finset.card_eq_sum_card_fiberwise (f := fun x : Fin m → Fin N => univ.image x)
    (s := univ.filter fun x : Fin m → Fin N => Q (fun i => (x i).val))
    (t := (univ : Finset (Fin N)).powerset)
    (fun x _ => Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.subset_univ _)))
  rw [h1]
  have h2 : ∀ S ∈ (univ : Finset (Fin N)).powerset,
      ((univ.filter fun x : Fin m → Fin N => Q (fun i => (x i).val)).filter
        fun x => univ.image x = S).card = cnt m Q S.card :=
    fun S _ => (fib m N Q hQ S).symm
  rw [Finset.sum_congr rfl h2, Finset.sum_powerset_apply_card]
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem cnt_zero (m : ℕ) (Q : (Fin m → ℕ) → Prop) [DecidablePred Q] (k : ℕ) (hk : m < k) :
    cnt m Q k = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro y - ⟨hs, -⟩
  have h := Fintype.card_le_of_surjective y hs
  simp only [Fintype.card_fin] at h
  omega


/-- the pattern condition -/
def Q (x : Fin 11 → ℕ) : Prop := Mine.S_oeis_a249851.Q x

instance : DecidablePred Q := fun x => by unfold Q; infer_instance

open Mine.S_oeis_a249851 (ile ilt PP6 GP)

theorem hQ (x y : Fin 11 → ℕ) (h : ∀ i j, x i < x j ↔ y i < y j) : Q x ↔ Q y := by
  unfold Q Mine.S_oeis_a249851.Q GP PP6 ile ilt
  simp only [← not_lt, h]

theorem char (n : ℕ) (x : Fin 11 → Fin (n + 1)) :
    (Mine.S_oeis_a249851.Q (fun i => (x i).val)) ↔
      Q (fun i => (x i).val) := Iff.rfl

theorem ieq (x v : ℕ) (h : ¬v = x) : ile x v = ilt x v := by
  unfold ile ilt
  split_ifs <;> omega

theorem cand6 (w0 w1 w2 w3 w4 v : ℕ) (h : PP6 w0 w1 w2 w3 w4 v) :
    v = w0 ∨ v = w1 ∨ v = w2 ∨ v = w3 ∨ v = w4 := by
  by_contra hn
  simp only [not_or] at hn
  obtain ⟨h0, h1, h2, h3, h4⟩ := hn
  have e0 := ieq w0 v h0
  have e1 := ieq w1 v h1
  have e2 := ieq w2 v h2
  have e3 := ieq w3 v h3
  have e4 := ieq w4 v h4
  unfold PP6 at h
  omega

theorem GP_iff (w0 w1 w2 w3 w4 : ℕ) : GP w0 w1 w2 w3 w4 ↔ ∀ v, ¬PP6 w0 w1 w2 w3 w4 v := by
  constructor
  · intro hG v hv
    unfold GP at hG
    obtain ⟨h0, h1, h2, h3, h4⟩ := hG
    rcases cand6 w0 w1 w2 w3 w4 v hv with e | e | e | e | e
    · rw [e] at hv; exact h0 hv
    · rw [e] at hv; exact h1 hv
    · rw [e] at hv; exact h2 hv
    · rw [e] at hv; exact h3 hv
    · rw [e] at hv; exact h4 hv
  · intro h
    unfold GP
    exact ⟨h _, h _, h _, h _, h _⟩

/-- the same counts with boolean tests, for the kernel -/
def bl (x v : ℕ) : ℕ := cond (Nat.blt x v) 1 0
def be (x v : ℕ) : ℕ := cond (Nat.ble x v) 1 0

theorem bl_eq (x v : ℕ) : bl x v = ilt x v := by
  unfold bl ilt
  by_cases h : x < v
  · have e : Nat.blt x v = true := by rw [Nat.blt_eq]; exact h
    rw [if_pos h, e]
    rfl
  · have e : Nat.blt x v = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; exact h
    rw [if_neg h, e]
    rfl

theorem be_eq (x v : ℕ) : be x v = ile x v := by
  unfold be ile
  by_cases h : x ≤ v
  · have e : Nat.ble x v = true := by rw [Nat.ble_eq]; exact h
    rw [if_pos h, e]
    rfl
  · have e : Nat.ble x v = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; exact h
    rw [if_neg h, e]
    rfl

def pb (a b c d e v : ℕ) : Bool :=
  Nat.ble (bl a v + bl b v + bl c v + bl d v + bl e v) 1 &&
    Nat.ble 3 (be a v + be b v + be c v + be d v + be e v)

theorem pb_iff (a b c d e v : ℕ) : pb a b c d e v = true ↔ PP6 a b c d e v := by
  unfold pb PP6
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
  simp only [bl_eq, be_eq]

/-- the window is a hit (boolean) -/
def hitb (a b c d e : ℕ) : Bool :=
  pb a b c d e a || pb a b c d e b || pb a b c d e c || pb a b c d e d || pb a b c d e e

theorem hitb_iff (a b c d e : ℕ) : hitb a b c d e = true ↔ ¬GP a b c d e := by
  unfold hitb GP
  simp only [Bool.or_eq_true, pb_iff]
  tauto

/-- the window is forbidden (boolean) -/
def bad (a b c d e : ℕ) : Bool := hitb a b c d e

theorem bad_iff (a b c d e : ℕ) : bad a b c d e = false ↔ GP a b c d e := by
  unfold bad
  rw [← Bool.not_eq_true, hitb_iff, not_not]

/-- a plain sum `f 0 + ... + f (k - 1)`, cheap for the kernel to evaluate -/
def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumTo f k + f k

theorem sumTo_eq (f : ℕ → ℕ) (k : ℕ) : sumTo f k = ∑ a ∈ range k, f a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- number of lists of `m` values below `k` passing the test `B`, by direct recursion -/
def cntL : (m : ℕ) → (k : ℕ) → (B : List ℕ → Bool) → ℕ
  | 0, _, B => cond (B []) 1 0
  | m + 1, k, B => sumTo (fun a => cntL m k (fun l => B (a :: l))) k

theorem linkL : ∀ (m k : ℕ) (B : List ℕ → Bool),
    (univ.filter fun x : Fin m → Fin k => B (List.ofFn fun i => (x i).val) = true).card =
      cntL m k B
  | 0, k, B => by
    cases h : B [] <;> simp [cntL, h]
  | m + 1, k, B => by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (m + 1) → Fin k => x 0)
      (t := univ) (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    have hf : ∀ b : Fin k,
        (filter (fun x => x 0 = b)
          (univ.filter fun x : Fin (m + 1) → Fin k =>
            B (List.ofFn fun i => (x i).val) = true)).card =
        cntL m k (fun l => B (b.val :: l)) := by
      intro b
      rw [← linkL m k (fun l => B (b.val :: l))]
      refine Finset.card_bij (fun x _ => fun i => x i.succ) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hx1, hx0⟩ := Finset.mem_filter.1 hx
        obtain ⟨-, hp⟩ := Finset.mem_filter.1 hx1
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [List.ofFn_succ, hx0] at hp
        exact hp
      · intro x1 h1 x2 h2 h
        have a1 := (Finset.mem_filter.1 h1).2
        have a2 := (Finset.mem_filter.1 h2).2
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact a1.trans a2.symm
        · exact congrFun h j
      · intro t ht
        obtain ⟨-, hp⟩ := Finset.mem_filter.1 ht
        refine ⟨Fin.cons b t, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
        · rw [List.ofFn_succ]
          simpa using hp
        · simp
        · funext i
          simp
    rw [Finset.sum_congr rfl (fun b _ => hf b)]
    show _ = sumTo _ k
    rw [sumTo_eq,
      ← Fin.sum_univ_eq_sum_range (fun a => cntL m k (fun l => B (a :: l))) k]

/-- which lists of values are still allowed after the 4 elements before them -/
def R : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, _, [] => true
  | s0, s1, s2, s3, d :: t => !(bad s0 s1 s2 s3 d) && R s1 s2 s3 d t

/-- the test on a whole list -/
def B0 : List ℕ → Bool
  | s0 :: s1 :: s2 :: s3 :: t => R s0 s1 s2 s3 t
  | _ => true

theorem sumTo_congr (f g : ℕ → ℕ) (k : ℕ) (h : ∀ a, a < k → f a = g a) : sumTo f k = sumTo g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show sumTo f k + f k = sumTo g k + g k
    rw [ih (fun a ha => h a (Nat.lt_succ_of_lt ha)), h k (Nat.lt_succ_self k)]

theorem sumTo_zero (k : ℕ) : sumTo (fun _ => 0) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ihk => show sumTo (fun _ => 0) k + 0 = 0; rw [ihk]

theorem cntL_false (m k : ℕ) : cntL m k (fun _ => false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show sumTo (fun _ => cntL m k (fun _ => false)) k = 0
    rw [ih]
    exact sumTo_zero k

/-- a table of depth 4 built from a function -/
def mkT (k : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) : List (List (List (List ℕ))) :=
  (List.range k).map fun s0 => (List.range k).map fun s1 => (List.range k).map fun s2 => (List.range k).map fun s3 => f s0 s1 s2 s3

def look (T : List (List (List (List ℕ)))) (s0 s1 s2 s3 : ℕ) : ℕ := ((((T.getD s0 []).getD s1 []).getD s2 []).getD s3 0)

theorem look_mkT (k : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) (s0 s1 s2 s3 : ℕ) (hs0 : s0 < k) (hs1 : s1 < k) (hs2 : s2 < k) (hs3 : s3 < k) :
    look (mkT k f) s0 s1 s2 s3 = f s0 s1 s2 s3 := by
  simp [look, mkT, List.getD_eq_getElem?_getD, hs0, hs1, hs2, hs3]

/-- the table of counts -/
def tab (k : ℕ) : ℕ → List (List (List (List ℕ)))
  | 0 => mkT k fun _ _ _ _ => 1
  | m + 1 => mkT k fun s0 s1 s2 s3 => sumTo (fun d => cond (bad s0 s1 s2 s3 d) 0 (look (tab k m) s1 s2 s3 d)) k

theorem dp (k : ℕ) : ∀ (m s0 s1 s2 s3 : ℕ), s0 < k → s1 < k → s2 < k → s3 < k →
    cntL m k (R s0 s1 s2 s3) = look (tab k m) s0 s1 s2 s3
  | 0, s0, s1, s2, s3, hs0, hs1, hs2, hs3 => by
    rw [show tab k 0 = mkT k fun _ _ _ _ => 1 from rfl, look_mkT k _ s0 s1 s2 s3 hs0 hs1 hs2 hs3]
    rfl
  | m + 1, s0, s1, s2, s3, hs0, hs1, hs2, hs3 => by
    rw [show tab k (m + 1) = mkT k fun s0 s1 s2 s3 =>
      sumTo (fun d => cond (bad s0 s1 s2 s3 d) 0 (look (tab k m) s1 s2 s3 d)) k from rfl,
      look_mkT k _ s0 s1 s2 s3 hs0 hs1 hs2 hs3]
    show sumTo (fun d => cntL m k (fun t => R s0 s1 s2 s3 (d :: t))) k = _
    refine sumTo_congr _ _ k (fun d hd => ?_)
    show cntL m k (fun t => !(bad s0 s1 s2 s3 d) && R s1 s2 s3 d t) = _
    cases bad s0 s1 s2 s3 d
    · show cntL m k (fun t => R s1 s2 s3 d t) = look (tab k m) s1 s2 s3 d
      exact dp k m s1 s2 s3 d hs1 hs2 hs3 hd
    · exact cntL_false m k

/-- the total read off the table -/
def tot (k m : ℕ) : ℕ :=
  sumTo (fun s0 => sumTo (fun s1 => sumTo (fun s2 => sumTo (fun s3 => look (tab k m) s0 s1 s2 s3) k) k) k) k

theorem cnt_total (m k : ℕ) : cntL (m + 4) k B0 = tot k m := by
  show sumTo (fun s0 => sumTo (fun s1 => sumTo (fun s2 => sumTo (fun s3 => cntL m k (fun t => R s0 s1 s2 s3 t)) k) k) k) k = _
  exact sumTo_congr _ _ k (fun s0 hs0 => sumTo_congr _ _ k (fun s1 hs1 => sumTo_congr _ _ k (fun s2 hs2 => sumTo_congr _ _ k (fun s3 hs3 => dp k m s0 s1 s2 s3 hs0 hs1 hs2 hs3))))

theorem hQB (x : Fin 11 → ℕ) : Q x ↔ B0 (List.ofFn x) = true := by
  have e : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10] := by
    rfl
  rw [e]
  simp only [B0, R, Bool.and_eq_true, Bool.not_eq_true', bad_iff, and_true]
  exact Iff.rfl

theorem linkQ (k : ℕ) :
    (univ.filter fun x : Fin 11 → Fin k => Q (fun i => (x i).val)).card = cntL 11 k B0 := by
  rw [← linkL]
  exact congrArg Finset.card (Finset.filter_congr fun x _ => hQB _)

theorem cnt_totalQ (k : ℕ) :
    cntL 11 k B0 = tot k 7 :=
  cnt_total 7 k

theorem A0 : tot 0 7 = 0 := by decide +kernel
theorem A1 : tot 1 7 = 0 := by decide +kernel
theorem A2 : tot 2 7 = 10 := by decide +kernel
theorem A3 : tot 3 7 = 3966 := by decide +kernel
theorem A4 : tot 4 7 = 223505 := by decide +kernel
theorem A5 : tot 5 7 = 4527441 := by decide +kernel
theorem A6 : tot 6 7 = 49270055 := by decide +kernel
theorem A7 : tot 7 7 = 354521087 := by decide +kernel
theorem A8 : tot 8 7 = 1901506446 := by decide +kernel
theorem A9 : tot 9 7 = 8194431990 := by decide +kernel
theorem A10 : tot 10 7 = 29822392392 := by decide +kernel
theorem A11 : tot 11 7 = 94893269020 := by decide +kernel

theorem cg0 (f : ℕ → ℕ) (hf : ∀ N, cntL 11 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 0 = 0 := by
  have h := hf 0
  rw [cnt_totalQ 0, A0] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, show Nat.choose 0 0 = 1 from by decide] at h
  omega

theorem c0 : cnt 11 Q 0 = 0 :=
  cg0 (cnt 11 Q) (fun N => (linkQ N).symm.trans (pattern_count 11 N Q hQ))

theorem cg1 (f : ℕ → ℕ) (hf : ∀ N, cntL 11 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 1 = 0 := by
  have h := hf 1
  rw [cnt_totalQ 1, A1] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, show Nat.choose 1 0 = 1 from by decide, show Nat.choose 1 1 = 1 from by decide] at h
  omega

theorem c1 : cnt 11 Q 1 = 0 :=
  cg1 (cnt 11 Q) (fun N => (linkQ N).symm.trans (pattern_count 11 N Q hQ))

theorem cg2 (f : ℕ → ℕ) (hf : ∀ N, cntL 11 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 2 = 10 := by
  have h := hf 2
  rw [cnt_totalQ 2, A2] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, show Nat.choose 2 0 = 1 from by decide, show Nat.choose 2 1 = 2 from by decide, show Nat.choose 2 2 = 1 from by decide] at h
  omega

theorem c2 : cnt 11 Q 2 = 10 :=
  cg2 (cnt 11 Q) (fun N => (linkQ N).symm.trans (pattern_count 11 N Q hQ))

theorem cg3 (f : ℕ → ℕ) (hf : ∀ N, cntL 11 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 3 = 3936 := by
  have h := hf 3
  rw [cnt_totalQ 3, A3] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, show Nat.choose 3 0 = 1 from by decide, show Nat.choose 3 1 = 3 from by decide, show Nat.choose 3 2 = 3 from by decide, show Nat.choose 3 3 = 1 from by decide] at h
  omega

theorem c3 : cnt 11 Q 3 = 3936 :=
  cg3 (cnt 11 Q) (fun N => (linkQ N).symm.trans (pattern_count 11 N Q hQ))

theorem cg4 (f : ℕ → ℕ) (hf : ∀ N, cntL 11 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 4 = 207701 := by
  have h := hf 4
  rw [cnt_totalQ 4, A4] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, show Nat.choose 4 0 = 1 from by decide, show Nat.choose 4 1 = 4 from by decide, show Nat.choose 4 2 = 6 from by decide, show Nat.choose 4 3 = 4 from by decide, show Nat.choose 4 4 = 1 from by decide] at h
  omega

theorem c4 : cnt 11 Q 4 = 207701 :=
  cg4 (cnt 11 Q) (fun N => (linkQ N).symm.trans (pattern_count 11 N Q hQ))

theorem cg5 (f : ℕ → ℕ) (hf : ∀ N, cntL 11 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 5 = 3449476 := by
  have h := hf 5
  rw [cnt_totalQ 5, A5] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, cg4 f hf, show Nat.choose 5 0 = 1 from by decide, show Nat.choose 5 1 = 5 from by decide, show Nat.choose 5 2 = 10 from by decide, show Nat.choose 5 3 = 10 from by decide, show Nat.choose 5 4 = 5 from by decide, show Nat.choose 5 5 = 1 from by decide] at h
  omega

theorem c5 : cnt 11 Q 5 = 3449476 :=
  cg5 (cnt 11 Q) (fun N => (linkQ N).symm.trans (pattern_count 11 N Q hQ))

theorem cg6 (f : ℕ → ℕ) (hf : ∀ N, cntL 11 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 6 = 25378814 := by
  have h := hf 6
  rw [cnt_totalQ 6, A6] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, cg4 f hf, cg5 f hf, show Nat.choose 6 0 = 1 from by decide, show Nat.choose 6 1 = 6 from by decide, show Nat.choose 6 2 = 15 from by decide, show Nat.choose 6 3 = 20 from by decide, show Nat.choose 6 4 = 15 from by decide, show Nat.choose 6 5 = 6 from by decide, show Nat.choose 6 6 = 1 from by decide] at h
  omega

theorem c6 : cnt 11 Q 6 = 25378814 :=
  cg6 (cnt 11 Q) (fun N => (linkQ N).symm.trans (pattern_count 11 N Q hQ))

theorem cg7 (f : ℕ → ℕ) (hf : ∀ N, cntL 11 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 7 = 97022888 := by
  have h := hf 7
  rw [cnt_totalQ 7, A7] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, cg4 f hf, cg5 f hf, cg6 f hf, show Nat.choose 7 0 = 1 from by decide, show Nat.choose 7 1 = 7 from by decide, show Nat.choose 7 2 = 21 from by decide, show Nat.choose 7 3 = 35 from by decide, show Nat.choose 7 4 = 35 from by decide, show Nat.choose 7 5 = 21 from by decide, show Nat.choose 7 6 = 7 from by decide, show Nat.choose 7 7 = 1 from by decide] at h
  omega

theorem c7 : cnt 11 Q 7 = 97022888 :=
  cg7 (cnt 11 Q) (fun N => (linkQ N).symm.trans (pattern_count 11 N Q hQ))

theorem cg8 (f : ℕ → ℕ) (hf : ∀ N, cntL 11 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 8 = 206786128 := by
  have h := hf 8
  rw [cnt_totalQ 8, A8] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, cg4 f hf, cg5 f hf, cg6 f hf, cg7 f hf, show Nat.choose 8 0 = 1 from by decide, show Nat.choose 8 1 = 8 from by decide, show Nat.choose 8 2 = 28 from by decide, show Nat.choose 8 3 = 56 from by decide, show Nat.choose 8 4 = 70 from by decide, show Nat.choose 8 5 = 56 from by decide, show Nat.choose 8 6 = 28 from by decide, show Nat.choose 8 7 = 8 from by decide, show Nat.choose 8 8 = 1 from by decide] at h
  omega

theorem c8 : cnt 11 Q 8 = 206786128 :=
  cg8 (cnt 11 Q) (fun N => (linkQ N).symm.trans (pattern_count 11 N Q hQ))

theorem cg9 (f : ℕ → ℕ) (hf : ∀ N, cntL 11 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 9 = 247577208 := by
  have h := hf 9
  rw [cnt_totalQ 9, A9] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, cg4 f hf, cg5 f hf, cg6 f hf, cg7 f hf, cg8 f hf, show Nat.choose 9 0 = 1 from by decide, show Nat.choose 9 1 = 9 from by decide, show Nat.choose 9 2 = 36 from by decide, show Nat.choose 9 3 = 84 from by decide, show Nat.choose 9 4 = 126 from by decide, show Nat.choose 9 5 = 126 from by decide, show Nat.choose 9 6 = 84 from by decide, show Nat.choose 9 7 = 36 from by decide, show Nat.choose 9 8 = 9 from by decide, show Nat.choose 9 9 = 1 from by decide] at h
  omega

theorem c9 : cnt 11 Q 9 = 247577208 :=
  cg9 (cnt 11 Q) (fun N => (linkQ N).symm.trans (pattern_count 11 N Q hQ))

theorem cg10 (f : ℕ → ℕ) (hf : ∀ N, cntL 11 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 10 = 155589120 := by
  have h := hf 10
  rw [cnt_totalQ 10, A10] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, cg4 f hf, cg5 f hf, cg6 f hf, cg7 f hf, cg8 f hf, cg9 f hf, show Nat.choose 10 0 = 1 from by decide, show Nat.choose 10 1 = 10 from by decide, show Nat.choose 10 2 = 45 from by decide, show Nat.choose 10 3 = 120 from by decide, show Nat.choose 10 4 = 210 from by decide, show Nat.choose 10 5 = 252 from by decide, show Nat.choose 10 6 = 210 from by decide, show Nat.choose 10 7 = 120 from by decide, show Nat.choose 10 8 = 45 from by decide, show Nat.choose 10 9 = 10 from by decide, show Nat.choose 10 10 = 1 from by decide] at h
  omega

theorem c10 : cnt 11 Q 10 = 155589120 :=
  cg10 (cnt 11 Q) (fun N => (linkQ N).symm.trans (pattern_count 11 N Q hQ))

theorem cg11 (f : ℕ → ℕ) (hf : ∀ N, cntL 11 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 11 = 39916800 := by
  have h := hf 11
  rw [cnt_totalQ 11, A11] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, cg4 f hf, cg5 f hf, cg6 f hf, cg7 f hf, cg8 f hf, cg9 f hf, cg10 f hf, show Nat.choose 11 0 = 1 from by decide, show Nat.choose 11 1 = 11 from by decide, show Nat.choose 11 2 = 55 from by decide, show Nat.choose 11 3 = 165 from by decide, show Nat.choose 11 4 = 330 from by decide, show Nat.choose 11 5 = 462 from by decide, show Nat.choose 11 6 = 462 from by decide, show Nat.choose 11 7 = 330 from by decide, show Nat.choose 11 8 = 165 from by decide, show Nat.choose 11 9 = 55 from by decide, show Nat.choose 11 10 = 11 from by decide, show Nat.choose 11 11 = 1 from by decide] at h
  omega

theorem c11 : cnt 11 Q 11 = 39916800 :=
  cg11 (cnt 11 Q) (fun N => (linkQ N).symm.trans (pattern_count 11 N Q hQ))

theorem a_sum (n : ℕ) : Mine.S_oeis_a249851.a n =
    (n + 1).choose 1 * 0 + (n + 1).choose 2 * 10 + (n + 1).choose 3 * 3936 + (n + 1).choose 4 * 207701 + (n + 1).choose 5 * 3449476 + (n + 1).choose 6 * 25378814 + (n + 1).choose 7 * 97022888 + (n + 1).choose 8 * 206786128 + (n + 1).choose 9 * 247577208 + (n + 1).choose 10 * 155589120 + (n + 1).choose 11 * 39916800 := by
  have h : Mine.S_oeis_a249851.a n =
      (univ.filter fun x : Fin 11 → Fin (n + 1) => Q (fun i => (x i).val)).card := by
    unfold Mine.S_oeis_a249851.a
    exact congrArg Finset.card (Finset.filter_congr (fun x _ => char n x))
  rw [h, pattern_count 11 (n + 1) Q hQ]
  have e1 : ∑ k ∈ range (n + 1 + 1), (n + 1).choose k * cnt 11 Q k =
      ∑ k ∈ range (n + 14), (n + 1).choose k * cnt 11 Q k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => ?_)
    have hk' : n + 1 < k := by
      have := mt Finset.mem_range.2 hk
      omega
    rw [Nat.choose_eq_zero_of_lt hk', Nat.zero_mul]
  have e2 : ∑ k ∈ range 12, (n + 1).choose k * cnt 11 Q k =
      ∑ k ∈ range (n + 14), (n + 1).choose k * cnt 11 Q k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => ?_)
    have hk' : 11 < k := by
      have := mt Finset.mem_range.2 hk
      omega
    rw [cnt_zero 11 Q k hk', Nat.mul_zero]
  rw [e1, ← e2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11]
  ring

theorem ch1 (N : ℕ) : (1 : ℤ) * (N.choose 1 : ℤ) = N := by
  rw [Nat.choose_one_right, one_mul]

theorem ch2 (N : ℕ) : 2 * (N.choose 2 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 2 = N.choose 1 + N.choose 2 := Nat.choose_succ_succ' N 1
    have h1 := ch1 N
    rw [e]
    push_cast
    linarith

theorem ch3 (N : ℕ) : 6 * (N.choose 3 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 3 = N.choose 2 + N.choose 3 := Nat.choose_succ_succ' N 2
    have h1 := ch2 N
    rw [e]
    push_cast
    linarith

theorem ch4 (N : ℕ) : 24 * (N.choose 4 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 4 = N.choose 3 + N.choose 4 := Nat.choose_succ_succ' N 3
    have h1 := ch3 N
    rw [e]
    push_cast
    linarith

theorem ch5 (N : ℕ) : 120 * (N.choose 5 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) * ((N : ℤ) - 4) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 5 = N.choose 4 + N.choose 5 := Nat.choose_succ_succ' N 4
    have h1 := ch4 N
    rw [e]
    push_cast
    linarith

theorem ch6 (N : ℕ) : 720 * (N.choose 6 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) * ((N : ℤ) - 4) * ((N : ℤ) - 5) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 6 = N.choose 5 + N.choose 6 := Nat.choose_succ_succ' N 5
    have h1 := ch5 N
    rw [e]
    push_cast
    linarith

theorem ch7 (N : ℕ) : 5040 * (N.choose 7 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) * ((N : ℤ) - 4) * ((N : ℤ) - 5) * ((N : ℤ) - 6) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 7 = N.choose 6 + N.choose 7 := Nat.choose_succ_succ' N 6
    have h1 := ch6 N
    rw [e]
    push_cast
    linarith

theorem ch8 (N : ℕ) : 40320 * (N.choose 8 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) * ((N : ℤ) - 4) * ((N : ℤ) - 5) * ((N : ℤ) - 6) * ((N : ℤ) - 7) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 8 = N.choose 7 + N.choose 8 := Nat.choose_succ_succ' N 7
    have h1 := ch7 N
    rw [e]
    push_cast
    linarith

theorem ch9 (N : ℕ) : 362880 * (N.choose 9 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) * ((N : ℤ) - 4) * ((N : ℤ) - 5) * ((N : ℤ) - 6) * ((N : ℤ) - 7) * ((N : ℤ) - 8) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 9 = N.choose 8 + N.choose 9 := Nat.choose_succ_succ' N 8
    have h1 := ch8 N
    rw [e]
    push_cast
    linarith

theorem ch10 (N : ℕ) : 3628800 * (N.choose 10 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) * ((N : ℤ) - 4) * ((N : ℤ) - 5) * ((N : ℤ) - 6) * ((N : ℤ) - 7) * ((N : ℤ) - 8) * ((N : ℤ) - 9) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 10 = N.choose 9 + N.choose 10 := Nat.choose_succ_succ' N 9
    have h1 := ch9 N
    rw [e]
    push_cast
    linarith

theorem ch11 (N : ℕ) : 39916800 * (N.choose 11 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) * ((N : ℤ) - 3) * ((N : ℤ) - 4) * ((N : ℤ) - 5) * ((N : ℤ) - 6) * ((N : ℤ) - 7) * ((N : ℤ) - 8) * ((N : ℤ) - 9) * ((N : ℤ) - 10) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (N + 1).choose 11 = N.choose 10 + N.choose 11 := Nat.choose_succ_succ' N 10
    have h1 := ch10 N
    rw [e]
    push_cast
    linarith

theorem hF (n : ℕ) : 39916800 * (Mine.S_oeis_a249851.a n : ℤ) =
    0 * (((n : ℤ) + 1)) + 199584000 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1)) + 26185420800 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2)) + 345448303200 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3)) + 1147433696640 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4)) + 1407001448160 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5)) + 768421272960 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6)) + 204718266720 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) * (((n : ℤ) + 1) - 7)) + 27233492880 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) * (((n : ℤ) + 1) - 7) * (((n : ℤ) + 1) - 8)) + 1711480320 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) * (((n : ℤ) + 1) - 7) * (((n : ℤ) + 1) - 8) * (((n : ℤ) + 1) - 9)) + 39916800 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) * (((n : ℤ) + 1) - 7) * (((n : ℤ) + 1) - 8) * (((n : ℤ) + 1) - 9) * (((n : ℤ) + 1) - 10)) := by
  have ha : (Mine.S_oeis_a249851.a n : ℤ) =
      ((n + 1).choose 1 : ℤ) * 0 + ((n + 1).choose 2 : ℤ) * 10 + ((n + 1).choose 3 : ℤ) * 3936 + ((n + 1).choose 4 : ℤ) * 207701 + ((n + 1).choose 5 : ℤ) * 3449476 + ((n + 1).choose 6 : ℤ) * 25378814 + ((n + 1).choose 7 : ℤ) * 97022888 + ((n + 1).choose 8 : ℤ) * 206786128 + ((n + 1).choose 9 : ℤ) * 247577208 + ((n + 1).choose 10 : ℤ) * 155589120 + ((n + 1).choose 11 : ℤ) * 39916800 := by
    rw [a_sum]
    push_cast
    ring
  have h1 : 1 * ((n + 1).choose 1 : ℤ) = ((n : ℤ) + 1) := by
    have := ch1 (n + 1)
    push_cast at this
    linear_combination this
  have h2 : 2 * ((n + 1).choose 2 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) := by
    have := ch2 (n + 1)
    push_cast at this
    linear_combination this
  have h3 : 6 * ((n + 1).choose 3 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) := by
    have := ch3 (n + 1)
    push_cast at this
    linear_combination this
  have h4 : 24 * ((n + 1).choose 4 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) := by
    have := ch4 (n + 1)
    push_cast at this
    linear_combination this
  have h5 : 120 * ((n + 1).choose 5 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) := by
    have := ch5 (n + 1)
    push_cast at this
    linear_combination this
  have h6 : 720 * ((n + 1).choose 6 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) := by
    have := ch6 (n + 1)
    push_cast at this
    linear_combination this
  have h7 : 5040 * ((n + 1).choose 7 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) := by
    have := ch7 (n + 1)
    push_cast at this
    linear_combination this
  have h8 : 40320 * ((n + 1).choose 8 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) * (((n : ℤ) + 1) - 7) := by
    have := ch8 (n + 1)
    push_cast at this
    linear_combination this
  have h9 : 362880 * ((n + 1).choose 9 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) * (((n : ℤ) + 1) - 7) * (((n : ℤ) + 1) - 8) := by
    have := ch9 (n + 1)
    push_cast at this
    linear_combination this
  have h10 : 3628800 * ((n + 1).choose 10 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) * (((n : ℤ) + 1) - 7) * (((n : ℤ) + 1) - 8) * (((n : ℤ) + 1) - 9) := by
    have := ch10 (n + 1)
    push_cast at this
    linear_combination this
  have h11 : 39916800 * ((n + 1).choose 11 : ℤ) = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) * (((n : ℤ) + 1) - 7) * (((n : ℤ) + 1) - 8) * (((n : ℤ) + 1) - 9) * (((n : ℤ) + 1) - 10) := by
    have := ch11 (n + 1)
    push_cast at this
    linear_combination this
  linear_combination 39916800 * ha + 0 * h1 + 199584000 * h2 + 26185420800 * h3 + 345448303200 * h4 + 1147433696640 * h5 + 1407001448160 * h6 + 768421272960 * h7 + 204718266720 * h8 + 27233492880 * h9 + 1711480320 * h10 + 39916800 * h11

theorem a_val (n : ℕ) (v : ℤ)
    (h : 0 * (((n : ℤ) + 1)) + 199584000 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1)) + 26185420800 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2)) + 345448303200 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3)) + 1147433696640 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4)) + 1407001448160 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5)) + 768421272960 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6)) + 204718266720 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) * (((n : ℤ) + 1) - 7)) + 27233492880 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) * (((n : ℤ) + 1) - 7) * (((n : ℤ) + 1) - 8)) + 1711480320 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) * (((n : ℤ) + 1) - 7) * (((n : ℤ) + 1) - 8) * (((n : ℤ) + 1) - 9)) + 39916800 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) * (((n : ℤ) + 1) - 7) * (((n : ℤ) + 1) - 8) * (((n : ℤ) + 1) - 9) * (((n : ℤ) + 1) - 10)) = 39916800 * v) :
    (Mine.S_oeis_a249851.a n : ℤ) = v := by
  have := hF n
  linarith

/-- the coefficients of the entry's generating function (offset 1) -/
def b (n : ℕ) : ℤ := if n = 0 then (0 : ℤ) else (Mine.S_oeis_a249851.a n : ℤ)

end A249851

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Mine.sol : Mine.S_oeis_a249851.MainProp := by
  unfold Mine.S_oeis_a249851.MainProp
  have hrec : ∀ n : ℕ, 12 < n →
      (Mine.S_oeis_a249851.a n : ℤ) = 12 * Mine.S_oeis_a249851.a (n - 1) - 66 * Mine.S_oeis_a249851.a (n - 2) + 220 * Mine.S_oeis_a249851.a (n - 3) - 495 * Mine.S_oeis_a249851.a (n - 4) + 792 * Mine.S_oeis_a249851.a (n - 5) - 924 * Mine.S_oeis_a249851.a (n - 6) + 792 * Mine.S_oeis_a249851.a (n - 7) - 495 * Mine.S_oeis_a249851.a (n - 8) + 220 * Mine.S_oeis_a249851.a (n - 9) - 66 * Mine.S_oeis_a249851.a (n - 10) + 12 * Mine.S_oeis_a249851.a (n - 11) - Mine.S_oeis_a249851.a (n - 12) := by
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 13 := ⟨n - 13, by omega⟩
    have e1 : j + 13 - 1 = j + 12 := by omega
    have e2 : j + 13 - 2 = j + 11 := by omega
    have e3 : j + 13 - 3 = j + 10 := by omega
    have e4 : j + 13 - 4 = j + 9 := by omega
    have e5 : j + 13 - 5 = j + 8 := by omega
    have e6 : j + 13 - 6 = j + 7 := by omega
    have e7 : j + 13 - 7 = j + 6 := by omega
    have e8 : j + 13 - 8 = j + 5 := by omega
    have e9 : j + 13 - 9 = j + 4 := by omega
    have e10 : j + 13 - 10 = j + 3 := by omega
    have e11 : j + 13 - 11 = j + 2 := by omega
    have e12 : j + 13 - 12 = j + 1 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
    have g0 := A249851.hF (j + 13)
    have g1 := A249851.hF (j + 12)
    have g2 := A249851.hF (j + 11)
    have g3 := A249851.hF (j + 10)
    have g4 := A249851.hF (j + 9)
    have g5 := A249851.hF (j + 8)
    have g6 := A249851.hF (j + 7)
    have g7 := A249851.hF (j + 6)
    have g8 := A249851.hF (j + 5)
    have g9 := A249851.hF (j + 4)
    have g10 := A249851.hF (j + 3)
    have g11 := A249851.hF (j + 2)
    have g12 := A249851.hF (j + 1)
    push_cast at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12
    have keyF : 39916800 * (Mine.S_oeis_a249851.a (j + 13) : ℤ) =
        39916800 * (12 * (Mine.S_oeis_a249851.a (j + 12) : ℤ) - 66 * (Mine.S_oeis_a249851.a (j + 11) : ℤ) + 220 * (Mine.S_oeis_a249851.a (j + 10) : ℤ) - 495 * (Mine.S_oeis_a249851.a (j + 9) : ℤ) + 792 * (Mine.S_oeis_a249851.a (j + 8) : ℤ) - 924 * (Mine.S_oeis_a249851.a (j + 7) : ℤ) + 792 * (Mine.S_oeis_a249851.a (j + 6) : ℤ) - 495 * (Mine.S_oeis_a249851.a (j + 5) : ℤ) + 220 * (Mine.S_oeis_a249851.a (j + 4) : ℤ) - 66 * (Mine.S_oeis_a249851.a (j + 3) : ℤ) + 12 * (Mine.S_oeis_a249851.a (j + 2) : ℤ) - (Mine.S_oeis_a249851.a (j + 1) : ℤ)) := by
      linear_combination g0 - 12 * g1 + 66 * g2 - 220 * g3 + 495 * g4 - 792 * g5 + 924 * g6 - 792 * g7 + 495 * g8 - 220 * g9 + 66 * g10 - 12 * g11 + g12
    linarith
  have hcf : ∀ n : ℕ, 39916800 * (Mine.S_oeis_a249851.a n : ℤ) =
      39916800 * (n : ℤ) ^ 11 + -44858880 * (n : ℤ) ^ 10 + 263041680 * (n : ℤ) ^ 9 + -217221840 * (n : ℤ) ^ 8 + 338294880 * (n : ℤ) ^ 7 + 65862720 * (n : ℤ) ^ 6 + -274816080 * (n : ℤ) ^ 5 + 379661040 * (n : ℤ) ^ 4 + -183485280 * (n : ℤ) ^ 3 + 16140960 * (n : ℤ) ^ 2 + 16632000 * (n : ℤ) + 0 := by
    intro n
    linear_combination A249851.hF n
  refine ⟨hcf, hrec, ?_⟩
  have v1 : (Mine.S_oeis_a249851.a 1 : ℤ) = 10 := A249851.a_val 1 10 (by norm_num)
  have v2 : (Mine.S_oeis_a249851.a 2 : ℤ) = 3966 := A249851.a_val 2 3966 (by norm_num)
  have v3 : (Mine.S_oeis_a249851.a 3 : ℤ) = 223505 := A249851.a_val 3 223505 (by norm_num)
  have v4 : (Mine.S_oeis_a249851.a 4 : ℤ) = 4527441 := A249851.a_val 4 4527441 (by norm_num)
  have v5 : (Mine.S_oeis_a249851.a 5 : ℤ) = 49270055 := A249851.a_val 5 49270055 (by norm_num)
  have v6 : (Mine.S_oeis_a249851.a 6 : ℤ) = 354521087 := A249851.a_val 6 354521087 (by norm_num)
  have v7 : (Mine.S_oeis_a249851.a 7 : ℤ) = 1901506446 := A249851.a_val 7 1901506446 (by norm_num)
  have v8 : (Mine.S_oeis_a249851.a 8 : ℤ) = 8194431990 := A249851.a_val 8 8194431990 (by norm_num)
  have v9 : (Mine.S_oeis_a249851.a 9 : ℤ) = 29822392392 := A249851.a_val 9 29822392392 (by norm_num)
  have v10 : (Mine.S_oeis_a249851.a 10 : ℤ) = 94893269020 := A249851.a_val 10 94893269020 (by norm_num)
  have v11 : (Mine.S_oeis_a249851.a 11 : ℤ) = 270701817639 := A249851.a_val 11 270701817639 (by norm_num)
  have v12 : (Mine.S_oeis_a249851.a 12 : ℤ) = 705393878111 := A249851.a_val 12 705393878111 (by norm_num)
  have hb : ∀ m : ℕ, 0 < m → A249851.b m = (Mine.S_oeis_a249851.a m : ℤ) :=
    fun m hm => if_neg (by omega)
  have keyG : ∀ f : ℕ → ℤ, f 0 = 0 → f 1 = 10 → f 2 = 3966 → f 3 = 223505 → f 4 = 4527441 → f 5 = 49270055 → f 6 = 354521087 → f 7 = 1901506446 → f 8 = 8194431990 → f 9 = 29822392392 → f 10 = 94893269020 → f 11 = 270701817639 → f 12 = 705393878111 →
      (∀ n : ℕ, 12 < n → f n = 12 * f (n - 1) - 66 * f (n - 2) + 220 * f (n - 3) - 495 * f (n - 4) + 792 * f (n - 5) - 924 * f (n - 6) + 792 * f (n - 7) - 495 * f (n - 8) + 220 * f (n - 9) - 66 * f (n - 10) + 12 * f (n - 11) - f (n - 12)) →
      ∀ n : ℕ, f n
      - 12 * (if 1 ≤ n then f (n - 1) else 0)
      + 66 * (if 2 ≤ n then f (n - 2) else 0)
      - 220 * (if 3 ≤ n then f (n - 3) else 0)
      + 495 * (if 4 ≤ n then f (n - 4) else 0)
      - 792 * (if 5 ≤ n then f (n - 5) else 0)
      + 924 * (if 6 ≤ n then f (n - 6) else 0)
      - 792 * (if 7 ≤ n then f (n - 7) else 0)
      + 495 * (if 8 ≤ n then f (n - 8) else 0)
      - 220 * (if 9 ≤ n then f (n - 9) else 0)
      + 66 * (if 10 ≤ n then f (n - 10) else 0)
      - 12 * (if 11 ≤ n then f (n - 11) else 0)
      + (if 12 ≤ n then f (n - 12) else 0)
      = 10 * (if n = 1 then 1 else 0) + 3846 * (if n = 2 then 1 else 0) + 176573 * (if n = 3 then 1 else 0) + 2104937 * (if n = 4 then 1 else 0) + 8824523 * (if n = 5 then 1 else 0) + 14875683 * (if n = 6 then 1 else 0) + 10543155 * (if n = 7 then 1 else 0) + 3058279 * (if n = 8 then 1 else 0) + 321259 * (if n = 9 then 1 else 0) + 8535 * (if n = 10 then 1 else 0) := by
    intro f w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 hr n
    by_cases hn : n < 13
    · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
      · norm_num [w0]
      · norm_num [w1, w0]
      · norm_num [w2, w1, w0]
      · norm_num [w3, w2, w1, w0]
      · norm_num [w4, w3, w2, w1, w0]
      · norm_num [w5, w4, w3, w2, w1, w0]
      · norm_num [w6, w5, w4, w3, w2, w1, w0]
      · norm_num [w7, w6, w5, w4, w3, w2, w1, w0]
      · norm_num [w8, w7, w6, w5, w4, w3, w2, w1, w0]
      · norm_num [w9, w8, w7, w6, w5, w4, w3, w2, w1, w0]
      · norm_num [w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0]
      · norm_num [w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0]
      · norm_num [w12, w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0]
    · have h := hr n (by omega)
      simp only [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega), if_pos (show 5 ≤ n by omega), if_pos (show 6 ≤ n by omega), if_pos (show 7 ≤ n by omega), if_pos (show 8 ≤ n by omega), if_pos (show 9 ≤ n by omega), if_pos (show 10 ≤ n by omega), if_pos (show 11 ≤ n by omega), if_pos (show 12 ≤ n by omega), if_neg (show ¬ n = 1 by omega), if_neg (show ¬ n = 2 by omega), if_neg (show ¬ n = 3 by omega), if_neg (show ¬ n = 4 by omega), if_neg (show ¬ n = 5 by omega), if_neg (show ¬ n = 6 by omega), if_neg (show ¬ n = 7 by omega), if_neg (show ¬ n = 8 by omega), if_neg (show ¬ n = 9 by omega), if_neg (show ¬ n = 10 by omega)]
      linear_combination h
  have hrb : ∀ n : ℕ, 12 < n → A249851.b n = 12 * A249851.b (n - 1) - 66 * A249851.b (n - 2) + 220 * A249851.b (n - 3) - 495 * A249851.b (n - 4) + 792 * A249851.b (n - 5) - 924 * A249851.b (n - 6) + 792 * A249851.b (n - 7) - 495 * A249851.b (n - 8) + 220 * A249851.b (n - 9) - 66 * A249851.b (n - 10) + 12 * A249851.b (n - 11) - A249851.b (n - 12) := by
    intro n hn
    have h := hrec n hn
    have e0 := hb n (by omega)
    have e1 := hb (n - 1) (by omega)
    have e2 := hb (n - 2) (by omega)
    have e3 := hb (n - 3) (by omega)
    have e4 := hb (n - 4) (by omega)
    have e5 := hb (n - 5) (by omega)
    have e6 := hb (n - 6) (by omega)
    have e7 := hb (n - 7) (by omega)
    have e8 := hb (n - 8) (by omega)
    have e9 := hb (n - 9) (by omega)
    have e10 := hb (n - 10) (by omega)
    have e11 := hb (n - 11) (by omega)
    have e12 := hb (n - 12) (by omega)
    linear_combination h + e0 - 12 * e1 + 66 * e2 - 220 * e3 + 495 * e4 - 792 * e5 + 924 * e6 - 792 * e7 + 495 * e8 - 220 * e9 + 66 * e10 - 12 * e11 + e12
  have key : ∀ n : ℕ, A249851.b n
      - 12 * (if 1 ≤ n then A249851.b (n - 1) else 0)
      + 66 * (if 2 ≤ n then A249851.b (n - 2) else 0)
      - 220 * (if 3 ≤ n then A249851.b (n - 3) else 0)
      + 495 * (if 4 ≤ n then A249851.b (n - 4) else 0)
      - 792 * (if 5 ≤ n then A249851.b (n - 5) else 0)
      + 924 * (if 6 ≤ n then A249851.b (n - 6) else 0)
      - 792 * (if 7 ≤ n then A249851.b (n - 7) else 0)
      + 495 * (if 8 ≤ n then A249851.b (n - 8) else 0)
      - 220 * (if 9 ≤ n then A249851.b (n - 9) else 0)
      + 66 * (if 10 ≤ n then A249851.b (n - 10) else 0)
      - 12 * (if 11 ≤ n then A249851.b (n - 11) else 0)
      + (if 12 ≤ n then A249851.b (n - 12) else 0)
      = 10 * (if n = 1 then 1 else 0) + 3846 * (if n = 2 then 1 else 0) + 176573 * (if n = 3 then 1 else 0) + 2104937 * (if n = 4 then 1 else 0) + 8824523 * (if n = 5 then 1 else 0) + 14875683 * (if n = 6 then 1 else 0) + 10543155 * (if n = 7 then 1 else 0) + 3058279 * (if n = 8 then 1 else 0) + 321259 * (if n = 9 then 1 else 0) + 8535 * (if n = 10 then 1 else 0) :=
    keyG A249851.b (if_pos rfl) ((hb 1 (by decide)).trans v1) ((hb 2 (by decide)).trans v2) ((hb 3 (by decide)).trans v3) ((hb 4 (by decide)).trans v4) ((hb 5 (by decide)).trans v5) ((hb 6 (by decide)).trans v6) ((hb 7 (by decide)).trans v7) ((hb 8 (by decide)).trans v8) ((hb 9 (by decide)).trans v9) ((hb 10 (by decide)).trans v10) ((hb 11 (by decide)).trans v11) ((hb 12 (by decide)).trans v12) hrb
  have k10 : (PowerSeries.C (10 : ℤ)) = 10 := map_ofNat _ 10
  have k12 : (PowerSeries.C (12 : ℤ)) = 12 := map_ofNat _ 12
  have k66 : (PowerSeries.C (66 : ℤ)) = 66 := map_ofNat _ 66
  have k220 : (PowerSeries.C (220 : ℤ)) = 220 := map_ofNat _ 220
  have k495 : (PowerSeries.C (495 : ℤ)) = 495 := map_ofNat _ 495
  have k792 : (PowerSeries.C (792 : ℤ)) = 792 := map_ofNat _ 792
  have k924 : (PowerSeries.C (924 : ℤ)) = 924 := map_ofNat _ 924
  have k3846 : (PowerSeries.C (3846 : ℤ)) = 3846 := map_ofNat _ 3846
  have k8535 : (PowerSeries.C (8535 : ℤ)) = 8535 := map_ofNat _ 8535
  have k176573 : (PowerSeries.C (176573 : ℤ)) = 176573 := map_ofNat _ 176573
  have k321259 : (PowerSeries.C (321259 : ℤ)) = 321259 := map_ofNat _ 321259
  have k2104937 : (PowerSeries.C (2104937 : ℤ)) = 2104937 := map_ofNat _ 2104937
  have k3058279 : (PowerSeries.C (3058279 : ℤ)) = 3058279 := map_ofNat _ 3058279
  have k8824523 : (PowerSeries.C (8824523 : ℤ)) = 8824523 := map_ofNat _ 8824523
  have k10543155 : (PowerSeries.C (10543155 : ℤ)) = 10543155 := map_ofNat _ 10543155
  have k14875683 : (PowerSeries.C (14875683 : ℤ)) = 14875683 := map_ofNat _ 14875683
  show (1 - PowerSeries.X) ^ 12 * PowerSeries.mk A249851.b =
      PowerSeries.X * (10 + 3846 * PowerSeries.X + 176573 * PowerSeries.X ^ 2 + 2104937 * PowerSeries.X ^ 3 + 8824523 * PowerSeries.X ^ 4 + 14875683 * PowerSeries.X ^ 5 + 10543155 * PowerSeries.X ^ 6 + 3058279 * PowerSeries.X ^ 7 + 321259 * PowerSeries.X ^ 8 + 8535 * PowerSeries.X ^ 9 + 0 * PowerSeries.X ^ 10 + 0 * PowerSeries.X ^ 11)
  have el : (1 - PowerSeries.X) ^ 12 * PowerSeries.mk A249851.b
      = PowerSeries.mk A249851.b
        - PowerSeries.C (12 : ℤ) * (PowerSeries.mk A249851.b * PowerSeries.X ^ 1)
        + PowerSeries.C (66 : ℤ) * (PowerSeries.mk A249851.b * PowerSeries.X ^ 2)
        - PowerSeries.C (220 : ℤ) * (PowerSeries.mk A249851.b * PowerSeries.X ^ 3)
        + PowerSeries.C (495 : ℤ) * (PowerSeries.mk A249851.b * PowerSeries.X ^ 4)
        - PowerSeries.C (792 : ℤ) * (PowerSeries.mk A249851.b * PowerSeries.X ^ 5)
        + PowerSeries.C (924 : ℤ) * (PowerSeries.mk A249851.b * PowerSeries.X ^ 6)
        - PowerSeries.C (792 : ℤ) * (PowerSeries.mk A249851.b * PowerSeries.X ^ 7)
        + PowerSeries.C (495 : ℤ) * (PowerSeries.mk A249851.b * PowerSeries.X ^ 8)
        - PowerSeries.C (220 : ℤ) * (PowerSeries.mk A249851.b * PowerSeries.X ^ 9)
        + PowerSeries.C (66 : ℤ) * (PowerSeries.mk A249851.b * PowerSeries.X ^ 10)
        - PowerSeries.C (12 : ℤ) * (PowerSeries.mk A249851.b * PowerSeries.X ^ 11)
        + PowerSeries.mk A249851.b * PowerSeries.X ^ 12 := by
    rw [k12, k66, k220, k495, k792, k924]
    ring
  have er : (PowerSeries.X : PowerSeries ℤ) * (10 + 3846 * PowerSeries.X + 176573 * PowerSeries.X ^ 2 + 2104937 * PowerSeries.X ^ 3 + 8824523 * PowerSeries.X ^ 4 + 14875683 * PowerSeries.X ^ 5 + 10543155 * PowerSeries.X ^ 6 + 3058279 * PowerSeries.X ^ 7 + 321259 * PowerSeries.X ^ 8 + 8535 * PowerSeries.X ^ 9 + 0 * PowerSeries.X ^ 10 + 0 * PowerSeries.X ^ 11)
      = PowerSeries.C (10 : ℤ) * PowerSeries.X ^ 1 + PowerSeries.C (3846 : ℤ) * PowerSeries.X ^ 2 + PowerSeries.C (176573 : ℤ) * PowerSeries.X ^ 3 + PowerSeries.C (2104937 : ℤ) * PowerSeries.X ^ 4 + PowerSeries.C (8824523 : ℤ) * PowerSeries.X ^ 5 + PowerSeries.C (14875683 : ℤ) * PowerSeries.X ^ 6 + PowerSeries.C (10543155 : ℤ) * PowerSeries.X ^ 7 + PowerSeries.C (3058279 : ℤ) * PowerSeries.X ^ 8 + PowerSeries.C (321259 : ℤ) * PowerSeries.X ^ 9 + PowerSeries.C (8535 : ℤ) * PowerSeries.X ^ 10 := by
    rw [k10, k3846, k8535, k176573, k321259, k2104937, k3058279, k8824523, k10543155, k14875683]
    ring
  rw [el, er]
  ext n
  have hC : ∀ (k : ℕ) (c : ℤ) (m : ℕ),
      (if k ≤ m then (if m - k = 0 then c else 0) else 0) = c * (if m = k then 1 else 0) := by
    intro k c m
    split_ifs <;> omega
  simp only [map_add, map_sub, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, PowerSeries.coeff_C, hC]
  exact key n


theorem Mine.cardlt (g : Fin 5 → ℕ) (v : ℕ) :
    (Finset.univ.filter fun t : Fin 5 => g t < v).card =
      Mine.S_oeis_a249851.ilt (g 0) v + Mine.S_oeis_a249851.ilt (g 1) v + Mine.S_oeis_a249851.ilt (g 2) v + Mine.S_oeis_a249851.ilt (g 3) v + Mine.S_oeis_a249851.ilt (g 4) v := by
  rw [Finset.card_filter, Fin.sum_univ_five]
  rfl

theorem Mine.cardle (g : Fin 5 → ℕ) (v : ℕ) :
    (Finset.univ.filter fun t : Fin 5 => g t ≤ v).card =
      Mine.S_oeis_a249851.ile (g 0) v + Mine.S_oeis_a249851.ile (g 1) v + Mine.S_oeis_a249851.ile (g 2) v + Mine.S_oeis_a249851.ile (g 3) v + Mine.S_oeis_a249851.ile (g 4) v := by
  rw [Finset.card_filter, Fin.sum_univ_five]
  rfl

theorem Mine.win6 (N : ℕ) (g : Fin 5 → ℕ) (hg : ∀ t, g t < N) :
    (∃ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2, ∃ v < N, (∀ t ∈ S, g t ≤ v) ∧ (∃ t ∈ S, g t = v) ∧ (∀ t ∉ S, v ≤ g t) ∧ (∃ t ∉ S, g t = v)) ↔
      ¬Mine.S_oeis_a249851.GP (g 0) (g 1) (g 2) (g 3) (g 4) := by
  rw [A249851.GP_iff]
  constructor
  · rintro ⟨S, hS, v, -, h1, ⟨t1, ht1, e1⟩, h3, ⟨t2, ht2, e2⟩⟩ hall
    have hc2 := (Finset.mem_powersetCard.1 hS).2
    refine hall v ?_
    unfold Mine.S_oeis_a249851.PP6
    rw [← Mine.cardlt g v, ← Mine.cardle g v]
    constructor
    · have hsub : (Finset.univ.filter fun t : Fin 5 => g t < v) ⊆ S.erase t1 := by
        intro t ht
        have h' := (Finset.mem_filter.1 ht).2
        refine Finset.mem_erase.2 ⟨?_, ?_⟩
        · intro htt
          rw [htt] at h'
          omega
        · by_contra hns
          have := h3 t hns
          omega
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ht1, hc2] at hc
      omega
    · have hsub : insert t2 S ⊆ (Finset.univ.filter fun t : Fin 5 => g t ≤ v) := by
        intro t ht
        rcases Finset.mem_insert.1 ht with htt | hts
        · rw [htt]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1 t hts⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem ht2, hc2] at hc
      omega
  · intro hng
    obtain ⟨v, hv⟩ := not_forall_not.1 hng
    unfold Mine.S_oeis_a249851.PP6 at hv
    rw [← Mine.cardlt g v, ← Mine.cardle g v] at hv
    obtain ⟨hlt, hle⟩ := hv
    have hLF : (Finset.univ.filter fun t : Fin 5 => g t < v) ⊆
        (Finset.univ.filter fun t : Fin 5 => g t ≤ v) := by
      intro t ht
      have h' := (Finset.mem_filter.1 ht).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
    obtain ⟨S, hLS, hSF, hSc⟩ := Finset.exists_subsuperset_card_eq (n := 2) hLF (by omega) (by omega)
    have ex1 : ∃ t ∈ S, t ∉ (Finset.univ.filter fun t : Fin 5 => g t < v) := by
      by_contra hcon
      have hsub : S ⊆ (Finset.univ.filter fun t : Fin 5 => g t < v) := by
        intro t ht
        by_contra hnt
        exact hcon ⟨t, ht, hnt⟩
      have := Finset.card_le_card hsub
      omega
    have ex2 : ∃ t ∈ (Finset.univ.filter fun t : Fin 5 => g t ≤ v), t ∉ S := by
      by_contra hcon
      have hsub : (Finset.univ.filter fun t : Fin 5 => g t ≤ v) ⊆ S := by
        intro t ht
        by_contra hnt
        exact hcon ⟨t, ht, hnt⟩
      have := Finset.card_le_card hsub
      omega
    obtain ⟨t1, ht1S, ht1L⟩ := ex1
    obtain ⟨t2, ht2F, ht2S⟩ := ex2
    have e1 : g t1 = v := by
      have a := (Finset.mem_filter.1 (hSF ht1S)).2
      have b : ¬g t1 < v := fun h => ht1L (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      omega
    have e2 : g t2 = v := by
      have a := (Finset.mem_filter.1 ht2F).2
      have b : ¬g t2 < v := fun h => ht2S (hLS (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      omega
    have hvN : v < N := by
      have := hg t1
      omega
    refine ⟨S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hSc⟩, v, hvN,
      fun t ht => (Finset.mem_filter.1 (hSF ht)).2, ⟨t1, ht1S, e1⟩, fun t ht => ?_, ⟨t2, ht2S, e2⟩⟩
    by_contra hlt2
    exact ht (hLS (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩))

theorem Mine.get_lt {n : ℕ} (x : Fin 11 → Fin (n + 1)) (k : ℕ) : OMA.S_oeis_a249851.get x k < n + 1 := by
  unfold OMA.S_oeis_a249851.get
  split
  · exact (x _).isLt
  · omega

theorem Mine.goodQ {n : ℕ} (x : Fin 11 → Fin (n + 1)) :
    OMA.S_oeis_a249851.good x = true ↔ Mine.S_oeis_a249851.Q (fun i => (x i).val) := by
  unfold OMA.S_oeis_a249851.good
  rw [decide_eq_true_eq]
  have W : ∀ i : ℕ, (∃ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2, ∃ v < n + 1,
      (∀ t ∈ S, OMA.S_oeis_a249851.get x (i + t) ≤ v) ∧ (∃ t ∈ S, OMA.S_oeis_a249851.get x (i + t) = v) ∧
      (∀ t ∉ S, v ≤ OMA.S_oeis_a249851.get x (i + t)) ∧ (∃ t ∉ S, OMA.S_oeis_a249851.get x (i + t) = v)) ↔
      ¬Mine.S_oeis_a249851.GP (OMA.S_oeis_a249851.get x i) (OMA.S_oeis_a249851.get x (i + 1)) (OMA.S_oeis_a249851.get x (i + 2)) (OMA.S_oeis_a249851.get x (i + 3)) (OMA.S_oeis_a249851.get x (i + 4)) :=
    fun i => Mine.win6 (n + 1) (fun t => OMA.S_oeis_a249851.get x (i + t)) (fun t => Mine.get_lt x _)
  simp only [W, not_not]
  constructor
  · intro h
    exact ⟨h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num), h 4 (by norm_num), h 5 (by norm_num), h 6 (by norm_num)⟩
  · rintro ⟨q0, q1, q2, q3, q4, q5, q6⟩ i hi
    interval_cases i
    · exact q0
    · exact q1
    · exact q2
    · exact q3
    · exact q4
    · exact q5
    · exact q6

theorem Mine.aeq (n : ℕ) : OMA.S_oeis_a249851.a n = (Mine.S_oeis_a249851.a n : ℤ) := by
  unfold OMA.S_oeis_a249851.a Mine.S_oeis_a249851.a
  exact congrArg (fun s : Finset (Fin 11 → Fin (n + 1)) => (s.card : ℤ))
    (Finset.filter_congr (fun x _ => Mine.goodQ x))

theorem OMA.solution : type_of% @OMA.S_oeis_a249851.main := by
  have hm : Mine.S_oeis_a249851.MainProp := Mine.sol
  unfold Mine.S_oeis_a249851.MainProp at hm
  obtain ⟨-, hrec, hgf⟩ := hm
  have hmk : PowerSeries.map (Int.castRingHom ℚ)
      (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (Mine.S_oeis_a249851.a n : ℤ)) =
      PowerSeries.mk fun n => if n < 1 then 0 else (OMA.S_oeis_a249851.a n : ℚ) := by
    ext n
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    by_cases hn : n = 0
    · subst hn
      simp
    · rw [if_neg hn, if_neg (by omega), Mine.aeq n]
      simp
  have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hgf
  simp only [map_mul, map_pow, map_sub, map_add, map_one, map_zero, map_ofNat, PowerSeries.map_X, hmk] at h
  refine ⟨by linear_combination h, ?_⟩
  intro n hn
  rw [Mine.aeq n, Mine.aeq (n - 1), Mine.aeq (n - 2), Mine.aeq (n - 3), Mine.aeq (n - 4), Mine.aeq (n - 5), Mine.aeq (n - 6), Mine.aeq (n - 7), Mine.aeq (n - 8), Mine.aeq (n - 9), Mine.aeq (n - 10), Mine.aeq (n - 11), Mine.aeq (n - 12)]
  have h2 := hrec n (by omega)
  exact_mod_cast h2
