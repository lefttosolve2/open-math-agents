import OMAStatements.S_oeis_a249711
import Mathlib



namespace Mine.S_oeis_a249711

/-- `hit a b c d`: some two of the four values have maximum equal to the minimum of the other two. -/
def hit (a b c d : ℕ) : Bool :=
  decide (max a b = min c d) || decide (max a c = min b d) || decide (max a d = min b c) ||
    decide (max c d = min a b) || decide (max b d = min a c) || decide (max b c = min a d)

/-- `bad a b c d`: the window is forbidden (it is not a `hit`). -/
def bad (a b c d : ℕ) : Bool := !(hit a b c d)

/-- no window of four consecutive entries is forbidden -/
def Q (x : Fin 8 → ℕ) : Prop :=
  bad (x 0) (x 1) (x 2) (x 3) = false ∧ bad (x 1) (x 2) (x 3) (x 4) = false ∧ bad (x 2) (x 3) (x 4) (x 5) = false ∧ bad (x 3) (x 4) (x 5) (x 6) = false ∧ bad (x 4) (x 5) (x 6) (x 7) = false

instance : DecidablePred Q := fun x => by unfold Q; infer_instance

/-- `a n` = number of arrays `x : Fin 8 → Fin (n + 1)` in which every four consecutive
entries can be split into two pairs with the maximum of one pair equal to the minimum of the other. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 8 → Fin (n + 1))).filter fun x =>
    Q (fun i => (x i).val)).card

/-- The closed form and Colin Barker's conjectures for A249711: the closed form, the linear
recurrence for `n > 6`, and the g.f.
`x*(38 + 149*x + 32*x^2 - 24*x^3 + 6*x^4 - x^5) / (1 - x)^6`. -/
def MainProp : Prop :=
    (∀ n : ℕ, 40320 * (a n : ℤ) =
      0 * (n : ℤ) ^ 8 + 0 * (n : ℤ) ^ 7 + 0 * (n : ℤ) ^ 6 + 67200 * (n : ℤ) ^ 5 + 403200 * (n : ℤ) ^ 4 + 645120 * (n : ℤ) ^ 3 + 322560 * (n : ℤ) ^ 2 + 53760 * (n : ℤ) + 40320) ∧
    (∀ n : ℕ, 6 < n →
      (a n : ℤ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) - 15 * a (n - 4) + 6 * a (n - 5) - a (n - 6)) ∧
    (1 - PowerSeries.X) ^ 6 * PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) =
      PowerSeries.X * (38 + 149 * PowerSeries.X + 32 * PowerSeries.X ^ 2 - 24 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 4 - PowerSeries.X ^ 5)


end Mine.S_oeis_a249711


namespace A249711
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
def Q (x : Fin 8 → ℕ) : Prop := Mine.S_oeis_a249711.Q x

instance : DecidablePred Q := fun x => by unfold Q; infer_instance

/-- `P a b c d`: the maximum of `a, b` equals the minimum of `c, d` (written with `<` only). -/
def P (a b c d : ℕ) : Prop :=
  (¬c < a ∧ ¬d < a ∧ ¬c < b ∧ ¬d < b) ∧ (¬a < c ∨ ¬a < d ∨ ¬b < c ∨ ¬b < d)

theorem Pmax (a b c d : ℕ) : P a b c d ↔ max a b = min c d := by
  unfold P
  omega

open Mine.S_oeis_a249711 (bad hit)

theorem hitP (a b c d : ℕ) : hit a b c d = true ↔
    (((((P a b c d ∨ P a c b d) ∨ P a d b c) ∨ P c d a b) ∨ P b d a c) ∨ P b c a d) := by
  unfold hit
  simp only [Bool.or_eq_true, decide_eq_true_eq, Pmax]

theorem badP (a b c d : ℕ) : bad a b c d = true ↔
    ¬(((((P a b c d ∨ P a c b d) ∨ P a d b c) ∨ P c d a b) ∨ P b d a c) ∨ P b c a d) := by
  unfold bad
  rw [Bool.not_eq_true', ← Bool.not_eq_true, hitP]

theorem hQ (x y : Fin 8 → ℕ) (h : ∀ i j, x i < x j ↔ y i < y j) : Q x ↔ Q y := by
  unfold Q Mine.S_oeis_a249711.Q
  simp only [← Bool.not_eq_true, badP, P, h]

theorem char (n : ℕ) (x : Fin 8 → Fin (n + 1)) :
    (Mine.S_oeis_a249711.Q (fun i => (x i).val)) ↔
      Q (fun i => (x i).val) := Iff.rfl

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


/-- which lists of values are still allowed after the three elements `a b c` -/
def R : ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, [] => true
  | a, b, c, d :: t => !(bad a b c d) && R b c d t

/-- the test on a whole list -/
def B0 : List ℕ → Bool
  | a :: b :: c :: t => R a b c t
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

/-- a three-dimensional table built from a function -/
def mk3 (k : ℕ) (f : ℕ → ℕ → ℕ → ℕ) : List (List (List ℕ)) :=
  (List.range k).map fun a => (List.range k).map fun b => (List.range k).map fun c => f a b c

def look (T : List (List (List ℕ))) (a b c : ℕ) : ℕ := (((T.getD a []).getD b []).getD c 0)

theorem look_mk3 (k : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (a b c : ℕ) (ha : a < k) (hb : b < k) (hc : c < k) :
    look (mk3 k f) a b c = f a b c := by
  simp [look, mk3, List.getD_eq_getElem?_getD, ha, hb, hc]

/-- the table of counts -/
def tab (k : ℕ) : ℕ → List (List (List ℕ))
  | 0 => mk3 k fun _ _ _ => 1
  | m + 1 => mk3 k fun a b c => sumTo (fun d => cond (bad a b c d) 0 (look (tab k m) b c d)) k

theorem dp (k : ℕ) : ∀ (m a b c : ℕ), a < k → b < k → c < k →
    cntL m k (R a b c) = look (tab k m) a b c
  | 0, a, b, c, ha, hb, hc => by
    rw [show tab k 0 = mk3 k fun _ _ _ => 1 from rfl, look_mk3 k _ a b c ha hb hc]
    rfl
  | m + 1, a, b, c, ha, hb, hc => by
    rw [show tab k (m + 1) = mk3 k fun a b c =>
      sumTo (fun d => cond (bad a b c d) 0 (look (tab k m) b c d)) k from rfl,
      look_mk3 k _ a b c ha hb hc]
    show sumTo (fun d => cntL m k (fun t => R a b c (d :: t))) k = _
    refine sumTo_congr _ _ k (fun d hd => ?_)
    show cntL m k (fun t => !(bad a b c d) && R b c d t) = _
    cases bad a b c d
    · show cntL m k (fun t => R b c d t) = look (tab k m) b c d
      exact dp k m b c d hb hc hd
    · exact cntL_false m k

/-- the total read off the table -/
def tot (k m : ℕ) : ℕ :=
  sumTo (fun a => sumTo (fun b => sumTo (fun c => look (tab k m) a b c) k) k) k

theorem cnt_total (m k : ℕ) : cntL (m + 3) k B0 = tot k m := by
  show sumTo (fun a => sumTo (fun b => sumTo (fun c => cntL m k (fun t => R a b c t)) k) k) k = _
  exact sumTo_congr _ _ k (fun a ha => sumTo_congr _ _ k (fun b hb =>
    sumTo_congr _ _ k (fun c hc => dp k m a b c ha hb hc)))

theorem hQB (x : Fin 8 → ℕ) : Q x ↔ B0 (List.ofFn x) = true := by
  have e : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] := by
    rfl
  rw [e]
  simp [Q, Mine.S_oeis_a249711.Q, B0, R]

theorem linkQ (k : ℕ) :
    (univ.filter fun x : Fin 8 → Fin k => Q (fun i => (x i).val)).card = cntL 8 k B0 := by
  rw [← linkL]
  exact congrArg Finset.card (Finset.filter_congr fun x _ => hQB _)

theorem cnt_totalQ (k : ℕ) :
    cntL 8 k B0 = tot k 5 :=
  cnt_total 5 k

theorem A0 : tot 0 5 = 0 := by decide +kernel
theorem A1 : tot 1 5 = 1 := by decide +kernel
theorem A2 : tot 2 5 = 38 := by decide +kernel
theorem A3 : tot 3 5 = 377 := by decide +kernel
theorem A4 : tot 4 5 = 1724 := by decide +kernel
theorem A5 : tot 5 5 = 5425 := by decide +kernel
theorem A6 : tot 6 5 = 13666 := by decide +kernel
theorem A7 : tot 7 5 = 29673 := by decide +kernel
theorem A8 : tot 8 5 = 57912 := by decide +kernel

theorem cg0 (f : ℕ → ℕ) (hf : ∀ N, cntL 8 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 0 = 0 := by
  have h := hf 0
  rw [cnt_totalQ 0, A0] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, show Nat.choose 0 0 = 1 from by decide] at h
  omega

theorem c0 : cnt 8 Q 0 = 0 :=
  cg0 (cnt 8 Q) (fun N => (linkQ N).symm.trans (pattern_count 8 N Q hQ))

theorem cg1 (f : ℕ → ℕ) (hf : ∀ N, cntL 8 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 1 = 1 := by
  have h := hf 1
  rw [cnt_totalQ 1, A1] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, show Nat.choose 1 0 = 1 from by decide, show Nat.choose 1 1 = 1 from by decide] at h
  omega

theorem c1 : cnt 8 Q 1 = 1 :=
  cg1 (cnt 8 Q) (fun N => (linkQ N).symm.trans (pattern_count 8 N Q hQ))

theorem cg2 (f : ℕ → ℕ) (hf : ∀ N, cntL 8 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 2 = 36 := by
  have h := hf 2
  rw [cnt_totalQ 2, A2] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, show Nat.choose 2 0 = 1 from by decide, show Nat.choose 2 1 = 2 from by decide, show Nat.choose 2 2 = 1 from by decide] at h
  omega

theorem c2 : cnt 8 Q 2 = 36 :=
  cg2 (cnt 8 Q) (fun N => (linkQ N).symm.trans (pattern_count 8 N Q hQ))

theorem cg3 (f : ℕ → ℕ) (hf : ∀ N, cntL 8 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 3 = 266 := by
  have h := hf 3
  rw [cnt_totalQ 3, A3] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, show Nat.choose 3 0 = 1 from by decide, show Nat.choose 3 1 = 3 from by decide, show Nat.choose 3 2 = 3 from by decide, show Nat.choose 3 3 = 1 from by decide] at h
  omega

theorem c3 : cnt 8 Q 3 = 266 :=
  cg3 (cnt 8 Q) (fun N => (linkQ N).symm.trans (pattern_count 8 N Q hQ))

theorem cg4 (f : ℕ → ℕ) (hf : ∀ N, cntL 8 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 4 = 440 := by
  have h := hf 4
  rw [cnt_totalQ 4, A4] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, show Nat.choose 4 0 = 1 from by decide, show Nat.choose 4 1 = 4 from by decide, show Nat.choose 4 2 = 6 from by decide, show Nat.choose 4 3 = 4 from by decide, show Nat.choose 4 4 = 1 from by decide] at h
  omega

theorem c4 : cnt 8 Q 4 = 440 :=
  cg4 (cnt 8 Q) (fun N => (linkQ N).symm.trans (pattern_count 8 N Q hQ))

theorem cg5 (f : ℕ → ℕ) (hf : ∀ N, cntL 8 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 5 = 200 := by
  have h := hf 5
  rw [cnt_totalQ 5, A5] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, cg4 f hf, show Nat.choose 5 0 = 1 from by decide, show Nat.choose 5 1 = 5 from by decide, show Nat.choose 5 2 = 10 from by decide, show Nat.choose 5 3 = 10 from by decide, show Nat.choose 5 4 = 5 from by decide, show Nat.choose 5 5 = 1 from by decide] at h
  omega

theorem c5 : cnt 8 Q 5 = 200 :=
  cg5 (cnt 8 Q) (fun N => (linkQ N).symm.trans (pattern_count 8 N Q hQ))

theorem cg6 (f : ℕ → ℕ) (hf : ∀ N, cntL 8 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 6 = 0 := by
  have h := hf 6
  rw [cnt_totalQ 6, A6] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, cg4 f hf, cg5 f hf, show Nat.choose 6 0 = 1 from by decide, show Nat.choose 6 1 = 6 from by decide, show Nat.choose 6 2 = 15 from by decide, show Nat.choose 6 3 = 20 from by decide, show Nat.choose 6 4 = 15 from by decide, show Nat.choose 6 5 = 6 from by decide, show Nat.choose 6 6 = 1 from by decide] at h
  omega

theorem c6 : cnt 8 Q 6 = 0 :=
  cg6 (cnt 8 Q) (fun N => (linkQ N).symm.trans (pattern_count 8 N Q hQ))

theorem cg7 (f : ℕ → ℕ) (hf : ∀ N, cntL 8 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 7 = 0 := by
  have h := hf 7
  rw [cnt_totalQ 7, A7] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, cg4 f hf, cg5 f hf, cg6 f hf, show Nat.choose 7 0 = 1 from by decide, show Nat.choose 7 1 = 7 from by decide, show Nat.choose 7 2 = 21 from by decide, show Nat.choose 7 3 = 35 from by decide, show Nat.choose 7 4 = 35 from by decide, show Nat.choose 7 5 = 21 from by decide, show Nat.choose 7 6 = 7 from by decide, show Nat.choose 7 7 = 1 from by decide] at h
  omega

theorem c7 : cnt 8 Q 7 = 0 :=
  cg7 (cnt 8 Q) (fun N => (linkQ N).symm.trans (pattern_count 8 N Q hQ))

theorem cg8 (f : ℕ → ℕ) (hf : ∀ N, cntL 8 N B0 = ∑ j ∈ range (N + 1), N.choose j * f j) : f 8 = 0 := by
  have h := hf 8
  rw [cnt_totalQ 8, A8] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cg0 f hf, cg1 f hf, cg2 f hf, cg3 f hf, cg4 f hf, cg5 f hf, cg6 f hf, cg7 f hf, show Nat.choose 8 0 = 1 from by decide, show Nat.choose 8 1 = 8 from by decide, show Nat.choose 8 2 = 28 from by decide, show Nat.choose 8 3 = 56 from by decide, show Nat.choose 8 4 = 70 from by decide, show Nat.choose 8 5 = 56 from by decide, show Nat.choose 8 6 = 28 from by decide, show Nat.choose 8 7 = 8 from by decide, show Nat.choose 8 8 = 1 from by decide] at h
  omega

theorem c8 : cnt 8 Q 8 = 0 :=
  cg8 (cnt 8 Q) (fun N => (linkQ N).symm.trans (pattern_count 8 N Q hQ))

theorem a_sum (n : ℕ) : Mine.S_oeis_a249711.a n =
    (n + 1).choose 1 * 1 + (n + 1).choose 2 * 36 + (n + 1).choose 3 * 266 + (n + 1).choose 4 * 440 + (n + 1).choose 5 * 200 + (n + 1).choose 6 * 0 + (n + 1).choose 7 * 0 + (n + 1).choose 8 * 0 := by
  have h : Mine.S_oeis_a249711.a n =
      (univ.filter fun x : Fin 8 → Fin (n + 1) => Q (fun i => (x i).val)).card := by
    unfold Mine.S_oeis_a249711.a
    exact congrArg Finset.card (Finset.filter_congr (fun x _ => char n x))
  rw [h, pattern_count 8 (n + 1) Q hQ]
  have e1 : ∑ k ∈ range (n + 1 + 1), (n + 1).choose k * cnt 8 Q k =
      ∑ k ∈ range (n + 11), (n + 1).choose k * cnt 8 Q k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => ?_)
    have hk' : n + 1 < k := by
      have := mt Finset.mem_range.2 hk
      omega
    rw [Nat.choose_eq_zero_of_lt hk', Nat.zero_mul]
  have e2 : ∑ k ∈ range 9, (n + 1).choose k * cnt 8 Q k =
      ∑ k ∈ range (n + 11), (n + 1).choose k * cnt 8 Q k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => ?_)
    have hk' : 8 < k := by
      have := mt Finset.mem_range.2 hk
      omega
    rw [cnt_zero 8 Q k hk', Nat.mul_zero]
  rw [e1, ← e2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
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

theorem hF (n : ℕ) : 40320 * (Mine.S_oeis_a249711.a n : ℤ) =
    40320 * (((n : ℤ) + 1)) + 725760 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1)) + 1787520 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2)) + 739200 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3)) + 67200 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4)) + 0 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5)) + 0 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6)) + 0 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) * (((n : ℤ) + 1) - 7)) := by
  have ha : (Mine.S_oeis_a249711.a n : ℤ) =
      ((n + 1).choose 1 : ℤ) * 1 + ((n + 1).choose 2 : ℤ) * 36 + ((n + 1).choose 3 : ℤ) * 266 + ((n + 1).choose 4 : ℤ) * 440 + ((n + 1).choose 5 : ℤ) * 200 + ((n + 1).choose 6 : ℤ) * 0 + ((n + 1).choose 7 : ℤ) * 0 + ((n + 1).choose 8 : ℤ) * 0 := by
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
  linear_combination 40320 * ha + 40320 * h1 + 725760 * h2 + 1787520 * h3 + 739200 * h4 + 67200 * h5 + 0 * h6 + 0 * h7 + 0 * h8

theorem a_val (n : ℕ) (v : ℤ)
    (h : 40320 * (((n : ℤ) + 1)) + 725760 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1)) + 1787520 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2)) + 739200 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3)) + 67200 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4)) + 0 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5)) + 0 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6)) + 0 * (((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) * (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) - 4) * (((n : ℤ) + 1) - 5) * (((n : ℤ) + 1) - 6) * (((n : ℤ) + 1) - 7)) = 40320 * v) :
    (Mine.S_oeis_a249711.a n : ℤ) = v := by
  have := hF n
  linarith

/-- the coefficients of the entry's generating function (offset 1) -/
def b (n : ℕ) : ℤ := if n = 0 then (0 : ℤ) else (Mine.S_oeis_a249711.a n : ℤ)

end A249711

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem Mine.sol : Mine.S_oeis_a249711.MainProp := by
  unfold Mine.S_oeis_a249711.MainProp
  have hrec : ∀ n : ℕ, 6 < n →
      (Mine.S_oeis_a249711.a n : ℤ) = 6 * Mine.S_oeis_a249711.a (n - 1) - 15 * Mine.S_oeis_a249711.a (n - 2) + 20 * Mine.S_oeis_a249711.a (n - 3) - 15 * Mine.S_oeis_a249711.a (n - 4) + 6 * Mine.S_oeis_a249711.a (n - 5) - Mine.S_oeis_a249711.a (n - 6) := by
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 7 := ⟨n - 7, by omega⟩
    have e1 : j + 7 - 1 = j + 6 := by omega
    have e2 : j + 7 - 2 = j + 5 := by omega
    have e3 : j + 7 - 3 = j + 4 := by omega
    have e4 : j + 7 - 4 = j + 3 := by omega
    have e5 : j + 7 - 5 = j + 2 := by omega
    have e6 : j + 7 - 6 = j + 1 := by omega
    rw [e1, e2, e3, e4, e5, e6]
    have g0 := A249711.hF (j + 7)
    have g1 := A249711.hF (j + 6)
    have g2 := A249711.hF (j + 5)
    have g3 := A249711.hF (j + 4)
    have g4 := A249711.hF (j + 3)
    have g5 := A249711.hF (j + 2)
    have g6 := A249711.hF (j + 1)
    push_cast at g0 g1 g2 g3 g4 g5 g6
    have keyF : 40320 * (Mine.S_oeis_a249711.a (j + 7) : ℤ) =
        40320 * (6 * (Mine.S_oeis_a249711.a (j + 6) : ℤ) - 15 * (Mine.S_oeis_a249711.a (j + 5) : ℤ) + 20 * (Mine.S_oeis_a249711.a (j + 4) : ℤ) - 15 * (Mine.S_oeis_a249711.a (j + 3) : ℤ) + 6 * (Mine.S_oeis_a249711.a (j + 2) : ℤ) - (Mine.S_oeis_a249711.a (j + 1) : ℤ)) := by
      linear_combination g0 - 6 * g1 + 15 * g2 - 20 * g3 + 15 * g4 - 6 * g5 + g6
    linarith
  have hcf : ∀ n : ℕ, 40320 * (Mine.S_oeis_a249711.a n : ℤ) =
      0 * (n : ℤ) ^ 8 + 0 * (n : ℤ) ^ 7 + 0 * (n : ℤ) ^ 6 + 67200 * (n : ℤ) ^ 5 + 403200 * (n : ℤ) ^ 4 + 645120 * (n : ℤ) ^ 3 + 322560 * (n : ℤ) ^ 2 + 53760 * (n : ℤ) + 40320 := by
    intro n
    linear_combination A249711.hF n
  refine ⟨hcf, hrec, ?_⟩
  have v1 : (Mine.S_oeis_a249711.a 1 : ℤ) = 38 := A249711.a_val 1 38 (by norm_num)
  have v2 : (Mine.S_oeis_a249711.a 2 : ℤ) = 377 := A249711.a_val 2 377 (by norm_num)
  have v3 : (Mine.S_oeis_a249711.a 3 : ℤ) = 1724 := A249711.a_val 3 1724 (by norm_num)
  have v4 : (Mine.S_oeis_a249711.a 4 : ℤ) = 5425 := A249711.a_val 4 5425 (by norm_num)
  have v5 : (Mine.S_oeis_a249711.a 5 : ℤ) = 13666 := A249711.a_val 5 13666 (by norm_num)
  have v6 : (Mine.S_oeis_a249711.a 6 : ℤ) = 29673 := A249711.a_val 6 29673 (by norm_num)
  have hb : ∀ m : ℕ, 0 < m → A249711.b m = (Mine.S_oeis_a249711.a m : ℤ) :=
    fun m hm => if_neg (by omega)
  have keyG : ∀ f : ℕ → ℤ, f 0 = 0 → f 1 = 38 → f 2 = 377 → f 3 = 1724 → f 4 = 5425 → f 5 = 13666 → f 6 = 29673 →
      (∀ n : ℕ, 6 < n → f n = 6 * f (n - 1) - 15 * f (n - 2) + 20 * f (n - 3) - 15 * f (n - 4) + 6 * f (n - 5) - f (n - 6)) →
      ∀ n : ℕ, f n
      - 6 * (if 1 ≤ n then f (n - 1) else 0)
      + 15 * (if 2 ≤ n then f (n - 2) else 0)
      - 20 * (if 3 ≤ n then f (n - 3) else 0)
      + 15 * (if 4 ≤ n then f (n - 4) else 0)
      - 6 * (if 5 ≤ n then f (n - 5) else 0)
      + (if 6 ≤ n then f (n - 6) else 0)
      = 38 * (if n = 1 then 1 else 0) + 149 * (if n = 2 then 1 else 0) + 32 * (if n = 3 then 1 else 0) - 24 * (if n = 4 then 1 else 0) + 6 * (if n = 5 then 1 else 0) - (if n = 6 then 1 else 0) := by
    intro f w0 w1 w2 w3 w4 w5 w6 hr n
    by_cases hn : n < 7
    · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
      · rewrite [if_neg (show ¬ (1 : ℕ) ≤ 0 by decide), if_neg (show ¬ (2 : ℕ) ≤ 0 by decide), if_neg (show ¬ (3 : ℕ) ≤ 0 by decide), if_neg (show ¬ (4 : ℕ) ≤ 0 by decide), if_neg (show ¬ (5 : ℕ) ≤ 0 by decide), if_neg (show ¬ (6 : ℕ) ≤ 0 by decide), if_neg (show ¬ (0 : ℕ) = 1 by decide), if_neg (show ¬ (0 : ℕ) = 2 by decide), if_neg (show ¬ (0 : ℕ) = 3 by decide), if_neg (show ¬ (0 : ℕ) = 4 by decide), if_neg (show ¬ (0 : ℕ) = 5 by decide), if_neg (show ¬ (0 : ℕ) = 6 by decide), w0]
        norm_num
      · rewrite [if_pos (show (1 : ℕ) ≤ 1 by decide), if_neg (show ¬ (2 : ℕ) ≤ 1 by decide), if_neg (show ¬ (3 : ℕ) ≤ 1 by decide), if_neg (show ¬ (4 : ℕ) ≤ 1 by decide), if_neg (show ¬ (5 : ℕ) ≤ 1 by decide), if_neg (show ¬ (6 : ℕ) ≤ 1 by decide), if_pos (show (1 : ℕ) = 1 from rfl), if_neg (show ¬ (1 : ℕ) = 2 by decide), if_neg (show ¬ (1 : ℕ) = 3 by decide), if_neg (show ¬ (1 : ℕ) = 4 by decide), if_neg (show ¬ (1 : ℕ) = 5 by decide), if_neg (show ¬ (1 : ℕ) = 6 by decide), show (1 : ℕ) - 1 = 0 from rfl, w1, w0]
        norm_num
      · rewrite [if_pos (show (1 : ℕ) ≤ 2 by decide), if_pos (show (2 : ℕ) ≤ 2 by decide), if_neg (show ¬ (3 : ℕ) ≤ 2 by decide), if_neg (show ¬ (4 : ℕ) ≤ 2 by decide), if_neg (show ¬ (5 : ℕ) ≤ 2 by decide), if_neg (show ¬ (6 : ℕ) ≤ 2 by decide), if_neg (show ¬ (2 : ℕ) = 1 by decide), if_pos (show (2 : ℕ) = 2 from rfl), if_neg (show ¬ (2 : ℕ) = 3 by decide), if_neg (show ¬ (2 : ℕ) = 4 by decide), if_neg (show ¬ (2 : ℕ) = 5 by decide), if_neg (show ¬ (2 : ℕ) = 6 by decide), show (2 : ℕ) - 1 = 1 from rfl, show (2 : ℕ) - 2 = 0 from rfl, w2, w1, w0]
        norm_num
      · rewrite [if_pos (show (1 : ℕ) ≤ 3 by decide), if_pos (show (2 : ℕ) ≤ 3 by decide), if_pos (show (3 : ℕ) ≤ 3 by decide), if_neg (show ¬ (4 : ℕ) ≤ 3 by decide), if_neg (show ¬ (5 : ℕ) ≤ 3 by decide), if_neg (show ¬ (6 : ℕ) ≤ 3 by decide), if_neg (show ¬ (3 : ℕ) = 1 by decide), if_neg (show ¬ (3 : ℕ) = 2 by decide), if_pos (show (3 : ℕ) = 3 from rfl), if_neg (show ¬ (3 : ℕ) = 4 by decide), if_neg (show ¬ (3 : ℕ) = 5 by decide), if_neg (show ¬ (3 : ℕ) = 6 by decide), show (3 : ℕ) - 1 = 2 from rfl, show (3 : ℕ) - 2 = 1 from rfl, show (3 : ℕ) - 3 = 0 from rfl, w3, w2, w1, w0]
        norm_num
      · rewrite [if_pos (show (1 : ℕ) ≤ 4 by decide), if_pos (show (2 : ℕ) ≤ 4 by decide), if_pos (show (3 : ℕ) ≤ 4 by decide), if_pos (show (4 : ℕ) ≤ 4 by decide), if_neg (show ¬ (5 : ℕ) ≤ 4 by decide), if_neg (show ¬ (6 : ℕ) ≤ 4 by decide), if_neg (show ¬ (4 : ℕ) = 1 by decide), if_neg (show ¬ (4 : ℕ) = 2 by decide), if_neg (show ¬ (4 : ℕ) = 3 by decide), if_pos (show (4 : ℕ) = 4 from rfl), if_neg (show ¬ (4 : ℕ) = 5 by decide), if_neg (show ¬ (4 : ℕ) = 6 by decide), show (4 : ℕ) - 1 = 3 from rfl, show (4 : ℕ) - 2 = 2 from rfl, show (4 : ℕ) - 3 = 1 from rfl, show (4 : ℕ) - 4 = 0 from rfl, w4, w3, w2, w1, w0]
        norm_num
      · rewrite [if_pos (show (1 : ℕ) ≤ 5 by decide), if_pos (show (2 : ℕ) ≤ 5 by decide), if_pos (show (3 : ℕ) ≤ 5 by decide), if_pos (show (4 : ℕ) ≤ 5 by decide), if_pos (show (5 : ℕ) ≤ 5 by decide), if_neg (show ¬ (6 : ℕ) ≤ 5 by decide), if_neg (show ¬ (5 : ℕ) = 1 by decide), if_neg (show ¬ (5 : ℕ) = 2 by decide), if_neg (show ¬ (5 : ℕ) = 3 by decide), if_neg (show ¬ (5 : ℕ) = 4 by decide), if_pos (show (5 : ℕ) = 5 from rfl), if_neg (show ¬ (5 : ℕ) = 6 by decide), show (5 : ℕ) - 1 = 4 from rfl, show (5 : ℕ) - 2 = 3 from rfl, show (5 : ℕ) - 3 = 2 from rfl, show (5 : ℕ) - 4 = 1 from rfl, show (5 : ℕ) - 5 = 0 from rfl, w5, w4, w3, w2, w1, w0]
        norm_num
      · rewrite [if_pos (show (1 : ℕ) ≤ 6 by decide), if_pos (show (2 : ℕ) ≤ 6 by decide), if_pos (show (3 : ℕ) ≤ 6 by decide), if_pos (show (4 : ℕ) ≤ 6 by decide), if_pos (show (5 : ℕ) ≤ 6 by decide), if_pos (show (6 : ℕ) ≤ 6 by decide), if_neg (show ¬ (6 : ℕ) = 1 by decide), if_neg (show ¬ (6 : ℕ) = 2 by decide), if_neg (show ¬ (6 : ℕ) = 3 by decide), if_neg (show ¬ (6 : ℕ) = 4 by decide), if_neg (show ¬ (6 : ℕ) = 5 by decide), if_pos (show (6 : ℕ) = 6 from rfl), show (6 : ℕ) - 1 = 5 from rfl, show (6 : ℕ) - 2 = 4 from rfl, show (6 : ℕ) - 3 = 3 from rfl, show (6 : ℕ) - 4 = 2 from rfl, show (6 : ℕ) - 5 = 1 from rfl, show (6 : ℕ) - 6 = 0 from rfl, w6, w5, w4, w3, w2, w1, w0]
        norm_num
    · have h := hr n (by omega)
      rewrite [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega), if_pos (show 5 ≤ n by omega), if_pos (show 6 ≤ n by omega), if_neg (show ¬ n = 1 by omega), if_neg (show ¬ n = 2 by omega), if_neg (show ¬ n = 3 by omega), if_neg (show ¬ n = 4 by omega), if_neg (show ¬ n = 5 by omega), if_neg (show ¬ n = 6 by omega)]
      linear_combination h
  have hrb : ∀ n : ℕ, 6 < n → A249711.b n = 6 * A249711.b (n - 1) - 15 * A249711.b (n - 2) + 20 * A249711.b (n - 3) - 15 * A249711.b (n - 4) + 6 * A249711.b (n - 5) - A249711.b (n - 6) := by
    intro n hn
    have h := hrec n hn
    have e0 := hb n (by omega)
    have e1 := hb (n - 1) (by omega)
    have e2 := hb (n - 2) (by omega)
    have e3 := hb (n - 3) (by omega)
    have e4 := hb (n - 4) (by omega)
    have e5 := hb (n - 5) (by omega)
    have e6 := hb (n - 6) (by omega)
    linear_combination h + e0 - 6 * e1 + 15 * e2 - 20 * e3 + 15 * e4 - 6 * e5 + e6
  have key : ∀ n : ℕ, A249711.b n
      - 6 * (if 1 ≤ n then A249711.b (n - 1) else 0)
      + 15 * (if 2 ≤ n then A249711.b (n - 2) else 0)
      - 20 * (if 3 ≤ n then A249711.b (n - 3) else 0)
      + 15 * (if 4 ≤ n then A249711.b (n - 4) else 0)
      - 6 * (if 5 ≤ n then A249711.b (n - 5) else 0)
      + (if 6 ≤ n then A249711.b (n - 6) else 0)
      = 38 * (if n = 1 then 1 else 0) + 149 * (if n = 2 then 1 else 0) + 32 * (if n = 3 then 1 else 0) - 24 * (if n = 4 then 1 else 0) + 6 * (if n = 5 then 1 else 0) - (if n = 6 then 1 else 0) :=
    keyG A249711.b (if_pos rfl) ((hb 1 (by decide)).trans v1) ((hb 2 (by decide)).trans v2) ((hb 3 (by decide)).trans v3) ((hb 4 (by decide)).trans v4) ((hb 5 (by decide)).trans v5) ((hb 6 (by decide)).trans v6) hrb
  have k6 : (PowerSeries.C (6 : ℤ)) = 6 := map_ofNat _ 6
  have k15 : (PowerSeries.C (15 : ℤ)) = 15 := map_ofNat _ 15
  have k20 : (PowerSeries.C (20 : ℤ)) = 20 := map_ofNat _ 20
  have k24 : (PowerSeries.C (24 : ℤ)) = 24 := map_ofNat _ 24
  have k32 : (PowerSeries.C (32 : ℤ)) = 32 := map_ofNat _ 32
  have k38 : (PowerSeries.C (38 : ℤ)) = 38 := map_ofNat _ 38
  have k149 : (PowerSeries.C (149 : ℤ)) = 149 := map_ofNat _ 149
  show (1 - PowerSeries.X) ^ 6 * PowerSeries.mk A249711.b =
      PowerSeries.X * (38 + 149 * PowerSeries.X + 32 * PowerSeries.X ^ 2 - 24 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 4 - PowerSeries.X ^ 5)
  have el : (1 - PowerSeries.X) ^ 6 * PowerSeries.mk A249711.b
      = PowerSeries.mk A249711.b
        - PowerSeries.C (6 : ℤ) * (PowerSeries.mk A249711.b * PowerSeries.X ^ 1)
        + PowerSeries.C (15 : ℤ) * (PowerSeries.mk A249711.b * PowerSeries.X ^ 2)
        - PowerSeries.C (20 : ℤ) * (PowerSeries.mk A249711.b * PowerSeries.X ^ 3)
        + PowerSeries.C (15 : ℤ) * (PowerSeries.mk A249711.b * PowerSeries.X ^ 4)
        - PowerSeries.C (6 : ℤ) * (PowerSeries.mk A249711.b * PowerSeries.X ^ 5)
        + PowerSeries.mk A249711.b * PowerSeries.X ^ 6 := by
    rw [k6, k15, k20]
    ring
  have er : (PowerSeries.X : PowerSeries ℤ) * (38 + 149 * PowerSeries.X + 32 * PowerSeries.X ^ 2 - 24 * PowerSeries.X ^ 3 + 6 * PowerSeries.X ^ 4 - PowerSeries.X ^ 5)
      = PowerSeries.C (38 : ℤ) * PowerSeries.X ^ 1 + PowerSeries.C (149 : ℤ) * PowerSeries.X ^ 2 + PowerSeries.C (32 : ℤ) * PowerSeries.X ^ 3 - PowerSeries.C (24 : ℤ) * PowerSeries.X ^ 4 + PowerSeries.C (6 : ℤ) * PowerSeries.X ^ 5 - PowerSeries.X ^ 6 := by
    rw [k6, k24, k32, k38, k149]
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


theorem Mine.badM (a b c d : ℕ) : Mine.S_oeis_a249711.hit a b c d = true ↔
    (max a b = min c d ∨ max a c = min b d ∨ max a d = min b c ∨
      max c d = min a b ∨ max b d = min a c ∨ max b c = min a d) := by
  unfold Mine.S_oeis_a249711.hit
  simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc]

theorem Mine.winS (N : ℕ) (g : Fin 4 → ℕ) (hg : ∀ t, g t < N) (S : Finset (Fin 4)) (p q r s : Fin 4)
    (hm : ∀ t, t ∈ S ↔ (t = p ∨ t = q)) (hc : ∀ t, t ∉ S ↔ (t = r ∨ t = s)) :
    (∃ v < N, (∀ t ∈ S, g t ≤ v) ∧ (∃ t ∈ S, g t = v) ∧ (∀ t ∉ S, v ≤ g t) ∧ (∃ t ∉ S, g t = v)) ↔
      max (g p) (g q) = min (g r) (g s) := by
  constructor
  · rintro ⟨v, -, h1, ⟨t1, ht1, e1⟩, h3, ⟨t2, ht2, e2⟩⟩
    have a1 := h1 p ((hm p).2 (Or.inl rfl))
    have a2 := h1 q ((hm q).2 (Or.inr rfl))
    have a3 := h3 r ((hc r).2 (Or.inl rfl))
    have a4 := h3 s ((hc s).2 (Or.inr rfl))
    rcases (hm t1).1 ht1 with u1 | u1 <;> rcases (hc t2).1 ht2 with u2 | u2 <;>
      rw [u1] at e1 <;> rw [u2] at e2 <;> omega
  · intro h
    have b1 := hg p
    have b2 := hg q
    refine ⟨max (g p) (g q), by omega, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rcases (hm t).1 ht with u | u <;> rw [u] <;> omega
    · rcases le_total (g p) (g q) with h' | h'
      · exact ⟨q, (hm q).2 (Or.inr rfl), by omega⟩
      · exact ⟨p, (hm p).2 (Or.inl rfl), by omega⟩
    · intro t ht
      rcases (hc t).1 ht with u | u <;> rw [u] <;> omega
    · rcases le_total (g r) (g s) with h' | h'
      · exact ⟨r, (hc r).2 (Or.inl rfl), by omega⟩
      · exact ⟨s, (hc s).2 (Or.inr rfl), by omega⟩

theorem Mine.six : ∀ S : Finset (Fin 4), S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 →
    S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 3} ∨ S = {2, 3} ∨ S = {1, 3} ∨ S = {1, 2} := by
  decide

theorem Mine.win (N : ℕ) (g : Fin 4 → ℕ) (hg : ∀ t, g t < N) :
    (∃ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, ∃ v < N, (∀ t ∈ S, g t ≤ v) ∧ (∃ t ∈ S, g t = v) ∧ (∀ t ∉ S, v ≤ g t) ∧ (∃ t ∉ S, g t = v)) ↔
      Mine.S_oeis_a249711.hit (g 0) (g 1) (g 2) (g 3) = true := by
  rw [Mine.badM]
  constructor
  · rintro ⟨S, hS, hex⟩
    rcases Mine.six S hS with rfl | rfl | rfl | rfl | rfl | rfl
    · have h := (Mine.winS N g hg _ 0 1 2 3 (by decide) (by decide)).1 hex
      exact Or.inl h
    · have h := (Mine.winS N g hg _ 0 2 1 3 (by decide) (by decide)).1 hex
      exact Or.inr (Or.inl h)
    · have h := (Mine.winS N g hg _ 0 3 1 2 (by decide) (by decide)).1 hex
      exact Or.inr (Or.inr (Or.inl h))
    · have h := (Mine.winS N g hg _ 2 3 0 1 (by decide) (by decide)).1 hex
      exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · have h := (Mine.winS N g hg _ 1 3 0 2 (by decide) (by decide)).1 hex
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · have h := (Mine.winS N g hg _ 1 2 0 3 (by decide) (by decide)).1 hex
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h)))))
  · rintro (h | h | h | h | h | h)
    · exact ⟨{0, 1}, by decide, (Mine.winS N g hg _ 0 1 2 3 (by decide) (by decide)).2 h⟩
    · exact ⟨{0, 2}, by decide, (Mine.winS N g hg _ 0 2 1 3 (by decide) (by decide)).2 h⟩
    · exact ⟨{0, 3}, by decide, (Mine.winS N g hg _ 0 3 1 2 (by decide) (by decide)).2 h⟩
    · exact ⟨{2, 3}, by decide, (Mine.winS N g hg _ 2 3 0 1 (by decide) (by decide)).2 h⟩
    · exact ⟨{1, 3}, by decide, (Mine.winS N g hg _ 1 3 0 2 (by decide) (by decide)).2 h⟩
    · exact ⟨{1, 2}, by decide, (Mine.winS N g hg _ 1 2 0 3 (by decide) (by decide)).2 h⟩

theorem Mine.get_lt {n : ℕ} (x : Fin 8 → Fin (n + 1)) (k : ℕ) : OMA.S_oeis_a249711.get x k < n + 1 := by
  unfold OMA.S_oeis_a249711.get
  split
  · exact (x _).isLt
  · omega

theorem Mine.bh (a b c d : ℕ) : Mine.S_oeis_a249711.bad a b c d = false ↔ Mine.S_oeis_a249711.hit a b c d = true := by
  unfold Mine.S_oeis_a249711.bad
  cases Mine.S_oeis_a249711.hit a b c d <;> simp

theorem Mine.goodQ {n : ℕ} (x : Fin 8 → Fin (n + 1)) :
    OMA.S_oeis_a249711.good x = true ↔ Mine.S_oeis_a249711.Q (fun i => (x i).val) := by
  unfold OMA.S_oeis_a249711.good
  rw [decide_eq_true_eq]
  have W : ∀ i : ℕ, (∃ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, ∃ v < n + 1,
      (∀ t ∈ S, OMA.S_oeis_a249711.get x (i + t) ≤ v) ∧ (∃ t ∈ S, OMA.S_oeis_a249711.get x (i + t) = v) ∧
      (∀ t ∉ S, v ≤ OMA.S_oeis_a249711.get x (i + t)) ∧ (∃ t ∉ S, OMA.S_oeis_a249711.get x (i + t) = v)) ↔
      Mine.S_oeis_a249711.hit (OMA.S_oeis_a249711.get x i) (OMA.S_oeis_a249711.get x (i + 1)) (OMA.S_oeis_a249711.get x (i + 2)) (OMA.S_oeis_a249711.get x (i + 3)) = true :=
    fun i => Mine.win (n + 1) (fun t => OMA.S_oeis_a249711.get x (i + t)) (fun t => Mine.get_lt x _)
  simp only [W]
  constructor
  · intro h
    exact ⟨(Mine.bh _ _ _ _).2 (h 0 (by norm_num)), (Mine.bh _ _ _ _).2 (h 1 (by norm_num)), (Mine.bh _ _ _ _).2 (h 2 (by norm_num)), (Mine.bh _ _ _ _).2 (h 3 (by norm_num)), (Mine.bh _ _ _ _).2 (h 4 (by norm_num))⟩
  · rintro ⟨q0, q1, q2, q3, q4⟩ i hi
    interval_cases i
    · exact (Mine.bh _ _ _ _).1 q0
    · exact (Mine.bh _ _ _ _).1 q1
    · exact (Mine.bh _ _ _ _).1 q2
    · exact (Mine.bh _ _ _ _).1 q3
    · exact (Mine.bh _ _ _ _).1 q4

theorem Mine.aeq (n : ℕ) : OMA.S_oeis_a249711.a n = (Mine.S_oeis_a249711.a n : ℤ) := by
  unfold OMA.S_oeis_a249711.a Mine.S_oeis_a249711.a
  exact congrArg (fun s : Finset (Fin 8 → Fin (n + 1)) => (s.card : ℤ))
    (Finset.filter_congr (fun x _ => Mine.goodQ x))

theorem OMA.solution : type_of% @OMA.S_oeis_a249711.main := by
  have hm : Mine.S_oeis_a249711.MainProp := Mine.sol
  unfold Mine.S_oeis_a249711.MainProp at hm
  obtain ⟨-, hrec, hgf⟩ := hm
  have hmk : PowerSeries.map (Int.castRingHom ℚ)
      (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (Mine.S_oeis_a249711.a n : ℤ)) =
      PowerSeries.mk fun n => if n < 1 then 0 else (OMA.S_oeis_a249711.a n : ℚ) := by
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
  rw [Mine.aeq n, Mine.aeq (n - 1), Mine.aeq (n - 2), Mine.aeq (n - 3), Mine.aeq (n - 4), Mine.aeq (n - 5), Mine.aeq (n - 6)]
  have h2 := hrec n (by omega)
  exact_mod_cast h2
