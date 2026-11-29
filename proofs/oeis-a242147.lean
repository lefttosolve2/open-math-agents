import OMAStatements.S_oeis_a242147
import Mathlib

set_option maxHeartbeats 1000000
namespace WS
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
/-- step test on residues -/
def okr (a d r : ℕ) : Bool := (d == 0 && decide (a ≤ r)) || (d == 1 && decide (r ≤ a))

theorem L1 (n s : ℕ) (hs : s ≤ n) (h : ℕ → ℕ) :
    ∑ r ∈ range n, (if s ≤ r then h r else 0) = ∑ x ∈ range (n - s), h (s + x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Finset.sum_range_add, Nat.add_sub_cancel_left,
    Finset.sum_eq_zero (fun r hr => if_neg (by have := Finset.mem_range.1 hr; omega)), zero_add]
  exact Finset.sum_congr rfl (fun x _ => if_pos (by omega))

theorem L2 (n s : ℕ) (hs : s < n) (h : ℕ → ℕ) :
    ∑ r ∈ range n, (if r ≤ s then h r else 0) = ∑ x ∈ range (s + 1), h x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show s + 1 ≤ n from hs)
  rw [Finset.sum_range_add,
    Finset.sum_eq_zero (s := range m) (fun r _ => if_neg (by omega)), add_zero]
  exact Finset.sum_congr rfl (fun x hx => if_pos (by have := Finset.mem_range.1 hx; omega))

theorem step_sum (n : ℕ) (hn : 0 < n) (a : ℕ) (g : ℕ → ℕ) :
    ∑ x ∈ range (n + 1), g (a + x) =
      ∑ d ∈ range 2, ∑ r ∈ range n,
        if okr (a % n) d r = true then g (n * (a / n + d) + r) else 0 := by
  have hs : a % n < n := Nat.mod_lt _ hn
  have ha : a = n * (a / n) + a % n := (Nat.div_add_mod a n).symm
  generalize a / n = q at *
  generalize a % n = s at *
  subst ha
  have e0 : ∀ r, (okr s 0 r = true) = (s ≤ r) := fun r => by simp [okr]
  have e1 : ∀ r, (okr s 1 r = true) = (r ≤ s) := fun r => by simp [okr]
  have h2 : ∀ F : ℕ → ℕ, ∑ d ∈ range 2, F d = F 0 + F 1 := fun F => by simp [Finset.sum_range_succ]
  rw [h2]
  simp only [e0, e1]
  rw [L1 n s hs.le (fun r => g (n * (q + 0) + r)), L2 n s hs (fun r => g (n * (q + 1) + r)),
    show n + 1 = (n - s) + (s + 1) from by omega, Finset.sum_range_add]
  congr 1
  · exact Finset.sum_congr rfl (fun x _ => by congr 1; rw [Nat.add_zero]; omega)
  · exact Finset.sum_congr rfl (fun x _ => by congr 1; rw [Nat.mul_add]; omega)

def SA (P : List ℕ → Bool) (n : ℕ) : ℕ → List ℕ → ℕ
  | 0, ys => cond (P ys) 1 0
  | m + 1, ys => ∑ x ∈ range (n + 1), SA P n m ((ys.headD 0 + x) :: ys)

def SR (P : List ℕ → Bool) (n : ℕ) : List ℕ → List ℕ → ℕ
  | [], ys => cond (P ys) 1 0
  | d :: ds, ys => ∑ r ∈ range n,
      if okr (ys.headD 0 % n) d r = true then SR P n ds ((n * (ys.headD 0 / n + d) + r) :: ys) else 0

def TS : ℕ → (List ℕ → ℕ) → ℕ
  | 0, F => F []
  | m + 1, F => ∑ d ∈ range 2, TS m (fun ds => F (d :: ds))

theorem TS_sum {ι : Type} (s : Finset ι) : ∀ (m : ℕ) (F : ι → List ℕ → ℕ),
    TS m (fun ds => ∑ r ∈ s, F r ds) = ∑ r ∈ s, TS m (F r)
  | 0, F => rfl
  | m + 1, F => by
    show ∑ d ∈ range 2, TS m (fun ds => ∑ r ∈ s, F r (d :: ds)) =
      ∑ r ∈ s, ∑ d ∈ range 2, TS m (fun ds => F r (d :: ds))
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun d _ => TS_sum s m (fun r ds => F r (d :: ds)))

theorem TS_mul (c : ℕ) : ∀ (m : ℕ) (F : List ℕ → ℕ), TS m (fun ds => c * F ds) = c * TS m F
  | 0, F => rfl
  | m + 1, F => by
    show ∑ d ∈ range 2, TS m (fun ds => c * F (d :: ds)) = c * ∑ d ∈ range 2, TS m (fun ds => F (d :: ds))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun d _ => TS_mul c m (fun ds => F (d :: ds)))

theorem TS_zero : ∀ (m : ℕ), TS m (fun _ => 0) = 0
  | 0 => rfl
  | m + 1 => by
    show ∑ d ∈ range 2, TS m (fun _ => 0) = 0
    rw [TS_zero m]; simp

theorem TS_ite (c : Prop) [Decidable c] (m : ℕ) (F : List ℕ → ℕ) :
    TS m (fun ds => if c then F ds else 0) = if c then TS m F else 0 := by
  by_cases hc : c
  · simp only [if_pos hc]
  · simp only [if_neg hc]; exact TS_zero m

theorem TS_len : ∀ (m : ℕ) (F G : List ℕ → ℕ), (∀ ds, ds.length = m → F ds = G ds) → TS m F = TS m G
  | 0, F, G, h => h [] rfl
  | m + 1, F, G, h => by
    show ∑ d ∈ range 2, TS m (fun ds => F (d :: ds)) = ∑ d ∈ range 2, TS m (fun ds => G (d :: ds))
    exact Finset.sum_congr rfl (fun d _ => TS_len m _ _ (fun ds hds => h (d :: ds) (by simp [hds])))

theorem SA_eq (P : List ℕ → Bool) (n : ℕ) (hn : 0 < n) : ∀ (m : ℕ) (ys : List ℕ),
    SA P n m ys = TS m (fun ds => SR P n ds ys)
  | 0, ys => rfl
  | m + 1, ys => by
    have h := step_sum n hn (ys.headD 0) (fun y => SA P n m (y :: ys))
    beta_reduce at h
    show ∑ x ∈ range (n + 1), SA P n m ((ys.headD 0 + x) :: ys) =
      ∑ d ∈ range 2, TS m (fun ds => ∑ r ∈ range n,
        if okr (ys.headD 0 % n) d r = true then SR P n ds ((n * (ys.headD 0 / n + d) + r) :: ys) else 0)
    rw [h]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [TS_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [TS_ite, SA_eq P n hn m]

/-- prefix sums pushed on a history list (newest first) -/
def ext : List ℕ → List ℕ → List ℕ
  | ys, [] => ys
  | ys, a :: l => ext ((ys.headD 0 + a) :: ys) l

theorem cntL_SA (P : List ℕ → Bool) (n : ℕ) : ∀ (m : ℕ) (ys : List ℕ),
    cntL m (n + 1) (fun l => P (ext ys l)) = SA P n m ys
  | 0, ys => rfl
  | m + 1, ys => by
    show sumTo (fun a => cntL m (n + 1) (fun l => P (ext ((ys.headD 0 + a) :: ys) l))) (n + 1) = _
    rw [sumTo_eq]
    exact Finset.sum_congr rfl (fun a _ => cntL_SA P n m _)

def QS (P2 : List (ℕ × ℕ) → Bool) : List ℕ → List (ℕ × ℕ) → List ℕ → Bool
  | [], ps, [] => P2 ps
  | d :: ds, ps, r :: rs => okr (ps.headD (0, 0)).2 d r && QS P2 ds (((ps.headD (0, 0)).1 + d, r) :: ps) rs
  | _, _, _ => false

theorem QS_nil_cons (P2 : List (ℕ × ℕ) → Bool) (d : ℕ) (ds : List ℕ) (ps : List (ℕ × ℕ)) :
    QS P2 (d :: ds) ps [] = false := rfl

theorem SR_QS (W : ℕ) (P : List ℕ → Bool) (P2 : List (ℕ × ℕ) → Bool) (n : ℕ) (hn : 0 < n)
    (hP : ∀ ps : List (ℕ × ℕ), ps.length = W → (∀ p ∈ ps, p.2 < n) →
      P (ps.map fun p => n * p.1 + p.2) = P2 ps) :
    ∀ (ds : List ℕ) (p : ℕ × ℕ) (tl : List (ℕ × ℕ)), ds.length + (tl.length + 1) = W →
      (∀ q ∈ p :: tl, q.2 < n) →
      SR P n ds ((n * p.1 + p.2) :: tl.map fun p => n * p.1 + p.2) =
        cntL ds.length n (fun rs => QS P2 ds (p :: tl) rs)
  | [], p, tl, hl, hb => by
    show cond (P ((p :: tl).map fun p => n * p.1 + p.2)) 1 0 = cond (P2 (p :: tl)) 1 0
    rw [hP (p :: tl) (by simpa using hl) hb]
  | d :: ds, p, tl, hl, hb => by
    have hp : p.2 < n := hb p (by simp)
    have e1 : (n * p.1 + p.2) % n = p.2 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
    have e2 : (n * p.1 + p.2) / n = p.1 := by
      rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hp, Nat.add_zero]
    show ∑ r ∈ range n, (if okr ((n * p.1 + p.2) % n) d r = true then
        SR P n ds ((n * ((n * p.1 + p.2) / n + d) + r) :: (n * p.1 + p.2) :: tl.map fun p => n * p.1 + p.2)
        else 0) =
      sumTo (fun r => cntL ds.length n (fun rs => okr p.2 d r && QS P2 ds ((p.1 + d, r) :: p :: tl) rs)) n
    rw [sumTo_eq, e1, e2]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hr' : r < n := Finset.mem_range.1 hr
    cases hk : okr p.2 d r
    · simp only [Bool.false_and, Bool.false_eq_true, if_false]
      exact (cntL_false _ _).symm
    · simp only [Bool.true_and, if_true]
      exact SR_QS W P P2 n hn hP ds (p.1 + d, r) (p :: tl) (by simp at hl ⊢; omega)
        (fun q hq => by
          rcases List.mem_cons.1 hq with h | h
          · rw [h]; exact hr'
          · exact hb q h)

theorem win (n E E' r r' : ℕ) (hr : r < n) (hr' : r' < n) :
    (n * E' + r' ≤ n * E + r + 3 * n) ↔ (E' < E + 3 ∨ (E' = E + 3 ∧ r' ≤ r)) := by
  rcases Nat.lt_trichotomy E' (E + 3) with h | h | h
  · have h2 : n * E' ≤ n * (E + 2) := Nat.mul_le_mul_left n (by omega)
    rw [Nat.mul_add] at h2
    exact ⟨fun _ => Or.inl h, fun _ => by omega⟩
  · subst h
    rw [Nat.mul_add]
    exact ⟨fun h' => Or.inr ⟨rfl, by omega⟩, fun h' => by omega⟩
  · have h2 : n * (E + 4) ≤ n * E' := Nat.mul_le_mul_left n (by omega)
    rw [Nat.mul_add] at h2
    exact ⟨fun _ => by omega, fun h' => by omega⟩

/-- A242147: windows of 6 steps on the 9 prefix sums (newest first), bound 3 n -/
def P (n : ℕ) : List ℕ → Bool
  | [y8, y7, y6, _, _, _, y2, y1, y0] =>
    decide (y6 ≤ y0 + 3 * n) && decide (y7 ≤ y1 + 3 * n) && decide (y8 ≤ y2 + 3 * n)
  | _ => false

def w (p q : ℕ × ℕ) : Bool := decide (q.1 < p.1 + 3 ∨ (q.1 = p.1 + 3 ∧ q.2 ≤ p.2))

theorem w_eq (p q : ℕ × ℕ) : w p q = (decide (q.1 < p.1 + 3) || (decide (q.1 = p.1 + 3) && decide (q.2 ≤ p.2))) := by
  unfold w
  rw [Bool.decide_or, Bool.decide_and]

def P2 : List (ℕ × ℕ) → Bool
  | [p8, p7, p6, _, _, _, p2, p1, p0] => w p0 p6 && w p1 p7 && w p2 p8
  | _ => false

theorem hP (n : ℕ) : ∀ ps : List (ℕ × ℕ), ps.length = 9 → (∀ p ∈ ps, p.2 < n) →
    P n (ps.map fun p => n * p.1 + p.2) = P2 ps
  | [p8, p7, p6, p5, p4, p3, p2, p1, p0], _, hb => by
    have b0 := hb p0 (by simp)
    have b1 := hb p1 (by simp)
    have b2 := hb p2 (by simp)
    have b6 := hb p6 (by simp)
    have b7 := hb p7 (by simp)
    have b8 := hb p8 (by simp)
    simp only [List.map, P, P2, w, win n _ _ _ _ b0 b6, win n _ _ _ _ b1 b7, win n _ _ _ _ b2 b8]

def QF (ds : List ℕ) : List ℕ → Bool
  | [] => false
  | r0 :: rs => QS P2 ds [(0, r0)] rs

def Qp (ds : List ℕ) (r : Fin 9 → ℕ) : Prop := QF ds (List.ofFn r) = true

instance (ds : List ℕ) : DecidablePred (Qp ds) := fun r => by unfold Qp; infer_instance

theorem ble_dec (a b : ℕ) : decide (a ≤ b) = Nat.ble a b := by
  rw [Bool.eq_iff_iff]; simp

theorem okr_eq (a d r : ℕ) : okr a d r = ((d == 0 && Nat.ble a r) || (d == 1 && Nat.ble r a)) := by
  unfold okr; rw [ble_dec a r, ble_dec r a]

theorem w_eq2 (p q : ℕ × ℕ) :
    w p q = (decide (q.1 < p.1 + 3) || (decide (q.1 = p.1 + 3) && Nat.ble q.2 p.2)) := by
  rw [w_eq, ble_dec q.2 p.2]

theorem Qp_inv : ∀ ds : List ℕ, ds.length = 8 → ∀ x y : Fin 9 → ℕ,
    (∀ i j, x i < x j ↔ y i < y j) → (Qp ds x ↔ Qp ds y)
  | [d1, d2, d3, d4, d5, d6, d7, d8], _, x, y, h => by
    have hle : ∀ i j, x i ≤ x j ↔ y i ≤ y j := fun i j => by rw [← not_lt, ← not_lt, h j i]
    simp only [Qp, QF, QS, okr_eq, P2, w_eq2, List.ofFn_succ, List.ofFn_zero, List.headD_cons]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, beq_iff_eq, hle]

theorem trunc (n : ℕ) (c : ℕ → ℕ) (hc : ∀ k, 9 < k → c k = 0) :
    ∑ k ∈ range (n + 1), n.choose k * c k = ∑ k ∈ range 10, n.choose k * c k := by
  have h1 : ∑ k ∈ range (n + 1), n.choose k * c k = ∑ k ∈ range (n + 11), n.choose k * c k :=
    Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => by
      rw [Finset.mem_range] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.zero_mul])
  have h2 : ∑ k ∈ range 10, n.choose k * c k = ∑ k ∈ range (n + 11), n.choose k * c k :=
    Finset.sum_subset (Finset.range_mono (by omega)) (fun k _ hk => by
      rw [Finset.mem_range] at hk
      rw [hc k (by omega), Nat.mul_zero])
  rw [h1, h2]

theorem perds (n : ℕ) (hn : 0 < n) (ds : List ℕ) (hds : ds.length = 8) :
    ∑ y0 ∈ range n, SR (P n) n ds [y0] = ∑ k ∈ range 10, n.choose k * cnt 9 (Qp ds) k := by
  rw [← trunc n (cnt 9 (Qp ds)) (fun k hk => cnt_zero 9 (Qp ds) k hk),
    ← pattern_count 9 n (Qp ds) (Qp_inv ds hds)]
  show _ = (univ.filter fun x : Fin 9 → Fin n => QF ds (List.ofFn fun i => (x i).val) = true).card
  rw [linkL 9 n (QF ds)]
  show _ = sumTo (fun a => cntL 8 n (fun l => QS P2 ds [(0, a)] l)) n
  rw [sumTo_eq]
  refine Finset.sum_congr rfl (fun y0 hy => ?_)
  have h := SR_QS 9 (P n) P2 n hn (hP n) ds (0, y0) [] (by simp [hds])
    (fun q hq => by simp at hq; rw [hq]; exact Finset.mem_range.1 hy)
  simp only [List.map_nil, Nat.mul_zero, Nat.zero_add, hds] at h
  exact h

/-- the polynomial shape: n a(n) is a fixed combination of binomials -/
theorem poly (n : ℕ) (hn : 0 < n) :
    ∑ y0 ∈ range n, SA (P n) n 8 [y0] =
      ∑ k ∈ range 10, n.choose k * TS 8 (fun ds => cnt 9 (Qp ds) k) := by
  rw [Finset.sum_congr rfl (fun y0 _ => SA_eq (P n) n hn 8 [y0]), ← TS_sum,
    TS_len 8 _ _ (fun ds hds => perds n hn ds hds), TS_sum]
  exact Finset.sum_congr rfl (fun k _ => TS_mul _ 8 _)

theorem ofFn_get (n : ℕ) (x : Fin 8 → Fin (n + 1)) :
    (List.ofFn fun i : Fin 8 => (x i).val) = [OMA.S_oeis_a242147.get x 0, OMA.S_oeis_a242147.get x 1, OMA.S_oeis_a242147.get x 2, OMA.S_oeis_a242147.get x 3, OMA.S_oeis_a242147.get x 4, OMA.S_oeis_a242147.get x 5, OMA.S_oeis_a242147.get x 6, OMA.S_oeis_a242147.get x 7] := by
  first
    | rfl
    | (simp only [List.ofFn_succ, List.ofFn_zero, OMA.S_oeis_a242147.get]; rfl)
    | (simp [List.ofFn_succ, OMA.S_oeis_a242147.get]; rfl)

theorem good_P (n : ℕ) (y0 : ℕ) (x : Fin 8 → Fin (n + 1)) :
    OMA.S_oeis_a242147.good x = P n (ext [y0] (List.ofFn fun i => (x i).val)) := by
  have h : (∀ i < (3 : ℕ), (∑ t ∈ Finset.range 6, OMA.S_oeis_a242147.get x (i + t)) ≤ 3 * n) ↔
      (OMA.S_oeis_a242147.get x 0 + OMA.S_oeis_a242147.get x 1 + OMA.S_oeis_a242147.get x 2 + OMA.S_oeis_a242147.get x 3 + OMA.S_oeis_a242147.get x 4 + OMA.S_oeis_a242147.get x 5 ≤ 3 * n ∧ OMA.S_oeis_a242147.get x 1 + OMA.S_oeis_a242147.get x 2 + OMA.S_oeis_a242147.get x 3 + OMA.S_oeis_a242147.get x 4 + OMA.S_oeis_a242147.get x 5 + OMA.S_oeis_a242147.get x 6 ≤ 3 * n ∧
        OMA.S_oeis_a242147.get x 2 + OMA.S_oeis_a242147.get x 3 + OMA.S_oeis_a242147.get x 4 + OMA.S_oeis_a242147.get x 5 + OMA.S_oeis_a242147.get x 6 + OMA.S_oeis_a242147.get x 7 ≤ 3 * n) := by
    constructor
    · intro h
      have h0 := h 0 (by omega)
      have h1 := h 1 (by omega)
      have h2 := h 2 (by omega)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.zero_add] at h0 h1 h2
      exact ⟨by omega, by omega, by omega⟩
    · rintro ⟨h0, h1, h2⟩ i hi
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.zero_add]
        omega
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.zero_add]
        omega
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.zero_add]
        omega
  rw [ofFn_get, Bool.eq_iff_iff]
  unfold OMA.S_oeis_a242147.good
  first
    | rw [decide_eq_true_eq, h]
    | simp only [decide_eq_true_eq, h]
  simp only [ext, P, List.headD_cons, Bool.and_eq_true, decide_eq_true_eq]
  omega

def aN (n : ℕ) : ℕ := ((Finset.univ : Finset (Fin 8 → Fin (n + 1))).filter (fun x => OMA.S_oeis_a242147.good x)).card

theorem a_aN (n : ℕ) : OMA.S_oeis_a242147.a n = ((aN n : ℕ) : ℤ) := rfl

theorem aN_SA (n y0 : ℕ) : aN n = SA (P n) n 8 [y0] := by
  unfold aN
  rw [← cntL_SA (P n) n 8 [y0], ← linkL 8 (n + 1) (fun l => P n (ext [y0] l))]
  refine congrArg Finset.card (Finset.filter_congr (fun x _ => ?_))
  rw [good_P n y0 x]

def tt (k : ℕ) : ℕ := TS 8 (fun ds => cnt 9 (Qp ds) k)

theorem polyA (n : ℕ) (hn : 0 < n) : n * aN n = ∑ k ∈ range 10, n.choose k * tt k := by
  have h : ∑ y0 ∈ range n, SA (P n) n 8 [y0] = n * aN n := by
    rw [Finset.sum_congr rfl (fun y0 _ => (aN_SA n y0).symm)]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [← h]
  exact poly n hn

theorem tt0 : tt 0 = 0 := by
  have h : (fun ds : List ℕ => cnt 9 (Qp ds) 0) = fun _ => 0 := by
    funext ds
    unfold cnt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _
    exact (y 0).elim0
  unfold tt
  rw [h]
  exact TS_zero 8

def cc (n t : ℕ) : ℕ := if n + 1 ≤ 3 * n + 1 - t then n + 1 else 3 * n + 1 - t

theorem cc_sum (n t : ℕ) : ∑ x ∈ range (n + 1), (if x + t ≤ 3 * n then 1 else 0) = cc n t := by
  have h : (range (n + 1)).filter (fun x => x + t ≤ 3 * n) = range (cc n t) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, cc]
    split_ifs <;> omega
  rw [← Finset.card_filter, h, Finset.card_range]

theorem leaf2 (n t u s : ℕ) :
    ∑ x0 ∈ range (n + 1), ∑ x7 ∈ range (n + 1), (if (x0 + t ≤ 3 * n ∧ s ≤ 3 * n ∧ x7 + u ≤ 3 * n) then 1 else 0) =
      if s ≤ 3 * n then cc n t * cc n u else 0 := by
  by_cases hs : s ≤ 3 * n
  · rw [if_pos hs, ← cc_sum, ← cc_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x0 _ => Finset.sum_congr rfl (fun x7 _ => ?_))
    by_cases h0 : x0 + t ≤ 3 * n <;> by_cases h7 : x7 + u ≤ 3 * n <;> simp [h0, h7, hs]
  · rw [if_neg hs]
    exact Finset.sum_eq_zero (fun x0 _ => Finset.sum_eq_zero (fun x7 _ => if_neg (fun h => hs h.2.1)))

theorem sw1 (s : Finset ℕ) (F : ℕ → ℕ → ℕ) : ∑ a ∈ s, ∑ b1 ∈ s, F a b1 = ∑ b1 ∈ s, ∑ a ∈ s, F a b1 := Finset.sum_comm

theorem sw2 (s : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ) :
    ∑ a ∈ s, ∑ b1 ∈ s, ∑ b2 ∈ s, F a b1 b2 = ∑ b1 ∈ s, ∑ b2 ∈ s, ∑ a ∈ s, F a b1 b2 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b1 _ => sw1 s (fun a b2 => F a b1 b2))

theorem sw3 (s : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ) :
    ∑ a ∈ s, ∑ b1 ∈ s, ∑ b2 ∈ s, ∑ b3 ∈ s, F a b1 b2 b3 = ∑ b1 ∈ s, ∑ b2 ∈ s, ∑ b3 ∈ s, ∑ a ∈ s, F a b1 b2 b3 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b1 _ => sw2 s (fun a b2 b3 => F a b1 b2 b3))

theorem sw4 (s : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    ∑ a ∈ s, ∑ b1 ∈ s, ∑ b2 ∈ s, ∑ b3 ∈ s, ∑ b4 ∈ s, F a b1 b2 b3 b4 = ∑ b1 ∈ s, ∑ b2 ∈ s, ∑ b3 ∈ s, ∑ b4 ∈ s, ∑ a ∈ s, F a b1 b2 b3 b4 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b1 _ => sw3 s (fun a b2 b3 b4 => F a b1 b2 b3 b4))

theorem sw5 (s : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    ∑ a ∈ s, ∑ b1 ∈ s, ∑ b2 ∈ s, ∑ b3 ∈ s, ∑ b4 ∈ s, ∑ b5 ∈ s, F a b1 b2 b3 b4 b5 = ∑ b1 ∈ s, ∑ b2 ∈ s, ∑ b3 ∈ s, ∑ b4 ∈ s, ∑ b5 ∈ s, ∑ a ∈ s, F a b1 b2 b3 b4 b5 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b1 _ => sw4 s (fun a b2 b3 b4 b5 => F a b1 b2 b3 b4 b5))

theorem sw6 (s : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    ∑ a ∈ s, ∑ b1 ∈ s, ∑ b2 ∈ s, ∑ b3 ∈ s, ∑ b4 ∈ s, ∑ b5 ∈ s, ∑ b6 ∈ s, F a b1 b2 b3 b4 b5 b6 = ∑ b1 ∈ s, ∑ b2 ∈ s, ∑ b3 ∈ s, ∑ b4 ∈ s, ∑ b5 ∈ s, ∑ b6 ∈ s, ∑ a ∈ s, F a b1 b2 b3 b4 b5 b6 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b1 _ => sw5 s (fun a b2 b3 b4 b5 b6 => F a b1 b2 b3 b4 b5 b6))

theorem SA8 (Pb : List ℕ → Bool) (n y : ℕ) : SA Pb n 8 [y] =
    ∑ x0 ∈ range (n + 1), ∑ x1 ∈ range (n + 1), ∑ x2 ∈ range (n + 1), ∑ x3 ∈ range (n + 1), ∑ x4 ∈ range (n + 1), ∑ x5 ∈ range (n + 1), ∑ x6 ∈ range (n + 1), ∑ x7 ∈ range (n + 1), cond (Pb [y + x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7, y + x0 + x1 + x2 + x3 + x4 + x5 + x6, y + x0 + x1 + x2 + x3 + x4 + x5, y + x0 + x1 + x2 + x3 + x4, y + x0 + x1 + x2 + x3, y + x0 + x1 + x2, y + x0 + x1, y + x0, y]) 1 0 := rfl

theorem aN_sum (n : ℕ) : aN n =
    ∑ x0 ∈ range (n + 1), ∑ x1 ∈ range (n + 1), ∑ x2 ∈ range (n + 1), ∑ x3 ∈ range (n + 1), ∑ x4 ∈ range (n + 1), ∑ x5 ∈ range (n + 1), ∑ x6 ∈ range (n + 1), ∑ x7 ∈ range (n + 1), (if (x0 + (x1 + x2 + x3 + x4 + x5) ≤ 3 * n ∧ x1 + x2 + x3 + x4 + x5 + x6 ≤ 3 * n ∧ x7 + (x2 + x3 + x4 + x5 + x6) ≤ 3 * n) then 1 else 0) := by
  rw [aN_SA n 0, SA8]
  refine Finset.sum_congr rfl (fun x0 _ => ?_)
  refine Finset.sum_congr rfl (fun x1 _ => ?_)
  refine Finset.sum_congr rfl (fun x2 _ => ?_)
  refine Finset.sum_congr rfl (fun x3 _ => ?_)
  refine Finset.sum_congr rfl (fun x4 _ => ?_)
  refine Finset.sum_congr rfl (fun x5 _ => ?_)
  refine Finset.sum_congr rfl (fun x6 _ => ?_)
  refine Finset.sum_congr rfl (fun x7 _ => ?_)
  rw [Bool.cond_eq_ite]
  simp only [P, Bool.and_eq_true, decide_eq_true_eq]
  first
    | (refine if_congr ?_ rfl rfl; omega)
    | (split_ifs <;> omega)

def V (n : ℕ) : ℕ :=
  sumTo (fun x1 => sumTo (fun x2 => sumTo (fun x3 => sumTo (fun x4 => sumTo (fun x5 => sumTo (fun x6 => if x1 + x2 + x3 + x4 + x5 + x6 ≤ 3 * n then cc n (x1 + x2 + x3 + x4 + x5) * cc n (x2 + x3 + x4 + x5 + x6) else 0) (n + 1)) (n + 1)) (n + 1)) (n + 1)) (n + 1)) (n + 1)

theorem aN_V (n : ℕ) : aN n = V n := by
  rw [aN_sum]
  unfold V
  simp only [sumTo_eq]
  refine (sw6 (range (n + 1)) (fun x0 x1 x2 x3 x4 x5 x6 => ∑ x7 ∈ range (n + 1), (if (x0 + (x1 + x2 + x3 + x4 + x5) ≤ 3 * n ∧ x1 + x2 + x3 + x4 + x5 + x6 ≤ 3 * n ∧ x7 + (x2 + x3 + x4 + x5 + x6) ≤ 3 * n) then 1 else 0))).trans ?_
  refine Finset.sum_congr rfl (fun x1 _ => ?_)
  refine Finset.sum_congr rfl (fun x2 _ => ?_)
  refine Finset.sum_congr rfl (fun x3 _ => ?_)
  refine Finset.sum_congr rfl (fun x4 _ => ?_)
  refine Finset.sum_congr rfl (fun x5 _ => ?_)
  refine Finset.sum_congr rfl (fun x6 _ => ?_)
  exact leaf2 n (x1 + x2 + x3 + x4 + x5) (x2 + x3 + x4 + x5 + x6) (x1 + x2 + x3 + x4 + x5 + x6)

theorem V1 : V 1 = 132 := by decide +kernel
theorem V2 : V 2 = 2902 := by decide +kernel
theorem V3 : V 3 = 27024 := by decide +kernel
theorem V4 : V 4 = 154647 := by decide +kernel
theorem V5 : V 5 = 647404 := by decide +kernel
theorem V6 : V 6 = 2180310 := by decide +kernel
theorem V7 : V 7 = 6256170 := by decide +kernel
theorem V8 : V 8 = 15876783 := by decide +kernel
theorem V9 : V 9 = 36560854 := by decide +kernel

attribute [irreducible] tt

theorem polyE (n : ℕ) (hn : 0 < n) : n * aN n = n.choose 1 * tt 1 + n.choose 2 * tt 2 + n.choose 3 * tt 3 + n.choose 4 * tt 4 + n.choose 5 * tt 5 + n.choose 6 * tt 6 + n.choose 7 * tt 7 + n.choose 8 * tt 8 + n.choose 9 * tt 9 := by
  rw [polyA n hn]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, tt0]
  first
    | omega
    | ring
    | simp

theorem E1 : 1 * 132 = 1 * tt 1 + 0 * tt 2 + 0 * tt 3 + 0 * tt 4 + 0 * tt 5 + 0 * tt 6 + 0 * tt 7 + 0 * tt 8 + 0 * tt 9 := by
  have e := polyE 1 (by norm_num)
  rw [aN_V, V1] at e
  have c1 : Nat.choose 1 1 = 1 := by first | decide | rfl | norm_num [Nat.choose]
  have c2 : Nat.choose 1 2 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c3 : Nat.choose 1 3 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c4 : Nat.choose 1 4 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c5 : Nat.choose 1 5 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c6 : Nat.choose 1 6 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c7 : Nat.choose 1 7 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c8 : Nat.choose 1 8 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c9 : Nat.choose 1 9 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  rw [c1, c2, c3, c4, c5, c6, c7, c8, c9] at e
  exact e

theorem E2 : 2 * 2902 = 2 * tt 1 + 1 * tt 2 + 0 * tt 3 + 0 * tt 4 + 0 * tt 5 + 0 * tt 6 + 0 * tt 7 + 0 * tt 8 + 0 * tt 9 := by
  have e := polyE 2 (by norm_num)
  rw [aN_V, V2] at e
  have c1 : Nat.choose 2 1 = 2 := by first | decide | rfl | norm_num [Nat.choose]
  have c2 : Nat.choose 2 2 = 1 := by first | decide | rfl | norm_num [Nat.choose]
  have c3 : Nat.choose 2 3 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c4 : Nat.choose 2 4 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c5 : Nat.choose 2 5 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c6 : Nat.choose 2 6 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c7 : Nat.choose 2 7 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c8 : Nat.choose 2 8 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c9 : Nat.choose 2 9 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  rw [c1, c2, c3, c4, c5, c6, c7, c8, c9] at e
  exact e

theorem E3 : 3 * 27024 = 3 * tt 1 + 3 * tt 2 + 1 * tt 3 + 0 * tt 4 + 0 * tt 5 + 0 * tt 6 + 0 * tt 7 + 0 * tt 8 + 0 * tt 9 := by
  have e := polyE 3 (by norm_num)
  rw [aN_V, V3] at e
  have c1 : Nat.choose 3 1 = 3 := by first | decide | rfl | norm_num [Nat.choose]
  have c2 : Nat.choose 3 2 = 3 := by first | decide | rfl | norm_num [Nat.choose]
  have c3 : Nat.choose 3 3 = 1 := by first | decide | rfl | norm_num [Nat.choose]
  have c4 : Nat.choose 3 4 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c5 : Nat.choose 3 5 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c6 : Nat.choose 3 6 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c7 : Nat.choose 3 7 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c8 : Nat.choose 3 8 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c9 : Nat.choose 3 9 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  rw [c1, c2, c3, c4, c5, c6, c7, c8, c9] at e
  exact e

theorem E4 : 4 * 154647 = 4 * tt 1 + 6 * tt 2 + 4 * tt 3 + 1 * tt 4 + 0 * tt 5 + 0 * tt 6 + 0 * tt 7 + 0 * tt 8 + 0 * tt 9 := by
  have e := polyE 4 (by norm_num)
  rw [aN_V, V4] at e
  have c1 : Nat.choose 4 1 = 4 := by first | decide | rfl | norm_num [Nat.choose]
  have c2 : Nat.choose 4 2 = 6 := by first | decide | rfl | norm_num [Nat.choose]
  have c3 : Nat.choose 4 3 = 4 := by first | decide | rfl | norm_num [Nat.choose]
  have c4 : Nat.choose 4 4 = 1 := by first | decide | rfl | norm_num [Nat.choose]
  have c5 : Nat.choose 4 5 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c6 : Nat.choose 4 6 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c7 : Nat.choose 4 7 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c8 : Nat.choose 4 8 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c9 : Nat.choose 4 9 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  rw [c1, c2, c3, c4, c5, c6, c7, c8, c9] at e
  exact e

theorem E5 : 5 * 647404 = 5 * tt 1 + 10 * tt 2 + 10 * tt 3 + 5 * tt 4 + 1 * tt 5 + 0 * tt 6 + 0 * tt 7 + 0 * tt 8 + 0 * tt 9 := by
  have e := polyE 5 (by norm_num)
  rw [aN_V, V5] at e
  have c1 : Nat.choose 5 1 = 5 := by first | decide | rfl | norm_num [Nat.choose]
  have c2 : Nat.choose 5 2 = 10 := by first | decide | rfl | norm_num [Nat.choose]
  have c3 : Nat.choose 5 3 = 10 := by first | decide | rfl | norm_num [Nat.choose]
  have c4 : Nat.choose 5 4 = 5 := by first | decide | rfl | norm_num [Nat.choose]
  have c5 : Nat.choose 5 5 = 1 := by first | decide | rfl | norm_num [Nat.choose]
  have c6 : Nat.choose 5 6 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c7 : Nat.choose 5 7 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c8 : Nat.choose 5 8 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c9 : Nat.choose 5 9 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  rw [c1, c2, c3, c4, c5, c6, c7, c8, c9] at e
  exact e

theorem E6 : 6 * 2180310 = 6 * tt 1 + 15 * tt 2 + 20 * tt 3 + 15 * tt 4 + 6 * tt 5 + 1 * tt 6 + 0 * tt 7 + 0 * tt 8 + 0 * tt 9 := by
  have e := polyE 6 (by norm_num)
  rw [aN_V, V6] at e
  have c1 : Nat.choose 6 1 = 6 := by first | decide | rfl | norm_num [Nat.choose]
  have c2 : Nat.choose 6 2 = 15 := by first | decide | rfl | norm_num [Nat.choose]
  have c3 : Nat.choose 6 3 = 20 := by first | decide | rfl | norm_num [Nat.choose]
  have c4 : Nat.choose 6 4 = 15 := by first | decide | rfl | norm_num [Nat.choose]
  have c5 : Nat.choose 6 5 = 6 := by first | decide | rfl | norm_num [Nat.choose]
  have c6 : Nat.choose 6 6 = 1 := by first | decide | rfl | norm_num [Nat.choose]
  have c7 : Nat.choose 6 7 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c8 : Nat.choose 6 8 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c9 : Nat.choose 6 9 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  rw [c1, c2, c3, c4, c5, c6, c7, c8, c9] at e
  exact e

theorem E7 : 7 * 6256170 = 7 * tt 1 + 21 * tt 2 + 35 * tt 3 + 35 * tt 4 + 21 * tt 5 + 7 * tt 6 + 1 * tt 7 + 0 * tt 8 + 0 * tt 9 := by
  have e := polyE 7 (by norm_num)
  rw [aN_V, V7] at e
  have c1 : Nat.choose 7 1 = 7 := by first | decide | rfl | norm_num [Nat.choose]
  have c2 : Nat.choose 7 2 = 21 := by first | decide | rfl | norm_num [Nat.choose]
  have c3 : Nat.choose 7 3 = 35 := by first | decide | rfl | norm_num [Nat.choose]
  have c4 : Nat.choose 7 4 = 35 := by first | decide | rfl | norm_num [Nat.choose]
  have c5 : Nat.choose 7 5 = 21 := by first | decide | rfl | norm_num [Nat.choose]
  have c6 : Nat.choose 7 6 = 7 := by first | decide | rfl | norm_num [Nat.choose]
  have c7 : Nat.choose 7 7 = 1 := by first | decide | rfl | norm_num [Nat.choose]
  have c8 : Nat.choose 7 8 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  have c9 : Nat.choose 7 9 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  rw [c1, c2, c3, c4, c5, c6, c7, c8, c9] at e
  exact e

theorem E8 : 8 * 15876783 = 8 * tt 1 + 28 * tt 2 + 56 * tt 3 + 70 * tt 4 + 56 * tt 5 + 28 * tt 6 + 8 * tt 7 + 1 * tt 8 + 0 * tt 9 := by
  have e := polyE 8 (by norm_num)
  rw [aN_V, V8] at e
  have c1 : Nat.choose 8 1 = 8 := by first | decide | rfl | norm_num [Nat.choose]
  have c2 : Nat.choose 8 2 = 28 := by first | decide | rfl | norm_num [Nat.choose]
  have c3 : Nat.choose 8 3 = 56 := by first | decide | rfl | norm_num [Nat.choose]
  have c4 : Nat.choose 8 4 = 70 := by first | decide | rfl | norm_num [Nat.choose]
  have c5 : Nat.choose 8 5 = 56 := by first | decide | rfl | norm_num [Nat.choose]
  have c6 : Nat.choose 8 6 = 28 := by first | decide | rfl | norm_num [Nat.choose]
  have c7 : Nat.choose 8 7 = 8 := by first | decide | rfl | norm_num [Nat.choose]
  have c8 : Nat.choose 8 8 = 1 := by first | decide | rfl | norm_num [Nat.choose]
  have c9 : Nat.choose 8 9 = 0 := by first | decide | rfl | norm_num [Nat.choose]
  rw [c1, c2, c3, c4, c5, c6, c7, c8, c9] at e
  exact e

theorem E9 : 9 * 36560854 = 9 * tt 1 + 36 * tt 2 + 84 * tt 3 + 126 * tt 4 + 126 * tt 5 + 84 * tt 6 + 36 * tt 7 + 9 * tt 8 + 1 * tt 9 := by
  have e := polyE 9 (by norm_num)
  rw [aN_V, V9] at e
  have c1 : Nat.choose 9 1 = 9 := by first | decide | rfl | norm_num [Nat.choose]
  have c2 : Nat.choose 9 2 = 36 := by first | decide | rfl | norm_num [Nat.choose]
  have c3 : Nat.choose 9 3 = 84 := by first | decide | rfl | norm_num [Nat.choose]
  have c4 : Nat.choose 9 4 = 126 := by first | decide | rfl | norm_num [Nat.choose]
  have c5 : Nat.choose 9 5 = 126 := by first | decide | rfl | norm_num [Nat.choose]
  have c6 : Nat.choose 9 6 = 84 := by first | decide | rfl | norm_num [Nat.choose]
  have c7 : Nat.choose 9 7 = 36 := by first | decide | rfl | norm_num [Nat.choose]
  have c8 : Nat.choose 9 8 = 9 := by first | decide | rfl | norm_num [Nat.choose]
  have c9 : Nat.choose 9 9 = 1 := by first | decide | rfl | norm_num [Nat.choose]
  rw [c1, c2, c3, c4, c5, c6, c7, c8, c9] at e
  exact e

theorem tvals : tt 1 = 132 ∧ tt 2 = 5540 ∧ tt 3 = 64056 ∧ tt 4 = 328596 ∧ tt 5 = 897420 ∧ tt 6 = 1403388 ∧ tt 7 = 1263570 ∧ tt 8 = 610288 ∧ tt 9 = 122634 := by
  have e1 := E1
  have e2 := E2
  have e3 := E3
  have e4 := E4
  have e5 := E5
  have e6 := E6
  have e7 := E7
  have e8 := E8
  have e9 := E9
  have t1 : tt 1 = 132 := by omega
  have t2 : tt 2 = 5540 := by omega
  have t3 : tt 3 = 64056 := by omega
  have t4 : tt 4 = 328596 := by omega
  have t5 : tt 5 = 897420 := by omega
  have t6 : tt 6 = 1403388 := by omega
  have t7 : tt 7 = 1263570 := by omega
  have t8 : tt 8 = 610288 := by omega
  have t9 : tt 9 = 122634 := by omega
  exact ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩

theorem ch1 (n : ℕ) : (n.choose 1 : ℚ) = (n : ℚ) / 1 := by simp

theorem ch2 (n : ℕ) : (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero =>
    rw [show Nat.choose 0 2 = 0 from rfl]
    simp
  | succ m ih =>
    have h : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
    rw [h, Nat.cast_add, ih, ch1 m]
    push_cast
    ring

theorem ch3 (n : ℕ) : (n.choose 3 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 := by
  induction n with
  | zero =>
    rw [show Nat.choose 0 3 = 0 from rfl]
    simp
  | succ m ih =>
    have h : (m + 1).choose 3 = m.choose 2 + m.choose 3 := Nat.choose_succ_succ m 2
    rw [h, Nat.cast_add, ih, ch2 m]
    push_cast
    ring

theorem ch4 (n : ℕ) : (n.choose 4 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) / 24 := by
  induction n with
  | zero =>
    rw [show Nat.choose 0 4 = 0 from rfl]
    simp
  | succ m ih =>
    have h : (m + 1).choose 4 = m.choose 3 + m.choose 4 := Nat.choose_succ_succ m 3
    rw [h, Nat.cast_add, ih, ch3 m]
    push_cast
    ring

theorem ch5 (n : ℕ) : (n.choose 5 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) / 120 := by
  induction n with
  | zero =>
    rw [show Nat.choose 0 5 = 0 from rfl]
    simp
  | succ m ih =>
    have h : (m + 1).choose 5 = m.choose 4 + m.choose 5 := Nat.choose_succ_succ m 4
    rw [h, Nat.cast_add, ih, ch4 m]
    push_cast
    ring

theorem ch6 (n : ℕ) : (n.choose 6 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5) / 720 := by
  induction n with
  | zero =>
    rw [show Nat.choose 0 6 = 0 from rfl]
    simp
  | succ m ih =>
    have h : (m + 1).choose 6 = m.choose 5 + m.choose 6 := Nat.choose_succ_succ m 5
    rw [h, Nat.cast_add, ih, ch5 m]
    push_cast
    ring

theorem ch7 (n : ℕ) : (n.choose 7 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5) * ((n : ℚ) - 6) / 5040 := by
  induction n with
  | zero =>
    rw [show Nat.choose 0 7 = 0 from rfl]
    simp
  | succ m ih =>
    have h : (m + 1).choose 7 = m.choose 6 + m.choose 7 := Nat.choose_succ_succ m 6
    rw [h, Nat.cast_add, ih, ch6 m]
    push_cast
    ring

theorem ch8 (n : ℕ) : (n.choose 8 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5) * ((n : ℚ) - 6) * ((n : ℚ) - 7) / 40320 := by
  induction n with
  | zero =>
    rw [show Nat.choose 0 8 = 0 from rfl]
    simp
  | succ m ih =>
    have h : (m + 1).choose 8 = m.choose 7 + m.choose 8 := Nat.choose_succ_succ m 7
    rw [h, Nat.cast_add, ih, ch7 m]
    push_cast
    ring

theorem ch9 (n : ℕ) : (n.choose 9 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((n : ℚ) - 4) * ((n : ℚ) - 5) * ((n : ℚ) - 6) * ((n : ℚ) - 7) * ((n : ℚ) - 8) / 362880 := by
  induction n with
  | zero =>
    rw [show Nat.choose 0 9 = 0 from rfl]
    simp
  | succ m ih =>
    have h : (m + 1).choose 9 = m.choose 8 + m.choose 9 := Nat.choose_succ_succ m 8
    rw [h, Nat.cast_add, ih, ch8 m]
    push_cast
    ring

theorem polyQ (n : ℕ) (hn : 1 ≤ n) : (aN n : ℚ) = (1 : ℚ) + (879 / 140 : ℚ) * (n : ℚ) ^ 1 + (92011 / 5040 : ℚ) * (n : ℚ) ^ 2 + (22733 / 720 : ℚ) * (n : ℚ) ^ 3 + (100771 / 2880 : ℚ) * (n : ℚ) ^ 4 + (1133 / 45 : ℚ) * (n : ℚ) ^ 5 + (16439 / 1440 : ℚ) * (n : ℚ) ^ 6 + (14969 / 5040 : ℚ) * (n : ℚ) ^ 7 + (757 / 2240 : ℚ) * (n : ℚ) ^ 8 := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := tvals
  have h := polyE n (by omega)
  simp only [t1, t2, t3, t4, t5, t6, t7, t8, t9] at h
  have hq := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at hq
  have hn' : (n : ℚ) ≠ 0 := by
    have : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
    exact ne_of_gt this
  apply mul_left_cancel₀ hn'
  linear_combination hq + 132 * ch1 n + 5540 * ch2 n + 64056 * ch3 n + 328596 * ch4 n + 897420 * ch5 n + 1403388 * ch6 n + 1263570 * ch7 n + 610288 * ch8 n + 122634 * ch9 n

/-- the coefficients of the generating function -/
noncomputable def bq (n : ℕ) : ℚ := if n < 1 then 0 else (OMA.S_oeis_a242147.a n : ℚ)

theorem bq_pos (n : ℕ) (hn : 1 ≤ n) : bq n = (1 : ℚ) + (879 / 140 : ℚ) * (n : ℚ) ^ 1 + (92011 / 5040 : ℚ) * (n : ℚ) ^ 2 + (22733 / 720 : ℚ) * (n : ℚ) ^ 3 + (100771 / 2880 : ℚ) * (n : ℚ) ^ 4 + (1133 / 45 : ℚ) * (n : ℚ) ^ 5 + (16439 / 1440 : ℚ) * (n : ℚ) ^ 6 + (14969 / 5040 : ℚ) * (n : ℚ) ^ 7 + (757 / 2240 : ℚ) * (n : ℚ) ^ 8 := by
  unfold bq
  rw [if_neg (by omega), a_aN, Int.cast_natCast]
  exact polyQ n hn

theorem bq0 : bq 0 = 0 := if_pos (by norm_num)
theorem bq1 : bq 1 = 132 := by
  rw [bq_pos 1 (by norm_num)]
  norm_num
theorem bq2 : bq 2 = 2902 := by
  rw [bq_pos 2 (by norm_num)]
  norm_num
theorem bq3 : bq 3 = 27024 := by
  rw [bq_pos 3 (by norm_num)]
  norm_num
theorem bq4 : bq 4 = 154647 := by
  rw [bq_pos 4 (by norm_num)]
  norm_num
theorem bq5 : bq 5 = 647404 := by
  rw [bq_pos 5 (by norm_num)]
  norm_num
theorem bq6 : bq 6 = 2180310 := by
  rw [bq_pos 6 (by norm_num)]
  norm_num
theorem bq7 : bq 7 = 6256170 := by
  rw [bq_pos 7 (by norm_num)]
  norm_num
theorem bq8 : bq 8 = 15876783 := by
  rw [bq_pos 8 (by norm_num)]
  norm_num
theorem bq9 : bq 9 = 36560854 := by
  rw [bq_pos 9 (by norm_num)]
  norm_num

theorem key (n : ℕ) : bq n
      + (-9) * (if 1 ≤ n then bq (n - 1) else 0)
      + (36) * (if 2 ≤ n then bq (n - 2) else 0)
      + (-84) * (if 3 ≤ n then bq (n - 3) else 0)
      + (126) * (if 4 ≤ n then bq (n - 4) else 0)
      + (-126) * (if 5 ≤ n then bq (n - 5) else 0)
      + (84) * (if 6 ≤ n then bq (n - 6) else 0)
      + (-36) * (if 7 ≤ n then bq (n - 7) else 0)
      + (9) * (if 8 ≤ n then bq (n - 8) else 0)
      + (-1) * (if 9 ≤ n then bq (n - 9) else 0)
      = (132) * (if n = 1 then 1 else 0) + (1714) * (if n = 2 then 1 else 0) + (5658) * (if n = 3 then 1 else 0) + (4815) * (if n = 4 then 1 else 0) + (1309) * (if n = 5 then 1 else 0) + (-30) * (if n = 6 then 1 else 0) + (36) * (if n = 7 then 1 else 0) + (-9) * (if n = 8 then 1 else 0) + (1) * (if n = 9 then 1 else 0) := by
  by_cases hn : n < 10
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
    · norm_num [bq0]
    · norm_num [bq1, bq0]
    · norm_num [bq2, bq1, bq0]
    · norm_num [bq3, bq2, bq1, bq0]
    · norm_num [bq4, bq3, bq2, bq1, bq0]
    · norm_num [bq5, bq4, bq3, bq2, bq1, bq0]
    · norm_num [bq6, bq5, bq4, bq3, bq2, bq1, bq0]
    · norm_num [bq7, bq6, bq5, bq4, bq3, bq2, bq1, bq0]
    · norm_num [bq8, bq7, bq6, bq5, bq4, bq3, bq2, bq1, bq0]
    · norm_num [bq9, bq8, bq7, bq6, bq5, bq4, bq3, bq2, bq1, bq0]
  · obtain ⟨c, rfl⟩ : ∃ c, n = c + 10 := ⟨n - 10, by omega⟩
    simp only [if_pos (show 1 ≤ c + 10 by omega), if_pos (show 2 ≤ c + 10 by omega), if_pos (show 3 ≤ c + 10 by omega), if_pos (show 4 ≤ c + 10 by omega), if_pos (show 5 ≤ c + 10 by omega), if_pos (show 6 ≤ c + 10 by omega), if_pos (show 7 ≤ c + 10 by omega), if_pos (show 8 ≤ c + 10 by omega), if_pos (show 9 ≤ c + 10 by omega), if_neg (show ¬c + 10 = 1 by omega), if_neg (show ¬c + 10 = 2 by omega), if_neg (show ¬c + 10 = 3 by omega), if_neg (show ¬c + 10 = 4 by omega), if_neg (show ¬c + 10 = 5 by omega), if_neg (show ¬c + 10 = 6 by omega), if_neg (show ¬c + 10 = 7 by omega), if_neg (show ¬c + 10 = 8 by omega), if_neg (show ¬c + 10 = 9 by omega)]
    rw [show c + 10 - 1 = c + 9 from by omega, bq_pos (c + 9) (by omega), show c + 10 - 2 = c + 8 from by omega, bq_pos (c + 8) (by omega), show c + 10 - 3 = c + 7 from by omega, bq_pos (c + 7) (by omega), show c + 10 - 4 = c + 6 from by omega, bq_pos (c + 6) (by omega), show c + 10 - 5 = c + 5 from by omega, bq_pos (c + 5) (by omega), show c + 10 - 6 = c + 4 from by omega, bq_pos (c + 4) (by omega), show c + 10 - 7 = c + 3 from by omega, bq_pos (c + 3) (by omega), show c + 10 - 8 = c + 2 from by omega, bq_pos (c + 2) (by omega), show c + 10 - 9 = c + 1 from by omega, bq_pos (c + 1) (by omega), bq_pos (c + 10) (by omega)]
    push_cast
    ring

end WS

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a242147.main := by
  refine ⟨?_, ?_⟩
  · show PowerSeries.mk WS.bq * ((1 - PowerSeries.X) ^ 9 : PowerSeries ℚ) = PowerSeries.X * (132 + 1714 * PowerSeries.X + 5658 * PowerSeries.X ^ 2 + 4815 * PowerSeries.X ^ 3 + 1309 * PowerSeries.X ^ 4 - 30 * PowerSeries.X ^ 5 + 36 * PowerSeries.X ^ 6 - 9 * PowerSeries.X ^ 7 + PowerSeries.X ^ 8)
    have km126 : (PowerSeries.C (-126 : ℚ) : PowerSeries ℚ) = (-126 : PowerSeries ℚ) := by
      rw [map_neg]
      first
        | exact congrArg Neg.neg (map_ofNat _ _)
        | exact congrArg Neg.neg (map_ofNat PowerSeries.C _)
        | exact_mod_cast congrArg Neg.neg (map_natCast (PowerSeries.C (R := ℚ)) 126)
        | norm_num
    have km84 : (PowerSeries.C (-84 : ℚ) : PowerSeries ℚ) = (-84 : PowerSeries ℚ) := by
      rw [map_neg]
      first
        | exact congrArg Neg.neg (map_ofNat _ _)
        | exact congrArg Neg.neg (map_ofNat PowerSeries.C _)
        | exact_mod_cast congrArg Neg.neg (map_natCast (PowerSeries.C (R := ℚ)) 84)
        | norm_num
    have km36 : (PowerSeries.C (-36 : ℚ) : PowerSeries ℚ) = (-36 : PowerSeries ℚ) := by
      rw [map_neg]
      first
        | exact congrArg Neg.neg (map_ofNat _ _)
        | exact congrArg Neg.neg (map_ofNat PowerSeries.C _)
        | exact_mod_cast congrArg Neg.neg (map_natCast (PowerSeries.C (R := ℚ)) 36)
        | norm_num
    have km30 : (PowerSeries.C (-30 : ℚ) : PowerSeries ℚ) = (-30 : PowerSeries ℚ) := by
      rw [map_neg]
      first
        | exact congrArg Neg.neg (map_ofNat _ _)
        | exact congrArg Neg.neg (map_ofNat PowerSeries.C _)
        | exact_mod_cast congrArg Neg.neg (map_natCast (PowerSeries.C (R := ℚ)) 30)
        | norm_num
    have km9 : (PowerSeries.C (-9 : ℚ) : PowerSeries ℚ) = (-9 : PowerSeries ℚ) := by
      rw [map_neg]
      first
        | exact congrArg Neg.neg (map_ofNat _ _)
        | exact congrArg Neg.neg (map_ofNat PowerSeries.C _)
        | exact_mod_cast congrArg Neg.neg (map_natCast (PowerSeries.C (R := ℚ)) 9)
        | norm_num
    have km1 : (PowerSeries.C (-1 : ℚ) : PowerSeries ℚ) = (-1 : PowerSeries ℚ) := by simp
    have k1 : (PowerSeries.C (1 : ℚ) : PowerSeries ℚ) = (1 : PowerSeries ℚ) := by simp
    have k9 : (PowerSeries.C (9 : ℚ) : PowerSeries ℚ) = (9 : PowerSeries ℚ) := by
      first
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | exact_mod_cast map_natCast (PowerSeries.C (R := ℚ)) 9
        | norm_num
    have k36 : (PowerSeries.C (36 : ℚ) : PowerSeries ℚ) = (36 : PowerSeries ℚ) := by
      first
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | exact_mod_cast map_natCast (PowerSeries.C (R := ℚ)) 36
        | norm_num
    have k84 : (PowerSeries.C (84 : ℚ) : PowerSeries ℚ) = (84 : PowerSeries ℚ) := by
      first
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | exact_mod_cast map_natCast (PowerSeries.C (R := ℚ)) 84
        | norm_num
    have k126 : (PowerSeries.C (126 : ℚ) : PowerSeries ℚ) = (126 : PowerSeries ℚ) := by
      first
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | exact_mod_cast map_natCast (PowerSeries.C (R := ℚ)) 126
        | norm_num
    have k132 : (PowerSeries.C (132 : ℚ) : PowerSeries ℚ) = (132 : PowerSeries ℚ) := by
      first
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | exact_mod_cast map_natCast (PowerSeries.C (R := ℚ)) 132
        | norm_num
    have k1309 : (PowerSeries.C (1309 : ℚ) : PowerSeries ℚ) = (1309 : PowerSeries ℚ) := by
      first
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | exact_mod_cast map_natCast (PowerSeries.C (R := ℚ)) 1309
        | norm_num
    have k1714 : (PowerSeries.C (1714 : ℚ) : PowerSeries ℚ) = (1714 : PowerSeries ℚ) := by
      first
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | exact_mod_cast map_natCast (PowerSeries.C (R := ℚ)) 1714
        | norm_num
    have k4815 : (PowerSeries.C (4815 : ℚ) : PowerSeries ℚ) = (4815 : PowerSeries ℚ) := by
      first
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | exact_mod_cast map_natCast (PowerSeries.C (R := ℚ)) 4815
        | norm_num
    have k5658 : (PowerSeries.C (5658 : ℚ) : PowerSeries ℚ) = (5658 : PowerSeries ℚ) := by
      first
        | exact map_ofNat _ _
        | exact map_ofNat PowerSeries.C _
        | exact_mod_cast map_natCast (PowerSeries.C (R := ℚ)) 5658
        | norm_num
    have el : PowerSeries.mk WS.bq * ((1 - PowerSeries.X) ^ 9 : PowerSeries ℚ)
        = PowerSeries.C (1 : ℚ) * PowerSeries.mk WS.bq
        + PowerSeries.C (-9 : ℚ) * (PowerSeries.mk WS.bq * PowerSeries.X ^ 1)
        + PowerSeries.C (36 : ℚ) * (PowerSeries.mk WS.bq * PowerSeries.X ^ 2)
        + PowerSeries.C (-84 : ℚ) * (PowerSeries.mk WS.bq * PowerSeries.X ^ 3)
        + PowerSeries.C (126 : ℚ) * (PowerSeries.mk WS.bq * PowerSeries.X ^ 4)
        + PowerSeries.C (-126 : ℚ) * (PowerSeries.mk WS.bq * PowerSeries.X ^ 5)
        + PowerSeries.C (84 : ℚ) * (PowerSeries.mk WS.bq * PowerSeries.X ^ 6)
        + PowerSeries.C (-36 : ℚ) * (PowerSeries.mk WS.bq * PowerSeries.X ^ 7)
        + PowerSeries.C (9 : ℚ) * (PowerSeries.mk WS.bq * PowerSeries.X ^ 8)
        + PowerSeries.C (-1 : ℚ) * (PowerSeries.mk WS.bq * PowerSeries.X ^ 9) := by
      simp only [km126, km84, km36, km30, km9, km1, k1, k9, k36, k84, k126, k132, k1309, k1714, k4815, k5658]
      ring
    have er : (PowerSeries.X * (132 + 1714 * PowerSeries.X + 5658 * PowerSeries.X ^ 2 + 4815 * PowerSeries.X ^ 3 + 1309 * PowerSeries.X ^ 4 - 30 * PowerSeries.X ^ 5 + 36 * PowerSeries.X ^ 6 - 9 * PowerSeries.X ^ 7 + PowerSeries.X ^ 8) : PowerSeries ℚ)
        = PowerSeries.C (132 : ℚ) * PowerSeries.X ^ 1 + PowerSeries.C (1714 : ℚ) * PowerSeries.X ^ 2 + PowerSeries.C (5658 : ℚ) * PowerSeries.X ^ 3 + PowerSeries.C (4815 : ℚ) * PowerSeries.X ^ 4 + PowerSeries.C (1309 : ℚ) * PowerSeries.X ^ 5 + PowerSeries.C (-30 : ℚ) * PowerSeries.X ^ 6 + PowerSeries.C (36 : ℚ) * PowerSeries.X ^ 7 + PowerSeries.C (-9 : ℚ) * PowerSeries.X ^ 8 + PowerSeries.C (1 : ℚ) * PowerSeries.X ^ 9 := by
      simp only [km126, km84, km36, km30, km9, km1, k1, k9, k36, k84, k126, k132, k1309, k1714, k4815, k5658]
      ring
    rw [el, er]
    ext n
    simp only [map_add, PowerSeries.coeff_C_mul]
    simp only [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
    linear_combination WS.key n
  · intro n hn
    have h := WS.key n
    simp only [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega), if_pos (show 5 ≤ n by omega), if_pos (show 6 ≤ n by omega), if_pos (show 7 ≤ n by omega), if_pos (show 8 ≤ n by omega), if_pos (show 9 ≤ n by omega), if_neg (show ¬n = 1 by omega), if_neg (show ¬n = 2 by omega), if_neg (show ¬n = 3 by omega), if_neg (show ¬n = 4 by omega), if_neg (show ¬n = 5 by omega), if_neg (show ¬n = 6 by omega), if_neg (show ¬n = 7 by omega), if_neg (show ¬n = 8 by omega), if_neg (show ¬n = 9 by omega)] at h
    have hb : ∀ m : ℕ, 1 ≤ m → WS.bq m = (OMA.S_oeis_a242147.a m : ℚ) := fun m hm => if_neg (by omega)
    rw [hb n (by omega), hb (n - 1) (by omega), hb (n - 2) (by omega), hb (n - 3) (by omega), hb (n - 4) (by omega), hb (n - 5) (by omega), hb (n - 6) (by omega), hb (n - 7) (by omega), hb (n - 8) (by omega), hb (n - 9) (by omega)] at h
    linear_combination h
