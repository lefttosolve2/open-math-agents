import OMAStatements.S_oeis_a263789

/-!
# Fixed cyclic-valley counts

Assign every q92 of a q85-rooted word to one of the alternating monotone buckets.
Each non-q85 extremum can be assigned to either incident bucket. Conversely, if each
bucket has at least two values, sorting the buckets produces a word with the prescribed
number of cyclic q84. Counting the labelings with a smaller bucket bounds the q93
by a polynomial factor times a strictly smaller exponential.
-/

namespace OMA.A263789

open Finset

/-- The number of changes of direction before edge `n`. -/
def q98 (up : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => q98 up n + if up n = up (n + 1) then 0 else 1

/-- The internal q84 through edge `n`. The q85 vertex closing the cycle is separate. -/
def q94 (up : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => q94 up n + if up n = false ∧ up (n + 1) = true then 1 else 0

theorem q46 (up : ℕ → Bool) (i : ℕ) : q98 up i ≤ q98 up (i + 1) := by
  simp only [q98]
  omega

private theorem q0 (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    ((range (n + 1)).filter p).card = ((range n).filter p).card + if p n then 1 else 0 := by
  rw [range_add_one]
  by_cases h : p n
  · have hn : n ∉ (range n).filter p := by simp
    simp [filter_insert, h, card_insert_of_notMem hn]
  · simp [filter_insert, h]

theorem q40 (up : ℕ → Bool) (n : ℕ) :
    q98 up n = ((range n).filter (fun i => up i ≠ up (i + 1))).card := by
  induction n with
  | zero => simp [q98]
  | succ n ih =>
    rw [q0, q98, ih]
    by_cases h : up n = up (n + 1) <;> simp [h]

theorem q33 (up : ℕ → Bool) (n : ℕ) :
    q94 up n = ((range n).filter (fun i => up i = false ∧ up (i + 1) = true)).card := by
  induction n with
  | zero => simp [q94]
  | succ n ih => rw [q0, q94, ih]

/-- An upward first edge makes odd q98 equivalent to a downward current edge. -/
theorem q17 (up : ℕ → Bool) (hup : up 0 = true) (n : ℕ) :
    q98 up n = 2 * q94 up n + if up n = true then 0 else 1 := by
  induction n with
  | zero => simp [q98, q94, hup]
  | succ n ih =>
    rw [q98, q94, ih]
    cases up n <;> cases up (n + 1) <;> simp [Nat.mul_add, Nat.add_assoc]

theorem q18 (up : ℕ → Bool) (hup : up 0 = true) (n : ℕ) :
    up n = true ↔ q98 up n % 2 = 0 := by
  rw [q17 up hup n]
  cases up n <;> simp

/-- A path through the ranks of consecutive monotone buckets is the count of direction changes
when it starts at zero, increases by at most one, and records the direction in its parity. -/
theorem q13 (up : ℕ → Bool) (r : ℕ → ℕ) {n : ℕ}
    (hr0 : r 0 = 0)
    (hstep : ∀ i < n, r i ≤ r (i + 1) ∧ r (i + 1) ≤ r i + 1)
    (hpar : ∀ i ≤ n, up i = true ↔ r i % 2 = 0) :
    ∀ i ≤ n, q98 up i = r i := by
  intro i hi
  induction i with
  | zero => simpa [q98] using hr0.symm
  | succ i ih =>
    have hi' : i ≤ n := by omega
    obtain ⟨hle, hle'⟩ := hstep i (by omega)
    have hp := hpar i hi'
    have hp' := hpar (i + 1) hi
    rw [q98, ih hi']
    cases ha : up i <;> cases hb : up (i + 1) <;>
      simp [ha, hb] at hp hp' ⊢ <;> omega

/-- An interior extremum can be put into either neighboring bucket. -/
def q76 (up : ℕ → Bool) (chooseAfter : ℕ → Bool) (i : ℕ) : ℕ :=
  if chooseAfter i then q98 up (i + 1) else q98 up i

theorem q24 (up : ℕ → Bool) (chooseAfter : ℕ → Bool) (i : ℕ) :
    q98 up i ≤ q76 up chooseAfter i ∧ q76 up chooseAfter i ≤ q98 up (i + 1) := by
  have h := q46 up i
  unfold q76
  split <;> omega

theorem q27 (up : ℕ → Bool) {i : ℕ} (hi : up i ≠ up (i + 1)) :
    q98 up (i + 1) = q98 up i + 1 := by simp [q98, hi]

theorem q22 (up : ℕ → Bool) {i : ℕ} (hi : up i ≠ up (i + 1))
    {a b : ℕ → Bool} (h : q76 up a i = q76 up b i) : a i = b i := by
  have hNext := q27 up hi
  cases ha : a i <;> cases hb : b i <;> simp [q76, ha, hb, hNext] at h ⊢

/-- Every label between the incident gap ranks is realized by an extremum choice. -/
theorem q16 (up : ℕ → Bool) {i j : ℕ}
    (hlo : q98 up i ≤ j) (hhi : j ≤ q98 up (i + 1)) :
    j = q98 up i ∨ j = q98 up (i + 1) := by
  have hstep : q98 up (i + 1) ≤ q98 up i + 1 := by
    rw [q98]
    split <;> omega
  omega

end OMA.A263789

namespace OMA.A263789

open Finset Equiv

abbrev q97 (N : ℕ) := Equiv.Perm (Fin N)
abbrev q73 (N D : ℕ) := Fin N → Fin D

/-- Write the global minimum `0` at both ends of the word, with positive vertices in between. -/
def q92 {N : ℕ} (w : q97 N) (i : ℕ) : ℕ :=
  if h : 0 < i ∧ i ≤ N then (w ⟨i - 1, by omega⟩).val + 1 else 0

@[simp] theorem q67 {N : ℕ} (w : q97 N) (i : Fin N) :
    q92 w (i.val + 1) = (w i).val + 1 := by
  simp [q92, show i.val + 1 ≤ N by omega]

@[simp] theorem value_zero {N : ℕ} (w : q97 N) : q92 w 0 = 0 := by simp [q92]

@[simp] theorem value_end {N : ℕ} (w : q97 N) : q92 w (N + 1) = 0 := by simp [q92]

def up {N : ℕ} (w : q97 N) (i : ℕ) : Bool :=
  decide (q92 w i < q92 w (i + 1))

theorem q75 {N : ℕ} (hN : 0 < N) (w : q97 N) : up w 0 = true := by
  have h : q92 w 1 = (w ⟨0, hN⟩).val + 1 := q67 w ⟨0, hN⟩
  simp [up, h]

theorem q87 {N : ℕ} (w : q97 N) : up w N = false := by simp [up]

theorem q74 {N : ℕ} (w : q97 N) {i j : Fin N} (hij : j.val = i.val + 1) :
    up w (i.val + 1) = true ↔ w i < w j := by
  simp only [up, show i.val + 1 + 1 = j.val + 1 by omega, q67, decide_eq_true_eq,
    Fin.lt_def]
  omega

/-- Inside each bucket, reverse the q92 order when the bucket number is odd. -/
def q89 {N D : ℕ} (f : q73 N D) (x : Fin N) : ℕ :=
  if (f x).val % 2 = 0 then x.val else N - 1 - x.val

def key {N D : ℕ} (f : q73 N D) (x : Fin N) : ℕ :=
  (f x).val * N + q89 f x

private theorem q64 {N D : ℕ} (f : q73 N D) (x : Fin N) : q89 f x < N := by
  have hx := x.isLt
  unfold q89
  split <;> omega

theorem q11 {N D : ℕ} (f : q73 N D) {x y : Fin N}
    (h : (f x).val < (f y).val) : key f x < key f y := by
  have ht := q64 f x
  have hm := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at hm
  unfold key
  omega

theorem q9 {N D : ℕ} (f : q73 N D) {x y : Fin N}
    (h : key f x < key f y) : (f x).val ≤ (f y).val := by
  by_contra hn
  exact (not_lt_of_ge (q11 f (Nat.lt_of_not_ge hn)).le) h

theorem q15 {N D : ℕ} (f : q73 N D) {x y : Fin N}
    (h : (f x).val = (f y).val) :
    key f x < key f y ↔ (if (f x).val % 2 = 0 then x < y else y < x) := by
  have hx := x.isLt
  have hy := y.isLt
  by_cases hp : (f x).val % 2 = 0
  · simp only [key, q89, ← h, if_pos hp, Fin.lt_def]
    omega
  · simp only [key, q89, ← h, if_neg hp, Fin.lt_def]
    omega

theorem q39 {N D : ℕ} (f : q73 N D) : Function.Injective (key f) := by
  intro x y h
  have hcol : (f x).val = (f y).val := by
    rcases lt_trichotomy (f x).val (f y).val with hxy | he | hyx
    · exact False.elim ((q11 f hxy).ne h)
    · exact he
    · exact False.elim ((q11 f hyx).ne h.symm)
  by_contra hxy
  rcases lt_or_gt_of_ne hxy with hx | hy
  · by_cases hp : (f x).val % 2 = 0
    · exact ((q15 f hcol).mpr (by simp [hp, hx])).ne h
    · exact ((q15 f hcol.symm).mpr (by simp [← hcol, hp, hx])).ne h.symm
  · by_cases hp : (f x).val % 2 = 0
    · exact ((q15 f hcol.symm).mpr (by simp [← hcol, hp, hy])).ne h.symm
    · exact ((q15 f hcol).mpr (by simp [hp, hy])).ne h

private def q99 {N D : ℕ} (f : q73 N D) : Finset ℕ := univ.image (key f)

private theorem q63 {N D : ℕ} (f : q73 N D) : (q99 f).card = N := by
  rw [q99, card_image_of_injective _ (q39 f)]
  simp

private noncomputable def q71 {N D : ℕ} (f : q73 N D) : Fin N ≃ ↥(q99 f) :=
  Equiv.ofBijective (fun x => ⟨key f x, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => q39 f (congrArg Subtype.val h),
      fun y => by
        obtain ⟨x, -, hx⟩ := mem_image.mp y.property
        exact ⟨x, Subtype.ext hx⟩⟩

noncomputable def q56 {N D : ℕ} (f : q73 N D) : q97 N :=
  ((q99 f).orderIsoOfFin (q63 f)).toEquiv.trans (q71 f).symm

private theorem q26 {N D : ℕ} (f : q73 N D) (i : Fin N) :
    key f (q56 f i) = (q99 f).orderEmbOfFin (q63 f) i := by
  have h := (q71 f).apply_symm_apply ((q99 f).orderIsoOfFin (q63 f) i)
  exact congrArg Subtype.val h

theorem q48 {N D : ℕ} (f : q73 N D) : StrictMono (key f ∘ q56 f) := by
  intro i j h
  change key f (q56 f i) < key f (q56 f j)
  rw [q26, q26]
  exact ((q99 f).orderEmbOfFin (q63 f)).strictMono h

theorem q12 {N D : ℕ} (f : q73 N D) (w : q97 N)
    (h : StrictMono (key f ∘ w)) : w = q56 f := by
  have hKey := (q99 f).orderEmbOfFin_unique (q63 f) (f := key f ∘ w)
    (fun x => mem_image.mpr ⟨w x, mem_univ _, rfl⟩) h
  apply Equiv.ext
  intro i
  apply q39 f
  exact (congrFun hKey i).trans (q26 f i).symm

theorem q2 {N : ℕ} {α : Type*} [Preorder α] (f : Fin N → α)
    (h : ∀ i j : Fin N, j.val = i.val + 1 → f i < f j) : StrictMono f := by
  cases N with
  | zero =>
    intro i
    exact Fin.elim0 i
  | succ n =>
    exact Fin.strictMono_iff_lt_succ.mpr (fun i => h i.castSucc i.succ rfl)

end OMA.A263789

namespace OMA.A263789

open Finset Equiv

def q91 {N : ℕ} (w : q97 N) :=
  {i : Fin N // up w i.val ≠ up w (i.val + 1)}

def q90 (N k : ℕ) :=
  {w : q97 N // q94 (up w) N + 1 = k}

def q81 (N k : ℕ) :=
  Σ w : q90 N k, q91 w.val → Bool

instance {N : ℕ} (w : q97 N) : Fintype (q91 w) := inferInstanceAs
  (Fintype {i : Fin N // up w i.val ≠ up w (i.val + 1)})

instance {N : ℕ} (w : q97 N) : DecidableEq (q91 w) := inferInstanceAs
  (DecidableEq {i : Fin N // up w i.val ≠ up w (i.val + 1)})

instance {N k : ℕ} : Fintype (q90 N k) := inferInstanceAs
  (Fintype {w : q97 N // q94 (up w) N + 1 = k})

instance {N k : ℕ} : Fintype (q81 N k) := inferInstanceAs
  (Fintype (Σ w : q90 N k, q91 w.val → Bool))

theorem q54 {N k : ℕ} (hN : 0 < N) (w : q90 N k) :
    q98 (up w.val) N + 1 = 2 * k := by
  rw [q17 _ (q75 hN w.val), q87]
  have h : q94 (up w.val) N + 1 = k := w.property
  simp only [Bool.false_eq_true, if_false]
  omega

private theorem q53 (u : ℕ → Bool) : Monotone (q98 u) :=
  monotone_nat_of_le_succ (q46 u)

def q52 {N : ℕ} (w : q97 N) (b : q91 w → Bool) (i : ℕ) : Bool :=
  if h : i < N then
    if ht : up w i ≠ up w (i + 1) then b ⟨⟨i, h⟩, ht⟩ else false
  else false

theorem q4 {N : ℕ} (w : q97 N) (b : q91 w → Bool) (i : q91 w) :
    q52 w b i.val.val = b i := by
  rw [q52, dif_pos i.val.isLt, dif_pos i.property]
  exact congrArg b (Subtype.ext (Fin.ext rfl))

noncomputable def q86 {N k : ℕ} (hN : 0 < N) (a : q81 N k) : q73 N (2 * k) :=
  fun x =>
    let i := a.1.val.symm x
    let b := q52 a.1.val a.2
    ⟨q76 (up a.1.val) b i.val, by
      have hcut := (q24 (up a.1.val) b i.val).2
      have hmono := q53 (up a.1.val) (show i.val + 1 ≤ N by omega)
      have htotal := q54 hN a.1
      omega⟩

theorem q66 {N k : ℕ} (hN : 0 < N) (a : q81 N k) (i : Fin N) :
    (q86 hN a (a.1.val i)).val =
      q76 (up a.1.val) (q52 a.1.val a.2) i.val := by simp [q86]

theorem q32 {N k : ℕ} (hN : 0 < N) (a : q81 N k) :
    a.1.val = q56 (q86 hN a) := by
  apply q12
  apply q2
  intro i j hij
  let w := a.1.val
  let b := q52 w a.2
  let f := q86 hN a
  have hi : (f (w i)).val = q76 (up w) b i.val := q66 hN a i
  have hj : (f (w j)).val = q76 (up w) b j.val := q66 hN a j
  have hc₁ := (q24 (up w) b i.val).2
  have hc₂ := (q24 (up w) b j.val).1
  have hiUpper : (f (w i)).val ≤ q98 (up w) (i.val + 1) := hi.trans_le hc₁
  have hjLower : q98 (up w) (i.val + 1) ≤ (f (w j)).val := by
    rw [← hij, hj]
    exact hc₂
  have hc := hiUpper.trans hjLower
  change key f (w i) < key f (w j)
  rcases lt_or_eq_of_le hc with hlt | heq
  · exact q11 f hlt
  · apply (q15 f heq).mpr
    have hr : (f (w i)).val = q98 (up w) (i.val + 1) :=
      le_antisymm hiUpper (by rwa [heq])
    have hp : w i < w j ↔ (f (w i)).val % 2 = 0 :=
      (q74 w hij).symm.trans (by rw [hr]; exact q18 _ (q75 hN w) _)
    by_cases hpar : (f (w i)).val % 2 = 0
    · simpa [hpar] using hp.mpr hpar
    · have hn : ¬ w i < w j := fun h => hpar (hp.mp h)
      have hne : w j ≠ w i := by
        intro h
        have he := congrArg Fin.val (w.injective h)
        omega
      simpa [hpar] using (lt_of_le_of_ne (le_of_not_gt hn) hne)

theorem q19 {N k : ℕ} (hN : 0 < N) :
    Function.Injective (q86 (k := k) hN) := by
  intro a b hab
  rcases a with ⟨u, ub⟩
  rcases b with ⟨v, vb⟩
  have hwords := (q32 hN (⟨u, ub⟩ : q81 N k)).trans
    ((congrArg q56 hab).trans (q32 hN ⟨v, vb⟩).symm)
  have huv : u = v := Subtype.ext hwords
  subst v
  have hbits : ub = vb := by
    funext i
    have he := congrArg (fun f : q73 N (2*k) => (f (u.val i.val)).val) hab
    rw [q66 hN (⟨u, ub⟩ : q81 N k) i.val,
      q66 hN (⟨u, vb⟩ : q81 N k) i.val] at he
    have hchoice := q22 (up u.val) i.property he
    simpa only [q4] using hchoice
  subst vb
  rfl

theorem q57 {N : ℕ} (w : q97 N) : Fintype.card (q91 w) = q98 (up w) N := by
  let s := (range N).filter (fun i => up w i ≠ up w (i + 1))
  let e : q91 w ≃ ↥s :=
    { toFun := fun i => ⟨i.val.val, mem_filter.mpr ⟨mem_range.mpr i.val.isLt, i.property⟩⟩
      invFun := fun j =>
        ⟨⟨j.val, mem_range.mp (mem_filter.mp j.property).1⟩, (mem_filter.mp j.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, q40]

theorem q36 {N k : ℕ} (hN : 0 < N) :
    Fintype.card (q81 N k) =
      Fintype.card (q90 N k) * 2 ^ (2*k - 1) := by
  classical
  change Fintype.card (Σ w : q90 N k, q91 w.val → Bool) = _
  rw [Fintype.card_sigma]
  have hf : ∀ w : q90 N k,
      Fintype.card (q91 w.val → Bool) = 2 ^ (2*k - 1) := by
    intro w
    have hr := q54 hN w
    rw [Fintype.card_fun, q57, Fintype.card_bool,
      show q98 (up w.val) N = 2*k-1 by omega]
  simp [hf]

theorem q43 {N k : ℕ} (hN : 0 < N) :
    Fintype.card (q90 N k) * 2 ^ (2*k - 1) ≤ (2*k) ^ N := by
  rw [← q36 hN]
  have h := Fintype.card_le_of_injective _ (q19 (k := k) hN)
  simpa [q73, Fintype.card_fun] using h

end OMA.A263789

namespace OMA.A263789

open Finset

def q100 {N D : ℕ} (f : q73 N D) : Prop :=
  ∀ c : Fin D, 2 ≤ (univ.filter (fun x => f x = c)).card

/-- Bucket number at a positive vertex, with endpoint colors added at the q85 vertex. -/
noncomputable def q96 {N D : ℕ} (f : q73 N D) (i : ℕ) : ℕ :=
  if h : 0 < i ∧ i ≤ N then (f (q56 f ⟨i - 1, by omega⟩)).val
  else if i = 0 then 0 else D - 1

private theorem q72 {N D : ℕ} (f : q73 N D) (i : Fin N) :
    q96 f (i.val + 1) = (f (q56 f i)).val := by
  simp [q96, show i.val + 1 ≤ N by omega]

private theorem q47 {N D : ℕ} (f : q73 N D) (hD : 0 < D) (i : ℕ) :
    q96 f i < D := by
  unfold q96
  split
  · exact (f _).isLt
  · split <;> omega

private theorem q62 {N D : ℕ} (f : q73 N D) (hD : 0 < D) :
    Monotone (q96 f) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  by_cases hi : 0 < i ∧ i ≤ N
  · by_cases hj : 0 < j ∧ j ≤ N
    · rw [q96, dif_pos hi, q96, dif_pos hj]
      apply q9
      exact q48 f (show (⟨i - 1, by omega⟩ : Fin N) < ⟨j - 1, by omega⟩ by
        change i - 1 < j - 1
        omega)
    · have hj' : j ≠ 0 := by omega
      have h := q47 f hD i
      have he : q96 f j = D - 1 := by simp [q96, hj, hj']
      rw [he]
      omega
  · by_cases hzero : i = 0
    · subst i
      simp [q96]
    · have hj : ¬ (0 < j ∧ j ≤ N) := by omega
      have hj' : j ≠ 0 := by omega
      rw [q96, dif_neg hi, if_neg hzero, q96, dif_neg hj, if_neg hj']

private theorem q35 {N D : ℕ} {f : q73 N D} (hf : q100 f) (a : Fin D) :
    ∃ i j : Fin N, i ≠ j ∧ q96 f (i.val + 1) = a.val ∧ q96 f (j.val + 1) = a.val := by
  obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (show 1 < _ from hf a)
  let w := q56 f
  refine ⟨w.symm x, w.symm y, w.symm.injective.ne hne, ?_, ?_⟩
  · simpa [q72, w] using congrArg Fin.val (mem_filter.mp hx).2
  · simpa [q72, w] using congrArg Fin.val (mem_filter.mp hy).2

private theorem q60 {N D : ℕ} {f : q73 N D} (hf : q100 f)
    (hD : 0 < D) (i : ℕ) : q96 f (i + 1) ≤ q96 f i + 1 := by
  by_contra hn
  let a : Fin D := ⟨q96 f i + 1, by have h := q47 f hD (i + 1); omega⟩
  obtain ⟨j, -, -, hj, -⟩ := q35 hf a
  by_cases hle : j.val + 1 ≤ i
  · have hm := q62 f hD hle
    dsimp [a] at hj
    omega
  · have hm := q62 f hD (show i + 1 ≤ j.val + 1 by omega)
    dsimp [a] at hj
    omega

private theorem q38 {N D : ℕ} {f : q73 N D} (hf : q100 f)
    (hD : 0 < D) (i : ℕ) :
    q96 f i = q96 f (i + 1) ∨ q96 f (i + 1) = q96 f (i + 1 + 1) := by
  by_contra hn
  push Not at hn
  let a : Fin D := ⟨q96 f (i + 1), q47 f hD _⟩
  obtain ⟨j, l, hjl, hj, hl⟩ := q35 hf a
  have sole (k : Fin N) (hk : q96 f (k.val + 1) = a.val) : k.val = i := by
    dsimp [a] at hk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := q62 f hD (show k.val + 1 ≤ i by omega)
      have hi : q96 f i ≤ q96 f (i + 1) := q62 f hD (by omega)
      omega
    · have hm := q62 f hD (show i + 1 + 1 ≤ k.val + 1 by omega)
      have hi : q96 f (i + 1) ≤ q96 f (i + 1 + 1) := q62 f hD (by omega)
      omega
  exact hjl (Fin.ext ((sole j hj).trans (sole l hl).symm))

private theorem q69 {N D : ℕ} {f : q73 N D} (hf : q100 f) (hD : 0 < D) :
    q96 f N = D - 1 := by
  obtain ⟨i, -, -, hi, -⟩ := q35 hf ⟨D-1, by omega⟩
  have h := q62 f hD (show i.val + 1 ≤ N by omega)
  have hmax := q47 f hD N
  change q96 f (i.val + 1) = D - 1 at hi
  omega

private theorem q31 {N k : ℕ} {f : q73 N (2*k)} (hf : q100 f)
    (hN : 0 < N) (hk : 0 < k) {i : ℕ} (hi : i ≤ N)
    (he : q96 f i = q96 f (i + 1)) :
    up (q56 f) i = true ↔ q96 f i % 2 = 0 := by
  by_cases hzero : i = 0
  · subst i
    simp [q75 hN, q96]
  by_cases hend : i = N
  · subst i
    rw [q87, q69 hf (by omega)]
    simp
    omega
  let j : Fin N := ⟨i - 1, by omega⟩
  let l : Fin N := ⟨i, by omega⟩
  have hj : j.val + 1 = i := by dsimp [j]; omega
  have hl : l.val = j.val + 1 := by dsimp [l, j]; omega
  have hcol := he
  rw [← hj] at hcol
  rw [show j.val + 1 + 1 = l.val + 1 by omega, q72, q72] at hcol
  have hs : j < l := by
    change j.val < l.val
    omega
  have hkey := (q15 f hcol).mp (q48 f hs)
  rw [← hj, q74 _ hl, q72]
  by_cases hp : (f (q56 f j)).val % 2 = 0
  · simp [hp]
    simpa [hp] using hkey
  · have hnot := not_lt_of_ge (show q56 f l ≤ q56 f j from (by simpa [hp] using hkey :
          q56 f l < q56 f j).le)
    simp [hp, hnot]

/-- At a bucket boundary the connecting edge can have either of the two directions. -/
noncomputable def q77 {N D : ℕ} (f : q73 N D) (i : ℕ) : ℕ :=
  if up (q56 f) i = decide (q96 f i % 2 = 0) then q96 f i else q96 f (i + 1)

private theorem q58 {N D : ℕ} (f : q73 N D) (hD : 0 < D) (i : ℕ) :
    q96 f i ≤ q77 f i ∧ q77 f i ≤ q96 f (i + 1) := by
  have h : q96 f i ≤ q96 f (i + 1) := q62 f hD (by omega)
  unfold q77
  split <;> omega

private theorem q79 {N D : ℕ} {f : q73 N D} (hf : q100 f) (hD : 0 < D) (i : ℕ) :
    q77 f i ≤ q77 f (i + 1) ∧ q77 f (i + 1) ≤ q77 f i + 1 := by
  have h₁ := q58 f hD i
  have h₂ := q58 f hD (i + 1)
  have h₃ := q60 hf hD i
  have h₄ := q60 hf hD (i + 1)
  rcases q38 hf hD i with h | h <;> omega

private theorem q61 {N k : ℕ} {f : q73 N (2*k)} (hf : q100 f)
    (hN : 0 < N) (hk : 0 < k) {i : ℕ} (hi : i ≤ N) :
    up (q56 f) i = true ↔ q77 f i % 2 = 0 := by
  unfold q77
  by_cases h : up (q56 f) i = decide (q96 f i % 2 = 0)
  · rw [if_pos h, h, decide_eq_true_eq]
  · rw [if_neg h]
    have hne : q96 f i ≠ q96 f (i + 1) := by
      intro he
      have hp := q31 hf hN hk hi he
      apply h
      cases hu : up (q56 f) i <;> simp [hu] at hp ⊢ <;> simp [hp]
    have hs := q60 hf (by omega) i
    have hm : q96 f i ≤ q96 f (i + 1) := q62 f (by omega) (by omega)
    have hsucc : q96 f (i + 1) = q96 f i + 1 := by omega
    rw [hsucc]
    by_cases hp : q96 f i % 2 = 0 <;>
      cases hu : up (q56 f) i <;> simp [hp, hu] at h ⊢ <;> omega

private theorem q78 {N k : ℕ} {f : q73 N (2*k)} (hf : q100 f)
    (hN : 0 < N) (hk : 0 < k) {i : ℕ} (hi : i ≤ N) :
    q98 (up (q56 f)) i = q77 f i := by
  apply q13 (n := N) _ (q77 f) _ _ _ i hi
  · simp [q77, q75 hN, q96]
  · intro j _
    exact q79 hf (by omega) j
  · intro j hj
    exact q61 hf hN hk hj

theorem q30 {N k : ℕ} {f : q73 N (2*k)} (hf : q100 f)
    (hN : 0 < N) (hk : 0 < k) : ∃ a : q81 N k, q86 hN a = f := by
  let w := q56 f
  have hr := q78 hf hN hk (le_refl N)
  have hlast : q77 f N = 2*k - 1 := by
    have hc := q58 f (by omega) N
    rw [q69 hf (by omega), show q96 f (N+1) = 2*k-1 by simp [q96]] at hc
    omega
  have hcol : q94 (up w) N + 1 = k := by
    change q98 (up w) N = q77 f N at hr
    rw [q17 _ (q75 hN w), q87, hlast] at hr
    simp only [Bool.false_eq_true, if_false] at hr
    omega
  let a : q90 N k := ⟨w, hcol⟩
  let b : q91 w → Bool := fun i =>
    decide ((f (w i.val)).val = q98 (up w) (i.val.val + 1))
  refine ⟨⟨a, b⟩, ?_⟩
  funext x
  let i : Fin N := w.symm x
  have hxi : w i = x := w.apply_symm_apply x
  apply Fin.ext
  rw [← hxi]
  change (q86 hN (⟨a, b⟩ : q81 N k) (a.val i)).val = (f (a.val i)).val
  rw [q66 hN (⟨a, b⟩ : q81 N k) i]
  change q76 (up w) (q52 w b) i.val = (f (w i)).val
  have hleft := (q58 f (by omega) i.val).2
  have hright := (q58 f (by omega) (i.val + 1)).1
  rw [← q78 hf hN hk (show i.val ≤ N by omega), q72] at hleft
  rw [← q78 hf hN hk (show i.val + 1 ≤ N by omega), q72] at hright
  change q98 (up w) i.val ≤ (f (w i)).val at hleft
  change (f (w i)).val ≤ q98 (up w) (i.val + 1) at hright
  rcases q16 (up w) hleft hright with hr₁ | hr₂
  · by_cases hturn : up w i.val ≠ up w (i.val + 1)
    · have hb : q52 w b i.val = false := by
        rw [q4 w b (⟨i, hturn⟩ : q91 w)]
        have hneq : q98 (up w) i.val ≠ q98 (up w) (i.val + 1) := by
          rw [q27 _ hturn]
          omega
        simp [b, hr₁, hneq]
      simp [q76, hb, hr₁]
    · have hs : q98 (up w) (i.val + 1) = q98 (up w) i.val := by simp [q98, not_ne_iff.mp hturn]
      simp [q76, hr₁, hs]
  · by_cases hturn : up w i.val ≠ up w (i.val + 1)
    · have hb : q52 w b i.val = true := by
        rw [q4 w b (⟨i, hturn⟩ : q91 w)]
        simp [b, hr₂]
      simp [q76, hb, hr₂]
    · have hs : q98 (up w) (i.val + 1) = q98 (up w) i.val := by simp [q98, not_ne_iff.mp hturn]
      simp [q76, hr₂, hs]

end OMA.A263789

namespace OMA.A263789

open Finset Equiv Fin.NatCast

def q84 {N : ℕ} (p : Equiv.Perm (Fin (N+1))) : Finset (Fin (N+1)) :=
  univ.filter fun i => p i < p (i-1) ∧ p i < p (i+1)

private def q85 {N : ℕ} (w : q97 N) : Equiv.Perm (Fin (N+1)) :=
  Equiv.Perm.decomposeFin.symm (0, w)

@[simp] private theorem q49 {N : ℕ} (w : q97 N) : q85 w 0 = 0 := by simp [q85]

@[simp] private theorem q51 {N : ℕ} (w : q97 N) (i : Fin N) :
    q85 w i.succ = (w i).succ := by simp [q85]

private theorem q65 {N : ℕ} (i : Fin N) : (Nat.cast (i.val + 1) : Fin (N+1)) = i.succ := by
  apply Fin.ext
  simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show i.val + 1 < N+1 by omega), Fin.val_succ]

private theorem q42 {N : ℕ} (w : q97 N) {j : ℕ} (hj : j ≤ N+1) :
    q92 w j = (q85 w (Nat.cast j : Fin (N+1))).val := by
  by_cases h : 0 < j ∧ j ≤ N
  · let i : Fin N := ⟨j-1, by omega⟩
    have hi : i.val + 1 = j := by dsimp [i]; omega
    rw [← hi, q67 w i, q65 i, q51 w i]
    rfl
  · have h' : j = 0 ∨ j = N+1 := by omega
    rcases h' with rfl | rfl
    · simp
    · simp

private theorem q37 {N : ℕ} (i : Fin N) : i.succ - 1 = (Nat.cast i.val : Fin (N+1)) := by
  rw [← q65, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

private theorem q70 {N : ℕ} (i : Fin N) :
    i.succ + 1 = (Nat.cast (i.val + 1 + 1) : Fin (N+1)) := by
  calc
    i.succ + 1 = (Nat.cast (i.val + 1) : Fin (N+1)) + Nat.cast (1 : ℕ) := by
      rw [q65 i, Nat.cast_one]
    _ = _ := (Nat.cast_add (i.val + 1) (1 : ℕ)).symm

private theorem q50 {N : ℕ} (hN : 0 < N) : (1 : Fin (N+1)) ≠ 0 := by
  intro h
  have h' := congrArg Fin.val h
  change 1 % (N+1) = 0 at h'
  rw [Nat.mod_eq_of_lt (by omega)] at h'
  omega

private theorem q23 {N : ℕ} (hN : 0 < N) (w : q97 N) :
    0 ∈ q84 (q85 w) := by
  have h1 : (1 : Fin (N+1)) ≠ 0 := q50 hN
  have h2 : (0 : Fin (N+1)) - 1 ≠ 0 := sub_ne_zero.mpr h1.symm
  have hprev := (q85 w).injective.ne h2
  have hnext := (q85 w).injective.ne h1
  simp only [q49] at hprev hnext
  simpa [q84, pos_iff_ne_zero] using And.intro hprev hnext

private theorem q21 {N : ℕ} (hN : 0 < N) (w : q97 N) (i : Fin N) :
    i.succ ∈ q84 (q85 w) ↔ up w i.val = false ∧ up w (i.val + 1) = true := by
  have hne : i.succ - (1 : Fin (N+1)) ≠ i.succ := by
    intro he
    have h1 : (1 : Fin (N+1)) = 0 := by
      have hh := congrArg (fun x : Fin (N+1) => x + 1) he
      simp only [sub_add_cancel] at hh
      exact add_left_cancel (show i.succ + 1 = i.succ + 0 by simpa only [add_zero] using hh.symm)
    exact q50 hN h1
  have hneq : q92 w i.val ≠ q92 w (i.val + 1) := by
    rw [q42 w (by omega), q42 w (by omega), q65, ← q37]
    exact fun h => hne ((q85 w).injective (Fin.ext h))
  simp only [q84, mem_filter, mem_univ, true_and, up, decide_eq_false_iff_not,
    decide_eq_true_eq, not_lt, Fin.lt_def]
  rw [q37, q70, ← q65 i]
  rw [← q42 w (by omega : i.val ≤ N+1),
    ← q42 w (by omega : i.val + 1 ≤ N+1),
    ← q42 w (by omega : i.val + 1 + 1 ≤ N+1)]
  omega

private theorem q6 {N : ℕ} (hN : 0 < N) (w : q97 N) :
    (q84 (q85 w)).card = q94 (up w) N + 1 := by
  let s := (univ : Finset (Fin N)).filter
    (fun i => up w i.val = false ∧ up w (i.val+1) = true)
  let e : Fin N ↪ Fin (N+1) := ⟨Fin.succ, Fin.succ_injective _⟩
  have hzero : (0 : Fin (N+1)) ∉ s.map e := by
    intro h
    obtain ⟨i, -, he⟩ := mem_map.mp h
    exact Fin.succ_ne_zero i he
  have he : q84 (q85 w) = insert 0 (s.map e) := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [q23 hN w]
    · simp only [q21 hN, mem_insert, Fin.succ_ne_zero, false_or]
      constructor
      · intro hi
        exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
      · intro hi
        obtain ⟨l, hl, he⟩ := mem_map.mp hi
        have hel : l = i := e.injective he
        subst l
        exact (mem_filter.mp hl).2
  rw [he, card_insert_of_notMem hzero, card_map, q33]
  congr 1
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr i.isLt, (mem_filter.mp hi).2⟩
  · intro i _ j _ hij
    exact Fin.ext hij
  · intro j hj
    obtain ⟨hjN, hj⟩ := mem_filter.mp hj
    exact ⟨⟨j, mem_range.mp hjN⟩, mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩

private def q95 {N : ℕ} (r : Fin (N+1)) : Equiv.Perm (Fin (N+1)) where
  toFun i := i + r
  invFun i := i - r
  left_inv i := add_sub_cancel_right i r
  right_inv i := sub_add_cancel i r

private def q68 {N : ℕ} (r : Fin (N+1)) (w : q97 N) : Equiv.Perm (Fin (N+1)) :=
  (q95 r).symm.trans (q85 w)

private theorem q28 {N : ℕ} (r : Fin (N+1)) (w : q97 N) : q68 r w r = 0 := by
  change q85 w (r-r) = 0
  simp

private theorem q1 {N : ℕ} (hN : 0 < N) (r : Fin (N+1)) (w : q97 N) :
    (q84 (q68 r w)).card = q94 (up w) N + 1 := by
  have hm : (q84 (q85 w)).map (q95 r).toEmbedding = q84 (q68 r w) := by
    ext x
    rw [mem_map_equiv]
    simp only [q84, mem_filter, mem_univ, true_and]
    change (q85 w (x-r) < q85 w (x-r-1) ∧ q85 w (x-r) < q85 w (x-r+1)) ↔
      (q85 w (x-r) < q85 w (x-1-r) ∧ q85 w (x-r) < q85 w (x+1-r))
    rw [show x-r-1 = x-1-r by abel, show x-r+1 = x+1-r by abel]
  rw [← hm, card_map, q6 hN]

private theorem q8 (N : ℕ) :
    Function.Bijective (fun x : Fin (N+1) × q97 N => q68 x.1 x.2) := by
  constructor
  · rintro ⟨r,w⟩ ⟨s,v⟩ h
    have hrs : r = s := by
      apply (q68 r w).injective
      rw [q28, show q68 r w = q68 s v from h, q28]
    subst s
    have huv : q85 w = q85 v := by
      apply Equiv.ext
      intro i
      have he := congrArg (fun e : Equiv.Perm (Fin (N+1)) => e (i+r)) h
      change q85 w (i+r-r) = q85 v (i+r-r) at he
      simpa using he
    have hwv := congrArg (fun p : Equiv.Perm (Fin (N+1)) =>
      (Equiv.Perm.decomposeFin p).2) huv
    simp only [q85, Equiv.apply_symm_apply] at hwv
    simp [hwv]
  · intro p
    let r := p.symm 0
    let q := (q95 r).trans p
    let d := Equiv.Perm.decomposeFin q
    have hq : q 0 = 0 := by
      change p (0+r) = 0
      simp [r]
    have hde : Equiv.Perm.decomposeFin.symm d = q := Equiv.symm_apply_apply _ _
    have hfst : d.1 = 0 := by
      rw [← Equiv.Perm.decomposeFin_symm_apply_zero d.1 d.2]
      change Equiv.Perm.decomposeFin.symm d 0 = 0
      rw [hde, hq]
    have hbottom : q85 d.2 = q := by
      change Equiv.Perm.decomposeFin.symm (0, d.2) = q
      rw [← hfst]
      exact hde
    refine ⟨⟨r,d.2⟩, ?_⟩
    apply Equiv.ext
    intro i
    change q85 d.2 (i-r) = p i
    rw [hbottom]
    change p (i-r+r) = p i
    simp

theorem q3 {N : ℕ} (hN : 0 < N) (k : ℕ) :
    OMA.S_oeis_a263789.cnt N k = (N+1) * Fintype.card (q90 N k) := by
  classical
  let P := {t : Fin (N+1) × q97 N // q94 (up t.2) N + 1 = k}
  let Q := {p : Equiv.Perm (Fin (N+1)) // (q84 p).card = k}
  let e₁ : (Fin (N+1) × q90 N k) ≃ P :=
    { toFun := fun t => ⟨(t.1, t.2.val), t.2.property⟩
      invFun := fun t => (t.val.1, ⟨t.val.2, t.property⟩)
      left_inv := by rintro ⟨_, ⟨_, _⟩⟩; rfl
      right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl }
  let e := Equiv.ofBijective (fun t : Fin (N+1) × q97 N => q68 t.1 t.2)
    (q8 N)
  let e₂ : P ≃ Q := e.subtypeEquiv (fun t => by
    change q94 (up t.2) N + 1 = k ↔ (q84 (q68 t.1 t.2)).card = k
    rw [q1 hN])
  have hcard := Fintype.card_congr (e₁.trans e₂).symm
  rw [Fintype.card_prod, Fintype.card_fin] at hcard
  have hcnt : Fintype.card Q = OMA.S_oeis_a263789.cnt N k := by
    change Fintype.card {p : Equiv.Perm (Fin (N+1)) // (q84 p).card = k} = _
    rw [Fintype.card_subtype]
    rfl
  exact hcnt.symm.trans hcard

end OMA.A263789

namespace OMA.A263789

open Finset

private theorem q7 {D : ℕ} (c : Fin D) :
    Fintype.card {a : Fin D // a ≠ c} = D - 1 := by
  classical
  rw [Fintype.card_subtype]
  have he : ((univ : Finset (Fin D)).filter (· ≠ c)) = univ.erase c := by
    ext
    simp
  rw [he, card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin]

private theorem q5 {N D : ℕ} (c d : Fin D) (hd : d ≠ c) :
    Nonempty ({f : q73 N D // ((univ : Finset (Fin N)).filter (fun x => f x = c)).card ≤ 1}
      ↪ (Option (Fin N) × (Fin N → {a : Fin D // a ≠ c}))) := by
  classical
  let Source := {f : q73 N D // ((univ : Finset (Fin N)).filter (fun x => f x = c)).card ≤ 1}
  let first : Source → Option (Fin N) := fun f =>
    if h : ∃ i, f.val i = c then some (Classical.choose h) else none
  have hfirst (f : Source) (i : Fin N) : first f = some i ↔ f.val i = c := by
    unfold first
    by_cases h : ∃ j, f.val j = c
    · rw [dif_pos h, Option.some_inj]
      have hx := Classical.choose_spec h
      constructor
      · rintro rfl
        exact hx
      · intro hi
        by_contra hne
        exact (not_lt_of_ge f.property) (one_lt_card.mpr
          ⟨Classical.choose h, mem_filter.mpr ⟨mem_univ _, hx⟩,
            i, mem_filter.mpr ⟨mem_univ _, hi⟩, hne⟩)
    · rw [dif_neg h]
      constructor
      · intro hi
        cases hi
      · intro hi
        exact (h ⟨i, hi⟩).elim
  let rest : Source → Fin N → {a : Fin D // a ≠ c} := fun f i =>
    ⟨if f.val i = c then d else f.val i, by split <;> assumption⟩
  refine ⟨⟨fun f => (first f, rest f), ?_⟩⟩
  intro f g h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  apply Subtype.ext
  funext i
  by_cases hc : f.val i = c
  · exact hc.trans ((hfirst g i).mp (h₁.symm.trans ((hfirst f i).mpr hc))).symm
  · have hnc : g.val i ≠ c := by
      intro hg
      exact hc ((hfirst f i).mp (h₁.trans ((hfirst g i).mpr hg)))
    have he := congrArg Subtype.val (congrFun h₂ i)
    simpa [rest, hc, hnc] using he

private theorem q29 {N D : ℕ} (hD : 2 ≤ D) (c : Fin D) :
    ((univ : Finset (q73 N D)).filter
      (fun f => ((univ : Finset (Fin N)).filter (fun x => f x = c)).card ≤ 1)).card
      ≤ (N + 1) * (D - 1)^N := by
  classical
  let z : Fin D := ⟨0, by omega⟩
  let o : Fin D := ⟨1, by omega⟩
  have hne : z ≠ o := by
    intro h
    have hv := congrArg Fin.val h
    change 0 = 1 at hv
    omega
  obtain ⟨d, hd⟩ : ∃ d : Fin D, d ≠ c := by
    by_cases hz : z = c
    · exact ⟨o, (hz ▸ hne).symm⟩
    · exact ⟨z, hz⟩
  obtain ⟨e⟩ := q5 (N := N) c d hd
  have h := Fintype.card_le_of_injective e e.injective
  rw [Fintype.card_subtype, Fintype.card_prod, Fintype.card_option, Fintype.card_fun,
    q7, Fintype.card_fin] at h
  exact h

private noncomputable def q83 (N D : ℕ) : Finset (q73 N D) := by
  classical
  exact univ.filter q100

private noncomputable def q88 (N D : ℕ) : Finset (q73 N D) := by
  classical
  exact univ.filter fun f => ¬ q100 f

private theorem q55 (N : ℕ) {D : ℕ} (hD : 2 ≤ D) :
    (q88 N D).card ≤ D * ((N+1) * (D-1)^N) := by
  classical
  let s (c : Fin D) := (univ : Finset (q73 N D)).filter
    fun f => ((univ : Finset (Fin N)).filter (fun x => f x = c)).card ≤ 1
  have hs : q88 N D ⊆ (univ : Finset (Fin D)).biUnion s := by
    intro f hf
    have hn : ¬ q100 f := by simpa [q88] using hf
    simp only [q100, not_forall, not_le] at hn
    obtain ⟨c, hc⟩ := hn
    exact mem_biUnion.mpr ⟨c, mem_univ _, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
  refine (card_le_card hs).trans ?_
  simpa using card_biUnion_le_card_mul (univ : Finset (Fin D)) s ((N+1) * (D-1)^N)
    (fun c _ => q29 hD c)

private theorem q45 {N k : ℕ} (hN : 0 < N) (hk : 0 < k) :
    (q83 N (2*k)).card ≤ Fintype.card (q81 N k) := by
  classical
  have hp (f : ↥(q83 N (2*k))) : ∃ a : q81 N k, q86 hN a = f.val :=
    q30 (by simpa [q83] using f.property) hN hk
  let e (f : ↥(q83 N (2*k))) := Classical.choose (hp f)
  have he : Function.Injective e := by
    intro f g h
    apply Subtype.ext
    exact (Classical.choose_spec (hp f)).symm.trans
      ((congrArg (q86 hN) h).trans (Classical.choose_spec (hp g)))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective e he

theorem q41 {N k : ℕ} (hN : 0 < N) (hk : 0 < k) :
    (2*k)^N ≤ Fintype.card (q90 N k) * 2^(2*k-1) +
      (2*k) * ((N+1) * (2*k-1)^N) := by
  classical
  have hpart : (q83 N (2*k)).card + (q88 N (2*k)).card = (2*k)^N := by
    simpa [q83, q88, q73, Fintype.card_fun] using
      card_filter_add_card_filter_not (s := (univ : Finset (q73 N (2*k)))) q100
  rw [← q36 hN, ← hpart]
  exact Nat.add_le_add (q45 hN hk) (q55 N (by omega))

end OMA.A263789

namespace OMA.A263789

open Filter Topology
open OMA.S_oeis_a263789

private noncomputable def q59 (N k : ℕ) : ℝ :=
  (Fintype.card (q90 N k) : ℝ) * (2 : ℝ)^(2*k-1) / ((2 : ℝ) * k)^N

private noncomputable def q80 (k : ℕ) : ℝ :=
  ((2*k-1 : ℕ) : ℝ) / ((2 : ℝ) * k)

private noncomputable def q93 (N k : ℕ) : ℝ :=
  ((2 : ℝ) * k) * ((N : ℝ) + 1) * (q80 k)^N

private theorem q14 {N k : ℕ} (hN : 0 < N) (hk : 0 < k) :
    1 - q93 N k ≤ q59 N k ∧ q59 N k ≤ 1 := by
  let d : ℝ := 2 * k
  let q : ℝ := ((2*k-1 : ℕ) : ℝ)
  let z : ℝ := (Fintype.card (q90 N k) : ℝ) * (2 : ℝ)^(2*k-1)
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hd : 0 < d^N := by dsimp [d]; positivity
  have hl : d^N ≤ z + d * (((N : ℝ) + 1)*q^N) := by
    dsimp only [d,q,z]
    exact_mod_cast (q41 hN hk)
  have hu : z ≤ d^N := by
    dsimp only [d,z]
    exact_mod_cast (q43 (k := k) hN)
  have heq : (d * (((N : ℝ)+1)*q^N))/d^N = q93 N k := by
    unfold q93 q80
    change (d * (((N : ℝ)+1)*q^N))/d^N = d * ((N : ℝ)+1) * (q/d)^N
    rw [div_pow]
    ring
  have h := div_le_div_of_nonneg_right hl hd.le
  rw [div_self hd.ne', add_div, heq] at h
  change 1 ≤ q59 N k + q93 N k at h
  exact ⟨by linarith only [h], (div_le_one hd).mpr hu⟩

private theorem q34 (k : ℕ) (hk : 0 < k) :
    Tendsto (fun N : ℕ => q93 N k) atTop (𝓝 0) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hr₀ : 0 ≤ q80 k := by unfold q80; positivity
  have hr₁ : q80 k < 1 := by
    apply (div_lt_one (by positivity : (0 : ℝ) < 2*k)).mpr
    exact_mod_cast (show 2*k-1 < 2*k by omega)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁
  have hmul := tendsto_self_mul_const_pow_of_lt_one hr₀ hr₁
  simpa only [q93, zero_add, mul_zero, add_mul, one_mul, mul_add, mul_assoc] using
    ((hmul.add hpow).const_mul ((2 : ℝ) * k))

private theorem q10 (k : ℕ) (hk : 0 < k) :
    Tendsto (fun N : ℕ => q59 N k) atTop (𝓝 1) := by
  have hl : Tendsto (fun N : ℕ => 1 - q93 N k) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (q34 k hk)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact (q14 hN hk).1
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact (q14 hN hk).2

private noncomputable def q82 (n k : ℕ) : ℝ :=
  (n : ℝ) * (2 : ℝ)^((n : ℤ)-2*(k : ℤ)) * (k : ℝ)^(n-1)

private theorem q44 {n k : ℕ} (hn : 0 < n) (hk : 0 < k) : 0 < q82 n k := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold q82
  positivity

private theorem q25 {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    q82 n k * (2 : ℝ)^(2*k-1) = (n : ℝ) * ((2 : ℝ)*k)^(n-1) := by
  have hpow : (2 : ℝ)^((n : ℤ)-2*(k : ℤ)) * (2 : ℝ)^(2*k-1) = (2 : ℝ)^(n-1) := by
    rw [← zpow_natCast (2 : ℝ) (2*k-1), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show (n : ℤ)-2*(k : ℤ)+((2*k-1 : ℕ) : ℤ) = ((n-1 : ℕ) : ℤ) by omega,
      zpow_natCast]
  calc
    _ = (n : ℝ) * ((2 : ℝ)^((n : ℤ)-2*(k : ℤ)) * (2 : ℝ)^(2*k-1)) * (k : ℝ)^(n-1) := by
      unfold q82
      ring
    _ = _ := by rw [hpow, mul_pow, mul_assoc]

private theorem q20 {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) :
    (T n k : ℝ) / q82 n k = q59 (n-1) k := by
  have hD : ((2 : ℝ) * k)^(n-1) ≠ 0 := by
    have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
    positivity
  have hE := (q44 (n := n) (k := k) (by omega) hk).ne'
  have hcount : T n k = n * Fintype.card (q90 (n-1) k) := by
    rw [T, if_neg (by omega), q3 (by omega), Nat.sub_add_cancel (by omega)]
  rw [hcount, Nat.cast_mul, q59]
  apply (eq_div_iff hD).mpr
  rw [div_mul_eq_mul_div₀]
  apply (div_eq_iff hE).mpr
  have he := q25 (n := n) (k := k) (by omega) hk
  calc
    _ = (Fintype.card (q90 (n-1) k) : ℝ) * ((n : ℝ) * ((2 : ℝ)*k)^(n-1)) := by ring
    _ = _ := by rw [← he]; ring

theorem column_asymptotic (k : ℕ) (hk : 0 < k) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (T n k : ℝ)) (fun n : ℕ => q82 n k) := by
  have hp : ∀ᶠ n : ℕ in atTop, q82 n k ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (q44 hn hk).ne'
  apply (Asymptotics.isEquivalent_iff_tendsto_one hp).mpr
  apply ((q10 k hk).comp (tendsto_sub_atTop_nat 1)).congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (q20 hn hk).symm

end OMA.A263789

theorem OMA.solution : type_of% @OMA.S_oeis_a263789.main := OMA.A263789.column_asymptotic
