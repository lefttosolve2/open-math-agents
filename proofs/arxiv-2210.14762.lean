import OMAStatements.S_arxiv_2210_14762

-- Disproof of Petyuk's conjecture (n = 4, k = 3): S(4, 3) is 3-colorable, hence word-representable.
-- Credit: @Harlan144

section S43

open OMA.S_arxiv_2210_14762

abbrev V := Fin 4 → Fin 3

def enc (u : V) : ℕ := (u 0).1 * 27 + (u 1).1 * 9 + (u 2).1 * 3 + (u 3).1

lemma enc_lt (u : V) : enc u < 81 := by
  have := (u 0).2; have := (u 1).2; have := (u 2).2; have := (u 3).2
  unfold enc; omega

def dec (m : ℕ) : V := fun i =>
  if i.1 = 0 then ⟨(m / 27) % 3, by omega⟩
  else if i.1 = 1 then ⟨(m / 9) % 3, by omega⟩
  else if i.1 = 2 then ⟨(m / 3) % 3, by omega⟩
  else ⟨m % 3, by omega⟩

lemma dec_enc (u : V) : dec (enc u) = u := by
  funext ⟨k, hk⟩
  have := (u 0).2; have := (u 1).2; have := (u 2).2; have := (u 3).2
  apply Fin.ext; unfold dec enc; interval_cases k <;> simp <;> omega

lemma enc_dec {m : ℕ} (hm : m < 81) : enc (dec m) = m := by
  unfold enc dec; simp; omega

lemma dec_inj {a b : ℕ} (ha : a < 81) (hb : b < 81) (h : dec a = dec b) : a = b := by
  have hc := congrArg enc h; rwa [enc_dec ha, enc_dec hb] at hc

def adjN (i j : ℕ) : Bool := (i != j) && ((i % 27 == j / 3) || (j % 27 == i / 3))

lemma shift_iff (u v : V) : Shift 4 3 u v ↔ enc u % 27 = enc v / 3 := by
  have u0 := (u 0).2; have u1 := (u 1).2; have u2 := (u 2).2; have u3 := (u 3).2
  have v0 := (v 0).2; have v1 := (v 1).2; have v2 := (v 2).2; have v3 := (v 3).2
  constructor
  · intro h
    have h01 := congrArg Fin.val (h 0 1 rfl)
    have h12 := congrArg Fin.val (h 1 2 rfl)
    have h23 := congrArg Fin.val (h 2 3 rfl)
    unfold enc; omega
  · intro h i j hij
    apply Fin.ext; unfold enc at h
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega

lemma adj_iff (u v : V) : (S 4 3).Adj u v ↔ adjN (enc u) (enc v) = true := by
  simp only [S, SimpleGraph.fromRel_adj, shift_iff, adjN, Bool.and_eq_true,
    Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun e => h1 (by rw [← dec_enc u, ← dec_enc v, e]), h2⟩,
    fun ⟨h1, h2⟩ => ⟨fun e => h1 (congrArg enc e), h2⟩⟩

def cList : List ℕ :=
  [2,0,0,1,1,1,1,1,1,0,0,0,2,0,0,0,0,2,2,0,0,2,2,0,0,0,0,
   1,2,2,1,1,1,1,1,1,0,0,0,2,1,2,1,1,1,2,2,2,2,2,2,0,0,0,
   1,0,0,1,1,1,1,1,1,0,0,0,1,0,0,1,1,1,2,2,2,2,2,2,1,1,2]

def col (m : ℕ) : ℕ := cList.getD m 0

def upto : ℕ → List ℕ | 0 => [] | n + 1 => upto n ++ [n]

lemma mem_upto {m n : ℕ} : m ∈ upto n ↔ m < n := by
  induction n with | zero => simp [upto] | succ n ih => simp [upto, ih]; omega

set_option maxRecDepth 30000 in
lemma col_lt_all : ∀ i : Fin 81, col i.1 < 3 := by decide
lemma col_lt {i : ℕ} (hi : i < 81) : col i < 3 := col_lt_all ⟨i, hi⟩

set_option maxRecDepth 30000 in
lemma adjN_symm_all : ∀ i : Fin 81, ∀ j : Fin 81, adjN i.1 j.1 = adjN j.1 i.1 := by decide
lemma adjN_symm {i j : ℕ} (hi : i < 81) (hj : j < 81) : adjN i j = adjN j i :=
  adjN_symm_all ⟨i, hi⟩ ⟨j, hj⟩

set_option maxRecDepth 30000 in
lemma adjN_proper_all : ∀ i : Fin 81, ∀ j : Fin 81, adjN i.1 j.1 = true → col i.1 ≠ col j.1 := by decide
lemma adjN_proper {i j : ℕ} (hi : i < 81) (hj : j < 81) (h : adjN i j = true) : col i ≠ col j :=
  adjN_proper_all ⟨i, hi⟩ ⟨j, hj⟩ h

def sl (q : ℕ → Bool) : List ℕ := (upto 81).filter q
def C0 : List ℕ := sl (col · == 0)
def C1 : List ℕ := sl (col · == 1)
def C2 : List ℕ := sl (col · == 2)

def blk0 (v : ℕ) : List ℕ :=
  let u0 := sl (fun u => (col u == 0) && (u != v))
  let b1 := sl (fun u => (col u == 1) && adjN v u)
  let b1n := sl (fun u => (col u == 1) && !adjN v u)
  let b2 := sl (fun u => (col u == 2) && adjN v u)
  let b2n := sl (fun u => (col u == 2) && !adjN v u)
  u0 ++ b1n ++ [v] ++ b1 ++ b2 ++ [v] ++ b2n ++ u0 ++ b1n ++ b1 ++ b2 ++ b2n

def blk1 (v : ℕ) : List ℕ :=
  C0 ++ sl (fun u => (col u == 1) && (u != v)) ++
    sl (fun u => (col u == 2) && !adjN v u) ++ [v] ++ sl (fun u => (col u == 2) && adjN v u)

def baseA : List ℕ := C0 ++ C1 ++ C2
def baseB : List ℕ := C0 ++ C1 ++ C2.reverse

def cat : List (List ℕ) → List ℕ | [] => [] | b :: bs => b ++ cat bs
def blks : List (List ℕ) := C0.map blk0 ++ C1.map blk1 ++ [baseA, baseB]
def wN : List ℕ := cat blks
def wV : List V := wN.map dec

lemma mem_cat {m : ℕ} {bs : List (List ℕ)} : m ∈ cat bs ↔ ∃ b ∈ bs, m ∈ b := by
  induction bs with | nil => simp [cat] | cons b bs ih => simp [cat, ih]

lemma sl_lt {q : ℕ → Bool} {m : ℕ} (hm : m ∈ sl q) : m < 81 := (mem_upto.mp (List.mem_filter.mp hm).1)

lemma wN_lt {m : ℕ} (hm : m ∈ wN) : m < 81 := by
  rw [wN, mem_cat] at hm
  rcases hm with ⟨b, hb, hmb⟩
  simp only [blks, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | rfl | rfl
  · simp only [blk0, List.mem_append, List.mem_singleton] at hmb
    rcases hmb with ((((((((((h|h)|rfl)|h)|h)|rfl)|h)|h)|h)|h)|h)|h
    all_goals first | exact sl_lt hv | exact sl_lt h
  · simp only [blk1, C0, List.mem_append, List.mem_singleton] at hmb
    rcases hmb with (((h|h)|h)|rfl)|h
    all_goals first | exact sl_lt hv | exact sl_lt h
  · simp only [baseA, C0, C1, C2, List.mem_append] at hmb
    rcases hmb with (h|h)|h <;> exact sl_lt h
  · simp only [baseB, C0, C1, C2, List.mem_append, List.mem_reverse] at hmb
    rcases hmb with (h|h)|h <;> exact sl_lt h

lemma mem_wN (m : ℕ) (hm : m < 81) : m ∈ wN := by
  rw [wN, mem_cat]
  refine ⟨baseA, by simp [blks], ?_⟩
  have := col_lt hm
  simp only [baseA, C0, C1, C2, sl, List.mem_append, List.mem_filter, mem_upto, beq_iff_eq]
  omega

def pf (x y : ℕ) (l : List ℕ) : List ℕ := l.filter (fun z => decide (z = x ∨ z = y))

lemma pf_symm (x y : ℕ) (l : List ℕ) : pf x y l = pf y x l := by simp only [pf, or_comm]
lemma pf_app (x y : ℕ) (a b : List ℕ) : pf x y (a ++ b) = pf x y a ++ pf x y b := by
  simp [pf, List.filter_append]

lemma pf_cat (x y : ℕ) (bs : List (List ℕ)) : pf x y (cat bs) = cat (bs.map (pf x y)) := by
  induction bs with | nil => rfl | cons b bs ih => simp [cat, pf_app, ih]

lemma cat_app (a b : List (List ℕ)) : cat (a ++ b) = cat a ++ cat b := by
  induction a with | nil => rfl | cons x xs ih => simp [cat, ih, List.append_assoc]

lemma flt_flt {α : Type*} (p q : α → Bool) (l : List α) :
    (l.filter q).filter p = l.filter (fun z => q z && p z) := by
  induction l with | nil => rfl | cons a as ih => simp only [List.filter]; cases q a <;> simp [List.filter, ih]

lemma flt_congr {α : Type*} {p₁ p₂ : α → Bool} {l : List α} (h : ∀ z ∈ l, p₁ z = p₂ z) :
    l.filter p₁ = l.filter p₂ := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.filter, h a (by simp), ih (fun z hz => h z (by simp [hz]))]

lemma flt_rev {α : Type*} (p : α → Bool) (l : List α) : l.reverse.filter p = (l.filter p).reverse := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.reverse_cons, List.filter_append, ih, List.filter]; cases p a <;> simp

lemma pf_upto_none {x y n : ℕ} (hx : n ≤ x) (hy : n ≤ y) : pf x y (upto n) = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [upto, pf_app, ih (by omega) (by omega)]
    simp [pf, show ¬(n = x ∨ n = y) by omega]

lemma pf_upto_l {x y n : ℕ} (hx : x < n) (hy : n ≤ y) : pf x y (upto n) = [x] := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [upto, pf_app]
    by_cases hxn : x = n
    · rw [hxn, pf_upto_none (le_refl _) (by omega)]; simp [pf]
    · rw [ih (by omega) (by omega)]; simp [pf, show ¬(n = x ∨ n = y) by omega]

lemma pf_upto_both {x y n : ℕ} (hx : x < n) (hy : y < n) (hne : x ≠ y) :
    pf x y (upto n) = if x < y then [x, y] else [y, x] := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [upto, pf_app]
    by_cases hxn : x = n
    · rw [hxn, pf_symm, pf_upto_l (by omega) (le_refl _), if_neg (by omega)]; simp [pf]
    · by_cases hyn : y = n
      · rw [hyn, pf_upto_l (by omega) (le_refl _), if_pos (by omega)]; simp [pf]
      · rw [ih (by omega) (by omega)]; simp [pf, show ¬(n = x ∨ n = y) by omega]

lemma pf_sl (q : ℕ → Bool) {x y : ℕ} (hx : x < 81) (hy : y < 81) (hne : x ≠ y) :
    pf x y (sl q) =
      if q x then (if q y then (if x < y then [x, y] else [y, x]) else [x])
      else (if q y then [y] else []) := by
  unfold pf sl; rw [flt_flt]
  cases hqx : q x <;> cases hqy : q y <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [List.filter_eq_nil_iff]; intro z _
    by_cases zx : z = x
    · rw [zx]; simp [hqx]
    · by_cases zy : z = y
      · rw [zy]; simp [hqy]
      · simp [zx, zy]
  · rw [flt_congr (p₂ := fun z => decide (z = 81 ∨ z = y))]
    · rw [← pf, pf_symm]; exact pf_upto_l hy (le_refl 81)
    · intro z hz; rw [mem_upto] at hz
      by_cases zx : z = x
      · rw [zx]; simp [hqx, hne, show x ≠ 81 by omega]
      · by_cases zy : z = y
        · rw [zy]; simp [hqy]
        · simp [zx, zy, show z ≠ 81 by omega]
  · rw [flt_congr (p₂ := fun z => decide (z = x ∨ z = 81))]
    · exact pf_upto_l hx (le_refl 81)
    · intro z hz; rw [mem_upto] at hz
      by_cases zx : z = x
      · rw [zx]; simp [hqx]
      · by_cases zy : z = y
        · rw [zy]; simp [hqy, hne.symm, show y ≠ 81 by omega]
        · simp [zx, zy, show z ≠ 81 by omega]
  · rw [flt_congr (p₂ := fun z => decide (z = x ∨ z = y))]
    · exact pf_upto_both hx hy hne
    · intro z _
      by_cases zx : z = x
      · rw [zx]; simp [hqx]
      · by_cases zy : z = y
        · rw [zy]; simp [hqy]
        · simp [zx, zy]

lemma pf_sng (v x y : ℕ) : pf x y [v] = if v = x ∨ v = y then [v] else [] := by
  by_cases h : v = x ∨ v = y <;> simp [pf, h]

lemma getD_len {α : Type*} (l₁ : List α) (a : α) (l₂ : List α) (d : α) :
    (l₁ ++ a :: l₂).getD l₁.length d = a := by
  induction l₁ with | nil => simp | cons _ _ ih => exact ih

lemma getD_len1 {α : Type*} (l₁ : List α) (a b : α) (l₂ : List α) (d : α) :
    (l₁ ++ a :: b :: l₂).getD (l₁.length + 1) d = b := by
  induction l₁ with | nil => simp | cons _ _ ih => exact ih

def AltL (l : List ℕ) (d : ℕ) : Prop := ∀ i : ℕ, i + 1 < l.length → l.getD i d ≠ l.getD (i + 1) d

lemma altL_indep (l : List ℕ) (d₁ d₂ : ℕ) : AltL l d₁ ↔ AltL l d₂ := by
  have hg : ∀ (s : List ℕ) (i : ℕ), i < s.length → s.getD i d₁ = s.getD i d₂ := by
    intro s; induction s with
    | nil => intro i hi; simp at hi
    | cons _ _ ih => intro i hi; cases i with | zero => simp | succ j => simp only [List.length_cons] at hi; exact ih j (by omega)
  exact ⟨fun h i hi => by rw [← hg l i (by omega), ← hg l (i + 1) hi]; exact h i hi,
    fun h i hi => by rw [hg l i (by omega), hg l (i + 1) hi]; exact h i hi⟩

inductive Pairs (x y : ℕ) : List ℕ → Prop
  | nil : Pairs x y []
  | cons {l} : Pairs x y l → Pairs x y (x :: y :: l)

lemma pairs_app {x y : ℕ} {a b : List ℕ} (ha : Pairs x y a) (hb : Pairs x y b) : Pairs x y (a ++ b) := by
  induction ha with | nil => simpa | cons _ ih => exact Pairs.cons ih

lemma pairs_cat {x y : ℕ} {bs : List (List ℕ)} (h : ∀ b ∈ bs, Pairs x y b) : Pairs x y (cat bs) := by
  induction bs with | nil => exact Pairs.nil | cons b bs ih => exact pairs_app (h b (by simp)) (ih fun c hc => h c (by simp [hc]))

lemma pairs_alt {x y d : ℕ} {l : List ℕ} (hp : Pairs x y l) (hne : x ≠ y) : AltL l d := by
  induction hp with
  | nil => intro i hi; simp at hi
  | @cons r hr ih =>
    intro i hi; cases i with
    | zero => simpa using hne
    | succ j => cases j with
      | zero => cases hr with | nil => simp at hi | cons _ => simpa using hne.symm
      | succ k => simp only [List.length_cons] at hi; exact ih k (by omega)

lemma not_alt_dup {x y d a : ℕ} {bs : List (List ℕ)} {b m₁ m₂ : List ℕ}
    (hb : b ∈ bs) (hpf : pf x y b = m₁ ++ a :: a :: m₂) : ¬ AltL (pf x y (cat bs)) d := by
  intro h; rw [pf_cat] at h
  obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem hb
  rw [List.map_append, List.map_cons, cat_app, cat, hpf] at h
  have hs : cat (s₁.map (pf x y)) ++ ((m₁ ++ a :: a :: m₂) ++ cat (s₂.map (pf x y))) =
      (cat (s₁.map (pf x y)) ++ m₁) ++ a :: a :: (m₂ ++ cat (s₂.map (pf x y))) := by simp [List.append_assoc]
  rw [hs] at h
  have hne := h (cat (s₁.map (pf x y)) ++ m₁).length (by simp; omega)
  rw [getD_len, getD_len1] at hne; exact hne rfl

def cnt (z : ℕ) (l : List ℕ) : ℕ := (l.filter (· == z)).length
lemma cnt_app (z : ℕ) (a b : List ℕ) : cnt z (a ++ b) = cnt z a + cnt z b := by simp [cnt, List.filter_append]
lemma cnt_rev (z : ℕ) (l : List ℕ) : cnt z l.reverse = cnt z l := by simp [cnt]

lemma pf_len_cnt {x y : ℕ} (hne : x ≠ y) (l : List ℕ) : (pf x y l).length = cnt x l + cnt y l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have h1 : pf x y (a :: as) = (if decide (a = x ∨ a = y) then [a] else []) ++ pf x y as := by
      unfold pf; rw [List.filter_cons]; cases decide (a = x ∨ a = y) <;> rfl
    have h2 : cnt x (a :: as) = (if a == x then 1 else 0) + cnt x as := by
      unfold cnt; rw [List.filter_cons]; cases (a == x) <;> simp [Nat.add_comm]
    have h3 : cnt y (a :: as) = (if a == y then 1 else 0) + cnt y as := by
      unfold cnt; rw [List.filter_cons]; cases (a == y) <;> simp [Nat.add_comm]
    rw [h1, List.length_append, h2, h3, ih]
    by_cases ax : a = x
    · rw [ax]; simp [hne, beq_false_of_ne hne]; omega
    · by_cases ay : a = y
      · rw [ay]; simp [hne.symm, beq_false_of_ne hne.symm]; omega
      · simp [ax, ay, beq_false_of_ne ax, beq_false_of_ne ay]

lemma cnt_sl {q : ℕ → Bool} {z : ℕ} (hz : z < 81) : cnt z (sl q) = if q z then 1 else 0 := by
  unfold cnt sl; rw [flt_flt]
  cases hqz : q z <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro u _
    by_cases uz : u = z
    · rw [uz]; simp [hqz]
    · simp [beq_false_of_ne uz]
  · rw [flt_congr (p₂ := fun u => decide (u = z ∨ u = 81))]
    · rw [← pf, pf_upto_l hz (le_refl 81)]; rfl
    · intro u hu; rw [mem_upto] at hu
      by_cases uz : u = z
      · rw [uz]; simp [hqz]
      · simp [uz, beq_false_of_ne uz, show u ≠ 81 by omega]

lemma cnt_sng {z v : ℕ} : cnt z [v] = if v = z then 1 else 0 := by
  by_cases h : v = z
  · rw [h]; simp [cnt]
  · simp [cnt, beq_false_of_ne h, h]

lemma even_cat_len {x y : ℕ} {bs : List (List ℕ)} (h : ∀ b ∈ bs, ∃ k, (pf x y b).length = 2 * k) :
    ∃ k, (cat (bs.map (pf x y))).length = 2 * k := by
  induction bs with
  | nil => exact ⟨0, rfl⟩
  | cons b bs ih =>
    obtain ⟨k₁, hk₁⟩ := h b (by simp)
    obtain ⟨k₂, hk₂⟩ := ih fun c hc => h c (by simp [hc])
    exact ⟨k₁ + k₂, by simp [cat, hk₁, hk₂]; omega⟩

lemma head_even {x y d a : ℕ} :
    ∀ (k : ℕ) (l₁ l₂ : List ℕ), l₁.length = 2 * k →
      (∀ z ∈ l₁ ++ a :: l₂, z = x ∨ z = y) → AltL (l₁ ++ a :: l₂) d →
      (l₁ ++ a :: l₂).getD 0 d = a
  | 0, l₁, _, hlen, _, _ => by cases l₁ with | nil => simp | cons _ _ => simp at hlen
  | k + 1, l₁, l₂, hlen, hxy, halt => by
    rcases l₁ with _ | ⟨u, _ | ⟨v, r⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · simp only [List.length_cons] at hlen
      have hsub_alt : AltL (r ++ a :: l₂) d := fun i hi => by
        have hstep := halt (i + 2) (by simp only [List.cons_append, List.length_cons]; omega)
        simpa [List.cons_append] using hstep
      have ih := head_even k r l₂ (by omega) (fun z hz => hxy z (by simp [hz])) hsub_alt
      cases ht : r ++ a :: l₂ with
      | nil => have : a ∈ ([] : List ℕ) := ht ▸ (by simp : a ∈ r ++ a :: l₂); simp at this
      | cons w ws =>
        have hwa : w = a := by simpa [ht] using ih
        have hl : (u :: v :: r) ++ a :: l₂ = u :: v :: w :: ws := by simp [List.cons_append, ht]
        have huv : u ≠ v := by simpa [hl] using halt 0 (by rw [hl]; simp)
        have hvw : v ≠ w := by simpa [hl] using halt 1 (by rw [hl]; simp)
        have hu := hxy u (by rw [hl]; simp); have hv := hxy v (by rw [hl]; simp); have hw := hxy w (by rw [hl]; simp)
        simp only [hl, List.getD_cons_zero]; subst hwa
        rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> rcases hw with rfl|rfl <;> first | rfl | contradiction

lemma not_alt_flip {x y d : ℕ} {bs : List (List ℕ)} {b₁ b₂ : List ℕ}
    (hne : x ≠ y) (hev : ∀ b ∈ bs, ∃ k, (pf x y b).length = 2 * k)
    (hb₁ : b₁ ∈ bs) (hp₁ : pf x y b₁ = [x, y]) (hb₂ : b₂ ∈ bs) (hp₂ : pf x y b₂ = [y, x]) :
    ¬ AltL (pf x y (cat bs)) d := by
  intro halt
  have hxy : ∀ z ∈ pf x y (cat bs), z = x ∨ z = y := fun z hz => by
    rw [pf, List.mem_filter, decide_eq_true_eq] at hz; exact hz.2
  have side : ∀ {b p q}, b ∈ bs → pf x y b = [p, q] → (pf x y (cat bs)).getD 0 d = p := by
    intro b p q hb hp
    obtain ⟨s₁, s₂, hs⟩ := List.append_of_mem hb
    have hsub : ∀ c ∈ s₁, ∃ k, (pf x y c).length = 2 * k :=
      fun c hc => hev c (by rw [hs]; exact List.mem_append_left _ hc)
    obtain ⟨k, hk⟩ := even_cat_len hsub
    have hd : pf x y (cat bs) = cat (s₁.map (pf x y)) ++ p :: (q :: cat (s₂.map (pf x y))) := by
      rw [hs, pf_cat, List.map_append, List.map_cons, cat_app, cat, hp]; simp
    rw [hd] at halt hxy ⊢
    exact head_even k _ _ hk hxy halt
  exact hne ((side hb₁ hp₁).symm.trans (side hb₂ hp₂))

lemma even_ge1 {x y : ℕ} (hx : x < 81) (hy : y < 81) (hne : x ≠ y)
    (hx1 : 1 ≤ col x) (hy1 : 1 ≤ col y) : ∀ b ∈ blks, ∃ k, (pf x y b).length = 2 * k := by
  have c0 : ∀ {z v}, z < 81 → col v = 0 → 1 ≤ col z → cnt z (blk0 v) = 2 := by
    intro z v hz hvc hz1
    have hzc := col_lt hz
    have hvz : v ≠ z := fun e => by subst e; omega
    simp only [blk0, cnt_app, cnt_sl hz, cnt_sng, if_neg hvz]
    rcases (show col z = 1 ∨ col z = 2 by omega) with hc | hc <;> cases adjN v z <;> simp [hc]
  have c1 : ∀ {z v}, z < 81 → col v = 1 → 1 ≤ col z → cnt z (blk1 v) = 1 := by
    intro z v hz hvc hz1
    have hzc := col_lt hz
    simp only [blk1, C0, cnt_app, cnt_sl hz, cnt_sng]
    rcases (show col z = 1 ∨ col z = 2 by omega) with hc | hc
    · by_cases hzv : z = v
      · subst hzv; simp [hvc]
      · simp [hc, hzv, Ne.symm hzv]
    · have hvz : v ≠ z := fun e => by subst e; omega
      cases adjN v z <;> simp [hc, hvz]
  have cA : ∀ {z}, z < 81 → 1 ≤ col z → cnt z baseA = 1 := by
    intro z hz hz1; have := col_lt hz
    simp only [baseA, C0, C1, C2, cnt_app, cnt_sl hz]
    rcases (show col z = 1 ∨ col z = 2 by omega) with hc | hc <;> simp [hc]
  have cB : ∀ {z}, z < 81 → 1 ≤ col z → cnt z baseB = 1 := by
    intro z hz hz1; have := col_lt hz
    simp only [baseB, C0, C1, C2, cnt_app, cnt_rev, cnt_sl hz]
    rcases (show col z = 1 ∨ col z = 2 by omega) with hc | hc <;> simp [hc]
  intro b hb; rw [pf_len_cnt hne]
  simp only [blks, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | rfl | rfl
  · have hvc : col v = 0 := by simp only [C0, sl, List.mem_filter, beq_iff_eq] at hv; exact hv.2
    exact ⟨2, by rw [c0 hx hvc hx1, c0 hy hvc hy1]⟩
  · have hvc : col v = 1 := by simp only [C1, sl, List.mem_filter, beq_iff_eq] at hv; exact hv.2
    exact ⟨1, by rw [c1 hx hvc hx1, c1 hy hvc hy1]⟩
  · exact ⟨1, by rw [cA hx hx1, cA hy hy1]⟩
  · exact ⟨1, by rw [cB hx hx1, cB hy hy1]⟩

lemma alt_edge {x y : ℕ} (hx : x < 81) (hy : y < 81) (hadj : adjN x y = true) (hlt : col x < col y) :
    AltL (pf x y wN) x := by
  have hcx := col_lt hx; have hcy := col_lt hy
  have hne : x ≠ y := fun e => by subst e; omega
  have hcol : (col x = 0 ∧ col y = 1) ∨ (col x = 0 ∧ col y = 2) ∨ (col x = 1 ∧ col y = 2) := by omega
  rw [wN, pf_cat]
  apply pairs_alt _ hne; apply pairs_cat
  intro b hb; simp only [List.mem_map] at hb
  rcases hb with ⟨raw, hraw, rfl⟩
  simp only [blks, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hraw
  rcases hraw with (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) | rfl | rfl
  · have hvc : col v = 0 := by simp only [C0, sl, List.mem_filter, beq_iff_eq] at hv; exact hv.2
    suffices pf x y (blk0 v) = [x, y, x, y] by rw [this]; exact Pairs.cons (Pairs.cons Pairs.nil)
    simp only [blk0, pf_app, pf_sl _ hx hy hne, pf_sng]
    rcases hcol with ⟨hx0, hy1⟩ | ⟨hx0, hy2⟩ | ⟨hx1, hy2⟩
    · have hvy : v ≠ y := fun e => by subst e; omega
      by_cases hvx : v = x
      · subst hvx; simp [hx0, hy1, hadj, hvy]
      · cases adjN v y <;> simp [hx0, hy1, hvx, Ne.symm hvx, hvy]
    · have hvy : v ≠ y := fun e => by subst e; omega
      by_cases hvx : v = x
      · subst hvx; simp [hx0, hy2, hadj, hvy]
      · cases adjN v y <;> simp [hx0, hy2, hvx, Ne.symm hvx, hvy]
    · have hvx : v ≠ x := fun e => by subst e; omega
      have hvy : v ≠ y := fun e => by subst e; omega
      cases adjN v x <;> cases adjN v y <;> simp [hx1, hy2, hvx, hvy]
  · have hvc : col v = 1 := by simp only [C1, sl, List.mem_filter, beq_iff_eq] at hv; exact hv.2
    suffices pf x y (blk1 v) = [x, y] by rw [this]; exact Pairs.cons Pairs.nil
    simp only [blk1, C0, pf_app, pf_sl _ hx hy hne, pf_sng]
    rcases hcol with ⟨hx0, hy1⟩ | ⟨hx0, hy2⟩ | ⟨hx1, hy2⟩
    · have hvx : v ≠ x := fun e => by subst e; omega
      by_cases hvy : v = y
      · subst hvy; simp [hx0, hy1, hvx]
      · simp [hx0, hy1, hvx, hvy, Ne.symm hvy]
    · have hvx : v ≠ x := fun e => by subst e; omega
      have hvy : v ≠ y := fun e => by subst e; omega
      cases adjN v y <;> simp [hx0, hy2, hvx, hvy]
    · have hvy : v ≠ y := fun e => by subst e; omega
      by_cases hvx : v = x
      · subst hvx; simp [hx1, hy2, hadj, hvy]
      · cases adjN v y <;> simp [hx1, hy2, hvx, Ne.symm hvx, hvy]
  · suffices pf x y baseA = [x, y] by rw [this]; exact Pairs.cons Pairs.nil
    simp only [baseA, C0, C1, C2, pf_app, pf_sl _ hx hy hne]
    rcases hcol with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  · suffices pf x y baseB = [x, y] by rw [this]; exact Pairs.cons Pairs.nil
    have hr : pf x y C2.reverse = (pf x y C2).reverse := flt_rev _ _
    simp only [baseB, pf_app, hr]; simp only [C0, C1, C2, pf_sl _ hx hy hne]
    rcases hcol with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

lemma not_alt_c0 {x y : ℕ} (hx : x < 81) (hy : y < 81) (hne : x ≠ y)
    (hx0 : col x = 0) (hnadj : adjN x y = false) : ¬ AltL (pf x y wN) x := by
  have hcy := col_lt hy
  have hmem : blk0 x ∈ blks := by
    simp only [blks, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl ⟨x, by simp [C0, sl, mem_upto, hx, hx0], rfl⟩)
  have hpf : pf x y (blk0 x) = [y, x, x, y] ∨ pf x y (blk0 x) = [x, x, y, y] := by
    simp only [blk0, pf_app, pf_sl _ hx hy hne, pf_sng]
    rcases (show col y = 0 ∨ col y = 1 ∨ col y = 2 by omega) with hyc | hyc | hyc
    · left; simp [hx0, hyc, hne, Ne.symm hne]
    · left; simp [hx0, hyc, hnadj, hne]
    · right; simp [hx0, hyc, hnadj, hne]
  rcases hpf with h | h
  · exact not_alt_dup (m₁ := [y]) (m₂ := [y]) (a := x) hmem h
  · exact not_alt_dup (m₁ := []) (m₂ := [y, y]) (a := x) hmem h

lemma not_alt_ge1 {x y : ℕ} (hx : x < 81) (hy : y < 81) (hne : x ≠ y) (hnadj : adjN x y = false)
    (hc : (col x = 1 ∧ col y = 1 ∧ x < y) ∨ (col x = 1 ∧ col y = 2) ∨ (col x = 2 ∧ col y = 2 ∧ x < y)) :
    ¬ AltL (pf x y wN) x := by
  have hx1 : 1 ≤ col x := by rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hy1 : 1 ≤ col y := by rcases hc with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨_, h, _⟩ <;> omega
  have hev := even_ge1 hx hy hne hx1 hy1
  have hmA : baseA ∈ blks := by simp [blks]
  have hmB : baseB ∈ blks := by simp [blks]
  rcases hc with ⟨h1, h2, hxy⟩ | ⟨h1, h2⟩ | ⟨h1, h2, hxy⟩
  · have hm1 : blk1 x ∈ blks := by
      simp only [blks, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨x, by simp [C1, sl, mem_upto, hx, h1], rfl⟩)
    apply not_alt_flip hne hev hmA _ hm1 _
    · simp only [baseA, C0, C1, C2, pf_app, pf_sl _ hx hy hne]; simp [h1, h2, hxy]
    · simp only [blk1, C0, pf_app, pf_sl _ hx hy hne, pf_sng]; simp [h1, h2, Ne.symm hne]
  · have hm1 : blk1 x ∈ blks := by
      simp only [blks, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨x, by simp [C1, sl, mem_upto, hx, h1], rfl⟩)
    apply not_alt_flip hne hev hmA _ hm1 _
    · simp only [baseA, C0, C1, C2, pf_app, pf_sl _ hx hy hne]; simp [h1, h2]
    · simp only [blk1, C0, pf_app, pf_sl _ hx hy hne, pf_sng]; simp [h1, h2, hnadj]
  · apply not_alt_flip hne hev hmA _ hmB _
    · simp [baseA, C0, C1, C2, pf_app, pf_sl _ hx hy hne, h1, h2, hxy]
    · have hr : pf x y C2.reverse = (pf x y C2).reverse := flt_rev _ _
      simp only [baseB, pf_app, hr]; simp [C0, C1, C2, pf_sl _ hx hy hne, h1, h2, hxy]

lemma adjN_iff_alt {x y : ℕ} (hx : x < 81) (hy : y < 81) (hne : x ≠ y) :
    adjN x y = true ↔ AltL (pf x y wN) x := by
  have := col_lt hx; have := col_lt hy
  cases hadj : adjN x y
  · simp only [Bool.false_eq_true, false_iff]
    by_cases hce : col x = col y
    · rcases lt_or_gt_of_ne hne with hxy | hyx
      · by_cases hx0 : col x = 0
        · exact not_alt_c0 hx hy hne hx0 hadj
        · apply not_alt_ge1 hx hy hne hadj
          by_cases hx1 : col x = 1
          · exact Or.inl ⟨hx1, hce ▸ hx1, hxy⟩
          · exact Or.inr (Or.inr ⟨by omega, by omega, hxy⟩)
      · rw [pf_symm, altL_indep _ x y]
        have hadj' : adjN y x = false := by rw [adjN_symm hy hx]; exact hadj
        by_cases hy0 : col y = 0
        · exact not_alt_c0 hy hx hne.symm hy0 hadj'
        · apply not_alt_ge1 hy hx hne.symm hadj'
          by_cases hy1 : col y = 1
          · exact Or.inl ⟨hy1, hce.symm ▸ hy1, hyx⟩
          · exact Or.inr (Or.inr ⟨by omega, by omega, hyx⟩)
    · rcases lt_or_gt_of_ne hce with hlt | hgt
      · by_cases hx0 : col x = 0
        · exact not_alt_c0 hx hy hne hx0 hadj
        · exact not_alt_ge1 hx hy hne hadj (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · rw [pf_symm, altL_indep _ x y]
        have hadj' : adjN y x = false := by rw [adjN_symm hy hx]; exact hadj
        by_cases hy0 : col y = 0
        · exact not_alt_c0 hy hx hne.symm hy0 hadj'
        · exact not_alt_ge1 hy hx hne.symm hadj' (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · simp only [true_iff]
    rcases lt_or_gt_of_ne (adjN_proper hx hy hadj) with hlt | hgt
    · exact alt_edge hx hy hadj hlt
    · rw [pf_symm, altL_indep _ x y]
      exact alt_edge hy hx (by rw [adjN_symm hy hx]; exact hadj) hgt

lemma flt_map_dec [DecidableEq V] (l : List ℕ) (hl : ∀ m ∈ l, m < 81) (u v : V) :
    ((l.map dec).filter (fun z => decide (z = u ∨ z = v))) = (pf (enc u) (enc v) l).map dec := by
  induction l with
  | nil => rfl
  | cons m ms ih =>
    have hm : m < 81 := hl m (by simp)
    have hms := ih (fun z hz => hl z (by simp [hz]))
    have heqv : (dec m = u ∨ dec m = v) ↔ (m = enc u ∨ m = enc v) :=
      ⟨fun h => h.elim (fun e => Or.inl (by rw [← e, enc_dec hm])) (fun e => Or.inr (by rw [← e, enc_dec hm])),
       fun h => h.elim (fun e => Or.inl (e ▸ dec_enc u)) (fun e => Or.inr (e ▸ dec_enc v))⟩
    have hdec : decide (dec m = u ∨ dec m = v) = decide (m = enc u ∨ m = enc v) :=
      decide_eq_decide.mpr heqv
    rw [List.map_cons, List.filter_cons, pf, List.filter_cons, ← pf, hdec]
    cases decide (m = enc u ∨ m = enc v)
    · exact hms
    · exact congrArg (dec m :: ·) hms

lemma getD_map_dec (l : List ℕ) (u : V) (x i : ℕ) (hi : i < l.length) :
    (l.map dec).getD i u = dec (l.getD i x) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons _ _ ih => cases i with | zero => simp | succ j => simp only [List.length_cons] at hi; exact ih j (by omega)

lemma getD_lt_of_all {l : List ℕ} (hl : ∀ m ∈ l, m < 81) {d i : ℕ} (hi : i < l.length) :
    l.getD i d < 81 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons m ms ih =>
    cases i with
    | zero => simpa using hl m (by simp)
    | succ j => simp only [List.length_cons] at hi; exact ih (fun z hz => hl z (by simp [hz])) (by omega)

lemma alt_wV_iff [DecidableEq V] (u v : V) :
    Alternate wV u v ↔ AltL (pf (enc u) (enc v) wN) (enc u) := by
  unfold Alternate AltL wV
  rw [flt_map_dec wN (fun _ hm => wN_lt hm) u v]
  have hl_lt : ∀ m ∈ pf (enc u) (enc v) wN, m < 81 := fun m hm =>
    wN_lt (List.mem_filter.mp hm).1
  dsimp only
  rw [List.length_map]
  constructor <;> intro h i hi
  · have hstep := h i hi
    rw [getD_map_dec _ u (enc u) i (by omega), getD_map_dec _ u (enc u) (i + 1) hi] at hstep
    exact fun e => hstep (congrArg dec e)
  · rw [getD_map_dec _ u (enc u) i (by omega), getD_map_dec _ u (enc u) (i + 1) hi]
    exact fun e => h i hi (dec_inj (getD_lt_of_all hl_lt (by omega)) (getD_lt_of_all hl_lt hi) e)

lemma wordRep_S43 [DecidableEq V] : WordRepresentable (S 4 3) :=
  ⟨wV, fun u => List.mem_map.mpr ⟨enc u, mem_wN (enc u) (enc_lt u), dec_enc u⟩, fun u v huv => by
    have hne : enc u ≠ enc v := fun e => huv (by rw [← dec_enc u, ← dec_enc v, e])
    rw [adj_iff, alt_wV_iff]
    exact adjN_iff_alt (enc_lt u) (enc_lt v) hne⟩

end S43

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2210_14762.main) := fun h =>
  h 4 3 (le_refl 4) (le_refl 3) wordRep_S43
