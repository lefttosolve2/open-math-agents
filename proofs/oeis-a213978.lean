import OMAStatements.S_oeis_a213978

/-!
# Proof of OEIS A213978: asymptotic growth rate of solid standard Young tableaux

We prove that a(n)^(1/n) tends to 256 as n tends to infinity, where a(n) is the number of
solid standard Young tableaux of shape [[n, n, n], [n]].

Strategy:
1. Encode the 4n cells as Fin 4 x Fin n, mapping tableaux injectively to words
   Fin (4n) -> Fin 4. This immediately yields the upper bound a(n) <= 4^(4n) = 256^n.
2. Characterize valid tableaux via balanced words satisfying prefix inequalities
   c(0, t) >= c(1, t) >= c(2, t) and c(0, t) >= c(3, t).
3. For n >= 16, set K = Nat.sqrt n, L = n - 3K, B = L / K, R = L % K, and build an
   injection from B-tuples of balanced words of length 4K into valid tableaux of size 4n
   using a deterministic prefix buffer (3K zeros, 2K ones, K twos) and suffix buffer.
4. Bound the number of balanced words of length 4K from below by 256^K / (4K + 1)^4
   via the elementary factorial inequality K! * K^a <= a! * K^K, and conclude by squeeze.
-/

open Finset Filter Topology OMA.S_oeis_a213978

namespace OMA.P_oeis_a213978

/-- The type of solid standard Young tableaux of shape [[n, n, n], [n]]. -/
abbrev Tableau (n : ℕ) :=
  {f : {x // x ∈ cells n} → Fin (4 * n) //
    Function.Bijective f ∧ ∀ p q : {x // x ∈ cells n}, p.1 < q.1 → f p < f q}

/-- Map (row-index in Fin 4, col in Fin n) to a 3D cell coordinate. -/
def toCell (r : Fin 4) (j : ℕ) : ℕ × ℕ × ℕ :=
  match r with
  | ⟨0, _⟩ => (0, j, 0)
  | ⟨1, _⟩ => (1, j, 0)
  | ⟨2, _⟩ => (2, j, 0)
  | ⟨3, _⟩ => (0, j, 1)

lemma toCell_mem (n : ℕ) (r : Fin 4) (j : Fin n) : toCell r j.1 ∈ cells n := by
  fin_cases r <;> simp [toCell, cells, j.2]

/-- Equivalence between Fin 4 x Fin n and the cells of [[n, n, n], [n]]. -/
def cellEquiv (n : ℕ) : Fin 4 × Fin n ≃ {x // x ∈ cells n} where
  toFun p := ⟨toCell p.1 p.2.1, toCell_mem n p.1 p.2⟩
  invFun := fun ⟨⟨a, b, c⟩, hx⟩ =>
    if h : c = 0 then
      (⟨a, by
        simp only [cells, Finset.mem_union, Finset.mem_product, Finset.mem_range,
          Finset.mem_singleton] at hx
        omega⟩,
       ⟨b, by
        simp only [cells, Finset.mem_union, Finset.mem_product, Finset.mem_range,
          Finset.mem_singleton] at hx
        omega⟩)
    else
      (3,
       ⟨b, by
        simp only [cells, Finset.mem_union, Finset.mem_product, Finset.mem_range,
          Finset.mem_singleton] at hx
        omega⟩)
  left_inv p := by
    rcases p with ⟨r, j⟩
    fin_cases r <;> simp [toCell]
  right_inv x := by
    rcases x with ⟨⟨a, b, c⟩, hx⟩
    simp only [cells, Finset.mem_union, Finset.mem_product, Finset.mem_range,
      Finset.mem_singleton] at hx
    rcases hx with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · subst hc
      interval_cases a <;> simp [toCell]
    · subst ha hc
      simp [toCell]

/-- Two strictly increasing functions Fin n -> α with the same range are equal. -/
lemma eq_of_strictMono_of_range_eq {n : ℕ} {α : Type*} [LinearOrder α]
    {u v : Fin n → α} (hu : StrictMono u) (hv : StrictMono v)
    (hr : Set.range u = Set.range v) : u = v := by
  funext j
  rcases j with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hmem : u ⟨k, hk⟩ ∈ Set.range v := by
      rw [← hr]
      exact ⟨⟨k, hk⟩, rfl⟩
    rcases hmem with ⟨j', hj'⟩
    have h1 : k ≤ j'.1 := by
      by_contra hlt
      push Not at hlt
      have heq := ih j'.1 hlt j'.2
      have : u j' = u ⟨k, hk⟩ := heq.trans hj'
      have hval := congr_arg Fin.val (hu.injective this)
      simp at hval
      omega
    have hle1 : v ⟨k, hk⟩ ≤ u ⟨k, hk⟩ := by
      rw [← hj']
      exact hv.monotone h1
    have hmem2 : v ⟨k, hk⟩ ∈ Set.range u := by
      rw [hr]
      exact ⟨⟨k, hk⟩, rfl⟩
    rcases hmem2 with ⟨j'', hj''⟩
    have h2 : k ≤ j''.1 := by
      by_contra hlt
      push Not at hlt
      have heq := ih j''.1 hlt j''.2
      have : v j'' = v ⟨k, hk⟩ := heq.symm.trans hj''
      have hval := congr_arg Fin.val (hv.injective this)
      simp at hval
      omega
    have hle2 : u ⟨k, hk⟩ ≤ v ⟨k, hk⟩ := by
      rw [← hj'']
      exact hu.monotone h2
    exact le_antisymm hle2 hle1

/-- Extract the row-assignment word Fin (4n) -> Fin 4 from a tableau. -/
noncomputable def wordOfTableau {n : ℕ} (f : Tableau n) : Fin (4 * n) → Fin 4 :=
  fun i => ((cellEquiv n).symm ((Equiv.ofBijective f.1 f.2.1).symm i)).1

lemma toCell_strictMono_col (r : Fin 4) {j₁ j₂ : ℕ} (h : j₁ < j₂) :
    toCell r j₁ < toCell r j₂ := by
  fin_cases r <;> simp [toCell, Prod.lt_iff] <;> omega

lemma wordOfTableau_injective (n : ℕ) : Function.Injective (@wordOfTableau n) := by
  intro f g hfg
  let ef : Fin 4 × Fin n ≃ Fin (4 * n) := (cellEquiv n).trans (Equiv.ofBijective f.1 f.2.1)
  let eg : Fin 4 × Fin n ≃ Fin (4 * n) := (cellEquiv n).trans (Equiv.ofBijective g.1 g.2.1)
  have hsymm : ∀ i : Fin (4 * n), (ef.symm i).1 = (eg.symm i).1 := by
    intro i
    have := congr_fun hfg i
    simpa [wordOfTableau, ef, eg] using this
  have heq : ∀ r : Fin 4, (fun j : Fin n => ef (r, j)) = (fun j : Fin n => eg (r, j)) := by
    intro r
    apply eq_of_strictMono_of_range_eq
    · intro j₁ j₂ hj
      exact f.2.2 _ _ (toCell_strictMono_col r hj)
    · intro j₁ j₂ hj
      exact g.2.2 _ _ (toCell_strictMono_col r hj)
    · ext i
      simp only [Set.mem_range]
      constructor
      · rintro ⟨j, rfl⟩
        refine ⟨(eg.symm (ef (r, j))).2, ?_⟩
        have hr : (eg.symm (ef (r, j))).1 = r := by
          rw [← hsymm (ef (r, j))]
          simp
        calc eg (r, (eg.symm (ef (r, j))).2)
            = eg ((eg.symm (ef (r, j))).1, (eg.symm (ef (r, j))).2) := by rw [hr]
          _ = ef (r, j) := by rw [Prod.mk.eta, Equiv.apply_symm_apply]
      · rintro ⟨j, rfl⟩
        refine ⟨(ef.symm (eg (r, j))).2, ?_⟩
        have hr : (ef.symm (eg (r, j))).1 = r := by
          rw [hsymm (eg (r, j))]
          simp
        calc ef (r, (ef.symm (eg (r, j))).2)
            = ef ((ef.symm (eg (r, j))).1, (ef.symm (eg (r, j))).2) := by rw [hr]
          _ = eg (r, j) := by rw [Prod.mk.eta, Equiv.apply_symm_apply]
  apply Subtype.ext
  funext x
  have hx := congr_fun (heq ((cellEquiv n).symm x).1) ((cellEquiv n).symm x).2
  simpa [ef, eg] using hx

/-- Upper bound: a(n) <= 256^n. -/
lemma a_le_256_pow (n : ℕ) : a n ≤ 256 ^ n := by
  have h1 : a n ≤ Nat.card (Fin (4 * n) → Fin 4) :=
    Nat.card_le_card_of_injective (@wordOfTableau n) (wordOfTableau_injective n)
  have h2 : Nat.card (Fin (4 * n) → Fin 4) = 4 ^ (4 * n) := by
    simp [Nat.card_eq_fintype_card]
  have h3 : 4 ^ (4 * n) = 256 ^ n := by
    rw [pow_mul]
    norm_num
  omega

/-- Balanced word of length 4n: each of the 4 symbols appears n times. -/
abbrev Balanced {n : ℕ} (w : Fin (4 * n) → Fin 4) : Prop :=
  ∀ r : Fin 4, (Finset.univ.filter (fun i => w i = r)).card = n

/-- Prefix count of symbol r strictly before position t. -/
def prefCnt {n : ℕ} (w : Fin (4 * n) → Fin 4) (r : Fin 4) (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin (4 * n) => i.1 < t ∧ w i = r)).card

/-- Prefix validity condition for a word to yield a solid tableau of shape [[n,n,n],[n]]. -/
def PrefixValid {n : ℕ} (w : Fin (4 * n) → Fin 4) : Prop :=
  ∀ t : ℕ,
    prefCnt w 1 t ≤ prefCnt w 0 t ∧
    prefCnt w 2 t ≤ prefCnt w 1 t ∧
    prefCnt w 3 t ≤ prefCnt w 0 t

/-- The j-th position of symbol r in a balanced word w. -/
noncomputable def symPos {n : ℕ} (w : Fin (4 * n) → Fin 4) (hw : Balanced w) (r : Fin 4) :
    Fin n ↪o Fin (4 * n) :=
  (Finset.univ.filter (fun i => w i = r)).orderEmbOfFin (hw r)

lemma word_symPos {n : ℕ} (w : Fin (4 * n) → Fin 4) (hw : Balanced w) (r : Fin 4) (j : Fin n) :
    w (symPos w hw r j) = r := by
  have hmem := Finset.orderEmbOfFin_mem (Finset.univ.filter (fun i => w i = r)) (hw r) j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact hmem

lemma symPos_lt_of_prefCnt_le {n : ℕ} (w : Fin (4 * n) → Fin 4) (hw : Balanced w)
    {r₁ r₂ : Fin 4} (hne : r₁ ≠ r₂)
    (hcnt : ∀ t, prefCnt w r₂ t ≤ prefCnt w r₁ t) (j : Fin n) :
    symPos w hw r₁ j < symPos w hw r₂ j := by
  by_contra hle
  push Not at hle
  have hlt : symPos w hw r₂ j < symPos w hw r₁ j := by
    apply lt_of_le_of_ne hle
    intro heq
    have := congr_arg w heq
    rw [word_symPos w hw, word_symPos w hw] at this
    exact hne this.symm
  let t := (symPos w hw r₂ j).1 + 1
  have hge : j.1 + 1 ≤ prefCnt w r₂ t := by
    let S := Finset.univ.filter (fun k : Fin n => k.1 ≤ j.1)
    have hScard : S.card = j.1 + 1 := by
      have : S = (Finset.range (j.1 + 1)).attach.image
          (fun x => (⟨x.1, by
            have := Finset.mem_range.mp x.2
            omega⟩ : Fin n)) := by
        ext k
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hk
          exact ⟨k.1, by omega, rfl⟩
        · rintro ⟨a, ha, rfl⟩
          simp only
          omega
      rw [this, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        apply Subtype.ext
        simpa using congr_arg Fin.val hab
    rw [← hScard]
    apply Finset.card_le_card_of_injOn (symPos w hw r₂)
    · intro k hk
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, word_symPos]
      have hle' : (symPos w hw r₂ k).1 ≤ (symPos w hw r₂ j).1 :=
        (symPos w hw r₂).monotone (show k ≤ j from hk)
      exact ⟨Nat.lt_succ_of_le hle', trivial⟩
    · intro a _ b _ hab
      exact (symPos w hw r₂).injective hab
  have hle_cnt : prefCnt w r₁ t ≤ j.1 := by
    let T := Finset.univ.filter (fun i : Fin (4 * n) => i.1 < t ∧ w i = r₁)
    let U := Finset.univ.filter (fun k : Fin n => k.1 < j.1)
    have hUcard : U.card = j.1 := by
      have : U = (Finset.range j.1).attach.image
          (fun x => (⟨x.1, by
            have := Finset.mem_range.mp x.2
            omega⟩ : Fin n)) := by
        ext k
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hk
          exact ⟨k.1, hk, rfl⟩
        · rintro ⟨a, ha, rfl⟩
          exact ha
      rw [this, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        apply Subtype.ext
        simpa using congr_arg Fin.val hab
    rw [← hUcard]
    have hsub : T ⊆ U.image (symPos w hw r₁) := by
      intro i hi
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hmem : i ∈ (Finset.univ.filter (fun i => w i = r₁) : Set (Fin (4 * n))) := by
        simp [hi.2]
      rw [← Finset.range_orderEmbOfFin (Finset.univ.filter (fun i => w i = r₁)) (hw r₁)] at hmem
      rcases Set.mem_range.mp hmem with ⟨k, rfl⟩
      simp only [Finset.mem_image, U, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨k, ?_, rfl⟩
      have hklt : symPos w hw r₁ k < symPos w hw r₁ j := by
        calc symPos w hw r₁ k ≤ symPos w hw r₂ j := Nat.lt_succ_iff.mp hi.1
          _ < symPos w hw r₁ j := hlt
      exact (symPos w hw r₁).lt_iff_lt.mp hklt
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have := hcnt t
  omega

/-- Construct a valid tableau from a balanced, prefix-valid word. -/
noncomputable def tableauOfWord {n : ℕ} (w : Fin (4 * n) → Fin 4)
    (hw : Balanced w) (hv : PrefixValid w) : Tableau n := by
  refine ⟨fun p => let q := (cellEquiv n).symm p; symPos w hw q.1 q.2, ?_, ?_⟩
  · have hinj : Function.Injective (fun p : {x // x ∈ cells n} =>
        let q := (cellEquiv n).symm p; symPos w hw q.1 q.2) := by
      intro p₁ p₂ h
      have hr : ((cellEquiv n).symm p₁).1 = ((cellEquiv n).symm p₂).1 := by
        have := congr_arg w h
        rw [word_symPos w hw, word_symPos w hw] at this
        exact this
      have hj : ((cellEquiv n).symm p₁).2 = ((cellEquiv n).symm p₂).2 := by
        have h' : symPos w hw ((cellEquiv n).symm p₁).1 ((cellEquiv n).symm p₁).2 =
            symPos w hw ((cellEquiv n).symm p₁).1 ((cellEquiv n).symm p₂).2 := by
          simpa [hr] using h
        exact (symPos w hw _).injective h'
      have hpair : (cellEquiv n).symm p₁ = (cellEquiv n).symm p₂ := Prod.ext hr hj
      exact (cellEquiv n).symm.injective hpair
    have hcard : Fintype.card {x // x ∈ cells n} = Fintype.card (Fin (4 * n)) := by
      rw [← Fintype.card_congr (cellEquiv n)]
      simp
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩
  · intro p q hpq
    dsimp only
    set a := (cellEquiv n).symm p with ha
    set b := (cellEquiv n).symm q with hb
    have hlt : toCell a.1 a.2.1 < toCell b.1 b.2.1 := by
      have hp : p = cellEquiv n a := ((cellEquiv n).apply_symm_apply p).symm
      have hq : q = cellEquiv n b := ((cellEquiv n).apply_symm_apply q).symm
      rw [hp, hq] at hpq
      exact hpq
    have h01 : ∀ j, symPos w hw 0 j < symPos w hw 1 j :=
      symPos_lt_of_prefCnt_le w hw (by decide) (fun t => (hv t).1)
    have h12 : ∀ j, symPos w hw 1 j < symPos w hw 2 j :=
      symPos_lt_of_prefCnt_le w hw (by decide) (fun t => (hv t).2.1)
    have h03 : ∀ j, symPos w hw 0 j < symPos w hw 3 j :=
      symPos_lt_of_prefCnt_le w hw (by decide) (fun t => (hv t).2.2)
    rcases a with ⟨r₁, j₁⟩
    rcases b with ⟨r₂, j₂⟩
    fin_cases r₁ <;> fin_cases r₂ <;> simp only [toCell, Prod.lt_iff, Prod.le_def] at hlt
    · exact (symPos w hw 0).strictMono (by omega : j₁ < j₂)
    · exact lt_of_lt_of_le (h01 j₁) ((symPos w hw 1).monotone (by omega : j₁ ≤ j₂))
    · exact lt_of_lt_of_le ((h01 j₁).trans (h12 j₁)) ((symPos w hw 2).monotone (by omega : j₁ ≤ j₂))
    · exact lt_of_lt_of_le (h03 j₁) ((symPos w hw 3).monotone (by omega : j₁ ≤ j₂))
    · omega
    · exact (symPos w hw 1).strictMono (by omega : j₁ < j₂)
    · exact lt_of_lt_of_le (h12 j₁) ((symPos w hw 2).monotone (by omega : j₁ ≤ j₂))
    · omega
    · omega
    · omega
    · exact (symPos w hw 2).strictMono (by omega : j₁ < j₂)
    · omega
    · omega
    · omega
    · omega
    · exact (symPos w hw 3).strictMono (by omega : j₁ < j₂)

lemma wordOfTableau_tableauOfWord {n : ℕ} (w : Fin (4 * n) → Fin 4)
    (hw : Balanced w) (hv : PrefixValid w) :
    wordOfTableau (tableauOfWord w hw hv) = w := by
  funext i
  let t := tableauOfWord w hw hv
  let e := Equiv.ofBijective t.1 t.2.1
  have h1 : t.1 (e.symm i) = i := e.apply_symm_apply i
  have h2 : symPos w hw ((cellEquiv n).symm (e.symm i)).1 ((cellEquiv n).symm (e.symm i)).2 = i := h1
  have h3 := congr_arg w h2
  rw [word_symPos w hw] at h3
  exact h3

/-- Balanced words of length 4K. -/
abbrev BalancedWord (K : ℕ) := {u : Fin (4 * K) → Fin 4 // Balanced u}

/-- List-based block-prepend construction of a valid word of length 4n. -/
def mkWordList (K B R : ℕ) (u : Fin B → BalancedWord K) : List (Fin 4) :=
  List.replicate (3 * K) 0 ++
  List.replicate (2 * K) 1 ++
  List.replicate K 2 ++
  ((List.finRange B).flatMap fun b => List.ofFn (u b).1) ++
  List.replicate R 0 ++
  List.replicate (K + R) 1 ++
  List.replicate (2 * K + R) 2 ++
  List.replicate (3 * K + R) 3

lemma count_ofFn_eq {m : ℕ} (u : Fin m → Fin 4) (r : Fin 4) :
    (List.ofFn u).count r = (Finset.univ.filter (fun i : Fin m => u i = r)).card := by
  rw [List.count_eq_countP]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.countP_cons, ih]
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    simp only [beq_iff_eq]
    split_ifs <;> omega

lemma length_flatMap_blocks (K B : ℕ) (u : Fin B → BalancedWord K) :
    ((List.finRange B).flatMap fun b => List.ofFn (u b).1).length = 4 * B * K := by
  rw [List.length_flatMap]
  simp only [List.length_ofFn, List.map_const', List.sum_replicate, List.length_finRange,
    smul_eq_mul]
  ring

lemma mkWordList_length {n K B R : ℕ} (hn : n = 3 * K + B * K + R)
    (u : Fin B → BalancedWord K) :
    (mkWordList K B R u).length = 4 * n := by
  simp only [mkWordList, List.length_append, List.length_replicate, length_flatMap_blocks]
  rw [hn]
  ring

lemma count_flatMap_blocks (K B : ℕ) (u : Fin B → BalancedWord K) (r : Fin 4) :
    (((List.finRange B).flatMap fun b => List.ofFn (u b).1).count r) = B * K := by
  have hgen : ∀ (l : List (Fin B)),
      ((l.flatMap fun b => List.ofFn (u b).1).count r) = l.length * K := by
    intro l
    induction l with
    | nil => simp
    | cons b bs ih =>
      simp only [List.flatMap_cons, List.count_append, List.length_cons, ih, count_ofFn_eq,
        (u b).2 r]
      ring
  rw [hgen, List.length_finRange]

lemma count_take_flatten_bounds (K : ℕ) :
    ∀ (ls : List (List (Fin 4))), (∀ blk ∈ ls, ∀ r : Fin 4, blk.count r = K) →
    ∀ m : ℕ, ∃ b : ℕ, ∀ r : Fin 4,
      b * K ≤ (ls.flatten.take m).count r ∧ (ls.flatten.take m).count r ≤ (b + 1) * K := by
  intro ls hls
  induction ls with
  | nil =>
    intro m
    exact ⟨0, fun r => by simp⟩
  | cons blk rest ih =>
    intro m
    by_cases hm : m ≤ blk.length
    · refine ⟨0, fun r => ?_⟩
      simp only [List.flatten_cons, List.take_append_of_le_length hm, zero_mul, zero_le,
        zero_add, one_mul, true_and]
      have h1 : (blk.take m).count r ≤ blk.count r :=
        (List.take_prefix m blk).sublist.count_le r
      rw [hls blk (by simp) r] at h1
      exact h1
    · push Not at hm
      obtain ⟨b, hb⟩ := ih (fun x hx => hls x (by simp [hx])) (m - blk.length)
      refine ⟨b + 1, fun r => ?_⟩
      rw [List.flatten_cons, List.take_append, List.take_of_length_le (le_of_lt hm),
        List.count_append, hls blk (by simp) r]
      have hbr := hb r
      simp only [add_mul, one_mul] at hbr ⊢
      omega

lemma count_take_replicate (m t : ℕ) (a r : Fin 4) :
    ((List.replicate m a).take t).count r = if a = r then min t m else 0 := by
  rw [List.take_replicate, List.count_replicate]
  by_cases h : a = r <;> simp [h]

/-- Convert a list of length 4n into a function Fin (4n) -> Fin 4. -/
def listToWord {n : ℕ} (l : List (Fin 4)) (hl : l.length = 4 * n) : Fin (4 * n) → Fin 4 :=
  fun i => l.get (i.cast hl.symm)

lemma prefCnt_listToWord {n : ℕ} (l : List (Fin 4)) (hl : l.length = 4 * n) (r : Fin 4) (t : ℕ) :
    prefCnt (listToWord l hl) r t = (l.take t).count r := by
  unfold prefCnt listToWord
  have hlen : (l.take t).length = min t (4 * n) := by
    rw [List.length_take, hl]
  have hofFn : l.take t = List.ofFn (fun i : Fin (min t (4 * n)) =>
      l.get ⟨i.1, by omega⟩) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp [List.getElem_take]
  rw [hofFn, count_ofFn_eq]
  apply Finset.card_bij (fun i _ => ⟨i.1, by
    have hi := Finset.mem_filter.mp (by assumption)
    omega⟩)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2
  · intro a _ b _ hab
    exact Fin.ext (by simpa using congr_arg Fin.val hab)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.1, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by omega, hj⟩

lemma balanced_listToWord {n : ℕ} (l : List (Fin 4)) (hl : l.length = 4 * n)
    (hcnt : ∀ r : Fin 4, l.count r = n) : Balanced (listToWord l hl) := by
  intro r
  have h1 := prefCnt_listToWord l hl r (4 * n)
  rw [← hl, List.take_length, hcnt r] at h1
  unfold prefCnt at h1
  convert h1 using 2
  ext i
  simp [hl]

lemma mkWordList_balanced {n K B R : ℕ} (hn : n = 3 * K + B * K + R)
    (u : Fin B → BalancedWord K) :
    Balanced (listToWord (mkWordList K B R u) (mkWordList_length hn u)) := by
  apply balanced_listToWord
  intro r
  simp only [mkWordList, List.count_append, List.count_replicate, count_flatMap_blocks]
  fin_cases r <;> simp <;> omega

lemma mkWordList_prefixValid {n K B R : ℕ} (hn : n = 3 * K + B * K + R)
    (u : Fin B → BalancedWord K) :
    PrefixValid (listToWord (mkWordList K B R u) (mkWordList_length hn u)) := by
  intro t
  simp only [prefCnt_listToWord]
  set pref := List.replicate (3 * K) (0 : Fin 4) ++ List.replicate (2 * K) 1 ++ List.replicate K 2
  set mid := (List.finRange B).flatMap fun b => List.ofFn (u b).1
  set suff := List.replicate R (0 : Fin 4) ++ List.replicate (K + R) 1 ++
    List.replicate (2 * K + R) 2 ++ List.replicate (3 * K + R) 3
  have hmk : mkWordList K B R u = pref ++ mid ++ suff := by
    simp [mkWordList, pref, mid, suff, List.append_assoc]
  rw [hmk]
  have hpref_len : pref.length = 6 * K := by
    simp [pref]
    omega
  have hmid_len : mid.length = 4 * B * K := length_flatMap_blocks K B u
  have hpref_cnt : ∀ r : Fin 4, pref.count r =
      match r with | ⟨0, _⟩ => 3 * K | ⟨1, _⟩ => 2 * K | ⟨2, _⟩ => K | ⟨3, _⟩ => 0 := by
    intro r
    fin_cases r <;> simp [pref, List.count_replicate]
  have hmid_cnt : ∀ r : Fin 4, mid.count r = B * K := count_flatMap_blocks K B u
  by_cases ht1 : t ≤ 6 * K
  · have htake : (pref ++ mid ++ suff).take t = pref.take t := by
      rw [List.append_assoc, List.take_append_of_le_length (by omega)]
    rw [htake]
    have hpt : ∀ r : Fin 4, (pref.take t).count r =
        (if (0 : Fin 4) = r then min t (3 * K) else 0) +
        (if (1 : Fin 4) = r then min (t - 3 * K) (2 * K) else 0) +
        (if (2 : Fin 4) = r then min (t - 5 * K) K else 0) := by
      intro r
      simp only [pref, List.take_append, List.count_append, List.length_append,
        List.length_replicate, count_take_replicate]
      have : 3 * K + 2 * K = 5 * K := by omega
      rw [this]
    simp only [hpt]
    have h01 : (0 : Fin 4) ≠ 1 := by decide
    have h02 : (0 : Fin 4) ≠ 2 := by decide
    have h03 : (0 : Fin 4) ≠ 3 := by decide
    have h12 : (1 : Fin 4) ≠ 2 := by decide
    have h13 : (1 : Fin 4) ≠ 3 := by decide
    have h23 : (2 : Fin 4) ≠ 3 := by decide
    simp only [h01, h02, h03, h12, h13, h23, h01.symm, h02.symm,
      h12.symm, ↓reduceIte]
    omega
  · push Not at ht1
    by_cases ht2 : t ≤ 6 * K + 4 * B * K
    · have htake : (pref ++ mid ++ suff).take t = pref ++ mid.take (t - 6 * K) := by
        rw [List.take_append_of_le_length (by simp [hpref_len, hmid_len]; omega),
          List.take_append, List.take_of_length_le (by omega), hpref_len]
      rw [htake]
      have hmid_flat : mid = ((List.finRange B).map fun b => List.ofFn (u b).1).flatten := by
        rfl
      obtain ⟨b, hb⟩ := count_take_flatten_bounds K
        ((List.finRange B).map fun b => List.ofFn (u b).1)
        (by
          intro blk hblk r
          simp only [List.mem_map] at hblk
          rcases hblk with ⟨b', _, rfl⟩
          rw [count_ofFn_eq]
          exact (u b').2 r)
        (t - 6 * K)
      rw [← hmid_flat] at hb
      simp only [List.count_append, hpref_cnt]
      have h0 := hb 0
      have h1 := hb 1
      have h2 := hb 2
      have h3 := hb 3
      simp only [add_mul, one_mul] at h0 h1 h2 h3
      omega
    · push Not at ht2
      have htake : (pref ++ mid ++ suff).take t =
          pref ++ mid ++ suff.take (t - (6 * K + 4 * B * K)) := by
        rw [List.take_append, List.take_of_length_le (by simp [hpref_len, hmid_len]; omega)]
        simp [hpref_len, hmid_len]
      rw [htake]
      set s := t - (6 * K + 4 * B * K)
      have hst : ∀ r : Fin 4, (suff.take s).count r =
          (if (0 : Fin 4) = r then min s R else 0) +
          (if (1 : Fin 4) = r then min (s - R) (K + R) else 0) +
          (if (2 : Fin 4) = r then min (s - (K + 2 * R)) (2 * K + R) else 0) +
          (if (3 : Fin 4) = r then min (s - (3 * K + 3 * R)) (3 * K + R) else 0) := by
        intro r
        simp only [suff, List.take_append, List.count_append, List.length_append,
          List.length_replicate, count_take_replicate]
        have h1 : R + (K + R) = K + 2 * R := by omega
        have h2 : K + 2 * R + (2 * K + R) = 3 * K + 3 * R := by omega
        rw [h1, h2]
      simp only [List.count_append, hpref_cnt, hmid_cnt, hst]
      have h01 : (0 : Fin 4) ≠ 1 := by decide
      have h02 : (0 : Fin 4) ≠ 2 := by decide
      have h03 : (0 : Fin 4) ≠ 3 := by decide
      have h12 : (1 : Fin 4) ≠ 2 := by decide
      have h13 : (1 : Fin 4) ≠ 3 := by decide
      have h23 : (2 : Fin 4) ≠ 3 := by decide
      simp only [h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm,
        h12.symm, h13.symm, h23.symm, ↓reduceIte]
      omega

lemma flatten_inj_of_same_length {α : Type*} (m : ℕ) :
    ∀ {l₁ l₂ : List (List α)},
      l₁.length = l₂.length →
      (∀ x ∈ l₁, x.length = m) → (∀ x ∈ l₂, x.length = m) →
      l₁.flatten = l₂.flatten → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ hlen _ _ _
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    intro l₂ hlen h1 h2 heq
    cases l₂ with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.flatten_cons] at heq
      have hxy_len : x.length = y.length := by
        rw [h1 x (by simp), h2 y (by simp)]
      have ⟨hxy, hxsys⟩ := List.append_inj heq hxy_len
      rw [hxy, ih (by simp at hlen; exact hlen)
        (fun a ha => h1 a (by simp [ha]))
        (fun a ha => h2 a (by simp [ha]))
        hxsys]

lemma mkWordList_injective (K B R : ℕ) :
    Function.Injective (mkWordList K B R) := by
  intro u v huv
  simp only [mkWordList, List.append_assoc] at huv
  have h1 := List.append_cancel_left huv
  have h2 := List.append_cancel_left h1
  have h3 := List.append_cancel_left h2
  have h4 : ((List.finRange B).map fun b => List.ofFn (u b).1).flatten =
      ((List.finRange B).map fun b => List.ofFn (v b).1).flatten := by
    have h3' : ((List.finRange B).flatMap fun b => List.ofFn (u b).1) ++
        (List.replicate R (0 : Fin 4) ++ (List.replicate (K + R) 1 ++
          (List.replicate (2 * K + R) 2 ++ List.replicate (3 * K + R) 3))) =
        ((List.finRange B).flatMap fun b => List.ofFn (v b).1) ++
        (List.replicate R (0 : Fin 4) ++ (List.replicate (K + R) 1 ++
          (List.replicate (2 * K + R) 2 ++ List.replicate (3 * K + R) 3))) := by
      simpa only [List.append_assoc] using h3
    exact List.append_cancel_right h3'
  have h5 := flatten_inj_of_same_length (4 * K)
    (by simp)
    (by intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨b, _, rfl⟩; simp)
    (by intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨b, _, rfl⟩; simp)
    h4
  funext b
  apply Subtype.ext
  have hb : List.ofFn (u b).1 = List.ofFn (v b).1 := by
    have hget := congr_arg (fun l => l[b.1]?) h5
    simpa [b.2] using hget
  exact List.ofFn_injective hb

lemma a_ge_balanced_pow {n K B R : ℕ} (hn : n = 3 * K + B * K + R) :
    (Fintype.card (BalancedWord K)) ^ B ≤ a n := by
  let φ : (Fin B → BalancedWord K) → Tableau n := fun u =>
    tableauOfWord
      (listToWord (mkWordList K B R u) (mkWordList_length hn u))
      (mkWordList_balanced hn u)
      (mkWordList_prefixValid hn u)
  have hinj : Function.Injective φ := by
    intro u v huv
    have hw := congr_arg wordOfTableau huv
    simp only [φ, wordOfTableau_tableauOfWord] at hw
    have hl : mkWordList K B R u = mkWordList K B R v := by
      apply List.ext_getElem
      · rw [mkWordList_length hn u, mkWordList_length hn v]
      · intro i hi1 hi2
        have hlt : i < 4 * n := by rwa [mkWordList_length hn u] at hi1
        have := congr_fun hw ⟨i, hlt⟩
        simpa [listToWord] using this
    exact mkWordList_injective K B R hl
  have hle : Nat.card (Fin B → BalancedWord K) ≤ a n :=
    Nat.card_le_card_of_injective φ hinj
  simpa [Nat.card_eq_fintype_card] using hle

/-- Elementary factorial inequality: K! * K^a <= a! * K^K for all a, K. -/
lemma factorial_mul_pow_le (a K : ℕ) : K.factorial * K ^ a ≤ a.factorial * K ^ K := by
  by_cases h : a ≤ K
  · have haux : ∀ d : ℕ, a + d ≤ K → (a + d).factorial ≤ a.factorial * K ^ d := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ]
        have h1 := ih (by omega)
        calc (a + d + 1) * (a + d).factorial
            ≤ K * (a.factorial * K ^ d) := Nat.mul_le_mul hd h1
          _ = a.factorial * (K ^ d * K) := by ring
    have h1 := haux (K - a) (by omega)
    rw [Nat.add_sub_cancel' h] at h1
    calc K.factorial * K ^ a
        ≤ (a.factorial * K ^ (K - a)) * K ^ a := Nat.mul_le_mul_right _ h1
      _ = a.factorial * (K ^ (K - a) * K ^ a) := by ring
      _ = a.factorial * K ^ K := by rw [← pow_add, Nat.sub_add_cancel h]
  · push Not at h
    have haux : ∀ d : ℕ, K.factorial * K ^ d ≤ (K + d).factorial := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ]
        calc K.factorial * (K ^ d * K)
            = K * (K.factorial * K ^ d) := by ring
          _ ≤ (K + d + 1) * (K + d).factorial := Nat.mul_le_mul (by omega) ih
    have h1 := haux (a - K)
    rw [Nat.add_sub_cancel' (le_of_lt h)] at h1
    calc K.factorial * K ^ a
        = (K.factorial * K ^ (a - K)) * K ^ K := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (le_of_lt h)]
      _ ≤ a.factorial * K ^ K := Nat.mul_le_mul_right _ h1

lemma factorial_pow_four_le {a b c d K : ℕ} (h : a + b + c + d = 4 * K) :
    K.factorial ^ 4 ≤ a.factorial * b.factorial * c.factorial * d.factorial := by
  by_cases hK : K = 0
  · subst hK
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    have hd : d = 0 := by omega
    subst ha hb hc hd
    simp
  · have hpos : 0 < K ^ (4 * K) := pow_pos (Nat.pos_of_ne_zero hK) _
    apply Nat.le_of_mul_le_mul_right _ hpos
    have h1 := factorial_mul_pow_le a K
    have h2 := factorial_mul_pow_le b K
    have h3 := factorial_mul_pow_le c K
    have h4 := factorial_mul_pow_le d K
    have hmul : (K.factorial * K ^ a) * (K.factorial * K ^ b) *
        (K.factorial * K ^ c) * (K.factorial * K ^ d) ≤
        (a.factorial * K ^ K) * (b.factorial * K ^ K) *
        (c.factorial * K ^ K) * (d.factorial * K ^ K) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
    have hlhs : (K.factorial * K ^ a) * (K.factorial * K ^ b) *
        (K.factorial * K ^ c) * (K.factorial * K ^ d) =
        K.factorial ^ 4 * K ^ (4 * K) := by
      have : K ^ a * K ^ b * K ^ c * K ^ d = K ^ (4 * K) := by
        rw [← pow_add, ← pow_add, ← pow_add, h]
      calc (K.factorial * K ^ a) * (K.factorial * K ^ b) *
            (K.factorial * K ^ c) * (K.factorial * K ^ d)
          = K.factorial ^ 4 * (K ^ a * K ^ b * K ^ c * K ^ d) := by ring
        _ = K.factorial ^ 4 * K ^ (4 * K) := by rw [this]
    have hrhs : (a.factorial * K ^ K) * (b.factorial * K ^ K) *
        (c.factorial * K ^ K) * (d.factorial * K ^ K) =
        a.factorial * b.factorial * c.factorial * d.factorial * K ^ (4 * K) := by
      have : K ^ K * K ^ K * K ^ K * K ^ K = K ^ (4 * K) := by
        rw [← pow_add, ← pow_add, ← pow_add]
        congr 1
        omega
      calc (a.factorial * K ^ K) * (b.factorial * K ^ K) *
            (c.factorial * K ^ K) * (d.factorial * K ^ K)
          = a.factorial * b.factorial * c.factorial * d.factorial *
            (K ^ K * K ^ K * K ^ K * K ^ K) := by ring
        _ = a.factorial * b.factorial * c.factorial * d.factorial * K ^ (4 * K) := by rw [this]
    rw [hlhs, hrhs] at hmul
    exact hmul

/-- Words of length 4K with prescribed symbol counts p. -/
abbrev WordProfile (K : ℕ) (p : Fin 4 → ℕ) :=
  {w : Fin (4 * K) → Fin 4 // ∀ r : Fin 4, (Finset.univ.filter (fun i => w i = r)).card = p r}

lemma card_wordProfile_mul_prod_factorial (K : ℕ) (p : Fin 4 → ℕ)
    (hne : Nonempty (WordProfile K p)) :
    Fintype.card (WordProfile K p) * ∏ r : Fin 4, (p r).factorial = (4 * K).factorial := by
  obtain ⟨w₀⟩ := hne
  let act : Equiv.Perm (Fin (4 * K)) → WordProfile K p := fun σ =>
    ⟨fun i => w₀.1 (σ i), fun r => by
      have := w₀.2 r
      rw [← this]
      apply Finset.card_bij (fun i _ => σ i)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro a _ b _ hab
        exact σ.injective hab
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
        simp [hj]⟩
  have hfiber : ∀ w : WordProfile K p,
      Fintype.card {σ : Equiv.Perm (Fin (4 * K)) // act σ = w} =
        ∏ r : Fin 4, (p r).factorial := by
    intro w
    let e : {σ : Equiv.Perm (Fin (4 * K)) // act σ = w} ≃
        (∀ r : Fin 4, {i : Fin (4 * K) // w.1 i = r} ≃ {j : Fin (4 * K) // w₀.1 j = r}) :=
      { toFun := fun ⟨σ, hσ⟩ r =>
          { toFun := fun ⟨i, hi⟩ => ⟨σ i, by
              have h := congr_fun (congr_arg Subtype.val hσ) i
              simpa [act, hi] using h⟩
            invFun := fun ⟨j, hj⟩ => ⟨σ.symm j, by
              have h := congr_fun (congr_arg Subtype.val hσ) (σ.symm j)
              simpa [act, hj] using h.symm⟩
            left_inv := fun ⟨i, _⟩ => by ext; simp
            right_inv := fun ⟨j, _⟩ => by ext; simp }
        invFun := fun f =>
          ⟨{ toFun := fun i => (f (w.1 i) ⟨i, rfl⟩).1
             invFun := fun j => ((f (w₀.1 j)).symm ⟨j, rfl⟩).1
             left_inv := fun i => by
               dsimp only
               have hcast : ∀ (r₁ r₂ : Fin 4) (h : r₁ = r₂) (j : Fin (4 * K))
                   (hj₁ : w₀.1 j = r₁) (hj₂ : w₀.1 j = r₂),
                   ((f r₁).symm ⟨j, hj₁⟩).1 = ((f r₂).symm ⟨j, hj₂⟩).1 := by
                 rintro r _ rfl j hj₁ hj₂
                 rfl
               have h1 : w₀.1 (f (w.1 i) ⟨i, rfl⟩).1 = w.1 i := (f (w.1 i) ⟨i, rfl⟩).2
               rw [hcast _ _ h1 _ rfl h1]
               have h2 : (⟨(f (w.1 i) ⟨i, rfl⟩).1, h1⟩ : {j // w₀.1 j = w.1 i}) =
                   f (w.1 i) ⟨i, rfl⟩ := rfl
               rw [h2, Equiv.symm_apply_apply]
             right_inv := fun j => by
               dsimp only
               have hcast : ∀ (r₁ r₂ : Fin 4) (h : r₁ = r₂) (i : Fin (4 * K))
                   (hi₁ : w.1 i = r₁) (hi₂ : w.1 i = r₂),
                   (f r₁ ⟨i, hi₁⟩).1 = (f r₂ ⟨i, hi₂⟩).1 := by
                 rintro r _ rfl i hi₁ hi₂
                 rfl
               have h1 : w.1 ((f (w₀.1 j)).symm ⟨j, rfl⟩).1 = w₀.1 j :=
                 ((f (w₀.1 j)).symm ⟨j, rfl⟩).2
               rw [hcast _ _ h1 _ rfl h1]
               have h2 : (⟨((f (w₀.1 j)).symm ⟨j, rfl⟩).1, h1⟩ : {i // w.1 i = w₀.1 j}) =
                   (f (w₀.1 j)).symm ⟨j, rfl⟩ := rfl
               rw [h2, Equiv.apply_symm_apply] },
           by
             apply Subtype.ext
             funext i
             exact (f (w.1 i) ⟨i, rfl⟩).2⟩
        left_inv := fun ⟨σ, hσ⟩ => by
          apply Subtype.ext
          ext i
          rfl
        right_inv := fun f => by
          funext r
          ext ⟨i, hi⟩
          subst hi
          rfl }
    rw [Fintype.card_congr e, Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro r _
    have hc1 : Fintype.card {i : Fin (4 * K) // w.1 i = r} = p r := by
      rw [Fintype.card_subtype]
      exact w.2 r
    have hc2 : Fintype.card {j : Fin (4 * K) // w₀.1 j = r} = p r := by
      rw [Fintype.card_subtype]
      exact w₀.2 r
    have heq : {i : Fin (4 * K) // w.1 i = r} ≃ {j : Fin (4 * K) // w₀.1 j = r} :=
      Fintype.equivOfCardEq (hc1.trans hc2.symm)
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) heq.symm),
      Fintype.card_perm, hc1]
  have hsum : (Finset.univ : Finset (Equiv.Perm (Fin (4 * K)))).card =
      ∑ w : WordProfile K p, (Finset.univ.filter (fun σ : Equiv.Perm (Fin (4 * K)) => act σ = w)).card := by
    simpa using Finset.card_eq_sum_card_fiberwise (f := act)
      (s := (Finset.univ : Finset (Equiv.Perm (Fin (4 * K)))))
      (t := (Finset.univ : Finset (WordProfile K p)))
      (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsum
  rw [hsum]
  calc Fintype.card (WordProfile K p) * ∏ r : Fin 4, (p r).factorial
      = ∑ _w : WordProfile K p, ∏ r : Fin 4, (p r).factorial := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = ∑ w : WordProfile K p, (Finset.univ.filter (fun σ => act σ = w)).card := by
        apply Finset.sum_congr rfl
        intro w _
        rw [← hfiber w, Fintype.card_subtype]

lemma balancedWord_nonempty (K : ℕ) : Nonempty (BalancedWord K) := by
  let l : List (Fin 4) :=
    List.replicate K 0 ++ List.replicate K 1 ++ List.replicate K 2 ++ List.replicate K 3
  have hl : l.length = 4 * K := by
    simp [l]
    omega
  refine ⟨⟨listToWord l hl, balanced_listToWord l hl (fun r => ?_)⟩⟩
  fin_cases r <;> simp [l, List.count_replicate]

lemma card_balancedWord_lower_bound (K : ℕ) :
    256 ^ K ≤ (4 * K + 1) ^ 4 * Fintype.card (BalancedWord K) := by
  let prof : (Fin (4 * K) → Fin 4) → (Fin 4 → Fin (4 * K + 1)) := fun w r =>
    ⟨(Finset.univ.filter (fun i => w i = r)).card, by
      have hle := Finset.card_filter_le (Finset.univ : Finset (Fin (4 * K))) (fun i => w i = r)
      simp at hle
      omega⟩
  have h256 : 256 ^ K = Fintype.card (Fin (4 * K) → Fin 4) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]
    norm_num
  have hsum : Fintype.card (Fin (4 * K) → Fin 4) =
      ∑ p : Fin 4 → Fin (4 * K + 1), (Finset.univ.filter (fun w => prof w = p)).card := by
    simpa [Finset.card_univ] using Finset.card_eq_sum_card_fiberwise (f := prof)
      (s := (Finset.univ : Finset (Fin (4 * K) → Fin 4)))
      (t := (Finset.univ : Finset (Fin 4 → Fin (4 * K + 1))))
      (fun _ _ => Finset.mem_univ _)
  rw [h256, hsum]
  have hle_each : ∀ p : Fin 4 → Fin (4 * K + 1),
      (Finset.univ.filter (fun w => prof w = p)).card ≤ Fintype.card (BalancedWord K) := by
    intro p
    let pNat : Fin 4 → ℕ := fun r => (p r).1
    have hcard_eq : (Finset.univ.filter (fun w => prof w = p)).card =
        Fintype.card (WordProfile K pNat) := by
      rw [← Fintype.card_subtype]
      apply Fintype.card_congr
      refine
        { toFun := fun ⟨w, hw⟩ => ⟨w, fun r => by
            have := congr_arg Fin.val (congr_fun hw r)
            simpa [prof, pNat] using this⟩
          invFun := fun ⟨w, hw⟩ => ⟨w, by
            funext r
            apply Fin.ext
            simpa [prof, pNat] using hw r⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [hcard_eq]
    by_cases hne : Nonempty (WordProfile K pNat)
    · obtain ⟨w⟩ := hne
      have hsum_p : pNat 0 + pNat 1 + pNat 2 + pNat 3 = 4 * K := by
        have hpart : ∑ r : Fin 4, (Finset.univ.filter (fun i : Fin (4 * K) => w.1 i = r)).card =
            4 * K := by
          have := Finset.card_eq_sum_card_fiberwise (f := w.1)
            (s := (Finset.univ : Finset (Fin (4 * K))))
            (t := (Finset.univ : Finset (Fin 4)))
            (fun _ _ => Finset.mem_univ _)
          simpa using this.symm
        simp only [w.2] at hpart
        rw [Fin.sum_univ_four] at hpart
        omega
      have hfac := factorial_pow_four_le hsum_p
      have h1 := card_wordProfile_mul_prod_factorial K pNat ⟨w⟩
      have h2 := card_wordProfile_mul_prod_factorial K (fun _ => K) (balancedWord_nonempty K)
      have hprod_bal : (∏ _r : Fin 4, K.factorial) = K.factorial ^ 4 := by
        simp
      have hprod_p : (∏ r : Fin 4, (pNat r).factorial) =
          (pNat 0).factorial * (pNat 1).factorial * (pNat 2).factorial * (pNat 3).factorial := by
        rw [Fin.prod_univ_four]
      rw [hprod_bal] at h2
      rw [hprod_p] at h1
      have hpos : 0 < K.factorial ^ 4 := pow_pos (Nat.factorial_pos K) 4
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc Fintype.card (WordProfile K pNat) * K.factorial ^ 4
          ≤ Fintype.card (WordProfile K pNat) *
            ((pNat 0).factorial * (pNat 1).factorial * (pNat 2).factorial * (pNat 3).factorial) :=
            Nat.mul_le_mul_left _ hfac
        _ = (4 * K).factorial := h1
        _ = Fintype.card (BalancedWord K) * K.factorial ^ 4 := h2.symm
    · have hzero : Fintype.card (WordProfile K pNat) = 0 :=
        Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
      omega
  calc ∑ p : Fin 4 → Fin (4 * K + 1), (Finset.univ.filter (fun w => prof w = p)).card
      ≤ ∑ _p : Fin 4 → Fin (4 * K + 1), Fintype.card (BalancedWord K) :=
        Finset.sum_le_sum (fun p _ => hle_each p)
    _ = (4 * K + 1) ^ 4 * Fintype.card (BalancedWord K) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, smul_eq_mul]

/-- Lower bound for (a n)^(1/n) for n >= 16. -/
lemma lower_bound_rpow {n : ℕ} (hn : 16 ≤ n) :
    let K := Nat.sqrt n
    let B := (n - 3 * K) / K
    (256 : ℝ) ^ ((B * K : ℝ) / (n : ℝ)) / (4 * (K : ℝ) + 1) ^ ((4 * (B : ℝ)) / (n : ℝ)) ≤
      ((a n : ℝ)) ^ (1 / (n : ℝ)) := by
  intro K B
  have hK4 : 4 ≤ K := by
    change 4 ≤ Nat.sqrt n
    rw [Nat.le_sqrt]
    omega
  have hKsq : K * K ≤ n := Nat.sqrt_le n
  have h3K : 3 * K < n := by nlinarith
  let R := (n - 3 * K) % K
  have hdecomp : n = 3 * K + B * K + R := by
    have hdiv := Nat.div_add_mod (n - 3 * K) K
    have : B * K + R = n - 3 * K := by
      dsimp only [B, R]
      linarith [mul_comm K ((n - 3 * K) / K)]
    omega
  have ha_ge : (Fintype.card (BalancedWord K)) ^ B ≤ a n := a_ge_balanced_pow hdecomp
  have hbal : (256 : ℝ) ^ K ≤ (4 * (K : ℝ) + 1) ^ 4 * (Fintype.card (BalancedWord K) : ℝ) := by
    exact_mod_cast card_balancedWord_lower_bound K
  have hpos_den : (0 : ℝ) < (4 * (K : ℝ) + 1) := by positivity
  have hbal_div : (256 : ℝ) ^ K / (4 * (K : ℝ) + 1) ^ 4 ≤ (Fintype.card (BalancedWord K) : ℝ) := by
    rw [div_le_iff₀ (pow_pos hpos_den 4)]
    linarith
  have ha_real : ((256 : ℝ) ^ K / (4 * (K : ℝ) + 1) ^ 4) ^ B ≤ (a n : ℝ) := by
    calc ((256 : ℝ) ^ K / (4 * (K : ℝ) + 1) ^ 4) ^ B
        ≤ (Fintype.card (BalancedWord K) : ℝ) ^ B :=
          pow_le_pow_left₀ (by positivity) hbal_div B
      _ ≤ (a n : ℝ) := by exact_mod_cast ha_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hrpow := Real.rpow_le_rpow (by positivity) ha_real (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  have hlhs : (((256 : ℝ) ^ K / (4 * (K : ℝ) + 1) ^ 4) ^ B) ^ (1 / (n : ℝ)) =
      (256 : ℝ) ^ ((B * K : ℝ) / (n : ℝ)) / (4 * (K : ℝ) + 1) ^ ((4 * (B : ℝ)) / (n : ℝ)) := by
    rw [div_pow, ← pow_mul, ← pow_mul, Real.div_rpow (by positivity) (by positivity)]
    congr 1
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      push_cast
      ring
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      push_cast
      ring
  rw [← hlhs]
  exact hrpow

lemma tendsto_nat_sqrt_atTop : Tendsto (fun n : ℕ => (Nat.sqrt n : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨m, hm⟩ := exists_nat_gt b
  refine ⟨m * m, fun n hn => ?_⟩
  have h1 : m ≤ Nat.sqrt n := (Nat.le_sqrt).mpr hn
  have h2 : (m : ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast h1
  linarith

lemma tendsto_bk_div_n :
    Tendsto (fun n : ℕ => (((n - 3 * Nat.sqrt n) / Nat.sqrt n : ℕ) * (Nat.sqrt n : ℝ)) / (n : ℝ))
      atTop (nhds 1) := by
  have hinv : Tendsto (fun n : ℕ => 1 - 4 / (Nat.sqrt n : ℝ)) atTop (nhds 1) := by
    have h0 : Tendsto (fun n : ℕ => 4 / (Nat.sqrt n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_nat_sqrt_atTop
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 16] with n hn
    set K := Nat.sqrt n
    have hK4 : 4 ≤ K := (Nat.le_sqrt).mpr (by omega)
    have hKsq : K * K ≤ n := Nat.sqrt_le n
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hmod : (n - 3 * K) % K < K := Nat.mod_lt _ (by omega)
    have hdiv := Nat.div_add_mod (n - 3 * K) K
    have hBK_ge : n - 4 * K ≤ ((n - 3 * K) / K) * K := by
      have : ((n - 3 * K) / K) * K + (n - 3 * K) % K = n - 3 * K := by
        linarith [mul_comm K ((n - 3 * K) / K)]
      omega
    have hBK_real : (n : ℝ) - 4 * (K : ℝ) ≤ (((n - 3 * K) / K : ℕ) : ℝ) * (K : ℝ) := by
      have h4K : 4 * K ≤ n := by nlinarith
      have : ((n - 4 * K : ℕ) : ℝ) ≤ ((((n - 3 * K) / K) * K : ℕ) : ℝ) := by
        exact_mod_cast hBK_ge
      rw [Nat.cast_sub h4K, Nat.cast_mul, Nat.cast_mul] at this
      simpa using this
    have hKn : (K : ℝ) / (n : ℝ) ≤ 1 / (K : ℝ) := by
      rw [div_le_div_iff₀ hnpos hKpos]
      have : (K : ℝ) * (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hKsq
      linarith
    have h4Kn : 4 * ((K : ℝ) / (n : ℝ)) ≤ 4 / (K : ℝ) := by
      rw [show (4 : ℝ) / (K : ℝ) = 4 * (1 / (K : ℝ)) by ring]
      linarith
    calc 1 - 4 / (K : ℝ)
        ≤ 1 - 4 * ((K : ℝ) / (n : ℝ)) := by linarith
      _ = ((n : ℝ) - 4 * (K : ℝ)) / (n : ℝ) := by field_simp
      _ ≤ (((n - 3 * K) / K : ℕ) * (K : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hBK_real (le_of_lt hnpos)
  · filter_upwards [eventually_ge_atTop 16] with n hn
    set K := Nat.sqrt n
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hBK_le : ((n - 3 * K) / K) * K ≤ n := by
      calc ((n - 3 * K) / K) * K ≤ n - 3 * K := Nat.div_mul_le_self _ _
        _ ≤ n := Nat.sub_le _ _
    have hBK_real : (((n - 3 * K) / K : ℕ) : ℝ) * (K : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hBK_le
    rw [div_le_one hnpos]
    exact hBK_real

lemma tendsto_denom_to_one :
    Tendsto (fun n : ℕ =>
      (4 * (Nat.sqrt n : ℝ) + 1) ^ ((4 * (((n - 3 * Nat.sqrt n) / Nat.sqrt n : ℕ) : ℝ)) / (n : ℝ)))
      atTop (nhds 1) := by
  have hupper : Tendsto (fun n : ℕ => Real.exp (24 / Real.sqrt (Nat.sqrt n : ℝ))) atTop (nhds 1) := by
    have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (Nat.sqrt n : ℝ)) atTop atTop :=
      (tendsto_atTop_atTop.mpr fun b => ⟨b ^ 2, fun x hx => by
        by_cases hb : b ≤ 0
        · exact le_trans hb (Real.sqrt_nonneg x)
        · push Not at hb
          exact Real.le_sqrt_of_sq_le hx⟩).comp tendsto_nat_sqrt_atTop
    have h0 : Tendsto (fun n : ℕ => 24 / Real.sqrt (Nat.sqrt n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsqrt
    have hexp := (Real.continuous_exp.tendsto 0).comp h0
    simpa [Function.comp_def] using hexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 16] with n hn
    exact Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt n)]) (by positivity)
  · filter_upwards [eventually_ge_atTop 16] with n hn
    set K := Nat.sqrt n
    set B := (n - 3 * K) / K
    have hK4 : 4 ≤ K := (Nat.le_sqrt).mpr (by omega)
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hbase : (0 : ℝ) < 4 * (K : ℝ) + 1 := by positivity
    rw [Real.rpow_def_of_pos hbase]
    apply Real.exp_le_exp.mpr
    have hBK_le : (B : ℝ) * (K : ℝ) ≤ (n : ℝ) := by
      have : B * K ≤ n := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
      exact_mod_cast this
    have hBn : (4 * (B : ℝ)) / (n : ℝ) ≤ 4 / (K : ℝ) := by
      rw [div_le_div_iff₀ hnpos hKpos]
      linarith
    have hlog_nonneg : 0 ≤ Real.log (4 * (K : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (4 * (K : ℝ) + 1) ≤ 6 * Real.sqrt (K : ℝ) := by
      have h1 : Real.log (4 * (K : ℝ) + 1) = 2 * Real.log (Real.sqrt (4 * (K : ℝ) + 1)) := by
        rw [Real.log_sqrt (le_of_lt hbase)]
        ring
      have h2 : Real.log (Real.sqrt (4 * (K : ℝ) + 1)) ≤ Real.sqrt (4 * (K : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hbase)
      have h3 : Real.sqrt (4 * (K : ℝ) + 1) ≤ 3 * Real.sqrt (K : ℝ) := by
        have h9 : 4 * (K : ℝ) + 1 ≤ 9 * (K : ℝ) := by
          have : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK4
          linarith
        calc Real.sqrt (4 * (K : ℝ) + 1)
            ≤ Real.sqrt (9 * (K : ℝ)) := Real.sqrt_le_sqrt h9
          _ = Real.sqrt 9 * Real.sqrt (K : ℝ) := Real.sqrt_mul (by norm_num) _
          _ = 3 * Real.sqrt (K : ℝ) := by
              have : Real.sqrt 9 = 3 := by
                rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              rw [this]
      linarith
    calc Real.log (4 * (K : ℝ) + 1) * ((4 * (B : ℝ)) / (n : ℝ))
        ≤ Real.log (4 * (K : ℝ) + 1) * (4 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hBn hlog_nonneg
      _ ≤ (6 * Real.sqrt (K : ℝ)) * (4 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_right hlog_le (by positivity)
      _ = 24 / Real.sqrt (K : ℝ) := by
          have hsq : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) :=
            Real.mul_self_sqrt (le_of_lt hKpos)
          have hsq_pos : (0 : ℝ) < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hKpos
          field_simp
          linarith

end OMA.P_oeis_a213978

theorem OMA.solution : type_of% @OMA.S_oeis_a213978.main := by
  have hlower : Tendsto (fun n : ℕ =>
      (256 : ℝ) ^ ((((n - 3 * Nat.sqrt n) / Nat.sqrt n : ℕ) * (Nat.sqrt n : ℝ)) / (n : ℝ)) /
      (4 * (Nat.sqrt n : ℝ) + 1) ^ ((4 * (((n - 3 * Nat.sqrt n) / Nat.sqrt n : ℕ) : ℝ)) / (n : ℝ)))
      atTop (nhds 256) := by
    have hnum : Tendsto (fun n : ℕ =>
        (256 : ℝ) ^ ((((n - 3 * Nat.sqrt n) / Nat.sqrt n : ℕ) * (Nat.sqrt n : ℝ)) / (n : ℝ)))
        atTop (nhds 256) := by
      have hc := (Real.continuousAt_const_rpow (by norm_num : (256 : ℝ) ≠ 0)).tendsto.comp
        OMA.P_oeis_a213978.tendsto_bk_div_n
      simpa [Function.comp_def] using hc
    have hdiv := hnum.div OMA.P_oeis_a213978.tendsto_denom_to_one (by norm_num)
    simpa [Pi.div_def] using hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 16] with n hn
    exact OMA.P_oeis_a213978.lower_bound_rpow hn
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : (OMA.S_oeis_a213978.a n : ℝ) ≤ (256 : ℝ) ^ n := by
      exact_mod_cast OMA.P_oeis_a213978.a_le_256_pow n
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    calc ((OMA.S_oeis_a213978.a n : ℝ)) ^ (1 / (n : ℝ))
        ≤ ((256 : ℝ) ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = 256 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          simp [hn_ne]
