import Mathlib

/-!
# Erdős–Szekeres monotone subsequence theorem

Developed generically for a decidable "extensible" relation `R : ℕ → ℕ → Prop`
(`R i k` intuitively: index `i` can be extended by index `k`; increasing chains
use `R i k := s i < s k`, decreasing ones `R i k := s k < s i`).

Main theorem (proved at the end of this development): for every `n`, every
(n² + 1)-tuple of pairwise distinct elements of a linear order contains a
strictly increasing or a strictly decreasing subsequence of length `n + 1`.
-/

-- ## Definitions (relation-generic)

/-- `build R j` : list of length `j`; entry `i` is the length of the longest
chain of indices ending at index `i`, where a chain is a sequence
`i₀ < i₁ < …` with `R iₜ iₜ₊₁` along it. -/
def build (R : ℕ → ℕ → Prop) [DecidableRel R] : ℕ → List ℕ
  | 0 => []
  | j+1 =>
      build R j ++
        [((List.range j).foldl
          (fun acc i => if R i j then max acc (build R j)[i]! else acc) 0) + 1]

/-- Canonical value of index `i`. -/
def valOf (R : ℕ → ℕ → Prop) [DecidableRel R] (i : ℕ) : ℕ :=
  (build R (i+1))[i]!

-- ## Small list lemmas about folds of `max`

theorem foldl_max_init_le {f : ℕ → ℕ} (L : List ℕ) (a : ℕ) :
    a ≤ L.foldl (fun acc y => max acc (f y)) a := by
  induction L generalizing a with
  | nil => rfl
  | cons c t ih =>
    rw [List.foldl_cons]
    exact le_trans (le_max_left a (f c)) (ih _)

theorem foldl_max_mono {f : ℕ → ℕ} {L : List ℕ} {a b : ℕ} (h : a ≤ b) :
    L.foldl (fun acc y => max acc (f y)) a ≤ L.foldl (fun acc y => max acc (f y)) b := by
  induction L generalizing a b with
  | nil => exact h
  | cons c t ih =>
    rw [List.foldl_cons, List.foldl_cons]
    exact ih (max_le_max h le_rfl)

theorem foldl_congr' {f g : ℕ → ℕ → ℕ} (L : List ℕ) (a : ℕ)
    (h : ∀ x ∈ L, ∀ acc, f acc x = g acc x) : L.foldl f a = L.foldl g a := by
  induction L generalizing a with
  | nil => rfl
  | cons c t ih =>
    rw [List.foldl_cons, List.foldl_cons, h c (List.mem_cons_self) a]
    exact ih (g a c) (fun x hx acc => h x (List.mem_cons_of_mem _ hx) acc)

theorem foldl_max_cases {f : ℕ → ℕ} (L : List ℕ) : ∀ a M : ℕ,
    L.foldl (fun acc y => max acc (f y)) a = M →
      M ≤ a ∨ ∃ x ∈ L, f x = M := by
  induction L with
  | nil => intro a M h; exact Or.inl h.symm.le
  | cons c t ih =>
    intro a M h
    simp only [List.foldl_cons] at h
    have hge := foldl_max_init_le (f := f) t (max a (f c))
    rw [h] at hge
    rcases ih (max a (f c)) M h with hwit | hwit
    · -- M ≤ max a (f c), and max a (f c) ≤ M
      have hMeq : M = max a (f c) := le_antisymm hwit hge
      rcases le_total M a with hMa | ham
      · exact Or.inl hMa
      · rcases le_total (f c) a with h1 | h2
        · exact Or.inl (by rw [hMeq, max_eq_left h1])
        · exact Or.inr ⟨c, List.mem_cons_self, by rw [hMeq, max_eq_right h2]⟩
    · obtain ⟨x, hx, hfx⟩ := hwit
      exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

theorem le_foldl_max {L : List ℕ} {f : ℕ → ℕ} {x : ℕ} (hx : x ∈ L) :
    f x ≤ L.foldl (fun acc y => max acc (f y)) 0 := by
  induction L with
  | nil => cases hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact foldl_max_init_le _ _
    · have h1 := ih hx
      rw [List.foldl_cons, max_eq_right (Nat.zero_le (f a))]
      exact le_trans h1 (foldl_max_mono (Nat.zero_le (f a)))

-- ## Basic properties of `build` and `valOf`

theorem build_length (R : ℕ → ℕ → Prop) [DecidableRel R] (j : ℕ) :
    (build R j).length = j := by
  induction j with
  | zero => rfl
  | succ k ih => simp [build, ih]

theorem getElem!_append_front {L : List ℕ} (t : List ℕ) {x : ℕ} (h : x < L.length) :
    (L ++ t)[x]! = L[x]! := by
  induction L generalizing x with
  | nil => simp at h
  | cons a r ih =>
    cases x with
    | zero => simp
    | succ x' =>
      rw [List.cons_append, List.getElem!_cons_succ, List.getElem!_cons_succ]
      have h2 : x' < r.length := by simpa using h
      exact ih h2

theorem build_get_stable (R : ℕ → ℕ → Prop) [DecidableRel R] :
    ∀ d m x : ℕ, x < m → (build R (m + d))[x]! = (build R m)[x]! := by
  intro d
  induction d with
  | zero => intro m x _; rfl
  | succ e ih =>
    intro m x hx
    rw [← Nat.add_assoc, build, getElem!_append_front _ (by rw [build_length]; omega)]
    exact ih m x hx

theorem valOf_stable (R : ℕ → ℕ → Prop) [DecidableRel R] {i k : ℕ} (h : i < k) :
    (build R k)[i]! = valOf R i := by
  rw [show k = (i + 1) + (k - (i + 1)) from by omega]
  exact build_get_stable R (k - (i + 1)) (i + 1) i (by omega)


theorem last_app_bang_core (L : List ℕ) (x : ℕ) : (L ++ [x])[L.length]! = x := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have hlen : (a :: t).length = t.length + 1 := by simp
    show (a :: (t ++ [x]))[(a :: t).length]! = x
    rw [hlen, List.getElem!_cons_succ]
    exact ih

theorem last_app_bang' (L : List ℕ) (x : ℕ) (k : ℕ) (hk : L.length = k) :
    (L ++ [x])[k]! = x := by
  subst hk
  exact last_app_bang_core L x

theorem valOf_eq (R : ℕ → ℕ → Prop) [DecidableRel R] (j : ℕ) :
    valOf R j = ((List.range j).foldl
      (fun acc i => if R i j then max acc (build R j)[i]! else acc) 0) + 1 := by
  rw [valOf, build]
  exact last_app_bang' _ _ j (build_length R j)

theorem valOf_eqG (R : ℕ → ℕ → Prop) [DecidableRel R] (j : ℕ) :
    valOf R j = ((List.range j).foldl
      (fun acc y => max acc (if R y j then (build R j)[y]! else 0)) 0) + 1 := by
  rw [valOf_eq]
  congr 1
  exact foldl_congr' _ _ (by
    intro x _ acc
    by_cases hR : R x j
    · simp [hR]
    · rw [if_neg hR, if_neg hR]
      exact (max_eq_left (Nat.zero_le acc)).symm)

theorem valOf_pos (R : ℕ → ℕ → Prop) [DecidableRel R] (i : ℕ) : 1 ≤ valOf R i := by
  rw [valOf_eqG]; omega

/-- Chain-extension: if `R i j` and `i < j` then `valOf R i < valOf R j`. -/
theorem valOf_ext (R : ℕ → ℕ → Prop) [DecidableRel R] {i j : ℕ} (hij : i < j)
    (hR : R i j) : valOf R i < valOf R j := by
  have hstab := valOf_stable (R := R) (i := i) (k := j) (by omega)
  rw [valOf_eqG (R := R) (j := j)]
  have h1 : valOf R i ≤ ((List.range j).foldl
      (fun acc y => max acc (if R y j then (build R j)[y]! else 0)) 0) := by
    have h0 := le_foldl_max (f := fun y : ℕ => if R y j then (build R j)[y]! else 0)
      (x := i) (List.mem_range.mpr hij)
    rw [if_pos hR, hstab] at h0
    exact h0
  have h2 : 1 ≤ valOf R i := valOf_pos R i
  omega
-- ## Chains

/-- Consecutive chain: indices strictly increasing along the list with `R`
between consecutive entries. -/
def ChainR (R : ℕ → ℕ → Prop) : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a < b ∧ R a b ∧ ChainR R (b :: t)

/-- Index-shift lemma: the last entry of `a :: u` is the last entry of `u`. -/
theorem cons_last_shift {u : List ℕ} (h : 0 < u.length) (a : ℕ) :
    (a :: u)[(a :: u).length - 1]! = u[(u.length - 1)]! := by
  have hidx : (a :: u).length - 1 = u.length - 1 + 1 := by
    simp only [List.length_cons]
    omega
  rw [hidx, List.getElem!_cons_succ]

/-- Appending an entry at the end keeps a chain a chain. -/
theorem chainR_snoc (R : ℕ → ℕ → Prop) {j : ℕ} :
    ∀ l : List ℕ, 0 < l.length → ChainR R l →
      R l[l.length - 1]! j → l[l.length - 1]! < j → ChainR R (l ++ [j]) := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons a t ih =>
    intro h0 hl hrel hlt
    cases t with
    | nil =>
      have hz : ([a] : List ℕ).length - 1 = 0 := by simp
      have ha : ([a] : List ℕ)[0]! = a := by simp
      rw [hz] at hrel hlt
      rw [ha] at hrel hlt
      exact ⟨hlt, hrel, trivial⟩
    | cons b u =>
      have hlenb : 0 < (b :: u).length := by simp
      have hidx := cons_last_shift hlenb a
      rw [hidx] at hrel hlt
      exact ⟨hl.1, hl.2.1, ih hlenb hl.2.2 hrel hlt⟩

/-- The entry at any valid position is at most the last entry. -/
theorem chainR_last_le' (R : ℕ → ℕ → Prop) :
    ∀ l : List ℕ, ChainR R l → 0 < l.length →
      ∀ k : ℕ, k < l.length → l[k]! ≤ l[l.length - 1]! := by
  intro l
  induction l with
  | nil => intro _ h0; simp at h0
  | cons a t ih =>
    intro hl h0 k hk
    cases t with
    | nil =>
      have hz : ([a] : List ℕ).length - 1 = 0 := by simp
      have h1 : ([a] : List ℕ).length = 1 := by simp
      have hk0 : k = 0 := by omega
      subst hk0
      simp [hz, List.length_singleton, List.getElem!_cons_zero]
    | cons b u =>
      have hlenb : 0 < (b :: u).length := by simp
      have hidx := cons_last_shift hlenb a
      cases k with
      | zero =>
        rw [List.getElem!_cons_zero]
        calc a ≤ b := hl.1.le
          _ ≤ (b :: u)[(b :: u).length - 1]! := ih hl.2.2 hlenb 0 (by omega)
          _ = (a :: b :: u)[(a :: b :: u).length - 1]! := hidx.symm
      | succ k' =>
        have hlA : (a :: b :: u).length = (b :: u).length + 1 := by simp
        rw [List.getElem!_cons_succ]
        have h2 := ih hl.2.2 hlenb k' (by rw [hlA] at hk; omega)
        rw [hidx]
        exact h2

/-- Elements of a chain at increasing positions are related (using
transitivity of the concrete relation). -/
theorem chainR_getElem (R : ℕ → ℕ → Prop)
    (htr : ∀ a b c : ℕ, a < b → b < c → R a b → R b c → R a c) :
    ∀ l : List ℕ, ChainR R l → ∀ p q : ℕ, p < q → q < l.length →
      l[p]! < l[q]! ∧ R l[p]! l[q]! := by
  intro l
  induction l with
  | nil => intro _ p q _ hq; simp at hq
  | cons a r ih =>
    intro hl p q hp hq
    rcases r with _ | ⟨b, t⟩
    · have hlen1 : ((a :: ([] : List ℕ)) : List ℕ).length = 1 := by simp
      omega
    · cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          rw [List.getElem!_cons_zero, List.getElem!_cons_succ]
          cases q' with
          | zero => exact ⟨hl.1, hl.2.1⟩
          | succ q'' =>
            rw [List.getElem!_cons_succ]
            have hlA : (a :: b :: t).length = (b :: t).length + 1 := by simp
            have hpair := ih hl.2.2 0 (q'' + 1) (by omega) (by rw [hlA] at hq; omega)
            rw [List.getElem!_cons_zero, List.getElem!_cons_succ] at hpair
            exact ⟨lt_trans hl.1 hpair.1, htr a b (t[q'']!) hl.1 hpair.1 hl.2.1 hpair.2⟩
      | succ p' =>
        cases q with
        | zero => omega
        | succ q' =>
          rw [List.getElem!_cons_succ, List.getElem!_cons_succ]
          have hlA : (a :: b :: t).length = (b :: t).length + 1 := by simp
          have hpq : p' < q' := by omega
          have hq' : q' < (b :: t).length := by omega
          exact ih hl.2.2 p' q' hpq hq'

-- ## Chain extraction

/-- Every index has a chain of length `valOf R j` ending at `j`
(bounded induction to avoid well-founded recursion). -/
theorem exists_chain_aux (R : ℕ → ℕ → Prop) [DecidableRel R] :
    ∀ B j : ℕ, j ≤ B → ∃ l : List ℕ,
      ChainR R l ∧ l[l.length - 1]! = j ∧ l.length = valOf R j := by
  intro B
  induction B with
  | zero =>
    intro j hj
    have h0 : j = 0 := by omega
    subst h0
    refine ⟨[0], trivial, ?_, ?_⟩
    · simp
    · rw [valOf_eqG]; simp
  | succ B ihB =>
    intro j hj
    set F := ((List.range j).foldl
        (fun acc y => max acc (if R y j then (build R j)[y]! else 0)) 0) with hF
    rcases Classical.em (F = 0) with hp | hp
    · refine ⟨[j], trivial, ?_, ?_⟩
      · simp
      · rw [valOf_eqG, ← hF, hp]; simp
    · have hfpos : 0 < F := by omega
      rcases foldl_max_cases
          (f := fun y : ℕ => if R y j then (build R j)[y]! else 0)
          (List.range j) 0 F hF.symm with hbad | ⟨x, hxmem, hxfx⟩
      · omega
      have hxj : x < j := List.mem_range.mp hxmem
      have hRxj : R x j := by
        by_cases hR : R x j
        · exact hR
        · rw [if_neg hR] at hxfx; omega
      rw [hF, if_pos hRxj] at hxfx
      have hvx : valOf R x = F := by
        rw [hF, ← valOf_stable (R := R) (i := x) (k := j) hxj]
        exact hxfx
      obtain ⟨l, hchain, hlast, hlen⟩ := ihB x (by omega)
      refine ⟨l ++ [j], chainR_snoc R l (by have := valOf_pos R x; omega) hchain
        (by rw [hlast]; exact hRxj) (by rw [hlast]; exact hxj), ?_, ?_⟩
      · have hll : (l ++ [j]).length = l.length + 1 := by simp
        rw [hll, Nat.add_sub_cancel]
        rw [last_app_bang' l j l.length rfl]
      · have hll2 : (l ++ [j]).length = l.length + 1 := by simp
        rw [hll2]
        have h4 := valOf_eqG (R := R) (j := j)
        omega

-- ## Witness machinery and the theorem

theorem exists_chain (R : ℕ → ℕ → Prop) [DecidableRel R] (j : ℕ) : ∃ l : List ℕ,
    ChainR R l ∧ l[l.length - 1]! = j ∧ l.length = valOf R j :=
  exists_chain_aux R j j le_rfl

/-- A witness of length `n + 1`: indices `< m`, strictly increasing, pairwise
related by `R`. -/
def HasWitness (R : ℕ → ℕ → Prop) (m n : ℕ) : Prop :=
  ∃ f : Fin (n + 1) → ℕ, (∀ i : Fin (n + 1), f i < m) ∧
    ∀ a b : Fin (n + 1), (a : ℕ) < b → (f a) < (f b) ∧ R (f a) (f b)

theorem valOf_le_of_no_witness (R : ℕ → ℕ → Prop) [DecidableRel R]
    (htr : ∀ a b c : ℕ, a < b → b < c → R a b → R b c → R a c)
    (n m : ℕ) (h : ¬ HasWitness R m n) :
    ∀ i : ℕ, i < m → valOf R i ≤ n := by
  intro i hi
  by_contra hbig
  have hbig' : n + 1 ≤ valOf R i := by omega
  obtain ⟨l, hchain, hlast, hlen⟩ := exists_chain R i
  have hlenpos : 0 < l.length := by omega
  refine h ⟨fun k => l[k.val]!, ?_, ?_⟩
  · intro k
    have hkle : k.val < l.length := by omega
    have hlastlt : l[l.length - 1]! < m := by rw [hlast]; exact hi
    exact lt_of_le_of_lt (chainR_last_le' R l hchain hlenpos _ hkle) hlastlt
  · intro a b hab
    exact chainR_getElem R htr l hchain a b (by omega) (by omega)

/-- **Erdős–Szekeres monotone subsequence theorem.** -/
theorem erdos_szekeres {α : Type*} [LinearOrder α] (n m : ℕ) (hm : m = n ^ 2 + 1)
    (s : ℕ → α) (hinj : ∀ a b : ℕ, a < m → b < m → s a = s b → a = b) :
    ∃ f : Fin (n + 1) → ℕ, (∀ i : Fin (n + 1), f i < m) ∧
      ((∀ a b : Fin (n + 1), (a : ℕ) < b → s (f a) < s (f b)) ∨
       (∀ a b : Fin (n + 1), (a : ℕ) < b → s (f b) < s (f a))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ => 0, ?_, Or.inl ?_⟩
    · intro i
      have h1 : m = 1 := by simp [hm]
      show (0 : ℕ) < m
      omega
    · intro a b hab
      have h1 := a.isLt
      have h2 := b.isLt
      omega
  · by_contra hnh
    have h1 := valOf_le_of_no_witness (R := fun a b => s a < s b)
      (fun a b c _hab _hbc ha hb => lt_trans ha hb) n m
      (fun hwit => by
        obtain ⟨f, hfm, hp⟩ := hwit
        exact hnh ⟨f, hfm, Or.inl fun a b hab => (hp a b hab).2⟩)
    have h2 := valOf_le_of_no_witness (R := fun a b => s b < s a)
      (fun a b c _hab _hbc ha hb => lt_trans hb ha) n m
      (fun hwit => by
        obtain ⟨f, hfm, hp⟩ := hwit
        exact hnh ⟨f, hfm, Or.inr fun a b hab => (hp a b hab).2⟩)
    have hmap : Function.Injective (fun i : Fin m =>
        Prod.mk
          ((⟨valOf (fun a b => s a < s b) i.val - 1, by
              have h3 := h1 i.val i.isLt
              have := valOf_pos (fun a b => s a < s b) i.val
              omega⟩ :
            Fin n))
          ((⟨valOf (fun a b => s b < s a) i.val - 1, by
              have h4 := h2 i.val i.isLt
              have := valOf_pos (fun a b => s b < s a) i.val
              omega⟩ :
            Fin n))) := by
      intro i j heq
      rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | hij | hgt
      · exfalso
        rcases lt_trichotomy (s i.val) (s j.val) with hs | hs | hs
        · -- s i < s j: valOf_inc i < valOf_inc j
          have hv := valOf_ext (R := fun a b => s a < s b) (i := i.val) (j := j.val) hlt hs
          have hfe := congrArg Prod.fst heq
          have hvals : valOf (fun a b => s a < s b) i.val - 1
              = valOf (fun a b => s a < s b) j.val - 1 := by
            have hv2 := congrArg (fun t : Fin n => t.val) hfe
            simpa using hv2
          have hpos := valOf_pos (fun a b => s a < s b) i.val
          omega
        · -- s i = s j: hinj gives i = j, contradicting hlt
          have := hinj i.val j.val i.isLt j.isLt hs
          omega
        · -- s j < s i: valOf_dec i < valOf_dec j
          have hv := valOf_ext (R := fun a b => s b < s a) (i := i.val) (j := j.val) hlt hs
          have hfe := congrArg Prod.snd heq
          have hvals : valOf (fun a b => s b < s a) i.val - 1
              = valOf (fun a b => s b < s a) j.val - 1 := by
            have hv2 := congrArg (fun t : Fin n => t.val) hfe
            simpa using hv2
          have hpos := valOf_pos (fun a b => s b < s a) i.val
          omega
      · exact Fin.val_inj.mp hij
      · exfalso
        rcases lt_trichotomy (s i.val) (s j.val) with hs | hs | hs
        · -- s i < s j with j < i: R_dec at (j, i)
          have hv := valOf_ext (R := fun a b => s b < s a) (i := j.val) (j := i.val) hgt hs
          have hfe := congrArg Prod.snd heq
          have hvals : valOf (fun a b => s b < s a) i.val - 1
              = valOf (fun a b => s b < s a) j.val - 1 := by
            have hv2 := congrArg (fun t : Fin n => t.val) hfe
            simpa using hv2
          have hpos := valOf_pos (fun a b => s b < s a) j.val
          omega
        · have := hinj i.val j.val i.isLt j.isLt hs
          omega
        · -- s j < s i with j < i: R_inc at (j, i)
          have hv := valOf_ext (R := fun a b => s a < s b) (i := j.val) (j := i.val) hgt hs
          have hfe := congrArg Prod.fst heq
          have hvals : valOf (fun a b => s a < s b) i.val - 1
              = valOf (fun a b => s a < s b) j.val - 1 := by
            have hv2 := congrArg (fun t : Fin n => t.val) hfe
            simpa using hv2
          have hpos := valOf_pos (fun a b => s a < s b) j.val
          omega
    have hcard := Fintype.card_le_of_injective (α := Fin m) (β := Fin n × Fin n) _ hmap
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin] at hcard
    have hmn : m = n * n + 1 := by rw [hm]; ring
    omega
