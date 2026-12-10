import OMAReductions.R_opg_turans_problem_for_hypergraphs_R1_H1_R1_H2_R1_H1_R1
import Mathlib
-- Problem: step opg-turans-problem-for-hypergraphs.R1.H1.R1.H2.R1.H1.R1.H1
-- Credit: @AscentSB

/-!
Classification step `opg-turans-problem-for-hypergraphs.R1.H1.R1.H2.R1.H1.R1.H1`: a tetrahedron-free family of at least 54 triples on 9 vertices
is, up to relabelling, Turán's 3+3+3 construction `G0` or the family `G1`.

Proof by induction on the number of vertices `n = 3, ..., 9`, with `ex(n) = 1, 3, 7, 14, 23, 36, 54`:
every tetrahedron-free family on `n` vertices with at least `ex(n)` triples has exactly `ex(n)` and
is a relabelling of one listed class (1, 1, 1, 1, 4, 6, 2 classes). Step `n → n + 1`: a vertex of
minimum degree is moved to `n`; deleting it leaves at least `ex(n)` triples, so a listed class
after relabelling; the link of `n` is then a set of pairs no triangle of which is a triple of the
class. A branch-and-bound certificate (`check`, proved sound in `check_sound`) shows that every
such link with at least `ex(n + 1) - ex(n)` pairs is one of finitely many listed links, and for
each of these a relabelling (with its inverse) maps the family onto a listed class at `n + 1`
(`solB`, checked over all triples). Families are compared through bitmasks of their triples
(`Rel`). All finite checks run in the kernel (`decide +kernel`, no native code).
-/

namespace OMA.H1C

/-! ### Counting bits and the branch-and-bound checker -/

def cntb (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cntb p n + (if p n then 1 else 0)

inductive Cert where
  | bad (i j k : ℕ)
  | bnd (pk : List (ℕ × ℕ × ℕ))
  | sol (pk : List (ℕ × ℕ × ℕ))
  | br (v : ℕ) (a b : Cert)

def inCl (i j k x : ℕ) : Bool := x == i || x == j || x == k

def leafOK (cls : List (ℕ × ℕ × ℕ)) (B N T Fs : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → ℕ → Bool
  | E, [], acc => decide (cntb T.testBit N + acc + cntb (fun x => !E.testBit x) N ≤ B)
  | E, (i, j, k) :: r, acc =>
      cls.contains (i, j, k) && decide (i < N) && decide (j < N) && decide (k < N) &&
      !Fs.testBit i && !Fs.testBit j && !Fs.testBit k &&
      (T.testBit i || !E.testBit i) && (T.testBit j || !E.testBit j) &&
      (T.testBit k || !E.testBit k) &&
      decide (0 < cntb (fun x => !E.testBit x && inCl i j k x) N) &&
      leafOK cls B N T Fs (E ||| 2 ^ i ||| 2 ^ j ||| 2 ^ k) r
        (acc + cntb (fun x => !E.testBit x && inCl i j k x) N - 1)

def check (cls : List (ℕ × ℕ × ℕ)) (B N : ℕ) (S : List ℕ) : ℕ → ℕ → Cert → Bool
  | T, _, .bad i j k => cls.contains (i, j, k) && T.testBit i && T.testBit j && T.testBit k
  | T, Fs, .bnd pk => leafOK cls B N T Fs (T ||| Fs) pk 0
  | T, Fs, .sol pk => S.contains T && (cntb T.testBit N == B + 1) &&
      leafOK cls (B + 1) N T Fs (T ||| Fs) pk 0
  | T, Fs, .br v a b => check cls B N S (T ||| 2 ^ v) Fs a && check cls B N S T (Fs ||| 2 ^ v) b

lemma cntb_congr {p q : ℕ → Bool} {n : ℕ} (h : ∀ x < n, p x = q x) : cntb p n = cntb q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cntb]
    rw [ih (fun x hx => h x (by omega)), h n (by omega)]

lemma cntb_mono {p q : ℕ → Bool} {n : ℕ} (h : ∀ x < n, p x = true → q x = true) :
    cntb p n ≤ cntb q n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [cntb]
    have := ih (fun x hx => h x (by omega))
    have hn := h n (by omega)
    cases hp : p n <;> cases hq : q n <;> simp_all <;> omega

lemma cntb_split (p q : ℕ → Bool) (n : ℕ) :
    cntb p n = cntb (fun x => p x && q x) n + cntb (fun x => p x && !q x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cntb]
    rw [ih]
    rcases Bool.eq_false_or_eq_true (p n) with hp | hp <;>
      rcases Bool.eq_false_or_eq_true (q n) with hq | hq <;> simp [hp, hq] <;> omega

lemma cntb_or_le (p q : ℕ → Bool) (n : ℕ) :
    cntb (fun x => p x || q x) n ≤ cntb p n + cntb q n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [cntb]
    rcases Bool.eq_false_or_eq_true (p n) with hp | hp <;>
      rcases Bool.eq_false_or_eq_true (q n) with hq | hq <;> simp [hp, hq] <;> omega

lemma cntb_lt {p q : ℕ → Bool} {n : ℕ} (h : ∃ x < n, p x = true ∧ q x = false) :
    cntb (fun x => p x && q x) n + 1 ≤ cntb p n := by
  induction n with
  | zero => obtain ⟨x, hx, _⟩ := h; omega
  | succ n ih =>
    simp only [cntb]
    obtain ⟨x, hx, hpx, hqx⟩ := h
    by_cases hxn : x = n
    · subst hxn
      have := cntb_mono (n := x) (p := fun y => p y && q y) (q := p) (fun y _ h => by simp_all)
      simp [hpx, hqx]
      omega
    · have := ih ⟨x, by omega, hpx, hqx⟩
      rcases Bool.eq_false_or_eq_true (p n) with hp | hp <;>
        rcases Bool.eq_false_or_eq_true (q n) with hq | hq <;> simp [hp, hq] <;> omega

lemma cntb_eq_of_le {f T : ℕ → Bool} {N : ℕ} (hsub : ∀ x < N, T x = true → f x = true)
    (hle : cntb f N ≤ cntb T N) : ∀ x < N, f x = T x := by
  induction N with
  | zero => intro x hx; omega
  | succ n ih =>
    have hm := cntb_mono (n := n) (p := T) (q := f) (fun x hx h => hsub x (by omega) h)
    have hn : f n = T n := by
      simp only [cntb] at hle
      have hs := hsub n (by omega)
      cases hT : T n <;> cases hf : f n <;> simp_all <;> omega
    have hle' : cntb f n ≤ cntb T n := by
      simp only [cntb, hn] at hle; omega
    intro x hx
    by_cases hxn : x = n
    · subst hxn; exact hn
    · exact ih (fun y hy h => hsub y (by omega) h) hle' x (by omega)

lemma cntb_eq_card (p : ℕ → Bool) (n : ℕ) :
    cntb p n = ((Finset.range n).filter (fun i => p i = true)).card := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cntb, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp

lemma testBit_or_pow (E i x : ℕ) : (E ||| 2 ^ i).testBit x = (E.testBit x || x == i) := by
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  congr 1
  by_cases h : x = i
  · subst h; simp
  · simp [h, Ne.symm h]

section Sound
variable (cls : List (ℕ × ℕ × ℕ)) (N : ℕ) (f : ℕ → Bool)
  (hcl : ∀ i j k, (i, j, k) ∈ cls → ¬ (f i = true ∧ f j = true ∧ f k = true))
include hcl

def Inv (T Fs : ℕ) : Prop := (∀ x, T.testBit x = true → f x = true) ∧
  (∀ x, Fs.testBit x = true → f x = false)

lemma leafOK_sound (B T Fs : ℕ) (hinv : Inv f T Fs) :
    ∀ (pk : List (ℕ × ℕ × ℕ)) (E acc : ℕ), leafOK cls B N T Fs E pk acc = true →
      cntb T.testBit N + acc + cntb (fun x => !E.testBit x && f x) N ≤ B := by
  intro pk
  induction pk with
  | nil =>
    intro E acc h
    simp only [leafOK, decide_eq_true_eq] at h
    have := cntb_mono (n := N) (p := fun x => !E.testBit x && f x) (q := fun x => !E.testBit x)
      (fun x _ h => by simp_all)
    omega
  | cons c r ih =>
    obtain ⟨i, j, k⟩ := c
    intro E acc h
    simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.or_eq_true, and_assoc] at h
    obtain ⟨hmem, hi, hj, hk, hFi, hFj, hFk, hTi, hTj, hTk, hpos, hrest⟩ := h
    have hmem' : (i, j, k) ∈ cls := List.elem_iff.mp hmem
    have ih' := ih _ _ hrest
    have hsplit := cntb_split (fun x => !E.testBit x && f x) (fun x => inCl i j k x) N
    have heq : cntb (fun x => (!E.testBit x && f x) && !inCl i j k x) N =
        cntb (fun x => !(E ||| 2 ^ i ||| 2 ^ j ||| 2 ^ k).testBit x && f x) N := by
      apply cntb_congr
      intro x _
      simp only [testBit_or_pow, inCl]
      rcases Bool.eq_false_or_eq_true (E.testBit x) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (f x) with h2 | h2 <;> simp [h1, h2, Bool.or_assoc]
    have hwit : ∃ x < N, (!E.testBit x && inCl i j k x) = true ∧ f x = false := by
      have hn := hcl i j k hmem'
      have key : ∀ y, inCl i j k y = true → (T.testBit y = true ∨ E.testBit y = false) →
          Fs.testBit y = false → f y = false →
          (!E.testBit y && inCl i j k y) = true ∧ f y = false := by
        intro y hy hTy hFy hfy
        refine ⟨?_, hfy⟩
        rcases hTy with hTy | hEy
        · have := hinv.1 y hTy; simp_all
        · simp [hEy, hy]
      by_cases hfi : f i = true
      · by_cases hfj : f j = true
        · have hfk : f k = false := by
            cases h : f k
            · rfl
            · exact absurd ⟨hfi, hfj, h⟩ hn
          exact ⟨k, hk, key k (by simp [inCl]) hTk hFk hfk⟩
        · exact ⟨j, hj, key j (by simp [inCl]) hTj hFj (by simpa using hfj)⟩
      · exact ⟨i, hi, key i (by simp [inCl]) hTi hFi (by simpa using hfi)⟩
    have hlt := cntb_lt (n := N) (p := fun x => !E.testBit x && inCl i j k x) (q := f) hwit
    have hreord : cntb (fun x => (!E.testBit x && f x) && inCl i j k x) N =
        cntb (fun x => (!E.testBit x && inCl i j k x) && f x) N := by
      apply cntb_congr; intro x _
      rcases Bool.eq_false_or_eq_true (E.testBit x) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (f x) with h2 | h2 <;>
        rcases Bool.eq_false_or_eq_true (inCl i j k x) with h3 | h3 <;> simp [h1, h2, h3]
    omega

lemma bnd_bound (B T Fs : ℕ) (pk : List (ℕ × ℕ × ℕ)) (hinv : Inv f T Fs)
    (h : leafOK cls B N T Fs (T ||| Fs) pk 0 = true) : cntb f N ≤ B := by
  have hl := leafOK_sound cls N f hcl B T Fs hinv pk (T ||| Fs) 0 h
  have h1 : cntb f N ≤ cntb (fun x => T.testBit x || (!(T ||| Fs).testBit x && f x)) N := by
    apply cntb_mono
    intro x _ hfx
    rw [Nat.testBit_or]
    cases hT : T.testBit x
    · cases hF : Fs.testBit x
      · simp [hfx]
      · have := hinv.2 x hF; simp_all
    · simp
  have h2 : cntb (fun x => T.testBit x || (!(T ||| Fs).testBit x && f x)) N ≤
      cntb T.testBit N + cntb (fun x => !(T ||| Fs).testBit x && f x) N :=
    cntb_or_le _ _ _
  omega

theorem check_sound (B : ℕ) (S : List ℕ) : ∀ (c : Cert) (T Fs : ℕ), Inv f T Fs →
    check cls B N S T Fs c = true → B + 1 ≤ cntb f N →
    ∃ s ∈ S, cntb s.testBit N = B + 1 ∧ ∀ x < N, f x = s.testBit x := by
  intro c
  induction c with
  | bad i j k =>
    intro T Fs hinv h _
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hmem, hi⟩, hj⟩, hk⟩ := h
    exact absurd ⟨hinv.1 i hi, hinv.1 j hj, hinv.1 k hk⟩ (hcl i j k (List.elem_iff.mp hmem))
  | bnd pk =>
    intro T Fs hinv h hB
    simp only [check] at h
    have := bnd_bound cls N f hcl B T Fs pk hinv h
    omega
  | sol pk =>
    intro T Fs hinv h hB
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hS, hc⟩, hl⟩ := h
    have hb := bnd_bound cls N f hcl (B + 1) T Fs pk hinv hl
    refine ⟨T, List.elem_iff.mp hS, hc, ?_⟩
    exact cntb_eq_of_le (fun x _ h => hinv.1 x h) (by omega)
  | br v a b iha ihb =>
    intro T Fs hinv h hB
    simp only [check, Bool.and_eq_true] at h
    cases hv : f v
    · apply ihb T (Fs ||| 2 ^ v) _ h.2 hB
      refine ⟨hinv.1, fun x hx => ?_⟩
      rw [testBit_or_pow] at hx
      rcases Bool.or_eq_true _ _ ▸ hx with hx | hx
      · exact hinv.2 x hx
      · simp at hx; subst hx; exact hv
    · apply iha (T ||| 2 ^ v) Fs _ h.1 hB
      refine ⟨fun x hx => ?_, hinv.2⟩
      rw [testBit_or_pow] at hx
      rcases Bool.or_eq_true _ _ ▸ hx with hx | hx
      · exact hinv.1 x hx
      · simp at hx; subst hx; exact hv

end Sound

/-! ### Families of triples on `Fin 10` -/

def fv (k : ℕ) : Fin 10 := ⟨k % 10, Nat.mod_lt _ (by norm_num)⟩

lemma fv_val {k : ℕ} (hk : k < 10) : (fv k).val = k := Nat.mod_eq_of_lt hk

def code (a b c : Fin 10) : ℕ := a.val * 100 + b.val * 10 + c.val

/-- `M` lists the triples of `F`, every ordering of each, as bits `100a + 10b + c`. -/
def Rel (F : Finset (Finset (Fin 10))) (M : ℕ) : Prop :=
  ∀ a b c : Fin 10, a ≠ b → a ≠ c → b ≠ c →
    (({a, b, c} : Finset (Fin 10)) ∈ F ↔ M.testBit (code a b c) = true)

def Fam (m : ℕ) (G : Finset (Finset (Fin 10))) : Prop :=
  ∀ e ∈ G, e.card = 3 ∧ ∀ x ∈ e, x.val < m

def K4free (G : Finset (Finset (Fin 10))) : Prop :=
  ∀ K : Finset (Fin 10), K.card = 4 → ¬ K.powersetCard 3 ⊆ G

def img (σ : Equiv.Perm (Fin 10)) (G : Finset (Finset (Fin 10))) : Finset (Finset (Fin 10)) :=
  G.image (fun e => e.image σ)

/-- Pairs of `0, ..., 8` in colex order: the pairs inside `0, ..., m - 1` come first. -/
def PL : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (2, 4),
  (3, 4), (0, 5), (1, 5), (2, 5), (3, 5), (4, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6),
  (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7), (0, 8), (1, 8), (2, 8), (3, 8), (4, 8),
  (5, 8), (6, 8), (7, 8)]

def PLf : List (Finset (Fin 10)) := PL.map (fun p => {fv p.1, fv p.2})

def pidx (x y : Fin 10) : ℕ := max x.val y.val * (max x.val y.val - 1) / 2 + min x.val y.val

lemma pidx_lt : ∀ m < 10, ∀ x y : Fin 10, x ≠ y → x.val < m → y.val < m →
    pidx x y < m * (m - 1) / 2 := by
  decide

lemma pidx_get : ∀ x y : Fin 10, x ≠ y → x.val < 9 → y.val < 9 →
    PLf.getD (pidx x y) ∅ = {x, y} := by
  decide

lemma pidx_idx : ∀ x y : Fin 10, x ≠ y → x.val < 9 → y.val < 9 →
    PLf.idxOf {x, y} = pidx x y := by
  decide

lemma pidx_spec (m : ℕ) (hm : m < 10) (x y : Fin 10) (hxy : x ≠ y) (hx : x.val < m)
    (hy : y.val < m) : pidx x y < m * (m - 1) / 2 ∧ PLf.getD (pidx x y) ∅ = {x, y} ∧
      PLf.idxOf {x, y} = pidx x y :=
  ⟨pidx_lt m hm x y hxy hx hy, pidx_get x y hxy (by omega) (by omega),
    pidx_idx x y hxy (by omega) (by omega)⟩

/-- The link of `m` read on pair number `p`. -/
def lk (m : ℕ) (F : Finset (Finset (Fin 10))) (p : ℕ) : Bool :=
  decide (insert (fv m) (PLf.getD p ∅) ∈ F)

lemma val_lt_of_ne {m : ℕ} (hm : m ≤ 9) {x : Fin 10} (h1 : x.val < m + 1) (h2 : x ≠ fv m) :
    x.val < m := by
  have : x.val ≠ m := fun h => h2 (Fin.ext (by rw [h, fv_val (by omega)]))
  omega

lemma link_card_le (m : ℕ) (hm : m ≤ 9) (F : Finset (Finset (Fin 10))) (hF : Fam (m + 1) F) :
    (F.filter (fun e => fv m ∈ e)).card ≤ cntb (lk m F) (m * (m - 1) / 2) := by
  rw [cntb_eq_card]
  have key : ∀ e ∈ F, fv m ∈ e → ∃ x y : Fin 10, x ≠ y ∧ x.val < m ∧ y.val < m ∧
      e.erase (fv m) = {x, y} := by
    intro e he hm'
    have hc : (e.erase (fv m)).card = 2 := by rw [Finset.card_erase_of_mem hm', (hF e he).1]
    obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp hc
    have hx : x ∈ e.erase (fv m) := by rw [hs]; simp
    have hy : y ∈ e.erase (fv m) := by rw [hs]; simp
    refine ⟨x, y, hxy, ?_, ?_, hs⟩
    · exact val_lt_of_ne hm ((hF e he).2 x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
    · exact val_lt_of_ne hm ((hF e he).2 y (Finset.mem_of_mem_erase hy)) (Finset.ne_of_mem_erase hy)
  apply Finset.card_le_card_of_injOn (fun e => PLf.idxOf (e.erase (fv m)))
  · intro e he
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at he
    obtain ⟨x, y, hxy, hx, hy, hs⟩ := key e he.1 he.2
    obtain ⟨h1, h2, h3⟩ := pidx_spec m (by omega) x y hxy hx hy
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, hs, h3, lk,
      decide_eq_true_eq]
    refine ⟨h1, ?_⟩
    rw [h2, ← hs, Finset.insert_erase he.2]
    exact he.1
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
    obtain ⟨x, y, hxy, hx, hy, hs⟩ := key a ha.1 ha.2
    obtain ⟨x', y', hxy', hx', hy', hs'⟩ := key b hb.1 hb.2
    simp only [hs, hs', (pidx_spec m (by omega) x y hxy hx hy).2.2,
      (pidx_spec m (by omega) x' y' hxy' hx' hy').2.2] at hab
    have e1 := (pidx_spec m (by omega) x y hxy hx hy).2.1
    have e2 := (pidx_spec m (by omega) x' y' hxy' hx' hy').2.1
    rw [hab] at e1
    rw [← Finset.insert_erase ha.2, ← Finset.insert_erase hb.2, hs, hs', ← e1, e2]

/-- Membership of a triple in `C ∪ {x y m : xy in the link t}`, as a Boolean. -/
def memF (m M t : ℕ) (x y z : Fin 10) : Bool :=
  if x.val < m ∧ y.val < m ∧ z.val < m then M.testBit (code x y z)
  else if z.val = m ∧ x.val < m ∧ y.val < m then t.testBit (pidx x y)
  else if y.val = m ∧ x.val < m ∧ z.val < m then t.testBit (pidx x z)
  else if x.val = m ∧ y.val < m ∧ z.val < m then t.testBit (pidx y z)
  else false

lemma memF_correct (m : ℕ) (hm : m ≤ 9) (F : Finset (Finset (Fin 10))) (hF : Fam (m + 1) F)
    (M t : ℕ) (hR : Rel (F.filter (fun e => fv m ∉ e)) M)
    (ht : ∀ p < m * (m - 1) / 2, lk m F p = t.testBit p)
    (x y z : Fin 10) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (({x, y, z} : Finset (Fin 10)) ∈ F ↔ memF m M t x y z = true) := by
  have hfm : (fv m).val = m := fv_val (by omega)
  have hx' : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hx'' : x.val ≠ z.val := fun h => hxz (Fin.ext h)
  have hy' : y.val ≠ z.val := fun h => hyz (Fin.ext h)
  have link : ∀ u v w : Fin 10, u ≠ v → u.val < m → v.val < m → w.val = m →
      (insert w ({u, v} : Finset (Fin 10)) ∈ F ↔ t.testBit (pidx u v) = true) := by
    intro u v w huv hu hv hw
    have hwm : w = fv m := Fin.ext (by rw [hw, hfm])
    obtain ⟨h1, h2, _⟩ := pidx_spec m (by omega) u v huv hu hv
    rw [← ht _ h1]
    simp only [lk, h2, hwm, decide_eq_true_eq]
  unfold memF
  split_ifs with h1 h2 h3 h4
  · rw [← hR x y z hxy hxz hyz, Finset.mem_filter]
    constructor
    · intro h
      refine ⟨h, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> have := congrArg Fin.val h' <;> omega
    · exact fun h => h.1
  · have : ({x, y, z} : Finset (Fin 10)) = insert z {x, y} := by
      ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [this]; exact link x y z hxy h2.2.1 h2.2.2 h2.1
  · have : ({x, y, z} : Finset (Fin 10)) = insert y {x, z} := by
      ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [this]; exact link x z y hxz h3.2.1 h3.2.2 h3.1
  · exact link y z x hyz h4.2.1 h4.2.2 h4.1
  · simp only [iff_false]
    intro hin
    have hxm := (hF _ hin).2 x (by simp)
    have hym := (hF _ hin).2 y (by simp)
    have hzm := (hF _ hin).2 z (by simp)
    omega

/-- Relabelling: `σ` from its list of values, with its inverse list. -/
def permB (σl ρl : List ℕ) : Bool :=
  decide (∀ x : Fin 10, fv (ρl.getD (fv (σl.getD x.val 0)).val 0) = x ∧
    fv (σl.getD (fv (ρl.getD x.val 0)).val 0) = x)

def mkPerm (σl ρl : List ℕ) (h : permB σl ρl = true) : Equiv.Perm (Fin 10) where
  toFun x := fv (σl.getD x.val 0)
  invFun x := fv (ρl.getD x.val 0)
  left_inv x := ((of_decide_eq_true h) x).1
  right_inv x := ((of_decide_eq_true h) x).2

/-- One solution leaf: link mask, relabelling, its inverse, and the class it lands in. -/
def solB (m M : ℕ) (Ms' : List ℕ) (s : ℕ × List ℕ × List ℕ × ℕ) : Bool :=
  permB s.2.1 s.2.2.1 &&
  decide (∀ x : Fin 10, m + 1 ≤ x.val → fv (s.2.1.getD x.val 0) = x) &&
  Ms'.contains s.2.2.2 &&
  decide (∀ a b c : Fin 10, a ≠ b → a ≠ c → b ≠ c →
    memF m M s.1 (fv (s.2.2.1.getD a.val 0)) (fv (s.2.2.1.getD b.val 0))
      (fv (s.2.2.1.getD c.val 0)) = s.2.2.2.testBit (code a b c))


/-! ### Relabelling -/

lemma img_inj (σ : Equiv.Perm (Fin 10)) :
    Function.Injective (fun e : Finset (Fin 10) => e.image σ) := by
  intro a b h
  have := congrArg (fun e : Finset (Fin 10) => e.image σ.symm) h
  simpa [Finset.image_image] using this

lemma mem_img (σ : Equiv.Perm (Fin 10)) (F : Finset (Finset (Fin 10))) (e : Finset (Fin 10)) :
    e ∈ img σ F ↔ e.image σ.symm ∈ F := by
  unfold img
  rw [Finset.mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩
    simpa [Finset.image_image] using hd
  · intro h
    exact ⟨_, h, by simp [Finset.image_image]⟩

lemma card_img (σ : Equiv.Perm (Fin 10)) (F : Finset (Finset (Fin 10))) :
    (img σ F).card = F.card :=
  Finset.card_image_of_injective _ (img_inj σ)

lemma img_img (σ τ : Equiv.Perm (Fin 10)) (F : Finset (Finset (Fin 10))) :
    img σ (img τ F) = img (σ * τ) F := by
  unfold img
  rw [Finset.image_image]
  congr 1
  funext e
  simp [Finset.image_image, Function.comp_def, Equiv.Perm.coe_mul]

lemma free_img (σ : Equiv.Perm (Fin 10)) (F : Finset (Finset (Fin 10))) (hfree : K4free F) :
    K4free (img σ F) := by
  intro K hK hsub
  apply hfree (K.image σ.symm) (by rw [Finset.card_image_of_injective _ σ.symm.injective, hK])
  intro t ht
  rw [Finset.mem_powersetCard] at ht
  have ht' : t.image σ ∈ K.powersetCard 3 := by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, by rw [Finset.card_image_of_injective _ σ.injective, ht.2]⟩
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (ht.1 hz)
    simpa using hw
  have := (mem_img σ F _).mp (hsub ht')
  simpa [Finset.image_image] using this

lemma mem_image_symm (σ : Equiv.Perm (Fin 10)) (w : Fin 10) (d : Finset (Fin 10)) :
    σ.symm w ∈ d.image σ.symm ↔ w ∈ d := by
  simp

lemma filter_mem_img (σ : Equiv.Perm (Fin 10)) (F : Finset (Finset (Fin 10))) (w : Fin 10) :
    (img σ F).filter (fun e => w ∈ e) = img σ (F.filter (fun e => σ.symm w ∈ e)) := by
  ext d
  simp only [Finset.mem_filter, mem_img, mem_image_symm]

lemma filter_nmem_img (σ : Equiv.Perm (Fin 10)) (F : Finset (Finset (Fin 10))) (w : Fin 10) :
    (img σ F).filter (fun e => w ∉ e) = img σ (F.filter (fun e => σ.symm w ∉ e)) := by
  ext d
  simp only [Finset.mem_filter, mem_img, mem_image_symm]

lemma fam_img (σ : Equiv.Perm (Fin 10)) (k : ℕ) (hσ : ∀ x : Fin 10, x.val < k → (σ x).val < k)
    (F : Finset (Finset (Fin 10))) (hF : Fam k F) : Fam k (img σ F) := by
  intro e he
  unfold img at he
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
  refine ⟨by rw [Finset.card_image_of_injective _ σ.injective, (hF d hd).1], ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  exact hσ y ((hF d hd).2 y hy)

lemma fix_lt (σ : Equiv.Perm (Fin 10)) (k : ℕ) (h : ∀ x : Fin 10, k ≤ x.val → σ x = x)
    (x : Fin 10) (hx : x.val < k) : (σ x).val < k := by
  by_contra hc
  push Not at hc
  have h1 := h (σ x) hc
  have h2 := σ.injective h1
  rw [h2] at hc
  omega

lemma swap_lt (v w : Fin 10) (k : ℕ) (hv : v.val < k) (hw : w.val < k) (x : Fin 10)
    (hx : x.val < k) : (Equiv.swap v w x).val < k := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption

lemma exists_low (m : ℕ) (hm : m ≤ 9) (G : Finset (Finset (Fin 10))) (hG : Fam (m + 1) G) :
    ∃ v : Fin 10, v.val < m + 1 ∧ (m + 1) * (G.filter (fun e => v ∈ e)).card ≤ 3 * G.card := by
  set S := (Finset.univ : Finset (Fin 10)).filter (fun x => x.val < m + 1) with hSdef
  have hS : S.card = m + 1 := by
    have : ∀ k ≤ 10, ((Finset.univ : Finset (Fin 10)).filter (fun x => x.val < k)).card = k := by
      decide
    exact this (m + 1) (by omega)
  have hsum : ∑ x ∈ S, (G.filter (fun e => x ∈ e)).card = 3 * G.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have h : ∀ e ∈ G, (∑ x ∈ S, if x ∈ e then 1 else 0) = 3 := by
      intro e he
      rw [Finset.sum_boole, Nat.cast_id]
      have : S.filter (fun x => x ∈ e) = e := by
        ext x
        simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hx
        exact (hG e he).2 x hx
      rw [this, (hG e he).1]
    rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_comm]
  have hne : S.Nonempty := ⟨fv 0, by simp [hSdef, fv]⟩
  obtain ⟨v, hv, hle⟩ := Finset.exists_le_of_sum_le (s := S)
    (f := fun x => (m + 1) * (G.filter (fun e => x ∈ e)).card) (g := fun _ => 3 * G.card) hne
    (by rw [← Finset.mul_sum, hsum, Finset.sum_const, hS, smul_eq_mul])
  exact ⟨v, (Finset.mem_filter.mp hv).2, hle⟩

/-! ### One extension step -/

def TabB (m M : ℕ) (q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Bool :=
  decide (q.1.1 < q.1.2.1 ∧ q.1.2.1 < q.1.2.2 ∧ q.1.2.2 < m ∧
    M.testBit (code (fv q.1.1) (fv q.1.2.1) (fv q.1.2.2)) = true ∧
    PLf.getD q.2.1 ∅ = {fv q.1.1, fv q.1.2.1} ∧ PLf.getD q.2.2.1 ∅ = {fv q.1.1, fv q.1.2.2} ∧
    PLf.getD q.2.2.2 ∅ = {fv q.1.2.1, fv q.1.2.2})

lemma k4sub : ∀ a b c d : Fin 10, a < b → b < c → c < d →
    ({a, b, c, d} : Finset (Fin 10)).card = 4 ∧
    ({a, b, c, d} : Finset (Fin 10)).powersetCard 3 ⊆
      {{a, b, c}, insert d {a, b}, insert d {a, c}, insert d {b, c}} := by
  decide +kernel

def LinkP (m d M : ℕ) (Ms' : List ℕ) : Prop :=
  ∀ F : Finset (Finset (Fin 10)), Fam (m + 1) F → K4free F →
    Rel (F.filter (fun e => fv m ∉ e)) M → d ≤ (F.filter (fun e => fv m ∈ e)).card →
    (F.filter (fun e => fv m ∈ e)).card = d ∧ ∃ σ : Equiv.Perm (Fin 10),
      (∀ x : Fin 10, m + 1 ≤ x.val → σ x = x) ∧ ∃ M' ∈ Ms', Rel (img σ F) M'

theorem link_step (m : ℕ) (hm : m ≤ 9) (B M : ℕ) (Ms' : List ℕ)
    (ctab : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) (cert : Cert)
    (tab : List (ℕ × List ℕ × List ℕ × ℕ))
    (hcert : check (ctab.map Prod.snd) B (m * (m - 1) / 2) (tab.map (·.1)) 0 0 cert = true)
    (htab : ctab.all (TabB m M) = true)
    (hsol : tab.all (solB m M Ms') = true) : LinkP m (B + 1) M Ms' := by
  intro F hF hfree hR hcard
  have hfm : (fv m).val = m := fv_val (by omega)
  have hcl : ∀ i j k, (i, j, k) ∈ ctab.map Prod.snd →
      ¬ (lk m F i = true ∧ lk m F j = true ∧ lk m F k = true) := by
    intro i j k hmem ⟨hi, hj, hk⟩
    obtain ⟨⟨⟨a, b, d⟩, ⟨i', j', k'⟩⟩, hq, hqe⟩ := List.mem_map.mp hmem
    simp only [Prod.mk.injEq] at hqe
    obtain ⟨rfl, rfl, rfl⟩ := hqe
    have ht := List.all_eq_true.mp htab _ hq
    simp only [TabB, decide_eq_true_eq] at ht
    obtain ⟨hab, hbd, hdm, hM, h1, h2, h3⟩ := ht
    have ha : (fv a).val = a := fv_val (by omega)
    have hb : (fv b).val = b := fv_val (by omega)
    have hd : (fv d).val = d := fv_val (by omega)
    have hne : ∀ u v : Fin 10, u.val ≠ v.val → u ≠ v := fun u v h e => h (congrArg Fin.val e)
    have habd : ({fv a, fv b, fv d} : Finset (Fin 10)) ∈ F := by
      have := (hR (fv a) (fv b) (fv d) (hne _ _ (by omega)) (hne _ _ (by omega))
        (hne _ _ (by omega))).mpr hM
      exact (Finset.mem_filter.mp this).1
    obtain ⟨hc4, hsub⟩ := k4sub (fv a) (fv b) (fv d) (fv m) (Fin.lt_def.mpr (by omega))
      (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
    apply hfree _ hc4
    refine hsub.trans ?_
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    simp only [lk, decide_eq_true_eq, h1, h2, h3] at hi hj hk
    rcases hs with rfl | rfl | rfl | rfl <;> assumption
  have hinv : Inv (lk m F) 0 0 := ⟨by simp, by simp⟩
  have hlow : B + 1 ≤ cntb (lk m F) (m * (m - 1) / 2) := hcard.trans (link_card_le m hm F hF)
  obtain ⟨t, htS, htc, hteq⟩ :=
    check_sound _ (m * (m - 1) / 2) (lk m F) hcl B _ cert 0 0 hinv hcert hlow
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp htS
  have hsB := List.all_eq_true.mp hsol s hs
  simp only [solB, Bool.and_eq_true, decide_eq_true_eq] at hsB
  obtain ⟨⟨⟨hp, hfix⟩, hM'⟩, hiso⟩ := hsB
  set σ := mkPerm s.2.1 s.2.2.1 hp with hσ
  refine ⟨?_, σ, hfix, s.2.2.2, List.elem_iff.mp hM', ?_⟩
  · apply le_antisymm _ hcard
    rw [← htc, ← cntb_congr hteq]
    exact link_card_le m hm F hF
  · intro a b c hab hac hbc
    rw [mem_img]
    have himg : ({a, b, c} : Finset (Fin 10)).image σ.symm = {σ.symm a, σ.symm b, σ.symm c} := by
      simp [Finset.image_insert, Finset.image_singleton]
    rw [himg]
    have hi := hiso a b c hab hac hbc
    change memF m M s.1 (σ.symm a) (σ.symm b) (σ.symm c) = _ at hi
    rw [memF_correct m hm F hF M s.1 hR hteq (σ.symm a) (σ.symm b) (σ.symm c)
      (fun h => hab (σ.symm.injective h)) (fun h => hac (σ.symm.injective h))
      (fun h => hbc (σ.symm.injective h)), hi]

def P (m E : ℕ) (Ms : List ℕ) : Prop :=
  ∀ G : Finset (Finset (Fin 10)), Fam m G → K4free G → E ≤ G.card →
    G.card = E ∧ ∃ σ : Equiv.Perm (Fin 10), (∀ x : Fin 10, m ≤ x.val → σ x = x) ∧
      ∃ M ∈ Ms, Rel (img σ G) M

theorem step (m E d : ℕ) (Ms Ms' : List ℕ) (hm : m ≤ 9)
    (harith : ∀ g k, (m + 1) * k ≤ 3 * g → E + d ≤ g → E + k ≤ g)
    (hlink : ∀ M ∈ Ms, LinkP m d M Ms') (hP : P m E Ms) : P (m + 1) (E + d) Ms' := by
  intro G hG hfree hE
  obtain ⟨v, hv, hdeg⟩ := exists_low m hm G hG
  have hfm : (fv m).val = m := fv_val (by omega)
  set τ := Equiv.swap v (fv m) with hτ
  have hG1 : Fam (m + 1) (img τ G) :=
    fam_img τ (m + 1) (swap_lt v (fv m) (m + 1) hv (by omega)) G hG
  have hfree1 := free_img τ G hfree
  have hτm : τ.symm (fv m) = v := by rw [hτ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdeg1 : ((img τ G).filter (fun e => fv m ∈ e)).card = (G.filter (fun e => v ∈ e)).card := by
    rw [filter_mem_img, card_img, hτm]
  set Gm := (img τ G).filter (fun e => fv m ∉ e) with hGm
  have hsplit : ((img τ G).filter (fun e => fv m ∈ e)).card + Gm.card = (img τ G).card :=
    Finset.card_filter_add_card_filter_not (s := img τ G) (p := fun e => fv m ∈ e)
  have hGmF : Fam m Gm := by
    intro e he
    rw [hGm, Finset.mem_filter] at he
    refine ⟨(hG1 e he.1).1, fun x hx => val_lt_of_ne hm ((hG1 e he.1).2 x hx) ?_⟩
    rintro rfl
    exact he.2 hx
  have hfreem : K4free Gm := fun K hK hs => hfree1 K hK (hs.trans (Finset.filter_subset _ _))
  have hcardG1 := card_img τ G
  have hEm : E ≤ Gm.card := by
    have := harith G.card _ hdeg hE
    omega
  obtain ⟨hGmc, σ, hσ, M, hM, hR⟩ := hP Gm hGmF hfreem hEm
  have hσm : σ (fv m) = fv m := hσ _ (by rw [hfm])
  have hσs : σ.symm (fv m) = fv m := by
    rw [Equiv.symm_apply_eq]; exact hσm.symm
  have hG2 : Fam (m + 1) (img σ (img τ G)) := by
    apply fam_img σ (m + 1) _ _ hG1
    intro x hx
    by_cases hxm : x.val < m
    · have := fix_lt σ m hσ x hxm; omega
    · rw [hσ x (by omega)]; exact hx
  have hfree2 := free_img σ _ hfree1
  have hout : (img σ (img τ G)).filter (fun e => fv m ∉ e) = img σ Gm := by
    rw [filter_nmem_img, hσs]
  have hin : ((img σ (img τ G)).filter (fun e => fv m ∈ e)).card =
      ((img τ G).filter (fun e => fv m ∈ e)).card := by
    rw [filter_mem_img, card_img, hσs]
  have hdl : d ≤ ((img σ (img τ G)).filter (fun e => fv m ∈ e)).card := by omega
  obtain ⟨hc, σ', hσ', M', hM', hR'⟩ :=
    hlink M hM _ hG2 hfree2 (by rw [hout]; exact hR) hdl
  refine ⟨by omega, σ' * σ * τ, ?_, M', hM', ?_⟩
  · intro x hx
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    have hxv : x ≠ v := by rintro rfl; omega
    have hxm : x ≠ fv m := by rintro rfl; omega
    rw [hτ, Equiv.swap_apply_of_ne_of_ne hxv hxm, hσ x (by omega), hσ' x hx]
  · rw [← img_img, ← img_img]
    exact hR'

/-! ### Base and final bridge -/

def M3 : ℕ := 2 ^ 12 + 2 ^ 21 + 2 ^ 102 + 2 ^ 120 + 2 ^ 201 + 2 ^ 210

theorem base : P 3 1 [M3] := by
  intro G hG _ hE
  have h3 : ∀ x : Fin 10, x.val < 3 → x ∈ ({0, 1, 2} : Finset (Fin 10)) := by decide
  have hsub : G ⊆ {{0, 1, 2}} := by
    intro e he
    have : e = {0, 1, 2} := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; exact h3 x ((hG e he).2 x hx)
      · rw [(hG e he).1]; decide
    simp [this]
  have hG' : G = {{0, 1, 2}} := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_singleton]; exact hE)
  refine ⟨by rw [hG']; rfl, 1, fun _ _ => rfl, M3, by simp, ?_⟩
  have : img 1 G = G := by unfold img; simp
  rw [this, hG']
  unfold Rel
  decide +kernel

lemma rel_unique (A B : Finset (Finset (Fin 10))) (M : ℕ) (hA : ∀ e ∈ A, e.card = 3)
    (hB : ∀ e ∈ B, e.card = 3) (hRA : Rel A M) (hRB : Rel B M) : A = B := by
  ext e
  constructor
  · intro he
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (hA e he)
    exact (hRB a b c hab hac hbc).mpr ((hRA a b c hab hac hbc).mp he)
  · intro he
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (hB e he)
    exact (hRA a b c hab hac hbc).mpr ((hRB a b c hab hac hbc).mp he)
def M4_0 : ℕ := 2138085182976534603063878206954052022380166245456762560244619135070854335492354152083507988410368

def M5_0 : ℕ := 16660411145466748599293262331098931304325742241739311290064136826300708689518125453805913231843051952756545226884679130846305742848

def M6_0 : ℕ := 25218610020558606431071492662465786748656371432680489645882280245228185796842257886974167867964779716681543327869532286466256937174804208269892759450611428066619392

def M7_0 : ℕ := 140345454302314779149381215220545277436029244252543867574831410408597562666846475605783837682184624737438609468181468806452865912924329184376799557180073774740060757737735961382112306884288280883200

def M7_1 : ℕ := 32767524472817108445249392750285372710250188100086879201576911296315979493022556381944245681717384310483160522624786683965034407329469010241210939411069416379965380532464921307889932463021731442688

def M7_2 : ℕ := 65471241396202171681571689191200803862833593819632278205278690046276769272322374230561251920102532807761288019395420528475822338446316803009669988804160452478464413332234048393434177951136835792896

def M7_3 : ℕ := 60794744222846101306923713359642200652960830810289074079743886444482044907067355582470657607720326749594248793952075019557851820322312158393943809639848655709899578457857135373279556181685813997568

def M8_0 : ℕ := 346098751178176330967670242556733479968253284903637050604277778593552888409200152748884884364942274494268804700894254783160137311353270703089677120203753331315426171166266025744085987747328605259191031532558481685493078809364361216

def M8_1 : ℕ := 181977575893811178832762229042486955221999943716733197952649263814689710497121169518538752267193388184006300829932031845553448911697329484687733381030076812317948319116120981938450193274793561093432793988665133347775394988043759616

def M8_2 : ℕ := 182084364106337788258600456088484247425385402442095295514341869439748109385509118620521850697248555817735462931363878518683412574118419514066269300673807507072742772257293212210449377402945813827375397036056929744458297642529812480

def M8_3 : ℕ := 182084364106343325435339667211727367783723434101377403059441427704528439721870790176661250296723408566860873187843654724391272469530503042805977237160149635693325953587642455161678368474005270246457278189716929061032021131564118016

def M8_4 : ℕ := 279495407463352603669298270402604530163673869925227142549568490340051326992433583913389989713105849536062607365137989548124990422501703211661830696450072261585119025717375901592299825272163569014942179489922948514914320348719837184

def M8_5 : ℕ := 279495407463358140846037481525847650522011901584509250094668048604831657328795255469529389312580702285188017621617765753832850317913786740401538632936414390205702207047725144543528816343223025434024060643582947831488043837754142720

def M9_0 : ℕ := 55159460722594399042465940650701211010091592028643573712734361077112664707886715012221616604321164233828004929242531343510786466118617858423585974931459830061647580051478457896127575030478307162381216205216200997437808268808003779038240813065399366748755460153344

def M9_1 : ℕ := 55220962300885494770167773021200550737057933316629880429325486370622468938238846598122586449818529108573223038869539160239335298830689810010841259763462914492518420481913633233923201773534460040411833414333323903103049435620549780403811440574553979937235727867904

def Ms3 : List ℕ := [M3]

def Ms4 : List ℕ := [M4_0]

def Ms5 : List ℕ := [M5_0]

def Ms6 : List ℕ := [M6_0]

def Ms7 : List ℕ := [M7_0, M7_1, M7_2, M7_3]

def Ms8 : List ℕ := [M8_0, M8_1, M8_2, M8_3, M8_4, M8_5]

def Ms9 : List ℕ := [M9_0, M9_1]

def C3_0 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0, 1, 2), (0, 1, 2))]

def Z3_0 : Cert := (.br 0 (.br 1 (.br 2 (.bad 0 1 2) (.sol [])) (.br 2 (.sol []) (.bnd []))) (.br 1 (.br 2 (.sol []) (.bnd [])) (.bnd [])))

def T3_0 : List (ℕ × List ℕ × List ℕ × ℕ) := [(3, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], M4_0), (5, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9], [1, 0, 2, 3, 4, 5, 6, 7, 8, 9], M4_0), (6, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9], [2, 0, 1, 3, 4, 5, 6, 7, 8, 9], M4_0)]

theorem L3_0 : LinkP 3 (1 + 1) M3 Ms4 :=
  link_step 3 (by norm_num) 1 M3 Ms4 C3_0 Z3_0 T3_0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem P4_ok : P 4 3 Ms4 :=
  step 3 1 (1 + 1) Ms3 Ms4 (by norm_num) (by intro g k h1 h2; omega)
    (by intro M hM; simp only [Ms3, List.mem_singleton] at hM; subst hM; exact L3_0)
    base

def C4_0 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0, 1, 2), (0, 1, 2)), ((0, 1, 3), (0, 3, 4)), ((0, 2, 3), (1, 3, 5))]

def Z4_0 : Cert := (.br 0 (.br 1 (.br 2 (.bad 0 1 2) (.br 3 (.br 4 (.bad 0 3 4) (.br 5 (.bad 1 3 5) (.bnd []))) (.br 4 (.br 5 (.sol []) (.bnd [])) (.bnd [])))) (.br 3 (.br 4 (.bad 0 3 4) (.br 2 (.br 5 (.sol []) (.bnd [])) (.bnd []))) (.br 2 (.br 4 (.br 5 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])))) (.br 1 (.br 3 (.br 5 (.bad 1 3 5) (.br 2 (.br 4 (.sol []) (.bnd [])) (.bnd []))) (.br 2 (.br 4 (.br 5 (.sol []) (.bnd [])) (.bnd [])) (.bnd []))) (.br 2 (.br 3 (.br 4 (.br 5 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))

def T4_0 : List (ℕ × List ℕ × List ℕ × ℕ) := [(51, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], M5_0), (45, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9], [0, 1, 3, 2, 4, 5, 6, 7, 8, 9], M5_0), (53, [1, 0, 3, 4, 2, 5, 6, 7, 8, 9], [1, 0, 4, 2, 3, 5, 6, 7, 8, 9], M5_0), (30, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9], [0, 2, 3, 1, 4, 5, 6, 7, 8, 9], M5_0), (54, [1, 3, 0, 4, 2, 5, 6, 7, 8, 9], [2, 0, 4, 1, 3, 5, 6, 7, 8, 9], M5_0), (60, [1, 3, 4, 0, 2, 5, 6, 7, 8, 9], [3, 0, 4, 1, 2, 5, 6, 7, 8, 9], M5_0)]

theorem L4_0 : LinkP 4 (3 + 1) M4_0 Ms5 :=
  link_step 4 (by norm_num) 3 M4_0 Ms5 C4_0 Z4_0 T4_0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem P5_ok : P 5 7 Ms5 :=
  step 4 3 (3 + 1) Ms4 Ms5 (by norm_num) (by intro g k h1 h2; omega)
    (by intro M hM; simp only [Ms4, List.mem_singleton] at hM; subst hM; exact L4_0)
    P4_ok

def C5_0 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0, 1, 2), (0, 1, 2)), ((0, 1, 3), (0, 3, 4)), ((0, 1, 4), (0, 6, 7)), ((0, 2, 3), (1, 3, 5)), ((0, 2, 4), (1, 6, 8)), ((1, 3, 4), (4, 7, 9)), ((2, 3, 4), (5, 8, 9))]

def Z5_0 : Cert := (.br 0 (.bnd [(0, 1, 2), (0, 3, 4), (0, 6, 7), (5, 8, 9)]) (.br 1 (.bnd [(1, 3, 5), (1, 6, 8), (4, 7, 9)]) (.br 9 (.bnd [(4, 7, 9), (5, 8, 9)]) (.br 2 (.br 3 (.br 4 (.br 5 (.br 6 (.br 7 (.br 8 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])))))

def T5_0 : List (ℕ × List ℕ × List ℕ × ℕ) := [(508, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], M6_0)]

theorem L5_0 : LinkP 5 (6 + 1) M5_0 Ms6 :=
  link_step 5 (by norm_num) 6 M5_0 Ms6 C5_0 Z5_0 T5_0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem P6_ok : P 6 14 Ms6 :=
  step 5 7 (6 + 1) Ms5 Ms6 (by norm_num) (by intro g k h1 h2; omega)
    (by intro M hM; simp only [Ms5, List.mem_singleton] at hM; subst hM; exact L5_0)
    P5_ok

def C6_0 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0, 1, 2), (0, 1, 2)), ((0, 1, 3), (0, 3, 4)), ((0, 1, 4), (0, 6, 7)), ((0, 2, 3), (1, 3, 5)), ((0, 2, 4), (1, 6, 8)), ((0, 3, 5), (3, 10, 13)), ((0, 4, 5), (6, 10, 14)), ((1, 2, 5), (2, 11, 12)), ((1, 3, 4), (4, 7, 9)), ((1, 3, 5), (4, 11, 13)), ((1, 4, 5), (7, 11, 14)), ((2, 3, 4), (5, 8, 9)), ((2, 3, 5), (5, 12, 13)), ((2, 4, 5), (8, 12, 14))]

def Z6_0 : Cert := (.br 0 (.br 1 (.br 2 (.bad 0 1 2) (.br 3 (.br 4 (.bad 0 3 4) (.br 5 (.bad 1 3 5) (.br 6 (.br 7 (.bad 0 6 7) (.br 8 (.bad 1 6 8) (.br 10 (.br 13 (.bad 3 10 13) (.br 14 (.bad 6 10 14) (.bnd []))) (.br 9 (.br 11 (.br 12 (.br 13 (.br 14 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))) (.br 14 (.bnd [(3, 10, 13), (7, 11, 14), (8, 12, 14)]) (.br 10 (.br 13 (.bad 3 10 13) (.br 7 (.br 8 (.br 9 (.br 11 (.br 12 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))) (.br 7 (.br 8 (.br 9 (.br 11 (.br 12 (.br 13 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))))) (.br 6 (.br 7 (.bad 0 6 7) (.br 8 (.bad 1 6 8) (.br 13 (.bnd [(6, 10, 14), (4, 11, 13), (5, 12, 13)]) (.br 10 (.br 14 (.bad 6 10 14) (.br 4 (.br 5 (.br 9 (.br 11 (.br 12 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))) (.br 4 (.br 5 (.br 9 (.br 11 (.br 12 (.br 14 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])))))) (.br 4 (.br 5 (.br 7 (.br 9 (.bad 4 7 9) (.br 11 (.br 13 (.bad 4 11 13) (.br 14 (.bad 7 11 14) (.br 8 (.br 10 (.br 12 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])))) (.br 12 (.br 13 (.bad 5 12 13) (.bnd [(8, 12, 14)])) (.br 8 (.br 10 (.br 13 (.br 14 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))) (.br 8 (.br 9 (.bad 5 8 9) (.bnd [(4, 11, 13), (8, 12, 14)])) (.br 13 (.br 11 (.bad 4 11 13) (.br 12 (.bad 5 12 13) (.bnd []))) (.br 9 (.br 10 (.br 11 (.br 12 (.br 14 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))) (.bnd [(4, 7, 9), (4, 11, 13), (8, 12, 14)])) (.br 5 (.bnd [(5, 8, 9), (5, 12, 13), (7, 11, 14)]) (.br 14 (.bnd [(7, 11, 14), (8, 12, 14)]) (.br 7 (.br 8 (.br 9 (.br 10 (.br 11 (.br 12 (.br 13 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])))))))) (.br 4 (.br 3 (.bad 0 3 4) (.br 7 (.br 6 (.bad 0 6 7) (.br 9 (.bad 4 7 9) (.br 11 (.br 13 (.bad 4 11 13) (.br 14 (.bad 7 11 14) (.bnd [(2, 11, 12)]))) (.br 12 (.bnd [(5, 12, 13), (8, 12, 14)]) (.br 2 (.br 5 (.br 8 (.br 10 (.br 13 (.br 14 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])))))) (.br 12 (.br 5 (.br 13 (.bad 5 12 13) (.bnd [(2, 11, 12), (5, 8, 9), (6, 10, 14)])) (.br 11 (.br 2 (.bad 2 11 12) (.br 13 (.bad 4 11 13) (.bnd [(8, 12, 14)]))) (.br 14 (.br 8 (.bad 8 12 14) (.bnd [(6, 10, 14)])) (.br 2 (.br 6 (.br 8 (.br 9 (.br 10 (.br 13 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))) (.bnd [(4, 11, 13), (6, 10, 14), (5, 8, 9)])))) (.br 12 (.br 14 (.br 8 (.bad 8 12 14) (.br 6 (.br 7 (.bad 0 6 7) (.br 10 (.bad 6 10 14) (.bnd [(2, 11, 12), (5, 12, 13)]))) (.br 11 (.br 2 (.bad 2 11 12) (.br 7 (.bad 7 11 14) (.bnd [(5, 12, 13)]))) (.br 13 (.br 5 (.bad 5 12 13) (.bnd [(3, 10, 13)])) (.br 2 (.br 3 (.br 5 (.br 7 (.br 9 (.br 10 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])))))) (.br 5 (.br 13 (.bad 5 12 13) (.bnd [(0, 6, 7), (2, 11, 12), (5, 8, 9)])) (.bnd [(0, 6, 7), (2, 11, 12), (3, 10, 13)]))) (.br 6 (.br 7 (.bad 0 6 7) (.br 10 (.br 14 (.bad 6 10 14) (.bnd [(3, 10, 13), (5, 8, 9)])) (.br 5 (.br 8 (.br 9 (.bad 5 8 9) (.br 2 (.br 3 (.br 11 (.br 13 (.br 14 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))) (.br 2 (.br 3 (.br 9 (.br 11 (.br 13 (.br 14 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))) (.br 2 (.br 3 (.br 8 (.br 9 (.br 11 (.br 13 (.br 14 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))) (.bnd [(3, 10, 13), (7, 11, 14), (5, 8, 9)]))))) (.br 5 (.br 8 (.br 9 (.bad 5 8 9) (.br 11 (.br 12 (.br 2 (.bad 2 11 12) (.br 13 (.bad 5 12 13) (.br 14 (.bad 8 12 14) (.br 1 (.br 3 (.bad 1 3 5) (.br 6 (.bad 1 6 8) (.bnd []))) (.br 3 (.br 4 (.br 6 (.br 7 (.br 10 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])))))) (.br 1 (.br 3 (.bad 1 3 5) (.br 6 (.bad 1 6 8) (.bnd [(4, 11, 13), (7, 11, 14)]))) (.br 10 (.br 13 (.br 3 (.bad 3 10 13) (.br 4 (.bad 4 11 13) (.bnd [(6, 10, 14)]))) (.br 14 (.br 6 (.bad 6 10 14) (.br 7 (.bad 7 11 14) (.bnd []))) (.br 2 (.br 3 (.br 4 (.br 6 (.br 7 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])))) (.bnd [(4, 11, 13), (7, 11, 14)])))) (.br 1 (.br 3 (.bad 1 3 5) (.br 6 (.bad 1 6 8) (.br 12 (.br 13 (.bad 5 12 13) (.br 14 (.bad 8 12 14) (.bnd []))) (.br 2 (.br 4 (.br 7 (.br 10 (.br 13 (.br 14 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))) (.br 10 (.br 12 (.br 13 (.bad 5 12 13) (.br 14 (.bad 8 12 14) (.br 2 (.br 3 (.br 4 (.br 6 (.br 7 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])))) (.bnd [(3, 10, 13), (6, 10, 14)])) (.br 12 (.br 13 (.bad 5 12 13) (.br 14 (.bad 8 12 14) (.bnd []))) (.br 2 (.br 3 (.br 4 (.br 6 (.br 7 (.br 13 (.br 14 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))))) (.br 11 (.br 13 (.br 4 (.bad 4 11 13) (.br 12 (.bad 5 12 13) (.br 3 (.br 1 (.bad 1 3 5) (.br 10 (.bad 3 10 13) (.bnd [(7, 11, 14)]))) (.br 14 (.br 7 (.bad 7 11 14) (.bnd [(6, 10, 14)])) (.br 1 (.br 2 (.br 6 (.br 7 (.br 9 (.br 10 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])))))) (.br 7 (.br 14 (.bad 7 11 14) (.bnd [(1, 3, 5), (2, 11, 12), (4, 7, 9)])) (.bnd [(1, 3, 5), (2, 11, 12), (6, 10, 14)]))) (.bnd [(1, 3, 5), (5, 12, 13), (6, 10, 14), (4, 7, 9)]))) (.br 11 (.br 14 (.br 7 (.bad 7 11 14) (.br 6 (.br 10 (.bad 6 10 14) (.bnd [(1, 6, 8), (2, 11, 12), (4, 11, 13)])) (.br 12 (.br 2 (.bad 2 11 12) (.br 8 (.bad 8 12 14) (.bnd [(4, 11, 13)]))) (.br 13 (.br 4 (.bad 4 11 13) (.bnd [(3, 10, 13)])) (.br 1 (.br 2 (.br 3 (.br 4 (.br 8 (.br 9 (.br 10 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])))))) (.br 4 (.br 13 (.bad 4 11 13) (.bnd [(2, 11, 12), (4, 7, 9), (1, 6, 8)])) (.bnd [(2, 11, 12), (1, 6, 8), (3, 10, 13)]))) (.br 6 (.br 8 (.br 1 (.bad 1 6 8) (.br 10 (.br 14 (.bad 6 10 14) (.bnd [(3, 10, 13), (4, 7, 9)])) (.bnd [(8, 12, 14), (4, 7, 9)]))) (.br 10 (.br 14 (.bad 6 10 14) (.bnd [(3, 10, 13), (4, 7, 9)])) (.br 4 (.br 7 (.br 9 (.bad 4 7 9) (.br 1 (.br 2 (.br 3 (.br 12 (.br 13 (.br 14 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))) (.br 1 (.br 2 (.br 3 (.br 9 (.br 12 (.br 13 (.br 14 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))) (.br 1 (.br 2 (.br 3 (.br 7 (.br 9 (.br 12 (.br 13 (.br 14 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))) (.bnd [(3, 10, 13), (4, 7, 9), (8, 12, 14)])))))

def T6_0 : List (ℕ × List ℕ × List ℕ × ℕ) := [(31307, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], M7_0), (8075, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], M7_1), (15243, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], M7_2), (7795, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9], [0, 1, 2, 4, 3, 5, 6, 7, 8, 9], M7_1), (23155, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9], [0, 1, 2, 4, 3, 5, 6, 7, 8, 9], M7_2), (7603, [3, 0, 5, 1, 2, 4, 6, 7, 8, 9], [1, 3, 4, 0, 5, 2, 6, 7, 8, 9], M7_0), (26035, [3, 0, 5, 1, 2, 4, 6, 7, 8, 9], [1, 3, 4, 0, 5, 2, 6, 7, 8, 9], M7_2), (24115, [5, 1, 2, 4, 3, 0, 6, 7, 8, 9], [5, 1, 2, 4, 3, 0, 6, 7, 8, 9], M7_1), (16259, [5, 1, 2, 3, 4, 0, 6, 7, 8, 9], [5, 1, 2, 3, 4, 0, 6, 7, 8, 9], M7_1), (26037, [3, 0, 5, 1, 2, 4, 6, 7, 8, 9], [1, 3, 4, 0, 5, 2, 6, 7, 8, 9], M7_1), (14165, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], M7_3), (22189, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9], [0, 1, 2, 4, 3, 5, 6, 7, 8, 9], M7_3), (26989, [1, 4, 3, 0, 5, 2, 6, 7, 8, 9], [3, 0, 5, 2, 1, 4, 6, 7, 8, 9], M7_2), (27245, [1, 4, 3, 0, 5, 2, 6, 7, 8, 9], [3, 0, 5, 2, 1, 4, 6, 7, 8, 9], M7_1), (27469, [1, 4, 3, 5, 0, 2, 6, 7, 8, 9], [4, 0, 5, 2, 1, 3, 6, 7, 8, 9], M7_1), (7672, [4, 0, 5, 1, 2, 3, 6, 7, 8, 9], [1, 3, 4, 5, 0, 2, 6, 7, 8, 9], M7_2), (3580, [4, 0, 5, 1, 2, 3, 6, 7, 8, 9], [1, 3, 4, 5, 0, 2, 6, 7, 8, 9], M7_1), (26038, [3, 5, 0, 1, 2, 4, 6, 7, 8, 9], [2, 3, 4, 0, 5, 1, 6, 7, 8, 9], M7_1), (5628, [4, 5, 0, 1, 2, 3, 6, 7, 8, 9], [2, 3, 4, 5, 0, 1, 6, 7, 8, 9], M7_1), (25084, [1, 3, 4, 0, 5, 2, 6, 7, 8, 9], [3, 0, 5, 1, 2, 4, 6, 7, 8, 9], M7_0), (12006, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9], [0, 2, 1, 3, 4, 5, 6, 7, 8, 9], M7_3), (20254, [0, 2, 1, 4, 3, 5, 6, 7, 8, 9], [0, 2, 1, 4, 3, 5, 6, 7, 8, 9], M7_3), (28894, [1, 3, 4, 0, 5, 2, 6, 7, 8, 9], [3, 0, 5, 1, 2, 4, 6, 7, 8, 9], M7_2), (29278, [1, 3, 4, 0, 5, 2, 6, 7, 8, 9], [3, 0, 5, 1, 2, 4, 6, 7, 8, 9], M7_1), (29390, [1, 3, 4, 5, 0, 2, 6, 7, 8, 9], [4, 0, 5, 1, 2, 3, 6, 7, 8, 9], M7_1)]

theorem L6_0 : LinkP 6 (8 + 1) M6_0 Ms7 :=
  link_step 6 (by norm_num) 8 M6_0 Ms7 C6_0 Z6_0 T6_0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem P7_ok : P 7 23 Ms7 :=
  step 6 14 (8 + 1) Ms6 Ms7 (by norm_num) (by intro g k h1 h2; omega)
    (by intro M hM; simp only [Ms6, List.mem_singleton] at hM; subst hM; exact L6_0)
    P6_ok

def C7_0 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0, 1, 2), (0, 1, 2)), ((0, 1, 3), (0, 3, 4)), ((0, 1, 4), (0, 6, 7)), ((0, 1, 6), (0, 15, 16)), ((0, 2, 3), (1, 3, 5)), ((0, 2, 4), (1, 6, 8)), ((0, 2, 6), (1, 15, 17)), ((0, 3, 5), (3, 10, 13)), ((0, 3, 6), (3, 15, 18)), ((0, 4, 5), (6, 10, 14)), ((0, 4, 6), (6, 15, 19)), ((1, 2, 5), (2, 11, 12)), ((1, 3, 4), (4, 7, 9)), ((1, 3, 5), (4, 11, 13)), ((1, 4, 5), (7, 11, 14)), ((1, 5, 6), (11, 16, 20)), ((2, 3, 4), (5, 8, 9)), ((2, 3, 5), (5, 12, 13)), ((2, 4, 5), (8, 12, 14)), ((2, 5, 6), (12, 17, 20)), ((3, 4, 6), (9, 18, 19)), ((3, 5, 6), (13, 18, 20)), ((4, 5, 6), (14, 19, 20))]

def Z7_0 : Cert := (.br 0 (.br 1 (.br 2 (.bad 0 1 2) (.br 3 (.br 4 (.bad 0 3 4) (.br 5 (.bad 1 3 5) (.br 6 (.br 7 (.bad 0 6 7) (.br 8 (.bad 1 6 8) (.bnd [(0, 15, 16), (3, 10, 13), (12, 17, 20), (9, 18, 19)]))) (.bnd [(0, 15, 16), (3, 10, 13), (7, 11, 14), (12, 17, 20), (9, 18, 19)])))) (.br 6 (.br 7 (.bad 0 6 7) (.br 8 (.bad 1 6 8) (.bnd [(0, 15, 16), (6, 10, 14), (4, 11, 13), (12, 17, 20), (9, 18, 19)]))) (.br 20 (.br 9 (.br 11 (.br 16 (.bad 11 16 20) (.br 12 (.br 17 (.bad 12 17 20) (.br 13 (.br 4 (.bad 4 11 13) (.br 5 (.bad 5 12 13) (.br 18 (.bad 13 18 20) (.bnd [(7, 11, 14)])))) (.bnd [(4, 7, 9), (5, 8, 9), (9, 18, 19)]))) (.bnd [(1, 15, 17), (4, 7, 9), (5, 8, 9), (9, 18, 19)]))) (.bnd [(0, 15, 16), (4, 7, 9), (5, 8, 9), (12, 17, 20), (9, 18, 19)])) (.br 11 (.br 16 (.bad 11 16 20) (.br 12 (.br 17 (.bad 12 17 20) (.br 13 (.br 4 (.bad 4 11 13) (.br 5 (.bad 5 12 13) (.br 18 (.bad 13 18 20) (.bnd [(7, 11, 14)])))) (.br 14 (.br 7 (.bad 7 11 14) (.br 8 (.bad 8 12 14) (.br 19 (.bad 14 19 20) (.bnd [])))) (.br 4 (.br 5 (.br 7 (.br 8 (.br 10 (.br 15 (.br 18 (.br 19 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))) (.bnd [(1, 15, 17), (4, 11, 13), (7, 11, 14)]))) (.bnd [(0, 15, 16), (12, 17, 20), (13, 18, 20), (14, 19, 20)]))) (.br 9 (.br 4 (.br 7 (.bad 4 7 9) (.bnd [(0, 15, 16), (4, 11, 13), (5, 8, 9), (9, 18, 19)])) (.bnd [(0, 15, 16), (5, 8, 9), (9, 18, 19), (7, 11, 14)])) (.br 11 (.br 12 (.br 13 (.br 4 (.bad 4 11 13) (.br 5 (.bad 5 12 13) (.bnd [(0, 15, 16), (7, 11, 14)]))) (.br 14 (.br 7 (.bad 7 11 14) (.br 8 (.bad 8 12 14) (.bnd [(0, 15, 16)]))) (.br 15 (.br 16 (.bad 0 15 16) (.br 17 (.bad 1 15 17) (.bnd []))) (.br 4 (.br 5 (.br 7 (.br 8 (.br 10 (.br 16 (.br 17 (.br 18 (.br 19 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))) (.bnd [(0, 15, 16), (4, 11, 13), (7, 11, 14)])) (.br 12 (.bnd [(0, 15, 16), (5, 12, 13), (8, 12, 14)]) (.br 15 (.br 16 (.bad 0 15 16) (.br 17 (.bad 1 15 17) (.bnd []))) (.br 4 (.br 5 (.br 7 (.br 8 (.br 10 (.br 13 (.br 14 (.br 16 (.br 17 (.br 18 (.br 19 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])))))))))) (.br 11 (.br 12 (.br 2 (.bad 2 11 12) (.bnd [(0, 3, 4), (0, 6, 7), (0, 15, 16), (5, 12, 13), (8, 12, 14), (12, 17, 20), (9, 18, 19)])) (.br 3 (.br 4 (.bad 0 3 4) (.br 6 (.br 7 (.bad 0 6 7) (.br 15 (.br 16 (.bad 0 15 16) (.br 18 (.bad 3 15 18) (.br 19 (.bad 6 15 19) (.bnd [(3, 10, 13), (5, 8, 9)])))) (.br 20 (.br 16 (.bad 11 16 20) (.bnd [(3, 10, 13), (14, 19, 20), (5, 8, 9)])) (.br 9 (.bnd [(3, 10, 13), (5, 8, 9), (9, 18, 19)]) (.br 10 (.br 13 (.bad 3 10 13) (.br 14 (.bad 6 10 14) (.bnd []))) (.br 2 (.br 5 (.br 8 (.br 13 (.br 14 (.br 16 (.br 17 (.br 18 (.br 19 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))))) (.br 18 (.br 15 (.bad 3 15 18) (.bnd [(3, 10, 13), (7, 11, 14), (11, 16, 20), (9, 18, 19)])) (.bnd [(0, 15, 16), (3, 10, 13), (7, 11, 14), (5, 8, 9)])))) (.br 6 (.br 7 (.bad 0 6 7) (.br 19 (.br 15 (.bad 6 15 19) (.bnd [(6, 10, 14), (4, 11, 13), (11, 16, 20), (9, 18, 19)])) (.bnd [(0, 15, 16), (6, 10, 14), (4, 11, 13), (5, 8, 9)]))) (.br 9 (.br 20 (.br 16 (.bad 11 16 20) (.br 4 (.br 7 (.bad 4 7 9) (.br 13 (.bad 4 11 13) (.bnd [(5, 8, 9), (9, 18, 19)]))) (.bnd [(7, 11, 14), (5, 8, 9), (9, 18, 19)]))) (.bnd [(0, 15, 16), (4, 7, 9), (5, 8, 9), (9, 18, 19)])) (.br 20 (.br 16 (.bad 11 16 20) (.br 13 (.br 4 (.bad 4 11 13) (.br 18 (.bad 13 18 20) (.bnd [(7, 11, 14)]))) (.br 14 (.br 7 (.bad 7 11 14) (.br 19 (.bad 14 19 20) (.bnd []))) (.br 2 (.br 4 (.br 5 (.br 7 (.br 8 (.br 10 (.br 15 (.br 17 (.br 18 (.br 19 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))) (.bnd [(0, 15, 16), (4, 11, 13), (7, 11, 14)])))))) (.br 3 (.br 4 (.bad 0 3 4) (.br 6 (.br 7 (.bad 0 6 7) (.br 12 (.bnd [(0, 15, 16), (3, 10, 13), (8, 12, 14), (12, 17, 20), (9, 18, 19)]) (.bnd [(0, 15, 16), (3, 10, 13), (5, 8, 9), (14, 19, 20)]))) (.br 12 (.bnd [(0, 15, 16), (3, 10, 13), (8, 12, 14), (12, 17, 20), (9, 18, 19)]) (.bnd [(0, 15, 16), (3, 10, 13), (5, 8, 9), (14, 19, 20)])))) (.br 6 (.br 7 (.bad 0 6 7) (.br 12 (.bnd [(0, 15, 16), (6, 10, 14), (5, 12, 13), (12, 17, 20), (9, 18, 19)]) (.bnd [(0, 15, 16), (6, 10, 14), (5, 8, 9), (13, 18, 20)]))) (.br 9 (.bnd [(0, 15, 16), (4, 7, 9), (5, 8, 9), (9, 18, 19), (12, 17, 20)]) (.br 12 (.bnd [(0, 15, 16), (5, 12, 13), (8, 12, 14), (12, 17, 20)]) (.br 20 (.bnd [(0, 15, 16), (13, 18, 20), (14, 19, 20)]) (.br 15 (.br 16 (.bad 0 15 16) (.br 2 (.br 4 (.br 5 (.br 7 (.br 8 (.br 10 (.br 13 (.br 14 (.br 17 (.br 18 (.br 19 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))) (.br 2 (.br 4 (.br 5 (.br 7 (.br 8 (.br 10 (.br 13 (.br 14 (.br 16 (.br 17 (.br 18 (.br 19 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])))))))))) (.br 11 (.br 12 (.br 2 (.bad 2 11 12) (.br 13 (.br 4 (.bad 4 11 13) (.br 5 (.bad 5 12 13) (.bnd [(3, 10, 13), (7, 11, 14), (11, 16, 20), (1, 6, 8), (9, 18, 19)]))) (.br 14 (.br 7 (.bad 7 11 14) (.br 8 (.bad 8 12 14) (.bnd [(6, 10, 14), (11, 16, 20), (1, 3, 5), (9, 18, 19)]))) (.br 1 (.bnd [(1, 3, 5), (1, 6, 8), (1, 15, 17), (11, 16, 20), (4, 7, 9)]) (.br 9 (.bnd [(4, 7, 9), (11, 16, 20), (5, 8, 9), (9, 18, 19)]) (.br 15 (.bnd [(3, 15, 18), (6, 15, 19), (11, 16, 20)]) (.br 20 (.br 16 (.bad 11 16 20) (.br 17 (.bad 12 17 20) (.bnd []))) (.br 3 (.br 4 (.br 5 (.br 6 (.br 7 (.br 8 (.br 10 (.br 16 (.br 17 (.br 18 (.br 19 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))))))) (.br 1 (.bnd [(1, 3, 5), (1, 6, 8), (1, 15, 17), (4, 11, 13), (7, 11, 14), (11, 16, 20), (9, 18, 19)]) (.br 9 (.br 13 (.br 4 (.bad 4 11 13) (.bnd [(3, 10, 13), (7, 11, 14), (11, 16, 20), (5, 8, 9), (9, 18, 19)])) (.bnd [(4, 7, 9), (11, 16, 20), (5, 8, 9), (9, 18, 19), (6, 10, 14)])) (.br 13 (.br 4 (.bad 4 11 13) (.bnd [(3, 10, 13), (7, 11, 14), (11, 16, 20), (6, 15, 19)])) (.br 14 (.br 7 (.bad 7 11 14) (.bnd [(6, 10, 14), (11, 16, 20), (3, 15, 18)])) (.br 15 (.bnd [(3, 15, 18), (6, 15, 19), (11, 16, 20)]) (.br 16 (.br 20 (.bad 11 16 20) (.br 2 (.br 3 (.br 4 (.br 5 (.br 6 (.br 7 (.br 8 (.br 10 (.br 17 (.br 18 (.br 19 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))) (.br 2 (.br 3 (.br 4 (.br 5 (.br 6 (.br 7 (.br 8 (.br 10 (.br 17 (.br 18 (.br 19 (.br 20 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))))))) (.br 1 (.br 3 (.br 5 (.bad 1 3 5) (.br 6 (.br 8 (.bad 1 6 8) (.br 15 (.br 17 (.bad 1 15 17) (.br 18 (.bad 3 15 18) (.br 19 (.bad 6 15 19) (.bnd [(3, 10, 13), (4, 7, 9)])))) (.br 20 (.bnd [(3, 10, 13), (12, 17, 20), (14, 19, 20), (4, 7, 9)]) (.br 9 (.bnd [(3, 10, 13), (4, 7, 9), (9, 18, 19)]) (.br 10 (.br 13 (.bad 3 10 13) (.br 14 (.bad 6 10 14) (.bnd []))) (.br 2 (.br 4 (.br 7 (.br 12 (.br 13 (.br 14 (.br 16 (.br 17 (.br 18 (.br 19 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))))) (.br 18 (.br 15 (.bad 3 15 18) (.br 20 (.br 13 (.bad 13 18 20) (.br 9 (.br 19 (.bad 9 18 19) (.bnd [(4, 7, 9), (12, 17, 20)])) (.bnd [(12, 17, 20), (14, 19, 20)]))) (.bnd [(3, 10, 13), (9, 18, 19), (8, 12, 14)]))) (.bnd [(1, 15, 17), (3, 10, 13), (4, 7, 9), (8, 12, 14)])))) (.br 6 (.br 8 (.bad 1 6 8) (.br 19 (.br 15 (.bad 6 15 19) (.br 20 (.br 14 (.bad 14 19 20) (.br 9 (.br 18 (.bad 9 18 19) (.bnd [(4, 7, 9), (12, 17, 20)])) (.bnd [(12, 17, 20), (13, 18, 20)]))) (.bnd [(6, 10, 14), (9, 18, 19), (5, 12, 13)]))) (.bnd [(1, 15, 17), (6, 10, 14), (4, 7, 9), (5, 12, 13)]))) (.br 9 (.br 12 (.br 20 (.br 17 (.bad 12 17 20) (.br 5 (.br 8 (.bad 5 8 9) (.br 13 (.bad 5 12 13) (.bnd [(4, 7, 9), (9, 18, 19)]))) (.bnd [(4, 7, 9), (8, 12, 14), (9, 18, 19)]))) (.bnd [(1, 15, 17), (4, 7, 9), (5, 8, 9), (9, 18, 19)])) (.bnd [(1, 15, 17), (4, 7, 9), (5, 8, 9), (9, 18, 19)])) (.br 12 (.br 20 (.br 17 (.bad 12 17 20) (.br 13 (.br 5 (.bad 5 12 13) (.br 18 (.bad 13 18 20) (.bnd [(8, 12, 14)]))) (.br 14 (.br 8 (.bad 8 12 14) (.br 19 (.bad 14 19 20) (.bnd []))) (.br 2 (.br 4 (.br 5 (.br 7 (.br 8 (.br 10 (.br 15 (.br 16 (.br 18 (.br 19 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))) (.bnd [(1, 15, 17), (5, 12, 13), (8, 12, 14)])) (.br 20 (.bnd [(1, 15, 17), (13, 18, 20), (14, 19, 20)]) (.br 15 (.br 17 (.bad 1 15 17) (.br 2 (.br 4 (.br 5 (.br 7 (.br 8 (.br 10 (.br 13 (.br 14 (.br 16 (.br 18 (.br 19 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))) (.br 2 (.br 4 (.br 5 (.br 7 (.br 8 (.br 10 (.br 13 (.br 14 (.br 16 (.br 17 (.br 18 (.br 19 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])))))))) (.br 9 (.br 12 (.br 13 (.br 5 (.bad 5 12 13) (.bnd [(3, 10, 13), (4, 7, 9), (8, 12, 14), (12, 17, 20), (9, 18, 19)])) (.bnd [(4, 7, 9), (5, 8, 9), (12, 17, 20), (9, 18, 19), (6, 10, 14)])) (.br 18 (.br 19 (.bad 9 18 19) (.bnd [(3, 15, 18), (4, 7, 9), (5, 8, 9), (13, 18, 20), (6, 10, 14)])) (.bnd [(4, 7, 9), (5, 8, 9), (3, 10, 13), (6, 15, 19)]))) (.br 12 (.br 13 (.br 5 (.bad 5 12 13) (.bnd [(3, 10, 13), (8, 12, 14), (12, 17, 20), (6, 15, 19)])) (.br 14 (.br 8 (.bad 8 12 14) (.bnd [(6, 10, 14), (12, 17, 20), (3, 15, 18)])) (.br 15 (.bnd [(3, 15, 18), (6, 15, 19), (12, 17, 20)]) (.br 17 (.br 20 (.bad 12 17 20) (.br 2 (.br 3 (.br 4 (.br 5 (.br 6 (.br 7 (.br 8 (.br 10 (.br 16 (.br 18 (.br 19 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))) (.br 2 (.br 3 (.br 4 (.br 5 (.br 6 (.br 7 (.br 8 (.br 10 (.br 16 (.br 18 (.br 19 (.br 20 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])))))) (.br 3 (.br 6 (.br 10 (.br 13 (.bad 3 10 13) (.br 14 (.bad 6 10 14) (.br 15 (.br 18 (.bad 3 15 18) (.br 19 (.bad 6 15 19) (.bnd []))) (.br 2 (.br 4 (.br 5 (.br 7 (.br 8 (.br 16 (.br 17 (.br 18 (.br 19 (.br 20 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))) (.br 15 (.br 18 (.bad 3 15 18) (.br 19 (.bad 6 15 19) (.br 2 (.br 4 (.br 5 (.br 7 (.br 8 (.br 13 (.br 14 (.br 16 (.br 17 (.br 20 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])))) (.br 20 (.bnd [(13, 18, 20), (14, 19, 20)]) (.br 2 (.br 4 (.br 5 (.br 7 (.br 8 (.br 13 (.br 14 (.br 16 (.br 17 (.br 18 (.br 19 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))) (.bnd [(3, 10, 13), (3, 15, 18), (14, 19, 20)])) (.br 6 (.bnd [(6, 10, 14), (6, 15, 19), (13, 18, 20)]) (.br 20 (.bnd [(13, 18, 20), (14, 19, 20)]) (.br 2 (.br 4 (.br 5 (.br 7 (.br 8 (.br 10 (.br 13 (.br 14 (.br 15 (.br 16 (.br 17 (.br 18 (.br 19 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))))))))

def T7_0 : List (ℕ × List ℕ × List ℕ × ℕ) := [(1875379, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], M8_0), (990643, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], M8_1), (1009075, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], M8_2), (1010029, [1, 7, 3, 0, 5, 2, 4, 6, 8, 9], [3, 0, 5, 2, 6, 4, 7, 1, 8, 9], M8_1), (2002357, [0, 1, 6, 3, 4, 5, 2, 7, 8, 9], [0, 1, 6, 3, 4, 5, 2, 7, 8, 9], M8_1), (976309, [0, 1, 6, 3, 4, 5, 2, 7, 8, 9], [0, 1, 6, 3, 4, 5, 2, 7, 8, 9], M8_2), (1009077, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], M8_3), (990712, [5, 1, 2, 3, 4, 0, 6, 7, 8, 9], [5, 1, 2, 3, 4, 0, 6, 7, 8, 9], M8_2), (986620, [5, 1, 2, 3, 4, 0, 6, 7, 8, 9], [5, 1, 2, 3, 4, 0, 6, 7, 8, 9], M8_3), (1969660, [5, 1, 6, 3, 4, 0, 2, 7, 8, 9], [5, 1, 6, 3, 4, 0, 2, 7, 8, 9], M8_2), (1011934, [1, 3, 7, 0, 5, 2, 4, 6, 8, 9], [3, 0, 5, 1, 6, 4, 7, 2, 8, 9], M8_1), (1938870, [0, 6, 1, 3, 4, 5, 2, 7, 8, 9], [0, 2, 6, 3, 4, 5, 1, 7, 8, 9], M8_1), (910774, [0, 6, 1, 3, 4, 5, 2, 7, 8, 9], [0, 2, 6, 3, 4, 5, 1, 7, 8, 9], M8_2), (1009078, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9], [0, 2, 1, 3, 4, 5, 6, 7, 8, 9], M8_3), (988668, [5, 2, 1, 3, 4, 0, 6, 7, 8, 9], [5, 2, 1, 3, 4, 0, 6, 7, 8, 9], M8_3), (1906172, [5, 6, 1, 3, 4, 0, 2, 7, 8, 9], [5, 2, 6, 3, 4, 0, 1, 7, 8, 9], M8_2), (2033148, [5, 2, 6, 3, 4, 0, 1, 7, 8, 9], [5, 6, 1, 3, 4, 0, 2, 7, 8, 9], M8_3), (1303036, [1, 3, 4, 0, 5, 2, 7, 6, 8, 9], [3, 0, 5, 1, 2, 4, 7, 6, 8, 9], M8_1), (1008124, [1, 3, 4, 0, 5, 2, 7, 6, 8, 9], [3, 0, 5, 1, 2, 4, 7, 6, 8, 9], M8_0), (1041844, [0, 2, 6, 3, 4, 5, 1, 7, 8, 9], [0, 6, 1, 3, 4, 5, 2, 7, 8, 9], M8_3)]

theorem L7_0 : LinkP 7 (12 + 1) M7_0 Ms8 :=
  link_step 7 (by norm_num) 12 M7_0 Ms8 C7_0 Z7_0 T7_0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def C7_1 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0, 1, 2), (0, 1, 2)), ((0, 1, 3), (0, 3, 4)), ((0, 1, 4), (0, 6, 7)), ((0, 1, 6), (0, 15, 16)), ((0, 2, 3), (1, 3, 5)), ((0, 2, 4), (1, 6, 8)), ((0, 2, 6), (1, 15, 17)), ((0, 3, 5), (3, 10, 13)), ((0, 3, 6), (3, 15, 18)), ((0, 4, 5), (6, 10, 14)), ((0, 5, 6), (10, 15, 20)), ((1, 2, 5), (2, 11, 12)), ((1, 3, 4), (4, 7, 9)), ((1, 3, 5), (4, 11, 13)), ((1, 4, 5), (7, 11, 14)), ((1, 4, 6), (7, 16, 19)), ((1, 5, 6), (11, 16, 20)), ((2, 3, 4), (5, 8, 9)), ((2, 3, 5), (5, 12, 13)), ((2, 4, 5), (8, 12, 14)), ((2, 4, 6), (8, 17, 19)), ((2, 5, 6), (12, 17, 20)), ((3, 4, 6), (9, 18, 19))]

def Z7_1 : Cert := (.br 0 (.br 1 (.br 2 (.bad 0 1 2) (.br 3 (.br 4 (.bad 0 3 4) (.br 5 (.bad 1 3 5) (.br 15 (.br 16 (.bad 0 15 16) (.br 17 (.bad 1 15 17) (.br 18 (.bad 3 15 18) (.bnd [(0, 6, 7), (3, 10, 13), (8, 12, 14)])))) (.bnd [(0, 6, 7), (3, 10, 13), (11, 16, 20), (8, 12, 14), (9, 18, 19)])))) (.br 7 (.br 6 (.bad 0 6 7) (.br 8 (.br 9 (.br 4 (.bad 4 7 9) (.br 5 (.bad 5 8 9) (.br 15 (.br 16 (.bad 0 15 16) (.br 17 (.bad 1 15 17) (.bnd [(10, 15, 20), (7, 11, 14), (9, 18, 19)]))) (.bnd [(7, 11, 14), (7, 16, 19), (12, 17, 20)])))) (.br 11 (.br 14 (.bad 7 11 14) (.br 15 (.br 16 (.bad 0 15 16) (.br 17 (.bad 1 15 17) (.bnd [(10, 15, 20), (4, 11, 13)]))) (.bnd [(4, 11, 13), (7, 16, 19), (12, 17, 20)]))) (.br 12 (.br 14 (.bad 8 12 14) (.bnd [(0, 15, 16), (5, 12, 13), (8, 17, 19)])) (.br 15 (.br 16 (.bad 0 15 16) (.br 17 (.bad 1 15 17) (.bnd [(10, 15, 20)]))) (.br 19 (.br 16 (.bad 7 16 19) (.br 17 (.bad 8 17 19) (.bnd []))) (.br 4 (.br 5 (.br 10 (.br 13 (.br 14 (.br 16 (.br 17 (.br 18 (.br 20 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))))) (.br 11 (.br 14 (.bad 7 11 14) (.br 15 (.br 16 (.bad 0 15 16) (.br 17 (.bad 1 15 17) (.bnd [(10, 15, 20), (4, 7, 9), (5, 12, 13)]))) (.bnd [(4, 7, 9), (7, 16, 19), (5, 12, 13)]))) (.br 15 (.br 16 (.bad 0 15 16) (.br 17 (.bad 1 15 17) (.bnd [(10, 15, 20), (4, 7, 9), (5, 12, 13)]))) (.bnd [(4, 7, 9), (7, 16, 19), (5, 12, 13)]))))) (.br 8 (.br 6 (.bad 1 6 8) (.bnd [(0, 15, 16), (5, 8, 9), (8, 12, 14), (8, 17, 19), (4, 11, 13)])) (.bnd [(0, 15, 16), (6, 10, 14), (4, 11, 13), (12, 17, 20), (9, 18, 19)]))))) (.br 7 (.br 6 (.bad 0 6 7) (.br 11 (.br 14 (.bad 7 11 14) (.br 3 (.br 4 (.bad 0 3 4) (.br 12 (.br 2 (.bad 2 11 12) (.bnd [(0, 15, 16), (3, 10, 13), (12, 17, 20), (5, 8, 9)])) (.br 15 (.br 16 (.bad 0 15 16) (.br 18 (.bad 3 15 18) (.bnd [(3, 10, 13), (5, 8, 9)]))) (.bnd [(3, 10, 13), (7, 16, 19), (5, 8, 9)])))) (.br 9 (.br 4 (.bad 4 7 9) (.bnd [(0, 15, 16), (2, 11, 12), (5, 8, 9), (9, 18, 19)])) (.bnd [(0, 15, 16), (2, 11, 12), (4, 11, 13), (8, 17, 19)])))) (.br 3 (.br 4 (.bad 0 3 4) (.br 8 (.bnd [(0, 15, 16), (3, 10, 13), (5, 8, 9), (8, 12, 14), (8, 17, 19)]) (.bnd [(0, 15, 16), (3, 10, 13), (12, 17, 20), (9, 18, 19)]))) (.br 8 (.br 9 (.br 4 (.bad 4 7 9) (.br 5 (.bad 5 8 9) (.bnd [(0, 15, 16), (8, 12, 14), (8, 17, 19)]))) (.br 12 (.br 14 (.bad 8 12 14) (.bnd [(0, 15, 16), (5, 12, 13), (8, 17, 19)])) (.br 15 (.br 16 (.bad 0 15 16) (.bnd [(10, 15, 20), (8, 17, 19)])) (.br 19 (.br 16 (.bad 7 16 19) (.br 17 (.bad 8 17 19) (.bnd []))) (.br 2 (.br 4 (.br 5 (.br 10 (.br 13 (.br 14 (.br 16 (.br 17 (.br 18 (.br 20 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])))))) (.br 9 (.br 4 (.bad 4 7 9) (.bnd [(0, 15, 16), (9, 18, 19), (5, 12, 13)])) (.br 12 (.bnd [(0, 15, 16), (5, 12, 13), (12, 17, 20)]) (.br 15 (.br 16 (.bad 0 15 16) (.bnd [(10, 15, 20)])) (.bnd [(7, 16, 19)])))))))) (.br 12 (.bnd [(0, 3, 4), (0, 15, 16), (2, 11, 12), (5, 12, 13), (8, 12, 14), (12, 17, 20), (9, 18, 19)]) (.br 3 (.br 4 (.bad 0 3 4) (.br 10 (.br 13 (.bad 3 10 13) (.br 15 (.br 16 (.bad 0 15 16) (.br 18 (.bad 3 15 18) (.br 20 (.bad 10 15 20) (.bnd [(6, 10, 14), (5, 8, 9)])))) (.bnd [(6, 10, 14), (11, 16, 20), (5, 8, 9)]))) (.br 8 (.br 9 (.br 5 (.bad 5 8 9) (.br 15 (.br 16 (.bad 0 15 16) (.br 18 (.bad 3 15 18) (.bnd [(8, 17, 19)]))) (.bnd [(8, 17, 19), (11, 16, 20)]))) (.br 15 (.br 16 (.bad 0 15 16) (.br 18 (.bad 3 15 18) (.bnd [(8, 17, 19)]))) (.bnd [(8, 17, 19), (11, 16, 20)]))) (.br 15 (.br 16 (.bad 0 15 16) (.br 18 (.bad 3 15 18) (.br 2 (.br 5 (.br 6 (.br 9 (.br 11 (.br 13 (.br 14 (.br 17 (.br 19 (.br 20 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])))) (.bnd [(11, 16, 20), (9, 18, 19)]))))) (.br 8 (.bnd [(0, 15, 16), (5, 8, 9), (8, 17, 19), (6, 10, 14), (4, 11, 13)]) (.bnd [(0, 15, 16), (6, 10, 14), (4, 11, 13), (9, 18, 19)])))))) (.br 8 (.br 11 (.bnd [(1, 6, 8), (2, 11, 12), (4, 11, 13), (7, 11, 14), (11, 16, 20), (5, 8, 9), (8, 17, 19), (3, 15, 18)]) (.br 1 (.br 6 (.bad 1 6 8) (.br 3 (.br 5 (.bad 1 3 5) (.br 15 (.br 17 (.bad 1 15 17) (.br 18 (.bad 3 15 18) (.bnd [(3, 10, 13), (8, 12, 14), (4, 7, 9)]))) (.bnd [(3, 10, 13), (8, 12, 14), (8, 17, 19), (4, 7, 9)]))) (.br 9 (.br 5 (.bad 5 8 9) (.bnd [(1, 15, 17), (4, 7, 9), (8, 12, 14), (9, 18, 19)])) (.br 12 (.br 14 (.bad 8 12 14) (.bnd [(1, 15, 17), (5, 12, 13), (7, 16, 19)])) (.br 15 (.br 17 (.bad 1 15 17) (.bnd [(10, 15, 20), (7, 16, 19)])) (.br 19 (.br 17 (.bad 8 17 19) (.bnd [(7, 16, 19)])) (.br 2 (.br 4 (.br 5 (.br 7 (.br 10 (.br 13 (.br 14 (.br 16 (.br 17 (.br 18 (.br 20 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])))))))) (.br 9 (.br 5 (.bad 5 8 9) (.br 10 (.bnd [(3, 10, 13), (6, 10, 14), (10, 15, 20), (4, 7, 9), (8, 17, 19)]) (.bnd [(4, 7, 9), (8, 12, 14), (8, 17, 19), (3, 15, 18)]))) (.br 10 (.br 12 (.br 14 (.bad 8 12 14) (.br 3 (.br 13 (.bad 3 10 13) (.br 15 (.br 18 (.bad 3 15 18) (.br 20 (.bad 10 15 20) (.bnd [(8, 17, 19)]))) (.br 17 (.br 19 (.bad 8 17 19) (.br 20 (.bad 12 17 20) (.bnd []))) (.bnd [(7, 16, 19)])))) (.bnd [(10, 15, 20), (5, 12, 13), (8, 17, 19)]))) (.bnd [(3, 10, 13), (6, 10, 14), (10, 15, 20), (8, 17, 19)])) (.br 12 (.br 14 (.bad 8 12 14) (.bnd [(5, 12, 13), (8, 17, 19), (3, 15, 18)])) (.br 19 (.br 17 (.bad 8 17 19) (.bnd [(7, 16, 19), (3, 15, 18)])) (.br 3 (.br 15 (.br 18 (.bad 3 15 18) (.br 2 (.br 4 (.br 5 (.br 6 (.br 7 (.br 13 (.br 14 (.br 16 (.br 17 (.br 20 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))) (.br 2 (.br 4 (.br 5 (.br 6 (.br 7 (.br 13 (.br 14 (.br 16 (.br 17 (.br 18 (.br 20 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))) (.br 2 (.br 4 (.br 5 (.br 6 (.br 7 (.br 13 (.br 14 (.br 15 (.br 16 (.br 17 (.br 18 (.br 20 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))))))) (.br 11 (.br 3 (.br 7 (.br 14 (.bad 7 11 14) (.bnd [(1, 3, 5), (3, 10, 13), (3, 15, 18), (2, 11, 12), (4, 7, 9), (7, 16, 19)])) (.br 10 (.br 13 (.bad 3 10 13) (.bnd [(1, 3, 5), (3, 15, 18), (6, 10, 14), (2, 11, 12), (11, 16, 20)])) (.bnd [(1, 3, 5), (3, 15, 18), (2, 11, 12), (4, 11, 13), (11, 16, 20)]))) (.bnd [(2, 11, 12), (4, 11, 13), (7, 11, 14), (11, 16, 20), (1, 15, 17), (9, 18, 19)])) (.br 3 (.br 10 (.br 13 (.bad 3 10 13) (.bnd [(1, 3, 5), (3, 15, 18), (6, 10, 14), (4, 7, 9), (12, 17, 20)])) (.br 1 (.br 5 (.bad 1 3 5) (.br 7 (.br 9 (.br 4 (.bad 4 7 9) (.br 15 (.br 17 (.bad 1 15 17) (.br 18 (.bad 3 15 18) (.bnd [(7, 16, 19)]))) (.bnd [(7, 16, 19), (12, 17, 20)]))) (.br 15 (.br 17 (.bad 1 15 17) (.br 18 (.bad 3 15 18) (.bnd [(7, 16, 19)]))) (.bnd [(7, 16, 19), (12, 17, 20)]))) (.br 15 (.br 17 (.bad 1 15 17) (.br 18 (.bad 3 15 18) (.br 2 (.br 4 (.br 6 (.br 9 (.br 12 (.br 13 (.br 14 (.br 16 (.br 19 (.br 20 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])))) (.bnd [(12, 17, 20), (9, 18, 19)])))) (.br 7 (.bnd [(3, 15, 18), (4, 7, 9), (7, 16, 19), (5, 12, 13)]) (.br 12 (.bnd [(3, 15, 18), (5, 12, 13), (12, 17, 20)]) (.br 18 (.br 15 (.bad 3 15 18) (.bnd [(9, 18, 19)])) (.br 2 (.br 4 (.br 5 (.br 6 (.br 9 (.br 13 (.br 14 (.br 15 (.br 16 (.br 17 (.br 19 (.br 20 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))))) (.br 7 (.bnd [(4, 7, 9), (7, 16, 19), (1, 15, 17), (6, 10, 14), (5, 12, 13)]) (.bnd [(1, 15, 17), (6, 10, 14), (5, 12, 13), (9, 18, 19)]))))))

def T7_1 : List (ℕ × List ℕ × List ℕ × ℕ) := [(1533363, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], M8_4), (1533365, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], M8_5), (1763949, [1, 4, 3, 0, 5, 2, 7, 6, 8, 9], [3, 0, 5, 2, 1, 4, 7, 6, 8, 9], M8_5), (1533366, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9], [0, 2, 1, 3, 4, 5, 6, 7, 8, 9], M8_5), (1303036, [1, 3, 4, 0, 5, 2, 7, 6, 8, 9], [3, 0, 5, 1, 2, 4, 7, 6, 8, 9], M8_3), (1532412, [1, 3, 4, 0, 5, 6, 7, 2, 8, 9], [3, 0, 7, 1, 2, 4, 5, 6, 8, 9], M8_2), (1565172, [1, 3, 4, 7, 5, 6, 0, 2, 8, 9], [6, 0, 7, 1, 2, 4, 5, 3, 8, 9], M8_2), (1700446, [1, 3, 4, 0, 5, 2, 7, 6, 8, 9], [3, 0, 5, 1, 2, 4, 7, 6, 8, 9], M8_5), (1827452, [0, 3, 6, 1, 5, 7, 2, 4, 8, 9], [0, 3, 6, 1, 7, 4, 2, 5, 8, 9], M8_4)]

theorem L7_1 : LinkP 7 (12 + 1) M7_1 Ms8 :=
  link_step 7 (by norm_num) 12 M7_1 Ms8 C7_1 Z7_1 T7_1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def C7_2 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0, 1, 2), (0, 1, 2)), ((0, 1, 3), (0, 3, 4)), ((0, 1, 4), (0, 6, 7)), ((0, 1, 6), (0, 15, 16)), ((0, 2, 3), (1, 3, 5)), ((0, 2, 4), (1, 6, 8)), ((0, 2, 6), (1, 15, 17)), ((0, 3, 5), (3, 10, 13)), ((0, 3, 6), (3, 15, 18)), ((0, 4, 5), (6, 10, 14)), ((1, 2, 5), (2, 11, 12)), ((1, 3, 4), (4, 7, 9)), ((1, 3, 5), (4, 11, 13)), ((1, 4, 5), (7, 11, 14)), ((1, 4, 6), (7, 16, 19)), ((1, 5, 6), (11, 16, 20)), ((2, 3, 4), (5, 8, 9)), ((2, 3, 5), (5, 12, 13)), ((2, 4, 5), (8, 12, 14)), ((2, 4, 6), (8, 17, 19)), ((2, 5, 6), (12, 17, 20)), ((3, 4, 6), (9, 18, 19)), ((3, 5, 6), (13, 18, 20))]

def Z7_2 : Cert := (.br 0 (.br 1 (.br 2 (.bad 0 1 2) (.br 3 (.br 4 (.bad 0 3 4) (.br 5 (.bad 1 3 5) (.br 6 (.br 7 (.bad 0 6 7) (.br 8 (.bad 1 6 8) (.bnd [(0, 15, 16), (3, 10, 13), (12, 17, 20), (9, 18, 19)]))) (.br 15 (.br 16 (.bad 0 15 16) (.br 17 (.bad 1 15 17) (.br 18 (.bad 3 15 18) (.bnd [(3, 10, 13), (7, 11, 14)])))) (.br 19 (.bnd [(3, 10, 13), (7, 16, 19), (8, 17, 19), (9, 18, 19)]) (.bnd [(3, 10, 13), (7, 11, 14), (12, 17, 20)])))))) (.br 7 (.br 6 (.bad 0 6 7) (.br 8 (.br 9 (.br 4 (.bad 4 7 9) (.br 5 (.bad 5 8 9) (.bnd [(0, 15, 16), (7, 11, 14), (8, 17, 19), (13, 18, 20)]))) (.br 11 (.br 14 (.bad 7 11 14) (.br 13 (.br 4 (.bad 4 11 13) (.bnd [(0, 15, 16), (5, 12, 13), (8, 17, 19), (13, 18, 20)])) (.br 16 (.br 15 (.bad 0 15 16) (.br 19 (.bad 7 16 19) (.br 20 (.bad 11 16 20) (.bnd [])))) (.br 17 (.br 15 (.bad 1 15 17) (.br 19 (.bad 8 17 19) (.bnd [(12, 17, 20)]))) (.br 4 (.br 5 (.br 10 (.br 12 (.br 15 (.br 18 (.br 19 (.br 20 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])))))) (.bnd [(0, 15, 16), (8, 12, 14), (8, 17, 19), (13, 18, 20)]))) (.br 11 (.br 14 (.bad 7 11 14) (.br 13 (.br 4 (.bad 4 11 13) (.bnd [(0, 15, 16), (5, 12, 13), (13, 18, 20)])) (.bnd [(0, 15, 16), (4, 7, 9), (12, 17, 20)]))) (.br 9 (.br 4 (.bad 4 7 9) (.bnd [(0, 15, 16), (9, 18, 19), (5, 12, 13)])) (.br 12 (.bnd [(0, 15, 16), (5, 12, 13), (12, 17, 20)]) (.bnd [(0, 15, 16), (13, 18, 20)])))))) (.br 8 (.br 6 (.bad 1 6 8) (.bnd [(0, 15, 16), (5, 8, 9), (8, 12, 14), (8, 17, 19), (4, 11, 13)])) (.bnd [(0, 15, 16), (6, 10, 14), (4, 11, 13), (12, 17, 20), (9, 18, 19)]))))) (.br 7 (.br 6 (.bad 0 6 7) (.br 11 (.br 14 (.bad 7 11 14) (.br 13 (.br 4 (.bad 4 11 13) (.bnd [(0, 15, 16), (3, 10, 13), (2, 11, 12), (13, 18, 20), (5, 8, 9)])) (.br 9 (.br 4 (.bad 4 7 9) (.bnd [(0, 15, 16), (2, 11, 12), (5, 8, 9), (9, 18, 19)])) (.bnd [(0, 3, 4), (0, 15, 16), (2, 11, 12), (8, 17, 19)])))) (.br 3 (.br 4 (.bad 0 3 4) (.br 8 (.bnd [(0, 15, 16), (3, 10, 13), (5, 8, 9), (8, 12, 14), (8, 17, 19)]) (.bnd [(0, 15, 16), (3, 10, 13), (12, 17, 20), (9, 18, 19)]))) (.br 8 (.bnd [(0, 15, 16), (4, 7, 9), (8, 12, 14), (8, 17, 19), (13, 18, 20)]) (.br 9 (.br 4 (.bad 4 7 9) (.bnd [(0, 15, 16), (9, 18, 19), (5, 12, 13)])) (.br 12 (.bnd [(0, 15, 16), (5, 12, 13), (12, 17, 20)]) (.bnd [(0, 15, 16), (13, 18, 20)]))))))) (.br 12 (.bnd [(0, 3, 4), (0, 15, 16), (2, 11, 12), (5, 12, 13), (8, 12, 14), (12, 17, 20), (9, 18, 19)]) (.br 3 (.br 4 (.bad 0 3 4) (.br 18 (.br 15 (.bad 3 15 18) (.br 8 (.bnd [(3, 10, 13), (5, 8, 9), (8, 17, 19), (11, 16, 20)]) (.bnd [(3, 10, 13), (9, 18, 19), (11, 16, 20)]))) (.br 8 (.bnd [(0, 15, 16), (3, 10, 13), (5, 8, 9), (8, 17, 19)]) (.br 10 (.br 13 (.bad 3 10 13) (.bnd [(0, 15, 16), (6, 10, 14)])) (.br 16 (.br 15 (.bad 0 15 16) (.bnd [(11, 16, 20)])) (.br 2 (.br 5 (.br 6 (.br 9 (.br 11 (.br 13 (.br 14 (.br 15 (.br 17 (.br 19 (.br 20 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))))) (.br 8 (.bnd [(0, 15, 16), (5, 8, 9), (8, 17, 19), (6, 10, 14), (4, 11, 13)]) (.bnd [(0, 15, 16), (6, 10, 14), (4, 11, 13), (9, 18, 19)])))))) (.br 8 (.br 11 (.bnd [(1, 6, 8), (2, 11, 12), (4, 11, 13), (7, 11, 14), (11, 16, 20), (5, 8, 9), (8, 17, 19), (3, 15, 18)]) (.br 1 (.br 6 (.bad 1 6 8) (.br 3 (.br 5 (.bad 1 3 5) (.br 17 (.br 15 (.bad 1 15 17) (.br 19 (.bad 8 17 19) (.bnd [(3, 10, 13), (8, 12, 14), (4, 7, 9)]))) (.bnd [(3, 10, 13), (3, 15, 18), (8, 12, 14), (4, 7, 9)]))) (.bnd [(1, 15, 17), (5, 8, 9), (8, 12, 14), (7, 16, 19), (13, 18, 20)]))) (.br 9 (.br 5 (.bad 5 8 9) (.br 18 (.br 19 (.bad 9 18 19) (.bnd [(3, 15, 18), (4, 7, 9), (8, 12, 14), (13, 18, 20)])) (.bnd [(4, 7, 9), (8, 12, 14), (8, 17, 19), (3, 10, 13)]))) (.br 12 (.br 14 (.bad 8 12 14) (.br 13 (.br 5 (.bad 5 12 13) (.bnd [(3, 10, 13), (8, 17, 19), (13, 18, 20)])) (.br 17 (.br 19 (.bad 8 17 19) (.br 20 (.bad 12 17 20) (.bnd [(3, 15, 18)]))) (.bnd [(3, 15, 18), (7, 16, 19)])))) (.br 3 (.br 10 (.br 13 (.bad 3 10 13) (.bnd [(3, 15, 18), (6, 10, 14), (8, 17, 19)])) (.br 18 (.br 15 (.bad 3 15 18) (.bnd [(8, 17, 19), (13, 18, 20)])) (.br 19 (.br 17 (.bad 8 17 19) (.bnd [(7, 16, 19)])) (.br 2 (.br 4 (.br 5 (.br 6 (.br 7 (.br 13 (.br 14 (.br 15 (.br 16 (.br 17 (.br 20 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))) (.bnd [(8, 17, 19), (6, 10, 14), (13, 18, 20)])))))) (.br 11 (.br 13 (.br 4 (.bad 4 11 13) (.bnd [(3, 10, 13), (2, 11, 12), (7, 11, 14), (11, 16, 20), (1, 15, 17), (9, 18, 19)])) (.br 7 (.br 14 (.bad 7 11 14) (.br 1 (.bnd [(1, 3, 5), (1, 15, 17), (2, 11, 12), (4, 7, 9), (7, 16, 19)]) (.bnd [(2, 11, 12), (4, 7, 9), (7, 16, 19), (3, 15, 18)]))) (.bnd [(2, 11, 12), (11, 16, 20), (1, 3, 5), (6, 10, 14), (9, 18, 19)]))) (.br 3 (.br 13 (.br 10 (.bad 3 10 13) (.br 18 (.br 15 (.bad 3 15 18) (.br 20 (.bad 13 18 20) (.br 5 (.br 1 (.bad 1 3 5) (.br 12 (.bad 5 12 13) (.bnd [(9, 18, 19)]))) (.br 7 (.bnd [(4, 7, 9), (7, 16, 19)]) (.bnd [(9, 18, 19)]))))) (.br 1 (.br 5 (.bad 1 3 5) (.br 7 (.bnd [(1, 15, 17), (4, 7, 9), (7, 16, 19)]) (.br 17 (.br 15 (.bad 1 15 17) (.bnd [(12, 17, 20)])) (.br 2 (.br 4 (.br 6 (.br 9 (.br 12 (.br 14 (.br 15 (.br 16 (.br 19 (.br 20 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))) (.br 7 (.bnd [(4, 7, 9), (7, 16, 19), (5, 12, 13)]) (.br 12 (.br 5 (.bad 5 12 13) (.bnd [(12, 17, 20)])) (.br 2 (.br 4 (.br 5 (.br 6 (.br 9 (.br 14 (.br 15 (.br 16 (.br 17 (.br 19 (.br 20 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))))) (.bnd [(1, 3, 5), (3, 15, 18), (6, 10, 14), (4, 7, 9), (12, 17, 20)])) (.br 7 (.bnd [(4, 7, 9), (7, 16, 19), (1, 15, 17), (6, 10, 14), (5, 12, 13)]) (.bnd [(1, 15, 17), (6, 10, 14), (5, 12, 13), (9, 18, 19)]))))))

def T7_2 : List (ℕ × List ℕ × List ℕ × ℕ) := [(1875379, [0, 1, 2, 3, 7, 5, 6, 4, 8, 9], [0, 1, 2, 3, 7, 5, 6, 4, 8, 9], M8_1), (1763949, [1, 4, 3, 0, 5, 2, 7, 6, 8, 9], [3, 0, 5, 2, 1, 4, 7, 6, 8, 9], M8_4), (1303036, [1, 3, 4, 0, 5, 2, 7, 6, 8, 9], [3, 0, 5, 1, 2, 4, 7, 6, 8, 9], M8_2), (1700446, [1, 3, 4, 0, 5, 2, 7, 6, 8, 9], [3, 0, 5, 1, 2, 4, 7, 6, 8, 9], M8_4), (1827452, [0, 3, 6, 1, 5, 7, 2, 4, 8, 9], [0, 3, 6, 1, 7, 4, 2, 5, 8, 9], M8_5)]

theorem L7_2 : LinkP 7 (12 + 1) M7_2 Ms8 :=
  link_step 7 (by norm_num) 12 M7_2 Ms8 C7_2 Z7_2 T7_2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def C7_3 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0, 1, 2), (0, 1, 2)), ((0, 1, 3), (0, 3, 4)), ((0, 1, 4), (0, 6, 7)), ((0, 1, 6), (0, 15, 16)), ((0, 2, 3), (1, 3, 5)), ((0, 2, 4), (1, 6, 8)), ((0, 3, 5), (3, 10, 13)), ((0, 4, 5), (6, 10, 14)), ((0, 4, 6), (6, 15, 19)), ((0, 5, 6), (10, 15, 20)), ((1, 2, 5), (2, 11, 12)), ((1, 2, 6), (2, 16, 17)), ((1, 3, 4), (4, 7, 9)), ((1, 3, 5), (4, 11, 13)), ((1, 3, 6), (4, 16, 18)), ((1, 4, 5), (7, 11, 14)), ((2, 3, 4), (5, 8, 9)), ((2, 3, 5), (5, 12, 13)), ((2, 4, 5), (8, 12, 14)), ((2, 4, 6), (8, 17, 19)), ((2, 5, 6), (12, 17, 20)), ((3, 4, 6), (9, 18, 19)), ((3, 5, 6), (13, 18, 20))]

def Z7_3 : Cert := (.br 0 (.br 4 (.br 3 (.bad 0 3 4) (.br 6 (.br 7 (.bad 0 6 7) (.br 8 (.br 1 (.bad 1 6 8) (.br 12 (.br 14 (.bad 8 12 14) (.bnd [(0, 15, 16), (2, 11, 12), (5, 8, 9), (8, 17, 19), (13, 18, 20)])) (.bnd [(0, 15, 16), (6, 10, 14), (4, 11, 13), (5, 8, 9), (8, 17, 19)]))) (.bnd [(0, 1, 2), (0, 15, 16), (6, 10, 14), (4, 11, 13), (12, 17, 20), (9, 18, 19)]))) (.br 12 (.br 2 (.br 1 (.bad 0 1 2) (.br 11 (.bad 2 11 12) (.bnd [(0, 15, 16), (4, 7, 9), (5, 12, 13), (8, 12, 14), (12, 17, 20)]))) (.br 8 (.br 14 (.bad 8 12 14) (.br 9 (.br 7 (.bad 4 7 9) (.br 5 (.bad 5 8 9) (.bnd [(0, 15, 16), (4, 11, 13), (8, 17, 19)]))) (.br 13 (.br 11 (.bad 4 11 13) (.br 5 (.bad 5 12 13) (.bnd [(0, 15, 16), (8, 17, 19), (13, 18, 20)]))) (.br 15 (.br 16 (.bad 0 15 16) (.bnd [(10, 15, 20), (8, 17, 19)])) (.bnd [(4, 16, 18), (8, 17, 19)]))))) (.br 13 (.br 11 (.bad 4 11 13) (.br 5 (.bad 5 12 13) (.bnd [(0, 15, 16), (4, 7, 9), (12, 17, 20)]))) (.br 7 (.br 9 (.bad 4 7 9) (.bnd [(0, 15, 16), (7, 11, 14), (12, 17, 20)])) (.bnd [(0, 15, 16), (12, 17, 20), (9, 18, 19)]))))) (.br 9 (.br 7 (.bad 4 7 9) (.bnd [(0, 1, 2), (0, 15, 16), (4, 11, 13), (5, 8, 9), (9, 18, 19)])) (.br 16 (.br 15 (.bad 0 15 16) (.br 18 (.bad 4 16 18) (.bnd [(0, 1, 2), (4, 11, 13), (8, 17, 19)]))) (.bnd [(0, 1, 2), (4, 11, 13), (10, 15, 20), (8, 17, 19)])))))) (.br 6 (.br 7 (.bad 0 6 7) (.br 8 (.br 1 (.bad 1 6 8) (.bnd [(0, 15, 16), (6, 10, 14), (5, 8, 9), (8, 17, 19), (2, 11, 12), (13, 18, 20)])) (.br 2 (.br 1 (.bad 0 1 2) (.br 10 (.br 14 (.bad 6 10 14) (.bnd [(0, 15, 16), (3, 10, 13), (2, 11, 12), (9, 18, 19)])) (.br 12 (.br 11 (.bad 2 11 12) (.bnd [(0, 15, 16), (5, 12, 13), (12, 17, 20), (9, 18, 19)])) (.br 15 (.br 16 (.bad 0 15 16) (.br 19 (.bad 6 15 19) (.bnd [(13, 18, 20)]))) (.bnd [(2, 16, 17), (9, 18, 19)]))))) (.bnd [(0, 15, 16), (6, 10, 14), (1, 3, 5), (12, 17, 20), (9, 18, 19)])))) (.br 12 (.br 2 (.br 1 (.bad 0 1 2) (.br 11 (.bad 2 11 12) (.bnd [(0, 15, 16), (5, 12, 13), (8, 12, 14), (12, 17, 20), (9, 18, 19)]))) (.br 5 (.br 13 (.bad 5 12 13) (.bnd [(0, 15, 16), (1, 3, 5), (5, 8, 9), (12, 17, 20), (7, 11, 14)])) (.bnd [(0, 15, 16), (8, 12, 14), (12, 17, 20), (3, 10, 13), (9, 18, 19)]))) (.br 1 (.br 2 (.bad 0 1 2) (.bnd [(0, 15, 16), (1, 3, 5), (7, 11, 14), (8, 17, 19), (13, 18, 20)])) (.br 8 (.bnd [(0, 15, 16), (5, 8, 9), (8, 17, 19), (3, 10, 13), (7, 11, 14)]) (.bnd [(0, 15, 16), (3, 10, 13), (7, 11, 14), (9, 18, 19)])))))) (.br 8 (.br 12 (.br 14 (.bad 8 12 14) (.br 13 (.br 5 (.bad 5 12 13) (.bnd [(1, 6, 8), (3, 10, 13), (2, 11, 12), (8, 17, 19), (13, 18, 20), (4, 7, 9)])) (.bnd [(1, 6, 8), (2, 11, 12), (5, 8, 9), (8, 17, 19), (10, 15, 20), (4, 16, 18)]))) (.br 4 (.br 6 (.br 1 (.bad 1 6 8) (.br 9 (.br 7 (.bad 4 7 9) (.br 5 (.bad 5 8 9) (.bnd [(6, 10, 14), (6, 15, 19), (4, 11, 13), (4, 16, 18)]))) (.br 10 (.br 14 (.bad 6 10 14) (.br 13 (.br 3 (.bad 3 10 13) (.br 11 (.bad 4 11 13) (.bnd [(6, 15, 19), (4, 16, 18)]))) (.br 15 (.br 19 (.bad 6 15 19) (.br 20 (.bad 10 15 20) (.bnd [(4, 16, 18)]))) (.bnd [(4, 16, 18), (8, 17, 19)])))) (.br 11 (.br 13 (.bad 4 11 13) (.bnd [(6, 15, 19), (4, 16, 18), (7, 11, 14)])) (.br 16 (.br 18 (.bad 4 16 18) (.bnd [(6, 15, 19), (2, 16, 17)])) (.bnd [(6, 15, 19), (13, 18, 20)])))))) (.bnd [(4, 7, 9), (4, 11, 13), (4, 16, 18), (8, 17, 19), (1, 3, 5), (10, 15, 20)])) (.br 6 (.br 1 (.bad 1 6 8) (.bnd [(6, 10, 14), (6, 15, 19), (5, 8, 9), (2, 16, 17), (13, 18, 20)])) (.br 3 (.br 5 (.br 1 (.bad 1 3 5) (.br 9 (.bad 5 8 9) (.bnd [(3, 10, 13), (8, 17, 19), (7, 11, 14)]))) (.br 10 (.br 13 (.bad 3 10 13) (.bnd [(10, 15, 20), (8, 17, 19), (7, 11, 14)])) (.bnd [(8, 17, 19), (7, 11, 14), (13, 18, 20)]))) (.bnd [(5, 8, 9), (8, 17, 19), (10, 15, 20), (7, 11, 14)]))))) (.br 13 (.br 4 (.br 11 (.bad 4 11 13) (.br 10 (.br 3 (.bad 3 10 13) (.bnd [(6, 10, 14), (10, 15, 20), (4, 7, 9), (4, 16, 18), (5, 12, 13)])) (.br 18 (.br 16 (.bad 4 16 18) (.br 20 (.bad 13 18 20) (.bnd [(4, 7, 9), (5, 12, 13), (6, 15, 19)]))) (.bnd [(4, 7, 9), (5, 12, 13), (6, 15, 19), (2, 16, 17)])))) (.bnd [(3, 10, 13), (5, 12, 13), (13, 18, 20), (6, 15, 19), (2, 16, 17), (7, 11, 14)])) (.br 2 (.br 4 (.br 6 (.bnd [(6, 10, 14), (6, 15, 19), (2, 11, 12), (2, 16, 17), (4, 7, 9), (1, 3, 5)]) (.bnd [(2, 11, 12), (2, 16, 17), (4, 7, 9), (1, 3, 5), (10, 15, 20)])) (.bnd [(2, 11, 12), (2, 16, 17), (1, 3, 5), (6, 10, 14), (9, 18, 19)])) (.br 4 (.bnd [(4, 7, 9), (4, 16, 18), (1, 3, 5), (6, 10, 14), (12, 17, 20)]) (.bnd [(1, 3, 5), (6, 10, 14), (12, 17, 20), (9, 18, 19)]))))))

def T7_3 : List (ℕ × List ℕ × List ℕ × ℕ) := []

theorem L7_3 : LinkP 7 (12 + 1) M7_3 Ms8 :=
  link_step 7 (by norm_num) 12 M7_3 Ms8 C7_3 Z7_3 T7_3 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem P8_ok : P 8 36 Ms8 :=
  step 7 23 (12 + 1) Ms7 Ms8 (by norm_num) (by intro g k h1 h2; omega)
    (by
      intro M hM
      simp only [Ms7, List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl | rfl | rfl
      · exact L7_0
      · exact L7_1
      · exact L7_2
      · exact L7_3)
    P7_ok

def C8_0 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0, 1, 2), (0, 1, 2)), ((0, 1, 3), (0, 3, 4)), ((0, 1, 4), (0, 6, 7)), ((0, 1, 6), (0, 15, 16)), ((0, 1, 7), (0, 21, 22)), ((0, 2, 3), (1, 3, 5)), ((0, 2, 4), (1, 6, 8)), ((0, 2, 6), (1, 15, 17)), ((0, 2, 7), (1, 21, 23)), ((0, 3, 5), (3, 10, 13)), ((0, 3, 6), (3, 15, 18)), ((0, 4, 5), (6, 10, 14)), ((0, 4, 6), (6, 15, 19)), ((0, 5, 7), (10, 21, 26)), ((0, 6, 7), (15, 21, 27)), ((1, 2, 5), (2, 11, 12)), ((1, 3, 4), (4, 7, 9)), ((1, 3, 5), (4, 11, 13)), ((1, 3, 7), (4, 22, 24)), ((1, 4, 5), (7, 11, 14)), ((1, 4, 7), (7, 22, 25)), ((1, 5, 6), (11, 16, 20)), ((1, 5, 7), (11, 22, 26)), ((2, 3, 4), (5, 8, 9)), ((2, 3, 5), (5, 12, 13)), ((2, 3, 7), (5, 23, 24)), ((2, 4, 5), (8, 12, 14)), ((2, 4, 7), (8, 23, 25)), ((2, 5, 6), (12, 17, 20)), ((2, 5, 7), (12, 23, 26)), ((3, 4, 6), (9, 18, 19)), ((3, 5, 6), (13, 18, 20)), ((3, 6, 7), (18, 24, 27)), ((4, 5, 6), (14, 19, 20)), ((4, 6, 7), (19, 25, 27)), ((5, 6, 7), (20, 26, 27))]

def Z8_0 : Cert := (.br 0 (.br 1 (.br 2 (.bad 0 1 2) (.br 15 (.br 16 (.bad 0 15 16) (.br 17 (.bad 1 15 17) (.br 3 (.br 4 (.bad 0 3 4) (.br 5 (.bad 1 3 5) (.br 18 (.bad 3 15 18) (.bnd [(0, 6, 7), (0, 21, 22), (3, 10, 13), (8, 12, 14), (19, 25, 27)])))) (.bnd [(0, 6, 7), (0, 21, 22), (4, 11, 13), (5, 8, 9), (12, 23, 26), (18, 24, 27), (14, 19, 20)])))) (.br 20 (.bnd [(0, 3, 4), (0, 6, 7), (0, 21, 22), (11, 16, 20), (12, 17, 20), (13, 18, 20), (14, 19, 20), (20, 26, 27), (5, 8, 9)]) (.br 4 (.br 3 (.bad 0 3 4) (.br 7 (.br 6 (.bad 0 6 7) (.br 9 (.bad 4 7 9) (.bnd [(0, 21, 22), (4, 11, 13), (5, 23, 24), (8, 12, 14), (19, 25, 27)]))) (.br 8 (.br 6 (.bad 1 6 8) (.bnd [(0, 21, 22), (4, 11, 13), (5, 8, 9), (8, 12, 14), (8, 23, 25), (18, 24, 27)])) (.bnd [(0, 21, 22), (4, 11, 13), (6, 10, 14), (5, 23, 24), (9, 18, 19)])))) (.br 5 (.br 3 (.bad 1 3 5) (.bnd [(0, 6, 7), (0, 21, 22), (5, 8, 9), (5, 12, 13), (5, 23, 24), (19, 25, 27)])) (.br 6 (.br 7 (.bad 0 6 7) (.br 8 (.bad 1 6 8) (.bnd [(0, 21, 22), (6, 10, 14), (12, 23, 26), (9, 18, 19)]))) (.bnd [(0, 21, 22), (3, 10, 13), (7, 11, 14), (8, 23, 25), (9, 18, 19)]))))))) (.br 11 (.br 12 (.br 2 (.bad 2 11 12) (.bnd [(0, 3, 4), (0, 6, 7), (0, 15, 16), (0, 21, 22), (5, 12, 13), (8, 12, 14), (12, 17, 20), (12, 23, 26), (9, 18, 19)])) (.br 4 (.br 3 (.bad 0 3 4) (.br 13 (.bad 4 11 13) (.br 7 (.br 6 (.bad 0 6 7) (.br 9 (.bad 4 7 9) (.br 14 (.bad 7 11 14) (.bnd [(0, 15, 16), (0, 21, 22), (5, 23, 24), (19, 25, 27)])))) (.br 19 (.bnd [(0, 15, 16), (0, 21, 22), (9, 18, 19), (14, 19, 20), (19, 25, 27), (5, 23, 24)]) (.bnd [(0, 15, 16), (0, 21, 22), (6, 10, 14), (5, 8, 9), (18, 24, 27)]))))) (.br 15 (.br 16 (.bad 0 15 16) (.br 18 (.br 3 (.bad 3 15 18) (.bnd [(0, 6, 7), (0, 21, 22), (9, 18, 19), (13, 18, 20), (18, 24, 27), (8, 23, 25)])) (.br 6 (.br 7 (.bad 0 6 7) (.br 19 (.bad 6 15 19) (.bnd [(0, 21, 22), (6, 10, 14), (5, 8, 9), (20, 26, 27)]))) (.bnd [(0, 21, 22), (7, 11, 14), (3, 10, 13), (5, 8, 9), (19, 25, 27)])))) (.br 20 (.br 16 (.bad 11 16 20) (.bnd [(0, 6, 7), (0, 21, 22), (13, 18, 20), (14, 19, 20), (20, 26, 27), (5, 8, 9)])) (.br 7 (.br 6 (.bad 0 6 7) (.br 14 (.bad 7 11 14) (.bnd [(0, 21, 22), (3, 10, 13), (5, 8, 9), (18, 24, 27)]))) (.br 10 (.bnd [(0, 21, 22), (3, 10, 13), (6, 10, 14), (5, 8, 9), (18, 24, 27)]) (.br 5 (.bnd [(0, 21, 22), (5, 8, 9), (5, 23, 24), (19, 25, 27)]) (.bnd [(0, 21, 22), (8, 23, 25), (9, 18, 19)])))))))) (.br 12 (.bnd [(0, 3, 4), (0, 6, 7), (0, 15, 16), (0, 21, 22), (5, 12, 13), (8, 12, 14), (12, 17, 20), (12, 23, 26), (9, 18, 19)]) (.br 15 (.br 16 (.bad 0 15 16) (.br 18 (.br 3 (.bad 3 15 18) (.bnd [(0, 6, 7), (0, 21, 22), (9, 18, 19), (13, 18, 20), (18, 24, 27), (8, 23, 25)])) (.br 4 (.br 3 (.bad 0 3 4) (.br 6 (.br 7 (.bad 0 6 7) (.br 19 (.bad 6 15 19) (.bnd [(0, 21, 22), (6, 10, 14), (5, 8, 9), (20, 26, 27)]))) (.bnd [(0, 21, 22), (4, 7, 9), (5, 23, 24), (14, 19, 20)]))) (.bnd [(0, 6, 7), (0, 21, 22), (3, 10, 13), (5, 8, 9), (14, 19, 20)])))) (.br 4 (.br 3 (.bad 0 3 4) (.br 7 (.br 6 (.bad 0 6 7) (.br 9 (.bad 4 7 9) (.bnd [(0, 21, 22), (5, 23, 24), (13, 18, 20), (19, 25, 27)]))) (.bnd [(0, 21, 22), (6, 10, 14), (5, 8, 9), (13, 18, 20), (19, 25, 27)]))) (.bnd [(0, 6, 7), (0, 21, 22), (3, 10, 13), (5, 8, 9), (18, 24, 27), (14, 19, 20)])))))) (.br 11 (.br 12 (.br 2 (.bad 2 11 12) (.br 20 (.br 16 (.bad 11 16 20) (.br 17 (.bad 12 17 20) (.bnd [(4, 11, 13), (7, 11, 14), (11, 22, 26), (1, 3, 5), (6, 15, 19), (8, 23, 25), (18, 24, 27)]))) (.br 1 (.bnd [(1, 3, 5), (1, 6, 8), (1, 15, 17), (1, 21, 23), (4, 11, 13), (7, 11, 14), (11, 22, 26), (9, 18, 19)]) (.br 4 (.br 13 (.bad 4 11 13) (.bnd [(4, 7, 9), (4, 22, 24), (8, 12, 14), (12, 23, 26), (3, 15, 18), (19, 25, 27)])) (.br 5 (.br 13 (.bad 5 12 13) (.bnd [(7, 11, 14), (11, 22, 26), (5, 8, 9), (5, 23, 24), (3, 15, 18), (19, 25, 27)])) (.bnd [(7, 11, 14), (11, 22, 26), (3, 10, 13), (6, 15, 19), (8, 23, 25), (18, 24, 27)])))))) (.br 1 (.bnd [(1, 3, 5), (1, 6, 8), (1, 15, 17), (1, 21, 23), (4, 11, 13), (7, 11, 14), (11, 16, 20), (11, 22, 26), (9, 18, 19)]) (.br 18 (.bnd [(3, 15, 18), (4, 11, 13), (7, 11, 14), (11, 16, 20), (11, 22, 26), (9, 18, 19), (18, 24, 27), (8, 23, 25)]) (.br 4 (.br 13 (.bad 4 11 13) (.bnd [(4, 7, 9), (4, 22, 24), (11, 16, 20), (6, 10, 14), (15, 21, 27), (8, 23, 25)])) (.bnd [(7, 11, 14), (11, 16, 20), (11, 22, 26), (3, 10, 13), (6, 15, 19), (5, 8, 9)]))))) (.br 1 (.br 5 (.br 3 (.bad 1 3 5) (.br 8 (.br 6 (.bad 1 6 8) (.br 9 (.bad 5 8 9) (.br 12 (.br 13 (.bad 5 12 13) (.br 14 (.bad 8 12 14) (.bnd [(1, 15, 17), (1, 21, 23), (4, 22, 24), (19, 25, 27)]))) (.bnd [(1, 15, 17), (1, 21, 23), (4, 22, 24), (13, 18, 20), (19, 25, 27)])))) (.br 19 (.bnd [(1, 15, 17), (1, 21, 23), (5, 12, 13), (9, 18, 19), (14, 19, 20), (19, 25, 27), (4, 22, 24)]) (.bnd [(1, 15, 17), (1, 21, 23), (5, 12, 13), (6, 10, 14), (4, 7, 9), (18, 24, 27)])))) (.br 15 (.br 17 (.bad 1 15 17) (.br 18 (.br 3 (.bad 3 15 18) (.bnd [(1, 6, 8), (1, 21, 23), (9, 18, 19), (13, 18, 20), (18, 24, 27), (7, 22, 25)])) (.br 6 (.br 8 (.bad 1 6 8) (.br 19 (.bad 6 15 19) (.bnd [(1, 21, 23), (6, 10, 14), (4, 7, 9), (20, 26, 27)]))) (.bnd [(1, 21, 23), (3, 10, 13), (4, 7, 9), (8, 12, 14), (19, 25, 27)])))) (.br 20 (.bnd [(1, 6, 8), (1, 21, 23), (12, 17, 20), (13, 18, 20), (14, 19, 20), (20, 26, 27), (4, 7, 9)]) (.br 8 (.br 6 (.bad 1 6 8) (.bnd [(1, 21, 23), (8, 12, 14), (3, 10, 13), (4, 7, 9), (18, 24, 27)])) (.br 10 (.bnd [(1, 21, 23), (3, 10, 13), (6, 10, 14), (4, 7, 9), (18, 24, 27)]) (.br 4 (.bnd [(1, 21, 23), (4, 7, 9), (4, 22, 24), (19, 25, 27)]) (.bnd [(1, 21, 23), (7, 22, 25), (9, 18, 19)]))))))) (.br 12 (.br 18 (.bnd [(3, 15, 18), (5, 12, 13), (8, 12, 14), (12, 17, 20), (12, 23, 26), (9, 18, 19), (18, 24, 27), (7, 22, 25)]) (.br 5 (.br 13 (.bad 5 12 13) (.bnd [(5, 8, 9), (5, 23, 24), (12, 17, 20), (6, 10, 14), (15, 21, 27), (7, 22, 25)])) (.bnd [(8, 12, 14), (12, 17, 20), (12, 23, 26), (3, 10, 13), (6, 15, 19), (4, 7, 9)]))) (.br 18 (.br 19 (.br 9 (.bad 9 18 19) (.br 27 (.br 24 (.bad 18 24 27) (.br 25 (.bad 19 25 27) (.br 10 (.br 15 (.br 3 (.bad 3 15 18) (.br 6 (.bad 6 15 19) (.br 21 (.bad 15 21 27) (.bnd [(13, 18, 20)])))) (.bnd [(3, 10, 13), (6, 10, 14), (10, 21, 26)])) (.br 15 (.br 3 (.bad 3 15 18) (.br 6 (.bad 6 15 19) (.br 21 (.bad 15 21 27) (.bnd [(13, 18, 20)])))) (.br 20 (.br 13 (.bad 13 18 20) (.br 14 (.bad 14 19 20) (.br 26 (.bad 20 26 27) (.bnd [])))) (.br 2 (.br 3 (.br 4 (.br 5 (.br 6 (.br 7 (.br 8 (.br 13 (.br 14 (.br 16 (.br 17 (.br 21 (.br 22 (.br 23 (.br 26 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))))) (.bnd [(3, 15, 18), (13, 18, 20), (6, 10, 14), (4, 22, 24), (8, 23, 25)]))) (.bnd [(3, 15, 18), (13, 18, 20), (18, 24, 27), (6, 10, 14), (4, 7, 9), (8, 23, 25)])) (.br 10 (.bnd [(3, 10, 13), (6, 10, 14), (10, 21, 26), (4, 7, 9), (5, 23, 24), (19, 25, 27)]) (.br 19 (.bnd [(6, 15, 19), (14, 19, 20), (19, 25, 27), (4, 7, 9), (5, 23, 24)]) (.br 4 (.bnd [(4, 7, 9), (4, 22, 24), (15, 21, 27), (8, 23, 25)]) (.bnd [(15, 21, 27), (7, 22, 25), (5, 8, 9)])))))))))

def T8_0 : List (ℕ × List ℕ × List ℕ × ℕ) := [(217014780, [0, 6, 7, 3, 4, 1, 8, 5, 2, 9], [0, 5, 8, 3, 4, 7, 1, 2, 6, 9], M9_0)]

theorem L8_0 : LinkP 8 (17 + 1) M8_0 Ms9 :=
  link_step 8 (by norm_num) 17 M8_0 Ms9 C8_0 Z8_0 T8_0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def C8_1 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0, 1, 2), (0, 1, 2)), ((0, 1, 3), (0, 3, 4)), ((0, 1, 4), (0, 6, 7)), ((0, 1, 6), (0, 15, 16)), ((0, 1, 7), (0, 21, 22)), ((0, 2, 3), (1, 3, 5)), ((0, 2, 4), (1, 6, 8)), ((0, 2, 6), (1, 15, 17)), ((0, 2, 7), (1, 21, 23)), ((0, 3, 5), (3, 10, 13)), ((0, 3, 6), (3, 15, 18)), ((0, 4, 5), (6, 10, 14)), ((0, 4, 6), (6, 15, 19)), ((0, 5, 7), (10, 21, 26)), ((1, 2, 5), (2, 11, 12)), ((1, 3, 4), (4, 7, 9)), ((1, 3, 5), (4, 11, 13)), ((1, 3, 7), (4, 22, 24)), ((1, 4, 5), (7, 11, 14)), ((1, 4, 7), (7, 22, 25)), ((1, 5, 6), (11, 16, 20)), ((1, 5, 7), (11, 22, 26)), ((1, 6, 7), (16, 22, 27)), ((2, 3, 4), (5, 8, 9)), ((2, 3, 5), (5, 12, 13)), ((2, 3, 7), (5, 23, 24)), ((2, 4, 5), (8, 12, 14)), ((2, 4, 7), (8, 23, 25)), ((2, 5, 6), (12, 17, 20)), ((2, 5, 7), (12, 23, 26)), ((2, 6, 7), (17, 23, 27)), ((3, 4, 6), (9, 18, 19)), ((3, 5, 6), (13, 18, 20)), ((3, 6, 7), (18, 24, 27)), ((4, 5, 6), (14, 19, 20)), ((4, 6, 7), (19, 25, 27))]

def Z8_1 : Cert := (.br 0 (.br 1 (.br 2 (.bad 0 1 2) (.br 22 (.br 21 (.bad 0 21 22) (.br 3 (.br 4 (.bad 0 3 4) (.br 5 (.bad 1 3 5) (.bnd [(0, 6, 7), (0, 15, 16), (3, 10, 13), (11, 22, 26), (8, 12, 14), (17, 23, 27), (9, 18, 19)]))) (.br 6 (.br 7 (.bad 0 6 7) (.br 8 (.bad 1 6 8) (.bnd [(0, 15, 16), (6, 10, 14), (4, 22, 24), (11, 22, 26), (5, 12, 13), (17, 23, 27), (9, 18, 19)]))) (.br 11 (.br 26 (.bad 11 22 26) (.bnd [(0, 15, 16), (4, 11, 13), (7, 11, 14), (5, 8, 9), (12, 17, 20), (18, 24, 27)])) (.br 12 (.bnd [(0, 15, 16), (4, 22, 24), (7, 22, 25), (5, 12, 13), (8, 12, 14), (12, 17, 20), (12, 23, 26), (9, 18, 19)]) (.bnd [(0, 15, 16), (4, 22, 24), (7, 22, 25), (5, 8, 9), (17, 23, 27), (13, 18, 20)])))))) (.br 23 (.br 21 (.bad 1 21 23) (.bnd [(0, 3, 4), (0, 6, 7), (0, 15, 16), (5, 23, 24), (8, 23, 25), (12, 23, 26), (17, 23, 27), (9, 18, 19)])) (.br 3 (.br 4 (.bad 0 3 4) (.br 5 (.bad 1 3 5) (.br 6 (.br 7 (.bad 0 6 7) (.br 8 (.bad 1 6 8) (.bnd [(0, 15, 16), (3, 10, 13), (12, 17, 20), (9, 18, 19)]))) (.bnd [(0, 15, 16), (3, 10, 13), (7, 11, 14), (12, 17, 20), (9, 18, 19)])))) (.bnd [(0, 6, 7), (0, 15, 16), (10, 21, 26), (4, 11, 13), (5, 8, 9), (12, 17, 20), (18, 24, 27)]))))) (.br 11 (.br 12 (.br 2 (.bad 2 11 12) (.bnd [(0, 3, 4), (0, 6, 7), (0, 15, 16), (0, 21, 22), (5, 12, 13), (8, 12, 14), (12, 17, 20), (12, 23, 26), (9, 18, 19)])) (.br 22 (.br 21 (.bad 0 21 22) (.br 26 (.bad 11 22 26) (.br 4 (.br 3 (.bad 0 3 4) (.br 13 (.bad 4 11 13) (.br 24 (.bad 4 22 24) (.bnd [(0, 6, 7), (0, 15, 16), (5, 8, 9), (17, 23, 27), (14, 19, 20)])))) (.bnd [(0, 6, 7), (0, 15, 16), (3, 10, 13), (5, 8, 9), (17, 23, 27), (14, 19, 20)])))) (.br 18 (.bnd [(0, 3, 4), (0, 6, 7), (0, 15, 16), (9, 18, 19), (13, 18, 20), (18, 24, 27), (10, 21, 26), (8, 23, 25)]) (.bnd [(0, 3, 4), (0, 6, 7), (0, 15, 16), (10, 21, 26), (5, 8, 9), (17, 23, 27), (14, 19, 20)])))) (.br 12 (.bnd [(0, 3, 4), (0, 6, 7), (0, 15, 16), (0, 21, 22), (5, 12, 13), (8, 12, 14), (12, 17, 20), (12, 23, 26), (9, 18, 19)]) (.br 18 (.bnd [(0, 3, 4), (0, 6, 7), (0, 15, 16), (0, 21, 22), (9, 18, 19), (13, 18, 20), (18, 24, 27), (8, 23, 25)]) (.bnd [(0, 3, 4), (0, 6, 7), (0, 15, 16), (0, 21, 22), (5, 8, 9), (17, 23, 27), (14, 19, 20)]))))) (.br 11 (.br 12 (.br 2 (.bad 2 11 12) (.br 23 (.br 26 (.bad 12 23 26) (.bnd [(1, 21, 23), (4, 11, 13), (7, 11, 14), (11, 16, 20), (5, 23, 24), (8, 23, 25), (17, 23, 27), (3, 15, 18)])) (.br 13 (.br 4 (.bad 4 11 13) (.br 5 (.bad 5 12 13) (.bnd [(3, 10, 13), (7, 11, 14), (11, 16, 20), (11, 22, 26), (1, 6, 8), (9, 18, 19)]))) (.br 14 (.br 7 (.bad 7 11 14) (.br 8 (.bad 8 12 14) (.bnd [(6, 10, 14), (11, 16, 20), (11, 22, 26), (1, 3, 5), (9, 18, 19)]))) (.bnd [(11, 16, 20), (11, 22, 26), (1, 3, 5), (6, 15, 19), (4, 7, 9), (18, 24, 27)]))))) (.br 1 (.bnd [(1, 3, 5), (1, 6, 8), (1, 15, 17), (1, 21, 23), (4, 11, 13), (7, 11, 14), (11, 16, 20), (11, 22, 26), (9, 18, 19)]) (.br 18 (.bnd [(3, 15, 18), (4, 11, 13), (7, 11, 14), (11, 16, 20), (11, 22, 26), (9, 18, 19), (18, 24, 27), (8, 23, 25)]) (.bnd [(4, 11, 13), (7, 11, 14), (11, 16, 20), (11, 22, 26), (6, 15, 19), (5, 8, 9), (17, 23, 27)])))) (.br 23 (.br 1 (.br 21 (.bad 1 21 23) (.br 5 (.br 3 (.bad 1 3 5) (.br 24 (.bad 5 23 24) (.bnd [(1, 6, 8), (1, 15, 17), (5, 12, 13), (4, 7, 9), (16, 22, 27), (14, 19, 20)]))) (.bnd [(1, 6, 8), (1, 15, 17), (12, 23, 26), (3, 10, 13), (4, 7, 9), (16, 22, 27), (14, 19, 20)]))) (.br 12 (.br 26 (.bad 12 23 26) (.br 18 (.bnd [(3, 15, 18), (5, 12, 13), (8, 12, 14), (12, 17, 20), (9, 18, 19), (18, 24, 27), (7, 22, 25)]) (.bnd [(5, 12, 13), (8, 12, 14), (12, 17, 20), (6, 15, 19), (4, 7, 9), (16, 22, 27)]))) (.br 18 (.bnd [(3, 15, 18), (5, 23, 24), (8, 23, 25), (17, 23, 27), (9, 18, 19), (13, 18, 20), (6, 10, 14)]) (.bnd [(5, 23, 24), (8, 23, 25), (17, 23, 27), (3, 10, 13), (6, 15, 19), (4, 7, 9)])))) (.br 18 (.br 19 (.br 9 (.bad 9 18 19) (.br 1 (.bnd [(1, 3, 5), (1, 6, 8), (1, 15, 17), (13, 18, 20), (18, 24, 27), (10, 21, 26), (7, 22, 25)]) (.br 10 (.bnd [(3, 10, 13), (6, 10, 14), (10, 21, 26), (18, 24, 27), (7, 22, 25), (12, 17, 20)]) (.bnd [(3, 15, 18), (13, 18, 20), (18, 24, 27), (7, 22, 25), (8, 12, 14)])))) (.br 1 (.bnd [(1, 3, 5), (1, 6, 8), (1, 15, 17), (13, 18, 20), (18, 24, 27), (10, 21, 26), (4, 7, 9)]) (.br 10 (.bnd [(3, 10, 13), (6, 10, 14), (10, 21, 26), (18, 24, 27), (4, 7, 9), (12, 17, 20)]) (.bnd [(3, 15, 18), (13, 18, 20), (18, 24, 27), (4, 7, 9), (8, 12, 14)])))) (.br 1 (.bnd [(1, 3, 5), (1, 6, 8), (1, 15, 17), (10, 21, 26), (4, 7, 9), (16, 22, 27), (14, 19, 20)]) (.br 10 (.bnd [(3, 10, 13), (6, 10, 14), (10, 21, 26), (4, 7, 9), (16, 22, 27), (12, 17, 20)]) (.br 12 (.bnd [(5, 12, 13), (8, 12, 14), (12, 17, 20), (6, 15, 19), (4, 7, 9), (16, 22, 27)]) (.br 19 (.bnd [(6, 15, 19), (14, 19, 20), (19, 25, 27), (4, 7, 9)]) (.br 22 (.bnd [(4, 22, 24), (7, 22, 25), (16, 22, 27), (5, 8, 9)]) (.br 9 (.bnd [(4, 7, 9), (5, 8, 9)]) (.br 2 (.br 3 (.br 4 (.br 5 (.br 6 (.br 7 (.br 8 (.br 13 (.br 14 (.br 15 (.br 16 (.br 17 (.br 20 (.br 21 (.br 24 (.br 25 (.br 26 (.br 27 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd []))))))))))))

def T8_1 : List (ℕ × List ℕ × List ℕ × ℕ) := [(255058428, [0, 7, 8, 4, 5, 1, 6, 3, 2, 9], [0, 5, 8, 7, 3, 4, 6, 1, 2, 9], M9_1)]

theorem L8_1 : LinkP 8 (17 + 1) M8_1 Ms9 :=
  link_step 8 (by norm_num) 17 M8_1 Ms9 C8_1 Z8_1 T8_1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def C8_2 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0, 1, 2), (0, 1, 2)), ((0, 1, 3), (0, 3, 4)), ((0, 1, 4), (0, 6, 7)), ((0, 1, 6), (0, 15, 16)), ((0, 1, 7), (0, 21, 22)), ((0, 2, 3), (1, 3, 5)), ((0, 2, 4), (1, 6, 8)), ((0, 2, 6), (1, 15, 17)), ((0, 2, 7), (1, 21, 23)), ((0, 3, 5), (3, 10, 13)), ((0, 3, 6), (3, 15, 18)), ((0, 4, 5), (6, 10, 14)), ((0, 4, 6), (6, 15, 19)), ((0, 5, 7), (10, 21, 26)), ((1, 2, 5), (2, 11, 12)), ((1, 3, 4), (4, 7, 9)), ((1, 3, 5), (4, 11, 13)), ((1, 3, 7), (4, 22, 24)), ((1, 4, 5), (7, 11, 14)), ((1, 4, 7), (7, 22, 25)), ((1, 5, 6), (11, 16, 20)), ((1, 6, 7), (16, 22, 27)), ((2, 3, 4), (5, 8, 9)), ((2, 3, 5), (5, 12, 13)), ((2, 3, 7), (5, 23, 24)), ((2, 4, 5), (8, 12, 14)), ((2, 4, 7), (8, 23, 25)), ((2, 5, 6), (12, 17, 20)), ((2, 6, 7), (17, 23, 27)), ((3, 4, 6), (9, 18, 19)), ((3, 5, 6), (13, 18, 20)), ((3, 5, 7), (13, 24, 26)), ((3, 6, 7), (18, 24, 27)), ((4, 5, 6), (14, 19, 20)), ((4, 5, 7), (14, 25, 26)), ((4, 6, 7), (19, 25, 27))]

def Z8_2 : Cert := (.br 0 (.br 1 (.br 2 (.bad 0 1 2) (.br 13 (.br 14 (.br 3 (.br 4 (.bad 0 3 4) (.br 5 (.bad 1 3 5) (.br 10 (.bad 3 10 13) (.bnd [(0, 6, 7), (0, 15, 16), (0, 21, 22), (8, 12, 14), (13, 18, 20), (13, 24, 26), (17, 23, 27)])))) (.br 6 (.br 7 (.bad 0 6 7) (.br 8 (.bad 1 6 8) (.br 10 (.bad 6 10 14) (.bnd [(0, 15, 16), (0, 21, 22), (4, 11, 13), (5, 12, 13), (13, 18, 20), (13, 24, 26), (17, 23, 27)])))) (.br 20 (.br 18 (.bad 13 18 20) (.br 19 (.bad 14 19 20) (.bnd [(0, 15, 16), (0, 21, 22), (4, 11, 13), (5, 12, 13), (13, 24, 26), (8, 23, 25)]))) (.bnd [(0, 15, 16), (0, 21, 22), (4, 11, 13), (5, 12, 13), (13, 24, 26), (8, 23, 25), (9, 18, 19)])))) (.br 3 (.br 4 (.bad 0 3 4) (.br 5 (.bad 1 3 5) (.br 10 (.bad 3 10 13) (.bnd [(0, 6, 7), (0, 15, 16), (0, 21, 22), (13, 18, 20), (13, 24, 26), (8, 23, 25)])))) (.bnd [(0, 6, 7), (0, 15, 16), (0, 21, 22), (4, 11, 13), (5, 12, 13), (13, 18, 20), (13, 24, 26), (8, 23, 25)]))) (.br 14 (.br 6 (.br 7 (.bad 0 6 7) (.br 8 (.bad 1 6 8) (.br 10 (.bad 6 10 14) (.bnd [(0, 3, 4), (0, 15, 16), (0, 21, 22), (14, 19, 20), (14, 25, 26), (5, 23, 24)])))) (.bnd [(0, 3, 4), (0, 15, 16), (0, 21, 22), (7, 11, 14), (8, 12, 14), (14, 19, 20), (14, 25, 26), (5, 23, 24)])) (.br 15 (.br 16 (.bad 0 15 16) (.br 17 (.bad 1 15 17) (.br 3 (.br 4 (.bad 0 3 4) (.br 5 (.bad 1 3 5) (.br 18 (.bad 3 15 18) (.bnd [(0, 6, 7), (0, 21, 22), (8, 23, 25)])))) (.br 6 (.br 7 (.bad 0 6 7) (.br 8 (.bad 1 6 8) (.br 19 (.bad 6 15 19) (.bnd [(0, 21, 22), (5, 23, 24)])))) (.bnd [(0, 21, 22), (4, 7, 9), (5, 23, 24), (19, 25, 27)]))))) (.br 22 (.br 21 (.bad 0 21 22) (.br 27 (.br 16 (.bad 16 22 27) (.bnd [(0, 3, 4), (0, 6, 7), (17, 23, 27), (18, 24, 27), (19, 25, 27), (5, 8, 9)])) (.br 4 (.br 3 (.bad 0 3 4) (.br 24 (.bad 4 22 24) (.bnd [(0, 6, 7), (11, 16, 20), (5, 8, 9)]))) (.bnd [(0, 6, 7), (1, 3, 5), (11, 16, 20), (8, 23, 25), (9, 18, 19)])))) (.bnd [(0, 3, 4), (0, 6, 7), (1, 21, 23), (11, 16, 20), (5, 8, 9), (18, 24, 27)])))))) (.br 13 (.br 14 (.br 4 (.br 3 (.bad 0 3 4) (.br 11 (.bad 4 11 13) (.br 19 (.br 20 (.bad 14 19 20) (.bnd [(0, 6, 7), (0, 15, 16), (0, 21, 22), (5, 12, 13), (9, 18, 19), (13, 24, 26), (19, 25, 27)])) (.bnd [(0, 6, 7), (0, 15, 16), (0, 21, 22), (5, 12, 13), (13, 18, 20), (13, 24, 26), (8, 23, 25)])))) (.br 12 (.br 5 (.bad 5 12 13) (.br 8 (.bad 8 12 14) (.bnd [(0, 6, 7), (0, 15, 16), (0, 21, 22), (3, 10, 13), (2, 11, 12), (12, 17, 20), (13, 24, 26), (9, 18, 19)]))) (.bnd [(0, 6, 7), (0, 15, 16), (0, 21, 22), (3, 10, 13), (13, 18, 20), (13, 24, 26), (5, 8, 9), (17, 23, 27)]))) (.br 4 (.br 3 (.bad 0 3 4) (.br 11 (.bad 4 11 13) (.bnd [(0, 6, 7), (0, 15, 16), (0, 21, 22), (5, 12, 13), (13, 18, 20), (13, 24, 26), (8, 23, 25)]))) (.bnd [(0, 6, 7), (0, 15, 16), (0, 21, 22), (3, 10, 13), (5, 12, 13), (13, 18, 20), (13, 24, 26), (8, 23, 25)]))) (.br 14 (.br 7 (.br 6 (.bad 0 6 7) (.br 11 (.bad 7 11 14) (.bnd [(0, 3, 4), (0, 15, 16), (0, 21, 22), (8, 12, 14), (14, 19, 20), (14, 25, 26), (5, 23, 24)]))) (.bnd [(0, 3, 4), (0, 15, 16), (0, 21, 22), (6, 10, 14), (8, 12, 14), (14, 19, 20), (14, 25, 26), (5, 23, 24)])) (.br 22 (.br 21 (.bad 0 21 22) (.br 27 (.br 16 (.bad 16 22 27) (.bnd [(0, 3, 4), (0, 6, 7), (17, 23, 27), (18, 24, 27), (19, 25, 27), (2, 11, 12), (5, 8, 9)])) (.br 4 (.br 3 (.bad 0 3 4) (.br 24 (.bad 4 22 24) (.bnd [(0, 6, 7), (0, 15, 16), (2, 11, 12), (5, 8, 9)]))) (.br 15 (.br 16 (.bad 0 15 16) (.bnd [(0, 6, 7), (3, 15, 18), (2, 11, 12), (5, 8, 9)])) (.br 5 (.bnd [(0, 6, 7), (5, 8, 9), (5, 23, 24), (2, 11, 12)]) (.bnd [(0, 6, 7), (2, 11, 12), (8, 23, 25), (9, 18, 19)])))))) (.bnd [(0, 3, 4), (0, 6, 7), (0, 15, 16), (10, 21, 26), (2, 11, 12), (5, 8, 9), (17, 23, 27)]))))) (.br 13 (.br 14 (.br 1 (.br 5 (.br 3 (.bad 1 3 5) (.br 12 (.bad 5 12 13) (.br 19 (.br 20 (.bad 14 19 20) (.bnd [(1, 6, 8), (1, 15, 17), (1, 21, 23), (4, 11, 13), (9, 18, 19), (13, 24, 26), (19, 25, 27)])) (.bnd [(1, 6, 8), (1, 15, 17), (1, 21, 23), (4, 11, 13), (13, 18, 20), (13, 24, 26), (7, 22, 25)])))) (.br 11 (.br 4 (.bad 4 11 13) (.br 7 (.bad 7 11 14) (.bnd [(1, 6, 8), (1, 15, 17), (1, 21, 23), (3, 10, 13), (2, 11, 12), (11, 16, 20), (13, 24, 26), (9, 18, 19)]))) (.bnd [(1, 6, 8), (1, 15, 17), (1, 21, 23), (3, 10, 13), (13, 18, 20), (13, 24, 26), (4, 7, 9), (16, 22, 27)]))) (.br 11 (.br 4 (.bad 4 11 13) (.br 7 (.bad 7 11 14) (.bnd [(3, 10, 13), (2, 11, 12), (11, 16, 20), (13, 24, 26), (6, 15, 19), (5, 8, 9), (17, 23, 27)]))) (.bnd [(3, 10, 13), (5, 12, 13), (13, 18, 20), (13, 24, 26), (6, 15, 19), (4, 7, 9), (16, 22, 27), (8, 23, 25)]))) (.br 1 (.br 5 (.br 3 (.bad 1 3 5) (.br 12 (.bad 5 12 13) (.bnd [(1, 6, 8), (1, 15, 17), (1, 21, 23), (4, 11, 13), (13, 18, 20), (13, 24, 26), (7, 22, 25)]))) (.bnd [(1, 6, 8), (1, 15, 17), (1, 21, 23), (3, 10, 13), (4, 11, 13), (13, 18, 20), (13, 24, 26), (7, 22, 25)])) (.bnd [(3, 10, 13), (4, 11, 13), (5, 12, 13), (13, 18, 20), (13, 24, 26), (6, 15, 19), (7, 22, 25), (17, 23, 27)]))) (.br 14 (.br 1 (.br 8 (.br 6 (.bad 1 6 8) (.br 12 (.bad 8 12 14) (.bnd [(1, 3, 5), (1, 15, 17), (1, 21, 23), (7, 11, 14), (14, 19, 20), (14, 25, 26), (4, 22, 24)]))) (.bnd [(1, 3, 5), (1, 15, 17), (1, 21, 23), (6, 10, 14), (7, 11, 14), (14, 19, 20), (14, 25, 26), (4, 22, 24)])) (.bnd [(6, 10, 14), (7, 11, 14), (8, 12, 14), (14, 19, 20), (14, 25, 26), (3, 15, 18), (4, 22, 24), (17, 23, 27)])) (.br 1 (.br 23 (.br 21 (.bad 1 21 23) (.br 27 (.br 17 (.bad 17 23 27) (.bnd [(1, 3, 5), (1, 6, 8), (16, 22, 27), (18, 24, 27), (19, 25, 27), (2, 11, 12), (4, 7, 9)])) (.br 5 (.br 3 (.bad 1 3 5) (.br 24 (.bad 5 23 24) (.bnd [(1, 6, 8), (1, 15, 17), (2, 11, 12), (4, 7, 9)]))) (.br 15 (.br 17 (.bad 1 15 17) (.bnd [(1, 6, 8), (3, 15, 18), (2, 11, 12), (4, 7, 9)])) (.br 4 (.bnd [(1, 6, 8), (4, 7, 9), (4, 22, 24), (2, 11, 12)]) (.bnd [(1, 6, 8), (2, 11, 12), (7, 22, 25), (9, 18, 19)])))))) (.bnd [(1, 3, 5), (1, 6, 8), (1, 15, 17), (10, 21, 26), (2, 11, 12), (4, 7, 9), (16, 22, 27)])) (.br 27 (.bnd [(16, 22, 27), (17, 23, 27), (18, 24, 27), (19, 25, 27), (10, 21, 26), (2, 11, 12), (4, 7, 9)]) (.br 9 (.br 4 (.br 7 (.bad 4 7 9) (.bnd [(4, 22, 24), (5, 8, 9), (9, 18, 19), (10, 21, 26), (2, 11, 12)])) (.bnd [(5, 8, 9), (9, 18, 19), (10, 21, 26), (2, 11, 12), (7, 22, 25)])) (.bnd [(3, 15, 18), (10, 21, 26), (2, 11, 12), (4, 22, 24), (8, 23, 25)])))))))

def T8_2 : List (ℕ × List ℕ × List ℕ × ℕ) := []

theorem L8_2 : LinkP 8 (17 + 1) M8_2 Ms9 :=
  link_step 8 (by norm_num) 17 M8_2 Ms9 C8_2 Z8_2 T8_2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def C8_3 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0, 1, 2), (0, 1, 2)), ((0, 1, 3), (0, 3, 4)), ((0, 1, 4), (0, 6, 7)), ((0, 1, 6), (0, 15, 16)), ((0, 1, 7), (0, 21, 22)), ((0, 2, 3), (1, 3, 5)), ((0, 2, 4), (1, 6, 8)), ((0, 2, 6), (1, 15, 17)), ((0, 3, 5), (3, 10, 13)), ((0, 3, 6), (3, 15, 18)), ((0, 4, 5), (6, 10, 14)), ((0, 4, 6), (6, 15, 19)), ((0, 5, 7), (10, 21, 26)), ((1, 2, 5), (2, 11, 12)), ((1, 2, 7), (2, 22, 23)), ((1, 3, 4), (4, 7, 9)), ((1, 3, 5), (4, 11, 13)), ((1, 3, 7), (4, 22, 24)), ((1, 4, 5), (7, 11, 14)), ((1, 4, 7), (7, 22, 25)), ((1, 5, 6), (11, 16, 20)), ((1, 6, 7), (16, 22, 27)), ((2, 3, 4), (5, 8, 9)), ((2, 3, 5), (5, 12, 13)), ((2, 3, 7), (5, 23, 24)), ((2, 4, 5), (8, 12, 14)), ((2, 4, 7), (8, 23, 25)), ((2, 5, 6), (12, 17, 20)), ((2, 6, 7), (17, 23, 27)), ((3, 4, 6), (9, 18, 19)), ((3, 5, 6), (13, 18, 20)), ((3, 5, 7), (13, 24, 26)), ((3, 6, 7), (18, 24, 27)), ((4, 5, 6), (14, 19, 20)), ((4, 5, 7), (14, 25, 26)), ((4, 6, 7), (19, 25, 27))]

def Z8_3 : Cert := (.br 0 (.br 13 (.br 14 (.br 22 (.br 21 (.bad 0 21 22) (.br 1 (.br 2 (.bad 0 1 2) (.br 3 (.br 4 (.bad 0 3 4) (.br 5 (.bad 1 3 5) (.br 10 (.bad 3 10 13) (.bnd [(0, 6, 7), (0, 15, 16), (8, 12, 14), (13, 18, 20), (13, 24, 26), (17, 23, 27)])))) (.br 6 (.br 7 (.bad 0 6 7) (.br 8 (.bad 1 6 8) (.br 10 (.bad 6 10 14) (.bnd [(0, 15, 16), (4, 11, 13), (5, 12, 13), (13, 18, 20), (13, 24, 26), (17, 23, 27)])))) (.bnd [(0, 15, 16), (4, 11, 13), (7, 22, 25), (5, 12, 13), (13, 18, 20), (13, 24, 26), (17, 23, 27)])))) (.br 4 (.br 3 (.bad 0 3 4) (.br 11 (.bad 4 11 13) (.br 24 (.bad 4 22 24) (.bnd [(0, 6, 7), (0, 15, 16), (2, 22, 23), (5, 12, 13), (13, 18, 20), (14, 25, 26)])))) (.bnd [(0, 6, 7), (0, 15, 16), (3, 10, 13), (2, 22, 23), (5, 12, 13), (13, 18, 20), (13, 24, 26), (19, 25, 27)])))) (.br 1 (.br 2 (.bad 0 1 2) (.br 3 (.br 4 (.bad 0 3 4) (.br 5 (.bad 1 3 5) (.br 10 (.bad 3 10 13) (.bnd [(0, 6, 7), (0, 15, 16), (8, 12, 14), (13, 18, 20), (13, 24, 26), (17, 23, 27)])))) (.br 6 (.br 7 (.bad 0 6 7) (.br 8 (.bad 1 6 8) (.br 10 (.bad 6 10 14) (.bnd [(0, 15, 16), (4, 11, 13), (5, 12, 13), (13, 18, 20), (13, 24, 26), (17, 23, 27)])))) (.br 20 (.br 18 (.bad 13 18 20) (.br 19 (.bad 14 19 20) (.bnd [(0, 15, 16), (4, 11, 13), (5, 12, 13), (13, 24, 26), (8, 23, 25)]))) (.bnd [(0, 15, 16), (4, 11, 13), (5, 12, 13), (13, 24, 26), (8, 23, 25), (9, 18, 19)]))))) (.br 11 (.br 4 (.bad 4 11 13) (.br 7 (.bad 7 11 14) (.bnd [(0, 15, 16), (3, 10, 13), (2, 11, 12), (13, 18, 20), (13, 24, 26), (5, 8, 9), (17, 23, 27)]))) (.br 18 (.br 20 (.bad 13 18 20) (.bnd [(0, 3, 4), (0, 6, 7), (0, 15, 16), (5, 12, 13), (9, 18, 19), (13, 24, 26), (8, 23, 25)])) (.bnd [(0, 3, 4), (0, 6, 7), (0, 15, 16), (5, 12, 13), (13, 24, 26), (14, 19, 20), (8, 23, 25)]))))) (.br 22 (.br 21 (.bad 0 21 22) (.br 1 (.br 2 (.bad 0 1 2) (.br 3 (.br 4 (.bad 0 3 4) (.br 5 (.bad 1 3 5) (.br 10 (.bad 3 10 13) (.bnd [(0, 6, 7), (0, 15, 16), (13, 18, 20), (13, 24, 26), (8, 23, 25)])))) (.bnd [(0, 6, 7), (0, 15, 16), (4, 11, 13), (5, 12, 13), (13, 18, 20), (13, 24, 26), (8, 23, 25)]))) (.bnd [(0, 3, 4), (0, 6, 7), (0, 15, 16), (2, 22, 23), (5, 12, 13), (13, 18, 20), (13, 24, 26), (19, 25, 27)]))) (.br 1 (.br 2 (.bad 0 1 2) (.br 3 (.br 4 (.bad 0 3 4) (.br 5 (.bad 1 3 5) (.br 10 (.bad 3 10 13) (.bnd [(0, 6, 7), (0, 15, 16), (13, 18, 20), (13, 24, 26), (8, 23, 25)])))) (.bnd [(0, 6, 7), (0, 15, 16), (4, 11, 13), (5, 12, 13), (13, 18, 20), (13, 24, 26), (8, 23, 25)]))) (.br 18 (.br 20 (.bad 13 18 20) (.bnd [(0, 3, 4), (0, 6, 7), (0, 15, 16), (5, 12, 13), (9, 18, 19), (13, 24, 26), (8, 23, 25)])) (.br 4 (.br 3 (.bad 0 3 4) (.br 11 (.bad 4 11 13) (.bnd [(0, 6, 7), (0, 15, 16), (5, 12, 13), (13, 24, 26), (8, 23, 25)]))) (.bnd [(0, 6, 7), (0, 15, 16), (3, 10, 13), (5, 12, 13), (13, 24, 26), (8, 23, 25)])))))) (.br 14 (.br 22 (.br 21 (.bad 0 21 22) (.br 1 (.br 2 (.bad 0 1 2) (.br 6 (.br 7 (.bad 0 6 7) (.br 8 (.bad 1 6 8) (.br 10 (.bad 6 10 14) (.bnd [(0, 3, 4), (0, 15, 16), (14, 19, 20), (14, 25, 26), (5, 23, 24)])))) (.bnd [(0, 3, 4), (0, 15, 16), (7, 11, 14), (8, 12, 14), (14, 19, 20), (14, 25, 26), (5, 23, 24)]))) (.bnd [(0, 3, 4), (0, 6, 7), (0, 15, 16), (2, 22, 23), (8, 12, 14), (14, 19, 20), (14, 25, 26), (18, 24, 27)]))) (.br 1 (.br 2 (.bad 0 1 2) (.br 6 (.br 7 (.bad 0 6 7) (.br 8 (.bad 1 6 8) (.br 10 (.bad 6 10 14) (.bnd [(0, 3, 4), (0, 15, 16), (14, 19, 20), (14, 25, 26), (5, 23, 24)])))) (.bnd [(0, 3, 4), (0, 15, 16), (7, 11, 14), (8, 12, 14), (14, 19, 20), (14, 25, 26), (5, 23, 24)]))) (.br 19 (.br 20 (.bad 14 19 20) (.bnd [(0, 3, 4), (0, 6, 7), (0, 15, 16), (8, 12, 14), (9, 18, 19), (14, 25, 26), (5, 23, 24)])) (.br 7 (.br 6 (.bad 0 6 7) (.br 11 (.bad 7 11 14) (.bnd [(0, 3, 4), (0, 15, 16), (8, 12, 14), (14, 25, 26), (5, 23, 24)]))) (.bnd [(0, 3, 4), (0, 15, 16), (6, 10, 14), (8, 12, 14), (14, 25, 26), (5, 23, 24)]))))) (.br 22 (.br 21 (.bad 0 21 22) (.br 1 (.br 2 (.bad 0 1 2) (.br 15 (.br 16 (.bad 0 15 16) (.br 17 (.bad 1 15 17) (.br 3 (.br 4 (.bad 0 3 4) (.br 5 (.bad 1 3 5) (.br 18 (.bad 3 15 18) (.bnd [(0, 6, 7), (8, 23, 25)])))) (.bnd [(0, 6, 7), (4, 22, 24), (5, 8, 9), (19, 25, 27)])))) (.br 27 (.br 16 (.bad 16 22 27) (.bnd [(0, 3, 4), (0, 6, 7), (17, 23, 27), (18, 24, 27), (19, 25, 27), (5, 8, 9)])) (.br 4 (.br 3 (.bad 0 3 4) (.br 24 (.bad 4 22 24) (.bnd [(0, 6, 7), (11, 16, 20), (5, 8, 9)]))) (.bnd [(0, 6, 7), (1, 3, 5), (11, 16, 20), (8, 23, 25), (9, 18, 19)]))))) (.bnd [(0, 3, 4), (0, 6, 7), (0, 15, 16), (2, 22, 23), (5, 8, 9), (12, 17, 20), (18, 24, 27)]))) (.bnd [(0, 1, 2), (0, 3, 4), (0, 6, 7), (0, 15, 16), (10, 21, 26), (5, 8, 9), (12, 17, 20), (18, 24, 27)])))) (.br 13 (.br 14 (.br 5 (.br 12 (.bad 5 12 13) (.br 18 (.br 20 (.bad 13 18 20) (.br 22 (.bnd [(1, 3, 5), (6, 10, 14), (2, 22, 23), (4, 11, 13), (7, 22, 25), (16, 22, 27), (5, 8, 9), (13, 24, 26)]) (.br 1 (.br 3 (.bad 1 3 5) (.bnd [(1, 6, 8), (1, 15, 17), (4, 11, 13), (5, 23, 24), (9, 18, 19), (14, 25, 26)])) (.bnd [(3, 10, 13), (4, 11, 13), (5, 8, 9), (5, 23, 24), (14, 25, 26), (6, 15, 19)])))) (.bnd [(1, 3, 5), (6, 10, 14), (4, 11, 13), (5, 8, 9), (5, 23, 24), (14, 19, 20), (14, 25, 26), (16, 22, 27)]))) (.br 11 (.br 4 (.bad 4 11 13) (.br 7 (.bad 7 11 14) (.bnd [(3, 10, 13), (2, 11, 12), (11, 16, 20), (13, 24, 26), (1, 6, 8), (17, 23, 27), (9, 18, 19)]))) (.bnd [(3, 10, 13), (8, 12, 14), (13, 18, 20), (13, 24, 26), (1, 15, 17), (2, 22, 23), (4, 7, 9), (19, 25, 27)]))) (.br 5 (.br 12 (.bad 5 12 13) (.bnd [(1, 3, 5), (4, 11, 13), (5, 8, 9), (5, 23, 24), (13, 18, 20), (6, 15, 19), (10, 21, 26), (7, 22, 25)])) (.br 18 (.br 20 (.bad 13 18 20) (.br 22 (.bnd [(3, 10, 13), (2, 22, 23), (4, 11, 13), (7, 22, 25), (16, 22, 27), (9, 18, 19), (13, 24, 26), (1, 6, 8)]) (.bnd [(3, 10, 13), (4, 11, 13), (9, 18, 19), (13, 24, 26), (1, 6, 8), (17, 23, 27)]))) (.bnd [(3, 10, 13), (4, 11, 13), (13, 24, 26), (1, 6, 8), (2, 22, 23), (12, 17, 20), (19, 25, 27)])))) (.br 14 (.br 8 (.br 12 (.bad 8 12 14) (.bnd [(1, 6, 8), (7, 11, 14), (5, 8, 9), (8, 23, 25), (14, 19, 20), (3, 15, 18), (10, 21, 26), (4, 22, 24)])) (.br 19 (.br 20 (.bad 14 19 20) (.br 22 (.bnd [(6, 10, 14), (2, 22, 23), (4, 22, 24), (7, 11, 14), (16, 22, 27), (9, 18, 19), (14, 25, 26), (1, 3, 5)]) (.bnd [(6, 10, 14), (7, 11, 14), (9, 18, 19), (14, 25, 26), (1, 3, 5), (17, 23, 27)]))) (.bnd [(6, 10, 14), (7, 11, 14), (14, 25, 26), (1, 3, 5), (2, 22, 23), (12, 17, 20), (18, 24, 27)]))) (.br 22 (.bnd [(2, 22, 23), (4, 22, 24), (7, 22, 25), (16, 22, 27), (1, 3, 5), (6, 15, 19), (10, 21, 26), (12, 17, 20)]) (.bnd [(1, 3, 5), (6, 15, 19), (10, 21, 26), (2, 11, 12), (4, 7, 9), (8, 23, 25), (18, 24, 27)])))))

def T8_3 : List (ℕ × List ℕ × List ℕ × ℕ) := []

theorem L8_3 : LinkP 8 (17 + 1) M8_3 Ms9 :=
  link_step 8 (by norm_num) 17 M8_3 Ms9 C8_3 Z8_3 T8_3 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def C8_4 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0, 1, 2), (0, 1, 2)), ((0, 1, 3), (0, 3, 4)), ((0, 1, 4), (0, 6, 7)), ((0, 1, 6), (0, 15, 16)), ((0, 1, 7), (0, 21, 22)), ((0, 2, 3), (1, 3, 5)), ((0, 2, 4), (1, 6, 8)), ((0, 2, 6), (1, 15, 17)), ((0, 2, 7), (1, 21, 23)), ((0, 3, 5), (3, 10, 13)), ((0, 3, 6), (3, 15, 18)), ((0, 4, 5), (6, 10, 14)), ((0, 5, 6), (10, 15, 20)), ((0, 5, 7), (10, 21, 26)), ((1, 2, 5), (2, 11, 12)), ((1, 3, 4), (4, 7, 9)), ((1, 3, 5), (4, 11, 13)), ((1, 3, 7), (4, 22, 24)), ((1, 4, 5), (7, 11, 14)), ((1, 4, 6), (7, 16, 19)), ((1, 4, 7), (7, 22, 25)), ((1, 5, 6), (11, 16, 20)), ((1, 6, 7), (16, 22, 27)), ((2, 3, 4), (5, 8, 9)), ((2, 3, 5), (5, 12, 13)), ((2, 3, 7), (5, 23, 24)), ((2, 4, 5), (8, 12, 14)), ((2, 4, 6), (8, 17, 19)), ((2, 4, 7), (8, 23, 25)), ((2, 5, 6), (12, 17, 20)), ((2, 6, 7), (17, 23, 27)), ((3, 4, 6), (9, 18, 19)), ((3, 5, 7), (13, 24, 26)), ((3, 6, 7), (18, 24, 27)), ((4, 5, 7), (14, 25, 26)), ((5, 6, 7), (20, 26, 27))]

def Z8_4 : Cert := (.br 0 (.br 1 (.br 2 (.bad 0 1 2) (.br 7 (.br 6 (.bad 0 6 7) (.br 3 (.br 4 (.bad 0 3 4) (.br 5 (.bad 1 3 5) (.br 15 (.br 16 (.bad 0 15 16) (.br 17 (.bad 1 15 17) (.br 18 (.bad 3 15 18) (.bnd [(0, 21, 22), (3, 10, 13), (7, 11, 14), (8, 23, 25), (20, 26, 27)])))) (.bnd [(0, 21, 22), (3, 10, 13), (7, 11, 14), (7, 16, 19), (8, 23, 25), (12, 17, 20), (18, 24, 27)])))) (.br 8 (.bnd [(0, 15, 16), (0, 21, 22), (4, 7, 9), (7, 11, 14), (8, 17, 19), (8, 23, 25), (5, 12, 13), (18, 24, 27)]) (.br 16 (.br 15 (.bad 0 15 16) (.br 19 (.bad 7 16 19) (.bnd [(0, 21, 22), (4, 7, 9), (7, 11, 14), (5, 12, 13), (17, 23, 27)]))) (.bnd [(0, 21, 22), (1, 15, 17), (4, 7, 9), (7, 11, 14), (5, 12, 13), (18, 24, 27)]))))) (.br 8 (.br 6 (.bad 1 6 8) (.bnd [(0, 3, 4), (0, 15, 16), (0, 21, 22), (5, 8, 9), (8, 12, 14), (8, 17, 19), (8, 23, 25), (13, 24, 26)])) (.br 3 (.br 4 (.bad 0 3 4) (.br 5 (.bad 1 3 5) (.bnd [(0, 15, 16), (0, 21, 22), (3, 10, 13), (12, 17, 20), (9, 18, 19), (14, 25, 26)]))) (.bnd [(0, 15, 16), (0, 21, 22), (6, 10, 14), (4, 11, 13), (5, 23, 24), (12, 17, 20), (9, 18, 19)]))))) (.br 7 (.br 6 (.bad 0 6 7) (.br 4 (.br 3 (.bad 0 3 4) (.br 9 (.bad 4 7 9) (.br 11 (.br 13 (.bad 4 11 13) (.br 14 (.bad 7 11 14) (.bnd [(0, 15, 16), (0, 21, 22), (2, 11, 12), (5, 23, 24), (8, 17, 19), (20, 26, 27)]))) (.bnd [(0, 15, 16), (0, 21, 22), (5, 12, 13), (8, 17, 19), (18, 24, 27), (14, 25, 26)])))) (.br 8 (.bnd [(0, 15, 16), (0, 21, 22), (7, 11, 14), (5, 8, 9), (8, 17, 19), (8, 23, 25), (3, 10, 13), (18, 24, 27)]) (.bnd [(0, 15, 16), (0, 21, 22), (7, 11, 14), (3, 10, 13), (5, 23, 24), (12, 17, 20), (9, 18, 19)])))) (.br 8 (.br 10 (.bnd [(0, 3, 4), (0, 15, 16), (0, 21, 22), (6, 10, 14), (5, 8, 9), (8, 17, 19), (8, 23, 25), (2, 11, 12), (13, 24, 26)]) (.bnd [(0, 3, 4), (0, 15, 16), (0, 21, 22), (5, 8, 9), (8, 12, 14), (8, 17, 19), (8, 23, 25), (13, 24, 26)])) (.bnd [(0, 3, 4), (0, 15, 16), (0, 21, 22), (6, 10, 14), (2, 11, 12), (5, 23, 24), (9, 18, 19), (20, 26, 27)])))) (.br 8 (.br 1 (.br 6 (.bad 1 6 8) (.br 5 (.br 3 (.bad 1 3 5) (.br 9 (.bad 5 8 9) (.br 11 (.bnd [(1, 15, 17), (1, 21, 23), (2, 11, 12), (4, 11, 13), (7, 11, 14), (11, 16, 20), (18, 24, 27)]) (.bnd [(1, 15, 17), (1, 21, 23), (5, 12, 13), (4, 22, 24), (7, 16, 19), (14, 25, 26)])))) (.br 7 (.bnd [(1, 15, 17), (1, 21, 23), (4, 7, 9), (7, 11, 14), (7, 16, 19), (7, 22, 25), (3, 10, 13), (18, 24, 27)]) (.bnd [(1, 15, 17), (1, 21, 23), (8, 12, 14), (3, 10, 13), (4, 22, 24), (11, 16, 20), (9, 18, 19)])))) (.br 7 (.br 10 (.bnd [(3, 10, 13), (6, 10, 14), (10, 15, 20), (10, 21, 26), (4, 7, 9), (7, 16, 19), (7, 22, 25), (2, 11, 12), (5, 23, 24)]) (.br 11 (.br 14 (.bad 7 11 14) (.bnd [(2, 11, 12), (4, 7, 9), (7, 16, 19), (7, 22, 25), (3, 15, 18), (5, 23, 24), (20, 26, 27)])) (.bnd [(4, 7, 9), (7, 16, 19), (7, 22, 25), (8, 12, 14), (3, 15, 18), (5, 23, 24), (20, 26, 27)]))) (.br 10 (.bnd [(3, 10, 13), (6, 10, 14), (10, 15, 20), (10, 21, 26), (5, 8, 9), (8, 17, 19), (8, 23, 25), (2, 11, 12), (4, 22, 24)]) (.bnd [(5, 8, 9), (8, 12, 14), (8, 17, 19), (8, 23, 25), (3, 15, 18), (4, 11, 13), (16, 22, 27)])))) (.br 7 (.br 10 (.bnd [(3, 10, 13), (6, 10, 14), (10, 15, 20), (10, 21, 26), (4, 7, 9), (7, 16, 19), (7, 22, 25), (2, 11, 12), (5, 23, 24)]) (.br 11 (.br 14 (.bad 7 11 14) (.bnd [(2, 11, 12), (4, 7, 9), (7, 16, 19), (7, 22, 25), (1, 3, 5), (17, 23, 27), (13, 24, 26)])) (.br 24 (.bnd [(4, 7, 9), (7, 16, 19), (7, 22, 25), (5, 23, 24), (13, 24, 26), (18, 24, 27), (1, 15, 17)]) (.br 1 (.bnd [(1, 3, 5), (1, 15, 17), (1, 21, 23), (4, 7, 9), (7, 16, 19), (7, 22, 25), (20, 26, 27)]) (.bnd [(4, 7, 9), (7, 16, 19), (7, 22, 25), (3, 15, 18), (5, 12, 13), (17, 23, 27)]))))) (.br 10 (.bnd [(3, 10, 13), (6, 10, 14), (10, 15, 20), (10, 21, 26), (2, 11, 12), (4, 22, 24), (17, 23, 27), (9, 18, 19)]) (.br 24 (.br 27 (.br 18 (.bad 18 24 27) (.br 1 (.bnd [(1, 3, 5), (1, 15, 17), (1, 21, 23), (4, 22, 24), (13, 24, 26), (2, 11, 12)]) (.br 11 (.bnd [(2, 11, 12), (4, 11, 13), (11, 16, 20), (5, 23, 24), (14, 25, 26)]) (.bnd [(4, 22, 24), (5, 23, 24), (13, 24, 26), (12, 17, 20)])))) (.bnd [(4, 22, 24), (5, 23, 24), (13, 24, 26), (1, 15, 17), (2, 11, 12), (9, 18, 19)])) (.br 1 (.bnd [(1, 3, 5), (1, 15, 17), (1, 21, 23), (2, 11, 12), (16, 22, 27), (9, 18, 19), (14, 25, 26)]) (.br 11 (.bnd [(2, 11, 12), (4, 11, 13), (11, 16, 20), (3, 15, 18), (17, 23, 27), (14, 25, 26)]) (.bnd [(3, 15, 18), (16, 22, 27), (5, 12, 13), (14, 25, 26)]))))))))

def T8_4 : List (ℕ × List ℕ × List ℕ × ℕ) := []

theorem L8_4 : LinkP 8 (17 + 1) M8_4 Ms9 :=
  link_step 8 (by norm_num) 17 M8_4 Ms9 C8_4 Z8_4 T8_4 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def C8_5 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0, 1, 2), (0, 1, 2)), ((0, 1, 3), (0, 3, 4)), ((0, 1, 4), (0, 6, 7)), ((0, 1, 6), (0, 15, 16)), ((0, 1, 7), (0, 21, 22)), ((0, 2, 3), (1, 3, 5)), ((0, 2, 4), (1, 6, 8)), ((0, 2, 6), (1, 15, 17)), ((0, 3, 5), (3, 10, 13)), ((0, 3, 6), (3, 15, 18)), ((0, 4, 5), (6, 10, 14)), ((0, 5, 6), (10, 15, 20)), ((0, 5, 7), (10, 21, 26)), ((1, 2, 5), (2, 11, 12)), ((1, 2, 7), (2, 22, 23)), ((1, 3, 4), (4, 7, 9)), ((1, 3, 5), (4, 11, 13)), ((1, 3, 7), (4, 22, 24)), ((1, 4, 5), (7, 11, 14)), ((1, 4, 6), (7, 16, 19)), ((1, 4, 7), (7, 22, 25)), ((1, 5, 6), (11, 16, 20)), ((1, 6, 7), (16, 22, 27)), ((2, 3, 4), (5, 8, 9)), ((2, 3, 5), (5, 12, 13)), ((2, 3, 7), (5, 23, 24)), ((2, 4, 5), (8, 12, 14)), ((2, 4, 6), (8, 17, 19)), ((2, 4, 7), (8, 23, 25)), ((2, 5, 6), (12, 17, 20)), ((2, 6, 7), (17, 23, 27)), ((3, 4, 6), (9, 18, 19)), ((3, 5, 7), (13, 24, 26)), ((3, 6, 7), (18, 24, 27)), ((4, 5, 7), (14, 25, 26)), ((5, 6, 7), (20, 26, 27))]

def Z8_5 : Cert := (.br 0 (.br 7 (.br 6 (.bad 0 6 7) (.br 22 (.br 21 (.bad 0 21 22) (.br 25 (.bad 7 22 25) (.br 3 (.br 4 (.bad 0 3 4) (.bnd [(0, 1, 2), (0, 15, 16), (3, 10, 13), (7, 11, 14), (5, 8, 9), (12, 17, 20), (18, 24, 27)])) (.bnd [(0, 1, 2), (0, 15, 16), (4, 7, 9), (7, 11, 14), (5, 12, 13), (8, 17, 19), (18, 24, 27)])))) (.br 3 (.br 4 (.bad 0 3 4) (.br 5 (.br 1 (.bad 1 3 5) (.br 8 (.br 9 (.bad 5 8 9) (.bnd [(0, 15, 16), (3, 10, 13), (7, 11, 14), (5, 23, 24), (8, 17, 19), (20, 26, 27)])) (.bnd [(0, 15, 16), (3, 10, 13), (7, 11, 14), (5, 23, 24), (12, 17, 20), (9, 18, 19)]))) (.br 15 (.br 16 (.bad 0 15 16) (.br 18 (.bad 3 15 18) (.bnd [(0, 1, 2), (3, 10, 13), (7, 11, 14), (8, 17, 19), (20, 26, 27)]))) (.bnd [(0, 1, 2), (3, 10, 13), (7, 11, 14), (7, 16, 19), (8, 23, 25), (12, 17, 20), (18, 24, 27)])))) (.bnd [(0, 1, 2), (0, 15, 16), (4, 7, 9), (7, 11, 14), (10, 21, 26), (5, 12, 13), (8, 17, 19), (18, 24, 27)])))) (.br 8 (.br 1 (.br 2 (.bad 0 1 2) (.br 6 (.bad 1 6 8) (.bnd [(0, 3, 4), (0, 15, 16), (0, 21, 22), (5, 8, 9), (8, 12, 14), (8, 17, 19), (8, 23, 25), (13, 24, 26)]))) (.br 10 (.bnd [(0, 3, 4), (0, 15, 16), (0, 21, 22), (6, 10, 14), (5, 8, 9), (8, 17, 19), (8, 23, 25), (2, 11, 12), (13, 24, 26)]) (.bnd [(0, 3, 4), (0, 15, 16), (0, 21, 22), (5, 8, 9), (8, 12, 14), (8, 17, 19), (8, 23, 25), (13, 24, 26)]))) (.br 3 (.br 4 (.bad 0 3 4) (.bnd [(0, 1, 2), (0, 15, 16), (0, 21, 22), (3, 10, 13), (5, 23, 24), (12, 17, 20), (9, 18, 19), (14, 25, 26)])) (.bnd [(0, 1, 2), (0, 15, 16), (0, 21, 22), (6, 10, 14), (4, 11, 13), (5, 23, 24), (12, 17, 20), (9, 18, 19)])))) (.br 8 (.br 5 (.br 9 (.bad 5 8 9) (.br 10 (.br 11 (.bnd [(1, 3, 5), (6, 10, 14), (10, 15, 20), (10, 21, 26), (2, 11, 12), (4, 11, 13), (5, 23, 24), (8, 17, 19), (7, 22, 25)]) (.bnd [(1, 3, 5), (6, 10, 14), (10, 15, 20), (10, 21, 26), (5, 12, 13), (5, 23, 24), (8, 17, 19), (7, 22, 25)])) (.br 11 (.br 12 (.br 2 (.bad 2 11 12) (.br 13 (.bad 5 12 13) (.br 14 (.bad 8 12 14) (.bnd [(1, 3, 5), (11, 16, 20), (5, 23, 24), (8, 17, 19), (7, 22, 25)])))) (.br 22 (.bnd [(1, 3, 5), (2, 22, 23), (4, 11, 13), (7, 11, 14), (11, 16, 20), (8, 17, 19), (18, 24, 27)]) (.bnd [(1, 3, 5), (4, 11, 13), (7, 11, 14), (11, 16, 20), (5, 23, 24), (8, 17, 19)]))) (.br 17 (.br 19 (.bad 8 17 19) (.br 22 (.bnd [(1, 3, 5), (2, 22, 23), (4, 22, 24), (7, 22, 25), (16, 22, 27), (5, 12, 13)]) (.br 1 (.br 3 (.bad 1 3 5) (.br 6 (.bad 1 6 8) (.br 15 (.bad 1 15 17) (.bnd [(5, 12, 13), (5, 23, 24), (14, 25, 26)])))) (.bnd [(5, 12, 13), (5, 23, 24), (3, 15, 18), (14, 25, 26)])))) (.br 22 (.bnd [(1, 3, 5), (2, 22, 23), (4, 22, 24), (7, 22, 25), (16, 22, 27), (5, 12, 13)]) (.bnd [(1, 3, 5), (5, 12, 13), (5, 23, 24), (7, 16, 19), (14, 25, 26)])))))) (.br 7 (.br 10 (.bnd [(1, 6, 8), (3, 10, 13), (10, 15, 20), (10, 21, 26), (4, 7, 9), (7, 11, 14), (7, 16, 19), (7, 22, 25), (17, 23, 27)]) (.bnd [(1, 6, 8), (4, 7, 9), (7, 11, 14), (7, 16, 19), (7, 22, 25), (3, 15, 18), (12, 17, 20), (13, 24, 26)])) (.br 10 (.bnd [(1, 6, 8), (3, 10, 13), (10, 15, 20), (10, 21, 26), (8, 12, 14), (8, 17, 19), (8, 23, 25), (4, 22, 24)]) (.bnd [(1, 6, 8), (8, 12, 14), (8, 17, 19), (8, 23, 25), (3, 15, 18), (4, 11, 13), (16, 22, 27)])))) (.br 7 (.br 10 (.bnd [(3, 10, 13), (6, 10, 14), (10, 15, 20), (10, 21, 26), (4, 7, 9), (7, 16, 19), (7, 22, 25), (2, 11, 12), (5, 23, 24)]) (.br 11 (.br 14 (.bad 7 11 14) (.bnd [(2, 11, 12), (4, 7, 9), (7, 16, 19), (7, 22, 25), (1, 3, 5), (17, 23, 27), (13, 24, 26)])) (.br 22 (.br 25 (.bad 7 22 25) (.bnd [(2, 22, 23), (4, 7, 9), (7, 16, 19), (1, 3, 5), (12, 17, 20), (13, 24, 26)])) (.br 5 (.bnd [(1, 3, 5), (4, 7, 9), (7, 16, 19), (5, 12, 13), (5, 23, 24), (14, 25, 26)]) (.br 17 (.bnd [(1, 15, 17), (4, 7, 9), (7, 16, 19), (12, 17, 20), (17, 23, 27), (13, 24, 26)]) (.bnd [(4, 7, 9), (7, 16, 19), (3, 15, 18), (13, 24, 26)])))))) (.br 10 (.bnd [(3, 10, 13), (6, 10, 14), (10, 15, 20), (10, 21, 26), (2, 11, 12), (4, 22, 24), (17, 23, 27), (9, 18, 19)]) (.br 24 (.br 27 (.br 18 (.bad 18 24 27) (.br 5 (.br 23 (.bad 5 23 24) (.br 11 (.bnd [(1, 3, 5), (2, 11, 12), (4, 11, 13), (11, 16, 20), (14, 25, 26)]) (.bnd [(1, 3, 5), (4, 22, 24), (5, 12, 13), (20, 26, 27)]))) (.br 11 (.bnd [(2, 11, 12), (4, 11, 13), (11, 16, 20), (17, 23, 27), (14, 25, 26)]) (.br 17 (.br 23 (.bad 17 23 27) (.bnd [(1, 15, 17), (4, 22, 24), (12, 17, 20), (13, 24, 26)])) (.br 22 (.br 4 (.bad 4 22 24) (.br 16 (.bad 16 22 27) (.bnd [(2, 22, 23), (13, 24, 26)]))) (.br 26 (.br 13 (.bad 13 24 26) (.br 20 (.bad 20 26 27) (.bnd [(14, 25, 26)]))) (.br 1 (.br 2 (.br 3 (.br 4 (.br 6 (.br 9 (.br 12 (.br 13 (.br 14 (.br 15 (.br 16 (.br 19 (.br 20 (.br 21 (.br 23 (.br 25 (.sol []) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])) (.bnd [])))))))) (.bnd [(4, 22, 24), (5, 23, 24), (13, 24, 26), (1, 15, 17), (2, 11, 12), (9, 18, 19)])) (.br 11 (.bnd [(2, 11, 12), (4, 11, 13), (11, 16, 20), (1, 3, 5), (17, 23, 27), (9, 18, 19), (14, 25, 26)]) (.bnd [(1, 3, 5), (2, 22, 23), (12, 17, 20), (9, 18, 19), (14, 25, 26)])))))))

def T8_5 : List (ℕ × List ℕ × List ℕ × ℕ) := [(196735582, [0, 4, 6, 7, 2, 3, 8, 1, 5, 9], [0, 7, 4, 5, 1, 8, 2, 3, 6, 9], M9_1)]

theorem L8_5 : LinkP 8 (17 + 1) M8_5 Ms9 :=
  link_step 8 (by norm_num) 17 M8_5 Ms9 C8_5 Z8_5 T8_5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem P9_ok : P 9 54 Ms9 :=
  step 8 36 (17 + 1) Ms8 Ms9 (by norm_num) (by intro g k h1 h2; omega)
    (by
      intro M hM
      simp only [Ms8, List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl | rfl | rfl | rfl | rfl
      · exact L8_0
      · exact L8_1
      · exact L8_2
      · exact L8_3
      · exact L8_4
      · exact L8_5)
    P8_ok

/-! ### The two 9-vertex classes as in the statement -/

def G0lit : Finset (Finset (Fin 10)) :=
  {{0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 3, 6}, {0, 3, 7},
          {0, 3, 8}, {0, 4, 6}, {0, 4, 7}, {0, 4, 8}, {0, 5, 6}, {0, 5, 7}, {0, 5, 8}, {0, 6, 7},
          {0, 6, 8}, {0, 7, 8}, {1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 3, 6}, {1, 3, 7}, {1, 3, 8},
          {1, 4, 6}, {1, 4, 7}, {1, 4, 8}, {1, 5, 6}, {1, 5, 7}, {1, 5, 8}, {1, 6, 7}, {1, 6, 8},
          {1, 7, 8}, {2, 3, 6}, {2, 3, 7}, {2, 3, 8}, {2, 4, 6}, {2, 4, 7}, {2, 4, 8}, {2, 5, 6},
          {2, 5, 7}, {2, 5, 8}, {2, 6, 7}, {2, 6, 8}, {2, 7, 8}, {3, 4, 6}, {3, 4, 7}, {3, 4, 8},
          {3, 5, 6}, {3, 5, 7}, {3, 5, 8}, {4, 5, 6}, {4, 5, 7}, {4, 5, 8}}

def G1lit : Finset (Finset (Fin 10)) :=
  {{0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 2, 6}, {0, 3, 7},
          {0, 3, 8}, {0, 4, 6}, {0, 4, 7}, {0, 4, 8}, {0, 5, 6}, {0, 5, 7}, {0, 5, 8}, {0, 6, 7},
          {0, 6, 8}, {0, 7, 8}, {1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 2, 6}, {1, 3, 7}, {1, 3, 8},
          {1, 4, 6}, {1, 4, 7}, {1, 4, 8}, {1, 5, 6}, {1, 5, 7}, {1, 5, 8}, {1, 6, 7}, {1, 6, 8},
          {1, 7, 8}, {2, 3, 4}, {2, 3, 5}, {2, 3, 6}, {2, 4, 7}, {2, 4, 8}, {2, 5, 7}, {2, 5, 8},
          {2, 6, 7}, {2, 6, 8}, {2, 7, 8}, {3, 4, 6}, {3, 4, 7}, {3, 4, 8}, {3, 5, 6}, {3, 5, 7},
          {3, 5, 8}, {3, 6, 7}, {3, 6, 8}, {4, 5, 6}, {4, 5, 7}, {4, 5, 8}}

lemma relG0 : Rel G0lit M9_0 := by
  unfold Rel
  decide +kernel

lemma relG1 : Rel G1lit M9_1 := by
  unfold Rel
  decide +kernel

lemma card3_G0 : ∀ e ∈ G0lit, e.card = 3 := by decide +kernel

lemma card3_G1 : ∀ e ∈ G1lit, e.card = 3 := by decide +kernel

theorem final (y : Fin 10) (G : Finset (Finset (Fin 10))) (hG : ∀ e ∈ G, e.card = 3 ∧ y ∉ e)
    (hfree : ∀ K : Finset (Fin 10), K.card = 4 → ¬ K.powersetCard 3 ⊆ G) (hcard : 54 ≤ G.card) :
    ∃ σ : Equiv.Perm (Fin 10), σ y = 9 ∧ (img σ G = G0lit ∨ img σ G = G1lit) := by
  set τ := Equiv.swap y (9 : Fin 10) with hτ
  have hG' : Fam 9 (img τ G) := by
    intro e he
    unfold img at he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    refine ⟨by rw [Finset.card_image_of_injective _ τ.injective, (hG d hd).1], ?_⟩
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    have hzy : z ≠ y := fun h => (hG d hd).2 (h ▸ hz)
    have hne : τ z ≠ 9 := by
      intro h
      apply hzy
      apply τ.injective
      rw [h, hτ, Equiv.swap_apply_left]
    have h1 := (τ z).isLt
    have h2 : (τ z).val ≠ 9 := fun h => hne (Fin.ext h)
    omega
  obtain ⟨_, σ, hσ, M, hM, hR⟩ :=
    P9_ok (img τ G) hG' (free_img τ G hfree) (by rw [card_img]; exact hcard)
  have hc3 : ∀ e ∈ img σ (img τ G), e.card = 3 := fun e he =>
    (fam_img σ 10 (fun x _ => (σ x).isLt) _ (fun e he => ⟨(hG' e he).1, fun x _ => x.isLt⟩)
      e he).1
  refine ⟨σ * τ, ?_, ?_⟩
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, hτ, Equiv.swap_apply_left]
    exact hσ 9 (by decide)
  · rw [← img_img]
    simp only [Ms9, List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl
    · left; exact rel_unique _ _ _ hc3 card3_G0 hR relG0
    · right; exact rel_unique _ _ _ hc3 card3_G1 hR relG1

end OMA.H1C

theorem OMA.solution : OMA.R_opg_turans_problem_for_hypergraphs_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro y G hG hfree hcard
  obtain ⟨σ, h1, h2⟩ := OMA.H1C.final y G hG hfree hcard
  exact ⟨σ, h1, h2⟩
