import OMAReductions.R_arxiv_2205_12017_R1_H2_R2_H2_R1

/-
Sequenceability for cardinality nine, in an arbitrary abelian group.
Credit: @para1lel. The inverse-pair and triple normalizations, interval
lemmas and linear certificate soundness below are adapted from @jsk1004ha's
proof for cardinality eight (PR #252571). For background see Alspach and
Liversidge, On strongly sequenceable abelian groups, and arXiv:2205.12017.

The new certificates come from searching the integral row span of the
vanishing intervals. At each node choose a permutation. If no ordering
works, some proper interval of this permutation sums to zero. Each child
adds that equation. At a leaf, an explicit integer combination contradicts
nonzeroness of an element, injectivity, or the normalization of small
zero sets. These tests use no cancellation of an integer multiplier in G.
A cut cites an independently checked subtree at exactly the same equations.
-/

namespace OMA.SeqNine

open OMA.S_arxiv_2205_12017

inductive Cert where
  | L : List Int → Cert
  | N : List Nat → List Cert → Cert
  | cut : Cert

def popcnt (k m : Nat) : Nat :=
  (List.range k).countP (fun i => m.testBit i)

def isKnownPair (np m : Nat) : Bool :=
  (List.range np).any (fun r => m.testBit (2 * r) && m.testBit (2 * r + 1))

def isForbMask (k minSz np : Nat) (no3 : Bool) (m : Nat) : Bool :=
  let pc := popcnt k m
  (1 ≤ pc && pc < minSz) || (minSz == 2 && pc == 2 && !isKnownPair np m) ||
  (no3 && pc == 3 && !(minSz == 3 && m.testBit 0 && m.testBit 1 && m.testBit 2))

-- Encode the nine incidences as digits in base 65536. The product
-- scatters the nine bits into digit positions 0,16,...,128. We verify
-- this finite encoding identity below. Gathering is just a heuristic for
-- proposing two masks: the checker verifies the proposed relation exactly.
def ones : Nat := 340287559297026369749534115703797383169
def spread : Nat := 1329268561842100995614854876896460801
def pack (m : Nat) : Int := ↑((m * spread) &&& ones)
def gather (m : Nat) := (((m &&& ones) * spread) >>> 120) % 512

def weighted : List (Int × Nat) → Int
  | [] => 0
  | (c,m) :: t => c * pack m + weighted t

def single (k m : Nat) := m.log2 < k && m == (1 <<< m.log2)

def incompatible (k s p : Nat) (t : Bool) (x y : Nat) : Bool :=
  (y == 0 && isForbMask k s p t x) || (x == 0 && isForbMask k s p t y) ||
  (x != y && single k x && single k y)

def witness (k s p : Nat) (t : Bool) (l : List (Int × Nat)) : Bool :=
  let w := (weighted l + 2 * (ones : Int)).toNat
  let y := gather (w >>> 1) ^^^ 511
  let x := gather w ^^^ y
  let v := (1, y) :: (-1,x) :: l
  k == 9 && incompatible k s p t x y && weighted v == 0 && v.length ≤ 20 &&
    v.all (fun z => z.1.natAbs ≤ 3 && z.2 < 512)

def properIntervalsFromGo (k : Nat) (perm : List Nat) (i : Nat) :
    Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, acc => acc.reverse
  | rem + 1, j, cur, acc =>
    let m := cur ||| (1 <<< perm.getD j 0)
    let acc' := if i == 0 && j + 1 == k then acc else m :: acc
    properIntervalsFromGo k perm i rem (j + 1) m acc'

def properIntervalsFrom (k : Nat) (perm : List Nat) (i : Nat) : List Nat :=
  properIntervalsFromGo k perm i (k - i) i 0 []

def properIntervals (k : Nat) (perm : List Nat) : List Nat :=
  ((List.range k).map (properIntervalsFrom k perm)).flatten

def isPerm (k : Nat) (perm : List Nat) : Bool :=
  perm.length == k && (List.range k).all (fun i => perm.contains i)

mutual
  def checkCert (cuts : List (List Nat)) (k minSz np : Nat) (no3 : Bool) (rows : List Nat) : Cert → Bool
    | .cut => cuts.contains rows
    | .L cs => witness k minSz np no3 (cs.zip rows)
    | .N perm chs =>
      isPerm k perm &&
      checkChildren cuts k minSz np no3 rows
        ((properIntervals k perm).filter (fun m => !isForbMask k minSz np no3 m)) chs

  def checkChildren (cuts : List (List Nat)) (k minSz np : Nat) (no3 : Bool) (rows : List Nat) : List Nat → List Cert → Bool
    | [], [] => true
    | m :: ms, ch :: chs =>
      checkCert cuts k minSz np no3 (m :: rows) ch && checkChildren cuts k minSz np no3 rows ms chs
    | _, _ => false
end

def maskSum {G : Type} [AddCommGroup G] {k : Nat} (a : Fin k → G) (m : Nat) : G :=
  ∑ i : Fin k, if m.testBit i.val then a i else 0

lemma my_zsmul_sum {G : Type} [AddCommGroup G] {ι : Type} [DecidableEq ι]
    (s : Finset ι) (f : ι → G) (c : Int) :
    c • ∑ i ∈ s, f i = ∑ i ∈ s, c • f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, zsmul_add, ih, Finset.sum_insert hx]

lemma testBit_one_shift (a b : Nat) : (1 <<< a).testBit b = (a == b) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hab : a = b
  · subst hab; simp
  · have hbeq : (a == b) = false := beq_false_of_ne hab
    rw [hbeq]
    by_cases hge : b ≥ a
    · have hpos : b - a ≠ 0 := by omega
      have htb : (1 : Nat).testBit (b - a) = false := by
        cases h : (b - a) with
        | zero => omega
        | succ d => simp [Nat.testBit_succ]
      simp [hge, htb]
    · simp [hge]

def digit (m : Nat) (i : Fin 9) : Int := if m.testBit i.val then 1 else 0

set_option maxHeartbeats 4000000 in
lemma pack_correct (m : Nat) (hm : m < 512) :
    pack m = ∑ i : Fin 9, digit m i * (65536 : Int)^i.val := by
  have identity : ∀ x : Fin 512, pack x.val =
        digit x.val 0 * (65536 : Int)^0 +
        digit x.val 1 * (65536 : Int)^1 +
        digit x.val 2 * (65536 : Int)^2 +
        digit x.val 3 * (65536 : Int)^3 +
        digit x.val 4 * (65536 : Int)^4 +
        digit x.val 5 * (65536 : Int)^5 +
        digit x.val 6 * (65536 : Int)^6 +
        digit x.val 7 * (65536 : Int)^7 +
        digit x.val 8 * (65536 : Int)^8 := by decide +kernel
  simpa [Fin.sum_univ_succ, add_assoc] using identity ⟨m,hm⟩

lemma unique_digits {k : Nat} (f : Fin k → Int)
    (hf : ∀ i, |f i| < 65536) (hz : ∑ i : Fin k, f i * (65536 : Int)^i.val = 0) :
    ∀ i, f i = 0 := by
  induction k with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih =>
    let t := ∑ i : Fin k, f i.succ * (65536 : Int)^i.val
    have h : f 0 + t * 65536 = 0 := by
      rw [Fin.sum_univ_succ] at hz
      simpa only [t, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ,
        Finset.sum_mul, mul_assoc] using hz
    have hb := abs_lt.mp (hf 0)
    have ht : t = 0 := by omega
    intro i
    refine Fin.cases (by omega) (fun j => ?_) i
    exact ih (fun i => f i.succ) (fun i => hf i.succ) ht j

def coord : List (Int × Nat) → Fin 9 → Int
  | [], _ => 0
  | (c,m) :: t, i => c * digit m i + coord t i

def evaluate {G : Type} [AddCommGroup G] (a : Fin 9 → G) : List (Int × Nat) → G
  | [] => 0
  | (c,m) :: t => c • maskSum a m + evaluate a t

lemma weighted_zero {G : Type} [AddCommGroup G] (a : Fin 9 → G) (l : List (Int × Nat))
    (hw : weighted l = 0) (hl : l.length ≤ 20)
    (hc : ∀ z ∈ l, z.1.natAbs ≤ 3 ∧ z.2 < 512) : evaluate a l = 0 := by
  have ht : ∀ v : List (Int × Nat), (∀ z ∈ v, z.1.natAbs ≤ 3 ∧ z.2 < 512) →
      (∀ i, |coord v i| ≤ 3 * (v.length : Int)) ∧
      weighted v = (∑ i : Fin 9, coord v i * (65536 : Int)^i.val) ∧
      evaluate a v = ∑ i : Fin 9, coord v i • a i := by
    intro v hv
    induction v with
    | nil => simp [coord, weighted, evaluate]
    | cons z v ih =>
      rcases z with ⟨c,m⟩
      obtain ⟨hb,hc⟩ := hv (c,m) List.mem_cons_self
      obtain ⟨hi,hj,hk⟩ := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
      refine ⟨?_,?_,?_⟩
      · intro i
        have h1 := abs_le.mp (hi i)
        simp only [coord, digit, List.length_cons, abs_le]
        change c.natAbs ≤ 3 at hb
        split <;> simp only [mul_one, mul_zero] <;> omega
      · rw [weighted, hj, pack_correct m hc, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp [coord, add_mul, mul_assoc]
      · rw [evaluate, hk, maskSum, my_zsmul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [coord, digit, add_zsmul]; split <;> simp
  obtain ⟨b,d,e⟩ := ht l hc
  have h := unique_digits (coord l) (fun i => by have := b i; omega) (d.symm.trans hw)
  simp [e,h]

lemma single_mask {G : Type} [AddCommGroup G] (a : Fin 9 → G) (m : Nat)
    (h : single 9 m = true) : ∃ i : Fin 9, m = 1 <<< i.val ∧ maskSum a m = a i := by
  simp only [single, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  let j : Fin 9 := ⟨m.log2,h.1⟩
  refine ⟨j,h.2,?_⟩
  have hm : m = 1 <<< j.val := h.2
  have hbit (i : Fin 9) : m.testBit i.val = true ↔ i = j := by
    rw [hm,testBit_one_shift,beq_iff_eq,← Fin.val_inj,eq_comm]
  simp [maskSum, hbit]

lemma witness_contra {G : Type} [AddCommGroup G] {k s p : Nat} {t : Bool}
    (a : Fin k → G) (hinj : Function.Injective a)
    (hforb : ∀ m, isForbMask k s p t m = true → maskSum a m ≠ 0)
    (rows : List Nat) (cs : List Int) (hr : ∀ r ∈ rows, maskSum a r = 0)
    (hw : witness k s p t (cs.zip rows) = true) : False := by
  simp only [witness, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨rfl,hi⟩,hv⟩,hl⟩,hall⟩ := hw
  have noeq (x y : Nat) (h : incompatible 9 s p t x y = true)
      (he : evaluate a ((1,y) :: (-1,x) :: cs.zip rows) = 0) : False := by
    have h0 : evaluate a (cs.zip rows) = 0 := by
      suffices ∀ l : List (Int × Nat), (∀ z ∈ l, maskSum a z.2 = 0) → evaluate a l = 0 from
        this _ (fun z hz => hr _ (List.of_mem_zip hz).2)
      intro l hy
      induction l with
      | nil => rfl
      | cons z l ih =>
        rcases z with ⟨c,m⟩
        have hm : maskSum a m = 0 := hy (c,m) List.mem_cons_self
        simp [evaluate,hm,ih (fun x hx => hy x (List.mem_cons_of_mem _ hx))]
    have e : maskSum a y = maskSum a x := sub_eq_zero.mp (by simpa [evaluate,h0,← sub_eq_add_neg] using he)
    simp only [incompatible, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    rcases h with (⟨rfl,h⟩|⟨rfl,h⟩)|⟨⟨hne,hx⟩,hy⟩
    · exact hforb x h (e.symm.trans (by simp [maskSum]))
    · exact hforb y h (e.trans (by simp [maskSum]))
    · obtain ⟨i,hi,hmi⟩ := single_mask a x hx
      obtain ⟨j,hj,hmj⟩ := single_mask a y hy
      have hji := hinj (hmj.symm.trans (e.trans hmi))
      exact hne (hi.trans (hji ▸ hj.symm))
  exact noeq _ _ hi (weighted_zero a _ hv hl hall)

lemma perm_properties {k : Nat} (perm : List Nat) (hp : isPerm k perm = true) :
    perm.length = k ∧ perm.Nodup ∧ (∀ x ∈ perm, x < k) ∧ (∀ x < k, x ∈ perm) := by
  simp only [isPerm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    List.contains_eq_mem, decide_eq_true_eq] at hp
  rcases hp with ⟨hlen, hall⟩
  have hsub : (List.range k).toFinset ⊆ perm.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    rw [List.mem_range] at hx
    exact hall x hx
  have hcard_le : k ≤ perm.toFinset.card := by
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup (List.nodup_range), List.length_range] at this
  have hcard_ge : perm.toFinset.card ≤ k := by
    calc perm.toFinset.card ≤ perm.length := List.toFinset_card_le perm
      _ = k := hlen
  have hcard_eq : perm.toFinset.card = perm.length := by omega
  have hnd : perm.Nodup := by
    have aux : ∀ (l : List Nat), l.toFinset.card = l.length → l.Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons x xs ih =>
        intro hc
        by_cases hx : x ∈ xs
        · have : (x :: xs).toFinset = xs.toFinset := by
            ext y; simp only [List.mem_toFinset, List.mem_cons]
            exact ⟨fun h => h.elim (fun heq => heq ▸ hx) id, Or.inr⟩
          have hle := List.toFinset_card_le xs
          simp only [this, List.length_cons] at hc; omega
        · have hne : x ∉ xs.toFinset := by simpa using hx
          have : (x :: xs).toFinset.card = xs.toFinset.card + 1 := by
            rw [List.toFinset_cons, Finset.card_insert_of_notMem hne]
          simp only [List.length_cons] at hc
          exact List.nodup_cons.mpr ⟨hx, ih (by omega)⟩
    exact aux perm hcard_eq
  have heq_set : perm.toFinset = (List.range k).toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · exact (Finset.eq_of_subset_of_card_le hsub (by
        rw [List.toFinset_card_of_nodup (List.nodup_range), List.length_range]; omega)).symm ▸ Finset.Subset.refl _
    · rw [List.toFinset_card_of_nodup (List.nodup_range), List.length_range]; omega
  refine ⟨hlen, hnd, ?_, hall⟩
  intro x hx
  have : x ∈ (List.range k).toFinset := by rw [← heq_set]; exact List.mem_toFinset.mpr hx
  rwa [List.mem_toFinset, List.mem_range] at this

lemma go_mem_acc {k : Nat} (perm : List Nat) (i : Nat) :
    ∀ (rem t cur : Nat) (acc : List Nat) (x : Nat),
      x ∈ acc → x ∈ properIntervalsFromGo k perm i rem t cur acc := by
  intro rem
  induction rem with
  | zero =>
    intro t cur acc x hx
    simp [properIntervalsFromGo, hx]
  | succ d ih =>
    intro t cur acc x hx
    simp only [properIntervalsFromGo]
    apply ih
    split_ifs
    · exact hx
    · exact List.mem_cons_of_mem _ hx

lemma take_succ_drop_eq {α : Type} (l : List α) (i t : Nat) (hit : i ≤ t) (ht : t < l.length) :
    (l.take (t + 1)).drop i = (l.take t).drop i ++ [l[t]'ht] := by
  rw [List.take_succ_eq_append_getElem ht, List.drop_append_of_le_length]
  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt ht)]
  exact hit

lemma properIntervals_spec {k : Nat} (perm : List Nat) (hlen : perm.length = k) (i j : Nat)
    (hij : i < j) (hjk : j ≤ k) (hprop : ¬(i = 0 ∧ j = k)) :
    ((perm.take j).drop i).foldl (fun acc x => acc ||| (1 <<< x)) 0 ∈ properIntervals k perm := by
  have hgo : ∀ (rem t : Nat), t + rem = k → i ≤ t → t < j → ∀ (cur : Nat) (acc : List Nat),
      cur = ((perm.take t).drop i).foldl (fun a x => a ||| (1 <<< x)) 0 →
      (((perm.take j).drop i).foldl (fun a x => a ||| (1 <<< x)) 0) ∈
        properIntervalsFromGo k perm i rem t cur acc := by
    intro rem
    induction rem with
    | zero => intro t hsum _ htj _ _ _; omega
    | succ d ih =>
      intro t hsum ht htj cur acc hcur
      simp only [properIntervalsFromGo]
      have hltp : t < perm.length := by omega
      have hget : perm.getD t 0 = perm[t]'hltp := by
        simp [List.getD, List.getElem?_eq_getElem hltp]
      have hstep : (cur ||| (1 <<< perm.getD t 0)) =
          ((perm.take (t + 1)).drop i).foldl (fun a x => a ||| (1 <<< x)) 0 := by
        rw [hcur, hget, take_succ_drop_eq perm i t ht hltp, List.foldl_append]
        simp
      by_cases hteq : t + 1 = j
      · have hcond : (i == 0 && t + 1 == k) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          omega
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        apply go_mem_acc
        rw [← hteq, ← hstep]
        exact List.mem_cons_self
      · exact ih (t + 1) (by omega) (by omega) (by omega) _ _ hstep
  have hfrom : ((perm.take j).drop i).foldl (fun acc x => acc ||| (1 <<< x)) 0 ∈
      properIntervalsFrom k perm i := by
    exact hgo (k - i) i (by omega) le_rfl hij 0 [] (by simp)
  simp only [properIntervals, List.mem_flatten, List.mem_map, List.mem_range]
  exact ⟨properIntervalsFrom k perm i, ⟨i, by omega, rfl⟩, hfrom⟩

lemma foldl_or_testBit (l : List Nat) (init x : Nat) :
    (l.foldl (fun acc y => acc ||| (1 <<< y)) init).testBit x =
      (init.testBit x || l.any (fun y => y == x)) := by
  induction l generalizing init with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, List.any_cons, ih, Nat.testBit_or, testBit_one_shift, Bool.or_assoc]

lemma sublist_sum_eq_maskSum {G : Type} [AddCommGroup G] {k : Nat}
    (a : Fin k → G) (sub : List Nat) (hnd : sub.Nodup) (hlt : ∀ x ∈ sub, x < k) :
    (sub.map (fun x => if h : x < k then a ⟨x, h⟩ else 0)).sum =
      maskSum a (sub.foldl (fun acc x => acc ||| (1 <<< x)) 0) := by
  have h1 : (sub.map (fun x => if h : x < k then a ⟨x, h⟩ else 0)).sum =
      ∑ x ∈ sub.toFinset, if h : x < k then a ⟨x, h⟩ else 0 := by
    simpa using (List.sum_toFinset (fun x => if h : x < k then a ⟨x, h⟩ else 0) hnd).symm
  rw [h1]
  simp only [maskSum]
  have h2 : ∑ i : Fin k, (if (sub.foldl (fun acc x => acc ||| (1 <<< x)) 0).testBit i.val = true then a i else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val ∈ sub), a i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or]
    have hiff : (sub.any (fun y => y == i.val) = true) ↔ i.val ∈ sub := by
      simp [List.any_eq_true]
    by_cases hmem : i.val ∈ sub
    · simp [hmem, hiff.mpr hmem]
    · have hfalse : sub.any (fun y => y == i.val) = false := by
        cases h : sub.any (fun y => y == i.val)
        · rfl
        · exact absurd (hiff.mp h) hmem
      simp [hmem, hfalse]
  rw [h2]
  symm
  refine Finset.sum_nbij (fun i : Fin k => i.val) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact List.mem_toFinset.mpr hi
  · intro i1 _ i2 _ heq
    exact Fin.ext heq
  · intro x hx
    rw [Finset.mem_coe, List.mem_toFinset] at hx
    refine ⟨⟨x, hlt x hx⟩, ?_, rfl⟩
    simp [hx]
  · intro i _
    simp [i.isLt]

lemma checkChildren_mem {cuts : List (List Nat)} {k minSz np : Nat} {no3 : Bool} {rows : List Nat}
    {ms : List Nat} {chs : List Cert}
    (h : checkChildren cuts k minSz np no3 rows ms chs = true)
    {m : Nat} (hm : m ∈ ms) :
    ∃ ch ∈ chs, checkCert cuts k minSz np no3 (m :: rows) ch = true := by
  induction ms generalizing chs with
  | nil => simp at hm
  | cons x xs ih =>
    cases chs with
    | nil => simp [checkChildren] at h
    | cons c cs =>
      simp only [checkChildren, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hm with rfl | hxs
      · exact ⟨c, List.mem_cons_self, h.1⟩
      · obtain ⟨ch, hch_mem, hch_ok⟩ := ih h.2 hxs
        exact ⟨ch, List.mem_cons_of_mem _ hch_mem, hch_ok⟩

lemma cert_sound {G : Type} [AddCommGroup G] [DecidableEq G]
    {k minSz np : Nat} {no3 : Bool}
    (a : Fin k → G) (hinj : Function.Injective a) (ha0 : ∀ i, a i ≠ 0)
    (hforb : ∀ m, isForbMask k minSz np no3 m = true → maskSum a m ≠ 0)
    (hnot : ¬ Sequenceable (Finset.univ.image a))
    {cuts : List (List Nat)}
    (cutOk : ∀ rs ∈ cuts, (∀ r ∈ rs, maskSum a r = 0) → False)
    (cert : Cert) (rows : List Nat) (hrows : ∀ r ∈ rows, maskSum a r = 0)
    (hchk : checkCert cuts k minSz np no3 rows cert = true) : False := by
  match cert with
  | .cut => exact cutOk rows (by simpa [checkCert] using hchk) hrows
  | .L cs =>
    simp only [checkCert] at hchk
    exact witness_contra a hinj hforb rows cs hrows hchk
  | .N perm chs =>
    simp only [checkCert, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hp, hch⟩
    rcases perm_properties perm hp with ⟨hlen, hnd, hlt, hall⟩
    let f : Nat → G := fun x => if h : x < k then a ⟨x, h⟩ else 0
    let l : List G := perm.map f
    have hl_len : l.length = k := by simp [l, hlen]
    have hl_nd : l.Nodup := by
      refine hnd.map_on ?_
      intro x hx y hy hxy
      have hxk := hlt x hx
      have hyk := hlt y hy
      simp only [f, hxk, hyk, ↓reduceDIte] at hxy
      have := hinj hxy
      exact congrArg Fin.val this
    have hl_fin : l.toFinset = Finset.univ.image a := by
      ext g
      simp only [l, List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hxk := hlt x hx
        exact ⟨⟨x, hxk⟩, by simp [f, hxk]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, hall i.val i.isLt, by simp [f, i.isLt]⟩
    have hbad : ∃ i j, i < j ∧ j ≤ k ∧ (l.take i).sum = (l.take j).sum ∧ ¬(i = 0 ∧ j = k) := by
      by_contra hgood
      push Not at hgood
      apply hnot
      exact ⟨l, hl_nd, hl_fin, fun i j hij hj heq => by rw [hl_len]; exact hgood i j hij (by omega) heq⟩
    rcases hbad with ⟨i, j, hij, hjk, heq, hprop⟩
    have htake : (l.take j).length = j := by rw [List.length_take, Nat.min_eq_left (by omega)]
    have hsplit := List.take_append_drop i (l.take j)
    have hpre : (l.take j).take i = l.take i := by rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hij)]
    have happ : (l.take j).sum = (l.take i).sum + ((l.take j).drop i).sum := by
      have hs : (l.take i ++ (l.take j).drop i).sum = (l.take j).sum := by
        simpa [hpre] using congrArg List.sum hsplit
      simpa [List.sum_append] using hs.symm
    have hmid : ((l.take j).drop i).sum = 0 := by
      have hcancel : (l.take i).sum + ((l.take j).drop i).sum = (l.take i).sum + 0 := by
        rw [← happ, heq, add_zero]
      exact add_left_cancel hcancel
    let sub := (perm.take j).drop i
    have hsub_map : sub.map f = (l.take j).drop i := by
      simp [sub, l, List.map_drop, List.map_take]
    have hsub_nd : sub.Nodup := (hnd.take (i := j)).drop (i := i)
    have hsub_lt : ∀ x ∈ sub, x < k := fun x hx =>
      hlt x (List.mem_of_mem_take (List.mem_of_mem_drop hx))
    let m := sub.foldl (fun acc x => acc ||| (1 <<< x)) 0
    have hm_zero : maskSum a m = 0 := by
      rw [← sublist_sum_eq_maskSum a sub hsub_nd hsub_lt, hsub_map, hmid]
    have hm_mem : m ∈ properIntervals k perm := properIntervals_spec perm hlen i j hij hjk hprop
    have hm_not_forb : isForbMask k minSz np no3 m = false := by
      cases hf : isForbMask k minSz np no3 m
      · rfl
      · exact absurd hm_zero (hforb m hf)
    have hm_filt : m ∈ (properIntervals k perm).filter (fun x => !isForbMask k minSz np no3 x) := by
      rw [List.mem_filter]
      exact ⟨hm_mem, by simp [hm_not_forb]⟩
    obtain ⟨ch, hch_mem, hch_ok⟩ := checkChildren_mem hch hm_filt
    refine cert_sound a hinj ha0 hforb hnot cutOk ch (m :: rows) ?_ hch_ok
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hro
    · exact hm_zero
    · exact hrows r hro

lemma popcnt_eq_card {k : Nat} (m : Nat) :
    popcnt k m = (Finset.univ.filter (fun i : Fin k => m.testBit i.val = true)).card := by
  simp only [popcnt, List.countP_eq_length_filter]
  have h1 : ((List.range k).filter (fun i => m.testBit i)).toFinset.card =
      ((List.range k).filter (fun i => m.testBit i)).length :=
    List.toFinset_card_of_nodup (List.nodup_range.filter _)
  rw [← h1]
  refine Finset.card_bij (fun x hx => ⟨x, by
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hx; exact hx.1⟩) ?_ ?_ ?_
  · intro x hx
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hx
    simp [hx.2]
  · intro x1 _ x2 _ heq
    exact congrArg Fin.val heq
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨i.val, ?_, rfl⟩
    rw [List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨i.isLt, hi⟩

lemma maskSum_eq_sum_image {G : Type} [AddCommGroup G] [DecidableEq G] {k : Nat}
    (a : Fin k → G) (hinj : Function.Injective a) (m : Nat) :
    maskSum a m = ∑ x ∈ (Finset.univ.filter (fun i : Fin k => m.testBit i.val = true)).image a, x := by
  rw [Finset.sum_image (fun x _ y _ h => hinj h)]
  simp only [maskSum, Finset.sum_filter]

lemma inv_pair_partition {G : Type} [AddCommGroup G] [DecidableEq G]
    (P : Finset G) (hinv : ∀ x ∈ P, -x ∈ P ∧ -x ≠ x) :
    ∃ (p : Nat) (f : Fin (2 * p) → G),
      Function.Injective f ∧ Finset.univ.image f = P ∧
      ∀ (r : Fin p), f ⟨2 * r.val, by omega⟩ + f ⟨2 * r.val + 1, by omega⟩ = 0 := by
  induction hn : P.card using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases hne : P.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hnx : -x ∈ P := (hinv x hx).1
      have hne_x : -x ≠ x := (hinv x hx).2
      let P' := (P.erase x).erase (-x)
      have hinv' : ∀ y ∈ P', -y ∈ P' ∧ -y ≠ y := by
        intro y hy
        simp only [P', Finset.mem_erase] at hy ⊢
        rcases hy with ⟨hy1, hy2, hyP⟩
        have hny := hinv y hyP
        refine ⟨⟨?_, ?_, hny.1⟩, hny.2⟩
        · intro heq; exact hy2 (neg_inj.mp heq)
        · intro heq; exact hy1 (by rw [← neg_neg y, heq])
      have hcard' : P'.card < n := by
        have h1 : (P.erase x).card = P.card - 1 := Finset.card_erase_of_mem hx
        have hnx' : -x ∈ P.erase x := Finset.mem_erase.mpr ⟨hne_x, hnx⟩
        have h2 : P'.card = (P.erase x).card - 1 := Finset.card_erase_of_mem hnx'
        have hpos : 0 < P.card := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      obtain ⟨p', f', hf'_inj, hf'_img, hf'_sum⟩ := ih P'.card hcard' P' hinv' rfl
      refine ⟨p' + 1, fun i =>
        if h : i.val < 2 * p' then f' ⟨i.val, h⟩
        else if i.val = 2 * p' then x else -x, ?_, ?_, ?_⟩
      · intro i j hij
        have hmem_f' : ∀ (t : Fin (2 * p')), f' t ≠ x ∧ f' t ≠ -x := by
          intro t
          have ht : f' t ∈ P' := by rw [← hf'_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
          simp only [P', Finset.mem_erase] at ht
          exact ⟨ht.2.1, ht.1⟩
        by_cases hi : i.val < 2 * p' <;> by_cases hj : j.val < 2 * p'
        · simp only [hi, hj, ↓reduceDIte] at hij
          have hval : (⟨i.val, hi⟩ : Fin (2 * p')).val = (⟨j.val, hj⟩ : Fin (2 * p')).val := congrArg Fin.val (hf'_inj hij)
          exact Fin.ext hval
        · simp only [hi, hj, ↓reduceDIte] at hij
          split_ifs at hij
          · exact absurd hij (hmem_f' ⟨i.val, hi⟩).1
          · exact absurd hij (hmem_f' ⟨i.val, hi⟩).2
        · simp only [hi, hj, ↓reduceDIte] at hij
          split_ifs at hij
          · exact absurd hij.symm (hmem_f' ⟨j.val, hj⟩).1
          · exact absurd hij.symm (hmem_f' ⟨j.val, hj⟩).2
        · simp only [hi, hj, ↓reduceDIte] at hij
          by_cases hi0 : i.val = 2 * p' <;> by_cases hj0 : j.val = 2 * p'
          · exact Fin.ext (by omega)
          · simp only [hi0, hj0, ↓reduceIte] at hij
            exact absurd hij.symm hne_x
          · simp only [hi0, hj0, ↓reduceIte] at hij
            exact absurd hij hne_x
          · exact Fin.ext (by omega)
      · ext g
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          by_cases hi : i.val < 2 * p'
          · simp only [hi, ↓reduceDIte]
            have : f' ⟨i.val, hi⟩ ∈ P' := by rw [← hf'_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            simp only [P', Finset.mem_erase] at this
            exact this.2.2
          · simp only [hi, ↓reduceDIte]
            split_ifs
            · exact hx
            · exact hnx
        · intro hg
          by_cases hgx : g = x
          · subst hgx
            refine ⟨⟨2 * p', by omega⟩, ?_⟩
            simp
          · by_cases hgnx : g = -x
            · subst hgnx
              refine ⟨⟨2 * p' + 1, by omega⟩, ?_⟩
              simp
            · have hg' : g ∈ P' := by simp [P', hgx, hgnx, hg]
              rw [← hf'_img] at hg'
              obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hg'
              refine ⟨⟨t.val, by omega⟩, ?_⟩
              simp [t.isLt]
      · intro r
        by_cases hr : r.val < p'
        · have h1 : 2 * r.val < 2 * p' := by omega
          have h2 : 2 * r.val + 1 < 2 * p' := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact hf'_sum ⟨r.val, hr⟩
        · have hreq : r.val = p' := by omega
          simp only [hreq, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
          have hne2 : ¬(2 * p' + 1 < 2 * p') := by omega
          have hne3 : 2 * p' + 1 ≠ 2 * p' := by omega
          simp [hne2]
    · have hPe : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hPe
      refine ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp, fun r => Fin.elim0 r⟩

lemma extend_inj {G : Type} [DecidableEq G] {k m : Nat} (A B : Finset G)
    (hBA : B ⊆ A) (hA : A.card = k) (hB : B.card = m)
    (f : Fin m → G) (hf_inj : Function.Injective f) (hf_img : Finset.univ.image f = B) :
    ∃ a : Fin k → G, Function.Injective a ∧ Finset.univ.image a = A ∧
      ∀ (i : Fin m), a ⟨i.val, by
        have := Finset.card_le_card hBA; omega⟩ = f i := by
  have hmle : m ≤ k := by have := Finset.card_le_card hBA; omega
  let R := A \ B
  have hRcard : R.card = k - m := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBA, hA, hB]
  let eR : R ≃ Fin (k - m) := R.equivFinOfCardEq hRcard
  let a : Fin k → G := fun i =>
    if h : i.val < m then f ⟨i.val, h⟩
    else (eR.symm ⟨i.val - m, by omega⟩).val
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i j hij
    have hfB : ∀ t : Fin m, f t ∈ B := fun t => by
      rw [← hf_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
    have heR : ∀ t : Fin (k - m), (eR.symm t).val ∉ B := fun t =>
      (Finset.mem_sdiff.mp (eR.symm t).property).2
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · simp only [a, hi, hj, ↓reduceDIte] at hij
      have hval : (⟨i.val, hi⟩ : Fin m).val = (⟨j.val, hj⟩ : Fin m).val := congrArg Fin.val (hf_inj hij)
      exact Fin.ext hval
    · simp only [a, hi, hj, ↓reduceDIte] at hij
      exact absurd (hij ▸ hfB ⟨i.val, hi⟩) (heR ⟨j.val - m, by omega⟩)
    · simp only [a, hi, hj, ↓reduceDIte] at hij
      exact absurd (hij.symm ▸ hfB ⟨j.val, hj⟩) (heR ⟨i.val - m, by omega⟩)
    · simp only [a, hi, hj, ↓reduceDIte] at hij
      have := eR.symm.injective (Subtype.ext hij)
      have hval : i.val - m = j.val - m := congrArg Fin.val this
      exact Fin.ext (by omega)
  · ext g
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i.val < m
      · simp only [a, hi, ↓reduceDIte]
        exact hBA (hf_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · simp only [a, hi, ↓reduceDIte]
        exact (Finset.mem_sdiff.mp (eR.symm ⟨i.val - m, by omega⟩).property).1
    · intro hg
      by_cases hgB : g ∈ B
      · rw [← hf_img] at hgB
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hgB
        refine ⟨⟨t.val, by omega⟩, ?_⟩
        simp [a, t.isLt]
      · have hgR : g ∈ R := Finset.mem_sdiff.mpr ⟨hg, hgB⟩
        let t := eR ⟨g, hgR⟩
        have htlt : t.val < k - m := t.isLt
        refine ⟨⟨m + t.val, by omega⟩, ?_⟩
        have hnot : ¬(m + t.val < m) := by omega
        have hlt : m + t.val < k := by omega
        simp only [a, hnot, ↓reduceDIte]
        have hsub : (⟨m + t.val - m, by omega⟩ : Fin (k - m)) = t := Fin.ext (by simp)
        rw [hsub]
        simp [t]
  · intro i
    simp [a, i.isLt]

-- Decimal digits 0 through 8 of a node give its permutation in order
-- (units first). The next two digits give the number of interval cases.
-- For each such case, either 7 low one-bits select the next branch, or
-- there is a leaf with coefficient 1 on this interval. Its coefficients
-- on the older rows are coded 0,-1,1,-2,2,-3,3 by the number of trailing
-- one-bits followed by a zero. Decoding is untrusted: only checkCert is
-- used to infer the conclusion, even for malformed input.
inductive Tree where
  | b : Nat → List Tree → Tree
  | c : Tree

open OMA.SeqNine.Tree

def readCoeff (z : Nat) : Int × Nat :=
  if z % 2 == 0 then (0,z / 2)
  else if z % 4 == 1 then (-1,z / 4)
  else if z % 8 == 3 then (1,z / 8)
  else if z % 16 == 7 then (-2,z / 16)
  else if z % 32 == 15 then (2,z / 32)
  else if z % 64 == 31 then (-3,z / 64)
  else (3,z / 128)

def readCoeffs : Nat → Nat → List Int × Nat
  | 0, z => ([],z)
  | d+1, z =>
    let h := readCoeff z
    let tail := readCoeffs d h.2
    (h.1 :: tail.1,tail.2)

def assemble (d : Nat) : Nat → Nat → List Cert → List Cert
  | 0, _, _ => []
  | l+1, z, cs =>
    if z % 128 == 127 then
      cs.headD .cut :: assemble d l (z / 128) cs.tail
    else
      let e := readCoeffs d z
      .L (1 :: e.1) :: assemble d l e.2 cs

def readTree : Nat → Nat → Tree → Cert
  | 0, _, _ => .cut
  | _+1, _, .c => .cut
  | h+1, d, .b v cs =>
    .N ((List.range 9).map fun i => (v / 10^i) % 10)
      (assemble d (v / 1000000000 % 100) (v / 100000000000) (cs.map (readTree h (d+1))))

def decode := readTree 10

-- Depending only on the small-set hypotheses, a closed case rules out
-- exactly its list of zero rows in every counterexample.
def Closed (s p : Nat) (t : Bool) (rs : List Nat) : Prop :=
  ∀ {G : Type} [AddCommGroup G] [DecidableEq G] (a : Fin 9 → G),
    Function.Injective a → (∀ i, a i ≠ 0) →
    (∀ m, isForbMask 9 s p t m = true → maskSum a m ≠ 0) →
    ¬ Sequenceable (Finset.univ.image a) → (∀ r ∈ rs, maskSum a r = 0) → False

def ClosedList (s p : Nat) (t : Bool) (cuts : List (List Nat)) : Prop :=
  ∀ rs ∈ cuts, Closed s p t rs

lemma base {s p : Nat} {t : Bool} : ClosedList s p t [] := by
  intro rs hr; simp at hr

lemma add {s p : Nat} {t : Bool} {rs : List Nat} {cs : List (List Nat)}
    (h : Closed s p t rs) (hs : ClosedList s p t cs) : ClosedList s p t (rs :: cs) := by
  intro ys hy
  rcases List.mem_cons.mp hy with rfl|hm
  · exact h
  · exact hs _ hm

lemma close {s p : Nat} {t : Bool} {rs : List Nat} {cs : List (List Nat)} {x : Tree}
    (h : checkCert cs 9 s p t rs (decode rs.length x) = true)
    (hs : ClosedList s p t cs) : Closed s p t rs := by
  intro G _ _ a hi h0 hf hn hr
  exact cert_sound a hi h0 hf hn (fun ys hy => hs ys hy a hi h0 hf hn) _ _ hr h

def cert9_0_0T : Tree := b 780213645 []
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert9_0_0V : checkCert [] 9 9 0 false [511] (decode (List.length [511] : Nat) cert9_0_0T) = true := by decide +kernel
lemma cert9_0_0 : Closed 9 0 false [511] := close cert9_0_0V base

def cert8_0_0T : Tree := b 502780213645 []
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert8_0_0V : checkCert [] 9 8 0 false [255] (decode (List.length [255] : Nat) cert8_0_0T) = true := by decide +kernel
lemma cert8_0_0 : Closed 8 0 false [255] := close cert8_0_0V base

def cert7_0_0T : Tree := b 1634105806145273 [b 884205812640375 []]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert7_0_0V : checkCert [] 9 7 0 false [127] (decode (List.length [127] : Nat) cert7_0_0T) = true := by decide +kernel
lemma cert7_0_0 : Closed 7 0 false [127] := close cert7_0_0V base

def cert6_0_0T : Tree := b 858958540509836542017 [b 1415155418609870146532 [b 179704598556909482671053 []],b 1415155418609763280514 [b 5612098384409780213645 []],b 214031799409782634150 [b 5750657255291609861073245 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert6_0_0V : checkCert [] 9 6 0 false [63] (decode (List.length [63] : Nat) cert6_0_0T) = true := by decide +kernel
lemma cert6_0_0 : Closed 6 0 false [63] := close cert6_0_0V base

def cert5_0_0T : Tree := b 28823037614611967714862503417 [b 186465422267493814750834126 [b 12241393480653158915614658413072 [],b 19508037409472730714825034167 []],b 741949156495477014865240731 [b 1921568825521370714780452316 [],b 12049959740860141640414865204173 []],b 12086866531581337014476850231 [b 11719555773271646261214706582314 [],b 761292354500225077214745680312 []],b 28053254174427414865037241 [b 7460915278320134814765234081 [],b 15621950956332872824711714253087461 []],b 372930788886357014876052341 [b 508538759494150814576203841 [],b 119360378387059982514843206517 []],b 3506656736987414765084231 [b 1539571987724373417814674310825 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert5_0_0V : checkCert [] 9 5 0 false [31] (decode (List.length [31] : Nat) cert5_0_0T) = true := by decide +kernel
lemma cert5_0_0 : Closed 5 0 false [31] := close cert5_0_0V base

def cert4_0_0_1T : Tree := b 7922544242581462996910226490620254860731 [b 54749488191687841243030989322755620654817203 [b 46882497910579300584152064530149653469620248576130 [],b 366237991943198665411234980140849984220854130627 []],b 1657503210090783158219013426372520376814052 [b 49040689332166469764401002909164038114961320850261473 [],b 1741631930245552609521027908626456816820716483052 []],b 172401042730024680217392200120671328054 [],b 983706984912083514955822097320710432856 [b 23457436039093381892315473334266278520765208431 [],b 67565975358894026920356220398263557320732086451 []],b 317737943455250578268346178620152834760 []]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert4_0_0_1V : checkCert [] 9 4 0 false [479, 15] (decode (List.length [479, 15] : Nat) cert4_0_0_1T) = true := by decide +kernel
lemma cert4_0_0_1 : Closed 4 0 false [479, 15] := close cert4_0_0_1V base

def cert4_0_0_2T : Tree := b 52873897128124269127797020548702361 [b 25529602126658528956817517220648732051 [],b 2063268570657531045456276320876203415 [b 113559343089639511520580083830185109147820875104236 []],b 221723452056063112168431276957220654802173 [b 2960911604764427543831941588885291861720275340861 []],b 2857579007971181965934141650572720875104236 [b 179980821587339540757778466824272341820614238075 [],b 191565212328922624879007832710488012023720815704263 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert4_0_0_2V : checkCert [] 9 4 0 false [157, 15] (decode (List.length [157, 15] : Nat) cert4_0_0_2T) = true := by decide +kernel
lemma cert4_0_0_2 : Closed 4 0 false [157, 15] := close cert4_0_0_2V base

def cert4_0_0_3T : Tree := b 52873897128124276967321020687042315 [b 6683740282526276784837848782820687352014 [b 189438185451537162531235259708054818904320641358720 []],b 1631609217568598132380576420648720531 [b 530165185935833484211164778443818420547260381 []],b 131253688768076319100786142407720731082465 [b 432364539563705075298124878557126125620578623041 []],b 1006868287864696347014326768541220564701283 [b 912665087959837964989849682590437562018620527301864 [],b 39170550410432821850048365771517351220543672801 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert4_0_0_3V : checkCert [] 9 4 0 false [397, 15] (decode (List.length [397, 15] : Nat) cert4_0_0_3T) = true := by decide +kernel
lemma cert4_0_0_3 : Closed 4 0 false [397, 15] := close cert4_0_0_3V base

def cert4_0_0_4T : Tree := b 30121952306697013816831420678253014 [b 597952958404959015258637237220687352014 [b 4194530189152568890197194582512875420623817540 [],b 183190032047467753231471591728380877315620641358720 []],b 189847289590361178817529035496420367842501 [b 13302223751032665467986598482473412410420768410253 [],b 109824425790304449858930298345121819041258420570846312 []],b 6649767432707296477552116734820657183240 [b 837864489281327813714245948913667488820648532710 [],b 6702915914250622509714026348205126663220648532710 []],b 4126440849282732165382958120786230514 [b 50108399879834088716415899874944820475823601 []],b 2050951221483595582547546184420678352014 [b 138551902601988432242017389126224273090520832657104 [],b 398074978824374958859070094082336820475823601 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert4_0_0_4V : checkCert [] 9 4 0 false [396, 15] (decode (List.length [396, 15] : Nat) cert4_0_0_4T) = true := by decide +kernel
lemma cert4_0_0_4 : Closed 4 0 false [396, 15] := close cert4_0_0_4V base

def cert4_0_0T : Tree := b 3961287230674073867879920435120873204165 [b 3777695542774445672345020845361207 [b 2314531315261551042497459412520854130627 [],b 50773121898794303845265066020875364102 [b 179564843968658819354978898532202420864051237 []],b 19955378823112057108621515420830421567 [b 4584386398935973206008683031857076020785423160 []]],b 45250390415256478207103920831240567 [b 1579426894766834255038163620486501723 [],b 12635297098993735856515554020865402173 [b 3379890265300516621934675724247969920847205163 []],b 7708924355241143356529938020854260137 [b 181218834134845938122281622654365020731602584 []],b 48597937177798176102013777120872431056 [b 8380953356628253564664941859239633320823150476 []]],b 481375817411740929682943420845260317 [b 209263271212172117803677845198820854601723 [],b 44136323834672014052407810020845160327 [b 270929816550280288733619843452779420813046257 []],b 817276075461040286789118434020765408213 [b 314903615696040988591858793009156020764508213 []],b 67369406174514464999094031420731280456 []],b 556866816826369515701089075120325076481 [b 204358347362446165981295630820574361802 [],b 837051790097018388857079911627620543761802 [b 77958899884560014930810209876285994920746312805 [],b 138083066177968398077603755774094720674310825 []],b 5614498405382726968017748860220781026354 [],b 4029569370621670822539247965201320356274081 [b 456741494983358461843412554108834203633495220543768012 [],b 445869906066505505097583890165923870071220543768012 []],b 126472012883222291359795620714020287540631 [b 1729143620381429477577583842985798055220764805132 [],b 753058971617069499210837209748239667234520561374820 []]],b 30121952306697013816831420764081235 [b 597952958404994495670539163620864051237 [b 6568459951639303849728477182562849117620465832710 [],b 6862096262353275085978025459926600857194420765813420 []],b 153205848416020959349149074430820645083271 [b 109824425833685949115010040097263464140906420526487310 [],b 3328847823607313096002322695759063556020518462073 []],b 28385771648697417144218530985627620257863401 [b 73815398578095997703656632759903325417020465038172 [],b 1662786061194530125781370078352966186420475823601 []],b 4126440964574882626067655720647102835 [b 523416795348534268273186521103420647012835 []],b 15730605353243348077408800840420564701283 [b 210620918867893998437037790595863661220527301864 [],b 188249964851451411884812119919000352629024820543672801 []]],b 52873897128124269127797020568410273 [b 25529602126658528956817517220768410253 [],b 2063268570657531045456276320847012635 [b 311035518606508974094942439972048820864051237 []],b 886961480599882520952185115549220675801432 [b 23945657315969132015295052898622227585120762501843 []],b 1428789420990936796752874651882020758163024 [b 748017304391018956858874806449776696420831702465 [],b 14600675716599711942337063110963980552944820864051237 []]],c,c,b 50664270659932979495438620578402631 [b 24577350818118376514763270820867423051 [],b 51081145141338839063423458020574820631 [b 6263052046706068900759787301300020764803251 []],b 51081138223809370044402350820547820631 [],b 1207525834477165261101902520813042756 [b 268007776704554819736093147136823220674508132 []]],c,c]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert4_0_0V : checkCert [[479, 15], [157, 15], [397, 15], [396, 15]] 9 4 0 false [15] (decode (List.length [15] : Nat) cert4_0_0T) = true := by decide +kernel
lemma cert4_0_0 : Closed 4 0 false [15] := close cert4_0_0V (add cert4_0_0_1 (add cert4_0_0_2 (add cert4_0_0_3 (add cert4_0_0_4 base))))

def cert3_0_free_1T : Tree := b 492271405762644745135526707120758013264 [b 51079256193334389127961868720854321607 [b 55663348385801276370387329456774569720785423160 []],b 775887764184214791980902438320864315207 [b 59180465749037185292872773258061322330344175520265341780 [],b 27870075439582465032243035548505761120857312604 [],b 328801769091354482515077694804874897245920801547362 [],b 86024687208470685855260903317288220444177312120502873461 []],b 45246297775455949603204237544120507384162 [b 5410003561365191577235119301251023532344285020725431680 []],b 7886449070162682477481047299620486732150 [b 1279938005096502514249513519247463671520760231854 [],b 2241286744843287268017062855447573120476218350 []],b 11293134116741059335064615972975320174823560 [b 9433479582735010991002175695518661020847205163 []],b 63091662452325518880588228637920768431052 [b 381245617089367161093893808534510439888220785423160 [],b 540269050887339723300162142329505435820836142075 [],b 3512611312980698863248527225572585172920325874061 []],b 7886457806540689860073528224420365481072 [b 69440028426544115868650681535614231195820806145273 [],b 4681463525569867771089401241830518450832120502873461 [],b 54811795876263117373633340128063747320718305642 []],b 2067391556821698588131888252593159320563841270 [b 7112588118764997294838431684597505254620746312805 [],b 1440027086156967113921794780403191233920465187032 [],b 10003517305991737564031143021217135054720561834270 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_free_1V : checkCert [] 9 3 0 true [447, 7] (decode (List.length [447, 7] : Nat) cert3_0_free_1T) = true := by decide +kernel
lemma cert3_0_free_1 : Closed 3 0 true [447, 7] := close cert3_0_free_1V base

def cert3_0_free_2T : Tree := b 866277130029768193602651174320638407251 [b 2020857099383832710896233562397020625741830 [b 870882890180806186720792573577848634920847513206 []],b 252605791503676435407139114473820625780431 [b 110966466756960950708198040005967247270820685372401 []],b 403383169831550908622760409520854703216 [b 3379852772536581768559257847871104120854723106 []],b 15765425391385415406068803599420645028173 [b 1077130765622168371738594402375028520745081236 [],b 54425954249413245415130246712158376620854703216 []],b 101100325516351914666678903720814720635 [],b 837051785667839039684906125386920758430261 [b 435482858139349552484954765512016738620754380162 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_free_2V : checkCert [] 9 3 0 true [415, 7] (decode (List.length [415, 7] : Nat) cert3_0_free_2T) = true := by decide +kernel
lemma cert3_0_free_2 : Closed 3 0 true [415, 7] := close cert3_0_free_2V base

def cert3_0_free_3T : Tree := b 495175847385022537412019123120451602783 [b 2067391556821698588131888252593159320354860172 [b 1279695515421995125221099835342100958920437268051 [],b 365503617272714361729452821146037020458362710 [],b 83957992176734196156681198281057775418273720376814052 []],b 7886457806540689860073528224420357482061 [b 10486234812923775897558795835775561373135020752184630 [],b 3430563532104722681367496988629720421512920874612350 [],b 1279695515309784792982584583291373652920608743152 []],b 11570072670760047704203357273115320143782650 [b 8375415443283070729669643659522220850261473 []],b 985807225817586232361235770020457362081 [b 5956962732393855008334404667459064733020874132056 [],b 1519376221970145452345622002217543935835520265341780 [],b 107205110378272542434492329372049456904120768312450 []],b 25441546331030319623036444754138720154627380 [b 1470768856943016756447518502416460625820328416750 []],b 63091592561463161121961162042020745360182 [b 1775389648662566621153467663227003322920786410523 [],b 573856365271709124792894412856400507520357016482 []],b 3105729603745528137930985535920754618023 [b 46141447858589511960746043403681429150920273146580 [],b 7134740840028789858154261935152385287520376814052 [],b 10251818599808751098413334485791635482720213864570 [],b 1531545432011224258090645747458928781009120854760312 []],b 204317024773337556553070246320786410523 [b 212587060477290943675988758656640120843615027 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_free_3V : checkCert [] 9 3 0 true [479, 7] (decode (List.length [479, 7] : Nat) cert3_0_free_3T) = true := by decide +kernel
lemma cert3_0_free_3 : Closed 3 0 true [479, 7] := close cert3_0_free_3V base

def cert3_0_free_4T : Tree := b 216569282492073019891994867120468703152 [b 32333713595109133778586449544312220415362780 [b 53215957027002726786776198980415744436020574361802 []],b 505211583007352870782243243128220415380762 [b 1314501305893627333041895185685581117370920750386124 []],b 1614726841085409341678348761520857306124 [b 3482166817304127684874483794873903540020573642810 []],b 51762399503554774031516279372720632710584 [b 2144643677005266188368072924595331320761280435 [],b 433073314478178790238419026938503595320623817540 []],b 89299340849615634976430942723420745081236 [],b 2790623699542335429517381240220564082713 [b 5603651976013981509002378174127774820524081673 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_free_4V : checkCert [] 9 3 0 true [463, 7] (decode (List.length [463, 7] : Nat) cert3_0_free_4T) = true := by decide +kernel
lemma cert3_0_free_4 : Closed 3 0 true [463, 7] := close cert3_0_free_4V base

def cert3_0_free_5T : Tree := b 3383575572623744481356428720638715024 [b 252054388226172462127715374217020624108573 [b 91558108201899267098244747521568220617280543 []],b 7885505777519204228831334427620368470152 [b 3565625882488830425825995791649407737916220586742031 [],b 47161166666176569346629209165713245264120158234670 [],b 13517697288549190606957920053646783803320507384162 []],b 63084046220153746420641360337320547680132 [b 1692258603292642648708478332149778020526107483 [],b 754517235017332729470044378581186616809720813276540 [],b 592508944031239714819087999422490720640578132 []],b 63022093097894444262812054537020625017384 [b 27866869209818565817071508036914887535420648750132 []],b 1145380767079347692538643521006120802715364 [b 5156941592466774159111653866723509415885981964119520758013264 []],b 252088372782993083219967190844220523016874 [b 108852682201968631708176991120739746620576801324 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_free_5V : checkCert [] 9 3 0 true [387, 7] (decode (List.length [387, 7] : Nat) cert3_0_free_5T) = true := by decide +kernel
lemma cert3_0_free_5 : Closed 3 0 true [387, 7] := close cert3_0_free_5V base

def cert3_0_free_6T : Tree := b 1923489965938414921062788520521607384 [b 1401103762958101997268766018620621408735 [b 83321403894040587960246087698944750339413820578306214 []],b 689329101189060032952771140520418735062 [b 3464658005888560596894850067406784777020583716024 []],b 778378765474668913246500518320583716024 [b 854214244366082820482579341654850254549420562370841 []],b 1056390623123919953902217620320657013284 [b 107205144906316139477537495266636313426120653781420 []],b 4969803157466911657034388802620620517834 [b 639164604420238023423004685771269515726720520617834 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_free_6V : checkCert [] 9 3 0 true [395, 7] (decode (List.length [395, 7] : Nat) cert3_0_free_6T) = true := by decide +kernel
lemma cert3_0_free_6 : Closed 3 0 true [395, 7] := close cert3_0_free_6V base

def cert3_0_free_7T : Tree := b 1971715348118531575832864321820483760512 [b 96974980269824272508312524720572301864 [b 837348325994373695261249347481819981620574361802 [],b 19205251625792142273580825601938779805148220873065241 []],b 7876699572958795450219738797920420517683 [b 82251390356143692388660175392542518205220482157603 [],b 863760186614886899904335108441631336314020526487310 [],b 3502906718270226725242933014022121498420745360182 []],b 2678349197584191676023753839320821306754 [b 10028988139035668750088950616451102620820316754 []],b 8258978364485962608037959520562701384 [b 293398343588807811026834029631534150520645708312 []],b 43583934311674459015977190320826103754 [b 367748545926467636164911994715342780120608375142 [],b 2443433736421423273277691895063156520820631754 []],b 549909747491664024244048564287920764508213 [b 146253182784658048908256966799852103440120765084231 []],b 125947617248219819105151997198520586107234 [b 104291050974567123294059613338349771629020615820473 [],b 6005081244049337572725927146418196496220520418763 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_free_7V : checkCert [] 9 3 0 true [459, 7] (decode (List.length [459, 7] : Nat) cert3_0_free_7T) = true := by decide +kernel
lemma cert3_0_free_7 : Closed 3 0 true [459, 7] := close cert3_0_free_7V base

def cert3_0_free_8T : Tree := b 3383575572623744481356428720847315026 [b 402217843990565189753170438620853620714 [b 293383094285075902962189943351971873320760152384 []],b 63084046220153746420641360337320583671042 [b 29209607229348498929495100410173333459891285820378651240 [],b 1316015179849021959928634218604809371789920178652340 [],b 1185072217095309647464250149582465120581360742 []],b 7885505777519218301600223249320467831052 [b 3565625882488550801283902714962639670690620756381240 [],b 6738774141940601431224946752409285638820768423501 [],b 55442346810498854806519008135142718083320152834760 []],b 572687054075191482929376485370920807123546 [b 221543210822863796950891139234618766976420854321607 []],b 3385157499742778319432835047661020648517203 [b 48297892892378795274741008139179216221220654817203 []],b 403426369388973134855684979120674310825 [b 27866869209818565817071437668163470677820563780142 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_free_8V : checkCert [] 9 3 0 true [139, 7] (decode (List.length [139, 7] : Nat) cert3_0_free_8T) = true := by decide +kernel
lemma cert3_0_free_8 : Closed 3 0 true [139, 7] := close cert3_0_free_8V base

def cert3_0_free_9T : Tree := b 1923489965938414921062788520821506734 [b 1617318028681790284936817105320863704125 [b 656528071204749013342606194152532561385720863507214 []],b 689329101189060060440561834920813674052 [b 443439059675525087486039397506710626031420837615024 []],b 194594859631446540990864652720536718024 [b 813400236541253401597034282727040120837615024 []],b 2969775526540024065699204737720872301645 [b 58179035595738347652549477717077778918658220528603741 []],b 9942809611272081968323813903420820513674 [b 318492352992770588000641594407743094520478615203 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_free_9V : checkCert [] 9 3 0 true [203, 7] (decode (List.length [203, 7] : Nat) cert3_0_free_9T) = true := by decide +kernel
lemma cert3_0_free_9 : Closed 3 0 true [203, 7] := close cert3_0_free_9V base

def cert3_0_free_10T : Tree := b 123108581876197905293184204720521307864 [b 986744653755547837777715421020584716032 [b 569668300616987122931017752912847554520726013845 [],b 37977929154739560956716655897799210020812640375 []],b 2112735939562874880531356932520356708142 [b 4187334241865975430788934199100220357608142 [],b 4589022994125706340153710571109052220536780142 []],b 33074240118522155659636020833901828220358741260 [b 2334993711863634785126805107000072706620643708152 [],b 740113917926486182768130785594704296420458370162 [],b 13842158438271525600953981797970983115272120674813520 []],b 4134280014815269397019217761434446820348651270 [b 4669987423727269570253610214085116009020357608142 [],b 92103975940665748403656297291607798520827053641 [],b 1168052061888856851450060163953996936120675081243 []],b 809375405070103149155507140320418735062 [b 3327646241864946214185321540095314082220583716024 []],b 51488971959086669608179640838620458327061 [b 33498666182685581569226008822901720783605214 [],b 16975141564269066821858164881347484920678013245 []],b 46317990864657385131324724920876023145 [b 261898661089036442306447645323125720760231854 [],b 203685677181679327151014206585969315420865703214 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_free_10V : checkCert [] 9 3 0 true [201, 7] (decode (List.length [201, 7] : Nat) cert3_0_free_10T) = true := by decide +kernel
lemma cert3_0_free_10 : Closed 3 0 true [201, 7] := close cert3_0_free_10V base

def cert3_0_freeT : Tree := b 129807421463370539392177489625087920637018245 [b 61690437698410508599051878320654208173 [b 370543925548141336104444343320645872310 [b 67014388852558407989627784218884949720438571620 []],b 1966272820705649908779615977820670182534 [b 2833206393520881123920139778170219379133820620418735 [],b 34314423833399799853987487390638218020605178342 [],b 7313562704882361925591735357097592573191520547618032 []],b 12872242697220362706446903405020673408251 [b 3253584720172077237530343718912963620710328564 [],b 1542788501530726638453358024729998715315420764508213 []],b 2067140007407634728727238961015402620467831052 [b 116117105565904940905162118823874640334820756381240 [],b 11770453398385723719699655288947535420768423501 [],b 8445748562044448377353366209499305720152834760 []],b 33035818806698594547145726620761802543 [b 3431039824502627107551326270942014345250520648750132 [],b 552730301399197106580022991383762396120524081673 []],b 2067140007407634728727238961015402620536871042 [b 3715751150603311994652550964287185263428520576801324 [],b 321251470782956541646950381877095655520631854720 [],b 172844468244875723171653781937562219437920530816742 []],b 809375405070103121667716445920706453281 [b 6499309066080137837006757228662178220764508213 []]],b 1923489965938414921062788520701328456 [b 1617318028681789244139721783720758426103 [b 79463981863561305163517985664023586620785423160 []],b 689329101189060032952771140520615487230 [b 6296769070988070118517670095232473046358888620702364851 []],b 388936535311968214597085657520754813206 [b 459126734158323833963315298760123892881239520526437081 []],b 2969775526540024065699204737720740512863 [b 23533149522317359542628756876213150443720654817203 []],b 12949388423531017197749457030520648517203 [b 317993121220596516820416053271757085020654817203 []]],b 216569282492073019891994867120654807132 [b 16166856797554566889309242265065820613742580 [b 586764738296254738777951193895545274920582170643 []],b 252605791503676435407139114473820603781452 [b 1283604872434192455391491487324213790820620418735 []],b 3938470710422862089451240354620620418735 [b 222928883270218485492593503944112033033020547260381 []],b 1970678039767773999897434946620643017285 [b 6885639952793728829135942805678694257324272420326471580 [],b 1250488341060967090504595320937123162720605347812 []],b 11162417351491357939553908381020836051247 [],b 837051785667839039874994858058920735840162 [b 40010745543545612725787827609456261220716204583 []]],c,b 3383575572623744481356428720634827105 [b 209282084705002992268698141555120648512703 [b 400863845055326515652333437407257820637420815 []],b 63084046220153746420641360337320564782130 [b 72495385562543931950962287006039548546620816204753 [],b 70684329008097026690974637358898703420410826753 [],b 71207773380558591340512426655328489020762145830 []],b 63084046220153746420641359684520358741260 [b 112260107759742825644355103338981206451620643708152 [],b 47372527138607004916288826253566333807420458370162 [],b 105607010067107293514926683369101832120674813520 []],b 717365117030009529225616741986620603217845 [b 6931533013188162110322536054442826351320637420815 []],b 1692578749871389159716417523821020567328014 [b 621349736326254877679564688456079698673120801324765 []],b 13269406105867199900682932198668720738620415 [b 210168100300477775119661742190930172527420856410327 []]],c,c,c,c,c,c,c,c,c]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_freeV : checkCert [[447, 7], [415, 7], [479, 7], [463, 7], [387, 7], [395, 7], [459, 7], [139, 7], [203, 7], [201, 7]] 9 3 0 true [7] (decode (List.length [7] : Nat) cert3_0_freeT) = true := by decide +kernel
lemma cert3_0_free : Closed 3 0 true [7] := close cert3_0_freeV (add cert3_0_free_1 (add cert3_0_free_2 (add cert3_0_free_3 (add cert3_0_free_4 (add cert3_0_free_5 (add cert3_0_free_6 (add cert3_0_free_7 (add cert3_0_free_8 (add cert3_0_free_9 (add cert3_0_free_10 base))))))))))

def cert3_0_56_1T : Tree := b 4355431407818107266866950708670614556465827806152347 [b 121567594062500191409204877744191844714715269918986427872634150 [b 43315114887279050813981726104130434592760261718422552561497173289704027357482061 []],b 8376636938728791336837072632524252518331525033012548327874621503 [b 166569331246879112066313396157831864278555625502368367781676988927721305684 [],b 149775574073297081821963250427196689305512477126974924085836798700763009627376814052 []],b 9288102948876992842612622815543555923357545333152427728051436 [b 24115075927626239510208599015089533496006168359130740300638376027136875420 []],b 493143105857579189703903784024472233361180346234427761853042 [b 40910299902501172937803998923110431985606006903295392669397727721305684 []],b 107551475598809333782011448962128114673547008969172327784601523 [b 475908391235431849369174532170094183836115550856391833163859825716827486715320 [],b 34470339572074528001135903797330900104644577822081668243470209627376814052 []],b 18135383114702461139533086399435101032061374740027731685042 [b 20042776433598096898479373369151470568122742496283172206427574361802 [],b 5381026237585324162075175003050622841804405394386329692185727840521637 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_56_1V : checkCert [] 9 3 0 false [106, 56, 7] (decode (List.length [106, 56, 7] : Nat) cert3_0_56_1T) = true := by decide +kernel
lemma cert3_0_56_1 : Closed 3 0 false [106, 56, 7] := close cert3_0_56_1V base

def cert3_0_56_2T : Tree := b 87022185604000781839759287917824307223345727802415637 [b 1197213711109978943459041513298692896015492707701725027804253716 [b 4074568693292454069567598753273804448258456284676045365556276827782634150 [],b 2563277827900948670854117129650216758213197719381274434624427824053716 []],b 1315389640235681012479436843045946744937519702619354027617025483 [b 532322208392500616124224403483197909080910231228765348714927764132085 [],b 4103946955979355780098371885531540962589957088720001964517503744836427576813042 []],b 1169153993100022285661876921999021326921684210070627824015637 [b 130092697859830565366869751207580313432704552094233571515131601127857230146 [b 1426688141948767533023904733452031263440487127312568578899593847253675240027702815364 []],b 267322020951223364705380802730590988440416655095827310418574062727875601432 [b 958794917874383323013838481230505982831523415176428347102104736175370908523427421536780 []],b 16562005382358995831433294435288488001848056031938439915162427706215483 [b 1162357984108032086310285781707717309091439109523624851060872462494342626640341127528734610 [],b 128680940123149319825268479342173020132002249545273887200833063679204515238302801127528734610 []],b 243605796498245310460615506814644782722820725026943336146650727748230156 [b 602653786429923939932715562382441521347089201595289963181698642551653020827782634150 []],b 39931289290884710680698427888480593318230327137427220884827836425107 [b 3068774390464196651525444843439032665100102214642166328143454737173010103817855112827623817540 []]],b 9090411513992431590413408398642575227867316631227846513207 [b 344869084614912868911977335689636848702790594287427614631109160027854623107 [],b 21765119858806554179851550638764534956176105452022669826618427831062547 [],b 2634063069260054226880333794733777212278647310388670236756027716204583 []],b 340228093033163812527157914403273095089963415227836415027 [b 86169429248098672030413322107708458736719180502678740027227638542071 []],b 350034946968288368314832154321112998216604281268027638542071 [b 664987129414443493007601907782977252518972050790342088571461465005504827468271053 [],b 62046689049562029952432502629206168239368753102018795359694427782634150 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_56_2V : checkCert [] 9 3 0 false [74, 56, 7] (decode (List.length [74, 56, 7] : Nat) cert3_0_56_2T) = true := by decide +kernel
lemma cert3_0_56_2 : Closed 3 0 false [74, 56, 7] := close cert3_0_56_2V base

def cert3_0_56_3T : Tree := b 814834490402351064447730808515140675174327853241607 [b 145087252425635097898190552044430292325463789844027831674052 [b 2606005985587751194238936010134457823729421576565760115427836124057 [],b 2668391450046926612608719879108289352047253465130326473229027836124057 []],b 598605279321367835044443402248540605772658600410346927832410657 [b 133787725382752135720772420364269968564523611683843033758292448527631052784 [],b 17535574924041882779250893300817830302473927118261851977595910607131227816735024 []],b 246571552928789594851951891913576129208039183431227861743052 [b 13642521793322598337025484970692935214354206803024403943227874612350 []],b 297765023805279866431326322049591427625861524554577727805241763 [b 63301643687181572301771464912157274813831428069573921114874112827784601523 []],b 15977399371524652214105136475274989309089035885627875423160 [b 29969800370769788939864926973642190635630745858017958034699834833327386521740 [],b 8514558433554901331229969594163637874302285653300754574830427863154702 []],b 121567594062500191409204877744191844714715269918986427782635140 [b 112023758324863176684368487325500850878189672016004039040232027785423160 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_56_3V : checkCert [] 9 3 0 false [90, 56, 7] (decode (List.length [90, 56, 7] : Nat) cert3_0_56_3T) = true := by decide +kernel
lemma cert3_0_56_3 : Closed 3 0 false [90, 56, 7] := close cert3_0_56_3V base

def cert3_0_56_4T : Tree := b 34026713641418637224934457344423012790627706214385 [b 1015789349247616458962731355779937388882152132919843627672041835 [b 219626070188210946245733868482515652749130897664038170356027726013845 [],b 2661492020228774293372565945493254514137402183422388180317386464427720451836 []],b 438189732296556376259287884837094020864517745194027783610425 [b 129997907933271534250302602380735296566969214358106110619227782634150 []],b 56386357619793930232111723833698016950773607143227756431280 [b 371998668254530907835987959254418980910088168158641950690539788751327581340672 []],b 163667193436550033025507599326898924612184081727831402657 [b 1347565577347502990008951971782649291258763148839261726732927841302756 []],b 36832202227806135936563374553506733285345920827573461082 [b 1738997558137139874373287960352676719828797217991560902669677027836124057 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_56_4V : checkCert [] 9 3 0 false [346, 56, 7] (decode (List.length [346, 56, 7] : Nat) cert3_0_56_4T) = true := by decide +kernel
lemma cert3_0_56_4 : Closed 3 0 false [346, 56, 7] := close cert3_0_56_4V base

def cert3_0_56_5T : Tree := b 8710813152607445922629308258062810357878827760834152 [b 14514659500955184140507220456033149042898895732027780634251 [b 335569637852479627990213741101392778412627474159569050121503564927520418763 []],b 291195556534107855148012030373303869515384771669127780634251 [b 2155864992100734440107214651971059550707842420232713114133721955245627875620413 [],b 437442857087266248573257568268338930006427727970116439878722100454627451702863 []],b 148581019160520530278906894690676557748373586167227645830721 [b 40497270782831493576793563833048211053711177274612731715099227458370162 []],b 13252426139688446267837699789531188376971396730272427517082634 [b 812484702332946540249347531088284316050708614036229950275415353504127486107253 []],b 21536407275372143426910867121563134452790746427780634251 []]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_56_5V : checkCert [] 9 3 0 false [344, 56, 7] (decode (List.length [344, 56, 7] : Nat) cert3_0_56_5T) = true := by decide +kernel
lemma cert3_0_56_5 : Closed 3 0 false [344, 56, 7] := close cert3_0_56_5V base

def cert3_0_56_6T : Tree := b 1359570291074949749731593411755304146152127702314856 [b 75488943818487130300096276000309879177752747321907127853142607 [b 873929603659476748660747160811145962176003856870764302068027705218436 []],b 150977887637371827200576780250783095908455165969356727835140627 [b 640909591428964695484024219612172909345306029138132808840027854623107 []],b 580506274194497535341878038832471891340323525974627723140865 [b 336076913793962392412511928589209098973821491423074442768327736821450 []],b 253947400590460159407805694895403521191631738189446827708124563 [b 182573886234875104302210735493406799023632108236162367992618683023427856410327 []],b 5096349735282860267784869457630153130957546027618023475 []]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_56_6V : checkCert [] 9 3 0 false [336, 56, 7] (decode (List.length [336, 56, 7] : Nat) cert3_0_56_6T) = true := by decide +kernel
lemma cert3_0_56_6 : Closed 3 0 false [336, 56, 7] := close cert3_0_56_6V base

def cert3_0_56T : Tree := b 544426864048568957338006371539115354828227846315207 [b 276772901222347959513727708256667758179123127827540316 [b 299303212790107673375395606841879896002613383442300927804253716 [b 2303024189019660366118755968387568933333524419126491356819192892878427782634150 [],b 640704286573163814228841727428628221261672438857380419469027824053716 []],b 238494914850607818609548705214779594400157237476013227875602314 [b 45369872268666802265341332985696758438809442050102945302405882452392027374582610 []],b 9308581592620293235210624693540980245922266232429627836405127 [b 5813799794688734513601115713396927907514972705582042108776785582427782365401 []],b 2629008796514624693242795220314331049392693663407327812405736 [b 65255985584613264077112414062255985635932220516058457212630254727864710523 [],b 3943231605507827786959539309995782412324347113272867246304827842710536 []],b 931620357951088431720324832993981938531540368045227675820413 [b 12612904871227729876960016108413737918998778429260140993242105472827841620537 []],b 2382111426185962717883979851124119060700613513658579327631425870 [b 46976843595425628217107600005949467273057831860079652473491327824053716 []]],b 278747612101333510047719866817207209271946927804235617 [b 598606425589029599926291660940894412544226106125276927804235716 [b 44047543096493485113581318286203530780396377911654411709794362415963827421506783 [],b 12899200431363705865577639191341459252896718230193564521200620956381127568740231 []],b 1444153899492933428738609514332199266385643880863458627824053716 [],b 82155287592431828454082190074686511795016412237133627645732081 [b 60057860376489643233602872566692507976816966050780923726487869328027227783605214 []],b 10583959137037664186757566094027682884607494491877610846927415236780 [b 589399880587000718310849961372277797922663233517944127957786210601121627680753214 []],b 4745781603509561810079821872652388208586905314627824053716 [b 2550695624078416752189190486435937642698853066841558421019227458370162 []]],b 17314532764680753336724378971576233761790627816230547 [b 9295522729215521990118304237260401724025075728797227816250347 [b 214873090009300985989775517908121080711901585305049644826746427781065234 []],b 2628960229039441863980376716902001834733327399340439227853627104 [b 176738753228309763221731773090985946606394789872790230214361210503727853672140 [b 431387453742473057079734647806634605205465017563764124722550972906344682523227827051436 []],b 42032744072125767400312716378414380245887649906053283076689962727745081236 []],b 152591227389663798536411347587101887362931363366327843052617 [b 2739589606574032594939907410225221149568308100865335954800661721727854130726 [],b 325487423173844805157001467528512473607092891843535293923898427812650347 []],b 74416128913277132082526364832678368013580152206712127715230684 [b 5810851433848698252719175866204941820315901870642805562876435337827758104236 []],b 4643443906682192467608084575322792097226560515830527732514680 [b 66916422671352664897570825405805987354157881220851414456026427708213645 []]],b 278745485369059701077738280214811675382922927740521836 [b 180101132949696558866859186678753638513675090821119927836125047 [b 44256273535650872636549439538146408667924363355966326193363327836124057 [],b 36793017764557877294060501664062480652445885224100024390270617703645427478613250 []],b 31890758267263082349619565524608043461782582333879727836124057 [],b 306990761071416081010271473012991064984159635076006827801624573 [b 650975302663767505581751931768457981765529032224090047412909627801625473 []],b 536284155412637644085402987853780989186560414953578720525627476825130 [b 147340687704879642765165935797863989075985285941995799067079642659796027874612350 []],b 333553657844796544114758324207746910516875219477827730412856 [b 4379655065435035934379894129821898703509084051770935203532832227836124057 []]],c,b 3259337929682438232876501692613488952187627745831062 [b 9286891880820131621083631994728311363087731485085627758413206 [b 7719642226560364600588379741013177275665493508429692617288027673851402 []],b 2381892099748812714412452150454539305489139615421660227742513680 [b 5322236108310387214184529943442720048061840471750800962295957672027546781320 []],b 145209634331429700887584670980509407847193284751427750314862 [b 721436798382540860343167331920365277753490694941412642030160146137760127325416780 []],b 992833789140943033111523077508280935640565763565627738451260 [b 16112208102927157831880037640984719932283940611938342912942427748531260 []],b 958725261877948412065341780908572753846202975501627671845230 []],c,c,c,c,c]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_56V : checkCert [[106, 56, 7], [74, 56, 7], [90, 56, 7], [346, 56, 7], [344, 56, 7], [336, 56, 7]] 9 3 0 false [56, 7] (decode (List.length [56, 7] : Nat) cert3_0_56T) = true := by decide +kernel
lemma cert3_0_56 : Closed 3 0 false [56, 7] := close cert3_0_56V (add cert3_0_56_1 (add cert3_0_56_2 (add cert3_0_56_3 (add cert3_0_56_4 (add cert3_0_56_5 (add cert3_0_56_6 base))))))

def cert3_0_25_1T : Tree := b 69256535985366078661662308126870358597016227856701423 [b 22054163583439137926027678716893894341918115212264646464427812564370 [b 68333755971019831950321347405712213921747645491823914640467230199892027874126350 [b 2470943298969955402976080557160394904747904366571104632140909102551928755899827832460517 []],b 543309943337709623906049936592691850636012341468081717118827604027756123804 [],b 5110191143151759914863217273402665943573160539933618503328315227857642031 [b 37731330402329752988906887445503739741210556215631854431181811600044807593627167543280 []],b 10792665325761241057306247792857477619966303797233010822952244827374561802 [],b 2574240053777181738938598829646192689300166427431159504045722427821754360 [b 1741616128464074111244765290998082320074144732100078991846263357998681822554927865204173 [],b 228593350732242442180465811778716399137191338602674111643213033455977805069908828827385147602 []]],b 31744756352641450851656591697025888983109964154922027867501423 [b 8517336232522572733397831742214225740401960915793779583233127876501423 [],b 83171637653189701656817584485402705850225940388755379076891251627820316754 []],b 60784915479787226039839345874150686728980167085812327817204563 [b 21544333353277962735849674596859784323885394804858776581733704027834570261 [],b 362706613118387369730882359556627113932543335074083988517927471822760027643852710 []],b 106395625375109702548304101888061017557228322089899327825104763 [b 32263653632868123317253765992199497987245531150739902811158280069327567024183 [],b 465818287029299121639505562582664055762237895460790867802425357627425681073 []],b 490032573976501219333035037682898315875135158681527387106452 [b 34485662581811667634086752174536810228184650313421641746651886427836405217 [],b 3945218577991269345046208405406724671773173600141328370660724027875620413 [],b 5272047717896207764477644680812262469766378660239060474097135465027420657831 [b 4261806960212904176076059666070275347155875107648150612467419542510467227378640512 []]],b 343503786736193383571661346041368873317289997227876510423 [b 81761074416233220155010102920490849363042799521679127354427875620413 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_25_1V : checkCert [] 9 3 0 false [241, 25, 7] (decode (List.length [241, 25, 7] : Nat) cert3_0_25_1T) = true := by decide +kernel
lemma cert3_0_25_1 : Closed 3 0 false [241, 25, 7] := close cert3_0_25_1V base

def cert3_0_25_2T : Tree := b 26074704396001421467637157360051861341512427834705216 [b 1460095014072375913436292497059152864473832767572027384507261 [b 170649233053220879729466944881248075317471960535497478331344337799227712560483 [],b 2016187983111810508278458620398814987357819673057458723339738458427485721603 []],b 20081985275639868152534355044282216646665197312398127360257841 [b 11037141127556554726727318356313866192817111877474600804620671720027348517620 []],b 149326929120608798334264502393970406782495060870527834602517 [b 158623022497286598303724026879309479764379785669786262246627843206517 [],b 43219276913495452050369121298069409569363334081773892544827875602314 []],b 14022447855284403246881902467645026027927299556469727863420715 [b 2768607604046293375254071113721853032330213148750435580875375732827436827510 [],b 328335080602780306557075069053953832477580737654118966732404027126784350 []],b 18882140838752129852421126335339967429863377869450427384572061 [],b 301950947748005666669497692987745076139016466759965627543762810 [b 22284287902085103514968135040743877588053689248841777116654132810875527638421750 [],b 301801867756650454022926079424634519813614397421535018792804516135946997434427485721603 [],b 12671159942431960687969787699867027414472283048112792764859030804827536278410 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_25_2V : checkCert [] 9 3 0 false [253, 25, 7] (decode (List.length [253, 25, 7] : Nat) cert3_0_25_2T) = true := by decide +kernel
lemma cert3_0_25_2 : Closed 3 0 false [253, 25, 7] := close cert3_0_25_2V base

def cert3_0_25_3T : Tree := b 712657495365279738757774136213971496298380167727204835761 [b 20548482067101095095218978507604785938005069343156027473681052 [b 4230567484059245402434827511579664892640474621599201105484065749979227764508213 [],b 27523842251542607785311145552355391554175732945781729467515166827680143725 []],b 14906862686404037725621468963693147929980104004957627426573081 [b 10312367242125197307140029670222627681307026509248324033865441627436527810 []],b 4881654446284146810629669753828668915726115663818448399327246350781 [b 2017049848901609462632008276583794207135338297687365554904590427746308152 [],b 2645182768290957501260358872099667340048473554156468957493888670627421650783 [],b 66960371016661433619615204978178170148576762735301249550476958627716204583 []],b 20118504836456924694943902529971847077887860373901927380257641 [b 67837133054568054001879397029265109622518643096071212923254107227258374601 []],b 94754584143976736776380608357126317220334699365002027283157640 [b 87180606042979956188011416000204311161835223144845891010463525591572027318527640 []],b 9995290293935072807423611100288375269621700306784803627217584630 [b 2040942726766668491763281591644183043858231854553449919263796827276584130 [],b 2583186336936541445530485360897279844029500043082635576571970527620354781 [],b 2089878355244780198932714062871699046129955634610554128910258497627706354182 []],b 468380197779191199468124259588177860512717497864228027482357610 [b 6188156192435983972018497573097250425957073600439408987961824827637512804 []],b 1232021788351753049540035771977568448635687083133308254627401825763 [b 275671515258716739172409146719920337218490871307713726718578214947327716204583 [],b 167216198025780452860430777389848524535629310503370191754096227630152784 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_25_3V : checkCert [] 9 3 0 false [255, 25, 7] (decode (List.length [255, 25, 7] : Nat) cert3_0_25_3T) = true := by decide +kernel
lemma cert3_0_25_3 : Closed 3 0 false [255, 25, 7] := close cert3_0_25_3V base

def cert3_0_25_4T : Tree := b 104332843031822978946840769713070588798974527803241675 [b 729756402000694468434007597307156388892218182895427834501627 [b 674899786898252469368287203336164383645477840395736812357445227438510672 [],b 88172333470571683689407789701727569249434898439351147452837317802014527630142785 []],b 3419612454998564906095214795817745074210945475627876241305 [b 1075916207754373314264524781770750847518262090375813214870855227837621504 []],b 6834104034386349172502736303172219025023724927927876042315 [b 328892863253859809625166993913589550199753100660919555156827843671250 [],b 2233692579101995830057847255742872180523176024107878369579356436027528706413 [],b 32216207943355052136294116327305275114956139672384877632840027873064125 []],b 74825508723982900194335274280471698095286646225040427517264803 [b 248853835541489844923354638069019190095219382578628964669664913565449154627617045382 [],b 1347109039419673165942449473500675971005253207037206942109044827345671280 []],b 292284788882981428727674192684025046389162193712827807346215 [b 194360004306351659696561426796925932720083212268411485585512027563741280 [b 95693482031578007949308702227608326299008911238069151768682851496626626183831604827702658341 [],b 45630217634980517671352294202179750424470950202854077237219366501346890600027702658341 []],b 28717205297948162144987305820249852376051704477340602575118427805346217 [b 19284608550868246677460585849321651427278400887416771944047001488159789216762445223527738620415 [],b 25226819662296239329108611660491832536254523982618817749043185208223090387786828528164027450318762 []],b 3534644033253372352142515135071791687697086999199696244730427716208435 [b 303133711430195690289590773508125168493030485368698148297075582590689380057552372827783261045 [],b 72280965520600293610085740975431930132019688529724745066555085030304792745627378640512 []],b 1304779499854945837330822132513139278514915532273589304129627607483125 [],b 54331838004990907773619041259091207385759461969319225038427873642150 [b 47846747384068901101425212517145507097092025748214355743273940536017875985217998427702658341 [],b 50170954879647800252920850543326300378962242492258466475183529778888170194373072049000027702658341 []]],b 102999386161745014003192730333607754477834825315627716208435 [b 2689781627076667317248007651214643497797172261847112841883684058427217546380 [],b 288028602471579433607790382180729047187971955511429737477629472999227135862470 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_25_4V : checkCert [] 9 3 0 false [208, 25, 7] (decode (List.length [208, 25, 7] : Nat) cert3_0_25_4T) = true := by decide +kernel
lemma cert3_0_25_4 : Closed 3 0 false [208, 25, 7] := close cert3_0_25_4V base

def cert3_0_25_5T : Tree := b 4459913119684935352315234706549593954110663727832401675 [b 220263702692442069463526086014264630949314908398421122627853410726 [b 336629710205674826710763186964107744540364375730488743146402627834702615 [],b 274184753306356697465689087423504898499429942611588228565970584576061914387936827248561370 []],b 62843575988564061654732402913980960771863812352745027835401762 [b 249342993146838716717180011565941483394602186895876121186838540768827827150463 [],b 7652890528300280138747943727069812675724684997858390336719079821070427287435601 []],b 677261610507152134836514823057290496684146261658456352227435821760 [b 8157762576297718751908602515896432266730533238372387243744980027506721384 [],b 4048026078886311439937983422400290196908422966391333326436783188027637512804 [],b 64532621219228861108818543216395466876023643991023710675230010427517602483 [],b 2097285991271461974224520930059151261309531847487313967109601627786253410 []],b 677261610507152134836514823057290496684146261658456352227438521760 [b 158939245010248477827366674143343983023404404880252254737327803126754 [],b 64768417262180983039007734758404643150534767462335629289288979540027637821504 [],b 9970967873099679442028880247459962279365687920409766632027350846712 [],b 726321517114369571477012908150264488351402082451587489616138963839720027384572061 []],b 290893226822163083861491555328060377540971898551227538406271 [b 589117852834801948245264114780984102770404070464266323433715598942756527746180253 [],b 2080281990107358186410488434237316619953142543471344835651244717881727846710523 []],b 1904993946129041083548851638878877437120950783456827567480231 [],b 15405736871928909150730144397553573649400417762096427617208345 [b 1452712799083087389532124177785818650046786388447228664945879534427236854071 [],b 130728670807834286463700381512693881685607384753954221051304027467852310 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_25_5V : checkCert [] 9 3 0 false [209, 25, 7] (decode (List.length [209, 25, 7] : Nat) cert3_0_25_5T) = true := by decide +kernel
lemma cert3_0_25_5 : Closed 3 0 false [209, 25, 7] := close cert3_0_25_5V base

def cert3_0_25_6T : Tree := b 121903187229818181134278527702200094956952427876423105 [b 9353157300836111000529495994329104513757518801591227864730521 [b 519896647565834116448528350550590092454789770967523901203862349627785106234 [],b 512029822775069397968334985626263416904536272836674718985827742610385 []],b 2629008763556659645627042851411327190893047495632427810526374 [b 10166462321583602864853823927453579773187384625849000028244027125763480 [],b 256504706885010506770385663889404291121557036369641574200984273153627548760231 []],b 93412756249145944513316351867482643247481272731238327834721605 [b 41645827659391753968403042357830239354374651104681160650683239227125763480 [b 69297057946633708793120807023897132990631742217068060782234475978699309110427548760231 [],b 33771999082528018763380367953700201254667456797521123062494109374213415901174224027548760231 []],b 322725267454656290691232109715143098720124944721075774721336427843152607 [],b 1102205930032683853149214490121388128014735039303471745293983069927845706231 [b 1266749274911550137396199243474402692667967133955351241494218501371496281609564447527873024156 []],b 11093099363112388472890860125749182238567097322754932942994826583727643721805 [b 2252256331579660962324466715108308508384382500279938947371470329584080027674803215 [],b 2400147059545914938346778778706814093489520008412302034506613506692860652512123634000027157634280 []],b 726830168861200039946912399220226788464595657704819316801565543227871623450 [b 38607179067469831841118025340997092811433477947208858720948279036830023734427548760231 [],b 15723424360877450778653745972371215640501272093089230705285970589175043227548760231 []]],b 151520761183524192979517416121194086113706862749227802716435 [b 10524568981504760691511233825572445647251171819202474138971227834617205 [],b 20333166504210317631967856295732019475336319286150619571866427521670483 [b 1495990913828624676483780360958310706608587243684444695718178890150361048312681627740538261 []],b 10519665287240989207283209764586782951831415209296623253236827834617205 []],b 74689943572501891900437663073182834708224558684227801423675 [b 41020011423182459041443317371868951009138079731845413765150827801324765 []],b 4604140008313400646645867426693148947802256586427384607251 [b 1664378383286485905151477979914875010006992522854810155231009465612839227618472530 [],b 5184423708588763627068859755197041667179292618170791709778497627364278051 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_25_6V : checkCert [] 9 3 0 false [221, 25, 7] (decode (List.length [221, 25, 7] : Nat) cert3_0_25_6T) = true := by decide +kernel
lemma cert3_0_25_6 : Closed 3 0 false [221, 25, 7] := close cert3_0_25_6V base

def cert3_0_25_7T : Tree := b 238245505807011344581269567770976494060542827876314052 [b 15935210336396495133051672611917069738597162939747258612327825640731 [b 1378836429825128601983660475768026797459999132349819307416036744911027820354761 []],b 15935210336396495133051672611917069738597162939747258612327815640732 [b 7877043279615499926322484998874485784457372647754966204541581627845162073 []],b 328626093267041217421538067746841232935012082234027820716354 [b 645445557810494668269447539774129450810661243255108729223912027540638721 [],b 2101244591793542562264531628456901578033219028726280910023874722981812827387506142 []],b 84256605176167128567535266220643048597549647736871568827354671820 [b 668889232358974330967501389158948138338485788638715022025548416827520617834 []],b 1277855286504309451675812467718616161873135881523949692227810324756 [b 35047579806153724043116944105724355265573855306983203799677908027867132450 [],b 17237722994212421072443862953826318503545325336361551753046527726013845 []],b 27532504705635371267496728268298334768165599256047967527538610724 [b 343173055730754299043227969186365025488162514374486897338650398804827437165820 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_25_7V : checkCert [] 9 3 0 false [223, 25, 7] (decode (List.length [223, 25, 7] : Nat) cert3_0_25_7T) = true := by decide +kernel
lemma cert3_0_25_7 : Closed 3 0 false [223, 25, 7] := close cert3_0_25_7V base

def cert3_0_25_8T : Tree := b 479076670523826142070908580025984199724260350827627843501 [b 124941496921724307508233912267502775953645017510710890427267835401 [b 258115740157153439673197423897480256797504749840573286590085150527746301852 [],b 5804002102192353936935169547395286818980837220707606062367782107227478615203 []],b 3747041582233529595779485618129532292215588858951306427451387620 [b 16072269886667645577783507958579174837715214130032499432991552827637821504 []],b 1257406552322981227031718516227849201395679721869927450187632 [b 532471461437048221707336776509708118020978868487872457919815227637821504 []],b 302605775677615800451095133893959737728636634648181727421683750 [b 504132305022672981603469817075393091158971477221643356315150427746308152 [],b 516231480314249528200844871131807251275365159969864626250505886627746301852 [],b 1380933232678275690155415041982553612685792728076670181002357467227437618502 []],b 1257406552322981227031718516227849201395679721869927450287631 [b 516425756936511021123128176410126933060049924200192835439645832027764803251 []],b 30167228376918150817918273925263245691673856777736189227736821450 [b 64325321688870788443524252579369376665950405757365562200459021927856410327 [],b 21218745307933656548507545519012429773539277291279121220692137927654817203 [],b 4142398410883611806707386576800185566272727064389595366346617710127875104236 []],b 14739696287702417734669940237605762894260800746698427678423051 [b 63016538124292190098615208189974783638262681613721089452907427746301852 [],b 165823532375273866192949702098469212141032020451148044676423227485721603 []],b 247303600094713692082396756925087826410402887387292533290027786132054 [b 2757639739624841910570548316975414967494790287030703096187851304027374582610 [],b 64126901906445386343916575145850867510967068187648809242445592391227853621704 [b 1124835782618112122419132147914410352163509575956976268987976132644385081107064733127637520841 []],b 21528094397922169150266901533447322857434307388042364587206803790427450836172 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_25_8V : checkCert [] 9 3 0 false [479, 25, 7] (decode (List.length [479, 25, 7] : Nat) cert3_0_25_8T) = true := by decide +kernel
lemma cert3_0_25_8 : Closed 3 0 false [479, 25, 7] := close cert3_0_25_8V base

def cert3_0_25_9T : Tree := b 7623881784893753811380807934003723346727115627687423051 [b 30647167528709028173308419422484253199065619211716632001127635710824 [b 82456387926735398033290812641827444339142725828953792182645012827643571082 []],b 248970561030822005218700017610909468923781076646318324327625830741 [b 2761556047701075522343360925627254649157135301489942251633327585627463852170 []],b 153486441706709188541014508285199334484544636797350827128573460 [b 66248912520735659414661503355090463804811351357896042067073627863507214 [],b 18375052471724010451061754037561682739924022805890863339802904161134127847205163 []],b 42128302588108287439362836875410736599970618701440861627437682150 [b 17367396697892739070397014698836542307985239366654413540100916232027645872310 []],b 2091796349815866984217700994129035060859453076390137591227768314025 [b 86536167759815320460092175887394287445351942569584003884536768827476218350 [],b 68074565878907554349885040056260880166834561315847325439509773778127708213645 []],b 1163644270217873694014113132512683570551465407367227538407261 [b 334406834249402066184372648342866979686016563093029491323609664827152386470 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_25_9V : checkCert [] 9 3 0 false [415, 25, 7] (decode (List.length [415, 25, 7] : Nat) cert3_0_25_9T) = true := by decide +kernel
lemma cert3_0_25_9 : Closed 3 0 false [415, 25, 7] := close cert3_0_25_9V base

def cert3_0_25_10T : Tree := b 55921716140774698817263492601625333790146559927873240165 [b 2338266191349742126385895407273813389782456264583227854630712 [b 32523670072784595506754576467112755591315148445547351618621721827537820614 [],b 637827531316359293269549173462943143125060765443496247322427468521703 []],b 7890414771159327798242926729579779121615093436945727827103564 [b 2049991039599721798927361241742827526876555006690622534512227872310456 [],b 894076712928333293780261591835536635628013512188287062456436027816720534 []],b 152514610983322776146643582562732768602002240301502471227864507123 [b 2906893213556403465622330354887839994435392973442143302570066417027832406175 []],b 236511122936200846264438098077721939664984431778287622827485621703 [b 4183552860472378264958722060301544528779436639265647884793763427287350461 [],b 334778991522617492574988991163661808524355158552533467830081972027215846370 []],b 37234333033236916917488393361706439471478203249540027845306271 [b 444438785585019034953775011925347176473828919361223354331981627468521703 []],b 14447569434674083966604028695786568400738858415175227567324081 [b 10327902661641191193089421549890115628601205851569348407965724127620354781 [],b 254160363442155228794206594793007739386346776385086770894059336027682743501 [b 647978328799467217528007565858894847668318519787763013298424757836809109671423876327376241580 []],b 61447204522533280437468677047456611948921291152838588378011648207419227351764280 []],b 319408309080808291030099487271006552069069148870550136227801426753 [b 538826730671434691496545696367426201932069849400117334737455574827816204753 [],b 660987655927556403465099626923602461737566335729145898206450127427820354761 []],b 1217465581066910094839280319745103159434580180055730592827458672310 [b 83581191654158602580790705594819612740722798426753917875260942427360458271 [b 412741763310013174106240787626505996371964564086743410612087156499003203151903210927726504813 []],b 22932459177065198775582409979964464877273282027513512611427850321764 [],b 88512130845338581979102705382316229543234180826774323702605627468521703 []],b 234194993943090764821556769339239346247586376257818927537280164 [b 2104791903140209018871189374793370853292880209057852976492352827518206734 [],b 4283958362899645039706370823350732286936794930637799416830588828227287350461 []],b 9305157733953001834351949324071405225287883007582627614028375 [b 81014459815355101118003873102153547633124335439005674979394527603217845 [],b 140318710325492303152259842259850708596175561853830867704428416827687231405 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_25_10V : checkCert [] 9 3 0 false [141, 25, 7] (decode (List.length [141, 25, 7] : Nat) cert3_0_25_10T) = true := by decide +kernel
lemma cert3_0_25_10 : Closed 3 0 false [141, 25, 7] := close cert3_0_25_10V base

def cert3_0_25_11T : Tree := b 407418413230651665161741749723795611032427634708215 [b 9577662396133333031011100387277960379804874939525469227617283504 [b 233223573271122119345291902765442558351226908104347191125896424027652438071 [],b 2954690332719885333749517217938189066805370739216811560193627657183240 []],b 20057741146209240487950049166654440767568438827621708435 [b 643564041139106424517991012762145250717312184346088658229408827512784360 []],b 4545279591609551755525588034256094132558237284027684703215 [b 61346253260343598906581924386377115925847161822947177323727687023415 [],b 1281856506394508994333791163928967476659169910187586343357227630142785 [],b 164077710640464362533320362177183539034872110448957398300729727503128674 []],b 59824122942164303525762407669770464118576842749227718206345 [b 30974908118256205560142602351895902448221144819278351565786427756132084 [],b 682988928426459523234354335500726534311962703889600417276005047727470286531 []],b 72524806793435529634967228618089132871606756966327684027135 [b 11292811774704393101489515279902469071663229164042476323464027463708152 [b 44411240373431428669688915712592142726485372807330495291072818641830330227563718042 [],b 7737994548372357370251959477874934516940088734449070732947978915973903372137483540027420517683 []],b 315330419555806986979466054038100462887345176923733513428027620817435 [],b 4924398241549002597858631158588246077541243434891216819127843701526 [b 185625462762669544063640766548689421975933817529795507986807469584059022672027463087521 []],b 135959846000531547357090561113959412045777352721711021794932027675231084 [b 658458143433692743810280775430818049567319949751665697893927621495072407642050732084827517328604 []],b 84334457282837757664476705061364193275495232113299783156603227634827015 [],b 1278277851630028161949663336834890683736233843886652286389933627526180374 [b 195096770533993070090741306580709554992633211802875901129077132808127405627520418763 []]],b 9455249130698424489449563354929282045940580700186427436872150 [b 660936168905015893013510008957206537880779597165124963200683502127734206581 [],b 196815654364104682817773845511826905953056955535159086275259624027652438071 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_25_11V : checkCert [] 9 3 0 false [399, 25, 7] (decode (List.length [399, 25, 7] : Nat) cert3_0_25_11T) = true := by decide +kernel
lemma cert3_0_25_11 : Closed 3 0 false [399, 25, 7] := close cert3_0_25_11V base

def cert3_0_25_12T : Tree := b 174024939752548023520697413909091361960755127602413875 [b 1485374676188686661841697957459932045282391047227675083241 [b 5478454833555842673649958458471216846702258483538315531744916710627640731852 [],b 8441089924052583228456738589035871668111279039625005629820056797927625708413 []],b 351859652966214092905439092616647638602484732116027657803142 [b 755390144497786740317816135466482064275546115081995767016027675308142 [],b 1584814571247748773285352506154734077865241684283994112899783492327457610823 []],b 7593476263124976420098654867530849346929980349227657180324 [],b 580501025576770199237696726948428235908168772000827675413082 [b 22783394891123992607078849826853773570516651149768715773128691414678203227457382601 []],b 19036674627511216585474240669596511639982215236801327803142756 [b 8479237026256428414985612209928397287413124893368257454225287227485721603 []],b 19155274425095090201558998257693430552052320107079693627167583240 [b 252231153841059855210925815291793743989692390880536872709396916827457628031 [],b 128725903471366948992100378655823584886842548562815359060687424827728163504 [],b 1271438595950603632706394645635757805157050560331158094670427407358162 [],b 79464912246912727060764048331571659513036165430289370753627504873162 []],b 1161610417410885486064495325156419838338838826177327623018475 [b 13888932933800492536613680963259470205897894741154189784540127613842075 [],b 4497953561201082670301894833545254683021264387582973883066831016027567234180 []],b 10573306152844608600373311472518533409149333308930215727438521760 [b 158231366730920806085445466313859786712724465700692122888927803126754 [],b 61764287743879005428400620117903474481476175868291426016621627637821504 [],b 5227658810390157724363277011861843210026969590596978912085364827350846712 [],b 371667472147444235712798274886206419407320145987643494993508733303368667227384572061 []],b 3653403501980644057153100396682228091184714535167927764820315 [b 831536889403674311228935878252228701706361929670817307294927713028465 [],b 88711418531717921218339896647371363463279058542358437157309027713028465 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_25_12V : checkCert [] 9 3 0 false [270, 25, 7] (decode (List.length [270, 25, 7] : Nat) cert3_0_25_12T) = true := by decide +kernel
lemma cert3_0_25_12 : Closed 3 0 false [270, 25, 7] := close cert3_0_25_12V base

def cert3_0_25T : Tree := b 417362038059114530978121466132761129307340727812307465 [b 104332843031822978946840769713070588798974527803241567 [b 18706482141801534549874094688920480055276942265693227852610743 [b 296329808074854401911689834999902490148416509177858606275842657291455924827587306142 [],b 41287662149180019643722581536513269203274728318095700801627384506172 []],b 3419612691982967553882736501283209761554223965227856142307 [b 5131106448568371558134337040044601874579266988587719128105027408126573 []],b 72563284566809007569384214142581201799277367702627813240567 [b 10350314341410441783712117727827599087763498297652841843971418027812350467 [],b 1285083343241260250021962370653622720317514449388424557627856241307 [],b 159812983608106699476030407749662620947978723787293173978427802615347 []],b 74825508723982900194335274280471698095286646225040427716254803 [b 527976254640237132332641325893717338311520398574690001836495890027713840562 [],b 657766570314894392611057339610487192190943642578087477352027348651270 []],b 292284789392031254390709325386003304502297467287227805346217 [b 2577144817872612329796638129579961501258383528518018766427347561280 [b 608202417636218277138605861093486444724659895782341089290588207486155708483876490427713840562 [],b 35590147422276641353273311357363319956949215927556468042002956493148942926679227713840562 []],b 324772575733118390824702002598872075214654507130747956027935727834512670 [b 756405655254338409692476189723378272707408127324636428815880893879806882493555427450318762 [],b 195525241600524321759110786543904547574610126763719473786372723534639149186655209742427521648703 []],b 279211575905713994257327263062697607019433210411096262755746013927728605413 [b 19707776935126822045374263436489938212907691762598627008112544165303655053072027385426701 []],b 5032730476776361442469866673988559179574587607144461728282027721384506 [],b 84212489964726009941353458911064060728555564792805465371547227348651270 [b 580027024875849034441572056775003573852296931849845010098029932071815224560827713840562 [],b 4242676189217167061959799089188844232767796953874230431074685920851594427713840562 []]],b 11402441322944516389561635510941930469233454012227734802615 [b 499062322390286936583386448098496311335584637075250076632960219227478615203 [],b 266003942580701658559004483502975824184761256067597797362762010868827238764150 []]],b 1359569863792371826544719496281266549990327812504736 [b 80230977358669869579072654509251011852639648427812706435 [b 2577182348620153820776947716714548214801204062104427400027534761280 []],b 9281930247013097568546745713966209105977373898427364507281 [b 33774881615142173656751625699361930429462418926120582336047393499827283704561 [],b 15590139452702918109979446578257197997132517424230001378136385927873024156 []],b 60212033420298326356410206278733212468419069664189627328754061 [b 5083221598030325920493307864096193433591473473016144803050927152834760 []],b 164313054253037077849391764305293414495617420551527821504736 [b 127085379326023574379581398737900456191982906513725821693949864627287540631 [],b 4034301784031886457912713429729231188425902565033917573365657332027485721603 []],b 124062374505135086337144402462303359889318368581324650667863227853470612 [b 16131737552308205776466575386863525411584428684469807685261625485627482157603 []],b 161278331902786589084434017434112102627572928538427348651270 [b 28659161481020149226900178832354000792256637237642554758116827827328451760 [],b 27034524598606811040940169461397840290150149379908493908859227756840132 [],b 41228057268039417778015196523247037695403247948447878033509690427821754360 []]],c,b 31956189752906324938320820824206304086540488758627875160423 [b 19059619025431793104413569303111225106849767008036867627871506342 [b 4208985642464951187076951059824854276554738897925058055131380827856471032 []],b 19059619025431793104413569303111225106853285445245750827852706341 [b 1052246410616237158364884431214824615100094900980101746754600027476850231 []],b 595752036118226541397441772360458922649597565265751227864507123 [b 1453446606778201797662000945798583223880001475444618243542267960427832406175 []],b 16179366918982258876656771551673700460429835790040541014827851670324 [b 18079669001879206957180660711523947870705974791158128591282015676968027864570231 []],b 297335009052369677606251733889744948405893766084027463751082 []],c,c,c,c,c,c,c,c,c,c,c]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert3_0_25V : checkCert [[241, 25, 7], [253, 25, 7], [255, 25, 7], [208, 25, 7], [209, 25, 7], [221, 25, 7], [223, 25, 7], [479, 25, 7], [415, 25, 7], [141, 25, 7], [399, 25, 7], [270, 25, 7]] 9 3 0 false [25, 7] (decode (List.length [25, 7] : Nat) cert3_0_25T) = true := by decide +kernel
lemma cert3_0_25 : Closed 3 0 false [25, 7] := close cert3_0_25V (add cert3_0_25_1 (add cert3_0_25_2 (add cert3_0_25_3 (add cert3_0_25_4 (add cert3_0_25_5 (add cert3_0_25_6 (add cert3_0_25_7 (add cert3_0_25_8 (add cert3_0_25_9 (add cert3_0_25_10 (add cert3_0_25_11 (add cert3_0_25_12 base))))))))))))

def cert2_4_freeT : Tree := b 38546876300770047785423609449451268620720726504813 [b 11251727099306269150604892238889942210813341020265341780 [],b 153016305674105146999886468917325793689096298420714652830 [],b 199660689128176764715877392095349698227598856460868020784153062 []]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_4_freeV : checkCert [] 9 2 4 true [192, 48, 12, 3] (decode (List.length [192, 48, 12, 3] : Nat) cert2_4_freeT) = true := by decide +kernel
lemma cert2_4_free : Closed 2 4 true [192, 48, 12, 3] := close cert2_4_freeV base

def cert2_4_261T : Tree := b 2494309238305762196896905077245777461934922160565888062723627735268041 [b 3224766268762490827209568347569545098848988581500752862236726388063070835127580463712 [b 67305634200655476799313941132809116290503548350636574484456173844467520673089307351527521870643 [],b 2570090707991152143730154853474159138081139434985723505927544110738129183251954194318179863209927437026581 [],b 8633478613565763183721430909984627721282420150622316257233154231022591293681072435807199044539527713046582 [],b 16535159230138621493126718283231041202342448175297987479930482846412283703161814319690874250809141995427657120483 []],b 64343317154140902026579050906644255780413483330749068217766683727531534620500555895527431608752 [b 3538374436614543471030366472752109370345326449404912749005055103497809794902692872936193462173935027286351740 [],b 249315806996918485750698358900575729584424738059926307044298059712251207562610749759237314039866727715340862 [],b 237724717166141750030460296170416314354483196711439984250814955155876891139264919661237453227706314825 []],b 31414760383242279991613387762171321313593877863506898281385469320149477163276942477027361485072 [b 1063677524200668635926278540662417182449610002798083011962458135649481601268798019875770827758062134 [],b 109741341309100090489613143951519433026191528698581989330741198098286390069903949771429902062027708526314 [],b 3592068350192833677318234250093649251620888451583415944424715836725896613991477460584740915627653712480 []],b 12813910366358909547304638288401406129335423419960905700402733020639738024481127503687214 [b 39165969247977279525018361162052212582533284886780426562140082655777651256382648667679904882933244186210082727428561730 [],b 38001330070814418446633691825193928546308985081409723082566233924428529378198711898868526421427520681734 [],b 8315489068312619979806034437335446966391665099131055340356803625904238985634941296573569564897983827960450511327530264781 []],b 24919904967887898438802015612084418326447288935873265020177957426368472572038404327653842071 [b 561204960975145517223953167085809047326556422343935597953148185056569389326065084264470991427418072563 [],b 7016686620498842476854875343728495516867464247365749848881370394009283959350317126407029077059527685043712 [],b 544718957873867495055389559572052400747957005606298318880711273518092174959166906199719168427475138620 []],b 24384652498261792970721958529610171183980547723798600186174281571421461926327482561730 [b 20873594391361367517475230822477450824202660016012913641011536494519934824081361841080578965961649065686627574120683 [],b 2563572194421016902033972172637166354700794599006475215603175847991275038710605891602915324176327517206483 [],b 550049044078420076654701958398343977783768322503333899802436918388824816040279682482946911527421870653 [],b 15165493003981297694009133261765655543920432428403947292302957250801607556307748799121914366106027573162480 []],b 59919210520866362122115099905497355189040630694370500582351984331575558946061027371485062 [b 30519860538145649755138861085447664254982642543179224412145764042095226914823323479808427465127083 [],b 17682295900712366341385621221805016267835258611998581776318957119686181545062854087820232993059727436205871 [],b 900974807886104711236948776087943903879814869291241667287243761639409728998082431043827650421873 []],b 5490561630129501523346697040504228647312397229048539635164355224017397127481570263 [b 253961772311714701068137973232739635403434850018565705135901284251318530933644374110480327148725630 [],b 112621850985763088904620517960978898682477490863432702296152064339564047446286642509027640521873 [],b 269810295598841329615456757518079169580983421138938362057796786008542469059935174948359578027256341780 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_4_261V : checkCert [] 9 2 4 false [261, 192, 48, 12, 3] (decode (List.length [261, 192, 48, 12, 3] : Nat) cert2_4_261T) = true := by decide +kernel
lemma cert2_4_261 : Closed 2 4 false [261, 192, 48, 12, 3] := close cert2_4_261V base

def cert2_4_21T : Tree := b 779982117771508380394093614524087994183243643214419877016501641654627427358160 [b 59936780306163417985265569664314277953659597150975208689327113858169354304227375180462 [b 17678535519743595208428183128139763387746958797132944587233294205105837485167696894346640868829127715834260 [],b 61236637573901441541773284026611977183221116387672970719121037829761300911318048812424077626708427268750341 [],b 58798347779150602282484175492691529644885045004385873856578541713510958226738315392531203254325624327718250346 []],b 7855075959976545302011755962436348810921902386660785013545976548235390661156288227316584702 [b 10720580698549594459893016383497728433601116319680204784634610130549594334169280221502208937949458227487056312 [],b 5802863678816214360413969136568510494587285749197610841715535796230330047327324644981628851409331627756213804 [],b 171530050536617251581306017908656706487868056449161191852024405715142435895166722712246195116851627783605214 []],b 1370449912346926992829044503555496584383619619561916629029361145538336627587426130 [b 1385302737479886141334171017373295794750420146368241092616806334533655239885120945112887341976147690227468521703 [],b 39258329176102608331857592328847913115429991952571746040549569847751277743093851547904135627726504813 [],b 2263370882375055648953112872288571142641049356956086103945024890293875053065872621774343491310622527731640582 []],b 445898854337284398321966060256335813332800966180444671202306668976764916795957952965327604735281 [b 26011249121900799630109976532610165442020720407023118952948418248714039126516848115642028919138444620062185576356227783160524 [],b 597092918450191745871864256206598438251604598673715422780643728432545634821734869086491849954031674727743052816 [],b 1937038528913505134816363846019930219603401226828377344983547042188980337563702627072806678469710198727472805163 []],b 62823238866424735093216874511700613846079599964149848550942637361634787899130918627537180624 [b 9597792968367375536543013292571732170671398862226840646152397728923772178724092246106696125514471783893127468521703 [],b 841443228837697895258956455281463848529181449681505489249872707855651922497821190570964764691443696172472896447659827718250346 [],b 177289446018151647206394828230388490491003367610072267850092612524418081202506784998752007098827658072431 []],b 502790846107337012620757674229178978623640908363764095273318997626017009361208589027316584702 [b 8839724900684027858547254846246819259842054168859005763052454490564437425107715295393166479207527583647120 [],b 17682661390835197951150957961896702040344857286802669881749884321630243388410994673302600565853427143782650 [],b 26041306797362519084612705354815994661685006593375676360088425785056671521287806487587534612380772874987577263216927783160524 []],b 1886857664711421909909224241280901873112672524327160425062114675055308215416859153801127742803165 [b 10510195797957017480679766424773547045163094775713167127448946594637941888263401296809501675448046027268750341 [],b 961827043104804074095784148792324822548223947906669201211163920536232995577346552041537431535293527808427758036214 [],b 35364592733336550713479391984370348732655733894232553452198973350071688102960578354722841656243627125368740 []],b 981718649943217560937328050212622282634832709483807248459801836234583557660398727713852460 [b 165933882886294988690845888926661908102823435230735080696732391642267321124363362753232316760504285127487056312 [],b 19885814918357099803548973869184702021441344484154540083887725413167511191434577113936542822063550127743052816 [],b 75947789685039740767840616754354843225472887648372928158498083221838892538101196371275123270026716890117027731640582 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_4_21V : checkCert [] 9 2 4 false [21, 192, 48, 12, 3] (decode (List.length [21, 192, 48, 12, 3] : Nat) cert2_4_21T) = true := by decide +kernel
lemma cert2_4_21 : Closed 2 4 false [21, 192, 48, 12, 3] := close cert2_4_21V base

def cert2_3_freeT : Tree := b 8054779813031666045502639919367420847153026 [b 43958939819242304520726796006015593804920824305716 [],b 68830925627235133939471489846038818020658413072 [],b 34350869766600800996181238129684123420637214085 []]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_3_freeV : checkCert [] 9 2 3 true [48, 12, 3] (decode (List.length [48, 12, 3] : Nat) cert2_3_freeT) = true := by decide +kernel
lemma cert2_3_free : Closed 2 3 true [48, 12, 3] := close cert2_3_freeV base

def cert2_3_448T : Tree := b 1236028471300824810798179662764449739897252889659456827873642150 [b 1337299382095764308506895064340743771824442805464582969867335611527582170643 [b 263555507701368795500764512035079035535167937932051159109471211389798913295675763884160227437081562 []],b 11218226887565910720844983038852608173517956251603467141258981534873397727675830241 [b 2500667428158142197202179262559282429630234777404176704388933910263505862748061702230220927641573820 [],b 332327290477320472762789143488499129680901923476846726202223871227830104835521564318518342286559573927860425173 [],b 25170326937881881217009799547997730748057131410312414304491332394158791947140867165388687910985579427740382156 [],b 42901029854584972461694433101452980120874296780798166383082544179469576990465736210671062068831709127651387204 []],b 10943913023887550343655021991199361100127550859327507330881779643527417283560 [b 22329179412344557007963336806065174760082300548631053832530470715528327637218405 []],b 331717840247554021165495249324755242058526107574301853174607585627826475031 [b 32329484313786616957764480029902124224572108442274837564385747420826335475034288725927871640352 [],b 7707877671215855119406142748474622163995140217997822369279379510637869678658227518462730 []],b 94566156438867998760863322335598440660144433551615659306228656734589035327672805134 [b 1954955023948226811006261268397457712266042296037040727613340107200141466378252927407263581 [],b 1761738228940633060435356573504444917568233832080957375746068300676496227101865850182339827781624053 [],b 43301769959103609290276981198826175910046794792418531042029769542259988134949994630464595043919438414520527857603421 [],b 7819693033003187096210269291630605737759423979134801867694165824469806798357465727314762850 []],b 899542920071472978652345881259392906035323126742486233661311551238627853041726 [b 244365426395560802451052275199828088125513986518069492470672579518066479035763327530647812 [],b 26590159831314097259210946165213040683721946972487836860020697848388654555767680138389916227638750214 [],b 325102623098099965493215721167587294625281657593092459833070023115755416177716440200461677839898727740382156 [],b 512580903788921106199521076180814155228500185931152428194460570354222345290236680716927582170643 []],b 763607421201861568971875267583116401403156594152790235716887422796927670835214 [b 108241881142346010962107369407401166535835052024120254329490313713220277110727602175843 [],b 51375110851099657675893370922498801315117543775484598451437752984449731963978025927675081243 [],b 39637530203656936566804787973536814971321405033875453530559870561057724832090397048322452715427518743620 [],b 4561639907808799885523264813617411760006880933423069281169451106510862219377967771278741267516318927851376204 []],b 342358254527632622929096473802003636320649098789981759682402494284927671825304 [b 1049558486631963887308203121053610334471385457342804348818411396916433520877895963549350527417283560 [],b 1306905358752219611419640107460512591765164874098260537255124860428358108331176632007566063527530647812 [],b 973195735308587661640633409910187251109162654573140368132434417153136830084229638213040607083327673405281 [],b 3719263128847615693322045813160922219530230870549962727787723992182161774539636452019327630517842 []],b 14434831801404376328093140147084574529912496782368575789566149317454127502861743 [b 6327062320150992442953330341312374381593925903117513888206116937419333275605811317383727734068152 [],b 4858264193111075037677260638304363916992164388205506532386019089499911902681531096814727472180653 [],b 532035424542133455976874307275976523867585230018824708452809295870212959665681099661320927857603421 [],b 1424323238985852495402932583324574644020583083269558225209177274739799465024564248051873559822727602514783 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_3_448V : checkCert [] 9 2 3 false [448, 48, 12, 3] (decode (List.length [448, 48, 12, 3] : Nat) cert2_3_448T) = true := by decide +kernel
lemma cert2_3_448 : Closed 2 3 false [448, 48, 12, 3] := close cert2_3_448V base

def cert2_3_193T : Tree := b 38060644463156827723436558022279592575611275598765257727852403617 [b 2552394000841157417761107078446973928921345807439245380659642727846513072 [b 1474413587379798020082119258986648640685197863794819305797254745733550424224992127826031475 [b 4419746064746409076233041188414905082000374112340108221640656696070167766119939682393993294110581927582167403 []],b 1474413587379798020082119258986648640685197863794819305797254745733550424224992127827031465 [b 13376814319318324940558642173013993862646294105404459056635343673665694396903215217290595589227825640317 []],b 936204208463827549315194176347953411464169671810048218608532120605075702714727240568731 [b 6980754840231896918869295332754957188333096801510999232211428565789091240880307572227124027251346870 []],b 32691112170077810740071085808057625612373697207040041609627284106589926618483627417352680 [b 526182352794575776496068350484233163293200787036474648976550361188119993396518670442702012581992163050827847153026 []],b 400006175617855400300672231794508697705049752266856884484414818559635200271027513867204 [b 268713526186251900434327683993144164154780252815974566681039004582756200286925436661007429127376241580 [],b 891699080774636908151057287178572542394176344657690443534324260035477391397443502972589051589909127826503147 []],b 2745226458883606195492802790725977399081856711815496841001502701677478827251436870 [b 455361319431990065072980980980598940459984747138324061614361085676123767448999039520327531726804 []]],b 1798954720335192975934197916298738496209116849949573383775149005850927850427316 [b 247194861369669736451297508032562174284346406861255057175218040749491622309099327850463127 [],b 20017841265289100818681324418132785171307670038132740189332309194992033830353030895027834615072 [],b 23798060003204190844760132557868631634740639554247017055961372269577604450201617968341836234931553927718240536 []],b 163469100704264811973947376915735510015280283836422122350580153727842503716 [b 2182697298770658708565126768592076094091161654496679516201151832308189294966727857036412 [],b 30227689418270115093911654147225793188863529216283214867314724824387902093108851627802143675 [b 12581506122239299797424912146899671742478270741818889269107843262595068606804059140004183857898882580626639760112512427871402563 []],b 5631999169979116921171436921187006602440309242407353009974933412194933827527830651472 [b 4317024966675830496044610382429393762682067398466850221018723927153175601354864442410331827627520834671 []],b 279024749948288284473885339806086671050786117110474893069351589657576717027574021683 []],b 436005887824596463146812154998231183730129477842015529333900290527852470316 [b 814545852461480126200716118784158449061728877993998442751496140369055288778227127341650782 [b 57256038453910601931476813200698630790578298969275632171895671187276780883473142818438347279427314268750 [],b 6258058385648377406644545780420277589937436095002975973056422799403988210950829232281554554688436027512437680 [],b 16863162553066709479917113820531861296671486279688403503247503361348672490820808097348557627257341680 [],b 955420431254631363586861480638418301262656748507558601759139071603615806033885280475982541627415362780 []],b 1060658020665714315930109400505510419015798731279472304380701472450409653659802198291427805214736 [b 224345740345447206607629308960631268473723278006997085499999310467006656854476738591180247204227602538471 []],b 73224477579136500196324603213714532439790373451240117109388704246862499611820382927286750341 [b 14660525520727257204519975372837189205067307348862585426604926180283468817836017586968245059348457685386627605347812 []]],b 1804328327721666946039314844784252902292697078695982880985859969030627825130746 [b 4365239090844378918982571094728455628626228057853496914077659994971091532560327436780251 [b 1600786440168453735382283941659238990646113589062318467003139689419833614860385874748096375358825293627251346870 [],b 14364369389486732107053451877852916645515937723874430515218371745503330256082722260132759820544859680189927860425173 [],b 3855906040948414934950607898857289336836195820711592830351759131862988382912800866550983395163101320069217382223427860425173 [],b 2230268757510390644346545112889414998614003100018311644258309532676617114896302377653388820946027578620341 []],b 1864251514804473646296433351868315598061468839288561500890483219141509186227840563127 [],b 4617824353375654475523308101029109466966489807736614539977672765690541528089583322027251346870 [b 3141540870093689582904859541466985597743619470087423633377897814169789335476611288036467625567744611469034827834156720 []]],b 914393274518080077313445694910814094279034208775779266499667526213254527852613074 [b 1004963395914170944843725791744456959010241438587090452700908522415608490493958332327851306472 [],b 45063756553406638393377117337127977260219647709529275716701624103593132714227831460527 [b 903786296093841670691321684664408647577905877356899352260365964260326450747676977783329227605347812 []],b 1669875932374510953878801357203532348332181194527960819742021897921259608778219802027413586720 []],b 914393274518080077313445694910814094279034208775779266499667526213254527853612074 [b 10163148979988483452414998047011529814428602531194649432818318345548939086307325604806723827286750341 [],b 188479365556422206232058994237639830834895675874195880059814748195980663401878451427856312704 [b 543632225550328513385801538076227302886686561940662136300144284957373762835570292617494743327370461582 []],b 170310918629262934186812225570212020394710870416450802722135439770043575544428682454698227287650341 []],b 4280047709712340059170060340801368055094615477861399287071166865547527782604351 [b 248910850056151352451656812024937055058981932803956147390523315433002422449210356599027840572136 [],b 398660035309750111318229475526893061878343858490244861053299660420172615913404631894288627860425173 [],b 2714088433989687913421595702352085491399770865913749078341862038788375435946672627527680341 [b 75489002691737704041038384120796143404053938084709289279575153042904572191272066628651727726504813 []],b 31588110864863504614221686905878481708608470936891321370723707400915417138175543984627426780351 [b 342292411446421711908800535095077622879465952522835012750379308134960595562770499615556134327360647627248576130 []]],b 2759170841651765223594787723730247396991267604238514854327716025384 [b 1424591334933922884314204795375290050632786966565379719459733655447997027627340851 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_3_193V : checkCert [] 9 2 3 false [193, 48, 12, 3] (decode (List.length [193, 48, 12, 3] : Nat) cert2_3_193T) = true := by decide +kernel
lemma cert2_3_193 : Closed 2 3 false [193, 48, 12, 3] := close cert2_3_193V base

def cert2_3_69T : Tree := b 24938862958963178129151333965387500419959689976699289527713042685 [b 29397009919674725263352268404220504513802572801982704296999987065827836514207 [b 19211547640492008818953787773701653584060481378154397766193082844340781611616526870166288327421768350 [b 115330632396634370267980943678900026092018320574866408378249031901205823096016031473740681403239227516837204 []],b 1863906427772525242621104722226641020433176124632452793950585637241992909227735281406 [],b 23340768421279662108362133244637973345374873439582240373061939385526041722334027607285341 [b 344099252895211733011141131849449609709250065238730205479523536780494993540837557367567367242929346517927813467520 [],b 4651054044332420865644198670470734399551354698428981918320780765617840436937370831362554350244526727402867531 [],b 27450677686969011186573020096358440417108189136610303250217774246618608677685143672378275168627576813042 [],b 868876564195838736940358678785695498189711634386773204009744074310725205591616067491194649723527820476513 []]],b 24210153723830368762723365944896361391683964301924664271766799974327680253174 [b 6197334899109437215083127505412155476473628867731756068837728974443930224248127640582173 [],b 19766574732839460959527426929065388563462555343799142699064343728689204278093227378416052 [],b 15484487731119162484359161067899303853796778721084890372490063960697812379345327420586713 [b 66439707817152860805181719338191358890115008288988668593342183967578297696047214564215627135876240 []]],b 5814647144067717273914480857102733550521085623052810196342820044727861425073 [b 61360697144754855629366479224698626416131469113174825309249103424692434637227821374065 [],b 3926666048221423025036121717586397133818540329665826800741604525335680752478927812405763 [],b 416496700904398108877183029975287826708286715104023890143637976721004427603011857227507862143 [b 55487315239699177065313100339665166785767120454576032999753633235995342525393766529122935505361827216348750 []]],b 2761529426398350721811689075981826895130924652900287769392118169527682041375 [b 9477403837440632455201897809186737415181796768019516077261359236662384584431027468372051 [],b 48533900489081829170297733364684275192302598527843944190283628940415558799124127624031785 [],b 494410587408599309453690535575264666606333401250082069054542206850047569114142127502486731 [b 111979557567796472652108815648365693727642479822465550416496059884554364805989471377677733501364188027426875130 []]],b 2285828930510462490952411482028168851677187993022431142698592021165027816435027 [b 5446751670488452735934028768286716108932569797369998618285040632210905536819522174155721943601360426077127503768142 [b 1063507173963057705107748130878149387044252623693575848123737895596882110224266850912996050023227617843025 []],b 516736684151401068835043470915667035705737093839187342882224758991864151107527703652481 [],b 452307502931151840305661525842842362596441162177338660360269779816450322705227627804135 [b 4762688212164919071650629791923598452795705567992266774980948560208981369291264325056775094494054512227520418763 [],b 88514427396497073092246966471950955453251168469078120487285723122166244790783539892176909664627187436250 [],b 11292832725954265163466493049167671780784476596796600266177429222539646549697716946029520214435427467502813 [],b 272156147405073103532209794733688541707534665614107713860593629866530915212571854987600807727153624780 []]],b 5687689435003369063637684118349475186074724837880723325930969527607143582 [b 2011176585493405721016485750739261657129813277192854629597624794461729654727758624031 [],b 182354386764239207281787110152037349148163380915932927429105065422717993027527375864021 [],b 236352668919655615450505638789670391606203177072264204534469962887559050743539627135742680 []],b 393197165184681797646691385646749911529623908566541546382875506831327802514637 [b 30634329269661192888252465429668047248976563312317458950225383837891819318427742653180 [b 595336026900897226717388314480438595535502182811879380515190978504286662795479588816530974154691798627520486713 [],b 245567283004151066531000477334166560551878827992936242549532911657053106766267409408054703456627417863052 [],b 83811705586405320810189209732575809333913268540490457963219956621615721034634030483148233578820960627168374250 [],b 722741294424753539920015568611793661939506791204428310781068667000909966861248489134072439049430627468502713 []],b 516736684151401069150124591531921893077408490184872929300069437521246921385927821650473 [],b 10815139849434988293868626662550495021487704224193182341187919453627619189655731698535039515278658104899527521867340 [b 2579751777770376068575798146873171030116357852598915604465793198460843300880097881746360291170728327758603421 []]],b 1748321731311075820953499881297552586163340257617069596393134905727821650473 [b 370284127635962424388745932622525298899983124662635457977829694680189610227803642571 [],b 882445923910969290812049282835905589653247387558442556247191845077560797427802463517 [b 57322205622111095662616609550535127654102586850634365201270073451523545901343995404611724958527872536041 []],b 20138716966337724270917435934173588108655287046125652519702095232297850719873911027731406825 [],b 30667281545081258119498072497015984123442858338700429903835636171867230560627427721650483 []],b 771617834498689754746010542720905376287958163949221710225407927672041385 [b 226954562354718876807452488582453643726599447958725190128474114689980683441736976327568372041 [],b 800471492065278641790384936785280932053586699636768031586055101692017640007327624031875 [],b 1422982279075181909341312918344197734279053702471972645031618183980814817640186039770927502476831 [b 37411129864492007473012298693608081285620311730635218143264546826577705718015940644885111808622102741127135876240 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_3_69V : checkCert [] 9 2 3 false [69, 48, 12, 3] (decode (List.length [69, 48, 12, 3] : Nat) cert2_3_69T) = true := by decide +kernel
lemma cert2_3_69 : Closed 2 3 false [69, 48, 12, 3] := close cert2_3_69V base

def cert2_3_21T : Tree := b 26358126690118265632362229346345519146556929646598599990527731650482 [b 176737642414646289650378806746578198211522048010213488716381139490227720841563 [b 42076077104270672298118524668866712993375332851117775861844336523602227515497151866982827871305264 [],b 90226282406510804333668320710366319791054505959629684462592792642591569331627714385206 [b 544400813986989301632331077918429168788298895734901591726574295714940733049017440206378112827356182470 []],b 2387303300566985226323079486994494420892071950123332116164005977451394827264427567821430 []],b 3688682410788262018020127990789676745872406772358120091440925920640544227751630284 [b 12799417421785047833473662384332233591886768379247119628038900096911601533698974127824156370 [],b 3777599863557666947590150702308105632978817595507664708922480758364756364927815264307 [b 53286258882618742502268685810258291414186603298215572693713165929730505993830527198617521382627824156370 []],b 1302581994890757431390327744313349109290294151639288170746485114464718702829952140441147870027287650341 []],b 57652336793165312314232680616356536298904840346642866590963917998009827735814062 [b 5230534443845960623637096225223020296344212144073718147209585473350719829860410722439419218001327826503147 [],b 180278145335656912570010876345936429520654855192549684563671719654419440298827741280356 [b 1796401978327363941733699060563263276385859835970904594181836796374168507865827012573574895227725048316 []],b 10905515488761912632513942885219761612799365568552951198160426910295953456795283989664294827417863052 []],b 172537344000096732161053821607190038074803135193258428104640077576857827576803412 [b 860281128060808801543159573016613438011847212709391287739904242916223571121288097450827482073651 [],b 166716798656234085639049961783266684143541427105625882173896178771769612626978233137769423940427648205371 [],b 158993528839642954338018421798212150163711799897309897512955029542188701219727062987025227843027651 [],b 1038543274617414788253508277274354412888577476078621323894204371854159615880064743539627415736082 []],b 504232544597081899232166157990132706039890645370237437068701842466227742803165 [b 6563333950353972530691557497969543997261347225095575898452580425799087243138116427702643581 [],b 30945038021073574141623819143028608710380851150258670887272315255723635538880427175384260 [],b 6083107612019196163687151928537446224100348089926247680540881874580561911348276702027642803175 []],b 901252231151273176605949215610096605452942688513206748141769008262627813056427 [b 50074952185282003304590294698277254816719878111502322904768020703561019255627804625371 [],b 7555011053222979952359375047880131586870229795004238129182441258233344890727853460217 [],b 3949419406806664767028377195691529943067923848692526368332622065231160825685077649827852034716 []],b 112879901078261058069590958169061408643251698104602351974900885926627851630274 [b 370111583051365400748612331507798080515507956915713776288576081268437265227804625371 [],b 718326406688769216825996836654868577453236701535274597798226949005518508164327871346250 [b 4319617925290593224140316301896258666645945365430685439591356722458282294825236021855191176827825640317 []],b 36814903670356616191112474623633277841859555930607736056849934387496502241072401227841206753 [],b 63362396753971618115987317767865363307953375820575946808539195228134184445115507627751630284 []],b 118151068921648238496807895692065740554971444389185466530988185392812627427853612074 [b 620309589509688163139539231923308779418716376528874898369396016626229061188810929015627286750341 [],b 5899818099624316777737556959808150302624823057216828964611362532235429254888576427856312704 [b 1010898409367202430660471426202596871544116564171297083658586965235374869967427231873160833704927370461582 []],b 365949228791843661931894581896716470428076005180607825463099355132891142059140319242632567996484427287650341 []],b 3520161566296344875593105274741435364744679640980450835719992115127503417682 [b 20124882307619176336425993954421002350583186715547449179322137173951461010772544427437681250 [],b 1382969152007527186959618481937715968397828760346996209802779476731735836922865543571605261227734158620 [],b 628997601415267359487658854400622522539780472056666098829339467857380953151966027574062183 [],b 2077084954079928626816270952816910293352828716176138327012121224893599071355708855095527518462073 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_3_21V : checkCert [] 9 2 3 false [21, 48, 12, 3] (decode (List.length [21, 48, 12, 3] : Nat) cert2_3_21T) = true := by decide +kernel
lemma cert2_3_21 : Closed 2 3 false [21, 48, 12, 3] := close cert2_3_21V base

def cert2_2_freeT : Tree := b 15758579218511524125115775380120560713824 [b 33983655296146359248756460607920624318075 [b 167273666930202104689985770534057436220630278154 [b 28594369338796130807596314887849593228768220621837504 []],b 55920652396470774582798619236885988267320614827530 []],b 1008348496517273977649377008471720750314286 [b 56646818135984074796449654561312782820654817203 [],b 231897986094994329122733239532602694510820608743152 [],b 56706837964732730547172647620998811620645708312 []],b 216143561417924349621875428390320870531246 [b 58067902946400977096591796674485921614820758162043 [],b 14494384311066320976968393808732706165720680731245 [],b 7080852266998005937379710536939163620645708312 []],b 10171071928389845025549374401720602153874 [b 7391378507023754530959743563231433016168420764508213 [],b 59131028056190036254191392454314542399701220846507213 []],b 33827841784421928495190848140720507136284 [b 10519551607715561135190916422134492920503162874 [b 1240671905962614690039703012415200094259367183320465038172 []],b 833583744316243208262085018063157058520578306214 []],b 105753273113662984414025759603120785312604 [b 7071091647716134536832134127256459931620378640512 [],b 5632596130663252980317459598016935720578306214 []],b 1008338026631067285252658549551320812503764 [b 13405577756935138996137921746306878139620865703412 [],b 26811155603265992285892241351431477915620476513820 []],b 252611973150233136377644936844720876025134 [b 67091661711235732905275033028326520826307154 [],b 27071633407053890336878977337033800420468273051 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_freeV : checkCert [] 9 2 2 true [12, 3] (decode (List.length [12, 3] : Nat) cert2_2_freeT) = true := by decide +kernel
lemma cert2_2_free : Closed 2 2 true [12, 3] := close cert2_2_freeV base

def cert2_2_112_1T : Tree := b 5674900728616796804960251422628289706843590325311927475612083 [b 132635746108628090370523153740633783720393035648196674966800740003571327247685031 [b 1544153755460386297262341801577664012586198804241302771542495484268610731671719227820631754 []],b 1051903708759456790050971323027155255040576909673530671370785208227283450671 [b 1192484773908023955992297241358057257642797228112624973334354391589109856868880869648327678035412 [],b 118152123210780016070280772740420806799009611765639284195204390430586471456794727743658120 [],b 202393532030467720929485617090450110263815191394650239620337913673231371523905125242027643508712 []],b 1963290293719568867524767982450101736812384978997506248819127761502483 [b 31605544366867068665659760197572459609871539623465251778112748455673619943101727354206781 []],b 6519286557648771777652345684901853934486734919593872575757587666721927825761403 [b 1488882022745259437346176603697350569902373907774392059080140386483005308127457602813 [b 55252314328408143585467259803949428041941985082375246884547757924158014269798389856992317874740165027746250831 []],b 445037506303881787294964658826337586581997882628629650861463332098368670991327406752183 []],b 539664987830594117009814489586352559779954359622709016527073153033824427821603745 [b 981791958658987163802298777150848657579273001113283146010811453025752914697703227803152476 [b 6525218498347751286336720430051592226183014140109275906842927751913946991911802404552817898827685134720 []]],b 1672323903690154261241745879232128528579091524184283642902152327815607243 [b 3018221106452087269792231333361342279232960546943838694361387577671216702744895661227843071256 [b 60102579563861946629869021303199662864645159001517370703441984869769495194255609457323827735684021 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_112_1V : checkCert [] 9 2 2 false [199, 112, 12, 3] (decode (List.length [199, 112, 12, 3] : Nat) cert2_2_112_1T) = true := by decide +kernel
lemma cert2_2_112_1 : Closed 2 2 false [199, 112, 12, 3] := close cert2_2_112_1V base

def cert2_2_112_2T : Tree := b 447883080629673028812602804094046413583002201883700527846350271 [b 2906251733005929164592023447490791443272231251585084794291172103527830524671 [b 111392493030297332874213688278075192459730171012715326536137159351945565303578266427821340675 [b 9690293327959430967375413801681242180292058182704300779523163131446248387294623837990392447727011294727713840562 []]],b 558916987133608515260884573996690921427003397063271134494802733227857203416 [b 1268829509392722238749943393225536113680314216617229416427257999953418740341999027836407512 []],b 6304266790406402030747063295729288768981266369250013011404727805126473 [b 11513723322490429655377662678504345525552400296022507691710019887222776327528627840372156 [b 687229747830760228221758082684328890868060907011737676782559904197413558099458197277207325013627824756130 []]],b 209951021597215006872031192022030591741170657769412648839003277227812075364 [b 1252039003460445821968209352522864489215017308325276296722984616339037276768333627827051436 []],b 26931779070006006303260264169555959779032049150069201763803676296194527864152703 [b 2829891917415614490835110738280263015937638708266564206685012760267801400427485631270 []],b 17287407731604826823696863556056043822341624689367078811956122432085427827605431 [b 32795205621087860007898341792751113516776221135708919764434301493634799835660914377405727607834521 []],b 223783821692847979054537399069780306131610627654597250782722981852127152467380 [b 84951542537485854889954828376839259447435013271650319825216381541742554257874027143658720 [],b 43218332740311381416534494935627169601667554290081420495633310265105247950322009660960631027478316052 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_112_2V : checkCert [] 9 2 2 false [231, 112, 12, 3] (decode (List.length [231, 112, 12, 3] : Nat) cert2_2_112_2T) = true := by decide +kernel
lemma cert2_2_112_2 : Closed 2 2 false [231, 112, 12, 3] := close cert2_2_112_2V base

def cert2_2_112_3T : Tree := b 1926843250179180891515656966190929201778460435629257827748120536 [b 55845809357240914002202685630209817360769008438490789625680467263927742650831 [b 59899912942508928906998064610254272321663322850657180108676382343944273946427217863540 [],b 7851575088525077758728704200827213903155216863146169611421428213610011945075162727174528360 []],b 481351950359185976028350608173643392924945661447155282741005302701227537021684 [b 9274079202745988156931867427170635806256125552825568434794529720623566771005327572463180 []],b 227554070518941265637286634799193983268324460791663924552819212727752461830 [b 730610850826450258068802755713573007628969828369454692815189821207541506227605382471 [],b 115315478314407338750244188318906708282398158851849595836595291428691138214627173628540 []],b 28897385111543086694067365142673418791506136006785856744346181121956327143528670 [b 22738933719969188910095437346008370161239930163637196132688850230850109522027764053182 []],b 28107939034810698402026156269449025871533871417128036835560416788327143528670 [b 1039000996524781361112123837519012515012267962497660186913575142935867249309193028280427430865721 []],b 901763949587494003931762714432193609035028820675212289753229751244727183426750 [b 1513499154966861533256559639477773506036477646107362996199474363753050457584716927746312805 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_112_3V : checkCert [] 9 2 2 false [503, 112, 12, 3] (decode (List.length [503, 112, 12, 3] : Nat) cert2_2_112_3T) = true := by decide +kernel
lemma cert2_2_112_3 : Closed 2 2 false [503, 112, 12, 3] := close cert2_2_112_3V base

def cert2_2_112_4T : Tree := b 25541988304999551052540439728934525683127676179325610390527713504682 [b 5951683759127929207590573613698974488330288868007244924090252727702164385 [b 12755951915665568837141136244332882314049005969370107703317507352954106684016927748615302 [b 219587086570536113382202719976285068311929376315139646092147492820549761250682022864488160622324527845036271 []]],b 855323662551500121931958720665126612802406650734368921786570336427731402865 [b 754485802251013361702292184204453034341085632263006431457649951951898342997185653827752180364 [b 242732787963186549424053778861126445918508616043648773336720978239415014851351778847376333627821754360 []]],b 85823238712803033163308978954549657544497134978622431477448846637805027741503682 [b 48409620084623198175827020659938230550486799745144308829850375053727134627726504813 []],b 335246005331822691468291664412979955287940758727296030442745098579427157436280 [b 795266207380028643652356509763887995455828742555126958384722885457418066322733329927756820341 []],b 5657955640880218017245123625362330987243261881249538637202597683626227856042173 [b 516492262701612679486013410647882401189868642984919337974981500060824895313415906383590827831425706 [],b 382616919872188003375309611928710006157689949056683171231548676398735014627162745380 []],b 855324807294382300205427498478531106399942654011686469278317766827831502764 [b 104750340482612957917052276740969172313613163002613989247992241011974618304803473946427802143675 [b 243170774427775169858768659439249043864691647242853252260634690625723696972609453931049441346812696925035427802463715 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_112_4V : checkCert [] 9 2 2 false [69, 112, 12, 3] (decode (List.length [69, 112, 12, 3] : Nat) cert2_2_112_4T) = true := by decide +kernel
lemma cert2_2_112_4 : Closed 2 2 false [69, 112, 12, 3] := close cert2_2_112_4V base

def cert2_2_112_5T : Tree := b 25541988304999341846941255975388433951349236310321726256127730524681 [b 855323662551500121931958720665126612802406650734368921786570336427730412865 [b 833178138918222786214145259622584863499399213915092093619895354164538221811779527756028314 [b 407811595632689800619575192533468998448126394177154478735986536123054711077287597181252538227826475031 []]],b 10616276529912292017983993506617082875641540930615836020640522273927726438051 [b 13332043249131742006822502864546499253714074507658849538839143647825002621179870727756318024 [b 81618285168311175998909443059247610627419078945449586336196387941313553437125508675573283827138756240 []]],b 171646354010235498900935633076023139541639803063486603959102166665965027753420681 [b 379629085891471560094000767013500696992220530423434690620381098430465100753510827865703412 []],b 204588002958742200921500852935062346397768974758215234135267562842027617203485 [b 6099600547679842802866841677367298273109534168993182988517324915743069068659627865703412 []],b 5910700058933305701769459766640322968565728776276656138862454396125127865240371 [b 288466651085369712554701082133073548678281659632220410452989232192918662775575476027703142685 [],b 30226378705397112371138237906712464777475945678785403330947181234758263172397593827813704526 []],b 1710647731458244958883231297716333408318489390061582290271078803427830524671 [b 104738483304828129451089238395206113416740105804062945370273979968195394174435786061627821340675 [b 1211310441350938918195780827028886620303390900540332600537807941058714034908744451238937419934991632327713840562 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_112_5V : checkCert [] 9 2 2 false [70, 112, 12, 3] (decode (List.length [70, 112, 12, 3] : Nat) cert2_2_112_5T) = true := by decide +kernel
lemma cert2_2_112_5 : Closed 2 2 false [70, 112, 12, 3] := close cert2_2_112_5V base

def cert2_2_112_6T : Tree := b 998665890773376120410743268710129065845310632765554653927821536470 [b 35098500150130074138364675673273754327001705521683973950454328740243627821603745 [b 507123899060154999358954604206567414303902511468178049818182652571104156878490855227803152476 [b 6531585789926698171948608672466215437765842815127552875738637177857814643989202819402695510827685134720 []]],b 267750175012149735058969839960493544198384526753308304143063381427821635470 [b 63390487735888724657317965120833448462889403243845663523393855410000756145926976827803162475 [b 13698354145085590747067389192916138993046606103893384745219981814022954992723348512881674813178736427865204173 []]],b 56301110075694282934482880533884211117857095083188183502563506926727834715062 [b 18307600750706004848080841096833142680784675767261854742626880392338635049162206027248576130 []],b 230542650994487673042865238092473812317736512238400204792125982288319927370416852 [b 4729495382185532188177366081526180108094628179900318380104752764487329354614657025139327376814052 []],b 23020204134316464984460199944744831491588223491526316280430586251533724227854360271 [b 8396939588544455423795917698866713921021483238626417890348914009878186827720615834 [],b 2028547230988656083851852194780283939514706649066241120798763451804375264607145246527406571382 []],b 561505420179702355584416683515075199386004714758290856323394460679366827712530846 [b 1135780902144327069367104446483282845306893927041408408143729799559784898747409727758416203 [b 9919627323663271607538975503120445467274030865201881508716624930898445636007350179274770907702869161660127820354761 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_112_6V : checkCert [] 9 2 2 false [102, 112, 12, 3] (decode (List.length [102, 112, 12, 3] : Nat) cert2_2_112_6T) = true := by decide +kernel
lemma cert2_2_112_6 : Closed 2 2 false [102, 112, 12, 3] := close cert2_2_112_6V base

def cert2_2_112_7T : Tree := b 7166202057823724602876081731151026900811974406172369327764053182 [b 67304380265429173250742622738394755934174805641645588369427591527703516482 [b 70210446975887395440338590051122164485093331867604391687750784072391864579512127758436021 [b 13387254794022807265450105191443361567671543329660845751072656979315223634607728811707558229289294355535434727741382650 []]],b 2603902179487896126063789088337820475692567286010721672962086327746031825 [b 37001505624696791315352505161552613512659131896220705527207634897925606947362227768031524 []],b 3378106068978559580267281794738678902621419298786288408255948727731254086 [b 104135698576636635327340213104188503465671276817628643421598076964874899401796427745218036 [b 38295673112787383876616126444553376179774892762230421996755914061341904726438986752457563506667009627705382641 []]],b 104974112188720221218474318320079425221552835890473095118091814827721385046 [b 8142817045832232963506001899458894784047536711582203733871339933196833922730827381754062 []],b 861816764404186034415100462372818490519412299903833825966824095079836127746251830 [b 2898565278776826903184574433854737393627047508937941349078285785717722647824327756248130 []],b 68434461660202173462310502792889324708355425214676268207489297953927807534216 [b 1296487602832857178011694949400972439319031473825518767069344826273462697969423151591227713805246 []],b 4328301209158659203044096215075353147457514569151515479242909552634027807342516 [b 94980464098053653407641566117796697005261714543254100055095360691341735926165214827506247183 [],b 52886700030187472378445217781566015156399909364490078940065477219756031507800211717226616427506247183 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_112_7V : checkCert [] 9 2 2 false [306, 112, 12, 3] (decode (List.length [306, 112, 12, 3] : Nat) cert2_2_112_7T) = true := by decide +kernel
lemma cert2_2_112_7 : Closed 2 2 false [306, 112, 12, 3] := close cert2_2_112_7V base

def cert2_2_112T : Tree := b 18203132445165972279249651836318411917628486182327845162073 [b 298184103158975884320532482302259727349393910691720327837506124 [b 120216465459450263674414123036821178252989730692219308675395827807536214 [b 7104039150508486526331282329314797811974828451464622840443127744241508991594871027728650431 []],b 1029700691970481245867813595840373027615595644904592811184602027815203476 [b 144583521605875882194204338346184128377103953542210992494196301466886998541227283165740 []],b 8972212205505833192086953468937022111225351196524169649117593463527718635402 [b 8004155456358319599252133982287145671486126206995528776205628868575536386825834260127621837504 []],b 680131773781552322258721620151299447497363371298430558887727203675841 [b 4824954670561587331765757206604339401532063052130643990241578927996006747968427612543780 []]],b 5674891808267674988995070990057465438910819614988727574630281 [b 431990494598391963075338885270972572727919577654122478853530680227138246750 [b 20261836581199474886830708854962135046609072385196695961635417507904290319676886827562831704 []],b 131827203226280805142301073165753671630371706135490760777749727284365071 [b 191997711201560117474435640927975250146797696283066840147443892874313381887439427450637821 [],b 230847306274091627626951611052245419471124934264438984437528357348763299034727850467213 [],b 10556114731668512639914944260903355687165760742783656881464890971192567127142566597483327762134580 []],b 1963289992029093381493132962447038679982971933259222834598327763420581 [b 724048522054702823992698543481530219143691353601060094053452161884326527864203715 []],b 11895417280618116039257719683232905430730951651578094237032532393313927804763521 [b 3192582921823898814447214201560341322644875373109311127143911297293900764905027725630841 [b 9269790841139806766270245702155082888164178401633174707973957754561772800307476314556664972332842634111220024579527834156720 []],b 8451419054983429856897032697220688975129159108277092746156554769748007023477727526740381 []],b 1016945060137900632927644498621536511394372527036648505225966727830264751 [b 52079287594057104165678599761240188192398084185308976906847356006266784630032327845317026 [b 694286799311875463156649247543671635919822301287520396662310894950016490219329078718854528065297789927827051436 []]],b 1713972158772670045310722013513512317821105843798095168093789132727813046275 [b 63204450221610620305071350475182172133241158005155136743206716618951552121474388404027831250476 [b 2769524249579763858430904350983425739694637635247880855919301669138799671808323572700050586694373857611837227861524703 []]]],b 298184103159026926675055392427424968921280757344955527807526314 [b 3846926894702408241175395085460569287987133366433681388251869427827506134 [b 776285049778733878881847988462103360353875853684410369293184609053169552627186572430 []],b 6156901571578424704291131590191845045629022120468210939289313327742503186 [b 18557318403096966931199045216942369556965348843349822558449631730544188402355627851674203 []],b 123102460271693762339430107657058739108203249838913928083974877427827506134 [b 6068147239067097493541995341564225017566572842801870280931917062122036327186572430 []],b 12086242310607862719567128493965871358352929438343510626047927378540621 [b 376960148830030019079725623110665579874816621598264247505349419012074413734827415362780 []]],b 18607384607101508774932326498569834106719828372073827813042675 [b 829233650203830210789561536851920320750344376760825439868204161327302657481 [b 2398180785226996491317686826158238818471740146012627948914878097386086974136171482612527806745213 [],b 72266836076984455968358666386294972868766803241713476458401349277251923831627827650431 []],b 80039338219692118227700427850260833045386247519033984990019527840562731 [b 1491207686899781074589815425514890522341261151844657934987001584503500174190318727845736120 [],b 817405543664779196486593575581496873229552361343871315294279384185394458427720341586 []],b 2557665262904255938078237181144465280050463381559903566339532927851642073 [b 735949223319246983549095603926993019171113798078575046033482404952241198756527730648521 [],b 3698689035340736631400092246887939030483017144713425996240429052148885190886326483215527834750612 []],b 7041408357008955094316892396133398942511245156860944322003026777527534160872 [b 1492743185281623305207812271860903182582358602538825964375228361972886764202827726804531 [],b 977102229756627749962997776187008620788244935178929309811999560882704395121515327852406713 []],b 35766153037401616369649110280903376092914974103297925312046344038527857624031 [b 14760373113983195661535034416611355320018734361478518237068538648242197034368227502463871 []]],c,c,c,c,c,c,b 8577676197852228059493380085906413593526001394184024644327718625304 [b 2274154408991999451533716031287616312950144023673363597522191606408627728615034 [b 4732464905143956495790372842703259133200162823641616950477766005925394324335327138246750 []],b 4209463967167838668565095149310979503262115104516467972324842927841520376 [b 3039785017867082343614828514186086934884177610035385694438713852766960580693827845213670 []],b 2153646734237787752913644144871561792738557665524843337671468577127837516420 [b 119317461176294853220787026817460011940424621386051538747409330207240786002127138246750 []],b 3478676925468163622042524607411981296581748968523975094345881527374681502 [b 12133580147253356709677719018822180482539606482013003341605617492226572671442127468253071 []]],c]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_112V : checkCert [[199, 112, 12, 3], [231, 112, 12, 3], [503, 112, 12, 3], [69, 112, 12, 3], [70, 112, 12, 3], [102, 112, 12, 3], [306, 112, 12, 3]] 9 2 2 false [112, 12, 3] (decode (List.length [112, 12, 3] : Nat) cert2_2_112T) = true := by decide +kernel
lemma cert2_2_112 : Closed 2 2 false [112, 12, 3] := close cert2_2_112V (add cert2_2_112_1 (add cert2_2_112_2 (add cert2_2_112_3 (add cert2_2_112_4 (add cert2_2_112_5 (add cert2_2_112_6 (add cert2_2_112_7 base)))))))

def cert2_2_49_1T : Tree := b 7355977810501721507638405739151036738402430753670782628527502613874 [b 372712287969188609810894470096807569775013677853847596493247527436727570413862 [b 182432588854937491082763182086246105910253175253239809337072358764802107426627524081673 []],b 5355281307306704486995248045031483945265576788098876494231400412426727526384170 [b 5821151830328139618070665166970214010112815171777343322237037472845424545417027420517683 []],b 369272611982109725311419806284903167052821908589785962093385774708327245386170 [b 32743625587834052534702596249534131320406219790790223701347071710570117250906181089927760854213 [],b 31553838165813383303763033928034098017070293383112673565902978870042172567417528334727461587203 [],b 154179852477761710416524783920131566446419473469810716419374694557982903740127712058463 []],b 2570946726910139307195353531070181541733005004961844398105715627762135480 [b 46338847468347249657845262912271876265693275753088984604512907977023694127460317582 [],b 11361107008672651702996051747031424287858111894540840440027173132227222030127530816742 [],b 1471975534486626711893552912794514509549864939643404663576833526479911040227420517683 []],b 2570946726910139307195353531070181541733005004961844398105715627763124580 [b 1773188448900988885087286298239656007826452720129984695333717483154881311493511027762485031 [],b 797255711250141349788214271915353728033332368449058079607246187623737524634427736241580 [],b 4452027735898036309700783765192118936603042987205345358353494041561719391347327582170643 []],b 59665310060617366382881777038840379628802968408018891237249815075327734085162 [b 46787024116440007204688160718243242520089396087064780433593188794118258771676127420517683 []],b 1380266544832871881673631550751143309546172341688990178174112364329596227463027851 [b 2466814191214948725315494849858474344830631742558394386923765968515314173773627831702465 [],b 80834696090917705760116128214503174138767687443659899930672523753535907482317735727712058463 [],b 154181736749792843982661974593903197711512538025187269256300744725570556441827731408625 []],b 42843296024339111501778756294270483584016742475419280569438116539618627367250841 [b 602385923183478364152805857323952170102519548978136344159198536753040656627872536041 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_49_1V : checkCert [] 9 2 2 false [447, 49, 12, 3] (decode (List.length [447, 49, 12, 3] : Nat) cert2_2_49_1T) = true := by decide +kernel
lemma cert2_2_49_1 : Closed 2 2 false [447, 49, 12, 3] := close cert2_2_49_1V base

def cert2_2_49_2T : Tree := b 60960595085969957757178168186967228654857679415927527783560421 [b 1585028942949065708875163076467232770311389313756890879773357472427813602457 [b 1585587392896497801266040968985997206926461019409598880346095633226961827853460217 [b 5102342342096381924408638973118036847329734886945290131227196682816154778774381340465037908427561478302 []]],b 6348144940941579134861273172856878985265575198752503662045808224427803162745 [b 10112235804691501714570482927451857574325519011059960506356064214005743653268311527873125460 [],b 1560485280951537716692086965235364891935257299381449194450965373913900907197300527456083172 [],b 76756834264622968193129069888785593672409555057461564397117820054041273703227871364250 [],b 4713358156878380640607926523601058966613902813415958485313357683618170641127227837206415 []],b 6748552853978723573497867798496270865389064221203380171636700127753408261 [b 8835910245469005827372288657528416043268207501322649124889534152826653354227762804351 [],b 19657910912501166714623587600952838405830707691868959465491466397775972794640627762804351 []],b 2340496112605098140766803990102914801637193508618424284397025804577723827386507142 [b 19631866056339165506941880996707302358363437424668365834717876041804273947921227387506142 []],b 35133426460520472470249446369316962514519164387862979446799427724560381 [b 612174735842332598864663974412307897576318145197675653567805001052943557991227871364250 [],b 16077760438806850197481521353283341879784822934237881405570408910872523955431161927860745213 [],b 84800739085737992471674444676940646124196062049513475948114969088176167239515320790786627825061734 [],b 892495660674072333361367398366006335074339898959529543360182086354291158334532427183756420 []],b 8366202148240038846614422233797172464383788108359552764470849327873502164 [b 1500588841381246342447846101504961269415519816312327241117246800757765557406827564021783 [b 1491952374902025942081716423746982730091487393342792462876825933115675239998433340115645257536291772027615738024 [],b 6362238522029936567781253891256907101058449262548050897978360292399146010097182856827658137240 []],b 2192170022491904293556668752899350966977087839878763947423260365116724958027870531246 [],b 1252140624549953138788104610506566497279012266685583771246221157966129583785088827873125460 []],b 3541455660785763684073735927715554517816380996900888416160280181827624570381 [b 51613496359379989988115105489642085484374831221492882197994306868378242627207453681 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_49_2V : checkCert [] 9 2 2 false [297, 49, 12, 3] (decode (List.length [297, 49, 12, 3] : Nat) cert2_2_49_2T) = true := by decide +kernel
lemma cert2_2_49_2 : Closed 2 2 false [297, 49, 12, 3] := close cert2_2_49_2V base

def cert2_2_49_3T : Tree := b 9888127441872954387733212417740490812285300336754687927863024157 [b 81879811733922420971204959378113470803324050306904315162291955627678315204 [b 300745026292219712105441349634166298219886685546940726955465382733563792008927371804652 []],b 96052414431796597857048628925884299060480567176173794115840427671583420 [b 45706482332027356580532349359031627040047363388213273414020778667343074124927873024156 [],b 195287370980192928195212056491849894491087833868352809690632870898260128309732007255727704358621 []],b 201749549026654297201276992277551994404571566479662352510109226027727305846712 [b 15751230359479090065383424389258842068180320720210270991602885654330111867927200730027512784360 [],b 52370154033930754667179917706832630121084963878152626898085633552896602958372816333143727570813624 [],b 549628858664882997115713136326007506698254353903165807846032943015494326769027572430681 [],b 15030312378401047016136978036616396748483515020039940739534859086984377786125227512784360 []],b 1380267861237773235619673264643905980257211446602696312429990397704725727482037651 [b 4800379302504328342215732665758640778518931700966405754072729016120004836134651652327627180435 [],b 215070291322705750115174171544173076096868789114331229246049081298102691543428593697227378064251 [],b 383637903008128261303377253050253550310628622781492809834088485159083345552827780641253 []],b 480905373882910777240373395087372384921025204665672936991663327870534621 [b 23257508964749080883930752582807386189262610142622251563951242829934225827850347612 [],b 1256408194629044577458802739728873252094481951625077374968379693105434989306023227841263570 [],b 26253697650759532836283697337770100807747587552705475844257181980202353193709312827860371254 [],b 80470039641432430004800996309596269122818596078703920571340404312385710242844002434527243068571 []],b 15757016035260878252025896874396801579660429251673666574641179357427738604251 [b 12577216734321289001836268935813509675503890471568065679897638142846035224314827780645213 []],b 706194342539560823573855885021394488161205817713104440871184627854306217 [b 1213105998146622350130456544411087278528377722297021994705021631552838279559416127482037651 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_49_3V : checkCert [] 9 2 2 false [265, 49, 12, 3] (decode (List.length [265, 49, 12, 3] : Nat) cert2_2_49_3T) = true := by decide +kernel
lemma cert2_2_49_3 : Closed 2 2 false [265, 49, 12, 3] := close cert2_2_49_3V base

def cert2_2_49_4T : Tree := b 9888127441872954387733212417740490812285300336754687927872035146 [b 6708658047085836960537630105072640208179264518293562531368819627713620485 [b 97576649213766690872491361503243321979913452952463756408180939398319392597671527580673412 []],b 1307184587362345294404650335305582634091305905437585731032529856427768251430 [b 19318442292389039443275867106840946151002881539874314305894148002366560805428027768241530 [],b 14219023578315658918068864772435070556166262657160841731225896142879162827758062134 []],b 4715825728896196504988876271677905817949591013582884009225490964061862627316784520 [b 350272063474795712839734119016565089189337254847246473548033647466184571647565937997627317428650 [],b 89062128327580737377050589714439079694728748646973790051421784097414180781188377199418706074427867251340 [],b 10123988505337825252774418250232944465232254562880407030778767929313526206612590727187346520 [],b 1105585961755635808789542226707339649405234623682505780946772497904116575014805564247596442027357486021 []],b 1380267861237773235619673264643905980257211446602696312429990397704725727583026741 [b 84348647536132243503710874621437862541684307569759006672124913180090939476458742275279327678042135 [],b 6095675319556188376823698986745130025091253078723598296933846297813572193552327645387021 [],b 4035093131665395730256621107636650617547172421613414197927845427361394908057550544614827431568072 []],b 1065652679968886201620822362667402286447932567953517013261227713620584 [b 1969087249460197685519328135520509465192229595875132511730881956920869977164212078127143782650 [],b 628480012904159875794370490143369961854173371376466839989524790468549951739785727847130562 [],b 18388290901299196832523413045728561595362027612081455620745935655708800063125927227473162850 [],b 6641528692690073730743823240190454748616152604286568856203419105657997243336747427826503147 []],b 15757016035260878252025896874396801579660429251673666574641179357427628705341 [b 49649829507607368111287145172181752859485920792613256557961937475774666087227681275340 []],b 706194342539560823573855885021394488161205817713104440871184627845207316 [b 399468491003344489129042626370126775792651692436106712905312892222841189698755012927548620371 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_49_4V : checkCert [] 9 2 2 false [261, 49, 12, 3] (decode (List.length [261, 49, 12, 3] : Nat) cert2_2_49_4T) = true := by decide +kernel
lemma cert2_2_49_4 : Closed 2 2 false [261, 49, 12, 3] := close cert2_2_49_4V base

def cert2_2_49_5T : Tree := b 2451900950396606169712995951159004629984504755832181823927685720341 [b 450907979193418533511446169875821711719946100477723341160633298678650297727602547381 [],b 49903393302148816500850108199268316608749825259314402243079475627673820415 [b 47679233537723963978674054981545403305273928268155589043352810908785706319227752927850241367 []],b 12928962380462404195762087195663927820844459346396409220390226822413227168352470 [b 1860255009859997496768655009547097949018615064095294155530448287677557912637953132887527618472530 []],b 437108541932959371096465262424452713196645871539393138393527648502173 [b 188114710988532716310971730632465354174665021259799332081356306448454573465727605874312 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_49_5V : checkCert [] 9 2 2 false [391, 49, 12, 3] (decode (List.length [391, 49, 12, 3] : Nat) cert2_2_49_5T) = true := by decide +kernel
lemma cert2_2_49_5 : Closed 2 2 false [391, 49, 12, 3] := close cert2_2_49_5V base

def cert2_2_49_6T : Tree := b 76620252757916345396891563229464052063454200027398126727785124306 [b 93005091044116079622291445945242901794906275920570696339481527712084356 [b 95272702183516229085057653348160933114956588406389426747032944975468249727712043856 [b 332924546900670292578631857846509971773199132588312535878272839069107285137485321358827712435860 []]],b 12774279223614875480857924865850702081062421387670420505239764313527703512486 [b 7924052197237136529761129792690484152159374601511875771713000481053430279632610627620418735 []],b 99008200031795310524016416248377201097770400985089055849054771127783150246 [b 27928165414271755018680434063146858330218492664646226178028315023931524477043627370584162 []],b 106903373162155841472923128521949731700578324382652145794994989027630257481 [b 69321421093250415689573628270142866205239255891692063471323896217781691893005927678314025 [b 27370843737409780384305946872956656591363071869690028122582588058449464024551620261708468507227268314750 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_49_6V : checkCert [] 9 2 2 false [262, 49, 12, 3] (decode (List.length [262, 49, 12, 3] : Nat) cert2_2_49_6T) = true := by decide +kernel
lemma cert2_2_49_6 : Closed 2 2 false [262, 49, 12, 3] := close cert2_2_49_6V base

def cert2_2_49_7T : Tree := b 297079150858260185808817016754120473963171548919053027678241305 [b 17524050374157700088495761990760312968015635466096260431977335527386407512 [b 2922664912934271347649809295289648043747023486041221398848560127384910665027851204376 []],b 280902907506663467072834921030672891590525426296331311025096720327874153026 [b 1224751643999231739395139454215903462928852009840210538325454132965566815642427674182035 []],b 3086701247651666671296667554833764497896366872220231515281321588527672851430 [b 978252788684705842007061085163408908075660839024888955900529714003828391727682417350 [],b 52254460810786465704606972166634217991529149980767452854224737761379845423934158127340618572 []],b 140099553121706609632996967896658951712970903577715900866137870611627836147052 [],b 22271548866138896864077800002764866583341054663323935897906803327650382471 [b 6510935745463133846852621589801294089789043069305114666569713627920044323633298872040901327470258631 []],b 170709018637595976544037167923165103378971666539449178621301024427872413056 [b 2899384278176916477308291502804704466105043075210027125675521063770427746312805 [],b 30849424547106001140213116998922592639481446299098897587856555304807830677854824627836407512 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_49_7V : checkCert [] 9 2 2 false [390, 49, 12, 3] (decode (List.length [390, 49, 12, 3] : Nat) cert2_2_49_7T) = true := by decide +kernel
lemma cert2_2_49_7 : Closed 2 2 false [390, 49, 12, 3] := close cert2_2_49_7V base

def cert2_2_49_8T : Tree := b 76620252757916345396891563229464052063454200027398126727874125306 [b 106903373162155307023910003180005489408808829588282823926905235427830256471 [b 6097452938921322218116353276391479981818033464203550869230121974117826677727812053746 [b 7437272619227984648594434215374157478166194806093307219561601334018759879634828963571327367154802 []]],b 3193569805903718870214481216462675519948354835304905556986602431927803412576 [b 53357774772372941876292352867918074648915552194926413079423924365207248392729548105027207453681 []],b 670518875801409883950151080920379167581669704492448943329230521613227681342075 [b 1056317447744499374982472298363674362807440438341706210316405131299539347422820493627867521340 []],b 90608821005477493784969195622597620589156864680023868418636727617024853 [b 759396434091384011385703398770889614680997878108695582162675849738625438519727645708312 [b 53070619824644022090937593126160380020508367898608430404697055473731073289761497934520542027187346520 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_49_8V : checkCert [] 9 2 2 false [134, 49, 12, 3] (decode (List.length [134, 49, 12, 3] : Nat) cert2_2_49_8T) = true := by decide +kernel
lemma cert2_2_49_8 : Closed 2 2 false [134, 49, 12, 3] := close cert2_2_49_8V base

def cert2_2_49T : Tree := b 9134385210981485301501242356971315584172236388927712803546 [b 842732997380017683405100899251518038007002681781121843127802431567 [b 110774606741795297160798353918603253645122646807176766800075125827820537641 [b 363286022149967523867148577903605134401201451072808567756290935396191025575727854607213 [b 28996535734375765419875456415374370997940580084510010210474449028335100788797549764817657024923113378037727470536812 []]],b 5356233940916354727597515873772346980356667104848482256579895343526827871253064 [b 181685099527431973222488395759737622407681186089130753239436154088888534153027460317582 []],b 686923251909238586853511974052232613471027987619909189445730787898281027874215306 [b 74507320232768802870103489883428735217067211315966466891546446281669873984827715638420 []],b 660937778897335309570881923582718573218401019836714499610681769027854260317 [b 94471884255499692814937399057798133827896111402428052636203394504568327813227814025637 [b 913445283988145217865236217003267058265572087509608565492147894390229463525136896227713452680 []]]],b 74824784225031220029442086775778934094835407344703927765830241 [b 1720077435277621155375471352791868348279209636308452214767478731091327703548261 [],b 1052388197586813652801137468485719398996644103333104685955584427782630415 [b 4704308950068302913173633594251137146675054339381346133327531838482798573593242927725308146 []],b 98553742050166618494331307271826787811760539472392075949173978027178253460 [b 256651094107843117225088582070829772876122195531233163212177844539978039420825357627627158043 []],b 47603482702625280061857704923437348167728821537990332121527785630241 [b 8230746146454672348572359254453974868443167520960916646451675057998314317405722427438167250 []]],b 3669056906039695741635782274463586634500245491830522532527305746821 [b 18489575857097525401385738351578995403536486775590635266340328184337327358041762 [b 5457192354836444842000673824677639112578353834094720688992140430391830075380996890758415327865240731 []],b 84246365173997378094424392148985417865221729488385072905071391040427873124560 [b 339130849534643891520309635895072016292359126919041479600115467358660817751669931960896827867521340 [],b 315840175507763996641156030047207422559540943928443893580618844124856249044309727865240731 [],b 78960075919856594024494106828301433245294831354567665307853837775831083270210627865240731 []],b 81716440811101991961355343739404549425697063798858877849385012327837246051 [b 40427986732780023349597622212400865088010868161376285151516600386102358112903921127136875420 []],b 6856737599283511603028855714225276442192812200105510344379729927527670845312 [b 78918792726009977049176272819861888485007008549892959673434671109710618106718927516024783 [],b 72640144768733965335779099792236138722746062127489947063384643150083662581390379627573082614 [],b 2343579337041838510564498683151915004811629540560501873531052325403514842399130932327638170425 []],b 336985456600016314999325677979319371660022124260532719927494854473027572036841 [b 41371220650965000073884870226878189371494662342462772416536635702526118596604884458927821403576 [],b 139670217115504709708470018239907826610563143730674660941261463794589909035627825740361 [],b 2334142816698419734698917226982331410844521582480304868247697661963260351125268546627364521870 []],b 16266801337882389443859455231532073539041977845645650344459237254827538627140 [b 44586708657483592732165381779181152031198879870085644436115589271161101927520418763 [],b 94890830047518396287996658959615112729669198441185049099062762553640161118827570246381 [],b 7350712721513794386490889723290895608146984696643823008938037174404430926626862947983027473026851 []],b 2184856587361271361782551187724114512627591236004406234017481489071185127347061582 [b 2467455330082617515820980840522460821806502398203249430767456954079735534085027865240731 []],b 2741885437950533799247214188596346705739724773208548016665346775192609927827356041 [b 39370344118797639065118177872861759660334788918292261072686939796342551440627675081243 []]],c,c,b 2083060920360639452301233327926969165713422277452146547127847530261 [b 1372945991377799540848573155941382158746861668992325700689596937986726827138265740 [b 837420355554941168650472348736850581871270150927277405070707102808356975650527712058463 []],b 35871990291053690529935785228772147930116718510060406056195892966827681375240 [b 599662912204780088694640258831334978616936233526357894465409176937763136827681275340 [],b 11583353269145922664998968528732174050474370770741912751147850947771435427480357261 [],b 3116845011500013878938594763665566088103596865080126156632889417334534902433489704788527402715683 []],b 171253314388257940242023129518607798127460002052878751621265215927453720861 [b 10053226237086979654896137875844089482336075598694130990161900054442451575863462527870254631 []],b 7679284650877049750077053940609476774840986431372927520767785476513127607453821 [b 48765771282818892254265943298401225783541014790103825318976469137780792227413058672 [b 399947726314243310022948428837105414942012033532918214285849436076177619702837552561912227480572613 []],b 720107626215044141125587391611928577640628348338789026865069362662961326287007467327825470361 []],b 13711797475205910953133410102104658361970818316284915622328883585127630257481 [b 82429999066380272896617182902384571887420480242910637615395223985559602335288693864327678314025 [b 4498572337621455961313704043576833868901862616140346018312783328734318829005069740111876379227268314750 []]],b 18738077554146097835684107178153851833399658896530127811843431614555937327685270341 [b 62818749312036191430330484455527150272391482507737388781270677281138983869061027815024736 [b 80930112650203748565826811686718639875168812064745467620770900400596068402505612593553716827638170425 []]]],c,c,c,c,c,c]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_49V : checkCert [[447, 49, 12, 3], [297, 49, 12, 3], [265, 49, 12, 3], [261, 49, 12, 3], [391, 49, 12, 3], [262, 49, 12, 3], [390, 49, 12, 3], [134, 49, 12, 3]] 9 2 2 false [49, 12, 3] (decode (List.length [49, 12, 3] : Nat) cert2_2_49T) = true := by decide +kernel
lemma cert2_2_49 : Closed 2 2 false [49, 12, 3] := close cert2_2_49V (add cert2_2_49_1 (add cert2_2_49_2 (add cert2_2_49_3 (add cert2_2_49_4 (add cert2_2_49_5 (add cert2_2_49_6 (add cert2_2_49_7 (add cert2_2_49_8 base))))))))

def cert2_2_21_1T : Tree := b 479611901332916763096860158141533809876975248776803427873126045 [b 28659472998424573574119579317623342500444339141886590866558413227376548021 [b 79136925573594653319244547079640859403529805622619078702922767736090880385041827478152063 []],b 5677658686189987751350545277876888658063543049954544279742874242527302845671 [b 48515330069161419469291269506665390215818763303800177481984818039922319248776827248657130 []],b 1141122502765642141529073324017968812874049014985875757646599588506027467513082 [b 16603714149097103382435967405228063197065452238958126855490668666804454966072427860542731 []],b 17830039105713158268296598049924897148341651890037930750361897626027468713052 [b 95301446923250304902556068180511036824379448287149342503784660359198655510931686527241857630 []],b 2176806358076251781973516305459707161937584781439474732370556227846203715 [b 1253744875873887952036546044864608734970062300834692876662318575015917282122834027746021853 []],b 843293709835801617469702251101728924034865692542439394127122899627503718264 [b 27987335316514875777780358951649798577488752644392508453278214858397576942419827751462083 [],b 929621184417877207817667687229504663105127908002820689123090302990915849540714471763827826415370 [],b 18117663194078229346792521980528142734075930997745188006291677336244809491727837120645 []],b 2745881511962159729131923216476150259922880106910806275137413474977003327308247561 [b 16643905293183092555932351745275584420287409879298933669911577581813766302705695715559227503178462 []],b 1116947656782870389112238306490788896150067079116295210006068036427754082163 [b 94330554624709633234068852185460672693919550186872901328127771153461254846977127250478631 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_21_1V : checkCert [] 9 2 2 false [447, 21, 12, 3] (decode (List.length [447, 21, 12, 3] : Nat) cert2_2_21_1T) = true := by decide +kernel
lemma cert2_2_21_1 : Closed 2 2 false [447, 21, 12, 3] := close cert2_2_21_1V base

def cert2_2_21_2T : Tree := b 1666468521132204502289553351537108037437613230883345203127613820745 [b 354946025333685878961297755509721565011243691891233087020247782327602147385 [b 3485680268332847874915302482304568511085089976024712558429026341670276777250227658437120 [b 1949945865890653009489061040092826021952814940789373356035770319491208088281239172034535485153327735082146 []]],b 2679325658864619513902797909562912476317449945756575523111727244962527682170345 [b 296475547527299528846392583217112821659815110124796861732082826907565632185625822627784062135 []],b 85885485789308851184572303366357277192963364812012977672753834685783727647208315 [b 49061478742047905305788928040216536450575598174552541123432349490716384357261939327840513726 []],b 175061191034853344435753542895724733410972716766569076692360422327504128673 [b 602592892602971496457982901626718394407331617591391284172899742544348160827674381205 [b 2074192609574064692156626817876081586438671036584498737401146559680807063270872305909290027502873461 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_21_2V : checkCert [] 9 2 2 false [398, 21, 12, 3] (decode (List.length [398, 21, 12, 3] : Nat) cert2_2_21_2T) = true := by decide +kernel
lemma cert2_2_21_2 : Closed 2 2 false [398, 21, 12, 3] := close cert2_2_21_2V base

def cert2_2_21_3T : Tree := b 26390313921453434359880111842276234128932579067419283862627613708452 [b 42739548592508815824235818802282720271035267890458325709964727604128753 [b 8784018130393401451264465401643814834106315997040159131488183589459652767732257573974827821503476 [b 707265271807860529490996547225071992597936994957927450270306299702828747180672468133121517905727287543061 []]],b 82617683434091166405740028222825133627975892906189713252442317927604815372 [b 1006503155187447654994494403499282302638698970293883128562985683292218211797727685437120 [b 5119388093239736219868239431112790226099400012434845136401082515121648706096037507322001118627376814052 []]],b 90442434388301996883449532980776844467316978230683513739023451623527604537281 [b 10793187259168514663974011849581216892047884678624814732147337022124895886642777233065895227148376250 []],b 1142915971029370251489218566889438223935036860353123730120458384467627867130524 [b 48720910526778688856579160048965560802071532615483300136165399330693664158759227157634280 []],b 1116385383722127092326460597370805209933129989774597479682508816327647083152 [b 124880137771538689742418178186031290029336576917827412168978120880240893488456627250437861 [],b 939495179358291696132794065636632506146150044782507903158287262543111073031554864450527841620537 []],b 1307171472463441766942683208452373781687081995466088894472038246827861743025 [b 1797301498566393506511085466348148178397305394472670633892170954439458969527841263075 [b 564198895042139497576694415930906235360803548176099063181353050084101176351757846985287490411727306418752 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_21_3V : checkCert [] 9 2 2 false [415, 21, 12, 3] (decode (List.length [415, 21, 12, 3] : Nat) cert2_2_21_3T) = true := by decide +kernel
lemma cert2_2_21_3 : Closed 2 2 false [415, 21, 12, 3] := close cert2_2_21_3V base

def cert2_2_21_4T : Tree := b 479611901332916763096860158141533809876975248776803427873125046 [b 114637891993707624667807664365810420582602216722026590608458252727357640821 [b 74718607654379623263197420775403312152053042843106630310655594530267980946805773627760318524 []],b 5677658686189987751350545277876888658063543049954544279742874242527302846571 [b 290512837775865975322914816592675107525500450608633589658938442946815006050650927356274081 []],b 17830039105713158268296598049924897148341651890037930750361897626027458613072 [b 291869567996780831058970545374731612483902076306599860706978438631211791001869627816743520 []],b 1141122502765642141529073324017968812874049014985875757646599588506027456713082 [b 285028875023695690607930751776616779410610905489804363913695600542122071680827671805342 []],b 4490965502816851791482458472018942277729845365484858521031880557227861307254 [b 1167478260599241852031431703306799674576685222381685859679188094927690786384614527618472530 []],b 53970797429527120019710522762514658172159032025638519475269446509227603817254 [b 301650855224927656447877105786806129093765904326273349800232365033767688261952827731648250 [],b 5812597026009050340763663100822450217039648955421631906982702485302377853991227172536840 [],b 865777324297879546287523537927201057943785949235092633821779948097195485320827725406183 []],b 186045519829073546779823158452623336124727708518372505667975512727172927302847561 [b 390282918459186700401015416676516639284375761342043683765484920883586018817007227248576130 []],b 327025309714647897532721859238920078349273789537314205842268408227735120846 [b 262020737435957064344843170509998260334633911689135890721600371842251580954432827813067542 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_21_4V : checkCert [] 9 2 2 false [479, 21, 12, 3] (decode (List.length [479, 21, 12, 3] : Nat) cert2_2_21_4T) = true := by decide +kernel
lemma cert2_2_21_4 : Closed 2 2 false [479, 21, 12, 3] := close cert2_2_21_4V base

def cert2_2_21_5T : Tree := b 26390313921451217352203116092515093719824792656247063753827531628470 [b 884984459292171595400335785358410113950355058209712701406135085227513806472 [b 6898022535274419784241643366628034811775472712320533007194663895781011738101827567418302 [b 143007415104302407769719763375334023768490045246643303162335301385127969776561449096796308587470427125763480 []]],b 21369774296254407912117909401141360135517634843721642547955127504128673 [b 76699194355751580648850314063633817506478327858180090681755079853242264167227674381205 [b 5909666509822890436994662319414890070587095441023592397512060082078035551714022211886868027502873461 []]],b 41829756938211858438456278219045423823867102739683622631749427488427583621470 [b 21088289517271225546171059671426579867243761349868412010634448009162771645843296152166527680472531 []],b 85667399767680694228446451383749666931404644587573365792657541864122027387614052 [b 389110654339592460637291334051283659737934281220377431499413746844510948980805478527840521637 []],b 1116867479904858648170484811709405673972569692827046980072894071627764280351 [b 759219749374389569909537865607352686773123549399446719163479071949909713340027724608351 [],b 78559737307034614652708204688934095549801314462492263154234150110943353798803827478615203 []],b 1307171501887356137866171030616581539687316150748618881224963123627853641207 [b 72940770361208367214018731230063644943100851383773008124090208492412169367670101727765418302 [b 61331307527275022224658703231243436205253244493914232431131864827902105862406315689604396955227125763480 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_21_5V : checkCert [] 9 2 2 false [351, 21, 12, 3] (decode (List.length [351, 21, 12, 3] : Nat) cert2_2_21_5T) = true := by decide +kernel
lemma cert2_2_21_5 : Closed 2 2 false [351, 21, 12, 3] := close cert2_2_21_5V base

def cert2_2_21_6T : Tree := b 25836809564566130790434248722777229815775864641969843127713062485 [b 1879994547166224896916287189879006296878266664791211929123466125738827684250371 [b 3110487794038309026660732344480741986369017917705212455312316384328216024362428027624805371 [],b 8888635748589893699269254440792799971528227844706315263027376900926858091538400218427583712604 []],b 52004455370321339122853139504557062328095164335209976264153714624313716095927831520647 [b 8236124369162184188032591058180394244354205500098287860693122889871960346265346354637627760318524 []],b 10985785807976679136325802590578892141559078428510336042595597115366464227763520841 [b 432881470124725837338075606194889324500338692691775474162033180874050564237227378640512 []],b 10708056201659692857691504652981871672114111182218208371329112906816227763508412 [b 55773104919586301596442394503395743319925364227787633386491120867202340230490027734068152 []],b 5785058581729475323052812926764621837200258086556824162350221584627427816503 [b 1167935714541500886485478174341113641338391366596186305750202370262663627548162073 [],b 3031978667068783724103995988354008872898450977601642253682384222419927487977027861720543 [],b 23762219576043512707906031261000074267999281749353262094268732416513096143168827125368740 [],b 4701538552521780169144437317528240558362776418370682537365372420220831659568007527876213504 []],b 5304200825336692865111717504714457996763800247480635133908921827724306581 [b 3802029265279909606460341961466010386012951985062323541650618000294404211327713802654 [],b 723659144326874925050296884371055087838230545964818915668464821785150464427840563127 []],b 1114301400409532091386807857048762958036882987107363016953805636427584260371 [b 189849108522849654355992266459702647803557507778866382551528581487285454677627542806371 [],b 9797351515548106247011332118507066487430235569422482854324178548318111984879227654802173 []],b 44306517966781435807126223788393515545344828706488302265001430186827284076531 [b 1293458719807348287526236024899024789901756858932873651719005773239981611254276546627845213670 [],b 144988609769820022549411745691190201537523558052253641486047363461748692020027760318524 [],b 353517695650689909216133876391237559611851819409495858494971208170100027681307254 [],b 489768906429487272943687230761996232234292920047468242248835702934196566827356274081 []],b 10457045967285887748266791801427971927901671822720141840833695603627573621480 [b 886541250815657619304636311492321377449407218041750065248113554708455650834228027385741260 []],b 3191622866668352944549639478080249260819367469774761787708785996727831720645 [b 4502605147593857971033531936571251615813283122904536686253235667963324864730483627743061582 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_21_6V : checkCert [] 9 2 2 false [262, 21, 12, 3] (decode (List.length [262, 21, 12, 3] : Nat) cert2_2_21_6T) = true := by decide +kernel
lemma cert2_2_21_6 : Closed 2 2 false [262, 21, 12, 3] := close cert2_2_21_6V base

def cert2_2_21_7T : Tree := b 2451852909549629117345981183807256143096344312178848546227748026315 [b 442273631028253755815904107139212491509634340018825474738491386027731625480 [b 51873060286810197801653602542953956529662165582491967301693508281905196773510011342858614123627750382146 [b 151277329850561160373038232130668522918256310029768363212470003371717941448041060739085024692734097227354067182 []]],b 5228538654665983576383078202558007886957026493669812165250653197227578306214 [b 25519327583078313617554600571519330532106551958139569598297114808785190429709627173628540 []],b 3661933972638614339121203038810293732897383807380627468813893785527743081265 [b 3033738021388511683207683639798942810070709582922451834357507716013266027654702183 []],b 56709140082549255632881168217839003365813140223549405669830035040427531287640 [b 9687009036820765000261033533834123817120740362919138156157405470193500425324467127841263075 [b 54784828833650603089628015204028921205453415874642401843799170920756808674293742552174127306418752 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_21_7V : checkCert [] 9 2 2 false [343, 21, 12, 3] (decode (List.length [343, 21, 12, 3] : Nat) cert2_2_21_7T) = true := by decide +kernel
lemma cert2_2_21_7 : Closed 2 2 false [343, 21, 12, 3] := close cert2_2_21_7V base

def cert2_2_21_8T : Tree := b 26663451965547908198752046288253559599122375514444482150327731802645 [b 14179073050777191894719394907667081629215041638289632943278814816427713605482 [b 754555243614216443185255512321139803109776244608270524292450467305956380959710738027752180346 [b 252997100114578179125153308956081460733658715417374264905423375406142836596822474020276827361485072 []]],b 85696793209557178162154188933104507243491425809189551582019426585871327780362145 [b 11627479101764186008337546788772948435673947039144284581005065804350357432060027540678312 []],b 83656040111257364154086178604419541550537061388624339813267939341227758126034 [b 19099624387966384082697520472991758569833161261632492120552010013418624522772327527843061 []],b 5183695001135332348987178303648204811205530464730778875983057327504816372 [b 19746153567260830097266282780388632627633595604210924744947714865321014300877627764183025 [b 4476112596068180831281662985837938747144273640130984361305645723789242582967115574707550927376814052 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_21_8V : checkCert [] 9 2 2 false [337, 21, 12, 3] (decode (List.length [337, 21, 12, 3] : Nat) cert2_2_21_8T) = true := by decide +kernel
lemma cert2_2_21_8 : Closed 2 2 false [337, 21, 12, 3] := close cert2_2_21_8V base

def cert2_2_21T : Tree := b 72808666338387784750296349765305750834719699763127640821375 [b 208305648154993954555495941854976081913153588910363443127831702546 [b 1386195712799272469396133655450946516742258184335148876370252727820345176 [b 380580260786967147093966679072471766720273088061646102323827624841407905185327857436120 [b 215408216560765985144213448670539414006878507080189316297018257657684687538741582427157634280 []]],b 1341038133309464501022707122519979834725593505435259283947419658509027862150347 [b 13855462901226709194454073350602174686203910008947255652093116936073316862618427786125430 []],b 20914091871479737204064759596531241692249423203378855571931962432427867125034 [b 24045044778799322418908503971146641325356953061603563279169261249145517763042627482073651 []],b 40467840375731191353593538464253988177124440520941241983927624307851 [b 892400979816041441796020282153305918254079967235149533252287900051285933974907427821503476 [b 45530415158917433821090808699780575170237286876139510494646898450000262513154410849768090425487327287543061 []]]],b 210952787678171103507618155440196641898593672287831105123427613507482 [b 11097108284324139952380653071620428861343056340268791100298073527602147385 [b 435855290143597134716696829008520301101626030074039404602588160289025567817027658437120 [b 12629390239343815223489295280438406254742812203789536198638656849975480133480281916273327735082146 []]],b 5163608879006854524430334797685431712237951763872597604404842727604718352 [b 154423934048856833071721184205534790970084940003835932298812947774978180096827784351206 [b 160631936432124086432271944489280776868032159783463325762067709119986806458192438070088999713938027675124830 []]],b 23053574660083683612246356167582603434434515221573420695401606882666727604835271 [b 5216905441612756583823987403400259900108293916576165317184496880203841816312997847214827826503174 []],b 334466359037933670800633636941499621834273436012828406010666529670827176534280 [b 1880812287958187364091274267573524932490239865868523942826264010387478644091627612084735 []],b 70239680242766212195947971659674452039619297266278334063518121927645073182 [b 6234232564088842056917379359196794583189162750258935351587774593206172704627650437182 [],b 461311144011368339677285530848612999115953552374977345348731537720771820980027621837504 []],b 56709380927612467311373383059103851270894879822461775944386303584427813057642 [b 94002949715978813543845836895381936539878803213533373553225132558791934536427820351467 [b 72178097791817580198924984649779110359637893549439898451313749546549763570751761157161336880857350213965115738027812670543 []]]],b 4903705831818282635990132175194014791755588179369295855027847025316 [b 177493389878815042257094921836201879558407597542977207120593740727802145376 [b 297693085548535963122474711484175317868290329111090820253758832079039428250218151727857416302 [b 22229265371295918161673156257427863732989638107868506963886962063360002847268609265872330473027865142730 []]],b 29257827723375360563730572028986189176941633141863611258954671519884727813502746 [b 32942648690172912479810354749991304156038127013568342338216888158703104710634867354427680731245 []],b 234363774248871317703756994577053058548398748280028881926108537395127843071256 [b 7670737052089953852732556712855106919188140532463937623024542399838018774827864520371 []],b 7089537289164091300155692925425480390161991641555650284916051962027631728450 [b 4003148393974805458044515661686432843300294847338293460162721236626697232059827685437120 [b 2678485140429510672142702361708742160257973330460826195000822632803222622130369351336784862027376814052 []]]],b 623780660294742229275837099319260489926294790039198030707427687521430 [b 205387087636619907056473985375896277197618577158319863245630988927602748135 [b 1614306038291595171142136745384139017459467143481876699227113881526322128818645127346187250 [],b 35405971166624025810307639809941838375796239756630783835431421102213885453627517384260 [],b 38283671139857607788858293291322611867375598762680729774376277113603517031227684713520 []],b 15844155076513576760494212454147945475379944047043487786687149227651372480 [b 1730684027821313092979304287922021348669058694522659297173635847626180474752827346175280 []],b 668821018154061883519207561954452714069546933935091794794716523767527654271830 [b 1266054443663461254382737842391613604917877945760417541097689276760740886088746117027680472531 [],b 236319210188392776026541097483310428071727585620859146127447647037955476743808827680315274 []],b 342953510657390427824323848309919500615345530420080352682764027745395327647028135 [b 332119507351367754009534181919759850631048754396838875706292965081036542365030460039795327508721364 []],b 1730845445189156152956091253327414178089313498614079920205818027613827405 [b 2464043264548742422354169377307645187637114181713784045241461919317998840570535227518627430 []]],b 27024238980103189275852044477135274801622221854160577221014627831705426 [b 103323599644571074621837635094388845648086661152488316524433804325939627186572430 [b 301102610630027789007725655339022084140535759270901149845793727789187283602127731280456 []],b 17857956530351450704829207012124529617549868643539790308421568595627817352460 [b 9096227208400947687329957245045107956769779014849605251805146292153447548899533627376548021 []],b 8222284035834178709326632667401350273791503408093746308262545827637120845 [b 329508076021426733116461674679869119052007861953444096400559986740553686292139538172027487056312 []],b 3539931784609746405266425637606633240542718959891655439790746003627813527406 [b 513479250878409458887284720115457850501589202284308086387002035008268449901159227356780412 []]],c,c,c,c,c,c,c,c]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_2_21V : checkCert [[447, 21, 12, 3], [398, 21, 12, 3], [415, 21, 12, 3], [479, 21, 12, 3], [351, 21, 12, 3], [262, 21, 12, 3], [343, 21, 12, 3], [337, 21, 12, 3]] 9 2 2 false [21, 12, 3] (decode (List.length [21, 12, 3] : Nat) cert2_2_21T) = true := by decide +kernel
lemma cert2_2_21 : Closed 2 2 false [21, 12, 3] := close cert2_2_21V (add cert2_2_21_1 (add cert2_2_21_2 (add cert2_2_21_3 (add cert2_2_21_4 (add cert2_2_21_5 (add cert2_2_21_6 (add cert2_2_21_7 (add cert2_2_21_8 base))))))))

def cert2_1_free_1T : Tree := b 410049928514125153476752115120645702183 [b 809327729737818722436724563620475231680 [],b 828720656064458455483406572371620657231840 [b 211647185927708818382959772752512820574361802 [],b 3435043331906697045915822942054624439611820782634150 []],b 22052152941885887212079352436320280357461 [b 586214476709108088447668696929128620718305642 [],b 1598777471494899921248718709856910720485702163 []],b 207180164016078907323510643539620635720841 [b 6935266920890711273081754870252105037620763240581 [],b 14055213241459721647868328711423447892520637520841 []],b 88227785166934996532155661735520581742360 [b 18319687591807572253478586910363820780213645 [],b 89753780652151538793456690296244320643172085 []],b 2760801720046408955828954707620362450781 [b 1525779888157451228918675904448556754752220164853720 [],b 2889267396243349714876657193089856220681407532 []],b 11043206880187526010972412294820235640781 [b 81451372909250890545252289580400334260020574361802 [],b 870185393108820728821702937598573920284675031 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_free_1V : checkCert [] 9 2 1 true [255, 3] (decode (List.length [255, 3] : Nat) cert2_1_free_1T) = true := by decide +kernel
lemma cert2_1_free_1 : Closed 2 1 true [255, 3] := close cert2_1_free_1V base

def cert2_1_free_2T : Tree := b 3465094354773327050324102284720876512403 [b 16148814963365068999132797925024420836420571 [b 23502450228083211987212117667965497820581602734 []],b 4326421272842549030202395962504920807152364 [b 10240901002623478652523609696043354253920816250347 [],b 1588588694145365191329479726011985981666393025920138524670 [],b 3350809261334895051767094562476212660020346521780 []],b 424474128450189940706244303725220835461270 [b 109636223074606568707491128971526580020832461570 [],b 1754063523689538678444146727915568196520832461570 []],b 345950306598931708129474292920867021354 [b 17907827959257982816524616245318520428150763 []],b 732190169616522117748933562337684320134625870 [b 3444782727403640441612855910285748020468521703 [],b 777116227706178270899390715027264335135599420678035412 [],b 748220290106203306696116645033791247020841263570 []],b 365772630785868941742438784043412320418763520 [b 46882358721652447414613782738328975010620420657831 [],b 68605385331085451419229390997094981220418067532 [],b 140500056602676642968316240214875601886820803176452 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_free_2V : checkCert [] 9 2 1 true [231, 3] (decode (List.length [231, 3] : Nat) cert2_1_free_2T) = true := by decide +kernel
lemma cert2_1_free_2 : Closed 2 1 true [231, 3] := close cert2_1_free_2V base

def cert2_1_free_3T : Tree := b 7886547363963558093053737365020364751280 [b 361571301211252385933773728186020342651780 [b 372342089270233789781993719061965313120345671280 [],b 107208738004466950811224510700053543765720867521340 []],b 504653976227067092526243855008420348526170 [b 73219675015746542570579038820074503720472583160 [],b 79969835234251104264934062635904333620287543061 []],b 22596894938679010367809781580720462071853 [b 111474216912402726386469315827106944420438571620 [],b 3351850378505500255120589140706663355854720813704526 [],b 80623946230885836255415642260884813620342571680 []],b 45193791988929196092395018641320650421873 [b 228313264576257323679220234477042362189620326471580 [],b 261244683973951587512414956074195917440820376241580 []],b 11387244682956129377671214861920863154072 [b 393673812957237633011244985698400288291893420813546207 [],b 4390642767858162177824529587172978321320307156842 []],b 27232390603677704045699805299280920857240631 [b 58367823890225629024144161553605335623688220782546031 [],b 14249805115466613558610779704914068574920865240731 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_free_3V : checkCert [] 9 2 1 true [247, 3] (decode (List.length [247, 3] : Nat) cert2_1_free_3T) = true := by decide +kernel
lemma cert2_1_free_3 : Closed 2 1 true [247, 3] := close cert2_1_free_3V base

def cert2_1_free_4T : Tree := b 410049928514125153476752115120758614032 [b 6474621837902549932020519149220865240731 [],b 828720656064458455483406572371620582641370 [b 367682332167102511302924111225212981120187346520 [],b 13740173327394281939205815431577068094472620235647180 []],b 88227785166934996532205993383520831642750 [b 9699787330752343977775622601454120832041765 [],b 5914639951003606175108127304636935720832041765 []],b 207180164016078907323510643539620254860371 [b 845976164111841446632623163475687220548760231 [],b 217970432828161354453917164789221728673217120736854120 []],b 88227785166934996532155661735520431568270 [b 268017506515208959393182333014184620450318762 [],b 113627034738614753647081472937240770362920674508132 []],b 45337590060391242001977586627360420462870531 [b 25577799387200528546028321354044267620530816742 [],b 138237948147461311037886321048018020530816742 []],b 2760801720046408955828954707620725461830 [b 407930999760691271576567011031135449820832406175 [],b 36372689970161679513354021111994133136820582643170 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_free_4V : checkCert [] 9 2 1 true [503, 3] (decode (List.length [503, 3] : Nat) cert2_1_free_4T) = true := by decide +kernel
lemma cert2_1_free_4 : Closed 2 1 true [503, 3] := close cert2_1_free_4V base

def cert2_1_free_5T : Tree := b 1969822549877639142022936164520618704523 [b 389272344447643207806643420861457320178524360 [b 20539383974985399750695393240028520478820816204753 [],b 5846106303106011053972147506946063020832041765 [],b 5917574355727580535375284186621019777920618520743 []],b 389272344447646897155458162771780520123457860 [b 108156013606147684533165577312254490420248571630 [],b 379406499457059776293600960785926249118820376814052 [],b 166153915430052596556131471206003503078210220708564312 []],b 1242904698209107193411380015420806514273 [b 13928662886684454237335856560423270536920528741603 [],b 28065044284572894454115142992038543394220736854120 []],b 689227739556656225813155911520873041526 [b 37555293380118704478158591447705223800420378064251 []],b 4314293813476233323652027204367420316074582 [b 12432419610316698639311885517292186934510120162847530 [],b 169147152162090096764275823765591400317780520812734506 [],b 6975437332559531806099154903675125990520528471630 []],b 32297629926730138003003778179539420382671450 [b 1352032876897090529466159143430073820832041765 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_free_5V : checkCert [] 9 2 1 true [183, 3] (decode (List.length [183, 3] : Nat) cert2_1_free_5T) = true := by decide +kernel
lemma cert2_1_free_5 : Closed 2 1 true [183, 3] := close cert2_1_free_5V base

def cert2_1_free_6T : Tree := b 1971636840934939114865355976220372850461 [b 1446285204845009543735094924148920378241560 [b 209392063451597898457478764205406830120865741203 [],b 10817754910364607806256673559339563420731280456 []],b 504653976227067092526243855008420376452081 [b 299943244435762160978387575500232617608920581742360 [],b 86462033034506837213928310344942963620643172085 []],b 7865995869585572354978382889820386051472 [b 1592379241540959898735006789856155820346507812 [],b 150093004420233730550823229226190721320645078132 [],b 614597968115079959023014935476456518409529720512784360 []],b 22596894829224912616050946858920721850643 [b 28514887900580000554715458911367974323620673405281 [],b 54732896045362858118512887927433273820378140562 []],b 22775590629340309900643016131420683075124 [b 11770635366928402536311723749012434547620376814052 [],b 5844075765915956800350228809848179620623087154 []],b 61674610013687599813691241820683217405 [b 265107586996240903587618353509602220673218405 [],b 527921148403400312043051094503035820673218405 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_free_6V : checkCert [] 9 2 1 true [439, 3] (decode (List.length [439, 3] : Nat) cert2_1_free_6T) = true := by decide +kernel
lemma cert2_1_free_6 : Closed 2 1 true [439, 3] := close cert2_1_free_6V base

def cert2_1_free_7T : Tree := b 142164245665182822717958323120618057423 [b 89829276782101011053328945398620834120675 [b 3075586738288013264840833343456364476560420143827560 []],b 16934162539999541283463879085242020274531860 [b 25533781774259822154742073318310735420865703214 [],b 210897609021113930876134680221485678520472805163 []],b 26595569141034920732483921491620462870531 [b 209532563963970659272370161259741623941020530816742 [],b 36238510302441695215999077143556935710620530816742 []],b 821187569009351121219017360220341805762 [b 2261928201056484647997698449381105988920402715683 []],b 408806421194970603339600118620648170352 [b 52320773444916346878200300613541213220841760523 []],b 252359870675388592006309046918820362574081 [b 291841762120910685215112638453503215320287540631 [],b 9932655179239845682789667975050883620416853270 []],b 408806421194970603339600118620468170352 [b 4686601026612909334321395913961198492920825740361 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_free_7V : checkCert [] 9 2 1 true [165, 3] (decode (List.length [165, 3] : Nat) cert2_1_free_7T) = true := by decide +kernel
lemma cert2_1_free_7 : Closed 2 1 true [165, 3] := close cert2_1_free_7V base

def cert2_1_free_8T : Tree := b 7871554960217644516423761855920842503716 [b 15739970765247959635769128692920842071536 [b 27652471635054072314669360927776283566190720813276540 [],b 1473748927437751258677299066935144714420826475031 []],b 2165893288866834748099435773090520812057346 [b 814515102328979721318574841247362020863715204 [],b 2762335522781881769788975559296135032220420517683 []],b 15739970771452118142912420820520824051736 [b 398593949741419524336755244958829020854703216 [],b 465114121196601380730073326278938775198520316572840 [],b 149720819092532000446332048802439416520584072631 []],b 454171845200706863090298997734225120136752480 [b 2395243093316640346191490326258897001020748502316 [],b 436258690891613457785585466195087466920831702465 [],b 94745035265630573439228293428908114772520820573461 []],b 2757175156223919870921049962920642578031 [b 2424645817982486118514778100660020637520841 []],b 344564888869180787493418886820635280471 [b 19404664197466652019697796102681720356274081 []],b 102640226234323243599632627120815304276 [b 20057817611857674153252789433297409920637420815 [],b 13013717906640688216763001107438965720852406713 []],b 364392654511627697236004689729120186425730 [b 2316348046177760190269460229428822370927320748502316 [],b 2941636618021837662606097810089077180220506721384 [],b 891262169785225088503247591242008397620675241830 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_free_8V : checkCert [] 9 2 1 true [181, 3] (decode (List.length [181, 3] : Nat) cert2_1_free_8T) = true := by decide +kernel
lemma cert2_1_free_8 : Closed 2 1 true [181, 3] := close cert2_1_free_8V base

def cert2_1_free_9T : Tree := b 15473443675842431275761599920627508143 [b 286792272725411747834105444920720451836 [b 93827862497493141762445161192811065820675081243 [],b 11376096333585167860095774470363174927320487021563 []],b 31527110540290105142163631439320625708143 [b 1175638045552613826718509280999898787701720740581623 [],b 22952070265804217892990032365063548856520827051436 []],b 10892197366493448004175938106920652074183 [b 717072968891637950104392211481405711320827051436 [],b 454215857551094029208379642947836834220638750214 []],b 22055287665907072389764171357920671280453 [b 29069814882561215938935763814890714427820638750214 [],b 666554446155151156822620950312914371931970520702658341 []],b 87167927652932090889869542320812405763 [b 78154358141111332009534868786646477920638750214 [],b 13517244075024493805685057592286734120825703614 []],b 45875669132162727278422040729520651204783 [b 753331434921375251313919318103715091620132674580 [],b 6701384613633367028644362469514219174820638127054 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_free_9V : checkCert [] 9 2 1 true [437, 3] (decode (List.length [437, 3] : Nat) cert2_1_free_9T) = true := by decide +kernel
lemma cert2_1_free_9 : Closed 2 1 true [437, 3] := close cert2_1_free_9V base

def cert2_1_free_10T : Tree := b 142164245665182822717958323120618027543 [b 5614329462189840771630715126620635170842 [b 4699162945866485415785499568663620150520482073651 []],b 405032212112485106903269357220852340761 [b 899268702553984834186483706790022028659620561374820 [],b 144957327390084719937169577486369017620320460317582 []],b 16934162539999541283463879085242020725461830 [b 797930680445644201108657004793884220832406175 [],b 433241968057780500909351573906589840820582643170 []],b 3237356477646140585917561706720385276041 [b 642498726656245368074923602280799463520467120853 []],b 298159891468684891658171681320476021583 [b 33882237175612436985643713495942520426071853 []],b 31544983834392823512457872416420364278051 [b 41084342248881884720155733029831528608220473162850 [],b 47863805591835433365929097507382851463220742356180 []],b 408806421194970603339600118620568120374 [b 8939074143642324465141852176950520487021563 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_free_10V : checkCert [] 9 2 1 true [149, 3] (decode (List.length [149, 3] : Nat) cert2_1_free_10T) = true := by decide +kernel
lemma cert2_1_free_10 : Closed 2 1 true [149, 3] := close cert2_1_free_10V base

def cert2_1_free_11T : Tree := b 7879290199553486103212117119920617504823 [b 91098163627284299254099623335520135482760 [b 281019918912302121289697845031840915673820516028374 [],b 6961462243573092821022454954284058420785431206 [],b 1250469640715550444522717142693802948520602148735 []],b 983748171357741847214820820520678405213 [b 3188460404630568171924691250054991420674803215 [],b 19161944667833051411923578555116874473020267408531 []],b 1378243701972549105422884378720568407123 [b 2394982741231458033267669753871258590520305814672 []],b 454171845200710552439113739644548320153487260 [b 3483693341814482855386124259662978280420516837204 [],b 267983571561300625796998268742071720806154723 [],b 733818335024755731140725552025062146885020602148735 []],b 344613871350249924173312652720657180243 [b 5213584587283617808440974876438286254195320167543280 [],b 1301883417626858408509485523811506255966520760541382 [],b 13131075937786013249272864643648594952320527680413 []],b 2757175156223919870921049962920328476051 [b 2872167588132858826500747726924732220382476051 []],b 807309195653297576776829396563620586740213 [b 13152447013403735662448463341338476775220326740851 [],b 5598627530971730996772237967119784920845071263 []],b 1378455593034446035312154867120564170823 [b 92119449169479940629600970932809242420325874061 [],b 3361720167667892268171341898094722486000820325874061 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_free_11V : checkCert [] 9 2 1 true [405, 3] (decode (List.length [405, 3] : Nat) cert2_1_free_11T) = true := by decide +kernel
lemma cert2_1_free_11 : Closed 2 1 true [405, 3] := close cert2_1_free_11V base

def cert2_1_free_12T : Tree := b 61556954683732593352968396120603718245 [b 207969220330583619233461375786720165482370 [b 27728591901073035510684570613217876411820615820473 [],b 11471516275017045295082178867934800501020678035412 [],b 36039974760189198860109562205235305020762840513 []],b 103646423954264235437737710378720613275840 [b 1774629884962122449312732153517103608661420136875420 [],b 4321359447844856079608384629316951457320843270561 [],b 67569851565482750329399902216497729320847321605 []],b 27735520382129411438892461081581820568370241 [b 928946995194514453281588129656747813320620562370841 [],b 7257289897794881327733771446509179439020562370841 []],b 85837917762705665182739520859320524071683 [b 173483000242621061682422513462237020524081673 []],b 8426346130219033962709289045020503178462 [b 5243118088920831018189027321015954245802720614857203 [],b 213046331396387893712933603675092000238720135876240 [],b 9168743815573489385059320701599952120426870351 []],b 1971290647051923204875974509220562370841 [b 321095561449829823164577853727375801820152834760 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_free_12V : checkCert [] 9 2 1 true [404, 3] (decode (List.length [404, 3] : Nat) cert2_1_free_12T) = true := by decide +kernel
lemma cert2_1_free_12 : Closed 2 1 true [404, 3] := close cert2_1_free_12V base

def cert2_1_freeT : Tree := b 4153837486827862066795598970670259120847205163 [b 492896833091719045403430088220862351704 [b 408806415660947381226734633820874031256 [b 146525018639213427948785091567894759220265341780 []],b 504719741350777184012618289389220826354170 [b 81441392815250017815861307714813303453220370245861 [],b 5938180076304488952078327820659721997220702834651 []],b 405032212112485106903269357220475231680 [b 27858827868642003802319726667374172986020702834651 [],b 3408503024208666897991348762422688420780213645 []],b 408806415660947381226734633820872031456 [b 425219598835715144496698175065437220827051436 []],b 6648892285258121868425727162020823761540 [b 852195477154882454514232837786703131571320325874061 [],b 812743675593228403493509913013512320846753120 []],b 1192547021906840337007946676520685312074 [b 16891873134363620293853934100154279720761523480 []],b 11228658924420634155531325686620782031465 [b 1501750976302799995325383585488399299620702834651 []]],b 3465094354773327050324102284720832615407 [b 4037203696495857730592546571177820876450231 [b 7663962132079852903897074152599593299420816025734 []],b 2163210636480304093277350846396120812065734 [b 6216209805156130021433147344247279901114920814650237 [],b 6216209805156130021433147344247279901114920814650327 [],b 6701620550910765516130583280297224218420743560281 []],b 424474128449047162172304111338720876450231 [b 422172340871726018388705302686210620853206417 [],b 137207083082091729063295782846104197220418067532 []],b 1383801051188769019084148878520732061854 [b 2347229113090660647599136187772627163820574162830 []],b 732190169616522117750692780942125920184652730 [b 1464590901587123614238336294769938459520703285614 [],b 47891302859667191076180021006846617615020618450732 [],b 23002345306644367711056242615944327720712560483 []],b 732190169616522117750692780942125920148362750 [b 110233047276957692886982855705298639020837621504 [],b 49040694103388876071445708306376718068290220613842075 [],b 374917366585427417136027449282069061220718603254 []]],b 7886547363963558093053737365020862731540 [b 51488892443653081100577100061020834705216 [b 405954274092927828453752984786342820854703216 [],b 1662979620397040575902998019381155165220854703216 []],b 252326988113229059726094541059420874356120 [b 370799036174660976379013964537336384420804356127 [],b 14968680361400795503306781723608025820807123546 []],b 31463983478392276847007974362720854130726 [b 137211721663698479296026664419251665720805176342 [],b 456624194579059179319704437718365582571320206573841 [],b 70706777761280334365891875524439912620834156720 []],b 91102362572794228890955265885020854172036 [b 2248101826975502287875843976948434079595420618072534 [],b 1826506116610346154385870399639733984111420836751402 []],b 45193792461181608239487231582120520731864 [b 137207601744661975368588661360864913320807132645 [],b 5956890662386412862503118149345458210620503267841 []],b 13616195301839818989289008662355620457321680 [b 6950339470919514487229364313687862620503716824 [],b 19998745192297609752197954882301816120580612374 []]],c,c,c,c,c,c,c,c,c,c,c,c]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_freeV : checkCert [[255, 3], [231, 3], [247, 3], [503, 3], [183, 3], [439, 3], [165, 3], [181, 3], [437, 3], [149, 3], [405, 3], [404, 3]] 9 2 1 true [3] (decode (List.length [3] : Nat) cert2_1_freeT) = true := by decide +kernel
lemma cert2_1_free : Closed 2 1 true [3] := close cert2_1_freeV (add cert2_1_free_1 (add cert2_1_free_2 (add cert2_1_free_3 (add cert2_1_free_4 (add cert2_1_free_5 (add cert2_1_free_6 (add cert2_1_free_7 (add cert2_1_free_8 (add cert2_1_free_9 (add cert2_1_free_10 (add cert2_1_free_11 (add cert2_1_free_12 base))))))))))))

def cert2_1_28_1T : Tree := b 14580411411174739120952072088663382704853811127758312604 [b 647244139493262640619089850952192392894844509742044927732150486 [b 39924593317142659250545862460969184038755040525653855699854727765048213 [b 102903755818021599139149053415762441048516304970276640015857049991014769114927605784123 [],b 89206369017065784330929981971075630641395396134846196787900050152406927605327481 [],b 4911619775727666015550813670382303877961233777154915056366035076919648486477227781245306 [],b 288149632347986408173361510740598396953414229078247424706237847400845318557196666727708526314 [],b 24943665037780849572542068619393319817469932209271522714644078097075710550235048027608152473 []],b 37040482272917813723175738638298372701358458483985114016434116246563393927426158073 [b 33783486138521716405386162095304000653136391689582450651086832062107027264904640427736158240 []],b 83724026250601926985118824516415727646323914363274192324927106527462085173 []],b 487806547473348798261697624616670968757534654008738227758263041 [b 10244869562057280472463971349730755182175093496376091823893876327763805241 [b 372163510261948834952744783692239266532961425843290978485189358170164650975875827637420815 []]],b 74396881115860611545429278010335347420687297757520427718052634 [b 41816570646354916120844617774947606905713899923515209535861416177327830216754 [b 862756309750156518378605831811953607218733836467997521485012381123032791651052403327175428630 []],b 1333793322468693203910089389735278617153587329112241167027640217385 []],b 74396881115860611545429278010335347420687297757520427708152634 [b 5062162415099784264104320223487792199012635758001703752838627843502176 [b 118564472895798915142083284992384242365760622873921081960098192373783311846012811423681733286527136875420 []],b 748492525476862505958188929432253831235107020776811862645427671204835 []],b 3142560264356833780849576416396679847787523196252968927740238165 [b 195845447539084883252393252803986245777937862067185851880388327457618230 [b 13920649865329436952388671314982546037702300596531827512749687357718669911428333774127581476320 [],b 12329360443613900930178039515761485005510713288043477815559932301064220456873027820316574 [],b 13617936985821511609872140886460627321617789894059337856136562687078132150727748612035 [],b 1042875445503230554208854539988453988443109776405417230018862386107585011048074427326471580 [],b 116912340941810463196233072409004272736758212378837816505354140370221529061155207047727825613047 []],b 223837864955051568635898129725046172352377292654449586380503493491153827405837261 [],b 11834578914683388207181094432558968008821890527261046692748505727850427316 [b 435841635030342271990474217302339582640948138658617528250718256981150027909556387727280357461 [],b 22432163183849635825124709245750294853632918495475534493214844837210275727861352407 []],b 22649283571383757466760949936140476333350635662570521981700321569502827463720851 [],b 1054760960807132020795715940691129640332376971233380297690435527750428316 []],b 2379485701781979455518630569482551295350698753845386027786120354 [b 118614219843058009794062335005287405859190076216497237402097184429627580762413 [],b 22545601299999884161653320308008463988007569687568999090637006232281827473058162 []],b 4642698554109288350776875291436537011906392757556527845321607 [b 165146769014378001279552989923270586598770719472539771292227374285160 [b 249728412641853596864159808831681073797599587325451652591184112698735606310627807123546 []]],b 80915614993060800879351586846646369547057191165129727724035186 [b 6061639007225593806109585463685904591431158064605617500493519382184627374621580 [b 97086566527269691680086150073582262424600799998875854155662252889873082927604182375 []],b 176586924558241728024252428005640567023806431772166535661627713085426 [],b 205880403268179391948502891415333134701243307555411187741455027721438056 [b 868493882310406885601436122120298055148986296202683624799977989783126288783118427750386124 [],b 103676215648770627324055402056356264746875676105981156983645695061786759027750834126 []]],b 952697054700171403704180780971897984938214808175027658372140 [b 20009510863392928428174127770676724296883653116825218542525927672518340 [b 760476980027363722922742505877915731558945655366539567297438322056553852759227654723180 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_28_1V : checkCert [] 9 2 1 false [300, 28, 3] (decode (List.length [300, 28, 3] : Nat) cert2_1_28_1T) = true := by decide +kernel
lemma cert2_1_28_1 : Closed 2 1 false [300, 28, 3] := close cert2_1_28_1V base

def cert2_1_28_2T : Tree := b 35459945848482585793221479669769074127210699427658120374 [b 609189565247027250789805405043310602162585242359465987627681537240 [b 247447196684773753476358781150529964444772904550885964418359527651273840 [],b 13342770557041189245716810533451423602196238305854270600702184927821307546 [],b 3467523909533060362842842979672791899975666759300400895356561127604182375 []],b 4090215647691561625531006631180294725811319411221727746321805 [b 352678490961810102910605164655143021296213184962901790761578877216691627472068153 [],b 66326690455932339097595503542149889285113274256497957976097971059765827518264730 [],b 83283711482610105155978299488419293616407950578714413169826612327364781520 [],b 9120104454592870939817652361934267963144736473397992193158321453359655227476581203 [b 558847200659440681296415961384638715261236617325673621491173004091585584130616427265187340 []],b 3249582355395506715476125274229954097347941233709381190415088405888565827213867450 []],b 584566124778983678047978644632264053128268733091627678031524 [b 446489438844633935174369689228032352799276039590637863372129549027604182375 [],b 55815628506621052831008371621506104338388843055712500157803422827640237581 [],b 433438972104806038378194611887667067180048227358554396938714427406185732 [b 22837234487470496321918608820365766518334016326416814243291195050389001844827760318542 []]],b 74364369457738590658211428447717193185816255930774827758120364 [b 335490599643698812095851147765733506081374509382742139321430615722227758230614 [b 12420485880725183760638308234186367882470753348866114385366386609135453319627608732154 [],b 516133693468916894235001056348601126363552997519112664663035583210785983879027765348120 []],b 4380231699718691911881161303142907739159523687978751316034692910311227467805123 [b 447313704084190112185061864449002953715077067907688279798026297230112077008445832278627814720635 []],b 5119180986978371909303750977636305396802467900279752204973533427785320614 [b 1460649514058292556820064657655186910359188945106870966166941502285089415627827053641 []],b 106733809140739654447468216928925786290857284348985237725215185827416825370 [b 91445920807731521854592330089421472956345112173688567535285774404747164487227426071853 [],b 2317324822720757561826220330846492224052583228315737375264764019242549120982049227306782451 []],b 18002604144110053176165897644527237588853821291924860800146382179464927213485670 [b 1775823074151199290290451349288484923196218922538196583888915264909517007383006627461532780 [],b 7193117950701485775964091676865423641687899404911171295831089102657780886353063527765348120 [],b 116686486244535058607593742747633732823451276798447495180609496276245733056716783070088627851764032 [],b 22458109813725354661555072930789400463037836659181320371183567942636065227827053641 []]],b 4647773091115343633633435547041777931082904387728427685130274 [b 543818324353720967995228858237321210614854749163816768183089925825063227780653412 [],b 688278422051245177872436261952910721190324292400258988703855744427462078153 []],b 297455841421754570057888125193781158975304507657565227618537240 [b 4347257683608616700295982180541416572145121489783328367934813312427267408531 [],b 1547699145837974246398897566273997114799698191984098521444591327758126340 [b 1116661434545512351708448335836664304177604026063988673076512060696351072939427861352407 []],b 3386253817903379260589295384584869418662801839588154156890727604182375 []],b 148727921105843154004052637691986936479932536340624427781526340 [b 64970816600285098156637853338075159165836538522194090593102782164327715362840 [],b 697216527677679617634286162865192666572390861356736700777687473876327384716502 [],b 98992749104685313261156335754259412705001027617088476740190784827751826430 []],b 26039440939213128775347868476837434143551033260094752127647302185 [b 688298528392741192184094188248817741001075473267459401246998861227462078153 [],b 111519081162306164790110250677204390506726453193978914029191194427467805123 [b 81320289545247363817358042309196575539422031185189849934069671242592584133606922381227814720635 []],b 652322446900196194219522280046920448530089067922102215255527870531246 [],b 3354493290918994097481227364532610997626392729640798419956988143427821370546 [],b 141205937140772989304509124755453802231844633815532540971382246025027213576480 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_28_2V : checkCert [] 9 2 1 false [302, 28, 3] (decode (List.length [302, 28, 3] : Nat) cert2_1_28_2T) = true := by decide +kernel
lemma cert2_1_28_2 : Closed 2 1 false [302, 28, 3] := close cert2_1_28_2V base

def cert2_1_28_3T : Tree := b 557489537912700599356825931304433886347263927740215386 [b 195550728375831309551358801549685641959594424348227763041825 [b 6465847995864442652741728985733530315542378315259952142301826394927803152476 [b 6646007305762212496448273976396409443043474271474204082838508122357337770292313671727378651240 []],b 1077619584342185258143796572616805580163026317249902931734864448227852417036 [b 19330434607493760921163965046588569516178617525505892457446953840936836634727752184630 []]],b 16159319558518850873577919581981132308748698769095748527718453620 [b 66895589837274916711201880877331978170855884137063896247750401327805634127 [],b 3723332311800886881740143608798045255850115531324620217916603119427768415032 []],b 37412466364058647049095092284998359669712512518878527730415286 [b 361145084677420548220517822771386408330136303347073904897382008035293240427402375681 [],b 6319482361415825591022969046954242716437279592493964566684555361333827714385602 [],b 1045388885594670285741538674663387712588867396684541037912352127615283740 []],b 4066685390290145948420661507749902152369656636757222827675281403 [b 118467838216912682836556171455663092503812646650424590744324411141227567024183 [b 294249950605715330982381141915773839843438930941231728835003371488086661957227861352407 []],b 1075612186334993396274672303774735413074496665952181146556371413827135862470 []],b 32732171132122272550800702239759347761300384033310310327752813046 [b 246129735335481051082880741876558124576820460905318446873111990449991227674508132 [],b 1800343253139307322915411760861730421880046953083060643749817173034339948927712485603 [],b 18027139796525186987134125716526667271147143725050650204045010882803104827517804362 []],b 16159319519740066772627172961236464853785099368458064127618354720 [b 2120946640085037962248817160502947962703395872403489180943177641440227756381240 [],b 519787103151985270471176611005940720875610151526091350558573179124027768451302 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_28_3V : checkCert [] 9 2 1 false [318, 28, 3] (decode (List.length [318, 28, 3] : Nat) cert2_1_28_3T) = true := by decide +kernel
lemma cert2_1_28_3 : Closed 2 1 false [318, 28, 3] := close cert2_1_28_3V base

def cert2_1_28_5T : Tree := b 31335990112674589554493486471937894505615086513763627671528403 [b 4403526662445919297922950229548550988572772396979788124227491091427671382405 [],b 2255839779590301585068166744434955919929909888607787894677278505849827671823045 [],b 369312174596579038734746536238323807694939455434681773839797727713524086 [],b 44255120832466163648697208508655904069406590501914648680999227685147302 [b 200961493247756793604917547316462332217286964740582456959054287618254065798884623987327502837164 []],b 166328291340816926299258127117759555845236072934180159728599373027374261580 []]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_28_5V : checkCert [] 9 2 1 false [304, 446, 28, 3] (decode (List.length [304, 446, 28, 3] : Nat) cert2_1_28_5T) = true := by decide +kernel
lemma cert2_1_28_5 : Closed 2 1 false [304, 446, 28, 3] := close cert2_1_28_5V base

def cert2_1_28_6T : Tree := b 31335990112674589554493486471937894505615086513763627651738402 [b 1127919889795150792602591393438563077103753735157071991631537820948027651827403 [],b 209655850413250438261318786514932856939554934620791162228536465327621347085 [],b 126415277358107646678886026045332602878533215776326900620814727680437215 [],b 44255120832466163648697208508655904069406590501914648680999227687145203 [b 767238750887315013500461697580460451670774562423256553107244130155743296815088965427463781250 []],b 1416193949642657934649148429347527884678876971537817311812135227854761320 []]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_28_6V : checkCert [] 9 2 1 false [400, 446, 28, 3] (decode (List.length [400, 446, 28, 3] : Nat) cert2_1_28_6T) = true := by decide +kernel
lemma cert2_1_28_6 : Closed 2 1 false [400, 446, 28, 3] := close cert2_1_28_6V base

def cert2_1_28_4T : Tree := b 2269656614580757673338966860134141874802542182327784513026 [b 1207369026889585288605301326973907331885167098531627672081345 [b 23654810924432599288758822555441427508855716734799085009545376827752180346 [b 37236169990078037220264108426912734790390780434097400970592980668861774427463076580956190477227416587032 []],b 44152250757513258687803129056401593138356180462658370866868503419527834627051 [b 48511301992277717698072515017814773529901262280455095987732132769264968768333027706582314 []],b 253016256078532234919998708183300851460159422122511905861324256827708125436 [b 106288817074958967643834811954116201228563867092809055139060657798174549927718623045 []],b 74650446838784419129910704764264080980664753780214996362005216890869006438627487521630 []],b 1556546681780955757460950689801312001569733942614850527814723650 [b 2660655108305011459452185376448112538199745512412443616504658385827214875630 [b 246114508053634899907101224729418144722003359070946690531073761710614800381519901365380169027318527640 []],b 1053921686690249607050723085304117725113432401504833353885652579805427680237415 [],b 4019961593137807046289286389492658139423801868594671189394090227680237145 [],b 52106438505853090025096373928660539460268415568638562603883427714823056 []],b 9887087118758108307310538528328218943801722763959175227438265170 [b 2249495726916611241782759664658078323472294937626964502575682579020727165832740 [b 13475542277103863168703003421952727041563058087331473430284149646787772853528881496531748195618227824036517 []],b 140569907380737676064471149427612880870264676547920920553359825827873412650 [],b 140569907380737676064471149427612880870264676547920920553359825827783412650 [],b 127071296187493911942884511038849019813943176878888000920854862427536428170 []],b 46100356849136094943385234338438141801828821894273014158127271548630 [b 16825303026923039827804215359692331056000759933726832233624658027620384715 [],b 5382761864309961661289421282986875258221743529945349275292958791227360871452 [],b 342599528836164495572796059376057165314960367206221153112014119194727452178063 []],b 508336316564197430239840995117999045459497785534938027658471302 [b 411262547332214957537372228525954148927724052596589282192907986127682751403 [b 17497126111605936396947505124738309121087536519464288588621262015699407330139227740581623 [],b 777864012031643826264502772870612417522753443029573266972116778303313546584215698974027347058162 [],b 455041475104531667808440919122141686077389884535090816666038132170691426274422385027752680431 [],b 973326331260454990795983078850521052185357910752657729008920377065375502427637180542 [],b 7281896244576894871802211980934765762933738820520943307402230268589035700650355624027583716024 []],b 245391212471269228132200654477213344458677199222121460310723353229927704218536 [b 865253638835162330644325690272973150824991572343203872894381475696950529627708125436 []],b 2564441427406148973554174642898417111877402526699705606358133427756084312 [b 445225441527693879565065253664553828629481115218694597384643170986173628392105756227287543061 []]],b 41423624928767136251905213825815228914416439171975251327624081375 [b 3561647547688104268331476592808937445573001440582364463917627708125346 [b 3178086059869064952482444105952253406060349231325889965355709675976426760270427760318542 [],b 23021508952047534026262865560632505142681838222820754372507744497526982504927532178064 [],b 68568515736939250596588192680250481715498064945621865389323759739520559780527736158240 [],b 133689268182429641820854477365033696636458763019022533251447074009790076921333830527617843025 [],b 154671224815726470253863097044670494140467323881007176320732811449465507942718775862708911527836751402 []],b 5920188558799823063425052429997688257838898400929289159093100876927362741850 [b 1874421799927419099254928131658984924581278381724361448127652165012883093114586941256534527257834061 []],b 2643257667134645851246389951675246377717571346459134953833365920127354178062 []],b 3505626966638251146483702381655708795832345348930527802473156 [b 1783979391198517392623735461701744969671465640370734211389863227852761340 [],b 8090636366517860462137526779832490031301043393224839458488376227630274815 [],b 28735362603529580103131571435915705928432339295152444401534622627783204516 [b 22970403161735062121198223039123487878827808168197555140377331202465693154727715368024 []],b 26025395776761133481941630113258172550761642158204791174057605256697050427681275043 [],b 25409895703942142261573992084086108969968228073595724572960000521507727671823045 []],b 41423624928767136251905213825815228914416439171975251327623081475 [b 5105500622232292149949667091301631876246810168824755348416435427628340715 [b 24334802854310033928303444098366542838627044941217853516312196435112761290075227615738024 [],b 74650065610979819562805719817677838784545040790328416416516074389254879334827637420815 [],b 1223348042063371835662752911815776006819573845570145093499832776516275390024356327658134702 [],b 17978927285746081760201034197101454262829411925066224034891627026108201090275002927783041652 [],b 201563372774018465848252839900677416878051878297045727542381358529376789203168227516420873 []],b 5920188558799823063425052429997688257838898400929289159093100876927462731850 [b 24296396174889195506023001849033513468467674371522059544703625797639093727813546207 []],b 5358340186714634527867477984452169892038014565636701146185729952127452178063 []],c,c]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_28_4V : checkCert [[304, 446, 28, 3], [400, 446, 28, 3]] 9 2 1 false [446, 28, 3] (decode (List.length [446, 28, 3] : Nat) cert2_1_28_4T) = true := by decide +kernel
lemma cert2_1_28_4 : Closed 2 1 false [446, 28, 3] := close cert2_1_28_4V (add cert2_1_28_5 (add cert2_1_28_6 base))

def cert2_1_28_7T : Tree := b 19962049550452746225947205438359097715116067858022327213478650 [b 349771578792615603867209283306227246348611891305501235127260357481 [b 5539131372265033058219567838401763471062198302054388545235327705364821 [],b 331753075383296183077668092148153507198074485896482001833289806727705362841 [],b 2577508542519405827740259961685130542788338464103350137406587527273045681 []],b 16342176069505953641885446831175045813523498512102119227275386041 [b 8807005729350483900619301391329981908369372264628940265819015238627731482605 [],b 18437167286568048158440570472679127075113854634170399386232075651143227371860452 [],b 8600591072559248744959286828051430531548389977521789041122169827741382605 []],b 25290089020423716300405507325436262778701721980262327560743821 [b 29177319670146719909208655075490975737719694372843734855222949647827327304568271 [],b 116608814235094525153232315473409203343483207945289312169984948457141127304765281 [],b 75232296179356983127848397658686660025123347852243731292974942829981456327537084621 []],b 2628968004487939420845202139379631404426366365885749827723846051 [b 166334034575297318616276164824689054024717564546776552264598849997075298229427306845172 [],b 12015251565805517427469990330691438647322082196995409724603591865148497327738064125 [],b 467432951825284704465032423169357226134575860821127391795023848421301427306548172 []],b 92594432263544685202221821524898092242597674129922445927761483250 [b 440358875635755709444617681478485004707681768878709437143817700260277427416835072 [],b 61665823891362340173401441823753429623276295967933397041860240618156520327820361547 [],b 492190214199198533364555788470291866422679227493822077465984770078389127847163025 []],b 16344619697007175867105123605105463086094830375201996727517842630 [b 938778339048831225351863861856514903616525192370097556989533146727860532741 [],b 1337870829998365642810024625358799277625433388121581357461475987090027816403257 [b 91190082534406894610022975952334143611284133396569847086730308709307812027862473051 []],b 32538189301063840073201045698310197172103338591681794136576302625127508264731 [],b 3716955432304217565155822554701925364183202875672929375112022297392257327730461825 [],b 1371699475972431911240057120601465733011207630768046930618398926926727721460835 []],b 2939055647878571469577167161792747228435270809621163619627467815203 [b 35873396397494333692560271208281856654503671510972208263191636905927825073641 [],b 659599420322730355316228282004771890908241974331333420375780782727352148670 [],b 11312784330755850952598197777345727098455697410851241959601806358972127354781602 [b 365629915795944962754336638391102551833291987309446472146205507080423588546727417628350 []],b 5105071530148690601630906353067773356664157247556234426881627736425180 [],b 560693542344395761305221471381468870406608779928221485121186727527825174630 []],b 37197784056994229868015832464149969980870544924013227406187352 [b 757640167791605151085574010970683744612412448207785764698189760743727304871562 [b 1240547921067446085185969192259220417821259849018877849382630052556703827722659727805214367 []],b 2935775942588076000300055016372553693573346290425550075697498376071227376815042 [b 52809745973606280114004076500428437154531885498169046700618523466073111106915882640327361485072 []],b 14668411547637986485064070217248064895267976159759719840459239527860542731 []],b 130737408856093053904408877511866853581896111798773198827458376120 [b 793298117165305681707057816311643970254344944466643459651471515827816372045 [],b 350627054528140457071797300906231992488690614240097277143962389175727483167052 [],b 773560616791754664457580855539832366514221647469335320843624627816473025 []],b 254923799134849515297488294890667481938890826206401127781304625 [b 1667948195801076544025414620661291566302912654624920653384524698402562227314865270 [],b 40840572328802144075637360103567926299747234736590283538997427731460825 [],b 938800852106836547330444871768541771228002314411049319772429741027860542731 [],b 5413432640175954447364014084794474946405058834646757945181637309211827341708652 [b 5527601424733657053669252774454843079037435462549627478343737440444426427463852170 []],b 43953412624104161639298319947440143998211532447726937278172582558247227371860452 []],b 937699399207088034076947835414969063351928065013116227716403285 [b 21292158359267851194145621472100238056592670354309000859692891473827452038671 [],b 8759336576852196742767600704530636875238997612450355183291664627518743620 [b 479040575291618368466087832666061782920696770291432482135076014453502797027528741603 []],b 22338192802454420862815082149572828832805650043814781874477581927860245371 [],b 374845445815861550035088403814585770330938911424503724143815962671018227381745602 [],b 150470320320270768060055605031906452212489692335106055908217873791573059827837154620 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_28_7V : checkCert [] 9 2 1 false [447, 28, 3] (decode (List.length [447, 28, 3] : Nat) cert2_1_28_7T) = true := by decide +kernel
lemma cert2_1_28_7 : Closed 2 1 false [447, 28, 3] := close cert2_1_28_7V base

def cert2_1_28_8T : Tree := b 3645102852568700496094475610980862272313745127781263405 [b 4040089728102134835412881711228389448373932673744879027781532046 [b 2263279398352927043855626411299601989335093293758215266959214086661308721159227750386124 [],b 915541197401069973493447055521449163669520517330036225203495594227750834126 []],b 19035804692559979325335161670887064538911954910906374827750638421 [b 247564892345819857112754111958615431531321594848164014545514727760483521 [],b 2097212241270321458845927370413084736582205582091520970771780427725813046 [],b 268073521909243576233347079947419826814729810841583638867718527863120547 []],b 125662009045904808565809131094060133231839111643432957227851620437 [b 9198857285491467903915143903555348195341041826612324271165402856541127857346021 [],b 6372569975651975844342109224316315586238501252072448716414381627861520437 [],b 134036374977344697789726881399508648277659414333051991767096227831426570 [b 161925231091698692067596126997142122535612006317869211594222217724934929657322978527825640731 []]],b 23944996136057124330539150477851278024373967171679541727473628150 [b 725393962884387639334317971886974749152507159109876780005407412327817264035 [],b 10665153659238694702290423751021461226678690623913635210256729323627254036781 [],b 115997135560614174159529756009525318392878977733312646633965958951838827407625381 [],b 2042522119664556246600181541180598757236230541296032093559627871362405 [],b 1116850624652104492997810686633376414007291606262380715270969822027526813470 []],b 6509607181035665131507062835990949194107453930822031427740236185 [b 53371082247183763875180661775196581257849906249231892170752060127721348605 [],b 75352826760928735786026616472057805547705727593411036013375574154071364427718623045 []],b 171261541804723006657965855615660497992203198909049880565827302467581 [b 897948427977709841946440436337064928632826831899066672250166537828269927815374026 [],b 1754004926710170782039730947036738941960688752360305437111334198503227405716832 [b 314122799077163658660891877926055028546792008122861207870377963832472159579444827608754213 []],b 726036472101119395084855332858704945536722526020496776207859879227751826340 [],b 58073566582507449625058219645126163216351678119799237567897373786215527405728163 [],b 36569750851850422730955669421712621562431681771699471839829152173943627638172540 []],b 125458221481801748414067711657811894410533633537902589227581637402 [b 147133186717467651020802713929313935087596456264716021303777066038288327870642135 [],b 73566593234899108098022907466609693366360430461887279153481645521885127807634125 [],b 2793395517929029500969752312596453990004769059667420409615489327812734065 [],b 135251714000597011820697409406756445389341783396322084228304512127574021683 [b 136538908754716563273076427193439045824563115887420070960852648615864946964527658137240 []],b 65390987399147250784472368687519418475569339814618355627026027762453180 []],b 2428625270010430512256231921369365805021104213427681273405 [b 28356069006393405444039286773862529105674886156339306565247247341027740381526 [],b 137534861132780200658999793500952795554289101655161494857196478170427871502463 [],b 2335093094817354741256537063867807551738431630513154518633540863726097227538172640 [],b 92952162285416030497249003613236482455758237612062336227704352186 [b 19134489330347751329836410770228339826864201687732061787286002210765734440927376241580 [],b 80242859210078270580936730361211006283002917272125688879016296401843612009838004827871520463 []],b 1012080690158153629293082154754661909231210506188323827813607227607841235 [b 74139579400109257069996400520691919291628422923829134351738362523716050822893324927678302154 []]],b 7703445193563943327992014382359206935464411414740327576284130 [b 10244868565904677629727588610181362905222857880188904509808808327584617230 [b 1785701049761608691449212438868129909857058832850430394768559283593418160380420763227581602734 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_28_8V : checkCert [] 9 2 1 false [270, 28, 3] (decode (List.length [270, 28, 3] : Nat) cert2_1_28_8T) = true := by decide +kernel
lemma cert2_1_28_8 : Closed 2 1 false [270, 28, 3] := close cert2_1_28_8V base

def cert2_1_28_9T : Tree := b 1114983244674470199726289032404159693185023927683714025 [b 299301006618138173354347898809797446493401736980918527684712035 [b 8364366495601171366588669891301173581249656412913651382709728227618472530 [],b 4179550348558746239618979922006194299888429952615241839701312227618472530 [],b 536902187783283490329014587705848074196200218976232868454650790627618472530 []],b 258549573591375591899197239072540166146736727770522115327617348520 [b 27360756994516554821606596440920974261603815095882035465051378539427613842075 [],b 529082148603591585501837267172451113723349751383956162575837613831227850714362 [],b 705192226071586989486314531796595619925873447889447553186841323856952227326471580 [],b 42234936696002928219709965960997231815857726902229609345077227781027263147850 []],b 2082145552639969112181996693559972988522304839748292672427657481203 [b 17031411631510527810271743761678723948874193659212094354310869827768312450 [b 66970257014371377836152994647837129935755923523510340782767865294672586884194667658775727340618572 []],b 8170358796566654193962430196804827388916590129550643569285027138246750 []],b 246554974652356459114482835660603958826437412546132327680347215 [b 1288907980224698737173766051055892043664449606525112908213097027352147860 [],b 2754657129306447862962576137575850474830040666206104412596160485083527352476180 [],b 187591098436490891744033097166751584482139089342870298029627680731245 []],b 16159319558518850873577919581981132308748698769095748527518473620 [b 27802963615436839344916960312248226712066149318193889501092814127706834125 [],b 1322673990681530326361773992580741041253291113862638105605154627253418670 []],b 61277179331296408634054260810325366413409822283100927748120365 [b 180359984807681500554449758277817444963025294213366640580965613927865027341 [b 137039599843734126968236161983515458222383817041310662044976936788828383378690774453719327241857630 []],b 8833998276928594915870443525130626683340359301694121284454490994623927578213064 [b 5319506891787854035530914250038096238137615470197377178594583579045331038536187989952485225027148376250 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_28_9V : checkCert [] 9 2 1 false [414, 28, 3] (decode (List.length [414, 28, 3] : Nat) cert2_1_28_9T) = true := by decide +kernel
lemma cert2_1_28_9 : Closed 2 1 false [414, 28, 3] := close cert2_1_28_9V base

def cert2_1_28_10T : Tree := b 179390191437495112256378634744376213920492414199398327346718502 [b 10515876811861327509865382639020847925654872064377756227364285071 [b 2351363220029188345365105584645230611697492369488326644155999180485975727736082541 [],b 23148430301827499197166867940765138245113666769831138459616148162830127302758461 [],b 2467344158396481081417194463970261632700234404855194798698592342281589347876527837062541 []],b 5010637429342943902594864570336403463504013918546239923127134628570 [b 1148003789393311124521843591364552225712724963016884079817653697416027286573041 [b 19721554709108737584869148325523635909735272754112277062365765945059810801290727862503417 []],b 11070174429536475044852239269988493364048550146327780910942827163452870 [b 45256133853049525706133981189668513325035277500753264116235394604888963639027462358071 []],b 1042629531655637122266811186632553935329066313310229473854261408827720861453 []],b 2041018180632965518068648919122622948825966584668566827760821453 [b 8257965387205490754942401042123364491341110704081641426794993431288427125483760 [b 47633297089573819413690664093290366574066907025640797345284813196871365123618734927472816503 []],b 674200601235481736067738405537871227398705332554900249985438827372485160 [],b 6082968096646464645420401746656165491923449523804363596621616314925635527415728063 [],b 6083125223348994171468557833681560647365369169169846903110184983413315527471826503 [],b 1151548571899761630285456261835422643726126973701895992009312348430127715382046 []],b 2090002616272733932108642894446935251994742090184453324727607824531 [b 4381456743644659830166317235382145337143444399567201059658765627608137524 [],b 2620139656144261158830217702757782590438179462223608889442183211627805214367 [b 181102738672389250636514456767789611916815633790213819586268346545376006299527304587162 []],b 16194913193138856697978842260857987811004725235566108227815948858727618352740 [],b 12602419567809174490975186719107406255374394486779036371827945332527831250746 [],b 83721891806746478147109052906258731588442269944845616300550222727740251836 []],b 2732465157153296533967895151446894703688689195222374327450287361 [b 20833403214064619581414081266521155637461406704089799931091327708253641 [],b 92317993700802984867524021261373671281138491256317381486953354523527708254631 [],b 1288754271259711468138564999917332110682166315736558779332526727472038561 []],b 2732465157153296533967895151446894703688689195222374327451286370 [b 22156525423741306502679903389738029189153270963094742421612927618453720 [],b 92317993700802984867524021261373671281138491256317381486953354523527618354720 [],b 2577508542519405827740259961685130542788338464103350137406587527362148570 []],b 261474817713351345991826596249109217513300652054911234027367485120 [b 24470072305455487727312327494404900238362644372270539131794570261427715382046 [],b 5610066985990222667616486603087167029207309523268385803329117445674927374158062 [],b 690065664455594464198173033112817704912351619473061119658210227715284036 []],b 3237131743337289290209705500153652620620497174324991927851743620 [b 28473443823423788784584036458428583789149169750465570959685137619327314756280 [],b 3824530894199176133173633689424709447467695712692400785103688405253222888327314758260 [],b 75232296179356983127848397658686660025123347852243731292974942829981456327637184520 []],b 2893578714030508929856149019295182398032740655877313127751364280 [b 55044859260550887829130021024005276416522121752352910705643671534005427315648072 [],b 61665823891362340173401441823753429623276295967933397041860240618156520327820451637 [],b 411402566746736529734923031088571438008637069269926847144054708712659327720451836 []],b 3476258913513276322814391355351290161165563618107852330498083627415607823 [b 631192496471662213591961010308648342279430956067965503611481815160036982022690627638072541 [],b 2688649792223784278365322237748191557650972622200134095837717427214367580 [b 291496848738236062756603834090450513051475499008146918555564137722387626494415327760231854 []],b 1395464498442722988971077340290932628464845057408172581844015826566076227328706451 [],b 34453289879922872957314887173694320985232934271153769341526753857127805364127 [],b 10330042436647705392042815665297238069661819503968804201658491827274136580 []],b 56089799568314708223823720008948987556801744722402627825403167 [b 5923035144584925516578131292804424916278074080279197063182381787277627471650382 [],b 89916015475026241053773439498171629839086483384047364815640765684098227341607582 [b 165511213865959799908866672680030401631511631585550905588085552859888250276364033604927764803251 []],b 14345846713880708378188883174861892213700770674444099359780716927812364750 [],b 236205807760095073010947538059921656145501534551670389126092414685127826054137 [],b 53374342265366547605473264116726238574690681158419964526178507696973160627314758260 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_28_10V : checkCert [] 9 2 1 false [479, 28, 3] (decode (List.length [479, 28, 3] : Nat) cert2_1_28_10T) = true := by decide +kernel
lemma cert2_1_28_10 : Closed 2 1 false [479, 28, 3] := close cert2_1_28_10V base

def cert2_1_28_11T : Tree := b 1532955048016387012016825573132653346973191727803452176 [b 3851722596781971663996007191179601357138173221485927856273140 [b 10244868565904677629727588610181362905222857880188904509808808327873615240 [b 373338025416088924230924248538829411411784614596646332216707594229008844667827143782650 []]],b 7618931611688064885556006027471696775556397921063727871254306 [b 209980078754929779663068372755268806519980899298834906274340508227821347065 [],b 3261198617673219856572563462953267320363343264915108293185821069399327861352407 [],b 270492929521543908210750414289652150063900225146330044561155905127840352617 [],b 2988444151025440375613224377172490010569801568080749194089027847321605 [b 17551523731829898903387765321074014756657592150320438128030165378651050463261427861352407 []],b 249845617218856890341229636429230390185829824554773247586494944827782561340 []],b 488141521216448048505530938685679804991734951268220127718204365 [b 10922668107242744673363115091110297787768073034577889867803798863288427253046871 [],b 34874141046933370432091637415187444006995016072605579424484625227516724830 [b 11856431593187540318932961650203469674218786714456365823363770550406743153592127532748061 []],b 5388582928295597972868867895987141044568267247783884646701880227364278051 [],b 101599712983410163262230750785941613757059401287498050844518915774888055627461725803 [],b 2340484591142202698531053304299344591511486975823441484862640205822020427547162830 []],b 488141521216448048505530938685679804991734951268220127716204385 [b 2730667026810686168340778772777574446942018258644043910508132027013227253048671 [],b 8927780108014942830615459178287985570716929097469823223030326954827817524630 [b 1548523478199904887912918176351665751123082705046989616173287495691427844027800867627421650783 []],b 7616021277357117271213448623310244568909912061979477102900238727862503417 [],b 396497572013325894842644747905610453257484187181172315098975089997943627481725603 [],b 2285629483537307321085118026660143666535381664103750161414128472542027547182630 []],b 24641382447889096482532889344595846191897070905727803462175 [b 3460452778489035126520131437211332106693425071527438596124127847321605 [b 17551540293325301084324672382359437981244793227261434749981870529958727372830027861352407 []],b 83291746648179602141191200813874114222387471210301459896861517027430685712 [b 8933670302226103349120562320650435053143581483912193415863530798708127656373727620354781 [],b 298993098846556578081833324541327280016286790803666714776842745879311565227637420815 []],b 149445958068310703440418372087543051450428942455349142349710761725386462027847162530 [],b 52292044191796362715253152298334057633127895390182175043546107468192827572816034 [],b 1814788416409177948418514353527201862732491801031438189358409130989027830471625 []],b 4189793605574811027371360798367087080194442269246706483127754803126 [b 137536151714709775377964053501141818583604443143063011651512671956027781502364 [],b 60785787208040868432618894795666648849095589179480516159106314018381539026027603285714 [],b 11672609054644137216547751654344029260143559963824592194776948197880134276971427314268750 []],b 4040089728102134835412881711228389448373932673744879027871542036 [b 2335985047995936579406770647571635764782038305545890409781721136177405090663636027850746213 [],b 294543601730415587109805086896109093882020141547459716170414061178282227750834126 []],b 4758951173139994831333790417721766134727988620154067627650847321 [b 28358484529143859148853373393565477024005696115160458673140051665127630248175 [],b 432505508494735960103332818221123364239016336777259039152056127714823056 [],b 137253643217780798672061212036094309901606605351652000826774675327784130526 []],b 6509607181035665131507062835990949194107453930822031427630248175 [b 1710975437687991667358448870999560203783222946597094978026504252127621347085 [],b 574621812042222765056838506418711631496027564814932891629515255531427621347085 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_28_11V : checkCert [] 9 2 1 false [150, 28, 3] (decode (List.length [150, 28, 3] : Nat) cert2_1_28_11T) = true := by decide +kernel
lemma cert2_1_28_11 : Closed 2 1 false [150, 28, 3] := close cert2_1_28_11V base

def cert2_1_28_12T : Tree := b 487928434631883260317860877380617130816639795127567402813 [b 32684319226673917721880872477806907034149835761158170027567281403 [b 5367842209013153371708432856285587695733478970780361673822561362138927587136402 [b 44369560731562624906405323273331469444641681059664319865770773283141794227518462073 [],b 8958062929406230248386236854262908077637550585704869791372510029677400410027786042153 [],b 23252565453845133496116427302361056594188258666871898453052102507376608893909427812640375 [],b 37495597711299674271045362685989586080896076836032387820746435499876651870516431327807132645 [],b 12199234204098931584656365218150173526915599046521832473338822134279578033021566478427812670543 []],b 939160202417937509758258110372750668018063763191303548937809376827807621345 [b 839264272607749484833997025498304558955777067820583477506810299262618748781496537727674803215 []],b 162477381576320855048806045297686438620995273203588596984548407535316448227605728341 [b 1803496467239922338532107452582345193845439821059211227091331505340648679834387956285654498627136875420 []]],b 4386828154482402021395121756548968599463953958385651565213333427576284130 [b 671407913778688976384946635512633375060112430687464701692801458343527584617230 [b 54404808724256626018714360285034249075941934376661953075388306439556420864513627581602734 []]],b 148788346921935199226108035170101771375226029267690027507162843 [b 66829283070674136815244840222099664781492929362664897213486833327587126430 [b 242643227964952760438297502504123607465096181350722966732608041296193627802157463 []],b 196659978579677469916096995720951397298144910857515278042427506172843 []],b 18598543365241899903263504396262720786764390023504427516072843 [b 389967863885313153162722619286825646024472577281613575934196027780621435 [b 12506051024969551592366361709832451560475466097530827026365070698715147746627847205163 []],b 1573279828637419759328775965767611178387800373180660267124027517062843 []],b 937690611628529389290232465044658420526510007422446727804527613 [b 315160703662446936532067650995701970775790000205970466974527834027156 [b 1131162116716074032339237178424728206749927029260090888848570375482280472528327780213645 [],b 8630060214554027402467861302349763609234082739482009026759874116355933927680472531 []],b 1009422081123592958203936296641181281645317207556906254087604027807152463 [],b 3007106006765134844571458507209659161466650187758944782509627578021463 [],b 417207211968344867648769304415715558419978039212353103556674527631247085 [b 6195094478350695524762639404249284002014691416667450177502462973667713332527540782163 []],b 2859713897740796272596841100087926318933812432487170629910476714227802547613 [b 109420773911626894147522206636482634357284733033931902441210719913425295054427815704263 []]],b 2323744918262836444292805482347794481896694235274027578041263 [b 1910202118968308068055546414797255252542664464086468159629627578021463 [],b 21405733845756315398096122712104688109705973711266882701178483427354167082 []],b 38130295446321302773679284149566275018722638950469844527637420815 [b 10264354017208699357290478567604520970782362504290070171663427253476081 [b 31203080009170919099600252887620346862431201501637268145461163232492613480027517062843 []]],b 28044145382607316817608347757275443614349068789904427861720345 [b 480873586657792773015717562591980839599221386610430070495606727870623145 [b 3005549811773043538002452156996292608306434283318152306394759772366819297727807132645 [],b 199852728001946909573605310259847611551056950811263425916981827817036453255027867253041 []],b 27937109669097309888719595575865497776078983675361103030202427516027843 [],b 757812137764218068418894447787957824461719267558870796678251479865827253841760 [b 4188990639110054632618731198132866097216903034242273727985003713965123344180371644910127136875420 []]],b 1169144557327056875268965897014758342699353303184427871604523 [b 10718942040812940990511511149284598831307172474775218365903804127302475681 [],b 1634277384884348625048896897857657390590243834630740653492027815704263 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_28_12V : checkCert [] 9 2 1 false [215, 28, 3] (decode (List.length [215, 28, 3] : Nat) cert2_1_28_12T) = true := by decide +kernel
lemma cert2_1_28_12 : Closed 2 1 false [215, 28, 3] := close cert2_1_28_12V base

def cert2_1_28_14T : Tree := b 42641359192026900518913507622927749220515341532127712463085 [b 20654372448276203854122328351725359741747474070306806103464634027402358671 [],b 8994480707907826250443432971496013978319969988240976265571589027152364870 [b 8975309856655997508510615723680929288656351535363357187368582310724576927621347085 []],b 67679116705597532480001955151756153976107146003021099281743949721402427807154623 [],b 89146163291800532717250141714738989537953983598257495876701506627421756803 [b 1253996163956481696201915256306540658401613867208873891109409150717397743491624027836751402 [],b 40111935985231961347231649680059046085776616766433744888658201194657604394301546927780321654 []],b 1264617645685985645268312437661751594747490267775621818027803542176 [b 3301970530273606767719694629616252956201368185516575488932793551850601672807195037549574886627748502316 [],b 2791412996284140161205315247909719909632933649952875942312125488066816827523640871 []],b 5313525386330507077247432023376334127665056347764805309327712453086 [b 116161559685616706405670124622125042460047345952721868642618540718793378062651624090427620354781 [],b 390211797025016927477707245255832183838672424543728390413210843514778905816206288958127407816253 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_28_14V : checkCert [] 9 2 1 false [281, 146, 28, 3] (decode (List.length [281, 146, 28, 3] : Nat) cert2_1_28_14T) = true := by decide +kernel
lemma cert2_1_28_14 : Closed 2 1 false [281, 146, 28, 3] := close cert2_1_28_14V base

def cert2_1_28_13T : Tree := b 5211844269356104998251855279227635786734385727623048175 [b 985960960256354649392269896404350473284668577666278827658371204 [b 706169456743104859688378314985355900382257275838619377372227426713850 [b 828970098797450535514093387718519474097207614986964204212092431756967963227504617832 [],b 1076695444978349786708479560997000118449426121751148249817932946993433587309102659142618427752308416 [],b 31609738422284198650727233517808713179845382540638507180059354796038793827582463170 [],b 6230266923179924357465032456850572876858970525613083873207899239898414116094032445147827713028465 [],b 55592653035797442571785475176000170081239716006424484595680670435389859322816321127785064123 []],b 2663551530587718394112336818194315758724189034948417043746477627708531426 [b 429251280698040247805754364979113574865608168124273581646370645923891552874959095279527736158240 []],b 669661486986284498567434779020361414276401767179668701435330468538027820316754 [b 229483733832843575978393365975470187921905680441675055069103326065726572397981143527708125436 []]],b 536104763714461560377299774917661697800447996638960467427605384721 [b 46432236520605143373282134011032490199258594596092382739326116713027763204815 [],b 32302953156794134810587001554165742112754501302945587186272531627675308142 []],b 114826270647691954096176564442905004332387887843353827783520416 [b 8706116403594469143591755755464787585611626600471994690502823227765140382 [],b 4782506374827340927969917417443624518446270941158853545015586502712051031527826154730 [],b 58348282847744698241735524480370310756542814702262010571826797227638570421 [b 172845151059589360097070038112771441194200531438629466889630463006627617843025 []],b 341558353625434982548211178835999457600922684988033364816858427614075823 []],b 117519315585855220722334160488617113043148794139410027181227476850213 [b 1630592823311567621643817507064018324153749712336085340773962762509227830261547 [],b 27406111502873414786039060856717206055131456689078531510429497779627302567481 [],b 22710155448789486639068588582437070523337871794849713587290387627860254371 [],b 4574308273965977781746148461868439534646139866751889347675893338657327815023647 [b 1882899447419510512340608698837654533667444898302720541328184398985865833178427706582314 []],b 98481636830065997632692227605584208493742401940929104398047770027508264731 []],b 437382761424546303530698086301911651743473667552427671840235 [b 411760806536663494706525070444308843165964598698435062497257027631247085 [b 26623209684941311742368409404905749637186957186777429755001788001865185293356037069219946562527847513206 [],b 599335928401484925265907878211027878044057204885034183804117217276068832527578314620 []],b 44948368574164920096787371146559549429963180352874221992401332825606827523048671 [],b 352800257015344789648240287141418473570236142437053749685827254731860 [b 482230043839512026636836302165268111529583939326199898384814888106295929969494527862543071 []]],b 117519315585855220722334160488617113043148794139410027181227475680312 [b 1630592823311567621643817507064018324153749712336085340773962762509227820351647 [],b 27406111502873414786039060856717206055131456689078531510429497779627203657481 [],b 4572586644652463715192317932391971805687909609244364835218267229869627860754132 [],b 4574308273965977781746148461868439534646139866751889347675893338657327816032547 [b 317737291439999031955637905299918939713250090424581163976400999470829460627769913562427820354761 []],b 49240818415032998816346113802792104246871200963386264475667789227806354721 []],b 1264125221003520241589986822189974786952821670704127723146085 [b 10367744308423446243125307849183600681590329304885171285699213627864051237 [b 845619196816968597801396821717297552079287682989747832264788758474504143854646841456927561374820 []],b 524887740403262549136716512955880755786871589026682713984227756412083 [b 197650041967147543185606518426312110324252085147760645041356136453412227113974298927184365270 []],b 10513756469473610749863850297635059242831957697643680933362176227253641870 [b 4115975533469308970742112343691166311587834065645866253132520571483026868900707277927216348750 []],b 706213821861589547170828805507860208305506862969732975789406527847321605 [b 4782635364047611010157817112828920105832616449880375628142596627414555494827561374820 []],b 5656930273054197569369050800868803932093078777812920960333627508164732 [b 12432383594449665110438303601075720832263352738901291616356250150224616996431951617627864051237 []],b 197078566094570780589623409590276270356760371643730556647011821627485716023 [b 1224671074450925361402374399214158740278963105297698020132792587378672620071227758062134 [],b 612304194949730703703217250267472726853891126827265567458706067249167257190827673851402 []],b 1398529090789708635187934963046092134961571738709203627802354167 [b 2011193425453057870072516697552184069984209939505878743997176840595736474927516384270 [],b 414180758362105776237277591677105572280066024925396307513604446384973627520834671 [],b 3037774851064847814289899892693841767146530099460017157979282789040995232731227806145273 [],b 161686026734795623524461889465684179404083046311185389771969724883409586840685030827876153024 []]],c,b 15560651617106674394141588077911554792590875979062099427508264731 [b 762325053172862265503095375241700693702282088768274257954157849999400847498927384607512 [],b 65844802538167951568501233590175033647674132391677144480258565862827506287431 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_28_13V : checkCert [[281, 146, 28, 3]] 9 2 1 false [146, 28, 3] (decode (List.length [146, 28, 3] : Nat) cert2_1_28_13T) = true := by decide +kernel
lemma cert2_1_28_13 : Closed 2 1 false [146, 28, 3] := close cert2_1_28_13V (add cert2_1_28_14 base)

def cert2_1_28_15T : Tree := b 4459916231642767479131952507700442535693516727831247065 [b 1830130709484124430492563721045983992419813408182527874120635 [b 676067415553025698569022255403806108509649328368466188278463927865204173 [b 15736095001251763244240522483729724271922716922474973060906664975718391526827341708652 []],b 34190168814174693564818954755089554450771021489823103132373153927518726430 [b 9170538580122238737501904659908739058373214315570632925665255454753901927853062741 []]],b 5926044221975294393178133860166483767067876276117286085027850372416 [b 53754690438219502733806875039697591844051721378435075528614799011627830245617 [],b 25954488371805063915209576952218193567620678808544555607612744376816427850723146 [],b 134965135355414099149401942903463428695641337239240221962266302292327831472605 [],b 27525581918344002744296921824897914838881461735525234474749709927803274165 [b 233983931420127465828909964103263265162893483017380204631690390081085491084616271910627805214367 []],b 2065049889163303694161300481532731725605590146748706463274816884027684750312 []],b 9747814439621989592064708192659035791058085277217327834160275 [b 22580441387291173243079168322072819929183718177220184989419327532740681 [b 63168083604212957149072193943677961843930229175018208913837946159127285074027378640512 []],b 87403008154291138457410102587186792041388812327439735787695072981127238165470 [b 2028857759491013856722453800837370390637363573097209019353211689540115301714027378640512 []]],b 60787344695121562980323096924250850984717666290875527870642135 [b 533014071001443392666587952059632169292332781012728943547925306199796027851726403 [],b 64325546548417569478566804851835668115307426099990408400347706427570468132 []],b 364759201173970413064052670048478410656152138027815527821347065 [b 25783355897838754491741069913669591089219340803396871522843845829181227850723146 [],b 136451565245076050897902758465405814837565816113513771662168100254531597627581637402 []],b 3659224053193204606839859473819289059690139560081827837120465 [b 128801185985388157289070040222988030391167468831461851770519662727765028431 [b 308951641927448551918587734864036603880575557306786868219332235452463503782627853174206 []],b 2228523806079826037823433944929894230518011393566056708369188950827685231470 [b 484588278016559850055844619035197918540029017630109801843712110972704079105627806154723 []]],b 3990224188758461327028899456011631403007030141850755539350827581637402 [b 17883075078712377327096400213809594308828874892089344864640381865927870642135 [],b 1144516805369456513733186907819947126535561202018365249133600575657927807634125 [],b 442564243128499395023372286837660021970828490221939722302019441327812734065 [],b 64326210138245787276972061860072928487516919845326275199082918527574021683 [b 8958917569513234864807934754358223727129553669029561596100209335932988167626199727658137240 []],b 16520217445406884920058305630718155996421245648945746259381901841827762453180 []],b 37716575423910047779483526070726944705101168086827873160425 [b 558764118702229229110199632386416541036714647976511701468168712327805263471 [b 94512566972508645073829696924168547292553075719281481155067547422995998691194427524081673 []],b 21934234855572672729245620806697258344010816093119808644455172533727304187652 [b 3142063456285103176121839794095571606007460559243704652301536944859436931431495098225327235416780 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_28_15V : checkCert [] 9 2 1 false [211, 28, 3] (decode (List.length [211, 28, 3] : Nat) cert2_1_28_15T) = true := by decide +kernel
lemma cert2_1_28_15 : Closed 2 1 false [211, 28, 3] := close cert2_1_28_15V base

def cert2_1_28_17T : Tree := b 18706152983288662242580346721410531212805193246586027675041382 [b 333301030702487679806569307888080007442621799449890474378174520227748023165 [b 80916541827735923758739816687001253263290126228556286667240265887223716420325658427286573041 [],b 612312590952171418960089971383878809598946335219786474093903621832014699240327768312450 []],b 40095162515647780814357841591827635122950527741178419727427870246315 [b 2416323052258807882093384906897153321625100435983892068475848742921944013627516384270 [],b 2967451014148855391414806783524972044725510682133607479278980687880065668518474927780213645 []],b 43315358772827658955827386307542592486241508439502449297579530546464427421386750 [],b 10760393236995213104477418325777603557068486077502769781955797005227832605417 [b 2879870651605475128507587482727919699466831954991247883931123635297976738227702658341 []],b 1392908822447411429582124867076318118028705775732415797687209027420786513 [b 57404110342767933159752658920947411301064186560190862047498665188882071422116404027516384270 [],b 25677698595364348205982182977563650835308343271134003292663847905617950827786042153 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_28_17V : checkCert [] 9 2 1 false [58, 145, 28, 3] (decode (List.length [58, 145, 28, 3] : Nat) cert2_1_28_17T) = true := by decide +kernel
lemma cert2_1_28_17 : Closed 2 1 false [58, 145, 28, 3] := close cert2_1_28_17V base

def cert2_1_28_16T : Tree := b 5211844269356104998251855279227635786734385727823145076 [b 166143476158837912375594572583397222523310952920262761827823150467 [b 2015643514735393033388576372588959647612247024259385156559563095527854760312 [b 302251076044132237997047778539200761826477900468061582926194544050972956661102145727560627476850231 [],b 477152711859391564453683795760536961822528826197368567283687536717663295264619327702856341 [],b 3158126770572735197634348373141266003164724751518444551221887753945296874340641657827760231854 [],b 434053049523808542220609370466821501710475878505083040725052523175179801375253630908034056872027807256134 [],b 883780579105455719129201288140734819832953891136361691261313099783224855922446427615073482 []],b 11313214987116104464695377516282680575110640986503425300649862540221927437156082 [b 104377794702109268584881097142660286663224881607391356261997545905722922804324887151216909027824036517 []],b 671098134178141403454484740685412245312960749465642252784379742127473065182 []],b 536104763714461560377299774917661697800447996638960467427816354720 [b 760802869231476180965450885781787363556532042105496749664275215791526827836124057 [],b 164089910367623598654757228892354737247665067329553914754470827284316750 []],b 3417049675427528365800891310406449932429670851627870541326 [b 333299283314958345507005286254690313895610498184973636797582829227123567840 [b 707186715471047831800942731297735884888713702130198005841863241177603022727428671503 []],b 10151873142489946463909338011994881264772922253813925375347327870643125 [b 362616596045238161288244598096710923813325704595518070168479485867085627815346270 []],b 170999876670575851741911835471395245497521769960293824552954113127720418356 [],b 1713248344272494675523067107307284861378529545244933279893490394027802316457 []],b 111988419294485156806425985866194517423989201284988127748302156 [b 343602276016160324673105179713224211400429880333639296685415064023527472085163 [],b 53871356356185095699646233353934110591139565896072917738787182452199227478506123 [b 1415063637171109172370157637109730597300048851177630818630530036152363008827238571640 []],b 181920870053822056274543146981536967692500737406345001519801243065727714263580 [],b 364215057986475945932730481807320036828434291481473631088026230727745083126 [],b 12918576383830471402159586839410017238280106046679952272641593762470827213687450 []],b 40539723281503592858102977386807065965556032520180527842037156 [b 270989222005764202610453997858868032666805346637295996896340693537327345076182 [b 23647658523849291574756171414704952091750904837947762439350741261815221295621227847205163 []],b 335298142725176820452895879423568643809719391718286318968143925827823670541 [],b 802300389085386858010812795751957062058206286405061688170870727870532146 [b 9038356413780008155024943041106491144193363939010446745700485106028307727853714602 [],b 1256898540919884745799521863167582439888033655729426298656803426885418135736897627675308142 []]],b 55994370916068851573847555064612000556151624452373727746321805 [b 2748831546985336632469710785069131038104130820240915793920092752130627472068153 [],b 63265893764333764830795274959112889842856023495728103768146048427518264730 [],b 41590259876267960943791628043090697266053753458499748735566234727364781520 [],b 782090733095607312117601834114950575781500160767773793008830172853547290427476581203 [b 17883110427612745932272511807184966599988126101669371122517737805966296648833677627265187340 []],b 201852755999035881254354322143429184090374750101539680711107627277227213867450 []],b 39503891234466754826018372481795241877521918358527723048156 [b 1345372761034843164547858618231662199599587355536846068096910413627764081235 [b 23974941882074728645507222863072581424979159322470255252780282858189736155023283327570846312 []],b 2683244881741273125136837467162774604533051317363400317615291203047227587460321 [b 32940235715576883012588796140971267425917880282538124322123937332703066949389627416853270 []],b 84108677966370900499667324758060010551847488959623669554152345827283640571 [b 91441728949266202237635654084074165556095673186635089505212762483850479207527523640871 []],b 8704586364767514393421336134208818984432843193388102625081408227816023745 [b 785679088435588885956619068213106731419520313238720271827685677094031162836288427674803215 []],b 44194767758235918510695838067008569255152324006389613901627615084732 [b 55043347661378483605157841935067979581863865047165130923719297260190366771154081998314202427314268750 []],b 50148313765097726815805798233096005541844468270358274996384227746230815 [b 1652359780973377299637463728605243680187141720399884564256938409221608447867179559227416853270 [],b 1552915636656287367861609060021557205223835061487227597023467973427313899327548760231 []],b 2404471666042151403800750428542332170044912463299661027780463215 [b 23731055320998953624548469975519226454910129034188615110202211102331664283227674508132 [],b 1222872512248403821953068759697131543536158544733894127951002952546300044211627562370841 [],b 9333328857065539666392625806158957139099892736086165168197091844742503227658413072 [],b 172891560485499388569145054296359172279971478865229327223679495781633327780413526 []]],c,b 15560651617106674394141588077911554792590875979062099427618354720 [b 1107974034605459504801981672946676610196239396946763443339517600019627756381240 [],b 530318342381819689975377330425724007698299324376498413762937519591227768451302 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_28_16V : checkCert [[58, 145, 28, 3]] 9 2 1 false [145, 28, 3] (decode (List.length [145, 28, 3] : Nat) cert2_1_28_16T) = true := by decide +kernel
lemma cert2_1_28_16 : Closed 2 1 false [145, 28, 3] := close cert2_1_28_16V (add cert2_1_28_17 base)

def cert2_1_28_18T : Tree := b 554339717859763770907866689635608861815603127812046375 [b 145305142544292699030918811494997768558421459459327812047365 [b 3659365369445295586457679037119222828342008571387568168382089778930596527450736812 [],b 1702689846894872307754740296091575511864118513220057354433663927604372815 [b 861569463017394131394294894024650777560156972330292707950027357116927520036199527658413072 []],b 8577407682208890177876866965578791985517770616183281801728127867430512 []],b 145083064943165538150708967511854636174347794055727807426351 [b 326698923747000381481514120875124944761472690181484247118106042727840612357 [b 12043117565627712114187423826385180397664489990554940623162510743227729137127680753214 []],b 450299205170306997730359879749128922612902754360529270541409816089527463705812 [b 371711190732685027339496098880583880366579488320068816588112865445573207497950127472805163 [],b 313434871392859645196468534100607298053321050564426094307914059452934360886811527857043612 []],b 183486014111980022673100269242561149871764545961670259427812074365 [b 9938183445932303852629697374783352239909926684369373510852760391980523198474967003527612874350 []],b 2777952461747744384105627329556207611388332629196993447527802746351 []],b 182382652020691537798217728968702530519929306803443127815634027 [b 24787776754972123407538881721319962130863311936167569403701684027813057426 [],b 13347840179532987824590096182940800590300503450832005850209961027847630521 [],b 386917619938945974017790677055362016381907561151603990892607927158364720 [b 1195906301218504661094737176954643431013145273332920634036710542228961692227485376021 []],b 198000898938468668365898406583490838778531563620157152300160276027851640327 [],b 97191213522289545665958265889364573055624441442080463316700227812407365 []],b 334452739684844971038886463057208239561243260122785342127302467851 [b 267287159698435527049037596332060270443504069979438842031990088725827620473815 [],b 1795953339374795040691231321020125440314856551237700840278043116565466427408716523 [b 15064329125400177958909325355284098033102357651200498634320169832321701223657927281573640 []],b 2180372842261807934749900672342997414932216141670995732791399527685124073 [],b 3688841112776315188770650417728549659039388719434187558887941721576116327408625173 [],b 149803002608346385532145150354732162905200877190491670916120728698442274227635172840 []],b 290161760324130998414249796104021377263216238707127864730215 [b 2442566801557936417866683851004289848166705252008896128827851726430 [b 280407225024226768852450787567762466434114457144153154891939772106854407527584317620 []],b 51984518535228129635901631926807624627939920800060710130917035607223727813046275 [],b 8667691419263096031430280357615722644782932480344634114208973377127820473165 [],b 49269291555936700102157383728118490133789286408006140280336053127581643072 []],b 334452739684844971038886463057208239561243260122785342127302467581 [b 7184347696385434876188343415834960541406512139468246380948093981636525927815374026 [],b 1795953339374795040691231321020125440314856551237700840278043116565466427405716832 [b 5025738945712368001735636383139947574680979565352306448268047122906299328135835227608754213 []],b 185865390134551047560738655440760120525278211820942856525237154637627751826340 [],b 945057409025660200590594960512148456075612982617692636833013733072451021927405728163 [],b 38349568667736674699432749317374370007563975332241803591036675805242020386227638172540 []],b 594295472986187618991157309888122183352389082283022127570436281 [b 219872655115595295476240797443047129248508930130064407041727219127743061825 [b 53926338138677842408778026929533679778624512858800855669470439186017919044427518627430 []],b 1802293726610566472855000983115026258292207472217822974421440694737827704352186 [b 15384156136667771982230739364955185464761159396577982031732299029308075268994623641296119527471305862 [],b 31432019400007816868297137614345665955602427799820448173515633446431169627527680413 []],b 389348260175780302234086144633036042898774843367056136331550927864370215 [b 38947845708150134552506579352202560008093043462470118330368335309226116595037207581427286573041 []]],b 4643369257014892993869848666305895557008183292927634027185 [b 24634265852304674850396217121719985710444678205865331824347274927872604315 [],b 2986781616615477942545462520245956739111343545650430346311227851704263 [],b 4256072274731035020095839420378988315180806323724314493168892575904227468705312 [b 160009724556944024299732409902753650201145929889259292518394213151923777485447880974127417283560 []],b 638817114566743498786667978686988971143809594113183360127831426075 [b 23280025454330019187210430203354906386922466638775771082775333106105961000819427428613570 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_28_18V : checkCert [] 9 2 1 false [209, 28, 3] (decode (List.length [209, 28, 3] : Nat) cert2_1_28_18T) = true := by decide +kernel
lemma cert2_1_28_18 : Closed 2 1 false [209, 28, 3] := close cert2_1_28_18V base

def cert2_1_28_19T : Tree := b 557489537912700350397900402977478650917683127841207365 [b 47536244122215340576419585843460807954336640851427853140627 [b 8370157897779959052305731463298010419508781890531294856085144392844727874603125 [b 1186228060656372082637718400184832968935408011391075282800751525302751097931622936570306074427132645780 []],b 2837410212840255350909502561912926026843177945919685596290419427672408135 [b 1899474754691927346910895489686388565166047654464060484168652899547209459427420657831 []]],b 18572627418468881267773244143946759566494495521327867304152 [b 637855752594935176398483536554451074409535334367674937228621227841572630 [b 241690779502818267523960502023100464448709367032395361593188051830246244910595614827308476512 [],b 5476708594171478535834933616795404910052551874682583112996422409460827854170362 []],b 1510792299163578442272177242825825137023090369304879097575227583716024 []],b 182446797890966576439212105409104587522113648087727834702165 [b 35228489620433065739573237548403455358650243828934995878492823020927835720641 [],b 2674591267230906277360907828499373644527143437367326946649138957627680735241 [],b 233320528498229766136895875860854957213145118524987430868993038054827817523046 []],b 63542039570279603255102714075329030283758385264294827587460213 [b 410830440145673824627705550852952861863872264726056107970608386627736508421 [b 590417616067119155043139269932911716773723664708246120294408830588606882356027814573062 []],b 2337900396169147240944421292500323679844255529556480600901189760427156843720 []],b 237176767076883733490570001213023364689457417271705527864703125 [b 31515546342257945063366557098147385850422628857141134912416827861702354 [],b 429235259771298178719125952623837384938421215323568839428530937886527804267513 [],b 92976403761611703117330395865717751876099340212697731249292557112127647328150 []],b 6998119374455104410435601643381732481133313478070527506274831 [b 1449572232708423350643241686335368409063910642321272819105239727813046257 [],b 245411616429695635508683131801120977408242079773676852550627852630417 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_28_19V : checkCert [] 9 2 1 false [193, 28, 3] (decode (List.length [193, 28, 3] : Nat) cert2_1_28_19T) = true := by decide +kernel
lemma cert2_1_28_19 : Closed 2 1 false [193, 28, 3] := close cert2_1_28_19V base

def cert2_1_28T : Tree := b 285449537876572904415603489136774826224202547127607412385 [b 35679190118089661277790381152497462063102361527750832146 [b 19752324599118296900698065115898449904441262300927723081456 [b 69641349058382203875318998460803391687898462304006730275651801527678341502 [b 1524179777390137018997496104663273997728798684797241038533620600447536421803327658137240 []],b 4026651493894373858106607405901859587363574712481413621873027672034851 [b 1414191081571795412552160635705720504539737972657882511721484061480901581927340618572 []]],b 109365501719780254139581884206460701516695810472927803254167 [b 1905711036949367321347645175065248319991297832023947583763627675421380 [],b 68532319646735401598475943894444387937839086500065654200785827740352816 [],b 1352100296132273326079749958769780106529297712030594879366772027785136204 [b 23206955195119271397831965789230038573039240418393645546124562315933854319598027426875130 []],b 52396876056955038958913213849058098582259149592776152246041482127741238056 [],b 7852321812032156546628052296089713455740275839887031168736427761284305 []],b 21832890435692337085565465142249207624985479448488927753021846 [b 995682257758223824986758014339215208864794196997658682157227720316485 [b 804323011711957878154534175620937628196253296688749018210027345865382615356692019841500127428671503 []],b 172455223031835866387234876960415745304949638768486524147479401027805736241 [b 35831302553233380102621952143346603340857687200475656252372300583416208398427870531246 []]],b 1945008064081575411751826731476114623907980071786888327781532046 [b 1546096024813821699825424234699171021878467169752128519274117946427750386124 [],b 6188050922692535209199259969854262755378469221529624473661263427750834126 []],b 3142560264353958935497276814226789065808799605068584927741235086 [b 2718420238024106565976449708531791513559466296891697965568478480616927813254067 [],b 8096854430801781204376041866422533108356825603854752470563817613627671825304 []],b 2338270087743974561640846077431656417102018132112427681502374 [b 2110852771628975046583669187617822119861013745815691900346423727740328516 [],b 64321681332372220559186377042078736247337325853690246674285357627716825304 [b 825100282819428914415550176323906670376149343903360922730011795446088027016698279227162754380 []],b 176083457011602557459077197493520847900859513434897602475932227578361204 []],b 14881280124792509829134147439088842598379902154027670548312 [b 131957900131166681164833195594739599253480328981397545211780469127712483056 [],b 1055663209349235118092199427155644282431102133194419329152070568327741238056 [],b 13304499429377392030017166777934068247049925929351792572682772527702543186 [],b 6802547810284779156311259512434088807110555948692252787110527721348506 [b 77332203862331286009804991703303108068093534267637425903780847784720588385406169827760231854 []],b 349361646806919537475814393532657473043848349831699904434338705143727873204651 []],b 41696619104580319069923383492747711003130382985827725041386 [b 5651331265256055715651909866623210439113534053480914970868168819427831604275 [b 3116916991468953616932545310317547765707944649723816196330114301625923610727725406183 []],b 790137651964903599778269158334214505302549833848175988952295975227475608132 [b 6560236432407892282358061818225058542046896756835508655875150974365247141875149627812640375 []]]],c,c,c,c,c,c,c,c,c,c,c,c,c,c,c]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_28V : checkCert [[300, 28, 3], [302, 28, 3], [318, 28, 3], [446, 28, 3], [447, 28, 3], [270, 28, 3], [414, 28, 3], [479, 28, 3], [150, 28, 3], [215, 28, 3], [146, 28, 3], [211, 28, 3], [145, 28, 3], [209, 28, 3], [193, 28, 3]] 9 2 1 false [28, 3] (decode (List.length [28, 3] : Nat) cert2_1_28T) = true := by decide +kernel
lemma cert2_1_28 : Closed 2 1 false [28, 3] := close cert2_1_28V (add cert2_1_28_1 (add cert2_1_28_2 (add cert2_1_28_3 (add cert2_1_28_4 (add cert2_1_28_7 (add cert2_1_28_8 (add cert2_1_28_9 (add cert2_1_28_10 (add cert2_1_28_11 (add cert2_1_28_12 (add cert2_1_28_13 (add cert2_1_28_15 (add cert2_1_28_16 (add cert2_1_28_18 (add cert2_1_28_19 base)))))))))))))))

def cert2_1_13_1T : Tree := b 13670654619367577625152966018277433533753301222327830527461 [b 1243508029103019778577619785474910042372604314457527803124567 [b 40836547866670477258689713758186534378746426599702300593374112827871425360 [b 2738294749712289189340915862715776718752763813984965534126279598708827561742380 [],b 108900461627407541356232823190238101308623504689880594148729260373297348944327768312045 []]],b 4676529000342918212670421178528485066405725458724227876120435 [b 2150156555234729862743926923666228622626350753776027785717831227608714253 [],b 444458350905614597124161461866158676530444832605402150297069627254167380 [],b 227675521916279897851758419714385058837819556983368236030424788027124578360 []],b 598595983062768591612670859985298399039286672422794627841602735 [b 695247570374651126786169958896453201334982290886572578032673782663227176542380 [],b 548316593098659690050552929718965882996241919520592165940061339866727618234705 [],b 11975880721885715905138203927756964952500302275244959729819827786403125 []],b 18130783555383377024949010502080865390575702890727876204315 [b 463507600199893961671946654846954974928886425793089606540720296327843260715 [b 2013148841551611654157225650790716849684441998315008368561619888569239907291227176542380 []],b 3662644962791721561079686894448484543510831297583605096194376173627467150283 [],b 7325077135415195389549821304842016984025142063227918379422610279227146752380 []],b 148565058745117559774368710119143431547694656314176427851460723 [b 4369120515385915323861535148729694536393894337389905078062193630127374206851 [],b 331640809679696279984701585680253370364618085461345316457784227803124567 [],b 64665034939996641838105433535341760713777494128394425327979841127638154270 [],b 333577745073205094568268624532068642327520954669087238720827418752063 []],b 155816232777090947296874706453942890814975165935465240919727431507682 [b 1777858681148553958779093872368678271041167997749846988048045627618742503 [],b 1029838166946157722016679642185303563406742283584518603636123341627785431206 [],b 21429598103192916855652080336541201485747098067842547895519597984827714805236 [],b 40841303215235905301036668498300538437905882407246781246097165627561742380 [b 32252671085408630160811782475016996443943751809387742619203258108059062617827816204753 [],b 976361082895061055527166735540465932995935500302326666627978998075893837454427781624350 [],b 5505198255827868765055319355771412930470006954675544672831190399629503139382186607396697827251346870 []],b 36590099201485498829179367084821213566047448601518554963331928253409792827734561802 [],b 7802279913558189149892728575364478151691418157616805887236699463227618453702 []],b 59969040864682478089575827590578863643406668742665220327657240381 [b 432191659703653863319182979225544298924396513577796520303015227614735082 [],b 139568014189455666787401041486793599812705951574946925040361970690024614459827678042135 [],b 900200966221061840263171853973295491943079296103648893318772027618453702 []],b 76621026416835062300544402600898819136077930333411210627671803524 [b 2318876090957775765624766957651227373283929706401251519255431826696616134124832827518743620 [],b 6644482658158729531669102860242292316791213156531125373645987080150292327816327504 [],b 4350206310295441564515519588001388319386444698467781986549981615806605627856721340 []],b 914807024040344302873380715668109134348933712806327785340216 [b 10809499319157149196585952744197054001563763893547696964088747427732641580 [],b 2196606477768131082170566906868760381341902500158813191707565627806417253 [],b 1708632963680781762827370192048190757820862127656502839235327185727754830621 [],b 2179754344946195571276760993375356306614771832232440312557671227638541270 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_1V : checkCert [] 9 2 1 false [178, 13, 3] (decode (List.length [178, 13, 3] : Nat) cert2_1_13_1T) = true := by decide +kernel
lemma cert2_1_13_1 : Closed 2 1 false [178, 13, 3] := close cert2_1_13_1V base

def cert2_1_13_2T : Tree := b 4459983489544071473574777510027292352372735927841702536 [b 393991544158394820851809545587381282988087316000427865170342 [b 40927979022310475710221827988228400477256516401752907324002055227461570382 [b 130482369656450692095425787641867739396491664888516761473361430185481207451560927750386124 []],b 16979286276511481301985030996490438439154595344829901119520487227871605432 [b 1585380565753380426197678870557908001500226692144117411496762591534398495069839694727865204173 []]],b 2989082008028284587125750326876908477136416873494664927803725641 [b 937412585834870356521274714246996099415698131190237634781225541027683702154 [],b 5153564588455068430547135740504583417527086459767762213462545827820736541 []],b 1197217651502088108904047825998758623493238584484472127871402536 [b 7749027934961753282934055899568530852147005356887737856061027871403526 [],b 1811829598461462191480027983075284286247075727736877511008149793643427804732615 [],b 115880581629862123025803077634024596275358536063420149570916029227831276540 []],b 3912050158661245670183681731199866436847995375646627682730415 [b 138779107823478222434155376192749084744570579391444419986160896179127824307156 [b 283987991946051397105234324852641529960711961672725312006063625520383305545075327628704531 []],b 40616061734646889214327721846589112817874107354568842495211427632507184 []],b 7887764635534486395481697041555821879575077955415244727834205176 [b 115880764528331091583666713410434748374227303013266910910166307627621378450 [],b 1603895974100403300656419190828416376473420319142913011848719086803327804732615 [],b 131990753082203820112735553316700618424865612010590188110617098027862730514 []],b 391785127740001412487672616941458974095692727018677878889727602534871 [b 776715407799613316155961443431675541853366856317937450119444527871403526 [],b 159419094442127683924052074561008751913200155455226383635727871403526 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_2V : checkCert [] 9 2 1 false [179, 13, 3] (decode (List.length [179, 13, 3] : Nat) cert2_1_13_2T) = true := by decide +kernel
lemma cert2_1_13_2 : Closed 2 1 false [179, 13, 3] := close cert2_1_13_2V base

def cert2_1_13_4T : Tree := b 15139099985949233056868557384170633781140652003112007002727867530412 [b 10492886692242024010738113048489435260707557556859861199129090227280635741 [],b 86462185971740908454580567010887148952273593948358102598067849775387827830576124 [],b 42209926637511064677641377567718064049957882676425528033382258383027380526741 [],b 5409332374692740482351906844677608291656572087035934067511631027820675134 []]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_4V : checkCert [] 9 2 1 false [481, 243, 13, 3] (decode (List.length [481, 243, 13, 3] : Nat) cert2_1_13_4T) = true := by decide +kernel
lemma cert2_1_13_4 : Closed 2 1 false [481, 243, 13, 3] := close cert2_1_13_4V base

def cert2_1_13_3T : Tree := b 72730813465885183400213356871819786112879239781027857604312 [b 598609804453242402751402423399747307000071110279274027870514263 [b 12004050148148246032666275696159090262336284215815990930344094452341535715040827612457380 [b 12263243935631905931033435467495306428552967146322020101442154705103519236864274262827826307154 []],b 49505232581647866484089077938641134188741457704792163091903776827807145326 [b 1265126900307782767207719185620219782790756639634264358048409771195716612323498827821453760 []],b 4259768947594901100260535121891380099290769513333774224599162427805146237 [b 23207934087402096386175902437465202055965518464202391839982601191213177206199027253418670 []],b 137024593107897988659378548126221472463397240263700807636763188484612327287056431 [],b 35147658700553422081175213101636126570136184251500758433079394424227670532184 [],b 7877894264573377818493645957278152455532142732750455331303471127068962227381425760 [b 11672860836501375396726821501019400975600414896229550186045485316147068922301227253087461 [],b 1142735697045969621094670623987465156750824519538766418286571573919706290547669127287540631 []],b 41308398492585230331040401358049752569568448248600764374873299327132647850 [b 7854805681431948847245451675289892232613396270742990330271463852511442554729712427256073841 []]],b 9531989256461310925163990318743219706945040744695044327836204715 [b 264189968364849712278911208638597274334816317523064275878737319353716327287540631 [b 34634717645455917817159288146898737076716426818502284169219681032959391504564184893227286573041 []],b 588024306820961659668326779636825752924474999398595738127696884771376888527385760421 [b 94955380047672910246113969283527592556276564473236684126706808363995360776693770027702834651 []],b 27786302899123245872364950035493585566702358484731344076088227826307154 []],b 2440332525010117281603617902347477808616694030356096950527867504213 [b 3992457698931278375876779080208796054013509664687473191026978574727852043716 [b 37355618029026580178483062430172404805237659478646672049607694718149228378027287540631 []],b 20614080735239988628265480562065425822956587820232293820315323527820534617 [b 394106642058032599316392065313172348782954828575891222916807824020098166135027318450672 []],b 20489742764342328354000376308884252662416075263590780190422791527850647312 [b 11585587566791927804417193836804385509803712335707421506253517395355317917456327520681734 []],b 123638911617220768542703601304109372033706300098079231232827547163082 []],b 1840729331136702277666248145444352061273202664809405227846150372 [b 319299133708212993849229244812431435773786738908958162765633927825037614 [b 817273495177397968253245520614631257447588595234042092466790192192365755251680227862074513 [],b 731038549436716557789939640096054808746913468338816975379998850844526962349227420517683 [],b 97096063299819824743389964885109060309165853029786918996946953838973254227968439027253871640 [],b 12559147687912026037897530303288564899555335913839478093551302532647188017216163914310627720614583 [],b 19058984271489602879040398442108181107103857418085392596403840413535505374772347773416027348157602 []],b 1042515642178895752350510885526980335059243570623186204018742456148527384760521 [b 8224139971640446258097534157263741662311265496988670655017422739761009496691158927875620413 []],b 12610791863030263997698297334558502260130535515201355643301476468027681570423 []],b 7989652086327266752806011536908770022726787562455965227857140263 [b 7873992128433357482799012818718710358180729504883915600932264327248306751 [b 281362280977489244862326375602291404003409100179501068152459899808377835476815427746835021 [],b 1485228015927125958360475002231947527394739505163307474171227948160846214590225227803456172 [],b 8779336075713249156173793132897199717476317775300043099966524581566679073181127826307154 [],b 309051089271296221769389028181496090709191558365089262300355433504589239708929627528741603 [],b 134086383486404091080537128346814745406412125041321773220023323437596733683475161256027641573820 []],b 35172362901858632664555698514966708161523187040329816943023364741327285670431 [b 2472726708188062343421129429822865099349292290856543368058450162751002393340375427875620413 []],b 3154364662415539035809387257634038709553207684631999667835525261627781460532 []],b 152520277474437713805104998995069630204385122331146378027845607213 [b 1056756691686293860461524458533292338699595865401805259488316155942171827682370541 [b 37689484156161640602598595170990987552449967508285670099043541371108583912846453621829427862074513 []],b 171174259534492951129133120471476993878111607661655167154696507989927480671253 [b 611650194708671739262058922515936293953921897092542059689208214139405008153565868545102427867521340 []],b 2674671296352541386073141453096426152281391538376977784733308250427680457213 []],b 312425865417159056251585440461745977489370099207442484998527824305716 [b 11487313253241462473145462839018408708529768980007550032299548068899525102127780641253 [b 1016024263059354917391217890432075436524043418066703338284751916198564608681339814827214356780 []],b 280391502514426668679370311108965026372070234505016057001042791694127286740531 [b 26030923955614236575450739993248386760822738045115937259023600395256450383095808427287543061 []],b 84468848946682141279380366575950493065942631945070867576015027632740815 []],c,b 1163638151870751094928367575950490160813555379840427486750213 [b 220990795133221635220127507796719000692183397094858857780027428657031 [b 432530086468175152724645442921282932940910256278513854242794448661342440782127746308152 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_3V : checkCert [[481, 243, 13, 3]] 9 2 1 false [243, 13, 3] (decode (List.length [243, 13, 3] : Nat) cert2_1_13_3T) = true := by decide +kernel
lemma cert2_1_13_3 : Closed 2 1 false [243, 13, 3] := close cert2_1_13_3V (add cert2_1_13_4 base)

def cert2_1_13_5T : Tree := b 2283512238064910609496293466299236710530779199927876420531 [b 2394435671874086349206113489141057554524775206874752127854720631 [b 61833233234592174224264709940760745085165585180154254627341027816072534 [],b 251303692004056821415502736847014519677400041849921682081721827647205381 [],b 2903306223016261649652385266319041722042791580658446212955208365027804756132 [],b 981655046890847251845911260479476925599134033320702654067427674205813 []],b 59059137672880683748010310992827401380192667730483127814052637 [b 334809477997451059944015907789624022650753319814939926411878559877027860257431 [b 97773037728386173262423495302549379897059872658975116816615156347098224427783605214 [],b 74390911032426508839190956531534068419443399110204025642122895532015812592076953727251346870 []]],b 13472500316668326286791954510578504392447029486152115127816072534 [b 10451705668674824532568560007157193069162516106756881728319063170227850274631 [b 161201402461843569790633569408936885246592573941515674544534634462897775881607833456527326471580 [],b 5940636877775827783072780252591784518725833282365222273247906570114468794116427206854731 []]],b 13472500316668326286791954510578504392447029486152115127815072436 [b 10451705668674824532568560007157193069162516106756881728319063170227860254731 [b 3503739269987346269979287046412243723123903704221934366405948854022597994827853062741 [],b 33917773532685801418596860287742660862726948123381857045435830077656558771314780187527816735024 []]],b 1899597685333882229186186054289488528368198203783047527874263051 [b 3900993166343281778983794068113014994297692335586516649458329527853062741 [b 1169217106240740542561075907021583927731506340389548945931459244353965294912127562370841 []],b 246149020272098462561822551988569967187292213779541130394497927586304271 [b 1045971298987838256047855353917353096589377272110242539718473703968023098620699353755227765140382 []],b 10605270547529287656816261915644086073716237626500879763816513803147128127572340681 []],b 1219657098623217482058194302512943977310267517225641919927804327561 [b 123990347758464056470065404426288001523945131441947036830189360111322727125763480 [b 735860473901525123720055229671689369203299384301302526167096844414546420276827618472530 []],b 16855328794562698762951240257757858262700335702975128459667950551092027546713082 [],b 2612978382562399678930894760165812541449241672044246208416129512627184736250 [b 7896992686209619386308893277393793632753359933904633575223547896991759233627854170362 []],b 25287070906660869104815911751877135790507353745630561693993988428111027638407125 [],b 2139929881750845936851061788040731273881492156655725166478511974823527254860731 []],b 735680416444781355047341420246604266717552113018727817036245 [b 48128063665320782479526881846923957939709237436561521927851327856702134 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_5V : checkCert [] 9 2 1 false [247, 13, 3] (decode (List.length [247, 13, 3] : Nat) cert2_1_13_5T) = true := by decide +kernel
lemma cert2_1_13_5 : Closed 2 1 false [247, 13, 3] := close cert2_1_13_5V base

def cert2_1_13_6T : Tree := b 2813304564968492345964274538520918780880003425753527324561870 [b 18643380929403730625543330321097119368684120563701827480273561 [b 10418557962859284758029914756232549525921852920743010775928127408237561 [],b 42594881196812085621942727534554945144308586804397660231622437305827312467580 [],b 839726869983549248599398898532421120218887638199858838931745525127356170482 [],b 1275347587805388576091318486575315779971325846201356230354027326084751 []],b 79941927818279994250406135221389326118668287954500912576632127215473680 [b 25221575658223051467537354911799045796457571657518030745587070849927580367142 [],b 61714491904907150643037124297677884235030185483402417357622028118650283727345162780 [b 17187886542946431213858293823757169749951146922262173494654629227472545604242069175027780634251 []],b 445286894564904422796574459708346498298258708015820150024232327581602734 []],b 2377444769380871280690504981087900287955539961119244727543260871 [b 163376016956255879963275529839873708714437464481339638254574489727542370861 [b 1592024035231558546658896713495910868999838939509328189609278981819156492927618072534 []],b 1867143591888714811583803455855135090652701318029710043633867213627541680723 [],b 4382758436005250135942286002076932265282676933972098189650471227745680312 [],b 239041045033579204754991968966753715968807967653423857742507414855227741580632 []],b 27664929140656361532305223947692296350439138288150804633527281376540 [b 5228137822821099220345928068698989473937237794923299995303347097827562370841 [b 45303580201449503072725390698922699192544917318475564786072424418911296227237148560 []],b 691504192735200520208056773656827362562150653096891649280827417583260 [],b 98815381055306477900976291540276497054439477303724095910691371949627617582340 [],b 5668477939673904225297469049541966244453872365398775165148747706117227380725461 []],b 4753965250091865662006525897744335282977583875203107627148762530 [b 67501551919689894527147487043773353152970138351112108863473396027782615403 [b 77635816325193634933062794356079291469255723707295133661049170483195175977512027584317620 []],b 1810371494856273027044920683199515104546927786896313132873186227384276150 [],b 464960979934818908751299539866078632784699358641336837343938299157427768312450 []],b 9318446960005458623615238903718575514422877730010027518463270 [b 2817336183048279886568353772959493153912655256853809426527559227418762350 [b 194133525171380327042171690331734862754082098642140031891894133343943563573361127178652340 []],b 47519808239021091258048750474503356770793957937432800482584613175348027416582370 [],b 44361792567478795859315004157991866099349485339769650047060027716583240 [],b 68789335860638473614575782258756040664184801425332405390064488315527542813670 []],b 2612039778725846713478612832498726247403452044433825008927304175862 [b 45549493430412027018497892954070180408426070303134510177118827780213645 [],b 69123631883561502082433983354855762351402727660358568418451583079227386547021 [],b 8656147507218825615460264059963132631846166788480684499904688231227368571402 []],b 594360892892108226279395502031223851902395433891046327705324681 [b 377629950922828098711852723167298753426553396317373992192827716482350 [],b 7245110151346942468740338824729630703971918061768914591408180327706324581 [],b 900150123998617409812783181869696730874812066299725081506663227715482360 [],b 335396316869229594594600225795851937081709357896137202702169006622927763240581 [b 491098300586856460824911082757068381535675717400087108281227645395913174104947208211856422627685234071 []]],b 2092135415328906485263350115184407503331333512346973533227475631280 [b 4596134654659541365269176103016496122555713324423632031687216008404027764508213 [b 7820171147040384005522294349527496118286369785299386624580987502140203880627516372084 []],b 287258431266117642513473995603997631463886617068777755510642994956927765420831 [],b 2761872919885754595961109605135346675510073359604500798799497089127237561840 [],b 1881274005372143410303617031721984177587473105060460123037475392827675421380 []],b 475524875080466929932871665690020385799188855010915627706154823 [b 933090478122966538379597283229055998756005720418267992012428676352827514683270 [],b 217502246096029997411809587520326070983342364069307068126934399696377120827405176832 [b 267380869753163852460889845346689728959182325375291001674806408969577203997538014527164325870 []],b 136957876867885375473026766194696331185024850403874567103114415979245027760382145 [],b 1060846380343132901127976415105822057094106214490197206083226427716482350 [],b 3808117081087693423909608850101756043509591963875781720278129839360827471680532 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_6V : checkCert [] 9 2 1 false [255, 13, 3] (decode (List.length [255, 13, 3] : Nat) cert2_1_13_6T) = true := by decide +kernel
lemma cert2_1_13_6 : Closed 2 1 false [255, 13, 3] := close cert2_1_13_6V base

def cert2_1_13_7T : Tree := b 106801989204821221169892986510405376859229006527602837541 [b 874764645125030319173493080817374601311657122624427615473280 [b 42897559338309758221580033636184380668739436273224014257463657089327830514762 [],b 136083987308953938947221377706863563762487337090655743248939588527804173562 []],b 623317918469992981904468023879978005431856976983525912096227642813705 [b 4801841651221236875415016935279746486213889614283121503260433345886643627834025167 [b 16512492806390714150119339197086051277488998355412397110473081366380365146331227854170362 []],b 252643606271756832894815935613316875202144943299904360054932285037627564821370 [b 1022937806240460627139394675515588976410439657558209034746378039371270905959046683227865142730 []],b 7689868842971493665353482983541208895212671094679270148771233269069627845162073 []],b 145352360733331277001452546034029878035314339251427824350716 [b 81825963818176783334602180662308268639349115457553353589480710827640378521 [b 246817143040517122922252540054405497567255262445420441451222965012795240027167543280 [],b 11199639808401677261679796193227633429629709748143497879072003668845603287567789319522527318450672 []]],b 19068579757939527019035558386089794109421369772123070127637205814 [b 3936725451321223584976850791060915396158882659868327027422893227862350741 [b 47454556167703610413711591642405333366802079142627878294211648245361728177688167227823476150 []],b 941029313951047725442697041326776394614829433366481222048427463270581 [b 741560225257328354166465842376450196200533063193708345509937021245295398465229627340618572 []],b 58668951307219753553544730811391867523925040610464645151274708027814573062 []],b 5161518245542505156881330332111059576108945129471927623507814 [b 1035622011325033469117320243722673675881868642152278191198522682427867521340 [b 104055309249850090813229507268108610052808115744184984983554465468627105927816720534 []],b 493720991023416378143114581383563105721904521998389272214243963402801041327604587312 [],b 457124286191002423115106087299424849832432726691360031427151565013127806745213 [],b 8485072981697674543837761411799899184661283446712140047379510571956027784631250 [b 2627558954354321445881490229066598804339236129333784740777773709227212305166081791398440327847321605 []],b 504132305834103471997486906326733855801180210076829658346394427485721603 []],b 54654405265308590685584896433906375230006946938291545527816503724 [b 11049117499207945180446704545346574123435700325365503557812883993727581602734 [],b 916702364186841827878683855900233773171327401431887185762765627876153042 [b 53604095600921211494330629777019233419292759920502895687945756623310887808895340750981288027713564802 []],b 528387852798032125569684334191327594964563779609789675157247864354747527346850721 [b 768840526391415225771373584169431361697020599874049141851779241490368924411353854499508027523640871 []]],b 3042969245535391849715308518722067222081877601072227638072154 [b 944763218215428654950421739203894604771371040595089939091057894827834025167 [b 129068991348341023232018852456383514764712685521587806869494509078993915713627854170362 []],b 189318061186303997479560138142842541923130505609911237497607046827683072451 [],b 702997552636922936756290335206730014428890242012765821951994427631875024 [b 3242727603322537715768918449237268591291230631255411459593064625778544068177654954618074427603814572 [],b 206205470511613845224300859100946050381366162549745448297589256647292361555589851227478152063 []]],b 23352203174514934313674124019687662548940118060406627403827561 [b 5674659399885857873655609433876663613426612441046617635741973727521760384 [],b 126136884095135222156661366720364092282935207703790264596608427647803521 []],b 74265061707552586667898613097893845021378774684697827638250714 [b 40826975268261042294382255383686081430807162908395005405807469227480256731 [b 1627159210428228016608291871022043808476712678062195006691357107944927763280514 [],b 1586763136761420079731757062907427711097608505561364328238165475669237227450318762 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_7V : checkCert [] 9 2 1 false [162, 13, 3] (decode (List.length [162, 13, 3] : Nat) cert2_1_13_7T) = true := by decide +kernel
lemma cert2_1_13_7 : Closed 2 1 false [162, 13, 3] := close cert2_1_13_7V base

def cert2_1_13_8T : Tree := b 35679307283007940400551047433239345973352857527836205174 [b 391785127739922113253370051972824532313480392159857555369727802637451 [b 541780117897484991073660182313497485521930615747989865096682884576431327356274081 [],b 61835000358625205379729606015099212804214013737965801971366627826307154 []],b 19155482423684834073161276941484535059857493955401559327871603524 [b 263379083916855764843697884697789576540864483859793025801137267264827615783420 [],b 3710658120831441613973417829794557373019459595563530557508173254669027806732415 [],b 3537786805581552311739105233526253522580966510771725533680427847312065 []],b 489006269832655708772955979229418089449871927736227842730516 [b 20956287602564640176497163720785809440581925775023734361473489799527681703425 [b 289906232127913389403429503121923542192182593159248029383258013656831058078630527507384162 []],b 3250904176429428908119695719676053946446101362681598839938083895424827142875360 []],b 55967210298843755513898387434243879745389128631932734647527831562704 [b 514328307101580633009416791232055525094145643156516719664593788227647052381 [],b 5593564031687411564263457190960768412643503712636534406851292326768427340268751 [],b 209032903323396171877087630609511810539166356063751272373130027831250764 []],b 11956328032113138349118001238166302719230475765135496927403726851 [b 959910494485861156067601825541588178704021972954408938709183328017827834720561 [],b 10307129176910137431993508938447517358994266362451014341786539427402738651 []],b 393991544158381187283783355532830395452899555238827486150372 [b 257333925921664879639825491983123399483521492693636757762194664927517036284 [b 64289452681468402516856792193575398970920763203219409252900483380143295048260427187346520 []],b 50771825921939200598871592585855654785852383415734395453347296349919360827861405723 [b 97281099138592037805882106157321313998803629686286075682732156868277536788027318450672 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_8V : checkCert [] 9 2 1 false [227, 13, 3] (decode (List.length [227, 13, 3] : Nat) cert2_1_13_8T) = true := by decide +kernel
lemma cert2_1_13_8 : Closed 2 1 false [227, 13, 3] := close cert2_1_13_8V base

def cert2_1_13_9T : Tree := b 4434694987716890001903381446067474267950284727816052374 [b 9081490145038065445120575142342381166002631990527816027354 [b 19741657907362218243494097636801243077235758072916246803427820617453 [],b 32079807300890558322945985276552862711503251311698554338403817382627863250714 [],b 81733279589734480066869849825120855451527251605262222181690427345716280 []],b 159169099122391032324764766728739405029963267868915127803127645 [b 447453303311997096639411185406035007112917345434695242940832127731206584 [b 18562987576309326728853550452139169204112330058317686558212698808171499636191053027725813046 []],b 6158547066984567715730289456834735274079470804740576890555051427850267341 [b 1031580410516668510560805231984211395896527194568072417933813808076759959454115327713802654 []],b 3756632131362366023626345801315699132656234973796263566548003213397427431782650 []],b 1191591398055350842375067195038691031732871660866094127856207314 [b 1944169345940276244441746524612753403705690814631962352155324624662906727873260514 [b 92345482056559549622089473801843298537627616674391961231090667943622533284997701841899627248576130 []],b 289034401398506678362566457961654291584541364090964057915909437710508602427765140283 [],b 1026849444693952328621772695279477960102633054784833850624827176542380 []],b 7995351942705568766282920202823250455862794646747048927862730514 [b 11584234699371127873529562605088954050999573715237625446029953941345766327352607841 [b 4877270354629756919323046495779843348619752912484853358432540234168385275402102706497627785431206 []],b 227333741276214347017942371493434617939650087719341307364043488474427162875340 []],b 705202695691581443335255009230217984109126561625527813602754 [b 939220182078584884776613424909270085435924770782580196249934784827184563270 [],b 137422296577292765064523013800859179368276778331724826117275255360827675140283 [],b 15067182902593332968122638112015698345039549718358087381867509938285627805176324 [b 3194534143613726418870745685465440044566433199248415638867675782986088018269616068527436270581 []]],b 28717204828709026369455424707210520455070453729658876927817623504 [b 516260133559541004592261353537882650507529165626862885826562525058227845370261 [],b 635851870770117159022109943549036296981034382982023030351027803625174 [b 442919456876720206095896656299319430331468724132579647557090757802552132537962827841530627 []],b 535301175314098792846715689904271161922314486620205969156326627813702654 [],b 573461329106818731121339795878552868108248612071686116679976103120565427486370251 []],b 115168702128319307887141361093335684433486416129869927816035274 [b 1051468821353983000131697036277117645561284005359530260932250427176542380 [],b 84085675740280389206813502389310706086028259923022782370106552127830651742 [b 4451621933508681582439195460669338411162380850349194882806690115968715628717227847321605 []]],b 1197204027302904456005865292365876482013705288683037227471562803 [b 21624020475728399243701866923107543327946646735197917319840578527732651804 [b 372369966039369330946254749118459920202687932763502546449363689731784082348379882048427637520841 []],b 393633118422135343189768332271661224121853221918552949263766869727786250314 [b 88762955694798962939819036234491440758358199073115271346433269754685900014925227637520841 []],b 7368870946919331753874265795882257355796696755051166790427206162127705628134 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_9V : checkCert [] 9 2 1 false [231, 13, 3] (decode (List.length [231, 13, 3] : Nat) cert2_1_13_9T) = true := by decide +kernel
lemma cert2_1_13_9 : Closed 2 1 false [231, 13, 3] := close cert2_1_13_9V base

def cert2_1_13_10T : Tree := b 10075767253919514729818843724461102553596902327802135647 [b 37412248941576212584553826075182713966903835508062627861402735 [b 2969993160525355052091448452349573915593466106480741754927424057018427547162803 [],b 113874251082139083407978325805601093251687220830960767922782449275827804623517 [],b 40548725830547256934596868977910112182932219099573284101664127502736841 []],b 104157859258213090624356467485919390762036376594665994727804356127 [b 8683158680507342401642982069127644772981894707698373330670208134527857360241 [],b 1369389810089654864279477193271310195486526559952695356581561503257827280357461 [],b 79289003481485695919756180121235995277876915358523512239027684053271 []],b 2266347944422922128118626312594968783032212199527864305217 [b 1898719882071330935631421779523970008619947603942447818067477521070727852340617 [b 1526628295645855526506825347739862022900326418732610157184725423332028549590456437430696027178652340 []],b 2250487674069535362652274355738796868435061094782860478568792475827857634021 [],b 538830428404180530187176953711648802759535925220428997789396027178652340 []],b 297459312958007153610840532613854700850654588287821227857631402 [b 70327739814685794811029800445338883299834838888250100732097434427867531402 [],b 21520761273553974956785880153662448206832869359092037412183885149927402873651 [],b 395974831327345674308358257095454921143483139599339176448193088827178653240 []],b 9518718730381583496104723141790580078737204833295299627867531240 [b 8484825753489281434891067032980828373264662072675172121158208827867521340 [],b 35587792038939835374831015053524363139215232738386674786413137184904927715326804 []],b 120219966713938275574038893591804337483578937386973312427367541802 [b 1358240639632165592887329627749211865481809803460687118040741820927403165872 [],b 4122181292946100848839700955402520724496963640663518634575774618427376548021 [],b 168393542768709021609248863609694200449208924632499449823744127832561470 []],b 250687900193536953244711949040090266426136713660442027467521380 [b 70456426627609404989826155874990307215490470500059405241815257095227476251830 [],b 10392699841935656246188217353648009283836934164718130506359118127630521874 [],b 354051992898260732721076239475884504499610277948750424372567727516372804 []],b 3274880350423775827685539507581800663877697203840427867521430 [b 354196636228759686310759926792637997538529629439912198865892711375027235416780 [b 21027403449318377964113711589255237032769952312677133018778162602949314929270261633627716483052 []],b 2690206554331451896295318131428267174210097206887395301618575070627340867521 [b 16111551439482540600122184930329220730482363087326524235622404594174451493105127581602734 []],b 354196636228759686310759926792637997538529629439912198865892711375027325416780 [b 977302224065940096047949546920116392938937018674778477221598521963015425627806145273 []],b 79740081912974338855562119838806020887766590901912299570485427831205746 [b 2194492226067022015129245958857565479504945322297505926228985673259733537998427257681430 []],b 29159303599630348344010969771993196836941799339647929056048383604027704815263 [b 15319747573793305987814613868842989360141475342107909634695324772322954027740382156 []]],b 9295492032472929095490502042115841179137270096307627786521304 [b 1308216264159929883590201575499966519960164575449265211919451040827471536280 [b 36222200698975516116624290952999282931345609778644065566463823640822118955982427854170362 [],b 141890019143940887577751871779313707964705726212676730402140054992644081819227584317620 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_10V : checkCert [] 9 2 1 false [239, 13, 3] (decode (List.length [239, 13, 3] : Nat) cert2_1_13_10T) = true := by decide +kernel
lemma cert2_1_13_10 : Closed 2 1 false [239, 13, 3] := close cert2_1_13_10V base

def cert2_1_13_11T : Tree := b 36535608231297067083053902698712754489651343034927704235861 [b 2092135415328906485263350115184407503331333512346973533227675831240 [b 4702616915694894696757587337276490417203200102356302349976042817891241027875620413 [b 125592707637370949395027244163286451732714947338845077909886022705088419675082527513786240 []],b 287258431266117642513473995603997631463886617068777755510642994956927785620431 [],b 2761872919885754595961109605135346675510073359604500798799497089127237581460 [],b 1881274005372143410303617031721984177587473105060460123037475392827875621340 []],b 24493145540038092037729626263319056095248806704195664269927340586721 [b 71467113841280431597675119086469301179899589871055399479518643452436027214657830 [],b 30121997773888872387203087087374149608825316098931840062587935318548027871640523 [],b 29421484769932847898534428658761500388864171496007195996486432090427814563270 [b 4445923994764621618789677615345950955928050218449056761205854765861028378152845690660699227561742380 []],b 57103292979379779543801642083998020579639489599123941850566317627871540632 []],b 184624085118025616294180212066810220614692089091577034027581607423 [b 13904131623280512725568136099295481671751394594895188515277627617543280 [],b 938033980647309575362395052201990372278254242875251507424294618427861740523 [],b 40960637347958111952430511982432035949745336237828865847643827345071862 [],b 33420520060273069001972958784263582282849418528266067180544702048827671508432 [b 31965392368141281062272609799337183745255366255498768944049622363425892614694827812640375 []],b 137441122397388953202956436043036304146026186869266375933415843892027651840732 []],b 7792678105978509506916402964003417192267510794369219098027736851240 [b 2971217755392215170430194616408279478224579249846653454518646564621447546727372461850 [],b 7776677383849330359163596716030783323927856155646056445998966299226490727562370841 [],b 654847528777699007554085251326843143799114088649575594403606260027164853720 [b 37350702260287230993879563816215172709222643423141187173915599767356627258226817627627158340 []]],b 125495697570871831671017405352729749558941185881002818527517623840 [b 4497846664284143959818897115064837253849388092998782355028171670606727267408531 [],b 575859179234999992163275803745550529164078553322175206319018163658475427637520841 [],b 132579748348616741005194268226538676022136528289367874053052311595627804132675 []],b 297952541873144697069753731103079268336917653046399927863250471 [b 1536728966436295563106898880469358341435858346015986539656538427514872360 [b 138919863424527657441584124774358835819576648784866034147495136003882045872617628505320027870516432 []],b 57103292979379779543801642083998020579639489599123941850566317627861540723 [],b 12991028541463534135125781276564201122051230965038901330734558657543227840716532 [],b 70561917774614832079203609717903595619281032732742698784243350692372027761840532 []],b 420888665894981465370928891990557193422439319975130027814653270 [b 7152348047717003374315810823915232177135225233127941624640871727214356780 [b 3039555056534517932151544362854444042859316933276526109072323029690903272327136875420 []],b 234775828702822977824987826038111807482134639673777394816862026669627615842370 [],b 1789772287083151766968606165701297101588201497206554770725325627715643280 [],b 70126278160253160866971108813872750871638804245685099548945012027785643120 []],b 127494117131524325490706544690658240391754399993461727867120543 [b 7987832935660344647685695459230917443966231306558275626118106433127216873540 [b 301661119656709222566097030787174826444984363485802115789489283552809169130971227718540632 []],b 258905448728792325510513846357543546764851818118861995005585139327740538261 [],b 8233170648797235467256663963765715731688812198712986757091264108927347058162 []],b 38954106179645050312171080582401943996024302161557248515627135678420 [b 20962459209936391175262126299212772499084345868523068845350991065727385760241 [b 6763812626833753823080013865283580242345057397220793458596330981168292123227518462073 []],b 134223790158428454573375149976336702498498557867851152976461876027651740823 [],b 8388965922461427955081137373997647969194677842074650249843968827581740623 [],b 2859980169801657867945669075309708670505205063453063419930740749627136875420 []],b 12259828699531795067816878435343535053293098651741654326527213857640 [b 20876363789924664309400746312342346065219346460431457408961927345071862 [],b 166696927405748556128478636099721481730904003745303747323563327604237851 [],b 3139637063908818126264733959156621358355810114526839482545618002027840372561 [],b 932127775065455030925581091749253601828769497685344143467989108909627138475620 [b 189844280662907529169263608551276222319959550943119833726658347458678079991254927360781542 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_11V : checkCert [] 9 2 1 false [495, 13, 3] (decode (List.length [495, 13, 3] : Nat) cert2_1_13_11T) = true := by decide +kernel
lemma cert2_1_13_11 : Closed 2 1 false [495, 13, 3] := close cert2_1_13_11V base

def cert2_1_13_13T : Tree := b 37412453443311206641227210340882399380204010606110627834021657 [b 57217531918862751964781557349684041463098404124239523661401844027614583072 [b 74258473559165673418418182971959566837115326680200355522323102614286509706554270127562370841 [],b 234079616754150468982036046605245219870660795302665231174431040472455291043519468891227178652340 []],b 13540910802447431663049267870800234150785691160681665895641727530728614 [b 74265271406056644083510822392660987306373258256334825910958847342869937598447848627746835021 [],b 1437720712754735172510451962388309904708429134385239099517784926179987179327617240385 []],b 33712522866710616068367340773325921841193582621602557561895560611514427271658340 [],b 138623592182343066885737791740186589986417530044970008722195387116266048827567804213 [b 1964226433460668054544722617116193595700399939777092706088397979556090428123227546712803 []],b 13969026451747978558049206663337992276365595990365736613210427614853072 [b 12159692635440046690869218992328650031048267941317588161101610861346319936748359227328451760 [],b 1160405257685171589784070417980079030592593369122845863436286830645778146213329127746835021 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_13V : checkCert [] 9 2 1 false [86, 199, 13, 3] (decode (List.length [86, 199, 13, 3] : Nat) cert2_1_13_13T) = true := by decide +kernel
lemma cert2_1_13_13 : Closed 2 1 false [86, 199, 13, 3] := close cert2_1_13_13V base

def cert2_1_13_12T : Tree := b 3513656208375848574214838308996633713859582627876124035 [b 60110027439991469755241670162460868661129445915843894827867150243 [b 20968162579145187515446820551776356684036400432655413865131819021627875621403 [b 4640792479853645778871801165394158205519862939398591434773212309785532756896692527287540631 [],b 2469142925244874621574735610431782224668511580214507881277585359661510497182127875620413 [],b 36186504020379754201398659881048753308462512867465096835671599791212201653479527286573041 [],b 14146404331196030148954721485114208885060507271758393428174747428990401563796443227451763280 [],b 1219948191244512771983219348572834027318414489163572477797836490255363765468245127821570346 []],b 31697233296851490137940946432061835816207244666455961646297727682370541 [b 4743052496074449408743013629363961040527678737283848017594476980727631602385650757027862074513 []],b 114304905597510413011952805535719843472431416412422958287685505562427781540632 []],b 261064415146709311390755901914839123935216776311128639177126827814652370 [b 380654182470568063034993912259054608765129893667834900736003089844090427486512703 [],b 21611550384322828033282935044371749195823007230924384281261090466527702156483 []],b 5701221486312196131353135844511635994274172433827830521674 [b 4136485672392574837082230338036784737944345675959689430941631840749627643518702 [b 17746401922294091965248361079684020498454926785780737222029797277362647838452827816743520 []],b 375174422395695497723844296762976510082979213788874465351227851426073 [b 423215260152064520895382361355021578806236332109738399988108649968959829933627158234670 []],b 64761881705844191603925816820235709401104181865841071826687809997627418653270 [],b 456234421412949131900124842468673543396282035121704600237018427807614253 []],b 15616599054006518703274000847121933888344155097085227541706823 [b 28475661554887982632182978762028101441650284965567696608454823227716583240 [],b 395016818338047828690745054495341630115577753284834223860823412027571680423 [],b 524334830911104190018563207949968777398762133811955775439344427384061572 [],b 8644098807851787650652856221948712275060200578085530946926836933834336827761405832 [b 141597379331066510574874244547256400624397142696139047195092981602169914205927721538406 []],b 117685780385105469663318276547200655363290016313855715474776762010427651480732 []],b 14674837245406750698117082505072680124075581494474027867124035 [b 2028622930757761004157977044448332163942878510103186560755333027782360451 [b 5657019145839632189677197297229135564700065574397933732730200660476635248427702834651 []],b 67537287578587896635506777726539630010798832784921879278487026405536827876124530 [],b 1024313308463587506042300883461190000654622496230637924112769927841327065 [b 1497709701635505891442678748023812748312900321328940521336315327523784731071754027820736541 [],b 18679653017120472138258469008899951335305069392301945620745617014686298879402231527658137240 []]],b 4030036647776109449928906158624978565139839723943933227408167523 [b 56951323109775965264365957524056202883300569945293468884560039227617853240 [],b 16909225741560236678845963257386352148305460241602473322459643648980027706148532 [b 357189917546450921648975896916479176400940037825747000547254851917898270627308476512 []],b 2059979183548439145305723186463124217406413897917174977524076135527652381470 [],b 49235450805686614098184495076047817423195693359787946495865703227418652370 [],b 66077818585962142880102607257094774255498544918392182619421888154427641850732 []],b 91219543780994655248405253384311496207115331512227830521764 [b 1621822683907346968213809636292614148103703360875731005124723501627415067823 [b 2311031525160957672839040736653097728368001708451833894599022743495590827605327481 [],b 23197550138862994213876653989069153442827635919252417193535043115028882561627428671503 []],b 2095058525676191363598679895123332362472112250934497337433353127227805167423 [b 371126998418807768528088271454679223408924587596458736041843307827564821816227326471580 []],b 1533619770844607724728279843929524384021574502321296965247315427860732154 [b 776722162443104499298066917626642493104736621162373896728660106624508545627428671503 [],b 541285861800284862215723549994413622857989874182677876966544623065027867227581742360 [],b 1553444292076264996409174333949429087375413351309787092890290883465768782427428671503 []],b 1326475661973721585415532928647544873363093128513323576982179627803152476 [b 797930760348024029320741072406539295350514996770304191194062252390138040790627642370581 []],b 515208452430668497378761218421929032141099052105401476702761882427678521340 [b 12397877089783213228757346647950461290708672732628051326593761712051929729627428671503 []],b 21468581566774746323691116031270114536846999092111764482546742857482027384251670 [b 2212815894848901797445625139970687966147902779475313576092982892050810638427752184630 []],b 742995601675533131098407095582297556315419739552729837701394251224349560127832476150 [b 581828680291253013652314915045921364706724046846680362892805938182490649727738021645 []]],c,b 93379917797297523077745568516204540311424807848149414827514682370 [b 2206993006386031599424833576823000658919292230448739647799758080827856412073 [],b 3492494304249647007104827499633532798309721534329769703085627345671280 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_12V : checkCert [[86, 199, 13, 3]] 9 2 1 false [199, 13, 3] (decode (List.length [199, 13, 3] : Nat) cert2_1_13_12T) = true := by decide +kernel
lemma cert2_1_13_12 : Closed 2 1 false [199, 13, 3] := close cert2_1_13_12V (add cert2_1_13_13 base)

def cert2_1_13_14T : Tree := b 854415913638310146635446961388663109755213089327803526741 [b 129274556468146463485075580181645119374739151742999696427817562340 [b 787747126498333398725503716684108018676502234865989920340286330427685712043 [],b 16794271450363684764414059815630127139674682877551749265811936827837516204 []],b 311837000466270189271822567951327873902919155587607996649027853412706 [b 137660173112013986718364706022282058545254590238646565308849578141368458972227726035184 [b 1150247497680692266805445979921856507560075728955123184696569980386052374703749227780213645 []],b 63158614317927945608974075706808413486579193625011341467962169760827685431270 [b 257855433480509341534344606873445879365758080296359885358276325743155258707384427605327481 []],b 12389179816174429033868407652174926603763488148925080606779034427475613082 []],b 15349528355580815885872494974208308113339827259571127816072534 [b 83814122075566084611951453471573612465626501837734799221801421445227850274631 [b 27306721401816084393602023735777719108741185431034840588749455210279665141950162127326471580 [],b 46344542175249245407388358484519028504754153412425367292734757008692911063227206854731 []]],b 297892933174360489599099909725650860039940132717191727837206415 [b 31493803607017326978649669297809568697564382070512160098592645227482360751 [b 2534449989364283991637820340959168110347425306683449464432520656906979873950692881217627615738024 []],b 6499932347060443287086047578186784673078291625426235809905558625306427580461273 [b 9194233415118529768939247615986323955571626651565950886056991326921582418027713802654 []],b 17227149825712647563753287962794295951217999411015414886600602869127871403526 []],b 612968461982250203801932317892212065912646069102679901227812764503 [b 17592686729072454766914191076463122792644498034385487107486138168986427614780253 [],b 5444470978424404347587331254258873426969138746668297377519083550827530864712 [],b 2243859165111437259100615836315895545959285690528735896556194795707668027621845703 [],b 7152348423748408219366027247832531899968801602364858663800954427528741603 [b 35778998374277317324597994486074285966812296474975033941297770198930565130427813045672 []],b 2589941488889869842922897090031816387154234207989815117061027503126874 [b 822347496802453683917935454265727117441289490778053474281201829889153927508312764 []]],b 11282343507967312692225507370591568181095013922239927815703624 [b 1102537579955152315646647570067126055341407644603424250046713142234427741650283 [],b 49556718788486697150308570899836578747962956827511830651551796027865173042 [b 4596676272650250059611914686544891502953986752841553523990107514726592022436027743052816 []],b 8188755990660463885037527502409903458174526134461148067313444038298427578162043 [b 2356320835251923155872754772282734203462317252482486635603461601456036200477427746835021 []]],b 197077344633793481391252614200492384847776476771627865127034 [b 397489191815048317946853707768465261834971357162161722902659124027564173082 [b 139811437622566040495328833871870652576280361704661542988398842358635040678154627473162850 []],b 354453916557034419833847143687309045515726299236345630431860196992827852471360 [],b 5623980421100496381884887818060007012511172557977344076513259627860523174 [b 2525865818811037154566482901971996465253345700348439362008878356079256585873671713344427817234065 [],b 4284338682187053115940194936073934047210383752520423308822720896512932027835062714 []]],b 23912656050702503699047171894557749239884912598636815427403826751 [b 807517605483877610413523914664343090788042537624950964931367042074427450867213 [],b 8399767865898172397992157127501055076800702617502593912943703327516028374 []],b 1216759060864488497453813123194529523484557324314723228227825360714 [b 1337818325590380299074478563912424187090079231616808254169593272146027450378621 [b 36024018204428034018376488452694555004612813776222456187459278130606927327867253041 [],b 53242907036696181101646633750454426337886023041639142504436187314674380256488327407265831 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_14V : checkCert [] 9 2 1 false [207, 13, 3] (decode (List.length [207, 13, 3] : Nat) cert2_1_13_14T) = true := by decide +kernel
lemma cert2_1_13_14 : Closed 2 1 false [207, 13, 3] := close cert2_1_13_14V base

def cert2_1_13_15T : Tree := b 18155524282222242639049507572775814594748321585827581637240 [b 114350852058147022432874145566067105492039315980727847260315 [b 345903949790128067613361442864389166840493588357507825697508677027623581740 [],b 34339945556139872195204185603061441755655012129283977610900916027405618372 [],b 33163070935893033735020908713778014632762535459580038426215452891653327816327540 [],b 4019962346804783370092001192398348779758534496825384137058228527487260351 []],b 943164320059886240836278915930293125689433058643148727827304165 [b 15703201984935297109176386655249939909406787383377310087276927740213685 [],b 233829795735655039497082503946668545551607518435824241890235256079427718326405 [],b 132639975677680100235334363872404113178210230728433418800740709722427574361802 []],b 2748160447772738458845677608423548769875357283627647128035 [b 99372192119313782276654049037719300989353060448375003574914893627504716283 [],b 515272560981214071344162718470824117602798225515200258951992455227638715024 [],b 90636809975437584380852570486993888583537732412090352283130836027147863520 [b 49524453541612163860712713299886658611341218114029611392820155706761911246427248576130 []],b 94412576971751068682170198646781254784327719770023434772027841726035 [b 12150360774207168925956902495485639317525980340231915311042099928119535431824627158234670 []]],b 74364624972548131385930969770793745343524909044966827648721305 [b 163527788294840923228181151170170046204631443753796992389130759227581736240 [b 105804427858252270351588301318530929635624851296523944045402151139484212827518743620 [],b 14371527912912289023637528535285138728554540035037722445916334180050678727512438670 []]],b 9518718730381583496104723141790580078737204833295299627568721340 [b 10397721542461450347064396679728490985439084582486118058077671527820731465 [],b 17793896019469887685668657941350563740443036791443284921852588961519327817326504 []],b 313838367770968700876725549694281225799041619842204311073327708213456 [b 111950678319668412679542460939897255269140500301068293618959427705238614 [],b 2110530377181108589963256707259376129335963185647077888108890089897027286740531 [b 250196965289519365672601457954575784835929911920372309544823310721712303749227831702465 []],b 1703403048074912500240119479402761827787491087189951352304587679183012336427815043726 [],b 50558906544135742214646104216515197007002041304753022568984184702927617382504 [],b 33725117602501065622157391511621919507182975647337684781210772629929027763240581 [b 106437874280004906936492589055330821051530605451201655920798097960587221852681727831204756 []]],b 250687900193536953244711949040090266426136713660442027578621340 [b 362545655262491853051962882741573330547861474471147471949530228527561837240 [],b 10392699841935656246188217353648009283836934164718130506359118127730621485 [],b 181274620364021307781239606948465351465964275662035894298880138927617382504 []],b 1830056166259717967893385669650256722902247437107127728031564 [b 3839025813390435378270628742713477999624109481713189792127783160524 [],b 113007763334274772205056559138922407884781626956144144815188027345186270 [],b 1152307538891566477271505505547349499244765380219930972098771159111227574361802 []],b 9295403640016201775896061796996918704648492425651627756831204 [b 327052535263640214326908519100034345459200216026215063154213792827461837250 [b 433097571016465940301984075171838942259636374412365336207301046774541856368717227570643281 [],b 52293179049383088135359014747382365377013347253194766423708229737173193661735334627805214367 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_15V : checkCert [] 9 2 1 false [463, 13, 3] (decode (List.length [463, 13, 3] : Nat) cert2_1_13_15T) = true := by decide +kernel
lemma cert2_1_13_15 : Closed 2 1 false [463, 13, 3] := close cert2_1_13_15V base

def cert2_1_13_17T : Tree := b 2338269151800206357012959374562654264259389603839927872603451 [b 5101390467048590216878426325668961304703308078919044367508527780651342 [b 286194766042299256986174477069125771721633716604374183833662276347998636936297294427386175420 []],b 487986340103570909989115412086788299105510005416821763284563007721076027817046325 [],b 10752668000186182983266753183170342388553807112724342570417709333727802763451 [],b 1306681387920540946429460248755250632442899038330215108421174080827284156370 [b 17918435960911419196011589962676412053569558667726992459973291257686948763227568140273 [b 18925327992119757637776037085603245730865907620503587195353673926330361518540408419533927738021645 []],b 2415045365357480822968892215992609724688956602578068648644570443176775962250027782043561 [],b 72199992087773470034480689496196609723395592237236556135548411586513135364767799727376241580 []],b 350564883543560855459657630753976222687712316071434858201035909737918127780651342 [b 73265860106828609788460667822674011797859101716775314513775865742605967285300455656027386175420 []],b 10665583440869560421678141677822980369560394879391200713565573596227467208153 [],b 4333673632433365674051476077424973085314839140914710561260375365027782043561 [],b 5505366016095325820700767759269256867334325187936330035770647153637327402763851 [],b 3038067774217518572883906254534976506855643056970239551039436991322797509888827786153042 [b 33043600514305886096074917866527112192364833455103497354693902819453118815976027561742380 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_17V : checkCert [] 9 2 1 false [105, 193, 13, 3] (decode (List.length [105, 193, 13, 3] : Nat) cert2_1_13_17T) = true := by decide +kernel
lemma cert2_1_13_17 : Closed 2 1 false [105, 193, 13, 3] := close cert2_1_13_17V base

def cert2_1_13_18T : Tree := b 92498499216151068479725829937847481304310446223958974127376208451 [b 246075793402662398558851669120386832154880551690802414834422293808813227481502673 [b 745072872762907897625332713961867791257109511047149876373683274380321560764562027763280514 [],b 4031161098183036291475366893470606657406330358327189251201641673569583829927485702163 []],b 117201238554981372637098621988900161676805987344701866510300799927357680412 [b 92765035835692174205164844755949446443825421831183046508725317780601544167227328416570 []],b 2929453456372173397960864542962388667078895796683093706641615424540127305768412 [b 24911977008152835510225643279408467359920024301886739180237879284222042496936970859427720615834 []],b 3719636790931265686263578404702041877391972351655061264667224071227314567802 [b 501976995826058911562832759212901393943255157091645002584027007146560829876827854170362 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_18V : checkCert [] 9 2 1 false [381, 193, 13, 3] (decode (List.length [381, 193, 13, 3] : Nat) cert2_1_13_18T) = true := by decide +kernel
lemma cert2_1_13_18 : Closed 2 1 false [381, 193, 13, 3] := close cert2_1_13_18V base

def cert2_1_13_19T : Tree := b 149651844376331176451622636632809369990325558578794027817406325 [b 4633623291472989982105247336773772082906679919989606865971572312941125027583740621 [],b 86547609976703925551546955381263546537784497447635547694474957627768421305 [],b 43273806134815632582474219160392481503161144234993294502700749627768421305 [],b 80087617455673373418104869374528737469330236601065157375735527581273604 [b 47397854550336873136541824991947785344444118990779610989441917610561627748126035 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_19V : checkCert [] 9 2 1 false [92, 193, 13, 3] (decode (List.length [92, 193, 13, 3] : Nat) cert2_1_13_19T) = true := by decide +kernel
lemma cert2_1_13_19 : Closed 2 1 false [92, 193, 13, 3] := close cert2_1_13_19V base

def cert2_1_13_20T : Tree := b 93408567980029377165313768631813148603317366166922927502763481 [b 5465055286623714212120397132286531200209571807647408090323627812403765 [],b 5679831076465769485055369930044844877268480763245171688442273225023648827780641253 [],b 41228090786506453434302246331183263168028540261139604303480802627503762841 []]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_20V : checkCert [] 9 2 1 false [348, 193, 13, 3] (decode (List.length [348, 193, 13, 3] : Nat) cert2_1_13_20T) = true := by decide +kernel
lemma cert2_1_13_20 : Closed 2 1 false [348, 193, 13, 3] := close cert2_1_13_20V base

def cert2_1_13_21T : Tree := b 10328227030896120789273858614438087518625937242547127617402835 [b 5409225579182187812326493873401796259399781338135594313319328827716483052 [],b 1809754135944589140670942720217317777919614886692061509051593589727356780421 [b 3289222845285929606348047646518108965587040029651522693443409795327621027453786021 []],b 3011330154185844371811485409606431468266694347120799960368518969108550756205039327750681342 [b 16106696932299497262389659584557802265960076056482070204058202200783279418036827854170362 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_21V : checkCert [] 9 2 1 false [284, 193, 13, 3] (decode (List.length [284, 193, 13, 3] : Nat) cert2_1_13_21T) = true := by decide +kernel
lemma cert2_1_13_21 : Closed 2 1 false [284, 193, 13, 3] := close cert2_1_13_21V base

def cert2_1_13_22T : Tree := b 41292145964339328775493589314506483014823431534515127632708415 [b 2640877527359377467005722002432645765119466702964982769766527632740815 [],b 1104741837454506183682336667930270408860928635834265765173917749727573260841 [b 12767931714502536086772582001282484091187712020459357477322109669335652654753122654527740382156 []],b 1310975403400547604708050869709462083840833809272523136410756927860273451 []]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_22V : checkCert [] 9 2 1 false [276, 193, 13, 3] (decode (List.length [276, 193, 13, 3] : Nat) cert2_1_13_22T) = true := by decide +kernel
lemma cert2_1_13_22 : Closed 2 1 false [276, 193, 13, 3] := close cert2_1_13_22V base

def cert2_1_13_16T : Tree := b 4566966123851210004142390478093632305968128268727842360571 [b 1197200473682687223642097073654574768848072318866355327836270514 [b 1413001689723584013795811228015642872245491807092488262535227817056234 [],b 90391644659462101133847396978157691860113274031095937066405120827678513240 [b 1483530337723039453013178386386514052162171779491473853050470895148558427851376204 []],b 9851114187236353168880479848516782979913004710712628832227806273154 [b 22651921633813237266358648431016244198737899957566416057498984579139342127608712534 []],b 10438452109216535537481920593262921266575924869360310787802427816507324 []],b 2394394110959540039762952828107859669106449571028329827812503764 [b 335137059081475772557992008575410888880900851165263105006653263427403672581 [],b 170779176970538886233697701285313721005213289078245953443188027406175832 [],b 2668424640164668510165336465444427531290943651887445356301627406175832 [],b 1348675184478417805336309332600454040969123796742548410266396227802736154 [b 45298144868992788741918883145627617058086338976927693281107604204161485627328416750 []]],b 2629061494322083827187633938014354616276331140306150827867521430 [b 21618448298808739193694291442207574340924822943126917354686080427235416780 [b 4941992904264295694706320715337524190997262170884845728516664937952100274047668827716483052 []],b 171678605436885861692223234754566849753892258846973954712404497685827340867521 [b 125973767247875137092810087696655532451791462540096799535923721648168301927581602734 []],b 21618448298808739193694291442207574340924822943126917354686080427325416780 [b 711786426892484233755002603118045077676557718717618059650249461865524827806145273 []],b 2553064395405447994935123754807283291179055147295890361922675627831205746 [b 2142713269798562374046262380688533829062536114501563260653452826214559336027257681430 []],b 5619925976155004253865281777594789204300951679623142902200078909607227704815263 [b 189655165657059699361870774339447946515623070136068867765394636902930548472427740382156 []]],b 3583639738617136641142190672053828866127794424215720927608325471 [b 2665591196903316746568646068324636765359416029371054876752949827308764521 [b 146496139502068087430157139341122559792113239168163220856379713286946142362565027562370841 []],b 506050788050862215335282697867110627849707112688376600119533311927785043126 [b 351438967986721505545156443217747947621360379677450560525824235578227327705382641 []],b 2665591196903316746568646068324636765359416029371054876752949827208674531 [b 38403142671362551237724055606699548866195698549463254872105246028035403311916439989827376241580 []],b 1279718525573300412237924199931256001671357881965643775820612927643250871 [b 2948031299446831701455992831609646046584554583281839488327369128163553309014627307864512 []],b 65003558456865206940711854796539740503583510421749590789255968429227286354170 [],b 79959655769312978806079646879620404382128128205615025071784927257640381 [b 1448860931961619376181903073070075679069077805830223422136894064428311607997327307864512 []]],b 1188867934044269549728817226382701159420498821337168227824305716 [b 6167204037424170618228346401169608929975264443675614828212526465701489750735905263327780641253 [b 2735322768157196383901066552078712665931522608812451752904389965302604439431562356027214356780 []],b 7893604574767870481476676278698061750701993944463374976236263900127286740531 [b 862247684782672129044455982315663432990156632671731266654986777767473457152827287543061 []],b 169016103117759848066505505431011790977421719692454441127189827632740815 []],b 9306653666683405875995046840007104981549489496470827816507234 [b 21290128035879398582801706088596777470915043189471165273276606120927608754213 [],b 92144510069688681524095480791513023361260131928876029843275907584827348651270 [b 402742435166810943774128746188503482995623876604993646437307975991920332271737827604182375 [],b 1491207626979814997080393703008883419109104521872319617241250438128920065675599027632185740 [],b 18412636952351145429028316500813820298909623600362081583592687080800500827416853270 []],b 58368225112134750858881681936562407921541082491195237683965111572027751806324 [],b 4062692395952013254034504150007373151392619894362030184872946144827617582403 [],b 1465661730112383628870812023512053820682409123207282456591598679714527708645312 [],b 1465661730112383968418430297565304940848334128471408022654991110204127704658213 []],c,b 609917127900827190775761214348087329672517789689292729827814503672 [b 1060894425883767459565010895205354687077452968667105281769528227784130526 [],b 5954466413011765442135598560478964634171321271122280536658750962744227708234516 [b 727668852717743533115890814482559047962336113100276398492857186557614484895818164527783605214 []],b 1011496253326410418410846509846523779984980012657423335271347627854130627 []],c,b 609917127900827190775761214348087329672517789689292729827518402673 [b 21149900011086779979378126282251434431230107177117096174801735196127430627851 [],b 17389224332157617080581296269429582274317367717880434940549207505727527630481 [b 687637218251961927849405146585213455473791149304552665655304328178445747203854427815704263 []],b 35160168780873209566783283033728488048970790353723205300685555059327537620481 []],c,c,c,c]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_16V : checkCert [[105, 193, 13, 3], [381, 193, 13, 3], [92, 193, 13, 3], [348, 193, 13, 3], [284, 193, 13, 3], [276, 193, 13, 3]] 9 2 1 false [193, 13, 3] (decode (List.length [193, 13, 3] : Nat) cert2_1_13_16T) = true := by decide +kernel
lemma cert2_1_13_16 : Closed 2 1 false [193, 13, 3] := close cert2_1_13_16V (add cert2_1_13_17 (add cert2_1_13_18 (add cert2_1_13_19 (add cert2_1_13_20 (add cert2_1_13_21 (add cert2_1_13_22 base))))))

def cert2_1_13_24T : Tree := b 1023442824930773590433982975162340901372441490369240480427485170362 [b 28301315916816784485715072559498419501807305322600886629148227617082354 [b 213769558574211935293833117653514564071583282840663934488332362030231319042224646188541963823527326471580 [],b 1148331335934164164513651020038132554350095257683347950333834735472006663656027841760523 [],b 1182159005929087633976097666432600631633086247175223576684860132788010281133027582170643 [],b 75654190628907266743910724435812960949057530352511796714069049640103998295622527354067182 [],b 70234680311634391767745380520050536020631660065543826527239999108370258940456327713802654 []],b 32886206378170009926582541232268365188502344346856507182336827856172043 [b 1547397662061692554975363344456504308102106384506976606065000900518530536027167543280 []],b 12387677372746126086775677726833777595500442419833346856904871227841760523 []]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_24V : checkCert [] 9 2 1 false [493, 197, 13, 3] (decode (List.length [493, 197, 13, 3] : Nat) cert2_1_13_24T) = true := by decide +kernel
lemma cert2_1_13_24 : Closed 2 1 false [493, 197, 13, 3] := close cert2_1_13_24V base

def cert2_1_13_25T : Tree := b 1217054724796879805252411900459454898406883192941272481327637250814 [b 326696149201581477478097702525494380378289123081614820909111157827470286531 [b 263910532173112411747153860032251417983721524424758793086048273632841851092020827147863520 [],b 55632433159579191166931932342433633760170783573130672707462427727691603921554739427450318762 []]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_25V : checkCert [] 9 2 1 false [484, 197, 13, 3] (decode (List.length [484, 197, 13, 3] : Nat) cert2_1_13_25T) = true := by decide +kernel
lemma cert2_1_13_25 : Closed 2 1 false [484, 197, 13, 3] := close cert2_1_13_25V base

def cert2_1_13_23T : Tree := b 1822551426284350247338413095266496462140070327867250314 [b 3810847586393874208844964374868106733870168835814527876240351 [b 1048685039585913441956267563572190753139421821440336645446048227876420531 [],b 65368241456552180315492926724140983244867761843359442908934627867240351 [],b 8517957419510998264717362002081338231190983823784081386142871000372027637451802 []],b 471226708905033673609912471101907459741465764074210310827854160372 [b 20439721188432903440695536693412278969431327449786845133354215227851460372 [b 9600861124125598608217919895266552129572952658693603341645811946757965201569280122027875620413 [],b 53680924965414951897665150691365743312100404309557164962727424338106224244497461292151643155936227802574163 [],b 138822482388877295103434251890903861392059359698762939061315498102254038632027574361802 [],b 192464822479578547394555769063223320221665770475546027849981724665125823708381424827243851670 [],b 4501539135012256894184437517669497351127962481738249870594758483150844098538164827863154702 []],b 9214016813145343708836034027780132067642269272112100577033892555352828127580761243 [b 2593518347714702179818772833510431271086284031261847997572188768101795249027688783324227850347612 []],b 114302973505481361240063613793728498014970771736595773592876326618427581670423 []],b 30238278488514910080172152022882655865938811655522342327814052637 [b 1338147427129707964544865533699750384230516762961065056031227316766627860257431 [b 181054378186801482737409811333609659164034555587675184258866678796605227783605214 [],b 141889401854825930192161337071488829843606297101780671227839061633305203609727251346870 []]],b 163014458478507892484894515884629239477748859078680897327802167453 [b 1308136297886510609053890911176083904491562826626314869688160007227851704263 [b 2427354360701062668608225641575820218673364651347623674558700365952565848632257927135862470 []],b 82939041853655296423039357809490526891799164065360912849686991427802647531 [],b 40879533620505630803173433588514255625052118874170855570187981627857421360 [b 7344173078544699599946939093887151559882235864354758940754166261634861675627608712534 []],b 82938131725616737139465647354531556629665054431786313101988303427802647531 []],b 992844312580251917774858588628417093026351725389227547628031 [b 71831664332721017055918557975388464774244501925916257763536422669627726841305 [b 71095486187035633730915423478390363841941226554973748771594223123457904152744027178652340 [],b 12489596524272050308811000675754359877541484984008750783236087787910647233627674813520 []],b 181569967742566048172643191228588499602059735759789453006609924967851627243851670 [],b 516317133903876397124360447356575625105952134045747367071099725627318465720 [],b 45336368908667948102575479823647151758623981070945455673403649127780245163 [],b 180832675524547829691333289026949721401659782501253644594688349457107327237451860 [],b 8521698683988583948194949617762427783195581025969912074255327574620831 []],b 1312823845322746747991007767116629813516457613398835127832507614 [b 2558718980164752514636724219002631761899101823649793859762054527853712604 [b 17710752286477659998478095953743851985872625283526867829483560098920717838427765140382 []],b 543335435084466757423818580695818950211514472904617939677069715958714927875312406 [],b 6499932347094768255430289463600040748675437041374531929352704013602627480671253 [b 39604283917786575256477249504147187779895845300400724112374882245371972908514170804827867521340 []],b 4048225989991550552954204774989846505376947502610631414254848827856172043 [b 18126860093493353152691369031839351055857631467874874251000992185600189243726427167543280 []]],b 125458335618132223004734923186996775139006779607622067627467521380 [b 4284002282221509908949258799788800485599036394130875285996893805627476251830 [],b 87438509334855687259515981618330965706227801407483894256733849828407727630521874 [],b 8418978232206749783503284827854473932533284643077898152192684527516372804 []],b 3450931326498653631553352875737318423156385354676246115627706158432 [b 5155719583702730135485068813514200263383366630188072752080773027340827651 [],b 92587016281093812776241856454234322695086244110518289840417457716562180527237581460 [],b 5664851880656326777718523467459566712788503552281031672546535227341867250 [],b 29661526330567895257205114890803503599243782688463349180691020668227704236851 [],b 193690370852733590023979167290350020052005438156226027259274250727740258163 [],b 370051690445066393763267630982246956657826648762031968616612062827238451670 [b 5797855273181249575626661324504748232677743967089751423114555357770455573127532764081 [],b 11272610414034871576794509468307874539788625779022993718328372572542456428847668596327831702465 []]],c,b 176631378368923195916355060087500584654019916733227815742063 [b 118904954811905992924743896435446534588783129772300323639403454825792827806415372 [b 1516683781244429442285476119144770668274357994688002351687182280612681411435427875620413 []],b 1622878610037833384235174676989441172622710271461690477995954885453627581460732 [b 2103541515276756224442051679570424141044892837549062004147520720126521878794018337327731254806 [],b 70181585272495583817609413854682601584212579121332786109145769497057565491327637420815 []],b 137023129099985987774305231237878454339635923021882874873075378415958133827876042351 [],b 4451592090228826250035531651309090124497096689254290516579408572173627618742350 [],b 1625471188881988179226530167058961787024211744924387772758238923655227851760423 []],c]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_23V : checkCert [[493, 197, 13, 3], [484, 197, 13, 3]] 9 2 1 false [197, 13, 3] (decode (List.length [197, 13, 3] : Nat) cert2_1_13_23T) = true := by decide +kernel
lemma cert2_1_13_23 : Closed 2 1 false [197, 13, 3] := close cert2_1_13_23V (add cert2_1_13_24 (add cert2_1_13_25 base))

def cert2_1_13_26T : Tree := b 35679304350881540604384995410676179753471180727526307184 [b 23352200945529186150289363231637050462263365783721727503628471 [b 879102299732257585947633187135491882072036024236989278477027536021874 [],b 131163479065980848550778028982232293106412968184984296673805027758603421 []],b 16547148775983565084490660222810224985976606205018983146927576082134 [b 376799077395744699819577789289185560187041829989948109570100027471683250 [b 162783798246436685232595522981755924413945860188808303299217453417505480368430840884827368571402 []],b 4307360291091929008397260852377159742371060891774989034744934976127576083124 [],b 75863255401989308386161379440480163310190279957500954657933527830804053576327435762081 []],b 3943922346933844901215128840758707630545164074108663727617028345 [b 974286498556590818710708019410179841600877385436561578136293976515405627143587260 [],b 532231311097261303842654552948891616749733060148942041971128127637180245 [b 38677591726472982710193360287818958463661046522905796142248007373347520874830568027746835021 []]],b 1929630311758086968037569664398625703849810827663427531702864 [b 1030945804288405833716187458197022079624796096996254215677568827456180273 [],b 562037696386678988879966735848255984635633675139628225063944724027456180273 [],b 8156999872185683941178736010781336418704612696614524996611564927465270381 []],b 1494540860508699673192680688500626283148783969798383327403726581 [b 117389200548776886702229057451989456376233103300209205116122295834927581602734 [],b 458551564642817828404935311761937547940821091175861234054309539727581602734 []],b 25215458813070431949540137357849007441099287960384427456170283 [b 1341131551502773008251609082407130335374636675824967704424884556327727581602734 [b 181439402326610523184726591380570309105089799331677587141181580063429713796147892827374156820 []],b 142421881090154880512498483091473176494758985996062541065833781427345162780 [b 32869335368910754130552479009441837414934585544136119097374342529196353976404198827780634251 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_26V : checkCert [] 9 2 1 false [461, 13, 3] (decode (List.length [461, 13, 3] : Nat) cert2_1_13_26T) = true := by decide +kernel
lemma cert2_1_13_26 : Closed 2 1 false [461, 13, 3] := close cert2_1_13_26V base

def cert2_1_13_27T : Tree := b 106801989204204631062901314479059351307467742127402536871 [b 27236200619474332517368404693034742029414567285139469227416583270 [b 7906882244440336458309587323038575656768159782708582563892027465813072 [],b 537960878738373593116455612276534937070517733340044567422618427465813072 []],b 220843294609310085378462974438990037186635854009350244531127806215374 [b 87346766083377962005668411118324874782877630315007480114516664663527430817652 [],b 248949097186494625356248685553678195965753909958402535447345714447494956327841620537 [b 266984064805789322815697570414674947706527025150834609746127685217882130903117610927671328054 []],b 264188585344984340367586042742598034579024322176637283694546150726932027645721380 [b 1626801200567308708448511280155437527905871346891030604226408334861588993627374156820 []]],b 1189557325309426415276112723920445379754631086075298627527380614 [b 10463438962791303032512760199000025284171832795777856133986011205227470365821 [b 24379920553790137485710903578084800472400275845885786853283205075463428399356052565727238571640 [],b 3847021690902904926393960758181015685035800011420754767984509819748518232151509088555556027571420683 []]],b 9517943107311341234644575911263397606847093760604986027456708213 [b 1007801713822984480873982588610778027927589044254882224545052024427742380651 [b 2302374838272338154590272295229938714756513176195588558552927444608487475601350696580185347538027217863540 []],b 493362675419017989508672461246398029336702785911257075629870417327345760821 [b 15910280529003298557547755947824633356920822228455819215876310608235077659227615738024 []],b 463554804239837508264845434570086335131214817932121302483726185027841620537 []],b 27237701804482723294152144072711343815260978807102266027841507326 [b 178823438606748197576315746891336462178111506610429938181764100527405876213 [],b 32313706151695717082111275206918435464299626004852865903273677627548631270 [b 125483869356123406308699309234054814524920051034836900420422894641614324808330427804235167 []],b 10415596442444340115640101973179335097609858832072853594636510827720513864 [],b 115880497594032574278990039660965893126730651689999093083936010727421386750 [b 1709354347092746817666906415283423771987736133886127577546228635327403238627760318542 []],b 58835256238924774304742036853477756062644437372998455103717278122927704658213 []],b 18570794216424463474645339632425015023704132310132527738206415 [b 1184909884951136605863782040360751697041768652659284446939702700575257896602427465183072 [b 38587802884686794101011654936610176098635489326087685300743799629698751341956981811922027132674580 []],b 117628662605047265026120264923104123986633605613858914373227573280641 [b 301154497395089913361119467454784184387467737209325344825991026278690038989880527456083172 []],b 972460822837539429255869569420820319428867019444168032516067754120564027671805342 []],b 93408818342965579614265516272654794305727392659331327720831564 [b 116338764783596158365265881244420130917655987232484259409815105127781235064 [b 725161151831846798482103306910518329154062304003890307735186411387152209233227756034281 [],b 137517010534794976945763947483157013823485904574753665704656063614441123255597478845627670532814 []],b 771618564539104354250725561303948923571474209128302856171623227567381204 [],b 7879983640370284376521800263181450073806631039697008340134068290227345760821 [b 248599248735228529987327059458442957368103273343303437583550190893703195227615738024 []]],b 1494540789081048347267960344677436225326003586721109827703426851 [b 33143314461118603872365782599136022833911734139412456979146495413727856120437 [],b 35484105304779743853802501857332651790685421115467658797609624968248227783160524 []],b 216132258911978062437591320382194557787140945709493887927716082435 [b 41806822674698858322481754340878273534443921724857660526969715576427740285631 [b 15904455795193014463546655964894648921779246370400099681989420465296910056927685234071 [],b 923360776998227660773312768720457711828369332850386084921503463527191282101127714368025 []]]]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13_27V : checkCert [] 9 2 1 false [332, 13, 3] (decode (List.length [332, 13, 3] : Nat) cert2_1_13_27T) = true := by decide +kernel
lemma cert2_1_13_27 : Closed 2 1 false [332, 13, 3] := close cert2_1_13_27V base

def cert2_1_13T : Tree := b 284494024059804386058912824319114843539478937527832607154 [b 71102213214331835648186130736169504432402896227815642370 [b 11676101587257467156837062009843808492714025158416227802734561 [b 14301947739944809951781671505782851836887374510614795898336427827304165 [],b 1258194479603573640425965831262210485844811302076788467981227830724561 []],b 19068579757939527019035558386089794109421369772123070127824305716 [b 1057118985670217848377958661807842051899555494625813001511439277457648999389482927780641253 [b 128705062454260847278353007766364807732126976132772653259521950411951369383678752094827214356780 []],b 4042297700818891956471163070679303009403463426325777801913721867588527286740531 [b 499366866261316251266551308594142657303021328814536614653721934431390915690642027287543061 []],b 5332800037561178484418324448034512343531824876226583936820066816427632740815 []],b 155438512353359863701144466618615114214042557977527802134756 [b 81856015449900031927545887760184518435260221324433098916846906427861427350 [b 120733722078341305467117645466203643766065049043822954409658059036669154653608027345716280 [],b 352258646395917543756816876983551667731256720444177482018030699826440785325305549627760318524 []]],b 19068542078461059915896207079049878197953217232543473327853412706 [b 511302016548569737331249612108848733243450785326614051914124887680427726035184 [b 35938469906237235320718979318757822642867473457561711362975205844763274345370427780213645 []],b 235247750390417292749511934652500473795399364780248127904827685431270 [b 107884524095728484652075685128290072860552664795436307761409321474462575847227605327481 []],b 2896459333011496860920680539668470808828199888982682239103644315487488827475613082 []],b 1197198889975108420055625753231729915482981062988934627708213456 [b 7164843370215835335626809169401670014100778558053098387935546027705238614 [],b 2220538560603741288714017661293587171593480877369121597566795502490027286740531 [b 4197630122490554054915817100140888989439901380049388876430022688619408909325689344827831702465 []],b 2798046078637451584649435159367854062823514139247639629283212777027815043726 [],b 26716513140834190521442511732033895909244784791019653574994155725056279727617382504 [],b 270503547150203723339771494950705793092295225689306105583254016427763240581 [b 6662671260760952204058380473485889149010674790120985321991657635537575025980927831204756 []]],b 1246635836939985963808936047759956010863713952619072443526627782613405 [b 511302016548569737331249612108848733243450785326614051914124887680427638025174 [b 506437715571561257096627043809964914215854962190707321105405270681085281601762667727132645780 []],b 13937750231585368824317889426309111973752042107908764731008427826034175 [b 742774743243506063321342063721649453605128726771066326339572823883666118758209627164853720 []],b 58669043300692777569306938274928663899824163572447458696695092027468521703 []],b 2919205698828224562261101464061658817889954130614527830521647 [b 5623980421096570964061236437552848279408114637532019871067334827840623157 [b 1008002918609147178277943039293939010256135537022828215217350085594908134827781532604 [],b 44398504740290654066856080998834084644162412274095441372867084743282043129704027843516027 []],b 647532796780528110975100653247271298201548616233260314118627703125846 [],b 129190951601684262818889793286504013448785176143198563064823170374101427276840531 [b 9212258542408772364995538934365824782543460711445775282085810136995098427573082614 []]],b 1749529290250060638346986161634758050554570752422827715642380 [b 529952410748412882575780431097580411772248092298881753580199727486523170 [],b 2596126956998338197101555847049713575911994774177112237742527402185673 []],b 19896129581230062424032422533347446565302928399180727703125846 [b 40826661412575678428358024534129704022259780571695172194281991227781526340 [b 7367112831788349618539508839475537003481805101682805292342473575907121967055679834427782043561 [],b 185864598053831845017460337866343676324308670024815803607373064607426587227513786240 []]]],c,c,c,c,c,c,c,c,c,c,c,c,c,c,c,c,c]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma cert2_1_13V : checkCert [[178, 13, 3], [179, 13, 3], [243, 13, 3], [247, 13, 3], [255, 13, 3], [162, 13, 3], [227, 13, 3], [231, 13, 3], [239, 13, 3], [495, 13, 3], [199, 13, 3], [207, 13, 3], [463, 13, 3], [193, 13, 3], [197, 13, 3], [461, 13, 3], [332, 13, 3]] 9 2 1 false [13, 3] (decode (List.length [13, 3] : Nat) cert2_1_13T) = true := by decide +kernel
lemma cert2_1_13 : Closed 2 1 false [13, 3] := close cert2_1_13V (add cert2_1_13_1 (add cert2_1_13_2 (add cert2_1_13_3 (add cert2_1_13_5 (add cert2_1_13_6 (add cert2_1_13_7 (add cert2_1_13_8 (add cert2_1_13_9 (add cert2_1_13_10 (add cert2_1_13_11 (add cert2_1_13_12 (add cert2_1_13_14 (add cert2_1_13_15 (add cert2_1_13_16 (add cert2_1_13_23 (add cert2_1_13_26 (add cert2_1_13_27 base)))))))))))))))))



lemma maskSum_prefix {G : Type} [AddCommGroup G] [DecidableEq G] {k m : Nat}
    (a : Fin k → G) (hm : m ≤ k) :
    maskSum a ((1 <<< m) - 1) = ∑ i : Fin m, a ⟨i.val, by omega⟩ := by
  simp only [maskSum]
  have htb : ∀ i : Fin k, (((1 <<< m) - 1 : Nat).testBit i.val = true) ↔ i.val < m := by
    intro i
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    simp
  have h1 : ∑ i : Fin k, (if (((1 <<< m) - 1 : Nat).testBit i.val = true) then a i else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < m), a i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hilt : i.val < m
    · simp [hilt, (htb i).mpr hilt]
    · have hfalse : (((1 <<< m) - 1 : Nat).testBit i.val) = false := by
        cases h : (((1 <<< m) - 1 : Nat).testBit i.val)
        · rfl
        · exact absurd ((htb i).mp h) hilt
      simp [hilt, hfalse]
  rw [h1]
  symm
  refine Finset.sum_nbij (fun i : Fin m => (⟨i.val, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
  · intro i _; simp [i.isLt]
  · intro i1 _ i2 _ h
    have hval : (⟨i1.val, by omega⟩ : Fin k).val = (⟨i2.val, by omega⟩ : Fin k).val := congrArg Fin.val h
    exact Fin.ext hval
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter] at hi
    exact ⟨⟨i.val, hi.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  · intro _ _; rfl

lemma maskSum_pair {G : Type} [AddCommGroup G] {k : Nat}
    (a : Fin k → G) (r : Nat) (hr : 2 * r + 1 < k) :
    maskSum a ((1 <<< (2 * r)) ||| (1 <<< (2 * r + 1))) =
      a ⟨2 * r, by omega⟩ + a ⟨2 * r + 1, by omega⟩ := by
  simp only [maskSum]
  let i1 : Fin k := ⟨2 * r, by omega⟩
  let i2 : Fin k := ⟨2 * r + 1, by omega⟩
  have hne : i1 ≠ i2 := by
    intro h
    have hv : (2 * r : Nat) = 2 * r + 1 := congrArg Fin.val h
    omega
  have hsub : ({i1, i2} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne]
    have ht1 : (((1 <<< (2 * r)) ||| (1 <<< (2 * r + 1))).testBit i1.val) = true := by
      simp [i1, Nat.testBit_or]
    have ht2 : (((1 <<< (2 * r)) ||| (1 <<< (2 * r + 1))).testBit i2.val) = true := by
      simp [i2, Nat.testBit_or]
    simp [ht1, ht2, i1, i2]
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have h1 : j.val ≠ 2 * r := fun h => hj.1 (Fin.ext h)
    have h2 : j.val ≠ 2 * r + 1 := fun h => hj.2 (Fin.ext h)
    have htb : (((1 <<< (2 * r)) ||| (1 <<< (2 * r + 1))).testBit j.val) = false := by
      rw [Nat.testBit_or, testBit_one_shift, testBit_one_shift, beq_false_of_ne h1.symm, beq_false_of_ne h2.symm]; rfl
    simp [htb]


lemma maskSum_triple {G : Type} [AddCommGroup G] {k : Nat}
    (a : Fin k → G) (x y z : Fin k) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    maskSum a ((1 <<< x.val) ||| (1 <<< y.val) ||| (1 <<< z.val)) = a x + a y + a z := by
  simp only [maskSum]
  have hsub : ({x, y, z} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · have hx_not : x ∉ ({y, z} : Finset (Fin k)) := by simp [hxy, hxz]
    rw [Finset.sum_insert hx_not, Finset.sum_pair hyz]
    have htx : (((1 <<< x.val) ||| (1 <<< y.val) ||| (1 <<< z.val)).testBit x.val) = true := by
      rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shift]; simp
    have hty : (((1 <<< x.val) ||| (1 <<< y.val) ||| (1 <<< z.val)).testBit y.val) = true := by
      rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shift, testBit_one_shift]; simp
    have htz : (((1 <<< x.val) ||| (1 <<< y.val) ||| (1 <<< z.val)).testBit z.val) = true := by
      rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shift, testBit_one_shift, testBit_one_shift]; simp
    simp [htx, hty, htz, add_assoc]
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have h1 : x.val ≠ j.val := fun h => hj.1 (Fin.ext h.symm)
    have h2 : y.val ≠ j.val := fun h => hj.2.1 (Fin.ext h.symm)
    have h3 : z.val ≠ j.val := fun h => hj.2.2 (Fin.ext h.symm)
    have htb : (((1 <<< x.val) ||| (1 <<< y.val) ||| (1 <<< z.val)).testBit j.val) = false := by
      rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shift, testBit_one_shift, testBit_one_shift,
          beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3]; rfl
    simp [htb]

lemma pair_triple_enum {G : Type} [AddCommGroup G] [DecidableEq G]
    (A P T : Finset G) (h0 : (0 : G) ∉ A) (hA : A.card = 9)
    (hPA : P ⊆ A) (hPinv : ∀ x ∈ P, -x ∈ P ∧ -x ≠ x)
    (hTA : T ⊆ A) (hTcard : T.card = 3) (hTsum : ∑ x ∈ T, x = 0) :
    ∃ (p q : Nat) (a : Fin 9 → G),
      P.card = 2 * p ∧ q = (T ∩ P).card ∧ q ≤ p ∧ q ≤ 3 ∧ 3 - q ≤ 9 - 2 * p ∧
      Function.Injective a ∧ Finset.univ.image a = A ∧
      (∀ (r : Nat) (_ : r < p) (h1 : 2 * r < 9) (h2 : 2 * r + 1 < 9),
        a ⟨2 * r, h1⟩ + a ⟨2 * r + 1, h2⟩ = 0) ∧
      (Finset.univ.filter (fun i : Fin 9 => i.val < 2 * p)).image a = P ∧
      (∀ (i : Nat) (_ : i < q) (h1 : 2 * i < 9), a ⟨2 * i, h1⟩ ∈ T ∩ P) ∧
      (∀ (j : Nat) (_ : j < 3 - q) (h1 : 2 * p + j < 9), a ⟨2 * p + j, h1⟩ ∈ T \ P) := by
  let Q := T ∩ P
  let q := Q.card
  have hQsubP : Q ⊆ P := Finset.inter_subset_right
  have hQsubT : Q ⊆ T := Finset.inter_subset_left
  have hQ_disj : Disjoint Q (Q.image (fun x => -x)) := by
    rw [Finset.disjoint_left]
    intro x hx hnx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hnx
    have hxT : x ∈ T := hQsubT hx
    have hyT : y ∈ T := hQsubT hy
    have hyP : y ∈ P := hQsubP hy
    have hxy : y ≠ x := by rw [← hyx]; exact (hPinv y hyP).2.symm
    have hT2 : ({y, x} : Finset G) ⊆ T := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hrem_card : (T \ {y, x}).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT2, hTcard, Finset.card_pair hxy]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hrem_card
    have hzT : z ∈ T := (Finset.mem_sdiff.mp (hz ▸ Finset.mem_singleton_self z)).1
    have hsplit : T = {y, x} ∪ (T \ {y, x}) := (Finset.union_sdiff_of_subset hT2).symm
    have hdisj_s : Disjoint ({y, x} : Finset G) (T \ {y, x}) := Finset.disjoint_sdiff
    have hsum0 : y + x + z = 0 := by
      have := hTsum
      rw [hsplit, Finset.sum_union hdisj_s, Finset.sum_pair hxy, hz, Finset.sum_singleton] at this
      exact this
    have hz0 : z = 0 := by
      rw [← hyx, add_neg_cancel, zero_add] at hsum0; exact hsum0
    exact h0 (hTA (hz0 ▸ hzT))
  let Qpair := Q ∪ Q.image (fun x => -x)
  have hQp_sub : Qpair ⊆ P := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hQsubP h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      exact (hPinv y (hQsubP hy)).1
  have hQp_card : Qpair.card = 2 * q := by
    rw [Finset.card_union_of_disjoint hQ_disj,
        Finset.card_image_of_injective _ (fun x y h => neg_inj.mp h)]
    omega
  let P_rest := P \ Qpair
  have hPr_inv : ∀ x ∈ P_rest, -x ∈ P_rest ∧ -x ≠ x := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    have hnx := hPinv x hx.1
    refine ⟨Finset.mem_sdiff.mpr ⟨hnx.1, ?_⟩, hnx.2⟩
    intro hmem
    apply hx.2
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-x, h1, neg_neg x⟩)
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h2
      have : x = y := neg_inj.mp hyx.symm
      exact Finset.mem_union_left _ (this ▸ hy)
  obtain ⟨p', f', hf'_inj, hf'_img, hf'_sum⟩ := inv_pair_partition P_rest hPr_inv
  have hPr_card : P_rest.card = 2 * p' := by
    rw [← hf'_img, Finset.card_image_of_injective _ hf'_inj, Finset.card_fin]
  have hP_card : P.card = 2 * (q + p') := by
    have h1 : P_rest.card = P.card - Qpair.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hQp_sub]
    have hle := Finset.card_le_card hQp_sub
    omega
  let p := q + p'
  have hp_le4 : 2 * p ≤ 9 := by have := Finset.card_le_card hPA; omega
  let eQ : Q ≃ Fin q := Q.equivFin
  let fP : Fin (2 * p) → G := fun i =>
    if h : i.val < 2 * q then
      if i.val % 2 = 0 then (eQ.symm ⟨i.val / 2, by omega⟩).val
      else -(eQ.symm ⟨i.val / 2, by omega⟩).val
    else f' ⟨i.val - 2 * q, by omega⟩
  have hfP_inj : Function.Injective fP := by
    intro i j hij
    have hmem_Q : ∀ (t : Fin q), (eQ.symm t).val ∈ Q := fun t => (eQ.symm t).property
    have hmem_f' : ∀ (t : Fin (2 * p')), f' t ∉ Qpair := fun t =>
      (Finset.mem_sdiff.mp (hf'_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t))).2
    by_cases hi : i.val < 2 * q <;> by_cases hj : j.val < 2 * q
    · simp only [fP, hi, hj, ↓reduceDIte] at hij
      by_cases hei : i.val % 2 = 0 <;> by_cases hej : j.val % 2 = 0
      · simp only [hei, hej, ↓reduceIte] at hij
        have := eQ.symm.injective (Subtype.ext hij)
        have hval : i.val / 2 = j.val / 2 := congrArg Fin.val this
        exact Fin.ext (by omega)
      · simp only [hei, hej, ↓reduceIte] at hij
        have h1 : (eQ.symm ⟨i.val / 2, by omega⟩).val ∈ Q := hmem_Q _
        have h2 : -(eQ.symm ⟨j.val / 2, by omega⟩).val ∈ Q.image (fun x => -x) :=
          Finset.mem_image_of_mem _ (hmem_Q _)
        rw [← hij] at h2
        exact absurd h2 (Finset.disjoint_left.mp hQ_disj h1)
      · simp only [hei, hej, ↓reduceIte] at hij
        have h1 : (eQ.symm ⟨j.val / 2, by omega⟩).val ∈ Q := hmem_Q _
        have h2 : -(eQ.symm ⟨i.val / 2, by omega⟩).val ∈ Q.image (fun x => -x) :=
          Finset.mem_image_of_mem _ (hmem_Q _)
        rw [hij] at h2
        exact absurd h2 (Finset.disjoint_left.mp hQ_disj h1)
      · simp only [hei, hej, ↓reduceIte] at hij
        have := eQ.symm.injective (Subtype.ext (neg_inj.mp hij))
        have hval : i.val / 2 = j.val / 2 := congrArg Fin.val this
        exact Fin.ext (by omega)
    · simp only [fP, hi, hj, ↓reduceDIte] at hij
      have h1 : fP i ∈ Qpair := by
        simp only [fP, hi, ↓reduceDIte]
        split_ifs
        · exact Finset.mem_union_left _ (hmem_Q _)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hmem_Q _))
      have h2 : fP i = f' ⟨j.val - 2 * q, by omega⟩ := by simpa [fP, hi] using hij
      exact absurd (h2 ▸ h1) (hmem_f' _)
    · simp only [fP, hi, hj, ↓reduceDIte] at hij
      have h1 : fP j ∈ Qpair := by
        simp only [fP, hj, ↓reduceDIte]
        split_ifs
        · exact Finset.mem_union_left _ (hmem_Q _)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hmem_Q _))
      have h2 : fP j = f' ⟨i.val - 2 * q, by omega⟩ := by simpa [fP, hj] using hij.symm
      exact absurd (h2 ▸ h1) (hmem_f' _)
    · simp only [fP, hi, hj, ↓reduceDIte] at hij
      have hval : i.val - 2 * q = j.val - 2 * q := congrArg Fin.val (hf'_inj hij)
      exact Fin.ext (by omega)
  have hfP_img : Finset.univ.image fP = P := by
    apply Finset.eq_of_subset_of_card_le
    · intro g hg
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
      by_cases hi : i.val < 2 * q
      · simp only [fP, hi, ↓reduceDIte]
        split_ifs
        · exact hQsubP (eQ.symm _).property
        · exact (hPinv _ (hQsubP (eQ.symm _).property)).1
      · simp only [fP, hi, ↓reduceDIte]
        exact (Finset.mem_sdiff.mp (hf'_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).1
    · rw [Finset.card_image_of_injective _ hfP_inj, Finset.card_fin, hP_card]
  -- Now enumerate T \ P right after P, then A \ (P ∪ T)!
  let R1 := T \ P
  have hR1_card : R1.card = 3 - q := by
    rw [Finset.card_sdiff, Finset.inter_comm, hTcard]
  have hPR1_disj : Disjoint P R1 := Finset.disjoint_sdiff
  have hPR1_sub : P ∪ R1 ⊆ A := Finset.union_subset hPA (Finset.Subset.trans Finset.sdiff_subset hTA)
  have hPR1_card : (P ∪ R1).card = 2 * p + (3 - q) := by
    rw [Finset.card_union_of_disjoint hPR1_disj, hP_card, hR1_card]
  have hq_le3 : q ≤ 3 := by have := Finset.card_le_card hQsubT; omega
  have h3q_le : 3 - q ≤ 9 - 2 * p := by have := Finset.card_le_card hPR1_sub; omega
  let eR1 : R1 ≃ Fin (3 - q) := R1.equivFinOfCardEq hR1_card
  let fPR1 : Fin (2 * p + (3 - q)) → G := fun i =>
    if h : i.val < 2 * p then fP ⟨i.val, h⟩
    else (eR1.symm ⟨i.val - 2 * p, by omega⟩).val
  have hfPR1_inj : Function.Injective fPR1 := by
    intro i j hij
    by_cases hi : i.val < 2 * p <;> by_cases hj : j.val < 2 * p
    · simp only [fPR1, hi, hj, ↓reduceDIte] at hij
      have hval : (⟨i.val, hi⟩ : Fin (2 * p)).val = (⟨j.val, hj⟩ : Fin (2 * p)).val := congrArg Fin.val (hfP_inj hij)
      exact Fin.ext hval
    · simp only [fPR1, hi, hj, ↓reduceDIte] at hij
      have h1 : fP ⟨i.val, hi⟩ ∈ P := hfP_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have h2 : (eR1.symm ⟨j.val - 2 * p, by omega⟩).val ∉ P :=
        (Finset.mem_sdiff.mp (eR1.symm _).property).2
      exact absurd (hij ▸ h1) h2
    · simp only [fPR1, hi, hj, ↓reduceDIte] at hij
      have h1 : fP ⟨j.val, hj⟩ ∈ P := hfP_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have h2 : (eR1.symm ⟨i.val - 2 * p, by omega⟩).val ∉ P :=
        (Finset.mem_sdiff.mp (eR1.symm _).property).2
      exact absurd (hij.symm ▸ h1) h2
    · simp only [fPR1, hi, hj, ↓reduceDIte] at hij
      have hval : i.val - 2 * p = j.val - 2 * p := congrArg Fin.val (eR1.symm.injective (Subtype.ext hij))
      exact Fin.ext (by omega)
  have hfPR1_img : Finset.univ.image fPR1 = P ∪ R1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro g hg
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
      by_cases hi : i.val < 2 * p
      · simp only [fPR1, hi, ↓reduceDIte]
        exact Finset.mem_union_left _ (hfP_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · simp only [fPR1, hi, ↓reduceDIte]
        exact Finset.mem_union_right _ (eR1.symm _).property
    · rw [Finset.card_image_of_injective _ hfPR1_inj, Finset.card_fin, hPR1_card]
  obtain ⟨a, ha_inj, ha_img, ha_eq⟩ :=
    extend_inj A (P ∪ R1) hPR1_sub hA hPR1_card fPR1 hfPR1_inj hfPR1_img
  refine ⟨p, q, a, hP_card, rfl, by omega, hq_le3, h3q_le, ha_inj, ha_img, ?_, ?_, ?_, ?_⟩
  · intro r hr h1lt h2lt
    rw [ha_eq ⟨2 * r, by omega⟩, ha_eq ⟨2 * r + 1, by omega⟩]
    have h1 : 2 * r < 2 * p := by omega
    have h2 : 2 * r + 1 < 2 * p := by omega
    simp only [fPR1, h1, h2, ↓reduceDIte]
    by_cases hrq : r < q
    · have h1' : 2 * r < 2 * q := by omega
      have h2' : 2 * r + 1 < 2 * q := by omega
      simp only [fP, h1', h2', ↓reduceDIte]
      have he1 : (2 * r) % 2 = 0 := by omega
      have he2 : (2 * r + 1) % 2 ≠ 0 := by omega
      have hd1 : (2 * r) / 2 = r := by omega
      have hd2 : (2 * r + 1) / 2 = r := by omega
      simp only [he1, he2, ↓reduceIte]
      have heq1 : (⟨(2 * r) / 2, by omega⟩ : Fin q) = ⟨r, hrq⟩ := Fin.ext hd1
      have heq2 : (⟨(2 * r + 1) / 2, by omega⟩ : Fin q) = ⟨r, hrq⟩ := Fin.ext hd2
      rw [heq1, heq2, add_neg_cancel]
    · have h1' : ¬(2 * r < 2 * q) := by omega
      have h2' : ¬(2 * r + 1 < 2 * q) := by omega
      simp only [fP, h1', h2', ↓reduceDIte]
      have hidx1 : (⟨2 * r - 2 * q, by omega⟩ : Fin (2 * p')) = ⟨2 * (r - q), by omega⟩ := Fin.ext (by dsimp; omega)
      have hidx2 : (⟨2 * r + 1 - 2 * q, by omega⟩ : Fin (2 * p')) = ⟨2 * (r - q) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx1, hidx2]
      exact hf'_sum ⟨r - q, by omega⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro g hg
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have heq := ha_eq ⟨i.val, by omega⟩
      simp only [fPR1, hi, ↓reduceDIte] at heq
      have hfin : (⟨i.val, by omega⟩ : Fin 9) = i := Fin.ext rfl
      rw [hfin] at heq
      have hmem : fP ⟨i.val, hi⟩ ∈ Finset.univ.image fP := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rw [hfP_img] at hmem
      rw [heq]
      exact hmem
    · rw [Finset.card_image_of_injective _ ha_inj, hP_card]
      have hcf : (Finset.univ.filter (fun i : Fin 9 => i.val < 2 * p)).card = 2 * p := by
        have hbij : (Finset.univ.filter (fun i : Fin 9 => i.val < 2 * p)).card = (Finset.univ : Finset (Fin (2 * p))).card := by
          refine Finset.card_bij (fun i hi => ⟨i.val, by simp at hi; exact hi⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i1 hi1 i2 hi2 h
            have hval : (⟨i1.val, by simp at hi1; exact hi1⟩ : Fin (2 * p)).val = (⟨i2.val, by simp at hi2; exact hi2⟩ : Fin (2 * p)).val := congrArg Fin.val h
            exact Fin.ext hval
          · intro t _; exact ⟨⟨t.val, by omega⟩, by simp [t.isLt], rfl⟩
        rw [hbij, Finset.card_fin]
      omega
  · intro i hi h1lt
    rw [ha_eq ⟨2 * i, by omega⟩]
    have h1 : 2 * i < 2 * p := by omega
    have h2 : 2 * i < 2 * q := by omega
    have h3 : (2 * i) % 2 = 0 := by omega
    simp only [fPR1, fP, h1, h2, h3, ↓reduceDIte, ↓reduceIte]
    exact (eQ.symm _).property
  · intro j hj h1lt
    rw [ha_eq ⟨2 * p + j, by omega⟩]
    have h1 : ¬(2 * p + j < 2 * p) := by omega
    simp only [fPR1, h1, ↓reduceDIte]
    exact (eR1.symm _).property

lemma sum_three_of_mem {G : Type} [AddCommGroup G] [DecidableEq G]
    (T : Finset G) (hT : T.card = 3) (x y z : G)
    (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    x + y + z = ∑ w ∈ T, w := by
  have hsub : ({x, y, z} : Finset G) ⊆ T := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hcard : ({x, y, z} : Finset G).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  have heq : ({x, y, z} : Finset G) = T := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← heq, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz, add_assoc]

end OMA.SeqNine

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_arxiv_2205_12017_R1_H2_R2_H2_R1.H4 := by
  classical
  intro G _ _ A h0 hcard hzero
  by_contra hnot
  have hex : ∃ n, ∃ B : Finset G, B ⊆ A ∧ B.Nonempty ∧ B.card = n ∧ ∑ x ∈ B, x = 0 := by
    rcases hzero with ⟨B, hBA, hBne, hBsum⟩
    exact ⟨B.card, B, hBA, hBne, rfl, hBsum⟩
  obtain ⟨B, hBA, hBne, hBcard, hBsum⟩ := Nat.find_spec hex
  have hmin : ∀ C : Finset G, C ⊆ A → C.Nonempty → C.card < Nat.find hex → ∑ x ∈ C, x ≠ 0 := by
    intro C hCA hCne hClt hCsum
    exact Nat.find_min hex hClt ⟨C, hCA, hCne, rfl, hCsum⟩
  generalize Nat.find hex = m at hBcard hmin
  have hm_ge2 : 2 ≤ m := by
    have hpos : 1 ≤ m := by rw [← hBcard]; exact Finset.Nonempty.card_pos hBne
    by_contra hlt
    have hm1 : m = 1 := by omega
    rw [hm1] at hBcard
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hBcard
    simp only [Finset.sum_singleton] at hBsum
    subst hBsum
    exact h0 (hBA (Finset.mem_singleton_self 0))
  have hm_le9 : m ≤ 9 := by
    have := Finset.card_le_card hBA; omega
  by_cases hm2 : m = 2
  · let P := A.filter (fun x => -x ∈ A ∧ -x ≠ x)
    have hinv : ∀ x ∈ P, -x ∈ P ∧ -x ≠ x := by
      intro x hx
      simp only [P, Finset.mem_filter] at hx ⊢
      refine ⟨⟨hx.2.1, by simp [hx.1], fun h => hx.2.2 (by simpa using h.symm)⟩, hx.2.2⟩
    have hPsub : P ⊆ A := Finset.filter_subset _ _
    have hPne : P.Nonempty := by
      rw [hm2] at hBcard
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hBcard
      rw [Finset.sum_pair hxy] at hBsum
      have hy : y = -x := eq_neg_of_add_eq_zero_right hBsum
      refine ⟨x, ?_⟩
      simp only [P, Finset.mem_filter]
      exact ⟨hBA (by simp), hy ▸ hBA (by simp), hy ▸ hxy.symm⟩
    -- Helper: given any enumeration a of A whose first 2p elements are inverse pairs covering P,
    -- isForbMask 9 2 p no3 holds (provided no3 -> no 3-element zero-sum subset)
    have mk_forb : ∀ (p : Nat) (a : Fin 9 → G) (no3 : Bool),
        Function.Injective a → Finset.univ.image a = A →
        P.card = 2 * p →
        (Finset.univ.filter (fun i : Fin 9 => i.val < 2 * p)).image a = P →
        (∀ (r : Nat) (_ : r < p) (h1 : 2 * r < 9) (h2 : 2 * r + 1 < 9),
          a ⟨2 * r, h1⟩ + a ⟨2 * r + 1, h2⟩ = 0) →
        (no3 = true → ∀ T : Finset G, T ⊆ A → T.card = 3 → ∑ x ∈ T, x ≠ 0) →
        ∀ mask, OMA.SeqNine.isForbMask 9 2 p no3 mask = true →
          OMA.SeqNine.maskSum a mask ≠ 0 := by
      intro p a no3 ha_inj ha_img hPcard hPimg hpsum hno3 mask hm
      have hp_le4 : 2 * p ≤ 9 := by have := Finset.card_le_card hPsub; omega
      have ha0 : ∀ i : Fin 9, a i ≠ 0 := by
        intro i hi
        have : a i ∈ A := ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
        rw [hi] at this; exact h0 this
      simp only [OMA.SeqNine.isForbMask, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hm
      let S := Finset.univ.filter (fun i : Fin 9 => mask.testBit i.val = true)
      have hScard : S.card = OMA.SeqNine.popcnt 9 mask :=
        (OMA.SeqNine.popcnt_eq_card mask).symm
      rcases hm with (⟨h1, h2⟩ | ⟨⟨_, hpc2⟩, hnotpair⟩) | ⟨⟨hno3t, hpc3⟩, _⟩
      · have hS1 : S.card = 1 := by omega
        obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hS1
        rw [OMA.SeqNine.maskSum_eq_sum_image a ha_inj]
        change ∑ x ∈ S.image a, x ≠ 0
        rw [hi0, Finset.image_singleton, Finset.sum_singleton]
        exact ha0 i0
      · have hS2 : S.card = 2 := by omega
        obtain ⟨i1, i2, hne, hS12⟩ := Finset.card_eq_two.mp hS2
        rw [OMA.SeqNine.maskSum_eq_sum_image a ha_inj]
        change ∑ x ∈ S.image a, x ≠ 0
        rw [hS12, Finset.image_insert, Finset.image_singleton, Finset.sum_pair (fun h => hne (ha_inj h))]
        intro hsum0
        have ha1A : a i1 ∈ A := ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i1)
        have ha2A : a i2 ∈ A := ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i2)
        have hneg : a i2 = -a i1 := eq_neg_of_add_eq_zero_right hsum0
        have ha1P : a i1 ∈ P := by
          simp only [P, Finset.mem_filter]
          exact ⟨ha1A, hneg ▸ ha2A, fun h => hne (ha_inj (hneg.trans h).symm)⟩
        rw [← hPimg] at ha1P
        obtain ⟨j1, hj1, hj1eq⟩ := Finset.mem_image.mp ha1P
        have hi1j1 : i1 = j1 := ha_inj hj1eq.symm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1
        have hi1_lt : i1.val < 2 * p := hi1j1 ▸ hj1
        let r := i1.val / 2
        have hr : r < p := by omega
        have hpair_zero : a ⟨2 * r, by omega⟩ + a ⟨2 * r + 1, by omega⟩ = 0 := hpsum r hr (by omega) (by omega)
        have hmem : ∀ i : Fin 9, mask.testBit i.val = true ↔ i = i1 ∨ i = i2 := by
          intro i
          have : i ∈ S ↔ i = i1 ∨ i = i2 := by rw [hS12]; simp
          simpa [S] using this
        have hbits : mask.testBit (2 * r) = true ∧ mask.testBit (2 * r + 1) = true := by
          by_cases heven : i1.val % 2 = 0
          · have hi1' : i1 = ⟨2 * r, by omega⟩ := Fin.ext (by dsimp [r]; omega)
            have hi2' : i2 = ⟨2 * r + 1, by omega⟩ := by
              apply ha_inj
              have : a i1 + a ⟨2 * r + 1, by omega⟩ = 0 := by rw [congrArg a hi1']; exact hpair_zero
              exact add_left_cancel (hsum0.trans this.symm)
            exact ⟨(hmem ⟨2 * r, by omega⟩).mpr (Or.inl hi1'.symm),
                   (hmem ⟨2 * r + 1, by omega⟩).mpr (Or.inr hi2'.symm)⟩
          · have hi1' : i1 = ⟨2 * r + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
            have hi2' : i2 = ⟨2 * r, by omega⟩ := by
              apply ha_inj
              have : a ⟨2 * r, by omega⟩ + a i1 = 0 := by rw [congrArg a hi1']; exact hpair_zero
              rw [add_comm] at this
              exact add_left_cancel (hsum0.trans this.symm)
            exact ⟨(hmem ⟨2 * r, by omega⟩).mpr (Or.inr hi2'.symm),
                   (hmem ⟨2 * r + 1, by omega⟩).mpr (Or.inl hi1'.symm)⟩
        have hisp : OMA.SeqNine.isKnownPair p mask = true := by
          simp only [OMA.SeqNine.isKnownPair, List.any_eq_true, List.mem_range,
            Bool.and_eq_true]
          exact ⟨r, hr, hbits.1, hbits.2⟩
        exact Bool.false_ne_true (hnotpair.symm.trans hisp)
      · rw [OMA.SeqNine.maskSum_eq_sum_image a ha_inj]
        refine hno3 hno3t (S.image a) ?_ ?_
        · intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
        · rw [Finset.card_image_of_injective _ ha_inj]; omega
    by_cases h3 : ∃ T : Finset G, T ⊆ A ∧ T.card = 3 ∧ ∑ x ∈ T, x = 0
    · rcases h3 with ⟨T, hTA, hTcard, hTsum⟩
      obtain ⟨p, q, a, hPcard, hqdef, hqp, hq3, h3q, ha_inj, ha_img, hpsum, hPimg, hQmem, hRmem⟩ :=
        OMA.SeqNine.pair_triple_enum A P T h0 hcard hPsub hinv hTA hTcard hTsum
      have hp_ge1 : 1 ≤ p := by have := Finset.Nonempty.card_pos hPne; omega
      have hp_le4 : p ≤ 4 := by have := Finset.card_le_card hPsub; omega
      have ha0 : ∀ i : Fin 9, a i ≠ 0 := by
        intro i hi
        have : a i ∈ A := ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
        rw [hi] at this; exact h0 this
      have hnot' : ¬ OMA.S_arxiv_2205_12017.Sequenceable (Finset.univ.image a) := by rwa [ha_img]
      have hforb := mk_forb p a false ha_inj ha_img hPcard hPimg hpsum (by intro h; cases h)
      have hpair_row : ∀ r, r < p →
          OMA.SeqNine.maskSum a ((1 <<< (2 * r)) ||| (1 <<< (2 * r + 1))) = 0 := by
        intro r hr
        rw [OMA.SeqNine.maskSum_pair a r (by omega)]
        exact hpsum r hr (by omega) (by omega)
      have hT_row : ∀ (x y z : Fin 9), x ≠ y → x ≠ z → y ≠ z →
          a x ∈ T → a y ∈ T → a z ∈ T →
          OMA.SeqNine.maskSum a ((1 <<< x.val) ||| (1 <<< y.val) ||| (1 <<< z.val)) = 0 := by
        intro x y z hxy hxz hyz hx hy hz
        rw [OMA.SeqNine.maskSum_triple a x y z hxy hxz hyz,
            OMA.SeqNine.sum_three_of_mem T hTcard (a x) (a y) (a z) hx hy hz
              (fun h => hxy (ha_inj h)) (fun h => hxz (ha_inj h)) (fun h => hyz (ha_inj h))]
        exact hTsum
      interval_cases p
      · interval_cases q
        · have ht : OMA.SeqNine.maskSum a 28 = 0 := by
            exact hT_row ⟨2,by decide⟩ ⟨3,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide)
              (Finset.mem_sdiff.mp (hRmem 0 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 1 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 2 (by omega) (by omega))).1
          apply OMA.SeqNine.cert2_1_28 a ha_inj ha0 hforb hnot'
          intro r hr
          simp at hr
          rcases hr with rfl|rfl
          · exact ht
          · exact hpair_row 0 (by omega)
        · have ht : OMA.SeqNine.maskSum a 13 = 0 := by
            exact hT_row ⟨0,by decide⟩ ⟨2,by decide⟩ ⟨3,by decide⟩ (by decide) (by decide) (by decide)
              (Finset.mem_inter.mp (hQmem 0 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 0 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 1 (by omega) (by omega))).1
          apply OMA.SeqNine.cert2_1_13 a ha_inj ha0 hforb hnot'
          intro r hr
          simp at hr
          rcases hr with rfl|rfl
          · exact ht
          · exact hpair_row 0 (by omega)
      · interval_cases q
        · have ht : OMA.SeqNine.maskSum a 112 = 0 := by
            exact hT_row ⟨4,by decide⟩ ⟨5,by decide⟩ ⟨6,by decide⟩ (by decide) (by decide) (by decide)
              (Finset.mem_sdiff.mp (hRmem 0 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 1 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 2 (by omega) (by omega))).1
          apply OMA.SeqNine.cert2_2_112 a ha_inj ha0 hforb hnot'
          intro r hr
          simp at hr
          rcases hr with rfl|rfl|rfl
          · exact ht
          · exact hpair_row 1 (by omega)
          · exact hpair_row 0 (by omega)
        · have ht : OMA.SeqNine.maskSum a 49 = 0 := by
            exact hT_row ⟨0,by decide⟩ ⟨4,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide)
              (Finset.mem_inter.mp (hQmem 0 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 0 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 1 (by omega) (by omega))).1
          apply OMA.SeqNine.cert2_2_49 a ha_inj ha0 hforb hnot'
          intro r hr
          simp at hr
          rcases hr with rfl|rfl|rfl
          · exact ht
          · exact hpair_row 1 (by omega)
          · exact hpair_row 0 (by omega)
        · have ht : OMA.SeqNine.maskSum a 21 = 0 := by
            exact hT_row ⟨0,by decide⟩ ⟨2,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide)
              (Finset.mem_inter.mp (hQmem 0 (by omega) (by omega))).1
              (Finset.mem_inter.mp (hQmem 1 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 0 (by omega) (by omega))).1
          apply OMA.SeqNine.cert2_2_21 a ha_inj ha0 hforb hnot'
          intro r hr
          simp at hr
          rcases hr with rfl|rfl|rfl
          · exact ht
          · exact hpair_row 1 (by omega)
          · exact hpair_row 0 (by omega)
      · interval_cases q
        · have ht : OMA.SeqNine.maskSum a 448 = 0 := by
            exact hT_row ⟨6,by decide⟩ ⟨7,by decide⟩ ⟨8,by decide⟩ (by decide) (by decide) (by decide)
              (Finset.mem_sdiff.mp (hRmem 0 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 1 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 2 (by omega) (by omega))).1
          apply OMA.SeqNine.cert2_3_448 a ha_inj ha0 hforb hnot'
          intro r hr
          simp at hr
          rcases hr with rfl|rfl|rfl|rfl
          · exact ht
          · exact hpair_row 2 (by omega)
          · exact hpair_row 1 (by omega)
          · exact hpair_row 0 (by omega)
        · have ht : OMA.SeqNine.maskSum a 193 = 0 := by
            exact hT_row ⟨0,by decide⟩ ⟨6,by decide⟩ ⟨7,by decide⟩ (by decide) (by decide) (by decide)
              (Finset.mem_inter.mp (hQmem 0 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 0 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 1 (by omega) (by omega))).1
          apply OMA.SeqNine.cert2_3_193 a ha_inj ha0 hforb hnot'
          intro r hr
          simp at hr
          rcases hr with rfl|rfl|rfl|rfl
          · exact ht
          · exact hpair_row 2 (by omega)
          · exact hpair_row 1 (by omega)
          · exact hpair_row 0 (by omega)
        · have ht : OMA.SeqNine.maskSum a 69 = 0 := by
            exact hT_row ⟨0,by decide⟩ ⟨2,by decide⟩ ⟨6,by decide⟩ (by decide) (by decide) (by decide)
              (Finset.mem_inter.mp (hQmem 0 (by omega) (by omega))).1
              (Finset.mem_inter.mp (hQmem 1 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 0 (by omega) (by omega))).1
          apply OMA.SeqNine.cert2_3_69 a ha_inj ha0 hforb hnot'
          intro r hr
          simp at hr
          rcases hr with rfl|rfl|rfl|rfl
          · exact ht
          · exact hpair_row 2 (by omega)
          · exact hpair_row 1 (by omega)
          · exact hpair_row 0 (by omega)
        · have ht : OMA.SeqNine.maskSum a 21 = 0 := by
            exact hT_row ⟨0,by decide⟩ ⟨2,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide)
              (Finset.mem_inter.mp (hQmem 0 (by omega) (by omega))).1
              (Finset.mem_inter.mp (hQmem 1 (by omega) (by omega))).1
              (Finset.mem_inter.mp (hQmem 2 (by omega) (by omega))).1
          apply OMA.SeqNine.cert2_3_21 a ha_inj ha0 hforb hnot'
          intro r hr
          simp at hr
          rcases hr with rfl|rfl|rfl|rfl
          · exact ht
          · exact hpair_row 2 (by omega)
          · exact hpair_row 1 (by omega)
          · exact hpair_row 0 (by omega)
      · have hlow : 2 ≤ q := by omega
        interval_cases q
        · have ht : OMA.SeqNine.maskSum a 261 = 0 := by
            exact hT_row ⟨0,by decide⟩ ⟨2,by decide⟩ ⟨8,by decide⟩ (by decide) (by decide) (by decide)
              (Finset.mem_inter.mp (hQmem 0 (by omega) (by omega))).1
              (Finset.mem_inter.mp (hQmem 1 (by omega) (by omega))).1
              (Finset.mem_sdiff.mp (hRmem 0 (by omega) (by omega))).1
          apply OMA.SeqNine.cert2_4_261 a ha_inj ha0 hforb hnot'
          intro r hr
          simp at hr
          rcases hr with rfl|rfl|rfl|rfl|rfl
          · exact ht
          · exact hpair_row 3 (by omega)
          · exact hpair_row 2 (by omega)
          · exact hpair_row 1 (by omega)
          · exact hpair_row 0 (by omega)
        · have ht : OMA.SeqNine.maskSum a 21 = 0 := by
            exact hT_row ⟨0,by decide⟩ ⟨2,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide)
              (Finset.mem_inter.mp (hQmem 0 (by omega) (by omega))).1
              (Finset.mem_inter.mp (hQmem 1 (by omega) (by omega))).1
              (Finset.mem_inter.mp (hQmem 2 (by omega) (by omega))).1
          apply OMA.SeqNine.cert2_4_21 a ha_inj ha0 hforb hnot'
          intro r hr
          simp at hr
          rcases hr with rfl|rfl|rfl|rfl|rfl
          · exact ht
          · exact hpair_row 3 (by omega)
          · exact hpair_row 2 (by omega)
          · exact hpair_row 1 (by omega)
          · exact hpair_row 0 (by omega)
    · -- no 3-element zero-sum subset
      push Not at h3
      obtain ⟨p, f, hf_inj, hf_img, hf_sum⟩ := OMA.SeqNine.inv_pair_partition P hinv
      have hPcard : P.card = 2 * p := by
        rw [← hf_img, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
      have hp_ge1 : 1 ≤ p := by have := Finset.Nonempty.card_pos hPne; omega
      have hp_le4 : p ≤ 4 := by have := Finset.card_le_card hPsub; omega
      obtain ⟨a, ha_inj, ha_img, ha_eq⟩ :=
        OMA.SeqNine.extend_inj A P hPsub hcard hPcard f hf_inj hf_img
      have ha0 : ∀ i : Fin 9, a i ≠ 0 := by
        intro i hi
        have : a i ∈ A := ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
        rw [hi] at this; exact h0 this
      have hnot' : ¬ OMA.S_arxiv_2205_12017.Sequenceable (Finset.univ.image a) := by rwa [ha_img]
      have hPimg : (Finset.univ.filter (fun i : Fin 9 => i.val < 2 * p)).image a = P := by
        apply Finset.eq_of_subset_of_card_le
        · intro g hg
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have heq := ha_eq ⟨i.val, hi⟩
          have hfin : (⟨i.val, by omega⟩ : Fin 9) = i := Fin.ext rfl
          rw [hfin] at heq
          rw [heq]
          exact hf_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
        · rw [Finset.card_image_of_injective _ ha_inj, hPcard]
          have hbij : (Finset.univ.filter (fun i : Fin 9 => i.val < 2 * p)).card = (Finset.univ : Finset (Fin (2 * p))).card := by
            refine Finset.card_bij (fun i hi => ⟨i.val, by simp at hi; exact hi⟩) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro i1 hi1 i2 hi2 h
              have hval : (⟨i1.val, by simp at hi1; exact hi1⟩ : Fin (2 * p)).val = (⟨i2.val, by simp at hi2; exact hi2⟩ : Fin (2 * p)).val := congrArg Fin.val h
              exact Fin.ext hval
            · intro t _; exact ⟨⟨t.val, by omega⟩, by simp [t.isLt], rfl⟩
          rw [hbij, Finset.card_fin]
      have hpsum : ∀ (r : Nat) (_ : r < p) (h1 : 2 * r < 9) (h2 : 2 * r + 1 < 9),
          a ⟨2 * r, h1⟩ + a ⟨2 * r + 1, h2⟩ = 0 := by
        intro r hr h1 h2
        rw [ha_eq ⟨2 * r, by omega⟩, ha_eq ⟨2 * r + 1, by omega⟩]
        exact hf_sum ⟨r, hr⟩
      have hforb_t := mk_forb p a true ha_inj ha_img hPcard hPimg hpsum (fun _ T hTA hTc => h3 T hTA hTc)
      have hpair_row : ∀ r, r < p →
          OMA.SeqNine.maskSum a ((1 <<< (2 * r)) ||| (1 <<< (2 * r + 1))) = 0 := by
        intro r hr
        rw [OMA.SeqNine.maskSum_pair a r (by omega)]
        exact hpsum r hr (by omega) (by omega)
      interval_cases p
      · apply OMA.SeqNine.cert2_1_free a ha_inj ha0 hforb_t hnot'
        intro r hr
        simp at hr
        rcases hr with rfl
        · exact hpair_row 0 (by omega)
      · apply OMA.SeqNine.cert2_2_free a ha_inj ha0 hforb_t hnot'
        intro r hr
        simp at hr
        rcases hr with rfl|rfl
        · exact hpair_row 1 (by omega)
        · exact hpair_row 0 (by omega)
      · apply OMA.SeqNine.cert2_3_free a ha_inj ha0 hforb_t hnot'
        intro r hr
        simp at hr
        rcases hr with rfl|rfl|rfl
        · exact hpair_row 2 (by omega)
        · exact hpair_row 1 (by omega)
        · exact hpair_row 0 (by omega)
      · apply OMA.SeqNine.cert2_4_free a ha_inj ha0 hforb_t hnot'
        intro r hr
        simp at hr
        rcases hr with rfl|rfl|rfl|rfl
        · exact hpair_row 3 (by omega)
        · exact hpair_row 2 (by omega)
        · exact hpair_row 1 (by omega)
        · exact hpair_row 0 (by omega)
  · -- m >= 3
    by_cases hm3 : m = 3
    · -- Split on whether there exists another 3-element zero-sum subset T ≠ B
      by_cases hother : ∃ T : Finset G, T ⊆ A ∧ T ≠ B ∧ T.card = 3 ∧ ∑ x ∈ T, x = 0
      · rcases hother with ⟨T, hTA, hTB, hTcard, hTsum⟩
        have hBcard3 : B.card = 3 := by omega
        -- |T ∩ B| <= 1 (if >= 2, since |T|=|B|=3 and sums are 0, T = B!)
        have hinter_le1 : (T ∩ B).card ≤ 1 := by
          by_contra hgt
          have hge2 : 2 ≤ (T ∩ B).card := by omega
          have hlt3 : (T ∩ B).card < 3 := by
            by_contra hge3
            have heqB : T ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            have hBT : B ⊆ T := heqB ▸ Finset.inter_subset_left
            exact hTB (Finset.eq_of_subset_of_card_le hBT (by omega)).symm
          have h2 : (T ∩ B).card = 2 := by omega
          obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp h2
          have hxyB : ({x, y} : Finset G) ⊆ B := hxy_eq ▸ Finset.inter_subset_right
          have hxyT : ({x, y} : Finset G) ⊆ T := hxy_eq ▸ Finset.inter_subset_left
          have hBc1 : (B \ {x, y}).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hxyB, hBcard3, Finset.card_pair hxy]
          have hTc1 : (T \ {x, y}).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hxyT, hTcard, Finset.card_pair hxy]
          obtain ⟨z1, hz1⟩ := Finset.card_eq_one.mp hBc1
          obtain ⟨z2, hz2⟩ := Finset.card_eq_one.mp hTc1
          have hs1 : x + y + z1 = 0 := by
            have := hBsum
            rw [← Finset.union_sdiff_of_subset hxyB, Finset.sum_union Finset.disjoint_sdiff,
                Finset.sum_pair hxy, hz1, Finset.sum_singleton] at this
            exact this
          have hs2 : x + y + z2 = 0 := by
            have := hTsum
            rw [← Finset.union_sdiff_of_subset hxyT, Finset.sum_union Finset.disjoint_sdiff,
                Finset.sum_pair hxy, hz2, Finset.sum_singleton] at this
            exact this
          have hz12 : z1 = z2 := add_left_cancel (hs1.trans hs2.symm)
          apply hTB
          rw [← Finset.union_sdiff_of_subset hxyT, ← Finset.union_sdiff_of_subset hxyB, hz1, hz2, hz12]
        by_cases h0int : (T ∩ B).card = 0
        · -- Disjoint: B = {a0, a1, a2}, T = {a3, a4, a5}
          have hdisj : Disjoint B T := Finset.disjoint_iff_inter_eq_empty.mpr
            (Finset.inter_comm T B ▸ Finset.card_eq_zero.mp h0int)
          let eB : B ≃ Fin 3 := B.equivFinOfCardEq hBcard3
          let eT : T ≃ Fin 3 := T.equivFinOfCardEq hTcard
          let f : Fin 6 → G := fun i =>
            if h : i.val < 3 then (eB.symm ⟨i.val, h⟩).val
            else (eT.symm ⟨i.val - 3, by omega⟩).val
          have hf_inj : Function.Injective f := by
            intro i j hij
            by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
            · simp only [f, hi, hj, ↓reduceDIte] at hij
              have hval : (⟨i.val, hi⟩ : Fin 3).val = (⟨j.val, hj⟩ : Fin 3).val := congrArg Fin.val (eB.symm.injective (Subtype.ext hij))
              exact Fin.ext hval
            · simp only [f, hi, hj, ↓reduceDIte] at hij
              exact absurd (hij ▸ (eB.symm _).property) (Finset.disjoint_right.mp hdisj (eT.symm _).property)
            · simp only [f, hi, hj, ↓reduceDIte] at hij
              exact absurd (hij.symm ▸ (eB.symm _).property) (Finset.disjoint_right.mp hdisj (eT.symm _).property)
            · simp only [f, hi, hj, ↓reduceDIte] at hij
              have hval : i.val - 3 = j.val - 3 := congrArg Fin.val (eT.symm.injective (Subtype.ext hij))
              exact Fin.ext (by omega)
          have hBT_card : (B ∪ T).card = 6 := by
            rw [Finset.card_union_of_disjoint hdisj, hBcard3, hTcard]
          have hf_img : Finset.univ.image f = B ∪ T := by
            apply Finset.eq_of_subset_of_card_le
            · intro g hg; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
              by_cases hi : i.val < 3
              · simp only [f, hi, ↓reduceDIte]; exact Finset.mem_union_left _ (eB.symm _).property
              · simp only [f, hi, ↓reduceDIte]; exact Finset.mem_union_right _ (eT.symm _).property
            · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin, hBT_card]
          obtain ⟨a, ha_inj, ha_img, ha_eq⟩ :=
            OMA.SeqNine.extend_inj A (B ∪ T) (Finset.union_subset hBA hTA) hcard hBT_card f hf_inj hf_img
          have ha0 : ∀ i : Fin 9, a i ≠ 0 := by
            intro i hi; exact h0 (hi ▸ ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
          have hnot' : ¬ OMA.S_arxiv_2205_12017.Sequenceable (Finset.univ.image a) := by rwa [ha_img]
          have hforb : ∀ mask, OMA.SeqNine.isForbMask 9 3 0 false mask = true →
              OMA.SeqNine.maskSum a mask ≠ 0 := by
            intro mask hm
            simp only [OMA.SeqNine.isForbMask, show (3 == 2) = false from rfl,
              Bool.false_and, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at hm
            let S := Finset.univ.filter (fun i : Fin 9 => mask.testBit i.val = true)
            have hScard : S.card = OMA.SeqNine.popcnt 9 mask :=
              (OMA.SeqNine.popcnt_eq_card mask).symm
            rw [OMA.SeqNine.maskSum_eq_sum_image a ha_inj]
            refine hmin (S.image a) ?_ ?_ ?_
            · intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
              exact ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
            · exact Finset.card_pos.mp (by rw [Finset.card_image_of_injective _ ha_inj]; omega)
            · rw [Finset.card_image_of_injective _ ha_inj]; omega
          have hB7 : OMA.SeqNine.maskSum a 7 = 0 := by
            change OMA.SeqNine.maskSum a ((1 <<< 0) ||| (1 <<< 1) ||| (1 <<< 2)) = 0
            rw [OMA.SeqNine.maskSum_triple a ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
            rw [OMA.SeqNine.sum_three_of_mem B hBcard3 _ _ _
              (by rw [ha_eq ⟨0, by omega⟩]; simp [f])
              (by rw [ha_eq ⟨1, by omega⟩]; simp [f])
              (by rw [ha_eq ⟨2, by omega⟩]; simp [f])
              (fun h => by have := congrArg Fin.val (ha_inj h); dsimp at this; omega)
              (fun h => by have := congrArg Fin.val (ha_inj h); dsimp at this; omega)
              (fun h => by have := congrArg Fin.val (ha_inj h); dsimp at this; omega)]
            exact hBsum
          have hT56 : OMA.SeqNine.maskSum a 56 = 0 := by
            change OMA.SeqNine.maskSum a ((1 <<< 3) ||| (1 <<< 4) ||| (1 <<< 5)) = 0
            rw [OMA.SeqNine.maskSum_triple a ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨5, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
            rw [OMA.SeqNine.sum_three_of_mem T hTcard _ _ _
              (by rw [ha_eq ⟨3, by omega⟩]; simp [f])
              (by rw [ha_eq ⟨4, by omega⟩]; simp [f])
              (by rw [ha_eq ⟨5, by omega⟩]; simp [f])
              (fun h => by have := congrArg Fin.val (ha_inj h); dsimp at this; omega)
              (fun h => by have := congrArg Fin.val (ha_inj h); dsimp at this; omega)
              (fun h => by have := congrArg Fin.val (ha_inj h); dsimp at this; omega)]
            exact hTsum
          exact OMA.SeqNine.cert3_0_56 a ha_inj ha0 hforb hnot'
            (by intro r hr; simp at hr; rcases hr with rfl | rfl; exact hT56; exact hB7)
        · -- Overlap 1: T ∩ B = {u}, B = {u, b1, b2}, T = {u, t1, t2} -> a0=u, a1=b1, a2=b2, a3=t1, a4=t2
          have h1int : (T ∩ B).card = 1 := by omega
          obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1int
          have huT : u ∈ T := (Finset.mem_inter.mp (hu_eq ▸ Finset.mem_singleton_self u)).1
          have huB : u ∈ B := (Finset.mem_inter.mp (hu_eq ▸ Finset.mem_singleton_self u)).2
          have hB'c : (B.erase u).card = 2 := by rw [Finset.card_erase_of_mem huB, hBcard3]
          have hT'c : (T.erase u).card = 2 := by rw [Finset.card_erase_of_mem huT, hTcard]
          obtain ⟨b1, b2, hb12, hB'⟩ := Finset.card_eq_two.mp hB'c
          obtain ⟨t1, t2, ht12, hT'⟩ := Finset.card_eq_two.mp hT'c
          have hb1B : b1 ∈ B := (Finset.mem_erase.mp (hB' ▸ Finset.mem_insert_self b1 {b2})).2
          have hb2B : b2 ∈ B := (Finset.mem_erase.mp (hB' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b2))).2
          have ht1T : t1 ∈ T := (Finset.mem_erase.mp (hT' ▸ Finset.mem_insert_self t1 {t2})).2
          have ht2T : t2 ∈ T := (Finset.mem_erase.mp (hT' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t2))).2
          have hub1 : u ≠ b1 := (Finset.mem_erase.mp (hB' ▸ Finset.mem_insert_self b1 {b2})).1.symm
          have hub2 : u ≠ b2 := (Finset.mem_erase.mp (hB' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b2))).1.symm
          have hut1 : u ≠ t1 := (Finset.mem_erase.mp (hT' ▸ Finset.mem_insert_self t1 {t2})).1.symm
          have hut2 : u ≠ t2 := (Finset.mem_erase.mp (hT' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t2))).1.symm
          have hdisj_bt : ∀ x ∈ B.erase u, x ∉ T.erase u := by
            intro x hxB hxT
            have hxint : x ∈ T ∩ B := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hxT).2, (Finset.mem_erase.mp hxB).2⟩
            rw [hu_eq, Finset.mem_singleton] at hxint
            exact (Finset.mem_erase.mp hxB).1 hxint
          have hb1t1 : b1 ≠ t1 := fun h => hdisj_bt b1 (hB' ▸ by simp) (h ▸ hT' ▸ by simp)
          have hb1t2 : b1 ≠ t2 := fun h => hdisj_bt b1 (hB' ▸ by simp) (h ▸ hT' ▸ by simp)
          have hb2t1 : b2 ≠ t1 := fun h => hdisj_bt b2 (hB' ▸ by simp) (h ▸ hT' ▸ by simp)
          have hb2t2 : b2 ≠ t2 := fun h => hdisj_bt b2 (hB' ▸ by simp) (h ▸ hT' ▸ by simp)
          let f : Fin 5 → G := fun i =>
            match i.val with | 0 => u | 1 => b1 | 2 => b2 | 3 => t1 | _ => t2
          have hf_inj : Function.Injective f := by
            intro i j hij
            have hi5 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
            have hj5 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by omega
            rcases hi5 with hi | hi | hi | hi | hi <;> rcases hj5 with hj | hj | hj | hj | hj
            all_goals simp only [f, hi, hj] at hij
            all_goals first
              | exact Fin.ext (by omega)
              | exact absurd hij hub1 | exact absurd hij hub2 | exact absurd hij hut1
              | exact absurd hij hut2 | exact absurd hij.symm hub1 | exact absurd hij.symm hub2
              | exact absurd hij.symm hut1 | exact absurd hij.symm hut2
              | exact absurd hij hb12 | exact absurd hij.symm hb12
              | exact absurd hij ht12 | exact absurd hij.symm ht12
              | exact absurd hij hb1t1 | exact absurd hij.symm hb1t1
              | exact absurd hij hb1t2 | exact absurd hij.symm hb1t2
              | exact absurd hij hb2t1 | exact absurd hij.symm hb2t1
              | exact absurd hij hb2t2 | exact absurd hij.symm hb2t2
          let S5 : Finset G := Finset.univ.image f
          have hS5sub : S5 ⊆ A := by
            intro g hg; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
            have hi5 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
            rcases hi5 with hi | hi | hi | hi | hi <;> simp only [f, hi]
            · exact hBA huB
            · exact hBA hb1B
            · exact hBA hb2B
            · exact hTA ht1T
            · exact hTA ht2T
          have hS5card : S5.card = 5 := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
          obtain ⟨a, ha_inj, ha_img, ha_eq⟩ :=
            OMA.SeqNine.extend_inj A S5 hS5sub hcard hS5card f hf_inj rfl
          have ha0 : ∀ i : Fin 9, a i ≠ 0 := by
            intro i hi; exact h0 (hi ▸ ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
          have hnot' : ¬ OMA.S_arxiv_2205_12017.Sequenceable (Finset.univ.image a) := by rwa [ha_img]
          have hforb : ∀ mask, OMA.SeqNine.isForbMask 9 3 0 false mask = true →
              OMA.SeqNine.maskSum a mask ≠ 0 := by
            intro mask hm
            simp only [OMA.SeqNine.isForbMask, show (3 == 2) = false from rfl,
              Bool.false_and, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at hm
            let S := Finset.univ.filter (fun i : Fin 9 => mask.testBit i.val = true)
            have hScard : S.card = OMA.SeqNine.popcnt 9 mask :=
              (OMA.SeqNine.popcnt_eq_card mask).symm
            rw [OMA.SeqNine.maskSum_eq_sum_image a ha_inj]
            refine hmin (S.image a) ?_ ?_ ?_
            · intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
              exact ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
            · exact Finset.card_pos.mp (by rw [Finset.card_image_of_injective _ ha_inj]; omega)
            · rw [Finset.card_image_of_injective _ ha_inj]; omega
          have hB7 : OMA.SeqNine.maskSum a 7 = 0 := by
            change OMA.SeqNine.maskSum a ((1 <<< 0) ||| (1 <<< 1) ||| (1 <<< 2)) = 0
            rw [OMA.SeqNine.maskSum_triple a ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
            rw [ha_eq ⟨0, by omega⟩, ha_eq ⟨1, by omega⟩, ha_eq ⟨2, by omega⟩]
            simp only [f]
            rw [OMA.SeqNine.sum_three_of_mem B hBcard3 u b1 b2 huB hb1B hb2B hub1 hub2 hb12]
            exact hBsum
          have hT25 : OMA.SeqNine.maskSum a 25 = 0 := by
            change OMA.SeqNine.maskSum a ((1 <<< 0) ||| (1 <<< 3) ||| (1 <<< 4)) = 0
            rw [OMA.SeqNine.maskSum_triple a ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
            rw [ha_eq ⟨0, by omega⟩, ha_eq ⟨3, by omega⟩, ha_eq ⟨4, by omega⟩]
            simp only [f]
            rw [OMA.SeqNine.sum_three_of_mem T hTcard u t1 t2 huT ht1T ht2T hut1 hut2 ht12]
            exact hTsum
          exact OMA.SeqNine.cert3_0_25 a ha_inj ha0 hforb hnot'
            (by intro r hr; simp at hr; rcases hr with rfl | rfl; exact hT25; exact hB7)
      · -- No other 3-element zero-sum subset!
        push Not at hother
        have hBcard3 : B.card = 3 := by omega
        let eB : B ≃ Fin 3 := B.equivFinOfCardEq hBcard3
        let f : Fin 3 → G := fun i => (eB.symm i).val
        have hf_inj : Function.Injective f := fun i j h => eB.symm.injective (Subtype.ext h)
        have hf_img : Finset.univ.image f = B := by
          ext g; simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
          exact ⟨by rintro ⟨i, rfl⟩; exact (eB.symm i).property, fun hg => ⟨eB ⟨g, hg⟩, by simp⟩⟩
        obtain ⟨a, ha_inj, ha_img, ha_eq⟩ :=
          OMA.SeqNine.extend_inj A B hBA hcard hBcard3 f hf_inj hf_img
        have ha0 : ∀ i : Fin 9, a i ≠ 0 := by
          intro i hi; exact h0 (hi ▸ ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
        have hnot' : ¬ OMA.S_arxiv_2205_12017.Sequenceable (Finset.univ.image a) := by rwa [ha_img]
        have hrow : OMA.SeqNine.maskSum a 7 = 0 := by
          have h1 := OMA.SeqNine.maskSum_prefix a (m := 3) (by omega)
          have h7 : (1 <<< 3) - 1 = 7 := rfl
          rw [h7] at h1
          rw [h1]
          have h2 : ∑ i : Fin 3, a ⟨i.val, by omega⟩ = ∑ i : Fin 3, f i :=
            Finset.sum_congr rfl fun i _ => ha_eq i
          rw [h2]
          have hsi : ∑ x ∈ Finset.univ.image f, x = ∑ i : Fin 3, f i :=
            Finset.sum_image (fun x _ y _ h => hf_inj h)
          rw [← hsi, hf_img]
          exact hBsum
        have hforb : ∀ mask, OMA.SeqNine.isForbMask 9 3 0 true mask = true →
            OMA.SeqNine.maskSum a mask ≠ 0 := by
          intro mask hm
          simp only [OMA.SeqNine.isForbMask, show (3 == 2) = false from rfl,
            Bool.false_and, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            beq_iff_eq, Bool.not_eq_true', Bool.true_and] at hm
          let S := Finset.univ.filter (fun i : Fin 9 => mask.testBit i.val = true)
          have hScard : S.card = OMA.SeqNine.popcnt 9 mask :=
            (OMA.SeqNine.popcnt_eq_card mask).symm
          rw [OMA.SeqNine.maskSum_eq_sum_image a ha_inj]
          rcases hm with ⟨h1, h2⟩ | ⟨hpc3, hnot012⟩
          · refine hmin (S.image a) ?_ ?_ ?_
            · intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
              exact ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
            · exact Finset.card_pos.mp (by rw [Finset.card_image_of_injective _ ha_inj]; omega)
            · rw [Finset.card_image_of_injective _ ha_inj]; omega
          · refine hother (S.image a) ?_ ?_ (by rw [Finset.card_image_of_injective _ ha_inj]; omega)
            · intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
              exact ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
            · intro heqB
              have hbit : ∀ j : Fin 3, mask.testBit j.val = true := by
                intro j
                have hjB : a ⟨j.val, by omega⟩ ∈ B := by
                  rw [ha_eq j]; exact hf_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
                rw [← heqB] at hjB
                obtain ⟨i, hi, hia⟩ := Finset.mem_image.mp hjB
                have : i = ⟨j.val, by omega⟩ := ha_inj hia
                subst this
                simpa [S] using hi
              have hb0 := hbit ⟨0, by omega⟩
              have hb1 := hbit ⟨1, by omega⟩
              have hb2 := hbit ⟨2, by omega⟩
              simp [hb0, hb1, hb2] at *
        exact OMA.SeqNine.cert3_0_free a ha_inj ha0 hforb hnot'
          (by intro r hr; simp at hr; subst hr; exact hrow)
    · -- m >= 4
      let eB : B ≃ Fin m := B.equivFinOfCardEq hBcard
      let f : Fin m → G := fun i => (eB.symm i).val
      have hf_inj : Function.Injective f := fun i j h => eB.symm.injective (Subtype.ext h)
      have hf_img : Finset.univ.image f = B := by
        ext g; simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
        exact ⟨by rintro ⟨i, rfl⟩; exact (eB.symm i).property, fun hg => ⟨eB ⟨g, hg⟩, by simp⟩⟩
      obtain ⟨a, ha_inj, ha_img, ha_eq⟩ :=
        OMA.SeqNine.extend_inj A B hBA hcard hBcard f hf_inj hf_img
      have ha0 : ∀ i : Fin 9, a i ≠ 0 := by
        intro i hi; exact h0 (hi ▸ ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hnot' : ¬ OMA.S_arxiv_2205_12017.Sequenceable (Finset.univ.image a) := by rwa [ha_img]
      have hrow : OMA.SeqNine.maskSum a ((1 <<< m) - 1) = 0 := by
        rw [OMA.SeqNine.maskSum_prefix a hm_le9]
        have h1 : ∑ i : Fin m, a ⟨i.val, by omega⟩ = ∑ i : Fin m, f i :=
          Finset.sum_congr rfl fun i _ => ha_eq i
        rw [h1]
        have hsi : ∑ x ∈ Finset.univ.image f, x = ∑ i : Fin m, f i :=
          Finset.sum_image (fun x _ y _ h => hf_inj h)
        rw [← hsi, hf_img]
        exact hBsum
      have hforb : ∀ mask, OMA.SeqNine.isForbMask 9 m 0 false mask = true →
          OMA.SeqNine.maskSum a mask ≠ 0 := by
        intro mask hm
        have hne2 : (m == 2) = false := beq_false_of_ne hm2
        simp only [OMA.SeqNine.isForbMask, hne2, Bool.false_and, Bool.or_false,
          Bool.and_eq_true, decide_eq_true_eq] at hm
        let S := Finset.univ.filter (fun i : Fin 9 => mask.testBit i.val = true)
        have hScard : S.card = OMA.SeqNine.popcnt 9 mask :=
          (OMA.SeqNine.popcnt_eq_card mask).symm
        rw [OMA.SeqNine.maskSum_eq_sum_image a ha_inj]
        refine hmin (S.image a) ?_ ?_ ?_
        · intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact ha_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
        · exact Finset.card_pos.mp (by rw [Finset.card_image_of_injective _ ha_inj]; omega)
        · rw [Finset.card_image_of_injective _ ha_inj]; omega
      have hm_ge4 : 4 ≤ m := by omega
      clear eB f hf_inj hf_img ha_eq hBcard hBsum hBne hBA hmin
      interval_cases m
      · exact OMA.SeqNine.cert4_0_0 a ha_inj ha0 hforb hnot' (by simpa using hrow)
      · exact OMA.SeqNine.cert5_0_0 a ha_inj ha0 hforb hnot' (by simpa using hrow)
      · exact OMA.SeqNine.cert6_0_0 a ha_inj ha0 hforb hnot' (by simpa using hrow)
      · exact OMA.SeqNine.cert7_0_0 a ha_inj ha0 hforb hnot' (by simpa using hrow)
      · exact OMA.SeqNine.cert8_0_0 a ha_inj ha0 hforb hnot' (by simpa using hrow)
      · exact OMA.SeqNine.cert9_0_0 a ha_inj ha0 hforb hnot' (by simpa using hrow)
