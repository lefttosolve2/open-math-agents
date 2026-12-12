import OMAReductions.R_oeis_a002106_R1

-- Credit: @dywsy21

/-!
# Counting transitive permutation groups

Fix p = 3, 2, 3, 5 in degrees 6, 8, 9, 10 respectively. Every
transitive group G in question contains a fixed-point-free element of
order p. Call these elements special. They form a single conjugacy
class in the full symmetric group.

Starting with one such element, build a subgroup R of G generated
by special elements. To adjoin another, it suffices to consider
double cosets for the normalizers of R and of the initial cyclic
subgroup. Each extension either contains a conjugate of a subgroup
already treated or proves that G contains the alternating group.
When no special element lies outside R, it follows that R is normal
in G. Finish by considering the cosets of R in its normalizer.

For the reverse bound, stabilizer chains and conjugacy invariants
certify that all the groups listed are needed. The two groups
containing the alternating group are counted separately. The
quotient and cardinality arguments follow the conventions of
the sibling proof of H1 by @longvvy.

All finite searches below are certified by reduction in the kernel.
A permutation is written in decimal, with the image of point 0 in the units
place. Composition has the same order as multiplication of permutations.
-/

open OMA.S_oeis_a002106
open Equiv

namespace SmallPerm

abbrev P (n : ℕ) := Perm (Fin n)
abbrev Gr (n : ℕ) := Subgroup (P n)

variable {n : ℕ}

def digit (a i : ℕ) : ℕ := a / 10^i % 10

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => total f m + f m

def pack (n : ℕ) (f : ℕ → ℕ) := total (fun i => 10^i * f i) n

def unit (n : ℕ) := pack n id

def comp (n a b : ℕ) := pack n fun i => digit a (digit b i)

def rev (n a : ℕ) := total (fun i => 10 ^ digit a i * i) n

def cnj (n a b : ℕ) := comp n (comp n a b) (rev n a)

def ok (n a : ℕ) : Bool :=
  a == pack n (digit a) && (List.range n).all fun i =>
    digit a i < n && digit (rev n a) (digit a i) == i

def enc (x : P n) : ℕ := pack n fun i => if h : i < n then (x ⟨i,h⟩).val else 0

lemma total_fin (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Finset.sum_range_succ]

lemma enc_fin (x : P n) : enc x = ∑ i : Fin n, 10^i.val * (x i).val := by
  unfold enc pack
  rw [total_fin]
  exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]

lemma pack_lt {f : ℕ → ℕ} (h : ∀ i < n, f i < 10) : pack n f < 10^n := by
  induction n with
  | zero => simp [pack, total]
  | succ n ih =>
    change pack n f + 10^n * f n < _
    calc
      _ < 10^n + 10^n * f n := Nat.add_lt_add_right (ih fun i hi => h i (by omega)) _
      _ = 10^n * (f n + 1) := by ring
      _ ≤ 10^n * 10 := Nat.mul_le_mul_left _ (h n (by omega))
      _ = _ := (pow_succ _ _).symm

lemma digit_pack {f : ℕ → ℕ} {i : ℕ} (h : ∀ j < n, f j < 10) (hi : i < n) :
    digit (pack n f) i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change digit (pack n f + 10^n * f n) i = _
    have h' : ∀ j < n, f j < 10 := fun j hj => h j (by omega)
    by_cases he : i = n
    · subst i
      rw [digit, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (pack_lt h'),
        zero_add, Nat.mod_eq_of_lt (h n (by omega))]
    · have hh := ih h' (by omega)
      rw [digit, ← Nat.mod_mul_right_div_self, ← pow_succ]
      have hd := Nat.pow_dvd_pow 10 (show i + 1 ≤ n by omega)
      have hm : (pack n f + 10 ^ n * f n) % 10 ^ (i+1) = pack n f % 10 ^ (i+1) := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd _), add_zero, Nat.mod_mod]
      rw [hm, pow_succ, Nat.mod_mul_right_div_self]
      exact hh

lemma enc_one : enc (1 : P n) = unit n := by
  rw [enc_fin, unit, pack, total_fin]
  rfl

lemma enc_eq {a : ℕ} (x : P n) (ha : a = pack n (digit a))
    (hx : ∀ i : Fin n, digit a i = (x i).val) : enc x = a := by
  rw [enc_fin]
  refine Eq.trans ?_ ha.symm
  rw [pack, total_fin]
  exact Finset.sum_congr rfl fun i _ => by rw [hx]

lemma valid {a : ℕ} (h : ok n a) : ∃ x : P n, enc x = a := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  let f : Fin n → Fin n := fun i => ⟨digit a i, (h.2 i i.isLt).1⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    rw [← (h.2 i i.isLt).2, ← (h.2 j j.isLt).2]
    exact congrArg (digit (rev n a)) (congrArg Fin.val hij)
  let x := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf,rfl⟩)
  exact ⟨x, enc_eq x h.1 (fun _ => rfl)⟩

noncomputable def perm (n a : ℕ) : P n := by
  classical
  exact if h : ∃ x : P n, enc x = a then h.choose else 1

lemma encode_perm {a : ℕ} (h : ok n a) : enc (perm n a) = a := by
  classical
  unfold perm
  rw [dif_pos (valid h)]
  exact (valid h).choose_spec

lemma digit_enc [hn : Fact (n ≤ 10)] (x : P n) (i : Fin n) : digit (enc x) i = (x i).val := by
  have hh := hn.out
  unfold enc
  rw [digit_pack _ i.isLt, dif_pos i.isLt]
  intro j hj
  rw [dif_pos hj]
  exact lt_of_lt_of_le (x _).isLt hh

lemma enc_inj [Fact (n ≤ 10)] : Function.Injective (enc (n := n)) := by
  intro x y h
  apply Perm.ext
  intro i
  apply Fin.ext
  rw [← digit_enc x i, ← digit_enc y i, h]

lemma comp_enc [Fact (n ≤ 10)] (x y : P n) : comp n (enc x) (enc y) = enc (x*y) := by
  rw [enc_fin (x*y), comp, pack, total_fin]
  exact Finset.sum_congr rfl fun i _ => by rw [digit_enc, digit_enc]; rfl

lemma rev_enc [Fact (n ≤ 10)] (x : P n) : rev n (enc x) = enc x⁻¹ := by
  rw [rev, total_fin, enc_fin x⁻¹, ← Equiv.sum_comp x (fun i => 10^i.val * (x⁻¹ i).val)]
  exact Finset.sum_congr rfl fun i _ => by simp [digit_enc]

lemma cnj_enc [Fact (n ≤ 10)] (x y : P n) : cnj n (enc x) (enc y) = enc (MulAut.conj x y) := by
  rw [cnj, comp_enc, rev_enc, comp_enc]
  rfl

lemma perm_enc [Fact (n ≤ 10)] (x : P n) : perm n (enc x) = x := by
  classical
  unfold perm
  have h : ∃ y : P n, enc y = enc x := ⟨x,rfl⟩
  rw [dif_pos h]
  exact enc_inj h.choose_spec

/-! ## Products and generated subgroups -/

abbrev L := List ℕ

def gen (n : ℕ) (l : L) : Gr n := Subgroup.closure {x | enc x ∈ l}

def In (H : Gr n) (a : ℕ) : Prop := ∃ x ∈ H, enc x = a

def Has (H : Gr n) (l : L) : Prop := ∀ a ∈ l, In H a

lemma in_enc [Fact (n ≤ 10)] {H : Gr n} {x : P n} : In H (enc x) ↔ x ∈ H := by
  constructor
  · rintro ⟨y,hy,h⟩
    rwa [← enc_inj h]
  · exact fun h => ⟨x,h,rfl⟩

lemma in_unit (H : Gr n) : In H (unit n) := ⟨1,H.one_mem,enc_one⟩

lemma In.mul [Fact (n ≤ 10)] {H : Gr n} {a b : ℕ} (ha : In H a) (hb : In H b) : In H (comp n a b) := by
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  exact ⟨x*y,H.mul_mem hx hy,(comp_enc x y).symm⟩

lemma In.inv [Fact (n ≤ 10)] {H : Gr n} {a : ℕ} (ha : In H a) : In H (rev n a) := by
  obtain ⟨x,hx,rfl⟩ := ha
  exact ⟨x⁻¹,H.inv_mem hx,(rev_enc x).symm⟩

lemma In.of_le {H K : Gr n} {a : ℕ} (ha : In H a) (h : H ≤ K) : In K a := by
  obtain ⟨x,hx,h⟩ := ha
  exact ⟨x,‹H ≤ K› hx,h⟩

lemma In.enc_perm [Fact (n ≤ 10)] {H : Gr n} {a : ℕ} (ha : In H a) : enc (perm n a) = a := by
  obtain ⟨x,_,rfl⟩ := ha
  rw [perm_enc]

lemma In.mem [Fact (n ≤ 10)] {H : Gr n} {a : ℕ} (ha : In H a) : perm n a ∈ H := by
  obtain ⟨x,hx,rfl⟩ := ha
  rwa [perm_enc]

lemma Has.le [Fact (n ≤ 10)] {H : Gr n} {l : L} (hl : Has H l) : gen n l ≤ H := by
  refine (Subgroup.closure_le H).2 (fun x hx => ?_)
  exact in_enc.mp (hl _ hx)

lemma has_gen_of_has {H : Gr n} {l : L} (h : Has H l) : Has (gen n l) l := by
  intro a ha
  obtain ⟨x,_,rfl⟩ := h a ha
  exact ⟨x,Subgroup.subset_closure ha,rfl⟩

lemma gen_mem {l : L} {x : P n} (h : enc x ∈ l) : x ∈ gen n l :=
  Subgroup.subset_closure h

lemma has_gen {l : L} (h : l.all (ok n)) : Has (gen n l) l := by
  intro a ha
  obtain ⟨x,rfl⟩ := valid (List.all_eq_true.mp h a ha)
  exact ⟨x,gen_mem ha,rfl⟩

lemma gen_induction {l : L} {M : P n → Prop} (one : M 1)
    (step : ∀ x : P n, enc x ∈ l → ∀ y, M y → M (x*y)) {g : P n}
    (hg : g ∈ gen n l) : M g := by
  change g ∈ (Subgroup.closure {x : P n | enc x ∈ l}).toSubmonoid at hg
  rw [Subgroup.closure_toSubmonoid_of_finite] at hg
  induction hg using Submonoid.closure_induction_left with
  | one => exact one
  | mul_left x hx y _ ih => exact step x hx y ih

-- Digits in a word select generators, starting at 0. The leading 1 is
-- a terminator. The length limit only bounds what the checker accepts.
def run (n : ℕ) (l : L) : ℕ → ℕ → ℕ
  | 0, _ => unit n
  | k+1, w => if w ≤ 1 then unit n else
      comp n (l[w%10]?.getD (unit n)) (run n l k (w/10))

def word (n : ℕ) (l : L) := run n l 80

lemma In.getD {H : Gr n} {l : L} (hl : Has H l) (i : ℕ) :
    In H (l[i]?.getD (unit n)) := by
  cases h : l[i]? with
  | none => exact in_unit H
  | some a => exact hl a (List.mem_of_getElem? h)

lemma run_mem [Fact (n ≤ 10)] {H : Gr n} {l : L} (hl : Has H l) (k w : ℕ) :
    In H (run n l k w) := by
  induction k generalizing w with
  | zero => exact in_unit H
  | succ k ih =>
    rw [run]
    split
    · exact in_unit H
    exact (In.getD hl _).mul (ih _)

lemma words_mem [Fact (n ≤ 10)] {H : Gr n} {l : L} (hl : Has H l) (ws : L) :
    Has H (ws.map (word n l)) := by
  intro a ha
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
  exact run_mem hl 80 w

/-! ## Stabilizer chains

Each row supplies a base point, coset representatives and generators of
the next group. We check words for the latter two lists and sift every
Schreier generator. Thus every element has a unique normal form.
-/

structure Row where
  b : ℕ
  ts : L
  next : L
  ws : L

abbrev Chain := List Row

def pick (r : Row) (a : ℕ) := r.ts.find? fun t => digit t r.b == digit a r.b

def sift (n : ℕ) : Chain → ℕ → Bool
  | [], a => a == unit n
  | r::rs, a =>
    match pick r a with
    | some t => sift n rs (comp n (rev n t) a)
    | none => false

def verify (n : ℕ) : L → Chain → Bool
  | l, [] => l.isEmpty
  | l, r::rs =>
    decide (r.b < n) &&
    decide (r.ts.Nodup) &&
    (r.ts.contains (unit n)) &&
    r.ts.all (fun t => pick r t == some t) &&
    (r.ts ++ r.next == r.ws.map (word n l)) &&
    r.next.all (fun g => digit g r.b == r.b) &&
    l.all (fun g => r.ts.all fun t => sift n (r::rs) (comp n g t)) &&
    verify n r.next rs

def size : Chain → ℕ
  | [] => 1
  | r::rs => r.ts.length * size rs

def sumChain (n : ℕ) : Chain → (ℕ → ℕ) → ℕ
  | [], f => f (unit n)
  | r::rs, f => (r.ts.map fun t => sumChain n rs fun y => f (comp n t y)).sum

open scoped Classical

def ChainSpec (H : Gr n) (c : Chain) : Prop :=
  (∀ x : P n, sift n c (enc x) ↔ x ∈ H) ∧
  (∀ f : ℕ → ℕ, sumChain n c f = ∑ x : H, f (enc x.val))

lemma over_one (c : Chain) (n : ℕ) : sumChain n c (fun _ => 1) = size c := by
  induction c with
  | nil => rfl
  | cons r rs ih => simp [sumChain, ih, size, List.map_const']

lemma ChainSpec.card {H : Gr n} {c : Chain} (h : ChainSpec H c) : Nat.card H = size c := by
  rw [← over_one c n, h.2, Nat.card_eq_fintype_card]
  simp

lemma row_mem [Fact (n ≤ 10)] {H : Gr n} {l : L} {r : Row} (hl : Has H l)
    (hw : r.ts ++ r.next = r.ws.map (word n l)) :
    Has H r.ts ∧ Has H r.next := by
  have h : Has H (r.ts ++ r.next) := hw.symm ▸ words_mem hl r.ws
  exact ⟨fun a ha => h _ (List.mem_append_left _ ha), fun a ha => h _ (List.mem_append_right _ ha)⟩

lemma row_fixes [Fact (n ≤ 10)] {r : Row} (hb : r.b < n)
    (hf : ∀ a ∈ r.next, digit a r.b = r.b) (y : P n) (hy : y ∈ gen n r.next) :
    y ⟨r.b,hb⟩ = ⟨r.b,hb⟩ := by
  refine gen_induction (M := fun z => z ⟨r.b,hb⟩ = ⟨r.b,hb⟩) rfl ?_ hy
  intro x hx z hz
  rw [Perm.mul_apply, hz]
  apply Fin.ext
  rw [← digit_enc]
  exact hf _ hx

lemma row_pick [Fact (n ≤ 10)] {r : Row} {rs : Chain} {H : Gr n} (ht : Has H r.ts)
    (hb : r.b < n) (hp : ∀ t ∈ r.ts, pick r t = some t)
    (hf : ∀ a ∈ r.next, digit a r.b = r.b) (tail : ChainSpec (gen n r.next) rs)
    {t : ℕ} (h : t ∈ r.ts) {y : P n} (hy : y ∈ gen n r.next) :
    pick r (enc (perm n t * y)) = some t ∧ sift n (r::rs) (enc (perm n t * y)) := by
  have he := (ht t h).enc_perm
  have hd : digit (enc (perm n t * y)) r.b = digit t r.b := by
    let b : Fin n := ⟨r.b,hb⟩
    change digit _ b.val = _
    rw [digit_enc, Perm.mul_apply, row_fixes hb hf y hy]
    exact (digit_enc (perm n t) b).symm.trans (by rw [he])
  have heq : pick r (enc (perm n t * y)) = some t := by
    unfold pick
    simp_rw [hd]
    exact hp _ h
  refine ⟨heq, ?_⟩
  rw [sift, heq]
  change sift n rs (comp n (rev n t) (enc (perm n t * y)))
  rw [show rev n t = enc (perm n t)⁻¹ by rw [← rev_enc, he], comp_enc, inv_mul_cancel_left]
  exact (tail.1 y).mpr hy

lemma decomp [Fact (n ≤ 10)] {r : Row} {rs : Chain} {H : Gr n} (ht : Has H r.ts)
    (tail : ChainSpec (gen n r.next) rs)
    {x : P n} (h : sift n (r::rs) (enc x)) :
    ∃ t ∈ r.ts, ∃ y ∈ gen n r.next, x = perm n t * y := by
  rw [sift] at h
  cases hp : pick r (enc x) with
  | none => simp [hp] at h
  | some t =>
    have hm : t ∈ r.ts := List.mem_of_find?_eq_some hp
    have he := (ht t hm).enc_perm
    rw [hp] at h
    change sift n rs (comp n (rev n t) (enc x)) at h
    rw [show rev n t = enc (perm n t)⁻¹ by rw [← rev_enc, he], comp_enc] at h
    exact ⟨t,hm,_,(tail.1 _).mp h,(mul_inv_cancel_left _ _).symm⟩

lemma row_sound [Fact (n ≤ 10)] {l : L} {r : Row} {rs : Chain}
    (ht : Has (gen n l) r.ts) (hu : Has (gen n l) r.next)
    (hb : r.b < n) (hi : unit n ∈ r.ts) (hp : ∀ t ∈ r.ts, pick r t = some t)
    (hf : ∀ a ∈ r.next, digit a r.b = r.b) (tail : ChainSpec (gen n r.next) rs)
    (hc : ∀ g ∈ l, ∀ t ∈ r.ts, sift n (r::rs) (comp n g t)) :
    ∀ x : P n, sift n (r::rs) (enc x) ↔ x ∈ gen n l := by
  intro x
  constructor
  · intro hx
    obtain ⟨t,hm,y,hy,rfl⟩ := decomp ht tail hx
    exact (gen n l).mul_mem (ht t hm).mem (hu.le hy)
  · intro hx
    refine gen_induction (M := fun z => sift n (r::rs) (enc z) = true) ?_ ?_ hx
    · have h := (row_pick ht hb hp hf tail hi (gen n r.next).one_mem).2
      rwa [← enc_one, perm_enc, mul_one] at h
    intro g hg z hz
    obtain ⟨t,hm,y,hy,rfl⟩ := decomp ht tail hz
    have h := hc _ hg _ hm
    rw [show comp n (enc g) t = enc (g * perm n t) by
      rw [← comp_enc, (ht t hm).enc_perm]] at h
    obtain ⟨u,hu,w,hw,he⟩ := decomp ht tail h
    rw [← mul_assoc, he, mul_assoc]
    exact (row_pick ht hb hp hf tail hu ((gen n r.next).mul_mem hw hy)).2

lemma row_sum [Fact (n ≤ 10)] {H : Gr n} {r : Row} {rs : Chain}
    (ht : Has H r.ts) (hu : Has H r.next)
    (hb : r.b < n) (hd : r.ts.Nodup) (hp : ∀ t ∈ r.ts, pick r t = some t)
    (hf : ∀ a ∈ r.next, digit a r.b = r.b) (tail : ChainSpec (gen n r.next) rs)
    (hs : ∀ x : P n, sift n (r::rs) (enc x) ↔ x ∈ H) (f : ℕ → ℕ) :
    sumChain n (r::rs) f = ∑ x : H, f (enc x.val) := by
  let F : r.ts.toFinset × (gen n r.next) → H := fun z =>
    ⟨perm n z.1.val * z.2.val, H.mul_mem (ht _ (List.mem_toFinset.mp z.1.property)).mem
      (hu.le z.2.property)⟩
  have hi : Function.Injective F := by
    rintro ⟨⟨t,ht'⟩,⟨y,hy⟩⟩ ⟨⟨u,hu'⟩,⟨z,hz⟩⟩ h
    have e : perm n t * y = perm n u * z := congrArg Subtype.val h
    have h1 := (row_pick ht hb hp hf tail (List.mem_toFinset.mp ht') hy).1
    have h2 := (row_pick ht hb hp hf tail (List.mem_toFinset.mp hu') hz).1
    rw [e, h2] at h1
    obtain rfl := Option.some.inj h1
    obtain rfl := mul_left_cancel e
    rfl
  have hs' : Function.Surjective F := by
    rintro ⟨x,hx⟩
    obtain ⟨t,hm,y,hy,e⟩ := decomp ht tail ((hs x).mpr hx)
    exact ⟨(⟨t,List.mem_toFinset.mpr hm⟩,⟨y,hy⟩), Subtype.ext e.symm⟩
  rw [← Equiv.sum_comp (Equiv.ofBijective F ⟨hi,hs'⟩) (fun x : H => f (enc x.val)),
    Fintype.sum_prod_type, sumChain, ← List.sum_toFinset _ hd, ← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro t _
  rw [tail.2]
  apply Finset.sum_congr rfl
  intro y _
  change f (comp n t.val (enc y.val)) = f (enc (perm n t.val * y.val))
  rw [← comp_enc, (ht _ (List.mem_toFinset.mp t.property)).enc_perm]

lemma verified [Fact (n ≤ 10)] {l : L} {c : Chain} (hl : Has (gen n l) l) (h : verify n l c) :
    ChainSpec (gen n l) c := by
  induction c generalizing l with
  | nil =>
    simp only [verify, List.isEmpty_iff] at h
    subst l
    have he : gen n [] = ⊥ := by simp [gen]
    rw [he]
    constructor
    · intro x
      rw [sift, beq_iff_eq, ← enc_one, enc_inj.eq_iff, Subgroup.mem_bot]
    · intro f
      rw [sumChain]
      symm
      rw [Finset.sum_eq_single (1 : (⊥ : Gr n))]
      · change f (enc (1 : P n)) = f (unit n)
        rw [enc_one]
      · intro y _ hy
        exact (hy (Subsingleton.elim _ _)).elim
      · simp
        intro h
        exact (h (Subsingleton.elim _ _)).elim
  | cons r rs ih =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
      List.all_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hb,hd⟩,hi⟩,hp⟩,hw⟩,hf⟩,hc⟩,hs⟩ := h
    obtain ⟨ht,hu⟩ := row_mem hl hw
    have tail := ih (has_gen_of_has hu) hs
    have hy := row_sound ht hu hb hi hp hf tail hc
    exact ⟨hy, row_sum ht hu hb hd hp hf tail hy⟩

structure GroupData where
  gs : L
  rows : Chain

def GroupData.check (d : GroupData) (n : ℕ) : Bool :=
  d.gs.all (ok n) && verify n d.gs d.rows

def GroupData.move (d : GroupData) (n : ℕ) : Bool :=
  match d.rows with
  | [] => false
  | r :: _ => (List.range n).all fun i => r.ts.any fun t => digit t r.b == i

def GroupData.grp (d : GroupData) (n : ℕ) := gen n d.gs

lemma GroupData.has {d : GroupData} (h : d.check n) : Has (d.grp n) d.gs :=
  has_gen (Bool.and_eq_true_iff.mp h).1

lemma GroupData.spec [Fact (n ≤ 10)] {d : GroupData} (h : d.check n) : ChainSpec (d.grp n) d.rows :=
  verified (GroupData.has h) (Bool.and_eq_true_iff.mp h).2

lemma GroupData.transitive [Fact (n ≤ 10)] {d : GroupData} (h : d.check n) (ht : d.move n) :
    TransitiveSubgroup n (d.grp n) := by
  rcases d with ⟨l,_|⟨r,rs⟩⟩
  · contradiction
  change (l.all (ok n) && verify n l (r::rs)) = true at h
  have hl := has_gen (Bool.and_eq_true_iff.mp h).1
  have hw := (Bool.and_eq_true_iff.mp h).2
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨hb,_⟩,_⟩,_⟩,he⟩,_⟩,_⟩,_⟩ := hw
  have hh := (row_mem hl he).1
  simp only [move, List.all_eq_true, List.mem_range, List.any_eq_true, beq_iff_eq] at ht
  have horb (z : Fin n) : ∃ g ∈ gen n l, g ⟨r.b,hb⟩ = z := by
    obtain ⟨t,hm,hz⟩ := ht z z.isLt
    obtain ⟨g,hg,rfl⟩ := hh _ hm
    exact ⟨g,hg, Fin.ext ((digit_enc g ⟨r.b,hb⟩).symm.trans hz)⟩
  intro x y
  obtain ⟨g,hg,hx⟩ := horb x
  obtain ⟨k,hk,hy⟩ := horb y
  exact ⟨k*g⁻¹, (gen n l).mul_mem hk ((gen n l).inv_mem hg), by
    simp [Perm.mul_apply, ← hx, hy]⟩

/-! ## Invariants

For a given order we use a small selection of counts. The parameters
specify a multiple of the order, a power required to act without fixed
points, and whether to count only central elements. Zero skips a test.
-/

def power (n a : ℕ) : ℕ → ℕ
  | 0 => unit n
  | 1 => a
  | k+2 => comp n (power n a (k+1)) a

lemma power_enc [Fact (n ≤ 10)] (x : P n) (k : ℕ) : power n (enc x) k = enc (x^k) := by
  induction k with
  | zero => rw [power, pow_zero, enc_one]
  | succ k ih =>
    cases k with
    | zero => rw [power,pow_one]
    | succ k => rw [power, ih, comp_enc, pow_succ x (k+1)]

def free (n a : ℕ) : Bool := (List.range n).all fun i => digit a i != i

lemma free_enc [Fact (n ≤ 10)] (x : P n) : free n (enc x) ↔ ∀ i : Fin n, x i ≠ i := by
  simp only [free, List.all_eq_true, List.mem_range, bne_iff_ne]
  constructor
  · intro h i he
    exact h i i.isLt (by rw [digit_enc,he])
  · intro h i hi he
    apply h ⟨i,hi⟩
    exact Fin.ext ((digit_enc x ⟨i,hi⟩).symm.trans he)

def central (n : ℕ) (l : L) (a : ℕ) : Bool :=
  l.all fun g => comp n a g == comp n g a

lemma central_enc [Fact (n ≤ 10)] {l : L} (hl : Has (gen n l) l) (x : P n) :
    central n l (enc x) ↔ ∀ y ∈ gen n l, x*y = y*x := by
  simp only [central, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h y hy
    refine gen_induction (M := fun z => x*z = z*x) (by simp) ?_ hy
    intro g hg z hz
    have h' := h _ hg
    rw [comp_enc, comp_enc, enc_inj.eq_iff] at h'
    rw [← mul_assoc, h', mul_assoc, hz, mul_assoc]
  · intro h a ha
    obtain ⟨g,hg,rfl⟩ := hl _ ha
    rw [comp_enc, comp_enc, h _ hg]

structure Test where
  exp : ℕ
  der : ℕ
  cent : Bool

def Test.pass (t : Test) (n : ℕ) (l : L) (a : ℕ) : Bool :=
  (t.exp == 0 || power n a t.exp == unit n) &&
  (t.der == 0 || free n (power n a t.der)) &&
  (!t.cent || central n l a)

def Test.matching (t : Test) (H : Gr n) (x : P n) : Prop :=
  ((t.exp = 0 ∨ x ^ t.exp = 1) ∧ (t.der = 0 ∨ ∀ i, (x ^ t.der) i ≠ i)) ∧
  (t.cent = false ∨ ∀ y ∈ H, x*y = y*x)

lemma Test.pass_enc [Fact (n ≤ 10)] {l : L} (hl : Has (gen n l) l) (t : Test) (x : P n) :
    t.pass n l (enc x) ↔ t.matching (gen n l) x := by
  simp only [pass, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    power_enc, free_enc, central_enc hl, matching]
  rw [← enc_one, enc_inj.eq_iff]

def castGroup (g : P n) (H : Gr n) : Gr n :=
  H.map (MulAut.conj g : P n →* P n)

lemma mem_castGroup (g : P n) (H : Gr n) (x : P n) :
    MulAut.conj g x ∈ castGroup g H ↔ x ∈ H := by
  exact Subgroup.mem_map_iff_mem (f := (MulAut.conj g).toMonoidHom) (MulAut.conj g).injective

lemma cast_mul (g h : P n) (H : Gr n) :
    castGroup g (castGroup h H) = castGroup (g*h) H := by
  unfold castGroup
  rw [Subgroup.map_map]
  congr 1

lemma cast_one (H : Gr n) : castGroup 1 H = H := by
  ext x
  simpa using mem_castGroup 1 H x

lemma cast_card (g : P n) (H : Gr n) : Nat.card (castGroup g H) = Nat.card H :=
  Nat.card_congr (Subgroup.equivMapOfInjective H (MulAut.conj g).toMonoidHom
    (MulAut.conj g).injective).toEquiv.symm

lemma cast_der (g x : P n) :
    (∀ i, (MulAut.conj g x) i ≠ i) ↔ ∀ i, x i ≠ i := by
  rw [← g.forall_congr_right]
  simp [MulAut.conj_apply, Perm.mul_apply]

lemma Test.cast (t : Test) (H : Gr n) (g x : P n) :
    t.matching (castGroup g H) (MulAut.conj g x) ↔ t.matching H x := by
  have h : (∀ y ∈ castGroup g H, MulAut.conj g x * y = y * MulAut.conj g x) ↔
      (∀ y ∈ H, x*y = y*x) := by
    rw [← (MulAut.conj g).toEquiv.forall_congr_right]
    change (∀ y : P n, MulAut.conj g y ∈ castGroup g H →
      MulAut.conj g x * MulAut.conj g y = MulAut.conj g y * MulAut.conj g x) ↔ _
    simp only [mem_castGroup, ← map_mul, (MulAut.conj g).injective.eq_iff]
  unfold matching
  rw [← map_pow, ← map_pow, cast_der, h, map_eq_one_iff _ (MulAut.conj g).injective]

def signD (n a : ℕ) : ℤˣ :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, if digit a i < digit a j then 1 else -1

lemma signD_enc [Fact (n ≤ 10)] (x : P n) : signD n (enc x) = Perm.sign x := by
  simp only [signD, digit_enc, ← Fin.lt_def, Perm.sign_eq_prod_prod_Ioi]

def evenD (n : ℕ) (l : L) : Bool := l.all fun a => decide (signD n a = 1)

lemma evenD_iff [Fact (n ≤ 10)] {l : L} (hl : Has (gen n l) l) :
    evenD n l ↔ gen n l ≤ alternatingGroup (Fin n) := by
  simp only [evenD, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    apply (Subgroup.closure_le _).2
    intro x hx
    change x ∈ alternatingGroup (Fin n)
    rw [Perm.mem_alternatingGroup, ← signD_enc]
    exact h _ hx
  · intro h a ha
    obtain ⟨x,hx,rfl⟩ := hl _ ha
    rw [signD_enc]
    exact Perm.mem_alternatingGroup.mp (h hx)

lemma cast_even (g : P n) (H : Gr n) :
    castGroup g H ≤ alternatingGroup (Fin n) ↔ H ≤ alternatingGroup (Fin n) := by
  have e (x : P n) : MulAut.conj g x ∈ alternatingGroup (Fin n) ↔
      x ∈ alternatingGroup (Fin n) := by
    rw [Perm.mem_alternatingGroup, Perm.mem_alternatingGroup, MulAut.conj_apply]
    rw [map_mul, map_mul, map_inv, mul_comm (Perm.sign g), mul_assoc, mul_inv_cancel, mul_one]
  constructor
  · exact fun h x hx => (e x).mp (h ((mem_castGroup g H x).mpr hx))
  · rintro h _ ⟨x,hx,rfl⟩
    exact (e x).mpr (h hx)

noncomputable def Test.count (t : Test) (H : Gr n) : ℕ :=
  ∑ x : H, if t.matching H x.val then 1 else 0

lemma Test.count_eval [Fact (n ≤ 10)] {d : GroupData} (h : d.check n) (t : Test) :
    t.count (d.grp n) = sumChain n d.rows (fun a => if t.pass n d.gs a then 1 else 0) := by
  rw [(GroupData.spec h).2]
  unfold count
  apply Finset.sum_congr rfl
  intro x _
  simp only [pass_enc (GroupData.has h), GroupData.grp]
  congr 1

lemma Test.count_cast (t : Test) (H : Gr n) (g : P n) :
    t.count (castGroup g H) = t.count H := by
  let e : H ≃ (castGroup g H) := (Subgroup.equivMapOfInjective H
    (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).toEquiv
  unfold count
  symm
  refine Fintype.sum_equiv e _ _ ?_
  intro x
  change (if t.matching H x.val then 1 else 0) =
    (if t.matching (castGroup g H) (MulAut.conj g x.val) then 1 else 0)
  rw [t.cast]

-- Only classes of equal order need to be separated.
def tests : ℕ → ℕ → List Test
  | 6, 6 | 6, 12 | 6, 36 => [⟨2,0,false⟩]
  | 6, 24 => [⟨2,1,false⟩]
  | 8, 8 => [⟨2,0,false⟩,⟨4,0,false⟩]
  | 8, 16 | 8, 96 => [⟨2,0,false⟩,⟨2,0,true⟩]
  | 8, 24 | 8, 48 | 8, 168 => [⟨2,0,false⟩]
  | 8, 32 => [⟨2,0,false⟩,⟨0,2,false⟩,⟨4,0,false⟩,⟨2,0,true⟩]
  | 8, 64 => [⟨2,1,false⟩,⟨0,2,false⟩]
  | 8, 192 => [⟨4,0,false⟩,⟨2,0,true⟩]
  | 9, 9 | 9, 27 => [⟨6,0,false⟩]
  | 9, 18 => [⟨2,0,false⟩,⟨6,0,false⟩]
  | 9, 36 | 9, 648 => [⟨2,0,false⟩]
  | 9, 54 => [⟨0,2,false⟩,⟨6,0,false⟩,⟨0,0,true⟩]
  | 9, 72 => [⟨4,0,false⟩]
  | 9, 162 => [⟨0,2,false⟩]
  | 10, 10 | 10, 20 | 10, 100 | 10, 320 | 10, 720 => [⟨2,0,false⟩]
  | 10, 120 | 10, 160 | 10, 1920 => [⟨2,1,false⟩]
  | 10, 200 => [⟨2,1,false⟩,⟨4,0,false⟩]
  | _, _ => []

def needParity (k : ℕ) : Bool :=
  k == 576 || k == 324 || k == 320 || k == 400 || k == 14400

noncomputable def tag (H : Gr n) : L :=
  Nat.card H :: (if needParity (Nat.card H) ∧ H ≤ alternatingGroup (Fin n) then 1 else 0) ::
    (tests n (Nat.card H)).map (fun t => t.count H)

def stamp (n : ℕ) (d : GroupData) : L :=
  size d.rows :: (if needParity (size d.rows) && evenD n d.gs then 1 else 0) ::
    (tests n (size d.rows)).map fun t =>
      sumChain n d.rows (fun a => if t.pass n d.gs a then 1 else 0)

lemma tag_eval [Fact (n ≤ 10)] {d : GroupData} (h : d.check n) : tag (d.grp n) = stamp n d := by
  unfold tag stamp
  simp only [(GroupData.spec h).card, Bool.and_eq_true, evenD_iff (GroupData.has h),
    Test.count_eval h]
  rfl

lemma tag_cast (g : P n) (H : Gr n) : tag (castGroup g H) = tag H := by
  simp only [tag, cast_card, cast_even, Test.count_cast]

/-! ## Counting classes -/

abbrev Book := List GroupData

def bookOK (n : ℕ) (ds : Book) : Bool :=
  ds.all (fun d => d.check n && d.move n && 2 * size d.rows < n.factorial) &&
  decide ((ds.map (stamp n)).Nodup)

def Done (ds : Book) (H : Gr n) : Prop :=
  alternatingGroup (Fin n) ≤ H ∨ ∃ d ∈ ds, ∃ g : P n, castGroup g H = d.grp n

lemma cast_trans (g : P n) {H : Gr n} (h : TransitiveSubgroup n H) :
    TransitiveSubgroup n (castGroup g H) := by
  intro i j
  obtain ⟨x,hx,e⟩ := h (g⁻¹ i) (g⁻¹ j)
  exact ⟨MulAut.conj g x, (mem_castGroup g H x).mpr hx, by
    change g (x (g⁻¹ i)) = j
    rw [e]
    exact g.apply_symm_apply _⟩

lemma cast_mono (g : P n) {H K : Gr n} (h : H ≤ K) : castGroup g H ≤ castGroup g K :=
  Subgroup.map_mono h

lemma cast_alt (g : P n) :
    castGroup g (alternatingGroup (Fin n)) = alternatingGroup (Fin n) :=
  Subgroup.eq_of_le_of_card_ge ((cast_even g _).mpr le_rfl) (cast_card _ _).ge

lemma Done.uncast {ds : Book} {H : Gr n} {g : P n} (h : Done ds (castGroup g H)) : Done ds H := by
  rcases h with h | ⟨d,hd,f,hf⟩
  · left
    have he := cast_mono g⁻¹ h
    rwa [cast_alt, cast_mul, inv_mul_cancel, cast_one] at he
  · right
    exact ⟨d,hd,f*g,by rwa [← cast_mul]⟩

lemma contains_alt [Nontrivial (Fin n)] {H : Gr n} (h : alternatingGroup (Fin n) ≤ H) :
    H = alternatingGroup (Fin n) ∨ H = ⊤ := by
  rcases h.eq_or_lt with e | h
  · exact .inl e.symm
  right
  have hi := Subgroup.index_strictAnti h
  rw [alternatingGroup.index_eq_two] at hi
  have hz : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  exact Subgroup.index_eq_one.mp (by omega)

lemma alt_trans (h : 3 ≤ n) : TransitiveSubgroup n (alternatingGroup (Fin n)) := by
  have := alternatingGroup.isPretransitive_of_three_le_card (Fin n) (by simpa using h)
  intro x y
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (alternatingGroup (Fin n)) x y
  exact ⟨g.val,g.property,hg⟩

noncomputable def qtag (n : ℕ) : Quotient (conjSetoid n) → L :=
  Quotient.lift (fun p : T n => tag p.val) (by
    rintro p q ⟨g,hg⟩
    change castGroup g p.val = q.val at hg
    rw [← hg, tag_cast])

lemma count_quotient [Fact (n ≤ 10)] [Nontrivial (Fin n)] (h3 : 3 ≤ n) (ds : Book)
    (hb : bookOK n ds) (hc : ∀ H : Gr n, TransitiveSubgroup n H → Done ds H) :
    a n = ds.length + 2 := by
  classical
  simp only [bookOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb
  let mk := Quotient.mk (conjSetoid n)
  let alt : T n := ⟨alternatingGroup (Fin n), alt_trans h3⟩
  let top : T n := ⟨⊤, OMA.R_oeis_a002106_R1.top_transitive n⟩
  let rep : {d // d ∈ ds} → T n := fun d =>
    ⟨d.val.grp n, GroupData.transitive (hb.1 _ d.property).1.1 (hb.1 _ d.property).1.2⟩
  let qs := ds.attach.map (fun d => mk (rep d))
  have he : qs.map (qtag n) = ds.map (stamp n) := by
    unfold qs
    rw [List.map_map]
    have hh : (qtag n ∘ fun d => mk (rep d)) =
        (stamp n ∘ (Subtype.val : {d // d ∈ ds} → GroupData)) := by
      funext d
      exact tag_eval (hb.1 _ d.property).1.1
    rw [hh, ← List.map_map, List.attach_map_subtype_val]
  have ha : 2 * Nat.card alt.val = n.factorial := by
    change 2 * Nat.card (alternatingGroup (Fin n)) = _
    rw [two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_fin]
  have ht : Nat.card top.val = n.factorial := by
    change Nat.card (⊤ : Gr n) = _
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_perm, Nat.card_fin]
  have hs (p : T n) (hp : n.factorial ≤ 2 * Nat.card p.val) : mk p ∉ qs := by
    intro h
    obtain ⟨d,_,e⟩ := List.mem_map.mp h
    obtain ⟨g,hg⟩ := @Quotient.exact _ (conjSetoid n) _ _ e
    change castGroup g (d.val.grp n) = p.val at hg
    rw [← hg, cast_card, (GroupData.spec (hb.1 _ d.property).1.1).card] at hp
    exact (hb.1 _ d.property).2.not_ge hp
  have hne : mk alt ≠ mk top := by
    intro h
    obtain ⟨g,hg⟩ := @Quotient.exact _ (conjSetoid n) _ _ h
    change castGroup g alt.val = top.val at hg
    rw [← hg, cast_card] at ht
    have heq : 2 * Nat.card alt.val = Nat.card alt.val := ha.trans ht.symm
    have hpos : 0 < Nat.card alt.val := Nat.card_pos
    omega
  let allQ := mk alt :: mk top :: qs
  have hd : allQ.Nodup := by
    have hqs : qs.Nodup := List.Nodup.of_map (qtag n) (he.symm ▸ hb.2)
    exact List.nodup_cons.mpr ⟨by
      rw [List.mem_cons, not_or]
      exact ⟨hne,hs alt ha.ge⟩, List.nodup_cons.mpr ⟨hs top (by omega),hqs⟩⟩
  have hu : allQ.toFinset = Finset.univ := by
    ext q
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    refine Quotient.ind (s := conjSetoid n) (fun p => ?_) q
    change mk p ∈ mk alt :: mk top :: qs
    rw [List.mem_cons, List.mem_cons]
    rcases hc p.val p.property with h | ⟨d,hm,g,hg⟩
    · rcases contains_alt h with e | e
      · exact Or.inl (congrArg mk (Subtype.ext e))
      · exact Or.inr (Or.inl (congrArg mk (Subtype.ext e)))
    · right; right
      refine List.mem_map.mpr ⟨⟨d,hm⟩, List.mem_attach _ _, ?_⟩
      symm
      exact Quotient.sound (s := conjSetoid n) (show conjRel n p (rep ⟨d,hm⟩) from ⟨g,hg⟩)
  rw [a, ← Finset.card_univ, ← hu, List.toFinset_card_of_nodup hd]
  simp [allQ, qs]

/-! ## Finding the first cyclic subgroup

For prime power degree the Sylow subgroup is transitive and a nontrivial
central element of prime order works. In degrees 6 and 10 we use the
largest prime divisor p of n. If p divides a point stabilizer, the index
in the symmetric group is prime to p, and we can use the coset action.
-/

open MulAction

variable {p : ℕ}

def Special (p : ℕ) (x : P n) : Prop := x^p = 1 ∧ ∀ i, x i ≠ i

def special (n p a : ℕ) : Bool := free n a && power n a p == unit n

lemma special_enc [Fact (n ≤ 10)] (x : P n) (p : ℕ) : special n p (enc x) ↔ Special p x := by
  rw [special, Bool.and_eq_true_iff, free_enc, beq_iff_eq, power_enc, ← enc_one, enc_inj.eq_iff]
  exact and_comm

lemma special_cast {x : P n} (hx : Special p x) (g : P n) :
    Special p (MulAut.conj g x) :=
  ⟨by rw [← map_pow, hx.1, map_one], (cast_der g x).mpr hx.2⟩

lemma special_conj [hp : Fact p.Prime] {x y : P n} (hx : Special p x) (hy : Special p y) :
    ∃ g : P n, MulAut.conj g x = y := by
  have aux (z : P n) (hz : Special p z) : z.cycleType.card * p = n := by
    have he : z.support = Finset.univ :=
      Finset.eq_univ_of_forall fun i => Perm.mem_support.mpr (hz.2 i)
    have h := z.sum_cycleType
    rw [Perm.cycleType_of_pow_prime_eq_one hz.1, Multiset.sum_replicate,
      nsmul_eq_mul, Nat.cast_id, he, Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hc : x.cycleType.card = y.cycleType.card :=
    mul_right_cancel₀ hp.out.ne_zero ((aux _ hx).trans (aux _ hy).symm)
  apply isConj_iff.mp
  apply Perm.isConj_of_cycleType_eq
  rw [Perm.cycleType_of_pow_prime_eq_one hx.1,
    Perm.cycleType_of_pow_prime_eq_one hy.1, hc]

lemma isPre {H : Gr n} (ht : TransitiveSubgroup n H) : IsPretransitive H (Fin n) := by
  refine ⟨fun i j => ?_⟩
  obtain ⟨g,hg,e⟩ := ht i j
  exact ⟨⟨g,hg⟩,e⟩

lemma trans_card {H : Gr n} (ht : TransitiveSubgroup n H) (i : Fin n) :
    Nat.card H = n * Nat.card (stabilizer H i) := by
  let := isPre ht
  rw [← (stabilizer H i).index_mul_card, index_stabilizer_of_transitive, Nat.card_fin]

lemma sylow_trans [hp : Fact p.Prime] {H : Gr n} (ht : TransitiveSubgroup n H) {k : ℕ} (hk : n = p^k)
    (S : Sylow p H) : IsPretransitive S (Fin n) := by
  let := isPre ht
  refine ⟨fun i j => ?_⟩
  let K := stabilizer H i
  have hd := Subgroup.index_dvd_of_le (show K ⊓ S.1 ≤ K from inf_le_left)
  rw [← Subgroup.relIndex_mul_index (show K ⊓ S.1 ≤ S.1 from inf_le_right),
    Subgroup.inf_relIndex_right] at hd
  have he : K.index = p^k := by
    exact (index_stabilizer_of_transitive H i).trans ((Nat.card_fin n).trans hk)
  rw [he] at hd
  have hd' : p^k ∣ (stabilizer S i).index :=
    (hp.out.coprime_pow_of_not_dvd S.not_dvd_index).symm.dvd_of_dvd_mul_right hd
  rw [index_stabilizer, ← hk] at hd'
  have ho : orbit S i = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ, Nat.card_fin]
    exact Nat.le_of_dvd ((Set.ncard_pos).2 ⟨i,mem_orbit_self i⟩) hd'
  exact mem_orbit_iff.mp (show j ∈ orbit S i from ho.symm ▸ Set.mem_univ j)

lemma center_special [hp : Fact p.Prime] {H : Gr n} (S : Sylow p H) (hs : IsPretransitive S (Fin n))
    (hd : p ∣ Nat.card H) : ∃ x ∈ H, Special p x := by
  let : Nontrivial S := S.1.nontrivial_iff_ne_bot.mpr (S.ne_bot_of_dvd_card hd)
  let : Nontrivial (Subgroup.center S) := S.2.center_nontrivial
  obtain ⟨k,hk,he⟩ :=
    (S.2.to_subgroup (Subgroup.center S)).nontrivial_iff_card.mp inferInstance
  have hdiv : p ∣ Nat.card (Subgroup.center S) := he.symm ▸ dvd_pow_self _ (ne_of_gt hk)
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' p hdiv
  let x : P n := z.val.val.val
  have ho : orderOf x = p := by
    simpa only [x,Subgroup.orderOf_coe] using hz
  refine ⟨x,z.val.val.property,by rw [← ho, pow_orderOf_eq_one],?_⟩
  intro i hi
  have hx : x = 1 := by
    apply Perm.ext
    intro j
    obtain ⟨g,hg⟩ := exists_smul_eq S i j
    have ec := Subgroup.mem_center_iff.mp z.property g
    have ec' : g.val.val * x = x * g.val.val :=
      congrArg (fun a : S => a.val.val) ec
    change g.val.val i = j at hg
    change x j = j
    rw [← hg, ← Perm.mul_apply, ← ec', Perm.mul_apply, hi]
  exact hp.out.ne_one (ho.symm.trans (by rw [hx,orderOf_one]))

lemma conjugate_into [Fact p.Prime] {H : Gr n} {x : P n} (hx : x^p = 1) (hi : ¬p ∣ H.index) :
    ∃ g : P n, x ∈ castGroup g H := by
  have hz : IsPGroup p (Subgroup.zpowers x) := IsPGroup.of_card_dvd_pow (n := 1) (by
    rw [Nat.card_zpowers, pow_one]
    exact orderOf_dvd_iff_pow_eq_one.mpr hx)
  rw [Subgroup.index_eq_card] at hi
  obtain ⟨q,hq⟩ := hz.nonempty_fixed_point_of_prime_not_dvd_card (P n ⧸ H) hi
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  have h := mem_fixedPoints.mp hq ⟨x,Subgroup.mem_zpowers x⟩
  have he : (g : P n ⧸ H) = (↑(x * g) : P n ⧸ H) := h.symm
  refine ⟨g,_,QuotientGroup.eq.mp he,?_⟩
  simp [MulAut.conj_apply, mul_assoc]

lemma seed [Fact p.Prime] {H : Gr n} (ht : TransitiveSubgroup n H) (hn0 : 0 < n) (hpn : p ∣ n)
    (hcase : (∃ k : ℕ, n = p^k) ∨ ¬ p^3 ∣ n.factorial)
    {x : P n} (hx : Special p x) : ∃ g : P n, x ∈ castGroup g H := by
  have hd : p ∣ Nat.card H := by
    rw [trans_card ht ⟨0,hn0⟩]
    exact dvd_mul_of_dvd_left hpn _
  by_cases hi : p ∣ H.index
  · suffices ∃ y ∈ H, Special p y by
      obtain ⟨y,hy,hs⟩ := this
      obtain ⟨g,rfl⟩ := special_conj hs hx
      exact ⟨g,(mem_castGroup g H y).mpr hy⟩
    rcases hcase with ⟨k,hk⟩ | hc
    · let S := Classical.arbitrary (Sylow p H)
      exact center_special S (sylow_trans ht hk S) hd
    obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' p hd
    have he : orderOf y.val = p := (Subgroup.orderOf_coe y).trans hy
    refine ⟨y.val,y.property,by rw [← he, pow_orderOf_eq_one],?_⟩
    intro i hfix
    let z : stabilizer H i := ⟨y,hfix⟩
    have hpz : p ∣ Nat.card (stabilizer H i) := by
      have hz : orderOf z = p := (Subgroup.orderOf_coe z).symm.trans hy
      exact hz ▸ orderOf_dvd_natCard z
    apply hc
    have hh := H.card_mul_index
    rw [Nat.card_perm, Nat.card_fin, trans_card ht i] at hh
    rw [← hh, pow_succ, pow_two]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul hpn hpz) hi
  · exact conjugate_into hx.1 hi

/-! ## Double coset search

Take a least counterexample in lexicographic order. A pruned node carries
two words, one in each of two subgroups. Their left and right actions
give a strictly earlier permutation, already on the specified digits.
A branching node must account for every unused value.
-/

def rankFrom (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, i => digit a i * 10^m + rankFrom a m (i+1)

lemma rank_lt (a m i : ℕ) : rankFrom a m i < 10^m := by
  induction m generalizing i with
  | zero => simp [rankFrom]
  | succ m ih =>
    rw [rankFrom, pow_succ]
    calc
      _ < digit a i * 10^m + 10^m := Nat.add_lt_add_left (ih _) _
      _ = 10^m * (digit a i + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mod_lt _ (by decide : 0 < 10))

def earlier (a k l r : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | m+1, i =>
    let j := digit r i
    let b := digit l (digit a j)
    i < k && j < k &&
      (b < digit a i || (b == digit a i && earlier a k l r m (i+1)))

lemma earlier_sound [Fact (n ≤ 10)] {a k m i : ℕ} {x l r : P n} (him : i+m = n)
    (ha : ∀ j < k, digit a j = digit (enc x) j)
    (he : earlier a k (enc l) (enc r) m i) :
    rankFrom (enc (l*x*r)) m i < rankFrom (enc x) m i := by
  induction m generalizing i with
  | zero => contradiction
  | succ m ih =>
    simp only [earlier, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at he
    obtain ⟨⟨hi,hj⟩,hb⟩ := he
    have hd : digit (enc (l*x*r)) i = digit (enc l) (digit a (digit (enc r) i)) := by
      rw [ha _ hj]
      let j : Fin n := ⟨i,by omega⟩
      change digit _ j.val = digit _ (digit _ (digit _ j.val))
      rw [digit_enc, digit_enc, digit_enc, digit_enc]
      rfl
    rw [rankFrom,rankFrom,hd]
    rw [ha _ hi] at hb
    rcases hb with hb | ⟨hb,hr⟩
    · apply lt_of_lt_of_le _ (Nat.le_add_right _ _)
      calc
        _ < digit (enc l) (digit a (digit (enc r) i)) * 10^m + 10^m :=
          Nat.add_lt_add_left (rank_lt _ _ _) _
        _ = (digit (enc l) (digit a (digit (enc r) i)) + 1) * 10^m := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hb
    · rw [hb]
      exact Nat.add_lt_add_left (ih (by omega) hr) _

lemma initial_enc [Fact (n ≤ 10)] (x : P n) : pack n (digit (enc x)) = enc x :=
  by
    conv_rhs => rw [enc_fin]
    rw [pack, total_fin]
    exact Finset.sum_congr rfl fun i _ => by rw [digit_enc]

inductive Search (α : Type) where
  | cut (w : ℕ)
  | split (cs : List (Search α))
  | leaf (z : α)

instance {α : Type} (k : ℕ) : OfNat (Search α) k := ⟨.cut k⟩

variable {α : Type}

def zipCheck {β γ : Type} (f : β → γ → Bool) : List β → List γ → Bool
  | [], [] => true
  | a::as, b::bs => f a b && zipCheck f as bs
  | _, _ => false

lemma zipCheck_mem {β γ : Type} {f : β → γ → Bool} {as : List β} {bs : List γ}
    (h : zipCheck f as bs) {a : β} (ha : a ∈ as) : ∃ b ∈ bs, f a b := by
  induction as generalizing bs with
  | nil => contradiction
  | cons x xs ih =>
    cases bs with
    | nil => contradiction
    | cons y ys =>
      rw [zipCheck, Bool.and_eq_true_iff] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨y,List.mem_cons_self,h.1⟩
      obtain ⟨b,hb,he⟩ := ih h.2 ha
      exact ⟨b,List.mem_cons_of_mem _ hb,he⟩

-- In a cut, the units digit records the width of the right word.
def leftWord (w : ℕ) := (w/10) / 10^(w%10)
def rightWord (w : ℕ) := (w/10) % 10^(w%10)

def prune (n : ℕ) (l r : L) (a k w : ℕ) : Bool :=
  earlier a k (word n l (leftWord w)) (word n r (rightWord w)) n 0

def walk (n : ℕ) (l r : L) (test : ℕ → α → Bool) : ℕ → ℕ → ℕ → L → Search α → Bool
  | _, k, a, _, .cut w => prune n l r a k w
  | 0, _, a, _, .leaf z => test a z
  | m+1, k, a, rem, .split cs =>
    zipCheck (fun i t => walk n l r test m (k+1) (a+10^k*i) (rem.erase i) t) rem cs
  | _, _, _, _, _ => false

def cover (n : ℕ) (l r : L) (test : ℕ → α → Bool) (s : Search α) : Bool :=
  walk n l r test n 0 0 (List.range n) s

lemma walk_sound [Fact (n ≤ 10)] {l r : L} {test : ℕ → α → Bool} {x : P n}
    (minimal : ∀ w v, rankFrom (enc x) n 0 ≤ rankFrom
      (comp n (comp n (word n l w) (enc x)) (word n r v)) n 0)
    (hl : Has (gen n l) l) (hr : Has (gen n r) r)
    (ht : ∀ z, ¬ test (enc x) z)
    {m k : ℕ} {rem : L} {s : Search α}
    (hkm : k+m = n) (hrem : ∀ i : Fin n, k ≤ i.val → (x i).val ∈ rem)
    (h : walk n l r test m k (pack k (digit (enc x))) rem s) : False := by
  have noCut (k w : ℕ) (hc : prune n l r (pack k (digit (enc x))) k w) : False := by
    unfold prune at hc
    have ha (j : ℕ) (hj : j < k) : digit (pack k (digit (enc x))) j = digit (enc x) j :=
      digit_pack (fun _ _ => Nat.mod_lt _ (by decide : 0 < 10)) hj
    have hm := minimal (leftWord w) (rightWord w)
    obtain ⟨g,_,hg⟩ := run_mem hl 80 (leftWord w)
    obtain ⟨f,_,hf⟩ := run_mem hr 80 (rightWord w)
    change enc g = word n l (leftWord w) at hg
    change enc f = word n r (rightWord w) at hf
    rw [← hg, ← hf, comp_enc, comp_enc] at hm
    rw [← hg, ← hf] at hc
    exact hm.not_gt (earlier_sound (by omega) ha hc)
  induction m generalizing k s rem with
  | zero =>
    have e : k = n := by omega
    subst k
    cases s with
    | cut w => exact noCut n w h
    | split => contradiction
    | leaf z =>
      rw [walk, initial_enc] at h
      exact ht z h
  | succ m ih =>
    cases s with
    | cut w => exact noCut k w h
    | leaf => contradiction
    | split cs =>
      let i : Fin n := ⟨k,by omega⟩
      rw [walk] at h
      obtain ⟨t,_,hh⟩ := zipCheck_mem h (hrem i le_rfl)
      have hh' : pack k (digit (enc x)) + 10^k * (x i).val = pack (k+1) (digit (enc x)) := by
        rw [← digit_enc x i]
        rfl
      rw [hh'] at hh
      refine ih (k := k+1) (by omega) ?_ hh
      intro j hj
      have hne : (x j).val ≠ (x i).val := by
        intro he
        have := congrArg Fin.val (x.injective (Fin.ext he))
        change j.val = k at this
        omega
      exact List.mem_erase_of_ne hne |>.mpr (hrem j (by omega))

lemma cover_sound [Fact (n ≤ 10)] {l r : L} {test : ℕ → α → Bool} {s : Search α}
    (hl : Has (gen n l) l) (hr : Has (gen n r) r)
    (h : cover n l r test s) (Bad : P n → Prop)
    (stable : ∀ x, Bad x → ∀ g ∈ gen n l, ∀ f ∈ gen n r, Bad (g*x*f))
    (stop : ∀ x, Bad x → ∀ z, ¬ test (enc x) z) : ∀ x, ¬ Bad x := by
  classical
  intro x hx
  let U := Finset.univ.filter Bad
  obtain ⟨y,hy,hm⟩ := Finset.exists_min_image U (fun z => rankFrom (enc z) n 0)
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
  have hb := (Finset.mem_filter.mp hy).2
  refine walk_sound (x := y) ?_ hl hr (stop y hb) (k := 0) (m := n) (s := s)
    (rem := List.range n) (by omega) (fun i _ => List.mem_range.mpr (y i).isLt) h
  intro w v
  obtain ⟨g,hg,he⟩ := run_mem hl 80 w
  obtain ⟨f,hf,he'⟩ := run_mem hr 80 v
  unfold word
  rw [← he, ← he', comp_enc, comp_enc]
  exact hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,stable y hb g hg f hf⟩)

def b (cs : List (Search α)) : Search α := .split cs
def e : Search Unit := .leaf ()

/-! ## Checking a normalizer

Inclusion is checked just on generators. To check the reverse inclusion
we compute double cosets with the proposed normalizer on both sides.
-/

def respects (n : ℕ) (a : GroupData) (l : L) (v : ℕ) :=
  l.all fun s => sift n a.rows (cnj n v s)

lemma cast_gen_le {l : L} {g : P n} {H : Gr n} :
    castGroup g (gen n l) ≤ H ↔ ∀ x : P n, enc x ∈ l → MulAut.conj g x ∈ H := by
  rw [castGroup, gen, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
  rfl

lemma respects_iff [Fact (n ≤ 10)] {a : GroupData} {l : L} (ha : a.check n) (hl : Has (gen n l) l)
    (g : P n) : respects n a l (enc g) ↔ castGroup g (gen n l) ≤ a.grp n := by
  rw [respects, List.all_eq_true, cast_gen_le]
  constructor
  · intro h x hx
    have hx' := h _ hx
    rw [cnj_enc, (GroupData.spec ha).1] at hx'
    exact hx'
  · intro h u hu
    obtain ⟨x,_,rfl⟩ := hl u hu
    rw [cnj_enc, (GroupData.spec ha).1]
    exact h x hu

lemma cast_eq_of_le {H : Gr n} {g : P n} (h : castGroup g H ≤ H) :
    castGroup g H = H :=
  Subgroup.eq_of_le_of_card_ge h (cast_card g H).ge

def normalizes (n : ℕ) (a : GroupData) (k : L) : Bool :=
  k.all (ok n) && k.all (respects n a a.gs)

lemma norm_has {a : GroupData} {k : L} (h : normalizes n a k) : Has (gen n k) k :=
  has_gen (Bool.and_eq_true_iff.mp h).1

lemma norm_cast [Fact (n ≤ 10)] {a : GroupData} {k : L} (ha : a.check n) (h : normalizes n a k)
    (g : P n) (hg : g ∈ gen n k) : castGroup g (a.grp n) = a.grp n := by
  refine gen_induction (M := fun x => castGroup x (a.grp n) = a.grp n) (cast_one _) ?_ hg
  intro x hx y hy
  rw [← cast_mul, hy]
  apply cast_eq_of_le
  exact (respects_iff ha (GroupData.has ha) x).mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ hx)

def normLeaf (n : ℕ) (a : GroupData) (x : ℕ) (_ : Unit) : Bool :=
  x == unit n || !respects n a a.gs x

lemma norm_upper [Fact (n ≤ 10)] {a : GroupData} {k : L} {s : Search Unit} (ha : a.check n)
    (hk : normalizes n a k) (hc : cover n k k (normLeaf n a) s) :
    ∀ x : P n, castGroup x (a.grp n) = a.grp n → x ∈ gen n k := by
  let K := gen n k
  let Bad (x : P n) := castGroup x (a.grp n) = a.grp n ∧ x ∉ K
  have hs : ∀ x, Bad x → ∀ g ∈ K, ∀ f ∈ K, Bad (g*x*f) := by
    rintro x ⟨hx,hm⟩ g hg f hf
    constructor
    · rw [← cast_mul, ← cast_mul, norm_cast ha hk f hf, hx, norm_cast ha hk g hg]
    · intro he
      exact hm ((K.mul_mem_cancel_left hg).mp ((K.mul_mem_cancel_right hf).mp he))
  have ht : ∀ x, Bad x → ∀ z, ¬ normLeaf n a (enc x) z := by
    rintro x ⟨hx,hm⟩ z
    have he := (respects_iff ha (GroupData.has ha) x).mpr hx.le
    simp only [normLeaf, he, Bool.not_true, Bool.or_false, beq_iff_eq, ← enc_one, enc_inj.eq_iff]
    exact fun h => hm (h.symm ▸ K.one_mem)
  intro x hx
  by_contra hm
  exact cover_sound (norm_has hk) (norm_has hk) hc Bad hs ht x ⟨hx,hm⟩

-- A conjugate of a tuple of words witnesses that the current group
-- contains the next set of required generators.
structure Link where
  idx : ℕ
  g : ℕ
  ws : L

def linkTest (n : ℕ) (targets : List L) (l : L) (q : Link) : Bool :=
  match targets[q.idx]? with
  | none => false
  | some m => ok n q.g && m == q.ws.map (fun w => cnj n q.g (word n l w))

lemma link_sound [Fact (n ≤ 10)] {H : Gr n} {targets : List L} {l : L} {q : Link}
    (hl : Has H l) (h : linkTest n targets l q) :
    ∃ m ∈ targets, ∃ g : P n, Has (castGroup g H) m := by
  unfold linkTest at h
  split at h
  · contradiction
  · rename_i m he
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨g,hg⟩ := valid h.1
    refine ⟨m,List.mem_of_getElem? he,g,?_⟩
    intro a ha
    rw [h.2] at ha
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨x,hx,hx'⟩ := run_mem hl 80 w
    unfold word
    rw [← hg, ← hx', cnj_enc]
    exact in_enc.mpr ((mem_castGroup g H x).mpr hx)

/-! ## The alternating group branch

We display a three-cycle. In a block with at least two points that
meets its support, the whole support must then lie in the block.
Successively overlapping images of this support prove primitivity.
We can then use the three-cycle case of Jordan's theorem in Mathlib.
-/

def moved (n a : ℕ) : L := (List.range n).filter fun i => digit a i != i

lemma moved_iff [Fact (n ≤ 10)] (x : P n) (a : ℕ) :
    a ∈ moved n (enc x) ↔ ∃ i ∈ x.support, i.val = a := by
  simp only [moved, List.mem_filter, List.mem_range, bne_iff_ne, Perm.mem_support]
  constructor
  · rintro ⟨ha,h⟩
    refine ⟨⟨a,ha⟩,fun he => h ?_,rfl⟩
    exact (digit_enc x ⟨a,ha⟩).trans (congrArg Fin.val he)
  · rintro ⟨i,h,rfl⟩
    exact ⟨i.isLt,fun he => h (Fin.ext ((digit_enc x i).symm.trans he))⟩

lemma moved_length [Fact (n ≤ 10)] (x : P n) : (moved n (enc x)).length = x.support.card := by
  have hd : (moved n (enc x)).Nodup := List.nodup_range.filter _
  have h : (moved n (enc x)).toFinset = x.support.image Fin.val := by
    ext a
    rw [List.mem_toFinset, moved_iff, Finset.mem_image]
  rw [← List.toFinset_card_of_nodup hd,h,Finset.card_image_of_injective _ Fin.val_injective]

def grow (n : ℕ) (l : L) : L → L → Bool
  | [], s => (List.range n).all fun i => s.contains i
  | w::ws, s =>
    let t := s.map (digit (word n l w))
    t.any (fun i => s.contains i) && grow n l ws (t ++ s)

def Closed (G : Gr n) (B : Set (Fin n)) : Prop :=
  ∀ g ∈ G, ∀ i ∈ B, g i ∈ B → ∀ j ∈ B, g j ∈ B

def Within (s : L) (B : Set (Fin n)) : Prop := ∀ a ∈ s, ∃ i ∈ B, i.val = a

lemma grow_sound [Fact (n ≤ 10)] {G : Gr n} {l s ws : L} {B : Set (Fin n)}
    (hl : Has G l) (hB : Closed G B) (hs : Within s B) (h : grow n l ws s) : B = Set.univ := by
  induction ws generalizing s with
  | nil =>
    simp only [grow, List.all_eq_true, List.mem_range, List.contains_iff_mem] at h
    apply Set.eq_univ_of_forall
    intro i
    obtain ⟨j,hj,e⟩ := hs _ (h _ i.isLt)
    rwa [← Fin.ext e]
  | cons w ws ih =>
    rw [grow] at h
    obtain ⟨g,hg,he⟩ := run_mem hl 80 w
    change enc g = word n l w at he
    rw [← he] at h
    obtain ⟨ht,hw⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨a,ha,hsa⟩ := List.any_eq_true.mp ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,hi,rfl⟩ := hs _ hu
    obtain ⟨j,hj,e⟩ := hs _ (List.contains_iff_mem.mp hsa)
    rw [digit_enc] at e
    have hgi : g i ∈ B := (Fin.ext e : j = g i) ▸ hj
    refine ih ?_ hw
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
      obtain ⟨k,hk,rfl⟩ := hs _ hv
      exact ⟨g k,hB g hg i hi hgi k hk,(digit_enc g k).symm⟩
    exact hs _ ha

lemma closed_three [Fact (n ≤ 10)] {G : Gr n} {B : Set (Fin n)} {x : P n}
    (hb : Closed G B) (hx : x ∈ G) (ht : x.IsThreeCycle)
    {i j : Fin n} (hi : i ∈ B) (hj : j ∈ B) (hne : i ≠ j) (hm : i ∈ x.support) :
    Within (moved n (enc x)) B := by
  have hsup := ht.support_eq_iff_mem_support.mpr hm
  have h1 : x i ∈ B := by
    by_cases hj' : x j = j
    · exact hb x hx j hj (hj'.symm ▸ hj) i hi
    have hsj := Perm.mem_support.mpr hj'
    rw [hsup] at hsj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hsj
    rcases hsj with he | he | he
    · exact (hne he.symm).elim
    · rwa [← he]
    · have he' : x j = i := by
        rw [he]
        have hpow := pow_orderOf_eq_one x
        rw [ht.orderOf] at hpow
        change (x^3) i = i
        rw [hpow]
        rfl
      exact hb x hx j hj (he'.symm ▸ hi) i hi
  have h2 := hb x hx i hi h1 (x i) h1
  intro a ha
  obtain ⟨k,hk,rfl⟩ := (moved_iff x a).mp ha
  refine ⟨k,?_,rfl⟩
  rw [hsup] at hk
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact hi
  · exact h1
  · exact h2

open scoped Pointwise

lemma closed_block {G : Gr n} {B : Set (Fin n)} (hb : IsBlock G B) : Closed G B := by
  intro g hg i hi hgi j hj
  let y : G := ⟨g,hg⟩
  have he : y • B = B := hb.smul_eq_of_mem hi hgi
  exact he ▸ (show g j ∈ y • B from ⟨j,hj,rfl⟩)

lemma closed_preimage {G : Gr n} {B : Set (Fin n)} (hb : Closed G B)
    {g : P n} (hg : g ∈ G) : Closed G (g ⁻¹' B) := by
  intro x hx i hi hxi j hj
  let f := MulAut.conj g x
  have he (z : Fin n) : f (g z) = g (x z) := by simp [f,MulAut.conj_apply,Perm.mul_apply]
  have hf : f ∈ G := G.mul_mem (G.mul_mem hg hx) (G.inv_mem hg)
  have hfi : f (g i) ∈ B := (he i).symm ▸ (show g (x i) ∈ B from hxi)
  change g (x j) ∈ B
  rw [← he]
  exact hb f hf _ hi hfi _ hj

lemma jordan [Fact (n ≤ 10)] {G : Gr n} {l ws : L} {x : P n} (ht : TransitiveSubgroup n G)
    (hl : Has G l) (hx : x ∈ G) (h3 : (moved n (enc x)).length = 3)
    (hw : grow n l ws (moved n (enc x))) : alternatingGroup (Fin n) ≤ G := by
  rw [moved_length] at h3
  have hc := card_support_eq_three_iff.mp h3
  refine Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem ?_ hc hx
  have := isPre ht
  refine ⟨fun {B} hb => ?_⟩
  by_cases h : B.Subsingleton
  · exact Or.inl h
  right
  obtain ⟨u,hu,v,hv,hne⟩ := Set.not_subsingleton_iff.mp h
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < x.support.card by omega)
  obtain ⟨g,hg,he⟩ := ht i u
  let C := g ⁻¹' B
  have hC : Closed G C := closed_preimage (closed_block hb) hg
  obtain ⟨j,hj⟩ := g.surjective v
  have hiC : i ∈ C := show g i ∈ B by rwa [he]
  have hjC : j ∈ C := show g j ∈ B by rwa [hj]
  have hij : i ≠ j := fun eq => hne (he.symm.trans ((congrArg g eq).trans hj))
  have hall := grow_sound hl hC (closed_three hC hx hc hiC hjC hij hi) hw
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨y,rfl⟩ := g.surjective z
  exact show y ∈ C by rw [hall]; exact Set.mem_univ y

/-! ## Adjoining conjugates of the initial cyclic subgroup

A node imposes a list of generators on a hypothetical counterexample.
Each surviving double coset is accounted for by membership, a larger
node already treated, or the three-cycle criterion.
-/

def BadGroup (ds : Book) (G : Gr n) : Prop :=
  TransitiveSubgroup n G ∧ ¬ Done ds G

lemma BadGroup.cast {ds : Book} {G : Gr n} (h : BadGroup ds G) (g : P n) :
    BadGroup ds (castGroup g G) :=
  ⟨cast_trans g h.1,fun h' => h.2 h'.uncast⟩

def Known (n : ℕ) (ds : Book) (targets : List L) : Prop :=
  ∀ l ∈ targets, ∀ G : Gr n, BadGroup ds G → ¬ Has G l

def NoNew (p : ℕ) (R G : Gr n) : Prop := ∀ y ∈ G, Special p y → y ∈ R

inductive Exit where
  | old
  | larger (q : Link)
  | alt (w k : ℕ) (ws : L)

-- At a terminal permutation, old proves membership, up gives a
-- conjugating permutation and word witnesses, and j certifies a
-- three-cycle and overlapping translates.
def old : Search Exit := .leaf .old
def up (i g : ℕ) (ws : L) : Search Exit := .leaf (.larger ⟨i,g,ws⟩)
def j (w k : ℕ) (ws : L) : Search Exit := .leaf (.alt w k ws)

def extLeaf (n : ℕ) (a : GroupData) (targets : List L) (x t : ℕ) (z : Exit) : Bool :=
  let y := cnj n t x
  let l := y::a.gs
  match z with
  | .old => sift n a.rows y
  | .larger q => linkTest n targets l q
  | .alt w k ws =>
    let s := moved n (power n (word n l w) k)
    s.length == 3 && grow n l ws s

lemma no_ext_leaf [Fact (n ≤ 10)] {ds : Book} {targets : List L} {a : GroupData}
    (hd : Known n ds targets) (ha : a.check n)
    {G : Gr n} (hg : BadGroup ds G) (hle : a.grp n ≤ G)
    {x t : P n} (hy : MulAut.conj t x ∈ G) (hno : MulAut.conj t x ∉ a.grp n) :
    ∀ z, ¬ extLeaf n a targets (enc x) (enc t) z := by
  let l := enc (MulAut.conj t x) :: a.gs
  have hl : Has G l := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact in_enc.mpr hy
    · exact (GroupData.has ha v hv).of_le hle
  intro z h
  unfold extLeaf at h
  rw [cnj_enc] at h
  cases z with
  | old => exact hno (((GroupData.spec ha).1 _).mp h)
  | larger q =>
    obtain ⟨u,hu,g,he⟩ := link_sound hl h
    exact hd u hu _ (hg.cast g) he
  | alt w k ws =>
    obtain ⟨g,hg',he⟩ := run_mem hl 80 w
    change (moved n (power n (run n l 80 w) k)).length == 3 &&
      grow n l ws (moved n (power n (run n l 80 w) k)) at h
    rw [← he, power_enc, Bool.and_eq_true_iff, beq_iff_eq] at h
    exact hg.2 (.inl (jordan hg.1 hl (G.pow_mem hg' k) h.1 h.2))

lemma single_le [Fact (n ≤ 10)] {x t : P n} {G : Gr n} :
    castGroup t (gen n [enc x]) ≤ G ↔ MulAut.conj t x ∈ G := by
  simp only [cast_gen_le,List.mem_singleton,enc_inj.eq_iff]
  simp

lemma no_new [Fact (n ≤ 10)] [Fact p.Prime] {ds : Book} {targets : List L} {a d : GroupData} {x : P n}
    {k k₀ : L} {s : Search Exit}
    (hd : Known n ds targets) (ha : a.check n) (hk : normalizes n a k)
    (hd₀ : d.check n) (he₀ : d.gs = [enc x]) (hs₀ : Special p x) (hk₀ : normalizes n d k₀)
    (hc : cover n k k₀ (extLeaf n a targets (enc x)) s)
    {G : Gr n} (hb : BadGroup ds G) (hle : a.grp n ≤ G) : NoNew p (a.grp n) G := by
  let R := a.grp n
  let C := d.grp n
  let Bad (t : P n) := ∃ H : Gr n, BadGroup ds H ∧ R ≤ H ∧
    castGroup t C ≤ H ∧ ¬ castGroup t C ≤ R
  have hs : ∀ t, Bad t → ∀ g ∈ gen n k, ∀ f ∈ gen n k₀, Bad (g*t*f) := by
    rintro t ⟨H,hH,hr,hc,hnc⟩ g hg f hf
    have he : castGroup g R = R := norm_cast ha hk _ hg
    have he' : castGroup (g*t*f) C = castGroup g (castGroup t C) := by
      rw [← cast_mul, ← cast_mul, show castGroup f C = C from norm_cast hd₀ hk₀ _ hf]
    refine ⟨castGroup g H,hH.cast g,he ▸ cast_mono g hr,?_,?_⟩
    · rw [he']
      exact cast_mono g hc
    · rw [he', ← he]
      intro h
      have h' := cast_mono g⁻¹ h
      rw [cast_mul g⁻¹ g,cast_mul g⁻¹ g,inv_mul_cancel,cast_one,cast_one] at h'
      exact hnc h'
  have ht : ∀ t, Bad t → ∀ z, ¬ extLeaf n a targets (enc x) (enc t) z := by
    rintro t ⟨H,hH,hr,hc,hnc⟩
    have eq : C = gen n [enc x] := by simp only [C,GroupData.grp,he₀]
    rw [eq, single_le] at hc hnc
    exact no_ext_leaf hd ha hH hr hc hnc
  intro y hy hy'
  obtain ⟨t,rfl⟩ := special_conj hs₀ hy'
  by_contra h
  apply cover_sound (norm_has hk) (norm_has hk₀) hc Bad hs ht t
  have eq : C = gen n [enc x] := by simp only [C,GroupData.grp,he₀]
  refine ⟨G,hb,hle,?_,?_⟩
  · rwa [eq, single_le]
  · rwa [eq, single_le]

lemma normal_of_no_new [Fact (n ≤ 10)] {a : GroupData} {G : Gr n}
    (hs : a.gs.all (special n p)) (hr : a.grp n ≤ G) (h : NoNew p (a.grp n) G)
    (g : P n) (hg : g ∈ G) : castGroup g (a.grp n) = a.grp n := by
  apply cast_eq_of_le
  rw [GroupData.grp, cast_gen_le]
  intro x hx
  exact h _ (G.mul_mem (G.mul_mem hg (hr (gen_mem hx))) (G.inv_mem hg))
    (special_cast ((special_enc x p).mp (List.all_eq_true.mp hs _ hx)) g)

/-! ## A transversal for the normalizer

We certify coverage by showing that the union of the given cosets
contains the identity and is closed under a generating set acting
on the left. The representatives need not be distinct.
-/

structure Cosets where
  short : L
  ws : L
  vs : L
  table : List L

def dest (n : ℕ) (a : GroupData) (vs : L) (x v i : ℕ) : Bool :=
  match vs[i]? with
  | none => false
  | some w => sift n a.rows (comp n (rev n w) (comp n x v))

def Cosets.check (n : ℕ) (a : GroupData) (k : L) (c : Cosets) : Bool :=
  c.short.all (ok n) && k == c.ws.map (word n c.short) &&
  c.vs.all (ok n) && c.vs.contains (unit n) &&
  zipCheck (fun x js => zipCheck (dest n a c.vs x) c.vs js) c.short c.table

def Spans (vs : L) (R K : Gr n) : Prop :=
  ∀ g ∈ K, ∃ v : P n, enc v ∈ vs ∧ ∃ r ∈ R, g = v*r

lemma cosets_sound [Fact (n ≤ 10)] {a : GroupData} {k : L} {c : Cosets}
    (ha : a.check n) (h : c.check n a k) : Spans c.vs (a.grp n) (gen n k) := by
  simp only [Cosets.check, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  have hle : gen n k ≤ gen n c.short := by
    rw [h.1.1.1.2]
    exact (words_mem (has_gen h.1.1.1.1) _).le
  intro g hg
  refine gen_induction (M := fun y => ∃ v : P n, enc v ∈ c.vs ∧
    ∃ r ∈ a.grp n, y = v*r) ?_ ?_ (hle hg)
  · exact ⟨1,enc_one.symm ▸ h.1.2,1,(a.grp n).one_mem,(one_mul _).symm⟩
  rintro x hx y ⟨v,hv,r,hr,rfl⟩
  obtain ⟨js,_,hj⟩ := zipCheck_mem h.2 hx
  obtain ⟨i,_,hi⟩ := zipCheck_mem hj hv
  unfold dest at hi
  split at hi
  · contradiction
  · rename_i z hz
    have hz' := List.mem_of_getElem? hz
    obtain ⟨w,hw⟩ := valid (List.all_eq_true.mp h.1.1.2 z hz')
    rw [← hw,rev_enc,comp_enc,comp_enc] at hi
    refine ⟨w,hw.symm ▸ hz',w⁻¹*(x*v)*r,
      (a.grp n).mul_mem (((GroupData.spec ha).1 _).mp hi) hr,?_⟩
    group

/-! ## Overgroups within the normalizer

At each stage a counterexample must contain some extra generators.
A representative v of a coset contained in the group either
 * forces a forbidden new element of order p,
 * supplies the generators of an earlier case after conjugation, or
 * passes a local test.

If only the last possibility remains, either the group is equal to
a listed one, or some point cannot be taken to another point.
-/

def Residual (ds : Book) (p : ℕ) (R G : Gr n) : Prop :=
  BadGroup ds G ∧ R ≤ G ∧ NoNew p R G

def Excluded (ds : Book) (p : ℕ) (R : Gr n) (extra : L) : Prop :=
  ∀ G : Gr n, Residual ds p R G → ¬ Has G extra

lemma Residual.cast {ds : Book} {R G : Gr n} (h : Residual ds p R G)
    {g : P n} (hg : castGroup g R = R) : Residual ds p R (castGroup g G) := by
  refine ⟨h.1.cast g,hg ▸ cast_mono g h.2.1,?_⟩
  rintro _ ⟨z,hz,rfl⟩ hs
  change Special p (MulAut.conj g z) at hs
  have hs' : Special p z := by
    refine ⟨(MulAut.conj g).injective ?_,(cast_der g z).mp hs.2⟩
    rw [map_pow,map_one,hs.1]
  rw [← hg]
  exact (mem_castGroup g R z).mpr (h.2.2 _ hz hs')

inductive Aim where
  | mark (idx : ℕ)
  | reach (i j : ℕ) (orbit : L)

open Aim

inductive Act where
  | skip
  | clash (w : ℕ)
  | push (idx u : ℕ) (ws : L)

instance (k : ℕ) : OfNat Act k := ⟨if k = 0 then .skip else .clash k⟩

-- The numeral 0 denotes a local test, a positive numeral gives a
-- word for a forbidden element, and m supplies a link to an earlier step.
def m (i u : ℕ) (ws : L) : Act := .push i u ws

structure Step where
  extra : L
  goal : Aim
  choices : List Act

def setup (n : ℕ) (ds : Book) (a : GroupData) (extra : L) : Aim → Bool
  | .mark idx =>
    match ds[idx]? with
    | none => false
    | some d => d.gs == extra ++ a.gs
  | .reach i j B =>
    decide (i < n) && decide (j < n) && B.contains i &&
    a.gs.all (fun x => B.all fun b => B.contains (digit x b))

def passes (n : ℕ) (ds : Book) (v : ℕ) : Aim → Bool
  | .mark idx =>
    match ds[idx]? with
    | none => false
    | some d => sift n d.rows v
  | .reach _ j B => B.all fun b => digit v b != j

def action (n p : ℕ) (ds : Book) (a : GroupData) (k : L) (prev : List L)
    (st : Step) (v : ℕ) : Act → Bool
  | .skip => passes n ds v st.goal
  | .clash w =>
    let z := word n (v :: (st.extra ++ a.gs)) w
    special n p z && !sift n a.rows z
  | .push idx u ws =>
    match prev[idx]? with
    | none => false
    | some l =>
      l == ws.map (fun w => cnj n (word n k u) (word n (v :: (st.extra ++ a.gs)) w))

def stepTest (n p : ℕ) (ds : Book) (a : GroupData) (k vs : L) (prev : List L)
    (st : Step) : Bool :=
  setup n ds a st.extra st.goal &&
  zipCheck (action n p ds a k prev st) vs st.choices

lemma Has.append {G : Gr n} {u v : L} (hu : Has G u) (hv : Has G v) :
    Has G (u ++ v) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (hu x) (hv x)

lemma action_sound [Fact (n ≤ 10)] {ds : Book} {a : GroupData} {k : L} {prev : List L}
    {st : Step} {G : Gr n} {v : P n}
    (ha : a.check n) (hk : normalizes n a k)
    (hpv : ∀ l ∈ prev, Excluded ds p (a.grp n) l)
    (hg : Residual ds p (a.grp n) G) (hex : Has G st.extra) (hv : v ∈ G)
    (act : Act) (h : action n p ds a k prev st (enc v) act) :
    passes n ds (enc v) st.goal := by
  let l := enc v :: (st.extra ++ a.gs)
  have hl : Has G l := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact in_enc.mpr hv
    exact (hex.append (fun w hw => (GroupData.has ha w hw).of_le hg.2.1)) z hz
  cases act with
  | skip => exact h
  | clash w =>
    obtain ⟨x,hx,he⟩ := run_mem hl 80 w
    change special n p (run n l 80 w) && !sift n a.rows (run n l 80 w) at h
    rw [← he,Bool.and_eq_true_iff,special_enc] at h
    have hc := ((GroupData.spec ha).1 x).mpr (hg.2.2 _ hx h.1)
    simp [hc] at h
  | push idx u ws =>
    rw [action] at h
    split at h
    · contradiction
    · rename_i t ht
      obtain ⟨g,hg',eg⟩ := run_mem (norm_has hk) 80 u
      exfalso
      apply hpv t (List.mem_of_getElem? ht) _ (hg.cast (norm_cast ha hk g hg'))
      intro z hz
      rw [beq_iff_eq.mp h] at hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨x,hx,ex⟩ := run_mem hl 80 w
      change In _ (cnj n (run n k 80 u) (run n l 80 w))
      rw [← eg,← ex,cnj_enc]
      exact in_enc.mpr ((mem_castGroup g G x).mpr hx)

lemma orbit_mem [Fact (n ≤ 10)] {l B : L} {i : Fin n} (hi : i.val ∈ B)
    (h : l.all (fun x => B.all fun b => B.contains (digit x b)))
    (r : P n) (hr : r ∈ gen n l) : (r i).val ∈ B := by
  refine gen_induction (M := fun v => (v i).val ∈ B) hi ?_ hr
  intro x hx y hy
  have hx' := List.all_eq_true.mp (List.all_eq_true.mp h _ hx) _ hy
  rw [List.contains_iff_mem,digit_enc] at hx'
  exact hx'

lemma setup_sound [Fact (n ≤ 10)] {ds : Book} {a : GroupData} {G : Gr n} {extra : L} {goal : Aim}
    (hb : bookOK n ds) (ha : a.check n)
    (hg : BadGroup ds G) (hr : a.grp n ≤ G) (hex : Has G extra)
    (h : setup n ds a extra goal)
    (hc : ∀ g ∈ G, ∃ v : P n, passes n ds (enc v) goal ∧ ∃ r ∈ a.grp n, g = v*r) :
    False := by
  cases goal with
  | mark idx =>
    rw [setup] at h
    split at h
    · contradiction
    · rename_i d hd
      have hd' := List.mem_of_getElem? hd
      have hchk : d.check n := by
        simp only [bookOK,Bool.and_eq_true,List.all_eq_true] at hb
        exact (hb.1 d hd').1.1
      have he := beq_iff_eq.mp h
      have hle : a.grp n ≤ d.grp n := by
        apply Has.le
        intro z hz
        exact GroupData.has hchk z (he.symm ▸ List.mem_append_right extra hz)
      apply hg.2
      refine .inr ⟨d,hd',1,?_⟩
      rw [cast_one]
      apply le_antisymm
      · intro g hgm
        obtain ⟨v,hv,r,hr',rfl⟩ := hc g hgm
        rw [passes,hd] at hv
        exact (d.grp n).mul_mem (((GroupData.spec hchk).1 v).mp hv) (hle hr')
      · rw [GroupData.grp,he]
        exact (hex.append (fun z hz => (GroupData.has ha z hz).of_le hr)).le
  | reach i j B =>
    simp only [setup,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
    let x : Fin n := ⟨i,h.1.1.1⟩
    let y : Fin n := ⟨j,h.1.1.2⟩
    obtain ⟨g,hg',he⟩ := hg.1 x y
    obtain ⟨v,hv,r,hr',rfl⟩ := hc g hg'
    have hb := orbit_mem (i := x) h.1.2 h.2 r hr'
    have hh := List.all_eq_true.mp (show B.all (fun b => digit (enc v) b != j) from hv) _ hb
    rw [digit_enc, bne_iff_ne] at hh
    exact hh (congrArg Fin.val he)

lemma step_sound [Fact (n ≤ 10)] {ds : Book} {a : GroupData} {k vs : L} {prev : List L} {st : Step}
    (hb : bookOK n ds) (ha : a.check n) (hk : normalizes n a k)
    (hsp : ∀ G : Gr n, Residual ds p (a.grp n) G → Spans vs (a.grp n) G)
    (hpv : ∀ l ∈ prev, Excluded ds p (a.grp n) l)
    (h : stepTest n p ds a k vs prev st) : Excluded ds p (a.grp n) st.extra := by
  intro G hg hex
  rw [stepTest,Bool.and_eq_true_iff] at h
  apply setup_sound hb ha hg.1 hg.2.1 hex h.1
  intro g hg'
  obtain ⟨v,hv,r,hr,rfl⟩ := hsp G hg g hg'
  obtain ⟨act,_,ht⟩ := zipCheck_mem h.2 hv
  have hv' := (G.mul_mem_cancel_right (hg.2.1 hr)).mp hg'
  exact ⟨v,action_sound ha hk hpv hg hex hv' act ht,r,hr,rfl⟩

def stepsTest (n p : ℕ) (ds : Book) (a : GroupData) (k vs : L) :
    List L → List Step → Bool
  | prev, [] => prev.contains []
  | prev, st :: rest =>
    stepTest n p ds a k vs prev st &&
    stepsTest n p ds a k vs (prev ++ [st.extra]) rest

lemma steps_sound [Fact (n ≤ 10)] {ds : Book} {a : GroupData} {k vs : L} {prev : List L} {sts : List Step}
    (hb : bookOK n ds) (ha : a.check n) (hk : normalizes n a k)
    (hsp : ∀ G : Gr n, Residual ds p (a.grp n) G → Spans vs (a.grp n) G)
    (hpv : ∀ l ∈ prev, Excluded ds p (a.grp n) l)
    (h : stepsTest n p ds a k vs prev sts) : Excluded ds p (a.grp n) [] := by
  induction sts generalizing prev with
  | nil =>
    rw [stepsTest,List.contains_iff_mem] at h
    exact hpv [] h
  | cons st sts ih =>
    rw [stepsTest,Bool.and_eq_true_iff] at h
    refine ih ?_ h.2
    intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · exact hpv l hl
    rw [List.mem_singleton] at hl
    subst l
    exact step_sound hb ha hk hsp hpv h.1

/-! ## Assembling the certificates

The outer induction is in decreasing order of the size of the
subgroup generated by the fixed-point-free elements of order p.
Only references to earlier nodes are permitted. The inner induction
on additional generators is local to one normalizer.
-/

structure Start where
  x : ℕ
  d : GroupData
  k : L

def Start.check (n p : ℕ) (s : Start) : Bool :=
  ok n s.x && special n p s.x && s.d.check n && s.d.gs == [s.x] && normalizes n s.d s.k

structure Node where
  r : GroupData
  k : L
  ext : Search Exit
  norm : Search Unit
  cosets : Cosets
  steps : List Step

def checkNode (n p : ℕ) (ds : Book) (s : Start) (prev : List L) (u : Node) : Bool :=
  u.r.check n && u.r.gs.all (special n p) && normalizes n u.r u.k &&
  cover n u.k s.k (extLeaf n u.r prev s.x) u.ext &&
  cover n u.k u.k (normLeaf n u.r) u.norm &&
  u.cosets.check n u.r u.k &&
  stepsTest n p ds u.r u.k u.cosets.vs [] u.steps

def extend (prev : List L) (u : Node) : List L := prev ++ [u.r.gs]

lemma add_node [Fact (n ≤ 10)] [Fact p.Prime] {ds : Book} {s : Start} {prev : List L} {u : Node}
    (hb : bookOK n ds) (hs : s.check n p) (hd : Known n ds prev)
    (hu : checkNode n p ds s prev u) : Known n ds (extend prev u) := by
  simp only [Start.check,Bool.and_eq_true,beq_iff_eq] at hs
  simp only [checkNode,Bool.and_eq_true] at hu
  obtain ⟨⟨⟨⟨ho,hx⟩,hd₀⟩,he₀⟩,hk₀⟩ := hs
  obtain ⟨⟨⟨⟨⟨⟨ha,hgs⟩,hk⟩,he⟩,hno⟩,hc⟩,hst⟩ := hu
  have hsp : ∀ G : Gr n, Residual ds p (u.r.grp n) G →
      Spans u.cosets.vs (u.r.grp n) G := by
    intro G hg g hgm
    exact cosets_sound ha hc g
      (norm_upper ha hk hno g (normal_of_no_new hgs hg.2.1 hg.2.2 g hgm))
  have hex := steps_sound hb ha hk hsp (by simp) hst
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · exact hd l hl
  obtain rfl := List.mem_singleton.mp hl
  intro G hg hm
  obtain ⟨x,h⟩ := valid ho
  rw [← h,special_enc] at hx
  rw [← h] at he he₀
  have hr : u.r.grp n ≤ G := hm.le
  have hnew := no_new hd ha hk hd₀ he₀ hx hk₀ he hg hr
  exact hex G ⟨hg,hr,hnew⟩ (by simp [Has])

lemma initial (n : ℕ) (ds : Book) : Known n ds [] := by simp [Known]

lemma classify [Fact (n ≤ 10)] [Fact p.Prime] [Nontrivial (Fin n)] (h3 : 3 ≤ n) (hpn : p ∣ n)
    (hcase : (∃ k : ℕ, n = p^k) ∨ ¬ p^3 ∣ n.factorial)
    {ds : Book} {s : Start} {prev : List L}
    (hb : bookOK n ds) (hs : s.check n p)
    (hd : Known n ds prev) (hm : [s.x] ∈ prev) : a n = ds.length + 2 := by
  refine count_quotient h3 ds hb ?_
  intro H ht
  by_contra h
  simp only [Start.check,Bool.and_eq_true] at hs
  obtain ⟨x,hx⟩ := valid hs.1.1.1.1
  have hx' := hs.1.1.1.2
  rw [← hx,special_enc] at hx'
  obtain ⟨g,hg⟩ := seed ht (by omega) hpn hcase hx'
  apply hd _ hm _ (BadGroup.cast (show BadGroup ds H from ⟨ht,h⟩) g)
  intro z hz
  rw [List.mem_singleton] at hz
  exact ⟨x,hg,hx.trans hz.symm⟩

/-! ## The finite data

Each degree begins with a list of representatives, followed by the
initial cyclic subgroup and a sequence of nodes. Each node consists
of the current subgroup R with its stabilizer chain, normalizer
generators, the two double coset searches, a transversal with a
transition table, and the steps classifying the residual cases.
All indices start at zero. The order of the nodes matters only
because links to earlier proofs are used as induction hypotheses.
-/

/-! ### Degree 6 -/

namespace D6

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def reps : Book := [
  ⟨[425310,354021,301452],[⟨0,[543210,354021,301452,130245,501243,125034],[425310,412530],[1,11,12,112,120,122,10,
     121]⟩,⟨1,[543210,412530,213450,135420,315240],[425310],[1,11,110,111,1100,10]⟩,⟨2,[543210,425310,234510,352410],
     [],[1,10,100,1000]⟩]⟩,
  ⟨[354021,301452],[⟨0,[543210,354021,301452,130245,125034,241053],[412530,234510],[1,10,11,101,111,1010,110,101001]⟩,
     ⟨1,[543210,412530,135420,315240,324150],[234510],[1,10,100,101,1000,11]⟩,⟨2,[543210,234510],[],[1,10]⟩]⟩,
  ⟨[243510,453120,354021,24351],[⟨0,[543210,354021,345012,402135,420153,501234],[243510,453120],[1,12,121,123,1213,
     1231,10,11]⟩,⟨1,[543210,453120,423150,513240],[243510],[1,11,110,1101,10]⟩,⟨2,[543210,243510],[],[1,10]⟩]⟩,
  ⟨[243510,354021,24351],[⟨0,[543210,354021,435102,402135,240513,51324],[243510,213540],[1,11,111,112,1112,11121,10,
     1122]⟩,⟨1,[543210,213540],[243510],[1,11,10]⟩,⟨2,[543210,243510],[],[1,10]⟩]⟩,
  ⟨[453120,354021,24351],[⟨0,[543210,354021,345012,402135,420153,501234],[453120,213540],[1,11,110,112,1102,1120,10,
     1122]⟩,⟨1,[543210,453120,213540,123450],[],[1,10,11,101]⟩]⟩,
  ⟨[153420,354021,24351],[⟨0,[543210,354021,315042,402135,321054,450123],[153420],[1,11,110,112,1100,1102,10]⟩,⟨1,
     [543210,153420,213540,423150],[],[1,10,100,1000]⟩]⟩,
  ⟨[354021,24351],[⟨0,[543210,354021,435102,402135,240513,51324],[213540],[1,10,100,101,1001,10010,1011]⟩,⟨1,[543210,
     213540],[],[1,10]⟩]⟩,
  ⟨[210543,453210,354021,435021],[⟨0,[543210,210543,354021,21354,21435,435102],[453210,543120,354210],[1,10,12,102,103,
     122,11,1010,1223]⟩,⟨3,[543210,354210,345210],[453210,543120],[1,12,120,10,11]⟩,⟨1,[543210,543120],[453210],[1,11,
     10]⟩,⟨4,[543210,453210],[],[1,10]⟩]⟩,
  ⟨[210543,453120,354021,435021],[⟨0,[543210,210543,354021,21354,21435,345012],[453120,534120],[1,10,12,102,103,121,11,
     1213]⟩,⟨3,[543210,534120,435210],[453120],[1,11,110,10]⟩,⟨1,[543210,453120],[],[1,10]⟩]⟩,
  ⟨[120543,354021,435021],[⟨0,[543210,120543,354021,201354,201435,435102],[453120,354210],[1,10,11,101,102,111,100,
     1112]⟩,⟨3,[543210,354210,345120],[453120],[1,11,110,10]⟩,⟨1,[543210,453120],[],[1,10]⟩]⟩,
  ⟨[210543,354021,435021],[⟨0,[543210,210543,354021,21354,21435,435102],[354210],[1,10,11,101,102,111,1112]⟩,⟨3,
     [543210,354210,435210],[],[1,10,100]⟩]⟩,
  ⟨[210543,453120,354021],[⟨0,[543210,210543,354021,21354,345012,12345],[453120],[1,10,12,102,121,1021,11]⟩,⟨1,[543210,
     453120],[],[1,10]⟩]⟩,
  ⟨[210543,354021],[⟨0,[543210,210543,354021,21354,435102,102435],[],[1,10,11,101,111,1011]⟩]⟩,
  ⟨[120453,354021],[⟨0,[543210,120453,354021,201534,12345,435102],[],[1,10,11,101,110,111]⟩]⟩]

def base : Start := ⟨354021,⟨[354021],[⟨0,[543210,354021,435102],[],[1,10,100]⟩]⟩,[354210,453120,453201,210543,435210,
     534012,102435,21354,120345,435021]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem validBook : bookOK 6 reps := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem validBase : base.check 6 3 := by decide +kernel

def prev0 : List L := []

-- R has order 60 and index 2 in its normalizer, with representatives 0 to 1.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node0 : Node :=
  ⟨⟨[354021,301452],[⟨0,[543210,354021,301452,130245,125034,241053],[412530,234510],[1,10,11,101,111,1010,110,101001]⟩,
     ⟨1,[543210,412530,135420,315240,324150],[234510],[1,10,100,101,1000,11]⟩,⟨2,[543210,234510],[],[1,10]⟩]⟩,
   [425310,453120,534201,352410,12345,410352,450213,215304,35214,342105],
   b [b [b [b [b [b [old],b [j 101 1 [12,10]]],12122,11112],130,100,100],110,130,100,100],120,110,130,100,100],
   b [b [b [b [b [b [e],b [e]],b [1471063,1291013],11112],130,100,100],110,130,100,100],120,110,130,100,100],
   ⟨[430521,24531],[10001010,1111101,11100,10001110,1000,11111,10110,1011110,10001011,1001010],[543210,425310],[[1,0],
     [1,0]]⟩,
   [
 ⟨[425310],mark 0,[0,0]⟩,
 ⟨[],mark 1,[0,m 0 1 [10]]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify0 : checkNode 6 3 reps base prev0 node0 := by decide +kernel

def prev1 := extend prev0 node0

-- R has order 12 and index 4 in its normalizer, with representatives 2 to 6.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node1 : Node :=
  ⟨⟨[354021,24351],[⟨0,[543210,354021,435102,402135,240513,51324],[213540],[1,10,100,101,1001,10010,1011]⟩,⟨1,[543210,
     213540],[],[1,10]⟩]⟩,
   [243510,453120,534201,210543,405132,531204,12345,342015,135402,54321],
   b [b [b [b [b [b [old],b [j 101 1 [12,10]]],12122,11112],b [b [b [up 0 542310 [10,102200]],b [10102]],b [102,100],
     100],12122,100],110,b [112,110,1100,100],1100,100],120,110,130,120,100],
   b [b [b [b [b [b [e],b [e]],b [b [126162],b [e]],11112],b [124142,b [15192,100],100],12122,100],110,b [112,110,1100,
     100],1100,100],120,110,130,120,100],
   ⟨[54321,153420],[101100,1000010,11110,1000,1101,100010,110110,100001,111101,10],[543210,243510,453120,153420],[[1,0,
     3,2],[3,2,1,0]]⟩,
   [
 ⟨[243510,453120],mark 2,[0,0,0,0]⟩,
 ⟨[243510],mark 3,[0,0,m 0 1 [11,10],m 0 1 [11,110]]⟩,
 ⟨[453120],mark 4,[0,m 0 1 [10,11],0,m 0 1 [101,11]]⟩,
 ⟨[153420],mark 5,[0,m 0 1 [10,101],m 0 1 [110,10],0]⟩,
 ⟨[],mark 6,[0,m 1 1 [10],m 2 1 [10],m 3 1 [10]]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify1 : checkNode 6 3 reps base prev1 node1 := by decide +kernel

def prev2 := extend prev1 node1

-- R has order 9 and index 8 in its normalizer, with representatives 7 to 10.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node2 : Node :=
  ⟨⟨[354021,435021],[⟨0,[543210,354021,435102],[354210],[1,10,100,1001]⟩,⟨3,[543210,354210,435210],[],[1,10,100]⟩]⟩,
   [453210,534210,543120,543201,210543,12345,435021,210345,102453,345102],
   b [b [b [b [b [b [old],100],110,100],b [b [b [j 112 1 [10,10]],100],b [102,b [10102]],100],110,100],120,b [112,120,
     14122,100],110,100],130,120,140,110,100],
   b [b [b [b [b [b [e],100],110,100],b [b [b [e],100],b [112,b [102]],100],110,100],120,b [122,120,14132,100],110,
     100],130,120,140,110,100],
   ⟨[354120,21543],[110111,111101,1000,111110,1001,101011,1000011,11101,101,1101],[543210,453210,543120,453120,210543,
     120543,210453,120453],[[2,3,0,1,5,4,7,6],[4,5,6,7,0,1,2,3]]⟩,
   [
 ⟨[210543,453210],mark 7,[0,0,0,0,0,0,0,0]⟩,
 ⟨[210543,453120],mark 8,[0,m 0 1 [11,10],m 0 1 [11,102],0,0,m 0 1 [11,101],m 0 1 [11,110],0]⟩,
 ⟨[120543],mark 9,[0,m 0 1 [101,10],m 0 14 [110,10],0,m 0 1 [10,110],0,0,m 0 10 [10,101]]⟩,
 ⟨[210543],mark 10,[0,m 0 1 [11,10],m 0 14 [11,10],m 1 1 [11,10],0,m 0 1 [11,101],m 0 1 [11,110],m 1 1 [11,101]]⟩,
 ⟨[],reach 0 3 [0,1,2],[0,0,0,0,m 3 1 [10],m 2 1 [10],m 2 10 [10],m 3 10 [10]]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify2 : checkNode 6 3 reps base prev2 node2 := by decide +kernel

def prev3 := extend prev2 node2

-- R has order 3 and index 12 in its normalizer, with representatives 11 to 13.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node3 : Node :=
  ⟨⟨[354021],[⟨0,[543210,354021,435102],[],[1,10,100]⟩]⟩,
   [354210,453120,453201,210543,435210,534012,102435,21354,120345,435021],
   b [b [b [b [b [b [old],b [up 2 453210 [10,11]]],140,100],b [b [b [up 1 432510 [10,11]],b [up 0 342510 [10,101100]]],
     b [102,b [142]],12122],140,100],110,b [112,110,13122,110],140,100],120,110,130,130,100],
   b [b [b [b [b [b [e],b [e]],140,100],b [b [b [e],b [e]],b [102,b [142]],12122],140,100],110,b [112,110,13122,110],
     140,100],120,110,130,130,100],
   ⟨[21543,201453],[11001,10010,1000111,100011,10110,10111,1011,101001,1001,111],[543210,354210,435210,453120,534120,
     345120,210543,21543,102543,120453,201453,12453],[[7,8,6,10,11,9,2,0,1,5,3,4],[10,9,11,7,6,8,5,4,3,2,1,0]]⟩,
   [
 ⟨[210543,453120],mark 11,[0,103,1003,0,1032,1023,0,1013,10001,0,100,100]⟩,
 ⟨[210543],mark 12,[0,102,1002,m 0 1 [11,10],10101,10101,0,1012,10001,m 0 1 [11,101],100,100]⟩,
 ⟨[120453],mark 13,[0,102,1002,m 0 1 [101,10],m 0 10 [1021,10],m 0 14 [1012,10],m 0 1 [10,101],m 0 14 [102,101],
     m 0 10 [1000,101],0,100,100]⟩,
 ⟨[],reach 0 3 [0,1,2],[0,0,0,0,0,0,m 1 1 [10],m 1 14 [101],m 1 10 [1000],m 2 1 [10],100,100]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify3 : checkNode 6 3 reps base prev3 node3 := by decide +kernel

def prev4 := extend prev3 node3

set_option maxHeartbeats 1000000 in
theorem value : a 6 = 16 := by
  let : Fact (6 ≤ 10) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h0 : Known 6 reps prev0 := initial _ _
  have h1 : Known 6 reps prev1 := add_node validBook validBase h0 verify0
  have h2 : Known 6 reps prev2 := add_node validBook validBase h1 verify1
  have h3 : Known 6 reps prev3 := add_node validBook validBase h2 verify2
  have h4 : Known 6 reps prev4 := add_node validBook validBase h3 verify3
  exact classify (n := 6) (p := 3) (ds := reps) (s := base) (prev := prev4)
    (by decide) (by decide) (Or.inr (by decide)) validBook validBase h4
    (List.mem_append_right _ List.mem_cons_self)

end D6

/-! ### Degree 8 -/

namespace D8

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def reps : Book := [
  ⟨[67452301,67305124,45670123,25634701],[⟨0,[76543210,67452301,67305124,45670123,76031542,76214035,54036217,45127306],
     [52367410,61725340],[1,10,11,12,101,110,112,1102,103,1132]⟩,⟨1,[76543210,61725340,21543760,14637520,42156730,
     64132570,23471650],[52367410,43275610],[1,11,110,111,1111,11110,11111,10,111001]⟩,⟨2,[76543210,52367410,43275610,
     26534710,75642310,42376510],[67453210,45673210],[1,10,11,101,111,1010,110,101100]⟩,⟨4,[76543210,67453210,45673210,
     54763210],[],[1,10,11,101]⟩]⟩,
  ⟨[56743210,67452301,67305124,15620473,45672301],[⟨0,[76543210,67452301,67305124,15620473,76031542,51264037,76214035,
     40375126],[54763210,71543260,23546710],[1,11,12,13,112,113,121,1131,114,1303,11232]⟩,⟨1,[76543210,71543260,
     51763240,21546730],[54763210,23546710,74563210],[1,11,110,112,10,12,110101]⟩,⟨2,[76543210,23546710,23764510],
     [54763210,76534210],[1,11,110,10,1121]⟩,⟨3,[76543210,76534210,54736210],[54763210,74563210],[1,11,110,10,110101]⟩,
     ⟨4,[76543210,54763210],[56743210],[1,10,101]⟩,⟨5,[76543210,56743210],[],[1,10]⟩]⟩,
  ⟨[67452301,67305124,15620473,45672301],[⟨0,[76543210,67452301,67305124,15620473,76031542,51264037,76214035,40375126],
     [54763210,51743260,23546710],[1,10,11,12,101,102,110,1020,103,10102,10121]⟩,⟨1,[76543210,51743260,71563240,
     51246730],[54763210,23546710,26534710],[1,11,110,112,10,12,110201]⟩,⟨2,[76543210,23546710,23764510],[54763210,
     74536210],[1,11,110,10,112]⟩,⟨3,[76543210,74536210,56734210],[54763210],[1,11,110,10]⟩,⟨4,[76543210,54763210],[],
     [1,10]⟩]⟩,
  ⟨[67452301,67305124,45670123,15620473],[⟨0,[76543210,67452301,67305124,45670123,76031542,51264037,76214035,40375126],
     [54213760,23546710],[1,10,11,12,101,103,110,1030,10102,10131]⟩,⟨1,[76543210,54213760,21763540,54716230],[23546710,
     56734210],[1,10,100,101,11,10010]⟩,⟨2,[76543210,23546710,24736510],[56734210],[1,10,101,11]⟩,⟨3,[76543210,
     56734210],[],[1,10]⟩]⟩,
  ⟨[67543210,67452301,67305124,45670123,12034675],[⟨0,[76543210,67452301,67305124,45670123,12034675,76031542,21306457,
     21307546],[67543210,12673540,21453670],[1,11,12,13,14,112,114,143,10,1214,11432]⟩,⟨1,[76543210,12673540,21453670,
     76123450,21453760,67543120],[67543210,54763210],[1,11,12,112,120,122,10,121]⟩,⟨4,[76543210,54763210,54673210,
     76453210],[67543210],[1,11,110,1101,10]⟩,⟨6,[76543210,67543210],[],[1,10]⟩]⟩,
  ⟨[67452301,67305124,45670123,12034675],[⟨0,[76543210,67452301,67305124,45670123,12034675,76031542,21306457,21307546],
     [12673540,21453670],[1,10,11,12,13,101,103,132,1103,10321]⟩,⟨1,[76543210,12673540,21453670,76123450,67543120,
     12453760],[54763210,67453210],[1,10,11,101,111,1010,110,101100]⟩,⟨4,[76543210,54763210,67453210,45673210],[],[1,
     10,11,101]⟩]⟩,
  ⟨[25476310,67452301,67305124,25634701],[⟨0,[76543210,67452301,67305124,76031542,52604137,76214035,52416073,43715026],
     [25476310,13526470],[1,11,12,112,120,121,123,1201,10,12102]⟩,⟨1,[76543210,13526470,16435720,15764230,73265140,
     14257360,17342650],[25476310],[1,11,110,1100,1101,11000,110000,10]⟩,⟨2,[76543210,25476310,34725610,67234510,
     52367410,43652710],[],[1,10,100,1000,10000,100000]⟩]⟩,
  ⟨[67452301,67305124,25634701],[⟨0,[76543210,67452301,67305124,76031542,76214035,52416073,25140637,25703146],
     [52367410,31462570],[1,10,11,101,110,112,1012,1102,102,101021]⟩,⟨1,[76543210,31462570,71624350,27615430,37156240,
     53174620,75132460],[52367410],[1,11,110,111,1101,1111,11010,10]⟩,⟨2,[76543210,52367410,34725610],[],[1,10,100]⟩]⟩,
  ⟨[73564210,67452301,67305124,45670123,32107654],[⟨0,[76543210,67452301,67305124,45670123,76031542,23016745,37405126,
     54036217],[73564210,23741560],[1,11,12,13,112,114,120,123,10,124]⟩,⟨1,[76543210,23741560,24761530,26731540],
     [73564210,54236710],[1,11,110,1100,10,1101]⟩,⟨2,[76543210,54236710,23764510],[73564210],[1,11,111,10]⟩,⟨3,
     [76543210,73564210,74536210],[],[1,10,100]⟩]⟩,
  ⟨[67452301,67305124,45670123,32107654],[⟨0,[76543210,67452301,67305124,45670123,76031542,23016745,54036217,32475106],
     [23741560,54213760],[1,10,11,12,101,103,112,1013,113,10102]⟩,⟨1,[76543210,23741560,51246730,73516240],[53264710],
     [1,10,100,101,1011]⟩,⟨2,[76543210,53264710,24736510],[],[1,10,100]⟩]⟩,
  ⟨[67543210,67452301,15620473,40271536],[⟨0,[76543210,67452301,15620473,40271536,51264037,4731562,23417605,23507614],
     [67543210,32146750,76143250],[1,11,12,13,112,121,132,1123,10,1132,1202]⟩,⟨2,[76543210,32146750,32147650,67542310],
     [67543210,76143250],[1,11,110,111,10,12]⟩,⟨1,[76543210,76143250],[67543210],[1,11,10]⟩,⟨6,[76543210,67543210],[],
     [1,10]⟩]⟩,
  ⟨[67452301,15620473,40271536],[⟨0,[76543210,67452301,15620473,40271536,51264037,4731562,23417605,23507614],[32146750,
     76142350],[1,10,11,12,101,110,121,1012,1021,10102]⟩,⟨2,[76543210,32146750,76142350,32547610],[67143250],[1,10,11,
     110,1001]⟩,⟨1,[76543210,67143250],[],[1,10]⟩]⟩,
  ⟨[67452301,67305124,15620473],[⟨0,[76543210,67452301,67305124,15620473,76031542,51264037,76214035,40375126],
     [51743260,23546710],[1,10,11,12,101,102,110,1020,10102,10121]⟩,⟨1,[76543210,51743260,51246730],[23546710],[1,10,
     101,11]⟩,⟨2,[76543210,23546710],[],[1,10]⟩]⟩,
  ⟨[57641320,67452301,45670123,12034675],[⟨0,[76543210,67452301,45670123,12034675,75463102,21306457,30215764,23014756],
     [57641320,46751320],[1,11,12,13,110,113,123,130,10,11303]⟩,⟨4,[76543210,46751320,47562130,56472130],[57641320],[1,
     11,110,111,10]⟩,⟨1,[76543210,57641320,65742130],[],[1,10,100]⟩]⟩,
  ⟨[67452301,45670123,12034675],[⟨0,[76543210,67452301,45670123,12034675,54761032,21306457,30215764,21307546],
     [67453210,45673210],[1,10,11,12,101,102,112,121,11202,101212]⟩,⟨4,[76543210,67453210,45673210,54763210],[],[1,10,
     11,101]⟩]⟩,
  ⟨[73546210,64571320,67452301,45670123,15620473,67102354],[⟨0,[76543210,67452301,45670123,67102354,46753102,51264037,
     76013245,45370126],[73546210,64571320],[1,12,13,15,121,124,125,130,10,11]⟩,⟨1,[76543210,64571320,47562130,
     47532160,76513240,64521370],[73546210,26543710],[1,11,111,1110,11101,111011,10,11011]⟩,⟨2,[76543210,26543710],
     [73546210],[1,11,10]⟩,⟨3,[76543210,73546210],[],[1,10]⟩]⟩,
  ⟨[62547310,43576120,67452301,45670123,15620473,67102354],[⟨0,[76543210,67452301,45670123,67102354,34751602,51264037,
     76013245,75340216],[62547310,43576120],[1,12,13,15,121,124,125,131,10,11]⟩,⟨1,[76543210,43576120,47562130,
     46523170,74531260,73516240],[62547310],[1,11,110,1100,1101,11001,10]⟩,⟨2,[76543210,62547310,23546710,37542610],[],
     [1,10,100,1000]⟩]⟩,
  ⟨[64571320,67452301,45670123,15620473,67102354],[⟨0,[76543210,67452301,45670123,67102354,46753102,51264037,76013245,
     52347016],[64571320,26513740],[1,11,12,14,110,113,114,1130,10,123]⟩,⟨1,[76543210,64571320,26513740,47562130,
     61524370,42537160],[23546710],[1,10,11,100,101,1010,10010]⟩,⟨2,[76543210,23546710],[],[1,10]⟩]⟩,
  ⟨[73546210,67452301,45670123,15620473,67102354],[⟨0,[76543210,67452301,45670123,67102354,54761032,51264037,76013245,
     45370126],[73546210,26513740,26543710],[1,11,12,14,112,113,114,120,10,123,1101]⟩,⟨1,[76543210,26513740],[73546210,
     26543710],[1,11,10,12]⟩,⟨2,[76543210,26543710],[73546210],[1,11,10]⟩,⟨3,[76543210,73546210],[],[1,10]⟩]⟩,
  ⟨[62547310,67452301,45670123,15620473,67102354],[⟨0,[76543210,67452301,45670123,67102354,54761032,51264037,76013245,
     51324076],[62547310,26513740],[1,11,12,14,112,113,114,1130,10,123]⟩,⟨2,[76543210,62547310,26513740,32517640],
     [73516240],[1,10,11,110,1001]⟩,⟨1,[76543210,73516240],[],[1,10]⟩]⟩,
  ⟨[67452301,45670123,15620473,67102354],[⟨0,[76543210,67452301,45670123,67102354,54761032,51264037,76013245,40375126],
     [26513740,73516240],[1,10,11,13,101,102,103,1020,112,10123]⟩,⟨1,[76543210,26513740],[23546710],[1,10,101]⟩,⟨2,
     [76543210,23546710],[],[1,10]⟩]⟩,
  ⟨[67452301,67305124,45670123],[⟨0,[76543210,67452301,67305124,45670123,76031542,76214035,54036217,45127306],
     [54213760],[1,10,11,12,101,110,112,1102,10102]⟩,⟨1,[76543210,54213760,21763540],[],[1,10,100]⟩]⟩,
  ⟨[13576420,67452301,45670123,15620473],[⟨0,[76543210,67452301,45670123,31754602,51264037,75310246,62157304,46023175],
     [13576420],[1,11,12,110,113,120,1100,1202,10]⟩,⟨1,[76543210,13576420,26513740,43526170],[],[1,10,100,1000]⟩]⟩,
  ⟨[67452301,45670123,15620473],[⟨0,[76543210,67452301,45670123,54761032,51264037,62157304,40375126,73046215],
     [26513740],[1,10,11,101,102,1012,1020,10120,112]⟩,⟨1,[76543210,26513740],[],[1,10]⟩]⟩,
  ⟨[23107654,57643210,67452301,45670123,45672301,54760123],[⟨0,[76543210,23107654,67452301,45670123,32016745,10234567,
     10235476,54761032],[57643210,67542310,54763210,67541230],[1,10,12,13,102,103,105,123,11,100,124,1010]⟩,⟨4,
     [76543210,54763210,64573210,74653210],[57643210,67542310,67541230],[1,12,120,1200,10,11,13]⟩,⟨1,[76543210,
     67541230,76541320],[57643210,67542310],[1,12,121,10,11]⟩,⟨5,[76543210,57643210,65743210],[67542310],[1,10,100,
     11]⟩,⟨2,[76543210,67542310],[],[1,10]⟩]⟩,
  ⟨[23107654,67452301,45670123,45672301,54760123],[⟨0,[76543210,23107654,67452301,45670123,32016745,10234567,10235476,
     54761032],[67542310,54763210],[1,10,11,12,101,102,104,112,100,113]⟩,⟨4,[76543210,54763210,54672310,76452310],
     [67542310],[1,11,110,1101,10]⟩,⟨2,[76543210,67542310],[],[1,10]⟩]⟩,
  ⟨[71564230,67452301,15620473],[⟨0,[76543210,67452301,15620473,51264037,35120674,4731562,40375126,24031765],
     [71564230],[1,11,12,112,120,121,1121,1201,10]⟩,⟨1,[76543210,71564230,73516240,74531260],[],[1,10,100,1000]⟩]⟩,
  ⟨[24561730,73516240,67452301,15620473],[⟨0,[76543210,67452301,15620473,37152604,51264037,45320176,4731562,26043715],
     [24561730,73516240],[1,12,13,121,123,131,132,1212,10,11]⟩,⟨1,[76543210,24561730,73516240,21534760],[],[1,10,11,
     101]⟩]⟩,
  ⟨[24561730,67452301,15620473],[⟨0,[76543210,67452301,15620473,51264037,4731562,40375126,32107654,23016745],
     [24561730],[1,11,12,112,121,1121,1212,11212,10]⟩,⟨1,[76543210,24561730],[],[1,10]⟩]⟩,
  ⟨[73516240,67452301,15620473],[⟨0,[76543210,67452301,15620473,37152604,51264037,45320176,4731562,26043715],
     [73516240],[1,11,12,110,112,120,121,1101,10]⟩,⟨1,[76543210,73516240],[],[1,10]⟩]⟩,
  ⟨[67452301,15620473],[⟨0,[76543210,67452301,15620473,51264037,4731562,40375126,32107654,23016745],[],[1,10,11,101,
     110,1010,1101,10101]⟩]⟩,
  ⟨[32765410,75461320,67452301,45670123,32107654],[⟨0,[76543210,67452301,45670123,32107654,57643102,23016745,1234567,
     54103276],[32765410,75461320],[1,12,13,14,121,124,134,140,10,11]⟩,⟨1,[76543210,75461320,37621540,74652130,
     53241760,36274150,52436170],[32765410],[1,11,110,111,1100,1110,11100,10]⟩,⟨2,[76543210,32765410,54327610],[],[1,
     10,100]⟩]⟩,
  ⟨[57136420,67452301,45670123,32107654],[⟨0,[76543210,67452301,45670123,32107654,75314602,23016745,31750246,1234567],
     [57136420],[1,11,12,13,110,113,120,123,10]⟩,⟨1,[76543210,57136420,15267340,21475630,42351760,34612570,63724150],
     [],[1,10,100,1000,10000,100000,1000000]⟩]⟩,
  ⟨[32765410,67452301,45670123,32107654],[⟨0,[76543210,67452301,45670123,32107654,54761032,23016745,1234567,54103276],
     [32765410],[1,11,12,13,112,113,123,130,10]⟩,⟨2,[76543210,32765410,54327610],[],[1,10,100]⟩]⟩,
  ⟨[67452301,45670123,32107654],[⟨0,[76543210,67452301,45670123,32107654,54761032,23016745,1234567,10325476],[],[1,10,
     11,12,101,102,112,1012]⟩]⟩,
  ⟨[12307654,47653210,67452301,45670123,45672301],[⟨0,[76543210,12307654,67452301,45670123,12304765,21034567,54761032,
     12305476],[47653210,56741230],[1,10,12,13,101,103,123,1011,11,100]⟩,⟨4,[76543210,47653210,54763210,45671230],
     [56741230],[1,10,100,101,11]⟩,⟨1,[76543210,56741230],[],[1,10]⟩]⟩,
  ⟨[23017654,56743210,67452301,45670123,45672301],[⟨0,[76543210,23017654,67452301,45670123,32106745,10324567,54761032,
     1235476],[56743210,54763210,76541230],[1,10,12,13,102,103,123,1023,11,124,10102]⟩,⟨1,[76543210,76541230],
     [56743210,54763210],[1,12,10,11]⟩,⟨4,[76543210,54763210],[56743210],[1,11,10]⟩,⟨5,[76543210,56743210],[],[1,
     10]⟩]⟩,
  ⟨[12307654,67452301,45670123,45672301],[⟨0,[76543210,12307654,67452301,45670123,3216745,21034567,54761032,30125476],
     [56741230,54763210],[1,10,11,12,101,102,112,1012,100,113]⟩,⟨1,[76543210,56741230],[54763210],[1,10,11]⟩,⟨4,
     [76543210,54763210],[],[1,10]⟩]⟩,
  ⟨[23017654,56741230,67452301,45670123,45672301],[⟨0,[76543210,23017654,67452301,45670123,32106745,10324567,54761032,
     1235476],[56741230,54763210],[1,10,12,13,102,103,123,1023,11,124]⟩,⟨1,[76543210,56741230],[54763210],[1,10,11]⟩,
     ⟨4,[76543210,54763210],[],[1,10]⟩]⟩,
  ⟨[3217654,67452301,45670123,45672301],[⟨0,[76543210,3217654,67452301,45670123,12306745,30124567,54761032,21035476],
     [54763210,56741230],[1,10,11,12,101,102,112,1012,113,1001]⟩,⟨1,[76543210,56741230],[54763210],[1,11,10]⟩,⟨4,
     [76543210,54763210],[],[1,10]⟩]⟩,
  ⟨[23017654,67452301,45670123,45672301],[⟨0,[76543210,23017654,67452301,45670123,32106745,10324567,54761032,1235476],
     [54763210],[1,10,11,12,101,102,112,1012,113]⟩,⟨4,[76543210,54763210],[],[1,10]⟩]⟩,
  ⟨[23017654,67452301,45670123],[⟨0,[76543210,23017654,67452301,45670123,32106745,10324567,54761032,1235476],[],[1,10,
     11,12,101,102,112,1012]⟩]⟩,
  ⟨[67541032,76321054,54231076,67452301],[⟨0,[76543210,67541032,76321054,54231076,67452301,76450123,67230145,54013267],
     [67325410,45237610],[1,10,11,12,13,103,113,120,101,102]⟩,⟨2,[76543210,67325410,45237610,54762310,23456710,
     32674510],[],[1,10,11,101,110,111]⟩]⟩,
  ⟨[45760132,76321054,67452301],[⟨0,[76543210,45760132,76321054,67452301,54671023,45013276,67230145,54102367],
     [23764510],[1,10,11,12,102,110,112,1102,101]⟩,⟨2,[76543210,23764510,54236710],[],[1,10,100]⟩]⟩,
  ⟨[67541032,23017654,67452301],[⟨0,[76543210,67541032,23017654,67452301,32015476,76450123,32106745,10235467],
     [54762310],[1,10,11,12,101,102,112,1010,11012]⟩,⟨2,[76543210,54762310],[],[1,10]⟩]⟩,
  ⟨[45760132,1327654,67453210,67452301],[⟨0,[76543210,45760132,1327654,67452301,23014576,54671023,1326745,23015467],
     [67453210],[1,10,11,13,101,103,112,1012,12]⟩,⟨4,[76543210,67453210],[],[1,10]⟩]⟩,
  ⟨[45760132,1327654,67452301],[⟨0,[76543210,45760132,1327654,67452301,23014576,54671023,10236745,32105467],[],[1,10,
     11,12,101,102,112,1012]⟩]⟩,
  ⟨[45760132,32016754,67452301],[⟨0,[76543210,45760132,32016754,67452301,10324567,54671023,1235476,23107645],[],[1,10,
     11,12,101,102,110,112]⟩]⟩]

def base : Start := ⟨67452301,⟨[67452301],[⟨0,[76543210,67452301],[],[1,10]⟩]⟩,[67543210,76453210,54763210,76542310,
     76325410,76543201,76541032,1234567,23456710,32105476]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem validBook : bookOK 8 reps := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem validBase : base.check 8 2 := by decide +kernel

def prev0 : List L := []

-- R has order 1344 and index 1 in its normalizer, with representative 0.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node0 : Node :=
  ⟨⟨[67452301,67305124,45670123,25634701],[⟨0,[76543210,67452301,67305124,45670123,76031542,76214035,54036217,
     45127306],[52367410,61725340],[1,10,11,12,101,110,112,1102,103,1132]⟩,⟨1,[76543210,61725340,21543760,14637520,
     42156730,64132570,23471650],[52367410,43275610],[1,11,110,111,1111,11110,11111,10,111001]⟩,⟨2,[76543210,52367410,
     43275610,26534710,75642310,42376510],[67453210,45673210],[1,10,11,101,111,1010,110,101100]⟩,⟨4,[76543210,67453210,
     45673210,54763210],[],[1,10,11,101]⟩]⟩,
   [67453210,54763210,75642310,36527410,67543120,75643201,1235476,12764305,52706143,71046532],
   b [b [b [b [b [b [b [b [old],10112],12132,b [b [old],101112]],100,110,100],b [b [b [b [j 10324 2 [104,12]],1661453],
     112142,16281463],126861363,15152,13132],100,110,100],120,130,100,110,100],140,120,130,100,110,100],150,140,120,
     130,100,110,100],
   b [b [b [b [b [b [b [b [e],b [e]],b [141271763,b [e]],14142],100,110,100],b [b [1756172,b [1131303,b [e]],14142],
     154312454,15152,13122],100,110,100],120,130,100,110,100],140,120,130,100,110,100],150,140,120,130,100,110,100],
   ⟨[15736420,6735421],[101000111,11011111,101110101,110001010,11111101,10000001,1000011100,101100010,101001100001,
     1101100001],[76543210],[[0],[0]]⟩,
   [
 ⟨[],mark 0,[0]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify0 : checkNode 8 2 reps base prev0 node0 := by decide +kernel

def prev1 := extend prev0 node0

-- R has order 720 and index 2 in its normalizer, with no listed representative.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node1 : Node :=
  ⟨⟨[23456701,32457601,67452301,1452367,12450673],[⟨0,[76543210,23456701,1452367,12450673,32541076,10547632],[67542310,
     32547610,17453620],[1,10,13,14,103,130,101,102,1043]⟩,⟨1,[76543210,17453620,16452730,13457260,12456370],[26547310,
     63452710],[1,12,120,121,1201,12012,12122]⟩,⟨2,[76543210,26547310,63452710,32547610],[73456210,67453210],[1,10,11,
     111,101,110]⟩,⟨3,[76543210,73456210,63547210],[67453210],[1,10,101,11]⟩,⟨4,[76543210,67453210],[],[1,10]⟩]⟩,
   [67543210,76453210,73546210,76542310,76543120,76543201,1452367,12456730,21540763,71542306],
   b [b [b [b [b [b [b [b [old],100],b [b [j 10235 2 [104,11]],b [102]],100],110,b [112,110,b [122,110]],100],
     b [b [b [b [16754182],100],132142,100],b [112,120,100],120,100],110,120,100],130,b [132,130,b [142,130,120,100],
     120,100],110,120,100],140,130,b [b [15162,130,b [b [14142,120,100],130,120,100],120,100],140,130,b [132,140,130,
     120,100],120,100],110,120,100],150,140,130,b [152,150,140,130,b [162,150,140,130,120,100],120,100],110,120,100],
   b [b [b [b [b [b [b [b [e],100],b [b [e],b [102]],100],110,b [112,110,b [b [e],110]],100],b [b [b [12122,100],
     b [b [1021203],102122],100],b [112,120,100],120,100],110,120,100],130,b [132,130,b [b [b [12122,100],120,100],130,
     120,100],120,100],110,120,100],140,130,b [142,140,130,b [132,140,130,120,100],120,100],110,120,100],150,140,130,
     b [152,150,140,130,b [142,150,140,130,120,100],120,100],110,120,100],
   ⟨[70456321,37546120],[100000101010,100000,101100011001,10000000001110,1111,10000001110000,110110011,1101001100,
     110101001100,101001000010],[76543210,67543210],[[1,0],[1,0]]⟩,
   [
 ⟨[],reach 4 0 [4,5],[0,0]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify1 : checkNode 8 2 reps base prev1 node1 := by decide +kernel

def prev2 := extend prev1 node1

-- R has order 576 and index 2 in its normalizer, with representatives 1 to 2.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node2 : Node :=
  ⟨⟨[67452301,67305124,15620473,45672301],[⟨0,[76543210,67452301,67305124,15620473,76031542,51264037,76214035,
     40375126],[54763210,51743260,23546710],[1,10,11,12,101,102,110,1020,103,10102,10121]⟩,⟨1,[76543210,51743260,
     71563240,51246730],[54763210,23546710,26534710],[1,11,110,112,10,12,110201]⟩,⟨2,[76543210,23546710,23764510],
     [54763210,74536210],[1,11,110,10,112]⟩,⟨3,[76543210,74536210,56734210],[54763210],[1,11,110,10]⟩,⟨4,[76543210,
     54763210],[],[1,10]⟩]⟩,
   [56743210,74563210,76534210,76243510,76541230,67452301,1234567,21536740,35107624,6713542],
   b [b [b [b [b [b [b [b [old],12351453],b [b [j 11243 1 [101,12]],100],100],151353,110,100],120,b [b [b [b [1013182],
     151453],110,1031343],120,110,b [112,120,110]],110,100],15152,120,130,110,100],b [b [b [b [181643,b [b [old],100],
     100],15162,110,100],120,1057162,110,100],140,120,b [132,140,120,110,b [142,140,120,110]],110,100],140,120,130,110,
     100],150,1380,140,120,130,110,100],
   b [b [b [b [b [b [b [b [e],b [e]],b [b [10102],100],100],b [b [11112,b [e]],110,105152],110,100],120,b [122,120,110,
     b [b [112,110],120,110]],110,100],b [b [1251353,1046071593,110,100],125152,130,110,100],120,130,110,100],
     b [14761453,140,120,b [142,140,120,110,b [122,140,120,110]],110,100],140,120,130,110,100],150,1380,140,120,130,
     110,100],
   ⟨[21764530,47605321],[1000101011,1010110001,110001001111,1010101100,101101101010,101110101,111011101,111110110,
     1010011110,100110101],[76543210,56743210],[[1,0],[1,0]]⟩,
   [
 ⟨[56743210],mark 1,[0,0]⟩,
 ⟨[],mark 2,[0,m 0 1 [10]]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify2 : checkNode 8 2 reps base prev2 node2 := by decide +kernel

def prev3 := extend prev2 node2

-- R has order 192 and index 1 in its normalizer, with representative 3.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node3 : Node :=
  ⟨⟨[67452301,67305124,45670123,15620473],[⟨0,[76543210,67452301,67305124,45670123,76031542,51264037,76214035,
     40375126],[54213760,23546710],[1,10,11,12,101,103,110,1030,10102,10131]⟩,⟨1,[76543210,54213760,21763540,54716230],
     [23546710,56734210],[1,10,100,101,11,10010]⟩,⟨2,[76543210,23546710,24736510],[56734210],[1,10,101,11]⟩,⟨3,
     [76543210,56734210],[],[1,10]⟩]⟩,
   [56734210,74263510,74561230,67452301,1234567,15620473,53716042,60425371,21763540,26531047],
   b [b [b [b [b [b [b [b [old],1311354],b [b [j 102134 2 [102,10]],10601163],b [b [up 2 56731240 [14,10,12,1121]],
     10131453]],131353,1060162,1060162],100,b [b [b [b [101182],131453],11132,b [b [up 0 37265140 [113,10,13414,
     101210]],11132]],b [112,b [122,10131453],1011343],11132,b [112,112,112]],b [b [131453,111343,b [b [old],131453]],
     100,11031353,100],100],13152,100,110,110,100],b [b [b [b [1051643,b [b [old],1323152],1323152],13162,12132,
     1323152],100,1132162,b [b [b [b [old],10112],12142,181132],100,1252162,100],100],120,100,b [132,120,1730,120,
     b [142,120,1730,120]],120,100],120,100,110,110,100],130,160,120,100,110,110,100],
   b [b [b [b [b [b [b [b [e],b [e]],b [b [10102],b [e]],b [14521503,b [e]]],b [b [12122,b [e]],b [b [1321233],b [e]],
     b [b [e],12122]],b [13132,13132,b [b [e],12122]],132313234],100,b [102,102,b [b [126162,b [e]],b [126162,b [e]],
     1971793],b [b [b [e],b [e]],b [b [e],b [e]],b [1401503,1401503]]],b [102,100,102,100],100],b [b [1031133,10141653,
     11031133,10841653],103132,110,110,b [102,102,110,110]],100,110,110,100],b [12061233,120,100,b [122,120,1730,120,
     b [102,120,1730,120]],120,100],120,100,110,110,100],130,160,120,100,110,110,100],
   ⟨[47625301,54716230],[10010011,110011,1100100,1010011,101000100,10000101,1101110,1001000,11100,100110110],
     [76543210],[[0],[0]]⟩,
   [
 ⟨[],mark 3,[0]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify3 : checkNode 8 2 reps base prev3 node3 := by decide +kernel

def prev4 := extend prev3 node3

-- R has order 192 and index 2 in its normalizer, with representatives 4 to 5.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node4 : Node :=
  ⟨⟨[67452301,67305124,45670123,12034675],[⟨0,[76543210,67452301,67305124,45670123,12034675,76031542,21306457,
     21307546],[12673540,21453670],[1,10,11,12,13,101,103,132,1103,10321]⟩,⟨1,[76543210,12673540,21453670,76123450,
     67543120,12453760],[54763210,67453210],[1,10,11,101,111,1010,110,101100]⟩,⟨4,[76543210,54763210,67453210,
     45673210],[],[1,10,11,101]⟩]⟩,
   [67543210,76453210,54763210,76543120,76213540,76542301,3126457,45670123,21540763,67034215],
   b [b [b [b [b [b [b [b [old],100],b [b [old],12112],100],110,120,100],b [b [b [b [j 103214 2 [101,13]],100],
     b [b [up 0 36527140 [1021302,10,11302413,110241]],1251453],100],1027911794,b [112,112,b [122,122]],100],110,120,
     100],15152,b [132,132,b [142,142,b [112,112,b [122,122]],100],b [142,142,1267162,12132],100],110,120,100],130,
     b [b [b [b [b [b [old],100],18971643,100],110,120,100],154162,110,120,100],130,140,110,120,100],140,110,120,100],
     150,130,150,140,110,120,100],
   b [b [b [b [b [b [b [b [e],100],b [b [e],12112],100],110,120,100],b [b [b [b [1461463],100],b [b [e],101712794],
     100],1027911274,b [112,112,1292192],100],110,120,100],b [b [b [14142,b [b [e],12112],100],110,120,100],
     b [b [b [b [1376182],100],b [b [e],1015712794],100],124813534,b [112,112,124142],100],110,120,100],b [15152,15152,
     14132,b [13541793,125152,14132,125152],100],110,120,100],130,b [132,130,140,110,120,100],140,110,120,100],150,130,
     150,140,110,120,100],
   ⟨[3762541,12763540],[10111000,10011100,100000100,10001110,100000010,1111110,111011101,10100,100011011101,
     1100101100],[76543210,67543210],[[1,0],[1,0]]⟩,
   [
 ⟨[67543210],mark 4,[0,0]⟩,
 ⟨[],mark 5,[0,m 0 1 [10]]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify4 : checkNode 8 2 reps base prev4 node4 := by decide +kernel

def prev5 := extend prev4 node4

-- R has order 168 and index 2 in its normalizer, with representatives 6 to 7.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node5 : Node :=
  ⟨⟨[67452301,67305124,25634701],[⟨0,[76543210,67452301,67305124,76031542,76214035,52416073,25140637,25703146],
     [52367410,31462570],[1,10,11,101,110,112,1012,1102,102,101021]⟩,⟨1,[76543210,31462570,71624350,27615430,37156240,
     53174620,75132460],[52367410],[1,11,110,111,1101,1111,11010,10]⟩,⟨2,[76543210,52367410,34725610],[],[1,10,100]⟩]⟩,
   [25476310,35647120,34567201,43652710,41702635,61425037,41056372,23405671,41523706,1657234],
   b [b [b [b [b [b [b [b [old],100011344],b [b [up 0 72615340 [10132301,10,1012013,12]],118710794],
     b [b [up 0 67543120 [103123213,12,13123213,113231]],100161163]],1201353,10016162,10016162],
     b [b [b [b [j 1013023 2 [102,1030]],1253162],13142,1253162],10021353,b [112,112,b [122,122]],1253162],
     b [b [11813464,13142,13142],1000132,12152,1000132],133132,10132],130,1000,100,100,100],110,130,1000,100,100,100],
     120,110,130,140,100,100,100],
   b [b [b [b [b [b [b [b [e],b [e]],b [b [12451263],b [e]],125312534],b [b [1211123,b [e]],b [b [1311103],1941783],
     b [1211123,1211123]],117916924,169211794],b [b [b [1331003,100102],11261043,b [147142,b [e]]],b [13441573,
     11261043,b [13811843,11691953]],1521193,b [10021203,10021203,11261043]],1121213,10941103,b [1451193,10641193,
     b [1561043,14281043,1921043],1481193]],130,1000,100,100,100],110,130,1000,100,100,100],120,110,130,140,100,100,
     100],
   ⟨[4675321,57036421],[11011110,1011100000,1000001110,111001,110111001,11100000,10110000,1110100111,10001,101001111],
     [76543210,25476310],[[1,0],[1,0]]⟩,
   [
 ⟨[25476310],mark 6,[0,0]⟩,
 ⟨[],mark 7,[0,m 0 1 [10]]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify5 : checkNode 8 2 reps base prev5 node5 := by decide +kernel

def prev6 := extend prev5 node5

-- R has order 120 and index 2 in its normalizer, with no listed representative.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node6 : Node :=
  ⟨⟨[32457601,67452301,1452367,12450673],[⟨0,[76543210,32457601,1452367,12450673,23540176,3541762],[23546710,71456320],
     [1,10,12,13,102,131,101,1032]⟩,⟨1,[76543210,71456320,21453670,72541630,27541360],[37452610],[1,11,110,111,1110,
     11101]⟩,⟨2,[76543210,37452610,23546710,62457310],[],[1,10,100,1000]⟩]⟩,
   [76453210,62547310,67543120,73546201,37542610,1452367,61540372,67540213,30456217,26451073],
   b [b [b [b [b [b [b [b [old],1094162],b [b [j 10124 2 [103,11]],b [102]],1094162],100,b [112,100,b [122,100]],
     194162],b [b [b [b [111182],10311453],b [b [j 101342 2 [101,13]],b [102]],14142],b [112,13152,b [122,13152]],
     13152,b [112,112,112]],100,11132,b [b [14142,100,b [b [up 1 27546130 [1131,1040,123423,101301,11]],100]],b [112,
     b [122,111132],111132],100,111132]],140,b [132,140,b [142,140,110,110],110,110],100,110,110],120,140,b [b [13162,
     140,b [b [12142,11112,121142],140,110,110],110,110],120,140,b [132,120,140,110,110],110,110],100,110,110],130,120,
     140,b [152,130,120,140,b [162,130,120,140,110,110],110,110],100,110,110],
   b [b [b [b [b [b [b [b [e],b [e]],b [b [e],b [e]],12122],100,b [102,100,b [b [e],100]],12122],b [b [b [13132,
     b [18182]],b [b [10231323],b [e]],12122],b [102,b [1741563,1161673],12122],b [102,102,b [17410564,103132]],12122],
     100,b [b [b [13132,12111123],100,b [13132,100]],b [102,b [16651173,12111123],10821273],100,1821273],12122],140,
     b [112,140,b [b [b [13132,113132],11102,b [131132,111102]],140,110,110],110,110],100,110,110],120,140,b [122,120,
     140,b [112,120,140,110,110],110,110],100,110,110],130,120,140,b [132,130,120,140,b [122,130,120,140,110,110],110,
     110],100,110,110],
   ⟨[13457620,63540721],[100000,10011001,111101011,1100100,110011,100000111,101001110,100001100,110000110,101100],
     [76543210,76453210],[[1,0],[1,0]]⟩,
   [
 ⟨[],reach 4 0 [4,5],[0,0]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify6 : checkNode 8 2 reps base prev6 node6 := by decide +kernel

def prev7 := extend prev6 node6

-- R has order 96 and index 6 in its normalizer, with representatives 8 to 9.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node7 : Node :=
  ⟨⟨[67452301,67305124,45670123,32107654],[⟨0,[76543210,67452301,67305124,45670123,76031542,23016745,54036217,
     32475106],[23741560,54213760],[1,10,11,12,101,103,112,1013,113,10102]⟩,⟨1,[76543210,23741560,51246730,73516240],
     [53264710],[1,10,100,101,1011]⟩,⟨2,[76543210,53264710,24736510],[],[1,10,100]⟩]⟩,
   [54763210,56734210,26743510,56741230,67452301,56243710,30127456,6534217,12450673,71534260],
   b [b [b [b [b [b [b [b [old],11241453],b [b [up 0 72615340 [1021420,10,1023420,12]],10112],
     b [b [up 3 26541730 [1020,14,132423,10]],11411453]],141353,100,100],110,b [b [b [b [105182],141453],101112,
     121343],1100,1010,b [112,1100,1010]],100,100],14152,110,150,100,100],b [b [b [b [10361643,b [b [old],10112],
     13132],14162,100,100],110,196162,100,100],130,110,b [132,1030,190,190,b [142,1030,190,190]],100,100],130,110,150,
     100,100],140,1260,130,110,140,100,100],
   b [b [b [b [b [b [b [b [e],b [e]],b [b [11112],b [e]],b [1241143,b [e]]],b [b [10102,b [e]],b [102,b [e]],104142],
     100,100],110,b [112,1100,1010,b [b [102,102],1100,1010]],100,100],b [b [1451243,1237512824,100,100],145142,150,
     100,100],110,150,100,100],b [14831343,130,110,b [132,1030,190,190,b [112,1030,190,190]],100,100],130,110,150,100,
     100],140,1260,130,110,140,100,100],
   ⟨[24761530,47625301,62475301],[11121,11200,10000,101002,1200,100,10010202,11110222,1020,122011],[76543210,54763210,
     56734210,73564210,74536210,53746210],[[3,2,5,4,0,1],[2,3,0,1,5,4],[3,2,5,4,0,1]]⟩,
   [
 ⟨[73564210],mark 8,[0,102,1013,0,0,103]⟩,
 ⟨[],mark 9,[0,101,10232,m 0 1 [10],m 0 1 [100],102]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify7 : checkNode 8 2 reps base prev7 node7 := by decide +kernel

def prev8 := extend prev7 node7

-- R has order 64 and index 2 in its normalizer, with representatives 10 to 11.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node8 : Node :=
  ⟨⟨[67452301,15620473,40271536],[⟨0,[76543210,67452301,15620473,40271536,51264037,4731562,23417605,23507614],
     [32146750,76142350],[1,10,11,12,101,110,121,1012,1021,10102]⟩,⟨2,[76543210,32146750,76142350,32547610],[67143250],
     [1,10,11,110,1001]⟩,⟨1,[76543210,67143250],[],[1,10]⟩]⟩,
   [67543210,76542310,32547610,76143250,76453201,51734062,4261537,32506714,40631572,76012345],
   b [b [b [b [b [b [b [b [old],100],b [b [j 10213 2 [102,10]],b [102]],100],14152,b [112,112,b [122,122]],100],
     b [b [b [b [102182],100],b [b [up 0 75623140 [1323,10,12,10201020]],1151134645],100],b [112,b [122,124113455],
     100],b [112,112,12142],100],14152,b [b [11142,11142,b [b [old],14152]],15162,14152,12132],100],110,b [132,110,
     b [142,110,120,100],120,100],14152,120,100],b [b [b [b [1371643,b [b [up 3 63751420 [112321,10,13,1020]],
     15113455],100],114162,b [112,112,b [122,122]],100],143162,b [b [b [b [up 4 76235410 [11,10,1313,12]],100],1151643,
     100],b [112,1513454,100],b [112,112,b [122,122]],100],b [b [b [b [old],1511354],131343,10151643],151353,124162,
     124162],100],b [132,b [142,130,1151162,100],130,115162,100],15152,130,15152,100],110,b [b [14162,110,
     b [b [b [b [old],100],151643,100],110,120,100],120,100],b [132,b [142,130,15162,100],130,15162,100],110,130,120,
     100],130,120,100],140,150,110,150,130,120,100],
   b [b [b [b [b [b [b [b [e],100],b [b [e],b [102]],100],b [b [b [e],100],b [b [e],b [102]],100],b [14142,14142,
     b [b [e],104142]],100],b [b [b [1451253,100],b [b [e],11511493],100],b [b [b [12122],100],b [b [e],b [102]],100],
     b [b [b [e],1151192],b [b [176182],10451253],b [b [e],b [102]]],100],14142,b [b [b [b [1021123],105152],
     b [b [176182],105152],b [b [e],1241143]],b [14142,b [181513,12112],12112],b [14142,b [b [e],12112],12112],12112],
     100],110,b [112,110,b [b [b [12122,100],198192,100],110,120,100],120,100],14142,120,100],b [b [b [b [13132,
     b [b [16162],10151513],100],b [137192,b [143152,182192],100],118172,100],b [b [13132,18192,100],b [b [b [e],100],
     b [b [e],12132],100],118172,100],b [b [b [b [e],100],18192,100],b [b [b [e],100],b [15681603,12132],100],118172,
     100],b [b [b [b [e],151143],13132,102132],b [b [1821593,1024152],13132,102132],10761933,116172],100],b [112,
     b [1431273,130,118172,100],130,151143,100],15142,130,15142,100],110,b [b [b [115172,19172,18172,100],110,b [15172,
     110,120,100],120,100],b [112,b [143172,130,18172,100],130,b [143172,115172,130,12112],100],110,130,120,100],130,
     120,100],140,150,110,150,130,120,100],
   ⟨[4735162,23547610,23147650],[1011201,1000120,10000020,11112,111200,11110,1201200,100002,1120,120120],[76543210,
     67543210],[[1,0],[1,0],[0,1]]⟩,
   [
 ⟨[67543210],mark 10,[0,0]⟩,
 ⟨[],mark 11,[0,m 0 1 [10]]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify8 : checkNode 8 2 reps base prev8 node8 := by decide +kernel

def prev9 := extend prev8 node8

-- R has order 48 and index 1 in its normalizer, with representative 12.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node9 : Node :=
  ⟨⟨[67452301,67305124,15620473],[⟨0,[76543210,67452301,67305124,15620473,76031542,51264037,76214035,40375126],
     [51743260,23546710],[1,10,11,12,101,102,110,1020,10102,10121]⟩,⟨1,[76543210,51743260,51246730],[23546710],[1,10,
     101,11]⟩,⟨2,[76543210,23546710],[],[1,10]⟩]⟩,
   [23546710,76241530,67452301,15602374,15370426,4536712,67102354,40652371,51036742,40172356],
   b [b [b [b [b [b [b [b [old],1211354],b [b [j 1031323 2 [103,10]],b [102]],b [b [up 2 56731240 [13,10,12,1121]],
     13134645]],121353,b [112,112,b [122,122]],121353],b [b [b [b [10182],121453],b [b [up 0 75623140 [1123231,10,13,
     10301030]],b [102]],b [b [up 3 73516240 [1313,10,101210,1131]],140134645]],11611794,b [112,112,101343],11611794],
     b [b [b [b [10182],121453],b [b [10182],b [102]],b [b [up 0 37265140 [12102012,10,1021031201,101210]],14217874]],
     b [112,b [122,102113455],101343],b [112,112,101343],b [112,112,112]],b [b [121453,121453,b [b [old],121453]],
     118162,1021353,118162],b [b [121453,121453,b [b [up 4 76432150 [1012013,10313,101201,10]],121453]],b [112,b [122,
     10132],10132],b [112,112,10132],10132]],12152,b [132,132,b [142,142,100,100],100,100],12152,100,100],
     b [b [b [b [1061643,b [b [up 3 76543210 [11,12,101,13]],118113455],131643],12162,b [112,112,b [122,122]],12162],
     105152,b [b [b [b [up 4 76235410 [11,10,12032,13]],1617874],1361343,141643],105152,b [112,112,b [122,122]],b [112,
     112,112]],b [b [b [b [old],136132],1091643,136132],105152,102162,136132],135162],b [132,b [142,159162,1360,1360],
     109162,1360,1360],105152,b [132,132,132,136132,b [142,142,142,136132]],1360,1360],110,b [b [12162,12162,
     b [b [b [b [old],121163],1361343,1031453],12162,100,100],100,100],103152,110,110,100,100],110,100,100],120,1030,
     110,130,110,100,100],
   b [b [b [b [b [b [b [b [e],b [e]],b [b [e],b [e]],b [b [e],b [e]]],b [b [b [134152],b [e]],b [b [e],b [e]],b [b [e],
     b [171143]]],b [12122,12122,b [b [e],b [e]]],b [12122,12122,b [b [e],b [e]]]],b [b [b [1041043,b [e]],b [b [e],
     b [e]],b [b [e],b [e]]],b [b [b [10102],b [1581063]],b [b [e],b [e]],b [b [e],b [e]]],b [b [b [151343],b [e]],
     1461083,b [b [e],b [e]]],b [b [b [e],1361363],b [111103,1041043],b [b [e],b [e]]]],b [1051053,1051053,
     b [b [103142,b [e]],b [b [134152],b [e]],1041163],b [b [b [e],b [e]],b [b [e],b [e]],b [b [e],b [1211173]]]],
     b [1051053,1051053,1051053,b [b [1161043,b [e]],102122,101112]],b [1051053,1051053,1051053,1051053]],
     b [b [b [b [1021023,b [e]],b [123192,b [e]],b [b [e],1021023]],b [126162,123162,b [b [123132],1021023]],b [12122,
     12122,b [b [e],b [e]]],b [12122,12122,b [b [e],158142]]],b [b [b [138192,1421043],b [1461063,b [e]],b [b [e],
     1021023]],b [b [153192,142142],1091083,b [b [109182],1021023]],b [153162,138162,b [b [138132],b [102]]],
     b [1031593,141083,b [b [e],158142]]],b [b [143162,146162,b [131093,1021023]],b [b [1021023,115142],1381433,
     b [b [181403],1021023]],b [b [1531063,b [e]],b [143192,151192],b [b [e],b [102]]],b [b [1031093,1021023],151162,
     1421163]],102122,b [b [1029162,b [161093,1021023],b [b [e],1461063]],b [103162,b [b [e],1021023],102122],
     b [b [103192,1021023],144162,102122],b [b [103192,b [e]],102122,102122]]],b [12122,12122,b [1431163,b [b [104192,
     129142],102122,14162],100,100],100,100],b [12122,12122,b [b [b [19142,115192],118162,1291433],b [b [19142,
     1021023],102122,140162],100,100],100,100],100,100],b [121152,b [112,b [b [1061383,b [158142,142142],135162],
     109182,1360,1360],b [b [1441383,101112,135162],b [b [1181023,142142],101112,13162],b [b [b [e],142142],138162,
     1091083],14182],1360,1360],103152,b [112,11112,105122,101112,b [1261053,158182,144182,18182]],1360,1360],110,
     b [121152,105152,110,110,100,100],110,100,100],120,1030,110,130,110,100,100],
   ⟨[67350421,40357621],[10111,11011,110110,1010,111100,1001100,1000,110111,110,1001],[76543210],[[0],[0]]⟩,
   [
 ⟨[],mark 12,[0]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify9 : checkNode 8 2 reps base prev9 node9 := by decide +kernel

def prev10 := extend prev9 node9

-- R has order 48 and index 2 in its normalizer, with no listed representative.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node10 : Node :=
  ⟨⟨[10452376,67452301,1452367,12450673],[⟨0,[76543210,10452376,67452301,1452367,12450673,73546012],[76452310,
     36451720],[1,10,11,12,13,103,1012,1132]⟩,⟨1,[76543210,36451720,26541730,16542370],[76452310],[1,11,110,111,10]⟩,
     ⟨2,[76543210,76452310],[],[1,10]⟩]⟩,
   [76453210,76542310,36547120,67543201,10452376,7452361,2547163,21456037,72456013,62541703],
   b [b [b [b [b [b [b [b [old],13152],b [b [j 10124 2 [1013,1010]],b [102]],13152],100,b [112,100,b [122,100]],13152],
     b [b [b [b [up 4 43672150 [123423,13,1040,10]],13152],b [b [up 0 62751340 [13024203,10,10204020,10402040]],
     b [102]],13152],b [112,b [122,b [102]],13152],b [112,112,b [122,122]],13152],100,b [b [11142,100,
     b [b [up 1 72546130 [1030,123423,11034301,13,110301]],100]],b [112,b [122,16810794],1681793],100,16811794],13152],
     110,b [132,110,b [142,110,b [112,110,b [122,110]],13152],b [142,110,b [112,110,b [122,110]],b [112,110,112]],
     13152],100,b [132,110,132,100,b [142,110,142,100]],13152],120,110,b [b [13162,110,b [b [b [b [152172],103162],
     10321463,12142],110,b [112,110,141643],103162],132162,b [b [b [b [up 4 23547610 [12,10,1014023,10242]],b [102]],
     12142,12142],110,b [112,110,b [122,110]],b [112,110,112]]],120,110,b [132,120,110,b [142,120,110,120],120],b [132,
     120,110,132,120],120],100,b [b [13162,110,13162,100,b [b [b [b [old],100],12142,100],110,b [112,110,b [122,110]],
     100]],120,110,b [132,120,110,b [142,120,110,120],120],100,120],120],130,120,110,b [152,130,120,110,b [162,130,120,
     110,160,120],160,120],100,140,120],
   b [b [b [b [b [b [b [b [e],b [e]],b [b [e],b [e]],13132],100,b [102,100,b [b [e],100]],13132],b [b [b [1321233,
     b [e]],b [b [12122],b [e]],13132],b [102,b [b [12122],b [e]],13132],b [102,102,b [b [102122],10321233]],13132],
     100,b [b [b [1321233,b [12122]],100,b [1321233,100]],b [102,b [b [12122],b [e]],b [b [12122],1321233]],100,b [102,
     102,100]],13132],110,b [112,110,b [b [b [b [e],b [e]],b [b [e],b [e]],13132],110,b [102,110,b [1032152,110]],
     13132],b [b [b [b [e],b [e]],b [191152,b [152142]],b [191152,b [e]]],110,b [102,110,b [132152,110]],b [102,110,
     102]],13132],100,b [112,110,112,100,b [b [b [1271473,100],b [191152,1271473],100],110,b [102,110,b [132152,110]],
     100]],13132],120,110,b [122,120,110,b [112,120,110,b [b [b [14162,12102],110,b [14162,110]],120,110,120],120],
     b [112,120,110,112,120],120],100,b [122,120,110,122,100,120],120],130,120,110,b [132,130,120,110,b [122,130,120,
     110,160,120],160,120],100,140,120],
   ⟨[37456021,37540621,36541720],[1000,1100,11002,10201,1000111,100021,10220,1022,10020,10022],[76543210,76453210],[[1,
     0],[1,0],[1,0]]⟩,
   [
 ⟨[],reach 4 0 [4,5],[0,0]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify10 : checkNode 8 2 reps base prev10 node10 := by decide +kernel

def prev11 := extend prev10 node10

-- R has order 36 and index 4 in its normalizer, with no listed representative.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node11 : Node :=
  ⟨⟨[32457601,67452301,1452367,31457062],[⟨0,[76543210,32457601,1452367,31457062,23540176,10546723],[23546710,
     13546270],[1,10,12,13,102,120,101,10203]⟩,⟨1,[76543210,13546270,16543720],[23546710],[1,11,110,10]⟩,⟨2,[76543210,
     23546710],[],[1,10]⟩]⟩,
   [76453210,73546210,26543710,76543120,67542301,10453276,2547361,76450123,61452037,20546173],
   b [b [b [b [b [b [b [b [old],1047162],b [b [up 2 65732140 [10140140,10,1040,102402]],b [102]],1047162],100,b [112,
     100,b [122,100]],147162],b [b [b [b [112182],1041453],b [b [j 11234 1 [101,10]],b [102]],121343],b [112,110,
     b [122,110]],110,b [112,112,110]],100,110,b [b [141453,100,b [b [up 1 27546130 [1131,14,12304023,101301,11]],
     100]],b [112,b [122,110],110],100,110]],14152,b [132,132,b [142,142,110,120],110,120],100,110,120],130,
     b [b [b [b [b [b [16172],14162],b [b [up 2 65427310 [1340234,12303,1131,1030]],b [102]],14162],100,b [112,100,
     151643],14162],b [b [b [b [16172],b [102]],181643,132142],b [112,b [122,120],120],b [112,112,120],120],100,114162,
     120],130,b [132,130,b [142,130,b [112,130,120],120],b [142,130,b [112,130,120],120],120],100,b [132,130,132,100,
     120],120],b [b [14162,14162,b [b [13142,110,132142],104162,110,120],110,120],130,b [132,130,b [142,130,b [112,130,
     120],120],171162,120],b [132,130,132,110,120],110,120],100,110,120],140,130,140,b [152,140,130,140,b [162,140,130,
     140,110,120],110,120],100,110,120],
   b [b [b [b [b [b [b [b [e],b [e]],b [b [e],b [e]],14142],100,b [102,100,b [b [e],100]],14142],b [b [b [11112,b [e]],
     b [b [e],b [e]],b [b [e],11112]],b [102,110,b [112,110]],110,b [102,102,110]],100,110,b [b [b [112,112],100,
     b [112,100]],b [102,b [112,110],110],100,110]],b [b [b [b [1141243,147172],b [b [12122],1481633],14142],100,
     b [102,100,b [b [e],100]],14142],b [b [b [1141243,12112],b [b [12122],12112],b [b [e],1141243]],b [102,b [112,
     120],120],b [102,102,120],120],100,114142,120],b [14142,14142,b [b [b [11112,12112],110,b [112,110]],104142,110,
     120],110,120],100,110,120],130,b [132,130,b [17142,130,b [b [b [b [12122],12112],b [112,120],120],130,b [102,130,
     120],120],b [b [b [112,12112],b [112,120],120],130,b [102,130,120],120],120],100,b [17142,130,17142,100,120],120],
     b [132,130,132,b [b [b [b [b [12122],104172],110,b [b [11122],110]],1041073,110,120],130,b [b [b [b [12122],
     12112],b [112,120],120],130,b [102,130,120],120],110,120],110,120],100,110,120],140,130,140,b [142,140,130,140,
     b [132,140,130,140,110,120],110,120],100,110,120],
   ⟨[16453720,13546720,62547031],[1000,1001,121200,1212,112001,10222121,1002,10121222,10222,122],[76543210,76453210,
     73546210,73456210],[[1,0,3,2],[2,3,0,1],[1,0,3,2]]⟩,
   [
 ⟨[],reach 4 0 [4,5],[0,0,0,0]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify11 : checkNode 8 2 reps base prev11 node11 := by decide +kernel

def prev12 := extend prev11 node11

-- R has order 32 and index 6 in its normalizer, with representatives 13 to 14.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node12 : Node :=
  ⟨⟨[67452301,45670123,12034675],[⟨0,[76543210,67452301,45670123,12034675,54761032,21306457,30215764,21307546],
     [67453210,45673210],[1,10,11,12,101,102,112,121,11202,101212]⟩,⟨4,[76543210,67453210,45673210,54763210],[],[1,10,
     11,101]⟩]⟩,
   [67453210,54763210,56742310,67543120,56743201,13207654,32106574,45760213,45671032,30216457],
   b [b [b [b [b [b [b [b [old],10112],b [b [old],11112],12132],100,110,100],b [b [b [b [up 0 35627140 [120302,10,
     11203012,101301]],10241453],b [b [up 4 75643021 [112,10,13123,10202]],14152],120142],b [112,b [122,19317874],
     b [122,10917874]],b [112,112,14152],14152],100,110,100],120,b [132,120,b [142,142,125162,10132],b [142,120,
     1089162,120],120],100,110,100],130,120,b [b [14162,120,b [b [13142,b [b [up 7 63147520 [13013,10,13023,130123]],
     104510794],b [b [up 8 26735410 [13123,10,1030]],12511354]],1024162,1251353,1024162],b [b [13142,13142,b [b [old],
     106710794]],120,10891353,120],120],130,120,15152,1320,120],100,110,100],140,130,120,150,100,110,100],
   b [b [b [b [b [b [b [b [e],b [e]],b [1021123,b [e]],13132],100,110,100],b [b [b [b [e],b [e]],b [b [14142],b [e]],
     13132],b [102,b [112,b [1013]],13132],1341433,13132],100,110,100],120,b [122,120,b [b [b [b [e],b [e]],b [b [e],
     1641823],b [b [e],1451843]],124142,12510184,10122],b [b [b [b [e],b [e]],b [b [e],13541823],b [b [e],11351823]],
     120,108910184,120],120],100,110,100],130,120,b [132,130,120,15142,1320,120],100,110,100],140,130,120,150,100,110,
     100],
   ⟨[13207654,47652310],[1100100,111,10010011,110011,101110,10,100000,110110,11010,11101100],[76543210,56742310,
     67543120,57641320,65742130,75641230],[[4,5,1,0,3,2],[1,0,4,5,2,3]]⟩,
   [
 ⟨[57641320],mark 13,[0,1014,104,0,0,1041]⟩,
 ⟨[],mark 14,[0,10131,103,m 0 1 [10],m 0 1 [100],10232]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify12 : checkNode 8 2 reps base prev12 node12 := by decide +kernel

def prev13 := extend prev12 node12

-- R has order 32 and index 12 in its normalizer, with representatives 15 to 20.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node13 : Node :=
  ⟨⟨[67452301,45670123,15620473,67102354],[⟨0,[76543210,67452301,45670123,67102354,54761032,51264037,76013245,
     40375126],[26513740,73516240],[1,10,11,13,101,102,103,1020,112,10123]⟩,⟨1,[76543210,26513740],[23546710],[1,10,
     101]⟩,⟨2,[76543210,23546710],[],[1,10]⟩]⟩,
   [73546210,67542310,46573120,76453201,23016745,23516740,45320176,25610743,6213547,64251307],
   b [b [b [b [b [b [b [b [old],11132],b [b [up 3 32517640 [14,10,11314,11424]],10971163],11132],13152,1097162,11132],
     b [b [11621463,b [b [j 1013042 2 [101,11]],1585162],110142],b [112,100,b [122,100]],100,1585162],13152,100,
     b [b [11142,11142,b [b [up 8 37416250 [1014,11314,12]],13152]],b [112,b [122,100],100],13152,100]],110,b [132,110,
     b [142,110,100,110],100,110],13152,100,110],120,110,150,b [b [13162,110,b [b [12142,100,b [b [old],100]],110,100,
     110],100,110],120,110,150,100,110],100,110],130,120,110,140,130,100,110],
   b [b [b [b [b [b [b [b [e],b [e]],b [b [10811083],b [e]],11112],b [b [1121213,b [e]],b [b [12122],b [e]],11112],
     105710574,11112],b [14681653,b [1751453,100,b [102,100]],100,136710174],13132,100,12122],110,b [112,110,
     b [11041463,110,100,110],100,110],13132,100,110],120,110,150,b [122,120,110,150,100,110],100,110],130,120,110,140,
     130,100,110],
   ⟨[60475321,61574320],[10111000,100000100,100000010,1111110,10000,1111,1000101,11000,1011011101,10100100],[76543210,
     73546210,67542310,62547310,46573120,43576120,64571320,61574320,47562130,42567130,74561230,71564230],[[11,10,9,8,7,
     6,5,4,3,2,1,0],[7,6,5,4,11,10,9,8,1,0,3,2]]⟩,
   [
 ⟨[73546210,64571320],mark 15,[0,0,1025,1013,105,1015,0,0,0,0,1052,10134]⟩,
 ⟨[62547310,43576120],mark 16,[0,1025,1036,0,105,0,0,1023,0,10136,1056,0]⟩,
 ⟨[64571320],mark 17,[0,m 0 1 [10,11],1014,m 1 1 [10,101],104,m 1 1 [1011,10],0,m 0 1 [1011,11],0,m 0 1 [101,11],1041,
     m 1 1 [101,1011]]⟩,
 ⟨[73546210],mark 18,[0,0,1025,1012,104,1014,m 0 1 [11,10],m 0 1 [11,110],m 0 1 [11,100],m 0 12 [11,110],1045,10123]⟩,
 ⟨[62547310],mark 19,[0,1021,1025,0,104,m 1 1 [11,10],m 1 1 [11,110],10124,m 1 1 [11,1100],10125,1045,m 1 13 [11,
     1023]]⟩,
 ⟨[],mark 20,[0,m 3 1 [10],1014,m 4 1 [10],103,m 4 18 [120],m 2 1 [10],m 0 110 [102300,100],m 2 1 [100],m 0 1 [100023,
     10023],1034,m 4 12 [10]]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify13 : checkNode 8 2 reps base prev13 node13 := by decide +kernel

def prev14 := extend prev13 node13

-- R has order 24 and index 2 in its normalizer, with representative 21.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node14 : Node :=
  ⟨⟨[67452301,67305124,45670123],[⟨0,[76543210,67452301,67305124,45670123,76031542,76214035,54036217,45127306],
     [54213760],[1,10,11,12,101,110,112,1102,10102]⟩,⟨1,[76543210,54213760,21763540],[],[1,10,100]⟩]⟩,
   [54763210,76213540,67452301,12450673,12307456,3764215,67450123,30452671,21764035,30457126],
   b [b [b [b [b [b [b [b [old],1610794],b [b [up 4 67213450 [12,103,112321,10]],10112],b [b [up 9 76514230 [12,1121,
     10]],10610794]],121353,100,100],b [b [b [b [up 3 56214730 [1030,112321,11,10]],121453],b [b [up 5 71652340 [10130,
     10,1232]],b [102]],b [b [up 7 56713240 [1030,10,1121,1010]],1021453]],15911794,b [112,112,b [122,122]],15911794],
     b [b [b [b [up 0 35276140 [120302,10,12132,130203]],121453],b [b [up 0 36257140 [10302030,10,10102010,112021]],
     1021453],1021453],b [112,b [122,b [102]],b [122,14217874]],b [112,112,b [122,122]],b [112,112,112]],100,100],
     12152,b [132,132,b [142,142,b [112,112,b [122,122]],121353],b [142,142,b [112,112,b [122,122]],10132],b [142,142,
     140162,140162]],12152,100,100],b [b [b [b [b [b [up 4 76213450 [12,10,102320,10201232012]],121163],b [b [old],
     10112],141643],12162,100,100],b [b [1031643,b [b [up 7 26534710 [11021,112321,13023,1121]],1441453],131643],
     15911794,b [112,112,b [122,122]],15911794],121162,100,100],144152,b [132,132,b [142,142,b [112,112,b [122,122]],
     b [112,112,112]],b [142,142,140162,10132],14162],b [132,132,132,10132,b [142,142,142,10132]],100,100],
     b [b [b [b [b [b [up 9 76234510 [11,1121,10121321]],121163],141643,141643],12162,100,100],121162,121162,100,100],
     106152,110,110,100,100],110,110,100,100],120,160,120,110,110,100,100],
   b [b [b [b [b [b [b [b [e],b [e]],b [b [e],b [e]],b [b [e],b [e]]],b [b [10102,b [e]],b [102,b [e]],102122],100,
     100],b [b [b [b [135172],b [e]],b [b [e],b [e]],b [b [e],b [e]]],b [b [b [135172],b [e]],b [102,b [e]],b [102,
     b [e]]],b [159162,159162,15152],b [159162,159162,b [102,102]]],b [b [b [b [135172],b [e]],b [b [109192],b [e]],
     15152],b [b [b [135172],b [e]],b [102,b [e]],127152],b [1381593,b [102,b [e]],15152],b [b [102,102],b [102,102],
     b [102,102]]],100,100],b [b [b [11112,b [b [e],b [e]],b [b [e],b [e]]],161263,100,100],b [b [b [b [14132],
     b [131293]],b [b [e],b [e]],b [b [e],b [e]]],b [b [b [14132],b [131293]],b [102,b [e]],b [102,b [e]]],b [b [102,
     b [e]],b [102,b [e]],101112],b [b [102,102],b [102,102],131433]],b [b [1261383,1441383,b [b [e],b [e]]],1161263,
     b [b [102,b [e]],b [102,b [e]],101112],1161263],100,100],b [12122,12122,b [1581383,b [b [b [135172],b [146132]],
     b [102,b [e]],b [102,b [e]]],b [12122,101112,101112],b [12122,12122,153182]],b [1581383,b [b [b [114172],
     b [153132]],105152,b [102,b [e]]],b [b [102,b [e]],b [102,b [138132]],127152],b [1381133,b [102,102],105152]],
     b [1581383,b [b [b [e],171143],105152,b [102,b [e]]],1401263,171213]],b [12122,12122,b [b [b [b [14132],
     b [151142]],b [b [e],b [e]],127152],b [b [b [14132],b [e]],10291433,b [102,b [e]]],b [12122,101112,101112],
     b [12122,12122,b [102,102]]],b [b [b [b [114172],b [e]],b [b [e],b [e]],127152],b [18182,104162,b [102,b [e]]],
     1181263,1181263],102122],100,100],b [b [b [11112,121263,100,100],b [b [b [153142,15192],138152,142182],1051383,
     101112,151383],105162,100,100],b [b [11112,161263,100,100],b [112,1161263,101112,1161263],143162,100,100],
     b [144122,144122,b [112,b [121182,138152,b [102,1011103]],101112,1421383],b [112,b [135182,105152,b [102,b [e]]],
     1401263,1511213],142162],b [144122,144122,126122,144122,b [112,1031383,11112,101112]],100,100],b [b [b [11112,
     11112,100,100],109162,105162,100,100],b [b [11112,11112,100,100],109162,103122,100,100],110,110,100,100],110,110,
     100,100],120,160,120,110,110,100,100],
   ⟨[67302451,30672451],[10111,11011,110110,1010,111100,1001100,1000,110111,110,1001],[76543210,54763210],[[1,0],[0,
     1]]⟩,
   [
 ⟨[],mark 21,[0,101]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify14 : checkNode 8 2 reps base prev14 node14 := by decide +kernel

def prev15 := extend prev14 node14

-- R has order 24 and index 4 in its normalizer, with no listed representative.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node15 : Node :=
  ⟨⟨[67452301,1452367,12450673],[⟨0,[76543210,67452301,1452367,12450673,10543276,3541762],[36451720],[1,10,11,12,101,
     120,1021]⟩,⟨1,[76543210,36451720,16542370,26457130],[],[1,10,100,1000]⟩]⟩,
   [76453210,76542310,36547120,67543201,10452376,7452361,2547163,21456037,72456013,62541703],
   b [b [b [b [b [b [b [b [old],13152],b [b [j 1013123 2 [103,10]],b [102]],13152],100,b [112,100,b [122,100]],13152],
     b [b [b [b [up 4 43672150 [112312,12,1030,10]],13152],b [b [up 0 62751340 [12013102,10,10103010,10301030]],
     b [102]],13152],b [112,b [122,b [102]],13152],b [112,112,b [122,122]],13152],100,b [b [11142,100,
     b [b [up 6 71546320 [1232,1131,102320,1020]],100]],b [112,b [122,16810794],1681793],100,16811794],13152],110,
     b [132,110,b [142,110,b [112,110,b [122,110]],13152],b [142,110,b [112,110,b [122,110]],b [112,110,112]],13152],
     100,b [132,110,132,100,b [142,110,142,100]],13152],120,110,b [b [13162,110,b [b [b [b [152172],103162],10321463,
     12142],110,b [112,110,141643],103162],132162,b [b [b [b [up 4 23547610 [11,10,10123120,10131]],b [102]],12142,
     12142],110,b [112,110,b [122,110]],b [112,110,112]]],120,110,b [132,120,110,b [142,120,110,120],120],b [132,120,
     110,132,120],120],100,b [b [13162,110,13162,100,b [b [b [b [up 10 76543210 [10,11,12,13]],100],12142,100],110,
     b [112,110,b [122,110]],100]],120,110,b [132,120,110,b [142,120,110,120],120],100,120],120],130,120,110,b [152,
     130,120,110,b [162,130,120,110,160,120],160,120],100,140,120],
   b [b [b [b [b [b [b [b [e],b [e]],b [b [e],b [e]],13132],100,b [102,100,b [b [e],100]],13132],b [b [b [1321233,
     b [e]],b [b [12122],b [e]],13132],b [102,b [b [12122],b [e]],13132],b [102,102,b [b [102122],10321233]],13132],
     100,b [b [b [1321233,b [12122]],100,b [1321233,100]],b [102,b [b [12122],b [e]],b [b [12122],1321233]],100,b [102,
     102,100]],13132],110,b [112,110,b [b [b [b [e],b [e]],b [b [e],b [e]],13132],110,b [102,110,b [1032152,110]],
     13132],b [b [b [b [e],b [e]],b [191152,b [152142]],b [191152,b [e]]],110,b [102,110,b [132152,110]],b [102,110,
     102]],13132],100,b [112,110,112,100,b [b [b [1271473,100],b [191152,1271473],100],110,b [102,110,b [132152,110]],
     100]],13132],120,110,b [122,120,110,b [112,120,110,b [b [b [14162,12102],110,b [14162,110]],120,110,120],120],
     b [112,120,110,112,120],120],100,b [122,120,110,122,100,120],120],130,120,110,b [132,130,120,110,b [122,130,120,
     110,160,120],160,120],100,140,120],
   ⟨[37456021,37540621,36541720],[1000,1100,11002,10201,1000111,100021,10220,1022,10020,10022],[76543210,76453210,
     76542310,76452310],[[1,0,3,2],[2,3,0,1],[1,0,3,2]]⟩,
   [
 ⟨[],reach 4 0 [4,5],[0,0,0,0]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify15 : checkNode 8 2 reps base prev15 node15 := by decide +kernel

def prev16 := extend prev15 node15

-- R has order 16 and index 4 in its normalizer, with representatives 22 to 23.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node16 : Node :=
  ⟨⟨[67452301,45670123,15620473],[⟨0,[76543210,67452301,45670123,54761032,51264037,62157304,40375126,73046215],
     [26513740],[1,10,11,101,102,1012,1020,10120,112]⟩,⟨1,[76543210,26513740],[],[1,10]⟩]⟩,
   [23546710,46573120,67452301,23016745,25610743,54231067,73046215,45670123,64201357,7432561],
   b [b [b [b [b [b [b [b [old],1211354],b [b [up 8 61574230 [1131,10,12313]],1271163],b [b [up 9 47605321 [1030,10,
     103130]],1710794]],121353,127162,127162],b [b [b [b [10182],121453],b [b [up 0 56327140 [1013130,10,10123130,
     10103010]],b [102]],b [b [up 3 73516240 [1313,10,112313,1131]],114134645]],b [112,b [122,102113455],b [122,
     113134645]],b [112,112,101343],b [112,112,112]],b [b [1511463,b [b [10182],11610794],b [b [up 7 37265140 [112,10,
     12313,11]],11817874]],b [112,1541643,101343],11611794,11611794],b [b [121453,121453,b [b [up 13 42567130 [10131,
     10,11,10120]],121453]],165162,1021353,165162],b [b [121453,121453,b [b [up 8 37416250 [11303,101301,12]],121453]],
     b [112,b [122,10132],10132],b [112,112,10132],10132]],12152,b [132,132,b [142,142,100,100],100,100],12152,100,
     100],110,b [b [b [b [181643,117152,b [b [old],117152]],12162,117152,11132],b [b [151643,117152,
     b [b [up 12 61352740 [11013,1101,1313]],117152]],b [112,b [122,136132],136132],117152,136132],115162,117152,
     b [b [b [b [old],117152],11142,11142],147132,102162,117152]],110,1360,b [132,110,1360,b [142,110,1360,110],110],
     14152,110],1100,b [b [12162,12162,b [b [11142,189132,b [b [old],10112]],12162,100,100],100,100],110,b [132,110,
     1360,b [142,110,1360,110],110],1100,100,100],100,100],120,110,120,130,120,100,100],
   b [b [b [b [b [b [b [b [e],b [e]],b [b [e],b [e]],b [1171173,1211123]],b [b [1211123,b [e]],b [b [11112],b [e]],
     b [b [e],1211123]],1171173,b [12122,12122,b [1211123,b [e]]]],b [b [b [16162,b [e]],b [129162,b [e]],b [b [e],
     b [e]]],b [b [b [10102],b [e]],b [b [e],b [e]],b [b [e],b [e]]],b [b [b [10291063],b [e]],b [b [e],b [e]],
     b [b [e],b [e]]],b [b [b [e],b [e]],b [b [1211093],16162],b [b [e],129162]]],b [b [b [1291293,b [e]],10181543,
     b [b [e],1651653]],b [1401033,b [b [e],1101013],1281073],161173,b [b [117162,b [e]],b [1171293,161173],b [b [e],
     129162]]],b [b [b [161293,b [e]],10181353,b [b [e],1161673]],b [1401033,b [b [e],1101013],102122],1291173,
     b [b [117162,b [e]],102122,102122]],11112],b [b [b [b [1015192,b [e]],b [162192,b [e]],b [b [e],1021023]],1511043,
     b [12122,12122,b [1371233,b [e]]],b [12122,12122,b [b [e],162192]]],b [b [1281033,b [162192,b [e]],141353],
     1571043,b [1401353,b [b [10102],106162],141353],b [1401353,b [b [e],1015192],b [b [e],162192]]],b [b [1281043,
     1621453,1281043],b [1031043,1621453,b [b [e],138192]],b [b [10141233,b [e]],b [1041233,1061173],b [b [e],
     1061173]],1061173],102122,b [b [1141353,1281033,b [b [e],162192]],b [1911073,b [b [e],106162],102122],10241043,
     b [b [1271163,b [e]],102122,102122]]],b [12122,12122,b [1891013,1361013,100,100],100,100],b [12122,12122,
     b [1571073,181043,100,100],100,100],100,100],110,b [112,110,1360,b [14122,110,1360,b [167142,110,1360,110],110],
     b [14122,110,1360,b [1016142,110,1360,110],110],110],1100,b [112,110,112,1100,100,100],100,100],120,110,120,130,
     120,100,100],
   ⟨[13576420,57462031,2467531],[11222,100201,10002,10202,1021,10212,11221,111,1112,1001],[76543210,23546710,46573120,
     13576420],[[3,2,1,0],[2,3,0,1],[3,2,1,0]]⟩,
   [
 ⟨[13576420],mark 22,[0,102,104,0]⟩,
 ⟨[],mark 23,[0,101,103,m 0 1 [10]]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify16 : checkNode 8 2 reps base prev16 node16 := by decide +kernel

def prev17 := extend prev16 node16

-- R has order 16 and index 72 in its normalizer, with representatives 24 to 25.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node17 : Node :=
  ⟨⟨[67452301,45670123,45672301,54760123],[⟨0,[76543210,67452301,45670123,54761032],[54763210,67453210],[1,10,11,101,
     102,113]⟩,⟨4,[76543210,54763210,67453210,45673210],[],[1,10,11,101]⟩]⟩,
   [67543210,75643210,76453210,76542310,76543120,76543201,32107654,1234567,54671320,74562013],
   b [b [b [b [b [b [b [b [old],100],110,100],120,110,100],b [b [b [b [up 4 76543021 [134,10,13,10202]],100],110,100],
     b [112,b [122,169317874],100],110,100],120,110,100],130,b [132,130,b [142,130,16162,100],110,100],120,110,100],
     140,130,b [b [15162,130,b [b [14142,b [b [up 12 46753210 [13,14,10]],125610794],100],130,161353,100],110,100],140,
     130,16152,110,100],120,110,100],150,140,130,160,120,110,100],
   b [b [b [b [b [b [b [b [e],100],110,100],120,110,100],b [b [b [b [e],100],110,100],b [122,b [112,b [102]],100],110,
     100],120,110,100],130,b [132,130,b [b [b [b [e],100],b [112,10261943],100],130,15614994,100],110,100],120,110,
     100],140,130,b [142,140,130,16152,110,100],120,110,100],150,140,130,160,120,110,100],
   ⟨[47651320,3217654],[11011111,11110111,11111101,11101111,11111011,11111110,10001,1010100000100,110011010011,
     111010101001],[76543210,67543210,75643210,57643210,65743210,56743210,76542310,67542310,75642310,57642310,65742310,
     56742310,76543120,67543120,75643120,57643120,65743120,56743120,76541320,67541320,75641320,57641320,65741320,
     56741320,76542130,67542130,75642130,57642130,65742130,56742130,76541230,67541230,75641230,57641230,65741230,
     56741230,32107654,23107654,31207654,13207654,21307654,12307654,32106754,23106754,31206754,13206754,21306754,
     12306754,32107564,23107564,31207564,13207564,21307564,12307564,32105764,23105764,31205764,13205764,21305764,
     12305764,32106574,23106574,31206574,13206574,21306574,12306574,32105674,23105674,31205674,13205674,21305674,
     12305674],[[23,22,21,20,19,18,17,16,15,14,13,12,35,34,33,32,31,30,29,28,27,26,25,24,5,4,3,2,1,0,11,10,9,8,7,6,69,
     68,71,70,66,67,63,62,65,64,60,61,57,56,59,58,54,55,51,50,53,52,48,49,45,44,47,46,42,43,39,38,41,40,36,37],[41,40,
     39,38,37,36,47,46,45,44,43,42,53,52,51,50,49,48,59,58,57,56,55,54,65,64,63,62,61,60,71,70,69,68,67,66,30,31,32,33,
     34,35,24,25,26,27,28,29,18,19,20,21,22,23,12,13,14,15,16,17,6,7,8,9,10,11,0,1,2,3,4,5]]⟩,
   [
 ⟨[23107654,57643210],mark 24,[0,101,1012,0,0,1021,101,0,0,10001,1012,0,10122,0,0,1012,101,0,0,1021,101,0,0,1012,0,
     1012,1021,0,0,101,1012,0,0,101,10111,0,10,0,0,1000,102,0,0,10,102,0,0,1000,0,1000,10,0,0,102,1000,0,0,102,10,0,
     102,0,0,10,1000,0,0,102,1000,0,0,10]⟩,
 ⟨[23107654],mark 25,[0,101,1010101,m 0 1 [11,10],m 0 1 [11,100],1010101,101,0,m 0 1 [11,1110],10001,10001,m 0 1 [11,
     1011],1010101,m 0 1 [11,1101],m 0 1 [11,1010111],10111,101,m 0 1 [11,1111010],m 0 106 [11,10],10001,101,m 0 1 [11,
     1101011],m 0 1 [11,1010111],10111,m 0 136 [11,10],10001,10111,m 0 1 [11,1110101],m 0 1 [11,1011101],101,1010101,
     m 0 1 [11,101010],m 0 1 [11,1011101],101,10111,m 0 1 [11,1101110],10,0,m 0 1 [11,11000],1000,1000,m 0 1 [11,
     10010],0,10,1000,m 0 1 [11,101],m 0 1 [11,10101],1000,m 0 1 [11,110],1000,10,m 0 1 [11,1001101],m 0 1 [11,10011],
     1000,1000,m 0 1 [11,10100],m 0 1 [11,10011],1000,10,m 0 1 [11,11001],1000,m 0 1 [11,10001],m 0 1 [11,10110],10,
     1000,m 0 1 [11,11100],m 0 1 [11,11010],1000,1000,m 0 1 [11,11100],m 0 1 [11,10110],10]⟩,
 ⟨[],reach 0 4 [0,1,2,3],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,m 1 1 [10],
     m 1 197 [102],1000,1000,m 1 114 [10],m 1 10 [10],10,1000,m 1 1134 [10],m 1 1014 [10],1000,m 1 19 [1101],1000,10,
     m 1 14 [10],m 1 11 [10],1000,1000,m 1 159 [101],m 1 110 [10],1000,10,m 1 134 [10],1000,m 1 118 [101],m 1 104 [10],
     10,1000,m 1 101 [10],m 1 1104 [10],1000,1000,m 1 1010 [10],m 1 18 [1120],10]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify17 : checkNode 8 2 reps base prev17 node17 := by decide +kernel

def prev18 := extend prev17 node17

-- R has order 12 and index 2 in its normalizer, with no listed representative.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node18 : Node :=
  ⟨⟨[67452301,1452367,31457062],[⟨0,[76543210,67452301,1452367,31457062,10543276,26540713],[73546120],[1,10,11,12,101,
     112,10120]⟩,⟨1,[76543210,73546120],[],[1,10]⟩]⟩,
   [76453210,73546120,67542301,1452367,20546173,13450726,62457031,31547062,10543276,37451602],
   b [b [b [b [b [b [b [b [old],121353],b [b [up 2 65732140 [11230231,10,1030,101301]],b [102]],121353],100,b [112,100,
     b [122,100]],121353],b [b [b [b [up 9 42675130 [13,1131,10]],1021453],b [b [up 0 62731540 [13013103,10,1230131023,
     1030]],b [102]],b [b [up 3 15372640 [10120120,10,1030,1020]],b [102]]],b [112,b [122,b [102]],b [122,b [102]]],
     b [112,112,b [122,122]],b [112,112,112]],100,b [b [121453,100,b [b [up 11 73546120 [1020,13,12,11]],100]],b [112,
     b [122,17162],17162],100,107162],b [b [121453,100,b [b [up 6 36547120 [13,11203012,1030,12]],100]],b [112,b [122,
     b [102]],b [122,b [102]]],100,b [112,112,100]]],12152,b [132,132,b [142,142,b [112,112,b [122,122]],12152],b [142,
     142,b [112,112,b [122,122]],b [112,112,112]],12152],100,b [132,132,132,100,b [142,142,142,100]],12152],110,
     b [b [b [b [b [b [13172],12162],b [b [up 3 45672310 [11,1131,101,10302030]],b [102]],12162],100,b [112,100,
     141643],12162],b [b [b [b [13172],b [102]],161643,b [b [up 9 45237610 [11,103,11012]],b [102]]],b [112,b [122,
     114152],114152],b [112,112,114152],114152],100,b [b [b [b [j 1010203 2 [101,10]],b [102]],100,
     b [b [up 10 76543201 [12,11,101310,1131]],100]],b [112,b [122,114152],114152],100,126152],126152],b [132,b [142,
     b [112,b [122,b [102]],b [122,b [102]]],b [112,112,141643],b [112,112,112]],100,16162,b [142,b [112,b [122,17162],
     17162],100,107162]],b [132,132,b [142,142,b [112,112,114152],114152],b [142,142,b [112,112,114152],114152],
     114152],100,b [132,132,132,100,126152],126152],b [b [12162,12162,b [b [b [b [13172],1021163],11142,1071643],
     102162,b [112,112,141643],102162],b [b [b [b [up 9 54326701 [11,10,101023]],b [102]],11142,1071643],b [112,b [122,
     12614644],151643],b [112,112,b [122,122]],b [112,112,112]],109162],110,b [132,132,b [142,142,b [112,112,126162],
     126162],15162,15162],b [132,110,132,110,b [142,110,142,110]],110,b [132,110,132,132,110]],100,110,b [b [12162,
     12162,12162,100,b [b [b [b [old],100],11142,100],12162,b [112,112,b [122,122]],100]],110,13152,b [132,110,132,
     b [142,110,142,110],110],100,110]],120,110,120,b [152,120,110,120,b [162,120,110,120,110,120],110,120],100,110,
     120],
   b [b [b [b [b [b [b [b [e],b [e]],b [b [e],b [e]],12122],100,b [102,100,b [b [e],100]],12122],b [b [b [11112,b [e]],
     b [b [e],b [e]],b [b [e],11112]],b [102,b [b [e],b [e]],b [b [e],11112]],b [102,102,b [b [e],101112]],b [102,102,
     102]],100,b [b [b [11112,b [e]],100,b [11112,100]],b [102,b [b [e],b [e]],b [b [e],11112]],100,b [102,102,100]],
     b [b [b [11112,11112],100,b [11112,100]],b [102,b [11112,11112],b [11112,11112]],100,b [102,102,100]]],
     b [b [b [b [b [e],b [18132]],b [b [e],b [e]],12122],100,b [102,100,b [b [e],100]],12122],b [b [b [b [e],
     b [113152]],b [b [e],b [e]],b [b [e],b [e]]],b [102,b [b [e],b [e]],b [b [e],b [e]]],b [102,102,b [b [e],b [e]]],
     b [102,102,102]],100,b [b [b [b [e],b [e]],100,b [b [e],100]],b [102,b [b [e],b [e]],b [b [e],b [e]]],100,b [102,
     102,100]],b [b [b [b [e],b [e]],100,b [b [e],100]],b [102,b [b [14132],b [e]],b [b [e],b [e]]],100,b [102,102,
     100]]],b [12122,12122,b [b [b [b [e],b [e]],b [b [e],b [e]],b [b [e],b [e]]],102122,b [102,102,b [b [e],b [e]]],
     102122],b [b [b [b [e],b [e]],b [b [113132],b [15132]],b [b [e],b [e]]],b [102,b [b [131133],b [1071133]],
     b [b [e],b [e]]],b [102,102,b [b [e],b [e]]],b [102,102,102]],b [b [b [b [e],b [e]],b [b [181133],b [113142]],
     b [b [e],b [113142]]],b [102,b [b [14132],b [107132]],b [b [e],b [e]]],b [102,102,b [b [113142],b [e]]],b [102,
     102,102]]],100,b [12122,12122,12122,100,b [b [b [b [e],100],b [b [e],b [113142]],100],12122,b [102,102,b [14172,
     b [e]]],100]],b [12122,12122,12122,100,b [b [b [b [e],100],b [b [15152],b [e]],100],12122,b [102,102,b [b [e],
     b [e]]],100]]],110,b [112,112,b [126122,b [b [b [b [13132],b [14132]],b [b [e],b [e]],b [b [16142],b [e]]],b [102,
     b [b [e],b [e]],b [b [16142],b [e]]],b [102,102,b [b [e],b [e]]],b [102,102,102]],b [b [b [b [13132],b [14132]],
     b [b [e],b [e]],126122],b [102,b [b [e],b [e]],b [b [e],b [1261023]]],b [102,102,126122],126122],
     b [b [b [b [14142],b [e]],b [b [13132],b [107132]],b [b [e],b [14142]]],b [102,b [b [113132],b [124182]],
     b [b [1081143],b [e]]],b [102,102,b [b [16132],b [106182]]],b [102,102,102]],126122],100,b [126122,b [b [b [14192,
     13152],100,b [14192,100]],b [102,b [b [e],13152],b [b [e],14192]],100,b [102,102,100]],126122,100,126122],
     b [126122,b [b [b [b [16142],14152],100,b [b [e],100]],b [102,b [b [16142],14152],b [b [109152],b [114122]]],100,
     b [102,102,100]],126122,100,126122]],b [112,110,112,b [b [b [b [b [13132],b [14132]],b [b [13132],b [15132]],
     b [b [18132],b [15132]]],b [102,b [b [13132],b [107132]],b [b [14132],b [16132]]],b [102,102,b [101112,
     b [12142]]],b [102,102,102]],110,b [b [b [b [13132],b [14132]],b [10112,b [107132]],b [10112,b [16132]]],b [102,
     b [10112,b [109132]],b [10112,101112]],b [102,102,b [10112,10112]],b [102,102,102]],110,b [b [b [10112,11102],
     b [10112,10112],b [10112,10112]],110,b [102,102,b [10112,11102]],110]],110,b [b [b [b [b [e],14152],b [15152,
     14152],b [15152,b [15132]]],b [102,b [107152,14152],b [107152,b [16132]]],b [102,102,b [107152,15152]],b [102,102,
     102]],110,b [b [b [b [104132],14152],b [107152,14152],b [107152,b [e]]],b [102,b [109152,14152],b [109152,
     b [102132]]],b [102,102,b [109152,107152]],b [102,102,102]],b [b [b [15152,11102],b [107152,14152],b [107152,
     15152]],110,b [102,102,b [109152,11102]],110],110]],100,110,b [112,110,112,112,100,110]],120,110,120,b [122,120,
     110,120,b [112,120,110,120,110,120],110,120],100,110,120],
   ⟨[62547031,62457031,73546120],[10212,12,120,1001,100,10001,11,102,1002,1212],[76543210,76453210],[[1,0],[0,1],[0,
     1]]⟩,
   [
 ⟨[],reach 4 0 [4,5],[0,0]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify18 : checkNode 8 2 reps base prev18 node18 := by decide +kernel

def prev19 := extend prev18 node18

-- R has order 8 and index 8 in its normalizer, with representatives 26 to 30.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node19 : Node :=
  ⟨⟨[67452301,15620473],[⟨0,[76543210,67452301,15620473,51264037,4731562,40375126,32107654,23016745],[],[1,10,11,101,
     110,1010,1101,10101]⟩]⟩,
   [23546710,71564230,67452301,74531260,76013245,53216047,40625173,1764532,10325476,62407351],
   b [b [b [b [b [b [b [b [old],1211354],b [b [up 8 61574230 [1121,10,102120]],1071163],b [b [up 9 47605321 [1020,10,
     102120]],102710794]],121353,107162,107162],b [b [b [b [10182],121453],b [b [up 5 65713240 [101020102,10,101210]],
     150162],150162],b [112,151463,b [122,b [102]]],b [112,112,150162],150162],b [b [b [b [10182],121453],b [b [10182],
     b [102]],b [b [up 14 73456021 [11021,10,1010]],12617874]],b [112,b [122,102113455],101343],b [112,112,101343],
     b [112,112,112]],b [b [121453,121453,b [b [up 16 42567130 [10121,10,11]],121453]],162162,1021353,162162],
     b [b [121453,121453,b [b [up 12 57316420 [11202,1202,101201]],121453]],b [112,b [122,10132],10132],b [112,112,
     10132],10132]],12152,b [132,132,b [142,142,100,100],100,100],12152,100,100],b [b [b [b [10241643,
     b [b [up 16 13576420 [1202,10212,1020]],10711354],1911643],12162,1071353,12162],b [b [1251643,
     b [b [up 8 17436520 [112021,101210,102120]],1451153],1501353],b [112,111132,b [122,111132]],111132,145152],
     1049162,11132,145152],130,130,b [132,130,130,110,b [142,130,130,110]],110,150152],130,130,b [b [12162,12162,
     b [b [131343,111132,b [b [old],10112]],12162,100,100],100,100],b [132,130,130,110,b [142,130,130,110]],130,130,
     100,100],100,100],120,150,120,130,120,100,100],
   b [b [b [b [b [b [b [b [e],b [e]],b [b [1211193],b [e]],b [b [1501503],b [e]]],b [b [11132,b [e]],b [b [1211193],
     b [e]],b [b [e],11132]],b [12122,12122,b [b [e],b [e]]],b [12122,12122,b [1071073,b [e]]]],b [b [b [11132,b [e]],
     b [b [13710544],b [e]],b [b [e],11132]],b [b [11132,b [e]],b [1501073,b [1501073]],b [1501073,11132]],111112,
     b [b [b [e],11132],10541373,b [1501073,b [1034182]]]],b [b [b [11132,b [e]],b [111132,b [e]],b [111132,11132]],
     b [b [11132,b [e]],b [b [e],b [e]],b [1211093,11132]],b [b [111132,1451453],b [111113,1451453],b [1211093,
     111132]],b [b [111132,11132],b [b [181053],11132],b [b [e],111132]]],b [11112,b [161273,b [b [e],1951163],102122],
     11112,b [b [111132,b [e]],102122,102122]],b [1071503,1501503,b [b [111132,11132],b [13132,11132],10141243],
     1621503]],b [b [b [b [1021023,b [e]],b [b [10102],b [e]],b [b [e],1021023]],1151273,b [12122,12122,b [1911183,
     b [e]]],b [12122,12122,b [b [e],10271073]]],b [b [b [1021023,10491093],b [1341183,b [e]],b [1151953,1021023]],
     b [b [1021023,10341953],b [1351183,1281183],b [1141953,1021023]],191213,1011112],b [1141273,b [b [1021023,
     10111113],10141163,105142],b [b [1011132,b [e]],125172,b [13710294,1011132]],10341273],102122,b [10271503,
     b [150142,b [b [e],1021023],102122],1261273,b [b [1011132,1231093],102122,102122]]],b [12122,13112,b [141273,
     131113,100,100],100,100],b [12122,12122,b [111112,1011112,100,100],100,100],100,100],b [10541123,130,130,b [112,
     130,130,110,b [10112,130,130,110]],110,b [112,130,130,b [1113,130,130,110],110]],130,130,b [141123,141123,130,130,
     100,100],100,100],120,150,120,130,120,100,100],
   ⟨[60475321,35470621,71564230],[10010,12,11012,1121,10111,100020,11020,100,10021,120],[76543210,23546710,71564230,
     24561730,73516240,26513740,74531260,21534760],[[2,3,4,5,6,7,0,1],[3,2,1,0,7,6,5,4],[2,3,4,5,6,7,0,1]]⟩,
   [
 ⟨[71564230],mark 26,[0,102,0,1013,0,103,0,1012]⟩,
 ⟨[24561730,73516240],mark 27,[0,103,1013,0,0,104,1014,0]⟩,
 ⟨[24561730],mark 28,[0,102,1012,0,m 1 1 [11,10],103,1013,m 1 1 [11,101]]⟩,
 ⟨[73516240],mark 29,[0,102,m 0 1 [10],m 1 1 [10,11],0,103,m 0 1 [101],m 1 1 [101,11]]⟩,
 ⟨[],mark 30,[0,101,m 0 1 [10],m 2 1 [10],m 3 1 [10],102,m 0 10 [10],m 2 10 [10]]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify19 : checkNode 8 2 reps base prev19 node19 := by decide +kernel

def prev20 := extend prev19 node19

-- R has order 8 and index 168 in its normalizer, with representatives 31 to 34.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node20 : Node :=
  ⟨⟨[67452301,45670123,32107654],[⟨0,[76543210,67452301,45670123,32107654,54761032,23016745,1234567,10325476],[],[1,10,
     11,12,101,102,112,1012]⟩]⟩,
   [67453210,54763210,67542310,76325410,75643120,67543201,2316457,52610734,2645731,52074316],
   b [b [b [b [b [b [b [b [old],10112],b [b [up 16 47215630 [13,11,10]],11112],12132],100,110,100],b [b [146911463,
     b [b [up 7 73625140 [112,10,1123,11]],17191163],121142],13132,1719162,15152],100,110,100],120,130,100,110,100],
     140,120,130,100,110,100],150,140,120,130,100,110,100],
   b [b [b [b [b [b [b [b [e],b [e]],b [11241663,b [e]],12122],100,110,100],b [b [106691943,b [11241433,b [e]],121132],
     13122,14142,15152],100,110,100],120,130,100,110,100],140,120,130,100,110,100],150,140,120,130,100,110,100],
   ⟨[57136420,56037421],[1010011010,11011111,101110101,110001010,11111101,10000001,100010010110,101000111111,
     1101100011,101100011],[76543210,67453210,54763210,45673210,67542310,76452310,45762310,54672310,76325410,67235410,
     32765410,23675410,67324510,76234510,23764510,32674510,54327610,45237610,32547610,23457610,45326710,54236710,
     23546710,32456710,75643120,64753120,57463120,46573120,57641320,46751320,75461320,64571320,75316420,57136420,
     31756420,13576420,64317520,46137520,31647520,13467520,57314620,75134620,13754620,31574620,46315720,64135720,
     13645720,31465720,65742130,74652130,47562130,56472130,56741230,47651230,74561230,65471230,65217430,56127430,
     21657430,12567430,74216530,47126530,21746530,12476530,47215630,74125630,12745630,21475630,56214730,65124730,
     12654730,21564730,73625140,62735140,37265140,26375140,73516240,51736240,37156240,15376240,62517340,51627340,
     26157340,15267340,37621540,26731540,73261540,62371540,37512640,15732640,73152640,51372640,26513740,15623740,
     62153740,51263740,63724150,72634150,27364150,36274150,63417250,41637250,36147250,14367250,72416350,41726350,
     27146350,14276350,36721450,27631450,72361450,63271450,27413650,14723650,72143650,41273650,36412750,14632750,
     63142750,41362750,53427160,42537160,35247160,24357160,53714260,71534260,17354260,35174260,42715360,71425360,
     17245360,24175360,35712460,17532460,71352460,53172460,24713560,17423560,71243560,42173560,35421760,24531760,
     53241760,42351760,43526170,52436170,25346170,34256170,43615270,61435270,16345270,34165270,52614370,61524370,
     16254370,25164370,25613470,16523470,61253470,52163470,34612570,16432570,61342570,43162570,34521670,25431670,
     52341670,43251670],[[33,32,35,34,41,40,43,42,28,30,31,29,24,26,27,25,46,47,45,44,38,39,37,36,77,76,79,78,89,88,91,
     90,81,83,80,82,72,74,73,75,93,95,92,94,84,86,85,87,125,124,127,126,133,132,135,134,129,130,128,131,120,122,121,
     123,140,142,141,143,137,138,136,139,52,54,55,53,57,59,56,58,65,66,64,67,48,50,51,49,69,71,68,70,61,62,60,63,0,2,3,
     1,8,10,9,11,16,18,17,19,4,6,7,5,20,22,21,23,12,14,13,15,150,151,149,148,157,159,156,158,164,166,165,167,153,155,
     152,154,144,146,145,147,162,163,161,160,102,103,101,100,108,110,109,111,113,114,112,115,105,106,104,107,96,98,97,
     99,118,119,117,116],[61,60,63,62,65,64,67,66,53,54,55,52,49,50,51,48,70,71,69,68,58,59,57,56,105,104,107,106,113,
     112,115,114,101,103,100,102,97,98,96,99,117,119,116,118,109,110,108,111,129,128,131,130,137,136,139,138,125,126,
     124,127,121,123,120,122,141,143,140,142,133,134,132,135,29,30,31,28,37,39,36,38,41,42,40,43,25,26,27,24,45,47,44,
     46,33,34,32,35,5,6,7,4,13,14,12,15,17,19,16,18,1,2,3,0,21,23,20,22,9,10,8,11,154,155,153,152,161,163,160,162,165,
     167,164,166,149,151,148,150,145,147,144,146,158,159,157,156,82,83,81,80,85,86,84,87,89,90,88,91,77,78,76,79,73,74,
     72,75,94,95,93,92]]⟩,
   [
 ⟨[32765410,75461320],mark 31,[0,104,103,103,105,1025,1004,1004,103,10025,0,10015,1013,103,10051,10014,0,1014,103,1005,
     1015,1051,103,1005,105,1003,1003,1035,10023,10023,0,10024,10032,10124,10141,1004,1014,0,1004,10223,10134,1004,0,
     100125,1004,101023,100124,10114,1023,0,1024,1023,105,1003,1035,1003,0,1005,1023,10015,1023,10032,0,10124,10024,
     1023,10034,101024,10215,10041,1023,10034,1032,10023,10115,1004,1034,10035,100214,0,1003,1014,101015,10232,0,
     100215,10034,100015,1003,1000032,1024,1041,104,10035,0,101013,10024,1004,100014,0,10214,101241,1034,1005,10024,
     100125,1003,10103,1005,100025,10023,10241,0,1015,104,1005,101025,1024,1003,0,1015,10125,1004,1032,10035,1034,
     100123,101124,10114,1003,101223,0,10215,0,1003,10023,101014,100241,104,1005,10224,10034,0,100024,1004,0,10124,
     1025,0,10123,105,1005,10123,0,1003,10225,10035,104,10241,10015,1024,1003,102123,100132,1015,10014,1041,10014]⟩,
 ⟨[57136420],mark 32,[0,103,102,102,104,1034,1003,1003,102,10034,m 0 11 [100,101],1001311,1014,102,1031,10121,
     m 0 11 [10,1001],100121,102,1004,101013,10031,102,1004,104,1002,1002,1024,10021,101012,100113,m 0 11 [1100,10],
     10014,0,101012,1003,10012,10013,1003,101013,101031,1003,1013,1001131,1003,101021,m 0 1366 [10,1010],100112,1021,
     10113,m 0 11 [110,100],1001113,104,1002,1024,1002,101012,1004,100113,100112,10023,101013,1001112,100113,100131,
     1001113,10023,0,m 0 1368 [1100,10],1013,100012,10023,1014,10124,101012,1003,1023,10024,10012,100114,1002,101021,
     100114,0,10013,m 0 1368 [110,100],10023,100014,1002,101021,m 0 13 [1001,10],100112,103,10024,101021,100121,0,1003,
     1012,1013,1012,m 0 142 [100,110],1023,1004,m 0 13 [101,100],1012,1002,101014,1004,101013,101013,1031,1001114,1012,
     103,1004,10114,10014,1002,100013,1014,101014,1003,100031,1013,1023,101031,m 0 142 [10,1100],100013,1002,100112,
     100121,10012,10013,1002,101012,10121,m 0 11 [1010,1110],103,1004,100103,10023,101012,0,1003,101014,m 0 1168 [1010,
     10],10013,10114,1001112,104,1004,10031,1013,1002,101014,10024,103,m 0 11 [1011,1010],10012,0,1002,10112,10102,
     10112,100114,10023,100012]⟩,
 ⟨[32765410],mark 33,[0,103,102,102,104,1034,1003,1003,102,10034,0,10014,1012,102,10041,10013,0,1013,102,1004,1014,
     1041,102,1004,104,1002,1002,1024,101031,10010013,m 0 1 [11,10],m 0 11 [111,10],101012,m 0 11 [111,110],10131,1003,
     1013,m 0 1 [11,110],1003,100031,10123,1003,m 0 1 [11,1110],101031,1003,1000013,m 0 11 [111,1110],10113,10010031,
     m 0 1 [11,100],m 0 11 [111,100],101013,104,1002,1024,1002,m 0 1 [11,11010],1004,100104,10014,10023,10031,
     m 0 1 [11,1001],100311,1000014,1041,10023,m 0 13 [111,1010],m 0 1368 [101,10],10031,100114,10023,101013,10131,
     10114,1003,1023,10024,10010031,m 0 113 [11,101],1002,1013,101014,m 0 13 [111,110],m 0 1 [11,1011],m 0 11 [111,
     1011],10023,100014,1002,1000031,m 0 13 [111,10],1031,103,10024,m 0 1 [11,1010],101012,m 0 11 [111,10001],1003,
     100013,m 0 1 [11,1100],101031,m 0 11 [111,10010],1023,1004,m 0 13 [111,100],1000013,1002,10102,1004,100113,10041,
     100113,m 0 131 [11,100],1014,103,1004,10010014,10014,1002,m 0 1 [11,10110],1014,101012,1003,1031,10024,1023,
     101013,m 0 11 [111,1101],10113,1002,10010201,m 0 1 [11,1101],10311,m 0 113 [11,10],1002,100013,101013,
     m 0 1131 [111,10],103,1004,1000103,10023,m 0 1 [11,101],m 0 11 [111,101],1003,m 0 1 [11,10101],m 0 1168 [101,10],
     1000031,m 0 1 [11,100110],10010013,104,1004,100031,m 0 113 [11,100],1002,100131,10024,103,m 0 13 [111,10010],
     10014,m 0 11 [111,1010],1002,1010123,100131,1014,10013,1031,10013]⟩,
 ⟨[],mark 34,[0,102,101,101,103,1023,1002,1002,101,10023,m 2 1 [10],m 2 15 [10],10023,101,m 2 10 [10],m 2 12 [10],
     m 2 1 [100],m 2 12 [100],101,1003,m 2 15 [100],m 2 10 [100],101,1003,103,1001,1001,1013,m 2 134 [10],m 2 128 [10],
     m 2 18 [100],m 2 118 [100],m 2 17 [1013],m 1 1 [10],m 1 107 [10001],1002,m 1 10 [10],m 2 107 [103],1002,
     m 1 17 [10001],m 1 162 [10002],1002,m 1 11 [10],m 2 117 [130],1002,m 1 143 [1000],m 2 19 [1200],m 1 101 [10],
     m 2 134 [100],m 2 18 [10],m 2 118 [10],m 2 108 [10],103,1001,1013,1001,m 1 11 [100000],1003,m 1 121 [10],
     m 2 159 [100],10012,m 1 142 [1000],m 2 1376 [10],m 1 18 [120],m 1 102 [10],m 2 185 [10],10012,m 1 1 [100000],
     m 2 1085 [10],m 1 12 [10],m 1 166 [1000],10012,m 2 182 [10],m 1 14 [10],m 1 116 [10001],1002,1012,10013,
     m 2 14 [10],m 2 145 [10],1001,m 1 18 [12000],m 2 1038 [10],m 1 131 [10],m 1 13 [10],m 2 1282 [10],10012,
     m 1 114 [1000],1001,m 1 101 [1000],m 2 180 [10],m 1 17 [101],102,10013,m 2 124 [10],m 2 1245 [10],m 1 113 [1000],
     1002,m 1 104 [10],m 2 119 [103],m 2 14 [100],m 2 176 [10],1012,1003,m 2 138 [10],m 1 166 [10],1001,m 1 121 [1000],
     1003,m 1 184 [10003],m 2 167 [130],m 1 16 [101],m 2 16 [110],m 2 189 [100],102,1003,m 2 1080 [10],m 1 107 [101],
     1001,m 1 11 [1000],m 1 114 [10],m 2 109 [120],1002,m 1 16 [10001],10013,1012,m 2 114 [10],m 2 142 [10],
     m 1 12 [1000],1001,m 2 1314 [10],m 1 13 [100],m 1 143 [10],m 2 1180 [10],1001,m 1 10 [1000],m 2 1089 [10],
     m 2 160 [110],102,1003,m 1 14 [1000],10012,m 2 1059 [10],m 1 1 [100],1002,m 1 13 [1000],m 2 19 [120],m 1 12 [100],
     m 2 145 [100],m 2 114 [100],103,1003,m 1 142 [10],m 2 188 [101],1001,m 1 15 [10100],10013,102,m 2 116 [110],
     m 2 189 [10],m 1 1 [1000],1001,m 2 1699 [10],m 1 14 [100],m 2 159 [10],m 1 10 [100],10012,m 1 104 [1000]]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify20 : checkNode 8 2 reps base prev20 node20 := by decide +kernel

def prev21 := extend prev20 node20

-- R has order 8 and index 16 in its normalizer, with representatives 35 to 40.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node21 : Node :=
  ⟨⟨[67452301,45670123,45672301],[⟨0,[76543210,67452301,45670123,54761032],[54763210],[1,10,11,101,102]⟩,⟨4,[76543210,
     54763210],[],[1,10]⟩]⟩,
   [56743210,67453210,76541230,76542301,32107654,10325476,74560321,45672103,21036745,56743012],
   b [b [b [b [b [b [b [b [old],11112],b [b [up 17 75642130 [112,13,10123,11]],100],100],110,1100,100],
     b [b [b [b [up 9 76513240 [101230,10,12]],1131453],b [b [up 4 75643021 [112,10,13,10202]],100],100],b [112,b [122,
     17817874],b [122,b [102]]],b [112,112,100],100],110,1100,100],13152,b [132,132,b [142,142,14162,11132],b [142,142,
     b [112,112,b [122,122]],100],100],110,1100,100],b [b [b [b [141643,b [b [old],100],100],110,1100,100],
     b [b [b [b [108172],112142],b [b [up 8 71654302 [113013,1123,1020]],100],100],b [112,181643,b [122,146117874]],
     b [112,112,100],100],110,1100,100],120,b [132,120,14162,b [142,120,14162,100],100],110,1100,100],120,b [b [13162,
     13162,b [b [121343,b [b [up 16 71243560 [1012,12,1030]],1411354],b [b [up 12 64753210 [10302,12,10]],18210794]],
     113162,141353,113162],b [b [121343,10171463,100],126162,b [112,112,141453],100],100],b [132,120,141353,b [142,120,
     141353,100],100],120,14152,14152,100],110,1100,100],130,170,120,140,110,140,100],
   b [b [b [b [b [b [b [b [e],b [e]],b [107162,100],100],110,1100,100],b [b [b [b [e],b [e]],b [b [10102],100],100],
     b [112,b [191363,b [102]],b [101013,101013]],b [112,112,100],100],110,1100,100],b [b [b [b [14142,b [e]],
     b [11011013,100],100],110,1100,100],b [b [b [b [181283],b [e]],b [b [10102],100],100],b [112,b [11014,18142],
     b [101013,101013]],b [112,112,100],100],110,1100,100],b [13132,13132,b [b [b [b [e],b [e]],b [b [e],1821623],
     b [1131263,1821793]],113132,141293,113132],b [b [b [b [e],100],b [b [e],b [102]],100],126132,b [112,112,b [101013,
     126132]],100],100],110,1100,100],b [19162,120,b [122,120,1821273,b [b [b [b [e],100],b [b [e],151623],100],120,
     141293,100],100],110,1100,100],120,b [b [122,122,b [b [19142,b [b [e],1341163],11122],13192,14132,11122],
     b [b [19142,b [b [e],1081253],100],13192,b [112,112,18142],100],100],b [122,120,14132,b [b [13142,b [b [e],
     159162],100],120,14132,100],100],120,14162,14162,100],110,1100,100],130,170,120,140,110,140,100],
   ⟨[3217654,47653210,47651230],[1011201,10000020,11112,111200,11110,10001,10001120,10120,11201,10202],[76543210,
     56743210,67453210,47653210,76541230,56741230,67451230,47651230,32107654,12307654,23017654,3217654,32105674,
     12305674,23015674,3215674],[[11,10,9,8,15,14,13,12,6,7,4,5,2,3,0,1],[3,2,1,0,7,6,5,4,14,15,12,13,10,11,8,9],[7,6,
     5,4,3,2,1,0,15,14,13,12,11,10,9,8]]⟩,
   [
 ⟨[12307654,47653210],mark 35,[0,101,104,0,101,0,0,10113,10,0,0,1023,0,10,102,0]⟩,
 ⟨[23017654,56743210],mark 36,[0,0,101,1012,0,0,1012,101,10,102,0,0,102,10,0,0]⟩,
 ⟨[12307654],mark 37,[0,101,103,m 0 1 [11,10],101,0,m 0 1 [11,1110],10112,10,0,m 0 1 [11,1102],10001,0,10,1013,
     m 0 1 [11,101]]⟩,
 ⟨[23017654,56741230],mark 38,[0,m 1 1 [11,10],101,m 0 1 [101,10],m 1 1 [11,102],0,m 0 1 [1012,120],101,10,m 0 1 [10,
     1013],0,m 1 1 [11,1013],m 0 10 [10,110],10,m 1 1 [11,1105],0]⟩,
 ⟨[3217654],mark 39,[0,m 1 1 [101,10],103,1014,m 1 14 [1120,10],0,1012,1011,10,10111,m 1 1 [10,1102],0,1013,10,0,
     m 1 10 [10,1012]]⟩,
 ⟨[23017654],mark 40,[0,m 1 1 [11,10],101,m 0 1 [101,10],m 1 14 [112,10],m 3 1 [11,10],m 0 14 [101,102],101,10,
     m 0 1 [10,1012],0,m 1 1 [11,1012],m 0 10 [10,110],10,m 1 1 [11,1104],m 3 1 [11,1012]]⟩,
 ⟨[],reach 0 4 [0,1,2,3],[0,0,0,0,0,0,0,0,10,m 2 1 [10],m 5 1 [10],m 4 1 [10],m 2 10 [10],10,m 4 10 [10],
     m 5 10 [10]]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify21 : checkNode 8 2 reps base prev21 node21 := by decide +kernel

def prev22 := extend prev21 node21

-- R has order 8 and index 24 in its normalizer, with no listed representative.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node22 : Node :=
  ⟨⟨[10452376,67452301,1452367],[⟨0,[76543210,10452376,67452301,1452367],[76452310],[1,10,11,12,1012]⟩,⟨2,[76543210,
     76452310],[],[1,10]⟩]⟩,
   [67543210,76453210,76542310,76325410,71543260,76543201,1234567,61234570,7324561,17235406],
   b [b [b [b [b [b [b [b [old],100],b [b [up 10 23715460 [12,1030,1010,11]],b [102]],100],110,b [112,110,b [122,110]],
     100],b [b [b [b [up 17 21756430 [1012,10123,103,12]],100],b [b [up 4 54370621 [123023,10,1020,10101]],b [102]],
     100],13132,b [112,112,b [122,122]],100],110,b [b [12142,110,b [b [113182],110]],b [112,13142,b [122,103142]],110,
     b [112,112,110]],100],120,130,110,b [132,120,130,110,b [142,120,130,110]],100],b [b [b [b [b [b [16172],100],
     b [b [up 12 32467510 [1030,10301,10]],b [102]],100],110,b [112,110,1061643],100],b [b [b [b [16172],100],141343,
     100],135162,b [112,112,1061643],100],110,154162,100],b [132,b [142,b [112,140,100],140,100],110,140,100],b [132,
     132,b [142,142,140,100],140,100],110,140,100],120,130,110,140,100],150,b [152,150,b [162,150,b [132,150,b [142,
     150,140,100],140,100],110,140,100],b [162,150,b [132,150,b [142,150,140,100],140,100],13152,140,100],110,140,100],
     120,130,110,140,100],
   b [b [b [b [b [b [b [b [e],100],b [b [e],b [102]],100],110,b [112,110,b [b [e],110]],100],b [b [b [b [e],100],
     b [b [e],b [102]],100],13122,b [112,112,b [b [e],13122]],100],110,b [b [12132,110,b [b [e],110]],b [112,13132,
     b [b [e],103132]],110,b [112,112,110]],100],120,130,110,b [122,120,130,110,b [132,120,130,110]],100],
     b [b [b [b [b [14142,100],b [b [104172],104142],100],110,b [112,110,b [b [e],110]],100],b [b [b [14142,100],
     141233,100],b [112,b [b [104172],104142],100],b [112,112,b [b [10471403],1047142]],100],110,b [b [b [b [104172],
     104142],110,1041233],b [112,b [b [104172],104142],1041233],110,b [112,112,110]],100],b [122,b [132,b [112,140,
     100],140,100],110,140,100],b [122,122,b [132,132,140,100],140,100],110,140,100],120,130,110,140,100],150,b [152,
     150,b [b [b [b [b [14142,100],b [b [16162],104142],100],110,b [112,110,b [b [e],110]],100],b [b [b [14142,100],
     154132,100],b [112,140,100],140,100],110,140,100],150,b [122,150,b [132,150,140,100],140,100],110,140,100],
     b [b [b [b [b [14142,100],b [13182,104142],100],13152,b [112,112,b [142,13152]],100],b [b [b [14142,100],154132,
     100],b [112,140,100],140,100],13152,140,100],150,b [122,150,b [132,150,140,100],140,100],13152,140,100],110,140,
     100],120,130,110,140,100],
   ⟨[70235461,17453260,67235410],[10002,1111,111122,1000111,1000112,1011200,12012,1010000,102011,112100],[76543210,
     67543210,76453210,67453210,76325410,67325410,76235410,67235410,71543260,17543260,71453260,17453260,71325460,
     17325460,71235460,17235460,61543270,16543270,61453270,16453270,61325470,16325470,61235470,16235470],[[22,23,20,21,
     18,19,16,17,7,6,5,4,3,2,1,0,15,14,13,12,11,10,9,8],[11,10,9,8,15,14,13,12,19,18,17,16,23,22,21,20,2,3,0,1,6,7,4,
     5],[7,6,5,4,3,2,1,0,22,23,20,21,18,19,16,17,14,15,12,13,10,11,8,9]]⟩,
   [
 ⟨[],reach 2 0 [2,3],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify22 : checkNode 8 2 reps base prev22 node22 := by decide +kernel

def prev23 := extend prev22 node22

-- R has order 6 and index 12 in its normalizer, with no listed representative.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node23 : Node :=
  ⟨⟨[67452301,67305124],[⟨0,[76543210,67452301,67305124,76031542,76214035,67120453],[],[1,10,11,101,110,1010]⟩]⟩,
   [67543210,76234510,76514230,76452301,76531240,67013245,76513042,67450123,67125304,67302451],
   b [b [b [b [b [b [b [b [old],100],b [b [up 9 67514230 [12,1121,10]],b [102]],100],131353,b [112,112,b [122,122]],
     100],b [b [b [b [up 18 54312670 [12,10,1121]],100],b [b [up 14 54370621 [1121,10,1010]],b [102]],100],1131353,
     b [112,112,b [122,122]],100],b [b [b [b [up 15 54372160 [101201,12,1020]],100],b [b [up 5 73265140 [12102012,10,
     101210]],b [102]],100],11132,b [112,112,b [122,122]],100],b [b [131453,111343,b [b [11182],1031453]],b [112,
     111343,b [122,1491453]],b [112,112,b [122,122]],b [112,112,112]],100],13152,110,110,b [132,132,110,110,b [142,142,
     110,110]],100],b [b [b [b [1281643,b [b [up 14 54213760 [12,12012,1020]],b [102]],100],13162,b [112,112,b [122,
     122]],100],12132,132162,b [b [14142,14142,b [b [15172],b [102]]],146152,b [112,112,b [122,122]],b [112,112,112]],
     100],140,120,b [132,140,120,b [142,140,120,b [112,140,120]],100],b [132,140,120,132,b [142,140,120,142]],100],140,
     110,110,b [b [13162,13162,110,110,b [b [141343,121343,1181463],103162,110,110]],b [132,140,120,16162,b [142,140,
     120,b [112,140,120]]],140,110,110,b [132,132,140,110,110]],100],130,160,130,110,110,b [152,130,160,130,110,110,
     b [162,130,160,130,110,110]],100],
   b [b [b [b [b [b [b [b [e],100],b [b [e],b [102]],100],b [b [b [e],100],b [b [e],b [102]],100],b [13132,13132,
     b [b [e],103132]],100],b [b [b [b [e],100],b [b [e],b [102]],100],b [b [b [e],100],b [b [e],b [102]],100],
     b [113132,113132,b [b [e],149132]],100],b [14142,12142,b [b [b [e],b [102]],b [b [e],b [102]],b [b [e],b [102]]],
     100],b [14142,12142,1461463,b [b [b [e],b [102]],10461463,b [b [e],101112]]],100],b [b [1131133,10151173,b [13132,
     11112,b [b [e],103132]],100],113132,b [17162,114142,b [112,113132,b [b [e],149132]],100],b [b [11112,11112,
     b [b [e],107162]],114142,b [112,11112,b [b [e],1163162]],b [112,b [b [e],101112],11112]],100],110,110,b [13132,
     13132,110,110,b [131133,14142,110,110]],100],b [1461233,140,120,b [122,140,120,b [142,140,120,b [112,140,120]],
     100],b [122,140,120,16132,b [142,140,120,11142]],100],140,110,110,b [b [122,122,110,110,b [10122,10122,110,110]],
     b [122,140,120,122,b [10122,140,120,10122]],140,110,110,b [122,122,140,110,110]],100],130,160,130,110,110,b [132,
     130,160,130,110,110,b [162,130,160,130,110,110]],100],
   ⟨[67514230,76405321,76350421],[1000,11020,10000,1001,100,100201,112,120,10200,12022],[76543210,67543210,76234510,
     67234510,76514230,67514230,76241530,67241530,76531240,67531240,76213540,67213540],[[5,4,7,6,9,8,11,10,1,0,3,2],[5,
     4,7,6,9,8,11,10,1,0,3,2],[7,6,5,4,3,2,1,0,11,10,9,8]]⟩,
   [
 ⟨[],reach 6 0 [6,7],[0,0,0,0,0,0,0,0,0,0,0,0]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify23 : checkNode 8 2 reps base prev23 node23 := by decide +kernel

def prev24 := extend prev23 node23

-- R has order 4 and index 48 in its normalizer, with representative 41.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node24 : Node :=
  ⟨⟨[67452301,45670123],[⟨0,[76543210,67452301,45670123,54761032],[],[1,10,11,101]⟩]⟩,
   [67453210,54763210,67542310,75643120,67543201,32107654,46570213,3214765,12035647,76451023],
   b [b [b [b [b [b [b [b [old],10112],b [b [up 21 65742130 [112,11,102]],11112],12132],100,110,100],
     b [b [b [b [up 16 56472130 [112,11,10]],14152],b [b [up 14 65743021 [112,10,11]],11241453],121142],b [112,b [122,
     127317874],14152],b [112,112,b [122,122]],14152],100,110,100],120,b [132,120,b [142,120,15162,120],b [142,142,
     135162,11132],120],100,110,100],130,120,b [b [14162,120,b [b [13142,b [b [up 20 67235410 [11,10,112]],16810794],
     b [b [up 19 72634150 [112,10]],105010794]],120,151353,120],b [b [13142,11431463,b [b [up 12 67453210 [11,12,10]],
     108410794]],1124162,1351353,1124162],120],130,120,15152,130,120],100,110,100],140,130,120,150,100,110,100],
   b [b [b [b [b [b [b [b [e],b [e]],b [1461393,b [e]],12122],100,110,100],b [b [b [b [e],b [e]],b [b [10371173],
     b [e]],14142],b [102,b [112,b [1013]],14142],13132,14142],100,110,100],120,b [122,120,b [b [b [b [e],b [e]],
     b [b [e],b [e]],10122],120,1051093,120],b [b [b [b [e],b [e]],b [b [e],b [e]],11122],124142,11351093,11122],120],
     100,110,100],130,120,b [132,130,120,15142,130,120],100,110,100],140,130,120,150,100,110,100],
   ⟨[13205764,45762310],[111,1100100,10010011,111001,101110,1000,10110111,100111011,10101101,101011],[76543210,
     67453210,54763210,45673210,67542310,76452310,45762310,54672310,75643120,64753120,57463120,46573120,57641320,
     46751320,75461320,64571320,65742130,74652130,47562130,56472130,56741230,47651230,74561230,65471230,32107654,
     23017654,10327654,1237654,23106754,32016754,1326754,10236754,31207564,20317564,13027564,2137564,13205764,2315764,
     31025764,20135764,21306574,30216574,3126574,12036574,12305674,3215674,30125674,21035674],[[36,38,39,37,32,34,35,
     33,44,46,47,45,40,42,43,41,24,26,27,25,28,30,31,29,12,14,15,13,8,10,11,9,20,22,23,21,16,18,19,17,0,2,3,1,4,6,7,5],
     [6,7,5,4,2,3,1,0,18,19,17,16,22,23,21,20,10,11,9,8,14,15,13,12,30,31,29,28,26,27,25,24,42,43,41,40,46,47,45,44,34,
     35,33,32,38,39,37,36]]⟩,
   [
 ⟨[23017654],mark 41,[0,101,102,102,1013,101,1001,1001,10101,101,1002,10101,100101,1001012,1001012,100101,100101,
     1001012,100101,1001012,10101,101,10101,1002,10,0,101,101,10,103,100,100,10,100,100,102,1000,1000,1000,1000,1000,
     1000,1000,1000,10,100,102,100]⟩,
 ⟨[],reach 0 4 [0,1,2,3],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,m 0 1 [10],m 0 13 [10],m 0 17 [102],10,
     102,100,100,10,100,100,101,1000,1000,1000,1000,1000,1000,1000,1000,10,100,101,100]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify24 : checkNode 8 2 reps base prev24 node24 := by decide +kernel

def prev25 := extend prev24 node24

-- R has order 4 and index 16 in its normalizer, with no listed representative.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node25 : Node :=
  ⟨⟨[67452301,1452367],[⟨0,[76543210,67452301,1452367,10543276],[],[1,10,11,101]⟩]⟩,
   [76453210,76542310,76325410,16543270,67543201,10234576,7324561,10543276,61235407,1452367],
   b [b [b [b [b [b [b [b [old],14152],b [b [up 18 32705461 [1020,11,10]],b [102]],14152],100,b [112,100,b [122,100]],
     14152],b [b [b [b [up 21 12657430 [1012,11,12]],14152],b [b [up 9 32561740 [112012,10,12]],b [102]],14152],12132,
     b [112,112,b [122,122]],14152],100,b [b [11142,100,b [b [102182],100]],b [112,12142,b [122,1241453]],100,b [112,
     112,100]],14152],110,120,100,b [132,110,120,100,b [142,110,120,100]],14152],b [b [b [b [b [b [163172],114162],
     b [b [up 16 35712460 [1202,101202,12]],b [102]],114162],100,b [112,100,151643],114162],b [b [b [b [163172],
     1241163],b [b [up 12 32476510 [10102,12,10]],b [102]],131343],124162,b [112,112,151643],124162],100,143162,
     b [b [b [b [up 8 34176520 [112012,12,120102]],b [102]],100,b [b [up 15 67542301 [11,12,1020]],100]],b [112,b [122,
     b [102]],b [122,12717874]],100,b [112,112,100]]],b [132,b [142,b [112,b [122,130],130],b [112,112,130],130],100,
     b [142,b [112,b [122,130],130],100,130],130],b [132,132,b [142,142,b [112,112,130],130],b [142,142,12711794,130],
     130],100,b [132,132,132,100,130],130],110,120,100,b [b [14162,110,120,100,b [b [b [b [up 22 71543260 [11,10,12]],
     100],b [b [up 21 32765410 [11,101,102]],12112],100],110,120,100]],b [132,b [142,b [112,b [122,130],130],100,130],
     b [142,b [112,b [122,130],130],12132,130],100,130],110,120,100,130],130],140,b [152,140,b [162,140,b [132,140,
     b [142,140,170,130],170,130],100,170,130],b [162,140,b [132,140,b [142,140,170,130],170,130],12152,170,130],100,
     170,130],110,120,100,150,130],
   b [b [b [b [b [b [b [b [e],b [e]],b [b [e],b [e]],14142],100,b [102,100,b [b [e],100]],14142],b [b [b [b [e],b [e]],
     b [b [e],b [e]],14142],12112,b [102,102,b [b [e],12112]],14142],100,b [b [11122,100,b [b [e],100]],b [102,12122,
     b [b [e],b [e]]],100,b [102,102,100]],14142],110,120,100,b [112,110,120,100,b [122,110,120,100]],14142],
     b [b [b [b [b [b [13132],b [163152]],b [b [13132],b [e]],b [b [e],b [e]]],100,b [102,100,b [b [e],100]],b [102,
     100,102]],b [b [b [b [13132],b [163152]],b [b [13132],1471353],131123],b [102,b [b [13132],b [e]],b [b [e],
     b [e]]],b [102,102,b [b [102132],b [e]]],b [102,102,102]],100,b [b [b [b [13132],b [e]],100,131123],b [102,
     b [b [13132],b [e]],131123],100,b [102,102,100]],b [b [b [b [e],b [e]],100,b [b [e],100]],b [102,b [b [e],b [e]],
     b [b [102132],b [e]]],100,b [102,102,100]]],b [112,b [122,b [102,b [1431353,130],130],b [102,102,130],130],100,
     b [122,b [102,b [1431373,130],130],100,130],130],b [112,112,b [122,122,b [102,102,130],130],b [122,122,b [102,102,
     130],130],130],100,b [112,112,112,100,130],130],110,120,100,b [b [b [b [b [15162,15162],100,b [15162,100]],b [102,
     b [15162,15162],b [15162,15162]],100,b [102,102,100]],110,120,100,b [b [b [15162,100],b [15162,12102],100],110,
     120,100]],b [112,b [122,b [102,b [135162,130],130],100,130],b [122,b [102,b [135162,130],130],12112,130],100,130],
     110,120,100,130],130],140,b [142,140,b [b [b [b [b [15152,14112],b [b [13132],13152],14112],100,b [102,100,
     b [b [e],100]],14112],b [b [b [15152,104122],143122,b [b [17132],15152]],b [102,b [152,130],130],b [102,102,130],
     130],100,b [b [14122,100,b [b [e],100]],b [102,b [152,130],130],100,130],130],140,b [112,140,b [122,140,170,130],
     170,130],100,170,130],b [b [b [b [b [15152,14112],b [12162,13152],14112],12142,b [102,102,b [b [e],12162]],14112],
     b [b [b [15152,13152],143122,b [12162,15152]],b [102,b [152,130],130],b [102,102,130],130],12142,b [b [14122,
     14122,b [b [e],12162]],b [102,b [152,130],130],12142,130],130],140,b [112,140,b [122,140,170,130],170,130],12142,
     170,130],100,170,130],110,120,100,150,130],
   ⟨[76235410,16235470,67235401,7453261],[1132,1213,10213,10001,10002,10231,1012,133,100021,10233],[76543210,76453210,
     76542310,76452310,76325410,76235410,76324510,76234510,16543270,16453270,16542370,16452370,16325470,16235470,
     16324570,16234570],[[5,4,7,6,2,3,0,1,13,12,15,14,10,11,8,9],[13,12,15,14,10,11,8,9,5,4,7,6,2,3,0,1],[6,7,4,5,1,0,
     3,2,14,15,12,13,9,8,11,10],[10,11,8,9,13,12,15,14,2,3,0,1,5,4,7,6]]⟩,
   [
 ⟨[],reach 2 0 [2,3],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify25 : checkNode 8 2 reps base prev25 node25 := by decide +kernel

def prev26 := extend prev25 node25

-- R has order 2 and index 192 in its normalizer, with representatives 42 to 47.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node26 : Node :=
  ⟨⟨[67452301],[⟨0,[76543210,67452301],[],[1,10]⟩]⟩,
   [67543210,76453210,54763210,76542310,76325410,76543201,76541032,1234567,23456710,32105476],
   b [b [b [b [b [b [b [b [old],100],b [b [up 25 61705432 [10,11]],12112],100],110,120,100],b [b [b [b [18182],100],
     b [b [up 23 32541076 [11,10]],123142],100],14132,b [112,112,108142],100],110,120,100],130,140,110,120,100],
     b [b [b [b [191643,b [b [up 24 67542310 [11,10]],12112],100],110,120,100],b [b [b [b [17172],100],
     b [b [up 19 54672310 [11,10]],1261453],100],145162,b [112,112,1071643],100],110,120,100],16152,b [132,132,19162,
     b [142,142,169162,12132],100],110,120,100],130,140,110,120,100],150,160,130,140,110,120,100],
   b [b [b [b [b [b [b [b [e],100],b [b [e],12112],100],110,120,100],b [b [b [b [18182],100],b [b [e],123142],100],
     14132,b [112,112,108142],100],110,120,100],130,140,110,120,100],b [b [b [b [191643,b [b [e],12112],100],110,120,
     100],b [b [b [b [17172],100],b [b [e],1261453],100],145162,b [112,112,1071643],100],110,120,100],16152,b [132,132,
     19162,b [142,142,169162,12132],100],110,120,100],130,140,110,120,100],150,160,130,140,110,120,100],
   ⟨[1765432,23765410],[10111000,10011100,100000100,10001110,100000010,10000111,1111110,111011101,1010111011,
     11001101111],[76543210,67543210,76453210,67453210,54763210,45763210,54673210,45673210,76542310,67542310,76452310,
     67452310,54762310,45762310,54672310,45672310,76325410,67325410,76235410,67235410,32765410,23765410,32675410,
     23675410,76324510,67324510,76234510,67234510,32764510,23764510,32674510,23674510,54327610,45327610,54237610,
     45237610,32547610,23547610,32457610,23457610,54326710,45326710,54236710,45236710,32546710,23546710,32456710,
     23456710,76541032,67541032,76451032,67451032,54761032,45761032,54671032,45671032,76540132,67540132,76450132,
     67450132,54760132,45760132,54670132,45670132,76105432,67105432,76015432,67015432,10765432,1765432,10675432,
     1675432,76104532,67104532,76014532,67014532,10764532,1764532,10674532,1674532,54107632,45107632,54017632,45017632,
     10547632,1547632,10457632,1457632,54106732,45106732,54016732,45016732,10546732,1546732,10456732,1456732,76321054,
     67321054,76231054,67231054,32761054,23761054,32671054,23671054,76320154,67320154,76230154,67230154,32760154,
     23760154,32670154,23670154,76103254,67103254,76013254,67013254,10763254,1763254,10673254,1673254,76102354,
     67102354,76012354,67012354,10762354,1762354,10672354,1672354,32107654,23107654,32017654,23017654,10327654,1327654,
     10237654,1237654,32106754,23106754,32016754,23016754,10326754,1326754,10236754,1236754,54321076,45321076,54231076,
     45231076,32541076,23541076,32451076,23451076,54320176,45320176,54230176,45230176,32540176,23540176,32450176,
     23450176,54103276,45103276,54013276,45013276,10543276,1543276,10453276,1453276,54102376,45102376,54012376,
     45012376,10542376,1542376,10452376,1452376,32105476,23105476,32015476,23015476,10325476,1325476,10235476,1235476,
     32104576,23104576,32014576,23014576,10324576,1324576,10234576,1234576],[[69,68,71,70,66,67,64,65,77,76,79,78,74,
     75,72,73,85,84,87,86,82,83,80,81,93,92,95,94,90,91,88,89,56,57,58,59,60,61,62,63,48,49,50,51,52,53,54,55,117,116,
     119,118,114,115,112,113,125,124,127,126,122,123,120,121,133,132,135,134,130,131,128,129,141,140,143,142,138,139,
     136,137,104,105,106,107,108,109,110,111,96,97,98,99,100,101,102,103,165,164,167,166,162,163,160,161,173,172,175,
     174,170,171,168,169,181,180,183,182,178,179,176,177,189,188,191,190,186,187,184,185,152,153,154,155,156,157,158,
     159,144,145,146,147,148,149,150,151,11,10,9,8,15,14,13,12,3,2,1,0,7,6,5,4,27,26,25,24,31,30,29,28,19,18,17,16,23,
     22,21,20,43,42,41,40,47,46,45,44,35,34,33,32,39,38,37,36],[21,20,23,22,18,19,16,17,29,28,31,30,26,27,24,25,37,36,
     39,38,34,35,32,33,45,44,47,46,42,43,40,41,8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7,101,100,103,102,98,99,96,97,109,
     108,111,110,106,107,104,105,129,128,131,130,134,135,132,133,137,136,139,138,142,143,140,141,120,121,122,123,124,
     125,126,127,112,113,114,115,116,117,118,119,149,148,151,150,146,147,144,145,157,156,159,158,154,155,152,153,177,
     176,179,178,182,183,180,181,185,184,187,186,190,191,188,189,168,169,170,171,172,173,174,175,160,161,162,163,164,
     165,166,167,59,58,57,56,63,62,61,60,51,50,49,48,55,54,53,52,75,74,73,72,79,78,77,76,67,66,65,64,71,70,69,68,91,90,
     89,88,95,94,93,92,83,82,81,80,87,86,85,84]]⟩,
   [
 ⟨[67541032,76321054,54231076],mark 42,[0,1014,101,1033,104,101,101,104,1021,10213,1033,10124,0,10033,1031,1032,104,0,
     10033,1022,1002,10101,103,1002,1023,102,104,1023,1002,10031,0,1002,102,10101,10022,0,104,1021,103,1033,10101,102,
     1031,1032,103,104,10134,0,104,0,1032,10,10,1014,1014,10,10033,1022,1024,1032,1034,1033,0,10003,0,1014,1021,10013,
     100,1021,1021,100,1012,1031,1031,1014,0,100,100,10003,100,1012,1023,100,1002,1014,1002,0,1012,100,100,0,1014,1002,
     1013,1002,0,1014,1012,10031,100,1012,1012,100,101,1013,1013,1032,0,100,100,10033,104,0,10003,102,102,1032,10101,
     102,103,10,1031,103,1034,10013,0,103,10,10101,10101,0,100,101,10033,100,1032,10,10213,1032,101,100,100,0,100,103,
     0,100,102,1014,10001,1031,103,100,100,1021,10022,0,102,101,1002,10101,1002,1013,104,1012,0,10033,1002,0,1002,1021,
     1023,10033,10,1012,100,101,0,100,10,103,10033,1033,1032,100,100,101,1034,0,10,1012]⟩,
 ⟨[67541032,67231054],reach 0 6 [0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
     0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
     0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100,1021,10122,100,
     1001012,1013,10001,102,10122,100,100,1021,100012,102,1001012,101,10121,1002,10101,1002,103,100201,1012,10202,
     10101,1002,10121,1002,1012,10202,10,100201,100,101,1000202,100,10,10101,1012,102121,1000202,100,100,101,10101,
     102121,10,10101]⟩,
 ⟨[45760132,76321054],mark 43,[0,10102122,1012022,102122,103,1000202,101202,103,1012022,101,101,1012202,101202,101,
     1013,m 0 10 [101,12,120],103,m 0 16 [120,122,101],1001,1001,1002,10021,10102,1002,1001,102,103,102021,1002,0,
     10021,1002,102,101022,10022,1021,103,1001,m 0 10 [10121,12,1103],1001,100122,102,0,10022,1001,103,1001,101202,103,
     m 0 10 [10,12,1210],101202,10,10,1002122,1002122,10,101202,101,101,1002122,102022,0,102122,102022,0,1010122,
     100212,1012,100,1001,101202,100,100122,1021,1012,100122,1001,100,100,m 0 10 [1021,12,1101],100,1001,m 0 16 [1120,
     122,10],100,1002,10012,1002,10012,102021,100,100,1001,101012,1002,0,1002,0,101012,10021,10021,100,102021,1001,100,
     10012,10012,10012,10012,1001,100,100,m 0 168 [1021,112,10],103,m 0 10 [102,12,1013],1001,102,102,101022,100212,
     102,101202,10,1001,1001,10022,0,1012,10022,10,1001,1001,101,100,101202,m 0 14 [1120,122,101],100,1001,10,0,1001,
     1000202,100,100,101202,100,101202,1001,100,102,101202,10022,0,m 0 10 [10123,12,103],100,100,1001,10022,1012,102,
     100122,1002,10012,1002,0,103,1001,102021,1001,1002,10012,1002,10102,m 0 10 [12101,12,1023],1001,10,1001,100,
     101202,1002122,100,10,1001,1001,0,m 0 14 [101212,122,10],100,100,101202,1001,101,10,1001]⟩,
 ⟨[67541032,23017654],mark 44,[0,1013,101,102,103,101,101,103,10212,10121,102,10212,0,1002,1002,1012,103,m 0 1 [11,110,
     11201],1002,1002,101021,10101,1021,m 0 101 [11,1023,1100],1002,1002,103,m 0 116 [11,101,1203],10101,101021,
     m 0 1 [11,102,1012],10101,101012,10101,10101,m 0 1 [11,1002,110],103,100121,m 0 114 [120,1120,112],102,10101,
     m 0 116 [11,120,101],101012,1012,100121,103,1023,m 0 1 [11,1021,101213],103,0,1012,10,10,1002,1002,10,1002,1002,
     1002,1002,1002,102,0,1002,m 0 1 [11,100,1120],1013,1021,101012,100,m 0 101 [11,10123,1023],100121,100,10001,
     101012,m 0 114 [110,10,112],1013,m 0 1 [11,1012,102],100,100,100121,100,m 0 116 [11,1201,10],1002,100,101021,1013,
     10001,m 0 1 [11,1203,10213],1002,100,100,m 0 1 [11,11203,1101],1013,101021,m 0 101 [11,120,1021],1012,m 0 1 [11,
     10,11200],1013,1012,101021,100,1002,m 0 1089 [102,110,112],100,101,m 0 116 [11,100,1210],101021,1012,m 0 1 [11,
     11023,1010],100,100,1002,103,m 0 1 [11,101,11210],100121,102,m 0 101 [11,1020,1001],1012,10101,101012,
     m 0 114 [103,1103,112],10,102,100121,10101,101012,m 0 1 [11,10203,1001],1012,10,10101,1021,0,100,101,1002,100,
     1012,10,10121,1012,101,100,100,0,100,100121,m 0 1 [11,102123,10],100,101012,1013,1021,m 0 116 [11,1023,1012],
     100121,100,100,m 0 101 [11,10212,103],1021,m 0 1 [11,1200,10021],101012,101,m 0 101 [11,11210,101],10101,1021,
     101021,103,1002,m 0 106 [11,1012,1023],1002,10101,m 0 1 [11,1202,1013],101021,1021,m 0 116 [11,1012,1023],1002,10,
     1002,100,101,0,100,10,1002,1002,102,1002,100,100,101,1002,0,10,1002]⟩,
 ⟨[45760132,1327654,67453210],mark 45,[0,10202,10202,0,104,1012,102,104,10202,101,101,10202,1023,101,1013,102,104,
     10103,1001,1001,100103,1032,1024,100103,1001,1001,104,10103,1023,100103,100103,102,100103,1012,10123,100103,104,
     1001,10103,1001,10132,100103,100103,10124,1001,104,1001,10103,103,102,1023,10,10,10202,10202,10,1012,101,101,102,
     10202,0,0,10202,100103,1024,1032,100103,100,1001,1003,100,1023,100103,100103,102,1001,100,100,1003,100,1001,1003,
     100,100103,1012,10123,100103,1003,100,100,1001,10124,100103,100103,10132,100103,1012,10123,100103,100,1003,1001,
     100,1012,100103,100103,10123,1001,100,100,1003,104,10103,1001,1001,100103,1012,10123,100103,10103,10,103,1001,
     10123,100103,100103,1012,10,1001,1001,101,100,0,0,100,1001,10,103,102,102,100,100,102,100,1003,1001,100,100103,
     102,1023,100103,1003,100,100,1001,1023,100103,100103,102,100103,1023,102,100103,104,1001,10103,1001,1023,100103,
     100103,102,10103,103,10,1001,100,1012,1012,100,10,1001,1001,103,0,100,100,0,102,101,10,102]⟩,
 ⟨[67541032,76321054],reach 0 6 [0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
     0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
     0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100,1021,m 0 1 [11,
     12,10],100,102,1013,10001,m 0 10 [11,12,1012],m 0 10 [11,12,103],100,100,1021,10022,m 0 1 [11,12,10123],102,101,
     1002,10101,1002,m 0 10 [11,12,101],103,1012,m 0 1 [11,12,102],10202,1002,m 0 1 [11,12,1013],1002,1021,m 0 10 [11,
     12,1023],10202,10,1012,100,101,m 0 1 [11,12,1022],100,10,10101,10101,m 0 10 [11,12,1021],m 0 14 [121,122,10],100,
     100,101,10101,m 0 1 [11,12,10213],10,1012]⟩,
 ⟨[67105432],reach 0 6 [0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
     0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
     0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100,1012,1000101,100,1011,
     1000001,1000011,1010111,1000101,100,100,101,1000011,1010111,1011,1000001,10011,101,10011,100100111,102,10101,
     10101,1000101,10011,100100111,10011,101,10101,1000101,10,10101,100,10001,10101,100,10,10111,1001011,101011111,
     10101,100,100,10101,1001011,101011111,10,10111]⟩,
 ⟨[45761032],reach 0 4 [0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
     0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10010111,
     10001,10001,10010111,100,10001,1012,100,10001,10010111,10010111,10001,101,100,100,10011,102,10101,10101,10112,
     100101,1001011,1001011,100101,10101,10,1011,10101,1001011,100101,100101,1001011,10,10001,101,1011,100,10101,10101,
     100,101,10,1011,10001,10101,100,100,10101,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
     0,0,0,0,0,0,0,0,0,0,0,0]⟩,
 ⟨[76540132],reach 0 4 [0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
     0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
     m 1 15 [10102,102],10111,1012,m 1 14 [101,1002],100,10011,10011,100,101112,m 1 13 [10102,10],m 1 164 [1102,102],
     101,10011,100,100,10011,102,m 1 14 [10,110],m 1 11 [10012,1012],1011,1010111,10001,10001,1010111,m 1 114 [102,
     1102],10,10112,m 1 1 [10012,101],10101,1010111,1010111,10101,10,10101,10101,1011,100,10001,101,100,10101,10,1011,
     10101,10001,100,100,101,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
     0,0,0]⟩,
 ⟨[67540132],reach 0 4 [0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
     0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1001,1001,
     100001,1012,100,10011,10011,100,1001,1001,101,100001,10011,100,100,10011,102,101011,1001,1001,10101,1001001,
     1001001,10101,101011,10,1001,1001,1001001,10101,10101,1001001,10,10012,1001,1011,100,1001,10012,100,10012,10,1011,
     1001,1001,100,100,10012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
     0,0,0]⟩,
 ⟨[45760132,1327654],mark 46,[0,10202,10202,m 4 1 [11,12,10],103,1012,102,103,10202,101,101,10202,m 3 12 [101,120],101,
     1013,102,103,m 0 158 [1101,102,1020],1001,1001,101202,100201,1023,m 0 13 [10120,110,1012],1001,1001,103,
     m 0 1364 [10,11201,123],100102,101202,m 0 1024 [120,101,12],102,101202,1012,10202,m 0 1024 [1200,1001,12],103,
     1001,m 0 13 [12010,102,110],1001,10202,m 0 12 [1020,1103,102],101202,10123,1001,103,1001,m 0 1426 [1101,1203,12],
     103,102,m 3 12 [10,102],10,10,10202,10202,10,1012,101,101,102,10202,0,m 4 1 [11,12,1013],10202,101202,1023,100102,
     m 0 1868 [120,1013,123],100,1001,m 0 1426 [110,1201,12],100,100201,m 0 158 [102,1103,1201],101202,102,1001,100,
     100,m 0 13 [1002,10123,1000],100,1001,m 0 1194 [101,1203,112],100,m 0 12 [10201,100,120],1012,10202,101202,
     m 0 12 [1200,102,1101],100,100,1001,10123,m 0 1024 [10102,10,12],101202,10202,101202,1012,10202,m 0 1564 [1201,
     103,12],100,m 0 12 [11002,11012,10],1001,100,1012,101202,m 0 1364 [1201,10,123],10202,1001,100,100,m 0 167 [1002,
     11023,103],103,m 0 1868 [1101,120,123],1001,1001,m 0 1426 [10102,10,12],1012,10202,101202,m 0 1024 [11020,102,12],
     10,1001,1001,10202,101202,m 0 13 [1020,1001,1203],1012,10,1001,1001,101,100,0,m 4 1 [11,12,1120],100,1001,10,
     m 3 12 [102,101],102,102,100,100,102,100,m 0 15 [1002,11023,103],1001,100,m 0 12 [110120,10,1102],102,100201,
     101202,m 0 13 [10023,11023,10],100,100,1001,100201,101202,m 0 1024 [11012,100,12],102,m 0 1564 [120,101,12],
     100102,102,101202,103,1001,m 0 186 [103,1201,1123],1001,100102,m 0 1364 [120,1013,123],101202,102,m 0 158 [10,
     11012,1202],1001,10,1001,100,1012,1012,100,10,1001,1001,m 3 12 [1102,10],m 4 1 [11,12,120],100,100,0,102,101,10,
     102]⟩,
 ⟨[45760132,32016754],mark 47,[0,10102,10102,102,103,1002,1002,103,10102,101,101,10102,m 3 13 [110,12],101,1002,
     m 3 10 [101,12],103,m 3 1564 [10,11],1001,1001,m 2 17 [113,10],100000101,100000101,m 2 1057 [11,10],1001,1001,103,
     m 3 189 [103,11],100000101,m 2 1 [11,102],m 2 1037 [11,10],100000101,m 2 159 [11,10],100000101,100000101,
     m 2 119 [113,10],103,1001,m 3 14 [102,11],1001,100000101,m 2 109 [113,10],m 2 1 [11,1002],100000101,1001,103,102,
     m 3 147 [103,113],103,m 3 10 [10,12],m 3 12 [10,121],10,10,1002,1002,10,1002,101,101,1002,1002,0,102,1002,
     m 2 1 [11,100],100000101,100000101,m 2 134 [12,103],100,1001,m 3 147 [101,113],100,100000101,m 2 102 [11,102],
     m 2 101 [11,100],100000101,1001,100,100,m 3 14 [1021,11],100,1001,m 3 158 [110,12],100,m 2 112 [11,100],100000101,
     100000101,m 2 101 [11,120],m 3 118 [102,12],100,100,1001,100000101,m 2 102 [11,100],m 2 1 [11,1021],100000101,
     m 2 1 [11,10],100000101,100000101,m 2 142 [12,101],100,m 3 189 [102,11],1001,100,100000101,m 2 101 [11,103],
     m 2 103 [113,10],100000101,1001,100,100,m 3 158 [101,12],103,m 3 14 [10,11],1001,102,m 2 142 [12,100],100000101,
     100000101,m 2 1067 [11,10],m 3 1426 [10,11],10,102,1001,100000101,m 2 1 [11,10013],m 2 18 [112,103],100000101,10,
     1001,1001,101,100,m 3 12 [120,121],m 3 10 [1012,12],100,1001,10,0,1001,1002,100,100,1002,100,m 3 198 [101,121],
     1001,100,m 2 112 [11,10],100000101,100000101,m 2 1 [11,1010],m 3 14 [1013,11],100,100,1001,100000101,m 2 123 [113,
     10],m 2 102 [11,103],100000101,m 2 142 [12,10],100000101,100000101,m 2 1 [11,1013],103,1001,m 3 118 [103,12],1001,
     100000101,m 2 18 [112,100],m 2 101 [11,101],100000101,m 3 158 [10,12],1001,10,1001,100,1002,1002,100,10,1001,1001,
     0,m 3 10 [102,12],100,100,m 3 12 [102,121],1001,101,10,1001]⟩,
 ⟨[76105432],reach 0 6 [0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
     0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
     0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100,1000101,m 0 1 [1001101,
     111,10],100,1001,1000101,1001,m 2 1 [1101,111],m 0 10 [101100,111,102],100,100,1000101,1001,m 2 14 [1110,11],1001,
     1000101,101,100011011,10011,m 2 1 [110,111],102,1000101,m 0 1 [1011010,111,1011],10101,10011,m 2 16 [110,11],101,
     100011011,m 0 14 [1010110,11,101],10101,10,1000101,100,1000101,m 0 1 [110100,111,101],100,10,10001011,101011,
     m 2 164 [10,111],m 0 14 [101002,11,10],100,100,1000101,101011,m 2 1464 [10,11],10,10001011]⟩,
 ⟨[67541032],reach 0 4 [0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
     0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,m 5 1 [11,
     10],1012,10001,m 1 1 [11,10],100,m 0 11 [11,1000101,1010],m 0 101 [11,1000101,1010],100,101,m 5 11 [11,102],
     m 1 11 [11,102],100012,m 0 1 [11,1000101,1010],100,100,m 0 16 [11,10100,1000],102,m 5 1 [11,101],m 1 1 [11,101],
     100101,m 0 101 [11,1010100,1001],10101,10101,m 0 11 [11,1010100,1001],m 5 11 [11,1012],10,1001012,m 1 11 [11,
     1012],10101,m 0 10 [11,110010,1001],m 0 1 [11,110010,1001],10101,10,10101,10101,m 3 1 [11,10],100,101,m 3 10 [11,
     101],100,10101,10,m 3 10 [11,10],10101,101,100,100,m 3 1 [11,101],0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
     0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
 ⟨[45760132],reach 0 4 [0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
     0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,m 2 1 [11,
     10],100000101,100000101,m 2 156 [11,100],100,m 3 189 [1102,11],1001,100,100000101,m 2 101 [11,102],m 2 103 [112,
     10],100000101,1001,100,100,m 3 1394 [110,11],102,m 3 14 [10,11],1001,1001,m 2 169 [11,100],100000101,100000101,
     m 2 1067 [11,10],m 3 1426 [10,11],10,1001,1001,100000101,m 2 1 [11,10012],m 2 112 [11,101],100000101,10,1001,1001,
     101,100,m 10 1 [11,10],m 10 103 [100,10],100,1001,10,m 11 1 [11,10],1001,m 4 10 [100,10,1010],100,100,m 4 13 [100,
     10,1001],0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
 ⟨[],reach 0 2 [0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
     101,m 13 1 [10],m 13 12 [10],10,10,m 7 1 [10],m 7 10 [10],10,m 8 1 [10],m 9 1 [10],m 9 12 [10],m 8 13 [101],
     m 7 137 [10],m 14 1 [10],m 14 10 [10],m 7 17 [101],m 12 1 [10],m 6 1 [10],m 6 13 [101],m 12 13 [101],100,
     m 10 14 [100,10],m 10 104 [100,10],100,m 6 15 [101],m 12 15 [101],m 12 11 [10],m 6 11 [10],m 10 168 [100,10],100,
     100,m 10 114 [100,10],100,m 10 186 [100,101],m 10 124 [100,10],100,m 12 12 [10],m 6 123 [101],m 6 12 [10],
     m 12 123 [101],m 10 1268 [100,10],100,100,m 10 148 [100,101],m 6 125 [101],m 12 102 [10],m 12 125 [101],
     m 6 102 [10],0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
     0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify26 : checkNode 8 2 reps base prev26 node26 := by decide +kernel

def prev27 := extend prev26 node26

set_option maxHeartbeats 1000000 in
theorem value : a 8 = 50 := by
  let : Fact (8 ≤ 10) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h0 : Known 8 reps prev0 := initial _ _
  have h1 : Known 8 reps prev1 := add_node validBook validBase h0 verify0
  have h2 : Known 8 reps prev2 := add_node validBook validBase h1 verify1
  have h3 : Known 8 reps prev3 := add_node validBook validBase h2 verify2
  have h4 : Known 8 reps prev4 := add_node validBook validBase h3 verify3
  have h5 : Known 8 reps prev5 := add_node validBook validBase h4 verify4
  have h6 : Known 8 reps prev6 := add_node validBook validBase h5 verify5
  have h7 : Known 8 reps prev7 := add_node validBook validBase h6 verify6
  have h8 : Known 8 reps prev8 := add_node validBook validBase h7 verify7
  have h9 : Known 8 reps prev9 := add_node validBook validBase h8 verify8
  have h10 : Known 8 reps prev10 := add_node validBook validBase h9 verify9
  have h11 : Known 8 reps prev11 := add_node validBook validBase h10 verify10
  have h12 : Known 8 reps prev12 := add_node validBook validBase h11 verify11
  have h13 : Known 8 reps prev13 := add_node validBook validBase h12 verify12
  have h14 : Known 8 reps prev14 := add_node validBook validBase h13 verify13
  have h15 : Known 8 reps prev15 := add_node validBook validBase h14 verify14
  have h16 : Known 8 reps prev16 := add_node validBook validBase h15 verify15
  have h17 : Known 8 reps prev17 := add_node validBook validBase h16 verify16
  have h18 : Known 8 reps prev18 := add_node validBook validBase h17 verify17
  have h19 : Known 8 reps prev19 := add_node validBook validBase h18 verify18
  have h20 : Known 8 reps prev20 := add_node validBook validBase h19 verify19
  have h21 : Known 8 reps prev21 := add_node validBook validBase h20 verify20
  have h22 : Known 8 reps prev22 := add_node validBook validBase h21 verify21
  have h23 : Known 8 reps prev23 := add_node validBook validBase h22 verify22
  have h24 : Known 8 reps prev24 := add_node validBook validBase h23 verify23
  have h25 : Known 8 reps prev25 := add_node validBook validBase h24 verify24
  have h26 : Known 8 reps prev26 := add_node validBook validBase h25 verify25
  have h27 : Known 8 reps prev27 := add_node validBook validBase h26 verify26
  exact classify (n := 8) (p := 2) (ds := reps) (s := base) (prev := prev27)
    (by decide) (by decide) (Or.inl ⟨3,rfl⟩) validBook validBase h27
    (List.mem_append_right _ List.mem_cons_self)

end D8

/-! ### Degree 9 -/

namespace D9

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def reps : Book := [
  ⟨[768354210,687354021,501486732],[⟨0,[876543210,687354021,501486732,150648273,423851067,130857264,342185706,
     504632178,140736285],[768354210,312567840],[1,11,12,112,122,1120,1122,1221,11200,10,121]⟩,⟨1,[876543210,312567840,
     412386750,748521360,512478630,657321480,163584720,548613270],[768354210,563247810],[1,11,110,111,1100,1110,1111,
     11001,10,110011]⟩,⟨2,[876543210,563247810,384256710,237846510,475238610,246758310,258637410],[768354210],[1,11,
     110,111,1100,1110,11100,10]⟩,⟨3,[876543210,768354210,687435210],[],[1,10,100]⟩]⟩,
  ⟨[687354021,501486732],[⟨0,[876543210,687354021,501486732,150648273,423851067,231756084,342185706,504632178,
     42837165],[312567840,842716530],[1,10,11,101,111,1010,1011,1110,10100,110,101101]⟩,⟨1,[876543210,312567840,
     842716530,748521360,368142570,163584720,427536180,326781450],[635724810],[1,10,11,100,110,1000,10000,10001,101]⟩,
     ⟨2,[876543210,635724810,547382610,723468510,384256710,462875310,258637410],[],[1,10,100,1000,10000,100000,
     1000000]⟩]⟩,
  ⟨[856743210,678534120,687354021,285104763],[⟨0,[876543210,687354021,285104763,867453012,528410376,165203784,
     258014367,516320478,172063485],[856743210,678534120,354761280],[1,12,13,121,123,131,1213,1231,1233,10,11,1323]⟩,
     ⟨1,[876543210,678534120,354761280,453782160,176548230,671532840],[856743210,354728610,854763210],[1,11,12,121,122,
     1212,10,1121,1222]⟩,⟨2,[876543210,354728610,872563410],[856743210,854763210,356748210],[1,11,111,10,12,1111]⟩,⟨3,
     [876543210,356748210],[856743210,854763210],[1,12,10,11]⟩,⟨4,[876543210,854763210],[856743210],[1,11,10]⟩,⟨5,
     [876543210,856743210],[],[1,10]⟩]⟩,
  ⟨[856743210,687354021,285104763],[⟨0,[876543210,687354021,285104763,768435102,528410376,63215874,852041637,172063485,
     630152748],[354761280,376548210,352761480],[1,11,12,111,112,121,1112,1122,11121,1212,11101,12012]⟩,⟨1,[876543210,
     354761280,176548230],[376548210,854763210,852763410],[1,10,100,11,1000,1002]⟩,⟨2,[876543210,852763410,872543610],
     [376548210,854763210,856743210],[1,12,121,10,11,1222]⟩,⟨3,[876543210,376548210],[854763210,856743210],[1,10,11,
     12]⟩,⟨4,[876543210,854763210],[856743210],[1,10,11]⟩,⟨5,[876543210,856743210],[],[1,10]⟩]⟩,
  ⟨[678534120,687354021,285104763],[⟨0,[876543210,687354021,285104763,867453012,528410376,165203784,258014367,
     516320478,172063485],[678534120,354761280],[1,11,12,110,112,120,1102,1120,1122,10,1212]⟩,⟨1,[876543210,678534120,
     354761280,453782160,176548230,671532840],[354728610,854763210],[1,10,11,110,111,1101,1010,1111]⟩,⟨2,[876543210,
     354728610,872563410],[854763210,356748210],[1,10,100,11,1000]⟩,⟨3,[876543210,356748210],[854763210],[1,11,10]⟩,⟨4,
     [876543210,854763210],[],[1,10]⟩]⟩,
  ⟨[658734120,687354021,285104763],[⟨0,[876543210,687354021,285104763,865473012,528410376,167203584,251084367,
     716320458,172063485],[658734120,354761280],[1,11,12,110,112,120,1102,1120,1122,10,1212]⟩,⟨1,[876543210,658734120,
     354761280,473582160,176548230,651732840],[354728610,854763210],[1,10,11,110,111,1101,1010,1111]⟩,⟨2,[876543210,
     354728610,872563410],[854763210,356748210],[1,10,100,11,1000]⟩,⟨3,[876543210,356748210],[854763210],[1,11,10]⟩,⟨4,
     [876543210,854763210],[],[1,10]⟩]⟩,
  ⟨[687354021,285104763],[⟨0,[876543210,687354021,285104763,768435102,528410376,63215874,852041637,172063485,
     630152748],[354761280,354728610],[1,10,11,100,101,110,1001,1011,10010,1101,1001010]⟩,⟨1,[876543210,354761280,
     176548230],[354728610,854763210],[1,10,100,11,1000]⟩,⟨2,[876543210,354728610,872563410],[854763210,356748210],[1,
     10,100,11,1000]⟩,⟨3,[876543210,356748210],[854763210],[1,11,10]⟩,⟨4,[876543210,854763210],[],[1,10]⟩]⟩,
  ⟨[854762310,687354021,358206741],[⟨0,[876543210,687354021,768435102,835620174,548627103,583062417,827430156,
     643701285,364170528],[854762310,362871450,374168250],[1,11,111,112,1110,1112,1120,1121,11121,10,1122,11011]⟩,⟨1,
     [876543210,362871450,243851670,124365780,471385260,547128630,651287340,765138420],[854762310,842375610],[1,11,110,
     111,1101,1111,11010,11011,10,112]⟩,⟨2,[876543210,854762310,842375610,837426510,863257410,825634710],[],[1,10,11,
     101,110,1010]⟩]⟩,
  ⟨[687354021,358206741],[⟨0,[876543210,687354021,768435102,835620174,583062417,643701285,364170528,754812063,
     475281306],[362871450,617325840],[1,10,100,101,1001,1010,10010,10100,100100,1011,101010]⟩,⟨1,[876543210,362871450,
     617325840,124365780,578614230,256148370,741583620,482573160],[863257410],[1,10,11,100,101,110,111,1001,1010]⟩,⟨2,
     [876543210,863257410,837426510],[],[1,10,100]⟩]⟩,
  ⟨[435687210,678453120,687354021,402617583],[⟨0,[876543210,687354021,402617583,867345012,240761358,802513647,
     510728364,420716385,150782346],[435687210,578423160],[1,12,13,121,123,130,132,1213,1231,10,123123]⟩,⟨1,[876543210,
     578423160,634827150,475213680,832517640,531467820],[435687210,436287510],[1,11,110,111,1101,11011,10,110111]⟩,⟨2,
     [876543210,436287510,875243610],[435687210],[1,11,110,10]⟩,⟨3,[876543210,435687210],[],[1,10]⟩]⟩,
  ⟨[435687210,687354021,402617583],[⟨0,[876543210,687354021,402617583,768435102,240761358,802513647,510728364,24176835,
     51872436],[435687210,875243610,476513280],[1,11,12,111,112,120,121,1112,1121,10,112112,112121]⟩,⟨1,[876543210,
     476513280,835617240],[435687210,875243610],[1,12,120,10,11]⟩,⟨2,[876543210,875243610,436287510],[435687210],[1,11,
     110,10]⟩,⟨3,[876543210,435687210],[],[1,10]⟩]⟩,
  ⟨[678453120,687354021,402617583],[⟨0,[876543210,687354021,402617583,867345012,240761358,510728364,135280647,
     420716385,150782346],[678453120,578423160],[1,11,12,110,112,121,122,1102,1120,10,112012]⟩,⟨1,[876543210,678453120,
     578423160,476513280,278463150,176583240],[875243610],[1,10,11,110,1101,11010,101]⟩,⟨2,[876543210,875243610,
     872643510],[],[1,10,100]⟩]⟩,
  ⟨[534867120,687354021,402617583],[⟨0,[876543210,687354021,402617583,453786012,240761358,601423857,510728364,
     167042385,51872436],[534867120,875243610],[1,11,12,110,112,120,121,1102,1121,10,112112]⟩,⟨1,[876543210,534867120,
     234857160,176583240,634827150,476513280],[875243610],[1,10,101,1010,1011,10110,11]⟩,⟨2,[876543210,875243610,
     872643510],[],[1,10,100]⟩]⟩,
  ⟨[687354021,402617583],[⟨0,[876543210,687354021,402617583,768435102,240761358,510728364,135280647,24176835,51872436],
     [875243610,476513280],[1,10,11,100,101,110,111,1001,1010,101001,101010]⟩,⟨1,[876543210,476513280,176583240],
     [875243610],[1,11,111,10]⟩,⟨2,[876543210,875243610,872643510],[],[1,10,100]⟩]⟩,
  ⟨[354768210,678534120,687354021,561480372],[⟨0,[876543210,687354021,561480372,156048237,417852063,174063285,
     237156048,741285306,327651084],[354768210,678534120,372561480],[1,12,13,123,133,1230,1232,1233,1331,10,11,132]⟩,
     ⟨1,[876543210,678534120,372561480,273516840,852741630,471582360],[354768210],[1,11,12,112,120,121,10]⟩,⟨3,
     [876543210,354768210],[],[1,10]⟩]⟩,
  ⟨[354768210,687354021,561480372],[⟨0,[876543210,687354021,561480372,156048237,417852063,174063285,237156048,
     741285306,528630174],[354768210,372561480],[1,11,12,112,122,1120,1121,1122,1221,10,121]⟩,⟨1,[876543210,372561480,
     852741630],[354768210],[1,11,110,10]⟩,⟨3,[876543210,354768210],[],[1,10]⟩]⟩,
  ⟨[678534120,687354021,561480372],[⟨0,[876543210,687354021,561480372,156048237,417852063,237156048,741285306,
     327651084,306741285],[678534120,372561480],[1,11,12,112,122,1121,1122,1220,11212,10,121]⟩,⟨1,[876543210,678534120,
     372561480,273516840,471582360,174528630],[],[1,10,11,101,110,111]⟩]⟩,
  ⟨[453786120,687354021,561480372],[⟨0,[876543210,687354021,561480372,156048237,417852063,273084165,237156048,
     741285306,528630174],[453786120,372561480],[1,11,12,112,122,1120,1121,1122,1221,10,121]⟩,⟨1,[876543210,453786120,
     372561480,651732840,174528630,258714360],[],[1,10,11,101,111,1011]⟩]⟩,
  ⟨[687354021,561480372],[⟨0,[876543210,687354021,561480372,156048237,417852063,237156048,741285306,528630174,
     306741285],[372561480],[1,10,11,101,111,1010,1011,1110,10101,110]⟩,⟨1,[876543210,372561480,174528630],[],[1,10,
     100]⟩]⟩,
  ⟨[543876210,786453120,852741630,327165840,687354021,21687354],[⟨0,[876543210,687354021,21687354,678345012,285174063,
     102768435,21354687,84732516,435102768],[543876210,327165840],[1,14,15,141,142,145,150,153,155,10,13]⟩,⟨1,
     [876543210,327165840,624138570,582471360,786453120,852741630,237615480,318264750],[543876210],[1,11,110,111,1101,
     1110,11011,11101,10]⟩,⟨3,[876543210,543876210],[],[1,10]⟩]⟩,
  ⟨[543876210,786453120,852741630,687354021,21687354],[⟨0,[876543210,687354021,21687354,678345012,285174063,102768435,
     21354687,435102768,258147036],[543876210,852741630],[1,13,14,131,132,134,140,144,1312,10,12]⟩,⟨1,[876543210,
     852741630,582471360,786453120],[543876210],[1,11,110,1101,10]⟩,⟨3,[876543210,543876210],[],[1,10]⟩]⟩,
  ⟨[453786120,741852630,327165840,687354021,21687354],[⟨0,[876543210,687354021,21687354,345678012,174285063,102768435,
     12345678,84732516,528306417],[327165840],[1,13,14,130,131,134,140,142,1314,12]⟩,⟨1,[876543210,327165840,582471360,
     138624570,453786120,615237480,741852630,264318750],[],[1,10,100,1000,10000,100000,1000000,10000000]⟩]⟩,
  ⟨[453786120,741852630,165327840,687354021,21687354],[⟨0,[876543210,687354021,21687354,345678012,174285063,102768435,
     12345678,258147036,462813057],[741852630,165327840],[1,13,14,130,131,134,140,1301,1312,11,12]⟩,⟨1,[876543210,
     741852630,165327840,453786120,624138570,318264750,582471360,237615480],[],[1,10,11,100,101,110,1000,1001]⟩]⟩,
  ⟨[543876210,786453120,687354021,21687354],[⟨0,[876543210,687354021,21687354,678345012,102768435,21354687,435102768,
     120786453,543210876],[543876210,786453120],[1,12,13,121,123,130,133,1213,1233,10,11]⟩,⟨4,[876543210,543876210,
     786453120,453786120],[],[1,10,11,101]⟩]⟩,
  ⟨[453786120,741852630,687354021,21687354],[⟨0,[876543210,687354021,21687354,345678012,174285063,102768435,12345678,
     258147036,528306417],[741852630],[1,12,13,120,121,123,130,1201,1213,11]⟩,⟨1,[876543210,741852630,453786120,
     582471360],[],[1,10,100,1000]⟩]⟩,
  ⟨[543876210,687354021,21687354],[⟨0,[876543210,687354021,21687354,768435102,102768435,21354687,435102768,210876543,
     543210876],[543876210],[1,11,12,111,112,120,122,1112,1122,10]⟩,⟨3,[876543210,543876210],[],[1,10]⟩]⟩,
  ⟨[453786120,687354021,21687354],[⟨0,[876543210,687354021,21687354,345678012,102768435,12345678,786120453,201534867,
     543210876],[453786120],[1,11,12,110,112,120,1102,1120,1122,10]⟩,⟨1,[876543210,453786120],[],[1,10]⟩]⟩,
  ⟨[687354021,21687354],[⟨0,[876543210,687354021,21687354,768435102,102768435,435102768,210876543,543210876,354021687],
     [],[1,10,11,100,101,111,1001,1011,10011]⟩]⟩,
  ⟨[21876543,768354210,453786120,687354021],[⟨0,[876543210,21876543,687354021,354021876,21768354,345678012,435021768,
     435102687,21687435],[768354210,453786120],[1,10,13,100,101,132,1001,1003,1011,11,12]⟩,⟨3,[876543210,768354210,
     453786120,687435210,534678120,345867120],[],[1,10,11,100,101,1001]⟩]⟩,
  ⟨[21876543,768354210,687354021],[⟨0,[876543210,21876543,687354021,354021876,21768354,768435102,435021768,435102687,
     21687435],[768354210],[1,10,12,100,101,122,1001,1002,1011,11]⟩,⟨3,[876543210,768354210,687435210],[],[1,10,
     100]⟩]⟩,
  ⟨[21876543,345678120,687354021],[⟨0,[876543210,21876543,687354021,354021876,12345678,102687354,534867012,867012345,
     435102687],[345678120],[1,10,12,100,101,102,121,1001,1002,11]⟩,⟨1,[876543210,345678120],[],[1,10]⟩]⟩,
  ⟨[21876543,687354021],[⟨0,[876543210,21876543,687354021,354021876,102687354,768435102,435102687,210768435,543210768],
     [],[1,10,11,100,101,111,1001,1011,10011]⟩]⟩]

def base : Start := ⟨687354021,⟨[687354021],[⟨0,[876543210,687354021,768435102],[],[1,10,100]⟩]⟩,[687543210,876354210,
     543876210,786453120,786453201,876210543,768543210,876435210,12345678,453867012]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem validBook : bookOK 9 reps := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem validBase : base.check 9 3 := by decide +kernel

def prev0 : List L := []

-- R has order 1080 and index 4 in its normalizer, with no listed representative.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node0 : Node :=
  ⟨⟨[687354021,768354021,538674021],[⟨3,[876543210,687354021,768435102,853467102,385746210,634578210],[687543210,
     564783210,784563102],[1,10,100,102,1002,1020,1001,1022,100202]⟩,⟨4,[876543210,564783210,784563102,748653210,
     546873102],[687543210,658743102],[1,11,12,111,112,10,121]⟩,⟨5,[876543210,658743102,756843102,857643102],
     [687543210,876543021],[1,11,110,1100,10,111]⟩,⟨0,[876543210,876543021,876543102],[687543210],[1,11,111,10]⟩,⟨6,
     [876543210,687543210,768543210],[],[1,10,100]⟩]⟩,
   [786543210,867543210,875643210,876453210,876534210,876543120,876543201,345678012,456783210,573846021],
   b [b [b [b [b [b [b [b [b [old],100],110,100],120,110,100],130,120,110,100],140,130,120,110,100],
     b [b [b [b [b [b [j 1112 1 [13,10301]],100],110,100],120,110,100],130,120,110,100],b [112,b [13112,b [122,b [102,
     b [10102]],100],110,100],120,110,100],130,120,110,100],140,130,120,110,100],150,b [132,150,b [b [16152,b [14132,
     b [b [b [j 1112 1 [10,1103]],100],b [102,b [10102]],100],110,100],120,110,100],150,b [112,150,b [12112,150,b [122,
     150,b [102,150]],100],110,100],120,110,100],130,120,110,100],140,130,120,110,100],160,150,b [142,160,150,b [132,
     160,150,b [152,160,150,b [112,160,150,b [11112,160,150,b [122,160,150]],100],110,100],120,110,100],130,120,110,
     100],140,130,120,110,100],
   b [b [b [b [b [b [b [b [b [e],100],110,100],120,110,100],130,120,110,100],140,130,120,110,100],b [b [b [b [b [b [e],
     100],110,100],120,110,100],130,120,110,100],b [142,b [132,b [122,b [112,b [102]],100],110,100],120,110,100],130,
     120,110,100],140,130,120,110,100],150,b [152,150,b [b [b [b [b [b [e],100],110,100],120,110,100],b [132,b [122,
     b [112,b [102]],100],110,100],120,110,100],150,b [142,150,b [132,150,b [122,150,b [112,150]],100],110,100],120,
     110,100],130,120,110,100],140,130,120,110,100],160,150,b [162,160,150,b [152,160,150,b [b [b [b [b [b [e],100],
     110,100],b [122,b [112,b [102]],100],110,100],150,b [132,150,b [122,150,b [112,150]],100],110,100],160,150,b [142,
     160,150,b [132,160,150,b [122,160,150]],100],110,100],120,110,100],130,120,110,100],140,130,120,110,100],
   ⟨[837654021,587643021,487653120],[112100210,1102220211,1110222021,1111222222,1220211102,122222,1202020,1221102212,
     111102210,102220002],[876543210,786543210,876543120,786543120],[[0,1,2,3],[1,0,3,2],[2,3,0,1]]⟩,
   [
 ⟨[],reach 0 3 [0,1,2],[0,0,0,0]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify0 : checkNode 9 3 reps base prev0 node0 := by decide +kernel

def prev1 := extend prev0 node0

-- R has order 504 and index 3 in its normalizer, with representatives 0 to 1.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node1 : Node :=
  ⟨⟨[687354021,501486732],[⟨0,[876543210,687354021,501486732,150648273,423851067,231756084,342185706,504632178,
     42837165],[312567840,842716530],[1,10,11,101,111,1010,1011,1110,10100,110,101101]⟩,⟨1,[876543210,312567840,
     842716530,748521360,368142570,163584720,427536180,326781450],[635724810],[1,10,11,100,110,1000,10000,10001,101]⟩,
     ⟨2,[876543210,635724810,547382610,723468510,384256710,462875310,258637410],[],[1,10,100,1000,10000,100000,
     1000000]⟩]⟩,
   [768354210,462875310,534786120,453786201,687435210,547382610,453867120,516204378,856302471,827341506],
   b [b [b [b [b [b [b [b [b [old],b [j 1001 1 [12022,12,10]]],10172,14112],b [b [b [j 1002 5 [10,1122]],
     b [12868107515]],b [102,1286817514],1286817514],1231433,1361343],b [b [b [1236192,113721513],10112,10112],
     b [b [19941253,b [j 101 2 [12,1021]]],b [102,1232192],147214154],1231433,1361343],b [14172,1992152,121133,
     1021133],121313,1361343],140,100,12132,100,100],150,140,100,110,100,100],120,150,140,100,110,100,100],130,120,150,
     140,100,110,100,100],
   b [b [b [b [b [b [b [b [b [e],b [e]],b [b [14102],b [e]],11373113725],b [b [10592182,b [e]],b [119511234,b [e]],
     11856148805],1231363,1361233],b [b [110231193,10321633,10231323],b [18101093,119511234,192710124],1231363,
     1361233],1561213,1561213,1361233],140,100,b [102,102,102,1011103,b [14102,14102,14102,134814774]],100,100],150,
     140,100,110,100,100],120,150,140,100,110,100,100],130,120,150,140,100,110,100,100],
   ⟨[480765321,48657321],[1001010,10000000110,11110111,11000100,1110101,110100101000,110110000,1000100111,100000010,
     100010100101],[876543210,768354210,687435210],[[2,0,1],[1,2,0]]⟩,
   [
 ⟨[768354210],mark 0,[0,0,0]⟩,
 ⟨[],mark 1,[0,m 0 1 [10],m 0 1 [100]]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify1 : checkNode 9 3 reps base prev1 node1 := by decide +kernel

def prev2 := extend prev1 node1

-- R has order 324 and index 4 in its normalizer, with representatives 2 to 6.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node2 : Node :=
  ⟨⟨[687354021,285104763],[⟨0,[876543210,687354021,285104763,768435102,528410376,63215874,852041637,172063485,
     630152748],[354761280,354728610],[1,10,11,100,101,110,1001,1011,10010,1101,1001010]⟩,⟨1,[876543210,354761280,
     176548230],[354728610,854763210],[1,10,100,11,1000]⟩,⟨2,[876543210,354728610,872563410],[854763210,356748210],[1,
     10,100,11,1000]⟩,⟨3,[876543210,356748210],[854763210],[1,11,10]⟩,⟨4,[876543210,854763210],[],[1,10]⟩]⟩,
   [856743210,874563210,376548210,876523410,678534120,786345201,102543687,82347651,345201786,732165408],
   b [b [b [b [b [b [b [b [b [old],b [j 1001 1 [12,10202]]],14681753,151143],b [b [b [j 1112 2 [10,10012]],b [10162]],
     100,b [102,100]],100,141313],b [b [b [138711934,14568152],145410294,14568152],110,12861293,151413],110,100,
     b [12112,12112,110,100]],14132,15142,110,100,120],b [b [b [b [b [b [1588182],b [16182]],b [102,1460611574],
     1460611574],b [b [b [j 1001 2 [12,121]],b [1709132]],100,b [102,100]],100,b [b [b [j 1001 2 [102,10012]],
     b [10102]],b [102,100],100]],b [1434132,110,104671153,11439152],110,100,b [1709132,1709132,110,100]],130,b [112,
     130,110,b [10112,130,110,b [122,130,110]],b [1592132,130,110,1592132]],110,100,b [112,130,112,110,100]],130,15142,
     110,100,120],140,1430,130,b [132,140,1430,130,110,b [b [15152,b [1593112,130,110,b [b [b [old],110],130,110]],130,
     110,120],140,1430,130,110,120],120],110,100,120],150,140,180,130,150,110,100,120],
   b [b [b [b [b [b [b [b [b [e],b [e]],b [b [14142],b [e]],15152],b [b [10102,b [e]],100,b [102,100]],100,14142],
     b [b [11112,1075801573,b [16991683,16991683]],110,101451543,b [112,110,b [102,110]]],110,100,b [128614544,15152,
     110,100]],b [b [15152,b [b [10102,b [e]],100,1281312984],100,14142],b [b [1141243,1037614884,12112],115152,105152,
     120],114142,100,120],1028612864,110,100,120],b [15931343,130,b [132,130,110,b [1051353,130,110,b [112,130,110]],
     b [17591683,130,110,b [112,130,110]]],110,100,b [132,130,1592142,110,100]],130,15152,110,100,120],140,1430,130,
     b [142,140,1430,130,110,b [101343,140,1430,130,110,120],120],110,100,120],150,140,180,130,150,110,100,120],
   ⟨[732865401,147658032,852763410],[1020,10100210,1002,10010021,10221221102,1000020,11001211,10021102,100100020,
     100100120],[876543210,856743210,678534120,658734120],[[3,2,1,0],[3,2,1,0],[1,0,3,2]]⟩,
   [
 ⟨[856743210,678534120],mark 2,[0,0,0,0]⟩,
 ⟨[856743210],mark 3,[0,0,m 0 1 [11,10],m 0 1 [11,101]]⟩,
 ⟨[678534120],mark 4,[0,m 0 1 [10,11],0,m 0 1 [101,11]]⟩,
 ⟨[658734120],mark 5,[0,m 0 1 [10,101],m 0 1 [101,10],0]⟩,
 ⟨[],mark 6,[0,m 1 1 [10],m 2 1 [10],m 3 1 [10]]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify2 : checkNode 9 3 reps base prev2 node2 := by decide +kernel

def prev3 := extend prev2 node2

-- R has order 216 and index 2 in its normalizer, with representatives 7 to 8.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node3 : Node :=
  ⟨⟨[687354021,358206741],[⟨0,[876543210,687354021,768435102,835620174,583062417,643701285,364170528,754812063,
     475281306],[362871450,617325840],[1,10,100,101,1001,1010,10010,10100,100100,1011,101010]⟩,⟨1,[876543210,362871450,
     617325840,124365780,578614230,256148370,741583620,482573160],[863257410],[1,10,11,100,101,110,111,1001,1010]⟩,⟨2,
     [876543210,863257410,837426510],[],[1,10,100]⟩]⟩,
   [854762310,863257410,786345120,867453201,837426510,461302578,850163274,205473861,74628135,781540263],
   b [b [b [b [b [b [b [b [b [old],b [j 1001 1 [12,10020,10]]],13142,121133],b [b [b [j 1002 5 [10,11202]],
     b [j 101 5 [12,10120]]],b [102,b [162]],b [102,102]],b [b [b [j 1002 2 [101,10221]],b [j 1012 2 [10,11,10]]],
     b [102,b [162]],13911353],11951923],b [b [b [b [16071593],10151253],13142,121313],b [b [b [j 101 5 [12,12021]],
     113911574],b [102,b [162]],121313],b [b [b [13551283],13511894],b [102,b [162]],b [102,102]],121313],b [13142,
     13142,b [b [13211934,b [11951193]],13142,b [102,102]],12191513],b [13142,13142,b [b [13211934,b [11951193]],13142,
     b [102,102]],1971573],b [13142,13142,13142,13142]],11951293,12132,b [112,112,112,b [12132,12132,12132,10637152],
     b [12132,12132,12132,1487152]],13142,12132],100,140,110,100,100,b [b [b [1092152,1092152,1092152,1092152],
     b [13142,b [b [b [old],b [j 101 5 [10,1012,10]]],1548132,14112],1548132,14112],b [13142,b [b [10122,15451153],
     11112,11112],11112,1782152],18861313,15161343],100,140,110,100,100]],120,100,140,110,100,100,120],130,120,100,140,
     110,100,100,120],
   b [b [b [b [b [b [b [b [b [e],b [e]],b [b [1241123],b [e]],12122],b [b [b [1241123],b [e]],b [b [1241123],b [e]],
     b [12611483,b [e]]],b [10464104645,1211423,102112424],119511954],b [b [10102,13921293,b [11112,13132]],
     b [b [1031033,b [e]],b [b [1451873],17201943],b [b [e],1031033]],b [b [b [e],175112464],10102,18721483],
     b [146412964,10102,b [10102,10102]]],10464104645,b [13132,13132,b [10102,104142,13710284],b [10102,12451493,
     10102]],b [13132,12122,13132,13132]],b [b [12122,10421243,b [11211654,12541493,1478192],118911864],b [b [10142,
     16911483,1478192],b [10311133,10251483,1478192],b [1691393,1281283,1478192],118911864],b [1021243,12122,10121243,
     118911864],b [1021243,12122,10421243,118911864],1090104645],11102,b [1021213,1421213,1121213,b [12122,12122,12122,
     b [104102,13271283,104102]],17381903],13132,16812964],100,140,110,100,100,b [102,100,140,110,100,100]],120,100,
     140,110,100,100,120],130,120,100,140,110,100,100,120],
   ⟨[758416320,650483721],[1001000100,100010001,1000100010,1010001001,1100101,100101111,1010110,1101110,1100011110,
     100110],[876543210,854762310],[[1,0],[1,0]]⟩,
   [
 ⟨[854762310],mark 7,[0,0]⟩,
 ⟨[],mark 8,[0,m 0 1 [10]]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify3 : checkNode 9 3 reps base prev3 node3 := by decide +kernel

def prev4 := extend prev3 node3

-- R has order 180 and index 4 in its normalizer, with no listed representative.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node4 : Node :=
  ⟨⟨[687354021,538674021],[⟨3,[876543210,687354021,768435102,853467102,385746210,634578210],[564783210,784563102],[1,
     10,100,101,1001,1010,1011,100101]⟩,⟨4,[876543210,564783210,784563102,748653210,546873102],[658743102],[1,10,11,
     100,101,110]⟩,⟨0,[876543210,658743102,876543021],[658743210],[1,10,100,1000]⟩,⟨5,[876543210,658743210],[],[1,
     10]⟩]⟩,
   [587643210,867453210,678534210,876543120,876543201,765843210,534867012,743865210,837564021,657438102],
   b [b [b [b [b [b [b [b [b [old],b [up 0 854673210 [10201120120,10221201122,11122121]]],121112,121112],150,150,100],
     110,150,110,100],120,110,150,110,100],b [b [b [b [b [b [j 112 5 [10,1020,10]],b [j 1001 2 [12,10201]]],114142,
     b [102,102]],150,150,100],110,150,110,100],b [112,b [11112,b [122,b [102,b [1368122]],108671143],1001172,110112],
     150,150,100],110,150,110,100],120,110,150,110,100],130,b [132,130,b [b [14152,b [12132,b [b [b [j 1002 2 [101,
     10112]],b [j 112 5 [10010,120]]],b [102,b [162]],120132],b [b [b [j 1002 2 [11,11120]],1069152],b [102,
     b [1002132]],1069152],b [b [b [135122],13959152],b [102,b [162]],102132]],150,150,100],130,b [112,130,b [15112,
     130,b [122,130,b [102,130]],10172],b [100112,130,b [122,130,b [102,130]],100112],b [10112,130,10112,10112]],150,
     150,100],110,150,110,100],120,110,150,110,100],140,130,b [142,140,130,b [132,140,130,b [152,140,130,b [112,140,
     130,b [17152,140,130,b [122,140,130]],b [1768152,140,130,b [122,140,130]]],11132,12142],150,150,100],110,150,110,
     100],120,110,150,110,100],
   b [b [b [b [b [b [b [b [b [e],b [e]],b [191182,100102],1951183],150,150,100],110,150,110,100],120,110,150,110,100],
     b [b [b [b [b [b [e],b [e]],b [b [10152],100102],108915104],150,150,100],110,150,110,100],b [122,b [112,b [102,
     b [1003,b [152]],151011214],11122,10112],150,150,100],110,150,110,100],120,110,150,110,100],130,b [132,130,
     b [b [b [b [b [b [e],b [e]],b [10021033,100102],12132],150,150,100],b [112,b [102,b [1003,b [152]],b [1003,
     151013]],b [102,102,12132],10112],150,150,100],130,b [122,130,b [112,130,b [102,130,b [1003,130]],101213],b [112,
     130,112,100122],10122],150,150,100],110,150,110,100],120,110,150,110,100],140,130,b [142,140,130,b [132,140,130,
     b [b [b [b [b [b [e],112311434],11132,12142],b [102,b [1003,b [14122]],112113434],11132,12142],130,b [112,130,
     b [102,130,b [1003,130]],11211434],11132,12142],140,130,b [122,140,130,b [112,140,130,b [102,140,130]],11212434],
     11132,12142],150,150,100],110,150,110,100],120,110,150,110,100],
   ⟨[736854021,587643021,748653120],[1000001,12121,122101,122222,1202020,1111,1210000,1010,1111220,100001],[876543210,
     587643210,876543120,587643120],[[0,1,2,3],[1,0,3,2],[2,3,0,1]]⟩,
   [
 ⟨[],reach 0 3 [0,1,2],[0,0,0,0]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify4 : checkNode 9 3 reps base prev4 node4 := by decide +kernel

def prev5 := extend prev4 node4

-- R has order 81 and index 4 in its normalizer, with representatives 9 to 13.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node5 : Node :=
  ⟨⟨[687354021,402617583],[⟨0,[876543210,687354021,402617583,768435102,240761358,510728364,135280647,24176835,
     51872436],[875243610,476513280],[1,10,11,100,101,110,111,1001,1010,101001,101010]⟩,⟨1,[876543210,476513280,
     176583240],[875243610],[1,11,111,10]⟩,⟨2,[876543210,875243610,872643510],[],[1,10,100]⟩]⟩,
   [435687210,872643510,678453120,786534201,875243610,102543687,316508274,150782346,806547213,583024761],
   b [b [b [b [b [b [b [b [b [old],b [j 1001 1 [12022,120]]],13211344,12132],b [b [b [up 2 471365820 [122102,
     100121220]],b [j 111212 1 [101,102]]],b [102,b [162]],131413],b [b [b [j 111212 1 [10,1120]],b [j 111212 1 [10,
     1120]]],b [102,b [162]],b [102,102]],131413],b [b [b [102311944,19191953],12321923,12132],b [b [b [101123],
     b [j 101 2 [12012,112]]],b [102,10122],b [102,102]],12321923,b [b [b [10231393],117017514],b [102,102311944],
     12321923]],b [12132,12132,1021133,1031143],b [12132,10112,10112,10112],b [12132,12132,1031413,12132]],13142,12132,
     100,100,100],b [b [b [b [b [b [1350182],b [15182]],1074113575,b [102,102]],b [b [b [1237182],b [115182]],1175152,
     b [102,102]],1623152,b [b [b [j 1001 2 [12,11,10]],b [1023915484]],10810294,b [102,102]]],b [14112,
     b [b [b [j 1012 2 [11,121]],b [j 102 2 [11011,1102]]],b [102,1081293],10181923],11261543,1081293],b [11112,
     b [b [b [j 1001 2 [1002,10102]],b [11351483]],b [102,1081293],10481923],b [b [b [j 100201 1 [10,112]],13711894],
     b [102,104812694],10481923],1081293],b [1159152,14172,11172,1657152],b [17651453,1471152,11172,1474152]],b [112,
     140,110,b [16152,140,110,b [122,140,110]],b [172,140,110,b [122,140,110]]],140,110,b [112,112,140,110,1081923],
     1081293],13142,140,100,100,100],120,b [132,120,1240,120,110,b [b [13152,b [177112,140,110,b [b [b [old],b [old]],
     140,110]],140,110,b [1212112,b [b [12122,103152],140,110],140,110]],120,1240,120,110,120],120],1240,120,100,100,
     100],130,120,170,130,120,100,100,100],
   b [b [b [b [b [b [b [b [b [e],b [e]],b [b [12122],b [e]],13132],b [b [b [e],b [e]],b [b [e],b [e]],13132],b [14142,
     11142,b [b [e],b [e]]],13132],b [b [1121243,b [b [12122],1025010504],101610274],b [b [b [10102],b [e]],
     b [b [1081083],b [16371573]],b [b [134913904],b [16371573]]],b [b [b [1081083],10250101505],1121243,
     b [b [1081083],b [102810284]]],b [10250101505,1121243,b [b [1081083],b [1241423]]]],b [12122,14112,b [117711244,
     14142,102810284],b [117711244,14142,b [b [12122],128510504]]],b [12122,12122,157412324,12122],b [12122,12122,
     103132,12122]],b [b [1231323,10231323,b [14142,11142,b [b [e],126710174]],13132],b [b [102310324,15931073,
     b [b [e],10102]],10231323,b [10251073,102310324,b [102,b [e]]],b [b [b [e],10102],102310324,108510274]],
     b [1231323,14112,10321233,10321233],b [1231323,1231323,103132,103132],103132],12122,100,100,100],b [1139182,
     b [1961713,140,110,b [112,140,110,b [142,140,110]],b [112,140,110,b [142,140,110]]],140,110,b [b [131133,14112,
     11112,1031133],b [112,140,110,1051713],140,110,b [112,118514714,140,110]],b [13621713,10610794,140,110,b [112,
     b [142,140,110],140,110]]],13132,140,100,100,100],120,b [122,120,1240,120,110,b [1176182,120,1240,120,110,120],
     120],1240,120,100,100,100],130,120,170,130,120,100,100,100],
   ⟨[680754321,671853420,538167420],[11121,12112,111122,12120,11221,102100,12021,1001220,1010122,122220],[876543210,
     435687210,678453120,534867120],[[0,1,2,3],[2,3,0,1],[3,2,1,0]]⟩,
   [
 ⟨[435687210,678453120],mark 9,[0,0,0,0]⟩,
 ⟨[435687210],mark 10,[0,0,m 0 1 [11,10],m 0 1 [11,101]]⟩,
 ⟨[678453120],mark 11,[0,m 0 1 [10,11],0,m 0 1 [101,11]]⟩,
 ⟨[534867120],mark 12,[0,m 0 1 [10,101],m 0 1 [101,10],0]⟩,
 ⟨[],mark 13,[0,m 1 1 [10],m 2 1 [10],m 3 1 [10]]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify5 : checkNode 9 3 reps base prev5 node5 := by decide +kernel

def prev6 := extend prev5 node5

-- R has order 36 and index 8 in its normalizer, with no listed representative.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node6 : Node :=
  ⟨⟨[687354021,27435681],[⟨0,[876543210,687354021,768435102,702543168,270354816,81435627],[216435870],[1,10,100,101,
     1001,10010,1011]⟩,⟨3,[876543210,216435870,876354210],[216543870],[1,10,100,1000]⟩,⟨1,[876543210,216543870],[],[1,
     10]⟩]⟩,
   [876453210,876534210,276543810,786543120,867543201,210345876,216345870,12543678,618435072,780354126],
   b [b [b [b [b [b [b [b [b [old],b [up 0 854210673 [10220200,10221200,100112120]]],104142,103132],
     b [b [b [j 1112 2 [10,10202]],b [j 1112 2 [10,102,10]]],b [102,b [162]],1131313],1431343,1131313],100,b [13132,
     100,b [b [11122,b [14142]],100,b [102,100]],b [b [11122,b [10162]],100,b [102,100]]],1431343,1431343],110,100,
     b [112,110,100,b [13132,110,100,b [122,110,100]],b [13132,110,100,b [122,110,100]]],14142,13132],
     b [b [b [b [b [b [17182],b [137182]],104142,b [102,102]],b [b [b [j 1001 2 [12,1012]],10911574],b [102,b [162]],
     10911574],b [b [b [1345182],b [j 1001 2 [102,10012]]],b [102,b [162]],1801353],b [b [b [j 1001 2 [12,1102]],
     b [j 1112 2 [10010,120]]],b [102,b [162]],1241143]],100,b [14142,100,1482152,b [b [b [j 1112 2 [10,11202]],
     b [10162]],100,b [102,100]]],b [14142,100,182152,1241143],b [12112,100,12112,12112]],b [112,b [10112,b [122,
     b [102,120],120],1041413,120],b [14142,14142,b [122,b [102,120],120],120],b [14142,14142,b [122,b [102,120],120],
     120],120],100,b [112,112,100,b [125152,172,100,120],120],14142,120],110,100,b [b [b [b [b [b [17182],b [137182]],
     b [102,b [162]],b [102,102]],100,181353,b [b [b [j 1001 2 [1002,1020]],b [10162]],100,b [102,100]]],110,100,
     b [18152,110,100,b [b [b [up 4 748210653 [1210,12122]],100],110,100]],b [12112,110,100,12112]],b [112,b [11112,
     b [122,b [102,120],120],b [122,b [102,120],120],120],100,b [172,11172,100,120],120],110,100,b [112,112,110,100,
     120],120],14142,120],130,b [132,130,b [b [14152,b [11132,146152,b [b [1821523,b [12102]],b [102,120],120],120],
     146152,b [1323112,1323112,1323112,120],120],130,b [112,130,b [11132,130,1320,120],1320,120],b [112,130,112,1320,
     120],1320,120],100,b [b [14152,b [114152,114152,b [b [b [j 1112 2 [10020,1002]],b [12102]],b [102,120],120],120],
     100,b [1785112,1106112,100,120],120],130,b [112,130,b [10112,130,1320,120],1320,120],100,1320,120],1320,120],110,
     100,b [132,130,132,110,100,160,120],160,120],140,130,b [142,140,130,b [132,140,130,b [152,140,130,170,140,120],
     170,140,120],100,170,140,120],110,100,150,140,120],
   b [b [b [b [b [b [b [b [b [e],b [e]],b [b [147172],b [e]],13132],b [b [b [e],b [e]],b [b [e],b [e]],13132],14142,
     13132],100,b [102,100,b [b [b [e],b [e]],100,b [141043,100]],13132],14142,13132],110,100,b [112,110,100,b [102,
     110,100,b [b [b [e],100],110,100]],13132],14142,13132],b [b [b [b [b [b [12122],b [135152]],b [b [12122],
     b [137152]],b [14142,14142]],b [b [b [12122],b [1059162]],b [b [12122],b [e]],b [b [e],b [e]]],14142,b [b [b [e],
     b [e]],b [14142,b [e]],b [14142,b [e]]]],100,b [102,100,b [b [b [12122],b [e]],100,b [141043,100]],b [b [b [e],
     b [e]],100,b [b [e],100]]],14142,b [102,100,102,102]],b [112,b [102,b [1861393,b [13851253,120],120],14142,120],
     b [102,102,b [1861393,b [141043,120],120],120],14142,120],100,b [112,112,100,b [102,102,100,120],120],14142,120],
     110,100,b [b [b [b [1561683,b [13471293,1371253],1472192],100,b [1561683,100,1472192],b [1561683,100,b [13471293,
     100]]],110,100,b [102,110,100,b [1561683,110,100]],b [102,110,100,102]],b [112,b [102,b [148192,b [16981253,120],
     120],b [148192,1561683,120],120],100,b [102,102,100,120],120],110,100,b [112,112,110,100,120],120],14142,120],130,
     b [132,130,b [b [b [b [b [15152,13112],b [137152,137152],13112],b [b [16162,13112],b [b [12122],137152],13112],
     b [b [b [12122],12162],b [b [12122],15152],b [b [1267152],17152]],13112],b [102,b [10941193,b [1084152,120],120],
     b [b [182152,12162],b [125152,120],120],120],b [102,102,b [1079192,b [162,120],120],120],b [102,102,102,120],120],
     130,b [112,130,b [102,130,1320,120],1320,120],b [112,130,112,1320,120],1320,120],100,b [b [b [b [151493,137192,
     13112],100,b [1051493,100,17192],13112],b [102,b [182192,137192,120],b [182192,151493,120],120],100,b [102,102,
     100,120],120],130,b [112,130,b [102,130,1320,120],1320,120],100,1320,120],1320,120],110,100,b [132,130,132,110,
     100,160,120],160,120],140,130,b [142,140,130,b [132,140,130,b [b [b [b [15152,14112,13102],b [152,15152,120],
     14112,120],130,b [102,130,1320,120],1320,120],140,130,170,140,120],170,140,120],100,170,140,120],110,100,150,140,
     120],
   ⟨[186354720,207354861,687453021],[1222,10001201,1012112,100122,1001,102100,112010,1101,110001,111202],[876543210,
     876453210,276543810,276453810,786543120,786453120,186543720,186453720],[[6,7,4,5,2,3,0,1],[4,5,6,7,0,1,2,3],[1,0,
     3,2,5,4,7,6]]⟩,
   [
 ⟨[],reach 3 0 [3,4,5],[0,0,0,0,0,0,0,0]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify6 : checkNode 9 3 reps base prev6 node6 := by decide +kernel

def prev7 := extend prev6 node6

-- R has order 27 and index 12 in its normalizer, with representatives 14 to 18.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node7 : Node :=
  ⟨⟨[687354021,561480372],[⟨0,[876543210,687354021,561480372,156048237,417852063,237156048,741285306,528630174,
     306741285],[372561480],[1,10,11,101,111,1010,1011,1110,10101,110]⟩,⟨1,[876543210,372561480,174528630],[],[1,10,
     100]⟩]⟩,
   [354768210,872563410,678534120,786345201,874523610,102543687,516840273,140278536,806743215,485302761],
   b [b [b [b [b [b [b [b [b [old],b [j 1001 1 [12,1020,10]]],102741753,131143],b [b [b [j 102122 2 [12,11200]],
     b [j 101 5 [12,1021]]],b [102,b [162]],b [102,102]],b [b [b [j 10221 2 [11,12,10]],b [up 2 453716820 [10020,
     11211]]],b [102,b [162]],121313],121313],b [b [b [103211934,10350152],123210294,10350152],b [b [b [10231393],
     1586152],b [102,1574192],1586152],b [b [b [j 101 2 [12,11210]],b [101123]],b [102,b [162]],b [102,102]],131413],
     b [12321293,12321293,1031143,1021313],b [12321293,12321293,116152,1031413],b [10112,10112,10112,10112]],12132,
     13142,100,100,100],b [b [b [b [b [b [1350182],b [15182]],b [102,10250102585],10250113575],b [b [b [j 1001 2 [12,
     12020]],b [j 10012 2 [1102,10212]]],1770132,b [102,102]],103971313,b [b [b [j 1001 2 [12,1012]],
     b [up 3 267458130 [1212,101020]]],b [102,1039713014],103971313]],b [b [b [b [1350182],b [15182]],b [102,
     1025017514],1025017514],1770132,10951153,1467152],b [b [b [b [j 1012 5 [1102,10212]],b [11351483]],1770132,b [102,
     102]],11112,1770132,b [b [14122,b [1271583]],b [102,b [162]],13651313]],b [1770132,1951153,1770132,1657152],
     b [1770132,1770132,1770132,1770132]],140,b [112,140,110,b [172,140,110,b [122,140,110]],b [136152,140,110,b [122,
     140,110]]],110,1770132,b [112,140,112,110,112]],140,13142,100,100,100],120,1240,120,b [132,120,1240,120,110,
     b [b [13152,b [177112,140,110,b [b [b [old],b [up 5 678345120 [111,10]]],140,110]],140,110,b [1212112,b [b [12122,
     103152],140,110],140,110]],120,1240,120,110,120],120],100,100,100],130,120,160,120,130,100,100,100],
   b [b [b [b [b [b [b [b [b [e],b [e]],b [b [12122],b [e]],13132],b [b [181883,b [e]],b [b [e],b [e]],b [b [e],
     181883]],b [b [18182,1281283],b [b [e],1281283],b [b [e],18182]],12122],b [b [11142,1391183,b [105010744,
     107410504]],b [b [12621393,b [e]],13491183,b [1015010744,1015010744]],b [101321193,11142,b [105716374,
     b [104917624]]],b [101321193,11142,b [1481393,1181393]]],b [123212324,1231323,102122,102122],b [10710504,188182,
     b [14142,101501073,b [157710744,1881883]],b [14142,b [12961393,11881393],11142]],b [123212324,13132,123212324,
     103132]],b [b [13132,b [b [1031033,b [e]],b [131033,167610174],105811214],103132,12122],b [b [1021023,15910374,
     b [b [e],1031033]],b [b [1031033,11701163],135810494,b [b [e],1031033]],103132,b [b [b [e],1031033],1021023,
     16761073]],102122,b [1231323,13132,103132,10321233],b [1231323,13132,102122,102122]],123212324,100,100,100],
     b [1771123,140,b [112,140,110,b [1232182,140,110,b [142,140,110]],b [1232182,140,110,b [142,140,110]]],110,b [112,
     140,b [1232182,140,110,b [142,140,110]],110,10112],b [112,140,1770122,110,1770122]],140,13132,100,100,100],120,
     1240,120,b [122,120,1240,120,110,b [101123,120,1240,120,110,120],120],100,100,100],130,120,160,120,130,100,100,
     100],
   ⟨[680374521,671584320,458716320],[11121,12112,111122,12120,11221,102100,12021,1001220,1010122,122220],[876543210,
     354768210,872563410,356728410,874523610,352748610,678534120,453786120,671584320,458716320,673514820,451736820],
     [[2,3,4,5,0,1,8,9,10,11,6,7],[8,9,10,11,6,7,2,3,4,5,0,1],[9,8,7,6,11,10,3,2,1,0,5,4]]⟩,
   [
 ⟨[354768210,678534120],mark 14,[0,0,1034,10134,1034,10134,0,0,10034,101234,10234,101234]⟩,
 ⟨[354768210],mark 15,[0,0,1023,10123,1023,10123,m 0 1 [11,10],m 0 1 [11,101],10023,1010231,10303,1010123]⟩,
 ⟨[678534120],mark 16,[0,m 0 1 [10,11],1023,m 0 11 [10,1321],1023,m 0 14 [10,1132],0,m 0 1 [101,11],10023,m 0 11 [101,
     1100],10123,m 0 14 [101,1100]]⟩,
 ⟨[453786120],mark 17,[0,m 0 1 [10,101],1023,1010231,1023,1010123,m 0 1 [101,10],0,10023,10123,10303,10123]⟩,
 ⟨[],mark 18,[0,m 1 1 [10],1012,m 1 11 [10],1012,m 1 14 [10],m 2 1 [10],m 3 1 [10],10012,m 3 17 [101],10202,
     m 3 14 [1000]]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify7 : checkNode 9 3 reps base prev7 node7 := by decide +kernel

def prev8 := extend prev7 node7

-- R has order 27 and index 48 in its normalizer, with no listed representative.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node8 : Node :=
  ⟨⟨[687354021,768354021,768435021],[⟨0,[876543210,687354021,768435102],[687543210,687354210],[1,10,100,1001,1002]⟩,⟨3,
     [876543210,687354210,768435210],[687543210],[1,11,111,10]⟩,⟨6,[876543210,687543210,768543210],[],[1,10,100]⟩]⟩,
   [786543210,867543210,876453210,876534210,543876210,876543120,876543201,876210543,12345678,345678210],
   b [b [b [b [b [b [b [b [b [old],100],110,100],b [b [b [up 0 586473210 [10030,10020,11223]],100],b [102,b [10102]],
     100],110,100],120,b [15132,120,14112,100],110,100],130,120,140,110,100],b [b [b [b [b [b [18182],100],110,100],
     b [b [b [j 113 1 [10,10101]],100],b [102,b [10102]],100],110,100],120,b [16142,120,b [b [b [j 113 1 [10,1302]],
     b [116142]],120,b [102,120]],100],110,100],b [112,b [12112,132741753,110,100],b [16142,16142,b [122,b [102,
     101281953],1247911894],100],110,100],120,b [112,112,120,b [11112,11112,120,147152],100],110,100],130,120,140,110,
     100],150,b [132,150,17142,120,b [b [16152,b [14132,136152,b [b [b [up 5 652841730 [10,10200]],b [j 113 1 [10010,
     130]]],171413,14132],100],120,b [14132,b [b [15122,11346152],171143,14132],120,14132],100],150,17142,120,14132,
     100],110,100],130,120,140,110,100],160,150,170,130,120,140,110,100],
   b [b [b [b [b [b [b [b [b [e],100],110,100],b [b [b [e],100],b [112,b [102]],100],110,100],120,b [122,120,14132,
     100],110,100],130,120,140,110,100],b [b [b [b [b [b [18182],100],110,100],b [b [b [e],100],b [112,b [102]],100],
     110,100],120,b [122,120,b [b [b [e],b [102]],120,b [112,120]],100],110,100],b [132,b [122,1327413274,110,100],
     b [122,122,b [142,b [112,1012813784],113467418984],100],110,100],120,b [132,132,120,b [122,122,120,147172],100],
     110,100],130,120,140,110,100],150,b [152,150,17162,120,b [b [16172,b [122,136172,b [b [b [e],141253],171363,
     141253],100],120,14152,100],150,17162,120,14152,100],110,100],130,120,140,110,100],160,150,170,130,120,140,110,
     100],
   ⟨[453876021,687120543,687453210],[11011201,10000002,1121,10002000,1001210,1112,10001120,1111121,11102102,102011110],
     [876543210,786543210,876453210,786453210,543876210,453876210,543786210,453786210,876543120,786543120,876453120,
     786453120,543876120,453876120,543786120,453786120,876210543,786210543,876120543,786120543,210876543,120876543,
     210786543,120786543,876210453,786210453,876120453,786120453,210876453,120876453,210786453,120786453,543210876,
     453210876,543120876,453120876,210543876,120543876,210453876,120453876,543210786,453210786,543120786,453120786,
     210543786,120543786,210453786,120453786],[[5,4,7,6,2,3,0,1,13,12,15,14,10,11,8,9,33,32,35,34,38,39,36,37,41,40,43,
     42,46,47,44,45,24,25,26,27,28,29,30,31,16,17,18,19,20,21,22,23],[18,19,16,17,21,20,23,22,26,27,24,25,29,28,31,30,
     8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7,37,36,39,38,34,35,32,33,45,44,47,46,42,43,40,41],[2,3,0,1,5,4,7,6,10,11,8,9,
     13,12,15,14,24,25,26,27,28,29,30,31,16,17,18,19,20,21,22,23,33,32,35,34,38,39,36,37,41,40,43,42,46,47,44,45]]⟩,
   [
 ⟨[876120543],reach 0 6 [0,1,2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,100,100,10,10101,
     101,101,10101,100,10,10,100,101,10101,10101,101]⟩,
 ⟨[786120543],reach 0 6 [0,1,2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,100,100,10,101,
     10101,10101,101,100,10,10,100,10101,101,101,10101]⟩,
 ⟨[876210543],reach 0 6 [0,1,2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,100,100,10,101,
     10101,10101,101,100,10,10,100,10101,101,101,10101]⟩,
 ⟨[786210543],reach 0 6 [0,1,2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,100,100,10,10101,
     101,101,10101,100,10,10,100,101,10101,10101,101]⟩,
 ⟨[],reach 0 3 [0,1,2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,m 2 1 [10],m 3 1 [10],m 0 1 [10],m 1 1 [10],10,100,100,10,
     m 0 12 [10],m 1 12 [10],m 2 12 [10],m 3 12 [10],100,10,10,100,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify8 : checkNode 9 3 reps base prev8 node8 := by decide +kernel

def prev9 := extend prev8 node8

-- R has order 12 and index 12 in its normalizer, with no listed representative.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node9 : Node :=
  ⟨⟨[687354021,485376021],[⟨3,[876543210,687354021,485376021,768435102,548637102,356748210],[854763210],[1,10,11,100,
     101,1010,1001]⟩,⟨4,[876543210,854763210],[],[1,10]⟩]⟩,
   [856743210,874563210,687354210,867453120,867453201,768435210,345678012,453786120,845673012,763485021],
   b [b [b [b [b [b [b [b [b [old],b [up 0 854673210 [12202,11122,11120120012]]],15112,15112],
     b [b [b [up 4 678453210 [10020112,10200]],b [10162]],100,b [102,100]],100,1321313],b [b [b [1015122,
     b [up 6 678120453 [111,10122]]],13132,12112],110,103132,121112],110,100,b [168112,168112,110,100]],150,120,110,
     100,120],b [b [b [b [b [b [up 2 347658120 [122,110201]],b [j 1001 2 [12,10201]]],14142,b [102,102]],
     b [b [b [j 1001 2 [102,10102]],b [10162]],100,b [102,100]],100,b [b [b [j 1001 2 [12,1201]],b [10102]],b [102,
     100],100]],b [b [b [b [j 101 5 [12,10020,10]],b [j 100101 2 [12,10020,10]]],14142,b [102,102]],110,104142,
     b [b [b [j 10102 4 [10,101]],b [11162]],110,b [102,110]]],110,100,b [14142,14142,110,100]],b [112,b [172,b [122,
     b [102,b [162]],b [102,102]],141413,b [122,b [102,b [101122]],141413]],b [11112,11112,100,b [122,b [102,
     b [10102]],100]],100,b [172,b [122,b [102,11122],141143],11172,100]],14142,110,100,b [112,112,112,110,100]],150,
     120,110,100,120],130,b [132,130,b [b [14152,b [124152,b [b [b [j 100102 2 [101,10101]],1124152],b [102,b [162]],
     1124152],b [b [b [j 100202 1 [10010,1102]],b [j 1012 2 [11,102]]],b [102,b [162]],b [102,102]],
     b [b [b [j 100202 1 [11,10121]],b [j 1012 2 [11,10220]]],b [102,b [162]],13291353]],b [1142152,
     b [b [b [up 2 471582360 [120022,100100202]],12991253],b [102,b [162]],11241353],100,b [b [b [10321233],100],
     b [102,b [10102]],100]],100,b [136152,b [b [b [1321233],1329152],b [102,b [162]],1329152],b [b [1361253,100],
     b [102,b [10102]],100],100]],132132,b [112,112,b [132132,132132,b [122,122,b [102,102]],b [122,122,b [102,102]]],
     b [10112,10112,10112,132132],b [132132,132132,b [122,122,b [102,102]],132132]],b [112,112,112,100,b [172,172,172,
     100]],100,132132],130,110,100,b [b [14152,b [1273132,142152,b [b [b [up 2 768435210 [11,112021]],100],b [102,
     b [10102]],100],100],b [1273132,1068132,110,b [b [b [j 10112 2 [11011,110]],110],b [102,b [11102]],110]],110,100],
     130,b [112,112,b [13112,13112,b [122,122,b [102,102]],103172],b [11112,11112,11112,100],100],130,110,100]],150,
     120,110,100,120],140,130,b [142,140,130,b [132,1430,1340,b [152,1430,1340,b [112,1430,1340,b [173152,1430,1340,
     b [122,1430,1340]],b [17152,1430,1340,b [122,1430,1340]]],13132,132142],b [152,1430,1340,b [112,1430,1340,
     b [10112,1430,1340,b [122,1430,1340]],b [11132,1430,1340,11132]],100,b [112,1430,1340,112,100]],100,132142],130,
     110,100,b [132,140,130,132,130,110,100]],150,120,110,100,120],
   b [b [b [b [b [b [b [b [b [e],b [e]],b [b [12152],b [e]],1231233],b [b [10102,b [e]],100,b [102,100]],100,1321323],
     b [b [11112,b [b [e],12122],1681213],110,103132,121122],110,100,b [168122,168122,110,100]],150,120,110,100,120],
     b [b [b [b [b [b [e],b [e]],b [b [e],b [e]],b [14142,14142]],b [b [10102,b [e]],100,b [102,100]],100,b [b [102,
     102],b [102,100],100]],b [b [11112,b [b [e],b [e]],b [14142,14142]],110,104142,b [112,110,b [102,110]]],110,100,
     b [14142,14142,110,100]],b [122,b [152,b [112,b [102,b [111153]],b [102,b [111153]]],141423,b [112,b [102,102],
     b [102,102]]],b [11122,11122,100,b [112,112,100]],100,b [152,b [112,112,112],11152,100]],14142,110,100,b [122,122,
     122,110,100]],150,120,110,100,120],130,b [132,130,b [b [b [b [b [b [e],b [e]],b [b [1321323],b [e]],
     b [b [1321323],b [e]]],b [b [10102,b [e]],100,b [102,100]],100,1321323],b [b [b [b [e],b [e]],b [b [e],b [e]],
     1321233],b [112,b [102,b [e]],b [102,b [e]]],b [112,b [102,b [e]],b [102,102]],b [112,b [102,102],b [102,102]]],
     b [b [112,100,b [b [e],100]],b [112,10112,b [102,b [10321273]]],100,b [112,112,100]],100,b [1321233,b [112,112,
     112],b [112,112,100],100]],132132,b [122,122,b [132132,132132,b [112,112,b [102,102]],b [112,112,1321033]],
     b [10122,10122,10122,132132],b [132132,132132,b [112,112,112],132132]],b [122,122,122,100,b [152,152,152,100]],
     100,132132],130,110,100,b [b [b [b [b [b [e],b [e]],b [b [e],100],100],10271323,110,100],b [1273132,b [112,b [102,
     b [e]],b [102,b [e]]],b [112,11681033,100],100],b [1273132,1068132,110,b [112,112,110]],110,100],130,b [122,122,
     b [13122,13122,b [112,112,b [102,102]],103152],b [11122,11122,11122,100],100],130,110,100]],150,120,110,100,120],
     140,130,b [142,140,130,b [132,1430,1340,b [b [b [b [b [b [e],b [e]],10181233,11931243],b [b [b [e],1210434],
     b [102,b [14210424]],b [102,1510344]],141323,151343],b [b [b [b [e],b [e]],141233,1421243],b [112,b [102,
     b [1761293]],b [102,1510344]],10181323,151343],b [13132,13132,b [112,112,b [102,102]],b [112,112,1321043]],151343,
     151343],1430,1340,b [122,1430,1340,b [152,1430,1340,b [112,1430,1340]],b [152,1430,1340,b [112,1430,1340]]],13132,
     132142],b [b [b [b [b [b [e],b [1034152]],100,b [143122,100]],b [b [b [e],b [e]],b [102,b [10381943]],b [102,
     b [1381713]]],100,b [b [102,100],b [102,102],100]],1921323,b [11132,11132,b [112,112,b [102,102]],b [112,112,
     b [102,102]]],100,b [11132,11132,11132,100]],1430,1340,b [122,1430,1340,b [10122,1430,1340,b [112,1430,1340]],
     b [11132,1430,1340,11132]],100,b [122,1430,1340,122,100]],100,132142],130,110,100,b [132,140,130,132,130,110,
     100]],150,120,110,100,120],
   ⟨[637854210,856743021,847653120],[1111,100220,11011,11112,11211,12200,100012,1002,11121,1100],[876543210,856743210,
     687354210,637854210,768435210,748635210,867453120,847653120,678534120,658734120,786345120,736845120],[[3,2,5,4,1,
     0,9,8,11,10,7,6],[5,4,1,0,3,2,11,10,7,6,9,8],[7,6,11,10,9,8,1,0,5,4,3,2]]⟩,
   [
 ⟨[],reach 0 3 [0,1,2],[0,0,0,0,0,0,0,0,0,0,0,0]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify9 : checkNode 9 3 reps base prev9 node9 := by decide +kernel

def prev10 := extend prev9 node9

-- R has order 9 and index 48 in its normalizer, with representatives 19 to 27.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node10 : Node :=
  ⟨⟨[687354021,21687354],[⟨0,[876543210,687354021,21687354,768435102,102768435,435102768,210876543,543210876,
     354021687],[],[1,10,11,100,101,111,1001,1011,10011]⟩]⟩,
   [768354210,543876210,786453120,852741630,678453201,687435210,21354687,57813462,507642183,867012453],
   b [b [b [b [b [b [b [b [b [old],b [up 5 841652730 [1122,10]]],10172,15112],b [b [b [up 2 736451820 [102012200,
     100122012]],b [j 101 5 [12022,120]]],b [102,b [162]],12991923],1401413,1201313],b [b [b [11122,159152],10112,
     10112],b [b [b [1011123],b [j 101 2 [12022,120]]],b [102,101122],1041413],1021313,1421343],b [12132,12132,11112,
     11112],1241433,11021313],150,100,110,100,100],b [b [b [b [b [b [162182],b [1296182]],b [102,141403],14142],
     1184152,b [b [b [j 10012 2 [11,1011]],b [1379103985]],b [102,b [162]],b [102,102]],b [b [b [1169182],
     b [up 3 267458130 [1012001,110011]]],b [102,b [162]],b [102,102]]],b [b [b [13411944,b [1296182]],b [102,1343192],
     14142],1173511514,181411354,1287152],b [14142,14142,131313,b [b [b [j 102022 1 [11,101012]],b [16771983]],14142,
     131313]],b [14142,14142,131133,14142],b [14142,14142,b [b [b [up 7 534678120 [111,10110]],14611953],14142,131133],
     14142]],b [112,b [172,13132,11701513,17411353],131313,b [13132,16771153,13132,14171153],13431923],14142,13132,
     13132,14142],150,100,110,100,100],120,130,150,100,110,100,100],140,120,130,150,100,110,100,100],
   b [b [b [b [b [b [b [b [b [e],b [e]],b [b [15102],b [e]],12122],b [b [b [101851383],b [e]],b [b [e],b [e]],
     129912994],1401403,1201203],b [b [b [11112,12351033],1401043,12122],b [b [b [1011013],b [103513034]],b [1041403,
     101112],b [1041403,b [e]]],1021203,1421243],b [12122,12122,11102,11102],1241423,11021203],150,100,110,100,100],
     b [b [b [b [11671723,b [b [14142],b [16162]],b [b [14142],1031353]],11267192,b [1595172,b [1681353,b [e]],
     b [1681353,126371393]],b [1595172,b [177410824,18531363],b [104771373,b [e]]]],b [b [1018614764,14681723,
     19512904],1173511614,1814192,10658192],b [14142,14142,13475192,b [1234812474,14312044,1012132]],b [14142,14142,
     131023,14142],b [14142,14142,b [120132,10431723,1012132],14142]],b [102,b [152,13122,16771093,12911293],131203,
     b [13122,1491192,13122,1701493],14310244],14142,13122,13122,14142],150,100,110,100,100],120,130,150,100,110,100,
     100],140,120,130,150,100,110,100,100],
   ⟨[285417630,750642831],[100110111,10011101,11010011,1001101110,11001111,10001101110,110001,11000100,100010,
     10101100110],[876543210,768354210,687435210,543876210,435687210,354768210,786453120,678534120,867345120,453786120,
     345867120,534678120,852741630,741852630,528174630,417285630,285417630,174528630,732651840,651732840,516273840,
     327165840,273516840,165327840,642831750,831642750,426183750,318264750,183426750,264318750,582471360,471582360,
     258714360,147825360,825147360,714258360,462381570,381462570,246813570,138624570,813246570,624138570,372561480,
     561372480,156723480,237615480,723156480,615237480],[[16,12,14,15,17,13,34,30,32,33,35,31,38,40,36,39,41,37,0,3,4,
     1,2,5,20,22,23,18,21,19,26,28,24,27,29,25,44,46,47,42,45,43,6,9,10,7,8,11],[24,26,29,25,27,28,36,38,41,37,39,40,2,
     4,0,5,1,3,15,16,12,17,13,14,45,47,42,44,43,46,8,10,6,11,7,9,21,23,18,20,19,22,33,34,30,35,31,32]]⟩,
   [
 ⟨[543876210,786453120,852741630,327165840],mark 19,[0,106,106,0,1016,1016,0,1026,1026,0,1006,1006,0,0,1015,1005,1025,
     105,1025,1005,105,0,1015,0,1015,105,1025,0,1005,0,0,0,1005,1015,105,1025,1005,1025,105,0,1015,0,105,1015,1025,0,
     1005,0]⟩,
 ⟨[543876210,786453120,852741630],mark 20,[0,105,105,0,1015,1015,0,1025,1025,0,1005,1005,0,0,1014,1004,1024,104,1024,
     1004,104,m 0 1 [11,12,13,10],1014,m 0 1 [11,12,13,103],1014,104,1024,m 0 1 [11,12,13,102],1004,m 0 1 [11,12,13,
     1023],0,0,1004,1014,104,1024,1004,1024,104,m 0 13 [12,11,13,10],1014,m 0 1 [11,12,13,101],104,1014,1024,m 0 1 [11,
     12,13,120],1004,m 0 1 [11,12,13,1012]]⟩,
 ⟨[453786120,741852630,327165840],mark 21,[0,105,105,m 0 1 [10,101,102,13],10134,1034,m 0 1 [101,10,120,13],10134,1034,
     0,1005,1005,m 0 1 [120,102,10,13],0,10134,1004,1034,104,10134,1004,104,0,1034,m 0 1 [1023,130,1013,13],1035,104,
     1035,m 0 1 [103,1013,1023,13],1004,0,0,m 0 1 [102,120,101,13],1004,10134,104,1034,1004,10135,104,0,10135,
     m 0 1 [1013,103,130,13],104,1034,10134,m 0 1 [130,1023,103,13],1004,0]⟩,
 ⟨[453786120,741852630,165327840],mark 22,[0,105,105,m 0 1 [10,101,102,103],m 0 15 [10,101,103,1032],m 0 10 [10,101,
     1032,102],m 0 1 [101,10,120,1013],m 0 10 [101,10,1023,130],m 0 15 [101,10,130,120],0,1005,1005,m 0 1 [120,102,10,
     130],0,m 0 15 [1012,102,120,1013],1004,m 0 10 [130,102,1013,10],104,m 0 10 [120,103,102,1023],1004,104,
     m 0 1 [1013,103,1023,10],m 0 15 [130,103,10,102],0,m 0 15 [120,1032,1012,10],104,m 0 10 [1023,1032,10,103],0,1004,
     m 0 1 [130,1032,103,1012],0,m 0 1 [102,120,101,1023],1004,m 0 10 [102,130,103,101],104,m 0 110 [102,1012,120,10],
     1004,m 0 15 [1032,120,102,101],104,m 0 11 [1032,130,103,10],m 0 135 [101,10,1023,1013],0,104,m 0 101 [103,120,102,
     10],m 0 15 [103,130,101,1012],0,1004,m 0 1 [103,1013,130,101]]⟩,
 ⟨[543876210,786453120],mark 23,[0,104,104,0,1014,1014,0,1024,1024,0,1004,1004,m 1 1 [11,12,10],m 1 1 [11,12,102],1013,
     1003,1023,103,1023,1003,103,m 0 1 [11,12,1001,10],1013,m 0 1 [11,12,1020,110],1013,103,1023,m 0 1 [11,12,1010,
     102],1003,m 0 1 [11,12,1002,1102],m 1 1 [11,12,101],m 1 11 [11,12,10],1003,1013,103,1023,1003,1023,103,m 0 11 [11,
     12,1001,10],1013,m 0 1 [11,12,1010,101],103,1013,1023,m 0 1 [11,12,1020,120],1003,m 0 1 [11,12,1001,1012]]⟩,
 ⟨[453786120,741852630],mark 24,[0,104,104,m 1 1 [10,101,102],m 0 15 [10,101,1202,1120],m 0 10 [10,101,11202,102],
     m 1 1 [101,10,120],m 0 10 [101,10,1202,1012],m 0 15 [101,10,11202,120],0,1004,1004,m 1 1 [120,102,10],0,
     m 0 15 [1012,102,120,1202],1003,m 0 10 [1012,102,1120,10],103,m 0 10 [120,1120,102,1202],1003,103,m 2 1 [11,12,
     10],m 0 130 [101,10,1202,102],m 3 1 [11,12,10],m 0 15 [120,1120,1012,10],103,m 0 135 [10,101,1202,120],m 3 1 [11,
     12,120],1003,m 2 1 [11,12,1012],0,m 1 1 [102,120,101],1003,m 0 10 [102,1012,120,101],103,m 0 110 [102,1012,120,
     10],1003,m 0 15 [1120,120,102,101],103,m 2 1 [11,12,102],m 0 135 [101,10,11202,1120],m 3 1 [11,12,102],103,
     m 0 101 [1120,120,102,10],m 0 130 [10,101,11202,1012],m 3 1 [11,12,101],1003,m 2 1 [11,12,101]]⟩,
 ⟨[543876210],mark 25,[0,103,103,0,1013,1013,m 4 1 [11,10],101013,101013,m 4 1 [11,101],1003,1003,m 1 1 [11,1010,10],
     m 1 1 [11,1001,110],1012,1002,100012,102,100012,1002,102,m 0 1 [11,1010,1001,10],1012,m 0 11 [11,1001,1010,101],
     1012,102,101012,m 0 1 [11,1001,1010,10001],1002,m 0 1 [11,1010,1100,101001],m 1 1 [11,1001,101],m 1 11 [11,1010,
     10],1002,1012,102,100012,1002,100012,102,m 0 11 [11,1010,1001,10],1012,m 0 1 [11,1001,1010,101],102,1012,101012,
     m 0 11 [11,1001,1010,10001],1002,m 0 1 [11,1010,1001,100000]]⟩,
 ⟨[453786120],mark 26,[0,103,103,m 4 1 [10,101],m 4 15 [10,101],m 4 10 [10,101],m 4 1 [101,10],m 4 10 [101,10],
     m 4 15 [101,10],0,1003,1003,m 4 17 [10,1013],m 5 1 [11,10],m 2 15 [11,100,10001],1002,m 2 10 [11,1001,10],102,
     m 2 10 [11,100,10001],1002,102,m 2 1 [11,1001,10],m 4 130 [101,10],m 5 15 [11,10],m 2 15 [11,1001,10],102,
     m 4 135 [10,101],m 5 10 [11,10],1002,m 2 1 [11,100,10001],m 5 1 [11,101],m 4 17 [101,103],1002,m 2 10 [11,1001,
     101],102,m 2 15 [11,100,1000],1002,m 2 15 [11,1001,101],102,m 2 1 [11,100,1000],m 4 135 [101,10],m 5 10 [11,101],
     102,m 2 10 [11,100,1000],m 4 130 [10,101],m 5 15 [11,101],1002,m 2 1 [11,1001,101]]⟩,
 ⟨[],mark 27,[0,102,102,m 6 1 [10],m 6 15 [10],m 6 10 [10],m 6 13 [10],m 6 103 [10],m 6 153 [10],m 7 1 [10],1002,1002,
     m 6 17 [10],m 5 1 [100,10],m 2 15 [10000,100,10000000],1001,m 2 101 [10000,100,1000],101,m 2 10 [10000,100,
     10000000],1001,101,m 2 11 [10000,100,1000],m 6 157 [10],m 5 15 [100,10],m 2 110 [10000,100,1000],101,m 6 107 [10],
     m 5 10 [100,10],1001,m 2 1 [10000,100,10000000],m 5 11 [100,10],m 6 117 [10],1001,m 2 101 [10000,100,10000000],
     101,m 2 15 [10000,100,1000],1001,m 2 110 [10000,100,10000000],101,m 2 1 [10000,100,1000],m 6 175 [10],
     m 5 101 [100,10],101,m 2 10 [10000,100,1000],m 6 130 [10],m 5 110 [100,10],1001,m 2 11 [10000,100,10000000]]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify10 : checkNode 9 3 reps base prev10 node10 := by decide +kernel

def prev11 := extend prev10 node10

-- R has order 9 and index 24 in its normalizer, with no listed representative.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node11 : Node :=
  ⟨⟨[687354021,768354021],[⟨0,[876543210,687354021,768435102],[687543210],[1,10,100,1001]⟩,⟨6,[876543210,687543210,
     768543210],[],[1,10,100]⟩]⟩,
   [786543210,867543210,876354210,876453120,876453201,876210543,876435210,678534012,786012345,867021435],
   b [b [b [b [b [b [b [b [b [old],100],110,100],b [b [b [up 0 586473210 [11120122012022,10020,10020020220220]],100],
     b [102,b [10102]],100],110,100],b [b [b [b [up 8 876543210 [11,12,10112]],100],110,100],
     b [b [b [up 0 586743210 [10020,11201201,11]],100],b [102,b [10102]],100],110,100],b [13132,13132,b [b [16122,
     b [1016122]],113132,b [102,102]],100],110,100],160,120,b [112,160,120,b [11112,160,120,b [122,160,120]],100],110,
     100],b [b [b [b [b [b [up 6 453762810 [10112,11]],100],110,100],b [b [b [j 1112 1 [10,11010]],100],b [102,
     b [10102]],100],110,100],b [b [b [b [up 4 210648753 [1011002,100220]],100],110,100],b [b [b [j 1112 1 [10,101,
     10]],100],b [102,b [10102]],100],110,100],b [14142,14142,b [b [b [j 1112 1 [10,102201]],b [j 1112 1 [10,101010]]],
     114142,b [102,102]],100],110,100],b [112,b [172,b [122,b [102,b [10102]],100],110,100],b [172,b [122,b [102,
     b [10102]],100],b [122,b [102,b [162]],b [102,102]],100],110,100],14142,b [112,112,112,b [11112,11112,11112,
     b [122,122,122]],100],110,100],160,120,b [b [b [151513,1351513,b [b [b [j 1112 1 [10010,10,10]],
     b [j 1112 1 [10010,101001]]],b [102,b [162]],b [102,102]],100],160,120,b [14142,160,120,b [b [b [18182],
     b [148182]],160,120]],100],b [112,b [16112,15152,b [122,115152,b [102,102]],100],b [12112,135152,b [122,1135152,
     b [102,102]],100],b [14142,14142,14142,b [122,b [102,16122],104142]],100],160,120,b [112,112,160,120,b [10112,
     10112,160,120]],100],110,100],130,b [132,130,15142,130,b [b [14152,b [142152,142152,b [b [b [up 5 652841730 [10,
     10200]],b [j 1112 1 [10010,1001]]],151413,b [102,102]],100],b [124152,124152,b [b [b [up 5 652481730 [10,11]],
     b [j 1112 1 [10010,1001]]],1351413,b [102,102]],100],b [13172,b [b [13122,b [11421353]],151143,b [102,102]],
     b [b [13122,b [11241353]],1351143,b [102,102]],b [b [13122,13122],b [102,1281523],b [102,102]]],100],130,15142,
     130,b [112,130,112,130,b [10112,130,10112,130]],100],110,100],160,120,b [132,130,132,160,120,b [b [14152,14152,
     160,120,b [11132,11132,160,120]],130,b [112,130,15152,130,b [11132,130,11132,130]],160,120,b [112,130,112,160,
     120]],100],110,100],140,130,150,150,120,b [142,140,130,150,150,120,b [132,140,130,150,150,120,b [152,140,130,150,
     150,120]],100],110,100],
   b [b [b [b [b [b [b [b [b [e],100],110,100],b [b [b [e],100],b [112,b [102]],100],110,100],b [b [b [b [e],100],110,
     100],b [b [b [e],100],b [112,b [102]],100],110,100],b [13132,13132,b [b [b [e],b [102]],113132,b [112,112]],100],
     110,100],160,120,b [122,160,120,b [11122,160,120,b [b [b [e],12112],160,120]],100],110,100],b [b [b [b [b [b [e],
     100],110,100],b [b [b [e],100],b [112,b [102]],100],110,100],b [b [b [b [e],100],110,100],b [b [b [e],100],b [112,
     b [102]],100],110,100],b [14142,14142,b [b [b [e],b [102]],114142,b [112,112]],100],110,100],b [122,b [162,
     b [b [b [e],100],b [112,b [102]],100],110,100],b [162,b [b [b [e],100],b [112,b [102]],100],b [b [b [e],b [102]],
     b [112,b [102]],b [112,112]],100],110,100],14142,b [122,122,122,b [11122,11122,11122,b [b [b [e],104142],b [112,
     b [102]],104142]],100],110,100],160,120,b [b [b [128182,183182,b [b [b [e],b [102]],b [112,b [102]],b [112,112]],
     100],160,120,b [14142,160,120,b [b [b [e],12112],160,120]],100],b [122,b [16122,15152,b [b [b [e],b [102]],115152,
     b [112,112]],100],b [12122,135152,b [b [b [e],b [102]],1135152,b [112,112]],100],b [14142,14142,14142,b [b [b [e],
     104142],b [112,b [102]],104142]],100],160,120,b [122,122,160,120,b [10122,10122,160,120]],100],110,100],130,
     b [132,130,15142,130,b [b [14152,b [142152,142152,b [b [b [e],b [102]],151423,b [112,112]],100],b [124152,124152,
     b [b [b [e],b [102]],1351423,b [112,112]],100],b [13162,b [b [b [e],b [102]],12931193,b [112,112]],b [b [b [e],
     b [102]],191193,b [112,112]],b [b [b [e],b [102]],b [112,b [102]],b [112,112]]],100],130,15142,130,b [122,130,122,
     130,b [10122,130,10122,130]],100],110,100],160,120,b [132,130,132,160,120,b [b [14152,14152,160,120,b [11132,
     11132,160,120]],130,b [122,130,15152,130,b [11132,130,11132,130]],160,120,b [122,130,122,160,120]],100],110,100],
     140,130,150,150,120,b [142,140,130,150,150,120,b [132,140,130,150,150,120,b [152,140,130,150,150,120]],100],110,
     100],
   ⟨[786354210,687453120,687210543],[1000,100110,10000,1111,120012,1112,100,100020120,10000201,10200],[876543210,
     786543210,876354210,786354210,876435210,786435210,876453120,786453120,876534120,786534120,876345120,786345120,
     876210543,786210543,876021543,786021543,876102543,786102543,876120453,786120453,876201453,786201453,876012453,
     786012453],[[3,2,5,4,1,0,9,8,11,10,7,6,17,16,13,12,15,14,23,22,19,18,21,20],[6,7,10,11,8,9,0,1,4,5,2,3,18,19,22,
     23,20,21,12,13,16,17,14,15],[12,13,14,15,16,17,18,19,20,21,22,23,0,1,2,3,4,5,6,7,8,9,10,11]]⟩,
   [
 ⟨[],reach 0 6 [0,1,2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify11 : checkNode 9 3 reps base prev11 node11 := by decide +kernel

def prev12 := extend prev11 node11

-- R has order 3 and index 108 in its normalizer, with representatives 28 to 31.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node12 : Node :=
  ⟨⟨[687354021],[⟨0,[876543210,687354021,768435102],[],[1,10,100]⟩]⟩,
   [687543210,876354210,543876210,786453120,786453201,876210543,768543210,876435210,12345678,453867012],
   b [b [b [b [b [b [b [b [b [old],b [up 11 786543210 [10,11]]],160,100],b [b [b [up 9 687543210 [11,10010]],
     b [up 4 648753210 [10011010,10101101101]]],b [102,b [162]],1311313],160,100],b [b [b [12122,135152],160,100],
     b [b [b [1271123],b [up 6 672180453 [100101,10010110]]],b [102,127122],1131313],160,100],b [13132,13132,12112,
     12112],160,100],170,110,120,120,100],b [b [b [b [b [b [18182],b [184182]],160,100],
     b [b [b [up 2 736458120 [100110010101,100100101010]],b [up 3 672458130 [101100100,110011]]],b [102,b [162]],
     b [102,102]],160,100],b [b [b [b [18182],1135717514],160,100],b [b [b [up 1 786534120 [111,100110010]],
     b [148182]],b [102,b [162]],b [102,102]],160,100],b [14142,14142,b [b [b [up 7 345678120 [111,10110]],
     b [j 101 5 [10,101001]]],140142,b [102,102]],b [b [b [15691593],b [10891953]],104142,b [102,102]]],160,100],
     b [112,b [172,14591753,160,100],b [172,145911354,b [122,b [102,10181953],1038011894],b [122,b [102,11831953],
     1168011894]],160,100],14142,b [112,112,112,b [16112,16112,16112,125152],b [10112,10112,10112,1235152]],160,100],
     170,110,120,120,100],130,b [132,130,15142,130,b [b [14152,b [12132,141152,b [b [b [up 10 852741630 [10,101]],
     b [up 5 867453120 [111,10]]],151413,12132],b [b [b [up 5 562841730 [10,10100]],b [j 1001011 5 [10,1001]]],151413,
     b [102,102]]],b [12132,114152,12132,1351413],b [12132,b [b [13122,12401152],151143,12132],b [b [13122,13091253],
     b [102,12352192],12521923],12132],b [12132,12132,1351143,12132]],130,15142,130,12132,130],160,100],170,110,120,
     120,100],140,130,150,150,110,120,120,100],
   b [b [b [b [b [b [b [b [b [e],b [e]],160,100],b [b [b [e],b [e]],b [102,b [162]],1311313],160,100],b [b [b [12122,
     135152],160,100],b [b [b [1271123],b [e]],b [102,127122],1131313],160,100],b [13132,13132,12112,12112],160,100],
     170,110,120,120,100],b [b [b [b [b [b [18182],b [184182]],160,100],b [b [b [e],b [e]],b [102,b [162]],b [102,
     102]],160,100],b [b [b [b [18182],1135717514],160,100],b [b [b [e],b [148182]],b [102,b [162]],b [102,102]],160,
     100],b [14142,14142,b [b [b [e],b [e]],140142,b [102,102]],b [b [b [15691593],b [10891953]],104142,b [102,102]]],
     160,100],b [112,b [172,14591753,160,100],b [172,145911354,b [122,b [102,10181953],1038011894],b [122,b [102,
     11831953],1168011894]],160,100],14142,b [112,112,112,b [16112,16112,16112,125152],b [10112,10112,10112,1235152]],
     160,100],170,110,120,120,100],130,b [132,130,15142,130,b [b [14152,b [12132,141152,b [b [b [e],b [e]],151413,
     12132],b [b [b [e],b [e]],151413,b [102,102]]],b [12132,114152,12132,1351413],b [12132,b [b [13122,12401152],
     151143,12132],b [b [13122,13091253],b [102,12352192],12521923],12132],b [12132,12132,1351143,12132]],130,15142,
     130,12132,130],160,100],170,110,120,120,100],140,130,150,150,110,120,120,100],
   ⟨[21876543,354876210,534786120],[12112,1101220,111122,11121,1020111,12120,11221,11122,10222,101012],[876543210,
     687543210,768543210,876354210,687354210,768354210,876435210,687435210,768435210,543876210,354876210,435876210,
     543687210,354687210,435687210,543768210,354768210,435768210,786453120,867453120,678453120,786534120,867534120,
     678534120,786345120,867345120,678345120,453786120,534786120,345786120,453867120,534867120,345867120,453678120,
     534678120,345678120,876210543,687210543,768210543,876021543,687021543,768021543,876102543,687102543,768102543,
     210876543,21876543,102876543,210687543,21687543,102687543,210768543,21768543,102768543,786120453,867120453,
     678120453,786201453,867201453,678201453,786012453,867012453,678012453,120786453,201786453,12786453,120867453,
     201867453,12867453,120678453,201678453,12678453,543210876,354210876,435210876,543021876,354021876,435021876,
     543102876,354102876,435102876,210543876,21543876,102543876,210354876,21354876,102354876,210435876,21435876,
     102435876,453120786,534120786,345120786,453201786,534201786,345201786,453012786,534012786,345012786,120453786,
     201453786,12453786,120534786,201534786,12534786,120345786,201345786,12345786],[[46,47,45,49,50,48,52,53,51,39,40,
     41,42,43,44,36,37,38,64,65,63,67,68,66,70,71,69,57,58,59,60,61,62,54,55,56,82,83,81,85,86,84,88,89,87,75,76,77,78,
     79,80,72,73,74,100,101,99,103,104,102,106,107,105,93,94,95,96,97,98,90,91,92,8,6,7,2,0,1,5,3,4,17,15,16,11,9,10,
     14,12,13,26,24,25,20,18,19,23,21,22,35,33,34,29,27,28,32,30,31],[10,11,9,13,14,12,16,17,15,3,4,5,6,7,8,0,1,2,28,
     29,27,31,32,30,34,35,33,21,22,23,24,25,26,18,19,20,73,74,72,76,77,75,79,80,78,84,85,86,87,88,89,81,82,83,91,92,90,
     94,95,93,97,98,96,102,103,104,105,106,107,99,100,101,44,42,43,38,36,37,41,39,40,53,51,52,47,45,46,50,48,49,62,60,
     61,56,54,55,59,57,58,71,69,70,65,63,64,68,66,67],[28,27,29,34,33,35,31,30,32,21,23,22,18,20,19,24,26,25,10,9,11,
     16,15,17,13,12,14,3,5,4,0,2,1,6,8,7,91,90,92,97,96,98,94,93,95,102,104,103,99,101,100,105,107,106,73,72,74,79,78,
     80,76,75,77,84,86,85,81,83,82,87,89,88,62,61,60,59,58,57,56,55,54,71,70,69,68,67,66,65,64,63,44,43,42,41,40,39,38,
     37,36,53,52,51,50,49,48,47,46,45]]⟩,
   [
 ⟨[21876543,768354210,453786120],mark 28,[0,104,101,104,101,0,101,0,1001,101011,1001,10011,1001,10011,10101,10011,
     101011,1001,10101,10101,10101,10101,10101,10101,10101,10101,10101,0,1031,1013,1031,1013,0,1013,0,1031,10303,1001,
     1004,1001,100,10303,10011,10101,100,10,0,101,0,101,10,101,10,0,103,0,1013,0,1013,103,1013,103,0,100,100,100,100,
     100,100,100,100,100,10,1001,0,1001,0,10,0,10,101,10303,1001,1002,1001,100,10303,1004,10303,100,100,100,100,100,
     100,100,100,100,100,103,1031,0,1031,0,103,0,103,1013]⟩,
 ⟨[21876543,768354210],mark 29,[0,103,101,103,101,0,101,0,1001,101011,1001,10011,1001,10011,10101,10011,101011,1001,
     10101,10101,10101,10101,10101,10101,10101,10101,10101,m 0 1 [11,12,10],m 0 10 [1221,12,102],m 0 16 [121,12,1000],
     m 0 10 [1001,12,1000],m 0 16 [121,12,10],m 0 1 [11,12,102],m 0 16 [121,12,102],m 0 1 [11,12,1000],m 0 10 [1221,12,
     10],101011,1001,1003,1001,100,101011,10011,10101,100,10,0,101,0,101,10,101,10,0,m 0 125 [121,123,10],m 0 1 [11,12,
     1102],m 0 10 [1221,12,110],m 0 1 [11,12,11202],m 0 10 [1221,12,1120],m 0 16 [121,12,1130],m 0 10 [1221,12,10010],
     m 0 16 [121,12,11023],m 0 1 [11,12,1103],100,100,100,100,100,100,100,100,100,10,1001,0,1001,0,10,0,10,101,101011,
     1001,1002,1001,100,101011,1003,101011,100,100,100,100,100,100,100,100,100,100,m 0 10 [1221,12,1110],m 0 16 [121,
     12,1021],m 0 1 [11,12,10212],m 0 16 [121,12,10212],m 0 1 [11,12,1301],m 0 10 [1221,12,1021],m 0 1 [11,12,1021],
     m 0 10 [1100,12,10001],m 0 16 [121,12,1301]]⟩,
 ⟨[21876543,345678120],mark 30,[0,103,101,103,101,m 0 10 [1001,10,12],101,m 0 10 [101,100,12],1001,101011,1001,10011,
     1001,10011,10101,10011,101011,1001,10101,10101,10101,10101,10101,10101,10101,10101,10101,1012,m 0 10 [1021,100,
     12],1021,m 0 10 [1001,102,12],1021,1012,1021,1012,0,10202,1001,1003,1001,100,10202,10011,10101,100,10,0,101,
     m 0 10 [10101,1110,12],101,10,101,10,m 0 10 [10,1001,12],1012,102,0,102,m 0 10 [120,1030,12],1012,m 0 11 [1001,
     1021,12],1012,102,100,100,100,100,100,100,100,100,100,10,1001,m 0 10 [1101,10011,12],1001,0,10,m 0 10 [100,1103,
     12],10,101,10202,1001,10011,1001,100,10202,1003,10202,100,100,100,100,100,100,100,100,100,100,0,102,1021,102,1012,
     m 0 11 [102,1003,12],1021,m 0 10 [1100,10123,12],102]⟩,
 ⟨[786201453],reach 0 6 [0,1,2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
     0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,m 0 15 [10,111121,101],m 0 19 [111011,1121,11011],
     m 0 159 [100,10101,1100],m 0 19 [1110,1121,110],10,m 0 186 [10,111,1010],10,m 0 15 [1011,111121,10111],10101,1002,
     10022,10022,100,10101,1002,10101,100,100,100,100,100,100,100,100,100,100,m 0 15 [110102,111121,10],101,
     m 0 1 [11000,1002,10102],101,m 0 108 [10001,111,11121],m 0 15 [101,10000,1011],m 0 154 [101,1112,10],
     m 0 15 [10111,100,10002],101]⟩,
 ⟨[21876543],mark 31,[0,102,101,102,101,m 1 1 [11,10],101,m 1 1 [11,100],1001,101011,1001,10011,1001,10011,10101,10011,
     101011,1001,10101,10101,10101,10101,10101,10101,10101,10101,10101,m 0 1 [11,101201,10],m 0 10 [100001,100,1000],
     m 0 179 [1112,10000,1101],m 0 10 [1001,10000,1000],m 0 17 [10110,1101101,10],m 0 1 [11,100,1000],m 0 16 [1001,100,
     1000],m 0 1 [11,10000,1000],m 2 1 [11,10],101011,1001,1002,1001,100,101011,10011,10101,100,10,0,101,m 1 1 [11,
     1110],101,10,101,10,m 1 1 [11,1001],m 0 1168 [111,1101101,10],m 0 1 [11,11010,111012],m 2 1 [11,110],m 0 1 [11,
     1020,12011],m 0 178 [100010,100,1000],m 0 17 [1001,1020,1120],m 0 168 [1010,10000,1000],m 0 18 [11122,10000,1000],
     m 0 1 [11,100020,1102],100,100,100,100,100,100,100,100,100,10,1001,m 1 1 [11,10011],1001,0,10,m 1 1 [11,1102],10,
     101,101011,1001,10011,1001,100,101011,1002,101011,100,100,100,100,100,100,100,100,100,100,m 2 1 [11,1110],
     m 0 18 [11122,11010,1011],m 0 1 [11,1002,11102],m 0 1135 [111,1101101,10],m 0 1 [11,100002,1201],m 0 198 [110000,
     100,1000],m 0 1 [11,10101,11011],m 0 10 [1100,100002,10001],m 0 16 [1100,1002,1201]]⟩,
 ⟨[876210543],reach 0 6 [0,1,2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
     0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,100101,100101,100101,10101,10,100101,10,10101,101,
     1002,10001,10001,100,101,1002,101,100,100,100,100,100,100,100,100,100,100,10101,10101,10101,10101,10101,10101,
     10101,10101,10101]⟩,
 ⟨[786120453],reach 0 6 [0,1,2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
     0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,m 0 195 [1002,1010010,11],m 0 189 [100,1010010,11],
     m 2 12 [10,1001],m 0 1168 [10,101021,11],10,m 2 186 [10,112],10,m 0 1589 [10,101012,11],10101,1002,10022,10022,
     100,10101,1002,10101,100,100,100,100,100,100,100,100,100,100,101,m 0 189 [10101,100020,11],m 0 195 [101012,100002,
     11],m 2 152 [110,120],m 0 195 [1102,1002,11],101,m 2 12 [101,1010],101,m 0 189 [110,1020,11]]⟩,
 ⟨[],reach 0 3 [0,1,2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,m 5 1 [10],10011,1001,
     1001,100,m 5 17 [101],10011,m 5 11 [1000],100,10,m 4 1 [10],m 4 13 [10],m 4 16 [10],m 4 130 [10],10,m 4 103 [10],
     10,m 4 10 [10],m 6 1 [10],m 6 10 [10],m 6 16 [10],m 3 1 [10],m 3 10 [10],m 3 16 [10],m 3 13 [10],m 3 103 [10],
     m 3 14 [101],100,100,100,100,100,100,100,100,100,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
     0,0,0,0]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify12 : checkNode 9 3 reps base prev12 node12 := by decide +kernel

def prev13 := extend prev12 node12

set_option maxHeartbeats 1000000 in
theorem value : a 9 = 34 := by
  let : Fact (9 ≤ 10) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h0 : Known 9 reps prev0 := initial _ _
  have h1 : Known 9 reps prev1 := add_node validBook validBase h0 verify0
  have h2 : Known 9 reps prev2 := add_node validBook validBase h1 verify1
  have h3 : Known 9 reps prev3 := add_node validBook validBase h2 verify2
  have h4 : Known 9 reps prev4 := add_node validBook validBase h3 verify3
  have h5 : Known 9 reps prev5 := add_node validBook validBase h4 verify4
  have h6 : Known 9 reps prev6 := add_node validBook validBase h5 verify5
  have h7 : Known 9 reps prev7 := add_node validBook validBase h6 verify6
  have h8 : Known 9 reps prev8 := add_node validBook validBase h7 verify7
  have h9 : Known 9 reps prev9 := add_node validBook validBase h8 verify8
  have h10 : Known 9 reps prev10 := add_node validBook validBase h9 verify9
  have h11 : Known 9 reps prev11 := add_node validBook validBase h10 verify10
  have h12 : Known 9 reps prev12 := add_node validBook validBase h11 verify11
  have h13 : Known 9 reps prev13 := add_node validBook validBase h12 verify12
  exact classify (n := 9) (p := 3) (ds := reps) (s := base) (prev := prev13)
    (by decide) (by decide) (Or.inl ⟨2,rfl⟩) validBook validBase h13
    (List.mem_append_right _ List.mem_cons_self)

end D9

/-! ### Degree 10 -/

namespace D10

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def reps : Book := [
  ⟨[4321098765,8976543210,5987604321,7958632041],[⟨0,[9876543210,4321098765,5987604321,432159876,6598710432,6795813204,
     1043265987,1320467958,7659821043,1240368759],[8976543210,9876534210,8679541320,7856924310],[1,10,12,102,122,123,
     1022,1023,1222,1230,11,1010,1223,1232]⟩,⟨5,[9876543210,7856924310,7956824310,5896732410,7859634120],[9876534210,
     8679541320,9786543210],[1,13,130,133,1302,11,12,13303]⟩,⟨1,[9876543210,8679541320,6978542130,6978532140],
     [9876534210,9786543210,9876523410,9867543210,7896543210],[1,11,111,1110,10,12,11011,11121,11211]⟩,⟨6,[9876543210,
     9867543210,9768543210,7869543210],[9876534210,9786543210,9876523410,7896543210],[1,13,131,134,10,11,12,14]⟩,⟨2,
     [9876543210,9876523410,9876524310],[9876534210,9786543210,7896543210],[1,12,120,10,11,13]⟩,⟨7,[9876543210,
     9786543210,7896543210],[9876534210,8976543210],[1,11,12,10,1121]⟩,⟨3,[9876543210,9876534210],[8976543210],[1,10,
     11]⟩,⟨8,[9876543210,8976543210],[],[1,10]⟩]⟩,
  ⟨[4321098765,8976534210,5987604321,7958632041],[⟨0,[9876543210,4321098765,5987604321,432159876,6598710432,6795813204,
     1043265987,1320467958,7659821043,1240368759],[8976534210,8679541320,7856924310],[1,10,12,102,122,123,1022,1023,
     1222,1230,11,1223,1232]⟩,⟨5,[9876543210,7856924310,7956823410,5896732410,7859631420],[8976534210,8679541320,
     9687514230],[1,12,120,122,1201,10,11,12212]⟩,⟨1,[9876543210,8679541320,9687514230,8697513240],[8976534210,
     8967524310,6879523410],[1,11,12,120,10,121,11011]⟩,⟨6,[9876543210,8967524310,6879523410,6978524310],[8976534210,
     9876532410,9786523410],[1,11,12,120,10,111,1121]⟩,⟨2,[9876543210,9876532410,8976542310],[8976534210,9786534210],
     [1,11,110,10,112]⟩,⟨7,[9876543210,9786534210,8796543210],[8976534210],[1,11,110,10]⟩,⟨3,[9876543210,8976534210],
     [],[1,10]⟩]⟩,
  ⟨[3421098765,5987604321,7958632041],[⟨0,[9876543210,3421098765,5987604321,4032159876,6598710432,6795813204,143265987,
     3120467958,7659821043,1230468759],[8976534210,8679541320,7856924310],[1,10,11,101,111,112,1011,1012,1111,1120,100,
     1112,1121]⟩,⟨5,[9876543210,7856924310,7956823410,5896732410,7859631420],[8976534210,8679541320,9687514230],[1,12,
     120,122,1201,10,11,12212]⟩,⟨1,[9876543210,8679541320,9687514230,8697513240],[8976534210,8967524310,6879523410],[1,
     11,12,120,10,121,11011]⟩,⟨6,[9876543210,8967524310,6879523410,6978524310],[8976534210,9876532410,9786523410],[1,
     11,12,120,10,111,1121]⟩,⟨2,[9876543210,9876532410,8976542310],[8976534210,9786534210],[1,11,110,10,112]⟩,⟨7,
     [9876543210,9786534210,8796543210],[8976534210],[1,11,110,10]⟩,⟨3,[9876543210,8976534210],[],[1,10]⟩]⟩,
  ⟨[4321098765,5987604321,7958632041],[⟨0,[9876543210,4321098765,5987604321,432159876,6598710432,6795813204,1043265987,
     1320467958,7659821043,1240368759],[8679541320,7856924310],[1,10,11,101,111,112,1011,1012,1111,1120,1112,1121]⟩,⟨5,
     [9876543210,7856924310,7659834120,5896732410,7958614230],[8679541320,9687514230],[1,11,110,111,1100,10,11101]⟩,⟨1,
     [9876543210,8679541320,9687514230,9768531240],[8967524310,8796532410],[1,10,11,111,110,10100]⟩,⟨6,[9876543210,
     8967524310,7869543210,6978524310],[8796532410,9876532410],[1,10,101,1010,11,100]⟩,⟨2,[9876543210,8796532410,
     7986524310],[7986543210],[1,10,100,1001]⟩,⟨7,[9876543210,7986543210,8796543210],[],[1,10,100]⟩]⟩,
  ⟨[9476583210,9786534210,5987604321,7540618923],[⟨0,[9876543210,5987604321,7540618923,6598710432,8530617924,
     4613025798,675423189,3614025897,1028396475,2139457086],[9476583210,9786534210,9641728530],[1,12,13,122,131,133,
     1223,1331,1333,13332,10,11,1312]⟩,⟨1,[9876543210,9641728530,9631827540,9123456780,9183654720,9124356870,
     9358271460,9368172450],[9476583210,9786534210,9368572410],[1,12,121,122,1212,1221,1222,12122,10,11,121022]⟩,⟨2,
     [9876543210,9368572410,9364572810,9467582310,9283564710,9432587610],[9476583210,9786534210],[1,12,120,121,122,
     1222,10,11]⟩,⟨3,[9876543210,9786534210,9746538210,9836547210],[9476583210],[1,11,110,1101,10]⟩,⟨4,[9876543210,
     9476583210],[],[1,10]⟩]⟩,
  ⟨[9476583210,5987604321,7540618923],[⟨0,[9876543210,5987604321,7540618923,6598710432,8601729534,4613025798,675423189,
     1028396475,3046198257,2139457086],[9712835640,9724136850],[1,11,12,111,121,122,1112,1222,11122,12221,1211,12201]⟩,
     ⟨1,[9876543210,9712835640,9724136850,9146758230,9163452780,9534217860,9425386170,9853641720],[9368572410,
     9472583610],[1,10,11,100,110,1001,1100,10010,10001,10101]⟩,⟨2,[9876543210,9368572410,9472583610,9283564710,
     9324576810,9247568310],[9836547210,9476583210],[1,10,11,100,101,1010,10001,10100]⟩,⟨3,[9876543210,9836547210],
     [9476583210],[1,10,11]⟩,⟨4,[9876543210,9476583210],[],[1,10]⟩]⟩,
  ⟨[9786534210,5987604321,7540618923],[⟨0,[9876543210,5987604321,7540618923,6598710432,8530617924,4613025798,675423189,
     3614025897,1028396475,2139457086],[9786534210,9641728530,9712835640],[1,11,12,111,120,122,1112,1220,1222,12221,10,
     1201,1211]⟩,⟨1,[9876543210,9641728530,9712835640,9123456780,9234167850,9435687120,9124356870,9358271460],
     [9786534210,9463582710],[1,11,12,111,112,121,1110,1111,10,11102]⟩,⟨2,[9876543210,9463582710,9364572810,9832547610,
     9238567410,9427586310],[9786534210,9346578210],[1,11,110,111,1101,1111,10,111011]⟩,⟨3,[9876543210,9786534210,
     9346578210,9436587210],[],[1,10,11,101]⟩]⟩,
  ⟨[9386574210,5987604321,7540618923],[⟨0,[9876543210,5987604321,7540618923,6598710432,8570613924,4613025798,675423189,
     3580614927,1028396475,2139457086],[9386574210,9681724530],[1,11,12,111,120,122,1112,1200,1222,12221,10,1201]⟩,⟨1,
     [9876543210,9681724530,9631827540,9641328570,9143658720,9671423580,9324176850,9183254760],[9386574210,9364572810],
     [1,11,110,1100,1101,11000,11011,110001,10,1100011]⟩,⟨2,[9876543210,9364572810,9467582310,9768532410,9863542710,
     9342578610],[9386574210],[1,11,110,1100,11000,110001,10]⟩,⟨3,[9876543210,9386574210,9436587210,9746538210],[],[1,
     10,100,1000]⟩]⟩,
  ⟨[5987604321,7540618923],[⟨0,[9876543210,5987604321,7540618923,6598710432,8601729534,4613025798,675423189,1028396475,
     3046198257,2139457086],[9712835640,9287164350,9574213860],[1,10,11,100,110,111,1001,1111,10011,11110,1100,111101,
     1001001]⟩,⟨1,[9876543210,9712835640,9287164350,9574213860,9146758230,9671423580,9857641320,9186354270],
     [9768532410,9328576410],[1,10,11,12,100,110,112,121,102,111]⟩,⟨2,[9876543210,9768532410,9687524310,9283564710,
     9832547610,9724536810],[9436587210],[1,10,100,101,1001,10010,1011]⟩,⟨3,[9876543210,9436587210],[],[1,10]⟩]⟩,
  ⟨[8936457210,2568974310,5987604321,5604719823],[⟨0,[9876543210,5987604321,5604719823,6598710432,4605318927,
     9807612534,7431025689,4756023198,7809415236,8903612475],[2568974310,1437926580],[1,12,13,122,130,131,133,1223,
     1301,1310,11,1303]⟩,⟨1,[9876543210,1437926580,1746238950,8263157940,1678345290,5384196270,4576893120,9457128360,
     9642817530],[2568974310,4653972810],[1,11,110,111,1100,1110,1111,11100,11101,10,11011]⟩,⟨2,[9876543210,2568974310,
     4653972810,3985267410,7894263510,7392458610,4259386710,6527384910],[8936457210],[1,10,11,100,110,111,1000,1100,
     101]⟩,⟨3,[9876543210,8936457210],[],[1,10]⟩]⟩,
  ⟨[8936457210,5987604321,5604719823],[⟨0,[9876543210,5987604321,5604719823,6598710432,4605318927,6710825934,
     7431025689,4756023198,6310924875,1074389256],[8936457210,7821936540],[1,11,12,111,120,121,122,1112,1210,11122,10,
     1211]⟩,⟨1,[9876543210,7821936540,3921876450,2854761930,6754821390,2945361870,5893214760,6345921780,5739614820],
     [8936457210,3985267410],[1,11,110,111,1101,1110,1111,11010,11101,10,11011011]⟩,⟨2,[9876543210,3985267410,
     7894263510,7392458610],[8936457210],[1,11,110,111,10]⟩,⟨3,[9876543210,8936457210],[],[1,10]⟩]⟩,
  ⟨[2568974310,5987604321,5604719823],[⟨0,[9876543210,5987604321,5604719823,6598710432,9807612534,7431025689,
     4756023198,2506813947,8042136795,1074389256],[2568974310,5918723640],[1,11,12,111,120,122,1112,1200,1221,11122,10,
     1201]⟩,⟨1,[9876543210,5918723640,9215634870,7549163820,2319847560,6972184530,3412576980,4713968250,3246718590],
     [2568974310],[1,11,110,111,1100,1110,11000,110000,110001,10]⟩,⟨2,[9876543210,2568974310,3985267410,4259386710,
     7392458610,6423795810,8734629510,5647832910],[],[1,10,100,1000,10000,100000,1000000,10000000]⟩]⟩,
  ⟨[5248796310,5987604321,5604719823],[⟨0,[9876543210,5987604321,5604719823,6598710432,7809415236,6710825934,
     7431025689,4756023198,8915026347,4961037825],[5248796310,7821936540],[1,11,12,111,120,121,122,1112,1201,1220,10,
     1211]⟩,⟨1,[9876543210,7821936540,4231568790,2854761930,9361782450,3564918270,3279481560,6913748520,6345921780],
     [5248796310,6527384910],[1,11,110,111,1100,1101,1110,11011,11100,10,11101]⟩,⟨2,[9876543210,5248796310,6527384910,
     7392458610,3985267410,8734629510,4653972810,2469835710],[],[1,10,11,100,101,110,1000,1001]⟩]⟩,
  ⟨[5987604321,5604719823],[⟨0,[9876543210,5987604321,5604719823,6598710432,6710825934,7431025689,4756023198,
     8042136795,1074389256,6318294057],[7821936540,4926851370],[1,10,11,100,110,111,1001,1110,10011,11101,1100,
     111011]⟩,⟨1,[9876543210,7821936540,4926851370,2854761930,2937416850,3751894620,5893214760,5762341890,3412576980],
     [3985267410],[1,10,11,100,101,110,1000,1010,1011,1001]⟩,⟨2,[9876543210,3985267410,7392458610,8734629510],[],[1,10,
     100,1000]⟩]⟩,
  ⟨[9874563210,6975831420,5987604321,3987406521],[⟨0,[9876543210,5987604321,8697503142,9567801234,9758614203,
     9738416205,9547801236,6719325408,5608912347,5726148309],[9874563210,6975831420],[1,12,121,1211,1212,1213,12110,
     12131,121102,121311,10,11]⟩,⟨1,[9876543210,6975831420,5678912340,5478912360,8579624130,8379624150,9176543280,
     6275831490],[9874563210,2876543910,9876345210],[1,11,111,1110,1111,11101,111011,1110111,10,110111,111101]⟩,⟨2,
     [9876543210,2876543910],[9874563210,9876345210],[1,11,10,12]⟩,⟨3,[9876543210,9876345210],[9874563210],[1,11,10]⟩,
     ⟨4,[9876543210,9874563210],[],[1,10]⟩]⟩,
  ⟨[9874563210,5678912340,5987604321,3987406521],[⟨0,[9876543210,5987604321,9567801234,6598710432,9547801236,
     8956740123,7439821065,5917604328,5608912347,7125634089],[9874563210,5678912340,3478912560],[1,12,121,122,1210,
     1221,1223,12101,12102,12231,10,11,1213]⟩,⟨1,[9876543210,5678912340,3478912560,2176543980],[9874563210,9874365210,
     2876543910],[1,11,12,121,10,112,1201]⟩,⟨2,[9876543210,2876543910],[9874563210,9874365210],[1,12,10,11]⟩,⟨3,
     [9876543210,9874365210],[9874563210],[1,11,10]⟩,⟨4,[9876543210,9874563210],[],[1,10]⟩]⟩,
  ⟨[6975831420,5987604321,3987406521],[⟨0,[9876543210,5987604321,8697503142,9567801234,9758614203,9738416205,
     3849720516,6719325408,4905831627,5726148309],[6975831420,3478912560],[1,11,110,1100,1101,1102,11012,11020,110121,
     110200,10,11002]⟩,⟨1,[9876543210,6975831420,3478912560,5678912340,8379426150,2174365980,8579624130,4273158690],
     [9874365210,2874563910],[1,10,11,100,101,111,1000,1011,1001,101011]⟩,⟨2,[9876543210,2874563910],[9874365210],[1,
     11,10]⟩,⟨3,[9876543210,9874365210],[],[1,10]⟩]⟩,
  ⟨[6973851420,5987604321,3987406521],[⟨0,[9876543210,5987604321,8697305142,9367108254,9758416203,9738614205,
     3849027516,6719325408,4905138627,3726148509],[6973851420,3678219540],[1,11,110,1100,1101,1102,11012,11020,110121,
     110200,10,11002]⟩,⟨1,[9876543210,6973851420,3678219540,8379624150,9176345280,6273158490,3478912560,8579426130],
     [9874365210,2874563910],[1,10,11,101,1010,10100,10101,101001,1001,110101]⟩,⟨2,[9876543210,2874563910],
     [9874365210],[1,11,10]⟩,⟨3,[9876543210,9874365210],[],[1,10]⟩]⟩,
  ⟨[9874563210,5987604321,3987406521],[⟨0,[9876543210,5987604321,6598710432,7659821043,7439821065,8765932104,
     8743952106,9804563217,5910674328,6521780439],[9874563210,9874365210,9174563280,2176543980],[1,11,111,1111,1112,
     11111,11112,111121,1111211,11112111,10,111112,111221,112111]⟩,⟨1,[9876543210,9174563280],[9874563210,9874365210,
     2874563910],[1,12,10,11,123]⟩,⟨2,[9876543210,2874563910],[9874563210,9874365210],[1,12,10,11]⟩,⟨3,[9876543210,
     9874365210],[9874563210],[1,11,10]⟩,⟨4,[9876543210,9874563210],[],[1,10]⟩]⟩,
  ⟨[5678912340,5987604321,3987406521],[⟨0,[9876543210,5987604321,9567801234,6598710432,8956740123,7439821065,
     9347801256,7125634089,5217604398,5408912367],[5678912340,3478912560,3678219540],[1,11,110,111,1110,1112,11102,
     11120,111020,111021,10,1102,1201]⟩,⟨1,[9876543210,5678912340,3478912560,2176543980],[9874365210,2876345910],[1,10,
     11,110,101,102]⟩,⟨2,[9876543210,2876345910],[9874365210],[1,11,10]⟩,⟨3,[9876543210,9874365210],[],[1,10]⟩]⟩,
  ⟨[5671982340,5987604321,3987406521],[⟨0,[9876543210,5987604321,9567108234,6598710432,5917406328,1956740823,
     7439821065,9547801236,6528017439,5608912347],[5671982340,5678219340],[1,11,110,111,1100,1110,1112,11000,11001,
     110001,10,1101]⟩,⟨1,[9876543210,5671982340,9174563280,5478912360],[2874563910,2876345910],[1,10,100,1000,101,
     111]⟩,⟨2,[9876543210,2874563910],[9874365210],[1,10,101]⟩,⟨3,[9876543210,9874365210],[],[1,10]⟩]⟩,
  ⟨[5987604321,3987406521],[⟨0,[9876543210,5987604321,6598710432,7659821043,7439821065,8765932104,8743952106,
     9804563217,5910674328,6521780439],[9874365210,9174563280,2176543980],[1,10,100,1000,1001,10000,10001,100010,
     1000100,10001000,100001,100110,101000]⟩,⟨1,[9876543210,9174563280],[9874365210,2874563910],[1,11,10,112]⟩,⟨2,
     [9876543210,2874563910],[9874365210],[1,11,10]⟩,⟨3,[9876543210,9874365210],[],[1,10]⟩]⟩,
  ⟨[7894263510,5987604321,1389460752],[⟨0,[9876543210,5987604321,1389460752,4138926075,2495071863,5031692847,249537186,
     6503179284,2031475869,6142753908],[7894263510,8941375260],[1,11,12,112,121,122,1121,1122,1220,1221,10,11112]⟩,⟨1,
     [9876543210,8941375260,8761392540,9416582370,7614285390,4167293580],[7894263510],[1,11,110,1101,11010,110101,10]⟩,
     ⟨2,[9876543210,7894263510],[],[1,10]⟩]⟩,
  ⟨[5987604321,1389460752],[⟨0,[9876543210,5987604321,1389460752,4138926075,2495071863,5031692847,249537186,6503179284,
     6142753908,2761408539],[7614285390,8941375260],[1,10,11,101,110,111,1010,1011,1110,10101,1101,10001]⟩,⟨1,
     [9876543210,7614285390,8941375260,1498362570,4167293580,6789512340],[],[1,10,11,100,101,110]⟩]⟩,
  ⟨[3210498765,9867534210,5987604321,7965832041],[⟨0,[9876543210,3210498765,5987604321,8765932104,4321059876,
     2041379658,6598710432,2104387659,8675942103,3421059867],[9867534210,5879641320],[1,10,12,100,102,103,122,1000,
     1001,1021,11,1223]⟩,⟨1,[9876543210,5879641320,6875942130,7865932140],[9867534210,9856723410],[1,11,111,1110,10,
     11011]⟩,⟨2,[9876543210,9856723410,9857624310],[9867534210],[1,11,110,10]⟩,⟨3,[9876543210,9867534210],[],[1,10]⟩]⟩,
  ⟨[3210498765,5987604321,7965832041],[⟨0,[9876543210,3210498765,5987604321,8765932104,4321059876,2041379658,
     6598710432,2104387659,9658720413,432165987],[5879641320,9857624310],[1,10,11,100,101,102,111,1000,1002,1011,1112,
     1121]⟩,⟨1,[9876543210,5879641320,6875942130,7856923140],[9857624310],[1,10,100,1001,11]⟩,⟨2,[9876543210,
     9857624310,9865732410],[],[1,10,100]⟩]⟩,
  ⟨[3201489765,5987604321,7965832041],[⟨0,[9876543210,3201489765,5987604321,9756823014,4312095876,2014397658,
     6598710432,7685902143,423156987,3120458769],[5867934120,5879641320],[1,10,11,100,101,102,111,1002,1011,1021,1001,
     1112]⟩,⟨1,[9876543210,5867934120,6897514230,7856923140],[9865732410],[1,10,101,1010,110]⟩,⟨2,[9876543210,
     9865732410,9857624310],[],[1,10,100]⟩]⟩,
  ⟨[4321098765,8697543210,5987604321,7659804321],[⟨0,[9876543210,4321098765,5987604321,432159876,432176598,6598710432,
     432158697,1043287659,5987621043,6598732104],[8697543210,6598731420],[1,10,12,102,103,122,1021,1023,1030,10230,11,
     102130]⟩,⟨5,[9876543210,6598731420,7586931420,9567831420,9758612340],[8697543210,8697524130],[1,11,110,1100,1101,
     10,11101]⟩,⟨1,[9876543210,8697524130,6789512340,7968531420],[8697543210],[1,11,111,1111,10]⟩,⟨6,[9876543210,
     8697543210,6789543210,7968543210],[],[1,10,100,1000]⟩]⟩,
  ⟨[4321098765,6789543210,8697531420,5987604321,7659804321],[⟨0,[9876543210,4321098765,5987604321,432159876,432176598,
     5869703142,432156789,314258697,5987621043,5678901234],[6789543210,8697531420,8956712340],[1,10,13,103,104,132,
     1031,1032,1040,1322,11,12,13224]⟩,⟨5,[9876543210,8956712340,7659812340,6857924130,9758624130],[6789543210,
     8697531420],[1,12,120,121,1201,10,11]⟩,⟨1,[9876543210,8697531420,6789512340,7968524130],[6789543210],[1,11,111,
     1111,10]⟩,⟨6,[9876543210,6789543210],[],[1,10]⟩]⟩,
  ⟨[3142098765,6789543210,5987604321,7659804321],[⟨0,[9876543210,3142098765,5987604321,4203159876,4203176598,
     6598710432,4203156789,314265987,7659821043,5869720314],[6789543210,5869724130],[1,10,12,102,103,122,1021,1022,
     1222,10220,11,102120]⟩,⟨5,[9876543210,5869724130,5796824130,7895612340,8765912340],[6789543210,8697531420],[1,11,
     110,111,1110,10,11101]⟩,⟨1,[9876543210,8697531420,6789512340,7968524130],[6789543210],[1,11,111,1111,10]⟩,⟨6,
     [9876543210,6789543210],[],[1,10]⟩]⟩,
  ⟨[4321098765,6789543210,5987604321,7659804321],[⟨0,[9876543210,4321098765,5987604321,432159876,432176598,6598710432,
     432156789,1043265987,5987621043,5987601234],[6789543210,6598712340],[1,10,12,102,103,122,1021,1022,1030,10210,11,
     102102]⟩,⟨5,[9876543210,6598712340,9567812340,8765943210,7895643210],[6789543210,9876512340],[1,11,110,111,1110,
     10,111111]⟩,⟨1,[9876543210,9876512340],[6789543210],[1,11,10]⟩,⟨6,[9876543210,6789543210],[],[1,10]⟩]⟩,
  ⟨[4321098765,8697531420,5987604321,7659804321],[⟨0,[9876543210,4321098765,5987604321,432159876,432176598,5869703142,
     314258697,1043287659,5987621043,5678901234],[8697531420,8956712340],[1,10,12,102,103,121,1021,1023,1030,1211,11,
     12113]⟩,⟨5,[9876543210,8956712340,6857924130,7659843210,9758631420],[8697531420],[1,11,110,1100,11000,10]⟩,⟨1,
     [9876543210,8697531420,6789512340,7968524130],[],[1,10,100,1000]⟩]⟩,
  ⟨[4321098765,7968531420,5987604321,7659804321],[⟨0,[9876543210,4321098765,5987604321,432159876,432176598,5796803142,
     1043265987,1043287659,5987621043,5678901234],[7968531420,8956712340],[1,10,12,102,103,121,1022,1023,1030,1211,11,
     12113]⟩,⟨5,[9876543210,8956712340,9758624130,7659843210,6857931420],[7968531420],[1,11,110,1100,11000,10]⟩,⟨1,
     [9876543210,7968531420,6789512340,8697524130],[],[1,10,100,1000]⟩]⟩,
  ⟨[3142098765,5987604321,7659804321],[⟨0,[9876543210,3142098765,5987604321,4203159876,4203176598,6598710432,314265987,
     314287659,7659821043,5869720314],[8697531420,6975831420],[1,10,11,101,102,111,1011,1012,1111,10110,100,101101]⟩,
     ⟨5,[9876543210,6975831420,7895612340,5678912340,9685724130],[8697531420],[1,11,110,111,1100,10]⟩,⟨1,[9876543210,
     8697531420,6789512340,7968524130],[],[1,10,100,1000]⟩]⟩,
  ⟨[1234098765,7968531420,5987604321,7659804321],[⟨0,[9876543210,1234098765,5987604321,2340159876,2340176598,
     5796803142,7895601234,3401265987,3401287659,6857914203],[7968531420,8956712340],[1,10,12,102,103,121,1020,1022,
     1023,1212,11,10202]⟩,⟨5,[9876543210,8956712340,9758624130,7659843210,6857931420],[7968531420],[1,11,110,1100,
     11000,10]⟩,⟨1,[9876543210,7968531420,6789512340,8697524130],[],[1,10,100,1000]⟩]⟩,
  ⟨[4321098765,6789512340,5987604321,7659804321],[⟨0,[9876543210,4321098765,5987604321,432159876,432176598,5678901234,
     6598710432,123456789,1043265987,5987621043],[6789512340,8956712340],[1,10,12,102,103,121,122,1021,1022,1030,11,
     1213]⟩,⟨5,[9876543210,8956712340,7659843210,5678912340,5987643210],[6789512340],[1,11,110,1101,11010,10]⟩,⟨1,
     [9876543210,6789512340],[],[1,10]⟩]⟩,
  ⟨[1234098765,5987604321,7659804321],[⟨0,[9876543210,1234098765,5987604321,2340159876,2340176598,6598710432,
     7895601234,3401265987,3401287659,7659821043],[6789512340,8956712340],[1,10,11,101,102,111,1010,1011,1012,1111,100,
     10101]⟩,⟨5,[9876543210,8956712340,7659843210,5678912340,5987643210],[6789512340],[1,11,110,1101,11010,10]⟩,⟨1,
     [9876543210,6789512340],[],[1,10]⟩]⟩,
  ⟨[4321098765,5987604321,7659804321],[⟨0,[9876543210,4321098765,5987604321,432159876,432176598,6598710432,1043265987,
     1043287659,5987621043,6598732104],[7659843210],[1,10,11,101,102,111,1011,1012,1020,10120,101120]⟩,⟨5,[9876543210,
     7659843210,5987643210,8765943210,6598743210],[],[1,10,100,1000,10000]⟩]⟩,
  ⟨[4321098765,8697531420,5987604321],[⟨0,[9876543210,4321098765,5987604321,432159876,5869703142,314258697,5678901234,
     6975814203,123456789,1420369758],[8697531420],[1,10,12,102,121,1021,1211,1212,10211,10212,11]⟩,⟨1,[9876543210,
     8697531420,6789512340,7968524130],[],[1,10,100,1000]⟩]⟩,
  ⟨[4321098765,6789512340,5987604321],[⟨0,[9876543210,4321098765,5987604321,432159876,5678901234,6598710432,123456789,
     1043265987,9567840123,4012395678],[6789512340],[1,10,12,102,121,122,1021,1022,1221,10221,11]⟩,⟨1,[9876543210,
     6789512340],[],[1,10]⟩]⟩,
  ⟨[3142086975,5987604321],[⟨0,[9876543210,3142086975,5987604321,4203197586,314258697,6598710432,5678901234,1420369758,
     2031475869,7659821043],[6789512340],[1,10,11,101,110,111,1100,1101,1110,1111,100]⟩,⟨1,[9876543210,6789512340],[],
     [1,10]⟩]⟩,
  ⟨[4321098765,5987604321],[⟨0,[9876543210,4321098765,5987604321,432159876,6598710432,1043265987,7659821043,2104376598,
     8765932104,3210487659],[],[1,10,11,101,111,1011,1111,10111,11111,101111]⟩]⟩,
  ⟨[1234067895,5987604321],[⟨0,[9876543210,1234067895,5987604321,2340178956,123456789,6598710432,8765932104,3401289567,
     4012395678,7659821043],[],[1,10,11,101,110,111,1010,1011,1110,1111]⟩]⟩]

def base : Start := ⟨5987604321,⟨[5987604321],[⟨0,[9876543210,5987604321,6598710432,7659821043,8765932104],[],[1,10,
     100,1000,10000]⟩]⟩,[5987643210,8697531420,6789523401,4321098765,8765943210,7968524130,6857913024,4012395678,
     6857902413,1234056789]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem validBook : bookOK 10 reps := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem validBase : base.check 10 5 := by decide +kernel

def prev0 : List L := []

-- R has order 3600 and index 8 in its normalizer, with representatives 0 to 3.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node0 : Node :=
  ⟨⟨[5987604321,7958632041],[⟨0,[9876543210,5987604321,6598710432,6795813204,7659821043],[8679541320,7856924310],[1,10,
     100,101,1000,1001,1010]⟩,⟨5,[9876543210,7856924310,7659834120,5896732410,7958614230],[8679541320,9687514230],[1,
     11,110,111,1100,10,11101]⟩,⟨1,[9876543210,8679541320,9687514230,9768531240],[8967524310,8796532410],[1,10,11,111,
     110,10100]⟩,⟨6,[9876543210,8967524310,7869543210,6978524310],[8796532410,9876532410],[1,10,101,1010,11,100]⟩,⟨2,
     [9876543210,8796532410,7986524310],[7986543210],[1,10,100,1001]⟩,⟨7,[9876543210,7986543210,8796543210],[],[1,10,
     100]⟩]⟩,
   [8976543210,9786543210,9867543210,9875643210,9876534210,9876542310,9876543120,9876543201,4321098765,123456789],
   b [b [b [b [b [b [b [b [b [b [old],100],110,100],120,110,100],130,120,110,100],b [b [b [b [b [j 11122 2 [10,100,
     10]],100],110,100],120,110,100],b [102,b [12102,b [121102,b [1210102]],100],110,100],120,110,100],130,120,110,
     100],140,b [165112,140,b [b [b [b [b [j 11122 2 [10,100,10]],100],110,100],b [b [b [j 11122 2 [10,100,10]],100],
     b [b [10141443],b [14142]],100],110,100],140,b [102,140,b [11102,140,b [110102,140]],100],110,100],120,110,100],
     130,120,110,100],150,140,b [16152,150,140,b [17122,150,140,11032176549162,110,100],120,110,100],130,120,110,100],
     160,150,140,b [112,160,150,140,1381653,120,110,100],130,120,110,100],170,160,150,140,180,130,120,110,100],
   b [b [b [b [b [b [b [b [b [b [e],100],110,100],120,110,100],130,120,110,100],b [b [b [b [b [e],100],110,100],120,
     110,100],b [132,b [122,b [112,b [102]],100],110,100],120,110,100],130,120,110,100],140,b [142,140,
     b [b [b [b [b [e],100],110,100],b [122,b [112,b [102]],100],110,100],140,b [132,140,b [122,140,b [112,140]],100],
     110,100],120,110,100],130,120,110,100],150,140,b [152,150,140,b [142,150,140,1102191893,110,100],120,110,100],130,
     120,110,100],160,150,140,b [162,160,150,140,18172,120,110,100],130,120,110,100],170,160,150,140,180,130,120,110,
     100],
   ⟨[5987624301,2430198765],[1000000110011110,1000000011001111,111110111111,10101111010101,10000100110010,
     10000010011001,111111011111,10101011110101,1100000,10000101011010101],[9876543210,8976543210,9876534210,
     8976534210,4321098765,3421098765,4321089765,3421089765],[[2,3,0,1,5,4,7,6],[5,4,7,6,2,3,0,1]]⟩,
   [
 ⟨[4321098765,8976543210],mark 0,[0,0,0,0,0,0,0,0]⟩,
 ⟨[4321098765,8976534210],mark 1,[0,m 0 1 [11,10],m 0 1 [11,102],0,0,m 0 1 [11,101],m 0 1 [11,110],0]⟩,
 ⟨[3421098765],mark 2,[0,m 0 1 [101,10],m 0 1 [110,1011],0,m 0 1 [10,110],0,0,m 0 1 [1011,101]]⟩,
 ⟨[4321098765],mark 3,[0,m 0 1 [11,10],m 0 1 [11,1101],m 1 1 [11,10],0,m 0 1 [11,101],m 0 1 [11,110],m 1 1 [11,101]]⟩,
 ⟨[],reach 0 5 [0,1,2,3,4],[0,0,0,0,m 3 1 [10],m 2 1 [10],m 2 1 [1000],m 3 10 [10]]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify0 : checkNode 10 5 reps base prev0 node0 := by decide +kernel

def prev1 := extend prev0 node0

-- R has order 960 and index 4 in its normalizer, with representatives 4 to 8.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node1 : Node :=
  ⟨⟨[5987604321,7540618923],[⟨0,[9876543210,5987604321,7540618923,6598710432,8601729534,4613025798,675423189,
     1028396475,3046198257,2139457086],[9712835640,9287164350,9574213860],[1,10,11,100,110,111,1001,1111,10011,11110,
     1100,111101,1001001]⟩,⟨1,[9876543210,9712835640,9287164350,9574213860,9146758230,9671423580,9857641320,
     9186354270],[9768532410,9328576410],[1,10,11,12,100,110,112,121,102,111]⟩,⟨2,[9876543210,9768532410,9687524310,
     9283564710,9832547610,9724536810],[9436587210],[1,10,100,101,1001,10010,1011]⟩,⟨3,[9876543210,9436587210],[],[1,
     10]⟩]⟩,
   [9476583210,9786534210,9867542310,9875643120,5876943201,432187659,9821346570,8912705634,1678023495,532417689],
   b [b [b [b [b [b [b [b [b [b [old],b [j 100001 1 [12,122,10]]],b [b [112341163],b [j 100001 1 [10,122,10]]],
     b [b [10138681863],11321103]],b [b [1489741803,132410214],158071793,b [b [j 10002 4 [10,12,10]],158071793]],
     b [b [12131053,b [11094192]],12131453,1078011484],b [170161063,12131453,b [10138681373,b [j 10112 4 [100,10,
     10]]]]],1132112,1213152,1132112,11214122],b [b [b [b [b [j 1002 2 [11,12,10]],b [j 100011 2 [10,100,10]]],
     b [b [j 102 4 [10,11,10]],b [j 1001 5 [11,12,10]]],b [b [j 100121 2 [11,12,10]],b [102991113]]],
     b [b [b [j 102 4 [10,11,10]],b [11807016234]],129911014,b [b [1912874],b [102991113]]],b [10102,10102,
     b [b [102991113],b [102991113]]],b [b [b [10142],129910394],b [b [10142],129910394],b [101003,101003]]],b [102,
     b [1003,100,b [1443,100]],100,b [1003,b [1443,100],100]],102991113,100,b [102,102,102,100]],1121781183,1677112,
     100,17937182],110,b [132112,110,b [b [b [b [b [j 100002 2 [100,10,10]],b [101142]],b [b [j 10021 4 [11,101,10]],
     b [j 102212 2 [10,100,10]]],b [b [101142],b [10101443]]],b [1101102,100,b [b [101142],100]],100,b [b [111003,
     111003],b [11011003,100],100]],110,1100,100,b [102,110,1100,100]],1100,100,b [b [b [b [b [113861273],
     b [j 10221 2 [10,100,10]]],b [110102,b [110102]],b [1147714124,b [10101003]]],b [109941253,b [11011003,100],100],
     b [1101102,1101102,100],100],110,b [102,110,1100,100],1100,100]],143771283,1100,100,b [132112,110,10993112,
     14808122,1100,100]],120,110,b [13152,120,110,12100,120,100,b [11939112,120,110,12100,120,100]],12100,120,100,
     b [13152,120,110,136152,12100,120,100]],130,120,110,160,130,120,100,b [112,130,120,110,160,130,120,100]],140,130,
     120,110,150,130,120,100,140],
   b [b [b [b [b [b [b [b [b [b [e],b [e]],b [b [129810464],b [e]],137261763],b [b [1121213,b [e]],b [b [1341433],
     b [e]],172617264],11112,172617264],b [b [126162,b [b [14142],b [e]],1232712374],b [b [167801873,b [112412144]],
     b [b [14142],b [e]],1045941045946],11112,101267186805],12122,11112,134313434],b [10991593,b [106127172,
     b [16123162,100,b [102,100]],100,11914123475],12122,100,134313434],13132,12122,100,14142],110,b [112,110,
     b [149071993,110,1100,100,b [113589172,110,1100,100]],1100,100,13411434],13132,1100,100,14142],120,110,b [122,120,
     110,12100,120,100,b [112,120,110,12100,120,100]],12100,120,100,14142],130,120,110,160,130,120,100,b [132,130,120,
     110,160,130,120,100]],140,130,120,110,150,130,120,100,140],
   ⟨[5380674921,5298760431],[1001000110110,10111100001111,100001101001,10000100010011,1110010001,10101010101,
     100000101111011,11010101000,10001111010000100,111111100101],[9876543210,9476583210,9786534210,9386574210],[[2,3,0,
     1],[3,2,1,0]]⟩,
   [
 ⟨[9476583210,9786534210],mark 4,[0,0,0,0]⟩,
 ⟨[9476583210],mark 5,[0,0,m 0 1 [11,10],m 0 1 [11,110]]⟩,
 ⟨[9786534210],mark 6,[0,m 0 1 [10,11],0,m 0 1 [101,11]]⟩,
 ⟨[9386574210],mark 7,[0,m 0 1 [10,101],m 0 1 [110,10],0]⟩,
 ⟨[],mark 8,[0,m 1 1 [10],m 2 1 [10],m 3 1 [10]]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify1 : checkNode 10 5 reps base prev1 node1 := by decide +kernel

def prev2 := extend prev1 node1

-- R has order 360 and index 4 in its normalizer, with representatives 9 to 13.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node2 : Node :=
  ⟨⟨[5987604321,5604719823],[⟨0,[9876543210,5987604321,5604719823,6598710432,6710825934,7431025689,4756023198,
     8042136795,1074389256,6318294057],[7821936540,4926851370],[1,10,11,100,110,111,1001,1110,10011,11101,1100,
     111011]⟩,⟨1,[9876543210,7821936540,4926851370,2854761930,2937416850,3751894620,5893214760,5762341890,3412576980],
     [3985267410],[1,10,11,100,101,110,1000,1010,1011,1001]⟩,⟨2,[9876543210,3985267410,7392458610,8734629510],[],[1,10,
     100,1000]⟩]⟩,
   [8936457210,2568974310,4576893120,7396548201,5647832910,2910364785,4581379206,1536049872,3528740169,389521746],
   b [b [b [b [b [b [b [b [b [b [old],b [j 100001 1 [12,122,10]]],b [b [11781163],b [j 100001 1 [10,122,10]]],
     b [b [101131203],142152]],b [b [142152,112821623],126891793,b [b [j 1022 4 [10,12,10]],142152]],b [b [119261823,
     b [14425132]],121112,121112],b [121112,121112,b [142152,b [j 10022 4 [10,100,10]]]]],10113122,121112,142152,
     121112],b [b [b [b [b [j 1002 5 [12,11,10]],b [12321653]],b [b [j 102 5 [10,11,10]],b [j 102 5 [100,10,10]]],
     b [b [j 102 4 [100,10,10]],b [j 100001 2 [100,10,10]]]],b [b [b [j 100011 2 [10,100,10]],b [15121953]],
     b [b [j 100012 2 [10,100,10]],b [12321883]],b [b [12321883],b [12321883]]],b [b [123212814,b [149581833]],
     b [b [j 100001 2 [12,10,10]],b [12321653]],b [b [15121913],b [j 10222 2 [12,102,10]]]],b [b [123212814,
     b [105841353]],b [b [j 102 4 [100,10,10]],b [1512192]],b [b [123211264],123212814]]],b [102,12321883,b [1003,
     12321653,b [1443,123212814]],b [1003,12321653,b [1443,123212814]]],123210884,b [102,102,102,b [1003,1003,1003]],
     b [102,102,102,102]],1402152,17381213,10927182,b [b [b [b [b [j 1012 5 [10,122,10]],b [j 1012 4 [10,122,10]]],
     b [b [14269132],b [j 1012 4 [10,122,10]]],b [b [j 1012 2 [10,122,10]],17381213]],b [b [17381213,b [10628132]],
     b [b [1174310294],b [107891133]],b [b [j 102 5 [11,10,10]],17381213]],b [b [b [14391943],b [103251093]],103121523,
     103121523],b [103121523,103121523,b [17381213,b [j 1002 5 [10,100,10]]]]],b [102,b [1003,b [16471373,b [142]],
     b [16471373,b [142]]],b [1003,b [16471373,b [10291132]],164710374],b [1003,b [16471373,173810214],173811654]],
     103121523,17381213,17381213]],b [1810162,1021112,b [b [b [b [b [j 102 5 [11,111,10]],b [j 101 4 [100,10,10]]],
     b [10506132,b [1785172]],b [169132,b [11055172]]],b [b [b [10793132],b [12946132]],b [b [15181193],b [12405192]],
     b [b [j 1001 5 [11,101,10]],b [11098192]]],b [b [13770132,1261623],b [1261623,1261623],b [13771132,
     b [j 1002102 1 [11,122,10]]]],b [b [1039132,b [1094210174]],1013412004,b [1943132,b [18241353]]]],b [102,
     101341203,1261623,106621463],10134122,106621603,10134122],1043122,1211112,153841123],100,b [1236152,121112,100,
     100,1211112,100],100,128351213,100],140,140,100,1110,100,110,100],120,140,140,100,1110,100,110,100],130,120,140,
     140,100,150,100,110,100],
   b [b [b [b [b [b [b [b [b [b [e],b [e]],b [b [1111443],b [e]],116711674],b [b [1421213,b [e]],b [b [194413554],
     b [e]],b [b [e],1421213]],168216824,b [1211423,10102,b [1421213,b [e]]]],b [b [1125012944,b [b [11142],b [e]],
     b [b [104010404],164716474]],b [b [164716474,b [1483115805]],b [b [1089711284],b [e]],b [1045010584,164716474]],
     b [b [b [104541513],b [146510894]],1125012944,b [1031217384,1031217384]],b [1738103125,1125012944,b [11926132125,
     164716474]]],1211423,1421213,1421213],b [b [b [b [1021023,103132],b [10693152,103132],116711674],b [b [b [12122],
     103132],b [b [12122],103132],1791713],b [b [11595109385,103132],b [1081113175,103132],106151393],b [10938115955,
     10102,15381873]],b [b [1232102325,199314584,1178010624],b [1015610394,199314584,101651363],b [b [108341763,
     103132],1232102325,106151393],1170916724],b [149018564,b [1063112194,1613109275,1111113],b [198014294,154316944,
     106151393],147313264],b [1277112505,1277112505,1068919614,147313264],b [1027106865,191111534,15516105545,
     12651573]],14021213,164716474,1253911784,b [1108016824,16241783,b [14210214,b [1459192,10102,13611653],144910714,
     b [12679192,b [110941053,b [e]],10102]],b [14210214,1189144955,112971903,1447810624],b [14361573,1031217384,
     14361573,14361573]]],b [165011214,10211423,b [101131313,1231323,134716814,106211783,11311313],144112,1011112,
     155116474],100,b [12361213,1101112,100,100,1295112,100],100,12122,100],140,140,100,1110,100,110,100],120,140,140,
     100,1110,100,110,100],130,120,140,140,100,150,100,110,100],
   ⟨[365497821,6428975301],[1001010000010,10110000001001,10110010011,1011000000100,110110001101,1101000,10001010010,
     100001100100,10010010100,10001011110],[9876543210,8936457210,2568974310,5248796310],[[2,3,0,1],[3,2,1,0]]⟩,
   [
 ⟨[8936457210,2568974310],mark 9,[0,0,0,0]⟩,
 ⟨[8936457210],mark 10,[0,0,m 0 1 [11,10],m 0 1 [11,110]]⟩,
 ⟨[2568974310],mark 11,[0,m 0 1 [10,11],0,m 0 11 [101,11]]⟩,
 ⟨[5248796310],mark 12,[0,m 0 1 [10,101],m 0 11 [110,10],0]⟩,
 ⟨[],mark 13,[0,m 1 1 [10],m 2 1 [10],m 3 1 [10]]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify2 : checkNode 10 5 reps base prev2 node2 := by decide +kernel

def prev3 := extend prev2 node2

-- R has order 300 and index 8 in its normalizer, with no listed representative.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node3 : Node :=
  ⟨⟨[5987604321,8765924031],[⟨0,[9876543210,5987604321,6598710432,9876512403,5987623014],[5987631240,8765941320],[1,10,
     100,101,1010,1001,1101]⟩,⟨5,[9876543210,5987631240,8765941320,6598714230,7659842130],[9876512340,9876514230],[1,
     10,11,100,111,101,100000]⟩,⟨1,[9876543210,9876512340,9876514230,9876541320],[9876532410],[1,10,11,110,101]⟩,⟨2,
     [9876543210,9876532410,9876524310],[],[1,10,100]⟩]⟩,
   [8697543210,7895643210,9876534210,9876542310,9876543120,9876543201,7968543210,6857901234,5796832014,9876503142],
   b [b [b [b [b [b [b [b [b [b [old],b [up 0 6897524310 [10021021,122112]]],b [10191063,b [1699122]],128231653],160,
     100,100],110,160,100,100],b [b [b [b [b [j 11122 1 [100,1101,10]],b [j 11122 1 [100,1101,10]]],
     b [b [j 11122 1 [100,1101,10]],b [1037810864]],b [143561213,104351213]],160,100,100],b [102,b [16102,b [101003,
     b [142]],b [16102,1035411814]],136781863,b [100102,100102,100102]],160,100,100],110,160,100,100],120,b [143112,
     120,b [b [b [b [b [j 11122 1 [100,111,10]],b [j 11122 1 [100,111,10]]],b [b [179971883],b [j 11122 1 [100,111,
     10]]],b [b [179971883],b [j 11122 1 [100,111,10]]]],b [b [b [j 11122 1 [100,111,10]],b [j 11122 1 [100,111,10]]],
     b [b [1145410884],b [12142]],b [b [j 11122 1 [100,111,10]],b [12142]]],b [b [121003,b [j 11122 1 [100,111,10]]],
     b [b [1145410884],b [12142]],b [1799712814,b [12142]]],b [179971653,b [b [121443],b [12142]],b [1799712814,
     b [12142]]]],120,b [102,120,b [1003,120,b [1443,120]],b [1003,120,b [1443,120]]],b [102,120,102,114541883],
     1145410884],160,100,100],110,160,100,100],130,120,b [14152,130,120,b [15122,130,120,b [b [b [184132,b [11684132,
     b [11684132]],b [184132,b [1846132]]],120,b [b [1701172,b [15610122]],120,b [b [15610122],120]],b [1937612004,120,
     b [b [15610122],120]]],130,120,b [102,130,120,b [1003,130,120]],15610122],b [b [b [184132,b [10846132,
     b [10846132]],b [184132,b [18004132]]],120,b [b [17172,b [123142]],120,b [b [123142],120]],b [b [117172,131003],
     120,b [b [123142],120]]],130,120,b [102,130,120,b [1003,130,120]],b [102,130,120,102]],11561122],160,100,100],110,
     160,100,100],140,130,120,b [112,140,130,120,b [152,140,130,120,b [11112,140,130,120,b [b [15132,130,120,b [110112,
     130,120]],140,130,120,b [102,140,130,120]],b [b [15132,130,120,b [1015132,130,120]],140,130,120,b [102,140,130,
     120]]],b [11112,140,130,120,101152,b [b [15132,130,120,b [116112,130,120]],140,130,120,b [102,140,130,120]]],
     b [11112,140,130,120,1809152,110112]],160,100,100],110,160,100,100],150,140,130,120,b [122,150,140,130,120,b [112,
     150,140,130,120,b [152,150,140,130,120,b [16112,150,140,130,120,b [132,150,140,130,120]],b [16112,150,140,130,120,
     b [132,150,140,130,120]]],b [152,150,140,130,120,1011213,b [10112,150,140,130,120,170162]],181653],160,100,100],
     110,160,100,100],
   b [b [b [b [b [b [b [b [b [b [e],b [e]],b [1011103,b [170172]],16701763],160,100,100],110,160,100,100],
     b [b [b [b [b [e],b [e]],b [b [e],b [161003]],b [16162,10162]],160,100,100],b [112,b [102,b [162,b [1003]],b [162,
     101163]],10112,b [102,102,102]],160,100,100],110,160,100,100],120,b [122,120,b [b [b [b [b [e],b [e]],
     b [b [1121123],11122],11122],b [102,b [162,b [1003]],b [162,b [1003]]],b [102,102,11122],11122],120,b [112,120,
     b [102,120,b [162,120]],b [102,120,102]],b [112,120,112,11122],11122],160,100,100],110,160,100,100],130,120,
     b [132,130,120,b [122,130,120,b [b [b [b [b [e],156101993],b [12162,b [13112]],156101993],120,b [102,120,b [162,
     120]],156101993],130,120,b [112,130,120,b [102,130,120]],156101993],10122,11132],160,100,100],110,160,100,100],
     140,130,120,b [142,140,130,120,b [132,140,130,120,b [122,140,130,120,b [b [b [b [b [e],b [132102]],120,b [13162,
     120]],130,120,b [102,130,120]],140,130,120,b [112,140,130,120]],161233],10132,11142],160,100,100],110,160,100,
     100],150,140,130,120,b [152,150,140,130,120,b [142,150,140,130,120,b [132,150,140,130,120,b [122,150,140,130,120,
     b [b [b [b [b [e],120],130,120],140,130,120],150,140,130,120]],161343],10142,11152],160,100,100],110,160,100,100],
   ⟨[5987624301,8697504321],[111111,10111001110,1100110100,1010011010,1011010010,10000111101111,10100011101101,
     10110001,10101010000,10100000000111],[9876543210,8697543210,7968543210,6789543210,9876534210,8697534210,
     7968534210,6789534210],[[4,5,6,7,0,1,2,3],[1,3,0,2,5,7,4,6]]⟩,
   [
 ⟨[],reach 0 5 [0,1,2,3,4],[0,0,0,0,0,0,0,0]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify3 : checkNode 10 5 reps base prev3 node3 := by decide +kernel

def prev4 := extend prev3 node3

-- R has order 80 and index 8 in its normalizer, with representatives 14 to 21.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node4 : Node :=
  ⟨⟨[5987604321,3987406521],[⟨0,[9876543210,5987604321,6598710432,7659821043,7439821065,8765932104,8743952106,
     9804563217,5910674328,6521780439],[9874365210,9174563280,2176543980],[1,10,100,1000,1001,10000,10001,100010,
     1000100,10001000,100001,100110,101000]⟩,⟨1,[9876543210,9174563280],[9874365210,2874563910],[1,11,10,112]⟩,⟨2,
     [9876543210,2874563910],[9874365210],[1,11,10]⟩,⟨3,[9876543210,9874365210],[],[1,10]⟩]⟩,
   [9874563210,9876345210,2876543910,6975831420,6789523401,8579624130,2104365987,268315794,5217604398,2058614973],
   b [b [b [b [b [b [b [b [b [b [old],b [j 100001 1 [12,100,10]]],b [b [13341163],b [j 100001 1 [10,1202,10]]],
     b [b [15431883],151413]],b [b [151413,14341843],15451793,b [b [j 10020112 2 [11,101,10]],14341083]],b [b [151103,
     b [1070172]],1067012604,14341083],b [131453,134510374,b [131053,b [j 10120212 2 [100,10,10]]]]],13152,1451123,
     15112,15112],b [b [b [b [b [j 100121 2 [10,100,10]],b [j 102 4 [11,10,10]]],b [b [j 102 4 [11,10,10]],
     b [j 1012 4 [10,1101,10]]],b [b [j 1012 4 [10,11011,10]],b [j 100001 2 [12,111,10]]]],b [b [b [j 102 4 [11,111,
     10]],b [j 10002 4 [10,11001,10]]],b [b [j 1012 4 [10,11011,10]],b [10142]],b [b [j 10012 5 [10,100,10]],
     b [10142]]],b [b [101003,b [17781173]],b [b [j 100001 2 [100,10,10]],b [10142]],b [b [101443],b [10142]]],
     b [b [101003,101003],b [b [101443],b [10142]],b [b [101443],b [10142]]]],100,b [102,100,b [1003,100,b [1443,100]],
     b [1003,100,b [1443,100]]],b [102,100,102,b [1003,100,1003]],b [102,100,102,102]],100,13451373,1541213,1541213],
     b [b [b [b [b [10547132,b [j 102 4 [100,10,10]]],b [b [107031343],b [j 10001 2 [11,1212,10]]],b [b [15431883],
     b [j 101 2 [12,122,10]]]],b [b [b [14541483],b [13611984]],b [b [14541483],b [up 1 7694185320 [120120,1000200]]],
     b [1346132,b [14541483]]],b [b [b [j 10001 2 [11,1212,10]],11739132],b [b [j 101 2 [100,1212,10]],143411974],
     b [154312814,b [14541843]]],b [15431653,b [b [117371293],143413964],b [154312814,12391132]]],154310884,14541803,
     b [102,102,102,14541483],14541803],110,105112,b [b [b [b [b [j 101021 2 [10,100,10]],b [j 102 4 [100,10,10]]],
     b [b [107192],b [j 102 4 [11,10,10]]],b [b [1019192],b [j 1021 4 [10,100,10]]]],b [b [b [10191173],b [1237192]],
     b [b [j 101 4 [100,10,10]],b [11142]],b [b [j 1001 5 [11,10,10]],b [11142]]],b [b [111003,b [151941353]],
     b [b [j 1022 5 [10,12,10]],1739132],b [b [11570192],b [11142]]],b [b [111003,111003],b [b [111443],b [11142]],
     b [b [17391133],b [11142]]]],110,b [102,110,b [1003,110,b [1443,110]],b [1003,110,b [1443,110]]],b [102,110,102,
     b [1003,110,1003]],b [102,110,102,102]],b [b [b [b [b [134361303],b [156192]],b [b [j 102 4 [100,10,10]],
     b [1937192]],b [b [157010784],b [105831323]]],b [b [b [j 1001202 2 [11,101,10]],b [j 1022 5 [10,12,10]]],
     b [b [10581133],b [10583132]],b [b [134361173],b [11142]]],b [b [111003,b [134361953]],b [b [10703192],b [11142]],
     b [b [111443],1058132]],b [b [111003,111003],b [b [105831133],b [11142]],b [b [111443],b [11142]]]],110,b [102,
     110,b [1003,110,b [1443,110]],b [1003,110,b [10283132,110]]],b [102,110,102,b [1003,110,1003]],b [102,110,102,
     102]],113881183],110,100,b [12581563,15112,110,100,b [b [b [b [b [j 101012 2 [100,10,10]],b [j 10012 4 [10,12,
     10]]],b [b [j 101 5 [100,10,10]],b [j 101121 2 [100,10,10]]],b [b [1011443],b [j 1012 4 [11,10,10]]]],b [11102,
     100,b [b [149710784],100]],100,b [b [b [111443],b [11142]],b [111003,100],100]],b [102,110,b [10102,110,b [1443,
     110]],b [1003,110,b [101003,110]]],110,100,b [102,102,110,100]],b [b [b [b [b [j 10222 2 [10,100,10]],
     b [10194192]],b [b [j 1021 4 [11,102,10]],b [j 1001022 2 [10,11,10]]],b [b [1011443],b [15431883]]],b [11102,100,
     b [b [j 1011 4 [10,11,10]],100]],100,b [b [b [107391433],1158712814],b [111003,100],100]],1154310884,110,100,
     b [102,102,110,100]]],b [1321113,15112,110,100,b [b [b [b [b [14971233],b [114971303]],b [b [j 10002 4 [11,100,
     10]],157011744],b [b [11570192],b [j 1021 4 [12,11,10]]]],b [11102,100,b [b [14971573],100]],100,b [b [12610564,
     b [11142]],b [111003,100],100]],b [102,110,b [10102,110,b [1443,110]],b [1003,110,b [101003,110]]],110,100,b [102,
     102,110,100]],115431653],b [115431653,15112,110,100,11938182,1751183]],b [1341213,b [10917162,114122,103112,
     1825182,132112,120],113152,100,105841373,b [10917162,13112,114122,100,b [b [b [b [b [j 1022 5 [11,111,10]],
     127132],b [12731353,b [170210174]],b [12731353,184810824]],b [1273132,100,b [121003,100]],100,b [12102,12102,
     100]],103381123,b [102,102,100,120],100,120],120],120],14541653,110,100,b [15152,13152,133152,110,100,b [14122,
     14122,14122,110,100,120],120],b [15152,13152,133152,110,100,b [1325112,1325112,1325112,110,100,120],120],120],150,
     130,130,110,100,b [112,150,130,130,110,100,150,120],150,120],140,150,130,130,110,100,160,140,120],
   b [b [b [b [b [b [b [b [b [b [e],b [e]],b [b [106813274],b [e]],b [b [154315434],15132]],b [b [15132,b [e]],
     b [b [14142],b [e]],b [b [e],15132]],b [b [b [14142],b [1937162]],1451343,1272104725],b [1272104725,1451343,
     b [1047212724,b [e]]]],b [b [1451343,b [b [1331333],b [e]],b [b [154315434],15132]],b [b [15132,b [1331333]],
     b [b [1331333],b [e]],b [b [e],15132]],b [b [b [1331333],b [143414544]],1451343,b [1341453,1341453]],b [1451343,
     1451343,b [15132,154513434]]],10670133435,14142,14142],b [b [10102,b [b [b [e],b [e]],b [b [e],b [e]],
     b [b [101701163],b [e]]],b [b [b [e],b [102831163]],b [b [e],b [10741483]],b [b [1158172],b [e]]],b [b [b [e],
     b [118511854]],b [b [124810704],b [104310544]],b [b [10694106945],b [11461163]]]],100,b [102,100,b [b [15410434,
     b [10741483]],100,b [15410434,100]],b [1282102565,100,b [1129110264,100]]],b [102,100,b [1025617024,100,
     b [128416984,100]],b [b [b [e],b [11881273]],100,b [b [10547172],100]]],b [102,100,b [1345103455,100,b [12711754,
     100]],b [b [15410434,15410434],100,b [15410434,100]]]],100,134513454,1541433,1541433],b [b [11112,b [b [b [b [e],
     b [e]],b [b [172513834],b [105841473]],11721493],b [b [b [14361463],b [e]],b [b [e],107051463],11721493],
     b [13951843,b [b [1981983],b [143610704]],11721493],b [b [123461263,b [1913182]],b [13461463,b [123291833]],
     b [1068411254,b [e]]]],b [154315434,1051233,b [13951843,b [b [1743410384],b [132613914]],11721493],b [b [10841853,
     b [e]],1126911934,109741723]],b [154315434,1051233,b [13481933,10812844,11721493],154315434],b [154315434,1051233,
     b [13481933,b [11971753,b [11737162]],143414344],154315434]],110,105132,b [112,110,b [102,110,b [18331293,110,
     b [132311254,110]],b [18331293,110,b [123311254,110]]],b [102,110,102,b [18331293,110,12561723]],b [102,110,102,
     b [18331293,110,b [10841953,110]]]],b [112,110,b [102,110,102,b [18331293,110,b [13231253,110]]],b [102,110,102,
     b [18331293,110,1126911934]],b [102,110,102,102]],1138815454],110,100,b [1154315434,15132,110,100,b [112,112,110,
     100,b [102,102,110,100]],b [112,112,110,100,1154315874]],b [1321333,15132,110,100,b [112,112,110,100,132561983],
     1154315434],b [1154315434,15132,110,100,1325612984,17512594]],b [1341433,b [151333,114142,103132,1451543,132132,
     120],113152,100,143212684,b [1511333,13132,114142,100,b [112,112,112,100,120],120],120],145415434,110,100,
     b [15152,13152,133152,110,100,b [14142,14142,14142,110,100,120],120],b [15152,13152,133152,110,100,b [1325132,
     1325132,1325132,110,100,120],120],120],150,130,130,110,100,b [132,150,130,130,110,100,150,120],150,120],140,150,
     130,130,110,100,160,140,120],
   ⟨[5980674321,6973851420],[1010011010,1001001101,1000111100,10100110101,101001000,100100110,100000,1001000110,
     1100111,11000],[9876543210,9874563210,6975831420,6973851420,8579624130,8572694130,5678912340,5671982340],[[1,0,3,
     2,5,4,7,6],[3,2,7,6,1,0,5,4]]⟩,
   [
 ⟨[9874563210,6975831420],mark 14,[0,0,0,0,0,0,0,0]⟩,
 ⟨[9874563210,5678912340],mark 15,[0,0,m 0 1 [11,10],m 0 1 [11,110],m 0 1 [11,102],m 0 1 [11,1102],0,0]⟩,
 ⟨[6975831420],mark 16,[0,m 0 1 [10,11],0,m 0 1 [10111,11],0,m 0 1 [101,11],0,m 0 1 [1011,11]]⟩,
 ⟨[6973851420],mark 17,[0,m 0 1 [10,101],m 0 1 [11000,10],0,m 0 1 [110,1000],0,0,m 0 12 [103113,11101]]⟩,
 ⟨[9874563210],mark 18,[0,0,m 0 1 [11,10],m 0 1 [11,110],m 0 1 [11,1000],m 0 11 [11,10010],m 1 1 [11,10],m 1 1 [11,
     110]]⟩,
 ⟨[5678912340],mark 19,[0,m 1 1 [10,11],m 2 1 [10],m 3 1 [10],m 2 1 [101],m 3 1 [101],0,m 1 1 [101,11]]⟩,
 ⟨[5671982340],mark 20,[0,m 1 1 [10,101],m 0 1 [1100,10],m 0 12 [100212,10010],m 0 1 [1100,1000],m 0 11 [100312,101],
     m 1 1 [110,10],0]⟩,
 ⟨[],mark 21,[0,m 4 1 [10],m 2 1 [10],m 3 1 [10],m 2 1 [1000],m 3 1 [102001],m 5 1 [10],m 6 1 [10]]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify4 : checkNode 10 5 reps base prev4 node4 := by decide +kernel

def prev5 := extend prev4 node4

-- R has order 60 and index 2 in its normalizer, with representatives 22 to 23.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node5 : Node :=
  ⟨⟨[5987604321,1389460752],[⟨0,[9876543210,5987604321,1389460752,4138926075,2495071863,5031692847,249537186,
     6503179284,6142753908,2761408539],[7614285390,8941375260],[1,10,11,101,110,111,1010,1011,1110,10101,1101,10001]⟩,
     ⟨1,[9876543210,7614285390,8941375260,1498362570,4167293580,6789512340],[],[1,10,11,100,101,110]⟩]⟩,
   [7894263510,6789512340,7895623401,2038745196,6594170823,6130574829,6720518439,3872019645,9413852607,2056743918],
   b [b [b [b [b [b [b [b [b [b [old],b [j 100001 1 [100,12,10]]],b [b [1121163],b [j 100001 1 [10,12012,10]]],
     b [b [121203],b [j 10021 2 [10,12,10]]]],b [b [b [111113],b [j 10012 2 [10,100,10]]],10421793,b [b [j 10002 5 [10,
     12,10]],10421793]],b [b [12112654,b [1032132]],b [b [111113],112110564],11211853],b [11211464,1531653,b [1210024,
     b [j 10112 5 [100,10,10]]]]],12122,10410864,111113,12122],b [b [b [b [b [j 1012 4 [10,100,10]],b [j 100011 2 [10,
     100,10]]],b [b [j 102 4 [10,122,10]],b [j 10002 2 [10,100,10]]],b [b [j 1012 4 [10,100,10]],b [j 100001 2 [12,122,
     10]]]],b [b [b [j 10102 2 [11,1010,10]],b [j 10002 2 [10,12,10]]],b [b [j 1002 5 [10,100,10]],b [j 10121 2 [10,
     100,10]]],b [b [j 102 4 [10,122,10]],b [j 102 4 [10,122,10]]]],b [b [b [j 10112 2 [10,12,10]],b [j 10112 2 [10,
     100,10]]],b [b [j 102 4 [10,122,10]],b [j 102 2 [10,122,10]]],b [b [j 102 4 [10,122,10]],b [j 102 4 [10,122,
     10]]]],b [b [b [j 102 4 [10,122,10]],b [j 10102 2 [10,12,10]]],b [b [j 10221 4 [10,12,10]],b [j 1012 2 [10,100,
     10]]],b [b [j 10102 4 [10,12,10]],b [j 102 5 [10,122,10]]]]],b [102,b [1003,b [1443,b [142]],b [1443,b [142]]],
     b [1003,b [1443,b [142]],b [1443,b [142]]],b [1003,b [1443,b [142]],b [1443,b [142]]]],b [102,102,b [1003,1003,
     b [1443,1443]],b [1003,1003,b [1443,1443]]],b [102,102,102,b [1003,1003,1003]],b [102,102,102,102]],
     b [b [b [b [b [1151193],b [j 10002 2 [12,10,10]]],b [b [j 1022 5 [12,11,10]],b [1021203]],b [b [1021203],
     b [1021203]]],b [b [b [j 10121 2 [10,100,10]],b [10212004]],b [b [j 10102 2 [10,100,10]],b [11501173]],
     b [b [1151743],b [j 10012 2 [11,10,10]]]],b [b [b [1150192],b [1151293]],b [10210024,b [j 102 4 [11,111,10]]],
     b [b [j 1022 4 [11,10100,10]],b [1021023]]],b [b [b [j 10211 2 [10,100,10]],b [10212004]],b [10210024,
     b [1021023]],b [10210024,b [1021023]]]],102122,b [102,102,b [1003,1003,b [1443,1443]],b [1003,1003,b [1443,
     1443]]],b [102,102,102,b [1003,1003,1003]],b [102,102,102,102]],1041373,1041373,b [b [b [b [b [j 102 4 [100,10,
     10]],b [j 10021 2 [10,12,10]]],b [b [j 1022 4 [11,12,10]],b [j 10211 2 [12,1021,10]]],b [b [j 102212 2 [10,112,
     10]],b [j 100001 2 [100,10,10]]]],b [b [b [10410864],b [j 100212 2 [10,100,10]]],b [b [10410864],
     b [j 100212 2 [10,100,10]]],b [b [j 101102 2 [11,111,10]],b [j 10002 2 [12,100,10]]]],b [b [b [10410864],
     b [1501093]],b [b [10410864],b [j 100212 2 [10,100,10]]],b [b [j 102 4 [100,10,10]],b [j 10002 2 [10,12,10]]]],
     b [b [b [10410864],b [10410864]],b [b [10410864],b [j 100011 2 [10,112,10]]],b [b [10410864],b [j 101022 4 [10,
     100,10]]]]],b [102,b [1003,b [1041373,b [142]],b [1041373,b [142]]],b [1003,b [1041373,b [142]],10410374],b [1003,
     b [1041373,b [142]],b [1041373,b [142]]]],b [102,102,b [1003,1003,10410374],1041863],10410864,10410864]],
     b [b [b [b [b [1501893,b [j 10022102 2 [10,100,10]]],b [b [j 102 4 [11,101,10]],b [j 10001 2 [11,12,12]]],
     b [b [j 10001 2 [11,12,10]],b [j 101 2 [100,12,10]]]],b [b [b [107816234],b [10311364]],b [b [j 1012 2 [10,100,
     10]],b [1531883]],b [189132,b [11501743]]],b [b [15312814,1032132],b [b [1891133],b [101512074]],b [b [10310234],
     b [j 101 2 [100,12,10]]]],b [b [15312814,b [1471473]],1531653,b [b [107810174],11501893]]],b [102,1531883,b [1003,
     1531653,b [1443,15312814]],b [1003,1531653,b [1443,15312814]]],15310884,b [102,102,102,b [1003,1003,1003]],
     15310884],b [b [b [b [b [1471173],b [j 101 4 [12,121,10]]],b [b [j 1002 2 [10,100,10]],b [1131343]],
     b [b [j 1011 5 [10,11,10]],b [j 1002 4 [10,100,10]]]],b [b [b [j 101 4 [100,10,10]],b [j 100212 2 [12,10,10]]],
     b [b [j 1011 5 [10,11,10]],b [j 10012 5 [10,100,10]]],b [b [147192],b [1131233]]],b [b [b [j 1001 5 [11,10,10]],
     b [1015192]],b [1521893,b [j 1002 4 [10,100,10]]],b [b [j 10121 2 [10,100,10]],b [j 1002 2 [10,12,10]]]],
     b [b [b [1521193],b [j 101 4 [12,112,10]]],b [b [j 101 4 [12,112,10]],b [j 102 4 [100,10,10]]],b [b [j 101 4 [12,
     112,10]],b [10151173]]]],b [102,b [1003,b [1443,10151893],b [1443,b [142]]],b [1003,b [1443,b [142]],b [1443,
     b [142]]],b [1003,b [1443,b [142]],b [1443,b [142]]]],b [102,102,b [1003,1003,b [1443,1443]],b [1003,1003,b [1443,
     1443]]],b [102,102,102,b [1003,1003,1003]],b [102,102,102,102]],b [b [b [b [b [j 1012 4 [10,100,10]],
     b [j 101 4 [100,10,10]]],b [b [10341343],b [j 10121 2 [10,100,10]]],b [b [j 101 4 [100,10,10]],b [1031173]]],
     b [b [b [j 1011 5 [10,11,10]],b [10301193]],b [b [j 101 4 [100,10,10]],b [11501173]],b [b [j 1001 5 [11,101,10]],
     b [j 101 4 [12,102,10]]]],b [b [b [1150192],b [j 102 4 [11,12,10]]],b [b [j 10001 4 [10,121,10]],b [j 101 4 [12,
     102,10]]],b [10301893,b [j 1002 4 [10,11,10]]]],b [b [b [j 100002 2 [10,11,10]],b [j 1012 5 [11,10,10]]],
     b [b [103192],b [10341233]],b [b [j 1002 5 [10,11,10]],b [j 1002 4 [11,111,10]]]]],b [102,b [1003,b [1443,
     b [142]],b [1443,b [142]]],b [1003,b [1443,b [142]],b [1443,b [142]]],b [1003,b [1443,b [142]],b [1443,
     11501893]]],b [102,102,b [1003,1003,b [1443,1443]],b [1003,1003,b [1443,1443]]],b [102,102,102,b [1003,1003,
     1003]],b [102,102,102,102]],b [b [b [b [b [1571233],b [1501953]],b [b [1254192],b [140132]],b [b [147192],
     b [j 10011 5 [10,12,10]]]],b [b [b [1471173],b [12541173]],b [b [1501303],b [j 10112 2 [12,10,10]]],
     b [b [1571573],b [1401323]]],b [b [b [j 102 4 [11,100,10]],b [15711744]],b [b [1401353],b [1471303]],b [10301893,
     b [1501173]]],b [b [b [1401133],b [150192]],b [b [j 1012 4 [10,121,10]],b [1032192]],b [b [1471953],
     b [1571343]]]],b [102,b [1003,b [1443,b [142]],b [1443,b [142]]],b [1003,b [1443,1032132],b [1443,b [142]]],
     b [1003,b [1443,b [142]],b [1443,b [142]]]],b [102,102,b [1003,1003,b [1443,1443]],b [1003,1003,b [1443,1443]]],
     b [102,102,102,b [1003,1003,1003]],b [102,102,102,102]],b [b [b [b [b [j 1012 4 [10,12,10]],b [j 10221 2 [12,1020,
     10]]],b [b [j 10121 4 [10,100,10]],b [1078192]],b [b [j 101 4 [100,10,10]],b [j 1022 4 [11,111,10]]]],
     b [b [b [11501093],b [j 10011 5 [10,100,10]]],b [b [j 10112 2 [10,12,10]],b [j 10112 2 [10,12,10]]],
     b [b [j 1001 5 [11,10,10]],b [189192]]],b [b [b [j 1001 5 [11,10,10]],b [j 101 4 [12,11,10]]],b [b [1891173],
     b [11501833]],b [b [j 1022 4 [12,101,10]],b [j 101 4 [12,11,10]]]],b [b [b [10781173],b [10151833]],
     b [b [j 101 4 [100,10,10]],b [j 102 4 [100,10,10]]],b [b [115014304],b [j 10012 2 [10,100,10]]]]],b [102,b [1003,
     b [1443,b [142]],b [1443,b [142]]],b [1003,b [1443,b [142]],b [1443,189132]],b [1003,b [1443,b [142]],b [1443,
     b [142]]]],b [102,102,b [1003,1003,b [1443,1443]],b [1003,1003,b [1443,1078132]]],b [102,102,102,b [1003,1003,
     1003]],b [102,102,102,102]],b [b [b [b [b [1541173],b [1031173]],b [b [1511573],b [12401323]],b [b [10321303],
     b [j 1002 4 [10,12,10]]]],b [b [b [10321953],b [1511233]],b [b [103192],b [j 10112 2 [10,12,10]]],b [b [154192],
     b [1240132]]],b [b [b [j 1002202 1 [10,121,10]],b [150192]],b [b [12401133],b [1032192]],b [b [1511343],
     b [1031953]]],b [b [b [12401353],b [1031303]],b [b [j 101 4 [12,122,10]],b [15111744]],b [b [10321173],1521893]]],
     b [102,b [1003,b [1443,1501893],b [1443,b [142]]],b [1003,b [1443,b [142]],b [1443,b [142]]],b [1003,b [1443,
     b [1032132]],b [1443,b [142]]]],b [102,102,b [1003,1003,b [1443,1443]],b [1003,1003,b [1443,1443]]],b [102,102,
     102,b [1003,1003,1003]],b [102,102,102,102]]],b [1531653,1101113,102122,10931113,b [b [b [b [b [j 10111 4 [11,12,
     10]],b [j 10121 2 [10,100,10]]],b [b [j 10121 2 [10,100,10]],b [j 102 4 [100,10,10]]],b [b [j 10222 2 [10,12,10]],
     b [j 100001 2 [100,10,10]]]],b [b [b [1441113],b [j 10002 2 [12,121,10]]],b [b [1441113],b [j 102022 2 [10,100,
     10]]],b [b [j 10121 2 [10,100,10]],b [j 1021 5 [12,11,10]]]],b [b [b [1441113],b [j 10002 2 [12,10,10]]],
     b [b [1441113],b [j 10221 2 [11,100,10]]],b [b [j 10212 2 [10,12,10]],b [j 10012 2 [10,100,10]]]],
     b [b [b [1441113],b [1441113]],b [b [1441113],b [j 10111 4 [10,100,10]]],b [b [1441113],b [j 101 5 [12,11,10]]]]],
     b [102,b [1003,b [1443,b [142]],b [1443,b [142]]],b [1003,b [1443,b [142]],14411014],b [1003,b [1443,b [142]],
     b [1443,b [142]]]],b [102,102,b [1003,1003,14411014],1441683],1441113,1441113],b [b [b [b [b [11091173],
     b [j 102 4 [100,10,10]]],b [b [1511573],b [12401323]],b [b [j 1002 5 [10,12,10]],b [j 10102 4 [11,100,10]]]],
     b [b [b [j 101 4 [12,10,10]],b [1511233]],b [b [j 10112 2 [10,12,10]],b [11910954]],b [b [1109192],1240132]],
     b [b [b [j 10002 2 [10,12,10]],b [123172]],b [b [12401133],b [17911834]],b [b [1511343],b [j 101 5 [12,10,10]]]],
     b [b [b [12401353],b [j 101 5 [12,122,10]]],b [b [11910704],15111744],b [b [1791963],1521893]]],b [102,b [1003,
     b [1443,b [142]],b [1443,b [142]]],b [1003,b [1443,b [142]],b [1443,b [142]]],b [1003,b [1443,b [142]],b [1443,
     b [142]]]],b [102,102,b [1003,1003,b [1443,1443]],b [1003,1003,b [1443,1443]]],b [102,102,102,b [1003,1003,1003]],
     b [102,102,102,102]]],b [1531653,12122,b [b [b [b [b [10511233],b [1781303]],b [b [1561343],1143132],
     b [b [11091173],b [1231173]]],b [b [123172,b [1791193]],b [b [1781173],b [1151173]],b [b [10511573],b [1791293]]],
     b [b [1391373,105111744],b [1791893,b [1231713]],b [1791893,b [178192]]],b [b [1391373,b [1391583]],b [b [123192],
     b [1561233]],b [b [1109192],1391373]]],b [102,1391863,b [1003,13910374,b [1443,1391373]],b [1003,13910374,b [1443,
     1391373]]],13910864,b [102,102,102,b [1003,1003,1003]],b [102,102,102,102]],1391373,b [b [b [b [b [1150192],
     b [j 102 4 [11,10,10]]],b [b [j 10002 4 [10,12,10]],b [13910374]],b [103411744,b [j 100001 2 [10,11,10]]]],
     b [b [1391373,b [j 1001 4 [11,111,10]]],b [b [j 101 7 [100,10,10]],b [13910374]],b [15611744,b [j 101 5 [100,10,
     10]]]],b [b [b [j 1021 4 [11,12,10]],b [11501173]],b [b [j 1011 4 [10,11,10]],b [1151173]],b [b [1391863],
     b [1391863]]],b [b [b [1391583],1391373],b [b [1391583],1391373],b [b [10341233],b [1561233]]]],b [102,b [1003,
     13910374,b [1443,1391373]],1391863,b [1003,b [1443,1391373],13910374]],b [102,102,1391863,b [1003,1003,13910374]],
     13910864,b [102,102,102,102]],b [b [b [b [b [10301193],b [j 100001 2 [12,11,10]]],b [b [j 10002 2 [10,100,10]],
     b [13910374]],b [b [1031273],b [j 100001 2 [100,10,10]]]],b [b [1391373,b [j 10012 4 [100,10,10]]],
     b [b [j 100201 2 [100,10,10]],b [13910374]],b [b [1231273],b [j 102 4 [11,100,10]]]],b [b [b [j 102 4 [11,101,
     10]],123172],b [b [j 1022 4 [10,12,10]],103172],b [b [1391863],b [1391863]]],b [b [b [1391583],1391373],
     b [b [1391583],1391373],b [1791893,10301893]]],b [102,b [1003,13910374,b [1443,1391373]],1391863,b [1003,b [1443,
     1391373],13910374]],b [102,102,1391863,b [1003,1003,13910374]],13910864,b [102,102,102,102]]],b [1531653,1121163,
     b [b [b [b [b [10511233],b [1521193]],b [b [1254192],1143132],b [b [j 102 4 [100,10,10]],b [1531883]]],
     b [b [b [j 1021 4 [11,10,10]],b [12541173]],b [b [1521743],b [1461173]],b [b [10511573],b [11431323]]],
     b [b [b [146192],105111744],b [15312814,b [12541473]],b [1791893,1521893]],b [1531653,b [15312814,147172],
     b [b [up 2 3196725840 [1200112,1201101]],b [10511343]]]],15310884,b [102,102,b [1003,1003,b [1443,1443]],b [1003,
     1003,b [1443,1443]]],b [102,102,102,b [1003,1003,1003]],15310884],1951163,182182,b [b [b [b [b [10301193],
     b [10321273]],b [b [1521193],b [1501273]],b [b [j 10112 2 [10,12,10]],b [j 1012 4 [10,100,10]]]],
     b [b [b [j 10021 2 [100,10,10]],b [1421233]],b [b [12401133],b [j 101 4 [12,10,10]]],b [b [11451343],140132]],
     b [b [b [j 1001 4 [11,111,10]],b [11451233]],b [b [1401133],b [j 101 5 [12,10,10]]],b [b [1421343],1240132]],
     b [b [b [1401353],b [12401353]],b [b [j 102 4 [11,10,10]],1521893],b [b [j 102 2 [11,12,10]],10301893]]],b [102,
     b [1003,b [1443,b [142]],b [1443,b [142]]],b [1003,b [1443,b [142]],b [1443,b [142]]],b [1003,b [1443,b [142]],
     b [1443,b [142]]]],b [102,102,b [1003,1003,b [1443,1443]],b [1003,1003,b [1032132,1443]]],b [102,102,102,b [1003,
     1003,1003]],b [102,102,102,102]]],b [1531653,1121163,1531653,1951163,109182,b [b [b [b [b [161173],b [1191173]],
     b [b [1421573],b [1131573]],b [b [171173],b [1601173]]],b [b [b [160172],b [1421233]],b [b [119192],15111744],
     b [b [16192],11311744]],b [b [b [1511233],b [11451233]],b [b [1511233],b [1601713]],b [15312814,b [161713]]],
     b [1531653,b [b [160192],14211744],b [15312814,114511744]]],15310884,b [102,102,b [1003,1003,b [1443,1443]],
     b [1003,1003,b [1443,1443]]],b [102,102,102,1531883],15310884]],b [1531653,12122,1160182,1951163,1531653,116182]],
     b [b [12122,1981123,102122,143182,10441113,1931113],b [1042162,1981123,102122,181123,11211373,1081123],100,100,
     b [1057162,12122,142162,102122,182182,1081123],b [1057162,12122,100,100,109182,100],100],b [11021213,1121213,
     b [11112,11112,102122,10931113,1441113,117182],161373,b [11112,11112,110112,102122,182182,110112],1791373,
     11021213],100,100,b [11291213,11291213,11152,11291213,101152,11291213,b [1028112,1028112,12122,1028112,1028112,
     1028112]],b [1291213,1291213,11152,100,100,1028152,100],100],b [112,10401653,11112,1350,1350,1350,1930,1350],110,
     110,100,100,1010,110,100],120,130,110,110,100,100,130,110,100],
   b [b [b [b [b [b [b [b [b [b [e],b [e]],b [b [10102],b [e]],b [b [10102],b [e]]],b [b [b [11112],b [e]],
     b [b [11112],b [e]],b [b [e],b [e]]],b [b [b [11112],b [e]],b [b [11112],10421373],b [b [e],b [e]]],
     b [b [b [11112],1041043],1531533,b [b [11112],b [e]]]],b [b [10421373,b [b [12122],b [e]],b [b [12122],1041043]],
     b [b [1041043,b [13710424]],b [b [1121213],b [e]],b [b [e],1041043]],b [b [b [1121213],b [e]],10421373,b [b [e],
     b [1121213]]],b [b [1041043,1041043],10421373,b [10421373,1041043]]],b [12122,12122,b [b [b [1121213],13710424],
     1211123,b [b [1471033],1211123]],b [1531533,1531533,10421373]],11112,11112],b [b [b [b [1040142,b [e]],b [b [e],
     b [e]],b [b [e],b [e]]],b [b [b [e],b [e]],b [b [e],b [e]],b [b [e],b [e]]],b [b [b [e],b [e]],b [b [e],b [e]],
     b [b [e],b [e]]],b [b [b [e],b [e]],b [b [e],1040142],b [b [e],b [e]]]],b [b [b [1040142,b [e]],b [b [e],121023],
     121023],b [b [b [e],b [e]],b [b [e],b [e]],b [b [e],b [191093]]],b [b [b [e],b [e]],b [b [e],b [e]],b [b [e],
     b [e]]],b [b [b [e],b [e]],b [b [e],1040142],b [b [e],b [e]]]],b [b [b [b [e],b [e]],b [b [e],b [e]],b [1081883,
     191093]],b [b [b [e],b [e]],b [b [e],b [e]],b [b [15132],b [e]]],b [b [b [e],b [1501233]],b [b [e],b [e]],
     b [b [e],b [e]]],b [112410484,b [b [e],b [e]],b [b [e],b [e]]]],b [b [b [b [e],13710574],b [b [e],13710574],
     b [1081883,b [e]]],b [b [10421243,b [e]],b [b [e],b [e]],b [b [e],12410574]],b [b [b [e],b [e]],b [b [e],b [e]],
     b [b [e],b [e]]],b [b [b [e],10421243],b [b [e],b [e]],b [10571243,b [e]]]],b [b [b [b [e],b [1291813]],
     b [b [1161173],1040142],b [b [e],b [1541463]]],b [b [10421243,18110294],b [10571243,1040142],b [b [e],b [e]]],
     b [b [b [e],b [e]],b [b [e],b [e]],b [b [e],b [e]]],b [b [b [e],10421243],b [b [e],b [e]],b [10571243,b [e]]]]],
     b [b [b [b [1040142,b [e]],b [b [e],b [102122]],b [b [102122],b [102122]]],b [b [104410444,b [e]],b [b [e],
     b [115012544]],b [b [e],191093]],b [b [b [e],b [e]],15910484,b [b [15111454],b [114511454]]],b [b [b [e],
     104410444],b [102810284,1040142],b [b [15111454],b [1151543]]]],b [b [13810634,b [b [10102],121023],121023],
     b [11410634,b [b [12610944],b [11512544]],b [b [e],191093]],1410404,b [1102182,13810634,b [b [1811294],
     b [1931353]]]],b [102122,102122,b [b [1110284,b [e]],b [b [e],b [e]],b [b [1151503],b [11501503]]],b [112410484,
     b [b [e],104410444],b [b [19811294],b [e]]]],b [102122,102122,102122,b [b [1110284,10421243],b [b [11501033],
     b [e]],b [10571243,102810284]]],b [102122,102122,102122,102122]],1041043,1041043,b [b [b [b [b [1471153],
     b [109192]],b [1881083,1040142],b [b [e],b [e]]],1021023,b [b [b [e],1040142],b [b [e],b [e]],b [b [e],b [e]]],
     b [b [b [e],b [e]],b [b [e],b [e]],1129182]],b [10102,10102,b [1101283,b [1041043,b [e]],b [1041043,1410404]],
     10102],b [121023,b [b [1041043,1040142],b [1041043,1040142],b [1041043,b [e]]],b [b [10421243,1040142],b [1041043,
     1040142],b [1041043,b [e]]],b [b [10421243,1041043],b [1041043,b [e]],1129182]],b [b [b [b [e],1040142],121023,
     b [b [e],121023]],b [b [1041043,1040142],b [1041043,1040142],b [1041043,b [e]]],1021023,b [b [10421243,1041043],
     b [1041043,b [e]],b [1041043,b [e]]]],b [121023,b [b [1041043,1041043],b [1041043,1041043],b [1041043,1041043]],
     1021023,b [b [1041043,1041043],b [1041043,1041043],b [1041043,b [e]]]]]],b [b [b [11451133,b [b [b [1931933],
     1081293],b [b [1931933],1161093],b [b [19211294],b [1351933]]],b [b [b [1931933],1081293],1129182,b [b [e],
     b [1351933]]],1931353],b [b [1531533,b [b [e],1161093],b [b [1091163],12541503]],b [b [b [e],11601093],b [b [e],
     1161093],b [b [19211294],b [e]]],b [b [b [e],11601093],1129182,b [b [e],b [e]]],b [b [b [1091163],b [e]],1531533,
     b [b [e],b [103210154]]]],b [b [1531533,b [b [e],1161093],b [b [1941273],b [e]]],1511133,b [b [b [e],11601093],
     1531533,b [11501503,b [10321473]]],b [1531533,1531533,b [b [12541033],b [e]]]],b [b [1531533,1531533,
     b [b [115011504],b [e]]],b [1601513,188182,b [b [e],b [e]]],b [1531533,1531533,1531533],b [1531533,1531533,
     1531533]],b [b [1531533,1531533,b [b [e],b [1891543]]],b [1601513,188182,b [b [e],b [e]]],b [1531533,1531533,
     1531533],b [1531533,1531533,1129182]]],b [b [b [188182,b [b [e],1161093],b [b [10441933],b [e]]],
     b [b [b [128210804],b [116192]],129182,b [b [10441933],b [e]]],10441353,b [b [b [10441933],b [e]],10281283,
     b [b [e],b [1501153]]]],b [b [b [11291083,10511573],11431513,b [b [e],191093]],b [b [b [10341153],b [116192]],
     b [1521503,1161093],b [b [e],b [191093]]],b [b [b [e],1791513],1129182,b [b [e],b [e]]],b [b [b [e],b [11310154]],
     b [b [e],11291083],b [1921883,b [e]]]],b [b [b [b [e],10511573],11431513,b [b [e],191093]],1610514,b [10441353,
     b [b [e],b [e]],b [b [154172],b [e]]],b [b [b [e],b [10481593]],b [b [10441933],b [e]],b [1921883,b [e]]]],
     b [114310514,b [b [b [e],1061573],188182,b [b [e],b [e]]],b [b [b [103172],19310444],b [b [103172],b [1131033]],
     b [b [e],b [e]]],b [b [b [10151473],b [e]],b [b [e],b [e]],b [b [e],1881083]]],b [b [b [b [14710154],b [e]],
     b [1881083,11291083],11431513],b [b [b [e],15911244],188182,b [b [e],b [e]]],b [b [b [e],15911244],b [b [e],
     1191513],b [129182,129182]],b [b [b [e],1791513],b [b [e],b [e]],1129182]]],b [b [b [10281283,b [b [e],1161093],
     b [b [10441933],b [10151153]]],b [b [b [128210804],11601093],129182,b [b [10441933],191093]],10441353,
     b [b [b [1091163],b [1821163]],10281283,b [b [18011294],b [16411294]]]],b [b [10931283,11431513,b [b [e],191093]],
     b [b [15911244,10801293],b [129182,1161093],b [b [e],191093]],b [b [1791513,10801293],1129182,b [b [1881803],
     b [e]]],1931353],b [b [b [b [e],11601093],11431513,b [b [1821173],191093]],b [b [15911244,10801293],b [b [e],
     1161093],b [b [e],b [103411504]]],b [10441353,10441353,b [b [16411294],11501503]],b [b [b [1091823],15911244],
     112410484,b [1921883,b [e]]]],b [12401133,b [b [b [e],10801293],b [b [e],10801293],b [b [151273],b [151273]]],
     b [b [b [117192],10801293],b [b [18112174],11601093],b [b [16411294],b [151273]]],b [b [b [147172],b [16411294]],
     b [1641883,b [10341033]],b [b [1551723],b [e]]]],b [b [b [b [1091163],b [1821163]],14310534,11431513],
     b [b [b [1091163],15911244],b [b [10301473],11291083],1451943],b [b [b [e],15911244],b [b [e],b [e]],129182],
     b [15910484,b [b [1254172],b [e]],1129182]]],b [10281013,10931013,b [b [b [b [155152],11601093],10571483,
     b [1171093,191093]],1710514,b [b [b [e],1791513],b [b [e],11601093],b [b [10141053],b [e]]],b [b [b [1591593],
     15911244],b [1641883,b [15711504]],b [1921883,b [e]]]],b [114310514,b [b [b [1551053],19310444],b [b [1551053],
     171513],b [b [10481593],b [1571033]]],b [10641953,1601513,b [b [e],1171093]],b [b [b [127152],b [1471893]],
     112410484,b [b [e],b [10401053]]]],b [b [b [17210144,b [10481593]],b [141553,b [14510944]],10571483],
     b [b [b [1150172],15911244],b [b [130152],b [1401473]],1451943],b [10641953,1601513,b [10510144,b [e]]],
     b [15910484,b [b [10481593],104811244],b [b [14510944],b [e]]]]],b [b [b [1241323,10281283,10631323],19510644,
     b [b [104811244,11601093],1217182,b [b [e],b [e]]],b [112410484,b [b [11291803],b [e]],10281283]],b [10531433,
     1351353,b [b [b [1251073],19310444],1217182,b [b [1351933],b [1251073]]],1931353],b [b [b [b [10812824],11601093],
     b [b [117192],10511573],b [1171093,b [14132]]],1710514,b [b [b [117192],19310444],b [b [e],11601093],
     b [b [12710944],b [e]]],b [b [b [1291983],b [e]],b [1641883,b [17911454]],b [b [e],b [10571253]]]],
     b [b [b [17210144,11601093],b [141553,10511573],b [1171093,b [1721263]]],b [b [b [e],19310444],b [b [e],171513],
     b [b [e],b [e]]],1610514,b [b [b [e],b [1721263]],112410484,b [b [e],b [17911454]]]],b [b [b [17210144,b [e]],
     b [141553,1941553],b [b [e],1881083]],b [b [b [1541233],b [11501893]],1451943,1451943],b [b [b [1291983],
     b [11601173]],1601513,188182],b [b [b [e],b [1721263]],b [b [e],104811244],b [1217182,1217182]]]],
     b [b [b [1241323,10281283,b [b [10331263],b [e]]],19510644,b [b [104811244,b [e]],1217182,129182],10441353],
     b [10531433,1351353,b [b [b [10291803],15911244],1217182,129182],b [15910484,b [b [e],b [e]],1129182]],
     b [b [b [b [19211294],b [194132]],b [b [19211294],11291083],11431513],1710514,11910514,b [15910484,b [b [e],
     b [e]],1129182]],b [b [b [17210144,b [1351933]],b [141553,b [16411294]],11431513],b [b [b [10441933],15911244],
     b [b [10321033],171513],b [10510144,b [e]]],1610514,b [10441353,10441353,b [b [16411294],b [10441353]]]],
     b [114310514,b [b [b [10331263],b [e]],b [b [e],12171083],b [b [e],1881083]],b [b [b [1091173],b [16411294]],
     1601513,188182],b [b [b [1031893],b [1891233]],b [b [e],17210144],1217182]]]],b [1531533,110112,102122,1093112,
     b [b [1101103,1021023,b [1141243,1217182,b [1741083,1014142]],b [1102182,b [b [144112],12171083],1381243]],
     b [b [b [12171083,126142],1381243,b [1014142,b [1881813]]],1021023,b [b [1014142,126142],1217182,b [b [e],
     1014142]],1931353],b [b [1141243,1381243,b [1741083,b [e]]],b [b [b [e],126142],1381243,174182],10931103,
     b [b [b [11291803],b [e]],1102182,1381243]],144112,144112],b [b [1101103,1021023,b [1141243,1217182,129182],
     1441103],b [b [b [12171083,b [e]],1381243,b [1014142,1291083]],1021023,b [b [1014142,104410444],1217182,129182],
     b [15910484,b [b [e],12171083],1129182]],b [b [1141243,1381243,b [b [194132],1291083]],b [b [b [1091163],1051553],
     1381243,b [1251143,1291083]],10931103,b [15910484,1141243,1129182]],b [b [1141243,b [b [1821173],104410444],
     1041393],b [b [1014142,1051553],b [b [130152],104410444],b [1251143,1014142]],1021023,10441353],b [1301943,
     b [b [1014142,b [1881813]],b [b [e],12171083],1381243],1021023,b [b [b [e],1014142],1181183,1217182]]]],
     b [10641123,12122,b [b [121023,b [1071243,129182,1281283],10441353,1931353],b [b [b [11291083,10810294],1041393,
     10801883],b [b [15911244,b [e]],129182,b [b [151263],b [191093]]],b [1521513,1129182,b [b [e],1391043]],1931353],
     b [b [1071243,1041393,10801883],121023,10441353,b [b [1391043,15911244],1102182,112410484]],b [1401133,121023,
     18111024,b [b [1391043,1391043],1102182,1551723]],b [108011024,121023,b [b [1391043,1391043],1071243,129182],
     b [10441353,1071243,1129182]]],1391043,b [b [121023,b [1071243,10281283,1281283],b [1071243,b [b [1254162],
     11601093],1281283],1931353],b [b [b [1391043,11601093],1041393,10801883],b [b [1391043,b [1291983]],
     b [b [10891253],112411244],10801883],b [b [127142,b [1160192]],b [b [11241593],11601093],b [b [e],127142]],
     1931353],10102,b [b [1071243,b [1391043,11601093],10801883],121023,b [b [1391043,b [e]],1071243,10801883],
     b [b [1391043,127142],1102182,112410484]],b [108011024,121023,1451943,b [b [1391043,127142],1071243,b [1391043,
     1391043]]]],b [1281013,b [b [b [1391043,b [109192]],b [127142,11291083],1041393],b [b [1391043,15911244],
     b [b [130152],11291083],b [1510144,1391043]],b [b [127142,15911244],b [b [130152],b [e]],129182],b [1521513,
     b [b [e],1391043],1129182]],10102,b [b [1071243,b [1391043,b [1741983]],1041393],121023,b [b [1391043,15911244],
     1071243,b [1510144,1391043]],10441353],b [1301943,121023,b [b [1391043,1391043],1071243,b [1391043,1391043]],
     18111024]]],b [1531533,1121213,b [b [11210644,1021023,10441353,1931353],b [b [b [104410444,b [e]],1041393,
     b [1131573,12821083]],b [b [151553,b [e]],b [b [133132],10291083],b [b [10441933],12821083]],b [10441353,
     b [b [11241593],b [e]],1282182],1931353],b [b [1041393,1041393,b [1741083,12821083]],b [1531533,b [b [1401463],
     10291083],174182],b [1531533,1531533,1282182],b [1531533,1102182,1029182]],b [1401133,b [1531533,1531533,174182],
     b [1531533,1391393,b [b [e],1741083]],1931353],b [b [1041393,1531533,1041393],17810514,b [1531533,1391393,
     b [b [e],b [e]]],10441353]],1951213,b [b [11210644,b [111283,1011283,1281283],1021023,1931353],b [b [b [1131573,
     10941553],1041393,b [141553,1131573]],b [b [13510444,19310444],b [b [11241593],b [e]],b [b [e],11501603]],1021023,
     1931353],1441013,b [b [1041393,b [b [1094132],10941553],b [1741083,141553]],b [11210644,11210644,174182],1271943,
     b [b [b [114510324],b [e]],1102182,112410484]],b [b [1041393,b [b [e],1131573],1041393],17810514,1451943,
     b [b [b [1261053],b [1781063]],1391393,1391393]]],b [1281013,b [b [b [1131573,104410444],b [141553,1041393],
     1041393],b [b [13510444,104410444],b [b [130152],104410444],b [b [1351933],13510444]],1021023,b [10441353,
     10441353,b [b [e],b [10441353]]]],b [10531433,10531433,1021023,10441353],b [b [1041393,b [b [1591593],104410444],
     1041393],11210644,1271943,b [15910484,15910484,15910484]],b [1301943,b [b [b [e],1191573],b [b [e],1191573],
     b [b [16412824],1721553]],b [b [b [e],13510444],13210634,b [b [11021803],b [1421033]]],1021023]]],b [1531533,
     1121213,1531533,1951213,1531533,b [1281013,b [b [b [104811244,1041393],1041393,1041393],b [b [104811244,15411094],
     10321513,b [130142,1881083]],1021023,b [1531533,b [130142,171503],1217182]],b [10102,10102,10102,b [1531533,
     10271183,1217182]],b [b [1621183,b [b [194132],1810294],1041393],121023,1271943,10151133],b [b [1321243,1041393,
     1041393],b [1531533,1531533,121023],b [1531533,1321243,10321513],1021023]]],b [1531533,12122,1531533,1951213,
     10891373,b [b [121023,b [11211183,1011283,1341183],1021023,b [11211183,b [1561403,1011443],1217182]],b [1211953,
     b [b [13510444,b [10481593]],10321563,10891243],1021023,b [1531533,b [b [10481593],171503],1217182]],10102,
     b [1211953,121023,10321133,101510514],b [1211953,121023,b [1531533,1531533,1531533],1021023]]]],b [b [12122,
     b [b [1021023,10281353,10441103,1931103],b [121023,10281353,10441103,1931103],b [121023,1021023,154172,1931103],
     b [121023,1021023,103172,1931103],b [121023,1021023,10281353,10441103]],135112,b [b [b [10481143,1591143,
     11241143],1021023,10441103,178172],10102,b [121023,1421723,10441103,1931103],1028112,b [115172,1150172,1021023,
     10441103]],1044112,193112],b [b [10102,b [127172,10281353,b [1641883,1129182,1282182],1281353],103310404,10510404,
     b [145172,1021023,10281353,155172]],b [102,b [b [1381563,1521183,b [102810444,12821083]],10281353,b [b [11791093,
     1051142],1129182,1282182],1281353],103310404,10510404,b [b [b [12171083,b [109192]],1381563,11431243],1021023,
     10281353,b [b [1471543,11791093],b [1121142,12171083],1129182]]],102122,b [102,10102,b [b [1641883,1521183,
     b [12821083,12821083]],1421723,b [b [b [1034152],1051142],1641883,1282182],1281353],10510404,b [b [1641883,
     b [1951083,11211043],11431243],1150172,1021023,b [1441353,1441353,b [1121142,b [e]]]]],11211043,11211043],100,100,
     b [b [b [b [1217182,1791183,1282182],1021023,b [b [113142,11601093],b [12171083,12810444],1282182],1281353],10102,
     b [121023,127172,b [b [b [1034152],11021083],b [1110444,11601093],1282182],1281353],b [121023,b [b [113142,
     11021083],1217182,1282182],1021023,13172],b [121023,145172,1021023,155172]],12122,b [102,b [1027172,1021023,
     b [10441353,b [134142,12810444],1282182],1281353],b [b [1102182,1521183,b [1741083,113142]],121023,b [b [10271463,
     12810444],b [134142,11021083],1282182],1281353],b [b [1102182,b [1110444,12810444],104010484],121023,1021023,
     1281353],b [b [1102182,b [1110444,113142],1631243],121023,1021023,1441353]],102122,1631373,b [102,b [10421723,
     b [b [113142,113142],1217182,1791183],1021023,b [10441353,10441353,b [134142,12171083]]],10102,b [b [1102182,
     b [1110444,113142],1521183],121023,1421723,b [1441353,b [134142,b [e]],1441353]],b [b [1102182,b [1110444,113142],
     10410484],121023,b [b [1321503,113142],1410484,1217182],1021023]]],b [b [b [b [1217182,14010484,1282182],1021023,
     10281353,1281353],10102,b [121023,127172,10281353,1281353],b [121023,b [1410484,1217182,1282182],1021023,1281353],
     b [121023,145172,1021023,10281353]],12122,100,100,b [102,b [10421723,b [b [10110444,1791403],1217182,1282182],
     1021023,178172],10102,b [b [1102182,b [1110444,11601093],104010484],121023,1421723,1281353],b [b [1102182,
     104010484,10410484],115172,1150172,1021023]],100],100],b [b [12122,13810424,135112,1028112,1044112,193112],
     1371043,b [10271373,12122,101112,1093112,144112,128112],161043,b [1781373,12122,b [102,102,b [b [b [1109142,
     b [123152]],b [1291083,10291083],174182],102122,b [1071183,11451323,1282182],b [1071183,b [1109142,1109142],
     1029182]],b [102122,102122,102122,103172],b [102122,102122,102122,102122]],102122,b [102,102,10102,
     b [b [b [1631603,12821923],b [b [115162],11601093],174182],121023,150172,b [1071183,b [1109142,b [e]],11501513]],
     1044112],1781373],1791043,b [12122,12122,b [102,102,10102,b [102122,102122,102122,154172],b [102122,102122,102122,
     102122]],102122,b [102,102,10102,10102,10281013],b [102,102,10102,10102,144112]]],100,100,b [181123,1631043,
     1781043,b [12122,12122,11112,101112,144112,128112],181123,181123,b [12122,12122,11112,12122,12122,144112]],
     b [1321043,1811123,1051043,100,100,1811123,100],100],b [1431123,10571123,b [b [b [135102,135102,113172,1044102,
     193102],10112,101112,1028112,144112,128112],137142,1930,16142,1109142,1930,1930],1350,1350,1350,1930,1350],110,
     110,100,100,1010,110,100],120,130,110,110,100,100,130,110,100],
   ⟨[8761392540,5027693481],[1111,11110,10001,1100000,10010110,1111101,100101,11011,1010100,100011],[9876543210,
     7894263510],[[1,0],[1,0]]⟩,
   [
 ⟨[7894263510],mark 22,[0,0]⟩,
 ⟨[],mark 23,[0,m 0 1 [10]]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify5 : checkNode 10 5 reps base prev5 node5 := by decide +kernel

def prev6 := extend prev5 node5

-- R has order 60 and index 4 in its normalizer, with representatives 24 to 26.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node6 : Node :=
  ⟨⟨[5987604321,7965832041],[⟨0,[9876543210,5987604321,6598710432,8796513204,7659821043],[5879641320,9857624310],[1,10,
     100,101,1000,1001,1010]⟩,⟨1,[9876543210,5879641320,6875942130,7856923140],[9857624310],[1,10,100,1001,11]⟩,⟨2,
     [9876543210,9857624310,9865732410],[],[1,10,100]⟩]⟩,
   [9867534210,9875642310,5876943120,8976543201,3210498765,4321059876,1034267598,1340278596,6789501234,5697814023],
   b [b [b [b [b [b [b [b [b [b [old],b [up 0 6897524310 [12022,120012222]]],b [b [1359172],
     b [up 0 6987524310 [110002221,1000010120]]],b [b [11511233],1291123]],b [b [1291123,11021053],19211653,
     b [b [up 0 9876524310 [12202201,1200220212]],1291123]],b [b [16591843,b [1791323]],16591083,11891253],b [11891253,
     16591083,b [105951063,b [up 0 7968524310 [101120012,1000222200]]]]],10571113,1021112,1291123,1021112],
     b [b [b [b [b [j 101112 4 [100,10,10]],b [j 10022 2 [10,100,10]]],b [b [j 1022 4 [12,101,10]],b [j 102 4 [11,111,
     10]]],b [b [j 102 4 [11,1010,10]],b [j 1002 4 [10,100,10]]]],b [b [b [j 1002 4 [10,1101,10]],b [14212364]],
     b [b [j 1011 5 [10,11,10]],b [132512364]],b [b [j 1002 5 [10,12,10]],b [j 10012 4 [10,11102,10]]]],
     b [b [b [j 1001 5 [11,100,10]],b [1581833]],b [b [j 100001 2 [100,10,10]],b [j 102 5 [100,10,10]]],b [b [1421833],
     b [j 101222 4 [100,10,10]]]],b [b [b [12514304],b [10161833]],b [b [j 100201 2 [10,11,10]],b [1421093]],
     b [b [12151833],b [j 102 5 [100,10,10]]]]],b [102,b [1003,b [1443,b [142]],b [1443,b [142]]],b [1003,b [1443,
     b [142]],b [1443,b [142]]],b [1003,b [1443,b [142]],b [1443,b [142]]]],b [102,102,b [1003,1003,b [1443,1443]],
     b [1003,1003,b [1443,1443]]],b [102,102,102,b [1003,1003,1003]],b [102,102,102,102]],12131213,
     b [b [b [b [b [j 1021 2 [11,111,10]],b [j 100021 2 [10,11101,10]]],b [b [j 1021 2 [11,111,10]],b [j 100112 2 [10,
     1101,10]]],b [12131213,b [j 100001 2 [12,100,10]]]],b [b [b [109310864],b [j 102 5 [100,10,10]]],11321523,
     b [b [j 100011 2 [10,11102,10]],b [17091093]]],b [11321523,b [b [11731093],12131213],
     b [b [up 1 6954718320 [101202,112120]],12131213]],b [11321523,b [12131213,b [11371093]],11321523]],b [102,b [1003,
     b [10931373,b [142]],b [10931373,113211814]],b [1003,b [10931373,b [142]],109310374],b [1003,121311654,
     b [10931373,121310214]]],12131213,11321523,12131213],11321283,12131213],100,b [121112,100,
     b [b [b [b [b [j 10122 4 [10,100,10]],b [j 10012 4 [10,111,10]]],b [b [j 1022 4 [11,12,10]],b [j 102 5 [11,101,
     10]]],b [b [j 102221 2 [10,100,10]],b [j 101 5 [100,10,10]]]],b [b [b [j 10002 4 [10,100,10]],b [j 1022 4 [12,10,
     10]]],b [b [j 10001 4 [10,100,10]],b [j 100002 2 [100,10,10]]],b [b [j 1022 4 [11,12,10]],b [j 1002 4 [12,122,
     10]]]],b [b [b [j 100001 2 [10,111,10]],b [1581833]],b [b [j 100001 2 [12,122,10]],b [j 10012 4 [10,111,10]]],
     b [b [j 102 4 [11,101,10]],b [j 101222 4 [100,10,10]]]],b [b [b [j 102 4 [10,111,10]],b [10161833]],
     b [b [j 101 7 [10,111,10]],b [j 100002 2 [100,10,10]]],b [b [j 100001 2 [12,100,10]],b [j 1022 4 [12,10,10]]]]],
     b [102,b [1003,b [1443,b [142]],b [1443,b [142]]],b [1003,b [1443,b [142]],b [1443,b [142]]],b [1003,b [1443,
     b [142]],b [1443,b [142]]]],b [102,102,b [1003,1003,b [1443,1443]],b [1003,1003,b [1443,1443]]],b [102,102,102,
     b [1003,1003,1003]],b [102,102,102,102]],100,b [b [b [b [b [j 1022 4 [10,100,10]],b [j 100002 2 [11,111,10]]],
     b [b [j 100001 2 [12,100,10]],b [j 10102 2 [10,100,10]]],b [b [19211883],b [19211883]]],b [b [b [j 101022 2 [11,
     10,10]],b [j 1001 4 [11,101,10]]],b [b [j 1012 4 [100,122,10]],b [10142]],b [b [101443],b [10142]]],b [19211653,
     b [b [j 102021 5 [11,111,10]],b [10142]],b [b [101443],b [10142]]],b [b [101003,101003],b [192112814,b [10142]],
     b [192112814,b [10142]]]],100,b [102,102,b [10102,10102,b [1443,1443]],b [1003,1003,b [101003,101003]]],100,
     b [102,100,102,100]],b [b [b [b [b [j 1002 4 [10,100,10]],b [j 10001 4 [11,102,10]]],b [b [j 10001 4 [11,102,10]],
     b [142192]],b [b [j 1011022 2 [10,100,10]],b [j 102 4 [100,10,10]]]],b [b [b [j 1002 2 [12,10,10]],b [j 101 5 [12,
     102,10]]],b [b [j 102 4 [100,10,10]],b [10142]],b [b [101443],b [10142]]],b [b [b [103251673],b [j 10001 2 [11,
     100,10]]],b [b [10421713],b [10142]],b [b [101443],b [10142]]],b [b [101003,101003],b [b [101443],b [10142]],
     b [b [101443],b [10142]]]],100,b [102,102,b [10102,10102,b [1443,1443]],b [1003,1003,b [101003,101003]]],100,
     b [102,100,102,100]]],b [121112,1021112,b [b [b [b [b [158192],b [161192]],b [b [j 1002 4 [10,100,10]],
     b [j 101112 4 [10,100,10]]],b [b [j 100002 2 [100,10,10]],b [j 10102 2 [10,100,10]]]],b [b [b [j 101 4 [12,102,
     10]],b [j 101 5 [12,102,10]]],b [b [1611953],b [j 101222 4 [100,10,10]]],b [b [1581953],b [j 102 5 [100,10,10]]]],
     b [b [b [j 1021 5 [11,111,10]],b [1581173]],b [b [j 101 5 [12,102,10]],b [j 10001 4 [11,102,10]]],
     b [b [j 1022 4 [10,12,10]],b [1611303]]],b [b [b [101614594],b [1611173]],b [b [15813484],b [j 101 5 [100,10,
     10]]],b [b [j 101 5 [100,10,10]],b [1581303]]]],b [102,b [1003,b [1443,158172],b [1443,161172]],b [1003,b [1443,
     b [142]],b [1443,b [142]]],b [1003,b [1443,b [142]],b [1443,b [142]]]],b [102,102,b [1003,1003,b [1443,1443]],
     b [1003,1003,b [1443,1443]]],b [102,102,102,b [1003,1003,1003]],b [102,102,102,102]],b [b [b [b [b [j 102 5 [11,
     101,10]],b [j 101 5 [100,10,10]]],b [b [j 1002 4 [10,12,10]],b [up 1 6958714320 [12111,112120]]],b [b [102481273],
     b [12361093]]],b [b [b [j 1021 2 [11,111,10]],b [j 100021 2 [10,111,10]]],b [b [j 1021 2 [11,110,10]],
     b [j 101112 2 [100,10,10]]],b [b [170913484],b [j 1021 5 [11,111,10]]]],b [19211653,b [b [j 100021 2 [10,111,10]],
     b [j 1012 4 [10,12,10]]],b [b [124812364],b [j 100002 2 [100,10,10]]]],b [b [b [1481833],b [161833]],b [192112814,
     b [192111264]],b [192112814,b [1709172]]]],192110884,b [102,102,b [1003,1003,b [1443,1443]],b [1003,1003,b [1443,
     1443]]],192110884,b [102,102,102,102]],19211653,b [b [b [b [b [j 1012 5 [10,12,10]],b [12581273]],b [b [1261192],
     b [1258192]],b [b [1491273],b [j 102 4 [10,100,10]]]],b [b [b [1491593],b [12611173]],b [b [12581713],
     b [j 10002 4 [10,12,10]]],b [b [j 1012 4 [100,11002,10]],b [1738172]]],b [b [b [j 1001 4 [11,12,10]],
     b [105114594]],b [b [17381713],b [149172]],b [b [14291713],b [1258172]]],b [b [b [12581173],b [12581593]],
     b [b [109413484],b [1429172]],b [b [1491713],b [j 101 5 [100,10,10]]]]],b [102,b [1003,b [1443,b [142]],b [1443,
     b [142]]],b [1003,b [1443,1261172],b [1443,1258172]],b [1003,b [1443,b [142]],b [1443,b [142]]]],b [102,102,
     b [1003,1003,b [1443,1443]],b [1003,1003,b [1443,1258132]]],b [102,102,102,b [1003,1003,1003]],b [102,102,102,
     102]]],100,b [121112,100,b [b [b [b [b [j 10022 4 [10,100,10]],b [j 100001 2 [10,11,10]]],b [b [125192],
     b [1215192]],b [b [19211883],b [10251273]]],b [b [b [j 1022 4 [11,111,10]],b [1251173]],b [b [j 1022 4 [11,100,
     10]],1025172],b [b [101443],1107172]],b [19211653,b [b [11071713],b [10142]],b [b [101443],b [10142]]],
     b [b [101003,101003],b [192112814,b [10142]],b [192112814,b [10142]]]],100,b [102,102,b [10102,10102,b [1443,
     1443]],b [1003,1003,b [101003,1215132]]],100,b [102,100,102,100]],19211653,100,b [b [b [b [b [j 1022 4 [10,100,
     10]],b [1051273]],b [b [1259192],b [j 1012 5 [10,100,10]]],b [b [1135192],b [15192]]],b [b [b [11351173],
     b [12591173]],b [b [1051713],b [10142]],b [b [j 10002 2 [10,12,10]],b [10142]]],b [b [101003,b [10681833]],
     b [b [101443],1259172],b [b [101443],105172]],b [b [101003,b [1051593]],b [b [101443],b [10142]],b [b [101443],
     b [10142]]]],100,b [102,100,b [1003,1003,b [1443,15132]],100],b [102,102,102,b [10102,10102,10102]],100]],
     b [121112,100,19211653,19211653,100,19211653]],110,100,b [12152,112152,100,b [13122,13122,13122,1104162,17091263,
     10248162],100,b [13122,13122,100,1271162,100,10248162],b [13122,13122,100,113122,100,17091263]],110,100,b [12152,
     110,100,15121373,110,100,b [13122,110,100,13122,110,100]],b [12152,110,100,b [13122,13122,100,13122,100,16162],
     110,100,b [13122,110,100,13122,110,100]]],120,110,100,b [112,112,11210,100,141653,100,161653,11210],110,100,
     b [112,120,110,100,112,110,100,120],120],130,120,110,100,140,110,100,140,120],
   b [b [b [b [b [b [b [b [b [b [e],b [e]],b [b [1551443],b [e]],13132],b [b [1381083,b [e]],b [b [18182],b [e]],
     13132],107610764,13132],b [b [1011103,b [b [12122],b [e]],13132],b [b [1595192,b [1027152]],b [b [12122],b [e]],
     13132],107610764,13132],10102,18182,13132],b [b [b [b [b [e],b [e]],b [b [e],b [e]],13132],b [b [106710674,b [e]],
     b [b [144910294],b [e]],13132],b [b [106710674,b [144910294]],b [b [13251253],b [e]],b [b [144910294],106710674]],
     13132],b [b [b [b [10161163],b [1581163]],b [b [e],b [e]],13132],b [b [b [e],b [e]],b [b [e],b [e]],13132],
     b [b [b [e],b [e]],b [b [1421043],b [142142]],b [b [132510274],b [e]]],13132],b [b [b [b [e],b [e]],b [b [e],
     b [e]],13132],b [b [b [e],b [e]],b [106710674,b [144910294]],13132],b [b [b [13251733],b [e]],b [106710674,
     b [144910294]],b [106710674,b [144910294]]],13132],106710674,13132],11112,b [b [b [b [b [e],b [e]],b [b [e],
     b [e]],13132],b [b [b [e],b [e]],b [106710674,b [10141423]],13132],b [b [b [13731253],b [e]],b [106710674,
     b [1171583]],b [106710674,b [10971253]]],13132],b [11112,b [b [b [e],b [e]],b [101641093,b [12122]],13132],
     b [b [b [1121213],b [e]],b [101641093,b [12122]],b [101641093,b [12122]]],13132],b [11112,b [b [101641093,b [e]],
     b [101641093,b [12122]],13132],b [b [b [12122],b [e]],b [101641093,b [12122]],b [101641093,b [12122]]],13132],
     106710674,13132],101641093,12122],100,b [102,100,b [b [b [b [b [e],b [e]],b [b [e],b [e]],13132],b [b [b [e],
     b [e]],b [b [e],b [e]],13132],b [b [b [e],b [e]],b [b [e],b [e]],b [b [e],b [e]]],13132],b [b [b [b [10161163],
     b [1581163]],b [b [e],b [e]],13132],b [b [b [e],b [e]],b [b [e],b [e]],13132],b [b [b [e],b [e]],b [b [15810424],
     b [101610254]],b [b [e],b [e]]],13132],b [b [b [b [e],b [e]],b [b [e],b [e]],13132],b [b [b [e],b [e]],b [b [e],
     b [e]],13132],b [b [b [e],b [e]],b [b [10161073],b [101610734]],b [b [e],b [e]]],13132],b [b [b [b [e],b [e]],
     b [b [101611484],b [15811264]],b [b [e],b [e]]],b [b [b [e],b [e]],b [b [15815564],b [15811974]],b [b [e],b [e]]],
     b [b [b [10161713],b [15810974]],b [b [101610714],b [1581973]],b [b [101610244],b [10161243]]],b [b [b [e],b [e]],
     b [b [15810274],b [10161143]],b [b [10161043],b [1016142]]]],13132],100,b [b [b [b [b [e],b [e]],b [b [e],b [e]],
     b [b [e],b [e]]],b [b [b [e],b [e]],b [b [e],b [e]],b [b [15913594],b [e]]],b [b [b [10591613],b [105910954]],
     b [b [e],b [e]],b [b [105912424],b [e]]],b [b [b [e],b [e]],b [192119214,b [1107103255]],b [192119214,b [e]]]],
     100,b [b [b [b [e],b [e]],b [192119214,b [121512514]],b [192119214,b [e]]],b [b [b [e],b [e]],b [192119214,
     b [121515184]],b [192119214,b [e]]],b [b [192119214,b [15910734]],b [192119214,b [121512144]],b [192119214,
     192119214]],b [b [192119214,192119214],b [192119214,192119214],b [192119214,192119214]]],100,b [b [b [192119214,
     192119214],b [192119214,192119214],b [192119214,192119214]],100,b [b [192119214,192119214],b [192119214,
     192119214],b [192119214,192119214]],100]],13132],b [102,102,102,b [b [b [b [b [e],b [e]],b [b [e],b [e]],13132],
     b [b [b [e],b [e]],b [b [e],b [e]],13132],b [b [b [e],b [e]],b [b [e],b [e]],b [103210234,b [1021023]]],13132],
     10102,b [b [b [b [e],b [e]],b [1321233,b [12122]],13132],b [b [b [e],b [e]],b [1321233,b [12122]],13132],b [10102,
     10102,b [1321233,1321233]],13132],b [b [b [b [12122],b [e]],b [1321233,b [12122]],b [1321233,b [12122]]],
     b [b [b [12122],b [e]],b [1321233,b [12122]],b [1321233,b [12122]]],b [10102,10102,b [1321233,1321233]],b [10102,
     10102,10102]],13132],1321233,12122],100,1321233,12122],110,100,b [112,112,100,b [102,102,102,104182,1325182,
     13132],100,b [102,102,100,102,100,1058182],13132],110,100,b [112,110,100,112,110,100,b [102,110,100,102,110,100]],
     13132],120,110,100,b [122,122,11210,100,151132,100,151132,11210],110,100,b [122,120,110,100,122,110,100,120],120],
     130,120,110,100,140,110,100,140,120],
   ⟨[3210498765,8957624301],[111010,101011,101101,1111,10,101001,101110000,100010000,110111000,10000010100],
     [9876543210,9867534210,3210498765,3201489765],[[2,3,0,1],[1,0,3,2]]⟩,
   [
 ⟨[3210498765,9867534210],mark 24,[0,0,0,0]⟩,
 ⟨[3210498765],mark 25,[0,m 0 1 [11,10],0,m 0 1 [11,1012]]⟩,
 ⟨[3201489765],mark 26,[0,m 0 1 [101,10],m 0 1 [10,1102],0]⟩,
 ⟨[],reach 0 5 [0,1,2,3,4],[0,0,m 1 1 [10],m 2 1 [10]]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify6 : checkNode 10 5 reps base prev6 node6 := by decide +kernel

def prev7 := extend prev6 node6

-- R has order 25 and index 32 in its normalizer, with representatives 27 to 37.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node7 : Node :=
  ⟨⟨[5987604321,7659804321],[⟨0,[9876543210,5987604321,6598710432,7659821043,8765932104],[6598743210],[1,10,100,1000,
     10000,100001]⟩,⟨5,[9876543210,6598743210,8765943210,5987643210,7659843210],[],[1,10,100,1000,10000]⟩]⟩,
   [8697543210,7895643210,9876531420,9876523401,4321098765,7968543210,9876524130,1302468579,9567820314,5678942031],
   b [b [b [b [b [b [b [b [b [b [old],b [up 3 2431086975 [100010012,122]]],b [128061063,b [135122]],19021653],150,100,
     100],110,150,100,100],b [b [b [b [b [j 10120222 2 [10,100,10]],b [j 100011 2 [10,100,10]]],b [b [j 100001 2 [12,
     1010,10]],b [159910864]],b [15631213,10631213]],150,100,100],b [102,b [15102,b [101003,b [142]],b [15102,
     103211814]],10991863,b [100102,100102,100102]],150,100,100],110,150,100,100],b [b [b [b [b [14132,
     b [up 0 6897542310 [1100100202,1010202202]]],b [107071083,b [151142]],19021653],150,100,100],110,150,100,100],
     b [b [b [b [b [157192],b [j 101 4 [12,10,10]]],b [b [j 101 4 [12,10,10]],b [18412364]],b [b [j 1011 5 [10,11,10]],
     b [j 1022 5 [10,12,10]]]],150,100,100],b [102,b [15102,b [101003,107132],b [15102,b [15102]]],b [10102,b [151003,
     151003],b [10102,b [10102]]],b [100102,100102,100102]],150,100,100],110,150,100,100],b [1921653,16112,
     b [b [b [b [b [j 102 7 [11,101,10]],b [j 101022 1 [10,100,10]]],b [b [11881883],b [j 101122 2 [11,101,10]]],
     b [b [11881883],b [j 101 5 [12,10,10]]]],b [b [b [j 1012 5 [10,12,10]],b [j 1002 4 [12,112,10]]],
     b [b [j 1012 5 [10,12,10]],b [103481473]],b [b [j 100012 2 [100,10,10]],b [j 102 5 [100,10,10]]]],
     b [b [b [j 100001 2 [10,111,10]],b [15671833]],b [b [j 1022 4 [10,12,10]],b [118811264]],b [118812814,
     b [j 102 4 [100,10,10]]]],b [11881653,b [b [j 10110202 1 [10,100,10]],b [118811264]],b [118812814,
     b [j 101022 2 [10,100,10]]]]],118810884,b [102,102,b [1003,1003,b [1443,1443]],b [1003,1003,b [1443,1443]]],
     b [102,102,102,11881883],118810884],150,100,100],110,150,100,100],b [1381213,b [196162,b [b [b [b [1482172,
     b [15721173]],b [b [j 1011012 2 [11,1010,10]],b [17192]],b [17172,10231213]],150,100,100],b [102,b [15102,107132,
     b [15102,107132]],128011863,b [100102,100102,100102]],150,100,100],110,150,100,100],b [13221123,12112,
     b [b [b [b [b [157192],b [j 10001 4 [10,11,10]]],b [b [j 102 4 [100,10,10]],b [j 1002011 2 [10,100,10]]],
     b [b [j 1001 4 [11,102,10]],b [172192]]],b [b [b [j 10112 4 [11,100,10]],b [j 1002 4 [12,112,10]]],
     b [b [j 10011 2 [12,112,10]],157172],b [b [1721713],b [j 101 4 [100,10,10]]]],b [b [b [1721173],b [1571173]],
     b [b [j 1000122 2 [12,112,10]],b [j 101 4 [100,10,10]]],b [b [113711274],b [171473]]],b [b [b [1371833],
     b [171673]],b [b [1571713],b [113712744]],b [b [11713484],172172]]],b [102,b [1003,b [1443,157172],b [1443,
     b [142]]],b [1003,b [1443,b [142]],b [1443,b [142]]],b [1003,b [1443,b [142]],b [1443,172172]]],b [102,102,
     b [1003,1003,172132],b [1003,1003,b [1443,1443]]],b [102,102,102,b [1003,1003,1003]],b [102,102,102,102]],150,100,
     100],110,150,100,100],12821653,b [16152,12152,122152,b [13122,13122,13122,14563162,10124162,1290122],150,100,100],
     110,150,100,100],160,120,120,b [112,160,120,120,1071653,150,100,100],110,150,100,100],130,160,120,120,140,110,140,
     100,100],
   b [b [b [b [b [b [b [b [b [b [e],b [e]],b [1011103,b [10292192]],108310954],150,100,100],110,150,100,100],
     b [b [b [b [b [e],b [e]],b [b [e],b [151003]],b [15152,10152]],150,100,100],b [112,b [102,b [152,b [132192]],
     b [152,101153]],10112,b [102,102,102]],150,100,100],110,150,100,100],b [b [b [b [b [14142,b [e]],b [1011103,
     b [151003]],115115104],150,100,100],110,150,100,100],b [b [b [b [b [171373],b [e]],b [b [e],b [151003]],b [15152,
     10152]],150,100,100],b [112,b [102,b [152,107142],b [152,101153]],10112,b [102,102,102]],150,100,100],110,150,100,
     100],b [1921883,16122,b [b [b [b [b [e],b [e]],b [b [118811884],b [e]],b [b [118811884],b [e]]],b [102,b [152,
     b [1003]],b [152,b [1003]]],b [102,102,b [152,152]],b [102,102,102]],11881883,b [112,112,b [102,102,b [152,152]],
     b [102,102,102]],b [112,112,112,11881883],11881883],150,100,100],110,150,100,100],b [1381323,b [192182,
     b [b [b [b [14821483,b [1481783]],b [b [e],b [151003]],b [15152,10152]],150,100,100],b [112,b [102,107142,b [152,
     107142]],10112,b [102,102,102]],150,100,100],110,150,100,100],b [13221233,12122,b [b [b [b [b [1571493],b [e]],
     b [b [113714964],b [e]],b [b [e],b [1721493]]],b [102,b [152,1571483],b [152,b [1003]]],b [102,102,b [152,152]],
     b [102,102,102]],b [112,b [102,b [152,1571483],b [152,b [1003]]],b [102,102,b [152,152]],b [102,102,102]],b [112,
     112,b [102,102,172142],b [102,102,102]],b [112,112,112,b [102,102,102]],b [112,112,112,112]],150,100,100],110,150,
     100,100],12821883,b [16162,12162,122162,b [13132,13132,13132,1761283,1481283,1290132],150,100,100],110,150,100,
     100],160,120,120,b [122,160,120,120,141693,150,100,100],110,150,100,100],130,160,120,120,140,110,140,100,100],
   ⟨[5987631420,432198765],[1000101011,110011111,100000,101111110,100001,11001101,10110011,1000100110,1101101011,
     1100100000],[9876543210,8697543210,7968543210,6789543210,9876531420,8697531420,7968531420,6789531420,9876524130,
     8697524130,7968524130,6789524130,9876512340,8697512340,7968512340,6789512340,4321098765,3142098765,2413098765,
     1234098765,4321086975,3142086975,2413086975,1234086975,4321079685,3142079685,2413079685,1234079685,4321067895,
     3142067895,2413067895,1234067895],[[4,5,6,7,12,13,14,15,0,1,2,3,8,9,10,11,17,19,16,18,21,23,20,22,25,27,24,26,29,
     31,28,30],[16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]]⟩,
   [
 ⟨[4321098765,8697543210],mark 27,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
 ⟨[4321098765,6789543210,8697531420],mark 28,[0,m 0 1 [11,10],m 0 1 [11,102],0,m 0 14 [11,10],0,0,m 0 14 [11,102],
     m 0 1 [11,103],0,0,m 0 1 [11,1023],0,m 0 1 [11,10121],m 0 1 [11,1033],0,0,m 0 1 [11,101],m 0 1 [11,1012],0,
     m 0 1 [11,110],0,0,m 0 1 [11,1120],m 0 1 [11,1013],0,0,m 0 1 [11,10123],0,m 0 1 [11,1021],m 0 1 [11,10133],0]⟩,
 ⟨[3142098765,6789543210],mark 29,[0,m 0 1 [1021,10],m 0 1 [101,102],0,m 0 14 [1210,10],0,0,m 0 124 [101,102],
     m 0 1 [110,1011],0,0,m 0 1 [1102,10112],0,m 0 12 [110,110212],m 0 1 [1012,11012],0,m 0 1 [10,110],0,0,m 0 1 [120,
     1120],0,m 0 10 [102,1021],m 0 12 [10,10212],0,0,m 0 10 [10,101],m 0 1 [1011,1012],0,m 0 1 [102,1102],0,0,
     m 0 1 [1202,11202]]⟩,
 ⟨[4321098765,6789543210],mark 30,[0,m 0 1 [11,10],m 0 1 [11,102],0,m 0 14 [11,10],m 1 1 [11,12,10],m 1 1 [11,12,102],
     m 0 14 [11,102],m 0 1 [11,11012],m 1 1 [11,12,10002],m 1 1 [11,12,1000],m 0 1 [11,110212],0,m 0 1 [11,10121],
     m 0 1 [11,101212],0,0,m 0 1 [11,101],m 0 1 [11,1012],0,m 0 1 [11,110],m 1 1 [11,12,101],m 1 1 [11,12,1012],
     m 0 1 [11,1120],m 0 1 [11,1102],m 1 1 [11,12,1021],m 1 1 [11,12,10001],m 0 1 [11,11202],0,m 0 1 [11,1021],
     m 0 1 [11,10212],0]⟩,
 ⟨[4321098765,8697531420],mark 31,[0,m 0 1 [11,10],m 0 1 [11,1000],m 1 1 [11,10,12],m 0 14 [11,10],0,m 1 14 [11,102,
     12],m 0 1 [11,10222],m 0 1 [11,102],m 1 1 [11,102,12],0,m 0 14 [11,1022],m 1 14 [11,10,12],m 0 1 [11,100022],
     m 0 1 [11,1022],0,0,m 0 1 [11,101],m 0 1 [11,1102],m 1 1 [11,101,12],m 0 1 [11,110],0,m 1 1 [11,1102,12],
     m 0 1 [11,10001],m 0 1 [11,1012],m 1 1 [11,1012,12],0,m 0 1 [11,11022],m 1 1 [11,110,12],m 0 1 [11,10010],
     m 0 1 [11,10122],0]⟩,
 ⟨[4321098765,7968531420],mark 32,[0,m 0 1 [11,10],m 0 1 [11,1000],m 1 1 [11,10,102],m 0 14 [11,10],m 1 14 [11,102,10],
     0,m 0 1 [11,10002],m 0 14 [11,1000],0,m 1 1 [11,102,1000],m 0 1 [11,102],m 1 14 [11,10,10121],m 0 1 [11,100022],
     m 0 1 [11,1022],0,0,m 0 1 [11,101],m 0 1 [11,100012],m 1 1 [11,101,1012],m 0 1 [11,110],m 1 1 [11,1021,101],0,
     m 0 1 [11,10001],m 0 1 [11,100102],0,m 1 1 [11,1012,10001],m 0 1 [11,1012],m 1 1 [11,110,1021],m 0 1 [11,10010],
     m 0 1 [11,1102],0]⟩,
 ⟨[3142098765],mark 33,[0,m 0 1 [10001,10],m 0 1 [101,1000],m 2 1 [11,10],m 0 14 [11000,10],0,m 2 1 [11,1101],
     m 0 12 [101,10001001],m 0 1 [110,1011],m 2 1 [11,1011],0,m 0 1 [10010,101001],m 2 104 [11,10],m 0 12 [110,
     10001111],m 0 1 [10100,100101],0,m 0 1 [10,110],0,m 2 1 [11,10001],m 0 12 [1011,1000111],m 2 1 [11,110],
     m 0 12 [1101,1001011],m 0 12 [10,1011111],0,0,m 0 10 [10,101],m 0 1 [1011,11011],m 2 1 [11,101],m 0 1 [1101,
     10111],m 2 1 [11,10010],0,m 0 13 [102,1101111]]⟩,
 ⟨[1234098765,7968531420],mark 34,[0,m 0 1 [1001,10],m 0 1 [1001,1000],m 1 1 [101,10,102],m 0 14 [1100,10],
     m 1 14 [1012,102,10],0,m 0 1 [1100,10002],m 0 14 [1100,1000],0,m 1 1 [1021,102,1000],m 0 1 [1100,102],m 1 14 [110,
     10,10112],m 0 1 [1001,100011],m 0 1 [1001,1011],0,m 1 1 [10,110,1021],m 0 1 [10012,100012],m 0 1 [10021,1102],0,
     m 0 1 [1010,10001],0,m 1 1 [102,1012,10111],m 0 1 [1010,1012],m 0 1 [1010,110],m 1 1 [120,1021,101],0,m 0 1 [1010,
     100102],0,m 0 1 [10021,101],m 0 1 [10012,10010],m 1 1 [1011,101,1012]]⟩,
 ⟨[4321098765,6789512340],mark 35,[0,m 0 1 [11,10],m 0 1 [11,1000],m 3 1 [11,10],m 0 14 [11,10],m 4 1 [11,10],
     m 5 1 [11,10],m 0 1 [11,100101],m 0 14 [11,1000],m 5 1 [11,102],m 4 1 [11,102],m 0 14 [11,102],m 3 1 [11,102],
     m 0 1 [11,10002],m 0 1 [11,102],0,0,m 0 1 [11,101],m 0 1 [11,100102],m 3 1 [11,101],m 0 1 [11,110],m 4 1 [11,101],
     m 5 1 [11,101],m 0 1 [11,10001],m 0 1 [11,100012],m 5 1 [11,110],m 4 1 [11,1012],m 0 1 [11,1102],m 3 1 [11,110],
     m 0 1 [11,10010],m 0 1 [11,1012],0]⟩,
 ⟨[1234098765],mark 36,[0,m 0 1 [1001,10],m 0 1 [1001,1000],m 3 1 [101,10],m 0 14 [1100,10],m 4 12 [101,10],m 7 1 [11,
     10],m 0 1 [1100,110001],m 0 14 [1100,1000],m 7 1 [11,1000],m 4 10 [101,1000],m 0 1 [1100,1101],m 3 14 [110,10],
     m 0 1 [1001,100011],m 0 1 [1001,1011],0,m 3 1 [10,110],m 0 12 [1001,1001011],m 0 10 [1001,10111],0,m 0 1 [1010,
     10001],m 7 1 [11,110],m 4 12 [10,10111],m 0 1 [1010,11011],m 0 1 [1010,110],m 4 10 [10,101],m 7 1 [11,101],
     m 0 1 [1010,1000111],0,m 0 10 [1001,101],m 0 12 [1001,10010],m 3 1 [1011,101]]⟩,
 ⟨[4321098765],mark 37,[0,m 0 1 [11,10],m 0 1 [11,1000],m 3 1 [11,10],m 0 14 [11,10],m 4 1 [11,10],m 5 1 [11,10],
     m 0 1 [11,100101],m 0 14 [11,1000],m 5 14 [11,10],m 4 1 [11,1000],m 0 1 [11,10010001],m 3 14 [11,10],m 0 1 [11,
     101001],m 0 1 [11,10001001],m 8 1 [11,10],0,m 0 1 [11,101],m 0 1 [11,1010101],m 3 1 [11,101],m 0 1 [11,110],
     m 4 1 [11,101],m 5 1 [11,101],m 0 1 [11,10001],m 0 1 [11,1101010],m 5 1 [11,110],m 4 1 [11,10001],m 0 1 [11,
     1000010],m 3 1 [11,110],m 0 1 [11,10010],m 0 1 [11,1000001],m 8 1 [11,101]]⟩,
 ⟨[],reach 0 5 [0,1,2,3,4],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,m 10 1 [10],m 6 1 [10],m 6 10 [1000],m 9 1 [10],
     m 6 12 [10],m 9 12 [10],m 10 12 [10],m 6 1 [1000],m 6 13 [10001],m 10 10 [10],m 9 10 [10],m 6 10 [10],m 9 14 [10],
     m 6 12 [1000],m 6 13 [101],m 10 11 [101]]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify7 : checkNode 10 5 reps base prev7 node7 := by decide +kernel

def prev8 := extend prev7 node7

-- R has order 5 and index 40 in its normalizer, with representatives 38 to 42.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def node8 : Node :=
  ⟨⟨[5987604321],[⟨0,[9876543210,5987604321,6598710432,7659821043,8765932104],[],[1,10,100,1000,10000]⟩]⟩,
   [5987643210,8697531420,6789523401,4321098765,8765943210,7968524130,6857913024,4012395678,6857902413,1234056789],
   b [b [b [b [b [b [b [b [b [b [old],b [up 3 2431086975 [10000100011110,1000010001100]]],b [b [10142],
     b [up 3 2341086975 [100001110,1000010001101]]],b [b [1201203],11152]],b [b [11152,1011053],144102,
     b [b [up 7 6789543210 [1000111,10]],144102]],b [b [141003,b [113132]],15112,100102],b [10102,10102,b [10102,
     b [up 7 8697543210 [1000011,10]]]]],140,140,140,100],b [b [b [b [b [up 4 1497358620 [100001010,100001101]],
     b [j 100011 2 [10,100,10]]],b [b [j 100001 2 [100,1101,10]],b [j 1001 5 [11,101,10]]],b [b [j 1011 5 [10,11,10]],
     1521213]],b [b [1521213,b [j 10001 7 [10,11001,10]]],b [b [108610864],b [j 10000101 4 [100,10,10]]],
     b [b [j 1010110111 2 [10,100,10]],1521213]],b [b [b [108610864],b [1831093]],1211523,1211523],b [1211523,1211523,
     b [1521213,b [j 1001 7 [11,100,10]]]]],b [102,b [1003,b [10861373,b [142]],b [10861373,b [142]]],b [1003,
     b [10861373,b [142]],108610374],b [1003,b [10861373,15210214],15211654]],1211523,1521213,1521213],140,140,140,
     100],b [b [b [b [b [13132,b [up 6 5679823410 [1101110,11]]],b [1481083,b [up 0 6987542310 [101011101110001,
     11100111]]],b [1801803,b [up 0 9687542310 [11110001110,101011100111]]]],b [b [b [10142],b [1691233]],144102,
     b [135132,144102]],b [1081083,b [1081843,1441003],100102],b [10102,10102,1481083]],140,140,140,100],
     b [b [b [b [b [1090192],b [j 101 4 [100,10,10]]],b [b [j 101 4 [100,10,10]],b [j 1001 5 [11,101,10]]],
     b [b [j 1011 5 [10,11,10]],b [j 10011 5 [10,100,10]]]],b [b [b [145912364],b [j 10001 4 [10,11001,10]]],
     b [b [j 1011 5 [10,11,10]],b [up 1 7694581320 [1101100101,1000100]]],b [b [167192],b [171833]]],
     b [b [b [j 1001 5 [11,10,10]],b [1071192]],b [b [j 10011 5 [10,100,10]],b [14591093]],b [b [j 10001 5 [10,11,10]],
     b [j 10011 4 [10,11,10]]]],b [b [b [j 1001011 5 [100,10,10]],b [134814304]],b [b [12712364],b [j 1001 5 [11,10,
     10]]],b [b [14591833],b [143192]]]],b [102,b [1003,b [1443,143132],b [1443,b [142]]],b [1003,b [1443,b [142]],
     b [1443,b [142]]],b [1003,b [1443,b [142]],b [1443,b [142]]]],b [102,102,b [1003,1003,b [1443,1443]],b [1003,1003,
     b [1443,1443]]],b [102,102,102,b [1003,1003,1003]],b [102,102,102,102]],140,140,140,100],b [1651653,15112,
     b [b [b [b [b [up 4 4973851620 [100001100,1011]],b [j 100011 4 [10,100,10]]],b [b [1881883],
     b [j 10001011101 1 [100,10,10]]],b [b [1881883],b [j 101 5 [100,10,10]]]],b [b [b [j 100011 4 [10,100,10]],
     b [j 10010101 4 [100,10,10]]],b [b [j 10001 4 [10,100,10]],b [j 10001 7 [11,111,10]]],b [b [j 1011 7 [11,111,10]],
     b [j 10111 4 [10,100,10]]]],b [b [b [j 100001 2 [10,111,10]],b [1091833]],b [b [j 100001 2 [100,10,10]],
     b [18811264]],b [18812814,b [j 100101 5 [100,10,10]]]],b [1881653,b [b [j 101 7 [10,111,10]],b [18811264]],
     b [18812814,b [j 1011 7 [10,100,10]]]]],18810884,b [102,102,b [1003,1003,b [1443,1443]],b [1003,1003,b [1443,
     1443]]],b [102,102,102,1881883],18810884],b [b [b [b [b [j 100011 4 [10,100,10]],b [j 10000101 4 [100,10,10]]],
     b [b [j 100001 2 [10,11,10]],b [1651883]],b [b [j 101 7 [100,10,10]],b [1651883]]],b [b [b [j 100001 2 [10,100,
     10]],b [j 1001011 2 [100,10,10]]],b [b [j 101 7 [100,10,10]],b [j 101 4 [100,10,10]]],b [b [j 1011 4 [10,11,10]],
     b [j 101 5 [100,10,10]]]],b [b [b [j 1001 4 [11,101,10]],b [j 100011 5 [10,100,10]]],b [16512814,
     b [j 10101111 2 [100,10,10]]],b [b [j 10101111 2 [11,10010,10]],b [16511264]]],b [1651653,b [16512814,
     b [1671473]],b [b [j 10000101 2 [100,10,10]],b [16511264]]]],16510884,b [102,102,b [1003,1003,b [1443,1443]],
     b [1003,1003,b [1443,1443]]],b [102,102,102,b [1003,1003,1003]],16510884],b [b [b [b [b [j 10111 4 [11,101,10]],
     b [183192]],b [b [j 100001 2 [100,10,10]],b [j 101 7 [10,100,10]]],b [b [12811883],b [12811883]]],
     b [b [b [j 101 7 [100,10,10]],b [j 1001 4 [11,101,10]]],b [b [14591713],b [j 10111 4 [10,100,10]]],
     b [b [j 1001 5 [11,101,10]],b [10711473]]],b [12811653,b [b [up 5 4391856720 [11101,10]],b [j 101 5 [100,10,10]]],
     b [b [j 101 7 [100,10,10]],b [1459172]]],b [b [b [j 10000101 2 [10,11001,10]],b [1831173]],b [128112814,
     b [128111264]],b [128112814,b [128111264]]]],128110884,b [102,102,b [1003,1003,b [1443,1443]],b [1003,1003,
     b [1443,1443]]],128110884,b [102,102,102,102]],b [b [b [b [b [170192],b [j 10001 4 [11,111,10]]],b [b [11261883],
     b [j 101011 5 [100,10,10]]],b [b [11261883],b [j 1001 7 [11,100,10]]]],b [b [b [j 101 4 [100,10,10]],
     b [j 101 5 [100,10,10]]],b [b [j 10001 4 [11,100,10]],b [up 1 5769841320 [100011110101,100110101110]]],
     b [b [10271713],b [j 10001 4 [11,100,10]]]],b [b [b [j 10000101 2 [100,10,10]],b [1701173]],b [b [j 101 5 [100,10,
     10]],b [112611264]],b [112612814,b [j 101 5 [100,10,10]]]],b [11261653,b [b [143012364],b [112611264]],
     b [112612814,b [1027172]]]],112610884,b [102,102,b [1003,1003,b [1443,1443]],b [1003,1003,b [1443,1443]]],b [102,
     102,102,11261883],112610884]],140,140,140,100],b [1121213,b [161162,b [b [b [b [17172,b [10351173]],
     b [b [j 10011 5 [10,1101,10]],b [1071192]],b [1071172,b [127192]]],b [b [b [1090192],
     b [up 2 5326798140 [1110001001,10000101111]]],1251523,b [1069172,b [171173]]],b [1251523,b [143172,1121213],
     b [b [up 1 6947583120 [111100011,100100101100]],1121213]],b [1251523,b [1121213,b [10361093]],1251523]],b [102,
     b [1003,143132,b [1931373,143132]],b [1003,b [1931373,b [142]],19310374],b [1003,1069132,b [1931373,127172]]],
     1121213,1251523,1121213],140,140,140,100],b [10161123,11112,b [b [b [b [b [1090192],b [j 10001 4 [10,11,10]]],
     b [b [j 10011 4 [100,10,10]],b [j 100101 5 [10,100,10]]],b [b [j 1001 4 [11,111,10]],b [127192]]],
     b [b [b [j 100001001 5 [11,110,10]],b [j 100001 5 [100,10,10]]],b [b [j 10011 2 [100,10,10]],1090172],
     b [b [1271713],b [j 101 4 [100,10,10]]]],b [b [b [1271173],b [10901173]],b [b [j 10001011 1 [11,1010100,10]],
     b [j 101 4 [100,10,10]]],b [b [109511274],b [1361473]]],b [b [b [j 100001 2 [10,100,10]],b [1361673]],
     b [b [10901713],b [109512744]],b [b [j 100101 2 [10,100,10]],127172]]],b [102,b [1003,b [1443,1090172],b [1443,
     b [142]]],b [1003,b [1443,b [142]],b [1443,b [142]]],b [1003,b [1443,b [142]],b [1443,127172]]],b [102,102,
     b [1003,1003,127132],b [1003,1003,b [1443,1443]]],b [102,102,102,b [1003,1003,1003]],b [102,102,102,102]],
     b [b [b [b [b [j 1001011 5 [100,10,10]],b [j 101 4 [100,10,10]]],b [b [1035192],b [up 1 6957813420 [10110110101,
     1000010001]]],b [b [167192],b [j 100011 4 [10,100,10]]]],b [b [b [1671173],b [10351173]],b [b [j 10001 4 [10,11,
     10]],b [j 10111 2 [11,101,10]]],b [b [j 1000101 5 [10,11,10]],b [j 10011 4 [10,100,10]]]],b [b [b [j 101 7 [100,
     10,10]],b [1091833]],b [b [j 1001 4 [11,10,10]],1035172],b [b [1671713],b [j 10111 2 [11,10,10]]]],
     b [b [b [157814594],b [j 1001 4 [11,111,10]]],b [b [j 100001 4 [10,100,10]],167172],b [b [10351713],
     b [j 1001 7 [10,100,10]]]]],b [102,b [1003,b [1443,b [142]],b [1443,b [142]]],b [1003,b [1443,1035172],b [1443,
     b [142]]],b [1003,b [1443,167172],b [1443,b [142]]]],b [102,102,b [1003,1003,b [1443,1443]],b [1003,1003,b [1443,
     1443]]],b [102,102,102,b [1003,1003,1003]],b [102,102,102,102]],b [b [b [b [b [11831273],b [1071192]],
     b [b [j 101 4 [100,10,10]],b [1069192]],b [b [1070192],b [j 1001 7 [10,100,10]]]],b [b [b [10701173],
     b [j 1001 4 [11,101,10]]],b [b [10691713],b [up 1 7569843120 [1000101011,10011011]]],b [b [11831713],1071172]],
     b [b [b [j 10111 4 [11,10,10]],b [11831593]],b [b [10711713],b [10701303]],b [b [107413484],1069172]],
     b [b [b [10691173],b [10711173]],b [b [143012364],b [up 2 1762958340 [11011010,1001111]]],b [b [10701953],
     b [1183172]]]],b [102,b [1003,b [1443,b [142]],b [1443,1071172]],b [1003,b [1443,b [142]],b [1443,1069172]],
     b [1003,b [1443,b [142]],b [1443,b [142]]]],b [102,102,b [1003,1003,b [1443,1443]],b [1003,1003,1069132]],b [102,
     102,102,b [1003,1003,1071132]],b [102,102,102,102]],b [b [b [b [b [17192],b [10361273]],b [b [1236192],
     b [j 10111 5 [11,110,10]]],b [b [j 101 4 [100,10,10]],b [143192]]],b [b [b [j 10011 5 [100,10,10]],b [12361173]],
     b [b [10361713],17172],b [b [1431713],b [108312744]]],b [b [b [1431173],b [171173]],b [b [j 101 5 [100,10,10]],
     b [1961473]],b [b [12361953],b [1036172]]],b [b [b [10831173],b [10361593]],b [b [171713],b [12361303]],
     b [b [19610714],143172]]],b [102,b [1003,b [1443,17172],b [1443,b [142]]],b [1003,b [1443,b [142]],b [1443,
     b [142]]],b [1003,b [1443,b [142]],b [1443,143172]]],b [102,102,b [1003,1003,143132],b [1003,1003,b [1443,1443]]],
     b [102,102,102,b [1003,1003,1003]],b [102,102,102,102]]],140,140,140,100],181653,b [15152,11152,111152,b [12122,
     12122,12122,169162,1132162,103162],b [12122,12122,12122,132162,1002122,103162],12691373,b [12122,12122,12122,
     120122,1200122,1132162]],140,140,140,100],150,110,110,b [112,150,110,110,1321653,150,110,110],140,140,110,100],
     120,150,110,110,130,130,130,110,100],
   b [b [b [b [b [b [b [b [b [b [e],b [e]],b [b [10142],b [e]],b [b [1201203],11152]],b [b [11152,1011053],144102,
     b [b [e],144102]],b [b [141003,b [113132]],15112,100102],b [10102,10102,b [10102,b [e]]]],140,140,140,100],
     b [b [b [b [b [e],b [e]],b [b [e],b [e]],b [b [e],1521213]],b [b [1521213,b [e]],b [b [108610864],b [e]],b [b [e],
     1521213]],b [b [b [108610864],b [1831093]],1211523,1211523],b [1211523,1211523,b [1521213,b [e]]]],b [102,b [1003,
     b [10861373,b [142]],b [10861373,b [142]]],b [1003,b [10861373,b [142]],108610374],b [1003,b [10861373,15210214],
     15211654]],1211523,1521213,1521213],140,140,140,100],b [b [b [b [b [13132,b [e]],b [1481083,b [e]],b [1801803,
     b [e]]],b [b [b [10142],b [1691233]],144102,b [135132,144102]],b [1081083,b [1081843,1441003],100102],b [10102,
     10102,1481083]],140,140,140,100],b [b [b [b [b [1090192],b [e]],b [b [e],b [e]],b [b [e],b [e]]],
     b [b [b [145912364],b [e]],b [b [e],b [e]],b [b [167192],b [171833]]],b [b [b [e],b [1071192]],b [b [e],
     b [14591093]],b [b [e],b [e]]],b [b [b [e],b [134814304]],b [b [12712364],b [e]],b [b [14591833],b [143192]]]],
     b [102,b [1003,b [1443,143132],b [1443,b [142]]],b [1003,b [1443,b [142]],b [1443,b [142]]],b [1003,b [1443,
     b [142]],b [1443,b [142]]]],b [102,102,b [1003,1003,b [1443,1443]],b [1003,1003,b [1443,1443]]],b [102,102,102,
     b [1003,1003,1003]],b [102,102,102,102]],140,140,140,100],b [1651653,15112,b [b [b [b [b [e],b [e]],
     b [b [1881883],b [e]],b [b [1881883],b [e]]],b [b [b [e],b [e]],b [b [e],b [e]],b [b [e],b [e]]],b [b [b [e],
     b [1091833]],b [b [e],b [18811264]],b [18812814,b [e]]],b [1881653,b [b [e],b [18811264]],b [18812814,b [e]]]],
     18810884,b [102,102,b [1003,1003,b [1443,1443]],b [1003,1003,b [1443,1443]]],b [102,102,102,1881883],18810884],
     b [b [b [b [b [e],b [e]],b [b [e],b [1651883]],b [b [e],b [1651883]]],b [b [b [e],b [e]],b [b [e],b [e]],b [b [e],
     b [e]]],b [b [b [e],b [e]],b [16512814,b [e]],b [b [e],b [16511264]]],b [1651653,b [16512814,b [1671473]],
     b [b [e],b [16511264]]]],16510884,b [102,102,b [1003,1003,b [1443,1443]],b [1003,1003,b [1443,1443]]],b [102,102,
     102,b [1003,1003,1003]],16510884],b [b [b [b [b [e],b [183192]],b [b [e],b [e]],b [b [12811883],b [12811883]]],
     b [b [b [e],b [e]],b [b [14591713],b [e]],b [b [e],b [10711473]]],b [12811653,b [b [e],b [e]],b [b [e],
     b [1459172]]],b [b [b [e],b [1831173]],b [128112814,b [128111264]],b [128112814,b [128111264]]]],128110884,b [102,
     102,b [1003,1003,b [1443,1443]],b [1003,1003,b [1443,1443]]],128110884,b [102,102,102,102]],
     b [b [b [b [b [170192],b [e]],b [b [11261883],b [e]],b [b [11261883],b [e]]],b [b [b [e],b [e]],b [b [e],b [e]],
     b [b [10271713],b [e]]],b [b [b [e],b [1701173]],b [b [e],b [112611264]],b [112612814,b [e]]],b [11261653,
     b [b [143012364],b [112611264]],b [112612814,b [1027172]]]],112610884,b [102,102,b [1003,1003,b [1443,1443]],
     b [1003,1003,b [1443,1443]]],b [102,102,102,11261883],112610884]],140,140,140,100],b [1121213,b [161162,
     b [b [b [b [17172,b [10351173]],b [b [e],b [1071192]],b [1071172,b [127192]]],b [b [b [1090192],b [e]],1251523,
     b [1069172,b [171173]]],b [1251523,b [143172,1121213],b [b [e],1121213]],b [1251523,b [1121213,b [10361093]],
     1251523]],b [102,b [1003,143132,b [1931373,143132]],b [1003,b [1931373,b [142]],19310374],b [1003,1069132,
     b [1931373,127172]]],1121213,1251523,1121213],140,140,140,100],b [10161123,11112,b [b [b [b [b [1090192],b [e]],
     b [b [e],b [e]],b [b [e],b [127192]]],b [b [b [e],b [e]],b [b [e],1090172],b [b [1271713],b [e]]],
     b [b [b [1271173],b [10901173]],b [b [e],b [e]],b [b [109511274],b [1361473]]],b [b [b [e],b [1361673]],
     b [b [10901713],b [109512744]],b [b [e],127172]]],b [102,b [1003,b [1443,1090172],b [1443,b [142]]],b [1003,
     b [1443,b [142]],b [1443,b [142]]],b [1003,b [1443,b [142]],b [1443,127172]]],b [102,102,b [1003,1003,127132],
     b [1003,1003,b [1443,1443]]],b [102,102,102,b [1003,1003,1003]],b [102,102,102,102]],b [b [b [b [b [e],b [e]],
     b [b [1035192],b [e]],b [b [167192],b [e]]],b [b [b [1671173],b [10351173]],b [b [e],b [e]],b [b [e],b [e]]],
     b [b [b [e],b [1091833]],b [b [e],1035172],b [b [1671713],b [e]]],b [b [b [157814594],b [e]],b [b [e],167172],
     b [b [10351713],b [e]]]],b [102,b [1003,b [1443,b [142]],b [1443,b [142]]],b [1003,b [1443,1035172],b [1443,
     b [142]]],b [1003,b [1443,167172],b [1443,b [142]]]],b [102,102,b [1003,1003,b [1443,1443]],b [1003,1003,b [1443,
     1443]]],b [102,102,102,b [1003,1003,1003]],b [102,102,102,102]],b [b [b [b [b [11831273],b [1071192]],b [b [e],
     b [1069192]],b [b [1070192],b [e]]],b [b [b [10701173],b [e]],b [b [10691713],b [e]],b [b [11831713],1071172]],
     b [b [b [e],b [11831593]],b [b [10711713],b [10701303]],b [b [107413484],1069172]],b [b [b [10691173],
     b [10711173]],b [b [143012364],b [e]],b [b [10701953],b [1183172]]]],b [102,b [1003,b [1443,b [142]],b [1443,
     1071172]],b [1003,b [1443,b [142]],b [1443,1069172]],b [1003,b [1443,b [142]],b [1443,b [142]]]],b [102,102,
     b [1003,1003,b [1443,1443]],b [1003,1003,1069132]],b [102,102,102,b [1003,1003,1071132]],b [102,102,102,102]],
     b [b [b [b [b [17192],b [10361273]],b [b [1236192],b [e]],b [b [e],b [143192]]],b [b [b [e],b [12361173]],
     b [b [10361713],17172],b [b [1431713],b [108312744]]],b [b [b [1431173],b [171173]],b [b [e],b [1961473]],
     b [b [12361953],b [1036172]]],b [b [b [10831173],b [10361593]],b [b [171713],b [12361303]],b [b [19610714],
     143172]]],b [102,b [1003,b [1443,17172],b [1443,b [142]]],b [1003,b [1443,b [142]],b [1443,b [142]]],b [1003,
     b [1443,b [142]],b [1443,143172]]],b [102,102,b [1003,1003,143132],b [1003,1003,b [1443,1443]]],b [102,102,102,
     b [1003,1003,1003]],b [102,102,102,102]]],140,140,140,100],181653,b [15152,11152,111152,b [12122,12122,12122,
     169162,1132162,103162],b [12122,12122,12122,132162,1002122,103162],12691373,b [12122,12122,12122,120122,1200122,
     1132162]],140,140,140,100],150,110,110,b [112,150,110,110,1321653,150,110,110],140,140,110,100],120,150,110,110,
     130,130,130,110,100],
   ⟨[432198765,8697531420],[110001101,11,10011011101,1001010110,100101011,1111,110011,1011101011,10110100,100110],
     [9876543210,5987643210,6598743210,7659843210,8765943210,8697531420,9758631420,5869731420,6975831420,7586931420,
     7968524130,8579624130,9685724130,5796824130,6857924130,6789512340,7895612340,8956712340,9567812340,5678912340,
     4321098765,432198765,1043298765,2104398765,3210498765,3142086975,4203186975,314286975,1420386975,2031486975,
     2413079685,3024179685,4130279685,241379685,1302479685,1234067895,2340167895,3401267895,4012367895,123467895],[[21,
     22,23,24,20,26,27,28,29,25,31,32,33,34,30,36,37,38,39,35,4,0,1,2,3,9,5,6,7,8,14,10,11,12,13,19,15,16,17,18],[5,7,
     9,6,8,15,17,19,16,18,0,2,4,1,3,10,12,14,11,13,25,27,29,26,28,35,37,39,36,38,20,22,24,21,23,30,32,34,31,33]]⟩,
   [
 ⟨[4321098765,8697531420],mark 38,[0,103,103,103,1003,0,100032,100023,100023,100023,0,1023,1032,1023,1023,0,10101,
     10101,10101,10101,0,1013,1013,1013,10001,0,10022,10022,10022,10022,0,10022,10022,10022,10022,0,100,100,100,100]⟩,
 ⟨[4321098765,6789512340],mark 39,[0,103,103,103,1003,m 0 1 [11,10],10023,10032,10023,10023,m 0 1 [11,102],10023,10023,
     10023,10032,0,1032,1023,1023,1023,0,1013,1013,1013,10001,m 0 1 [11,101],1002,1002,1002,1002,m 0 1 [11,1012],1002,
     1002,1002,1002,0,100,100,100,100]⟩,
 ⟨[3142086975],mark 40,[0,102,102,102,1002,m 0 1 [10001,10],10101,10101,10101,10101,m 0 1 [101,1000],100112,100112,
     100112,100121,0,10121,10112,10112,10112,m 0 1 [10,101],1011011,1011011,1011011,1011011,0,10011,10011,10011,10011,
     0,1012,1021,1012,1012,m 0 1 [1011,10111],100,100,100,100]⟩,
 ⟨[4321098765],mark 41,[0,102,102,102,1002,m 0 1 [11,10],1000101,1000101,1000101,1000101,m 0 1 [11,1000],1000101,
     1000101,1000101,1000101,m 1 1 [11,10],10101,10101,10101,10101,0,1012,1012,1012,10001,m 0 1 [11,101],1000101,
     1000101,1000101,1000101,m 0 1 [11,10001],1000101,1000101,1000101,1000101,m 1 1 [11,101],100,100,100,100]⟩,
 ⟨[1234067895],mark 42,[0,102,102,102,1002,m 0 1 [1001,10],m 0 10 [10021,10],m 0 18 [10102,102],m 0 110 [100122,10],
     m 0 14 [10012,10],m 0 1 [1001,1000],m 0 110 [10102,1000],m 0 10 [10021,1000],m 0 14 [10012,1000],m 0 18 [100221,
     10002],m 1 1 [101,10],m 1 100 [10221,10],m 1 14 [1012,10],m 1 10 [1021,10],m 1 110 [10122,10],m 1 1 [10,101],
     m 1 110 [1022,101],m 1 10 [10121,101],m 1 14 [102,101],m 1 18 [10222,1210],m 0 1 [1001,10001],m 0 18 [10021,
     10100],m 0 14 [10102,11000],m 0 10 [100122,11000],m 0 108 [10012,10010],m 0 1 [1001,101],m 0 14 [10102,101],
     m 0 110 [10021,101],m 0 18 [10012,1012],m 0 10 [100221,101],0,100,100,100,100]⟩,
 ⟨[],reach 0 5 [0,1,2,3,4],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,m 3 1 [10],m 3 108 [1011],m 3 10 [100000],
     m 3 14 [101],m 3 18 [10111],m 2 1 [10],m 2 186 [10],m 2 14 [101],m 2 126 [10],m 2 138 [10],m 2 1 [1000],
     m 2 14 [10010],m 2 108 [11000],m 2 18 [1000],m 2 10 [11000],m 4 1 [10],100,100,100,100]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verify8 : checkNode 10 5 reps base prev8 node8 := by decide +kernel

def prev9 := extend prev8 node8

set_option maxHeartbeats 1000000 in
theorem value : a 10 = 45 := by
  let : Fact (10 ≤ 10) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h0 : Known 10 reps prev0 := initial _ _
  have h1 : Known 10 reps prev1 := add_node validBook validBase h0 verify0
  have h2 : Known 10 reps prev2 := add_node validBook validBase h1 verify1
  have h3 : Known 10 reps prev3 := add_node validBook validBase h2 verify2
  have h4 : Known 10 reps prev4 := add_node validBook validBase h3 verify3
  have h5 : Known 10 reps prev5 := add_node validBook validBase h4 verify4
  have h6 : Known 10 reps prev6 := add_node validBook validBase h5 verify5
  have h7 : Known 10 reps prev7 := add_node validBook validBase h6 verify6
  have h8 : Known 10 reps prev8 := add_node validBook validBase h7 verify7
  have h9 : Known 10 reps prev9 := add_node validBook validBase h8 verify8
  exact classify (n := 10) (p := 5) (ds := reps) (s := base) (prev := prev9)
    (by decide) (by decide) (Or.inr (by decide)) validBook validBase h9
    (List.mem_append_right _ List.mem_cons_self)

end D10

end SmallPerm

theorem OMA.solution : OMA.R_oeis_a002106_R1.H3 := by
  exact ⟨SmallPerm.D6.value, SmallPerm.D8.value, SmallPerm.D9.value, SmallPerm.D10.value⟩
