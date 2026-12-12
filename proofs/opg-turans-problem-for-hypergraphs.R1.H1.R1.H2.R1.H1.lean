import OMAReductions.R_opg_turans_problem_for_hypergraphs_R1_H1_R1_H2_R1

/-!
# The tetrahedron bound on ten vertices

Suppose there are 76 triples. Two vertices have degree 22. Deleting either
one leaves a regular family of 54 triples on nine vertices. Deleting both
leaves 36 triples on eight vertices and two links of size 18. Their common
neighbourhood as a pair has size four.

We generate the possible families of size 36 by adjoining one vertex at a
time to a smaller extremal family. Each addition satisfies degree bounds
and a missing pair condition on each old triple. A checked branching
certificate gives six possible forms on eight vertices. Each form either
admits no such link or forces a single link meeting every four element
set. In the latter case both links contain a common pair inside the common
neighbourhood. This supplies the forbidden tetrahedron.

The strategy uses the degree observations and suggested common deletion
in notes 2254963 and 2266831 by @AscentSB. All classifications and
extension certificates are verified below.

Credit to @thehalvo.
-/

/-! ## Binary encodings of finite sets and their cardinality tests -/

namespace TetraBound

open Finset

def bits (n : ℕ) : Finset ℕ := n.bitIndices.toFinset

lemma bits_mem {i n : ℕ} : i ∈ bits n ↔ n.testBit i = true := by
  simp [bits]

lemma bits_ext {x y : ℕ} (h : bits x = bits y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [← bits_mem, h]

lemma bits_zero : bits 0 = ∅ := by simp [bits]

lemma bits_one (i : ℕ) : bits (2^i) = {i} := by simp [bits]

lemma bits_cap (x y : ℕ) : bits (x &&& y) = bits x ∩ bits y := by
  ext i
  simp [bits_mem, Nat.testBit_and]

lemma bits_cup (x y : ℕ) : bits (x ||| y) = bits x ∪ bits y := by
  ext i
  simp [bits_mem, Nat.testBit_or]

def diff (x y : ℕ) : ℕ := x &&& (x ^^^ y)

lemma bits_diff (x y : ℕ) : bits (diff x y) = bits x \ bits y := by
  ext i
  simp only [diff, mem_sdiff, bits_mem, Nat.testBit_and, Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> decide

lemma bits_size (x : ℕ) : (bits x).card = x.bitIndices.length :=
  List.toFinset_card_of_nodup Nat.bitIndices_nodup

lemma wipe_size (n : ℕ) : (bits (n &&& (n - 1))).card = (bits n).card - 1 := by
  simp only [bits_size]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with hn | hn
    · obtain ⟨k, hk⟩ := hn
      rw [← two_mul] at hk
      subst n
      cases k with
      | zero => rfl
      | succ k =>
        have hw : (2*(k+1) &&& (2*(k+1) - 1)) = 2*((k+1) &&& k) := by
          apply Nat.eq_of_testBit_eq
          rintro (_|i)
          · simp [Nat.testBit_zero]
          · simp only [Nat.testBit_and]; simp only [Nat.testBit_succ, Nat.testBit_and, show (2*(k+1)-1)/2 = k by omega,
              show 2*(k+1)/2 = k+1 by omega, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
        rw [hw, Nat.bitIndices_two_mul, Nat.bitIndices_two_mul, List.length_map,
          List.length_map]
        exact ih (k+1) (by omega)
    · obtain ⟨k, rfl⟩ := hn
      have hw : (2*k+1 &&& (2*k+1 - 1)) = 2*k := by
        apply Nat.eq_of_testBit_eq
        rintro (_|i)
        · simp [Nat.testBit_zero]
        · simp only [Nat.testBit_and]; simp only [Nat.testBit_succ, show (2*k+1)/2 = k by omega,
            show (2*k+1-1)/2 = k by omega, show 2*k/2 = k by omega, Bool.and_self]
      rw [hw, Nat.bitIndices_two_mul_add_one, Nat.bitIndices_two_mul]
      simp

def many : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, n => n != 0 && many k (n &&& (n-1))

lemma many_iff (k n : ℕ) : many k n = true ↔ k ≤ (bits n).card := by
  induction k generalizing n with
  | zero => simp [many]
  | succ k ih =>
    simp only [many, Bool.and_eq_true, bne_iff_ne, ih, wipe_size]
    have hn : (bits n).card = 0 ↔ n = 0 := by
      rw [card_eq_zero]
      exact ⟨fun h => bits_ext (h.trans bits_zero.symm), fun h => h ▸ bits_zero⟩
    omega

end TetraBound

/-! ## A verifier for branching proofs with cardinality constraints -/

namespace TetraBound

open Finset

/-- A rule bounds the number of chosen or rejected points in a mask. -/
structure Rule where
  chosen : Bool
  mask : ℕ
  cap : ℕ

def Holds (z : Finset ℕ) (r : Rule) : Prop :=
  (if r.chosen then bits r.mask ∩ z else bits r.mask \ z).card ≤ r.cap

def Compatible (z : Finset ℕ) (yes no : ℕ) : Prop :=
  bits yes ⊆ z ∧ Disjoint (bits no) z

def Rule.known (r : Rule) (y n : ℕ) : ℕ := if r.chosen then y else n

def Rule.addYes (r : Rule) (y n : ℕ) : ℕ :=
  if r.chosen then y else y ||| diff r.mask n

def Rule.addNo (r : Rule) (y n : ℕ) : ℕ :=
  if r.chosen then n ||| diff r.mask y else n

lemma propagate {z : Finset ℕ} {r : Rule} {y n : ℕ}
    (h : Compatible z y n) (hr : Holds z r)
    (hs : many r.cap (r.mask &&& r.known y n) = true) :
    many (r.cap+1) (r.mask &&& r.known y n) = false ∧
    Compatible z (r.addYes y n) (r.addNo y n) := by
  rw [many_iff, bits_cap] at hs
  rw [← Bool.not_eq_true, many_iff, bits_cap]
  rcases h with ⟨hy,hn⟩
  cases hrule : r.chosen
  · simp only [Holds, Rule.known, Rule.addYes, Rule.addNo, hrule, Bool.false_eq_true,
      if_false, Compatible, bits_cup, bits_diff] at hs hr ⊢
    have hsub : bits r.mask ∩ bits n ⊆ bits r.mask \ z := by
      intro i hi
      exact mem_sdiff.mpr ⟨(mem_inter.mp hi).1, disjoint_left.mp hn (mem_inter.mp hi).2⟩
    have he := eq_of_subset_of_card_le hsub (hr.trans hs)
    refine ⟨?_, union_subset hy ?_, hn⟩
    · rw [he]
      omega
    · intro i hi
      by_contra hbad
      have ht : i ∈ bits r.mask \ z := mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,hbad⟩
      rw [← he] at ht
      exact (mem_sdiff.mp hi).2 (mem_inter.mp ht).2
  · simp only [Holds, Rule.known, Rule.addYes, Rule.addNo, hrule, if_true,
      Compatible, bits_cup, bits_diff] at hs hr ⊢
    have hsub : bits r.mask ∩ bits y ⊆ bits r.mask ∩ z :=
      inter_subset_inter (Subset.refl _) hy
    have he := eq_of_subset_of_card_le hsub (hr.trans hs)
    refine ⟨?_,hy,disjoint_union_left.mpr ⟨hn, disjoint_left.mpr ?_⟩⟩
    · rw [he]
      omega
    · intro i hi hz
      have ht : i ∈ bits r.mask ∩ z := mem_inter.mpr ⟨(mem_sdiff.mp hi).1,hz⟩
      rw [← he] at ht
      exact (mem_sdiff.mp hi).2 (mem_inter.mp ht).2

/-- Read the certificate in base 1024. A rule either fails immediately or
forces the remaining entries of its mask. The other instructions close a
branch with a listed outcome or split on a single undecided point. -/
def verify (rs : List Rule) (out : List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | k+1, y, n, w =>
    let j := w % 1024
    let t := w / 1024
    if j = 0 then (y &&& n) != 0
    else if j < 65 then
      match rs[j-1]? with
      | none => false
      | some r =>
        many r.cap (r.mask &&& r.known y n) &&
          (many (r.cap+1) (r.mask &&& r.known y n) ||
            verify rs out k (r.addYes y n) (r.addNo y n) t)
    else if j < 128 then
      match out[j-65]? with
      | none => false
      | some a => (a &&& y) == a
    else
      let p := 2^(j-128)
      let u := t / 4096
      let scale := 1024^(t % 4096)
      verify rs out k (y ||| p) n (u % scale) &&
        verify rs out k y (n ||| p) (u / scale)

lemma verify_sound {rs : List Rule} {out : List ℕ} {z : Finset ℕ}
    (hr : ∀ r ∈ rs, Holds z r) {k y n w : ℕ}
    (h : verify rs out k y n w = true) (hc : Compatible z y n) :
    ∃ a ∈ out, bits a ⊆ z := by
  induction k generalizing y n w with
  | zero => simp [verify] at h
  | succ k ih =>
    rw [verify] at h
    dsimp only at h
    split at h
    · have he : y &&& n = 0 := bits_ext (by
        rw [bits_cap, bits_zero, ← disjoint_iff_inter_eq_empty]
        exact (hc.2.mono_right hc.1).symm)
      simp [he] at h
    split at h
    · split at h
      · contradiction
      next r hrule =>
        rw [Bool.and_eq_true] at h
        obtain ⟨hs, hrest⟩ := h
        obtain ⟨hno,hc'⟩ := propagate hc (hr r (List.mem_of_getElem? hrule)) hs
        rw [hno, Bool.false_or] at hrest
        exact ih hrest hc'
    split at h
    · split at h
      · contradiction
      next a ha =>
        refine ⟨a, List.mem_of_getElem? ha, Subset.trans ?_ hc.1⟩
        have he := congrArg bits (beq_iff_eq.mp h)
        rw [bits_cap] at he
        exact inter_eq_left.mp he
    rw [Bool.and_eq_true] at h
    obtain ⟨hl,hright⟩ := h
    by_cases hi : w % 1024 - 128 ∈ z
    · apply ih hl
      exact ⟨by rw [bits_cup, bits_one]; exact union_subset hc.1 (singleton_subset_iff.mpr hi),
        hc.2⟩
    · apply ih hright
      refine ⟨hc.1, ?_⟩
      rw [bits_cup, bits_one, disjoint_union_left, disjoint_singleton_left]
      exact ⟨hc.2,hi⟩

end TetraBound

/-! ## The rule list for a proposed link and validity of face masks

A vertex subset has code equal to the sum of the corresponding powers of
two. In a link mask, bit p records whether the vertex pair with code p is
present. The first two rules set the link size. One rule per vertex then
limits its missing degree. The last group forbids completing a tetrahedron.
-/

namespace TetraBound

open Finset

def pack : List ℕ → ℕ
  | [] => 0
  | i::l => 2^i ||| pack l

lemma bits_pack (l : List ℕ) : bits (pack l) = l.toFinset := by
  induction l with
  | nil => simp [pack, bits_zero]
  | cons i l h => simp [pack, bits_cup, bits_one, h]

def below (i j : ℕ) : Bool := (i &&& j) == i

lemma below_iff (i j : ℕ) : below i j = true ↔ bits i ⊆ bits j := by
  unfold below
  rw [beq_iff_eq, ← inter_eq_left, ← bits_cap]
  exact ⟨fun h => congrArg bits h, bits_ext⟩

def row (P : List ℕ) (i : ℕ) := P.filter (fun p => p.testBit i)

def shadow (P : List ℕ) (a : ℕ) := P.filter (fun p => below p a)

def rules (k t : ℕ) (P G : List ℕ) : List Rule :=
  [⟨false,pack P,P.length - t⟩,⟨true,pack P,t⟩] ++
    (List.range k).map (fun i => ⟨false,pack (row P i),k-1+(row G i).length-t⟩) ++
    G.map (fun a => ⟨true,pack (shadow P a),2⟩)

def valid (k d : ℕ) (L : List ℕ) : Bool :=
  decide L.Nodup && L.all (fun a => (a < 2^k) && many d a && !many (d+1) a)

def full (k d : ℕ) (L : List ℕ) : Bool :=
  valid k d L && L.length == k.choose d

lemma valid_sub {k d : ℕ} {L : List ℕ} (h : valid k d L = true) :
    L.Nodup ∧ ∀ a ∈ L, bits a ∈ (range k).powersetCard d := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, many_iff,
    Bool.not_eq_true', ← Bool.not_eq_true] at h
  refine ⟨h.1,fun a ha => mem_powersetCard.mpr ?_⟩
  obtain ⟨⟨ha',h₁⟩,h₂⟩ := h.2 a ha
  refine ⟨?_,by omega⟩
  intro i hi
  rw [mem_range]
  by_contra! hi'
  have hlt : a < 2^i := lt_of_lt_of_le ha' (Nat.pow_le_pow_right (by decide) hi')
  rw [bits_mem, Nat.testBit_lt_two_pow hlt] at hi
  contradiction

end TetraBound

/-! ## Deletion averaging and labelled extremal families -/

namespace TetraBound

open Finset

abbrev V := Fin 10
abbrev Board := Finset V
abbrev Fam := Finset Board

structure Clean (B : Board) (F : Fam) : Prop where
  size : ∀ e ∈ F, e ⊆ B ∧ e.card = 3
  avoid : ∀ K : Board, K.card = 4 → ¬ K.powersetCard 3 ⊆ F

def Bound (k c : ℕ) := ∀ B : Board, ∀ F : Fam, B.card = k → Clean B F → F.card ≤ c

def cut (y : V) (F : Fam) := F.filter (fun a => y ∉ a)

def deg (y : V) (F : Fam) := (F.filter (fun a => y ∈ a)).card

variable {B : Board} {F : Fam} {k c d : ℕ} {y : V}

lemma split_card (x : V) (E : Fam) : deg x E + (cut x E).card = E.card :=
  card_filter_add_card_filter_not (fun a => x ∈ a)

lemma Clean.cut_clean (h : Clean B F) (x : V) : Clean (B.erase x) (cut x F) := by
  refine ⟨?_, fun K ha hb => h.avoid K ha (hb.trans (filter_subset _ _))⟩
  intro a ha
  obtain ⟨hm,hn⟩ := mem_filter.mp ha
  have hs := h.size a hm
  exact ⟨fun i hi => mem_erase.mpr ⟨fun e => hn (e ▸ hi),hs.1 hi⟩,hs.2⟩

lemma Clean.total (h : Clean B F) : ∑ x ∈ B, deg x F = F.card * 3 := by
  simp only [deg, card_filter]
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl (g := fun _ => 3) ?_) (by simp)
  intro a ha
  have hs := h.size a ha
  rw [← card_filter, show B.filter (fun x => x ∈ a) = a by ext x; simp; exact fun h => hs.1 h]
  exact hs.2

lemma Bound.min_deg (b : Bound k c) (h : Clean B F) (hb : B.card = k+1)
    (hf : F.card = c+d) {x : V} (hx : x ∈ B) : d ≤ deg x F := by
  have hc := b (B.erase x) (cut x F) (by rw [card_erase_of_mem hx,hb]; omega)
    (h.cut_clean x)
  have := split_card x F
  omega

lemma Bound.average (b : Bound k c) (q : ℕ)
    (hq : (k+1)*((q+1)-c) > 3*(q+1)) : Bound (k+1) q := by
  intro A G ha hg
  by_contra! hbad
  obtain ⟨E,hes,he⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hbad)
  have hE : Clean A E := ⟨fun e h => hg.size e (hes h),
    fun K h ht => hg.avoid K h (ht.trans hes)⟩
  have hav : ∑ _x ∈ A, (q+1-c) ≤ ∑ x ∈ A, deg x E := by
    apply sum_le_sum
    intro x hx
    have hh := b (A.erase x) (cut x E) (by rw [card_erase_of_mem hx,ha]; omega)
      (hE.cut_clean x)
    have := split_card x E
    omega
  rw [hE.total,he,sum_const,Nat.nsmul_eq_mul,ha,mul_comm _ 3] at hav
  exact hq.not_ge hav

lemma Bound.tight (b : Bound k c) (h : Clean B F) (hb : B.card = k+1)
    (hf : F.card = c+d) (hnum : 3*(c+d) < (k+1)*(d+1)) :
    ∃ x ∈ B, (cut x F).card = c := by
  by_contra! hbad
  have hav : ∑ _x ∈ B, (d+1) ≤ ∑ x ∈ B, deg x F := by
    apply sum_le_sum
    intro x hx
    have := split_card x F
    have := b.min_deg h hb hf hx
    specialize hbad x hx
    omega
  rw [h.total,hf,sum_const,Nat.nsmul_eq_mul,hb,mul_comm (c+d)] at hav
  exact hnum.not_ge hav

def pic (f : ℕ → V) (a : ℕ) : Board := (bits a).image f

def draw (f : ℕ → V) (G : List ℕ) : Fam := G.toFinset.image (pic f)

structure Form (k : ℕ) (G : List ℕ) (B : Board) (F : Fam) (f : ℕ → V) : Prop where
  legal : valid k 3 G = true
  board : (range k).image f = B
  inj : Set.InjOn f ↑(range k)
  edges : draw f G = F

def Classified (k c : ℕ) (gs : List (List ℕ)) : Prop :=
  ∀ B : Board, ∀ F : Fam, B.card = k → Clean B F → F.card = c →
    ∃ G ∈ gs, ∃ f, Form k G B F f

variable {G P : List ℕ} {f : ℕ → V}

lemma Form.size (s : Form k G B F f) : B.card = k := by
  rw [← s.board,card_image_iff.mpr s.inj,card_range]

lemma Form.inside (s : Form k G B F f) {a : ℕ} (ha : bits a ⊆ range k) :
    pic f a ⊆ B := by rw [← s.board]; exact image_subset_image ha

lemma Form.pic_inj (s : Form k G B F f) {a b : ℕ}
    (ha : bits a ⊆ range k) (hb : bits b ⊆ range k)
    (he : pic f a = pic f b) : a = b :=
  bits_ext ((image_eq_image_iff_of_injOn s.inj ha hb).mp he)

lemma Form.card (s : Form k G B F f) : F.card = G.length := by
  obtain ⟨hn,hg⟩ := valid_sub s.legal
  rw [← s.edges, draw, card_image_iff.mpr ?_, List.toFinset_card_of_nodup hn]
  intro a ha b hb
  exact s.pic_inj
    (mem_powersetCard.mp (hg a (List.mem_toFinset.mp ha))).1
    (mem_powersetCard.mp (hg b (List.mem_toFinset.mp hb))).1

lemma Form.cover (s : Form k G B F f) (hp : full k d P = true) :
    P.toFinset.image (pic f) = B.powersetCard d := by
  simp only [full,Bool.and_eq_true,beq_iff_eq] at hp
  obtain ⟨hn,hp'⟩ := valid_sub hp.1
  have ht (a : ℕ) (ha : a ∈ P.toFinset) :=
    mem_powersetCard.mp (hp' a (List.mem_toFinset.mp ha))
  apply eq_of_subset_of_card_le
  · intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨hs,hc⟩ := ht a ha
    refine mem_powersetCard.mpr ⟨s.inside hs,?_⟩
    rw [pic,card_image_iff.mpr (s.inj.mono (coe_subset.mpr hs)),hc]
  · rw [card_powersetCard,s.size,card_image_iff.mpr ?_,List.toFinset_card_of_nodup hn,hp.2]
    intro a ha b hb
    exact s.pic_inj (ht a ha).1 (ht b hb).1

end TetraBound

/-! ## Decomposing a family into the old board and the new link -/

namespace TetraBound

open Finset

def anchored (f : ℕ → V) (y : V) (p : ℕ) := insert y (pic f p)

def link (f : ℕ → V) (P : List ℕ) (y : V) (F : Fam) : Finset ℕ :=
  P.toFinset.filter (fun p => anchored f y p ∈ F)

def goodPairs (k : ℕ) (P : List ℕ) : Bool :=
  full k 2 P && (List.range k).all (fun i => (row P i).length == k-1)

structure Ext (k t : ℕ) (G P : List ℕ) (B : Board) (F : Fam)
    (f : ℕ → V) (y : V) : Prop where
  clean : Clean (insert y B) F
  fresh : y ∉ B
  old : Form k G B (cut y F) f
  mindeg : ∀ x ∈ B, t ≤ deg x F
  diffcard : F.card = (cut y F).card + t
  pairs : goodPairs k P = true

namespace Ext

variable {k t : ℕ} {G P : List ℕ} {B : Board} {F : Fam}
    {f : ℕ → V} {y : V}

lemma fullP (s : Ext k t G P B F f y) : full k 2 P = true := by
  have h := s.pairs
  rw [goodPairs,Bool.and_eq_true] at h
  exact h.1

lemma pairSub (s : Ext k t G P B F f y) {p : ℕ} (hp : p ∈ P.toFinset) : bits p ⊆ range k := by
  have hh := s.fullP
  rw [full,Bool.and_eq_true] at hh
  exact (mem_powersetCard.mp ((valid_sub hh.1).2 p (List.mem_toFinset.mp hp))).1

lemma oldSub (s : Ext k t G P B F f y) {a : ℕ} (ha : a ∈ G.toFinset) : bits a ⊆ range k :=
  (mem_powersetCard.mp ((valid_sub s.old.legal).2 a (List.mem_toFinset.mp ha))).1

lemma decompose (s : Ext k t G P B F f y) : F = cut y F ∪ (link f P y F).image (anchored f y) := by
  ext e
  constructor
  · intro he
    by_cases hy : y ∈ e
    · have ht : e.erase y ∈ B.powersetCard 2 := by
        obtain ⟨hs,hc⟩ := s.clean.size e he
        apply mem_powersetCard.mpr
        refine ⟨?_,by rw [card_erase_of_mem hy,hc]⟩
        intro x hx
        obtain ⟨hne,hm⟩ := mem_erase.mp hx
        exact (mem_insert.mp (hs hm)).resolve_left hne
      rw [← s.old.cover s.fullP] at ht
      obtain ⟨p,hp,hpic⟩ := mem_image.mp ht
      have heq : anchored f y p = e := by rw [anchored,hpic,insert_erase hy]
      exact mem_union_right _ (mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,heq.symm ▸ he⟩,heq⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨he,hy⟩)
  · intro he
    rcases mem_union.mp he with h | h
    · exact (mem_filter.mp h).1
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hp).2

lemma linkCard (s : Ext k t G P B F f y) : (link f P y F).card = t := by
  have hd : Disjoint (cut y F) ((link f P y F).image (anchored f y)) := by
    apply disjoint_left.mpr
    intro e he hm
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
    exact (mem_filter.mp he).2 (mem_insert_self _ _)
  have hi : Set.InjOn (anchored f y) ↑(link f P y F) := by
    intro a ha b hb h
    have hs := s.pairSub (mem_filter.mp ha).1
    have ht := s.pairSub (mem_filter.mp hb).1
    apply s.old.pic_inj hs ht
    have hh := congrArg (fun e : Board => e.erase y) h
    have hy : y ∉ pic f a := fun h => s.fresh (s.old.inside hs h)
    have hz : y ∉ pic f b := fun h => s.fresh (s.old.inside ht h)
    simpa only [anchored,erase_insert hy,erase_insert hz] using hh
  have hc := congrArg Finset.card s.decompose
  rw [card_union_of_disjoint hd,card_image_iff.mpr hi] at hc
  have := s.diffcard
  omega

end Ext

end TetraBound

/-! ## A link omits a pair of each old triple and satisfies the degree bounds -/

namespace TetraBound

open Finset

lemma Clean.block {F : Fam} {B E : Board} {y : V} (h : Clean B F)
    (he : E ∈ F) (hy : y ∉ E) :
    ∃ p ∈ E.powersetCard 2, insert y p ∉ F := by
  by_contra! hbad
  have hc := (h.size E he).2
  apply h.avoid (insert y E) (by rw [card_insert_of_notMem hy,hc])
  intro a ha
  obtain ⟨hs,hsz⟩ := mem_powersetCard.mp ha
  by_cases ht : y ∈ a
  · have hm : a.erase y ∈ E.powersetCard 2 := by
      refine mem_powersetCard.mpr ⟨?_,by rw [card_erase_of_mem ht,hsz]⟩
      intro i hi
      exact (mem_insert.mp (hs (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
    exact insert_erase ht ▸ hbad (a.erase y) hm
  · have hsub : a ⊆ E := by
      intro i hi
      exact (mem_insert.mp (hs hi)).resolve_left (fun e => ht (e ▸ hi))
    exact eq_of_subset_of_card_le hsub (hc.trans hsz.symm).le ▸ he

namespace Ext

variable {k t : ℕ} {G P : List ℕ} {B : Board} {F : Fam}
    {f : ℕ → V} {y : V}

lemma triangle (s : Ext k t G P B F f y) {a : ℕ} (ha : a ∈ G) :
    ((shadow P a).toFinset ∩ link f P y F).card ≤ 2 := by
  have hold : pic f a ∈ cut y F := by
    rw [← s.old.edges]
    exact mem_image_of_mem _ (List.mem_toFinset.mpr ha)
  obtain ⟨he,hy⟩ := mem_filter.mp hold
  obtain ⟨p,hp,hno⟩ := s.clean.block he hy
  let S := (shadow P a).toFinset ∩ link f P y F
  have hsub : S.image (pic f) ⊆ (pic f a).powersetCard 2 := by
    intro E hE
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hE
    obtain ⟨hP,hM⟩ := List.mem_filter.mp (List.mem_toFinset.mp (mem_inter.mp hb).1)
    have hm : pic f b ∈ B.powersetCard 2 := by
      rw [← s.old.cover s.fullP]
      exact mem_image_of_mem _ (List.mem_toFinset.mpr hP)
    exact mem_powersetCard.mpr
      ⟨image_subset_image ((below_iff b a).mp hM),(mem_powersetCard.mp hm).2⟩
  have hnot : p ∉ S.image (pic f) := by
    intro hm
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hm
    exact hno (mem_filter.mp (mem_inter.mp hb).2).2
  have hlt := card_lt_card (ssubset_iff_of_subset hsub |>.mpr ⟨p,hp,hnot⟩)
  have hsub' : S ⊆ P.toFinset := inter_subset_right.trans (filter_subset _ _)
  have hi : Set.InjOn (pic f) ↑S :=
    fun _ ha _ hb => s.old.pic_inj (s.pairSub (hsub' ha)) (s.pairSub (hsub' hb))
  rw [card_image_iff.mpr hi,card_powersetCard,(s.clean.size _ he).2] at hlt
  exact Nat.le_of_lt_succ hlt

lemma rowCap (s : Ext k t G P B F f y) {i : ℕ} (hi : i < k) :
    ((row P i).toFinset \ link f P y F).card ≤ k-1+(row G i).length-t := by
  have hi' : i ∈ range k := mem_range.mpr hi
  have hx : f i ∈ B := s.old.board ▸ mem_image_of_mem f hi'
  have hne : f i ≠ y := fun h => s.fresh (h ▸ hx)
  have hrow {a : ℕ} {L : List ℕ} (ha : a ∈ L.toFinset) (hs : bits a ⊆ range k)
      (hm : f i ∈ pic f a) : a ∈ (row L i).toFinset := by
    obtain ⟨j,hj,he⟩ := mem_image.mp hm
    have heq : j = i := s.old.inj (hs hj) hi' he
    subst j
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp ha,bits_mem.mp hj⟩)
  have hsub : F.filter (fun e => f i ∈ e) ⊆
      draw f (row G i) ∪
      ((row P i).toFinset ∩ link f P y F).image (anchored f y) := by
    intro e he
    obtain ⟨hm,hiE⟩ := mem_filter.mp he
    rw [s.decompose] at hm
    rcases mem_union.mp hm with h | h
    · rw [← s.old.edges] at h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact mem_union_left _ (mem_image_of_mem _ (hrow ha (s.oldSub ha) hiE))
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      have hp := (mem_filter.mp ha).1
      exact mem_union_right _ (mem_image_of_mem _
        (mem_inter.mpr ⟨hrow hp (s.pairSub hp) ((mem_insert.mp hiE).resolve_left hne),ha⟩))
  have hdeg := (s.mindeg _ hx).trans ((card_le_card hsub).trans (card_union_le _ _))
  have hle : (draw f (row G i)).card ≤ (row G i).length :=
    card_image_le.trans (List.toFinset_card_le _)
  have hpair := s.pairs
  simp only [goodPairs,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq] at hpair
  have hrowle : (row P i).toFinset.card ≤ k-1 :=
    (List.toFinset_card_le _).trans (hpair.2 i hi).le
  have hlink := card_image_le (f := anchored f y)
    (s := (row P i).toFinset ∩ link f P y F)
  have := card_sdiff_add_card_inter (row P i).toFinset (link f P y F)
  omega

end Ext

end TetraBound

/-! ## From the rules to a new labelling -/

namespace TetraBound

open Finset

namespace Ext

variable {k t : ℕ} {G P : List ℕ} {B : Board} {F : Fam}
    {f : ℕ → V} {y : V}

lemma obeys (s : Ext k t G P B F f y) :
    ∀ r ∈ rules k t P G, Holds (link f P y F) r := by
  intro r hr
  simp only [rules,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,
    List.mem_range] at hr
  rcases hr with ((rfl|rfl)|⟨i,hi,rfl⟩)|⟨a,ha,rfl⟩
  · simp only [Holds, Bool.false_eq_true, if_false, bits_pack]
    have hs : link f P y F ⊆ P.toFinset := filter_subset _ _
    rw [card_sdiff,inter_eq_left.mpr hs,s.linkCard]
    exact Nat.sub_le_sub_right (List.toFinset_card_le _) _
  · simp only [Holds,if_true,bits_pack]
    exact (card_le_card inter_subset_right).trans s.linkCard.le
  · simp only [Holds,Bool.false_eq_true,if_false,bits_pack]
    exact s.rowCap hi
  · simp only [Holds,if_true,bits_pack]
    exact s.triangle ha

lemma solve (s : Ext k t G P B F f y) {out : List ℕ} {w depth : ℕ}
    (h : verify (rules k t P G) out depth 0 0 w = true) :
    ∃ a ∈ out, bits a ⊆ link f P y F :=
  verify_sound s.obeys h (by simp [Compatible,bits_zero])

end Ext

def extend (f : ℕ → V) (k : ℕ) (y : V) (i : ℕ) : V :=
  if i = k then y else f i

def liftFaces (k : ℕ) (P : List ℕ) (z : ℕ) :=
  (P.filter (fun p => z.testBit p)).map (fun p => p ||| 2^k)

def act (π : List ℕ) (i : ℕ) : ℕ := π[i]?.getD 0

def turn (n : ℕ) (π : List ℕ) (a : ℕ) : ℕ :=
  pack (((List.range n).filter (fun i => a.testBit i)).map (act π))

def checkLabel (k t : ℕ) (P G : List ℕ) (T : List (List ℕ)) (z j : ℕ)
    (π : List ℕ) : Bool :=
  match T[j]? with
  | none => false
  | some L =>
    valid (k+1) 3 L && L.length == G.length + t &&
    pack ((List.range (k+1)).map (act π)) == 2^(k+1)-1 &&
    pack (L.map (turn (k+1) π)) == (pack G ||| pack (liftFaces k P z))

lemma rangeBits (n : ℕ) : bits (2^n-1) = range n := by
  ext i
  simp [bits_mem,Nat.testBit_two_pow_sub_one]

lemma listImage (a : List ℕ) (f : ℕ → ℕ) : (a.map f).toFinset = a.toFinset.image f := by
  ext i
  simp only [List.mem_toFinset,List.mem_map,mem_image]

lemma listRange (n : ℕ) : (List.range n).toFinset = range n := by
  ext i
  simp

lemma turnBits {n a : ℕ} (π : List ℕ) (ha : bits a ⊆ range n) :
    bits (turn n π a) = (bits a).image (act π) := by
  rw [turn,bits_pack,listImage]
  congr 1
  ext i
  simp only [List.mem_toFinset,List.mem_filter,List.mem_range,bits_mem,and_iff_right_iff_imp]
  exact fun hi => mem_range.mp (ha (bits_mem.mpr hi))

lemma extPic {f : ℕ → V} {k a : ℕ} {y : V} (ha : bits a ⊆ range k) :
    pic (extend f k y) a = pic f a := by
  apply image_congr
  intro i hi
  exact if_neg (Nat.ne_of_lt (mem_range.mp (ha hi)))

namespace Ext

variable {k t : ℕ} {G P : List ℕ} {B : Board} {F : Fam}
    {f : ℕ → V} {y : V}

lemma partialDraw (s : Ext k t G P B F f y) {z : ℕ} (hz : bits z ⊆ link f P y F) :
    ∀ a ∈ G.toFinset ∪ (liftFaces k P z).toFinset, pic (extend f k y) a ∈ F := by
  intro a ha
  rcases mem_union.mp ha with hm|hm
  · rw [extPic (s.oldSub hm)]
    have hi : pic f a ∈ cut y F := s.old.edges ▸ mem_image_of_mem _ hm
    exact (mem_filter.mp hi).1
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    obtain ⟨hP,hz'⟩ := List.mem_filter.mp hp
    have he : pic (extend f k y) (p ||| 2^k) = anchored f y p := by
      have hh := extPic (f:=f) (y:=y) (s.pairSub (List.mem_toFinset.mpr hP))
      unfold pic at hh
      rw [pic,bits_cup,bits_one,image_union,hh,image_singleton]
      simp [anchored,pic,extend]
    rw [he]
    exact (mem_filter.mp (hz (bits_mem.mpr hz'))).2

lemma reindex (s : Ext k t G P B F f y) {z j : ℕ} {π : List ℕ}
    {T : List (List ℕ)} (hz : bits z ⊆ link f P y F)
    (hc : checkLabel k t P G T z j π = true) :
    ∃ L ∈ T, ∃ g, Form (k+1) L (insert y B) F g := by
  unfold checkLabel at hc
  split at hc
  · contradiction
  next L hL =>
    simp only [Bool.and_eq_true,beq_iff_eq] at hc
    obtain ⟨⟨⟨hl,hlen⟩,hπ⟩,heq⟩ := hc
    let g := extend f k y ∘ act π
    have hb : (range (k+1)).image g = insert y B := by
      have ht := congrArg bits hπ
      rw [bits_pack,listImage,listRange,rangeBits] at ht
      have hbase : (range k).image (extend f k y) = B := by
        rw [← s.old.board]
        apply image_congr
        intro i hi
        exact if_neg (Nat.ne_of_lt (mem_range.mp hi))
      unfold g
      rw [← image_image,ht,range_add_one,image_insert,hbase]
      simp [extend]
    have hinj : Set.InjOn g ↑(range (k+1)) := by
      apply card_image_iff.mp
      rw [hb,card_insert_of_notMem s.fresh,s.old.size,card_range]
    have hd : draw g L ⊆ F := by
      intro a ha
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      have ht := congrArg bits heq
      rw [bits_pack,bits_cup,bits_pack,bits_pack,listImage] at ht
      have hm := s.partialDraw hz (turn (k+1) π p)
        (ht ▸ mem_image_of_mem _ hp)
      have hs := (mem_powersetCard.mp ((valid_sub hl).2 p (List.mem_toFinset.mp hp))).1
      rw [pic,turnBits π hs,image_image] at hm
      exact hm
    have hh : Form (k+1) L (insert y B) (draw g L) g := ⟨hl,hb,hinj,rfl⟩
    refine ⟨L,List.mem_of_getElem? hL,g,hl,hb,hinj,
      eq_of_subset_of_card_le hd ?_⟩
    rw [s.diffcard,s.old.card,hh.card,hlen]

end Ext

end TetraBound

/-! ## Extension and obstruction criteria -/

namespace TetraBound

open Finset

def Step (k t : ℕ) (G : List ℕ) (T : List (List ℕ)) :=
  ∀ (B : Board) (F : Fam) (f : ℕ → V) (y : V),
    (∀ P : List ℕ, goodPairs k P = true → Ext k t G P B F f y) →
      ∃ L ∈ T, ∃ g, Form (k+1) L (insert y B) F g

lemma checked {k t : ℕ} {G P : List ℕ} {T : List (List ℕ)}
    (data : List (ℕ × ℕ × List ℕ)) {depth w : ℕ}
    (hp : goodPairs k P = true)
    (hc : verify (rules k t P G) (data.map Prod.fst) depth 0 0 w = true)
    (hl : data.all (fun z => checkLabel k t P G T z.1 z.2.1 z.2.2) = true) :
    Step k t G T := by
  intro B F f y h
  have s := h P hp
  obtain ⟨a,ha,hz⟩ := s.solve hc
  obtain ⟨z,hz',rfl⟩ := List.mem_map.mp ha
  exact s.reindex hz (List.all_eq_true.mp hl z hz')

lemma Classified.advance {k c t : ℕ} {S T : List (List ℕ)}
    (b : Bound k c) (cl : Classified k c S)
    (hs : ∀ G ∈ S, Step k t G T) (hnum : 3*(c+t) < (k+1)*(t+1)) :
    Classified (k+1) (c+t) T := by
  intro A F ha h hf
  obtain ⟨y,hy,hc⟩ := b.tight h ha hf hnum
  obtain ⟨G,hG,f,hold⟩ := cl (A.erase y) (cut y F)
    (by rw [card_erase_of_mem hy,ha]; omega) (h.cut_clean y) hc
  have hnew : ∀ P, goodPairs k P = true → Ext k t G P (A.erase y) F f y := by
    intro P hp
    refine ⟨by rwa [insert_erase hy],notMem_erase _ _,hold,?_,by rw [hc,hf],hp⟩
    exact fun x hx => b.min_deg h ha hf (mem_erase.mp hx).2
  have hh := hs G hG (A.erase y) F f y hnew
  rwa [insert_erase hy] at hh

lemma Bound.of_empty {k c : ℕ} (cl : Classified k (c+1) []) : Bound k c := by
  intro A F ha h
  by_contra! hbad
  obtain ⟨E,hs,he⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hbad)
  have hc : Clean A E :=
    ⟨fun e he => h.size e (hs he),fun K hk hh => h.avoid K hk (hh.trans hs)⟩
  obtain ⟨G,hG,_⟩ := cl A E ha hc he
  simp at hG

def meets (P Q : List ℕ) (z : ℕ) : Bool :=
  Q.all (fun a => P.any (fun p => z.testBit p && below p a))

def Stops (G : List ℕ) : Prop :=
  ∀ (B W : Board) (F E : Fam) (f : ℕ → V) (x y : V),
    W ⊆ B → W.card = 4 →
    (∀ P : List ℕ, goodPairs 8 P = true → Ext 8 18 G P B F f x) →
    (∀ P : List ℕ, goodPairs 8 P = true → Ext 8 18 G P B E f y) →
      ∃ p ⊆ W, p.card = 2 ∧ insert x p ∈ F ∧ insert y p ∈ E

lemma checkedNone {G P : List ℕ} {depth w : ℕ}
    (hp : goodPairs 8 P = true)
    (hc : verify (rules 8 18 P G) [] depth 0 0 w = true) :
    Stops G := by
  intro B W F E f x y _ _ hx _
  obtain ⟨a,ha,_⟩ := (hx _ hp).solve hc
  simp at ha

lemma checkedOne {G P Q : List ℕ} {z depth w : ℕ}
    (hp : goodPairs 8 P = true)
    (hq : full 8 4 Q = true)
    (hc : verify (rules 8 18 P G) [z] depth 0 0 w = true)
    (hm : meets P Q z = true) : Stops G := by
  intro B W F E f x y hw hcard hx hy
  have sx := hx _ hp
  have sy := hy _ hp
  obtain ⟨a,ha,ha'⟩ := sx.solve hc
  obtain ⟨b,hb,hb'⟩ := sy.solve hc
  rw [List.mem_singleton] at ha hb
  subst a b
  have hW : W ∈ B.powersetCard 4 := mem_powersetCard.mpr ⟨hw,hcard⟩
  rw [← sx.old.cover hq] at hW
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hW
  obtain ⟨p,hP,hp'⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp hm i (List.mem_toFinset.mp hi))
  rw [Bool.and_eq_true,below_iff] at hp'
  have hpp : pic f p ∈ B.powersetCard 2 := by
    rw [← sx.old.cover sx.fullP]
    exact mem_image_of_mem _ (List.mem_toFinset.mpr hP)
  exact ⟨pic f p,image_subset_image hp'.2,(mem_powersetCard.mp hpp).2,
    (mem_filter.mp (ha' (bits_mem.mpr hp'.1))).2,(mem_filter.mp (hb' (bits_mem.mpr hp'.1))).2⟩

end TetraBound

/-! ## Finite classification and extension certificates

In each row of a table the entries are the link mask, the index of the
new form and the list mapping its labels back to the extended board.
A certificate word is read from its least significant end. Each instruction
uses ten bits. Zero checks a conflict. Instructions 1 through 64 invoke a
rule. Instructions 65 through 127 give a table row. A larger instruction
selects the bit on which to split, with the next twelve bits giving the
length of the first branch in units of ten bits. The proof of verify_sound
works for arbitrary words and does not rely on any ordering heuristic.
-/

namespace TetraBound

def pairs3 : List ℕ := [3, 5, 6]
def type3_0 : List ℕ := [7]
def forms3 : List (List ℕ) := [type3_0]

def pairs4 : List ℕ := [3, 5, 9, 6, 10, 12]
def type4_0 : List ℕ := [7, 11, 13]
def forms4 : List (List ℕ) := [type4_0]

def pairs5 : List ℕ := [3, 5, 9, 17, 6, 10, 18, 12, 20, 24]
def type5_0 : List ℕ := [7, 11, 13, 25, 22, 26, 28]
def forms5 : List (List ℕ) := [type5_0]

def pairs6 : List ℕ := [3, 5, 9, 17, 33, 6, 10, 18, 34, 12, 20, 36, 24, 40, 48]
def type6_0 : List ℕ := [7, 11, 35, 13, 37, 25, 49, 22, 26, 42, 50, 28, 44, 52]
def forms6 : List (List ℕ) := [type6_0]

def pairs7 : List ℕ := [3, 5, 9, 17, 33, 65, 6, 10, 18, 34, 66, 12, 20, 36, 68, 24, 40, 72, 48, 80, 96]
def type7_0 : List ℕ := [7, 11, 35, 67, 13, 37, 25, 73, 49, 97, 22, 70, 26, 42, 50, 82, 28, 44, 76, 52, 88, 104, 112]
def type7_1 : List ℕ := [7, 11, 35, 67, 13, 37, 25, 73, 49, 97, 22, 70, 26, 42, 50, 82, 28, 44, 76, 52, 100, 88, 112]
def type7_2 : List ℕ := [7, 11, 35, 13, 37, 69, 25, 49, 81, 97, 22, 70, 26, 42, 50, 82, 98, 28, 44, 76, 52, 88, 104]
def type7_3 : List ℕ := [7, 11, 35, 67, 13, 37, 69, 25, 49, 81, 22, 26, 42, 74, 50, 82, 98, 28, 44, 76, 52, 84, 100]
def forms7 : List (List ℕ) := [type7_0, type7_1, type7_2, type7_3]

def pairs8 : List ℕ := [3, 5, 9, 17, 33, 65, 129, 6, 10, 18, 34, 66, 130, 12, 20, 36, 68, 132, 24, 40, 72, 136, 48, 80, 144, 96, 160, 192]
def type8_0 : List ℕ := [7, 11, 35, 67, 13, 37, 25, 73, 137, 49, 145, 97, 161, 22, 70, 134, 26, 42, 138, 50, 82, 162, 194, 28, 44, 76, 140, 52, 148, 164, 88, 104, 200, 112, 208, 224]
def type8_1 : List ℕ := [7, 11, 35, 67, 13, 37, 133, 25, 73, 49, 145, 97, 193, 22, 70, 134, 26, 42, 138, 50, 82, 162, 194, 28, 44, 76, 140, 52, 148, 164, 88, 104, 200, 112, 208, 224]
def type8_2 : List ℕ := [7, 11, 35, 67, 131, 13, 37, 133, 25, 73, 49, 145, 97, 193, 22, 70, 26, 42, 138, 50, 82, 146, 162, 28, 44, 76, 52, 148, 164, 196, 88, 104, 200, 112, 208, 224]
def type8_3 : List ℕ := [7, 11, 35, 67, 131, 13, 37, 133, 25, 73, 49, 145, 97, 193, 22, 70, 26, 42, 138, 50, 82, 146, 162, 28, 44, 76, 140, 52, 148, 164, 88, 104, 200, 112, 208, 224]
def type8_4 : List ℕ := [7, 11, 35, 67, 131, 13, 37, 133, 25, 73, 137, 49, 97, 161, 22, 70, 26, 42, 50, 82, 146, 194, 28, 44, 76, 52, 148, 100, 196, 88, 152, 168, 200, 112, 176, 224]
def type8_5 : List ℕ := [7, 11, 35, 67, 13, 37, 69, 25, 137, 49, 81, 161, 193, 22, 134, 26, 42, 74, 138, 50, 82, 98, 162, 194, 28, 44, 76, 140, 52, 84, 100, 164, 196, 152, 176, 208]
def forms8 : List (List ℕ) := [type8_0, type8_1, type8_2, type8_3, type8_4, type8_5]

def quads : List ℕ := [15, 23, 39, 71, 135, 27, 43, 75, 139, 51, 83, 147, 99, 163, 195, 29, 45, 77, 141, 53, 85, 149, 101, 165, 197, 57, 89, 153, 105, 169, 201, 113, 177, 209, 225, 30, 46, 78, 142, 54, 86, 150, 102, 166, 198, 58, 90, 154, 106, 170, 202, 114, 178, 210, 226, 60, 92, 156, 108, 172, 204, 116, 180, 212, 228, 120, 184, 216, 232, 240]

def tablecert3_0 : List (ℕ × ℕ × List ℕ) := [
  (40, 0, [0, 1, 2, 3]),
  (96, 0, [2, 0, 1, 3]),
  (72, 0, [1, 0, 2, 3])]
set_option maxHeartbeats 1500000 in
lemma cert3_0 : Step 3 2 type3_0 forms4 :=
  checked (P:=pairs3) tablecert3_0 (depth:=4)
    (w:=0x4200400430044100121401883)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tablecert4_0 : List (ℕ × ℕ × List ℕ) := [
  (5696, 0, [0, 1, 2, 3, 4]),
  (1632, 0, [2, 1, 4, 0, 3]),
  (5216, 0, [0, 1, 3, 2, 4]),
  (5192, 0, [0, 2, 3, 1, 4]),
  (5160, 0, [1, 3, 4, 0, 2]),
  (4680, 0, [1, 2, 4, 0, 3])]
set_option maxHeartbeats 1500000 in
lemma cert4_0 : Step 4 4 type4_0 forms5 :=
  checked (P:=pairs4) tablecert4_0 (depth:=6)
    (w:=0x41004004300442001224018850100000440044600122405114050100700421403883)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tablecert5_0 : List (ℕ × ℕ × List ℕ) := [
  (1446952, 0, [0, 1, 2, 3, 4, 5])]
set_option maxHeartbeats 1500000 in
lemma cert5_0 : Step 5 7 type5_0 forms6 :=
  checked (P:=pairs5) tablecert5_0 (depth:=8)
    (w:=0x30050280400c000c0100900c0510403024050100800621403883)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tablecert6_0 : List (ℕ × ℕ × List ℕ) := [
  (282583095317064, 0, [0, 1, 2, 3, 4, 5, 6]),
  (281560892970056, 0, [3, 4, 0, 1, 5, 2, 6]),
  (94490465856, 0, [3, 0, 4, 2, 5, 1, 6]),
  (281552303166024, 1, [0, 1, 2, 3, 4, 5, 6]),
  (1125298606176, 2, [0, 1, 2, 3, 4, 5, 6]),
  (85900792872, 3, [0, 1, 2, 3, 4, 5, 6]),
  (282643208210016, 2, [0, 1, 2, 5, 4, 3, 6]),
  (94490727936, 1, [3, 0, 4, 1, 5, 2, 6]),
  (282583079588904, 1, [1, 3, 5, 0, 2, 4, 6]),
  (1176838997064, 2, [0, 2, 1, 3, 4, 5, 6]),
  (281569482774080, 3, [1, 3, 5, 0, 2, 4, 6]),
  (282583096361512, 3, [3, 0, 4, 1, 5, 2, 6]),
  (281500764341856, 1, [0, 2, 1, 3, 4, 5, 6]),
  (282600275968608, 0, [0, 2, 1, 5, 4, 3, 6]),
  (282651814789704, 0, [0, 1, 2, 5, 4, 3, 6]),
  (281560892970080, 0, [3, 4, 0, 2, 5, 1, 6]),
  (1108103009320, 0, [1, 3, 5, 0, 2, 4, 6]),
  (94489679424, 0, [3, 0, 4, 1, 5, 2, 6]),
  (1185429062184, 1, [1, 5, 3, 0, 2, 4, 6]),
  (282591669391944, 2, [0, 2, 1, 5, 4, 3, 6]),
  (281560892970024, 1, [3, 4, 0, 1, 5, 2, 6]),
  (1185429192744, 0, [1, 5, 3, 4, 2, 0, 6]),
  (282574489785384, 0, [1, 3, 5, 4, 2, 0, 6]),
  (1185412416040, 0, [1, 5, 3, 0, 2, 4, 6]),
  (282583096100448, 0, [0, 2, 1, 3, 4, 5, 6])]
set_option maxHeartbeats 1500000 in
lemma cert6_0 : Step 6 9 type6_0 forms7 :=
  checked (P:=pairs6) tablecert6_0 (depth:=16)
    (w:=0x140040011004001200412004110032480208c00d2280000140040012004001200412004140032300209400d2280011004001500412004110032280208c040038920232180f00c000000140041301000110041601400140041201000120040015004130041200328802094044038920152300708a000000054010004801000540112c0104800ca20082300348a01c00001500416004140032600400048010580700058010580104800ca2050024980102280709400000480104c0104400c9801400150041301c00150041500413003288110092600408c040074920522180300000004c01000480100048010004801000540104c0104800ca20082500349201223005c8a0000054010004801000480100054010580104800ca20082300349401222800120040013004001500413004120032880208a00d230100132480b48600000480100054010004801000540110c0104800ca20082300348a012218070000048010005401000480100054011200104800ca20082500348a01223000120040015004001500452004120032880208a00d230100132180b49203c124a1038264911152240000000013004001200412004110032480208a000004801000500100048010480105000c9800822803494000480104c0104400c980400249201e2180d00c000000140041301000140041201000120040012004001500413004120032880209400d230110132480688a0000000580100054010540105000c980082300400000500100050010580105400ca80082900016004001400400500041600414003250020a400d2301201328808c8a000004c010004c0100054010540104c00ca20082600348c0004801000540104c0104800ca20082301100e2281002424816c860000044010004001000400100050010440104000c920082300348a01221808000004001000500100040011140105000c980082180348c0004001000440100050010440104000c920082180348c04804c8a0282880f034114a10c72440000000013004001200412004110032480208a0000048010005801000480100058010580104800ca20082600348a012250001200413004110032601000924808c86000004c01000580104c0104000c920082180600000400100058010004001000580111c0104000c920082a00348601229000100040013004001600413004100032480208600d290120132880b48a0380fc9100000380104c0400038010480400048010480103c00c910440249201022805000000048010013801000480100164011340104800ca20082600348a01225000120041300411003260100092480010004001200412004100032480208a03c0e00f2440d486034144a1030328891c72140000000000110040014004001100415004140032500208a00d2300000150040015004160041400326002094000440100054010540104400c980082301000e2480788602c0300000004401058050004401054050004c010004801000540104c0104800ca20082480348a05004c9401a23000000016004001500415004140032600208c00000500100050010580105400ca80082900016004001400400420041600414003250020a400d2301201328808c8a000004c010480104400c8a0140000130040015004150041300328802098000540104c0104800ca20440248a01923010026248170860000044010004001000400100050010440104000c920082280348c01221808000004001000440100040011280104400c980082180348a0004001000440100050010440104000c920082180348a05404c8c0282900f02c114a10c824400000000130040014004001300413004140032500209200d23000001500400150041600414003260020940004c010004c0100054010540104c00ca20082600348c04004c9202321800001300400130041600410003250020860180000100040013004001000400540041300410003248020a800d218048a200040010004c01000580104c0104000c92008218034a205404ca402d2300e03f24400000e00416014000e004150140015004150040f003244140092500408c0100000001500400150041600414003260020940013c01000540100104011100105400ca40082600348c04004c92000400100054010540104000c920082300f03803c910352180b0512840a0cf22400000000001600400130040013004001600456004130032880209100d250048920180000150041500414003260040004c01054060004c0100054010540104c00ca20082441400e2600549202123000000014004001400416004150032a0020a400058010005001000500100154010580105000c94008244034a40122301201828800160041201800005700416004150032904600413048010a200f230110172481088a000003c010003c0103c0105000c9800823004000003c0103c0104400c9801400110040f0200000140044900411003248001400451004110032480f009244050a801b23009c8a0340b03a28400000e0040016004160040e0032600209402c04000004c0104c0103800c980340500000004c0100058011600104c00ca20082440f0040d02c010a101800001600453004130032884c0040d02c010a1038040980282500d4920300a0492240910b214b8083)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tablecert6_0_extra : List (ℕ × ℕ × List ℕ) := []
set_option maxHeartbeats 1500000 in
lemma cert6_0_extra : Step 6 10 type6_0 [] :=
  checked (P:=pairs6) tablecert6_0_extra (depth:=14)
    (w:=0x120041001c0f038030003006048110100010004120200f03403000400103403038060100012004100140d00c0d00410010120180e0072440408a03006c890252180b485000002806054140140010004150200f02c03000400102c03038060140015004100100b00c0b00410014150180e0072440408c02806c89025218000e004150201302c040004801044030340601400110040d0100b00c00140041202c0403c010541201811006248038910172300a0222280902d21417483)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tablecert7_0 : List (ℕ × ℕ × List ℕ) := [
  (79229376236237411481692542528, 0, [0, 1, 2, 3, 4, 5, 6, 7]),
  (79229371772125346734919778344, 0, [1, 5, 3, 4, 2, 0, 7, 6]),
  (79229376273130899620521710688, 1, [0, 1, 2, 3, 4, 5, 6, 7]),
  (79229376494491828505036588072, 2, [0, 1, 2, 3, 4, 5, 6, 7]),
  (79228167347311566466339443808, 0, [4, 1, 2, 3, 0, 5, 6, 7]),
  (79229376199343923325683766312, 3, [0, 1, 2, 3, 4, 5, 6, 7]),
  (79229371772125346734903001640, 0, [1, 5, 3, 0, 2, 4, 7, 6]),
  (79229371772125345635391378472, 2, [0, 1, 6, 3, 4, 5, 2, 7]),
  (79229371772125346734919647784, 1, [2, 5, 0, 3, 6, 7, 4, 1])]
set_option maxHeartbeats 1500000 in
lemma cert7_0 : Step 7 13 type7_0 forms8 :=
  checked (P:=pairs7) tablecert7_0 (depth:=22)
    (w:=0x2c01064090002c010640700000640102c0103400c83020190040c0200904c018a1012244064c10741c06c1a01400000b0041f01c1e024000013004100041100322417010000b004130241e01c000010004170040b00322813024001e0040c010000017004130040c0032840705c0104c0907801498011228110193200989102f20c0f0c107415050050000040010002c010002c0100058010400102c00c890082480349101220c08080130241c06c1501400200241c05405074070002c01080130241c054050000054010440300070010340300054010440103400cc102c0248901020c080000054010002c0102c0105400cc200820c1302000150041300c00110041501000001c00441004150033081500413044010c100f22805889030078a2030284070741b04e290164910681406525021c8c0d321800000000170041c068050005c01050050700905c01068140240505401cc20102181303c030000000007c010006c0106c0106800c94008230190600400000780105c0400064010640105c00ca205802492074050000080010700500070010700107400ca40680249405c0400060010701b01400001c0041c0041b00329019010001c0041c00419003308080601700b288060940580849203623012c8a0000000780107405000680108009000780106c050006c0107c0107400cb00680249401032005c8c05404000007c0106805020001e0041d0201e0041d0141b0052a0030a40540400000540100068010680105400cc2008230200200000150041e01c000015004001c00443004150033080208c01c001e0041e004150033081a00926006894020001e0041501400150042001c00001e004200041c0033100020004450041e003320150093080509801b2301d0232c0120a405c16ca207422800001600420024001e0041801000170041f004180032c016009228040c80540500058010800907015014000016004160041500330820020001c0041901c001c00419004150033081600926008060048a206c080a402a230140472483848600c000013004001700417004130033040208a0701a0140013004170101505005000540907c1302000130241c054050004c01054040540104c0805c0148a01c1a05003c9401728807c8c0292181203c0f8a11842440000001000410004110033041901000001100411004100032440805c04000440106404020001100400190041900411003304020910201700f288160182480988a0740f0140000180041f040030240010004001600417004100032440208a08009044040c10540f01400001000410004110033041d03c0505404000400107c080740f014150100000120041e0241000413024110053041501400150041100c0700054010540104400cc101c1000a244080740f015290170272880cc8a050110940632180e09d224000000100040d0100016004160040d0033040b0092281f0200000000d0041e01800160040d00c00000d0040019004440040d00330402092018001e0041e0040d003304160092600689102122800100040d0100019004110180019004110040d003304100092600409202c0608902000001e0040010004100041f0033200209103404000007c0907c0906400cc2000010801001240111c00491006224090780107c110043200d01430407c9205c0c8a80792881d03c050000080010640302416004200240d0053041c06c0f01400000c004200640905c01080130240d0063041c014001c0040d00c070003401070060000070010700103400cc101c00001c0041c004190033080046004480041c0033100d0093040509202022809c910201d06c0f0332901a0472500e05c2300a0f120ccd885)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tablecert7_1 : List (ℕ × ℕ × List ℕ) := [
  (79229376236237411481692542528, 1, [4, 1, 3, 2, 7, 6, 5, 0]),
  (79228167605565984520476557864, 4, [0, 1, 2, 3, 4, 5, 6, 7]),
  (79228167347311566466339443808, 1, [0, 1, 3, 2, 7, 6, 5, 4]),
  (79229376199343923325683766312, 2, [0, 1, 6, 3, 4, 7, 2, 5]),
  (79229376273130899620521710688, 0, [7, 1, 3, 2, 0, 6, 5, 4])]
set_option maxHeartbeats 1500000 in
lemma cert7_1 : Step 7 13 type7_1 forms8 :=
  checked (P:=pairs7) tablecert7_1 (depth:=22)
    (w:=0x2c0105005000280105c060002c0105007000280105c08000005c010300102c00c830140014004001700417004140032480208a0280388601a284084910282240bc850801f0781c0240000000017004001b0040017004001b00441004170032880208c00d2280488600c000e0041701000170040f00c000f0040017004170040f0032840208a0380388901521807085000002c0106c050006c010300300030010006c0106c0103000ca10082300b00e2240548600038010300400030010005c0103c0103000ca10082300b00e2280a0162140d48301c2007c1902400000e00417010000b0041a014000b0041a01c000e004170201a0040b02004030018a100d2440508501b20c2007819024000b0041f064090781d014000b0041f064090780f014000000160041200c00100041801000001700417004160032480300048010005c0105c0104800ca10082481000e2440688a0212240000000c004000c0040018004120040c0032840209200d24406000580103003000480105c060005c010480103000ca10580249801024405c8a00040010300400000300100060010480103000ca10082440600060011080103000ca10400249801a2480b0222241488307809000003c0100074010480103c00ca10082440605c04000003c0100074010480103c00ca100824417018001d00400200041e0041d00329002091030060100b01122408c8307c190383402e8940c52141c0d1320150fb3105c8c2000000000500107c1c02400001600414004150032181b02000170041f064090000064010580105c00c8a01417004190241c00523015012310068a2027308130480300000500107c1c024000019004160101a0041902415005218080005c0107c190240019004180101a00418020170052281500d310054a20253081303c0300000000078010006c0106c0106800c98008230190600400000740107c0600068010800800074010700600070010007c010780107000cc40082c01a00e260054a401c23017010001d004190101701800001c0041c0041b00329019010190041c02018018170072880508c058078920462280000001d0041f01800200041b018001b0041b0041f0033201a0092600408c05404000006801080080007c010740800074010007c0107c0107400cb00083201b00e2a0054a40540400000540100074010740105400cc20082901f01800001a0041a0041500330820020000020004450041d0032501c018001f0041e02007000007c010780107000cc4000800110c0107c00cc8054024c20142c01a01d2600a8a40372301704a2881ac8a000005c010801f024001600420078090007801060040181e00417018160052281c00e320058c400000600105c0105800c8a014001b0041801c001b0041b00418003288160092600408c0241905407cc2050104920cb218001c0041401009000500107c060006801064090680106404054014c400c23004cc205c0804c1203c080a114a2445f48500038010500405c080801e04c0900000380105c040005c010380301c000e004000e0040e004170032880208a01c1000f24405c860801904c09000380107813024190600400000004c010003c010003c0104c0107400cb00082500348504006000680104c0300048010004c010740104800cb00082501000e2440e016230170100017004170040e0032141e04c090641600d2480fc8a05412cc40703081107e22400000a0041b01800170040a00c07000280106c08000280100050011100102800c85008248080181701028805c9101f2282007c1304409000002801068060000040010400103800c850100010004001400414004100032440208c0280388601a224170202007813024000018004140040a0032181e04c0907c0600000004c0107405000780103c05000740104c090000080010780107400ca40480104c0f00428403cd00162500748501000140041300c00120041e01400130041d004120032c014009250040910280608605c060005c0105c0102800c85078130241f058034980522281c044190c808e3100d0bd20cbccc1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tablecert7_2 : List (ℕ × ℕ × List ℕ) := []
set_option maxHeartbeats 1500000 in
lemma cert7_2 : Step 7 13 type7_2 forms8 :=
  checked (P:=pairs7) tablecert7_2 (depth:=21)
    (w:=0x140041100c000e0041801000140040e00c00000e004001e004110040e003284020940100018004110040e00328414009248068910212180a08502c060801f074090000000440100038010380103400c89008214040000044010380102800c85018110040a0180402c0188901220c2007c1a06409000006c0104403000003801000380100078010440103800ca100825003491018001b0040e00c00110041c018001c004110040e0032841b009260040910172300b48502c040681902400000019004001700417004190032480208a04003000006401000640107c0105800c980082280c00c00190040c00c0c00420018100052440b00d22407c8307805000000060010005c0105c0106400c920082281000c0000180041f018001900417018170041f0580109800b2280300040010680404001068090640149202c0348902320c0e01400000e00416010000e004160180e004100180402c0188900d20c200680900038010680605c040003801080170181e0041a030060100b00722403c8307c1901a3400d09406e2141d0a5320150e2310434c2000000000005c0100050010005c0105c0105000c920082280348607c1d02400170041e01c1f064090006c010641801000001700417004160032481e0141b00417010190241d0072300508a054074c40273081300c0000140041f0740900000640106c0506c01050090141500621808000700107c19024001b0041901000160041e014160041d0201c0052300308a054050c401c2900b4c204c0c00c000000001a004001900400190040019004001f0041a00419003308020a800d288048980172481e01400001c0041c0041b0032501a01000180041d070050007001064040700106407060014a206c034940152480888c0000000540100070010680105400cc20082301f01c00001500400150040015004001d0041a00415003308020a800d2880488c078070007801054040007c01054050540107c07078014a400c2881b0142600c09400000600100060010600107c00cc800826015014001c004190600700060010741501400001d004190041500330808074010640801c180062881c01329006c98023230140362481ec860007c010741401009000006c01064040141b004140240505401886020001c0041f010190241e0041d0241901015007310040a4022308130300b4a102c3c88912d20c00000b0041e014001e0041600c060500102c060400148900d2182007413024000010004000b0040016004100040b0032240209200d20c05078080801a04c0900000004c010003001000300104c0105c00ca800822803483040070002c010681302400000c00420018130041701816005228000c00420018001700417004130032840b00922810011224080c80282481e014001c0041000c040002c0106c050200b0041e0201c00529003483068130241d0192301505e3101e8c20482589100000600102803018140040b0180d0052242007c1304809000007801034030101b0040b0100a00520c1a064130480900000280105807000580103405000340100034010340105800c920082280a00e21805491078080801a04c09000004c0100030010005c0104c0103000ca100822803483034050005c0104c030004c010005c0105c0104c00ca10082280d00e2240a0162181e01c1f0641203234015cc806c3080f082214a3cc1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tablecert7_3 : List (ℕ × ℕ × List ℕ) := [
  (79229376199343924425212035624, 4, [1, 5, 3, 0, 2, 4, 7, 6]),
  (1214054014749789424452160, 4, [5, 7, 0, 1, 6, 2, 3, 4]),
  (79229376199344205822879073888, 3, [0, 2, 1, 3, 4, 5, 7, 6]),
  (79229371550764699248072066656, 2, [0, 2, 7, 3, 4, 5, 1, 6]),
  (79229376199344204809265747520, 4, [3, 7, 0, 1, 5, 2, 6, 4]),
  (79228167605565984520476557864, 4, [1, 6, 3, 0, 2, 4, 7, 5]),
  (79229371845912604427423848000, 4, [3, 7, 0, 1, 6, 2, 5, 4]),
  (79229376199344205822862562344, 4, [1, 3, 5, 0, 2, 4, 7, 6]),
  (79229376199344205840058942048, 3, [0, 2, 1, 5, 4, 3, 7, 6]),
  (79229376199344204740547315296, 2, [0, 2, 7, 3, 4, 6, 1, 5]),
  (1209331648265820267615808, 5, [0, 1, 2, 3, 4, 5, 6, 7]),
  (79229376199344205822879334952, 5, [3, 0, 4, 1, 5, 2, 7, 6]),
  (79229376273131182117717279328, 3, [0, 2, 1, 6, 4, 3, 7, 5]),
  (79229371772125628132585902664, 2, [0, 1, 7, 3, 4, 5, 2, 6]),
  (79229376199344205891597763144, 3, [0, 1, 2, 5, 4, 3, 7, 6]),
  (79229376199344204792086139464, 2, [0, 1, 7, 3, 4, 6, 2, 5]),
  (1213980227773477406638664, 2, [0, 1, 7, 5, 4, 3, 2, 6]),
  (79229376199344205822878290504, 3, [0, 1, 2, 3, 4, 5, 7, 6]),
  (1213758866844541353198176, 2, [0, 2, 7, 5, 4, 3, 1, 6]),
  (79229376494492111002231112264, 3, [0, 1, 2, 6, 4, 3, 7, 5])]
set_option maxHeartbeats 1500000 in
lemma cert7_3 : Step 7 13 type7_3 forms8 :=
  checked (P:=pairs7) tablecert7_3 (depth:=20)
    (w:=0xa0041a060080002801068190240000190040a0040d00320c12020001800413024180041202408068018c2030038a201b30408ca10741c06c060000028010801e020000a0042007c090000040010002801000280107c0104000cc40082500348304808000780104c090780104809020200063100f00e290094c102d2841705815018000014004000a0040014004480040a0032140209200d20c09074120201c05c160180000001700417004160032881003c030000074010740107000ca40340c00c001600410034030005c010400103400cc10200f03002ca10280508502220c070004c0907417018120201c058010a800c2441b0541089805f23026c8a00000000000000078010680400060010800500078010640400064010007c010680106400cc20082901800e2880549401c24800000020004001a0040020004420041a003308020a400d28807000007c0107c0107800ca4010001a0041f01c001f0041f0041a0033081e0092c0040a201c25000001900419004180032880500080010640700080010800106400cc2060024b00102901401d2481488601800001a00400180041800414003250020920741c01800001c0041a01000001d0041d0041c0032900400068010740600074010740106800cc2070024a80102880708601c00001900419004180032881d018000019004001d0041d00419003308020860201d0041902007060018a2070060a80252481b04d2601808c000000000005c010005c01000740111c0105c00cc200823003486020001c00417010001700420020002000420004170033081c0092a004086017290002000417018001d0041a020000045004200041d0033104b0041a05c010c200f2900588c058078a201c000016004001700417004160032880208c07c1e01c00001e004001f0041f0041e003290020a205c06000005c010007c0107c0105c00cc20082180805c0107c0801c1e006290160182a01b02b2600f8940000080010780105000c9405c1601800001d0041d0041c0032901906007000600107417018001d0041900417003308080701600b2a0140142500888c0540c4920c42280300000500104c03020130041a020120052841d0700600000500104c0302013004200201200528417058060000070080740905c06020160062881300c001c020130241d05c06020160072881200d2840748c03022811044244000000190041e020001a00418020000018004001e0041800414003248020860241e0041802408068018c2017290078a204003000004001064040000040010007c011340104000cc10082500400064010640104000cc10500249201a2180800000400100050010500104000cc10082481a02000100041a01000001a0041a0041000330407000007c0107c0106800cc2001240114c0106800cc2040024c1014250080860600a0b003a2880f060284110180000130042007808000400100050010500104000cc1008248120200f010284170580600000005c0105c0105800ca2040030000040010005c0105c0104000cc1008218080400105c08018160062880f018284070000078080780805800ca20400300000400105c04000007c0107c0105c00cc20010c011100105c00cc2040024c1014218080007c011280104000cc105c060201600c2880f02c2840e494054110642602088a038448850000000008001078080007c010600800000600100078010600105000c920082180907801060090202000631005ca401e2880d00c00000d0041f01400000d0040019004540040d00330402092014001f0041f0040d003304140092500688602000000d0040014004140040d00330402092080080003401080050000080010800103400cc101c0000200042000419003308004f00451004200033100d009304050920202181e0282c00e8a4030180a10000034010801e02000100041a0600800104010801a020001a004100040d003304070781800b2c004ca401b288001f0040d01000190041001400001f00446004190033084c00410034010c100f250058920200f030080a102811c8504406000004c0106818020000d0040014004140040d0033040209204808030040a10741c0180000001c004001d0041d0041c003290020a20340300000340100074010740103400cc10082180803401074080181c0062900c018284070000070080700806000ca203403000003401074050000074010740106400cc200148011380107400cc4034024c10142180800064011400103400cc1074060201c00c2900c02c2840e49206c110692600e0882300b16220d19489)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
lemma cert8_0 : Stops type8_0 :=
  checkedOne (P:=pairs8) (Q:=quads) (z:=6277101735386680858434287427307788630692621657230517076008) (depth:=21)
    (w:=0x1501c1404c12044030005c0805807054140400300098070540604c12044030400500064090581304805040030005403050070540304007014180062481100e2440648603c09c8903221400000c0182509023088050006007054140380d00c001a01019060050005809048040380d00c001500c1401c1500c1401c0506001892044038910182300c0212240ac86001040a020200101b038030440709c26040050005c0805805040040380d00c001e0101b01c150380304005000540305007000b0080980a07404078070540e00c2701c08050050400d00728405492088074940292440f0362300b04821420083)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
lemma cert8_1 : Stops type8_1 :=
  checkedNone (P:=pairs8) (depth:=22)
    (w:=0x5407050130480300058080501104003000800a05c0805813014110400300054030500700060050441000c13018001500c1401c001702815018130141100c16020140181300c1101410009284180152500708a0262481202e2440f03c224114850000058080500e034030005c090201604c040380d00c001500c1401c001501c140340304c0600054030500700078070540604c040380308c08050030380403401ca106004c9401a230090920480b0910300e489000005808040040380d00c0017028150440e00c1402010034010a100d244001501c0604805044030380d0100013018120100e00c11040050007c090ac2a04c06000800a0241701813014110100e00c11014080400303804034020a104805c980202500b09203c0c03b2240b05621426c83)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
lemma cert8_2 : Stops type8_2 :=
  checkedNone (P:=pairs8) (depth:=20)
    (w:=0x900608c2201400290181301c260941a064050009c0805c0304c0c0182408c1a01400230201500c0e0101d07006000900508c14018001a0241805c060500700c001d0281801c160181400c1c020170181400c1601c15009284050910300808a028224220640d894044230140860000000900508c22018001d0101c06c06000700805c050481100c00230141a064040741c018001200c1101404000600a058050480305c08054030480504401ca10102182206c068980252440bc8c03722800140181300c12044050004805044030501301800140181300c1204405000740407014018001d02818018140141200c1c020170181400c1201411009284130152601901e2500a08a0322181003d2240027020250481101400230142201800270202303803048110142a0202307c0e0101d07006088028940152281001d2300b02720c2a485)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
lemma cert8_3 : Stops type8_3 :=
  checkedNone (P:=pairs8) (depth:=18)
    (w:=0x940609023088050005c030340a0202804c0709c26068190140028020170242408c1a01400270142601c002c02017024240680505c030580d01c0809823008290048910881901b2500988c0362180000001a02418020170141204403000600a0581200c21028160141200c1702015044028a1012244001d0101c0181404c0304811014001d0101c0241a0181404c030481101400140181300c12044050680400098080440506804000980805c03054120140804401ca1070034a2016228190232500c88604010089000a0080981204405000a00808c0e00c1204405000900508c060009406090120142602023044010a400c22822014250100202300b02a20c23885)
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
lemma cert8_4 : Stops type8_4 :=
  checkedOne (P:=pairs8) (Q:=quads) (z:=1461524027230081582191933172111833714761231635552) (depth:=22)
    (w:=0x7c070781d0701b010001200c1104005068190100041028050480305c14024200701a010001f01c1d0700406805000980906806050030481101400120141101c030008c060700406805048030700805c070580304805044024a10142441001d2300a48506c190352481108a04f21800000c0182308821014000f00c0d03004068190140026024230881a014000f00c0e0340400038040340700c000f0100e00c0f00c0e0100d005284030910300548a0841901f2500a08c03321800200241e0740604c050400303c0e03404000700606c040380304811014000f00c0e034040008c0607004038030481101400200241e020160141100c0f038040ac09038030480508c08074060700d00c2880689406c09c9202f2300c03c2280b04d21423083)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
lemma cert8_5 : Stops type8_5 :=
  checkedOne (P:=pairs8) (Q:=quads) (z:=6277101736848182495084625611669596540909374321110872752680) (depth:=19)
    (w:=0x1501c140181304803000580805011040030004c03048060005c0a0580604c110400305407050110400304c06048024910142280f01c224094850000058080500e034030004c03048060005c0a0580604c0e03403054070500e0340304c06048024910142300c01c2240000260142509023018001d0101c06c1a0180016020100380d00c0014020240101d0701b0181500c1401c23068018980112440688c023228410240504408040040380d00c130480603c0c00f2240b03f21419c83)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end TetraBound

/-! ## The small bounds and all possible forms on eight vertices -/

namespace TetraBound

open Finset

lemma b3 : Bound 3 1 := by
  intro B F hb hf
  have hs : F ⊆ B.powersetCard 3 := fun _ he => mem_powersetCard.mpr (hf.size _ he)
  have hh := card_le_card hs
  rw [card_powersetCard,hb] at hh
  exact hh

lemma b4 : Bound 4 3 := by
  intro B F hb hf
  have hs : F ⊆ B.powersetCard 3 := fun _ he => mem_powersetCard.mpr (hf.size _ he)
  have hh := card_lt_card (show F ⊂ B.powersetCard 3 from ⟨hs,hf.avoid B hb⟩)
  rw [card_powersetCard,hb] at hh
  exact Nat.le_of_lt_succ hh

lemma b5 : Bound 5 7 := b4.average 7 (by decide)
lemma b6 : Bound 6 14 := b5.average 14 (by decide)

lemma c3 : Classified 3 1 forms3 := by
  intro B F hb hf h
  obtain ⟨a,b,c,_,_,_,he⟩ := card_eq_three.mp hb
  let f : ℕ → V := fun i => if i = 0 then a else if i = 1 then b else c
  have hi : (range 3).image f = B := by
    have hr : range 3 = {0,1,2} := by decide
    rw [he,hr]
    simp [f]
  have hh : F = {B} := by
    obtain ⟨e,rfl⟩ := card_eq_one.mp h
    obtain ⟨hs,hc⟩ := hf.size e (mem_singleton_self _)
    rw [eq_of_subset_of_card_le hs (hb.trans hc.symm).le]
  refine ⟨[7],by decide,f,by decide,hi,card_image_iff.mp ?_,?_⟩
  · rw [hi,hb,card_range]
  · have ht : bits 7 = range 3 := rangeBits 3
    simp [draw,pic,ht,hi,hh]

lemma c4 : Classified 4 3 forms4 :=
  c3.advance (t:=2) b3 (by simpa [forms3] using cert3_0) (by decide)

lemma c5 : Classified 5 7 forms5 :=
  c4.advance (t:=4) b4 (by simpa [forms4] using cert4_0) (by decide)

lemma c6 : Classified 6 14 forms6 :=
  c5.advance (t:=7) b5 (by simpa [forms5] using cert5_0) (by decide)

lemma b7 : Bound 7 23 :=
  Bound.of_empty (c6.advance (t:=10) b6
    (by simpa [forms6] using cert6_0_extra) (by decide))

lemma c7 : Classified 7 23 forms7 :=
  c6.advance (t:=9) b6 (by simpa [forms6] using cert6_0) (by decide)

lemma c8 : Classified 8 36 forms8 :=
  c7.advance (t:=13) b7 (by
    simp [forms7]
    exact ⟨cert7_0,cert7_1,cert7_2,cert7_3⟩) (by decide)

lemma stop8 : ∀ G ∈ forms8, Stops G := by
  simp [forms8]
  exact ⟨cert8_0,cert8_1,cert8_2,cert8_3,cert8_4,cert8_5⟩

lemma b8 : Bound 8 36 := b7.average 36 (by decide)
lemma b9 : Bound 9 54 := b8.average 54 (by decide)

end TetraBound

/-! ## The two low degree vertices and the common pair -/

namespace TetraBound

open Finset

variable {A : Board} {F : Fam} {a b : V}

lemma other_sum (x : V) (hx : x ∈ A) (h : Clean A F) :
    (∑ y ∈ A.erase x, deg y F) + deg x F = F.card * 3 := by
  rw [sum_erase_add _ _ hx,h.total]

lemma regular (h : Clean A F) (ha : A.card = 9) (hf : F.card = 54)
    (hx : a ∈ A) : (cut a F).card = 36 := by
  have hh : ∑ _x ∈ A.erase a, 18 ≤ ∑ x ∈ A.erase a, deg x F := by
    apply sum_le_sum
    exact fun x hx' => b8.min_deg h ha hf (mem_erase.mp hx').2
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem hx,ha] at hh
  have hlo : 18 ≤ deg a F := b8.min_deg h ha hf hx
  have := other_sum a hx h
  have hs := split_card a F
  omega

lemma twoLow (h : Clean A F) (ha : A.card = 10) (hf : F.card = 76) :
    ∃ a ∈ A, ∃ b ∈ A.erase a, (cut a F).card = 54 ∧ (cut b F).card = 54 := by
  obtain ⟨x,hx,he⟩ := b9.tight (d:=22) h ha hf (by decide)
  by_contra! hbad
  have hh : ∑ _y ∈ A.erase x, 23 ≤ ∑ y ∈ A.erase x, deg y F := by
    apply sum_le_sum
    intro y hy
    have hlo : 22 ≤ deg y F := b9.min_deg h ha hf (mem_erase.mp hy).2
    have hh : (cut y F).card ≠ 54 := by
      intro hh
      exact hbad x hx y hy he hh
    have := split_card y F
    omega
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem hx,ha] at hh
  have := other_sum x hx h
  have hs := split_card x F
  omega

lemma swap_cut (x y : V) (E : Fam) : cut x (cut y E) = cut y (cut x E) := by
  ext e
  simp [cut,and_comm,and_left_comm]

lemma fourCommon (h : Clean A F) (hb : b ∈ A.erase a)
    (hf : F.card = 76) (hc : (cut a F).card = 54) (hd : (cut b F).card = 54)
    (ht : (cut b (cut a F)).card = 36) :
    ∃ W ⊆ (A.erase a).erase b, W.card = 4 ∧ ∀ x ∈ W, ({a,b,x} : Board) ∈ F := by
  let D := (F.filter (fun e => b ∈ e)).filter (fun e => a ∈ e)
  have he : D.card = 4 := by
    have hn := card_filter_add_card_filter_not (s := F.filter (fun e => b ∈ e))
      (fun e => a ∈ e)
    have hs : (F.filter (fun e => b ∈ e)).filter (fun e => a ∉ e) =
        (cut a F).filter (fun e => b ∈ e) := by
      ext e
      simp [cut,and_left_comm,and_comm]
    rw [hs] at hn
    change D.card + deg b (cut a F) = deg b F at hn
    have hx := split_card b F
    have hy := split_card b (cut a F)
    omega
  let W := ((A.erase a).erase b).filter (fun x => ({a,b,x} : Board) ∈ F)
  have hs : D ⊆ W.image (fun x => ({a,b,x} : Board)) := by
    intro e hm
    obtain ⟨hm',ha'⟩ := mem_filter.mp hm
    obtain ⟨he',hb'⟩ := mem_filter.mp hm'
    obtain ⟨hsub,hsize⟩ := h.size e he'
    have hh : b ∈ e.erase a := mem_erase.mpr ⟨(mem_erase.mp hb).1,hb'⟩
    have hh' : ((e.erase a).erase b).card = 1 := by
      rw [card_erase_of_mem hh,card_erase_of_mem ha',hsize]
    obtain ⟨x,hx⟩ := card_eq_one.mp hh'
    have heq : ({a,b,x} : Board) = e := by rw [← hx,insert_erase hh,insert_erase ha']
    have hw : x ∈ (A.erase a).erase b := by
      have hx' : x ∈ (e.erase a).erase b := by rw [hx]; exact mem_singleton_self _
      exact erase_subset_erase _ (erase_subset_erase _ hsub) hx'
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hw,heq.symm ▸ he'⟩,heq⟩
  have hw : 4 ≤ W.card := he ▸ (card_le_card hs).trans card_image_le
  obtain ⟨T,hT,hcT⟩ := exists_subset_card_eq hw
  exact ⟨T,hT.trans (filter_subset _ _),hcT,fun x hx => (mem_filter.mp (hT hx)).2⟩

lemma finalBlock (h : Clean A F) {p : Board} (hab : b ≠ a) (hb : b ∉ p)
    (hp : p.card = 2) (hae : insert a p ∈ F) (hbe : insert b p ∈ F)
    (hw : ∀ x ∈ p, ({a,b,x} : Board) ∈ F) : False := by
  obtain ⟨q,hq,hno⟩ := h.block hae (by simpa using And.intro hab hb : b ∉ insert a p)
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hq
  apply hno
  by_cases hm : a ∈ q
  · have h1 : (q.erase a).card = 1 := by rw [card_erase_of_mem hm,hc]
    obtain ⟨x,hx⟩ := card_eq_one.mp h1
    have ht : x ∈ q.erase a := by rw [hx]; exact mem_singleton_self _
    have hx' : x ∈ p :=
      (mem_insert.mp (hs (mem_erase.mp ht).2)).resolve_left (mem_erase.mp ht).1
    rw [← insert_erase hm,hx,insert_comm]
    exact hw x hx'
  · have hsub : q ⊆ p := by
      intro i hi
      exact (mem_insert.mp (hs hi)).resolve_left (fun he => hm (he ▸ hi))
    rw [eq_of_subset_of_card_le hsub (hp.trans hc.symm).le]
    exact hbe

lemma rejects (h : Clean A F) (ha : A.card = 10) (hf : F.card = 76) : False := by
  obtain ⟨x,hx,y,hy,hcx,hcy⟩ := twoLow h ha hf
  have hy' := (mem_erase.mp hy).2
  have hne := (mem_erase.mp hy).1
  have hx' : x ∈ A.erase y := mem_erase.mpr ⟨hne.symm,hx⟩
  have hax : (A.erase x).card = 9 := by rw [card_erase_of_mem hx,ha]
  have hay : (A.erase y).card = 9 := by rw [card_erase_of_mem hy',ha]
  have hxy : (cut y (cut x F)).card = 36 := regular (h.cut_clean x) hax hcx hy
  have hab : ((A.erase x).erase y).card = 8 := by rw [card_erase_of_mem hy,hax]
  obtain ⟨G,hG,f,hs⟩ := c8 _ _ hab ((h.cut_clean x).cut_clean y) hxy
  obtain ⟨W,hw,hc,hcommon⟩ := fourCommon h hy hf hcx hcy hxy
  have sy : ∀ P, goodPairs 8 P = true →
      Ext 8 18 G P ((A.erase x).erase y) (cut x F) f y := by
    intro P hp
    refine ⟨?_,notMem_erase _ _,hs,?_,by rw [hcx,hxy],hp⟩
    · rw [insert_erase hy]
      exact h.cut_clean x
    · exact fun z hz => b8.min_deg (h.cut_clean x) hax hcx (mem_erase.mp hz).2
  have sx : ∀ P, goodPairs 8 P = true →
      Ext 8 18 G P ((A.erase x).erase y) (cut y F) f x := by
    intro P hp
    rw [erase_right_comm]
    refine ⟨?_,notMem_erase _ _,?_,?_,?_,hp⟩
    · rw [insert_erase hx']
      exact h.cut_clean y
    · rw [erase_right_comm,swap_cut]
      exact hs
    · exact fun z hz => b8.min_deg (h.cut_clean y) hay hcy (mem_erase.mp hz).2
    · rw [swap_cut,hxy,hcy]
  obtain ⟨p,hp,hpc,he,he'⟩ := stop8 G hG _ _ _ _ _ _ _ hw hc sx sy
  exact finalBlock h hne (fun hm => (notMem_erase _ _) (hw (hp hm))) hpc
    (mem_filter.mp he).1 (mem_filter.mp he').1 (fun z hz => hcommon z (hp hz))

lemma ten : Bound 10 75 := by
  intro B E hb he
  by_contra! hbad
  obtain ⟨D,hs,hd⟩ := exists_subset_card_eq (show 76 ≤ E.card by omega)
  exact rejects ⟨fun e h => he.size e (hs h),fun K h ht => he.avoid K h (ht.trans hs)⟩ hb hd

end TetraBound

theorem OMA.solution : OMA.R_opg_turans_problem_for_hypergraphs_R1_H1_R1_H2_R1.H1 := by
  intro F hu hf
  exact TetraBound.ten Finset.univ F (by decide)
    ⟨fun e he => ⟨Finset.subset_univ _,hu e he⟩,hf⟩

