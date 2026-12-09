import Research.SophieGermainCoverFoundation

/-!
# Certificates for an arbitrary finite window of translated integers

The table records possible primes and residue classes containing at least
three shifts. It may use any whole number of bytes for its finite masks.
A verified search proves that some shift in the root mask escapes every
prime set of the stated size. The window and search certificates may be
constructed independently.
-/

namespace SophieCoveringWindow

open Finset
open SophieCoveringHigher (States Deck Bonuses allowed hits slots residueCount triple_slot)

class Window where
  bytes : ℕ
  shifts : List ℕ
  factors : List ℕ
  commonMultiple : ℕ
  buckets : Deck
  denseTable : List (ℕ × List ℕ)

variable [W : Window]

abbrev offsets := W.shifts
abbrev factors := W.factors
abbrev commonMultiple := W.commonMultiple
abbrev buckets := W.buckets

set_option maxRecDepth 32768

def points (m : ℕ) : Finset ℕ := (range (8*W.bytes)).filter fun i => m.testBit i
private def sumBits (width m : ℕ) := ∑ i ∈ range width, (m.testBit i).toNat

-- The four-bit digit in position j holds the number of set bits in byte j.
private def nibbleTable : ℕ := 95125173855764218123276304889944061997689682402263585766959741291920687686033329201817409157123347502415384089435969498586180241031507595463600295898153685276653211633572815512294064538494957912327413386667662218713394765509704508661031522276467630197481635010039778342554499416459730172574551513689147646224
private def byteWeight (m : ℕ) := (nibbleTable >>> (4*(m%256))) % 16
private def weight : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, m => byteWeight m + weight k (m >>> 8)

omit W in
private theorem byte_correct (m : ℕ) : byteWeight m = sumBits 8 m := by
  have small : ∀ j : Fin 256, byteWeight j = sumBits 8 j := by decide +kernel
  have h := small ⟨m%256, Nat.mod_lt _ (by decide)⟩
  change byteWeight (m%256) = sumBits 8 (m%256) at h
  rw [show byteWeight (m%256) = byteWeight m by simp [byteWeight]] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i hi
  change ((m % 2^8).testBit i).toNat = _
  rw [Nat.testBit_mod_two_pow m 8 i]
  simp [Finset.mem_range.mp hi]

omit W in
private theorem weight_correct (k m : ℕ) : weight k m = sumBits (8*k) m := by
  induction k generalizing m with
  | zero => simp [weight,sumBits]
  | succ k ih =>
    rw [weight, byte_correct, ih]
    simp only [sumBits, show 8*(k+1)=8+8*k by omega, Finset.sum_range_add, Nat.testBit_shiftRight]

private theorem points_card (m : ℕ) : (points m).card = weight W.bytes m := by
  rw [weight_correct]
  simp only [points, sumBits, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i hi
  cases m.testBit i <;> rfl

private theorem points_and (a b : ℕ) : points (a &&& b) = points a ∩ points b := by
  ext i
  simp [points]
  tauto

private theorem points_remove (a b : ℕ) : points (a ^^^ (a &&& b)) = points a \ points b := by
  ext i
  simp only [points, mem_filter, mem_range, Nat.testBit_xor, Nat.testBit_and, mem_sdiff]
  cases a.testBit i <;> cases b.testBit i <;> simp


private def off (i : ℕ) := offsets.getD i 0





private def bonus (p : ℕ) : Bonuses → ℕ
  | [] => 0
  | (q,x) :: bs => (if p=q then x else 0) + bonus p bs

omit W in
private theorem sum_bonus (P : Finset ℕ) (bs : Bonuses) :
    (∑ p ∈ P, bonus p bs) ≤ (bs.map Prod.snd).sum := by
  induction bs with
  | nil => simp [bonus]
  | cons pair bs ih =>
    obtain ⟨q,x⟩ := pair
    simp only [bonus,Finset.sum_add_distrib,List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ ih
    by_cases hq : q ∈ P <;> simp [hq]

omit W in
private theorem validState {f : ℕ → ℕ → ℕ → ℕ → Bonuses → Bool} {tree : States} {a b : ℕ}
    (hv : tree.all f = true) (hh : tree.has a b = true) : ∃ v t bs, f a b v t bs = true := by
  induction tree with
  | empty => simp [States.has] at hh
  | node m u v t bs l r hl hr =>
    simp only [States.all, Bool.and_eq_true] at hv
    simp only [States.has] at hh
    split at hh
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨v,t,bs,hv.1.1⟩
    · split at hh
      · exact hl hv.1.2 hh
      · exact hr hv.2 hh

private def atMost : ℕ → ℕ → Bool
  | 0, x => decide (x = 0)
  | k+1, x => decide (x = 0) || atMost k (x &&& (x-1))

omit W in
private theorem lose_one (x : ℕ) :
    x.bitIndices.length ≤ (x &&& (x-1)).bitIndices.length+1 := by
  induction x using Nat.binaryRec with
  | zero => decide
  | bit b n ih =>
    cases b with
    | false =>
      cases n with
      | zero => decide
      | succ n =>
        have h : Nat.bit false (n+1) - 1 = Nat.bit true n := by
          simp; omega
        rw [h, Nat.land_bit]
        change (Nat.bit false (n+1)).bitIndices.length ≤ (Nat.bit false ((n+1) &&& n)).bitIndices.length+1
        simp only [Nat.bitIndices_bit_false, List.length_map]
        simpa using ih
    | true =>
      have h : Nat.bit true n - 1 = Nat.bit false n := by
        simp
      rw [h, Nat.land_bit]
      simp

omit W in
private theorem atMost_sound {k x : ℕ} (h : atMost k x = true) : x.bitIndices.length ≤ k := by
  induction k generalizing x with
  | zero =>
    have := of_decide_eq_true h
    simp_all
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp h with hx | rest
    · have := of_decide_eq_true hx
      simp_all
    · exact (lose_one x).trans (Nat.add_le_add_right (ih rest) 1)

private theorem points_small {k x : ℕ} (h : atMost k x = true) :
    ((Finset.range (8*W.bytes)).filter (fun i => x.testBit i)).card ≤ k := by
  have sub : (Finset.range (8*W.bytes)).filter (fun i => x.testBit i) ⊆ x.bitIndices.toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (Nat.mem_bitIndices.mpr (Finset.mem_filter.mp hi).2)
  exact (Finset.card_le_card sub).trans (List.toFinset_card_le _ |>.trans (atMost_sound h))


private def chosen (m v : ℕ) := if v=0 then m else m &&& v
private theorem chosen_sub (m v : ℕ) : points (chosen m v) ⊆ points m := by
  by_cases h : v=0
  · simp [chosen,h]
  · simp only [chosen,if_neg h,points_and]; exact Finset.inter_subset_left

def step (deck : Deck) (d : ℕ) (next : States) (m u v t : ℕ) (bs : Bonuses) : Bool :=
  let z := chosen m v
  decide (2 ≤ t ∧ d*t + (bs.map Prod.snd).sum < weight W.bytes z) &&
    deck.all fun (cap,gs) => decide (cap ≤ t) || gs.all fun (p,_,g) =>
      let limit := t + bonus p bs
      decide (p ∣ u) || decide (cap ≤ limit) || atMost limit (z &&& g) ||
        next.has (m ^^^ (m &&& g)) (p*u)

private def nextLayer (ts : List States) := ts.headD States.empty

omit W in
private theorem allowed_eq (ts : List States) (m u : ℕ) :
    allowed ts m u = (nextLayer ts).has m u := by cases ts <;> rfl

def audited (deck : Deck) : List States → Prop
  | [] => True
  | t :: ts => t.all (step deck (ts.length+1) (nextLayer ts)) = true ∧ audited deck ts

private theorem over_budget {s P : Finset ℕ} {n d t : ℕ} {bs : Bonuses}
    (hs : d*t + (bs.map Prod.snd).sum < s.card) (hP : P.card ≤ d)
    (hcover : ∀ i ∈ s, ∃ p ∈ P, p ∣ n+off i) :
    ∃ p ∈ P, t + bonus p bs < (s.filter (fun i => p ∣ n+off i)).card := by
  by_contra! h
  have sub : s ⊆ P.biUnion (fun p => s.filter fun i => p ∣ n+off i) := by
    intro i hi
    obtain ⟨p,hp,hd⟩ := hcover i hi
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hi,hd⟩⟩
  have hh := ((card_le_card sub).trans card_biUnion_le).trans (Finset.sum_le_sum h)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hh
  exact hs.not_ge (hh.trans (Nat.add_le_add (Nat.mul_le_mul_right t hP) (sum_bonus P bs)))

private theorem search_sound {n : ℕ} {deck : Deck}
    (complete : ∀ m p : ℕ, p.Prime → 2 < ((points m).filter (fun i => p ∣ n+off i)).card →
      ∃ cap gs b g, (cap,gs) ∈ deck ∧ (p,b,g) ∈ gs ∧ (points g).card ≤ cap ∧
        ∀ i ∈ points m, i ∈ points g ↔ p ∣ n+off i)
    (ts : List States) {m u : ℕ} {P : Finset ℕ}
    (hu : ∀ p ∈ P, ¬p ∣ u) (hP : ∀ p ∈ P, Nat.Prime p) (hr : P.card ≤ ts.length)
    (hv : audited deck ts) (hm : allowed ts m u = true) :
    ∃ i ∈ points m, ∀ p ∈ P, ¬p ∣ n+off i := by
  induction ts generalizing m u P with
  | nil => simp [allowed] at hm
  | cons t ts ih =>
    by_contra! h
    obtain ⟨v,t,bs,hstep⟩ := validState hv.1 hm
    obtain ⟨hsz,hall⟩ := Bool.and_eq_true_iff.mp hstep
    obtain ⟨ht,hs⟩ := of_decide_eq_true hsz
    rw [← points_card] at hs
    let z := chosen m v
    have sub : points z ⊆ points m := chosen_sub m v
    obtain ⟨p,hp,hd⟩ := over_budget hs hr (fun i hi => h i (sub hi))
    change t + bonus p bs < ((points z).filter (fun i => p ∣ n+off i)).card at hd
    have leHits : ((points z).filter (fun i => p ∣ n+off i)).card ≤
        ((points m).filter (fun i => p ∣ n+off i)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ sub)
    obtain ⟨cap,gs,b,g,hgs,hg,hcap,heq⟩ := complete m p (hP p hp)
      (show 2 < ((points m).filter (fun i => p ∣ n+off i)).card by omega)
    have he : (points z).filter (fun i => p ∣ n+off i) = points z ∩ points g := by
      ext i
      simp only [mem_filter,mem_inter]
      exact and_congr_right fun hi => (heq i (sub hi)).symm
    change t + bonus p bs < ((points z).filter (fun i => p ∣ n+off i)).card at hd
    rw [he] at hd
    have hcap' := hd.trans_le ((card_le_card inter_subset_right).trans hcap)
    have hct : t < cap := by omega
    have hbucket := List.all_eq_true.mp hall (cap,gs) hgs
    have hin : gs.all (fun (q,_,v) => decide (q ∣ u) || decide (cap ≤ t + bonus q bs) ||
      atMost (t + bonus q bs) (z &&& v) ||
      (nextLayer ts).has (m ^^^ (m &&& v)) (q*u)) = true := by
      simpa [Nat.not_le.mpr hct] using hbucket
    have hbranch := List.all_eq_true.mp hin (p,b,g) hg
    rw [← points_and] at hd
    have fs : atMost (t+bonus p bs) (z &&& g) = false := by
      cases hh : atMost (t+bonus p bs) (z &&& g) with
      | false => rfl
      | true => exact False.elim (hd.not_ge (points_small hh))
    have hrec : allowed ts (m ^^^ (m &&& g)) (p*u) = true := by
      rw [allowed_eq]
      simpa [hu p hp, Nat.not_le.mpr hcap', fs] using hbranch
    have hfree (q : ℕ) (hq : q ∈ P.erase p) : ¬q ∣ p*u := by
      obtain ⟨hne,hq⟩ := mem_erase.mp hq
      intro dvd
      rcases (hP q hq).dvd_mul.mp dvd with dvd | dvd
      · exact hne (((hP p hp).dvd_iff_eq (hP q hq).ne_one).mp dvd).symm
      · exact hu q hq dvd
    obtain ⟨i,hi,hrem⟩ := ih hfree (by grind)
      (by simp [card_erase_of_mem hp]; simp at hr; omega) hv.2 hrec
    obtain ⟨him,hig⟩ := mem_sdiff.mp (points_remove m g ▸ hi)
    obtain ⟨q,hq,hqd⟩ := h i him
    by_cases hqp : q = p
    · exact hig ((heq i him).2 (hqp ▸ hqd))
    · exact hrem q (mem_erase.mpr ⟨hqp,hq⟩) hqd

private def maskClass (p b : ℕ) (L : List ℕ) : ℕ :=
  L.foldr (fun a m => Nat.bit (decide (a%p=b)) m) 0

omit W in
private theorem maskClass_bit {p b i : ℕ} {L : List ℕ} (hi : i < L.length) :
    (maskClass p b L).testBit i = decide (L.getD i 0 % p = b) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x L ih =>
    cases i with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ i =>
      change (Nat.bit _ (maskClass p b L)).testBit (i+1) = _
      rw [Nat.testBit_bit_succ]
      exact ih (by simpa using hi)

omit W in
private theorem listHas (L : List ℕ) (p : ℕ) (hp : p.Prime) :
    (∀ q ∈ L, q.Prime) → p ∣ L.prod → p ∈ L := by
  induction L with
  | nil => simp [hp.not_dvd_one]
  | cons a L ih =>
    intro hs h
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with h | h
    · exact List.mem_cons.mpr (.inl (((hs a (by simp)).dvd_iff_eq hp.ne_one).mp h).symm)
    · exact List.mem_cons_of_mem a (ih (by grind) h)

private def auditProducts (M : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | t, d :: ds => decide (M % (Nat.gcd t d) = 0) && auditProducts M (t*d) ds

omit W in
private theorem prime_hits_at_most_once {p M : ℕ} (hp : p.Prime) (hM : ¬p ∣ M)
    (ds : List ℕ) (t : ℕ) (ok : auditProducts M t ds = true) :
    (if p ∣ t then 1 else 0) + (ds.filter (fun x => decide (p ∣ x))).length ≤ 1 := by
  induction ds generalizing t with
  | nil => by_cases ht : p ∣ t <;> simp [ht]
  | cons d ds ih =>
    obtain ⟨hdiv,tail⟩ := Bool.and_eq_true_iff.mp ok
    have mult : t.gcd d ∣ M := Nat.dvd_of_mod_eq_zero (of_decide_eq_true hdiv)
    have h := ih (t*d) tail
    by_cases hd : p ∣ d
    · have ht : ¬p ∣ t := fun hh => hM ((Nat.dvd_gcd hh hd).trans mult)
      have htd : p ∣ t*d := dvd_mul_of_dvd_right hd t
      simp [hd,ht,htd] at h ⊢
      omega
    · have eq : p ∣ t*d ↔ p ∣ t := by simp [hp.dvd_mul,hd]
      simp [hd,eq] at h ⊢
      exact h

private def diffs (a : ℕ) (L : List ℕ) :=
  (L.filter (fun b => decide (a < b))).map (fun b => b-a)

omit W in
private theorem divides_on_triple {p M a b c : ℕ} {L : List ℕ} (hp : p.Prime)
    (ab : a < b) (bc : b < c) (hb : b ∈ L) (hc : c ∈ L) (db : p ∣ b-a) (dc : p ∣ c-a)
    (ok : auditProducts M 1 (diffs a L) = true) : p ∣ M := by
  by_contra hM
  have h := prime_hits_at_most_once hp hM _ _ ok
  let xs := (diffs a L).filter (fun d => decide (p ∣ d))
  have hin (y : ℕ) (hay : a < y) (hy : y ∈ L) (hd : p ∣ y-a) : y-a ∈ xs.toFinset := by
    simp only [xs, diffs, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, List.mem_map]
    exact ⟨⟨y, ⟨hy,hay⟩,rfl⟩,hd⟩
  have hs : 1 < xs.toFinset.card := Finset.one_lt_card.mpr
    ⟨_,hin b ab hb db,_,hin c (ab.trans bc) hc dc,by omega⟩
  have hl := hs.trans_le (List.toFinset_card_le xs)
  simp only [hp.not_dvd_one, if_false, zero_add] at h
  exact (not_lt_of_ge h) hl

def gcdRow (L : List ℕ) (M a : ℕ) : Bool := auditProducts M 1 (diffs a L)

private def denseResidues (p : ℕ) := (W.denseTable.lookup p).getD []

def checkPrime (L : List ℕ) (p : ℕ) : Bool :=
  let rows := denseResidues p
  let triple := (hits p L).2.2
  decide (triple &&& slots rows = triple) && rows.all fun b =>
    let g := maskClass p b L
    buckets.any fun (cap,gs) => decide (weight W.bytes g ≤ cap) && gs.contains (p,b,g)

omit W in
private theorem sorted_three {s : Finset ℕ} (h : 2 < s.card) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a < b ∧ b < c := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
  grind

private theorem all_classes {n : ℕ}
    (size : offsets.length = 8*W.bytes)
    (increasing : ∀ i j, i < j → j < 8*W.bytes → off i < off j)
    (hM : factors.prod = commonMultiple) (hpall : ∀ q ∈ factors, Nat.Prime q)
    (gcdRows : offsets.all (gcdRow offsets commonMultiple) = true)
    (primeRows : factors.all (checkPrime offsets) = true)
    (m p : ℕ) (hp : p.Prime) (hm : 2 < ((points m).filter (fun i => p ∣ n+off i)).card) :
    ∃ cap gs b g, (cap,gs) ∈ buckets ∧ (p,b,g) ∈ gs ∧ (points g).card ≤ cap ∧
      ∀ i ∈ points m, i ∈ points g ↔ p ∣ n+off i := by
  obtain ⟨i,hi,j,hj,k,hk,hij,hjk⟩ := sorted_three hm
  obtain ⟨hi,di⟩ := mem_filter.mp hi
  obtain ⟨hj,dj⟩ := mem_filter.mp hj
  obtain ⟨hk,dk⟩ := mem_filter.mp hk
  have bounded {x} (hx : x ∈ points m) : x < 8*W.bytes := mem_range.mp (mem_filter.mp hx).1
  have inList {x} (hx : x ∈ points m) : off x ∈ offsets := by
    have hlt : x < offsets.length := size ▸ bounded hx
    change offsets.getD x 0 ∈ _
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt
  have eqv (x : ℕ) : off x % p = off i % p ↔ p ∣ n+off x := by
    change off x ≡ off i [MOD p] ↔ _
    have hz := Nat.modEq_zero_iff_dvd.mpr di
    exact ⟨fun h => Nat.modEq_zero_iff_dvd.mp ((h.add_left n).trans hz),
      fun h => Nat.ModEq.add_left_cancel' n ((Nat.modEq_zero_iff_dvd.mpr h).trans hz.symm)⟩
  have ab := increasing i j hij (bounded hj)
  have bc := increasing j k hjk (bounded hk)
  have hrow := List.all_eq_true.mp gcdRows (off i) (inList hi)
  have hd : p ∣ commonMultiple := divides_on_triple hp ab bc (inList hj) (inList hk)
    (Nat.ModEq.dvd' ((eqv j).2 dj).symm) (Nat.ModEq.dvd' ((eqv k).2 dk).symm) hrow
  rw [← hM] at hd
  have hFactor := listHas _ p hp hpall hd
  let b := off i%p
  let g := maskClass p b offsets
  have heq (x) (hx : x ∈ points m) : x ∈ points g ↔ p ∣ n+off x := by
    have bx := bounded hx
    have hx' : x < offsets.length := size ▸ bx
    simp only [points,mem_filter,mem_range,g,maskClass_bit hx',decide_eq_true_eq]
    exact ⟨fun h => (eqv x).1 h.2, fun h => ⟨bx,(eqv x).2 h⟩⟩
  let Q := offsets.filter (fun x => decide (x%p=b))
  have inQ (x : ℕ) (hx : x ∈ points m) (dx : p ∣ n+off x) : off x ∈ Q.toFinset := by
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    exact ⟨inList hx, by simpa [b] using (eqv x).2 dx⟩
  have card3 : 2 < Q.toFinset.card := Finset.two_lt_card_iff.mpr
    ⟨off i,off j,off k,inQ i hi di,inQ j hj dj,inQ k hk dk,ab.ne,(ab.trans bc).ne,bc.ne⟩
  have cnt : 3 ≤ residueCount p b offsets := card3.trans_le (List.toFinset_card_le Q)
  obtain ⟨tr,all⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp primeRows _ hFactor)
  have hit : b ∈ denseResidues p := triple_slot cnt (of_decide_eq_true tr)
  have row := List.all_eq_true.mp all b hit
  change buckets.any (fun (cap,gs) => decide (weight W.bytes g ≤ cap) && gs.contains (p,b,g)) = true at row
  obtain ⟨⟨cap,gs⟩,hb,hpair⟩ := List.any_eq_true.mp row
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at hpair
  exact ⟨cap,gs,b,g,hb,hpair.2,(points_card g) ▸ hpair.1,heq⟩




/-- A checked residue table and search tree certify a finite escape bound
for arbitrary translates of a strictly increasing list. -/
theorem escape_with_rows
    (size : offsets.length = 8*W.bytes)
    (increasing : ∀ i j, i < j → j < 8*W.bytes → offsets.getD i 0 < offsets.getD j 0)
    (product_ok : factors.prod = commonMultiple) (primes_ok : ∀ p ∈ factors, Nat.Prime p)
    (checkGcd : offsets.all (gcdRow offsets commonMultiple) = true)
    (checkRows : factors.all (checkPrime offsets) = true) {K : ℕ} (ts : List States)
    (certified : audited buckets ts) (start : allowed ts (2^K-1) 1 = true)
    (root : points (2^K-1) = range K) (n : ℕ) (P : Finset ℕ)
    (hp : ∀ q ∈ P, Nat.Prime q) (hr : P.card ≤ ts.length) :
    ∃ i < K, ∀ q ∈ P, ¬q ∣ n + offsets.getD i 0 := by
  obtain ⟨i,hi,he⟩ := search_sound (all_classes size increasing product_ok primes_ok checkGcd checkRows)
    ts (fun q hq => (hp q hq).not_dvd_one) hp hr certified start (n := n)
  exact ⟨i,mem_range.mp (root ▸ hi),he⟩

end SophieCoveringWindow

#print axioms SophieCoveringWindow.escape_with_rows
