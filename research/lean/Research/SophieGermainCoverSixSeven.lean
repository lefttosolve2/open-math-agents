import Research.SophieGermainProgressionExamples

/-!
# Residue covers for the first 47 and 64 Sophie Germain prefix sums

Any cover of `k` remaining offsets by `d` primes has a residue class containing at
least `k / d` offsets. At every state used here that class contains at least three.
A prime hitting three offsets divides the gcd of two differences, so a common
multiple of all such gcds yields a finite list of possible primes. Each class is
encoded by its 64-bit membership mask.

The finite certificate stores the remaining mask and the product of the primes
already used. Each search step checks every class large enough to be the one
provided by the counting argument. The next layer contains every resulting
state. A balanced tree shares states reached by different orders of choices.
-/

namespace SophieCoveringMasks

open Finset

private def points (m : ℕ) : Finset ℕ := (range 64).filter fun i => m.testBit i
private def sumBits (width m : ℕ) := ∑ i ∈ range width, (m.testBit i).toNat

-- The four-bit digit in position j holds the number of set bits in byte j.
private def nibbleTable : ℕ := 95125173855764218123276304889944061997689682402263585766959741291920687686033329201817409157123347502415384089435969498586180241031507595463600295898153685276653211633572815512294064538494957912327413386667662218713394765509704508661031522276467630197481635010039778342554499416459730172574551513689147646224
private def byteWeight (m : ℕ) := (nibbleTable >>> (4*(m%256))) % 16
private def weight : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, m => byteWeight m + weight k (m >>> 8)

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

private theorem weight_correct (k m : ℕ) : weight k m = sumBits (8*k) m := by
  induction k generalizing m with
  | zero => simp [weight,sumBits]
  | succ k ih =>
    rw [weight, byte_correct, ih]
    simp only [sumBits, show 8*(k+1)=8+8*k by omega, Finset.sum_range_add, Nat.testBit_shiftRight]

private theorem points_card (m : ℕ) : (points m).card = weight 8 m := by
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

private def off (i : ℕ) := A066818.first64Offsets.getD i 0

private abbrev Deck := List (ℕ × List (ℕ × ℕ × ℕ))

private inductive States where
  | empty
  | node (m u : ℕ) (left right : States)

private def States.has : States → ℕ → ℕ → Bool
  | .empty, _, _ => false
  | .node m u l r, a, b =>
    if a = m && b = u then true else if a < m || (a = m && b < u) then l.has a b else r.has a b

private def States.all (f : ℕ → ℕ → Bool) : States → Bool
  | .empty => true
  | .node m u l r => f m u && l.all f && r.all f

private theorem States.valid_of_has {f : ℕ → ℕ → Bool} {t : States} {a b : ℕ}
    (hv : t.all f = true) (hh : t.has a b = true) : f a b = true := by
  induction t with
  | empty => simp [States.has] at hh
  | node m u l r hl hr =>
    simp only [States.all, Bool.and_eq_true] at hv
    simp only [States.has] at hh
    split at hh
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact hv.1.1
    · split at hh
      · exact hl hv.1.2 hh
      · exact hr hv.2 hh

private def step (deck : Deck) (d : ℕ) (next : States) (m u : ℕ) : Bool :=
  let n := weight 8 m
  decide (2*d < n) && deck.all fun (cap,gs) =>
    decide (d*cap<n) || gs.all fun (p,_,g) =>
      decide (p ∣ u) || decide (d*weight 8 (m &&& g)<n) || next.has (m ^^^ (m &&& g)) (p*u)

private def allowed : List States → ℕ → ℕ → Bool
  | [], _, _ => false
  | t :: _, m, u => t.has m u

private def nextLayer (ts : List States) := ts.headD States.empty

private theorem allowed_eq (ts : List States) (m u : ℕ) :
    allowed ts m u = (nextLayer ts).has m u := by cases ts <;> rfl

private def audited (deck : Deck) : List States → Prop
  | [] => True
  | t :: ts => t.all (step deck (ts.length+1) (nextLayer ts)) = true ∧ audited deck ts

private theorem densest {s P : Finset ℕ} {n r : ℕ} (hs : r < s.card) (hP : P.card ≤ r)
    (hcover : ∀ i ∈ s, ∃ p ∈ P, p ∣ n+off i) :
    ∃ p ∈ P, s.card ≤ r * (s.filter (fun i => p ∣ n+off i)).card := by
  by_contra! h
  have sub : s ⊆ P.biUnion (fun p => s.filter fun i => p ∣ n+off i) := by
    intro i hi
    obtain ⟨p,hp,hd⟩ := hcover i hi
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hi,hd⟩⟩
  have hsum := (card_le_card sub).trans card_biUnion_le
  have hne : P.Nonempty := by
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < s.card)
    obtain ⟨p,hp,_⟩ := hcover x hx
    exact ⟨p,hp⟩
  have hlt := sum_lt_sum_of_nonempty hne h
  rw [← mul_sum, sum_const, nsmul_eq_mul] at hlt
  exact (not_lt_of_ge ((Nat.mul_le_mul_left r hsum).trans' (Nat.mul_le_mul_right s.card hP))) hlt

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
    have hstep := States.valid_of_has hv.1 hm
    obtain ⟨hsz,hall⟩ := Bool.and_eq_true_iff.mp hstep
    let r := ts.length
    have hsz' : 2*(r+1) < (points m).card := by rw [points_card]; exact of_decide_eq_true hsz
    obtain ⟨p,hp,hd⟩ := densest (by omega : r+1 < (points m).card) hr h
    have h₂ : 2 < ((points m).filter (fun i => p ∣ n+off i)).card := by
      by_contra! hsmall
      have := hd.trans (Nat.mul_le_mul_left (r+1) hsmall)
      omega
    obtain ⟨cap,gs,b,g,hgs,hg,hcap,heq⟩ := complete m p (hP p hp) h₂
    have he : (points m).filter (fun i => p ∣ n+off i) = points m ∩ points g := by
      ext i
      simp only [mem_filter,mem_inter]
      exact and_congr_right fun hi => (heq i hi).symm
    rw [he] at hd
    have hglobal := hd.trans (Nat.mul_le_mul_left (r+1) ((card_le_card inter_subset_right).trans hcap))
    have hbucket := List.all_eq_true.mp hall (cap,gs) hgs
    rw [points_card] at hglobal
    have hin : gs.all (fun (q,_,v) => decide (q ∣ u) || decide ((r+1)*weight 8 (m &&& v)<weight 8 m) ||
      (nextLayer ts).has (m ^^^ (m &&& v)) (q*u)) = true := by
      simpa [r, Nat.not_lt_of_ge (show weight 8 m ≤ (ts.length+1)*cap from hglobal)] using hbucket
    have hbranch := List.all_eq_true.mp hin (p,b,g) hg
    rw [← points_and,points_card,points_card] at hd
    have hrec : allowed ts (m ^^^ (m &&& g)) (p*u) = true := by
      rw [allowed_eq]
      simpa [hu p hp, Nat.not_lt_of_ge hd] using hbranch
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
-- Arithmetic and residue-class certificates for the first 64 offsets.
private def commonMultiple : ℕ := 780679703649416341011944824333532455855720637832296769251577109216441810798328321509642063330921264796434672368893866589988854046348654684593901826104000
private def factors : List ℕ := [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 5, 7, 7, 11, 11, 13, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 163, 167, 179, 191, 193, 197, 199, 211, 227, 233, 239, 251, 257, 269, 271, 281, 337, 379, 449, 457, 487, 509, 541, 577, 617, 641, 677, 809, 907, 1217, 1423, 2707, 3457]
private def buckets : List (ℕ × List (ℕ × ℕ × ℕ)) :=
  [(32, [(2, 0, 6148914691236517205), (2, 1, 12297829382473034410)]),
   (22, [(3, 2, 2635249153387078803)]),
   (21, [(3, 1, 5270498306774157604), (3, 0, 10540996613548315208)]),
   (15, [(5, 2, 5278228976984130689)]),
   (14, [(5, 0, 1155914444019343622)]),
   (13, [(7, 2, 2305984297685026897)]),
   (12, [(5, 1, 9224797025954975752), (5, 3, 184652672178653216), (7, 0, 6071494689544998920)]),
   (11, [(5, 4, 2603150954572448336)]),
   (10, [(11, 0, 20415809216063504)]),
   (9, [(7, 3, 9046936293212708), (13, 5, 4614008255743000594), (17, 5, 18313466211469346)]),
   (8, [(7, 5, 40534664993046786), (7, 1, 144133884077572096), (11, 1, 5188219475954107392), (13, 3, 72620548842193152), (19, 2, 4521192384167945), (31, 5, 2324174067076702210)]),
   (7, [(7, 6, 577868135781122176), (7, 4, 9297681465334572032), (11, 2, 10520426321727717505), (11, 10, 5066550924017676), (11, 3, 1165484540624896)]),
   (6, [(13, 10, 576460761967100996), (13, 0, 288371680643907584), (17, 4, 10376295749074829320), (17, 8, 571820134633472), (19, 6, 72339069098655760), (29, 0, 72640343824138240)]),
   (5, [(11, 4, 72057628431237184), (13, 8, 18018796556009512), (17, 3, 2310526928748019712), (19, 5, 1152965485071974402), (19, 1, 9223372184091623424), (23, 21, 72057662761599000), (23, 16, 9232380344479514624), (29, 7, 1153062516977311744), (29, 16, 2449966993517314048), (31, 18, 36099174621512704), (37, 36, 288239172781735968), (37, 19, 2251808539934848), (53, 8, 140737505198272), (53, 47, 73183511133159424), (59, 55, 290482178247098432)]),
   (4, [(11, 5, 9007749018943490), (11, 7, 36310271995936800), (11, 8, 288230651029623040), (11, 9, 1104343466496), (11, 6, 2305843026527813632), (13, 2, 4512395720396801), (13, 11, 1152921504607111296), (13, 12, 36310271995748352), (13, 7, 9223374236146499584), (13, 4, 9024929013956608), (13, 9, 2305879567975317504), (17, 10, 16778260), (17, 14, 36099182943010944), (17, 9, 4611686018729902080), (17, 6, 298364574824923136), (19, 0, 288300749190856768), (19, 15, 2251799813690496), (19, 3, 4611687117943210240), (19, 11, 2323861840129425408), (23, 2, 4504149383217153), (23, 22, 137440018496), (23, 6, 2260870784614528), (23, 15, 2199056819200), (23, 7, 576478346771169280), (29, 5, 576465219069411330), (29, 3, 1126037345863680), (29, 13, 4503599711518720), (31, 2, 36507222273), (31, 12, 1153062242095206528), (31, 26, 144115188679868416), (31, 22, 4611703610647248896), (37, 7, 68222992), (37, 28, 4466765990144), (37, 6, 306184704), (37, 16, 1152921505680609280), (41, 10, 141837067091972), (41, 3, 2149580944), (41, 32, 1125899940397152), (43, 10, 141012903133188), (43, 35, 43016782080), (43, 23, 144678275468492800), (47, 16, 4620694317193887744), (47, 46, 8806863994880), (53, 21, 274880004616), (53, 34, 9223373136366444544), (61, 8, 1224979099986952192), (73, 59, 9511637597378584576), (83, 1, 150995328), (97, 44, 2306410357213626384), (107, 7, 17592454484032), (151, 16, 34628436096)]),
   (3, [(13, 1, 36507222528), (13, 6, 145241087991087104), (17, 12, 8388928), (17, 16, 72057594037961216), (17, 0, 274877980672), (17, 13, 144115190223470592), (17, 11, 549761056768), (17, 7, 576460786730270720), (19, 10, 557060), (19, 16, 576460752303424032), (19, 4, 565148976685056), (19, 7, 153263124818952192), (23, 4, 10485792), (23, 20, 17179873536), (23, 8, 537397248), (23, 11, 1125934266646528), (23, 14, 281479271940096), (23, 1, 2323857408796917760), (29, 2, 268439553), (29, 15, 8388656), (29, 22, 4295098496), (29, 25, 38280596832681984), (31, 21, 17179869256), (31, 8, 10133099163680768), (31, 14, 9223373136374792192), (31, 16, 72620544125566976), (37, 5, 137447342082), (37, 21, 9007199255003144), (37, 15, 90071992564187136), (37, 20, 2306406508922929152), (37, 11, 5192650370358181888), (41, 4, 655616), (41, 33, 2251800082128896), (41, 19, 4620693217682145280), (41, 6, 2305845208236982272), (41, 40, 72061992084504576), (41, 39, 8864812761088), (43, 5, 5368709122), (43, 1, 35184405643280), (43, 30, 4398047559712), (43, 14, 2954361355555045376), (47, 10, 18014398509482500), (47, 21, 2882303761517117448), (47, 26, 524448), (47, 19, 17729624999936), (47, 13, 5066549584986112), (47, 18, 144431847424655360), (53, 2, 17592320262145), (53, 10, 288230376151973892), (53, 20, 9570149208162336), (53, 38, 8796093546752), (53, 28, 4398050706432), (53, 13, 36028799166464000), (59, 5, 81922), (59, 10, 275414777860), (59, 44, 1073742352), (59, 50, 4611690416473907200), (59, 4, 76021760), (59, 53, 9570286647115776), (61, 12, 33620000), (61, 34, 2305843009213696512), (61, 19, 1161084279062528), (61, 56, 2214854656), (61, 18, 9943947977234055168), (67, 10, 2251799830462468), (67, 49, 2305843558969508096), (67, 50, 570426368), (67, 64, 288511851128430592), (67, 57, 142936511676416), (71, 5, 9241386435364257794), (71, 61, 1125900041076736), (71, 13, 72057731477929984), (71, 11, 1441151880762753024), (71, 4, 18142210293760), (73, 21, 17179869320), (73, 31, 134234368), (79, 23, 4611721202799477248), (79, 49, 36310276290641920), (83, 21, 70368744243208), (83, 43, 1152921779485802496), (83, 48, 282591668207616), (83, 78, 4611704160369246208), (83, 72, 9241388634387513344), (89, 72, 4195072), (89, 69, 1152956688979066880), (89, 20, 2251800082644992), (89, 65, 563504004202496), (97, 1, 8423424), (101, 44, 567347999932432), (101, 46, 1152921505143750656), (101, 70, 73016541184), (103, 8, 1099513733120), (107, 9, 144396663060955136), (109, 5, 562949953421378), (113, 18, 8657045504), (127, 123, 288511851128422656), (131, 21, 288230376285929480), (131, 119, 72061992084439296), (137, 5, 2449958197289549826), (137, 21, 1170935903116328968), (137, 102, 154627211264), (139, 2, 1152921504607895553), (139, 35, 36028934457918464), (149, 23, 20301382695256064), (163, 126, 549822923776), (163, 95, 18577357052837888), (167, 5, 2147484162), (179, 63, 1297036692716257280), (191, 21, 563018672898056), (193, 177, 153122387330600960), (197, 135, 4398591770624), (199, 140, 134480384), (199, 68, 11259001215909888), (211, 30, 9232379236109517824), (211, 161, 2147616768), (211, 11, 290482175998951424), (227, 23, 274880004352), (233, 114, 72057594046316608), (239, 11, 558345748736), (251, 21, 1074790408), (251, 92, 2199023452160), (257, 168, 2233919864832), (269, 225, 9225623974107414528), (271, 10, 4303355908), (281, 2, 9007199254757377), (281, 163, 137439346688), (337, 115, 34359755776), (379, 345, 568009424896), (449, 250, 564049465049344), (457, 21, 139272), (487, 167, 144185556820033664), (509, 69, 2305843009284997120), (509, 494, 4503599677702144), (541, 516, 17609365979136), (577, 193, 2308165177771556864), (617, 139, 167776256), (641, 5, 71468255805442), (677, 5, 4398046543874), (809, 5, 576460752370532354), (809, 10, 25769803780), (907, 452, 17179902976), (1217, 250, 1152939096792891648), (1423, 1359, 4503599628451840), (2707, 21, 2252349569499144), (3457, 2852, 18014402938667008)])]
private def maskClass (p b : ℕ) (L : List ℕ) : ℕ :=
  L.foldr (fun a m => Nat.bit (decide (a%p=b)) m) 0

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

private def gcdRow (L : List ℕ) (M a : ℕ) : Bool :=
  L.all fun b => decide (b ≤ a) || L.all fun c =>
    decide (c ≤ b) || decide (M % (Nat.gcd (b-a) (c-a)) = 0)

private def checkPrime (L : List ℕ) (p : ℕ) : Bool :=
  L.all fun a =>
    let b := a%p
    let m := maskClass p b L
    let w := weight 8 m
    decide (w ≤ 2) || buckets.any fun (cap,gs) => decide (w ≤ cap) && gs.contains (p,b,m)

private theorem sorted_three {s : Finset ℕ} (h : 2 < s.card) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a < b ∧ b < c := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
  grind

private theorem increasing (i j : ℕ) (hij : i < j) (hj : j < 64) : off i < off j := by
  have tab : ∀ a b : Fin 64, a.val < b.val → off a.val < off b.val := by decide +kernel
  exact tab ⟨i, by omega⟩ ⟨j,hj⟩ hij

private theorem all_classes {n : ℕ}
    (hM : factors.prod = commonMultiple) (hpall : ∀ q ∈ factors, Nat.Prime q)
    (gcdRows : A066818.first64Offsets.all (gcdRow A066818.first64Offsets commonMultiple) = true)
    (primeRows : factors.all (checkPrime A066818.first64Offsets) = true)
    (m p : ℕ) (hp : p.Prime) (hm : 2 < ((points m).filter (fun i => p ∣ n+off i)).card) :
    ∃ cap gs b g, (cap,gs) ∈ buckets ∧ (p,b,g) ∈ gs ∧ (points g).card ≤ cap ∧
      ∀ i ∈ points m, i ∈ points g ↔ p ∣ n+off i := by
  obtain ⟨i,hi,j,hj,k,hk,hij,hjk⟩ := sorted_three hm
  obtain ⟨hi,di⟩ := mem_filter.mp hi
  obtain ⟨hj,dj⟩ := mem_filter.mp hj
  obtain ⟨hk,dk⟩ := mem_filter.mp hk
  have bounded {x} (hx : x ∈ points m) : x < 64 := mem_range.mp (mem_filter.mp hx).1
  have inList {x} (hx : x ∈ points m) : off x ∈ A066818.first64Offsets := by
    have hlt : x < A066818.first64Offsets.length := bounded hx
    change A066818.first64Offsets.getD x 0 ∈ _
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt
  have eqv (x : ℕ) : off x % p = off i % p ↔ p ∣ n+off x := by
    change off x ≡ off i [MOD p] ↔ _
    have hz := Nat.modEq_zero_iff_dvd.mpr di
    exact ⟨fun h => Nat.modEq_zero_iff_dvd.mp ((h.add_left n).trans hz),
      fun h => Nat.ModEq.add_left_cancel' n ((Nat.modEq_zero_iff_dvd.mpr h).trans hz.symm)⟩
  have ab := increasing i j hij (bounded hj)
  have bc := increasing j k hjk (bounded hk)
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp gcdRows _ (inList hi)) _ (inList hj)
  simp [Nat.not_le_of_gt ab] at hrow
  have hlast := hrow _ (inList hk)
  simp [Nat.not_le_of_gt bc] at hlast
  have hd : p ∣ commonMultiple := (Nat.dvd_gcd (Nat.ModEq.dvd' ((eqv j).2 dj).symm) (Nat.ModEq.dvd' ((eqv k).2 dk).symm)).trans
    (Nat.dvd_of_mod_eq_zero hlast)
  rw [← hM] at hd
  have hFactor := listHas _ p hp hpall hd
  let b := off i%p
  let g := maskClass p b A066818.first64Offsets
  have heq (x) (hx : x ∈ points m) : x ∈ points g ↔ p ∣ n+off x := by
    have bx := bounded hx
    have hx' : x < A066818.first64Offsets.length := bx
    simp only [points,mem_filter,mem_range,g,maskClass_bit hx',decide_eq_true_eq]
    exact ⟨fun h => (eqv x).1 h.2, fun h => ⟨bx,(eqv x).2 h⟩⟩
  have hsub : (points m).filter (fun x => p ∣ n+off x) ⊆ points g := by
    intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    exact (heq _ hx).2 h
  have hlarge := hm.trans_le (card_le_card hsub)
  rw [points_card] at hlarge
  have hrow' := List.all_eq_true.mp (List.all_eq_true.mp primeRows _ hFactor) _ (inList hi)
  change (decide (weight 8 g ≤ 2) || buckets.any (fun (cap,gs) => decide (weight 8 g ≤ cap) && gs.contains (p,b,g))) = true at hrow'
  simp only [Nat.not_le.mpr hlarge,decide_false,Bool.false_or,List.any_eq_true] at hrow'
  obtain ⟨⟨cap,gs⟩,hb,hpair⟩ := hrow'
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at hpair
  exact ⟨cap,gs,b,g,hb,hpair.2,(points_card g) ▸ hpair.1,heq⟩

set_option maxRecDepth 16384

private theorem product_ok : factors.prod = commonMultiple := by decide +kernel
private theorem primes_ok : ∀ p ∈ factors, Nat.Prime p := by decide +kernel
private theorem checkGcd0 : ([2, 5, 10, 21, 44] : List ℕ).all (gcdRow A066818.first64Offsets commonMultiple) = true := by decide +kernel
private theorem checkGcd1 : ([73, 114, 167, 250, 339] : List ℕ).all (gcdRow A066818.first64Offsets commonMultiple) = true := by decide +kernel
private theorem checkGcd2 : ([452, 583, 756, 935, 1126] : List ℕ).all (gcdRow A066818.first64Offsets commonMultiple) = true := by decide +kernel
private theorem checkGcd3 : ([1359, 1598, 1849, 2130, 2423] : List ℕ).all (gcdRow A066818.first64Offsets commonMultiple) = true := by decide +kernel
private theorem checkGcd4 : ([2782, 3201, 3632, 4075, 4566] : List ℕ).all (gcdRow A066818.first64Offsets commonMultiple) = true := by decide +kernel
private theorem checkGcd5 : ([5075, 5668, 6309, 6962, 7621] : List ℕ).all (gcdRow A066818.first64Offsets commonMultiple) = true := by decide +kernel
private theorem checkGcd6 : ([8304, 9023, 9766, 10527, 11336] : List ℕ).all (gcdRow A066818.first64Offsets commonMultiple) = true := by decide +kernel
private theorem checkGcd7 : ([12247, 13200, 14213, 15232, 16263] : List ℕ).all (gcdRow A066818.first64Offsets commonMultiple) = true := by decide +kernel
private theorem checkGcd8 : ([17312, 18415, 19638, 20867, 22156] : List ℕ).all (gcdRow A066818.first64Offsets commonMultiple) = true := by decide +kernel
private theorem checkGcd9 : ([23565, 25004, 26455, 27936, 29435] : List ℕ).all (gcdRow A066818.first64Offsets commonMultiple) = true := by decide +kernel
private theorem checkGcd10 : ([30946, 32505, 34088, 35689, 37422] : List ℕ).all (gcdRow A066818.first64Offsets commonMultiple) = true := by decide +kernel
private theorem checkGcd11 : ([39233, 41122, 43023, 44954, 46927] : List ℕ).all (gcdRow A066818.first64Offsets commonMultiple) = true := by decide +kernel
private theorem checkGcd12 : ([48930, 50969, 53032, 55101] : List ℕ).all (gcdRow A066818.first64Offsets commonMultiple) = true := by decide +kernel
private theorem checkGcd : A066818.first64Offsets.all (gcdRow A066818.first64Offsets commonMultiple) = true := by
  change (([2, 5, 10, 21, 44] ++ [73, 114, 167, 250, 339] ++ [452, 583, 756, 935, 1126] ++ [1359, 1598, 1849, 2130, 2423] ++ [2782, 3201, 3632, 4075, 4566] ++ [5075, 5668, 6309, 6962, 7621] ++ [8304, 9023, 9766, 10527, 11336] ++ [12247, 13200, 14213, 15232, 16263] ++ [17312, 18415, 19638, 20867, 22156] ++ [23565, 25004, 26455, 27936, 29435] ++ [30946, 32505, 34088, 35689, 37422] ++ [39233, 41122, 43023, 44954, 46927] ++ [48930, 50969, 53032, 55101]) : List ℕ).all _ = true
  simp only [List.all_append, checkGcd0, checkGcd1, checkGcd2, checkGcd3, checkGcd4, checkGcd5, checkGcd6, checkGcd7, checkGcd8, checkGcd9, checkGcd10, checkGcd11, checkGcd12, Bool.true_and]
private theorem checkRows0 : ([2, 2, 2, 2] : List ℕ).all (checkPrime A066818.first64Offsets) = true := by decide +kernel
private theorem checkRows1 : ([2, 2, 3, 3] : List ℕ).all (checkPrime A066818.first64Offsets) = true := by decide +kernel
private theorem checkRows2 : ([3, 3, 5, 5] : List ℕ).all (checkPrime A066818.first64Offsets) = true := by decide +kernel
private theorem checkRows3 : ([5, 7, 7, 11] : List ℕ).all (checkPrime A066818.first64Offsets) = true := by decide +kernel
private theorem checkRows4 : ([11, 13, 13, 17] : List ℕ).all (checkPrime A066818.first64Offsets) = true := by decide +kernel
private theorem checkRows5 : ([19, 23, 29, 31] : List ℕ).all (checkPrime A066818.first64Offsets) = true := by decide +kernel
private theorem checkRows6 : ([37, 41, 43, 47] : List ℕ).all (checkPrime A066818.first64Offsets) = true := by decide +kernel
private theorem checkRows7 : ([53, 59, 61, 67] : List ℕ).all (checkPrime A066818.first64Offsets) = true := by decide +kernel
private theorem checkRows8 : ([71, 73, 79, 83] : List ℕ).all (checkPrime A066818.first64Offsets) = true := by decide +kernel
private theorem checkRows9 : ([89, 97, 101, 103] : List ℕ).all (checkPrime A066818.first64Offsets) = true := by decide +kernel
private theorem checkRows10 : ([107, 109, 113, 127] : List ℕ).all (checkPrime A066818.first64Offsets) = true := by decide +kernel
private theorem checkRows11 : ([131, 137, 139, 149] : List ℕ).all (checkPrime A066818.first64Offsets) = true := by decide +kernel
private theorem checkRows12 : ([151, 163, 167, 179] : List ℕ).all (checkPrime A066818.first64Offsets) = true := by decide +kernel
private theorem checkRows13 : ([191, 193, 197, 199] : List ℕ).all (checkPrime A066818.first64Offsets) = true := by decide +kernel
private theorem checkRows14 : ([211, 227, 233, 239] : List ℕ).all (checkPrime A066818.first64Offsets) = true := by decide +kernel
private theorem checkRows15 : ([251, 257, 269, 271] : List ℕ).all (checkPrime A066818.first64Offsets) = true := by decide +kernel
private theorem checkRows16 : ([281, 337, 379, 449] : List ℕ).all (checkPrime A066818.first64Offsets) = true := by decide +kernel
private theorem checkRows17 : ([457, 487, 509, 541] : List ℕ).all (checkPrime A066818.first64Offsets) = true := by decide +kernel
private theorem checkRows18 : ([577, 617, 641, 677] : List ℕ).all (checkPrime A066818.first64Offsets) = true := by decide +kernel
private theorem checkRows19 : ([809, 907, 1217, 1423] : List ℕ).all (checkPrime A066818.first64Offsets) = true := by decide +kernel
private theorem checkRows20 : ([2707, 3457] : List ℕ).all (checkPrime A066818.first64Offsets) = true := by decide +kernel
private theorem checkRows : factors.all (checkPrime A066818.first64Offsets) = true := by
  rw [show factors = ([2, 2, 2, 2] ++ [2, 2, 3, 3] ++ [3, 3, 5, 5] ++ [5, 7, 7, 11] ++ [11, 13, 13, 17] ++ [19, 23, 29, 31] ++ [37, 41, 43, 47] ++ [53, 59, 61, 67] ++ [71, 73, 79, 83] ++ [89, 97, 101, 103] ++ [107, 109, 113, 127] ++ [131, 137, 139, 149] ++ [151, 163, 167, 179] ++ [191, 193, 197, 199] ++ [211, 227, 233, 239] ++ [251, 257, 269, 271] ++ [281, 337, 379, 449] ++ [457, 487, 509, 541] ++ [577, 617, 641, 677] ++ [809, 907, 1217, 1423] ++ [2707, 3457] : List ℕ) by decide +kernel]
  simp only [List.all_append, checkRows0, checkRows1, checkRows2, checkRows3, checkRows4, checkRows5, checkRows6, checkRows7, checkRows8, checkRows9, checkRows10, checkRows11, checkRows12, checkRows13, checkRows14, checkRows15, checkRows16, checkRows17, checkRows18, checkRows19, checkRows20, Bool.true_and]

private theorem nodeOK {f : ℕ → ℕ → Bool} {m u : ℕ} {l r : States}
    (h : f m u = true) (hl : l.all f = true) (hr : r.all f = true) :
    (States.node m u l r).all f = true := by simp [States.all,h,hl,hr]
/-! The six-prime certificate has 259 distinct states. -/

private def s6_1_t : States := (.node 4415226384384 2730 (.node 687194800640 48174 (.node 1090850880 2730 .empty .empty) .empty) (.node 5497826575360 2730 .empty .empty))
private def s6_2_tllll : States := (.node 174483701920 330 (.node 173946701952 1110 (.node 43486708264 210 .empty .empty) .empty) (.node 552071626890 462 (.node 344738496832 210 .empty .empty) .empty))
private def s6_2_tlllr : States := (.node 592839868936 510 (.node 592839739944 390 (.node 553130504264 1365 .empty .empty) .empty) (.node 593378838536 210 .empty .empty))
private def s6_2_tlll : States := .node 552073732106 210 s6_2_tllll s6_2_tlllr
private def s6_2_tllrl : States := (.node 2201750218754 210 (.node 1100870915137 546 (.node 695921050240 1302 .empty .empty) .empty) (.node 2233424945282 1110 .empty .empty))
private def s6_2_tllrr : States := (.node 2749460809736 210 (.node 2339189170210 210 (.node 2338652299264 510 .empty .empty) .empty) (.node 2783818448904 462 .empty .empty))
private def s6_2_tllr : States := .node 2233961939074 330 s6_2_tllrl s6_2_tllrr
private def s6_2_tll : States := .node 687331115656 8742 s6_2_tlll s6_2_tllr
private def s6_2_tlrll : States := (.node 4678378082368 510 (.node 4416317231168 390 (.node 2791871514624 210 .empty .empty) .empty) (.node 4746023817476 510 (.node 4741712052484 210 .empty .empty) .empty))
private def s6_2_tlrlr : States := (.node 5583730119680 210 (.node 5583461683200 1302 (.node 5515006448640 546 .empty .empty) .empty) (.node 8833137772672 210 .empty .empty))
private def s6_2_tlrl : States := .node 5498900644929 390 s6_2_tlrll s6_2_tlrlr
private def s6_2_tlrrl : States := (.node 9356722610312 546 (.node 8970576724128 210 (.node 8970039853184 510 .empty .empty) .empty) (.node 9356723126408 210 .empty .empty))
private def s6_2_tlrrr : States := (.node 11030054969474 210 (.node 9485468860936 6882 (.node 9485435830792 1110 .empty .empty) .empty) (.node 11031666108546 210 .empty .empty))
private def s6_2_tlrr : States := .node 9356754591874 210 s6_2_tlrrl s6_2_tlrrr
private def s6_2_tlr : States := .node 8944269951624 210 s6_2_tlrl s6_2_tlrr
private def s6_2_tl : States := .node 2791871383560 546 s6_2_tll s6_2_tlr
private def s6_2_trlll : States := (.node 17936924561472 546 (.node 17872516567104 210 (.node 17867148116288 714 .empty .empty) .empty) (.node 22063314129156 210 (.node 17940079464708 210 .empty .empty) .empty))
private def s6_2_trllr : States := (.node 35184539894410 330 (.node 22333898117124 546 (.node 22269473607680 210 .empty .empty) .empty) (.node 35323992646154 210 .empty .empty))
private def s6_2_trll : States := .node 22266252382272 390 s6_2_trlll s6_2_trllr
private def s6_2_trlrl : States := (.node 37383940768296 210 (.node 35873850696200 390 (.node 35873748418698 330 .empty .empty) .empty) (.node 37426353439272 546 .empty .empty))
private def s6_2_trlrr : States := (.node 37968056156200 330 (.node 37933293928968 510 (.node 37426890441224 210 .empty .empty) .empty) (.node 37976109219848 510 .empty .empty))
private def s6_2_trlr : States := .node 37426353570336 210 s6_2_trlrl s6_2_trlrr
private def s6_2_trl : States := .node 35871567421954 1554 s6_2_trll s6_2_trlr
private def s6_2_trrll : States := (.node 44128641524360 546 (.node 43989088641674 210 (.node 43980498706954 1110 .empty .empty) .empty) (.node 44128675603074 210 .empty .empty))
private def s6_2_trrlr : States := (.node 71469619024977 210 (.node 70438554505296 210 (.node 49626468099712 1365 .empty .empty) .empty) (.node 71538321982545 210 .empty .empty))
private def s6_2_trrl : States := .node 44678531555968 390 s6_2_trrll s6_2_trrlr
private def s6_2_trrrl : States := (.node 74852690038784 210 (.node 71743473517841 210 (.node 71554427786240 210 .empty .empty) .empty) (.node 75883754820608 210 .empty .empty))
private def s6_2_trrrr : States := (.node 89339954545681 210 (.node 87982472184068 210 (.node 87965292380432 210 .empty .empty) .empty) (.node 89357135397888 210 .empty .empty))
private def s6_2_trrr : States := .node 75935294424064 210 s6_2_trrrl s6_2_trrrr
private def s6_2_trr : States := .node 71554423590912 2226 s6_2_trrl s6_2_trrr
private def s6_2_tr : States := .node 39739184951816 1365 s6_2_trl s6_2_trr
private def s6_2_t : States := .node 17666358399296 210 s6_2_tl s6_2_tr
private def s6_3_tllll : States := (.node 2373011908738 222 (.node 724373766824 110 (.node 593378839080 30 .empty .empty) (.node 2339189172258 30 .empty .empty)) (.node 2751642380298 70 (.node 2373548900514 66 .empty .empty) .empty))
private def s6_3_tlllr : States := (.node 4747097559364 102 (.node 3136610011456 105 (.node 2792410482696 42 .empty .empty) (.node 4742786056516 30 .empty .empty)) (.node 5516097295425 78 (.node 5271217951304 255 .empty .empty) .empty))
private def s6_3_tlll : States := .node 2786000011402 154 s6_3_tllll s6_3_tlllr
private def s6_3_tllrl : States := (.node 9391619868808 70 (.node 8979166692008 70 (.node 8970576726176 30 .empty .empty) (.node 9356756689034 42 .empty .empty)) (.node 9494195110536 186 (.node 9494162080392 30 .empty .empty) .empty))
private def s6_3_tllrr : States := (.node 11032202979458 42 (.node 11030054969474 30 (.node 10457593525449 273 .empty .empty) .empty) (.node 11169105062050 30 (.node 11169105059968 102 .empty .empty) .empty))
private def s6_3_tllr : States := .node 9528519852680 170 s6_3_tllrl s6_3_tllrr
private def s6_3_tll : States := .node 5583747224577 30 s6_3_tlll s6_3_tllr
private def s6_3_tlrll : States := (.node 17941236306240 42 (.node 11590146107522 70 (.node 11169641930914 42 .empty .empty) (.node 17941170245956 30 .empty .empty)) (.node 18988391286021 30 (.node 18465895405640 105 .empty .empty) .empty))
private def s6_3_tlrlr : States := (.node 22270564126784 30 (.node 22064404910404 30 (.node 20728795945032 273 .empty .empty) (.node 22265195675972 102 .empty .empty)) (.node 22334972121156 78 (.node 22312960315944 105 .empty .empty) .empty))
private def s6_3_tlrl : States := .node 20415819209032 105 s6_3_tlrll s6_3_tlrlr
private def s6_3_tlrrl : States := (.node 35873882669706 66 (.node 22859092122216 195 (.node 22338210124036 30 .empty .empty) (.node 35871703736970 282 .empty .empty)) (.node 35880293671554 42 (.node 35873884774922 30 .empty .empty) .empty))
private def s6_3_tlrrr : States := (.node 37523561292330 70 (.node 37427026756104 30 (.node 37426890441256 42 .empty .empty) .empty) (.node 37968190538280 66 (.node 37933832899112 30 .empty .empty) .empty))
private def s6_3_tlrr : States := .node 37418468278922 110 s6_3_tlrrl s6_3_tlrrr
private def s6_3_tlr : States := .node 22338193084676 42 s6_3_tlrl s6_3_tlrr
private def s6_3_tl : States := .node 11169641801890 30 s6_3_tll s6_3_tlr
private def s6_3_trlll : States := (.node 38072914453000 170 (.node 37976243604000 30 (.node 37976243601928 102 .empty .empty) (.node 37976648189992 30 .empty .empty)) (.node 40290167927368 195 (.node 38107676672170 110 .empty .empty) .empty))
private def s6_3_trllr : States := (.node 44669841482250 222 (.node 43989224956554 30 (.node 42722133037324 255 .empty .empty) (.node 44128675603082 42 .empty .empty)) (.node 44678533653128 78 (.node 44678433480842 30 .empty .empty) .empty))
private def s6_3_trll : States := .node 42168065622820 105 s6_3_trlll s6_3_trllr
private def s6_3_trlrl : States := (.node 49643647973000 273 (.node 46362067116706 70 (.node 46223017026186 70 .empty .empty) (.node 46911822766216 170 .empty .empty)) (.node 55366969905932 105 (.node 50177432200897 195 .empty .empty) .empty))
private def s6_3_trlrr : States := (.node 71538338763857 42 (.node 70990628237402 105 (.node 59760251556396 273 .empty .empty) .empty) (.node 71743474566421 30 (.node 71555518567505 30 .empty .empty) .empty))
private def s6_3_trlr : States := .node 59447254897452 105 s6_3_trlrl s6_3_trlrr
private def s6_3_trl : States := .node 44678565634690 30 s6_3_trll s6_3_trlr
private def s6_3_trrll : States := (.node 75952474297344 42 (.node 75884845405265 30 (.node 74853780885584 30 .empty .empty) (.node 75936368493649 30 .empty .empty)) (.node 80826342151385 105 (.node 76210240488708 70 .empty .empty) .empty))
private def s6_3_trrlr : States := (.node 88035102642512 70 (.node 84828024772232 105 (.node 82775139626387 105 .empty .empty) (.node 87982472249620 30 .empty .empty)) (.node 89341045068881 70 (.node 89339954545937 42 .empty .empty) .empty))
private def s6_3_trrl : States := .node 80895076574419 105 s6_3_trrll s6_3_trrlr
private def s6_3_trrrl : States := (.node 90167042599186 105 (.node 89357135463441 30 (.node 89357135398148 42 .empty .empty) (.node 89425787770116 70 .empty .empty)) (.node 92449238176004 70 (.node 90321661354278 105 .empty .empty) .empty))
private def s6_3_trrrr : States := (.node 110176682684938 105 (.node 98327712122016 105 (.node 98173092318353 105 .empty .empty) .empty) (.node 120063970027138 105 (.node 115543516427914 105 .empty .empty) .empty))
private def s6_3_trrr : States := .node 93755181913088 70 s6_3_trrrl s6_3_trrrr
private def s6_3_trr : States := .node 89357068289301 30 s6_3_trrl s6_3_trrr
private def s6_3_tr : States := .node 71813266998609 70 s6_3_trl s6_3_trr
private def s6_3_t : States := .node 37976243472936 78 s6_3_tl s6_3_tr
private def s6_4_tlll : States := (.node 20733646788936 21 (.node 11169641932962 6 (.node 9529058822824 10 .empty .empty) (.node 11590685075594 14 .empty .empty)) (.node 22863942965864 15 (.node 22339283865924 6 .empty .empty) .empty))
private def s6_4_tllr : States := (.node 38107811054250 22 (.node 37976782572072 6 (.node 30158033087911 15 .empty .empty) (.node 38073453423146 10 .empty .empty)) (.node 42723341161292 51 (.node 42719029660516 15 .empty .empty) .empty))
private def s6_4_tll : States := .node 23455174317317 10 s6_4_tlll s6_4_tllr
private def s6_4_tlrl : States := (.node 46911957150370 10 (.node 46362603987626 14 (.node 46223153341066 10 .empty .empty) (.node 46911957148296 34 .empty .empty)) (.node 50194630948553 39 (.node 46912361736362 10 .empty .empty) .empty))
private def s6_4_tlrr : States := (.node 59998237809516 15 (.node 59765083525932 21 (.node 55368197002060 15 .empty .empty) .empty) (.node 60314858314028 15 (.node 60311215594092 39 .empty .empty) .empty))
private def s6_4_tlr : States := .node 50262180705419 15 s6_4_tlrl s6_4_tlrr
private def s6_4_tl : States := .node 44678567731850 6 s6_4_tll s6_4_tlr
private def s6_4_trll : States := (.node 83403413106131 35 (.node 80895095452891 21 (.node 76211314558293 10 .empty .empty) (.node 82912579628471 15 .empty .empty)) (.node 89357135463701 6 (.node 85379007485657 15 .empty .empty) .empty))
private def s6_4_trlr : States := (.node 92450329022804 10 (.node 90321661421878 15 (.node 89426878551381 10 .empty .empty) (.node 90786745022810 35 .empty .empty)) (.node 93823901390084 14 (.node 93756272497745 10 .empty .empty) .empty))
private def s6_4_trl : States := .node 89409764808017 14 s6_4_trll s6_4_trlr
private def s6_4_trrl : States := (.node 100526777329062 21 (.node 100372157525395 21 (.node 98732664937689 35 .empty .empty) (.node 100387123258775 15 .empty .empty)) (.node 110727665660506 15 (.node 102734348605096 35 .empty .empty) .empty))
private def s6_4_trrr : States := (.node 122572307605414 35 (.node 120614934128339 15 (.node 120081149900426 21 .empty .empty) .empty) (.node 135648804796302 35 (.node 129972799468334 35 .empty .empty) .empty))
private def s6_4_trr : States := .node 115544743524059 15 s6_4_trrl s6_4_trrr
private def s6_4_tr : States := .node 98327712189617 15 s6_4_trl s6_4_trr
private def s6_4_t : States := .node 75953565144145 6 s6_4_tl s6_4_tr
private def s6_5_tl : States := (.node 93824992236885 2 (.node 60316066437996 3 (.node 46912496118442 2 .empty .empty) (.node 70367536053679 5 .empty .empty)) (.node 101000449883611 7 (.node 100526777396663 3 .empty .empty) .empty))
private def s6_5_tr : States := (.node 130523782445950 5 (.node 123123271708663 5 (.node 120632132875995 3 .empty .empty) .empty) (.node 140186505377710 7 (.node 135650031892447 5 .empty .empty) .empty))
private def s6_5_t : States := .node 103285331320569 5 s6_5_tl s6_5_tr
private def s6_6_t : States := (.node 140737488355327 1 .empty .empty)
private def chain6 : List States := [s6_6_t, s6_5_t, s6_4_t, s6_3_t, s6_2_t, s6_1_t]
private theorem cs6_1_t : s6_1_t.all (step buckets 1 .empty) = true := by decide +kernel
private theorem cs6_2_tllll : s6_2_tllll.all (step buckets 2 s6_1_t) = true := by decide +kernel
private theorem cs6_2_tlllr : s6_2_tlllr.all (step buckets 2 s6_1_t) = true := by decide +kernel
private theorem cs6_2_tlll : s6_2_tlll.all (step buckets 2 s6_1_t) = true := nodeOK (by decide +kernel) cs6_2_tllll cs6_2_tlllr
private theorem cs6_2_tllrl : s6_2_tllrl.all (step buckets 2 s6_1_t) = true := by decide +kernel
private theorem cs6_2_tllrr : s6_2_tllrr.all (step buckets 2 s6_1_t) = true := by decide +kernel
private theorem cs6_2_tllr : s6_2_tllr.all (step buckets 2 s6_1_t) = true := nodeOK (by decide +kernel) cs6_2_tllrl cs6_2_tllrr
private theorem cs6_2_tll : s6_2_tll.all (step buckets 2 s6_1_t) = true := nodeOK (by decide +kernel) cs6_2_tlll cs6_2_tllr
private theorem cs6_2_tlrll : s6_2_tlrll.all (step buckets 2 s6_1_t) = true := by decide +kernel
private theorem cs6_2_tlrlr : s6_2_tlrlr.all (step buckets 2 s6_1_t) = true := by decide +kernel
private theorem cs6_2_tlrl : s6_2_tlrl.all (step buckets 2 s6_1_t) = true := nodeOK (by decide +kernel) cs6_2_tlrll cs6_2_tlrlr
private theorem cs6_2_tlrrl : s6_2_tlrrl.all (step buckets 2 s6_1_t) = true := by decide +kernel
private theorem cs6_2_tlrrr : s6_2_tlrrr.all (step buckets 2 s6_1_t) = true := by decide +kernel
private theorem cs6_2_tlrr : s6_2_tlrr.all (step buckets 2 s6_1_t) = true := nodeOK (by decide +kernel) cs6_2_tlrrl cs6_2_tlrrr
private theorem cs6_2_tlr : s6_2_tlr.all (step buckets 2 s6_1_t) = true := nodeOK (by decide +kernel) cs6_2_tlrl cs6_2_tlrr
private theorem cs6_2_tl : s6_2_tl.all (step buckets 2 s6_1_t) = true := nodeOK (by decide +kernel) cs6_2_tll cs6_2_tlr
private theorem cs6_2_trlll : s6_2_trlll.all (step buckets 2 s6_1_t) = true := by decide +kernel
private theorem cs6_2_trllr : s6_2_trllr.all (step buckets 2 s6_1_t) = true := by decide +kernel
private theorem cs6_2_trll : s6_2_trll.all (step buckets 2 s6_1_t) = true := nodeOK (by decide +kernel) cs6_2_trlll cs6_2_trllr
private theorem cs6_2_trlrl : s6_2_trlrl.all (step buckets 2 s6_1_t) = true := by decide +kernel
private theorem cs6_2_trlrr : s6_2_trlrr.all (step buckets 2 s6_1_t) = true := by decide +kernel
private theorem cs6_2_trlr : s6_2_trlr.all (step buckets 2 s6_1_t) = true := nodeOK (by decide +kernel) cs6_2_trlrl cs6_2_trlrr
private theorem cs6_2_trl : s6_2_trl.all (step buckets 2 s6_1_t) = true := nodeOK (by decide +kernel) cs6_2_trll cs6_2_trlr
private theorem cs6_2_trrll : s6_2_trrll.all (step buckets 2 s6_1_t) = true := by decide +kernel
private theorem cs6_2_trrlr : s6_2_trrlr.all (step buckets 2 s6_1_t) = true := by decide +kernel
private theorem cs6_2_trrl : s6_2_trrl.all (step buckets 2 s6_1_t) = true := nodeOK (by decide +kernel) cs6_2_trrll cs6_2_trrlr
private theorem cs6_2_trrrl : s6_2_trrrl.all (step buckets 2 s6_1_t) = true := by decide +kernel
private theorem cs6_2_trrrr : s6_2_trrrr.all (step buckets 2 s6_1_t) = true := by decide +kernel
private theorem cs6_2_trrr : s6_2_trrr.all (step buckets 2 s6_1_t) = true := nodeOK (by decide +kernel) cs6_2_trrrl cs6_2_trrrr
private theorem cs6_2_trr : s6_2_trr.all (step buckets 2 s6_1_t) = true := nodeOK (by decide +kernel) cs6_2_trrl cs6_2_trrr
private theorem cs6_2_tr : s6_2_tr.all (step buckets 2 s6_1_t) = true := nodeOK (by decide +kernel) cs6_2_trl cs6_2_trr
private theorem cs6_2_t : s6_2_t.all (step buckets 2 s6_1_t) = true := nodeOK (by decide +kernel) cs6_2_tl cs6_2_tr
private theorem cs6_3_tllll : s6_3_tllll.all (step buckets 3 s6_2_t) = true := by decide +kernel
private theorem cs6_3_tlllr : s6_3_tlllr.all (step buckets 3 s6_2_t) = true := by decide +kernel
private theorem cs6_3_tlll : s6_3_tlll.all (step buckets 3 s6_2_t) = true := nodeOK (by decide +kernel) cs6_3_tllll cs6_3_tlllr
private theorem cs6_3_tllrl : s6_3_tllrl.all (step buckets 3 s6_2_t) = true := by decide +kernel
private theorem cs6_3_tllrr : s6_3_tllrr.all (step buckets 3 s6_2_t) = true := by decide +kernel
private theorem cs6_3_tllr : s6_3_tllr.all (step buckets 3 s6_2_t) = true := nodeOK (by decide +kernel) cs6_3_tllrl cs6_3_tllrr
private theorem cs6_3_tll : s6_3_tll.all (step buckets 3 s6_2_t) = true := nodeOK (by decide +kernel) cs6_3_tlll cs6_3_tllr
private theorem cs6_3_tlrll : s6_3_tlrll.all (step buckets 3 s6_2_t) = true := by decide +kernel
private theorem cs6_3_tlrlr : s6_3_tlrlr.all (step buckets 3 s6_2_t) = true := by decide +kernel
private theorem cs6_3_tlrl : s6_3_tlrl.all (step buckets 3 s6_2_t) = true := nodeOK (by decide +kernel) cs6_3_tlrll cs6_3_tlrlr
private theorem cs6_3_tlrrl : s6_3_tlrrl.all (step buckets 3 s6_2_t) = true := by decide +kernel
private theorem cs6_3_tlrrr : s6_3_tlrrr.all (step buckets 3 s6_2_t) = true := by decide +kernel
private theorem cs6_3_tlrr : s6_3_tlrr.all (step buckets 3 s6_2_t) = true := nodeOK (by decide +kernel) cs6_3_tlrrl cs6_3_tlrrr
private theorem cs6_3_tlr : s6_3_tlr.all (step buckets 3 s6_2_t) = true := nodeOK (by decide +kernel) cs6_3_tlrl cs6_3_tlrr
private theorem cs6_3_tl : s6_3_tl.all (step buckets 3 s6_2_t) = true := nodeOK (by decide +kernel) cs6_3_tll cs6_3_tlr
private theorem cs6_3_trlll : s6_3_trlll.all (step buckets 3 s6_2_t) = true := by decide +kernel
private theorem cs6_3_trllr : s6_3_trllr.all (step buckets 3 s6_2_t) = true := by decide +kernel
private theorem cs6_3_trll : s6_3_trll.all (step buckets 3 s6_2_t) = true := nodeOK (by decide +kernel) cs6_3_trlll cs6_3_trllr
private theorem cs6_3_trlrl : s6_3_trlrl.all (step buckets 3 s6_2_t) = true := by decide +kernel
private theorem cs6_3_trlrr : s6_3_trlrr.all (step buckets 3 s6_2_t) = true := by decide +kernel
private theorem cs6_3_trlr : s6_3_trlr.all (step buckets 3 s6_2_t) = true := nodeOK (by decide +kernel) cs6_3_trlrl cs6_3_trlrr
private theorem cs6_3_trl : s6_3_trl.all (step buckets 3 s6_2_t) = true := nodeOK (by decide +kernel) cs6_3_trll cs6_3_trlr
private theorem cs6_3_trrll : s6_3_trrll.all (step buckets 3 s6_2_t) = true := by decide +kernel
private theorem cs6_3_trrlr : s6_3_trrlr.all (step buckets 3 s6_2_t) = true := by decide +kernel
private theorem cs6_3_trrl : s6_3_trrl.all (step buckets 3 s6_2_t) = true := nodeOK (by decide +kernel) cs6_3_trrll cs6_3_trrlr
private theorem cs6_3_trrrl : s6_3_trrrl.all (step buckets 3 s6_2_t) = true := by decide +kernel
private theorem cs6_3_trrrr : s6_3_trrrr.all (step buckets 3 s6_2_t) = true := by decide +kernel
private theorem cs6_3_trrr : s6_3_trrr.all (step buckets 3 s6_2_t) = true := nodeOK (by decide +kernel) cs6_3_trrrl cs6_3_trrrr
private theorem cs6_3_trr : s6_3_trr.all (step buckets 3 s6_2_t) = true := nodeOK (by decide +kernel) cs6_3_trrl cs6_3_trrr
private theorem cs6_3_tr : s6_3_tr.all (step buckets 3 s6_2_t) = true := nodeOK (by decide +kernel) cs6_3_trl cs6_3_trr
private theorem cs6_3_t : s6_3_t.all (step buckets 3 s6_2_t) = true := nodeOK (by decide +kernel) cs6_3_tl cs6_3_tr
private theorem cs6_4_tlll : s6_4_tlll.all (step buckets 4 s6_3_t) = true := by decide +kernel
private theorem cs6_4_tllr : s6_4_tllr.all (step buckets 4 s6_3_t) = true := by decide +kernel
private theorem cs6_4_tll : s6_4_tll.all (step buckets 4 s6_3_t) = true := nodeOK (by decide +kernel) cs6_4_tlll cs6_4_tllr
private theorem cs6_4_tlrl : s6_4_tlrl.all (step buckets 4 s6_3_t) = true := by decide +kernel
private theorem cs6_4_tlrr : s6_4_tlrr.all (step buckets 4 s6_3_t) = true := by decide +kernel
private theorem cs6_4_tlr : s6_4_tlr.all (step buckets 4 s6_3_t) = true := nodeOK (by decide +kernel) cs6_4_tlrl cs6_4_tlrr
private theorem cs6_4_tl : s6_4_tl.all (step buckets 4 s6_3_t) = true := nodeOK (by decide +kernel) cs6_4_tll cs6_4_tlr
private theorem cs6_4_trll : s6_4_trll.all (step buckets 4 s6_3_t) = true := by decide +kernel
private theorem cs6_4_trlr : s6_4_trlr.all (step buckets 4 s6_3_t) = true := by decide +kernel
private theorem cs6_4_trl : s6_4_trl.all (step buckets 4 s6_3_t) = true := nodeOK (by decide +kernel) cs6_4_trll cs6_4_trlr
private theorem cs6_4_trrl : s6_4_trrl.all (step buckets 4 s6_3_t) = true := by decide +kernel
private theorem cs6_4_trrr : s6_4_trrr.all (step buckets 4 s6_3_t) = true := by decide +kernel
private theorem cs6_4_trr : s6_4_trr.all (step buckets 4 s6_3_t) = true := nodeOK (by decide +kernel) cs6_4_trrl cs6_4_trrr
private theorem cs6_4_tr : s6_4_tr.all (step buckets 4 s6_3_t) = true := nodeOK (by decide +kernel) cs6_4_trl cs6_4_trr
private theorem cs6_4_t : s6_4_t.all (step buckets 4 s6_3_t) = true := nodeOK (by decide +kernel) cs6_4_tl cs6_4_tr
private theorem cs6_5_tl : s6_5_tl.all (step buckets 5 s6_4_t) = true := by decide +kernel
private theorem cs6_5_tr : s6_5_tr.all (step buckets 5 s6_4_t) = true := by decide +kernel
private theorem cs6_5_t : s6_5_t.all (step buckets 5 s6_4_t) = true := nodeOK (by decide +kernel) cs6_5_tl cs6_5_tr
private theorem cs6_6_t : s6_6_t.all (step buckets 6 s6_5_t) = true := by decide +kernel
private theorem audit6 : audited buckets chain6 := ⟨cs6_6_t, cs6_5_t, cs6_4_t, cs6_3_t, cs6_2_t, cs6_1_t, trivial⟩

/-! The seven-prime certificate has 694 distinct states. -/

private def s7_1_t : States := (.node 9223372036854809088 240870 (.node 4466766250304 43890 .empty .empty) .empty)
private def s7_2_tlllll : States := (.node 4467908149316 2730 (.node 4467841040708 3990 (.node 1186770191441 6510 .empty .empty) .empty) (.node 5566282138945 14630 .empty .empty))
private def s7_2_tllllr : States := (.node 282593027425345 2730 (.node 5583462007873 8778 .empty .empty) (.node 282593031619649 2310 .empty .empty))
private def s7_2_tllll : States := .node 5567623988304 3990 s7_2_tlllll s7_2_tllllr
private def s7_2_tlllr : States := (.node 1147895509172288 3990 (.node 1125921448804628 3990 (.node 285960013086800 3990 .empty .empty) (.node 1143513634914576 2310 .empty .empty)) (.node 4504699412743429 3990 (.node 1147963154121024 8778 .empty .empty) (.node 4508084647297088 3990 .empty .empty)))
private def s7_2_tlll : States := .node 285958939672656 2310 s7_2_tllll s7_2_tlllr
private def s7_2_tllrll : States := (.node 4509183374328833 3570 (.node 4509183370396673 6510 (.node 4509098532209729 2310 .empty .empty) .empty) (.node 4789490921308224 2310 .empty .empty))
private def s7_2_tllrlr : States := (.node 5647113262285060 2310 (.node 5647113195176196 3990 .empty .empty) (.node 36029348924392072 16530 .empty .empty))
private def s7_2_tllrl : States := .node 4790589627630593 2730 s7_2_tllrll s7_2_tllrlr
private def s7_2_tllrr : States := (.node 72062061945815364 3990 (.node 72061993226600772 2310 (.node 72058693620925713 2310 .empty .empty) (.node 72062060871287104 2310 .empty .empty)) (.node 73202207390975237 2310 (.node 73187965090676996 3570 .empty .empty) (.node 73482566494339396 2310 .empty .empty)))
private def s7_2_tllr : States := .node 45601285416288290 2310 s7_2_tllrl s7_2_tllrr
private def s7_2_tll : States := .node 4508084664074320 6510 s7_2_tlll s7_2_tllr
private def s7_2_tlrlll : States := (.node 180751063689765504 2730 (.node 180742259040879234 2310 (.node 77688214899475717 3570 .empty .empty) .empty) (.node 182396334666449536 24738 .empty .empty))
private def s7_2_tlrllr : States := (.node 293091334510613504 2310 (.node 289444258463694852 2310 .empty .empty) (.node 293947840978305280 2310 .empty .empty))
private def s7_2_tlrll : States := .node 182396480827458176 6510 s7_2_tlrlll s7_2_tlrllr
private def s7_2_tlrlr : States := (.node 720578723660857344 2310 (.node 612632657641611392 3570 (.node 360289344646350081 4290 .empty .empty) (.node 621496922523828352 7770 .empty .empty)) (.node 720719469739149312 2730 (.node 720611709412180000 5610 .empty .empty) (.node 722862959470051360 3570 .empty .empty)))
private def s7_2_tlrl : States := .node 293947858158108932 2310 s7_2_tlrll s7_2_tlrlr
private def s7_2_tlrrll : States := (.node 729620565987590688 2730 (.node 729620557397656096 2310 (.node 722971269552832512 3570 .empty .empty) .empty) (.node 729621107287687712 2310 .empty .empty))
private def s7_2_tlrrlr : States := (.node 1154350874085052676 2310 (.node 1154346477129322816 2310 .empty .empty) (.node 1154350938509561860 2730 .empty .empty))
private def s7_2_tlrrl : States := .node 731872365801144864 2730 s7_2_tlrrll s7_2_tlrrlr
private def s7_2_tlrrr : States := (.node 1441504841443578880 2310 (.node 1242998170146832644 2730 (.node 1242998170146046272 4290 .empty .empty) (.node 1441223435182150656 6510 .empty .empty)) (.node 1445730333075968000 6510 (.node 1445726949988435009 2310 .empty .empty) (.node 1445731346960876544 2310 .empty .empty)))
private def s7_2_tlrr : States := .node 1242993773173276992 2730 s7_2_tlrrl s7_2_tlrrr
private def s7_2_tlr : States := .node 722971269552703488 2730 s7_2_tlrl s7_2_tlrr
private def s7_2_tl : States := .node 76562293517780229 2310 s7_2_tll s7_2_tlr
private def s7_2_trllll : States := (.node 1459242214294029312 2310 (.node 1446011739333201920 2310 (.node 1446007325197668416 2310 .empty .empty) .empty) (.node 1459448871204688896 2730 .empty .empty))
private def s7_2_trlllr : States := (.node 2342436957936287746 2310 (.node 2315413298050891808 2310 .empty .empty) (.node 2350881342495522850 2310 .empty .empty))
private def s7_2_trlll : States := .node 1463675376721986560 2730 s7_2_trllll s7_2_trlllr
private def s7_2_trllr : States := (.node 2918332595580829824 2310 (.node 2891313194700243074 2310 (.node 2486550496333561986 2310 .empty .empty) (.node 2891876144678699138 2310 .empty .empty)) (.node 2927342128621813922 2310 (.node 2927339932273868960 2310 .empty .empty) (.node 4631125660025245760 2730 .empty .empty)))
private def s7_2_trll : States := .node 2486022866010145410 2310 s7_2_trlll s7_2_trllr
private def s7_2_trlrll : States := (.node 5782622266282213440 2730 (.node 4685173256822476800 2310 (.node 4684869792702681152 3570 .empty .empty) .empty) (.node 5782626663255769092 2730 .empty .empty))
private def s7_2_trlrlr : States := (.node 5836669790064738564 2310 (.node 5836665461810397504 3570 .empty .empty) (.node 5838090363315704068 2310 .empty .empty))
private def s7_2_trlrl : States := .node 5836665393091182912 2310 s7_2_trlrll s7_2_trlrlr
private def s7_2_trlrr : States := (.node 9223978975863284360 2730 (.node 9223943782934807048 34410 (.node 9223934986976002696 10230 .empty .empty) (.node 9223970171213873802 2310 .empty .empty)) (.node 9226195591338427016 6510 (.node 9225623845394743936 6510 .empty .empty) (.node 9259401523216024072 32190 .empty .empty)))
private def s7_2_trlr : States := .node 5854684257292648704 2310 s7_2_trlrl s7_2_trlrr
private def s7_2_trl : States := .node 4631130056999063552 2730 s7_2_trll s7_2_trlr
private def s7_2_trrlll : States := (.node 9403516161536590472 2310 (.node 9378783607402824232 2730 (.node 9376531808126140968 2310 .empty .empty) .empty) (.node 9403516709144396288 48174 .empty .empty))
private def s7_2_trrllr : States := (.node 9404114295861584392 2730 (.node 9403551902108491904 2730 .empty .empty) (.node 9404114295895654922 2310 .empty .empty))
private def s7_2_trrll : States := .node 9403551893516976258 2310 s7_2_trrlll s7_2_trrllr
private def s7_2_trrlr : States := (.node 9799835023220834312 2310 (.node 9405803701920604288 3570 (.node 9405768517550080128 6510 .empty .empty) (.node 9406330911336727048 6510 .empty .empty)) (.node 9808877406713446920 2310 (.node 9808840573199581736 2310 .empty .empty) (.node 9808877406839112200 2310 .empty .empty)))
private def s7_2_trrl : States := .node 9405768509094396416 6510 s7_2_trrll s7_2_trrlr
private def s7_2_trrrl : States := (.node 9943985945290211360 2310 (.node 9943948570073794568 2730 (.node 9943948562020859912 2310 .empty .empty) (.node 9943948570073923592 3570 .empty .empty)) (.node 9952955211385569832 2310 (.node 9946378490645315584 3570 .empty .empty) (.node 9952955219438502440 2730 .empty .empty)))
private def s7_2_trrrr : States := (.node 11529813180561752714 2310 (.node 11529250239166849664 2730 (.node 11529250230574809730 2310 .empty .empty) (.node 11529777996189696138 2310 .empty .empty)) (.node 11709394902864921090 2310 (.node 11565244532563903112 2310 .empty .empty) (.node 11709922533188337674 2310 .empty .empty)))
private def s7_2_trrr : States := .node 11529250230440600066 7770 s7_2_trrrl s7_2_trrrr
private def s7_2_trr : States := .node 9808877406847664640 2310 s7_2_trrl s7_2_trrr
private def s7_2_tr : States := .node 9367489974389342216 2310 s7_2_trl s7_2_trr
private def s7_2_t : States := .node 1445941370589024256 2730 s7_2_tl s7_2_tr
private def s7_3_tllllll : States := (.node 287059797345360 798 (.node 287058455495761 462 (.node 282661751096401 210 .empty .empty) .empty) (.node 1147964228911428 798 .empty .empty))
private def s7_3_tlllllr : States := (.node 1429434977763396 546 (.node 1411864282022228 1330 .empty .empty) (.node 1429438214701380 1110 .empty .empty))
private def s7_3_tlllll : States := .node 1149079849878849 2926 s7_3_tllllll s7_3_tlllllr
private def s7_3_tllllrl : States := (.node 4509167252735301 1330 (.node 4509167251686481 210 (.node 1429455394652496 770 .empty .empty) .empty) (.node 4509184431555649 798 .empty .empty))
private def s7_3_tllllrr : States := (.node 4790590701372481 546 (.node 4789559640784976 210 .empty .empty) (.node 4790590705304657 210 .empty .empty))
private def s7_3_tllllr : States := .node 4509184444138577 1302 s7_3_tllllrl s7_3_tllllrr
private def s7_3_tllll : States := .node 1429439288459588 210 s7_3_tlllll s7_3_tllllr
private def s7_3_tlllrll : States := (.node 5648212980483333 798 (.node 5647113262285076 210 (.node 4790658351301633 210 .empty .empty) .empty) (.node 5651581035168068 1330 .empty .empty))
private def s7_3_tlllrlr : States := (.node 45601285416296482 210 (.node 38879429123940994 870 .empty .empty) (.node 72062061946077508 210 .empty .empty))
private def s7_3_tlllrl : States := .node 5932987376288068 770 s7_3_tlllrll s7_3_tlllrlr
private def s7_3_tlllrr : States := (.node 73202207390975253 210 (.node 73184615272039700 798 (.node 72063161730073940 1330 .empty .empty) (.node 73202207188665617 462 .empty .empty)) (.node 73482635213816132 210 (.node 73469441141129540 798 .empty .empty) (.node 73483683458467141 770 .empty .empty)))
private def s7_3_tlllr : States := .node 72063160387175761 770 s7_3_tlllrl s7_3_tlllrr
private def s7_3_tlll : States := .node 4790590705566785 462 s7_3_tllll s7_3_tlllr
private def s7_3_tllrlll : States := (.node 73487032253694212 210 (.node 73487032252645696 462 (.node 73486964607959364 462 .empty .empty) .empty) (.node 76562293517780245 210 .empty .empty))
private def s7_3_tllrllr : States := (.node 77705807085519889 210 (.node 77692681682240773 1190 .empty .empty) (.node 77705807085520133 210 .empty .empty))
private def s7_3_tllrll : States := .node 76566692638295365 770 s7_3_tllrlll s7_3_tllrllr
private def s7_3_tllrlrl : States := (.node 289444258463694868 210 (.node 183002863537529474 210 (.node 182968229054939776 930 .empty .empty) .empty) (.node 293091335601198145 330 .empty .empty))
private def s7_3_tllrlrr : States := (.node 311105733020095488 210 (.node 293947858158174468 330 .empty .empty) (.node 339549143574397222 1155 .empty .empty))
private def s7_3_tllrlr : States := .node 293947858158108932 210 s7_3_tllrlrl s7_3_tllrlrr
private def s7_3_tllrl : States := .node 77705807085520133 462 s7_3_tllrll s7_3_tllrlr
private def s7_3_tllrrll : States := (.node 613054872824578210 330 (.node 612632658178484386 210 (.node 586041931566555266 210 .empty .empty) .empty) (.node 613204405869092992 510 .empty .empty))
private def s7_3_tllrrlr : States := (.node 622062072079450274 462 (.node 621505719153852576 210 .empty .empty) (.node 622070867635609762 210 .empty .empty))
private def s7_3_tllrrl : States := .node 621496923060308128 870 s7_3_tllrrll s7_3_tllrrlr
private def s7_3_tllrrr : States := (.node 729761853365979680 390 (.node 723004246716319776 510 (.node 722971269552834560 210 .empty .empty) (.node 729621107287687712 330 .empty .empty)) (.node 731872365801275936 210 (.node 731870158724956704 714 .empty .empty) (.node 732013653179533856 390 .empty .empty)))
private def s7_3_tllrr : States := .node 690320872541087109 1785 s7_3_tllrrl s7_3_tllrrr
private def s7_3_tllr : States := .node 364792944543204613 390 s7_3_tllrl s7_3_tllrr
private def s7_3_tll : States := .node 73486964607696960 210 s7_3_tlll s7_3_tllr
private def s7_3_tlrllll : States := (.node 766221248639443616 910 (.node 766212443990557346 770 (.node 732013653179664928 210 .empty .empty) .empty) (.node 801683100514288484 1155 .empty .empty))
private def s7_3_tlrlllr : States := (.node 1154350869807120708 510 (.node 1154346545848799552 210 .empty .empty) (.node 1154350875175833924 330 .empty .empty))
private def s7_3_tlrlll : States := .node 1154051876732293444 510 s7_3_tlrllll s7_3_tlrlllr
private def s7_3_tlrllrl : States := (.node 1157430687981179905 510 (.node 1157430687977247745 930 (.node 1154350942804529412 210 .empty .empty) .empty) (.node 1157712094238675969 330 .empty .empty))
private def s7_3_tlrllrr : States := (.node 1175726561450529792 210 (.node 1175726492743963649 390 .empty .empty) (.node 1242998171220836676 390 .empty .empty))
private def s7_3_tlrllr : States := .node 1171222961839936512 570 s7_3_tlrllrl s7_3_tlrllrr
private def s7_3_tlrll : States := .node 1154350939583565892 390 s7_3_tlrlll s7_3_tlrllr
private def s7_3_tlrlrll : States := (.node 1445731348034946113 330 (.node 1445730334166814800 930 (.node 1441504842534360129 330 .empty .empty) .empty) (.node 1445731432856032256 1302 .empty .empty))
private def s7_3_tlrlrlr : States := (.node 1446011740424048704 330 (.node 1446008424981926977 462 .empty .empty) (.node 1446011808052678656 210 .empty .empty))
private def s7_3_tlrlrl : States := .node 1445941371679871040 390 s7_3_tlrlrll s7_3_tlrlrlr
private def s7_3_tlrlrr : States := (.node 1459448872295470145 390 (.node 1447155235788181764 770 (.node 1447150821652648256 770 .empty .empty) (.node 1459242214294357073 330 .empty .empty)) (.node 1463675377796056129 390 (.node 1459519308672537600 210 .empty .empty) (.node 1463745814189835264 210 .empty .empty)))
private def s7_3_tlrlr : States := .node 1446012839117460480 462 s7_3_tlrlrl s7_3_tlrlrr
private def s7_3_tlrl : States := .node 1441223436272931921 930 s7_3_tlrll s7_3_tlrlr
private def s7_3_tlrrlll : States := (.node 1626473606001755778 1155 (.node 1535733245705979140 910 (.node 1531229645809452353 1430 .empty .empty) .empty) (.node 1644426440411752064 1365 .empty .empty))
private def s7_3_tlrrllr : States := (.node 2315554035539257376 210 (.node 1972618736134423332 1365 .empty .empty) (.node 2351022079983888418 210 .empty .empty))
private def s7_3_tlrrll : States := .node 1963713242912426304 1365 s7_3_tlrrlll s7_3_tlrrllr
private def s7_3_tlrrlrl : States := (.node 2486585818144604802 330 (.node 2485996342307488392 570 (.node 2356528455757807910 1155 .empty .empty) .empty) (.node 2486594622793491072 390 .empty .empty))
private def s7_3_tlrrlrr : States := (.node 2604857556514586660 1155 (.node 2490531964542355139 1155 .empty .empty) (.node 2636384798914593026 1155 .empty .empty))
private def s7_3_tlrrlr : States := .node 2488274674413773442 210 s7_3_tlrrlrl s7_3_tlrrlrr
private def s7_3_tlrrl : States := .node 2351444294629982242 330 s7_3_tlrrll s7_3_tlrrlr
private def s7_3_tlrrrll : States := (.node 2918897744599449730 462 (.node 2892025678268604418 1110 (.node 2891876144687218818 330 .empty .empty) .empty) (.node 2927339930127042720 210 .empty .empty))
private def s7_3_tlrrrlr : States := (.node 2927342129158684834 462 (.node 2927339932274524320 330 .empty .empty) (.node 2927482866110179490 210 .empty .empty))
private def s7_3_tlrrrl : States := .node 2927339931737524352 1110 s7_3_tlrrrll s7_3_tlrrrlr
private def s7_3_tlrrrr : States := (.node 3003904422139594151 1155 (.node 2928054614303582368 390 (.node 2927905081284100258 462 .empty .empty) (.node 2964515402091218311 1155 .empty .empty)) (.node 3071493050959823522 770 (.node 3063013482028499074 770 .empty .empty) (.node 3932277446321996995 1155 .empty .empty)))
private def s7_3_tlrrr : States := .node 2927905080756273314 330 s7_3_tlrrrl s7_3_tlrrrr
private def s7_3_tlrr : States := .node 2891453932188606594 210 s7_3_tlrrl s7_3_tlrrr
private def s7_3_tlr : States := .node 1463956868878570496 546 s7_3_tlrl s7_3_tlrr
private def s7_3_tl : States := .node 732013653179662848 510 s7_3_tll s7_3_tlr
private def s7_3_trlllll : States := (.node 4685173257912995904 330 (.node 4684874190750240832 510 (.node 4631130058072805440 390 .empty .empty) .empty) (.node 4689374508204770565 510 .empty .empty))
private def s7_3_trllllr : States := (.node 4703187655331958784 210 (.node 4703183258374918208 210 .empty .empty) (.node 4972045731822109969 330 .empty .empty))
private def s7_3_trllll : States := .node 4689392100390814981 330 s7_3_trlllll s7_3_trllllr
private def s7_3_trlllrl : States := (.node 4976549331718964485 330 (.node 4976549331718898948 210 (.node 4973189245592159493 330 .empty .empty) .empty) (.node 4977692828105786625 462 .empty .empty))
private def s7_3_trlllrr : States := (.node 4977692845286704129 330 (.node 4977692845286638852 462 .empty .empty) (.node 4977978718309864448 770 .empty .empty))
private def s7_3_trlllr : States := .node 4977692845286638592 210 s7_3_trlllrl s7_3_trlllrr
private def s7_3_trlll : States := .node 4973189245592159492 210 s7_3_trllll s7_3_trlllr
private def s7_3_trllrll : States := (.node 5836669791138742596 330 (.node 5784051630325387268 546 (.node 5784047233351831616 546 .empty .empty) .empty) (.node 5836669859857957188 510 .empty .empty))
private def s7_3_trllrlr : States := (.node 5838090364406485316 330 (.node 5837795763002822916 510 .empty .empty) (.node 5838090364472545600 462 .empty .empty))
private def s7_3_trllrl : States := .node 5837791366029005120 714 s7_3_trllrll s7_3_trllrlr
private def s7_3_trllrr : States := (.node 5854684257293697284 210 (.node 5854679860320141632 210 (.node 5838094761446363396 330 .empty .empty) (.node 5854684257292910912 330 .empty .empty)) (.node 6126392225175721220 770 (.node 5856104830544662788 210 .empty .empty) (.node 6129470837398766913 770 .empty .empty)))
private def s7_3_trllr : States := .node 5838094761429324036 462 s7_3_trllrl s7_3_trllrr
private def s7_3_trll : States := .node 5782626664329773124 390 s7_3_trlll s7_3_trllr
private def s7_3_trlrlll : States := (.node 6514499029056913956 1365 (.node 6505593535834916928 1365 (.node 6142986101704361216 770 .empty .empty) .empty) (.node 6557244116752040256 1155 .empty .empty))
private def s7_3_trlrllr : States := (.node 9225625032164935377 3255 (.node 6566290347462394660 1155 .empty .empty) (.node 9226195591474741896 930 .empty .empty))
private def s7_3_trlrll : States := .node 6559636731363230016 1785 s7_3_trlrlll s7_3_trlrllr
private def s7_3_trlrlrl : States := (.node 9376532358016172584 330 (.node 9369882511693481992 210 (.node 9259401531808055944 870 .empty .empty) .empty) (.node 9378783607939826216 210 .empty .empty))
private def s7_3_trlrlrr : States := (.node 9378924895320312352 210 (.node 9378924894781342216 510 .empty .empty) (.node 9403524966219547272 210 .empty .empty))
private def s7_3_trlrlr : States := .node 9378924894781213224 390 s7_3_trlrlrl s7_3_trlrlrr
private def s7_3_trlrl : States := .node 9226230775710524042 210 s7_3_trlrll s7_3_trlrlr
private def s7_3_trlrrll : States := (.node 9404123100544541320 546 (.node 9404114845651435658 330 (.node 9404114295895655050 462 .empty .empty) .empty) (.node 9404123650302419080 390 .empty .empty))
private def s7_3_trlrrlr : States := (.node 9406331461228855816 930 (.node 9405803701922701442 210 .empty .empty) (.node 9406339716019683976 1302 .empty .empty))
private def s7_3_trlrrl : States := .node 9405768517684331136 1302 s7_3_trlrrll s7_3_trlrrlr
private def s7_3_trlrrr : States := (.node 9410276593758470736 3255 (.node 9406375450148085896 510 (.node 9406366095709348362 210 .empty .empty) (.node 9408342491736122497 1365 .empty .empty)) (.node 9410312885294933121 1785 (.node 9410277700920476801 3255 .empty .empty) (.node 9413123694719042090 770 .empty .empty)))
private def s7_3_trlrr : States := .node 9406340265777561736 930 s7_3_trlrrl s7_3_trlrrr
private def s7_3_trlr : States := .node 9404088457371877896 6882 s7_3_trlrl s7_3_trlrr
private def s7_3_trl : States := .node 6129475234372257028 770 s7_3_trll s7_3_trlr
private def s7_3_trrllll : States := (.node 9809018144201802248 1110 (.node 9808877956594926120 462 (.node 9808877406847664648 330 .empty .empty) .empty) (.node 9809440356700422794 770 .empty .empty))
private def s7_3_trrlllr : States := (.node 9882359973342004036 1155 (.node 9811269952741736960 210 .empty .empty) (.node 9943948570612893704 210 .empty .empty))
private def s7_3_trrlll : States := .node 9811129215117066760 210 s7_3_trrllll s7_3_trrlllr
private def s7_3_trrllrl : States := (.node 9946343306407479304 546 (.node 9946237203938017320 210 (.node 9943985945290211368 330 .empty .empty) .empty) (.node 9946343306407608328 714 .empty .empty))
private def s7_3_trrllrr : States := (.node 9952955219975504424 210 (.node 9946378491184285728 210 .empty .empty) (.node 9952955761275601448 330 .empty .empty))
private def s7_3_trrllr : States := .node 9946378490645315592 510 s7_3_trrllrl s7_3_trrllrr
private def s7_3_trrll : States := .node 9943950761052504072 462 s7_3_trrlll s7_3_trrllr
private def s7_3_trrlrll : States := (.node 9952992594789302824 462 (.node 9952955769867635232 210 (.node 9952955769328665096 510 .empty .empty) .empty) (.node 9952993144679334432 462 .empty .empty))
private def s7_3_trrlrlr : States := (.node 9982407425103765632 1190 (.node 9980014879748653218 770 .empty .empty) (.node 9988984147991495336 770 .empty .empty))
private def s7_3_trrlrl : States := .node 9955244402655920680 546 s7_3_trrlrll s7_3_trrlrlr
private def s7_3_trrlrr : States := (.node 10665475012657452682 1155 (.node 10530882682211193644 1155 (.node 10521836451518665032 1155 .empty .empty) (.node 10533134545912386092 1365 .empty .empty)) (.node 10683427847067973256 1365 (.node 10667419026520577672 3255 .empty .empty) (.node 10850055666450608648 1365 .empty .empty)))
private def s7_3_trrlr : States := .node 10019566455735992580 1785 s7_3_trrlrl s7_3_trrlrr
private def s7_3_trrl : States := .node 9952955769328536104 390 s7_3_trrll s7_3_trrlr
private def s7_3_trrrlll : States := (.node 11529532832194275009 1365 (.node 11529532823606429379 1155 (.node 10852061244412695048 3255 .empty .empty) .empty) (.node 11529813180561785482 330 .empty .empty))
private def s7_3_trrrllr : States := (.node 11531502038980534914 210 (.node 11529821985213293192 390 .empty .empty) (.node 11565842666922967690 462 .empty .empty))
private def s7_3_trrrll : States := .node 11529821976520598026 1110 s7_3_trrrlll s7_3_trrrllr
private def s7_3_trrrlr : States := (.node 11709394902864921218 462 (.node 11709368516599120392 1110 (.node 11709359727084864128 210 .empty .empty) (.node 11709394902730711554 1554 .empty .empty)) (.node 11709922533188337802 462 (.node 11709394911456436864 546 .empty .empty) (.node 11709924732756983818 770 .empty .empty)))
private def s7_3_trrrl : States := .node 11709359720640316040 330 s7_3_trrrll s7_3_trrrlr
private def s7_3_trrrrll : States := (.node 11714184393786229314 1155 (.node 11711646702680711682 210 (.node 11709957854999380490 330 .empty .empty) .empty) (.node 11718404301688308258 770 .empty .empty))
private def s7_3_trrrrlr : States := (.node 12114861153415504386 2590 (.node 12114720416061358722 770 .empty .empty) (.node 12115283366039782026 770 .empty .empty))
private def s7_3_trrrrl : States := .node 12106240982421504138 770 s7_3_trrrrll s7_3_trrrrlr
private def s7_3_trrrrr : States := (.node 14584085276437565992 1365 (.node 13155929858386006090 1155 (.node 12285820370401525896 770 .empty .empty) (.node 14575074230099040328 1365 .empty .empty)) (.node 14638128468208046632 1155 (.node 14628818362776604744 1785 .empty .empty) (.node 15646967770029150988 1155 .empty .empty)))
private def s7_3_trrrr : States := .node 12150712519018676904 770 s7_3_trrrrl s7_3_trrrrr
private def s7_3_trrr : States := .node 11709957854967407112 390 s7_3_trrrl s7_3_trrrr
private def s7_3_trr : States := .node 10850126035228856842 1155 s7_3_trrl s7_3_trrr
private def s7_3_tr : States := .node 9696607496047203976 1155 s7_3_trl s7_3_trr
private def s7_3_t : States := .node 4630848587323953216 570 s7_3_tl s7_3_tr
private def s7_4_tlllll : States := (.node 73470558105257300 266 (.node 5652680820475205 266 (.node 4790659425043537 42 .empty .empty) (.node 5933056095764820 70 .empty .empty)) (.node 73487033327436100 42 (.node 73483752177943893 70 .empty .empty) .empty))
private def s7_4_tllllr : States := (.node 77991681199260753 70 (.node 77705807085520149 42 (.node 76566761357772117 70 .empty .empty) .empty) (.node 77991748845257989 70 (.node 77991681199523141 154 .empty .empty) .empty))
private def s7_4_tllll : States := .node 73488148948403537 154 s7_4_tlllll s7_4_tllllr
private def s7_4_tlllrl : States := (.node 613204406405965986 30 (.node 339549143574405414 105 (.node 311105734110680145 30 .empty .empty) .empty) (.node 690338465264004519 105 (.node 622070868172480674 42 .empty .empty) .empty))
private def s7_4_tlllrr : States := (.node 1154350943895310660 30 (.node 804075715125742436 105 (.node 768473048487207586 70 .empty .empty) .empty) (.node 1445731433946879057 186 (.node 1175726561467634689 30 .empty .empty) .empty))
private def s7_4_tlllr : States := .node 732013653179664928 30 s7_4_tlllrl s7_4_tlllrr
private def s7_4_tlll : States := .node 293947858158174484 30 s7_4_tllll s7_4_tlllr
private def s7_4_tllrll : States := (.node 1459519309763318865 30 (.node 1447155236879028548 110 (.node 1446012840208307265 66 .empty .empty) (.node 1447155304507658500 70 .empty .empty)) (.node 1463956869969417281 78 (.node 1463745815263904849 30 .empty .empty) .empty))
private def s7_4_tllrlr : States := (.node 1972760024586816356 195 (.node 1646748677727364738 105 (.node 1535733246780048709 130 .empty .empty) .empty) (.node 2351585032118347810 30 (.node 2301954494345422756 455 .empty .empty) .empty))
private def s7_4_tllrl : States := .node 1464027306346419200 42 s7_4_tllrll s7_4_tllrlr
private def s7_4_tllrrl : States := (.node 2604998294002952244 105 (.node 2492783841665459923 105 (.node 2488846422641255042 30 .empty .empty) .empty) (.node 2892025678268604546 30 (.node 2645392152788156710 165 .empty .empty) .empty))
private def s7_4_tllrrr : States := (.node 2928054614337661090 30 (.node 2927905081293144226 66 (.node 2927482866647050402 42 .empty .empty) .empty) (.node 3004045159627959735 105 (.node 2964656139579581847 105 .empty .empty) .empty))
private def s7_4_tllrr : States := .node 2927348728367548576 30 s7_4_tllrrl s7_4_tllrrr
private def s7_4_tllr : States := .node 2356669193246173494 105 s7_4_tllrl s7_4_tllrr
private def s7_4_tll : States := .node 1446011809143525456 30 s7_4_tlll s7_4_tllr
private def s7_4_tlrlll : States := (.node 3073885596851808930 70 (.node 3072056003094282914 110 (.node 3005047936244204967 231 .empty .empty) (.node 3072205545231526560 130 .empty .empty)) (.node 3292847558846786981 195 (.node 3148059743598118887 385 .empty .empty) .empty))
private def s7_4_tlrllr : States := (.node 4703187656422477888 30 (.node 4689392100390814981 30 (.node 3950270000589547201 195 .empty .empty) .empty) (.node 4976549331718964501 30 (.node 4973189245592159509 30 .empty .empty) .empty))
private def s7_4_tlrll : States := .node 3932317166179550915 165 s7_4_tlrlll s7_4_tlrllr
private def s7_4_tlrlrl : States := (.node 4977978719400449089 110 (.node 4977692845286704389 66 (.node 4977692845286704145 30 .empty .empty) .empty) (.node 5302446973215393191 165 (.node 4995993116819346432 70 .empty .empty) .empty))
private def s7_4_tlrlrr : States := (.node 5599198564440491168 105 (.node 5598620199354508710 105 (.node 5559231177158714758 105 .empty .empty) .empty) (.node 5784051631399391300 78 (.node 5599754917366089126 231 .empty .empty) .empty))
private def s7_4_tlrlr : States := .node 5302578914073863557 255 s7_4_tlrlrl s7_4_tlrlrr
private def s7_4_tlrl : States := .node 4977692845286638852 42 s7_4_tlrll s7_4_tlrlr
private def s7_4_tlrrll : States := (.node 5842599478037927173 110 (.node 5842300479594386693 170 (.node 5838094762520105284 66 .empty .empty) .empty) (.node 5856104831635444036 30 (.node 5854684258367701316 30 .empty .empty) .empty))
private def s7_4_tlrrlr : States := (.node 6126392226266502469 110 (.node 5856109228675322116 30 (.node 5856109228658282756 42 .empty .empty) .empty) (.node 6130895808780129601 154 (.node 6129475235446326597 110 .empty .empty) .empty))
private def s7_4_tlrrl : States := .node 5856104831701504320 42 s7_4_tlrrll s7_4_tlrrlr
private def s7_4_tlrrrl : States := (.node 6147489701601215748 70 (.node 6144406692404679940 70 (.node 6142986101704688977 110 .empty .empty) .empty) (.node 6566290898426430308 165 (.node 6514640317509306980 195 .empty .empty) .empty))
private def s7_4_tlrrrr : States := (.node 6895687678362814374 385 (.node 6586556623094973220 105 (.node 6577651129872976192 105 .empty .empty) .empty) (.node 7896590572705236355 231 (.node 7865065390279378311 165 .empty .empty) .empty))
private def s7_4_tlrrr : States := .node 6568683513037620036 255 s7_4_tlrrrl s7_4_tlrrrr
private def s7_4_tlrr : States := .node 6130900222916711684 154 s7_4_tlrrl s7_4_tlrrr
private def s7_4_tlr : States := .node 5837795764076564804 102 s7_4_tlrl s7_4_tlrr
private def s7_4_tl : States := .node 3005045737212562609 105 s7_4_tll s7_4_tlr
private def s7_4_trllll : States := (.node 9378924895320312360 30 (.node 9192484319427265987 385 (.node 7905032777561228449 165 .empty .empty) (.node 9262251465980813962 174 .empty .empty)) (.node 9406340265911812744 186 (.node 9380354334608771940 105 .empty .empty) .empty))
private def s7_4_trlllr : States := (.node 9410594360274003075 105 (.node 9410277702128469713 651 (.node 9406375450150183050 30 .empty .empty) .empty) (.node 9714630699239642760 105 (.node 9415375494532735530 70 .empty .empty) .empty))
private def s7_4_trlll : States := .node 9406374900392305290 42 s7_4_trllll s7_4_trlllr
private def s7_4_trllrl : States := (.node 9884752587955553092 105 (.node 9844869518262962856 290 (.node 9811700961197073034 70 .empty .empty) .empty) (.node 9946378491184285736 30 (.node 9946343306946578440 42 .empty .empty) .empty))
private def s7_4_trllrr : States := (.node 9955385690034309672 78 (.node 9955244403192922664 42 (.node 9952993144679334440 66 .empty .empty) .empty) (.node 9955385690573408800 42 (.node 9955385690034438664 102 .empty .empty) .empty))
private def s7_4_trllr : States := .node 9952955769867635240 30 s7_4_trllrl s7_4_trllrr
private def s7_4_trll : States := .node 9811269952741736968 30 s7_4_trlll s7_4_trllr
private def s7_4_trlrll : States := (.node 9988992952674452136 70 (.node 9982979173331247240 170 (.node 9982407425642735778 70 .empty .empty) .empty) (.node 10019865523437979940 105 (.node 9989584481382204074 154 .empty .empty) .empty))
private def s7_4_trlrlr : States := (.node 10524229057542281544 105 (.node 10060100106786006405 595 (.node 10026480109287293796 231 .empty .empty) .empty) (.node 10532976771513635660 255 (.node 10530883233192006508 165 .empty .empty) .empty))
private def s7_4_trlrl : States := .node 10026442734475332192 105 s7_4_trlrll s7_4_trlrlr
private def s7_4_trlrrl : States := (.node 10563770953754809481 465 (.node 10561826939890111627 165 (.node 10533275834364779116 195 .empty .empty) .empty) (.node 10579850143046382729 195 (.node 10563806138129265801 255 .empty .empty) .empty))
private def s7_4_trlrrr : States := (.node 10852061795395670616 465 (.node 10850127135013115530 231 (.node 10685750084383061642 105 .empty .empty) .empty) (.node 10852377903762027018 105 (.node 10852071148875716232 651 .empty .empty) .empty))
private def s7_4_trlrr : States := .node 10667419027747673817 465 s7_4_trlrrl s7_4_trlrrr
private def s7_4_trlr : States := .node 10533134550744355628 105 s7_4_trlrl s7_4_trlrr
private def s7_4_trl : States := .node 9980577831883112618 110 s7_4_trll s7_4_trlr
private def s7_4_trrlll : States := (.node 11709368525325369992 30 (.node 11531784700731631315 105 (.node 10868079969423111816 273 .empty .empty) (.node 11532073785060532874 30 .empty .empty)) (.node 11709966650958193162 222 (.node 11709957854999380618 66 .empty .empty) .empty))
private def s7_4_trrllr : States := (.node 11714150317790168785 105 (.node 11712209654815171082 30 (.node 11711646711270646402 42 .empty .empty) .empty) (.node 11714185502157809345 273 (.node 11714185493570488003 231 .empty .empty) .empty))
private def s7_4_trrll : States := .node 11709966659650364040 78 s7_4_trrlll s7_4_trrllr
private def s7_4_trrlrl : States := (.node 11724337289064596326 385 (.node 11720796838992456226 70 (.node 11718967253822767658 110 .empty .empty) .empty) (.node 12115283366048334474 110 (.node 12002451056241514185 165 .empty .empty) .empty))
private def s7_4_trrlrr : States := (.node 12188204099519825863 385 (.node 12151312852400997034 154 (.node 12117112961955439234 70 .empty .empty) .empty) (.node 12294827707095220904 110 (.node 12286385519420145802 154 .empty .empty) .empty))
private def s7_4_trrlr : States := .node 12115432899495502346 370 s7_4_trrlrl s7_4_trrlrr
private def s7_4_trrl : States := .node 11716436262321496658 105 s7_4_trrll s7_4_trrlr
private def s7_4_trrrll : States := (.node 12989270857508763337 195 (.node 12971318023096145611 165 (.node 12294865088351470242 154 .empty .empty) .empty) (.node 13155930958170264779 231 (.node 13155899226647278152 195 .empty .empty) .empty))
private def s7_4_trrrlr : States := (.node 14637829960078905928 255 (.node 14584085827401341544 195 (.node 13157075554409632074 385 .empty .empty) .empty) (.node 14647131828987811912 105 (.node 14638129019188597352 165 .empty .empty) .empty))
private def s7_4_trrrl : States := .node 13155969595423429194 165 s7_4_trrrll s7_4_trrrlr
private def s7_4_trrrrl : States := (.node 15667234045661729548 105 (.node 15646967771254149964 165 (.node 14966962866301359784 385 .empty .empty) .empty) (.node 15739296032981307948 273 (.node 15730390539759310920 273 .empty .empty) .empty))
private def s7_4_trrrrr : States := (.node 15784174253648138508 255 (.node 15784134672436613448 357 (.node 15782080706736574764 165 .empty .empty) .empty) (.node 15935832581876144014 385 (.node 15791087356218626860 231 .empty .empty) .empty))
private def s7_4_trrrr : States := .node 15782041125525049672 231 s7_4_trrrrl s7_4_trrrrr
private def s7_4_trrr : States := .node 14656142875307463208 105 s7_4_trrrl s7_4_trrrr
private def s7_4_trr : States := .node 12294827713539771040 70 s7_4_trrl s7_4_trrr
private def s7_4_tr : States := .node 10860278930507223854 385 s7_4_trl s7_4_trr
private def s7_4_t : States := .node 7904454412475237799 165 s7_4_tl s7_4_tr
private def s7_5_tllll : States := (.node 1464027307437266001 6 (.node 1447155305598505300 10 (.node 77991749918999893 14 .empty .empty) .empty) (.node 2645532890276522294 15 .empty .empty))
private def s7_5_tlllr : States := (.node 3074457345079290530 10 (.node 3005188673732570551 21 .empty .empty) (.node 3150452358209581047 35 .empty .empty))
private def s7_5_tlll : States := .node 2928054614874532002 6 s7_5_tllll s7_5_tlllr
private def s7_5_tllrl : States := (.node 4995993117909931089 10 (.node 4977692845286704405 6 (.node 4607938792011575269 65 .empty .empty) .empty) (.node 5302596506796780967 15 .empty .empty))
private def s7_5_tllrr : States := (.node 5860613945266885893 10 (.node 5856109229749064004 6 .empty .empty) (.node 6130900224007558469 22 .empty .empty))
private def s7_5_tllr : States := .node 5599763713459119526 21 s7_5_tllrl s7_5_tllrr
private def s7_5_tll : States := .node 3952592237905159891 15 s7_5_tlll s7_5_tllr
private def s7_5_tlrll : States := (.node 6586697911547366244 15 (.node 6148914690145670404 14 (.node 6147489702675285333 10 .empty .empty) .empty) (.node 6915962750088423334 35 .empty .empty))
private def s7_5_tlrlr : States := (.node 7905041573654252721 15 (.node 7904603946056625591 15 .empty .empty) (.node 7905597926579848615 33 .empty .empty))
private def s7_5_tlrl : States := .node 7865214923860764055 15 s7_5_tlrll s7_5_tlrlr
private def s7_5_tlrrl : States := (.node 9991845085878854314 14 (.node 9982979173870217386 10 (.node 9955385690573408808 6 .empty .empty) .empty) (.node 10028872723900844900 21 .empty .empty))
private def s7_5_tlrrr : States := (.node 10582102011617817739 15 (.node 10533275839215623020 15 .empty .empty) (.node 10852071699858691801 93 .empty .empty))
private def s7_5_tlrr : States := .node 10060399174487993767 35 s7_5_tlrrl s7_5_tlrrr
private def s7_5_tlr : States := .node 9201531238540609511 55 s7_5_tlrl s7_5_tlrr
private def s7_5_tl : States := .node 6144406693495461205 10 s7_5_tll s7_5_tlr
private def s7_5_trlll : States := (.node 11716437370695689939 21 (.node 11712218459498128010 6 (.node 10870402206738724490 21 .empty .empty) .empty) (.node 11721359791126915626 10 .empty .empty))
private def s7_5_trllr : States := (.node 12117684708035437194 10 (.node 12020474259436050137 15 .empty .empty) (.node 12190596714133383127 35 .empty .empty))
private def s7_5_trll : States := .node 11726729895088221046 35 s7_5_trlll s7_5_trllr
private def s7_5_trlrl : States := (.node 12372819394739031793 35 (.node 12297257634245552802 14 (.node 12295428040485929642 22 .empty .empty) .empty) (.node 12372856769550993383 77 .empty .empty))
private def s7_5_trlrr : States := (.node 13158221463958696538 15 (.node 13155970695207687883 33 .empty .empty) (.node 13166122490701796206 55 .empty .empty))
private def s7_5_trlr : States := .node 12991593094823851739 15 s7_5_trlrl s7_5_trlrr
private def s7_5_trl : States := .node 12294836511780276904 10 s7_5_trll s7_5_trlr
private def s7_5_trrll : States := (.node 15667374784377181004 15 (.node 14984986069493798568 35 (.node 14656143426290113128 15 .empty .empty) .empty) (.node 15739437321433700972 39 .empty .empty))
private def s7_5_trrlr : States := (.node 15802448138648082760 21 (.node 15793181454111003468 51 .empty .empty) (.node 15802487719859607852 15 .empty .empty))
private def s7_5_trrl : States := .node 15791087907199439724 33 s7_5_trrll s7_5_trrlr
private def s7_5_trrr : States := (.node 16120484704298915758 77 (.node 15825279652925633933 85 (.node 15823177309921039791 55 .empty .empty) (.node 15956107653601752974 35 .empty .empty)) (.node 18241675592314836943 55 (.node 17272806426495669993 55 .empty .empty) (.node 18417281328200275403 77 .empty .empty)))
private def s7_5_trr : States := .node 15811353631851205420 21 s7_5_trrl s7_5_trrr
private def s7_5_tr : States := .node 13173923529619781321 39 s7_5_trl s7_5_trr
private def s7_5_t : States := .node 10862530799040394030 35 s7_5_tl s7_5_tr
private def s7_6_tl : States := (.node 12297829382473034410 2 (.node 7905747460161236407 3 (.node 6148914691236517205 2 .empty .empty) (.node 9221947047754575863 5 .empty .empty)) (.node 13168515096725420926 5 (.node 12375249384164552695 7 .empty .empty) .empty))
private def s7_6_tr : States := (.node 17290829629690207993 5 (.node 15843593119137103279 5 (.node 15811494920322472812 3 .empty .empty) (.node 16140759776024524718 7 .empty .empty)) (.node 18426328264493488111 11 (.node 18262091401530898399 5 .empty .empty) .empty))
private def s7_6_t : States := .node 13176245766935394011 3 s7_6_tl s7_6_tr
private def s7_7_t : States := (.node 18446744073709551615 1 .empty .empty)
private def chain7 : List States := [s7_7_t, s7_6_t, s7_5_t, s7_4_t, s7_3_t, s7_2_t, s7_1_t]
private theorem cs7_1_t : s7_1_t.all (step buckets 1 .empty) = true := by decide +kernel
private theorem cs7_2_tlllll : s7_2_tlllll.all (step buckets 2 s7_1_t) = true := by decide +kernel
private theorem cs7_2_tllllr : s7_2_tllllr.all (step buckets 2 s7_1_t) = true := by decide +kernel
private theorem cs7_2_tllll : s7_2_tllll.all (step buckets 2 s7_1_t) = true := nodeOK (by decide +kernel) cs7_2_tlllll cs7_2_tllllr
private theorem cs7_2_tlllr : s7_2_tlllr.all (step buckets 2 s7_1_t) = true := by decide +kernel
private theorem cs7_2_tlll : s7_2_tlll.all (step buckets 2 s7_1_t) = true := nodeOK (by decide +kernel) cs7_2_tllll cs7_2_tlllr
private theorem cs7_2_tllrll : s7_2_tllrll.all (step buckets 2 s7_1_t) = true := by decide +kernel
private theorem cs7_2_tllrlr : s7_2_tllrlr.all (step buckets 2 s7_1_t) = true := by decide +kernel
private theorem cs7_2_tllrl : s7_2_tllrl.all (step buckets 2 s7_1_t) = true := nodeOK (by decide +kernel) cs7_2_tllrll cs7_2_tllrlr
private theorem cs7_2_tllrr : s7_2_tllrr.all (step buckets 2 s7_1_t) = true := by decide +kernel
private theorem cs7_2_tllr : s7_2_tllr.all (step buckets 2 s7_1_t) = true := nodeOK (by decide +kernel) cs7_2_tllrl cs7_2_tllrr
private theorem cs7_2_tll : s7_2_tll.all (step buckets 2 s7_1_t) = true := nodeOK (by decide +kernel) cs7_2_tlll cs7_2_tllr
private theorem cs7_2_tlrlll : s7_2_tlrlll.all (step buckets 2 s7_1_t) = true := by decide +kernel
private theorem cs7_2_tlrllr : s7_2_tlrllr.all (step buckets 2 s7_1_t) = true := by decide +kernel
private theorem cs7_2_tlrll : s7_2_tlrll.all (step buckets 2 s7_1_t) = true := nodeOK (by decide +kernel) cs7_2_tlrlll cs7_2_tlrllr
private theorem cs7_2_tlrlr : s7_2_tlrlr.all (step buckets 2 s7_1_t) = true := by decide +kernel
private theorem cs7_2_tlrl : s7_2_tlrl.all (step buckets 2 s7_1_t) = true := nodeOK (by decide +kernel) cs7_2_tlrll cs7_2_tlrlr
private theorem cs7_2_tlrrll : s7_2_tlrrll.all (step buckets 2 s7_1_t) = true := by decide +kernel
private theorem cs7_2_tlrrlr : s7_2_tlrrlr.all (step buckets 2 s7_1_t) = true := by decide +kernel
private theorem cs7_2_tlrrl : s7_2_tlrrl.all (step buckets 2 s7_1_t) = true := nodeOK (by decide +kernel) cs7_2_tlrrll cs7_2_tlrrlr
private theorem cs7_2_tlrrr : s7_2_tlrrr.all (step buckets 2 s7_1_t) = true := by decide +kernel
private theorem cs7_2_tlrr : s7_2_tlrr.all (step buckets 2 s7_1_t) = true := nodeOK (by decide +kernel) cs7_2_tlrrl cs7_2_tlrrr
private theorem cs7_2_tlr : s7_2_tlr.all (step buckets 2 s7_1_t) = true := nodeOK (by decide +kernel) cs7_2_tlrl cs7_2_tlrr
private theorem cs7_2_tl : s7_2_tl.all (step buckets 2 s7_1_t) = true := nodeOK (by decide +kernel) cs7_2_tll cs7_2_tlr
private theorem cs7_2_trllll : s7_2_trllll.all (step buckets 2 s7_1_t) = true := by decide +kernel
private theorem cs7_2_trlllr : s7_2_trlllr.all (step buckets 2 s7_1_t) = true := by decide +kernel
private theorem cs7_2_trlll : s7_2_trlll.all (step buckets 2 s7_1_t) = true := nodeOK (by decide +kernel) cs7_2_trllll cs7_2_trlllr
private theorem cs7_2_trllr : s7_2_trllr.all (step buckets 2 s7_1_t) = true := by decide +kernel
private theorem cs7_2_trll : s7_2_trll.all (step buckets 2 s7_1_t) = true := nodeOK (by decide +kernel) cs7_2_trlll cs7_2_trllr
private theorem cs7_2_trlrll : s7_2_trlrll.all (step buckets 2 s7_1_t) = true := by decide +kernel
private theorem cs7_2_trlrlr : s7_2_trlrlr.all (step buckets 2 s7_1_t) = true := by decide +kernel
private theorem cs7_2_trlrl : s7_2_trlrl.all (step buckets 2 s7_1_t) = true := nodeOK (by decide +kernel) cs7_2_trlrll cs7_2_trlrlr
private theorem cs7_2_trlrr : s7_2_trlrr.all (step buckets 2 s7_1_t) = true := by decide +kernel
private theorem cs7_2_trlr : s7_2_trlr.all (step buckets 2 s7_1_t) = true := nodeOK (by decide +kernel) cs7_2_trlrl cs7_2_trlrr
private theorem cs7_2_trl : s7_2_trl.all (step buckets 2 s7_1_t) = true := nodeOK (by decide +kernel) cs7_2_trll cs7_2_trlr
private theorem cs7_2_trrlll : s7_2_trrlll.all (step buckets 2 s7_1_t) = true := by decide +kernel
private theorem cs7_2_trrllr : s7_2_trrllr.all (step buckets 2 s7_1_t) = true := by decide +kernel
private theorem cs7_2_trrll : s7_2_trrll.all (step buckets 2 s7_1_t) = true := nodeOK (by decide +kernel) cs7_2_trrlll cs7_2_trrllr
private theorem cs7_2_trrlr : s7_2_trrlr.all (step buckets 2 s7_1_t) = true := by decide +kernel
private theorem cs7_2_trrl : s7_2_trrl.all (step buckets 2 s7_1_t) = true := nodeOK (by decide +kernel) cs7_2_trrll cs7_2_trrlr
private theorem cs7_2_trrrl : s7_2_trrrl.all (step buckets 2 s7_1_t) = true := by decide +kernel
private theorem cs7_2_trrrr : s7_2_trrrr.all (step buckets 2 s7_1_t) = true := by decide +kernel
private theorem cs7_2_trrr : s7_2_trrr.all (step buckets 2 s7_1_t) = true := nodeOK (by decide +kernel) cs7_2_trrrl cs7_2_trrrr
private theorem cs7_2_trr : s7_2_trr.all (step buckets 2 s7_1_t) = true := nodeOK (by decide +kernel) cs7_2_trrl cs7_2_trrr
private theorem cs7_2_tr : s7_2_tr.all (step buckets 2 s7_1_t) = true := nodeOK (by decide +kernel) cs7_2_trl cs7_2_trr
private theorem cs7_2_t : s7_2_t.all (step buckets 2 s7_1_t) = true := nodeOK (by decide +kernel) cs7_2_tl cs7_2_tr
private theorem cs7_3_tllllll : s7_3_tllllll.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tlllllr : s7_3_tlllllr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tlllll : s7_3_tlllll.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tllllll cs7_3_tlllllr
private theorem cs7_3_tllllrl : s7_3_tllllrl.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tllllrr : s7_3_tllllrr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tllllr : s7_3_tllllr.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tllllrl cs7_3_tllllrr
private theorem cs7_3_tllll : s7_3_tllll.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tlllll cs7_3_tllllr
private theorem cs7_3_tlllrll : s7_3_tlllrll.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tlllrlr : s7_3_tlllrlr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tlllrl : s7_3_tlllrl.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tlllrll cs7_3_tlllrlr
private theorem cs7_3_tlllrr : s7_3_tlllrr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tlllr : s7_3_tlllr.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tlllrl cs7_3_tlllrr
private theorem cs7_3_tlll : s7_3_tlll.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tllll cs7_3_tlllr
private theorem cs7_3_tllrlll : s7_3_tllrlll.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tllrllr : s7_3_tllrllr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tllrll : s7_3_tllrll.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tllrlll cs7_3_tllrllr
private theorem cs7_3_tllrlrl : s7_3_tllrlrl.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tllrlrr : s7_3_tllrlrr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tllrlr : s7_3_tllrlr.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tllrlrl cs7_3_tllrlrr
private theorem cs7_3_tllrl : s7_3_tllrl.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tllrll cs7_3_tllrlr
private theorem cs7_3_tllrrll : s7_3_tllrrll.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tllrrlr : s7_3_tllrrlr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tllrrl : s7_3_tllrrl.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tllrrll cs7_3_tllrrlr
private theorem cs7_3_tllrrr : s7_3_tllrrr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tllrr : s7_3_tllrr.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tllrrl cs7_3_tllrrr
private theorem cs7_3_tllr : s7_3_tllr.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tllrl cs7_3_tllrr
private theorem cs7_3_tll : s7_3_tll.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tlll cs7_3_tllr
private theorem cs7_3_tlrllll : s7_3_tlrllll.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tlrlllr : s7_3_tlrlllr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tlrlll : s7_3_tlrlll.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tlrllll cs7_3_tlrlllr
private theorem cs7_3_tlrllrl : s7_3_tlrllrl.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tlrllrr : s7_3_tlrllrr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tlrllr : s7_3_tlrllr.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tlrllrl cs7_3_tlrllrr
private theorem cs7_3_tlrll : s7_3_tlrll.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tlrlll cs7_3_tlrllr
private theorem cs7_3_tlrlrll : s7_3_tlrlrll.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tlrlrlr : s7_3_tlrlrlr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tlrlrl : s7_3_tlrlrl.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tlrlrll cs7_3_tlrlrlr
private theorem cs7_3_tlrlrr : s7_3_tlrlrr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tlrlr : s7_3_tlrlr.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tlrlrl cs7_3_tlrlrr
private theorem cs7_3_tlrl : s7_3_tlrl.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tlrll cs7_3_tlrlr
private theorem cs7_3_tlrrlll : s7_3_tlrrlll.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tlrrllr : s7_3_tlrrllr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tlrrll : s7_3_tlrrll.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tlrrlll cs7_3_tlrrllr
private theorem cs7_3_tlrrlrl : s7_3_tlrrlrl.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tlrrlrr : s7_3_tlrrlrr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tlrrlr : s7_3_tlrrlr.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tlrrlrl cs7_3_tlrrlrr
private theorem cs7_3_tlrrl : s7_3_tlrrl.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tlrrll cs7_3_tlrrlr
private theorem cs7_3_tlrrrll : s7_3_tlrrrll.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tlrrrlr : s7_3_tlrrrlr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tlrrrl : s7_3_tlrrrl.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tlrrrll cs7_3_tlrrrlr
private theorem cs7_3_tlrrrr : s7_3_tlrrrr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_tlrrr : s7_3_tlrrr.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tlrrrl cs7_3_tlrrrr
private theorem cs7_3_tlrr : s7_3_tlrr.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tlrrl cs7_3_tlrrr
private theorem cs7_3_tlr : s7_3_tlr.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tlrl cs7_3_tlrr
private theorem cs7_3_tl : s7_3_tl.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tll cs7_3_tlr
private theorem cs7_3_trlllll : s7_3_trlllll.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trllllr : s7_3_trllllr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trllll : s7_3_trllll.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trlllll cs7_3_trllllr
private theorem cs7_3_trlllrl : s7_3_trlllrl.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trlllrr : s7_3_trlllrr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trlllr : s7_3_trlllr.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trlllrl cs7_3_trlllrr
private theorem cs7_3_trlll : s7_3_trlll.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trllll cs7_3_trlllr
private theorem cs7_3_trllrll : s7_3_trllrll.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trllrlr : s7_3_trllrlr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trllrl : s7_3_trllrl.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trllrll cs7_3_trllrlr
private theorem cs7_3_trllrr : s7_3_trllrr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trllr : s7_3_trllr.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trllrl cs7_3_trllrr
private theorem cs7_3_trll : s7_3_trll.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trlll cs7_3_trllr
private theorem cs7_3_trlrlll : s7_3_trlrlll.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trlrllr : s7_3_trlrllr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trlrll : s7_3_trlrll.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trlrlll cs7_3_trlrllr
private theorem cs7_3_trlrlrl : s7_3_trlrlrl.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trlrlrr : s7_3_trlrlrr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trlrlr : s7_3_trlrlr.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trlrlrl cs7_3_trlrlrr
private theorem cs7_3_trlrl : s7_3_trlrl.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trlrll cs7_3_trlrlr
private theorem cs7_3_trlrrll : s7_3_trlrrll.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trlrrlr : s7_3_trlrrlr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trlrrl : s7_3_trlrrl.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trlrrll cs7_3_trlrrlr
private theorem cs7_3_trlrrr : s7_3_trlrrr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trlrr : s7_3_trlrr.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trlrrl cs7_3_trlrrr
private theorem cs7_3_trlr : s7_3_trlr.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trlrl cs7_3_trlrr
private theorem cs7_3_trl : s7_3_trl.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trll cs7_3_trlr
private theorem cs7_3_trrllll : s7_3_trrllll.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trrlllr : s7_3_trrlllr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trrlll : s7_3_trrlll.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trrllll cs7_3_trrlllr
private theorem cs7_3_trrllrl : s7_3_trrllrl.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trrllrr : s7_3_trrllrr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trrllr : s7_3_trrllr.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trrllrl cs7_3_trrllrr
private theorem cs7_3_trrll : s7_3_trrll.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trrlll cs7_3_trrllr
private theorem cs7_3_trrlrll : s7_3_trrlrll.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trrlrlr : s7_3_trrlrlr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trrlrl : s7_3_trrlrl.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trrlrll cs7_3_trrlrlr
private theorem cs7_3_trrlrr : s7_3_trrlrr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trrlr : s7_3_trrlr.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trrlrl cs7_3_trrlrr
private theorem cs7_3_trrl : s7_3_trrl.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trrll cs7_3_trrlr
private theorem cs7_3_trrrlll : s7_3_trrrlll.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trrrllr : s7_3_trrrllr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trrrll : s7_3_trrrll.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trrrlll cs7_3_trrrllr
private theorem cs7_3_trrrlr : s7_3_trrrlr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trrrl : s7_3_trrrl.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trrrll cs7_3_trrrlr
private theorem cs7_3_trrrrll : s7_3_trrrrll.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trrrrlr : s7_3_trrrrlr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trrrrl : s7_3_trrrrl.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trrrrll cs7_3_trrrrlr
private theorem cs7_3_trrrrr : s7_3_trrrrr.all (step buckets 3 s7_2_t) = true := by decide +kernel
private theorem cs7_3_trrrr : s7_3_trrrr.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trrrrl cs7_3_trrrrr
private theorem cs7_3_trrr : s7_3_trrr.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trrrl cs7_3_trrrr
private theorem cs7_3_trr : s7_3_trr.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trrl cs7_3_trrr
private theorem cs7_3_tr : s7_3_tr.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_trl cs7_3_trr
private theorem cs7_3_t : s7_3_t.all (step buckets 3 s7_2_t) = true := nodeOK (by decide +kernel) cs7_3_tl cs7_3_tr
private theorem cs7_4_tlllll : s7_4_tlllll.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_tllllr : s7_4_tllllr.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_tllll : s7_4_tllll.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_tlllll cs7_4_tllllr
private theorem cs7_4_tlllrl : s7_4_tlllrl.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_tlllrr : s7_4_tlllrr.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_tlllr : s7_4_tlllr.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_tlllrl cs7_4_tlllrr
private theorem cs7_4_tlll : s7_4_tlll.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_tllll cs7_4_tlllr
private theorem cs7_4_tllrll : s7_4_tllrll.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_tllrlr : s7_4_tllrlr.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_tllrl : s7_4_tllrl.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_tllrll cs7_4_tllrlr
private theorem cs7_4_tllrrl : s7_4_tllrrl.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_tllrrr : s7_4_tllrrr.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_tllrr : s7_4_tllrr.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_tllrrl cs7_4_tllrrr
private theorem cs7_4_tllr : s7_4_tllr.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_tllrl cs7_4_tllrr
private theorem cs7_4_tll : s7_4_tll.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_tlll cs7_4_tllr
private theorem cs7_4_tlrlll : s7_4_tlrlll.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_tlrllr : s7_4_tlrllr.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_tlrll : s7_4_tlrll.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_tlrlll cs7_4_tlrllr
private theorem cs7_4_tlrlrl : s7_4_tlrlrl.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_tlrlrr : s7_4_tlrlrr.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_tlrlr : s7_4_tlrlr.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_tlrlrl cs7_4_tlrlrr
private theorem cs7_4_tlrl : s7_4_tlrl.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_tlrll cs7_4_tlrlr
private theorem cs7_4_tlrrll : s7_4_tlrrll.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_tlrrlr : s7_4_tlrrlr.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_tlrrl : s7_4_tlrrl.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_tlrrll cs7_4_tlrrlr
private theorem cs7_4_tlrrrl : s7_4_tlrrrl.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_tlrrrr : s7_4_tlrrrr.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_tlrrr : s7_4_tlrrr.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_tlrrrl cs7_4_tlrrrr
private theorem cs7_4_tlrr : s7_4_tlrr.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_tlrrl cs7_4_tlrrr
private theorem cs7_4_tlr : s7_4_tlr.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_tlrl cs7_4_tlrr
private theorem cs7_4_tl : s7_4_tl.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_tll cs7_4_tlr
private theorem cs7_4_trllll : s7_4_trllll.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_trlllr : s7_4_trlllr.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_trlll : s7_4_trlll.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_trllll cs7_4_trlllr
private theorem cs7_4_trllrl : s7_4_trllrl.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_trllrr : s7_4_trllrr.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_trllr : s7_4_trllr.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_trllrl cs7_4_trllrr
private theorem cs7_4_trll : s7_4_trll.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_trlll cs7_4_trllr
private theorem cs7_4_trlrll : s7_4_trlrll.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_trlrlr : s7_4_trlrlr.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_trlrl : s7_4_trlrl.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_trlrll cs7_4_trlrlr
private theorem cs7_4_trlrrl : s7_4_trlrrl.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_trlrrr : s7_4_trlrrr.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_trlrr : s7_4_trlrr.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_trlrrl cs7_4_trlrrr
private theorem cs7_4_trlr : s7_4_trlr.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_trlrl cs7_4_trlrr
private theorem cs7_4_trl : s7_4_trl.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_trll cs7_4_trlr
private theorem cs7_4_trrlll : s7_4_trrlll.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_trrllr : s7_4_trrllr.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_trrll : s7_4_trrll.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_trrlll cs7_4_trrllr
private theorem cs7_4_trrlrl : s7_4_trrlrl.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_trrlrr : s7_4_trrlrr.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_trrlr : s7_4_trrlr.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_trrlrl cs7_4_trrlrr
private theorem cs7_4_trrl : s7_4_trrl.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_trrll cs7_4_trrlr
private theorem cs7_4_trrrll : s7_4_trrrll.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_trrrlr : s7_4_trrrlr.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_trrrl : s7_4_trrrl.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_trrrll cs7_4_trrrlr
private theorem cs7_4_trrrrl : s7_4_trrrrl.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_trrrrr : s7_4_trrrrr.all (step buckets 4 s7_3_t) = true := by decide +kernel
private theorem cs7_4_trrrr : s7_4_trrrr.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_trrrrl cs7_4_trrrrr
private theorem cs7_4_trrr : s7_4_trrr.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_trrrl cs7_4_trrrr
private theorem cs7_4_trr : s7_4_trr.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_trrl cs7_4_trrr
private theorem cs7_4_tr : s7_4_tr.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_trl cs7_4_trr
private theorem cs7_4_t : s7_4_t.all (step buckets 4 s7_3_t) = true := nodeOK (by decide +kernel) cs7_4_tl cs7_4_tr
private theorem cs7_5_tllll : s7_5_tllll.all (step buckets 5 s7_4_t) = true := by decide +kernel
private theorem cs7_5_tlllr : s7_5_tlllr.all (step buckets 5 s7_4_t) = true := by decide +kernel
private theorem cs7_5_tlll : s7_5_tlll.all (step buckets 5 s7_4_t) = true := nodeOK (by decide +kernel) cs7_5_tllll cs7_5_tlllr
private theorem cs7_5_tllrl : s7_5_tllrl.all (step buckets 5 s7_4_t) = true := by decide +kernel
private theorem cs7_5_tllrr : s7_5_tllrr.all (step buckets 5 s7_4_t) = true := by decide +kernel
private theorem cs7_5_tllr : s7_5_tllr.all (step buckets 5 s7_4_t) = true := nodeOK (by decide +kernel) cs7_5_tllrl cs7_5_tllrr
private theorem cs7_5_tll : s7_5_tll.all (step buckets 5 s7_4_t) = true := nodeOK (by decide +kernel) cs7_5_tlll cs7_5_tllr
private theorem cs7_5_tlrll : s7_5_tlrll.all (step buckets 5 s7_4_t) = true := by decide +kernel
private theorem cs7_5_tlrlr : s7_5_tlrlr.all (step buckets 5 s7_4_t) = true := by decide +kernel
private theorem cs7_5_tlrl : s7_5_tlrl.all (step buckets 5 s7_4_t) = true := nodeOK (by decide +kernel) cs7_5_tlrll cs7_5_tlrlr
private theorem cs7_5_tlrrl : s7_5_tlrrl.all (step buckets 5 s7_4_t) = true := by decide +kernel
private theorem cs7_5_tlrrr : s7_5_tlrrr.all (step buckets 5 s7_4_t) = true := by decide +kernel
private theorem cs7_5_tlrr : s7_5_tlrr.all (step buckets 5 s7_4_t) = true := nodeOK (by decide +kernel) cs7_5_tlrrl cs7_5_tlrrr
private theorem cs7_5_tlr : s7_5_tlr.all (step buckets 5 s7_4_t) = true := nodeOK (by decide +kernel) cs7_5_tlrl cs7_5_tlrr
private theorem cs7_5_tl : s7_5_tl.all (step buckets 5 s7_4_t) = true := nodeOK (by decide +kernel) cs7_5_tll cs7_5_tlr
private theorem cs7_5_trlll : s7_5_trlll.all (step buckets 5 s7_4_t) = true := by decide +kernel
private theorem cs7_5_trllr : s7_5_trllr.all (step buckets 5 s7_4_t) = true := by decide +kernel
private theorem cs7_5_trll : s7_5_trll.all (step buckets 5 s7_4_t) = true := nodeOK (by decide +kernel) cs7_5_trlll cs7_5_trllr
private theorem cs7_5_trlrl : s7_5_trlrl.all (step buckets 5 s7_4_t) = true := by decide +kernel
private theorem cs7_5_trlrr : s7_5_trlrr.all (step buckets 5 s7_4_t) = true := by decide +kernel
private theorem cs7_5_trlr : s7_5_trlr.all (step buckets 5 s7_4_t) = true := nodeOK (by decide +kernel) cs7_5_trlrl cs7_5_trlrr
private theorem cs7_5_trl : s7_5_trl.all (step buckets 5 s7_4_t) = true := nodeOK (by decide +kernel) cs7_5_trll cs7_5_trlr
private theorem cs7_5_trrll : s7_5_trrll.all (step buckets 5 s7_4_t) = true := by decide +kernel
private theorem cs7_5_trrlr : s7_5_trrlr.all (step buckets 5 s7_4_t) = true := by decide +kernel
private theorem cs7_5_trrl : s7_5_trrl.all (step buckets 5 s7_4_t) = true := nodeOK (by decide +kernel) cs7_5_trrll cs7_5_trrlr
private theorem cs7_5_trrr : s7_5_trrr.all (step buckets 5 s7_4_t) = true := by decide +kernel
private theorem cs7_5_trr : s7_5_trr.all (step buckets 5 s7_4_t) = true := nodeOK (by decide +kernel) cs7_5_trrl cs7_5_trrr
private theorem cs7_5_tr : s7_5_tr.all (step buckets 5 s7_4_t) = true := nodeOK (by decide +kernel) cs7_5_trl cs7_5_trr
private theorem cs7_5_t : s7_5_t.all (step buckets 5 s7_4_t) = true := nodeOK (by decide +kernel) cs7_5_tl cs7_5_tr
private theorem cs7_6_tl : s7_6_tl.all (step buckets 6 s7_5_t) = true := by decide +kernel
private theorem cs7_6_tr : s7_6_tr.all (step buckets 6 s7_5_t) = true := by decide +kernel
private theorem cs7_6_t : s7_6_t.all (step buckets 6 s7_5_t) = true := nodeOK (by decide +kernel) cs7_6_tl cs7_6_tr
private theorem cs7_7_t : s7_7_t.all (step buckets 7 s7_6_t) = true := by decide +kernel
private theorem audit7 : audited buckets chain7 := ⟨cs7_7_t, cs7_6_t, cs7_5_t, cs7_4_t, cs7_3_t, cs7_2_t, cs7_1_t, trivial⟩

/-- At least one of these 47 offsets escapes any set of at most 6 primes. -/
theorem escapes_six (n : ℕ) (P : Finset ℕ) (hp : ∀ q ∈ P, Nat.Prime q) (hr : P.card ≤ 6) :
    ∃ i < 47, ∀ q ∈ P, ¬q ∣ n + A066818.first64Offsets.getD i 0 := by
  have hstart : allowed chain6 140737488355327 1 = true := by decide +kernel
  have hpoints : points 140737488355327 = range 47 := by decide +kernel
  obtain ⟨i,hi,he⟩ := search_sound (all_classes product_ok primes_ok checkGcd checkRows)
    chain6 (fun q hq => (hp q hq).not_dvd_one) hp hr (audit6) hstart (n := n)
  exact ⟨i, mem_range.mp (hpoints ▸ hi), he⟩

/-- At least one of these 64 offsets escapes any set of at most 7 primes. -/
theorem escapes_seven (n : ℕ) (P : Finset ℕ) (hp : ∀ q ∈ P, Nat.Prime q) (hr : P.card ≤ 7) :
    ∃ i < 64, ∀ q ∈ P, ¬q ∣ n + A066818.first64Offsets.getD i 0 := by
  have hstart : allowed chain7 18446744073709551615 1 = true := by decide +kernel
  have hpoints : points 18446744073709551615 = range 64 := by decide +kernel
  obtain ⟨i,hi,he⟩ := search_sound (all_classes product_ok primes_ok checkGcd checkRows)
    chain7 (fun q hq => (hp q hq).not_dvd_one) hp hr (audit7) hstart (n := n)
  exact ⟨i, mem_range.mp (hpoints ▸ hi), he⟩

end SophieCoveringMasks

#print axioms SophieCoveringMasks.escapes_six
#print axioms SophieCoveringMasks.escapes_seven
