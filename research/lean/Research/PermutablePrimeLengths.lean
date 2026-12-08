import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.Fermat
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# Length restrictions for permutable decimal primes

Slinko's *Absolute Primes*, Lemma 6 (https://arxiv.org/abs/1811.08613),
uses the powers of ten modulo a full-reptend prime to place the exceptional
digit in a composite permutation. The desk note by @semyonfox proposed
isolating the surviving lengths in this reduction.

The four orders at 17, 19, 23, 29 force a multiple of 11,088 after the
short cases. The explicit prime certificates below then force a common
divisor larger than ten to the 525th power. The residual question is to
find a composite permutation for the remaining pairs and lengths.
-/

namespace PrimePositions
private theorem ofDigits_cast {q : ℕ} (i j a b : ℕ) :
    (Nat.ofDigits (α := ℕ) 10 (List.replicate i a ++ b :: List.replicate j a) : ZMod q) =
    (Nat.ofDigits (α := ℕ) 10 (List.replicate (i+j+1) a) : ZMod q) +
      ((b : ZMod q) - a) * 10^i := by
  have eqLen : i+j+1 = i+(j+1) := by omega
  rw [eqLen,List.replicate_add,List.replicate_succ, Nat.ofDigits_append,
    Nat.ofDigits_append,Nat.ofDigits_cons,Nat.ofDigits_cons]
  simp only [List.length_replicate,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

private theorem as_perm (i j a b : ℕ) :
    (List.replicate i a ++ b :: List.replicate j a).Perm (b :: List.replicate (i+j) a) := by
  rw [List.replicate_add]
  exact List.perm_middle

private theorem nine_ofDigits {q : ℕ} (a k : ℕ) :
    (9 : ZMod q) * (Nat.ofDigits (α := ℕ) 10 (List.replicate k a) : ZMod q) =
      (a : ZMod q) * (10^k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    linear_combination 10 * ih

private theorem digit_lower (l : List ℕ) (hp : ∀ a ∈ l, 0 < a) :
    l.length ≤ Nat.ofDigits (α := ℕ) 10 l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hp a (by simp)
    have ht := ih (fun b hb => hp b (by simp [hb]))
    simp only [List.length_cons,Nat.ofDigits_cons]
    omega

/-- Slinko's primitive-root obstruction for all positions of an exceptional digit. -/
theorem order_dvd_length {q a b k : ℕ} [Fact q.Prime] (hq : 11 ≤ q) (hk : q-1 ≤ k+1)
    (ha : 0 < a) (hb : 0 < b) (hat : a < 10) (hbt : b < 10) (hne : a ≠ b)
    (hroot : IsPrimitiveRoot (10 : ZMod q) (q-1))
    (hperm : ∀ l : List ℕ, l.Perm (b :: List.replicate k a) → (Nat.ofDigits (α := ℕ) 10 l).Prime) :
    q - 1 ∣ k + 1 := by
  let _ : NeZero (q-1) := ⟨by omega⟩
  let R : ZMod q := Nat.ofDigits (α := ℕ) 10 (List.replicate (k+1) a)
  have hj : (b : ZMod q) - a ≠ 0 := by
    intro h
    have hc := congrArg ZMod.val (sub_eq_zero.mp h)
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (show a < q by omega),
      Nat.mod_eq_of_lt (show b < q by omega)] at hc
    exact hne hc.symm
  have hR : R = 0 := by
    by_contra hR
    let z := -R / ((b : ZMod q)-a)
    have hz : z ≠ 0 := div_ne_zero (neg_ne_zero.mpr hR) hj
    obtain ⟨i,hi,hpow⟩ := hroot.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz)
    have hi' : i ≤ k := by omega
    let j := k-i
    have hs : i+j = k := by dsimp [j]; omega
    let l := List.replicate i a ++ b :: List.replicate j a
    have hl := as_perm i j a b
    rw [hs] at hl
    have hp := hperm l hl
    have hx : (Nat.ofDigits (α := ℕ) 10 l : ZMod q) = 0 := by
      change (Nat.ofDigits (α := ℕ) 10 (List.replicate i a ++ b :: List.replicate j a) : ZMod q) = 0
      rw [ofDigits_cast,hs,hpow]
      change R + ((b : ZMod q) - a) * (-R / ((b : ZMod q) - a)) = 0
      field_simp; ring
    have hd : q ∣ Nat.ofDigits (α := ℕ) 10 l := (ZMod.natCast_eq_zero_iff _ _).mp hx
    have heq := (Nat.dvd_prime hp).mp hd
    have hlen : l.length = k+1 := by simp [l]; omega
    have hpos : ∀ x ∈ l, 0 < x := by
      intro x h
      have hh := hl.mem_iff.mp h
      simp only [List.mem_cons,List.mem_replicate] at hh
      rcases hh with rfl | ⟨_,rfl⟩ <;> assumption
    obtain ⟨c,t,he⟩ := List.exists_cons_of_ne_nil (l:=l) (by intro h; simp [h] at hlen)
    have hL := digit_lower t (by intro x hx; apply hpos x; simp [he,hx])
    have ht : t.length = k := by simpa [he] using hlen
    have hbig : q < Nat.ofDigits (α := ℕ) 10 l := by rw [he,Nat.ofDigits_cons]; omega
    omega
  have haq : (a : ZMod q) ≠ 0 := by
    intro h
    have e := congrArg ZMod.val h
    simp [Nat.mod_eq_of_lt (show a < q by omega)] at e
    omega
  exact hroot.dvd_of_pow_eq_one _ (by
    have h := nine_ofDigits (q:=q) a (k+1)
    change 9 * R = _ at h
    rw [hR,mul_zero,eq_comm,mul_eq_zero] at h
    exact sub_eq_zero.mp (h.resolve_left haq))

private def digit (i : Fin 4) : ℕ := ![1,3,7,9] i

private def arrangements (k a b j : ℕ) : List ℕ :=
  List.replicate j a ++ b :: List.replicate (k-j) a

private theorem perm_arrangements {j k : ℕ} (hj : j ≤ k) (a b : ℕ) :
    (arrangements k a b j).Perm (b :: List.replicate k a) := by
  unfold arrangements
  conv_rhs => rw [← Nat.add_sub_of_le hj, List.replicate_add]
  exact List.perm_middle

private def smallChoices : Array ℕ := #[
  0, 96, 419, 96, 418, 0, 1504, 96, 608, 96, 0, 96, 225, 96, 416, 0,
  0, 227, 226, 609, 225, 0, 226, 96, 737, 353, 0, 416, 228, 96, 226, 0,
  0, 609, 96, 546, 4194, 0, 996, 96, 96, 613, 0, 1381, 544, 96, 548, 0,
  0, 96, 224, 96, 229, 0, 224, 96, 419, 96, 0, 96, 226, 96, 224, 0,
  0, 229, 228, 225, 227, 0, 228, 96, 544, 420, 0, 547, 224, 96, 228, 0,
  0, 228, 96, 224, 226, 0, 227, 96, 96, 353, 0, 550, 229, 96, 227, 0,
  0, 96, 229, 96, 228, 0, 229, 96, 930, 96, 0, 96, 225, 96, 229, 0,
  0, 227, 226, 229, 225, 0, 226, 96, 421, 353, 0, 416, 228, 96, 226, 0,
  0, 551, 96, 547, 554, 0, 552, 96, 96, 616, 0, 544, 545, 96, 549, 0,
  0, 96, 224, 96, 229, 0, 224, 96, 419, 96, 0, 96, 226, 96, 224, 0,
  0, 229, 228, 225, 227, 0, 228, 96, 551, 420, 0, 554, 224, 96, 228, 0,
  0, 228, 96, 224, 226, 0, 227, 96, 96, 353, 0, 558, 229, 96, 227, 0,
  0, 96, 229, 96, 228, 0, 229, 96, 611, 96, 0, 96, 225, 96, 229, 0,
  0, 227, 226, 229, 225, 0, 226, 96, 421, 353, 0, 416, 228, 96, 226, 0,
  0, 555, 96, 551, 558, 0, 556, 96, 96, 546, 0, 548, 549, 96, 553, 0,
  0, 96, 224, 96, 229, 0, 224, 96, 419, 96, 0, 96, 226, 96, 224, 0,
  0, 229, 228, 225, 227, 0, 228, 96, 553, 420, 0, 556, 224, 96, 228, 0,
  0, 228, 96, 224, 226, 0, 227, 96, 96, 353, 0, 552, 229, 96, 227, 0,
  0, 96, 229, 96, 228, 0, 229, 96, 556, 96, 0, 96, 225, 96, 229, 0,
  0, 227, 226, 229, 225, 0, 226, 96, 421, 353, 0, 416, 228, 96, 226, 0,
  0, 554, 96, 550, 557, 0, 555, 96, 96, 545, 0, 547, 548, 96, 552, 0,
  0, 96, 224, 96, 229, 0, 224, 96, 419, 96, 0, 96, 226, 96, 224, 0,
  0, 229, 228, 225, 227, 0, 228, 96, 558, 420, 0, 545, 224, 96, 228, 0,
  0, 228, 96, 224, 226, 0, 227, 96, 96, 353, 0, 555, 229, 96, 227, 0]

private theorem no_short_placements (k a b : ℕ) (lo : 3 ≤ k) (hi : k < 27)
    (ha : a ∈ ([1,3,7,9] : List ℕ)) (hb : b ∈ ([1,3,7,9] : List ℕ)) (hn : a ≠ b) :
    ∃ j ≤ k, ¬(Nat.ofDigits (α := ℕ) 10 (arrangements k a b j)).Prime := by
  have digits : ∀ x ∈ ([1,3,7,9] : List ℕ), ∃ i : Fin 4, digit i = x := by decide
  obtain ⟨u,rfl⟩ := digits a ha
  obtain ⟨v,rfl⟩ := digits b hb
  have data : ∀ h : Fin 24, ∀ i j : Fin 4, i ≠ j →
      let k := h.val+3
      let w := smallChoices[h.val*16+i.val*4+j.val]!
      let m := Nat.ofDigits (α := ℕ) 10 (arrangements k (digit i) (digit j) (w%32))
      w%32 ≤ k ∧ 1 < w/32 ∧ w/32 < m ∧ m % (w/32) = 0 := by
    set_option maxRecDepth 32768 in decide
  let h : Fin 24 := ⟨k-3,by omega⟩
  have e : h.val+3 = k := by dsimp [h]; omega
  have cert := data h u v (fun h => hn (congrArg digit h))
  dsimp only at cert
  rw [e] at cert
  obtain ⟨hle,hgt,hlt,hmod⟩ := cert
  refine ⟨_,hle,fun hp => ?_⟩
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with hh|hh <;> omega

private def decimalPower (t : ℕ) : ℕ :=
  (10^128)^(t/128) * 10^(t%128)

private theorem decimalPower_eq (t : ℕ) : decimalPower t = 10^t := by
  unfold decimalPower
  rw [← pow_mul,← pow_add,Nat.div_add_mod]

private def certified (E : ℕ × List ℕ) : Prop :=
  E.1.Prime ∧ 11 ≤ E.1 ∧ E.1 ≤ 11089 ∧ E.2.prod = E.1-1 ∧
  ∀ r ∈ E.2, r.Prime ∧ decimalPower ((E.1-1)/r) % E.1 ≠ 1

private def primeCheck (n : ℕ) : Decidable n.Prime :=
  if limit : n < 106*106 then
    decidable_of_iff (2 ≤ n ∧ ∀ i : Fin 106, 2 ≤ i.val → i.val < n → ¬i.val ∣ n) (by
      constructor
      · rintro ⟨hn,h⟩
        apply Nat.prime_def_le_sqrt.mpr
        refine ⟨hn,fun m hm hs => ?_⟩
        have hl : n.sqrt < 106 := Nat.sqrt_lt.mpr limit
        exact h ⟨m,by omega⟩ hm (lt_of_le_of_lt hs (Nat.sqrt_lt_self hn))
      · intro hn
        refine ⟨hn.two_le,fun i hi hin hd => ?_⟩
        rcases (Nat.dvd_prime hn).mp hd with h|h <;> omega)
  else Nat.decidablePrime n

private instance (E : ℕ × List ℕ) : Decidable (certified E) := by
  letI (n : ℕ) : Decidable n.Prime := primeCheck n
  unfold certified
  infer_instance

private theorem mem_of_dvd_product {p : ℕ} (hp : p.Prime) (s : List ℕ)
    (primes : ∀ t ∈ s, t.Prime) (hd : p ∣ s.prod) : p ∈ s := by
  induction s with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons a s ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with ha | hs
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (primes a (by simp))).mp ha))
    · exact List.mem_cons.mpr (Or.inr (ih (fun b hb => primes b (by simp [hb])) hs))

private theorem root_of_certified {q : ℕ} {s : List ℕ} (h : certified (q,s)) :
    IsPrimitiveRoot (10 : ZMod q) (q-1) := by
  obtain ⟨qp,hq,_,hs,hc⟩ := h
  let _ : Fact q.Prime := ⟨qp⟩
  have hn : 0 < q - 1 := by omega
  have nz : (10 : ZMod q) ≠ 0 := by
    intro hh
    have hd : q ∣ 10 := (ZMod.natCast_eq_zero_iff 10 q).mp hh
    exact (by omega : ¬q ≤ 10) (Nat.le_of_dvd (by decide) hd)
  have e := orderOf_eq_of_pow_and_pow_div_prime hn (ZMod.pow_card_sub_one_eq_one nz) (by
    intro r hr hd hh
    have hi := mem_of_dvd_product hr s (fun t ht => (hc t ht).1) (hs ▸ hd)
    apply (hc r hi).2
    rw [decimalPower_eq]
    have hpow : ((10^((q-1)/r) : ℕ) : ZMod q) = 1 := by push_cast; exact hh
    have hv := congrArg ZMod.val hpow
    rw [ZMod.val_natCast,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (show 1 < q by omega)] at hv
    exact hv)
  exact e ▸ IsPrimitiveRoot.orderOf (10 : ZMod q)

private def primeCertificates : List (ℕ × List ℕ) := [
  (17,[2, 2, 2, 2]), (19,[2, 3, 3]), (23,[2, 11]), (29,[2, 2, 7]),
  (47,[2, 23]), (59,[2, 29]), (61,[2, 2, 3, 5]), (97,[2, 2, 2, 2, 2, 3]),
  (109,[2, 2, 3, 3, 3]), (131,[2, 5, 13]), (149,[2, 2, 37]), (167,[2, 83]),
  (179,[2, 89]), (193,[2, 2, 2, 2, 2, 2, 3]), (229,[2, 2, 3, 19]), (257,[2, 2, 2, 2, 2, 2, 2, 2]),
  (263,[2, 131]), (269,[2, 2, 67]), (367,[2, 3, 61]), (383,[2, 191]),
  (389,[2, 2, 97]), (487,[2, 3, 3, 3, 3, 3]), (491,[2, 5, 7, 7]), (503,[2, 251]),
  (509,[2, 2, 127]), (619,[2, 3, 103]), (647,[2, 17, 19]), (659,[2, 7, 47]),
  (701,[2, 2, 5, 5, 7]), (709,[2, 2, 3, 59]), (727,[2, 3, 11, 11]), (743,[2, 7, 53]),
  (821,[2, 2, 5, 41]), (823,[2, 3, 137]), (857,[2, 2, 2, 107]), (863,[2, 431]),
  (887,[2, 443]), (983,[2, 491]), (1019,[2, 509]), (1033,[2, 2, 2, 3, 43]),
  (1087,[2, 3, 181]), (1091,[2, 5, 109]), (1109,[2, 2, 277]), (1193,[2, 2, 2, 149]),
  (1229,[2, 2, 307]), (1303,[2, 3, 7, 31]), (1367,[2, 683]), (1433,[2, 2, 2, 179]),
  (1447,[2, 3, 241]), (1487,[2, 743]), (1543,[2, 3, 257]), (1571,[2, 5, 157]),
  (1579,[2, 3, 263]), (1583,[2, 7, 113]), (1607,[2, 11, 73]), (1619,[2, 809]),
  (1823,[2, 911]), (1847,[2, 13, 71]), (1913,[2, 2, 2, 239]), (1949,[2, 2, 487]),
  (2029,[2, 2, 3, 13, 13]), (2063,[2, 1031]), (2099,[2, 1049]), (2153,[2, 2, 2, 269]),
  (2207,[2, 1103]), (2251,[2, 3, 3, 5, 5, 5]), (2309,[2, 2, 577]), (2339,[2, 7, 167]),
  (2371,[2, 3, 5, 79]), (2383,[2, 3, 397]), (2389,[2, 2, 3, 199]), (2417,[2, 2, 2, 2, 151]),
  (2423,[2, 7, 173]), (2447,[2, 1223]), (2459,[2, 1229]), (2579,[2, 1289]),
  (2663,[2, 11, 11, 11]), (2767,[2, 3, 461]), (2777,[2, 2, 2, 347]), (2819,[2, 1409]),
  (2903,[2, 1451]), (2909,[2, 2, 727]), (3019,[2, 3, 503]), (3023,[2, 1511]),
  (3167,[2, 1583]), (3343,[2, 3, 557]), (3371,[2, 5, 337]), (3469,[2, 2, 3, 17, 17]),
  (3593,[2, 2, 2, 449]), (3607,[2, 3, 601]), (3623,[2, 1811]), (3779,[2, 1889]),
  (3833,[2, 2, 2, 479]), (3847,[2, 3, 641]), (3863,[2, 1931]), (3967,[2, 3, 661]),
  (3989,[2, 2, 997]), (4007,[2, 2003]), (4091,[2, 5, 409]), (4127,[2, 2063]),
  (4139,[2, 2069]), (4211,[2, 5, 421]), (4259,[2, 2129]), (4337,[2, 2, 2, 2, 271]),
  (4349,[2, 2, 1087]), (4567,[2, 3, 761]), (4703,[2, 2351]), (4783,[2, 3, 797]),
  (4793,[2, 2, 2, 599]), (4937,[2, 2, 2, 617]), (4943,[2, 7, 353]), (5059,[2, 3, 3, 281]),
  (5087,[2, 2543]), (5099,[2, 2549]), (5179,[2, 3, 863]), (5189,[2, 2, 1297]),
  (5273,[2, 2, 2, 659]), (5297,[2, 2, 2, 2, 331]), (5309,[2, 2, 1327]), (5417,[2, 2, 2, 677]),
  (5623,[2, 3, 937]), (5657,[2, 2, 2, 7, 101]), (5807,[2, 2903]), (5861,[2, 2, 5, 293]),
  (5869,[2, 2, 3, 3, 163]), (5903,[2, 13, 227]), (5927,[2, 2963]), (5939,[2, 2969]),
  (6047,[2, 3023]), (6131,[2, 5, 613]), (6221,[2, 2, 5, 311]), (6269,[2, 2, 1567]),
  (6367,[2, 3, 1061]), (6389,[2, 2, 1597]), (6659,[2, 3329]), (6673,[2, 2, 2, 2, 3, 139]),
  (6691,[2, 3, 5, 223]), (6703,[2, 3, 1117]), (6779,[2, 3389]), (6793,[2, 2, 2, 3, 283]),
  (6823,[2, 3, 3, 379]), (6829,[2, 2, 3, 569]), (6857,[2, 2, 2, 857]), (6899,[2, 3449]),
  (6949,[2, 2, 3, 3, 193]), (6983,[2, 3491]), (7109,[2, 2, 1777]), (7207,[2, 3, 1201]),
  (7219,[2, 3, 3, 401]), (7247,[2, 3623]), (7433,[2, 2, 2, 929]), (7457,[2, 2, 2, 2, 2, 233]),
  (7487,[2, 19, 197]), (7577,[2, 2, 2, 947]), (7607,[2, 3803]), (7691,[2, 5, 769]),
  (7699,[2, 3, 1283]), (7703,[2, 3851]), (7727,[2, 3863]), (7817,[2, 2, 2, 977]),
  (7823,[2, 3911]), (7927,[2, 3, 1321]), (7949,[2, 2, 1987]), (8069,[2, 2, 2017]),
  (8219,[2, 7, 587]), (8233,[2, 2, 2, 3, 7, 7, 7]), (8287,[2, 3, 1381]), (8291,[2, 5, 829]),
  (8377,[2, 2, 2, 3, 349]), (8423,[2, 4211]), (8543,[2, 4271]), (8699,[2, 4349]),
  (8753,[2, 2, 2, 2, 547]), (8783,[2, 4391]), (8819,[2, 4409]), (8863,[2, 3, 7, 211]),
  (8887,[2, 3, 1481]), (9059,[2, 7, 647]), (9137,[2, 2, 2, 2, 571]), (9341,[2, 2, 5, 467]),
  (9497,[2, 2, 2, 1187]), (9739,[2, 3, 3, 541]), (9743,[2, 4871]), (9749,[2, 2, 2437]),
  (9887,[2, 4943]), (10007,[2, 5003]), (10069,[2, 2, 3, 839]), (10091,[2, 5, 1009]),
  (10103,[2, 5051]), (10211,[2, 5, 1021]), (10343,[2, 5171]), (10457,[2, 2, 2, 1307]),
  (10463,[2, 5231]), (10589,[2, 2, 2647]), (10607,[2, 5303]), (10691,[2, 5, 1069]),
  (10709,[2, 2, 2677]), (10937,[2, 2, 2, 1367]), (10939,[2, 3, 1823]), (10979,[2, 11, 499]),
  (10993,[2, 2, 2, 2, 3, 229]), (11057,[2, 2, 2, 2, 691]), (11069,[2, 2, 2767])]

set_option maxHeartbeats 8000000 in
private theorem certificates : ∀ e ∈ primeCertificates, certified e := by
  set_option maxRecDepth 65536 in
  decide

private def lcmPred : List ℕ → ℕ
  | [] => 1
  | q :: rest => Nat.lcm (q-1) (lcmPred rest)

private theorem lcmPred_dvd {n : ℕ} (s : List ℕ) (h : ∀ q ∈ s, q-1 ∣ n) : lcmPred s ∣ n := by
  induction s with
  | nil => simp [lcmPred]
  | cons q rest ih =>
    exact Nat.lcm_dvd (h q (by simp)) (ih (fun p hp => h p (by simp [hp])))

/-- Least common multiple of the certified orders that enlarge the divisor. -/
def lengthDivisor : ℕ := lcmPred (primeCertificates.map Prod.fst)

/-- Exact least common multiple of the certified orders. -/
theorem lengthDivisor_value : lengthDivisor =
    7466146936280124647538911872210293917151280715912434153504996285050446361455671146648662448358307316033037063236095077333871902404735971469081659439039053460026366274115902474129998412425490617982595633803260361823264293467157301717657400569256918112732772277335120491175506657950810472885597260319740787482251340030638401096897740189109962766852588988666545733283209661477012735128034019018101553793638330870220612401494998141476733400243212857260653219873117168302628361092888097052527323510582027564704162585393216621792000 := by
  set_option maxRecDepth 65536 in decide

theorem lengthDivisor_ge : 10^525 < lengthDivisor := by
  rw [show (525 : ℕ) = 175+175+175 by decide,pow_add,pow_add]
  set_option maxRecDepth 65536 in decide

theorem lengthDivisor_dvd {n : ℕ} (hn : 28 ≤ n) (h : ∀ q : ℕ, q.Prime → 11 ≤ q →
    q-1 ≤ n → IsPrimitiveRoot (10 : ZMod q) (q-1) → q-1 ∣ n) : lengthDivisor ∣ n := by
  have small : ∀ q ∈ [17,19,23,29], q-1 ∣ n := by
    intro q hq
    have w : ∀ t ∈ ([17,19,23,29] : List ℕ), ∃ e ∈ ([(17,[2,2,2,2]),(19,[2,3,3]),(23,[2,11]),(29,[2,2,7])] : List (ℕ × List ℕ)), e.1 = t ∧ certified e := by decide
    obtain ⟨⟨_,s⟩,_,rfl,hc⟩ := w q hq
    have hbound := (by decide : ∀ t ∈ ([17,19,23,29] : List ℕ), t ≤ 29) _ hq
    exact h _ hc.1 hc.2.1 (by omega) (root_of_certified hc)
  have h11088 := lcmPred_dvd [17,19,23,29] small
  change 11088 ∣ n at h11088
  have hl := Nat.le_of_dvd (by omega : 0 < n) h11088
  apply lcmPred_dvd
  intro q hq
  obtain ⟨⟨_,s⟩,hm,rfl⟩ := List.mem_map.mp hq
  have hc := certificates _ hm
  exact h _ hc.1 hc.2.1 (by have := hc.2.2.1; dsimp at this ⊢; omega) (root_of_certified hc)


set_option maxRecDepth 8192 in
private theorem at_least_four_digits {p : ℕ} (hp : 991 < p)
    (hperm : ∀ l : List ℕ, l.Perm (Nat.digits 10 p) → (Nat.ofDigits (α := ℕ) 10 l).Prime) :
    4 ≤ (Nat.digits 10 p).length := by
  by_contra! hs
  have hb := Nat.lt_base_pow_length_digits (b := 10) (m := p) (by decide)
  have hh : (10:ℕ) ^ (Nat.digits 10 p).length ≤ 10^3 := Nat.pow_le_pow_right (by decide) (by omega)
  have h1000 : p < 1000 := by norm_num at hh; omega
  have hp' := hperm _ (List.Perm.refl _)
  rw [Nat.ofDigits_digits] at hp'
  have small : ∀ i : Fin 8, (992+i.val).Prime → 992+i.val = 997 := by decide
  let i : Fin 8 := ⟨p-992,by omega⟩
  have he : 992+i.val = p := by dsimp [i]; omega
  have eq := small i (he ▸ hp')
  have hp997 : p = 997 := by omega
  rw [hp997] at hperm
  exact (by decide : ¬(Nat.ofDigits (α := ℕ) 10 [9,9,7]).Prime)
    (hperm [9,9,7] (by decide))

private theorem repunit_mul (k a : ℕ) :
    Nat.ofDigits (α := ℕ) 10 (List.replicate k a) =
      a * Nat.ofDigits (α := ℕ) 10 (List.replicate k 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ,List.replicate_succ,Nat.ofDigits_cons,Nat.ofDigits_cons,ih]; ring

private theorem repunit_formula (k : ℕ) :
    Nat.ofDigits (α := ℕ) 10 (List.replicate k 1) = (10^k-1)/9 := by
  have h : 9 * Nat.ofDigits (α := ℕ) 10 (List.replicate k 1) + 1 = 10^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ,Nat.ofDigits_cons,pow_succ,← ih]; ring
  omega

/-- Any near-repdigit permutable prime beyond 991 is either a repunit or has a
digit count divisible by the certified common divisor and by the order of
every admissible primitive-root prime. -/
theorem near_repdigit_alternative {p : ℕ} (hp : 991 < p)
    (hperm : ∀ l : List ℕ, l.Perm (Nat.digits 10 p) → (Nat.ofDigits (α := ℕ) 10 l).Prime)
    (digits : ∀ x ∈ Nat.digits 10 p, x ∈ ([1,3,7,9] : List ℕ))
    (shape : ∃ a : ℕ, (Nat.digits 10 p).length ≤ (Nat.digits 10 p).count a + 1) :
    (∃ k : ℕ, p = (10^k-1)/9) ∨
    ∃ k a b : ℕ, a ∈ ([1,3,7,9] : List ℕ) ∧ b ∈ ([1,3,7,9] : List ℕ) ∧ a ≠ b ∧
      (Nat.digits 10 p).Perm (b :: List.replicate k a) ∧ lengthDivisor ∣ k+1 ∧
      ∀ q : ℕ, q.Prime → 11 ≤ q → q-1 ≤ k+1 → IsPrimitiveRoot (10 : ZMod q) (q-1) → q-1 ∣ k+1 := by
  let l := Nat.digits 10 p
  have hl : 4 ≤ l.length := at_least_four_digits hp hperm
  obtain ⟨a,ha⟩ := shape
  change l.length ≤ l.count a + 1 at ha
  have am : a ∈ l := List.count_pos_iff.mp (by omega)
  have ad := digits a am
  by_cases h : ∀ x ∈ l, a = x
  · left
    have eqcount := List.count_eq_length.mpr h
    have hrep := List.replicate_count_eq_of_count_eq_length eqcount
    have hval : p = a * Nat.ofDigits (α := ℕ) 10 (List.replicate (l.count a) 1) := by
      calc p = Nat.ofDigits (α := ℕ) 10 l := (Nat.ofDigits_digits ..).symm
           _ = _ := (congrArg (Nat.ofDigits (α := ℕ) 10) hrep).symm.trans (repunit_mul _ _)
    have pprime := hperm _ (List.Perm.refl _)
    rw [Nat.ofDigits_digits] at pprime
    have a1 : a = 1 := by
      rcases (Nat.dvd_prime pprime).mp ⟨_,hval⟩ with e|e
      · exact e
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at ad
        omega
    exact ⟨l.count a,by simpa [a1,repunit_formula] using hval⟩
  · right
    push Not at h
    obtain ⟨b,bl,ab⟩ := h
    let k := (l.erase b).length
    have ec : (l.erase b).count a = (l.erase b).length := by
      have c := List.count_le_length (a := a) (l := l.erase b)
      rw [List.count_erase_of_ne ab, List.length_erase_of_mem bl] at c ⊢
      omega
    have he := List.replicate_count_eq_of_count_eq_length ec
    rw [ec] at he
    have pm : l.Perm (b :: List.replicate k a) := by
      dsimp only [k]; rw [he]; exact List.perm_cons_erase bl
    have pk : ∀ v : List ℕ, v.Perm (b :: List.replicate k a) → (Nat.ofDigits (α := ℕ) 10 v).Prime :=
      fun v hv => hperm v (hv.trans pm.symm)
    have bdig := digits b bl
    have lo : 3 ≤ k := by have := pm.length_eq; simp only [List.length_cons,List.length_replicate] at this; omega
    have big : 28 ≤ k+1 := by
      by_contra! hsmall
      obtain ⟨j,hj,hn⟩ := no_short_placements k a b lo (by omega) ad bdig ab
      exact hn (pk _ (perm_arrangements hj a b))
    have abnd : ∀ t ∈ ([1,3,7,9] : List ℕ), 0 < t ∧ t < 10 := by decide
    have ord (q : ℕ) (qp : q.Prime) (hq : 11 ≤ q) (hlen : q-1 ≤ k+1)
        (hr : IsPrimitiveRoot (10 : ZMod q) (q-1)) : q-1 ∣ k+1 := by
      let _ : Fact q.Prime := ⟨qp⟩
      exact order_dvd_length hq hlen (abnd a ad).1 (abnd b bdig).1 (abnd a ad).2 (abnd b bdig).2 ab hr pk
    exact ⟨k,a,b,ad,bdig,ab,pm,lengthDivisor_dvd big ord,ord⟩

end PrimePositions
