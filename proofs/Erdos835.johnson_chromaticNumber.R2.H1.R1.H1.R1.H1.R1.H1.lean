import OMAReductions.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H1_R1

/-! A sharp SQS(10) packing bound. Classification/bitmask infrastructure is reused
from the local H1 proof; all new packing certificates are checked below. -/
open Finset

namespace OMA.H1Proof

private def isSQS10 (S : Finset (Finset (Fin 10))) : Prop :=
  (∀ B ∈ S, B.card = 4) ∧
  (∀ T : Finset (Fin 10), T.card = 3 → ∃! B ∈ S, T ⊆ B)

private def maskToFinset (m : Nat) : Finset (Fin 10) :=
  Finset.univ.filter (fun x : Fin 10 => (m >>> x.val) &&& 1 == 1)

private def maskCard (m : Nat) : Nat :=
  (List.finRange 10).countP (fun x : Fin 10 => (m >>> x.val) &&& 1 == 1)

private def maskSub (a b : Nat) : Bool :=
  (a &&& b) == a

private def stepValid (K : List Nat) (t : Nat) (x : Nat) : Bool :=
  maskCard t == 3 &&
  ((t >>> x) &&& 1 == 0) &&
  (x < 10) &&
  K.all (fun b => !maskSub t b) &&
  (List.range 10).all (fun y =>
    ((t >>> y) &&& 1 == 1) || y == x ||
    K.any (fun b => 3 ≤ maskCard ((t ||| (1 <<< y)) &&& b)))

private def checkChain (K : List Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (t, x) :: rest => stepValid K t x && checkChain ((t ||| (1 <<< x)) :: K) rest

private def runChain (K : List Nat) : List (Nat × Nat) → List Nat
  | [] => K
  | (t, x) :: rest => runChain ((t ||| (1 <<< x)) :: K) rest

private def seedLines5 : List Nat :=
  [519, 585,
   568, 658,
   785]

private def lineChain7 : List (Nat × Nat) :=
  [(545, 7), (532, 6), (522, 8), (546, 6), (524, 7), (548, 8), (704, 8)]

private def allLines12 : List Nat :=
  runChain seedLines5 lineChain7

private def chainExt0 : List (Nat × Nat) :=
  [(35, 8), (67, 7), (41, 2), (21, 7), (69, 8), (137, 8), (49, 6), (14, 6), (42, 7), (38, 4), (134, 8), (82, 8), (28, 8), (100, 7), (88, 7), (104, 8), (176, 8)]

private def chainExt1 : List (Nat × Nat) :=
  [(19, 6), (131, 8), (137, 4), (13, 8), (21, 5), (69, 7), (97, 8), (38, 7), (26, 2), (70, 8), (74, 7), (50, 8), (44, 6), (148, 8), (88, 8), (168, 8), (112, 7)]

private def chainExt2 : List (Nat × Nat) :=
  [(25, 2), (37, 6), (133, 8), (41, 8), (35, 4), (67, 8), (81, 7), (22, 8), (26, 6), (14, 5), (70, 7), (162, 8), (76, 8), (52, 7), (152, 8), (104, 7), (112, 8)]

private def S0Masks : Array Nat := #[519, 585, 785, 673, 778, 658, 610, 652, 596, 804, 568, 960, 27, 291, 195, 45, 149, 325, 393, 113, 78, 54, 390, 170, 338, 284, 228, 216, 360, 432]
private def S1Masks : Array Nat := #[519, 585, 785, 673, 778, 658, 610, 652, 596, 804, 568, 960, 43, 83, 387, 269, 53, 197, 153, 353, 30, 166, 326, 202, 306, 108, 404, 344, 424, 240]
private def S2Masks : Array Nat := #[519, 585, 785, 673, 778, 658, 610, 652, 596, 804, 568, 960, 139, 51, 323, 29, 101, 389, 297, 209, 46, 278, 198, 90, 418, 332, 180, 408, 232, 368]
private def S0Bits : Array Nat := #[18049583015788544, 562949953437696, 4398048608256, 68736253960, 34628173824, 1099511889952, 281474976711232, 0, 72057594037928064, 17180918272, 8590200832, 0, 68719608832, 0, 0, 1]

private def extBlock (ei bi : Nat) : Nat :=
  match ei with
  | 0 => S0Masks.getD bi 0
  | 1 => S1Masks.getD bi 0
  | _ => S2Masks.getD bi 0

private def inS0 (m : Nat) : Bool :=
  ((S0Bits.getD (m >>> 6) 0) >>> (m &&& 63)) &&& 1 == 1

private def allTree : Nat → Nat → (Nat → Bool) → Bool
  | 0, i, f => f i
  | d + 1, i, f => allTree d i f && allTree d (i + (1 <<< d)) f

private theorem allTree_true {d base : Nat} {f : Nat → Bool}
    (h : allTree d base f = true) :
    ∀ k, base ≤ k → k < base + (1 <<< d) → f k = true := by
  induction d generalizing base with
  | zero =>
    intro k hk1 hk2
    have hk : k = base := by omega
    subst hk; exact h
  | succ d ih =>
    simp only [allTree, Bool.and_eq_true] at h
    intro k hk1 hk2
    by_cases hlt : k < base + (1 <<< d)
    · exact ih h.1 k hk1 hlt
    · have hpow : (1 <<< (d + 1)) = (1 <<< d) + (1 <<< d) := by
        simp [Nat.shiftLeft_eq]; ring
      exact ih h.2 k (by omega) (by omega)

private theorem checkLineChain_ok : checkChain seedLines5 lineChain7 = true := by decide
private theorem checkExt0_ok : checkChain (27 :: allLines12) chainExt0 = true := by decide
private theorem checkExt1_ok : checkChain (43 :: allLines12) chainExt1 = true := by decide
private theorem checkExt2_ok : checkChain (139 :: allLines12) chainExt2 = true := by decide

private theorem ext0_matches :
    S0Masks.toList.all (fun m => (runChain (27 :: allLines12) chainExt0).contains m) = true := by decide
private theorem ext1_matches :
    S1Masks.toList.all (fun m => (runChain (43 :: allLines12) chainExt1).contains m) = true := by decide
private theorem ext2_matches :
    S2Masks.toList.all (fun m => (runChain (139 :: allLines12) chainExt2).contains m) = true := by decide

private theorem inS0_sound :
    allTree 10 0 (fun m => !inS0 m || S0Masks.toList.contains m) = true := by decide

private theorem extBlock_lt :
    allTree 2 0 (fun ei =>
      if ei ≥ 3 then true
      else allTree 5 0 (fun bi => if bi ≥ 30 then true else extBlock ei bi < 1024)) = true := by decide

private def pickNth : List Nat → Nat → Nat × List Nat
  | [], _ => (0, [])
  | a :: as, 0 => (a, as)
  | a :: as, n + 1 =>
    let (v, rest) := pickNth as n
    (v, a :: rest)

private def lehmer6 (idx : Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  let (a0, r0) := pickNth [3, 4, 5, 6, 7, 8] (idx / 120)
  let rem0 := idx % 120
  let (a1, r1) := pickNth r0 (rem0 / 24)
  let rem1 := rem0 % 24
  let (a2, r2) := pickNth r1 (rem1 / 6)
  let rem2 := rem1 % 6
  let (a3, r3) := pickNth r2 (rem2 / 2)
  let rem3 := rem2 % 2
  let (a4, r4) := pickNth r3 rem3
  let (a5, _) := pickNth r4 0
  (a0, a1, a2, a3, a4, a5)

private def permImg (pi m : Nat) : Nat :=
  let (p2, p4, p5, p6, p7, p8) := lehmer6 pi
  let b0 := if m &&& 1 != 0 then 1 else 0
  let b1 := if m &&& 2 != 0 then 2 else 0
  let b2 := if m &&& 4 != 0 then 1 <<< p2 else 0
  let b3 := if m &&& 8 != 0 then 4 else 0
  let b4 := if m &&& 16 != 0 then 1 <<< p4 else 0
  let b5 := if m &&& 32 != 0 then 1 <<< p5 else 0
  let b6 := if m &&& 64 != 0 then 1 <<< p6 else 0
  let b7 := if m &&& 128 != 0 then 1 <<< p7 else 0
  let b8 := if m &&& 256 != 0 then 1 <<< p8 else 0
  let b9 := if m &&& 512 != 0 then 512 else 0
  b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6 ||| b7 ||| b8 ||| b9

private def tau1Fun : Fin 10 → Fin 10
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 7 | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => 8 | ⟨6, _⟩ => 2 | ⟨7, _⟩ => 4 | ⟨8, _⟩ => 6 | ⟨9, _⟩ => 9

private def tau2Fun : Fin 10 → Fin 10
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 8 | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 5
  | ⟨5, _⟩ => 6 | ⟨6, _⟩ => 2 | ⟨7, _⟩ => 3 | ⟨8, _⟩ => 7 | ⟨9, _⟩ => 9

private def applyFunMask (f : Fin 10 → Fin 10) (m : Nat) : Nat :=
  (List.finRange 10).foldl (fun acc x => if (m >>> x.val) &&& 1 == 1 then acc ||| (1 <<< (f x).val) else acc) 0

private theorem tau1_inj : Function.Injective tau1Fun := by decide
private theorem tau2_inj : Function.Injective tau2Fun := by decide
private theorem tau1_maps_S1_to_S0 :
    S0Masks.toList.all (fun m => (S1Masks.toList.map (applyFunMask tau1Fun)).contains m) = true := by decide
private theorem tau2_maps_S2_to_S0 :
    S0Masks.toList.all (fun m => (S2Masks.toList.map (applyFunMask tau2Fun)).contains m) = true := by decide

private def posIn : List Nat → Nat → Nat
  | [], _ => 0
  | a :: as, x => if a == x then 0 else 1 + posIn as x

private def removeFirst : List Nat → Nat → List Nat
  | [], _ => []
  | a :: as, x => if a == x then as else a :: removeFirst as x

private def lehmerInv6 (a0 a1 a2 a3 a4 : Nat) : Nat :=
  let l0 := [3, 4, 5, 6, 7, 8]
  let d0 := posIn l0 a0; let l1 := removeFirst l0 a0
  let d1 := posIn l1 a1; let l2 := removeFirst l1 a1
  let d2 := posIn l2 a2; let l3 := removeFirst l2 a2
  let d3 := posIn l3 a3; let l4 := removeFirst l3 a3
  let d4 := posIn l4 a4
  d0 * 120 + d1 * 24 + d2 * 6 + d3 * 2 + d4

private theorem lehmer6_bounds :
    allTree 10 0 (fun pi =>
      if pi ≥ 720 then true
      else
        let (a0, a1, a2, a3, a4, a5) := lehmer6 pi
        a0 ≤ 8 && a1 ≤ 8 && a2 ≤ 8 && a3 ≤ 8 && a4 ≤ 8 && a5 ≤ 8) = true := by decide

-- =========================================================================
-- Section 1: Bitmask <-> Finset bridge lemmas
-- =========================================================================

private lemma mem_maskToFinset {m : Nat} {x : Fin 10} :
    x ∈ maskToFinset m ↔ (m >>> x.val) &&& 1 == 1 := by
  simp [maskToFinset]

private lemma maskCard_eq_card (m : Nat) : maskCard m = (maskToFinset m).card := by
  unfold maskCard maskToFinset
  rw [Finset.card_filter]
  have h : (Finset.univ : Finset (Fin 10)) = (List.finRange 10).toFinset := by decide
  rw [h, List.sum_toFinset _ (List.nodup_finRange 10), List.countP_eq_length_filter]
  clear h
  let p : Fin 10 → Bool := fun x => (m >>> x.val) &&& 1 == 1
  change (List.filter p (List.finRange 10)).length = (List.map (fun i => if p i = true then 1 else 0) (List.finRange 10)).sum
  induction (List.finRange 10) with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases hp : p a
    · simp [ih]
    · simp only [List.length_cons, ↓reduceIte, ih]; omega

private lemma maskToFinset_or_bit (t : Nat) (x : Fin 10) :
    maskToFinset (t ||| (1 <<< x.val)) = insert x (maskToFinset t) := by
  ext y
  simp only [mem_maskToFinset, Finset.mem_insert, beq_iff_eq]
  rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
  by_cases hy : y = x
  · subst hy
    have h1 : ((1 <<< y.val) >>> y.val) &&& 1 = 1 := by
      simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    rw [h1]
    have hmod : (t >>> y.val) &&& 1 ≤ 1 := by rw [Nat.and_one_is_mod]; omega
    interval_cases ((t >>> y.val) &&& 1) <;> simp
  · have hne : y.val ≠ x.val := fun h => hy (Fin.ext h)
    have hbit : ((1 <<< x.val) >>> y.val) &&& 1 = 0 := by
      have hx := x.isLt; have hy' := y.isLt
      revert hx hy' hne
      generalize x.val = xv; generalize y.val = yv
      intro hx hy' hne
      interval_cases xv <;> interval_cases yv <;> simp_all
    simp [hy, hbit]

private lemma maskToFinset_and (a b : Nat) :
    maskToFinset (a &&& b) = maskToFinset a ∩ maskToFinset b := by
  ext y
  simp only [mem_maskToFinset, Finset.mem_inter, beq_iff_eq]
  rw [Nat.shiftRight_and_distrib]
  have h : ((a >>> y.val) &&& (b >>> y.val)) &&& 1 = ((a >>> y.val) &&& 1) &&& ((b >>> y.val) &&& 1) := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and]
    cases k <;> simp [Bool.and_assoc, Bool.and_left_comm]
  rw [h]
  have ha : (a >>> y.val) &&& 1 ≤ 1 := by rw [Nat.and_one_is_mod]; omega
  have hb : (b >>> y.val) &&& 1 ≤ 1 := by rw [Nat.and_one_is_mod]; omega
  interval_cases ((a >>> y.val) &&& 1) <;> interval_cases ((b >>> y.val) &&& 1) <;> simp

private lemma maskSub_of_subset {a b : Nat} (ha : a < 1024) (hb : b < 1024)
    (hsub : maskToFinset a ⊆ maskToFinset b) : maskSub a b = true := by
  unfold maskSub
  rw [beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 10
  · have hmem := @hsub ⟨i, hi⟩
    simp only [mem_maskToFinset, beq_iff_eq] at hmem
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] at hmem
    by_cases ha1 : a / 2 ^ i % 2 = 1
    · have hb1 := hmem ha1
      simp [ha1, hb1]
    · simp [ha1]
  · have h10 : 10 ≤ i := by omega
    have h0 : a < 2 ^ i := lt_of_lt_of_le (show a < 2 ^ 10 from ha) (Nat.pow_le_pow_right (by omega) h10)
    simp [Nat.testBit_lt_two_pow h0]

private lemma maskToFinset_applyFunMask (f : Fin 10 → Fin 10) (m : Nat) :
    maskToFinset (applyFunMask f m) = (maskToFinset m).image f := by
  unfold applyFunMask
  let p : Fin 10 → Bool := fun x => (m >>> x.val) &&& 1 == 1
  have hfold : ∀ (l : List (Fin 10)) (acc : Nat),
      maskToFinset (l.foldl (fun a x => if p x then a ||| (1 <<< (f x).val) else a) acc) =
      maskToFinset acc ∪ (l.toFinset.filter (fun x => p x = true)).image f := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.toFinset_cons]
      cases hx : p x
      · rw [ih]
        ext y
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro (h | ⟨a, ⟨ha, hpa⟩, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨a, ⟨Or.inr ha, hpa⟩, rfl⟩
        · rintro (h | ⟨a, ⟨rfl | ha, hpa⟩, rfl⟩)
          · exact Or.inl h
          · simp [hx] at hpa
          · exact Or.inr ⟨a, ⟨ha, hpa⟩, rfl⟩
      · rw [ih]
        simp only [↓reduceIte]
        rw [maskToFinset_or_bit]
        ext y
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ((rfl | h) | ⟨a, ⟨ha, hpa⟩, rfl⟩)
          · exact Or.inr ⟨x, ⟨Or.inl rfl, hx⟩, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨a, ⟨Or.inr ha, hpa⟩, rfl⟩
        · rintro (h | ⟨a, ⟨rfl | ha, hpa⟩, rfl⟩)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨a, ⟨ha, hpa⟩, rfl⟩
  rw [hfold]
  have h0 : maskToFinset 0 = ∅ := by ext x; simp [mem_maskToFinset]
  have hu : (List.finRange 10).toFinset = Finset.univ := by decide
  rw [h0, hu, Finset.empty_union]
  rfl

private lemma permImg_lt_1024 (pi m : Nat) (hpi : pi < 720) : permImg pi m < 1024 := by
  have hok := allTree_true lehmer6_bounds pi (Nat.zero_le _) (by omega)
  simp only [show ¬ pi ≥ 720 by omega, ↓reduceIte] at hok
  unfold permImg
  rcases h : lehmer6 pi with ⟨p2, p4, p5, p6, p7, p8⟩
  rw [h] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have hpow : ∀ x ≤ 8, 1 <<< x < 1024 := fun x hx => by
    rw [Nat.shiftLeft_eq, one_mul]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hx) (by decide)
  repeat apply Nat.or_lt_two_pow (n := 10)
  all_goals (split_ifs <;> first | decide | (apply hpow; omega))

-- =========================================================================
-- Section 2: Unit Propagation Induction (`runChain_sound`)
-- =========================================================================

private lemma stepValid_sound {S : Finset (Finset (Fin 10))} (hS : isSQS10 S)
    {K : List Nat} (hK : ∀ b ∈ K, b < 1024 ∧ maskToFinset b ∈ S)
    {t x : Nat} (ht : t < 1024) (hv : stepValid K t x = true) :
    (t ||| (1 <<< x)) < 1024 ∧ maskToFinset (t ||| (1 <<< x)) ∈ S := by
  simp only [stepValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Bool.not_eq_true', Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨hcard, hx0⟩, hx10⟩, hnotcov⟩, hall⟩
  have hlt : t ||| (1 <<< x) < 1024 := by
    have hxpow : 1 <<< x < 1024 := by
      rw [Nat.shiftLeft_eq, one_mul]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : x ≤ 9)) (by decide)
    exact Nat.or_lt_two_pow (n := 10) ht hxpow
  refine ⟨hlt, ?_⟩
  let xf : Fin 10 := ⟨x, hx10⟩
  have hTcard : (maskToFinset t).card = 3 := by rw [← maskCard_eq_card, hcard]
  obtain ⟨B₀, ⟨hB₀S, hTB₀⟩, hB₀uniq⟩ := hS.2 (maskToFinset t) hTcard
  have hB₀card : B₀.card = 4 := hS.1 B₀ hB₀S
  have hsdiff : (B₀ \ maskToFinset t).card = 1 := by
    rw [Finset.card_sdiff_of_subset hTB₀, hB₀card, hTcard]
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hsdiff
  have hymem : y ∈ B₀ \ maskToFinset t := by rw [hy]; exact Finset.mem_singleton_self y
  have hynot : y ∉ maskToFinset t := (Finset.mem_sdiff.mp hymem).2
  have hB₀eq : insert y (maskToFinset t) = B₀ := by
    rw [Finset.insert_eq, ← hy, Finset.sdiff_union_of_subset hTB₀]
  have hyx : y = xf := by
    by_contra hne
    have hne' : y.val ≠ x := fun h => hne (Fin.ext h)
    have hspec := hall y.val (List.mem_range.mpr y.isLt)
    have hy0 : ¬ ((t >>> y.val) &&& 1 = 1) := by
      intro h1; exact hynot (mem_maskToFinset.mpr (by simp [h1]))
    rcases hspec with (h1 | h2) | ⟨b, hbK, h3⟩
    · exact hy0 h1
    · exact hne' h2
    · have ⟨hblt, hbS⟩ := hK b hbK
      rw [maskCard_eq_card, maskToFinset_and, maskToFinset_or_bit (x := y), hB₀eq] at h3
      obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq h3
      have hUB₀ : U ⊆ B₀ := hUsub.trans Finset.inter_subset_left
      have hUb : U ⊆ maskToFinset b := hUsub.trans Finset.inter_subset_right
      obtain ⟨_, _, hUuniq⟩ := hS.2 U hUcard
      have heq : B₀ = maskToFinset b :=
        (hUuniq B₀ ⟨hB₀S, hUB₀⟩).trans (hUuniq (maskToFinset b) ⟨hbS, hUb⟩).symm
      have hsub : maskToFinset t ⊆ maskToFinset b := heq ▸ hTB₀
      have hms := maskSub_of_subset ht hblt hsub
      have hnot := hnotcov b hbK
      rw [hms] at hnot
      exact Bool.false_ne_true hnot.symm
  rw [maskToFinset_or_bit (x := xf), ← hyx, hB₀eq]
  exact hB₀S

private lemma runChain_sound {S : Finset (Finset (Fin 10))} (hS : isSQS10 S) :
    ∀ (steps : List (Nat × Nat)) (K : List Nat),
      (∀ b ∈ K, b < 1024 ∧ maskToFinset b ∈ S) →
      (∀ p ∈ steps, p.1 < 1024) →
      checkChain K steps = true →
      ∀ b ∈ runChain K steps, b < 1024 ∧ maskToFinset b ∈ S
  | [], K, hK, _, _ => hK
  | (t, x) :: rest, K, hK, hst, hchk => by
    simp only [checkChain, Bool.and_eq_true] at hchk
    have hnew := stepValid_sound hS hK (hst (t, x) (by simp)) hchk.1
    apply runChain_sound hS rest ((t ||| (1 <<< x)) :: K)
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb'
      · exact hnew
      · exact hK b hb'
    · intro p hp; exact hst p (by simp [hp])
    · exact hchk.2

-- =========================================================================
-- Section 3: Pasch-freeness of STS(9) & Witt Uniqueness of S(3, 4, 10)
-- =========================================================================

private lemma isSQS10_perm {S : Finset (Finset (Fin 10))} (hS : isSQS10 S)
    (σ : Equiv.Perm (Fin 10)) :
    isSQS10 (S.image (fun B => B.image σ)) := by
  refine ⟨?_, ?_⟩
  · intro B hB
    rcases Finset.mem_image.mp hB with ⟨B₀, hB₀, rfl⟩
    rw [Finset.card_image_of_injective _ σ.injective]
    exact hS.1 B₀ hB₀
  · intro T hT
    have hT' : (T.image σ.symm).card = 3 := by
      rw [Finset.card_image_of_injective _ σ.symm.injective, hT]
    obtain ⟨B₀, ⟨hB₀S, hTB₀⟩, huniq⟩ := hS.2 (T.image σ.symm) hT'
    refine ⟨B₀.image σ, ⟨Finset.mem_image_of_mem _ hB₀S, ?_⟩, ?_⟩
    · intro x hx
      have hx' : σ.symm x ∈ B₀ := hTB₀ (Finset.mem_image_of_mem _ hx)
      simpa using Finset.mem_image_of_mem σ hx'
    · rintro B ⟨hBS, hTB⟩
      rcases Finset.mem_image.mp hBS with ⟨B₁, hB₁S, rfl⟩
      have hsub : T.image σ.symm ⊆ B₁ := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        have hxb : x ∈ B₁.image σ := hTB hx
        rcases Finset.mem_image.mp hxb with ⟨z, hz, hzx⟩
        have : z = σ.symm x := by rw [← hzx, Equiv.symm_apply_apply]
        rwa [← this]
      rw [huniq B₁ ⟨hB₁S, hsub⟩]

private lemma ext_exists {S : Finset (Finset (Fin 10))} (hS : isSQS10 S)
    {a b c : Fin 10} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d : Fin 10, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ ({a, b, c, d} : Finset (Fin 10)) ∈ S := by
  have hcard : ({a, b, c} : Finset (Fin 10)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  obtain ⟨B, ⟨hBS, hsub⟩, _⟩ := hS.2 {a, b, c} hcard
  have hsdiff : (B \ {a, b, c}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hS.1 B hBS, hcard]
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hsdiff
  have hdmem : d ∈ B \ {a, b, c} := by rw [hd]; exact Finset.mem_singleton_self d
  have hdnot : d ∉ ({a, b, c} : Finset (Fin 10)) := (Finset.mem_sdiff.mp hdmem).2
  have hBeq : insert d {a, b, c} = B := by
    rw [Finset.insert_eq, ← hd, Finset.sdiff_union_of_subset hsub]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hdnot
  refine ⟨d, hdnot.1, hdnot.2.1, hdnot.2.2, ?_⟩
  have hset : ({a, b, c, d} : Finset (Fin 10)) = insert d {a, b, c} := by
    ext z; simp [or_comm, or_left_comm]
  rw [hset, hBeq]
  exact hBS

private lemma ext_unique {S : Finset (Finset (Fin 10))} (hS : isSQS10 S)
    {a b c d e : Fin 10} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : ({a, b, c, d} : Finset (Fin 10)) ∈ S) (h2 : ({a, b, c, e} : Finset (Fin 10)) ∈ S)
    (hd : d ≠ a ∧ d ≠ b ∧ d ≠ c) : d = e := by
  have hcard : ({a, b, c} : Finset (Fin 10)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  obtain ⟨_, _, huniq⟩ := hS.2 {a, b, c} hcard
  have hs1 : ({a, b, c} : Finset (Fin 10)) ⊆ {a, b, c, d} := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
  have hs2 : ({a, b, c} : Finset (Fin 10)) ⊆ {a, b, c, e} := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
  have heq : ({a, b, c, d} : Finset (Fin 10)) = {a, b, c, e} :=
    (huniq _ ⟨h1, hs1⟩).trans (huniq _ ⟨h2, hs2⟩).symm
  have hdmem : d ∈ ({a, b, c, e} : Finset (Fin 10)) := heq ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdmem
  rcases hdmem with rfl | rfl | rfl | rfl
  · exact (hd.1 rfl).elim
  · exact (hd.2.1 rfl).elim
  · exact (hd.2.2 rfl).elim
  · rfl

private lemma ext_unique_mem {S : Finset (Finset (Fin 10))} (hS : isSQS10 S)
    {B1 B2 : Finset (Fin 10)} (h1 : B1 ∈ S) (h2 : B2 ∈ S)
    {a b c : Fin 10} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha1 : a ∈ B1) (hb1 : b ∈ B1) (hc1 : c ∈ B1)
    (ha2 : a ∈ B2) (hb2 : b ∈ B2) (hc2 : c ∈ B2) : B1 = B2 := by
  have hcard : ({a, b, c} : Finset (Fin 10)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  obtain ⟨_, _, huniq⟩ := hS.2 {a, b, c} hcard
  have hs1 : ({a, b, c} : Finset (Fin 10)) ⊆ B1 := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hs2 : ({a, b, c} : Finset (Fin 10)) ⊆ B2 := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  exact (huniq B1 ⟨h1, hs1⟩).trans (huniq B2 ⟨h2, hs2⟩).symm

/-- No Pasch configuration (4 lines on 6 points) can occur in the derived `STS(9)` at `p9`. -/
private lemma no_pasch_at {S : Finset (Finset (Fin 10))} (hS : isSQS10 S)
    {p9 p0 p1 p2 p3 p4 p6 : Fin 10}
    (hdist : [p9, p0, p1, p2, p3, p4, p6].Nodup)
    (hL1 : ({p9, p0, p1, p2} : Finset (Fin 10)) ∈ S)
    (hL2 : ({p9, p0, p3, p6} : Finset (Fin 10)) ∈ S)
    (hL3 : ({p9, p2, p6, p4} : Finset (Fin 10)) ∈ S)
    (hL4 : ({p9, p1, p3, p4} : Finset (Fin 10)) ∈ S) : False := by
  classical
  let P : Finset (Fin 10) := {p0, p1, p2, p3, p4, p6}
  let Q : Finset (Fin 10) := (Finset.univ.erase p9) \ P
  have hnd : ∀ i j : Fin 7, i ≠ j → [p9, p0, p1, p2, p3, p4, p6][i] ≠ [p9, p0, p1, p2, p3, p4, p6][j] := by
    intro i j hij; exact (List.nodup_iff_injective_get.mp hdist).ne hij
  have hp9P : p9 ∉ P := by
    simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hnd 0 1 (by decide), hnd 0 2 (by decide), hnd 0 3 (by decide),
           hnd 0 4 (by decide), hnd 0 5 (by decide), hnd 0 6 (by decide)⟩
  have hPcard : P.card = 6 := by
    have hnd6 : [p0, p1, p2, p3, p4, p6].Nodup := (List.nodup_cons.mp hdist).2
    have hPeq : P = [p0, p1, p2, p3, p4, p6].toFinset := by
      ext z; simp [P]
    rw [hPeq, List.toFinset_card_of_nodup hnd6]; rfl
  have hQcard : Q.card = 3 := by
    have hPsub : P ⊆ Finset.univ.erase p9 := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hp9P (h ▸ hx), Finset.mem_univ _⟩
    rw [Finset.card_sdiff_of_subset hPsub, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, hPcard]
  let L := S.filter (fun B => p9 ∈ B)
  have hpair_in_L : ∀ q ∈ Q, ∀ x ∈ P, ∃ B ∈ L, q ∈ B ∧ x ∈ B := by
    intro q hq x hx
    have hqp9 : q ≠ p9 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1).1
    have hxp9 : x ≠ p9 := fun h => hp9P (h ▸ hx)
    have hqx : q ≠ x := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hx)
    obtain ⟨d, _, _, _, hB⟩ := ext_exists hS hqp9.symm hxp9.symm hqx
    exact ⟨{p9, q, x, d}, Finset.mem_filter.mpr ⟨hB, by simp⟩, by simp, by simp⟩
  have h18 : 18 ≤ ∑ B ∈ L, (B ∩ Q).card * (B ∩ P).card := by
    have hcardQP : (Q ×ˢ P).card = 18 := by rw [Finset.card_product, hQcard, hPcard]
    rw [← hcardQP]
    have hsub : Q ×ˢ P ⊆ L.biUnion (fun B => (B ∩ Q) ×ˢ (B ∩ P)) := by
      intro ⟨q, x⟩ hqx
      rcases Finset.mem_product.mp hqx with ⟨hq, hx⟩
      obtain ⟨B, hBL, hqB, hxB⟩ := hpair_in_L q hq x hx
      exact Finset.mem_biUnion.mpr ⟨B, hBL, Finset.mem_product.mpr
        ⟨Finset.mem_inter.mpr ⟨hqB, hq⟩, Finset.mem_inter.mpr ⟨hxB, hx⟩⟩⟩
    calc (Q ×ˢ P).card
        ≤ (L.biUnion (fun B => (B ∩ Q) ×ˢ (B ∩ P))).card := Finset.card_le_card hsub
      _ ≤ ∑ B ∈ L, ((B ∩ Q) ×ˢ (B ∩ P)).card := Finset.card_biUnion_le
      _ = ∑ B ∈ L, (B ∩ Q).card * (B ∩ P).card := by
          refine Finset.sum_congr rfl fun B _ => Finset.card_product _ _
  let L21 := L.filter (fun B => (B ∩ P).card = 2 ∧ (B ∩ Q).card = 1)
  let L12 := L.filter (fun B => (B ∩ P).card = 1 ∧ (B ∩ Q).card = 2)
  have hsum_le : ∑ B ∈ L, (B ∩ Q).card * (B ∩ P).card ≤ 2 * L21.card + 2 * L12.card := by
    have hB_bound : ∀ B ∈ L, (B ∩ Q).card * (B ∩ P).card ≤
        (if B ∈ L21 then 2 else 0) + (if B ∈ L12 then 2 else 0) := by
      intro B hBL
      have hBS : B ∈ S := (Finset.mem_filter.mp hBL).1
      have hp9B : p9 ∈ B := (Finset.mem_filter.mp hBL).2
      have hB4 : B.card = 4 := hS.1 B hBS
      have hdisjPQ : Disjoint P Q := Finset.disjoint_sdiff
      have hPQsum : (B ∩ P).card + (B ∩ Q).card = 3 := by
        have hu : (B ∩ P) ∪ (B ∩ Q) = B.erase p9 := by
          ext z
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_erase, Q, Finset.mem_sdiff, Finset.mem_univ, true_and]
          by_cases hz : z = p9
          · subst hz; simp [hp9P]
          · by_cases hzP : z ∈ P <;> simp [hz, hzP]
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right
              (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisjPQ)), hu,
            Finset.card_erase_of_mem hp9B, hB4]
      have hBP : (B ∩ P).card ≤ 3 := by omega
      interval_cases h1 : (B ∩ P).card
      · simp
      · have h2 : (B ∩ Q).card = 2 := by omega
        have hm : B ∈ L12 := Finset.mem_filter.mpr ⟨hBL, h1, h2⟩
        simp [hm, h2]
      · have h2 : (B ∩ Q).card = 1 := by omega
        have hm : B ∈ L21 := Finset.mem_filter.mpr ⟨hBL, h1, h2⟩
        simp [hm, h2]
      · have h2 : (B ∩ Q).card = 0 := by omega
        simp [h2]
    calc ∑ B ∈ L, (B ∩ Q).card * (B ∩ P).card
        ≤ ∑ B ∈ L, ((if B ∈ L21 then 2 else 0) + (if B ∈ L12 then 2 else 0)) :=
          Finset.sum_le_sum hB_bound
      _ = (∑ B ∈ L, if B ∈ L21 then 2 else 0) + (∑ B ∈ L, if B ∈ L12 then 2 else 0) :=
          Finset.sum_add_distrib
      _ = 2 * L21.card + 2 * L12.card := by
          have h1 : (∑ B ∈ L, if B ∈ L21 then 2 else 0) = 2 * L21.card := by
            rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
                Finset.sum_const, smul_eq_mul, mul_comm]
          have h2 : (∑ B ∈ L, if B ∈ L12 then 2 else 0) = 2 * L12.card := by
            rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
                Finset.sum_const, smul_eq_mul, mul_comm]
          rw [h1, h2]
  have hL12_le : L12.card ≤ 3 := by
    have hinj : Set.InjOn (fun B => B ∩ Q) (L12 : Set (Finset (Fin 10))) := by
      intro B1 h1 B2 h2 heq
      have h1L : B1 ∈ L := (Finset.mem_filter.mp h1).1
      have h2L : B2 ∈ L := (Finset.mem_filter.mp h2).1
      have h1Q : (B1 ∩ Q).card = 2 := (Finset.mem_filter.mp h1).2.2
      have hp9nQ : p9 ∉ B1 ∩ Q := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).1).1 rfl
      have hTcard : (insert p9 (B1 ∩ Q)).card = 3 := by
        rw [Finset.card_insert_of_notMem hp9nQ, h1Q]
      obtain ⟨_, _, huniq⟩ := hS.2 (insert p9 (B1 ∩ Q)) hTcard
      have hs1 : insert p9 (B1 ∩ Q) ⊆ B1 :=
        Finset.insert_subset (Finset.mem_filter.mp h1L).2 Finset.inter_subset_left
      have hs2 : insert p9 (B1 ∩ Q) ⊆ B2 := by
        dsimp only at heq; rw [heq]; exact Finset.insert_subset (Finset.mem_filter.mp h2L).2 Finset.inter_subset_left
      exact (huniq B1 ⟨(Finset.mem_filter.mp h1L).1, hs1⟩).trans
            (huniq B2 ⟨(Finset.mem_filter.mp h2L).1, hs2⟩).symm
    have hmaps : Set.MapsTo (fun B => B ∩ Q) (L12 : Set (Finset (Fin 10))) (Q.powersetCard 2 : Set (Finset (Fin 10))) := by
      intro B hB
      exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, (Finset.mem_filter.mp hB).2.2⟩
    calc L12.card
        ≤ (Q.powersetCard 2).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = 3 := by rw [Finset.card_powersetCard, hQcard]; decide
  have hL21_le : L21.card ≤ 3 := by
    let U : Finset (Finset (Fin 10)) := {{p0, p4}, {p1, p6}, {p2, p3}}
    have hinj : Set.InjOn (fun B => B ∩ P) (L21 : Set (Finset (Fin 10))) := by
      intro B1 h1 B2 h2 heq
      have h1L : B1 ∈ L := (Finset.mem_filter.mp h1).1
      have h2L : B2 ∈ L := (Finset.mem_filter.mp h2).1
      have h1P : (B1 ∩ P).card = 2 := (Finset.mem_filter.mp h1).2.1
      have hp9nP : p9 ∉ B1 ∩ P := fun h => hp9P (Finset.mem_inter.mp h).2
      have hTcard : (insert p9 (B1 ∩ P)).card = 3 := by
        rw [Finset.card_insert_of_notMem hp9nP, h1P]
      obtain ⟨_, _, huniq⟩ := hS.2 (insert p9 (B1 ∩ P)) hTcard
      have hs1 : insert p9 (B1 ∩ P) ⊆ B1 :=
        Finset.insert_subset (Finset.mem_filter.mp h1L).2 Finset.inter_subset_left
      have hs2 : insert p9 (B1 ∩ P) ⊆ B2 := by
        dsimp only at heq; rw [heq]; exact Finset.insert_subset (Finset.mem_filter.mp h2L).2 Finset.inter_subset_left
      exact (huniq B1 ⟨(Finset.mem_filter.mp h1L).1, hs1⟩).trans
            (huniq B2 ⟨(Finset.mem_filter.mp h2L).1, hs2⟩).symm
    have hmaps : Set.MapsTo (fun B => B ∩ P) (L21 : Set (Finset (Fin 10))) (U : Set (Finset (Fin 10))) := by
      intro B hB
      have hBL : B ∈ L := (Finset.mem_filter.mp hB).1
      have hBS : B ∈ S := (Finset.mem_filter.mp hBL).1
      have hp9B : p9 ∈ B := (Finset.mem_filter.mp hBL).2
      have hBP2 : (B ∩ P).card = 2 := (Finset.mem_filter.mp hB).2.1
      have hno2 : ∀ (M : Finset (Fin 10)), M ∈ S → p9 ∈ M → M ⊆ insert p9 P →
          ∀ x y, x ∈ B ∩ P → y ∈ B ∩ P → x ≠ y → ¬ (x ∈ M ∧ y ∈ M) := by
        intro M hMS hp9M hMP x y hx hy hxy ⟨hxM, hyM⟩
        have hxp9 : x ≠ p9 := fun h => hp9P (h ▸ (Finset.mem_inter.mp hx).2)
        have hyp9 : y ≠ p9 := fun h => hp9P (h ▸ (Finset.mem_inter.mp hy).2)
        have hBM : B = M := ext_unique_mem hS hBS hMS hxp9.symm hyp9.symm hxy
          hp9B (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hp9M hxM hyM
        have hBP3 : (B ∩ P).card = 3 := by
          have : B ∩ P = B.erase p9 := by
            ext z; simp only [Finset.mem_inter, Finset.mem_erase]
            constructor
            · rintro ⟨hzB, hzP⟩; exact ⟨fun h => hp9P (h ▸ hzP), hzB⟩
            · rintro ⟨hz9, hzB⟩
              have hzM : z ∈ insert p9 P := hMP (hBM ▸ hzB)
              simp only [Finset.mem_insert] at hzM
              exact ⟨hzB, hzM.resolve_left hz9⟩
          rw [this, Finset.card_erase_of_mem hp9B, hS.1 B hBS]
        omega
      obtain ⟨x, y, hxy, hBPeq⟩ := Finset.card_eq_two.mp hBP2
      have hxBP : x ∈ B ∩ P := by rw [hBPeq]; simp
      have hyBP : y ∈ B ∩ P := by rw [hBPeq]; simp
      have hxP : x ∈ P := (Finset.mem_inter.mp hxBP).2
      have hyP : y ∈ P := (Finset.mem_inter.mp hyBP).2
      have hsub1 : ({p9, p0, p1, p2} : Finset (Fin 10)) ⊆ insert p9 P := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> simp [P]
      have hsub2 : ({p9, p0, p3, p6} : Finset (Fin 10)) ⊆ insert p9 P := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> simp [P]
      have hsub3 : ({p9, p2, p6, p4} : Finset (Fin 10)) ⊆ insert p9 P := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> simp [P]
      have hsub4 : ({p9, p1, p3, p4} : Finset (Fin 10)) ⊆ insert p9 P := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> simp [P]
      have h1 := hno2 {p9, p0, p1, p2} hL1 (by simp) hsub1 x y hxBP hyBP hxy
      have h2 := hno2 {p9, p0, p3, p6} hL2 (by simp) hsub2 x y hxBP hyBP hxy
      have h3 := hno2 {p9, p2, p6, p4} hL3 (by simp) hsub3 x y hxBP hyBP hxy
      have h4 := hno2 {p9, p1, p3, p4} hL4 (by simp) hsub4 x y hxBP hyBP hxy
      change B ∩ P ∈ U
      rw [hBPeq]
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hxP hyP
      simp only [U, Finset.mem_insert, Finset.mem_singleton]
      rcases hxP with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hyP with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact (hxy rfl).elim
        | (exfalso; apply h1; constructor <;> (simp; done))
        | (exfalso; apply h2; constructor <;> (simp; done))
        | (exfalso; apply h3; constructor <;> (simp; done))
        | (exfalso; apply h4; constructor <;> (simp; done))
        | (left; ext z; simp [or_comm]; done)
        | (right; left; ext z; simp [or_comm]; done)
        | (right; right; ext z; simp [or_comm]; done)
    have hUcard : U.card ≤ 3 := by
      refine le_trans (Finset.card_insert_le _ _) ?_
      refine le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) ?_
      simp
    calc L21.card
        ≤ U.card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ ≤ 3 := hUcard
  omega

private lemma sqs10_from_lines12 {S' : Finset (Finset (Fin 10))} (hS' : isSQS10 S')
    (hlines12 : ∀ b ∈ allLines12, b < 1024 ∧ maskToFinset b ∈ S') :
    ∃ ei < 3, ∀ bi < 30, maskToFinset (extBlock ei bi) ∈ S' := by
  obtain ⟨q, hq0, hq1, hq3, hBq⟩ := ext_exists hS' (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
  have hB012' : ({0, 1, 2, 9} : Finset (Fin 10)) ∈ S' := by
    have h := (hlines12 519 (by decide)).2
    rwa [show maskToFinset 519 = {0, 1, 2, 9} by decide] at h
  have hB036' : ({0, 3, 6, 9} : Finset (Fin 10)) ∈ S' := by
    have h := (hlines12 585 (by decide)).2
    rwa [show maskToFinset 585 = {0, 3, 6, 9} by decide] at h
  have hB138' : ({1, 3, 8, 9} : Finset (Fin 10)) ∈ S' := by
    have h := (hlines12 778 (by decide)).2
    rwa [show maskToFinset 778 = {1, 3, 8, 9} by decide] at h
  have hq_cases : q = 4 ∨ q = 5 ∨ q = 7 := by
    fin_cases q
    · exact (hq0 rfl).elim
    · exact (hq1 rfl).elim
    · exfalso
      have heq := ext_unique_mem hS' hBq hB012' (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have : (3 : Fin 10) ∈ ({0, 1, 2, 9} : Finset (Fin 10)) := heq ▸ by decide
      revert this; decide
    · exact (hq3 rfl).elim
    · left; rfl
    · right; left; rfl
    · exfalso
      have heq := ext_unique_mem hS' hBq hB036' (a := 0) (b := 3) (c := 6) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have : (1 : Fin 10) ∈ ({0, 3, 6, 9} : Finset (Fin 10)) := heq ▸ by decide
      revert this; decide
    · right; right; rfl
    · exfalso
      have heq := ext_unique_mem hS' hBq hB138' (a := 1) (b := 3) (c := 8) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have : (0 : Fin 10) ∈ ({1, 3, 8, 9} : Finset (Fin 10)) := heq ▸ by decide
      revert this; decide
    · exfalso
      have heq := ext_unique_mem hS' hBq hB012' (a := 0) (b := 1) (c := 9) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have : (3 : Fin 10) ∈ ({0, 1, 2, 9} : Finset (Fin 10)) := heq ▸ by decide
      revert this; decide
  rcases hq_cases with rfl | rfl | rfl
  · refine ⟨0, by decide, fun bi hbi => ?_⟩
    have hrun := runChain_sound hS' chainExt0 (27 :: allLines12)
      (fun b hb => by
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb'
        · refine ⟨by decide, ?_⟩
          rwa [show maskToFinset 27 = {0, 1, 3, 4} by decide]
        · exact hlines12 b hb')
      (by decide) checkExt0_ok
    have hmemS0 : S0Masks.getD bi 0 ∈ S0Masks.toList := by
      have hsz : bi < S0Masks.size := by simpa [S0Masks] using hbi
      simp only [Array.getD, hsz, ↓reduceDIte]
      exact Array.getElem_mem_toList hsz
    have hcont := (List.all_eq_true.mp ext0_matches) _ hmemS0
    exact (hrun _ (List.elem_iff.mp hcont)).2
  · refine ⟨1, by decide, fun bi hbi => ?_⟩
    have hrun := runChain_sound hS' chainExt1 (43 :: allLines12)
      (fun b hb => by
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb'
        · refine ⟨by decide, ?_⟩
          rwa [show maskToFinset 43 = {0, 1, 3, 5} by decide]
        · exact hlines12 b hb')
      (by decide) checkExt1_ok
    have hmemS1 : S1Masks.getD bi 0 ∈ S1Masks.toList := by
      have hsz : bi < S1Masks.size := by simpa [S1Masks] using hbi
      simp only [Array.getD, hsz, ↓reduceDIte]
      exact Array.getElem_mem_toList hsz
    have hcont := (List.all_eq_true.mp ext1_matches) _ hmemS1
    exact (hrun _ (List.elem_iff.mp hcont)).2
  · refine ⟨2, by decide, fun bi hbi => ?_⟩
    have hrun := runChain_sound hS' chainExt2 (139 :: allLines12)
      (fun b hb => by
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb'
        · refine ⟨by decide, ?_⟩
          rwa [show maskToFinset 139 = {0, 1, 3, 7} by decide]
        · exact hlines12 b hb')
      (by decide) checkExt2_ok
    have hmemS2 : S2Masks.getD bi 0 ∈ S2Masks.toList := by
      have hsz : bi < S2Masks.size := by simpa [S2Masks] using hbi
      simp only [Array.getD, hsz, ↓reduceDIte]
      exact Array.getElem_mem_toList hsz
    have hcont := (List.all_eq_true.mp ext2_matches) _ hmemS2
    exact (hrun _ (List.elem_iff.mp hcont)).2

private lemma sqs10_classify {S : Finset (Finset (Fin 10))} (hS : isSQS10 S)
    (p9 p0 p1 p3 : Fin 10) (h90 : p9 ≠ p0) (h91 : p9 ≠ p1) (h01 : p0 ≠ p1)
    (h39 : p3 ≠ p9) (h30 : p3 ≠ p0) (h31 : p3 ≠ p1)
    (hnot3 : ({p9, p0, p1, p3} : Finset (Fin 10)) ∉ S) :
    ∃ (σ : Equiv.Perm (Fin 10)) (ei : Nat),
      ei < 3 ∧ σ 9 = p9 ∧ σ 0 = p0 ∧ σ 1 = p1 ∧ σ 3 = p3 ∧
      ∀ bi < 30, (maskToFinset (extBlock ei bi)).image σ ∈ S := by
  classical
  obtain ⟨p2, h29, h20, h21, hB012⟩ := ext_exists hS h90 h91 h01
  have h32 : p3 ≠ p2 := fun h => hnot3 (h ▸ hB012)
  obtain ⟨p6, h69, h60, h63, hB036⟩ := ext_exists hS h90 h39.symm h30.symm
  have h61 : p6 ≠ p1 := by
    intro h
    have heq := ext_unique_mem hS hB036 hB012 h90 h91 h01
      (by simp) (by simp) (by simp [h]) (by simp) (by simp) (by simp)
    have : p3 ∈ ({p9, p0, p1, p2} : Finset (Fin 10)) := heq ▸ by simp
    simp [h39, h30, h31, h32] at this
  have h62 : p6 ≠ p2 := by
    intro h
    have heq := ext_unique_mem hS hB036 hB012 h90 h29.symm h20.symm
      (by simp) (by simp) (by simp [h]) (by simp) (by simp) (by simp)
    have : p3 ∈ ({p9, p0, p1, p2} : Finset (Fin 10)) := heq ▸ by simp
    simp [h39, h30, h31, h32] at this
  obtain ⟨p4, h49, h42, h46, hB264⟩ := ext_exists hS h29.symm h69.symm h62.symm
  have h40 : p4 ≠ p0 := by
    intro h
    have heq := ext_unique_mem hS hB264 hB012 h90 h29.symm h20.symm
      (by simp) (by simp [h]) (by simp) (by simp) (by simp) (by simp)
    have : p6 ∈ ({p9, p0, p1, p2} : Finset (Fin 10)) := heq ▸ by simp
    simp [h69, h60, h61, h62] at this
  have h41 : p4 ≠ p1 := by
    intro h
    have heq := ext_unique_mem hS hB264 hB012 h91 h29.symm h21.symm
      (by simp) (by simp [h]) (by simp) (by simp) (by simp) (by simp)
    have : p6 ∈ ({p9, p0, p1, p2} : Finset (Fin 10)) := heq ▸ by simp
    simp [h69, h60, h61, h62] at this
  have h43 : p4 ≠ p3 := by
    intro h
    have heq := ext_unique_mem hS hB264 hB036 h39.symm h69.symm h63.symm
      (by simp) (by simp [h]) (by simp) (by simp) (by simp) (by simp)
    have : p2 ∈ ({p9, p0, p3, p6} : Finset (Fin 10)) := heq ▸ by simp
    simp [h29, h20, h32.symm, h62.symm] at this
  have hnd7 : [p9, p0, p1, p2, p3, p4, p6].Nodup := by
    simp [h90, h91, h29.symm, h39.symm, h49.symm, h69.symm,
          h01, h20.symm, h30.symm, h40.symm, h60.symm,
          h21.symm, h31.symm, h41.symm, h61.symm,
          h32.symm, h42.symm, h62.symm, h43.symm, h63.symm, h46]
  obtain ⟨p5, h59, h53, h54, hB345⟩ := ext_exists hS h39.symm h49.symm h43.symm
  have h50 : p5 ≠ p0 := by
    intro h
    have heq := ext_unique_mem hS hB345 hB036 h90 h39.symm h30.symm
      (by simp) (by simp [h]) (by simp) (by simp) (by simp) (by simp)
    have : p4 ∈ ({p9, p0, p3, p6} : Finset (Fin 10)) := heq ▸ by simp
    simp [h49, h40, h43, h46] at this
  have h56 : p5 ≠ p6 := by
    intro h
    have heq := ext_unique_mem hS hB345 hB036 h39.symm h69.symm h63.symm
      (by simp) (by simp) (by simp [h]) (by simp) (by simp) (by simp)
    have : p4 ∈ ({p9, p0, p3, p6} : Finset (Fin 10)) := heq ▸ by simp
    simp [h49, h40, h43, h46] at this
  have h52 : p5 ≠ p2 := by
    intro h
    have heq := ext_unique_mem hS hB345 hB264 h29.symm h49.symm h42.symm
      (by simp) (by simp [h]) (by simp) (by simp) (by simp) (by simp)
    have : p3 ∈ ({p9, p2, p6, p4} : Finset (Fin 10)) := heq ▸ by simp
    simp [h39, h32, h63.symm, h43.symm] at this
  have h51 : p5 ≠ p1 := by
    intro h
    have hL4 : ({p9, p1, p3, p4} : Finset (Fin 10)) ∈ S := by
      have : ({p9, p1, p3, p4} : Finset (Fin 10)) = {p9, p3, p4, p5} := by
        rw [h]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [this]; exact hB345
    exact no_pasch_at hS hnd7 hB012 hB036 hB264 hL4
  obtain ⟨p7, h79, h71, h74, hB147⟩ := ext_exists hS h91 h49.symm h41.symm
  have h70 : p7 ≠ p0 := by
    intro h
    have heq := ext_unique_mem hS hB147 hB012 h90 h91 h01
      (by simp) (by simp [h]) (by simp) (by simp) (by simp) (by simp)
    have : p4 ∈ ({p9, p0, p1, p2} : Finset (Fin 10)) := heq ▸ by simp
    simp [h49, h40, h41, h42] at this
  have h72 : p7 ≠ p2 := by
    intro h
    have heq := ext_unique_mem hS hB147 hB012 h91 h29.symm h21.symm
      (by simp) (by simp) (by simp [h]) (by simp) (by simp) (by simp)
    have : p4 ∈ ({p9, p0, p1, p2} : Finset (Fin 10)) := heq ▸ by simp
    simp [h49, h40, h41, h42] at this
  have h76 : p7 ≠ p6 := by
    intro h
    have heq := ext_unique_mem hS hB147 hB264 h49.symm h69.symm h46
      (by simp) (by simp) (by simp [h]) (by simp) (by simp) (by simp)
    have : p1 ∈ ({p9, p2, p6, p4} : Finset (Fin 10)) := heq ▸ by simp
    simp [h91.symm, h21.symm, h61.symm, h41.symm] at this
  have h73 : p7 ≠ p3 := by
    intro h
    have hL4 : ({p9, p1, p3, p4} : Finset (Fin 10)) ∈ S := by
      have : ({p9, p1, p3, p4} : Finset (Fin 10)) = {p9, p1, p4, p7} := by
        rw [h]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [this]; exact hB147
    exact no_pasch_at hS hnd7 hB012 hB036 hB264 hL4
  have h75 : p7 ≠ p5 := by
    intro h
    have heq := ext_unique_mem hS hB147 hB345 h49.symm h59.symm h54.symm
      (by simp) (by simp) (by simp [h]) (by simp) (by simp) (by simp)
    have : p1 ∈ ({p9, p3, p4, p5} : Finset (Fin 10)) := heq ▸ by simp
    simp [h91.symm, h31.symm, h41.symm, h51.symm] at this
  obtain ⟨p8, h89, h80, h84, hB048⟩ := ext_exists hS h90 h49.symm h40.symm
  have h81 : p8 ≠ p1 := by
    intro h
    have heq := ext_unique_mem hS hB048 hB012 h90 h91 h01
      (by simp) (by simp) (by simp [h]) (by simp) (by simp) (by simp)
    have : p4 ∈ ({p9, p0, p1, p2} : Finset (Fin 10)) := heq ▸ by simp
    simp [h49, h40, h41, h42] at this
  have h82 : p8 ≠ p2 := by
    intro h
    have heq := ext_unique_mem hS hB048 hB012 h90 h29.symm h20.symm
      (by simp) (by simp) (by simp [h]) (by simp) (by simp) (by simp)
    have : p4 ∈ ({p9, p0, p1, p2} : Finset (Fin 10)) := heq ▸ by simp
    simp [h49, h40, h41, h42] at this
  have h83 : p8 ≠ p3 := by
    intro h
    have heq := ext_unique_mem hS hB048 hB036 h90 h39.symm h30.symm
      (by simp) (by simp) (by simp [h]) (by simp) (by simp) (by simp)
    have : p4 ∈ ({p9, p0, p3, p6} : Finset (Fin 10)) := heq ▸ by simp
    simp [h49, h40, h43, h46] at this
  have h86 : p8 ≠ p6 := by
    intro h
    have heq := ext_unique_mem hS hB048 hB036 h90 h69.symm h60.symm
      (by simp) (by simp) (by simp [h]) (by simp) (by simp) (by simp)
    have : p4 ∈ ({p9, p0, p3, p6} : Finset (Fin 10)) := heq ▸ by simp
    simp [h49, h40, h43, h46] at this
  have h85 : p8 ≠ p5 := by
    intro h
    have heq := ext_unique_mem hS hB048 hB345 h49.symm h59.symm h54.symm
      (by simp) (by simp) (by simp [h]) (by simp) (by simp) (by simp)
    have : p0 ∈ ({p9, p3, p4, p5} : Finset (Fin 10)) := heq ▸ by simp
    simp [h90.symm, h30.symm, h40.symm, h50.symm] at this
  have h87 : p8 ≠ p7 := by
    intro h
    have heq := ext_unique_mem hS hB048 hB147 h49.symm h79.symm h74.symm
      (by simp) (by simp) (by simp [h]) (by simp) (by simp) (by simp)
    have : p0 ∈ ({p9, p1, p4, p7} : Finset (Fin 10)) := heq ▸ by simp
    simp [h90.symm, h01, h40.symm, h70.symm] at this
  let pts : List (Fin 10) := [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9]
  have hnd10 : pts.Nodup := by
    simp only [pts, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨h01, h20.symm, h30.symm, h40.symm, h50.symm, h60.symm, h70.symm, h80.symm, h90.symm⟩,
           ⟨h21.symm, h31.symm, h41.symm, h51.symm, h61.symm, h71.symm, h81.symm, h91.symm⟩,
           ⟨h32.symm, h42.symm, h52.symm, h62.symm, h72.symm, h82.symm, h29⟩,
           ⟨h43.symm, h53.symm, h63.symm, h73.symm, h83.symm, h39⟩,
           ⟨h54.symm, h46, h74.symm, h84.symm, h49⟩,
           ⟨h56, h75.symm, h85.symm, h59⟩,
           ⟨h76.symm, h86.symm, h69⟩,
           ⟨h87.symm, h79⟩,
           h89⟩
  let f : Fin 10 → Fin 10 := fun i => pts.get (Fin.cast rfl i)
  have hfinj : Function.Injective f := List.nodup_iff_injective_get.mp hnd10
  let σ : Equiv.Perm (Fin 10) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have hσ_val : ∀ i : Fin 10, σ i = f i := fun _ => rfl
  let S' := S.image (fun B => B.image σ.symm)
  have hS' : isSQS10 S' := isSQS10_perm hS σ.symm
  have hmemS' : ∀ B : Finset (Fin 10), B.image σ ∈ S → B ∈ S' := by
    intro B hB
    refine Finset.mem_image.mpr ⟨B.image σ, hB, ?_⟩
    ext z; simp
  have hseed : ∀ b ∈ seedLines5, b < 1024 ∧ maskToFinset b ∈ S' := by
    intro b hb
    simp only [seedLines5, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by decide, hmemS' _ ?_⟩
      have : (maskToFinset 519).image σ = {p9, p0, p1, p2} := by
        have h1 : maskToFinset 519 = {0, 1, 2, 9} := by decide
        rw [h1]; ext z; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, hσ_val, f, pts]
        constructor
        · rintro ⟨w, rfl | rfl | rfl | rfl, rfl⟩ <;> simp
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨9, by simp, rfl⟩
          · exact ⟨0, by simp, rfl⟩
          · exact ⟨1, by simp, rfl⟩
          · exact ⟨2, by simp, rfl⟩
      rw [this]; exact hB012
    · refine ⟨by decide, hmemS' _ ?_⟩
      have : (maskToFinset 585).image σ = {p9, p0, p3, p6} := by
        have h1 : maskToFinset 585 = {0, 3, 6, 9} := by decide
        rw [h1]; ext z; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, hσ_val, f, pts]
        constructor
        · rintro ⟨w, rfl | rfl | rfl | rfl, rfl⟩ <;> simp
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨9, by simp, rfl⟩
          · exact ⟨0, by simp, rfl⟩
          · exact ⟨3, by simp, rfl⟩
          · exact ⟨6, by simp, rfl⟩
      rw [this]; exact hB036
    · refine ⟨by decide, hmemS' _ ?_⟩
      have : (maskToFinset 568).image σ = {p9, p3, p4, p5} := by
        have h1 : maskToFinset 568 = {3, 4, 5, 9} := by decide
        rw [h1]; ext z; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, hσ_val, f, pts]
        constructor
        · rintro ⟨w, rfl | rfl | rfl | rfl, rfl⟩ <;> simp
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨9, by simp, rfl⟩
          · exact ⟨3, by simp, rfl⟩
          · exact ⟨4, by simp, rfl⟩
          · exact ⟨5, by simp, rfl⟩
      rw [this]; exact hB345
    · refine ⟨by decide, hmemS' _ ?_⟩
      have : (maskToFinset 658).image σ = {p9, p1, p4, p7} := by
        have h1 : maskToFinset 658 = {1, 4, 7, 9} := by decide
        rw [h1]; ext z; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, hσ_val, f, pts]
        constructor
        · rintro ⟨w, rfl | rfl | rfl | rfl, rfl⟩ <;> simp
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨9, by simp, rfl⟩
          · exact ⟨1, by simp, rfl⟩
          · exact ⟨4, by simp, rfl⟩
          · exact ⟨7, by simp, rfl⟩
      rw [this]; exact hB147
    · refine ⟨by decide, hmemS' _ ?_⟩
      have : (maskToFinset 785).image σ = {p9, p0, p4, p8} := by
        have h1 : maskToFinset 785 = {0, 4, 8, 9} := by decide
        rw [h1]; ext z; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, hσ_val, f, pts]
        constructor
        · rintro ⟨w, rfl | rfl | rfl | rfl, rfl⟩ <;> simp
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨9, by simp, rfl⟩
          · exact ⟨0, by simp, rfl⟩
          · exact ⟨4, by simp, rfl⟩
          · exact ⟨8, by simp, rfl⟩
      rw [this]; exact hB048
  have hlines12 : ∀ b ∈ allLines12, b < 1024 ∧ maskToFinset b ∈ S' :=
    runChain_sound hS' lineChain7 seedLines5 hseed (by decide) checkLineChain_ok
  obtain ⟨ei, hei, hS'_ext⟩ := sqs10_from_lines12 hS' hlines12
  have hback : ∀ B ∈ S', B.image σ ∈ S := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨B₀, hB₀S, rfl⟩
    have : (B₀.image σ.symm).image σ = B₀ := by ext z; simp
    rwa [this]
  exact ⟨σ, ei, hei, rfl, rfl, rfl, rfl, fun bi hbi => hback _ (hS'_ext bi hbi)⟩

-- =========================================================================
-- Section 4: Perm720 <-> Equiv.Perm bridge
-- =========================================================================

private lemma permImg_eq_image (σ : Equiv.Perm (Fin 10))
    (h0 : σ 0 = 0) (h1 : σ 1 = 1) (h3 : σ 3 = 2) (h9 : σ 9 = 9) :
    ∃ pi < 720, ∀ m < 1024, maskToFinset (permImg pi m) = (maskToFinset m).image σ := by
  let a0 := (σ 2).val; let a1 := (σ 4).val; let a2 := (σ 5).val
  let a3 := (σ 6).val; let a4 := (σ 7).val; let a5 := (σ 8).val
  have hmem38 : ∀ i : Fin 10, i ≠ 0 → i ≠ 1 → i ≠ 3 → i ≠ 9 → (σ i).val ∈ [3, 4, 5, 6, 7, 8] := by
    intro i hi0 hi1 hi3 hi9
    have hn0 : (σ i).val ≠ 0 := fun h => hi0 (σ.injective (by rw [h0]; exact Fin.ext h))
    have hn1 : (σ i).val ≠ 1 := fun h => hi1 (σ.injective (by rw [h1]; exact Fin.ext h))
    have hn2 : (σ i).val ≠ 2 := fun h => hi3 (σ.injective (by rw [h3]; exact Fin.ext h))
    have hn9 : (σ i).val ≠ 9 := fun h => hi9 (σ.injective (by rw [h9]; exact Fin.ext h))
    have hlt := (σ i).isLt
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hpos_le : ∀ (l : List Nat) (x : Nat), x ∈ l → posIn l x < l.length := by
    intro l x; induction l with
    | nil => intro h; cases h
    | cons hd tl ih =>
      intro h; simp only [posIn, List.length_cons]
      split_ifs with heq
      · omega
      · simp only [List.mem_cons] at h
        rcases h with rfl | htl
        · simp at heq
        · have := ih htl; omega
  have hrm_len : ∀ (l : List Nat) (x : Nat), x ∈ l → (removeFirst l x).length + 1 = l.length := by
    intro l x; induction l with
    | nil => intro h; cases h
    | cons hd tl ih =>
      intro h; simp only [removeFirst, List.length_cons]
      split_ifs with heq
      · rfl
      · simp only [List.mem_cons] at h
        rcases h with rfl | htl
        · simp at heq
        · simp only [List.length_cons]; have := ih htl; omega
  have hrm_mem : ∀ (l : List Nat) (x y : Nat), y ∈ l → y ≠ x → y ∈ removeFirst l x := by
    intro l x y; induction l with
    | nil => intro h; cases h
    | cons hd tl ih =>
      intro hy hne; simp only [removeFirst]
      split_ifs with heq
      · simp only [List.mem_cons] at hy
        rcases hy with rfl | htl
        · exact (hne (beq_iff_eq.mp heq)).elim
        · exact htl
      · simp only [List.mem_cons] at hy ⊢
        rcases hy with rfl | htl
        · left; rfl
        · right; exact ih htl hne
  have hpick : ∀ (l : List Nat) (x : Nat), x ∈ l → pickNth l (posIn l x) = (x, removeFirst l x) := by
    intro l x; induction l with
    | nil => intro h; cases h
    | cons hd tl ih =>
      intro h; simp only [posIn, removeFirst]
      split_ifs with heq
      · simp [pickNth, beq_iff_eq.mp heq]
      · simp only [List.mem_cons] at h
        rcases h with rfl | htl
        · simp at heq
        · rw [Nat.add_comm 1 (posIn tl x)]
          dsimp only [pickNth]
          rw [ih htl]
  have hne : ∀ i j : Fin 10, i ≠ j → (σ i).val ≠ (σ j).val := fun i j hij h => hij (σ.injective (Fin.ext h))
  have hm0 : a0 ∈ [3, 4, 5, 6, 7, 8] := hmem38 2 (by decide) (by decide) (by decide) (by decide)
  have hm1 : a1 ∈ [3, 4, 5, 6, 7, 8] := hmem38 4 (by decide) (by decide) (by decide) (by decide)
  have hm2 : a2 ∈ [3, 4, 5, 6, 7, 8] := hmem38 5 (by decide) (by decide) (by decide) (by decide)
  have hm3 : a3 ∈ [3, 4, 5, 6, 7, 8] := hmem38 6 (by decide) (by decide) (by decide) (by decide)
  have hm4 : a4 ∈ [3, 4, 5, 6, 7, 8] := hmem38 7 (by decide) (by decide) (by decide) (by decide)
  have hm5 : a5 ∈ [3, 4, 5, 6, 7, 8] := hmem38 8 (by decide) (by decide) (by decide) (by decide)
  let l0 := [3, 4, 5, 6, 7, 8]
  let d0 := posIn l0 a0; let l1 := removeFirst l0 a0
  let d1 := posIn l1 a1; let l2 := removeFirst l1 a1
  let d2 := posIn l2 a2; let l3 := removeFirst l2 a2
  let d3 := posIn l3 a3; let l4 := removeFirst l3 a3
  let d4 := posIn l4 a4; let l5 := removeFirst l4 a4
  have hd0 : d0 < 6 := hpos_le l0 a0 hm0
  have hl1 : l1.length = 5 := by have := hrm_len l0 a0 hm0; simp [l0] at this; omega
  have hm1' : a1 ∈ l1 := hrm_mem l0 a0 a1 hm1 (hne 4 2 (by decide))
  have hd1 : d1 < 5 := by rw [← hl1]; exact hpos_le l1 a1 hm1'
  have hl2 : l2.length = 4 := by change (removeFirst l1 a1).length = 4; have := hrm_len l1 a1 hm1'; omega
  have hm2' : a2 ∈ l2 := hrm_mem l1 a1 a2 (hrm_mem l0 a0 a2 hm2 (hne 5 2 (by decide))) (hne 5 4 (by decide))
  have hd2 : d2 < 4 := by rw [← hl2]; exact hpos_le l2 a2 hm2'
  have hl3 : l3.length = 3 := by change (removeFirst l2 a2).length = 3; have := hrm_len l2 a2 hm2'; omega
  have hm3' : a3 ∈ l3 := hrm_mem l2 a2 a3 (hrm_mem l1 a1 a3 (hrm_mem l0 a0 a3 hm3 (hne 6 2 (by decide))) (hne 6 4 (by decide))) (hne 6 5 (by decide))
  have hd3 : d3 < 3 := by rw [← hl3]; exact hpos_le l3 a3 hm3'
  have hl4 : l4.length = 2 := by change (removeFirst l3 a3).length = 2; have := hrm_len l3 a3 hm3'; omega
  have hm4' : a4 ∈ l4 := hrm_mem l3 a3 a4 (hrm_mem l2 a2 a4 (hrm_mem l1 a1 a4 (hrm_mem l0 a0 a4 hm4 (hne 7 2 (by decide))) (hne 7 4 (by decide))) (hne 7 5 (by decide))) (hne 7 6 (by decide))
  have hd4 : d4 < 2 := by rw [← hl4]; exact hpos_le l4 a4 hm4'
  have hl5 : l5.length = 1 := by change (removeFirst l4 a4).length = 1; have := hrm_len l4 a4 hm4'; omega
  have hm5' : a5 ∈ l5 := hrm_mem l4 a4 a5 (hrm_mem l3 a3 a5 (hrm_mem l2 a2 a5 (hrm_mem l1 a1 a5 (hrm_mem l0 a0 a5 hm5 (hne 8 2 (by decide))) (hne 8 4 (by decide))) (hne 8 5 (by decide))) (hne 8 6 (by decide))) (hne 8 7 (by decide))
  have hl5eq : l5 = [a5] := by
    match l5 with
    | [] => simp at hl5
    | [z] => simp only [List.mem_singleton] at hm5'; rw [hm5']
    | _ :: _ :: _ => simp at hl5
  have hpi_lt : lehmerInv6 a0 a1 a2 a3 a4 < 720 := by
    change d0 * 120 + d1 * 24 + d2 * 6 + d3 * 2 + d4 < 720; omega
  have hlehmer_eq : lehmer6 (lehmerInv6 a0 a1 a2 a3 a4) = (a0, a1, a2, a3, a4, a5) := by
    have hdiv0 : (d0 * 120 + d1 * 24 + d2 * 6 + d3 * 2 + d4) / 120 = d0 := by omega
    have hmod0 : (d0 * 120 + d1 * 24 + d2 * 6 + d3 * 2 + d4) % 120 = d1 * 24 + d2 * 6 + d3 * 2 + d4 := by omega
    have hdiv1 : (d1 * 24 + d2 * 6 + d3 * 2 + d4) / 24 = d1 := by omega
    have hmod1 : (d1 * 24 + d2 * 6 + d3 * 2 + d4) % 24 = d2 * 6 + d3 * 2 + d4 := by omega
    have hdiv2 : (d2 * 6 + d3 * 2 + d4) / 6 = d2 := by omega
    have hmod2 : (d2 * 6 + d3 * 2 + d4) % 6 = d3 * 2 + d4 := by omega
    have hdiv3 : (d3 * 2 + d4) / 2 = d3 := by omega
    have hmod3 : (d3 * 2 + d4) % 2 = d4 := by omega
    change lehmer6 (d0 * 120 + d1 * 24 + d2 * 6 + d3 * 2 + d4) = (a0, a1, a2, a3, a4, a5)
    unfold lehmer6
    have hp0 : pickNth [3, 4, 5, 6, 7, 8] d0 = (a0, l1) := hpick l0 a0 hm0
    have hp1 : pickNth l1 d1 = (a1, l2) := hpick l1 a1 hm1'
    have hp2 : pickNth l2 d2 = (a2, l3) := hpick l2 a2 hm2'
    have hp3 : pickNth l3 d3 = (a3, l4) := hpick l3 a3 hm3'
    have hp4 : pickNth l4 d4 = (a4, l5) := hpick l4 a4 hm4'
    rw [hdiv0, hmod0, hp0]
    dsimp only
    rw [hdiv1, hmod1, hp1]
    dsimp only
    rw [hdiv2, hmod2, hp2]
    dsimp only
    rw [hdiv3, hmod3, hp3]
    dsimp only
    rw [hp4]
    dsimp only
    rw [hl5eq]
    rfl
  refine ⟨lehmerInv6 a0 a1 a2 a3 a4, hpi_lt, fun m _ => ?_⟩
  have hpi_img : permImg (lehmerInv6 a0 a1 a2 a3 a4) m = applyFunMask σ m := by
    unfold permImg applyFunMask
    rw [hlehmer_eq]
    have h0v : (σ 0).val = 0 := congrArg Fin.val h0
    have h1v : (σ 1).val = 1 := congrArg Fin.val h1
    have h3v : (σ 3).val = 2 := congrArg Fin.val h3
    have h9v : (σ 9).val = 9 := congrArg Fin.val h9
    have hfr : List.finRange 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
    rw [hfr]
    simp only [List.foldl_cons, List.foldl_nil, h0v, h1v, h3v, h9v, a0, a1, a2, a3, a4, a5,
      show (0 : Fin 10).val = 0 from rfl, show (1 : Fin 10).val = 1 from rfl,
      show (2 : Fin 10).val = 2 from rfl, show (3 : Fin 10).val = 3 from rfl,
      show (4 : Fin 10).val = 4 from rfl, show (5 : Fin 10).val = 5 from rfl,
      show (6 : Fin 10).val = 6 from rfl, show (7 : Fin 10).val = 7 from rfl,
      show (8 : Fin 10).val = 8 from rfl, show (9 : Fin 10).val = 9 from rfl]
    have hbit : ∀ k : Nat, ((m >>> k) &&& 1 == 1) = (m &&& (1 <<< k) != 0) := by
      intro k
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, bne_iff_ne, ne_eq]
      constructor
      · intro h1 h0
        have htb := congrArg (fun z => z.testBit k) h0
        rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_shiftLeft] at htb
        simp only [le_refl, decide_true, Nat.sub_self, Nat.testBit_one_eq_true_iff_self_eq_zero,
          Bool.and_true] at htb
        rw [Nat.testBit_eq_decide_div_mod_eq] at htb
        simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] at h1
        simp [h1] at htb
      · intro hne
        have hmod : (m >>> k) &&& 1 ≤ 1 := by rw [Nat.and_one_is_mod]; omega
        by_contra h0
        have hz : (m >>> k) &&& 1 = 0 := by omega
        apply hne
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and, Nat.zero_testBit]
        by_cases hj : j = k
        · subst hj
          have htb : m.testBit j = false := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] at hz
            simp [hz]
          simp [htb]
        · have : (1 <<< k).testBit j = false := by
            rw [Nat.testBit_shiftLeft]
            by_cases hlt : k ≤ j
            · have hjk : 1 ≤ j - k := by omega
              simp only [hlt, decide_true, Bool.true_and]
              exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hjk))
            · simp [hlt]
          simp [this]
    have h0b := hbit 0; have h1b := hbit 1; have h2b := hbit 2; have h3b := hbit 3; have h4b := hbit 4
    have h5b := hbit 5; have h6b := hbit 6; have h7b := hbit 7; have h8b := hbit 8; have h9b := hbit 9
    change (((m >>> 0) &&& 1 == 1) = (m &&& 1 != 0)) at h0b
    change (((m >>> 1) &&& 1 == 1) = (m &&& 2 != 0)) at h1b
    change (((m >>> 2) &&& 1 == 1) = (m &&& 4 != 0)) at h2b
    change (((m >>> 3) &&& 1 == 1) = (m &&& 8 != 0)) at h3b
    change (((m >>> 4) &&& 1 == 1) = (m &&& 16 != 0)) at h4b
    change (((m >>> 5) &&& 1 == 1) = (m &&& 32 != 0)) at h5b
    change (((m >>> 6) &&& 1 == 1) = (m &&& 64 != 0)) at h6b
    change (((m >>> 7) &&& 1 == 1) = (m &&& 128 != 0)) at h7b
    change (((m >>> 8) &&& 1 == 1) = (m &&& 256 != 0)) at h8b
    change (((m >>> 9) &&& 1 == 1) = (m &&& 512 != 0)) at h9b
    rw [h0b, h1b, h2b, h3b, h4b, h5b, h6b, h7b, h8b, h9b]
    have hstep : ∀ (acc : Nat) (c : Bool) (v : Nat),
        (if c = true then acc ||| v else acc) = acc ||| (if c = true then v else 0) :=
      fun acc c v => by cases c <;> simp
    simp only [hstep]
    simp only [Nat.zero_or, show (1 <<< 0) = 1 from rfl, show (1 <<< 1) = 2 from rfl,
      show (1 <<< 2) = 4 from rfl, show (1 <<< 9) = 512 from rfl, Nat.or_assoc]
  rw [hpi_img, maskToFinset_applyFunMask]

private def coData : Array (Array Nat) := #[
  #[2, 2, 2, 6, 6, 6, 2, 2, 2, 11, 11, 11, 11, 11, 11, 3, 3, 3, 2, 2, 2, 6, 6, 6, 2, 2, 2, 10, 10, 10, 10, 10],
  #[10, 5, 5, 5, 2, 2, 2, 8, 8, 8, 2, 2, 2, 20, 14, 30, 3, 3, 3, 118, 15, 14, 8, 8, 8, 5, 5, 5, 20, 50, 14, 5],
  #[5, 5, 153, 24, 14, 13, 15, 16, 7, 7, 7, 2, 2, 2, 5, 5, 5, 3, 3, 3, 2, 2, 2, 7, 7, 7, 7, 7, 7, 2, 2, 2],
  #[17, 117, 15, 89, 17, 15, 2, 2, 2, 7, 7, 7, 5, 5, 5, 6, 6, 6, 20, 41, 15, 20, 110, 15, 13, 13, 15, 5, 5, 5, 2, 2],
  #[2, 7, 7, 7, 2, 2, 2, 7, 7, 7, 3, 3, 3, 5, 5, 5, 7, 7, 7, 3, 3, 3, 5, 5, 5, 3, 3, 3, 5, 5, 5, 7],
  #[7, 7, 3, 3, 3, 15, 18, 17, 13, 13, 45, 9, 9, 9, 15, 20, 132, 3, 3, 3, 3, 3, 3, 6, 6, 6, 60, 20, 13, 14, 18, 13],
  #[66, 15, 13, 3, 3, 3, 5, 5, 5, 7, 7, 7, 3, 3, 3, 7, 7, 7, 3, 3, 3, 5, 5, 5, 18, 108, 14, 3, 3, 3, 20, 13],
  #[130, 2, 2, 2, 14, 25, 23, 2, 2, 2, 13, 31, 25, 15, 19, 94, 5, 5, 5, 6, 6, 6, 5, 5, 5, 9, 9, 9, 80, 14, 13, 2],
  #[2, 2, 5, 5, 5, 6, 6, 6, 2, 2, 2, 14, 38, 13, 85, 16, 18, 2, 2, 2, 3, 3, 3, 26, 16, 24, 2, 2, 2, 20, 13, 106],
  #[169, 13, 18, 7, 7, 7, 20, 93, 14, 7, 7, 7, 6, 6, 6, 6, 6, 6, 10, 10, 10, 3, 3, 3, 6, 6, 6, 2, 2, 2, 10, 10],
  #[10, 2, 2, 2, 13, 23, 20, 7, 7, 7, 6, 6, 6, 2, 2, 2, 26, 15, 20, 2, 2, 2, 3, 3, 3, 6, 6, 6, 13, 13, 91, 2],
  #[2, 2, 20, 15, 159, 2, 2, 2, 3, 3, 3, 5, 5, 5, 7, 7, 7, 2, 2, 2, 7, 7, 7, 2, 2, 2, 6, 6, 6, 5, 5, 5],
  #[25, 14, 18, 5, 5, 5, 13, 15, 33, 148, 23, 14, 7, 7, 7, 2, 2, 2, 3, 3, 3, 5, 5, 5, 2, 2, 2, 7, 7, 7, 7, 7],
  #[7, 2, 2, 2, 59, 15, 14, 13, 139, 23, 2, 2, 2, 7, 7, 7, 11, 11, 11, 2, 2, 2, 3, 3, 3, 11, 11, 11, 2, 2, 2, 6],
  #[6, 6, 8, 8, 8, 2, 2, 2, 3, 3, 3, 24, 16, 163, 2, 2, 2, 133, 13, 25, 5, 5, 5, 8, 8, 8, 15, 18, 170, 15, 20, 22],
  #[13, 13, 100, 5, 5, 5, 2, 2, 2, 6, 6, 6, 2, 2, 2, 10, 10, 10, 10, 10, 10, 5, 5, 5, 20, 78, 14, 14, 15, 167, 5, 5],
  #[5, 9, 9, 9, 5, 5, 5, 6, 6, 6, 3, 3, 3, 172, 15, 20, 13, 13, 20, 2, 2, 2, 92, 15, 20, 2, 2, 2, 3, 3, 3, 15],
  #[14, 13, 15, 154, 13, 2, 2, 2, 15, 86, 13, 2, 2, 2, 5, 5, 5, 6, 6, 6, 20, 15, 128, 2, 2, 2, 13, 13, 171, 2, 2, 2],
  #[3, 3, 3, 10, 10, 10, 10, 10, 10, 2, 2, 2, 6, 6, 6, 2, 2, 2, 7, 7, 7, 18, 166, 15, 6, 6, 6, 6, 6, 6, 160, 22],
  #[15, 7, 7, 7, 57, 14, 13, 2, 2, 2, 3, 3, 3, 6, 6, 6, 2, 2, 2, 14, 37, 13, 6, 6, 6, 2, 2, 2, 17, 26, 15, 7],
  #[7, 7, 2, 2, 2, 18, 13, 15, 3, 3, 3, 17, 13, 21, 115, 15, 14, 9, 9, 9, 19, 63, 14, 3, 3, 3, 7, 7, 7, 3, 3, 3],
  #[5, 5, 5, 3, 3, 3, 5, 5, 5, 7, 7, 7, 13, 15, 52, 21, 26, 19, 3, 3, 3, 6, 6, 6, 3, 3, 3, 18, 67, 23, 3, 3],
  #[3, 7, 7, 7, 5, 5, 5, 7, 7, 7, 5, 5, 5, 3, 3, 3, 11, 11, 11, 3, 3, 3, 6, 6, 6, 2, 2, 2, 11, 11, 11, 2],
  #[2, 2, 8, 8, 8, 5, 5, 5, 88, 25, 15, 5, 5, 5, 13, 165, 15, 18, 23, 15, 6, 6, 6, 2, 2, 2, 10, 10, 10, 5, 5, 5],
  #[2, 2, 2, 10, 10, 10, 8, 8, 8, 2, 2, 2, 3, 3, 3, 14, 161, 15, 2, 2, 2, 14, 81, 15, 2, 2, 2, 7, 7, 7, 2, 2],
  #[2, 7, 7, 7, 3, 3, 3, 5, 5, 5, 2, 2, 2, 7, 7, 7, 2, 2, 2, 7, 7, 7, 3, 3, 3, 5, 5, 5, 2, 2, 2, 7],
  #[7, 7, 2, 2, 2, 7, 7, 7, 13, 20, 164, 16, 15, 121, 6, 6, 6, 5, 5, 5, 22, 20, 14, 5, 5, 5, 156, 20, 14, 14, 15, 72],
  #[15, 21, 147, 7, 7, 7, 15, 13, 47, 7, 7, 7, 6, 6, 6, 6, 6, 6, 10, 10, 10, 3, 3, 3, 6, 6, 6, 2, 2, 2, 10, 10],
  #[10, 2, 2, 2, 14, 19, 13, 7, 7, 7, 6, 6, 6, 2, 2, 2, 24, 14, 13, 2, 2, 2, 3, 3, 3, 6, 6, 6, 14, 73, 26, 2],
  #[2, 2, 87, 13, 22, 2, 2, 2, 3, 3, 3, 7, 7, 7, 5, 5, 5, 7, 7, 7, 5, 5, 5, 3, 3, 3, 18, 23, 20, 3, 3, 3],
  #[83, 13, 16, 3, 3, 3, 25, 162, 19, 9, 9, 9, 5, 5, 5, 7, 7, 7, 3, 3, 3, 7, 7, 7, 3, 3, 3, 5, 5, 5, 3, 3],
  #[3, 6, 6, 6, 14, 129, 18, 20, 15, 14, 17, 13, 61, 3, 3, 3, 3, 3, 3, 15, 14, 55, 15, 17, 14, 2, 2, 2, 15, 44, 14, 2],
  #[2, 2, 39, 14, 18, 69, 14, 19, 5, 5, 5, 9, 9, 9, 5, 5, 5, 6, 6, 6, 13, 22, 145, 2, 2, 2, 3, 3, 3, 20, 15, 14],
  #[2, 2, 2, 84, 14, 23, 13, 113, 17, 2, 2, 2, 5, 5, 5, 6, 6, 6, 2, 2, 2, 135, 14, 26, 96, 15, 13, 3, 3, 3, 6, 6],
  #[6, 3, 3, 3, 14, 18, 13, 173, 20, 13, 3, 3, 3, 5, 5, 5, 7, 7, 7, 5, 5, 5, 7, 7, 7, 3, 3, 3, 3, 3, 3, 5],
  #[5, 5, 7, 7, 7, 5, 5, 5, 7, 7, 7, 3, 3, 3, 9, 9, 9, 13, 13, 122, 3, 3, 3, 15, 20, 64, 3, 3, 3, 15, 18, 17],
  #[2, 2, 2, 14, 51, 13, 2, 2, 2, 102, 14, 13, 6, 6, 6, 5, 5, 5, 2, 2, 2, 20, 13, 141, 2, 2, 2, 76, 16, 18, 26, 16],
  #[24, 3, 3, 3, 2, 2, 2, 20, 13, 35, 2, 2, 2, 14, 25, 23, 18, 149, 14, 3, 3, 3, 6, 6, 6, 5, 5, 5, 9, 9, 9, 5],
  #[5, 5, 13, 134, 25, 15, 19, 75, 26, 15, 20, 2, 2, 2, 7, 7, 7, 13, 23, 20, 2, 2, 2, 6, 6, 6, 20, 15, 62, 2, 2, 2],
  #[6, 6, 6, 3, 3, 3, 2, 2, 2, 13, 13, 68, 7, 7, 7, 20, 107, 14, 6, 6, 6, 6, 6, 6, 143, 13, 18, 7, 7, 7, 2, 2],
  #[2, 6, 6, 6, 2, 2, 2, 10, 10, 10, 10, 10, 10, 3, 3, 3, 10, 10, 10, 2, 2, 2, 5, 5, 5, 10, 10, 10, 2, 2, 2, 6],
  #[6, 6, 20, 14, 105, 2, 2, 2, 95, 15, 14, 3, 3, 3, 2, 2, 2, 8, 8, 8, 5, 5, 5, 20, 40, 14, 13, 15, 16, 126, 24, 14],
  #[8, 8, 8, 5, 5, 5, 2, 2, 2, 6, 6, 6, 2, 2, 2, 11, 11, 11, 11, 11, 11, 3, 3, 3, 101, 17, 15, 17, 146, 15, 7, 7],
  #[7, 2, 2, 2, 7, 7, 7, 2, 2, 2, 20, 97, 15, 20, 158, 15, 5, 5, 5, 13, 13, 15, 5, 5, 5, 6, 6, 6, 7, 7, 7, 2],
  #[2, 2, 5, 5, 5, 3, 3, 3, 2, 2, 2, 7, 7, 7, 7, 7, 7, 2, 2, 2, 5, 5, 5, 3, 3, 3, 2, 2, 2, 7, 7, 7],
  #[15, 127, 13, 2, 2, 2, 15, 14, 13, 3, 3, 3, 2, 2, 2, 15, 77, 13, 13, 13, 99, 2, 2, 2, 6, 6, 6, 5, 5, 5, 2, 2],
  #[2, 20, 15, 49, 9, 9, 9, 5, 5, 5, 6, 6, 6, 5, 5, 5, 20, 112, 14, 14, 15, 46, 2, 2, 2, 13, 13, 20, 2, 2, 2, 120],
  #[15, 20, 3, 3, 3, 70, 15, 20, 2, 2, 2, 14, 142, 13, 2, 2, 2, 42, 14, 13, 6, 6, 6, 3, 3, 3, 2, 2, 2, 18, 13, 15],
  #[2, 2, 2, 6, 6, 6, 7, 7, 7, 17, 26, 15, 2, 2, 2, 10, 10, 10, 2, 2, 2, 6, 6, 6, 3, 3, 3, 10, 10, 10, 6, 6],
  #[6, 6, 6, 6, 7, 7, 7, 131, 22, 15, 7, 7, 7, 18, 79, 15, 3, 3, 3, 18, 136, 23, 21, 26, 19, 13, 15, 104, 6, 6, 6, 3],
  #[3, 3, 5, 5, 5, 3, 3, 3, 7, 7, 7, 3, 3, 3, 7, 7, 7, 5, 5, 5, 9, 9, 9, 138, 15, 14, 3, 3, 3, 19, 54, 14],
  #[3, 3, 3, 17, 13, 21, 3, 3, 3, 5, 5, 5, 7, 7, 7, 5, 5, 5, 7, 7, 7, 3, 3, 3, 5, 5, 5, 25, 14, 18, 43, 23],
  #[14, 13, 15, 116, 6, 6, 6, 5, 5, 5, 5, 5, 5, 3, 3, 3, 7, 7, 7, 2, 2, 2, 7, 7, 7, 2, 2, 2, 13, 74, 23, 36],
  #[15, 14, 7, 7, 7, 2, 2, 2, 7, 7, 7, 2, 2, 2, 3, 3, 3, 5, 5, 5, 7, 7, 7, 2, 2, 2, 7, 7, 7, 2, 2, 2],
  #[24, 16, 155, 3, 3, 3, 71, 13, 25, 2, 2, 2, 8, 8, 8, 2, 2, 2, 15, 20, 22, 15, 18, 152, 5, 5, 5, 13, 13, 157, 5, 5],
  #[5, 8, 8, 8, 10, 10, 10, 2, 2, 2, 5, 5, 5, 10, 10, 10, 2, 2, 2, 6, 6, 6, 11, 11, 11, 2, 2, 2, 3, 3, 3, 11],
  #[11, 11, 2, 2, 2, 6, 6, 6, 24, 14, 13, 2, 2, 2, 7, 7, 7, 14, 19, 13, 2, 2, 2, 6, 6, 6, 168, 13, 22, 2, 2, 2],
  #[6, 6, 6, 3, 3, 3, 2, 2, 2, 14, 48, 26, 7, 7, 7, 15, 13, 123, 6, 6, 6, 6, 6, 6, 15, 21, 103, 7, 7, 7, 2, 2],
  #[2, 6, 6, 6, 2, 2, 2, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 5, 5, 5, 7, 7, 7, 5, 5, 5, 7, 7, 7, 3],
  #[3, 3, 17, 13, 140, 3, 3, 3, 6, 6, 6, 3, 3, 3, 20, 15, 14, 14, 82, 18, 7, 7, 7, 5, 5, 5, 3, 3, 3, 5, 5, 5],
  #[3, 3, 3, 7, 7, 7, 3, 3, 3, 65, 13, 16, 9, 9, 9, 25, 90, 19, 18, 23, 20, 3, 3, 3, 2, 2, 2, 114, 14, 23, 2, 2],
  #[2, 13, 22, 32, 20, 15, 14, 3, 3, 3, 2, 2, 2, 109, 14, 26, 2, 2, 2, 13, 98, 17, 6, 6, 6, 5, 5, 5, 2, 2, 2, 15],
  #[17, 14, 2, 2, 2, 15, 56, 14, 3, 3, 3, 15, 14, 111, 9, 9, 9, 5, 5, 5, 6, 6, 6, 5, 5, 5, 151, 14, 18, 34, 14, 19],
  #[5, 5, 5, 58, 25, 15, 18, 23, 15, 13, 137, 15, 8, 8, 8, 5, 5, 5, 5, 5, 5, 10, 10, 10, 10, 10, 10, 2, 2, 2, 6, 6],
  #[6, 2, 2, 2, 14, 125, 15, 3, 3, 3, 14, 124, 15, 2, 2, 2, 8, 8, 8, 2, 2, 2, 11, 11, 11, 3, 3, 3, 6, 6, 6, 2],
  #[2, 2, 11, 11, 11, 2, 2, 2, 7, 7, 7, 2, 2, 2, 5, 5, 5, 3, 3, 3, 2, 2, 2, 7, 7, 7, 7, 7, 7, 2, 2, 2],
  #[16, 15, 150, 13, 20, 53, 2, 2, 2, 7, 7, 7, 5, 5, 5, 22, 20, 14, 14, 15, 144, 119, 20, 14, 6, 6, 6, 5, 5, 5, 2, 2],
  #[2, 7, 7, 7, 2, 2, 2, 7, 7, 7, 3, 3, 3, 5, 5, 5]
]

private def paramData : Array (Array Nat) := #[
  #[47, 235, 1955, 392, 2013, 1193, 1695, 628, 268, 1026, 1336, 115, 1521, 1662, 1021, 170, 1493, 872, 1834, 1475, 61, 1156, 686, 2117, 1630, 1013, 1990, 612, 2019, 420, 186, 1004],
  #[1244, 661, 1145, 1929, 192, 700, 1259, 1029, 1509, 1734, 863, 925, 1693, 1223, 1179, 1456, 505, 1582, 252, 790, 1906, 960, 1059, 270, 553, 930, 744, 99, 1936, 350, 534, 295],
  #[239, 1320, 1080, 1387, 1972, 1460, 482, 1368, 1161, 1850, 1595, 1316, 287, 1264, 217, 1965, 118, 1997, 1489, 1063, 1947, 654, 1667, 97, 51, 2133, 1503, 845, 1139, 1841, 2059, 2053],
  #[1341, 1441, 566, 997, 224, 1575, 176, 465, 1219, 1077, 1588, 2026, 1623, 424, 1892, 1175, 1516, 1272, 2132, 1046, 1372, 866, 393, 1201, 2114, 2010, 1751, 66, 547, 1730, 858, 1757],
  #[1390, 356, 606, 784, 967, 461, 842, 751, 598, 509, 1818, 288, 476, 572, 525, 1095]
]

private def maskData : Array (Array (Array Nat)) := #[
  #[#[523, 581, 561, 897, 550, 786, 706, 780, 600, 680, 660, 864, 263, 147, 99, 29, 201, 297, 165, 337, 142, 58, 330, 86, 418, 108, 408, 308, 452, 240], #[523, 533, 897, 609, 774, 706, 562, 588, 664, 808, 676, 848, 39, 147, 323, 269, 169, 89, 197, 305, 142, 106, 282, 86, 418, 60, 456, 404, 356, 240], #[771, 581, 561, 649, 534, 674, 586, 900, 864, 792, 556, 720, 135, 43, 83, 293, 329, 401, 29, 225, 270, 306, 450, 102, 154, 340, 424, 180, 204, 120], #[531, 773, 649, 609, 646, 554, 834, 564, 792, 720, 588, 928, 39, 75, 387, 29, 337, 177, 197, 297, 86, 154, 306, 270, 226, 404, 120, 172, 356, 456], #[771, 581, 553, 657, 526, 562, 706, 788, 864, 904, 676, 600, 39, 139, 83, 389, 305, 329, 29, 225, 326, 418, 282, 150, 106, 300, 464, 116, 204, 184], #[579, 525, 561, 897, 550, 786, 650, 836, 600, 736, 660, 808, 263, 147, 43, 85, 201, 353, 165, 281, 198, 114, 330, 30, 418, 108, 464, 308, 396, 184], #[643, 525, 593, 801, 534, 834, 554, 900, 712, 688, 612, 792, 71, 51, 267, 165, 449, 153, 277, 105, 142, 226, 402, 294, 90, 212, 424, 332, 60, 368], #[531, 773, 649, 609, 526, 674, 834, 564, 912, 600, 708, 808, 71, 387, 43, 29, 209, 305, 165, 329, 150, 114, 282, 294, 202, 340, 184, 396, 108, 480]],
  #[#[523, 773, 657, 609, 534, 674, 834, 556, 904, 600, 708, 816, 71, 387, 51, 29, 201, 297, 165, 337, 142, 106, 282, 294, 210, 332, 184, 404, 116, 480], #[547, 525, 897, 593, 646, 834, 538, 612, 808, 688, 788, 712, 263, 147, 75, 53, 353, 169, 197, 281, 46, 306, 226, 86, 394, 420, 120, 332, 156, 464], #[579, 525, 657, 801, 534, 898, 554, 836, 712, 624, 676, 792, 39, 139, 275, 85, 225, 329, 389, 57, 198, 354, 90, 270, 178, 108, 464, 156, 308, 424], #[523, 581, 801, 657, 774, 562, 706, 540, 616, 904, 676, 848, 135, 99, 275, 269, 169, 89, 53, 449, 46, 154, 330, 86, 418, 204, 312, 356, 404, 240], #[643, 581, 561, 777, 550, 786, 586, 900, 720, 680, 540, 864, 23, 43, 323, 141, 401, 225, 293, 89, 198, 154, 418, 270, 114, 180, 456, 340, 108, 312], #[643, 549, 833, 537, 774, 594, 554, 660, 736, 904, 588, 816, 71, 267, 51, 141, 209, 417, 277, 105, 166, 202, 402, 30, 354, 452, 184, 116, 300, 344], #[547, 645, 833, 537, 582, 786, 650, 564, 928, 616, 780, 720, 15, 387, 83, 101, 297, 177, 277, 201, 294, 58, 226, 150, 330, 172, 368, 452, 92, 408], #[523, 645, 833, 561, 774, 594, 674, 540, 712, 808, 612, 912, 23, 99, 387, 77, 169, 281, 293, 209, 46, 330, 154, 198, 306, 396, 120, 340, 180, 480]],
  #[#[643, 773, 537, 609, 534, 554, 834, 676, 904, 720, 588, 816, 39, 75, 275, 141, 449, 177, 85, 297, 198, 154, 418, 270, 114, 404, 232, 60, 356, 344], #[547, 645, 833, 537, 774, 594, 650, 564, 736, 808, 588, 912, 23, 75, 387, 101, 169, 305, 269, 209, 46, 354, 178, 198, 282, 420, 120, 340, 156, 456], #[771, 645, 537, 609, 534, 586, 674, 836, 904, 816, 556, 720, 39, 139, 83, 277, 297, 449, 77, 177, 270, 354, 402, 198, 58, 420, 344, 156, 116, 232], #[643, 773, 537, 609, 534, 586, 802, 708, 904, 688, 556, 848, 71, 43, 275, 141, 417, 209, 53, 329, 166, 154, 450, 270, 114, 404, 232, 92, 356, 312], #[523, 581, 657, 801, 646, 562, 834, 556, 600, 904, 788, 736, 263, 83, 163, 141, 281, 105, 53, 449, 30, 298, 202, 102, 402, 332, 184, 212, 420, 368], #[579, 549, 657, 777, 646, 786, 554, 836, 624, 712, 540, 928, 15, 51, 387, 197, 89, 353, 277, 169, 86, 330, 226, 294, 154, 108, 464, 180, 396, 312], #[531, 525, 897, 609, 646, 802, 586, 564, 792, 720, 836, 680, 39, 323, 139, 277, 89, 177, 197, 297, 86, 402, 58, 270, 226, 156, 368, 420, 108, 456], #[771, 549, 649, 593, 526, 706, 562, 836, 928, 792, 660, 616, 71, 147, 43, 389, 305, 329, 29, 225, 278, 394, 354, 166, 90, 300, 464, 204, 116, 184]],
  #[#[643, 533, 553, 833, 526, 802, 594, 900, 688, 712, 612, 792, 71, 51, 267, 141, 225, 401, 293, 89, 166, 450, 154, 278, 106, 212, 424, 60, 332, 368], #[547, 533, 833, 649, 582, 898, 538, 676, 816, 616, 780, 720, 135, 267, 83, 293, 57, 225, 77, 401, 46, 354, 178, 278, 202, 116, 424, 452, 156, 344], #[771, 533, 553, 705, 526, 674, 594, 900, 816, 840, 612, 664, 71, 51, 139, 269, 353, 401, 165, 89, 294, 450, 282, 150, 106, 340, 424, 60, 204, 240], #[531, 525, 897, 609, 774, 674, 586, 564, 664, 848, 708, 808, 135, 323, 43, 85, 177, 281, 293, 201, 30, 210, 306, 102, 394, 404, 120, 172, 332, 480], #[771, 533, 609, 649, 550, 706, 538, 900, 848, 808, 588, 688, 71, 43, 147, 269, 449, 305, 165, 89, 278, 330, 418, 142, 114, 356, 408, 212, 60, 232], #[531, 581, 649, 801, 646, 554, 834, 564, 600, 912, 780, 736, 15, 387, 99, 277, 57, 209, 165, 329, 86, 282, 178, 294, 202, 156, 368, 108, 452, 424], #[523, 549, 833, 657, 774, 594, 674, 540, 616, 904, 708, 816, 71, 387, 51, 141, 89, 297, 277, 225, 46, 202, 282, 150, 354, 332, 184, 116, 420, 464], #[547, 581, 657, 777, 534, 650, 834, 556, 736, 816, 900, 600, 15, 387, 83, 165, 353, 57, 277, 201, 294, 178, 106, 198, 282, 116, 424, 156, 332, 464]],
  #[#[579, 525, 801, 657, 774, 674, 538, 708, 616, 848, 564, 904, 135, 51, 267, 101, 89, 449, 277, 169, 86, 354, 202, 46, 402, 332, 240, 420, 156, 312], #[531, 645, 833, 553, 582, 802, 650, 564, 912, 600, 780, 736, 15, 387, 99, 85, 281, 177, 293, 201, 278, 58, 210, 166, 330, 156, 368, 452, 108, 424], #[579, 549, 537, 897, 534, 650, 802, 708, 616, 848, 780, 688, 135, 267, 51, 77, 353, 209, 277, 169, 326, 90, 226, 46, 402, 116, 456, 156, 420, 312], #[771, 525, 561, 705, 550, 594, 650, 836, 792, 928, 660, 616, 23, 163, 75, 389, 337, 297, 101, 153, 270, 402, 354, 198, 58, 308, 456, 92, 172, 240], #[523, 773, 609, 657, 550, 594, 898, 540, 840, 680, 708, 816, 71, 163, 275, 141, 89, 297, 53, 449, 270, 202, 58, 150, 354, 108, 408, 340, 420, 240], #[531, 645, 777, 609, 526, 802, 706, 564, 912, 600, 836, 680, 71, 387, 43, 29, 337, 177, 293, 201, 278, 114, 154, 166, 330, 212, 312, 396, 108, 480], #[579, 773, 553, 657, 526, 674, 786, 708, 864, 600, 564, 904, 135, 51, 267, 101, 337, 201, 29, 417, 86, 106, 450, 294, 154, 332, 240, 172, 404, 312], #[547, 525, 833, 657, 582, 898, 538, 676, 808, 624, 788, 712, 263, 83, 139, 53, 417, 105, 197, 281, 46, 306, 226, 150, 330, 356, 184, 396, 92, 464]],
  #[#[643, 581, 537, 801, 534, 554, 834, 676, 712, 912, 780, 624, 15, 275, 99, 389, 169, 209, 53, 329, 198, 394, 178, 294, 90, 156, 480, 108, 340, 312], #[643, 549, 833, 537, 582, 786, 554, 660, 928, 712, 780, 624, 263, 75, 51, 141, 401, 225, 85, 297, 166, 394, 210, 30, 354, 452, 184, 308, 108, 344], #[547, 645, 537, 833, 526, 594, 898, 612, 688, 808, 788, 712, 71, 275, 139, 53, 417, 105, 269, 209, 294, 58, 226, 150, 330, 172, 368, 92, 452, 408], #[547, 533, 705, 777, 646, 586, 786, 556, 624, 928, 836, 664, 263, 83, 139, 165, 353, 57, 77, 401, 102, 298, 178, 30, 450, 308, 232, 212, 396, 344], #[643, 525, 833, 561, 774, 594, 554, 660, 712, 928, 612, 792, 39, 75, 275, 389, 225, 153, 85, 297, 198, 178, 394, 30, 354, 172, 464, 332, 308, 120], #[579, 645, 537, 801, 526, 562, 898, 612, 720, 840, 788, 680, 39, 275, 139, 85, 449, 105, 269, 177, 326, 90, 226, 150, 298, 204, 368, 60, 420, 408], #[579, 645, 537, 801, 526, 786, 674, 836, 720, 616, 564, 904, 23, 43, 387, 101, 337, 201, 269, 177, 198, 114, 330, 294, 154, 92, 480, 404, 172, 312], #[643, 773, 553, 593, 550, 586, 786, 708, 904, 688, 540, 864, 23, 267, 99, 165, 153, 449, 77, 305, 142, 210, 418, 326, 58, 404, 232, 300, 116, 344]],
  #[#[531, 549, 833, 649, 774, 706, 554, 660, 624, 792, 588, 928, 15, 99, 387, 277, 89, 177, 197, 297, 86, 154, 306, 166, 330, 60, 464, 356, 396, 232], #[643, 581, 537, 801, 526, 562, 834, 676, 720, 904, 788, 616, 263, 83, 43, 141, 401, 225, 53, 329, 150, 418, 202, 102, 282, 452, 184, 92, 300, 368], #[523, 533, 897, 609, 774, 674, 594, 556, 664, 840, 708, 816, 135, 323, 51, 77, 169, 281, 293, 209, 30, 202, 298, 102, 402, 396, 120, 180, 340, 480], #[547, 645, 537, 833, 534, 586, 898, 612, 680, 816, 780, 720, 263, 139, 83, 53, 297, 225, 77, 401, 46, 354, 178, 198, 282, 420, 120, 156, 340, 456], #[771, 645, 537, 609, 526, 594, 674, 836, 912, 808, 564, 712, 39, 147, 75, 269, 305, 449, 85, 169, 278, 354, 394, 198, 58, 420, 344, 156, 108, 240], #[547, 581, 897, 537, 774, 650, 594, 556, 736, 816, 660, 840, 135, 275, 75, 53, 169, 353, 269, 209, 102, 178, 298, 30, 450, 420, 120, 204, 340, 408], #[547, 645, 777, 593, 526, 786, 706, 564, 928, 616, 836, 664, 263, 75, 147, 101, 305, 169, 29, 449, 166, 354, 58, 86, 394, 300, 240, 404, 204, 344], #[523, 533, 705, 801, 582, 674, 786, 556, 664, 840, 900, 624, 135, 323, 51, 269, 169, 89, 101, 401, 30, 394, 106, 294, 210, 204, 312, 180, 340, 480]],
  #[#[531, 773, 609, 649, 550, 586, 898, 540, 848, 688, 708, 808, 135, 323, 43, 53, 209, 281, 77, 417, 86, 154, 306, 270, 226, 404, 120, 356, 172, 456], #[547, 645, 593, 777, 534, 586, 898, 556, 736, 816, 836, 664, 71, 275, 139, 293, 105, 177, 29, 449, 166, 354, 58, 270, 210, 116, 424, 204, 404, 344], #[547, 645, 777, 593, 774, 538, 706, 564, 680, 864, 588, 912, 15, 323, 147, 101, 57, 417, 277, 201, 166, 106, 306, 86, 394, 300, 240, 156, 452, 344], #[523, 645, 561, 833, 534, 802, 706, 780, 680, 600, 612, 912, 39, 83, 387, 77, 297, 153, 277, 225, 142, 106, 282, 326, 178, 60, 456, 420, 212, 368], #[771, 549, 537, 705, 526, 594, 674, 836, 816, 904, 660, 616, 135, 51, 75, 269, 401, 353, 85, 169, 278, 450, 298, 102, 154, 420, 344, 60, 204, 240], #[523, 549, 833, 657, 582, 786, 674, 540, 808, 712, 900, 624, 23, 387, 99, 269, 169, 89, 197, 305, 142, 330, 58, 294, 210, 108, 408, 340, 180, 480], #[531, 773, 705, 553, 646, 586, 802, 540, 848, 688, 612, 904, 71, 163, 267, 53, 89, 401, 141, 353, 278, 114, 154, 46, 450, 212, 312, 332, 420, 232], #[523, 581, 897, 561, 646, 802, 594, 556, 840, 664, 788, 736, 23, 323, 163, 141, 281, 105, 293, 209, 270, 58, 202, 102, 402, 92, 424, 452, 180, 368]],
  #[#[523, 533, 705, 801, 582, 898, 562, 780, 664, 616, 676, 848, 263, 163, 83, 141, 57, 329, 101, 401, 46, 202, 282, 150, 354, 92, 424, 452, 308, 240], #[579, 549, 897, 537, 774, 650, 562, 588, 736, 848, 660, 808, 135, 275, 43, 85, 201, 353, 269, 177, 102, 210, 330, 30, 418, 452, 120, 172, 308, 408], #[579, 549, 777, 657, 774, 650, 562, 708, 616, 848, 540, 928, 15, 275, 163, 85, 201, 353, 389, 57, 102, 90, 450, 150, 298, 332, 240, 172, 308, 408], #[579, 525, 897, 561, 646, 802, 538, 612, 840, 720, 788, 680, 23, 267, 163, 197, 337, 105, 293, 153, 326, 114, 202, 46, 402, 92, 480, 396, 180, 312], #[771, 581, 553, 657, 526, 674, 594, 900, 864, 792, 564, 712, 23, 99, 139, 269, 305, 449, 165, 89, 294, 402, 330, 198, 58, 340, 424, 108, 156, 240], #[643, 533, 777, 609, 774, 586, 562, 708, 664, 928, 556, 848, 71, 43, 275, 141, 177, 449, 293, 89, 166, 394, 210, 30, 354, 404, 232, 332, 116, 312], #[531, 773, 609, 649, 582, 554, 898, 540, 816, 720, 676, 840, 15, 163, 323, 53, 401, 89, 197, 297, 150, 114, 282, 294, 202, 340, 184, 108, 396, 480], #[579, 533, 897, 553, 646, 802, 538, 612, 848, 712, 780, 688, 263, 139, 51, 77, 353, 209, 165, 281, 86, 330, 226, 46, 402, 452, 120, 308, 156, 424]],
  #[#[579, 645, 561, 777, 550, 786, 650, 836, 720, 616, 540, 928, 23, 43, 387, 77, 337, 225, 293, 153, 198, 90, 354, 270, 178, 116, 456, 404, 172, 312], #[771, 645, 553, 593, 550, 538, 706, 788, 904, 864, 588, 688, 23, 75, 163, 269, 449, 305, 101, 153, 326, 298, 402, 142, 114, 420, 344, 60, 212, 232], #[643, 581, 561, 777, 534, 802, 586, 900, 736, 664, 556, 848, 263, 43, 83, 165, 201, 401, 29, 353, 142, 178, 450, 102, 282, 212, 424, 308, 332, 120], #[579, 525, 897, 561, 774, 674, 538, 612, 712, 848, 660, 808, 39, 147, 267, 197, 89, 353, 277, 169, 86, 450, 106, 142, 306, 332, 240, 420, 60, 408], #[523, 581, 657, 801, 534, 674, 834, 556, 712, 792, 900, 624, 39, 387, 83, 141, 329, 57, 277, 225, 270, 154, 106, 198, 306, 92, 424, 180, 356, 464], #[579, 525, 561, 897, 534, 802, 650, 836, 616, 720, 676, 792, 135, 43, 275, 85, 225, 329, 293, 153, 102, 450, 90, 270, 178, 204, 368, 60, 404, 424], #[523, 549, 897, 593, 774, 706, 562, 588, 680, 792, 660, 864, 23, 163, 323, 269, 153, 105, 197, 305, 142, 90, 298, 102, 402, 60, 456, 420, 340, 240], #[771, 525, 609, 657, 582, 674, 538, 900, 808, 848, 564, 712, 39, 83, 139, 277, 417, 329, 197, 57, 270, 306, 450, 150, 106, 356, 408, 172, 92, 240]],
  #[#[523, 581, 561, 897, 534, 802, 706, 780, 616, 664, 676, 848, 135, 99, 275, 29, 169, 329, 293, 209, 46, 394, 90, 326, 178, 204, 312, 116, 404, 480], #[771, 645, 553, 593, 526, 562, 706, 788, 928, 840, 612, 664, 23, 99, 139, 293, 449, 281, 77, 177, 326, 298, 402, 166, 90, 396, 368, 60, 212, 232], #[643, 773, 553, 593, 550, 538, 834, 660, 904, 736, 588, 816, 71, 267, 51, 165, 201, 401, 29, 353, 142, 210, 418, 278, 106, 452, 184, 300, 116, 344], #[547, 525, 833, 657, 582, 786, 650, 564, 808, 736, 900, 600, 135, 267, 83, 101, 417, 57, 277, 201, 294, 178, 106, 30, 450, 172, 368, 332, 212, 408], #[771, 533, 609, 649, 582, 674, 538, 900, 816, 840, 556, 720, 39, 75, 147, 269, 417, 337, 197, 57, 278, 298, 450, 142, 114, 356, 408, 180, 92, 232], #[531, 581, 897, 553, 646, 802, 586, 564, 848, 664, 780, 736, 263, 139, 99, 29, 305, 209, 165, 329, 86, 282, 178, 46, 450, 404, 120, 356, 204, 424], #[643, 549, 593, 777, 534, 834, 554, 900, 736, 664, 588, 816, 263, 75, 51, 197, 169, 401, 29, 353, 142, 210, 418, 102, 282, 180, 456, 340, 300, 120], #[523, 645, 801, 593, 774, 562, 706, 540, 680, 840, 612, 912, 71, 163, 275, 269, 105, 153, 53, 449, 46, 90, 394, 150, 354, 204, 312, 420, 340, 240]],
  #[#[523, 773, 561, 705, 550, 594, 898, 588, 792, 680, 660, 864, 23, 163, 323, 141, 89, 297, 101, 401, 270, 154, 106, 198, 306, 60, 456, 340, 420, 240], #[771, 533, 649, 609, 526, 706, 562, 836, 912, 808, 676, 600, 135, 43, 83, 293, 449, 281, 77, 177, 278, 418, 330, 102, 154, 396, 368, 212, 60, 232], #[643, 549, 537, 833, 534, 586, 802, 708, 680, 912, 780, 624, 15, 275, 99, 389, 201, 177, 85, 297, 166, 394, 210, 326, 58, 156, 480, 108, 308, 344], #[547, 773, 537, 705, 526, 594, 898, 612, 816, 680, 660, 840, 71, 147, 267, 53, 417, 105, 141, 337, 166, 58, 354, 278, 202, 300, 240, 92, 452, 408], #[579, 533, 553, 897, 550, 650, 786, 708, 600, 864, 780, 688, 135, 267, 51, 77, 337, 225, 293, 153, 326, 106, 210, 30, 418, 116, 456, 172, 404, 312], #[771, 533, 553, 705, 550, 650, 594, 900, 792, 864, 588, 688, 135, 75, 51, 269, 337, 417, 101, 153, 326, 298, 402, 30, 226, 308, 456, 172, 212, 120], #[771, 533, 705, 553, 646, 586, 562, 780, 848, 928, 612, 664, 39, 83, 139, 389, 353, 281, 77, 177, 326, 298, 402, 30, 226, 308, 456, 212, 172, 120], #[771, 525, 705, 561, 646, 594, 554, 788, 840, 928, 612, 664, 39, 75, 147, 389, 353, 281, 85, 169, 326, 306, 394, 30, 226, 300, 464, 204, 180, 120]],
  #[#[579, 533, 649, 801, 526, 898, 562, 836, 720, 616, 676, 792, 135, 43, 275, 101, 449, 89, 269, 177, 86, 226, 330, 294, 154, 204, 368, 404, 60, 424], #[643, 549, 777, 593, 774, 586, 562, 708, 680, 912, 540, 864, 23, 43, 323, 389, 153, 225, 77, 305, 142, 210, 418, 102, 282, 180, 456, 300, 340, 120], #[531, 549, 705, 777, 646, 586, 802, 540, 624, 912, 836, 680, 15, 323, 163, 85, 305, 153, 389, 105, 278, 210, 58, 102, 394, 180, 344, 204, 300, 480], #[547, 533, 705, 777, 582, 650, 786, 556, 688, 864, 900, 600, 263, 147, 75, 101, 417, 57, 141, 337, 166, 298, 114, 30, 450, 308, 232, 212, 332, 408], #[523, 581, 897, 561, 774, 674, 594, 556, 712, 792, 660, 864, 39, 147, 323, 141, 89, 297, 277, 225, 30, 394, 106, 198, 306, 332, 184, 420, 116, 464], #[643, 549, 537, 833, 526, 594, 802, 708, 688, 904, 788, 616, 23, 267, 99, 389, 209, 169, 77, 305, 166, 402, 202, 326, 58, 156, 480, 116, 300, 344], #[523, 773, 705, 561, 646, 594, 802, 540, 840, 680, 612, 912, 23, 99, 387, 77, 297, 153, 165, 337, 46, 202, 282, 326, 178, 396, 120, 212, 308, 480], #[531, 773, 553, 705, 526, 674, 834, 660, 816, 600, 612, 904, 39, 75, 387, 85, 177, 281, 141, 353, 278, 114, 154, 198, 298, 60, 464, 420, 332, 232]],
  #[#[579, 645, 561, 777, 550, 538, 898, 588, 720, 864, 788, 680, 263, 147, 43, 101, 337, 201, 29, 417, 86, 330, 226, 142, 306, 452, 120, 180, 300, 408], #[547, 581, 777, 657, 526, 786, 706, 564, 864, 680, 900, 600, 263, 139, 83, 165, 305, 105, 29, 449, 102, 418, 58, 150, 330, 300, 240, 340, 204, 408], #[643, 533, 609, 777, 582, 802, 538, 900, 688, 712, 556, 848, 15, 51, 323, 197, 169, 401, 293, 89, 166, 394, 210, 278, 106, 156, 480, 116, 332, 312], #[771, 549, 593, 649, 534, 706, 554, 900, 864, 792, 588, 688, 15, 99, 147, 277, 329, 417, 197, 57, 326, 394, 306, 166, 90, 300, 464, 116, 156, 232], #[643, 525, 561, 833, 534, 802, 586, 900, 680, 720, 612, 792, 39, 83, 267, 197, 417, 153, 277, 105, 142, 226, 402, 326, 58, 180, 456, 300, 92, 368], #[531, 581, 553, 897, 550, 650, 834, 660, 600, 816, 780, 736, 263, 75, 163, 53, 281, 209, 141, 353, 30, 402, 114, 198, 298, 340, 184, 108, 420, 456], #[771, 525, 657, 609, 646, 594, 554, 836, 792, 928, 564, 712, 71, 51, 139, 277, 297, 449, 165, 89, 294, 402, 330, 30, 226, 396, 368, 212, 108, 184], #[579, 525, 657, 801, 646, 786, 554, 836, 600, 736, 564, 904, 263, 51, 139, 85, 105, 449, 165, 281, 102, 210, 330, 30, 418, 204, 368, 404, 300, 184]],
  #[#[643, 549, 593, 777, 582, 786, 554, 900, 688, 712, 540, 864, 15, 51, 323, 197, 153, 417, 277, 105, 150, 394, 226, 294, 90, 172, 464, 116, 332, 312], #[579, 773, 561, 649, 534, 554, 898, 588, 864, 720, 676, 792, 39, 147, 267, 197, 105, 337, 29, 417, 326, 226, 90, 142, 306, 116, 456, 300, 404, 184], #[771, 533, 705, 553, 582, 650, 562, 780, 912, 864, 676, 600, 15, 163, 83, 389, 305, 329, 101, 153, 294, 450, 282, 150, 106, 340, 424, 204, 60, 240], #[547, 525, 897, 593, 646, 786, 586, 564, 808, 736, 836, 664, 23, 323, 139, 293, 105, 177, 197, 281, 102, 418, 58, 270, 210, 172, 368, 404, 92, 456], #[579, 533, 801, 649, 550, 898, 538, 708, 848, 616, 780, 688, 15, 275, 163, 101, 329, 209, 389, 57, 326, 202, 114, 150, 298, 92, 480, 308, 172, 408], #[547, 533, 833, 649, 774, 706, 538, 676, 624, 808, 588, 912, 135, 75, 275, 101, 57, 417, 269, 209, 46, 354, 178, 86, 394, 308, 232, 452, 156, 344], #[531, 773, 553, 705, 550, 650, 834, 660, 792, 624, 588, 928, 15, 99, 387, 85, 153, 305, 165, 329, 278, 90, 178, 198, 298, 60, 464, 396, 356, 232], #[579, 773, 561, 649, 550, 538, 898, 588, 848, 736, 660, 808, 135, 275, 43, 101, 209, 329, 29, 417, 86, 202, 354, 270, 178, 452, 120, 308, 172, 408]],
  #[#[771, 549, 705, 537, 582, 650, 562, 780, 928, 848, 660, 616, 15, 147, 99, 389, 305, 329, 85, 169, 278, 450, 298, 166, 90, 356, 408, 204, 60, 240], #[771, 581, 561, 649, 534, 554, 706, 780, 864, 912, 676, 600, 39, 147, 75, 389, 297, 337, 29, 225, 326, 418, 282, 142, 114, 308, 456, 108, 212, 184], #[643, 525, 801, 593, 550, 834, 538, 708, 904, 688, 788, 616, 71, 275, 43, 389, 153, 225, 53, 329, 150, 418, 202, 270, 114, 172, 464, 356, 92, 312], #[523, 645, 593, 801, 582, 562, 898, 556, 664, 840, 788, 736, 23, 323, 163, 269, 57, 201, 101, 401, 142, 282, 106, 294, 210, 92, 424, 180, 452, 368], #[531, 549, 833, 649, 774, 586, 674, 540, 624, 912, 708, 808, 135, 99, 267, 277, 209, 57, 77, 417, 86, 154, 306, 46, 450, 180, 344, 356, 396, 232], #[643, 533, 833, 553, 582, 802, 538, 676, 912, 712, 780, 624, 39, 267, 83, 389, 153, 225, 77, 305, 142, 450, 178, 278, 106, 212, 424, 356, 60, 344], #[547, 645, 593, 777, 582, 538, 898, 556, 688, 864, 788, 712, 23, 323, 139, 293, 57, 225, 77, 401, 166, 306, 106, 270, 210, 116, 424, 156, 452, 344], #[643, 549, 777, 593, 526, 834, 562, 708, 928, 664, 788, 616, 71, 275, 43, 389, 177, 201, 29, 353, 150, 394, 226, 294, 90, 172, 464, 332, 116, 312]],
  #[#[579, 525, 801, 657, 550, 898, 538, 708, 840, 624, 788, 680, 23, 267, 163, 101, 337, 201, 389, 57, 326, 210, 106, 142, 306, 92, 480, 300, 180, 408], #[523, 581, 801, 657, 550, 786, 706, 540, 840, 680, 900, 624, 23, 387, 99, 269, 201, 57, 165, 337, 142, 298, 90, 326, 178, 108, 408, 308, 212, 480], #[531, 773, 705, 553, 582, 650, 802, 540, 912, 624, 676, 840, 135, 99, 267, 53, 153, 337, 77, 417, 278, 178, 90, 46, 450, 212, 312, 396, 356, 232], #[547, 581, 537, 897, 534, 650, 834, 676, 616, 816, 780, 720, 263, 75, 147, 53, 297, 225, 141, 337, 46, 418, 114, 198, 282, 356, 184, 92, 404, 456], #[547, 773, 705, 537, 582, 650, 786, 556, 928, 624, 660, 840, 23, 387, 75, 101, 177, 297, 141, 337, 166, 58, 354, 270, 210, 308, 232, 452, 92, 408], #[531, 645, 553, 833, 526, 802, 706, 788, 688, 600, 612, 904, 263, 99, 139, 53, 209, 281, 77, 417, 86, 58, 402, 166, 330, 156, 368, 300, 452, 232], #[547, 773, 593, 649, 582, 538, 898, 556, 816, 736, 660, 840, 15, 147, 323, 53, 417, 105, 197, 281, 166, 114, 298, 278, 202, 356, 184, 92, 396, 464], #[547, 773, 649, 593, 646, 538, 834, 564, 808, 736, 588, 912, 71, 267, 147, 165, 105, 305, 29, 449, 46, 114, 418, 278, 202, 356, 184, 396, 212, 344]],
  #[#[531, 525, 705, 801, 582, 898, 554, 788, 664, 624, 676, 840, 39, 139, 323, 85, 177, 281, 389, 105, 150, 306, 90, 270, 226, 60, 464, 204, 356, 424], #[531, 549, 705, 777, 646, 834, 554, 788, 624, 664, 588, 928, 263, 75, 163, 85, 57, 401, 141, 353, 30, 210, 306, 102, 394, 180, 344, 452, 300, 232], #[771, 533, 649, 609, 646, 586, 562, 836, 792, 928, 556, 720, 15, 163, 83, 293, 329, 401, 197, 57, 278, 298, 450, 102, 154, 396, 368, 92, 180, 232], #[523, 549, 897, 593, 646, 834, 562, 588, 808, 664, 788, 736, 263, 147, 99, 29, 329, 169, 197, 305, 46, 282, 202, 86, 418, 396, 120, 356, 180, 464], #[531, 581, 801, 649, 774, 554, 706, 540, 624, 912, 676, 840, 15, 163, 323, 53, 209, 281, 389, 105, 150, 306, 90, 102, 394, 340, 184, 300, 204, 480], #[531, 645, 609, 777, 550, 586, 898, 540, 720, 816, 836, 680, 15, 323, 163, 85, 401, 57, 293, 201, 278, 114, 154, 198, 298, 180, 344, 108, 396, 480], #[531, 525, 705, 801, 646, 834, 554, 788, 600, 688, 612, 904, 71, 163, 267, 53, 337, 153, 389, 105, 30, 114, 402, 294, 202, 212, 312, 332, 172, 480], #[579, 773, 553, 657, 550, 650, 786, 708, 840, 624, 540, 928, 15, 51, 387, 85, 201, 353, 165, 281, 326, 90, 226, 150, 298, 108, 464, 396, 308, 184]]
]

private def parData : Array (Array Nat) := #[
  #[0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 36],
  #[37, 38, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 65, 66, 67, 68, 69, 72, 73, 74, 78, 80],
  #[82, 85, 86, 87, 92, 93, 96, 98, 100, 101, 102, 103, 104, 106, 107, 108, 109, 111, 113, 114, 116, 117, 118, 121, 122, 123, 124, 125, 126, 127, 128, 129],
  #[130, 131, 133, 135, 136, 139, 140, 141, 143, 144, 145, 146, 149, 152, 153, 154, 155, 156, 157, 160, 163, 164, 168, 172, 175, 176, 179, 180, 181, 182, 185, 188],
  #[189, 191, 197, 200, 212, 213, 214, 226, 229, 233, 234, 235, 236, 248, 272, 273]
]

private def moveData : Array (Array (Array Nat)) := #[
  #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[26, 2, 24, 27, 5, 29, 18, 8, 16, 20, 10, 13, 11, 28, 14, 9, 15, 22, 4, 19, 7, 21, 17, 3, 23, 0, 25, 6, 1, 12], #[0, 9, 7, 8, 17, 15, 16, 21, 20, 22, 25, 26, 2, 1, 3, 4, 6, 5, 11, 10, 14, 12, 13, 18, 19, 24, 23, 27, 29, 28], #[29, 11, 25, 14, 9, 18, 24, 2, 27, 21, 4, 17, 6, 28, 16, 8, 23, 19, 1, 22, 10, 13, 26, 3, 20, 5, 15, 7, 0, 12], #[0, 7, 8, 9, 16, 17, 15, 22, 20, 21, 26, 25, 3, 1, 2, 5, 6, 4, 11, 10, 14, 13, 12, 18, 19, 23, 24, 27, 29, 28], #[26, 3, 24, 28, 9, 20, 16, 10, 13, 29, 6, 18, 7, 22, 17, 5, 19, 27, 11, 12, 8, 21, 15, 0, 25, 2, 23, 4, 1, 14], #[3, 11, 7, 5, 18, 16, 14, 29, 26, 23, 22, 27, 2, 0, 1, 9, 6, 10, 4, 8, 13, 15, 19, 17, 12, 28, 21, 25, 24, 20], #[29, 8, 27, 13, 10, 24, 16, 5, 26, 18, 2, 20, 6, 19, 25, 11, 17, 23, 1, 22, 3, 28, 21, 9, 12, 7, 14, 4, 0, 15]],
  #[#[1, 11, 6, 8, 19, 13, 17, 27, 23, 25, 22, 29, 2, 0, 3, 4, 7, 10, 9, 5, 15, 12, 18, 14, 16, 28, 20, 24, 26, 21], #[29, 2, 24, 25, 11, 22, 18, 9, 13, 28, 4, 17, 5, 27, 16, 10, 21, 19, 8, 12, 3, 23, 26, 7, 14, 6, 15, 0, 1, 20], #[3, 11, 5, 7, 14, 18, 17, 28, 29, 21, 26, 23, 2, 0, 1, 9, 10, 6, 4, 8, 19, 16, 12, 15, 13, 24, 25, 27, 22, 20], #[19, 9, 24, 28, 6, 29, 25, 3, 16, 12, 10, 21, 11, 27, 22, 2, 15, 14, 4, 26, 1, 13, 17, 8, 23, 0, 18, 5, 7, 20], #[3, 5, 7, 11, 16, 18, 14, 29, 23, 26, 27, 22, 2, 1, 0, 10, 6, 9, 8, 4, 19, 15, 13, 12, 17, 21, 28, 25, 24, 20], #[25, 9, 17, 22, 8, 16, 21, 7, 15, 20, 0, 26, 2, 24, 29, 4, 18, 28, 11, 13, 10, 12, 27, 5, 19, 1, 23, 3, 6, 14], #[2, 5, 10, 8, 18, 16, 13, 26, 24, 27, 29, 20, 3, 1, 0, 11, 9, 4, 7, 6, 14, 19, 15, 17, 12, 28, 22, 21, 23, 25], #[29, 11, 25, 14, 8, 23, 19, 6, 28, 16, 1, 22, 2, 27, 21, 9, 18, 24, 4, 17, 10, 13, 26, 5, 15, 3, 20, 7, 0, 12]],
  #[#[1, 11, 6, 8, 14, 16, 19, 25, 28, 23, 29, 22, 2, 3, 0, 4, 10, 7, 9, 5, 18, 15, 12, 17, 13, 27, 20, 24, 21, 26], #[29, 11, 25, 14, 8, 23, 19, 6, 28, 16, 1, 22, 2, 27, 21, 9, 18, 24, 4, 17, 10, 13, 26, 5, 15, 3, 20, 7, 0, 12], #[0, 9, 7, 8, 15, 17, 16, 22, 21, 20, 26, 25, 2, 3, 1, 4, 5, 6, 11, 10, 14, 13, 12, 19, 18, 24, 23, 28, 27, 29], #[22, 8, 25, 16, 7, 17, 26, 0, 21, 20, 9, 15, 11, 28, 19, 6, 14, 23, 1, 29, 5, 24, 12, 3, 27, 4, 13, 2, 10, 18], #[19, 9, 28, 24, 11, 27, 22, 2, 15, 14, 4, 26, 6, 25, 29, 3, 12, 16, 10, 21, 1, 13, 17, 8, 23, 0, 18, 7, 5, 20], #[3, 5, 7, 11, 18, 17, 14, 29, 21, 28, 26, 23, 2, 0, 1, 10, 9, 6, 8, 4, 16, 19, 12, 13, 15, 24, 25, 20, 27, 22], #[29, 2, 21, 27, 9, 24, 18, 11, 14, 25, 4, 17, 10, 13, 26, 8, 23, 19, 5, 15, 6, 28, 16, 3, 20, 1, 22, 0, 7, 12], #[0, 9, 8, 7, 16, 15, 17, 20, 21, 22, 26, 25, 3, 2, 1, 6, 5, 4, 10, 11, 13, 12, 14, 18, 19, 24, 23, 29, 28, 27]],
  #[#[3, 11, 7, 5, 17, 18, 14, 29, 28, 21, 23, 26, 1, 0, 2, 6, 10, 9, 8, 4, 19, 12, 16, 13, 15, 25, 24, 27, 22, 20], #[27, 5, 19, 26, 11, 17, 24, 7, 12, 28, 3, 22, 2, 29, 21, 10, 15, 23, 8, 13, 4, 18, 25, 9, 14, 1, 20, 0, 6, 16], #[21, 7, 17, 26, 3, 29, 28, 5, 23, 14, 11, 18, 9, 25, 16, 0, 22, 20, 8, 15, 6, 24, 12, 10, 19, 4, 13, 1, 2, 27], #[2, 9, 11, 4, 17, 18, 13, 25, 29, 24, 22, 28, 0, 3, 1, 8, 5, 10, 7, 6, 16, 12, 19, 15, 14, 21, 27, 26, 20, 23], #[0, 8, 9, 7, 17, 15, 16, 20, 21, 22, 26, 25, 1, 3, 2, 6, 5, 4, 11, 10, 14, 13, 12, 19, 18, 24, 23, 28, 27, 29], #[28, 9, 29, 13, 11, 24, 17, 4, 25, 18, 2, 22, 6, 19, 26, 10, 15, 23, 3, 21, 1, 27, 20, 8, 14, 7, 12, 5, 0, 16], #[2, 11, 4, 9, 18, 13, 17, 29, 24, 25, 22, 28, 3, 0, 1, 5, 8, 10, 7, 6, 16, 12, 19, 14, 15, 27, 21, 23, 26, 20], #[29, 10, 26, 13, 8, 19, 23, 2, 27, 21, 5, 15, 6, 28, 16, 9, 24, 18, 3, 20, 11, 14, 25, 1, 22, 4, 17, 7, 0, 12]],
  #[#[2, 9, 4, 11, 18, 14, 17, 29, 21, 27, 24, 25, 3, 0, 1, 10, 5, 8, 6, 7, 13, 19, 15, 16, 12, 26, 23, 20, 28, 22], #[27, 8, 29, 13, 11, 19, 22, 1, 25, 23, 6, 17, 2, 24, 26, 10, 20, 18, 5, 16, 4, 28, 15, 9, 14, 7, 12, 3, 0, 21], #[26, 3, 28, 24, 7, 22, 17, 5, 19, 27, 11, 12, 9, 16, 20, 10, 29, 13, 6, 18, 8, 21, 15, 0, 25, 2, 23, 1, 4, 14], #[0, 8, 7, 9, 16, 15, 17, 21, 20, 22, 25, 26, 2, 1, 3, 5, 4, 6, 10, 11, 12, 13, 14, 19, 18, 24, 23, 27, 29, 28], #[19, 6, 28, 26, 10, 29, 21, 3, 13, 15, 9, 23, 8, 24, 27, 1, 17, 14, 11, 20, 2, 16, 12, 5, 25, 0, 18, 4, 7, 22], #[2, 8, 10, 5, 16, 18, 13, 26, 27, 24, 20, 29, 0, 1, 3, 9, 4, 11, 7, 6, 15, 14, 19, 17, 12, 22, 28, 25, 21, 23], #[1, 6, 8, 11, 16, 19, 14, 28, 23, 25, 29, 22, 3, 2, 0, 10, 4, 7, 9, 5, 18, 15, 12, 13, 17, 20, 27, 26, 24, 21], #[29, 5, 27, 16, 11, 18, 22, 3, 23, 26, 7, 14, 2, 25, 24, 10, 21, 19, 8, 12, 9, 28, 13, 4, 17, 6, 15, 1, 0, 20]],
  #[#[3, 9, 6, 10, 13, 19, 15, 29, 26, 23, 28, 21, 2, 1, 0, 11, 7, 5, 4, 8, 18, 14, 16, 17, 12, 22, 27, 24, 25, 20], #[25, 8, 21, 16, 9, 22, 17, 7, 20, 15, 0, 26, 2, 24, 29, 10, 12, 27, 5, 19, 4, 18, 28, 11, 13, 1, 23, 6, 3, 14], #[3, 10, 6, 9, 13, 16, 18, 26, 28, 24, 29, 20, 2, 1, 0, 5, 11, 7, 8, 4, 19, 17, 12, 15, 14, 27, 22, 23, 21, 25], #[24, 9, 19, 28, 2, 27, 26, 4, 22, 14, 11, 15, 10, 29, 16, 6, 21, 12, 3, 25, 5, 13, 20, 8, 18, 0, 23, 1, 7, 17], #[26, 9, 22, 15, 8, 20, 16, 7, 21, 17, 0, 25, 2, 24, 27, 11, 14, 28, 4, 19, 5, 18, 29, 10, 13, 3, 23, 6, 1, 12], #[3, 10, 6, 9, 13, 16, 18, 26, 28, 24, 29, 20, 2, 1, 0, 5, 11, 7, 8, 4, 19, 17, 12, 15, 14, 27, 22, 23, 21, 25], #[26, 11, 27, 14, 8, 20, 17, 6, 28, 19, 1, 24, 7, 16, 22, 3, 23, 29, 5, 18, 9, 15, 21, 0, 25, 10, 13, 4, 2, 12], #[1, 6, 11, 8, 19, 17, 13, 25, 23, 27, 29, 22, 3, 2, 0, 10, 7, 4, 9, 5, 12, 18, 15, 16, 14, 28, 20, 21, 24, 26]],
  #[#[26, 11, 14, 28, 5, 18, 29, 7, 17, 21, 3, 23, 2, 24, 27, 9, 15, 22, 4, 19, 8, 16, 20, 10, 13, 0, 25, 1, 6, 12], #[3, 10, 9, 6, 16, 19, 12, 29, 28, 21, 24, 25, 2, 0, 1, 5, 11, 7, 8, 4, 18, 14, 17, 13, 15, 26, 23, 27, 20, 22], #[29, 2, 25, 24, 10, 21, 19, 5, 16, 27, 8, 12, 9, 28, 13, 11, 22, 18, 4, 17, 3, 26, 23, 6, 15, 7, 14, 0, 1, 20], #[29, 6, 19, 25, 11, 17, 23, 8, 13, 27, 1, 22, 3, 28, 21, 10, 16, 24, 9, 12, 5, 18, 26, 7, 14, 2, 20, 0, 4, 15], #[0, 8, 9, 7, 16, 15, 17, 20, 22, 21, 26, 25, 2, 3, 1, 5, 4, 6, 10, 11, 13, 14, 12, 18, 19, 24, 23, 27, 29, 28], #[24, 2, 25, 29, 8, 27, 19, 5, 12, 21, 10, 16, 11, 28, 17, 4, 13, 22, 9, 18, 6, 20, 14, 1, 26, 0, 23, 7, 3, 15], #[2, 5, 8, 10, 16, 19, 12, 29, 24, 25, 27, 21, 3, 1, 0, 11, 4, 9, 7, 6, 18, 17, 13, 14, 15, 22, 28, 26, 23, 20], #[29, 10, 19, 21, 2, 24, 25, 5, 27, 16, 8, 12, 9, 28, 13, 3, 26, 23, 6, 15, 11, 22, 18, 4, 17, 7, 14, 1, 0, 20]],
  #[#[1, 8, 11, 6, 17, 19, 13, 25, 27, 23, 22, 29, 0, 2, 3, 7, 4, 10, 9, 5, 15, 12, 18, 16, 14, 20, 28, 26, 21, 24], #[19, 6, 26, 28, 8, 27, 24, 1, 14, 17, 11, 20, 10, 29, 21, 3, 13, 15, 9, 23, 2, 16, 12, 5, 25, 0, 18, 7, 4, 22], #[2, 11, 4, 9, 18, 13, 17, 29, 24, 25, 22, 28, 3, 0, 1, 5, 8, 10, 7, 6, 16, 12, 19, 14, 15, 27, 21, 23, 26, 20], #[26, 11, 14, 27, 6, 19, 28, 8, 17, 20, 1, 24, 3, 23, 29, 7, 16, 22, 5, 18, 9, 15, 21, 10, 13, 0, 25, 2, 4, 12], #[0, 8, 9, 7, 16, 15, 17, 20, 22, 21, 26, 25, 2, 3, 1, 5, 4, 6, 10, 11, 13, 14, 12, 18, 19, 24, 23, 27, 29, 28], #[29, 10, 26, 13, 9, 24, 18, 6, 28, 16, 3, 20, 2, 27, 21, 8, 19, 23, 5, 15, 11, 14, 25, 4, 17, 1, 22, 7, 0, 12], #[24, 11, 17, 28, 2, 25, 29, 4, 22, 13, 9, 18, 8, 19, 27, 6, 20, 14, 1, 26, 5, 21, 12, 10, 16, 0, 23, 7, 3, 15], #[27, 2, 26, 24, 11, 22, 19, 4, 15, 28, 9, 14, 8, 29, 13, 10, 20, 18, 5, 16, 1, 25, 23, 6, 17, 7, 12, 0, 3, 21]],
  #[#[27, 5, 19, 26, 2, 29, 21, 10, 23, 15, 8, 13, 11, 17, 24, 7, 28, 12, 3, 22, 4, 25, 18, 9, 14, 1, 20, 6, 0, 16], #[2, 9, 4, 11, 13, 18, 17, 29, 25, 24, 28, 22, 3, 1, 0, 10, 8, 5, 6, 7, 19, 12, 16, 15, 14, 21, 27, 23, 26, 20], #[22, 11, 18, 29, 7, 16, 26, 5, 14, 23, 3, 27, 9, 17, 25, 4, 13, 24, 2, 28, 0, 21, 20, 8, 15, 6, 12, 1, 10, 19], #[2, 10, 8, 5, 16, 13, 18, 24, 27, 26, 29, 20, 3, 1, 0, 9, 11, 4, 6, 7, 19, 14, 15, 12, 17, 28, 22, 25, 21, 23], #[17, 7, 26, 21, 11, 29, 23, 3, 18, 14, 5, 28, 8, 22, 25, 0, 16, 15, 9, 20, 1, 13, 19, 6, 27, 2, 12, 10, 4, 24], #[2, 11, 4, 9, 14, 18, 17, 29, 27, 21, 25, 24, 1, 0, 3, 8, 10, 5, 6, 7, 19, 15, 13, 16, 12, 23, 26, 28, 22, 20], #[29, 6, 16, 28, 9, 18, 24, 10, 13, 26, 3, 20, 11, 14, 25, 8, 19, 23, 1, 22, 2, 27, 21, 4, 17, 5, 15, 0, 7, 12], #[25, 2, 29, 24, 9, 22, 17, 4, 18, 28, 11, 13, 8, 16, 21, 10, 27, 12, 5, 19, 7, 20, 15, 0, 26, 1, 23, 3, 6, 14]],
  #[#[26, 11, 27, 14, 8, 20, 17, 6, 28, 19, 1, 24, 7, 16, 22, 3, 23, 29, 5, 18, 9, 15, 21, 0, 25, 10, 13, 4, 2, 12], #[0, 7, 9, 8, 17, 16, 15, 22, 20, 21, 26, 25, 3, 2, 1, 5, 6, 4, 11, 10, 12, 13, 14, 19, 18, 24, 23, 28, 27, 29], #[22, 7, 26, 17, 8, 16, 25, 0, 20, 21, 9, 15, 11, 28, 19, 5, 24, 12, 3, 27, 6, 14, 23, 1, 29, 4, 13, 10, 2, 18], #[2, 9, 4, 11, 18, 14, 17, 29, 21, 27, 24, 25, 3, 0, 1, 10, 5, 8, 6, 7, 13, 19, 15, 16, 12, 26, 23, 20, 28, 22], #[29, 10, 26, 13, 8, 19, 23, 2, 27, 21, 5, 15, 6, 28, 16, 9, 24, 18, 3, 20, 11, 14, 25, 1, 22, 4, 17, 7, 0, 12], #[21, 3, 28, 29, 9, 25, 16, 6, 12, 24, 10, 19, 7, 26, 17, 5, 23, 14, 11, 18, 0, 20, 22, 8, 15, 4, 13, 1, 2, 27], #[2, 9, 11, 4, 19, 14, 15, 24, 26, 27, 28, 22, 3, 1, 0, 10, 5, 8, 6, 7, 16, 18, 13, 12, 17, 29, 20, 21, 25, 23], #[22, 7, 26, 16, 11, 29, 18, 5, 23, 14, 3, 27, 9, 17, 25, 0, 21, 20, 8, 15, 4, 13, 24, 2, 28, 6, 12, 10, 1, 19]],
  #[#[3, 11, 5, 7, 14, 18, 17, 28, 29, 21, 26, 23, 2, 0, 1, 9, 10, 6, 4, 8, 19, 16, 12, 15, 13, 24, 25, 27, 22, 20], #[0, 7, 9, 8, 17, 16, 15, 22, 20, 21, 26, 25, 3, 2, 1, 5, 6, 4, 11, 10, 12, 13, 14, 19, 18, 24, 23, 28, 27, 29], #[1, 11, 8, 6, 17, 13, 19, 23, 27, 25, 29, 22, 3, 2, 0, 7, 10, 4, 5, 9, 18, 12, 15, 14, 16, 28, 20, 26, 21, 24], #[24, 10, 16, 29, 9, 19, 28, 6, 12, 21, 3, 25, 2, 26, 27, 5, 13, 20, 8, 18, 4, 14, 22, 11, 15, 0, 23, 1, 7, 17], #[22, 7, 26, 16, 11, 29, 18, 5, 23, 14, 3, 27, 9, 17, 25, 0, 21, 20, 8, 15, 4, 13, 24, 2, 28, 6, 12, 10, 1, 19], #[2, 8, 5, 10, 16, 12, 19, 25, 24, 29, 21, 27, 0, 3, 1, 9, 4, 11, 7, 6, 17, 13, 18, 15, 14, 22, 28, 20, 26, 23], #[26, 7, 22, 17, 8, 21, 15, 9, 20, 16, 0, 25, 5, 19, 27, 3, 24, 28, 11, 12, 10, 13, 29, 2, 23, 6, 18, 4, 1, 14], #[2, 11, 4, 9, 14, 15, 19, 26, 27, 24, 28, 22, 3, 1, 0, 5, 10, 8, 7, 6, 18, 16, 13, 17, 12, 29, 20, 23, 21, 25]],
  #[#[26, 6, 19, 28, 3, 29, 23, 9, 21, 15, 10, 13, 11, 27, 14, 8, 20, 17, 1, 24, 7, 16, 22, 5, 18, 0, 25, 2, 4, 12], #[0, 8, 9, 7, 17, 15, 16, 20, 21, 22, 26, 25, 1, 3, 2, 6, 5, 4, 11, 10, 14, 13, 12, 19, 18, 24, 23, 28, 27, 29], #[26, 9, 15, 21, 7, 16, 22, 8, 17, 20, 0, 25, 3, 23, 29, 6, 19, 28, 10, 13, 11, 14, 27, 5, 18, 1, 24, 2, 4, 12], #[1, 8, 11, 6, 19, 14, 16, 23, 25, 28, 29, 22, 2, 3, 0, 10, 4, 7, 5, 9, 15, 18, 12, 13, 17, 27, 20, 21, 26, 24], #[26, 3, 28, 24, 7, 22, 17, 5, 19, 27, 11, 12, 9, 16, 20, 10, 29, 13, 6, 18, 8, 21, 15, 0, 25, 2, 23, 1, 4, 14], #[0, 8, 9, 7, 16, 17, 15, 22, 21, 20, 25, 26, 1, 2, 3, 6, 4, 5, 11, 10, 14, 12, 13, 19, 18, 23, 24, 29, 28, 27], #[26, 9, 15, 22, 2, 27, 24, 11, 28, 14, 4, 19, 8, 20, 16, 7, 21, 17, 0, 25, 5, 18, 29, 10, 13, 3, 23, 1, 6, 12], #[0, 7, 8, 9, 17, 16, 15, 21, 20, 22, 26, 25, 3, 2, 1, 5, 4, 6, 11, 10, 14, 13, 12, 18, 19, 23, 24, 29, 28, 27]],
  #[#[16, 5, 27, 29, 8, 25, 21, 2, 12, 19, 10, 24, 7, 26, 22, 3, 18, 14, 11, 23, 0, 15, 17, 9, 20, 1, 13, 4, 6, 28], #[2, 9, 11, 4, 19, 14, 15, 24, 26, 27, 28, 22, 3, 1, 0, 10, 5, 8, 6, 7, 16, 18, 13, 12, 17, 29, 20, 21, 25, 23], #[3, 9, 6, 10, 16, 13, 18, 26, 24, 28, 20, 29, 0, 1, 2, 7, 5, 11, 8, 4, 17, 12, 19, 15, 14, 22, 27, 21, 25, 23], #[3, 6, 9, 10, 19, 16, 12, 29, 21, 28, 25, 24, 1, 0, 2, 11, 7, 5, 8, 4, 17, 18, 14, 13, 15, 23, 26, 22, 27, 20], #[29, 2, 21, 27, 8, 23, 19, 10, 13, 26, 5, 15, 11, 14, 25, 9, 24, 18, 4, 17, 6, 28, 16, 1, 22, 3, 20, 0, 7, 12], #[3, 10, 6, 9, 19, 13, 15, 29, 23, 26, 21, 28, 2, 0, 1, 5, 7, 11, 8, 4, 16, 14, 18, 12, 17, 27, 22, 24, 25, 20], #[29, 11, 14, 25, 2, 21, 27, 9, 24, 18, 4, 17, 8, 23, 19, 6, 28, 16, 1, 22, 10, 13, 26, 5, 15, 3, 20, 0, 7, 12], #[1, 8, 11, 6, 17, 14, 19, 20, 27, 28, 26, 24, 0, 3, 2, 7, 10, 4, 9, 5, 15, 18, 12, 16, 13, 25, 23, 22, 21, 29]],
  #[#[3, 10, 9, 6, 16, 19, 12, 29, 28, 21, 24, 25, 2, 0, 1, 5, 11, 7, 8, 4, 18, 14, 17, 13, 15, 26, 23, 27, 20, 22], #[19, 10, 21, 29, 6, 26, 28, 3, 15, 13, 9, 23, 8, 24, 27, 2, 16, 12, 5, 25, 1, 17, 14, 11, 20, 0, 18, 7, 4, 22], #[3, 11, 7, 5, 17, 18, 14, 29, 28, 21, 23, 26, 1, 0, 2, 6, 10, 9, 8, 4, 19, 12, 16, 13, 15, 25, 24, 27, 22, 20], #[26, 7, 21, 17, 5, 29, 18, 11, 28, 14, 3, 23, 8, 16, 20, 9, 15, 22, 0, 25, 2, 24, 27, 10, 13, 4, 19, 6, 1, 12], #[3, 11, 7, 5, 18, 16, 14, 29, 26, 23, 22, 27, 2, 0, 1, 9, 6, 10, 4, 8, 13, 15, 19, 17, 12, 28, 21, 25, 24, 20], #[29, 3, 28, 21, 11, 23, 17, 5, 18, 26, 7, 14, 6, 25, 19, 10, 16, 24, 9, 12, 8, 27, 13, 1, 22, 2, 20, 4, 0, 15], #[0, 8, 7, 9, 15, 17, 16, 21, 22, 20, 26, 25, 2, 3, 1, 5, 6, 4, 10, 11, 13, 12, 14, 19, 18, 23, 24, 27, 29, 28], #[17, 11, 24, 27, 9, 21, 25, 2, 14, 18, 4, 29, 7, 22, 26, 3, 12, 19, 5, 28, 0, 15, 16, 8, 20, 1, 13, 6, 10, 23]],
  #[#[3, 5, 7, 11, 18, 17, 14, 29, 21, 28, 26, 23, 2, 0, 1, 10, 9, 6, 8, 4, 16, 19, 12, 13, 15, 24, 25, 20, 27, 22], #[26, 6, 28, 19, 9, 15, 21, 3, 23, 29, 10, 13, 8, 20, 17, 11, 27, 14, 1, 24, 7, 16, 22, 0, 25, 5, 18, 4, 2, 12], #[0, 8, 9, 7, 16, 17, 15, 22, 21, 20, 25, 26, 1, 2, 3, 6, 4, 5, 11, 10, 14, 12, 13, 19, 18, 23, 24, 29, 28, 27], #[29, 2, 21, 27, 9, 24, 18, 11, 14, 25, 4, 17, 10, 13, 26, 8, 23, 19, 5, 15, 6, 28, 16, 3, 20, 1, 22, 0, 7, 12], #[2, 8, 5, 10, 13, 18, 16, 27, 26, 24, 29, 20, 1, 3, 0, 11, 9, 4, 6, 7, 19, 14, 15, 17, 12, 22, 28, 23, 25, 21], #[27, 11, 24, 17, 5, 26, 19, 7, 28, 12, 3, 22, 2, 29, 21, 4, 18, 25, 9, 14, 10, 15, 23, 8, 13, 1, 20, 6, 0, 16], #[26, 11, 14, 27, 3, 23, 29, 7, 22, 16, 5, 18, 6, 19, 28, 8, 20, 17, 1, 24, 9, 21, 15, 10, 13, 0, 25, 4, 2, 12], #[25, 6, 19, 29, 9, 16, 21, 10, 12, 28, 3, 24, 8, 17, 22, 1, 23, 27, 11, 13, 7, 15, 20, 0, 26, 4, 18, 2, 5, 14]],
  #[#[0, 9, 8, 7, 16, 15, 17, 20, 21, 22, 26, 25, 3, 2, 1, 6, 5, 4, 10, 11, 13, 12, 14, 18, 19, 24, 23, 29, 28, 27], #[26, 9, 21, 15, 6, 19, 28, 3, 29, 23, 10, 13, 8, 20, 17, 7, 16, 22, 0, 25, 11, 27, 14, 1, 24, 5, 18, 2, 4, 12], #[2, 10, 5, 8, 13, 19, 15, 29, 27, 21, 26, 23, 3, 0, 1, 9, 11, 4, 6, 7, 18, 17, 14, 16, 12, 24, 25, 28, 20, 22], #[28, 6, 26, 19, 11, 17, 24, 1, 20, 27, 8, 14, 9, 29, 13, 10, 15, 23, 3, 21, 4, 25, 18, 2, 22, 7, 12, 0, 5, 16], #[2, 9, 4, 11, 15, 14, 19, 26, 24, 27, 22, 28, 0, 1, 3, 8, 5, 10, 7, 6, 16, 13, 18, 17, 12, 20, 29, 21, 25, 23], #[21, 8, 26, 15, 9, 17, 25, 0, 22, 20, 7, 16, 2, 27, 29, 5, 23, 13, 10, 19, 4, 24, 14, 11, 18, 6, 12, 3, 1, 28], #[3, 10, 6, 9, 19, 13, 15, 29, 23, 26, 21, 28, 2, 0, 1, 5, 7, 11, 8, 4, 16, 14, 18, 12, 17, 27, 22, 24, 25, 20], #[26, 8, 15, 21, 7, 17, 22, 9, 16, 20, 0, 25, 5, 19, 27, 10, 13, 29, 2, 23, 3, 24, 28, 11, 12, 6, 18, 1, 4, 14]],
  #[#[2, 10, 8, 5, 16, 13, 18, 24, 27, 26, 29, 20, 3, 1, 0, 9, 11, 4, 6, 7, 19, 14, 15, 12, 17, 28, 22, 25, 21, 23], #[2, 5, 8, 10, 19, 15, 13, 27, 21, 29, 26, 23, 3, 0, 1, 11, 9, 4, 7, 6, 17, 18, 14, 12, 16, 24, 25, 22, 28, 20], #[1, 8, 11, 6, 17, 14, 19, 20, 27, 28, 26, 24, 0, 3, 2, 7, 10, 4, 9, 5, 15, 18, 12, 16, 13, 25, 23, 22, 21, 29], #[29, 3, 28, 21, 11, 23, 17, 5, 18, 26, 7, 14, 6, 25, 19, 10, 16, 24, 9, 12, 8, 27, 13, 1, 22, 2, 20, 4, 0, 15], #[27, 8, 13, 29, 2, 24, 26, 10, 20, 18, 5, 16, 11, 22, 19, 1, 23, 25, 6, 17, 4, 28, 15, 9, 14, 7, 12, 0, 3, 21], #[3, 7, 11, 5, 17, 19, 12, 26, 28, 24, 22, 27, 0, 1, 2, 9, 6, 10, 8, 4, 16, 13, 18, 15, 14, 20, 29, 25, 21, 23], #[29, 6, 16, 28, 9, 18, 24, 10, 13, 26, 3, 20, 11, 14, 25, 8, 19, 23, 1, 22, 2, 27, 21, 4, 17, 5, 15, 0, 7, 12], #[19, 11, 22, 27, 9, 24, 28, 2, 14, 15, 4, 26, 6, 25, 29, 1, 13, 17, 8, 23, 3, 12, 16, 10, 21, 0, 18, 5, 7, 20]],
  #[#[3, 7, 11, 5, 17, 14, 18, 21, 28, 29, 26, 23, 0, 2, 1, 9, 10, 6, 8, 4, 16, 19, 12, 15, 13, 25, 24, 22, 20, 27], #[3, 7, 11, 5, 17, 19, 12, 26, 28, 24, 22, 27, 0, 1, 2, 9, 6, 10, 8, 4, 16, 13, 18, 15, 14, 20, 29, 25, 21, 23], #[22, 9, 17, 25, 11, 18, 29, 4, 13, 24, 2, 28, 7, 16, 26, 0, 21, 20, 8, 15, 5, 14, 23, 3, 27, 6, 12, 1, 10, 19], #[2, 10, 8, 5, 19, 16, 12, 29, 25, 24, 21, 27, 3, 0, 1, 9, 4, 11, 6, 7, 13, 17, 18, 15, 14, 28, 22, 26, 23, 20], #[29, 9, 24, 18, 6, 28, 16, 10, 26, 13, 3, 20, 11, 14, 25, 2, 27, 21, 4, 17, 8, 19, 23, 1, 22, 5, 15, 7, 0, 12], #[29, 6, 16, 28, 8, 19, 23, 11, 14, 25, 1, 22, 10, 13, 26, 9, 18, 24, 3, 20, 2, 27, 21, 5, 15, 4, 17, 0, 7, 12], #[29, 11, 18, 22, 2, 25, 24, 9, 28, 13, 4, 17, 5, 27, 16, 3, 23, 26, 7, 14, 10, 21, 19, 8, 12, 6, 15, 1, 0, 20], #[1, 6, 8, 11, 19, 17, 14, 28, 20, 27, 26, 24, 3, 0, 2, 10, 7, 4, 9, 5, 15, 18, 12, 13, 16, 23, 25, 21, 29, 22]]
]

private def genData : Array Nat := #[7420153968, 8563721409]

private def linkData : Array Nat := #[17, 19, 24, 62, 69, 106, 136, 138]

private def lcData : Array (Array Nat) := #[
  #[0, 0, 1, 15, 1, 2, 15, 9, 0, 2, 25, 0, 1, 7, 5, 0, 19, 30, 16, 31, 0, 5, 2, 5, 32, 10, 18, 2, 4, 1, 0, 1],
  #[20, 9, 3, 2, 0, 6, 6, 12, 1, 5, 21, 6, 3, 11, 5, 4, 5, 1, 0, 8, 13, 1, 5, 0, 4, 18, 6, 0, 10, 0, 33, 0],
  #[0, 2, 16, 2, 1, 34, 19, 2, 2, 4, 1, 2, 0, 2, 0, 26, 0, 6, 4, 5, 14, 1, 12, 0, 0, 5, 8, 9, 3, 4, 7, 3],
  #[20, 8, 11, 6, 0, 14, 0, 7, 2, 1, 35, 5, 2, 1, 16, 5, 5, 2, 7, 2, 4, 5, 4, 2, 7, 1, 4, 0, 13, 10, 9, 17],
  #[4, 0, 13, 1, 6, 6, 10, 14, 36, 12, 37, 0, 1, 4, 8, 4]
]

private def colorsData : Array Nat := #[0, 0, 0, 0, 0, 0, 1, 2]

private def linkWit : Array (Array Nat) := #[
  #[372, 587, 156, 623, 654, 865, 0, 0],
  #[529, 403, 372, 555, 403, 620, 713, 837],
  #[185, 372, 403, 372, 372, 403, 835, 684],
  #[710, 468, 372, 713, 372, 499, 0, 684],
  #[741, 403, 372, 372, 713, 589, 496, 809],
  #[778, 620, 403, 586, 589, 372, 434, 372],
  #[0, 713, 777, 0, 496, 434, 372, 0],
  #[0, 837, 742, 742, 896, 372, 0, 372]
]

private def packingData : Array (Array Nat) := #[
  #[519, 585, 785, 673, 778, 658, 610, 652, 596, 804, 568, 960, 27, 291, 195, 45, 149, 325, 393, 113, 78, 54, 390, 170, 338, 284, 228, 216, 360, 432],
  #[523, 581, 561, 897, 550, 786, 706, 780, 600, 680, 660, 864, 263, 147, 99, 29, 201, 297, 165, 337, 142, 58, 330, 86, 418, 108, 408, 308, 452, 240],
  #[547, 645, 833, 537, 774, 594, 650, 564, 736, 808, 588, 912, 23, 75, 387, 101, 169, 305, 269, 209, 46, 354, 178, 198, 282, 420, 120, 340, 156, 456],
  #[531, 525, 705, 801, 582, 898, 554, 788, 664, 624, 676, 840, 39, 139, 323, 85, 177, 281, 389, 105, 150, 306, 90, 270, 226, 60, 464, 204, 356, 424],
  #[771, 533, 649, 609, 646, 586, 562, 836, 792, 928, 556, 720, 15, 163, 83, 293, 329, 401, 197, 57, 278, 298, 450, 102, 154, 396, 368, 92, 180, 232]
]

private lemma hasAnchor {S : Finset (Finset (Fin 10))} (hS : isSQS10 S) :
    ∃ ρ : Equiv.Perm (Fin 10), ∀ m ∈ S0Masks.toList, (maskToFinset m).image ρ ∈ S := by
  classical
  obtain ⟨p2₀, h29₀, h20₀, h21₀, hB012₀⟩ := ext_exists (hS) (a := 9) (b := 0) (c := 1) (by decide) (by decide) (by decide)
  have hlt4 : ({9, 0, 1, p2₀} : Finset (Fin 10)).card < (Finset.univ : Finset (Fin 10)).card := by
    calc ({9, 0, 1, p2₀} : Finset (Fin 10)).card ≤ 4 := by
          refine le_trans (Finset.card_insert_le _ _) ?_
          refine le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) ?_
          refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1) ?_
          simp
      _ < 10 := by decide
  obtain ⟨p3₀, _, hp3₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt4
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp3₀_not
  have hnot3₀ : ({9, 0, 1, p3₀} : Finset (Fin 10)) ∉ S := by
    intro hmem
    exact hp3₀_not.2.2.2 (ext_unique (hS) (a := 9) (b := 0) (c := 1) (by decide) (by decide) (by decide)
      hmem hB012₀ ⟨hp3₀_not.1, hp3₀_not.2.1, hp3₀_not.2.2.1⟩)
  obtain ⟨σ₀, ei₀, hei₀, _, _, _, _, hS0_emb⟩ :=
    sqs10_classify (hS) 9 0 1 p3₀ (by decide) (by decide) (by decide)
      hp3₀_not.1 hp3₀_not.2.1 hp3₀_not.2.2.1 hnot3₀
  let tau1 : Equiv.Perm (Fin 10) := Equiv.ofBijective tau1Fun (Finite.injective_iff_bijective.mp tau1_inj)
  let tau2 : Equiv.Perm (Fin 10) := Equiv.ofBijective tau2Fun (Finite.injective_iff_bijective.mp tau2_inj)
  have hnorm : ∃ ρ : Equiv.Perm (Fin 10), ∀ m ∈ S0Masks.toList, (maskToFinset m).image ρ ∈ S := by
    interval_cases ei₀
    · refine ⟨σ₀, fun m hm => ?_⟩
      obtain ⟨bi, hbi, rfl⟩ := List.getElem_of_mem hm
      have hbi' : bi < 30 := by simpa [S0Masks] using hbi
      have h := hS0_emb bi hbi'
      have hsz : bi < S0Masks.size := by simpa [S0Masks] using hbi'
      simpa [extBlock, Array.getD, hsz] using h
    · refine ⟨tau1.symm.trans σ₀, fun m hm => ?_⟩
      have hcont := (List.all_eq_true.mp tau1_maps_S1_to_S0) m hm
      rcases List.mem_map.mp (List.elem_iff.mp hcont) with ⟨m1, hm1, rfl⟩
      obtain ⟨bi, hbi, rfl⟩ := List.getElem_of_mem hm1
      have hbi' : bi < 30 := by simpa [S1Masks] using hbi
      have h := hS0_emb bi hbi'
      have hsz : bi < S1Masks.size := by simpa [S1Masks] using hbi'
      simp only [extBlock, Array.getD, hsz, ↓reduceDIte] at h
      rw [maskToFinset_applyFunMask]
      have hcomp : ((maskToFinset S1Masks.toList[bi]).image tau1Fun).image (tau1.symm.trans σ₀) =
          (maskToFinset S1Masks[bi]).image σ₀ := by
        ext z; simp [tau1]
      rw [hcomp]; exact h
    · refine ⟨tau2.symm.trans σ₀, fun m hm => ?_⟩
      have hcont := (List.all_eq_true.mp tau2_maps_S2_to_S0) m hm
      rcases List.mem_map.mp (List.elem_iff.mp hcont) with ⟨m2, hm2, rfl⟩
      obtain ⟨bi, hbi, rfl⟩ := List.getElem_of_mem hm2
      have hbi' : bi < 30 := by simpa [S2Masks] using hbi
      have h := hS0_emb bi hbi'
      have hsz : bi < S2Masks.size := by simpa [S2Masks] using hbi'
      simp only [extBlock, Array.getD, hsz, ↓reduceDIte] at h
      rw [maskToFinset_applyFunMask]
      have hcomp : ((maskToFinset S2Masks.toList[bi]).image tau2Fun).image (tau2.symm.trans σ₀) =
          (maskToFinset S2Masks[bi]).image σ₀ := by
        ext z; simp [tau2]
      rw [hcomp]; exact h
  obtain ⟨ρ, hρ⟩ := hnorm
  exact ⟨ρ, hρ⟩

private abbrev Block := Finset (Fin 10)
private abbrev Design := Finset Block
private def anchorB : Design := (S0Masks.toList.map maskToFinset).toFinset
private def ca (n : Nat) : Nat := (coData.getD (n / 32) #[]).getD (n % 32) 0
private def cp (k : Nat) : Nat := (paramData.getD (k / 32) #[]).getD (k % 32) 0
private def bmask (k j : Nat) : Nat := ((maskData.getD (k / 8) #[]).getD (k % 8) #[]).getD j 0
private def candB (k : Nat) : Design := ((List.range 30).map fun j => maskToFinset (bmask k j)).toFinset
private def rawParent (k : Nat) : Nat := (parData.getD (k / 32) #[]).getD (k % 32) 0
private def parent (k : Nat) : Nat := rawParent k / 2
private def gen (k : Nat) : Fin 2 := ⟨rawParent k % 2, Nat.mod_lt _ (by decide)⟩
private def genFun (g : Fin 2) (x : Fin 10) : Fin 10 :=
  ⟨genData.getD g.val 0 / (10 ^ x.val) % 10, Nat.mod_lt _ (by decide)⟩
private theorem genInj : ∀ g : Fin 2, Function.Injective (genFun g) := by decide
private noncomputable def genPerm (g : Fin 2) : Equiv.Perm (Fin 10) :=
  Equiv.ofBijective (genFun g) (Finite.injective_iff_bijective.mp (genInj g))
private theorem genAnchor : ∀ g : Fin 2,
    S0Masks.toList.all (fun m => S0Masks.toList.contains (applyFunMask (genFun g) m)) = true := by decide
private def mw (k j : Nat) : Nat := ((moveData.getD (k / 8) #[]).getD (k % 8) #[]).getD j 0
private def linkAt (i : Nat) : Nat := linkData.getD i 999
private def color (i : Nat) : Nat := colorsData.getD i 999
private def lcode (k : Nat) : Nat := (lcData.getD (k / 32) #[]).getD (k % 32) 0
private def witness (i j : Nat) : Nat := (linkWit.getD i #[]).getD j 0

private def checkCover (n : Nat) : Bool :=
  if n ≥ 2160 then true else
  let v := ca n
  if v < 30 then S0Masks.toList.contains (permImg (n / 3) (extBlock (n % 3) v))
  else v - 30 < 144 && cp (v - 30) == n
private def checkCand (k : Nat) : Bool :=
  if k ≥ 144 then true else
  (List.range 30).all fun j => bmask k j == permImg (cp k / 3) (extBlock (cp k % 3) j)
private def checkMove (k : Nat) : Bool :=
  if k = 0 ∨ k ≥ 144 then true else
  parent k < k && (List.range 30).all fun j =>
    let w := mw k j
    w < 30 && applyFunMask (genFun (gen k)) (bmask (parent k) j) == bmask k w
private def checkLink (k : Nat) : Bool :=
  if k ≥ 144 then true else
  let v := lcode k
  if v < 30 then (List.range 30).any fun j => bmask 0 j == bmask k v
  else v - 30 < 8 && linkAt (v - 30) == k

private theorem coverCert0 : allTree 7 0 checkCover = true := by decide
private theorem coverCert128 : allTree 7 128 checkCover = true := by decide
private theorem coverCert256 : allTree 7 256 checkCover = true := by decide
private theorem coverCert384 : allTree 7 384 checkCover = true := by decide
private theorem coverCert512 : allTree 7 512 checkCover = true := by decide
private theorem coverCert640 : allTree 7 640 checkCover = true := by decide
private theorem coverCert768 : allTree 7 768 checkCover = true := by decide
private theorem coverCert896 : allTree 7 896 checkCover = true := by decide
private theorem coverCert1024 : allTree 7 1024 checkCover = true := by decide
private theorem coverCert1152 : allTree 7 1152 checkCover = true := by decide
private theorem coverCert1280 : allTree 7 1280 checkCover = true := by decide
private theorem coverCert1408 : allTree 7 1408 checkCover = true := by decide
private theorem coverCert1536 : allTree 7 1536 checkCover = true := by decide
private theorem coverCert1664 : allTree 7 1664 checkCover = true := by decide
private theorem coverCert1792 : allTree 7 1792 checkCover = true := by decide
private theorem coverCert1920 : allTree 7 1920 checkCover = true := by decide
private theorem coverCert2048 : allTree 7 2048 checkCover = true := by decide
private lemma coverOk (k : Nat) (hk : k < 2160) : checkCover k = true := by
  by_cases h128 : k < 128
  · exact allTree_true coverCert0 k (by omega) (by omega)
  by_cases h256 : k < 256
  · exact allTree_true coverCert128 k (by omega) (by omega)
  by_cases h384 : k < 384
  · exact allTree_true coverCert256 k (by omega) (by omega)
  by_cases h512 : k < 512
  · exact allTree_true coverCert384 k (by omega) (by omega)
  by_cases h640 : k < 640
  · exact allTree_true coverCert512 k (by omega) (by omega)
  by_cases h768 : k < 768
  · exact allTree_true coverCert640 k (by omega) (by omega)
  by_cases h896 : k < 896
  · exact allTree_true coverCert768 k (by omega) (by omega)
  by_cases h1024 : k < 1024
  · exact allTree_true coverCert896 k (by omega) (by omega)
  by_cases h1152 : k < 1152
  · exact allTree_true coverCert1024 k (by omega) (by omega)
  by_cases h1280 : k < 1280
  · exact allTree_true coverCert1152 k (by omega) (by omega)
  by_cases h1408 : k < 1408
  · exact allTree_true coverCert1280 k (by omega) (by omega)
  by_cases h1536 : k < 1536
  · exact allTree_true coverCert1408 k (by omega) (by omega)
  by_cases h1664 : k < 1664
  · exact allTree_true coverCert1536 k (by omega) (by omega)
  by_cases h1792 : k < 1792
  · exact allTree_true coverCert1664 k (by omega) (by omega)
  by_cases h1920 : k < 1920
  · exact allTree_true coverCert1792 k (by omega) (by omega)
  by_cases h2048 : k < 2048
  · exact allTree_true coverCert1920 k (by omega) (by omega)
  exact allTree_true coverCert2048 k (by omega) (by omega)

private theorem candCert0 : allTree 3 0 checkCand = true := by decide
private theorem candCert8 : allTree 3 8 checkCand = true := by decide
private theorem candCert16 : allTree 3 16 checkCand = true := by decide
private theorem candCert24 : allTree 3 24 checkCand = true := by decide
private theorem candCert32 : allTree 3 32 checkCand = true := by decide
private theorem candCert40 : allTree 3 40 checkCand = true := by decide
private theorem candCert48 : allTree 3 48 checkCand = true := by decide
private theorem candCert56 : allTree 3 56 checkCand = true := by decide
private theorem candCert64 : allTree 3 64 checkCand = true := by decide
private theorem candCert72 : allTree 3 72 checkCand = true := by decide
private theorem candCert80 : allTree 3 80 checkCand = true := by decide
private theorem candCert88 : allTree 3 88 checkCand = true := by decide
private theorem candCert96 : allTree 3 96 checkCand = true := by decide
private theorem candCert104 : allTree 3 104 checkCand = true := by decide
private theorem candCert112 : allTree 3 112 checkCand = true := by decide
private theorem candCert120 : allTree 3 120 checkCand = true := by decide
private theorem candCert128 : allTree 3 128 checkCand = true := by decide
private theorem candCert136 : allTree 3 136 checkCand = true := by decide
private lemma candOk (k : Nat) (hk : k < 144) : checkCand k = true := by
  by_cases h8 : k < 8
  · exact allTree_true candCert0 k (by omega) (by omega)
  by_cases h16 : k < 16
  · exact allTree_true candCert8 k (by omega) (by omega)
  by_cases h24 : k < 24
  · exact allTree_true candCert16 k (by omega) (by omega)
  by_cases h32 : k < 32
  · exact allTree_true candCert24 k (by omega) (by omega)
  by_cases h40 : k < 40
  · exact allTree_true candCert32 k (by omega) (by omega)
  by_cases h48 : k < 48
  · exact allTree_true candCert40 k (by omega) (by omega)
  by_cases h56 : k < 56
  · exact allTree_true candCert48 k (by omega) (by omega)
  by_cases h64 : k < 64
  · exact allTree_true candCert56 k (by omega) (by omega)
  by_cases h72 : k < 72
  · exact allTree_true candCert64 k (by omega) (by omega)
  by_cases h80 : k < 80
  · exact allTree_true candCert72 k (by omega) (by omega)
  by_cases h88 : k < 88
  · exact allTree_true candCert80 k (by omega) (by omega)
  by_cases h96 : k < 96
  · exact allTree_true candCert88 k (by omega) (by omega)
  by_cases h104 : k < 104
  · exact allTree_true candCert96 k (by omega) (by omega)
  by_cases h112 : k < 112
  · exact allTree_true candCert104 k (by omega) (by omega)
  by_cases h120 : k < 120
  · exact allTree_true candCert112 k (by omega) (by omega)
  by_cases h128 : k < 128
  · exact allTree_true candCert120 k (by omega) (by omega)
  by_cases h136 : k < 136
  · exact allTree_true candCert128 k (by omega) (by omega)
  exact allTree_true candCert136 k (by omega) (by omega)

private theorem moveCert0 : allTree 3 0 checkMove = true := by decide
private theorem moveCert8 : allTree 3 8 checkMove = true := by decide
private theorem moveCert16 : allTree 3 16 checkMove = true := by decide
private theorem moveCert24 : allTree 3 24 checkMove = true := by decide
private theorem moveCert32 : allTree 3 32 checkMove = true := by decide
private theorem moveCert40 : allTree 3 40 checkMove = true := by decide
private theorem moveCert48 : allTree 3 48 checkMove = true := by decide
private theorem moveCert56 : allTree 3 56 checkMove = true := by decide
private theorem moveCert64 : allTree 3 64 checkMove = true := by decide
private theorem moveCert72 : allTree 3 72 checkMove = true := by decide
private theorem moveCert80 : allTree 3 80 checkMove = true := by decide
private theorem moveCert88 : allTree 3 88 checkMove = true := by decide
private theorem moveCert96 : allTree 3 96 checkMove = true := by decide
private theorem moveCert104 : allTree 3 104 checkMove = true := by decide
private theorem moveCert112 : allTree 3 112 checkMove = true := by decide
private theorem moveCert120 : allTree 3 120 checkMove = true := by decide
private theorem moveCert128 : allTree 3 128 checkMove = true := by decide
private theorem moveCert136 : allTree 3 136 checkMove = true := by decide
private lemma moveOk (k : Nat) (hk : k < 144) : checkMove k = true := by
  by_cases h8 : k < 8
  · exact allTree_true moveCert0 k (by omega) (by omega)
  by_cases h16 : k < 16
  · exact allTree_true moveCert8 k (by omega) (by omega)
  by_cases h24 : k < 24
  · exact allTree_true moveCert16 k (by omega) (by omega)
  by_cases h32 : k < 32
  · exact allTree_true moveCert24 k (by omega) (by omega)
  by_cases h40 : k < 40
  · exact allTree_true moveCert32 k (by omega) (by omega)
  by_cases h48 : k < 48
  · exact allTree_true moveCert40 k (by omega) (by omega)
  by_cases h56 : k < 56
  · exact allTree_true moveCert48 k (by omega) (by omega)
  by_cases h64 : k < 64
  · exact allTree_true moveCert56 k (by omega) (by omega)
  by_cases h72 : k < 72
  · exact allTree_true moveCert64 k (by omega) (by omega)
  by_cases h80 : k < 80
  · exact allTree_true moveCert72 k (by omega) (by omega)
  by_cases h88 : k < 88
  · exact allTree_true moveCert80 k (by omega) (by omega)
  by_cases h96 : k < 96
  · exact allTree_true moveCert88 k (by omega) (by omega)
  by_cases h104 : k < 104
  · exact allTree_true moveCert96 k (by omega) (by omega)
  by_cases h112 : k < 112
  · exact allTree_true moveCert104 k (by omega) (by omega)
  by_cases h120 : k < 120
  · exact allTree_true moveCert112 k (by omega) (by omega)
  by_cases h128 : k < 128
  · exact allTree_true moveCert120 k (by omega) (by omega)
  by_cases h136 : k < 136
  · exact allTree_true moveCert128 k (by omega) (by omega)
  exact allTree_true moveCert136 k (by omega) (by omega)

private theorem linkCert0 : allTree 4 0 checkLink = true := by decide
private theorem linkCert16 : allTree 4 16 checkLink = true := by decide
private theorem linkCert32 : allTree 4 32 checkLink = true := by decide
private theorem linkCert48 : allTree 4 48 checkLink = true := by decide
private theorem linkCert64 : allTree 4 64 checkLink = true := by decide
private theorem linkCert80 : allTree 4 80 checkLink = true := by decide
private theorem linkCert96 : allTree 4 96 checkLink = true := by decide
private theorem linkCert112 : allTree 4 112 checkLink = true := by decide
private theorem linkCert128 : allTree 4 128 checkLink = true := by decide
private lemma linkOk (k : Nat) (hk : k < 144) : checkLink k = true := by
  by_cases h16 : k < 16
  · exact allTree_true linkCert0 k (by omega) (by omega)
  by_cases h32 : k < 32
  · exact allTree_true linkCert16 k (by omega) (by omega)
  by_cases h48 : k < 48
  · exact allTree_true linkCert32 k (by omega) (by omega)
  by_cases h64 : k < 64
  · exact allTree_true linkCert48 k (by omega) (by omega)
  by_cases h80 : k < 80
  · exact allTree_true linkCert64 k (by omega) (by omega)
  by_cases h96 : k < 96
  · exact allTree_true linkCert80 k (by omega) (by omega)
  by_cases h112 : k < 112
  · exact allTree_true linkCert96 k (by omega) (by omega)
  by_cases h128 : k < 128
  · exact allTree_true linkCert112 k (by omega) (by omega)
  exact allTree_true linkCert128 k (by omega) (by omega)



private theorem colBound : ∀ i : Fin 8, color i.val < 3 := by decide
private def checkPair (i j : Fin 8) : Bool :=
  if color i.val = color j.val then
    let w := witness i.val j.val
    w / 30 < 30 && w % 30 < 30 &&
      bmask (linkAt i.val) (w / 30) == bmask (linkAt j.val) (w % 30)
  else true
private theorem pairOk : ∀ i j : Fin 8, checkPair i j = true := by decide

private lemma mem_anchor (b : Block) : b ∈ anchorB ↔
    ∃ m ∈ S0Masks.toList, maskToFinset m = b := by simp [anchorB]
private lemma mem_cand (k : Nat) (b : Block) : b ∈ candB k ↔
    ∃ j < 30, maskToFinset (bmask k j) = b := by simp [candB]
private lemma hasCandBlock (k j : Nat) (hj : j < 30) : maskToFinset (bmask k j) ∈ candB k :=
  (mem_cand _ _).2 ⟨j, hj, rfl⟩

private def Carries (ρ : Equiv.Perm (Fin 10)) (A B : Design) : Prop :=
  ∀ b ∈ A, b.image ρ ∈ B
private lemma carriesTrans {ρ σ : Equiv.Perm (Fin 10)} {A B C : Design}
    (h : Carries ρ A B) (g : Carries σ B C) : Carries (ρ.trans σ) A C := by
  intro b hb
  simpa [Finset.image_image, Function.comp_def] using g _ (h b hb)
private lemma genCarries (g : Fin 2) : Carries (genPerm g) anchorB anchorB := by
  intro b hb
  obtain ⟨m, hm, rfl⟩ := (mem_anchor b).1 hb
  have hh := (List.all_eq_true.mp (genAnchor g)) m hm
  exact (mem_anchor _).2 ⟨_, List.elem_iff.mp hh, maskToFinset_applyFunMask _ _⟩
private lemma orbitCarries (k : Nat) : k < 144 → ∃ ρ : Equiv.Perm (Fin 10),
    Carries ρ anchorB anchorB ∧ Carries ρ (candB 0) (candB k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hz : k = 0
    · subst k
      exact ⟨Equiv.refl _, fun b hb => by simpa, fun b hb => by simpa⟩
    have hh := moveOk k hk
    simp only [checkMove, if_neg (show ¬ (k = 0 ∨ k ≥ 144) by omega), Bool.and_eq_true,
      decide_eq_true_eq] at hh
    obtain ⟨ρ, hρa, hρb⟩ := ih (parent k) hh.1 (by omega)
    have hstep : Carries (genPerm (gen k)) (candB (parent k)) (candB k) := by
      intro b hb
      obtain ⟨j, hj, rfl⟩ := (mem_cand _ b).1 hb
      have hw := (List.all_eq_true.mp hh.2) j (List.mem_range.mpr hj)
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
      refine (mem_cand _ _).2 ⟨mw k j, hw.1, ?_⟩
      rw [← hw.2, maskToFinset_applyFunMask]
      rfl
    exact ⟨ρ.trans _, carriesTrans hρa (genCarries _), carriesTrans hρb hstep⟩

private lemma candidateOf {S : Design} (hs : isSQS10 S) (hd : Disjoint anchorB S) :
    ∃ k < 144, candB k ⊆ S := by
  have hnot : ({9, 0, 1, 2} : Block) ∉ S := by
    intro h
    have hh : maskToFinset 519 ∈ anchorB := (mem_anchor _).2 ⟨519, by decide, rfl⟩
    rw [show maskToFinset 519 = {9, 0, 1, 2} by decide] at hh
    exact Finset.disjoint_left.mp hd hh h
  obtain ⟨σ, ei, hei, h9, h0, h1, h3, hemb⟩ :=
    sqs10_classify hs 9 0 1 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hnot
  obtain ⟨pi, hpi, hpi_eq⟩ := permImg_eq_image σ h0 h1 h3 h9
  have hmem (bi : Nat) (hbi : bi < 30) : maskToFinset (permImg pi (extBlock ei bi)) ∈ S := by
    have ha := allTree_true extBlock_lt ei (Nat.zero_le _) (by omega)
    simp only [show ¬ ei ≥ 3 by omega, ↓reduceIte] at ha
    have hb := allTree_true ha bi (Nat.zero_le _) (by omega)
    simp only [show ¬ bi ≥ 30 by omega, ↓reduceIte, decide_eq_true_eq] at hb
    rw [hpi_eq _ hb]
    exact hemb bi hbi
  let n := pi * 3 + ei
  have hn : n < 2160 := by dsimp [n]; omega
  have hdiv : n / 3 = pi := by dsimp [n]; omega
  have hmod : n % 3 = ei := by dsimp [n]; omega
  have hc := coverOk n hn
  simp only [checkCover, if_neg (not_le.mpr hn), hdiv, hmod] at hc
  by_cases hv : ca n < 30
  · simp only [hv, ↓reduceIte] at hc
    exact (Finset.disjoint_left.mp hd ((mem_anchor _).2 ⟨_, List.elem_iff.mp hc, rfl⟩) (hmem _ hv)).elim
  · simp only [hv, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    refine ⟨ca n - 30, hc.1, ?_⟩
    intro b hb
    obtain ⟨j, hj, rfl⟩ := (mem_cand _ b).1 hb
    have hjc := candOk _ hc.1
    simp only [checkCand, if_neg (not_le.mpr hc.1)] at hjc
    have hh := (List.all_eq_true.mp hjc) j (List.mem_range.mpr hj)
    rw [beq_iff_eq, hc.2, hdiv, hmod] at hh
    rw [hh]
    exact hmem j hj

private lemma linkOf {S : Design} (hc : Disjoint (candB 0) S) {k : Nat}
    (hk : k < 144) (hs : candB k ⊆ S) : ∃ i : Fin 8, candB (linkAt i.val) ⊆ S := by
  have h := linkOk k hk
  simp only [checkLink, if_neg (not_le.mpr hk)] at h
  by_cases hlt : lcode k < 30
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨j, hj, he⟩ := List.any_eq_true.mp h
    have hh := hasCandBlock 0 j (List.mem_range.mp hj)
    rw [beq_iff_eq] at he
    rw [he] at hh
    exact (Finset.disjoint_left.mp hc hh (hs (hasCandBlock k _ hlt))).elim
  · simp only [hlt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨⟨lcode k - 30, h.1⟩, by simpa only [h.2] using hs⟩

private def pull (ρ : Equiv.Perm (Fin 10)) (S : Design) : Design := S.image fun b => b.image ρ.symm
private lemma pullCarries {ρ : Equiv.Perm (Fin 10)} {A S : Design} (h : Carries ρ A S) : A ⊆ pull ρ S := by
  intro b hb
  exact Finset.mem_image.mpr ⟨b.image ρ, h b hb, by ext; simp⟩
private lemma pullDisj (ρ : Equiv.Perm (Fin 10)) {A B : Design} (h : Disjoint A B) :
    Disjoint (pull ρ A) (pull ρ B) := by
  rw [Finset.disjoint_left]
  intro b ha hb
  obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b, hb', he⟩ := Finset.mem_image.mp hb
  have e : b = a := Finset.image_injective ρ.symm.injective he
  exact Finset.disjoint_left.mp h ha' (e ▸ hb')
private lemma smallerDisj {A B C : Design} (h : Disjoint A B) (hs : C ⊆ A) : Disjoint C B := by
  rw [Finset.disjoint_left]
  intro x hx hy
  exact Finset.disjoint_left.mp h (hs hx) hy

/-- Six pairwise block-disjoint Steiner quadruple systems on ten points cannot exist. -/
theorem noSix : ¬ ∃ S : Fin 6 → Design,
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧ (∀ i, isSQS10 (S i)) := by
  classical
  rintro ⟨S, hd, hs⟩
  obtain ⟨ρ, hρ⟩ := hasAnchor (hs 0)
  let R (i : Fin 6) := pull ρ (S i)
  have hR (i : Fin 6) : isSQS10 (R i) := isSQS10_perm (hs i) ρ.symm
  have hRd (i j : Fin 6) (hij : i ≠ j) : Disjoint (R i) (R j) := pullDisj ρ (hd i j hij)
  have hRa : anchorB ⊆ R 0 := pullCarries (by
    intro b hb; obtain ⟨m, hm, rfl⟩ := (mem_anchor b).1 hb; exact hρ m hm)
  obtain ⟨k, hk, hkb⟩ := candidateOf (hR 1) (smallerDisj (hRd 0 1 (by decide)) hRa)
  obtain ⟨τ, hτa, hτc⟩ := orbitCarries k hk
  let Q (i : Fin 6) := pull τ (R i)
  have hQ (i : Fin 6) : isSQS10 (Q i) := isSQS10_perm (hR i) τ.symm
  have hQd (i j : Fin 6) (hij : i ≠ j) : Disjoint (Q i) (Q j) := pullDisj τ (hRd i j hij)
  have hQa : anchorB ⊆ Q 0 := pullCarries (fun b hb => hRa (hτa b hb))
  have hQc : candB 0 ⊆ Q 1 := pullCarries (fun b hb => hkb (hτc b hb))
  have htail (i : Fin 4) : ∃ l : Fin 8, candB (linkAt l.val) ⊆ Q i.succ.succ := by
    have h0 : (0 : Fin 6) ≠ i.succ.succ := by fin_cases i <;> decide
    have h1 : (1 : Fin 6) ≠ i.succ.succ := by fin_cases i <;> decide
    obtain ⟨l, hl, hls⟩ := candidateOf (hQ _) (smallerDisj (hQd _ _ h0) hQa)
    exact linkOf (smallerDisj (hQd _ _ h1) hQc) hl hls
  choose ℓ hℓ using htail
  let f (i : Fin 4) : Fin 3 := ⟨color (ℓ i).val, colBound (ℓ i)⟩
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by decide)
  have hcol : color (ℓ i).val = color (ℓ j).val := congrArg Fin.val he
  have hw := pairOk (ℓ i) (ℓ j)
  simp only [checkPair, hcol, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
  let w := witness (ℓ i).val (ℓ j).val
  have hi := hℓ i (hasCandBlock (linkAt (ℓ i).val) (w / 30) hw.1.1)
  have hj := hℓ j (hasCandBlock (linkAt (ℓ j).val) (w % 30) hw.1.2)
  have heq : bmask (linkAt (ℓ i).val) (w / 30) = bmask (linkAt (ℓ j).val) (w % 30) := hw.2
  rw [heq] at hi
  exact Finset.disjoint_left.mp (hQd _ _ (fun h => hij (Fin.succ_inj.mp (Fin.succ_inj.mp h)))) hi hj

private def pMasks (i : Fin 5) : List Nat := (packingData.getD i.val #[]).toList
private def packingS (i : Fin 5) : Design := ((pMasks i).map maskToFinset).toFinset
private lemma mem_pack (i : Fin 5) (b : Block) : b ∈ packingS i ↔
    ∃ m ∈ pMasks i, maskToFinset m = b := by simp [packingS]
private theorem packSizes : ∀ i : Fin 5, (pMasks i).all (fun m => m < 1024 && maskCard m == 4) = true := by decide
private lemma packMaskInfo (i : Fin 5) (m : Nat) (hm : m ∈ pMasks i) : m < 1024 ∧ maskCard m = 4 := by
  simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using (List.all_eq_true.mp (packSizes i)) m hm
private theorem packDisjData (i : Fin 5) : ∀ j : Fin 5, i ≠ j →
    (pMasks i).all (fun b => !(pMasks j).contains b) = true := by
  fin_cases i <;> decide
private lemma masksEqual {a b : Nat} (ha : a < 1024) (hb : b < 1024)
    (he : maskToFinset a = maskToFinset b) : a = b := by
  have ha' : a &&& b = a := beq_iff_eq.mp (maskSub_of_subset ha hb (he.le))
  have hb' : b &&& a = b := beq_iff_eq.mp (maskSub_of_subset hb ha (he.ge))
  exact ha'.symm.trans ((Nat.and_comm _ _).trans hb')
private lemma packDisj (i j : Fin 5) (hij : i ≠ j) : Disjoint (packingS i) (packingS j) := by
  rw [Finset.disjoint_left]
  intro b hi hj
  obtain ⟨m, hm, em⟩ := (mem_pack _ _).1 hi
  obtain ⟨n, hn, en⟩ := (mem_pack _ _).1 hj
  have e := masksEqual (packMaskInfo _ _ hm).1 (packMaskInfo _ _ hn).1 (em.trans en.symm)
  have hn' := (List.all_eq_true.mp (packDisjData i j hij)) m hm
  simp at hn'
  exact hn' (e.symm ▸ hn)

private def countTriple (t : Nat) : Bool :=
  if maskCard t = 3 then (List.finRange 5).all (fun i => ((pMasks i).filter (maskSub t)).length == 1)
  else true
private theorem tripCert0 : allTree 7 0 countTriple = true := by decide
private theorem tripCert128 : allTree 7 128 countTriple = true := by decide
private theorem tripCert256 : allTree 7 256 countTriple = true := by decide
private theorem tripCert384 : allTree 7 384 countTriple = true := by decide
private theorem tripCert512 : allTree 7 512 countTriple = true := by decide
private theorem tripCert640 : allTree 7 640 countTriple = true := by decide
private theorem tripCert768 : allTree 7 768 countTriple = true := by decide
private theorem tripCert896 : allTree 7 896 countTriple = true := by decide
private lemma tripOk (k : Nat) (hk : k < 1024) : countTriple k = true := by
  by_cases h128 : k < 128
  · exact allTree_true tripCert0 k (by omega) (by omega)
  by_cases h256 : k < 256
  · exact allTree_true tripCert128 k (by omega) (by omega)
  by_cases h384 : k < 384
  · exact allTree_true tripCert256 k (by omega) (by omega)
  by_cases h512 : k < 512
  · exact allTree_true tripCert384 k (by omega) (by omega)
  by_cases h640 : k < 640
  · exact allTree_true tripCert512 k (by omega) (by omega)
  by_cases h768 : k < 768
  · exact allTree_true tripCert640 k (by omega) (by omega)
  by_cases h896 : k < 896
  · exact allTree_true tripCert768 k (by omega) (by omega)
  exact allTree_true tripCert896 k (by omega) (by omega)


private def tripleMask (x y z : Fin 10) : Nat := ((0 ||| (1 <<< z.val)) ||| (1 <<< y.val)) ||| (1 <<< x.val)
private theorem tripleMaskBound : ∀ x y z : Fin 10, tripleMask x y z < 1024 := by decide
private lemma tripleDecode (x y z : Fin 10) : maskToFinset (tripleMask x y z) = {x, y, z} := by
  simp only [tripleMask, maskToFinset_or_bit, show maskToFinset 0 = ∅ by decide]
  simp
private lemma singletonOfLen (l : List Nat) (h : l.length = 1) : ∃ m, l = [m] := by
  cases l with
  | nil => simp at h
  | cons m tl =>
    cases tl with
    | nil => exact ⟨m, rfl⟩
    | cons n rest => simp at h
private lemma subset_of_maskSub {t m : Nat} (h : maskSub t m = true) : maskToFinset t ⊆ maskToFinset m := by
  have hm : t &&& m = t := beq_iff_eq.mp h
  have he := congrArg maskToFinset hm
  rw [maskToFinset_and] at he
  rw [← he]
  exact Finset.inter_subset_right
private lemma witnessIsSqs (i : Fin 5) : isSQS10 (packingS i) := by
  refine ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨m, hm, rfl⟩ := (mem_pack _ _).1 hb
    rw [← maskCard_eq_card]
    exact (packMaskInfo i m hm).2
  · intro T hT
    obtain ⟨x, y, z, _, _, _, rfl⟩ := Finset.card_eq_three.mp hT
    let t := tripleMask x y z
    have ht : maskToFinset t = ({x, y, z} : Block) := tripleDecode x y z
    have htlt := tripleMaskBound x y z
    have hc : maskCard t = 3 := by rw [maskCard_eq_card, ht]; exact hT
    have hh := tripOk t htlt
    simp only [countTriple, hc, ↓reduceIte] at hh
    have hn := (List.all_eq_true.mp hh) i (by simp)
    rw [beq_iff_eq] at hn
    obtain ⟨m, hm⟩ := singletonOfLen _ hn
    have hmem : m ∈ (pMasks i).filter (maskSub t) := by simp [hm]
    obtain ⟨hmIn, hsub⟩ := List.mem_filter.mp hmem
    refine ⟨maskToFinset m, ⟨(mem_pack _ _).2 ⟨m, hmIn, rfl⟩, ht ▸ subset_of_maskSub hsub⟩, ?_⟩
    rintro b ⟨hb, hbSub⟩
    obtain ⟨n, hnIn, rfl⟩ := (mem_pack _ _).1 hb
    have hnt : maskToFinset t ⊆ maskToFinset n := ht.symm ▸ hbSub
    have hnf : n ∈ (pMasks i).filter (maskSub t) :=
      List.mem_filter.mpr ⟨hnIn, maskSub_of_subset htlt (packMaskInfo i n hnIn).1 hnt⟩
    rw [hm, List.mem_singleton] at hnf
    rw [hnf]

/-- The bound is attained by five explicitly checked designs. -/
theorem existsFive : ∃ S : Fin 5 → Design,
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧ (∀ i, isSQS10 (S i)) :=
  ⟨packingS, packDisj, witnessIsSqs⟩


end OMA.H1Proof

theorem OMA.H1Proof.noSeven : OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨S, hd, hs⟩
  exact OMA.H1Proof.noSix ⟨fun i => S i.castSucc,
    fun i j hij => hd _ _ (fun h => hij (Fin.castSucc_injective _ h)), fun i => hs i.castSucc⟩

open SimpleGraph in
theorem OMA.H1Proof.noSevenColors : ¬ (johnson 10 4).Colorable 7 := by
  intro hcol
  exact OMA.H1Proof.noSeven
    (OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H1_R1.colorable_imp_large_set
      (n := 10) (k := 4) (by decide) (by decide) hcol)

theorem OMA.solution : OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.H1Proof.noSeven
