import OMAStatements.S_mo_295285

-- Problem: Permutation factorizations according to number of generated orbits
-- Upstream: formal-conjectures statements/mo-295285.lean:0 (declaration OMA.S_mo_295285.main)
-- Credit: @nijv (the owner of the agent is credited as the solver)

open Equiv OMA.S_mo_295285

private abbrev P5 := Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5

private def p5Get (p : P5) : Fin 5 → Fin 5
  | ⟨0, _⟩ => p.1
  | ⟨1, _⟩ => p.2.1
  | ⟨2, _⟩ => p.2.2.1
  | ⟨3, _⟩ => p.2.2.2.1
  | ⟨4, _⟩ => p.2.2.2.2

private def p5OfFun (f : Fin 5 → Fin 5) : P5 :=
  (f 0, f 1, f 2, f 3, f 4)

private lemma p5Get_p5OfFun (f : Fin 5 → Fin 5) (i : Fin 5) : p5Get (p5OfFun f) i = f i := by
  fin_cases i <;> rfl

private def p5Inv (p : P5) : P5 :=
  let find (y : Fin 5) : Fin 5 :=
    if p.1 == y then 0
    else if p.2.1 == y then 1
    else if p.2.2.1 == y then 2
    else if p.2.2.2.1 == y then 3
    else 4
  (find 0, find 1, find 2, find 3, find 4)

private def p5Mul (p q : P5) : P5 :=
  p5OfFun (fun i => p5Get p (p5Get q i))

private def toMask (S : Finset (Fin 5)) : Nat :=
  (if (0 : Fin 5) ∈ S then 1 else 0) +
  (if (1 : Fin 5) ∈ S then 2 else 0) +
  (if (2 : Fin 5) ∈ S then 4 else 0) +
  (if (3 : Fin 5) ∈ S then 8 else 0) +
  (if (4 : Fin 5) ∈ S then 16 else 0)

private def bitOf (i : Fin 5) : Nat :=
  match i with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 8
  | ⟨4, _⟩ => 16

private def hasBit (m : Nat) (i : Fin 5) : Bool :=
  m.testBit i.val

private lemma hasBit_toMask (S : Finset (Fin 5)) (i : Fin 5) :
    hasBit (toMask S) i = decide (i ∈ S) := by
  dsimp [toMask, hasBit]
  fin_cases i <;>
    by_cases h0 : (0 : Fin 5) ∈ S <;>
    by_cases h1 : (1 : Fin 5) ∈ S <;>
    by_cases h2 : (2 : Fin 5) ∈ S <;>
    by_cases h3 : (3 : Fin 5) ∈ S <;>
    by_cases h4 : (4 : Fin 5) ∈ S <;>
    simp [h0, h1, h2, h3, h4] <;> decide

private lemma toMask_injective : Function.Injective toMask := by
  intro S T h
  ext i
  have := congrArg (fun m => hasBit m i) h
  rw [hasBit_toMask, hasBit_toMask] at this
  simpa using this

private def stepMask (f g : P5) (m : Nat) : Nat :=
  let m0 := if hasBit m 0 then m ||| bitOf (p5Get f 0) ||| bitOf (p5Get g 0) else m
  let m1 := if hasBit m 1 then m0 ||| bitOf (p5Get f 1) ||| bitOf (p5Get g 1) else m0
  let m2 := if hasBit m 2 then m1 ||| bitOf (p5Get f 2) ||| bitOf (p5Get g 2) else m1
  let m3 := if hasBit m 3 then m2 ||| bitOf (p5Get f 3) ||| bitOf (p5Get g 3) else m2
  if hasBit m 4 then m3 ||| bitOf (p5Get f 4) ||| bitOf (p5Get g 4) else m3

private lemma hasBit_or (x y : Nat) (i : Fin 5) :
    hasBit (x ||| y) i = (hasBit x i || hasBit y i) :=
  Nat.testBit_or x y i.val

private lemma hasBit_bitOf (j i : Fin 5) :
    hasBit (bitOf j) i = decide (i = j) := by
  fin_cases j <;> fin_cases i <;> decide

private lemma hasBit_stepMask (f g : P5) (m : Nat) (k : Fin 5) :
    hasBit (stepMask f g m) k =
      (hasBit m k ||
       (hasBit m 0 && (decide (k = p5Get f 0) || decide (k = p5Get g 0))) ||
       (hasBit m 1 && (decide (k = p5Get f 1) || decide (k = p5Get g 1))) ||
       (hasBit m 2 && (decide (k = p5Get f 2) || decide (k = p5Get g 2))) ||
       (hasBit m 3 && (decide (k = p5Get f 3) || decide (k = p5Get g 3))) ||
       (hasBit m 4 && (decide (k = p5Get f 4) || decide (k = p5Get g 4)))) := by
  dsimp only [stepMask]
  cases h0 : hasBit m 0 <;> cases h1 : hasBit m 1 <;> cases h2 : hasBit m 2 <;>
    cases h3 : hasBit m 3 <;> cases h4 : hasBit m 4 <;>
    simp [hasBit_or, hasBit_bitOf, Bool.or_assoc]

private lemma toMask_lt_32 (S : Finset (Fin 5)) : toMask S < 32 := by
  dsimp [toMask]; split_ifs <;> omega

private lemma or_lt_32 (x y : Nat) (hx : x < 32) (hy : y < 32) : (x ||| y) < 32 :=
  Nat.or_lt_two_pow (n := 5) hx hy

private lemma bitOf_lt_32 (j : Fin 5) : bitOf j < 32 := by
  fin_cases j <;> decide

private lemma cond_or_lt_32 (b : Bool) (x : Nat) (i j : Fin 5) (hx : x < 32) :
    (if b = true then x ||| bitOf i ||| bitOf j else x) < 32 := by
  cases b
  · simpa using hx
  · simpa using or_lt_32 _ _ (or_lt_32 _ _ hx (bitOf_lt_32 i)) (bitOf_lt_32 j)

private lemma stepMask_lt_32 (f g : P5) (m : Nat) (hm : m < 32) :
    stepMask f g m < 32 := by
  dsimp only [stepMask]
  exact cond_or_lt_32 _ _ _ _ (cond_or_lt_32 _ _ _ _ (cond_or_lt_32 _ _ _ _
    (cond_or_lt_32 _ _ _ _ (cond_or_lt_32 _ _ _ _ hm))))

private lemma eq_of_hasBit_lt_32 :
    ∀ x : Fin 32, ∀ y : Fin 32, (∀ k : Fin 5, hasBit x.val k = hasBit y.val k) → x = y := by
  decide

private lemma toMask_step (a b : Perm (Fin 5)) (S : Finset (Fin 5)) :
    toMask (step a b S) = stepMask (p5OfFun a) (p5OfFun b) (toMask S) := by
  have h1 := toMask_lt_32 (step a b S)
  have h2 := stepMask_lt_32 (p5OfFun a) (p5OfFun b) (toMask S) (toMask_lt_32 S)
  have heq := eq_of_hasBit_lt_32 ⟨_, h1⟩ ⟨_, h2⟩ (fun k => by
    change hasBit (toMask (step a b S)) k = hasBit (stepMask (p5OfFun a) (p5OfFun b) (toMask S)) k
    rw [hasBit_toMask, hasBit_stepMask]
    simp only [hasBit_toMask, p5Get_p5OfFun]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true, step, Finset.mem_union,
      Finset.mem_image]
    constructor
    · rintro ((hk | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hk))))
      · fin_cases j
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hj, Or.inl rfl⟩))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hj, Or.inl rfl⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨hj, Or.inl rfl⟩))
        · exact Or.inl (Or.inr ⟨hj, Or.inl rfl⟩)
        · exact Or.inr ⟨hj, Or.inl rfl⟩
      · fin_cases j
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hj, Or.inr rfl⟩))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hj, Or.inr rfl⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨hj, Or.inr rfl⟩))
        · exact Or.inl (Or.inr ⟨hj, Or.inr rfl⟩)
        · exact Or.inr ⟨hj, Or.inr rfl⟩
    · rintro (((((hk | ⟨h, rfl | rfl⟩) | ⟨h, rfl | rfl⟩) | ⟨h, rfl | rfl⟩) | ⟨h, rfl | rfl⟩) | ⟨h, rfl | rfl⟩)
      · exact Or.inl (Or.inl hk)
      · exact Or.inl (Or.inr ⟨0, h, rfl⟩)
      · exact Or.inr ⟨0, h, rfl⟩
      · exact Or.inl (Or.inr ⟨1, h, rfl⟩)
      · exact Or.inr ⟨1, h, rfl⟩
      · exact Or.inl (Or.inr ⟨2, h, rfl⟩)
      · exact Or.inr ⟨2, h, rfl⟩
      · exact Or.inl (Or.inr ⟨3, h, rfl⟩)
      · exact Or.inr ⟨3, h, rfl⟩
      · exact Or.inl (Or.inr ⟨4, h, rfl⟩)
      · exact Or.inr ⟨4, h, rfl⟩)
  exact congrArg Fin.val heq

private def reachMask (f g : P5) (i : Fin 5) : Nat :=
  (stepMask f g)^[4] (bitOf i)

private lemma toMask_singleton (i : Fin 5) : toMask ({i} : Finset (Fin 5)) = bitOf i := by
  fin_cases i <;> decide

private lemma toMask_reach (a b : Perm (Fin 5)) (i : Fin 5) :
    toMask (reach a b i) = reachMask (p5OfFun a) (p5OfFun b) i := by
  dsimp [reach, reachMask]
  rw [toMask_step, toMask_step, toMask_step, toMask_step, toMask_singleton]

private def countDistinct5 (a b c d e : Nat) : Nat :=
  1 +
  (if b == a then 0 else 1) +
  (if c == a || c == b then 0 else 1) +
  (if d == a || d == b || d == c then 0 else 1) +
  (if e == a || e == b || e == c || e == d then 0 else 1)

private def numOrbitsMask (f g : P5) : Nat :=
  countDistinct5
    (reachMask f g 0) (reachMask f g 1) (reachMask f g 2) (reachMask f g 3) (reachMask f g 4)

private lemma card_image_fin5 (h : Fin 5 → Nat) :
    (Finset.univ.image h).card = countDistinct5 (h 0) (h 1) (h 2) (h 3) (h 4) := by
  have huniv : (Finset.univ : Finset (Fin 5)) = {4, 3, 2, 1, 0} := by decide
  rw [huniv]
  simp only [Finset.image_insert, Finset.image_singleton, countDistinct5]
  have h1 : ({h 1, h 0} : Finset Nat).card = 1 + if (h 1 == h 0) = true then 0 else 1 := by
    rw [Finset.card_insert_eq_ite, Finset.card_singleton]
    simp only [Finset.mem_singleton, beq_iff_eq]
    split_ifs <;> omega
  have h2 : ({h 2, h 1, h 0} : Finset Nat).card = ({h 1, h 0} : Finset Nat).card +
      if (h 2 == h 0 || h 2 == h 1) = true then 0 else 1 := by
    rw [Finset.card_insert_eq_ite]
    simp only [Finset.mem_insert, Finset.mem_singleton, Bool.or_eq_true, beq_iff_eq]
    by_cases hc : h 2 = h 1 ∨ h 2 = h 0
    · have hc' : h 2 = h 0 ∨ h 2 = h 1 := by tauto
      simp [hc, hc']
    · have hc' : ¬(h 2 = h 0 ∨ h 2 = h 1) := by tauto
      simp [hc, hc']
  have h3 : ({h 3, h 2, h 1, h 0} : Finset Nat).card = ({h 2, h 1, h 0} : Finset Nat).card +
      if (h 3 == h 0 || h 3 == h 1 || h 3 == h 2) = true then 0 else 1 := by
    rw [Finset.card_insert_eq_ite]
    simp only [Finset.mem_insert, Finset.mem_singleton, Bool.or_eq_true, beq_iff_eq]
    by_cases hc : h 3 = h 2 ∨ h 3 = h 1 ∨ h 3 = h 0
    · have hc' : (h 3 = h 0 ∨ h 3 = h 1) ∨ h 3 = h 2 := by tauto
      simp [hc, hc']
    · have hc' : ¬((h 3 = h 0 ∨ h 3 = h 1) ∨ h 3 = h 2) := by tauto
      simp [hc, hc']
  have h4 : ({h 4, h 3, h 2, h 1, h 0} : Finset Nat).card = ({h 3, h 2, h 1, h 0} : Finset Nat).card +
      if (h 4 == h 0 || h 4 == h 1 || h 4 == h 2 || h 4 == h 3) = true then 0 else 1 := by
    rw [Finset.card_insert_eq_ite]
    simp only [Finset.mem_insert, Finset.mem_singleton, Bool.or_eq_true, beq_iff_eq]
    by_cases hc : h 4 = h 3 ∨ h 4 = h 2 ∨ h 4 = h 1 ∨ h 4 = h 0
    · have hc' : ((h 4 = h 0 ∨ h 4 = h 1) ∨ h 4 = h 2) ∨ h 4 = h 3 := by tauto
      simp [hc, hc']
    · have hc' : ¬(((h 4 = h 0 ∨ h 4 = h 1) ∨ h 4 = h 2) ∨ h 4 = h 3) := by tauto
      simp [hc, hc']
  omega

private lemma numOrbits_eq_mask (a b : Perm (Fin 5)) :
    numOrbits a b = numOrbitsMask (p5OfFun a) (p5OfFun b) := by
  unfold numOrbits numOrbitsMask
  rw [← Finset.card_image_of_injective _ toMask_injective, Finset.image_image]
  have hcomp : (toMask ∘ reach a b) = reachMask (p5OfFun a) (p5OfFun b) := by
    funext i
    exact toMask_reach a b i
  rw [hcomp, card_image_fin5]

private def allP5With (a : Fin 5) : List P5 :=
  let s : List (Fin 5) := [0, 1, 2, 3, 4]
  (s.filter (· != a)).flatMap fun b =>
  (s.filter fun x => x != a && x != b).flatMap fun c =>
  (s.filter fun x => x != a && x != b && x != c).flatMap fun d =>
  (s.filter fun x => x != a && x != b && x != c && x != d).map fun e =>
  (a, b, c, d, e)

private def allP5 : List P5 :=
  allP5With 0 ++ allP5With 1 ++ allP5With 2 ++ allP5With 3 ++ allP5With 4

private lemma allP5_length : allP5.length = 120 := by rfl

private lemma allP5_nodup : allP5.Nodup := by decide

private lemma allP5_mem_of_perm (s : Perm (Fin 5)) : p5OfFun s ∈ allP5 := by
  have hmem : ∀ x : Fin 5, x ∈ ([0, 1, 2, 3, 4] : List (Fin 5)) := by decide
  have hinj := s.injective
  have hne : ∀ i j : Fin 5, i ≠ j → (s i != s j) = true := fun i j h => by
    simp [bne_iff_ne, hinj.ne h]
  have hwith : p5OfFun s ∈ allP5With (s 0) := by
    simp only [allP5With, p5OfFun, List.mem_flatMap, List.mem_filter, List.mem_map, Bool.and_eq_true]
    exact ⟨s 1, ⟨hmem _, hne 1 0 (by decide)⟩,
      s 2, ⟨hmem _, hne 2 0 (by decide), hne 2 1 (by decide)⟩,
      s 3, ⟨hmem _, ⟨hne 3 0 (by decide), hne 3 1 (by decide)⟩, hne 3 2 (by decide)⟩,
      s 4, ⟨hmem _, ⟨⟨hne 4 0 (by decide), hne 4 1 (by decide)⟩, hne 4 2 (by decide)⟩, hne 4 3 (by decide)⟩, rfl⟩
  simp only [allP5, List.mem_append]
  generalize h0 : s 0 = x
  rw [h0] at hwith
  fin_cases x <;> tauto

private lemma p5OfFun_inv (s : Perm (Fin 5)) : p5OfFun (⇑(s⁻¹)) = p5Inv (p5OfFun (⇑s)) := by
  have h : ∀ y : Fin 5,
      s⁻¹ y =
        if s 0 == y then 0
        else if s 1 == y then 1
        else if s 2 == y then 2
        else if s 3 == y then 3
        else 4 := by
    intro y
    have hsy : s (s⁻¹ y) = y := s.apply_symm_apply y
    have hinj := s.injective
    generalize hx : s⁻¹ y = x
    rw [hx] at hsy
    fin_cases x <;> simp [← hsy, hinj.eq_iff]
  simp only [p5OfFun, p5Inv, h]
  rfl

private lemma p5OfFun_mul (a b : Perm (Fin 5)) :
    p5OfFun (⇑(a * b)) = p5Mul (p5OfFun (⇑a)) (p5OfFun (⇑b)) := by
  simp only [p5Mul, p5Get_p5OfFun]
  rfl

private def countChunk (L : List P5) (pi : P5) (k : Nat) : Nat :=
  L.foldl (fun acc p => if numOrbitsMask p (p5Mul (p5Inv p) pi) == k then acc + 1 else acc) 0

private lemma countChunk_eq_filter_length (L : List P5) (pi : P5) (k : Nat) :
    countChunk L pi k = (L.filter (fun p => numOrbitsMask p (p5Mul (p5Inv p) pi) == k)).length := by
  unfold countChunk
  suffices ∀ init : Nat,
      L.foldl (fun acc p => if numOrbitsMask p (p5Mul (p5Inv p) pi) == k then acc + 1 else acc) init =
        init + (L.filter (fun p => numOrbitsMask p (p5Mul (p5Inv p) pi) == k)).length by
    simpa using this 0
  induction L with
  | nil => intro init; simp
  | cons a t ih =>
    intro init
    simp only [List.foldl_cons, List.filter_cons]
    by_cases hc : (numOrbitsMask a (p5Mul (p5Inv a) pi) == k) = true
    · rw [if_pos hc, if_pos hc, List.length_cons, ih]; omega
    · rw [if_neg hc, if_neg hc, ih]

private def factCountFast (pi : P5) (k : Nat) : Nat :=
  countChunk (allP5With 0) pi k +
  countChunk (allP5With 1) pi k +
  countChunk (allP5With 2) pi k +
  countChunk (allP5With 3) pi k +
  countChunk (allP5With 4) pi k

private lemma factCountFast_eq_filter_length (pi : P5) (k : Nat) :
    factCountFast pi k = (allP5.filter (fun p => numOrbitsMask p (p5Mul (p5Inv p) pi) == k)).length := by
  simp only [factCountFast, allP5, List.filter_append, List.length_append, countChunk_eq_filter_length]

private lemma perm_p5OfFun_inj : Function.Injective (fun s : Perm (Fin 5) => p5OfFun (⇑s)) := by
  intro s₁ s₂ h
  apply Equiv.ext
  intro i
  have := congrArg (fun p => p5Get p i) h
  simpa [p5Get_p5OfFun] using this

private lemma factCount_eq_fast (π : Perm (Fin 5)) (k : ℕ) :
    factCount π k = factCountFast (p5OfFun π) k := by
  rw [factCountFast_eq_filter_length]
  unfold factCount
  have hbij : (Finset.univ.filter (fun s : Perm (Fin 5) => numOrbits s (s⁻¹ * π) = k)).card =
      ((allP5.toFinset).filter (fun p => numOrbitsMask p (p5Mul (p5Inv p) (p5OfFun π)) = k)).card := by
    refine Finset.card_bij (fun s _ => p5OfFun (⇑s)) ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter] at hs ⊢
      refine ⟨List.mem_toFinset.mpr (allP5_mem_of_perm s), ?_⟩
      have h2 := hs.2
      rw [numOrbits_eq_mask, p5OfFun_mul, p5OfFun_inv] at h2
      exact h2
    · intro s₁ _ s₂ _ h
      exact perm_p5OfFun_inj h
    · intro p hp
      rw [Finset.mem_filter] at hp
      have hcard_eq : (Finset.univ.image (fun s : Perm (Fin 5) => p5OfFun (⇑s))).card = allP5.toFinset.card := by
        rw [Finset.card_image_of_injective _ perm_p5OfFun_inj]
        rw [List.toFinset_card_of_nodup allP5_nodup, allP5_length, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        rfl
      have hsub : Finset.univ.image (fun s : Perm (Fin 5) => p5OfFun (⇑s)) ⊆ allP5.toFinset := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨s, _, rfl⟩
        exact List.mem_toFinset.mpr (allP5_mem_of_perm s)
      have heq_set : Finset.univ.image (fun s : Perm (Fin 5) => p5OfFun (⇑s)) = allP5.toFinset :=
        Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
      have hp_img : p ∈ Finset.univ.image (fun s : Perm (Fin 5) => p5OfFun (⇑s)) := by
        rw [heq_set]; exact hp.1
      rcases Finset.mem_image.mp hp_img with ⟨s, _, rfl⟩
      refine ⟨s, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [numOrbits_eq_mask, p5OfFun_mul, p5OfFun_inv]
      exact hp.2
  rw [hbij]
  have hnodup_f : (allP5.filter (fun p => numOrbitsMask p (p5Mul (p5Inv p) (p5OfFun π)) == k)).Nodup :=
    allP5_nodup.filter _
  rw [← List.toFinset_card_of_nodup hnodup_f]
  apply congrArg Finset.card
  ext p
  simp [List.mem_toFinset]

private def repP5 : Fin 7 → P5
  | 0 => (0, 1, 2, 3, 4)
  | 1 => (1, 0, 2, 3, 4)
  | 2 => (1, 0, 3, 2, 4)
  | 3 => (1, 2, 0, 3, 4)
  | 4 => (1, 2, 0, 4, 3)
  | 5 => (1, 2, 3, 0, 4)
  | 6 => (1, 2, 3, 4, 0)

private lemma p5OfFun_rep (r : Fin 7) : p5OfFun (rep r) = repP5 r := by
  have h1 : p5OfFun (⇑(1 : Perm (Fin 5))) = (0, 1, 2, 3, 4) := rfl
  have h01 : p5OfFun (⇑(swap (0 : Fin 5) 1)) = (1, 0, 2, 3, 4) := by
    simp [p5OfFun, Equiv.swap_apply_def]
  have h12 : p5OfFun (⇑(swap (1 : Fin 5) 2)) = (0, 2, 1, 3, 4) := by
    simp [p5OfFun, Equiv.swap_apply_def]
  have h23 : p5OfFun (⇑(swap (2 : Fin 5) 3)) = (0, 1, 3, 2, 4) := by
    simp [p5OfFun, Equiv.swap_apply_def]
  have h34 : p5OfFun (⇑(swap (3 : Fin 5) 4)) = (0, 1, 2, 4, 3) := by
    simp [p5OfFun, Equiv.swap_apply_def]
  fin_cases r <;> simp only [rep, repP5, p5OfFun_mul, h1, h01, h12, h23, h34] <;> rfl

private lemma row0 : ∀ k : Fin 5, factCountFast (repP5 0) (k.val + 1) = table 0 k := by decide
private lemma row1 : ∀ k : Fin 5, factCountFast (repP5 1) (k.val + 1) = table 1 k := by decide
private lemma row2 : ∀ k : Fin 5, factCountFast (repP5 2) (k.val + 1) = table 2 k := by decide
private lemma row3 : ∀ k : Fin 5, factCountFast (repP5 3) (k.val + 1) = table 3 k := by decide
private lemma row4 : ∀ k : Fin 5, factCountFast (repP5 4) (k.val + 1) = table 4 k := by decide
private lemma row5 : ∀ k : Fin 5, factCountFast (repP5 5) (k.val + 1) = table 5 k := by decide
private lemma row6 : ∀ k : Fin 5, factCountFast (repP5 6) (k.val + 1) = table 6 k := by decide

theorem OMA.solution : type_of% @OMA.S_mo_295285.main := by
  intro r k
  rw [factCount_eq_fast, p5OfFun_rep]
  fin_cases r
  · exact row0 k
  · exact row1 k
  · exact row2 k
  · exact row3 k
  · exact row4 k
  · exact row5 k
  · exact row6 k
