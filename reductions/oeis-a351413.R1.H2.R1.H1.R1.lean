import OMAReductions.R_oeis_a351413_R1_H2_R1
import Mathlib

-- Reduction oeis-a351413.R1.H2.R1.H1.R1 of step oeis-a351413.R1.H2.R1.H1
-- Credit: @para1lel

/-!
Every associative normalized order-eight Latin table is one of five group laws
up to an identity-preserving relabeling. An order-four subgroup gives a
four-element coordinate group, a conjugation action, and the square of a coset
representative. For each coordinate case the small certificate records either
an associativity failure or an explicit map to one of the five group laws.

The matching counter branches on a column for the first unassigned row. At
each branch it removes the chosen column and every choice that could block
with that assignment. A finite equivalence proves that the recurrence counts
each stable matching once.
-/

namespace OMA.R_oeis_a351413_R1_H2_R1_H1_R1


private noncomputable abbrev tableGroup (T : Fin 8 → Fin 8 → Fin 8)
    (cols : ∀ j, Function.Bijective (fun i => T i j))
    (left : ∀ i, T 0 i = i) (right : ∀ i, T i 0 = i)
    (assoc : ∀ a b c, T (T a b) c = T a (T b c)) : Group (Fin 8) := by
  classical
  let inv (a : Fin 8) : Fin 8 := Classical.choose ((cols a).2 0)
  have hInv (a : Fin 8) : T (inv a) a = 0 := Classical.choose_spec ((cols a).2 0)
  exact {
    mul := T
    mul_assoc := assoc
    one := 0
    one_mul := left
    mul_one := right
    npow := fun n a => Nat.rec 0 (fun _ b => T b a) n
    div := fun a b => T a (inv b)
    inv := inv
    inv_mul_cancel := hInv
  }

private theorem fourSubgroup (G : Type) [Group G] [Finite G] (hG : Nat.card G = 8) :
    ∃ H : Subgroup G, Nat.card H = 4 ∧ H.index = 2 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) (n := 2) 2 (by simp [hG])
  have hv : Nat.card H * H.index = 8 := H.card_mul_index.trans hG
  rw [hH] at hv
  change 4 * H.index = 8 at hv
  exact ⟨H, hH, by omega⟩

private theorem fourCosets {G : Type} [Group G] [Finite G] (hG : Nat.card G = 8) :
    ∃ (H : Subgroup G) (b : G), Nat.card H = 4 ∧ b ∉ H ∧
        (∀ a, a * b ∈ H ↔ a ∉ H) ∧ b * b ∈ H ∧
        (∀ a ∈ H, b * a * b⁻¹ ∈ H) := by
  obtain ⟨H, hc, hi⟩ := fourSubgroup G hG
  obtain ⟨b, hb, _⟩ := (Subgroup.index_eq_two_iff_exists_notMem_and.mp hi)
  refine ⟨H, b, hc, hb, fun a => ?_, Subgroup.mul_self_mem_of_index_two hi b, ?_⟩
  · simpa [hb] using (H.mul_mem_iff_of_index_two hi (a := a) (b := b))
  intro a ha
  have hba : b * a ∉ H := by
    intro h
    exact hb (by simpa using H.mul_mem h (H.inv_mem ha))
  have hinv : b⁻¹ ∉ H := fun h => hb (by simpa using H.inv_mem h)
  exact (H.mul_mem_iff_of_index_two hi).2 (iff_of_false hba hinv)

private abbrev Eight := Fin 4 ⊕ Fin 4

private def assemble (m : Fin 4 → Fin 4 → Fin 4) (c : Fin 4 → Fin 4) (s : Fin 4) :
    Eight → Eight → Eight
  | .inl i, .inl j => .inl (m i j)
  | .inl i, .inr j => .inr (m i j)
  | .inr i, .inl j => .inr (m i (c j))
  | .inr i, .inr j => .inl (m (m i (c j)) s)

private theorem coordinates {G : Type} [Group G] [Finite G] (hG : Nat.card G = 8) :
    ∃ (m : Fin 4 → Fin 4 → Fin 4) (c : Fin 4 → Fin 4) (s : Fin 4) (e : Eight ≃ G),
      e (.inl 0) = 1 ∧ (∀ i, m 0 i = i) ∧ (∀ i, m i 0 = i) ∧
      (∀ i, Function.Injective (m i)) ∧ (∀ j, Function.Injective (fun i => m i j)) ∧
      (∀ i j k, m (m i j) k = m i (m j k)) ∧
      c 0 = 0 ∧ Function.Injective c ∧
      (∀ x y, e (assemble m c s x y) = e x * e y) := by
  classical
  obtain ⟨H, b, hcard, hb, hx, hsq, hconj⟩ := fourCosets hG
  let a₀ : Fin 4 ≃ H := (Finite.equivFinOfCardEq hcard).symm
  let a : Fin 4 ≃ H := (Equiv.swap 0 (a₀.symm 1)).trans a₀
  have ha : a 0 = 1 := by simp [a]
  let m (i j : Fin 4) := a.symm (a i * a j)
  let c (i : Fin 4) := a.symm ⟨b * a i * b⁻¹, hconj (a i) (a i).property⟩
  let s := a.symm ⟨b * b, hsq⟩
  have hm (i j : Fin 4) : a (m i j) = a i * a j := a.apply_symm_apply _
  have hc (i : Fin 4) : (a (c i) : G) = b * a i * b⁻¹ := congrArg Subtype.val (a.apply_symm_apply _)
  have hs : (a s : G) = b * b := congrArg Subtype.val (a.apply_symm_apply _)
  let f : Eight → G := Sum.elim (fun i => (a i : G)) (fun i => (a i : G) * b)
  have hf : Function.Injective f := by
    intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (a.injective (Subtype.ext h))
      | inr j =>
        change (a i : G) = (a j : G) * b at h
        exact False.elim (((hx (a j)).mp (h ▸ (a i).property)) (a j).property)
    | inr i =>
      cases y with
      | inl j =>
        change (a i : G) * b = (a j : G) at h
        exact False.elim (((hx (a i)).mp (h.symm ▸ (a j).property)) (a i).property)
      | inr j => exact congrArg Sum.inr (a.injective (Subtype.ext (mul_right_cancel h)))
  have hsurj : Function.Surjective f := by
    intro x
    by_cases h : x ∈ H
    · exact ⟨.inl (a.symm ⟨x, h⟩), congrArg Subtype.val (a.apply_symm_apply _)⟩
    · have hx' : x * b⁻¹ ∈ H := by
        by_contra hcontra
        exact h (by simpa using (hx (x * b⁻¹)).mpr hcontra)
      refine ⟨.inr (a.symm ⟨x * b⁻¹, hx'⟩), ?_⟩
      change (a (a.symm ⟨x * b⁻¹, hx'⟩) : G) * b = x
      simp
  let e := Equiv.ofBijective f ⟨hf, hsurj⟩
  refine ⟨m, c, s, e, congrArg Subtype.val ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact a.injective (by rw [hm, ha, one_mul])
  · intro i
    exact a.injective (by rw [hm, ha, mul_one])
  · intro i j k h
    exact a.injective (mul_left_cancel ((hm i j).symm.trans ((congrArg a h).trans (hm i k))))
  · intro j i k h
    exact a.injective (mul_right_cancel ((hm i j).symm.trans ((congrArg a h).trans (hm k j))))
  · intro i j k
    exact a.injective (by simp only [hm, mul_assoc])
  · apply a.injective
    apply Subtype.ext
    rw [hc, ha]
    simp
  · intro i j h
    apply a.injective
    apply Subtype.ext
    exact mul_left_cancel (mul_right_cancel ((hc i).symm.trans (h ▸ hc j)))
  · have hm' (i j : Fin 4) : (a (m i j) : G) = a i * a j := congrArg Subtype.val (hm i j)
    intro x y
    change f (assemble m c s x y) = f x * f y
    cases x <;> cases y <;> simp [f, assemble, hm', hc, hs, mul_assoc]

private def fixZero (p : Fin 6) : Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3], ![0, 2, 3, 1],
    ![0, 3, 1, 2], ![0, 3, 2, 1]] p

set_option maxRecDepth 16384 in
private theorem find_fixZero (f : Fin 4 → Fin 4) (h : f 0 = 0) (hi : Function.Injective f) :
    ∃ p, f = fixZero p := by
  have check : ∀ a b c : Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
      ∃ p : Fin 6, fixZero p 1 = a ∧ fixZero p 2 = b ∧ fixZero p 3 = c := by
    decide +kernel
  obtain ⟨p, h₁, h₂, h₃⟩ := check (f 1) (f 2) (f 3)
    (fun he => (by decide : (1 : Fin 4) ≠ 0) (hi (he.trans h.symm)))
    (fun he => (by decide : (2 : Fin 4) ≠ 0) (hi (he.trans h.symm)))
    (fun he => (by decide : (3 : Fin 4) ≠ 0) (hi (he.trans h.symm)))
    (fun he => (by decide : (1 : Fin 4) ≠ 2) (hi he))
    (fun he => (by decide : (1 : Fin 4) ≠ 3) (hi he))
    (fun he => (by decide : (2 : Fin 4) ≠ 3) (hi he))
  refine ⟨p, funext fun i => ?_⟩
  fin_cases i
  · change f 0 = fixZero p 0
    rw [h]
    fin_cases p <;> rfl
  · exact h₁.symm
  · exact h₂.symm
  · exact h₃.symm

private def base4 (i : Fin 4) : Fin 4 → Fin 4 → Fin 4 :=
  ![![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]],
    ![![0,1,2,3], ![1,0,3,2], ![2,3,1,0], ![3,2,0,1]],
    ![![0,1,2,3], ![1,2,3,0], ![2,3,0,1], ![3,0,1,2]],
    ![![0,1,2,3], ![1,3,0,2], ![2,0,3,1], ![3,2,1,0]]] i

private def assemble4 (p q r : Fin 6) : Fin 4 → Fin 4 → Fin 4 :=
  Fin.cases id fun i => fun j => Equiv.swap i.succ 0 (fixZero (![p,q,r] i) j)

set_option maxRecDepth 16384 in
private theorem check_four : ∀ p q r : Fin 6,
    (∀ j i k : Fin 4, assemble4 p q r i j = assemble4 p q r k j → i = k) →
    (∀ i j k : Fin 4, assemble4 p q r (assemble4 p q r i j) k =
      assemble4 p q r i (assemble4 p q r j k)) →
    ∃ a : Fin 4, ∀ i j : Fin 4, assemble4 p q r i j = base4 a i j := by
  decide +kernel

private theorem classify_four (m : Fin 4 → Fin 4 → Fin 4)
    (left : ∀ j, m 0 j = j) (right : ∀ i, m i 0 = i)
    (rows : ∀ i, Function.Injective (m i)) (cols : ∀ j, Function.Injective (fun i => m i j))
    (assoc : ∀ i j k, m (m i j) k = m i (m j k)) : ∃ a, m = base4 a := by
  have reorder (i : Fin 4) : ∃ p, m i = fun j => Equiv.swap i 0 (fixZero p j) := by
    let f := (Equiv.swap i 0) ∘ m i
    have hf : f 0 = 0 := by simp [f, right]
    obtain ⟨p, hp⟩ := find_fixZero f hf ((Equiv.swap i 0).injective.comp (rows i))
    refine ⟨p, funext fun j => ?_⟩
    rw [← hp]
    simp [f]
  obtain ⟨p, hp⟩ := reorder 1
  obtain ⟨q, hq⟩ := reorder 2
  obtain ⟨r, hr⟩ := reorder 3
  have hm : m = assemble4 p q r := by
    funext i
    fin_cases i
    · exact funext left
    · exact hp
    · exact hq
    · exact hr
  subst m
  obtain ⟨a, h⟩ := check_four p q r cols assoc
  exact ⟨a, funext fun i => funext fun j => h i j⟩

private def groupLaw (g : Fin 5) (x y : Fin 8) : Fin 8 :=
  let a := x.val
  let b := y.val
  let hi := 4 * ((a / 4 + b / 4) % 2)
  let lo := a % 4 + (if a < 4 then b % 4 else 4 - b % 4)
  Fin.ofNat 8 (if g = 0 then a + b else if g = 1 then (a + b) % 4 + hi
    else if g = 2 then a ^^^ b else
      (lo + (if g = 4 ∧ 4 ≤ a ∧ 4 ≤ b then 2 else 0)) % 4 + hi)

private def witness (a : Fin 4) (c : Fin 6) (s : Fin 4) : ℕ :=
  ([82174634, 80483153, 78188833, 41479713, 15684435, 62133075, 292, 292,
    75312675, 292, 292, 39185955, 100, 100, 100, 100,
    100, 100, 100, 100, 20271395, 292, 57544995, 292,
    81027473, 51065233, 78188832, 18264352, 81027475, 81027476, 292, 292,
    76, 76, 76, 76, 76, 76, 76, 76,
    76, 76, 76, 76, 76, 76, 76, 76,
    82174633, 80483152, 52212393, 20558672, 76, 76, 76, 76,
    76, 76, 76, 76, 76, 76, 76, 76,
    76, 76, 76, 76, 82174635, 292, 82174636, 292,
    72997353, 62128592, 75604432, 79735273, 76, 76, 76, 76,
    72997355, 292, 292, 72997356, 76, 76, 76, 76,
    76, 76, 76, 76, 76, 76, 76, 76] : List Nat)[24 * a.val + 4 * c.val + s.val]!

private def witnessPerm (code : Nat) (x : Eight) : Fin 8 :=
  Fin.ofNat 8 ((code / 5) >>> (3 * (finSumFinEquiv x).val))

private def coord (v : Nat) : Eight := finSumFinEquiv.symm (Fin.ofNat 8 v)

set_option maxRecDepth 16384 in
private theorem check_eight_local : ∀ (a : Fin 4) (c : Fin 6) (s : Fin 4),
    let q := assemble (base4 a) (fixZero c) s
    let code := witness a c s
    let k := code - 512
    let p := witnessPerm k
    if code < 512 then
      q (q (coord code) (coord (code / 8))) (coord (code / 64)) ≠
        q (coord code) (q (coord (code / 8)) (coord (code / 64)))
    else p (.inl 0) = 0 ∧ (∀ x y, p x = p y → x = y) ∧
      (∀ x y, p (q x y) = groupLaw (Fin.ofNat 5 k) (p x) (p y)) := by
  decide +kernel

private theorem check_eight (a : Fin 4) (c : Fin 6) (s : Fin 4) :
    let q := assemble (base4 a) (fixZero c) s
    let k := witness a c s - 512
    let g := Fin.ofNat 5 k
    let p := witnessPerm k
    (∀ x y z, q (q x y) z = q x (q y z)) →
      p (.inl 0) = 0 ∧ (∀ x y, p x = p y → x = y) ∧
      (∀ x y, p (q x y) = groupLaw g (p x) (p y)) := by
  intro q k g p h
  let code := witness a c s
  have check := check_eight_local a c s
  dsimp only at check
  by_cases hc : witness a c s < 512
  · rw [if_pos hc] at check
    exact (check (h _ _ _)).elim
  · rw [if_neg hc] at check
    exact check

private theorem classify_eight (T : Fin 8 → Fin 8 → Fin 8)
    (_rows : ∀ i, Function.Bijective (T i))
    (cols : ∀ j, Function.Bijective (fun i => T i j))
    (left : ∀ i, T 0 i = i) (right : ∀ i, T i 0 = i)
    (assoc : ∀ a b c, T (T a b) c = T a (T b c)) :
    ∃ (g : Fin 5) (p : Equiv.Perm (Fin 8)), p 0 = 0 ∧
      ∀ i j, p (T i j) = groupLaw g (p i) (p j) := by
  let : Group (Fin 8) := tableGroup T cols left right assoc
  obtain ⟨m, c, s, e, e0, m0, m1, mr, mc, ma, c0, ci, he⟩ :=
    coordinates (G := Fin 8) (by simp)
  obtain ⟨a, rfl⟩ := classify_four m m0 m1 mr mc ma
  obtain ⟨d, rfl⟩ := find_fixZero c c0 ci
  let q := assemble (base4 a) (fixZero d) s
  let k := witness a d s - 512
  let raw := witnessPerm k
  have qa (x y z : Eight) : q (q x y) z = q x (q y z) := by
    apply e.injective
    change e (assemble _ _ _ (assemble _ _ _ x y) z) =
      e (assemble _ _ _ x (assemble _ _ _ y z))
    simp only [he]
    exact assoc _ _ _
  obtain ⟨p0, inj, hp⟩ := check_eight a d s qa
  let p : Equiv.Perm (Fin 8) := Equiv.ofBijective (raw ∘ e.symm)
    (Finite.injective_iff_bijective.mp fun _ _ h => e.symm.injective (inj _ _ h))
  refine ⟨Fin.ofNat 5 k, p, ?_, ?_⟩
  · change e (.inl 0) = 0 at e0
    change raw (e.symm 0) = 0
    exact (congrArg raw (e.symm_apply_eq.mpr e0.symm)).trans p0
  · intro i j
    change raw (e.symm (T i j)) = _
    have h : q (e.symm i) (e.symm j) = e.symm (T i j) := by
      apply e.injective
      rw [e.apply_symm_apply]
      change e (assemble (base4 a) (fixZero d) s (e.symm i) (e.symm j)) = T i j
      rw [he, e.apply_symm_apply, e.apply_symm_apply]
      rfl
    rw [← h]
    exact hp _ _

private abbrev Digit := Fin 8

private def compatible (T : Digit → Digit → Digit) (i j u v : Digit) : Prop :=
  j ≠ v ∧ ¬ (T i j < T u j ∧ T u j < T u v) ∧ ¬ (T u v < T i v ∧ T i v < T i j)

private def admissible (T : Digit → Digit → Digit) {n : ℕ} (r : Fin n → Digit)
    (A : Digit → Digit → Prop) (p : Fin n → Digit) : Prop :=
  (∀ i, A (r i) (p i)) ∧ ∀ i j, i < j → compatible T (r i) (p i) (r j) (p j)

private theorem count_step (T : Digit → Digit → Digit) {n : ℕ} (r : Fin (n + 1) → Digit)
    (A : Digit → Digit → Prop) [DecidableRel A] :
    Nat.card {p : Fin (n + 1) → Digit // admissible T r A p} = ∑ j : {j // A (r 0) j},
      Nat.card {p : Fin n → Digit // admissible T (Fin.tail r)
        (fun u v => A u v ∧ compatible T (r 0) j u v) p} := by
  classical
  let B (j : {j // A (r 0) j}) := {p : Fin n → Digit // admissible T (Fin.tail r)
    (fun u v => A u v ∧ compatible T (r 0) j u v) p}
  rw [← Nat.card_sigma (β := B)]
  apply Nat.card_congr
  refine {
    toFun := fun ⟨p, hp⟩ => ⟨⟨p 0, hp.1 0⟩, ⟨Fin.tail p,
      fun i => ⟨hp.1 i.succ, hp.2 0 i.succ (Fin.succ_pos i)⟩,
      fun i j hij => hp.2 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)⟩⟩
    invFun := fun ⟨⟨j, hj⟩, ⟨p, hp⟩⟩ => ⟨Fin.cons j p, ?_⟩
    left_inv := ?_
    right_inv := ?_
  }
  · refine ⟨?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hj
      · simpa [Fin.tail] using (hp.1 i).1
    · intro a b
      refine Fin.cases ?_ (fun a => ?_) a
      · refine Fin.cases ?_ (fun b => ?_) b
        · intro hab
          exact (lt_irrefl _ hab).elim
        · intro _
          simpa [Fin.tail] using (hp.1 b).2
      · refine Fin.cases ?_ (fun b => ?_) b
        · intro hab
          exact (Fin.not_lt_zero _ hab).elim
        · intro hab
          simpa [Fin.tail] using hp.2 a b (Fin.succ_lt_succ_iff.mp hab)
  · intro p
    apply Subtype.ext
    exact Fin.cons_self_tail _
  · rintro ⟨⟨j, hj⟩, ⟨p, hp⟩⟩
    congr

private theorem count_matchings (T : Digit → Digit → Digit) :
    Nat.card {μ : Equiv.Perm Digit // ∀ i j,
      ¬ (T j (μ j) < T i (μ j) ∧ T i (μ j) < T i (μ i))} =
    Nat.card {p : Digit → Digit // admissible T id (fun _ _ => True) p} := by
  classical
  apply Nat.card_congr
  refine {
    toFun := fun ⟨p, hp⟩ => ⟨p, fun _ => trivial,
      fun i j hij => ⟨fun he => hij.ne (p.injective he), hp j i, hp i j⟩⟩
    invFun := fun ⟨p, hp⟩ => ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp ?_), ?_⟩
    left_inv := fun p => Subtype.ext (Equiv.ext fun _ => rfl)
    right_inv := fun p => Subtype.ext rfl
  }
  · intro i j he
    rcases lt_trichotomy i j with hij | h | hji
    · exact False.elim ((hp.2 i j hij).1 he)
    · exact h
    · exact False.elim ((hp.2 j i hji).1 he.symm)
  · intro i j
    change ¬ (T j (p j) < T i (p j) ∧ T i (p j) < T i (p i))
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hp.2 i j hij).2.2
    · exact fun h => (lt_irrefl _ h.1)
    · exact (hp.2 j i hji).2.1

private def compatibleB (T : Digit → Digit → Digit) (i j u v : Digit) : Bool :=
  decide (j ≠ v ∧ ¬ (T i j < T u j ∧ T u j < T u v) ∧ ¬ (T u v < T i v ∧ T i v < T i j))

private theorem compatibleB_iff (T : Digit → Digit → Digit) (i j u v : Digit) :
    compatibleB T i j u v = true ↔ compatible T i j u v := by
  unfold compatibleB compatible
  exact decide_eq_true_iff

private def enumerate (T : Digit → Digit → Digit) : (n : ℕ) →
    (Fin n → Digit) → (Digit → Digit → Bool) → ℕ
  | 0, _, _ => 1
  | n + 1, r, A => ∑ j : Digit, if A (r 0) j then
      enumerate T n (Fin.tail r) (fun u v => A u v && compatibleB T (r 0) j u v)
    else 0

private theorem count_eq_enumerate (T : Digit → Digit → Digit) (n : Nat)
    (r : Fin n → Digit) (A : Digit → Digit → Bool) :
    Nat.card {p : Fin n → Digit // admissible T r (fun u v => A u v = true) p} =
      enumerate T n r A := by
  induction n generalizing A with
  | zero =>
    rw [enumerate, Nat.card_eq_one_iff_exists]
    exact ⟨⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
      fun _ => Subtype.ext (funext fun i => Fin.elim0 i)⟩
  | succ n ih =>
    rw [count_step, enumerate]
    let f (j : Digit) := enumerate T n (Fin.tail r) (fun u v => A u v && compatibleB T (r 0) j u v)
    trans ∑ j : {j // A (r 0) j = true}, f j
    · apply Finset.sum_congr rfl
      intro j _
      dsimp only [f]
      rw [← ih]
      simp only [Bool.and_eq_true, compatibleB_iff]
    · rw [← Finset.sum_filter]
      simpa only [Finset.subtype_univ, f] using
        (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun j => A (r 0) j = true) f)

private def stableCount (T : Digit → Digit → Digit) : ℕ :=
  enumerate T 8 id (fun _ _ => true)

private theorem count_eq_stableCount (T : Digit → Digit → Digit) :
    Nat.card {μ : Equiv.Perm Digit // ∀ i j,
      ¬ (T j (μ j) < T i (μ j) ∧ T i (μ j) < T i (μ i))} = stableCount T := by
  rw [count_matchings]
  simpa [stableCount] using count_eq_enumerate T 8 id (fun _ _ => true)

/-- Relabel the multiplication table by `p`; the labels are also the ranks. -/
private def relabelled (g : Fin 5) (p : Equiv.Perm (Fin 8)) : Fin 8 → Fin 8 → Fin 8 :=
  fun i j => p.symm (groupLaw g (p i) (p j))

private def Bound (g : Fin 5) : Prop :=
  ∀ p : Equiv.Perm (Fin 8), p 0 = 0 → stableCount (relabelled g p) ≤ 268

/-- Cyclic group of order eight. -/
def H1 : Prop := Bound 0

/-- The two noncyclic abelian groups. -/
def H2 : Prop := Bound 1 ∧ Bound 2

/-- Dihedral group of order eight. -/
def H3 : Prop := Bound 3

/-- Quaternion group of order eight. -/
def H4 : Prop := Bound 4

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a351413_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ h₄ T rows cols left right assoc
  obtain ⟨g, p, p0, laws⟩ := classify_eight T rows cols left right assoc
  have hT : T = relabelled g p := by
    funext i j
    exact (p.symm_apply_eq.mpr (laws i j).symm).symm
  rw [count_eq_stableCount, hT]
  have bound : ∀ g : Fin 5, Bound g := by
    intro x
    fin_cases x
    · exact h₁
    · exact h₂.1
    · exact h₂.2
    · exact h₃
    · exact h₄
  exact bound g p p0

end OMA.R_oeis_a351413_R1_H2_R1_H1_R1
